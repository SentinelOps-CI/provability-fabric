// SPDX-License-Identifier: Apache-2.0
package middleware

import (
	"context"
	"errors"
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"

	"github.com/gin-gonic/gin"
	sdk "github.com/provability-fabric/core/sdk/go"
)

type verifierFunc func(context.Context, *sdk.Trace) (*sdk.VerificationResult, error)

func (f verifierFunc) VerifyTrace(ctx context.Context, trace *sdk.Trace) (*sdk.VerificationResult, error) {
	return f(ctx, trace)
}

func TestTraceMiddlewareFailClosed(t *testing.T) {
	const valid = `{"trace":{"id":"trace-1"},"payload":{"message":"preserve"}}`
	tests := []struct {
		name string
		body string
		mode string
		status int
		calls int
	}{
		{"valid", valid, "allow", 204, 1},
		{"missing", `{"payload":1}`, "allow", 400, 0},
		{"null", `{"trace":null}`, "allow", 400, 0},
		{"array", `{"trace":[]}`, "allow", 400, 0},
		{"wrong type", `{"trace":{"id":7}}`, "allow", 400, 0},
		{"malformed", `{"trace":`, "allow", 400, 0},
		{"trailing", valid+" {}", "allow", 400, 0},
		{"duplicate envelope", `{"trace":{"id":"trace-1"},"trace":{"id":"other"}}`, "allow", 400, 0},
		{"escaped duplicate", `{"trace":{"id":"trace-1","\u0069d":"other"}}`, "allow", 400, 0},
		{"case alias", `{"trace":{"id":"trace-1","ID":"other"}}`, "allow", 400, 0},
		{"nested duplicate", `{"trace":{"id":"trace-1","metadata":{"k":1,"k":2}}}`, "allow", 400, 0},
		{"unknown trace field", `{"trace":{"id":"trace-1","unverified":true}}`, "allow", 400, 0},
		{"wrong envelope case", `{"Trace":{"id":"trace-1"}}`, "allow", 400, 0},
		{"depth limit", `{"trace":{"metadata":{"nested":`+strings.Repeat("[", 65)+"0"+strings.Repeat("]", 65)+"}}}", "allow", 400, 0},
		{"size limit", valid+strings.Repeat(" ", maxTraceRequestBytes), "allow", 400, 0},
		{"denial", valid, "deny", 400, 1},
		{"upstream error", valid, "error", 400, 1},
		{"nil verdict", valid, "nil verdict", 400, 1},
		{"missing SDK", valid, "no SDK", 503, 0},
		{"missing client", valid, "no client", 400, 0},
		{"disabled", "unparsed body", "disabled", 204, 0},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			calls := 0
			client := verifierFunc(func(_ context.Context, trace *sdk.Trace) (*sdk.VerificationResult, error) {
				calls++
				if trace.ID != "trace-1" {
					t.Fatalf("unexpected verified trace: %+v", trace)
				}
				switch tc.mode {
				case "error":
					return nil, errors.New("private upstream detail")
				case "nil verdict":
					return nil, nil
				default:
					return &sdk.VerificationResult{Valid: tc.mode == "allow"}, nil
				}
			})
			options := PFMiddlewareOptions{SDK: sdk.NewSDK(sdk.Config{}, client), VerifyTrace: tc.mode != "disabled"}
			if tc.mode == "no SDK" {
				options.SDK = nil
			}
			if tc.mode == "no client" {
				options.SDK = sdk.NewSDK(sdk.Config{}, nil)
			}
			engine := gin.New()
			engine.Use(PFMiddleware(options))
			handled := false
			engine.POST("/", func(c *gin.Context) {
				handled = true
				raw, err := io.ReadAll(c.Request.Body)
				if err != nil || string(raw) != tc.body {
					t.Fatalf("downstream body mismatch: %v", err)
				}
				c.Status(http.StatusNoContent)
			})
			recorder := httptest.NewRecorder()
			request := httptest.NewRequest(http.MethodPost, "/", strings.NewReader(tc.body))
			request.Header.Set("Content-Type", "application/json")
			engine.ServeHTTP(recorder, request)
			if recorder.Code != tc.status || calls != tc.calls || handled != (tc.status == 204) {
				t.Fatalf("status=%d calls=%d handled=%v; expected %d/%d", recorder.Code, calls, handled, tc.status, tc.calls)
			}
			if strings.Contains(recorder.Body.String(), "private upstream detail") {
				t.Fatal("upstream error details exposed")
			}
		})
	}
}
