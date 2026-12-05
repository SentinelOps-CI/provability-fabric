// SPDX-License-Identifier: Apache-2.0

// This fixture is copied into a separate temporary Go module by CI.
package consumer

import (
	"context"
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"

	"github.com/gin-gonic/gin"
	sdk "github.com/provability-fabric/core/sdk/go"
	"github.com/provability-fabric/core/sdk/go/middleware"
)

type verifier struct {
	allow bool
	calls int
}

func (v *verifier) VerifyTrace(_ context.Context, trace *sdk.Trace) (*sdk.VerificationResult, error) {
	v.calls++
	return &sdk.VerificationResult{Valid: v.allow && trace.ID == "consumer-trace"}, nil
}

func TestExternalConsumer(t *testing.T) {
	gin.SetMode(gin.TestMode)
	const body = `{"trace":{"id":"consumer-trace"},"payload":{"preserve":true}}`
	tests := []struct {
		name, body                          string
		allow                               bool
		handlerStatus, wantStatus           int
		wantVerifierCalls, wantHandlerCalls int
	}{
		{"allow", body, true, 204, 204, 1, 1},
		{"deny", body, false, 204, 400, 1, 0},
		{"malformed", `{"trace":null}`, true, 204, 400, 0, 0},
		{"handler_error", body, true, 502, 502, 1, 1},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			client := &verifier{allow: tc.allow}
			router := gin.New()
			router.Use(middleware.PFMiddleware(middleware.PFMiddlewareOptions{
				SDK: sdk.NewSDK(sdk.Config{}, client), VerifyTrace: true,
			}))
			router.Use(middleware.RetryMiddleware(middleware.RetryOptions{}))
			handlerCalls := 0
			router.POST("/", func(c *gin.Context) {
				handlerCalls++
				raw, err := io.ReadAll(c.Request.Body)
				if err != nil || string(raw) != tc.body {
					t.Fatalf("request body not preserved: %v", err)
				}
				c.Status(tc.handlerStatus)
			})
			response := httptest.NewRecorder()
			request := httptest.NewRequest(http.MethodPost, "/", strings.NewReader(tc.body))
			request.Header.Set("Content-Type", "application/json")
			router.ServeHTTP(response, request)
			if response.Code != tc.wantStatus || client.calls != tc.wantVerifierCalls || handlerCalls != tc.wantHandlerCalls {
				t.Fatalf("status=%d verifier_calls=%d handler_calls=%d; want %d/%d/%d",
					response.Code, client.calls, handlerCalls, tc.wantStatus, tc.wantVerifierCalls, tc.wantHandlerCalls)
			}
		})
	}
}
