// SPDX-License-Identifier: Apache-2.0
package middleware

import (
	"net/http"
	"net/http/httptest"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/gin-gonic/gin"
)

func TestBreakerRecoveryAndStaleCompletion(t *testing.T) {
	now := time.Unix(100, 0)
	cb := newCircuitBreaker(CircuitBreakerOptions{FailureThreshold: 2, ResetTimeout: time.Second})
	cb.now = func() time.Time { return now }
	admit := func() *breakerGeneration {
		t.Helper()
		ticket, ok := cb.admit()
		if !ok {
			t.Fatal("expected admission")
		}
		return ticket
	}
	stale := admit()
	cb.finish(admit(), false)
	cb.finish(admit(), false)
	cb.finish(stale, true)
	if _, ok := cb.admit(); ok {
		t.Fatal("stale success reopened breaker")
	}
	now = now.Add(time.Second - time.Nanosecond)
	if _, ok := cb.admit(); ok {
		t.Fatal("premature recovery")
	}
	now = now.Add(time.Nanosecond)
	probe := admit()
	if _, ok := cb.admit(); ok {
		t.Fatal("second recovery probe admitted")
	}
	cb.finish(stale, false)
	cb.finish(probe, false)
	if _, ok := cb.admit(); ok {
		t.Fatal("failed probe did not reopen breaker")
	}
	now = now.Add(time.Second)
	probe = admit()
	cb.finish(probe, true)
	cb.finish(stale, false)
	cb.finish(stale, false)
	cb.finish(admit(), true)
}

func TestBreakerMonitoringWindowAndSuccessReset(t *testing.T) {
	now := time.Unix(100, 0)
	cb := newCircuitBreaker(CircuitBreakerOptions{
		FailureThreshold: 2, ResetTimeout: time.Second, MonitoringWindow: time.Second,
	})
	cb.now = func() time.Time { return now }
	complete := func(success bool) {
		t.Helper()
		ticket, ok := cb.admit()
		if !ok {
			t.Fatal("unexpected rejection")
		}
		cb.finish(ticket, success)
	}
	complete(false)
	now = now.Add(time.Second)
	complete(false)
	complete(true)
	complete(false)
	complete(false)
	if _, ok := cb.admit(); ok {
		t.Fatal("failure threshold not enforced")
	}
}

func TestBreakerConcurrentHalfOpen(t *testing.T) {
	now := time.Unix(100, 0)
	cb := newCircuitBreaker(CircuitBreakerOptions{FailureThreshold: 1, ResetTimeout: time.Second})
	cb.now = func() time.Time { return now }
	ticket, ok := cb.admit()
	if !ok {
		t.Fatal("initial request denied")
	}
	cb.finish(ticket, false)
	now = now.Add(time.Second)
	var admitted atomic.Int32
	var wg sync.WaitGroup
	for i := 0; i < 64; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			if _, ok := cb.admit(); ok {
				admitted.Add(1)
			}
		}()
	}
	wg.Wait()
	if got := admitted.Load(); got != 1 {
		t.Fatalf("admitted %d recovery probes", got)
	}
}

func TestBreakerHTTPRejectionAndConcurrentFailures(t *testing.T) {
	engine := gin.New()
	engine.Use(CircuitBreakerMiddleware(CircuitBreakerOptions{FailureThreshold: 1, ResetTimeout: time.Hour}))
	var calls atomic.Int32
	engine.GET("/", func(c *gin.Context) {
		calls.Add(1)
		c.Status(http.StatusInternalServerError)
	})
	first := httptest.NewRecorder()
	engine.ServeHTTP(first, httptest.NewRequest(http.MethodGet, "/", nil))
	if first.Code != 500 {
		t.Fatalf("first status %d", first.Code)
	}
	var wg sync.WaitGroup
	for i := 0; i < 64; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			r := httptest.NewRecorder()
			engine.ServeHTTP(r, httptest.NewRequest(http.MethodGet, "/", nil))
			if r.Code != 503 {
				t.Errorf("unexpected status %d", r.Code)
			}
		}()
	}
	wg.Wait()
	if calls.Load() != 1 {
		t.Fatalf("rejected handlers ran: %d", calls.Load())
	}
}

func TestRetryMiddlewareExecutesChainExactlyOnce(t *testing.T) {
	for _, method := range []string{http.MethodGet, http.MethodPost} {
		t.Run(method, func(t *testing.T) {
			engine := gin.New()
			engine.Use(RetryMiddleware(RetryOptions{MaxRetries: 5, BaseDelay: time.Hour}))
			calls := 0
			engine.Handle(method, "/", func(c *gin.Context) {
				calls++
				c.Header("X-Exact", "one")
				c.String(http.StatusBadGateway, "original response")
			})
			r := httptest.NewRecorder()
			engine.ServeHTTP(r, httptest.NewRequest(method, "/", strings.NewReader("input")))
			if calls != 1 || r.Code != 502 || r.Body.String() != "original response" || r.Header().Get("X-Exact") != "one" {
				t.Fatalf("calls=%d status=%d body=%q", calls, r.Code, r.Body.String())
			}
		})
	}
}
