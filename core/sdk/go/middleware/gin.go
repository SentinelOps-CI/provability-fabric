// SPDX-License-Identifier: Apache-2.0
// Copyright 2025 Provability-Fabric Contributors

package middleware

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"sync"
	"time"
	"unicode"

	"github.com/gin-gonic/gin"
	sdk "github.com/provability-fabric/core/sdk/go"
)

// PFMiddlewareOptions holds configuration for the PF middleware
type PFMiddlewareOptions struct {
	SDK         *sdk.SDK
	AddHeaders  bool
	VerifyTrace bool
	Timeout     time.Duration
}

// PFMiddleware adds Provability Fabric headers and verification to Gin
func PFMiddleware(options PFMiddlewareOptions) gin.HandlerFunc {
	if options.Timeout == 0 {
		options.Timeout = 5 * time.Second
	}

	return func(c *gin.Context) {
		// Add PF-Sig headers
		if options.AddHeaders {
			requestID := c.GetHeader("X-Request-ID")
			if requestID == "" {
				requestID = generateRequestID()
			}

			c.Header("PF-Sig-Version", "1.0")
			c.Header("PF-Sig-Timestamp", time.Now().UTC().Format(time.RFC3339))
			c.Header("PF-Sig-Request-ID", requestID)
		}

		// Verification is mandatory when enabled, including configuration and
		// parse failures. Forward the original bytes only after a valid verdict.
		if options.VerifyTrace {
			if options.SDK == nil {
				c.AbortWithStatusJSON(http.StatusServiceUnavailable, gin.H{"error": "Trace verifier unavailable"})
				return
			}
			if c.Request.Body == nil {
				c.AbortWithStatusJSON(http.StatusBadRequest, gin.H{"error": "Trace required"})
				return
			}
			body := http.MaxBytesReader(c.Writer, c.Request.Body, maxTraceRequestBytes)
			raw, err := io.ReadAll(body)
			_ = body.Close()
			if err != nil {
				c.AbortWithStatusJSON(http.StatusBadRequest, gin.H{"error": "Invalid or oversized trace request"})
				return
			}
			trace, err := parseTraceRequest(raw)
			if err != nil {
				c.AbortWithStatusJSON(http.StatusBadRequest, gin.H{"error": "Invalid trace request"})
				return
			}
			ctx, cancel := context.WithTimeout(c.Request.Context(), options.Timeout)
			result, err := options.SDK.VerifyTrace(ctx, trace)
			cancel()
			if err != nil || result == nil || !result.Valid {
				c.AbortWithStatusJSON(http.StatusBadRequest, gin.H{"error": "Trace verification failed"})
				return
			}
			c.Request.Body = io.NopCloser(bytes.NewReader(raw))
		}

		c.Next()
	}
}

// Bound work and memory before decoding an untrusted trace envelope.
const maxTraceRequestBytes = 1 << 20
const maxTraceJSONDepth = 64

// foldJSONKey uses the same Unicode simple-fold equivalence relation as
// encoding/json's case-insensitive struct matching. Reject ambiguous names
// conservatively, including case variants in user metadata.
func foldJSONKey(key string) string {
	runes := []rune(key)
	for i, r := range runes {
		min := r
		for next := unicode.SimpleFold(r); next != r; next = unicode.SimpleFold(next) {
			if next < min {
				min = next
			}
		}
		runes[i] = min
	}
	return string(runes)
}

// checkJSONValue consumes one value while rejecting duplicate object keys at
// every level, including escaped aliases, and bounding nesting depth.
func checkJSONValue(dec *json.Decoder, depth int) error {
	if depth > maxTraceJSONDepth {
		return fmt.Errorf("trace JSON nesting limit")
	}
	token, err := dec.Token()
	if err != nil {
		return err
	}
	switch token {
	case json.Delim('{'):
		seen := make(map[string]struct{})
		for dec.More() {
			token, err := dec.Token()
			if err != nil {
				return err
			}
			key, ok := token.(string)
			if !ok {
				return fmt.Errorf("invalid JSON key")
			}
			key = foldJSONKey(key)
			if _, exists := seen[key]; exists {
				return fmt.Errorf("duplicate JSON key")
			}
			seen[key] = struct{}{}
			if err := checkJSONValue(dec, depth+1); err != nil {
				return err
			}
		}
		_, err = dec.Token()
		return err
	case json.Delim('['):
		for dec.More() {
			if err := checkJSONValue(dec, depth+1); err != nil {
				return err
			}
		}
		_, err = dec.Token()
		return err
	default:
		return nil
	}
}

func parseTraceRequest(raw []byte) (*sdk.Trace, error) {
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.UseNumber()
	if err := checkJSONValue(dec, 0); err != nil {
		return nil, err
	}
	if _, err := dec.Token(); err != io.EOF {
		return nil, fmt.Errorf("trailing or invalid JSON")
	}
	var envelope map[string]json.RawMessage
	if err := json.Unmarshal(raw, &envelope); err != nil {
		return nil, err
	}
	traceRaw := bytes.TrimSpace(envelope["trace"])
	if len(traceRaw) == 0 || traceRaw[0] != '{' {
		return nil, fmt.Errorf("trace object required")
	}
	var trace sdk.Trace
	traceDecoder := json.NewDecoder(bytes.NewReader(traceRaw))
	traceDecoder.DisallowUnknownFields()
	if err := traceDecoder.Decode(&trace); err != nil {
		return nil, err
	}
	return &trace, nil
}

// CircuitBreakerMiddleware admits requests through a synchronized breaker.
// A single recovery probe is admitted after the reset timeout.
func CircuitBreakerMiddleware(options CircuitBreakerOptions) gin.HandlerFunc {
	cb := newCircuitBreaker(options)

	return func(c *gin.Context) {
		ticket, allowed := cb.admit()
		if !allowed {
			c.AbortWithStatusJSON(http.StatusServiceUnavailable, gin.H{
				"error": "Service temporarily unavailable",
			})
			return
		}
		completed := false
		defer func() {
			// A panicking handler counts as a failure; the panic propagates
			// to the application's recovery middleware.
			cb.finish(ticket, completed && c.Writer.Status() < 500)
		}()
		c.Next()
		completed = true
	}
}

// RetryMiddleware preserves the request chain and response exactly once.
//
// Deprecated: Gin's chain is not a replayable operation. Implement retries
// at an explicit idempotent upstream operation before writing any response.
func RetryMiddleware(_ RetryOptions) gin.HandlerFunc {
	return func(c *gin.Context) {
		c.Next()
	}
}

// CircuitBreakerOptions holds configuration for a process-local breaker.
// MonitoringWindow bounds the interval from the first consecutive failure;
// zero or negative values disable window expiry.
type CircuitBreakerOptions struct {
	FailureThreshold int
	ResetTimeout     time.Duration
	MonitoringWindow time.Duration
}

// RetryOptions is retained for source compatibility with RetryMiddleware.
type RetryOptions struct {
	MaxRetries int
	BaseDelay  time.Duration
	MaxDelay   time.Duration
}

type breakerState uint8

const (
	breakerClosed breakerState = iota
	breakerOpen
	breakerHalfOpen
)

// Each transition creates a distinct nonzero-sized generation object.
// In-flight completions from earlier generations cannot modify new state.
type breakerGeneration struct{ marker byte }

type circuitBreaker struct {
	mu           sync.Mutex
	state        breakerState
	generation   *breakerGeneration
	failures     int
	firstFailure time.Time
	openedAt     time.Time
	options      CircuitBreakerOptions
	now          func() time.Time
}

func newCircuitBreaker(options CircuitBreakerOptions) *circuitBreaker {
	if options.FailureThreshold <= 0 {
		options.FailureThreshold = 5
	}
	if options.ResetTimeout <= 0 {
		options.ResetTimeout = 60 * time.Second
	}
	return &circuitBreaker{
		generation: &breakerGeneration{marker: 1},
		options:    options,
		now:        time.Now,
	}
}

// transition is called only with the breaker mutex held.
func (cb *circuitBreaker) transition(state breakerState, now time.Time) {
	cb.state = state
	cb.generation = &breakerGeneration{marker: 1}
	cb.failures = 0
	cb.firstFailure = time.Time{}
	if state == breakerOpen {
		cb.openedAt = now
	}
}

func (cb *circuitBreaker) admit() (*breakerGeneration, bool) {
	cb.mu.Lock()
	defer cb.mu.Unlock()
	switch cb.state {
	case breakerOpen:
		now := cb.now()
		if now.Sub(cb.openedAt) < cb.options.ResetTimeout {
			return nil, false
		}
		cb.transition(breakerHalfOpen, now)
		return cb.generation, true
	case breakerHalfOpen:
		return nil, false
	default:
		return cb.generation, true
	}
}

func (cb *circuitBreaker) finish(ticket *breakerGeneration, success bool) {
	cb.mu.Lock()
	defer cb.mu.Unlock()
	if ticket == nil || ticket != cb.generation {
		return
	}
	now := cb.now()
	switch cb.state {
	case breakerHalfOpen:
		if success {
			cb.transition(breakerClosed, now)
		} else {
			cb.transition(breakerOpen, now)
		}
	case breakerClosed:
		if success {
			cb.failures = 0
			cb.firstFailure = time.Time{}
			return
		}
		if cb.failures == 0 || (cb.options.MonitoringWindow > 0 &&
			now.Sub(cb.firstFailure) >= cb.options.MonitoringWindow) {
			cb.failures = 0
			cb.firstFailure = now
		}
		cb.failures++
		if cb.failures >= cb.options.FailureThreshold {
			cb.transition(breakerOpen, now)
		}
	}
}

func generateRequestID() string {
	return fmt.Sprintf("req_%d_%s", time.Now().UnixNano(), randomString(9))
}

func randomString(length int) string {
	const charset = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"
	b := make([]byte, length)
	for i := range b {
		b[i] = charset[time.Now().UnixNano()%int64(len(charset))]
	}
	return string(b)
}
