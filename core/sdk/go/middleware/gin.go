// SPDX-License-Identifier: Apache-2.0
// Copyright 2025 Provability-Fabric Contributors

package middleware

import (
	"context"
	"bytes"
	"encoding/json"
	"io"
	"fmt"
	"net/http"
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

// CircuitBreakerMiddleware provides circuit breaker functionality
func CircuitBreakerMiddleware(options CircuitBreakerOptions) gin.HandlerFunc {
	cb := newCircuitBreaker(options)

	return func(c *gin.Context) {
		if !cb.AllowRequest() {
			c.JSON(http.StatusServiceUnavailable, gin.H{
				"error":   "Service temporarily unavailable",
				"details": "Circuit breaker is open",
			})
			c.Abort()
			return
		}

		// Track response status
		c.Next()

		if c.Writer.Status() >= 500 {
			cb.RecordFailure()
		} else {
			cb.RecordSuccess()
		}
	}
}

// RetryMiddleware provides retry functionality with exponential backoff
func RetryMiddleware(options RetryOptions) gin.HandlerFunc {
	return func(c *gin.Context) {
		var lastErr error
		for attempt := 0; attempt <= options.MaxRetries; attempt++ {
			// Store original response writer
			originalWriter := c.Writer
			responseRecorder := &responseRecorder{
				ResponseWriter: originalWriter,
				statusCode:     200,
			}
			c.Writer = responseRecorder

			// Execute the request
			c.Next()

			// Check if we need to retry
			if responseRecorder.statusCode < 500 || attempt == options.MaxRetries {
				// Restore original writer and copy response
				c.Writer = originalWriter
				copyResponse(originalWriter, responseRecorder)
				return
			}

			lastErr = fmt.Errorf("request failed with status %d", responseRecorder.statusCode)

			// Calculate delay for next attempt
			delay := options.BaseDelay
			for i := 0; i < attempt; i++ {
				delay *= 2
				if delay > options.MaxDelay {
					delay = options.MaxDelay
					break
				}
			}

			// Wait before retry
			time.Sleep(delay)
		}

		// All retries failed
		c.JSON(http.StatusInternalServerError, gin.H{
			"error":   "Request failed after retries",
			"details": lastErr.Error(),
		})
		c.Abort()
	}
}

// CircuitBreakerOptions holds circuit breaker configuration
type CircuitBreakerOptions struct {
	FailureThreshold int
	ResetTimeout     time.Duration
	MonitoringWindow time.Duration
}

// RetryOptions holds retry configuration
type RetryOptions struct {
	MaxRetries int
	BaseDelay  time.Duration
	MaxDelay   time.Duration
}

// circuitBreaker implements the circuit breaker pattern
type circuitBreaker struct {
	failureCount    int
	lastFailureTime time.Time
	isOpen          bool
	options         CircuitBreakerOptions
}

func newCircuitBreaker(options CircuitBreakerOptions) *circuitBreaker {
	if options.FailureThreshold == 0 {
		options.FailureThreshold = 5
	}
	if options.ResetTimeout == 0 {
		options.ResetTimeout = 60 * time.Second
	}

	return &circuitBreaker{
		options: options,
	}
}

func (cb *circuitBreaker) AllowRequest() bool {
	if cb.isOpen {
		if time.Since(cb.lastFailureTime) > cb.options.ResetTimeout {
			cb.isOpen = false
			cb.failureCount = 0
		} else {
			return false
		}
	}
	return true
}

func (cb *circuitBreaker) RecordFailure() {
	cb.failureCount++
	cb.lastFailureTime = time.Now()
	if cb.failureCount >= cb.options.FailureThreshold {
		cb.isOpen = true
	}
}

func (cb *circuitBreaker) RecordSuccess() {
	cb.failureCount = 0
}

// responseRecorder captures response details for retry logic
type responseRecorder struct {
	gin.ResponseWriter
	statusCode int
}

func (r *responseRecorder) WriteHeader(code int) {
	r.statusCode = code
	r.ResponseWriter.WriteHeader(code)
}

func (r *responseRecorder) Write(data []byte) (int, error) {
	return r.ResponseWriter.Write(data)
}

func (r *responseRecorder) WriteString(s string) (int, error) {
	return r.ResponseWriter.WriteString(s)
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

func copyResponse(dst gin.ResponseWriter, src *responseRecorder) {
	// This is a simplified copy - in practice, you'd want to copy headers and body
	dst.WriteHeader(src.statusCode)
}
