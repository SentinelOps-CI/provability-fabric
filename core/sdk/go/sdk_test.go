// SPDX-License-Identifier: Apache-2.0
package sdk

import (
	"context"
	"errors"
	"testing"
	"time"
)

type clientFunc func(context.Context, *Trace) (*VerificationResult, error)

func (f clientFunc) VerifyTrace(ctx context.Context, trace *Trace) (*VerificationResult, error) {
	return f(ctx, trace)
}

func TestSDKDefaultsAndDelegation(t *testing.T) {
	trace := &Trace{ID: "trace-1"}
	expected := &VerificationResult{Valid: true, Trace: trace}
	calls := 0
	s := NewSDK(Config{}, clientFunc(func(ctx context.Context, got *Trace) (*VerificationResult, error) {
		calls++
		if got != trace {
			t.Fatal("trace was replaced")
		}
		deadline, ok := ctx.Deadline()
		if !ok || time.Until(deadline) > 30*time.Second {
			t.Fatal("default timeout not applied")
		}
		return expected, nil
	}))
	cfg := s.GetConfig()
	if cfg.Timeout != 30*time.Second || cfg.Retries != 3 ||
		cfg.CircuitBreaker.FailureThreshold != 5 || cfg.CircuitBreaker.ResetTimeout != 60*time.Second {
		t.Fatalf("unexpected defaults: %+v", cfg)
	}
	got, err := s.VerifyTrace(context.Background(), trace)
	if err != nil || got != expected || calls != 1 {
		t.Fatalf("result=%v error=%v calls=%d", got, err, calls)
	}
}

func TestSDKPropagatesDenialAndErrors(t *testing.T) {
	trace := &Trace{ID: "denied"}
	denial := &VerificationResult{Valid: false}
	s := NewSDK(Config{}, clientFunc(func(context.Context, *Trace) (*VerificationResult, error) {
		return denial, nil
	}))
	got, err := s.VerifyTrace(context.Background(), trace)
	if err != nil || got != denial || got.Valid {
		t.Fatalf("denial lost: %v %v", got, err)
	}
	sentinel := errors.New("upstream unavailable")
	s = NewSDK(Config{}, clientFunc(func(context.Context, *Trace) (*VerificationResult, error) {
		return nil, sentinel
	}))
	got, err = s.VerifyTrace(context.Background(), trace)
	if got != nil || !errors.Is(err, sentinel) {
		t.Fatalf("error not preserved: %v %v", got, err)
	}
}

func TestSDKHonorsParentCancellation(t *testing.T) {
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	s := NewSDK(Config{Timeout: time.Second}, clientFunc(func(ctx context.Context, _ *Trace) (*VerificationResult, error) {
		return nil, ctx.Err()
	}))
	got, err := s.VerifyTrace(ctx, &Trace{ID: "cancelled"})
	if got != nil || !errors.Is(err, context.Canceled) {
		t.Fatalf("cancellation lost: %v %v", got, err)
	}
}
