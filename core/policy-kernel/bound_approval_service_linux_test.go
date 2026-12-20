// SPDX-License-Identifier: Apache-2.0
//go:build linux

package policykernel

import (
	"context"
	"crypto/ed25519"
	"crypto/rand"
	"encoding/binary"
	"encoding/json"
	"io"
	"net"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func serviceFixture(t *testing.T) (*BoundApprovalIssuer, []byte) {
	t.Helper()
	now := time.Now().UTC()
	policy := BoundApprovalPolicy{
		Deployment: "fixture", Tenant: "tenant", Subject: "subject",
		PolicySHA256: strings.Repeat("a", 64), SystemSHA256: strings.Repeat("b", 64),
		Resource: "document", ContentSHA256: strings.Repeat("c", 64), Operation: "operation", MaxBudget: 2,
	}
	plan := Plan{
		PlanID: "service-plan", Tenant: policy.Tenant,
		Subject: Subject{ID: policy.Subject, Caps: []string{"snapshot"}},
		InputChannels: InputChannels{
			System: SystemChannel{Hash: policy.SystemSHA256, PolicyHash: policy.PolicySHA256},
			User: UserChannel{ContentHash: strings.Repeat("d", 64), Quoted: true},
		},
		Steps: []Step{{Tool: "snapshot", CapsRequired: []string{"snapshot"}, Args: map[string]interface{}{
			"resource": policy.Resource, "sha256": policy.ContentSHA256, "operation": policy.Operation,
		}}},
		Constraints: Constraints{Budget: 2}, SystemPromptHash: policy.SystemSHA256,
		AllowedOperations: []string{"snapshot"}, CreatedAt: now.Add(-time.Second), ExpiresAt: now.Add(time.Minute),
	}
	raw, err := json.Marshal(plan)
	if err != nil { t.Fatal(err) }
	policy.PlanSHA256 = approvalDigest(raw)
	_, signer, err := ed25519.GenerateKey(rand.Reader)
	if err != nil { t.Fatal(err) }
	issuer, err := NewBoundApprovalIssuer(policy, raw, signer)
	if err != nil { t.Fatal(err) }
	return issuer, raw
}

func serviceListener(t *testing.T) *net.UnixListener {
	t.Helper()
	listener, err := net.ListenUnix("unix", &net.UnixAddr{Name: filepath.Join(t.TempDir(), "approval.sock"), Net: "unix"})
	if err != nil { t.Fatal(err) }
	t.Cleanup(func() { _ = listener.Close() })
	return listener
}

func serviceExchange(t *testing.T, listener *net.UnixListener, plan []byte) []byte {
	t.Helper()
	conn, err := net.DialUnix("unix", nil, listener.Addr().(*net.UnixAddr))
	if err != nil { t.Fatal(err) }
	defer conn.Close()
	if err = conn.SetDeadline(time.Now().Add(3*time.Second)); err != nil { t.Fatal(err) }
	var header [4]byte
	binary.BigEndian.PutUint32(header[:], uint32(len(plan)))
	if _, err = conn.Write(append(header[:], plan...)); err != nil { t.Fatal(err) }
	if err = conn.CloseWrite(); err != nil { t.Fatal(err) }
	if _, err = io.ReadFull(conn, header[:]); err == io.EOF || err == io.ErrUnexpectedEOF { return nil }
	if err != nil { t.Fatal(err) }
	n := binary.BigEndian.Uint32(header[:])
	if n == 0 || n > maxApprovalResponse { t.Fatal("invalid response size") }
	body := make([]byte, int(n))
	if _, err = io.ReadFull(conn, body); err != nil { t.Fatal(err) }
	var extra [1]byte
	if n, err := conn.Read(extra[:]); n != 0 || err != io.EOF { t.Fatal("response did not terminate") }
	return body
}

func TestBoundApprovalServiceRejectsSameUID(t *testing.T) {
	issuer, _ := serviceFixture(t)
	listener := serviceListener(t)
	if err := ServeBoundApproval(context.Background(), listener, issuer, uint32(os.Geteuid())); err == nil {
		t.Fatal("same UID admitted")
	}
	if _, err := listener.AcceptUnix(); err == nil { t.Fatal("rejected listener not closed") }
}

func TestBoundApprovalServiceLifecycle(t *testing.T) {
	uid := uint32(os.Geteuid())
	if uid == 0 { t.Skip("non-root transport fixture required") }
	issuer, plan := serviceFixture(t)
	listener := serviceListener(t)
	done := make(chan error, 1)
	go func() { defer listener.Close(); done <- serveBoundApproval(context.Background(), listener, issuer, uid, 3, 10*time.Second) }()
	if got := serviceExchange(t, listener, append(append([]byte(nil), plan...), ' ')); len(got) != 0 {
		t.Fatal("mutated plan received approval")
	}
	got := serviceExchange(t, listener, plan)
	var envelope BoundApprovalEnvelope
	if len(got) == 0 || json.Unmarshal(got, &envelope) != nil || envelope.Signature == "" {
		t.Fatal("actual issuer did not return envelope")
	}
	select {
	case err := <-done:
		if err != nil { t.Fatal(err) }
	case <-time.After(3*time.Second):
		t.Fatal("one-plan service failed to terminate")
	}
}

func TestBoundApprovalServiceCancellationAndAttemptLimit(t *testing.T) {
	uid := uint32(os.Geteuid())
	if uid == 0 { t.Skip("non-root transport fixture required") }
	issuer, _ := serviceFixture(t)
	listener := serviceListener(t)
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	if err := serveBoundApproval(ctx, listener, issuer, uid, 1, time.Second); err == nil {
		t.Fatal("cancelled service returned success")
	}
	listener = serviceListener(t)
	done := make(chan error, 1)
	go func() { defer listener.Close(); done <- serveBoundApproval(context.Background(), listener, issuer, uid, 1, 10*time.Second) }()
	if got := serviceExchange(t, listener, []byte("{}")); len(got) != 0 { t.Fatal("invalid plan received approval") }
	select {
	case err := <-done:
		if err == nil || err.Error() != "approval connection limit exhausted" { t.Fatalf("unexpected result: %v", err) }
	case <-time.After(3*time.Second):
		t.Fatal("attempt-limited service did not terminate")
	}
}
