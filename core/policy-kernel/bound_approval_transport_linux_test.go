// SPDX-License-Identifier: Apache-2.0
//go:build linux

package policykernel

import (
	"net"
	"os"
	"testing"
	"time"
)

// The independent Rust test drives this exact live Go issuer. Require an
// expected outcome for each connection; missing controls or extra replay
// requests cannot be counted as success. The fixture is same-UID, not a
// deployment isolation test.
func runApprovalTransportFixture(t *testing.T, issuer *BoundApprovalIssuer) {
	t.Helper()
	path := os.Getenv("PF_GO_APPROVAL_SOCKET_FIXTURE")
	if path == "" {
		return
	}
	uid := uint32(os.Geteuid())
	if uid == 0 || uid == ^uint32(0) {
		t.Fatal("non-root fixture required")
	}
	listener, err := net.ListenUnix("unix", &net.UnixAddr{Name: path, Net: "unix"})
	if err != nil {
		t.Fatal(err)
	}
	defer listener.Close()
	if err := listener.SetDeadline(time.Now().Add(60 * time.Second)); err != nil {
		t.Fatal(err)
	}
	expected := []string{
		"approval request header unavailable",
		"approval peer refused",
		"approval unavailable",
		"approval request size refused",
		"approval request size refused",
		"approval request incomplete",
		"approval request framing refused",
		"",
	}
	for index, want := range expected {
		conn, err := listener.AcceptUnix()
		if err != nil {
			t.Fatal(err)
		}
		allowed := uid
		if index == 1 {
			allowed = uid + 1
		}
		err = ServeBoundApprovalConn(conn, issuer, allowed)
		conn.Close()
		if want == "" {
			if err != nil {
				t.Fatalf("valid request failed: %v", err)
			}
		} else if err == nil || err.Error() != want {
			t.Fatalf("control %d: expected %q, got %v", index, want, err)
		}
		t.Logf("socket case %d: %q", index, want)
	}
	// Both same-process and reopened broker replays must be refused before
	// contacting the issuer. Observe the socket for an extra connection.
	if err := listener.SetDeadline(time.Now().Add(500 * time.Millisecond)); err != nil {
		t.Fatal(err)
	}
	conn, err := listener.AcceptUnix()
	if err == nil {
		conn.Close()
		t.Fatal("unexpected extra connection after approved plan")
	}
	if e, ok := err.(net.Error); !ok || !e.Timeout() {
		t.Fatalf("extra connection check failed: %v", err)
	}
}
