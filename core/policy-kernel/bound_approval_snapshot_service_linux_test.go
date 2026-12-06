// SPDX-License-Identifier: Apache-2.0
//go:build linux

package policykernel

import (
	"context"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"net"
	"os"
	"strconv"
	"testing"
)

// Disposable fixture only. The independent supervisor provisions the scope,
// socket directory, distinct user identities and broker's reservation store.
// The issuer's ephemeral signing key never leaves this process.
func TestBoundApprovalSnapshotService(t *testing.T) {
	path := os.Getenv("PF_SNAPSHOT_ISSUER_SOCKET")
	if path == "" {
		t.Skip("requires disposable separated snapshot fixture")
	}
	broker, err := strconv.ParseUint(os.Getenv("PF_SNAPSHOT_BROKER_UID"), 10, 32)
	if err != nil || broker == 0 || int(broker) == os.Geteuid() || os.Geteuid() == 0 {
		t.Fatal("invalid separated fixture identities")
	}
	issuer, raw, public := snapshotApprovalFixture(t)
	listener, err := net.ListenUnix("unix", &net.UnixAddr{Name: path, Net: "unix"})
	if err != nil {
		t.Fatal(err)
	}
	defer listener.Close()
	if err := os.Chmod(path, 0660); err != nil {
		t.Fatal(err)
	}
	metadata, err := json.Marshal(map[string]string{
		"public": hex.EncodeToString(public),
		"plan": base64.RawURLEncoding.EncodeToString(raw),
	})
	if err != nil {
		t.Fatal(err)
	}
	// Public material only; the supervisor independently configures the
	// consumer before invoking it. No envelope is produced out-of-band.
	if err := os.WriteFile(os.Getenv("PF_SNAPSHOT_ISSUER_PUBLIC"), metadata, 0600); err != nil {
		t.Fatal(err)
	}
	if err := ServeBoundApproval(context.Background(), listener, issuer, uint32(broker)); err != nil {
		t.Fatal(err)
	}
}
