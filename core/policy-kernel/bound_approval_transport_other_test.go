// SPDX-License-Identifier: Apache-2.0
//go:build !linux

package policykernel

import (
	"os"
	"testing"
)

func runApprovalTransportFixture(t *testing.T, _ *BoundApprovalIssuer) {
	t.Helper()
	if os.Getenv("PF_GO_APPROVAL_SOCKET_FIXTURE") != "" {
		t.Fatal("live Unix peer credential fixture requires Linux")
	}
}
