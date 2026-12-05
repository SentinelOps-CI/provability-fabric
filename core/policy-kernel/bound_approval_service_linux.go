// SPDX-License-Identifier: Apache-2.0
//go:build linux

package policykernel

import (
	"context"
	"errors"
	"net"
	"os"
	"time"
)

const (
	approvalServiceLifetime = 5 * time.Minute
	maxApprovalConnections  = 64
)

// ServeBoundApproval is the restricted issuer listener lifecycle. The host
// owns independent signer/policy provisioning and supplies an already bound
// filesystem Unix listener. The listener is consumed and closed on return.
// Only a dedicated, non-root broker UID distinct from the issuer is accepted.
// No client request selects the signer, policy or expected UID.
//
// One successfully written approval terminates this one-plan service.
// This does not assert that the client received it, or authorize any effect.
// A trusted signer must have bounded execution time: socket cancellation
// alone cannot interrupt an arbitrary crypto.Signer implementation.
func ServeBoundApproval(ctx context.Context, listener *net.UnixListener, issuer *BoundApprovalIssuer, brokerUID uint32) error {
	if listener == nil {
		return errors.New("approval listener required")
	}
	defer listener.Close()
	uid := uint32(os.Geteuid())
	if uid == 0 || brokerUID == 0 || uid == brokerUID || brokerUID == ^uint32(0) {
		return errors.New("distinct non-root issuer and broker required")
	}
	if ctx == nil || issuer == nil {
		return errors.New("approval service not provisioned")
	}
	address, ok := listener.Addr().(*net.UnixAddr)
	if !ok || address.Net != "unix" || len(address.Name) == 0 || address.Name[0] != '/' {
		return errors.New("filesystem approval listener required")
	}
	return serveBoundApproval(ctx, listener, issuer, brokerUID, maxApprovalConnections, approvalServiceLifetime)
}

// Kept separate to exercise the transport lifecycle on a disposable,
// same-UID runner. Production callers enter only through the distinct-UID
// check above. The caller owns listener closure.
func serveBoundApproval(ctx context.Context, listener *net.UnixListener, issuer *BoundApprovalIssuer, brokerUID uint32, limit int, lifetime time.Duration) error {
	ctx, cancel := context.WithTimeout(ctx, lifetime)
	defer cancel()
	deadline, _ := ctx.Deadline()
	if err := listener.SetDeadline(deadline); err != nil {
		return err
	}
	stop := context.AfterFunc(ctx, func() { _ = listener.Close() })
	defer stop()
	for attempt := 0; attempt < limit; attempt++ {
		if err := ctx.Err(); err != nil {
			return err
		}
		conn, err := listener.AcceptUnix()
		if err != nil {
			if ctx.Err() != nil {
				return ctx.Err()
			}
			return err
		}
		stopConn := context.AfterFunc(ctx, func() { _ = conn.Close() })
		err = ServeBoundApprovalConn(conn, issuer, brokerUID)
		stopConn()
		_ = conn.Close()
		if ctx.Err() != nil {
			return ctx.Err()
		}
		if err == nil {
			return nil
		}
	}
	return errors.New("approval connection limit exhausted")
}
