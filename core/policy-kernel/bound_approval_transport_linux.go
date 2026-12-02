// SPDX-License-Identifier: Apache-2.0
//go:build linux

package policykernel

import (
	"bytes"
	"encoding/binary"
	"encoding/json"
	"errors"
	"io"
	"net"
	"time"

	"golang.org/x/sys/unix"
)

const maxApprovalResponse = 384 * 1024

// ServeBoundApprovalConn handles one bounded request. The caller owns the
// connection and must close it on every outcome. The host provisions the
// issuer, trusted socket directory and broker UID independently.
func ServeBoundApprovalConn(conn *net.UnixConn, issuer *BoundApprovalIssuer, brokerUID uint32) error {
	if conn == nil || issuer == nil || brokerUID == 0 {
		return errors.New("approval transport unavailable")
	}
	if err := conn.SetDeadline(time.Now().Add(10 * time.Second)); err != nil {
		return err
	}
	raw, err := conn.SyscallConn()
	if err != nil {
		return err
	}
	var peer *unix.Ucred
	var peerErr error
	if err := raw.Control(func(fd uintptr) {
		peer, peerErr = unix.GetsockoptUcred(int(fd), unix.SOL_SOCKET, unix.SO_PEERCRED)
	}); err != nil || peerErr != nil || peer == nil || peer.Uid != brokerUID {
		return errors.New("approval peer refused")
	}

	var header [4]byte
	if _, err := io.ReadFull(conn, header[:]); err != nil {
		return errors.New("approval request header unavailable")
	}
	n := binary.BigEndian.Uint32(header[:])
	if n == 0 || n > maxApprovalPlan {
		return errors.New("approval request size refused")
	}
	plan := make([]byte, int(n))
	if _, err := io.ReadFull(conn, plan); err != nil {
		return errors.New("approval request incomplete")
	}
	// A write-half close is mandatory before signing. No trailing frames.
	var extra [1]byte
	if n, err := conn.Read(extra[:]); n != 0 || err != io.EOF {
		return errors.New("approval request framing refused")
	}
	envelope, err := issuer.Issue(plan)
	if err != nil {
		return errors.New("approval unavailable")
	}
	response, err := json.Marshal(envelope)
	if err != nil || len(response) == 0 || len(response) > maxApprovalResponse {
		return errors.New("approval response encoding refused")
	}
	binary.BigEndian.PutUint32(header[:], uint32(len(response)))
	if _, err := io.Copy(conn, bytes.NewReader(header[:])); err != nil {
		return err
	}
	_, err = io.Copy(conn, bytes.NewReader(response))
	return err
}
