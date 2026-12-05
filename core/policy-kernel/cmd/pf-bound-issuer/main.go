// SPDX-License-Identifier: Apache-2.0
//go:build linux

// pf-bound-issuer hosts one independently provisioned snapshot approval.
// It does not accept remote policy configuration or execute an effect.
package main

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"crypto/x509"
	"encoding/hex"
	"encoding/json"
	"encoding/pem"
	"errors"
	"fmt"
	"io"
	"net"
	"os"
	"os/signal"
	"path/filepath"
	"syscall"

	kernel "policykernel"
)

const maxConfig = 32 * 1024
const maxPlan = 256 * 1024
const maxKey = 4096

type config struct {
	Policy kernel.BoundApprovalPolicy `json:"policy"`
	PlanFile string `json:"plan_file"`
	KeyFile string `json:"key_file"`
	PublicHex string `json:"public_hex"`
	Socket string `json:"socket"`
	BrokerUID uint32 `json:"broker_uid"`
}

func absolute(path string) bool {
	return filepath.IsAbs(path) && filepath.Clean(path) == path && path != "/"
}

// readOwned checks the opened descriptor, not a separate path lookup. The
// deployment must protect ancestor directories and mounts from substitution.
func readOwned(path string, owner uint32, allowedMode uint32, max int) ([]byte, error) {
	if !absolute(path) {
		return nil, errors.New("invalid provisioned path")
	}
	fd, err := syscall.Open(path, syscall.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK|syscall.O_CLOEXEC, 0)
	if err != nil {
		return nil, errors.New("provisioned file unavailable")
	}
	f := os.NewFile(uintptr(fd), path)
	defer f.Close()
	var st syscall.Stat_t
	if err := syscall.Fstat(fd, &st); err != nil || st.Mode&syscall.S_IFMT != syscall.S_IFREG ||
		st.Uid != owner || st.Nlink != 1 || st.Mode&07777 & ^allowedMode != 0 ||
		st.Size <= 0 || st.Size > int64(max) {
		return nil, errors.New("unsafe provisioned file")
	}
	raw, err := io.ReadAll(io.LimitReader(f, int64(max)+1))
	if err != nil || len(raw) == 0 || len(raw) > max || int64(len(raw)) != st.Size {
		return nil, errors.New("invalid provisioned file length")
	}
	return raw, nil
}

// Require exact typed JSON serialization to reject unknown, repeated,
// case-aliased or alternate fields. A final newline is allowed.
func decodeConfig(raw []byte) (config, error) {
	var cfg config
	raw = bytes.TrimSuffix(raw, []byte("\n"))
	if err := json.Unmarshal(raw, &cfg); err != nil {
		return cfg, errors.New("invalid issuer configuration")
	}
	canonical, err := json.Marshal(cfg)
	if err != nil || !bytes.Equal(raw, canonical) {
		return cfg, errors.New("noncanonical issuer configuration")
	}
	if !absolute(cfg.PlanFile) || !absolute(cfg.KeyFile) || !absolute(cfg.Socket) ||
		cfg.PlanFile == cfg.KeyFile || cfg.PlanFile == cfg.Socket || cfg.KeyFile == cfg.Socket ||
		cfg.BrokerUID == 0 || cfg.BrokerUID == ^uint32(0) {
		return cfg, errors.New("invalid issuer configuration")
	}
	return cfg, nil
}

func parseSigner(raw []byte, pin string) (ed25519.PrivateKey, error) {
	pub, err := hex.DecodeString(pin)
	if err != nil || len(pub) != ed25519.PublicKeySize || hex.EncodeToString(pub) != pin {
		return nil, errors.New("invalid independent public key pin")
	}
	block, rest := pem.Decode(raw)
	if block == nil || block.Type != "PRIVATE KEY" || len(block.Headers) != 0 || len(rest) != 0 {
		return nil, errors.New("invalid PKCS8 signing key")
	}
	parsed, err := x509.ParsePKCS8PrivateKey(block.Bytes)
	if err != nil {
		return nil, errors.New("invalid PKCS8 signing key")
	}
	key, ok := parsed.(ed25519.PrivateKey)
	if !ok || len(key) != ed25519.PrivateKeySize || !bytes.Equal(key.Public().(ed25519.PublicKey), pub) {
		return nil, errors.New("signer does not match independent pin")
	}
	return key, nil
}

func listen(path string, uid uint32) (*net.UnixListener, error) {
	// Private, issuer-owned parent; group traversal is permitted for the broker.
	// The supervisor must provision the group and trusted ancestor directories.
	var st syscall.Stat_t
	if err := syscall.Lstat(filepath.Dir(path), &st); err != nil ||
		st.Mode&syscall.S_IFMT != syscall.S_IFDIR || st.Uid != uid ||
		st.Mode&0027 != 0 || st.Mode&0100 == 0 {
		return nil, errors.New("unsafe issuer socket directory")
	}
	if _, err := os.Lstat(path); !errors.Is(err, os.ErrNotExist) {
		return nil, errors.New("approval socket path already exists or unavailable")
	}
	l, err := net.ListenUnix("unix", &net.UnixAddr{Name:path, Net:"unix"})
	if err != nil {
		return nil, errors.New("approval socket unavailable")
	}
	if err := os.Chmod(path, 0660); err != nil {
		l.Close()
		return nil, errors.New("approval socket permissions unavailable")
	}
	return l, nil
}

func run(ctx context.Context, configPath string) error {
	uid := uint32(os.Geteuid())
	if uid == 0 {
		return errors.New("issuer must be a dedicated non-root role")
	}
	raw, err := readOwned(configPath, 0, 0640, maxConfig)
	if err != nil { return err }
	cfg, err := decodeConfig(raw)
	if err != nil { return err }
	if cfg.BrokerUID == uid {
		return errors.New("distinct issuer and broker roles required")
	}
	plan, err := readOwned(cfg.PlanFile, 0, 0640, maxPlan)
	if err != nil { return err }
	keyBytes, err := readOwned(cfg.KeyFile, uid, 0600, maxKey)
	if err != nil { return err }
	key, err := parseSigner(keyBytes, cfg.PublicHex)
	if err != nil { return err }
	issuer, err := kernel.NewBoundApprovalIssuer(cfg.Policy, plan, key)
	if err != nil { return err }
	listener, err := listen(cfg.Socket, uid)
	if err != nil { return err }
	defer listener.Close()
	return kernel.ServeBoundApproval(ctx, listener, issuer, cfg.BrokerUID)
}

func main() {
	if len(os.Args) != 2 {
		fmt.Fprintln(os.Stderr, "usage: pf-bound-issuer /absolute/root-owned/config.json")
		os.Exit(2)
	}
	syscall.Umask(0077)
	ctx, cancel := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	defer cancel()
	if err := run(ctx, os.Args[1]); err != nil {
		// Fixed diagnostic: do not emit configuration, secret or plan bytes.
		fmt.Fprintln(os.Stderr, "bound issuer did not complete")
		os.Exit(1)
	}
}
