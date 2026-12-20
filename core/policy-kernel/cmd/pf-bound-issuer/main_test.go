// SPDX-License-Identifier: Apache-2.0
//go:build linux

package main

import (
	"bytes"
	"crypto/ed25519"
	"crypto/rand"
	"crypto/x509"
	"encoding/hex"
	"encoding/json"
	"encoding/pem"
	"os"
	"path/filepath"
	"testing"
)

func TestReadOwnedRejectsUnsafeFiles(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir,"key")
	uid := uint32(os.Geteuid())
	if err := os.WriteFile(path, []byte("fixture"),0600); err != nil { t.Fatal(err) }
	if raw, err := readOwned(path,uid,0600,32); err != nil || string(raw)!="fixture" {
		t.Fatal("private file rejected")
	}
	if _, err := readOwned(path,uid,0600,3); err == nil { t.Fatal("oversized file accepted") }
	link := filepath.Join(dir,"link")
	if err := os.Symlink(path,link); err != nil { t.Fatal(err) }
	if _, err := readOwned(link,uid,0600,32); err == nil { t.Fatal("symlink accepted") }
	if err := os.Remove(link); err != nil { t.Fatal(err) }
	if err := os.Link(path,link); err != nil { t.Fatal(err) }
	if _, err := readOwned(path,uid,0600,32); err == nil { t.Fatal("hardlink accepted") }
	if err := os.Remove(link); err != nil { t.Fatal(err) }
	if err := os.Chmod(path,0644); err != nil { t.Fatal(err) }
	if _, err := readOwned(path,uid,0600,32); err == nil { t.Fatal("public key file accepted") }
	if _, err := readOwned(dir,uid,0600,32); err == nil { t.Fatal("directory accepted") }
}

func TestSignerRequiresPinnedEd25519Key(t *testing.T) {
	pub, key, err := ed25519.GenerateKey(rand.Reader)
	if err != nil { t.Fatal(err) }
	der,err := x509.MarshalPKCS8PrivateKey(key)
	if err != nil { t.Fatal(err) }
	raw := pem.EncodeToMemory(&pem.Block{Type:"PRIVATE KEY",Bytes:der})
	pin := hex.EncodeToString(pub)
	got,err := parseSigner(raw,pin)
	if err != nil || !bytes.Equal(got,key) { t.Fatal("valid signer rejected") }
	other,_,err := ed25519.GenerateKey(rand.Reader)
	if err != nil { t.Fatal(err) }
	for _,p := range []string{"",hex.EncodeToString(other)} {
		if _,err := parseSigner(raw,p); err==nil { t.Fatal("wrong pin accepted") }
	}
	if _,err := parseSigner(append(append([]byte{},raw...),raw...),pin); err==nil { t.Fatal("multiple keys accepted") }
}

func TestConfigRejectsAmbiguousFields(t *testing.T) {
	cfg := config{PlanFile:"/trusted/plan",KeyFile:"/trusted/key",Socket:"/trusted/socket",BrokerUID:12345}
	raw,err := json.Marshal(cfg)
	if err != nil { t.Fatal(err) }
	if _,err := decodeConfig(raw); err!=nil { t.Fatal(err) }
	for _,bad := range [][]byte{
		append([]byte(`{"broker_uid":12345,`),raw[1:]...),
		append([]byte(`{"unknown":1,`),raw[1:]...),
		bytes.Replace(raw,[]byte(`"broker_uid"`),[]byte(`"BROKER_UID"`),1),
		bytes.Replace(raw,[]byte(`/trusted/plan`),[]byte(`/trusted/../plan`),1),
	} {
		if _,err := decodeConfig(bad); err==nil { t.Fatal("ambiguous configuration accepted") }
	}
}

func TestSocketRefusesExistingPath(t *testing.T) {
	// Go's testing directory permissions are not the issuer provisioning contract.
	dir := t.TempDir()
	path := filepath.Join(dir,"approval.sock")
	uid := uint32(os.Geteuid())
	if err:=os.Chmod(dir,0755); err!=nil { t.Fatal(err) }
	if l,err:=listen(path,uid); err==nil {
		l.Close()
		t.Fatal("public socket directory accepted")
	} else if err.Error()!="unsafe issuer socket directory" {
		t.Fatal("wrong refusal boundary:",err)
	}
	if err:=os.Chmod(dir,0700); err!=nil { t.Fatal(err) }
	if err:=os.WriteFile(path,[]byte("preserve"),0600); err!=nil { t.Fatal(err) }
	if l,err:=listen(path,uid); err==nil {
		l.Close()
		t.Fatal("existing path accepted")
	} else if err.Error()!="approval socket path already exists or unavailable" {
		t.Fatal("wrong refusal boundary:",err)
	}
	raw,err:=os.ReadFile(path)
	if err!=nil || string(raw)!="preserve" { t.Fatal("existing path modified") }
	if err:=os.Remove(path); err!=nil { t.Fatal(err) }
	l,err:=listen(path,uid)
	if err!=nil { t.Fatal(err) }
	if err:=l.Close(); err!=nil { t.Fatal(err) }
}
