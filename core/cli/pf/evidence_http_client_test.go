// SPDX-License-Identifier: Apache-2.0

package main

import (
	"encoding/base64"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"sync/atomic"
	"testing"
)

func evidenceFixtureCredential(t *testing.T) (string, string) {
	t.Helper()
	token := base64.RawURLEncoding.EncodeToString(make([]byte, 32))
	path := filepath.Join(t.TempDir(), "credential")
	if err := os.WriteFile(path, []byte(token+"\n"), 0600); err != nil {
		t.Fatal(err)
	}
	return path, token
}

func TestEvidenceSearchOrigin(t *testing.T) {
	for _, origin := range []string{"", "http://example.com", "http://localhost:8004", "https://user:pass@example.com", "https://example.com/path", "https://example.com?x=1", "https://example.com/#", "https://example.com/%2f", "https://example.com\\evil"} {
		if _, err := evidenceSearchURL(origin, true); err == nil {
			t.Errorf("accepted origin %q", origin)
		}
	}
	if _, err := evidenceSearchURL("http://127.0.0.1:8004", false); err == nil {
		t.Fatal("accepted implicit HTTP")
	}
	for _, origin := range []string{"https://example.com", "http://127.0.0.1:8004", "http://[::1]:8004/"} {
		u, err := evidenceSearchURL(origin, true)
		if err != nil || u.Path != evidenceSearchPath {
			t.Fatalf("origin %q: %v %v", origin, u, err)
		}
	}
}

func TestEvidenceCredentialFile(t *testing.T) {
	path, token := evidenceFixtureCredential(t)
	if actual, err := readEvidenceCredential(path); err != nil || actual != token {
		t.Fatalf("valid credential rejected: %v", err)
	}
	for _, bad := range []string{"", token+"=", token+"\n\n", " "+token, strings.Repeat("x", 4096)} {
		if err := os.WriteFile(path, []byte(bad), 0600); err != nil {
			t.Fatal(err)
		}
		if _, err := readEvidenceCredential(path); err == nil {
			t.Fatal("accepted malformed credential")
		}
	}
	if _, err := readEvidenceCredential(t.TempDir()); err == nil {
		t.Fatal("accepted directory")
	}
}

func TestEvidenceSearchAuthenticatedHTTP(t *testing.T) {
	path, token := evidenceFixtureCredential(t)
	var hits atomic.Int32
	server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		hits.Add(1)
		if r.Method != http.MethodPost || r.URL.Path != evidenceSearchPath || r.Header.Get("Authorization") != "Bearer "+token {
			t.Error("unexpected authenticated request")
			w.WriteHeader(http.StatusForbidden)
			return
		}
		w.Header().Set("Content-Type", "application/json")
		_, _ = w.Write([]byte(`{"certificates":[],"total":0}`))
	}))
	defer server.Close()
	result, err := callAuthenticatedEvidenceSearch(server.URL, path, true, map[string]int{"limit": 10})
	if err != nil || result["total"] != float64(0) || hits.Load() != 1 {
		t.Fatalf("authenticated search failed: %v", err)
	}
	if _, err := callAuthenticatedEvidenceSearch(server.URL, path, false, nil); err == nil || hits.Load() != 1 {
		t.Fatal("implicit HTTP reached service")
	}
}

func TestEvidenceSearchRejectsRedirectAndErrors(t *testing.T) {
	path, _ := evidenceFixtureCredential(t)
	var redirected atomic.Int32
	target := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		redirected.Add(1)
		w.WriteHeader(http.StatusOK)
	}))
	defer target.Close()
	for _, status := range []int{301, 302, 307, 308, 401, 403, 500} {
		server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			w.Header().Set("Location", target.URL)
			w.WriteHeader(status)
		}))
		_, err := callAuthenticatedEvidenceSearch(server.URL, path, true, nil)
		server.Close()
		if err == nil || redirected.Load() != 0 {
			t.Fatalf("accepted status or followed redirect: %d", status)
		}
	}
}

func TestEvidenceSearchRejectsInvalidResponse(t *testing.T) {
	path, _ := evidenceFixtureCredential(t)
	for _, body := range []string{"null", "{} {}", strings.Repeat("x", maxEvidenceSearchResponse+1)} {
		server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) {
			_, _ = w.Write([]byte(body))
		}))
		_, err := callAuthenticatedEvidenceSearch(server.URL, path, true, nil)
		server.Close()
		if err == nil {
			t.Fatal("accepted invalid response")
		}
	}
}
