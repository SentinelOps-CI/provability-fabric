// SPDX-License-Identifier: Apache-2.0

package main

import (
	"bytes"
	"encoding/base64"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/url"
	"os"
	"strings"
	"time"
)

const evidenceSearchPath = "/api/v1/evidence/search"
const maxEvidenceSearchResponse = 4 * 1024 * 1024

// evidenceSearchURL admits an explicitly selected service origin only.
func evidenceSearchURL(origin string, allowLoopbackHTTP bool) (*url.URL, error) {
	u, err := url.Parse(origin)
	if err != nil || u.Hostname() == "" || u.User != nil || u.RawQuery != "" ||
		u.ForceQuery || u.Fragment != "" || u.RawPath != "" || u.Opaque != "" ||
		(u.Path != "" && u.Path != "/") || strings.ContainsAny(origin, "\\ \t\r\n#") {
		return nil, fmt.Errorf("invalid evidence service origin")
	}
	if u.Scheme != "https" && !(allowLoopbackHTTP && u.Scheme == "http" &&
		(u.Hostname() == "127.0.0.1" || u.Hostname() == "::1")) {
		return nil, fmt.Errorf("evidence service requires HTTPS or explicitly permitted literal loopback HTTP")
	}
	u.Path = evidenceSearchPath
	return u, nil
}

// The credential file and its parent directory must be operator-controlled.
// Accept one canonical unpadded base64url encoding of 32 bytes, optionally
// followed by a single LF. Never include the file contents in an error.
func readEvidenceCredential(path string) (string, error) {
	if path == "" {
		return "", fmt.Errorf("evidence credential file is required")
	}
	info, err := os.Stat(path)
	if err != nil || !info.Mode().IsRegular() {
		return "", fmt.Errorf("evidence credential file is unavailable or not regular")
	}
	file, err := os.Open(path)
	if err != nil {
		return "", fmt.Errorf("evidence credential file cannot be opened")
	}
	defer file.Close()
	info, err = file.Stat()
	if err != nil || !info.Mode().IsRegular() {
		return "", fmt.Errorf("evidence credential file is not regular")
	}
	raw, err := io.ReadAll(io.LimitReader(file, 45))
	if err != nil || len(raw) > 44 {
		return "", fmt.Errorf("invalid evidence credential file")
	}
	token := strings.TrimSuffix(string(raw), "\n")
	decoded, err := base64.RawURLEncoding.DecodeString(token)
	if err != nil || len(decoded) != 32 || base64.RawURLEncoding.EncodeToString(decoded) != token {
		return "", fmt.Errorf("invalid evidence credential encoding")
	}
	return token, nil
}

func callAuthenticatedEvidenceSearch(origin, credentialFile string, allowLoopbackHTTP bool, data interface{}) (map[string]interface{}, error) {
	endpoint, err := evidenceSearchURL(origin, allowLoopbackHTTP)
	if err != nil {
		return nil, err
	}
	token, err := readEvidenceCredential(credentialFile)
	if err != nil {
		return nil, err
	}
	payload, err := json.Marshal(data)
	if err != nil {
		return nil, fmt.Errorf("invalid evidence search request")
	}
	req, err := http.NewRequest(http.MethodPost, endpoint.String(), bytes.NewReader(payload))
	if err != nil {
		return nil, fmt.Errorf("cannot construct evidence search request")
	}
	req.Header.Set("Content-Type", "application/json")
	req.Header.Set("Authorization", "Bearer "+token)
	transport := http.DefaultTransport.(*http.Transport).Clone()
	transport.Proxy = nil
	defer transport.CloseIdleConnections()
	client := &http.Client{
		Transport: transport,
		Timeout: 30 * time.Second,
		CheckRedirect: func(_ *http.Request, _ []*http.Request) error { return http.ErrUseLastResponse },
	}
	resp, err := client.Do(req)
	if err != nil {
		return nil, fmt.Errorf("authenticated evidence search transport failed")
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusOK {
		return nil, fmt.Errorf("evidence search rejected: HTTP %d", resp.StatusCode)
	}
	raw, err := io.ReadAll(io.LimitReader(resp.Body, maxEvidenceSearchResponse+1))
	if err != nil || len(raw) > maxEvidenceSearchResponse {
		return nil, fmt.Errorf("evidence search response unavailable or oversized")
	}
	var result map[string]interface{}
	if err := json.Unmarshal(raw, &result); err != nil || result == nil {
		return nil, fmt.Errorf("invalid evidence search JSON response")
	}
	return result, nil
}
