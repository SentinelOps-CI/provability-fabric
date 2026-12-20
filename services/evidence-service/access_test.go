// SPDX-License-Identifier: Apache-2.0

package main

import (
	"bytes"
	"crypto/rand"
	"crypto/sha256"
	"database/sql"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"net/http/httptest"
	"net/url"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/gin-gonic/gin"
	"github.com/google/uuid"
)

func evidenceTestCredential(t *testing.T, tenant string, read, write bool) (evidenceCredential, string) {
	t.Helper()
	var raw [32]byte
	if _, err := rand.Read(raw[:]); err != nil {
		t.Fatal(err)
	}
	return evidenceCredential{tenant: tenant, digest: sha256.Sum256(raw[:]), read: read, write: write},
		"Bearer " + base64.RawURLEncoding.EncodeToString(raw[:])
}

func TestEvidenceAccessConfiguration(t *testing.T) {
	credential, _ := evidenceTestCredential(t, "tenant-a", true, false)
	entry := evidenceAccessEntry{Tenant: credential.tenant, TokenSHA256: hex.EncodeToString(credential.digest[:]), Read: true}
	path := filepath.Join(t.TempDir(), "access.json")
	valid, err := json.Marshal([]evidenceAccessEntry{entry})
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, valid, 0600); err != nil {
		t.Fatal(err)
	}
	got, err := loadEvidenceAccess(path)
	if err != nil || len(got) != 1 || got[0] != credential {
		t.Fatalf("valid configuration rejected: %v", err)
	}
	duplicate, err := json.Marshal([]evidenceAccessEntry{entry, entry})
	if err != nil {
		t.Fatal(err)
	}
	for _, invalid := range []string{"[]", "null", string(duplicate), string(valid) + " true",
		strings.Replace(string(valid), "tenant-a", "../outside", 1),
		strings.Replace(string(valid), entry.TokenSHA256, "bad", 1),
		strings.Replace(string(valid), `"read":true`, `"read":false`, 1),
		strings.Replace(string(valid), `"read":true`, `"unknown":true`, 1),
		strings.Replace(string(valid), `"read":true`, `"read":false,"read":true`, 1),
		strings.Replace(string(valid), `"read":true`, `"READ":true`, 1),
		strings.Replace(string(valid), `"read":true`, `"read":null`, 1),
		strings.Replace(string(valid), `"write":false`, `"write":null`, 1),
		strings.Replace(string(valid), `,"write":false`, "", 1),
		strings.Repeat(" ", (1<<20)+1) + string(valid)} {
		if err := os.WriteFile(path, []byte(invalid), 0600); err != nil {
			t.Fatal(err)
		}
		if _, err := loadEvidenceAccess(path); err == nil {
			t.Fatal("invalid credential configuration accepted")
		}
	}
	if keys, err := loadEvidenceAccess(""); err != nil || len(keys) != 0 {
		t.Fatalf("unconfigured access is not unavailable: %v", err)
	}
}

func TestEvidenceHTTPAccessBindsTenantAndPermission(t *testing.T) {
	testEvidenceHTTPAccess(t, nil, nil)
}

func TestEvidencePostgresHTTPAccessBindsTenantAndPermission(t *testing.T) {
	admin := openDisposablePostgres(t)
	if err := (&EvidenceService{db: admin}).initializeSchema(); err != nil {
		t.Fatal(err)
	}
	role := "evidence_http_" + strings.ReplaceAll(uuid.NewString(), "-", "")
	password := uuid.NewString()
	if _, err := admin.Exec("CREATE ROLE " + role + " LOGIN NOSUPERUSER NOBYPASSRLS PASSWORD '" + password + "'"); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		if _, err := admin.Exec("DROP OWNED BY " + role + "; DROP ROLE " + role); err != nil {
			t.Errorf("remove restricted fixture role: %v", err)
		}
	})
	if _, err := admin.Exec("GRANT USAGE ON SCHEMA public TO " + role + "; GRANT SELECT, INSERT ON certificates TO " + role); err != nil {
		t.Fatal(err)
	}
	dsn, err := url.Parse(os.Getenv("EVIDENCE_TEST_DATABASE_URL"))
	if err != nil {
		t.Fatal(err)
	}
	dsn.User = url.UserPassword(role, password)
	t.Setenv("DATABASE_URL", dsn.String())
	// Deliberately unusable filesystem path: PostgreSQL is the sole backend.
	blocked := filepath.Join(t.TempDir(), "not-a-directory")
	if err := os.WriteFile(blocked, []byte("sentinel"), 0600); err != nil {
		t.Fatal(err)
	}
	t.Setenv("EVIDENCE_STORAGE_PATH", filepath.Join(blocked, "evidence"))
	t.Setenv("EVIDENCE_ACCESS_FILE", "")
	t.Setenv("EVIDENCE_TRUSTED_JWKS_URL", "")
	t.Setenv("CERT_SIGNER_BACKEND", "")
	started, err := NewEvidenceService()
	if err != nil {
		t.Fatalf("restricted runtime startup failed: %v", err)
	}
	db := started.db
	t.Cleanup(func() { _ = db.Close() })
	db.SetMaxOpenConns(1)
	db.SetMaxIdleConns(1)
	if err := db.Ping(); err != nil {
		t.Fatal(err)
	}
	var bypass bool
	if err := db.QueryRow("SELECT rolsuper OR rolbypassrls FROM pg_roles WHERE rolname = current_user").Scan(&bypass); err != nil || bypass {
		t.Fatalf("restricted role has unexpected privileges: %v", err)
	}
	testEvidenceHTTPAccess(t, db, admin)

	// The administrator is intentionally separate from the runtime identity.
	t.Setenv("DATABASE_URL", os.Getenv("EVIDENCE_TEST_DATABASE_URL"))
	if service, err := NewEvidenceService(); err == nil || service != nil {
		if service != nil && service.db != nil {
			_ = service.db.Close()
		}
		t.Fatal("privileged runtime identity was accepted")
	}
}

func testEvidenceHTTPAccess(t *testing.T, db, admin *sql.DB) {
	t.Helper()
	gin.SetMode(gin.TestMode)
	tenantA, tenantB := "access-a-"+uuid.NewString(), "access-b-"+uuid.NewString()
	a, tokenA := evidenceTestCredential(t, tenantA, true, true)
	b, tokenB := evidenceTestCredential(t, tenantB, true, true)
	reader, readToken := evidenceTestCredential(t, tenantA, true, false)
	writer, writeToken := evidenceTestCredential(t, tenantA, false, true)
	_, unknownToken := evidenceTestCredential(t, tenantA, true, true)
	service := &EvidenceService{db: db, storagePath: t.TempDir(), access: []evidenceCredential{a, b, reader, writer}}
	if db != nil {
		blocked := filepath.Join(t.TempDir(), "not-a-directory")
		if err := os.WriteFile(blocked, []byte("sentinel"), 0600); err != nil {
			t.Fatal(err)
		}
		service.storagePath = filepath.Join(blocked, "evidence")
		t.Cleanup(func() {
			data, err := os.ReadFile(blocked)
			if err != nil || string(data) != "sentinel" {
				t.Errorf("database storage modified filesystem sentinel: %v", err)
			}
		})
		t.Cleanup(func() {
			if _, err := admin.Exec("DELETE FROM certificates WHERE tenant_id IN ($1, $2)", tenantA, tenantB); err != nil {
				t.Errorf("remove disposable HTTP isolation records: %v", err)
			}
		})
	}
	router := gin.New()
	router.POST("/cert", service.storeCertHandler)
	router.POST("/search", service.searchCertsHandler)
	router.GET("/cert/:id", service.getCertHandler)
	router.POST("/packet", service.buildPacketHandler)

	call := func(method, path, token string, body interface{}, expected int) []byte {
		t.Helper()
		var data []byte
		if body != nil {
			var err error
			data, err = json.Marshal(body)
			if err != nil {
				t.Fatal(err)
			}
		}
		req := httptest.NewRequest(method, path, bytes.NewReader(data))
		req.Header.Set("Content-Type", "application/json")
		if token != "" {
			req.Header.Set("Authorization", token)
		}
		rec := httptest.NewRecorder()
		router.ServeHTTP(rec, req)
		if rec.Code != expected {
			t.Fatalf("%s %s: HTTP %d, expected %d: %s", method, path, rec.Code, expected, rec.Body.String())
		}
		return rec.Body.Bytes()
	}
	cert := func(tenant string) map[string]interface{} {
		return map[string]interface{}{
			"bundle_id": "bundle", "policy_hash": "policy", "proof_hash": "proof",
			"automata_hash": "automata", "labeler_hash": "labeler", "ni_claim": "fixture",
			"ni_monitor": "inapplicable", "sidecar_build": "fixture",
			"tenant_id": tenant, "session_id": "shared-session", "timestamp": "2026-01-01T00:00:00Z",
		}
	}
	empty := map[string]interface{}{}
	call("POST", "/cert", "", cert(tenantA), 401)
	call("POST", "/cert", unknownToken, cert(tenantA), 401)
	call("POST", "/cert", readToken, cert(tenantA), 403)
	call("POST", "/cert", tokenA, cert(tenantB), 403)
	call("POST", "/cert", tokenA, cert(tenantA), 201)
	call("POST", "/cert", tokenB, cert(tenantB), 201)

	call("POST", "/search", "", empty, 401)
	call("POST", "/search", writeToken, empty, 403)
	call("POST", "/search", readToken, map[string]string{"tenant_id": tenantB}, 403)
	for tenant, token := range map[string]string{tenantA: tokenA, tenantB: tokenB} {
		var response CertSearchResponse
		if err := json.Unmarshal(call("POST", "/search", token, empty, 200), &response); err != nil {
			t.Fatal(err)
		}
		if response.Total != 1 || len(response.Certificates) != 1 || response.Certificates[0].TenantID != tenant {
			t.Fatalf("search did not preserve tenant scope: %+v", response)
		}
		var record CertV1
		if err := json.Unmarshal(call("GET", "/cert/shared-session", token, nil, 200), &record); err != nil || record.TenantID != tenant {
			t.Fatalf("session lookup crossed tenant scope: %v", err)
		}
	}
	call("GET", "/cert/shared-session", "", nil, 401)
	call("POST", "/packet", tokenA, map[string]string{"tenant_id": tenantB}, 403)
	var packet CompliancePacket
	if err := json.Unmarshal(call("POST", "/packet", readToken, empty, 200), &packet); err != nil ||
		packet.TenantID != tenantA || len(packet.Certificates) != 1 || packet.Certificates[0].TenantID != tenantA {
		t.Fatalf("packet did not preserve tenant scope: %v", err)
	}
	if !strings.Contains(packet.Conformance, "Policy \"policy\"") ||
		!strings.Contains(packet.Conformance, "Recorded accept rate:") ||
		strings.Contains(packet.Conformance, "Compliance Rate:") {
		t.Fatal("diagnostic misrepresents or truncates recorded assertions")
	}
	if db != nil {
		// Both tenants' rows exist in the real database. Introduce a
		// deliberately inconsistent stored record and require a failed query.
		var count int
		if err := db.QueryRow("SELECT COUNT(*) FROM certificates").Scan(&count); err != nil || count != 0 {
			t.Fatalf("tenant escaped transaction into pooled connection: count=%d err=%v", count, err)
		}
		for _, mutation := range []struct{ field, bad, good string }{
			{"tenant_id", tenantB, tenantA},
			{"session_id", "wrong-session", "shared-session"},
			{"policy_hash", "wrong-policy", "policy"},
			{"ni_monitor", "deny", "inapplicable"},
		} {
			if _, err := admin.Exec("UPDATE public.certificates SET cert_data = jsonb_set(cert_data, ARRAY[$1::text], to_jsonb($2::text)) WHERE tenant_id = $3", mutation.field, mutation.bad, tenantA); err != nil {
				t.Fatal(err)
			}
			call("POST", "/search", tokenA, empty, 500)
			call("GET", "/cert/shared-session", tokenA, nil, 500)
			call("POST", "/packet", tokenA, empty, 500)
			if _, err := admin.Exec("UPDATE public.certificates SET cert_data = jsonb_set(cert_data, ARRAY[$1::text], to_jsonb($2::text)) WHERE tenant_id = $3", mutation.field, mutation.good, tenantA); err != nil {
				t.Fatal(err)
			}
			call("POST", "/search", tokenA, empty, 200)
		}
	}
	service.signer = controlledSigner{}
	call("POST", "/cert", tokenA, cert(tenantA), 503)
	service.access = nil
	call("POST", "/search", tokenA, empty, 503)
}

func TestUnsignedCertificateIngressRejectsAmbiguousClaims(t *testing.T) {
	gin.SetMode(gin.TestMode)
	credential, token := evidenceTestCredential(t, "tenant-a", true, true)
	service := &EvidenceService{storagePath: t.TempDir(), access: []evidenceCredential{credential}}
	router := gin.New()
	router.POST("/cert", service.storeCertHandler)
	router.POST("/search", service.searchCertsHandler)
	valid := `{"bundle_id":"bundle","policy_hash":"policy","proof_hash":"proof","automata_hash":"automata","labeler_hash":"labeler","ni_claim":"fixture","ni_monitor":"accept","sidecar_build":"fixture","tenant_id":"tenant-a","session_id":"fixture","timestamp":"2026-01-01T00:00:00Z"}`
	extra := func(field string) string { return strings.TrimSuffix(valid, "}") + "," + field + "}" }
	call := func(path, body string, status int) []byte {
		t.Helper()
		req := httptest.NewRequest("POST", path, strings.NewReader(body))
		req.Header.Set("Content-Type", "application/json")
		req.Header.Set("Authorization", token)
		rec := httptest.NewRecorder()
		router.ServeHTTP(rec, req)
		if rec.Code != status {
			t.Fatalf("%s returned %d, expected %d: %s", path, rec.Code, status, rec.Body.String())
		}
		return rec.Body.Bytes()
	}
	for _, tc := range []struct{ name, body string }{
		{"duplicate tenant", extra(`"tenant_id":"tenant-a"`)},
		{"case alias", extra(`"TENANT_ID":"tenant-a"`)},
		{"unknown claim", extra(`"trusted":true`)},
		{"trailing object", valid + " {}"},
		{"null optional boolean", extra(`"path_witness_ok":null`)},
		{"extension duplicate", extra(`"extensions":{"x":1,"x":2}`)},
		{"extension numeric precision loss", extra(`"extensions":{"x":9007199254740993}`)},
		{"morph alias", extra(`"morph":{"BASE_IMAGE":"fixture"}`)},
		{"morph null", extra(`"morph":{"base_image":null}`)},
		{"wrong boolean type", extra(`"path_witness_ok":"true"`)},
		{"pre-signed assertion", extra(`"sig":"unverified"`)},
		{"oversized body", strings.Repeat(" ", maxEvidenceJSONBytes+1) + valid},
	} {
		t.Run(tc.name, func(t *testing.T) { call("/cert", tc.body, 400) })
	}
	var result CertSearchResponse
	if err := json.Unmarshal(call("/search", "{}", 200), &result); err != nil || result.Total != 0 {
		t.Fatalf("rejected submissions changed storage: total=%d err=%v", result.Total, err)
	}
	call("/cert", extra(`"extensions":{"measurement":1.25},"morph":{"base_image":"fixture"}`), 201)
	if err := json.Unmarshal(call("/search", "{}", 200), &result); err != nil ||
		result.Total != 1 || len(result.Certificates) != 1 || result.Certificates[0].Sig != "" {
		t.Fatalf("valid unsigned submission not preserved: total=%d err=%v", result.Total, err)
	}
}

func TestSearchAndPacketRejectAmbiguousFilters(t *testing.T) {
	gin.SetMode(gin.TestMode)
	credential, token := evidenceTestCredential(t, "tenant-a", true, false)
	service := &EvidenceService{storagePath: t.TempDir(), access: []evidenceCredential{credential}}
	router := gin.New()
	router.POST("/search", service.searchCertsHandler)
	router.POST("/packet", service.buildPacketHandler)
	for _, path := range []string{"/search", "/packet"} {
		for _, body := range []string{
			`{"tenant_id":"tenant-b","tenant_id":"tenant-a"}`,
			`{"TENANT_ID":"tenant-a"}`, `{"tenant_id":null}`,
			`{"limit":null}`, `{"limit":-1}`, `{"offset":-1}`,
			`{"limit":1.5}`, `{"unknown":true}`, `{} {}`,
			`{"ni_monitor":"unsupported"}`,
			`{"start_time":"2026-02-01T00:00:00Z","end_time":"2026-01-01T00:00:00Z"}`,
			strings.Repeat(" ", maxEvidenceSearchBytes+1) + "{}",
		} {
			req := httptest.NewRequest("POST", path, strings.NewReader(body))
			req.Header.Set("Content-Type", "application/json")
			req.Header.Set("Authorization", token)
			rec := httptest.NewRecorder()
			router.ServeHTTP(rec, req)
			if rec.Code != 400 {
				t.Fatalf("%s accepted malformed filter: HTTP %d", path, rec.Code)
			}
		}
		req := httptest.NewRequest("POST", path, strings.NewReader(`{"limit":1}`))
		req.Header.Set("Authorization", token)
		rec := httptest.NewRecorder()
		router.ServeHTTP(rec, req)
		if rec.Code != 200 {
			t.Fatalf("%s rejected valid filter: HTTP %d: %s", path, rec.Code, rec.Body.String())
		}
	}
}
