// SPDX-License-Identifier: Apache-2.0
package cmd_test

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// All fixtures are local. The pinned source identity is the fixture's test
// revision, not an attestation about the checkout running the suite.
func invoke(t *testing.T, wantSuccess bool, args ...string) string {
	t.Helper()
	cmd := cliCommand(args...)
	cmd.Dir = pfDir(t)
	cmd.Env = pfCLIEnv("PF_SOURCE_COMMIT=0f659b90c80c46a6bbfd51b0d37ea723b032fb9d", "PCS_CORE_PATH="+t.TempDir())
	out, err := cmd.CombinedOutput()
	if (err == nil) != wantSuccess {
		t.Fatalf("%v: %v: %.1400s", args, err, out)
	}
	if !wantSuccess && (cmd.ProcessState == nil || cmd.ProcessState.ExitCode() != 1 || strings.Contains(string(out), "panic:")) {
		t.Fatalf("unexpected failure: %s", out)
	}
	return string(out)
}
func TestAdmissionArtifacts(t *testing.T) {
	root := repoRoot(t)
	out, err := os.MkdirTemp(root, "cli-admission-")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { os.RemoveAll(out) })
	cases := filepath.Join(root, "benchmarks/admission/labtrust_qc_release")
	registry := filepath.Join(root, "tests/pcs/fixtures/labtrust-release/artifact_registry.json")
	invoke(t, false, "benchmark", "admission")
	invoke(t, false, "benchmark", "admission", "missing")
	for _, flag := range []string{"--json-summary", "--json", ""} {
		args := []string{"benchmark", "admission", cases, "--registry", registry, "--out", out, "--validate", "--run-id", "cli-regression"}
		if flag != "" {
			args = append(args, flag)
		}
		got := invoke(t, true, args...)
		if flag != "" && !json.Valid([]byte(got)) {
			t.Fatalf("invalid %s output: %.150s", flag, got)
		}
		if flag == "" && !strings.Contains(got, "run_id: cli-regression") {
			t.Fatal(got)
		}
	}
	invoke(t, true, "validate", "benchmark-bundle", out)
	invoke(t, true, "validate", "benchmark-artifact", filepath.Join(out, "benchmark_run.v0.json"))
	invoke(t, false, "validate", "benchmark-bundle", out, "--pcs-core", t.TempDir())
	invoke(t, false, "validate", "benchmark-bundle", "missing")
	invoke(t, false, "validate", "benchmark-artifact", "missing.json")
}
func TestClaimExport(t *testing.T) {
	root := repoRoot(t)
	bundle := filepath.Join(root, "tests/pcs/fixtures/labtrust/science_claim_bundle.certified.json")
	report := filepath.Join(t.TempDir(), "chain.json")
	invoke(t, true, "validate", "science-claim", bundle)
	invoke(t, true, "verify", "science-claim", bundle, "--release-chain-result", report)
	invoke(t, true, "validate", "release-chain-result", report)
	invoke(t, false, "verify", "science-claim", bundle, "--release-chain-result", t.TempDir())
	for _, sub := range []string{"verify", "inspect", "validate", "migrate"} {
		invoke(t, false, sub, "science-claim", "absent.json")
	}
}

func TestClaimFormats(t *testing.T) {
	base := filepath.Join(repoRoot(t), "tests", "pcs")
	bundle := filepath.Join(base, "fixtures", "labtrust", "science_claim_bundle.certified.json")
	signed := filepath.Join(t.TempDir(), "signed.json")
	out := invoke(t, true, "sign", "science-claim", bundle, "--out", signed, "--json")
	if !json.Valid([]byte(out)) {
		t.Fatal("signing output was not JSON")
	}
	for _, extra := range [][]string{nil, {"--reverify"}} {
		args := []string{"inspect", "science-claim", signed, "--json"}
		data := invoke(t, true, append(args, extra...)...)
		if !json.Valid([]byte(data)) {
			t.Fatal("invalid inspection JSON")
		}
	}
	legacy := filepath.Join(base, "invalid_legacy_singular_runtime_receipt.json")
	if !json.Valid([]byte(invoke(t, true, "migrate", "science-claim", legacy))) {
		t.Fatal("invalid migration output")
	}
	report := filepath.Join(t.TempDir(), "report.json")
	chain := filepath.Join(t.TempDir(), "chain.json")
	invoke(t, true, "verify", "science-claim", bundle, "--out", report, "--release-chain-result", chain)
	invoke(t, true, "explain", "failure", report)
	if !strings.Contains(invoke(t, false, "explain", "release-chain", chain), "certificate_id_mismatch") {
		t.Fatal("missing chain diagnosis")
	}
	bad := filepath.Join(base, "fixtures", "labtrust-release", "invalid_mismatched_trace_hash.json")
	invoke(t, false, "verify", "science-claim", bad, "--out", report, "--release-chain-result", chain)
	for _, tc := range [][]string{{"failure", report}, {"release-chain", chain}} {
		got := invoke(t, false, "explain", tc[0], tc[1], "--json")
		if !strings.Contains(got, "{") {
			t.Errorf("missing JSON explanation: %s", got)
		}
	}
}
func TestInvalidInputs(t *testing.T) {
	invalid := filepath.Join(t.TempDir(), "invalid.json")
	if err := os.WriteFile(invalid, []byte("{"), 0600); err != nil {
		t.Fatal(err)
	}
	for _, file := range []string{"absent.json", invalid} {
		for _, kind := range []string{"verification-result", "signed-science-claim", "handoff-manifest", "release-manifest", "artifact-registry", "release-chain-result", "science-claim"} {
			got := invoke(t, false, "validate", kind, file)
			if strings.Contains(got, "unknown command") {
				t.Fatal(got)
			}
		}
		for _, kind := range []string{"failure", "release-chain"} {
			invoke(t, false, "explain", kind, file)
		}
		invoke(t, false, "sign", "science-claim", file, "--out", filepath.Join(t.TempDir(), "out.json"))
		invoke(t, false, "verify", "release-chain", "--manifest", file)
	}
	invoke(t, false, "verify", "release-chain")
	invoke(t, false, "verify", "release-chain", "--manifest", invalid, "--local-dev", "--release-mode")
}
