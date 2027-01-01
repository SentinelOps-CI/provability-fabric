// SPDX-License-Identifier: Apache-2.0
package main

import (
	"encoding/json"
	"fmt"
	"github.com/spf13/cobra"
	"math"
	"net/http"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"
)

func TestConfigurationAndDoctor(t *testing.T) {
	sandbox(t)
	for _, key := range []string{"SO_REPLAY__LOWVIEW_MIN", "SO_EVIDENCE__EMIT", "SO_EGRESS_PROFILE"} {
		t.Setenv(key, "")
		must(t, os.Unsetenv(key))
	}
	for _, args := range []string{"", "--json"} {
		reject(t, execute(doctorCmd(), args))
	}
	for _, raw := range []string{"[", "{}", "egress_profile: ''", "replay: {lowview_min: 2}", "evidence: {}\nreplay: {}", "evidence: [bad]"} {
		put(t, "sentinelops.yml", raw)
		_, err := LoadAndValidateConfig("")
		reject(t, err)
	}
	for _, args := range []string{"", "--json"} {
		reject(t, execute(doctorCmd(), args))
	}
	for _, raw := range []string{`{"replay":2,"evidence":2}`, `{"replay":{"lowview_min":"bad"},"evidence":{"emit":"bad"}}`} {
		var doc map[string]any
		must(t, json.Unmarshal([]byte(raw), &doc))
		v := validateAgainstSchema(doc)
		if v == nil || len(v.Errors) != 3 {
			t.Fatal(v)
		}
	}
	put(t, "sentinelops.yml", "egress_profile: strict\nevidence: {emit: true}\nreplay: {lowview_min: 0.9}")
	for _, args := range []string{"", "--json"} {
		runOK(t, doctorCmd(), args)
	}
	t.Setenv("SO_EGRESS_PROFILE", "restricted")
	t.Setenv("SO_REPLAY__LOWVIEW_MIN", "0.85")
	t.Setenv("SO_EVIDENCE__EMIT", "false")
	cfg, err := LoadAndValidateConfig("sentinelops.yml")
	must(t, err)
	if cfg.Config.Evidence.Emit || cfg.Config.Replay.LowViewMin != .85 || cfg.Config.EgressProfile != "restricted" {
		t.Fatal(cfg)
	}
	if len(validateSemantics(&SentinelOpsConfig{})) != 2 {
		t.Fatal("missing semantic errors")
	}
	if !filepath.IsAbs(absPath(".")) || absPath(absPath(".")) != absPath(".") {
		t.Fatal("path normalization")
	}
}
func TestArchiveAndExecution(t *testing.T) {
	sandbox(t)
	runOK(t, auditCmd(), "--offline")
	reject(t, verifyTarGzArchive("missing"))
	reject(t, createTarGzArchive("missing", "bad"))
	put(t, "bad", "not gzip")
	reject(t, verifyTarGzArchive("bad"))
	reject(t, execute(bundleShowIdCmd(), "missing"))
	reject(t, execute(runCmd(), "--bundle agent"))
	put(t, "agent/spec.json", "{")
	_, err := parseBundleSpec("agent")
	reject(t, err)
	put(t, "agent/spec.json", `{"name":"agent"}`)
	s, err := parseBundleSpec("agent")
	must(t, err)
	if s.Name != "agent" {
		t.Fatal(s)
	}
	put(t, "agent/spec.yaml", "[")
	_, err = parseBundleSpec("agent")
	reject(t, err)
	put(t, "agent/spec.yaml", "name: agent\ntools:\n  - name: test\n")
	put(t, "agent/sub/data", "content")
	runOK(t, bundleCmd(), "pack agent --out bundle.tgz")
	runOK(t, bundleCmd(), "verify bundle.tgz")
	runOK(t, bundleCmd(), "show-id bundle.tgz")
	h, e := calculateBundleHash("bundle.tgz")
	must(t, e)
	if !isCapsuleHash(h) {
		t.Fatal(h)
	}
	runOK(t, runCmd(), "--bundle agent --seed 42 --record-fixtures")
	path := "fixtures/fixture_42.json"
	f, e := loadExecutionFixture(path)
	must(t, e)
	if f.ToolsExecuted != 1 || f.Seed != 42 || f.Duration <= 0 {
		t.Fatal(f)
	}
	runOK(t, runCmd(), "--bundle agent --replay --fixture-path "+path+" --drift-threshold 10000000")
	reject(t, execute(runCmd(), "--replay"))
	reject(t, execute(runCmd(), "--replay --fixture-path bad"))
	for _, threshold := range []float64{-1, math.Inf(1), math.NaN()} {
		_, e := detectExecutionDrift(f, &ExecutionResult{}, threshold)
		reject(t, e)
	}
	d, e := detectExecutionDrift(f, &ExecutionResult{Duration: f.Duration * 2}, .01)
	must(t, e)
	if !d.DriftDetected {
		t.Fatal("missed duration drift")
	}
	put(t, "fixtures/invalid.json", "{")
	runOK(t, auditCmd(), "--offline")
}

func TestLedgerResponses(t *testing.T) {
	sandbox(t)
	const hash = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
	url := serve(t, func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path != "/graphql" || r.Method != "POST" {
			t.Error(r.URL)
		}
		fmt.Fprint(w, `{"data":{"capsule":{"hash":"A","reason":"review","riskScore":0.2},"auditLogs":[{"action":"read"}],"hashChain":[{"hash":"A","previousHash":"","verified":true},{"hash":"B","previousHash":"A","verified":true}]}}`)
	})
	runOK(t, auditCmd(), "--ledger-url "+url+" --verify-chain --query logs --output results")
	if !json.Valid([]byte(read(t, "results"))) {
		t.Fatal("invalid audit export")
	}
	for _, args := range []string{"", " --json"} {
		runOK(t, riskscoreCmd(), hash+" --ledger-url "+url+args)
	}
	reject(t, verifyChainIntegrity([]any{map[string]any{"previousHash": "missing", "hash": "A"}, map[string]any{"previousHash": "B"}}))
	for _, response := range []string{"bad", `{"errors":[{"message":"refused"}]}`} {
		bad := serve(t, func(w http.ResponseWriter, r *http.Request) { fmt.Fprint(w, response) })
		reject(t, queryCapsuleRisk(hash, bad, false))
		reject(t, queryLedger(bad, "logs", ""))
	}
	reject(t, queryCapsuleRisk(hash, ":", false))
	reject(t, queryLedger(":", "logs", ""))
	reject(t, verifyHashChainIntegrity(":"))
}

func TestCommandPreviews(t *testing.T) {
	sandbox(t)
	dryRun = true
	t.Cleanup(func() { dryRun = false })
	for _, tc := range []struct {
		cmd  *cobra.Command
		args string
	}{
		{initCmd(), "agent"}, {lintCmd(), ""}, {signCmd(), ""}, {checkTraceCmd(), ""}, {watchCmd(), "missing"}, {riskscoreCmd(), "x"},
		{createTenantCmd(), "x --auth0-domain d --client-id id --client-secret fake"},
		{bundlePackCmd(), "missing"}, {bundleVerifyCmd(), "missing"}, {bundleShowIdCmd(), "missing"}, {runCmd(), ""}, {auditCmd(), ""}, {performanceCmd(), ""},
		{policyCompileCmd(), "--in missing"}, {policyProveCmd(), ""}, {policyBuildCmd(), ""}, {deployCmd(), ""}, {certVerifyCmd(), "missing"},
		{replayRunCmd(), "--file missing"}, {replayStatusCmdNew(), "--id id"}, {replayRunCmdOriginal(), "id"}, {replayStatusCmd(), "id"},
		{epochRotateCmd(), ""}, {epochStatusCmd(), ""}, {packetMakeCmd(), "id"}, {unifiedDeployCmd(), ""}, {unifiedPacketCmd(), ""}, {unifiedCertCmd(), "missing"},
		{traceRunCmd(), "--trace missing"}, {traceReportCmd(), "--in missing"}, {traceCompareLowViewCmd(), "--in missing"},
	} {
		runOK(t, tc.cmd, tc.args)
	}
	entries, e := os.ReadDir(".")
	must(t, e)
	if len(entries) != 0 {
		t.Fatalf("preview created %v", entries)
	}
}

func TestLocalTools(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX test executables")
	}
	sandbox(t)
	bin := filepath.Join(t.TempDir(), "bin")
	t.Setenv("TOOL_LOG", filepath.Join(bin, "log"))
	t.Setenv("PATH", bin)
	runOK(t, listTenantsCmd(), "")
	reject(t, execute(watchCmd(), "missing"))
	reject(t, execute(lintCmd(), ""))
	reject(t, execute(signCmd(), ""))
	reject(t, signBundleWithCosign("a", "key", ""))
	reject(t, verifyBundleSignatureWithCosign("a", "key"))
	reject(t, runK6PerformanceTest("a", ""))
	sendNotification(false)
	sendNotification(true)
	put(t, "spec-templates/v1/test/spec.yaml", "ok")
	put(t, "spec-templates/v1/test/lakefile.lean", "ok")
	runOK(t, initCmd(), "a --json")
	runOK(t, initCmd(), "b")
	if read(t, "bundles/a/test/spec.yaml") != "ok" {
		t.Fatal("template not copied")
	}
	runOK(t, checkTraceCmd(), "")
	reject(t, runLint("bundles/a"))
	reject(t, runBuild("bundles/a"))
	for _, name := range []string{"cosign", "spectral", "lake", "notify-send", "k6", "python3", "bash"} {
		path := filepath.Join(bin, name)
		put(t, path, "#!/bin/sh\necho \"$0 $*\" >> \"$TOOL_LOG\"\n")
		must(t, os.Chmod(path, 0700))
	}
	runOK(t, lintCmd(), "")
	runOK(t, signCmd(), "")
	must(t, runLintAndNotify("bundles/a"))
	runOK(t, tenantCmd(), "create a --auth0-domain example.invalid --client-id id --client-secret fake")
	runOK(t, tenantCmd(), "list")
	var bundle OnboardingBundle
	must(t, json.Unmarshal([]byte(read(t, "tenants/a/tenant.json")), &bundle))
	if bundle.Tenant.Namespace != "tenant-a" || len(bundle.K8sManifests) == 0 {
		t.Fatal(bundle.Tenant.Namespace)
	}
	runOK(t, bundlePackCmd(), "bundles/a --out a.tgz --sign --key key --password fake")
	reject(t, verifyBundleSignatureWithCosign("a.tgz", "key"))
	put(t, "a.tgz.sig", "fixture")
	runOK(t, bundleVerifyCmd(), "a.tgz --require-transparency --key key")
	must(t, runK6PerformanceTest("job", "out"))
	log := read(t, os.Getenv("TOOL_LOG"))
	for _, arg := range []string{"sign-blob", "verify-blob", "spectral lint", "lake build", "k6 run"} {
		if !strings.Contains(log, arg) {
			t.Error(arg, log)
		}
	}
}

func TestSimulatedMetrics(t *testing.T) {
	sandbox(t)
	runOK(t, performanceCmd(), "--duration 1 --concurrency 15 --measure-sidecar --output report.json")
	if !json.Valid([]byte(read(t, "report.json"))) {
		t.Fatal("invalid report")
	}
	original := ExecutionFixture{Duration: time.Second, MemoryUsageMB: 1}
	d, e := detectExecutionDrift(&original, &ExecutionResult{Duration: time.Second, MemoryUsageMB: 1}, 0)
	must(t, e)
	if d.DriftDetected {
		t.Fatal("identical inputs drifted")
	}
}

func TestAuditAndFileFailures(t *testing.T) {
	sandbox(t)
	must(t, os.Mkdir("fixtures", 0700))
	must(t, performOfflineAudit())
	for _, duration := range []time.Duration{time.Second, 2 * time.Second, 4 * time.Second} {
		must(t, recordExecutionFixtures(&ExecutionResult{Duration: duration}, int64(duration), ""))
		must(t, performOfflineAudit())
	}
	put(t, "fixtures/malformed.json", "{")
	reject(t, replayBundleExecution(".", "fixtures/malformed.json", 0))
	reject(t, replayBundleExecution("absent", "fixtures/fixture_1000000000.json", 0))
	put(t, "agent/spec.yaml", "name: abc")
	reject(t, replayBundleExecution("agent", "fixtures/fixture_1000000000.json", -1))
	reject(t, replayBundleExecution("agent", "fixtures/fixture_1000000000.json", 0))
	reject(t, createTarGzArchive("agent", "absent/archive"))
	must(t, os.Mkdir("empty", 0700))
	must(t, createTarGzArchive("empty", "empty.tgz"))
	reject(t, verifyTarGzArchive("empty.tgz"))
	reject(t, execute(bundleVerifyCmd(), "missing"))
	reject(t, execute(bundlePackCmd(), "missing --out invalid.tgz"))
	reject(t, copyDir("missing", "other"))
	put(t, "file", "block")
	reject(t, copyDir("agent", "file/subdir"))
	reject(t, execute(initCmd(), "missing --json"))
	for _, file := range []string{"spec.yaml", "doc.md", "main.lean", "spec.yml"} {
		if !isRelevantFile(file) {
			t.Error(file)
		}
	}
	if isRelevantFile("main.go") {
		t.Error("irrelevant file")
	}
	reject(t, watchDirectory(t.Context(), "missing", time.Millisecond))
	reject(t, runLint("["))
	reject(t, runBuild("["))
}

func TestMetricsAnalysis(t *testing.T) {
	sandbox(t)
	baseline := &PerformanceMetrics{AverageLatency: 200 * time.Millisecond, RequestsPerSecond: 10, MemoryUsageMB: 2, CPUUsagePercent: 1, ErrorRate: 10}
	sidecar := &PerformanceMetrics{AverageLatency: time.Second, RequestsPerSecond: 5, MemoryUsageMB: 10, CPUUsagePercent: 10}
	must(t, generatePerformanceReport(baseline, sidecar, ""))
	files, err := filepath.Glob("performance_report_*.json")
	must(t, err)
	if len(files) != 1 {
		t.Fatal(files)
	}
	var report PerformanceReport
	must(t, json.Unmarshal([]byte(read(t, files[0])), &report))
	if len(report.Recommendations) < 5 || report.OverheadAnalysis.LatencyOverhead != 400 {
		t.Fatalf("analysis: %+v", report)
	}
	reject(t, generatePerformanceReport(baseline, nil, "missing/file"))
	reject(t, generatePerformanceReport(&PerformanceMetrics{}, sidecar, "invalid.json"))
	runOK(t, performanceCmd(), "--smoke --duration 1 --concurrency 1")
}

func TestInvalidResponses(t *testing.T) {
	sandbox(t)
	url := serve(t, func(w http.ResponseWriter, r *http.Request) {
		switch r.URL.Path {
		case "/api/v1/replay":
			fmt.Fprint(w, `{"job_id":"j"}`)
		case "/api/v1/replay/j":
			fmt.Fprint(w, `{"status":"failed","progress":0,"error_message":"refused"}`)
		case "/invalid":
			fmt.Fprint(w, "[")
		default:
			fmt.Fprint(w, `{"data":{"hashChain":[{"hash":"first","previousHash":"broken"}]}}`)
		}
	})
	runOK(t, replayRunCmdOriginal(), "fixture")
	runOK(t, replayRunCmdOriginal(), "fixture --json")
	reject(t, execute(replayRunCmdOriginal(), "fixture --open --json"))
	reject(t, pollReplayJob("j"))
	_, err := callAPI("GET", "/invalid", nil)
	reject(t, err)
	_, err = callAPI("POST", "/", make(chan int))
	reject(t, err)
	reject(t, verifyHashChainIntegrity(url))
	reject(t, execute(auditCmd(), "--ledger-url "+url+" --verify-chain"))
	reject(t, execute(auditCmd(), "--ledger-url : --query logs"))
	reject(t, execute(traceReportCmd(), "--in missing"))
	put(t, "external/TRACE-REPLAY-KIT/oracles/lowview_equal.py", "")
	reject(t, execute(traceCompareLowViewCmd(), "--in ."))
}

func TestExternalFailures(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX test executables")
	}
	sandbox(t)
	bin := t.TempDir()
	t.Setenv("PATH", bin)
	for _, name := range []string{"cosign", "python", "lake", "k6"} {
		path := filepath.Join(bin, name)
		put(t, path, "#!/bin/sh\nexit 9\n")
		must(t, os.Chmod(path, 0700))
	}
	put(t, "a.sig", "fixture")
	reject(t, verifyBundleSignatureWithCosign("a", "key"))
	reject(t, signBundleWithCosign("a", "key", ""))
	reject(t, runK6PerformanceTest("a", ""))
	reject(t, execute(tenantCmd(), "create a --auth0-domain d --client-id id --client-secret fake"))
	reject(t, execute(traceRunCmd(), "--trace x"))
	put(t, "external/TRACE-REPLAY-KIT/oracles/lowview_equal.py", "")
	put(t, "a.cert.json", "{}")
	put(t, "b.cert.json", "{}")
	reject(t, execute(traceCompareLowViewCmd(), "--in ."))
	reject(t, execute(certVerifyCmd(), ". --schema-validate"))
	put(t, "bench/swebench/runner.py", "")
	put(t, "bench/swebench/run_replay.py", "")
	reject(t, execute(swebenchRunCmd(), "--engine mock"))
	reject(t, execute(swebenchReplayCmd(), "--run_id abc"))
	dryRun = true
	t.Cleanup(func() { dryRun = false })
	runOK(t, swebenchRunCmd(), "")
	runOK(t, perfSmokeCmd(), "")
}
