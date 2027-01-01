// SPDX-License-Identifier: Apache-2.0
package main

import (
	"crypto/ed25519"
	"crypto/rand"
	"crypto/x509"
	"encoding/base64"
	"encoding/json"
	"encoding/pem"
	"fmt"
	"net/http"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func TestCertificateConsumers(t *testing.T) {
	sandbox(t)
	pub, priv, e := ed25519.GenerateKey(rand.Reader)
	must(t, e)
	der, e := x509.MarshalPKIXPublicKey(pub)
	must(t, e)
	for name, b := range map[string][]byte{"pub.pem": der, "raw.pem": pub, "wrong.pem": {1}} {
		put(t, name, string(pem.EncodeToMemory(&pem.Block{Type: "PUBLIC KEY", Bytes: b})))
	}
	// Sign a separately ordered, fixed serialization instead of using the verifier to construct it.
	const body = `{"automata_hash":"A","bundle_id":"B","egress_profile":"default","epoch":1,"label_derivation_ok":true,"labeler_hash":"L","ni_monitor":"accept","path_witness_ok":true,"permit_decision":true,"policy_hash":"P","proof_hash":"Q","trail":[1,null]}`
	sig := ed25519.Sign(priv, []byte(body))
	save := func(s string) { put(t, "certs/test.cert.json", body[:len(body)-1]+`,"sig":"`+s+`"}`) }
	save(base64.StdEncoding.EncodeToString(sig))
	runOK(t, certVerifyCmd(), "certs --key pub.pem")
	runOK(t, certVerifyCmd(), "certs/test.cert.json --key raw.pem --json")
	jwks := serve(t, func(w http.ResponseWriter, r *http.Request) {
		switch r.URL.Path {
		case "/keys":
			fmt.Fprintf(w, `{"keys":[{"kty":"OKP","crv":"Ed25519","x":"%%"},{"kty":"OKP","crv":"Ed25519","x":"%s"}]}`, base64.RawURLEncoding.EncodeToString(pub))
		case "/none":
			fmt.Fprint(w, "{}")
		case "/invalid":
			fmt.Fprint(w, "[")
		default:
			w.WriteHeader(404)
		}
	})
	save(base64.RawURLEncoding.EncodeToString(sig))
	runOK(t, certVerifyCmd(), "certs --jwks "+jwks+"/keys --json")
	for _, suffix := range []string{"/none", "/invalid", "/absent"} {
		_, e := fetchEd25519KeysFromJWKS(jwks + suffix)
		reject(t, e)
	}
	put(t, "certs/test.cert.json", strings.Replace(read(t, "certs/test.cert.json"), "accept", "reject", 1))
	reject(t, execute(certVerifyCmd(), "certs --key pub.pem --json"))
	for _, raw := range []string{"{", "{}", body, `{"sig":0}`, `{"sig":"!"}`, strings.Replace(body, "accept", "other", 1), strings.Replace(body, `"accept"`, "true", 1)} {
		put(t, "bad.json", raw)
		reject(t, execute(certVerifyCmd(), "bad.json --key pub.pem"))
	}
	reject(t, execute(certVerifyCmd(), "absent.json --key pub.pem"))
	for _, path := range []string{"absent", "bad.json", "wrong.pem"} {
		_, e := loadEd25519PublicKeyFromPEM(path)
		reject(t, e)
	}
	for _, x := range []any{make(chan int), map[string]any{"invalid": make(chan int)}, []any{make(chan int)}} {
		_, e := marshalCanonicalJSON(x)
		reject(t, e)
	}
	data, e := marshalCanonicalJSON([]any{json.Number("2"), []string{"a"}})
	must(t, e)
	if string(data) != `[2,["a"]]` {
		t.Fatal(string(data))
	}
}

func TestEvidenceArtifacts(t *testing.T) {
	base, e := filepath.Abs("../../../examples/evidence-basic")
	must(t, e)
	dir, err := os.MkdirTemp(".", "evidence-test-")
	must(t, err)
	t.Cleanup(func() { os.RemoveAll(dir) })
	t.Chdir(dir)
	// Use relative paths for command arguments, including on machines with spaces in the checkout path.
	must(t, copyDir(base, "example"))
	runOK(t, evidenceCmd(), "trace import --kit-trace ../../../../tests/replay/bundles/simple/trace.json --out trace.json --trace-id cli")
	for _, flag := range []string{"", " --json"} {
		runOK(t, evidenceCmd(), "bundle pack --manifest example/manifest.json --out result.json"+flag)
		runOK(t, evidenceCmd(), "validate result.json --strict --base-dir example --report-out report.json"+flag)
		if !json.Valid([]byte(read(t, "report.json"))) {
			t.Fatal("missing validation report")
		}
		runOK(t, evidenceCmd(), "replay --bundle result.json --base-dir example"+flag)
	}
	for _, args := range []string{"validate absent", "validate result.json --execution-attestation-trust=", "replay --bundle absent", "replay --bundle result.json --execution-attestation-trust=", "bundle pack --manifest missing --out result", "trace import --kit-trace missing --out result"} {
		reject(t, execute(evidenceCmd(), args))
	}
}

func TestToolArguments(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX test executables")
	}
	sandbox(t)
	bin := t.TempDir()
	t.Setenv("PATH", bin)
	for _, cmd := range []string{"python3", "bash"} {
		path := filepath.Join(bin, cmd)
		put(t, path, "#!/bin/sh\necho \"$*\" >> \"$TOOL_LOG\"\n")
		must(t, os.Chmod(path, 0700))
	}
	t.Setenv("TOOL_LOG", filepath.Join(bin, "log"))
	reject(t, runPfCoreCLI(nil))
	reject(t, execute(swebenchRunCmd(), ""))
	reject(t, execute(swebenchReplayCmd(), "--run_id abc"))
	for _, path := range []string{"scripts/pf-core.sh", "bench/swebench/runner.py", "bench/swebench/run_replay.py", "external/TRACE-REPLAY-KIT/oracles/lowview_equal.py", "data/a.cert.json", "data/certs/b.cert.json"} {
		put(t, path, "{}")
	}
	for _, sub := range []string{"compile-observation", "check-trace", "emit-certificate", "emit-artifacts", "schema-check"} {
		runOK(t, pfCoreCmd(), sub+" --help-fixture")
	}
	t.Setenv("OPENHANDS_MODEL", "test")
	runOK(t, swebenchRunCmd(), "--preflight --instance_ids x --max_instances 2 --instances-file x --instance-ids-file y --experiment-dir output --mode deterministic --seed 41 --policy strict --no-workspace --prove --proofs-dir proofs --openhands-max-iterations 3 --openhands-timeout 4")
	runOK(t, swebenchRunCmd(), "--engine mock --openhands-model mock")
	runOK(t, swebenchReplayCmd(), "--run_id r --instance_ids a,b --json")
	runOK(t, swebenchReplayCmd(), "--run_id r --instance_id c")
	runOK(t, traceCmd(), "run --trace x --fixtures y --out z --json")
	runOK(t, traceCmd(), "report --in data")
	runOK(t, traceCmd(), "compare-lowview --in data --threshold 0.9")
	put(t, "schema.json", "{}")
	runOK(t, certVerifyCmd(), "data --schema-validate --schema schema.json --json")
	log := read(t, filepath.Join(bin, "log"))
	for _, s := range []string{"compile-observation", "runner.py", "--seed 41", "--openhands-model test", "run_replay.py", "--instance-ids a,b", "lowview_equal.py", "a.cert.json", "b.cert.json", "--schema schema.json"} {
		if !strings.Contains(log, s) {
			t.Error(s, log)
		}
	}
}

func TestExplanationsAndRevocation(t *testing.T) {
	sandbox(t)
	for _, args := range []string{"--event e", "--dfa none", "--dfa bad", "--dfa ok"} {
		put(t, "bad", "[")
		put(t, "ok", "{}")
		reject(t, execute(explainStateCmd(), args))
	}
	runOK(t, explainStateCmd(), "")
	for _, flag := range []string{"", " --json"} {
		runOK(t, explainStateCmd(), "--dfa ok --event e"+flag)
		runOK(t, perfSmokeCmd(), "--duration 1 --concurrency 1"+flag)
	}
	previousTTL, previousApproval := revokeTTL, revokeApproval
	t.Cleanup(func() { revokeTTL, revokeApproval = previousTTL, previousApproval })
	for _, ttl := range []int{0, 25} {
		revokeTTL = ttl
		reject(t, runRevoke(nil, nil))
	}
	revokeTTL = 1
	for _, approval := range []bool{false, true} {
		revokeApproval = approval
		t.Setenv("PF_USER", "")
		if approval {
			t.Setenv("PF_USER", "operator")
		}
		must(t, runRevoke(nil, nil))
	}
}
