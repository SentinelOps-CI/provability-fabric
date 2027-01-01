// SPDX-License-Identifier: Apache-2.0
package main

import (
	"encoding/json"
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/spf13/cobra"
)

func must(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}
func reject(t *testing.T, err error) {
	t.Helper()
	if err == nil {
		t.Fatal("expected rejection")
	}
}
func put(t *testing.T, name, contents string) {
	t.Helper()
	must(t, os.MkdirAll(filepath.Dir(name), 0700))
	must(t, os.WriteFile(name, []byte(contents), 0600))
}
func read(t *testing.T, path string) string {
	t.Helper()
	b, e := os.ReadFile(path)
	must(t, e)
	return string(b)
}
func execute(c *cobra.Command, args string) error {
	c.SilenceUsage = true
	c.SilenceErrors = true
	c.SetArgs(append([]string{}, strings.Fields(args)...))
	return c.Execute()
}
func runOK(t *testing.T, c *cobra.Command, args string) {
	t.Helper()
	if e := execute(c, args); e != nil {
		t.Fatalf("%s %s: %v", c.Name(), args, e)
	}
}
func sandbox(t *testing.T) {
	t.Helper()
	t.Chdir(t.TempDir())
	old := apiBaseURL
	apiBaseURL = "://offline"
	t.Cleanup(func() { apiBaseURL = old })
}
func serve(t *testing.T, h http.HandlerFunc) string {
	t.Helper()
	srv := httptest.NewServer(h)
	t.Cleanup(srv.Close)
	old := apiBaseURL
	apiBaseURL = srv.URL
	t.Cleanup(func() { apiBaseURL = old })
	return srv.URL
}

func TestPolicyLifecycle(t *testing.T) {
	sandbox(t)
	put(t, "policy.md", "allow read")
	put(t, "build/policy/action_dsl.prev.json", "{}")
	serve(t, func(w http.ResponseWriter, r *http.Request) {
		var body map[string]any
		if r.Method != "POST" || json.NewDecoder(r.Body).Decode(&body) != nil {
			t.Errorf("invalid %s %s", r.Method, r.URL)
			w.WriteHeader(400)
			return
		}
		check := func(key string, value any) {
			if body[key] != value {
				t.Errorf("%s: %s=%v, want %v", r.URL, key, body[key], value)
			}
		}
		switch r.URL.Path {
		case "/api/v1/policy/compile":
			check("english", "allow read")
			fmt.Fprint(w, `{"actionDsl":{"rules":[]},"ir":{},"policy_hash":"P"}`)
		case "/api/v1/proofs/run":
			check("policy_hash", "P")
			fmt.Fprint(w, `{"proof_hash":"Q","status":"success","artifacts":["proof"]}`)
		case "/api/v1/policy/build":
			check("policy_hash", "P")
			fmt.Fprint(w, `{"dfa_hash":"D","automata_hash":"A","labeler_hash":"L"}`)
		case "/api/v1/runtime/deploy":
			check("policy_hash", "P")
			check("automata_hash", "A")
			fmt.Fprint(w, `{"epoch":2}`)
		case "/api/v1/telemetry/event":
			fmt.Fprint(w, "{}")
		default:
			t.Errorf("unexpected endpoint %s", r.URL)
			w.WriteHeader(404)
		}
	})
	reject(t, execute(unifiedPolicyProveCmd(), ""))
	for _, flag := range []string{"", " --json"} {
		runOK(t, unifiedPolicyCompileCmd(), flag)
		runOK(t, policyCompileCmd(), "--in policy.md --out build/policy --diff"+flag)
		reject(t, execute(deployCmd(), "--build build/policy"))
		runOK(t, unifiedPolicyProveCmd(), flag)
		runOK(t, policyProveCmd(), "--build build/policy --morph --shards 2"+flag)
		runOK(t, policyBuildCmd(), "--build build/policy"+flag)
		runOK(t, deployCmd(), "--build build/policy --epoch"+flag)
		var meta map[string]any
		must(t, json.Unmarshal([]byte(read(t, "build/policy/metadata.json")), &meta))
		if meta["policy_hash"] != "P" || meta["proof_hash"] != "Q" || meta["automata_hash"] != "A" {
			t.Fatal(meta)
		}
		for _, name := range []string{"proofs_manifest", "build_info", "action_dsl", "ir"} {
			if !json.Valid([]byte(read(t, "build/policy/"+name+".json"))) {
				t.Fatal(name)
			}
		}
	}
}

func TestPlatformCommands(t *testing.T) {
	sandbox(t)
	reject(t, execute(unifiedReplayCmd(), ""))
	reject(t, execute(unifiedCertCmd(), ""))
	put(t, "a.replay.json", "{}")
	put(t, "a.cert.json", "{}")
	serve(t, func(w http.ResponseWriter, r *http.Request) {
		if !strings.HasPrefix(r.URL.Path, "/api/v1/") {
			t.Errorf("unexpected %s", r.URL)
		}
		if r.URL.Path == "/api/v1/compliance/packet/p" {
			fmt.Fprint(w, "zip")
			return
		}
		fmt.Fprint(w, `{"packet_id":"p","job_id":"j","status":"completed","progress":1,"low_view_match_pct":1,"artifacts":["a"],"drift_detected":true,"error_rate":0.1,"policies":[{}],"certificates":[{}],"total":1,"epoch":42,"valid":true}`)
	})
	for _, flag := range []string{"", " --json"} {
		for _, op := range []struct {
			makeCmd func() *cobra.Command
			args    string
		}{
			{unifiedDeployCmd, "--epoch rotate"}, {unifiedReplayCmd, ""}, {unifiedPacketCmd, ""}, {unifiedCertCmd, ""},
			{replayStatusCmdNew, "--id j"}, {replayRunCmdOriginal, "abc --open"}, {replayStatusCmd, "j"},
			{packetMakeCmd, "abc"}, {epochStatusCmd, ""}, {epochRotateCmd, "--reason periodic"},
		} {
			runOK(t, op.makeCmd(), op.args+flag)
		}
		if read(t, "compliance_packet_p.zip") != "zip" {
			t.Fatal("packet not preserved")
		}
	}
	runOK(t, policyListCmd(), "")
	runOK(t, certSearchCmd(), "--tenant T --policy P")
	must(t, pollReplayJob("j"))
}
func TestPlatformFailures(t *testing.T) {
	sandbox(t)
	serve(t, func(w http.ResponseWriter, r *http.Request) { http.Error(w, "unavailable", 503) })
	for _, metadata := range []string{"", "{", "{}", `{"policy_hash":"P","automata_hash":"A"}`} {
		if metadata != "" {
			put(t, "b/metadata.json", metadata)
		}
		reject(t, execute(deployCmd(), "--build b"))
		for _, dsl := range []string{"", "{", "{}"} {
			if dsl == "" {
				os.Remove("b/action_dsl.json")
			} else {
				put(t, "b/action_dsl.json", dsl)
			}
			reject(t, execute(policyBuildCmd(), "--build b"))
			reject(t, execute(policyProveCmd(), "--build b"))
		}
	}
	for _, cmd := range []*cobra.Command{policyListCmd(), certSearchCmd(), epochStatusCmd(), epochRotateCmd(), unifiedDeployCmd(), unifiedPacketCmd()} {
		reject(t, execute(cmd, ""))
	}
	_, err := callAPIRaw("GET", "/")
	reject(t, err)
	for _, cmd := range []*cobra.Command{replayRunCmdOriginal(), replayStatusCmd(), packetMakeCmd()} {
		reject(t, execute(cmd, "j"))
	}
	for _, file := range []string{"missing", "existing"} {
		put(t, "existing", "{}")
		reject(t, execute(policyCompileCmd(), "--in "+file))
		reject(t, execute(replayRunCmd(), "--file "+file))
		reject(t, execute(unifiedCertCmd(), file))
	}
	reject(t, execute(replayStatusCmdNew(), "--id j"))
	reject(t, pollReplayJob("j"))
}
