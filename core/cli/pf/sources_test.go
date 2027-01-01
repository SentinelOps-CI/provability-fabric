// SPDX-License-Identifier: Apache-2.0
package main

import (
	"context"
	"errors"
	"fmt"
	"net/http"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/fsnotify/fsnotify"
	"k8s.io/client-go/tools/clientcmd"
)

func TestWatchLifecycle(t *testing.T) {
	sandbox(t)
	must(t, os.Mkdir("nested", 0700))
	c := watchCmd()
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	c.SetContext(ctx)
	if err := execute(c, "."); !errors.Is(err, context.Canceled) {
		t.Fatalf("watch cancellation: %v", err)
	}
	events := make(chan fsnotify.Event, 3)
	failures := make(chan error, 1)
	events <- fsnotify.Event{Name: "ignore.txt", Op: fsnotify.Write}
	events <- fsnotify.Event{Name: "policy.yaml", Op: fsnotify.Write}
	events <- fsnotify.Event{Name: "policy.lean", Op: fsnotify.Write}
	failure := errors.New("command failed")
	calls := 0
	ctx, stop := context.WithTimeout(t.Context(), 5*time.Second)
	defer stop()
	err := watchEvents(ctx, events, failures, time.Millisecond, func() error { calls++; return failure })
	if !errors.Is(err, failure) || calls != 1 {
		t.Fatalf("check count %d: %v", calls, err)
	}
	failures <- failure
	if !errors.Is(watchEvents(ctx, nil, failures, time.Hour, nil), failure) {
		t.Fatal("watch error lost")
	}
	close(failures)
	must(t, watchEvents(ctx, nil, failures, time.Hour, nil))
	close(events)
	must(t, watchEvents(ctx, events, nil, time.Hour, nil))
}

func TestPodRiskResolution(t *testing.T) {
	sandbox(t)
	t.Setenv("KUBERNETES_SERVICE_HOST", "")
	t.Setenv("KUBERNETES_SERVICE_PORT", "")
	old := clientcmd.RecommendedHomeFile
	clientcmd.RecommendedHomeFile = filepath.Join(t.TempDir(), "kubeconfig")
	t.Cleanup(func() { clientcmd.RecommendedHomeFile = old })
	hash := strings.Repeat("a", 64)
	url := serve(t, func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json")
		switch r.URL.Path {
		case "/api/v1/namespaces/default/pods/test":
			fmt.Fprintf(w, `{"apiVersion":"v1","kind":"Pod","metadata":{"annotations":{"spec.sig":"%s"}}}`, hash)
		case "/api/v1/namespaces/default/pods/unsigned":
			fmt.Fprint(w, `{"apiVersion":"v1","kind":"Pod"}`)
		case "/graphql":
			fmt.Fprint(w, `{"data":{"capsule":{"riskScore":0.1}}}`)
		default:
			w.WriteHeader(404)
		}
	})
	reject(t, queryPodRisk("test", url, false))
	put(t, clientcmd.RecommendedHomeFile, fmt.Sprintf(`apiVersion: v1
kind: Config
clusters:
- name: local
  cluster: {server: "%s"}
contexts:
- name: test
  context: {cluster: local, user: test}
current-context: test
users:
- name: test
  user: {}
`, url))
	runOK(t, riskscoreCmd(), "test --ledger-url "+url+" --json")
	reject(t, queryPodRisk("missing", url, false))
	reject(t, queryPodRisk("unsigned", url, false))
}
