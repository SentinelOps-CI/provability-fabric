// SPDX-License-Identifier: Apache-2.0
// Disposable protocol fixture. It deliberately does not verify Lean proofs.
package main

import (
	"encoding/json"
	"log"
	"net/http"
	"sync"
)

var (
	mu sync.Mutex
	checks = map[string]int{}
	ledgerCalls int
)

type review struct {
	Request struct {
		UID string `json:"uid"`
		Object struct {
			Metadata struct {
				Annotations map[string]string `json:"annotations"`
			} `json:"metadata"`
		} `json:"object"`
	} `json:"request"`
}

func main() {
	plain := http.NewServeMux()
	plain.HandleFunc("/health", func(w http.ResponseWriter, _ *http.Request) {
		w.WriteHeader(http.StatusOK)
	})
	plain.HandleFunc("/check", func(w http.ResponseWriter, r *http.Request) {
		var req struct { Hash string `json:"hash"`; Signature string `json:"signature"` }
		if r.Method != "POST" || json.NewDecoder(http.MaxBytesReader(w, r.Body, 65536)).Decode(&req) != nil || req.Hash == "" || req.Signature != "fixture-signature" {
			http.Error(w, "invalid fixture request", http.StatusBadRequest)
			return
		}
		mu.Lock()
		checks[req.Hash]++
		mu.Unlock()
		w.Header().Set("Content-Type", "application/json")
		_ = json.NewEncoder(w).Encode(map[string]bool{"valid": req.Hash != "reject"})
	})
	plain.HandleFunc("/ledger", func(w http.ResponseWriter, _ *http.Request) {
		mu.Lock()
		ledgerCalls++
		mu.Unlock()
		http.Error(w, "dry-run publication must not occur", http.StatusBadRequest)
	})
	plain.HandleFunc("/counts", func(w http.ResponseWriter, _ *http.Request) {
		mu.Lock()
		defer mu.Unlock()
		_ = json.NewEncoder(w).Encode(map[string]interface{}{"checks": checks, "ledger_calls": ledgerCalls})
	})
	tls := http.NewServeMux()
	tls.HandleFunc("/touch", func(w http.ResponseWriter, r *http.Request) {
		var req review
		if json.NewDecoder(http.MaxBytesReader(w, r.Body, 4<<20)).Decode(&req) != nil || req.Request.UID == "" {
			http.Error(w, "invalid review", http.StatusBadRequest)
			return
		}
		response := map[string]interface{}{"uid": req.Request.UID, "allowed": true}
		if req.Request.Object.Metadata.Annotations["pf.test/touch"] != "yes" {
			patch, err := json.Marshal([]map[string]string{{"op":"add", "path":"/metadata/annotations/pf.test~1touch", "value":"yes"}})
			if err != nil { http.Error(w, "patch error", 500); return }
			response["patch"] = patch
			response["patchType"] = "JSONPatch"
		}
		w.Header().Set("Content-Type", "application/json")
		_ = json.NewEncoder(w).Encode(map[string]interface{}{"apiVersion":"admission.k8s.io/v1", "kind":"AdmissionReview", "response":response})
	})
	go func() { log.Fatal(http.ListenAndServe(":8080", plain)) }()
	log.Fatal(http.ListenAndServeTLS(":8444", "/etc/certs/tls.crt", "/etc/certs/tls.key", tls))
}
