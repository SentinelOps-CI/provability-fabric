// SPDX-License-Identifier: Apache-2.0
package policykernel

import (
	"crypto/ed25519"
	"crypto/rand"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"strings"
	"testing"
	"time"
)

// TestBoundApprovalSnapshotProducer is a disposable cross-language test
// producer, not an operational signing endpoint. Only public approval
// material is exported. The caller supplies the independently provisioned
// reference fixture identities, not a workload-controlled plan.
func snapshotPlanFixture(t *testing.T) (BoundApprovalPolicy, []byte) {
	t.Helper()
	input := os.Getenv("PF_SNAPSHOT_APPROVAL_INPUT")
	if input == "" {
		t.Skip("requires independently provisioned snapshot fixture")
	}
	var scope struct {
		Deployment    string `json:"deployment"`
		PolicySHA256  string `json:"policy_sha256"`
		Tenant        string `json:"tenant"`
		Subject       string `json:"subject"`
		Resource      string `json:"resource"`
		ContentSHA256 string `json:"sha256"`
		Operation     string `json:"operation"`
	}
	dec := json.NewDecoder(strings.NewReader(input))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&scope); err != nil {
		t.Fatal("invalid fixture scope")
	}
	now := time.Now().UTC()
	policy := BoundApprovalPolicy{
		Deployment: scope.Deployment, PolicySHA256: scope.PolicySHA256,
		Tenant: scope.Tenant, Subject: scope.Subject, Resource: scope.Resource,
		ContentSHA256: scope.ContentSHA256, Operation: scope.Operation,
		SystemSHA256: strings.Repeat("a", 64), MaxBudget: 2,
	}
	plan := Plan{
		PlanID: "signed-plan", Tenant: policy.Tenant,
		Subject: Subject{ID: policy.Subject, Caps: []string{"snapshot"}},
		InputChannels: InputChannels{
			System: SystemChannel{Hash: policy.SystemSHA256, PolicyHash: policy.PolicySHA256},
			User: UserChannel{ContentHash: strings.Repeat("b", 64), Quoted: true},
		},
		SystemPromptHash: policy.SystemSHA256,
		Steps: []Step{{
			Tool: "snapshot", CapsRequired: []string{"snapshot"},
			Args: map[string]interface{}{
				"resource": policy.Resource, "operation": policy.Operation, "sha256": policy.ContentSHA256,
			},
		}},
		Constraints: Constraints{Budget: 2}, AllowedOperations: []string{"snapshot"},
		CreatedAt: now.Add(-time.Second), ExpiresAt: now.Add(4 * time.Minute),
	}
	raw, err := json.Marshal(plan)
	if err != nil {
		t.Fatal(err)
	}
	policy.PlanSHA256 = approvalDigest(raw)
	return policy, raw
}

// TestBoundApprovalSnapshotProvisioning exports only canonical plan bytes
// and the pinned policy. No signer or approval is created by this test.
func TestBoundApprovalSnapshotProvisioning(t *testing.T) {
	policy, raw := snapshotPlanFixture(t)
	result, err := json.Marshal(struct {
		Policy BoundApprovalPolicy `json:"policy"`
		Plan string `json:"plan"`
	}{policy, base64.RawURLEncoding.EncodeToString(raw)})
	if err != nil { t.Fatal(err) }
	fmt.Printf("PF_SNAPSHOT_PROVISIONING=%s\n", result)
}

func snapshotApprovalFixture(t *testing.T) (*BoundApprovalIssuer, []byte, ed25519.PublicKey) {
	policy, raw := snapshotPlanFixture(t)
	public, private, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	issuer, err := NewBoundApprovalIssuer(policy, raw, private)
	if err != nil {
		t.Fatal(err)
	}
	return issuer, raw, public
}

func TestBoundApprovalSnapshotProducer(t *testing.T) {
	issuer, raw, public := snapshotApprovalFixture(t)
	envelope, err := issuer.Issue(raw)
	if err != nil {
		t.Fatal(err)
	}
	// The same real issuer must reject a mutated plan.
	if _, err := issuer.Issue(append(append([]byte(nil), raw...), ' ')); err == nil {
		t.Fatal("modified plan approved")
	}
	result, err := json.Marshal(map[string]interface{}{
		"public": hex.EncodeToString(public),
		"plan": base64.RawURLEncoding.EncodeToString(raw),
		"envelope": envelope,
	})
	if err != nil {
		t.Fatal(err)
	}
	fmt.Printf("PF_ACTUAL_KERNEL_APPROVAL=%s\n", result)
}
