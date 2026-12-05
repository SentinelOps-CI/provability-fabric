// SPDX-License-Identifier: Apache-2.0
package policykernel

import (
 "bytes"
 "crypto"
 "crypto/ed25519"
 "crypto/rand"
 "crypto/sha256"
 "encoding/base64"
 "encoding/hex"
 "encoding/json"
 "errors"
 "math"
 "regexp"
 "time"
)

// BoundApprovalPolicy is independently provisioned. PlanSHA256 identifies
// one exact operator-approved plan, not a caller-supplied policy assertion.
// This narrow issuer is not a general capability service or network endpoint.
type BoundApprovalPolicy struct {
 Deployment string
 PolicySHA256 string
 Tenant string
 Subject string
 PlanSHA256 string
 SystemSHA256 string
 Resource string
 ContentSHA256 string
 Operation string
 MaxBudget float64
}

var approvalID = regexp.MustCompile(`^[A-Za-z0-9_.:-]{1,128}$`)
var approvalHash = regexp.MustCompile(`^[a-f0-9]{64}$`)

const approvalDomain = "PF-KERNEL-APPROVAL-V1\x00"
const maxApprovalPlan = 256 * 1024

func approvalDigest(data []byte) string {
 h := sha256.Sum256(data)
 return hex.EncodeToString(h[:])
}

// BoundApprovalIssuer has no cache or fallback. The signing authority is
// supplied by the trusted host, never by a request. Its lifetime is bounded
// by the independently approved plan. The host must authenticate callers.
type BoundApprovalIssuer struct {
 policy BoundApprovalPolicy
 raw []byte
 signer crypto.Signer
 kernel *Kernel
}

type boundDecision struct {
 ApprovedSteps []ApprovedStep `json:"approved_steps"`
 Reason string `json:"reason"`
 Valid bool `json:"valid"`
 Errors []string `json:"errors"`
 Warnings []string `json:"warnings"`
}

type boundClaims struct {
 Contract string `json:"contract"`
 Deployment string `json:"deployment"`
 PolicySHA256 string `json:"policy_sha256"`
 Tenant string `json:"tenant"`
 Subject string `json:"subject"`
 PlanID string `json:"plan_id"`
 PlanSHA256 string `json:"plan_sha256"`
 IssuedAt int64 `json:"issued_at"`
 ExpiresAt int64 `json:"expires_at"`
 Decision boundDecision `json:"decision"`
}

type BoundApprovalEnvelope struct {
 Payload string `json:"payload"`
 Signature string `json:"signature"`
}

// canonicalBoundPlan accepts only the exact typed Go JSON serialization.
// This deliberately narrow profile rejects duplicate, unknown, aliased,
// omitted-required, and alternate numeric encodings rather than normalizing.
func canonicalBoundPlan(raw []byte) (*Plan, error) {
 if len(raw)==0 || len(raw)>maxApprovalPlan { return nil,errors.New("invalid plan size") }
 var p Plan
 if err:=json.Unmarshal(raw,&p);err!=nil { return nil,errors.New("invalid plan") }
 encoded,err:=json.Marshal(p)
 if err!=nil || !bytes.Equal(raw,encoded) { return nil,errors.New("noncanonical typed plan") }
 return &p,nil
}

func NewBoundApprovalIssuer(policy BoundApprovalPolicy, raw []byte, signer crypto.Signer) (*BoundApprovalIssuer,error) {
 for _, id:=range []string{policy.Deployment,policy.Tenant,policy.Subject,policy.Resource,policy.Operation} {
  if !approvalID.MatchString(id) { return nil,errors.New("invalid independent identity") }
 }
 for _, hash:=range []string{policy.PolicySHA256,policy.PlanSHA256,policy.SystemSHA256,policy.ContentSHA256} {
  if !approvalHash.MatchString(hash) { return nil,errors.New("invalid independent digest") }
 }
 if math.IsNaN(policy.MaxBudget) || math.IsInf(policy.MaxBudget,0) || policy.MaxBudget<=0 || policy.MaxBudget>1e12 {
  return nil,errors.New("invalid independent budget")
 }
 if signer==nil { return nil,errors.New("approval signer unavailable") }
 key,ok:=signer.Public().(ed25519.PublicKey)
 if !ok || len(key)!=ed25519.PublicKeySize { return nil,errors.New("Ed25519 signer required") }
 if approvalDigest(raw)!=policy.PlanSHA256 { return nil,errors.New("unapproved plan bytes") }
 p,err:=canonicalBoundPlan(raw)
 if err!=nil { return nil,err }
 if !approvalID.MatchString(p.PlanID) || p.Tenant!=policy.Tenant || p.Subject.ID!=policy.Subject ||
  p.InputChannels.System.PolicyHash!=policy.PolicySHA256 ||
  p.InputChannels.System.Hash!=policy.SystemSHA256 || p.SystemPromptHash!=policy.SystemSHA256 ||
  len(p.Subject.Caps)!=1 || p.Subject.Caps[0]!="snapshot" ||
  len(p.AllowedOperations)!=1 || p.AllowedOperations[0]!="snapshot" ||
  len(p.Steps)!=1 || len(p.InputChannels.Retrieved)!=0 || len(p.InputChannels.File)!=0 {
  return nil,errors.New("plan exceeds independently provisioned scope")
 }
 step:=p.Steps[0]
 if step.Tool!="snapshot" || len(step.CapsRequired)!=1 || step.CapsRequired[0]!="snapshot" ||
  len(step.LabelsIn)!=0 || len(step.LabelsOut)!=0 || len(step.Receipts)!=0 || len(step.Args)!=3 ||
  step.Args["resource"]!=policy.Resource || step.Args["sha256"]!=policy.ContentSHA256 || step.Args["operation"]!=policy.Operation {
  return nil,errors.New("invalid bound snapshot step")
 }
 c:=p.Constraints
 if c.Budget<=0 || c.Budget>policy.MaxBudget || c.PII || c.DPEpsilon!=0 || c.DPDelta!=0 ||
  c.LatencyMax!=0 || c.MaxTokens!=0 || c.MaxRetrievalResults!=0 {
  return nil,errors.New("invalid bound constraints")
 }
 k:=NewKernel(KernelConfig{AllowedTenants:[]string{policy.Tenant},MaxBudget:policy.MaxBudget,StrictKernel:true,CacheEnabled:false})
 return &BoundApprovalIssuer{policy:policy,raw:bytes.Clone(raw),signer:signer,kernel:k},nil
}

// Issue evaluates the exact operator-bound plan through the actual uncached
// kernel. Invalid policy or unavailable signing returns no envelope.
// A signed decision does not permit effects or establish a fresh monitor state.
func (i *BoundApprovalIssuer) Issue(raw []byte) (*BoundApprovalEnvelope,error) {
 if len(raw)>maxApprovalPlan || !bytes.Equal(raw,i.raw) { return nil,errors.New("unapproved plan bytes") }
 p,err:=canonicalBoundPlan(raw)
 if err!=nil { return nil,err }
 now:=time.Now()
 if p.CreatedAt.IsZero() || p.CreatedAt.After(now) || !p.ExpiresAt.After(now) {
  return nil,errors.New("invalid plan lifetime")
 }
 decision:=i.kernel.ApprovePlan(p)
 if !decision.Valid || len(decision.ApprovedSteps)!=1 { return nil,errors.New("kernel refused plan") }
 approved:=decision.ApprovedSteps[0]
 if approved.StepIndex!=0 || approved.Tool!="snapshot" || len(approved.Receipts)!=0 ||
  len(approved.Args)!=3 || approved.Args["resource"]!=i.policy.Resource ||
  approved.Args["sha256"]!=i.policy.ContentSHA256 || approved.Args["operation"]!=i.policy.Operation {
  return nil,errors.New("kernel decision exceeds bound scope")
 }
 issued:=time.Now()
 expiry:=issued.Add(5*time.Minute)
 if p.ExpiresAt.Before(expiry) { expiry=p.ExpiresAt }
 if issued.Unix()>=expiry.Unix() { return nil,errors.New("approval lifetime exhausted") }
 claims:=boundClaims{"pf-kernel-approval-v1",i.policy.Deployment,i.policy.PolicySHA256,i.policy.Tenant,
  i.policy.Subject,p.PlanID,i.policy.PlanSHA256,issued.Unix(),expiry.Unix(),
  boundDecision{decision.ApprovedSteps,decision.Reason,decision.Valid,decision.Errors,decision.Warnings}}
 payload,err:=json.Marshal(claims)
 if err!=nil || len(payload)>maxApprovalPlan { return nil,errors.New("approval encoding refused") }
 msg:=append([]byte(approvalDomain),payload...)
 signature,err:=i.signer.Sign(rand.Reader,msg,crypto.Hash(0))
 if err!=nil { return nil,errors.New("approval signing unavailable") }
 public,ok:=i.signer.Public().(ed25519.PublicKey)
 if !ok || len(public)!=ed25519.PublicKeySize || len(signature)!=ed25519.SignatureSize || !ed25519.Verify(public,msg,signature) {
  return nil,errors.New("approval signature self-check failed")
 }
 if time.Now().Unix()>=expiry.Unix() { return nil,errors.New("approval expired while signing") }
 return &BoundApprovalEnvelope{base64.RawURLEncoding.EncodeToString(payload),hex.EncodeToString(signature)},nil
}
