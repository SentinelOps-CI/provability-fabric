// SPDX-License-Identifier: Apache-2.0
package policykernel

import (
 "crypto/ed25519"
 "crypto/rand"
 "encoding/base64"
 "encoding/hex"
 "encoding/json"
 "os"
 "net"
 "path/filepath"
 "strings"
 "testing"
 "time"
)

func TestBoundApprovalActualKernel(t *testing.T) {
 pub,private,err:=ed25519.GenerateKey(rand.Reader)
 if err!=nil { t.Fatal(err) }
 now:=time.Now().UTC()
 policy:=BoundApprovalPolicy{Deployment:"fixture",Tenant:"tenant",Subject:"subject",PolicySHA256:strings.Repeat("a",64),
  SystemSHA256:strings.Repeat("b",64),Resource:"document",ContentSHA256:strings.Repeat("c",64),Operation:"operation",MaxBudget:2}
 p:=Plan{PlanID:"plan",Tenant:policy.Tenant,Subject:Subject{ID:policy.Subject,Caps:[]string{"snapshot"}},
  InputChannels:InputChannels{System:SystemChannel{Hash:policy.SystemSHA256,PolicyHash:policy.PolicySHA256},
    User:UserChannel{ContentHash:strings.Repeat("d",64),Quoted:true}},
  Steps:[]Step{{Tool:"snapshot",Args:map[string]interface{}{"resource":policy.Resource,"sha256":policy.ContentSHA256,"operation":policy.Operation},
     CapsRequired:[]string{"snapshot"}}},Constraints:Constraints{Budget:2},
  SystemPromptHash:policy.SystemSHA256,AllowedOperations:[]string{"snapshot"},
  CreatedAt:now.Add(-time.Second),ExpiresAt:now.Add(2*time.Minute)}
 raw,err:=json.Marshal(p);if err!=nil {t.Fatal(err)}
 policy.PlanSHA256=approvalDigest(raw)
 issuer,err:=NewBoundApprovalIssuer(policy,raw,private);if err!=nil {t.Fatal(err)}
 started:=time.Now().Unix()
 envelope,err:=issuer.Issue(raw);if err!=nil {t.Fatal(err)}
 finished:=time.Now().Unix()
 payload,err:=base64.RawURLEncoding.DecodeString(envelope.Payload);if err!=nil {t.Fatal(err)}
 sig,err:=hex.DecodeString(envelope.Signature);if err!=nil {t.Fatal(err)}
 if !ed25519.Verify(pub,append([]byte(approvalDomain),payload...),sig) {t.Fatal("signature mismatch")}
 var claims boundClaims
 if err=json.Unmarshal(payload,&claims);err!=nil {t.Fatal(err)}
 if !claims.Decision.Valid || claims.PlanSHA256!=policy.PlanSHA256 || claims.ExpiresAt>p.ExpiresAt.Unix() {t.Fatal("unexpected claims")}
 for _,mutation:=range [][]byte{append(append([]byte{},raw...), ' '),[]byte(strings.Replace(string(raw),"\"subject\"","\"other\"",1)),
  []byte(strings.Replace(string(raw),"\"document\"","\"other\"",1))} {
  if _,err=issuer.Issue(mutation);err==nil {t.Fatal("mutated plan accepted")}
 }
 wrong:=policy;wrong.Subject="other"
 if _,err=NewBoundApprovalIssuer(wrong,raw,private);err==nil {t.Fatal("wrong principal accepted")}
 wrong=policy;wrong.MaxBudget=1
 if _,err=NewBoundApprovalIssuer(wrong,raw,private);err==nil {t.Fatal("wrong budget accepted")}
 // Re-pin an explicitly malformed plan; structural checks alone must reject.
 malformed:=[]byte(strings.Replace(string(raw),"{","{\"plan_id\":\"plan\",",1))
 wrong=policy;wrong.PlanSHA256=approvalDigest(malformed)
 if _,err=NewBoundApprovalIssuer(wrong,malformed,private);err==nil {t.Fatal("duplicate field accepted")}
 // Real kernel rejects unquoted input even if provisioned as exact bytes.
 p.InputChannels.User.Quoted=false
 bad,_:=json.Marshal(p);wrong=policy;wrong.PlanSHA256=approvalDigest(bad)
 badIssuer,err:=NewBoundApprovalIssuer(wrong,bad,private);if err!=nil {t.Fatal(err)}
 if _,err=badIssuer.Issue(bad);err==nil {t.Fatal("kernel denial was signed as approval")}
 if dir:=os.Getenv("PF_GO_APPROVAL_FIXTURE");dir!="" {
  encoded,err:=json.Marshal(envelope);if err!=nil {t.Fatal(err)}
  metadata,err:=json.Marshal(map[string]interface{}{"public":hex.EncodeToString(pub),"deployment":policy.Deployment,
   "policy":policy.PolicySHA256,"tenant":policy.Tenant,"subject":policy.Subject,"started":started,"finished":finished});if err!=nil {t.Fatal(err)}
  for name,data:=range map[string][]byte{"plan.json":raw,"envelope.json":encoded,"public.json":metadata} {
   if err=os.WriteFile(filepath.Join(dir,name),data,0600);err!=nil {t.Fatal(err)}
  }
 }
 // Optional live integration: use the same actual issuer and in-memory
 // signing key. Export only public authority through the existing fixture.
 if path:=os.Getenv("PF_GO_APPROVAL_SOCKET_FIXTURE");path!="" {
  if os.Geteuid()==0 {t.Fatal("non-root fixture required")}
  listener,err:=net.ListenUnix("unix",&net.UnixAddr{Name:path,Net:"unix"});if err!=nil {t.Fatal(err)}
  defer listener.Close()
  if err=listener.SetDeadline(time.Now().Add(60*time.Second));err!=nil {t.Fatal(err)}
  // Two refusals (wrong issuer UID on client, changed plan), one actual
  // positive broker submission. Replay after restart must not reconnect.
  for index:=0;index<3;index++ {
   conn,err:=listener.AcceptUnix();if err!=nil {t.Fatal(err)}
   err=ServeBoundApprovalConn(conn,issuer,uint32(os.Geteuid()))
   conn.Close()
   if (index==2)!=(err==nil) {t.Fatalf("unexpected transport result %d: %v",index,err)}
  }
 }
}
