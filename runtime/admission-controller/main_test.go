// SPDX-License-Identifier: Apache-2.0
package main

import (
	"context"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"
	"time"

	corev1 "k8s.io/api/core/v1"

	admissionv1 "k8s.io/api/admission/v1"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	"k8s.io/apimachinery/pkg/runtime"
)

func TestAdmissionReviewMalformedEnvelope(t *testing.T) {
	for _, tc := range []struct {
		name, method, body string
		status int
	}{
		{"wrong method", "GET", "", 405},
		{"empty", "POST", "", 400},
		{"invalid JSON", "POST", "{", 400},
		{"missing request", "POST", `{"apiVersion":"admission.k8s.io/v1","kind":"AdmissionReview"}`, 400},
		{"missing UID", "POST", `{"apiVersion":"admission.k8s.io/v1","kind":"AdmissionReview","request":{}}`, 400},
		{"unsupported version", "POST", `{"apiVersion":"admission.k8s.io/v1beta1","kind":"AdmissionReview","request":{"uid":"fixture"}}`, 400},
		{"oversized", "POST", strings.Repeat(" ", maxAdmissionReviewBytes+1), 400},
	} {
		t.Run(tc.name, func(t *testing.T) {
			rec := httptest.NewRecorder()
			handleAdmissionReview(rec, httptest.NewRequest(tc.method, "/mutate", strings.NewReader(tc.body)))
			if rec.Code != tc.status {
				t.Fatalf("status=%d expected=%d", rec.Code, tc.status)
			}
		})
	}
}

func TestAdmissionReviewCorrelatesDenials(t *testing.T) {
	for _, tc := range []struct {
		name, resource, kind, subresource, object string
		operation admissionv1.Operation
	}{
		{"wrong resource", "secrets", "Secret", "", "{}", admissionv1.Create},
		{"wrong operation", "pods", "Pod", "", "{}", admissionv1.Delete},
		{"subresource", "pods", "Pod", "status", "{}", admissionv1.Update},
		{"null pod", "pods", "Pod", "", "null", admissionv1.Create},
		{"wrong object kind", "pods", "Pod", "", `{"kind":"Secret","apiVersion":"v1"}`, admissionv1.Create},
	} {
		t.Run(tc.name, func(t *testing.T) {
			review := admissionv1.AdmissionReview{
				TypeMeta: metav1.TypeMeta{APIVersion: "admission.k8s.io/v1", Kind: "AdmissionReview"},
				Request: &admissionv1.AdmissionRequest{
					UID: "fixture-uid", Kind: metav1.GroupVersionKind{Version: "v1", Kind: tc.kind},
					Resource: metav1.GroupVersionResource{Version: "v1", Resource: tc.resource},
					Operation: tc.operation, SubResource: tc.subresource,
					Object: runtime.RawExtension{Raw: []byte(tc.object)},
				},
			}
			body, err := json.Marshal(review)
			if err != nil { t.Fatal(err) }
			rec := httptest.NewRecorder()
			handleAdmissionReview(rec, httptest.NewRequest(http.MethodPost, "/mutate", strings.NewReader(string(body))))
			var reply admissionv1.AdmissionReview
			if rec.Code != 200 || json.Unmarshal(rec.Body.Bytes(), &reply) != nil ||
				reply.APIVersion != "admission.k8s.io/v1" || reply.Kind != "AdmissionReview" ||
				reply.Request != nil || reply.Response == nil || reply.Response.UID != review.Request.UID ||
				reply.Response.Allowed || reply.Response.Result == nil || len(reply.Response.Patch) != 0 {
				t.Fatalf("invalid denial: status=%d body=%s", rec.Code, rec.Body.String())
			}
		})
	}
}

func TestStrictLeanVerdict(t *testing.T) {
	for _, tc := range []struct {
		name, body string
		accepted, valid bool
	}{
		{"positive", `{"valid":true}`, true, true},
		{"negative", `{"valid":false,"error":"rejected"}`, true, false},
		{"missing", `{}`, false, false},
		{"null", `{"valid":null}`, false, false},
		{"duplicate", `{"valid":false,"valid":true}`, false, false},
		{"case alias", `{"valid":true,"Valid":true}`, false, false},
		{"unknown", `{"valid":true,"other":0}`, false, false},
		{"trailing", `{"valid":true} {}`, false, false},
		{"contradiction", `{"valid":true,"error":"failed"}`, false, false},
		{"wrong type", `{"valid":"true"}`, false, false},
		{"null error", `{"valid":true,"error":null}`, false, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got, err := decodeLeanVerdict([]byte(tc.body))
			if (err == nil) != tc.accepted || (err == nil && got.Valid != tc.valid) {
				t.Fatalf("unexpected verdict: accepted=%v valid=%v", err == nil, got.Valid)
			}
		})
	}
}

func TestBoundedUpstreamExchange(t *testing.T) {
	target := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		t.Error("redirect destination must never receive the request")
		w.WriteHeader(http.StatusOK)
	}))
	defer target.Close()
	source := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		switch r.URL.Path {
		case "/redirect":
			http.Redirect(w, r, target.URL, http.StatusTemporaryRedirect)
		case "/oversized":
			_, _ = w.Write([]byte(strings.Repeat("x", maxUpstreamResponseBytes+1)))
		case "/cancel":
			select {
			case <-r.Context().Done():
			case <-time.After(time.Second):
			}
		default:
			_, _ = w.Write([]byte(`{"valid":true}`))
		}
	}))
	defer source.Close()
	for _, path := range []string{"/redirect", "/oversized"} {
		if _, err := postJSON(context.Background(), source.URL+path, []byte("{}")); err == nil {
			t.Fatalf("accepted invalid exchange %s", path)
		}
	}
	ctx, cancel := context.WithTimeout(context.Background(), 100*time.Millisecond)
	defer cancel()
	if _, err := postJSON(ctx, source.URL+"/cancel", []byte("{}")); err == nil {
		t.Fatal("canceled exchange accepted")
	}
	body, err := postJSON(context.Background(), source.URL+"/ok", []byte("{}"))
	if err != nil || string(body) != `{"valid":true}` {
		t.Fatalf("valid exchange failed: %v", err)
	}
}

func TestAdmissionDryRunDoesNotPublish(t *testing.T) {
	verifier := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		_, _ = w.Write([]byte(`{"valid":true}`))
	}))
	defer verifier.Close()
	ledger := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		t.Error("dry run must not publish to ledger")
		w.WriteHeader(http.StatusInternalServerError)
	}))
	defer ledger.Close()
	t.Setenv("LEANCHECK_URL", verifier.URL)
	t.Setenv("SIDECAR_IMAGE", "fixture.invalid/watcher@sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa")
	t.Setenv("LEDGER_URL", ledger.URL)
	pod := &corev1.Pod{ObjectMeta: metav1.ObjectMeta{Annotations: map[string]string{"spec.sig": "fixture-sig", "lean.hash": "fixture-hash"}}, Spec: corev1.PodSpec{Containers: []corev1.Container{{Name: "app", Image: "fixture"}}}}
	got, err := validatePod(context.Background(), pod, true)
	if err != nil || got == nil || !got.Allowed {
		t.Fatalf("positive dry-run verdict failed: %v", err)
	}
	pod.Annotations = nil
	got, err = validatePod(context.Background(), pod, true)
	if err != nil || got == nil || got.Allowed {
		t.Fatalf("negative dry-run verdict failed: %v", err)
	}
}

func TestSidecarPatchIdempotenceAndConflicts(t *testing.T) {
	verifier := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		_, _ = w.Write([]byte(`{"valid":true}`))
	}))
	defer verifier.Close()
	t.Setenv("LEANCHECK_URL", verifier.URL)
	t.Setenv("SIDECAR_IMAGE", "fixture.invalid/watcher@sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa")
	fresh := func() *corev1.Pod {
		return &corev1.Pod{
			ObjectMeta: metav1.ObjectMeta{Annotations: map[string]string{"spec.sig": "fixture-sig", "lean.hash": "fixture-hash"}},
			Spec: corev1.PodSpec{Containers: []corev1.Container{{Name: "app", Image: "fixture"}}},
		}
	}
	admit := func(pod *corev1.Pod) *AdmissionResponse {
		t.Helper()
		got, err := validatePod(context.Background(), pod, true)
		if err != nil || got == nil { t.Fatalf("invalid response: %v", err) }
		return got
	}
	type operation struct {
		Op string `json:"op"`
		Path string `json:"path"`
		Value json.RawMessage `json:"value"`
	}
	pod := fresh()
	got := admit(pod)
	var ops []operation
	if !got.Allowed || got.PatchType == nil || *got.PatchType != admissionv1.PatchTypeJSONPatch ||
		json.Unmarshal(got.Patch, &ops) != nil || len(ops) != 2 ||
		ops[0].Op != "add" || ops[0].Path != "/spec/containers/-" ||
		ops[1].Op != "add" || ops[1].Path != "/spec/volumes" {
		t.Fatalf("incorrect patch for absent volumes: %s", got.Patch)
	}
	var sidecar corev1.Container
	var volumes []corev1.Volume
	if json.Unmarshal(ops[0].Value, &sidecar) != nil || json.Unmarshal(ops[1].Value, &volumes) != nil || len(volumes) != 3 { t.Fatal("invalid patch values") }
	if len(sidecar.VolumeMounts) != 3 ||
		sidecar.VolumeMounts[2].Name != "pf-sidecar-no-token" ||
		sidecar.VolumeMounts[2].MountPath != "/var/run/secrets/kubernetes.io/serviceaccount" ||
		!sidecar.VolumeMounts[2].ReadOnly {
		t.Fatal("watcher token-path isolation missing")
	}
	pod.Spec.Containers = append(pod.Spec.Containers, sidecar)
	pod.Spec.Volumes = volumes
	got = admit(pod)
	if !got.Allowed || len(got.Patch) != 0 || got.PatchType != nil { t.Fatal("reinvocation must allow without another patch") }
	withVolume := fresh()
	withVolume.Spec.Volumes = []corev1.Volume{{Name: "app-data", VolumeSource: corev1.VolumeSource{EmptyDir: &corev1.EmptyDirVolumeSource{}}}}
	got = admit(withVolume)
	if !got.Allowed || json.Unmarshal(got.Patch, &ops) != nil || len(ops) != 4 ||
		ops[1].Path != "/spec/volumes/-" || ops[2].Path != "/spec/volumes/-" || ops[3].Path != "/spec/volumes/-" { t.Fatalf("incorrect patch for existing volumes: %s", got.Patch) }
	for _, tc := range []struct {
		name string
		change func(*corev1.Pod)
	}{
		{"substituted image", func(p *corev1.Pod) { p.Spec.Containers[1].Image = "other" }},
		{"duplicate sidecar", func(p *corev1.Pod) { p.Spec.Containers = append(p.Spec.Containers, sidecar) }},
		{"missing volume", func(p *corev1.Pod) { p.Spec.Volumes = p.Spec.Volumes[:1] }},
		{"duplicate volume", func(p *corev1.Pod) { p.Spec.Volumes = append(p.Spec.Volumes, volumes[0]) }},
		{"substituted volume", func(p *corev1.Pod) { p.Spec.Volumes[0].VolumeSource = corev1.VolumeSource{HostPath: &corev1.HostPathVolumeSource{Path: "/"}} }},
		{"workload mount", func(p *corev1.Pod) { p.Spec.Containers[0].VolumeMounts = []corev1.VolumeMount{{Name: volumes[0].Name, MountPath: "/shared"}} }},
		{"init name", func(p *corev1.Pod) { p.Spec.InitContainers = []corev1.Container{{Name: sidecar.Name}} }},
		{"ephemeral name", func(p *corev1.Pod) { p.Spec.EphemeralContainers = []corev1.EphemeralContainer{{EphemeralContainerCommon: corev1.EphemeralContainerCommon{Name: sidecar.Name}}} }},
		{"reserved volume before injection", func(p *corev1.Pod) { p.Spec.Containers = p.Spec.Containers[:1] }},
		{"no workload", func(p *corev1.Pod) { p.Spec.Containers = p.Spec.Containers[1:] }},
		{"token mount removed", func(p *corev1.Pod) { p.Spec.Containers[1].VolumeMounts = p.Spec.Containers[1].VolumeMounts[:2] }},
		{"token mount writable", func(p *corev1.Pod) { p.Spec.Containers[1].VolumeMounts[2].ReadOnly = false }},
		{"token mount substituted", func(p *corev1.Pod) { p.Spec.Containers[1].VolumeMounts[2].Name = "kube-api-access-fixture" }},
		{"token volume projected", func(p *corev1.Pod) { p.Spec.Volumes[2].VolumeSource = corev1.VolumeSource{Projected: &corev1.ProjectedVolumeSource{}} }},
		{"workload token-guard mount", func(p *corev1.Pod) { p.Spec.Containers[0].VolumeMounts = []corev1.VolumeMount{{Name: volumes[2].Name, MountPath: "/shared"}} }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			candidate := pod.DeepCopy()
			tc.change(candidate)
			got := admit(candidate)
			if got.Allowed || len(got.Patch) != 0 || got.PatchType != nil { t.Fatal("conflicting pod must be denied without a mutation") }
		})
	}
}

func TestImmutableSidecarImageConfiguration(t *testing.T) {
	for _, value := range []string{"", "repo:latest", "repo:v1", "repo@sha256:bad", "repo@sha256:"+strings.Repeat("A",64), " repo@sha256:"+strings.Repeat("a",64)} {
		t.Setenv("SIDECAR_IMAGE", value)
		if _, err := configuredSidecarImage(); err == nil { t.Fatal("mutable or malformed image accepted") }
	}
	t.Setenv("SIDECAR_IMAGE", "fixture.invalid/watcher@sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa")
	if got, err := configuredSidecarImage(); err != nil || got != "fixture.invalid/watcher@sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" {
		t.Fatal("digest identity rejected")
	}
}

func TestFinalValidationRequiresExactMutatedPod(t *testing.T) {
	verifier := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		_, _ = w.Write([]byte(`{"valid":true}`))
	}))
	defer verifier.Close()
	t.Setenv("LEANCHECK_URL", verifier.URL)
	t.Setenv("SIDECAR_IMAGE", "fixture.invalid/watcher@sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa")
	pod := &corev1.Pod{ObjectMeta: metav1.ObjectMeta{Annotations: map[string]string{"spec.sig":"fixture", "lean.hash":"fixture"}},
		Spec: corev1.PodSpec{Containers: []corev1.Container{{Name:"app",Image:"fixture"}}}}
	call := func(p *corev1.Pod, want bool) {
		t.Helper()
		raw, err := json.Marshal(p)
		if err != nil { t.Fatal(err) }
		review := admissionv1.AdmissionReview{TypeMeta: metav1.TypeMeta{APIVersion:"admission.k8s.io/v1",Kind:"AdmissionReview"},
			Request:&admissionv1.AdmissionRequest{UID:"final-fixture", Kind:metav1.GroupVersionKind{Version:"v1",Kind:"Pod"},
				Resource:metav1.GroupVersionResource{Version:"v1",Resource:"pods"},Operation:admissionv1.Create,Object:runtime.RawExtension{Raw:raw}}}
		body, err := json.Marshal(review)
		if err != nil { t.Fatal(err) }
		rec := httptest.NewRecorder()
		handleFinalValidation(rec, httptest.NewRequest("POST","/validate",strings.NewReader(string(body))))
		var got admissionv1.AdmissionReview
		if rec.Code != 200 || json.Unmarshal(rec.Body.Bytes(), &got) != nil || got.Response == nil ||
			got.Response.UID != "final-fixture" || got.Response.Allowed != want || len(got.Response.Patch) != 0 || got.Response.PatchType != nil {
			t.Fatalf("invalid final verdict: %s",rec.Body.String())
		}
	}
	call(pod,false)
	patch, err := validatePod(context.Background(),pod,true)
	if err != nil || !patch.Allowed { t.Fatal("mutation failed") }
	var ops []struct { Value json.RawMessage }
	if err := json.Unmarshal(patch.Patch,&ops); err != nil || len(ops)!=2 { t.Fatal("invalid mutation") }
	var sidecar corev1.Container
	if json.Unmarshal(ops[0].Value,&sidecar)!=nil || json.Unmarshal(ops[1].Value,&pod.Spec.Volumes)!=nil { t.Fatal("invalid patch values") }
	pod.Spec.Containers=append(pod.Spec.Containers,sidecar)
	call(pod,true)
	pod.Spec.Containers[1].Image="fixture.invalid/modified:latest"
	call(pod,false)
}

func TestUpstreamTransportConfiguration(t *testing.T) {
	for _, endpoint := range []string{"", "http://leancheck:8080/check", "http://localhost:8080/check", "http://192.0.2.1/check", "https://user:pass@example.org/check", "https://example.org/check?token=x", "https://example.org/check#fragment", "https:///check"} {
		if validateUpstreamURL(endpoint)==nil { t.Fatalf("insecure or malformed endpoint accepted: %q",endpoint) }
	}
	for _, endpoint := range []string{"https://example.org/check","http://127.0.0.1:8080/check","http://[::1]:8080/check"} {
		if err:=validateUpstreamURL(endpoint);err!=nil { t.Fatalf("valid endpoint rejected: %v",err) }
	}
}
