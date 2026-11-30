// SPDX-License-Identifier: Apache-2.0
package main

import (
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"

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
