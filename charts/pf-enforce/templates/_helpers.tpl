{{- define "pf-enforce.fullname" -}}pf-enforce{{- end -}}
{{- define "pf-enforce.serviceAccountName" -}}
{{- default "pf-enforce-admission" .Values.rbac.serviceAccount.name -}}
{{- end -}}
{{- define "pf-enforce.immutableImage" -}}
{{- $ref := required "an explicit repository@sha256 image reference is required" . -}}
{{- if not (regexMatch "^[a-z0-9][a-z0-9./_-]*(:[0-9]+/[a-z0-9][a-z0-9./_-]*)?@sha256:[0-9a-f]{64}$" $ref) -}}
{{- fail "image reference must contain an immutable sha256 digest, not a tag" -}}
{{- end -}}
{{- $ref -}}
{{- end -}}
{{- define "pf-enforce.httpsEndpoint" -}}
{{- $url := required "an explicit HTTPS upstream URL is required" . -}}
{{- if not (regexMatch "^https://[^/?#@[:space:]]+(/[^?#[:space:]]*)?$" $url) -}}
{{- fail "upstream must be an explicit HTTPS URL without credentials, query or fragment" -}}
{{- end -}}
{{- $url -}}
{{- end -}}
{{- define "pf-enforce.namespaceSelector" -}}
matchExpressions:
  - key: {{ required "namespace enrollment label is required" .Values.webhooks.namespaceLabel | quote }}
    operator: In
    values: ["true"]
  - key: kubernetes.io/metadata.name
    operator: NotIn
    values: [{{ .Release.Namespace | quote }}, "kube-system", "kube-public", "kube-node-lease"]
{{- end -}}
