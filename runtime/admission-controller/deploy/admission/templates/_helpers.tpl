{{- define "admission.fullname" -}}
{{- default "admission-controller" .Values.nameOverride | trunc 63 | trimSuffix "-" -}}
{{- end -}}

{{- define "admission.labels" -}}
app.kubernetes.io/name: admission
app.kubernetes.io/instance: {{ .Release.Name }}
{{- end -}}

{{- define "admission.selectorLabels" -}}
app.kubernetes.io/name: admission
app.kubernetes.io/instance: {{ .Release.Name }}
{{- end -}}

{{- define "admission.immutableImage" -}}
{{- $ref := required "explicit immutable repository@sha256 image reference required" . -}}
{{- if not (regexMatch "^[a-z0-9][a-z0-9./_-]*(:[0-9]+/[a-z0-9][a-z0-9./_-]*)?@sha256:[0-9a-f]{64}$" $ref) -}}
{{- fail "image reference must be digest pinned" -}}
{{- end -}}
{{- $ref -}}
{{- end -}}
{{- define "admission.httpsEndpoint" -}}
{{- $url := required "explicit HTTPS upstream required" . -}}
{{- if not (regexMatch "^https://[^/?#@[:space:]]+(/[^?#[:space:]]*)?$" $url) -}}
{{- fail "explicit HTTPS upstream required" -}}
{{- end -}}
{{- $url -}}
{{- end -}}
