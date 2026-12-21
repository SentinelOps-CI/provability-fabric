#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Disposable Kind-only test of the actual chart's admission service account.
# No claim about a tenant-facing Kubernetes policy that is not implemented.
set -euo pipefail
test "$(kubectl config current-context)" = kind-pf-rbac-fixture
test "$(kind get clusters)" = pf-rbac-fixture
umask 077
d="$(mktemp -d "${RUNNER_TEMP:-/tmp}/pf-rbac.XXXXXX")"
trap 'rm -rf "$d"' EXIT
ns=pf-rbac-admission
other=pf-rbac-other
account=pf-enforce-admission
kubectl create namespace "$ns"
kubectl create namespace "$other"
# Render only, never deploy the dummy image references or webhooks.
digest="$(printf '%064d' 0)"
helm template pf-enforce charts/pf-enforce --namespace "$ns" \
  --set-string "image.sidecarWatcher.reference=fixture.invalid/sidecar@sha256:$digest" \
  --set-string "image.admissionController.reference=fixture.invalid/admission@sha256:$digest" \
  --set-string caBundle=Zml4dHVyZQ== \
  --set-string admission.tls.secretName=fixture-tls \
  --set-string admission.leancheckURL=https://leancheck.invalid \
  --set-string admission.ledgerURL=https://ledger.invalid \
  --show-only templates/rbac.yaml --show-only templates/admission-deployment.yaml > "$d/rendered.yaml"
# Client-side dry-run returns the actual rendered resource shapes; apply only
# the service account, not the deployment or service.
kubectl create --dry-run=client -f "$d/rendered.yaml" -n "$ns" -o json > "$d/rendered.json"
python3 - "$d/rendered.json" "$d/account.json" "$account" <<'PY'
import json, pathlib, sys
source, out, account = sys.argv[1:]
# kubectl may print a List or multiple consecutive JSON objects.
raw = pathlib.Path(source).read_text()
decoder = json.JSONDecoder()
items = []
while raw.strip():
    raw = raw.lstrip()
    value, end = decoder.raw_decode(raw)
    raw = raw[end:]
    if value.get("kind") == "List":
        items.extend(value["items"])
    else:
        items.append(value)
sa = [item for item in items if item["kind"] == "ServiceAccount"]
deploy = [item for item in items if item["kind"] == "Deployment"]
assert len(sa) == len(deploy) == 1
assert sa[0]["metadata"]["name"] == account
assert sa[0]["automountServiceAccountToken"] is False
spec = deploy[0]["spec"]["template"]["spec"]
assert spec["serviceAccountName"] == account
assert spec["automountServiceAccountToken"] is False
pathlib.Path(out).write_text(json.dumps(sa[0]))
PY
kubectl apply -n "$ns" -f "$d/account.json"
for target in "$ns" "$other"; do
  kubectl create secret generic rbac-fixture -n "$target" --from-literal=value=disposable
  test "$(kubectl get secret rbac-fixture -n "$target" -o jsonpath='{.metadata.name}')" = rbac-fixture
done
# Use a genuine short-lived TokenRequest credential and a new kubeconfig with
# no inherited admin client key, client cert, exec plugin, or token.
kubectl config view --raw --minify -o json > "$d/admin.json"
kubectl create token "$account" -n "$ns" --duration=10m > "$d/token"
python3 - "$d/admin.json" "$d/token" "$d/client.json" <<'PY'
import json, pathlib, sys
source, token, out = map(pathlib.Path, sys.argv[1:])
cluster = json.loads(source.read_text())["clusters"][0]["cluster"]
assert cluster.get("certificate-authority-data") and cluster["server"].startswith("https://")
config = {"apiVersion": "v1", "kind": "Config",
          "clusters": [{"name": "fixture", "cluster": {"server": cluster["server"],
                        "certificate-authority-data": cluster["certificate-authority-data"]}}],
          "users": [{"name": "fixture", "user": {"token": token.read_text().strip()}}],
          "contexts": [{"name": "fixture", "context": {"cluster": "fixture", "user": "fixture"}}],
          "current-context": "fixture"}
out.write_text(json.dumps(config))
PY
rm "$d/admin.json" "$d/token"
client() { kubectl --kubeconfig "$d/client.json" --request-timeout=10s "$@"; }
test "$(client auth whoami -o jsonpath='{.status.userInfo.username}')" = "system:serviceaccount:$ns:$account"
deny_secret() {
  local target="$1"
  if client get secret rbac-fixture -n "$target" -o name > "$d/out" 2> "$d/err"; then
    echo "unexpected secret access" >&2; exit 1
  fi
  test ! -s "$d/out"
  grep -F 'Forbidden' "$d/err" >/dev/null
  grep -F "system:serviceaccount:$ns:$account" "$d/err" >/dev/null
}
deny_secret "$ns"
deny_secret "$other"
# Deliberate mutation of the disposable account's authorization: prove the
# same credential and target become readable, while the other stays denied.
kubectl create role rbac-oracle -n "$ns" --verb=get --resource=secrets --resource-name=rbac-fixture
kubectl create rolebinding rbac-oracle -n "$ns" --role=rbac-oracle --serviceaccount="$ns:$account"
ready=false
for _ in $(seq 1 20); do
  if [[ "$(client get secret rbac-fixture -n "$ns" -o name 2>/dev/null)" == secret/rbac-fixture ]]; then
    ready=true; break
  fi
  sleep 1
done
test "$ready" = true
deny_secret "$other"
kubectl delete rolebinding rbac-oracle -n "$ns"
kubectl delete role rbac-oracle -n "$ns"
ready=false
for _ in $(seq 1 20); do
  if ! client get secret rbac-fixture -n "$ns" -o name > "$d/out" 2> "$d/err" \
    && grep -F 'Forbidden' "$d/err" >/dev/null; then
    ready=true; break
  fi
  sleep 1
done
test "$ready" = true
deny_secret "$ns"
deny_secret "$other"
echo "PASS: chart service account, genuine identity, secret denial, grant mutation and restored denial"
