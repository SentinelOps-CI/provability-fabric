#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Run from the repository root on Linux x86_64. All state is temporary.
set -euo pipefail
umask 077
work=$(mktemp -d)
cleanup() {
  for pid in "${api_pid:-}" "${etcd_pid:-}"; do
    if [[ -n "$pid" ]]; then
      kill "$pid" 2>/dev/null || true
      wait "$pid" || true
    fi
  done
  rm -rf -- "$work"
}
trap cleanup EXIT
archive=${PF_ENVTEST_ARCHIVE:-"$work/envtest.tar.gz"}
if [[ -z "${PF_ENVTEST_ARCHIVE:-}" ]]; then
  curl -fsSL --retry 3 --max-time 120 -o "$archive" \
    https://github.com/kubernetes-sigs/controller-tools/releases/download/envtest-v1.28.3/envtest-v1.28.3-linux-amd64.tar.gz
fi
digest=db7aafadfa3c1cb5c7bd82f375425b11d6652129580ac507b2e2e290c1018ef18737352d506903503a1d47cc1569f050dff71ba22f06057f7a2ae318afd9f4e5
echo "$digest  $archive" | sha512sum -c -
tar -xzf "$archive" -C "$work"
bin=$work/controller-tools/envtest
ports=$(python3 - <<'PY'
import socket
sockets = [socket.socket() for _ in range(3)]
for sock in sockets:
    sock.bind(("127.0.0.1", 0))
print(*(sock.getsockname()[1] for sock in sockets))
PY
)
read -r db peer api <<<"$ports"
(
  cd "$work"
  openssl genrsa -out sa.key 2048
  openssl rsa -in sa.key -pubout -out sa.pub
  openssl genrsa -out ca.key 2048
  openssl req -new -x509 -key ca.key -days 1 -subj /CN=fixture-ca -out ca.crt
  for role in server client; do
    if [[ "$role" == server ]]; then
      subject=/CN=localhost
      printf 'subjectAltName=IP:127.0.0.1\nextendedKeyUsage=serverAuth\n' > extensions
    else
      subject=/CN=fixture/O=system:masters
      echo extendedKeyUsage=clientAuth > extensions
    fi
    openssl genrsa -out "$role.key" 2048
    openssl req -new -key "$role.key" -subj "$subject" -out "$role.csr"
    openssl x509 -req -in "$role.csr" -CA ca.crt -CAkey ca.key -CAcreateserial \
      -days 1 -extfile extensions -out "$role.crt"
  done
)
db_url=http://127.0.0.1:$db
peer_url=http://127.0.0.1:$peer
"$bin/etcd" --data-dir "$work/db" --listen-client-urls "$db_url" --advertise-client-urls "$db_url" \
  --listen-peer-urls "$peer_url" --initial-advertise-peer-urls "$peer_url" \
  --initial-cluster "default=$peer_url" >"$work/db.log" 2>&1 &
etcd_pid=$!
"$bin/kube-apiserver" --etcd-servers="$db_url" --bind-address=127.0.0.1 \
  --advertise-address=127.0.0.1 --secure-port="$api" --service-cluster-ip-range=10.96.0.0/12 \
  --service-account-issuer=https://kubernetes.default.svc --service-account-key-file="$work/sa.pub" \
  --service-account-signing-key-file="$work/sa.key" --tls-cert-file="$work/server.crt" \
  --tls-private-key-file="$work/server.key" --client-ca-file="$work/ca.crt" --authorization-mode=RBAC \
  --cert-dir="$work" >"$work/api.log" 2>&1 &
api_pid=$!
export KUBECONFIG="$work/config" PF_TEST_KUBECONFIG="$work/config"
kubectl() { "$bin/kubectl" --cache-dir="$work/cache" --request-timeout=3s "$@"; }
kubectl config set-cluster local --certificate-authority="$work/ca.crt" --server="https://127.0.0.1:$api"
kubectl config set-credentials fixture --client-certificate="$work/client.crt" --client-key="$work/client.key"
kubectl config set-context fixture --cluster=local --user=fixture --namespace=example
kubectl config use-context fixture
for _ in {1..45}; do
  if kubectl get --raw=/readyz >/dev/null 2>&1; then break; fi
  kill -0 "$api_pid" "$etcd_pid" 2>/dev/null || break
  sleep 1
done
if ! kubectl get --raw=/readyz >/dev/null; then
  tail -n 10 "$work/db.log" "$work/api.log" >&2
  exit 1
fi
kubectl create namespace example
kubectl create configmap privacy-config \
  --from-literal='alpha={"tenant_id":"alpha","epsilon_limit":1.0,"delta_limit":0.125,"reset_period_hours":24}'
# The test API is on loopback. Keep the fixture independent of ambient proxy settings.
unset HTTPS_PROXY HTTP_PROXY https_proxy http_proxy ALL_PROXY all_proxy KUBE_RS_DEBUG_OVERRIDE_URL
unset KUBE_RS_DEBUG_IMPERSONATE_USER KUBE_RS_DEBUG_IMPERSONATE_GROUP KUBERNETES_SERVICE_HOST
unset PF_EXPECT_CONFIG_ERROR
run_fixture() {
  cargo test --locked -p sidecar-watcher --bin sidecar-watcher \
    privacy::epsilon_guard::tests::live_configmap -- --exact --ignored --color never | tee "$work/results"
  grep -q '^test result: ok. 1 passed;' "$work/results"
}
run_fixture
# A malformed explicit configuration must never silently select development mode.
echo 'invalid: [' > "$work/config"
export PF_EXPECT_CONFIG_ERROR=1
run_fixture
