# Sidecar integration tests

Run the following commands at the repository root.

```sh
cargo test --locked -p sidecar-watcher --no-fail-fast -- --test-threads=1
make lean-offline
```

The package uses `autotests = false`. Its [manifest](../Cargo.toml) registers
all eleven integration targets explicitly. CI selects subsets of those
targets. Run timing tests on an idle host and record any threshold failures.

The Lean check regenerates [the certificate fixture](../cert-wire.json).
The library test `crypto::tests::test_cose_sign1_structure_wire` compares the
actual protected header and payload to that fixture. See the
[proof boundaries](../../../proofs/README.md).

## Separate fixtures

Two evidence binding tests depend on the pinned external CERT-V1 schema.
The evidence smoke workflow runs each in isolation.

For the Kubernetes test, run `bash scripts/test-privacy-configmap.sh` on
Linux x86_64 with curl, sha512sum, tar, OpenSSL, Python 3 and Cargo.
The script verifies the pinned Kubernetes 1.28.3 envtest archive, starts
temporary loopback services and supplies its own kubeconfig. Set
`PF_ENVTEST_ARCHIVE` to reuse a local copy of that archive. The test exercises
the namespaced core/v1 ConfigMap operation with the newer generated bindings.
It covers tenant budget decisions and a malformed kubeconfig. It does not
qualify every Kubernetes API, cloud credential provider or proxy deployment.

A nonempty `KUBECONFIG` or `KUBERNETES_SERVICE_HOST` makes client initialization
mandatory. If initialization fails or times out, startup returns an error.
Without either setting, the existing local development fallback remains.
