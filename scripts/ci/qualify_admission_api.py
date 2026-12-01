#!/usr/bin/env python3
"""Exercise the actual webhook via a disposable kind API server, using a synthetic verifier."""
import base64
import json
import subprocess
import sys
import time
from pathlib import Path

CONTROL = "pf-admission-control"
WORKLOAD = "pf-admission-workload"


def kubectl(*args, obj=None, expect=True):
    result = subprocess.run(["kubectl", *args], input=json.dumps(obj) if obj is not None else None,
                            text=True, capture_output=True, timeout=150)
    if expect and result.returncode:
        raise RuntimeError(f"kubectl {args[0]} failed: {result.stderr[:1000]}")
    return result


def apply(obj):
    kubectl("apply", "-f", "-", obj=obj)


def pod(name, *, hash_value=None, auto_mount=False, volumes=False, conflict=False):
    annotations = {} if hash_value is None else {"spec.sig": "fixture-signature", "lean.hash": hash_value}
    app = {"name": "app", "image": "fixture.invalid/workload:never-pulled"}
    spec = {"containers": [app]}
    if auto_mount is not None:
        spec["automountServiceAccountToken"] = auto_mount
    if volumes:
        spec["volumes"] = [{"name": "workload-data", "emptyDir": {}}]
        app["volumeMounts"] = [{"name": "workload-data", "mountPath": "/data"}]
    if conflict:
        spec["volumes"] = [{"name": "pf-sidecar-tmp", "emptyDir": {}}]
    return {"apiVersion": "v1", "kind": "Pod", "metadata": {"name": name, "namespace": WORKLOAD,
            "annotations": annotations}, "spec": spec}


def dry_run(obj, denial=None):
    result = kubectl("create", "--dry-run=server", "-o", "json", "-f", "-", obj=obj, expect=False)
    if denial:
        if result.returncode == 0 or denial not in result.stderr:
            raise RuntimeError(f"expected specific admission denial {denial!r}: {result.stderr[:1000]}")
        return None
    if result.returncode:
        raise RuntimeError(f"positive admission failed: {result.stderr[:1000]}")
    return json.loads(result.stdout)


def verify_mutation(value, existing_volume=False, default_account=False):
    spec = value["spec"]
    containers = spec["containers"]
    assert [c["name"] for c in containers] == ["app", "sidecar-watcher"], containers
    sidecar = containers[1]
    assert sidecar["image"] == "fixture.invalid/watcher@sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
    assert sidecar["securityContext"]["allowPrivilegeEscalation"] is False
    assert sidecar["securityContext"]["runAsNonRoot"] is True
    assert sidecar["securityContext"]["readOnlyRootFilesystem"] is True
    assert sidecar["securityContext"]["capabilities"]["drop"] == ["ALL"]
    volumes = {v["name"]: v for v in spec["volumes"]}
    for name in ("pf-sidecar-tmp", "pf-sidecar-var-log", "pf-sidecar-no-token"):
        assert volumes[name]["emptyDir"]["medium"] == "Memory"
        assert sum(v["name"] == name for v in spec["volumes"]) == 1
    token_path = "/var/run/secrets/kubernetes.io/serviceaccount"
    token_mounts = [m for m in sidecar["volumeMounts"] if m["mountPath"] == token_path]
    assert len(token_mounts) == 1 and token_mounts[0]["name"] == "pf-sidecar-no-token"
    assert token_mounts[0]["readOnly"] is True
    assert all("projected" not in volumes[m["name"]] for m in sidecar["volumeMounts"])
    if default_account:
        # Preserve the workload's default credential; never share it with the watcher.
        workload_token = [m for m in containers[0].get("volumeMounts", []) if m["mountPath"] == token_path]
        assert len(workload_token) == 1 and workload_token[0]["readOnly"] is True
        sources = volumes[workload_token[0]["name"]]["projected"]["sources"]
        assert any("serviceAccountToken" in source for source in sources)
    print("PASS: mutation and watcher token isolation for", value["metadata"]["name"], flush=True)
    if existing_volume:
        assert "workload-data" in volumes
        assert any(m["name"] == "workload-data" and m["mountPath"] == "/data"
                   for m in containers[0]["volumeMounts"])
    assert value["metadata"]["annotations"]["pf.test/touch"] == "yes"


def main():
    cert, key = map(Path, sys.argv[1:3])
    for ns in (CONTROL, WORKLOAD):
        apply({"apiVersion":"v1", "kind":"Namespace", "metadata":{"name":ns,
               "labels":{"pf-admission-test":"yes" if ns == WORKLOAD else "no"}}})
    kubectl("-n", CONTROL, "create", "secret", "tls", "webhook-tls", "--cert", str(cert), "--key", str(key))
    mount = [{"name":"tls", "mountPath":"/etc/certs", "readOnly":True}]
    labels = {"app":"admission-fixture"}
    apply({"apiVersion":"apps/v1", "kind":"Deployment", "metadata":{"name":"admission-fixture","namespace":CONTROL},
           "spec":{"replicas":1,"selector":{"matchLabels":labels},"template":{"metadata":{"labels":labels},
           "spec":{"automountServiceAccountToken":False,"containers":[
               {"name":"webhook","image":"admission-controller-ci:local","imagePullPolicy":"Never",
                "env":[{"name":"SIDECAR_IMAGE","value":"fixture.invalid/watcher@sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"},
                       {"name":"LEANCHECK_URL","value":"http://127.0.0.1:8080/check"},
                       {"name":"LEDGER_URL","value":"http://127.0.0.1:8080/ledger"}],
                "volumeMounts":mount,"readinessProbe":{"httpGet":{"path":"/healthz","port":8443,"scheme":"HTTPS"}}},
               {"name":"fixture","image":"admission-fixture-ci:local","imagePullPolicy":"Never",
                "volumeMounts":mount,"readinessProbe":{"httpGet":{"path":"/health","port":8080}}}],
               "volumes":[{"name":"tls","secret":{"secretName":"webhook-tls"}}]}}}})
    apply({"apiVersion":"v1","kind":"Service","metadata":{"name":"admission-fixture","namespace":CONTROL},
           "spec":{"selector":labels,"ports":[{"name":"webhook","port":443,"targetPort":8443},
                                              {"name":"touch","port":444,"targetPort":8444}]}})
    kubectl("-n",CONTROL,"rollout","status","deployment/admission-fixture","--timeout=120s")
    ca = base64.b64encode(cert.read_bytes()).decode("ascii")
    def webhook(name, path, port, reinvoke):
        return {"name":name,"clientConfig":{"service":{"namespace":CONTROL,"name":"admission-fixture",
                "path":path,"port":port},"caBundle":ca},"rules":[{"operations":["CREATE"],"apiGroups":[""],
                "apiVersions":["v1"],"resources":["pods"],"scope":"Namespaced"}],
                "namespaceSelector":{"matchLabels":{"pf-admission-test":"yes"}},"failurePolicy":"Fail",
                "sideEffects":"NoneOnDryRun","admissionReviewVersions":["v1"],"timeoutSeconds":5,
                "reinvocationPolicy":reinvoke}
    apply({"apiVersion":"admissionregistration.k8s.io/v1","kind":"MutatingWebhookConfiguration",
           "metadata":{"name":"pf-admission-fixture"},"webhooks":[
               webhook("a.admission.pf.test","/mutate",443,"IfNeeded"),
               webhook("b.touch.pf.test","/touch",444,"Never")]})
    final = webhook("final.admission.pf.test","/validate",443,"Never")
    del final["reinvocationPolicy"]
    final["sideEffects"] = "None"
    apply({"apiVersion":"admissionregistration.k8s.io/v1","kind":"ValidatingWebhookConfiguration",
           "metadata":{"name":"pf-admission-final-fixture"},"webhooks":[final]})
    # Observe registration propagation using an actual denial, never a fixed
    # sleep as a substitute for verifying the webhook is active.
    for _ in range(30):
        probe = kubectl("create","--dry-run=server","-f","-",obj=pod("missing"),expect=False)
        if probe.returncode and "Missing required annotations" in probe.stderr:
            break
        time.sleep(1)
    else:
        raise RuntimeError("webhook never produced the expected missing-annotation denial")
    dry_run(pod("negative",hash_value="reject"), "LeanCheck validation failed")
    dry_run(pod("conflict",hash_value="conflict",conflict=True), "conflicting reserved sidecar volume")
    verify_mutation(dry_run(pod("positive",hash_value="positive")))
    verify_mutation(dry_run(pod("existing",hash_value="existing",volumes=True)), True)
    # Default service account behavior is deliberately tested separately.
    verify_mutation(dry_run(pod("default-account",hash_value="default-account",auto_mount=None)), default_account=True)
    counts = json.loads(kubectl("-n",CONTROL,"exec","deployment/admission-fixture","-c","fixture",
                               "--","wget","-qO-","http://127.0.0.1:8080/counts").stdout)
    assert counts["ledger_calls"] == 0, counts
    for name in ("positive","existing","default-account"):
        assert counts["checks"].get(name,0) >= 3, f"no observed reinvocation plus final validation for {name}: {counts}"
    print("PASS: real API-server patch application, observed reinvocation, final validation, conflicts, proof refusal and dry-run ledger isolation", counts)
    # Leave final validation active but remove mutation. A valid verifier
    # verdict alone must not admit a pod that has no required watcher.
    kubectl("delete","mutatingwebhookconfiguration","pf-admission-fixture")
    for _ in range(30):
        probe = kubectl("create","--dry-run=server","-f","-",obj=pod("unmutated",hash_value="unmutated"),expect=False)
        if probe.returncode and "Required sidecar mutation is absent" in probe.stderr:
            break
        time.sleep(1)
    else:
        raise RuntimeError("final validator did not independently deny missing watcher")
    print("PASS: final validator denies an unmutated pod independently")


if __name__ == "__main__":
    main()
