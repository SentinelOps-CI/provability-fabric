# Getting started

Start with a CLI-only build from a clean clone, then choose the local stack and checks needed for your task. Setup time depends on toolchain availability, downloads and hardware. For contribution norms, see [CONTRIBUTING.md](https://github.com/SentinelOps-CI/provability-fabric/blob/main/CONTRIBUTING.md). For the full launch matrix, see [dev/local-workflows.md](dev/local-workflows.md).

## What you get

Provability Fabric connects **specs and Lean proofs** (where present) to **runtime enforcement** and **auditable evidence**. Guarantees depend on configured trust roots and deployment policy — see [Evidence non-claims](roadmap/evidence-v0.2-status.md#explicit-non-claims).

## Prerequisites

For Step 1, Git and Go 1.23+ suffice for compilation. The optional minimal installer and smoke also need platform archive utilities (`tar` on Unix; `tar.exe` and PowerShell on native Windows). Rust, Node, Docker and Make are for the additional workflows below.

| Tool | Notes |
|------|--------|
| Git | Clone the public repository; initialize external standards only with authorized access when needed |
| Go 1.23+ | CLI (`core/cli/pf`) |
| Rust (stable) | See root `rust-toolchain.toml` |
| Node.js 20+ | Ledger / console |
| Docker | Compose profiles for platform / ledger / full |
| Make | Primary task runner (`just` optional wrappers) |

Windows: prefer **WSL** for SWE-bench / replay harness paths. Native Windows works for CLI, many Rust tests, and Compose.

## Step 1: clone and CLI

```bash
git clone https://github.com/SentinelOps-CI/provability-fabric.git
cd provability-fabric

# Build the CLI
cd core/cli/pf && go build -o pf . && cd ../../..
./core/cli/pf/pf --help            # Windows: core\cli\pf\pf.exe
```

For an isolated first-run functional check, run `bash scripts/test-new-user.sh --minimal` or, in native Windows Command Prompt, `scripts\test-new-user.bat --minimal`. Alternatively use the minimal installer for your platform, which also builds SpecDoc if present and runs that smoke check. See [installation modes](guides/reuse-and-extend.md#install-modes).

The CLI build is the intended public entry point. It does not qualify the evidence/replay workflows. For multi-module development, see the [contribution guide](https://github.com/SentinelOps-CI/provability-fabric/blob/main/CONTRIBUTING.md).

Standards submodules (CERT-V1 / TRACE-REPLAY-KIT) are private upstream dependencies according to the [external dependency guide](https://github.com/SentinelOps-CI/provability-fabric/blob/main/external/README.md). Run the following only for standards-dependent work and with authorized access:

```bash
make dev-standards                 # requires authorized upstream access
```

## Step 2: optional local stack

The evidence and replay components have additional prerequisites, including the external standards. A successful Compose smoke check does not establish full evidence/replay functionality.

```bash
make check-wiring                  # compose ports ↔ code defaults
make platform-up                   # postgres, redis, API plane, sidecar
# or ledger GraphQL loop:
make ledger-up                     # + ledger on :4000
```

| URL | Service |
|-----|---------|
| http://localhost:8000 | API gateway (platform) |
| http://localhost:8006 | Sidecar / policy kernel |
| http://localhost:4000 | Ledger (ledger / full profiles) |
| http://localhost:3000 | Console (**full** profile only) |

Compose smoke without a long sleep:

```bash
make compose-smoke
```

Stop:

```bash
make down                          # or: docker compose down
```

## Step 3: scoped checks

```bash
# Rust workspace smoke (optional; long)
cargo test -p sidecar-watcher --lib

# Ledger unit tests
cd runtime/ledger && npm test && cd ../..

# Docs site preview
pip install -r docs/requirements.txt
mkdocs serve                       # http://127.0.0.1:8000
```

## Where to go next

| Goal | Doc |
|------|-----|
| Day-to-day Make / Just matrix | [dev/local-workflows.md](dev/local-workflows.md) |
| Reuse CLI-only / fork minimal tree | [guides/reuse-and-extend.md](guides/reuse-and-extend.md) |
| Deploy with trust-chain env | [guides/deployment-guide.md](guides/deployment-guide.md) |
| Evidence + CERT formats | [evidence/overview.md](evidence/overview.md) |
| Architecture | [architecture/overview.md](architecture/overview.md) |
| CI / workflows | [reference/ci-reference.md](reference/ci-reference.md) |
| Maintainer remediation status | [internal/remediation-tracker.md](internal/remediation-tracker.md) |

## Honest defaults (Wave 9)

- **DSSE:** unset `PF_ENFORCE_DSSE` means **enforce** (fail-closed). Opt out only with `PF_ENFORCE_DSSE=0` or `false`. When enforcing, set `PF_TRUST_ROOT_PEM`.
- **Tenant / enabled tools:** deny-by-default patterns apply in production-shaped profiles; see deployment guide.
- **Lean in-repo ≠ every path proven.** Treat proofs as assets next to enforcement and evidence, not as a blanket warranty.
