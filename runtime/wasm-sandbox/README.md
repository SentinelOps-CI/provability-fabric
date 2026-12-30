# WASM sandbox

This CLI uses Wasmtime 36 and WASI Preview 1 to run one third-party adapter.
It reads a regular file once, checks the optional SHA-256 digest of those exact
bytes, compiles them and calls the exported `_start: () -> ()` function. Each
invocation has a fresh store. Guest state ends with the invocation.

## Build and run

Use the repository's Rust toolchain from the workspace root.

```bash
cargo build --locked -p wasm-sandbox
cargo test --locked -p wasm-sandbox
cargo run --locked -p wasm-sandbox -- --module path/to/command.wasm
```

For a command that reads from standard input, enable descriptor imports and
provide a trusted digest in `EXPECTED_SHA256`.

```bash
cargo run --locked -p wasm-sandbox -- \
  --module path/to/command.wasm \
  --expected-hash "$EXPECTED_SHA256" \
  --fuel-limit 2000000 \
  --allow-fs --input '{"key":"value"}'
```

## Options and limits

| Option | Default | Effect |
| --- | --- | --- |
| `--module`, `-m` | Required | Path to a core WebAssembly binary or text file of at most 16 MiB |
| `--expected-hash`, `-e` | Omitted | Check the file against a lowercase SHA-256 hex digest before compilation |
| `--fuel-limit`, `-f` | 1000000 | Positive Wasmtime fuel budget shared between initialization and the command |
| `--allow-network` | Off | Lift the socket import filter. No host network capabilities are granted |
| `--allow-fs` | Off | Lift the path and descriptor import filter, including `fd_read`. No host directories are preopened |
| `--input`, `-i` | `{}` | Supply UTF-8 bytes to guest stdin in memory |

Guest environment variables, arguments and standard streams are separate from
the host. The guest has no inherited files or sockets. Guest output is discarded.
The store permits one instance, one linear memory up to 64 MiB and one table
up to 10,000 elements. A failed growth request traps. Fuel accounts for guest
instructions. It provides no wall-clock deadline or limit on compilation,
host calls or the operating system resources of the process.

## Result

After an execution attempt the CLI writes one JSON object to stdout.
`success` records a normal return or WASI exit code zero from the command.
`error` describes a failed initialization or call. `fuel_consumed` covers both
phases and `execution_time_ms` excludes loading and compilation. `witness` is
null because executing a guest does not establish a proof of its result.

Failures exit nonzero. Argument, digest, compilation and prohibited-import
errors are reported on stderr before execution. Callers must check the exit
status even when there is no JSON output.

## Lean checks

Run `make lean-offline` from the workspace root with the pinned Lean compiler.
It proves the import criterion and regenerates all four filter configurations
from `Runtime.WasiImports` for comparison with `import-tables.jsonl`. The Rust
tests compare those tables with the sets used before instantiation. The
separate syscall model in `Sandbox.lean` proves properties of supplied traces.
Neither check establishes the correctness of Wasmtime or of an arbitrary guest.
