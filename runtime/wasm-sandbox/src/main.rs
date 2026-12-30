// SPDX-License-Identifier: Apache-2.0
// Copyright 2025 Provability-Fabric Contributors

use anyhow::{ensure, Context, Result};
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::fs::File;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::time::Instant;
use wasmtime::{Config, Engine, Linker, Module, Store, StoreLimits, StoreLimitsBuilder};
use wasmtime_wasi::{
    p2::pipe::MemoryInputPipe,
    preview1::{self, WasiP1Ctx},
    I32Exit, WasiCtxBuilder,
};

struct Host {
    limits: StoreLimits,
    wasi: WasiP1Ctx,
}

const MAX_MODULE_BYTES: u64 = 16 * 1024 * 1024;
const MAX_LINEAR_MEMORY_BYTES: usize = 64 * 1024 * 1024;
const MAX_TABLE_ELEMENTS: usize = 10_000;

#[derive(Parser)]
#[command(name = "wasm-sandbox")]
#[command(about = "WebAssembly sandbox for third-party adapters")]
struct Args {
    /// Path to a WebAssembly module exporting _start: () -> ().
    #[arg(short, long)]
    module: PathBuf,

    /// Expected SHA256 digest of the exact bytes to execute.
    #[arg(short, long)]
    expected_hash: Option<String>,

    /// Fuel budget, including module instantiation and entrypoint execution.
    #[arg(short, long, default_value = "1000000")]
    fuel_limit: u64,

    /// Permit socket imports without granting access to the host network.
    #[arg(long)]
    allow_network: bool,

    /// Permit path and descriptor imports without preopening host directories.
    #[arg(long)]
    allow_fs: bool,

    /// Provide UTF-8 bytes on guest stdin (fd_read needs --allow-fs).
    #[arg(short, long)]
    input: Option<String>,
}

#[derive(Debug, Serialize)]
struct ExecutionResult {
    success: bool,
    witness: Option<serde_json::Value>,
    error: Option<String>,
    fuel_consumed: u64,
    execution_time_ms: u64,
}

fn read_module(path: &Path) -> Result<Vec<u8>> {
    let file = File::open(path).context("open WebAssembly module")?;
    ensure!(file.metadata()?.is_file(), "module must be a regular file");
    let mut bytes = Vec::new();
    file.take(MAX_MODULE_BYTES + 1).read_to_end(&mut bytes)?;
    ensure!(
        bytes.len() as u64 <= MAX_MODULE_BYTES,
        "module exceeds size limit"
    );
    Ok(bytes)
}

fn build_prohibited_set(
    allow_network: bool,
    allow_fs: bool,
) -> HashSet<(&'static str, &'static str)> {
    let mut set = HashSet::new();
    if !allow_fs {
        for name in [
            "path_open",
            "path_filestat_get",
            "path_symlink",
            "fd_write",
            "fd_read",
            "fd_seek",
            "fd_filestat_get",
            "fd_close",
            "fd_fdstat_get",
        ] {
            set.insert(("wasi_snapshot_preview1", name));
            set.insert(("env", name));
        }
    }
    if !allow_network {
        for name in ["sock_send", "sock_recv", "sock_connect", "sock_accept"] {
            set.insert(("wasi_snapshot_preview1", name));
            set.insert(("env", name));
        }
    }
    set
}

fn verify_bytes(bytes: &[u8], expected: Option<&str>) -> Result<()> {
    ensure!(
        bytes.len() as u64 <= MAX_MODULE_BYTES,
        "module exceeds size limit"
    );
    if let Some(expected) = expected {
        let actual = hex::encode(Sha256::digest(bytes));
        ensure!(expected == actual, "module SHA256 mismatch");
    }
    Ok(())
}

fn engine() -> Result<Engine> {
    let mut config = Config::new();
    config.consume_fuel(true);
    Engine::new(&config)
}

fn execute(engine: &Engine, module: &Module, args: &Args) -> Result<ExecutionResult> {
    let fuel = args.fuel_limit;
    ensure!(fuel > 0, "fuel limit must be positive");
    let prohibited = build_prohibited_set(args.allow_network, args.allow_fs);
    for import in module.imports() {
        let key = (import.module(), import.name());
        ensure!(
            !prohibited.contains(&key),
            "prohibited import: {}::{}",
            key.0,
            key.1
        );
    }

    // Only the explicit input is visible to the guest. Keep stdout exclusively
    // for the host's JSON result, including when descriptor imports are allowed.
    let input = args.input.as_deref().unwrap_or("{}");
    let wasi = WasiCtxBuilder::new()
        .stdin(MemoryInputPipe::new(input.as_bytes().to_vec()))
        .allow_tcp(false)
        .allow_udp(false)
        .allow_ip_name_lookup(false)
        .build_p1();
    let mut linker = Linker::new(engine);
    preview1::add_to_linker_sync(&mut linker, |host: &mut Host| &mut host.wasi)?;
    let limits = StoreLimitsBuilder::new()
        .memory_size(MAX_LINEAR_MEMORY_BYTES)
        .table_elements(MAX_TABLE_ELEMENTS)
        .instances(1)
        .memories(1)
        .tables(1)
        .trap_on_grow_failure(true)
        .build();
    let mut store = Store::new(engine, Host { limits, wasi });
    store.limiter(|host| &mut host.limits);
    store.set_fuel(fuel)?;

    let start = Instant::now();
    let outcome = (|| -> Result<()> {
        let instance = linker
            .instantiate(&mut store, module)
            .context("instantiate guest")?;
        let entry = instance
            .get_typed_func::<(), ()>(&mut store, "_start")
            .context("guest must export _start: () -> ()")?;
        match entry.call(&mut store, ()) {
            Ok(()) => Ok(()),
            Err(err) if matches!(err.downcast_ref::<I32Exit>(), Some(I32Exit(0))) => Ok(()),
            Err(err) => Err(err).context("guest execution failed"),
        }
    })();
    let consumed = fuel
        .checked_sub(store.get_fuel()?)
        .context("invalid fuel accounting")?;
    Ok(ExecutionResult {
        success: outcome.is_ok(),
        // A successful return is execution evidence, not a proof witness.
        witness: None,
        error: outcome.err().map(|error| format!("{error:#}")),
        fuel_consumed: consumed,
        execution_time_ms: u64::try_from(start.elapsed().as_millis()).unwrap_or(u64::MAX),
    })
}

fn main() -> Result<()> {
    let args = Args::parse();
    ensure!(args.fuel_limit > 0, "fuel limit must be positive");
    // Hash and compile the same immutable byte buffer; do not reopen the path.
    let bytes = read_module(&args.module)?;
    verify_bytes(&bytes, args.expected_hash.as_deref())?;
    let engine = engine()?;
    let module = Module::new(&engine, &bytes).context("compile guest")?;
    let result = execute(&engine, &module, &args)?;
    println!("{}", serde_json::to_string_pretty(&result)?);
    if !result.success {
        std::process::exit(1);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(wat: &str, fuel: u64) -> Result<ExecutionResult> {
        let engine = engine()?;
        let module = Module::new(&engine, wat)?;
        let mut args = Args::parse_from(["sandbox", "-m", "unused.wasm"]);
        args.fuel_limit = fuel;
        execute(&engine, &module, &args)
    }

    #[test]
    fn real_entrypoint_executes_and_reports_fuel() {
        let result = run("(module (func (export \"_start\") nop))", 1000).unwrap();
        assert!(result.success);
        assert!(result.fuel_consumed > 0 && result.fuel_consumed <= 1000);
        assert!(result.witness.is_none());
        assert!(result.error.is_none());
    }

    #[test]
    fn guest_trap_is_not_reported_as_success() {
        let result = run("(module (func (export \"_start\") unreachable))", 1000).unwrap();
        assert!(!result.success);
        assert!(result.error.is_some());
        assert!(result.witness.is_none());
    }

    #[test]
    fn entrypoint_fuel_exhaustion_fails() {
        let result = run("(module (func (export \"_start\") (loop br 0)))", 100).unwrap();
        assert!(!result.success);
        assert!(result.fuel_consumed <= 100);
    }

    #[test]
    fn instantiation_fuel_exhaustion_fails() {
        let result = run(
            "(module (func $init (loop br 0)) (start $init) (func (export \"_start\")))",
            100,
        )
        .unwrap();
        assert!(!result.success);
        assert!(result.fuel_consumed <= 100);
    }

    #[test]
    fn unresolved_imports_fail() {
        for import in ["wasi_snapshot_preview1", "env", "unknown"] {
            let wat =
                format!("(module (import \"{import}\" \"f\" (func)) (func (export \"_start\")))");
            assert!(!run(&wat, 1000).unwrap().success);
        }
    }

    #[test]
    fn missing_and_wrong_entrypoints_fail() {
        for wat in [
            "(module)",
            "(module (func (export \"_start\") (param i32)))",
        ] {
            assert!(!run(wat, 1000).unwrap().success);
        }
    }

    #[test]
    fn memory_limits_apply_at_instantiation_and_growth() {
        assert!(
            !run("(module (memory 1025) (func (export \"_start\")))", 1000)
                .unwrap()
                .success
        );
        assert!(
            !run(
                "(module (memory 1) (func (export \"_start\") i32.const 1024 memory.grow drop))",
                100_000
            )
            .unwrap()
            .success
        );
    }

    #[test]
    fn hash_validation_binds_the_exact_bytes() {
        let bytes = b"\0asm\x01\0\0\0";
        let digest = hex::encode(Sha256::digest(bytes));
        assert!(verify_bytes(bytes, Some(&digest)).is_ok());
        assert!(verify_bytes(bytes, Some("incorrect")).is_err());
        assert!(verify_bytes(b"(module)", Some(&digest)).is_err());
    }

    #[test]
    fn rejects_zero_fuel() {
        assert!(run("(module (func (export \"_start\")))", 0).is_err());
    }

    #[test]
    fn wasi_exit_status_is_respected() {
        for status in [0, 1] {
            let wat = format!(
                r#"(module
                (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
                (memory (export "memory") 1)
                (func (export "_start") i32.const {status} call $exit))"#
            );
            let result = run(&wat, 1000).unwrap();
            assert_eq!(result.success, status == 0, "{result:?}");
            assert!(result.witness.is_none());
        }
    }

    #[test]
    fn scan_prohibited_ops_respects_independent_flags() {
        for fs in [false, true] {
            for network in [false, true] {
                let prohibited = build_prohibited_set(network, fs);
                for namespace in ["wasi_snapshot_preview1", "env"] {
                    assert_eq!(prohibited.contains(&(namespace, "path_open")), !fs);
                    assert_eq!(prohibited.contains(&(namespace, "sock_recv")), !network);
                }
            }
        }
    }

    /// Compare complete sets, including the absence of unexpected entries.
    /// The offline Lean build independently regenerates this reference.
    #[test]
    fn import_filter_matches_lean_for_every_configuration() {
        #[derive(serde::Deserialize)]
        struct Table<'a> {
            network: bool,
            fs: bool,
            #[serde(borrow)]
            blocked: HashSet<(&'a str, &'a str)>,
        }
        let mut seen = HashSet::new();
        for line in include_str!("../import-tables.jsonl").lines() {
            let table: Table<'_> = serde_json::from_str(line).unwrap();
            assert!(seen.insert((table.network, table.fs)));
            assert_eq!(build_prohibited_set(table.network, table.fs), table.blocked);
        }
        assert_eq!(seen.len(), 4);
    }

    #[test]
    fn guest_reads_explicit_input_only_with_descriptor_imports_enabled() {
        // Read one byte from fd 0 through a single iovec and require ASCII 'A'.
        let wat = r#"(module
            (import "wasi_snapshot_preview1" "fd_read"
                (func $read (param i32 i32 i32 i32) (result i32)))
            (memory (export "memory") 1)
            (data (i32.const 0) "\10\00\00\00\01\00\00\00")
            (func (export "_start")
                i32.const 0 i32.const 0 i32.const 1 i32.const 8 call $read
                if unreachable end
                i32.const 16 i32.load8_u i32.const 65 i32.ne
                if unreachable end))"#;
        let engine = engine().unwrap();
        let module = Module::new(&engine, wat).unwrap();
        let mut args =
            Args::parse_from(["sandbox", "-m", "unused.wasm", "-i", "A", "--allow-network"]);
        let error = execute(&engine, &module, &args).unwrap_err();
        assert!(error.to_string().contains("prohibited import"));
        args.allow_fs = true;
        let result = execute(&engine, &module, &args).unwrap();
        assert!(result.success, "{result:?}");
        args.input = Some("B".into());
        assert!(!execute(&engine, &module, &args).unwrap().success);
    }
}
