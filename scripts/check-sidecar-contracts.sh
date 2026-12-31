#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Cargo normally succeeds when a test filter matches nothing. Require each
# expected verdict as well as a successful exit from every test binary.
set -euo pipefail
cd "$(dirname "$0")/.."
log=$(mktemp)
trap 'rm -f "$log"' EXIT

run_required() {
  local target=$1 test_name
  shift
  local -a selector=(--lib)
  if [[ "$target" != lib ]]; then
    selector=(--test "$target")
  fi
  cargo test --locked -p sidecar-watcher "${selector[@]}" -- \
    --exact --test-threads=1 --format pretty --color never "$@" | tee "$log"
  for test_name in "$@"; do
    if ! grep -Fxq "test $test_name ... ok" "$log"; then
      printf 'Missing passing test in %s: %s\n' "$target" "$test_name" >&2
      exit 1
    fi
  done
}

check_monitor() {
  # The monitor unit case exercises repeated events within 100 prefixes.
  # The egress v2 certificate uses a pinned Ed25519 key.
  run_required lib \
    ni_monitor::tests::test_ni_monitor_verdict_consistency \
    egress_cert::tests::test_egress_certificate_validation \
    egress_cert::tests::test_egress_certificate_schema_validation \
    egress_cert::tests::signature_requires_pinned_key_and_unchanged_content \
    egress_cert::tests::test_egress_certificate_export_import \
    egress_cert::tests::test_egress_certificate_expiry_handling

  run_required ni_monitor_egress \
    ten_thousand_distinct_prefixes_at_capacity \
    test_egress_certificate_sign_and_verify \
    test_egress_certificate_schema_fields
}

check_events() {
  run_required lib \
    events::tests::test_event_mediation \
    events::tests::test_operation_args_hashing
  run_required events_plan_dsl \
    test_event_mediator_matches_plan_node \
    test_event_mediator_rejects_unknown_operation \
    rejects_missing_plan_and_mismatched_commitments \
    rejects_inconsistent_event_and_unplanned_output
}

check_declassification() {
  run_required lib \
    declassify::tests::test_well_formed_declass_block \
    declassify::tests::test_ill_formed_declass_block \
    declassify::tests::test_declass_enforcement
  run_required declassify_engine \
    test_declassify_engine_basic \
    test_declassify_engine_widening_rejected \
    test_declassify_engine_cycle_rejected \
    test_declassify_engine_widen_rule_rejected \
    rejects_missing_rule_or_unmet_conditions \
    rejects_missing_derivation
}

case "${1:-all}" in
  monitor) check_monitor ;;
  events) check_events ;;
  declassification) check_declassification ;;
  all) check_monitor; check_events; check_declassification ;;
  *) echo "Unknown sidecar suite: $1" >&2; exit 2 ;;
esac
