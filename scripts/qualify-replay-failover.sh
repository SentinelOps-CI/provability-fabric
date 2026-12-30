#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Execute as an unprivileged user in a private, loopback-only network namespace.
set -euo pipefail
binary=${1:?expected the kms-proxy test executable}
[[ -x $binary && $EUID -ne 0 ]]
[[ $(ip -o link show | awk -F': ' '{print $2}') == lo ]] || {
  echo "This test needs a loopback-only network namespace" >&2
  exit 1
}
export PATH="$(pg_config --bindir):$PATH"
export PGHOST=127.0.0.1 PGUSER=postgres PGDATABASE=postgres PGCONNECT_TIMEOUT=3
work=$(mktemp -d)
primary=$work/primary
standby=$work/standby
cleanup() {
  local result=$?
  for node in "$standby" "$primary"; do
    if [[ -f $node/postmaster.pid ]]; then
      pg_ctl -D "$node" -m immediate -w stop || result=1
    fi
  done
  if ((result)); then tail -n 40 "$work"/*.log >&2 || true; fi
  rm -rf "$work"
  exit "$result"
}
trap cleanup EXIT
sql() { psql -XAtq -v ON_ERROR_STOP=1 -p "$1" -c "$2"; }
check_phase() {
  export PF_TEST_KMS_DATABASE_URL="postgres://postgres@127.0.0.1:$1/postgres?sslmode=disable"
  export PF_TEST_REPLAY_PHASE=$2
  timeout 45 "$binary" --ignored --exact tests::postgres_synchronous_promotion |
    tee "$work/$2.out"
  grep -q '^test result: ok. 1 passed; 0 failed;' "$work/$2.out"
}

initdb -U postgres -A trust -D "$primary" --no-locale -E UTF8
cat >> "$primary/postgresql.conf" <<EOF
listen_addresses = '127.0.0.1'
unix_socket_directories = '$work'
port = 55431
fsync = on
wal_level = replica
EOF
pg_ctl -D "$primary" -l "$work/primary.log" -w start
pg_basebackup -d 'host=127.0.0.1 port=55431 user=postgres application_name=replay_ci' \
  -D "$standby" -R -X stream
cat >> "$standby/postgresql.auto.conf" <<EOF
port = 55432
primary_conninfo = 'host=127.0.0.1 port=55431 user=postgres application_name=replay_ci'
EOF
pg_ctl -D "$standby" -l "$work/standby.log" -w start
[[ $(sql 55432 'SELECT pg_is_in_recovery()') == t ]]
echo "synchronous_standby_names = 'FIRST 1 (replay_ci)'" >> "$primary/postgresql.conf"
pg_ctl -D "$primary" reload
sync_query="SELECT count(*) FROM pg_stat_replication WHERE application_name='replay_ci' AND state='streaming' AND sync_state='sync'"
for _ in {1..60}; do
  [[ $(sql 55431 "$sync_query") == 1 ]] && break
  sleep 0.5
done
[[ $(sql 55431 "$sync_query") == 1 ]]
check_phase 55431 reserve
# No replay wait or clean checkpoint between acknowledgement and primary loss.
pg_ctl -D "$primary" -m immediate -w stop
pg_ctl -D "$standby" -w promote
[[ $(sql 55432 'SELECT pg_is_in_recovery()') == f ]]
check_phase 55432 promoted
