#!/bin/bash
# Called only on re-encoded candidates from this experiment.
set -euo pipefail
test "$(id -u)" != 0
test ! -w /wire
test ! -w /check-cert
test "$(ls /sys/class/net)" = lo
id
grep -E '^(CapEff|NoNewPrivs):' /proc/self/status
echo "interfaces: $(ls /sys/class/net)"
sha256sum /check-cert
for case in scrooge john dependent bad-binding; do
  code=0
  response=$(/check-cert --mode linear-input-last "/wire/$case.cnf.json" \
             "/wire/$case.trace.json" 2>&1) || code=$?
  printf '%s\t%s\t%s\n' "$case" "$code" "$response" >> /result/verdicts.tsv
  printf '%s exit=%s %s\n' "$case" "$code" "$response"
  # Check the whole message and exit code against expected.json downstream.
  if (( code > 1 )); then echo 'Input or execution error.' >&2; exit 1; fi
done
