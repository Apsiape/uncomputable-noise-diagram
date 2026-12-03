#!/bin/bash
# Regenerates the listings and runs the programs whose output the written arguments use,
# one process at a time. Run from the package directory:  bash run-all.sh
# Logs go to OUTPUT/; the programs of proofs/ also write their outputs under proofs/results/
# and proofs/private-program/results/. Needs Node.js 24.
#
# The runner stops and exits nonzero when a command fails, naming its log.
cd "$(dirname "$0")" || exit 2
N="node --max-old-space-size=4096"
P="node --max-old-space-size=3072 --max-semi-space-size=8"
mkdir -p OUTPUT

# step <log file> <command...>: appends the command, its output and its exit status to the
# log file; on a nonzero status reports the command and stops the whole run with that status.
step() {
  local log="$1"; shift
  echo "## $*" >> "$log"
  "$@" >> "$log" 2>&1
  local status=$?
  echo "exit=$status" >> "$log"
  if [ "$status" -ne 0 ]; then
    echo "exit $status: $*   [log: $log]" >&2
    exit "$status"
  fi
}

# The four generators rewrite their listings in LISTINGS/.
: > OUTPUT/generators.txt
for f in universal-machine.mjs structural-tape.mjs compact-evaluator.mjs; do
  step OUTPUT/generators.txt $N $f
done
step OUTPUT/generators.txt $N receiver-machine.mjs 10000000000 1000000 LISTINGS/receiver.rows.json

# Control graph, tuple, reservations and counts at w = 10^10.
: > OUTPUT/tuple-and-costs.txt
for f in check-tuple.mjs check-costs.mjs; do
  step OUTPUT/tuple-and-costs.txt $N $f
done

# proofs/: the byte-to-description correspondence, the kernel operations, the control graph, the
# division pairs and the geometry literals (audit.mjs), the kernel listing, the literal values at
# the tuple and the receiver lowering counts.
: > OUTPUT/proofs.txt
step OUTPUT/proofs.txt $P proofs/tee.mjs proofs/results/certificate.txt proofs/audit.mjs --core
step OUTPUT/proofs.txt $P proofs/kernel-listing.mjs
step OUTPUT/proofs.txt $P proofs/tee.mjs proofs/results/tuple-literals.txt proofs/tuple-literals.mjs
step OUTPUT/proofs.txt $P proofs/receiver-check.mjs

# proofs/private-program: the structural decoding and annotated listing, the loop and field forms,
# and the literal values of Table L.
: > OUTPUT/private.txt
for f in audit.mjs forms.mjs literals.mjs; do
  step OUTPUT/private.txt $P proofs/private-program/$f
done

echo "all commands exited with status 0"
