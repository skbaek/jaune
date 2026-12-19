#!/usr/bin/env bash
# The jump-destination control for EIP-8024 (goal C, G4; programme D8 and R3).
#
# At the v21 conformance pin, `pinnedJumpDestinationsFrom` aliases the legacy walk.
# Their equality is definitional and has no sampled duplicate here. The
# compiled interpreter reads each frame's jump destinations from the table
# `JumpTable.ofCode`, one forward scan of the code (`opStarts`), whose lookup
# is `jumpable` by theorem (`JumpTable.get_eq`, through
# `jumpable_eq_jumpdestOk`). This gate checks the remaining unproved bridge,
# from the walk to that table and so to `jumpable`: reproducible 64 KiB blobs,
# compared position by position, with per-phase timings. EIP-7954 supplies the
# code ceiling.
#
# The original backward scan was too slow for seven of these inputs. Keep
# the whole consecutive range in the control. Pass --seeds to run others.
#
# Usage: scripts/check-jumpdest.sh [--seeds "s1 s2 ..."] [--size N]
#   defaults: seeds 20260905 through 20260920; size 65536.
#
# CLI contract: exit 0 iff the control held on every seed; the last line is a
# single verdict. Light: no corpus, no Lean elaboration, no lock. Reads the
# built binary and never builds it.

set -uo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(dirname "$SCRIPT_DIR")"
BIN="$ROOT/.lake/build/bin/jaune"
SEEDS="20260905 20260906 20260907 20260908 20260909 20260910 20260911 20260912 20260913 20260914 20260915 20260916 20260917 20260918 20260919 20260920"
SIZE=65536
while [ $# -gt 0 ]; do
  case "$1" in
    --seeds) SEEDS="$2"; shift 2 ;;
    --size) SIZE="$2"; shift 2 ;;
    *) echo "usage: scripts/check-jumpdest.sh [--seeds \"s1 s2 ...\"] [--size N]" >&2; exit 2 ;;
  esac
done
if [ ! -x "$BIN" ]; then
  echo "REGRESSION — jumpdest: jaune binary not found at $BIN; build the executable first"
  exit 2
fi
FAILS=0; RUNS=0; SLOWEST=0; SLOWSEED=""
for s in $SEEDS; do
  RUNS=$((RUNS + 1))
  START=$(date +%s%N)
  OUT="$("$BIN" --jumpdest-control "$s" 1 "$SIZE" 2>&1)"; RC=$?
  END=$(date +%s%N)
  MS=$(( (END - START) / 1000000 ))
  printf '%s\n' "$OUT" | grep -E '^blob' | sed "s/^blob 0/seed $s/"
  if [ "$RC" -ne 0 ] || ! printf '%s\n' "$OUT" | grep -q '^OK'; then
    FAILS=$((FAILS + 1)); printf '%s\n' "$OUT" | grep -E '^RED|error' | head -3
  fi
  if [ "$MS" -gt "$SLOWEST" ]; then SLOWEST=$MS; SLOWSEED=$s; fi
done
if [ "$RUNS" -eq 0 ]; then
  echo "RED — jumpdest: no seeds selected; an empty comparison is not evidence"
  exit 1
fi
if [ "$FAILS" -ne 0 ]; then
  echo "RED — jumpdest: $FAILS of $RUNS seed(s) disagreed at $SIZE bytes; see the lines above"
  exit 1
fi
echo "OK — jumpdest: pinned walk = jump table (= jumpable) on $RUNS blob(s) × $SIZE bytes (seeds $SEEDS); slowest blob $SLOWEST ms (seed $SLOWSEED)"
exit 0
