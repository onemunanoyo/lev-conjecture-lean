#!/usr/bin/env bash
set -euo pipefail
S=$(cd "$(dirname "$0")" && pwd)
M=$(cd "${1:?usage: ./replay.sh /path/to/mathlib4 [/path/to/log]}" && pwd)
LOG=${2:-"$S/replay.log"}
PIN=8f9d9cff6bd728b17a24e163c9402775d9e6a365
test "$(git -C "$M" rev-parse HEAD)" = "$PIN"
lean --version | grep -F 'version 4.28.0'
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
cd "$M"
: > "$LOG"
for name in Spec Limit Collision BadCount BadSets Atoms Largest Intervals Gaps Rough Uniform Sym Inversion LongCollision Cutoff Squeeze Reduction CollisionBridge Relative Main StatementAudit Raw FixedTarget; do
  printf '\n== %s ==\n' "$name" | tee -a "$LOG"
  env LEAN_PATH="$T" lake env lean --trust=0 --root="$S" -o "$T/$name.olean" "$S/$name.lean" | tee -a "$LOG"
done
if grep -E 'sorryAx|declaration uses .sorry.|error:' "$LOG"; then exit 1; fi
grep -F "'LevSpec.lev' depends on axioms: [propext, Classical.choice, Quot.sound]" "$LOG"
grep -F "'LevSpec.lev_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]" "$LOG"
grep -F "'independentResult' depends on axioms: [propext, Classical.choice, Quot.sound]" "$LOG"
grep -F "'LevSpec.total_miss_probability_zero' depends on axioms: [propext, Classical.choice, Quot.sound]" "$LOG"
printf 'Clean source replay and final axiom audit: PASS\n' | tee -a "$LOG"
