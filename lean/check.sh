#!/usr/bin/env bash
# Clean build, comparison of statements and axioms with audit.txt, and a
# second pass through the kernel. Needs a built Mathlib:
#   LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PACKAGE_DIR:?set LEAN_PACKAGE_DIR to the .lake/packages folder with Mathlib}"
if grep -rnwE 'sorry|admit|axiom|native_decide|unsafe|implemented_by|extern' Misere Misere.lean; then
  echo "found a disallowed shortcut" >&2; exit 1
fi
toolchain="+$(cat lean-toolchain)"
lean=$(command -v lean || echo "$HOME/.elan/bin/lean")
out=.lake/direct
rm -rf "$out"; mkdir -p "$out/Misere"
LEAN_PATH="$out:$(printf '%s:' "$LEAN_PACKAGE_DIR"/*/.lake/build/lib/lean)"; export LEAN_PATH
# Modules on one line do not depend on each other and are built at the same time.
waves="Game
Rule Nim
Word
Moves
Outcome Game54 Game145
Winning
Consequences
Bounded
Main
WeakPeriodicity"
modules=$(echo $waves)
test "$(echo $modules | wc -w)" -eq "$(ls Misere/*.lean | wc -l)" || { echo "module list is out of date" >&2; exit 1; }
flags="-DautoImplicit=false -DrelaxedAutoImplicit=false"
while read -r wave; do
  pids=()
  for m in $wave; do
    "$lean" "$toolchain" $flags -o "$out/Misere/$m.olean" "Misere/$m.lean" & pids+=($!)
  done
  for pid in "${pids[@]}"; do wait "$pid"; done
  echo "built $wave"
done <<< "$waves"
"$lean" "$toolchain" $flags -o "$out/Misere.olean" Misere.lean
"$lean" "$toolchain" Audit.lean > .lake/audit.log
if [ "${1:-}" = --write-audit ]; then cp .lake/audit.log audit.txt; fi
diff -u audit.txt .lake/audit.log
export toolchain checker="${lean%lean}leanchecker"
echo $modules | tr ' ' '\n' | xargs -P "${JOBS:-3}" -I{} sh -c '"$checker" "$toolchain" "Misere.{}" && echo "kernel accepts {}"'
echo PASS
