#!/bin/bash
# Checks every proof: compiles without errors or warnings, uses no shortcuts, rests only on Lean's
# standard axioms, and passes a second replay through the kernel when leanchecker is available.
# Usage: ./check.sh [file.lean ...]   Set LEAN_BIN to a folder holding `lean` if it is not on PATH.
cd "$(dirname "$0")" || exit 2
[ -n "$LEAN_BIN" ] && PATH="$LEAN_BIN:$PATH"
command -v lean >/dev/null || { echo "lean not found; set LEAN_BIN"; exit 2; }
[ $# -eq 0 ] && set -- *.lean
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0; n=0
for f in "$@"; do
  [ -f "$f" ] || continue
  bad=""
  n=$((n+1)); m="Checked$n"; cp "$f" "$tmp/$m.lean"
  out=$(cd "$tmp" && lean -DwarningAsError=true -o "$m.olean" "$m.lean" 2>&1) || bad="$bad compile"
  # Shortcuts, ignoring comments
  if perl -0pe 's{/-.*?-/}{}gs; s{--[^\n]*}{}g' "$f" | grep -nwE 'sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|opaque|skipKernelTC' ; then bad="$bad shortcut"; fi
  echo "$out" | grep -q 'depend' || bad="$bad no-axiom-report"
  extra=$(echo "$out" | tr '\n' ' ' | grep -oE 'depends on axioms: \[[^]]*\]' | sed 's/.*\[//; s/\]//' | tr ',' '\n' | tr -d ' ' | grep -v '^$' | grep -vxE 'propext|Classical\.choice|Quot\.sound' | sort -u)
  [ -n "$extra" ] && bad="$bad extra-axioms:$extra"
  replay="not available"
  if [ -f "$tmp/$m.olean" ] && command -v leanchecker >/dev/null; then
    if r=$(LEAN_PATH="$tmp" leanchecker "$m" 2>&1); then replay=ok; else replay=FAILED; bad="$bad replay"; echo "$r" | head -5; fi
  fi
  if [ -n "$bad" ]; then echo "FAIL $f:$bad"; echo "$out" | head -20; fail=1; else echo "PASS $f (kernel replay: $replay)"; fi
done
exit $fail
