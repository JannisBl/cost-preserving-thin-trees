#!/usr/bin/env bash
# Check all project modules, then print the selected results in Audit.lean.
set -euo pipefail
cd -- "$(dirname -- "$0")"
if ! command -v lake >/dev/null && [[ -x "$HOME/.elan/bin/lake" ]]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
lake build
python3 Vendor/prepare.py --check
lake env lean --run CheckStrategy.lean
report=$(mktemp .lake/axioms.XXXXXXXX)
trap 'rm -f "$report"' EXIT
# A single traversal loads the private dependencies of all named results.
# For the individual interactive commands, open Audit.lean in VS Code.
lake env lean CheckAll.lean | tee "$report"
# A new hypothesis added to a theorem type still needs human review.
awk '
  NR == FNR { if ($1 == "#print" && $2 == "axioms") expected++; next }
  /does not depend on any axioms/ { seen++; next }
  /depends on axioms: \[/ {
    seen++
    sub(/^.*depends on axioms: \[/, "")
    sub(/\]$/, "")
    n = split($0, names, ", ")
    for (i = 1; i <= n; i++)
      if (names[i] != "propext" && names[i] != "Classical.choice" && names[i] != "Quot.sound") {
        print "Unexpected axiom " names[i] > "/dev/stderr"
        failed = 1
      }
  }
  END {
    if (!expected || seen != expected) {
      print "Expected " expected " audit results and saw " seen > "/dev/stderr"
      exit 1
    }
    if (failed) exit 1
    print "Verified the axiom lists of " seen " declarations."
  }
' Audit.lean "$report"
