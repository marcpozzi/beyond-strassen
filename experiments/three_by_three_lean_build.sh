#!/usr/bin/env bash
# Rebuild and independently replay the unconditional 17-AND lower bound.
set -euo pipefail
cd "$(dirname "$0")/../lean"
three_build=$(mktemp -d)
trap 'rm -rf -- "$three_build"' EXIT
export LEAN_PATH="$three_build"
lean --version
three_pin=$(cat lean-toolchain)
three_version=$(lean --version)
case "$three_version" in
  *"version ${three_pin##*:v},"*) ;;
  *) printf '%s\n' "Expected $three_pin" >&2; exit 1 ;;
esac
three_modules=(Restriction PrivateVariables GuardedErasure HardPair
  ThreeByThreeLowerCore ThreeByThreeLowerModel ThreeByThreeLowerReduction
  ThreeByThreeLowerDecode ThreeByThreeLowerElimination ThreeByThreeLowerSymmetry
  ThreeByThreeLowerCertificate Strassen MatrixLower CopyTerminal MatrixExact
  CopyUpper GeneralSharingUpper ThreeByThreeLowerInterface ThreeByThreeLower)
for three_module in "${three_modules[@]}"; do
  lean -o "$three_build/$three_module.olean" "$three_module.lean" > "$three_build/$three_module.log" 2>&1 || {
    cat "$three_build/$three_module.log"; exit 1;
  }
  cat "$three_build/$three_module.log"
  python3 - "$three_build/$three_module.log" "$three_module.lean" <<'PY'
from pathlib import Path
import re,sys
log=Path(sys.argv[1]).read_text()
assert "declaration uses 'sorry'" not in log
reports=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log)
expected=len(re.findall(r'^#print axioms ',Path(sys.argv[2]).read_text(),flags=re.M))
assert len(reports)+log.count('does not depend on any axioms')==expected
for report in reports:
    found={x.strip() for x in report.split(',') if x.strip()}
    assert found <= {'propext','Quot.sound','Classical.choice'},found
PY
done
three_checker="$(lean --print-prefix)/bin/leanchecker"
for three_module in "${three_modules[@]}"; do
  "$three_checker" -v "$three_module"
done
printf '%s\n' 'Unconditional lower17 and upper21 verified in the same matrix Program interface.'
