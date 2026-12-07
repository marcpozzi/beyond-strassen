#!/usr/bin/env bash
# Fresh-build the unconditional 17 proof and the CONDITIONAL 18 reduction.
# The two-output quadraticization hypothesis remains unproved.
set -euo pipefail
cd "$(dirname "$0")/../lean"
pair_build=$(mktemp -d)
trap 'rm -rf -- "$pair_build"' EXIT
export LEAN_PATH="$pair_build"
lean --version
pair_pin=$(cat lean-toolchain)
pair_version=$(lean --version)
case "$pair_version" in
  *"version ${pair_pin##*:v},"*) ;;
  *) printf '%s\n' "Expected $pair_pin" >&2; exit 1 ;;
esac
pair_modules=(Restriction PrivateVariables GuardedErasure HardPair
  ThreeByThreeLowerCore ThreeByThreeLowerModel ThreeByThreeLowerReduction
  ThreeByThreeLowerDecode ThreeByThreeLowerElimination ThreeByThreeLowerSymmetry
  ThreeByThreeLowerCertificate Strassen MatrixLower CopyTerminal MatrixExact
  CopyUpper GeneralSharingUpper ThreeByThreeLowerInterface ThreeByThreeLower
  BooleanPolynomialNormalize QuadraticPairScalars QuadraticPairCounting
  QuadraticPairLower14 QuadraticPairLowerAudit
  ThreeByThreeLower18Elimination ThreeByThreeLower18Certificate ThreeByThreeLower18)
python3 - "$pair_build/source-sha.json" "${pair_modules[@]}" <<'PY'
from pathlib import Path
import hashlib,json,sys
hashes={m:hashlib.sha256(Path(m+'.lean').read_bytes()).hexdigest() for m in sys.argv[2:]}
Path(sys.argv[1]).write_text(json.dumps(hashes))
PY
for pair_module in "${pair_modules[@]}"; do
  printf 'Compiling %s\n' "$pair_module"
  lean -o "$pair_build/$pair_module.olean" "$pair_module.lean" > "$pair_build/$pair_module.log" 2>&1 || {
    cat "$pair_build/$pair_module.log"; exit 1;
  }
  cat "$pair_build/$pair_module.log"
  python3 - "$pair_build/$pair_module.log" "$pair_module.lean" <<'PY'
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
pair_checker="$(lean --print-prefix)/bin/leanchecker"
for pair_module in "${pair_modules[@]}"; do
  "$pair_checker" -v "$pair_module"
done
python3 - "$pair_build/source-sha.json" <<'PY'
from pathlib import Path
import hashlib,json,sys
for m,h in json.loads(Path(sys.argv[1]).read_text()).items():
    assert hashlib.sha256(Path(m+'.lean').read_bytes()).hexdigest()==h,m
print('All 27 module sources remained unchanged during compilation and kernel replay.')
PY
printf '%s\n' 'Verified: unconditional lower17, depth-one pair14, and conditional lower18.'
printf '%s\n' 'NOT proved: PairQuadraticization or the unrestricted pair14 premise.'
