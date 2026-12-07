#!/usr/bin/env bash
# Standalone pure-kernel from-scratch build, hygiene audit, axiom audit, and
# leanchecker -v replay for BeyondStrassen.SurplusOneRigidity:
#   - Surplus-1 Rigidity: nonsingular_pair_lower_r_plus_3 (r + 3 <= k for all r >= 9)
#   - Semisingular Pair Bound: semisingular_pair_lower_r_plus_1 (r + 1 <= k for all r >= 2)
#   - Concrete 3x3 Orbit Lifts & Sharpness Witnesses (orbits 191, 419, 19, 100, 28, 76; r=4)
#
# Usage:
#   bash experiments/three_by_three_lower19_build.sh [--write-receipt]
set -euo pipefail

export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LEAN_DIR="$ROOT/lean"
WRITE_RECEIPT=0
if [[ "${1:-}" == "--write-receipt" ]]; then
  WRITE_RECEIPT=1
fi

LEAN_BIN="$(command -v lean)"
LEAN_PREFIX="$(cd "$LEAN_DIR" && "$LEAN_BIN" --print-prefix)"
LEAN_VERSION="$(cd "$LEAN_DIR" && "$LEAN_BIN" --version)"
CHECKER_BIN="$LEAN_PREFIX/bin/leanchecker"
if [[ ! -x "$CHECKER_BIN" ]]; then
  echo "ERROR: leanchecker not found at $CHECKER_BIN" >&2
  exit 1
fi

BUILD_DIR="$(mktemp -d "${TMPDIR:-/tmp}/beyond_strassen_lower19.XXXXXX")"
LOG_DIR="$BUILD_DIR/logs"
mkdir -p "$LOG_DIR"
trap 'rm -rf "$BUILD_DIR"' EXIT

ALL_MODULES=(
  Restriction
  PrivateVariables
  GuardedErasure
  HardPair
  CompatibleGlobalDualNorm
  ThreeByThreeLowerCore
  ThreeByThreeLowerModel
  ThreeByThreeLowerDecode
  ThreeByThreeLowerSymmetry
  OptimalQuadraticPairLower
  SurplusOneRigidity
)

NEW_STRICT_MODULES=(
  SurplusOneRigidity
)

echo "=== Lean Environment ==="
echo "$LEAN_VERSION"
echo "leanchecker: $CHECKER_BIN"
echo "Fresh build directory: $BUILD_DIR"

echo "=== [1/4] Pure-Kernel Source Hygiene Audit (${#ALL_MODULES[@]} modules) ==="
python3 - "$LEAN_DIR" "${ALL_MODULES[@]}" <<'PY'
import pathlib, re, sys

lean_dir = pathlib.Path(sys.argv[1])
mods = sys.argv[2:]
forbidden = [
    (r'\bsorry\b', 'sorry'),
    (r'\badmit\b', 'admit'),
    (r'\bnative_decide\b', 'native_decide'),
    (r'\bofReduceBool\b', 'ofReduceBool'),
    (r'^\s*(?:private\s+|protected\s+)?axiom\b', 'axiom'),
    (r'@\[[^\]]*implemented_by', 'implemented_by'),
    (r'@\[[^\]]*extern\b', 'extern'),
    (r'\bunsafe\s+(?:def|theorem|partial|inductive)\b', 'unsafe'),
]
strict_new_forbidden = [
    (r'\bset_option\b', 'set_option'),
]

def strip_comments(text: str) -> str:
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if text[i:i+2] == '/-':
            depth += 1
            i += 2
        elif depth > 0 and text[i:i+2] == '-/':
            depth -= 1
            i += 2
        elif depth == 0 and text[i:i+2] == '--':
            while i < n and text[i] != '\n':
                i += 1
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == '\n':
                out.append('\n')
            i += 1
    return ''.join(out)

for m in mods:
    p = lean_dir / f'{m}.lean'
    assert p.exists(), f'Missing source file: {p}'
    clean = strip_comments(p.read_text())
    checks = list(forbidden) + (strict_new_forbidden if m == 'SurplusOneRigidity' else [])
    for pat, label in checks:
        hit = re.search(pat, clean, flags=re.MULTILINE)
        if hit:
            raise SystemExit(f'HYGIENE FAIL in {p.name}: forbidden token {label!r}')
print(f'Hygiene audit passed on all {len(mods)} modules (0 sorry, 0 axiom, 0 native_decide, 0 set_option on new module).')
PY

compile_one() {
  local mod="$1"
  echo "  [compile] $mod.lean"
  (
    cd "$LEAN_DIR"
    LEAN_PATH="$BUILD_DIR" "$LEAN_BIN" -o "$BUILD_DIR/$mod.olean" "$mod.lean" > "$LOG_DIR/$mod.log" 2>&1
  )
}

run_wave() {
  local pids=()
  local mods=("$@")
  for mod in "${mods[@]}"; do
    compile_one "$mod" &
    pids+=($!)
  done
  local fail=0
  for idx in "${!pids[@]}"; do
    if ! wait "${pids[$idx]}"; then
      echo "ERROR compiling ${mods[$idx]}.lean:" >&2
      cat "$LOG_DIR/${mods[$idx]}.log" >&2
      fail=1
    fi
  done
  if [[ "$fail" -ne 0 ]]; then
    exit 1
  fi
}

echo "=== [2/4] Fresh From-Scratch Compilation (6 dependency waves) ==="
run_wave Restriction PrivateVariables
run_wave GuardedErasure HardPair CompatibleGlobalDualNorm
run_wave ThreeByThreeLowerCore
run_wave ThreeByThreeLowerModel
run_wave ThreeByThreeLowerDecode ThreeByThreeLowerSymmetry OptimalQuadraticPairLower
run_wave SurplusOneRigidity

echo "=== [3/4] Axiom & Zero-Warning Audit ==="
python3 - "$LOG_DIR" "${NEW_STRICT_MODULES[@]}" <<'PY'
import pathlib, re, sys

log_dir = pathlib.Path(sys.argv[1])
strict_mods = sys.argv[2:]
allowed_axioms = {'propext', 'Classical.choice', 'Quot.sound'}

required_theorems = {
    'SurplusOneRigidity': [
        'BeyondStrassen.SurplusOneRigidity.semisingular_pair_lower_r_plus_1',
        'BeyondStrassen.SurplusOneRigidity.nonsingular_pair_lower_r_plus_3',
        'BeyondStrassen.SurplusOneRigidity.pair_123_174_lower12',
        'BeyondStrassen.SurplusOneRigidity.orbit191_94_266_lower12',
        'BeyondStrassen.SurplusOneRigidity.gf8_triple_95_161_267_lower13',
        'BeyondStrassen.SurplusOneRigidity.pair_176_272_lower8',
        'BeyondStrassen.SurplusOneRigidity.pair_176_272_upper9',
        'BeyondStrassen.SurplusOneRigidity.pair_92_140_lower10',
        'BeyondStrassen.SurplusOneRigidity.orbit28_lower11',
        'BeyondStrassen.SurplusOneRigidity.orbit76_lower14',
        'BeyondStrassen.SurplusOneRigidity.r4_nonsingular_pair_upper6',
    ],
}

for mod in strict_mods:
    text = (log_dir / f'{mod}.log').read_text()
    if re.search(r'\b(warning|error):', text):
        raise SystemExit(f'Unexpected compiler diagnostic in {mod}.lean:\n{text}')
    matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, flags=re.DOTALL)
    no_ax = re.findall(r"'([^']+)' does not depend on any axioms", text)
    found = {}
    for name in no_ax:
        found[name] = []
    for name, ax_str in matches:
        axs = {a.strip() for a in ax_str.split(',') if a.strip()}
        extra = axs - allowed_axioms
        if extra:
            raise SystemExit(f'DISALLOWED AXIOMS for {name}: {sorted(extra)}')
        found[name] = sorted(axs)
    for req in required_theorems[mod]:
        if req not in found:
            raise SystemExit(f'Missing #print axioms output for {req} in {mod}.log')
        print(f'  [axioms OK] {req}: {found[req]}')
PY

echo "=== [4/4] Independent Kernel Replay (leanchecker -v on all ${#ALL_MODULES[@]} modules) ==="
REPLAY_LOG="$BUILD_DIR/replay.txt"
: > "$REPLAY_LOG"
for mod in "${ALL_MODULES[@]}"; do
  echo "  [leanchecker] $mod"
  if ! (cd "$LEAN_DIR" && LEAN_PATH="$BUILD_DIR" "$CHECKER_BIN" -v "$mod") > "$LOG_DIR/checker_$mod.log" 2>&1; then
    echo "ERROR replaying $mod with leanchecker:" >&2
    cat "$LOG_DIR/checker_$mod.log" >&2
    exit 1
  fi
  cat "$LOG_DIR/checker_$mod.log" >> "$REPLAY_LOG"
done

echo "All ${#ALL_MODULES[@]} modules passed leanchecker -v!"

if [[ "$WRITE_RECEIPT" -eq 1 ]]; then
  RECEIPT="$ROOT/certificates/three-by-three-lower19-replay.txt"
  {
    echo "# Surplus-1 Rigidity & 3x3 Orbit Lifts Pure-Kernel Replay Receipt"
    echo "lean_version: $LEAN_VERSION"
    echo "modules_verified: ${#ALL_MODULES[@]}"
    echo ""
    echo "## Exported Theorem Axioms"
    cat "$LOG_DIR/SurplusOneRigidity.log"
    echo ""
    echo "## leanchecker -v Replay Log"
    cat "$REPLAY_LOG"
    echo ""
    echo "## SHA-256 Source & Certificate Checksums"
    (
      cd "$ROOT"
      for mod in "${ALL_MODULES[@]}"; do
        shasum -a 256 "lean/$mod.lean"
      done
      shasum -a 256 "certificates/three-by-three-lower19-sensitivity.json"
      shasum -a 256 "experiments/three_by_three_lower19_sensitivity.py"
    )
  } > "$RECEIPT"
  echo "Wrote replay receipt: $RECEIPT"
fi

echo "SUCCESS: SurplusOneRigidity verified from scratch with 0 warnings and leanchecker -v!"
