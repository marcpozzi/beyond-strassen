#!/usr/bin/env bash
# Standalone pure-kernel from-scratch build, axiom audit, and leanchecker replay
# for the unconditional 18-AND lower bound on binary 3x3 matrix multiplication:
#   18 <= MC_AND(<3,3,3>) <= 21
#
# Usage:
#   bash experiments/three_by_three_unconditional18_build.sh [--write-receipt]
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

BUILD_DIR="$(mktemp -d "${TMPDIR:-/tmp}/beyond_strassen_u18.XXXXXX")"
LOG_DIR="$BUILD_DIR/logs"
mkdir -p "$LOG_DIR"
trap 'rm -rf "$BUILD_DIR"' EXIT

ALL_MODULES=(
  Restriction
  PrivateVariables
  Strassen
  GuardedErasure
  HardPair
  CompatibleGlobalDualNorm
  ThreeByThreeLowerCore
  MatrixLower
  ThreeByThreeLowerModel
  CopyTerminal
  MatrixExact
  ThreeByThreeLowerReduction
  ThreeByThreeLowerDecode
  ThreeByThreeLowerElimination
  ThreeByThreeLowerSymmetry
  CopyUpper
  OptimalQuadraticPairLower
  ThreeByThreeLowerCertificate
  GeneralSharingUpper
  ThreeByThreeUnconditional18Elimination
  ThreeByThreeLowerInterface
  ThreeByThreeUnconditional18Cert
  ThreeByThreeUnconditional18
)

NEW_STRICT_MODULES=(
  OptimalQuadraticPairLower
  ThreeByThreeUnconditional18Cert
  ThreeByThreeUnconditional18
)

echo "=== Lean Environment ==="
echo "$LEAN_VERSION"
echo "leanchecker: $CHECKER_BIN"
echo "Fresh build directory: $BUILD_DIR"

echo "=== [1/4] Pure-Kernel Source Hygiene Audit (23 modules) ==="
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

def strip_comments(text: str) -> str:
    # Remove block comments /- ... -/ (handles nesting) and line comments -- ...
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
    for pat, label in forbidden:
        hit = re.search(pat, clean, flags=re.MULTILINE)
        if hit:
            raise SystemExit(f'HYGIENE FAIL in {p.name}: forbidden token {label!r}')
print(f'Hygiene audit passed on all {len(mods)} modules (0 sorry, 0 axiom, 0 native_decide).')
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

echo "=== [2/4] Fresh From-Scratch Compilation (8 dependency waves) ==="
run_wave Restriction PrivateVariables Strassen
run_wave GuardedErasure HardPair CompatibleGlobalDualNorm
run_wave ThreeByThreeLowerCore MatrixLower
run_wave ThreeByThreeLowerModel CopyTerminal MatrixExact
run_wave ThreeByThreeLowerReduction ThreeByThreeLowerDecode ThreeByThreeLowerElimination ThreeByThreeLowerSymmetry CopyUpper OptimalQuadraticPairLower
run_wave ThreeByThreeLowerCertificate GeneralSharingUpper ThreeByThreeUnconditional18Elimination
run_wave ThreeByThreeLowerInterface ThreeByThreeUnconditional18Cert
run_wave ThreeByThreeUnconditional18

echo "=== [3/4] Axiom & Zero-Warning Audit ==="
python3 - "$LOG_DIR" "${NEW_STRICT_MODULES[@]}" <<'PY'
import pathlib, re, sys

log_dir = pathlib.Path(sys.argv[1])
strict_mods = sys.argv[2:]
allowed_axioms = {'propext', 'Classical.choice', 'Quot.sound'}

required_theorems = {
    'OptimalQuadraticPairLower': [
        'BeyondStrassen.OptimalQuadraticPairLower.optimal_scalar_saturation',
        'BeyondStrassen.OptimalQuadraticPairLower.gauss_sum_sq_le',
        'BeyondStrassen.OptimalQuadraticPairLower.nonsingular_pair_lower_r_plus_2',
        'BeyondStrassen.OptimalQuadraticPairLower.pair_123_174_lower11',
    ],
    'ThreeByThreeUnconditional18Cert': [
        'BeyondStrassen.ThreeByThreeUnconditional18.three_by_three_lower18_of_pair11',
    ],
    'ThreeByThreeUnconditional18': [
        'BeyondStrassen.ThreeByThreeUnconditional18.three_by_three_unconditional_lower18_bits',
        'BeyondStrassen.ThreeByThreeUnconditional18.three_by_three_unconditional_lower18',
        'BeyondStrassen.ThreeByThreeUnconditional18.three_by_three_unconditional_bounds',
    ],
}

for mod in strict_mods:
    text = (log_dir / f'{mod}.log').read_text()
    if re.search(r'\b(warning|error):', text):
        raise SystemExit(f'Unexpected compiler diagnostic in {mod}.lean:\n{text}')
    # Parse possibly multi-line `#print axioms` entries
    matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, flags=re.DOTALL)
    found = {}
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

echo "=== [4/4] Independent Kernel Replay (leanchecker -v on all 23 modules) ==="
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

echo "All 23 modules passed leanchecker -v!"

if [[ "$WRITE_RECEIPT" -eq 1 ]]; then
  RECEIPT="$ROOT/certificates/three-by-three-unconditional18-replay.txt"
  {
    echo "# Unconditional 18 <= MC_AND(<3,3,3>) <= 21 Pure-Kernel Replay Receipt"
    echo "lean_version: $LEAN_VERSION"
    echo "modules_verified: ${#ALL_MODULES[@]}"
    echo ""
    echo "## Exported Theorem Axioms"
    cat "$LOG_DIR/OptimalQuadraticPairLower.log"
    cat "$LOG_DIR/ThreeByThreeUnconditional18Cert.log"
    cat "$LOG_DIR/ThreeByThreeUnconditional18.log"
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
      shasum -a 256 "certificates/three-by-three-unconditional18-cert.json"
      shasum -a 256 "experiments/three_by_three_unconditional18_cert.py"
    )
  } > "$RECEIPT"
  echo "Wrote replay receipt: $RECEIPT"
fi

echo "SUCCESS: Unconditional 18 <= MC_AND(<3,3,3>) <= 21 verified from scratch!"
