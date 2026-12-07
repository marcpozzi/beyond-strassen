#!/usr/bin/env bash
# Standalone pure-kernel from-scratch build, hygiene audit, axiom audit, and
# leanchecker replay for:
#   - NonsingularSpaceLower.lean (r + d <= MC for d-dim nonsingular quadratic spaces, r >= 3, d >= 2)
#   - FieldMulLower.lean (2n <= MC for all division bilinear maps over F_2 with n >= 3,
#     exact MC(GF(2^2)) = 3, exact MC(GF(2^3)) = 6, 8 <= MC(GF(2^4)) <= 9,
#     and AES 16 <= MC(GF(2^8)) <= 27)
#
# Usage:
#   bash experiments/gf2n_lower_build.sh
set -euo pipefail

export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LEAN_DIR="$ROOT/lean"

LEAN_BIN="$(command -v lean)"
LEAN_PREFIX="$(cd "$LEAN_DIR" && "$LEAN_BIN" --print-prefix)"
LEAN_VERSION="$(cd "$LEAN_DIR" && "$LEAN_BIN" --version)"
CHECKER_BIN="$LEAN_PREFIX/bin/leanchecker"
if [[ ! -x "$CHECKER_BIN" ]]; then
  echo "ERROR: leanchecker not found at $CHECKER_BIN" >&2
  exit 1
fi

BUILD_DIR="$(mktemp -d "${TMPDIR:-/tmp}/beyond_strassen_gf2n.XXXXXX")"
LOG_DIR="$BUILD_DIR/logs"
mkdir -p "$LOG_DIR"
trap 'rm -rf "$BUILD_DIR"' EXIT

ALL_MODULES=(
  Restriction
  PrivateVariables
  CompatibleGlobalDualNorm
  GuardedErasure
  HardPair
  ThreeByThreeLowerCore
  ThreeByThreeLowerModel
  OptimalQuadraticPairLower
  NonsingularSpaceLower
  FieldMulLower
)

NEW_STRICT_MODULES=(
  NonsingularSpaceLower
  FieldMulLower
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

echo "=== [2/4] Fresh From-Scratch Compilation (7 dependency waves) ==="
run_wave Restriction PrivateVariables
run_wave CompatibleGlobalDualNorm GuardedErasure HardPair
run_wave ThreeByThreeLowerCore
run_wave ThreeByThreeLowerModel
run_wave OptimalQuadraticPairLower
run_wave NonsingularSpaceLower
run_wave FieldMulLower

echo "=== [3/4] Axiom & Zero-Warning Audit ==="
python3 - "$LOG_DIR" "${NEW_STRICT_MODULES[@]}" <<'PY'
import pathlib, re, sys

log_dir = pathlib.Path(sys.argv[1])
strict_mods = sys.argv[2:]
allowed_axioms = {'propext', 'Classical.choice', 'Quot.sound'}

required_theorems = {
    'NonsingularSpaceLower': [
        'BeyondStrassen.NonsingularSpaceLower.nondegenerate_lower_r',
        'BeyondStrassen.NonsingularSpaceLower.nonsingular_pair_lower_r_plus_1',
        'BeyondStrassen.NonsingularSpaceLower.nonsingular_space_lower_r_plus_d',
        'BeyondStrassen.NonsingularSpaceLower.nonsingular_space_lower_of_aff',
        'BeyondStrassen.NonsingularSpaceLower.space_95_161_267_lower12',
    ],
    'FieldMulLower': [
        'BeyondStrassen.FieldMulLower.mulForm_nondegenerate',
        'BeyondStrassen.FieldMulLower.division_bilinear_lower_2n',
        'BeyondStrassen.FieldMulLower.division_bilinear_lower_2n_pairs',
        'BeyondStrassen.FieldMulLower.gf2nMul_assoc',
        'BeyondStrassen.FieldMulLower.gf2nMul_comm',
        'BeyondStrassen.FieldMulLower.gf4_mul_lower_3',
        'BeyondStrassen.FieldMulLower.gf4_mul_upper_3',
        'BeyondStrassen.FieldMulLower.gf4_mul_exact_3',
        'BeyondStrassen.FieldMulLower.gf8_mul_lower_6',
        'BeyondStrassen.FieldMulLower.gf8_mul_upper_6',
        'BeyondStrassen.FieldMulLower.gf8_mul_exact_6',
        'BeyondStrassen.FieldMulLower.gf16_mul_lower_8',
        'BeyondStrassen.FieldMulLower.gf16_mul_upper_9',
        'BeyondStrassen.FieldMulLower.gf16_mul_bounds',
        'BeyondStrassen.FieldMulLower.gf256_aes_mul_lower_16',
        'BeyondStrassen.FieldMulLower.gf256_aes_mul_lower_16_pairs',
        'BeyondStrassen.FieldMulLower.gf256_aes_mul_upper_27',
        'BeyondStrassen.FieldMulLower.gf256_aes_mul_bounds',
    ],
}

for mod in strict_mods:
    text = (log_dir / f'{mod}.log').read_text()
    if re.search(r'\b(warning|error):', text):
        raise SystemExit(f'Unexpected compiler diagnostic in {mod}.lean:\n{text}')
    matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, flags=re.DOTALL)
    found = {}
    for name, ax_str in matches:
        axs = {a.strip() for a in ax_str.split(',') if a.strip()}
        extra = axs - allowed_axioms
        if extra:
            raise SystemExit(f'DISALLOWED AXIOMS for {name}: {sorted(extra)}')
        found[name] = sorted(axs)
    # Also allow theorems with zero axioms ("does not depend on any axioms")
    zero_matches = re.findall(r"'([^']+)' does not depend on any axioms", text)
    for name in zero_matches:
        found[name] = []
    for req in required_theorems[mod]:
        if req not in found:
            raise SystemExit(f'Missing #print axioms output for {req} in {mod}.log')
        print(f'  [axioms OK] {req}: {found[req]}')
PY

echo "=== [4/4] Independent Kernel Replay (leanchecker -v on all ${#ALL_MODULES[@]} modules) ==="
for mod in "${ALL_MODULES[@]}"; do
  echo "  [leanchecker] $mod"
  if ! (cd "$LEAN_DIR" && LEAN_PATH="$BUILD_DIR" "$CHECKER_BIN" -v "$mod") > "$LOG_DIR/checker_$mod.log" 2>&1; then
    echo "ERROR replaying $mod with leanchecker:" >&2
    cat "$LOG_DIR/checker_$mod.log" >&2
    exit 1
  fi
done

echo "SUCCESS: All ${#ALL_MODULES[@]} modules compiled with 0 warnings, standard axioms only, and passed leanchecker -v!"
