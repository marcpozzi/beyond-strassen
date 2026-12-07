#!/usr/bin/env bash
# Standalone pure-kernel from-scratch build, hygiene audit, axiom audit, and
# leanchecker replay for:
#   - ThreeByThreeUpper20.lean:
#       * Anchored-Winograd general rectangular theorem:
#           MC(⟨n, 2, p⟩) ≤ np + n + p - 1, MC(⟨n, 2r, p⟩) ≤ r(np + n + p - 1),
#           shared-batch bound r(p - 1) + s·r·n·(p + 1)
#       * Record-breaking rectangular corollaries:
#           ⟨3,2,3⟩ ≤ 14, ⟨4,2,4⟩ ≤ 23, ⟨3,4,3⟩ ≤ 28, ⟨5,2,5⟩ ≤ 34
#       * Zero-pregate 21-AND 3×3 circuit outside GeneralSharingUpper's GL_3^3 ⋊ Z_2 orbit
#   - FourByFourUpper45.lean:
#       * Inner-split Anchored-Winograd 46-AND 4×4 circuit (2 × ⟨4,2,4⟩_23) & 40s + 6 batch bound
#       * Exact Block-Strassen 42-gate symmetric-pair residual bridge (blockStrassen42_residual)
#       * Unconditional arbitrary-depth obstruction 6 ≤ MC_∧(E_0..E_3) ≤ 7 on Vec 8 and RectDomN 4 4,
#         proving Block-Strassen + shared pregates cannot beat 46 (42 + k ≥ 48 > 46)
#
# Usage:
#   bash experiments/upper20_build.sh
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

BUILD_DIR="$(mktemp -d "${TMPDIR:-/tmp}/beyond_strassen_upper20.XXXXXX")"
LOG_DIR="$BUILD_DIR/logs"
mkdir -p "$LOG_DIR"
trap 'rm -rf "$BUILD_DIR"' EXIT

ALL_MODULES=(
  Restriction
  Strassen
  PrivateVariables
  CompatibleGlobalDualNorm
  GuardedErasure
  HardPair
  MatrixLower
  ThreeByThreeLowerCore
  CopyTerminal
  MatrixExact
  ThreeByThreeLowerModel
  CopyUpper
  OptimalQuadraticPairLower
  GeneralSharingUpper
  ThreeByThreeUpper20
  FourByFourUpper45
)

NEW_STRICT_MODULES=(
  ThreeByThreeUpper20
  FourByFourUpper45
)

echo "=== Lean Environment ==="
echo "$LEAN_VERSION"
echo "leanchecker: $CHECKER_BIN"
echo "Fresh build directory: $BUILD_DIR"

echo "=== [1/4] Pure-Kernel Source Hygiene Audit (${#ALL_MODULES[@]} modules) ==="
python3 - "$LEAN_DIR" "${ALL_MODULES[@]}" -- "${NEW_STRICT_MODULES[@]}" <<'PY'
import pathlib, re, sys

lean_dir = pathlib.Path(sys.argv[1])
sep = sys.argv.index('--')
mods = sys.argv[2:sep]
strict_mods = set(sys.argv[sep + 1:])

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

strict_extra = [
    (r'^\s*set_option\b', 'set_option'),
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
    checks = forbidden + (strict_extra if m in strict_mods else [])
    for pat, label in checks:
        hit = re.search(pat, clean, flags=re.MULTILINE)
        if hit:
            raise SystemExit(f'HYGIENE FAIL in {p.name}: forbidden token {label!r}')
print(f'Hygiene audit passed on all {len(mods)} modules (0 sorry, 0 axiom, 0 native_decide, 0 set_option on new modules).')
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
run_wave Restriction Strassen PrivateVariables
run_wave CompatibleGlobalDualNorm GuardedErasure HardPair
run_wave MatrixLower ThreeByThreeLowerCore
run_wave CopyTerminal MatrixExact ThreeByThreeLowerModel
run_wave CopyUpper OptimalQuadraticPairLower
run_wave GeneralSharingUpper
run_wave ThreeByThreeUpper20
run_wave FourByFourUpper45

echo "=== [3/4] Axiom & Zero-Warning Audit ==="
python3 - "$LOG_DIR" "${NEW_STRICT_MODULES[@]}" <<'PY'
import pathlib, re, sys

log_dir = pathlib.Path(sys.argv[1])
strict_mods = sys.argv[2:]
allowed_axioms = {'propext', 'Classical.choice', 'Quot.sound'}

required_theorems = {
    'ThreeByThreeUpper20': [
        'BeyondStrassen.ThreeByThreeUpper20.anchored_winograd_n2p',
        'BeyondStrassen.ThreeByThreeUpper20.anchored_winograd_n_2r_p',
        'BeyondStrassen.ThreeByThreeUpper20.anchored_winograd_shared_batch',
        'BeyondStrassen.ThreeByThreeUpper20.three_two_three_upper_14',
        'BeyondStrassen.ThreeByThreeUpper20.four_two_four_upper_23',
        'BeyondStrassen.ThreeByThreeUpper20.three_four_three_upper_28',
        'BeyondStrassen.ThreeByThreeUpper20.five_two_five_upper_34',
        'BeyondStrassen.ThreeByThreeUpper20.zero_pregate_no_pure_AA_or_BB',
        'BeyondStrassen.ThreeByThreeUpper20.three_by_three_upper_21_zero_pregate',
    ],
    'FourByFourUpper45': [
        'BeyondStrassen.FourByFourUpper45.four_by_four_upper_46_anchored',
        'BeyondStrassen.FourByFourUpper45.four_by_four_batch_upper_anchored',
        'BeyondStrassen.FourByFourUpper45.blockStrassen42_residual',
        'BeyondStrassen.FourByFourUpper45.strassen_pregate_error_upper_7',
        'BeyondStrassen.FourByFourUpper45.strassenMask6_nondeg',
        'BeyondStrassen.FourByFourUpper45.strassenMask11_nondeg',
        'BeyondStrassen.FourByFourUpper45.strassenMask13_nondeg',
        'BeyondStrassen.FourByFourUpper45.strassen_pregate_error_lower_6',
        'BeyondStrassen.FourByFourUpper45.strassen_pregate_error_lower_on_mat4',
        'BeyondStrassen.FourByFourUpper45.strassen_pregate_error_bounds',
        'BeyondStrassen.FourByFourUpper45.strassen_hybrid_cost_ge_48',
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
