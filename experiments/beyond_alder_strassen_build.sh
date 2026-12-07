#!/usr/bin/env bash
# Standalone pure-kernel from-scratch build, hygiene audit, axiom audit, and
# leanchecker -v replay for BeyondAlderStrassen.lean:
#   - Unconditional rectangular Alder-Strassen breaking: n*p + 3*m - 3 <= MC_AND(<n, m, p>)
#   - Dual-Rank Collapse Theorem (all n >= 3, 1 <= t <= n)
#   - Exact Division-Algebra Duality & Border-Kernel Rank-1 Collapse (all n >= 3)
#   - Unconditional singular-hyperplane breaking: 2*n^2 - 1 <= MC_AND(C^perp) (all n >= 3)
#   - Unconditional Division-Algebra Dichotomy for arbitrary-depth <n, n, n> (all n >= 3)
#   - Unconditional 2*n^2 lower bounds for singular last gate, parallel sink layers (> n
#     linearly independent masks), arbitrary non-bilinear depth-1 quadratic circuits (all n >= 3),
#     and arbitrary-depth 3x3 matrix multiplication (18 <= MC_AND(<3, 3, 3>)).
#
# Usage:
#   bash experiments/beyond_alder_strassen_build.sh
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

BUILD_DIR="$(mktemp -d "${TMPDIR:-/tmp}/beyond_alder_strassen.XXXXXX")"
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
  GeneralNMatrixLower
  ThreeByThreeUnconditional18Cert
  ThreeByThreeUnconditional18
  BeyondAlderStrassen
)

STRICT_MODULES=(
  GeneralNMatrixLower
  BeyondAlderStrassen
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
print(f'Hygiene audit passed on all {len(mods)} modules (0 sorry, 0 admit, 0 axiom, 0 native_decide).')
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
  for i in "${!pids[@]}"; do
    if ! wait "${pids[$i]}"; then
      echo "ERROR: compilation failed for ${mods[$i]}.lean:" >&2
      cat "$LOG_DIR/${mods[$i]}.log" >&2
      fail=1
    fi
  done
  if [[ "$fail" -ne 0 ]]; then
    exit 1
  fi
}

echo "=== [2/4] From-Scratch Parallel Lean Build (${#ALL_MODULES[@]} modules) ==="
run_wave Restriction PrivateVariables Strassen
run_wave GuardedErasure HardPair CompatibleGlobalDualNorm
run_wave ThreeByThreeLowerCore MatrixLower
run_wave ThreeByThreeLowerModel CopyTerminal MatrixExact
run_wave ThreeByThreeLowerReduction ThreeByThreeLowerDecode ThreeByThreeLowerElimination ThreeByThreeLowerSymmetry CopyUpper OptimalQuadraticPairLower
run_wave ThreeByThreeLowerCertificate GeneralSharingUpper ThreeByThreeUnconditional18Elimination
run_wave ThreeByThreeLowerInterface GeneralNMatrixLower ThreeByThreeUnconditional18Cert
run_wave ThreeByThreeUnconditional18
run_wave BeyondAlderStrassen

echo "=== [3/4] Warning & Axiom Audit ==="
python3 - "$LOG_DIR" "${STRICT_MODULES[@]}" <<'PY'
import pathlib, re, sys

log_dir = pathlib.Path(sys.argv[1])
strict_mods = sys.argv[2:]
allowed = {'propext', 'Classical.choice', 'Quot.sound'}

for m in strict_mods:
    txt = (log_dir / f'{m}.log').read_text()
    if re.search(r'\bwarning:', txt):
        raise SystemExit(f'STRICT WARNING FAIL in {m}.lean:\n{txt}')
print(f'Zero warnings verified on strict modules: {", ".join(strict_mods)}.')

bas_log = (log_dir / 'BeyondAlderStrassen.log').read_text()
expected_theorems = [
    'dim_three_subspace_lower_3m',
    'rect_breaks_alder_strassen_np_3m',
    'rect_breaks_alder_strassen_strict',
    'four_by_two_by_four_lower_19',
    'five_by_two_by_five_lower_28',
    'six_by_three_by_six_lower_42',
    'mixed_border_elim',
    'dual_rank_collapse_lower',
    'division_algebra_duality',
    'n4_d2_top2_closure',
    'singular_n_subspace_lower',
    'singular_hyperplane_breaks_alder_strassen',
    'beyond_alder_strassen_division_dichotomy',
    'singular_last_gate_lower_2n2',
    'exists_singular_n_subset',
    'sink_layer_breaks_alder_strassen',
    'quadratic_circuit_lower_2n2',
    'three_by_three_unconditional_2n2',
    'four_by_four_singular_hyperplane_lower_31',
    'five_by_five_singular_hyperplane_lower_49',
    'four_by_four_quadratic_lower_32',
    'five_by_five_quadratic_lower_50',
]

found = {}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]+)\]", bas_log, flags=re.DOTALL):
    name = m.group(1)
    ax = {a.strip() for a in m.group(2).split(',') if a.strip()}
    bad = ax - allowed
    if bad:
        raise SystemExit(f'FORBIDDEN AXIOM in {name}: {sorted(bad)}')
    found[name] = sorted(ax)
for m in re.finditer(r"'([^']+)' does not depend on any axioms", bas_log):
    found[m.group(1)] = []

for thm in expected_theorems:
    full = f'BeyondStrassen.BeyondAlderStrassen.{thm}'
    if full not in found:
        raise SystemExit(f'Missing #print axioms output for {full}')
print(f'Axiom audit passed on all {len(expected_theorems)} exported theorems (ONLY {sorted(allowed)}).')
for thm in expected_theorems:
    full = f'BeyondStrassen.BeyondAlderStrassen.{thm}'
    print(f'  {thm}: {found[full]}')
PY

echo "=== [4/4] Independent Kernel Replay (leanchecker -v) ==="
(
  cd "$LEAN_DIR"
  LEAN_PATH="$BUILD_DIR" "$CHECKER_BIN" -v BeyondAlderStrassen
)
echo "=== SUCCESS: BeyondAlderStrassen 100% pure-kernel verified and replayed by leanchecker! ==="
