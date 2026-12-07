#!/usr/bin/env bash
# Standalone pure-kernel from-scratch build, hygiene audit, axiom audit, and
# leanchecker -v replay for the general n x n and rectangular <n, m, p>
# unrestricted Boolean XOR-AND lower bounds:
#   - 2*n^2 - 1 <= MC_AND(<n, n, n>) <= n(n-1)/2 + n*n(n+1)/2  (all n >= 1)
#   - (n + p - 1)*m + max(n, p) - 1 <= MC_AND(<n, m, p>)       (all n, p >= 2, m >= 1)
#   - MC_AND(<2, 2, c>) = 3*c + 1                              (exact, all c >= 1)
#
# Usage:
#   bash experiments/general_n_matrix_lower_build.sh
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

BUILD_DIR="$(mktemp -d "${TMPDIR:-/tmp}/beyond_strassen_gen_n.XXXXXX")"
LOG_DIR="$BUILD_DIR/logs"
mkdir -p "$LOG_DIR"
trap 'rm -rf "$BUILD_DIR"' EXIT

ALL_MODULES=(
  Restriction
  PrivateVariables
  Strassen
  GuardedErasure
  HardPair
  ThreeByThreeLowerCore
  MatrixLower
  CopyTerminal
  MatrixExact
  CopyUpper
  GeneralSharingUpper
  GeneralNMatrixLower
)

STRICT_MODULES=(
  GeneralNMatrixLower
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
run_wave Restriction PrivateVariables Strassen
run_wave GuardedErasure HardPair
run_wave ThreeByThreeLowerCore MatrixLower
run_wave CopyTerminal MatrixExact
run_wave CopyUpper
run_wave GeneralSharingUpper
run_wave GeneralNMatrixLower

echo "=== [3/4] Axiom & Zero-Warning Audit ==="
python3 - "$LOG_DIR" "${STRICT_MODULES[@]}" <<'PY'
import pathlib, re, sys

log_dir = pathlib.Path(sys.argv[1])
strict_mods = sys.argv[2:]
allowed_axioms = {'propext', 'Classical.choice', 'Quot.sound'}

required_theorems = {
    'GeneralNMatrixLower': [
        'BeyondStrassen.GeneralNMatrixLower.quotient_rrank_elim',
        'BeyondStrassen.GeneralNMatrixLower.rrank_lower',
        'BeyondStrassen.GeneralNMatrixLower.nilpotent_pair_lower_3m',
        'BeyondStrassen.GeneralNMatrixLower.two_by_p_subspace_elim_lower',
        'BeyondStrassen.GeneralNMatrixLower.two_by_p_subspace_lower',
        'BeyondStrassen.GeneralNMatrixLower.two_by_p_matrix_lower',
        'BeyondStrassen.GeneralNMatrixLower.rect_one_row_lower',
        'BeyondStrassen.GeneralNMatrixLower.rect_one_col_lower',
        'BeyondStrassen.GeneralNMatrixLower.general_rect_matrix_lower',
        'BeyondStrassen.GeneralNMatrixLower.general_rect_n_c_lower',
        'BeyondStrassen.GeneralNMatrixLower.general_rect_n_c_lower_max',
        'BeyondStrassen.GeneralNMatrixLower.general_n_matrix_lower',
        'BeyondStrassen.GeneralNMatrixLower.general_n_matrix_bounds',
        'BeyondStrassen.GeneralNMatrixLower.two_by_two_by_c_exact',
        'BeyondStrassen.GeneralNMatrixLower.four_by_four_lower_31',
        'BeyondStrassen.GeneralNMatrixLower.four_by_four_bounds',
        'BeyondStrassen.GeneralNMatrixLower.five_by_five_lower_49',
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

echo "SUCCESS: All ${#ALL_MODULES[@]} modules compiled cleanly, passed hygiene & axiom audits, and passed leanchecker -v!"
