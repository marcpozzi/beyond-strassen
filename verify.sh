#!/usr/bin/env bash
# Build only in a fresh OS temp directory. No package downloads are required.
set -euo pipefail
cd "$(dirname "$0")"
full=0
lean_checks=0
oracle35=0
while (($#)); do
    case "$1" in
        --full) full=1 ;;
        --lean) lean_checks=1 ;;
        --oracle35) oracle35=1 ;;
        --help|-h) echo "Usage: ./verify.sh [--full] [--lean] [--oracle35]"; exit 0 ;;
        *) echo "Unknown option: $1" >&2; exit 2 ;;
    esac
    shift
done
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python3 -m unittest discover -s tests -p 'test_*.py' -v
python3 experiments/independent_witness_verify.py >"$tmp/witnesses.txt"
diff -u certificates/upper-all-510.txt "$tmp/witnesses.txt"
cat "$tmp/witnesses.txt"
"${CXX:-c++}" -std=c++17 -O3 experiments/independent_mitm.cpp -o "$tmp/mitm"
for normal in 1 6 17 18 22 102 control; do
    "$tmp/mitm" "$normal" >"$tmp/mitm-$normal.txt"
    diff -u "certificates/mitm-$normal.txt" "$tmp/mitm-$normal.txt"
    cat "$tmp/mitm-$normal.txt"
done
if ((full)); then
    python3 experiments/share_upper.py >"$tmp/share_upper.txt"
    diff -u certificates/share_upper.txt "$tmp/share_upper.txt"
    cat "$tmp/share_upper.txt"
    python3 experiments/share_upper_lowercheck.py >"$tmp/share_upper_lowercheck.txt"
    diff -u certificates/share_upper_lowercheck.txt "$tmp/share_upper_lowercheck.txt"
    python3 experiments/share_certificate_verify.py
    "${CXX:-c++}" -std=c++17 -O3 experiments/share_lower_dp.cpp -o "$tmp/share-lower"
    "$tmp/share-lower" --certificate "$tmp/one-entry.json" 1 2 4
    cmp certificates/share-lower-single-entry.json "$tmp/one-entry.json"
    "$tmp/share-lower" --certificate "$tmp/equal-left.json" 0
    python3 experiments/share_certificate_verify.py --identical-left "$tmp/equal-left.json"
    "${CXX:-c++}" -std=c++17 -O3 experiments/share_alt_pregate.cpp -o "$tmp/pregate"
    "$tmp/pregate" --literal >"$tmp/share_alt_pregates.txt"
    diff -u certificates/share_alt_pregates.txt "$tmp/share_alt_pregates.txt"
    "${CXX:-c++}" -std=c++17 -O3 experiments/share_lower_compress.cpp -o "$tmp/share-compress"
    "$tmp/share-compress" --lean "$tmp/ShareLowerCert.lean"
    cmp lean/ShareLowerCert.lean "$tmp/ShareLowerCert.lean"
    "${CXX:-c++}" -std=c++20 -O3 experiments/share_depth1_ab.cpp -o "$tmp/share-depth1-ab"
    "$tmp/share-depth1-ab" >"$tmp/share_depth1_ab.txt"
    diff -u certificates/share_depth1_ab.txt "$tmp/share_depth1_ab.txt"
    "${CXX:-c++}" -std=c++20 -O3 experiments/share_trace_col_cert.cpp -o "$tmp/share-trace-col-cert"
    "$tmp/share-trace-col-cert" --lean "$tmp/SharedTraceColCert.lean"
    cmp lean/SharedTraceColCert.lean "$tmp/SharedTraceColCert.lean"
    "${CXX:-c++}" -std=c++20 -O3 experiments/o07_col_cert.cpp -o "$tmp/o07-col-cert"
    "$tmp/o07-col-cert" --lean-cert "$tmp/O07ColCert.lean" --lean-check "$tmp/O07ColCheck.lean"
    cmp lean/O07ColCert.lean "$tmp/O07ColCert.lean"
    cmp lean/O07ColCheck.lean "$tmp/O07ColCheck.lean"
    "${CXX:-c++}" -std=c++20 -O3 experiments/o05_col_cert.cpp -o "$tmp/o05-col-cert"
    mkdir -p "$tmp/o05_lean"
    "$tmp/o05-col-cert" --write --out-dir "$tmp/o05_lean"
    for f in O05ColCert.lean O05AuxCert.lean O05ColCheckDefs.lean O05ColCheck1.lean O05ColCheck2.lean O05ColCheck3.lean O05ColCheck4.lean O05AuxCheck.lean; do
        cmp "lean/$f" "$tmp/o05_lean/$f"
    done
    "${CXX:-c++}" -std=c++20 -O3 experiments/share_oracle_35planes_col1.cpp -o "$tmp/share-oracle-35planes-col1"
    "$tmp/share-oracle-35planes-col1" >"$tmp/share_oracle_35planes_col1.txt"
    diff -u certificates/share_oracle_35planes_col1.txt "$tmp/share_oracle_35planes_col1.txt"
    "${CXX:-c++}" -std=c++17 -O3 -pthread experiments/frontier_barriers_audit.cpp -o "$tmp/frontier-barriers-audit"
    "$tmp/frontier-barriers-audit" --jobs "${JOBS:-4}" >"$tmp/frontier_barriers_audit.txt"
    diff -u certificates/frontier_barriers_audit.txt "$tmp/frontier_barriers_audit.txt"
    python3 experiments/twocopy_search_cuts.py --all >"$tmp/twocopy-flags.txt"
    diff -u certificates/twocopy-search-all.txt "$tmp/twocopy-flags.txt"
    cat "$tmp/twocopy-flags.txt"
    python3 experiments/output_spaces.py >"$tmp/output-spaces.json"
    diff -u certificates/output-spaces.json "$tmp/output-spaces.json"
    "${CXX:-c++}" -std=c++17 -O3 experiments/restriction_small.cpp -o "$tmp/compact"
    unset FAST
    {
        "$tmp/compact" 1 2
        "$tmp/compact" 17 66
        "$tmp/compact" 6 102
        "$tmp/compact" 118 177
    } >"$tmp/compact.txt"
    diff -u certificates/restriction-small.txt "$tmp/compact.txt"
    cat "$tmp/compact.txt"
    python3 experiments/independent_all.py --jobs "${JOBS:-2}" --output "$tmp/full.json"
    python3 - "$tmp/full.json" <<'PY'
import json,sys
from pathlib import Path
got=json.loads(Path(sys.argv[1]).read_text())
expected=json.loads(Path("certificates/independent-all.json").read_text())
assert got["control"]==expected["control"] and got["normals"]==expected["normals"]
assert len(got["normals"])==255 and all(r.endswith("verdict=impossible") for r in got["normals"])
print(f'Full replay: 255 normal vectors matched, {got["seconds"]:.1f}s including compilation.')
PY
fi
if ((oracle35)); then
    "${CXX:-c++}" -std=c++20 -O3 -pthread experiments/share_oracle_35planes.cpp -o "$tmp/share-oracle-35planes"
    "$tmp/share-oracle-35planes" --jobs "${JOBS:-4}" >"$tmp/share_oracle_35planes.txt"
    diff -u certificates/share_oracle_35planes.txt "$tmp/share_oracle_35planes.txt"
    cat "$tmp/share_oracle_35planes.txt"
fi
if ((lean_checks)); then
    (
        cd lean
        pin=$(cat lean-toolchain)
        version=$(lean --version)
        echo "$version"
        case "$version" in
            *"version ${pin##*:v},"*) ;;
            *) echo "Expected $pin" >&2; exit 1 ;;
        esac
        export LEAN_PATH="$tmp"
        modules=(Strassen HyperplaneWitnesses Restriction PrivateVariables HardPair MatrixLower MatrixExact
            GuardedErasure CopyTerminal CopySplit CopyIndex CopyPeel CopyPure CopyUpper DirectSum SevenOutputs ShareUpper
            RowOracleLower ShareUpperAll MultiElim ShareLowerCert ShareLower SingleEntryBatchLower TwoByTwoBatchLower
            FullOracleBatchLower GeneralSharingUpper SharedRowColBatchLower SharedTraceColCert SharedTraceColCheck
            SharedTraceColLower PolarOracleEngine SingleColOracleLower O07ColCert O07ColCheck O07ColLower
            O05ColCert O05AuxCert O05ColCheckDefs O05ColCheck1 O05ColCheck2 O05ColCheck3 O05ColCheck4
            O05AuxCheck O05AuxLower O05ColLower Complete67Classification AllSBatchClassification
            GeneralNDirectSum All22HybridExact O09O05O07PartialBounds
            GeneralNRank2DirectSum OracleA67Dichotomy)
        for module in "${modules[@]}"; do
            file="$module.lean"
            lean -o "$tmp/${file%.lean}.olean" "$file" >"$tmp/$file.log" 2>&1 || { cat "$tmp/$file.log"; exit 1; }
            cat "$tmp/$file.log"
            python3 - "$tmp/$file.log" "$file" <<'PYTHON'
import re,sys
from pathlib import Path
log=Path(sys.argv[1]).read_text()
source=Path(sys.argv[2]).read_text()
assert "declaration uses 'sorry'" not in log, "Lean reported an unfinished declaration"
reports=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",log)
no_axioms=log.count("does not depend on any axioms")
expected=len(re.findall(r"^#print axioms ",source,flags=re.M))
assert len(reports)+no_axioms==expected, "incomplete axiom audit"
assert expected or sys.argv[2] in {
    "CopySplit.lean","CopyIndex.lean","ShareLowerCert.lean","SharedTraceColCert.lean",
    "O07ColCert.lean","O07ColCheck.lean",
    "O05ColCert.lean","O05AuxCert.lean","O05ColCheckDefs.lean",
    "O05ColCheck1.lean","O05ColCheck2.lean","O05ColCheck3.lean","O05ColCheck4.lean","O05AuxCheck.lean",
}, "missing axiom report"
allowed={"propext","Quot.sound","Classical.choice"}
for report in reports:
    unknown={a.strip() for a in report.split(",") if a.strip()}-allowed
    assert not unknown, f"unexpected axioms: {unknown}"
PYTHON
        done
        checker="$(lean --print-prefix)/bin/leanchecker"
        # Replay each module in its own leanchecker process to avoid Lean 4.36.0's
        # concurrent mmap/freeRegions race when 25+ modules are passed at once.
        for module in "${modules[@]}"; do
            "$checker" -v "$module"
        done
    )
fi
echo "Verification passed."
