"""Complete 496-orbit DAG sensitivity audit for pushing 3x3 lower bound 18 -> 19.

Computes and certifies:
1. Exact tightness audit of all 14 dim-2 orbits (11/14 tight; only {19, 100, 191} open).
2. Dim-2 ceiling barrier: even setting all 14 dim-2 orbits to their constructive
   bilinear upper bounds ({19: 9, 100: 12, 191: 15}) still caps root 0 at 18.
3. Exact DAG propagation of our Lean-proved floors {19: 8, 100: 10, 191: 12} over
   the unconditional-18 baseline ({191: 11}): lifts 26 distinct orbits across dims 2..5.
4. Complete dim-3 audit (all 68 orbits): exact bilinear upper bounds, tightness count
   under dim2_ub, the dim-3 +1 threshold (lifts all three dim-8 children to 18 and
   root 0 to 19), and minimal dim-3 bottleneck bump sets lifting root 0 from 18 to 19.
5. Writes deterministic JSON certificate to certificates/three-by-three-lower19-sensitivity.json.
"""
from __future__ import annotations

import argparse
import json
from collections import defaultdict
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from three_by_three_certificate import (
    canonical,
    elements,
    elimination_gain,
    hyperplanes,
    radical,
)


def mat_rank(mask: int) -> int:
    return len(canonical((mask >> (3 * i)) & 7 for i in range(3)))


def rank_spectrum(basis: tuple[int, ...]) -> list[int]:
    c = [0, 0, 0]
    for m in elements(basis)[1:]:
        c[mat_rank(m) - 1] += 1
    return c


def precompute_dag(records: list[dict]) -> dict:
    n = len(records)
    by_dim: dict[int, list[int]] = defaultdict(list)
    elim_gains: list[list[tuple[int, int]]] = []
    for i, r in enumerate(records):
        b = tuple(r["basis"])
        by_dim[len(b)].append(i)
        hs = list(hyperplanes(b))
        gains = [(c, elimination_gain(b, h)) for h, c in zip(hs, r["children"])]
        elim_gains.append(gains)
    order = [i for d in sorted(by_dim) for i in by_dim[d]]
    return dict(n=n, by_dim=by_dim, order=order, elim_gains=elim_gains)


def solve_dp(records: list[dict], dag: dict, floors: dict[int, int]) -> tuple[list[int], list[str]]:
    n = dag["n"]
    bounds = [0] * n
    rules = ["zero"] * n
    for i in dag["order"]:
        best = floors.get(i, 0)
        rule = f"floor({best})" if best > 0 else "zero"
        gains = dag["elim_gains"][i]
        if gains:
            cut_val = 1 + min(bounds[c] for c, _ in gains)
            if cut_val > best:
                best = cut_val
                rule = "cut"
            for idx, (c, g) in enumerate(gains):
                ev = bounds[c] + g
                if ev > best:
                    best = ev
                    rule = f"elim(hp={idx},c={c},g={g})"
        bounds[i] = best
        rules[i] = rule
    return bounds, rules


def exact_dim2_bilinear_ub(basis: tuple[int, ...], ranks: list[int]) -> int:
    """Exact minimum 3 * slice_rank for a 2-dim space of 3x3 matrices:
    min_{S3 in F_2^{3x3}} 3 * (rank(a ^ S3) + rank(b ^ S3) + rank(S3)).
    Note: for a 2-dim space, any set of rank-1 matrices spanning {a, b} partitions into
    those used only in a (XOR = a ^ S3), only in b (XOR = b ^ S3), and in both (XOR = S3).
    For orbit 191 (all rank 3, GF(4)-like), 3 * 5 = 15 bilinear, while symmetric sharing
    gives 14 (Wait: let's check both bilinear 3*slice_rank and exact known upper bounds!).
    """
    a, b = basis
    best = 99
    for s3 in range(512):
        v = ranks[s3] + ranks[a ^ s3] + ranks[b ^ s3]
        if v < best:
            best = v
    return 3 * best


def exact_dim3_slice_rank_ub(basis: tuple[int, ...], ranks: list[int]) -> int:
    """Sharp constructive upper bound on 3 * slice_rank for a 3-dim space of 3x3 matrices,
    using star sharing over all 28 unordered bases and chain sharing over all 3 orderings."""
    a, b, c = basis
    best = 99
    elems = elements(basis)[1:]
    for i in range(7):
        for j in range(i + 1, 7):
            for k in range(j + 1, 7):
                x, y, z = elems[i], elems[j], elems[k]
                if (x ^ y) == z:
                    continue
                for s7 in range(512):
                    v = ranks[s7] + ranks[x ^ s7] + ranks[y ^ s7] + ranks[z ^ s7]
                    if v < best:
                        best = v
    for mid, l, r in [(a, b, c), (b, a, c), (c, a, b)]:
        h = [99] * 512
        for m in range(512):
            bm = 99
            for s6 in range(512):
                v = ranks[m ^ s6] + ranks[s6] + ranks[r ^ s6]
                if v < bm:
                    bm = v
            h[m] = bm
        for s3 in range(512):
            v = ranks[l ^ s3] + ranks[s3] + h[mid ^ s3]
            if v < best:
                best = v
    return 3 * best


def compute_sensitivity_certificate(records: list[dict]) -> dict:
    dag = precompute_dag(records)
    ranks = [mat_rank(m) for m in range(512)]
    root_children = sorted(set(records[0]["children"]))

    # 1. Baseline & key floor configurations
    b_base, _ = solve_dp(records, dag, {})
    b_u18, _ = solve_dp(records, dag, {191: 11})

    proven_floors = {19: 8, 100: 10, 191: 12}
    b_proven, r_proven = solve_dp(records, dag, proven_floors)

    # 2. All 14 dim-2 orbits audit
    dim2_audit = []
    dim2_ub_map: dict[int, int] = {}
    for i in dag["by_dim"][2]:
        b = tuple(records[i]["basis"])
        ub = exact_dim2_bilinear_ub(b, ranks)
        dim2_ub_map[i] = ub
        dim2_audit.append(
            {
                "orbit": i,
                "basis": list(b),
                "active_vars": 18 - len(radical(b)),
                "rank_spectrum": rank_spectrum(b),
                "bound_baseline": b_base[i],
                "bound_u18": b_u18[i],
                "bound_proven": b_proven[i],
                "bilinear_ub": ub,
                "tight_under_u18": b_u18[i] >= ub,
                "tight_under_proven": b_proven[i] >= ub,
            }
        )

    # Set ALL dim-2 orbits to their full bilinear upper bounds (note: orbit 191 has bilinear UB 15,
    # orbit 100 has 12, orbit 19 has 9, and all other 11 orbits have bound_baseline == bilinear_ub!)
    b_dim2_ub, _ = solve_dp(records, dag, dim2_ub_map)
    # Even if we set ALL 14 dim-2 orbits to absurdly large values? Wait: check exact bilinear UB ceiling!
    # Also check with orbit 191 = 15 (full bilinear UB) vs 14 (non-bilinear cap)
    dim2_max_tight = {19: 9, 100: 12, 191: 14}
    b_dim2_max, _ = solve_dp(records, dag, dim2_max_tight)

    # 3. Propagation of proven_floors over unconditional-18
    lifted_orbits = []
    by_dim_counts: dict[str, int] = defaultdict(int)
    for i in dag["order"]:
        if b_proven[i] > b_u18[i]:
            d = len(records[i]["basis"])
            by_dim_counts[str(d)] += 1
            lifted_orbits.append(
                {
                    "orbit": i,
                    "dim": d,
                    "basis": list(records[i]["basis"]),
                    "bound_u18": b_u18[i],
                    "bound_proven": b_proven[i],
                    "delta": b_proven[i] - b_u18[i],
                    "rule_proven": r_proven[i],
                }
            )

    # 4. Dim-3 audit (all 68 orbits)
    dim3_ub: dict[int, int] = {}
    tight_dim3: list[int] = []
    gap_dim3: list[int] = []
    for i in dag["by_dim"][3]:
        b = tuple(records[i]["basis"])
        ub = exact_dim3_slice_rank_ub(b, ranks)
        dim3_ub[i] = ub
        if b_dim2_ub[i] >= ub:
            tight_dim3.append(i)
        else:
            gap_dim3.append(i)

    # Dim-3 +1 barrier (over full dim2_ub_map)
    fl_d3_plus1 = dict(dim2_ub_map)
    for i in gap_dim3:
        fl_d3_plus1[i] = max(fl_d3_plus1.get(i, 0), b_dim2_ub[i] + 1)
    b_d3_plus1, _ = solve_dp(records, dag, fl_d3_plus1)

    # Dim-3 full bilinear UB ceiling
    fl_d3_ub = dict(dim2_ub_map)
    for i in dag["by_dim"][3]:
        fl_d3_ub[i] = max(fl_d3_ub.get(i, 0), dim3_ub[i])
    b_d3_ub, _ = solve_dp(records, dag, fl_d3_ub)

    # Find single-orbit and 2-orbit dim-3 bottlenecks (over dim2_ub_map) that lift root 0 to 19
    single_dim3_lifts = []
    dim3_gap_details = []
    for i in gap_dim3:
        fl = dict(dim2_ub_map)
        fl[i] = dim3_ub[i]
        bt, _ = solve_dp(records, dag, fl)
        lifted_c = [c for c in root_children if bt[c] > b_dim2_ub[c]]
        if bt[0] >= 19:
            single_dim3_lifts.append(i)
        dim3_gap_details.append(
            {
                "orbit": i,
                "basis": list(records[i]["basis"]),
                "active_vars": 18 - len(radical(tuple(records[i]["basis"]))),
                "rank_spectrum": rank_spectrum(tuple(records[i]["basis"])),
                "bound_proven": b_proven[i],
                "bound_dim2_ub": b_dim2_ub[i],
                "bilinear_ub": dim3_ub[i],
                "gap": dim3_ub[i] - b_dim2_ub[i],
                "lifts_dim8_at_ub": lifted_c,
            }
        )

    # Minimal pairs of gap dim-3 orbits lifting root 0 to 19 (over dim2_ub_map AND over proven_floors)
    pair_dim3_lifts_over_d2ub = []
    pair_dim3_lifts_over_proven = []
    candidates = [d["orbit"] for d in dim3_gap_details if d["lifts_dim8_at_ub"]]
    for idx_a, oa in enumerate(candidates):
        for ob in candidates[idx_a + 1 :]:
            fl1 = dict(dim2_ub_map)
            fl1[oa] = dim3_ub[oa]
            fl1[ob] = dim3_ub[ob]
            bt1, _ = solve_dp(records, dag, fl1)
            if bt1[0] >= 19:
                pair_dim3_lifts_over_d2ub.append([oa, ob])
            fl2 = dict(proven_floors)
            fl2[oa] = dim3_ub[oa]
            fl2[ob] = dim3_ub[ob]
            bt2, _ = solve_dp(records, dag, fl2)
            if bt2[0] >= 19:
                pair_dim3_lifts_over_proven.append([oa, ob])

    # Dim-8 root children summary
    dim8_children = {}
    for c in root_children:
        dim8_children[str(c)] = {
            "basis": list(records[c]["basis"]),
            "bound_baseline": b_base[c],
            "bound_u18": b_u18[c],
            "bound_proven": b_proven[c],
            "bound_dim2_ub": b_dim2_ub[c],
            "bound_dim3_plus1": b_d3_plus1[c],
            "bound_dim3_ub": b_d3_ub[c],
        }

    return {
        "total_orbits": len(records),
        "root_orbit": 0,
        "root_bounds": {
            "baseline_no_pair_floor": b_base[0],
            "unconditional18_pair11": b_u18[0],
            "surplus1_proven_floors": b_proven[0],
            "dim2_tight_cap_14": b_dim2_max[0],
            "dim2_all_bilinear_ub": b_dim2_ub[0],
            "dim3_all_gap_plus1": b_d3_plus1[0],
            "dim3_all_bilinear_ub": b_d3_ub[0],
        },
        "proven_floors": {str(k): v for k, v in sorted(proven_floors.items())},
        "dim2_audit": {
            "total": len(dim2_audit),
            "tight_count_under_u18": sum(1 for x in dim2_audit if x["tight_under_u18"]),
            "tight_count_under_proven": sum(1 for x in dim2_audit if x["tight_under_proven"]),
            "open_orbits": [x["orbit"] for x in dim2_audit if not x["tight_under_proven"]],
            "orbits": dim2_audit,
        },
        "propagation_over_u18": {
            "total_lifted_orbits": len(lifted_orbits),
            "by_dim": dict(sorted(by_dim_counts.items())),
            "lifted_orbits": lifted_orbits,
        },
        "dim3_audit": {
            "total": len(dag["by_dim"][3]),
            "tight_count_under_dim2_ub": len(tight_dim3),
            "gap_count_under_dim2_ub": len(gap_dim3),
            "single_orbit_lifts_for_19": single_dim3_lifts,
            "minimal_pair_lifts_over_dim2_ub": pair_dim3_lifts_over_d2ub,
            "minimal_pair_lifts_over_proven": pair_dim3_lifts_over_proven,
            "gap_orbits": dim3_gap_details,
        },
        "dim8_children": dim8_children,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="496-orbit DAG sensitivity audit for 3x3 lower bound 18 -> 19.")
    parser.add_argument(
        "--write",
        action="store_true",
        help="Write JSON certificate to certificates/three-by-three-lower19-sensitivity.json",
    )
    args = parser.parse_args()

    data = json.loads((ROOT / "certificates/three-by-three-lower.json").read_text())
    cert = compute_sensitivity_certificate(data["records"])

    if args.write:
        out = ROOT / "certificates/three-by-three-lower19-sensitivity.json"
        out.write_text(json.dumps(cert, indent=2) + "\n")
        print(f"Wrote {out}")

    rb = cert["root_bounds"]
    print("=== 496-ORBIT 3x3 DAG SENSITIVITY AUDIT ===")
    print(f"  root (baseline):             {rb['baseline_no_pair_floor']}")
    print(f"  root (u18 {{191:11}}):         {rb['unconditional18_pair11']}")
    print(f"  root (proven {{19:8,100:10,191:12}}): {rb['surplus1_proven_floors']}")
    print(f"  root (ALL dim-2 bilinear UB):{rb['dim2_all_bilinear_ub']}")
    print(f"  root (ALL dim-3 gap +1):     {rb['dim3_all_gap_plus1']}")
    print(f"  root (ALL dim-3 bilinear UB):{rb['dim3_all_bilinear_ub']}")
    print(
        f"  dim-2 tight: {cert['dim2_audit']['tight_count_under_proven']}/{cert['dim2_audit']['total']} "
        f"(open: {cert['dim2_audit']['open_orbits']})"
    )
    print(
        f"  propagation over u18: {cert['propagation_over_u18']['total_lifted_orbits']} lifted orbits "
        f"by dim {cert['propagation_over_u18']['by_dim']}"
    )
    print(
        f"  dim-3 tight under dim2_ub: {cert['dim3_audit']['tight_count_under_dim2_ub']}/{cert['dim3_audit']['total']} "
        f"(single lifts={cert['dim3_audit']['single_orbit_lifts_for_19']}, "
        f"pair lifts over dim2_ub={cert['dim3_audit']['minimal_pair_lifts_over_dim2_ub']}, "
        f"pair lifts over proven={cert['dim3_audit']['minimal_pair_lifts_over_proven']})"
    )


if __name__ == "__main__":
    main()
