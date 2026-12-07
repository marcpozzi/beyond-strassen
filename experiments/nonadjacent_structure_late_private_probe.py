"""Exact rank probe for two raw-affine end products on the 17D target pair.

This checks one fixed hyperplane and all three unordered target pairs.
It is a finite geometric probe, not an unrestricted circuit lower bound.
"""
import json
from collections import Counter
from pathlib import Path
from compatible_specific_ports import target_polar, basis, evaluate, parity
from first_target11_quotient_check import add, outer, kernel, restrict, pairing


def main():
    hyperplane_basis = [1 << i for i in range(1, 18)]
    forms = [restrict(target_polar(mask), hyperplane_basis)
             for mask in (123, 174, 213)]
    assert [len(basis(q)) for q in forms] == [16, 16, 16]
    results = []
    for fi, gi in ((0, 1), (0, 2), (1, 2)):
        F, G = forms[fi], forms[gi]
        ef, = kernel(F, 17)
        eg, = kernel(G, 17)
        eh, = kernel(add(F, G), 17)
        assert len(basis([ef, eg, eh])) == 3
        u, a = evaluate(F, eg), evaluate(G, ef)
        seen = set()
        histogram = Counter()
        witness = None
        for v in range(1 << 17):
            if parity(u & v) != 1 or parity(a & v) != 1:
                continue
            representative = min(v, v ^ ef, v ^ eg, v ^ ef ^ eg)
            if representative in seen:
                continue
            seen.add(representative)
            Q = outer(u, evaluate(F, v), 17)
            P = outer(a, evaluate(G, v), 17)
            F0, G0 = add(F, Q), add(G, P)
            assert len(basis(F0)) == len(basis(G0)) == 14
            E = [ef, eg, v]
            assert all(evaluate(F0, e) == evaluate(G0, e) == 0 for e in E)
            H0 = add(F0, G0)
            h_rank = len(basis(H0))
            radical = kernel(H0, 17)
            weak_rank = len(basis(restrict(F0, radical)))
            histogram[(h_rank, weak_rank)] += 1
            if h_rank == 12 and weak_rank != 2 and witness is None:
                witness = {"E_basis": E, "Q_normals": [u, evaluate(F, v)],
                           "P_normals": [a, evaluate(G, v)],
                           "H0_radical": radical, "weak_rank": weak_rank}
        results.append({"target_masks": [(123, 174, 213)[fi], (123, 174, 213)[gi]],
                        "radicals": [ef, eg, eh], "E_subspaces": len(seen),
                        "rank_histogram": [{"sum_rank": h, "weak_radical_rank": w,
                                            "count": count}
                                           for (h, w), count in sorted(histogram.items())],
                        "counterexample": witness})
    output = {"hyperplane_normal": 1, "scope": "finite fixed-hyperplane rank probe only",
              "cases": results,
              "all_rank12_weak_radicals_nondegenerate": all(x["counterexample"] is None for x in results)}
    Path(__file__).with_suffix(".json").write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
