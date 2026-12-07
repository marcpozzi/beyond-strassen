"""Small exhaustive exterior audit; not an enumeration of full circuits.

Checks the two new structural claims used in the independent-source proof:
the graph description of the quartic annihilator and the cubic column lemma.
"""
from itertools import combinations, product
from pathlib import Path
import json


def wedge(poly, vector, n):
    result = set()
    for monomial in poly:
        for j in range(n):
            bit = 1 << j
            if vector & bit and not monomial & bit:
                new = monomial | bit
                if new in result:
                    result.remove(new)
                else:
                    result.add(new)
    return result


def rref_three_planes(n):
    """Each three-dimensional binary subspace exactly once."""
    for pivots in combinations(range(n), 3):
        free = [(r, j) for r, p in enumerate(pivots)
                for j in range(p+1, n) if j not in pivots]
        for bits in range(1 << len(free)):
            rows = [1 << p for p in pivots]
            for k, (r, j) in enumerate(free):
                if bits >> k & 1:
                    rows[r] |= 1 << j
            yield rows


def span(rows):
    result = [0]
    for row in rows:
        result += [v ^ row for v in result]
    return result


def quartic_audit(m, n):
    pairs = [(3 << (2*i)) for i in range(m)]
    edges = list(combinations(range(m), 2))
    graph_count = annihilator_checks = 0
    for bits in range(1, 1 << len(edges)):
        selected = [edge for i, edge in enumerate(edges) if bits >> i & 1]
        quartic = {pairs[i] | pairs[j] for i, j in selected}
        common = set(selected[0])
        for edge in selected[1:]:
            common.intersection_update(edge)
        allowed = sum(pairs[i] for i in common)
        for linear in range(1 << n):
            assert (not wedge(quartic, linear, n)) == (linear & ~allowed == 0)
            annihilator_checks += 1
        graph_count += 1
    return {"graphs": graph_count, "linear_annihilator_checks": annihilator_checks}


def cubic_audit(m, n):
    pairs = [(3 << (2*i)) for i in range(m)]
    permitted = {pair | (1 << j) for pair in pairs for j in range(n)
                 if not pair & (1 << j)}
    # Every potentially cubic coefficient has a distinct monomial. This is
    # the exact kernel statement needed to normalize quadratic outputs.
    assert len(permitted) == m*(n-2)
    total = admitted = promise_planes = outside_column_cases = 0
    source_group = [j//2 if j < 2*m else m+j-2*m for j in range(n)]
    for rows in rref_three_planes(n):
        total += 1
        cubic = {0}
        for row in rows:
            cubic = wedge(cubic, row, n)
        assert cubic
        if not cubic <= permitted:
            continue
        admitted += 1
        monomial = min(cubic)
        selected_pair = next(i for i, pair in enumerate(pairs)
                             if monomial & pair == pair)
        third_bit = monomial ^ pairs[selected_pair]
        assert third_bit.bit_count() == 1
        third_coord = third_bit.bit_length()-1
        third_group = source_group[third_coord]
        mask = pairs[selected_pair]
        if third_group < m:
            mask |= pairs[third_group]
        else:
            outside_column_cases += 1
        vectors = span(rows)
        supported = {v for v in vectors if v & ~mask == 0}
        assert len(supported) >= 4
        # The column construction specifically produces the whole kernel
        # of the chosen gamma coordinate (dimension two).
        gamma_kernel = {v for v in vectors if not v & third_bit}
        assert len(gamma_kernel) == 4
        assert gamma_kernel <= supported
        planes = {tuple(sorted((s, t, s ^ t))) for s in vectors[1:]
                  for t in vectors[1:] if s != t}
        assert len(planes) == 7
        for plane in planes:
            assert any(v & ~mask == 0 for v in plane)
            promise_planes += 1
    return {"three_planes_enumerated": total, "admitted_decomposable_cubics": admitted,
            "promise_planes_checked": promise_planes,
            "outside_column_cases": outside_column_cases,
            "cubic_normalization_map_rank": len(permitted)}


def leaf_expansion_audit(m):
    checked = 0
    for values in product(range(2), repeat=2+3*m):
        x, y = values[:2]
        u = values[2:2+m]
        alpha = values[2+m:2+2*m]
        beta = values[2+2*m:]
        left, right = x, y
        for i in range(m):
            left ^= alpha[i]*u[i]
            right ^= beta[i]*u[i]
        expected = x*y
        for i in range(m):
            expected ^= u[i]*(alpha[i]*y ^ beta[i]*x ^ alpha[i]*beta[i])
        for i, j in combinations(range(m), 2):
            expected ^= (alpha[i]*beta[j] ^ alpha[j]*beta[i])*u[i]*u[j]
        assert left*right == expected
        checked += 1
    return checked


def main():
    cases = {}
    for m, n in [(2, 6), (3, 6), (3, 8), (4, 8)]:
        cases[f"sources_{m}_dimension_{n}"] = {
            "quartic": quartic_audit(m, n), "cubic": cubic_audit(m, n)}
    result = {"leaf_expansion_cases": leaf_expansion_audit(4), "cases": cases,
              "whole_independent_source_depth_two_exclusion": "written_proof",
              "universal_circuit_classification_proved": False,
              "unconditional_matrix_lower18_proved": False}
    path = Path(__file__).with_suffix(".json")
    path.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
