"""Screen three-output routes to a 19-gate lower bound and verify small countercircuits.

Run from any directory with Python 3. The reported sufficient floors are conditional
outputs of the cut/elimination recurrence. The upper bounds are explicit circuits.
"""
import json
from functools import reduce
from operator import xor
from itertools import combinations
from pathlib import Path

from three_by_three_certificate import canonical, elements
from three_by_three_lower19_sensitivity import precompute_dag, solve_dp

CERTS = Path(__file__).resolve().parents[1] / "certificates"
PAIRS = list(combinations(range(6), 2))


def reduce_mod(x, basis):
    for row in reversed(basis):
        if x & (1 << (row.bit_length() - 1)):
            x ^= row
    return x


def polynomial(left, right):
    # Coefficients of x_i*x_j for i < j. Diagonal coefficients are linear.
    return sum(((((left >> i) & (right >> j)) ^ ((left >> j) & (right >> i))) & 1) << k
               for k, (i, j) in enumerate(PAIRS))


def slice_targets(masks):
    return canonical(sum(1 << k for k, (i, j) in enumerate(PAIRS)
                         if i < 3 <= j and mask & (1 << (3 * i + j - 3))) for mask in masks)


def find_slice(masks, gates, extra):
    # W is the span of the three requested polynomials. Try small extensions of W.
    # Any independent products in the extension can be used as circuit gates.
    space = slice_targets(masks)
    groups = {}
    for v in gates:
        groups.setdefault(reduce_mod(v, space), []).append(v)
    for cosets in combinations(sorted(set(groups) - {0}), extra):
        candidates = [v for c in set(elements(cosets)) for v in groups.get(c, [])]
        if len(candidates) < 3:
            continue
        basis = canonical(candidates)
        if any(reduce_mod(t, basis) for t in space):
            continue
        chosen = []
        for v in sorted(candidates):
            if reduce_mod(v, canonical(chosen)):
                chosen.append(v)
        return [gates[v] for v in chosen]
    return None


def verify_slice(masks, gates):
    # Independently recover each output readout and check its entire truth table.
    polys = [polynomial(u, v) for u, v in gates]
    all_sums = elements(polys)
    readouts = []
    for mask in masks:
        target, = slice_targets([mask])
        use = all_sums.index(target)
        linear = 0
        for i, (u, v) in enumerate(gates):
            if use >> i & 1:
                linear ^= u & v
        for x in range(64):
            y = (linear & x).bit_count() % 2
            for i, (u, v) in enumerate(gates):
                if use >> i & 1:
                    y ^= ((u & x).bit_count() & (v & x).bit_count()) & 1
            expected = sum(((x >> a) & (x >> (3 + b)) & 1)
                           for a in range(3) for b in range(3)
                           if mask >> (3 * a + b) & 1) % 2
            assert y == expected
        readouts.append(dict(gate_mask=use, linear_mask=linear))
    return readouts


def verify_full_product(masks, gates, readouts):
    """Compare the assembled circuits to schoolbook multiplication on all 2^18 inputs."""
    count = 1 << 18
    ones = (1 << count) - 1
    wires = []
    for i in range(18):
        run = 1 << i
        wires.append((ones // ((1 << (2 * run)) - 1)) * (((1 << run) - 1) << run))

    def linear(mask, signals):
        return reduce(xor, (sig for j, sig in enumerate(signals) if mask >> j & 1), 0)

    actual = [0] * len(masks)
    schoolbook = [0] * 9
    for k in range(3):
        col = [wires[3 * i + k] for i in range(3)]
        row = wires[9 + 3 * k:12 + 3 * k]
        inputs = col + row
        products = [linear(u, inputs) & linear(v, inputs) for u, v in gates]
        for h, readout in enumerate(readouts):
            actual[h] ^= linear(readout["gate_mask"], products) ^ linear(readout["linear_mask"], inputs)
        for i in range(3):
            for j in range(3):
                schoolbook[3 * i + j] ^= col[i] & row[j]
    assert actual == [linear(m, schoolbook) for m in masks]


def main():
    records = json.loads((CERTS / "three-by-three-lower.json").read_text())["records"]
    audit = json.loads((CERTS / "three-by-three-lower19-sensitivity.json").read_text())
    dag = precompute_dag(records)
    floors = {19: 8, 100: 10, 191: 12}
    current, _ = solve_dp(records, dag, floors)
    assert current[0] == 18

    # The 41 omitted triples are already at a constructive ceiling when pair
    # bounds are set optimistically, and even that optimistic full bound is 18.
    gaps = audit["dim3_audit"]["gap_orbits"]
    assert len(gaps) == 27 and audit["root_bounds"]["dim2_all_bilinear_ub"] == 18
    bilinear = {polynomial(u, v << 3): (u, v << 3) for u in range(1, 8) for v in range(1, 8)}
    mixed = {polynomial(u, v): (u, v) for u, v in combinations(range(1, 64), 2)}
    result = []
    for entry in gaps:
        i, masks = entry["orbit"], records[entry["orbit"]]["basis"]
        assert masks == entry["basis"]
        for k in range(current[i] + 1, entry["bilinear_ub"] + 1):
            bounds, _ = solve_dp(records, dag, {**floors, i: k})
            if bounds[0] >= 19:
                break
        else:
            continue
        # A width-one gate uses six input bits. Three copies, XORed per output,
        # compute the requested outputs of the full width-three matrix product.
        for candidates, extra in ((bilinear, 2), (mixed, 2), (bilinear, 3)):
            gates = find_slice(masks, candidates, extra)
            if gates is not None:
                break
        assert gates is not None
        readouts = verify_slice(masks, gates)
        verify_full_product(masks, gates, readouts)
        result.append(dict(orbit=i, masks=masks, proved_lower=current[i], threshold=k,
                           upper=3 * len(gates), slice_gates=gates, slice_readouts=readouts))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
