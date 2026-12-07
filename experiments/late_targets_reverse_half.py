"""Exact counterexample to a reverse-mass/feedback-matching conjecture."""
from fractions import Fraction
from pathlib import Path
import json


def xor(*polys):
    out = set()
    for poly in polys:
        out.symmetric_difference_update(poly)
    return out


def mul(p, q):
    out = set()
    for a in p:
        for b in q:
            term = a | b
            if term in out:
                out.remove(term)
            else:
                out.add(term)
    return out


def bits(p):
    return sum(1 << monomial for monomial in p)


def in_span(target, vectors):
    pivots = {}
    for value in vectors:
        while value:
            pos = value.bit_length()-1
            if pos in pivots:
                value ^= pivots[pos]
            else:
                pivots[pos] = value
                break
    while target:
        pos = target.bit_length()-1
        if pos not in pivots:
            return False
        target ^= pivots[pos]
    return True


def mass(gates):
    values = [1]
    for u, v in gates:
        values = [2*z for z in values]+[
            values[c]+values[c ^ u]+values[c ^ v]+values[c ^ u ^ v]
            for c in range(len(values))]
    return values


def main():
    n = 16
    raw = [{1 << j} for j in range(n)]
    sources = [mul(raw[2*i], raw[2*i+1]) for i in range(4)]
    total_source = xor(*sources)
    cs = [raw[8+2*j] for j in range(4)]
    ds = [raw[9+2*j] for j in range(4)]
    leaves = [mul(c, xor(d, total_source)) for c, d in zip(cs, ds)]
    closing = mul(total_source, xor(*cs))
    wires = sources+leaves+[closing]
    target = xor(*sources, *(mul(c, d) for c, d in zip(cs, ds)))
    assert xor(*wires) == target
    assert target == {3 << (2*j) for j in range(8)}
    free = [bits({0})]+[bits(p) for p in raw]
    appearances = [in_span(bits(target), free+[bits(p) for p in wires[:k]])
                   for k in range(10)]
    assert appearances == [False]*9+[True]
    gates = [(0, 0)]*4+[(15, 0)]*5
    values = mass(gates)
    ratio = Fraction(values[511], 4**9)
    assert ratio == Fraction(17, 32)
    small = mass([(0, 0)]*3+[(7, 0)]*3)
    assert Fraction(small[63], 4**6) == Fraction(9, 16)
    result = {
        "scope": "Counterexample to graph matching and vertex-cover screens, not a pair circuit",
        "gates": 9, "raw_rank": 16, "scalar_polar_rank": 16,
        "first_scalar_appearance": appearances.index(True),
        "feedback_graph": "K4,5", "maximum_matching": 4,
        "minimum_vertex_cover": 4, "feedback_mask_span_rank": 1,
        "unmerged_mass_integer": values[511], "integer_mass_denominator": 2**9,
        "absolute_unmerged_mass": str(Fraction(values[511], 2**9)),
        "fraction_of_maximum_mass": str(ratio),
        "six_gate_K3_3_fraction_of_maximum_mass": "9/16",
        "matching_at_most_two_above_half_conjecture": False,
        "unconditional_matrix_lower18_proved": False}
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
