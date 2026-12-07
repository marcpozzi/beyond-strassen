"""Exact check of the one-hidden-product promise normal form, six variables.

Fix Omega={x0*x1=0}. For every nonzero first-product class w=ab modulo
affine functions on Omega, determine all linear L for which w*L admits a
quadratic extension. Check one common d in span(a,b) makes (w+d)*L belong
to Aff+span(w), simultaneously for every such L. This is the common
replacement used in the accompanying mathematical proof. It does NOT
search all unrestricted 12-gate circuits on 18 variables.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O; assertions are required")


class Basis:
    def __init__(self, rows=()):
        self.piv = {}
        for row in rows:
            self.add(row)

    def reduce(self, value):
        for p in sorted(self.piv, reverse=True):
            if value >> p & 1:
                value ^= self.piv[p]
        return value

    def add(self, value):
        value = self.reduce(value)
        if value:
            self.piv[value.bit_length()-1] = value


def main():
    points = [z for z in range(64) if z & 3 != 3]
    assert len(points) == 48
    x = [sum(((z >> i) & 1) << j for j, z in enumerate(points)) for i in range(6)]
    one = (1 << len(points)) - 1
    affine = Basis([one] + x)
    quadratic = Basis([one] + x + [x[i] & x[j] for i in range(6) for j in range(i+1, 6)])
    linear = [0] * 64
    for m in range(1, 64):
        i = (m & -m).bit_length()-1
        linear[m] = linear[m ^ (1 << i)] ^ x[i]
    first = {}
    for a in range(1, 64):
        for b in range(a+1, 64):
            if b >= a ^ b:
                continue
            w = linear[a] & linear[b]
            key = affine.reduce(w)
            if key:
                first.setdefault(key, (a, b, w))
    assert len(first) == 605
    rows = []
    counts = Counter()
    for key, (a, b, w) in sorted(first.items()):
        allowed = [ell for ell in range(64) if quadratic.reduce(w & linear[ell]) == 0]
        support = {0, a, b, a ^ b}
        intersect = support & {0, 1, 2, 3}
        expected = support if len(intersect) == 1 else {z ^ p for z in support for p in (0, 1, 2, 3)}
        assert set(allowed) == expected
        free_w = Basis([one] + x + [w])
        candidates = [d for d in sorted(support)
                      if all(free_w.reduce((w ^ linear[d]) & linear[ell]) == 0 for ell in allowed)]
        assert candidates
        d = candidates[0]
        # Check the coefficient epsilon exists uniquely and depends linearly
        # on ell; all remaining correction terms are free affine functions.
        epsilon = {}
        for ell in allowed:
            correction = (w ^ linear[d]) & linear[ell]
            choices = [e for e in (0, 1) if affine.reduce(correction ^ (w if e else 0)) == 0]
            assert len(choices) == 1
            epsilon[ell] = choices[0]
        for u in allowed:
            for v in allowed:
                assert epsilon[u ^ v] == epsilon[u] ^ epsilon[v]
        counts[(len(allowed).bit_length()-1, d == 0)] += 1
        rows.append({"a": a, "b": b, "d": d,
                     "allowed_linear_dimension": len(allowed).bit_length()-1})
    # A proposed extension to TWO product promises fails: sz vanishes on
    # {st=0,(s+t)z=0}, but no completion sz+c*st+d*(s+t)z is affine.
    def rank3(mask):
        pol = [0, 0, 0]
        for bit, (i, j) in enumerate(((0, 1), (0, 2), (1, 2))):
            if mask >> bit & 1:
                pol[i] ^= 1 << j
                pol[j] ^= 1 << i
        return len(Basis(pol).piv)
    for value in range(8):
        s, t, z = [(value >> i) & 1 for i in range(3)]
        if not (s & t) and not ((s ^ t) & z):
            assert not (s & z)
    completions = [2 ^ c ^ (6 if d else 0) for c in (0, 1) for d in (0, 1)]
    assert all(rank3(q) == 2 for q in completions)
    source = Path(__file__).resolve()
    result = {"scope": "one hidden product followed by parallel ANDs; not arbitrary feedback",
              "first_product_classes": len(rows), "promise_points": len(points),
              "class_counts": [{"allowed_linear_dimension": k[0], "chosen_d_is_zero": k[1], "count": v}
                               for k, v in sorted(counts.items())],
              "common_replacement_witnesses": rows,
              "two_product_completion_counterexample": {"promise": "st=0 and (s+t)z=0", "target": "sz",
                                                         "promised_cost": 0, "completion_polar_ranks": [rank3(q) for q in completions]},
              "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest()}
    output = source.with_name("pair_promise13_countermodel_normalform_results.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in ("scope", "first_product_classes", "class_counts", "two_product_completion_counterexample")}, indent=2))


if __name__ == "__main__":
    main()
