"""Exhaust two terminal output cuts for the Boolean direct sum of two matmul2s.

No circuit, SAT, symmetry, or numerical dependencies. A byte packages two
coefficient matrices in row-major order, first copy in its low nibble.
Run from the repository root; --all checks every mixed terminal mask, without
using change-of-basis orbits. --witnesses prints certificates for every E.
"""
import argparse
import json
import sys
from collections import Counter
from itertools import combinations


def rank(m):
    return int(bool(m)) + ((m & 1) * (m >> 3) ^ (m >> 1 & 1) * (m >> 2 & 1))


def ranks(mask):
    return rank(mask & 15), rank(mask >> 4)


def planes(n):
    return ((a, b, a ^ b) for a, b in combinations(range(1, 1 << n), 2) if b < a ^ b)


def orthogonal(a, b):
    return (a & b).bit_count() % 2 == 0


def plane_type(plane):
    return sorted(ranks(m) for m in plane)


TWO_COPY_PLANES = {
    "coupled_nil": [p for p in planes(8) if plane_type(p) == [(1, 1), (2, 2), (2, 2)]],
    "invertible": [p for p in planes(8) if plane_type(p) == [(2, 2)] * 3],
}
SINGLE_NIL = [p for p in planes(4) if sorted(map(rank, p)) == [1, 2, 2]]


def split_witness(d, e):
    """Exhibit a pure hard pair and a hard pair lifted with offsets in that copy."""
    obs = [x for x in range(256) if orthogonal(x, d) and orthogonal(x, e)]
    for shift in (0, 4):
        other = 4 - shift
        pure = {x >> shift & 15 for x in obs if not (x >> other & 15)}
        lifts = {x >> other & 15: x for x in reversed(obs)}
        for keep in SINGLE_NIL:
            if not pure.issuperset(keep):
                continue
            for remove in SINGLE_NIL:
                if lifts.keys() >= set(remove):
                    # Lifts for two basis elements suffice; take the XOR for the third.
                    a, b, _ = remove
                    return dict(rule="lifted_nil", pure_shift=shift, keep=keep,
                                lifted=(lifts[a], lifts[b], lifts[a] ^ lifts[b]))
    raise AssertionError(f"uncovered: D={d}, E={e}")


def check_direction(d):
    available = {kind: [p for p in ps if all(orthogonal(x, d) for x in p)]
                 for kind, ps in TWO_COPY_PLANES.items()}
    records = {}
    for e in range(1, 256):
        if e >= (d ^ e):
            continue
        cert = next((dict(rule=kind, plane=p) for kind, ps in available.items() for p in ps
                     if all(orthogonal(x, e) for x in p)), None)
        records[e] = cert if cert is not None else split_witness(d, e)
    assert len(records) == 127
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--witnesses", action="store_true")
    args = parser.parse_args()
    ds = [d for d in range(256) if min(ranks(d)) > 0] if args.all else [0x11, 0x19, 0x99]
    summary = Counter()
    for d in ds:
        certs = check_direction(d)
        summary.update(c["rule"] for c in certs.values())
        if args.witnesses:
            print(json.dumps({"D": d, "certificates": certs}))
        elif not args.all:
            print(d, dict(Counter(c["rule"] for c in certs.values())),
                  "lifted", [e for e, c in certs.items() if c["rule"] == "lifted_nil"])
    print(len(ds), "mixed terminal directions;", sum(summary.values()), "flags certified", dict(summary),
          file=sys.stderr if args.witnesses else sys.stdout)


if __name__ == "__main__":
    main()
