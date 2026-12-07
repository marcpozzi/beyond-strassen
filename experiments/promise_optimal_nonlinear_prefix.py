"""Exact checks for an optimal scalar prefix with nonquadratic promised wires.

The Lean file checks cancellation, rank six, and the obstruction to ANY
quadratic completion. This independent check also extends the construction
to the actual q123 scalar on eighteen inputs. Optimality uses the existing
Lean scalar_lower9 theorem; this script is not a new lower-bound proof.
"""
from pathlib import Path
import hashlib
import json

if not __debug__:
    raise RuntimeError("Assertions are required; do not run with -O.")
ROOT = Path(__file__).resolve().parents[1]


def bits(x, n):
    return [(x >> i) & 1 for i in range(n)]


def xor_sum(values):
    result = 0
    for v in values:
        result ^= v
    return result


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot in basis:
                row ^= basis[pivot]
            else:
                basis[pivot] = row
                break
    return len(basis)


def table(fun, inputs):
    return sum(fun(x) << i for i, x in enumerate(inputs))


def anf(fun, n):
    coeffs = [fun(x) for x in range(1 << n)]
    for i in range(n):
        for mask in range(1 << n):
            if mask >> i & 1:
                coeffs[mask] ^= coeffs[mask ^ (1 << i)]
    return [mask for mask, value in enumerate(coeffs) if value]


def wires6(x):
    a0, a1, a2, b0, b1, b2 = bits(x, 6)
    w = a0 & b0
    h = (w ^ b1 ^ b2) & a2
    hp = (w ^ b1) & (a1 ^ a2)
    return w, h, hp


def q6(x):
    a0, a1, a2, b0, b1, b2 = bits(x, 6)
    return (a0 & b0) ^ (a1 & b1) ^ (a2 & b2)


def qmask(x, mask):
    a, b = bits(x & 511, 9), bits(x >> 9, 9)
    return xor_sum(((mask >> (3*r+c)) & 1) & a[3*r+t] & b[3*t+c]
                   for r in range(3) for c in range(3) for t in range(3))


def private_transform(b, mask=123):
    return [xor_sum(((mask >> (3*r+c)) & 1) & b[3*t+c] for c in range(3))
            for r in range(3) for t in range(3)]


def check():
    promised = [x for x in range(64) if not ((x & 1) and (x & 2))]
    cube = [0, 1, 4, 5, 8, 9, 12, 13]
    for x in range(64):
        w, h, hp = wires6(x)
        residual = ((x >> 0) & 1) & ((x >> 1) & 1) & ((x >> 3) & 1)
        assert w ^ h ^ hp == q6(x) ^ residual
    assert len(promised) == 48 and set(cube) <= set(promised)
    quadratic_masks = [mask for mask in range(64) if mask.bit_count() <= 2]
    quadratics = [table(lambda x, m=m: int(x & m == m), promised)
                  for m in quadratic_masks]
    qr = rank(quadratics)
    assert qr == 21
    for wire in [1, 2]:
        assert rank(quadratics + [table(lambda x: wires6(x)[wire], promised)]) == 22
        assert xor_sum(wires6(x)[wire] for x in cube) == 1
    assert anf(lambda x: xor_sum(wires6(x)), 6) == [9, 11, 18, 36]
    assert anf(lambda x: wires6(x)[1], 6) == [13, 20, 36]
    assert anf(lambda x: wires6(x)[2], 6) == [11, 13, 18, 20]
    polar_rows = [sum((q6((1 << i) ^ (1 << j)) ^ q6(1 << i) ^ q6(1 << j)) << j
                      for j in range(6)) for i in range(6)]
    assert rank(polar_rows) == 6
    transform_rows = [sum(v << j for j, v in enumerate(private_transform(bits(1 << i, 9))))
                      for i in range(9)]
    assert rank(transform_rows) == 9
    promised18 = 0
    for x in range(1 << 18):
        a = bits(x & 511, 9)
        bp = private_transform(bits(x >> 9, 9))
        w = a[0] & bp[0]
        h = (w ^ bp[1] ^ bp[2]) & a[2]
        hp = (w ^ bp[1]) & (a[1] ^ a[2])
        gates = [w, h, hp] + [a[i] & bp[i] for i in range(3, 9)]
        result = xor_sum(gates)
        assert len(gates) == 9
        assert result == qmask(x, 123) ^ (a[0] & a[1] & bp[0])
        if not (a[0] & a[1]):
            promised18 += 1
            assert result == qmask(x, 123)
    assert promised18 == 196608
    source_paths = ["experiments/promise_optimal_nonlinear_prefix.py",
                    "lean/PromiseOptimalNonquadratic.lean"]
    receipt = {
        "source_sha256": {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest()
                          for p in source_paths},
        "promise": "A0*A1=0",
        "three_gate_circuit": ["w=A0*B0", "h=(w+B1+B2)*A2", "h'=(w+B1)*(A1+A2)"],
        "readout": "w+h+h'=A0*B0+A1*B1+A2*B2+A0*A1*B0",
        "six_variable_promise_points": len(promised),
        "quadratic_restriction_rank": qr,
        "rank_after_either_interacting_wire": 22,
        "parity_obstruction_cube": cube,
        "interacting_wire_parities": [1, 1],
        "scalar_polar_rank": 6,
        "q123_private_change_rank": 9,
        "q123_extension_gate_count": 9,
        "q123_extension_checked_inputs": 1 << 18,
        "q123_extension_promised_inputs": promised18,
        "scalar_optimality_reference": "BeyondStrassen.PairPromisePublicLower10.scalar_lower9 with j=1, m=123",
        "conclusion": "An optimal nine-gate scalar prefix on an actual A-only promise can have wires with no quadratic completion",
        "weak_quadratic_readout_flattening_refuted": False,
        "promise_lower13_proved": False,
        "matrix_lower18_proved": False,
    }
    path = ROOT / "certificates/promise-optimal-nonlinear-prefix.json"
    path.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    check()
