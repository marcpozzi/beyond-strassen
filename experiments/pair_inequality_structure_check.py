"""Reproduce the small-block promise test and verify its symmetry reduction.

This is an exact finite computational check, not a Lean proof of the
18-variable pair inequality. All Boolean functions have six inputs here.

Why the search covers nonlinear feedback: work modulo free affine functions
on the 48-point promise. The first nonredundant gate is a quadratic class w.
The C++ checker verifies w is outside the target plane T for every first gate.
If a three-gate suffix reaches T, its entire generator space has dimension
at most three and contains the three-dimensional space T+<w>. They therefore
coincide. Thus the second gate must lie in one of the three nonzero cosets
of <w> in T+<w>. This is a consequence, not a quadratic-circuit assumption.
The second operands range over every affine combination of inputs and w;
the third operands range over every affine combination of inputs and both
previous generators. Constants and normalization terms are free. Dependent
operands add no new generator and cannot reach the required dimension three.
For independent operands, the three bases of their two-dimensional plane
produce products differing only by an already available signal, so one basis
per plane suffices. The final test is literal target-coset membership.

The symmetry check then covers every independent first-gate operand pair.
Consequently the finite result excludes four ANDs for the full six-variable
pair; a literal five-gate upper construction is checked as well. There is no
assumed direct-sum rule extending this one-block result to three blocks.
"""
from collections import deque
import hashlib
import json
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Run without -O: this checker requires active assertions")

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "experiments/pair_inequality_structure_promise6.cpp"
OUT = ROOT / "experiments/pair_inequality_structure_promise6_results.json"


def parity(x):
    return x.bit_count() & 1


def f(z):
    return parity((z & 7) & (z >> 3))


def g(z):
    x, y = z & 7, z >> 3
    my = ((y >> 2) & 1) | (((y & 1) ^ ((y >> 2) & 1)) << 1) | (((y >> 1) & 1) << 2)
    return parity(x & my)


def apply(columns, z):
    r = 0
    for i, c in enumerate(columns):
        if z >> i & 1:
            r ^= c
    return r


def pull_normal(columns, normal):
    return sum(parity(normal & c) << i for i, c in enumerate(columns))


def affine(values):
    coeff = [values[1 << i] ^ values[0] for i in range(6)]
    return all(values[z] == (values[0] ^ parity(z & sum(c << i for i, c in enumerate(coeff))))
               for z in range(64))


def symmetry_check():
    generators = set()
    for matrix in range(512):
        rows = [(matrix >> (3 * i)) & 7 for i in range(3)]
        for upper in (False, True):
            columns = []
            for i in range(6):
                z = 1 << i
                source = z >> 3 if upper else z & 7
                update = sum(parity(row & source) << j for j, row in enumerate(rows))
                columns.append(z ^ (update if upper else update << 3))
            columns = tuple(columns)
            if all(affine([q(apply(columns, z)) ^ q(z) for z in range(64)]) for q in (f, g)):
                assert all(apply(columns, apply(columns, z)) == z for z in range(64))
                generators.add(columns)
    orbit = {1}
    queue = deque([1])
    while queue:
        a = queue.popleft()
        for columns in generators:
            b = pull_normal(columns, a)
            if b not in orbit:
                orbit.add(b)
                queue.append(b)
    assert orbit == set(range(1, 64))
    # Every generated map is invertible and preserves both quadratics modulo
    # affine terms. Transitivity sends any independent operand pair to (1,v),
    # with v in {2,...,63}; the pair target changes only by free affine terms.
    return {"involutory_generators": len(generators), "nonzero_normal_orbit": len(orbit),
            "generator_columns": sorted(generators)}


def main():
    symmetry = symmetry_check()
    binary = "/private/tmp/pair-promise6"
    subprocess.run(["c++", "-O3", "-std=c++17", str(SOURCE), "-o", binary], check=True)
    rows = [json.loads(subprocess.check_output([binary, str(v)], text=True)) for v in range(2, 64)]
    assert all(not row["found"] and not row["control"] for row in rows)
    assert all(row["first_classes"] == 605 and row["second_tests"] == 1613535 for row in rows)
    positive = json.loads(subprocess.check_output([binary, "32", "--control"], text=True))
    assert positive["control"] and positive["found"]
    # Independent literal positive-control check, valid on the entire cube.
    for z in range(64):
        p = (z & 1) * (((z >> 2) ^ (z >> 3)) & 1)
        q = ((z >> 1) & 1) * (((z >> 3) ^ (z >> 4)) & 1)
        r = ((z ^ (z >> 1)) & 1) * ((z >> 3) & 1)
        assert p ^ r == (((z & 1) * ((z >> 2) & 1)) ^ (((z >> 1) & 1) * ((z >> 3) & 1)))
        assert q ^ r == (((z & 1) * ((z >> 3) & 1)) ^ (((z >> 1) & 1) * ((z >> 4) & 1)))
    for z in range(64):
        x0, x1, x2, y0, y1, y2 = [(z >> i) & 1 for i in range(6)]
        # Three products handle x0=0; two restore its contributions.
        a = (x1 ^ x2) & y1
        b = x2 & (y1 ^ y2)
        c = x1 & (y0 ^ y1 ^ y2)
        d = x0 & y0
        e = x0 & y2
        assert a ^ b ^ d == f(z)
        assert a ^ c ^ e == g(z)
    result = {"scope": "one six-variable pencil block only; unrestricted three-AND suffix on every first-gate zero-set promise",
              "is_lean_proof": False, "proves_full_18_variable_bound": False,
              "six_variable_full_pair_lower": 5, "six_variable_full_pair_upper": 5,
              "symmetry": symmetry, "results": rows, "positive_control": positive,
              "total_second_planes": sum(r["second_tests"] for r in rows),
              "total_third_planes": sum(r["third_tests"] for r in rows),
              "source_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                                for p in (SOURCE, Path(__file__).resolve())}}
    OUT.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in ("scope", "total_second_planes", "total_third_planes")}))


if __name__ == "__main__":
    main()
