#!/usr/bin/env python3
"""Exact ANF obstruction to a bounded nonlinear-defect/surplus argument.

This is not a counterexample to quadratic-pair quadraticization or to the
desired lower bound.  It checks a family of unrestricted scalar circuits.
For even t, t+2 gates compute a quadratic of polar rank 2(t+1), while their
quadratic readout space has dimension only two and their higher-degree
readout space has dimension t.
"""
import json
from functools import reduce


def plus(*ps):
    out = set()
    for p in ps:
        out.symmetric_difference_update(p)
    return frozenset(out)


def mul(p, q):
    out = set()
    for a in p:
        for b in q:
            m = a | b
            if m in out:
                out.remove(m)
            else:
                out.add(m)
    return frozenset(out)


def linear_basis(rows):
    pivots = {}
    for row in rows:
        while row:
            bit = row.bit_length() - 1
            if bit in pivots:
                row ^= pivots[bit]
            else:
                pivots[bit] = row
                break
    return list(pivots.values())


def polar_rank(p, n):
    assert all(m.bit_count() <= 2 for m in p)
    rows = [0] * n
    for m in p:
        if m.bit_count() == 2:
            i, j = [i for i in range(n) if (m >> i) & 1]
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
    return len(linear_basis(rows))


def check(t):
    assert t > 0 and t % 2 == 0
    n = 2 * t + 2
    xs = [frozenset([1 << i]) for i in range(n)]
    a, b = xs[:2]
    cs, ds = xs[2:2+t], xs[2+t:]
    g0 = mul(a, b)
    hidden = [mul(c, plus(g0, d)) for c, d in zip(cs, ds)]
    last = mul(plus(*cs), plus(g0, *ds))
    gates = [g0, *hidden, last]
    returned = plus(*hidden, last)
    expected = plus(*(mul(c, d) for i, c in enumerate(cs)
                      for j, d in enumerate(ds) if i != j))
    assert returned == expected
    f = plus(g0, returned)
    assert polar_rank(returned, n) == 2 * t
    assert polar_rank(f, n) == n

    monomials = sorted(set().union(*gates))
    encode = lambda p: sum(1 << i for i, m in enumerate(monomials) if m in p)
    high = [frozenset(m for m in p if m.bit_count() > 2) for p in gates]
    high_dimension = len(linear_basis([encode(p) for p in high]))
    all_dimension = len(linear_basis([encode(p) for p in gates]))
    quadratic_readouts = set()
    for mask in range(1 << len(gates)):
        p = plus(*(g for i, g in enumerate(gates) if (mask >> i) & 1))
        if all(m.bit_count() <= 2 for m in p):
            quadratic_readouts.add(p)
    assert high_dimension == t
    assert all_dimension == t + 2
    assert quadratic_readouts == {frozenset(), g0, returned, f}
    truth_receipt = check_truth_tables(t, gates)
    return dict(inputs=n, gates=len(gates), scalar_polar_rank=n,
                scalar_optimum=n//2, surplus=1,
                higher_degree_readout_dimension=high_dimension,
                quadratic_readout_dimension=2,
                quadratic_readout_polar_ranks=sorted(
                    polar_rank(p, n) for p in quadratic_readouts),
                independent_truth_table_check=truth_receipt)


def check_truth_tables(t, symbolic_gates):
    """A separate representation: one bit per actual Boolean assignment.

    Gate evaluation uses only bitwise AND/XOR. A Boolean Moebius transform
    recovers ANFs from these truth tables, independently of symbolic products.
    """
    n = 2*t + 2
    points = 1 << n
    full_mask = (1 << points) - 1
    xs = []
    for i in range(n):
        block = 1 << i
        table = ((1 << block) - 1) << block
        period = 2*block
        while period < points:
            table |= table << period
            period *= 2
        xs.append(table)
    a, b = xs[:2]
    cs, ds = xs[2:2+t], xs[2+t:]
    xors = lambda vals: reduce(int.__xor__, vals, 0)
    first = a & b
    hidden = [c & (first ^ d) for c, d in zip(cs, ds)]
    last = xors(cs) & (first ^ xors(ds))
    gates = [first, *hidden, last]
    returned = xors(hidden) ^ last
    expected = xors(c & d for i, c in enumerate(cs)
                    for j, d in enumerate(ds) if i != j)
    assert returned == expected
    output = first ^ returned

    # Literal polar matrix from evaluations at zero, units, and their sums.
    rows = []
    value = lambda table, x: (table >> x) & 1
    for i in range(n):
        rows.append(sum((value(output, (1 << i) ^ (1 << j))
                         ^ value(output, 1 << i) ^ value(output, 1 << j)
                         ^ value(output, 0)) << j for j in range(n)))
    assert len(linear_basis(rows)) == n

    low_mask = 1
    for i in range(n):
        low_mask |= 1 << (1 << i)
        for j in range(i+1, n):
            low_mask |= 1 << ((1 << i) | (1 << j))
    anf_tables = []
    for table, symbolic in zip(gates, symbolic_gates):
        anf = table
        for i, variable in enumerate(xs):
            anf ^= (anf & (full_mask ^ variable)) << (1 << i)
        assert anf == sum(1 << monomial for monomial in symbolic)
        anf_tables.append(anf)
    high_dimension = len(linear_basis([p & ~low_mask for p in anf_tables]))
    total_dimension = len(linear_basis(anf_tables))
    assert high_dimension == t
    assert total_dimension - high_dimension == 2
    return dict(assignments=points, literal_polar_rank=len(linear_basis(rows)),
                higher_degree_dimension=high_dimension,
                quadratic_readout_dimension=total_dimension-high_dimension,
                every_gate_anf_matches=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O: the assertions are the checker.')
    print(json.dumps({'scope': 'scalar structural obstruction, not a pair bound',
                      'checks': [check(t) for t in [2, 4, 6, 8]]}, indent=2))
