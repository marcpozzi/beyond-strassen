"""Exact quotient-dimension obstruction to deleting two fixed seed gates for one.

This does not exclude a 20-gate circuit obtained by changing three or more
gates, nor sequential nonlinear circuits. Readouts may be changed freely.
"""
import itertools
import json
from pathlib import Path


def rank(vectors):
    basis = {}
    for x in vectors:
        while x:
            pivot = x.bit_length()-1
            if pivot in basis:
                x ^= basis[pivot]
            else:
                basis[pivot] = x
                break
    return len(basis)


def quad(u, v):
    return sum(((((u >> i) & (v >> j)) ^ ((u >> j) & (v >> i))) & 1) << p
               for p, (i, j) in enumerate(itertools.combinations(range(18), 2)))


if __name__ == '__main__':
    root = Path(__file__).resolve().parents[1]
    c = json.loads((root/'certificates/three-by-three-upper-21.json').read_text())
    weights = [sum(((m >> i) & 1) << j for j, m in enumerate(c['outputs']))
               for i in range(len(c['gates']))]
    dimension = rank(quad(u, v) for u, v in c['gates'])
    assert dimension == 21
    assert all(weights) and len(set(weights)) == 21
    candidates = [list(ids) for ids in itertools.combinations(range(21), 3)
                  if rank(weights[i] for i in ids) <= 2]
    print(json.dumps(dict(quadratic_gate_dimension=dimension,
                          distinct_nonzero_readout_columns=len(set(weights)),
                          no_fixed_19_gate_completion_with_one_extra=True,
                          three_to_two_candidate_subsets=candidates), indent=2))
