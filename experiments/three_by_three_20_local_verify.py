"""Independently enumerate all 13 local envelopes in binary order (NumPy).

The C++ search uses a Gray-code walk. This verifier builds all binary sums
and checks the rank-two identity for each of the three nonzero quotient cosets.
"""
import itertools
import json
from pathlib import Path
import numpy as np
from three_by_three_20_local import quad, rank

ROOT = Path(__file__).resolve().parents[1]
PAIRS = list(itertools.combinations(range(18), 2))


def matrix(q):
    rows = [0]*18
    for k, (i, j) in enumerate(PAIRS):
        if q >> k & 1:
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
    return rows


def verify():
    c = json.loads((ROOT/'certificates/three-by-three-upper-21.json').read_text())
    receipt = json.loads((ROOT/'certificates/three-by-three-20-local-search.json').read_text())
    qs = [quad(u, v) for u, v in c['gates']]
    weights = [sum(((mask >> k) & 1) << j for j, mask in enumerate(c['outputs'])) for k in range(21)]
    assert rank(qs) == 21 and len(set(weights)) == 21 and all(weights)
    targets = []
    for i in range(3):
        for j in range(3):
            q = 0
            for k in range(3):
                q ^= quad(1 << (3*i+k), 1 << (9+3*k+j))
            targets.append(q)
    eligible = [ids for ids in itertools.combinations(range(21), 3) if rank(weights[i] for i in ids) == 2]
    assert eligible == [tuple(r['removed']) for r in receipt['tested_triples']]
    for ids, row in zip(eligible, receipt['tested_triples']):
        basis = [q for k, q in enumerate(qs) if k not in ids]
        for q in targets:
            if rank(basis+[q]) > len(basis):
                basis.append(q)
        assert len(basis) == 20
        a = np.zeros((1 << 20, 18), dtype=np.uint32)
        for k, q in enumerate(basis):
            a[1 << k:1 << (k+1)] = a[:1 << k] ^ np.array(matrix(q), dtype=np.uint32)
        # Work on one nonzero coset at a time to keep temporary memory bounded.
        counts = []
        for coset in [1, 2, 3]:
            block = a[coset << 18:(coset+1) << 18]
            first = np.argmax(block != 0, axis=1)
            v = block[np.arange(len(block)), first]
            low = v & (~v + np.uint32(1))
            _, exponent = np.frexp(low)
            second = np.maximum(exponent-1, 0)
            u = block[np.arange(len(block)), second]
            good = v != 0
            for k in range(18):
                required = (((u >> k) & 1)*v) ^ (((v >> k) & 1)*u)
                good &= block[:, k] == required
            counts.append(int(np.count_nonzero(good)))
        assert counts == row['nonzero_coset_points'] == [0, 0, 0]
        print(json.dumps(dict(removed=ids, independently_verified_counts=counts)), flush=True)
    print(json.dumps(dict(verified=True, envelopes=len(eligible),
                          forms_per_envelope=1 << 20,
                          nonzero_coset_forms=len(eligible)*3*(1 << 18),
                          no_depth_one_three_to_two_seed_replacement=True)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    verify()
