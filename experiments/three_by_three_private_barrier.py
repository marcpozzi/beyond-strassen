"""Audit a one-step multi-output elimination barrier for the trace projection.

The finite 3-dimensional rank witnesses are verified directly. The reported
449-orbit bound is conditional on the existing search table values; it is not
a proof of the exact complexity of the projection or a barrier to other rules.
"""
import hashlib
import json
from pathlib import Path
from three_by_three_certificate import canonical, elements, kernel

ROOT = Path(__file__).resolve().parents[1]


def rank(m):
    return len(canonical([(m >> (3*i)) & 7 for i in range(3)]))


def subspaces3():
    spaces = {()}
    todo = [()]
    for s in todo:
        for x in range(1, 8):
            t = canonical((*s, x))
            if t not in spaces:
                spaces.add(t)
                todo.append(t)
    assert len(spaces) == 16
    return sorted(spaces, key=lambda s: (len(s), s))


def pairing(u, m, v):
    return sum(((u >> i) & 1)*((m >> (3*i+j)) & 1)*((v >> j) & 1)
               for i in range(3) for j in range(3)) % 2


def restricted_rank(m, left, right):
    return len(canonical([sum(pairing(u, m, v) << j for j, v in enumerate(right))
                          for u in left]))


def run():
    witnesses = []
    traceless = [m for m in range(512) if (m & 273).bit_count() % 2 == 0]
    for left in subspaces3():
        for right in subspaces3():
            target = min(len(left), len(right))
            m = next(m for m in traceless if restricted_rank(m, left, right) == target)
            witnesses.append(dict(left=left, right=right, traceless_mask=m, rank=target))
    source = ROOT/'certificates/three-by-three-lower.json'
    records = json.loads(source.read_text())['records']
    rows = []
    for i, r in enumerate(records):
        if not any(rank(m) == 3 for m in elements(kernel(r['basis'], 9))):
            continue
        left = canonical([sum(((m >> (3*i+j)) & 1) << i for i in range(3))
                          for m in r['basis'] for j in range(3)])
        right = canonical([(m >> (3*i)) & 7 for m in r['basis'] for i in range(3)])
        gain = 3*(3-min(len(left), len(right)))
        rows.append(dict(orbit=i, dimension=len(r['basis']), bound=r['bound'],
                         maximal_private_dimension=gain, resulting_bound=r['bound']+gain))
    assert len(rows) == 449 and max(r['resulting_bound'] for r in rows) == 16
    result = dict(rank_witnesses=witnesses, eligible_orbits=rows,
                  source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                  best_one_step_bound=16,
                  scope='One final common-isotropic private-direction step, using the existing DP bounds.')
    path = ROOT/'certificates/three-by-three-private-barrier.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print('Verified 256 traceless restricted-rank witnesses; 449 eligible orbits; best one-step bound 16.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    run()
