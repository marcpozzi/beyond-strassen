"""Extract and independently check the 17-AND lower-bound certificate.

The checker uses full 18x18 alternating polar matrices, not the searcher's
left/right support formula. Symmetry witnesses are explicit words in invertible
row/column operations and transpose; no orbit-classification claim is trusted.
"""
import argparse
from collections import deque
from functools import lru_cache
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def canonical(vectors):
    rows = {}
    for x in vectors:
        for p in sorted(rows, reverse=True):
            if (x >> p) & 1:
                x ^= rows[p]
        if not x:
            continue
        p = x.bit_length() - 1
        for q in rows:
            if (rows[q] >> p) & 1:
                rows[q] ^= x
        rows[p] = x
    return tuple(rows[p] for p in sorted(rows))


def elements(basis):
    ans = [0]
    for x in basis:
        ans += [x ^ y for y in ans]
    return ans


def hyperplanes(basis):
    # Literal kernels of all nonzero linear functionals on the basis.
    span = elements(basis)
    for mask in range(1, 1 << len(basis)):
        yield canonical(x for j, x in enumerate(span) if not (j & mask).bit_count() % 2)


def move_mask(x, op):
    a = [[(x >> (3*i+j)) & 1 for j in range(3)] for i in range(3)]
    if op == 0:
        a = [a[2], a[0], a[1]]
    elif op == 1:
        a[0] = [x ^ y for x, y in zip(a[0], a[1])]
    elif op == 2:
        a = [[r[2], r[0], r[1]] for r in a]
    elif op == 3:
        a = [[r[0] ^ r[1], r[1], r[2]] for r in a]
    elif op == 4:
        a = list(map(list, zip(*a)))
    else:
        raise ValueError("invalid symmetry generator")
    return sum(a[i][j] << (3*i+j) for i in range(3) for j in range(3))


MOVES = [[move_mask(x, g) for x in range(512)] for g in range(5)]


def move_space(basis, op):
    return canonical(MOVES[op][x] for x in basis)


def paths_to(source, targets):
    pending = set(targets)
    parents = {source: (None, None)}
    queue = deque([source])
    while queue and pending:
        s = queue.popleft()
        pending.discard(s)
        for g in range(5):
            t = move_space(s, g)
            if t not in parents:
                parents[t] = (s, g)
                queue.append(t)
    if pending:
        raise ValueError("claimed equivalence has no symmetry witness")
    out = {}
    for t in targets:
        word, s = [], t
        while parents[s][0] is not None:
            s0, g = parents[s]
            word.append(g)
            s = s0
        out[t] = word[::-1]
    return out


def extract(source, destination, all_terminal_hyperplanes=False):
    data = json.loads(source.read_text())
    records, needed, branches = data['records'], set(), {}
    if all_terminal_hyperplanes:
        records[data['root']]['choice'] = -1

    def visit(i):
        if i in needed:
            return
        needed.add(i)
        r = records[i]
        hs = list(hyperplanes(r['basis']))
        ns = range(len(hs)) if r['choice'] == -1 else [r['choice']-1] if r['choice'] else []
        branches[i] = [(r['children'][j], hs[j]) for j in ns]
        for j, _ in branches[i]:
            visit(j)
    visit(data['root'])
    requested = {}
    for bs in branches.values():
        for j, h in bs:
            requested.setdefault(j, set()).add(h)
    words = {j: paths_to(tuple(records[j]['basis']), hs) for j, hs in requested.items()}
    order = sorted(needed, key=lambda i: (len(records[i]['basis']), i))
    indices = {old: new for new, old in enumerate(order)}
    cert = []
    for i in order:
        r = records[i]
        cert.append(dict(basis=r['basis'], bound=r['bound'],
                         rule='cut' if r['choice'] == -1 else 'eliminate' if r['choice'] else 'zero',
                         branches=[dict(child=indices[j], basis=h, word=words[j][h]) for j, h in branches[i]]))
    destination.write_text(json.dumps(dict(root=indices[data['root']], records=cert), indent=2)+'\n')
    print(f"Extracted {len(cert)} nodes, {sum(len(r['branches']) for r in cert)} edges.")


def multiply(a, b):
    return sum((sum(((a >> (3*i+k)) & 1)*((b >> (3*k+j)) & 1)
                    for k in range(3)) % 2) << (3*i+j) for i in range(3) for j in range(3))


def q(mask, x):
    return (multiply(x & 511, x >> 9) & mask).bit_count() % 2


@lru_cache(None)
def polar(mask):
    # Direct evaluation of q(e_i+e_j)+q(e_i)+q(e_j)+q(0).
    return tuple(sum((q(mask, (1 << i) ^ (1 << j)) ^ q(mask, 1 << i)
                      ^ q(mask, 1 << j) ^ q(mask, 0)) << j for j in range(18))
                 for i in range(18))


def kernel(rows, n):
    rs = canonical(rows)
    pivots = {r.bit_length()-1 for r in rs}
    return tuple((1 << j) | sum(((r >> j) & 1) << (r.bit_length()-1) for r in rs)
                 for j in range(n) if j not in pivots)


@lru_cache(None)
def radical(basis):
    return kernel([r for m in basis for r in polar(m)], 18)


def pairing(rows, u, v):
    return sum(((u >> i) & 1) * (r & v).bit_count() for i, r in enumerate(rows)) % 2


def elimination_gain(s, h):
    vs, vh = radical(s), radical(h)
    hset = set(elements(h))
    f = next(x for x in s if x not in hset)
    restricted = [sum(pairing(polar(f), u, v) << j for j, v in enumerate(vh)) for u in vh]
    rank = len(canonical(restricted))
    assert rank % 2 == 0
    return len(vh) - len(vs) - rank//2


def verify(path):
    data = json.loads(path.read_text())
    verified, edges = [], 0
    for i, r in enumerate(data['records']):
        s = tuple(r['basis'])
        assert s == canonical(s) and all(0 < x < 512 for x in s)
        assert isinstance(r['bound'], int) and r['bound'] >= 0
        hs = set(hyperplanes(s))
        got = set()
        for edge in r['branches']:
            j, h = edge['child'], tuple(edge['basis'])
            assert 0 <= j < i and h in hs
            t, b = verified[j]
            for g in edge['word']:
                t = move_space(t, g)
            assert t == h, 'symmetry witness fails'
            got.add(h)
            edges += 1
            if r['rule'] == 'cut':
                assert r['bound'] <= b + 1
            elif r['rule'] == 'eliminate':
                assert r['bound'] <= b + elimination_gain(s, h)
            else:
                raise ValueError('nonempty branches on a base node')
        if r['rule'] == 'zero':
            assert not s and r['bound'] == 0 and not r['branches']
        elif r['rule'] == 'cut':
            assert s and got == hs
        elif r['rule'] == 'eliminate':
            assert len(r['branches']) == 1
        else:
            raise ValueError('unknown rule')
        verified.append((s, r['bound']))
    s, bound = verified[data['root']]
    assert s == tuple(1 << i for i in range(9))
    # Every nonzero target is non-affine: a unique A_i0 B_0j monomial detects it.
    assert all(any(polar(m)) for m in range(1, 512))
    receipt = dict(verified_lower_bound=bound, nodes=len(verified), edges=edges,
                   certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                   model='unrestricted Boolean XOR-AND', lean_formalized=False)
    root = data['records'][data['root']]
    if root['rule'] == 'cut':
        histogram = {}
        for edge in root['branches']:
            normal, = kernel(edge['basis'], 9)
            rank = len(canonical([(normal >> (3*i)) & 7 for i in range(3)]))
            lower = verified[edge['child']][1]
            key = f'annihilator_rank_{rank}_lower_{lower}'
            histogram[key] = histogram.get(key, 0) + 1
        receipt['terminal_hyperplanes'] = histogram
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without Python -O; assertions are verification checks.')
    p = argparse.ArgumentParser()
    p.add_argument('action', choices=['extract', 'verify'])
    p.add_argument('--source', type=Path, default=ROOT/'certificates/three-by-three-lower.json')
    p.add_argument('--certificate', type=Path, default=ROOT/'certificates/three-by-three-lower-compact.json')
    p.add_argument('--all-terminal-hyperplanes', action='store_true')
    a = p.parse_args()
    if a.action == 'extract':
        extract(a.source, a.certificate, a.all_terminal_hyperplanes)
    else:
        verify(a.certificate)
