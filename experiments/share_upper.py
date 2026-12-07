"""Check the shared-diagonal 3n+1 circuit and its application to partial sharing.

A matrix is four row-major bits in little-endian order. All counted gates are
evaluated explicitly. Input/output coordinate changes are free linear maps.
"""
from collections import Counter
from itertools import combinations, product


def multiply(a, b):
    def entry(i, j):
        return sum(((a >> (2 * i + k)) & 1) * ((b >> (2 * k + j)) & 1)
                   for k in range(2)) % 2
    return sum(entry(i, j) << (2 * i + j) for i, j in product(range(2), repeat=2))


def shared_diagonal_product(columns):
    """Columns are (left matrix, u, v). Return all column pairs and gate count."""
    if not columns:
        return [], 0
    first = columns[0][0]
    products = 0

    def gate(left, right):
        nonlocal products
        products += 1
        return left & right

    h = gate(first & 1, first >> 3)
    out = []
    for m, u, v in columns:
        a, d = m & 1, m >> 3
        b, c = (m >> 1) & 1, (m >> 2) & 1
        s = h ^ gate(a ^ v, d ^ u)
        out.append((s ^ gate(b ^ d ^ u, v), s ^ gate(a ^ c ^ v, u)))
    return out, products


def rank(m):
    return int(bool(m)) + (((m & 1) & (m >> 3)) ^ ((m >> 1) & (m >> 2) & 1))


UNITS = [m for m in range(16) if rank(m) == 2]
INV = {a: next(b for b in UNITS if multiply(a, b) == 9) for a in UNITS}


def transform(p, m, q):
    return multiply(multiply(p, m), q)


def orientations():
    # For each line/plane, seek invertible p,q such that p*L*q is off-diagonal.
    spaces = {(v,) for v in range(1, 16)}
    spaces.update(tuple(sorted((u, v, u ^ v))) for u, v in combinations(range(1, 16), 2))
    return {space: next(((p, q) for p, q in product(UNITS, repeat=2)
                         if all(transform(p, v, q) & 9 == 0 for v in space)), None)
            for space in spaces}


def columns_of(m, vector_pair):
    return [(m, (vector_pair >> j) & 1, (vector_pair >> (j + 2)) & 1) for j in range(2)]


def repack(col1, col2):
    return col1[0] + 2 * col2[0] + 4 * col1[1] + 8 * col2[1]


def verify():
    orientations_by_space = orientations()
    counts = Counter((len(s), tuple(sorted(map(rank, s)))) for s, trans in
                     orientations_by_space.items() if trans is not None)
    assert sum(n for (size, _), n in counts.items() if size == 1) == 15
    assert sum(n for (size, _), n in counts.items() if size == 3) == 18
    for (size, profile), n in sorted(counts.items()):
        print(f"covered spaces: nonzero elements={size}, ranks={profile}, number={n}")

    # Each product C=M*N recovers as p^-1[(p*M*q)*(q^-1*N)].
    rows = 0
    for delta in range(1, 16):
        p, q = orientations_by_space[(delta,)]
        for a, b, c, t in product(range(16), range(16), range(16), range(2)):
            a2 = a ^ (delta if t else 0)
            first = columns_of(transform(p, a, q), multiply(INV[q], b))
            second = columns_of(transform(p, a2, q), multiply(INV[q], c))
            out, gates = shared_diagonal_product(first + second)
            assert gates == 13
            assert multiply(INV[p], repack(*out[:2])) == multiply(a, b)
            assert multiply(INV[p], repack(*out[2:])) == multiply(a2, c)
            rows += 1
    print(f"verified {rows:,} input/direction incidences; every circuit used 13 ANDs")

    promised = [(a, a2) for a, a2 in product(range(16), repeat=2)
                if ((a & 9) == 9) == ((a2 & 9) == 9)]
    assert len(promised) == 160
    for a, a2 in promised:
        for b, c in product(range(16), repeat=2):
            out, gates = shared_diagonal_product(columns_of(a,b) + columns_of(a2,c))
            assert gates == 13
            assert repack(*out[:2]) == multiply(a,b) and repack(*out[2:]) == multiply(a2,c)
    print(f"verified {len(promised) * 256:,} promised inputs ({len(promised)} left-matrix pairs)")


if __name__ == "__main__":
    verify()
