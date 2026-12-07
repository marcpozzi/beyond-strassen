"""Finite terminal certificates for a lower bound on (2x2)(2xc), c <= 4.

Inspired by Obuchi's clean-space induction. The proof and meaning of each
witness are in share_upper_lowercheck.md.
"""
from collections import Counter
from itertools import combinations


def reduced_subspaces(n, dimension):
    """Unique reduced echelon basis, with least set bit as pivot."""
    for pivots in combinations(range(n), dimension):
        slots = [(row, j) for row, pivot in enumerate(pivots)
                 for j in range(pivot + 1, n) if j not in pivots]
        for bits in range(1 << len(slots)):
            rows = [1 << p for p in pivots]
            for i, (row, col) in enumerate(slots):
                rows[row] |= ((bits >> i) & 1) << col
            yield rows


def outer(row, col, c):
    return (col if row & 1 else 0) | ((col << c) if row & 2 else 0)


def verify(c):
    n = 2 * c
    words = range(1, 1 << c)
    rank_one = {outer(u, a, c) for u in (1, 2, 3) for a in words}
    # Pullbacks of a complete one-column target and a hard two-column pair.
    pairs = [('one column', outer(1, a, c), outer(2, a, c)) for a in words]
    pairs.extend(('two columns', outer(u, a, c), outer(v, a, c) ^ outer(u, b, c))
                 for a in words for b in words if a != b
                 for u in (1, 2, 3) for v in (1, 2, 3) if u != v)
    tally = Counter()
    for W in reduced_subspaces(n, c - 1):
        tally['examined'] += 1
        span = [0]
        for w in W:
            span += [s ^ w for s in span]
        if not rank_one.isdisjoint(span):
            continue
        tally['full-rank nonzero'] += 1
        for label, f, g in pairs:
            if all((w & f).bit_count() % 2 == 0 and (w & g).bit_count() % 2 == 0
                   for w in W):
                tally[label] += 1
                break
        else:
            raise AssertionError(f"Uncovered base at c={c}: {W}")
    print(f'c={c}: {dict(tally)}')


if __name__ == '__main__':
    for c in range(1, 5):
        verify(c)
