"""Search only output spaces. Boolean-gate lower bounds are proved in the companion note."""
from itertools import product


def invertible(m):
    return ((m & 1) * (m >> 3)) ^ (((m >> 1) & 1) * ((m >> 2) & 1))


def pair_masks(triples):
    return [(f | (g << 4), h | (j << 4)) for (f, h), (g, j) in product(triples, repeat=2)]


def misses(d, e, pairs):
    for f, h in pairs:
        if all((m & v).bit_count() % 2 == 0 for m in (f, h) for v in (d, e)):
            return False
    return True


def main():
    mixed = pair_masks([(f, h) for f in range(16) for h in range(1, 16)
                        if invertible(f) and not invertible(h) and invertible(f ^ h)])
    field = pair_masks([(f, h) for f in range(16) for h in range(16)
                        if invertible(f) and invertible(h) and invertible(f ^ h)])
    for d in (0x11, 0x19, 0x99):
        es = [e for e in range(1, 256) if e != d]
        left = [e for e in es if misses(d, e, mixed)]
        final = [e for e in left if misses(d, e, field)]
        assert all((e & 15) == 0 or ((e ^ d) & 15) == 0 for e in final)
        print(f'D={d:#04x}: mixed pair {len(es)-len(left)}, field pair {len(left)-len(final)}, '
              f'pure direction {len(final)}; total {len(es)}')


if __name__ == '__main__':
    main()
