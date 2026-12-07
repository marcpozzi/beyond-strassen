"""Reference operations on Boolean functions, using row-major little-endian masks."""
from itertools import product


def mm(a, b):
    """Multiply packed 2-by-2 matrices over F₂."""
    out = 0
    for i, j in product(range(2), repeat=2):
        left = ((a >> (2 * i)) & 1) & ((b >> j) & 1)
        right = ((a >> (2 * i + 1)) & 1) & ((b >> (2 + j)) & 1)
        out |= (left ^ right) << (2 * i + j)
    return out


def target(x):
    return mm(x & 15, x >> 4)


def strassen(x):
    a, b, c, d, e, f, g, h = [(x >> i) & 1 for i in range(8)]
    m1 = (a ^ d) & (e ^ h)
    m2 = (c ^ d) & e
    m3 = a & (f ^ h)
    m4 = d & (g ^ e)
    m5 = (a ^ b) & h
    m6 = (c ^ a) & (e ^ f)
    m7 = (b ^ d) & (g ^ h)
    entries = (m1 ^ m4 ^ m5 ^ m7, m3 ^ m5, m2 ^ m4, m1 ^ m2 ^ m3 ^ m6)
    return sum(entry << i for i, entry in enumerate(entries))


def anf(table, n):
    """Boolean Möbius transform. Applying it twice recovers the original table."""
    coeff = [(table >> i) & 1 for i in range(1 << n)]
    for j in range(n):
        for i in range(1 << n):
            if i & (1 << j):
                coeff[i] ^= coeff[i ^ (1 << j)]
    return sum(v << i for i, v in enumerate(coeff))


def evaluate_circuit(n, gates, outputs):
    """Return full truth tables for arbitrary sequential affine-input AND gates.

    For every operand/readout mask, bit 0 selects constant 1. Bits 1..n select
    inputs, and subsequent bits select gates in computation order. Each gate
    is a pair of such masks. The function rejects forward references.
    """
    if n < 0:
        raise ValueError("the number of primary inputs must be nonnegative")
    rows = 1 << n
    signals = [(1 << rows) - 1]
    signals.extend(sum(((row >> i) & 1) << row for row in range(rows)) for i in range(n))

    def affine(mask):
        if mask < 0 or mask.bit_length() > len(signals):
            raise ValueError("signal mask refers outside the available prefix")
        table = 0
        while mask:
            bit = mask & -mask
            table ^= signals[bit.bit_length() - 1]
            mask ^= bit
        return table

    for left, right in gates:
        signals.append(affine(left) & affine(right))
    return tuple(affine(out) for out in outputs)


def basis(rows):
    """Canonical reduced basis over F₂, ordered by increasing pivot position."""
    pivots = {}
    for row in rows:
        for k in sorted(pivots, reverse=True):
            if row >> k & 1:
                row ^= pivots[k]
        if row:
            k = row.bit_length() - 1
            for j in pivots:
                if pivots[j] >> k & 1:
                    pivots[j] ^= row
            pivots[k] = row
    return tuple(pivots[k] for k in sorted(pivots))


def transpose(x):
    return (x & 9) | ((x & 2) << 1) | ((x & 4) >> 1)


def actions():
    """Yield the 432 dual actions on input normals of the binary matrix product."""
    gl = [a for a in range(16) if ((a & 1) * (a >> 3)) ^ (((a >> 1) & 1) * ((a >> 2) & 1))]
    inv = {a: next(b for b in gl if mm(a, b) == 9) for a in gl}
    for p, q, r in product(gl, repeat=3):
        def transform(x):
            return mm(mm(p, x & 15), inv[q]) | (mm(mm(q, x >> 4), inv[r]) << 4)

        for swap in (False, True):
            cols = [transform(1 << i) for i in range(8)]
            if swap:
                cols = [transpose(x >> 4) | (transpose(x & 15) << 4) for x in cols]
            yield tuple(
                sum(((x & normal).bit_count() % 2) << i for i, x in enumerate(cols))
                for normal in range(256)
            )
