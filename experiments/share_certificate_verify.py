"""Check partial-sharing lower bounds using restrictions of literal truth tables."""
import argparse
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def matmul(a, b):
    out = 0
    for i in range(2):
        for j in range(2):
            value = ((a >> (2*i)) & (b >> j) & 1) ^ ((a >> (2*i + 1)) & (b >> (2 + j)) & 1)
            out |= value << (2*i + j)
    return out


def truth_rows(identical):
    # With just one shared entry, three extra bits vary the entries other than d.
    # The eight right bits encode the independent B and C in row-major order.
    rows = [[] for _ in range(256)]
    for left in range(16 if identical else 128):
        a = left & 15
        a2 = a ^ (left >> 4)
        ports = [0] * 8
        for right in range(256):
            out = matmul(a, right & 15) | (matmul(a2, right >> 4) << 4)
            for j in range(8):
                ports[j] |= ((out >> j) & 1) << right
        cols = [0]
        for v in ports:
            cols += [v ^ w for w in cols]
        for form, table in enumerate(cols):
            rows[form].append(table)
    return rows


def members(basis):
    space = [0]
    for v in basis:
        assert 0 < v < 256
        space += [x ^ v for x in space]
    assert len(space) == len(set(space))
    return space


def key(basis):
    return sum(1 << x for x in members(basis))


def dimension(size):
    assert size > 0 and size & (size - 1) == 0
    return size.bit_length() - 1


def hyperplanes(basis):
    space = members(basis)
    for mask in range(1, 1 << len(basis)):
        yield sum(1 << x for i, x in enumerate(space) if (i & mask).bit_count() % 2 == 0)


def verify(certificate, identical):
    if not __debug__:
        raise RuntimeError("Verification requires enabled Python assertions.")
    truth = truth_rows(identical)
    all_left, all_right = (1 << len(truth[0])) - 1, (1 << 256) - 1
    zeros = []
    for rows in truth:
        right = all_right
        for row in rows:
            right &= ~row
        zeros.append((sum(1 << x for x, r in enumerate(rows) if r == 0), right))

    records = {}
    rules = Counter()
    data = json.loads(certificate.read_text())
    for basis, bound, rule, *extra in data:
        sid = key(basis)
        assert sid not in records
        left, right = all_left, all_right
        for v in basis:
            left &= zeros[v][0]
            right &= zeros[v][1]
        if rule == 'zero':
            assert not basis and bound == 0
        elif rule == 'cut':
            assert basis and left != all_left
            for hid in hyperplanes(basis):
                assert bound <= 1 + records[hid][0]
        elif rule == 'eliminate':
            child, = extra
            hid = key(child)
            assert len(child) + 1 == len(basis) and hid & sid == hid
            prev, l0, r0 = records[hid]
            f = next(v for v in basis if not (hid >> v) & 1)
            # Distinct restricted rows form the image of a linear map. Its
            # dimension is the cross rank in the private-direction inequality.
            tables = {row & r0 for x, row in enumerate(truth[f]) if (l0 >> x) & 1}
            gain = (dimension(l0.bit_count()) - dimension(left.bit_count())
                    + dimension(r0.bit_count()) - dimension(right.bit_count())
                    - dimension(len(tables)))
            assert bound <= prev + gain
        else:
            raise ValueError(f'unknown rule: {rule}')
        records[sid] = (bound, left, right)
        rules[rule] += 1
    target = 13 if identical else 14
    assert records[(1 << 256) - 1][0] == target
    assert all(records[hid][0] >= target - 1 for hid in hyperplanes([1 << j for j in range(8)]))
    print(f"Full eight-output target requires at least {target}. "
          f"Verified {len(records)} nodes: {dict(rules)}.")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--identical-left", type=Path, metavar="CERTIFICATE",
                        help="verify a certificate for the identical-matrix restriction")
    args = parser.parse_args()
    default = ROOT / "certificates/share-lower-single-entry.json"
    verify(args.identical_left or default, args.identical_left is not None)
