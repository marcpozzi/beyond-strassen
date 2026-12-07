"""Classify every two-dimensional output observation by its coefficient matrices."""
import json
import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from model import mm, transpose


def det(x):
    return ((x & 1) * (x >> 3)) ^ (((x >> 1) & 1) * ((x >> 2) & 1))


def classify():
    gl = [x for x in range(16) if det(x)]
    planes = {tuple(sorted((a, b, a ^ b))) for a, b in combinations(range(1, 16), 2)}
    representatives = ((1, 2), (1, 8), (2, 9), (9, 14))
    records = []
    for count, (a, b) in enumerate(representatives):
        orbit = set()
        for p in gl:
            for q in gl:
                c, d = mm(p, mm(a, q)), mm(p, mm(b, q))
                orbit.add(tuple(sorted((c, d, c ^ d))))
                orbit.add(tuple(sorted((transpose(c), transpose(d), transpose(c ^ d)))))
        assert orbit == {plane for plane in planes if sum(det(x) for x in plane) == count}
        records.append(dict(invertibles=count, representative=[a, b, a ^ b], size=len(orbit)))
    assert sum(r['size'] for r in records) == len(planes) == 35
    return records


if __name__ == '__main__':
    print(json.dumps(classify(), indent=2))
