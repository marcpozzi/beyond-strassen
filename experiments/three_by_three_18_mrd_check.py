"""Independent small check of the full-rank suffix geometry toward lower18.

No imports from the original lower-bound search/checker. This verifies the
matrix geometry and coding arithmetic, not the unrestricted lower18 claim.
The rigidity certificate supplies the separate circuit-to-geometry deduction.
"""
from collections import Counter
import hashlib
import json
from math import comb
from pathlib import Path


def rank(mask):
    rows = [(mask >> (3*i)) & 7 for i in range(3)]
    size = 0
    for bit in (1, 2, 4):
        pivot = next((j for j in range(size, 3) if rows[j] & bit), None)
        if pivot is None:
            continue
        rows[size], rows[pivot] = rows[pivot], rows[size]
        for j in range(3):
            if j != size and rows[j] & bit:
                rows[j] ^= rows[size]
        size += 1
    return size


def main():
    invertibles = {m for m in range(512) if rank(m) == 3}
    planes = {tuple(sorted((a, b, a ^ b)))
              for a in invertibles for b in invertibles
              if a < b and a ^ b in invertibles}
    spaces = set()
    extensions_hist = Counter()
    for plane in planes:
        extensions = {tuple(sorted((*plane, x, *(x ^ a for a in plane))))
                      for x in invertibles if x not in plane
                      and all(x ^ a in invertibles for a in plane)}
        extensions_hist[len(extensions)] += 1
        spaces.update(extensions)
    assert len(invertibles) == 168
    assert len(planes) == 1344 and len(spaces) == 192
    assert extensions_hist == {1: 1344}
    normals = (489, 330, 84)
    normal_span = {0}
    for m in normals:
        normal_span |= {x ^ m for x in normal_span}
    assert tuple(sorted(normal_span - {0})) in spaces
    target = [m for m in range(512)
              if all((m & d).bit_count() % 2 == 0 for d in normals)]
    distribution = Counter(map(rank, target))
    assert distribution == {0: 1, 2: 49, 3: 14}
    # Independently enumerate all extensions of the standard field code.
    field = {0}
    for m in (273, 172, 370):
        field |= {x ^ m for x in field}
    four_spaces = {tuple(sorted(field | {x ^ d for d in field}))
                   for x in range(512) if x not in field}
    assert len(four_spaces) == 63
    four_profiles = Counter(tuple(sorted(Counter(map(rank, d)).items()))
                            for d in four_spaces)
    assert four_profiles == {((0, 1), (1, 1), (2, 4), (3, 10)): 49,
                             ((0, 1), (2, 7), (3, 8)): 14}
    survivors = [d for d in four_spaces if all(rank(x) >= 2 for x in d if x)]
    for d in survivors:
        h5 = [m for m in range(512)
              if all((m & x).bit_count() % 2 == 0 for x in d)]
        assert Counter(map(rank, h5)) == {0: 1, 2: 21, 3: 10}
    assert 21*6 + 10*9 == 216 > 208 == 13*16
    assert 64 * sum(comb(14, j) for j in range(4)) > 2**14
    assert 32 * (1 + 8) > 2**8
    receipt = {
        'scope': 'Independent matrix geometry and Hamming arithmetic only',
        'unrestricted_lower18_proved': False,
        'invertible_matrices': len(invertibles),
        'full_rank_planes': len(planes),
        'full_rank_three_spaces': len(spaces),
        'three_space_extensions_per_plane': dict(extensions_hist),
        'representative_normal_basis': normals,
        'orthogonal_target_rank_distribution': dict(distribution),
        'four_space_extensions': len(four_spaces),
        'rank_one_free_four_space_extensions': len(survivors),
        'five_output_rank_distribution': {0: 1, 2: 21, 3: 10},
        'five_output_weight_obstruction': [216, 208],
        'hamming_obstructions': [[30080, 16384], [288, 256]],
        'checker_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    path = Path(__file__).resolve().parents[1] / 'certificates/three-by-three-18-mrd-independent.json'
    path.write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without Python -O: assertions check the result.')
    main()
