"""Independent literal-polar audit of the H5 two-output theorem application.

The finite calculations below do not prove the external Mirwald--Schnorr
quadraticization theorem.  That published theorem is explicitly recorded as
the dependency which lifts the pair bound to unrestricted Boolean circuits.
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
H5 = [12, 53, 66, 151, 259]


def xor_selected(values, selection):
    answer = 0
    for i, value in enumerate(values):
        if (selection >> i) & 1:
            answer ^= value
    return answer


def binary_rank(rows):
    # Deliberately independent of the certificate checker's canonical basis.
    rows = list(rows)
    rank = 0
    for col in range(max((x.bit_length() for x in rows), default=0)):
        pivot = next((i for i in range(rank, len(rows)) if rows[i] >> col & 1), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i] >> col & 1:
                rows[i] ^= rows[rank]
        rank += 1
    return rank


def evaluate(mask, bits):
    value = 0
    for i in range(3):
        for j in range(3):
            if mask >> (3*i+j) & 1:
                for k in range(3):
                    value ^= ((bits >> (3*i+k)) & 1) & ((bits >> (9+3*k+j)) & 1)
    return value


def literal_polar(mask):
    return [sum((evaluate(mask, (1 << i) ^ (1 << j)) ^
                 evaluate(mask, 1 << i) ^ evaluate(mask, 1 << j) ^
                 evaluate(mask, 0)) << j for j in range(18))
            for i in range(18)]


def main():
    if not __debug__:
        raise RuntimeError('Proof checks require Python without -O.')
    span = {xor_selected(H5, i): i for i in range(32)}
    assert len(span) == 32
    pencil = [123, 174]
    triple = [123, 174, 213]
    assert pencil[0] ^ pencil[1] == triple[2]
    assert [span[m] for m in triple] == [7, 11, 12]
    for mask in triple:
        assert binary_rank([(mask >> (3*i)) & 7 for i in range(3)]) == 3
        assert binary_rank(literal_polar(mask)) == 18
    assert (9+9+9+1)//2 == 14

    # Stronger independent cross-check: a 3D subspace of H5 with seven
    # full-rank forms.  Its seven 2D hyperplanes all have the same pair bound.
    d3 = [123, 174, 271]
    d3_elements = [xor_selected(d3, i) for i in range(8)]
    assert len(set(d3_elements)) == 8
    assert all(m in span for m in d3_elements)
    assert all(binary_rank(literal_polar(m)) == 18 for m in d3_elements[1:])
    hyperplanes = []
    for normal in range(1, 8):
        masks = [d3_elements[i] for i in range(1, 8) if (i & normal).bit_count() % 2 == 0]
        assert len(masks) == 3 and masks[0] ^ masks[1] == masks[2]
        hyperplanes.append(masks)

    report = dict(
        checked='finite algebra only; unrestricted lifting uses cited theorem',
        input_bits=18, h5_basis=H5, pencil=pencil,
        nonzero_pencil_masks=triple, h5_decoders=[span[m] for m in triple],
        polar_ranks=[binary_rank(literal_polar(m)) for m in triple],
        pair_depth_one_lower_bound=14,
        external_theorem=dict(
            authors='Roland Mirwald and Claus-Peter Schnorr', year=1992,
            theorem='4.6: unrestricted and depth-one multiplicative complexities coincide for two quadratic Boolean outputs',
            doi='10.1016/0304-3975(92)90235-8',
            primary_text='https://www.academia.edu/122036468/The_multiplicative_complexity_of_quadratic_boolean_forms',
            independent_primary_confirmation='https://arxiv.org/pdf/1407.6169'),
        unrestricted_pair_lower_bound_using_external_theorem=14,
        full_rank_three_space_basis=d3,
        full_rank_three_space_decoders=[span[m] for m in d3],
        full_rank_three_space_hyperplanes=hyperplanes,
        unrestricted_h5_lower_bound_using_external_theorem_and_last_cut=15,
        lean_formalized=False,
    )
    (ROOT/'certificates/five-output-rigidity-audit.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
