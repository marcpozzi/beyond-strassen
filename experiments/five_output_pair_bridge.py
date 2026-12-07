"""Check finite data in the conditional route to unrestricted lower18.

The Mirwald--Schnorr two-output theorem is an explicit external mathematical
input, not a theorem verified by this script or a new Lean axiom. All other
matrix and decoder calculations below are literal finite checks.
"""
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
H5 = [12, 53, 66, 151, 259]
PAIR = [123, 174]
SELECTORS = [7, 11]


def xor_selected(basis, selector):
    result = 0
    for i, value in enumerate(basis):
        if selector >> i & 1:
            result ^= value
    return result


def rank(rows, width):
    """Low-pivot elimination, independent of the original certificate checker."""
    rows = list(rows)
    size = 0
    for col in range(width):
        pivot = next((i for i in range(size, len(rows)) if rows[i] >> col & 1), None)
        if pivot is None:
            continue
        rows[pivot], rows[size] = rows[size], rows[pivot]
        for i in range(len(rows)):
            if i != size and rows[i] >> col & 1:
                rows[i] ^= rows[size]
        size += 1
    return size


def q(mask, point):
    result = 0
    for i in range(3):
        for j in range(3):
            if mask >> (3*i+j) & 1:
                for k in range(3):
                    result ^= ((point >> (3*i+k)) & 1) & ((point >> (9+3*k+j)) & 1)
    return result


def polar(mask):
    return [sum((q(mask, (1 << i) ^ (1 << j)) ^ q(mask, 1 << i)
                 ^ q(mask, 1 << j) ^ q(mask, 0)) << j for j in range(18))
            for i in range(18)]


def check_pair(first, second):
    assert first and second and first != second
    masks = [first, second, first ^ second]
    rows = [polar(m) for m in masks]
    assert all(rank(p, 18) == 18 for p in rows)
    assert all(rows[0][i] ^ rows[1][i] == rows[2][i] for i in range(18))
    return masks


def main():
    if not __debug__:
        raise RuntimeError('Run without Python -O: assertions check the result.')
    assert rank(H5, 9) == 5
    assert [xor_selected(H5, s) for s in SELECTORS] == PAIR
    masks = check_pair(*PAIR)
    assert masks == [123, 174, 213]
    assert xor_selected(H5, 12) == 213
    scalar_costs = [rank(polar(m), 18)//2 for m in masks]
    assert scalar_costs == [9, 9, 9]
    assert sum(scalar_costs) == 27 > 2*13
    # The three nonzero readout words of any two-dimensional binary code
    # contain each nonzero gate coordinate exactly twice.
    assert all(sum((a & w).bit_count() % 2 for a in (1, 2, 3)) == 2
               for w in (1, 2, 3))

    # A stronger, optional corollary: all seven two-dimensional hyperplanes
    # of this three-dimensional output space contain such a hard pair.
    division_basis = [123, 174, 271]
    h5span = {xor_selected(H5, s) for s in range(32)}
    assert rank(division_basis, 9) == 3 and set(division_basis) <= h5span
    division = [xor_selected(division_basis, s) for s in range(8)]
    assert all(rank(polar(m), 18) == 18 for m in division[1:])
    for normal in range(1, 8):
        plane = [division[s] for s in range(1, 8)
                 if (s & normal).bit_count() % 2 == 0]
        assert len(plane) == 3 and set(check_pair(plane[0], plane[1])) == set(plane)

    # Check that the previously replayed structural receipt points to the
    # precise certificate used in the mathematical bridge to the full product.
    proof = ROOT/'certificates/three-by-three-18-rigidity-proof.json'
    structural_path = ROOT/'certificates/three-by-three-18-rigidity.json'
    structural = json.loads(structural_path.read_text())
    assert structural['proof_sha256'] == sha256(proof.read_bytes()).hexdigest()
    assert structural['five_output_basis'] == H5
    assert structural['sufficient_unrestricted_target'] == 'five_output_lower_bound_14'

    result = {
        'date': '2026-12-05',
        'model': 'unrestricted Boolean XOR-AND, constants and XOR free',
        'five_output_basis': H5,
        'pair_masks': PAIR, 'pair_decoders': SELECTORS,
        'third_mask': 213, 'third_decoder': 12,
        'polar_ranks': [18, 18, 18],
        'scalar_costs': scalar_costs,
        'pair_gate_count_inequality': '27 <= 2*k',
        'external_mathematical_input': {
            'name': 'Mirwald--Schnorr two-output quadraticization theorem',
            'statement': 'Every pair of quadratic Boolean functions has an optimal depth-one XOR-AND circuit.',
            'original_doi': '10.1016/0304-3975(92)90235-8',
            'original_theorem': '4.6',
            'primary_confirmation': 'https://arxiv.org/pdf/1407.6169',
            'verified_by_this_script': False,
            'proof_reconstruction_status': 'unresolved; private-support inference has a checked counterexample',
        },
        'unrestricted_bounds_below_are_conditional': True,
        'unconditionally_lean_verified_full_matrix_lower_bound': 17,
        'literature_assisted_unrestricted_pair_lower_bound': 14,
        'division_space_basis': division_basis,
        'division_space_nonzero_masks': division[1:],
        'division_space_hyperplanes_checked': 7,
        'literature_assisted_unrestricted_five_output_lower_bound': 15,
        'literature_assisted_unrestricted_full_matrix_lower_bound': 18,
        'existing_upper_bound': 21,
        'lean_formalized_lower18': False,
        'lean_formalized_lower17': True,
        'structural_certificate_sha256': sha256(proof.read_bytes()).hexdigest(),
        'structural_receipt_sha256': sha256(structural_path.read_bytes()).hexdigest(),
        'checker_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    output = ROOT/'certificates/five-output-pair-bridge.json'
    output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
