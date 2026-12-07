"""Exact finite audit of the raw-form invariant under repeated meeting peels.

The induction identity in nonadjacent_structure_shared_fan.txt is the proof;
this program independently checks its linear-form/rank bookkeeping through
eight fan leaves, including both reordering cases. No floating point, external
packages, search cutoff, or original paid-wire deletion is used.
"""
import json
import random
from pathlib import Path


def rank(vectors):
    basis = {}
    for value in vectors:
        while value:
            bit = value.bit_length() - 1
            if bit in basis:
                value ^= basis[bit]
            else:
                basis[bit] = value
                break
    return len(basis)


def parity_terms(product):
    left, right = product
    result = set()
    for i in range(left.bit_length()):
        if left >> i & 1:
            for j in range(right.bit_length()):
                if right >> j & 1:
                    monomial = (1 << i) | (1 << j)
                    if monomial in result:
                        result.remove(monomial)
                    else:
                        result.add(monomial)
    return result


def xor_products(products):
    total = set()
    for product in products:
        total.symmetric_difference_update(parity_terms(product))
    return total


def substitute(form, images):
    result = 0
    for i, image in enumerate(images):
        if form >> i & 1:
            result ^= image
    return result


def expand(fan):
    """Old temporary a,b become a+T, X; append actual leaf a(X+b)."""
    n = 2 * len(fan)
    x, t = 1 << n, 1 << (n + 1)
    images = [1 ^ t, x] + [1 << i for i in range(2, n)]
    return [(substitute(a, images), substitute(b, images)) for a, b in fan] + [(1, x ^ 2)]


def main():
    rng = random.Random(20261205)
    fan = [(1, 2)]
    stages = []
    embedded_checks = 0
    for m in range(1, 9):
        n = 2 * m
        products = [(1, 2)] + [(1 << i, 1 << (i + 1)) for i in range(2, n, 2)]
        assert xor_products(fan) == xor_products(products)
        partner_sum = 0
        for _, b in fan:
            partner_sum ^= b
        assert partner_sum == 2
        all_forms = [form for pair in fan for form in pair]
        assert rank(all_forms) == n
        first_support = 1 | sum(1 << i for i in range(3, n, 2))
        partner_support = 2 | sum(1 << i for i in range(2, n, 2))
        assert all((a & 1) and not (a & ~first_support) for a, _ in fan)
        assert all(not (b & ~partner_support) for _, b in fan)
        partners = [b for _, b in fan]
        expected_partners = [2] + [1 << i for i in range(2, n, 2)]
        assert rank(partners) == m
        assert rank(partners + expected_partners) == m

        for old_dim in (2, 4, 6, 8, 10, 12, 14):
            old_mask = (1 << old_dim) - 1
            c = 1 << old_dim
            d = 1 << (old_dim + 1)
            for _ in range(16):
                old_partner = rng.randrange(1, 1 << old_dim)
                for uses_c in (False, True):
                    partner = old_partner ^ (c if uses_c else 0)
                    images = [d, partner] + [1 << (old_dim + i) for i in range(2, n)]
                    mapped = [(substitute(a, images), substitute(b, images)) for a, b in fan]
                    quotient_pairs = [(a & ~old_mask, b & ~old_mask) for a, b in mapped]
                    quotient_forms = [form for pair in quotient_pairs for form in pair]
                    assert rank(quotient_forms) == n - (not uses_c)
                    if uses_c:
                        # Every pair is fresh in every possible ordering.
                        assert rank(quotient_forms) == len(quotient_forms)
                    else:
                        # Any last choice leaves m-1 full independent pairs;
                        # the unique remaining relation uses every b_j.
                        assert rank(quotient_forms + [c]) == n
                        for omitted in range(m):
                            rows = [form for j, pair in enumerate(quotient_pairs)
                                    if j != omitted for form in pair]
                            assert rank(rows) == n - 2
                    embedded_checks += 1
        stages.append({"fan_leaves": m, "raw_rank": n, "partner_rank": m,
                       "raw_product_identity": True,
                       "both_reordering_ranks": True})
        fan = expand(fan)

    result = {"status": "pass", "stages": stages,
              "embedded_old_coordinate_checks": embedded_checks,
              "scope": "raw fan coordinate invariant and both reorderings; not a Lean theorem"}
    path = Path(__file__).with_suffix(".json")
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
