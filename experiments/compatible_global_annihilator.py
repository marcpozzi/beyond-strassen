"""Exact linear-algebra audits of high-rank quadratic annihilator rigidity.

The general proof is written separately. These finite checks are not Lean.
"""
import hashlib
import json
from pathlib import Path
import random

ROOT = Path(__file__).resolve().parents[1]


def rank(rows):
    basis = {}
    for value in rows:
        while value:
            bit = value.bit_length()-1
            if bit in basis:
                value ^= basis[bit]
            else:
                basis[bit] = value
                break
    return len(basis)


def inputs(n):
    return [sum(((x >> i) & 1) << x for x in range(1 << n)) for i in range(n)]


def combine(rows, mask):
    answer = 0
    for i, row in enumerate(rows):
        if mask >> i & 1:
            answer ^= row
    return answer


def audit():
    rng = random.Random(61037)
    checks = []
    for n in range(6, 13):
        xs = inputs(n)
        one = (1 << (1 << n))-1
        monomials = [one] + xs + [xs[i] & xs[j] for i in range(n) for j in range(i)]
        for half_rank in range(3, n//2+1):
            canonical = 0
            for i in range(half_rank):
                canonical ^= xs[2*i] & xs[2*i+1]
            for trial in range(12):
                q = canonical ^ combine(xs, rng.randrange(1 << n))
                if rng.randrange(2):
                    q ^= one
                assert rank([q & m for m in monomials]) == len(monomials)-1
                if half_rank >= 4:
                    a = rng.randrange(1, 1 << n)
                    b = rng.randrange(1, 1 << n)
                    while a == b:
                        b = rng.randrange(1, 1 << n)
                    s = combine(xs, a) ^ (one if rng.randrange(2) else 0)
                    t = combine(xs, b) ^ (one if rng.randrange(2) else 0)
                    p = s & t
                    domain = one ^ p
                    assert rank([q & m & domain for m in monomials]) == len(monomials)-2
                    assert not (q & (one ^ q) & domain)
                    assert not (q & p & domain)
                    checks.append(dict(n=n, polar_rank=2*half_rank,
                                       promise_normals=[a,b], kernel_dimension=2))
    # Sharpness: rank six admits an additional quadratic annihilator.
    s,t,a,x,y,z = inputs(6)
    one = (1 << 64)-1
    p = s & t
    domain = one ^ p
    q = ((s ^ one) & x) ^ ((a ^ one) & y) ^ (t & z)
    w = s & a
    assert not (q & w & domain)
    assert w & domain
    assert (w ^ one ^ q) & domain
    at = lambda x: (q >> x) & 1
    rows = [sum((at((1<<i)^(1<<j)) ^ at(1<<i) ^ at(1<<j) ^ at(0)) << j
                for j in range(6)) for i in range(6)]
    assert rank(rows) == 6
    result = {
        'general_proof': 'experiments/compatible_global_annihilator.txt',
        'lean_formalized': False,
        'full_cube_threshold': 6,
        'one_product_promise_threshold': 8,
        'promise_threshold_sharp_rank6_counterexample': {
            'promise': 's*t=0', 'Q': '(s+1)*x+(a+1)*y+t*z', 'annihilator': 's*a',
            'polar_rank_Q': 6,
        },
        'promise_kernel_checks': checks,
        'promise_lower13_proved': False,
        'matrix_lower18_proved': False,
        'source_sha256': {str(Path(__file__).relative_to(ROOT)):
                          hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},
    }
    (ROOT/'experiments/compatible_global_annihilator_results.json').write_text(
        json.dumps(result, indent=2)+'\n')
    print(json.dumps({'promise_checks': len(checks), 'all_passed': True,
                      'sharp_rank6_counterexample_verified': True}))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must remain enabled.')
    audit()
