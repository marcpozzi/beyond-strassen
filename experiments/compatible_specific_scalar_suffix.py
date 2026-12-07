"""Exact quadratic-coset correlation certificate for the fixed8prefix.

Each of512 completions includes an explicit invertible5x5 bilinear minor
(equivalently a nonsingular10x10 principal polar minor). A6x6 minor is
also supplied whenever available. Every completion pair has ranks at least
5 and6 in some order, so every affine-shifted promised correlation is at
most1/32. The written suffix argument still needs its general phase lemma;
this script is an exact finite certificate, not an end-to-end Lean proof.
"""
from pathlib import Path
from fractions import Fraction
from collections import Counter
import hashlib
import json

if not __debug__:
    raise RuntimeError('Assertions are required')
ROOT = Path(__file__).resolve().parents[1]


def rank(rows):
    piv = {}
    for row in rows:
        while row:
            j = row.bit_length()-1
            if j in piv:
                row ^= piv[j]
            else:
                piv[j] = row
                break
    return len(piv)


def parity(x):
    return x.bit_count() & 1


def combine(coeff, rows):
    z = 0
    for i,row in enumerate(rows):
        if coeff >> i & 1:
            z ^= row
    return z


def qmatrix(mask):
    rows = [0]*9
    for r in range(3):
        for c in range(3):
            if mask >> (3*r+c) & 1:
                for t in range(3):
                    rows[3*r+t] ^= 1 << (3*t+c)
    return rows


def product_matrix(a,b):
    if a >> 9:
        a,b = b,a
    assert a < 512 and b & 511 == 0
    return [(a >> i & 1)*(b >> 9) for i in range(9)]


def invert(rows, n):
    work = [row | (1 << (n+i)) for i,row in enumerate(rows)]
    for j in range(n):
        pivot = next(i for i in range(j,n) if work[i] >> j & 1)
        work[j],work[pivot] = work[pivot],work[j]
        for i in range(n):
            if i != j and work[i] >> j & 1:
                work[i] ^= work[j]
    assert [v & ((1 << n)-1) for v in work] == [1 << i for i in range(n)]
    inverse = [v >> n for v in work]
    assert [combine(r,inverse) for r in rows] == [1 << i for i in range(n)]
    assert [combine(r,rows) for r in inverse] == [1 << i for i in range(n)]
    return inverse


def minor_certificate(rows, size):
    indices = []
    for i,row in enumerate(rows):
        if rank([rows[j] for j in indices]+[row]) > len(indices):
            indices.append(i)
        if len(indices) == size:
            break
    assert len(indices) == size
    work = [rows[i] for i in indices]
    cols = []
    for j in range(9):
        if len(cols) == size:
            break
        candidates = [i for i in range(len(cols),size) if work[i] >> j & 1]
        if not candidates:
            continue
        i = candidates[0]
        at = len(cols)
        work[at],work[i] = work[i],work[at]
        for i in range(size):
            if i != at and work[i] >> j & 1:
                work[i] ^= work[at]
        cols.append(j)
    assert len(cols) == size
    minor = [sum((rows[i] >> j & 1) << k for k,j in enumerate(cols)) for i in indices]
    inverse = invert(minor,size)
    polar = [r << size for r in minor]
    polar += [sum((minor[i] >> j & 1) << i for i in range(size)) for j in range(size)]
    ipolar = [sum((inverse[i] >> j & 1) << (size+i) for i in range(size)) for j in range(size)]
    ipolar += inverse
    assert [combine(r,ipolar) for r in polar] == [1 << i for i in range(2*size)]
    return {'A_indices':indices,'B_indices':cols,'bilinear_minor_rows':minor,
            'bilinear_inverse_rows':inverse,
            'principal_polar_indices':indices+[9+j for j in cols],
            'principal_polar_inverse_rows':ipolar}


def exact_rank_certificate(rows):
    selected = []
    for i,row in enumerate(rows):
        if rank([rows[j] for j in selected]+[row]) > len(selected):
            selected.append(i)
    base = [rows[i] for i in selected]
    combos = {combine(m,base):m for m in range(1 << len(base))}
    coeffs = [combos[row] for row in rows]
    assert all(combine(c,base) == row for c,row in zip(coeffs,rows))
    minor = minor_certificate(rows,len(base))
    return {'rank':len(base),'basis_row_indices':selected,'row_combination_masks':coeffs,
            'maximal_minor':minor}


def promised_zero_bias_numerator(rows, a, b):
    total = 0
    for x in range(512):
        bx = combine(x,rows)
        if parity(a & x) == 0:
            total += 512 if bx == 0 else 0
        else:
            total += 256 if bx in (0,b) else 0
    return total


def main():
    oldpath = ROOT/'certificates/pair-inequality-full-circuit14.json'
    old = json.loads(oldpath.read_text())
    promise = old['gates'][0]
    indices = [i for i in range(1,14) if old['outputs'][0] >> i & 1]
    assert indices == [1,2,3,8,9,10,11,12]
    pref = [product_matrix(*old['gates'][i]) for i in indices]
    pmat = product_matrix(*promise)
    target = qmatrix(174)
    entries = []
    distributions = Counter()
    pairs = Counter()
    correlations = []
    for mask in range(256):
        matrix = target[:]
        for i in range(8):
            if mask >> i & 1:
                matrix = [x^y for x,y in zip(matrix,pref[i])]
        rr = []
        for epsilon in range(2):
            rows = [x^(epsilon*y) for x,y in zip(matrix,pmat)]
            cert = exact_rank_certificate(rows)
            r = cert['rank']
            assert r >= 5
            rr.append(r)
            distributions[2*r] += 1
            entries.append({'prefix_mask':mask,'completion_bit':epsilon,'bilinear_rows':rows,
                            'rank_certificate':cert,'minor5':minor_certificate(rows,5),
                            'minor6':minor_certificate(rows,6) if r >= 6 else None})
        assert max(rr) >= 6
        pairs[tuple(rr)] += 1
        # Both completions are homogeneous bilinear, so zero frequency
        # simultaneously attains their largest positive Walsh coefficient.
        corr = Fraction(2,3)*(Fraction(1,1 << rr[0])+Fraction(1,1 << rr[1]))
        numerator = promised_zero_bias_numerator(matrix,promise[0],promise[1] >> 9)
        assert Fraction(numerator,196608) == corr
        correlations.append(corr)
    maximum = max(correlations)
    assert maximum == Fraction(1,32)
    result = {
        'scope':'Exact fixed8prefix quadratic-coset ranks and all-affine-shift correlation bound',
        'end_to_end_lean_proof':False,
        'prefix_indices':indices,'prefix_gate_operands':[old['gates'][i] for i in indices],
        'promise_operands':promise,'target_mask':174,'domain_size':196608,
        'completion_count':len(entries),'minimum_polar_rank':min(distributions),
        'polar_rank_distribution':dict(sorted(distributions.items())),
        'bilinear_rank_pair_distribution':{'%s,%s'%pair:count for pair,count in sorted(pairs.items())},
        'maximum_absolute_promised_correlation_over_all_affine_shifts':'1/32',
        'maximum_correlation_numerator':6144,
        'maximizing_prefix_masks':[i for i,c in enumerate(correlations) if c == maximum],
        'four_gate_phase_l1_upper':16,
        'four_gate_correlation_upper':'1/2',
        'entries':entries,
        'source_sha256':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                         for p in [Path(__file__),oldpath,
                                   ROOT/'experiments/compatible_specific_scalar_suffix.txt']}}
    path = ROOT/'certificates/compatible-specific-scalar-suffix.json'
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ['entries','source_sha256']},indent=2))


if __name__ == '__main__':
    main()
