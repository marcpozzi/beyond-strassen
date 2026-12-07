"""Exact counterexample to the proposed surplus-one A/B normalization.

The counterexample is a nine-gate prefix for a nondegenerate quadratic on
16 variables. It refutes only the proposed normalization dichotomy, not
the requested two-output lower bound.
"""
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]


def rank(rows):
    bs = {}
    for row in rows:
        while row:
            p = row.bit_length() - 1
            if p in bs:
                row ^= bs[p]
            else:
                bs[p] = row
                break
    return len(bs)


def add(p, q):
    return p ^ q


def mul(p, q):
    result = set()
    for m in p:
        for n in q:
            k = m | n
            if k in result:
                result.remove(k)
            else:
                result.add(k)
    return result


def raw(mask, constant=0):
    return ({0} if constant else set()) | {1 << i for i in range(16) if mask >> i & 1}


def operand(raw_mask, paid_mask, constant, wires):
    out = raw(raw_mask, constant)
    for i, w in enumerate(wires):
        if paid_mask >> i & 1:
            out = add(out, w)
    return out


def polar_rank(p, n):
    rows = [0] * n
    for m in p:
        if m.bit_count() == 2:
            i = (m & -m).bit_length() - 1
            j = (m ^ (1 << i)).bit_length() - 1
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
    return rank(rows)


def restrict(p, u, c):
    pivot = u & -u
    rest = u ^ pivot
    out = set()
    for m in p:
        if not m & pivot:
            out ^= {m}
        else:
            m ^= pivot
            if c:
                out ^= {m}
            for i in range(16):
                if rest >> i & 1:
                    out ^= {m | (1 << i)}
    return out


def encode(p):
    return sum(1 << m for m in p if m.bit_count() > 1)


def check():
    # a,b,c,d are bits 0,1,2,3. Remaining pairs are disjoint.
    gates = [((2,0,0),(8,0,0)),
             ((4,0,0),(1,1,0)),
             ((6,0,0),(9,1,1))]
    gates += [((1 << i,0,0),(1 << (i+1),0,0)) for i in range(4,16,2)]
    wires = []
    for left,right in gates:
        wires.append(mul(operand(*left,wires),operand(*right,wires)))
    assert wires[0] == {10}
    assert wires[1] == {5,14}
    assert wires[2] == {5,14,3,12,2,4}
    target = {3,12} | {(1 << i) | (1 << (i+1)) for i in range(4,16,2)}
    decoder = wires[1] ^ wires[2] ^ {2,4}
    for w in wires[3:]:
        decoder ^= w
    assert decoder == target
    assert polar_rank(target,16) == 16
    assert len(wires) == 9
    assert rank([a[0] for gate in gates for a in gate]) == 16
    assert rank([encode(w) for w in wires]) == 9

    # Exhaust the complete final paid-signal span, modulo free affines.
    quad = []
    ranktwo = []
    for selector in range(1 << len(wires)):
        p = set()
        for i,w in enumerate(wires):
            if selector >> i & 1:
                p ^= w
        if all(m.bit_count() <= 2 for m in p):
            quad.append(encode(p))
            if polar_rank(p,16) == 2:
                ranktwo.append(encode(p))
    assert len(quad) == 256
    assert rank(quad) == 8
    assert len(ranktwo) == 7
    assert rank(ranktwo) == 7

    # To remove the cubic bcd by one affine restriction, its normal L must
    # lie in span(b,c,d). In the square-free graded algebra, L wedge bcd
    # vanishes precisely for those seven nonzero directions.
    cubic = 14
    normals = []
    for u in range(1, 1 << 16):
        exterior = {cubic | (1 << i) for i in range(16)
                    if u >> i & 1 and not cubic >> i & 1}
        if not exterior:
            normals.append(u)
    assert normals == [2,4,6,8,10,12,14]
    cuts = []
    for u in normals:
        for c in (0,1):
            restricted = [restrict(w,u,c) for w in wires]
            assert all(m.bit_count() <= 2 for p in restricted for m in p)
            nonlinear_dimension = rank([encode(p) for p in restricted])
            assert nonlinear_dimension >= 8
            cuts.append(dict(normal=u,constant=c,nonlinear_dimension=nonlinear_dimension))

    # Independent literal verification on every input, avoiding polynomial
    # multiplication and the symbolic decoder code above.
    for x in range(1 << 16):
        bits = [(x >> i) & 1 for i in range(16)]
        a,b,c,d = bits[:4]
        w = b & d
        h = c & (a ^ w)
        last = (b ^ c) & (a ^ d ^ w ^ 1)
        output = h ^ last ^ b ^ c
        wanted = (a & b) ^ (c & d)
        for i in range(4,16,2):
            product = bits[i] & bits[i+1]
            output ^= product
            wanted ^= product
        assert output == wanted

    result = dict(
        circuit=['w=b*d','h=c*(a+w)','l=(b+c)*(a+d+w+1)',
                 'six disjoint fresh products'],
        scalar_decoder='h+l+b+c+sum(six fresh products)',
        target='a*b+c*d+sum(six fresh products)',
        input_dimension=16,gate_count=9,target_polar_rank=16,
        full_paid_span_dimension_mod_affines=9,
        quadratic_subspace_dimension=8,
        independent_rank_two_quadratics=7,
        hyperplanes_making_all_wires_quadratic=cuts,
        minimum_restricted_paid_span_dimension=8,
        independently_checked_full_inputs=1 << 16,
        proposed_A_eight_raw_affine_products_then_one_arbitrary_refuted=True,
        proposed_B_hyperplane_seven_gate_preservation_refuted=True,
        matrix_lower18_refuted=False,
    )
    (ROOT/'experiments/gate_lowrank_formal_surplus_counterexample.json').write_text(
        json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    check()
