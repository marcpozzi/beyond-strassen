"""Finite algebra checks for the raw-span / operand-port reduction.

This verifies finite examples and exact target ranks, not all12gate circuits.
The general arguments and their scope are in compatible_specific_ports.txt.
"""
from pathlib import Path
import hashlib
import json
import random

if not __debug__:
    raise RuntimeError("Assertions are required")
ROOT = Path(__file__).resolve().parents[1]


def parity(x):
    return x.bit_count() & 1


def basis(rows):
    piv = {}
    for row in rows:
        while row:
            bit = row.bit_length()-1
            if bit in piv:
                row ^= piv[bit]
            else:
                piv[bit] = row
                break
    return list(piv.values())


def linear(mask, rows):
    z = 0
    for i, row in enumerate(rows):
        if mask >> i & 1:
            z ^= row
    return z


def evaluate(rows, x):
    return sum(parity(row & x) << i for i, row in enumerate(rows))


def products(t, k):
    return sum(((t >> (2*i)) & 1) * ((t >> (2*i+1)) & 1) << i
               for i in range(k))


def circuit(n, k, L, N, c, x):
    t = g = 0
    for i in range(k):
        pair = 0
        for j in range(2):
            port = 2*i+j
            assert N[port] < 1 << i
            b = parity(L[port] & x) ^ parity(N[port] & g) ^ (c >> port & 1)
            pair |= b << j
            t |= b << port
        g |= (pair == 3) << i
    return t, g


def port_check(n, k, L, N, c, ell, gamma, tau):
    m = 2*k
    assert len(basis(L)) == n
    representations = {}
    for r in range(1 << m):
        representations.setdefault(linear(r, L), r)
    J = [representations[1 << j] for j in range(n)]
    R = basis(r for r in range(1 << m) if linear(r, L) == 0)
    assert len(R) == m-n
    F = lambda t: t ^ evaluate(N, products(t, k)) ^ c
    assert len({F(t) for t in range(1 << m)}) == 1 << m
    Z = [t for t in range(1 << m) if evaluate(R, F(t)) == 0]
    assert len(Z) == 1 << n
    truth = []
    image = []
    for x in range(1 << n):
        t, g = circuit(n, k, L, N, c, x)
        assert F(t) == evaluate(L, x)
        assert evaluate(J, F(t)) == x
        image.append(t)
        truth.append(parity(ell & x) ^ parity(gamma & g) ^ tau)
    assert sorted(image) == Z
    for beta in range(1 << n):
        expected = sum(1-2*(truth[x] ^ parity(beta & x)) for x in range(1 << n))
        numerator = 0
        for lam in range(1 << len(R)):
            a = linear(beta ^ ell, J) ^ linear(lam, R)
            b = gamma ^ linear(a, N)
            term = 1-2*(tau ^ parity(a & c))
            for i in range(k):
                ap = a >> (2*i) & 3
                if b >> i & 1:
                    term *= -2 if ap == 3 else 2
                elif ap:
                    term = 0
                    break
                else:
                    term *= 4
            numerator += term
        assert numerator == expected * (1 << len(R))
    return 1 << n


def target_polar(mask):
    rows = [0]*18
    for r in range(3):
        for c in range(3):
            if mask >> (3*r+c) & 1:
                for t in range(3):
                    i, j = 3*r+t, 9+3*t+c
                    rows[i] ^= 1 << j
                    rows[j] ^= 1 << i
    return rows


def target_check():
    qs = [target_polar(m) for m in (123, 174, 213)]
    assert [len(basis(q)) for q in qs] == [18,18,18]
    old = json.loads((ROOT/'certificates/pair-promise13-restriction-orbits.json').read_text())
    cases = []
    for case in old['cases']:
        a, b = case['normal_pair']
        p = [((a >> i & 1)*b) ^ ((b >> i & 1)*a) for i in range(18)]
        profiles = []
        for e in range(2):
            for d in range(2):
                ranks = [len(basis([x ^ (bit*y) for x, y in zip(q, p)]))
                         for q, bit in zip(qs, (e,d,e^d))]
                assert 18 in ranks
                profiles.append(ranks)
        assert [[r//2 for r in rs] for rs in profiles] == case['coherent_completion_half_rank_profiles']
        cases.append({'normal_pair':[a,b], 'completed_rank_profiles':profiles})
    return cases


def walsh_table(values):
    a = [1-2*v for v in values]
    step = 1
    while step < len(a):
        for start in range(0, len(a), 2*step):
            for j in range(start, start+step):
                u, v = a[j], a[j+step]
                a[j], a[j+step] = u+v, u-v
        step *= 2
    return a


def no_relation_bent_check():
    n, k = 6, 3
    L = [1 << i for i in range(n)]
    cases = bent = 0
    for code in range(64):
        N = [0,0,code & 1,code >> 1 & 1,code >> 2 & 3,code >> 4 & 3]
        gs = [circuit(n, k, L, N, 0, x)[1] for x in range(64)]
        for gamma in range(8):
            values = [parity(gamma & g) for g in gs]
            is_bent = all(abs(v) == 8 for v in walsh_table(values))
            assert is_bent == (not any(N) and gamma == 7)
            cases += 1
            bent += is_bent
    # Existing promised optimal scalar has no raw relations, but feedback.
    L = [1,8,48,4,16,6]
    N = [0,0,1,0,1,0]
    assert len(basis(L)) == 6
    values = []
    for x in range(64):
        _, g = circuit(6, 3, L, N, 0, x)
        value = parity(g)
        q = ((x & 1)*((x >> 3) & 1)) ^ (((x >> 1) & 1)*((x >> 4) & 1)) ^ (((x >> 2) & 1)*((x >> 5) & 1))
        assert value == q ^ ((x & 1)*((x >> 1) & 1)*((x >> 3) & 1))
        values.append(value)
    assert not all(abs(v) == 8 for v in walsh_table(values))
    return {'six_input_cases':cases, 'bent_cases':bent,
            'promise_counterexample_raw_rank':6,
            'promise_counterexample_feedback_rows':N,
            'promise_counterexample_full_walsh_magnitudes':sorted({abs(v) for v in walsh_table(values)})}


def main():
    targets = target_check()
    rng = random.Random(20261205)
    tested = frequencies = 0
    for n,k in [(2,2),(3,2),(4,3),(5,3),(6,3),(6,4)]:
        for _ in range(8):
            while True:
                L = [rng.randrange(1 << n) for _ in range(2*k)]
                if len(basis(L)) == n:
                    break
            N = [rng.randrange(1 << i) for i in range(k) for _ in range(2)]
            frequencies += port_check(n,k,L,N,rng.randrange(1 << (2*k)),
                                      rng.randrange(1 << n),rng.randrange(1 << k),rng.randrange(2))
            tested += 1
    triples = [(c0,c1,12-c0-c1) for c0 in range(13) for c1 in range(13-c0)
               if c1+2*(12-c0-c1) == 18]
    assert triples == [(0,6,6),(1,4,7),(2,2,8),(3,0,9)]
    result = {
        'scope':'Target raw-span necessity and exact operand-port algebra; no12gate exclusion',
        'abstract_translation_obstruction_lean_formalized':True,
        'raw_span_circuit_bridge_lean_formalized':False,
        'port_model_lean_formalized':False, 'promise_lower13_proved':False,
        'full_target_polar_ranks':[18,18,18], 'representatives':targets,
        'necessary_twelve_gate_raw_rank':18, 'necessary_raw_relation_dimension':6,
        'possible_increment_count_triples':triples,
        'finite_port_bijection_and_walsh_checks':tested,
        'walsh_frequencies_checked':frequencies,
        'no_relation_bent_check':no_relation_bent_check(),
        'source_sha256':{p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest()
                         for p in ['experiments/compatible_specific_ports.py',
                                   'experiments/compatible_specific_ports.txt',
                                   'lean/compatible_specific_translation.lean']}}
    path = ROOT/'certificates/compatible-specific-ports.json'
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ['representatives','source_sha256']},indent=2))


if __name__ == '__main__':
    main()
