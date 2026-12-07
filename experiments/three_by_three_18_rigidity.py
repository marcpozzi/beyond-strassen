"""Check suffix rigidity for a hypothetical unrestricted 17-AND circuit.

This does not prove an unrestricted 18 lower bound.  It extracts independent
finite proofs for the needed output-space bounds, checks the matrix-space
classification, and checks the resulting depth-one coding obstruction.
"""
from collections import Counter, deque
from hashlib import sha256
import json
from math import comb
from pathlib import Path

from three_by_three_certificate import (
    canonical, elements, elimination_gain, hyperplanes, kernel, move_space,
    multiply, paths_to,
)

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'certificates/three-by-three-lower.json'
PROOF = ROOT / 'certificates/three-by-three-18-rigidity-proof.json'
REPORT = ROOT / 'certificates/three-by-three-18-rigidity.json'


def rank(m):
    return len(canonical((m >> (3*i)) & 7 for i in range(3)))


def perp(basis):
    return canonical(kernel(basis, 9))


def profile(basis):
    return dict(sorted(Counter(rank(m) for m in elements(basis)[1:]).items()))


def orbit(basis):
    seen, queue = {tuple(basis)}, deque([tuple(basis)])
    while queue:
        s = queue.popleft()
        for g in range(5):
            t = move_space(s, g)
            if t not in seen:
                seen.add(t)
                queue.append(t)
    return seen


def extensions(basis):
    present = set(elements(basis))
    return {canonical((*basis, m)) for m in range(512)
            if m not in present}


def check_quadratic_product_lemma(n):
    """Exhaustive sanity check of the separately proved weight lemma for n≤4."""
    universe = (1 << (1 << n))-1
    linear = [sum(((x >> i) & 1) << x for x in range(1 << n))
              for i in range(n)]
    affine = elements([universe, *linear])
    monomials = [universe, *linear]
    monomials += [linear[i] & linear[j] for i in range(n) for j in range(i)]
    quadratics = elements(monomials)
    qset = set(quadratics)
    products = {a & b for a in affine for b in affine}
    valid = exceptional = 0
    for a in quadratics:
        for b in quadratics:
            c = a & b
            if c not in qset:
                continue
            valid += 1
            if c in (0, a, b, universe ^ a ^ b):
                exceptional += 1
            else:
                assert c in products
                assert c.bit_count() * 4 == (1 << n)
    return dict(input_bits=n, quadratic_functions=len(quadratics),
                pairs_checked=len(quadratics)**2, quadratic_products=valid,
                empty_fiber_cases=exceptional)


def needed_roots(records):
    roots = []
    for i, r in enumerate(records):
        n = len(r['basis'])
        d = perp(r['basis'])
        es = elements(d)[1:]
        if n == 8:
            roots.append(i)
        elif n == 7 and any(rank(m) == 3 for m in es):
            roots.append(i)
        elif n == 6 and any(rank(a) == rank(b) == rank(a ^ b) == 3
                           for a in es for b in es if a < b):
            roots.append(i)
        elif n == 5 and any(all(rank(m) == 3 for m in elements(h)[1:])
                            for h in hyperplanes(d)):
            roots.append(i)
    return roots


def extract_proof(records, roots):
    """Extract only semantically justified steps, with explicit symmetry words."""
    needed, branches = set(), {}

    def visit(i):
        if i in needed:
            return
        needed.add(i)
        r = records[i]
        hs = list(hyperplanes(r['basis']))
        choices = (range(len(hs)) if r['choice'] == -1 else
                   [r['choice']-1] if r['choice'] else [])
        branches[i] = [(r['children'][j], hs[j]) for j in choices]
        for j, _ in branches[i]:
            visit(j)

    for i in roots:
        visit(i)
    requested = {}
    for bs in branches.values():
        for j, h in bs:
            requested.setdefault(j, set()).add(h)
    words = {}
    for j, targets in requested.items():
        words[j] = paths_to(tuple(records[j]['basis']), targets)
    order = sorted(needed, key=lambda i: (len(records[i]['basis']), i))
    indices = {old: new for new, old in enumerate(order)}
    cert = []
    for i in order:
        r = records[i]
        cert.append(dict(source_record=i, basis=r['basis'], bound=r['bound'],
                         rule='cut' if r['choice'] == -1 else
                              'eliminate' if r['choice'] else 'zero',
                         branches=[dict(child=indices[j], basis=h,
                                        word=words[j][h])
                                   for j, h in branches[i]]))
    data = dict(source_sha256=sha256(SOURCE.read_bytes()).hexdigest(),
                roots=[indices[i] for i in roots], records=cert)
    PROOF.write_text(json.dumps(data, indent=2)+'\n')
    return data


def verify_proof(data):
    """Direct polar-matrix checker; does not trust orbit labels or search bounds."""
    verified, edges = [], 0
    for i, r in enumerate(data['records']):
        s = tuple(r['basis'])
        assert s == canonical(s) and all(0 < x < 512 for x in s)
        assert isinstance(r['bound'], int) and r['bound'] >= 0
        hs, got = set(hyperplanes(s)), set()
        for edge in r['branches']:
            j, h = edge['child'], tuple(edge['basis'])
            assert 0 <= j < i and h in hs
            t, lower = verified[j]
            for g in edge['word']:
                assert 0 <= g < 5
                t = move_space(t, g)
            assert t == h
            got.add(h)
            edges += 1
            if r['rule'] == 'cut':
                assert r['bound'] <= lower + 1
            elif r['rule'] == 'eliminate':
                assert r['bound'] <= lower + elimination_gain(s, h)
            else:
                raise AssertionError('base node has a branch')
        if r['rule'] == 'zero':
            assert not s and r['bound'] == 0 and not r['branches']
        elif r['rule'] == 'cut':
            assert s and got == hs
        elif r['rule'] == 'eliminate':
            assert len(r['branches']) == 1
        else:
            raise AssertionError('unknown proof rule')
        verified.append((s, r['bound']))
    return {tuple(data['records'][i]['basis']): verified[i][1]
            for i in data['roots']}, edges


def main():
    if not __debug__:
        raise RuntimeError('Run without -O: proof assertions must remain enabled.')
    records = json.loads(SOURCE.read_text())['records']
    roots = needed_roots(records)
    digest = sha256(SOURCE.read_bytes()).hexdigest()
    data = json.loads(PROOF.read_text()) if PROOF.exists() else None
    if (data is None or data['source_sha256'] != digest or
            {data['records'][i]['source_record'] for i in data['roots']} != set(roots)):
        print('Extracting explicit finite proofs...', flush=True)
        data = extract_proof(records, roots)
    certified, edges = verify_proof(data)
    assert set(certified) == {tuple(records[i]['basis']) for i in roots}
    print(f'Checked {len(data["records"])} proof nodes and {edges} edges.', flush=True)

    # Normal coefficient matrices transform by the contragredient action on
    # output spaces.  It is the same full row/column/transpose group, so each
    # normal-space orbit preserves the certified complexity lower bound.
    maps = {1: {}, 2: {}, 3: {}, 4: {}}
    for i in roots:
        r = records[i]
        normal = perp(r['basis'])
        o = orbit(normal)
        assert len(o) == r['orbit_size']
        for d in o:
            assert d not in maps[len(normal)]
            maps[len(normal)][d] = certified[tuple(r['basis'])]
    assert len(maps[1]) == 511
    assert all(v >= 16 for v in maps[1].values())
    assert all(v >= 17 for d, v in maps[1].items() if rank(d[0]) < 3)
    assert sum(v == 16 for v in maps[1].values()) == 168
    assert all((v == 16) == (rank(d[0]) == 3) for d, v in maps[1].items())
    # These minima also exclude linearly dependent suffix readout matrices.
    assert maps[2] and all(v >= 15 for v in maps[2].values())
    assert maps[3] and all(v >= 14 for v in maps[3].values())
    assert maps[4] and all(v >= 13 for v in maps[4].values())

    # Every possible two-dimensional suffix code containing an invertible
    # matrix can be normalized to contain I.  There are exactly 255 extensions.
    identity = 273
    e2 = extensions((identity,))
    assert len(e2) == 255 and e2 <= maps[2].keys()
    good2 = {d for d in e2 if maps[2][d] <= 15}
    assert len(good2) == 24
    assert good2 == {d for d in e2 if all(rank(m) == 3 for m in elements(d)[1:])}
    all_good2 = {d for d, bound in maps[2].items() if bound <= 15}
    assert len(all_good2) == 1344 and orbit(next(iter(good2))) == all_good2

    # Normalize the surviving pencil to span(I,T), T^3=T+I.
    t = 172
    assert multiply(multiply(t, t), t) == t ^ identity
    pencil = canonical((identity, t))
    assert pencil in good2
    e3 = extensions(pencil)
    assert len(e3) == 127 and e3 <= maps[3].keys()
    good3 = {d for d in e3 if maps[3][d] <= 14}
    field = canonical((identity, t, multiply(t, t)))
    assert good3 == {field}
    assert all(rank(m) == 3 for m in elements(field)[1:])
    # The full surviving orbit is precisely the rank-metric field code.
    all_good3 = {d for d, bound in maps[3].items() if bound <= 14}
    assert len(all_good3) == 192 and orbit(field) == all_good3
    h = perp(field)
    assert profile(h) == {2: 49, 3: 14}
    assert all(multiply(a, b) in elements(field)
               for a in elements(field) for b in elements(field))

    # Fourth-last rigidity.  F is x↦x² in F8; F² is x↦x⁴.  The only
    # surviving cosets modulo the field are nonzero multiples of F or F².
    frobenius = 417
    frobenius2 = multiply(frobenius, frobenius)
    assert multiply(frobenius2, frobenius) == identity
    assert multiply(frobenius, t) == multiply(multiply(t, t), frobenius)
    e4 = extensions(field)
    assert len(e4) == 63 and e4 <= maps[4].keys()
    good4 = {d for d in e4 if maps[4][d] <= 13}
    pure_frobenius = {
        canonical((*field, multiply(a, f)))
        for a in elements(field)[1:] for f in (frobenius, frobenius2)}
    assert len(good4) == 14 and good4 == pure_frobenius
    assert all(maps[4][d] >= 14 for d in e4-good4)
    assert all(profile(d) == {2: 7, 3: 8} for d in good4)
    assert all(profile(d) == {1: 1, 2: 4, 3: 10} for d in e4-good4)
    four_space = canonical((*field, frobenius))
    all_good4 = {d for d, bound in maps[4].items() if bound <= 13}
    assert len(all_good4) == 2688 and orbit(four_space) == all_good4
    h5 = perp(four_space)
    assert profile(h5) == {2: 21, 3: 10}
    # A five-dimensional depth-one readout code has at most 2^4 appearances
    # of each gate across all its words.  Polar ranks demand more at k=13.
    required_weight = 21*6 + 10*9
    available_weight = 13*2**4
    assert required_weight == 216 and available_weight == 208
    assert required_weight > available_weight

    # Numerical sides of the two elementary Hamming-bound contradictions.
    radius3_ball = sum(comb(14, i) for i in range(4))
    assert 2**6 * radius3_ball > 2**14
    assert 2**5 * (1+8) > 2**8
    report = dict(
        unrestricted_18_proved=False,
        independent_finite_check=True,
        lean_formalized=False,
        proof_nodes=len(data['records']), proof_edges=edges,
        proof_sha256=sha256(PROOF.read_bytes()).hexdigest(),
        source_sha256=digest,
        last_gate_normal_rank_counts={'1':49, '2':294, '3':168},
        normalized_pencil_count=len(e2),
        normalized_pencil_lower_histogram=dict(Counter(maps[2][d] for d in e2)),
        surviving_pencils=len(good2), full_pencil_orbit=len(all_good2),
        normalized_three_space_count=len(e3),
        normalized_three_space_lower_histogram=dict(Counter(maps[3][d] for d in e3)),
        surviving_three_spaces=len(good3), full_three_space_orbit=len(all_good3),
        field_generator=t, field_normal_basis=field,
        six_output_basis=h, six_output_rank_distribution=profile(h),
        equivalent_source_record=495,
        source_normal_basis=perp(records[495]['basis']),
        source_six_output_basis=records[495]['basis'],
        normalized_four_space_count=len(e4),
        normalized_four_space_lower_histogram=dict(Counter(maps[4][d] for d in e4)),
        surviving_four_spaces=len(good4), full_four_space_orbit=len(all_good4),
        frobenius_matrix=frobenius, frobenius_squared_matrix=frobenius2,
        four_space_normal_basis=four_space,
        five_output_basis=h5, five_output_rank_distribution=profile(h5),
        equivalent_five_output_source_record=489,
        source_five_output_basis=records[489]['basis'],
        sufficient_unrestricted_target='five_output_lower_bound_14',
        depth_one_five_output_lower_bound=14,
        hypothetical_17_must_have_degree_ge_3_within_first_gates=13,
        five_output_weight_obstruction=dict(required=required_weight,
                                           available_at_13=available_weight),
        depth_one_six_output_lower_bound=15,
        depth_one_full_matrix_lower_bound=18,
        quadratic_intermediate_full_matrix_lower_bound=18,
        quadratic_product_lemma_checks=[check_quadratic_product_lemma(n)
                                       for n in range(1, 5)],
        coding_obstruction=dict(length=14, dimension=6, min_distance=6,
                                radius3_ball=radius3_ball,
                                residual_length=8, residual_dimension=5,
                                residual_min_distance=3),
    )
    REPORT.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
