"""Independent small-dimensional audit of the two-source written proof.

This checks exact Boolean algebra and every relevant cubic promise plane
in six variables. It is not an enumeration of eighteen-variable circuits.
"""
from pathlib import Path
import hashlib
import itertools
import json

ROOT = Path(__file__).resolve().parents[1]
N = 6


def parity(x):
    return x.bit_count() & 1


def wedge_linear(poly, linear):
    result = set()
    for term in poly:
        for i in range(N):
            bit = 1 << i
            if linear & bit and not term & bit:
                if term | bit in result:
                    result.remove(term | bit)
                else:
                    result.add(term | bit)
    return result


def linear_span_rank(values):
    pivots = {}
    for value in values:
        while value:
            p = value.bit_length()-1
            if p in pivots:
                value ^= pivots[p]
            else:
                pivots[p] = value
                break
    return len(pivots)


def in_span(value, generators):
    pivots = {}
    for row in generators:
        while row:
            p = row.bit_length()-1
            if p in pivots:
                row ^= pivots[p]
            else:
                pivots[p] = row
                break
    while value:
        p = value.bit_length()-1
        if p not in pivots:
            return False
        value ^= pivots[p]
    return True


def main():
    gate_identities = 0
    for x,y,u,v,a,b,c,d in itertools.product(range(2), repeat=8):
        actual = (x ^ a*u ^ b*v) & (y ^ c*u ^ d*v)
        expanded = (x*y ^ u*(a*y ^ c*x ^ a*c)
                    ^ v*(b*y ^ d*x ^ b*d) ^ (a*d ^ b*c)*u*v)
        assert actual == expanded
        gate_identities += 1

    polynomials = set()
    zero_cases = 0
    for L in range(1 << N):
        for M in range(1 << N):
            cubic = wedge_linear({3}, L) ^ wedge_linear({12}, M)
            assert (not cubic) == (L & ~3 == 0 and M & ~12 == 0)
            if not cubic:
                zero_cases += 1
            polynomials.add(tuple(sorted(cubic)))
    plane_checks = slice_checks = 0
    support_histogram = {}
    for poly in polynomials:
        if not poly:
            continue
        ann = [linear for linear in range(1,1 << N)
               if not wedge_linear(poly, linear)]
        dim = linear_span_rank(ann)
        support_histogram[dim] = support_histogram.get(dim,0)+1
        if dim < 2:
            continue
        assert dim == 3
        assert linear_span_rank([a for a in ann if a < 16]) >= 2
        planes = {tuple(sorted((s,t,s^t))) for s in ann for t in ann if s != t}
        for plane in planes:
            plane_checks += 1
            ell = next((z for z in plane if z < 16), None)
            assert ell is not None
            s,t = plane[:2]
            for s0,t0 in itertools.product(range(2),repeat=2):
                level = s0 if ell == s else t0 if ell == t else 1 ^ s0 ^ t0
                left, right = ell & 3, ell & 12
                if not left:
                    left, lv, rv = 1,0,level
                elif not right:
                    right, lv, rv = 4,level,0
                else:
                    lv,rv = 0,level
                points = [z for z in range(1 << N)
                          if parity(left&z)==lv and parity(right&z)==rv]
                assert len(points)==1 << (N-2)
                assert all(not ((parity(s&z)^s0) & (parity(t&z)^t0)) for z in points)
                affine = [(1 << len(points))-1]
                affine += [sum(((z>>i)&1)<<j for j,z in enumerate(points)) for i in range(N)]
                for a0,b0,c0,d0 in itertools.product(range(2),repeat=4):
                    U=sum((((z&1)^a0)*(((z>>1)&1)^b0))<<j for j,z in enumerate(points))
                    V=sum(((((z>>2)&1)^c0)*(((z>>3)&1)^d0))<<j for j,z in enumerate(points))
                    assert in_span(U,affine) and in_span(V,affine)
                    slice_checks += 1
    quartic_ann = [a for a in range(1,1<<N) if not wedge_linear({15},a)]
    assert quartic_ann == list(range(1,16))
    out = dict(scope='Six-variable finite audit of exact two-source expansion, cubic support geometry, and affine slices; written general proof remains separate.',
               gate_boolean_identities=gate_identities,
               affine_linear_part_pairs=(1<<N)**2,
               zero_cubic_pairs=zero_cases,
               distinct_cubic_polynomials=len(polynomials),
               nonzero_cubic_annihilator_dimension_histogram=support_histogram,
               promise_planes_checked=plane_checks,
               affine_slice_checks_with_offsets=slice_checks,
               quartic_annihilator_is_source_support=True,
               universal_circuit_classification_proved=False,
               unconditional_matrix_lower18_proved=False,
               files={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                      for p in [Path(__file__),ROOT/'experiments/late_targets_two_sources.txt']})
    (ROOT/'experiments/late_targets_two_sources_check.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k not in ['scope','files']},indent=2))


if __name__ == '__main__':
    main()
