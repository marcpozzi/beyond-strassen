"""Check an active nonlinear counterexample to fixed-port one-step lifting.

Only the specified independent-port realizations and their three containing
hyperplanes are ruled out. This does not exhaust all equivalent circuits.
"""
from pathlib import Path
import json
from gate_lowrank_formal_surplus_counterexample import mul, restrict, polar_rank, encode, rank

ROOT = Path(__file__).resolve().parents[1]


def main():
    # Independent universal raw ports A,B,P,C,D,E,F,G, then ten fresh ports.
    A,B,P,C,D,E,F,G = [{1 << i} for i in range(8)]
    w = mul(A,B)
    relation_one = 5                 # P+A
    relation_two = 251               # G+A+B+C+D+E+F
    normals = [relation_one,relation_two,relation_one ^ relation_two]
    fresh = [{(1 << i) | (1 << (i+1))} for i in range(8,18,2)]
    cases = []
    for name,h in [('original',mul(P ^ w,C ^ w)),
                   ('one_operand_normalization',mul(P ^ w,C))]:
        u = mul(D ^ h,E ^ h)
        v = mul(F ^ h,G ^ h)
        output = w ^ u ^ v
        for product in fresh:
            output ^= product
        degrees = []
        for normal in normals:
            cut = restrict(output,normal,0)
            degree = max(m.bit_count() for m in cut)
            assert degree > 2
            degrees.append(degree)
        # Eliminate the lowest pivot in the first equation, then use its
        # XOR with the second equation so the second substitution is valid.
        quotient = restrict(restrict(output,relation_one,0),
                            relation_two ^ relation_one,0)
        assert max(m.bit_count() for m in quotient) == 2
        assert polar_rank(quotient,18) == 16
        cases.append(dict(realization=name,hyperplane_normals=normals,
                          restricted_degrees=degrees,quotient_polar_rank=16))

    # Actual six-coordinate circuit and its independent nonlinear classes.
    a,b,c,d,e,f = [{1 << i} for i in range(6)]
    w = mul(a,b)
    h = mul(a ^ w,c ^ w)
    u = mul(d ^ h,e ^ h)
    v = mul(f ^ h,a ^ b ^ c ^ d ^ e ^ f ^ h)
    target = mul(a,b) ^ mul(d,e) ^ mul(f,a ^ b ^ c ^ d ^ e ^ f)
    assert w ^ u ^ v == target
    assert h == {5,7}
    assert polar_rank(target,6) == 6
    wires = [w,h,u,v]
    quad = []
    ranktwo = []
    for selector in range(16):
        p = set()
        for i,wire in enumerate(wires):
            if selector >> i & 1:
                p ^= wire
        if all(m.bit_count() <= 2 for m in p):
            quad.append(encode(p))
            if polar_rank(p,6) == 2:
                ranktwo.append(encode(p))
    assert rank([encode(wire) for wire in wires]) == 4
    assert rank(quad) == 2
    assert rank(ranktwo) == 1

    # A separate, literal Boolean evaluation on the actual sixteen inputs.
    for x in range(1 << 16):
        bits = [(x >> i) & 1 for i in range(16)]
        a,b,c,d,e,f = bits[:6]
        w = a & b
        h = (a ^ w) & (c ^ w)
        assert h == (c & (a ^ w))
        u = (d ^ h) & (e ^ h)
        v = (f ^ h) & (a ^ b ^ c ^ d ^ e ^ f ^ h)
        output = w ^ u ^ v
        wanted = (a & b) ^ (d & e) ^ (f & (a ^ b ^ c ^ d ^ e ^ f))
        for i in range(6,16,2):
            product = bits[i] & bits[i+1]
            output ^= product
            wanted ^= product
        assert output == wanted

    result = dict(
        actual_four_gate_core=['w=AB','h=(A+w)(C+w)=AC(1+B)',
                              'u=(D+h)(E+h)',
                              'v=(F+h)(A+B+C+D+E+F+h)'],
        actual_target='w+u+v=AB+DE+F(A+B+C+D+E+F)',
        core_wire_degrees=[2,3,4,4],core_quadratic_space_dimension=2,
        core_rank_two_generator_dimension=1,
        full_extension='append five disjoint fresh products',
        full_input_dimension=16,full_gate_count=9,full_target_polar_rank=16,
        fixed_lift_cases=cases,independent_full_inputs_checked=65536,
        all_equivalent_representations_excluded=False,
        universal_rank16_case_excluded=False,matrix_lower18_refuted=False)
    (ROOT/'experiments/gate_lowrank_formal_active_lift.json').write_text(
        json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
