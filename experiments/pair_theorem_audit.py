"""Finite audit of the simultaneous-support step in a quadratic-pair proof.

This does not refute unrestricted two-output quadraticization. It gives a
six-variable counterexample to the claimed private-direction construction,
and to the floor(3n/4) one-level upper bound as rendered in the available OCR.
"""
from pathlib import Path
import hashlib,json

if not __debug__:
    raise RuntimeError('This audit requires assertions; do not use Python -O.')


def xor_sum(xs):
    ans=0
    for x in xs:ans^=x
    return ans


def bit(x,i):return (x>>i)&1

def f1(x):return (bit(x,0)&bit(x,3))^(bit(x,1)&bit(x,4))^(bit(x,2)&bit(x,5))
def f2(x):return (bit(x,0)&bit(x,5))^(bit(x,1)&bit(x,3))^(bit(x,1)&bit(x,5))^(bit(x,2)&bit(x,4))
def g(x):return bit(x,0)&bit(x,3)
def r1(x):return f1(x)^g(x)
def r2(x):return f2(x)^g(x)


def row_basis(rows):
    pivots={}
    for x in rows:
        for p in sorted(pivots,reverse=True):
            if x>>p&1:x^=pivots[p]
        if not x:continue
        p=x.bit_length()-1
        for q in pivots:
            if pivots[q]>>p&1:pivots[q]^=x
        pivots[p]=x
    return tuple(pivots[p] for p in sorted(pivots))


def span(rows):
    out={0}
    for row in rows:out|={row^x for x in list(out)}
    return out


def polar(fun):
    return [sum((fun((1<<i)^(1<<j))^fun(1<<i)^fun(1<<j)^fun(0))<<j for j in range(6)) for i in range(6)]


def check():
    functions=[f1,f2,lambda x:f1(x)^f2(x),g,r1,r2]
    names=['f1','f2','f1_plus_f2','g','r1','r2']
    ps={name:polar(fun) for name,fun in zip(names,functions)}
    ranks={name:len(row_basis(rows)) for name,rows in ps.items()}
    assert ranks=={'f1':6,'f2':6,'f1_plus_f2':6,'g':2,'r1':4,'r2':4}
    supports={name:span(rows) for name,rows in ps.items()}
    assert supports['g']&supports['r1']=={0}
    assert supports['g']&supports['r2']=={0}
    joint=span(ps['r1']+ps['r2'])
    assert len(joint)==64 and supports['g']<=joint
    # Five literal products attain the depth-one rank-weight lower bound.
    for x in range(64):
        products=[g(x),bit(x,1)&bit(x,4),bit(x,2)&bit(x,5),
                  (bit(x,0)^bit(x,1))&(bit(x,3)^bit(x,5)),bit(x,2)&bit(x,4)]
        assert f1(x)==xor_sum(products[i] for i in [0,1,2])
        assert f2(x)==xor_sum(products[i] for i in [0,3,4])
    # Full-rank quadratic f1 and f2 have no nonzero private input direction,
    # even if changing by a constant is permitted.
    direction_counts={}
    for name,fun in [('f1',f1),('f2',f2)]:
        nonconstant=[v for v in range(1,64) if {fun(x^v)^fun(x) for x in range(64)}=={0,1}]
        assert len(nonconstant)==63
        direction_counts[name]=len(nonconstant)
    lower=(sum(ranks[name]//2 for name in ['f1','f2','f1_plus_f2'])+1)//2
    assert lower==5>3*6//4
    return dict(n=6,polar_rows=ps,polar_ranks=ranks,
                dual_domain_bases={name:row_basis(rows) for name,rows in ps.items()},
                shared_support_intersection_r1=sorted(supports['g']&supports['r1']),
                shared_support_intersection_r2=sorted(supports['g']&supports['r2']),
                joint_remainder_support_rank=len(row_basis(ps['r1']+ps['r2'])),
                shared_support_contained_in_joint_remainders=True,
                nonconstant_derivative_directions=direction_counts,
                one_level_pair_lower_bound=lower,one_level_pair_upper_bound=5,
                OCR_floor_3n_over_4=3*6//4,
                disputed_step='Disjointness of D(g) from each remainder separately does not imply disjointness from their joint span; no private input direction preserves either full-rank original output.',
                unrestricted_quadraticization_refuted=False,
                source_url='https://www.academia.edu/122036468/The_multiplicative_complexity_of_quadratic_boolean_forms',
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                lean_audit_source='lean/QuadraticPairLowerAudit.lean',
                lean_audit_sha256=hashlib.sha256((Path(__file__).resolve().parents[1]/'lean/QuadraticPairLowerAudit.lean').read_bytes()).hexdigest(),
                lean_audit_scope='n6 pencil nondegeneracy, five-product identity, polar kernel counts, exact polar support images, separate-vs-joint support counterexample, no nonzero private directions; not unrestricted pair complexity')

if __name__=='__main__':print(json.dumps(check(),indent=2))
