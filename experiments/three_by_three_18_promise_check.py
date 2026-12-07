"""Independent ANF audit of the quadratic union-promise lemma, not an 18 proof.

Unlike promise_rank.cpp (truth tables), this uses squarefree Boolean ANFs,
with x0*x1=0, and enumerates every two-AND scalar circuit modulo affine terms.
"""
import argparse
import hashlib
import json
import time
from pathlib import Path


def gf_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            p = row.bit_length() - 1
            if p in pivots:
                row ^= pivots[p]
            else:
                pivots[p] = row
                break
    return len(pivots)


def audit(n):
    start = time.monotonic()
    quad_terms = [(i,j) for i in range(n) for j in range(i+1,n) if (i,j)!=(0,1)]
    affine_positions = 1 | sum(1 << (1 << i) for i in range(n))
    def product(f,g):
        result = 0
        while f:
            bit=f & -f; a=bit.bit_length()-1; f^=bit; gg=g
            while gg:
                bit=gg & -gg; b=bit.bit_length()-1; gg^=bit
                m=a|b
                if m&3 != 3: result ^= 1 << m
        return result
    def normal(f): return f & ~affine_positions
    linear=[sum(1 << (1 << i) for i in range(n) if m>>i&1) for m in range(1<<n)]
    lp=[[normal(product(a,b)) for b in linear] for a in linear]
    first=sorted(set(v for row in lp for v in row)-{0})
    qrank={}
    for mask in range(1<<len(quad_terms)):
        f=0; rows=[0]*n
        for pos,(i,j) in enumerate(quad_terms):
            if mask>>pos&1:
                f ^= 1 << ((1<<i)|(1<<j)); rows[i]^=1<<j; rows[j]^=1<<i
        r=gf_rank(rows); rows[0]^=2; rows[1]^=1
        qrank[f]=min(r,gf_rank(rows))
    reached=set(); plane_count=quadratic_readouts=nonlinear_readouts=0
    lowmask=(1<<n)-1
    for g in first:
        gp=[normal(product(g,f)) for f in linear]
        for u in range(1,1<<(n+1)):
            for v in range(1,u):
                if not v < (u^v) < u: continue
                plane_count+=1
                a,b=u&lowmask,v&lowmask
                h=lp[a][b]
                if u>>n: h ^= gp[b]
                if v>>n: h ^= gp[a]
                if (u&v)>>n: h ^= g  # g^2=g in the Boolean ring
                for out in (h,h^g):
                    if out not in qrank: continue
                    quadratic_readouts+=1
                    nonlinear_readouts+=bool((u|v)>>n)
                    reached.add(out)
                    assert qrank[out]<=4, (n,g,u,v,out,qrank[out])
    expected={f for f,r in qrank.items() if r<=4}
    assert reached==expected
    return dict(n=n,promise_points=3*(1<<(n-2)),first_gate_classes=len(first),
        second_operand_planes=plane_count,quadratic_readouts=quadratic_readouts,
        nonlinear_reuse_readouts=nonlinear_readouts,quadratic_classes=len(qrank),
        rank6_classes=sum(r==6 for r in qrank.values()),reached_classes=len(reached),
        rank_invariant_counterexamples=0,seconds=time.monotonic()-start)


def matrix_receipt():
    def mm(a,b):
        return sum((sum(((a>>(3*i+k))&1)*((b>>(3*k+j))&1) for k in range(3))%2)<<(3*i+j) for i in range(3) for j in range(3))
    triple=[85,179,489]; inverses=[340,421,241]
    for m,inv in zip(triple,inverses):
        assert (m&273).bit_count()%2==0
        assert mm(m,inv)==273 and mm(inv,m)==273
    assert inverses[0]^inverses[1]^inverses[2]==0
    def q(mask,x):
        return sum(((mask>>(3*i+j))&1)*((x>>(3*i+k))&1)*((x>>(9+3*k+j))&1)
            for i in range(3) for j in range(3) for k in range(3))%2
    def inverse(rows):
        rows=[row | (1<<(18+i)) for i,row in enumerate(rows)]
        for p in range(18):
            j=next(j for j in range(p,18) if rows[j]>>p&1)
            rows[p],rows[j]=rows[j],rows[p]
            for i in range(18):
                if i!=p and rows[i]>>p&1: rows[i]^=rows[p]
        assert all((row&((1<<18)-1))==(1<<i) for i,row in enumerate(rows))
        return [row>>18 for row in rows]
    polar_inverses=[]
    for m in triple:
        rows=[sum((q(m,(1<<i)^(1<<j))^q(m,1<<i)^q(m,1<<j))<<j
            for j in range(18)) for i in range(18)]
        assert gf_rank(rows)==18
        polar_inverses.append(inverse(rows))
    assert all(a^b^c==0 for a,b,c in zip(*polar_inverses))
    return dict(traceless_masks=triple,inverses=inverses,inverse_xor=0,
        full_polar_ranks=[18,18,18],full_polar_inverse_xor_zero=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without Python -O: assertions check the result.')
    parser=argparse.ArgumentParser()
    parser.add_argument('--n',type=int,default=6,choices=[3,4,5,6])
    parser.add_argument('--out',type=Path)
    args=parser.parse_args()
    result=dict(scope='Independent ANF enumeration of two-AND scalar circuits on x0*x1=0; no 18-gate lower-bound claim.',
        audit=audit(args.n),trace_projection=matrix_receipt())
    result['lean_formalized']=False
    result['unrestricted_lower18_proved']=False
    result['source_sha256']={name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
        for name in ['three_by_three_18_promise_check.py','three_by_three_18_promise_rank.cpp']}
    text=json.dumps(result,indent=2)+'\n'
    print(text,end='')
    if args.out: args.out.write_text(text)
