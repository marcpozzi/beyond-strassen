"""Exact checks supporting the limited interacting-circuit results.

The full-cube three-gate check is finite and computational, not Lean.
The two-bottom replacement failure is not a circuit lower-bound failure.
No pinned earlier source or receipt is modified.
"""
from collections import deque
import hashlib
import json
from pathlib import Path
import subprocess

if not __debug__:
    raise RuntimeError('Assertions are required')
ROOT=Path(__file__).resolve().parents[1]
CPP=ROOT/'experiments/pair_interacting_structure_full_three_gate.cpp'

class Basis:
    def __init__(self,rows=()):
        self.p={}
        for r in rows:self.add(r)
    def reduce(self,r):
        for i in sorted(self.p,reverse=True):
            if r>>i&1:r^=self.p[i]
        return r
    def add(self,r):
        r=self.reduce(r)
        if r:self.p[r.bit_length()-1]=r

def parity(x):return x.bit_count()&1
def truth(points,fn):return sum(int(fn(x))<<i for i,x in enumerate(points))

def two_bottom_obstruction():
    points=[x for x in range(16) if x&3!=3]
    x=[truth(points,lambda z,i=i:(z>>i)&1) for i in range(4)]
    s,t,a,b=x
    w=a&b;z=(s^a)&(s^t^b)
    f=s&(w^z);g=t&(w^z)
    assert f==s^(s&(a^b))
    assert g==t&a
    free=Basis([(1<<len(points))-1]+x+[w,z])
    accepted=[[],[]]
    for r in range(16):
        rt=truth(points,lambda value:parity(value&r))
        if not free.reduce(f^(s&rt)):accepted[0].append(r)
        if not free.reduce(g^(t&rt)):accepted[1].append(r)
    assert accepted==[[12,13,14,15],[4,5,6,7]]
    assert not(set(accepted[0])&set(accepted[1]))
    # Constants in d or e only change affine corrections; only r=d+e matters.
    for d in range(16):
        for e in range(16):
            assert not((d^e) in accepted[0] and (d^e) in accepted[1])
    return {'scope':'failure of simultaneous common-linear replacement only',
            'coordinates':['s','t','a','b'],'promise_points':len(points),
            'bottom_operand_masks':[[4,8],[5,11]],
            'output_corrections':['s*(w+z)','t*(w+z)'],
            'admissible_d_xor_e_for_first':accepted[0],
            'admissible_d_xor_e_for_second':accepted[1],
            'linear_replacement_pairs_excluded':256,
            'direct_affine_product_cost_for_the_two_corrections':2}

def rank_of(fn,n):
    rows=[]
    for i in range(n):
        rows.append(sum((fn((1<<i)^(1<<j))^fn(1<<i)^fn(1<<j)^fn(0))<<j for j in range(n)))
    return len(Basis(rows).p)

def divisor_obstruction():
    def functions(v):
        s,t,a,x,y,z=[(v>>i)&1 for i in range(6)]
        w=s*a;k=1^w;r=(s^1)*x^(a^1)*y^t*z
        return s,t,w,k,r
    for v in range(64):
        s,t,w,k,r=functions(v)
        if not s*t:
            assert not w*r
            assert r==k*r
    ranks=[]
    for add_k in (False,True):
        for add_st in (False,True):
            def q(v):
                s,t,w,k,r=functions(v)
                return r^(k if add_k else 0)^((s*t) if add_st else 0)
            ranks.append(rank_of(q,6))
    assert ranks==[6,6,6,6]
    return {'scope':'quadratic divisor/support obstruction, not a circuit witness',
            'coordinates':['s','t','a','x','y','z'],
            'w':'s*a','k':'1+w','R':'(s+1)*x+(a+1)*y+t*z',
            'completion_polar_ranks_for_R_and_R_plus_k':ranks}

def full_first_orbit():
    points=list(range(64));one=(1<<64)-1
    linear=[truth(points,lambda x,m=m:parity(x&m)) for m in range(64)]
    affine=Basis([one]+[linear[1<<i] for i in range(6)])
    products={}
    for a in range(1,64):
        for b in range(a+1,64):
            key=affine.reduce(linear[a]&linear[b])
            if key:products[key]=(a,b)
    assert len(products)==651
    generators=[]
    for i in range(6):
        for j in range(6):
            if i!=j:
                cols=[1<<k for k in range(6)];cols[j]^=1<<i;generators.append(cols)
    first=affine.reduce(linear[1]&linear[2]);seen={first};queue=deque([first])
    while queue:
        a,b=products[queue.popleft()]
        for cols in generators:
            aa=sum(parity(a&c)<<i for i,c in enumerate(cols))
            bb=sum(parity(b&c)<<i for i,c in enumerate(cols))
            nxt=affine.reduce(linear[aa]&linear[bb])
            if nxt not in seen:seen.add(nxt);queue.append(nxt)
    assert seen==set(products)
    return len(seen)

def main():
    orbit=full_first_orbit();two=two_bottom_obstruction();divisor=divisor_obstruction()
    hashes={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in (CPP,Path(__file__).resolve())}
    binary='/private/tmp/pair-interacting-full-three'
    subprocess.run(['c++','-O3','-std=c++17',str(CPP),'-o',binary],check=True)
    result=json.loads(subprocess.check_output([binary],text=True))
    assert not result['found'] and result['orbit']==0
    prior_path=ROOT/'experiments/pair_promise13_structure_small_results.json'
    prior=json.loads(prior_path.read_text())
    assert all(not row['found'] for row in prior['results'])
    for name,digest in prior['source_sha256'].items():
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest
    assert hashes=={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                    for p in (CPP,Path(__file__).resolve())}
    receipt={'scope':'at most three interacting gates; not twelve gates or promise13',
             'lean_proof':False,'full_cube_first_product_orbit':orbit,'full_cube_check':result,
             'previous_promise_receipt_sha256':hashlib.sha256(prior_path.read_bytes()).hexdigest(),
             'two_bottom_obstruction':two,'divisor_obstruction':divisor,'source_sha256':hashes}
    out=Path(__file__).with_name('pair_interacting_structure_results.json')
    out.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt,indent=2))

if __name__=='__main__':main()
