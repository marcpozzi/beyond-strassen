"""Exact rank-two repairs for the nine recorded promise representatives.

This certifies reduced quadratic pencils, not an unrestricted circuit bound.
"""
from pathlib import Path
import json
from collections import Counter
from compatible_specific_ports import target_polar, basis, evaluate, linear, parity

ROOT=Path(__file__).resolve().parents[1]

def add(a,b): return [x^y for x,y in zip(a,b)]
def outer(u,v,n=18): return [((u>>i&1)*v)^((v>>i&1)*u) for i in range(n)]
def pairing(q,x,y): return parity(x & evaluate(q,y))
def kernel(rows,n):
    a=list(rows); piv=[]; k=0
    for c in range(n):
        hit=next((i for i in range(k,len(a)) if a[i]>>c&1),None)
        if hit is None: continue
        a[k],a[hit]=a[hit],a[k]
        for i in range(len(a)):
            if i!=k and a[i]>>c&1:a[i]^=a[k]
        piv.append(c);k+=1
    out=[]
    for f in range(n):
        if f in piv:continue
        x=1<<f
        for i,c in enumerate(piv):x|=(a[i]>>f&1)<<c
        assert evaluate(rows,x)==0
        out.append(x)
    return out

def invert(rows,n):
    a=[r|(1<<(n+i)) for i,r in enumerate(rows)]
    for c in range(n):
        j=next(i for i in range(c,n) if a[i]>>c&1)
        a[c],a[j]=a[j],a[c]
        for i in range(n):
            if i!=c and a[i]>>c&1:a[i]^=a[c]
    assert all(r&((1<<n)-1)==1<<i for i,r in enumerate(a))
    return [r>>n for r in a]

def mul(a,b):return [linear(r,b) for r in a]
def flatten(a,n):return sum(r<<(n*i) for i,r in enumerate(a))
def minpoly(a,n):
    p=[1<<i for i in range(n)];table={}
    for d in range(n+1):
        x=flatten(p,n);tag=1<<d
        while x:
            k=x.bit_length()-1
            if k not in table:table[k]=(x,tag);break
            xx,tt=table[k];x^=xx;tag^=tt
        if x==0:return tag
        p=mul(p,a)
    raise AssertionError('minimal polynomial missing')

def polynomial_matrix(poly,a,n):
    out=[0]*n;p=[1<<i for i in range(n)]
    while poly:
        if poly&1:out=add(out,p)
        p=mul(p,a);poly>>=1
    return out

def restrict(q,Z):return [sum(pairing(q,x,y)<<j for j,y in enumerate(Z)) for x in Z]

def main():
    qs=[target_polar(m) for m in (123,174,213)]
    old=json.loads((ROOT/'certificates/pair-promise13-restriction-orbits.json').read_text())
    cases=[];hist=Counter()
    for oi,case in enumerate(old['cases']):
        s,t=case['normal_pair'];p=outer(s,t)
        for fi,F in enumerate(qs):
            F0=add(F,p)
            if len(basis(F0))!=16:continue
            gi=(fi+1)%3;G=qs[gi];K=kernel(F0,18)
            assert len(K)==2 and pairing(p,*K)==1
            eps=1^pairing(G,*K)
            H=add(G,p) if eps else G
            assert pairing(H,*K)==1
            normals=[evaluate(H,x) for x in K]
            C=outer(*normals)
            assert all(evaluate(C,x)==evaluate(H,x) for x in K)
            G0=add(H,C)
            assert all(evaluate(G0,x)==0 for x in K)
            full=list(K);Z=[]
            for i in range(18):
                if len(basis(full+[1<<i]))>len(full):full.append(1<<i);Z.append(1<<i)
            assert len(Z)==16
            f,g=restrict(F0,Z),restrict(G0,Z)
            profile=[len(basis(f)),len(basis(g)),len(basis(add(f,g)))]
            assert sorted(profile) in ([14,16,16],[16,16,16])
            operator=mul(invert(f,16),g)
            mp=minpoly(operator,16)
            local_poly={44:4,39:5,49:7}[mp]
            invariant_dims=[len(kernel(polynomial_matrix(poly,operator,16),16))
                            for poly in (11,local_poly)]
            assert invariant_dims==[12,4]
            hist[(tuple(profile),mp)]+=1
            cases.append(dict(promise_orbit=oi,normal_pair=[s,t],first_target=(123,174,213)[fi],other_target=(123,174,213)[gi],K=K,other_completion=eps,last_product_normals=normals,quotient_basis=Z,first_polar=f,other_polar=g,rank_profile=profile,operator_minpoly_bits=mp,local_minpoly_bits=local_poly,F8_and_local_invariant_dimensions=invariant_dims))
    out=dict(scope='All recorded orbit representatives and all first pencil targets with rank-drop completion. Exact quotient algebra only; no gate-eleven exclusion.',cases=cases,histogram=[dict(ranks=list(key[0]),minimal_polynomial_bits=key[1],count=v) for key,v in sorted(hist.items())],unrestricted_lower12_proved=False)
    (ROOT/'certificates/first-target11-quotient.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'case_count':len(cases),'histogram':out['histogram'],'unrestricted_lower12_proved':False},indent=2))

if __name__=='__main__':main()
