"""Exact fourth-gate search after selected three-gate nonlinear prefixes.

This is not an exhaustive search over prefixes. Every fourth gate and every
quadratic output pair is covered for each listed prefix; circuit constants
are absorbed into the old free space. No lower bound for12 gates follows.
"""
import hashlib
import json
import random
from pathlib import Path
import time

ROOT = Path(__file__).resolve().parents[1]

def rank(rows):
    piv = {}
    for a in rows:
        while a:
            b = a.bit_length()-1
            if b in piv: a ^= piv[b]
            else: piv[b] = a; break
    return len(piv)

def tables(n):
    return [sum(((x>>i)&1)<<x for x in range(1<<n)) for i in range(n)]

def anf(f, xs, n):
    allbits=(1<<(1<<n))-1
    for i, x in enumerate(xs): f ^= (f & (allbits^x)) << (1<<i)
    return f

def span(xs):
    out=[0]
    for x in xs: out += [y^x for y in out]
    return out

def kernel(columns):
    piv={};out=[]
    for i,col in enumerate(columns):
        v=1<<i
        while col:
            j=col.bit_length()-1
            if j in piv: col^=piv[j][0];v^=piv[j][1]
            else:piv[j]=(col,v);break
        if not col:out.append(v)
    return out

def fixed_prefix(n,seed):
    x=tables(n);s,t,a,b,c,d=x[:6]
    w=s&a
    if seed==0:
        h=b&(w^c)
        z=(b^t)&(w^c^d)
    elif seed==1:
        h=(w^b^c)&d
        z=(w^b)&(t^d)
    elif seed==2:
        # Full-cube cancellation fan with two leaves.
        h=b&(w^c)
        z=(b^d)&(w^x[6])
    else:
        rng=random.Random(186417+seed)
        def linear():
            mask=rng.randrange(1,1<<n)
            return __import__('functools').reduce(int.__xor__,
                (z for i,z in enumerate(x) if mask>>i&1),0)
        w=linear()&linear()
        h=linear()&linear()
        # Two quadratic bottoms and a genuinely arbitrary feedback gate.
        left=linear();right=linear()
        for q in (w,h):
            if rng.randrange(2):left^=q
            if rng.randrange(2):right^=q
        z=left&right
    return x,[w,h,z]

def search(n,seed):
    started=time.time();x,gates=fixed_prefix(n,seed)
    keep=sum(1<<m for m in range(1<<n) if m&3!=3)
    low=sum(1<<m for m in range(1<<n) if m.bit_count()==2 and m!=3)
    quadplus=sum(1<<m for m in range(1<<n) if m.bit_count()<=2)
    high=keep & ~quadplus
    polys=[anf(g,x,n)&keep for g in gates]
    quad_coeffs=kernel([p&high for p in polys])
    old={}
    for c in span(quad_coeffs):
        p=0
        for i,pg in enumerate(polys):
            if c>>i&1:p^=pg
        old[p&low]=c
    # Keep every old high-direction once; dependencies are free old quadratics.
    h_indices=[];hpiv={}
    for i,p in enumerate(polys):
        z=p&high
        while z:
            j=z.bit_length()-1
            if j in hpiv:z^=hpiv[j]
            else:hpiv[j]=z;h_indices.append(i);break
    basis=x+gates;N=len(basis)
    products=[[anf(a&b,x,n)&keep for b in basis] for a in basis]
    cache={}
    def ranks(q):
        if q not in cache:
            rows=[0]*n
            for i in range(n):
                for j in range(i+1,n):
                    if q>>( (1<<i)|(1<<j))&1:
                        rows[i]^=1<<j;rows[j]^=1<<i
            r0=rank(rows);rows[0]^=2;rows[1]^=1
            cache[q]=(r0,rank(rows))
        return cache[q]
    def coherent(a,b):
        ar,br,cr=ranks(a),ranks(b),ranks(a^b)
        return min(ar[e]+br[f]+cr[e^f] for e in range(2) for f in range(2))
    # Build all A*generator columns by linearity in A.
    allcols=[[0]*N]
    for row in products:allcols += [[a^b for a,b in zip(v,row)] for v in allcols]
    seen=set();systems=returns=0;best=0;bestdata=None
    for a in range(1,1<<N):
        cols=allcols[a]
        extended=cols+[polys[i] for i in h_indices]
        ker=kernel([p&high for p in extended]);systems+=1
        # Eliminate kernel images that are already old/free to avoid useless
        # enumeration of multiple representations of the same quadratic.
        qpiv={};image=[]
        for c in ker:
            q=0
            for j,p in enumerate(extended):
                if c>>j&1:q^=p
            q &= low
            q=min(q^w for w in old)
            while q:
                j=q.bit_length()-1
                if j in qpiv:q^=qpiv[j][0];c^=qpiv[j][1]
                else:qpiv[j]=(q,c);image.append((q,c));break
        qs=[(0,0)]
        for q,c in image:qs += [(q^r,c^d) for r,d in qs]
        for q,c in qs[1:]:
            key=min(q^w for w in old)
            if key in seen:continue
            seen.add(key);returns+=1
            for r,rc in old.items():
                if not r:continue
                for off,oc in old.items():
                    value=coherent(r,q^off)
                    if value>best:
                        best=value;bestdata={'left_operand':a,'kernel_coefficient':c,
                            'first_output_quad':r,'second_output_quad':q^off}
                    if value>16:
                        return dict(found=True,n=n,seed=seed,rank_sum=value,witness=bestdata,
                                    old_quad_dimension=len(old).bit_length()-1,
                                    systems=systems,returns=returns,seconds=time.time()-started)
    return dict(found=False,n=n,seed=seed,best_coherent_rank_sum=best,
                old_quad_dimension=len(old).bit_length()-1,
                systems=systems,distinct_quadratic_returns=returns,
                rank_classes=len(cache),seconds=time.time()-started)

if __name__=='__main__':
    results=[]
    for n,seed in [(8,i) for i in range(27)]:
        result=search(n,seed);results.append(result);print(json.dumps(result),flush=True)
        if result['found']:break
    path=Path(__file__)
    receipt={'scope':'All fourth gates after three selected nonlinear prefixes; not all prefixes',
        'results':results,'proves_twelve_gate_impossibility':False,
        'source_sha256':{str(path.relative_to(ROOT)):hashlib.sha256(path.read_bytes()).hexdigest()}}
    (ROOT/'certificates/compatible-stress-four.json').write_text(json.dumps(receipt,indent=2)+'\n')
