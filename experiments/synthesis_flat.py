"""Exact zero-depth-feedback six-gate synthesis on seven-variable restrictions.
Represent the degree-two coefficients by 21 bits, dropping affine terms only
in this flat model. A first-layer product has coefficients u wedge v.
"""
from itertools import combinations
from pathlib import Path
import json, time
import argparse

def target(x):
    a,b,c,d,e,f,g,h = [(x >> i) & 1 for i in range(8)]
    return (a*e^b*g) | ((a*f^b*h)<<1) | ((c*e^d*g)<<2) | ((c*f^d*h)<<3)

def reduce(v,B):
    for k,b in sorted(B.items(),reverse=True):
        if v>>k&1:v^=b
    return v

def solve(normal):
    pivot=normal.bit_length()-1
    def full(x):
        z=(x&((1<<pivot)-1))|((x>>pivot)<<(pivot+1))
        return z|(((z&normal).bit_count()%2)<<pivot)
    pairs=list(combinations(range(7),2))
    quad=[sum((((target(full((1<<i)|(1<<j)))^target(full(1<<i))^target(full(1<<j)))>>k)&1)<<b for b,(i,j) in enumerate(pairs)) for k in range(4)]
    D={}
    for z in quad:
        r=reduce(z,D)
        assert r
        D[r.bit_length()-1]=r
    groups={}
    for u in range(1,128):
        for v in range(u+1,128):
            if v>(u^v):continue
            z=sum((((u>>i&1)*(v>>j&1))^((u>>j&1)*(v>>i&1)))<<b for b,(i,j) in enumerate(pairs))
            groups.setdefault(reduce(z,D),[]).append((z,u,v))
    base=groups.pop(0,[])
    def check(terms):
        basis={};gates=[];rows=[]
        for z,u,v in terms:
            rem=reduce(z,basis)
            if rem:
                basis[rem.bit_length()-1]=rem;gates.append([u,v]);rows.append(z)
        if any(reduce(z,basis) for z in quad):return None
        if len(rows)>6:raise ValueError('bad dimension')
        output_masks=[]
        for k,z in enumerate(quad):
            def combine(m):
                res=0
                for i,r in enumerate(rows):
                    if m>>i&1:res^=r
                return res
            mask=next(i for i in range(1<<len(rows)) if combine(i)==z)
            def gates_output(x):
                sig=sum((((u&x).bit_count()*(v&x).bit_count())%2)<<i for i,(u,v) in enumerate(gates))
                return ((sig&mask).bit_count()%2)
            affine=sum((((target(full(1<<j))>>k)&1)^gates_output(1<<j))<<j for j in range(7))
            for x in range(128):
                assert gates_output(x)^((x&affine).bit_count()%2)==target(full(x))>>k&1
            output_masks.append([mask,affine])
        return dict(gates=gates,output_masks=output_masks)
    # span of product cosets has rank <= 2; choose two present independent
    # representatives, or one if the rank is 1. Count each plane only once.
    all_keys=sorted(groups)
    for a in all_keys:
        if len(groups[a])+len(base)>=4:
            r=check(base+groups[a])
            if r:return r
    tested=0
    for ai,a in enumerate(all_keys):
        for b in all_keys[ai+1:]:
            c=a^b
            if c<b and c in groups:continue
            t=len(base)+len(groups[a])+len(groups[b])+len(groups.get(c,()))
            if t<6:continue
            tested+=1
            r=check(base+groups[a]+groups[b]+groups.get(c,[]))
            if r:return r
    return {"verdict":"no flat six-AND circuit","tested_after_count_filter":tested}

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--all",action="store_true")
    args=parser.parse_args()
    t=time.perf_counter()
    result={n:solve(n) for n in (range(1,256) if args.all else [1,6,17,18,22,102])}
    result['elapsed_seconds']=time.perf_counter()-t
    print(json.dumps(result,indent=2))
