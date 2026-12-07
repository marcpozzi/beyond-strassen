"""Stress a stronger local extraction conjecture, separately from pair bounds.

For selected quadratic F, solve for EVERY quadratic G with FG quadratic on
st=0, then test whether FG modulo Aff+span(F,G) has a rank-two completion.
A failure refutes this local conjecture only, not the desired pair inequality.
"""
from compatible_stress_four import tables,anf,kernel,span,rank,ROOT
import hashlib
import json
import random
import time

def run(n=8):
    start=time.time();x=tables(n);one=(1<<(1<<n))-1
    mons=[0]+[1<<i for i in range(n)]+[(1<<i)|(1<<j) for i in range(n) for j in range(i+1,n) if (i,j)!=(0,1)]
    truths=[one]+x+[x[i]&x[j] for i in range(n) for j in range(i+1,n) if (i,j)!=(0,1)]
    keep=sum(1<<m for m in range(1<<n) if m&3!=3)
    low=sum(1<<m for m in mons if m.bit_count()==2)
    high=keep & ~sum(1<<m for m in mons)
    patterns=[[(0,2)],[(0,2),(1,2)],[(2,3)],[(0,2),(1,3)],
        [(0,2),(3,4)],[(2,3),(4,5)],[(0,2),(1,3),(4,5)],
        [(0,2),(3,4),(5,6)],[(2,3),(4,5),(6,7)],[(0,2),(1,3),(4,5),(6,7)]]
    inputs=[];rng=random.Random(12634)
    for pat in patterns:
        base=0
        for i,j in pat:base^=x[i]&x[j]
        for aff in [0,1,2,3,4,5,64,128,256,rng.randrange(512),rng.randrange(512)]:
            f=base
            for i in range(n):
                if aff>>i&1:f^=x[i]
            if aff>>n&1:f^=one
            inputs.append((pat,aff,f))
    cache={}
    def rk(q):
        if q not in cache:
            rows=[0]*n
            for i in range(n):
                for j in range(i+1,n):
                    if q>>((1<<i)|(1<<j))&1:rows[i]^=1<<j;rows[j]^=1<<i
            cache[q]=rank(rows)
        return cache[q]
    total=0;hist={}
    for pat,aff,f in inputs:
        F=anf(f,x,n)&low
        products=[anf(f&g,x,n)&keep for g in truths]
        ker=kernel([p&high for p in products]);hist[len(ker)]=hist.get(len(ker),0)+1
        for mask in span(ker):
            H=G=0
            for i,m in enumerate(mons):
                if mask>>i&1:H^=products[i];G^=1<<m
            H&=low;G&=low;total+=1
            best=min(rk(H^(e*F)^(d*G)^(c*(1<<3))) for e in range(2) for d in range(2) for c in range(2))
            if best>2:
                return {'found':True,'n':n,'F_pattern':pat,'F_affine_mask':aff,
                    'G_coefficient_mask':mask,'F_quadratic_anf':F,'G_quadratic_anf':G,
                    'H_quadratic_anf':H,'minimum_extraction_rank':best,
                    'tested_quadratic_G':total,'seconds':time.time()-start}
    return {'found':False,'n':n,'selected_F_count':len(inputs),'tested_quadratic_G':total,
        'kernel_dimension_histogram':hist,'seconds':time.time()-start}

if __name__=='__main__':
    result=run();print(json.dumps(result,indent=2))
    sources=['experiments/compatible_stress_quad_extraction.py','experiments/compatible_stress_four.py']
    receipt={'scope':'Selected quadratic first factors; exhaustive quadratic second factors for each',
        'local_conjecture':'FG quadratic implies FG+eF+dG has some rank<=2 quadratic completion',
        'result':result,'twelve_gate_bound_proved':False,
        'source_sha256':{s:hashlib.sha256((ROOT/s).read_bytes()).hexdigest() for s in sources}}
    (ROOT/'certificates/compatible-stress-quad-extraction.json').write_text(json.dumps(receipt,indent=2)+'\n')
