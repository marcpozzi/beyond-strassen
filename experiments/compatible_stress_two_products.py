"""Bounded stress test of two-product quadratic extraction on st=0.

For selected quadratic u,v,f, solve the exact linear constraints on quadratic
h making uv+fh quadratic. Enumerate all solutions when there are<=4096;
otherwise sample4096 kernel combinations. This is not a proof.
"""
from compatible_stress_four import tables,anf,rank,span,ROOT
import hashlib,json,random,time

def solve(columns,target):
    piv={};ker=[]
    for i,col in enumerate(columns):
        c=1<<i
        while col:
            b=col.bit_length()-1
            if b in piv:col^=piv[b][0];c^=piv[b][1]
            else:piv[b]=(col,c);break
        if not col:ker.append(c)
    coeff=0
    while target:
        b=target.bit_length()-1
        if b not in piv:return None
        target^=piv[b][0];coeff^=piv[b][1]
    return coeff,ker

def run(n=8,trials=240):
    started=time.time();rng=random.Random(127663);xs=tables(n);one=(1<<(1<<n))-1
    mons=[0]+[1<<i for i in range(n)]+[(1<<i)|(1<<j) for i in range(n) for j in range(i+1,n) if (i,j)!=(0,1)]
    truths=[one]+xs+[xs[i]&xs[j] for i in range(n) for j in range(i+1,n) if (i,j)!=(0,1)]
    keep=sum(1<<m for m in range(1<<n) if m&3!=3)
    low=sum(1<<m for m in mons if m.bit_count()==2)
    high=keep & ~sum(1<<m for m in mons)
    cache={};eligible=unsolvable=sampled=solvable=0;max_minrank=0
    def rk(q):
        if q not in cache:
            rows=[0]*n
            for i in range(n):
                for j in range(i+1,n):
                    if q>>((1<<i)|(1<<j))&1:rows[i]^=1<<j;rows[j]^=1<<i
            cache[q]=rank(rows)
        return cache[q]
    def linear(mask):
        z=one if mask>>n&1 else 0
        for i,x in enumerate(xs):
            if mask>>i&1:z^=x
        return z
    for trial in range(trials):
        raw=[rng.randrange(1,1<<n) for _ in range(4)]
        while rank(raw)<4:raw=[rng.randrange(1,1<<n) for _ in range(4)]
        a,b,c,d=[linear(m) for m in raw]
        offsets=[0 if rng.randrange(3)==0 else rng.randrange(1<<(n+1)) for _ in range(3)]
        if trial%3==0:u,v,f=a&b,c&d,a&c
        elif trial%3==1:u,v,f=(a&b)^(c&d),(a&c)^(b&d),(a&d)^(b&c)
        else:u,v,f=a&b,c&d,(a&b)^(c&d)
        u^=linear(offsets[0]);v^=linear(offsets[1]);f^=linear(offsets[2])
        U,V,F=[anf(z,xs,n)&low for z in (u,v,f)]
        uv=anf(u&v,xs,n)&keep
        fh=[anf(f&h,xs,n)&keep for h in truths]
        sol=solve([p&high for p in fh],uv&high)
        if sol is None:unsolvable+=1;continue
        solvable+=1;part,ker=sol
        if len(ker)<=12:choices=[part^k for k in span(ker)]
        else:
            sampled+=1;choices=[]
            for _ in range(4096):
                mask=rng.getrandbits(len(ker));q=part
                for i,k in enumerate(ker):
                    if mask>>i&1:q^=k
                choices.append(q)
        base=span([U,V,F,1<<3])
        for hmask in choices:
            Q=uv;H=0
            for i,m in enumerate(mons):
                if hmask>>i&1:Q^=fh[i];H^=1<<m
            assert not Q&high
            Q&=low;H&=low;eligible+=1
            best=8
            for corr in base:
                best=min(best,rk(Q^corr),rk(Q^corr^H))
                if best<=4:break
            max_minrank=max(max_minrank,best)
            if best>4:
                return {'found':True,'n':n,'trial':trial,'pattern_type':trial%3,
                    'raw_masks':raw,'affine_offsets':offsets,'h_coefficient_mask':hmask,
                    'monomial_basis':mons,'quadratic_anf':[U,V,F,H,Q],
                    'minimum_residual_rank':best,'eligible_solutions_checked':eligible,
                    'seconds':time.time()-started}
    return {'found':False,'n':n,'selected_triples':trials,'solvable_triples':solvable,
        'unsolvable_triples':unsolvable,'kernel_sampled_triples':sampled,
        'eligible_solutions_checked':eligible,'seconds':time.time()-started,
        'max_rank_of_a_found_two_product_residual':max_minrank}

if __name__=='__main__':
    result=run();print(json.dumps(result,indent=2))
    paths=['experiments/compatible_stress_two_products.py','experiments/compatible_stress_four.py']
    receipt={'scope':'Bounded selected-factor test; not exhaustive over all factor quadruples',
        'conjecture':'uv+fh quadratic implies rank<=4 modulo Aff+span(u,v,f,h) and the promise product',
        'result':result,'twelve_gate_bound_proved':False,
        'source_sha256':{p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths}}
    (ROOT/'certificates/compatible-stress-two-products.json').write_text(json.dumps(receipt,indent=2)+'\n')
