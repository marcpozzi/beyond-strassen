"""Exact four-coordinate audit of the rank-preserving fan normal form.

This verifies the finite local algebra used in the written proof; it does not
certify arbitrary circuits or the still unfinished complete lower bound.
"""
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parents[1]
N=16;ALL=(1<<N)-1
X=[sum(((z>>i)&1)<<z for z in range(N)) for i in range(4)]

def lin(mask):
    return (X[0] if mask&1 else 0)^(X[1] if mask&2 else 0)^(X[2] if mask&4 else 0)

def anf(t):
    c=[t>>i&1 for i in range(N)]
    for b in range(4):
        for i in range(N):
            if i>>b&1:c[i]^=c[i^(1<<b)]
    return c

def degree(t):
    return max((m.bit_count() for m,c in enumerate(anf(t)) if c),default=0)

def rank(t):
    c=anf(t);rows=[sum((c[(1<<i)|(1<<j)] if i!=j else 0)<<j for j in range(4)) for i in range(4)]
    basis={}
    for v in rows:
        while v:
            j=v.bit_length()-1
            if j in basis:v^=basis[j]
            else:basis[j]=v;break
    return len(basis)

def run():
    promises={}
    for s in range(1,8):
        for t in range(1,8):
            if s==t:continue
            for a in range(2):
                for b in range(2):
                    p=(lin(s)^(ALL if a else 0))&(lin(t)^(ALL if b else 0))
                    promises.setdefault(p,(s,t,a,b))
    assert len(promises)==28
    C=(X[2]&X[3])^(X[0]&X[1]&X[2])
    cubic_cancel=0;preserving=0;witnesses=[]
    for p,(s,t,sa,ta) in promises.items():
        for hm in range(8):
            for hc in range(2):
                q=C^(p&(lin(hm)^(ALL if hc else 0)))
                if degree(q)>2:continue
                cubic_cancel+=1
                if rank(q)!=4 or rank(q^p)!=4:continue
                preserving+=1
                plane={0,s,t,s^t}
                assert 4 in plane
                ell=next(v for v in plane if v and v<4)
                const=next(e for e in range(2) if all(not(p>>z&1) for z in range(N) if ((z&ell).bit_count()&1)==e))
                domain=[z for z in range(N) if ((z&ell).bit_count()&1)==const]
                central=X[0]&X[1]
                assert any(all(((central^lin(m)^(ALL if c else 0))>>z&1)==0 for z in domain) for m in range(8) for c in range(2))
                witnesses.append(dict(p=p,q=q,normals=[s,t],offsets=[sa,ta],h=[hm,hc],slice=[ell,const]))
    assert cubic_cancel==224
    assert preserving==48
    result=dict(scope='Finite local fan-plane algebra only; whole-circuit reduction is a separate written proof',promise_indicators=28,cubic_cancellations=cubic_cancel,full_rank_preserving_cases=preserving,witnesses=witnesses,
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    (ROOT/'experiments/first_target_global_fan_plane_results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ['promise_indicators','cubic_cancellations','full_rank_preserving_cases']},indent=2))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    run()
