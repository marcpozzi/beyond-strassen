"""Separate coherent-completion check; leaves all earlier receipts unchanged.

The exhaustive search covers at most three unrestricted gates on six inputs.
The arbitrary-input reduction is written separately and is not Lean-formalized.
This does not exclude twelve-gate circuits on the eighteen-variable target.
"""
import hashlib
import json
from pathlib import Path
import subprocess

if not __debug__:
    raise RuntimeError('Assertions are required')
ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'experiments/pair_interacting_structure_coherent_three_gate.cpp'

def rank(fn):
    piv={}
    for i in range(6):
        row=sum((fn((1<<i)^(1<<j))^fn(1<<i)^fn(1<<j)^fn(0))<<j for j in range(6))
        while row:
            b=row.bit_length()-1
            if b in piv:row^=piv[b]
            else:piv[b]=row;break
    return len(piv)

def completion_table(f,g,p):
    rows=[]
    for a in range(2):
        for b in range(2):
            r=[rank(lambda x:f(x)^(a*p(x))),rank(lambda x:g(x)^(b*p(x))),
               rank(lambda x:f(x)^g(x)^((a^b)*p(x)))]
            rows.append({'bits':[a,b,a^b],'ranks':r,'rank_sum':sum(r)})
    independent=sum(min(rank(lambda x,h=h,c=c:h(x)^(c*p(x))) for c in range(2))
                    for h in (f,g,lambda x:f(x)^g(x)))
    return independent,rows

def controls():
    def f(x):return ((x>>0&1)*(x>>3&1))^((x>>1&1)*(x>>4&1))^((x>>2&1)*(x>>5&1))
    def g(x):return ((x>>0&1)*(x>>5&1))^((x>>1&1)*(x>>3&1))^((x>>1&1)*(x>>5&1))^((x>>2&1)*(x>>4&1))
    strict=None
    for vm in range(2,64):
        p=lambda x,vm=vm:(x&1)*((x&vm).bit_count()&1)
        independent,table=completion_table(f,g,p)
        coherent=min(r['rank_sum'] for r in table)
        if coherent>independent:
            strict={'second_promise_normal':vm,'independent_rank_sum':independent,
                    'coherent_rank_sum':coherent,'coherent_choices':table};break
    assert strict is not None and strict['independent_rank_sum']==12 and strict['coherent_rank_sum']==14
    def w(x):return (x&1)*(x>>2&1)
    def q(x):return ((x>>3&1)*(x>>5&1))^((x>>1&1)*(x>>4&1))^((x>>1&1)*(x>>5&1))
    p=lambda x:(x&1)*(x>>1&1)
    independent,table=completion_table(w,q,p)
    assert min(r['rank_sum'] for r in table)==12
    for x in range(64):
        if not p(x):
            s,t,a,b,c,d=[(x>>i)&1 for i in range(6)]
            assert (b*(w(x)^c))^((b^t)*(w(x)^c^d))==q(x)
    return {'strict_incoherence_control':strict,
            'three_gate_nonlinear_equality_control':{'rank_sum':12,'coherent_choices':table}}

def main():
    checked_controls=controls()
    files=(SOURCE,Path(__file__).resolve())
    hashes={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    binary='/private/tmp/pair-interacting-coherent-three'
    subprocess.run(['c++','-O3','-std=c++17',str(SOURCE),'-o',binary],check=True)
    rows=[json.loads(s) for s in subprocess.check_output([binary],text=True).splitlines()]
    assert len(rows)==3 and [r['orbit'] for r in rows]==[0,1,2]
    assert all(not r['found'] for r in rows)
    supporting={}
    for name in ('pair_promise13_structure_small_results.json','pair_interacting_structure_results.json'):
        p=ROOT/'experiments'/name;data=json.loads(p.read_text())
        for source,digest in data['source_sha256'].items():
            assert hashlib.sha256((ROOT/source).read_bytes()).hexdigest()==digest
        supporting[name]=hashlib.sha256(p.read_bytes()).hexdigest()
    assert hashes=={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    result={'scope':'coherent quadratic completion rank inequality for at most three unrestricted gates on six promised inputs',
            'coherent_inequality':'min_epsilon_eta (rank(f+epsilon*p)+rank(g+eta*p)+rank(f+g+(epsilon xor eta)*p)) <= 4*k',
            'proves_twelve_gate_impossibility':False,'lean_proof':False,'first_gate_orbit_sizes':[30,15,560],
            'results':rows,'controls':checked_controls,'supporting_receipt_sha256':supporting,'source_sha256':hashes}
    out=Path(__file__).with_name('pair_interacting_structure_coherent_results.json')
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ('scope','proves_twelve_gate_impossibility','lean_proof','results')},indent=2))

if __name__=='__main__':main()
