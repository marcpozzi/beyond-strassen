"""Check the rank-count inequality for all six-input, three-gate promise pairs.

For Omega={x0*x1=0}, first gates have three orbits under invertible linear
promise symmetries. Every independent second generator class is enumerated.
If it is nonquadratic, a third gate can add a quadratic readout only when its
higher part is either zero or the second gate's higher part; the resulting
quadratic space is spanned by the first gate and that readout. If the second
generator is quadratic, only a quadratic third generator can enlarge the
quadratic space; every plane in the resulting three-dimensional space is
tested. Both second-gate coefficients in the final readout are included,
as required when operand constants are removed. All third operands may use
either earlier gate. Redundant gates only give circuits of smaller cost;
two-gate quadratic spaces are checked as part of the enumeration.

The tested inequality is the sum of the three minimum completed polar ranks
at most12, i.e. the sum of exact scalar promise complexities at most6. This
is NOT a proof of the eighteen-variable twelve-gate impossibility.
"""
from collections import deque
import hashlib
import json
from pathlib import Path
import subprocess

if not __debug__:
    raise RuntimeError('Assertions must remain enabled')

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'experiments/pair_promise13_structure_small_counterexample.cpp'

def parity(x):return x.bit_count()&1
POINTS=[x for x in range(64) if x&3!=3]
def truth(fn):return sum(int(fn(x))<<i for i,x in enumerate(POINTS))
LINEARS=[truth(lambda x,m=m:parity(x&m)) for m in range(64)]

def insert(p,z):
    while z:
        b=z.bit_length()-1
        if b in p:z^=p[b]
        else:p[b]=z;return

AFF={}
insert(AFF,(1<<48)-1)
for i in range(6):insert(AFF,LINEARS[1<<i])
def reduce(z):
    for b,p in sorted(AFF.items(),reverse=True):
        if z>>b&1:z^=p
    return z

def first_orbits():
    representatives={}
    for a in range(1,64):
        for b in range(a+1,64):
            z=reduce(LINEARS[a]&LINEARS[b])
            if z:representatives[z]=(a,b)
    assert len(representatives)==605
    columns=[]
    for i in range(2,6):
        for j in range(6):
            if i!=j:
                t=[1<<k for k in range(6)];t[j]^=1<<i;columns.append(t)
    columns.append([2,1,4,8,16,32])
    def pull(t,a):return sum(parity(c&a)<<i for i,c in enumerate(t))
    all_seen=set();sizes=[]
    for a,b in [(1,4),(3,4),(4,8)]:
        start=reduce(LINEARS[a]&LINEARS[b]);seen={start};queue=deque([start])
        while queue:
            z=queue.popleft();a,b=representatives[z]
            for t in columns:
                a1,b1=pull(t,a),pull(t,b)
                nxt=reduce(LINEARS[a1]&LINEARS[b1])
                if nxt not in seen:seen.add(nxt);queue.append(nxt)
        assert not(all_seen&seen);all_seen|=seen;sizes.append(len(seen))
    assert sizes==[30,15,560]
    assert all_seen==set(representatives)
    return sizes

def polar_rank(fn):
    rows=[]
    for i in range(6):
        rows.append(sum((fn((1<<i)^(1<<j))^fn(1<<i)^fn(1<<j)^fn(0))<<j for j in range(6)))
    piv={}
    for z in rows:insert(piv,z)
    return len(piv)

def control():
    # w=s*a, z=b*(w+c), h=(b+t)*(w+c+d); on st=0,
    # z+h=b*d+t*c+t*d. The two completion ranks are4 and6.
    def w(x):return (x&1)*((x>>2)&1)
    def q(x):
        s,t,a,b,c,d=[(x>>i)&1 for i in range(6)]
        return b*d ^ t*c ^ t*d
    def st(x):return (x&1)*((x>>1)&1)
    for x in POINTS:
        s,t,a,b,c,d=[(x>>i)&1 for i in range(6)]
        z=b*(w(x)^c);h=(b^t)*(w(x)^c^d)
        assert z^h==q(x)
    ranks=[]
    for first in (False,True):
        ranks.append(min(polar_rank(lambda x,c=c:q(x)^(w(x) if first else 0)^(st(x) if c else 0))
                         for c in (False,True)))
    assert ranks==[4,6]
    return {'assignments':48,'completion_ranks':ranks,'gate_count':3,
            'scope':'nonlinear cancellation at equality, not a counterexample'}

def main():
    orbits=first_orbits();positive=control()
    files=(SOURCE,Path(__file__).resolve())
    hashes={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    binary='/private/tmp/pair-promise-small-counterexample'
    subprocess.run(['c++','-O3','-std=c++17',str(SOURCE),'-o',binary],check=True)
    output=subprocess.check_output([binary],text=True)
    rows=[json.loads(line) for line in output.splitlines()]
    assert len(rows)==3 and all(not r['found'] for r in rows)
    assert [r['orbit'] for r in rows]==[0,1,2]
    assert hashes=={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    result={'scope':'quadratic pairs on six inputs with one zero-product promise and at most three unrestricted gates',
            'proves_promise13':False,'lean_proof':False,'first_gate_orbit_sizes':orbits,
            'results':rows,'positive_control':positive,
            'source_sha256':hashes}
    out=Path(__file__).with_name('pair_promise13_structure_small_results.json')
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
