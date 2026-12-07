"""Reproduce the joint max-Walsh experiments and an independent local barrier.

The global product inequality remains a conjecture. The two canonical-prefix
enumerations are exhaustive only for their stated special circuit classes.
"""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from math import prod
from pathlib import Path
import random
import subprocess

ROOT = Path(__file__).resolve().parents[1]
RANDOM_CASES = [(6,3,300000,31,1000,0), (6,4,300000,37,1000,0),
                (8,5,100000,43,1000,0), (8,4,100000,47,1000,0),
                (10,6,10000,53,1000,0), (10,7,10000,59,1000,0),
                (10,6,10000,61,1000,5), (10,7,30000,67,1000,5)]


def walsh(values):
    a = [1-2*b for b in values]
    stride = 1
    while stride < len(a):
        for base in range(0,len(a),2*stride):
            for j in range(stride):
                x,y = a[base+j],a[base+j+stride]
                a[base+j],a[base+j+stride] = x+y,x-y
        stride *= 2
    assert sum(x*x for x in a) == len(a)**2
    return a


def degree(values):
    a = values.copy()
    n = (len(a)-1).bit_length()
    for i in range(n):
        for mask in range(len(a)):
            if mask >> i & 1:
                a[mask] ^= a[mask^(1<<i)]
    return max((mask.bit_count() for mask,c in enumerate(a) if c),default=0)


def rank(rows):
    piv = {}
    for value in rows:
        while value:
            bit=value.bit_length()-1
            if bit in piv:value ^= piv[bit]
            else:piv[bit]=value;break
    return len(piv)


def truth_int(values):
    return sum(b<<i for i,b in enumerate(values))


def witness_check(record):
    n,k=record['n'],record['k'];N=1<<n
    outputs=record['outputs'];masks=[*outputs,outputs[0]^outputs[1]]
    values=[[] for _ in range(3)];paid=[[] for _ in range(k)]
    for x in range(N):
        available=x
        for i,(a,b) in enumerate(record['gates']):
            z=((a&available).bit_count()&1)*((b&available).bit_count()&1)
            available |= z << (n+i);paid[i].append(z)
        wires=available>>n
        for j,m in enumerate(masks):values[j].append((wires&m).bit_count()&1)
    all_rows=[(1<<N)-1]+[sum(((x>>i)&1)<<x for x in range(N)) for i in range(n)]
    all_rows += [truth_int(v) for v in paid]
    assert rank(all_rows)==n+k+1
    spectra=[walsh(v) for v in values]
    maxima=[max(map(abs,w)) for w in spectra]
    assert maxima==record['walsh_maxima'] and prod(maxima)==record['best_product']
    assert prod(maxima)>=1<<(3*n-2*k)
    for f,w in zip(values,spectra):
        for omega in [0,1,3,7,N-1,N//3]:
            direct=sum(1-2*(b^((x&omega).bit_count()&1)) for x,b in enumerate(f))
            assert direct==w[omega]
    return dict(n=n,k=k,outputs=masks,maxima=maxima,degrees=[degree(v) for v in values])


def prefix_controls():
    rng=random.Random(107);tested=0
    for n in (6,8):
        r=n//2;N=1<<n;D=1<<(n+r)
        def free(a,x):
            return ((a&(N-1)&x).bit_count()&1)^sum(((a>>(n+i))&1)*((x>>(2*i))&1)*((x>>(2*i+1))&1) for i in range(r))%2
        def gaussian(a,omega):
            linear=(a&(N-1))^omega;q=a>>n;value=1
            for i in range(r):
                bits=linear>>(2*i)&3
                value *= (-2 if bits==3 else 2) if q>>i&1 else (0 if bits else 4)
            return value
        for _ in range(40):
            a=rng.randrange(1,D);b=rng.randrange(1,D);c=rng.randrange(1<<r)<<n
            truth=[free(c,x)^(free(a,x)*free(b,x)) for x in range(N)]
            spectrum=walsh(truth)
            formula=[(gaussian(c,w)+gaussian(c^a,w)+gaussian(c^b,w)-gaussian(c^a^b,w))//2 for w in range(N)]
            assert spectrum==formula
            tested+=1
    return tested


def local_barrier():
    n=10;N=1<<n
    q=[sum(((x>>(2*i))&1)*((x>>(2*i+1))&1) for i in range(5))%2 for x in range(N)]
    zeros=[x for x in range(N) if not q[x]]
    assert len(zeros)==528
    random.Random(113).shuffle(zeros)
    u=q.copy();v=q.copy()
    for x in zeros[:176]:u[x]=1
    for x in zeros[176:352]:v[x]=1
    assert all(a*b==c for a,b,c in zip(u,v,q))
    old=[max(map(abs,walsh(f))) for f in [u,v,[a^b for a,b in zip(u,v)]]]
    new=[max(map(abs,walsh(f))) for f in [q,u,[a^b for a,b in zip(q,u)]]]
    affine=[(1<<N)-1]+[sum(((x>>i)&1)<<x for x in range(N)) for i in range(n)]
    assert rank(affine+[truth_int(u),truth_int(v)])==n+3
    assert rank(affine+[truth_int(u),truth_int(v),truth_int(q)])==n+4
    assert old==[320,320,320] and new==[32,320,672]
    assert 4*prod(new)<prod(old)
    return dict(scope='counterexample to a local factor-four update rule, not the global circuit conjecture',
                n=n,old_maxima=old,new_maxima=new,old_product=prod(old),new_product=prod(new),
                first_zero_subset=sorted(zeros[:176]),second_zero_subset=sorted(zeros[176:352]),
                new_gate_semantically_independent=True,global_conjecture_refuted=False)


def main():
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    sources=[Path(__file__).resolve(),ROOT/'experiments/compatible_global_joint_correlation.cpp',
             ROOT/'experiments/compatible_global_joint_correlation_prefix.cpp']
    hashes={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    binaries=[]
    for p in sources[1:]:
        binary='/private/tmp/'+p.stem
        subprocess.run(['c++','-O3','-std=c++17',str(p),'-o',binary],check=True)
        binaries.append(binary)
    def run_case(args):
        row=json.loads(subprocess.check_output([binaries[0],*map(str,args)],text=True))
        assert not row['found']
        print(f"Checked sampled circuits n={row['n']} k={row['k']} fixed={row['fixed_prefix']}",flush=True)
        return row
    with ThreadPoolExecutor(max_workers=2) as pool:
        random_rows=list(pool.map(run_case,RANDOM_CASES))
    prefix_rows=[]
    for n in (6,8):
        row=json.loads(subprocess.check_output([binaries[1],str(n)],text=True))
        assert not row['found']
        D=1<<(n+n//2)
        assert row['planes']==(D-1)*(D-2)//6
        assert row['readout_pairs']==row['planes']*(1<<(n//2-1))
        prefix_rows.append(row)
        print(f"Exhausted canonical prefix n={n}",flush=True)
    controls=[witness_check(row) for row in random_rows]
    pc=prefix_controls();local=local_barrier()
    assert hashes=={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    result=dict(conjecture='beta(f)*beta(g)*beta(f+g) >= 2^(-2*k)',
                conjecture_proved=False,lean_formalized=False,full_cube_only=True,
                sampled_cases=random_rows,sampled_independent_circuits=sum(row['checked'] for row in random_rows),
                exhaustive_canonical_prefix_cases=prefix_rows,
                independently_verified_equality_witnesses=controls,
                independent_gaussian_formula_controls=pc,
                local_update_counterexample=local,source_sha256=hashes)
    (ROOT/'experiments/compatible_global_joint_correlation_results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'sampled_circuits':result['sampled_independent_circuits'],
                      'exhaustive_prefix_pairs':sum(r['readout_pairs'] for r in prefix_rows),
                      'conjecture_proved':False,'local_rule_refuted':True}))


if __name__=='__main__':main()
