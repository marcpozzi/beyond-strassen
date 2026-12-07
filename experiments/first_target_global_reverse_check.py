"""Independent exact audit and receipts for the reverse-mass rigidity core.

The finite cases are checks; the unrestricted mathematical proof is in the
adjacent .txt file. This does not certify the unfinished circuit/phase bridge.
"""
from pathlib import Path
import hashlib, json, os, subprocess, tempfile
ROOT=Path(__file__).resolve().parents[1]


def rank(rows):
    basis={}
    for v in rows:
        while v:
            j=v.bit_length()-1
            if j in basis: v^=basis[j]
            else:
                basis[j]=v
                break
    return len(basis)


def run():
    rows=[]
    for k in range(5):
        counts=dict(skeletons=1<<(k*(k-1)),decoder_cases=0,maximal=0,exact_three_quarters=0)
        rank_max={}
        for code in range(counts['skeletons']):
            rem=code; gates=[]; dep=0; mass=[1]
            for i in range(k):
                lim=(1<<i)-1
                u,v=rem&lim,(rem>>i)&lim
                rem>>=2*i; gates.append((u,v));dep|=u|v
                # Independently compute all integer masses with denominator2^i.
                # This differs by a factor2^i from the C++ audit's recursion.
                mass=[2*x for x in mass]+[
                    mass[t]+mass[t^u]+mass[t^v]+mass[t^u^v]
                    for t in range(1<<i)]
            r=rank([v for g in gates for v in g]); maximum=4**k
            for out,m in enumerate(mass):
                counts['decoder_cases']+=1
                depth_one=(not dep and out==(1<<k)-1)
                fan=(bool(dep) and dep&(dep-1)==0 and out|dep==(1<<k)-1)
                assert m<=maximum
                assert (m==maximum)==depth_one
                assert (4*m==3*maximum)==fan
                assert (4*m>=3*maximum)==(depth_one or fan)
                counts['maximal']+=depth_one
                counts['exact_three_quarters']+=fan
                if r not in rank_max or m>rank_max[r]['numerator']:
                    rank_max[r]=dict(numerator=m,denominator=maximum,gates=gates,decoder=out)
        rows.append(dict(k=k,**counts,rank_max=rank_max))
    lean_bin=Path('/Users/marcospozzi/.elan/toolchains/leanprover--lean4---v4.36.0/bin')
    cache=Path('/private/tmp/bs17-build')
    env=dict(os.environ,LEAN_PATH=str(cache))
    compiled=subprocess.run([str(lean_bin/'lean'),'-o',str(cache/'FirstTargetGlobalReverseMass.olean'),
        'FirstTargetGlobalReverseMass.lean'],cwd=ROOT/'lean',env=env,text=True,capture_output=True,check=True)
    assert 'sorryAx' not in compiled.stdout
    subprocess.run([str(lean_bin/'leanchecker'),'FirstTargetGlobalReverseMass'],
        cwd=ROOT/'lean',env=env,text=True,capture_output=True,check=True)
    sources=['experiments/first_target_global_reverse_check.py',
             'experiments/first_target_global_reverse_rigidity.cpp',
             'experiments/first_target_global_reverse_rank.cpp',
             'experiments/first_target_global_reverse_rigidity.txt',
             'lean/FirstTargetGlobalReverseMass.lean']
    result=dict(scope='Formal mass maximum/equality theorem plus independent finite threshold audit; no end-to-end circuit lower bound',
        exhaustive_rows=rows,lean=dict(version='4.36.0',compile_exit=0,independent_checker_exit=0,axiom_report=compiled.stdout),
        source_sha256={s:hashlib.sha256((ROOT/s).read_bytes()).hexdigest() for s in sources})
    (ROOT/'experiments/first_target_global_reverse_results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(cases=sum(r['decoder_cases'] for r in rows),lean=result['lean'],rank3_witness=rows[4]['rank_max'][3]),indent=2))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    run()
