"""Independent six-of-eight-public-state oracle lower-bound check.

The public coefficient A ranges over any six-element subset of F2^3. Every A-only Boolean function is
free. No four-gate circuit reaches the pencil (A, T*A) when T and T+I are
invertible. All48 possible T and all8 affine output shifts are checked, so
input and output normalizations preserve completeness. This is not the
18-variable pair or promise13 lower bound and is not Lean-formalized.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json
import hashlib
import time

if not __debug__:
    raise RuntimeError('This verifier requires assertions; do not run Python with -O.')

ROOT=Path(__file__).resolve().parents[1]
# Independent convention: seven positions x=1,...,7, rather than eight bits.
RAW=tuple(sum(((x>>i)&1)<<(x-1) for x in range(1,8)) for i in range(3))


def xor_sum(values):
    out=0
    for value in values:out^=value
    return out


def lin(mask, values):
    return xor_sum(value for i,value in enumerate(values) if mask>>i&1)


def choices(dim):
    """Lines and canonical bases of all two-dimensional coefficient spaces."""
    result=[(u,) for u in range(1,1<<dim)]
    planes=set()
    for u,v in combinations(range(1,1<<dim),2):
        planes.add(tuple(sorted((u,v,u^v))))
    result.extend(p[:2] for p in sorted(planes))
    return result


def outputs(gate, values):
    u=lin(gate[0],values)
    if len(gate)==1:return (0,u)
    v=lin(gate[1],values)
    return (u&v,(u&v)^u,(u&v)^v,(u&v)^u^v)


def extend(states,gate):
    return {state+(g,) for state in states for g in outputs(gate,RAW+state)}


def check():
    start=time.monotonic()
    affine={lin(i,RAW):i for i in range(8)}
    totals=Counter(); state_hist=Counter();coverage_hist=Counter();survivors=[]
    first_choices=[(1,),(1,2)]
    second_choices=choices(4);third_choices=choices(5);last_choices=choices(6)
    assert [len(choices(i)) for i in (3,4,5,6)]==[14,50,186,714]
    required=[]
    for T in range(512):
        rows=[(T>>(3*i))&7 for i in range(3)]
        image=[sum(((row&a).bit_count()%2)<<i for i,row in enumerate(rows)) for a in range(8)]
        if any(image[a]==0 or image[a]==a for a in range(1,8)):continue
        for shift in range(8):required.append((T,shift,frozenset((a,image[a]^shift) for a in range(8))))
    assert len(required)==384
    for g1 in first_choices:
        s1=extend({()},g1)
        for g2 in second_choices:
            s2=extend(s1,g2)
            for g3 in third_choices:
                totals['prefixes']+=1
                states=extend(s2,g3)
                for read in range(1,8):
                    relevant=[(state,affine[lin(read,state)]) for state in states if lin(read,state) in affine]
                    counts=Counter(a for _,a in relevant)
                    if len(counts)<6:continue
                    totals['scalar_universal']+=1;state_hist[len(relevant)]+=1
                    totals['enough_states']+=1
                    survivors.append({'gates':[g1,g2,g3],'readout':read,'valid_states':len(relevant)})
                    pivot=read.bit_length()-1
                    for g4 in last_choices:
                        # Output-row addition allows choosing one coset representative.
                        for read2 in range(8):
                            if read2>>pivot&1:continue
                            reached=set()
                            for state,a in relevant:
                                base=lin(read2,state)
                                for final in outputs(g4,RAW+state):
                                    second=base^final
                                    if second in affine:reached.add((a,affine[second]))
                            totals['final_candidates']+=1
                            coverage_hist[len(reached)]+=1
                            if len(reached)>=6:
                                for T,shift,wanted in required:
                                    if len(wanted.intersection(reached))>=6:
                                        raise AssertionError(('four-gate F8 pencil oracle circuit',g1,g2,g3,g4,read,read2,T,shift))
    # Matching upper bounds, checked by literal truth tables on all programs.
    controls=[]
    for rows,wt in [(2,[(3,4),(1,2),(2,1),(1,6),(2,5)]),
                    (3,[(3,4),(5,2),(6,1),(1,6),(2,5),(4,3)])]:
        control=[]
        for w,t in wt:
            plane=tuple(u for u in range(1,8) if (u&t).bit_count()%2==0)
            control.append((w,outputs(plane[:2],RAW)))
        reached=set()
        for assignment in product(*(vals for _,vals in control)):
            ys=tuple(xor_sum(g for g,(w,_) in zip(assignment,control) if w>>i&1) for i in range(rows))
            assert all(y in affine for y in ys)
            reached.add(tuple(affine[y] for y in ys))
        assert len(reached)==1<<(3*rows)
        controls.append({'rows':rows,'gates':len(wt),'wt_pairs':wt,'covered_matrices':len(reached)})
    assert dict(totals)==dict(prefixes=18600,scalar_universal=258,enough_states=258,final_candidates=736848)
    assert state_hist=={8:216,32:36,64:6}
    source_names=['experiments/compatible_stress_oracle_six.cpp',
                  'experiments/compatible_stress_oracle_six_check.py']
    result={'source_sha256':{name:hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in source_names},
            'model':'arbitrary-depth AND/XOR with arbitrary A-only functions free; fixed global XOR coefficients',
            'totals':dict(totals),'scalar_valid_states_histogram':dict(sorted(state_hist.items())),
            'final_coverage_histogram':dict(sorted(coverage_hist.items())),
            'maximum_final_coverage':max(coverage_hist),
            'surviving_prefixes':survivors,
            'all_surviving_prefixes_depth_one':all(all(max(g)<8 for g in row['gates']) for row in survivors),
            'positive_controls':controls,
            'conclusion':'The one-block F8 pencil on any six public states needs five gates even when every public-only function is free; no direct-sum or eighteen-variable lower bound follows',
            'operator_count':48,'affine_shift_count':8,'public_subsets_checked':28,'public_states':6,'required_oracle_gates':5,
            'column_additivity_proved':False,'three_by_three_18_lower_bound_proved':False,
            'lean_formalized':False,'elapsed_seconds':time.monotonic()-start}
    return result


if __name__=='__main__':
    result=check()
    (ROOT/'certificates/compatible-stress-oracle-six.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ['totals','operator_count','affine_shift_count','required_oracle_gates','conclusion']},indent=2))
