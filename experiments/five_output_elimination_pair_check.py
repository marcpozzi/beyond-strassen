"""Independent literal polar check of a nonsingular pencil contained in H5.

The finite check establishes a depth-one lower bound of 14. Applying it to
arbitrary-depth circuits additionally uses the classical two-output quadratic
normal-form theorem; this script does not formalize that theorem.
"""
from pathlib import Path
from itertools import combinations
import hashlib,json

if not __debug__:
    raise RuntimeError('Assertions are required; do not use Python -O.')
ROOT=Path(__file__).resolve().parents[1]
H5=[12,53,66,151,259]
PAIR=[123,174]


def xor_sum(values):
    result=0
    for value in values:result^=value
    return result


def rank(vectors):
    pivots={}
    for value in vectors:
        while value:
            pivot=value.bit_length()-1
            if pivot in pivots:value^=pivots[pivot]
            else:
                pivots[pivot]=value
                break
    return len(pivots)


def quadratic(mask,x):
    a=x&511;b=x>>9
    result=0
    for i in range(3):
        for j in range(3):
            if mask>>(3*i+j)&1:
                for k in range(3):
                    result^=((a>>(3*i+k))&(b>>(3*k+j)))&1
    return result


def check():
    span={xor_sum(m for i,m in enumerate(H5) if selector>>i&1):selector for selector in range(32)}
    assert len(span)==32
    pencil=PAIR+[PAIR[0]^PAIR[1]]
    rows=[]
    for mask in pencil:
        assert mask in span
        matrix_rows=[(mask>>(3*i))&7 for i in range(3)]
        polar=[sum((quadratic(mask,(1<<i)^(1<<j))^quadratic(mask,1<<i)^quadratic(mask,1<<j)^quadratic(mask,0))<<j for j in range(18)) for i in range(18)]
        assert rank(matrix_rows)==3
        assert rank(polar)==18
        assert all(not (polar[i]>>i&1) for i in range(18))
        assert all((polar[i]>>j&1)==(polar[j]>>i&1) for i in range(18) for j in range(18))
        rows.append(dict(mask=mask,H5_selector=span[mask],coefficient_matrix_rows=matrix_rows,
                         coefficient_rank=rank(matrix_rows),polar_rows=polar,polar_rank=rank(polar),
                         scalar_AND_lower_bound=rank(polar)//2))
    required=sum(row['scalar_AND_lower_bound'] for row in rows)
    assert required==27
    minimum_gates=(required+1)//2
    assert minimum_gates==14
    invertible=[m for m in span if rank([(m>>(3*i))&7 for i in range(3)])==3]
    fullrank_pencils=sorted({tuple(sorted((a,b,a^b))) for a,b in combinations(invertible,2) if a^b in invertible})
    division_basis=[123,174,271]
    division_space=sorted(xor_sum(m for i,m in enumerate(division_basis) if selector>>i&1) for selector in range(8))
    assert len(set(division_space))==8
    assert all(m in span and (m==0 or m in invertible) for m in division_space)
    division_pencils=sorted({tuple(sorted((a,b,a^b))) for a,b in combinations(division_space[1:],2)})
    assert len(division_pencils)==7
    assert all(p in fullrank_pencils for p in division_pencils)
    return dict(H5_basis=H5,pencil=rows,rank_three_masks=sorted(invertible),
                nonsingular_three_space=dict(basis=division_basis,elements=division_space,
                                            hyperplane_pencils=division_pencils,
                                            conditional_unrestricted_lower_bound=minimum_gates+1),
                all_full_rank_pencils=fullrank_pencils,
                required_gate_appearances=required,appearances_per_active_depth_one_gate=2,
                depth_one_pair_lower_bound=minimum_gates,
                unrestricted_extension='Requires the classical theorem that two quadratic Boolean outputs admit an AND-optimal depth-one circuit; not proved by this checker.',
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                lean_formalized=False)

if __name__=='__main__':
    print(json.dumps(check(),indent=2))
