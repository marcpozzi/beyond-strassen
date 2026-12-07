"""Probe the proposed feedback-rank-two extension beyond rank-drop promises.

Exhausts four-gate, full-raw-rank circuits with feedback rank three and zero
port constants (affine promises are included). A counterexample here would
refute the unproved extension. This is exploratory, not a general theorem.
"""
from itertools import product, combinations
from pathlib import Path
import json
from first_target9_fourier import rank
ROOT = Path(__file__).resolve().parents[1]
N = 8
MONS = [m for m in range(1<<N) if m.bit_count() <= 2]
POINT_ROWS = [sum(int(x&m == m)<<i for i,m in enumerate(MONS)) for x in range(1<<N)]


def terms(p):
    while p:
        bit = p & -p
        yield bit.bit_length()-1
        p ^= bit


def pmul(p,q):
    out = 0
    for m in terms(p):
        for n in terms(q):
            out ^= 1 << (m|n)
    return out


def degree(p):
    return max((m.bit_count() for m in terms(p)), default=0)


def restriction(p,u,c):
    pivot = u & -u
    tail = u ^ pivot
    out = 0
    for m in terms(p):
        if not m & pivot:
            out ^= 1 << m
        else:
            rest = m ^ pivot
            if c:
                out ^= 1 << rest
            v = tail
            while v:
                j = v & -v
                out ^= 1 << (rest|j)
                v ^= j
    return out


def quadratic_slices(p):
    d = degree(p)
    if d <= 2:
        return [(u,c) for u in range(1,1<<N) for c in range(2)]
    top = [m for m in terms(p) if m.bit_count() == d]
    wedge = []
    for i in range(N):
        t = 0
        for m in top:
            if not m >> i & 1:
                t ^= 1 << (m | (1<<i))
        wedge.append(t)
    values = [0]*(1<<N)
    candidates = []
    for u in range(1,1<<N):
        bit=u & -u
        values[u]=values[u^bit]^wedge[bit.bit_length()-1]
        if not values[u]:
            for c in range(2):
                if degree(restriction(p,u,c)) <= 2:
                    candidates.append((u,c))
    return candidates


def fit_quad(p,u,cu,v,cv):
    basis = {}
    for x,row in enumerate(POINT_ROWS):
        if ((x&u).bit_count()&1) != cu and ((x&v).bit_count()&1) != cv:
            continue
        val = 0
        for m in terms(p):
            val ^= int(x&m == m)
        rhs = val
        while row:
            pos = row.bit_length()-1
            if pos in basis:
                r,b = basis[pos]
                row ^= r; rhs ^= b
            else:
                basis[pos]=(row,rhs)
                break
        if not row and rhs:
            return None
    sol=0
    for pos in sorted(basis):
        row,rhs=basis[pos]
        if rhs ^ ((row&sol).bit_count()&1):
            sol ^= 1<<pos
    return sum(((sol>>i)&1)<<m for i,m in enumerate(MONS))


def polar_rank(p):
    rows=[0]*N
    for m in terms(p):
        if m.bit_count()==2:
            i=(m&-m).bit_length()-1
            j=(m^(1<<i)).bit_length()-1
            rows[i]^=1<<j;rows[j]^=1<<i
    return rank(rows)


def linear_poly(mask,c=0):
    return c ^ sum(1<<(1<<i) for i in range(N) if mask>>i&1)


def main():
    stats={"rank_three_matrices":0,"decoder_cases":0,"cases_with_two_quadratic_slices":0,
           "promise_pairs_fitted":0,"full_rank_targets":0}
    example=None
    for rows in product(*(range(1<<i) for i in range(4) for _ in range(2))):
        if rank(rows)!=3:
            continue
        stats["rank_three_matrices"]+=1
        wires=[]
        for i in range(4):
            a=1<<(1<<(2*i));b=1<<(1<<(2*i+1))
            for j,w in enumerate(wires):
                if rows[2*i]>>j&1:a^=w
                if rows[2*i+1]>>j&1:b^=w
            wires.append(pmul(a,b))
        for gamma in range(1,16):
            stats["decoder_cases"]+=1
            out=0
            for j,w in enumerate(wires):
                if gamma>>j&1:out^=w
            # A full-rank quadratic completion needs at least six raw directions.
            support=0
            for m in terms(out):support|=m
            if support.bit_count()<6:continue
            slices=quadratic_slices(out)
            if len({u for u,c in slices})<2:continue
            stats["cases_with_two_quadratic_slices"]+=1
            for (u,cu),(v,cv) in combinations(slices,2):
                if u==v:continue
                q=fit_quad(out,u,cu,v,cv)
                assert q is not None
                stats["promise_pairs_fitted"]+=1
                promise=pmul(linear_poly(u,cu),linear_poly(v,cv))
                for qq in (q,q^promise):
                    if polar_rank(qq)==8:
                        stats["full_rank_targets"]+=1
                        example={"rows":list(rows),"gamma":gamma,"u":u,"cu":cu,"v":v,"cv":cv,
                                 "output_anf":list(terms(out)),"target_anf":list(terms(qq)),
                                 "completion_rank":polar_rank(qq^promise)}
                        break
                if example:break
            if example:break
        if example:break
    result={"scope":"Four-gate probe, rawrank8, feedbackrank3, all affine promises",
            "statistics":stats,"counterexample":example,"universal_extension_proved":False}
    (ROOT/'certificates/first-target9-nonflat-probe.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
