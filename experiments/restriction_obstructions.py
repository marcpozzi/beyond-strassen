"""Small transparent rank obstructions for budget five, with no Undefended ANF truncation."""
import itertools
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'src'))
from model import basis,target
def parity(n): return n.bit_count() % 2
def span(B):
    out = [0]
    for b in B: out += [v ^ b for v in out]
    return out
def ker(B,u):
    p = (u & -u).bit_length()-1
    return [v ^ (B[p] if u>>i&1 else 0) for i,v in enumerate(B) if i!=p]
def forms(B):
    rows = [[target(u ^ v) ^ target(u) ^ target(v) for v in B] for u in B]
    return [tuple(basis(sum(parity(s & cell)<<j for j,cell in enumerate(row)) for row in rows)) for s in range(16)]
def inspect(B,k):
    fs=forms(B)
    kernel={i for i,f in enumerate(fs) if not f}; r=4-(len(kernel).bit_length()-1)
    if r>k: return 'dimension',[]
    co={t:f for t,f in enumerate(fs) if len(f)==2}
    if k==r and not co and r:return 'no decomposable target',[]
    return 'undecided',sorted(set(co.values()))
if __name__=='__main__':
    for h in (1,6,17,18,22,102):
        B=ker([1<<i for i in range(8)],h)
        _,roots=inspect(B,4)
        print('normal',h,'quotient basis',B,'first planes',roots)
        for f in roots:
            print(' plane',f)
            for u in sorted(set(span(f))-{0}):
                B2=ker(B,u);status,children=inspect(B2,3)
                print('  normal',u,status,'second planes',children)
