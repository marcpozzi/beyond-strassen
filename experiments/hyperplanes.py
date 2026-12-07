from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from model import *
def sub(l):
    k=l.bit_length()-1
    return [i^( ((i&l).bit_count()%2)<<k) for i in range(256) if not (i>>k&1)]
def outputs(l):
    dom=sub(l)
    return [anf(sum(((target(x)>>i)&1)<<j for j,x in enumerate(dom)),7) for i in range(4)]
def rank(q):
    return len(basis(sum(((q>>((1<<i)|(1<<j)))&1)<<j for j in range(7) if j!=i) for i in range(7)))
if __name__=='__main__':
    from collections import Counter
    for l in [1,6,17,18,22,102]:
        T=outputs(l)
        from functools import reduce
        from operator import xor
        print(l,Counter(rank(reduce(xor,(T[i] for i in range(4) if m>>i&1))) for m in range(1,16)))
