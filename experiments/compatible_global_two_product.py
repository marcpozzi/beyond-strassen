"""Falsification search for two quadratic products returning to degree two.
Candidate: Q=uv+fh on st=0 has some representative modulo
span(1,inputs,u,v,f,h,st) of polar rank at most four.
No lower-bound proof is claimed.
"""
import json
import random
from compatible_global_reverse_sampling import truth_inputs, xor_select, polar_rank


class Solve:
    def __init__(self):
        self.p = {}
        self.kernel = []

    def add(self, v, label):
        while v:
            bit = v.bit_length()-1
            if bit not in self.p:
                self.p[bit] = (v,label)
                return
            old, lab = self.p[bit]
            v ^= old; label ^= lab
        self.kernel.append(label)

    def solve(self, v):
        label = 0
        for bit in sorted(self.p,reverse=True):
            if v >> bit & 1:
                old, lab = self.p[bit]
                v ^= old; label ^= lab
        return None if v else label

    def reduce(self, v):
        for bit in sorted(self.p,reverse=True):
            if v >> bit & 1:
                v ^= self.p[bit][0]
        return v


def main(n=6, count=100000, seed=19):
    rng=random.Random(seed);xs=truth_inputs(n);one=(1<<(1<<n))-1
    p=xs[0]&xs[1];dom=one^p
    mono=[one]+xs+[xs[i]&xs[j] for i in range(n) for j in range(i) if (i,j)!=(1,0)]
    D=len(mono);quad=Solve()
    for i,m in enumerate(mono):quad.add(m&dom,1<<i)
    assert not quad.kernel
    checked=0;solved=0
    for iteration in range(count):
        def sampled():
            if rng.randrange(3)==0:
                return xor_select(xs,rng.randrange(1<<n)) & xor_select(xs,rng.randrange(1<<n))
            return xor_select(mono,rng.randrange(1<<D))
        u=sampled();v=sampled();f=sampled()
        # Half the trials perturb one common quadratic by decomposable forms.
        if iteration%2==0:
            core=sampled()
            u^=core;v^=core;f^=core
        sys=Solve()
        for i,m in enumerate(mono):sys.add(quad.reduce(f&m&dom),1<<i)
        hcoeff=sys.solve(quad.reduce(u&v&dom))
        if hcoeff is None:continue
        solved+=1
        # Exhaust the solution kernel when small; sample otherwise.
        if len(sys.kernel)<=8:
            coefficients=[hcoeff]
            for ker in sys.kernel:coefficients += [z^ker for z in coefficients]
        else:
            coefficients=[hcoeff^xor_select(sys.kernel,rng.randrange(1<<len(sys.kernel))) for _ in range(32)]
        for hc in coefficients:
            h=xor_select(mono,hc);q=(u&v)^(f&h)
            qc=quad.solve(q&dom)
            assert qc is not None
            qfull=xor_select(mono,qc)
            checked+=1
            best=2*n
            for mask in range(32):
                best=min(best,polar_rank(qfull^xor_select([u,v,f,h,p],mask),n))
                if best<=4:break
            if best>4:
                print(json.dumps(dict(found=True,n=n,iteration=iteration,checked=checked,
                                      min_coset_rank=best,functions=[u,v,f,h,qfull],seed=seed)))
                return
    print(json.dumps(dict(found=False,n=n,trials=count,solved=solved,checked=checked,seed=seed)))


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('--n',type=int,default=6)
    p.add_argument('--count',type=int,default=100000);p.add_argument('--seed',type=int,default=19)
    a=p.parse_args();main(a.n,a.count,a.seed)
