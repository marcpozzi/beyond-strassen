"""Bounded CEGIS for arbitrary XOR/AND circuits. No dependencies except CaDiCaL."""
import argparse
from pathlib import Path
import tempfile
import hashlib
import subprocess
import time
import json

def target(x):
    a,b,c,d,e,f,g,h = [(x >> i) & 1 for i in range(8)]
    return (a*e^b*g) | ((a*f^b*h)<<1) | ((c*e^d*g)<<2) | ((c*f^d*h)<<3)

class Formula:
    def __init__(self):
        self.count = 0
        self.clauses = []
    def var(self):
        self.count += 1
        return self.count
    def product(self,a,b):
        if isinstance(b,bool):
            return a if b else False
        c = self.var()
        self.clauses += [[-a,-b,c],[a,-c],[b,-c]]
        return c
    def parity(self,items):
        val = False
        for v in items:
            if v is False:
                continue
            if val is False:
                val = v
                continue
            c = self.var()
            self.clauses += [[val,v,-c],[-val,-v,-c],[val,-v,c],[-val,v,c]]
            val = c
        return val
    def emit(self,path):
        path.write_text(f"p cnf {self.count} {len(self.clauses)}\n"+
            "".join(" ".join(map(str,c))+" 0\n" for c in self.clauses))

def encode(rows,k):
    F=Formula()
    coeffs=[[F.var() for _ in range(8+i//2)] for i in range(2*k)]
    outputs=[[F.var() for _ in range(8+k)] for j in range(4)]
    def linear(mask,sigs):
        return F.parity(F.product(c,v) for c,v in zip(mask,sigs))
    for x in rows:
        sig=[bool((x>>i)&1) for i in range(8)]
        for a,b in zip(coeffs[::2],coeffs[1::2]):
            l,r=linear(a,sig),linear(b,sig)
            sig.append(False if l is False or r is False else F.product(l,r))
        for j,m in enumerate(outputs):
            v=linear(m,sig)
            y=(target(x)>>j)&1
            if v is False:
                if y: F.clauses.append([])
            else: F.clauses.append([v if y else -v])
    return F,coeffs+outputs

def evaluate(masks,x):
    sig=x;k=(len(masks)-4)//2
    for i in range(k):
        l,r=masks[2*i:2*i+2]
        val=((l&sig).bit_count() & (r&sig).bit_count() & 1)
        sig|=val<<(8+i)
    return sum(((m&sig).bit_count()%2)<<j for j,m in enumerate(masks[-4:]))

def run():
    p=argparse.ArgumentParser()
    p.add_argument("solver",type=Path);p.add_argument("--rounds",type=int,default=24)
    p.add_argument("--timeout",type=int,default=3);p.add_argument("--out",type=Path,default=Path("certificates/synthesis-cegis.json"))
    args=p.parse_args(); rows=[1<<j for j in range(8)]
    t=time.monotonic();history=[]
    with tempfile.TemporaryDirectory() as dr:
        cnf=Path(dr)/"trial.cnf"
        for i in range(args.rounds):
            f,weights=encode(rows,6);f.emit(cnf)
            r=subprocess.run([str(args.solver),"--seed=1","-t",str(args.timeout),str(cnf)],capture_output=True,text=True,timeout=args.timeout+15)
            entry={"rows":rows[:],"vars":f.count,"clauses":len(f.clauses),"sha256":hashlib.sha256(cnf.read_bytes()).hexdigest(),"returncode":r.returncode}
            history.append(entry)
            if r.returncode!=10:
                entry["solver_result"]=[ln for ln in r.stdout.splitlines() if ln.startswith("s ")];break
            true={int(n) for ln in r.stdout.splitlines() if ln.startswith("v ") for n in ln[2:].split() if int(n)>0}
            masks=[sum((v in true)<<j for j,v in enumerate(terms)) for terms in weights]
            failures=[x for x in range(256) if evaluate(masks,x)!=target(x)]
            if set(failures)&set(rows): raise ValueError("invalid returned model on encoded rows")
            entry.update(masks=masks,errors=len(failures))
            if not failures: break
            rows.append(failures[0])
    args.out.write_text(json.dumps({"seed":1,"solver_version":subprocess.check_output([str(args.solver),"--version"],text=True).strip(),
      "timeout_seconds_per_round":args.timeout,"elapsed_seconds":time.monotonic()-t,"history":history},indent=2)+"\n")
if __name__=="__main__":run()
