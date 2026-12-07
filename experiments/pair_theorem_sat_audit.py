"""Bounded exact SAT falsification test for the six-variable quadratic pair.

Every operand/readout is an arbitrary affine combination of all raw inputs
and available gates. The only symmetry break orders the two operands of an
AND gate, which loses no circuits by commutativity. This is exploratory SAT,
not a Lean proof; UNKNOWN and timeout are never reported as UNSAT.
"""
from pathlib import Path
import argparse,hashlib,json,subprocess,time

TARGETS=[[(0,3),(1,4),(2,5)],[(0,5),(1,3),(1,5),(2,4)]]


class CNF:
    def __init__(self):
        self.n=0;self.clauses=[];self.true=self.var();self.clauses.append([self.true])
    def var(self):
        self.n+=1;return self.n
    def AND(self,a,b):
        if a==-self.true or b==-self.true:return -self.true
        if a==self.true:return b
        if b==self.true:return a
        if a==b:return a
        if a==-b:return -self.true
        z=self.var();self.clauses.extend([[-a,-b,z],[a,-z],[b,-z]]);return z
    def XOR(self,a,b):
        if a==-self.true:return b
        if b==-self.true:return a
        if a==self.true:return -b
        if b==self.true:return -a
        if a==b:return -self.true
        if a==-b:return self.true
        z=self.var();self.clauses.extend([[-a,-b,-z],[a,b,-z],[a,-b,z],[-a,b,z]]);return z
    def parity(self,xs):
        z=-self.true
        for x in xs:z=self.XOR(z,x)
        return z
    def affine(self,coeff,signals):
        return self.parity([coeff[0]]+[self.AND(c,v) for c,v in zip(coeff[1:],signals)])
    def order(self,u,v):
        equal=self.true
        for a,b in zip(reversed(u),reversed(v)):
            self.clauses.append([-equal,-a,b])
            equal=self.AND(equal,-self.XOR(a,b))
    def write(self,path):
        with path.open('w') as out:
            out.write(f'p cnf {self.n} {len(self.clauses)}\n')
            for clause in self.clauses:out.write(' '.join(map(str,clause))+' 0\n')


def bit(x,i):return (x>>i)&1

def build(k,positive=False):
    cnf=CNF()
    gates=[([cnf.var() for _ in range(7+i)],[cnf.var() for _ in range(7+i)]) for i in range(k)]
    reads=[[cnf.var() for _ in range(7+k)] for _ in range(2)]
    for u,v in gates:cnf.order(u,v)
    for x in range(64):
        signals=[cnf.true if bit(x,i) else -cnf.true for i in range(6)]
        for u,v in gates:signals.append(cnf.AND(cnf.affine(u,signals),cnf.affine(v,signals)))
        for read,terms in zip(reads,TARGETS):
            expected=sum(bit(x,i)*bit(x,j) for i,j in terms)%2
            value=cnf.affine(read,signals)
            cnf.clauses.append([value if expected else -value])
    if positive:
        assert k==5
        known=[(1,8),(2,16),(4,32),(3,40),(4,16)]
        for (u,v),(a,b) in zip(gates,known):
            for coeff,mask in [(u,a),(v,b)]:
                bits=[0]+[bit(mask,i) for i in range(6)]+[0]*(len(coeff)-7)
                cnf.clauses.extend([[c if z else -c] for c,z in zip(coeff,bits)])
        for coeff,mask in zip(reads,[7,25]):
            bits=[0]*7+[bit(mask,i) for i in range(5)]
            cnf.clauses.extend([[c if z else -c] for c,z in zip(coeff,bits)])
    return cnf,gates,reads


def decode(gates,reads,model):
    def form(coeff):
        return dict(constant=int(model[coeff[0]]),inputs=[i for i,c in enumerate(coeff[1:7]) if model[c]],
                    gates=[i for i,c in enumerate(coeff[7:]) if model[c]])
    return dict(gates=[dict(left=form(u),right=form(v)) for u,v in gates],outputs=[form(c) for c in reads])


def verify(witness):
    # Independent circuit evaluator: no CNF intermediates or solver values.
    for x in range(64):
        bits=[bit(x,i) for i in range(6)];values=[]
        def evaluate(f):
            return (f['constant']+sum(bits[i] for i in f['inputs'])+sum(values[i] for i in f['gates']))%2
        for i,gate in enumerate(witness['gates']):
            assert all(j<i for f in gate.values() for j in f['gates'])
            values.append(evaluate(gate['left'])*evaluate(gate['right']))
        a,b,c,d,e,f=bits
        expected=[(a*d+b*e+c*f)%2,(a*f+b*d+b*f+c*e)%2]
        assert [evaluate(form) for form in witness['outputs']]==expected
    return 64


def main():
    p=argparse.ArgumentParser();p.add_argument('--gates',type=int,default=4)
    p.add_argument('--seconds',type=int,default=90);p.add_argument('--positive-control',action='store_true')
    p.add_argument('--solver',default='/Users/marcospozzi/.elan/toolchains/leanprover--lean4---v4.36.0/bin/cadical')
    p.add_argument('--prefix',type=Path,default=Path('/private/tmp/pair-theorem-sat-audit'))
    a=p.parse_args();a.prefix.parent.mkdir(parents=True,exist_ok=True)
    cnf,gates,reads=build(a.gates,a.positive_control)
    cnfpath=a.prefix.with_suffix('.cnf');cnf.write(cnfpath)
    start=time.monotonic();timed_out=False
    try:
        proc=subprocess.run([a.solver,'-q','-t',str(a.seconds),str(cnfpath)],capture_output=True,text=True,timeout=a.seconds+10)
        output=proc.stdout+proc.stderr;rc=proc.returncode
    except subprocess.TimeoutExpired as ex:
        timed_out=True;rc=None
        output=ex.stdout or b''
        if isinstance(output,bytes):output=output.decode(errors='replace')
    elapsed=time.monotonic()-start
    a.prefix.with_suffix('.solver.log').write_text(output)
    status='SAT' if rc==10 and 's SATISFIABLE' in output else 'UNSAT' if rc==20 and 's UNSATISFIABLE' in output else 'UNKNOWN'
    result=dict(status=status,solver_returncode=rc,external_timeout=timed_out,seconds=elapsed,time_limit_seconds=a.seconds,
                variables=cnf.n,clauses=len(cnf.clauses),inputs=6,gates=a.gates,truth_rows=64,
                operand_model='all original inputs, all previous gates, and constants; arbitrary fixed XOR coefficients',
                readout_model='free affine readouts from all inputs and gates',
                symmetry_breaking='only lexicographic operand ordering, justified by AND commutativity',
                positive_control=a.positive_control,lean_proof=False,
                cnf_sha256=hashlib.sha256(cnfpath.read_bytes()).hexdigest(),
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    if status=='SAT':
        model={}
        for line in output.splitlines():
            if line.startswith('v '):
                for n in map(int,line[2:].split()):
                    if n:model[abs(n)]=n>0
        witness=decode(gates,reads,model);result['independently_verified_truth_rows']=verify(witness)
        a.prefix.with_suffix('.witness.json').write_text(json.dumps(witness,indent=2)+'\n')
        result['witness']=witness
    if a.positive_control:assert status=='SAT'
    a.prefix.with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2),flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Independent witness checks require assertions.')
    main()
