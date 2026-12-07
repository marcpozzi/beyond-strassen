"""Normalized unrestricted fixed-prefix suffix synthesis with auditable scope.
The initial8 gates are fixed; arbitrary earlier suffix gates may feed later ones.
No negative result establishes a lower bound for arbitrary12-gate circuits.
"""
import argparse,hashlib,json,subprocess,time,random
from pathlib import Path
from pair_promise13_restriction_suffix import data,allowed,build,evaluate,SOLVER
ROOT=Path(__file__).resolve().parents[1]

def normalized_build(rows,k,positive):
 cnf,gates,read=build(rows,k,positive)
 for u,v in gates:
  # Strip constants by free triangular redefinition of each gate wire.
  cnf.clauses.extend([[-u[0]],[-v[0]]])
  # Existing u<=v, together with v<=u+v, picks the smallest2 nonzero
  # vectors of an operand plane. The missing basis change adds only a
  # previously available signal to this gate's wire. Zero gates allowed.
  uv=[cnf.XOR(a,b) for a,b in zip(u,v)]
  cnf.order(v,uv)
 # If last gate was unused, replace it with zero and include that zero.
 cnf.clauses.append([read[-1]])
 return cnf,gates,read

def seed_rows():
 old,promise,_,_=data();rng=random.Random(130012)
 rows={0}|{1<<i for i in range(18)}|{(1<<i)|(1<<j) for i in range(18) for j in range(i)}
 rows={x for x in rows if allowed(x,promise)}
 while len(rows)<220:
  z=rng.randrange(1<<18)
  if allowed(z,promise):rows.add(z)
 previous=json.loads((ROOT/'certificates/pair-promise13-restriction-suffix.json').read_text())
 for r in previous['rounds']:rows.update(r.get('counterexamples_added',[]))
 assert all(allowed(x,promise) for x in rows)
 return rows,rng

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--seconds',type=int,default=300);ap.add_argument('--rounds',type=int,default=2);ap.add_argument('--positive-control',action='store_true');ap.add_argument('--tag',default='normalized');args=ap.parse_args()
 rows,rng=seed_rows();k=5 if args.positive_control else 4
 old,promise,preidx,_=data()
 suffix=args.tag+('-positive' if args.positive_control else '')
 path=Path('/private/tmp/pair-interacting-suffix-'+suffix)
 receipt=ROOT/('certificates/pair-interacting-suffix-'+suffix+'.json')
 result=dict(scope='fixed8 prefix only; all four suffix gates permit arbitrary affine feedback; no general12-gate exclusion',status='RUNNING',prefix_indices=preidx,promise_operands=promise,suffix_gates=k,positive_control=args.positive_control,normalizations=['zero operand constants via triangular wire changes','canonical operand plane via ab+a=a(a+b)','last gate used or replaced by zero'],rounds=[],source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
 def save():receipt.write_text(json.dumps(result,indent=2)+'\n')
 save()
 for iteration in range(args.rounds):
  cnf,gates,read=normalized_build(sorted(rows),k,args.positive_control)
  cnfpath=path.with_suffix(f'.r{iteration}.cnf');logpath=path.with_suffix(f'.r{iteration}.log')
  cnf.write(cnfpath)
  row=dict(iteration=iteration,truth_rows=len(rows),variables=cnf.n,clauses=len(cnf.clauses),status='RUNNING',cnf_sha256=hashlib.sha256(cnfpath.read_bytes()).hexdigest())
  result['rounds'].append(row);save();print(json.dumps(row),flush=True)
  start=time.monotonic()
  with logpath.open('w') as log:
   proc=subprocess.Popen([SOLVER,'-q','-t',str(args.seconds),str(cnfpath)],stdout=log,stderr=subprocess.STDOUT,text=True)
   while proc.poll() is None:
    time.sleep(1)
    elapsed=time.monotonic()-start
    if elapsed>args.seconds+10:
     proc.kill();proc.wait();break
  output=logpath.read_text();rc=proc.returncode
  status='SAT' if rc==10 and 's SATISFIABLE' in output else 'UNSAT' if rc==20 and 's UNSATISFIABLE' in output else 'UNKNOWN'
  row.update(status=status,seconds=time.monotonic()-start,solver_returncode=rc)
  if status!='SAT':result['status']=status;save();print(json.dumps(row),flush=True);break
  model={}
  for line in output.splitlines():
   if line.startswith('v '):
    for lit in map(int,line[2:].split()):
     if lit:model[abs(lit)]=lit>0
  mismatch,witness=evaluate(model,gates,read)
  row['full_promise_counterexamples']=mismatch.bit_count()
  if not mismatch:
   result.update(status='SAT',witness=witness,independently_verified_promise_rows=196608);save();print(json.dumps(row),flush=True);break
  added=[]
  for _ in range(128):
   if not mismatch:break
   for trial in range(1000):
    z=rng.randrange(1<<18)
    if(mismatch>>z)&1:break
   else:z=(mismatch&-mismatch).bit_length()-1
   rows.add(z);added.append(z);mismatch^=1<<z
  row['counterexamples_added']=added;save();print(json.dumps({k:v for k,v in row.items() if k!='counterexamples_added'}),flush=True)
 if result['status']=='RUNNING':result['status']='UNKNOWN'
 if args.positive_control:assert result['status']=='SAT',result
 save();print(json.dumps(dict(final_status=result['status'],receipt=str(receipt))),flush=True)
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Assertions required')
 main()
