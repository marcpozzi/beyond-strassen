"""Bounded CEGIS for four unrestricted gates after a fixed optimal8 prefix.
A timeout is UNKNOWN. A negative result concerns only this fixed prefix.
"""
import argparse,hashlib,json,random,subprocess,time
from pathlib import Path
from pair_theorem_sat_audit import CNF
from pair_inequality_restriction_verify import lin
from pair_inequality_restriction_search import action
ROOT=Path(__file__).resolve().parents[1]
SOLVER='/Users/marcospozzi/.elan/toolchains/leanprover--lean4---v4.36.0/bin/cadical'
def bit(x,i):return(x>>i)&1

def data():
 old=json.loads((ROOT/'certificates/pair-inequality-full-circuit14.json').read_text())
 # Drop first-only gate0, whose completion rank-drop flags are111.
 promise=old['gates'][0]
 preidx=[i for i in range(1,14) if bit(old['outputs'][0],i)]
 sufidx=[i for i in range(1,14) if i not in preidx]
 assert len(preidx)==8 and len(sufidx)==5
 return old,promise,preidx,sufidx

def allowed(z,promise):return not ((z&promise[0]).bit_count()&1 and (z&promise[1]).bit_count()&1)
def expected(z):
 return sum(bit(z,i)*((action(174,1<<i)&(z>>9)).bit_count()&1) for i in range(9))&1

def build(rows,k,positive=False):
 old,promise,preidx,sufidx=data();cnf=CNF()
 gates=[([cnf.var() for _ in range(27+i)],[cnf.var() for _ in range(27+i)]) for i in range(k)]
 read=[cnf.var() for _ in range(27+k)]
 for u,v in gates:cnf.order(u,v)
 for x in rows:
  raw=[bit(x,i) for i in range(18)]
  pre=[((x&old['gates'][i][0]).bit_count()&1)*((x&old['gates'][i][1]).bit_count()&1) for i in preidx]
  signals=[cnf.true if b else -cnf.true for b in raw+pre]
  for u,v in gates:signals.append(cnf.AND(cnf.affine(u,signals),cnf.affine(v,signals)))
  y=cnf.affine(read,signals);cnf.clauses.append([y if expected(x) else -y])
 if positive:
  assert k==5
  for i,((u,v),gateidx) in enumerate(zip(gates,sufidx)):
   masks=sorted(old['gates'][gateidx])
   for coeff,mask in zip((u,v),masks):
    bits=[0]+[bit(mask,j) for j in range(18)]+[0]*(8+i)
    cnf.clauses.extend([[c if b else -c] for c,b in zip(coeff,bits)])
  bits=[0]*19+[bit(old['outputs'][1],i) for i in preidx]+[1]*5
  cnf.clauses.extend([[c if b else -c] for c,b in zip(read,bits)])
 return cnf,gates,read

def evaluate(model,gates,read):
 old,promise,preidx,_=data();nbytes=(1<<18)//8
 values=[int.from_bytes(bytes([v])*nbytes,'little') for v in [0xAA,0xCC,0xF0]]
 for j in range(3,18):
  run=1<<(j-3);values.append(int.from_bytes((bytes(run)+bytes([255])*run)*(nbytes//(2*run)),'little'))
 raw=values.copy();whole=(1<<(1<<18))-1
 for idx in preidx:
  a,b=old['gates'][idx];values.append(lin(a,raw)&lin(b,raw))
 def affine(cs):return (whole if model[cs[0]] else 0)^lin(sum(int(model[c])<<i for i,c in enumerate(cs[1:])),values)
 for u,v in gates:values.append(affine(u)&affine(v))
 actual=affine(read);target=0
 for i in range(9):target^=raw[i]&lin(action(174,1<<i),raw[9:])
 domain=whole^(lin(promise[0],raw)&lin(promise[1],raw))
 mismatch=(actual^target)&domain
 witness=dict(suffix_operands=[[sum(int(model[c])<<i for i,c in enumerate(cs)) for cs in gate] for gate in gates],readout=sum(int(model[c])<<i for i,c in enumerate(read)))
 return mismatch,witness

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--seconds',type=int,default=20);ap.add_argument('--rounds',type=int,default=3);ap.add_argument('--positive-control',action='store_true');args=ap.parse_args()
 old,promise,preidx,sufidx=data();rng=random.Random(130012)
 rows={0}|{1<<i for i in range(18)}|{(1<<i)|(1<<j) for i in range(18) for j in range(i)}
 rows={x for x in rows if allowed(x,promise)}
 while len(rows)<220:
  z=rng.randrange(1<<18)
  if allowed(z,promise):rows.add(z)
 k=5 if args.positive_control else 4
 result=dict(scope='fixed optimal8 quadratic prefix followed by unrestricted affine-feedback suffix; no general lower bound',promise_operands=promise,prefix_gate_indices=preidx,suffix_gates=k,positive_control=args.positive_control,rounds=[],status='UNKNOWN')
 for iteration in range(args.rounds):
  cnf,gates,read=build(sorted(rows),k,args.positive_control)
  path=Path('/private/tmp/pair-promise13-restriction-suffix'+('-positive' if args.positive_control else ''))
  cnf.write(path.with_suffix('.cnf'));start=time.monotonic()
  try:
   proc=subprocess.run([SOLVER,'-q','-t',str(args.seconds),str(path.with_suffix('.cnf'))],text=True,capture_output=True,timeout=args.seconds+3)
   output=proc.stdout+proc.stderr;rc=proc.returncode
  except subprocess.TimeoutExpired:
   output='external timeout';rc=None
  status='SAT' if rc==10 else 'UNSAT' if rc==20 else 'UNKNOWN'
  row=dict(iteration=iteration,truth_rows=len(rows),variables=cnf.n,clauses=len(cnf.clauses),seconds=time.monotonic()-start,status=status)
  result['rounds'].append(row)
  if status!='SAT':result['status']=status;break
  model={}
  for line in output.splitlines():
   if line.startswith('v '):
    for lit in map(int,line[2:].split()):
     if lit:model[abs(lit)]=lit>0
  mismatch,witness=evaluate(model,gates,read)
  row['full_promise_counterexamples']=mismatch.bit_count()
  if not mismatch:
   result.update(status='SAT',witness=witness,independently_verified_promise_rows=3*(1<<16));break
  added=[]
  for _ in range(128):
   if not mismatch:break
   for trial in range(1000):
    z=rng.randrange(1<<18)
    if (mismatch>>z)&1:break
   else:z=(mismatch&-mismatch).bit_length()-1
   rows.add(z);added.append(z);mismatch^=1<<z
  row['counterexamples_added']=added
 if args.positive_control:assert result['status']=='SAT',result
 result['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
 p=ROOT/('certificates/pair-promise13-restriction-suffix'+('-positive' if args.positive_control else '')+'.json')
 p.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Assertions required')
 main()
