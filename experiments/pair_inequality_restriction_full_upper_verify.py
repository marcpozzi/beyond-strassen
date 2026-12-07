"""Truth-table check of the full pair's explicit depth-one 14-gate upper bound."""
import json,hashlib
from pathlib import Path
from pair_inequality_restriction_verify import basis,lin
ROOT=Path(__file__).resolve().parents[1]
def main():
 d=json.loads((ROOT/'certificates/pair-inequality-restriction-circuit12.json').read_text())
 gates=[[a<<1,b<<1] for a,b in d['gates']]+[[1,(1<<9)|(1<<10)],[1,(1<<10)|(1<<11)]]
 outputs=[d['outputs'][0]|(1<<12),d['outputs'][1]|(1<<13)]
 n=18;nbytes=(1<<n)//8
 values=[int.from_bytes(bytes([v])*nbytes,'little') for v in [0xAA,0xCC,0xF0]]
 for j in range(3,n):
  run=1<<(j-3);values.append(int.from_bytes((bytes(run)+bytes([255])*run)*(nbytes//(2*run)),'little'))
 targets=[]
 for mask in [123,174]:
  target=0
  for i in range(3):
   for j in range(3):
    if mask>>(3*i+j)&1:
     for k in range(3):target^=values[3*i+k]&values[9+3*k+j]
  targets.append(target)
 gatevalues=[lin(a,values)&lin(b,values) for a,b in gates]
 for i in range(2):assert lin(outputs[i],gatevalues)==targets[i]
 ranks=[]
 for target in targets+[targets[0]^targets[1]]:
  pol=[]
  for i in range(n):
   row=0
   for j in range(n):
    row|=(((target>>((1<<i)^(1<<j)))^(target>>(1<<i))^(target>>(1<<j))^target)&1)<<j
   pol.append(row)
  ranks.append(len(basis(pol)))
 assert ranks==[18,18,18]
 artifact=dict(input_order='A00,A01,A02,A10,A11,A12,A20,A21,A22,B00,B01,B02,B10,B11,B12,B20,B21,B22',gates=gates,outputs=outputs,gate_count=14,multiplicative_depth=1,target_masks=[123,174])
 out=ROOT/'certificates/pair-inequality-full-circuit14.json';out.write_text(json.dumps(artifact,indent=2)+'\n')
 result=dict(all_assignments=1<<n,output_checks=2*(1<<n),gates=14,polar_ranks=ranks,circuit_sha256=hashlib.sha256(out.read_bytes()).hexdigest(),scope='full pair upper bound; no unrestricted lower bound',verified=True)
 print(json.dumps(result,indent=2))
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Assertions required')
 main()
