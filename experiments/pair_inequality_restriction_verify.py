"""Independently verify a 12-gate circuit for q123,q174 with A00=0.
This verifies an UPPER bound on the restriction, not a full-pair lower bound.
"""
import json,hashlib
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def basis(xs):
 piv={}
 for x in xs:
  while x:
   p=x.bit_length()-1
   if p in piv:x^=piv[p]
   else:piv[p]=x;break
 return list(piv.values())
def lin(mask,values):
 out=0
 for i,x in enumerate(values):
  if mask>>i&1:out^=x
 return out
def spans(rs):
 out=[0]
 for x in rs:out += [y^x for y in out]
 return out

def main():
 path=ROOT/'certificates/pair-inequality-restriction-search.json'
 source=json.loads(path.read_text());gates=[];output=[0,0]
 for group,mask in [('U',1),('V',2),('W',3)]:
  rows=source[group];rs=basis(rows);assert len(rs)==4
  inv={x:i for i,x in enumerate(spans(rs))}
  for j,r in enumerate(rs):
   l=sum(((inv[row]>>j)&1)<<i for i,row in enumerate(rows))
   gate=len(gates);gates.append([l,r<<8])
   for o in range(2):
    if mask>>o&1:output[o]|=1<<gate
 n=17;nbytes=(1<<n)//8
 values=[int.from_bytes(bytes([v])*nbytes,'little') for v in [0xAA,0xCC,0xF0]]
 for j in range(3,n):
  run=1<<(j-3);values.append(int.from_bytes((bytes(run)+bytes([255])*run)*(nbytes//(2*run)),'little'))
 av=[0]+values[:8];bv=values[8:]
 targets=[]
 for mask in [123,174]:
  target=0
  for i in range(3):
   for j in range(3):
    if mask>>(3*i+j)&1:
     for k in range(3):target^=av[3*i+k]&bv[3*k+j]
  targets.append(target)
 gatevalues=[lin(l,values)&lin(r,values) for l,r in gates]
 assert len(gates)==12
 for i in range(2):assert lin(output[i],gatevalues)==targets[i]
 # Polar matrices by literal extraction from the independently built truth tables.
 ranks=[]
 for target in targets+[targets[0]^targets[1]]:
  pol=[]
  for i in range(n):
   row=0
   for j in range(n):
    v=((target>>((1<<i)^(1<<j)))^(target>>(1<<i))^(target>>(1<<j))^target)&1
    row|=v<<j
   pol.append(row)
  ranks.append(len(basis(pol)))
 assert ranks==[16,16,16]
 artifact=dict(input_order='A01,A02,A10,A11,A12,A20,A21,A22,B00,B01,B02,B10,B11,B12,B20,B21,B22',fixed_input='A00=0',gates=gates,outputs=output,gate_count=12,multiplicative_depth=1,target_masks=[123,174])
 out=ROOT/'certificates/pair-inequality-restriction-circuit12.json';out.write_text(json.dumps(artifact,indent=2)+'\n')
 result=dict(all_assignments=1<<n,output_checks=2*(1<<n),gates=12,polar_ranks=ranks,circuit_sha256=hashlib.sha256(out.read_bytes()).hexdigest(),scope='restriction only; no unrestricted lower bound for full pair',verified=True)
 print(json.dumps(result,indent=2))
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Assertions required')
 main()
