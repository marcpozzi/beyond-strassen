"""Emit the six audited witness definitions used in the standalone Lean check."""
from pathlib import Path
import json
root=Path(__file__).resolve().parents[1]
data=json.loads((root/'certificates/synthesis-flat.json').read_text())
header="""import Std

-- A seven-input flat XOR-AND circuit is given by masks for its two
-- parity operands at each gate, then (gate mask, linear input mask)
-- for each of the four output bits. All gates see only the original x.
namespace HyperplaneWitnesses

def dot (n m x : Nat) : Bool :=
  (List.range n).foldl (fun p i => xor p (m.testBit i && x.testBit i)) false

def xag (gates outputs : List (Nat × Nat)) (x : Nat) : List Bool :=
  let g := gates.map (fun (u,v) => dot 7 u x && dot 7 v x)
  outputs.map (fun (m,a) => (g.zipIdx).foldl
    (fun p (value,i) => xor p (m.testBit i && value)) (dot 7 a x))

def mul2 (x : Nat) : List Bool :=
  let t := x.testBit
  [xor (t 0 && t 4) (t 1 && t 6), xor (t 0 && t 5) (t 1 && t 7),
   xor (t 2 && t 4) (t 3 && t 6), xor (t 2 && t 5) (t 3 && t 7)]

-- Delete the highest set bit of the normal to supply the seven free inputs.
def freeBits (normal x : Nat) : Nat :=
  let pos := normal.log2
  (x % (2^pos)) + (x / (2^(pos+1))) * (2^pos)

structure Witness where
  normal : Nat
  gates : List (Nat × Nat)
  outputs : List (Nat × Nat)
"""
text=header+'\ndef representatives : List Witness := [\n'
def pairs(ls): return '['+', '.join(f'({a}, {b})' for a,b in ls)+']'
text += ',\n'.join(f"  ⟨{n}, {pairs(data[n]['gates'])}, {pairs(data[n]['output_masks'])}⟩" for n in data if n.isdigit())
text += """]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem verified :
    representatives.all (fun w => w.gates.length == 6 &&
      (List.range 256).all (fun x =>
        dot 8 w.normal x || xag w.gates w.outputs (freeBits w.normal x) == mul2 x)) = true := by
  decide

#print axioms verified

end HyperplaneWitnesses
"""
(root/'lean/HyperplaneWitnesses.lean').write_text(text)
