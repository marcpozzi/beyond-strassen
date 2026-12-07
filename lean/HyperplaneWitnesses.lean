import Std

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

def representatives : List Witness := [
  ⟨1, [(1, 32), (1, 64), (2, 8), (4, 32), (2, 16), (4, 64)], [(1, 0), (2, 0), (12, 0), (48, 0)]⟩,
  ⟨6, [(2, 40), (3, 8), (6, 32), (2, 80), (3, 16), (6, 64)], [(3, 0), (24, 0), (5, 0), (40, 0)]⟩,
  ⟨17, [(2, 32), (1, 12), (8, 33), (21, 69), (31, 64), (29, 65)], [(1, 1), (50, 1), (6, 0), (42, 4)]⟩,
  ⟨18, [(2, 33), (1, 16), (2, 64), (8, 69), (5, 24), (10, 101)], [(1, 0), (6, 0), (45, 0), (26, 0)]⟩,
  ⟨22, [(2, 36), (3, 5), (10, 32), (20, 68), (28, 64), (22, 69)], [(3, 1), (42, 1), (5, 4), (24, 4)]⟩,
  ⟨102, [(2, 96), (3, 32), (5, 48), (10, 102), (4, 50), (12, 38)], [(22, 2), (3, 0), (48, 4), (41, 6)]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem verified :
    representatives.all (fun w => w.gates.length == 6 &&
      (List.range 256).all (fun x =>
        dot 8 w.normal x || xag w.gates w.outputs (freeBits w.normal x) == mul2 x)) = true := by
  decide

#print axioms verified

end HyperplaneWitnesses
