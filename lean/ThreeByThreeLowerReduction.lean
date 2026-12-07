import ThreeByThreeLowerModel

/-! A concrete unrestricted reduction: a 14-gate lower bound for the bottom
    two output rows implies a 17-gate lower bound for the full 3x3 product.
    The premise remains explicit; this file does not claim to prove it. -/
namespace BeyondStrassen.ThreeByThreeLower
open Restriction ThreeByThreeLowerCore
open PrivateVariables (Bits)

def allMasks : List Mask := [1,2,4,8,16,32,64,128,256]
def bottomMasks : List Mask := [8,16,32,64,128,256]
def shiftRow (z : X × Bits 3) : X :=
  z.1 ^^^ (if z.2.1 then 1 else 0) ^^^
    (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def rowCoeffs (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())

private theorem shift_inputs : ∀ f, inputs f →
    PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull shiftRow f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i,(decide (i=0),decide (i=1),decide (i=2),()),
    .signal ⟨i,hi,rfl⟩,?_⟩
  funext ⟨x,a,b,c,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨
      i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases a <;> cases b <;> cases c <;>
    simp [pull,shiftRow,PrivateVariables.mix,PrivateVariables.dot,input ]

private theorem row_surjective : ∀ t : Bits 3, ∃ x : X, rowCoeffs x = t := by
  rintro ⟨a,b,c,⟨⟩⟩
  refine ⟨(if a then 2048 else 0) ^^^ (if b then 16384 else 0) ^^^
    (if c then 131072 else 0),?_⟩
  cases a <;> cases b <;> cases c <;> rfl

private theorem shift_extra (x : X) (t : Bits 3) :
    q 4 (shiftRow (x,t)) = PrivateVariables.target 3 (q 4) rowCoeffs x t := by
  rcases t with ⟨a,b,c,⟨⟩⟩
  cases a <;> cases b <;> cases c <;>
    simp [q,qAux,port,shiftRow,PrivateVariables.target,PrivateVariables.dot,rowCoeffs]
  all_goals
    generalize x[0] = a0
    generalize x[1] = a1
    generalize x[2] = a2
    generalize x[11] = b0
    generalize x[14] = b1
    generalize x[17] = b2
    clear x
    revert a0 a1 a2 b0 b1 b2
    decide

private theorem shift_bottom : ∀ f ∈ bottomMasks.map q, ∀ x t,
    f (shiftRow (x,t)) = f x := by
  intro f hf x t
  simp only [bottomMasks,List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases t with ⟨a,b,c,⟨⟩⟩ <;>
    cases a <;> cases b <;> cases c <;>
    simp [q,qAux,port,shiftRow ]

/-- The full 3x3 Boolean product pays three gates beyond the bottom two rows.
    The circuit model allows arbitrary nonlinear intermediate wires. -/
theorem three_by_three_private_row {k : Nat}
    (p : Program k inputs (outputs allMasks)) :
    ∃ r, k = 3+r ∧ Program r inputs (outputs bottomMasks) := by
  apply eliminate (q 4) (bottomMasks.map q) shiftRow rowCoeffs
    shift_inputs row_surjective shift_extra shift_bottom ?_ ?_ p
  · exact .base _ (by simp [outputs,Out,allMasks])
  · intro f hf
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
    apply Aff.base
    change q m ∈ allMasks.map q
    apply List.mem_map.mpr
    refine ⟨m,?_,rfl⟩
    simp only [bottomMasks,List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [allMasks]

/-- Reduction to the 14-gate premise, discharged in ThreeByThreeLowerCertificate. -/
theorem three_by_three_lower17_of_bottom14
    (bottom14 : ∀ k, Program k inputs (outputs bottomMasks) → 14 ≤ k)
    {k : Nat} (p : Program k inputs (outputs allMasks)) : 17 ≤ k := by
  obtain ⟨r,hr,pr⟩ := three_by_three_private_row p
  have h := bottom14 r pr
  omega

#print axioms three_by_three_private_row
#print axioms three_by_three_lower17_of_bottom14
end BeyondStrassen.ThreeByThreeLower
