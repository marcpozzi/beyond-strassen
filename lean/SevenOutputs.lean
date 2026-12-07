import DirectSum

namespace BeyondStrassen.SevenOutputs
open Restriction Matrix CopySplit

/-- All 16 independent input bits, organized as two ordinary matrix-product inputs. -/
abbrev Inputs := jointInputs MatrixLower.inputs
abbrev X := MatrixLower.Domain × MatrixLower.Domain

def cell (r c : Bool) (z : MatrixLower.Domain) :=
  CopyTerminal.entry (MatrixLower.product z) r c

def left (r c : Bool) (z : X) := cell r c z.1
def right (r c : Bool) (z : X) := cell r c z.2

/-- Only the six individual entries and the XOR of the two unobserved entries.
    Neither of the two bottom-right entries is individually required. -/
def seven : List (Signal X) :=
  [left false false,left false true,left true false,
   right false false,right false true,right true false,
   plus (left true true) (right true true)]

def items : List (Bool × Signal MatrixLower.Domain) :=
  [(false,cell false false),(false,cell false true),(false,cell true false),(true,cell true true)]

private theorem mask_off {Y} (f g : Signal Y) : plus f (scale false g) = f := by
  funext y; simp [plus,scale]
private theorem mask_on {Y} (f g : Signal Y) : plus f (scale true g) = plus f g := by
  funext y; simp [plus,scale]
private theorem mask_self {Y} (f : Signal Y) : plus f f = (fun _ => false) := by
  funext y; simp [plus]

private theorem convert {k} (p : Program k Inputs (fun f => f ∈ seven)) :
    Program k Inputs (obs Bool.and true true items) := by
  apply decode p
  rintro f (⟨a,b,rfl⟩|⟨o,ho,rfl⟩)
  · cases a <;> cases b <;>
      simp only [Bool.false_and,Bool.true_and,mask_off,mask_on,mask_self] <;>
      first | exact .konst false | apply Aff.base; simp only [seven,List.mem_cons,List.not_mem_nil,or_false]; solve_by_elim (maxDepth := 12) [Or.inl,Or.inr,rfl]
  · simp only [items,List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl|rfl|rfl <;>
      simp only [mask_off,mask_on] <;>
      apply Aff.base <;> simp only [seven,List.mem_cons,List.not_mem_nil,or_false] <;>
      solve_by_elim (maxDepth := 12) [Or.inl,Or.inr,rfl]

/-- Any unrestricted circuit computing these seven explicit observations
    of the two independent products needs at least thirteen AND gates. -/
theorem lower {k : Nat} (p : Program k Inputs (fun f => f ∈ seven)) : 13 ≤ k := by
  letI : Nonempty MatrixLower.Domain := ⟨(Matrix.zero,Matrix.zero)⟩
  obtain ⟨l,hl,res⟩ := DirectSum.projectedPeel MatrixLower.inputs Bool.and true true items (convert p)
  have full : Program l MatrixLower.inputs MatrixLower.outputs := by
    apply decode (CopyIndex.liftProgram res)
    intro f hf
    rcases hf with rfl|rfl|rfl|rfl <;> apply Aff.base <;>
      simp only [items,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] <;>
      solve_by_elim (maxDepth := 8) [Or.inl,Or.inr,rfl]
  have h := MatrixLower.unrestricted_lower full
  omega

#print axioms lower
end BeyondStrassen.SevenOutputs
