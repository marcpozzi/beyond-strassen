import CopyIndex
import CopyPure
import CopyUpper

namespace BeyondStrassen.DirectSum
open Restriction Matrix CopyTerminal

theorem singleBlockBound {n k : Nat} (p : Program k (inputs (n+1)) (outputs (n+1))) :
    7 ≤ k := by
  let diag (z : MatrixLower.Domain) : X (n+1) := fun _ => z
  have h := programPull p diag (C := MatrixLower.inputs) (by
    rintro f ⟨_,v,hv,rfl⟩
    exact .base _ hv)
  apply MatrixLower.unrestricted_lower (decode h ?_)
  intro f hf
  apply Aff.base
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨coord 0 false false, ⟨0,false,false,rfl⟩,rfl⟩
  · exact ⟨coord 0 false true, ⟨0,false,true,rfl⟩,rfl⟩
  · exact ⟨coord 0 true false, ⟨0,true,false,rfl⟩,rfl⟩
  · exact ⟨coord 0 true true, ⟨0,true,true,rfl⟩,rfl⟩

theorem projectedPeel {Z : Type} [Nonempty Z] {k} (K : Family Z) (D : Bool → Bool → Bool)
    (r c : Bool) (items : List (Bool × Signal Z))
    (pre : Program k (CopySplit.jointInputs K) (CopySplit.obs D r c items)) :
    ∃ l, k = 6+l ∧ PrivateVariables.Program l K (items.map Prod.snd) := by
  classical
  by_cases ext : ∃ o, (true,o) ∈ items
  · exact CopyPeel.peelMixed K D r c items ext pre
  · apply CopyPure.peelPure K D r c items _ pre
    rintro ⟨b,o⟩ hb
    cases b with
    | false => rfl
    | true => exact False.elim (ext ⟨o,hb⟩)

theorem independent_lower (n : Nat) : ∀ k, Program k (inputs n) (outputs n) → 7*n ≤ k := by
  induction n with
  | zero => simp
  | succ n outer =>
    intro k
    induction k with
    | zero =>
      intro p
      have := singleBlockBound p
      omega
    | succ k inner =>
      intro p
      rcases terminal p with unused | ⟨D,i,r,c,_,_,pre,dec⟩
      · have := inner unused
        omega
      · letI : Nonempty (X n) := ⟨fun _ => (Matrix.zero,Matrix.zero)⟩
        obtain ⟨l,hl,rest⟩ := projectedPeel (inputs n) (D i) r c (CopyIndex.others i D)
          (CopyIndex.focus pre dec)
        have := outer l (CopyIndex.recover rest)
        omega

/-- Running n independent binary two-by-two matrix products takes exactly 7n
    two-input AND gates, allowing unrestricted affine combinations and reuse. -/
theorem exact (n : Nat) :
    Program (7*n) (inputs n) (outputs n) ∧
    ∀ k, Program k (inputs n) (outputs n) → 7*n ≤ k :=
  ⟨CopyUpper.independent_upper n, independent_lower n⟩

#print axioms exact
end BeyondStrassen.DirectSum
