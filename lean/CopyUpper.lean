import CopyTerminal
import MatrixExact

namespace BeyondStrassen.CopyUpper
open Restriction CopyTerminal

theorem carry {Y : Type} {B T : Family Y} {k : Nat} (p : Program k B T)
    {G : Family Y} (avail : ∀ f, G f → Aff B f) :
    Program k B (fun f => G f ∨ T f) := by
  induction p with
  | done dec => exact .done (fun f hf => hf.elim (avail f) (dec f))
  | gate ha hb _ ih => exact .gate ha hb (ih (fun f hf => weaken (avail f hf)))

/-- Concatenate two programs over the same free input signals. -/
theorem join {Y : Type} {B T G : Family Y} {k l : Nat}
    (p : Program k B T) (q : Program l B G) :
    Program (k+l) B (fun f => T f ∨ G f) := by
  induction p with
  | done dec => simpa using carry q dec
  | @gate k B T u v hu hv _ ih =>
    have extended : Program l (addWire B (mul u v)) G := by
      apply decode (programPull q id (C := addWire B (mul u v)) (fun f hf => .base _ (Or.inl hf)))
      intro f hf
      exact .base _ ⟨f,hf,rfl⟩
    rw [Nat.succ_add]
    exact .gate hu hv (ih extended)

theorem independent_upper (n : Nat) :
    Program (7*n) (inputs n) (outputs n) := by
  induction n with
  | zero =>
    apply Program.done
    rintro _ ⟨i,_,_,_⟩
    exact Fin.elim0 i
  | succ n ih =>
    let headCopy : X (n+1) → MatrixLower.Domain := fun z => z 0
    let tailCopies : X (n+1) → X n := fun z i => z i.succ
    have hp := programPull MatrixExact.seven_gate_circuit headCopy (C := inputs (n+1))
      (fun f hf => Aff.base _ ⟨0,f,hf,rfl⟩)
    have tp := programPull ih tailCopies (C := inputs (n+1)) (by
      rintro f ⟨i,g,hg,rfl⟩
      exact .base _ ⟨i.succ,g,hg,rfl⟩)
    rw [Nat.mul_succ]
    apply decode (join tp hp)
    rintro f ⟨i,r,c,rfl⟩
    cases i using Fin.cases with
    | zero =>
      refine Aff.base _ (Or.inr ?_)
      refine ⟨fun z => entry (MatrixLower.product z) r c,?_,rfl⟩
      cases r <;> cases c
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    | succ j =>
      exact .base _ (Or.inl ⟨coord j r c,⟨j,r,c,rfl⟩,rfl⟩)

#print axioms independent_upper
end BeyondStrassen.CopyUpper
