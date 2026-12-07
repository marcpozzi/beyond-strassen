import GuardedErasure

/-! Two private coordinates can be erased while preserving a protected pair
on the zero level of two public guard coordinates. This is a generic program
transport theorem; no identification with the concrete matrix targets is
assumed or asserted here. -/

namespace PrivateVariables

abbrev PairGuardPublic (Z : Type) := Z × Bits 2
abbrev PairGuardDomain (Z : Type) := PairGuardPublic Z × Bits 2

def pairGuardScalar {Z : Type} (b : PairGuardPublic Z → Bool)
    (z : PairGuardDomain Z) : Bool :=
  target 2 b Prod.snd z.1 z.2

/-- The guard coordinates range over all four private coefficient vectors.
The protected second output may be arbitrary away from the zero guard.
Both outputs are preserved after the nonlinear private section is chosen. -/
theorem erase_two_on_zero_guard {Z : Type} [Nonempty Z]
    {k : Nat} (C : (Z → Bool) → Prop)
    (b : PairGuardPublic Z → Bool) (other : PairGuardDomain Z → Bool)
    (f g : Z → Bool)
    (first_zero : ∀ z, b (z, zero 2) = f z)
    (other_zero : ∀ z v, other ((z, zero 2), v) = g z)
    (p : Program k (Mixed 2 (Mixed 2 C)) [pairGuardScalar b, other]) :
    ∃ r, k = 2 + r ∧ Program r C [f, g] := by
  have surj (v : Bits 2) : ∃ z : PairGuardPublic Z, z.2 = v := by
    obtain ⟨z⟩ := ‹Nonempty Z›
    exact ⟨(z, v), rfl⟩
  have mem : (fun z : PairGuardDomain Z => target 2 b Prod.snd z.1 z.2) ∈
      [pairGuardScalar b, other] := by
    exact List.Mem.head _
  obtain ⟨r, privateSection, count, residual⟩ :=
    eliminate_section k 2 (Mixed 2 C) b Prod.snd surj _ mem p
  let atZero : Z → PairGuardPublic Z := fun z => (z, zero 2)
  have move (j : PairGuardPublic Z → Bool) (hj : Mixed 2 C j) :
      Aff C (pull atZero j) := by
    rcases hj with ⟨a, m, ha, rfl⟩
    have eq : pull atZero (mix 2 a m) = a := by
      funext z
      simp [pull, atZero, mix, dot_zero_right]
    rw [eq]
    exact ha
  have restricted := residual.transport move
  have first_eq : pull atZero (pull (liftSection privateSection) (pairGuardScalar b)) = f := by
    funext z
    simp [pull, atZero, liftSection, pairGuardScalar, target, dot_zero, first_zero]
  have other_eq : pull atZero (pull (liftSection privateSection) other) = g := by
    funext z
    exact other_zero z (privateSection (z, zero 2))
  refine ⟨r, count, ?_⟩
  simpa only [List.map_cons, List.map_nil, first_eq, other_eq] using restricted

/-- Any lower bound for the pair on the zero guard gains two gates in a
program containing the surjective private-coefficient scalar. -/
theorem zero_guard_pair_lower_bound {Z : Type} [Nonempty Z]
    {k bound : Nat} (C : (Z → Bool) → Prop)
    (b : PairGuardPublic Z → Bool) (other : PairGuardDomain Z → Bool)
    (f g : Z → Bool)
    (first_zero : ∀ z, b (z, zero 2) = f z)
    (other_zero : ∀ z v, other ((z, zero 2), v) = g z)
    (lower : ∀ r, Program r C [f, g] → bound ≤ r)
    (p : Program k (Mixed 2 (Mixed 2 C)) [pairGuardScalar b, other]) :
    bound + 2 ≤ k := by
  obtain ⟨r, count, residual⟩ :=
    erase_two_on_zero_guard C b other f g first_zero other_zero p
  have hr := lower r residual
  omega

#print axioms erase_two_on_zero_guard
#print axioms zero_guard_pair_lower_bound

end PrivateVariables
