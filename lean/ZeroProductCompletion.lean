import QuadraticPairPromise

/-! Exact extension semantics for an unrestricted zero-product promise.

Every promised circuit lifts, with the SAME number of gates, to a full-domain
circuit whose outputs are f + uv*h and g + uv*j for arbitrary Boolean errors
h,j. The errors are not assumed constant or quadratic. Conversely every such
full-domain circuit restricts to a promised circuit. This is an equivalence
of circuit models, not the missing 13-gate lower bound. -/

namespace BeyondStrassen.Restriction

theorem affLift {X Y : Type} {i : Y → X} {B : Family X} {C : Family Y}
    (hC : ∀ g, C g → ∃ f, Aff B f ∧ pull i f = g)
    {g : Signal Y} (hg : Aff C g) :
    ∃ f, Aff B f ∧ pull i f = g := by
  induction hg with
  | base g hg => exact hC g hg
  | konst c => exact ⟨fun _ => c, .konst c, rfl⟩
  | add hu hv ih jh =>
    obtain ⟨u, hu, eu⟩ := ih
    obtain ⟨v, hv, ev⟩ := jh
    refine ⟨plus u v, .add hu hv, ?_⟩
    rw [← eu, ← ev]
    rfl

/-- Lift all promised outputs over one common full-domain circuit. -/
theorem programLift {X Y : Type} {i : Y → X} {k : Nat}
    {C T : Family Y} (p : Program k C T) {B : Family X}
    (hC : ∀ g, C g → ∃ f, Aff B f ∧ pull i f = g) :
    ∃ D : Family X, Program k B D ∧
      ∀ g, T g → ∃ f, Aff D f ∧ pull i f = g := by
  induction p generalizing B with
  | done dec =>
    exact ⟨B, .done (fun f hf => .base f hf),
      fun g hg => affLift hC (dec g hg)⟩
  | @gate k C T u v hu hv tail ih =>
    obtain ⟨u', hu', eu⟩ := affLift hC hu
    obtain ⟨v', hv', ev⟩ := affLift hC hv
    have hnext : ∀ g, addWire C (mul u v) g →
        ∃ f, Aff (addWire B (mul u' v')) f ∧ pull i f = g := by
      rintro g (hg | rfl)
      · obtain ⟨f, hf, ef⟩ := hC g hg
        exact ⟨f, weaken hf, ef⟩
      · refine ⟨mul u' v', .base _ (Or.inr rfl), ?_⟩
        rw [← eu, ← ev]
        rfl
    obtain ⟨D, pD, dec⟩ := ih hnext
    exact ⟨D, .gate hu' hv' pD, dec⟩

theorem pairProgramLift {X Y : Type} {i : Y → X} {k : Nat}
    {B : Family X} {f g : Signal X}
    (p : Program k (image i B) (image i (fun a => a = f ∨ a = g))) :
    ∃ f' g', Program k B (fun a => a = f' ∨ a = g') ∧
      pull i f' = pull i f ∧ pull i g' = pull i g := by
  obtain ⟨D, pD, dec⟩ := programLift p (B := B) (i := i) (by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, .base a ha, rfl⟩)
  obtain ⟨f', hf', ef⟩ := dec (pull i f) ⟨f, Or.inl rfl, rfl⟩
  obtain ⟨g', hg', eg⟩ := dec (pull i g) ⟨g, Or.inr rfl, rfl⟩
  refine ⟨f', g', ?_, ef, eg⟩
  apply decode pD
  rintro a (rfl | rfl)
  · exact hf'
  · exact hg'

theorem completed_pull {X : Type} (u v f h : Signal X) :
    pull (Subtype.val : ZeroProduct u v → X) (plus f (mul (mul u v) h)) =
      pull (Subtype.val : ZeroProduct u v → X) f := by
  funext x
  change xor (f x.val) (mul u v x.val && h x.val) = f x.val
  rw [x.property]
  simp

theorem completion_of_agreement {X : Type} {u v f F : Signal X}
    (he : pull (Subtype.val : ZeroProduct u v → X) F =
      pull (Subtype.val : ZeroProduct u v → X) f) :
    ∃ h : Signal X, F = plus f (mul (mul u v) h) := by
  refine ⟨plus f F, ?_⟩
  funext x
  cases hz : mul u v x with
  | false =>
    have hx := congrFun he ⟨x, hz⟩
    change F x = f x at hx
    change F x = xor (f x) (mul u v x && xor (f x) (F x))
    rw [hz]
    simpa using hx
  | true =>
    change F x = xor (f x) (mul u v x && xor (f x) (F x))
    rw [hz]
    cases f x <;> cases F x <;> rfl

/-- The arbitrary error functions are essential to the exact equivalence. -/
theorem zeroProduct_program_iff {X : Type} {k : Nat} {B : Family X}
    (u v f g : Signal X) :
    Program k (image (Subtype.val : ZeroProduct u v → X) B)
      (image (Subtype.val : ZeroProduct u v → X) (fun a => a = f ∨ a = g)) ↔
    ∃ h j : Signal X, Program k B
      (fun a => a = plus f (mul (mul u v) h) ∨
        a = plus g (mul (mul u v) j)) := by
  constructor
  · intro p
    obtain ⟨f', g', pp, ef, eg⟩ := pairProgramLift p
    obtain ⟨h, eh⟩ := completion_of_agreement ef
    obtain ⟨j, ej⟩ := completion_of_agreement eg
    rw [eh, ej] at pp
    exact ⟨h, j, pp⟩
  · rintro ⟨h, j, p⟩
    have pp := programPull p (Subtype.val : ZeroProduct u v → X)
      (C := image (Subtype.val : ZeroProduct u v → X) B)
      (fun a ha => Aff.base _ ⟨a, ha, rfl⟩)
    apply decode pp
    rintro a ⟨b, hb, ha⟩
    subst a
    rcases hb with hf | hg
    · rw [hf]
      exact .base _ ⟨plus f (mul (mul u v) h), Or.inl rfl,
        (completed_pull u v f h).symm⟩
    · rw [hg]
      exact .base _ ⟨plus g (mul (mul u v) j), Or.inr rfl,
        (completed_pull u v g j).symm⟩

/-- Affine rebasing of an operand plane must preserve the product, not just
its quadratic part. This generator fixes the excluded point (true,true). -/
theorem zeroProduct_rebase (a b : Bool) :
    (xor (xor a b) true && b) = (a && b) := by
  cases a <;> cases b <;> rfl

#print axioms programLift
#print axioms zeroProduct_program_iff
#print axioms zeroProduct_rebase
end BeyondStrassen.Restriction
