import Std

/-! A translation obstruction for a nonsingular quadratic pencil on one
zero-product promise. This is the semantic core of the raw-input-span
argument, not a circuit-count theorem or a proof of promise13. -/
namespace BeyondStrassen.CompatibleSpecificTranslation

structure LinearOn {X : Type} (add : X → X → X) (zero : X) (f : X → Bool) : Prop where
  at_zero : f zero = false
  map_add : ∀ x y, f (add x y) = xor (f x) (f y)

def plus {X : Type} (f g : X → Bool) : X → Bool := fun x => xor (f x) (g x)
def Nonzero {X : Type} (f : X → Bool) : Prop := ∃ x, f x = true

private theorem bx_comm (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> rfl
local instance : Std.Associative (fun a b : Bool => a != b) := ⟨Bool.bne_assoc⟩
local instance : Std.Commutative (fun a b : Bool => a != b) := ⟨bx_comm⟩

theorem linear_plus {X : Type} {add : X → X → X} {zero : X} {f g : X → Bool}
    (hf : LinearOn add zero f) (hg : LinearOn add zero g) :
    LinearOn add zero (plus f g) := by
  constructor
  · simp [plus, hf.at_zero, hg.at_zero]
  · intro x y
    simp only [plus, hf.map_add, hg.map_add, Bool.xor]
    ac_rfl

/-- A linear function constant on an affine hyperplane is a scalar multiple
of its normal. No finiteness or dimension assumption is needed. -/
theorem constant_on_hyperplane {X : Type} {add : X → X → X} {zero : X}
    {l n : X → Bool} (hl : LinearOn add zero l) (hn : LinearOn add zero n)
    (hnz : Nonzero n) (level value : Bool)
    (hc : ∀ x, n x = level → l x = value) :
    ∃ a : Bool, ∀ x, l x = (a && n x) := by
  obtain ⟨z,hz⟩ := hnz
  have base : ∃ b, n b = level := by
    cases level with
    | false => exact ⟨zero,hn.at_zero⟩
    | true => exact ⟨z,hz⟩
  obtain ⟨b,hb⟩ := base
  have kernel (x : X) (hx : n x = false) : l x = false := by
    have hnb : n (add x b) = level := by rw [hn.map_add,hx,hb]; simp
    have hh := hc (add x b) hnb
    rw [hl.map_add, hc b hb] at hh
    cases h : l x <;> cases value <;> first | rfl | simp_all
  refine ⟨l z, ?_⟩
  intro x
  cases hx : n x with
  | false => rw [kernel x hx]; simp
  | true =>
    have hnxz : n (add x z) = false := by rw [hn.map_add,hx,hz]; rfl
    have hh := kernel (add x z) hnxz
    rw [hl.map_add] at hh
    cases h1 : l x <;> cases h2 : l z <;> simp_all

def Overlap {X : Type} (add : X → X → X) (u v : X → Bool) (e x : X) : Prop :=
  (u x && v x) = false ∧ (u (add x e) && v (add x e)) = false

private theorem constant_on_union {X : Type} {add : X → X → X} {zero : X}
    {l u v : X → Bool} (hl : LinearOn add zero l)
    (hu : LinearOn add zero u) (hv : LinearOn add zero v)
    (separate : ∃ z, u z = true ∧ v z = false) (value : Bool)
    (hc : ∀ x, (u x && v x) = false → l x = value) :
    ∀ x, l x = false := by
  have h0 := hc zero (by rw [hu.at_zero,hv.at_zero]; rfl)
  rw [hl.at_zero] at h0
  subst value
  obtain ⟨z,huz,hvz⟩ := separate
  have hlz : l z = false := hc z (by rw [huz,hvz]; rfl)
  intro x
  cases hux : u x <;> cases hvx : v x
  · exact hc x (by rw [hux,hvx]; rfl)
  · exact hc x (by rw [hux,hvx]; rfl)
  · exact hc x (by rw [hux,hvx]; rfl)
  · have hp : (u (add x z) && v (add x z)) = false := by
      rw [hu.map_add,hv.map_add,hux,hvx,huz,hvz]
      rfl
    have hh := hc (add x z) hp
    rw [hl.map_add,hlz] at hh
    simpa using hh

private theorem independent_not_hyperplane_constants {X : Type}
    {add : X → X → X} {zero : X} {l₁ l₂ n : X → Bool}
    (h₁ : LinearOn add zero l₁) (h₂ : LinearOn add zero l₂)
    (hn : LinearOn add zero n) (nn : Nonzero n)
    (n₁ : Nonzero l₁) (n₂ : Nonzero l₂) (n₃ : Nonzero (plus l₁ l₂))
    (level c₁ c₂ : Bool)
    (hc₁ : ∀ x, n x = level → l₁ x = c₁)
    (hc₂ : ∀ x, n x = level → l₂ x = c₂) : False := by
  obtain ⟨a,ha⟩ := constant_on_hyperplane h₁ hn nn level c₁ hc₁
  obtain ⟨b,hb⟩ := constant_on_hyperplane h₂ hn nn level c₂ hc₂
  obtain ⟨x,hx⟩ := n₁
  obtain ⟨y,hy⟩ := n₂
  have aa : a = true := by cases a <;> simp_all
  have bb : b = true := by cases b <;> simp_all
  obtain ⟨z,hz⟩ := n₃
  simp [plus,ha,hb,aa,bb] at hz

/-- Three nonzero pencil derivatives cannot be constant on the overlap of
a zero-product promise with one of its translates. -/
theorem overlap_obstruction {X : Type} {add : X → X → X} {zero : X}
    {u v l₁ l₂ : X → Bool}
    (hu : LinearOn add zero u) (hv : LinearOn add zero v)
    (h₁ : LinearOn add zero l₁) (h₂ : LinearOn add zero l₂)
    (separate : (∃ z, u z = true ∧ v z = false) ∧
      (∃ z, u z = false ∧ v z = true))
    (n₁ : Nonzero l₁) (n₂ : Nonzero l₂) (n₃ : Nonzero (plus l₁ l₂))
    (e : X) (c₁ c₂ : Bool)
    (hc₁ : ∀ x, Overlap add u v e x → l₁ x = c₁)
    (hc₂ : ∀ x, Overlap add u v e x → l₂ x = c₂) : False := by
  cases heU : u e <;> cases heV : v e
  · have hc : ∀ x, (u x && v x) = false → l₁ x = c₁ := by
      intro x hx
      apply hc₁ x
      refine ⟨hx,?_⟩
      rw [hu.map_add,hv.map_add,heU,heV]
      simpa using hx
    obtain ⟨x,hx⟩ := n₁
    rw [constant_on_union h₁ hu hv separate.1 c₁ hc x] at hx
    cases hx
  · have hnu : Nonzero u := by
      obtain ⟨z,huz,_⟩ := separate.1
      exact ⟨z,huz⟩
    apply independent_not_hyperplane_constants h₁ h₂ hu hnu n₁ n₂ n₃ false c₁ c₂
    · intro x hx
      apply hc₁ x
      unfold Overlap
      rw [hu.map_add,hv.map_add,heU,heV,hx]
      simp
    · intro x hx
      apply hc₂ x
      unfold Overlap
      rw [hu.map_add,hv.map_add,heU,heV,hx]
      simp
  · have hnv : Nonzero v := by
      obtain ⟨z,_,hvz⟩ := separate.2
      exact ⟨z,hvz⟩
    apply independent_not_hyperplane_constants h₁ h₂ hv hnv n₁ n₂ n₃ false c₁ c₂
    · intro x hx
      apply hc₁ x
      unfold Overlap
      rw [hu.map_add,hv.map_add,heU,heV,hx]
      simp
    · intro x hx
      apply hc₂ x
      unfold Overlap
      rw [hu.map_add,hv.map_add,heU,heV,hx]
      simp
  · have hn := linear_plus hu hv
    have nn : Nonzero (plus u v) := by
      obtain ⟨z,huz,hvz⟩ := separate.1
      exact ⟨z,by simp [plus,huz,hvz]⟩
    apply independent_not_hyperplane_constants h₁ h₂ hn nn n₁ n₂ n₃ true c₁ c₂
    · intro x hx
      apply hc₁ x
      unfold Overlap
      rw [hu.map_add,hv.map_add,heU,heV]
      cases hux : u x <;> cases hvx : v x <;> simp_all [plus]
    · intro x hx
      apply hc₂ x
      unfold Overlap
      rw [hu.map_add,hv.map_add,heU,heV]
      cases hux : u x <;> cases hvx : v x <;> simp_all [plus]

def derivative {X : Type} (add : X → X → X) (e : X) (q : X → Bool) : X → Bool :=
  fun x => xor (q (add x e)) (q x)

def polar {X : Type} (add : X → X → X) (zero e : X) (q : X → Bool) : X → Bool :=
  fun x => xor (derivative add e q x) (derivative add e q zero)

def Nonsingular {X : Type} (add : X → X → X) (zero : X) (q : X → Bool) : Prop :=
  ∀ e, (∀ x, polar add zero e q x = false) → e = zero

theorem polar_plus {X : Type} (add : X → X → X) (zero e : X) (f g : X → Bool) :
    polar add zero e (plus f g) = plus (polar add zero e f) (polar add zero e g) := by
  funext x
  simp only [polar,derivative,plus,Bool.xor]
  ac_rfl

private theorem nonsingular_derivative_nonzero {X : Type} {add : X → X → X}
    {zero e : X} {q : X → Bool} (hq : Nonsingular add zero q) (he : e ≠ zero) :
    Nonzero (polar add zero e q) := by
  classical
  apply Classical.byContradiction
  intro hn
  apply he
  apply hq e
  intro x
  cases hx : polar add zero e q x with
  | false => rfl
  | true => exact False.elim (hn ⟨x,hx⟩)

/-- For a nonsingular three-member pencil, a translation giving only
constant output differences on the promised overlap must be the zero
translation. Quadraticity enters exactly through linear polar forms. -/
theorem translation_rigidity {X : Type} {add : X → X → X} {zero : X}
    {u v q₁ q₂ : X → Bool}
    (hu : LinearOn add zero u) (hv : LinearOn add zero v)
    (separate : (∃ z, u z = true ∧ v z = false) ∧
      (∃ z, u z = false ∧ v z = true))
    (h₁ : ∀ e, LinearOn add zero (polar add zero e q₁))
    (h₂ : ∀ e, LinearOn add zero (polar add zero e q₂))
    (n₁ : Nonsingular add zero q₁) (n₂ : Nonsingular add zero q₂)
    (n₃ : Nonsingular add zero (plus q₁ q₂))
    (e : X) (c₁ c₂ : Bool)
    (hc₁ : ∀ x, Overlap add u v e x → derivative add e q₁ x = c₁)
    (hc₂ : ∀ x, Overlap add u v e x → derivative add e q₂ x = c₂) :
    e = zero := by
  classical
  apply Classical.byContradiction
  intro he
  have nz₁ := nonsingular_derivative_nonzero n₁ he
  have nz₂ := nonsingular_derivative_nonzero n₂ he
  have nz₃ := nonsingular_derivative_nonzero n₃ he
  rw [polar_plus] at nz₃
  apply overlap_obstruction hu hv (h₁ e) (h₂ e) separate nz₁ nz₂ nz₃ e
    (xor c₁ (derivative add e q₁ zero)) (xor c₂ (derivative add e q₂ zero))
  · intro x hx
    simp only [polar,hc₁ x hx]
  · intro x hx
    simp only [polar,hc₂ x hx]

/-- A decoder made of an affine part and a translation-invariant paid part
has constant derivative on every overlap where it agrees with its target. -/
theorem invariant_readout_derivative {X : Type} {add : X → X → X}
    {u v q a h : X → Bool} {e : X} {c : Bool}
    (correct : ∀ x, (u x && v x) = false → q x = xor (a x) (h x))
    (affine : ∀ x, derivative add e a x = c)
    (invariant : ∀ x, h (add x e) = h x) :
    ∀ x, Overlap add u v e x → derivative add e q x = c := by
  intro x hx
  rw [derivative,correct (add x e) hx.2,correct x hx.1,invariant x]
  have eq : xor (xor (a (add x e)) (h x)) (xor (a x) (h x)) =
      derivative add e a x := by
    simp only [derivative,Bool.xor]
    generalize a (add x e) = b
    generalize a x = d
    generalize h x = z
    cases b <;> cases d <;> cases z <;> rfl
  rw [eq]
  exact affine x

/-- If both targets factor through the same information map up to free
affine terms, that map cannot hide a nonzero translation direction. -/
theorem factorized_pair_rigidity {X Y : Type} {add : X → X → X} {zero : X}
    {u v q₁ q₂ : X → Bool}
    (hu : LinearOn add zero u) (hv : LinearOn add zero v)
    (separate : (∃ z, u z = true ∧ v z = false) ∧
      (∃ z, u z = false ∧ v z = true))
    (h₁ : ∀ e, LinearOn add zero (polar add zero e q₁))
    (h₂ : ∀ e, LinearOn add zero (polar add zero e q₂))
    (n₁ : Nonsingular add zero q₁) (n₂ : Nonsingular add zero q₂)
    (n₃ : Nonsingular add zero (plus q₁ q₂))
    (pi : X → Y) (a₁ a₂ : X → Bool) (H₁ H₂ : Y → Bool)
    (correct₁ : ∀ x, (u x && v x) = false → q₁ x = xor (a₁ x) (H₁ (pi x)))
    (correct₂ : ∀ x, (u x && v x) = false → q₂ x = xor (a₂ x) (H₂ (pi x)))
    (e : X) (c₁ c₂ : Bool)
    (affine₁ : ∀ x, derivative add e a₁ x = c₁)
    (affine₂ : ∀ x, derivative add e a₂ x = c₂)
    (hidden : ∀ x, pi (add x e) = pi x) : e = zero := by
  apply translation_rigidity hu hv separate h₁ h₂ n₁ n₂ n₃ e c₁ c₂
  · exact invariant_readout_derivative correct₁ affine₁
      (by intro x; change H₁ (pi (add x e)) = H₁ (pi x); rw [hidden x])
  · exact invariant_readout_derivative correct₂ affine₂
      (by intro x; change H₂ (pi (add x e)) = H₂ (pi x); rw [hidden x])

#print axioms constant_on_hyperplane
#print axioms overlap_obstruction
#print axioms translation_rigidity
#print axioms invariant_readout_derivative
#print axioms factorized_pair_rigidity
end BeyondStrassen.CompatibleSpecificTranslation
