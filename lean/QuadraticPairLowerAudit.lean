import Std

/-! A finite audit of the simultaneous-support/private-direction step in the
published quadratic-pair argument. This file does not refute the two-output
quadraticization conclusion and does not claim an unrestricted pair lower bound.
All finite checks below use kernel `decide`, not native evaluation. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace BeyondStrassen.QuadraticPairLowerAudit

abbrev V := BitVec 6

def f₁ (x : V) : Bool :=
  xor (x[0] && x[3]) (xor (x[1] && x[4]) (x[2] && x[5]))
def f₂ (x : V) : Bool :=
  xor (x[0] && x[5]) (xor (x[1] && x[3])
    (xor (x[1] && x[5]) (x[2] && x[4])))
def f₃ (x : V) : Bool := xor (f₁ x) (f₂ x)
def g (x : V) : Bool := x[0] && x[3]
def r₁ (x : V) : Bool := xor (f₁ x) (g x)
def r₂ (x : V) : Bool := xor (f₂ x) (g x)
def derivative (f : V → Bool) (v x : V) : Bool := xor (f (x ^^^ v)) (f x)
def polar (f : V → Bool) (v x : V) : Bool :=
  xor (derivative f v x) (derivative f v 0)
def unit (i : Nat) : V := BitVec.ofNat 6 (2^i)

/-- All three nonzero output combinations have a nondegenerate polar form. -/
theorem pencil_nondegenerate : ∀ f ∈ [f₁,f₂,f₃], ∀ v : V, v ≠ 0 →
    ∃ i : Fin 6, derivative f v (unit i.val) ≠ derivative f v 0 := by
  decide

/-- Neither original output has a nonzero private direction, even if a
constant change of the output is allowed. -/
theorem no_constant_derivative (f : V → Bool) (hf : f ∈ [f₁,f₂,f₃])
    (v : V) (h : ∀ x, derivative f v x = derivative f v 0) : v = 0 := by
  by_cases hv : v = 0
  · exact hv
  · obtain ⟨i,hi⟩ := pencil_nondegenerate f hf v hv
    exact False.elim (hi (h (unit i.val)))

/-- No input translation can leave one of the original outputs invariant. -/
theorem no_private_direction (f : V → Bool) (hf : f ∈ [f₁,f₂,f₃])
    (v : V) (h : ∀ x, f (x ^^^ v) = f x) : v = 0 := by
  apply no_constant_derivative f hf v
  intro x
  have h0 : f v = f 0 := by simpa using h 0
  simp [derivative,h,h0]

/-- The shared product leaves the two displayed two-product remainders. -/
theorem five_product_decomposition : ∀ x : V,
    f₁ x = xor (g x) (xor (x[1] && x[4]) (x[2] && x[5])) ∧
    f₂ x = xor (g x)
      (xor ((xor x[0] x[1]) && (xor x[3] x[5])) (x[2] && x[4])) := by
  decide

/-- Count the kernel on the six coordinate vectors. Since all displayed
functions are quadratic, these are their polar-kernel cardinalities. -/
def kernelCount (f : V → Bool) : Nat :=
  ((List.range 64).filter (fun v => (List.range 6).all
    (fun i => !(polar f (BitVec.ofNat 6 v) (unit i))))).length

theorem polar_kernel_counts :
    kernelCount f₁ = 1 ∧ kernelCount f₂ = 1 ∧ kernelCount f₃ = 1 ∧
    kernelCount g = 16 ∧ kernelCount r₁ = 4 ∧ kernelCount r₂ = 4 := by
  decide

/-- Explicit dual-domain bases: g uses x0,x3; r1 uses x1,x2,x4,x5;
r2 uses x0+x1,x2,x4,x3+x5. -/
def sharedDual (a : BitVec 2) : V :=
  (if a[0] then 1 else 0) ^^^ (if a[1] then 8 else 0)
def firstDual (a : BitVec 4) : V :=
  (if a[0] then 2 else 0) ^^^ (if a[1] then 4 else 0) ^^^
  (if a[2] then 16 else 0) ^^^ (if a[3] then 32 else 0)
def secondDual (a : BitVec 4) : V :=
  (if a[0] then 3 else 0) ^^^ (if a[1] then 4 else 0) ^^^
  (if a[2] then 16 else 0) ^^^ (if a[3] then 40 else 0)

/-- The polar image, encoded as the six values on coordinate vectors. -/
def polarVector (f : V → Bool) (v : V) : V :=
  (if polar f v (unit 0) then 1 else 0) ^^^
  (if polar f v (unit 1) then 2 else 0) ^^^
  (if polar f v (unit 2) then 4 else 0) ^^^
  (if polar f v (unit 3) then 8 else 0) ^^^
  (if polar f v (unit 4) then 16 else 0) ^^^
  (if polar f v (unit 5) then 32 else 0)

theorem sharedDual_is_polar_image : ∀ y : V,
    (∃ v, polarVector g v = y) ↔ (∃ a, sharedDual a = y) := by decide
theorem firstDual_is_polar_image : ∀ y : V,
    (∃ v, polarVector r₁ v = y) ↔ (∃ a, firstDual a = y) := by decide
theorem secondDual_is_polar_image : ∀ y : V,
    (∃ v, polarVector r₂ v = y) ↔ (∃ a, secondDual a = y) := by decide

theorem shared_disjoint_first : ∀ a b, sharedDual a = firstDual b → sharedDual a = 0 := by
  decide
theorem shared_disjoint_second : ∀ a b, sharedDual a = secondDual b → sharedDual a = 0 := by
  decide

/-- Separate disjointness does not imply joint disjointness. -/
theorem shared_not_disjoint_joint :
    sharedDual 1 ≠ 0 ∧ sharedDual 1 = firstDual 1 ^^^ secondDual 1 := by
  decide

/-- The two remainder supports together span all six coordinates. -/
theorem joint_support_full : ∀ v : V,
    firstDual ((if xor v[0] v[1] then 1 else 0) ^^^
      (if v[2] then 2 else 0) ^^^ (if v[4] then 4 else 0) ^^^
      (if xor v[3] v[5] then 8 else 0)) ^^^
    secondDual ((if v[0] then 1 else 0) ^^^ (if v[3] then 8 else 0)) = v := by
  decide

#print axioms pencil_nondegenerate
#print axioms no_private_direction
#print axioms five_product_decomposition
#print axioms polar_kernel_counts
#print axioms sharedDual_is_polar_image
#print axioms firstDual_is_polar_image
#print axioms secondDual_is_polar_image
#print axioms shared_disjoint_first
#print axioms shared_disjoint_second
#print axioms shared_not_disjoint_joint
#print axioms joint_support_full
end BeyondStrassen.QuadraticPairLowerAudit
