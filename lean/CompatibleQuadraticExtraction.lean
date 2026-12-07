import Restriction

/-! Combinatorial and algebraic parts of quadratic product extraction.
The general quadratic-weight classification is proved in the accompanying
written argument, NOT in this module. The extraction theorem therefore
retains `LowWeightProducts` as an explicit hypothesis. No unrestricted
12-gate lower bound is asserted. -/
namespace BeyondStrassen.CompatibleQuadraticExtraction
open Restriction

def ones {X : Type} (xs : List X) (f : Signal X) : Nat :=
  (xs.filter f).length

def cell {X : Type} (F G : Signal X) (e d : Bool) : Signal X :=
  mul (plus F (fun _ => e)) (plus G (fun _ => d))

private theorem ones_cons {X : Type} (x : X) (xs : List X) (f : Signal X) :
    ones (x :: xs) f = (if f x then 1 else 0) + ones xs f := by
  cases hf : f x <;> simp [ones, hf, Nat.add_comm]

theorem four_cells_partition {X : Type} (xs : List X) (F G : Signal X) :
    ones xs (cell F G false false) + ones xs (cell F G false true) +
      ones xs (cell F G true false) + ones xs (cell F G true true) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [ones_cons, List.length_cons]
    cases hf : F x <;> cases hg : G x <;>
      simp [cell, mul, plus, hf, hg] at * <;> omega

theorem small_cell {X : Type} (xs : List X) (F G : Signal X) :
    ∃ e d : Bool, 4 * ones xs (cell F G e d) ≤ xs.length := by
  have h := four_cells_partition xs F G
  by_cases h00 : 4 * ones xs (cell F G false false) ≤ xs.length
  · exact ⟨false, false, h00⟩
  by_cases h01 : 4 * ones xs (cell F G false true) ≤ xs.length
  · exact ⟨false, true, h01⟩
  by_cases h10 : 4 * ones xs (cell F G true false) ≤ xs.length
  · exact ⟨true, false, h10⟩
  exact ⟨true, true, by omega⟩

theorem cell_expand {X : Type} (F G : Signal X) (e d : Bool) :
    cell F G e d = plus (mul F G)
      (plus (scale e G) (plus (scale d F) (fun _ => e && d))) := by
  funext x
  simp only [cell, mul, plus, scale]
  cases e <;> cases d <;> cases F x <;> cases G x <;> rfl

/-- The unformalized quadratic-weight lemma, isolated as a visible premise.
In the intended application X is the finite promise and xs lists it once. -/
def LowWeightProducts {X : Type} (xs : List X) (B Q : Family X) : Prop :=
  ∀ q, Q q → 4 * ones xs q ≤ xs.length →
    ∃ a b, Aff B a ∧ Aff B b ∧ q = mul a b

private theorem q_scale {X : Type} {Q : Family X}
    (hc : ∀ c, Q (fun _ => c)) {f : Signal X} (hf : Q f) (c : Bool) :
    Q (scale c f) := by
  cases c with
  | false =>
    have he : scale false f = (fun _ => false) := by funext x; simp [scale]
    rw [he]; exact hc false
  | true =>
    have he : scale true f = f := by funext x; simp [scale]
    rw [he]; exact hf

/-- A quadratic product is one raw-affine product modulo its two old factors
and a constant, PROVIDED the separately stated small-weight theorem holds. -/
theorem gate_extraction_of_low_weight {X : Type} {xs : List X} {B Q : Family X}
    (small : LowWeightProducts xs B Q)
    (hc : ∀ c, Q (fun _ => c))
    (ha : ∀ {f g}, Q f → Q g → Q (plus f g))
    {F G : Signal X} (hF : Q F) (hG : Q G) (hFG : Q (mul F G)) :
    ∃ a b e d c, Aff B a ∧ Aff B b ∧
      mul F G = plus (mul a b)
        (plus (scale e F) (plus (scale d G) (fun _ => c))) := by
  obtain ⟨e, d, hsize⟩ := small_cell xs F G
  have hquad : Q (cell F G e d) := by
    rw [cell_expand]
    exact ha hFG (ha (q_scale hc hG e) (ha (q_scale hc hF d) (hc (e && d))))
  obtain ⟨a, b, hab, hbb, he⟩ := small _ hquad hsize
  refine ⟨a, b, d, e, e && d, hab, hbb, ?_⟩
  rw [← he]
  funext x
  simp only [cell, mul, plus, scale]
  cases e <;> cases d <;> cases F x <;> cases G x <;> rfl

def interpolate (c00 c10 c01 s t : Bool) : Bool :=
  xor c00 (xor (s && xor c00 c10) (t && xor c00 c01))

private theorem interpolate00 (a b c : Bool) :
    interpolate a b c false false = a := by cases a <;> cases b <;> cases c <;> rfl
private theorem interpolate10 (a b c : Bool) :
    interpolate a b c true false = b := by cases a <;> cases b <;> cases c <;> rfl
private theorem interpolate01 (a b c : Bool) :
    interpolate a b c false true = c := by cases a <;> cases b <;> cases c <;> rfl

/-- Three rank-two fibers sharing the same linear factor directions glue to
one affine product on the zero-product promise. -/
theorem three_fiber_product_gluing {Z : Type} (a b : Z → Bool)
    (F : Bool → Bool → Z → Bool)
    (a00 a10 a01 b00 b10 b01 : Bool)
    (h00 : ∀ z, F false false z = (xor (a z) a00 && xor (b z) b00))
    (h10 : ∀ z, F true false z = (xor (a z) a10 && xor (b z) b10))
    (h01 : ∀ z, F false true z = (xor (a z) a01 && xor (b z) b01)) :
    ∀ s t z, s && t = false →
      F s t z = (xor (a z) (interpolate a00 a10 a01 s t) &&
        xor (b z) (interpolate b00 b10 b01 s t)) := by
  intro s t z hp
  cases s <;> cases t
  · simpa only [interpolate00] using h00 z
  · simpa only [interpolate01] using h01 z
  · simpa only [interpolate10] using h10 z
  · cases hp

#print axioms four_cells_partition
#print axioms small_cell
#print axioms gate_extraction_of_low_weight
#print axioms three_fiber_product_gluing
end BeyondStrassen.CompatibleQuadraticExtraction
