import QuadraticPairUnrestricted
import ThreeByThreeLower18Certificate
import ThreeByThreeLowerInterface

/-! A coupled first-gate restriction for unrestricted circuits.

The suffix is one circuit on the entire zero set of the first product,
not two independently chosen circuits on its two operand hyperplanes.
The specific 13-gate promise bound below is an explicit, UNPROVED premise.
This file does not establish the unrestricted pair lower bound 14. -/

namespace BeyondStrassen.Restriction

def ZeroProduct {X : Type} (u v : Signal X) :=
  {x : X // mul u v x = false}

theorem zeroProduct_iff {X : Type} (u v : Signal X) (x : X) :
    mul u v x = false ↔ u x = false ∨ v x = false := by
  cases hu : u x <;> cases hv : v x <;> simp [mul, hu, hv]

/-- This saves one gate while keeping the same suffix on both branches. -/
theorem firstGateZeroProduct {X : Type} {k : Nat} {B T : Family X}
    (p : Program (k + 1) B T) :
    ∃ u v : Signal X, Aff B u ∧ Aff B v ∧
      Program k (image (Subtype.val : ZeroProduct u v → X) B)
        (image (Subtype.val : ZeroProduct u v → X) T) := by
  cases p with
  | @gate _ _ _ u v hu hv tail =>
    refine ⟨u, v, hu, hv, ?_⟩
    apply discard tail Subtype.val (fun f hf => .base _ ⟨f, hf, rfl⟩)
    have hz : pull (Subtype.val : ZeroProduct u v → X) (mul u v) =
        fun _ => false := by
      funext x
      exact x.property
    rw [hz]
    exact .konst false

/-- An affine first product can instead be removed on the original domain. -/
theorem discardAffineProduct {X : Type} {k : Nat} {B T : Family X}
    {u v : Signal X} (tail : Program k (addWire B (mul u v)) T)
    (hw : Aff B (mul u v)) : Program k B T := by
  have pp := discard tail id (C := B) (fun f hf => Aff.base f hf) hw
  apply decode pp
  intro f hf
  exact .base f ⟨f, hf, rfl⟩

end BeyondStrassen.Restriction

namespace BeyondStrassen.ThreeByThreeLower
open Restriction

/-- The stronger promise problem still to be solved. Affine products are
excluded: for example the constant-one product has an empty zero set. -/
def PairZeroProductLower13 : Prop :=
  ∀ (u v : Signal X), Aff inputs u → Aff inputs v →
    ¬ Aff inputs (mul u v) →
    ∀ k, Program k
      (image (Subtype.val : ZeroProduct u v → X) inputs)
      (image (Subtype.val : ZeroProduct u v → X) (outputs [123,174])) →
      13 ≤ k

theorem pair_lower14_of_zeroProductLower13 (h : PairZeroProductLower13)
    {k : Nat} (p : Program k inputs (outputs [123,174])) : 14 ≤ k := by
  induction k with
  | zero =>
    have := pair_unrestricted_lower10 p
    omega
  | succ k ih =>
    cases p with
    | @gate _ _ _ u v hu hv tail =>
      classical
      by_cases hw : Aff inputs (mul u v)
      · have := ih (discardAffineProduct tail hw)
        omega
      · -- Use these actual operands, so the non-affinity hypothesis is retained.
        have ps : Program k
            (image (Subtype.val : ZeroProduct u v → X) inputs)
            (image (Subtype.val : ZeroProduct u v → X) (outputs [123,174])) := by
          apply discard tail Subtype.val (fun f hf => .base _ ⟨f, hf, rfl⟩)
          have hz : pull (Subtype.val : ZeroProduct u v → X) (mul u v) =
              fun _ => false := by
            funext x
            exact x.property
          rw [hz]
          exact .konst false
        have := h u v hu hv hw k ps
        omega

theorem three_by_three_lower18_of_zeroProductLower13
    (h : PairZeroProductLower13) {k : Nat}
    (p : Program k inputs (outputs allMasks)) : 18 ≤ k := by
  exact three_by_three_lower18_of_pair14
    (fun _ pp => pair_lower14_of_zeroProductLower13 h pp) p

theorem matrix_lower18_of_zeroProductLower13
    (h : PairZeroProductLower13) {k : Nat}
    (p : Program k (GeneralSharingUpper.rectInputsN 3 3)
      (GeneralSharingUpper.rectOutputsN 3 3)) : 18 ≤ k :=
  three_by_three_lower18_of_zeroProductLower13 h (rectangular_to_bits p)

#print axioms firstGateZeroProduct
#print axioms pair_lower14_of_zeroProductLower13
#print axioms three_by_three_lower18_of_zeroProductLower13
#print axioms matrix_lower18_of_zeroProductLower13
end BeyondStrassen.ThreeByThreeLower
