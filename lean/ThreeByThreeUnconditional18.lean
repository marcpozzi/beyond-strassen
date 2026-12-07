import OptimalQuadraticPairLower
import ThreeByThreeUnconditional18Cert
import ThreeByThreeLowerInterface
import GeneralSharingUpper

/-! # Unconditional 18-AND Lower Bound for Binary 3×3 Matrix Multiplication

    This module combines:
      1. `OptimalQuadraticPairLower.pair_123_174_lower11`: an unconditional pure-algebra
         proof that any unrestricted Boolean XOR–AND circuit computing the nonsingular
         quadratic pair `(q 123, q 174)` over `F_2^18` uses at least **11 AND gates**
         (a specialization of the general theorem `nonsingular_pair_lower_r_plus_2`, which
         gives `MC(f, g) ≥ r + 2` for every `r ≥ 3` and every triple of nondegenerate
         quadratic forms `f, g, f ⊕ g` on `F_2^{2r}`).
      2. `ThreeByThreeUnconditional18.three_by_three_lower18_of_pair11`: a 177-node,
         1,872-edge pure-kernel rigidity certificate lifting `11 ≤ MC(q 123, q 174)` to
         `18 ≤ MC(⟨3, 3, 3⟩)` via witnessed `GL_3(F_2) × GL_3(F_2) ⋊ Z_2` symmetry,
         private-variable elimination, and exhaustive last-gate cutting.
      3. `ThreeByThreeLower.rectangular_to_bits` and `GeneralSharingUpper.three_by_three_upper_21`:
         the canonical matrix interface pullback and the 21-AND symmetric-pair upper bound.

    Together, they prove unconditionally in pure Lean 4 kernel logic (zero `sorry`,
    zero `native_decide`, zero Mirwald–Schnorr hypothesis, standard axioms only):

        18 ≤ MC_∧(⟨3, 3, 3⟩) ≤ 21. -/
namespace BeyondStrassen.ThreeByThreeUnconditional18
open Restriction ThreeByThreeLower GeneralSharingUpper OptimalQuadraticPairLower

/-- **Unconditional 18-AND Lower Bound (18-bit matrix-product model):**
    Every unrestricted Boolean XOR–AND circuit (arbitrary depth, arbitrary nonlinear
    feedback) computing all 9 outputs of binary `3 × 3` matrix multiplication over `F_2`
    requires at least **18 AND gates**. -/
theorem three_by_three_unconditional_lower18_bits {k : Nat}
    (p : Program k inputs (outputs allMasks)) : 18 ≤ k :=
  three_by_three_lower18_of_pair11 (fun _ pp => pair_123_174_lower11 pp) p

/-- **Unconditional 18-AND Lower Bound (canonical `rectInputsN 3 3` / `rectOutputsN 3 3` interface):**
    Every unrestricted Boolean XOR–AND circuit computing `A · B` for `A, B ∈ F_2^{3 × 3}`
    requires at least **18 AND gates**. -/
theorem three_by_three_unconditional_lower18 {k : Nat}
    (p : Program k (rectInputsN 3 3) (rectOutputsN 3 3)) : 18 ≤ k :=
  three_by_three_unconditional_lower18_bits (rectangular_to_bits p)

/-- **Combined Unconditional Two-Sided Bounds for Binary `3 × 3` Matrix Multiplication:**
    `18 ≤ MC_∧(⟨3, 3, 3⟩) ≤ 21` in the unrestricted Boolean XOR–AND circuit model. -/
theorem three_by_three_unconditional_bounds :
    Program 21 (rectInputsN 3 3) (rectOutputsN 3 3) ∧
    ∀ k, Program k (rectInputsN 3 3) (rectOutputsN 3 3) → 18 ≤ k :=
  ⟨three_by_three_upper_21, fun _ p => three_by_three_unconditional_lower18 p⟩

#print axioms three_by_three_unconditional_lower18_bits
#print axioms three_by_three_unconditional_lower18
#print axioms three_by_three_unconditional_bounds

end BeyondStrassen.ThreeByThreeUnconditional18
