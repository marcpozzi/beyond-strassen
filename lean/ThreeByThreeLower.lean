import ThreeByThreeLowerCertificate
import ThreeByThreeLowerInterface

/-! Unconditional bounds in the same unrestricted matrix-circuit interface.
    The lower bound has no unproved mathematical or computational premise. -/
namespace BeyondStrassen.ThreeByThreeLower
open Restriction GeneralSharingUpper

theorem three_by_three_lower17 {k : Nat}
    (p : Program k (rectInputsN 3 3) (rectOutputsN 3 3)) : 17 ≤ k :=
  three_by_three_lower17_bits (rectangular_to_bits p)

theorem three_by_three_bounds :
    Program 21 (rectInputsN 3 3) (rectOutputsN 3 3) ∧
    ∀ k, Program k (rectInputsN 3 3) (rectOutputsN 3 3) → 17 ≤ k :=
  ⟨three_by_three_upper_21, fun _ p => three_by_three_lower17 p⟩

#print axioms three_by_three_lower17
#print axioms three_by_three_bounds
end BeyondStrassen.ThreeByThreeLower
