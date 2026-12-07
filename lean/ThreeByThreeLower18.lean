import ThreeByThreeLower18Certificate
import ThreeByThreeLowerInterface
import QuadraticPairLower14

/-! Conditional 18-AND endpoint in the existing matrix interface.
The explicit PairQuadraticization hypothesis has NOT been proved here.
For the unconditional 17-AND endpoint, import ThreeByThreeLower. -/
namespace BeyondStrassen.ThreeByThreeLower
open Restriction GeneralSharingUpper

theorem three_by_three_lower18_of_quadraticization
    (h : PairQuadraticization) {k : Nat}
    (p : Program k (rectInputsN 3 3) (rectOutputsN 3 3)) : 18 ≤ k :=
  three_by_three_lower18_of_pair14
    (fun _ pp => pair_lower14_of_quadraticization h pp) (rectangular_to_bits p)

#check three_by_three_lower18_of_quadraticization
#print axioms three_by_three_lower18_of_quadraticization
end BeyondStrassen.ThreeByThreeLower
