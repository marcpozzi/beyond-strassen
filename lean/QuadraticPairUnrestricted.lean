import QuadraticPairLower14
import ThreeByThreeLowerDecode

/-! An unconditional baseline for the specific pair. This does not prove14. -/
namespace BeyondStrassen.ThreeByThreeLower
open Restriction ThreeByThreeLowerCore

theorem pair_unrestricted_lower10 {k : Nat}
    (p : Program k inputs (outputs [123,174])) : 10 ≤ k := by
  apply cut (([123,174] : List Mask).map q) 9 (by decide) (by decide) ?_ p
  intro m h1 h2 n pp
  have hm : m = 1 ∨ m = 2 ∨ m = 3 := by
    change m < 4 at h2
    omega
  rcases hm with rfl | rfl | rfl
  · have ph := program_hp [123,174] 1 pp
    change Program n inputs (outputs [174]) at ph
    exact scalar174_lower9 ph
  · have ph := program_hp [123,174] 2 pp
    change Program n inputs (outputs [123]) at ph
    exact scalar123_lower9 ph
  · have ph := program_hp [123,174] 3 pp
    change Program n inputs (outputs [213]) at ph
    exact scalar213_lower9 ph

#print axioms pair_unrestricted_lower10
end BeyondStrassen.ThreeByThreeLower
