import QuadraticPairScalars
import QuadraticPairCounting

/-! The specific pair lower bound for depth-one circuits. The unrestricted
transfer is a visible hypothesis, not an axiom or an established theorem. -/
namespace BeyondStrassen.ThreeByThreeLower
open Restriction ThreeByThreeLowerCore QuadraticPairCounting

theorem pair_depthOne_lower14 {k : Nat}
    (h : DepthOne k inputs (q 123) (q 174)) : 14 ≤ k := by
  have he : q 213 = plus (q 123) (q 174) := q_xor 123 174
  have hf : ∀ n, Program n inputs (fun a => a = q 123) → 9 ≤ n := by
    intro n p
    have ho : outputs [123] = (fun a => a = q 123) := by
      funext a
      simp [outputs,ThreeByThreeLowerCore.Out]
    apply scalar123_lower9
    rw [ho]
    exact p
  have hg : ∀ n, Program n inputs (fun a => a = q 174) → 9 ≤ n := by
    intro n p
    have ho : outputs [174] = (fun a => a = q 174) := by
      funext a
      simp [outputs,ThreeByThreeLowerCore.Out]
    apply scalar174_lower9
    rw [ho]
    exact p
  have hs : ∀ n, Program n inputs (fun a => a = plus (q 123) (q 174)) → 9 ≤ n := by
    intro n p
    rw [← he] at p
    have ho : outputs [213] = (fun a => a = q 213) := by
      funext a
      simp [outputs,ThreeByThreeLowerCore.Out]
    apply scalar213_lower9
    rw [ho]
    exact p
  have := depthOne_pair_bound h hf hg hs
  omega

/-- The specific instance of two-output quadraticization still needed.
It allows a conversion with fewer gates as well as one with the same count. -/
def PairQuadraticization : Prop :=
  ∀ k, Program k inputs (outputs [123,174]) →
    ∃ j, j ≤ k ∧ DepthOne j inputs (q 123) (q 174)

theorem pair_lower14_of_quadraticization (h : PairQuadraticization)
    {k : Nat} (p : Program k inputs (outputs [123,174])) : 14 ≤ k := by
  obtain ⟨j,hj,hd⟩ := h k p
  have := pair_depthOne_lower14 hd
  omega

#print axioms pair_depthOne_lower14
#print axioms pair_lower14_of_quadraticization
end BeyondStrassen.ThreeByThreeLower
