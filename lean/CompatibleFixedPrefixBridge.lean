import CompatibleFixedPrefixLower
import ZeroProductCompletion

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false

/-! Coordinate and promise-domain bridges for the fixed-prefix suffix bound.
The target is the existing q174 on BitVec18. The statement concerns the
specified eight-product prefix, not arbitrary twelve-gate circuits. -/
namespace BeyondStrassen.CompatibleFixedPrefixBridge
open Restriction CompatibleBilinearCorrelation CompatibleFixedPrefixMatrices
open CompatibleFixedPrefixLower

abbrev Original := BitVec 18
def join (x : X) : Original := x.2 ++ x.1

theorem join_bit (x : X) (i : Nat) :
    (join x).getLsbD i = if i < 9 then x.1.getLsbD i else x.2.getLsbD (i-9) :=
  BitVec.getLsbD_append

private theorem bx_comm (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> rfl
local instance : Std.Associative (fun a b : Bool => a != b) := ⟨Bool.bne_assoc⟩
local instance : Std.Commutative (fun a b : Bool => a != b) := ⟨bx_comm⟩

private theorem dot_choose (c : Bool) (a b : V) :
    dot9 (if c then a else 0) b = (c && dot9 a b) := by
  cases c <;> simp [dot9_zero]

theorem target_model (x : X) : target x = ThreeByThreeLower.q 174 (join x) := by
  simp only [target,matrices,matApply,matApplyFrom,dot9_xor_left,dot_choose,dot9_zero]
  simp only [ThreeByThreeLower.q,ThreeByThreeLower.qAux,ThreeByThreeLower.port, join_bit]
  simp [dot9,dotAux,BitVec.getLsbD_ofNat,
    Bool.and_xor_distrib_left,Bool.and_xor_distrib_right,Bool.and_assoc,
    Bool.and_comm,Bool.and_left_comm,Bool.xor,
    Nat.testBit_eq_decide_div_mod_eq]
  <;> ac_rfl

def originalProduct (a b : Original) : Signal Original :=
  mul (ThreeByThreeLower.linear a) (ThreeByThreeLower.linear b)

def originalOracle (t : V) (x : Original) : Bool :=
  xor (t.getLsbD 0 && originalProduct 278 98304 x)
  (xor (t.getLsbD 1 && originalProduct 16 16384 x)
  (xor (t.getLsbD 2 && originalProduct 32 143360 x)
  (xor (t.getLsbD 3 && originalProduct 64 512 x)
  (xor (t.getLsbD 4 && originalProduct 306 110592 x)
  (xor (t.getLsbD 5 && originalProduct 8 3584 x)
  (xor (t.getLsbD 6 && originalProduct 128 4096 x)
  (xor (t.getLsbD 7 && originalProduct 256 45056 x)
       (t.getLsbD 8 && originalProduct 1 1536 x))))))))

theorem oracle_model (t : V) (x : X) : oracleSum t x = originalOracle t (join x) := by
  simp only [oracleSum,originalOracle,originalProduct,ThreeByThreeLower.linear,
    List.range_succ,List.map_append,List.map_cons,List.map_nil, List.nil_append,
    List.cons_append,ThreeByThreeLower.parity,mul,join_bit]
  simp [promise,left0,left4,dot9,dotAux,ThreeByThreeLower.parity,BitVec.getLsbD_ofNat,
    Bool.and_xor_distrib_left,Bool.and_xor_distrib_right,Bool.and_assoc,
    Bool.and_comm,Bool.and_left_comm,Bool.xor,
    Nat.testBit_eq_decide_div_mod_eq]
  <;> ac_rfl

theorem promise_model (x : X) : promise x = originalProduct 278 98304 (join x) := by
  have h := oracle_model 1 x
  simpa [originalOracle,oracleSum_one] using h


/-- Exactly the original inputs and the fixed prefix's affine oracle span. -/
def OriginalFree : Family Original := fun f =>
  ThreeByThreeLower.inputs f ∨ ∃ t : V, f = originalOracle t

private theorem dot_unit (i : Nat) (hi : i < 9) (b : V) :
    dot9 (1#9 <<< i) b = b.getLsbD i := by
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [dot9, dotAux]

theorem original_free_pull (f : Signal Original) (hf : OriginalFree f) :
    Aff Free (pull join f) := by
  rcases hf with ⟨i, hi, rfl⟩ | ⟨t, rfl⟩
  · by_cases h : i < 9
    · have he : pull join (ThreeByThreeLower.input i) = (fun x : X => x.1.getLsbD i) := by
        funext x
        simp only [pull, ThreeByThreeLower.input, join_bit, ite_eq_left h]
      rw [he]
      exact .base _ (a_only_free (fun a => a.getLsbD i))
    · have hj : i-9 < 9 := by omega
      have he : pull join (ThreeByThreeLower.input i) =
          (fun x : X => dot9 (1#9 <<< (i-9)) x.2) := by
        funext x
        simp only [pull, ThreeByThreeLower.input, join_bit, ite_eq_right h, dot_unit (i-9) hj]
      rw [he]
      exact .base _ (b_linear_free (1#9 <<< (i-9)))
  · have he : pull join (originalOracle t) = oracleSum t := by
      funext x
      exact (oracle_model t x).symm
    rw [he]
    exact .base _ (oracleSum_free t)

abbrev OriginalPromise := ZeroProduct
  (ThreeByThreeLower.linear 278) (ThreeByThreeLower.linear 98304)

/-- On the actual 18-variable promise, every unrestricted suffix after these
fixed eight products needs at least five additional AND gates. -/
theorem original_suffix_lower_five {k : Nat}
    (prog : Program k
      (image (Subtype.val : OriginalPromise → Original) OriginalFree)
      (image (Subtype.val : OriginalPromise → Original)
        (fun f => f = ThreeByThreeLower.q 174))) : 5 ≤ k := by
  obtain ⟨D, pD, dec⟩ := programLift prog (B := OriginalFree)
    (i := (Subtype.val : OriginalPromise → Original)) (by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, .base a ha, rfl⟩)
  obtain ⟨f, hf, ef⟩ := dec
    (pull (Subtype.val : OriginalPromise → Original) (ThreeByThreeLower.q 174))
    ⟨ThreeByThreeLower.q 174, rfl, rfl⟩
  have pf : Program k OriginalFree (fun a => a = f) := by
    apply decode pD
    rintro _ rfl
    exact hf
  have pp := programPull pf join original_free_pull
  apply suffix_lower_five pp (f := pull join f) ⟨f, rfl, rfl⟩
  intro x hx
  have hp : originalProduct 278 98304 (join x) = false := by
    rw [← promise_model]
    exact hx
  have he := congrFun ef (⟨join x, hp⟩ : OriginalPromise)
  change f (join x) = ThreeByThreeLower.q 174 (join x) at he
  exact he.trans (target_model x).symm

#print axioms original_suffix_lower_five

#print axioms target_model
#print axioms oracle_model
#print axioms promise_model
end BeyondStrassen.CompatibleFixedPrefixBridge
