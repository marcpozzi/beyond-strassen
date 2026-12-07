import CompatibleFixedPrefixMatrices
import BooleanPolynomialNormalize

/-! The actual fixed eight-product prefix cannot be completed in four ANDs.
The free family is deliberately enlarged: all A-only Boolean functions and
the promise product itself are free. Intermediate paid wires are unrestricted.
-/
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000
namespace BeyondStrassen.CompatibleFixedPrefixLower
open Restriction CompatibleGlobalDualNorm CompatibleBilinearCorrelation
open CompatibleFixedPrefixMatrices BooleanPolynomialNormalize

local instance : Std.Associative Bool.xor := ⟨Bool.xor_assoc⟩
local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

abbrev X := V × V

def left0 (a : V) : Bool := xor (a.getLsbD 1)
  (xor (a.getLsbD 2) (xor (a.getLsbD 4) (a.getLsbD 8)))
def left4 (a : V) : Bool := xor (a.getLsbD 1)
  (xor (a.getLsbD 4) (xor (a.getLsbD 5) (a.getLsbD 8)))

def promise (x : X) : Bool := left0 x.1 && dot9 192 x.2
def target (x : X) : Bool := dot9 (matApply (matrices 0#9) x.1) x.2

def oracleSum (t : V) (x : X) : Bool :=
  xor (t.getLsbD 0 && promise x)
  (xor (t.getLsbD 1 && x.1.getLsbD 4 && dot9 32 x.2)
  (xor (t.getLsbD 2 && x.1.getLsbD 5 && dot9 280 x.2)
  (xor (t.getLsbD 3 && x.1.getLsbD 6 && dot9 1 x.2)
  (xor (t.getLsbD 4 && left4 x.1 && dot9 216 x.2)
  (xor (t.getLsbD 5 && x.1.getLsbD 3 && dot9 7 x.2)
  (xor (t.getLsbD 6 && x.1.getLsbD 7 && dot9 8 x.2)
  (xor (t.getLsbD 7 && x.1.getLsbD 8 && dot9 88 x.2)
       (t.getLsbD 8 && x.1.getLsbD 0 && dot9 3 x.2))))))))

theorem oracleSum_zero (x : X) : oracleSum 0#9 x = false := by
  simp [oracleSum]
theorem oracleSum_one (x : X) : oracleSum 1#9 x = promise x := by
  simp [oracleSum]
theorem oracleSum_xor (t u : V) (x : X) :
    oracleSum (t ^^^ u) x = xor (oracleSum t x) (oracleSum u x) := by
  simp only [oracleSum, BitVec.getLsbD_xor, Bool.and_xor_distrib_right]
  ac_rfl

private theorem dot9_choose (c : Bool) (a b : V) :
    dot9 (if c then a else 0) b = (c && dot9 a b) := by
  cases c <;> simp [dot9_zero]

theorem matrix_oracle_identity (t : V) (x : X) :
    dot9 (matApply (matrices t) x.1) x.2 = xor (target x) (oracleSum t x) := by
  simp only [target, matrices, matApply, matApplyFrom, dot9_xor_left,
    dot9_choose, oracleSum, promise, left0, left4, BitVec.getLsbD_zero]
  simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right,
    Bool.false_and, Bool.xor_false, Bool.and_assoc, Bool.and_left_comm]
  ac_rfl

def freeSignal (t beta : V) (offset : V → Bool) (x : X) : Bool :=
  xor (offset x.1) (xor (oracleSum t x) (dot9 beta x.2))

def Free : Family X := fun f => ∃ t beta offset, f = freeSignal t beta offset

theorem a_only_free (offset : V → Bool) : Free (fun x => offset x.1) := by
  refine ⟨0, 0, offset, ?_⟩
  funext x
  simp [freeSignal, oracleSum_zero, dot9_zero]

theorem b_linear_free (beta : V) : Free (fun x => dot9 beta x.2) := by
  refine ⟨0, beta, fun _ => false, ?_⟩
  funext x
  simp [freeSignal, oracleSum_zero]

theorem oracleSum_free (t : V) : Free (oracleSum t) := by
  refine ⟨t, 0, fun _ => false, ?_⟩
  funext x
  simp [freeSignal, dot9_zero]

theorem free_aff_closed {f : Signal X} (hf : Aff Free f) : Free f := by
  induction hf with
  | base _ h => exact h
  | konst c =>
    refine ⟨0, 0, fun _ => c, ?_⟩
    funext x
    simp [freeSignal, oracleSum_zero, dot9_zero]
  | @add u v _ _ ihu ihv =>
    obtain ⟨t,b,o,rfl⟩ := ihu
    obtain ⟨s,d,p,rfl⟩ := ihv
    refine ⟨t ^^^ s, b ^^^ d, fun a => xor (o a) (p a), ?_⟩
    funext x
    simp only [freeSignal, plus, oracleSum_xor, dot9_xor_left]
    bool_polynomial

theorem free_full_bound (f : Signal X) (hf : Free f) :
    -8192 ≤ correlation pairs9 target f ∧ correlation pairs9 target f ≤ 8192 := by
  obtain ⟨t,b,o,rfl⟩ := hf
  have h := full_bilinear_bound (matrices t) o b (kernel_size_bound t)
  have he : (fun x : X => xor (target x) (freeSignal t b o x)) =
      (fun x : X => xor (o x.1) (dot9 (matApply (matrices t) x.1 ^^^ b) x.2)) := by
    funext x
    simp only [freeSignal, dot9_xor_left, matrix_oracle_identity]
    bool_polynomial
  change -8192 ≤ fullSum pairs9 (fun x => xor (target x) (freeSignal t b o x)) ∧
    fullSum pairs9 (fun x => xor (target x) (freeSignal t b o x)) ≤ 8192
  rw [he]
  exact h

theorem promise_free : Free promise := by
  refine ⟨1, 0, fun _ => false, ?_⟩
  funext x
  simp [freeSignal, oracleSum_one, dot9_zero]

def weightedCorrelation (f : Signal X) : Int :=
  correlation pairs9 target f +
  correlation pairs9 (fun x => xor (target x) (promise x)) f

theorem weighted_gate : GateFunctional weightedCorrelation := by
  intro b u v
  have h1 := correlation_gate pairs9 target b u v
  have h2 := correlation_gate pairs9 (fun x => xor (target x) (promise x)) b u v
  simp only [weightedCorrelation]
  omega

theorem free_weighted_bound (f : Signal X) (hf : Aff Free f) :
    -16384 ≤ weightedCorrelation f ∧ weightedCorrelation f ≤ 16384 := by
  have hf' := free_aff_closed hf
  have h1 := free_full_bound f hf'
  have h2 := free_full_bound (plus f promise)
    (free_aff_closed (.add hf (.base _ promise_free)))
  have he : correlation pairs9 target (plus f promise) =
      correlation pairs9 (fun x => xor (target x) (promise x)) f := by
    unfold correlation
    congr 2
    funext x
    congr 1
    simp only [plus]
    bool_polynomial
  rw [he] at h2
  simp only [weightedCorrelation]
  omega

private theorem sum_flatMap_int {Y Z : Type} (xs : List Y) (ys : Y → List Z)
    (f : Z → Int) :
    ((xs.flatMap ys).map f).sum = (xs.map (fun x => ((ys x).map f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem pairs9_length : pairs9.length = 262144 := by
  have h : ∀ xs : List V,
      (xs.flatMap (fun a => enum9.map (fun b => (a,b)))).length = xs.length * 512 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp [List.flatMap_cons, enum9_length, ih, Nat.add_mul, Nat.add_comm]
  exact (h enum9).trans (by rw [enum9_length])

private theorem sum_weighted_indicator {Y : Type} (xs : List Y) (p : Y → Bool)
    (w : Int) : (xs.map (fun x => if p x then 0 else w)).sum =
      w * (xs.countP (fun x => !p x) : Nat) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;>
      simp [hp, ih, Int.mul_add, Int.add_comm]

private theorem left0_balanced : enum9.countP (fun a => !left0 a) = 256 := by
  decide

theorem promise_full_sum : fullSum pairs9 promise = 131072 := by
  have h : ∀ a : V, (enum9.map (fun b => character (left0 a && dot9 192 b))).sum =
      if left0 a then 0 else 512 := by
    intro a
    cases ha : left0 a with
    | false =>
      simp only [Bool.false_and, character, Bool.false_eq_true, ↓reduceIte]
      have hw := walsh_zero
      simpa only [walsh, dot9_zero, character, Bool.false_eq_true, ↓reduceIte] using hw
    | true =>
      simpa only [ha, Bool.true_and, ↓reduceIte, walsh] using
        (walsh_nonzero (192 : V) (by decide))
  simp only [fullSum, pairs9, sum_flatMap_int, List.map_map, Function.comp_def, promise]
  simp only [h]
  rw [sum_weighted_indicator, left0_balanced]
  rfl

private theorem agreement_sum (xs : List X) (f : Signal X)
    (hf : ∀ x, promise x = false → f x = target x) :
    correlation xs target f +
      correlation xs (fun x => xor (target x) (promise x)) f =
      (xs.length : Int) + fullSum xs promise := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : character (xor (target x) (f x)) +
        character (xor (xor (target x) (promise x)) (f x)) =
        1 + character (promise x) := by
      cases hp : promise x with
      | false => rw [hf x hp]; cases target x <;> rfl
      | true => cases target x <;> cases f x <;> rfl
    simp only [correlation, fullSum, List.map_cons, List.sum_cons,
      List.length_cons, Int.natCast_add, Int.natCast_one] at ih ⊢
    omega

theorem weighted_agreement (f : Signal X)
    (hf : ∀ x, promise x = false → f x = target x) :
    weightedCorrelation f = 393216 := by
  have h := agreement_sum pairs9 f hf
  rw [pairs9_length, promise_full_sum] at h
  exact h

/-- The four suffix gates may interact arbitrarily and may produce arbitrary
off-promise values. They still cannot compute the target on the zero set. -/
theorem no_four_gate_suffix {T : Family X} (prog : Program 4 Free T)
    {f : Signal X} (hf : T f)
    (hagrees : ∀ x, promise x = false → f x = target x) : False := by
  have h := program_bound weighted_gate prog 16384 free_weighted_bound f hf
  have hv := weighted_agreement f hagrees
  change -262144 ≤ weightedCorrelation f ∧ weightedCorrelation f ≤ 262144 at h
  omega

/-- At least five additional gates are necessary after the recorded prefix,
even with arbitrary A-only functions also supplied free of charge. -/
theorem suffix_lower_five {k : Nat} {T : Family X} (prog : Program k Free T)
    {f : Signal X} (hf : T f)
    (hagrees : ∀ x, promise x = false → f x = target x) : 5 ≤ k := by
  by_cases hk : 5 ≤ k
  · exact hk
  · have hs : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    have hb : (2^k*16384 : Nat) ≤ 262144 := by
      rcases hs with h | h | h | h | h <;> subst k <;> decide
    have hbi : ((2^k*16384 : Nat) : Int) ≤ 262144 := by omega
    have h := program_bound weighted_gate prog 16384 free_weighted_bound f hf
    have hv := weighted_agreement f hagrees
    omega

#print axioms matrix_oracle_identity
#print axioms free_weighted_bound
#print axioms promise_full_sum
#print axioms no_four_gate_suffix
#print axioms suffix_lower_five

end BeyondStrassen.CompatibleFixedPrefixLower
