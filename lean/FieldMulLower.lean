import Restriction
import OptimalQuadraticPairLower
import NonsingularSpaceLower

/-! # Unconditional `2n` AND-Gate Lower Bound for Division Bilinear Maps & `GF(2^n)` Multiplication

    100% pure-kernel Lean 4.36.0 theory (zero `sorry`, zero `native_decide`, zero Mathlib,
    standard axioms `[propext, Classical.choice, Quot.sound]` only):

    1. **Abstract Division Bilinear Maps (`IsDivisionBilinear`, `division_bilinear_lower_2n`):**
       For EVERY `n ≥ 3` and EVERY bilinear map `μ : Vec n → Vec n → Vec n` over `F_2` with
       no zero divisors (not even assuming associativity or commutativity!), every nonzero
       linear functional `x ↦ ⟨c, μ(a, b)⟩` on `Vec (2 * n)` is a nondegenerate quadratic form
       (proved via finite pigeonhole `lin_inv_of_ker_trivial`). Applying
       `NonsingularSpaceLower.nonsingular_space_lower_r_plus_d` at `r = d = n` yields the
       universal unconditional lower bound **`2 * n ≤ k`** in unrestricted XOR–AND circuits!
    2. **General Polynomial-Basis `GF(2^n)` Ring Theory (`gf2nMul`):**
       Defines `gf2nMul poly` for `F_2[x] / (x^n + poly)` for all `n ≥ 1`, proves bilinearity,
       unitality, associativity, commutativity, and `gf2n_isDivisionBilinear_of_inv`.
    3. **Concrete Unconditional Field Bounds (Lower & Upper):**
       - **`GF(2^2)` (`x^2 + x + 1`):** `MC_∧(GF(2^2)) = 3` **EXACT** (`gf4_mul_lower_3`,
         `gf4_mul_upper_3`, `gf4_mul_exact_3`), proving the `r ≥ 3` threshold is **100% sharp**
         (`2 * 2 = 4 > 3`)!
       - **`GF(2^3)` (`x^3 + x + 1`):** `MC_∧(GF(2^3)) = 6` **EXACT** (`gf8_mul_lower_6`,
         `gf8_mul_upper_6`, `gf8_mul_exact_6`)!
       - **`GF(2^4)` (`x^4 + x + 1`):** `8 ≤ MC_∧(GF(2^4)) ≤ 9` (`gf16_mul_lower_8`,
         `gf16_mul_upper_9`, `gf16_mul_bounds`)!
       - **AES `GF(2^8)` (`x^8 + x^4 + x^3 + x + 1`):** `16 ≤ MC_∧(GF(2^8)) ≤ 27`
         (`gf256_aes_mul_lower_16`, `gf256_aes_mul_lower_16_pairs`, `gf256_aes_mul_upper_27`,
         `gf256_aes_mul_bounds`)! -/
namespace BeyondStrassen.FieldMulLower

open Restriction
open OptimalQuadraticPairLower
open NonsingularSpaceLower

/-! ### 1. Abstract Division Bilinear Maps over `F_2` and the Universal `2n` Lower Bound -/

/-- A bilinear map `μ : Vec n → Vec n → Vec n` over `F_2` with no nonzero zero divisors.
    Neither associativity nor commutativity is assumed: every finite-dimensional division
    algebra (in particular every finite field `GF(2^n)`) satisfies `IsDivisionBilinear`. -/
structure IsDivisionBilinear {n : Nat} (μ : Vec n → Vec n → Vec n) : Prop where
  add_left : ∀ a1 a2 b, μ (vxor a1 a2) b = vxor (μ a1 b) (μ a2 b)
  add_right : ∀ a b1 b2, μ a (vxor b1 b2) = vxor (μ a b1) (μ a b2)
  no_zero_divisors : ∀ a b, a ≠ vzero → b ≠ vzero → μ a b ≠ vzero

theorem IsDivisionBilinear.zero_left {n : Nat} {μ : Vec n → Vec n → Vec n}
    (hμ : IsDivisionBilinear μ) (b : Vec n) : μ vzero b = vzero := by
  have h := hμ.add_left vzero vzero b
  rw [vxor_self, vxor_self] at h
  exact h

theorem IsDivisionBilinear.zero_right {n : Nat} {μ : Vec n → Vec n → Vec n}
    (hμ : IsDivisionBilinear μ) (a : Vec n) : μ a vzero = vzero := by
  have h := hμ.add_right a vzero vzero
  rw [vxor_self, vxor_self] at h
  exact h

/-- First `n` coordinates of `x : Vec (2 * n)`. -/
def leftHalf {n : Nat} (x : Vec (2 * n)) : Vec n :=
  fun i => x ⟨i.val, by omega⟩

/-- Second `n` coordinates of `x : Vec (2 * n)`. -/
def rightHalf {n : Nat} (x : Vec (2 * n)) : Vec n :=
  fun i => x ⟨n + i.val, by omega⟩

/-- Pack `(a, b) : Vec n × Vec n` into `Vec (2 * n)`. -/
def joinVec {n : Nat} (a b : Vec n) : Vec (2 * n) :=
  fun k => if h : k.val < n then a ⟨k.val, h⟩ else b ⟨k.val - n, by omega⟩

theorem leftHalf_joinVec {n : Nat} (a b : Vec n) : leftHalf (joinVec a b) = a :=
  funext fun i => by simp [leftHalf, joinVec, i.isLt]

theorem rightHalf_joinVec {n : Nat} (a b : Vec n) : rightHalf (joinVec a b) = b :=
  funext fun i => by
    simp only [rightHalf, joinVec]
    have hnot : ¬ (n + i.val < n) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1; ext; dsimp only; omega

theorem joinVec_halves {n : Nat} (x : Vec (2 * n)) : joinVec (leftHalf x) (rightHalf x) = x :=
  funext fun k => by
    simp only [joinVec, leftHalf, rightHalf]
    split
    · rfl
    · rename_i hge; congr 1; ext; dsimp only; omega

theorem leftHalf_zero {n : Nat} : leftHalf (vzero : Vec (2 * n)) = vzero := rfl
theorem rightHalf_zero {n : Nat} : rightHalf (vzero : Vec (2 * n)) = vzero := rfl

theorem leftHalf_xor {n : Nat} (u v : Vec (2 * n)) :
    leftHalf (vxor u v) = vxor (leftHalf u) (leftHalf v) := rfl

theorem rightHalf_xor {n : Nat} (u v : Vec (2 * n)) :
    rightHalf (vxor u v) = vxor (rightHalf u) (rightHalf v) := rfl

/-- The `i`-th output bit of `μ(a, b)` on packed inputs `Vec (2 * n)`. -/
def mulOut {n : Nat} (μ : Vec n → Vec n → Vec n) (i : Fin n) (x : Vec (2 * n)) : Bool :=
  μ (leftHalf x) (rightHalf x) i

/-- The linear functional `x ↦ ⟨c, μ(a, b)⟩` on packed inputs `Vec (2 * n)`. -/
def mulForm {n : Nat} (μ : Vec n → Vec n → Vec n) (c : Vec n) (x : Vec (2 * n)) : Bool :=
  vdot c (μ (leftHalf x) (rightHalf x))

theorem mulForm_eq_xorFin {n : Nat} (μ : Vec n → Vec n → Vec n) (c : Vec n) :
    mulForm μ c = fun x => xorFin n (fun i => c i && mulOut μ i x) := rfl

theorem mulOut_eq_mulForm_vbasis {n : Nat} (μ : Vec n → Vec n → Vec n) (i : Fin n) :
    mulOut μ i = mulForm μ (vbasis i) :=
  funext fun x => (vdot_vbasis_left i (μ (leftHalf x) (rightHalf x))).symm

/-- Exact alternating polar form of `mulForm μ c`. -/
theorem polar_mulForm {n : Nat} {μ : Vec n → Vec n → Vec n} (hμ : IsDivisionBilinear μ)
    (c : Vec n) (u v : Vec (2 * n)) :
    polar (mulForm μ c) u v =
      xor (vdot c (μ (leftHalf u) (rightHalf v))) (vdot c (μ (leftHalf v) (rightHalf u))) := by
  simp only [polar, mulForm, leftHalf_zero, rightHalf_zero, leftHalf_xor, rightHalf_xor,
    hμ.zero_left, vdot_zero_right, Bool.false_xor,
    hμ.add_left, hμ.add_right, vdot_xor_right]
  generalize vdot c (μ (leftHalf u) (rightHalf u)) = a
  generalize vdot c (μ (leftHalf v) (rightHalf v)) = b
  generalize vdot c (μ (leftHalf u) (rightHalf v)) = d
  generalize vdot c (μ (leftHalf v) (rightHalf u)) = e
  cases a <;> cases b <;> cases d <;> cases e <;> rfl

theorem mulForm_isQuadratic {n : Nat} {μ : Vec n → Vec n → Vec n}
    (hμ : IsDivisionBilinear μ) (c : Vec n) : IsQuadratic (mulForm μ c) := by
  refine ⟨fun u1 u2 v => ?_⟩
  simp only [polar_mulForm hμ, leftHalf_xor, rightHalf_xor, hμ.add_left, hμ.add_right, vdot_xor_right]
  generalize vdot c (μ (leftHalf u1) (rightHalf v)) = a1
  generalize vdot c (μ (leftHalf u2) (rightHalf v)) = a2
  generalize vdot c (μ (leftHalf v) (rightHalf u1)) = b1
  generalize vdot c (μ (leftHalf v) (rightHalf u2)) = b2
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

theorem mulOut_isQuadratic {n : Nat} {μ : Vec n → Vec n → Vec n}
    (hμ : IsDivisionBilinear μ) (i : Fin n) : IsQuadratic (mulOut μ i) := by
  rw [mulOut_eq_mulForm_vbasis]
  exact mulForm_isQuadratic hμ (vbasis i)

/-- **Core Algebra Lemma (`mulForm_nondegenerate`):**
    For EVERY division bilinear map `μ` over `F_2` and EVERY nonzero functional `c ≠ vzero`,
    the quadratic form `x ↦ ⟨c, μ(a, b)⟩` on `Vec (2 * n)` is `Nondegenerate`! -/
theorem mulForm_nondegenerate {n : Nat} {μ : Vec n → Vec n → Vec n}
    (hμ : IsDivisionBilinear μ) {c : Vec n} (hc : c ≠ vzero) :
    Nondegenerate (mulForm μ c) := by
  obtain ⟨k0, hk0⟩ := exists_true_of_ne_vzero hc
  intro v hv
  by_cases hva : leftHalf v ≠ vzero
  · -- Left multiplication by `leftHalf v` is injective on finite `Vec n`, hence surjective!
    have hker : ∀ b : Vec n, μ (leftHalf v) b = vzero → b = vzero := by
      intro b hb
      by_cases hbnz : b = vzero
      · exact hbnz
      · exact absurd hb (hμ.no_zero_divisors (leftHalf v) b hva hbnz)
    obtain ⟨A, hMA, _, _, _⟩ := lin_inv_of_ker_trivial (fun b => μ (leftHalf v) b)
      (hμ.add_right (leftHalf v)) hker
    refine ⟨joinVec vzero (A (vbasis k0)), ?_⟩
    rw [polar_mulForm hμ, leftHalf_joinVec, rightHalf_joinVec,
      hμ.zero_left, vdot_zero_right, Bool.false_xor, hMA, vdot_vbasis_right, hk0]
  · -- Then `rightHalf v ≠ vzero`, so right multiplication by `rightHalf v` is surjective!
    have hvb : rightHalf v ≠ vzero := by
      intro hvb0
      apply hv
      rw [← joinVec_halves v]
      have hva0 : leftHalf v = vzero := Classical.byContradiction hva
      rw [hva0, hvb0]
      funext k; simp [joinVec, vzero]
    have hker : ∀ a : Vec n, μ a (rightHalf v) = vzero → a = vzero := by
      intro a ha
      by_cases hanz : a = vzero
      · exact hanz
      · exact absurd ha (hμ.no_zero_divisors a (rightHalf v) hanz hvb)
    obtain ⟨A, hMA, _, _, _⟩ := lin_inv_of_ker_trivial (fun a => μ a (rightHalf v))
      (fun a1 a2 => hμ.add_left a1 a2 (rightHalf v)) hker
    refine ⟨joinVec (A (vbasis k0)) vzero, ?_⟩
    rw [polar_mulForm hμ, leftHalf_joinVec, rightHalf_joinVec,
      hμ.zero_right, vdot_zero_right, Bool.xor_false, hMA, vdot_vbasis_right, hk0]

/-- **FLAGSHIP UNIVERSAL THEOREM (`division_bilinear_lower_2n`):**
    For EVERY `n ≥ 3` and EVERY finite-dimensional division bilinear map `μ : Vec n → Vec n → Vec n`
    over `F_2` (in particular EVERY finite field multiplication `GF(2^n) × GF(2^n) → GF(2^n)`!),
    ANY unrestricted Boolean XOR–AND circuit computing `μ` requires at least **`2 * n` AND gates**! -/
theorem division_bilinear_lower_2n {n k : Nat} (hn : 3 ≤ n)
    {μ : Vec n → Vec n → Vec n} (hμ : IsDivisionBilinear μ)
    (p : Program k (vecInputs (2 * n)) (fun h => ∃ i : Fin n, h = mulOut μ i)) :
    2 * n ≤ k := by
  have hle : n + n ≤ k :=
    nonsingular_space_lower_r_plus_d (r := n) (d := n) hn (by omega)
      (mulOut μ) (mulOut_isQuadratic hμ)
      (fun c ⟨i0, hi0⟩ => mulForm_nondegenerate hμ (fun heq => by
        have := congrFun heq i0; simp [vzero, hi0] at this))
      p
  omega

/-- Input family on pairs `(a, b) : Vec n × Vec n`. -/
def pairInputs (n : Nat) : Family (Vec n × Vec n) :=
  fun f => (∃ i : Fin n, f = fun p => p.1 i) ∨ (∃ j : Fin n, f = fun p => p.2 j)

/-- Output family of `μ(a, b)` on pairs `(a, b) : Vec n × Vec n`. -/
def pairMulOutputs {n : Nat} (μ : Vec n → Vec n → Vec n) : Family (Vec n × Vec n) :=
  fun f => ∃ i : Fin n, f = fun p => μ p.1 p.2 i

/-- Pair-domain version of `division_bilinear_lower_2n` directly on `Vec n × Vec n`. -/
theorem division_bilinear_lower_2n_pairs {n k : Nat} (hn : 3 ≤ n)
    {μ : Vec n → Vec n → Vec n} (hμ : IsDivisionBilinear μ)
    (p : Program k (pairInputs n) (pairMulOutputs μ)) :
    2 * n ≤ k := by
  let split : Vec (2 * n) → Vec n × Vec n := fun x => (leftHalf x, rightHalf x)
  have hpull : Program k (vecInputs (2 * n)) (image split (pairMulOutputs μ)) := by
    refine programPull p split ?_
    rintro f (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact .base _ ⟨⟨i.val, by omega⟩, rfl⟩
    · exact .base _ ⟨⟨n + j.val, by omega⟩, rfl⟩
  have hp' : Program k (vecInputs (2 * n)) (fun h => ∃ i : Fin n, h = mulOut μ i) :=
    decode hpull (by rintro _ ⟨i, rfl⟩; exact .base _ ⟨fun p => μ p.1 p.2 i, ⟨i, rfl⟩, rfl⟩)
  exact division_bilinear_lower_2n hn hμ hp'

/-- At `n = 2`, every division bilinear map requires at least `3` AND gates (sharp, matching Karatsuba). -/
theorem division_bilinear_lower_3_at_2 {k : Nat}
    {μ : Vec 2 → Vec 2 → Vec 2} (hμ : IsDivisionBilinear μ)
    (p : Program k (vecInputs 4) (fun h => ∃ i : Fin 2, h = mulOut μ i)) :
    3 ≤ k := by
  let f0 := mulOut μ ⟨0, by decide⟩
  let f1 := mulOut μ ⟨1, by decide⟩
  have hnd0 : Nondegenerate f0 := by
    rw [show f0 = mulForm μ (vbasis ⟨0, by decide⟩) from mulOut_eq_mulForm_vbasis μ _]
    exact mulForm_nondegenerate hμ (fun h => by have := congrFun h ⟨0, by decide⟩; simp [vbasis, vzero] at this)
  have hnd1 : Nondegenerate f1 := by
    rw [show f1 = mulForm μ (vbasis ⟨1, by decide⟩) from mulOut_eq_mulForm_vbasis μ _]
    exact mulForm_nondegenerate hμ (fun h => by have := congrFun h ⟨1, by decide⟩; simp [vbasis, vzero] at this)
  have hnd01 : Nondegenerate (plus f0 f1) := by
    have heq : plus f0 f1 = mulForm μ (fun _ => true) := funext fun x => by
      simp [plus, f0, f1, mulForm, mulOut, vdot, xorFin]
    rw [heq]
    exact mulForm_nondegenerate hμ (fun h => by have := congrFun h ⟨0, by decide⟩; simp [vzero] at this)
  have p2 : Program k (vecInputs 4) (fun h => h = f0 ∨ h = f1) := by
    refine decode p ?_
    rintro h (rfl | rfl)
    · exact .base _ ⟨⟨0, by decide⟩, rfl⟩
    · exact .base _ ⟨⟨1, by decide⟩, rfl⟩
  exact nonsingular_pair_lower_r_plus_1 (r := 2) (by omega)
    (mulOut_isQuadratic hμ ⟨0, by decide⟩) hnd0 hnd1 hnd01 p2

/-! ### 2. Polynomial-Basis `GF(2^n)` Multiplication `gf2nMul` and Universal Ring Laws -/

/-- Multiplicative identity `1 = x^0` in `F_2[x] / (x^(m+1) + poly)`. -/
def gfOne {m : Nat} : Vec (m + 1) := vbasis ⟨0, Nat.zero_lt_succ m⟩

/-- Multiplication by `x` modulo `x^(m+1) + poly` (companion-matrix shift). -/
def shiftX {m : Nat} (poly : Vec (m + 1)) (v : Vec (m + 1)) : Vec (m + 1) :=
  fun i =>
    let top := v ⟨m, Nat.lt_succ_self m⟩
    let shifted := if h : i.val = 0 then false else v ⟨i.val - 1, by omega⟩
    xor shifted (top && poly i)

/-- Multiplication by `x^k` modulo `x^(m+1) + poly`. -/
def shiftXIter {m : Nat} (poly : Vec (m + 1)) : Nat → Vec (m + 1) → Vec (m + 1)
  | 0, v => v
  | k + 1, v => shiftX poly (shiftXIter poly k v)

/-- Polynomial-basis multiplication `a(x) · b(x) mod (x^(m+1) + ∑ poly_i x^i)` over `F_2`. -/
def gf2nMul {m : Nat} (poly : Vec (m + 1)) (a b : Vec (m + 1)) : Vec (m + 1) :=
  vxorFin (m + 1) (fun i => vscale (a i) (shiftXIter poly i.val b))

theorem shiftX_zero {m : Nat} (poly : Vec (m + 1)) : shiftX poly vzero = vzero :=
  funext fun i => by
    simp only [shiftX, vzero, Bool.false_and, Bool.xor_false]
    split <;> rfl

theorem shiftX_xor {m : Nat} (poly : Vec (m + 1)) (u v : Vec (m + 1)) :
    shiftX poly (vxor u v) = vxor (shiftX poly u) (shiftX poly v) :=
  funext fun i => by
    simp only [shiftX, vxor]
    split
    · cases u ⟨m, Nat.lt_succ_self m⟩ <;> cases v ⟨m, Nat.lt_succ_self m⟩ <;> cases poly i <;> rfl
    · cases u ⟨i.val - 1, by omega⟩ <;> cases v ⟨i.val - 1, by omega⟩ <;>
      cases u ⟨m, Nat.lt_succ_self m⟩ <;> cases v ⟨m, Nat.lt_succ_self m⟩ <;> cases poly i <;> rfl

theorem shiftXIter_zero {m : Nat} (poly : Vec (m + 1)) (k : Nat) :
    shiftXIter poly k vzero = vzero := by
  induction k with
  | zero => rfl
  | succ k ih => simp [shiftXIter, ih, shiftX_zero]

theorem shiftXIter_xor {m : Nat} (poly : Vec (m + 1)) (k : Nat) (u v : Vec (m + 1)) :
    shiftXIter poly k (vxor u v) = vxor (shiftXIter poly k u) (shiftXIter poly k v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [shiftXIter, ih, shiftX_xor]

theorem shiftXIter_add {m : Nat} (poly : Vec (m + 1)) (j k : Nat) (v : Vec (m + 1)) :
    shiftXIter poly (j + k) v = shiftXIter poly j (shiftXIter poly k v) := by
  induction j with
  | zero => simp [shiftXIter]
  | succ j ih =>
    have h : (j + 1) + k = (j + k) + 1 := by omega
    rw [h, shiftXIter, ih]; rfl

theorem shiftXIter_shiftX {m : Nat} (poly : Vec (m + 1)) (k : Nat) (v : Vec (m + 1)) :
    shiftXIter poly k (shiftX poly v) = shiftX poly (shiftXIter poly k v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [shiftXIter, ih]

theorem shiftX_vbasis_lt {m : Nat} (poly : Vec (m + 1)) (i : Nat) (hi : i < m) :
    shiftX poly (vbasis ⟨i, by omega⟩) = vbasis ⟨i + 1, by omega⟩ :=
  funext fun j => by
    simp only [shiftX, vbasis]
    have htop : (⟨i, by omega⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    simp only [htop, decide_false, Bool.false_and, Bool.xor_false]
    split
    · rename_i hj0
      have hne : (⟨i + 1, by omega⟩ : Fin (m + 1)) ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simp [hne]
    · rename_i hj0
      by_cases hEq : i + 1 = j.val
      · have h1 : (⟨i, by omega⟩ : Fin (m + 1)) = ⟨j.val - 1, by omega⟩ := by ext; dsimp only; omega
        have h2 : (⟨i + 1, by omega⟩ : Fin (m + 1)) = j := by ext; dsimp only; omega
        simp [h1, h2]
      · have h1 : (⟨i, by omega⟩ : Fin (m + 1)) ≠ ⟨j.val - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        have h2 : (⟨i + 1, by omega⟩ : Fin (m + 1)) ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        simp [h1, h2]

theorem shiftX_vbasis_last {m : Nat} (poly : Vec (m + 1)) :
    shiftX poly (vbasis ⟨m, Nat.lt_succ_self m⟩) = poly :=
  funext fun j => by
    simp only [shiftX, vbasis, decide_true, Bool.true_and]
    split
    · simp
    · rename_i hj0
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ ⟨j.val - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simp [hne]

theorem shiftXIter_gfOne_lt {m : Nat} (poly : Vec (m + 1)) (i : Nat) (hi : i < m + 1) :
    shiftXIter poly i gfOne = vbasis ⟨i, hi⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [shiftXIter]
    rw [ih (by omega)]
    exact shiftX_vbasis_lt poly i (by omega)

theorem shiftXIter_gfOne_top {m : Nat} (poly : Vec (m + 1)) :
    shiftXIter poly (m + 1) gfOne = poly := by
  simp only [shiftXIter]
  rw [shiftXIter_gfOne_lt poly m (Nat.lt_succ_self m)]
  exact shiftX_vbasis_last poly

theorem vxorFin_xor {m n : Nat} (F G : Fin n → Vec m) :
    vxorFin n (fun i => vxor (F i) (G i)) = vxor (vxorFin n F) (vxorFin n G) :=
  funext fun k => xorFin_xor n (fun i => F i k) (fun i => G i k)

theorem vscale_xor_left {m : Nat} (b1 b2 : Bool) (v : Vec m) :
    vscale (xor b1 b2) v = vxor (vscale b1 v) (vscale b2 v) :=
  funext fun k => by simp only [vscale, vxor]; cases b1 <;> cases b2 <;> cases v k <;> rfl

theorem vscale_xor_right {m : Nat} (b : Bool) (u v : Vec m) :
    vscale b (vxor u v) = vxor (vscale b u) (vscale b v) :=
  funext fun k => by simp only [vscale, vxor]; cases b <;> cases u k <;> cases v k <;> rfl

theorem gf2nMul_add_left {m : Nat} (poly : Vec (m + 1)) (a1 a2 b : Vec (m + 1)) :
    gf2nMul poly (vxor a1 a2) b = vxor (gf2nMul poly a1 b) (gf2nMul poly a2 b) := by
  simp only [gf2nMul, vxor, vscale_xor_left]
  exact vxorFin_xor _ _

theorem gf2nMul_add_right {m : Nat} (poly : Vec (m + 1)) (a b1 b2 : Vec (m + 1)) :
    gf2nMul poly a (vxor b1 b2) = vxor (gf2nMul poly a b1) (gf2nMul poly a b2) := by
  simp only [gf2nMul]
  rw [vxorFin_congr fun i => by rw [shiftXIter_xor, vscale_xor_right]]
  exact vxorFin_xor _ _

theorem gf2nMul_zero_left {m : Nat} (poly : Vec (m + 1)) (b : Vec (m + 1)) :
    gf2nMul poly vzero b = vzero := by
  simp only [gf2nMul, vzero, vscale_false]
  exact vxorFin_zero (m + 1)

theorem gf2nMul_zero_right {m : Nat} (poly : Vec (m + 1)) (a : Vec (m + 1)) :
    gf2nMul poly a vzero = vzero := by
  have h := gf2nMul_add_right poly a vzero vzero
  rw [vxor_self, vxor_self] at h
  exact h

theorem gf2nMul_vbasis_left {m : Nat} (poly : Vec (m + 1)) (i : Fin (m + 1)) (b : Vec (m + 1)) :
    gf2nMul poly (vbasis i) b = shiftXIter poly i.val b := by
  simp only [gf2nMul]
  rw [vxorFin_single i]
  · simp [vbasis, vscale_true]
  · intro j hji
    have hne : i ≠ j := fun h => hji h.symm
    simp [vbasis, hne, vscale_false]

theorem gf2nMul_one_left {m : Nat} (poly : Vec (m + 1)) (b : Vec (m + 1)) :
    gf2nMul poly gfOne b = b := by
  rw [gfOne, gf2nMul_vbasis_left]; rfl

theorem gf2nMul_one_right {m : Nat} (poly : Vec (m + 1)) (a : Vec (m + 1)) :
    gf2nMul poly a gfOne = a := by
  simp only [gf2nMul]
  rw [vxorFin_congr fun i => by rw [shiftXIter_gfOne_lt poly i.val i.isLt]]
  exact (vec_eq_vxorFin_vbasis a).symm

theorem gf2nMul_shiftX_right {m : Nat} (poly : Vec (m + 1)) (a b : Vec (m + 1)) :
    gf2nMul poly a (shiftX poly b) = shiftX poly (gf2nMul poly a b) := by
  simp only [gf2nMul]
  rw [lin_vxorFin (shiftX poly) (shiftX_xor poly) (shiftX_zero poly)]
  refine vxorFin_congr fun i => ?_
  rw [lin_vscale (shiftX poly) (shiftX_zero poly), shiftXIter_shiftX]

theorem gf2nMul_shiftXIter_right {m : Nat} (poly : Vec (m + 1)) (k : Nat) (a b : Vec (m + 1)) :
    gf2nMul poly a (shiftXIter poly k b) = shiftXIter poly k (gf2nMul poly a b) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [shiftXIter, gf2nMul_shiftX_right, ih]

theorem gf2nMul_comm {m : Nat} (poly : Vec (m + 1)) (a b : Vec (m + 1)) :
    gf2nMul poly a b = gf2nMul poly b a := by
  have hb := vec_eq_vxorFin_vbasis b
  calc gf2nMul poly a b
    _ = gf2nMul poly a (vxorFin (m + 1) (fun j => vscale (b j) (vbasis j))) := by rw [← hb]
    _ = vxorFin (m + 1) (fun j => gf2nMul poly a (vscale (b j) (vbasis j))) :=
        lin_vxorFin (gf2nMul poly a) (gf2nMul_add_right poly a) (gf2nMul_zero_right poly a) _
    _ = vxorFin (m + 1) (fun j => vscale (b j) (shiftXIter poly j.val a)) := by
        refine vxorFin_congr fun j => ?_
        rw [lin_vscale (gf2nMul poly a) (gf2nMul_zero_right poly a),
          ← shiftXIter_gfOne_lt poly j.val j.isLt, gf2nMul_shiftXIter_right, gf2nMul_one_right]
    _ = gf2nMul poly b a := rfl

theorem gf2nMul_shiftX_left {m : Nat} (poly : Vec (m + 1)) (a b : Vec (m + 1)) :
    gf2nMul poly (shiftX poly a) b = shiftX poly (gf2nMul poly a b) := by
  rw [gf2nMul_comm poly (shiftX poly a) b, gf2nMul_shiftX_right, gf2nMul_comm poly b a]

theorem gf2nMul_shiftXIter_left {m : Nat} (poly : Vec (m + 1)) (k : Nat) (a b : Vec (m + 1)) :
    gf2nMul poly (shiftXIter poly k a) b = shiftXIter poly k (gf2nMul poly a b) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [shiftXIter, gf2nMul_shiftX_left, ih]

/-- Universal associativity of `gf2nMul` for ALL `m` and ALL modulus polynomials `poly`. -/
theorem gf2nMul_assoc {m : Nat} (poly : Vec (m + 1)) (a b c : Vec (m + 1)) :
    gf2nMul poly (gf2nMul poly a b) c = gf2nMul poly a (gf2nMul poly b c) := by
  calc gf2nMul poly (gf2nMul poly a b) c
    _ = gf2nMul poly (vxorFin (m + 1) (fun i => vscale (a i) (shiftXIter poly i.val b))) c := rfl
    _ = vxorFin (m + 1) (fun i => gf2nMul poly (vscale (a i) (shiftXIter poly i.val b)) c) :=
        lin_vxorFin (fun x => gf2nMul poly x c) (fun u v => gf2nMul_add_left poly u v c)
          (gf2nMul_zero_left poly c) _
    _ = vxorFin (m + 1) (fun i => vscale (a i) (shiftXIter poly i.val (gf2nMul poly b c))) := by
        refine vxorFin_congr fun i => ?_
        rw [lin_vscale (fun x => gf2nMul poly x c) (gf2nMul_zero_left poly c),
          gf2nMul_shiftXIter_left]
    _ = gf2nMul poly a (gf2nMul poly b c) := rfl

/-- **Inverse-Witness Criterion (`gf2n_isDivisionBilinear_of_inv`):**
    If every nonzero element of `F_2[x] / (x^(m+1) + poly)` has a multiplicative inverse,
    then `gf2nMul poly` has no zero divisors and satisfies `IsDivisionBilinear`! -/
theorem gf2n_isDivisionBilinear_of_inv {m : Nat} (poly : Vec (m + 1))
    (hinv : ∀ a : Vec (m + 1), a ≠ vzero → ∃ inv : Vec (m + 1), gf2nMul poly inv a = gfOne) :
    IsDivisionBilinear (gf2nMul poly) where
  add_left := gf2nMul_add_left poly
  add_right := gf2nMul_add_right poly
  no_zero_divisors := by
    intro a b ha hb hab
    obtain ⟨inv, hia⟩ := hinv a ha
    have hb0 : b = vzero := calc
      b = gf2nMul poly gfOne b := (gf2nMul_one_left poly b).symm
      _ = gf2nMul poly (gf2nMul poly inv a) b := by rw [hia]
      _ = gf2nMul poly inv (gf2nMul poly a b) := gf2nMul_assoc poly inv a b
      _ = gf2nMul poly inv vzero := by rw [hab]
      _ = vzero := gf2nMul_zero_right poly inv
    exact hb hb0

/-! ### 3. Pure-Kernel Bit-Packed `Nat` Verifier for Finite-Field Inverses -/

/-- Unpack the low `n` bits of a natural number `x` as a `Vec n`. -/
def ofNatVec (n : Nat) (x : Nat) : Vec n := fun i => x.testBit i.val

theorem ofNatVec_zero (n : Nat) : ofNatVec n 0 = vzero :=
  funext fun i => by simp [ofNatVec, vzero]

theorem ofNatVec_xor (n x y : Nat) :
    ofNatVec n (x ^^^ y) = vxor (ofNatVec n x) (ofNatVec n y) :=
  funext fun i => by simp [ofNatVec, vxor, Nat.testBit_xor]

theorem ofNatVec_one (m : Nat) : ofNatVec (m + 1) 1 = gfOne :=
  funext fun i => by
    simp only [ofNatVec, gfOne, vbasis]
    cases hi : i.val with
    | zero =>
      have heq : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = i := by ext; exact hi.symm
      simp [heq]
    | succ k =>
      have hne : (0 : Fin (m + 1)) ≠ i := by
        intro h; have hv := congrArg Fin.val h; rw [Fin.val_zero] at hv; omega
      simp [Nat.testBit_succ]
      exact decide_eq_false hne

theorem ofNatVec_two_pow {n : Nat} (p : Fin n) : ofNatVec n (2 ^ p.val) = vbasis p :=
  funext fun i => by
    simp only [ofNatVec, vbasis, Nat.testBit_two_pow]
    by_cases h : p.val = i.val
    · have hp : p = i := Fin.ext h
      simp [hp]
    · have hp : p ≠ i := fun heq => h (congrArg Fin.val heq)
      simp [hp, h]

theorem ofVecAux_lt (n : Nat) (v : Vec n) : ofVecAux n v < 2 ^ n := by
  induction n with
  | zero => simp [ofVecAux]
  | succ n ih =>
    simp only [ofVecAux, Nat.pow_succ]
    have h := ih (fun i => v i.succ)
    cases v ⟨0, Nat.zero_lt_succ n⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem ofNatVec_ofVecAux (n : Nat) (v : Vec n) : ofNatVec n (ofVecAux n v) = v :=
  funext fun i => ofVecAux_testBit n v i.val i.isLt

theorem ofVecAux_ne_zero_of_ne_vzero {n : Nat} {v : Vec n} (hv : v ≠ vzero) :
    ofVecAux n v ≠ 0 := by
  intro h0
  apply hv
  rw [← ofNatVec_ofVecAux n v, h0, ofNatVec_zero]

/-- Bit-packed shift-by-`x` modulo `x^(m+1) + poly`. -/
def shiftXBits (m poly v : Nat) : Nat :=
  let s := (v * 2) % (2 ^ (m + 1))
  if v.testBit m then s ^^^ poly else s

/-- Bit-packed shift-and-add loop for `GF(2^(m+1))` multiplication. -/
def gfMulBitsAux (m poly : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, a, cur, acc =>
    let acc' := if a % 2 == 1 then acc ^^^ cur else acc
    gfMulBitsAux m poly k (a / 2) (shiftXBits m poly cur) acc'

/-- Bit-packed polynomial multiplication in `F_2[x] / (x^(m+1) + poly)`. -/
def gfMulBits (m poly a b : Nat) : Nat :=
  gfMulBitsAux m poly (m + 1) a b 0

theorem ofNatVec_shiftXBits (m poly v : Nat) :
    ofNatVec (m + 1) (shiftXBits m poly v) =
      shiftX (ofNatVec (m + 1) poly) (ofNatVec (m + 1) v) := by
  funext i
  simp only [shiftXBits, shiftX, ofNatVec]
  have hs : ((v * 2) % (2 ^ (m + 1))).testBit i.val =
      (if h : i.val = 0 then false else v.testBit (i.val - 1)) := by
    rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
    cases hi : i.val with
    | zero =>
      simp only [↓reduceDIte, Nat.testBit_zero]
      have : (v * 2) % 2 = 0 := by omega
      simp [this]
    | succ j =>
      simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Nat.testBit_succ]
      have : (v * 2) / 2 = v := by omega
      rw [this]
  cases htop : v.testBit m
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_false]
    exact hs
  · simp only [↓reduceIte, Bool.true_and, Nat.testBit_xor, hs]

theorem ofNatVec_gfMulBitsAux (m poly : Nat) :
    ∀ (k off a cur acc : Nat),
      ofNatVec (m + 1) (gfMulBitsAux m poly k (a / 2 ^ off) cur acc) =
        vxor (ofNatVec (m + 1) acc)
          (vxorFin k (fun j => vscale (a.testBit (off + j.val))
            (shiftXIter (ofNatVec (m + 1) poly) j.val (ofNatVec (m + 1) cur)))) := by
  intro k
  induction k with
  | zero =>
    intro off a cur acc
    simp only [gfMulBitsAux]
    have hz : vxorFin (m := m + 1) 0 (fun j => vscale (a.testBit (off + j.val))
        (shiftXIter (ofNatVec (m + 1) poly) j.val (ofNatVec (m + 1) cur))) = vzero :=
      funext fun _ => rfl
    rw [hz, vxor_zero_right]
  | succ k ih =>
    intro off a cur acc
    simp only [gfMulBitsAux]
    have hdiv : (a / 2 ^ off) / 2 = a / 2 ^ (off + 1) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    rw [hdiv]
    rw [ih (off + 1) a (shiftXBits m poly cur)]
    have hbit : ((a / 2 ^ off) % 2 == 1) = a.testBit off := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      cases hmod : (a / 2 ^ off) % 2 == 1 <;> simp_all
    rw [hbit, ofNatVec_shiftXBits]
    have hacc : ofNatVec (m + 1) (if a.testBit off = true then acc ^^^ cur else acc) =
        vxor (ofNatVec (m + 1) acc) (vscale (a.testBit off) (ofNatVec (m + 1) cur)) := by
      cases a.testBit off
      · simp [vscale_false, vxor_zero_right]
      · simp [ofNatVec_xor, vscale_true]
    rw [hacc, vxor_assoc]
    congr 1
    funext idx
    change xor (vscale (a.testBit off) (ofNatVec (m + 1) cur) idx)
        (xorFin k (fun j => vscale (a.testBit (off + 1 + j.val))
          (shiftXIter (ofNatVec (m + 1) poly) j.val (shiftX (ofNatVec (m + 1) poly) (ofNatVec (m + 1) cur))) idx)) =
      xor (vscale (a.testBit (off + 0)) (shiftXIter (ofNatVec (m + 1) poly) 0 (ofNatVec (m + 1) cur)) idx)
        (xorFin k (fun j => vscale (a.testBit (off + (j.val + 1)))
          (shiftXIter (ofNatVec (m + 1) poly) (j.val + 1) (ofNatVec (m + 1) cur)) idx))
    simp only [Nat.add_zero, shiftXIter]
    congr 1
    exact xorFin_congr fun j => by
      have hidx : off + 1 + j.val = off + (j.val + 1) := by omega
      rw [hidx, shiftXIter_shiftX]

/-- Exact soundness bridge between bit-packed `gfMulBits` and abstract `gf2nMul`. -/
theorem ofNatVec_gfMulBits (m poly a b : Nat) :
    ofNatVec (m + 1) (gfMulBits m poly a b) =
      gf2nMul (ofNatVec (m + 1) poly) (ofNatVec (m + 1) a) (ofNatVec (m + 1) b) := by
  have h := ofNatVec_gfMulBitsAux m poly (m + 1) 0 a b 0
  simp only [Nat.pow_zero, Nat.div_one, Nat.zero_add, ofNatVec_zero, vxor_zero_left] at h
  exact h

/-- Verify a contiguous chunk of inverses starting at `base`. -/
def checkChunk (m poly base : Nat) : List Nat → Bool
  | [] => true
  | b :: bs => (base == 0 || gfMulBits m poly b base == 1) && checkChunk m poly (base + 1) bs

/-- Verify `numChunks` chunks of length `chunkSize`, keeping kernel recursion depth tiny (`O(numChunks + chunkSize)`). -/
def checkAllChunks (m poly chunkSize : Nat) (chunks : Nat → List Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    ((chunks k).length == chunkSize) &&
    checkChunk m poly (k * chunkSize) (chunks k) &&
    checkAllChunks m poly chunkSize chunks k

theorem checkChunk_sound (m poly : Nat) :
    ∀ (base : Nat) (bs : List Nat),
      checkChunk m poly base bs = true →
      ∀ r < bs.length, base + r ≠ 0 → ∃ b : Nat, gfMulBits m poly b (base + r) = 1 := by
  intro base bs
  induction bs generalizing base with
  | nil => intro _ r hr; simp at hr
  | cons b bs ih =>
    intro hchk r hr hnz
    simp only [checkChunk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
    cases r with
    | zero =>
      simp only [Nat.add_zero] at hnz ⊢
      rcases hchk.1 with h0 | h1
      · exact absurd h0 hnz
      · exact ⟨b, h1⟩
    | succ r =>
      have hlt : r < bs.length := by simp at hr; omega
      have heq : base + (r + 1) = (base + 1) + r := by omega
      rw [heq] at hnz ⊢
      exact ih (base + 1) hchk.2 r hlt hnz

theorem checkAllChunks_sound (m poly chunkSize : Nat) (chunks : Nat → List Nat) :
    ∀ (numChunks : Nat),
      checkAllChunks m poly chunkSize chunks numChunks = true →
      ∀ q < numChunks, (chunks q).length = chunkSize ∧ checkChunk m poly (q * chunkSize) (chunks q) = true := by
  intro numChunks
  induction numChunks with
  | zero => intro _ q hq; omega
  | succ k ih =>
    intro hchk q hq
    simp only [checkAllChunks, Bool.and_eq_true, beq_iff_eq] at hchk
    by_cases hqk : q = k
    · subst hqk; exact hchk.1
    · exact ih hchk.2 q (by omega)

/-- Generic chunked inverse-certificate theorem for ANY `GF(2^(m+1))`. -/
theorem gf2n_isDivisionBilinear_of_chunks (m poly chunkSize numChunks : Nat)
    (chunks : Nat → List Nat)
    (hsize : numChunks * chunkSize = 2 ^ (m + 1))
    (hchk : checkAllChunks m poly chunkSize chunks numChunks = true) :
    IsDivisionBilinear (gf2nMul (ofNatVec (m + 1) poly)) := by
  refine gf2n_isDivisionBilinear_of_inv (ofNatVec (m + 1) poly) ?_
  intro a ha
  let x := ofVecAux (m + 1) a
  have hx_lt : x < 2 ^ (m + 1) := ofVecAux_lt (m + 1) a
  have hx_nz : x ≠ 0 := ofVecAux_ne_zero_of_ne_vzero ha
  have hcs_pos : 0 < chunkSize := by
    by_cases h0 : chunkSize = 0
    · rw [h0, Nat.mul_zero] at hsize
      have hpow : 0 < 2 ^ (m + 1) := Nat.pow_pos (by omega)
      omega
    · omega
  let q := x / chunkSize
  let r := x % chunkSize
  have hq_lt : q < numChunks := by
    have hmul : q * chunkSize ≤ x := by
      have := Nat.div_add_mod x chunkSize
      rw [Nat.mul_comm] at this
      dsimp only [q]
      omega
    have hlt2 : x < numChunks * chunkSize := by omega
    by_cases hge : numChunks ≤ q
    · have := Nat.mul_le_mul_right chunkSize hge
      omega
    · omega
  have hr_lt : r < chunkSize := Nat.mod_lt x hcs_pos
  have hqr : q * chunkSize + r = x := by
    have := Nat.div_add_mod x chunkSize
    rw [Nat.mul_comm] at this
    exact this
  obtain ⟨hlen, hchunk⟩ := checkAllChunks_sound m poly chunkSize chunks numChunks hchk q hq_lt
  have hnz' : q * chunkSize + r ≠ 0 := by rw [hqr]; exact hx_nz
  obtain ⟨b, hb⟩ := checkChunk_sound m poly (q * chunkSize) (chunks q) hchunk r (by omega) hnz'
  rw [hqr] at hb
  refine ⟨ofNatVec (m + 1) b, ?_⟩
  have hvec := congrArg (ofNatVec (m + 1)) hb
  rw [ofNatVec_gfMulBits, ofNatVec_one, ofNatVec_ofVecAux] at hvec
  exact hvec

/-! ### 4. Generic Depth-1 Bilinear Circuit Builder for Matching Upper Bounds -/

/-- A raw bilinear AND gate `(⟨la, a⟩) ∧ (⟨lb, b⟩)` on `Vec (2 * n)`. -/
def bilinearGate {n : Nat} (la lb : Vec n) (x : Vec (2 * n)) : Bool :=
  vdot la (leftHalf x) && vdot lb (rightHalf x)

/-- Depth-1 bilinear circuit outputs from `k` gates `(LA, LB)` and output XOR matrix `D`. -/
def bilinearOut {n k : Nat} (LA LB : Fin k → Vec n) (D : Fin n → Fin k → Bool)
    (i : Fin n) (x : Vec (2 * n)) : Bool :=
  xorFin k (fun t => D i t && bilinearGate (LA t) (LB t) x)

theorem aff_xorFin {X : Type} {B : Family X} (k : Nat) (F : Fin k → Signal X)
    (hF : ∀ t : Fin k, Aff B (F t)) :
    Aff B (fun x => xorFin k (fun t => F t x)) := by
  induction k with
  | zero => exact .konst false
  | succ k ih => exact .add (hF ⟨0, Nat.zero_lt_succ k⟩) (ih (fun t => F t.succ) (fun t => hF t.succ))

theorem aff_vdot_leftHalf {n : Nat} (a : Vec n) :
    Aff (vecInputs (2 * n)) (fun x => vdot a (leftHalf x)) := by
  refine aff_xorFin n (fun i x => a i && leftHalf x i) (fun i => ?_)
  cases a i
  · exact .konst false
  · exact .base _ ⟨⟨i.val, by omega⟩, funext fun x => by simp [leftHalf]⟩

theorem aff_vdot_rightHalf {n : Nat} (b : Vec n) :
    Aff (vecInputs (2 * n)) (fun x => vdot b (rightHalf x)) := by
  refine aff_xorFin n (fun i x => b i && rightHalf x i) (fun i => ?_)
  cases b i
  · exact .konst false
  · exact .base _ ⟨⟨n + i.val, by omega⟩, funext fun x => by simp [rightHalf]⟩

/-- Any depth-1 bilinear circuit `(LA, LB, D)` with `k` gates defines a valid `Program k`. -/
theorem bilinearCircuit_program {n k : Nat} (LA LB : Fin k → Vec n) (D : Fin n → Fin k → Bool) :
    Program k (vecInputs (2 * n)) (fun h => ∃ i : Fin n, h = bilinearOut LA LB D i) := by
  have hbuild : ∀ (rem d : Nat) (_hn : d + rem = k) (gs : Fin d → Signal (Vec (2 * n))),
      (∀ t : Fin d, gs t = bilinearGate (LA ⟨t.val, by omega⟩) (LB ⟨t.val, by omega⟩)) →
      Program rem (addWires (vecInputs (2 * n)) gs)
        (fun h => ∃ i : Fin n, h = bilinearOut LA LB D i) := by
    intro rem
    induction rem with
    | zero =>
      intro d hn gs hgs
      have hdk : d = k := by omega
      subst hdk
      refine .done ?_
      rintro _ ⟨i, rfl⟩
      refine aff_xorFin d (fun t x => D i t && bilinearGate (LA t) (LB t) x) (fun t => ?_)
      cases D i t
      · exact .konst false
      · have hmem : ∀ {m : Nat} (fs : Fin m → Signal (Vec (2 * n))) (j : Fin m),
            Aff (addWires (vecInputs (2 * n)) fs) (fs j) := by
          intro m
          induction m with
          | zero => intro _ j; exact j.elim0
          | succ m ihm =>
            intro fs j
            by_cases hj : j.val < m
            · have heq : fs j = (fun r : Fin m => fs r.castSucc) ⟨j.val, hj⟩ := rfl
              rw [heq]
              exact weaken (ihm (fun r => fs r.castSucc) ⟨j.val, hj⟩)
            · have hlast : j = ⟨m, Nat.lt_succ_self m⟩ := by ext; dsimp only; omega
              rw [hlast]
              exact .base _ (Or.inr rfl)
        have heq : (fun x => true && bilinearGate (LA t) (LB t) x) = gs t := by
          rw [hgs t]; funext x; simp
        rw [heq]
        exact hmem gs t
    | succ rem ih =>
      intro d hn gs hgs
      have hd_lt : d < k := by omega
      let td : Fin k := ⟨d, hd_lt⟩
      have haff_weaken : ∀ {m : Nat} (fs : Fin m → Signal (Vec (2 * n))) {f : Signal (Vec (2 * n))},
          Aff (vecInputs (2 * n)) f → Aff (addWires (vecInputs (2 * n)) fs) f := by
        intro m
        induction m with
        | zero => intro _ _ hf; exact hf
        | succ m ihm => intro fs f hf; exact weaken (ihm (fun r => fs r.castSucc) hf)
      refine .gate (haff_weaken gs (aff_vdot_leftHalf (LA td)))
        (haff_weaken gs (aff_vdot_rightHalf (LB td))) ?_
      let gs' : Fin (d + 1) → Signal (Vec (2 * n)) := fun t =>
        if h : t.val < d then gs ⟨t.val, h⟩ else bilinearGate (LA td) (LB td)
      have hfam : addWires (vecInputs (2 * n)) gs' =
          addWire (addWires (vecInputs (2 * n)) gs) (mul (fun x => vdot (LA td) (leftHalf x)) (fun x => vdot (LB td) (rightHalf x))) := by
        change addWire (addWires (vecInputs (2 * n)) (fun t : Fin d => gs' t.castSucc)) (gs' ⟨d, Nat.lt_succ_self d⟩) = _
        have h1 : (fun t : Fin d => gs' t.castSucc) = gs := funext fun t => by simp [gs', t.isLt]
        have h2 : gs' ⟨d, Nat.lt_succ_self d⟩ = mul (fun x => vdot (LA td) (leftHalf x)) (fun x => vdot (LB td) (rightHalf x)) := by
          simp only [gs', Nat.lt_irrefl, ↓reduceDIte]; rfl
        rw [h1, h2]
      rw [← hfam]
      refine ih (d + 1) (by omega) gs' (fun t => ?_)
      by_cases ht : t.val < d
      · simp only [gs', ht, ↓reduceDIte]; exact hgs ⟨t.val, ht⟩
      · have htd : t.val = d := by omega
        simp only [gs', ht, ↓reduceDIte, td]
        congr 2 <;> ext <;> exact htd.symm
  exact hbuild k 0 (by omega) (fun i => i.elim0) (fun i => i.elim0)

/-- Two bilinear forms `F, G : Vec n → Vec n → Bool` agree everywhere iff they agree on all basis pairs. -/
theorem bilinear_eq_of_basis {n : Nat} (F G : Vec n → Vec n → Bool)
    (hFl : ∀ a1 a2 b, F (vxor a1 a2) b = xor (F a1 b) (F a2 b))
    (hFr : ∀ a b1 b2, F a (vxor b1 b2) = xor (F a b1) (F a b2))
    (hGl : ∀ a1 a2 b, G (vxor a1 a2) b = xor (G a1 b) (G a2 b))
    (hGr : ∀ a b1 b2, G a (vxor b1 b2) = xor (G a b1) (G a b2))
    (hbasis : ∀ p q : Fin n, F (vbasis p) (vbasis q) = G (vbasis p) (vbasis q)) :
    ∀ a b : Vec n, F a b = G a b := by
  have hlin_sum : ∀ (L : Vec n → Bool),
      (∀ u v, L (vxor u v) = xor (L u) (L v)) →
      ∀ (m : Nat) (V : Fin m → Vec n), L (vxorFin m V) = xorFin m (fun i => L (V i)) := by
    intro L hL m
    have hL0 : L vzero = false := by
      have h := hL vzero vzero; rw [vxor_self] at h; cases hL : L vzero <;> simp [hL] at h ⊢
    induction m with
    | zero =>
      intro V
      have hz : vxorFin (m := n) 0 V = vzero := funext fun _ => rfl
      rw [hz, hL0]; rfl
    | succ m ih =>
      intro V
      have hs : vxorFin (m + 1) V = vxor (V ⟨0, Nat.zero_lt_succ m⟩) (vxorFin m (fun i => V i.succ)) :=
        funext fun _ => rfl
      rw [hs, hL, ih]; rfl
  have hlin_scale : ∀ (L : Vec n → Bool),
      (∀ u v, L (vxor u v) = xor (L u) (L v)) →
      ∀ (b : Bool) (v : Vec n), L (vscale b v) = (b && L v) := by
    intro L hL b v
    have hL0 : L vzero = false := by
      have h := hL vzero vzero; rw [vxor_self] at h; cases hL : L vzero <;> simp [hL] at h ⊢
    cases b
    · rw [vscale_false, hL0]; rfl
    · rw [vscale_true]; simp
  intro a b
  rw [vec_eq_vxorFin_vbasis a, vec_eq_vxorFin_vbasis b]
  rw [hlin_sum (fun x => F x _) (fun u v => hFl u v _),
      hlin_sum (fun x => G x _) (fun u v => hGl u v _)]
  refine xorFin_congr fun p => ?_
  rw [hlin_scale (fun x => F x _) (fun u v => hFl u v _),
      hlin_scale (fun x => G x _) (fun u v => hGl u v _)]
  congr 1
  rw [hlin_sum (F (vbasis p)) (hFr (vbasis p)),
      hlin_sum (G (vbasis p)) (hGr (vbasis p))]
  refine xorFin_congr fun q => ?_
  rw [hlin_scale (F (vbasis p)) (hFr (vbasis p)),
      hlin_scale (G (vbasis p)) (hGr (vbasis p)),
      hbasis p q]

/-- Computable pure-kernel check that a depth-1 bilinear circuit `(LA, LB, D)` computes `gf2nMul`
    by verifying agreement on all `(m+1) × (m+1)` basis pairs `(2^p, 2^q)`. -/
def checkBilinearNat (m poly k : Nat) (LA LB : Fin k → Nat) (D : Fin (m + 1) → Nat) : Bool :=
  allFin (m + 1) fun p =>
    allFin (m + 1) fun q =>
      let prod := gfMulBits m poly (2 ^ p.val) (2 ^ q.val)
      allFin (m + 1) fun i =>
        xorFin k (fun t => (D i).testBit t.val && ((LA t).testBit p.val && (LB t).testBit q.val)) ==
          prod.testBit i.val

/-- If `checkBilinearNat` returns `true`, the `k`-gate bilinear circuit computes `gf2nMul` exactly! -/
theorem bilinearCircuit_computes_gf2n (m poly k : Nat)
    (LA LB : Fin k → Nat) (D : Fin (m + 1) → Nat)
    (hchk : checkBilinearNat m poly k LA LB D = true) :
    Program k (vecInputs (2 * (m + 1)))
      (fun h => ∃ i : Fin (m + 1), h = mulOut (gf2nMul (ofNatVec (m + 1) poly)) i) := by
  let LAv : Fin k → Vec (m + 1) := fun t => ofNatVec (m + 1) (LA t)
  let LBv : Fin k → Vec (m + 1) := fun t => ofNatVec (m + 1) (LB t)
  let Db : Fin (m + 1) → Fin k → Bool := fun i t => (D i).testBit t.val
  have heq_out : ∀ i : Fin (m + 1),
      bilinearOut LAv LBv Db i = mulOut (gf2nMul (ofNatVec (m + 1) poly)) i := by
    intro i
    let F : Vec (m + 1) → Vec (m + 1) → Bool := fun a b =>
      xorFin k (fun t => Db i t && (vdot (LAv t) a && vdot (LBv t) b))
    let G : Vec (m + 1) → Vec (m + 1) → Bool := fun a b =>
      gf2nMul (ofNatVec (m + 1) poly) a b i
    have hFG : ∀ a b, F a b = G a b := by
      refine bilinear_eq_of_basis F G ?_ ?_ ?_ ?_ ?_
      · intro a1 a2 b; simp only [F, vdot_xor_right]; rw [← xorFin_xor]
        exact xorFin_congr fun t => by
          cases Db i t <;> cases vdot (LAv t) a1 <;> cases vdot (LAv t) a2 <;> cases vdot (LBv t) b <;> rfl
      · intro a b1 b2; simp only [F, vdot_xor_right]; rw [← xorFin_xor]
        exact xorFin_congr fun t => by
          cases Db i t <;> cases vdot (LAv t) a <;> cases vdot (LBv t) b1 <;> cases vdot (LBv t) b2 <;> rfl
      · intro a1 a2 b; simp only [G, gf2nMul_add_left, vxor]
      · intro a b1 b2; simp only [G, gf2nMul_add_right, vxor]
      · intro p q
        have h1 := allFin_true_iff.mp (allFin_true_iff.mp (allFin_true_iff.mp hchk p) q) i
        have h2 := beq_iff_eq.mp h1
        have hprod : (gfMulBits m poly (2 ^ p.val) (2 ^ q.val)).testBit i.val = G (vbasis p) (vbasis q) := by
          have hv := congrFun (ofNatVec_gfMulBits m poly (2 ^ p.val) (2 ^ q.val)) i
          rw [ofNatVec_two_pow p, ofNatVec_two_pow q] at hv
          exact hv
        rw [← hprod, ← h2]
        simp only [F, Db, LAv, LBv, vdot_vbasis_right, ofNatVec]
    funext x
    exact hFG (leftHalf x) (rightHalf x)
  have hp := bilinearCircuit_program LAv LBv Db
  exact decode hp (by rintro _ ⟨i, rfl⟩; rw [← heq_out i]; exact .base _ ⟨i, rfl⟩)

/-! ### 5. Concrete Finite Fields: `GF(2^2)`, `GF(2^3)`, `GF(2^4)`, and AES `GF(2^8)` -/

/-! #### 5.1 `GF(2^2) = F_2[x] / (x^2 + x + 1)` — EXACT `MC_∧ = 3` (Sharpness of `r ≥ 3`!) -/

def gf4Poly : Vec 2 := ofNatVec 2 3

private def gf4InvChunks : Nat → List Nat
  | 0 => [0, 1, 3, 2]
  | _ => []

theorem gf4_isDivisionBilinear : IsDivisionBilinear (gf2nMul gf4Poly) :=
  gf2n_isDivisionBilinear_of_chunks 1 3 4 1 gf4InvChunks rfl (by decide)

theorem gf4_mul_lower_3 {k : Nat}
    (p : Program k (vecInputs 4) (fun h => ∃ i : Fin 2, h = mulOut (gf2nMul gf4Poly) i)) :
    3 ≤ k :=
  division_bilinear_lower_3_at_2 gf4_isDivisionBilinear p

private def gf4KarLA : Fin 3 → Nat
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3

private def gf4KarD : Fin 2 → Nat
  | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5

/-- **Sharpness Witness (`gf4_mul_upper_3`):**
    `GF(2^2)` multiplication takes ONLY **3 AND gates** (Karatsuba), proving that our `r ≥ 3`
    threshold in `nonsingular_pair_lower_r_plus_2`, `nonsingular_space_lower_r_plus_d`, and
    `division_bilinear_lower_2n` is **100% sharp** (`2 * 2 = 4 > 3`)! -/
theorem gf4_mul_upper_3 :
    Program 3 (vecInputs 4) (fun h => ∃ i : Fin 2, h = mulOut (gf2nMul gf4Poly) i) :=
  bilinearCircuit_computes_gf2n 1 3 3 gf4KarLA gf4KarLA gf4KarD (by decide)

theorem gf4_mul_exact_3 :
    IsDivisionBilinear (gf2nMul gf4Poly) ∧
    Program 3 (vecInputs 4) (fun h => ∃ i : Fin 2, h = mulOut (gf2nMul gf4Poly) i) ∧
    (∀ k, Program k (vecInputs 4) (fun h => ∃ i : Fin 2, h = mulOut (gf2nMul gf4Poly) i) → 3 ≤ k) :=
  ⟨gf4_isDivisionBilinear, gf4_mul_upper_3, fun _ => gf4_mul_lower_3⟩

/-! #### 5.2 `GF(2^3) = F_2[x] / (x^3 + x + 1)` — EXACT `MC_∧ = 6`! -/

def gf8Poly : Vec 3 := ofNatVec 3 3

private def gf8InvChunks : Nat → List Nat
  | 0 => [0, 1, 5, 6, 7, 2, 3, 4]
  | _ => []

theorem gf8_isDivisionBilinear : IsDivisionBilinear (gf2nMul gf8Poly) :=
  gf2n_isDivisionBilinear_of_chunks 2 3 8 1 gf8InvChunks rfl (by decide)

/-- Unconditional 6-AND lower bound for `GF(2^3)` multiplication. -/
theorem gf8_mul_lower_6 {k : Nat}
    (p : Program k (vecInputs 6) (fun h => ∃ i : Fin 3, h = mulOut (gf2nMul gf8Poly) i)) :
    6 ≤ k :=
  division_bilinear_lower_2n (n := 3) (by omega) gf8_isDivisionBilinear p

private def gf8KarLA : Fin 6 → Nat
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 5 | ⟨5, _⟩ => 6

private def gf8KarD : Fin 3 → Nat
  | ⟨0, _⟩ => 39 | ⟨1, _⟩ => 41 | ⟨2, _⟩ => 19

/-- Matching 6-AND upper bound for `GF(2^3)` multiplication. -/
theorem gf8_mul_upper_6 :
    Program 6 (vecInputs 6) (fun h => ∃ i : Fin 3, h = mulOut (gf2nMul gf8Poly) i) :=
  bilinearCircuit_computes_gf2n 2 3 6 gf8KarLA gf8KarLA gf8KarD (by decide)

/-- **EXACT Multiplicative Complexity (`gf8_mul_exact_6`):** `MC_∧(GF(2^3)) = 6`! -/
theorem gf8_mul_exact_6 :
    Program 6 (vecInputs 6) (fun h => ∃ i : Fin 3, h = mulOut (gf2nMul gf8Poly) i) ∧
    (∀ k, Program k (vecInputs 6) (fun h => ∃ i : Fin 3, h = mulOut (gf2nMul gf8Poly) i) → 6 ≤ k) :=
  ⟨gf8_mul_upper_6, fun _ => gf8_mul_lower_6⟩

/-! #### 5.3 `GF(2^4) = F_2[x] / (x^4 + x + 1)` — `8 ≤ MC_∧ ≤ 9`! -/

def gf16Poly : Vec 4 := ofNatVec 4 3

private def gf16InvChunks : Nat → List Nat
  | 0 => [0, 1, 9, 14, 13, 11, 7, 6, 15, 2, 12, 5, 10, 4, 3, 8]
  | _ => []

theorem gf16_isDivisionBilinear : IsDivisionBilinear (gf2nMul gf16Poly) :=
  gf2n_isDivisionBilinear_of_chunks 3 3 16 1 gf16InvChunks rfl (by decide)

/-- Unconditional 8-AND lower bound for `GF(2^4)` multiplication. -/
theorem gf16_mul_lower_8 {k : Nat}
    (p : Program k (vecInputs 8) (fun h => ∃ i : Fin 4, h = mulOut (gf2nMul gf16Poly) i)) :
    8 ≤ k :=
  division_bilinear_lower_2n (n := 4) (by omega) gf16_isDivisionBilinear p

private def gf16KarLA : Fin 9 → Nat
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 8 | ⟨5, _⟩ => 12
  | ⟨6, _⟩ => 5 | ⟨7, _⟩ => 10 | ⟨8, _⟩ => 15

private def gf16KarD : Fin 4 → Nat
  | ⟨0, _⟩ => 155 | ⟨1, _⟩ => 165 | ⟨2, _⟩ => 99 | ⟨3, _⟩ => 495

/-- 2-level Karatsuba 9-AND upper bound for `GF(2^4)` multiplication. -/
theorem gf16_mul_upper_9 :
    Program 9 (vecInputs 8) (fun h => ∃ i : Fin 4, h = mulOut (gf2nMul gf16Poly) i) :=
  bilinearCircuit_computes_gf2n 3 3 9 gf16KarLA gf16KarLA gf16KarD (by decide)

theorem gf16_mul_bounds :
    Program 9 (vecInputs 8) (fun h => ∃ i : Fin 4, h = mulOut (gf2nMul gf16Poly) i) ∧
    (∀ k, Program k (vecInputs 8) (fun h => ∃ i : Fin 4, h = mulOut (gf2nMul gf16Poly) i) → 8 ≤ k) :=
  ⟨gf16_mul_upper_9, fun _ => gf16_mul_lower_8⟩

/-! #### 5.4 AES Field `GF(2^8) = F_2[x] / (x^8 + x^4 + x^3 + x + 1)` — `16 ≤ MC_∧ ≤ 27`! -/

/-- The AES Rijndael reduction polynomial `x^8 + x^4 + x^3 + x + 1` (`0x1b = 27`). -/
def aesPoly : Vec 8 := ofNatVec 8 27

private def aesInvChunks : Nat → List Nat
  | 0  => [0, 1, 141, 246, 203, 82, 123, 209, 232, 79, 41, 192, 176, 225, 229, 199]
  | 1  => [116, 180, 170, 75, 153, 43, 96, 95, 88, 63, 253, 204, 255, 64, 238, 178]
  | 2  => [58, 110, 90, 241, 85, 77, 168, 201, 193, 10, 152, 21, 48, 68, 162, 194]
  | 3  => [44, 69, 146, 108, 243, 57, 102, 66, 242, 53, 32, 111, 119, 187, 89, 25]
  | 4  => [29, 254, 55, 103, 45, 49, 245, 105, 167, 100, 171, 19, 84, 37, 233, 9]
  | 5  => [237, 92, 5, 202, 76, 36, 135, 191, 24, 62, 34, 240, 81, 236, 97, 23]
  | 6  => [22, 94, 175, 211, 73, 166, 54, 67, 244, 71, 145, 223, 51, 147, 33, 59]
  | 7  => [121, 183, 151, 133, 16, 181, 186, 60, 182, 112, 208, 6, 161, 250, 129, 130]
  | 8  => [131, 126, 127, 128, 150, 115, 190, 86, 155, 158, 149, 217, 247, 2, 185, 164]
  | 9  => [222, 106, 50, 109, 216, 138, 132, 114, 42, 20, 159, 136, 249, 220, 137, 154]
  | 10 => [251, 124, 46, 195, 143, 184, 101, 72, 38, 200, 18, 74, 206, 231, 210, 98]
  | 11 => [12, 224, 31, 239, 17, 117, 120, 113, 165, 142, 118, 61, 189, 188, 134, 87]
  | 12 => [11, 40, 47, 163, 218, 212, 228, 15, 169, 39, 83, 4, 27, 252, 172, 230]
  | 13 => [122, 7, 174, 99, 197, 219, 226, 234, 148, 139, 196, 213, 157, 248, 144, 107]
  | 14 => [177, 13, 214, 235, 198, 14, 207, 173, 8, 78, 215, 227, 93, 80, 30, 179]
  | 15 => [91, 35, 56, 52, 104, 70, 3, 140, 221, 156, 125, 160, 205, 26, 65, 28]
  | _  => []

/-- Pure-kernel verification that AES `GF(2^8)` has no zero divisors (255 inverses in 16 chunks). -/
theorem gf256_aes_isDivisionBilinear : IsDivisionBilinear (gf2nMul aesPoly) :=
  gf2n_isDivisionBilinear_of_chunks 7 27 16 16 aesInvChunks rfl (by decide)

/-- **FLAGSHIP AES THEOREM (`gf256_aes_mul_lower_16`):**
    Multiplying two elements of the AES finite field `GF(2^8) = F_2[x] / (x^8 + x^4 + x^3 + x + 1)`
    requires at least **16 AND gates** unconditionally in any unrestricted Boolean XOR–AND circuit! -/
theorem gf256_aes_mul_lower_16 {k : Nat}
    (p : Program k (vecInputs 16) (fun h => ∃ i : Fin 8, h = mulOut (gf2nMul aesPoly) i)) :
    16 ≤ k :=
  division_bilinear_lower_2n (n := 8) (by omega) gf256_aes_isDivisionBilinear p

/-- Pair-domain formulation of the unconditional 16-AND lower bound for AES `GF(2^8)` multiplication. -/
theorem gf256_aes_mul_lower_16_pairs {k : Nat}
    (p : Program k (pairInputs 8) (pairMulOutputs (gf2nMul aesPoly))) :
    16 ≤ k :=
  division_bilinear_lower_2n_pairs (n := 8) (by omega) gf256_aes_isDivisionBilinear p

private def aesKarLA (t : Fin 27) : Nat :=
  match t.val with
  | 0  => 1   | 1  => 2   | 2  => 3
  | 3  => 4   | 4  => 8   | 5  => 12
  | 6  => 5   | 7  => 10  | 8  => 15
  | 9  => 16  | 10 => 32  | 11 => 48
  | 12 => 64  | 13 => 128 | 14 => 192
  | 15 => 80  | 16 => 160 | 17 => 240
  | 18 => 17  | 19 => 34  | 20 => 51
  | 21 => 68  | 22 => 136 | 23 => 204
  | 24 => 85  | 25 => 170 | 26 => 255
  | _  => 0

private def aesKarD (i : Fin 8) : Nat :=
  match i.val with
  | 0 => 40399515
  | 1 => 42491045
  | 2 => 10532963
  | 3 => 36379509
  | 4 => 42898489
  | 5 => 12448279
  | 6 => 24096331
  | 7 => 134026751
  | _ => 0

/-- 3-level Karatsuba 27-AND upper bound for AES `GF(2^8)` multiplication. -/
theorem gf256_aes_mul_upper_27 :
    Program 27 (vecInputs 16) (fun h => ∃ i : Fin 8, h = mulOut (gf2nMul aesPoly) i) :=
  bilinearCircuit_computes_gf2n 7 27 27 aesKarLA aesKarLA aesKarD (by decide)

theorem gf256_aes_mul_bounds :
    Program 27 (vecInputs 16) (fun h => ∃ i : Fin 8, h = mulOut (gf2nMul aesPoly) i) ∧
    (∀ k, Program k (vecInputs 16) (fun h => ∃ i : Fin 8, h = mulOut (gf2nMul aesPoly) i) → 16 ≤ k) :=
  ⟨gf256_aes_mul_upper_27, fun _ => gf256_aes_mul_lower_16⟩

#print axioms mulForm_nondegenerate
#print axioms division_bilinear_lower_2n
#print axioms division_bilinear_lower_2n_pairs
#print axioms gf2nMul_assoc
#print axioms gf2nMul_comm
#print axioms gf4_mul_lower_3
#print axioms gf4_mul_upper_3
#print axioms gf4_mul_exact_3
#print axioms gf8_mul_lower_6
#print axioms gf8_mul_upper_6
#print axioms gf8_mul_exact_6
#print axioms gf16_mul_lower_8
#print axioms gf16_mul_upper_9
#print axioms gf16_mul_bounds
#print axioms gf256_aes_mul_lower_16
#print axioms gf256_aes_mul_lower_16_pairs
#print axioms gf256_aes_mul_upper_27
#print axioms gf256_aes_mul_bounds

end BeyondStrassen.FieldMulLower
