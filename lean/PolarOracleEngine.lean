import SharedTraceColCheck
import MultiElim
import GuardedErasure
import Restriction
import SharedRowColBatchLower

/-! Unified Pure-Kernel Polar + Oracle + Peel-Restrict + Symmetry + Swap-or-Collapse Engine.

    Powers the unconditional lower bounds for `O07` (2 spaces), `O05` (9 spaces),
    the single-column oracle lower bounds, and the Complete 67/67 Classification Theorem.
    Zero `sorry`, zero `native_decide`, standard axioms only. -/
namespace BeyondStrassen.PolarOracleEngine
open BeyondStrassen.SharedTraceColCert
open BeyondStrassen.SharedTraceColCheck
open BeyondStrassen.Restriction
open BeyondStrassen
open PrivateVariables

/-! ### 1. Basic `Vec n` and `oracleInputs` definitions -/

abbrev Vec (n : Nat) := Fin n → Bool

def zeroVec (n : Nat) : Vec n := fun _ => false

def xorVec {n : Nat} (x y : Vec n) : Vec n := fun i => xor (x i) (y i)

def basisVec (n : Nat) (j : Fin n) : Vec n := fun i => decide (i = j)

def natToVec (n : Nat) (v : Nat) : Vec n := fun i => bit11 v i.val

def dotVec (n : Nat) (w : Nat) (x : Vec n) : Bool :=
  (List.finRange n).foldr (fun i acc => xor (bit11 w i.val && x i) acc) false

def rawInputs (n : Nat) : Family (Vec n) := fun f => ∃ i : Fin n, f = fun x => x i

/-- `oracleInputs n P` contains all raw coordinate functions `x_i` together with
    every Boolean function `g : Vec n → Bool` that is invariant under translating by
    any direction orthogonal to every linear form `w ∈ P`.
    When `P = []`, every invariant function is constant, so `Aff (oracleInputs n []) = Aff (rawInputs n)`.
    When `P = [u, v]`, every gate `(⟨u, z⟩ ^^ c1) && (⟨v, z⟩ ^^ c2)` lies in `oracleInputs n [u, v]`. -/
def oracleInputs (n : Nat) (P : List Nat) : Family (Vec n) :=
  fun f =>
    rawInputs n f ∨
    ∀ (x v : Vec n), (∀ w ∈ P, dotVec n w v = false) → f (xorVec x v) = f x

def comb4 {X : Type} (F : Fin 4 → Signal X) (m : Nat) : Signal X :=
  fun x =>
    xor (xor (b0 m && F 0 x) (b1 m && F 1 x))
        (xor (b2 m && F 2 x) (b3 m && F 3 x))

def outFam {X : Type} (F : Fin 4 → Signal X) (gens : List Nat) : Family X :=
  fun f => ∃ g ∈ gens, f = comb4 F g

def matEvalAux (n : Nat) (x y : Vec n) : Nat → List Nat → Bool → Bool
  | _, [], acc => acc
  | i, r :: rs, acc =>
    let term := if h : i < n then x ⟨i, h⟩ && dotVec n r y else false
    matEvalAux n x y (i + 1) rs (xor acc term)

def matEval (n : Nat) (rows : List Nat) (x y : Vec n) : Bool :=
  matEvalAux n x y 0 rows false

def polEval (n : Nat) (P : Pol4Data) (m : Nat) (x y : Vec n) : Bool :=
  xor (xor (b0 m && matEval n P.p0 x y) (b1 m && matEval n P.p1 x y))
      (xor (b2 m && matEval n P.p2 x y) (b3 m && matEval n P.p3 x y))

def HasPolar4 (n : Nat) (P : Pol4Data) (F : Fin 4 → Signal (Vec n)) : Prop :=
  ∀ (b : Fin 4) (x y : Vec n),
    xor (xor (F b (xorVec x y)) (F b x)) (xor (F b y) (F b (zeroVec n))) =
    polEval n P (pow2 b.val) x y

def Pol4WF (n : Nat) (P : Pol4Data) : Prop :=
  (P.p0.length = n ∧ P.p1.length = n ∧ P.p2.length = n ∧ P.p3.length = n) ∧
  ((∀ r ∈ P.p0, r < pow2 n) ∧ (∀ r ∈ P.p1, r < pow2 n) ∧
   (∀ r ∈ P.p2, r < pow2 n) ∧ (∀ r ∈ P.p3, r < pow2 n))

def checkPol4WF (n : Nat) (P : Pol4Data) : Bool :=
  let lim := pow2 n
  (P.p0.length == n) && (P.p1.length == n) && (P.p2.length == n) && (P.p3.length == n) &&
  P.p0.all (fun r => r < lim) && P.p1.all (fun r => r < lim) &&
  P.p2.all (fun r => r < lim) && P.p3.all (fun r => r < lim)

/-! ### 2. Bit-level & `dotVec` lemmas -/

theorem pow2_eq (n : Nat) : pow2 n = 2 ^ n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
  | k + 12 => rfl

private theorem c2_props (b : Bool) (n : Nat) :
    ((if b then 1 else 0) + 2 * n) % 2 = (if b then 1 else 0) ∧
    ((if b then 1 else 0) + 2 * n) / 2 = n := by
  cases b <;> simp <;> omega

private theorem pack11_as_c2 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Bool) :
    pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =
    (if x0 then 1 else 0) + 2 * ((if x1 then 1 else 0) + 2 * ((if x2 then 1 else 0) +
    2 * ((if x3 then 1 else 0) + 2 * ((if x4 then 1 else 0) + 2 * ((if x5 then 1 else 0) +
    2 * ((if x6 then 1 else 0) + 2 * ((if x7 then 1 else 0) + 2 * ((if x8 then 1 else 0) +
    2 * ((if x9 then 1 else 0) + 2 * (if x10 then 1 else 0)))))))))) := by
  have h : ∀ (b : Bool) (c : Nat), c * (if b then 1 else 0) = if b then c else 0 := by
    intro b c; cases b <;> simp
  have h2 : ∀ (b : Bool) (c : Nat), 2 * (if b then c else 0) = if b then 2 * c else 0 := by
    intro b c; cases b <;> simp
  simp only [pack11, Nat.mul_add, h, h2, Nat.reduceMul]
  omega

private theorem b0_c2 (b : Bool) (n : Nat) : b0 ((if b then 1 else 0) + 2 * n) = b := by
  cases b <;> simp [b0] <;> omega

private theorem div2_c2 (b : Bool) (n : Nat) : ((if b then 1 else 0) + 2 * n) / 2 = n :=
  (c2_props b n).2

theorem bit11_pack11 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Bool) :
    b0 (pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) = x0 ∧
    b1 (pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) = x1 ∧
    b2 (pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) = x2 ∧
    b3 (pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) = x3 ∧
    b4 (pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) = x4 ∧
    b5 (pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) = x5 ∧
    b6 (pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) = x6 ∧
    b7 (pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) = x7 ∧
    b8 (pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) = x8 ∧
    b9 (pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) = x9 ∧
    b10 (pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) = x10 := by
  rw [pack11_as_c2]
  have hd : ∀ (a k : Nat), a / (2 * k) = (a / 2) / k := fun a k => (Nat.div_div_eq_div_mul a 2 k).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact b0_c2 x0 _
  · simp only [b1, div2_c2]; exact b0_c2 x1 _
  · change b0 (_ / 4) = x2; rw [show (4 : Nat) = 2 * 2 from rfl, hd, div2_c2, div2_c2]; exact b0_c2 x2 _
  · change b0 (_ / 8) = x3; rw [show (8 : Nat) = 2 * 4 from rfl, hd, div2_c2,
      show (4 : Nat) = 2 * 2 from rfl, hd, div2_c2, div2_c2]; exact b0_c2 x3 _
  · change b0 (_ / 16) = x4; rw [show (16 : Nat) = 2 * 8 from rfl, hd, div2_c2,
      show (8 : Nat) = 2 * 4 from rfl, hd, div2_c2, show (4 : Nat) = 2 * 2 from rfl, hd, div2_c2, div2_c2]; exact b0_c2 x4 _
  · change b0 (_ / 32) = x5; rw [show (32 : Nat) = 2 * 16 from rfl, hd, div2_c2,
      show (16 : Nat) = 2 * 8 from rfl, hd, div2_c2, show (8 : Nat) = 2 * 4 from rfl, hd, div2_c2,
      show (4 : Nat) = 2 * 2 from rfl, hd, div2_c2, div2_c2]; exact b0_c2 x5 _
  · change b0 (_ / 64) = x6; rw [show (64 : Nat) = 2 * 32 from rfl, hd, div2_c2,
      show (32 : Nat) = 2 * 16 from rfl, hd, div2_c2, show (16 : Nat) = 2 * 8 from rfl, hd, div2_c2,
      show (8 : Nat) = 2 * 4 from rfl, hd, div2_c2, show (4 : Nat) = 2 * 2 from rfl, hd, div2_c2, div2_c2]; exact b0_c2 x6 _
  · change b0 (_ / 128) = x7; rw [show (128 : Nat) = 2 * 64 from rfl, hd, div2_c2,
      show (64 : Nat) = 2 * 32 from rfl, hd, div2_c2, show (32 : Nat) = 2 * 16 from rfl, hd, div2_c2,
      show (16 : Nat) = 2 * 8 from rfl, hd, div2_c2, show (8 : Nat) = 2 * 4 from rfl, hd, div2_c2,
      show (4 : Nat) = 2 * 2 from rfl, hd, div2_c2, div2_c2]; exact b0_c2 x7 _
  · change b0 (_ / 256) = x8; rw [show (256 : Nat) = 2 * 128 from rfl, hd, div2_c2,
      show (128 : Nat) = 2 * 64 from rfl, hd, div2_c2, show (64 : Nat) = 2 * 32 from rfl, hd, div2_c2,
      show (32 : Nat) = 2 * 16 from rfl, hd, div2_c2, show (16 : Nat) = 2 * 8 from rfl, hd, div2_c2,
      show (8 : Nat) = 2 * 4 from rfl, hd, div2_c2, show (4 : Nat) = 2 * 2 from rfl, hd, div2_c2, div2_c2]; exact b0_c2 x8 _
  · change b0 (_ / 512) = x9; rw [show (512 : Nat) = 2 * 256 from rfl, hd, div2_c2,
      show (256 : Nat) = 2 * 128 from rfl, hd, div2_c2, show (128 : Nat) = 2 * 64 from rfl, hd, div2_c2,
      show (64 : Nat) = 2 * 32 from rfl, hd, div2_c2, show (32 : Nat) = 2 * 16 from rfl, hd, div2_c2,
      show (16 : Nat) = 2 * 8 from rfl, hd, div2_c2, show (8 : Nat) = 2 * 4 from rfl, hd, div2_c2,
      show (4 : Nat) = 2 * 2 from rfl, hd, div2_c2, div2_c2]; exact b0_c2 x9 _
  · change b0 (_ / 1024) = x10; rw [show (1024 : Nat) = 2 * 512 from rfl, hd, div2_c2,
      show (512 : Nat) = 2 * 256 from rfl, hd, div2_c2, show (256 : Nat) = 2 * 128 from rfl, hd, div2_c2,
      show (128 : Nat) = 2 * 64 from rfl, hd, div2_c2, show (64 : Nat) = 2 * 32 from rfl, hd, div2_c2,
      show (32 : Nat) = 2 * 16 from rfl, hd, div2_c2, show (16 : Nat) = 2 * 8 from rfl, hd, div2_c2,
      show (8 : Nat) = 2 * 4 from rfl, hd, div2_c2, show (4 : Nat) = 2 * 2 from rfl, hd, div2_c2, div2_c2]
    cases x10 <;> rfl

theorem bit11_xor4 (a b : Nat) :
    b0 (xor4 a b) = xor (b0 a) (b0 b) ∧ b1 (xor4 a b) = xor (b1 a) (b1 b) ∧
    b2 (xor4 a b) = xor (b2 a) (b2 b) ∧ b3 (xor4 a b) = xor (b3 a) (b3 b) := by
  have h : ∀ x0 x1 x2 x3 : Bool,
      b0 (pack4 x0 x1 x2 x3) = x0 ∧ b1 (pack4 x0 x1 x2 x3) = x1 ∧
      b2 (pack4 x0 x1 x2 x3) = x2 ∧ b3 (pack4 x0 x1 x2 x3) = x3 := by
    intro x0 x1 x2 x3; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide
  exact h _ _ _ _

theorem bit11_xor11 (a b i : Nat) (hi : i < 11) :
    bit11 (xor11 a b) i = xor (bit11 a i) (bit11 b i) := by
  have h := bit11_pack11 (xor (b0 a) (b0 b)) (xor (b1 a) (b1 b)) (xor (b2 a) (b2 b))
    (xor (b3 a) (b3 b)) (xor (b4 a) (b4 b)) (xor (b5 a) (b5 b)) (xor (b6 a) (b6 b))
    (xor (b7 a) (b7 b)) (xor (b8 a) (b8 b)) (xor (b9 a) (b9 b)) (xor (b10 a) (b10 b))
  match i with
  | 0 => exact h.1 | 1 => exact h.2.1 | 2 => exact h.2.2.1 | 3 => exact h.2.2.2.1
  | 4 => exact h.2.2.2.2.1 | 5 => exact h.2.2.2.2.2.1 | 6 => exact h.2.2.2.2.2.2.1
  | 7 => exact h.2.2.2.2.2.2.2.1 | 8 => exact h.2.2.2.2.2.2.2.2.1
  | 9 => exact h.2.2.2.2.2.2.2.2.2.1 | 10 => exact h.2.2.2.2.2.2.2.2.2.2
  | _ + 11 => omega

theorem bit11_pow2 (i j : Nat) (hi : i < 11) (hj : j < 11) :
    bit11 (pow2 i) j = decide (i = j) := by
  have h : ∀ a b : Fin 11, bit11 (pow2 a.val) b.val = decide (a.val = b.val) := by decide
  exact h ⟨i, hi⟩ ⟨j, hj⟩

theorem bit11_eq_false_of_lt_pow2 (n v i : Nat) (_hn : n ≤ 11) (hv : v < pow2 n) (hi : n ≤ i) :
    bit11 v i = false := by
  rw [pow2_eq] at hv
  match i with
  | 0 => simp [bit11, b0]; have : v < 1 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hi); omega
  | 1 => simp [bit11, b1]; have : v < 2 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hi); omega
  | 2 => simp [bit11, b2]; have : v < 4 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hi); omega
  | 3 => simp [bit11, b3]; have : v < 8 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hi); omega
  | 4 => simp [bit11, b4]; have : v < 16 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hi); omega
  | 5 => simp [bit11, b5]; have : v < 32 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hi); omega
  | 6 => simp [bit11, b6]; have : v < 64 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hi); omega
  | 7 => simp [bit11, b7]; have : v < 128 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hi); omega
  | 8 => simp [bit11, b8]; have : v < 256 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hi); omega
  | 9 => simp [bit11, b9]; have : v < 512 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hi); omega
  | 10 => simp [bit11, b10]; have : v < 1024 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hi); omega
  | _ + 11 => rfl

theorem pack11_reconstruct (v : Nat) (hv : v < 2048) :
    pack11 (b0 v) (b1 v) (b2 v) (b3 v) (b4 v) (b5 v) (b6 v) (b7 v) (b8 v) (b9 v) (b10 v) = v := by
  have hb : ∀ (k : Nat), (if (k % 2 == 1) = true then 1 else 0) = k % 2 := fun k => by
    by_cases h : k % 2 = 1 <;> simp [h] <;> omega
  have hstep : ∀ k : Nat, k % 2 + 2 * (k / 2) = k := fun k => by omega
  have hd : ∀ (a b : Nat), (a / b) / 2 = a / (b * 2) := fun a b => Nat.div_div_eq_div_mul a b 2
  rw [pack11_as_c2]
  have e0 : (if b0 v = true then 1 else 0) = v % 2 := hb v
  have e1 : (if b1 v = true then 1 else 0) = (v / 2) % 2 := hb (v / 2)
  have e2 : (if b2 v = true then 1 else 0) = (v / 4) % 2 := hb (v / 4)
  have e3 : (if b3 v = true then 1 else 0) = (v / 8) % 2 := hb (v / 8)
  have e4 : (if b4 v = true then 1 else 0) = (v / 16) % 2 := hb (v / 16)
  have e5 : (if b5 v = true then 1 else 0) = (v / 32) % 2 := hb (v / 32)
  have e6 : (if b6 v = true then 1 else 0) = (v / 64) % 2 := hb (v / 64)
  have e7 : (if b7 v = true then 1 else 0) = (v / 128) % 2 := hb (v / 128)
  have e8 : (if b8 v = true then 1 else 0) = (v / 256) % 2 := hb (v / 256)
  have e9 : (if b9 v = true then 1 else 0) = (v / 512) % 2 := hb (v / 512)
  have e10 : (if b10 v = true then 1 else 0) = (v / 1024) % 2 := hb (v / 1024)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  have h10 : (v / 1024) % 2 = v / 1024 := by omega
  rw [h10, ← hd v 512, hstep (v / 512), ← hd v 256, hstep (v / 256), ← hd v 128, hstep (v / 128),
      ← hd v 64, hstep (v / 64), ← hd v 32, hstep (v / 32), ← hd v 16, hstep (v / 16),
      ← hd v 8, hstep (v / 8), ← hd v 4, hstep (v / 4), ← hd v 2, hstep (v / 2), hstep v]

theorem eq_of_bit11_eq (a b : Nat) (ha : a < 2048) (hb : b < 2048)
    (h : ∀ i < 11, bit11 a i = bit11 b i) : a = b := by
  rw [← pack11_reconstruct a ha, ← pack11_reconstruct b hb]
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega); have h8 := h 8 (by omega)
  have h9 := h 9 (by omega); have h10 := h 10 (by omega)
  simp only [bit11] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem bit11_ctz11 (n w : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n) :
    ctz11 w < n ∧ bit11 w (ctz11 w) = true := by
  have hw2 : w < 2048 := Nat.lt_of_lt_of_le hw (by rw [pow2_eq]; exact Nat.pow_le_pow_right (by omega) hn)
  have hbit : bit11 w (ctz11 w) = true := by
    unfold ctz11
    cases c0 : b0 w with
    | true => simp [bit11, c0]
    | false => cases c1 : b1 w with
      | true => simp [bit11, c1]
      | false => cases c2 : b2 w with
        | true => simp [bit11, c2]
        | false => cases c3 : b3 w with
          | true => simp [bit11, c3]
          | false => cases c4 : b4 w with
            | true => simp [bit11, c4]
            | false => cases c5 : b5 w with
              | true => simp [bit11, c5]
              | false => cases c6 : b6 w with
                | true => simp [bit11, c6]
                | false => cases c7 : b7 w with
                  | true => simp [bit11, c7]
                  | false => cases c8 : b8 w with
                    | true => simp [bit11, c8]
                    | false => cases c9 : b9 w with
                      | true => simp [bit11, c9]
                      | false => cases c10 : b10 w with
                        | true => simp [bit11, c10]
                        | false =>
                          have hr := pack11_reconstruct w hw2
                          rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10] at hr
                          simp [pack11] at hr; omega
  refine ⟨?_, hbit⟩
  match Nat.lt_or_ge (ctz11 w) n with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
    have hfalse := bit11_eq_false_of_lt_pow2 n w (ctz11 w) hn hw hge
    rw [hbit] at hfalse; cases hfalse

theorem checkPol4WF_sound (n : Nat) (P : Pol4Data) (h : checkPol4WF n P = true) : Pol4WF n P := by
  simp only [checkPol4WF, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, b0⟩, b1⟩, b2⟩, b3⟩
  exact ⟨⟨h0, h1, h2, h3⟩, ⟨b0, b1, b2, b3⟩⟩

private theorem map_val_finRange (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  have hrange_succ : ∀ m, List.range (m + 1) = 0 :: (List.range m).map Nat.succ := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      calc List.range (m + 1 + 1)
          = List.range (m + 1) ++ [m + 1] := List.range_succ
        _ = (0 :: (List.range m).map Nat.succ) ++ [m + 1] := by rw [ih]
        _ = 0 :: ((List.range m).map Nat.succ ++ [m + 1]) := rfl
        _ = 0 :: (List.range m ++ [m]).map Nat.succ := by simp [List.map_append]
        _ = 0 :: (List.range (m + 1)).map Nat.succ := by rw [← List.range_succ]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map]
    have hcomp : (Fin.val ∘ Fin.succ : Fin n → Nat) = (Nat.succ ∘ Fin.val) := rfl
    rw [hcomp, ← List.map_map, ih, hrange_succ]; rfl

theorem dotVec_natToVec (n : Nat) (hn : n ≤ 11) (r w : Nat) (hr : r < pow2 n) :
    dotVec n r (natToVec n w) = dot11 r w := by
  have hfalse : ∀ i, n ≤ i → i < 11 → bit11 r i = false := fun i hni _ =>
    bit11_eq_false_of_lt_pow2 n r i hn hr hni
  have hgen : (List.finRange n).foldr (fun i acc => xor (bit11 r i.val && bit11 w i.val) acc) false =
      (List.range n).foldr (fun i acc => xor (bit11 r i && bit11 w i) acc) false := by
    rw [← map_val_finRange n, List.foldr_map]
  unfold dotVec natToVec
  rw [hgen]
  have hsplit : List.range 11 = List.range n ++ (List.range (11 - n)).map (fun j => n + j) := by
    have := @List.range_add n (11 - n); rwa [Nat.add_sub_cancel' hn] at this
  have hpad : (List.range n).foldr (fun i acc => xor (bit11 r i && bit11 w i) acc) false =
      (List.range 11).foldr (fun i acc => xor (bit11 r i && bit11 w i) acc) false := by
    rw [hsplit, List.foldr_append]
    have hz : ((List.range (11 - n)).map (fun j => n + j)).foldr
        (fun i acc => xor (bit11 r i && bit11 w i) acc) false = false := by
      rw [List.foldr_map]
      have haux : ∀ m, m ≤ 11 - n →
          (List.range m).foldr (fun j acc => xor (bit11 r (n + j) && bit11 w (n + j)) acc) false = false := by
        intro m hm; induction m with
        | zero => rfl
        | succ m ihm =>
          rw [List.range_succ, List.foldr_append]
          simp only [List.foldr_cons, List.foldr_nil, hfalse (n + m) (by omega) (by omega),
                     Bool.false_and, Bool.false_xor]
          exact ihm (by omega)
      exact haux (11 - n) (Nat.le_refl _)
    rw [hz]
  rw [hpad]
  have hr11 : List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := rfl
  rw [hr11]
  simp only [List.foldr_cons, List.foldr_nil, bit11, dot11, Bool.xor_false]

theorem dotVec_basisVec (n : Nat) (r : Nat) (j : Fin n) :
    dotVec n r (basisVec n j) = bit11 r j.val := by
  unfold dotVec basisVec
  have haux : ∀ (L : List (Fin n)), L.Nodup → j ∈ L →
      L.foldr (fun i acc => xor (bit11 r i.val && decide (i = j)) acc) false = bit11 r j.val := by
    intro L; induction L with
    | nil => intro _ hm; cases hm
    | cons a as ih =>
      intro hnd hm; rw [List.nodup_cons] at hnd
      by_cases ha : a = j
      · subst ha
        have h0 : ∀ (M : List (Fin n)), a ∉ M →
            M.foldr (fun i acc => xor (bit11 r i.val && decide (i = a)) acc) false = false := by
          intro M; induction M with
          | nil => intro _; rfl
          | cons y ys ihy =>
            intro hny; have hne : y ≠ a := fun h => hny (h ▸ .head _)
            rw [List.foldr_cons, decide_eq_false_iff_not.mpr hne, Bool.and_false, Bool.false_xor]
            exact ihy (fun h => hny (.tail _ h))
        rw [List.foldr_cons, decide_eq_true rfl, Bool.and_true, h0 as hnd.1, Bool.xor_false]
      · rcases List.mem_cons.mp hm with rfl | hmem
        · exact False.elim (ha rfl)
        · rw [List.foldr_cons, decide_eq_false_iff_not.mpr ha, Bool.and_false, Bool.false_xor]
          exact ih hnd.2 hmem
  exact haux (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j)

theorem dotVec_xor_right (n : Nat) (r : Nat) (x y : Vec n) :
    dotVec n r (xorVec x y) = xor (dotVec n r x) (dotVec n r y) := by
  unfold dotVec xorVec
  have haux : ∀ (L : List (Fin n)),
      L.foldr (fun i acc => xor (bit11 r i.val && xor (x i) (y i)) acc) false =
      xor (L.foldr (fun i acc => xor (bit11 r i.val && x i) acc) false)
          (L.foldr (fun i acc => xor (bit11 r i.val && y i) acc) false) := by
    intro L; induction L with
    | nil => rfl
    | cons a as ih =>
      rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, ih]
      generalize as.foldr (fun i acc => xor (bit11 r i.val && x i) acc) false = r1
      generalize as.foldr (fun i acc => xor (bit11 r i.val && y i) acc) false = r2
      cases bit11 r a.val <;> cases x a <;> cases y a <;> cases r1 <;> cases r2 <;> rfl
  exact haux (List.finRange n)

theorem dotVec_zero_right (n : Nat) (r : Nat) :
    dotVec n r (zeroVec n) = false := by
  unfold dotVec zeroVec
  have haux : ∀ (L : List (Fin n)),
      L.foldr (fun i acc => xor (bit11 r i.val && false) acc) false = false := by
    intro L; induction L with
    | nil => rfl
    | cons _ _ ih => rw [List.foldr_cons, Bool.and_false, Bool.false_xor, ih]
  exact haux (List.finRange n)

theorem dotVec_xor11_left (n : Nat) (hn : n ≤ 11) (a b : Nat) (x : Vec n) :
    dotVec n (xor11 a b) x = xor (dotVec n a x) (dotVec n b x) := by
  unfold dotVec
  have haux : ∀ (L : List (Fin n)),
      L.foldr (fun i acc => xor (bit11 (xor11 a b) i.val && x i) acc) false =
      xor (L.foldr (fun i acc => xor (bit11 a i.val && x i) acc) false)
          (L.foldr (fun i acc => xor (bit11 b i.val && x i) acc) false) := by
    intro L; induction L with
    | nil => rfl
    | cons i is ih =>
      rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, ih, bit11_xor11 a b i.val (by omega)]
      generalize is.foldr (fun i acc => xor (bit11 a i.val && x i) acc) false = r1
      generalize is.foldr (fun i acc => xor (bit11 b i.val && x i) acc) false = r2
      cases bit11 a i.val <;> cases bit11 b i.val <;> cases x i <;> cases r1 <;> cases r2 <;> rfl
  exact haux (List.finRange n)

theorem dotVec_aff (n : Nat) (w : Nat) : Restriction.Aff (rawInputs n) (dotVec n w) := by
  unfold dotVec
  have haux : ∀ (L : List (Fin n)),
      Restriction.Aff (rawInputs n) (fun x => L.foldr (fun i acc => xor (bit11 w i.val && x i) acc) false) := by
    intro L; induction L with
    | nil => exact .konst false
    | cons i is ih =>
      cases hbi : bit11 w i.val
      · simpa [List.foldr_cons, hbi] using ih
      · have hadd : Restriction.Aff (rawInputs n) (plus (fun x : Vec n => x i)
            (fun x : Vec n => is.foldr (fun i acc => xor (bit11 w i.val && x i) acc) false)) :=
          Restriction.Aff.add (.base _ ⟨i, rfl⟩) ih
        have heq : (fun x : Vec n => (i :: is).foldr (fun i acc => xor (bit11 w i.val && x i) acc) false) =
            plus (fun x : Vec n => x i) (fun x : Vec n => is.foldr (fun i acc => xor (bit11 w i.val && x i) acc) false) :=
          funext (fun x => by simp only [List.foldr_cons, hbi, Bool.true_and, plus])
        rwa [heq]
  exact haux (List.finRange n)

theorem xor11_lt_pow2 (n a b : Nat) (hn : n ≤ 11) (ha : a < pow2 n) (hb : b < pow2 n) :
    xor11 a b < pow2 n := by
  have hb_zero : ∀ k, n ≤ k → k < 11 → xor (bit11 a k) (bit11 b k) = false := fun k hk _ => by
    rw [bit11_eq_false_of_lt_pow2 n a k hn ha hk, bit11_eq_false_of_lt_pow2 n b k hn hb hk]; rfl
  unfold xor11 pack11
  have c0 : ∀ k, k < 11 → (if xor (bit11 a k) (bit11 b k) = true then pow2 k else 0) ≤
      if k < n then pow2 k else 0 := by
    intro k hk; by_cases hkn : k < n
    · simp only [hkn, ↓reduceIte]; cases xor (bit11 a k) (bit11 b k) <;> simp
    · have := hb_zero k (by omega) hk; simp [hkn, this]
  have e0 := c0 0 (by omega); have e1 := c0 1 (by omega); have e2 := c0 2 (by omega)
  have e3 := c0 3 (by omega); have e4 := c0 4 (by omega); have e5 := c0 5 (by omega)
  have e6 := c0 6 (by omega); have e7 := c0 7 (by omega); have e8 := c0 8 (by omega)
  have e9 := c0 9 (by omega); have e10 := c0 10 (by omega)
  simp only [bit11, pow2] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  have hsum : (if 0 < n then 1 else 0) + (if 1 < n then 2 else 0) + (if 2 < n then 4 else 0) +
      (if 3 < n then 8 else 0) + (if 4 < n then 16 else 0) + (if 5 < n then 32 else 0) +
      (if 6 < n then 64 else 0) + (if 7 < n then 128 else 0) + (if 8 < n then 256 else 0) +
      (if 9 < n then 512 else 0) + (if 10 < n then 1024 else 0) + 1 = pow2 n := by
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
    | _ + 12 => omega
  omega

theorem aff_rawInputs_form (n : Nat) (hn : n ≤ 11) {u : Signal (Vec n)}
    (hu : Restriction.Aff (rawInputs n) u) :
    ∃ (w : Nat) (c : Bool), w < pow2 n ∧ u = fun x => xor c (dotVec n w x) := by
  induction hu with
  | konst b =>
    refine ⟨0, b, by rw [pow2_eq]; exact Nat.two_pow_pos n, funext (fun x => ?_)⟩
    have hz : dotVec n 0 x = false := by
      unfold dotVec
      have haux : ∀ (L : List (Fin n)), L.foldr (fun i acc => xor (bit11 0 i.val && x i) acc) false = false := by
        intro L; induction L with
        | nil => rfl
        | cons i is ih =>
          have hb0 : bit11 0 i.val = false := by
            match i.val with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => rfl
          rw [List.foldr_cons, hb0, Bool.false_and, Bool.false_xor, ih]
      exact haux (List.finRange n)
    simp [hz]
  | base f hf =>
    obtain ⟨j, rfl⟩ := hf
    refine ⟨pow2 j.val, false, ?_, funext (fun x => ?_)⟩
    · rw [pow2_eq, pow2_eq]; exact Nat.pow_lt_pow_right (by omega) j.isLt
    · simp only [Bool.false_xor]
      unfold dotVec
      have haux : ∀ (L : List (Fin n)), L.Nodup → j ∈ L →
          L.foldr (fun i acc => xor (bit11 (pow2 j.val) i.val && x i) acc) false = x j := by
        intro L; induction L with
        | nil => intro _ hm; cases hm
        | cons a as ih =>
          intro hnd hm; rw [List.nodup_cons] at hnd
          have hb : bit11 (pow2 j.val) a.val = decide (j.val = a.val) :=
            bit11_pow2 j.val a.val (by omega) (by omega)
          by_cases ha : a = j
          · subst ha
            have h0 : ∀ (M : List (Fin n)), a ∉ M →
                M.foldr (fun i acc => xor (bit11 (pow2 a.val) i.val && x i) acc) false = false := by
              intro M; induction M with
              | nil => intro _; rfl
              | cons y ys ihy =>
                intro hny; have hne : a.val ≠ y.val := fun h => hny ((Fin.ext h.symm) ▸ .head _)
                rw [List.foldr_cons, bit11_pow2 a.val y.val (by omega) (by omega),
                    decide_eq_false_iff_not.mpr hne, Bool.false_and, Bool.false_xor]
                exact ihy (fun h => hny (.tail _ h))
            rw [List.foldr_cons, hb, decide_eq_true rfl, Bool.true_and, h0 as hnd.1, Bool.xor_false]
          · rcases List.mem_cons.mp hm with rfl | hmem
            · exact False.elim (ha rfl)
            · have hne : j.val ≠ a.val := fun h => ha (Fin.ext h.symm)
              rw [List.foldr_cons, hb, decide_eq_false_iff_not.mpr hne, Bool.false_and, Bool.false_xor]
              exact ih hnd.2 hmem
      exact (haux (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j)).symm
  | add _ _ ih1 ih2 =>
    obtain ⟨w1, c1, hw1, rfl⟩ := ih1
    obtain ⟨w2, c2, hw2, rfl⟩ := ih2
    refine ⟨xor11 w1 w2, xor c1 c2, xor11_lt_pow2 n w1 w2 hn hw1 hw2, funext (fun x => ?_)⟩
    simp only [plus, dotVec_xor11_left n hn]
    cases c1 <;> cases c2 <;> cases dotVec n w1 x <;> cases dotVec n w2 x <;> rfl

/-! ### 3. Polar-form arithmetic and `Cert4O` (Oracle Polar Certificate) -/

theorem comb4_xor4 {X : Type} (F : Fin 4 → Signal X) (a b : Nat) :
    comb4 F (xor4 a b) = plus (comb4 F a) (comb4 F b) := by
  funext x
  have h := bit11_xor4 a b
  simp only [comb4, plus, h.1, h.2.1, h.2.2.1, h.2.2.2]
  cases b0 a <;> cases b0 b <;> cases b1 a <;> cases b1 b <;>
  cases b2 a <;> cases b2 b <;> cases b3 a <;> cases b3 b <;>
  cases F 0 x <;> cases F 1 x <;> cases F 2 x <;> cases F 3 x <;> rfl

theorem hasPolar4_comb {n : Nat} {P : Pol4Data} {F : Fin 4 → Signal (Vec n)}
    (hpol : HasPolar4 n P F) (m : Nat) (x y : Vec n) :
    xor (xor (comb4 F m (xorVec x y)) (comb4 F m x)) (xor (comb4 F m y) (comb4 F m (zeroVec n))) =
    polEval n P m x y := by
  have h0 : xor (xor (F 0 (xorVec x y)) (F 0 x)) (xor (F 0 y) (F 0 (zeroVec n))) = matEval n P.p0 x y := by
    simpa [polEval, pow2, b0, b1, b2, b3] using hpol 0 x y
  have h1 : xor (xor (F 1 (xorVec x y)) (F 1 x)) (xor (F 1 y) (F 1 (zeroVec n))) = matEval n P.p1 x y := by
    simpa [polEval, pow2, b0, b1, b2, b3] using hpol 1 x y
  have h2 : xor (xor (F 2 (xorVec x y)) (F 2 x)) (xor (F 2 y) (F 2 (zeroVec n))) = matEval n P.p2 x y := by
    simpa [polEval, pow2, b0, b1, b2, b3] using hpol 2 x y
  have h3 : xor (xor (F 3 (xorVec x y)) (F 3 x)) (xor (F 3 y) (F 3 (zeroVec n))) = matEval n P.p3 x y := by
    have h := hpol 3 x y
    change _ = polEval n P 8 x y at h
    simpa [polEval, b0, b1, b2, b3] using h
  have hdist : ∀ (a0 a1 a2 a3 b0' b1' b2' b3' c0 c1 c2 c3 d0 d1 d2 d3 : Bool),
      xor (xor (xor (xor a0 a1) (xor a2 a3)) (xor (xor b0' b1') (xor b2' b3')))
          (xor (xor (xor c0 c1) (xor c2 c3)) (xor (xor d0 d1) (xor d2 d3))) =
      xor (xor (xor (xor a0 b0') (xor c0 d0)) (xor (xor a1 b1') (xor c1 d1)))
          (xor (xor (xor a2 b2') (xor c2 d2)) (xor (xor a3 b3') (xor c3 d3))) := by
    have h2' : ∀ x1 x2 y1 y2 z1 z2 w1 w2 : Bool,
        xor (xor (xor x1 x2) (xor y1 y2)) (xor (xor z1 z2) (xor w1 w2)) =
        xor (xor (xor x1 y1) (xor z1 w1)) (xor (xor x2 y2) (xor z2 w2)) := by decide
    intro a0 a1 a2 a3 b0' b1' b2' b3' c0 c1 c2 c3 d0 d1 d2 d3
    rw [h2' (xor a0 a1) (xor a2 a3) (xor b0' b1') (xor b2' b3') (xor c0 c1) (xor c2 c3) (xor d0 d1) (xor d2 d3),
        h2' a0 a1 b0' b1' c0 c1 d0 d1, h2' a2 a3 b2' b3' c2 c3 d2 d3]
  have hsc : ∀ (s p q r t : Bool),
      xor (xor (s && p) (s && q)) (xor (s && r) (s && t)) =
      (s && xor (xor p q) (xor r t)) := by decide
  simp only [comb4, polEval]
  rw [hdist, hsc, hsc, hsc, hsc, h0, h1, h2, h3]

theorem polEval_symm {n : Nat} {P : Pol4Data} {F : Fin 4 → Signal (Vec n)}
    (hpol : HasPolar4 n P F) (m : Nat) (x y : Vec n) :
    polEval n P m x y = polEval n P m y x := by
  rw [← hasPolar4_comb hpol m x y, ← hasPolar4_comb hpol m y x]
  have hxy : xorVec x y = xorVec y x := funext (fun i => Bool.xor_comm (x i) (y i))
  rw [hxy]
  cases comb4 F m (xorVec y x) <;> cases comb4 F m x <;> cases comb4 F m y <;> cases comb4 F m (zeroVec n) <;> rfl

private theorem matEvalAux_acc (n : Nat) (x y : Vec n) (i : Nat) (rows : List Nat) (acc : Bool) :
    matEvalAux n x y i rows acc = xor acc (matEvalAux n x y i rows false) := by
  induction rows generalizing i acc with
  | nil => simp [matEvalAux]
  | cons r rs ih =>
    simp only [matEvalAux]
    rw [ih (i + 1) (xor acc _), ih (i + 1) (xor false _)]
    cases acc <;> cases (if h : i < n then x ⟨i, h⟩ && dotVec n r y else false) <;>
    cases matEvalAux n x y (i + 1) rs false <;> rfl

theorem matEval_add_left (n : Nat) (rows : List Nat) (x1 x2 y : Vec n) :
    matEval n rows (xorVec x1 x2) y = xor (matEval n rows x1 y) (matEval n rows x2 y) := by
  unfold matEval
  have haux : ∀ i rs, matEvalAux n (xorVec x1 x2) y i rs false =
      xor (matEvalAux n x1 y i rs false) (matEvalAux n x2 y i rs false) := by
    intro i rs; induction rs generalizing i with
    | nil => rfl
    | cons r rs ih =>
      simp only [matEvalAux, Bool.false_xor]
      rw [matEvalAux_acc n (xorVec x1 x2) y (i + 1) rs,
          matEvalAux_acc n x1 y (i + 1) rs, matEvalAux_acc n x2 y (i + 1) rs, ih (i + 1)]
      by_cases hi : i < n
      · simp only [hi, ↓reduceDIte, xorVec]
        cases x1 ⟨i, hi⟩ <;> cases x2 ⟨i, hi⟩ <;> cases dotVec n r y <;>
        cases matEvalAux n x1 y (i + 1) rs false <;> cases matEvalAux n x2 y (i + 1) rs false <;> rfl
      · simp [hi]
  exact haux 0 rows

theorem matEval_add_right (n : Nat) (rows : List Nat) (x y1 y2 : Vec n) :
    matEval n rows x (xorVec y1 y2) = xor (matEval n rows x y1) (matEval n rows x y2) := by
  unfold matEval
  have haux : ∀ i rs, matEvalAux n x (xorVec y1 y2) i rs false =
      xor (matEvalAux n x y1 i rs false) (matEvalAux n x y2 i rs false) := by
    intro i rs; induction rs generalizing i with
    | nil => rfl
    | cons r rs ih =>
      simp only [matEvalAux, Bool.false_xor]
      rw [matEvalAux_acc n x (xorVec y1 y2) (i + 1) rs,
          matEvalAux_acc n x y1 (i + 1) rs, matEvalAux_acc n x y2 (i + 1) rs, ih (i + 1)]
      by_cases hi : i < n
      · simp only [hi, ↓reduceDIte, dotVec_xor_right]
        cases x ⟨i, hi⟩ <;> cases dotVec n r y1 <;> cases dotVec n r y2 <;>
        cases matEvalAux n x y1 (i + 1) rs false <;> cases matEvalAux n x y2 (i + 1) rs false <;> rfl
      · simp [hi]
  exact haux 0 rows

theorem matEval_zero_left (n : Nat) (rows : List Nat) (y : Vec n) :
    matEval n rows (zeroVec n) y = false := by
  unfold matEval
  have haux : ∀ i rs, matEvalAux n (zeroVec n) y i rs false = false := by
    intro i rs; induction rs generalizing i with
    | nil => rfl
    | cons r rs ih =>
      simp only [matEvalAux, zeroVec]
      by_cases hi : i < n
      · simp only [hi, ↓reduceDIte, Bool.false_and, Bool.false_xor]; exact ih (i + 1)
      · simp only [hi, ↓reduceDIte, Bool.false_xor]; exact ih (i + 1)
  exact haux 0 rows

theorem matEval_zero_right (n : Nat) (rows : List Nat) (x : Vec n) :
    matEval n rows x (zeroVec n) = false := by
  unfold matEval
  have haux : ∀ i rs, matEvalAux n x (zeroVec n) i rs false = false := by
    intro i rs; induction rs generalizing i with
    | nil => rfl
    | cons r rs ih =>
      simp only [matEvalAux, dotVec_zero_right]
      by_cases hi : i < n
      · simp only [hi, ↓reduceDIte, Bool.and_false, Bool.false_xor]; exact ih (i + 1)
      · simp only [hi, ↓reduceDIte, Bool.false_xor]; exact ih (i + 1)
  exact haux 0 rows

theorem polEval_add_left (n : Nat) (P : Pol4Data) (m : Nat) (x1 x2 y : Vec n) :
    polEval n P m (xorVec x1 x2) y = xor (polEval n P m x1 y) (polEval n P m x2 y) := by
  simp only [polEval, matEval_add_left]
  cases b0 m <;> cases b1 m <;> cases b2 m <;> cases b3 m <;>
  cases matEval n P.p0 x1 y <;> cases matEval n P.p0 x2 y <;>
  cases matEval n P.p1 x1 y <;> cases matEval n P.p1 x2 y <;>
  cases matEval n P.p2 x1 y <;> cases matEval n P.p2 x2 y <;>
  cases matEval n P.p3 x1 y <;> cases matEval n P.p3 x2 y <;> rfl

theorem polEval_add_right (n : Nat) (P : Pol4Data) (m : Nat) (x y1 y2 : Vec n) :
    polEval n P m x (xorVec y1 y2) = xor (polEval n P m x y1) (polEval n P m x y2) := by
  simp only [polEval, matEval_add_right]
  cases b0 m <;> cases b1 m <;> cases b2 m <;> cases b3 m <;>
  cases matEval n P.p0 x y1 <;> cases matEval n P.p0 x y2 <;>
  cases matEval n P.p1 x y1 <;> cases matEval n P.p1 x y2 <;>
  cases matEval n P.p2 x y1 <;> cases matEval n P.p2 x y2 <;>
  cases matEval n P.p3 x y1 <;> cases matEval n P.p3 x y2 <;> rfl

theorem polEval_zero_left (n : Nat) (P : Pol4Data) (m : Nat) (y : Vec n) :
    polEval n P m (zeroVec n) y = false := by simp [polEval, matEval_zero_left]

theorem polEval_zero_right (n : Nat) (P : Pol4Data) (m : Nat) (x : Vec n) :
    polEval n P m x (zeroVec n) = false := by simp [polEval, matEval_zero_right]

theorem matEval_eq_dotMatAux (n : Nat) (hn : n ≤ 11) (rows : List Nat) (v w : Nat)
    (hlen : rows.length = n) (hbd : ∀ r ∈ rows, r < pow2 n) :
    matEval n rows (natToVec n v) (natToVec n w) = dotMatAux v w 0 rows false := by
  unfold matEval
  have haux : ∀ i rs acc, i + rs.length = n → (∀ r ∈ rs, r < pow2 n) →
      matEvalAux n (natToVec n v) (natToVec n w) i rs acc = dotMatAux v w i rs acc := by
    intro i rs; induction rs generalizing i with
    | nil => intro _ _ _; rfl
    | cons r rs ih =>
      intro acc hlen' hbd'
      have hi : i < n := by simp at hlen'; omega
      have hr : r < pow2 n := hbd' r (.head _)
      simp only [matEvalAux, dotMatAux, hi, ↓reduceDIte, natToVec, dotVec_natToVec n hn r w hr]
      by_cases hr0 : r = 0
      · subst hr0
        have hd0 : dot11 0 w = false := by simp [dot11, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
        simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hd0, Bool.and_false, Bool.xor_false]
        exact ih (i + 1) acc (by simp at hlen'; omega) (fun r' hr' => hbd' r' (.tail _ hr'))
      · have hne : (r != 0) = true := bne_iff_ne.mpr hr0
        simp only [hne, Bool.true_and]
        cases hbv : bit11 v i
        · simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
          exact ih (i + 1) acc (by simp at hlen'; omega) (fun r' hr' => hbd' r' (.tail _ hr'))
        · simp only [Bool.true_and, ↓reduceIte]
          exact ih (i + 1) (xor acc (dot11 r w)) (by simp at hlen'; omega) (fun r' hr' => hbd' r' (.tail _ hr'))
  exact haux 0 rows false (by omega) hbd

theorem matEval_basis_eq_colActAux (n : Nat) (rows : List Nat) (v : Nat) (j : Fin n)
    (hlen : rows.length = n) :
    matEval n rows (natToVec n v) (basisVec n j) = colActAux v j.val 0 rows false := by
  unfold matEval
  have haux : ∀ i rs acc, i + rs.length = n →
      matEvalAux n (natToVec n v) (basisVec n j) i rs acc = colActAux v j.val i rs acc := by
    intro i rs; induction rs generalizing i with
    | nil => intro _ _; rfl
    | cons r rs ih =>
      intro acc hlen'
      have hi : i < n := by simp at hlen'; omega
      simp only [matEvalAux, colActAux, hi, ↓reduceDIte, natToVec, dotVec_basisVec]
      by_cases hr0 : r = 0
      · subst hr0
        have hb0 : bit11 0 j.val = false := by
          match j.val with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => rfl
        simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hb0, Bool.and_false, Bool.xor_false]
        exact ih (i + 1) acc (by simp at hlen'; omega)
      · have hne : (r != 0) = true := bne_iff_ne.mpr hr0
        simp only [hne, Bool.true_and]
        cases hbv : bit11 v i
        · simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
          exact ih (i + 1) acc (by simp at hlen'; omega)
        · simp only [Bool.true_and, ↓reduceIte]
          exact ih (i + 1) (xor acc (bit11 r j.val)) (by simp at hlen'; omega)
  exact haux 0 rows false (by omega)

theorem polEval_eq_dotPol4 (n : Nat) (hn : n ≤ 11) (P : Pol4Data) (m v w : Nat) (hwf : Pol4WF n P) :
    polEval n P m (natToVec n v) (natToVec n w) = dotPol4 P m v w := by
  rcases hwf with ⟨hlen, hbd⟩
  simp only [polEval, dotPol4,
    matEval_eq_dotMatAux n hn P.p0 v w hlen.1 hbd.1,
    matEval_eq_dotMatAux n hn P.p1 v w hlen.2.1 hbd.2.1,
    matEval_eq_dotMatAux n hn P.p2 v w hlen.2.2.1 hbd.2.2.1,
    matEval_eq_dotMatAux n hn P.p3 v w hlen.2.2.2 hbd.2.2.2]
  cases b0 m <;> cases b1 m <;> cases b2 m <;> cases b3 m <;>
  cases dotMatAux v w 0 P.p0 false <;> cases dotMatAux v w 0 P.p1 false <;>
  cases dotMatAux v w 0 P.p2 false <;> cases dotMatAux v w 0 P.p3 false <;> rfl

theorem polEval_basis_eq_colPol4 (n : Nat) (P : Pol4Data) (m v : Nat) (j : Fin n) (hwf : Pol4WF n P) :
    polEval n P m (natToVec n v) (basisVec n j) = colPol4 P m v j.val := by
  rcases hwf with ⟨hlen, _⟩
  simp only [polEval, colPol4,
    matEval_basis_eq_colActAux n P.p0 v j hlen.1,
    matEval_basis_eq_colActAux n P.p1 v j hlen.2.1,
    matEval_basis_eq_colActAux n P.p2 v j hlen.2.2.1,
    matEval_basis_eq_colActAux n P.p3 v j hlen.2.2.2]
  cases b0 m <;> cases b1 m <;> cases b2 m <;> cases b3 m <;>
  cases colActAux v j.val 0 P.p0 false <;> cases colActAux v j.val 0 P.p1 false <;>
  cases colActAux v j.val 0 P.p2 false <;> cases colActAux v j.val 0 P.p3 false <;> rfl

theorem vec_eq_fold_basis (n : Nat) (y : Vec n) :
    y = (List.finRange n).foldr (fun j acc => if y j then xorVec (basisVec n j) acc else acc) (zeroVec n) := by
  funext i
  have haux : ∀ (L : List (Fin n)), L.Nodup →
      (L.foldr (fun j acc => if y j then xorVec (basisVec n j) acc else acc) (zeroVec n)) i =
      if i ∈ L then y i else false := by
    intro L; induction L with
    | nil => intro _; simp [zeroVec]
    | cons a as ih =>
      intro hnd; rw [List.nodup_cons] at hnd; rw [List.foldr_cons]
      by_cases hi : i = a
      · subst hi
        have hnot : i ∉ as := hnd.1
        cases hy : y i
        · simp [ih hnd.2, hnot]
        · simp [xorVec, basisVec, ih hnd.2, hnot]
      · have hne : decide (i = a) = false := decide_eq_false_iff_not.mpr hi
        cases y a <;> simp [xorVec, basisVec, hne, ih hnd.2]
  simpa [List.mem_finRange] using (haux (List.finRange n) (List.nodup_finRange n)).symm

theorem isZeroPol4Aux_sound (n : Nat) (P : Pol4Data) (m v : Nat) (hwf : Pol4WF n P)
    (h : isZeroPol4Aux P m v n = true) :
    ∀ y : Vec n, polEval n P m (natToVec n v) y = false := by
  have hcol : ∀ k, isZeroPol4Aux P m v k = true → ∀ j < k, colPol4 P m v j = false := by
    intro k; induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj
      simp only [isZeroPol4Aux, Bool.and_eq_true, Bool.not_eq_true'] at hk
      by_cases hjk : j = k
      · subst hjk; exact hk.1
      · exact ih hk.2 j (by omega)
  have hbasis : ∀ j : Fin n, polEval n P m (natToVec n v) (basisVec n j) = false := fun j => by
    rw [polEval_basis_eq_colPol4 n P m v j hwf]; exact hcol n h j.val j.isLt
  intro y; rw [vec_eq_fold_basis n y]
  have hfold : ∀ L : List (Fin n),
      polEval n P m (natToVec n v)
        (L.foldr (fun j acc => if y j then xorVec (basisVec n j) acc else acc) (zeroVec n)) = false := by
    intro L; induction L with
    | nil => exact polEval_zero_right n P m _
    | cons a as ih =>
      rw [List.foldr_cons]; cases y a
      · exact ih
      · simp only [↓reduceIte]; rw [polEval_add_right, hbasis a, ih]; rfl
  exact hfold (List.finRange n)

/-- Oracle-aware 4-output polar certificate tree.
    Each `.cut` carries a single witness direction `v` orthogonal to all oracle forms
    such that `B_g(v, ·) ≠ 0`, making `rfl` checking O(1) per node. -/
inductive Cert4O where
  | zero : Cert4O
  | elim (bound : Nat) (extraMask : Nat) (childMasks : List Nat)
      (vs : List Nat) (us : List Nat) (child : Cert4O) : Cert4O
  | cut (bound : Nat) (witnessV : Nat) (branches : List Cert4O) : Cert4O
  deriving Repr

def certOBound : Cert4O → Nat
  | .zero => 0
  | .elim b _ _ _ _ _ => b
  | .cut b _ _ => b

def checkCutBranchesOAux (chk : List Nat → Cert4O → Bool) (bound expected : Nat) (gens : List Nat) :
    Nat → List Cert4O → Bool
  | norm, [] => norm == expected
  | norm, br :: rest =>
    (bound <= certOBound br + 1) &&
    chk (hpGens4 gens norm) br &&
    checkCutBranchesOAux chk bound expected gens (norm + 1) rest

/-- Pure-kernel oracle polar certificate checker (valid for arbitrary `oracleForms : List Nat`). -/
def checkCert4O (n : Nat) (P : Pol4Data) (oracleForms : List Nat) : Nat → List Nat → Cert4O → Bool
  | _, _, .zero => true
  | 0, _, _ => false
  | fuel + 1, gens, .elim bound extraMask childMasks vs us child =>
    let extra := xorMask4 gens extraMask
    let hGens := childMasks.map (xorMask4 gens)
    let lim := pow2 n
    (bound <= certOBound child + vs.length) &&
    (vs.length == us.length) &&
    vs.all (fun v => v < lim) &&
    us.all (fun u => u < lim) &&
    vs.all (fun v => oracleForms.all (fun wf => !dot11 wf v)) &&
    hGens.all (fun h => vs.all (fun v => isZeroPol4Aux P h v n)) &&
    vs.all (fun v => vs.all (fun w => !dotPol4 P extra v w)) &&
    checkBiorthRow P extra us 0 vs &&
    checkCert4O n P oracleForms fuel hGens child
  | fuel + 1, gens, .cut bound witnessV branches =>
    (2 <= bound) &&
    (!gens.isEmpty) &&
    (witnessV < pow2 n) &&
    oracleForms.all (fun wf => !dot11 wf witnessV) &&
    gens.any (fun g => !isZeroPol4Aux P g witnessV n) &&
    checkCutBranchesOAux (checkCert4O n P oracleForms fuel) bound (pow2 gens.length) gens 1 branches

/-! ### 4. Soundness of `checkCert4O` over `oracleInputs n oracleForms` -/

private theorem aff_oracle_polar_zero {n : Nat} (oracleForms : List Nat)
    {f : Signal (Vec n)} (hf : Restriction.Aff (oracleInputs n oracleForms) f)
    (v : Vec n) (hv : ∀ wf ∈ oracleForms, dotVec n wf v = false) :
    ∀ y : Vec n, xor (xor (f (xorVec y v)) (f y)) (xor (f v) (f (zeroVec n))) = false := by
  induction hf with
  | konst c => intro y; cases c <;> rfl
  | base g hg =>
    intro y
    rcases hg with ⟨i, rfl⟩ | hinv
    · simp only [xorVec, zeroVec]
      cases y i <;> cases v i <;> rfl
    · have h1 := hinv y v hv
      have h2 := hinv (zeroVec n) v hv
      have hz : xorVec (zeroVec n) v = v := funext (fun i => by simp [xorVec, zeroVec])
      rw [hz] at h2
      rw [h1, h2]
      cases g y <;> cases g (zeroVec n) <;> rfl
  | @add u1 u2 _ _ ih1 ih2 =>
    intro y
    have a1 := ih1 y; have a2 := ih2 y
    simp only [plus] at *
    revert a1 a2
    generalize u1 (xorVec y v) = x1; generalize u1 y = x2; generalize u1 v = x3; generalize u1 (zeroVec n) = x4
    generalize u2 (xorVec y v) = y1; generalize u2 y = y2; generalize u2 v = y3; generalize u2 (zeroVec n) = y4
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;>
    cases y1 <;> cases y2 <;> cases y3 <;> cases y4 <;> decide

private def linCombVec (n : Nat) : (vs : List Nat) → Bits vs.length → Vec n
  | [], _ => zeroVec n
  | v :: vs, (b, bs) =>
    let rest := linCombVec n vs bs
    if b then xorVec (natToVec n v) rest else rest

private theorem dotVec_linCombVec_zero (n : Nat) (hn : n ≤ 11) (wf : Nat) (hwf : wf < pow2 n) :
    ∀ (vs : List Nat) (w : Bits vs.length),
      (∀ v ∈ vs, dot11 wf v = false) → dotVec n wf (linCombVec n vs w) = false
  | [], _, _ => dotVec_zero_right n wf
  | v :: vs, (b, bs), h => by
    simp only [linCombVec]
    have htail := dotVec_linCombVec_zero n hn wf hwf vs bs (fun u hu => h u (.tail _ hu))
    cases b with
    | false => exact htail
    | true =>
      simp only [↓reduceIte]
      rw [dotVec_xor_right, dotVec_natToVec n hn wf v hwf, h v (.head _), htail]; rfl

private def linCombMask (n : Nat) (i : Fin n) : (vs : List Nat) → Bits vs.length
  | [] => ()
  | v :: vs => (bit11 v i.val, linCombMask n i vs)

private theorem linCombVec_eq_dot (n : Nat) (i : Fin n) :
    ∀ (vs : List Nat) (w : Bits vs.length),
      linCombVec n vs w i = dot vs.length (linCombMask n i vs) w
  | [], _ => rfl
  | v :: vs, (b, bs) => by
    simp only [List.length_cons, linCombVec, linCombMask, dot]
    cases b <;> simp [xorVec, natToVec, linCombVec_eq_dot n i vs bs]

private theorem aff_dot_bits {U : Type} {C : Family U} (r : Nat) (c : Bits r) :
    Restriction.Aff (Mixed r C) (fun p : U × Bits r => dot r c p.2) :=
  .base _ ⟨fun _ => false, c, .const false, funext (fun ⟨_, _⟩ => by simp [mix])⟩

private theorem aff_linComb_coord {n : Nat} {C : Family (Vec n)} (vs : List Nat) (i : Fin n) :
    Restriction.Aff (Mixed vs.length C)
      (fun p : Vec n × Bits vs.length => linCombVec n vs p.2 i) := by
  have heq : (fun p : Vec n × Bits vs.length => linCombVec n vs p.2 i) =
      (fun p => dot vs.length (linCombMask n i vs) p.2) :=
    funext (fun ⟨_, w⟩ => linCombVec_eq_dot n i vs w)
  rw [heq]; exact aff_dot_bits vs.length (linCombMask n i vs)

private theorem comb4_shift_annihilated {n : Nat} {P : Pol4Data} {F : Fin 4 → Signal (Vec n)}
    (hpol : HasPolar4 n P F) (h : Nat) (vs : List Nat)
    (hAnn : ∀ v ∈ vs, ∀ y : Vec n, polEval n P h y (natToVec n v) = false) :
    ∃ ch : Bits vs.length, ∀ (x : Vec n) (w : Bits vs.length),
      comb4 F h (xorVec x (linCombVec n vs w)) = xor (comb4 F h x) (dot vs.length ch w) := by
  induction vs with
  | nil =>
    refine ⟨(), fun x _ => ?_⟩
    have hz : xorVec x (zeroVec n) = x := funext (fun i => by simp [xorVec, zeroVec])
    simp [linCombVec, hz, dot]
  | cons v vs ih =>
    obtain ⟨ch, hch⟩ := ih (fun u hu => hAnn u (.tail _ hu))
    let c0 : Bool := xor (comb4 F h (natToVec n v)) (comb4 F h (zeroVec n))
    refine ⟨(c0, ch), fun x ⟨b, bs⟩ => ?_⟩
    simp only [List.length_cons, linCombVec, dot]
    cases b with
    | false => simpa using hch x bs
    | true =>
      simp only [↓reduceIte]
      have hassoc : xorVec x (xorVec (natToVec n v) (linCombVec n vs bs)) =
          xorVec (xorVec x (linCombVec n vs bs)) (natToVec n v) :=
        funext (fun i => by simp only [xorVec]; cases x i <;> cases natToVec n v i <;> cases linCombVec n vs bs i <;> rfl)
      rw [hassoc]
      have hp := hasPolar4_comb hpol h (xorVec x (linCombVec n vs bs)) (natToVec n v)
      rw [hAnn v (.head _) _] at hp
      have hstep : comb4 F h (xorVec (xorVec x (linCombVec n vs bs)) (natToVec n v)) =
          xor (comb4 F h (xorVec x (linCombVec n vs bs))) c0 := by
        dsimp only [c0]; revert hp
        generalize comb4 F h (xorVec (xorVec x (linCombVec n vs bs)) (natToVec n v)) = a
        generalize comb4 F h (xorVec x (linCombVec n vs bs)) = b'
        generalize comb4 F h (natToVec n v) = c'
        generalize comb4 F h (zeroVec n) = d'
        cases a <;> cases b' <;> cases c' <;> cases d' <;> decide
      rw [hstep, hch x bs]
      cases comb4 F h x <;> cases dot vs.length ch bs <;> cases c0 <;> rfl

private def extraCoeffs {n : Nat} (P : Pol4Data) (F : Fin 4 → Signal (Vec n)) (e : Nat) :
    (vs : List Nat) → Vec n → Bits vs.length
  | [], _ => ()
  | v :: vs, x =>
    (xor (polEval n P e x (natToVec n v)) (xor (comb4 F e (natToVec n v)) (comb4 F e (zeroVec n))),
     extraCoeffs P F e vs x)

private theorem comb4_shift_isotropic {n : Nat} {P : Pol4Data} {F : Fin 4 → Signal (Vec n)}
    (hpol : HasPolar4 n P F) (e : Nat) (vs : List Nat)
    (hIso : ∀ v1 ∈ vs, ∀ v2 ∈ vs, polEval n P e (natToVec n v1) (natToVec n v2) = false) :
    ∀ (x : Vec n) (w : Bits vs.length),
      comb4 F e (xorVec x (linCombVec n vs w)) =
      target vs.length (comb4 F e) (extraCoeffs P F e vs) x w := by
  induction vs with
  | nil =>
    intro x _
    have hz : xorVec x (zeroVec n) = x := funext (fun i => by simp [xorVec, zeroVec])
    simp [linCombVec, hz, target, dot]
  | cons v vs ih =>
    intro x ⟨b, bs⟩
    have hIsoTail : ∀ v1 ∈ vs, ∀ v2 ∈ vs, polEval n P e (natToVec n v1) (natToVec n v2) = false :=
      fun v1 h1 v2 h2 => hIso v1 (.tail _ h1) v2 (.tail _ h2)
    have hrest := ih hIsoTail x bs
    simp only [List.length_cons, linCombVec, target, extraCoeffs, dot] at hrest ⊢
    cases b with
    | false => simpa using hrest
    | true =>
      simp only [↓reduceIte]
      have hassoc : xorVec x (xorVec (natToVec n v) (linCombVec n vs bs)) =
          xorVec (xorVec x (linCombVec n vs bs)) (natToVec n v) :=
        funext (fun i => by simp only [xorVec]; cases x i <;> cases natToVec n v i <;> cases linCombVec n vs bs i <;> rfl)
      rw [hassoc]
      have hp := hasPolar4_comb hpol e (xorVec x (linCombVec n vs bs)) (natToVec n v)
      have hlin0 : polEval n P e (linCombVec n vs bs) (natToVec n v) = false := by
        have haux : ∀ (ms : List Nat) (msw : Bits ms.length),
            (∀ u ∈ ms, polEval n P e (natToVec n u) (natToVec n v) = false) →
            polEval n P e (linCombVec n ms msw) (natToVec n v) = false := by
          intro ms; induction ms with
          | nil => intro _ _; exact polEval_zero_left n P e _
          | cons u us ihu =>
            intro ⟨bu, bus⟩ hu; simp only [linCombVec]
            cases bu with
            | false => exact ihu bus (fun z hz => hu z (.tail _ hz))
            | true =>
              simp only [↓reduceIte]
              rw [polEval_add_left, hu u (.head _), ihu bus (fun z hz => hu z (.tail _ hz))]; rfl
        exact haux vs bs (fun u hu => hIso u (.tail _ hu) v (.head _))
      rw [polEval_add_left, hlin0, Bool.xor_false] at hp
      have hstep : comb4 F e (xorVec (xorVec x (linCombVec n vs bs)) (natToVec n v)) =
          xor (comb4 F e (xorVec x (linCombVec n vs bs)))
              (xor (polEval n P e x (natToVec n v)) (xor (comb4 F e (natToVec n v)) (comb4 F e (zeroVec n)))) := by
        revert hp
        generalize comb4 F e (xorVec (xorVec x (linCombVec n vs bs)) (natToVec n v)) = a
        generalize comb4 F e (xorVec x (linCombVec n vs bs)) = b'
        generalize comb4 F e (natToVec n v) = c'
        generalize comb4 F e (zeroVec n) = d'
        generalize polEval n P e x (natToVec n v) = p'
        cases a <;> cases b' <;> cases c' <;> cases d' <;> cases p' <;> decide
      rw [hstep, hrest]
      generalize comb4 F e x = fx
      generalize dot vs.length (extraCoeffs P F e vs x) bs = dt
      generalize xor (polEval n P e x (natToVec n v)) (xor (comb4 F e (natToVec n v)) (comb4 F e (zeroVec n))) = c0
      cases fx <;> cases dt <;> cases c0 <;> rfl

private def polBits {n : Nat} (P : Pol4Data) (e : Nat) (x : Vec n) : (vs : List Nat) → Bits vs.length
  | [] => ()
  | v :: vs => (polEval n P e x (natToVec n v), polBits P e x vs)

private theorem dot_extraCoeffs_diff {n : Nat} {P : Pol4Data} {F : Fin 4 → Signal (Vec n)}
    (e : Nat) (vs : List Nat) (x : Vec n) (a : Bits vs.length) :
    xor (dot vs.length (extraCoeffs P F e vs x) a) (dot vs.length (extraCoeffs P F e vs (zeroVec n)) a) =
    dot vs.length (polBits P e x vs) a := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rcases a with ⟨b, bs⟩
    simp only [List.length_cons, extraCoeffs, polBits, dot, polEval_zero_left, Bool.false_xor]
    rw [← ih bs]
    generalize xor (comb4 F e (natToVec n v)) (comb4 F e (zeroVec n)) = c0
    generalize polEval n P e x (natToVec n v) = p0
    generalize dot vs.length (extraCoeffs P F e vs x) bs = d1
    generalize dot vs.length (extraCoeffs P F e vs (zeroVec n)) bs = d2
    cases b <;> cases c0 <;> cases p0 <;> cases d1 <;> cases d2 <;> rfl

private theorem checkBiorth_indep {n : Nat} (hn : n ≤ 11) {P : Pol4Data}
    {F : Fin 4 → Signal (Vec n)} (hpol : HasPolar4 n P F) (hwf : Pol4WF n P)
    (e : Nat) (vs us : List Nat) (hbio : checkBiorthRow P e us 0 vs = true)
    (heqLen : vs.length = us.length) :
    MultiIndep vs.length [(comb4 F e, extraCoeffs P F e vs)] := by
  have hcol_get : ∀ i v j us', checkBiorthCol P e i v j us' = true →
      ∀ (k : Nat) (hk : k < us'.length), dotPol4 P e v us'[k] = decide (i = j + k) := by
    intro i v j us'; induction us' generalizing j with
    | nil => intro _ k hk; cases hk
    | cons u ur ih =>
      intro h k hk; simp only [checkBiorthCol, Bool.and_eq_true, beq_iff_eq] at h
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero]
        by_cases hij : i = j
        · subst hij; simpa using h.1
        · have hne : (i == j) = false := beq_false_of_ne hij
          rw [hne] at h; simpa [hij] using h.1
      | succ k =>
        have h1 := ih (j + 1) h.2 k (by simpa using hk)
        have : j + 1 + k = j + (k + 1) := by omega
        simpa [this] using h1
  have hrow_get : ∀ i vs', checkBiorthRow P e us i vs' = true →
      ∀ (a : Nat) (ha : a < vs'.length) (b : Nat) (hb : b < us.length),
        dotPol4 P e vs'[a] us[b] = decide (i + a = b) := by
    intro i vs'; induction vs' generalizing i with
    | nil => intro _ a ha; cases ha
    | cons v vr ih =>
      intro h a ha b hb; simp only [checkBiorthRow, Bool.and_eq_true] at h
      cases a with
      | zero => simpa using hcol_get i v 0 us h.1 b hb
      | succ a =>
        have h1 := ih (i + 1) h.2 a (by simpa using ha) b hb
        have : i + 1 + a = i + (a + 1) := by omega
        simpa [this] using h1
  have hpt : ∀ (a : Nat) (ha : a < vs.length) (b : Nat) (hb : b < us.length),
      polEval n P e (natToVec n us[b]) (natToVec n vs[a]) = decide (a = b) := by
    intro a ha b hb
    rw [polEval_symm hpol, polEval_eq_dotPol4 n hn P e vs[a] us[b] hwf]
    simpa using hrow_get 0 vs hbio a ha b hb
  intro a ha
  have hfind : ∀ (ms : List Nat) (bs : Bits ms.length), bs ≠ zero ms.length →
      ∃ (j : Nat) (hj : j < ms.length),
        ∀ (u : Vec n), (∀ (k : Nat) (hk : k < ms.length), polEval n P e u (natToVec n ms[k]) = decide (k = j)) →
          dot ms.length (polBits P e u ms) bs = true := by
    intro ms; induction ms with
    | nil => intro bs hbs; cases bs; exact False.elim (hbs rfl)
    | cons v ms ih =>
      intro ⟨b, bs⟩ hbs; cases b with
      | true =>
        refine ⟨0, by simp, fun u hu => ?_⟩
        have h0 : polEval n P e u (natToVec n v) = true := by
          have := hu 0 (by simp); simpa using this
        have hrest : ∀ (qs : List Nat) (ws : Bits qs.length),
            (∀ (k : Nat) (hk : k < qs.length), polEval n P e u (natToVec n qs[k]) = false) →
            dot qs.length (polBits P e u qs) ws = false := by
          intro qs; induction qs with
          | nil => intro _ _; rfl
          | cons q rs ihq =>
            intro ⟨bq, bqs⟩ hq
            have hq0 : polEval n P e u (natToVec n q) = false := hq 0 (by simp)
            simp only [List.length_cons, dot, polBits, hq0, Bool.false_and, Bool.false_xor]
            exact ihq bqs (fun k hk => by
              have h' := hq (k + 1) (by simp; omega)
              simpa only [List.getElem_cons_succ] using h')
        have htail : ∀ (k : Nat) (hk : k < ms.length), polEval n P e u (natToVec n ms[k]) = false := by
          intro k hk
          have := hu (k + 1) (by simp; omega)
          simp only [List.getElem_cons_succ, Nat.succ_ne_zero, decide_false] at this; exact this
        simp only [List.length_cons, dot, polBits, h0, Bool.true_and, hrest ms bs htail, Bool.xor_false]
      | false =>
        have hbs' : bs ≠ zero ms.length := fun heq => hbs (by simp [zero, heq])
        obtain ⟨j, hj, hfn⟩ := ih bs hbs'
        refine ⟨j + 1, by simp; omega, fun u hu => ?_⟩
        simp only [List.length_cons, dot, polBits, Bool.and_false, Bool.false_xor]
        exact hfn u (fun k hk => by
          have := hu (k + 1) (by simp; omega)
          simpa only [List.getElem_cons_succ, Nat.add_right_cancel_iff] using this)
  obtain ⟨j, hj, hfn⟩ := hfind vs a ha
  have hjus : j < us.length := by omega
  refine ⟨(comb4 F e, extraCoeffs P F e vs), .head _, zeroVec n, natToVec n (us[j]'hjus), ?_⟩
  have hdiff := dot_extraCoeffs_diff (P := P) (F := F) e vs (natToVec n (us[j]'hjus)) a
  have h1 := hfn (natToVec n (us[j]'hjus)) (fun k hk => hpt k hk j hjus)
  rw [h1] at hdiff
  intro heq; rw [heq, Bool.xor_self] at hdiff; cases hdiff

theorem program_to_pv {D : Type} {k : Nat} {B : Family D} {outs : List (D → Bool)}
    (p : Restriction.Program k B (fun f => f ∈ outs)) :
    PrivateVariables.Program k B outs := by
  have hAff : ∀ {C : Family D} {f : Signal D}, Restriction.Aff C f → PrivateVariables.Aff C f := by
    intro C f hf; induction hf with
    | base _ h => exact .signal h
    | konst c => exact .const c
    | add _ _ ih1 ih2 => exact .add ih1 ih2
  generalize hT : (fun f : Signal D => f ∈ outs) = T at p
  induction p with
  | done dec => exact .done (fun f hf => hAff (dec f (hT ▸ hf)))
  | gate hu hv _ ih => exact .gate (hAff hu) (hAff hv) (ih hT)

theorem pv_to_program {D : Type} {k : Nat} {B : Family D} {outs : List (D → Bool)}
    (p : PrivateVariables.Program k B outs) :
    Restriction.Program k B (fun f => f ∈ outs) := by
  have hAff : ∀ {C : Family D} {f : Signal D}, PrivateVariables.Aff C f → Restriction.Aff C f := by
    intro C f hf; induction hf with
    | signal h => exact .base _ h
    | const c => exact .konst c
    | add _ _ ih1 ih2 => exact .add ih1 ih2
  induction p with
  | done dec => exact .done (fun f hf => hAff (dec f hf))
  | gate hu hv _ ih => exact .gate (hAff hu) (hAff hv) ih

private theorem aff_comb4_xorMask4 {X : Type} (F : Fin 4 → Signal X) :
    ∀ (gens : List Nat) (mask : Nat), Restriction.Aff (outFam F gens) (comb4 F (xorMask4 gens mask))
  | [], _ => by
    have hz : comb4 F 0 = fun _ => false := funext (fun _ => by simp [comb4, b0, b1, b2, b3])
    simpa [xorMask4, hz] using Restriction.Aff.konst (B := outFam F []) false
  | g :: gs, mask => by
    simp only [xorMask4]
    have hrest : Restriction.Aff (outFam F (g :: gs)) (comb4 F (xorMask4 gs (mask / 2))) :=
      affPull (i := id) (fun f ⟨q, hq, hf⟩ => .base f ⟨q, .tail _ hq, hf⟩)
        (aff_comb4_xorMask4 F gs (mask / 2))
    split
    · rw [comb4_xor4]; exact .add (.base _ ⟨g, .head _, rfl⟩) hrest
    · exact hrest

private theorem hpGens4_in_prefix {X : Type} {C : Family X} {w : Signal X}
    (F : Fin 4 → Signal X) (gens : List Nat) (cs : List Bool)
    (hlen : cs.length = gens.length)
    (hdec : ∀ (i : Nat) (hi : i < gens.length),
      ∃ b : Signal X, Restriction.Aff C b ∧ comb4 F gens[i] = plus b (scale (cs[i]'(by omega)) w))
    (norm : Nat) (hnorm : ∀ (i : Nat) (hi : i < gens.length), ((norm / 2 ^ i) % 2 == 1) = cs[i]'(by omega))
    (hpos : 0 < norm) :
    ∀ h ∈ hpGens4 gens norm, Restriction.Aff C (comb4 F h) := by
  induction gens generalizing cs norm with
  | nil => intro _ hm; cases hm
  | cons g gs ih =>
    rcases cs with _ | ⟨c0, cs'⟩
    · simp at hlen
    have h0 : (norm % 2 == 1) = c0 := by simpa using hnorm 0 (by simp)
    obtain ⟨b0, hb0, heq0⟩ := hdec 0 (by simp)
    simp only [hpGens4]
    by_cases hpiv : norm % 2 = 1
    · have hc0 : c0 = true := by simpa [hpiv] using h0.symm
      simp only [hpiv, beq_self_eq_true, ↓reduceIte]
      have haux : ∀ (gs' : List Nat) (cs'' : List Bool) (m : Nat)
          (hl : cs''.length = gs'.length)
          (hd : ∀ (i : Nat) (hi : i < gs'.length),
            ∃ b : Signal X, Restriction.Aff C b ∧ comb4 F gs'[i] = plus b (scale (cs''[i]'(by omega)) w))
          (hm : ∀ (i : Nat) (hi : i < gs'.length), ((m / 2 ^ i) % 2 == 1) = cs''[i]'(by omega)),
          ∀ h ∈ hpGens4Aux g gs' m, Restriction.Aff C (comb4 F h) := by
        intro gs'; induction gs' with
        | nil => intro _ _ _ _ _ _ hm; cases hm
        | cons g' gr ihr =>
          intro cs'' m hl hd hm h hh
          rcases cs'' with _ | ⟨c', cr⟩
          · simp at hl
          simp only [hpGens4Aux, List.mem_cons] at hh
          obtain ⟨b', hb', heq'⟩ := hd 0 (by simp)
          have hm0 : (m % 2 == 1) = c' := by simpa using hm 0 (by simp)
          rcases hh with rfl | htail
          · by_cases hm1 : m % 2 = 1
            · have hc' : c' = true := by simpa [hm1] using hm0.symm
              simp only [hm1, beq_self_eq_true, ↓reduceIte, comb4_xor4]
              rw [show comb4 F g' = plus b' (scale true w) from by simpa [hc'] using heq',
                  show comb4 F g = plus b0 (scale true w) from by simpa [hc0] using heq0]
              have hcancel : plus (plus b' (scale true w)) (plus b0 (scale true w)) = plus b' b0 := by
                funext x; simp only [plus, scale]; cases b' x <;> cases b0 x <;> cases w x <;> rfl
              rw [hcancel]; exact .add hb' hb0
            · have hc' : c' = false := by
                have hne : (m % 2 == 1) = false := beq_false_of_ne hm1
                rw [hne] at hm0; exact hm0.symm
              simp only [beq_false_of_ne hm1, Bool.false_eq_true, ↓reduceIte]
              rw [show comb4 F g' = plus b' (scale false w) from by simpa [hc'] using heq']
              have htriv : plus b' (scale false w) = b' := funext (fun x => by simp [plus, scale])
              rw [htriv]; exact hb'
          · exact ihr cr (m / 2) (by simpa using hl)
              (fun i hi => hd (i + 1) (by simp; omega))
              (fun i hi => by
                have := hm (i + 1) (by simp; omega)
                rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at this) h htail
      exact haux gs cs' (norm / 2) (by simpa using hlen)
        (fun i hi => hdec (i + 1) (by simp; omega))
        (fun i hi => by
          have := hnorm (i + 1) (by simp; omega)
          rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at this)
    · have hc0 : c0 = false := by
        have hne : (norm % 2 == 1) = false := beq_false_of_ne hpiv
        rw [hne] at h0; exact h0.symm
      simp only [beq_false_of_ne hpiv, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rintro h (rfl | htail)
      · rw [show comb4 F h = plus b0 (scale false w) from by simpa [hc0] using heq0]
        have htriv : plus b0 (scale false w) = b0 := funext (fun x => by simp [plus, scale])
        rw [htriv]; exact hb0
      · exact ih cs' (by simpa using hlen)
          (fun i hi => hdec (i + 1) (by simp; omega)) (norm / 2)
          (fun i hi => by
            have := hnorm (i + 1) (by simp; omega)
            rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at this)
          (by omega) h htail

private theorem hpGens4_in_span {X : Type} (F : Fin 4 → Signal X) (gens : List Nat) (norm : Nat) :
    ∀ h ∈ hpGens4 gens norm, Restriction.Aff (outFam F gens) (comb4 F h) := by
  induction gens generalizing norm with
  | nil => intro _ hm; cases hm
  | cons g gs ih =>
    simp only [hpGens4]; split
    · have haux : ∀ gs' m, ∀ h ∈ hpGens4Aux g gs' m, Restriction.Aff (outFam F (g :: gs')) (comb4 F h) := by
        intro gs'; induction gs' with
        | nil => intro _ _ hm; cases hm
        | cons g' gr ihr =>
          intro m h hh; simp only [hpGens4Aux, List.mem_cons] at hh
          rcases hh with rfl | htail
          · split
            · rw [comb4_xor4]; exact .add (.base _ ⟨g', .tail _ (.head _), rfl⟩) (.base _ ⟨g, .head _, rfl⟩)
            · exact .base _ ⟨g', .tail _ (.head _), rfl⟩
          · exact affPull (i := id) (fun f ⟨q, hq, hf⟩ => by
              rcases List.mem_cons.mp hq with rfl | hqr
              · exact .base f ⟨q, .head _, hf⟩
              · exact .base f ⟨q, .tail _ (.tail _ hqr), hf⟩) (ihr (m / 2) h htail)
      exact haux gs (norm / 2)
    · intro h hh; rcases List.mem_cons.mp hh with rfl | htail
      · exact .base _ ⟨h, .head _, rfl⟩
      · exact affPull (i := id) (fun f ⟨q, hq, hf⟩ => .base f ⟨q, .tail _ hq, hf⟩) (ih (norm / 2) h htail)

private theorem checkCutBranchesOAux_get (chk : List Nat → Cert4O → Bool) (bound expected : Nat)
    (gens : List Nat) (start : Nat) (branches : List Cert4O)
    (h : checkCutBranchesOAux chk bound expected gens start branches = true) :
    ∀ norm, start ≤ norm → norm < expected →
      ∃ br ∈ branches, bound ≤ certOBound br + 1 ∧ chk (hpGens4 gens norm) br = true := by
  induction branches generalizing start with
  | nil =>
    simp only [checkCutBranchesOAux, beq_iff_eq] at h; intro norm h1 h2; omega
  | cons br rest ih =>
    simp only [checkCutBranchesOAux, Bool.and_eq_true, decide_eq_true_eq] at h
    intro norm h1 h2
    by_cases heq : norm = start
    · subst heq; exact ⟨br, .head _, h.1.1, h.1.2⟩
    · obtain ⟨br', hmem, hb, hc⟩ := ih (start + 1) h.2 norm (by omega) h2
      exact ⟨br', .tail _ hmem, hb, hc⟩

private def packBoolList : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * packBoolList bs

private theorem packBoolList_lt : ∀ (cs : List Bool), packBoolList cs < 2 ^ cs.length
  | [] => by simp [packBoolList]
  | b :: bs => by
    have ih := packBoolList_lt bs
    simp only [packBoolList, List.length_cons, Nat.pow_succ]; cases b <;> simp <;> omega

private theorem packBoolList_bit : ∀ (cs : List Bool) (i : Nat) (hi : i < cs.length),
    ((packBoolList cs / 2 ^ i) % 2 == 1) = cs[i]
  | [], _, hi => by cases hi
  | b :: bs, 0, _ => by
    simp only [packBoolList, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]
    cases b <;> simp <;> omega
  | b :: bs, i + 1, hi => by
    simp only [packBoolList, Nat.pow_succ', ← Nat.div_div_eq_div_mul, div2_c2, List.getElem_cons_succ]
    exact packBoolList_bit bs i (by simpa using hi)

theorem decodeWithInputs {X : Type} {k : Nat} {B T T' : Family X}
    (p : Restriction.Program k B T)
    (h : ∀ f, T' f → Restriction.Aff (fun g => B g ∨ T g) f) :
    Restriction.Program k B T' := by
  induction p with
  | done dec =>
    apply Restriction.Program.done
    intro f hf
    exact affPull (i := id) (fun g hg => hg.elim (.base g) (dec g)) (h f hf)
  | @gate k B T u v hu hv rest ih =>
    apply Restriction.Program.gate hu hv
    apply ih
    intro f hf
    exact affPull (i := id) (fun g hg =>
      hg.elim (fun hb => .base g (Or.inl (Or.inl hb))) (fun ht => .base g (Or.inr ht))) (h f hf)

/-- **Master Soundness Theorem for Oracle Polar Certificates (`Cert4O`):**
    Any verified `Cert4O` tree proves `certOBound c ≤ k` for every unrestricted XOR-AND
    circuit `Program k (oracleInputs n oracleForms) (outFam F gens)`. -/
theorem checkCert4O_sound (n : Nat) (hn : n ≤ 11) (P : Pol4Data) (oracleForms : List Nat)
    (horacle : ∀ wf ∈ oracleForms, wf < pow2 n)
    (F : Fin 4 → Signal (Vec n)) (hpol : HasPolar4 n P F) (hwf : Pol4WF n P) :
    ∀ (fuel : Nat) (gens : List Nat) (c : Cert4O),
      checkCert4O n P oracleForms fuel gens c = true →
      ∀ {k : Nat}, Restriction.Program k (oracleInputs n oracleForms) (outFam F gens) →
      certOBound c ≤ k := by
  intro fuel
  induction fuel with
  | zero =>
    intro gens c hchk k _
    cases c with
    | zero => exact Nat.zero_le k
    | elim _ _ _ _ _ _ => cases hchk
    | cut _ _ _ => cases hchk
  | succ fuel ih =>
    intro gens c hchk k p
    cases c with
    | zero => exact Nat.zero_le k
    | elim bound extraMask childMasks vs us child =>
      simp only [checkCert4O, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
                 List.all_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hbnd, hlenVU⟩, _hvsLim⟩, _husLim⟩, hOrth⟩, hAnn⟩, hIso⟩, hBio⟩, hChild⟩
      let extra := xorMask4 gens extraMask
      let hGens := childMasks.map (xorMask4 gens)
      let Emb : Vec n × Bits vs.length → Vec n := fun ⟨x, w⟩ => xorVec x (linCombVec n vs w)
      have hp1 : Restriction.Program k (Mixed vs.length (oracleInputs n oracleForms)) (image Emb (outFam F gens)) :=
        programPull p Emb (C := Mixed vs.length (oracleInputs n oracleForms)) (by
          rintro f (⟨i, rfl⟩ | hinv)
          · have hxi : Restriction.Aff (Mixed vs.length (oracleInputs n oracleForms))
                (fun q : Vec n × Bits vs.length => q.1 i) :=
              .base _ ⟨fun x => x i, zero vs.length, .signal (Or.inl ⟨i, rfl⟩),
                funext (fun ⟨_, _⟩ => by simp [mix, dot_zero])⟩
            exact Restriction.Aff.add hxi (aff_linComb_coord vs i)
          · have hconst : Restriction.pull Emb f = fun q : Vec n × Bits vs.length => f q.1 := by
              funext ⟨x, w⟩
              exact hinv x (linCombVec n vs w) (fun wf hwf' =>
                dotVec_linCombVec_zero n hn wf (horacle wf hwf') vs w (fun v hv => hOrth v hv wf hwf'))
            rw [hconst]
            exact .base _ ⟨f, zero vs.length, .signal (Or.inr hinv),
              funext (fun ⟨_, _⟩ => by simp [mix, dot_zero])⟩)
      have hAnnSound : ∀ h ∈ hGens, ∀ v ∈ vs, ∀ y : Vec n, polEval n P h y (natToVec n v) = false := by
        intro h hh v hv y; rw [polEval_symm hpol]
        exact isZeroPol4Aux_sound n P h v hwf (hAnn h hh v hv) y
      have hIsoSound : ∀ v1 ∈ vs, ∀ v2 ∈ vs, polEval n P extra (natToVec n v1) (natToVec n v2) = false := by
        intro v1 h1 v2 h2; rw [polEval_eq_dotPol4 n hn P extra v1 v2 hwf]; exact hIso v1 h1 v2 h2
      let outs : List (Vec n × Bits vs.length → Bool) :=
        (fun q => target vs.length (comb4 F extra) (extraCoeffs P F extra vs) q.1 q.2) ::
        hGens.map (fun h q => comb4 F h q.1)
      have hp2 : Restriction.Program k (Mixed vs.length (oracleInputs n oracleForms)) (fun f => f ∈ outs) := by
        apply decodeWithInputs hp1
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hmem
        · have heq : (fun q : Vec n × Bits vs.length =>
              target vs.length (comb4 F extra) (extraCoeffs P F extra vs) q.1 q.2) =
              Restriction.pull Emb (comb4 F extra) :=
            funext (fun ⟨x, w⟩ => (comb4_shift_isotropic hpol extra vs hIsoSound x w).symm)
          rw [heq]
          exact affPull (i := Emb) (fun g hg => .base _ (Or.inr ⟨g, hg, rfl⟩))
            (aff_comb4_xorMask4 F gens extraMask)
        · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hmem
          obtain ⟨cm, hcm, rfl⟩ := List.mem_map.mp hh
          obtain ⟨ch, hch⟩ := comb4_shift_annihilated hpol (xorMask4 gens cm) vs
            (hAnnSound (xorMask4 gens cm) (List.mem_map.mpr ⟨cm, hcm, rfl⟩))
          have hpull : Restriction.Aff (fun g => Mixed vs.length (oracleInputs n oracleForms) g ∨
              image Emb (outFam F gens) g) (Restriction.pull Emb (comb4 F (xorMask4 gens cm))) :=
            affPull (i := Emb) (fun g hg => .base _ (Or.inr ⟨g, hg, rfl⟩))
              (aff_comb4_xorMask4 F gens cm)
          have hdot : Restriction.Aff (fun g => Mixed vs.length (oracleInputs n oracleForms) g ∨
              image Emb (outFam F gens) g) (fun q : Vec n × Bits vs.length => dot vs.length ch q.2) :=
            affPull (i := id) (fun g hg => .base g (Or.inl hg)) (aff_dot_bits vs.length ch)
          have heq : (fun q : Vec n × Bits vs.length => comb4 F (xorMask4 gens cm) q.1) =
              plus (Restriction.pull Emb (comb4 F (xorMask4 gens cm))) (fun q => dot vs.length ch q.2) := by
            funext ⟨x, w⟩
            simp only [plus, Restriction.pull, Emb, hch x w]
            cases comb4 F (xorMask4 gens cm) x <;> cases dot vs.length ch w <;> rfl
          rw [heq]; exact .add hpull hdot
      have hind := checkBiorth_indep hn hpol hwf extra vs us hBio hlenVU
      obtain ⟨r, _sec, hk_eq, pr⟩ := eliminate_multi k vs.length (oracleInputs n oracleForms)
        [(comb4 F extra, extraCoeffs P F extra vs)] hind outs
        (by intro tc htc; simp only [List.mem_cons, List.not_mem_nil, or_false] at htc; rw [htc]; exact .head _)
        (program_to_pv hp2)
      have pr' : Restriction.Program r (oracleInputs n oracleForms) (outFam F hGens) := by
        apply decode (pv_to_program pr)
        rintro f ⟨h, hh, rfl⟩
        exact .base _ (List.mem_map.mpr ⟨fun q => comb4 F h q.1,
          .tail _ (List.mem_map.mpr ⟨h, hh, rfl⟩), rfl⟩)
      have hih := ih hGens child hChild pr'
      change bound ≤ k; omega
    | cut bound witnessV branches =>
      simp only [checkCert4O, Bool.and_eq_true, decide_eq_true_eq,
                 Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, List.any_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨hb2, hne⟩, _hwLim⟩, hOrth⟩, ⟨g0, hg0, hnz⟩⟩, hbrs⟩
      cases k with
      | zero =>
        cases p with
        | done dec =>
          have haff := dec _ ⟨g0, hg0, rfl⟩
          have hvOrth : ∀ wf ∈ oracleForms, dotVec n wf (natToVec n witnessV) = false := fun wf hwf' => by
            rw [dotVec_natToVec n hn wf witnessV (horacle wf hwf')]; exact hOrth wf hwf'
          have hzero : ∀ y : Vec n, polEval n P g0 (natToVec n witnessV) y = false := fun y => by
            rw [polEval_symm hpol, ← hasPolar4_comb hpol g0 y (natToVec n witnessV)]
            exact aff_oracle_polar_zero oracleForms haff (natToVec n witnessV) hvOrth y
          have hcol0 : ∀ j : Fin n, colPol4 P g0 witnessV j.val = false := fun j => by
            rw [← polEval_basis_eq_colPol4 n P g0 witnessV j hwf]; exact hzero (basisVec n j)
          have his0 : ∀ m ≤ n, isZeroPol4Aux P g0 witnessV m = true := by
            intro m; induction m with
            | zero => intro _; rfl
            | succ m ihm =>
              intro hm; simp only [isZeroPol4Aux, Bool.and_eq_true, Bool.not_eq_true']
              exact ⟨hcol0 ⟨m, by omega⟩, ihm (by omega)⟩
          rw [his0 n (Nat.le_refl n)] at hnz; cases hnz
      | succ k' =>
        obtain ⟨C, w, pref, hlast⟩ := lastCut p
        have hex_cs : ∀ (gs : List Nat),
            (∀ f, outFam F gs f → ∃ (c : Bool) (b : Signal (Vec n)), Restriction.Aff C b ∧ f = plus b (scale c w)) →
            ∃ cs : List Bool, ∃ hlen' : cs.length = gs.length,
              ∀ (i : Nat) (hi : i < gs.length),
                ∃ b : Signal (Vec n), Restriction.Aff C b ∧
                  comb4 F gs[i] = plus b (scale (cs[i]'(by omega)) w) := by
          intro gs; induction gs with
          | nil => intro _; exact ⟨[], rfl, fun _ hi => by cases hi⟩
          | cons g gs ihg =>
            intro hl
            obtain ⟨c0, b0, hb0, heq0⟩ := hl (comb4 F g) ⟨g, .head _, rfl⟩
            obtain ⟨cs', hl', hd'⟩ := ihg (fun f ⟨q, hq, hf⟩ => hl f ⟨q, .tail _ hq, hf⟩)
            refine ⟨c0 :: cs', by simp [hl'], fun i hi => ?_⟩
            cases i with
            | zero => exact ⟨b0, hb0, heq0⟩
            | succ i => exact hd' i (by simpa using hi)
        obtain ⟨cs, hlen_cs, hdec⟩ := hex_cs gens hlast
        let norm := packBoolList cs
        by_cases hnorm0 : norm = 0
        · have hallFalse : ∀ (i : Nat) (hi : i < gens.length), cs[i]'(by omega) = false := by
            intro i hi; have hb := packBoolList_bit cs i (by omega)
            rw [show packBoolList cs = 0 from hnorm0] at hb
            simpa [Nat.zero_div] using hb.symm
          have hpref1 : Restriction.Program k' (oracleInputs n oracleForms) (outFam F (hpGens4 gens 1)) := by
            apply decode pref; rintro f ⟨h, hh, rfl⟩
            have hAffSpan : ∀ g, Restriction.Aff (outFam F gens) g → Restriction.Aff C g := by
              intro g hg; induction hg with
              | konst c => exact .konst c
              | add _ _ ih1 ih2 => exact .add ih1 ih2
              | base g0 hg0 =>
                obtain ⟨q, hq, rfl⟩ := hg0
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
                obtain ⟨b, hb, heq⟩ := hdec i hi
                rw [hallFalse i hi] at heq
                have htriv : plus b (scale false w) = b := funext (fun x => by simp [plus, scale])
                rw [heq, htriv]; exact hb
            exact hAffSpan _ (hpGens4_in_span F gens 1 h hh)
          have hlt1 : 1 < pow2 gens.length := by
            rw [pow2_eq]
            cases gens with
            | nil => exact False.elim (hne rfl)
            | cons _ gs =>
              have hpos : 0 < 2 ^ gs.length := Nat.two_pow_pos _
              simp [Nat.pow_succ]; omega
          obtain ⟨br, _, hbrBnd, hbrChk⟩ := checkCutBranchesOAux_get _ bound (pow2 gens.length) gens 1 branches hbrs 1 (Nat.le_refl 1) hlt1
          have hih := ih (hpGens4 gens 1) br hbrChk hpref1
          change bound ≤ k' + 1; omega
        · have hpos : 0 < norm := Nat.pos_of_ne_zero hnorm0
          have hlt : norm < pow2 gens.length := by
            rw [pow2_eq, ← hlen_cs]; exact packBoolList_lt cs
          have hprefN : Restriction.Program k' (oracleInputs n oracleForms) (outFam F (hpGens4 gens norm)) := by
            apply decode pref; rintro f ⟨h, hh, rfl⟩
            exact hpGens4_in_prefix F gens cs hlen_cs hdec norm
              (fun i hi => packBoolList_bit cs i (by omega)) hpos h hh
          obtain ⟨br, _, hbrBnd, hbrChk⟩ := checkCutBranchesOAux_get _ bound (pow2 gens.length) gens 1 branches hbrs norm hpos hlt
          have hih := ih (hpGens4 gens norm) br hbrChk hprefN
          change bound ≤ k' + 1; omega

/-! ### 5. Hyperplane Restriction (`restrictPol`, `restrictForm`, `checkRestrictPol_sound`) -/

def restrictVecEmb (n w : Nat) (c : Bool) (y : Vec (n - 1)) : Vec n :=
  let p := ctz11 w
  fun i =>
    if i.val == p then
      xor c ((List.finRange (n - 1)).foldr (fun j acc =>
        let orig := if j.val < p then j.val else j.val + 1
        xor (bit11 w orig && y j) acc) false)
    else if i.val < p then
      if hlt : i.val < n - 1 then y ⟨i.val, hlt⟩ else false
    else
      if hlt : i.val - 1 < n - 1 then y ⟨i.val - 1, hlt⟩ else false

theorem dotVec_restrictVecEmb (n w : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n)
    (c : Bool) (y : Vec (n - 1)) :
    dotVec n w (restrictVecEmb n w c y) = c := by
  have ⟨hp_lt, hp_bit⟩ := bit11_ctz11 n w hn h0 hw
  let p := ctz11 w
  have hp_lt' : p < n := hp_lt
  have hp_bit' : bit11 w p = true := hp_bit
  have hn1 : 1 ≤ n := by omega
  have hsum : ∀ (L : List (Fin n)) (M : List (Fin (n - 1))),
      L.Nodup → M.Nodup →
      (∀ i : Fin n, i.val ≠ p → (i ∈ L ↔ ∃ j ∈ M, (if j.val < p then j.val else j.val + 1) = i.val)) →
      (⟨p, hp_lt'⟩ : Fin n) ∈ L →
      L.foldr (fun i acc => xor (bit11 w i.val && restrictVecEmb n w c y i) acc) false =
      xor c (xor
        (M.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && y j) acc) false)
        ((List.finRange (n - 1)).foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && y j) acc) false)) := by
    intro L M hndL hndM hbij hpIn
    have hsplit : ∀ (K : List (Fin n)), K.Nodup →
        K.foldr (fun i acc => xor (bit11 w i.val && restrictVecEmb n w c y i) acc) false =
        xor (if (⟨p, hp_lt'⟩ : Fin n) ∈ K then restrictVecEmb n w c y ⟨p, hp_lt'⟩ else false)
            ((K.filter (fun i => i.val != p)).foldr (fun i acc => xor (bit11 w i.val && restrictVecEmb n w c y i) acc) false) := by
      intro K; induction K with
      | nil => intro _; rfl
      | cons a as ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        rw [List.foldr_cons, ih hnd.2]
        by_cases ha : a = ⟨p, hp_lt'⟩
        · subst ha
          have hnot : (⟨p, hp_lt'⟩ : Fin n) ∉ as := hnd.1
          simp [hp_bit', hnot]
        · have hne : a.val ≠ p := fun h => ha (Fin.ext h)
          have hfilt : (a.val != p) = true := bne_iff_ne.mpr hne
          have hne_sym : (⟨p, hp_lt'⟩ : Fin n) ≠ a := Ne.symm ha
          simp only [List.filter_cons, hfilt, ↓reduceIte, List.foldr_cons, List.mem_cons, hne_sym, false_or]
          generalize (bit11 w a.val && restrictVecEmb n w c y a) = t1
          generalize (if (⟨p, hp_lt'⟩ : Fin n) ∈ as then restrictVecEmb n w c y ⟨p, hp_lt'⟩ else false) = t2
          generalize (as.filter (fun i => i.val != p)).foldr (fun i acc => xor (bit11 w i.val && restrictVecEmb n w c y i) acc) false = t3
          cases t1 <;> cases t2 <;> cases t3 <;> rfl
    rw [hsplit L hndL]; simp only [hpIn, ↓reduceIte]
    have heq_f : (L.filter (fun i => i.val != p)).foldr (fun i acc => xor (bit11 w i.val && restrictVecEmb n w c y i) acc) false =
        M.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && y j) acc) false := by
      let embJ : Fin (n - 1) → Fin n := fun j => ⟨if j.val < p then j.val else j.val + 1, by have := j.isLt; split <;> omega⟩
      have hinj : Function.Injective embJ := by
        intro j1 j2 h; have hv := congrArg Fin.val h; dsimp [embJ] at hv
        split at hv <;> split at hv <;> exact Fin.ext (by omega)
      have hval : ∀ j : Fin (n - 1),
          (bit11 w (embJ j).val && restrictVecEmb n w c y (embJ j)) =
          (bit11 w (if j.val < p then j.val else j.val + 1) && y j) := by
        intro j; simp only [embJ, restrictVecEmb]
        have hp_eq : ctz11 w = p := rfl
        rw [hp_eq]
        by_cases hlt : j.val < p
        · have hne : (j.val == p) = false := beq_false_of_ne (by omega)
          have hjlt : j.val < n - 1 := j.isLt
          simp only [hlt, ↓reduceIte, hne, Bool.false_eq_true, hjlt, ↓reduceDIte]
        · have hne : (j.val + 1 == p) = false := beq_false_of_ne (by omega)
          have hnl : ¬ (j.val + 1 < p) := by omega
          have hjlt : j.val < n - 1 := j.isLt
          simp only [hlt, ↓reduceIte, hne, Bool.false_eq_true, hnl, Nat.add_sub_cancel, hjlt, ↓reduceDIte]
      have hfold_perm : ∀ (A B : List (Fin n)), A.Nodup → B.Nodup → (∀ x, x ∈ A ↔ x ∈ B) →
          ∀ f : Fin n → Bool, A.foldr (fun x acc => xor (f x) acc) false = B.foldr (fun x acc => xor (f x) acc) false := by
        intro A; induction A with
        | nil =>
          intro B _ _ hmem f
          cases B with
          | nil => rfl
          | cons b _ => exact False.elim (by simpa using (hmem b).mpr (.head _))
        | cons a as ih =>
          intro B hndA hndB hmem f
          rw [List.nodup_cons] at hndA
          have haB : a ∈ B := (hmem a).mp (.head _)
          have hdel : ∀ (C : List (Fin n)), C.Nodup → a ∈ C →
              C.foldr (fun x acc => xor (f x) acc) false =
              xor (f a) ((C.erase a).foldr (fun x acc => xor (f x) acc) false) := by
            intro C; induction C with
            | nil => intro _ hm; cases hm
            | cons x xs ihx =>
              intro hndC hm; rw [List.nodup_cons] at hndC
              by_cases hxa : x = a
              · subst hxa; simp [List.erase_cons_head]
              · have hne : (x == a) = false := beq_false_of_ne hxa
                rcases List.mem_cons.mp hm with rfl | htail
                · exact False.elim (hxa rfl)
                · simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.foldr_cons]
                  rw [ihx hndC.2 htail]
                  cases f x <;> cases f a <;> cases (xs.erase a).foldr (fun x acc => xor (f x) acc) false <;> rfl
          rw [List.foldr_cons, hdel B hndB haB]
          congr 1
          apply ih (B.erase a) hndA.2 (hndB.erase a)
          intro x; constructor
          · intro hx
            have hne : x ≠ a := fun h => hndA.1 (h ▸ hx)
            exact (List.mem_erase_of_ne hne).mpr ((hmem x).mp (.tail _ hx))
          · intro hx
            have hne : x ≠ a := by
              intro h; subst h; exact (List.Nodup.not_mem_erase hndB) hx
            rcases List.mem_cons.mp ((hmem x).mpr (List.mem_of_mem_erase hx)) with rfl | htail
            · exact False.elim (hne rfl)
            · exact htail
      have hM_eq : ∀ (K : List (Fin (n - 1))),
          (K.map embJ).foldr (fun i acc => xor (bit11 w i.val && restrictVecEmb n w c y i) acc) false =
          K.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && y j) acc) false := by
        intro K; induction K with
        | nil => rfl
        | cons j js ih => simp only [List.map_cons, List.foldr_cons, hval j, ih]
      have hnd_map : ∀ (K : List (Fin (n - 1))), K.Nodup → (K.map embJ).Nodup := by
        intro K; induction K with
        | nil => intro _; exact List.Pairwise.nil
        | cons j js ih =>
          intro hnd; rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hnd.2⟩
          obtain ⟨j', hj', heq⟩ := List.mem_map.mp hm
          exact hnd.1 ((hinj heq) ▸ hj')
      rw [← hM_eq M]
      apply hfold_perm _ _ (hndL.filter _) (hnd_map M hndM)
      intro x; simp only [List.mem_filter, bne_iff_ne, List.mem_map]
      constructor
      · rintro ⟨hxL, hxp⟩
        obtain ⟨j, hjM, hjv⟩ := (hbij x hxp).mp hxL
        exact ⟨j, hjM, Fin.ext hjv⟩
      · rintro ⟨j, hjM, rfl⟩
        have hxp : (embJ j).val ≠ p := by dsimp [embJ]; split <;> omega
        exact ⟨(hbij (embJ j) hxp).mpr ⟨j, hjM, rfl⟩, hxp⟩
    rw [heq_f]
    have hp_eq : ctz11 w = p := rfl
    simp only [restrictVecEmb, hp_eq, beq_self_eq_true, ↓reduceIte]
    generalize M.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && y j) acc) false = s1
    generalize (List.finRange (n - 1)).foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && y j) acc) false = s2
    cases c <;> cases s1 <;> cases s2 <;> rfl
  have hmain := hsum (List.finRange n) (List.finRange (n - 1)) (List.nodup_finRange n) (List.nodup_finRange (n - 1))
    (fun i hne => by
      have hi := i.isLt
      simp only [List.mem_finRange, true_iff]
      by_cases hlt : i.val < p
      · exact ⟨⟨i.val, by omega⟩, trivial, by simp [hlt]⟩
      · exact ⟨⟨i.val - 1, by omega⟩, trivial, by
          have hge : ¬ (i.val - 1 < p) := by omega
          simp [hge]; omega⟩)
    (List.mem_finRange _)
  unfold dotVec; rw [hmain]
  generalize (List.finRange (n - 1)).foldr _ false = s
  cases c <;> cases s <;> rfl

def restrictFormAux (w f p : Nat) (fp : Bool) : Nat → Nat → Nat → Nat
  | _, _, 0 => 0
  | i, b, rem + 1 =>
    if i == p then restrictFormAux w f p fp (i + 1) b rem
    else
      let bit := xor (bit11 f i) (fp && bit11 w i)
      (if bit then pow2 b else 0) + restrictFormAux w f p fp (i + 1) (b + 1) rem

/-- Linear restriction of a form `f` onto `⟨w, z⟩ = 0` (matching `ctz11 w`). -/
def restrictForm (n w f : Nat) : Nat :=
  let p := ctz11 w
  restrictFormAux w f p (bit11 f p) 0 0 n

theorem restrictForm_lt (n w f : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n) :
    restrictForm n w f < pow2 (n - 1) := by
  have ⟨hp_lt, _⟩ := bit11_ctz11 n w hn h0 hw
  unfold restrictForm
  have haux : ∀ i b rem, i + rem = n → b = (if i ≤ ctz11 w then i else i - 1) →
      restrictFormAux w f (ctz11 w) (bit11 f (ctz11 w)) i b rem < pow2 (n - 1) - (pow2 b - 1) := by
    intro i b rem; induction rem generalizing i b with
    | zero =>
      intro hir hb
      have hb' : b = n - 1 := by
        have hnot : ¬ (i ≤ ctz11 w) := by omega
        simp only [hnot, ↓reduceIte] at hb; omega
      subst hb'
      simp only [restrictFormAux]
      rw [pow2_eq]; have : 0 < 2 ^ (n - 1) := Nat.two_pow_pos _; omega
    | succ rem ih =>
      intro hir hb
      simp only [restrictFormAux]
      by_cases hip : i = ctz11 w
      · subst hip
        simp only [beq_self_eq_true, ↓reduceIte]
        simp only [Nat.le_refl, ↓reduceIte] at hb
        exact ih (ctz11 w + 1) b (by omega) (by split <;> omega)
      · have hne : (i == ctz11 w) = false := beq_false_of_ne hip
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have h1 := ih (i + 1) (b + 1) (by omega) (by
          by_cases hle : i ≤ ctz11 w
          · simp only [hle, ↓reduceIte] at hb; split <;> omega
          · simp only [hle, ↓reduceIte] at hb; split <;> omega)
        have hblt : b < n - 1 := by
          by_cases hle : i ≤ ctz11 w <;> simp only [hle, ↓reduceIte] at hb <;> omega
        have hpow : pow2 (b + 1) = 2 * pow2 b := by rw [pow2_eq, pow2_eq, Nat.pow_succ]; omega
        have hle2 : pow2 (b + 1) ≤ pow2 (n - 1) := by
          rw [pow2_eq, pow2_eq]; exact Nat.pow_le_pow_right (by omega) (by omega)
        have hppos : 0 < pow2 b := by rw [pow2_eq]; exact Nat.two_pow_pos _
        cases xor (bit11 f i) (bit11 f (ctz11 w) && bit11 w i) <;> simp <;> omega
  have h0' := haux 0 0 n (by omega) (by simp)
  simpa [pow2] using h0'

private theorem range_foldr_eq_pack11 (m : Nat) (hm : m ≤ 11) (g : Nat → Bool) :
    (List.range m).foldr (fun jj acc => (if g jj then pow2 jj else 0) + acc) 0 =
    pack11 (if 0 < m then g 0 else false) (if 1 < m then g 1 else false)
           (if 2 < m then g 2 else false) (if 3 < m then g 3 else false)
           (if 4 < m then g 4 else false) (if 5 < m then g 5 else false)
           (if 6 < m then g 6 else false) (if 7 < m then g 7 else false)
           (if 8 < m then g 8 else false) (if 9 < m then g 9 else false)
           (if 10 < m then g 10 else false) := by
  match m with
  | 0 => simp [pack11]
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
    simp [List.range_succ, pack11, pow2]; try omega
  | _ + 12 => omega

theorem restrictForm_bit (n w f : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n) (j : Fin (n - 1)) :
    bit11 (restrictForm n w f) j.val =
    let p := ctz11 w
    let orig := if j.val < p then j.val else j.val + 1
    xor (bit11 f orig) (bit11 f p && bit11 w orig) := by
  have ⟨hp_lt, _⟩ := bit11_ctz11 n w hn h0 hw
  let p := ctz11 w
  have hp_lt' : p < n := hp_lt
  let fp := bit11 f p
  have hval : ∀ i b rem, i + rem = n → b = (if i ≤ p then i else i - 1) →
      restrictFormAux w f p fp i b rem =
      ((List.range (n - 1 - b)).foldr (fun k acc =>
        let jj := b + k
        let orig := if jj < p then jj else jj + 1
        (if xor (bit11 f orig) (fp && bit11 w orig) then pow2 jj else 0) + acc) 0) := by
    intro i b rem; induction rem generalizing i b with
    | zero =>
      intro hir hb
      have hb' : b = n - 1 := by
        have hnot : ¬ (i ≤ p) := by omega
        simp only [hnot, ↓reduceIte] at hb; omega
      simp [restrictFormAux, hb']
    | succ rem ih =>
      intro hir hb
      simp only [restrictFormAux]
      by_cases hip : i = p
      · subst hip; simp only [beq_self_eq_true, ↓reduceIte]
        simp only [Nat.le_refl, ↓reduceIte] at hb
        exact ih (p + 1) b (by omega) (by split <;> omega)
      · have hne : (i == p) = false := beq_false_of_ne hip
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hblt : b < n - 1 := by by_cases hle : i ≤ p <;> simp only [hle, ↓reduceIte] at hb <;> omega
        have hsub : n - 1 - b = (n - 1 - (b + 1)) + 1 := by omega
        have hrange : ∀ m, List.range (m + 1) = 0 :: (List.range m).map Nat.succ := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            calc List.range (m + 1 + 1) = List.range (m + 1) ++ [m + 1] := List.range_succ
              _ = (0 :: (List.range m).map Nat.succ) ++ [m + 1] := by rw [ihm]
              _ = 0 :: (List.range m ++ [m]).map Nat.succ := by simp [List.map_append]
              _ = 0 :: (List.range (m + 1)).map Nat.succ := by rw [← List.range_succ]
        rw [ih (i + 1) (b + 1) (by omega) (by by_cases hle : i ≤ p <;> simp only [hle, ↓reduceIte] at hb <;> split <;> omega),
            hsub, hrange, List.foldr_cons, List.foldr_map]
        have horig : (if b < p then b else b + 1) = i := by
          by_cases hle : i ≤ p <;> simp only [hle, ↓reduceIte] at hb <;> split <;> omega
        simp only [Nat.add_zero, horig]
        congr 1; congr 1; funext k acc
        have : b + (k + 1) = b + 1 + k := by omega
        simp only [this]
  have hfull : restrictForm n w f =
      (List.range (n - 1)).foldr (fun jj acc =>
        let orig := if jj < p then jj else jj + 1
        (if xor (bit11 f orig) (fp && bit11 w orig) then pow2 jj else 0) + acc) 0 := by
    have h0' := hval 0 0 n (by omega) (by simp)
    simpa [restrictForm] using h0'
  let g (jj : Nat) : Bool :=
    let orig := if jj < p then jj else jj + 1
    xor (bit11 f orig) (fp && bit11 w orig)
  have hpack := range_foldr_eq_pack11 (n - 1) (by omega) g
  rw [hfull, show (List.range (n - 1)).foldr (fun jj acc =>
      let orig := if jj < p then jj else jj + 1
      (if xor (bit11 f orig) (fp && bit11 w orig) then pow2 jj else 0) + acc) 0 =
      (List.range (n - 1)).foldr (fun jj acc => (if g jj then pow2 jj else 0) + acc) 0 from rfl, hpack]
  have hp11 := bit11_pack11
    (if 0 < n - 1 then g 0 else false) (if 1 < n - 1 then g 1 else false)
    (if 2 < n - 1 then g 2 else false) (if 3 < n - 1 then g 3 else false)
    (if 4 < n - 1 then g 4 else false) (if 5 < n - 1 then g 5 else false)
    (if 6 < n - 1 then g 6 else false) (if 7 < n - 1 then g 7 else false)
    (if 8 < n - 1 then g 8 else false) (if 9 < n - 1 then g 9 else false)
    (if 10 < n - 1 then g 10 else false)
  have hjlt : j.val < n - 1 := j.isLt
  match hj : j.val with
  | 0 => rw [hj] at hjlt; simpa [bit11, hjlt, g, fp, p] using hp11.1
  | 1 => rw [hj] at hjlt; simpa [bit11, hjlt, g, fp, p] using hp11.2.1
  | 2 => rw [hj] at hjlt; simpa [bit11, hjlt, g, fp, p] using hp11.2.2.1
  | 3 => rw [hj] at hjlt; simpa [bit11, hjlt, g, fp, p] using hp11.2.2.2.1
  | 4 => rw [hj] at hjlt; simpa [bit11, hjlt, g, fp, p] using hp11.2.2.2.2.1
  | 5 => rw [hj] at hjlt; simpa [bit11, hjlt, g, fp, p] using hp11.2.2.2.2.2.1
  | 6 => rw [hj] at hjlt; simpa [bit11, hjlt, g, fp, p] using hp11.2.2.2.2.2.2.1
  | 7 => rw [hj] at hjlt; simpa [bit11, hjlt, g, fp, p] using hp11.2.2.2.2.2.2.2.1
  | 8 => rw [hj] at hjlt; simpa [bit11, hjlt, g, fp, p] using hp11.2.2.2.2.2.2.2.2.1
  | 9 => rw [hj] at hjlt; simpa [bit11, hjlt, g, fp, p] using hp11.2.2.2.2.2.2.2.2.2.1
  | 10 => omega
  | _ + 11 => omega

theorem dotVec_pull_restrictVecEmb (n w f : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n)
    (c : Bool) (y : Vec (n - 1)) :
    dotVec n f (restrictVecEmb n w c y) =
    xor (bit11 f (ctz11 w) && c) (dotVec (n - 1) (restrictForm n w f) y) := by
  have ⟨hp_lt, _⟩ := bit11_ctz11 n w hn h0 hw
  let p := ctz11 w
  have hp_lt' : p < n := hp_lt
  have hsplit : ∀ (K : List (Fin n)), K.Nodup →
      K.foldr (fun i acc => xor (bit11 f i.val && restrictVecEmb n w c y i) acc) false =
      xor (if (⟨p, hp_lt'⟩ : Fin n) ∈ K then bit11 f p && restrictVecEmb n w c y ⟨p, hp_lt'⟩ else false)
          ((K.filter (fun i => i.val != p)).foldr (fun i acc => xor (bit11 f i.val && restrictVecEmb n w c y i) acc) false) := by
    intro K; induction K with
    | nil => intro _; rfl
    | cons a as ih =>
      intro hnd; rw [List.nodup_cons] at hnd; rw [List.foldr_cons, ih hnd.2]
      by_cases ha : a = ⟨p, hp_lt'⟩
      · subst ha; have hnot : (⟨p, hp_lt'⟩ : Fin n) ∉ as := hnd.1
        simp [hnot]
      · have hne : a.val ≠ p := fun h => ha (Fin.ext h)
        have hfilt : (a.val != p) = true := bne_iff_ne.mpr hne
        have hne_sym : (⟨p, hp_lt'⟩ : Fin n) ≠ a := Ne.symm ha
        simp only [List.filter_cons, hfilt, ↓reduceIte, List.foldr_cons, List.mem_cons, hne_sym, false_or]
        generalize (bit11 f a.val && restrictVecEmb n w c y a) = t1
        generalize (if (⟨p, hp_lt'⟩ : Fin n) ∈ as then bit11 f p && restrictVecEmb n w c y ⟨p, hp_lt'⟩ else false) = t2
        generalize (as.filter (fun i => i.val != p)).foldr (fun i acc => xor (bit11 f i.val && restrictVecEmb n w c y i) acc) false = t3
        cases t1 <;> cases t2 <;> cases t3 <;> rfl
  unfold dotVec
  rw [hsplit (List.finRange n) (List.nodup_finRange n)]
  simp only [List.mem_finRange, ↓reduceIte]
  let embJ : Fin (n - 1) → Fin n := fun j => ⟨if j.val < p then j.val else j.val + 1, by have := j.isLt; split <;> omega⟩
  have hinj : Function.Injective embJ := by
    intro j1 j2 h; have hv := congrArg Fin.val h; dsimp [embJ] at hv
    split at hv <;> split at hv <;> exact Fin.ext (by omega)
  have hfold_perm : ∀ (A B : List (Fin n)), A.Nodup → B.Nodup → (∀ x, x ∈ A ↔ x ∈ B) →
      ∀ g : Fin n → Bool, A.foldr (fun x acc => xor (g x) acc) false = B.foldr (fun x acc => xor (g x) acc) false := by
    intro A; induction A with
    | nil =>
      intro B _ _ hmem g; cases B with
      | nil => rfl | cons b _ => exact False.elim (by simpa using (hmem b).mpr (.head _))
    | cons a as ih =>
      intro B hndA hndB hmem g; rw [List.nodup_cons] at hndA
      have haB : a ∈ B := (hmem a).mp (.head _)
      have hdel : ∀ (C : List (Fin n)), C.Nodup → a ∈ C →
          C.foldr (fun x acc => xor (g x) acc) false =
          xor (g a) ((C.erase a).foldr (fun x acc => xor (g x) acc) false) := by
        intro C; induction C with
        | nil => intro _ hm; cases hm
        | cons x xs ihx =>
          intro hndC hm; rw [List.nodup_cons] at hndC
          by_cases hxa : x = a
          · subst hxa; simp [List.erase_cons_head]
          · have hne : (x == a) = false := beq_false_of_ne hxa
            rcases List.mem_cons.mp hm with rfl | htail
            · exact False.elim (hxa rfl)
            · simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.foldr_cons]
              rw [ihx hndC.2 htail]
              cases g x <;> cases g a <;> cases (xs.erase a).foldr (fun x acc => xor (g x) acc) false <;> rfl
      rw [List.foldr_cons, hdel B hndB haB]; congr 1
      apply ih (B.erase a) hndA.2 (hndB.erase a)
      intro x; constructor
      · intro hx; exact (List.mem_erase_of_ne (fun h => by subst h; exact hndA.1 hx)).mpr ((hmem x).mp (.tail _ hx))
      · intro hx
        have hne : x ≠ a := fun h => by subst h; exact (List.Nodup.not_mem_erase hndB) hx
        rcases List.mem_cons.mp ((hmem x).mpr (List.mem_of_mem_erase hx)) with rfl | htail
        · exact False.elim (hne rfl)
        · exact htail
  have hfilt_eq : ((List.finRange n).filter (fun i => i.val != p)).foldr
      (fun i acc => xor (bit11 f i.val && restrictVecEmb n w c y i) acc) false =
      (List.finRange (n - 1)).foldr (fun j acc =>
        xor (bit11 f (if j.val < p then j.val else j.val + 1) && y j) acc) false := by
    have hnd_map : ∀ (K : List (Fin (n - 1))), K.Nodup → (K.map embJ).Nodup := by
      intro K; induction K with
      | nil => intro _; exact List.Pairwise.nil
      | cons j js ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2⟩
        obtain ⟨j', hj', heq⟩ := List.mem_map.mp hm
        exact hnd.1 ((hinj heq) ▸ hj')
    have h1 := hfold_perm ((List.finRange n).filter (fun i => i.val != p))
      ((List.finRange (n - 1)).map embJ)
      ((List.nodup_finRange n).filter _) (hnd_map _ (List.nodup_finRange (n - 1)))
      (fun x => by
        simp only [List.mem_filter, List.mem_finRange, true_and, bne_iff_ne, List.mem_map]
        constructor
        · intro hne
          have hx := x.isLt
          by_cases hlt : x.val < p
          · exact ⟨⟨x.val, by omega⟩, Fin.ext (by simp [embJ, hlt])⟩
          · exact ⟨⟨x.val - 1, by omega⟩, Fin.ext (by
              have hnl : ¬ (x.val - 1 < p) := by omega
              simp [embJ, hnl]; omega)⟩
        · rintro ⟨j, rfl⟩; dsimp [embJ]; split <;> omega)
      (fun i => bit11 f i.val && restrictVecEmb n w c y i)
    rw [h1]
    have hmap : ∀ L : List (Fin (n - 1)),
        (L.map embJ).foldr (fun i acc => xor (bit11 f i.val && restrictVecEmb n w c y i) acc) false =
        L.foldr (fun j acc => xor (bit11 f (if j.val < p then j.val else j.val + 1) && y j) acc) false := by
      intro L; induction L with
      | nil => rfl
      | cons j js ih =>
        simp only [List.map_cons, List.foldr_cons, ih]
        congr 1; congr 1
        simp only [embJ, restrictVecEmb]
        have hp_eq : ctz11 w = p := rfl
        rw [hp_eq]
        by_cases hlt : j.val < p
        · have hne : (j.val == p) = false := beq_false_of_ne (by omega)
          have hjlt : j.val < n - 1 := j.isLt
          simp only [hlt, ↓reduceIte, hne, Bool.false_eq_true, hjlt, ↓reduceDIte]
        · have hne : (j.val + 1 == p) = false := beq_false_of_ne (by omega)
          have hnl : ¬ (j.val + 1 < p) := by omega
          have hjlt : j.val < n - 1 := j.isLt
          simp only [hlt, ↓reduceIte, hne, Bool.false_eq_true, hnl, Nat.add_sub_cancel, hjlt, ↓reduceDIte]
    exact hmap (List.finRange (n - 1))
  rw [hfilt_eq]
  have hp_eq : ctz11 w = p := rfl
  simp only [restrictVecEmb, hp_eq, beq_self_eq_true, ↓reduceIte]
  -- Combine foldr over Fin (n - 1)
  have hcomb : ∀ (L : List (Fin (n - 1))),
      xor (bit11 f p && xor c (L.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && y j) acc) false))
          (L.foldr (fun j acc => xor (bit11 f (if j.val < p then j.val else j.val + 1) && y j) acc) false) =
      xor (bit11 f p && c)
          (L.foldr (fun j acc => xor (xor (bit11 f (if j.val < p then j.val else j.val + 1))
            (bit11 f p && bit11 w (if j.val < p then j.val else j.val + 1)) && y j) acc) false) := by
    intro L; induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.foldr_cons]
      have := ih
      revert this
      generalize as.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && y j) acc) false = sw
      generalize as.foldr (fun j acc => xor (bit11 f (if j.val < p then j.val else j.val + 1) && y j) acc) false = sf
      generalize as.foldr (fun j acc => xor (xor (bit11 f (if j.val < p then j.val else j.val + 1))
        (bit11 f p && bit11 w (if j.val < p then j.val else j.val + 1)) && y j) acc) false = sr
      generalize bit11 f p = fp; generalize bit11 w (if a.val < p then a.val else a.val + 1) = wa
      generalize bit11 f (if a.val < p then a.val else a.val + 1) = fa; generalize y a = ya
      cases fp <;> cases c <;> cases wa <;> cases fa <;> cases ya <;> cases sw <;> cases sf <;> cases sr <;> decide
  rw [hcomb (List.finRange (n - 1))]
  congr 1; congr 1; funext j acc
  rw [restrictForm_bit n w f hn h0 hw j]

theorem restrictVecEmb_aff (n w : Nat) (c : Bool) (i : Fin n) :
    Restriction.Aff (rawInputs (n - 1)) (fun y => restrictVecEmb n w c y i) := by
  simp only [restrictVecEmb]
  by_cases hp : i.val = ctz11 w
  · simp only [hp, beq_self_eq_true, ↓reduceIte]
    have hfold : ∀ (L : List (Fin (n - 1))),
        Restriction.Aff (rawInputs (n - 1)) (fun y => L.foldr (fun j acc =>
          xor (bit11 w (if j.val < ctz11 w then j.val else j.val + 1) && y j) acc) false) := by
      intro L; induction L with
      | nil => exact .konst false
      | cons j js ih =>
        cases hbj : bit11 w (if j.val < ctz11 w then j.val else j.val + 1)
        · simpa [List.foldr_cons, hbj] using ih
        · have heq : (fun y : Vec (n - 1) => (j :: js).foldr (fun j' acc =>
              xor (bit11 w (if j'.val < ctz11 w then j'.val else j'.val + 1) && y j') acc) false) =
              plus (fun y => y j) (fun y => js.foldr (fun j' acc =>
                xor (bit11 w (if j'.val < ctz11 w then j'.val else j'.val + 1) && y j') acc) false) :=
            funext (fun y => by simp [List.foldr_cons, hbj, plus])
          rw [heq]; exact .add (.base _ ⟨j, rfl⟩) ih
    have heq : (fun y : Vec (n - 1) => xor c ((List.finRange (n - 1)).foldr (fun j acc =>
        xor (bit11 w (if j.val < ctz11 w then j.val else j.val + 1) && y j) acc) false)) =
        plus (fun _ => c) (fun y => (List.finRange (n - 1)).foldr (fun j acc =>
          xor (bit11 w (if j.val < ctz11 w then j.val else j.val + 1) && y j) acc) false) := rfl
    rw [heq]; exact .add (.konst c) (hfold (List.finRange (n - 1)))
  · have hne : (i.val == ctz11 w) = false := beq_false_of_ne hp
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : i.val < ctz11 w
    · simp only [hlt, ↓reduceIte]
      by_cases hlt' : i.val < n - 1
      · simp only [hlt', ↓reduceDIte]; exact .base _ ⟨⟨i.val, hlt'⟩, rfl⟩
      · simp only [hlt', ↓reduceDIte]; exact .konst false
    · simp only [hlt, ↓reduceIte]
      by_cases hlt' : i.val - 1 < n - 1
      · simp only [hlt', ↓reduceDIte]; exact .base _ ⟨⟨i.val - 1, hlt'⟩, rfl⟩
      · simp only [hlt', ↓reduceDIte]; exact .konst false

/-- Pulling back `oracleInputs n P` along `restrictVecEmb n w c` lands in `oracleInputs (n-1) (P.map (restrictForm n w))`! -/
theorem pull_oracleInputs_restrict (n w : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n)
    (c : Bool) (P : List Nat) :
    ∀ f, oracleInputs n P f →
      Restriction.Aff (oracleInputs (n - 1) (P.map (restrictForm n w)))
        (Restriction.pull (restrictVecEmb n w c) f) := by
  rintro f (⟨i, rfl⟩ | hinv)
  · exact affPull (i := id) (fun g hg => .base g (Or.inl hg)) (restrictVecEmb_aff n w c i)
  · refine .base _ (Or.inr fun x v hv => ?_)
    have hemb : restrictVecEmb n w c (xorVec x v) =
        xorVec (restrictVecEmb n w c x) (restrictVecEmb n w false v) := by
      funext i; simp only [restrictVecEmb, xorVec]
      by_cases hp : i.val = ctz11 w
      · simp only [hp, beq_self_eq_true, ↓reduceIte, Bool.false_xor]
        have hfold : ∀ (L : List (Fin (n - 1))),
            L.foldr (fun j acc => xor (bit11 w (if j.val < ctz11 w then j.val else j.val + 1) && xor (x j) (v j)) acc) false =
            xor (L.foldr (fun j acc => xor (bit11 w (if j.val < ctz11 w then j.val else j.val + 1) && x j) acc) false)
                (L.foldr (fun j acc => xor (bit11 w (if j.val < ctz11 w then j.val else j.val + 1) && v j) acc) false) := by
          intro L; induction L with
          | nil => rfl
          | cons j js ih =>
            simp only [List.foldr_cons, ih]
            generalize bit11 w (if j.val < ctz11 w then j.val else j.val + 1) = bw
            generalize js.foldr (fun j acc => xor (bit11 w (if j.val < ctz11 w then j.val else j.val + 1) && x j) acc) false = sx
            generalize js.foldr (fun j acc => xor (bit11 w (if j.val < ctz11 w then j.val else j.val + 1) && v j) acc) false = sv
            cases bw <;> cases x j <;> cases v j <;> cases sx <;> cases sv <;> rfl
        rw [hfold]
        generalize (List.finRange (n - 1)).foldr (fun j acc => xor (bit11 w _ && x j) acc) false = sx
        generalize (List.finRange (n - 1)).foldr (fun j acc => xor (bit11 w _ && v j) acc) false = sv
        cases c <;> cases sx <;> cases sv <;> rfl
      · have hne : (i.val == ctz11 w) = false := beq_false_of_ne hp
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; split <;> split <;> rfl
    simp only [Restriction.pull, hemb]
    apply hinv
    intro wf hwf
    rw [dotVec_pull_restrictVecEmb n w wf hn h0 hw false v, Bool.and_false, Bool.false_xor]
    exact hv (restrictForm n w wf) (List.mem_map.mpr ⟨wf, hwf, rfl⟩)

/-- If every form in `P` is a multiple of a SINGLE linear form `r` (i.e. `∀ wf ∈ P, wf = 0 ∨ wf = r`),
    then EVERY function in `oracleInputs n P` is ALREADY AFFINE over `rawInputs n`! -/
theorem oracleInputs_rank1_aff (n : Nat) (hn : n ≤ 11) (r : Nat) (P : List Nat)
    (hr : r < pow2 n) (hP : ∀ wf ∈ P, wf = 0 ∨ wf = r) :
    ∀ f, oracleInputs n P f → Restriction.Aff (rawInputs n) f := by
  rintro f (hf | hinv)
  · exact .base f hf
  · by_cases hr0 : r = 0
    · subst hr0
      have hconst : f = fun _ => f (zeroVec n) := funext (fun x => by
        have h := hinv (zeroVec n) x (fun wf hwf => by
          rcases hP wf hwf with rfl | rfl <;> (
            unfold dotVec
            have haux : ∀ (L : List (Fin n)), L.foldr (fun i acc => xor (bit11 0 i.val && x i) acc) false = false := by
              intro L; induction L with
              | nil => rfl
              | cons i is ih =>
                have hb0 : bit11 0 i.val = false := by
                  match i.val with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => rfl
                rw [List.foldr_cons, hb0, Bool.false_and, Bool.false_xor, ih]
            exact haux (List.finRange n)))
        have hz : xorVec (zeroVec n) x = x := funext (fun i => by simp [xorVec, zeroVec])
        rwa [hz] at h)
      rw [hconst]; exact .konst _
    · have ⟨hp_lt, hp_bit⟩ := bit11_ctz11 n r hn (Nat.pos_of_ne_zero hr0) hr
      let e : Vec n := basisVec n ⟨ctz11 r, hp_lt⟩
      have he : dotVec n r e = true := by rw [dotVec_basisVec]; exact hp_bit
      let c0 := f (zeroVec n)
      let c1 := xor (f e) (f (zeroVec n))
      have heq : f = fun x => xor c0 (c1 && dotVec n r x) := funext (fun x => by
        cases hdx : dotVec n r x with
        | false =>
          have h := hinv (zeroVec n) x (fun wf hwf => by
            rcases hP wf hwf with rfl | rfl
            · unfold dotVec
              have haux : ∀ (L : List (Fin n)), L.foldr (fun i acc => xor (bit11 0 i.val && x i) acc) false = false := by
                intro L; induction L with
                | nil => rfl
                | cons i is ih =>
                  have hb0 : bit11 0 i.val = false := by
                    match i.val with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => rfl
                  rw [List.foldr_cons, hb0, Bool.false_and, Bool.false_xor, ih]
              exact haux (List.finRange n)
            · exact hdx)
          have hz : xorVec (zeroVec n) x = x := funext (fun i => by simp [xorVec, zeroVec])
          rw [hz] at h; simp [c0, h]
        | true =>
          have h := hinv e (xorVec e x) (fun wf hwf => by
            rcases hP wf hwf with rfl | rfl
            · unfold dotVec
              have haux : ∀ (L : List (Fin n)), L.foldr (fun i acc => xor (bit11 0 i.val && xorVec e x i) acc) false = false := by
                intro L; induction L with
                | nil => rfl
                | cons i is ih =>
                  have hb0 : bit11 0 i.val = false := by
                    match i.val with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => rfl
                  rw [List.foldr_cons, hb0, Bool.false_and, Bool.false_xor, ih]
              exact haux (List.finRange n)
            · rw [dotVec_xor_right, he, hdx]; rfl)
          have hcancel : xorVec e (xorVec e x) = x := funext (fun i => by simp only [xorVec]; cases e i <;> cases x i <;> rfl)
          rw [hcancel] at h; rw [h]; dsimp [c0, c1]; cases f e <;> cases f (zeroVec n) <;> rfl)
      rw [heq]
      cases c1 with
      | false => simpa using Restriction.Aff.konst (B := rawInputs n) c0
      | true =>
        simp only [Bool.true_and]
        exact Restriction.Aff.add (.konst c0) (dotVec_aff n r)

theorem oracleInputs_empty_aff (n : Nat) (hn : n ≤ 11) :
    ∀ f, oracleInputs n [] f → Restriction.Aff (rawInputs n) f :=
  oracleInputs_rank1_aff n hn 0 [] (by rw [pow2_eq]; exact Nat.two_pow_pos n) (fun _ h => by cases h)

/-- Soundness of `checkRestrictPol`: restricting `F` to `⟨w, z⟩ = c` has polar matrix `Q`. -/
theorem checkRestrictPol_sound (n : Nat) (hn : n ≤ 11) (P Q : Pol4Data) (w : Nat)
    (h0 : 0 < w) (hw : w < pow2 n) (hwfP : Pol4WF n P) (hchk : checkRestrictPol n P Q w = true)
    (F : Fin 4 → Signal (Vec n)) (hpol : HasPolar4 n P F) (c : Bool) :
    HasPolar4 (n - 1) Q (fun b => Restriction.pull (restrictVecEmb n w c) (F b)) ∧ Pol4WF (n - 1) Q := by
  have ⟨hp_lt, hp_bit⟩ := bit11_ctz11 n w hn h0 hw
  let p := ctz11 w
  have hp_lt' : p < n := hp_lt
  have hp_bit' : bit11 w p = true := hp_bit
  have hn1 : 1 ≤ n := by omega
  -- Helper: checkRowEqAux implies exact bit equality
  have hRowAux : ∀ r rowP exp (useP rp : Bool) i b rem,
      i + rem = n → b = (if i ≤ p then i else i - 1) →
      checkRowEqAux w p r rowP exp useP rp i b rem = true →
      ∀ (j : Fin (n - 1)), b ≤ j.val →
        bit11 exp j.val =
        let orig := if j.val < p then j.val else j.val + 1
        xor (if useP then xor (bit11 r orig) (bit11 rowP orig) else bit11 r orig)
            (bit11 w orig && rp) := by
    intro r rowP exp useP rp i b rem; induction rem generalizing i b with
    | zero => intro hir hb _ j hbj; have hnot : ¬ (i ≤ p) := by omega
              simp only [hnot, ↓reduceIte] at hb; have := j.isLt; omega
    | succ rem ih =>
      intro hir hb h j hbj
      simp only [checkRowEqAux] at h
      by_cases hip : i = p
      · subst hip; simp only [beq_self_eq_true, ↓reduceIte] at h
        simp only [Nat.le_refl, ↓reduceIte] at hb
        exact ih (p + 1) b (by omega) (by split <;> omega) h j hbj
      · have hne : (i == p) = false := beq_false_of_ne hip
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
        by_cases hjb : j.val = b
        · have horig : (if b < p then b else b + 1) = i := by
            by_cases hle : i ≤ p <;> simp only [hle, ↓reduceIte] at hb <;> split <;> omega
          rw [hjb, horig]; exact h.1
        · exact ih (i + 1) (b + 1) (by omega) (by by_cases hle : i ≤ p <;> simp only [hle, ↓reduceIte] at hb <;> split <;> omega) h.2 j (by omega)
  -- Helper: checkRowsEq implies length, bounds, and matEval equality
  have hRowsEq : ∀ (Prows Qrows : List Nat),
      Prows.length = n →
      checkRowsEq n w p (getRow p Prows) 0 Prows Qrows = true →
      Qrows.length = n - 1 ∧ (∀ q ∈ Qrows, q < pow2 (n - 1)) ∧
      ∀ (x y : Vec (n - 1)),
        matEval (n - 1) Qrows x y =
        matEval n Prows (restrictVecEmb n w false x) (restrictVecEmb n w false y) := by
    intro Prows Qrows hlenP hrows
    have hgetP : ∀ (L : List Nat) (k : Nat) (hk : k < L.length), getRow k L = L[k] := by
      intro L; induction L with
      | nil => intro _ hk; cases hk
      | cons a as ih =>
        intro k hk; cases k with
        | zero => rfl
        | succ k => exact ih k (by simpa using hk)
    have hrowP_eq : getRow p Prows = Prows[p]'(by omega) := hgetP Prows p (by omega)
    -- Step through checkRowsEq
    have hrec : ∀ i prs qrs (hir : i + prs.length = n),
        (∀ k, k < prs.length → getRow k prs = getRow (i + k) Prows) →
        checkRowsEq n w p (getRow p Prows) i prs qrs = true →
        qrs.length = (if i ≤ p then n - 1 - i else n - i) ∧
        (∀ q ∈ qrs, q < pow2 (n - 1)) ∧
        ∀ (k : Nat) (hk : k < qrs.length) (j : Fin (n - 1)),
          let b := (if i ≤ p then i else i - 1) + k
          let oi := if b < p then b else b + 1
          let oj := if j.val < p then j.val else j.val + 1
          let useP := bit11 w oi
          let r := getRow oi Prows
          let rowP := getRow p Prows
          let rp := if useP then xor (bit11 r p) (bit11 rowP p) else bit11 r p
          bit11 (getRow k qrs) j.val =
          xor (if useP then xor (bit11 r oj) (bit11 rowP oj) else bit11 r oj) (bit11 w oj && rp) := by
      intro i prs; induction prs generalizing i with
      | nil =>
        intro qrs hir _ h
        cases qrs with
        | nil =>
          refine ⟨?_, (fun _ hm => by cases hm), (fun _ hk => by cases hk)⟩
          simp only [List.length_nil] at hir ⊢
          have hnot : ¬ (i ≤ p) := by omega
          simp only [hnot, ↓reduceIte]; omega
        | cons _ _ => cases h
      | cons r rs ih =>
        intro qrs hir hidx h
        simp only [checkRowsEq] at h
        by_cases hip : i = p
        · subst hip; simp only [beq_self_eq_true, ↓reduceIte] at h
          have ⟨hl, hb, hbit⟩ := ih (p + 1) qrs (by simp at hir; omega)
            (fun k hk => by simpa [getRow, Nat.add_assoc, Nat.add_comm 1] using hidx (k + 1) (by simp; omega)) h
          refine ⟨by split <;> split at hl <;> omega, hb, fun k hk j => ?_⟩
          have h1 := hbit k hk j
          have hb_eq : (if p + 1 ≤ p then p + 1 else p + 1 - 1) = (if p ≤ p then p else p - 1) := by simp
          dsimp only at h1 ⊢; rw [hb_eq] at h1; exact h1
        · have hne : (i == p) = false := beq_false_of_ne hip
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
          cases qrs with
          | nil => cases h
          | cons exp exps =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            have ⟨hl, hb, hbit⟩ := ih (i + 1) exps (by simp at hir; omega)
              (fun k hk => by simpa [getRow, Nat.add_assoc, Nat.add_comm 1] using hidx (k + 1) (by simp; omega)) h.2
            refine ⟨?_, ?_, ?_⟩
            · simp only [List.length_cons] at hir ⊢
              by_cases hle : i ≤ p
              · simp only [hle, ↓reduceIte]
                have hle1 : i + 1 ≤ p := by omega
                simp only [hle1, ↓reduceIte] at hl; omega
              · simp only [hle, ↓reduceIte]
                have hle1 : ¬ (i + 1 ≤ p) := by omega
                simp only [hle1, ↓reduceIte] at hl; omega
            · intro q hq; rcases List.mem_cons.mp hq with rfl | htail
              · exact h.1.1
              · exact hb q htail
            · intro k hk j
              cases k with
              | zero =>
                have hr_eq : r = getRow i Prows := by simpa [getRow] using hidx 0 (by simp)
                have hbi : (if (if i ≤ p then i else i - 1) + 0 < p then (if i ≤ p then i else i - 1) + 0
                            else (if i ≤ p then i else i - 1) + 0 + 1) = i := by
                  by_cases hle : i ≤ p
                  · simp only [hle, ↓reduceIte, Nat.add_zero]
                    have hlt : i < p := by omega
                    simp only [hlt, ↓reduceIte]
                  · simp only [hle, ↓reduceIte, Nat.add_zero]
                    have hnl : ¬ (i - 1 < p) := by omega
                    simp only [hnl, ↓reduceIte]; omega
                have ha := hRowAux r (getRow p Prows) exp (bit11 w i)
                  (if bit11 w i then xor (bit11 r p) (bit11 (getRow p Prows) p) else bit11 r p)
                  0 0 n (by omega) (by simp) h.1.2 j (Nat.zero_le _)
                simp only [getRow, hbi, ← hr_eq]
                exact ha
              | succ k =>
                have h1 := hbit k (by simpa using hk) j
                have hb_eq : (if i + 1 ≤ p then i + 1 else i + 1 - 1) + k =
                    (if i ≤ p then i else i - 1) + (k + 1) := by
                  by_cases hle : i ≤ p
                  · simp only [hle, ↓reduceIte]
                    have hle1 : i + 1 ≤ p := by omega
                    simp only [hle1, ↓reduceIte]; omega
                  · simp only [hle, ↓reduceIte]
                    have hle1 : ¬ (i + 1 ≤ p) := by omega
                    simp only [hle1, ↓reduceIte]; omega
                dsimp only [getRow] at h1 ⊢; rw [hb_eq] at h1; exact h1
    have ⟨hlQ, hbdQ, hbitQ⟩ := hrec 0 Prows Qrows (by omega) (fun k _ => by simp) hrows
    have hlQ' : Qrows.length = n - 1 := by simpa using hlQ
    refine ⟨hlQ', hbdQ, fun x y => ?_⟩
    -- Prove bilinear form equality by basis expansion on both sides!
    have hbasis_eval : ∀ (a b : Fin (n - 1)),
        matEval (n - 1) Qrows (basisVec (n - 1) a) (basisVec (n - 1) b) =
        matEval n Prows (restrictVecEmb n w false (basisVec (n - 1) a))
                        (restrictVecEmb n w false (basisVec (n - 1) b)) := by
      intro a b
      -- LHS = bit11 (getRow a Qrows) b
      have hlhs : matEval (n - 1) Qrows (basisVec (n - 1) a) (basisVec (n - 1) b) =
          bit11 (getRow a.val Qrows) b.val := by
        unfold matEval
        have haux : ∀ i rs acc (hir : i + rs.length = n - 1),
            (∀ k, k < rs.length → getRow k rs = getRow (i + k) Qrows) →
            matEvalAux (n - 1) (basisVec (n - 1) a) (basisVec (n - 1) b) i rs acc =
            xor acc (if i ≤ a.val then bit11 (getRow a.val Qrows) b.val else false) := by
          intro i rs; induction rs generalizing i with
          | nil =>
            intro acc hir _
            simp only [List.length_nil, Nat.add_zero] at hir
            have ha := a.isLt; have hnot : ¬ (i ≤ a.val) := by omega
            simp only [matEvalAux, hnot, ↓reduceIte, Bool.xor_false]
          | cons r rs ihr =>
            intro acc hir hidx; simp only [matEvalAux]
            have hi : i < n - 1 := by simp at hir; omega
            rw [ihr (i + 1) _ (by simp at hir; omega) (fun k hk => by simpa [getRow, Nat.add_assoc, Nat.add_comm 1] using hidx (k + 1) (by simp; omega))]
            simp only [hi, ↓reduceDIte, basisVec, dotVec_basisVec]
            by_cases hia : i = a.val
            · subst hia
              have hreq : r = getRow a.val Qrows := by simpa [getRow] using hidx 0 (by simp)
              have hnot : ¬ (a.val + 1 ≤ a.val) := by omega
              simp [hreq, hnot]
            · have hne : (⟨i, hi⟩ : Fin (n - 1)) ≠ a := fun h => hia (congrArg Fin.val h)
              have hdec : decide (⟨i, hi⟩ = a) = false := decide_eq_false_iff_not.mpr hne
              have hle_iff : (i + 1 ≤ a.val) ↔ (i ≤ a.val) := by omega
              simp [hdec, hle_iff]
        simpa using haux 0 Qrows false (by omega) (fun k _ => by simp)
      -- RHS: compute restrictVecEmb false (basisVec a) = basisVec oi ^ (w_oi ? basisVec p : 0)
      have hEmbBasis : ∀ (u : Fin (n - 1)),
          let ou : Fin n := ⟨if u.val < p then u.val else u.val + 1, by have := u.isLt; split <;> omega⟩
          restrictVecEmb n w false (basisVec (n - 1) u) =
          if bit11 w ou.val then xorVec (basisVec n ou) (basisVec n ⟨p, hp_lt⟩) else basisVec n ou := by
        intro u; funext i; simp only [restrictVecEmb]
        have hp_eq : ctz11 w = p := rfl
        rw [hp_eq]
        by_cases hip : i.val = p
        · simp only [hip, beq_self_eq_true, ↓reduceIte, Bool.false_xor]
          have hfold : (List.finRange (n - 1)).foldr (fun j acc =>
              xor (bit11 w (if j.val < p then j.val else j.val + 1) && basisVec (n - 1) u j) acc) false =
              bit11 w (if u.val < p then u.val else u.val + 1) := by
            have haux : ∀ (L : List (Fin (n - 1))), L.Nodup → u ∈ L →
                L.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && decide (j = u)) acc) false =
                bit11 w (if u.val < p then u.val else u.val + 1) := by
              intro L; induction L with
              | nil => intro _ hm; cases hm
              | cons z zs ihz =>
                intro hnd hm; rw [List.nodup_cons] at hnd; rw [List.foldr_cons]
                by_cases hzu : z = u
                · subst hzu
                  have h0 : ∀ M : List (Fin (n - 1)), z ∉ M →
                      M.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && decide (j = z)) acc) false = false := by
                    intro M; induction M with
                    | nil => intro _; rfl
                    | cons y ys ihy =>
                      intro hny
                      have hne : y ≠ z := fun h => hny (h ▸ List.Mem.head _)
                      rw [List.foldr_cons, decide_eq_false_iff_not.mpr hne, Bool.and_false, Bool.false_xor]
                      exact ihy (fun h => hny (.tail _ h))
                  rw [decide_eq_true rfl, Bool.and_true, h0 zs hnd.1, Bool.xor_false]
                · rcases List.mem_cons.mp hm with rfl | htail
                  · exact False.elim (hzu rfl)
                  · rw [decide_eq_false_iff_not.mpr hzu, Bool.and_false, Bool.false_xor]; exact ihz hnd.2 htail
            exact haux (List.finRange (n - 1)) (List.nodup_finRange (n - 1)) (List.mem_finRange u)
          rw [hfold]
          have hi_p : i = ⟨p, hp_lt⟩ := Fin.ext hip
          have hne_p : (⟨p, hp_lt⟩ : Fin n) ≠ ⟨if u.val < p then u.val else u.val + 1, by have := u.isLt; split <;> omega⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; split at hv <;> omega
          cases bit11 w (if u.val < p then u.val else u.val + 1) <;>
            simp [xorVec, basisVec, hi_p, hne_p]
        · have hne : (i.val == p) = false := beq_false_of_ne hip
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hi_np : i ≠ ⟨p, hp_lt⟩ := fun h => hip (congrArg Fin.val h)
          have hi_lt_n : i.val < n := i.isLt
          have hcore : (if i.val < p then if hlt : i.val < n - 1 then basisVec (n - 1) u ⟨i.val, hlt⟩ else false
                        else if hlt : i.val - 1 < n - 1 then basisVec (n - 1) u ⟨i.val - 1, hlt⟩ else false) =
                       basisVec n ⟨if u.val < p then u.val else u.val + 1, by have := u.isLt; split <;> omega⟩ i := by
            by_cases hlt : i.val < p
            · have hi' : i.val < n - 1 := by omega
              simp only [hlt, ↓reduceIte, hi', ↓reduceDIte, basisVec]
              by_cases hu : u.val < p
              · simp [hu, Fin.ext_iff]
              · have h1 : i.val ≠ u.val := by omega
                have h2 : i.val ≠ u.val + 1 := by omega
                simp [hu, Fin.ext_iff, h1, h2]
            · have hi' : i.val - 1 < n - 1 := by omega
              simp only [hlt, ↓reduceIte, hi', ↓reduceDIte, basisVec]
              by_cases hu : u.val < p
              · have h1 : i.val - 1 ≠ u.val := by omega
                have h2 : i.val ≠ u.val := by omega
                simp [hu, Fin.ext_iff, h1, h2]
              · have hiff : (i.val - 1 = u.val) ↔ (i.val = u.val + 1) := by omega
                simp [hu, Fin.ext_iff, hiff]
          cases bit11 w (if u.val < p then u.val else u.val + 1)
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hcore
          · simp only [↓reduceIte, xorVec, basisVec, decide_eq_false_iff_not.mpr hi_np, Bool.xor_false]
            simpa [basisVec] using hcore
      have hmatBasis : ∀ (u v : Fin n),
          matEval n Prows (basisVec n u) (basisVec n v) = bit11 (getRow u.val Prows) v.val := by
        intro u v; unfold matEval
        have haux : ∀ i rs acc (hir : i + rs.length = n),
            (∀ k, k < rs.length → getRow k rs = getRow (i + k) Prows) →
            matEvalAux n (basisVec n u) (basisVec n v) i rs acc =
            xor acc (if i ≤ u.val then bit11 (getRow u.val Prows) v.val else false) := by
          intro i rs; induction rs generalizing i with
          | nil =>
            intro acc hir _
            simp only [List.length_nil, Nat.add_zero] at hir
            have hu := u.isLt; have hnot : ¬ (i ≤ u.val) := by omega
            simp only [matEvalAux, hnot, ↓reduceIte, Bool.xor_false]
          | cons r rs ihr =>
            intro acc hir hidx; simp only [matEvalAux]
            have hi : i < n := by simp at hir; omega
            rw [ihr (i + 1) _ (by simp at hir; omega) (fun k hk => by simpa [getRow, Nat.add_assoc, Nat.add_comm 1] using hidx (k + 1) (by simp; omega))]
            simp only [hi, ↓reduceDIte, basisVec, dotVec_basisVec]
            by_cases hiu : i = u.val
            · subst hiu
              have hreq : r = getRow u.val Prows := by simpa [getRow] using hidx 0 (by simp)
              have hnot : ¬ (u.val + 1 ≤ u.val) := by omega
              simp [hreq, hnot]
            · have hne : (⟨i, hi⟩ : Fin n) ≠ u := fun h => hiu (congrArg Fin.val h)
              have hdec : decide (⟨i, hi⟩ = u) = false := decide_eq_false_iff_not.mpr hne
              have hle_iff : (i + 1 ≤ u.val) ↔ (i ≤ u.val) := by omega
              simp [hdec, hle_iff]
        simpa using haux 0 Prows false (by omega) (fun k _ => by simp)
      rw [hlhs, hEmbBasis a, hEmbBasis b]
      have hbQ := hbitQ a.val (by have := a.isLt; omega) b
      simp only [Nat.zero_le, ↓reduceIte, Nat.zero_add] at hbQ
      rw [hbQ]
      let oa : Fin n := ⟨if a.val < p then a.val else a.val + 1, by have := a.isLt; split <;> omega⟩
      let ob : Fin n := ⟨if b.val < p then b.val else b.val + 1, by have := b.isLt; split <;> omega⟩
      cases hwa : bit11 w oa.val <;> cases hwb : bit11 w ob.val <;>
        simp [matEval_add_left, matEval_add_right, hmatBasis]
    -- Lift from basis to arbitrary x, y
    have hp_eq : ctz11 w = p := rfl
    have hEmbAdd : ∀ (u v : Vec (n - 1)),
        restrictVecEmb n w false (xorVec u v) =
        xorVec (restrictVecEmb n w false u) (restrictVecEmb n w false v) := by
      intro u v; funext i; simp only [restrictVecEmb, xorVec, hp_eq]
      by_cases hp' : i.val = p
      · simp only [hp', beq_self_eq_true, ↓reduceIte, Bool.false_xor]
        have hfold : ∀ (L : List (Fin (n - 1))),
            L.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && xor (u j) (v j)) acc) false =
            xor (L.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && u j) acc) false)
                (L.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && v j) acc) false) := by
          intro L; induction L with
          | nil => rfl
          | cons j js ih =>
            simp only [List.foldr_cons, ih]
            generalize bit11 w (if j.val < p then j.val else j.val + 1) = bw
            generalize js.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && u j) acc) false = su
            generalize js.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && v j) acc) false = sv
            cases bw <;> cases u j <;> cases v j <;> cases su <;> cases sv <;> rfl
        exact hfold (List.finRange (n - 1))
      · have hne : (i.val == p) = false := beq_false_of_ne hp'
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; split <;> split <;> rfl
    have hEmbZero : restrictVecEmb n w false (zeroVec (n - 1)) = zeroVec n := by
      funext i; simp only [restrictVecEmb, zeroVec, hp_eq]
      by_cases hp' : i.val = p
      · simp only [hp', beq_self_eq_true, ↓reduceIte, Bool.false_xor]
        have hfold : ∀ (L : List (Fin (n - 1))),
            L.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && false) acc) false = false := by
          intro L; induction L with
          | nil => rfl
          | cons _ _ ih => rw [List.foldr_cons, ih]; simp
        exact hfold (List.finRange (n - 1))
      · have hne : (i.val == p) = false := beq_false_of_ne hp'
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; split <;> split <;> rfl
    rw [vec_eq_fold_basis (n - 1) x, vec_eq_fold_basis (n - 1) y]
    have hR : ∀ (a : Fin (n - 1)) (Ly : List (Fin (n - 1))),
        matEval (n - 1) Qrows (basisVec (n - 1) a)
          (Ly.foldr (fun j acc => if y j then xorVec (basisVec (n - 1) j) acc else acc) (zeroVec (n - 1))) =
        matEval n Prows (restrictVecEmb n w false (basisVec (n - 1) a))
          (restrictVecEmb n w false (Ly.foldr (fun j acc => if y j then xorVec (basisVec (n - 1) j) acc else acc) (zeroVec (n - 1)))) := by
      intro a Ly; induction Ly with
      | nil => simp [matEval_zero_right, hEmbZero]
      | cons b bs ihb =>
        rw [List.foldr_cons]; cases y b
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihb
        · simp only [↓reduceIte]; rw [hEmbAdd, matEval_add_right, matEval_add_right, ihb, hbasis_eval a b]
    have hL : ∀ (Lx Ly : List (Fin (n - 1))),
        matEval (n - 1) Qrows
          (Lx.foldr (fun j acc => if x j then xorVec (basisVec (n - 1) j) acc else acc) (zeroVec (n - 1)))
          (Ly.foldr (fun j acc => if y j then xorVec (basisVec (n - 1) j) acc else acc) (zeroVec (n - 1))) =
        matEval n Prows
          (restrictVecEmb n w false (Lx.foldr (fun j acc => if x j then xorVec (basisVec (n - 1) j) acc else acc) (zeroVec (n - 1))))
          (restrictVecEmb n w false (Ly.foldr (fun j acc => if y j then xorVec (basisVec (n - 1) j) acc else acc) (zeroVec (n - 1)))) := by
      intro Lx Ly; induction Lx with
      | nil => simp [matEval_zero_left, hEmbZero]
      | cons a as iha =>
        rw [List.foldr_cons]; cases x a
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact iha
        · simp only [↓reduceIte]; rw [hEmbAdd, matEval_add_left, matEval_add_left, iha, hR a Ly]
    exact hL (List.finRange (n - 1)) (List.finRange (n - 1))
  simp only [checkRestrictPol, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩
  have ⟨hl0, hb0, he0⟩ := hRowsEq P.p0 Q.p0 hwfP.1.1 hc0
  have ⟨hl1, hb1, he1⟩ := hRowsEq P.p1 Q.p1 hwfP.1.2.1 hc1
  have ⟨hl2, hb2, he2⟩ := hRowsEq P.p2 Q.p2 hwfP.1.2.2.1 hc2
  have ⟨hl3, hb3, he3⟩ := hRowsEq P.p3 Q.p3 hwfP.1.2.2.2 hc3
  refine ⟨?_, ⟨⟨hl0, hl1, hl2, hl3⟩, ⟨hb0, hb1, hb2, hb3⟩⟩⟩
  -- HasPolar4 for restrictVecEmb n w c (affine shift by c cancels in 4-point polar!)
  intro b x y
  have hp_eq : ctz11 w = p := rfl
  have hshift : ∀ z : Vec (n - 1),
      restrictVecEmb n w c z = xorVec (restrictVecEmb n w c (zeroVec (n - 1))) (restrictVecEmb n w false z) := by
    intro z; funext i; simp only [restrictVecEmb, xorVec, zeroVec, hp_eq]
    by_cases hp' : i.val = p
    · simp only [hp', beq_self_eq_true, ↓reduceIte, Bool.false_xor]
      have hz : (List.finRange (n - 1)).foldr
          (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && false) acc) false = false := by
        have haux : ∀ L : List (Fin (n - 1)), L.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && false) acc) false = false := by
          intro L; induction L with
          | nil => rfl
          | cons _ _ ih => rw [List.foldr_cons, ih]; simp
        exact haux _
      rw [hz, Bool.xor_false]
    · have hne : (i.val == p) = false := beq_false_of_ne hp'
      simp only [hne, Bool.false_eq_true, ↓reduceIte]; split <;> split <;> simp
  have hEmbAdd : restrictVecEmb n w false (xorVec x y) =
      xorVec (restrictVecEmb n w false x) (restrictVecEmb n w false y) := by
    funext i; simp only [restrictVecEmb, xorVec, hp_eq]
    by_cases hp' : i.val = p
    · simp only [hp', beq_self_eq_true, ↓reduceIte, Bool.false_xor]
      have hfold : ∀ (L : List (Fin (n - 1))),
          L.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && xor (x j) (y j)) acc) false =
          xor (L.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && x j) acc) false)
              (L.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && y j) acc) false) := by
        intro L; induction L with
        | nil => rfl
        | cons j js ih =>
          simp only [List.foldr_cons, ih]
          generalize bit11 w (if j.val < p then j.val else j.val + 1) = bw
          generalize js.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && x j) acc) false = sx
          generalize js.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && y j) acc) false = sy
          cases bw <;> cases x j <;> cases y j <;> cases sx <;> cases sy <;> rfl
      exact hfold (List.finRange (n - 1))
    · have hne : (i.val == p) = false := beq_false_of_ne hp'
      simp only [hne, Bool.false_eq_true, ↓reduceIte]; split <;> split <;> rfl
  -- Affine shift invariance of polar form
  let z0 := restrictVecEmb n w c (zeroVec (n - 1))
  let vx := restrictVecEmb n w false x
  let vy := restrictVecEmb n w false y
  have h4pt : xor (xor (F b (xorVec z0 (xorVec vx vy))) (F b (xorVec z0 vx)))
                  (xor (F b (xorVec z0 vy)) (F b z0)) = polEval n P (pow2 b.val) vx vy := by
    have h1 := hpol b z0 (xorVec vx vy)
    have h2 := hpol b z0 vx
    have h3 := hpol b z0 vy
    have h4 := hpol b vx vy
    rw [polEval_add_right] at h1
    revert h1 h2 h3 h4
    generalize F b (xorVec z0 (xorVec vx vy)) = a1
    generalize F b (xorVec z0 vx) = a2
    generalize F b (xorVec z0 vy) = a3
    generalize F b z0 = a4
    generalize F b (xorVec vx vy) = b1
    generalize F b vx = b2
    generalize F b vy = b3
    generalize F b (zeroVec n) = b4
    generalize polEval n P (pow2 b.val) z0 vx = p1
    generalize polEval n P (pow2 b.val) z0 vy = p2
    generalize polEval n P (pow2 b.val) vx vy = p3
    cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;>
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    cases p1 <;> cases p2 <;> cases p3 <;> decide
  have hEmbZero : restrictVecEmb n w false (zeroVec (n - 1)) = zeroVec n := by
    funext i; simp only [restrictVecEmb, zeroVec, hp_eq]
    by_cases hp' : i.val = p
    · simp only [hp', beq_self_eq_true, ↓reduceIte, Bool.false_xor]
      have haux : ∀ L : List (Fin (n - 1)), L.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && false) acc) false = false := by
        intro L; induction L with
        | nil => rfl
        | cons _ _ ih => rw [List.foldr_cons, ih]; simp
      exact haux _
    · have hne : (i.val == p) = false := beq_false_of_ne hp'
      simp only [hne, Bool.false_eq_true, ↓reduceIte]; split <;> split <;> rfl
  simp only [Restriction.pull]
  rw [hshift (xorVec x y), hEmbAdd, hshift x, hshift y]
  change xor (xor (F b (xorVec z0 (xorVec vx vy))) (F b (xorVec z0 vx))) (xor (F b (xorVec z0 vy)) (F b z0)) = _
  rw [h4pt]
  rcases b with ⟨bv, hbv⟩
  match bv with
  | 0 => simpa [polEval, pow2, b0, b1, b2, b3, vx, vy] using (he0 x y).symm
  | 1 => simpa [polEval, pow2, b0, b1, b2, b3, vx, vy] using (he1 x y).symm
  | 2 => simpa [polEval, pow2, b0, b1, b2, b3, vx, vy] using (he2 x y).symm
  | 3 => simpa [polEval, pow2, b0, b1, b2, b3, vx, vy] using (he3 x y).symm
  | _ + 4 => omega

/-! ### 6. Peel + Restrict Oracle Soundness (`peel_restrict_oracle_sound`) -/

/-- Check that `act(P, 1 <<< o, d)` equals `w` (or `0`) for each `o ∈ {0,1,2,3}`. -/
def checkPolRowEq (n : Nat) (P : Pol4Data) (o d target : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | j + 1 => (colPol4 P (pow2 o) d j == bit11 target j) && go j
  go n

private theorem checkPolRowEq_sound (n : Nat) (P : Pol4Data) (o d target : Nat) (hwf : Pol4WF n P)
    (h : checkPolRowEq n P o d target = true) :
    ∀ y : Vec n, polEval n P (pow2 o) (natToVec n d) y = dotVec n target y := by
  have hcol : ∀ k, checkPolRowEq.go P o d target k = true → ∀ j < k, colPol4 P (pow2 o) d j = bit11 target j := by
    intro k; induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj; simp only [checkPolRowEq.go, Bool.and_eq_true, beq_iff_eq] at hk
      by_cases hjk : j = k
      · subst hjk; exact hk.1
      · exact ih hk.2 j (by omega)
  have hbasis : ∀ j : Fin n, polEval n P (pow2 o) (natToVec n d) (basisVec n j) = dotVec n target (basisVec n j) := fun j => by
    rw [polEval_basis_eq_colPol4 n P (pow2 o) d j hwf, dotVec_basisVec]
    exact hcol n h j.val j.isLt
  intro y; rw [vec_eq_fold_basis n y]
  have hfold : ∀ L : List (Fin n),
      polEval n P (pow2 o) (natToVec n d)
        (L.foldr (fun j acc => if y j then xorVec (basisVec n j) acc else acc) (zeroVec n)) =
      dotVec n target
        (L.foldr (fun j acc => if y j then xorVec (basisVec n j) acc else acc) (zeroVec n)) := by
    intro L; induction L with
    | nil => rw [List.foldr_nil, polEval_zero_right, dotVec_zero_right]
    | cons a as ih =>
      rw [List.foldr_cons]; cases y a
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte]; rw [polEval_add_right, dotVec_xor_right, hbasis a, ih]
  exact hfold (List.finRange n)

/-- **Algebraic Miracle Lemma (`peel_restrict_oracle_sound`):**
    If `d ⊥ {u, v}`, `w ∈ {u, v, u ⊕ v}` is nonzero, every output `o ∈ {0,1,2,3}` has
    `B_o(d, ·) ∈ {0, w}`, and at least one `o` has `B_o(d, ·) = w`, then:
      `MC(F | oracle(u, v)) ≥ 1 + MC(F|_{⟨w, z⟩ = false} | rawInputs (n - 1))`. -/
theorem peel_restrict_oracle_sound (n : Nat) (hn : n ≤ 11) (P : Pol4Data)
    (F : Fin 4 → Signal (Vec n)) (hpol : HasPolar4 n P F) (hwf : Pol4WF n P)
    (u v w d : Nat) (hu : u < pow2 n) (hv : v < pow2 n) (hw0 : 0 < w) (hw : w < pow2 n)
    (hw_in : w = u ∨ w = v ∨ w = xor11 u v)
    (hdu : dot11 u d = false) (hdv : dot11 v d = false)
    (c0 c1 c2 c3 : Bool)
    (h0 : checkPolRowEq n P 0 d (if c0 then w else 0) = true)
    (h1 : checkPolRowEq n P 1 d (if c1 then w else 0) = true)
    (h2 : checkPolRowEq n P 2 d (if c2 then w else 0) = true)
    (h3 : checkPolRowEq n P 3 d (if c3 then w else 0) = true)
    (hany : c0 = true ∨ c1 = true ∨ c2 = true ∨ c3 = true)
    {k : Nat} (prog : Restriction.Program k (oracleInputs n [u, v]) (outFam F [1, 2, 4, 8])) :
    ∃ r, k = 1 + r ∧
      Restriction.Program r (rawInputs (n - 1))
        (outFam (fun b => Restriction.pull (restrictVecEmb n w false) (F b)) [1, 2, 4, 8]) := by
  let dVec := natToVec n d
  let Emb : Vec n × Bits 1 → Vec n := fun ⟨x, (b, _)⟩ => if b then xorVec x dVec else x
  have hdOrth : ∀ wf ∈ ([u, v] : List Nat), dotVec n wf dVec = false := by
    intro wf hwf'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf'
    rcases hwf' with rfl | rfl
    · rw [dotVec_natToVec n hn wf d hu]; exact hdu
    · rw [dotVec_natToVec n hn wf d hv]; exact hdv
  have hp1 : Restriction.Program k (Mixed 1 (oracleInputs n [u, v])) (image Emb (outFam F [1, 2, 4, 8])) :=
    programPull prog Emb (C := Mixed 1 (oracleInputs n [u, v])) (by
      rintro f (⟨i, rfl⟩ | hinv)
      · exact .base _ ⟨fun x => x i, (dVec i, ()), .signal (Or.inl ⟨i, rfl⟩),
          funext (fun ⟨x, (b, _)⟩ => by cases b <;> simp [Restriction.pull, Emb, mix, dot, xorVec])⟩
      · have heq : Restriction.pull Emb f = fun q : Vec n × Bits 1 => f q.1 := funext (fun ⟨x, (b, _)⟩ => by
          cases b with
          | false => rfl
          | true => exact hinv x dVec hdOrth)
        rw [heq]
        exact .base _ ⟨f, zero 1, .signal (Or.inr hinv), funext (fun ⟨_, _⟩ => by simp [mix, dot_zero])⟩)
  -- Express each pulled output `F o (Emb (x, b))` as `target 1 (F o) (c_o ? dotVec w : 0) + γ_o * b`
  have hDot0 : ∀ x : Vec n, dotVec n 0 x = false := fun x => by
    unfold dotVec
    have haux : ∀ L : List (Fin n), L.foldr (fun i acc => xor (bit11 0 i.val && x i) acc) false = false := by
      intro L; induction L with
      | nil => rfl | cons i is ih =>
        have hb0 : bit11 0 i.val = false := by match i.val with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => rfl
        rw [List.foldr_cons, hb0, Bool.false_and, Bool.false_xor, ih]
    exact haux _
  have hRow : ∀ (o : Fin 4),
      let co := match o.val with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
      ∀ x : Vec n, polEval n P (pow2 o.val) x dVec = if co then dotVec n w x else false := by
    intro o; dsimp only; intro x; rw [polEval_symm hpol]
    rcases o with ⟨ov, hov⟩
    match ov with
    | 0 =>
      have hc := checkPolRowEq_sound n P 0 d (if c0 then w else 0) hwf h0 x
      cases c0 <;> simp only [Bool.false_eq_true, ↓reduceIte, hDot0] at hc ⊢ <;> exact hc
    | 1 =>
      have hc := checkPolRowEq_sound n P 1 d (if c1 then w else 0) hwf h1 x
      cases c1 <;> simp only [Bool.false_eq_true, ↓reduceIte, hDot0] at hc ⊢ <;> exact hc
    | 2 =>
      have hc := checkPolRowEq_sound n P 2 d (if c2 then w else 0) hwf h2 x
      cases c2 <;> simp only [Bool.false_eq_true, ↓reduceIte, hDot0] at hc ⊢ <;> exact hc
    | 3 =>
      have hc := checkPolRowEq_sound n P 3 d (if c3 then w else 0) hwf h3 x
      cases c3 <;> simp only [Bool.false_eq_true, ↓reduceIte, hDot0] at hc ⊢ <;> exact hc
    | _ + 4 => omega
  let coFn (o : Fin 4) : Bool := match o.val with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
  let targetOut (o : Fin 4) : Vec n × Bits 1 → Bool :=
    fun ⟨x, (b, _)⟩ => xor (F o x) (b && (if coFn o then dotVec n w x else false))
  have hOutEq : ∀ (o : Fin 4) (q : Vec n × Bits 1),
      targetOut o q = xor (F o (Emb q)) (q.2.1 && xor (F o dVec) (F o (zeroVec n))) := by
    intro o ⟨x, (b, _)⟩
    cases b with
    | false => simp [targetOut, Emb]
    | true =>
      have hp := hpol o x dVec
      rw [hRow o x] at hp
      simp only [targetOut, Emb, ↓reduceIte, Bool.true_and]
      revert hp
      generalize F o (xorVec x dVec) = a1; generalize F o x = a2
      generalize F o dVec = a3; generalize F o (zeroVec n) = a4
      generalize (if coFn o then dotVec n w x else false) = pw
      cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases pw <;> decide
  let outs : List (Vec n × Bits 1 → Bool) := [targetOut 0, targetOut 1, targetOut 2, targetOut 3]
  have hp2 : Restriction.Program k (Mixed 1 (oracleInputs n [u, v])) (fun f => f ∈ outs) := by
    apply decodeWithInputs hp1
    intro f hf
    have hmemO : ∀ o : Fin 4, Restriction.Aff (fun g => Mixed 1 (oracleInputs n [u, v]) g ∨ image Emb (outFam F [1, 2, 4, 8]) g) (targetOut o) := by
      intro o
      have hcomb : F o = comb4 F (pow2 o.val) := funext (fun x => by
        rcases o with ⟨ov, hov⟩
        match ov with
        | 0 | 1 | 2 | 3 => simp [comb4, pow2, b0, b1, b2, b3]
        | _ + 4 => omega)
      have hmemG : pow2 o.val ∈ ([1, 2, 4, 8] : List Nat) := by
        rcases o with ⟨ov, hov⟩
        match ov with
        | 0 | 1 | 2 | 3 => simp [pow2]
        | _ + 4 => omega
      have hf1 : Restriction.Aff (fun g => Mixed 1 (oracleInputs n [u, v]) g ∨ image Emb (outFam F [1, 2, 4, 8]) g)
          (Restriction.pull Emb (F o)) :=
        .base _ (Or.inr ⟨F o, ⟨pow2 o.val, hmemG, hcomb⟩, rfl⟩)
      have hf2 : Restriction.Aff (fun g => Mixed 1 (oracleInputs n [u, v]) g ∨ image Emb (outFam F [1, 2, 4, 8]) g)
          (fun q : Vec n × Bits 1 => q.2.1 && xor (F o dVec) (F o (zeroVec n))) := by
        have hdot : (fun q : Vec n × Bits 1 => q.2.1 && xor (F o dVec) (F o (zeroVec n))) =
            (fun q : Vec n × Bits 1 => dot 1 (xor (F o dVec) (F o (zeroVec n)), ()) q.2) :=
          funext (fun ⟨_, (b, _)⟩ => by simp [dot, Bool.and_comm])
        rw [hdot]
        exact affPull (i := id) (B := Mixed 1 (oracleInputs n [u, v]))
          (C := fun g => Mixed 1 (oracleInputs n [u, v]) g ∨ image Emb (outFam F [1, 2, 4, 8]) g)
          (fun g hg => .base g (Or.inl hg)) (aff_dot_bits 1 (xor (F o dVec) (F o (zeroVec n)), ()))
      have heq : targetOut o = plus (Restriction.pull Emb (F o))
          (fun q : Vec n × Bits 1 => q.2.1 && xor (F o dVec) (F o (zeroVec n))) := funext (hOutEq o)
      rw [heq]; exact .add hf1 hf2
    simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hmemO 0
    · exact hmemO 1
    · exact hmemO 2
    · exact hmemO 3
  -- Pick an output `o0` with `coFn o0 = true` and apply `eliminate_section` with `n = 1`!
  obtain ⟨o0, ho0⟩ : ∃ o0 : Fin 4, coFn o0 = true := by
    rcases hany with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  have hsurj : ∀ t : Bits 1, ∃ x : Vec n, (dotVec n w x, ()) = t := by
    rintro ⟨b, ⟨⟩⟩
    cases b with
    | false => exact ⟨zeroVec n, by simp [dotVec_zero_right]⟩
    | true =>
      have ⟨hp_lt, hp_bit⟩ := bit11_ctz11 n w hn hw0 hw
      exact ⟨basisVec n ⟨ctz11 w, hp_lt⟩, by simp [dotVec_basisVec, hp_bit]⟩
  have hmem_o0 : (fun q : Vec n × Bits 1 => target 1 (F o0) (fun x => (dotVec n w x, ())) q.1 q.2) ∈ outs := by
    have heq : (fun q : Vec n × Bits 1 => target 1 (F o0) (fun x => (dotVec n w x, ())) q.1 q.2) = targetOut o0 :=
      funext (fun ⟨x, (b, _)⟩ => by simp [target, targetOut, dot, ho0, Bool.and_comm])
    rw [heq]
    rcases o0 with ⟨ov, hov⟩
    match ov with
    | 0 | 1 | 2 | 3 => simp [outs]
    | _ + 4 => omega
  obtain ⟨r, sec, hkr, pr⟩ := eliminate_section k 1 (oracleInputs n [u, v])
    (F o0) (fun x => (dotVec n w x, ())) hsurj outs hmem_o0 (program_to_pv hp2)
  -- Restrict to `⟨w, z⟩ = false`: `dotVec n w (restrictVecEmb n w false y) = false` kills `sec` AND collapses `oracle(u, v)`!
  have prR : Restriction.Program r (oracleInputs n [u, v]) (fun f => f ∈ outs.map (PrivateVariables.pull (liftSection sec))) :=
    pv_to_program pr
  -- Show `[u, v].map (restrictForm n w)` has rank ≤ 1!
  have hrank1 : ∃ r0 < pow2 (n - 1), ∀ wf ∈ ([u, v].map (restrictForm n w)), wf = 0 ∨ wf = r0 := by
    have hrf_w : restrictForm n w w = 0 := by
      have hlt := restrictForm_lt n w w hn hw0 hw
      apply eq_of_bit11_eq _ 0 (Nat.lt_of_lt_of_le hlt (by rw [pow2_eq]; exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : n - 1 ≤ 11))) (by omega)
      intro i hi
      by_cases hin : i < n - 1
      · rw [restrictForm_bit n w w hn hw0 hw ⟨i, hin⟩]
        have ⟨_, hpb⟩ := bit11_ctz11 n w hn hw0 hw
        simp [hpb]
        match i with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => omega
      · rw [bit11_eq_false_of_lt_pow2 (n - 1) _ i (by omega) hlt (by omega)]
        match i with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => omega
    rcases hw_in with rfl | rfl | rfl
    · refine ⟨restrictForm n w v, restrictForm_lt n w v hn hw0 hw, fun wf hwf' => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hwf'
      rcases hwf' with rfl | rfl
      · exact Or.inl hrf_w
      · exact Or.inr rfl
    · refine ⟨restrictForm n w u, restrictForm_lt n w u hn hw0 hw, fun wf hwf' => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hwf'
      rcases hwf' with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl hrf_w
    · -- w = xor11 u v → restrictForm n w u = restrictForm n w v!
      have heq_uv : restrictForm n (xor11 u v) u = restrictForm n (xor11 u v) v := by
        have hlu := restrictForm_lt n (xor11 u v) u hn hw0 hw
        have hlv := restrictForm_lt n (xor11 u v) v hn hw0 hw
        apply eq_of_bit11_eq _ _
          (Nat.lt_of_lt_of_le hlu (by rw [pow2_eq]; exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : n - 1 ≤ 11)))
          (Nat.lt_of_lt_of_le hlv (by rw [pow2_eq]; exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : n - 1 ≤ 11)))
        intro i hi
        by_cases hin : i < n - 1
        · rw [restrictForm_bit n (xor11 u v) u hn hw0 hw ⟨i, hin⟩,
              restrictForm_bit n (xor11 u v) v hn hw0 hw ⟨i, hin⟩]
          dsimp only
          have ⟨hp_lt', hp_bit'⟩ := bit11_ctz11 n (xor11 u v) hn hw0 hw
          rw [bit11_xor11 u v (ctz11 (xor11 u v)) (by omega)] at hp_bit'
          have horig_lt : (if i < ctz11 (xor11 u v) then i else i + 1) < 11 := by split <;> omega
          rw [bit11_xor11 u v _ horig_lt]
          revert hp_bit'
          generalize bit11 u (ctz11 (xor11 u v)) = up; generalize bit11 v (ctz11 (xor11 u v)) = vp
          generalize bit11 u (if i < ctz11 (xor11 u v) then i else i + 1) = uo
          generalize bit11 v (if i < ctz11 (xor11 u v) then i else i + 1) = vo
          cases up <;> cases vp <;> cases uo <;> cases vo <;> decide
        · rw [bit11_eq_false_of_lt_pow2 (n - 1) _ i (by omega) hlu (by omega),
              bit11_eq_false_of_lt_pow2 (n - 1) _ i (by omega) hlv (by omega)]
      refine ⟨restrictForm n (xor11 u v) u, restrictForm_lt n (xor11 u v) u hn hw0 hw, fun wf hwf' => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hwf'
      rcases hwf' with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inr heq_uv.symm
  obtain ⟨r0, hr0, hP_r0⟩ := hrank1
  have hpFinal : Restriction.Program r (rawInputs (n - 1))
      (image (restrictVecEmb n w false) (fun f => f ∈ outs.map (PrivateVariables.pull (liftSection sec)))) :=
    programPull prR (restrictVecEmb n w false) (C := rawInputs (n - 1)) (fun f hf => by
      have h1 := pull_oracleInputs_restrict n w hn hw0 hw false [u, v] f hf
      exact affPull (i := id) (oracleInputs_rank1_aff (n - 1) (by omega) r0 _ hr0 hP_r0) h1)
  refine ⟨r, hkr, ?_⟩
  apply decode hpFinal
  rintro f ⟨g, hg, rfl⟩
  have h1 : ∀ o : Fin 4, Restriction.pull (restrictVecEmb n w false) (F o) =
      Restriction.pull (restrictVecEmb n w false) (PrivateVariables.pull (liftSection sec) (targetOut o)) := fun o => by
    funext y
    simp only [Restriction.pull, PrivateVariables.pull, liftSection, targetOut]
    rw [dotVec_restrictVecEmb n w hn hw0 hw false y]
    cases coFn o <;> simp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · refine .base _ ⟨_, List.mem_map.mpr ⟨targetOut 0, by simp [outs], rfl⟩, ?_⟩
    funext y; simp [comb4, b0, b1, b2, b3, h1 0]
  · refine .base _ ⟨_, List.mem_map.mpr ⟨targetOut 1, by simp [outs], rfl⟩, ?_⟩
    funext y; simp [comb4, b0, b1, b2, b3, h1 1]
  · refine .base _ ⟨_, List.mem_map.mpr ⟨targetOut 2, by simp [outs], rfl⟩, ?_⟩
    funext y; simp [comb4, b0, b1, b2, b3, h1 2]
  · refine .base _ ⟨_, List.mem_map.mpr ⟨targetOut 3, by simp [outs], rfl⟩, ?_⟩
    funext y; simp [comb4, b0, b1, b2, b3, h1 3]

/-! ### 7. First-Gate Peeling, Swap-or-Collapse, and Exact-Dimension Obstruction -/

private theorem program_image_id {X : Type} {k : Nat} {B T : Family X}
    (p : Restriction.Program k B (image id T)) : Restriction.Program k B T :=
  decode p (fun f hf => .base f ⟨f, hf, rfl⟩)

/-- Extract the two affine linear forms `(w1, w2)` of the first AND gate of a `(k+1)`-gate program
    over `rawInputs n`. Either the gate is degenerate (affine → `k`-gate program directly) OR
    `w1, w2, w1 ⊕ w2` are 3 distinct nonzero forms and the tail runs over `oracleInputs n [w1, w2]`
    and also collapses on every hyperplane `⟨w, z⟩ = c` (`w ∈ {w1, w2, w1 ⊕ w2}`). -/
theorem peel_first_gate_raw (n : Nat) (hn : n ≤ 11) {k : Nat} {T : Family (Vec n)}
    (p : Restriction.Program (k + 1) (rawInputs n) T) :
    (Restriction.Program k (rawInputs n) T) ∨
    ∃ (w1 w2 : Nat) (c1 c2 : Bool),
      0 < w1 ∧ w1 < pow2 n ∧ 0 < w2 ∧ w2 < pow2 n ∧ w1 ≠ w2 ∧
      Restriction.Program k (oracleInputs n [w1, w2]) T ∧
      Restriction.Program k (rawInputs (n - 1)) (image (restrictVecEmb n w1 c1) T) ∧
      Restriction.Program k (rawInputs (n - 1)) (image (restrictVecEmb n w2 c2) T) ∧
      Restriction.Program k (rawInputs (n - 1)) (image (restrictVecEmb n (xor11 w1 w2) (xor c1 (xor c2 true))) T) := by
  cases p with
  | @gate _ _ _ u v hu hv tail =>
    obtain ⟨w1, c1, hw1, rfl⟩ := aff_rawInputs_form n hn hu
    obtain ⟨w2, c2, hw2, rfl⟩ := aff_rawInputs_form n hn hv
    by_cases h10 : w1 = 0
    · left; subst h10
      apply program_image_id
      apply Restriction.discard tail id (fun f hf => .base f hf)
      have heq : Restriction.pull id (mul (fun x => xor c1 (dotVec n 0 x)) (fun x => xor c2 (dotVec n w2 x))) =
          if c1 then (fun x => xor c2 (dotVec n w2 x)) else (fun _ => false) := by
        funext x; simp only [Restriction.pull, mul, id]
        have hz : dotVec n 0 x = false := by
          unfold dotVec
          have haux : ∀ L : List (Fin n), L.foldr (fun i acc => xor (bit11 0 i.val && x i) acc) false = false := by
            intro L; induction L with
            | nil => rfl | cons i is ih =>
              have hb0 : bit11 0 i.val = false := by match i.val with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => rfl
              rw [List.foldr_cons, hb0, Bool.false_and, Bool.false_xor, ih]
          exact haux _
        rw [hz]; cases c1 <;> simp
      rw [heq]; cases c1
      · exact .konst false
      · exact .add (.konst c2) (dotVec_aff n w2)
    · by_cases h20 : w2 = 0
      · left; subst h20
        apply program_image_id
        apply Restriction.discard tail id (fun f hf => .base f hf)
        have heq : Restriction.pull id (mul (fun x => xor c1 (dotVec n w1 x)) (fun x => xor c2 (dotVec n 0 x))) =
            if c2 then (fun x => xor c1 (dotVec n w1 x)) else (fun _ => false) := by
          funext x; simp only [Restriction.pull, mul, id]
          have hz : dotVec n 0 x = false := by
            unfold dotVec
            have haux : ∀ L : List (Fin n), L.foldr (fun i acc => xor (bit11 0 i.val && x i) acc) false = false := by
              intro L; induction L with
              | nil => rfl | cons i is ih =>
                have hb0 : bit11 0 i.val = false := by match i.val with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => rfl
                rw [List.foldr_cons, hb0, Bool.false_and, Bool.false_xor, ih]
            exact haux _
          rw [hz]; cases c2 <;> simp
        rw [heq]; cases c2
        · exact .konst false
        · exact .add (.konst c1) (dotVec_aff n w1)
      · by_cases heq12 : w1 = w2
        · left; subst heq12
          apply program_image_id
          apply Restriction.discard tail id (fun f hf => .base f hf)
          have heq : Restriction.pull id (mul (fun x => xor c1 (dotVec n w1 x)) (fun x => xor c2 (dotVec n w1 x))) =
              if c1 == c2 then (fun x => xor c1 (dotVec n w1 x)) else (fun _ => false) := by
            funext x; simp only [Restriction.pull, mul, id]
            cases c1 <;> cases c2 <;> simp <;> cases dotVec n w1 x <;> rfl
          rw [heq]; cases (c1 == c2)
          · exact .konst false
          · exact .add (.konst c1) (dotVec_aff n w1)
        · right
          have hw1_pos : 0 < w1 := Nat.pos_of_ne_zero h10
          have hw2_pos : 0 < w2 := Nat.pos_of_ne_zero h20
          have hw3_lt : xor11 w1 w2 < pow2 n := xor11_lt_pow2 n w1 w2 hn hw1 hw2
          have hw3_pos : 0 < xor11 w1 w2 := by
            apply Nat.pos_of_ne_zero; intro h0
            apply heq12
            apply eq_of_bit11_eq w1 w2
              (Nat.lt_of_lt_of_le hw1 (by rw [pow2_eq]; exact Nat.pow_le_pow_right (by omega) hn))
              (Nat.lt_of_lt_of_le hw2 (by rw [pow2_eq]; exact Nat.pow_le_pow_right (by omega) hn))
            intro i hi
            have hb := bit11_xor11 w1 w2 i hi
            rw [h0] at hb
            have hz : bit11 0 i = false := by match i with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => omega
            rw [hz] at hb
            cases hbi1 : bit11 w1 i <;> cases hbi2 : bit11 w2 i <;> simp [hbi1, hbi2] at hb ⊢
          refine ⟨w1, w2, c1, c2, hw1_pos, hw1, hw2_pos, hw2, heq12, ?_, ?_, ?_, ?_⟩
          · -- Tail over oracleInputs n [w1, w2]
            have hp : Restriction.Program k (oracleInputs n [w1, w2]) (image id T) :=
              programPull tail id (C := oracleInputs n [w1, w2]) (by
                rintro f (hf | rfl)
                · exact .base f (Or.inl hf)
                · refine .base _ (Or.inr fun x d hd => ?_)
                  have hd1 := hd w1 (.head _)
                  have hd2 := hd w2 (.tail _ (.head _))
                  simp only [Restriction.pull, id, mul, dotVec_xor_right, hd1, hd2, Bool.xor_false])
            exact program_image_id hp
          · -- Restrict ⟨w1, z⟩ = c1
            apply Restriction.discard tail (restrictVecEmb n w1 c1) (by rintro f ⟨i, rfl⟩; exact restrictVecEmb_aff n w1 c1 i)
            have hz : Restriction.pull (restrictVecEmb n w1 c1)
                (mul (fun x => xor c1 (dotVec n w1 x)) (fun x => xor c2 (dotVec n w2 x))) = fun _ => false := by
              funext y; simp only [Restriction.pull, mul, dotVec_restrictVecEmb n w1 hn hw1_pos hw1 c1 y]
              cases c1 <;> simp
            rw [hz]; exact .konst false
          · -- Restrict ⟨w2, z⟩ = c2
            apply Restriction.discard tail (restrictVecEmb n w2 c2) (by rintro f ⟨i, rfl⟩; exact restrictVecEmb_aff n w2 c2 i)
            have hz : Restriction.pull (restrictVecEmb n w2 c2)
                (mul (fun x => xor c1 (dotVec n w1 x)) (fun x => xor c2 (dotVec n w2 x))) = fun _ => false := by
              funext y; simp only [Restriction.pull, mul, dotVec_restrictVecEmb n w2 hn hw2_pos hw2 c2 y]
              cases c2 <;> simp
            rw [hz]; exact .konst false
          · -- Restrict ⟨w1 ⊕ w2, z⟩ = c1 ⊕ c2 ⊕ 1
            let w3 := xor11 w1 w2
            let c3 := xor c1 (xor c2 true)
            apply Restriction.discard tail (restrictVecEmb n w3 c3) (by rintro f ⟨i, rfl⟩; exact restrictVecEmb_aff n w3 c3 i)
            have hz : Restriction.pull (restrictVecEmb n w3 c3)
                (mul (fun x => xor c1 (dotVec n w1 x)) (fun x => xor c2 (dotVec n w2 x))) = fun _ => false := by
              funext y; simp only [Restriction.pull, mul]
              have hd := dotVec_restrictVecEmb n w3 hn hw3_pos hw3_lt c3 y
              rw [dotVec_xor11_left n hn w1 w2] at hd
              dsimp only [c3] at hd
              revert hd
              generalize dotVec n w1 (restrictVecEmb n w3 c3 y) = d1
              generalize dotVec n w2 (restrictVecEmb n w3 c3 y) = d2
              cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;> decide
            rw [hz]; exact .konst false

/-- **Swap-or-Collapse Lemma (`swap_or_collapse`):**
    Suppose a `(k + 2)`-gate circuit over `rawInputs n` starts with gate `G1` having linear forms
    `(w1, w2)` (generating plane `P1 = {w1, w2, w1 ⊕ w2}`). Look at the second gate `G2`:
    - Either `G2` is redundant (`(k + 1)`-gate circuit over `rawInputs n` directly),
    - Or `G2` does not use `G1` → we can SWAP `G1` and `G2` so `G2` is the first gate of a `(k + 2)`-gate
      circuit AND after both `G1, G2` only `k` gates remain over `oracleInputs n [w1, w2, u1, u2]`,
    - Or `G2` uses `G1` nontrivially → there is a nonzero hyperplane `⟨w, z⟩ = c` killing `G2`,
      leaving a `k`-gate circuit over `oracleInputs (n - 1) [restrictForm n w w1, restrictForm n w w2]`
      for `T` restricted to `⟨w, z⟩ = c`! -/
theorem swap_or_collapse (n : Nat) (hn : n ≤ 11) {k : Nat} {T : Family (Vec n)}
    (w1 w2 : Nat) (c1 c2 : Bool) (_hw1 : w1 < pow2 n) (_hw2 : w2 < pow2 n)
    (tail1 : Restriction.Program (k + 1)
      (addWire (rawInputs n) (mul (fun x => xor c1 (dotVec n w1 x)) (fun x => xor c2 (dotVec n w2 x)))) T) :
    (Restriction.Program (k + 1) (rawInputs n) T) ∨
    (∃ (u1 u2 : Nat) (_d1 _d2 : Bool),
      0 < u1 ∧ u1 < pow2 n ∧ 0 < u2 ∧ u2 < pow2 n ∧ u1 ≠ u2 ∧
      (∀ (w : Nat), w = u1 ∨ w = u2 ∨ w = xor11 u1 u2 →
        ∃ cb : Bool, Restriction.Program (k + 1) (rawInputs (n - 1)) (image (restrictVecEmb n w cb) T)) ∧
      Restriction.Program k (oracleInputs n [w1, w2, u1, u2]) T) ∨
    (∃ (w : Nat) (cw : Bool), 0 < w ∧ w < pow2 n ∧
      Restriction.Program k (oracleInputs (n - 1) [restrictForm n w w1, restrictForm n w w2])
        (image (restrictVecEmb n w cw) T)) := by
  let g1 : Signal (Vec n) := mul (fun x => xor c1 (dotVec n w1 x)) (fun x => xor c2 (dotVec n w2 x))
  cases tail1 with
  | @gate _ _ _ f1 f2 hf1 hf2 tail2 =>
    obtain ⟨a1, b1, hb1, hfe1⟩ := lastCoefficient hf1
    obtain ⟨a2, b2, hb2, hfe2⟩ := lastCoefficient hf2
    obtain ⟨u1, d1, hu1, hb1_eq⟩ := aff_rawInputs_form n hn hb1
    obtain ⟨u2, d2, hu2, hb2_eq⟩ := aff_rawInputs_form n hn hb2
    -- Helper: if mul f1 f2 is Aff (addWire (rawInputs n) g1), then G2 is redundant!
    have hRedundant : Restriction.Aff (addWire (rawInputs n) g1) (mul f1 f2) →
        Restriction.Program (k + 1) (rawInputs n) T := fun haff => by
      have hp := Restriction.discard tail2 id (fun f hf => .base f hf)
        (show Restriction.Aff (addWire (rawInputs n) g1) (Restriction.pull id (mul f1 f2)) from haff)
      have hp' : Restriction.Program k (addWire (rawInputs n) g1) T := program_image_id hp
      exact .gate (.add (.konst c1) (dotVec_aff n w1)) (.add (.konst c2) (dotVec_aff n w2)) hp'
    cases a1 <;> cases a2
    · -- Case (false, false): G2 does NOT depend on G1!
      have hf1_eq : f1 = fun x => xor d1 (dotVec n u1 x) := by
        rw [hfe1, hb1_eq]; funext x; simp [plus, scale]
      have hf2_eq : f2 = fun x => xor d2 (dotVec n u2 x) := by
        rw [hfe2, hb2_eq]; funext x; simp [plus, scale]
      have hDot0 : ∀ x : Vec n, dotVec n 0 x = false := fun x => by
        unfold dotVec
        have haux : ∀ L : List (Fin n), L.foldr (fun i acc => xor (bit11 0 i.val && x i) acc) false = false := by
          intro L; induction L with
          | nil => rfl | cons i is ih =>
            have hb0 : bit11 0 i.val = false := by match i.val with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => rfl
            rw [List.foldr_cons, hb0, Bool.false_and, Bool.false_xor, ih]
        exact haux _
      by_cases hu10 : u1 = 0
      · left; apply hRedundant
        have heq : mul f1 f2 = if d1 then f2 else fun _ => false := by
          funext x; simp only [mul]; rw [hf1_eq, hu10]; dsimp only; rw [hDot0]; cases d1 <;> simp
        rw [heq]; cases d1
        · exact .konst false
        · exact hf2
      · by_cases hu20 : u2 = 0
        · left; apply hRedundant
          have heq : mul f1 f2 = if d2 then f1 else fun _ => false := by
            funext x; simp only [mul]; rw [hf2_eq, hu20]; dsimp only; rw [hDot0]; cases d2 <;> simp
          rw [heq]; cases d2
          · exact .konst false
          · exact hf1
        · by_cases heq12 : u1 = u2
          · left; apply hRedundant
            have heq : mul f1 f2 = if d1 == d2 then f1 else fun _ => false := by
              funext x; rw [hf1_eq, hf2_eq, heq12]; simp only [mul]
              cases d1 <;> cases d2 <;> simp <;> cases dotVec n u2 x <;> rfl
            rw [heq]; cases (d1 == d2)
            · exact .konst false
            · exact hf1
          · right; left
            have hu1p : 0 < u1 := Nat.pos_of_ne_zero hu10
            have hu2p : 0 < u2 := Nat.pos_of_ne_zero hu20
            have hu3_lt : xor11 u1 u2 < pow2 n := xor11_lt_pow2 n u1 u2 hn hu1 hu2
            have hu3_pos : 0 < xor11 u1 u2 := by
              apply Nat.pos_of_ne_zero; intro h0; apply heq12
              apply eq_of_bit11_eq u1 u2
                (Nat.lt_of_lt_of_le hu1 (by rw [pow2_eq]; exact Nat.pow_le_pow_right (by omega) hn))
                (Nat.lt_of_lt_of_le hu2 (by rw [pow2_eq]; exact Nat.pow_le_pow_right (by omega) hn))
              intro i hi; have hb := bit11_xor11 u1 u2 i hi; rw [h0] at hb
              have hz : bit11 0 i = false := by match i with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => omega
              rw [hz] at hb; cases hbi1 : bit11 u1 i <;> cases hbi2 : bit11 u2 i <;> simp [hbi1, hbi2] at hb ⊢
            have hSwappedTail : Restriction.Program (k + 1) (addWire (rawInputs n) (mul f1 f2)) T := by
              apply Program.gate (u := fun x => xor c1 (dotVec n w1 x)) (v := fun x => xor c2 (dotVec n w2 x))
                (weaken (.add (.konst c1) (dotVec_aff n w1))) (weaken (.add (.konst c2) (dotVec_aff n w2)))
              have hp := programPull tail2 id (C := addWire (addWire (rawInputs n) (mul f1 f2)) g1) (by
                rintro f ((hf | rfl) | rfl)
                · exact .base f (Or.inl (Or.inl hf))
                · exact .base g1 (Or.inr rfl)
                · exact .base (mul f1 f2) (Or.inl (Or.inr rfl)))
              exact program_image_id hp
            refine ⟨u1, u2, d1, d2, hu1p, hu1, hu2p, hu2, heq12, ?_, ?_⟩
            · rintro w (rfl | rfl | rfl)
              · refine ⟨d1, Restriction.discard hSwappedTail (restrictVecEmb n w d1)
                  (by rintro f ⟨i, rfl⟩; exact restrictVecEmb_aff n w d1 i) ?_⟩
                have hz : Restriction.pull (restrictVecEmb n w d1) (mul f1 f2) = fun _ => false := by
                  funext y; simp only [Restriction.pull, mul, hf1_eq, dotVec_restrictVecEmb n w hn hu1p hu1 d1 y]
                  cases d1 <;> simp
                rw [hz]; exact .konst false
              · refine ⟨d2, Restriction.discard hSwappedTail (restrictVecEmb n w d2)
                  (by rintro f ⟨i, rfl⟩; exact restrictVecEmb_aff n w d2 i) ?_⟩
                have hz : Restriction.pull (restrictVecEmb n w d2) (mul f1 f2) = fun _ => false := by
                  funext y; simp only [Restriction.pull, mul, hf2_eq, dotVec_restrictVecEmb n w hn hu2p hu2 d2 y]
                  cases d2 <;> simp
                rw [hz]; exact .konst false
              · let u3 := xor11 u1 u2
                let d3 := xor d1 (xor d2 true)
                refine ⟨d3, Restriction.discard hSwappedTail (restrictVecEmb n u3 d3)
                  (by rintro f ⟨i, rfl⟩; exact restrictVecEmb_aff n u3 d3 i) ?_⟩
                have hz : Restriction.pull (restrictVecEmb n u3 d3) (mul f1 f2) = fun _ => false := by
                  funext y; simp only [Restriction.pull, mul, hf1_eq, hf2_eq]
                  have hd := dotVec_restrictVecEmb n u3 hn hu3_pos hu3_lt d3 y
                  rw [dotVec_xor11_left n hn u1 u2] at hd
                  dsimp only [d3] at hd; revert hd
                  generalize dotVec n u1 (restrictVecEmb n u3 d3 y) = x1
                  generalize dotVec n u2 (restrictVecEmb n u3 d3 y) = x2
                  cases d1 <;> cases d2 <;> cases x1 <;> cases x2 <;> decide
                rw [hz]; exact .konst false
            · have hp : Restriction.Program k (oracleInputs n [w1, w2, u1, u2]) (image id T) :=
                programPull tail2 id (C := oracleInputs n [w1, w2, u1, u2]) (by
                  rintro f ((hf | rfl) | rfl)
                  · exact .base f (Or.inl hf)
                  · refine .base _ (Or.inr fun x d hd => ?_)
                    have h1 := hd w1 (.head _); have h2 := hd w2 (.tail _ (.head _))
                    simp only [Restriction.pull, id, mul, dotVec_xor_right, h1, h2, Bool.xor_false]
                  · refine .base _ (Or.inr fun x d hd => ?_)
                    have h1 := hd u1 (.tail _ (.tail _ (.head _)))
                    have h2 := hd u2 (.tail _ (.tail _ (.tail _ (.head _))))
                    simp only [Restriction.pull, id, mul, hf1_eq, hf2_eq, dotVec_xor_right, h1, h2, Bool.xor_false])
              exact program_image_id hp
    · -- Case (false, true): G2 = (d1 ^^ dot u1) && (d2 ^^ dot u2 ^^ g1)
      by_cases hu10 : u1 = 0
      · left; apply hRedundant
        have heq : mul f1 f2 = if d1 then f2 else fun _ => false := by
          funext x; rw [hfe1, hb1_eq, hu10]
          have hz : dotVec n 0 x = false := by
            unfold dotVec; have haux : ∀ L : List (Fin n), L.foldr (fun i acc => xor (bit11 0 i.val && x i) acc) false = false := by
              intro L; induction L with
              | nil => rfl | cons i is ih =>
                have hb0 : bit11 0 i.val = false := by match i.val with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => rfl
                rw [List.foldr_cons, hb0, Bool.false_and, Bool.false_xor, ih]
            exact haux _
          simp [mul, plus, scale, hz]; cases d1 <;> simp
        rw [heq]; cases d1
        · exact .konst false
        · exact hf2
      · right; right
        have hu1p : 0 < u1 := Nat.pos_of_ne_zero hu10
        refine ⟨u1, d1, hu1p, hu1, ?_⟩
        apply Restriction.discard tail2 (restrictVecEmb n u1 d1)
          (by
            rintro f (hf | rfl)
            · exact pull_oracleInputs_restrict n u1 hn hu1p hu1 d1 [w1, w2] f (Or.inl hf)
            · exact pull_oracleInputs_restrict n u1 hn hu1p hu1 d1 [w1, w2] g1 (Or.inr fun x d hd => by
                have hd1 := hd w1 (.head _); have hd2 := hd w2 (.tail _ (.head _))
                simp only [g1, mul, dotVec_xor_right, hd1, hd2, Bool.xor_false]))
        have hz : Restriction.pull (restrictVecEmb n u1 d1) (mul f1 f2) = fun _ => false := by
          funext y; simp only [Restriction.pull, mul, hfe1, hb1_eq, plus, scale, Bool.false_and, Bool.xor_false,
            dotVec_restrictVecEmb n u1 hn hu1p hu1 d1 y]
          cases d1 <;> simp
        rw [hz]; exact .konst false
    · -- Case (true, false): G2 = (d1 ^^ dot u1 ^^ g1) && (d2 ^^ dot u2)
      by_cases hu20 : u2 = 0
      · left; apply hRedundant
        have heq : mul f1 f2 = if d2 then f1 else fun _ => false := by
          funext x; rw [hfe2, hb2_eq, hu20]
          have hz : dotVec n 0 x = false := by
            unfold dotVec; have haux : ∀ L : List (Fin n), L.foldr (fun i acc => xor (bit11 0 i.val && x i) acc) false = false := by
              intro L; induction L with
              | nil => rfl | cons i is ih =>
                have hb0 : bit11 0 i.val = false := by match i.val with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => rfl
                rw [List.foldr_cons, hb0, Bool.false_and, Bool.false_xor, ih]
            exact haux _
          simp [mul, plus, scale, hz]; cases d2 <;> simp
        rw [heq]; cases d2
        · exact .konst false
        · exact hf1
      · right; right
        have hu2p : 0 < u2 := Nat.pos_of_ne_zero hu20
        refine ⟨u2, d2, hu2p, hu2, ?_⟩
        apply Restriction.discard tail2 (restrictVecEmb n u2 d2)
          (by
            rintro f (hf | rfl)
            · exact pull_oracleInputs_restrict n u2 hn hu2p hu2 d2 [w1, w2] f (Or.inl hf)
            · exact pull_oracleInputs_restrict n u2 hn hu2p hu2 d2 [w1, w2] g1 (Or.inr fun x d hd => by
                have hd1 := hd w1 (.head _); have hd2 := hd w2 (.tail _ (.head _))
                simp only [g1, mul, dotVec_xor_right, hd1, hd2, Bool.xor_false]))
        have hz : Restriction.pull (restrictVecEmb n u2 d2) (mul f1 f2) = fun _ => false := by
          funext y; simp only [Restriction.pull, mul, hfe2, hb2_eq, plus, scale, Bool.false_and, Bool.xor_false,
            dotVec_restrictVecEmb n u2 hn hu2p hu2 d2 y]
          cases d2 <;> simp
        rw [hz]; exact .konst false
    · -- Case (true, true): G2 = (d1 ^^ dot u1 ^^ g1) && (d2 ^^ dot u2 ^^ g1)
      by_cases heq12 : u1 = u2
      · left; apply hRedundant
        subst heq12
        have heq : mul f1 f2 = if d1 == d2 then f1 else fun _ => false := by
          funext x; rw [hfe1, hfe2, hb1_eq, hb2_eq]
          cases d1 <;> cases d2 <;> simp [mul, plus, scale] <;> cases dotVec n u1 x <;> cases g1 x <;> rfl
        rw [heq]; cases (d1 == d2)
        · exact .konst false
        · exact hf1
      · right; right
        let w := xor11 u1 u2
        let cw := xor d1 (xor d2 true)
        have hw_lt : w < pow2 n := xor11_lt_pow2 n u1 u2 hn hu1 hu2
        have hw_pos : 0 < w := by
          apply Nat.pos_of_ne_zero; intro h0; apply heq12
          apply eq_of_bit11_eq u1 u2
            (Nat.lt_of_lt_of_le hu1 (by rw [pow2_eq]; exact Nat.pow_le_pow_right (by omega) hn))
            (Nat.lt_of_lt_of_le hu2 (by rw [pow2_eq]; exact Nat.pow_le_pow_right (by omega) hn))
          intro i hi; have hb := bit11_xor11 u1 u2 i hi
          dsimp only [w] at h0; rw [h0] at hb
          have hz : bit11 0 i = false := by match i with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => omega
          rw [hz] at hb; cases hbi1 : bit11 u1 i <;> cases hbi2 : bit11 u2 i <;> simp [hbi1, hbi2] at hb ⊢
        refine ⟨w, cw, hw_pos, hw_lt, ?_⟩
        apply Restriction.discard tail2 (restrictVecEmb n w cw)
          (by
            rintro f (hf | rfl)
            · exact pull_oracleInputs_restrict n w hn hw_pos hw_lt cw [w1, w2] f (Or.inl hf)
            · exact pull_oracleInputs_restrict n w hn hw_pos hw_lt cw [w1, w2] g1 (Or.inr fun x d hd => by
                have hd1 := hd w1 (.head _); have hd2 := hd w2 (.tail _ (.head _))
                simp only [g1, mul, dotVec_xor_right, hd1, hd2, Bool.xor_false]))
        have hz : Restriction.pull (restrictVecEmb n w cw) (mul f1 f2) = fun _ => false := by
          funext y
          rw [show Restriction.pull (restrictVecEmb n w cw) (mul f1 f2) y =
              (f1 (restrictVecEmb n w cw y) && f2 (restrictVecEmb n w cw y)) from rfl,
              hfe1, hfe2, hb1_eq, hb2_eq]
          simp only [plus, scale, Bool.true_and]
          have hd := dotVec_restrictVecEmb n w hn hw_pos hw_lt cw y
          rw [dotVec_xor11_left n hn u1 u2] at hd
          dsimp only [cw] at hd
          revert hd
          generalize dotVec n u1 (restrictVecEmb n w cw y) = x1
          generalize dotVec n u2 (restrictVecEmb n w cw y) = x2
          generalize mul (fun x => xor c1 (dotVec n w1 x)) (fun x => xor c2 (dotVec n w2 x)) (restrictVecEmb n w cw y) = gx
          cases d1 <;> cases d2 <;> cases x1 <;> cases x2 <;> cases gx <;> decide
        rw [hz]; exact .konst false

/-! ### 8. Exact-Dimension Rank Obstruction (`exact_dim_rank_obstruction`) -/

def linCombSig {X : Type} : (L : List (Signal X)) → Bits L.length → Signal X
  | [], _ => fun _ => false
  | f :: fs, (b, bs) =>
    if b then plus f (linCombSig fs bs) else linCombSig fs bs

def xorBits : {r : Nat} → Bits r → Bits r → Bits r
  | 0, (), () => ()
  | _ + 1, (b1, bs1), (b2, bs2) => (xor b1 b2, xorBits bs1 bs2)

theorem linCombSig_zero {X : Type} : ∀ (L : List (Signal X)), linCombSig L (zero L.length) = fun _ => false
  | [] => rfl
  | _ :: fs => by simp [linCombSig, zero, linCombSig_zero fs]

theorem linCombSig_plus {X : Type} :
    ∀ (L : List (Signal X)) (a b : Bits L.length),
      plus (linCombSig L a) (linCombSig L b) = linCombSig L (xorBits a b)
  | [], (), () => by funext _; simp [linCombSig, plus]
  | f :: fs, (b1, bs1), (b2, bs2) => by
    simp only [List.length_cons, linCombSig, xorBits]
    rw [← linCombSig_plus fs bs1 bs2]
    funext x; simp only [plus]
    cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.false_xor, Bool.xor_self, plus] <;>
      cases f x <;> cases linCombSig fs bs1 x <;> cases linCombSig fs bs2 x <;> rfl

theorem linCombSig_aff {X : Type} {C : Family X} :
    ∀ (L : List (Signal X)) (a : Bits L.length),
      (∀ f ∈ L, Restriction.Aff C f) → Restriction.Aff C (linCombSig L a)
  | [], (), _ => .konst false
  | f :: fs, (b, bs), h => by
    simp only [linCombSig]; cases b
    · exact linCombSig_aff fs bs (fun g hg => h g (.tail _ hg))
    · exact .add (h f (.head _)) (linCombSig_aff fs bs (fun g hg => h g (.tail _ hg)))

theorem linCombSig_pull_aff {X Y : Type} {C : Family Y} (emb : Y → X) :
    ∀ (L : List (Signal X)) (a : Bits L.length),
      (∀ f ∈ L, Restriction.Aff C (Restriction.pull emb f)) →
      Restriction.Aff C (Restriction.pull emb (linCombSig L a))
  | [], (), _ => .konst false
  | f :: fs, (b, bs), h => by
    simp only [linCombSig]; cases b
    · exact linCombSig_pull_aff emb fs bs (fun g hg => h g (.tail _ hg))
    · exact .add (h f (.head _)) (linCombSig_pull_aff emb fs bs (fun g hg => h g (.tail _ hg)))

theorem xorBits_self : ∀ {r : Nat} (a : Bits r), xorBits a a = zero r
  | 0, () => rfl
  | _ + 1, (b, bs) => by simp [xorBits, zero, xorBits_self bs]

theorem xorBits_ne_zero_of_ne : ∀ {r : Nat} {a b : Bits r}, a ≠ b → xorBits a b ≠ zero r
  | 0, (), (), h => False.elim (h rfl)
  | _ + 1, (b1, bs1), (b2, bs2), h => by
    intro heq
    simp only [xorBits, zero, Prod.mk.injEq] at heq
    have hb : b1 = b2 := by cases b1 <;> cases b2 <;> simp_all
    have hbs : bs1 = bs2 := Classical.byContradiction (fun hne => xorBits_ne_zero_of_ne hne heq.2)
    exact h (by subst hb; subst hbs; rfl)

/-- Pigeonhole dimension bound: if `r` AND gates over `B0` compute `r + 1` signals `L`,
    some nonzero linear combination of `L` ALREADY lies in `Aff B0`! -/
theorem dim_pigeonhole {X : Type} :
    ∀ (r : Nat) (B0 : Family X) (L : List (Signal X)),
      L.length = r + 1 → Restriction.Program r B0 (fun f => f ∈ L) →
      ∃ a : Bits L.length, a ≠ zero L.length ∧ Restriction.Aff B0 (linCombSig L a) := by
  intro r; induction r with
  | zero =>
    intro B0 L hL p
    cases L with
    | nil => simp at hL
    | cons f fs =>
      cases p with
      | done dec =>
        refine ⟨(true, zero fs.length), ?_, ?_⟩
        · intro h; simp [zero] at h
        · have heq : linCombSig (f :: fs) (true, zero fs.length) = f := by
            simp only [linCombSig, linCombSig_zero fs]
            funext x; simp [plus]
          rw [heq]; exact dec f (.head _)
  | succ r ih =>
    intro B0 L hL p
    cases p with
    | @gate _ _ _ u v hu hv tail =>
      -- `tail` uses `r` gates over `B1 := addWire B0 (mul u v)` to compute `L` (`r + 2` signals).
      -- Drop the first signal `f0` of `L` (`L = f0 :: L1`, `L1.length = r + 1`) AND apply IH to `L1`?
      -- Even better: apply IH to BOTH `L1` (length `r + 1`) AND (if `L1` combo uses `mul u v`), find a second
      -- independent combo using `f0` + remaining `r` signals!
      cases L with
      | nil => simp at hL
      | cons f0 L1 =>
        have hL1 : L1.length = r + 1 := by simpa using hL
        have tail1 : Restriction.Program r (addWire B0 (mul u v)) (fun f => f ∈ L1) :=
          decode tail (fun f hf => .base f (.tail _ hf))
        obtain ⟨a1, ha1_nz, ha1_aff⟩ := ih (addWire B0 (mul u v)) L1 hL1 tail1
        obtain ⟨c1, b1, hb1, heq1⟩ := lastCoefficient ha1_aff
        cases c1 with
        | false =>
          -- `linCombSig L1 a1` is ALREADY in `Aff B0`!
          refine ⟨(false, a1), fun h => ha1_nz (by simpa [zero] using congrArg Prod.snd h), ?_⟩
          have htriv : plus b1 (scale false (mul u v)) = b1 := funext (fun x => by simp [plus, scale])
          simpa [linCombSig, heq1, htriv] using hb1
        | true =>
          -- `linCombSig L1 a1 = plus b1 (mul u v)`!
          -- Find a pivot index `j` where `a1` is `true`, delete `L1[j]` from `L1`, prepend `f0`, get `L2` of length `r + 1`!
          have hsplit : ∀ (M : List (Signal X)) (a : Bits M.length), a ≠ zero M.length →
              ∃ (M' : List (Signal X)) (hlen' : M'.length + 1 = M.length)
                (lift : Bits M'.length → Bits M.length),
                (∀ f ∈ M', f ∈ M) ∧
                (∀ bs, linCombSig M' bs = linCombSig M (lift bs)) ∧
                (∀ bs, lift bs ≠ a) ∧
                (∀ bs, bs ≠ zero M'.length → lift bs ≠ zero M.length) := by
            intro M; induction M with
            | nil => intro () h; exact False.elim (h rfl)
            | cons g gs ihM =>
              intro ⟨bg, bgs⟩ hnz
              cases bg with
              | true =>
                refine ⟨gs, rfl, fun bs => (false, bs), fun f hf => .tail _ hf, fun _ => rfl,
                  fun bs heq => by simp at heq, fun bs hbs heq => hbs (by simpa [zero] using congrArg Prod.snd heq)⟩
              | false =>
                have hgs_nz : bgs ≠ zero gs.length := fun h => hnz (by simp [zero, h])
                obtain ⟨gs', hlg', lift', hsub', hlin', hne', hnz'⟩ := ihM bgs hgs_nz
                refine ⟨g :: gs', by simp [hlg'], fun ⟨b0, bs⟩ => (b0, lift' bs),
                  fun f hf => by rcases List.mem_cons.mp hf with rfl | ht; exact .head _; exact .tail _ (hsub' f ht),
                  fun ⟨b0, bs⟩ => by simp only [linCombSig]; cases b0 <;> simp [hlin' bs],
                  fun ⟨b0, bs⟩ heq => hne' bs (congrArg Prod.snd heq),
                  fun ⟨b0, bs⟩ hbs heq => by
                    have h1 : b0 = false := congrArg Prod.fst heq
                    have h2 : lift' bs = zero gs.length := congrArg Prod.snd heq
                    exact hnz' bs (fun h => hbs (by simp [zero, h1, h])) h2⟩
          obtain ⟨L1', hL1', lift, hsub, hlin, hne_a1, hnz_lift⟩ := hsplit L1 a1 ha1_nz
          let L2 : List (Signal X) := f0 :: L1'
          have hL2 : L2.length = r + 1 := by simp [L2]; omega
          have tail2 : Restriction.Program r (addWire B0 (mul u v)) (fun f => f ∈ L2) :=
            decode tail (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | ht
              · exact .base f (.head _)
              · exact .base f (.tail _ (hsub f ht)))
          obtain ⟨⟨b0, a2⟩, ha2_nz, ha2_aff⟩ := ih (addWire B0 (mul u v)) L2 hL2 tail2
          obtain ⟨c2, b2, hb2, heq2⟩ := lastCoefficient ha2_aff
          have hlin2 : linCombSig L2 (b0, a2) = linCombSig (f0 :: L1) (b0, lift a2) := by
            simp only [L2, linCombSig]; cases b0 <;> simp [hlin a2]
          cases c2 with
          | false =>
            refine ⟨(b0, lift a2), ?_, ?_⟩
            · intro h
              have h1 : b0 = false := congrArg Prod.fst h
              have h2 : lift a2 = zero L1.length := congrArg Prod.snd h
              exact hnz_lift a2 (fun h' => ha2_nz (by simp [L2, zero, h1, h'])) h2
            · have htriv : plus b2 (scale false (mul u v)) = b2 := funext (fun x => by simp [plus, scale])
              rw [← hlin2, heq2, htriv]; exact hb2
          | true =>
            -- BOTH `(false, a1)` AND `(b0, lift a2)` equal `b + mul u v` → their XOR is NONZERO and lies in `Aff B0`!!
            refine ⟨xorBits (b0, lift a2) (false, a1), ?_, ?_⟩
            · apply xorBits_ne_zero_of_ne
              intro h; exact hne_a1 a2 (congrArg Prod.snd h)
            · rw [← linCombSig_plus, ← hlin2]
              have h1 : linCombSig (f0 :: L1) (false, a1) = plus b1 (scale true (mul u v)) := by simpa [linCombSig] using heq1
              rw [heq2, h1]
              have hcancel : plus (plus b2 (scale true (mul u v))) (plus b1 (scale true (mul u v))) = plus b2 b1 := by
                funext x; simp only [plus, scale]; cases b2 x <;> cases b1 x <;> cases mul u v x <;> rfl
              rw [hcancel]; exact .add hb2 hb1

/-- **Exact-Dimension Rank Obstruction (`exact_dim_rank_obstruction`):**
    If `k` signals `e :: H` are linearly independent modulo `Aff B`, `emb : Y → X` maps `B`
    and every `h ∈ H` into `Aff C`, and `pull emb e` cannot be computed in 1 AND gate over `C`,
    then NO `k`-gate circuit over `B` can compute `e :: H`! -/
theorem exact_dim_rank_obstruction {X Y : Type} {C : Family Y} (emb : Y → X) :
    ∀ (k : Nat) (B : Family X) (e : Signal X) (H : List (Signal X)),
      H.length + 1 = k →
      (∀ f, B f → Restriction.Aff C (Restriction.pull emb f)) →
      (∀ a : Bits (e :: H).length, a ≠ zero (e :: H).length → ¬ Restriction.Aff B (linCombSig (e :: H) a)) →
      (∀ h ∈ H, Restriction.Aff C (Restriction.pull emb h)) →
      (¬ Restriction.Program 1 C (fun g => g = Restriction.pull emb e)) →
      ¬ Restriction.Program k B (fun f => f ∈ e :: H) := by
  intro k; induction k with
  | zero => intro _ _ _ hlen; omega
  | succ k ih =>
    intro B e H hlen hB hIndep hHaff hEhard p
    cases p with
    | @gate _ _ _ u v hu hv tail =>
      let B1 := addWire B (mul u v)
      have hL : (e :: H).length = k + 1 := by simp; omega
      obtain ⟨⟨be, aH⟩, hnz, hAff1⟩ := dim_pigeonhole k B1 (e :: H) hL tail
      obtain ⟨c, b, hb, heq⟩ := lastCoefficient hAff1
      have hc : c = true := by
        cases c with
        | true => rfl
        | false =>
          have htriv : plus b (scale false (mul u v)) = b := funext (fun x => by simp [plus, scale])
          rw [htriv] at heq
          exact False.elim (hIndep (be, aH) hnz (heq ▸ hb))
      subst hc
      -- `linCombSig (e :: H) (be, aH) = plus b (mul u v)`
      cases be with
      | true =>
        -- `plus e (linCombSig H aH) = plus b (mul u v)` → 1-gate program over `C` for `pull emb e`!
        apply hEhard
        apply Restriction.Program.gate (affPull hB hu) (affPull hB hv)
        apply Restriction.Program.done
        rintro _ rfl
        have hEqE : Restriction.pull emb e =
            plus (mul (Restriction.pull emb u) (Restriction.pull emb v))
                 (plus (Restriction.pull emb b) (Restriction.pull emb (linCombSig H aH))) := by
          funext y
          have hpt := congrFun heq (emb y)
          simp only [linCombSig, ↓reduceIte, plus, scale, Bool.true_and, Restriction.pull, mul] at hpt ⊢
          revert hpt
          generalize e (emb y) = xe; generalize linCombSig H aH (emb y) = xh
          generalize b (emb y) = xb; generalize (u (emb y) && v (emb y)) = xuv
          cases xe <;> cases xh <;> cases xb <;> cases xuv <;> decide
        rw [hEqE]
        have hH1 : Restriction.Aff C (Restriction.pull emb (linCombSig H aH)) :=
          linCombSig_pull_aff emb H aH hHaff
        exact .add (.base _ (Or.inr rfl)) (.add (weaken (affPull hB hb)) (weaken hH1))
      | false =>
        -- `linCombSig H aH = plus b (mul u v)` → `pull emb (mul u v) ∈ Aff C` AND we drop one element of `H`!
        have haH_nz : aH ≠ zero H.length := fun h => hnz (by simp [zero, h])
        have hB1 : ∀ f, B1 f → Restriction.Aff C (Restriction.pull emb f) := by
          rintro f (hf | rfl)
          · exact hB f hf
          · have hEqG : Restriction.pull emb (mul u v) =
                plus (Restriction.pull emb b) (Restriction.pull emb (linCombSig H aH)) := by
              funext y; have hpt := congrFun heq (emb y)
              simp only [linCombSig, Bool.false_eq_true, ↓reduceIte, plus, scale, Bool.true_and, Restriction.pull] at hpt ⊢
              revert hpt
              generalize linCombSig H aH (emb y) = xh; generalize b (emb y) = xb; generalize mul u v (emb y) = xg
              cases xh <;> cases xb <;> cases xg <;> decide
            rw [hEqG]
            have hH1 : Restriction.Aff C (Restriction.pull emb (linCombSig H aH)) :=
              linCombSig_pull_aff emb H aH hHaff
            exact .add (affPull hB hb) hH1
        -- Split off a pivot element from `H` where `aH` is `true`
        have hsplit : ∀ (M : List (Signal X)) (a : Bits M.length), a ≠ zero M.length →
            ∃ (M' : List (Signal X)) (hlen' : M'.length + 1 = M.length)
              (lift : Bits M'.length → Bits M.length),
              (∀ f ∈ M', f ∈ M) ∧
              (∀ bs, linCombSig M' bs = linCombSig M (lift bs)) ∧
              (∀ bs, lift bs ≠ a) ∧
              (∀ bs, bs ≠ zero M'.length → lift bs ≠ zero M.length) := by
          intro M; induction M with
          | nil => intro () h; exact False.elim (h rfl)
          | cons g gs ihM =>
            intro ⟨bg, bgs⟩ hnzM
            cases bg with
            | true =>
              refine ⟨gs, rfl, fun bs => (false, bs), fun f hf => .tail _ hf, fun _ => rfl,
                fun bs h => by simp at h, fun bs hbs h => hbs (by simpa [zero] using congrArg Prod.snd h)⟩
            | false =>
              have hgs_nz : bgs ≠ zero gs.length := fun h => hnzM (by simp [zero, h])
              obtain ⟨gs', hlg', lift', hsub', hlin', hne', hnz'⟩ := ihM bgs hgs_nz
              refine ⟨g :: gs', by simp [hlg'], fun ⟨b0, bs⟩ => (b0, lift' bs),
                fun f hf => by rcases List.mem_cons.mp hf with rfl | ht; exact .head _; exact .tail _ (hsub' f ht),
                fun ⟨b0, bs⟩ => by simp only [linCombSig]; cases b0 <;> simp [hlin' bs],
                fun ⟨b0, bs⟩ h => hne' bs (congrArg Prod.snd h),
                fun ⟨b0, bs⟩ hbs h => by
                  have h1 : b0 = false := congrArg Prod.fst h
                  have h2 : lift' bs = zero gs.length := congrArg Prod.snd h
                  exact hnz' bs (fun h' => hbs (by simp [zero, h1, h'])) h2⟩
        obtain ⟨H', hH', lift, hsub, hlin, hne_aH, hnz_lift⟩ := hsplit H aH haH_nz
        have hIndep' : ∀ a' : Bits (e :: H').length, a' ≠ zero (e :: H').length →
            ¬ Restriction.Aff B1 (linCombSig (e :: H') a') := by
          intro ⟨b0, bs⟩ hnz' hAff'
          obtain ⟨c', b', hb', heq'⟩ := lastCoefficient hAff'
          have hlin' : linCombSig (e :: H') (b0, bs) = linCombSig (e :: H) (b0, lift bs) := by
            simp only [linCombSig]; cases b0 <;> simp [hlin bs]
          cases c' with
          | false =>
            have htriv : plus b' (scale false (mul u v)) = b' := funext (fun x => by simp [plus, scale])
            rw [htriv, hlin'] at heq'
            apply hIndep (b0, lift bs)
            · intro h
              have h1 : b0 = false := congrArg Prod.fst h
              have h2 : lift bs = zero H.length := congrArg Prod.snd h
              exact hnz_lift bs (fun h' => hnz' (by simp [zero, h1, h'])) h2
            · exact heq' ▸ hb'
          | true =>
            apply hIndep (xorBits (b0, lift bs) (false, aH))
            · apply xorBits_ne_zero_of_ne; intro h; exact hne_aH bs (congrArg Prod.snd h)
            · rw [← linCombSig_plus, ← hlin', heq', heq]
              have hcancel : plus (plus b' (scale true (mul u v))) (plus b (scale true (mul u v))) = plus b' b := by
                funext x; simp only [plus, scale]; cases b' x <;> cases b x <;> cases mul u v x <;> rfl
              rw [hcancel]; exact .add hb' hb
        have tail' : Restriction.Program k B1 (fun f => f ∈ e :: H') :=
          decode tail (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | ht
            · exact .base f (.head _)
            · exact .base f (.tail _ (hsub f ht)))
        exact ih B1 e H' (by omega) hB1 hIndep' (fun h hh => hHaff h (hsub h hh)) hEhard tail'

/-- Convenience: a signal `f : Vec m → Bool` whose 4-point polar form has two independent
    rank-2 blocks (witnessed by `checkCert4O` bound ≥ 2!) CANNOT be computed in 1 AND gate over `rawInputs m`! -/
theorem not_program1_of_mc2 {m : Nat} {f : Signal (Vec m)}
    (h2 : ∀ {k : Nat}, Restriction.Program k (rawInputs m) (fun g => g = f) → 2 ≤ k) :
    ¬ Restriction.Program 1 (rawInputs m) (fun g => g = f) := fun p => by
  have := h2 p; omega

/-! ### 9. Symmetry Transport on `Pol4Data` -/

/-- Apply an `n`-row binary matrix `M` (`M.length = n`) to `x : Vec n`. -/
def matApplyVec (n : Nat) (M : List Nat) (x : Vec n) : Vec n :=
  fun i => dotVec n (getRow i.val M) x

theorem matApplyVec_aff (n : Nat) (M : List Nat) (i : Fin n) :
    Restriction.Aff (rawInputs n) (fun x => matApplyVec n M x i) :=
  dotVec_aff n (getRow i.val M)

theorem matApplyVec_add (n : Nat) (M : List Nat) (x y : Vec n) :
    matApplyVec n M (xorVec x y) = xorVec (matApplyVec n M x) (matApplyVec n M y) := by
  funext i; exact dotVec_xor_right n (getRow i.val M) x y

theorem matApplyVec_zero (n : Nat) (M : List Nat) :
    matApplyVec n M (zeroVec n) = zeroVec n := by
  funext i; exact dotVec_zero_right n (getRow i.val M)

/-- Check that `T` (column-encoded or row-encoded matrix `M` of `n` rows) and `4×4` output mask list
    `outMasks = [m0, m1, m2, m3]` preserve polar form `P`:
    `∀ o ∈ {0..3}, ∀ i j < n, polEval P (outMasks[o]) (M * e_i) (M * e_j) = bit11 P_o[i] j`. -/
def matApplyNat (_n : Nat) (M : List Nat) (v : Nat) : Nat :=
  let rec go : Nat → List Nat → Nat
    | _, [] => 0
    | i, r :: rs => (if dot11 r v then pow2 i else 0) + go (i + 1) rs
  go 0 M

def checkPolSym (n : Nat) (P : Pol4Data) (M : List Nat) (m0 m1 m2 m3 : Nat) : Bool :=
  let cols := (List.range n).map (fun j => matApplyNat n M (pow2 j))
  let chkRow (mask : Nat) (rows : List Nat) : Bool :=
    (List.range n).all (fun i =>
      let ci := getRow i cols
      let ri := getRow i rows
      (List.range n).all (fun j =>
        dotPol4 P mask ci (getRow j cols) == bit11 ri j))
  (M.length == n) && M.all (fun r => r < pow2 n) &&
  chkRow m0 P.p0 && chkRow m1 P.p1 && chkRow m2 P.p2 && chkRow m3 P.p3

theorem matApplyNat_eq_matApplyVec (n : Nat) (hn : n ≤ 11) (M : List Nat) (v : Nat)
    (hlen : M.length = n) (hbd : ∀ r ∈ M, r < pow2 n) :
    natToVec n (matApplyNat n M v) = matApplyVec n M (natToVec n v) := by
  have hval : ∀ (i : Nat) (rs : List Nat), i + rs.length = n → (∀ r ∈ rs, r < pow2 n) →
      (∀ k, k < rs.length → getRow k rs = getRow (i + k) M) →
      matApplyNat.go v i rs =
      (List.range rs.length).foldr (fun k acc => (if dot11 (getRow (i + k) M) v then pow2 (i + k) else 0) + acc) 0 := by
    intro i rs; induction rs generalizing i with
    | nil => intro _ _ _; rfl
    | cons r rs ih =>
      intro hir hbd' hidx; simp only [matApplyNat.go, List.length_cons]
      have hrange : ∀ m, List.range (m + 1) = 0 :: (List.range m).map Nat.succ := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
          calc List.range (m + 1 + 1) = List.range (m + 1) ++ [m + 1] := List.range_succ
            _ = (0 :: (List.range m).map Nat.succ) ++ [m + 1] := by rw [ihm]
            _ = 0 :: (List.range m ++ [m]).map Nat.succ := by simp [List.map_append]
            _ = 0 :: (List.range (m + 1)).map Nat.succ := by rw [← List.range_succ]
      rw [hrange, List.foldr_cons, List.foldr_map, ih (i + 1) (by simp at hir; omega)
        (fun x hx => hbd' x (.tail _ hx)) (fun k hk => by simpa [getRow, Nat.add_assoc, Nat.add_comm 1] using hidx (k + 1) (by simp; omega))]
      have hr0 : r = getRow i M := by simpa [getRow] using hidx 0 (by simp)
      rw [hr0]; simp only [Nat.add_zero]
      congr 1; congr 1; funext k acc
      have : i + (k + 1) = i + 1 + k := by omega
      simp only [this]
  have hget : ∀ (L : List Nat) (k : Nat) (hk : k < L.length), L[k] = getRow k L := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih => intro k hk; cases k with | zero => rfl | succ k => exact ih k (by simpa using hk)
  have hfull : matApplyNat n M v =
      (List.range n).foldr (fun k acc => (if dot11 (getRow k M) v then pow2 k else 0) + acc) 0 := by
    have h0 := hval 0 M (by omega) hbd (fun k _ => by simp)
    simpa [matApplyNat, hlen] using h0
  have hpack := range_foldr_eq_pack11 n hn (fun k => dot11 (getRow k M) v)
  funext i
  simp only [natToVec, matApplyVec]
  have hget_mem : getRow i.val M ∈ M := by
    rw [← hget M i.val (by have := i.isLt; omega)]; exact List.getElem_mem _
  rw [dotVec_natToVec n hn (getRow i.val M) v (hbd _ hget_mem), hfull, hpack]
  have hp11 := bit11_pack11
    (if 0 < n then dot11 (getRow 0 M) v else false) (if 1 < n then dot11 (getRow 1 M) v else false)
    (if 2 < n then dot11 (getRow 2 M) v else false) (if 3 < n then dot11 (getRow 3 M) v else false)
    (if 4 < n then dot11 (getRow 4 M) v else false) (if 5 < n then dot11 (getRow 5 M) v else false)
    (if 6 < n then dot11 (getRow 6 M) v else false) (if 7 < n then dot11 (getRow 7 M) v else false)
    (if 8 < n then dot11 (getRow 8 M) v else false) (if 9 < n then dot11 (getRow 9 M) v else false)
    (if 10 < n then dot11 (getRow 10 M) v else false)
  have hilt : i.val < n := i.isLt
  match hi : i.val with
  | 0 => rw [hi] at hilt; simpa [bit11, hilt] using hp11.1
  | 1 => rw [hi] at hilt; simpa [bit11, hilt] using hp11.2.1
  | 2 => rw [hi] at hilt; simpa [bit11, hilt] using hp11.2.2.1
  | 3 => rw [hi] at hilt; simpa [bit11, hilt] using hp11.2.2.2.1
  | 4 => rw [hi] at hilt; simpa [bit11, hilt] using hp11.2.2.2.2.1
  | 5 => rw [hi] at hilt; simpa [bit11, hilt] using hp11.2.2.2.2.2.1
  | 6 => rw [hi] at hilt; simpa [bit11, hilt] using hp11.2.2.2.2.2.2.1
  | 7 => rw [hi] at hilt; simpa [bit11, hilt] using hp11.2.2.2.2.2.2.2.1
  | 8 => rw [hi] at hilt; simpa [bit11, hilt] using hp11.2.2.2.2.2.2.2.2.1
  | 9 => rw [hi] at hilt; simpa [bit11, hilt] using hp11.2.2.2.2.2.2.2.2.2.1
  | 10 => rw [hi] at hilt; simpa [bit11, hilt] using hp11.2.2.2.2.2.2.2.2.2.2
  | _ + 11 => omega

/-- If `checkPolSym n P M m0 m1 m2 m3 = true`, then the transformed 4-output tuple
    `G o x := comb4 F (outMask o) (matApplyVec n M x)` ALSO has polar matrix `P`! -/
theorem checkPolSym_sound (n : Nat) (hn : n ≤ 11) (P : Pol4Data) (hwf : Pol4WF n P)
    (M : List Nat) (m0 m1 m2 m3 : Nat) (hchk : checkPolSym n P M m0 m1 m2 m3 = true)
    (F : Fin 4 → Signal (Vec n)) (hpol : HasPolar4 n P F) :
    HasPolar4 n P (fun o x =>
      let m := match o.val with | 0 => m0 | 1 => m1 | 2 => m2 | _ => m3
      comb4 F m (matApplyVec n M x)) := by
  simp only [checkPolSym, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hMlen, hMbd⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩
  have hMbd' : ∀ r ∈ M, r < pow2 n := fun r hr => by simpa using hMbd r hr
  let cols := (List.range n).map (fun j => matApplyNat n M (pow2 j))
  have hgetCols : ∀ j : Fin n, getRow j.val cols = matApplyNat n M (pow2 j.val) := by
    intro j
    have haux : ∀ L (k : Nat) (hk : k < L.length), getRow k L = L[k] := by
      intro L; induction L with
      | nil => intro _ hk; cases hk
      | cons a as ih => intro k hk; cases k with | zero => rfl | succ k => exact ih k (by simpa using hk)
    rw [haux cols j.val (by simp [cols])]
    simp [cols]
  have hnatPow2 : ∀ j : Fin n, natToVec n (pow2 j.val) = basisVec n j := fun j => by
    funext i; simp only [natToVec, basisVec, bit11_pow2 j.val i.val (by omega) (by omega)]
    by_cases h : j = i
    · subst h; simp
    · have hne1 : j.val ≠ i.val := fun hv => h (Fin.ext hv)
      have hne2 : i ≠ j := fun hv => h hv.symm
      simp [hne1, hne2]
  have hRowSound : ∀ (mask : Nat) (rows : List Nat), rows.length = n →
      (∀ i ∈ List.range n, ∀ j ∈ List.range n,
        dotPol4 P mask (getRow i cols) (getRow j cols) = bit11 (getRow i rows) j) →
      ∀ x y : Vec n, polEval n P mask (matApplyVec n M x) (matApplyVec n M y) = matEval n rows x y := by
    intro mask rows hlenR hC x y
    have hbasis : ∀ (a b : Fin n),
        polEval n P mask (matApplyVec n M (basisVec n a)) (matApplyVec n M (basisVec n b)) =
        matEval n rows (basisVec n a) (basisVec n b) := by
      intro a b
      rw [← hnatPow2 a, ← hnatPow2 b,
          ← matApplyNat_eq_matApplyVec n hn M (pow2 a.val) hMlen hMbd',
          ← matApplyNat_eq_matApplyVec n hn M (pow2 b.val) hMlen hMbd',
          polEval_eq_dotPol4 n hn P mask _ _ hwf, ← hgetCols a, ← hgetCols b,
          hC a.val (List.mem_range.mpr a.isLt) b.val (List.mem_range.mpr b.isLt)]
      -- RHS = bit11 (getRow a rows) b
      have hgetR : ∀ L (k : Nat) (hk : k < L.length), getRow k L = L[k] := by
        intro L; induction L with
        | nil => intro _ hk; cases hk
        | cons z zs ih => intro k hk; cases k with | zero => rfl | succ k => exact ih k (by simpa using hk)
      unfold matEval
      have haux : ∀ i rs acc, i + rs.length = n →
          (∀ k, k < rs.length → getRow k rs = getRow (i + k) rows) →
          matEvalAux n (basisVec n a) (basisVec n b) i rs acc =
          xor acc (if i ≤ a.val then bit11 (getRow a.val rows) b.val else false) := by
        intro i rs; induction rs generalizing i with
        | nil =>
          intro acc hir _
          simp only [List.length_nil, Nat.add_zero] at hir
          have ha := a.isLt; have hnot : ¬ (i ≤ a.val) := by omega
          simp only [matEvalAux, hnot, ↓reduceIte, Bool.xor_false]
        | cons r rs ihr =>
          intro acc hir hidx; simp only [matEvalAux]
          have hi : i < n := by simp at hir; omega
          rw [ihr (i + 1) _ (by simp at hir; omega) (fun k hk => by simpa [getRow, Nat.add_assoc, Nat.add_comm 1] using hidx (k + 1) (by simp; omega))]
          simp only [hi, ↓reduceDIte, basisVec, dotVec_basisVec]
          by_cases hia : i = a.val
          · subst hia
            have hreq : r = getRow a.val rows := by simpa [getRow] using hidx 0 (by simp)
            have hnot : ¬ (a.val + 1 ≤ a.val) := by omega
            simp [hreq, hnot]
          · have hne : (⟨i, hi⟩ : Fin n) ≠ a := fun h => hia (congrArg Fin.val h)
            have hdec : decide (⟨i, hi⟩ = a) = false := decide_eq_false_iff_not.mpr hne
            have hle_iff : (i + 1 ≤ a.val) ↔ (i ≤ a.val) := by omega
            simp [hdec, hle_iff]
      have h0 := haux 0 rows false (by omega) (fun k _ => by simp)
      simp only [Nat.zero_le, ↓reduceIte, Bool.false_xor] at h0
      rw [hnatPow2 a, hnatPow2 b]
      exact h0.symm
    rw [vec_eq_fold_basis n x, vec_eq_fold_basis n y]
    have hR : ∀ (a : Fin n) (Ly : List (Fin n)),
        polEval n P mask (matApplyVec n M (basisVec n a))
          (matApplyVec n M (Ly.foldr (fun j acc => if y j then xorVec (basisVec n j) acc else acc) (zeroVec n))) =
        matEval n rows (basisVec n a)
          (Ly.foldr (fun j acc => if y j then xorVec (basisVec n j) acc else acc) (zeroVec n)) := by
      intro a Ly; induction Ly with
      | nil => simp [matApplyVec_zero, polEval_zero_right, matEval_zero_right]
      | cons b bs ihb =>
        rw [List.foldr_cons]; cases y b
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihb
        · simp only [↓reduceIte]; rw [matApplyVec_add, polEval_add_right, matEval_add_right, ihb, hbasis a b]
    have hL : ∀ (Lx Ly : List (Fin n)),
        polEval n P mask
          (matApplyVec n M (Lx.foldr (fun j acc => if x j then xorVec (basisVec n j) acc else acc) (zeroVec n)))
          (matApplyVec n M (Ly.foldr (fun j acc => if y j then xorVec (basisVec n j) acc else acc) (zeroVec n))) =
        matEval n rows
          (Lx.foldr (fun j acc => if x j then xorVec (basisVec n j) acc else acc) (zeroVec n))
          (Ly.foldr (fun j acc => if y j then xorVec (basisVec n j) acc else acc) (zeroVec n)) := by
      intro Lx Ly; induction Lx with
      | nil => simp [matApplyVec_zero, polEval_zero_left, matEval_zero_left]
      | cons a as iha =>
        rw [List.foldr_cons]; cases x a
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact iha
        · simp only [↓reduceIte]; rw [matApplyVec_add, polEval_add_left, matEval_add_left, iha, hR a Ly]
    exact hL (List.finRange n) (List.finRange n)
  intro b x y; dsimp only
  rw [matApplyVec_add, matApplyVec_zero]
  rcases b with ⟨bv, hbv⟩
  match bv with
  | 0 =>
    change xor (xor (comb4 F m0 (xorVec (matApplyVec n M x) (matApplyVec n M y))) (comb4 F m0 (matApplyVec n M x)))
               (xor (comb4 F m0 (matApplyVec n M y)) (comb4 F m0 (zeroVec n))) = polEval n P 1 x y
    rw [hasPolar4_comb hpol m0]; simpa [polEval, b0, b1, b2, b3] using
      hRowSound m0 P.p0 hwf.1.1 (fun i hi j hj => by simpa using hc0 i hi j hj) x y
  | 1 =>
    change xor (xor (comb4 F m1 (xorVec (matApplyVec n M x) (matApplyVec n M y))) (comb4 F m1 (matApplyVec n M x)))
               (xor (comb4 F m1 (matApplyVec n M y)) (comb4 F m1 (zeroVec n))) = polEval n P 2 x y
    rw [hasPolar4_comb hpol m1]; simpa [polEval, b0, b1, b2, b3] using
      hRowSound m1 P.p1 hwf.1.2.1 (fun i hi j hj => by simpa using hc1 i hi j hj) x y
  | 2 =>
    change xor (xor (comb4 F m2 (xorVec (matApplyVec n M x) (matApplyVec n M y))) (comb4 F m2 (matApplyVec n M x)))
               (xor (comb4 F m2 (matApplyVec n M y)) (comb4 F m2 (zeroVec n))) = polEval n P 4 x y
    rw [hasPolar4_comb hpol m2]; simpa [polEval, b0, b1, b2, b3] using
      hRowSound m2 P.p2 hwf.1.2.2.1 (fun i hi j hj => by simpa using hc2 i hi j hj) x y
  | 3 =>
    change xor (xor (comb4 F m3 (xorVec (matApplyVec n M x) (matApplyVec n M y))) (comb4 F m3 (matApplyVec n M x)))
               (xor (comb4 F m3 (matApplyVec n M y)) (comb4 F m3 (zeroVec n))) = polEval n P 8 x y
    rw [hasPolar4_comb hpol m3]
    simpa [polEval, b0, b1, b2, b3] using
      hRowSound m3 P.p3 hwf.1.2.2.2 (fun i hi j hj => by simpa using hc3 i hi j hj) x y
  | _ + 4 => omega

/-- Dual action of `M` on a linear form `w`: `dotVec n w (matApplyVec n M x) = dotVec n (actMat M w) x`! -/
theorem dotVec_matApplyVec (n : Nat) (hn : n ≤ 11) (M : List Nat) (w : Nat) (x : Vec n)
    (hlen : M.length = n) (_hbd : ∀ r ∈ M, r < pow2 n) :
    dotVec n w (matApplyVec n M x) = dotVec n (actMat M w) x := by
  have hact : ∀ i rs (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Bool) (j : Fin n),
      bit11 (actMatAux w i rs x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) j.val =
      xor (bit11 (pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) j.val)
          ((List.range rs.length).foldr (fun k acc =>
            xor (bit11 w (i + k) && bit11 (getRow k rs) j.val) acc) false) := by
    intro i rs; induction rs generalizing i with
    | nil => intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 j; simp [actMatAux]
    | cons r rs ih =>
      intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 j
      have hrange : ∀ m, List.range (m + 1) = 0 :: (List.range m).map Nat.succ := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
          calc List.range (m + 1 + 1) = List.range (m + 1) ++ [m + 1] := List.range_succ
            _ = (0 :: (List.range m).map Nat.succ) ++ [m + 1] := by rw [ihm]
            _ = 0 :: (List.range m ++ [m]).map Nat.succ := by simp [List.map_append]
            _ = 0 :: (List.range (m + 1)).map Nat.succ := by rw [← List.range_succ]
      simp only [actMatAux, List.length_cons, hrange, List.foldr_cons, List.foldr_map, Nat.add_zero, getRow]
      have hidx_eq : ∀ k, i + (k + 1) = i + 1 + k := fun k => by omega
      cases hbw : bit11 w i
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_xor]
        rw [ih (i + 1) x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 j]
        congr 1; congr 1; funext k acc; rw [← hidx_eq]
      · simp only [↓reduceIte, Bool.true_and]
        rw [ih (i + 1) _ _ _ _ _ _ _ _ _ _ _ j]
        have hp1 := bit11_pack11 (xor x0 (b0 r)) (xor x1 (b1 r)) (xor x2 (b2 r)) (xor x3 (b3 r))
          (xor x4 (b4 r)) (xor x5 (b5 r)) (xor x6 (b6 r)) (xor x7 (b7 r)) (xor x8 (b8 r)) (xor x9 (b9 r)) (xor x10 (b10 r))
        have hp2 := bit11_pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
        have hbit_xor : bit11 (pack11 (xor x0 (b0 r)) (xor x1 (b1 r)) (xor x2 (b2 r)) (xor x3 (b3 r))
            (xor x4 (b4 r)) (xor x5 (b5 r)) (xor x6 (b6 r)) (xor x7 (b7 r)) (xor x8 (b8 r)) (xor x9 (b9 r)) (xor x10 (b10 r))) j.val =
            xor (bit11 (pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) j.val) (bit11 r j.val) := by
          match hj : j.val with
          | 0 => simp [bit11, hp1.1, hp2.1]
          | 1 => simp [bit11, hp1.2.1, hp2.2.1]
          | 2 => simp [bit11, hp1.2.2.1, hp2.2.2.1]
          | 3 => simp [bit11, hp1.2.2.2.1, hp2.2.2.2.1]
          | 4 => simp [bit11, hp1.2.2.2.2.1, hp2.2.2.2.2.1]
          | 5 => simp [bit11, hp1.2.2.2.2.2.1, hp2.2.2.2.2.2.1]
          | 6 => simp [bit11, hp1.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.1]
          | 7 => simp [bit11, hp1.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.1]
          | 8 => simp [bit11, hp1.2.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.2.1]
          | 9 => simp [bit11, hp1.2.2.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.2.2.1]
          | 10 => simp [bit11, hp1.2.2.2.2.2.2.2.2.2.2, hp2.2.2.2.2.2.2.2.2.2.2]
          | _ + 11 => have := j.isLt; omega
        rw [hbit_xor]
        have hfold_eq : (List.range rs.length).foldr (fun k acc => xor (bit11 w (i + 1 + k) && bit11 (getRow k rs) j.val) acc) false =
            (List.range rs.length).foldr (fun k acc => xor (bit11 w (i + (k + 1)) && bit11 (getRow k rs) j.val) acc) false := by
          congr 1; funext k acc; rw [← hidx_eq]
        rw [hfold_eq]
        generalize bit11 (pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) j.val = a
        generalize bit11 r j.val = b'
        generalize (List.range rs.length).foldr (fun k acc => xor (bit11 w (i + (k + 1)) && bit11 (getRow k rs) j.val) acc) false = c
        cases a <;> cases b' <;> cases c <;> rfl
  have hbasis : ∀ j : Fin n, dotVec n w (matApplyVec n M (basisVec n j)) = dotVec n (actMat M w) (basisVec n j) := by
    intro j
    rw [dotVec_basisVec, actMat, hact 0 M false false false false false false false false false false false j]
    have hpack0 : pack11 false false false false false false false false false false false = 0 := rfl
    have hb0 : bit11 0 j.val = false := by
      match hj : j.val with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => have := j.isLt; omega
    rw [hpack0, hb0, Bool.false_xor, hlen]
    unfold dotVec matApplyVec
    rw [← map_val_finRange n, List.foldr_map]
    congr 1; funext i acc
    simp only [Nat.zero_add, dotVec_basisVec]
  rw [vec_eq_fold_basis n x]
  have hL : ∀ L : List (Fin n),
      dotVec n w (matApplyVec n M (L.foldr (fun j acc => if x j then xorVec (basisVec n j) acc else acc) (zeroVec n))) =
      dotVec n (actMat M w) (L.foldr (fun j acc => if x j then xorVec (basisVec n j) acc else acc) (zeroVec n)) := by
    intro L; induction L with
    | nil => simp [matApplyVec_zero, dotVec_zero_right]
    | cons a as ih =>
      rw [List.foldr_cons]; cases x a
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte]; rw [matApplyVec_add, dotVec_xor_right, dotVec_xor_right, hbasis a, ih]
  exact hL (List.finRange n)

#print axioms checkCert4O_sound
#print axioms checkRestrictPol_sound
#print axioms peel_restrict_oracle_sound
#print axioms peel_first_gate_raw
#print axioms swap_or_collapse
#print axioms exact_dim_rank_obstruction
#print axioms checkPolSym_sound
#print axioms dotVec_matApplyVec

end BeyondStrassen.PolarOracleEngine
