import SharedTraceColCheck
import SharedRowColBatchLower
import MultiElim
import Restriction

/-! Pure-kernel Lean 4 lower bound for shared-trace `O09` matrix-vector pairs
    `(A x, A' y)` with `tr(A) = tr(A')`, proving exact unrestricted multiplicative
    complexity `8` across all 6 shared-trace hyperplanes of `O09`.

    Zero `sorry`, zero `native_decide`, standard axioms only. -/
namespace BeyondStrassen.SharedTraceColLower
open BeyondStrassen.SharedTraceColCert
open BeyondStrassen.SharedTraceColCheck
open BeyondStrassen.Restriction
open BeyondStrassen.SharedRowColBatchLower
open BeyondStrassen
open PrivateVariables

/-! ### 1. Bit-level algebra and `Vec n` helpers -/

abbrev Vec (n : Nat) := Fin n → Bool

def zeroVec (n : Nat) : Vec n := fun _ => false

def xorVec {n : Nat} (x y : Vec n) : Vec n := fun i => xor (x i) (y i)

def basisVec (n : Nat) (j : Fin n) : Vec n := fun i => decide (i = j)

def natToVec (n : Nat) (v : Nat) : Vec n := fun i => bit11 v i.val

def packVec (n : Nat) (x : Vec n) : Nat :=
  let f (i : Nat) : Bool := if h : i < n then x ⟨i, h⟩ else false
  pack11 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10)

def dotVec (n : Nat) (w : Nat) (x : Vec n) : Bool :=
  (List.finRange n).foldr (fun i acc => xor (bit11 w i.val && x i) acc) false

def rawInputs (n : Nat) : Family (Vec n) := fun f => ∃ i : Fin n, f = fun x => x i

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

private theorem bit11_pack11 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Bool) :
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

private theorem bit11_pack4 (x0 x1 x2 x3 : Bool) :
    b0 (pack4 x0 x1 x2 x3) = x0 ∧ b1 (pack4 x0 x1 x2 x3) = x1 ∧
    b2 (pack4 x0 x1 x2 x3) = x2 ∧ b3 (pack4 x0 x1 x2 x3) = x3 := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide

private theorem bit11_xor4 (a b : Nat) :
    b0 (xor4 a b) = xor (b0 a) (b0 b) ∧ b1 (xor4 a b) = xor (b1 a) (b1 b) ∧
    b2 (xor4 a b) = xor (b2 a) (b2 b) ∧ b3 (xor4 a b) = xor (b3 a) (b3 b) :=
  bit11_pack4 _ _ _ _

private theorem bit11_xor11 (a b i : Nat) (hi : i < 11) :
    bit11 (xor11 a b) i = xor (bit11 a i) (bit11 b i) := by
  have h := bit11_pack11 (xor (b0 a) (b0 b)) (xor (b1 a) (b1 b)) (xor (b2 a) (b2 b))
    (xor (b3 a) (b3 b)) (xor (b4 a) (b4 b)) (xor (b5 a) (b5 b)) (xor (b6 a) (b6 b))
    (xor (b7 a) (b7 b)) (xor (b8 a) (b8 b)) (xor (b9 a) (b9 b)) (xor (b10 a) (b10 b))
  match i with
  | 0 => exact h.1
  | 1 => exact h.2.1
  | 2 => exact h.2.2.1
  | 3 => exact h.2.2.2.1
  | 4 => exact h.2.2.2.2.1
  | 5 => exact h.2.2.2.2.2.1
  | 6 => exact h.2.2.2.2.2.2.1
  | 7 => exact h.2.2.2.2.2.2.2.1
  | 8 => exact h.2.2.2.2.2.2.2.2.1
  | 9 => exact h.2.2.2.2.2.2.2.2.2.1
  | 10 => exact h.2.2.2.2.2.2.2.2.2.2
  | _ + 11 => omega

private theorem bit11_pow2 (i j : Nat) (hi : i < 11) (hj : j < 11) :
    bit11 (pow2 i) j = decide (i = j) := by
  have h : ∀ a b : Fin 11, bit11 (pow2 a.val) b.val = decide (a.val = b.val) := by decide
  exact h ⟨i, hi⟩ ⟨j, hj⟩

private theorem pack11_lt (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Bool) :
    pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 < 2048 := by
  simp only [pack11]
  have h1 : ∀ (b : Bool) (c : Nat), (if b then c else 0) ≤ c := fun b c => by cases b <;> simp
  have := h1 x0 1; have := h1 x1 2; have := h1 x2 4; have := h1 x3 8
  have := h1 x4 16; have := h1 x5 32; have := h1 x6 64; have := h1 x7 128
  have := h1 x8 256; have := h1 x9 512; have := h1 x10 1024
  omega

private theorem bit11_eq_false_of_lt_pow2 (n v i : Nat) (_hn : n ≤ 11) (hv : v < pow2 n) (hi : n ≤ i) :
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

private theorem pack11_reconstruct (v : Nat) (hv : v < 2048) :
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

private theorem eq_of_bit11_eq (a b : Nat) (ha : a < 2048) (hb : b < 2048)
    (h : ∀ i < 11, bit11 a i = bit11 b i) : a = b := by
  rw [← pack11_reconstruct a ha, ← pack11_reconstruct b hb]
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega); have h8 := h 8 (by omega)
  have h9 := h 9 (by omega); have h10 := h 10 (by omega)
  simp only [bit11] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem bit11_ctz11 (n w : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n) :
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

private theorem eqNatList_eq : ∀ {xs ys : List Nat}, eqNatList xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [eqNatList, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, eqNatList_eq h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private theorem bit11_packVec (n : Nat) (hn : n ≤ 11) (x : Vec n) (i : Fin n) :
    bit11 (packVec n x) i.val = x i := by
  unfold packVec
  have h := bit11_pack11
    (if h : 0 < n then x ⟨0, h⟩ else false) (if h : 1 < n then x ⟨1, h⟩ else false)
    (if h : 2 < n then x ⟨2, h⟩ else false) (if h : 3 < n then x ⟨3, h⟩ else false)
    (if h : 4 < n then x ⟨4, h⟩ else false) (if h : 5 < n then x ⟨5, h⟩ else false)
    (if h : 6 < n then x ⟨6, h⟩ else false) (if h : 7 < n then x ⟨7, h⟩ else false)
    (if h : 8 < n then x ⟨8, h⟩ else false) (if h : 9 < n then x ⟨9, h⟩ else false)
    (if h : 10 < n then x ⟨10, h⟩ else false)
  rcases i with ⟨iv, hi⟩
  match iv with
  | 0 => simpa [bit11, hi] using h.1
  | 1 => simpa [bit11, hi] using h.2.1
  | 2 => simpa [bit11, hi] using h.2.2.1
  | 3 => simpa [bit11, hi] using h.2.2.2.1
  | 4 => simpa [bit11, hi] using h.2.2.2.2.1
  | 5 => simpa [bit11, hi] using h.2.2.2.2.2.1
  | 6 => simpa [bit11, hi] using h.2.2.2.2.2.2.1
  | 7 => simpa [bit11, hi] using h.2.2.2.2.2.2.2.1
  | 8 => simpa [bit11, hi] using h.2.2.2.2.2.2.2.2.1
  | 9 => simpa [bit11, hi] using h.2.2.2.2.2.2.2.2.2.1
  | 10 => simpa [bit11, hi] using h.2.2.2.2.2.2.2.2.2.2
  | _ + 11 => omega

private theorem packVec_lt (n : Nat) (hn : n ≤ 11) (x : Vec n) : packVec n x < pow2 n := by
  have hb : ∀ (k c : Nat), (if (if h : k < n then x ⟨k, h⟩ else false) = true then c else 0) ≤
      if k < n then c else 0 := by
    intro k c
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte, ↓reduceIte]; cases x ⟨k, hk⟩ <;> simp
    · simp [hk]
  unfold packVec pack11
  have h0 := hb 0 1; have h1 := hb 1 2; have h2 := hb 2 4; have h3 := hb 3 8
  have h4 := hb 4 16; have h5 := hb 5 32; have h6 := hb 6 64; have h7 := hb 7 128
  have h8 := hb 8 256; have h9 := hb 9 512; have h10 := hb 10 1024
  match n with
  | 0 => simp [pow2] at *
  | 1 => simp [pow2] at *; omega
  | 2 => simp [pow2] at *; omega
  | 3 => simp [pow2] at *; omega
  | 4 => simp [pow2] at *; omega
  | 5 => simp [pow2] at *; omega
  | 6 => simp [pow2] at *; omega
  | 7 => simp [pow2] at *; omega
  | 8 => simp [pow2] at *; omega
  | 9 => simp [pow2] at *; omega
  | 10 => simp [pow2] at *; omega
  | 11 => simp [pow2] at *; omega
  | _ + 12 => omega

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
    rw [hcomp, ← List.map_map, ih, hrange_succ]
    rfl

private theorem dotVec_natToVec (n : Nat) (hn : n ≤ 11) (r w : Nat) (hr : r < pow2 n) :
    dotVec n r (natToVec n w) = dot11 r w := by
  have hfalse : ∀ i, n ≤ i → i < 11 → bit11 r i = false := fun i hni _ =>
    bit11_eq_false_of_lt_pow2 n r i hn hr hni
  have hgen : (List.finRange n).foldr (fun i acc => xor (bit11 r i.val && bit11 w i.val) acc) false =
      (List.range n).foldr (fun i acc => xor (bit11 r i && bit11 w i) acc) false := by
    rw [← map_val_finRange n, List.foldr_map]
  unfold dotVec natToVec
  rw [hgen]
  have hsplit : List.range 11 = List.range n ++ (List.range (11 - n)).map (fun j => n + j) := by
    have := @List.range_add n (11 - n)
    rwa [Nat.add_sub_cancel' hn] at this
  have hpad : (List.range n).foldr (fun i acc => xor (bit11 r i && bit11 w i) acc) false =
      (List.range 11).foldr (fun i acc => xor (bit11 r i && bit11 w i) acc) false := by
    rw [hsplit, List.foldr_append]
    have hz : ((List.range (11 - n)).map (fun j => n + j)).foldr
        (fun i acc => xor (bit11 r i && bit11 w i) acc) false = false := by
      rw [List.foldr_map]
      have haux : ∀ m, m ≤ 11 - n →
          (List.range m).foldr (fun j acc => xor (bit11 r (n + j) && bit11 w (n + j)) acc) false = false := by
        intro m hm
        induction m with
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

private theorem dotVec_basisVec (n : Nat) (r : Nat) (j : Fin n) :
    dotVec n r (basisVec n j) = bit11 r j.val := by
  unfold dotVec basisVec
  have haux : ∀ (L : List (Fin n)), L.Nodup → j ∈ L →
      L.foldr (fun i acc => xor (bit11 r i.val && decide (i = j)) acc) false = bit11 r j.val := by
    intro L
    induction L with
    | nil => intro _ hm; cases hm
    | cons a as ih =>
      intro hnd hm
      rw [List.nodup_cons] at hnd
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

private theorem dotVec_xor_right (n : Nat) (r : Nat) (x y : Vec n) :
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

private theorem dotVec_zero_right (n : Nat) (r : Nat) :
    dotVec n r (zeroVec n) = false := by
  unfold dotVec zeroVec
  have haux : ∀ (L : List (Fin n)),
      L.foldr (fun i acc => xor (bit11 r i.val && false) acc) false = false := by
    intro L; induction L with
    | nil => rfl
    | cons _ _ ih => rw [List.foldr_cons, Bool.and_false, Bool.false_xor, ih]
  exact haux (List.finRange n)

private theorem dotVec_xor11_left (n : Nat) (hn : n ≤ 11) (a b : Nat) (x : Vec n) :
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

private theorem dotVec_aff (n : Nat) (w : Nat) : Restriction.Aff (rawInputs n) (dotVec n w) := by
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

private theorem aff_rawInputs_form (n : Nat) (hn : n ≤ 11) {u : Signal (Vec n)}
    (hu : Restriction.Aff (rawInputs n) u) :
    ∃ (w : Nat) (c : Bool), w < pow2 n ∧ u = fun x => xor c (dotVec n w x) := by
  induction hu with
  | konst b =>
    refine ⟨0, b, by rw [pow2_eq]; exact Nat.two_pow_pos n, funext (fun x => ?_)⟩
    have h0 : dotVec n 0 x = false := by
      unfold dotVec
      have haux : ∀ (L : List (Fin n)),
          L.foldr (fun i acc => xor (bit11 0 i.val && x i) acc) false = false := by
        intro L; induction L with
        | nil => rfl
        | cons i is ih =>
          have hb : bit11 0 i.val = false := by
            match i.val with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
            | _ + 11 => rfl
          rw [List.foldr_cons, hb, Bool.false_and, Bool.false_xor, ih]
      exact haux (List.finRange n)
    simp [h0]
  | base f hf =>
    obtain ⟨j, rfl⟩ := hf
    refine ⟨pow2 j.val, false, by rw [pow2_eq, pow2_eq]; exact Nat.pow_lt_pow_right (by omega) j.isLt,
            funext (fun x => ?_)⟩
    simp only [Bool.false_xor, dotVec]
    have haux : ∀ (L : List (Fin n)), L.Nodup → j ∈ L →
        L.foldr (fun i acc => xor (bit11 (pow2 j.val) i.val && x i) acc) false = x j := by
      intro L; induction L with
      | nil => intro _ hm; cases hm
      | cons a as ih =>
        intro hnd hm; rw [List.nodup_cons] at hnd
        rw [List.foldr_cons, bit11_pow2 j.val a.val (by omega) (by omega)]
        by_cases ha : j = a
        · subst ha
          have h0 : ∀ (M : List (Fin n)), j ∉ M →
              M.foldr (fun i acc => xor (bit11 (pow2 j.val) i.val && x i) acc) false = false := by
            intro M; induction M with
            | nil => intro _; rfl
            | cons y ys ihy =>
              intro hny; have hne : j.val ≠ y.val := fun h => hny (Fin.ext h ▸ .head _)
              rw [List.foldr_cons, bit11_pow2 j.val y.val (by omega) (by omega),
                  decide_eq_false_iff_not.mpr hne, Bool.false_and, Bool.false_xor]
              exact ihy (fun h => hny (.tail _ h))
          rw [decide_eq_true rfl, Bool.true_and, h0 as hnd.1, Bool.xor_false]
        · rcases List.mem_cons.mp hm with rfl | hmem
          · exact False.elim (ha rfl)
          · have hne : j.val ≠ a.val := fun h => ha (Fin.ext h)
            rw [decide_eq_false_iff_not.mpr hne, Bool.false_and, Bool.false_xor]
            exact ih hnd.2 hmem
    exact (haux (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j)).symm
  | add _ _ ih1 ih2 =>
    obtain ⟨w1, c1, hw1, rfl⟩ := ih1
    obtain ⟨w2, c2, hw2, rfl⟩ := ih2
    have hlt : xor11 w1 w2 < pow2 n := by
      have h1 : xor11 w1 w2 = packVec n (fun i => xor (bit11 w1 i.val) (bit11 w2 i.val)) := by
        apply eq_of_bit11_eq _ _ (pack11_lt ..) (Nat.lt_of_lt_of_le (packVec_lt n hn _) (by rw [pow2_eq]; exact Nat.pow_le_pow_right (by omega) hn))
        intro i hi
        change bit11 (xor11 w1 w2) i = _
        rw [bit11_xor11 w1 w2 i hi]
        by_cases hin : i < n
        · exact (bit11_packVec n hn (fun j => xor (bit11 w1 j.val) (bit11 w2 j.val)) ⟨i, hin⟩).symm
        · rw [bit11_eq_false_of_lt_pow2 n w1 i hn hw1 (by omega),
              bit11_eq_false_of_lt_pow2 n w2 i hn hw2 (by omega),
              bit11_eq_false_of_lt_pow2 n _ i hn (packVec_lt n hn _) (by omega)]; rfl
      rw [h1]; exact packVec_lt n hn _
    refine ⟨xor11 w1 w2, xor c1 c2, hlt, funext (fun x => ?_)⟩
    simp only [plus, dotVec_xor11_left n hn]
    cases c1 <;> cases c2 <;> cases dotVec n w1 x <;> cases dotVec n w2 x <;> rfl

/-! ### 2. `decodeWithInputs`, `HasPolar4`, and `checkCert4_sound` -/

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

def comb4 {X : Type} (F : Fin 4 → Signal X) (m : Nat) : Signal X :=
  fun x =>
    xor (xor (b0 m && F 0 x) (b1 m && F 1 x))
        (xor (b2 m && F 2 x) (b3 m && F 3 x))

def outFam {X : Type} (F : Fin 4 → Signal X) (gens : List Nat) : Family X :=
  fun f => ∃ g ∈ gens, f = comb4 F g

private theorem comb4_xor4 {X : Type} (F : Fin 4 → Signal X) (a b : Nat) :
    comb4 F (xor4 a b) = plus (comb4 F a) (comb4 F b) := by
  funext x
  have h := bit11_xor4 a b
  simp only [comb4, plus, h.1, h.2.1, h.2.2.1, h.2.2.2]
  cases b0 a <;> cases b0 b <;> cases b1 a <;> cases b1 b <;>
  cases b2 a <;> cases b2 b <;> cases b3 a <;> cases b3 b <;>
  cases F 0 x <;> cases F 1 x <;> cases F 2 x <;> cases F 3 x <;> rfl

private theorem comb4_zero {X : Type} (F : Fin 4 → Signal X) :
    comb4 F 0 = fun _ => false := by
  funext x; simp [comb4, b0, b1, b2, b3]

private theorem aff_comb4_xorMask4 {X : Type} (F : Fin 4 → Signal X)
    (gens : List Nat) (mask : Nat) :
    Restriction.Aff (outFam F gens) (comb4 F (xorMask4 gens mask)) := by
  induction gens generalizing mask with
  | nil => rw [xorMask4, comb4_zero]; exact .konst false
  | cons g gs ih =>
    simp only [xorMask4]
    have hrest : Restriction.Aff (outFam F (g :: gs)) (comb4 F (xorMask4 gs (mask / 2))) :=
      affPull (i := id) (fun f ⟨h, hh, hf⟩ => .base f ⟨h, .tail _ hh, hf⟩) (ih (mask / 2))
    split
    · rw [comb4_xor4]; exact .add (.base _ ⟨g, .head _, rfl⟩) hrest
    · exact hrest

def matEvalAux (n : Nat) (x y : Vec n) : Nat → List Nat → Bool → Bool
  | _, [], acc => acc
  | i, r :: rs, acc =>
    let term := if h : i < n then (x ⟨i, h⟩ && dotVec n r y) else false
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

private theorem hasPolar4_comb {n : Nat} {P : Pol4Data} {F : Fin 4 → Signal (Vec n)}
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

private theorem polEval_symm {n : Nat} {P : Pol4Data} {F : Fin 4 → Signal (Vec n)}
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

private theorem matEval_add_left (n : Nat) (rows : List Nat) (x1 x2 y : Vec n) :
    matEval n rows (xorVec x1 x2) y = xor (matEval n rows x1 y) (matEval n rows x2 y) := by
  unfold matEval
  have haux : ∀ i rs, matEvalAux n (xorVec x1 x2) y i rs false =
      xor (matEvalAux n x1 y i rs false) (matEvalAux n x2 y i rs false) := by
    intro i rs; induction rs generalizing i with
    | nil => rfl
    | cons r rs ih =>
      simp only [matEvalAux, Bool.false_xor]
      rw [matEvalAux_acc n (xorVec x1 x2) y (i + 1) rs,
          matEvalAux_acc n x1 y (i + 1) rs,
          matEvalAux_acc n x2 y (i + 1) rs, ih (i + 1)]
      by_cases hi : i < n
      · simp only [hi, ↓reduceDIte, xorVec]
        cases x1 ⟨i, hi⟩ <;> cases x2 ⟨i, hi⟩ <;> cases dotVec n r y <;>
        cases matEvalAux n x1 y (i + 1) rs false <;> cases matEvalAux n x2 y (i + 1) rs false <;> rfl
      · simp [hi]
  exact haux 0 rows

private theorem matEval_add_right (n : Nat) (rows : List Nat) (x y1 y2 : Vec n) :
    matEval n rows x (xorVec y1 y2) = xor (matEval n rows x y1) (matEval n rows x y2) := by
  unfold matEval
  have haux : ∀ i rs, matEvalAux n x (xorVec y1 y2) i rs false =
      xor (matEvalAux n x y1 i rs false) (matEvalAux n x y2 i rs false) := by
    intro i rs; induction rs generalizing i with
    | nil => rfl
    | cons r rs ih =>
      simp only [matEvalAux, Bool.false_xor]
      rw [matEvalAux_acc n x (xorVec y1 y2) (i + 1) rs,
          matEvalAux_acc n x y1 (i + 1) rs,
          matEvalAux_acc n x y2 (i + 1) rs, ih (i + 1)]
      by_cases hi : i < n
      · simp only [hi, ↓reduceDIte, dotVec_xor_right]
        cases x ⟨i, hi⟩ <;> cases dotVec n r y1 <;> cases dotVec n r y2 <;>
        cases matEvalAux n x y1 (i + 1) rs false <;> cases matEvalAux n x y2 (i + 1) rs false <;> rfl
      · simp [hi]
  exact haux 0 rows

private theorem matEval_zero_left (n : Nat) (rows : List Nat) (y : Vec n) :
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

private theorem matEval_zero_right (n : Nat) (rows : List Nat) (x : Vec n) :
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

private theorem polEval_add_left (n : Nat) (P : Pol4Data) (m : Nat) (x1 x2 y : Vec n) :
    polEval n P m (xorVec x1 x2) y = xor (polEval n P m x1 y) (polEval n P m x2 y) := by
  simp only [polEval, matEval_add_left]
  cases b0 m <;> cases b1 m <;> cases b2 m <;> cases b3 m <;>
  cases matEval n P.p0 x1 y <;> cases matEval n P.p0 x2 y <;>
  cases matEval n P.p1 x1 y <;> cases matEval n P.p1 x2 y <;>
  cases matEval n P.p2 x1 y <;> cases matEval n P.p2 x2 y <;>
  cases matEval n P.p3 x1 y <;> cases matEval n P.p3 x2 y <;> rfl

private theorem polEval_add_right (n : Nat) (P : Pol4Data) (m : Nat) (x y1 y2 : Vec n) :
    polEval n P m x (xorVec y1 y2) = xor (polEval n P m x y1) (polEval n P m x y2) := by
  simp only [polEval, matEval_add_right]
  cases b0 m <;> cases b1 m <;> cases b2 m <;> cases b3 m <;>
  cases matEval n P.p0 x y1 <;> cases matEval n P.p0 x y2 <;>
  cases matEval n P.p1 x y1 <;> cases matEval n P.p1 x y2 <;>
  cases matEval n P.p2 x y1 <;> cases matEval n P.p2 x y2 <;>
  cases matEval n P.p3 x y1 <;> cases matEval n P.p3 x y2 <;> rfl

private theorem polEval_zero_left (n : Nat) (P : Pol4Data) (m : Nat) (y : Vec n) :
    polEval n P m (zeroVec n) y = false := by
  simp [polEval, matEval_zero_left]

private theorem polEval_zero_right (n : Nat) (P : Pol4Data) (m : Nat) (x : Vec n) :
    polEval n P m x (zeroVec n) = false := by
  simp [polEval, matEval_zero_right]

private theorem matEval_eq_dotMatAux (n : Nat) (hn : n ≤ 11) (rows : List Nat) (v w : Nat)
    (hlen : rows.length = n) (hbd : ∀ r ∈ rows, r < pow2 n) :
    matEval n rows (natToVec n v) (natToVec n w) = dotMatAux v w 0 rows false := by
  unfold matEval
  have haux : ∀ i rs acc, i + rs.length = n → (∀ r ∈ rs, r < pow2 n) →
      matEvalAux n (natToVec n v) (natToVec n w) i rs acc = dotMatAux v w i rs acc := by
    intro i rs
    induction rs generalizing i with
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

private theorem matEval_basis_eq_colActAux (n : Nat) (rows : List Nat) (v : Nat) (j : Fin n)
    (hlen : rows.length = n) :
    matEval n rows (natToVec n v) (basisVec n j) = colActAux v j.val 0 rows false := by
  unfold matEval
  have haux : ∀ i rs acc, i + rs.length = n →
      matEvalAux n (natToVec n v) (basisVec n j) i rs acc = colActAux v j.val i rs acc := by
    intro i rs
    induction rs generalizing i with
    | nil => intro _ _; rfl
    | cons r rs ih =>
      intro acc hlen'
      have hi : i < n := by simp at hlen'; omega
      simp only [matEvalAux, colActAux, hi, ↓reduceDIte, natToVec, dotVec_basisVec]
      by_cases hr0 : r = 0
      · subst hr0
        have hb0 : bit11 0 j.val = false := by
          match j.val with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl | _ + 11 => rfl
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

private theorem polEval_eq_dotPol4 (n : Nat) (hn : n ≤ 11) (P : Pol4Data) (m v w : Nat)
    (hlen : P.p0.length = n ∧ P.p1.length = n ∧ P.p2.length = n ∧ P.p3.length = n)
    (hbd : (∀ r ∈ P.p0, r < pow2 n) ∧ (∀ r ∈ P.p1, r < pow2 n) ∧
           (∀ r ∈ P.p2, r < pow2 n) ∧ (∀ r ∈ P.p3, r < pow2 n)) :
    polEval n P m (natToVec n v) (natToVec n w) = dotPol4 P m v w := by
  simp only [polEval, dotPol4,
    matEval_eq_dotMatAux n hn P.p0 v w hlen.1 hbd.1,
    matEval_eq_dotMatAux n hn P.p1 v w hlen.2.1 hbd.2.1,
    matEval_eq_dotMatAux n hn P.p2 v w hlen.2.2.1 hbd.2.2.1,
    matEval_eq_dotMatAux n hn P.p3 v w hlen.2.2.2 hbd.2.2.2]
  cases b0 m <;> cases b1 m <;> cases b2 m <;> cases b3 m <;>
  cases dotMatAux v w 0 P.p0 false <;> cases dotMatAux v w 0 P.p1 false <;>
  cases dotMatAux v w 0 P.p2 false <;> cases dotMatAux v w 0 P.p3 false <;> rfl

private theorem polEval_basis_eq_colPol4 (n : Nat) (P : Pol4Data) (m v : Nat) (j : Fin n)
    (hlen : P.p0.length = n ∧ P.p1.length = n ∧ P.p2.length = n ∧ P.p3.length = n) :
    polEval n P m (natToVec n v) (basisVec n j) = colPol4 P m v j.val := by
  simp only [polEval, colPol4,
    matEval_basis_eq_colActAux n P.p0 v j hlen.1,
    matEval_basis_eq_colActAux n P.p1 v j hlen.2.1,
    matEval_basis_eq_colActAux n P.p2 v j hlen.2.2.1,
    matEval_basis_eq_colActAux n P.p3 v j hlen.2.2.2]
  cases b0 m <;> cases b1 m <;> cases b2 m <;> cases b3 m <;>
  cases colActAux v j.val 0 P.p0 false <;> cases colActAux v j.val 0 P.p1 false <;>
  cases colActAux v j.val 0 P.p2 false <;> cases colActAux v j.val 0 P.p3 false <;> rfl

private theorem vec_eq_fold_basis (n : Nat) (y : Vec n) :
    y = (List.finRange n).foldr (fun j acc => if y j then xorVec (basisVec n j) acc else acc) (zeroVec n) := by
  funext i
  have haux : ∀ (L : List (Fin n)), L.Nodup →
      (L.foldr (fun j acc => if y j then xorVec (basisVec n j) acc else acc) (zeroVec n)) i =
      if i ∈ L then y i else false := by
    intro L; induction L with
    | nil => intro _; simp [zeroVec]
    | cons a as ih =>
      intro hnd; rw [List.nodup_cons] at hnd
      rw [List.foldr_cons]
      by_cases hi : i = a
      · subst hi
        have hnot : i ∉ as := hnd.1
        cases y i
        · simp [ih hnd.2, hnot]
        · simp [xorVec, basisVec, ih hnd.2, hnot]
      · have hmem : (i ∈ a :: as) ↔ (i ∈ as) := by simp [hi]
        cases y a
        · simp [ih hnd.2, hmem]
        · simp [xorVec, basisVec, hi, ih hnd.2, hmem]
  simpa [List.mem_finRange] using (haux (List.finRange n) (List.nodup_finRange n)).symm

private theorem isZeroPol4Aux_sound (n : Nat) (P : Pol4Data) (m v : Nat)
    (hlen : P.p0.length = n ∧ P.p1.length = n ∧ P.p2.length = n ∧ P.p3.length = n)
    (h : isZeroPol4Aux P m v n = true) :
    ∀ y : Vec n, polEval n P m (natToVec n v) y = false := by
  have hcol : ∀ k, k ≤ n → isZeroPol4Aux P m v k = true → ∀ j : Fin n, j.val < k → colPol4 P m v j.val = false := by
    intro k
    induction k with
    | zero => intro _ _ j hj; omega
    | succ k ih =>
      intro hk hchk j hj
      simp only [isZeroPol4Aux, Bool.and_eq_true, Bool.not_eq_true'] at hchk
      by_cases hjk : j.val = k
      · rw [hjk]; exact hchk.1
      · exact ih (by omega) hchk.2 j (by omega)
  have hall : ∀ j : Fin n, polEval n P m (natToVec n v) (basisVec n j) = false := fun j => by
    rw [polEval_basis_eq_colPol4 n P m v j hlen]
    exact hcol n (Nat.le_refl n) h j j.isLt
  intro y
  rw [vec_eq_fold_basis n y]
  have hfold : ∀ (L : List (Fin n)),
      polEval n P m (natToVec n v)
        (L.foldr (fun j acc => if y j then xorVec (basisVec n j) acc else acc) (zeroVec n)) = false := by
    intro L; induction L with
    | nil => exact polEval_zero_right n P m _
    | cons a as ih =>
      rw [List.foldr_cons]
      cases y a
      · exact ih
      · simp only [↓reduceIte, polEval_add_right, hall a, ih]; rfl
  exact hfold (List.finRange n)

private theorem aff_polar_zero (n : Nat) {f : Signal (Vec n)} (hf : Restriction.Aff (rawInputs n) f)
    (x y : Vec n) :
    xor (xor (f (xorVec x y)) (f x)) (xor (f y) (f (zeroVec n))) = false := by
  induction hf with
  | konst c => cases c <;> rfl
  | base g hg =>
    obtain ⟨i, rfl⟩ := hg
    simp only [xorVec, zeroVec]
    cases x i <;> cases y i <;> rfl
  | @add u v _ _ ih1 ih2 =>
    have hxor8 : ∀ a b c d e f g h : Bool,
        xor (xor a b) (xor c d) = false → xor (xor e f) (xor g h) = false →
        xor (xor (xor a e) (xor b f)) (xor (xor c g) (xor d h)) = false := by decide
    exact hxor8 _ _ _ _ _ _ _ _ ih1 ih2

private theorem polNonzero4_sound (n : Nat) (P : Pol4Data) (F : Fin 4 → Signal (Vec n))
    (hpol : HasPolar4 n P F)
    (hlen : P.p0.length = n ∧ P.p1.length = n ∧ P.p2.length = n ∧ P.p3.length = n)
    (m : Nat) (hnz : polNonzero4 n P m = true) :
    ¬ Restriction.Aff (rawInputs n) (comb4 F m) := by
  intro haff
  have hex : ∀ k, k ≤ n → polNonzero4.go n P m k = true →
      ∃ i : Fin n, isZeroPol4Aux P m (pow2 i.val) n = false := by
    intro k
    induction k with
    | zero => intro _ h; cases h
    | succ k ih =>
      intro hk h
      simp only [polNonzero4.go, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h with h1 | h2
      · exact ⟨⟨k, hk⟩, h1⟩
      · exact ih (by omega) h2
  obtain ⟨i, hi⟩ := hex n (Nat.le_refl n) hnz
  have hcol : ∀ k, k ≤ n → isZeroPol4Aux P m (pow2 i.val) k = false →
      ∃ j : Fin n, colPol4 P m (pow2 i.val) j.val = true := by
    intro k
    induction k with
    | zero => intro _ h; cases h
    | succ k ih =>
      intro hk h
      simp only [isZeroPol4Aux, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
      rcases h with h1 | h2
      · exact ⟨⟨k, hk⟩, h1⟩
      · exact ih (by omega) h2
  obtain ⟨j, hj⟩ := hcol n (Nat.le_refl n) hi
  have h1 := polEval_basis_eq_colPol4 n P m (pow2 i.val) j hlen
  rw [hj] at h1
  have h2 := hasPolar4_comb hpol m (natToVec n (pow2 i.val)) (basisVec n j)
  rw [aff_polar_zero n haff, h1] at h2
  cases h2

/-! Linear-combination embedding `Emb (x, w) = x ⊕ ∑ w_i v_i` for `.elim` -/

private def linCombVec (n : Nat) : (vs : List Nat) → Bits vs.length → Vec n
  | [], _ => zeroVec n
  | v :: vs, (b, bs) =>
    if b then xorVec (natToVec n v) (linCombVec n vs bs) else linCombVec n vs bs

private theorem xorVec_assoc {n : Nat} (a b c : Vec n) :
    xorVec (xorVec a b) c = xorVec a (xorVec b c) :=
  funext (fun i => by simp only [xorVec]; cases a i <;> cases b i <;> cases c i <;> rfl)

private theorem xorVec_zero_right {n : Nat} (a : Vec n) : xorVec a (zeroVec n) = a :=
  funext (fun i => by simp [xorVec, zeroVec])

private theorem comb4_shift_annihilated {n : Nat} {P : Pol4Data} {F : Fin 4 → Signal (Vec n)}
    (hpol : HasPolar4 n P F) (h : Nat) (vs : List Nat)
    (hann : ∀ v ∈ vs, ∀ y : Vec n, polEval n P h y (natToVec n v) = false) :
    ∃ c : Bits vs.length, ∀ (x : Vec n) (w : Bits vs.length),
      comb4 F h (xorVec x (linCombVec n vs w)) = xor (comb4 F h x) (dot vs.length c w) := by
  induction vs with
  | nil =>
    refine ⟨(), fun x w => ?_⟩
    simp [linCombVec, xorVec_zero_right, dot]
  | cons v vs ih =>
    obtain ⟨cs, hcs⟩ := ih (fun u hu => hann u (.tail _ hu))
    let c0 : Bool := xor (comb4 F h (natToVec n v)) (comb4 F h (zeroVec n))
    refine ⟨(c0, cs), fun x ⟨b, bs⟩ => ?_⟩
    simp only [List.length_cons, linCombVec, dot]
    cases b with
    | false =>
      have hif : (if false = true then xorVec (natToVec n v) (linCombVec n vs bs) else linCombVec n vs bs) = linCombVec n vs bs := rfl
      rw [hif, Bool.and_false, Bool.false_xor]
      exact hcs x bs
    | true =>
      have h1 := hasPolar4_comb hpol h (xorVec x (linCombVec n vs bs)) (natToVec n v)
      rw [hann v (.head _) _] at h1
      have hstep : comb4 F h (xorVec (xorVec x (linCombVec n vs bs)) (natToVec n v)) =
          xor (comb4 F h (xorVec x (linCombVec n vs bs))) c0 := by
        dsimp only [c0]
        generalize comb4 F h (xorVec (xorVec x (linCombVec n vs bs)) (natToVec n v)) = a at h1 ⊢
        generalize comb4 F h (xorVec x (linCombVec n vs bs)) = b1 at h1 ⊢
        generalize comb4 F h (natToVec n v) = c1 at h1 ⊢
        generalize comb4 F h (zeroVec n) = d1 at h1 ⊢
        cases a <;> cases b1 <;> cases c1 <;> cases d1 <;> simp_all
      have hcomm : xorVec x (xorVec (natToVec n v) (linCombVec n vs bs)) =
          xorVec (xorVec x (linCombVec n vs bs)) (natToVec n v) := by
        funext i; simp only [xorVec]; cases x i <;> cases natToVec n v i <;> cases linCombVec n vs bs i <;> rfl
      have hif : (if true = true then xorVec (natToVec n v) (linCombVec n vs bs) else linCombVec n vs bs) =
          xorVec (natToVec n v) (linCombVec n vs bs) := rfl
      rw [hif, hcomm, hstep, hcs x bs, Bool.and_true]
      cases comb4 F h x <;> cases c0 <;> cases dot vs.length cs bs <;> rfl

private def extraCoeffs {n : Nat} (P : Pol4Data) (F : Fin 4 → Signal (Vec n)) (e : Nat) :
    (vs : List Nat) → Vec n → Bits vs.length
  | [], _ => ()
  | v :: vs, x =>
    (xor (xor (comb4 F e (natToVec n v)) (comb4 F e (zeroVec n)))
         (polEval n P e x (natToVec n v)),
     extraCoeffs P F e vs x)

private theorem comb4_shift_isotropic {n : Nat} {P : Pol4Data} {F : Fin 4 → Signal (Vec n)}
    (hpol : HasPolar4 n P F) (e : Nat) (vs : List Nat)
    (hiso : ∀ v1 ∈ vs, ∀ v2 ∈ vs, polEval n P e (natToVec n v1) (natToVec n v2) = false) :
    ∀ (x : Vec n) (w : Bits vs.length),
      comb4 F e (xorVec x (linCombVec n vs w)) =
      target vs.length (comb4 F e) (extraCoeffs P F e vs) x w := by
  induction vs with
  | nil =>
    intro x w
    simp [linCombVec, xorVec_zero_right, target, dot]
  | cons v vs ih =>
    intro x ⟨b, bs⟩
    have hiso' : ∀ v1 ∈ vs, ∀ v2 ∈ vs, polEval n P e (natToVec n v1) (natToVec n v2) = false :=
      fun v1 h1 v2 h2 => hiso v1 (.tail _ h1) v2 (.tail _ h2)
    have hlin_orth : polEval n P e (linCombVec n vs bs) (natToVec n v) = false := by
      have haux : ∀ (ms : List Nat) (ws : Bits ms.length),
          (∀ u ∈ ms, polEval n P e (natToVec n u) (natToVec n v) = false) →
          polEval n P e (linCombVec n ms ws) (natToVec n v) = false := by
        intro ms
        induction ms with
        | nil => intro _ _; exact polEval_zero_left n P e _
        | cons u us ihu =>
          intro ⟨bu, bus⟩ hu
          simp only [linCombVec]
          cases bu
          · exact ihu bus (fun u' hu' => hu u' (.tail _ hu'))
          · have hif : (if true = true then xorVec (natToVec n u) (linCombVec n us bus) else linCombVec n us bus) =
                xorVec (natToVec n u) (linCombVec n us bus) := rfl
            rw [hif, polEval_add_left, hu u (.head _), ihu bus (fun u' hu' => hu u' (.tail _ hu'))]; rfl
      exact haux vs bs (fun u hu => hiso u (.tail _ hu) v (.head _))
    simp only [List.length_cons, linCombVec, target, dot, extraCoeffs]
    cases b with
    | false =>
      have hif : (if false = true then xorVec (natToVec n v) (linCombVec n vs bs) else linCombVec n vs bs) = linCombVec n vs bs := rfl
      rw [hif, Bool.and_false, Bool.false_xor]
      exact ih hiso' x bs
    | true =>
      have h1 := hasPolar4_comb hpol e (xorVec x (linCombVec n vs bs)) (natToVec n v)
      rw [polEval_add_left, hlin_orth, Bool.xor_false] at h1
      have hstep : comb4 F e (xorVec (xorVec x (linCombVec n vs bs)) (natToVec n v)) =
          xor (comb4 F e (xorVec x (linCombVec n vs bs)))
              (xor (xor (comb4 F e (natToVec n v)) (comb4 F e (zeroVec n))) (polEval n P e x (natToVec n v))) := by
        generalize comb4 F e (xorVec (xorVec x (linCombVec n vs bs)) (natToVec n v)) = a at h1 ⊢
        generalize comb4 F e (xorVec x (linCombVec n vs bs)) = b1 at h1 ⊢
        generalize comb4 F e (natToVec n v) = c1 at h1 ⊢
        generalize comb4 F e (zeroVec n) = d1 at h1 ⊢
        generalize polEval n P e x (natToVec n v) = p1 at h1 ⊢
        cases a <;> cases b1 <;> cases c1 <;> cases d1 <;> cases p1 <;> simp_all
      have hcomm : xorVec x (xorVec (natToVec n v) (linCombVec n vs bs)) =
          xorVec (xorVec x (linCombVec n vs bs)) (natToVec n v) := by
        funext i; simp only [xorVec]; cases x i <;> cases natToVec n v i <;> cases linCombVec n vs bs i <;> rfl
      have hif : (if true = true then xorVec (natToVec n v) (linCombVec n vs bs) else linCombVec n vs bs) =
          xorVec (natToVec n v) (linCombVec n vs bs) := rfl
      rw [hif, hcomm, hstep, ih hiso' x bs]
      simp only [target, Bool.and_true]
      cases comb4 F e x <;>
      cases xor (xor (comb4 F e (natToVec n v)) (comb4 F e (zeroVec n))) (polEval n P e x (natToVec n v)) <;>
      cases dot vs.length (extraCoeffs P F e vs x) bs <;> rfl

private def polBits {n : Nat} (P : Pol4Data) (e : Nat) (x : Vec n) : (ms : List Nat) → Bits ms.length
  | [] => ()
  | v :: ms => (polEval n P e x (natToVec n v), polBits P e x ms)

private theorem dot_extraCoeffs_diff {n : Nat} {P : Pol4Data} {F : Fin 4 → Signal (Vec n)}
    (e : Nat) (vs : List Nat) (x : Vec n) (a : Bits vs.length) :
    xor (dot vs.length (extraCoeffs P F e vs x) a)
        (dot vs.length (extraCoeffs P F e vs (zeroVec n)) a) =
    dot vs.length (polBits P e x vs) a := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rcases a with ⟨b, bs⟩
    change xor (xor ((xor (xor (comb4 F e (natToVec n v)) (comb4 F e (zeroVec n))) (polEval n P e x (natToVec n v))) && b)
                    (dot vs.length (extraCoeffs P F e vs x) bs))
               (xor ((xor (xor (comb4 F e (natToVec n v)) (comb4 F e (zeroVec n))) (polEval n P e (zeroVec n) (natToVec n v))) && b)
                    (dot vs.length (extraCoeffs P F e vs (zeroVec n)) bs)) =
           xor (polEval n P e x (natToVec n v) && b) (dot vs.length (polBits P e x vs) bs)
    rw [polEval_zero_left, Bool.xor_false, ← ih bs]
    generalize xor (comb4 F e (natToVec n v)) (comb4 F e (zeroVec n)) = c0
    generalize polEval n P e x (natToVec n v) = p0
    generalize dot vs.length (extraCoeffs P F e vs x) bs = d1
    generalize dot vs.length (extraCoeffs P F e vs (zeroVec n)) bs = d2
    cases b <;> cases c0 <;> cases p0 <;> cases d1 <;> cases d2 <;> rfl

private theorem checkBiorth_indep {n : Nat} (hn : n ≤ 11) {P : Pol4Data}
    {F : Fin 4 → Signal (Vec n)} (hpol : HasPolar4 n P F)
    (hlen : P.p0.length = n ∧ P.p1.length = n ∧ P.p2.length = n ∧ P.p3.length = n)
    (hbd : (∀ r ∈ P.p0, r < pow2 n) ∧ (∀ r ∈ P.p1, r < pow2 n) ∧
           (∀ r ∈ P.p2, r < pow2 n) ∧ (∀ r ∈ P.p3, r < pow2 n))
    (e : Nat) (vs us : List Nat) (hbio : checkBiorthRow P e us 0 vs = true)
    (heqLen : vs.length = us.length) :
    MultiIndep vs.length [(comb4 F e, extraCoeffs P F e vs)] := by
  have hcol_get : ∀ i v j us', checkBiorthCol P e i v j us' = true →
      ∀ (k : Nat) (hk : k < us'.length), dotPol4 P e v us'[k] = decide (i = j + k) := by
    intro i v j us'
    induction us' generalizing j with
    | nil => intro _ k hk; cases hk
    | cons u ur ih =>
      intro h k hk
      simp only [checkBiorthCol, Bool.and_eq_true, beq_iff_eq] at h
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
    intro i vs'
    induction vs' generalizing i with
    | nil => intro _ a ha; cases ha
    | cons v vr ih =>
      intro h a ha b hb
      simp only [checkBiorthRow, Bool.and_eq_true] at h
      cases a with
      | zero => simpa using hcol_get i v 0 us h.1 b hb
      | succ a =>
        have h1 := ih (i + 1) h.2 a (by simpa using ha) b hb
        have : i + 1 + a = i + (a + 1) := by omega
        simpa [this] using h1
  have hpt : ∀ (a : Nat) (ha : a < vs.length) (b : Nat) (hb : b < us.length),
      polEval n P e (natToVec n us[b]) (natToVec n vs[a]) = decide (a = b) := by
    intro a ha b hb
    rw [polEval_symm hpol, polEval_eq_dotPol4 n hn P e vs[a] us[b] hlen hbd]
    simpa using hrow_get 0 vs hbio a ha b hb
  intro a ha
  have hfind : ∀ (ms : List Nat) (bs : Bits ms.length), bs ≠ zero ms.length →
      ∃ (j : Nat) (hj : j < ms.length),
        ∀ (u : Vec n), (∀ (k : Nat) (hk : k < ms.length), polEval n P e u (natToVec n ms[k]) = decide (k = j)) →
          dot ms.length (polBits P e u ms) bs = true := by
    intro ms
    induction ms with
    | nil => intro bs hbs; cases bs; exact False.elim (hbs rfl)
    | cons v ms ih =>
      intro ⟨b, bs⟩ hbs
      cases b with
      | true =>
        refine ⟨0, by simp, fun u hu => ?_⟩
        have h0 : polEval n P e u (natToVec n v) = true := by
          have := hu 0 (by simp)
          simpa using this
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
          simp only [List.getElem_cons_succ, Nat.succ_ne_zero, decide_false] at this
          exact this
        simp only [List.length_cons, dot, polBits, h0, Bool.true_and, hrest ms bs htail, Bool.xor_false]
      | false =>
        have hbs' : bs ≠ zero ms.length := fun heq => hbs (by simp [zero, heq])
        obtain ⟨j, hj, hfn⟩ := ih bs hbs'
        refine ⟨j + 1, by simp; omega, fun u hu => ?_⟩
        simp only [List.length_cons, dot, polBits, Bool.and_false, Bool.false_xor]
        exact hfn u (fun k hk => by
          have := hu (k + 1) (by simp; omega)
          simp only [List.getElem_cons_succ, Nat.add_right_cancel_iff] at this
          exact this)
  obtain ⟨j, hj, hfn⟩ := hfind vs a ha
  have hjus : j < us.length := by omega
  refine ⟨(comb4 F e, extraCoeffs P F e vs), .head _, zeroVec n, natToVec n (us[j]'hjus), ?_⟩
  have hdiff := dot_extraCoeffs_diff (P := P) (F := F) e vs (natToVec n (us[j]'hjus)) a
  have h1 := hfn (natToVec n (us[j]'hjus)) (fun k hk => hpt k hk j hjus)
  rw [h1] at hdiff
  intro heq
  rw [heq, Bool.xor_self] at hdiff
  cases hdiff

private theorem program_to_pv {D : Type} {k : Nat} {B : Family D} {outs : List (D → Bool)}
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

private theorem pv_to_program {D : Type} {k : Nat} {B : Family D} {outs : List (D → Bool)}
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

private theorem aff_dot_bits {U : Type} {C : Family U} (r : Nat) (c : Bits r) :
    Restriction.Aff (Mixed r C) (fun p : U × Bits r => dot r c p.2) :=
  .base _ ⟨fun _ => false, c, .const false, funext (fun ⟨_, _⟩ => by simp [mix])⟩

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

private theorem aff_linComb_coord {n : Nat} (vs : List Nat) (i : Fin n) :
    Restriction.Aff (Mixed vs.length (rawInputs n))
      (fun p : Vec n × Bits vs.length => linCombVec n vs p.2 i) := by
  have heq : (fun p : Vec n × Bits vs.length => linCombVec n vs p.2 i) =
      (fun p => dot vs.length (linCombMask n i vs) p.2) :=
    funext (fun ⟨_, w⟩ => linCombVec_eq_dot n i vs w)
  rw [heq]; exact aff_dot_bits vs.length (linCombMask n i vs)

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
        intro gs'
        induction gs' with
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
    simp only [hpGens4]
    split
    · have haux : ∀ gs' m, ∀ h ∈ hpGens4Aux g gs' m, Restriction.Aff (outFam F (g :: gs')) (comb4 F h) := by
        intro gs'; induction gs' with
        | nil => intro _ _ hm; cases hm
        | cons g' gr ihr =>
          intro m h hh
          simp only [hpGens4Aux, List.mem_cons] at hh
          rcases hh with rfl | htail
          · split
            · rw [comb4_xor4]; exact .add (.base _ ⟨g', .tail _ (.head _), rfl⟩) (.base _ ⟨g, .head _, rfl⟩)
            · exact .base _ ⟨g', .tail _ (.head _), rfl⟩
          · exact affPull (i := id) (fun f ⟨q, hq, hf⟩ => by
              rcases List.mem_cons.mp hq with rfl | hqr
              · exact .base f ⟨q, .head _, hf⟩
              · exact .base f ⟨q, .tail _ (.tail _ hqr), hf⟩) (ihr (m / 2) h htail)
      exact haux gs (norm / 2)
    · intro h hh
      rcases List.mem_cons.mp hh with rfl | htail
      · exact .base _ ⟨h, .head _, rfl⟩
      · exact affPull (i := id) (fun f ⟨q, hq, hf⟩ => .base f ⟨q, .tail _ hq, hf⟩) (ih (norm / 2) h htail)

private theorem checkCutBranchesAux_get (chk : List Nat → Cert4 → Bool) (bound expected : Nat)
    (gens : List Nat) (start : Nat) (branches : List Cert4)
    (h : checkCutBranchesAux chk bound expected gens start branches = true) :
    ∀ norm, start ≤ norm → norm < expected →
      ∃ br ∈ branches, bound ≤ certBound br + 1 ∧ chk (hpGens4 gens norm) br = true := by
  induction branches generalizing start with
  | nil =>
    simp only [checkCutBranchesAux, beq_iff_eq] at h
    intro norm h1 h2; omega
  | cons br rest ih =>
    simp only [checkCutBranchesAux, Bool.and_eq_true, decide_eq_true_eq] at h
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
    simp only [packBoolList, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

private theorem packBoolList_bit : ∀ (cs : List Bool) (i : Nat) (hi : i < cs.length),
    ((packBoolList cs / 2 ^ i) % 2 == 1) = cs[i]
  | [], _, hi => by cases hi
  | b :: bs, 0, _ => by
    simp only [packBoolList, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]
    cases b <;> simp <;> omega
  | b :: bs, i + 1, hi => by
    simp only [packBoolList, Nat.pow_succ', ← Nat.div_div_eq_div_mul, div2_c2, List.getElem_cons_succ]
    exact packBoolList_bit bs i (by simpa using hi)

/-- **Master Soundness Theorem for 4-Output Polar Certificates (`Cert4`):**
    Any verified `Cert4` tree proves `certBound c ≤ k` for every unrestricted XOR-AND
    circuit `Program k (rawInputs n) (outFam F gens)` whose outputs have polar forms `P`. -/
theorem checkCert4_sound (n : Nat) (hn : n ≤ 11) (P : Pol4Data) (F : Fin 4 → Signal (Vec n))
    (hpol : HasPolar4 n P F)
    (hlen : P.p0.length = n ∧ P.p1.length = n ∧ P.p2.length = n ∧ P.p3.length = n)
    (hbd : (∀ r ∈ P.p0, r < pow2 n) ∧ (∀ r ∈ P.p1, r < pow2 n) ∧
           (∀ r ∈ P.p2, r < pow2 n) ∧ (∀ r ∈ P.p3, r < pow2 n)) :
    ∀ (fuel : Nat) (gens : List Nat) (c : Cert4),
      checkCert4 n P fuel gens c = true →
      ∀ {k : Nat}, Restriction.Program k (rawInputs n) (outFam F gens) →
      certBound c ≤ k := by
  intro fuel
  induction fuel with
  | zero =>
    intro gens c hchk k _
    cases c with
    | zero => exact Nat.zero_le k
    | elim _ _ _ _ _ _ => cases hchk
    | cut _ _ => cases hchk
  | succ fuel ih =>
    intro gens c hchk k p
    cases c with
    | zero => exact Nat.zero_le k
    | elim bound extraMask childMasks vs us child =>
      simp only [checkCert4, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
                 List.all_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hbnd, hlenVU⟩, _hvsLim⟩, _husLim⟩, hAnn⟩, hIso⟩, hBio⟩, hChild⟩
      let extra := xorMask4 gens extraMask
      let hGens := childMasks.map (xorMask4 gens)
      let Emb : Vec n × Bits vs.length → Vec n := fun ⟨x, w⟩ => xorVec x (linCombVec n vs w)
      have hp1 : Restriction.Program k (Mixed vs.length (rawInputs n)) (image Emb (outFam F gens)) :=
        programPull p Emb (C := Mixed vs.length (rawInputs n)) (by
          rintro f ⟨i, rfl⟩
          have hxi : Restriction.Aff (Mixed vs.length (rawInputs n)) (fun q : Vec n × Bits vs.length => q.1 i) :=
            .base _ ⟨fun x => x i, zero vs.length, .signal ⟨i, rfl⟩,
              funext (fun ⟨_, _⟩ => by simp [mix, dot_zero])⟩
          exact Restriction.Aff.add hxi (aff_linComb_coord vs i))
      have hAnnSound : ∀ h ∈ hGens, ∀ v ∈ vs, ∀ y : Vec n, polEval n P h y (natToVec n v) = false := by
        intro h hh v hv y
        rw [polEval_symm hpol]
        exact isZeroPol4Aux_sound n P h v hlen (hAnn h hh v hv) y
      have hIsoSound : ∀ v1 ∈ vs, ∀ v2 ∈ vs, polEval n P extra (natToVec n v1) (natToVec n v2) = false := by
        intro v1 h1 v2 h2
        rw [polEval_eq_dotPol4 n hn P extra v1 v2 hlen hbd]
        exact hIso v1 h1 v2 h2
      let outs : List (Vec n × Bits vs.length → Bool) :=
        (fun q => target vs.length (comb4 F extra) (extraCoeffs P F extra vs) q.1 q.2) ::
        hGens.map (fun h q => comb4 F h q.1)
      have hp2 : Restriction.Program k (Mixed vs.length (rawInputs n)) (fun f => f ∈ outs) := by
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
          have hpull : Restriction.Aff (fun g => Mixed vs.length (rawInputs n) g ∨ image Emb (outFam F gens) g)
              (Restriction.pull Emb (comb4 F (xorMask4 gens cm))) :=
            affPull (i := Emb) (fun g hg => .base _ (Or.inr ⟨g, hg, rfl⟩))
              (aff_comb4_xorMask4 F gens cm)
          have hdot : Restriction.Aff (fun g => Mixed vs.length (rawInputs n) g ∨ image Emb (outFam F gens) g)
              (fun q : Vec n × Bits vs.length => dot vs.length ch q.2) :=
            affPull (i := id) (fun g hg => .base g (Or.inl hg)) (aff_dot_bits vs.length ch)
          have heq : (fun q : Vec n × Bits vs.length => comb4 F (xorMask4 gens cm) q.1) =
              plus (Restriction.pull Emb (comb4 F (xorMask4 gens cm))) (fun q => dot vs.length ch q.2) := by
            funext ⟨x, w⟩
            simp only [plus, Restriction.pull, Emb, hch x w]
            cases comb4 F (xorMask4 gens cm) x <;> cases dot vs.length ch w <;> rfl
          rw [heq]
          exact .add hpull hdot
      have hind := checkBiorth_indep hn hpol hlen hbd extra vs us hBio hlenVU
      obtain ⟨r, sec, hk_eq, pr⟩ := eliminate_multi k vs.length (rawInputs n)
        [(comb4 F extra, extraCoeffs P F extra vs)] hind outs
        (by intro tc htc; simp only [List.mem_cons, List.not_mem_nil, or_false] at htc; rw [htc]; exact .head _)
        (program_to_pv hp2)
      have pr' : Restriction.Program r (rawInputs n) (outFam F hGens) := by
        apply decode (pv_to_program pr)
        rintro f ⟨h, hh, rfl⟩
        exact .base _ (List.mem_map.mpr ⟨fun q => comb4 F h q.1,
          .tail _ (List.mem_map.mpr ⟨h, hh, rfl⟩), rfl⟩)
      have hih := ih hGens child hChild pr'
      change bound ≤ k
      omega
    | cut bound branches =>
      simp only [checkCert4, Bool.and_eq_true, decide_eq_true_eq,
                 Bool.not_eq_true', List.isEmpty_eq_false_iff, List.any_eq_true] at hchk
      rcases hchk with ⟨⟨⟨hb2, hne⟩, ⟨g0, hg0, hnz⟩⟩, hbrs⟩
      cases k with
      | zero =>
        cases p with
        | done dec => exact False.elim (polNonzero4_sound n P F hpol hlen g0 hnz (dec _ ⟨g0, hg0, rfl⟩))
      | succ k' =>
        obtain ⟨C, w, pref, hlast⟩ := lastCut p
        have hex_cs : ∀ (gs : List Nat),
            (∀ f, outFam F gs f → ∃ (c : Bool) (b : Signal (Vec n)), Restriction.Aff C b ∧ f = plus b (scale c w)) →
            ∃ cs : List Bool, ∃ hlen' : cs.length = gs.length,
              ∀ (i : Nat) (hi : i < gs.length),
                ∃ b : Signal (Vec n), Restriction.Aff C b ∧
                  comb4 F gs[i] = plus b (scale (cs[i]'(by omega)) w) := by
          intro gs
          induction gs with
          | nil => intro _; exact ⟨[], rfl, fun _ hi => by cases hi⟩
          | cons g gs ihg =>
            intro hl
            obtain ⟨c0, b0, hb0, heq0⟩ := hl (comb4 F g) ⟨g, .head _, rfl⟩
            obtain ⟨cs', hl', hd'⟩ := ihg (fun f ⟨q, hq, hf⟩ => hl f ⟨q, .tail _ hq, hf⟩)
            refine ⟨c0 :: cs', by simp [hl'], fun i hi => ?_⟩
            cases i with
            | zero => exact ⟨b0, hb0, heq0⟩
            | succ i => exact hd' i (by simpa using hi)
        obtain ⟨cs, hcsLen, hcsDec⟩ := hex_cs gens hlast
        let norm := packBoolList cs
        have hnormLt : norm < pow2 gens.length := by
          rw [pow2_eq, ← hcsLen]; exact packBoolList_lt cs
        by_cases hnorm0 : norm = 0
        · have hposG : 1 < pow2 gens.length := by
            rw [pow2_eq]
            cases gens with
            | nil => exact False.elim (hne rfl)
            | cons _ gs =>
              have := Nat.two_pow_pos gs.length
              rw [List.length_cons, Nat.pow_succ]; omega
          obtain ⟨br, _, hbrBnd, hbrChk⟩ := checkCutBranchesAux_get _ bound (pow2 gens.length) gens 1 branches hbrs 1 (Nat.le_refl 1) hposG
          have hallC : ∀ g ∈ gens, Restriction.Aff C (comb4 F g) := by
            intro g hg
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
            obtain ⟨b, hb, heq⟩ := hcsDec i hi
            have hci : cs[i]'(by omega) = false := by
              have hbit := packBoolList_bit cs i (by omega)
              rw [show packBoolList cs = 0 from hnorm0, Nat.zero_div] at hbit
              simpa using hbit.symm
            rw [heq, hci]
            have htriv : plus b (scale false w) = b := funext (fun x => by simp [plus, scale])
            rw [htriv]; exact hb
          have hp' : Restriction.Program k' (rawInputs n) (outFam F (hpGens4 gens 1)) := by
            apply decode pref
            rintro f ⟨h, hh, rfl⟩
            exact affPull (i := id) (fun q ⟨g, hg, hq⟩ => hq ▸ hallC g hg) (hpGens4_in_span F gens 1 h hh)
          have hih := ih (hpGens4 gens 1) br hbrChk hp'
          change bound ≤ k' + 1
          omega
        · obtain ⟨br, _, hbrBnd, hbrChk⟩ := checkCutBranchesAux_get _ bound (pow2 gens.length) gens 1 branches hbrs norm (by omega) hnormLt
          have hp' : Restriction.Program k' (rawInputs n) (outFam F (hpGens4 gens norm)) := by
            apply decode pref
            rintro f ⟨h, hh, rfl⟩
            exact hpGens4_in_prefix F gens cs hcsLen hcsDec norm
              (fun i hi => packBoolList_bit cs i (by omega)) (by omega) h hh
          have hih := ih (hpGens4 gens norm) br hbrChk hp'
          change bound ≤ k' + 1
          omega

/-! ### 3. Affine Hyperplane Restriction (`checkRestrictPol_sound`) -/

def idxSkip (p b : Nat) : Nat := if b < p then b else b + 1

def restrictEmb (n w : Nat) (c : Bool) (y : Vec (n - 1)) : Vec n := fun i =>
  let p := ctz11 w
  if hlt : i.val < p ∧ i.val < n - 1 then y ⟨i.val, hlt.2⟩
  else if hgt : p < i.val ∧ i.val - 1 < n - 1 then y ⟨i.val - 1, hgt.2⟩
  else xor c ((List.finRange (n - 1)).foldr
    (fun b acc => xor (bit11 w (idxSkip p b.val) && y b) acc) false)

private theorem restrictEmb_shift (n w : Nat) (hp : ctz11 w < n) (c : Bool) (y : Vec (n - 1)) :
    restrictEmb n w c y =
    xorVec (restrictEmb n w false y)
      (fun i => if i.val = ctz11 w then c else false) := by
  funext i
  unfold restrictEmb xorVec
  by_cases hlt : i.val < ctz11 w
  · have h1 : i.val < ctz11 w ∧ i.val < n - 1 := ⟨hlt, by omega⟩
    have hne : i.val ≠ ctz11 w := by omega
    simp [h1, hne]
  · by_cases hgt : ctz11 w < i.val
    · have h1 : ¬ (i.val < ctz11 w ∧ i.val < n - 1) := fun h => hlt h.1
      have h2 : ctz11 w < i.val ∧ i.val - 1 < n - 1 := ⟨hgt, by omega⟩
      have hne : i.val ≠ ctz11 w := by omega
      simp [h1, h2, hne]
    · have heq : i.val = ctz11 w := by omega
      simp [heq, Bool.xor_comm]

private theorem restrictEmb_linear (n w : Nat) (y1 y2 : Vec (n - 1)) :
    restrictEmb n w false (xorVec y1 y2) =
    xorVec (restrictEmb n w false y1) (restrictEmb n w false y2) := by
  funext i
  unfold restrictEmb xorVec
  by_cases h1 : i.val < ctz11 w ∧ i.val < n - 1
  · simp [h1]
  · by_cases h2 : ctz11 w < i.val ∧ i.val - 1 < n - 1
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceDIte, Bool.false_xor]
      have haux : ∀ (L : List (Fin (n - 1))),
          L.foldr (fun b acc => xor (bit11 w (idxSkip (ctz11 w) b.val) && xor (y1 b) (y2 b)) acc) false =
          xor (L.foldr (fun b acc => xor (bit11 w (idxSkip (ctz11 w) b.val) && y1 b) acc) false)
              (L.foldr (fun b acc => xor (bit11 w (idxSkip (ctz11 w) b.val) && y2 b) acc) false) := by
        intro L; induction L with
        | nil => rfl
        | cons a as ih =>
          rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, ih]
          generalize as.foldr (fun b acc => xor (bit11 w (idxSkip (ctz11 w) b.val) && y1 b) acc) false = r1
          generalize as.foldr (fun b acc => xor (bit11 w (idxSkip (ctz11 w) b.val) && y2 b) acc) false = r2
          cases bit11 w (idxSkip (ctz11 w) a.val) <;> cases y1 a <;> cases y2 a <;> cases r1 <;> cases r2 <;> rfl
      exact haux (List.finRange (n - 1))

private theorem restrictEmb_zero (n w : Nat) :
    restrictEmb n w false (zeroVec (n - 1)) = zeroVec n := by
  funext i
  unfold restrictEmb zeroVec
  by_cases h1 : i.val < ctz11 w ∧ i.val < n - 1
  · simp [h1]
  · by_cases h2 : ctz11 w < i.val ∧ i.val - 1 < n - 1
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceDIte, Bool.false_xor]
      have haux : ∀ (L : List (Fin (n - 1))),
          L.foldr (fun b acc => xor (bit11 w (idxSkip (ctz11 w) b.val) && false) acc) false = false := by
        intro L; induction L with | nil => rfl | cons _ _ ih => rw [List.foldr_cons, Bool.and_false, Bool.false_xor, ih]
      exact haux (List.finRange (n - 1))

private theorem restrictEmb_aff (n w : Nat) (c : Bool) (i : Fin n) :
    Restriction.Aff (rawInputs (n - 1)) (fun y => restrictEmb n w c y i) := by
  unfold restrictEmb
  by_cases h1 : i.val < ctz11 w ∧ i.val < n - 1
  · simp only [h1]; exact .base _ ⟨⟨i.val, h1.2⟩, rfl⟩
  · by_cases h2 : ctz11 w < i.val ∧ i.val - 1 < n - 1
    · simp only [h1, h2, ↓reduceDIte]; exact .base _ ⟨⟨i.val - 1, h2.2⟩, rfl⟩
    · simp only [h1, h2, ↓reduceDIte]
      have hfold : ∀ (L : List (Fin (n - 1))),
          Restriction.Aff (rawInputs (n - 1))
            (fun y => L.foldr (fun b acc => xor (bit11 w (idxSkip (ctz11 w) b.val) && y b) acc) false) := by
        intro L; induction L with
        | nil => exact .konst false
        | cons b bs ih =>
          cases hb : bit11 w (idxSkip (ctz11 w) b.val)
          · simpa [List.foldr_cons, hb] using ih
          · have hadd : Restriction.Aff (rawInputs (n - 1)) (plus (fun y : Vec (n - 1) => y b)
                (fun y : Vec (n - 1) => bs.foldr (fun b acc => xor (bit11 w (idxSkip (ctz11 w) b.val) && y b) acc) false)) :=
              Restriction.Aff.add (.base _ ⟨b, rfl⟩) ih
            have heq : (fun y : Vec (n - 1) => (b :: bs).foldr (fun b acc => xor (bit11 w (idxSkip (ctz11 w) b.val) && y b) acc) false) =
                plus (fun y : Vec (n - 1) => y b) (fun y : Vec (n - 1) => bs.foldr (fun b acc => xor (bit11 w (idxSkip (ctz11 w) b.val) && y b) acc) false) :=
              funext (fun y => by simp only [List.foldr_cons, hb, Bool.true_and, plus])
            rwa [heq]
      exact Restriction.Aff.add (.konst c) (hfold (List.finRange (n - 1)))

private theorem dotVec_restrictEmb (n w : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n)
    (c : Bool) (y : Vec (n - 1)) :
    dotVec n w (restrictEmb n w c y) = c := by
  obtain ⟨hpLt, hpBit⟩ := bit11_ctz11 n w hn h0 hw
  let p := ctz11 w
  have hn1 : n ≥ 1 := by omega
  have hsum : ∀ (x : Vec n),
      dotVec n w x = xor (bit11 w p && x ⟨p, hpLt⟩)
        ((List.finRange (n - 1)).foldr (fun b acc => xor (bit11 w (idxSkip p b.val) && x ⟨idxSkip p b.val, by unfold idxSkip; split <;> omega⟩) acc) false) := by
    intro x
    let f : Fin n → Bool := fun i => bit11 w i.val && x i
    have hfold_xor : ∀ (L : List Nat) (g : Nat → Bool) (z : Bool),
        L.foldr (fun a acc => xor (g a) acc) z = xor (L.foldr (fun a acc => xor (g a) acc) false) z := by
      intro L g z; induction L with
      | nil => simp
      | cons a as iha =>
        rw [List.foldr_cons, List.foldr_cons, iha]
        cases g a <;> cases as.foldr (fun a acc => xor (g a) acc) false <;> cases z <;> rfl
    have hsplit : ∀ (m : Nat) (hm : m ≤ n),
        (List.range m).foldr (fun i acc => xor (if h : i < n then f ⟨i, h⟩ else false) acc) false =
        xor (if p < m then f ⟨p, hpLt⟩ else false)
            ((List.range (if p < m then m - 1 else m)).foldr
              (fun b acc => xor (if h : idxSkip p b < n then f ⟨idxSkip p b, h⟩ else false) acc) false) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        rw [List.range_succ, List.foldr_append]
        simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]
        by_cases hpm : p < m
        · have hpm1 : p < m + 1 := by omega
          have hidx : idxSkip p (m - 1) = m := by unfold idxSkip; split <;> omega
          have hsub : (if p < m + 1 then m + 1 - 1 else m + 1) = (m - 1) + 1 := by simp [hpm1]; omega
          rw [hsub, List.range_succ, List.foldr_append]
          simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false, hpm1, ↓reduceIte]
          have hfeq : (if h : idxSkip p (m - 1) < n then f ⟨idxSkip p (m - 1), h⟩ else false) =
              (if h : m < n then f ⟨m, h⟩ else false) := by simp [hidx]
          rw [hfeq]
          have ih := ihm (by omega)
          simp only [hpm, ↓reduceIte] at ih
          rw [hfold_xor (List.range m), hfold_xor (List.range (m - 1)), ih]
          cases f ⟨p, hpLt⟩ <;> cases (if h : m < n then f ⟨m, h⟩ else false) <;>
          cases (List.range (m - 1)).foldr (fun b acc => xor (if h : idxSkip p b < n then f ⟨idxSkip p b, h⟩ else false) acc) false <;> rfl
        · by_cases hpe : p = m
          · have hlt1 : p < m + 1 := by omega
            have hlt0 : ¬ p < m := hpm
            have ih := ihm (by omega)
            simp only [hlt0, ↓reduceIte, Bool.false_xor] at ih
            have hsub : (if p < m + 1 then m + 1 - 1 else m + 1) = m := by simp [hlt1]
            rw [hfold_xor (List.range m), ih, hsub]
            simp only [hlt1, ↓reduceIte, show m < n from by omega, ↓reduceDIte]
            have hfm : f ⟨m, by omega⟩ = f ⟨p, hpLt⟩ := by congr 1; exact Fin.ext hpe.symm
            rw [hfm]
            exact Bool.xor_comm _ _
          · have hlt1 : ¬ p < m + 1 := by omega
            have hlt0 : ¬ p < m := hpm
            have hidx : idxSkip p m = m := by unfold idxSkip; split <;> omega
            have ih := ihm (by omega)
            simp only [hlt0, ↓reduceIte, Bool.false_xor] at ih
            simp only [hlt1, ↓reduceIte, Bool.false_xor]
            rw [List.range_succ, List.foldr_append]
            simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]
            have hfeq : (if h : idxSkip p m < n then f ⟨idxSkip p m, h⟩ else false) =
                (if h : m < n then f ⟨m, h⟩ else false) := by simp [hidx]
            rw [hfeq,
                hfold_xor (List.range m) (fun i => if h : i < n then f ⟨i, h⟩ else false),
                hfold_xor (List.range m) (fun b => if h : idxSkip p b < n then f ⟨idxSkip p b, h⟩ else false),
                ih]
    have hsp := hsplit n (Nat.le_refl n)
    have hpn : p < n := hpLt
    simp only [hpn, ↓reduceIte] at hsp
    have h1 : dotVec n w x = (List.range n).foldr (fun i acc => xor (if h : i < n then f ⟨i, h⟩ else false) acc) false := by
      unfold dotVec
      rw [← map_val_finRange n, List.foldr_map]
      have haux : ∀ (L : List (Fin n)),
          L.foldr (fun i acc => xor (f i) acc) false =
          L.foldr (fun i acc => xor (if h : i.val < n then f ⟨i.val, h⟩ else false) acc) false := by
        intro L; induction L with
        | nil => rfl
        | cons a as ih => simp only [List.foldr_cons, a.isLt, ↓reduceDIte, ih]
      exact haux (List.finRange n)
    have h2 : (List.finRange (n - 1)).foldr (fun b acc => xor (f ⟨idxSkip p b.val, by unfold idxSkip; split <;> omega⟩) acc) false =
        (List.range (n - 1)).foldr (fun b acc => xor (if h : idxSkip p b < n then f ⟨idxSkip p b, h⟩ else false) acc) false := by
      rw [← map_val_finRange (n - 1), List.foldr_map]
      have haux : ∀ (L : List (Fin (n - 1))),
          L.foldr (fun b acc => xor (f ⟨idxSkip p b.val, by unfold idxSkip; split <;> omega⟩) acc) false =
          L.foldr (fun b acc => xor (if h : idxSkip p b.val < n then f ⟨idxSkip p b.val, h⟩ else false) acc) false := by
        intro L; induction L with
        | nil => rfl
        | cons a as ih =>
          have hlt : idxSkip p a.val < n := by unfold idxSkip; split <;> omega
          simp only [List.foldr_cons, hlt, ↓reduceDIte, ih]
      exact haux (List.finRange (n - 1))
    rw [h1, hsp, ← h2]
  rw [hsum (restrictEmb n w c y)]
  have hx_p : restrictEmb n w c y ⟨p, hpLt⟩ =
      xor c ((List.finRange (n - 1)).foldr (fun b acc => xor (bit11 w (idxSkip p b.val) && y b) acc) false) := by
    unfold restrictEmb
    have h1 : ¬ (p < p ∧ p < n - 1) := fun h => Nat.lt_irrefl p h.1
    have h2 : ¬ (p < p ∧ p - 1 < n - 1) := fun h => Nat.lt_irrefl p h.1
    simp only [p, h1, h2, ↓reduceDIte]
  have hx_b : ∀ b : Fin (n - 1),
      restrictEmb n w c y ⟨idxSkip p b.val, by unfold idxSkip; split <;> omega⟩ = y b := by
    intro b; unfold restrictEmb idxSkip
    by_cases hlt : b.val < p
    · have h1 : b.val < p ∧ b.val < n - 1 := ⟨hlt, b.isLt⟩
      simp [p, hlt, h1]
    · have h1 : ¬ (b.val + 1 < p ∧ b.val + 1 < n - 1) := by omega
      have h2 : p < b.val + 1 ∧ b.val + 1 - 1 < n - 1 := ⟨by omega, by omega⟩
      simp [p, hlt, h1, h2]
  have hfold_eq : (List.finRange (n - 1)).foldr
      (fun b acc => xor (bit11 w (idxSkip p b.val) &&
        restrictEmb n w c y ⟨idxSkip p b.val, by unfold idxSkip; split <;> omega⟩) acc) false =
      (List.finRange (n - 1)).foldr (fun b acc => xor (bit11 w (idxSkip p b.val) && y b) acc) false := by
    have haux : ∀ (L : List (Fin (n - 1))),
        L.foldr (fun b acc => xor (bit11 w (idxSkip p b.val) &&
          restrictEmb n w c y ⟨idxSkip p b.val, by unfold idxSkip; split <;> omega⟩) acc) false =
        L.foldr (fun b acc => xor (bit11 w (idxSkip p b.val) && y b) acc) false := by
      intro L; induction L with | nil => rfl | cons b bs ih => rw [List.foldr_cons, List.foldr_cons, hx_b b, ih]
    exact haux (List.finRange (n - 1))
  rw [hx_p, hpBit, Bool.true_and, hfold_eq]
  generalize (List.finRange (n - 1)).foldr (fun b acc => xor (bit11 w (idxSkip p b.val) && y b) acc) false = s
  cases c <;> cases s <;> rfl

private theorem restrictEmb_basis (n w : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n)
    (b : Fin (n - 1)) :
    restrictEmb n w false (basisVec (n - 1) b) =
    if bit11 w (idxSkip (ctz11 w) b.val) then
      xorVec (basisVec n ⟨idxSkip (ctz11 w) b.val, by have := (bit11_ctz11 n w hn h0 hw).1; unfold idxSkip; split <;> omega⟩)
             (basisVec n ⟨ctz11 w, (bit11_ctz11 n w hn h0 hw).1⟩)
    else
      basisVec n ⟨idxSkip (ctz11 w) b.val, by have := (bit11_ctz11 n w hn h0 hw).1; unfold idxSkip; split <;> omega⟩ := by
  have hpLt := (bit11_ctz11 n w hn h0 hw).1
  let p := ctz11 w
  have hfold : (List.finRange (n - 1)).foldr
      (fun j acc => xor (bit11 w (idxSkip p j.val) && basisVec (n - 1) b j) acc) false =
      bit11 w (idxSkip p b.val) := by
    have haux : ∀ (L : List (Fin (n - 1))), L.Nodup → b ∈ L →
        L.foldr (fun j acc => xor (bit11 w (idxSkip p j.val) && decide (j = b)) acc) false =
        bit11 w (idxSkip p b.val) := by
      intro L; induction L with
      | nil => intro _ hm; cases hm
      | cons a as ih =>
        intro hnd hm; rw [List.nodup_cons] at hnd
        by_cases ha : a = b
        · subst ha
          have hzero : ∀ (M : List (Fin (n - 1))), a ∉ M →
              M.foldr (fun j acc => xor (bit11 w (idxSkip p j.val) && decide (j = a)) acc) false = false := by
            intro M; induction M with
            | nil => intro _; rfl
            | cons y ys ihy =>
              intro hny; have hne : y ≠ a := fun h => hny (h ▸ .head _)
              rw [List.foldr_cons, decide_eq_false_iff_not.mpr hne, Bool.and_false, Bool.false_xor]
              exact ihy (fun h => hny (.tail _ h))
          rw [List.foldr_cons, decide_eq_true rfl, Bool.and_true, hzero as hnd.1, Bool.xor_false]
        · rcases List.mem_cons.mp hm with rfl | hmem
          · exact False.elim (ha rfl)
          · rw [List.foldr_cons, decide_eq_false_iff_not.mpr ha, Bool.and_false, Bool.false_xor]
            exact ih hnd.2 hmem
    exact haux (List.finRange (n - 1)) (List.nodup_finRange (n - 1)) (List.mem_finRange b)
  funext i
  unfold restrictEmb
  by_cases hlt : i.val < p
  · have h1 : i.val < ctz11 w ∧ i.val < n - 1 := ⟨hlt, by omega⟩
    rw [dite_eq_left_of_eq_true (eq_true h1)]
    have hne : i.val ≠ ctz11 w := by omega
    have hmatch : decide (i.val = idxSkip (ctz11 w) b.val) = decide (i.val = b.val) := by
      unfold idxSkip; by_cases hbp : b.val < ctz11 w <;> by_cases heq : i.val = b.val <;> simp [hbp, heq] <;> omega
    by_cases hb : bit11 w (idxSkip (ctz11 w) b.val) = true
    · simp only [hb, ↓reduceIte, xorVec, basisVec, Fin.ext_iff, hne, hmatch, decide_false, Bool.xor_false]
    · have hbf : bit11 w (idxSkip (ctz11 w) b.val) = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, basisVec, Fin.ext_iff, hmatch]
  · by_cases hgt : p < i.val
    · have h1 : ¬ (i.val < ctz11 w ∧ i.val < n - 1) := fun h => hlt h.1
      have h2 : ctz11 w < i.val ∧ i.val - 1 < n - 1 := ⟨hgt, by omega⟩
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
      have hne : i.val ≠ ctz11 w := by omega
      have hmatch : decide (i.val = idxSkip (ctz11 w) b.val) = decide (i.val - 1 = b.val) := by
        unfold idxSkip; by_cases hbp : b.val < ctz11 w <;> by_cases heq : i.val - 1 = b.val <;> simp [hbp, heq] <;> omega
      by_cases hb : bit11 w (idxSkip (ctz11 w) b.val) = true
      · simp only [hb, ↓reduceIte, xorVec, basisVec, Fin.ext_iff, hne, hmatch, decide_false, Bool.xor_false]
      · have hbf : bit11 w (idxSkip (ctz11 w) b.val) = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, basisVec, Fin.ext_iff, hmatch]
    · have h1 : ¬ (i.val < ctz11 w ∧ i.val < n - 1) := fun h => hlt h.1
      have h2 : ¬ (ctz11 w < i.val ∧ i.val - 1 < n - 1) := fun h => hgt h.1
      have hip : i.val = ctz11 w := by omega
      simp only [h1, h2, ↓reduceDIte, Bool.false_xor]
      rw [show (List.finRange (n - 1)).foldr (fun j acc => xor (bit11 w (idxSkip (ctz11 w) j.val) && basisVec (n - 1) b j) acc) false =
          bit11 w (idxSkip (ctz11 w) b.val) from hfold]
      have hne : ctz11 w ≠ idxSkip (ctz11 w) b.val := by unfold idxSkip; split <;> omega
      by_cases hb : bit11 w (idxSkip (ctz11 w) b.val) = true
      · simp only [hb, ↓reduceIte, xorVec, basisVec, Fin.ext_iff, hip, hne, decide_false, decide_true, Bool.false_xor]
      · have hbf : bit11 w (idxSkip (ctz11 w) b.val) = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, basisVec, Fin.ext_iff, hip, hne, decide_false]

private theorem matEval_basis (n : Nat) (rows : List Nat) (hlen : rows.length = n)
    (i j : Fin n) :
    matEval n rows (basisVec n i) (basisVec n j) = bit11 (getRow i.val rows) j.val := by
  unfold matEval
  have haux : ∀ k rs acc, k + rs.length = n →
      matEvalAux n (basisVec n i) (basisVec n j) k rs acc =
      if k ≤ i.val then xor acc (bit11 (getRow (i.val - k) rs) j.val) else acc := by
    intro k rs
    induction rs generalizing k with
    | nil =>
      intro acc hlen'
      have hnot : ¬ k ≤ i.val := by simp at hlen'; have := i.isLt; omega
      simp [matEvalAux, hnot]
    | cons r rs ih =>
      intro acc hlen'
      have hk : k < n := by simp at hlen'; omega
      simp only [matEvalAux, hk, ↓reduceDIte, dotVec_basisVec]
      rw [ih (k + 1) _ (by simp at hlen'; omega)]
      by_cases heq : k = i.val
      · have hnot : ¬ k + 1 ≤ i.val := by omega
        have hle : k ≤ i.val := by omega
        have hbi : basisVec n i ⟨k, hk⟩ = true := by simp [basisVec, heq]
        rw [hbi, Bool.true_and, ite_eq_right_of_eq_false _ _ (eq_false hnot), ite_eq_left_of_eq_true _ _ (eq_true hle), heq, Nat.sub_self]
        rfl
      · have hbi : basisVec n i ⟨k, hk⟩ = false := by simp [basisVec, Fin.ext_iff, heq]
        simp only [hbi, Bool.false_and, Bool.xor_false]
        by_cases hlt : k ≤ i.val
        · have hlt1 : k + 1 ≤ i.val := by omega
          have hsub : i.val - k = (i.val - (k + 1)) + 1 := by omega
          simp [hlt, hlt1, hsub, getRow]
        · have hlt1 : ¬ k + 1 ≤ i.val := by omega
          simp [hlt, hlt1]
  simpa using haux 0 rows false (by omega)

private theorem checkRowEqAux_sound (w p r rowP exp : Nat) (useP rp : Bool) :
    ∀ (i b rem : Nat),
      checkRowEqAux w p r rowP exp useP rp i b rem = true →
      (p < i ∨ i + rem > p) →
      ∀ (j : Nat), j < rem → i + j ≠ p →
        let col := if i + j < p then b + j else if p < i then b + j else b + j - 1
        bit11 exp col = xor (if useP then xor (bit11 r (i + j)) (bit11 rowP (i + j)) else bit11 r (i + j))
                            (bit11 w (i + j) && rp) := by
  intro i b rem
  induction rem generalizing i b with
  | zero => intro _ _ j hj; cases hj
  | succ rem ih =>
    intro hchk hbound j hj hne
    simp only [checkRowEqAux] at hchk
    by_cases hip : i = p
    · subst hip
      simp only [beq_self_eq_true, ↓reduceIte] at hchk
      cases j with
      | zero => exact False.elim (hne (by omega))
      | succ j' =>
        have h1 := ih (i + 1) b hchk (Or.inl (by omega)) j' (by omega) (by omega)
        have hcol1 : (if i + 1 + j' < i then b + j' else if i < i + 1 then b + j' else b + j' - 1) =
            (if i + (j' + 1) < i then b + (j' + 1) else if i < i then b + (j' + 1) else b + (j' + 1) - 1) := by
          have ha : ¬ i + 1 + j' < i := by omega
          have hb : i < i + 1 := by omega
          have hc : ¬ i + (j' + 1) < i := by omega
          have hd : ¬ i < i := by omega
          simp [ha, hb, hc, hd]
        have heq1 : i + 1 + j' = i + (j' + 1) := by omega
        dsimp only at h1 ⊢
        rwa [hcol1, heq1] at h1
    · simp only [beq_false_of_ne hip, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
      cases j with
      | zero =>
        have hcol0 : (if i + 0 < p then b + 0 else if p < i then b + 0 else b + 0 - 1) = b := by
          by_cases hlt : i < p
          · simp [hlt]
          · have hgt : p < i := by omega
            simp [hlt, hgt]
        dsimp only
        rw [hcol0, Nat.add_zero]
        exact hchk.1
      | succ j' =>
        have h1 := ih (i + 1) (b + 1) hchk.2 (by omega) j' (by omega) (by omega)
        have hcol1 : (if i + 1 + j' < p then b + 1 + j' else if p < i + 1 then b + 1 + j' else b + 1 + j' - 1) =
            (if i + (j' + 1) < p then b + (j' + 1) else if p < i then b + (j' + 1) else b + (j' + 1) - 1) := by
          by_cases hlt1 : i < p
          · have hgt1 : ¬ p < i := by omega
            have hgt2 : ¬ p < i + 1 := by omega
            by_cases hlt2 : i + 1 + j' < p
            · have hlt3 : i + (j' + 1) < p := by omega
              simp only [hlt2, hlt3, ↓reduceIte]; omega
            · have hlt3 : ¬ i + (j' + 1) < p := by omega
              simp only [hlt2, hlt3, hgt1, hgt2, ↓reduceIte]; omega
          · have hgt1 : p < i := by omega
            have hgt2 : p < i + 1 := by omega
            have hlt2 : ¬ i + 1 + j' < p := by omega
            have hlt3 : ¬ i + (j' + 1) < p := by omega
            simp only [hlt2, hlt3, hgt1, hgt2, ↓reduceIte]; omega
        have heq1 : i + 1 + j' = i + (j' + 1) := by omega
        dsimp only at h1 ⊢
        rwa [hcol1, heq1] at h1

private theorem checkRowsEq_sound (n w p rowP : Nat) (hp : p < n) :
    ∀ (i : Nat) (rs qs : List Nat),
      i + rs.length = n →
      checkRowsEq n w p rowP i rs qs = true →
      qs.length = (if i ≤ p then rs.length - 1 else rs.length) ∧
      (∀ q ∈ qs, q < pow2 (n - 1)) ∧
      (∀ (a : Nat) (ha : a < qs.length) (b : Fin (n - 1)),
          bit11 qs[a] b.val =
          let rowIdx := if i ≤ p then (if a < p - i then a else a + 1) else a
          let r := getRow rowIdx rs
          let origI := i + rowIdx
          let useP := bit11 w origI
          let rp := if useP then xor (bit11 r p) (bit11 rowP p) else bit11 r p
          let origJ := idxSkip p b.val
          xor (if useP then xor (bit11 r origJ) (bit11 rowP origJ) else bit11 r origJ)
              (bit11 w origJ && rp)) := by
  intro i rs
  induction rs generalizing i with
  | nil =>
    intro qs hlen hchk
    cases qs with
    | nil =>
      have hnot : ¬ i ≤ p := by simp at hlen; omega
      exact ⟨by simp [hnot], (fun _ hm => by cases hm), (fun _ ha _ => by simp at ha)⟩
    | cons _ _ => cases hchk
  | cons r rs ih =>
    intro qs hlen hchk
    simp only [checkRowsEq] at hchk
    by_cases hip : i = p
    · subst hip
      simp only [beq_self_eq_true, ↓reduceIte] at hchk
      obtain ⟨hl', hbd', hpt'⟩ := ih (i + 1) qs (by simp at hlen; omega) hchk
      refine ⟨by simpa [show ¬ i + 1 ≤ i from by omega] using hl', hbd', fun a ha b => ?_⟩
      have h1 := hpt' a ha b
      simp only [show ¬ i + 1 ≤ i from by omega, ↓reduceIte, show i ≤ i from Nat.le_refl i,
                 Nat.sub_self, show ¬ a < 0 from by omega] at h1 ⊢
      have heq1 : i + 1 + a = i + (a + 1) := by omega
      simpa [getRow, heq1] using h1
    · simp only [beq_false_of_ne hip, Bool.false_eq_true, ↓reduceIte] at hchk
      cases qs with
      | nil => cases hchk
      | cons q qs' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        obtain ⟨hl', hbd', hpt'⟩ := ih (i + 1) qs' (by simp at hlen; omega) hchk.2
        have hlen_res : (q :: qs').length = if i ≤ p then (r :: rs).length - 1 else (r :: rs).length := by
          simp only [List.length_cons] at hl' ⊢
          by_cases hle : i ≤ p
          · have hle1 : i + 1 ≤ p := by omega
            simp only [hle, hle1, ↓reduceIte] at hl' ⊢
            simp only [List.length_cons] at hlen
            have : rs.length ≥ 1 := by omega
            omega
          · have hle1 : ¬ i + 1 ≤ p := by omega
            simp only [hle, hle1, ↓reduceIte] at hl' ⊢; omega
        refine ⟨hlen_res, ?_, ?_⟩
        · intro q' hq'
          rcases List.mem_cons.mp hq' with rfl | htail
          · exact hchk.1.1
          · exact hbd' q' htail
        · intro a ha b
          cases a with
          | zero =>
            have hrow0 : (if i ≤ p then if 0 < p - i then 0 else 1 else 0) = 0 := by
              by_cases hle : i ≤ p <;> simp [hle] <;> omega
            simp only [hrow0, List.getElem_cons_zero, getRow, Nat.add_zero]
            have hcol := checkRowEqAux_sound w p r rowP q (bit11 w i)
              (if bit11 w i then xor (bit11 r p) (bit11 rowP p) else bit11 r p)
              0 0 n hchk.1.2 (Or.inr (by omega)) (idxSkip p b.val)
              (by unfold idxSkip; split <;> omega) (by unfold idxSkip; split <;> omega)
            have hcol_idx : (if 0 + idxSkip p b.val < p then 0 + idxSkip p b.val
                else if p < 0 then 0 + idxSkip p b.val else 0 + idxSkip p b.val - 1) = b.val := by
              unfold idxSkip; by_cases hlt : b.val < p <;> simp [hlt] <;> omega
            dsimp only at hcol ⊢
            rw [hcol_idx, Nat.zero_add] at hcol
            exact hcol
          | succ a' =>
            have h1 := hpt' a' (by simpa using ha) b
            have hrow_eq : (if i ≤ p then if a' + 1 < p - i then a' + 1 else a' + 1 + 1 else a' + 1) =
                (if i + 1 ≤ p then if a' < p - (i + 1) then a' else a' + 1 else a') + 1 := by
              by_cases hle : i ≤ p
              · have hle1 : i + 1 ≤ p := by omega
                by_cases hlt : a' + 1 < p - i <;> simp [hle, hle1, hlt] <;> omega
              · have hle1 : ¬ i + 1 ≤ p := by omega
                simp [hle, hle1]
            simp only [List.getElem_cons_succ, hrow_eq, getRow]
            have hadd : i + ((if i + 1 ≤ p then if a' < p - (i + 1) then a' else a' + 1 else a') + 1) =
                i + 1 + (if i + 1 ≤ p then if a' < p - (i + 1) then a' else a' + 1 else a') := by omega
            simpa [hadd] using h1

private theorem matEval_restrict_eq (n w : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n)
    (rs qs : List Nat) (hlen : rs.length = n)
    (hchk : checkRowsEq n w (ctz11 w) (getRow (ctz11 w) rs) 0 rs qs = true) :
    qs.length = n - 1 ∧ (∀ q ∈ qs, q < pow2 (n - 1)) ∧
    ∀ x y : Vec (n - 1),
      matEval n rs (restrictEmb n w false x) (restrictEmb n w false y) = matEval (n - 1) qs x y := by
  have hpLt := (bit11_ctz11 n w hn h0 hw).1
  let p := ctz11 w
  obtain ⟨hlq, hbdq, hptq⟩ := checkRowsEq_sound n w p (getRow p rs) hpLt 0 rs qs (by omega) hchk
  have hlq' : qs.length = n - 1 := by simpa [hlen] using hlq
  refine ⟨hlq', hbdq, fun x y => ?_⟩
  have hbasis : ∀ a b : Fin (n - 1),
      matEval n rs (restrictEmb n w false (basisVec (n - 1) a))
                   (restrictEmb n w false (basisVec (n - 1) b)) =
      matEval (n - 1) qs (basisVec (n - 1) a) (basisVec (n - 1) b) := by
    intro a b
    rw [matEval_basis (n - 1) qs hlq' a b]
    have hq_get : getRow a.val qs = qs[a.val]'(by omega) := by
      have haux : ∀ (L : List Nat) (k : Nat) (hk : k < L.length), getRow k L = L[k] := by
        intro L; induction L with
        | nil => intro _ hk; cases hk
        | cons _ _ ih => intro k hk; cases k with | zero => rfl | succ k => exact ih k (by simpa using hk)
      exact haux qs a.val (by omega)
    rw [hq_get, hptq a.val (by omega) b]
    have hrowA : (if 0 ≤ p then if a.val < p - 0 then a.val else a.val + 1 else a.val) = idxSkip p a.val := by
      unfold idxSkip; simp
    simp only [hrowA, Nat.zero_add]
    rw [restrictEmb_basis n w hn h0 hw a, restrictEmb_basis n w hn h0 hw b]
    have haLt : idxSkip p a.val < n := by unfold idxSkip; split <;> omega
    have hbLt : idxSkip p b.val < n := by unfold idxSkip; split <;> omega
    dsimp only [p]
    cases hwa : bit11 w (idxSkip (ctz11 w) a.val) <;> cases hwb : bit11 w (idxSkip (ctz11 w) b.val) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and, Bool.xor_false,
               matEval_add_left, matEval_add_right, matEval_basis n rs hlen]
  have hfixX : ∀ (a : Fin (n - 1)) (y' : Vec (n - 1)),
      matEval n rs (restrictEmb n w false (basisVec (n - 1) a)) (restrictEmb n w false y') =
      matEval (n - 1) qs (basisVec (n - 1) a) y' := by
    intro a y'
    rw [vec_eq_fold_basis (n - 1) y']
    have haux : ∀ (L : List (Fin (n - 1))),
        matEval n rs (restrictEmb n w false (basisVec (n - 1) a))
          (restrictEmb n w false (L.foldr (fun j acc => if y' j then xorVec (basisVec (n - 1) j) acc else acc) (zeroVec (n - 1)))) =
        matEval (n - 1) qs (basisVec (n - 1) a)
          (L.foldr (fun j acc => if y' j then xorVec (basisVec (n - 1) j) acc else acc) (zeroVec (n - 1))) := by
      intro L; induction L with
      | nil => simp [restrictEmb_zero, matEval_zero_right]
      | cons j js ih =>
        rw [List.foldr_cons]
        cases y' j
        · exact ih
        · simp only [↓reduceIte, restrictEmb_linear, matEval_add_right, hbasis a j, ih]
    exact haux (List.finRange (n - 1))
  rw [vec_eq_fold_basis (n - 1) x]
  have haux : ∀ (L : List (Fin (n - 1))),
      matEval n rs (restrictEmb n w false (L.foldr (fun j acc => if x j then xorVec (basisVec (n - 1) j) acc else acc) (zeroVec (n - 1))))
        (restrictEmb n w false y) =
      matEval (n - 1) qs (L.foldr (fun j acc => if x j then xorVec (basisVec (n - 1) j) acc else acc) (zeroVec (n - 1))) y := by
    intro L; induction L with
    | nil => simp [restrictEmb_zero, matEval_zero_left]
    | cons a as ih =>
      rw [List.foldr_cons]
      cases x a
      · exact ih
      · simp only [↓reduceIte, restrictEmb_linear, matEval_add_left, hfixX a y, ih]
  exact haux (List.finRange (n - 1))

/-- **Soundness of `checkRestrictPol` for BOTH affine hyperplanes `⟨w, z⟩ = false` AND `⟨w, z⟩ = true`:**
    shifting by a constant leaves every polar form identical! -/
theorem checkRestrictPol_sound (n w : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n)
    (P Q : Pol4Data) (F : Fin 4 → Signal (Vec n))
    (hpol : HasPolar4 n P F)
    (hlen : P.p0.length = n ∧ P.p1.length = n ∧ P.p2.length = n ∧ P.p3.length = n)
    (hchk : checkRestrictPol n P Q w = true) :
    (Q.p0.length = n - 1 ∧ Q.p1.length = n - 1 ∧ Q.p2.length = n - 1 ∧ Q.p3.length = n - 1) ∧
    ((∀ r ∈ Q.p0, r < pow2 (n - 1)) ∧ (∀ r ∈ Q.p1, r < pow2 (n - 1)) ∧
     (∀ r ∈ Q.p2, r < pow2 (n - 1)) ∧ (∀ r ∈ Q.p3, r < pow2 (n - 1))) ∧
    ∀ c : Bool, HasPolar4 (n - 1) Q (fun b => Restriction.pull (restrictEmb n w c) (F b)) := by
  have hpLt := (bit11_ctz11 n w hn h0 hw).1
  simp only [checkRestrictPol, Bool.and_eq_true] at hchk
  obtain ⟨l0, b0, e0⟩ := matEval_restrict_eq n w hn h0 hw P.p0 Q.p0 hlen.1 hchk.1.1.1
  obtain ⟨l1, b1, e1⟩ := matEval_restrict_eq n w hn h0 hw P.p1 Q.p1 hlen.2.1 hchk.1.1.2
  obtain ⟨l2, b2, e2⟩ := matEval_restrict_eq n w hn h0 hw P.p2 Q.p2 hlen.2.2.1 hchk.1.2
  obtain ⟨l3, b3, e3⟩ := matEval_restrict_eq n w hn h0 hw P.p3 Q.p3 hlen.2.2.2 hchk.2
  refine ⟨⟨l0, l1, l2, l3⟩, ⟨b0, b1, b2, b3⟩, fun c b x y => ?_⟩
  let u := restrictEmb n w false x
  let v := restrictEmb n w false y
  let a : Vec n := fun i => if i.val = ctz11 w then c else false
  have hshift_xy : restrictEmb n w c (xorVec x y) = xorVec (xorVec u v) a := by
    rw [restrictEmb_shift n w hpLt, restrictEmb_linear]
  have hshift_x : restrictEmb n w c x = xorVec u a := restrictEmb_shift n w hpLt c x
  have hshift_y : restrictEmb n w c y = xorVec v a := restrictEmb_shift n w hpLt c y
  have hshift_0 : restrictEmb n w c (zeroVec (n - 1)) = a := by
    rw [restrictEmb_shift n w hpLt, restrictEmb_zero]
    funext i; simp [xorVec, zeroVec, a]
  simp only [Restriction.pull, hshift_xy, hshift_x, hshift_y, hshift_0]
  have h1 := hpol b (xorVec u v) a
  have h2 := hpol b u a
  have h3 := hpol b v a
  have h4 := hpol b u v
  have hadd := polEval_add_left n P (pow2 b.val) u v a
  have hsolve : ∀ x1 x2 x3 x4 p : Bool, xor (xor x1 x2) (xor x3 x4) = p → x1 = xor (xor x2 x3) (xor x4 p) := by decide
  have h1' := hsolve _ _ _ _ _ (hadd ▸ h1)
  have h2' := hsolve _ _ _ _ _ h2
  have h3' := hsolve _ _ _ _ _ h3
  have h4' := hsolve _ _ _ _ _ h4
  rw [h1', h2', h3', h4']
  have hsimp : ∀ f4 f6 f7 f8 p1 p2 p3 : Bool,
      xor (xor (xor (xor (xor (xor f4 f6) (xor f8 p3)) f7) (xor f8 (xor p1 p2)))
               (xor (xor f4 f7) (xor f8 p1)))
          (xor (xor (xor f6 f7) (xor f8 p2)) f7) = p3 := by decide
  rw [hsimp]
  dsimp only [u, v]
  simp only [polEval, e0, e1, e2, e3]

/-! ### 4. Target `o09F`, `basePol`, and the 72-Symmetry Group Action -/

def o09F : Fin 4 → Signal (Vec 11)
  | ⟨0, _⟩ => fun z => xor (z 0 && z 7) (z 1 && z 8)
  | ⟨1, _⟩ => fun z => xor (z 2 && z 7) (z 3 && z 8)
  | ⟨2, _⟩ => fun z => xor (xor (z 0) (z 4) && z 9) (xor (z 1) (z 5) && z 10)
  | ⟨3, _⟩ => fun z => xor (xor (z 2) (z 6) && z 9) (xor (z 3) (z 4) && z 10)

private theorem basePol_len :
    basePol.p0.length = 11 ∧ basePol.p1.length = 11 ∧
    basePol.p2.length = 11 ∧ basePol.p3.length = 11 := by decide

private theorem basePol_bd :
    (∀ r ∈ basePol.p0, r < pow2 11) ∧ (∀ r ∈ basePol.p1, r < pow2 11) ∧
    (∀ r ∈ basePol.p2, r < pow2 11) ∧ (∀ r ∈ basePol.p3, r < pow2 11) := by decide

private theorem polar_and_sum (a1 a2 b1 b2 c1 c2 d1 d2 : Bool) :
    xor (xor (xor ((xor a1 a2) && (xor b1 b2)) ((xor c1 c2) && (xor d1 d2)))
             (xor (a1 && b1) (c1 && d1)))
        (xor (xor (a2 && b2) (c2 && d2)) false) =
    xor (xor (a1 && b2) (c1 && d2)) (xor (b1 && a2) (d1 && c2)) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
  cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;> rfl

private theorem finRange_11 :
    List.finRange 11 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
      ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩,
      ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩] := by decide

private theorem dotVec_11_eval (w : Nat) (y : Vec 11) :
    dotVec 11 w y =
    xor (b0 w && y 0) (xor (b1 w && y 1) (xor (b2 w && y 2) (xor (b3 w && y 3)
    (xor (b4 w && y 4) (xor (b5 w && y 5) (xor (b6 w && y 6) (xor (b7 w && y 7)
    (xor (b8 w && y 8) (xor (b9 w && y 9) (b10 w && y 10)))))))))) := by
  unfold dotVec
  rw [finRange_11]
  simp only [List.foldr_cons, List.foldr_nil, bit11, Bool.xor_false]
  rfl

private theorem matEval_11_eval (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : Nat) (x y : Vec 11) :
    matEval 11 [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10] x y =
    xor (xor (xor (xor (xor (xor (xor (xor (xor (xor
      (x 0 && dotVec 11 r0 y) (x 1 && dotVec 11 r1 y)) (x 2 && dotVec 11 r2 y))
      (x 3 && dotVec 11 r3 y)) (x 4 && dotVec 11 r4 y)) (x 5 && dotVec 11 r5 y))
      (x 6 && dotVec 11 r6 y)) (x 7 && dotVec 11 r7 y)) (x 8 && dotVec 11 r8 y))
      (x 9 && dotVec 11 r9 y)) (x 10 && dotVec 11 r10 y) := by
  simp only [matEval, matEvalAux, Bool.false_xor]
  rfl

theorem o09F_hasPolar4 : HasPolar4 11 basePol o09F := by
  have hd0 : ∀ y : Vec 11, dotVec 11 0 y = false := fun y => by
    rw [dotVec_11_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
  have hd1 : ∀ y : Vec 11, dotVec 11 1 y = y 0 := fun y => by
    rw [dotVec_11_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
  have hd2 : ∀ y : Vec 11, dotVec 11 2 y = y 1 := fun y => by
    rw [dotVec_11_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
  have hd4 : ∀ y : Vec 11, dotVec 11 4 y = y 2 := fun y => by
    rw [dotVec_11_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
  have hd8 : ∀ y : Vec 11, dotVec 11 8 y = y 3 := fun y => by
    rw [dotVec_11_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
  have hd17 : ∀ y : Vec 11, dotVec 11 17 y = xor (y 0) (y 4) := fun y => by
    rw [dotVec_11_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
  have hd24 : ∀ y : Vec 11, dotVec 11 24 y = xor (y 3) (y 4) := fun y => by
    rw [dotVec_11_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
  have hd34 : ∀ y : Vec 11, dotVec 11 34 y = xor (y 1) (y 5) := fun y => by
    rw [dotVec_11_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
  have hd68 : ∀ y : Vec 11, dotVec 11 68 y = xor (y 2) (y 6) := fun y => by
    rw [dotVec_11_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
  have hd128 : ∀ y : Vec 11, dotVec 11 128 y = y 7 := fun y => by
    rw [dotVec_11_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
  have hd256 : ∀ y : Vec 11, dotVec 11 256 y = y 8 := fun y => by
    rw [dotVec_11_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
  have hd512 : ∀ y : Vec 11, dotVec 11 512 y = y 9 := fun y => by
    rw [dotVec_11_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
  have hd1024 : ∀ y : Vec 11, dotVec 11 1024 y = y 10 := fun y => by
    rw [dotVec_11_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
  have hdistR : ∀ u v w : Bool, xor (u && w) (v && w) = ((xor u v) && w) := by decide
  have hre4 : ∀ t0 t1 t2 t3 : Bool, xor (xor (xor t0 t1) t2) t3 = xor (xor t0 t1) (xor t2 t3) := by decide
  have hre6a : ∀ t0 t1 t2 t3 t4 t5 : Bool,
      xor (xor (xor (xor (xor t0 t1) t2) t3) t4) t5 =
      xor (xor (xor t0 t2) (xor t1 t3)) (xor t4 t5) := by decide
  have hre6b : ∀ t0 t1 t2 t3 t4 t5 : Bool,
      xor (xor (xor (xor (xor t0 t1) t2) t3) t4) t5 =
      xor (xor (xor t0 t3) (xor t1 t2)) (xor t4 t5) := by decide
  have h01 : ((0 : Nat) == 1) = false := rfl
  intro b x y
  match b with
  | ⟨0, _⟩ =>
    have hpol0 : polEval 11 basePol (pow2 0) x y =
        xor (xor (x 0 && y 7) (x 1 && y 8)) (xor (x 7 && y 0) (x 8 && y 1)) := by
      simp only [polEval, pow2, b0, b1, b2, b3, basePol, matEval_11_eval,
                 hd0, hd1, hd2, hd128, hd256, Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, h01,
                 Bool.and_false, Bool.true_and, Bool.false_and, Bool.xor_false, Bool.false_xor]
      exact hre4 ..
    rw [hpol0]
    simpa [o09F, xorVec, zeroVec] using polar_and_sum (x 0) (y 0) (x 7) (y 7) (x 1) (y 1) (x 8) (y 8)
  | ⟨1, _⟩ =>
    have hpol1 : polEval 11 basePol (pow2 1) x y =
        xor (xor (x 2 && y 7) (x 3 && y 8)) (xor (x 7 && y 2) (x 8 && y 3)) := by
      simp only [polEval, pow2, b0, b1, b2, b3, basePol, matEval_11_eval,
                 hd0, hd4, hd8, hd128, hd256, Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, h01,
                 Bool.and_false, Bool.true_and, Bool.false_and, Bool.xor_false, Bool.false_xor]
      exact hre4 ..
    rw [hpol1]
    simpa [o09F, xorVec, zeroVec] using polar_and_sum (x 2) (y 2) (x 7) (y 7) (x 3) (y 3) (x 8) (y 8)
  | ⟨2, _⟩ =>
    have hpol2 : polEval 11 basePol (pow2 2) x y =
        xor (xor ((xor (x 0) (x 4)) && y 9) ((xor (x 1) (x 5)) && y 10))
            (xor (x 9 && xor (y 0) (y 4)) (x 10 && xor (y 1) (y 5))) := by
      simp only [polEval, pow2, b0, b1, b2, b3, basePol, matEval_11_eval,
                 hd0, hd17, hd34, hd512, hd1024, Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, h01,
                 Bool.and_false, Bool.true_and, Bool.false_and, Bool.xor_false, Bool.false_xor]
      rw [hre6a, hdistR, hdistR]
    rw [hpol2]
    have hx04 : xor (xor (x 0) (y 0)) (xor (x 4) (y 4)) = xor (xor (x 0) (x 4)) (xor (y 0) (y 4)) := by
      cases x 0 <;> cases y 0 <;> cases x 4 <;> cases y 4 <;> rfl
    have hx15 : xor (xor (x 1) (y 1)) (xor (x 5) (y 5)) = xor (xor (x 1) (x 5)) (xor (y 1) (y 5)) := by
      cases x 1 <;> cases y 1 <;> cases x 5 <;> cases y 5 <;> rfl
    have hpa := polar_and_sum (xor (x 0) (x 4)) (xor (y 0) (y 4)) (x 9) (y 9)
                              (xor (x 1) (x 5)) (xor (y 1) (y 5)) (x 10) (y 10)
    simp only [o09F, xorVec, zeroVec, Bool.xor_false, Bool.false_and, hx04, hx15] at hpa ⊢
    exact hpa
  | ⟨3, _⟩ =>
    have hpol3 : polEval 11 basePol (pow2 3) x y =
        xor (xor ((xor (x 2) (x 6)) && y 9) ((xor (x 3) (x 4)) && y 10))
            (xor (x 9 && xor (y 2) (y 6)) (x 10 && xor (y 3) (y 4))) := by
      simp only [polEval, pow2, b0, b1, b2, b3, basePol, matEval_11_eval,
                 hd0, hd24, hd68, hd512, hd1024, Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, h01,
                 Bool.and_false, Bool.true_and, Bool.false_and, Bool.xor_false, Bool.false_xor]
      rw [hre6b, hdistR, hdistR]
    rw [hpol3]
    have hx26 : xor (xor (x 2) (y 2)) (xor (x 6) (y 6)) = xor (xor (x 2) (x 6)) (xor (y 2) (y 6)) := by
      cases x 2 <;> cases y 2 <;> cases x 6 <;> cases y 6 <;> rfl
    have hx34 : xor (xor (x 3) (y 3)) (xor (x 4) (y 4)) = xor (xor (x 3) (x 4)) (xor (y 3) (y 4)) := by
      cases x 3 <;> cases y 3 <;> cases x 4 <;> cases y 4 <;> rfl
    have hpa := polar_and_sum (xor (x 2) (x 6)) (xor (y 2) (y 6)) (x 9) (y 9)
                              (xor (x 3) (x 4)) (xor (y 3) (y 4)) (x 10) (y 10)
    simp only [o09F, xorVec, zeroVec, Bool.xor_false, Bool.false_and, hx26, hx34] at hpa ⊢
    exact hpa

/-- The 72-element symmetry action on `Vec 11`, directly matching `applySymPt`. -/
def symMapRaw (P1 P1i P2 P2i : Matrix.M) (sw : Bool) (z : Vec 11) : Vec 11 :=
  let A : Matrix.M := ⟨z 0, z 1, z 2, z 3⟩
  let Ap : Matrix.M := ⟨xor (z 0) (z 4), xor (z 1) (z 5), xor (z 2) (z 6), xor (z 3) (z 4)⟩
  let A1 := Matrix.multiply (Matrix.multiply P1 A) P1i
  let A2 := Matrix.multiply (Matrix.multiply P2 Ap) P2i
  let nx0 := xor (P1.a && z 7) (P1.b && z 8)
  let nx1 := xor (P1.c && z 7) (P1.d && z 8)
  let ny0 := xor (P2.a && z 9) (P2.b && z 10)
  let ny1 := xor (P2.c && z 9) (P2.d && z 10)
  let (B1, B2, rx0, rx1, ry0, ry1) :=
    if !sw then (A1, A2, nx0, nx1, ny0, ny1)
    else (A2, A1, ny0, ny1, nx0, nx1)
  fun i =>
    match i with
    | ⟨0, _⟩ => B1.a
    | ⟨1, _⟩ => B1.b
    | ⟨2, _⟩ => B1.c
    | ⟨3, _⟩ => B1.d
    | ⟨4, _⟩ => xor B1.a B2.a
    | ⟨5, _⟩ => xor B1.b B2.b
    | ⟨6, _⟩ => xor B1.c B2.c
    | ⟨7, _⟩ => rx0
    | ⟨8, _⟩ => rx1
    | ⟨9, _⟩ => ry0
    | ⟨10, _⟩ => ry1

def symMap (s : Nat) (z : Vec 11) : Vec 11 :=
  let sw := s % 2 != 0
  let s1 := s / 2
  let i2 := s1 % 6
  let i1 := s1 / 6
  symMapRaw (gl2Mat i1) (gl2Inv i1) (gl2Mat i2) (gl2Inv i2) sw z

private theorem packVec_symMap (s : Nat) (z : Vec 11) :
    packVec 11 (symMap s z) = applySymPt s (packVec 11 z) := by
  have hb : ∀ (k : Fin 11), bit11 (packVec 11 z) k.val = z k :=
    fun k => bit11_packVec 11 (Nat.le_refl 11) z k
  have h0 : b0 (packVec 11 z) = z 0 := hb 0
  have h1 : b1 (packVec 11 z) = z 1 := hb 1
  have h2 : b2 (packVec 11 z) = z 2 := hb 2
  have h3 : b3 (packVec 11 z) = z 3 := hb 3
  have h4 : b4 (packVec 11 z) = z 4 := hb 4
  have h5 : b5 (packVec 11 z) = z 5 := hb 5
  have h6 : b6 (packVec 11 z) = z 6 := hb 6
  have h7 : b7 (packVec 11 z) = z 7 := hb 7
  have h8 : b8 (packVec 11 z) = z 8 := hb 8
  have h9 : b9 (packVec 11 z) = z 9 := hb 9
  have h10 : b10 (packVec 11 z) = z 10 := hb 10
  have hp11 : ∀ v : Vec 11, packVec 11 v = pack11 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) :=
    fun _ => rfl
  rw [hp11 (symMap s z)]
  unfold applySymPt
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  unfold symMap symMapRaw
  have hsw : (!(s % 2 != 0)) = (s % 2 == 0) := by
    cases h : (s % 2 == 0) <;> simp [bne, h]
  rw [hsw]

private def matAdd (A B : Matrix.M) : Matrix.M :=
  ⟨xor A.a B.a, xor A.b B.b, xor A.c B.c, xor A.d B.d⟩

private theorem mat_mul_add_left (P A B : Matrix.M) :
    Matrix.multiply P (matAdd A B) = matAdd (Matrix.multiply P A) (Matrix.multiply P B) := by
  cases P; cases A; cases B
  simp only [Matrix.multiply, matAdd, Matrix.M.mk.injEq]
  have h : ∀ p1 p2 u1 u2 v1 v2 : Bool,
      xor (p1 && xor u1 v1) (p2 && xor u2 v2) =
      xor (xor (p1 && u1) (p2 && u2)) (xor (p1 && v1) (p2 && v2)) := by decide
  exact ⟨h .., h .., h .., h ..⟩

private theorem mat_mul_add_right (A B Q : Matrix.M) :
    Matrix.multiply (matAdd A B) Q = matAdd (Matrix.multiply A Q) (Matrix.multiply B Q) := by
  cases A; cases B; cases Q
  simp only [Matrix.multiply, matAdd, Matrix.M.mk.injEq]
  have h : ∀ u1 u2 v1 v2 q1 q2 : Bool,
      xor ((xor u1 v1) && q1) ((xor u2 v2) && q2) =
      xor (xor (u1 && q1) (u2 && q2)) (xor (v1 && q1) (v2 && q2)) := by decide
  exact ⟨h .., h .., h .., h ..⟩

private theorem mat_mul_zero_left (Q : Matrix.M) :
    Matrix.multiply ⟨false, false, false, false⟩ Q = ⟨false, false, false, false⟩ := by
  cases Q; simp [Matrix.multiply, Matrix.dot]

private theorem mat_mul_zero_right (P : Matrix.M) :
    Matrix.multiply P ⟨false, false, false, false⟩ = ⟨false, false, false, false⟩ := by
  cases P; simp [Matrix.multiply, Matrix.dot]

private theorem symMap_linear (s : Nat) (x y : Vec 11) :
    symMap s (xorVec x y) = xorVec (symMap s x) (symMap s y) := by
  unfold symMap symMapRaw
  have hAp : ∀ (a1 a2 b1 b2 c1 c2 d1 d2 al1 al2 be1 be2 ga1 ga2 : Bool),
      Matrix.M.mk (xor (xor a1 a2) (xor al1 al2)) (xor (xor b1 b2) (xor be1 be2))
                  (xor (xor c1 c2) (xor ga1 ga2)) (xor (xor d1 d2) (xor al1 al2)) =
      matAdd ⟨xor a1 al1, xor b1 be1, xor c1 ga1, xor d1 al1⟩
             ⟨xor a2 al2, xor b2 be2, xor c2 ga2, xor d2 al2⟩ := by
    intro a1 a2 b1 b2 c1 c2 d1 d2 al1 al2 be1 be2 ga1 ga2
    have h4 : ∀ p q r t : Bool, xor (xor p q) (xor r t) = xor (xor p r) (xor q t) := by decide
    simp only [matAdd, h4]
  have hlin2 : ∀ p q u1 u2 v1 v2 : Bool,
      xor (p && xor u1 u2) (q && xor v1 v2) =
      xor (xor (p && u1) (q && v1)) (xor (p && u2) (q && v2)) := by decide
  have hxor4 : ∀ p q r t : Bool, xor (xor p q) (xor r t) = xor (xor p r) (xor q t) := by decide
  funext i
  dsimp only [xorVec]
  rw [show Matrix.M.mk (xor (x 0) (y 0)) (xor (x 1) (y 1)) (xor (x 2) (y 2)) (xor (x 3) (y 3)) =
      matAdd ⟨x 0, x 1, x 2, x 3⟩ ⟨y 0, y 1, y 2, y 3⟩ from rfl,
      hAp, mat_mul_add_left, mat_mul_add_right, mat_mul_add_left, mat_mul_add_right]
  cases (s % 2 != 0) <;>
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => exact hxor4 ..
  | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ => exact hlin2 ..

private theorem symMap_zero (s : Nat) : symMap s (zeroVec 11) = zeroVec 11 := by
  funext i
  unfold symMap symMapRaw zeroVec
  simp only [Bool.xor_false, mat_mul_zero_right, mat_mul_zero_left, Bool.and_false]
  cases (s % 2 != 0) <;>
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩
  | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ => rfl

private theorem aff_scale_const {X : Type} {K : Family X} (c : Bool) {f : Signal X}
    (hf : Restriction.Aff K f) : Restriction.Aff K (fun z => c && f z) := by
  cases c with
  | false => exact .konst false
  | true => simpa using hf

private theorem aff_lin2 {X : Type} {K : Family X} (c1 c2 : Bool) {f1 f2 : Signal X}
    (h1 : Restriction.Aff K f1) (h2 : Restriction.Aff K f2) :
    Restriction.Aff K (fun z => xor (c1 && f1 z) (c2 && f2 z)) :=
  .add (aff_scale_const c1 h1) (aff_scale_const c2 h2)

theorem symMap_aff (s : Nat) (i : Fin 11) :
    Restriction.Aff (rawInputs 11) (fun z => symMap s z i) := by
  have hraw : ∀ j : Fin 11, Restriction.Aff (rawInputs 11) (fun z => z j) :=
    fun j => .base _ ⟨j, rfl⟩
  have hmulL : ∀ (P : Matrix.M) (A : Vec 11 → Matrix.M),
      (Restriction.Aff (rawInputs 11) (fun z => (A z).a) ∧
       Restriction.Aff (rawInputs 11) (fun z => (A z).b) ∧
       Restriction.Aff (rawInputs 11) (fun z => (A z).c) ∧
       Restriction.Aff (rawInputs 11) (fun z => (A z).d)) →
      (Restriction.Aff (rawInputs 11) (fun z => (Matrix.multiply P (A z)).a) ∧
       Restriction.Aff (rawInputs 11) (fun z => (Matrix.multiply P (A z)).b) ∧
       Restriction.Aff (rawInputs 11) (fun z => (Matrix.multiply P (A z)).c) ∧
       Restriction.Aff (rawInputs 11) (fun z => (Matrix.multiply P (A z)).d)) := by
    intro P A ⟨ha, hb, hc, hd⟩
    exact ⟨aff_lin2 P.a P.b ha hc, aff_lin2 P.a P.b hb hd,
           aff_lin2 P.c P.d ha hc, aff_lin2 P.c P.d hb hd⟩
  have hmulR : ∀ (A : Vec 11 → Matrix.M) (Q : Matrix.M),
      (Restriction.Aff (rawInputs 11) (fun z => (A z).a) ∧
       Restriction.Aff (rawInputs 11) (fun z => (A z).b) ∧
       Restriction.Aff (rawInputs 11) (fun z => (A z).c) ∧
       Restriction.Aff (rawInputs 11) (fun z => (A z).d)) →
      (Restriction.Aff (rawInputs 11) (fun z => (Matrix.multiply (A z) Q).a) ∧
       Restriction.Aff (rawInputs 11) (fun z => (Matrix.multiply (A z) Q).b) ∧
       Restriction.Aff (rawInputs 11) (fun z => (Matrix.multiply (A z) Q).c) ∧
       Restriction.Aff (rawInputs 11) (fun z => (Matrix.multiply (A z) Q).d)) := by
    intro A Q ⟨ha, hb, hc, hd⟩
    have hsw : ∀ (f1 f2 : Signal (Vec 11)) (c1 c2 : Bool),
        Restriction.Aff (rawInputs 11) f1 → Restriction.Aff (rawInputs 11) f2 →
        Restriction.Aff (rawInputs 11) (fun z => xor (f1 z && c1) (f2 z && c2)) := by
      intro f1 f2 c1 c2 hf1 hf2
      have heq : (fun z => xor (f1 z && c1) (f2 z && c2)) = (fun z => xor (c1 && f1 z) (c2 && f2 z)) :=
        funext (fun z => by rw [Bool.and_comm (f1 z) c1, Bool.and_comm (f2 z) c2])
      rw [heq]; exact aff_lin2 c1 c2 hf1 hf2
    exact ⟨hsw _ _ Q.a Q.c ha hb, hsw _ _ Q.b Q.d ha hb,
           hsw _ _ Q.a Q.c hc hd, hsw _ _ Q.b Q.d hc hd⟩
  let P1 := gl2Mat ((s / 2) / 6); let P1i := gl2Inv ((s / 2) / 6)
  let P2 := gl2Mat ((s / 2) % 6); let P2i := gl2Inv ((s / 2) % 6)
  have hA : Restriction.Aff (rawInputs 11) (fun z => (Matrix.M.mk (z 0) (z 1) (z 2) (z 3)).a) ∧
            Restriction.Aff (rawInputs 11) (fun z => (Matrix.M.mk (z 0) (z 1) (z 2) (z 3)).b) ∧
            Restriction.Aff (rawInputs 11) (fun z => (Matrix.M.mk (z 0) (z 1) (z 2) (z 3)).c) ∧
            Restriction.Aff (rawInputs 11) (fun z => (Matrix.M.mk (z 0) (z 1) (z 2) (z 3)).d) :=
    ⟨hraw 0, hraw 1, hraw 2, hraw 3⟩
  have hAp : Restriction.Aff (rawInputs 11) (fun z => (Matrix.M.mk (xor (z 0) (z 4)) (xor (z 1) (z 5)) (xor (z 2) (z 6)) (xor (z 3) (z 4))).a) ∧
             Restriction.Aff (rawInputs 11) (fun z => (Matrix.M.mk (xor (z 0) (z 4)) (xor (z 1) (z 5)) (xor (z 2) (z 6)) (xor (z 3) (z 4))).b) ∧
             Restriction.Aff (rawInputs 11) (fun z => (Matrix.M.mk (xor (z 0) (z 4)) (xor (z 1) (z 5)) (xor (z 2) (z 6)) (xor (z 3) (z 4))).c) ∧
             Restriction.Aff (rawInputs 11) (fun z => (Matrix.M.mk (xor (z 0) (z 4)) (xor (z 1) (z 5)) (xor (z 2) (z 6)) (xor (z 3) (z 4))).d) :=
    ⟨.add (hraw 0) (hraw 4), .add (hraw 1) (hraw 5), .add (hraw 2) (hraw 6), .add (hraw 3) (hraw 4)⟩
  have hA1 := hmulR _ P1i (hmulL P1 _ hA)
  have hA2 := hmulR _ P2i (hmulL P2 _ hAp)
  have hnx0 := aff_lin2 P1.a P1.b (hraw 7) (hraw 8)
  have hnx1 := aff_lin2 P1.c P1.d (hraw 7) (hraw 8)
  have hny0 := aff_lin2 P2.a P2.b (hraw 9) (hraw 10)
  have hny1 := aff_lin2 P2.c P2.d (hraw 9) (hraw 10)
  unfold symMap symMapRaw
  cases (s % 2 != 0)
  · match i with
    | ⟨0, _⟩ => exact hA1.1
    | ⟨1, _⟩ => exact hA1.2.1
    | ⟨2, _⟩ => exact hA1.2.2.1
    | ⟨3, _⟩ => exact hA1.2.2.2
    | ⟨4, _⟩ => exact .add hA1.1 hA2.1
    | ⟨5, _⟩ => exact .add hA1.2.1 hA2.2.1
    | ⟨6, _⟩ => exact .add hA1.2.2.1 hA2.2.2.1
    | ⟨7, _⟩ => exact hnx0
    | ⟨8, _⟩ => exact hnx1
    | ⟨9, _⟩ => exact hny0
    | ⟨10, _⟩ => exact hny1
  · match i with
    | ⟨0, _⟩ => exact hA2.1
    | ⟨1, _⟩ => exact hA2.2.1
    | ⟨2, _⟩ => exact hA2.2.2.1
    | ⟨3, _⟩ => exact hA2.2.2.2
    | ⟨4, _⟩ => exact .add hA2.1 hA1.1
    | ⟨5, _⟩ => exact .add hA2.2.1 hA1.2.1
    | ⟨6, _⟩ => exact .add hA2.2.2.1 hA1.2.2.1
    | ⟨7, _⟩ => exact hny0
    | ⟨8, _⟩ => exact hny1
    | ⟨9, _⟩ => exact hnx0
    | ⟨10, _⟩ => exact hnx1

private theorem actMatAux_lt (v : Nat) :
    ∀ i rows x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10,
      actMatAux v i rows x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 < 2048
  | _, [], x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10 => pack11_lt ..
  | i, r :: rs, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10 => by
    unfold actMatAux; split <;> exact actMatAux_lt ..

theorem dualApplyFast_lt (s w : Nat) : dualApplyFast s w < 2048 :=
  actMatAux_lt ..

private theorem bit11_actMatAux (v : Nat) (c : Nat) (hc : c < 11) :
    ∀ (i : Nat) (rows : List Nat) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Bool),
      bit11 (actMatAux v i rows x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) c =
      xor (bit11 (pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) c)
          ((List.range rows.length).foldr (fun k acc =>
            xor (bit11 v (i + k) && bit11 (getRow k rows) c) acc) false) := by
  intro i rows
  induction rows generalizing i with
  | nil => intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10; simp [actMatAux]
  | cons r rs ih =>
    intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    have hshift : ∀ (m : Nat) (f : Nat → Bool),
        (List.range (m + 1)).foldr (fun k acc => xor (f k) acc) false =
        xor (f 0) ((List.range m).foldr (fun k acc => xor (f (k + 1)) acc) false) := by
      intro m f
      have hrl : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
        induction m with
        | zero => rfl
        | succ m ihm =>
          calc List.range (m + 1 + 1) = List.range (m + 1) ++ [m + 1] := List.range_succ
            _ = (0 :: (List.range m).map (· + 1)) ++ [m + 1] := by rw [ihm]
            _ = 0 :: ((List.range m).map (· + 1) ++ [m + 1]) := rfl
            _ = 0 :: (List.range (m + 1)).map (· + 1) := by rw [@List.range_succ m, List.map_append]; rfl
      rw [hrl, List.foldr_cons, List.foldr_map]
    simp only [List.length_cons]
    rw [hshift rs.length]
    simp only [Nat.add_zero, getRow]
    have hfn : (fun k acc => xor (bit11 v (i + (k + 1)) && bit11 (getRow k rs) c) acc) =
        (fun k acc => xor (bit11 v ((i + 1) + k) && bit11 (getRow k rs) c) acc) :=
      funext (fun k => funext (fun acc => by rw [show i + (k + 1) = (i + 1) + k from by omega]))
    rw [hfn]
    unfold actMatAux
    cases hbv : bit11 v i
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_xor]
      exact ih (i + 1) x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    · simp only [↓reduceIte, Bool.true_and]
      rw [ih (i + 1)]
      have hpx : bit11 (pack11 (xor x0 (b0 r)) (xor x1 (b1 r)) (xor x2 (b2 r)) (xor x3 (b3 r))
                               (xor x4 (b4 r)) (xor x5 (b5 r)) (xor x6 (b6 r)) (xor x7 (b7 r))
                               (xor x8 (b8 r)) (xor x9 (b9 r)) (xor x10 (b10 r))) c =
                 xor (bit11 (pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) c) (bit11 r c) := by
        have hp1 := bit11_pack11 (xor x0 (b0 r)) (xor x1 (b1 r)) (xor x2 (b2 r)) (xor x3 (b3 r))
          (xor x4 (b4 r)) (xor x5 (b5 r)) (xor x6 (b6 r)) (xor x7 (b7 r))
          (xor x8 (b8 r)) (xor x9 (b9 r)) (xor x10 (b10 r))
        have hp2 := bit11_pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
        match c with
        | 0 => simp only [bit11, hp1.1, hp2.1]
        | 1 => simp only [bit11, hp1.2.1, hp2.2.1]
        | 2 => simp only [bit11, hp1.2.2.1, hp2.2.2.1]
        | 3 => simp only [bit11, hp1.2.2.2.1, hp2.2.2.2.1]
        | 4 => simp only [bit11, hp1.2.2.2.2.1, hp2.2.2.2.2.1]
        | 5 => simp only [bit11, hp1.2.2.2.2.2.1, hp2.2.2.2.2.2.1]
        | 6 => simp only [bit11, hp1.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.1]
        | 7 => simp only [bit11, hp1.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.1]
        | 8 => simp only [bit11, hp1.2.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.2.1]
        | 9 => simp only [bit11, hp1.2.2.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.2.2.1]
        | 10 => simp only [bit11, hp1.2.2.2.2.2.2.2.2.2.2, hp2.2.2.2.2.2.2.2.2.2.2]
        | _ + 11 => omega
      rw [hpx, Bool.xor_assoc]

private theorem bit11_symRowsSpec (s : Nat) (r c : Fin 11) :
    bit11 (getRow r.val (symRowsSpec s)) c.val = bit11 (applySymPt s (pow2 c.val)) r.val := by
  have hgo_pack : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat),
      symRowsSpec.go r.val 0 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] =
      pack11 (bit11 a0 r.val) (bit11 a1 r.val) (bit11 a2 r.val) (bit11 a3 r.val)
             (bit11 a4 r.val) (bit11 a5 r.val) (bit11 a6 r.val) (bit11 a7 r.val)
             (bit11 a8 r.val) (bit11 a9 r.val) (bit11 a10 r.val) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    simp only [symRowsSpec.go, pow2, pack11, Nat.add_zero]
    omega
  have hrow : getRow r.val (symRowsSpec s) =
      pack11 (bit11 (applySymPt s 1) r.val) (bit11 (applySymPt s 2) r.val)
             (bit11 (applySymPt s 4) r.val) (bit11 (applySymPt s 8) r.val)
             (bit11 (applySymPt s 16) r.val) (bit11 (applySymPt s 32) r.val)
             (bit11 (applySymPt s 64) r.val) (bit11 (applySymPt s 128) r.val)
             (bit11 (applySymPt s 256) r.val) (bit11 (applySymPt s 512) r.val)
             (bit11 (applySymPt s 1024) r.val) := by
    have hrange11 : List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide
    unfold symRowsSpec symColsSpec
    rw [hrange11]
    match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩
    | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ =>
      simpa [getRow] using hgo_pack (applySymPt s 1) (applySymPt s 2) (applySymPt s 4)
        (applySymPt s 8) (applySymPt s 16) (applySymPt s 32) (applySymPt s 64)
        (applySymPt s 128) (applySymPt s 256) (applySymPt s 512) (applySymPt s 1024)
  rw [hrow]
  have hp := bit11_pack11 (bit11 (applySymPt s 1) r.val) (bit11 (applySymPt s 2) r.val)
    (bit11 (applySymPt s 4) r.val) (bit11 (applySymPt s 8) r.val)
    (bit11 (applySymPt s 16) r.val) (bit11 (applySymPt s 32) r.val)
    (bit11 (applySymPt s 64) r.val) (bit11 (applySymPt s 128) r.val)
    (bit11 (applySymPt s 256) r.val) (bit11 (applySymPt s 512) r.val)
    (bit11 (applySymPt s 1024) r.val)
  match c with
  | ⟨0, _⟩ => exact hp.1
  | ⟨1, _⟩ => exact hp.2.1
  | ⟨2, _⟩ => exact hp.2.2.1
  | ⟨3, _⟩ => exact hp.2.2.2.1
  | ⟨4, _⟩ => exact hp.2.2.2.2.1
  | ⟨5, _⟩ => exact hp.2.2.2.2.2.1
  | ⟨6, _⟩ => exact hp.2.2.2.2.2.2.1
  | ⟨7, _⟩ => exact hp.2.2.2.2.2.2.2.1
  | ⟨8, _⟩ => exact hp.2.2.2.2.2.2.2.2.1
  | ⟨9, _⟩ => exact hp.2.2.2.2.2.2.2.2.2.1
  | ⟨10, _⟩ => exact hp.2.2.2.2.2.2.2.2.2.2

private theorem packVec_basisVec (c : Fin 11) : packVec 11 (basisVec 11 c) = pow2 c.val := by
  match c with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩
  | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ => rfl

/-- Fundamental duality identity linking `symMap` and `dualApplyFast`:
    `⟨w, symMap s z⟩ = ⟨dualApplyFast s w, z⟩` for all `s < 72`, `w`, and `z : Vec 11`. -/
theorem dotVec_symMap (s : Nat) (hs : s < 72) (w : Nat) (z : Vec 11) :
    dotVec 11 w (symMap s z) = dotVec 11 (dualApplyFast s w) z := by
  have hrows : getSymRows s = symRowsSpec s := by
    have hchk := symCols_ok s hs
    simp only [checkOneSymCols, Bool.and_eq_true] at hchk
    exact eqNatList_eq hchk.2
  have hbasis : ∀ c : Fin 11, dotVec 11 w (symMap s (basisVec 11 c)) = bit11 (dualApplyFast s w) c.val := by
    intro c
    have hpt : symMap s (basisVec 11 c) = natToVec 11 (applySymPt s (pow2 c.val)) := by
      funext r
      rw [← bit11_packVec 11 (Nat.le_refl 11) (symMap s (basisVec 11 c)) r,
          packVec_symMap, packVec_basisVec]
      rfl
    rw [hpt]
    unfold dualApplyFast actMat
    rw [hrows, bit11_actMatAux w c.val c.isLt 0 (symRowsSpec s)]
    have hp0 : bit11 (pack11 false false false false false false false false false false false) c.val = false := by
      match c with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩
      | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ => rfl
    have hlen : (symRowsSpec s).length = 11 := by simp [symRowsSpec]
    rw [hp0, Bool.false_xor, hlen]
    unfold dotVec
    rw [← map_val_finRange 11, List.foldr_map]
    have haux : ∀ (L : List (Fin 11)),
        L.foldr (fun r acc => xor (bit11 w r.val && natToVec 11 (applySymPt s (pow2 c.val)) r) acc) false =
        L.foldr (fun r acc => xor (bit11 w (0 + r.val) && bit11 (getRow r.val (symRowsSpec s)) c.val) acc) false := by
      intro L; induction L with
      | nil => rfl
      | cons r rs ih =>
        rw [List.foldr_cons, List.foldr_cons, Nat.zero_add, bit11_symRowsSpec s r c, ih]; rfl
    exact haux (List.finRange 11)
  rw [vec_eq_fold_basis 11 z]
  have haux : ∀ (L : List (Fin 11)),
      dotVec 11 w (symMap s (L.foldr (fun j acc => if z j then xorVec (basisVec 11 j) acc else acc) (zeroVec 11))) =
      dotVec 11 (dualApplyFast s w) (L.foldr (fun j acc => if z j then xorVec (basisVec 11 j) acc else acc) (zeroVec 11)) := by
    intro L; induction L with
    | nil => simp [symMap_zero, dotVec_zero_right]
    | cons c cs ih =>
      rw [List.foldr_cons]
      cases z c
      · exact ih
      · simp only [↓reduceIte, symMap_linear, dotVec_xor_right, hbasis c, dotVec_basisVec, ih]
  exact haux (List.finRange 11)

private theorem gl2_conj_props (i : Nat) (hi : i < 6) :
    (∀ A : Matrix.M,
      let B := Matrix.multiply (Matrix.multiply (gl2Mat i) A) (gl2Inv i)
      xor B.a B.d = xor A.a A.d) ∧
    (∀ (A : Matrix.M) (x0 x1 : Bool),
      let P := gl2Mat i; let Pi := gl2Inv i
      let B := Matrix.multiply (Matrix.multiply P A) Pi
      let nx0 := xor (P.a && x0) (P.b && x1)
      let nx1 := xor (P.c && x0) (P.d && x1)
      let y0 := xor (B.a && nx0) (B.b && nx1)
      let y1 := xor (B.c && nx0) (B.d && nx1)
      xor (Pi.a && y0) (Pi.b && y1) = xor (A.a && x0) (A.b && x1) ∧
      xor (Pi.c && y0) (Pi.d && y1) = xor (A.c && x0) (A.d && x1)) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    refine ⟨fun ⟨a, b, c, d⟩ => by cases a <;> cases b <;> cases c <;> cases d <;> rfl,
            fun ⟨a, b, c, d⟩ x0 x1 => by
              cases a <;> cases b <;> cases c <;> cases d <;> cases x0 <;> cases x1 <;> exact ⟨rfl, rfl⟩⟩
  | _ + 6 => omega

/-- Inverting the output-space action of `symMap s`: for every `s < 72` and every pullback `emb`,
    the 4 outputs `o09F b ∘ emb` are linear combinations of `o09F j ∘ symMap s ∘ emb`. -/
theorem decode_o09F_from_symMap {X : Type} (emb : X → Vec 11) (s : Nat) (hs : s < 72) :
    ∀ f, outFam (fun b => Restriction.pull emb (o09F b)) [1, 2, 4, 8] f →
         Restriction.Aff (image (fun x => symMap s (emb x)) (outFam o09F [1, 2, 4, 8])) f := by
  let i1 := (s / 2) / 6
  let i2 := (s / 2) % 6
  have hi1 : i1 < 6 := by omega
  have hi2 : i2 < 6 := by omega
  obtain ⟨htr1, hmv1⟩ := gl2_conj_props i1 hi1
  obtain ⟨htr2, hmv2⟩ := gl2_conj_props i2 hi2
  let P1i := gl2Inv i1
  let P2i := gl2Inv i2
  let C : Family X := image (fun x => symMap s (emb x)) (outFam o09F [1, 2, 4, 8])
  have hC : ∀ j : Fin 4, Restriction.Aff C (fun x => o09F j (symMap s (emb x))) := by
    intro j
    have hmem : pow2 j.val ∈ [1, 2, 4, 8] := by match j with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => simp [pow2]
    have heq : (fun x => o09F j (symMap s (emb x))) = Restriction.pull (fun x => symMap s (emb x)) (comb4 o09F (pow2 j.val)) := by
      funext x
      match j with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [Restriction.pull, comb4, pow2, b0, b1, b2, b3]
    rw [heq]; exact .base _ ⟨comb4 o09F (pow2 j.val), ⟨pow2 j.val, hmem, rfl⟩, rfl⟩
  have hsingle : ∀ b : Fin 4, Restriction.Aff C (Restriction.pull emb (o09F b)) := by
    intro b
    have hAx_tr : ∀ z : Vec 11,
        let A : Matrix.M := ⟨z 0, z 1, z 2, z 3⟩
        let Ap : Matrix.M := ⟨xor (z 0) (z 4), xor (z 1) (z 5), xor (z 2) (z 6), xor (z 3) (z 4)⟩
        let B1 := Matrix.multiply (Matrix.multiply (gl2Mat i1) A) P1i
        let B2 := Matrix.multiply (Matrix.multiply (gl2Mat i2) Ap) P2i
        xor B1.d (xor B1.a B2.a) = B2.d ∧ xor B2.d (xor B2.a B1.a) = B1.d := by
      intro z
      dsimp only
      have h1 := htr1 ⟨z 0, z 1, z 2, z 3⟩
      have h2 := htr2 ⟨xor (z 0) (z 4), xor (z 1) (z 5), xor (z 2) (z 6), xor (z 3) (z 4)⟩
      have htrA : xor (xor (z 0) (z 4)) (xor (z 3) (z 4)) = xor (z 0) (z 3) := by
        cases z 0 <;> cases z 3 <;> cases z 4 <;> rfl
      rw [htrA] at h2
      have htrEq : xor (Matrix.multiply (Matrix.multiply (gl2Mat i1) ⟨z 0, z 1, z 2, z 3⟩) P1i).a
                       (Matrix.multiply (Matrix.multiply (gl2Mat i1) ⟨z 0, z 1, z 2, z 3⟩) P1i).d =
                   xor (Matrix.multiply (Matrix.multiply (gl2Mat i2) ⟨xor (z 0) (z 4), xor (z 1) (z 5), xor (z 2) (z 6), xor (z 3) (z 4)⟩) P2i).a
                       (Matrix.multiply (Matrix.multiply (gl2Mat i2) ⟨xor (z 0) (z 4), xor (z 1) (z 5), xor (z 2) (z 6), xor (z 3) (z 4)⟩) P2i).d :=
        h1.trans h2.symm
      generalize (Matrix.multiply (Matrix.multiply (gl2Mat i1) ⟨z 0, z 1, z 2, z 3⟩) P1i).a = a1 at htrEq ⊢
      generalize (Matrix.multiply (Matrix.multiply (gl2Mat i1) ⟨z 0, z 1, z 2, z 3⟩) P1i).d = d1 at htrEq ⊢
      generalize (Matrix.multiply (Matrix.multiply (gl2Mat i2) ⟨xor (z 0) (z 4), xor (z 1) (z 5), xor (z 2) (z 6), xor (z 3) (z 4)⟩) P2i).a = a2 at htrEq ⊢
      generalize (Matrix.multiply (Matrix.multiply (gl2Mat i2) ⟨xor (z 0) (z 4), xor (z 1) (z 5), xor (z 2) (z 6), xor (z 3) (z 4)⟩) P2i).d = d2 at htrEq ⊢
      cases a1 <;> cases d1 <;> cases a2 <;> cases d2 <;> simp_all
    have hxx : ∀ u v : Bool, xor u (xor u v) = v := by decide
    cases hsw : (s % 2 != 0)
    · -- sw = false: (0,1) -> P1(Ax), (2,3) -> P2(A'y)
      match b with
      | ⟨0, _⟩ =>
        change Restriction.Aff C (Restriction.pull emb (o09F 0))
        have heq : Restriction.pull emb (o09F 0) = fun x =>
            xor (P1i.a && o09F 0 (symMap s (emb x))) (P1i.b && o09F 1 (symMap s (emb x))) := by
          funext x
          have h := (hmv1 ⟨emb x 0, emb x 1, emb x 2, emb x 3⟩ (emb x 7) (emb x 8)).1
          simpa [Restriction.pull, o09F, symMap, symMapRaw, hsw, i1, i2, P1i] using h.symm
        rw [heq]; exact aff_lin2 P1i.a P1i.b (hC 0) (hC 1)
      | ⟨1, _⟩ =>
        change Restriction.Aff C (Restriction.pull emb (o09F 1))
        have heq : Restriction.pull emb (o09F 1) = fun x =>
            xor (P1i.c && o09F 0 (symMap s (emb x))) (P1i.d && o09F 1 (symMap s (emb x))) := by
          funext x
          have h := (hmv1 ⟨emb x 0, emb x 1, emb x 2, emb x 3⟩ (emb x 7) (emb x 8)).2
          simpa [Restriction.pull, o09F, symMap, symMapRaw, hsw, i1, i2, P1i] using h.symm
        rw [heq]; exact aff_lin2 P1i.c P1i.d (hC 0) (hC 1)
      | ⟨2, _⟩ =>
        change Restriction.Aff C (Restriction.pull emb (o09F 2))
        have heq : Restriction.pull emb (o09F 2) = fun x =>
            xor (P2i.a && o09F 2 (symMap s (emb x))) (P2i.b && o09F 3 (symMap s (emb x))) := by
          funext x
          have h := (hmv2 ⟨xor (emb x 0) (emb x 4), xor (emb x 1) (emb x 5),
                           xor (emb x 2) (emb x 6), xor (emb x 3) (emb x 4)⟩ (emb x 9) (emb x 10)).1
          have ht := (hAx_tr (emb x)).1
          simpa [Restriction.pull, o09F, symMap, symMapRaw, hsw, i1, i2, P1i, P2i, hxx, ht] using h.symm
        rw [heq]; exact aff_lin2 P2i.a P2i.b (hC 2) (hC 3)
      | ⟨3, _⟩ =>
        change Restriction.Aff C (Restriction.pull emb (o09F 3))
        have heq : Restriction.pull emb (o09F 3) = fun x =>
            xor (P2i.c && o09F 2 (symMap s (emb x))) (P2i.d && o09F 3 (symMap s (emb x))) := by
          funext x
          have h := (hmv2 ⟨xor (emb x 0) (emb x 4), xor (emb x 1) (emb x 5),
                           xor (emb x 2) (emb x 6), xor (emb x 3) (emb x 4)⟩ (emb x 9) (emb x 10)).2
          have ht := (hAx_tr (emb x)).1
          simpa [Restriction.pull, o09F, symMap, symMapRaw, hsw, i1, i2, P1i, P2i, hxx, ht] using h.symm
        rw [heq]; exact aff_lin2 P2i.c P2i.d (hC 2) (hC 3)
    · -- sw = true: (0,1) -> P2(A'y), (2,3) -> P1(Ax)
      match b with
      | ⟨0, _⟩ =>
        change Restriction.Aff C (Restriction.pull emb (o09F 0))
        have heq : Restriction.pull emb (o09F 0) = fun x =>
            xor (P1i.a && o09F 2 (symMap s (emb x))) (P1i.b && o09F 3 (symMap s (emb x))) := by
          funext x
          have h := (hmv1 ⟨emb x 0, emb x 1, emb x 2, emb x 3⟩ (emb x 7) (emb x 8)).1
          have ht := (hAx_tr (emb x)).2
          simpa [Restriction.pull, o09F, symMap, symMapRaw, hsw, i1, i2, P1i, P2i, hxx, ht] using h.symm
        rw [heq]; exact aff_lin2 P1i.a P1i.b (hC 2) (hC 3)
      | ⟨1, _⟩ =>
        change Restriction.Aff C (Restriction.pull emb (o09F 1))
        have heq : Restriction.pull emb (o09F 1) = fun x =>
            xor (P1i.c && o09F 2 (symMap s (emb x))) (P1i.d && o09F 3 (symMap s (emb x))) := by
          funext x
          have h := (hmv1 ⟨emb x 0, emb x 1, emb x 2, emb x 3⟩ (emb x 7) (emb x 8)).2
          have ht := (hAx_tr (emb x)).2
          simpa [Restriction.pull, o09F, symMap, symMapRaw, hsw, i1, i2, P1i, P2i, hxx, ht] using h.symm
        rw [heq]; exact aff_lin2 P1i.c P1i.d (hC 2) (hC 3)
      | ⟨2, _⟩ =>
        change Restriction.Aff C (Restriction.pull emb (o09F 2))
        have heq : Restriction.pull emb (o09F 2) = fun x =>
            xor (P2i.a && o09F 0 (symMap s (emb x))) (P2i.b && o09F 1 (symMap s (emb x))) := by
          funext x
          have h := (hmv2 ⟨xor (emb x 0) (emb x 4), xor (emb x 1) (emb x 5),
                           xor (emb x 2) (emb x 6), xor (emb x 3) (emb x 4)⟩ (emb x 9) (emb x 10)).1
          simpa [Restriction.pull, o09F, symMap, symMapRaw, hsw, i1, i2, P2i] using h.symm
        rw [heq]; exact aff_lin2 P2i.a P2i.b (hC 0) (hC 1)
      | ⟨3, _⟩ =>
        change Restriction.Aff C (Restriction.pull emb (o09F 3))
        have heq : Restriction.pull emb (o09F 3) = fun x =>
            xor (P2i.c && o09F 0 (symMap s (emb x))) (P2i.d && o09F 1 (symMap s (emb x))) := by
          funext x
          have h := (hmv2 ⟨xor (emb x 0) (emb x 4), xor (emb x 1) (emb x 5),
                           xor (emb x 2) (emb x 6), xor (emb x 3) (emb x 4)⟩ (emb x 9) (emb x 10)).2
          simpa [Restriction.pull, o09F, symMap, symMapRaw, hsw, i1, i2, P2i] using h.symm
        rw [heq]; exact aff_lin2 P2i.c P2i.d (hC 0) (hC 1)
  rintro f ⟨g, hg, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · have : comb4 (fun b => Restriction.pull emb (o09F b)) 1 = Restriction.pull emb (o09F 0) :=
      funext (fun x => by simp [comb4, b0, b1, b2, b3])
    rw [this]; exact hsingle 0
  · have : comb4 (fun b => Restriction.pull emb (o09F b)) 2 = Restriction.pull emb (o09F 1) :=
      funext (fun x => by simp [comb4, b0, b1, b2, b3])
    rw [this]; exact hsingle 1
  · have : comb4 (fun b => Restriction.pull emb (o09F b)) 4 = Restriction.pull emb (o09F 2) :=
      funext (fun x => by simp [comb4, b0, b1, b2, b3])
    rw [this]; exact hsingle 2
  · have : comb4 (fun b => Restriction.pull emb (o09F b)) 8 = Restriction.pull emb (o09F 3) :=
      funext (fun x => by simp [comb4, b0, b1, b2, b3])
    rw [this]; exact hsingle 3

/-! ### 5. First-Gate Peeling, 7-Core Closure, and Pure-Algebra Oracle Kills -/

private theorem aff_dotVec_emb {n : Nat} {X : Type} {K : Family X} (emb : X → Vec n)
    (hemb : ∀ i : Fin n, Restriction.Aff K (fun x => emb x i)) (w : Nat) :
    Restriction.Aff K (fun x => dotVec n w (emb x)) := by
  unfold dotVec
  have haux : ∀ (L : List (Fin n)),
      Restriction.Aff K (fun x => L.foldr (fun i acc => xor (bit11 w i.val && emb x i) acc) false) := by
    intro L; induction L with
    | nil => exact .konst false
    | cons i is ih =>
      simp only [List.foldr_cons]
      exact .add (aff_scale_const (bit11 w i.val) (hemb i)) ih
  exact haux (List.finRange n)

private theorem peel_degenerate {n : Nat} {k : Nat} {T : Family (Vec n)}
    {wu wv : Nat} {cu cv : Bool}
    (hdeg : wu = 0 ∨ wv = 0 ∨ wu = wv)
    (rest : Restriction.Program k
      (fun g => rawInputs n g ∨ g = mul (fun x => xor cu (dotVec n wu x)) (fun x => xor cv (dotVec n wv x))) T) :
    Restriction.Program k (rawInputs n) T := by
  have hmul_aff : Restriction.Aff (rawInputs n)
      (mul (fun x => xor cu (dotVec n wu x)) (fun x => xor cv (dotVec n wv x))) := by
    have hu : Restriction.Aff (rawInputs n) (fun x => xor cu (dotVec n wu x)) :=
      .add (.konst cu) (aff_dotVec_emb id (fun i => .base _ ⟨i, rfl⟩) wu)
    have hv : Restriction.Aff (rawInputs n) (fun x => xor cv (dotVec n wv x)) :=
      .add (.konst cv) (aff_dotVec_emb id (fun i => .base _ ⟨i, rfl⟩) wv)
    rcases hdeg with rfl | rfl | rfl
    · have h0 : ∀ x, dotVec n 0 x = false := fun x => by
        unfold dotVec
        have haux : ∀ (L : List (Fin n)), L.foldr (fun i acc => xor (bit11 0 i.val && x i) acc) false = false := by
          intro L; induction L with
          | nil => rfl
          | cons i is ih =>
            have hb : bit11 0 i.val = false := by
              match i.val with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl | _ + 11 => rfl
            rw [List.foldr_cons, hb, Bool.false_and, Bool.false_xor, ih]
        exact haux (List.finRange n)
      have heq : mul (fun x => xor cu (dotVec n 0 x)) (fun x => xor cv (dotVec n wv x)) =
          fun x => cu && xor cv (dotVec n wv x) := funext (fun x => by simp [mul, h0])
      rw [heq]; exact aff_scale_const cu hv
    · have h0 : ∀ x, dotVec n 0 x = false := fun x => by
        unfold dotVec
        have haux : ∀ (L : List (Fin n)), L.foldr (fun i acc => xor (bit11 0 i.val && x i) acc) false = false := by
          intro L; induction L with
          | nil => rfl
          | cons i is ih =>
            have hb : bit11 0 i.val = false := by
              match i.val with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl | _ + 11 => rfl
            rw [List.foldr_cons, hb, Bool.false_and, Bool.false_xor, ih]
        exact haux (List.finRange n)
      have heq : mul (fun x => xor cu (dotVec n wu x)) (fun x => xor cv (dotVec n 0 x)) =
          fun x => cv && xor cu (dotVec n wu x) := funext (fun x => by simp [mul, h0, Bool.and_comm])
      rw [heq]; exact aff_scale_const cv hu
    · by_cases hcc : cu = cv
      · subst hcc
        have heq : mul (fun x => xor cu (dotVec n wu x)) (fun x => xor cu (dotVec n wu x)) =
            fun x => xor cu (dotVec n wu x) := funext (fun x => by simp [mul])
        rw [heq]; exact hu
      · have heq : mul (fun x => xor cu (dotVec n wu x)) (fun x => xor cv (dotVec n wu x)) =
            fun _ => false := funext (fun x => by
          simp only [mul]
          cases cu <;> cases cv <;> cases dotVec n wu x <;> simp_all)
        rw [heq]; exact .konst false
  have hp := programPull rest id (C := rawInputs n) (by
    rintro f (hf | rfl)
    · exact .base f hf
    · exact hmul_aff)
  exact decode hp (fun f hf => .base f ⟨f, hf, rfl⟩)

private theorem peel_on_hyperplane {n : Nat} (hn : n ≤ 11) {X : Type} {K : Family X} {k : Nat}
    {T : Family (Vec n)} {wu wv : Nat} {cu cv : Bool}
    (emb : X → Vec n)
    (hemb : ∀ i : Fin n, Restriction.Aff K (fun x => emb x i))
    (c : Bool)
    (hconst : (∀ x, dotVec n wu (emb x) = c) ∨
              (∀ x, dotVec n wv (emb x) = c) ∨
              (∀ x, dotVec n (xor11 wu wv) (emb x) = c))
    (rest : Restriction.Program k
      (fun g => rawInputs n g ∨ g = mul (fun x => xor cu (dotVec n wu x)) (fun x => xor cv (dotVec n wv x))) T) :
    Restriction.Program k K (image emb T) := by
  have hu : Restriction.Aff K (fun x => xor cu (dotVec n wu (emb x))) :=
    .add (.konst cu) (aff_dotVec_emb emb hemb wu)
  have hv : Restriction.Aff K (fun x => xor cv (dotVec n wv (emb x))) :=
    .add (.konst cv) (aff_dotVec_emb emb hemb wv)
  have hmul : Restriction.Aff K (Restriction.pull emb
      (mul (fun x => xor cu (dotVec n wu x)) (fun x => xor cv (dotVec n wv x)))) := by
    rcases hconst with h1 | h2 | h3
    · have heq : Restriction.pull emb (mul (fun x => xor cu (dotVec n wu x)) (fun x => xor cv (dotVec n wv x))) =
          fun x => (xor cu c) && xor cv (dotVec n wv (emb x)) :=
        funext (fun x => by simp [Restriction.pull, mul, h1 x])
      rw [heq]; exact aff_scale_const (xor cu c) hv
    · have heq : Restriction.pull emb (mul (fun x => xor cu (dotVec n wu x)) (fun x => xor cv (dotVec n wv x))) =
          fun x => (xor cv c) && xor cu (dotVec n wu (emb x)) :=
        funext (fun x => by simp [Restriction.pull, mul, h2 x, Bool.and_comm])
      rw [heq]; exact aff_scale_const (xor cv c) hu
    · have hrel : ∀ x, dotVec n wv (emb x) = xor (dotVec n wu (emb x)) c := by
        intro x
        have h := h3 x
        rw [dotVec_xor11_left n hn] at h
        generalize dotVec n wu (emb x) = a at h ⊢
        generalize dotVec n wv (emb x) = b at h ⊢
        cases a <;> cases b <;> cases c <;> simp_all
      cases hd : xor cu (xor cv c)
      · have heq : Restriction.pull emb (mul (fun x => xor cu (dotVec n wu x)) (fun x => xor cv (dotVec n wv x))) =
            fun x => xor cu (dotVec n wu (emb x)) := by
          funext x; simp only [Restriction.pull, mul, hrel x]
          generalize dotVec n wu (emb x) = a
          cases cu <;> cases cv <;> cases c <;> cases a <;> simp_all
        rw [heq]; exact hu
      · have heq : Restriction.pull emb (mul (fun x => xor cu (dotVec n wu x)) (fun x => xor cv (dotVec n wv x))) =
            fun _ => false := by
          funext x; simp only [Restriction.pull, mul, hrel x]
          generalize dotVec n wu (emb x) = a
          cases cu <;> cases cv <;> cases c <;> cases a <;> simp_all
        rw [heq]; exact .konst false
  exact programPull rest emb (C := K) (by
    rintro f (⟨i, rfl⟩ | rfl)
    · exact hemb i
    · exact hmul)

/-- 7-core closure: the only 2-planes contained in `{9, 128, 256, 384, 512, 1024, 1536}` are
    the `x`-plane `{128, 256, 384}` and the `y`-plane `{512, 1024, 1536}`. -/
private theorem seven_core_closed (u v : Nat)
    (hu : u ∈ [9, 128, 256, 384, 512, 1024, 1536])
    (hv : v ∈ [9, 128, 256, 384, 512, 1024, 1536])
    (hne : u ≠ v)
    (huv : xor11 u v ∈ [9, 128, 256, 384, 512, 1024, 1536]) :
    (u ∈ [128, 256, 384] ∧ v ∈ [128, 256, 384]) ∨
    (u ∈ [512, 1024, 1536] ∧ v ∈ [512, 1024, 1536]) := by
  have hdec : ∀ a ∈ [9, 128, 256, 384, 512, 1024, 1536],
      ∀ b ∈ [9, 128, 256, 384, 512, 1024, 1536],
        a ≠ b → xor11 a b ∈ [9, 128, 256, 384, 512, 1024, 1536] →
        (a ∈ [128, 256, 384] ∧ b ∈ [128, 256, 384]) ∨
        (a ∈ [512, 1024, 1536] ∧ b ∈ [512, 1024, 1536]) := by decide
  exact hdec u hu v hv hne huv

/-- Free oracle of `(x0, x1)` on `Vec 11`. -/
def o09WithXOracle : Family (Vec 11) :=
  fun f => rawInputs 11 f ∨ ∃ φ : Bool × Bool → Bool, f = fun z => φ (z 7, z 8)

/-- **Pure-Algebra `x`-Oracle Kill (`3 + 4 = 7`):**
    Even with an arbitrary free oracle `φ(x0, x1)`, computing `(A x, A' y)` on `tr(A) = tr(A')`
    requires at least `7` unrestricted AND gates! -/
theorem kill_x_oracle {k : Nat}
    (p : Restriction.Program k o09WithXOracle (outFam o09F [1, 2, 4, 8])) : 7 ≤ k := by
  -- Public variables U1 = (a', b', c', d', x0, x1, y0, y1); private Bits 3 = (a, b, c) with d = a ⊕ a' ⊕ d'.
  let U1 := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool
  let K1 : Family U1 := fun g =>
    g = (fun u => u.1) ∨ g = (fun u => u.2.1) ∨ g = (fun u => u.2.2.1) ∨ g = (fun u => u.2.2.2.1) ∨
    g = (fun u => u.2.2.2.2.1) ∨ g = (fun u => u.2.2.2.2.2.1) ∨
    g = (fun u => u.2.2.2.2.2.2.1) ∨ g = (fun u => u.2.2.2.2.2.2.2) ∨
    ∃ φ : Bool × Bool → Bool, g = fun u => φ (u.2.2.2.2.1, u.2.2.2.2.2.1)
  let emb1 : U1 × Bits 3 → Vec 11 := fun ⟨⟨a', b', c', d', x0, x1, y0, y1⟩, ⟨a, b, c, ()⟩⟩ i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
    | ⟨3, _⟩ => xor a (xor a' d')
    | ⟨4, _⟩ => xor a a'
    | ⟨5, _⟩ => xor b b'
    | ⟨6, _⟩ => xor c c'
    | ⟨7, _⟩ => x0
    | ⟨8, _⟩ => x1
    | ⟨9, _⟩ => y0
    | ⟨10, _⟩ => y1
  have hp1 : Restriction.Program k (Mixed 3 K1) (image emb1 (outFam o09F [1, 2, 4, 8])) := by
    apply programPull p emb1 (C := Mixed 3 K1)
    rintro f (⟨i, rfl⟩ | ⟨φ, rfl⟩)
    · match i with
      | ⟨0, _⟩ => exact .base _ ⟨fun _ => false, (true, false, false, ()), .const false,
          funext (fun ⟨_, ⟨a, b, c, ()⟩⟩ => by simp only [Restriction.pull, emb1, mix, dot]; cases a <;> rfl)⟩
      | ⟨1, _⟩ => exact .base _ ⟨fun _ => false, (false, true, false, ()), .const false,
          funext (fun ⟨_, ⟨a, b, c, ()⟩⟩ => by simp only [Restriction.pull, emb1, mix, dot]; cases b <;> rfl)⟩
      | ⟨2, _⟩ => exact .base _ ⟨fun _ => false, (false, false, true, ()), .const false,
          funext (fun ⟨_, ⟨a, b, c, ()⟩⟩ => by simp only [Restriction.pull, emb1, mix, dot]; cases c <;> rfl)⟩
      | ⟨3, _⟩ => exact .base _ ⟨fun u => xor u.1 u.2.2.2.1, (true, false, false, ()),
          .add (.signal (Or.inl rfl)) (.signal (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
          funext (fun ⟨⟨a', b', c', d', x0, x1, y0, y1⟩, ⟨a, b, c, ()⟩⟩ => by
            simp only [Restriction.pull, emb1, mix, dot]; cases a <;> cases a' <;> cases d' <;> rfl)⟩
      | ⟨4, _⟩ => exact .base _ ⟨fun u => u.1, (true, false, false, ()), .signal (Or.inl rfl),
          funext (fun ⟨⟨a', b', c', d', x0, x1, y0, y1⟩, ⟨a, b, c, ()⟩⟩ => by
            simp only [Restriction.pull, emb1, mix, dot]; cases a <;> cases a' <;> rfl)⟩
      | ⟨5, _⟩ => exact .base _ ⟨fun u => u.2.1, (false, true, false, ()), .signal (Or.inr (Or.inl rfl)),
          funext (fun ⟨⟨a', b', c', d', x0, x1, y0, y1⟩, ⟨a, b, c, ()⟩⟩ => by
            simp only [Restriction.pull, emb1, mix, dot]; cases b <;> cases b' <;> rfl)⟩
      | ⟨6, _⟩ => exact .base _ ⟨fun u => u.2.2.1, (false, false, true, ()), .signal (Or.inr (Or.inr (Or.inl rfl))),
          funext (fun ⟨⟨a', b', c', d', x0, x1, y0, y1⟩, ⟨a, b, c, ()⟩⟩ => by
            simp only [Restriction.pull, emb1, mix, dot]; cases c <;> cases c' <;> rfl)⟩
      | ⟨7, _⟩ => exact .base _ ⟨fun u => u.2.2.2.2.1, zero 3, .signal (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
          funext (fun ⟨⟨a', b', c', d', x0, x1, y0, y1⟩, _⟩ => by simp [Restriction.pull, emb1, mix, dot_zero])⟩
      | ⟨8, _⟩ => exact .base _ ⟨fun u => u.2.2.2.2.2.1, zero 3, .signal (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
          funext (fun ⟨⟨a', b', c', d', x0, x1, y0, y1⟩, _⟩ => by simp [Restriction.pull, emb1, mix, dot_zero])⟩
      | ⟨9, _⟩ => exact .base _ ⟨fun u => u.2.2.2.2.2.2.1, zero 3, .signal (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))),
          funext (fun ⟨⟨a', b', c', d', x0, x1, y0, y1⟩, _⟩ => by simp [Restriction.pull, emb1, mix, dot_zero])⟩
      | ⟨10, _⟩ => exact .base _ ⟨fun u => u.2.2.2.2.2.2.2, zero 3, .signal (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))),
          funext (fun ⟨⟨a', b', c', d', x0, x1, y0, y1⟩, _⟩ => by simp [Restriction.pull, emb1, mix, dot_zero])⟩
    · exact .base _ ⟨fun u => φ (u.2.2.2.2.1, u.2.2.2.2.2.1), zero 3,
        .signal (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨φ, rfl⟩)))))))),
        funext (fun ⟨⟨a', b', c', d', x0, x1, y0, y1⟩, _⟩ => by simp [Restriction.pull, emb1, mix, dot_zero])⟩
  let t0 : (U1 → Bool) × (U1 → Bits 3) := (fun _ => false, fun u => (u.2.2.2.2.1, u.2.2.2.2.2.1, false, ()))
  let t1 : (U1 → Bool) × (U1 → Bits 3) := (fun u => xor u.1 u.2.2.2.1 && u.2.2.2.2.2.1, fun u => (u.2.2.2.2.2.1, false, u.2.2.2.2.1, ()))
  let out2 : U1 → Bool := fun u => xor (u.1 && u.2.2.2.2.2.2.1) (u.2.1 && u.2.2.2.2.2.2.2)
  let out3 : U1 → Bool := fun u => xor (u.2.2.1 && u.2.2.2.2.2.2.1) (u.2.2.2.1 && u.2.2.2.2.2.2.2)
  let outs : List (U1 × Bits 3 → Bool) :=
    [fun q => target 3 t0.1 t0.2 q.1 q.2,
     fun q => target 3 t1.1 t1.2 q.1 q.2,
     fun q => out2 q.1,
     fun q => out3 q.1]
  have hp_outs : Restriction.Program k (Mixed 3 K1) (fun f => f ∈ outs) := by
    apply decode hp1
    intro f hf
    simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine .base _ ⟨comb4 o09F 1, ⟨1, by simp, rfl⟩, funext (fun ⟨⟨a',b',c',d',x0,x1,y0,y1⟩, ⟨a,b,c,()⟩⟩ => ?_)⟩
      simp [Restriction.pull, comb4, o09F, emb1, b0, b1, b2, b3, target, t0, dot]; cases a <;> cases b <;> cases x0 <;> cases x1 <;> rfl
    · refine .base _ ⟨comb4 o09F 2, ⟨2, by simp, rfl⟩, funext (fun ⟨⟨a',b',c',d',x0,x1,y0,y1⟩, ⟨a,b,c,()⟩⟩ => ?_)⟩
      simp [Restriction.pull, comb4, o09F, emb1, b0, b1, b2, b3, target, t1, dot]
      cases a <;> cases c <;> cases a' <;> cases d' <;> cases x0 <;> cases x1 <;> rfl
    · refine .base _ ⟨comb4 o09F 4, ⟨4, by simp, rfl⟩, funext (fun ⟨⟨a',b',c',d',x0,x1,y0,y1⟩, ⟨a,b,c,()⟩⟩ => ?_)⟩
      simp only [Restriction.pull, comb4, o09F, emb1, b0, b1, b2, b3, out2]
      cases a <;> cases b <;> cases a' <;> cases b' <;> cases y0 <;> cases y1 <;> rfl
    · refine .base _ ⟨comb4 o09F 8, ⟨8, by simp, rfl⟩, funext (fun ⟨⟨a',b',c',d',x0,x1,y0,y1⟩, ⟨a,b,c,()⟩⟩ => ?_)⟩
      simp only [Restriction.pull, comb4, o09F, emb1, b0, b1, b2, b3, out3]
      cases a <;> cases c <;> cases a' <;> cases c' <;> cases d' <;> cases y0 <;> cases y1 <;> rfl
  have hind : MultiIndep 3 [t0, t1] := by
    rintro ⟨v0, v1, v2, ⟨⟩⟩ hne
    let u0 : U1 := (false, false, false, false, false, false, false, false)
    cases v0 with
    | true => exact ⟨t0, .head _, u0, (false, false, false, false, true, false, false, false), by simp [t0, u0, dot]⟩
    | false =>
      cases v1 with
      | true => exact ⟨t0, .head _, u0, (false, false, false, false, false, true, false, false), by simp [t0, u0, dot]⟩
      | false =>
        cases v2 with
        | true => exact ⟨t1, .tail _ (.head _), u0, (false, false, false, false, true, false, false, false), by simp [t1, u0, dot]⟩
        | false => exact False.elim (hne rfl)
  obtain ⟨r1, _, hr1, pr1⟩ := eliminate_multi k 3 K1 [t0, t1] hind outs
    (by intro tc htc; simp only [List.mem_cons, List.not_mem_nil, or_false] at htc; rcases htc with rfl | rfl <;> simp [outs])
    (program_to_pv hp_outs)
  -- Step 2: set (x0, x1) := (false, false), collapsing oracle(x0, x1) to constants, and invoke shared_row_vec_batch_lower 1 (≥ 4).
  let emb2 : SharedRowVecDom 1 → U1 := fun z => (z.a 0, z.b 0, z.c, z.d, false, false, z.x0 0, z.x1 0)
  have pr1_prog := pv_to_program pr1
  have hp2 : Restriction.Program r1 (sharedRowVecInputs 1) (sharedRowVecOutputs 1) := by
    have hp := programPull pr1_prog emb2 (C := sharedRowVecInputs 1) (by
      rintro f (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨φ, rfl⟩)
      · exact .base _ (Or.inr ⟨0, Or.inl rfl⟩)
      · exact .base _ (Or.inr ⟨0, Or.inr (Or.inl rfl)⟩)
      · exact .base _ (Or.inl ⟨Prod.fst, rfl⟩)
      · exact .base _ (Or.inl ⟨Prod.snd, rfl⟩)
      · exact .konst false
      · exact .konst false
      · exact .base _ (Or.inr ⟨0, Or.inr (Or.inr (Or.inl rfl))⟩)
      · exact .base _ (Or.inr ⟨0, Or.inr (Or.inr (Or.inr rfl))⟩)
      · exact .konst (φ (false, false)))
    apply decode hp
    rintro f ⟨i, hi⟩
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    rcases hi with rfl | rfl
    · exact .base _ ⟨out2, List.mem_map.mpr ⟨fun q => out2 q.1, .tail _ (.tail _ (.head _)), rfl⟩, rfl⟩
    · exact .base _ ⟨out3, List.mem_map.mpr ⟨fun q => out3 q.1, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩, rfl⟩
  have h4 := shared_row_vec_batch_lower 1 hp2
  omega

private theorem finRange_10 :
    List.finRange 10 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩,
      ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩] := by decide

/-- Free oracle of `(y0, y1)` = `(y 8, y 9)` on the 10-bit depth-1 restriction `w1 ∈ {7, 135}`. -/
def rep1WithYOracle : Family (Vec 10) :=
  fun f => rawInputs 10 f ∨ ∃ φ : Bool × Bool → Bool, f = fun y => φ (y 8, y 9)

/-- **Pure-Algebra `y`-Oracle Kill on Depth-1 Representatives `w1 ∈ {7, 135}` (`3 + 3 = 6`):**
    Even with an arbitrary free oracle `φ(y0, y1)`, computing `(A x, A' y)` on
    `a ⊕ b ⊕ c ⊕ (flag && x0) = c1` requires at least `6` unrestricted AND gates! -/
theorem kill_y_oracle_on_rep1 (flag c1 : Bool) {k : Nat}
    (p : Restriction.Program k rep1WithYOracle
      (outFam (fun b => Restriction.pull (restrictEmb 11 (if flag then 135 else 7) c1) (o09F b)) [1, 2, 4, 8])) :
    6 ≤ k := by
  let w1 := if flag then 135 else 7
  have hw1_eval : ∀ (y : Vec 10),
      restrictEmb 11 w1 c1 y 0 = xor c1 (xor (y 0) (xor (y 1) (flag && y 6))) ∧
      (∀ j : Fin 10, restrictEmb 11 w1 c1 y ⟨j.val + 1, by omega⟩ = y j) := by
    intro y
    refine ⟨?_, ?_⟩
    · have hfold10 : ∀ w : Nat,
          (List.finRange 10).foldr (fun b acc => xor (bit11 w (idxSkip 0 b.val) && y b) acc) false =
          xor (bit11 w 1 && y 0) (xor (bit11 w 2 && y 1) (xor (bit11 w 3 && y 2)
          (xor (bit11 w 4 && y 3) (xor (bit11 w 5 && y 4) (xor (bit11 w 6 && y 5)
          (xor (bit11 w 7 && y 6) (xor (bit11 w 8 && y 7) (xor (bit11 w 9 && y 8)
              (bit11 w 10 && y 9))))))))) := fun w => by
        rw [finRange_10]; simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]; rfl
      cases flag <;>
      · dsimp only [w1, restrictEmb]
        change xor c1 ((List.finRange 10).foldr (fun b acc => xor (bit11 _ (idxSkip 0 b.val) && y b) acc) false) = _
        rw [hfold10]
        simp [bit11, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
    · intro j
      have hctz : ctz11 w1 = 0 := by cases flag <;> decide
      dsimp only [restrictEmb]
      split
      · rename_i hlt; omega
      · split
        · rfl
        · rename_i hgt; omega
  -- Step 1: Public U1 = (b, c, d, x0, x1, y0, y1), Private Bits 3 = (al, be, ga) = (y 3, y 4, y 5).
  let U1 := Bool × Bool × Bool × Bool × Bool × Bool × Bool
  let K1 : Family U1 := fun g =>
    g = (fun u => u.1) ∨ g = (fun u => u.2.1) ∨ g = (fun u => u.2.2.1) ∨
    g = (fun u => u.2.2.2.1) ∨ g = (fun u => u.2.2.2.2.1) ∨
    g = (fun u => u.2.2.2.2.2.1) ∨ g = (fun u => u.2.2.2.2.2.2) ∨
    ∃ φ : Bool × Bool → Bool, g = fun u => φ (u.2.2.2.2.2.1, u.2.2.2.2.2.2)
  let emb1 : U1 × Bits 3 → Vec 10 := fun ⟨⟨b, c, d, x0, x1, y0, y1⟩, ⟨al, be, ga, ()⟩⟩ i =>
    match i with
    | ⟨0, _⟩ => b
    | ⟨1, _⟩ => c
    | ⟨2, _⟩ => d
    | ⟨3, _⟩ => al
    | ⟨4, _⟩ => be
    | ⟨5, _⟩ => ga
    | ⟨6, _⟩ => x0
    | ⟨7, _⟩ => x1
    | ⟨8, _⟩ => y0
    | ⟨9, _⟩ => y1
  have hp1 := programPull p emb1 (C := Mixed 3 K1) (by
    rintro f (⟨i, rfl⟩ | ⟨φ, rfl⟩)
    · match i with
      | ⟨0, _⟩ => exact .base _ ⟨fun u => u.1, zero 3, .signal (Or.inl rfl),
          funext (fun ⟨⟨b,c,d,x0,x1,y0,y1⟩, _⟩ => by simp [Restriction.pull, emb1, mix, dot_zero])⟩
      | ⟨1, _⟩ => exact .base _ ⟨fun u => u.2.1, zero 3, .signal (Or.inr (Or.inl rfl)),
          funext (fun ⟨⟨b,c,d,x0,x1,y0,y1⟩, _⟩ => by simp [Restriction.pull, emb1, mix, dot_zero])⟩
      | ⟨2, _⟩ => exact .base _ ⟨fun u => u.2.2.1, zero 3, .signal (Or.inr (Or.inr (Or.inl rfl))),
          funext (fun ⟨⟨b,c,d,x0,x1,y0,y1⟩, _⟩ => by simp [Restriction.pull, emb1, mix, dot_zero])⟩
      | ⟨3, _⟩ => exact .base _ ⟨fun _ => false, (true, false, false, ()), .const false,
          funext (fun ⟨_, ⟨al,be,ga,()⟩⟩ => by simp only [Restriction.pull, emb1, mix, dot]; cases al <;> rfl)⟩
      | ⟨4, _⟩ => exact .base _ ⟨fun _ => false, (false, true, false, ()), .const false,
          funext (fun ⟨_, ⟨al,be,ga,()⟩⟩ => by simp only [Restriction.pull, emb1, mix, dot]; cases be <;> rfl)⟩
      | ⟨5, _⟩ => exact .base _ ⟨fun _ => false, (false, false, true, ()), .const false,
          funext (fun ⟨_, ⟨al,be,ga,()⟩⟩ => by simp only [Restriction.pull, emb1, mix, dot]; cases ga <;> rfl)⟩
      | ⟨6, _⟩ => exact .base _ ⟨fun u => u.2.2.2.1, zero 3, .signal (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
          funext (fun ⟨⟨b,c,d,x0,x1,y0,y1⟩, _⟩ => by simp [Restriction.pull, emb1, mix, dot_zero])⟩
      | ⟨7, _⟩ => exact .base _ ⟨fun u => u.2.2.2.2.1, zero 3, .signal (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
          funext (fun ⟨⟨b,c,d,x0,x1,y0,y1⟩, _⟩ => by simp [Restriction.pull, emb1, mix, dot_zero])⟩
      | ⟨8, _⟩ => exact .base _ ⟨fun u => u.2.2.2.2.2.1, zero 3, .signal (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
          funext (fun ⟨⟨b,c,d,x0,x1,y0,y1⟩, _⟩ => by simp [Restriction.pull, emb1, mix, dot_zero])⟩
      | ⟨9, _⟩ => exact .base _ ⟨fun u => u.2.2.2.2.2.2, zero 3, .signal (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))),
          funext (fun ⟨⟨b,c,d,x0,x1,y0,y1⟩, _⟩ => by simp [Restriction.pull, emb1, mix, dot_zero])⟩
    · exact .base _ ⟨fun u => φ (u.2.2.2.2.2.1, u.2.2.2.2.2.2), zero 3,
        .signal (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨φ, rfl⟩))))))),
        funext (fun ⟨⟨b,c,d,x0,x1,y0,y1⟩, _⟩ => by simp [Restriction.pull, emb1, mix, dot_zero])⟩)
  let aOf (u : U1) : Bool := xor c1 (xor u.1 (xor u.2.1 (flag && u.2.2.2.1)))
  let out0 : U1 → Bool := fun u => xor (aOf u && u.2.2.2.1) (u.1 && u.2.2.2.2.1)
  let out1 : U1 → Bool := fun u => xor (u.2.1 && u.2.2.2.1) (u.2.2.1 && u.2.2.2.2.1)
  let t2 : (U1 → Bool) × (U1 → Bits 3) :=
    (fun u => xor (aOf u && u.2.2.2.2.2.1) (u.1 && u.2.2.2.2.2.2),
     fun u => (u.2.2.2.2.2.1, u.2.2.2.2.2.2, false, ()))
  let t3 : (U1 → Bool) × (U1 → Bits 3) :=
    (fun u => xor (u.2.1 && u.2.2.2.2.2.1) (u.2.2.1 && u.2.2.2.2.2.2),
     fun u => (u.2.2.2.2.2.2, false, u.2.2.2.2.2.1, ()))
  let outs1 : List (U1 × Bits 3 → Bool) :=
    [fun q => target 3 t2.1 t2.2 q.1 q.2,
     fun q => target 3 t3.1 t3.2 q.1 q.2,
     fun q => out0 q.1,
     fun q => out1 q.1]
  have hp1_outs : Restriction.Program k (Mixed 3 K1) (fun f => f ∈ outs1) := by
    have h01 : ((0 : Nat) == 1) = false := rfl
    apply decode hp1
    intro f hf
    simp only [outs1, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine .base _ ⟨_, ⟨4, by simp, rfl⟩, funext (fun ⟨⟨b,c,d,x0,x1,y0,y1⟩, ⟨al,be,ga,()⟩⟩ => ?_)⟩
      have he := hw1_eval (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,())))
      have h0 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 0 = xor c1 (xor b (xor c (flag && x0))) := he.1
      have h1 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 1 = b := he.2 0
      have h4 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 4 = al := he.2 3
      have h5 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 5 = be := he.2 4
      have h9 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 9 = y0 := he.2 8
      have h10 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 10 = y1 := he.2 9
      change _ = comb4 (fun j => o09F j ∘ restrictEmb 11 w1 c1) 4 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,())))
      simp only [comb4, Function.comp_apply, o09F, b0, b1, b2, b3, Nat.reduceMod, Nat.reduceDiv,
                 beq_self_eq_true, h01, Bool.false_and, Bool.true_and, Bool.xor_false, Bool.false_xor]
      rw [h0, h1, h4, h5, h9, h10]
      simp only [target, t2, aOf, dot, Bool.false_and, Bool.xor_false]
      generalize xor c1 (xor b (xor c (flag && x0))) = aa
      cases aa <;> cases b <;> cases al <;> cases be <;> cases y0 <;> cases y1 <;> rfl
    · refine .base _ ⟨_, ⟨8, by simp, rfl⟩, funext (fun ⟨⟨b,c,d,x0,x1,y0,y1⟩, ⟨al,be,ga,()⟩⟩ => ?_)⟩
      have he := hw1_eval (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,())))
      have h2 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 2 = c := he.2 1
      have h3 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 3 = d := he.2 2
      have h4 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 4 = al := he.2 3
      have h6 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 6 = ga := he.2 5
      have h9 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 9 = y0 := he.2 8
      have h10 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 10 = y1 := he.2 9
      change _ = comb4 (fun j => o09F j ∘ restrictEmb 11 w1 c1) 8 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,())))
      simp only [comb4, Function.comp_apply, o09F, b0, b1, b2, b3, Nat.reduceMod, Nat.reduceDiv,
                 beq_self_eq_true, h01, Bool.false_and, Bool.true_and, Bool.xor_false, Bool.false_xor]
      rw [h2, h3, h4, h6, h9, h10]
      simp only [target, t3, dot, Bool.false_and, Bool.xor_false]
      cases c <;> cases d <;> cases al <;> cases ga <;> cases y0 <;> cases y1 <;> rfl
    · refine .base _ ⟨_, ⟨1, by simp, rfl⟩, funext (fun ⟨⟨b,c,d,x0,x1,y0,y1⟩, ⟨al,be,ga,()⟩⟩ => ?_)⟩
      have he := hw1_eval (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,())))
      have h0 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 0 = xor c1 (xor b (xor c (flag && x0))) := he.1
      have h1 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 1 = b := he.2 0
      have h7 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 7 = x0 := he.2 6
      have h8 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 8 = x1 := he.2 7
      change _ = comb4 (fun j => o09F j ∘ restrictEmb 11 w1 c1) 1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,())))
      simp only [comb4, Function.comp_apply, o09F, b0, b1, b2, b3, Nat.reduceMod, Nat.reduceDiv,
                 beq_self_eq_true, h01, Bool.false_and, Bool.true_and, Bool.xor_false]
      rw [h0, h1, h7, h8]
    · refine .base _ ⟨_, ⟨2, by simp, rfl⟩, funext (fun ⟨⟨b,c,d,x0,x1,y0,y1⟩, ⟨al,be,ga,()⟩⟩ => ?_)⟩
      have he := hw1_eval (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,())))
      have h2 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 2 = c := he.2 1
      have h3 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 3 = d := he.2 2
      have h7 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 7 = x0 := he.2 6
      have h8 : restrictEmb 11 w1 c1 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,()))) 8 = x1 := he.2 7
      change _ = comb4 (fun j => o09F j ∘ restrictEmb 11 w1 c1) 2 (emb1 ((b,c,d,x0,x1,y0,y1), (al,be,ga,())))
      simp only [comb4, Function.comp_apply, o09F, b0, b1, b2, b3, Nat.reduceMod, Nat.reduceDiv,
                 beq_self_eq_true, h01, Bool.false_and, Bool.true_and, Bool.xor_false, Bool.false_xor]
      rw [h2, h3, h7, h8]
  have hind1 : MultiIndep 3 [t2, t3] := by
    rintro ⟨v0, v1, v2, ⟨⟩⟩ hne
    let u0 : U1 := (false, false, false, false, false, false, false)
    cases v0 with
    | true => exact ⟨t2, .head _, u0, (false, false, false, false, false, true, false), by simp [t2, u0, dot]⟩
    | false =>
      cases v1 with
      | true => exact ⟨t2, .head _, u0, (false, false, false, false, false, false, true), by simp [t2, u0, dot]⟩
      | false =>
        cases v2 with
        | true => exact ⟨t3, .tail _ (.head _), u0, (false, false, false, false, false, true, false), by simp [t3, u0, dot]⟩
        | false => exact False.elim (hne rfl)
  obtain ⟨r1, _, hr1, pr1⟩ := eliminate_multi k 3 K1 [t2, t3] hind1 outs1
    (by intro tc htc; simp only [List.mem_cons, List.not_mem_nil, or_false] at htc; rcases htc with rfl | rfl <;> simp [outs1])
    (program_to_pv hp1_outs)
  -- Step 2: Set (y0, y1) := (false, false), collapsing oracle(y0, y1) to constants;
  -- public U2 = (x0, x1), private Bits 3 = (b, c, d), eliminate 3 more gates!
  let U2 := Bool × Bool
  let K2 : Family U2 := fun g => g = (fun u => u.1) ∨ g = (fun u => u.2)
  let emb2 : U2 × Bits 3 → U1 := fun ⟨⟨x0, x1⟩, ⟨b, c, d, ()⟩⟩ => (b, c, d, x0, x1, false, false)
  have hp2 := programPull (pv_to_program pr1) emb2 (C := Mixed 3 K2) (by
    rintro f (rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨φ, rfl⟩)
    · exact .base _ ⟨fun _ => false, (true, false, false, ()), .const false,
        funext (fun ⟨_, ⟨b,c,d,()⟩⟩ => by simp only [Restriction.pull, emb2, mix, dot]; cases b <;> rfl)⟩
    · exact .base _ ⟨fun _ => false, (false, true, false, ()), .const false,
        funext (fun ⟨_, ⟨b,c,d,()⟩⟩ => by simp only [Restriction.pull, emb2, mix, dot]; cases c <;> rfl)⟩
    · exact .base _ ⟨fun _ => false, (false, false, true, ()), .const false,
        funext (fun ⟨_, ⟨b,c,d,()⟩⟩ => by simp only [Restriction.pull, emb2, mix, dot]; cases d <;> rfl)⟩
    · exact .base _ ⟨fun u => u.1, zero 3, .signal (Or.inl rfl),
        funext (fun ⟨⟨x0,x1⟩, _⟩ => by simp [Restriction.pull, emb2, mix, dot_zero])⟩
    · exact .base _ ⟨fun u => u.2, zero 3, .signal (Or.inr rfl),
        funext (fun ⟨⟨x0,x1⟩, _⟩ => by simp [Restriction.pull, emb2, mix, dot_zero])⟩
    · exact .konst false
    · exact .konst false
    · exact .konst (φ (false, false)))
  let s0 : (U2 → Bool) × (U2 → Bits 3) :=
    (fun u => xor c1 flag && u.1, fun u => (xor u.1 u.2, u.1, false, ()))
  let s1 : (U2 → Bool) × (U2 → Bits 3) :=
    (fun _ => false, fun u => (false, u.1, u.2, ()))
  let outs2 : List (U2 × Bits 3 → Bool) :=
    [fun q => target 3 s0.1 s0.2 q.1 q.2, fun q => target 3 s1.1 s1.2 q.1 q.2]
  have hp2_outs : Restriction.Program r1 (Mixed 3 K2) (fun f => f ∈ outs2) := by
    apply decode hp2
    intro f hf
    simp only [outs2, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine .base _ ⟨out0, List.mem_map.mpr ⟨fun q => out0 q.1, .tail _ (.tail _ (.head _)), rfl⟩,
        funext (fun ⟨⟨x0,x1⟩, ⟨b,c,d,()⟩⟩ => ?_)⟩
      simp only [Restriction.pull, out0, aOf, emb2, target, s0, dot, Bool.false_and, Bool.xor_false]
      cases c1 <;> cases flag <;> cases b <;> cases c <;> cases x0 <;> cases x1 <;> rfl
    · refine .base _ ⟨out1, List.mem_map.mpr ⟨fun q => out1 q.1, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩,
        funext (fun ⟨⟨x0,x1⟩, ⟨b,c,d,()⟩⟩ => ?_)⟩
      simp only [Restriction.pull, out1, emb2, target, s1, dot, Bool.false_and, Bool.xor_false, Bool.false_xor]
      cases c <;> cases d <;> cases x0 <;> cases x1 <;> rfl
  have hind2 : MultiIndep 3 [s0, s1] := by
    rintro ⟨v0, v1, v2, ⟨⟩⟩ hne
    cases v0 with
    | true => exact ⟨s0, .head _, (false, false), (false, true), by simp [s0, dot]⟩
    | false =>
      cases v1 with
      | true => exact ⟨s1, .tail _ (.head _), (false, false), (true, false), by simp [s1, dot]⟩
      | false =>
        cases v2 with
        | true => exact ⟨s1, .tail _ (.head _), (false, false), (false, true), by simp [s1, dot]⟩
        | false => exact False.elim (hne rfl)
  obtain ⟨r2, _, hr2, _⟩ := eliminate_multi r1 3 K2 [s0, s1] hind2 outs2
    (by intro tc htc; simp only [List.mem_cons, List.not_mem_nil, or_false] at htc; rcases htc with rfl | rfl <;> simp [outs2])
    (program_to_pv hp2_outs)
  omega

/-! ### 6. Depth-2, Depth-1, Exact Complexity 8, and All-6-Spaces Transport -/

private def tail10 (v : Vec 11) : Vec 10 := fun i => v ⟨i.val + 1, by omega⟩

private theorem finRange_11_succ :
    List.finRange 11 = ⟨0, by omega⟩ :: (List.finRange 10).map (fun j => ⟨j.val + 1, by omega⟩) := by decide

private theorem dotVec_10_eval (m : Nat) (y : Vec 10) :
    dotVec 10 m y =
    xor (b0 m && y 0) (xor (b1 m && y 1) (xor (b2 m && y 2) (xor (b3 m && y 3)
    (xor (b4 m && y 4) (xor (b5 m && y 5) (xor (b6 m && y 6) (xor (b7 m && y 7)
    (xor (b8 m && y 8) (b9 m && y 9))))))))) := by
  unfold dotVec; rw [finRange_10]
  simp only [List.foldr_cons, List.foldr_nil, bit11, Bool.xor_false]; rfl

private theorem bit11_two_mul (m : Nat) :
    bit11 (2 * m) 0 = false ∧ ∀ j : Nat, j < 10 → bit11 (2 * m) (j + 1) = bit11 m j := by
  refine ⟨by simp [bit11, b0], fun j hj => ?_⟩
  match j with
  | 0 => simp [bit11, b1, b0]
  | 1 => have h : 2 * m / 4 = m / 2 := by omega
         simp [bit11, b2, b1, h]
  | 2 => have h : 2 * m / 8 = m / 4 := by omega
         simp [bit11, b3, b2, h]
  | 3 => have h : 2 * m / 16 = m / 8 := by omega
         simp [bit11, b4, b3, h]
  | 4 => have h : 2 * m / 32 = m / 16 := by omega
         simp [bit11, b5, b4, h]
  | 5 => have h : 2 * m / 64 = m / 32 := by omega
         simp [bit11, b6, b5, h]
  | 6 => have h : 2 * m / 128 = m / 64 := by omega
         simp [bit11, b7, b6, h]
  | 7 => have h : 2 * m / 256 = m / 128 := by omega
         simp [bit11, b8, b7, h]
  | 8 => have h : 2 * m / 512 = m / 256 := by omega
         simp [bit11, b9, b8, h]
  | 9 => have h : 2 * m / 1024 = m / 512 := by omega
         simp [bit11, b10, b9, h]
  | _ + 10 => omega

private theorem dotVec_two_mul_tail10 (m : Nat) (v : Vec 11) :
    dotVec 11 (2 * m) v = dotVec 10 m (tail10 v) := by
  unfold dotVec
  rw [finRange_11_succ, List.foldr_cons, List.foldr_map, (bit11_two_mul m).1, Bool.false_and, Bool.false_xor]
  have haux : ∀ (L : List (Fin 10)),
      L.foldr (fun j acc => xor (bit11 (2 * m) (j.val + 1) && v ⟨j.val + 1, by omega⟩) acc) false =
      L.foldr (fun j acc => xor (bit11 m j.val && tail10 v j) acc) false := by
    intro L; induction L with
    | nil => rfl
    | cons j js ih => rw [List.foldr_cons, List.foldr_cons, (bit11_two_mul m).2 j.val j.isLt, ih]; rfl
  exact haux (List.finRange 10)

private theorem restrictEmb_tail10_eq (w1 : Nat) (h0 : 0 < w1) (hw1 : w1 < pow2 11)
    (hctz : ctz11 w1 = 0) (c1 : Bool) (v : Vec 11) (hdot : dotVec 11 w1 v = c1) :
    restrictEmb 11 w1 c1 (tail10 v) = v := by
  have htail : ∀ j : Fin 10, restrictEmb 11 w1 c1 (tail10 v) ⟨j.val + 1, by omega⟩ = v ⟨j.val + 1, by omega⟩ := by
    intro j; dsimp only [restrictEmb]
    split
    · rename_i hlt; omega
    · split
      · rfl
      · rename_i hgt; omega
  have hdot' : dotVec 11 w1 (restrictEmb 11 w1 c1 (tail10 v)) = c1 :=
    dotVec_restrictEmb 11 w1 (Nat.le_refl 11) h0 hw1 c1 (tail10 v)
  have hb0 : bit11 w1 0 = true := by
    have := (bit11_ctz11 11 w1 (Nat.le_refl 11) h0 hw1).2
    rwa [hctz] at this
  have hsame : (List.finRange 10).foldr (fun j acc => xor (bit11 w1 (j.val + 1) && restrictEmb 11 w1 c1 (tail10 v) ⟨j.val + 1, by omega⟩) acc) false =
      (List.finRange 10).foldr (fun j acc => xor (bit11 w1 (j.val + 1) && v ⟨j.val + 1, by omega⟩) acc) false := by
    have haux : ∀ (L : List (Fin 10)),
        L.foldr (fun j acc => xor (bit11 w1 (j.val + 1) && restrictEmb 11 w1 c1 (tail10 v) ⟨j.val + 1, by omega⟩) acc) false =
        L.foldr (fun j acc => xor (bit11 w1 (j.val + 1) && v ⟨j.val + 1, by omega⟩) acc) false := by
      intro L; induction L with | nil => rfl | cons j js ih => rw [List.foldr_cons, List.foldr_cons, htail j, ih]
    exact haux (List.finRange 10)
  have h0eq : restrictEmb 11 w1 c1 (tail10 v) ⟨0, by omega⟩ = v ⟨0, by omega⟩ := by
    have heq := hdot'.trans hdot.symm
    unfold dotVec at heq
    rw [finRange_11_succ, List.foldr_cons, List.foldr_cons, List.foldr_map, List.foldr_map,
        hb0, Bool.true_and, Bool.true_and, hsame] at heq
    generalize (List.finRange 10).foldr (fun j acc => xor (bit11 w1 (j.val + 1) && v ⟨j.val + 1, by omega⟩) acc) false = r at heq
    cases ha0 : restrictEmb 11 w1 c1 (tail10 v) ⟨0, by omega⟩ <;>
    cases hb0' : v ⟨0, by omega⟩ <;>
    cases r <;> simp_all
  funext i
  match i with
  | ⟨0, _⟩ => exact h0eq
  | ⟨j + 1, hj⟩ => exact htail ⟨j, by omega⟩

private theorem xor11_cancel_right (a b : Nat) (ha : a < 2048) : xor11 (xor11 a b) b = a := by
  apply eq_of_bit11_eq _ _ (pack11_lt ..) ha
  intro i hi
  change bit11 (xor11 (xor11 a b) b) i = bit11 a i
  rw [bit11_xor11 _ _ i hi, bit11_xor11 _ _ i hi]
  cases bit11 a i <;> cases bit11 b i <;> rfl

private theorem dotVec_10_yplane (m : Nat) (hm : m = 256 ∨ m = 512 ∨ m = 768) (c : Bool) :
    ∃ φ : Bool × Bool → Bool, (fun y : Vec 10 => xor c (dotVec 10 m y)) = fun y => φ (y 8, y 9) := by
  rcases hm with rfl | rfl | rfl
  · exact ⟨fun p => xor c p.1, funext (fun y => by rw [dotVec_10_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9])⟩
  · exact ⟨fun p => xor c p.2, funext (fun y => by rw [dotVec_10_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9])⟩
  · exact ⟨fun p => xor c (xor p.1 p.2), funext (fun y => by rw [dotVec_10_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9])⟩

private theorem dotVec_11_xplane (w : Nat) (hw : w ∈ [128, 256, 384]) (c : Bool) :
    ∃ φ : Bool × Bool → Bool, (fun z : Vec 11 => xor c (dotVec 11 w z)) = fun z => φ (z 7, z 8) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨fun p => xor c p.1, funext (fun z => by rw [dotVec_11_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10])⟩
  · exact ⟨fun p => xor c p.2, funext (fun z => by rw [dotVec_11_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10])⟩
  · exact ⟨fun p => xor c (xor p.1 p.2), funext (fun z => by rw [dotVec_11_eval]; simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10])⟩

/-- **Depth-2 Lower Bound (`7 ≤ k1`)** on both surviving depth-1 representatives
    `w1 = 7` (`flag = false`) and `w1 = 135` (`flag = true`), for EVERY affine constant `c1 : Bool`! -/
theorem depth2_rep1_lower (flag c1 : Bool) :
    ∀ {k1 : Nat},
      Restriction.Program k1 (rawInputs 10)
        (outFam (fun b => Restriction.pull (restrictEmb 11 (if flag then 135 else 7) c1) (o09F b)) [1, 2, 4, 8]) →
      7 ≤ k1 := by
  let w1 := if flag then 135 else 7
  let P1 := if flag then pol87Data else pol7Data
  let F1 : Fin 4 → Signal (Vec 10) := fun b => Restriction.pull (restrictEmb 11 w1 c1) (o09F b)
  have hw1_0 : 0 < w1 := by cases flag <;> decide
  have hw1_lt : w1 < pow2 11 := by cases flag <;> decide
  have hw1_ctz : ctz11 w1 = 0 := by cases flag <;> decide
  have hP1_chk : checkRestrictPol 11 basePol P1 w1 = true := by
    cases flag
    · exact hCheckPol7
    · exact hCheckPol87
  obtain ⟨hP1_len, hP1_bd, hP1_pol_all⟩ := checkRestrictPol_sound 11 w1 (Nat.le_refl 11) hw1_0 hw1_lt basePol P1 o09F o09F_hasPolar4 basePol_len hP1_chk
  have hP1_pol : HasPolar4 10 P1 F1 := hP1_pol_all c1
  intro k1
  induction k1 with
  | zero =>
    intro p
    -- Even `k1 = 0` is impossible because `o09F` restricted to `w1` is nonlinear (use `kill_y_oracle_on_rep1`)!
    have hp_or : Restriction.Program 0 rep1WithYOracle (outFam F1 [1, 2, 4, 8]) :=
      decode (programPull p id (C := rep1WithYOracle) (fun f hf => .base f (Or.inl hf)))
             (fun f hf => .base f ⟨f, hf, rfl⟩)
    have h6 := kill_y_oracle_on_rep1 flag c1 hp_or
    omega
  | succ k2 ih =>
    intro p
    cases p with
    | gate hu hv rest =>
      obtain ⟨m1, c_u, hm1, rfl⟩ := aff_rawInputs_form 10 (by omega) hu
      obtain ⟨m2, c_v, hm2, rfl⟩ := aff_rawInputs_form 10 (by omega) hv
      have hm1' : m1 < 1024 := hm1
      have hm2' : m2 < 1024 := hm2
      by_cases hdeg : m1 = 0 ∨ m2 = 0 ∨ m1 = m2
      · have hih := ih (peel_degenerate hdeg rest)
        omega
      · have hm1_nz : m1 ≠ 0 := fun h => hdeg (Or.inl h)
        have hm2_nz : m2 ≠ 0 := fun h => hdeg (Or.inr (Or.inl h))
        have hne12 : m1 ≠ m2 := fun h => hdeg (Or.inr (Or.inr h))
        let m3 := xor11 m1 m2
        have hm3_lt : m3 < 1024 := by
          have hb10 : bit11 m3 10 = false := by
            change bit11 (xor11 m1 m2) 10 = false
            rw [bit11_xor11 m1 m2 10 (by omega),
                bit11_eq_false_of_lt_pow2 10 m1 10 (by omega) hm1 (by omega),
                bit11_eq_false_of_lt_pow2 10 m2 10 (by omega) hm2 (by omega)]; rfl
          have hpack : m3 = packVec 10 (fun i => bit11 m3 i.val) := by
            apply eq_of_bit11_eq _ _ (pack11_lt ..) (Nat.lt_of_lt_of_le (packVec_lt 10 (by omega) _) (by decide))
            intro i hi
            by_cases hi10 : i < 10
            · exact (bit11_packVec 10 (by omega) (fun j => bit11 m3 j.val) ⟨i, hi10⟩).symm
            · have hiEq : i = 10 := by omega
              subst hiEq
              change bit11 m3 10 = _
              rw [hb10, bit11_eq_false_of_lt_pow2 10 _ 10 (by omega) (packVec_lt 10 (by omega) _) (by omega)]
          rw [hpack]; exact packVec_lt 10 (by omega) _
        have hm3_nz : m3 ≠ 0 := by
          intro h0; apply hne12
          apply eq_of_bit11_eq m1 m2 (by omega) (by omega)
          intro i hi
          have hb := congrArg (fun x => bit11 x i) h0
          change bit11 (xor11 m1 m2) i = bit11 0 i at hb
          rw [bit11_xor11 m1 m2 i hi] at hb
          have hz : bit11 0 i = false := by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl | _ + 11 => omega
          rw [hz] at hb
          cases h1 : bit11 m1 i <;> cases h2 : bit11 m2 i <;> simp_all
        -- Helper: any m ∈ {m1, m2, m3} outside {0, 256, 512, 768} gives 6 ≤ k2 via the depth-2 certificate!
        have hkill_m : ∀ (m : Nat), m < 1024 → m ≠ 0 → m ≠ 256 → m ≠ 512 → m ≠ 768 →
            (m = m1 ∨ m = m2 ∨ m = m3) → 6 ≤ k2 := by
          intro m hm_lt hm0 h256 h512 h768 hwhich
          let numOrbs := if flag then numD2Orbs87 else numD2Orbs7
          let getOrb := if flag then getD2Orb87 else getD2Orb7
          let mapTree := if flag then d2Map87Tree else d2Map7Tree
          have hmap : checkD2Entry w1 numOrbs getOrb m (natTreeGet 10 m mapTree) = true := by
            cases flag
            · exact d2Map7_ok m hm_lt
            · exact d2Map87_ok m hm_lt
          have hskip : (m == 0 || m == 256 || m == 512 || m == 768) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨⟨⟨hm0, h256⟩, h512⟩, h768⟩
          let val := natTreeGet 10 m mapTree
          let oid := val / 100
          let sym := val % 100
          let e := getOrb oid
          let nw := dualApplyFast sym (2 * m)
          let nwRed := if b0 nw then xor11 nw w1 else nw
          have hmap' : ((oid < numOrbs) && (sym < 72) && (dualApplyFast sym w1 == w1) && (nwRed == 2 * e.rep)) = true := by
            simpa only [checkD2Entry, hskip, Bool.false_eq_true, ↓reduceIte] using hmap
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmap'
          obtain ⟨⟨⟨hoid, hsym⟩, hstab⟩, hred⟩ := hmap'
          have horb : (0 < e.rep ∧ e.rep < 1024 ∧ 6 ≤ certBound e.cert ∧ checkRestrictPol 10 P1 e.pol e.rep = true) ∧
                      checkCert4 9 e.pol 8 [1, 2, 4, 8] e.cert = true := by
            cases flag
            · have h := d2Orb7_ok oid hoid
              simp only [checkOneD2Restr7, checkOneD2Cert7, Bool.and_eq_true, decide_eq_true_eq] at h
              exact ⟨⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩, h.2⟩
            · have h := d2Orb87_ok oid hoid
              simp only [checkOneD2Restr87, checkOneD2Cert87, Bool.and_eq_true, decide_eq_true_eq] at h
              exact ⟨⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩, h.2⟩
          obtain ⟨⟨hrep0, hrepLt, hbnd6, hpolChk⟩, hcertChk⟩ := horb
          let c2 : Bool := if b0 nw then c1 else false
          let emb9 : Vec 9 → Vec 10 := fun z9 =>
            tail10 (symMap sym (restrictEmb 11 w1 c1 (restrictEmb 10 e.rep c2 z9)))
          have hemb9_aff : ∀ i : Fin 10, Restriction.Aff (rawInputs 9) (fun z9 => emb9 z9 i) := by
            intro i
            have h11 : ∀ j : Fin 11, Restriction.Aff (rawInputs 9)
                (fun z9 => restrictEmb 11 w1 c1 (restrictEmb 10 e.rep c2 z9) j) := fun j =>
              affPull (i := restrictEmb 10 e.rep c2)
                (fun g hg => by obtain ⟨l, rfl⟩ := hg; exact restrictEmb_aff 10 e.rep c2 l)
                (restrictEmb_aff 11 w1 c1 j)
            exact affPull (i := fun z9 => restrictEmb 11 w1 c1 (restrictEmb 10 e.rep c2 z9))
              (fun f hf => by obtain ⟨j, rfl⟩ := hf; exact h11 j)
              (symMap_aff sym ⟨i.val + 1, by omega⟩)
          have hlift : ∀ z9 : Vec 9,
              restrictEmb 11 w1 c1 (emb9 z9) = symMap sym (restrictEmb 11 w1 c1 (restrictEmb 10 e.rep c2 z9)) := by
            intro z9
            apply restrictEmb_tail10_eq w1 hw1_0 hw1_lt hw1_ctz c1
            rw [dotVec_symMap sym hsym w1, hstab, dotVec_restrictEmb 11 w1 (Nat.le_refl 11) hw1_0 hw1_lt c1]
          have hdot_m : ∀ z9 : Vec 9, dotVec 10 m (emb9 z9) = false := by
            intro z9
            rw [← dotVec_two_mul_tail10 m (symMap sym (restrictEmb 11 w1 c1 (restrictEmb 10 e.rep c2 z9))),
                dotVec_symMap sym hsym (2 * m)]
            change dotVec 11 nw (restrictEmb 11 w1 c1 (restrictEmb 10 e.rep c2 z9)) = false
            have hteq : tail10 (restrictEmb 11 w1 c1 (restrictEmb 10 e.rep c2 z9)) = restrictEmb 10 e.rep c2 z9 := by
              funext j; dsimp only [tail10, restrictEmb]
              split
              · rename_i hlt; omega
              · split
                · rfl
                · rename_i hgt; omega
            cases hbnw : b0 nw
            · have hnw_eq : nw = 2 * e.rep := by
                have h' := hred
                simp only [nwRed, hbnw, Bool.false_eq_true, ↓reduceIte] at h'
                exact h'
              rw [hnw_eq, dotVec_two_mul_tail10, hteq,
                  dotVec_restrictEmb 10 e.rep (by omega) hrep0 hrepLt c2 z9]
              simp [c2, hbnw]
            · have hnw_xor : xor11 nw w1 = 2 * e.rep := by
                have h' := hred
                simp only [nwRed, hbnw, ↓reduceIte] at h'
                exact h'
              have hnw_eq : nw = xor11 (2 * e.rep) w1 := by
                rw [← hnw_xor, xor11_cancel_right nw w1 (dualApplyFast_lt sym (2 * m))]
              rw [hnw_eq, dotVec_xor11_left 11 (Nat.le_refl 11),
                  dotVec_two_mul_tail10, dotVec_restrictEmb 11 w1 (Nat.le_refl 11) hw1_0 hw1_lt c1,
                  hteq, dotVec_restrictEmb 10 e.rep (by omega) hrep0 hrepLt c2 z9]
              simp [c2, hbnw]
          have hconst : (∀ z9, dotVec 10 m1 (emb9 z9) = false) ∨
                        (∀ z9, dotVec 10 m2 (emb9 z9) = false) ∨
                        (∀ z9, dotVec 10 (xor11 m1 m2) (emb9 z9) = false) := by
            rcases hwhich with rfl | rfl | rfl
            · exact Or.inl hdot_m
            · exact Or.inr (Or.inl hdot_m)
            · exact Or.inr (Or.inr hdot_m)
          have hp9_raw := peel_on_hyperplane (by omega) emb9 hemb9_aff false hconst rest
          have hp9 : Restriction.Program k2 (rawInputs 9)
              (outFam (fun b => Restriction.pull (restrictEmb 10 e.rep c2) (F1 b)) [1, 2, 4, 8]) := by
            apply decode hp9_raw
            intro f hf
            have hdec := decode_o09F_from_symMap
              (fun z9 => restrictEmb 11 w1 c1 (restrictEmb 10 e.rep c2 z9)) sym hsym f hf
            exact affPull (i := id) (fun g hg => by
              rcases hg with ⟨_, ⟨q, hq, rfl⟩, rfl⟩
              refine .base _ ⟨comb4 F1 q, ⟨q, hq, rfl⟩, funext (fun z9 => ?_)⟩
              simp only [Restriction.pull, F1, comb4, hlift z9]; rfl) hdec
          obtain ⟨hQlen, hQbd, hQpol⟩ := checkRestrictPol_sound 10 e.rep (by omega) hrep0 hrepLt P1 e.pol F1 hP1_pol hP1_len hpolChk
          have hcert := checkCert4_sound 9 (by omega) e.pol _ (hQpol c2) hQlen hQbd 8 [1, 2, 4, 8] e.cert hcertChk hp9
          omega
        by_cases hm1_y : m1 = 256 ∨ m1 = 512 ∨ m1 = 768
        · by_cases hm2_y : m2 = 256 ∨ m2 = 512 ∨ m2 = 768
          · -- First gate depends ONLY on (y0, y1) -> apply pure-algebra kill_y_oracle_on_rep1!
            obtain ⟨φ1, hφ1⟩ := dotVec_10_yplane m1 hm1_y c_u
            obtain ⟨φ2, hφ2⟩ := dotVec_10_yplane m2 hm2_y c_v
            have hp_or : Restriction.Program k2 rep1WithYOracle (outFam F1 [1, 2, 4, 8]) := by
              have hp := programPull rest id (C := rep1WithYOracle) (by
                rintro f (hf | rfl)
                · exact .base f (Or.inl hf)
                · refine .base _ (Or.inr ⟨fun p => φ1 p && φ2 p, ?_⟩)
                  funext y; simp only [Restriction.pull, mul, id]
                  rw [congrFun hφ1 y, congrFun hφ2 y])
              exact decode hp (fun f hf => .base f ⟨f, hf, rfl⟩)
            have h6 := kill_y_oracle_on_rep1 flag c1 hp_or
            omega
          · have h6 := hkill_m m2 hm2 hm2_nz (fun h => hm2_y (Or.inl h))
              (fun h => hm2_y (Or.inr (Or.inl h))) (fun h => hm2_y (Or.inr (Or.inr h))) (Or.inr (Or.inl rfl))
            omega
        · have h6 := hkill_m m1 hm1 hm1_nz (fun h => hm1_y (Or.inl h))
            (fun h => hm1_y (Or.inr (Or.inl h))) (fun h => hm1_y (Or.inr (Or.inr h))) (Or.inl rfl)
          omega

/-- **Main Theorem (`O09` Shared-Trace Exact Lower Bound = 8):**
    Computing `(A x, A' y)` over `𝔽₂` subject to `tr(A) = tr(A')` requires at least `8`
    unrestricted XOR-AND gates! -/
theorem shared_trace_col_lower :
    ∀ {k : Nat}, Restriction.Program k (rawInputs 11) (outFam o09F [1, 2, 4, 8]) → 8 ≤ k := by
  intro k
  induction k with
  | zero =>
    intro p
    have hp_or : Restriction.Program 0 o09WithXOracle (outFam o09F [1, 2, 4, 8]) :=
      decode (programPull p id (C := o09WithXOracle) (fun f hf => .base f (Or.inl hf)))
             (fun f hf => .base f ⟨f, hf, rfl⟩)
    have h7 := kill_x_oracle hp_or
    omega
  | succ k1 ih =>
    intro p
    cases p with
    | gate hu hv rest =>
      obtain ⟨w1, cu, hw1, rfl⟩ := aff_rawInputs_form 11 (Nat.le_refl 11) hu
      obtain ⟨w2, cv, hw2, rfl⟩ := aff_rawInputs_form 11 (Nat.le_refl 11) hv
      by_cases hdeg : w1 = 0 ∨ w2 = 0 ∨ w1 = w2
      · have hih := ih (peel_degenerate hdeg rest)
        omega
      · have hw1_nz : w1 ≠ 0 := fun h => hdeg (Or.inl h)
        have hw2_nz : w2 ≠ 0 := fun h => hdeg (Or.inr (Or.inl h))
        have hne12 : w1 ≠ w2 := fun h => hdeg (Or.inr (Or.inr h))
        let w3 := xor11 w1 w2
        have hw3_lt : w3 < 2048 := pack11_lt ..
        have hw3_nz : w3 ≠ 0 := by
          intro h0; apply hne12
          apply eq_of_bit11_eq w1 w2 hw1 hw2
          intro i hi
          have hb := congrArg (fun x => bit11 x i) h0
          change bit11 (xor11 w1 w2) i = bit11 0 i at hb
          rw [bit11_xor11 w1 w2 i hi] at hb
          have hz : bit11 0 i = false := by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl | _ + 11 => omega
          rw [hz] at hb
          cases h1 : bit11 w1 i <;> cases h2 : bit11 w2 i <;> simp_all
        -- Helper: inspect d1MapTree for w ∈ {w1, w2, w3}; either prove 7 ≤ k1 immediately, or conclude w is in the 7-core!
        have hstep_w : ∀ (w : Nat), w < 2048 → w ≠ 0 → (w = w1 ∨ w = w2 ∨ w = w3) →
            7 ≤ k1 ∨ w ∈ [9, 128, 256, 384, 512, 1024, 1536] := by
          intro w hw_lt hw_nz hwhich
          have hmap := d1Map_ok w hw_lt
          have hne0 : (w == 0) = false := beq_eq_false_iff_ne.mpr hw_nz
          let val := natTreeGet 11 w d1MapTree
          let code := val / 100
          let sym := val % 100
          have hmap' :
              (if code < numD1Orbs then
                (sym < 72) && (dualApplyFast sym w == (getD1Orb code).rep)
               else if code == 101 then w == 9
               else if code == 102 then w == 128 || w == 256 || w == 384
               else if code == 103 then w == 512 || w == 1024 || w == 1536
               else if code == 104 then (sym < 72) && (dualApplyFast sym w == 7)
               else if code == 105 then (sym < 72) && (dualApplyFast sym w == 135)
               else false) = true := by
            simpa only [checkD1Entry, hne0, Bool.false_eq_true, ↓reduceIte] using hmap
          by_cases hlt71 : code < numD1Orbs
          · left
            simp only [hlt71, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmap'
            obtain ⟨hsym, hdual⟩ := hmap'
            have horb := d1Orb_ok code hlt71
            simp only [checkOneD1Restr, checkOneD1Cert, Bool.and_eq_true, decide_eq_true_eq] at horb
            let e := getD1Orb code
            obtain ⟨⟨⟨⟨hrep0, hrepLt⟩, hbnd7⟩, hpolChk⟩, hcertChk⟩ := horb
            let emb : Vec 10 → Vec 11 := fun y => symMap sym (restrictEmb 11 e.rep false y)
            have hemb_aff : ∀ i : Fin 11, Restriction.Aff (rawInputs 10) (fun y => emb y i) := fun i =>
              affPull (i := restrictEmb 11 e.rep false)
                (fun f ⟨j, hj⟩ => hj ▸ restrictEmb_aff 11 e.rep false j) (symMap_aff sym i)
            have hdot_w : ∀ y : Vec 10, dotVec 11 w (emb y) = false := fun y => by
              rw [dotVec_symMap sym hsym w, hdual, dotVec_restrictEmb 11 e.rep (Nat.le_refl 11) hrep0 hrepLt false y]
            have hconst : (∀ y, dotVec 11 w1 (emb y) = false) ∨
                          (∀ y, dotVec 11 w2 (emb y) = false) ∨
                          (∀ y, dotVec 11 (xor11 w1 w2) (emb y) = false) := by
              rcases hwhich with rfl | rfl | rfl
              · exact Or.inl hdot_w
              · exact Or.inr (Or.inl hdot_w)
              · exact Or.inr (Or.inr hdot_w)
            have hp10_raw := peel_on_hyperplane (Nat.le_refl 11) emb hemb_aff false hconst rest
            have hp10 : Restriction.Program k1 (rawInputs 10)
                (outFam (fun b => Restriction.pull (restrictEmb 11 e.rep false) (o09F b)) [1, 2, 4, 8]) :=
              decode hp10_raw (decode_o09F_from_symMap (restrictEmb 11 e.rep false) sym hsym)
            obtain ⟨hQlen, hQbd, hQpol⟩ := checkRestrictPol_sound 11 e.rep (Nat.le_refl 11) hrep0 hrepLt basePol e.pol o09F o09F_hasPolar4 basePol_len hpolChk
            have hcert := checkCert4_sound 10 (by omega) e.pol _ (hQpol false) hQlen hQbd 8 [1, 2, 4, 8] e.cert hcertChk hp10
            exact Nat.le_trans hbnd7 hcert
          · simp only [hlt71, ↓reduceIte] at hmap'
            by_cases h101 : code = 101
            · right; simp only [h101, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hmap'; subst hmap'; decide
            · have hb101 : (code == 101) = false := beq_eq_false_iff_ne.mpr h101
              simp only [hb101, Bool.false_eq_true, ↓reduceIte] at hmap'
              by_cases h102 : code = 102
              · right
                simp only [h102, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hmap'
                rcases hmap' with (rfl | rfl) | rfl <;> decide
              · have hb102 : (code == 102) = false := beq_eq_false_iff_ne.mpr h102
                simp only [hb102, Bool.false_eq_true, ↓reduceIte] at hmap'
                by_cases h103 : code = 103
                · right
                  simp only [h103, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hmap'
                  rcases hmap' with (rfl | rfl) | rfl <;> decide
                · have hb103 : (code == 103) = false := beq_eq_false_iff_ne.mpr h103
                  simp only [hb103, Bool.false_eq_true, ↓reduceIte] at hmap'
                  by_cases h104 : code = 104
                  · left
                    simp only [h104, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmap'
                    obtain ⟨hsym, hdual⟩ := hmap'
                    let emb : Vec 10 → Vec 11 := fun y => symMap sym (restrictEmb 11 7 false y)
                    have hemb_aff : ∀ i : Fin 11, Restriction.Aff (rawInputs 10) (fun y => emb y i) := fun i =>
                      affPull (i := restrictEmb 11 7 false)
                        (fun f ⟨j, hj⟩ => hj ▸ restrictEmb_aff 11 7 false j) (symMap_aff sym i)
                    have hdot_w : ∀ y : Vec 10, dotVec 11 w (emb y) = false := fun y => by
                      rw [dotVec_symMap sym hsym w, hdual, dotVec_restrictEmb 11 7 (Nat.le_refl 11) (by decide) (by decide) false y]
                    have hconst : (∀ y, dotVec 11 w1 (emb y) = false) ∨
                                  (∀ y, dotVec 11 w2 (emb y) = false) ∨
                                  (∀ y, dotVec 11 (xor11 w1 w2) (emb y) = false) := by
                      rcases hwhich with rfl | rfl | rfl
                      · exact Or.inl hdot_w
                      · exact Or.inr (Or.inl hdot_w)
                      · exact Or.inr (Or.inr hdot_w)
                    have hp10_raw := peel_on_hyperplane (Nat.le_refl 11) emb hemb_aff false hconst rest
                    have hp10 : Restriction.Program k1 (rawInputs 10)
                        (outFam (fun b => Restriction.pull (restrictEmb 11 7 false) (o09F b)) [1, 2, 4, 8]) :=
                      decode hp10_raw (decode_o09F_from_symMap (restrictEmb 11 7 false) sym hsym)
                    exact depth2_rep1_lower false false hp10
                  · have hb104 : (code == 104) = false := beq_eq_false_iff_ne.mpr h104
                    simp only [hb104, Bool.false_eq_true, ↓reduceIte] at hmap'
                    by_cases h105 : code = 105
                    · left
                      simp only [h105, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmap'
                      obtain ⟨hsym, hdual⟩ := hmap'
                      let emb : Vec 10 → Vec 11 := fun y => symMap sym (restrictEmb 11 135 false y)
                      have hemb_aff : ∀ i : Fin 11, Restriction.Aff (rawInputs 10) (fun y => emb y i) := fun i =>
                        affPull (i := restrictEmb 11 135 false)
                          (fun f ⟨j, hj⟩ => hj ▸ restrictEmb_aff 11 135 false j) (symMap_aff sym i)
                      have hdot_w : ∀ y : Vec 10, dotVec 11 w (emb y) = false := fun y => by
                        rw [dotVec_symMap sym hsym w, hdual, dotVec_restrictEmb 11 135 (Nat.le_refl 11) (by decide) (by decide) false y]
                      have hconst : (∀ y, dotVec 11 w1 (emb y) = false) ∨
                                    (∀ y, dotVec 11 w2 (emb y) = false) ∨
                                    (∀ y, dotVec 11 (xor11 w1 w2) (emb y) = false) := by
                        rcases hwhich with rfl | rfl | rfl
                        · exact Or.inl hdot_w
                        · exact Or.inr (Or.inl hdot_w)
                        · exact Or.inr (Or.inr hdot_w)
                      have hp10_raw := peel_on_hyperplane (Nat.le_refl 11) emb hemb_aff false hconst rest
                      have hp10 : Restriction.Program k1 (rawInputs 10)
                          (outFam (fun b => Restriction.pull (restrictEmb 11 135 false) (o09F b)) [1, 2, 4, 8]) :=
                        decode hp10_raw (decode_o09F_from_symMap (restrictEmb 11 135 false) sym hsym)
                      exact depth2_rep1_lower true false hp10
                    · have hb105 : (code == 105) = false := beq_eq_false_iff_ne.mpr h105
                      simp only [hb105, Bool.false_eq_true, ↓reduceIte] at hmap'
        rcases hstep_w w1 hw1 hw1_nz (Or.inl rfl) with h7 | hc1
        · omega
        · rcases hstep_w w2 hw2 hw2_nz (Or.inr (Or.inl rfl)) with h7 | hc2
          · omega
          · rcases hstep_w w3 hw3_lt hw3_nz (Or.inr (Or.inr rfl)) with h7 | hc3
            · omega
            · rcases seven_core_closed w1 w2 hc1 hc2 hne12 hc3 with ⟨hx1, hx2⟩ | ⟨hy1, hy2⟩
              · -- x-plane: first gate is in o09WithXOracle -> kill_x_oracle gives 7 ≤ k1!
                obtain ⟨φ1, hφ1⟩ := dotVec_11_xplane w1 hx1 cu
                obtain ⟨φ2, hφ2⟩ := dotVec_11_xplane w2 hx2 cv
                have hp_or : Restriction.Program k1 o09WithXOracle (outFam o09F [1, 2, 4, 8]) := by
                  have hp := programPull rest id (C := o09WithXOracle) (by
                    rintro f (hf | rfl)
                    · exact .base f (Or.inl hf)
                    · refine .base _ (Or.inr ⟨fun p => φ1 p && φ2 p, ?_⟩)
                      funext z; simp only [Restriction.pull, mul, id]
                      rw [congrFun hφ1 z, congrFun hφ2 z])
                  exact decode hp (fun f hf => .base f ⟨f, hf, rfl⟩)
                have h7 := kill_x_oracle hp_or
                omega
              · -- y-plane: swap symmetry s = 1 sends {512, 1024, 1536} to {128, 256, 384} -> kill_x_oracle!
                have hswap : ∀ w ∈ [512, 1024, 1536], dualApplyFast 1 w ∈ [128, 256, 384] := by decide
                obtain ⟨φ1, hφ1⟩ := dotVec_11_xplane (dualApplyFast 1 w1) (hswap w1 hy1) cu
                obtain ⟨φ2, hφ2⟩ := dotVec_11_xplane (dualApplyFast 1 w2) (hswap w2 hy2) cv
                have hp_or : Restriction.Program k1 o09WithXOracle (outFam o09F [1, 2, 4, 8]) := by
                  have hp := programPull rest (symMap 1) (C := o09WithXOracle) (by
                    rintro f (⟨i, rfl⟩ | rfl)
                    · exact affPull (i := id) (fun g hg => .base g (Or.inl hg)) (symMap_aff 1 i)
                    · refine .base _ (Or.inr ⟨fun p => φ1 p && φ2 p, ?_⟩)
                      funext z; simp only [Restriction.pull, mul]
                      rw [dotVec_symMap 1 (by omega) w1 z, dotVec_symMap 1 (by omega) w2 z,
                          congrFun hφ1 z, congrFun hφ2 z])
                  exact decode hp (decode_o09F_from_symMap id 1 (by omega))
                have h7 := kill_x_oracle hp_or
                omega

/-- Matching `8`-gate upper bound for `(A x, A' y)` on `tr(A) = tr(A')` (naive two `4`-gate products). -/
theorem shared_trace_col_upper :
    Restriction.Program 8 (rawInputs 11) (outFam o09F [1, 2, 4, 8]) := by
  have r : ∀ i : Fin 11, Restriction.Aff (rawInputs 11) (fun z : Vec 11 => z i) :=
    fun i => .base _ ⟨i, rfl⟩
  let g1 : Signal (Vec 11) := mul (fun z => z 0) (fun z => z 7)
  let g2 : Signal (Vec 11) := mul (fun z => z 1) (fun z => z 8)
  let g3 : Signal (Vec 11) := mul (fun z => z 2) (fun z => z 7)
  let g4 : Signal (Vec 11) := mul (fun z => z 3) (fun z => z 8)
  let g5 : Signal (Vec 11) := mul (fun z => xor (z 0) (z 4)) (fun z => z 9)
  let g6 : Signal (Vec 11) := mul (fun z => xor (z 1) (z 5)) (fun z => z 10)
  let g7 : Signal (Vec 11) := mul (fun z => xor (z 2) (z 6)) (fun z => z 9)
  let g8 : Signal (Vec 11) := mul (fun z => xor (z 3) (z 4)) (fun z => z 10)
  refine .gate (r 0) (r 7)
    (.gate (weaken (r 1)) (weaken (r 8))
      (.gate (weaken (weaken (r 2))) (weaken (weaken (r 7)))
        (.gate (weaken (weaken (weaken (r 3)))) (weaken (weaken (weaken (r 8))))
          (.gate (weaken (weaken (weaken (weaken (.add (r 0) (r 4))))))
                 (weaken (weaken (weaken (weaken (r 9)))))
            (.gate (weaken (weaken (weaken (weaken (weaken (.add (r 1) (r 5)))))))
                   (weaken (weaken (weaken (weaken (weaken (r 10))))))
              (.gate (weaken (weaken (weaken (weaken (weaken (weaken (.add (r 2) (r 6))))))))
                     (weaken (weaken (weaken (weaken (weaken (weaken (r 9)))))))
                (.gate (weaken (weaken (weaken (weaken (weaken (weaken (weaken (.add (r 3) (r 4)))))))))
                       (weaken (weaken (weaken (weaken (weaken (weaken (weaken (r 10))))))))
                  (.done ?_))))))))
  rintro f ⟨m, hm, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · have : comb4 o09F 1 = plus g1 g2 := funext (fun z => by simp [comb4, o09F, b0, b1, b2, b3, plus, mul, g1, g2])
    rw [this]; exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))))))
                          (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))))
  · have : comb4 o09F 2 = plus g3 g4 := funext (fun z => by simp [comb4, o09F, b0, b1, b2, b3, plus, mul, g3, g4])
    rw [this]; exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))))
                          (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
  · have : comb4 o09F 4 = plus g5 g6 := funext (fun z => by simp [comb4, o09F, b0, b1, b2, b3, plus, mul, g5, g6])
    rw [this]; exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
                          (.base _ (Or.inl (Or.inl (Or.inr rfl))))
  · have : comb4 o09F 8 = plus g7 g8 := funext (fun z => by simp [comb4, o09F, b0, b1, b2, b3, plus, mul, g7, g8])
    rw [this]; exact .add (.base _ (Or.inl (Or.inr rfl)))
                          (.base _ (Or.inr rfl))

/-- **Exact Unrestricted Multiplicative Complexity 8** for shared-trace `(A x, A' y)`. -/
theorem shared_trace_col_exact :
    (∀ {k : Nat}, Restriction.Program k (rawInputs 11) (outFam o09F [1, 2, 4, 8]) → 8 ≤ k) ∧
    Restriction.Program 8 (rawInputs 11) (outFam o09F [1, 2, 4, 8]) :=
  ⟨shared_trace_col_lower, shared_trace_col_upper⟩

/-- Canonical shared-trace 3D difference hyperplane `tr(Δ) = 0` (`O09`). -/
def trPlane (Δ : Matrix.M) : Prop := Δ.a = Δ.d

/-- The 6 shared-trace hyperplanes of `O09`, indexed by `M ∈ GL₂(𝔽₂)`: `{Δ : tr(M Δ) = 0}`. -/
def trPlaneOf (M : Matrix.M) (Δ : Matrix.M) : Prop :=
  (Matrix.multiply M Δ).a = (Matrix.multiply M Δ).d

/-- **All-6-Spaces `O09` Transport Theorem:**
    Any linear difference space `L` containing a `GL₂ × GL₂`-conjugate of the traceless
    hyperplane `tr(Δ) = 0` (covering all 6 hyperplanes of `O09` plus `O10`) has exact
    unrestricted complexity `≥ 8` for `(A x, A' y)`. -/
theorem all_6_shared_trace_col_lower (L : Matrix.M → Prop)
    (hconj : ∃ P Q : Matrix.M, Matrix.det P = true ∧ Matrix.det Q = true ∧
      ∀ Δ, trPlane Δ → L (Matrix.multiply (Matrix.multiply P Δ) Q))
    {k : Nat} (p : Restriction.Program k (vecSpaceInputs L) (vecSpaceOutputs L)) : 8 ≤ k := by
  obtain ⟨P, Q, hP, hQ, hsub⟩ := hconj
  have p0 := vec_space_conjugate_lower P Q hP hQ hsub p
  let emb : Vec 11 → VecSpaceDom trPlane := fun z =>
    { A := ⟨z 0, z 1, z 2, z 3⟩,
      Δ := ⟨z 4, z 5, z 6, z 4⟩,
      inL := rfl,
      x0 := z 7, x1 := z 8, y0 := z 9, y1 := z 10 }
  have hp := programPull p0 emb (C := rawInputs 11) (by
    rintro f (hA | hAp | rfl | rfl | rfl | rfl)
    · rcases hA with rfl | rfl | rfl | rfl
      · exact .base _ ⟨0, rfl⟩
      · exact .base _ ⟨1, rfl⟩
      · exact .base _ ⟨2, rfl⟩
      · exact .base _ ⟨3, rfl⟩
    · rcases hAp with rfl | rfl | rfl | rfl
      · exact .add (.base _ ⟨0, rfl⟩) (.base _ ⟨4, rfl⟩)
      · exact .add (.base _ ⟨1, rfl⟩) (.base _ ⟨5, rfl⟩)
      · exact .add (.base _ ⟨2, rfl⟩) (.base _ ⟨6, rfl⟩)
      · exact .add (.base _ ⟨3, rfl⟩) (.base _ ⟨4, rfl⟩)
    · exact .base _ ⟨7, rfl⟩
    · exact .base _ ⟨8, rfl⟩
    · exact .base _ ⟨9, rfl⟩
    · exact .base _ ⟨10, rfl⟩)
  apply shared_trace_col_lower
  apply decode hp
  rintro f ⟨m, hm, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · refine .base _ ⟨_, Or.inl rfl, funext (fun z => by simp [Restriction.pull, comb4, o09F, emb, b0, b1, b2, b3])⟩
  · refine .base _ ⟨_, Or.inr (Or.inl rfl), funext (fun z => by simp [Restriction.pull, comb4, o09F, emb, b0, b1, b2, b3])⟩
  · refine .base _ ⟨_, Or.inr (Or.inr (Or.inl rfl)), funext (fun z => by simp [Restriction.pull, comb4, o09F, emb, addM, b0, b1, b2, b3])⟩
  · refine .base _ ⟨_, Or.inr (Or.inr (Or.inr rfl)), funext (fun z => by simp [Restriction.pull, comb4, o09F, emb, addM, b0, b1, b2, b3])⟩

/-- Explicit corollary for every one of the 6 `O09` shared-trace hyperplanes
    `{Δ : tr(M Δ) = 0}` indexed by `M ∈ GL₂(𝔽₂)`. -/
theorem all_6_O09_hyperplanes_col_lower (M : Matrix.M) (hM : Matrix.det M = true)
    {k : Nat} (p : Restriction.Program k (vecSpaceInputs (trPlaneOf M)) (vecSpaceOutputs (trPlaneOf M))) :
    8 ≤ k := by
  let P : Matrix.M := ⟨M.d, M.b, M.c, M.a⟩
  let Q : Matrix.M := ⟨true, false, false, true⟩
  have hP : Matrix.det P = true := by
    cases M; simp only [Matrix.det, P] at hM ⊢; simpa [Bool.and_comm] using hM
  have hQ : Matrix.det Q = true := rfl
  have hsub : ∀ Δ, trPlane Δ → trPlaneOf M (Matrix.multiply (Matrix.multiply P Δ) Q) := by
    intro Δ hΔ
    have hmul : Matrix.multiply M (Matrix.multiply (Matrix.multiply P Δ) Q) = Δ := by
      cases M with | mk a b c d =>
      cases Δ with | mk x y z w =>
      simp only [Matrix.det] at hM
      simp only [Matrix.multiply, Matrix.dot, P, Q, Matrix.M.mk.injEq]
      cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;> cases z <;> cases w <;> simp_all
    simp only [trPlaneOf, hmul]
    exact hΔ
  exact all_6_shared_trace_col_lower (trPlaneOf M) ⟨P, Q, hP, hQ, hsub⟩ p

#print axioms checkCert4_sound
#print axioms checkRestrictPol_sound
#print axioms kill_x_oracle
#print axioms kill_y_oracle_on_rep1
#print axioms depth2_rep1_lower
#print axioms shared_trace_col_lower
#print axioms shared_trace_col_upper
#print axioms shared_trace_col_exact
#print axioms all_6_shared_trace_col_lower
#print axioms all_6_O09_hyperplanes_col_lower

end BeyondStrassen.SharedTraceColLower
