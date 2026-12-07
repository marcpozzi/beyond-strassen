import ThreeByThreeLowerCore
import GeneralSharingUpper

/-! # Unconditional General `n × n` and Rectangular `⟨n, m, p⟩` Lower Bounds
    for Unrestricted Boolean XOR–AND Circuits over `F_2`

    Pure-kernel Lean 4 formalization (zero `sorry`, zero `native_decide`, zero Mathlib,
    standard axioms `[propext, Classical.choice, Quot.sound]` only) of:

    1. **Master Quotient-Rank Elimination Theorem (`quotient_rrank_elim`):**
       For any dimensions `n, m, p` and nested mask subspaces `G ⊆ W ⊆ F_2^{n × p}`,
       any unrestricted XOR–AND circuit of `k` AND gates computing `W` yields a circuit
       computing `G` with `k - m · (rrank W - rrank G)` AND gates (and symmetrically on the
       left via `program_transpose` + `quotient_rrank_elim`).
    2. **Grassmann `2 × p` Subspace Elimination & Cut Theorem (`two_by_p_subspace_lower`):**
       For every `m ≥ 1`, every `p`, and every subspace `W ⊆ F_2^{2 × p}` with
       `rrank W + 1 ≤ dim W`,
         `(rrank W + 1) * m + (dim W - rrank W - 1) ≤ MC_∧(W)`.
    3. **General Rectangular Matrix Multiplication Lower Bound (`general_rect_matrix_lower`):**
       For every `n ≥ 2`, `m ≥ 1`, `p ≥ 2`,
         `(n + p - 1) * m + max n p - 1 ≤ MC_∧(⟨n, m, p⟩)`.
    4. **Unrestricted Boolean Alder–Strassen Theorem (`general_n_matrix_lower`, `general_n_matrix_bounds`):**
       For every `n ≥ 1`, on the canonical `rectInputsN n n` / `rectOutputsN n n` interface:
         `2 * n^2 - 1 ≤ MC_∧(⟨n, n, n⟩) ≤ n(n - 1)/2 + n · n(n + 1)/2`.
    5. **Exact Infinite Family (`two_by_two_by_c_exact`):**
       For every `c ≥ 1`, matching `GeneralSharingUpper.general_rect_upper 2 c` to the exact gate:
         `MC_∧(⟨2, 2, c⟩) = 3 * c + 1`. -/
namespace BeyondStrassen.GeneralNMatrixLower

open BeyondStrassen.Restriction
open BeyondStrassen.ThreeByThreeLowerCore
open BeyondStrassen.GeneralSharingUpper

/-! ### 1. Finite `F_2` Vectors and `xorFin` Algebra -/

abbrev Vec (N : Nat) := Fin N → Bool

def vzero {N : Nat} : Vec N := fun _ => false

def vxor {N : Nat} (u v : Vec N) : Vec N := fun i => xor (u i) (v i)

def vscale {N : Nat} (b : Bool) (v : Vec N) : Vec N := fun i => b && v i

def vbasis {N : Nat} (i : Fin N) : Vec N := fun j => decide (i = j)

def vcons {N : Nat} (b : Bool) (v : Vec N) : Vec (N + 1) := Fin.cases b v

def vtail {N : Nat} (v : Vec (N + 1)) : Vec N := fun i => v i.succ

def xorFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (f ⟨0, Nat.zero_lt_succ n⟩) (xorFin n (fun i => f i.succ))

def vdot {N : Nat} (u v : Vec N) : Bool := xorFin N (fun i => u i && v i)

def vcomb {N k : Nat} (c : Fin k → Bool) (B : Fin k → Vec N) : Vec N :=
  fun idx => xorFin k (fun i => c i && B i idx)

theorem vxor_comm {N : Nat} (u v : Vec N) : vxor u v = vxor v u :=
  funext fun i => Bool.xor_comm (u i) (v i)

theorem vxor_assoc {N : Nat} (u v w : Vec N) : vxor (vxor u v) w = vxor u (vxor v w) :=
  funext fun i => Bool.xor_assoc (u i) (v i) (w i)

theorem vxor_zero_left {N : Nat} (u : Vec N) : vxor vzero u = u :=
  funext fun i => Bool.false_xor (u i)

theorem vxor_zero_right {N : Nat} (u : Vec N) : vxor u vzero = u :=
  funext fun i => Bool.xor_false (u i)

theorem vxor_self {N : Nat} (u : Vec N) : vxor u u = vzero :=
  funext fun i => Bool.xor_self (u i)

theorem vxor_eq_zero_iff {N : Nat} (u v : Vec N) : vxor u v = vzero ↔ u = v := by
  constructor
  · intro h; funext i
    have hi := congrFun h i
    simp only [vxor, vzero] at hi
    cases h1 : u i <;> cases h2 : v i <;> simp [h1, h2] at hi ⊢
  · rintro rfl; exact vxor_self u

theorem vscale_false {N : Nat} (v : Vec N) : vscale false v = vzero :=
  funext fun _ => rfl

theorem vscale_true {N : Nat} (v : Vec N) : vscale true v = v :=
  funext fun i => Bool.true_and (v i)

theorem xorFin_zero (n : Nat) : xorFin n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [xorFin, ih]

theorem xorFin_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    xorFin n f = xorFin n g := by
  have : f = g := funext h
  rw [this]

theorem xorFin_xor (n : Nat) (f g : Fin n → Bool) :
    xorFin n (fun i => xor (f i) (g i)) = xor (xorFin n f) (xorFin n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorFin, ih]
    generalize f ⟨0, Nat.zero_lt_succ n⟩ = a
    generalize g ⟨0, Nat.zero_lt_succ n⟩ = b
    generalize xorFin n (fun i => f i.succ) = c
    generalize xorFin n (fun i => g i.succ) = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xorFin_and_left (n : Nat) (b : Bool) (f : Fin n → Bool) :
    xorFin n (fun i => b && f i) = (b && xorFin n f) := by
  cases b
  · simpa using xorFin_zero n
  · simp only [Bool.true_and]

theorem xorFin_and_right (n : Nat) (f : Fin n → Bool) (b : Bool) :
    xorFin n (fun i => f i && b) = (xorFin n f && b) := by
  rw [xorFin_congr (fun i => Bool.and_comm (f i) b), xorFin_and_left, Bool.and_comm]

theorem xorFin_single {n : Nat} (i0 : Fin n) (f : Fin n → Bool)
    (h0 : ∀ i : Fin n, i ≠ i0 → f i = false) :
    xorFin n f = f i0 := by
  induction n with
  | zero => exact i0.elim0
  | succ n ih =>
    revert h0
    refine Fin.cases ?_ ?_ i0
    · intro h0
      simp only [xorFin]
      have hrest : xorFin n (fun i => f i.succ) = false := by
        rw [xorFin_congr (fun i => h0 i.succ (Fin.succ_ne_zero i))]
        exact xorFin_zero n
      rw [hrest, Bool.xor_false]
      rfl
    · intro j h0
      simp only [xorFin]
      have hhead : f ⟨0, Nat.zero_lt_succ n⟩ = false := h0 0 (Fin.succ_ne_zero j).symm
      rw [hhead, Bool.false_xor]
      exact ih j (fun i => f i.succ) (fun i hi => h0 i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

theorem xorFin_comm (n m : Nat) (f : Fin n → Fin m → Bool) :
    xorFin n (fun i => xorFin m (fun j => f i j)) =
    xorFin m (fun j => xorFin n (fun i => f i j)) := by
  induction n with
  | zero => simp [xorFin, xorFin_zero]
  | succ n ih =>
    simp only [xorFin, ih]
    rw [← xorFin_xor]

theorem xorFin_last (n : Nat) (F : Fin (n + 1) → Bool) :
    xorFin (n + 1) F = xor (xorFin n (fun i => F i.castSucc)) (F ⟨n, Nat.lt_succ_self n⟩) := by
  induction n with
  | zero => simp [xorFin]
  | succ n ih =>
    change xor (F ⟨0, Nat.zero_lt_succ (n + 1)⟩) (xorFin (n + 1) (fun i => F i.succ)) =
      xor (xor (F ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).castSucc)) (xorFin n (fun i => F i.succ.castSucc)))
          (F ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
    rw [ih (fun i => F i.succ), Bool.xor_assoc]
    rfl

theorem xorFin_cast {a b : Nat} (h : a = b) (f : Fin a → Bool) :
    xorFin a f = xorFin b (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem xorFin_add (a b : Nat) (f : Fin (a + b) → Bool) :
    xorFin (a + b) f =
      xor (xorFin a (fun i => f ⟨i.val, by omega⟩))
          (xorFin b (fun j => f ⟨a + j.val, by omega⟩)) := by
  induction a with
  | zero =>
    simp only [xorFin, Bool.false_xor]
    rw [xorFin_cast (Nat.zero_add b) f]
    exact xorFin_congr fun j => congrArg f (Fin.ext (by simp))
  | succ a ih =>
    have hstep : xorFin (a + 1 + b) f =
        xor (f ⟨0, by omega⟩) (xorFin (a + b) (fun k : Fin (a + b) => f ⟨k.val + 1, by omega⟩)) := by
      rw [xorFin_cast (show a + 1 + b = (a + b) + 1 by omega) f]
      rfl
    rw [hstep, ih (fun k : Fin (a + b) => f ⟨k.val + 1, by omega⟩)]
    simp only [xorFin, Bool.xor_assoc]
    congr 1
    congr 1
    exact xorFin_congr fun j => congrArg f (Fin.ext (by dsimp; omega))

theorem xorFin_mul (a b : Nat) (f : Fin (a * b) → Bool) :
    xorFin (a * b) f =
      xorFin a (fun i => xorFin b (fun j => f ⟨i.val * b + j.val, by
        have h1 : i.val * b + j.val < (i.val + 1) * b := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b i.isLt
        omega⟩)) := by
  induction a with
  | zero =>
    rw [xorFin_cast (Nat.zero_mul b) f]; rfl
  | succ a ih =>
    have hm : (a + 1) * b = b + a * b := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hsplit : xorFin ((a + 1) * b) f =
        xor (xorFin b (fun j => f ⟨j.val, by have := j.isLt; rw [hm]; omega⟩))
            (xorFin (a * b) (fun k => f ⟨b + k.val, by have := k.isLt; rw [hm]; omega⟩)) := by
      rw [xorFin_cast hm f, xorFin_add]
    rw [hsplit, ih]
    simp only [xorFin]
    congr 1
    · exact xorFin_congr fun j => congrArg f (Fin.ext (by simp))
    · exact xorFin_congr fun i => xorFin_congr fun j =>
        congrArg f (Fin.ext (by dsimp [Fin.succ]; rw [Nat.add_mul, Nat.one_mul]; omega))

/-- Swapping `0` with `p` in `Fin (k + 1)` preserves `xorFin`. -/
def swap0 {k : Nat} (p : Fin (k + 1)) (i : Fin (k + 1)) : Fin (k + 1) :=
  if i = 0 then p
  else if i = p then 0
  else i

theorem swap0_invol {k : Nat} (p i : Fin (k + 1)) : swap0 p (swap0 p i) = i := by
  unfold swap0
  by_cases h0 : i = 0
  · subst h0
    by_cases hp : p = 0 <;> simp [hp]
  · by_cases hp : i = p
    · subst hp; simp [h0]
    · simp [h0, hp]

theorem swap0_zero {k : Nat} (p : Fin (k + 1)) : swap0 p 0 = p := by
  simp [swap0]

theorem swap0_self {k : Nat} (p : Fin (k + 1)) : swap0 p p = 0 := by
  unfold swap0
  by_cases h : p = 0 <;> simp [h]

theorem xorFin_swap0 {k : Nat} (p : Fin (k + 1)) (f : Fin (k + 1) → Bool) :
    xorFin (k + 1) (fun i => f (swap0 p i)) = xorFin (k + 1) f := by
  by_cases hp : p = 0
  · subst hp
    exact xorFin_congr fun i => by
      by_cases hi : i = 0 <;> simp [swap0, hi]
  · refine Fin.cases (fun h => absurd rfl h) (fun q _ => ?_) p hp
    simp only [xorFin]
    have h0eq : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = 0 := rfl
    rw [h0eq, swap0_zero]
    have hdiff : ∀ i : Fin k,
        xor (f (swap0 q.succ i.succ)) (f i.succ) =
        if i = q then xor (f 0) (f q.succ) else false := by
      intro i
      by_cases hi : i = q
      · subst hi
        rw [swap0_self]; simp
      · have hne : i.succ ≠ q.succ := fun h => hi (Fin.succ_inj.mp h)
        have hnz : i.succ ≠ 0 := Fin.succ_ne_zero i
        simp [swap0, hne, hnz, hi]
    have hsum : xor (xorFin k (fun i => f (swap0 q.succ i.succ))) (xorFin k (fun i => f i.succ)) =
        xor (f 0) (f q.succ) := by
      rw [← xorFin_xor, xorFin_congr hdiff]
      rw [xorFin_single q _ (fun i hi => by simp [hi])]
      simp
    generalize f 0 = a at hsum ⊢
    generalize f q.succ = b at hsum ⊢
    generalize xorFin k (fun i => f (swap0 q.succ i.succ)) = s1 at hsum ⊢
    generalize xorFin k (fun i => f i.succ) = s2 at hsum ⊢
    cases a <;> cases b <;> cases s1 <;> cases s2 <;> simp at hsum ⊢

theorem vdot_comm {N : Nat} (u v : Vec N) : vdot u v = vdot v u :=
  xorFin_congr fun i => Bool.and_comm (u i) (v i)

theorem vdot_zero_left {N : Nat} (v : Vec N) : vdot vzero v = false := by
  simp only [vdot, vzero, Bool.false_and]; exact xorFin_zero N

theorem vdot_zero_right {N : Nat} (u : Vec N) : vdot u vzero = false := by
  rw [vdot_comm]; exact vdot_zero_left u

theorem vdot_xor_left {N : Nat} (u1 u2 v : Vec N) :
    vdot (vxor u1 u2) v = xor (vdot u1 v) (vdot u2 v) := by
  simp only [vdot, vxor]; rw [← xorFin_xor]
  exact xorFin_congr fun i => by cases u1 i <;> cases u2 i <;> cases v i <;> rfl

theorem vdot_xor_right {N : Nat} (u v1 v2 : Vec N) :
    vdot u (vxor v1 v2) = xor (vdot u v1) (vdot u v2) := by
  rw [vdot_comm, vdot_xor_left, vdot_comm v1, vdot_comm v2]

theorem vdot_vbasis_left {N : Nat} (i : Fin N) (v : Vec N) : vdot (vbasis i) v = v i := by
  simp only [vdot, vbasis]
  rw [xorFin_single i]
  · simp
  · intro j hj
    have hne : ¬ (i = j) := fun h => hj h.symm
    simp [hne]

theorem vdot_vbasis_right {N : Nat} (u : Vec N) (j : Fin N) : vdot u (vbasis j) = u j := by
  rw [vdot_comm]; exact vdot_vbasis_left j u

theorem vdot_vcons {N : Nat} (a b : Bool) (u v : Vec N) :
    vdot (vcons a u) (vcons b v) = xor (a && b) (vdot u v) := rfl

theorem vdot_vcomb_left {N k : Nat} (c : Fin k → Bool) (B : Fin k → Vec N) (x : Vec N) :
    vdot (vcomb c B) x = xorFin k (fun i => c i && vdot (B i) x) := by
  simp only [vdot, vcomb]
  rw [xorFin_congr (fun idx => (xorFin_and_right k _ (x idx)).symm)]
  rw [xorFin_comm]
  exact xorFin_congr fun i => by
    rw [← xorFin_and_left]
    exact xorFin_congr fun idx => Bool.and_assoc _ _ _

theorem vdot_vcomb_right {N k : Nat} (x : Vec N) (c : Fin k → Bool) (B : Fin k → Vec N) :
    vdot x (vcomb c B) = xorFin k (fun i => c i && vdot x (B i)) := by
  rw [vdot_comm, vdot_vcomb_left]
  exact xorFin_congr fun i => by rw [vdot_comm]

theorem vcomb_zero {N k : Nat} (B : Fin k → Vec N) : vcomb (fun _ => false) B = vzero :=
  funext fun _ => by simp only [vcomb, Bool.false_and, xorFin_zero]; rfl

theorem vcomb_xor {N k : Nat} (c1 c2 : Fin k → Bool) (B : Fin k → Vec N) :
    vcomb (vxor c1 c2) B = vxor (vcomb c1 B) (vcomb c2 B) := by
  funext idx
  simp only [vcomb, vxor]
  rw [← xorFin_xor]
  exact xorFin_congr fun i => by cases c1 i <;> cases c2 i <;> cases B i idx <;> rfl

theorem vcomb_basis {N k : Nat} (i0 : Fin k) (B : Fin k → Vec N) :
    vcomb (vbasis i0) B = B i0 := by
  funext idx
  simp only [vcomb, vbasis]
  rw [xorFin_single i0]
  · simp
  · intro i hi
    have hne : ¬ (i0 = i) := fun h => hi h.symm
    simp [hne]

theorem vcomb_succ {N k : Nat} (c : Fin (k + 1) → Bool) (B : Fin (k + 1) → Vec N) :
    vcomb c B = vxor (vscale (c 0) (B 0)) (vcomb (fun i => c i.succ) (fun i => B i.succ)) := by
  funext idx; rfl

theorem vcomb_vcomb {N d1 d2 : Nat} (a : Fin d1 → Bool) (C : Fin d1 → Fin d2 → Bool)
    (B : Fin d2 → Vec N) :
    vcomb a (fun i => vcomb (C i) B) = vcomb (fun j => xorFin d1 (fun i => a i && C i j)) B := by
  funext idx
  simp only [vcomb]
  rw [xorFin_congr (fun i => (xorFin_and_left d2 (a i) _).symm)]
  rw [xorFin_comm]
  exact xorFin_congr fun j => by
    rw [← xorFin_and_right]
    exact xorFin_congr fun i => (Bool.and_assoc _ _ _).symm

/-! ### 2. Self-Contained `F_2` Linear Algebra: Dual Bases, Subspaces, Dimension, Rank–Nullity, Grassmann -/

def LinIndep {N k : Nat} (B : Fin k → Vec N) : Prop :=
  ∀ c : Fin k → Bool, vcomb c B = vzero → ∀ i, c i = false

def Span {N k : Nat} (B : Fin k → Vec N) (v : Vec N) : Prop :=
  ∃ c : Fin k → Bool, v = vcomb c B

structure Subspace (N : Nat) where
  mem : Vec N → Prop
  zero_mem : mem vzero
  add_mem : ∀ {u v}, mem u → mem v → mem (vxor u v)

def fullSpace (N : Nat) : Subspace N where
  mem _ := True
  zero_mem := trivial
  add_mem _ _ := trivial

def spanSubspace {N k : Nat} (B : Fin k → Vec N) : Subspace N where
  mem := Span B
  zero_mem := ⟨fun _ => false, (vcomb_zero B).symm⟩
  add_mem := by
    rintro u v ⟨c1, rfl⟩ ⟨c2, rfl⟩
    exact ⟨vxor c1 c2, (vcomb_xor c1 c2 B).symm⟩

def IsBasis {N : Nat} (W : Subspace N) {d : Nat} (B : Fin d → Vec N) : Prop :=
  LinIndep B ∧ (∀ i, W.mem (B i)) ∧ (∀ v, W.mem v → Span B v)

theorem span_mem_of_basis {N k : Nat} {W : Subspace N} {B : Fin k → Vec N}
    (hB : ∀ i, W.mem (B i)) {v : Vec N} (hv : Span B v) : W.mem v := by
  obtain ⟨c, rfl⟩ := hv
  induction k with
  | zero =>
    have : vcomb c B = vzero := funext fun _ => rfl
    rw [this]; exact W.zero_mem
  | succ k ih =>
    rw [vcomb_succ]
    apply W.add_mem
    · cases c 0
      · rw [vscale_false]; exact W.zero_mem
      · rw [vscale_true]; exact hB 0
    · exact ih (fun i => hB i.succ) (fun i => c i.succ)

theorem linIndep_swap0 {N k : Nat} {B : Fin (k + 1) → Vec N} (p : Fin (k + 1))
    (h : LinIndep B) : LinIndep (fun i => B (swap0 p i)) := by
  intro c hc i
  have hc' : vcomb (fun j => c (swap0 p j)) B = vzero := by
    funext idx
    have hidx := congrFun hc idx
    simp only [vcomb, vzero] at hidx ⊢
    rw [← xorFin_swap0 p]
    simpa only [swap0_invol] using hidx
  have hzero := h (fun j => c (swap0 p j)) hc' (swap0 p i)
  simpa only [swap0_invol] using hzero

/-- **Dual Basis & Length Bound Theorem:**
    Every linearly independent family `u : Fin k → Vec N` admits a dual family `x : Fin k → Vec N`
    with `vdot (u i) (x j) = decide (i = j)` AND satisfies `k ≤ N`. -/
theorem dual_basis_and_le : ∀ {N k : Nat} (u : Fin k → Vec N), LinIndep u →
    k ≤ N ∧ ∃ x : Fin k → Vec N, ∀ i j : Fin k, vdot (u i) (x j) = decide (i = j) := by
  intro N
  induction N with
  | zero =>
    intro k u hu
    cases k with
    | zero => exact ⟨Nat.zero_le 0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k =>
      exfalso
      have h0 : u 0 = vzero := funext fun i => i.elim0
      have hc : vcomb (vbasis 0) u = vzero := by rw [vcomb_basis, h0]
      have hf := hu (vbasis 0) hc 0
      simp [vbasis] at hf
  | succ N ih =>
    intro k u hu
    cases k with
    | zero => exact ⟨Nat.zero_le _, fun i => i.elim0, fun i => i.elim0⟩
    | succ k =>
      by_cases hex : ∃ p : Fin (k + 1), u p ⟨0, Nat.zero_lt_succ N⟩ = true
      · obtain ⟨p, hp⟩ := hex
        let u' : Fin (k + 1) → Vec (N + 1) := fun i => u (swap0 p i)
        have hu' : LinIndep u' := linIndep_swap0 p hu
        have hu'0 : u' 0 ⟨0, Nat.zero_lt_succ N⟩ = true := by
          dsimp only [u']; rw [swap0_zero]; exact hp
        let uTail : Fin k → Vec N := fun i =>
          vtail (if u' i.succ ⟨0, Nat.zero_lt_succ N⟩ then vxor (u' i.succ) (u' 0) else u' i.succ)
        have huTail : LinIndep uTail := by
          intro c hc i
          let c0 : Bool := xorFin k (fun j => c j && u' j.succ ⟨0, Nat.zero_lt_succ N⟩)
          let cFull : Fin (k + 1) → Bool := Fin.cases c0 c
          have hfull : vcomb cFull u' = vzero := by
            funext idx
            refine Fin.cases ?_ ?_ idx
            · change xor (c0 && u' 0 ⟨0, Nat.zero_lt_succ N⟩)
                (xorFin k (fun j => c j && u' j.succ ⟨0, Nat.zero_lt_succ N⟩)) = false
              rw [hu'0, Bool.and_true]; exact Bool.xor_self _
            · intro j
              have hj := congrFun hc j
              simp only [vcomb, vzero] at hj ⊢
              change xor (c0 && u' 0 j.succ) (xorFin k (fun r => c r && u' r.succ j.succ)) = false
              rw [← hj]
              have hterm : ∀ r : Fin k,
                  (c r && uTail r j) =
                  xor (c r && u' r.succ ⟨0, Nat.zero_lt_succ N⟩ && u' 0 j.succ)
                      (c r && u' r.succ j.succ) := by
                intro r
                simp only [uTail, vtail]
                cases hbit : u' r.succ ⟨0, Nat.zero_lt_succ N⟩
                · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and, Bool.false_xor]
                · simp only [↓reduceIte, Bool.and_true, vxor]
                  cases c r <;> cases u' r.succ j.succ <;> cases u' 0 j.succ <;> rfl
              rw [xorFin_congr hterm, xorFin_xor, xorFin_and_right]
          exact hu' cFull hfull i.succ
        obtain ⟨hle, xs', hxs'⟩ := ih uTail huTail
        -- Lift `xs'` to dual basis `xs` of `u'`!
        let xTail : Fin k → Vec (N + 1) := fun j => vcons (vdot (vtail (u' 0)) (xs' j)) (xs' j)
        have hxTail0 : ∀ j : Fin k, vdot (u' 0) (xTail j) = false := fun j => by
          change xor (u' 0 ⟨0, Nat.zero_lt_succ N⟩ && vdot (vtail (u' 0)) (xs' j))
                     (vdot (vtail (u' 0)) (xs' j)) = false
          rw [hu'0, Bool.true_and, Bool.xor_self]
        have hxTailS : ∀ i j : Fin k, vdot (u' i.succ) (xTail j) = decide (i = j) := fun i j => by
          have h1 := hxs' i j
          rw [← h1]
          change xor (u' i.succ ⟨0, Nat.zero_lt_succ N⟩ && vdot (vtail (u' 0)) (xs' j))
                     (vdot (vtail (u' i.succ)) (xs' j)) = vdot (uTail i) (xs' j)
          simp only [uTail]
          cases hbit : u' i.succ ⟨0, Nat.zero_lt_succ N⟩
          · simp
          · simp only [Bool.true_and, ↓reduceIte]
            have hvt : vtail (vxor (u' i.succ) (u' 0)) = vxor (vtail (u' i.succ)) (vtail (u' 0)) := rfl
            rw [hvt, vdot_xor_left, Bool.xor_comm]
        let x0 : Vec (N + 1) := vxor (vbasis ⟨0, Nat.zero_lt_succ N⟩)
          (vcomb (fun r => u' r.succ ⟨0, Nat.zero_lt_succ N⟩) xTail)
        let xs'Full : Fin (k + 1) → Vec (N + 1) := Fin.cases x0 xTail
        have hxsFull : ∀ i j : Fin (k + 1), vdot (u' i) (xs'Full j) = decide (i = j) := by
          intro i j
          refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
          · -- i = 0, j = 0
            simp only [xs'Full, Fin.cases_zero, x0, vdot_xor_right, vdot_vbasis_right, hu'0,
              vdot_vcomb_right]
            rw [xorFin_congr (fun r => by rw [hxTail0 r, Bool.and_false]), xorFin_zero]
            rfl
          · -- i = 0, j = succ
            intro j
            simp only [xs'Full, Fin.cases_succ, hxTail0]
            have hne : (0 : Fin (k + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
            simp [hne]
          · -- i = succ, j = 0
            intro i
            simp only [xs'Full, Fin.cases_zero, x0, vdot_xor_right, vdot_vbasis_right, vdot_vcomb_right]
            rw [xorFin_congr (fun r => by rw [hxTailS i r])]
            rw [xorFin_single i _ (fun r hr => by
              have hne : ¬ (i = r) := fun h => hr h.symm
              simp [hne])]
            simp only [decide_true, Bool.and_true, Bool.xor_self]
            have hne : i.succ ≠ (0 : Fin (k + 1)) := Fin.succ_ne_zero i
            simp [hne]
          · -- i = succ, j = succ
            intro i j
            simp only [xs'Full, Fin.cases_succ, hxTailS]
            simp
        refine ⟨by omega, fun j => xs'Full (swap0 p j), fun i j => ?_⟩
        have h := hxsFull (swap0 p i) (swap0 p j)
        simp only [u', swap0_invol] at h
        rw [h]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : swap0 p i ≠ swap0 p j := fun heq =>
            hij (by rw [← swap0_invol p i, ← swap0_invol p j, heq])
          simp [hij, hne]
      · -- All `u i 0 = false`!
        have hall0 : ∀ i : Fin (k + 1), u i ⟨0, Nat.zero_lt_succ N⟩ = false := by
          intro i
          cases hbit : u i ⟨0, Nat.zero_lt_succ N⟩
          · rfl
          · exact False.elim (hex ⟨i, hbit⟩)
        let uTail : Fin (k + 1) → Vec N := fun i => vtail (u i)
        have huTail : LinIndep uTail := by
          intro c hc i
          apply hu c _ i
          funext idx
          refine Fin.cases ?_ ?_ idx
          · change xorFin (k + 1) (fun j => c j && u j ⟨0, Nat.zero_lt_succ N⟩) = false
            rw [xorFin_congr (fun j => by rw [hall0 j, Bool.and_false]), xorFin_zero]
          · intro j; exact congrFun hc j
        obtain ⟨hle, xs', hxs'⟩ := ih uTail huTail
        refine ⟨by omega, fun j => vcons false (xs' j), fun i j => ?_⟩
        change xor (u i ⟨0, Nat.zero_lt_succ N⟩ && false) (vdot (vtail (u i)) (xs' j)) = decide (i = j)
        simp only [Bool.and_false, Bool.false_xor]
        exact hxs' i j

theorem linIndep_le_dim {N k : Nat} {u : Fin k → Vec N} (h : LinIndep u) : k ≤ N :=
  (dual_basis_and_le u h).1

theorem vdot_surj_of_linIndep {N k : Nat} {u : Fin k → Vec N} (h : LinIndep u) :
    ∀ target : Vec k, ∃ x : Vec N, ∀ i : Fin k, vdot (u i) x = target i := by
  obtain ⟨_, xs, hxs⟩ := dual_basis_and_le u h
  intro target
  refine ⟨vcomb target xs, fun i => ?_⟩
  rw [vdot_vcomb_right, xorFin_congr (fun j => by rw [hxs i j])]
  rw [xorFin_single i _ (fun j hj => by
    have hne : ¬ (i = j) := fun h => hj h.symm
    simp [hne])]
  simp

theorem linIndep_le_span {N d1 d2 : Nat} {B1 : Fin d1 → Vec N} {B2 : Fin d2 → Vec N}
    (h1 : LinIndep B1) (hsub : ∀ i, Span B2 (B1 i)) : d1 ≤ d2 := by
  let C : Fin d1 → Vec d2 := fun i => Classical.choose (hsub i)
  have hC : ∀ i, B1 i = vcomb (C i) B2 := fun i => Classical.choose_spec (hsub i)
  have hCind : LinIndep C := by
    intro a ha i
    apply h1 a _ i
    have heq : vcomb a B1 = vcomb a (fun r => vcomb (C r) B2) :=
      funext fun idx => xorFin_congr fun r => by rw [hC r]
    rw [heq, vcomb_vcomb]
    have hzero : (fun j => xorFin d1 (fun r => a r && C r j)) = (fun _ => false) := ha
    rw [hzero]; exact vcomb_zero B2
  exact linIndep_le_dim hCind

theorem basis_dim_unique {N d1 d2 : Nat} {W : Subspace N}
    {B1 : Fin d1 → Vec N} {B2 : Fin d2 → Vec N}
    (h1 : IsBasis W B1) (h2 : IsBasis W B2) : d1 = d2 := by
  have le1 := linIndep_le_span h1.1 (fun i => h2.2.2 _ (h1.2.1 i))
  have le2 := linIndep_le_span h2.1 (fun i => h1.2.2 _ (h2.2.1 i))
  omega

/-- Extend any linearly independent family inside `W` to a basis of `W`. -/
theorem extend_to_basis {N : Nat} (W : Subspace N) :
    ∀ (gap d0 : Nat), d0 + gap = N →
      ∀ (B0 : Fin d0 → Vec N), LinIndep B0 → (∀ i, W.mem (B0 i)) →
        ∃ (d : Nat) (B : Fin d → Vec N) (hle : d0 ≤ d),
          IsBasis W B ∧ ∀ i : Fin d0, B ⟨i.val, by omega⟩ = B0 i := by
  intro gap
  induction gap with
  | zero =>
    intro d0 hd0 B0 hli hmem
    refine ⟨d0, B0, Nat.le_refl d0, ⟨hli, hmem, ?_⟩, fun _ => rfl⟩
    intro v hv
    by_cases hsp : Span B0 v
    · exact hsp
    · exfalso
      let B1 : Fin (d0 + 1) → Vec N := Fin.cases v B0
      have hli1 : LinIndep B1 := by
        intro c hc
        have hc0 : c 0 = false := by
          cases h0 : c 0
          · rfl
          · exfalso; apply hsp
            refine ⟨fun i => c i.succ, ?_⟩
            rw [vcomb_succ, h0, vscale_true] at hc
            exact (vxor_eq_zero_iff _ _).mp hc
        intro i
        refine Fin.cases hc0 (fun j => ?_) i
        rw [vcomb_succ, hc0, vscale_false, vxor_zero_left] at hc
        exact hli (fun r => c r.succ) hc j
      have hle := linIndep_le_dim hli1
      omega
  | succ gap ih =>
    intro d0 hd0 B0 hli hmem
    by_cases hall : ∀ v, W.mem v → Span B0 v
    · exact ⟨d0, B0, Nat.le_refl d0, ⟨hli, hmem, hall⟩, fun _ => rfl⟩
    · have hex : ∃ v, W.mem v ∧ ¬ Span B0 v :=
        Classical.byContradiction fun hnone =>
          hall fun v hv => Classical.byContradiction fun hnsp => hnone ⟨v, hv, hnsp⟩
      obtain ⟨v, hv, hnsp⟩ := hex
      let B1 : Fin (d0 + 1) → Vec N := fun i =>
        if h : i.val < d0 then B0 ⟨i.val, h⟩ else v
      have hB1_cast : ∀ i : Fin d0, B1 i.castSucc = B0 i := fun i => by simp [B1, i.isLt]
      have hB1_last : B1 ⟨d0, Nat.lt_succ_self d0⟩ = v := by simp [B1]
      have hli1 : LinIndep B1 := by
        intro c hc
        have hlast : c ⟨d0, Nat.lt_succ_self d0⟩ = false := by
          cases hl : c ⟨d0, Nat.lt_succ_self d0⟩
          · rfl
          · exfalso; apply hnsp
            refine ⟨fun i => c i.castSucc, ?_⟩
            funext idx
            have hidx := congrFun hc idx
            simp only [vcomb, vzero] at hidx ⊢
            rw [xorFin_last, hl, Bool.true_and, hB1_last] at hidx
            rw [xorFin_congr (fun i => by rw [hB1_cast i])] at hidx
            generalize xorFin d0 (fun i => c i.castSucc && B0 i idx) = s at hidx ⊢
            cases s <;> cases hvi : v idx <;> simp [hvi] at hidx ⊢
        intro i
        by_cases hi : i.val < d0
        · have hc' : vcomb (fun j => c j.castSucc) B0 = vzero := by
            funext idx
            have hidx := congrFun hc idx
            simp only [vcomb, vzero] at hidx ⊢
            rw [xorFin_last, hlast, Bool.false_and, Bool.xor_false] at hidx
            rw [xorFin_congr (fun j => by rw [hB1_cast j])] at hidx
            exact hidx
          exact hli (fun j => c j.castSucc) hc' ⟨i.val, hi⟩
        · have heq : i = ⟨d0, Nat.lt_succ_self d0⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; exact hlast
      have hmem1 : ∀ i : Fin (d0 + 1), W.mem (B1 i) := fun i => by
        by_cases hi : i.val < d0
        · simp only [B1, hi, ↓reduceDIte]; exact hmem _
        · simp only [B1, hi, ↓reduceDIte]; exact hv
      obtain ⟨d, B, hle, hbas, hext⟩ := ih (d0 + 1) (by omega) B1 hli1 hmem1
      refine ⟨d, B, by omega, hbas, fun i => ?_⟩
      have h1 := hext i.castSucc
      simpa [hB1_cast i] using h1

theorem exists_basis {N : Nat} (W : Subspace N) :
    ∃ (d : Nat) (B : Fin d → Vec N), IsBasis W B := by
  obtain ⟨d, B, _, hbas, _⟩ := extend_to_basis W N 0 (by omega)
    (fun i => i.elim0) (fun _ _ i => i.elim0) (fun i => i.elim0)
  exact ⟨d, B, hbas⟩

noncomputable def dim {N : Nat} (W : Subspace N) : Nat :=
  Classical.choose (exists_basis W)

theorem dim_eq_of_isBasis {N d : Nat} {W : Subspace N} {B : Fin d → Vec N}
    (h : IsBasis W B) : dim W = d := by
  obtain ⟨B0, hB0⟩ := Classical.choose_spec (exists_basis W)
  exact basis_dim_unique hB0 h

theorem exists_basis_dim {N : Nat} (W : Subspace N) :
    ∃ B : Fin (dim W) → Vec N, IsBasis W B :=
  Classical.choose_spec (exists_basis W)

theorem dim_le {N : Nat} (W : Subspace N) : dim W ≤ N := by
  obtain ⟨B, hB⟩ := exists_basis_dim W
  exact linIndep_le_dim hB.1

theorem dim_fullSpace (N : Nat) : dim (fullSpace N) = N := by
  apply dim_eq_of_isBasis (B := fun i : Fin N => vbasis i)
  refine ⟨?_, fun _ => trivial, ?_⟩
  · intro c hc i
    have hi := congrFun hc i
    simp only [vcomb, vzero, vbasis] at hi
    rw [xorFin_single i _ (fun j hj => by simp [hj])] at hi
    simpa using hi
  · intro v _
    refine ⟨v, funext fun j => ?_⟩
    simp only [vcomb, vbasis]
    rw [xorFin_single j _ (fun i hi => by simp [hi])]
    simp

theorem dim_mono {N : Nat} {G W : Subspace N} (hsub : ∀ v, G.mem v → W.mem v) :
    dim G ≤ dim W := by
  obtain ⟨Bg, hBg⟩ := exists_basis_dim G
  obtain ⟨Bw, hBw⟩ := exists_basis_dim W
  exact linIndep_le_span hBg.1 (fun i => hBw.2.2 _ (hsub _ (hBg.2.1 i)))

theorem dim_eq_of_mem_iff {N : Nat} {W1 W2 : Subspace N}
    (h : ∀ v, W1.mem v ↔ W2.mem v) : dim W1 = dim W2 :=
  Nat.le_antisymm (dim_mono fun v hv => (h v).mp hv) (dim_mono fun v hv => (h v).mpr hv)

theorem eq_zero_of_dim_zero {N : Nat} {W : Subspace N} (hd : dim W = 0)
    {v : Vec N} (hv : W.mem v) : v = vzero := by
  obtain ⟨B, hB⟩ := exists_basis_dim W
  obtain ⟨c, rfl⟩ := hB.2.2 v hv
  funext idx
  simp only [vcomb, vzero]
  rw [xorFin_cast hd]; rfl

/-- Given `G ⊆ W`, extend a basis of `G` to a basis of `W`, obtaining `dim W - dim G`
    complementary basis vectors `E` whose span intersects `G` trivially. -/
theorem subspace_complement {N : Nat} {G W : Subspace N} (hGW : ∀ v, G.mem v → W.mem v) :
    ∃ E : Fin (dim W - dim G) → Vec N,
      LinIndep E ∧
      (∀ i, W.mem (E i)) ∧
      (∀ c, G.mem (vcomb c E) → ∀ i, c i = false) ∧
      (∀ w, W.mem w → ∃ g c, G.mem g ∧ w = vxor g (vcomb c E)) := by
  obtain ⟨Bg, hBg⟩ := exists_basis_dim G
  have hleN : dim G ≤ N := dim_le G
  obtain ⟨d, B, hle, hB, hext⟩ := extend_to_basis W (N - dim G) (dim G) (by omega)
    Bg hBg.1 (fun i => hGW _ (hBg.2.1 i))
  have hd : d = dim W := (dim_eq_of_isBasis hB).symm
  subst hd
  let t := dim W - dim G
  let E : Fin t → Vec N := fun j => B ⟨dim G + j.val, by omega⟩
  have hsplit : ∀ (a : Fin (dim G) → Bool) (c : Fin t → Bool),
      vxor (vcomb a Bg) (vcomb c E) =
      vcomb (fun i : Fin (dim W) =>
        if h : i.val < dim G then a ⟨i.val, h⟩ else c ⟨i.val - dim G, by omega⟩) B := by
    intro a c
    funext idx
    simp only [vxor, vcomb]
    have heq : dim W = dim G + t := by omega
    rw [xorFin_cast heq, xorFin_add]
    congr 1
    · exact xorFin_congr fun i => by simp only [i.isLt, ↓reduceDIte, hext i]
    · exact xorFin_congr fun j => by
        have hnot : ¬ (dim G + j.val < dim G) := by omega
        have hsub : dim G + j.val - dim G = j.val := by omega
        simp only [hnot, ↓reduceDIte, hsub, E]
  have hdisj : ∀ c, G.mem (vcomb c E) → ∀ j, c j = false := by
    intro c hc j
    obtain ⟨a, ha⟩ := hBg.2.2 _ hc
    have hz : vxor (vcomb a Bg) (vcomb c E) = vzero := by rw [← ha, vxor_self]
    rw [hsplit] at hz
    have h0 := hB.1 _ hz ⟨dim G + j.val, by omega⟩
    have hnot : ¬ (dim G + j.val < dim G) := by omega
    have hsub : dim G + j.val - dim G = j.val := by omega
    simpa [hnot, hsub] using h0
  refine ⟨E, ?_, fun j => hB.2.1 _, hdisj, ?_⟩
  · intro c hc j
    exact hdisj c (hc.symm ▸ G.zero_mem) j
  · intro w hw
    obtain ⟨cf, rfl⟩ := hB.2.2 w hw
    let a : Fin (dim G) → Bool := fun i => cf ⟨i.val, by omega⟩
    let c : Fin t → Bool := fun j => cf ⟨dim G + j.val, by omega⟩
    refine ⟨vcomb a Bg, c, span_mem_of_basis hBg.2.1 ⟨a, rfl⟩, ?_⟩
    rw [hsplit]
    funext idx
    simp only [vcomb]
    exact xorFin_congr fun i => by
      by_cases hi : i.val < dim G
      · simp [a, hi]
      · simp only [hi, ↓reduceDIte, c]
        have : dim G + (i.val - dim G) = i.val := by omega
        congr 2; ext; exact this.symm

/-- Extend a proper subspace `G ⊂ W` to a codimension-1 hyperplane `H` of `W` with complement `M*`. -/
theorem extend_to_hyperplane {N : Nat} {G W : Subspace N}
    (hGW : ∀ v, G.mem v → W.mem v) (hlt : dim G < dim W) :
    ∃ (H : Subspace N) (Mstar : Vec N),
      (∀ v, G.mem v → H.mem v) ∧
      (∀ v, H.mem v → W.mem v) ∧
      W.mem Mstar ∧
      dim H + 1 = dim W ∧
      ∀ w, W.mem w → H.mem w ∨ H.mem (vxor w Mstar) := by
  obtain ⟨Bg, hBg⟩ := exists_basis_dim G
  have hleN : dim G ≤ N := dim_le G
  obtain ⟨d, B, hle, hB, hext⟩ := extend_to_basis W (N - dim G) (dim G) (by omega)
    Bg hBg.1 (fun i => hGW _ (hBg.2.1 i))
  have hd : d = dim W := (dim_eq_of_isBasis hB).symm
  subst hd
  have hpos : 1 ≤ dim W := by omega
  let d' := dim W - 1
  have hd' : dim W = d' + 1 := by omega
  let B' : Fin d' → Vec N := fun i => B ⟨i.val, by omega⟩
  let Mstar : Vec N := B ⟨d', by omega⟩
  let H : Subspace N := spanSubspace B'
  have hli' : LinIndep B' := by
    intro c hc i
    let cF : Fin (dim W) → Bool := fun j =>
      if h : j.val < d' then c ⟨j.val, h⟩ else false
    have hF : vcomb cF B = vzero := by
      funext idx
      have hidx := congrFun hc idx
      simp only [vcomb, vzero] at hidx ⊢
      rw [xorFin_cast hd', xorFin_last d']
      have hlast : cF ⟨d', by omega⟩ = false := by simp [cF]
      rw [hlast, Bool.false_and, Bool.xor_false]
      rw [xorFin_congr (fun j => by simp only [cF, Fin.val_castSucc, j.isLt, ↓reduceDIte]; rfl)]
      exact hidx
    have h0 := hB.1 cF hF ⟨i.val, by omega⟩
    simpa [cF, i.isLt] using h0
  have hBasH : IsBasis H B' := ⟨hli', fun i => ⟨vbasis i, (vcomb_basis i B').symm⟩, fun _ hv => hv⟩
  have hdimH : dim H = d' := dim_eq_of_isBasis hBasH
  refine ⟨H, Mstar, ?_, ?_, hB.2.1 _, by omega, ?_⟩
  · intro v hv
    obtain ⟨a, rfl⟩ := hBg.2.2 v hv
    let c' : Fin d' → Bool := fun i => if h : i.val < dim G then a ⟨i.val, h⟩ else false
    refine ⟨c', funext fun idx => ?_⟩
    simp only [vcomb]
    have hle' : dim G ≤ d' := by omega
    have hsplit : d' = dim G + (d' - dim G) := by omega
    rw [xorFin_cast hsplit, xorFin_add]
    have htail : xorFin (d' - dim G) (fun j => c' ⟨dim G + j.val, by omega⟩ && B' ⟨dim G + j.val, by omega⟩ idx) = false := by
      rw [xorFin_congr (g := fun _ => false) (fun j => by
        have hnot : ¬ (dim G + j.val < dim G) := by omega
        simp only [c', hnot, ↓reduceDIte, Bool.false_and])]
      exact xorFin_zero _
    rw [htail, Bool.xor_false]
    exact xorFin_congr fun i => by
      simp only [c', i.isLt, ↓reduceDIte, B', hext i]
  · intro v hv
    exact span_mem_of_basis (fun i => hB.2.1 _) hv
  · intro w hw
    obtain ⟨cf, rfl⟩ := hB.2.2 w hw
    have hdecomp : vcomb cf B = vxor (vcomb (fun i : Fin d' => cf ⟨i.val, by omega⟩) B')
        (vscale (cf ⟨d', by omega⟩) Mstar) := by
      funext idx
      simp only [vcomb, vxor, vscale, B', Mstar]
      rw [xorFin_cast hd', xorFin_last d']
      rfl
    rw [hdecomp]
    cases cf ⟨d', by omega⟩
    · left; rw [vscale_false, vxor_zero_right]; exact ⟨_, rfl⟩
    · right; rw [vscale_true, vxor_assoc, vxor_self, vxor_zero_right]; exact ⟨_, rfl⟩

/-- **Rank–Nullity Theorem** for any linear map `f : Vec N → Vec M` restricted to `W : Subspace N`. -/
def kerIn {N M : Nat} (W : Subspace N) (f : Vec N → Vec M)
    (hlin : ∀ u v, f (vxor u v) = vxor (f u) (f v)) : Subspace N where
  mem v := W.mem v ∧ f v = vzero
  zero_mem := ⟨W.zero_mem, by
    have h := hlin vzero vzero; rw [vxor_self, vxor_self] at h; exact h⟩
  add_mem hu hv := ⟨W.add_mem hu.1 hv.1, by rw [hlin, hu.2, hv.2, vxor_zero_left]⟩

def imOf {N M : Nat} (W : Subspace N) (f : Vec N → Vec M)
    (hlin : ∀ u v, f (vxor u v) = vxor (f u) (f v)) : Subspace M where
  mem y := ∃ v, W.mem v ∧ f v = y
  zero_mem := ⟨vzero, W.zero_mem, by
    have h := hlin vzero vzero; rw [vxor_self, vxor_self] at h; exact h⟩
  add_mem := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨vxor u v, W.add_mem hu hv, hlin u v⟩

theorem lin_vcomb {N M k : Nat} (f : Vec N → Vec M)
    (hlin : ∀ u v, f (vxor u v) = vxor (f u) (f v)) (c : Fin k → Bool) (B : Fin k → Vec N) :
    f (vcomb c B) = vcomb c (fun i => f (B i)) := by
  have hz : f vzero = vzero := by
    have h := hlin vzero vzero; rw [vxor_self, vxor_self] at h; exact h
  induction k with
  | zero =>
    have h1 : vcomb c B = vzero := funext fun _ => rfl
    have h2 : vcomb c (fun i => f (B i)) = vzero := funext fun _ => rfl
    rw [h1, h2, hz]
  | succ k ih =>
    rw [vcomb_succ, hlin, vcomb_succ, ih]
    congr 1
    cases c 0
    · rw [vscale_false, vscale_false, hz]
    · rw [vscale_true, vscale_true]

theorem rank_nullity {N M : Nat} (W : Subspace N) (f : Vec N → Vec M)
    (hlin : ∀ u v, f (vxor u v) = vxor (f u) (f v)) :
    dim W = dim (kerIn W f hlin) + dim (imOf W f hlin) := by
  let K := kerIn W f hlin
  let I := imOf W f hlin
  obtain ⟨Bk, hBk⟩ := exists_basis_dim K
  obtain ⟨Bi, hBi⟩ := exists_basis_dim I
  let pre : Fin (dim I) → Vec N := fun j => Classical.choose (hBi.2.1 j)
  have hpre_mem : ∀ j, W.mem (pre j) := fun j => (Classical.choose_spec (hBi.2.1 j)).1
  have hpre_eq : ∀ j, f (pre j) = Bi j := fun j => (Classical.choose_spec (hBi.2.1 j)).2
  let B : Fin (dim K + dim I) → Vec N := fun idx =>
    if h : idx.val < dim K then Bk ⟨idx.val, h⟩ else pre ⟨idx.val - dim K, by omega⟩
  have hsplit : ∀ c : Fin (dim K + dim I) → Bool,
      vcomb c B = vxor (vcomb (fun i : Fin (dim K) => c ⟨i.val, by omega⟩) Bk)
                       (vcomb (fun j : Fin (dim I) => c ⟨dim K + j.val, by omega⟩) pre) := by
    intro c; funext idx
    simp only [vcomb, vxor]
    rw [xorFin_add]
    congr 1
    · exact xorFin_congr fun i => by simp [B, i.isLt]
    · exact xorFin_congr fun j => by
        have hnot : ¬ (dim K + j.val < dim K) := by omega
        have hsub : dim K + j.val - dim K = j.val := by omega
        simp [B, hnot, hsub]
  apply dim_eq_of_isBasis (B := B)
  refine ⟨?_, ?_, ?_⟩
  · intro c hc idx
    rw [hsplit] at hc
    have hfk : f (vcomb (fun i : Fin (dim K) => c ⟨i.val, by omega⟩) Bk) = vzero := by
      rw [lin_vcomb f hlin]
      have h0 : (fun i : Fin (dim K) => f (Bk i)) = (fun _ => vzero) :=
        funext fun i => (hBk.2.1 i).2
      rw [h0]; funext x; simp only [vcomb, vzero, Bool.and_false, xorFin_zero]
    have hfi : vcomb (fun j : Fin (dim I) => c ⟨dim K + j.val, by omega⟩) Bi = vzero := by
      have hf0 : f vzero = vzero := by
        have h := hlin vzero vzero; rw [vxor_self, vxor_self] at h; exact h
      have := congrArg f hc
      rw [hlin, hfk, vxor_zero_left, hf0, lin_vcomb f hlin] at this
      have heq : (fun j => f (pre j)) = Bi := funext hpre_eq
      rwa [heq] at this
    have hcI : ∀ j : Fin (dim I), c ⟨dim K + j.val, by omega⟩ = false := hBi.1 _ hfi
    have hpre0 : vcomb (fun j : Fin (dim I) => c ⟨dim K + j.val, by omega⟩) pre = vzero := by
      have : (fun j : Fin (dim I) => c ⟨dim K + j.val, by omega⟩) = (fun _ => false) := funext hcI
      rw [this]; exact vcomb_zero pre
    rw [hpre0, vxor_zero_right] at hc
    have hcK : ∀ i : Fin (dim K), c ⟨i.val, by omega⟩ = false := hBk.1 _ hc
    by_cases hlt : idx.val < dim K
    · exact hcK ⟨idx.val, hlt⟩
    · have := hcI ⟨idx.val - dim K, by omega⟩
      have heq : (⟨dim K + (idx.val - dim K), by omega⟩ : Fin (dim K + dim I)) = idx := by ext; dsimp; omega
      rwa [heq] at this
  · intro idx
    by_cases hlt : idx.val < dim K
    · simp only [B, hlt, ↓reduceDIte]; exact (hBk.2.1 _).1
    · simp only [B, hlt, ↓reduceDIte]; exact hpre_mem _
  · intro v hv
    obtain ⟨ci, hci⟩ := hBi.2.2 (f v) ⟨v, hv, rfl⟩
    let u := vxor v (vcomb ci pre)
    have hu_mem : K.mem u := by
      refine ⟨W.add_mem hv (span_mem_of_basis hpre_mem ⟨ci, rfl⟩), ?_⟩
      rw [hlin, lin_vcomb f hlin]
      have heq : (fun j => f (pre j)) = Bi := funext hpre_eq
      rw [heq, ← hci, vxor_self]
    obtain ⟨ck, hck⟩ := hBk.2.2 u hu_mem
    let c : Fin (dim K + dim I) → Bool := fun idx =>
      if h : idx.val < dim K then ck ⟨idx.val, h⟩ else ci ⟨idx.val - dim K, by omega⟩
    refine ⟨c, ?_⟩
    rw [hsplit]
    have h1 : (fun i : Fin (dim K) => c ⟨i.val, by omega⟩) = ck :=
      funext fun i => by simp [c, i.isLt]
    have h2 : (fun j : Fin (dim I) => c ⟨dim K + j.val, by omega⟩) = ci :=
      funext fun j => by
        have hnot : ¬ (dim K + j.val < dim K) := by omega
        have hsub : dim K + j.val - dim K = j.val := by omega
        simp [c, hnot, hsub]
    rw [h1, h2, ← hck]
    simp only [u, vxor_assoc, vxor_self, vxor_zero_right]

/-- **Grassmann Intersection Theorem:**
    If subspaces `A, B ⊆ S` satisfy `dim S < dim A + dim B`, then `A ∩ B` contains a nonzero vector. -/
theorem grassmann_inter {N : Nat} {A B S : Subspace N}
    (hAS : ∀ v, A.mem v → S.mem v) (hBS : ∀ v, B.mem v → S.mem v)
    (hdim : dim S < dim A + dim B) :
    ∃ v : Vec N, v ≠ vzero ∧ A.mem v ∧ B.mem v := by
  obtain ⟨Ba, hBa⟩ := exists_basis_dim A
  obtain ⟨Bb, hBb⟩ := exists_basis_dim B
  obtain ⟨Bs, hBs⟩ := exists_basis_dim S
  let U : Fin (dim A + dim B) → Vec N := fun idx =>
    if h : idx.val < dim A then Ba ⟨idx.val, h⟩ else Bb ⟨idx.val - dim A, by omega⟩
  have hnotli : ¬ LinIndep U := by
    intro hli
    have hle := linIndep_le_span hli (fun idx => by
      by_cases hlt : idx.val < dim A
      · simp only [U, hlt, ↓reduceDIte]; exact hBs.2.2 _ (hAS _ (hBa.2.1 _))
      · simp only [U, hlt, ↓reduceDIte]; exact hBs.2.2 _ (hBS _ (hBb.2.1 _)))
    omega
  have hex : ∃ c : Fin (dim A + dim B) → Bool, vcomb c U = vzero ∧ ∃ i, c i = true :=
    Classical.byContradiction fun hnone =>
      hnotli fun c hc i =>
        match hi : c i with
        | false => rfl
        | true => False.elim (hnone ⟨c, hc, i, hi⟩)
  obtain ⟨c, hc, idx0, hidx0⟩ := hex
  let ca : Fin (dim A) → Bool := fun i => c ⟨i.val, by omega⟩
  let cb : Fin (dim B) → Bool := fun j => c ⟨dim A + j.val, by omega⟩
  have hsplit : vcomb c U = vxor (vcomb ca Ba) (vcomb cb Bb) := by
    funext x; simp only [vcomb, vxor]; rw [xorFin_add]
    congr 1
    · exact xorFin_congr fun i => by simp [U, ca, i.isLt]
    · exact xorFin_congr fun j => by
        have hnot : ¬ (dim A + j.val < dim A) := by omega
        have hsub : dim A + j.val - dim A = j.val := by omega
        simp [U, cb, hnot, hsub]
  rw [hsplit] at hc
  have heq : vcomb ca Ba = vcomb cb Bb := (vxor_eq_zero_iff _ _).mp hc
  have hnz : vcomb ca Ba ≠ vzero := by
    intro hz
    have hca0 : ∀ i, ca i = false := hBa.1 ca hz
    have hcb0 : ∀ j, cb j = false := hBb.1 cb (heq.symm.trans hz)
    by_cases hlt : idx0.val < dim A
    · have := hca0 ⟨idx0.val, hlt⟩
      simp only [ca] at this; rw [this] at hidx0; cases hidx0
    · have := hcb0 ⟨idx0.val - dim A, by omega⟩
      simp only [cb] at this
      have hidxEq : (⟨dim A + (idx0.val - dim A), by omega⟩ : Fin (dim A + dim B)) = idx0 := by ext; dsimp; omega
      rw [hidxEq, hidx0] at this; cases this
  refine ⟨vcomb ca Ba, hnz, span_mem_of_basis hBa.2.1 ⟨ca, rfl⟩, ?_⟩
  rw [heq]; exact span_mem_of_basis hBb.2.1 ⟨cb, rfl⟩

/-! ### 3. `Vec N` Bridge to `PrivateVariables.Bits N` and `eliminate_vec` -/

def vecToBits : (N : Nat) → Vec N → PrivateVariables.Bits N
  | 0, _ => ()
  | N + 1, v => (v ⟨0, Nat.zero_lt_succ N⟩, vecToBits N (vtail v))

def bitsToVec : (N : Nat) → PrivateVariables.Bits N → Vec N
  | 0, _ => fun i => i.elim0
  | N + 1, (b, bs) => vcons b (bitsToVec N bs)

theorem vecToBits_bitsToVec (N : Nat) (b : PrivateVariables.Bits N) :
    vecToBits N (bitsToVec N b) = b := by
  induction N with
  | zero => cases b; rfl
  | succ N ih =>
    rcases b with ⟨b0, bs⟩
    simp only [bitsToVec, vecToBits]
    exact congrArg (b0, ·) (ih bs)

theorem bitsToVec_vecToBits (N : Nat) (v : Vec N) :
    bitsToVec N (vecToBits N v) = v := by
  induction N with
  | zero => funext i; exact i.elim0
  | succ N ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simp only [vecToBits, bitsToVec, vcons, Fin.cases_succ]
    exact congrFun (ih (vtail v)) j

theorem dot_vecToBits (N : Nat) (u v : Vec N) :
    PrivateVariables.dot N (vecToBits N u) (vecToBits N v) = vdot u v := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [vecToBits, PrivateVariables.dot, vdot, xorFin]
    rw [ih (vtail u) (vtail v)]
    rfl

/-- `Vec N`-native wrapper around `ThreeByThreeLowerCore.eliminate`. -/
theorem eliminate_vec {X : Type} {k N : Nat} {B T : Family X}
    (extra : Signal X) (G : List (Signal X))
    (sh : X → Vec N → X)
    (coeff : X → Vec N)
    (hinputs : ∀ f, B f → ∃ mask : Vec N, ∀ x v, f (sh x v) = xor (f x) (vdot mask v))
    (hsurj : ∀ w : Vec N, ∃ x : X, coeff x = w)
    (heq : ∀ x v, extra (sh x v) = xor (extra x) (vdot (coeff x) v))
    (hinv : ∀ f ∈ G, ∀ x v, f (sh x v) = f x)
    (hextra : Aff T extra) (hG : ∀ f ∈ G, Aff T f)
    (p : Program k B T) :
    ∃ r, k = N + r ∧ Program r B (Out G) := by
  let shB : X × PrivateVariables.Bits N → X := fun z => sh z.1 (bitsToVec N z.2)
  let coeffB : X → PrivateVariables.Bits N := fun x => vecToBits N (coeff x)
  apply eliminate extra G shB coeffB
  · intro f hf
    obtain ⟨mask, hmask⟩ := hinputs f hf
    apply PrivateVariables.Aff.signal
    refine ⟨f, vecToBits N mask, .signal hf, funext fun z => ?_⟩
    simp only [pull, shB, PrivateVariables.mix]
    rw [hmask z.1 (bitsToVec N z.2)]
    have hdot := dot_vecToBits N mask (bitsToVec N z.2)
    rw [vecToBits_bitsToVec] at hdot
    rw [hdot]
  · intro b
    obtain ⟨x, hx⟩ := hsurj (bitsToVec N b)
    exact ⟨x, by simp only [coeffB, hx, vecToBits_bitsToVec]⟩
  · intro x b
    simp only [shB, coeffB, PrivateVariables.target]
    rw [heq x (bitsToVec N b)]
    have hdot := dot_vecToBits N (coeff x) (bitsToVec N b)
    rw [vecToBits_bitsToVec] at hdot
    rw [hdot]
  · intro f hf x b
    exact hinv f hf x (bitsToVec N b)
  · exact hextra
  · exact hG
  · exact p

/-! ### 4. Rectangular Matrix Multiplication `⟨n, m, p⟩` and Bilinear Output Subspaces -/

abbrev RectDom (n m p : Nat) := Mat n m × Mat m p

def rectInputs (n m p : Nat) : Family (RectDom n m p) := fun f =>
  (∃ (i : Fin n) (j : Fin m), f = fun z => z.1 i j) ∨
  (∃ (j : Fin m) (k : Fin p), f = fun z => z.2 j k)

def matProdEntry {n m p : Nat} (i : Fin n) (k : Fin p) : Signal (RectDom n m p) :=
  fun z => xorFin m (fun j => z.1 i j && z.2 j k)

def rectOutputs (n m p : Nat) : Family (RectDom n m p) := fun f =>
  ∃ (i : Fin n) (k : Fin p), f = matProdEntry i k

def qMat {n m p : Nat} (M : Mat n p) : Signal (RectDom n m p) :=
  fun z => xorFin n (fun i => xorFin p (fun k => M i k && matProdEntry i k z))

def flatMat {n p : Nat} (M : Mat n p) : Vec (n * p) :=
  fun idx =>
    have hp : 0 < p := by
      cases p with
      | zero => simp at idx; exact idx.elim0
      | succ _ => exact Nat.zero_lt_succ _
    M ⟨idx.val / p, Nat.div_lt_of_lt_mul (Nat.mul_comm n p ▸ idx.isLt)⟩
      ⟨idx.val % p, Nat.mod_lt _ hp⟩

def unflatMat {n p : Nat} (v : Vec (n * p)) : Mat n p :=
  fun i k => v ⟨i.val * p + k.val, by
    have h1 : i.val * p + k.val < (i.val + 1) * p := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (i.val + 1) * p ≤ n * p := Nat.mul_le_mul_right p i.isLt
    omega⟩

theorem unflatMat_flatMat {n p : Nat} (M : Mat n p) : unflatMat (flatMat M) = M := by
  funext i k
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  simp only [unflatMat, flatMat]
  have hdiv : (i.val * p + k.val) / p = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt k.isLt, Nat.add_zero]
  have hmod : (i.val * p + k.val) % p = k.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
  congr 1 <;> ext <;> assumption

theorem flatMat_unflatMat {n p : Nat} (v : Vec (n * p)) : flatMat (unflatMat v) = v := by
  funext idx
  have hp : 0 < p := by
    cases p with
    | zero => simp at idx; exact idx.elim0
    | succ _ => exact Nat.zero_lt_succ _
  simp only [flatMat, unflatMat]
  congr 1; ext; dsimp
  rw [Nat.mul_comm]
  exact Nat.div_add_mod idx.val p

theorem unflatMat_zero {n p : Nat} : unflatMat (n := n) (p := p) vzero = fun _ _ => false := rfl

theorem unflatMat_xor {n p : Nat} (u v : Vec (n * p)) (i : Fin n) (k : Fin p) :
    unflatMat (vxor u v) i k = xor (unflatMat u i k) (unflatMat v i k) := rfl

def qVec {n m p : Nat} (w : Vec (n * p)) : Signal (RectDom n m p) :=
  qMat (unflatMat w)

def subspaceFamily {n m p : Nat} (W : Subspace (n * p)) : Family (RectDom n m p) :=
  fun f => ∃ w : Vec (n * p), W.mem w ∧ f = qVec w

theorem qVec_zero {n m p : Nat} : qVec (n := n) (m := m) (p := p) vzero = fun _ => false := by
  funext z
  simp only [qVec, qMat, unflatMat_zero, Bool.false_and, xorFin_zero]

theorem qVec_xor {n m p : Nat} (u v : Vec (n * p)) :
    qVec (n := n) (m := m) (p := p) (vxor u v) = plus (qVec u) (qVec v) := by
  funext z
  simp only [qVec, qMat, plus, unflatMat_xor]
  rw [← xorFin_xor]
  refine xorFin_congr fun i => ?_
  rw [← xorFin_xor]
  refine xorFin_congr fun k => ?_
  cases unflatMat u i k <;> cases unflatMat v i k <;> cases matProdEntry i k z <;> rfl

theorem qVec_vscale {n m p : Nat} (b : Bool) (w : Vec (n * p)) :
    qVec (n := n) (m := m) (p := p) (vscale b w) = scale b (qVec w) := by
  cases b
  · rw [vscale_false, qVec_zero]; funext z; simp [scale]
  · rw [vscale_true]; funext z; simp [scale]

theorem aff_qVec_vcomb {n m p d : Nat} {C : Family (RectDom n m p)}
    {B : Fin d → Vec (n * p)} (hB : ∀ i, Aff C (qVec (B i))) (c : Fin d → Bool) :
    Aff C (qVec (vcomb c B)) := by
  induction d with
  | zero =>
    have h : vcomb c B = vzero := funext fun _ => rfl
    rw [h, qVec_zero]; exact .konst false
  | succ d ih =>
    rw [vcomb_succ, qVec_xor]
    apply Aff.add
    · cases c 0
      · rw [vscale_false, qVec_zero]; exact .konst false
      · rw [vscale_true]; exact hB 0
    · exact ih (fun i => hB i.succ) (fun i => c i.succ)

theorem aff_subspaceFamily_of_basis {n m p d : Nat} {W : Subspace (n * p)}
    {B : Fin d → Vec (n * p)} (hB : IsBasis W B) {C : Family (RectDom n m p)}
    (hC : ∀ i, Aff C (qVec (B i))) :
    ∀ f, subspaceFamily W f → Aff C f := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨c, rfl⟩ := hB.2.2 w hw
  exact aff_qVec_vcomb hC c

theorem program_subspace_of_rectOutputs {n m p k : Nat}
    (prog : Program k (rectInputs n m p) (rectOutputs n m p)) :
    Program k (rectInputs n m p) (subspaceFamily (fullSpace (n * p))) := by
  apply decode prog
  rintro _ ⟨w, _, rfl⟩
  -- Express `qVec w` as an `Aff` combination of `matProdEntry i k`!
  have hrow : ∀ (i : Fin n) (r : Nat) (hr : r ≤ p),
      Aff (rectOutputs n m p) (fun z : RectDom n m p => xorFin r (fun k : Fin r =>
        unflatMat w i ⟨k.val, by omega⟩ && matProdEntry i ⟨k.val, by omega⟩ z)) := by
    intro i r
    induction r with
    | zero => intro _; exact .konst false
    | succ r ih =>
      intro hr
      have hsplit : (fun z : RectDom n m p => xorFin (r + 1) (fun k : Fin (r + 1) =>
          unflatMat w i ⟨k.val, by omega⟩ && matProdEntry i ⟨k.val, by omega⟩ z)) =
          plus (fun z : RectDom n m p => xorFin r (fun k : Fin r =>
              unflatMat w i ⟨k.val, by omega⟩ && matProdEntry i ⟨k.val, by omega⟩ z))
               (fun z : RectDom n m p => unflatMat w i ⟨r, hr⟩ && matProdEntry i ⟨r, hr⟩ z) := by
        funext z; exact xorFin_last r _
      rw [hsplit]
      apply Aff.add (ih (by omega))
      cases unflatMat w i ⟨r, hr⟩
      · exact .konst false
      · exact .base _ ⟨i, ⟨r, hr⟩, funext fun z => by simp⟩
  have hcol : ∀ (s : Nat) (hs : s ≤ n),
      Aff (rectOutputs n m p) (fun z : RectDom n m p => xorFin s (fun i : Fin s =>
        xorFin p (fun k => unflatMat w ⟨i.val, by omega⟩ k && matProdEntry ⟨i.val, by omega⟩ k z))) := by
    intro s
    induction s with
    | zero => intro _; exact .konst false
    | succ s ih =>
      intro hs
      have hsplit : (fun z : RectDom n m p => xorFin (s + 1) (fun i : Fin (s + 1) =>
          xorFin p (fun k => unflatMat w ⟨i.val, by omega⟩ k && matProdEntry ⟨i.val, by omega⟩ k z))) =
          plus (fun z : RectDom n m p => xorFin s (fun i : Fin s =>
              xorFin p (fun k => unflatMat w ⟨i.val, by omega⟩ k && matProdEntry ⟨i.val, by omega⟩ k z)))
               (fun z : RectDom n m p => xorFin p (fun k => unflatMat w ⟨s, hs⟩ k && matProdEntry ⟨s, hs⟩ k z)) := by
        funext z; exact xorFin_last s _
      rw [hsplit]
      exact .add (ih (by omega)) (hrow ⟨s, hs⟩ p (Nat.le_refl p))
  exact hcol n (Nat.le_refl n)

/-! ### 5. Right Kernel, Right Rank, and Master Quotient-Rank Elimination Theorem -/

def matMulVec {n p : Nat} (M : Mat n p) (v : Vec p) : Vec n :=
  fun i => vdot (M i) v

theorem matMulVec_xor_right {n p : Nat} (M : Mat n p) (u v : Vec p) :
    matMulVec M (vxor u v) = vxor (matMulVec M u) (matMulVec M v) :=
  funext fun i => vdot_xor_right (M i) u v

theorem matMulVec_xor_left {n p : Nat} (M1 M2 : Mat n p) (v : Vec p) :
    matMulVec (fun i k => xor (M1 i k) (M2 i k)) v = vxor (matMulVec M1 v) (matMulVec M2 v) :=
  funext fun i => vdot_xor_left (M1 i) (M2 i) v

def kerRight {n p : Nat} (W : Subspace (n * p)) : Subspace p where
  mem v := ∀ w, W.mem w → matMulVec (unflatMat w) v = vzero
  zero_mem := fun _ _ => funext fun _ => vdot_zero_right _
  add_mem hu hv := fun w hw => by
    rw [matMulVec_xor_right, hu w hw, hv w hw, vxor_zero_left]

noncomputable def rrank {n p : Nat} (W : Subspace (n * p)) : Nat :=
  p - dim (kerRight W)

theorem kerRight_anti {n p : Nat} {G W : Subspace (n * p)} (hGW : ∀ w, G.mem w → W.mem w) :
    ∀ v, (kerRight W).mem v → (kerRight G).mem v :=
  fun _ hv w hw => hv w (hGW w hw)

theorem rrank_mono {n p : Nat} {G W : Subspace (n * p)} (hGW : ∀ w, G.mem w → W.mem w) :
    rrank G ≤ rrank W := by
  unfold rrank
  have h := dim_mono (kerRight_anti hGW)
  omega

theorem rrank_le {n p : Nat} (W : Subspace (n * p)) : rrank W ≤ p :=
  Nat.sub_le p _

/-- Single-step private-column elimination from `W` to a hyperplane `H` of `W`:
    eliminates `t = rrank W - rrank H` columns of `B` (`t * m` private variables) simultaneously! -/
theorem step_rrank_elim {n m p k : Nat} {H W : Subspace (n * p)} {Mstar : Vec (n * p)}
    (hHW : ∀ w, H.mem w → W.mem w)
    (hMstar : W.mem Mstar)
    (hcover : ∀ w, W.mem w → H.mem w ∨ H.mem (vxor w Mstar))
    (prog : Program k (rectInputs n m p) (subspaceFamily W)) :
    ∃ r, k = m * (rrank W - rrank H) + r ∧
         Program r (rectInputs n m p) (subspaceFamily H) := by
  have hanti := kerRight_anti hHW
  obtain ⟨V, hVli, hVmem, hVdisj, _⟩ := subspace_complement hanti
  have ht_eq : dim (kerRight H) - dim (kerRight W) = rrank W - rrank H := by
    unfold rrank
    have h1 := dim_le (kerRight W)
    have h2 := dim_le (kerRight H)
    have h3 := dim_mono hanti
    omega
  let t := dim (kerRight H) - dim (kerRight W)
  -- `Mstar · V_s` are linearly independent in `Vec n`!
  let MV : Fin t → Vec n := fun s => matMulVec (unflatMat Mstar) (V s)
  have hMV_li : LinIndep MV := by
    intro c hc s
    let v := vcomb c V
    have hv_H : (kerRight H).mem v := span_mem_of_basis hVmem ⟨c, rfl⟩
    have hv_M : matMulVec (unflatMat Mstar) v = vzero := by
      have hlin : matMulVec (unflatMat Mstar) (vcomb c V) = vcomb c MV := by
        exact lin_vcomb (matMulVec (unflatMat Mstar)) (matMulVec_xor_right _) c V
      rw [hlin]; exact hc
    have hv_W : (kerRight W).mem v := by
      intro w hw
      rcases hcover w hw with hH | hHM
      · exact hv_H w hH
      · have h1 := hv_H (vxor w Mstar) hHM
        rw [show unflatMat (vxor w Mstar) = fun i k => xor (unflatMat w i k) (unflatMat Mstar i k) from rfl,
            matMulVec_xor_left, hv_M, vxor_zero_right] at h1
        exact h1
    exact hVdisj c hv_W s
  -- Set up the `t * m` private-variable shift on `B`!
  let unidx (u : Vec (t * m)) (s : Fin t) (j : Fin m) : Bool :=
    u ⟨s.val * m + j.val, by
      have h1 : s.val * m + j.val < (s.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (s.val + 1) * m ≤ t * m := Nat.mul_le_mul_right m s.isLt
      omega⟩
  let sh : RectDom n m p → Vec (t * m) → RectDom n m p := fun z u =>
    (z.1, fun j k => xor (z.2 j k) (xorFin t (fun s => unidx u s j && V s k)))
  let coeff : RectDom n m p → Vec (t * m) := fun z idx =>
    have hm : 0 < m := by
      cases m with
      | zero => simp at idx; exact idx.elim0
      | succ _ => exact Nat.zero_lt_succ _
    let s : Fin t := ⟨idx.val / m, Nat.div_lt_of_lt_mul (Nat.mul_comm t m ▸ idx.isLt)⟩
    let j : Fin m := ⟨idx.val % m, Nat.mod_lt _ hm⟩
    vdot (MV s) (fun i => z.1 i j)
  -- Key identity: how ANY `qVec w` transforms under `sh`!
  have hshift_q : ∀ (w : Vec (n * p)) (z : RectDom n m p) (u : Vec (t * m)),
      qVec w (sh z u) = xor (qVec w z)
        (xorFin t (fun s => xorFin m (fun j =>
          unidx u s j && vdot (matMulVec (unflatMat w) (V s)) (fun i => z.1 i j)))) := by
    intro w z u
    simp only [qVec, qMat, matProdEntry, sh]
    have h1 : ∀ i k,
        xorFin m (fun j => z.1 i j && xor (z.2 j k) (xorFin t (fun s => unidx u s j && V s k))) =
        xor (xorFin m (fun j => z.1 i j && z.2 j k))
            (xorFin m (fun j => z.1 i j && xorFin t (fun s => unidx u s j && V s k))) := fun i k => by
      rw [← xorFin_xor]
      exact xorFin_congr fun j => by
        cases z.1 i j <;> cases z.2 j k <;> cases xorFin t (fun s => unidx u s j && V s k) <;> rfl
    rw [xorFin_congr fun i => xorFin_congr fun k => by rw [h1 i k]]
    have h2 : ∀ i k,
        (unflatMat w i k &&
          xor (xorFin m (fun j => z.1 i j && z.2 j k))
              (xorFin m (fun j => z.1 i j && xorFin t (fun s => unidx u s j && V s k)))) =
        xor (unflatMat w i k && xorFin m (fun j => z.1 i j && z.2 j k))
            (unflatMat w i k && xorFin m (fun j => z.1 i j && xorFin t (fun s => unidx u s j && V s k))) := fun i k => by
      cases unflatMat w i k <;>
        cases xorFin m (fun j => z.1 i j && z.2 j k) <;>
        cases xorFin m (fun j => z.1 i j && xorFin t (fun s => unidx u s j && V s k)) <;> rfl
    rw [xorFin_congr fun i => xorFin_congr fun k => h2 i k]
    rw [xorFin_congr fun i => xorFin_xor p _ _, xorFin_xor n]
    congr 1
    -- Rearrange the shift sum `(i, k, j, s) → (s, j, i, k)`!
    have hpush : ∀ i k,
        (unflatMat w i k && xorFin m (fun j => z.1 i j && xorFin t (fun s => unidx u s j && V s k))) =
        xorFin m (fun j => xorFin t (fun s => unidx u s j && ((unflatMat w i k && V s k) && z.1 i j))) := fun i k => by
      rw [← xorFin_and_left]
      refine xorFin_congr fun j => ?_
      rw [← xorFin_and_left, ← xorFin_and_left]
      exact xorFin_congr fun s => by
        cases unflatMat w i k <;> cases z.1 i j <;> cases unidx u s j <;> cases V s k <;> rfl
    rw [xorFin_congr fun i => xorFin_congr fun k => hpush i k]
    rw [xorFin_congr fun i => xorFin_comm p m _]
    rw [xorFin_comm n m _]
    rw [xorFin_congr fun j => xorFin_congr fun i => xorFin_comm p t _]
    rw [xorFin_congr fun j => xorFin_comm n t _]
    rw [xorFin_comm m t _]
    refine xorFin_congr fun s => xorFin_congr fun j => ?_
    simp only [vdot, matMulVec]
    rw [← xorFin_and_left]
    refine xorFin_congr fun i => ?_
    rw [← xorFin_and_right, ← xorFin_and_left]
  -- Prepare basis list of `H` for `eliminate_vec`!
  obtain ⟨Bh, hBh⟩ := exists_basis_dim H
  let Glist : List (Signal (RectDom n m p)) := (List.finRange (dim H)).map (fun i => qVec (Bh i))
  obtain ⟨r, hr, progG⟩ := eliminate_vec (N := t * m) (qVec Mstar) Glist sh coeff
    (by
      -- Input masks
      rintro f (⟨i, j, rfl⟩ | ⟨j, k, rfl⟩)
      · exact ⟨vzero, fun x u => by simp [sh, vdot_zero_left]⟩
      · refine ⟨fun idx =>
          decide (idx.val % m = j.val) &&
            V ⟨idx.val / m, Nat.div_lt_of_lt_mul (Nat.mul_comm t m ▸ idx.isLt)⟩ k,
          fun x u => ?_⟩
        simp only [sh, vdot]
        congr 1
        rw [xorFin_mul t m]
        refine xorFin_congr fun s => ?_
        have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
        rw [xorFin_single j]
        · have hmod : (s.val * m + j.val) % m = j.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          have hdiv : (s.val * m + j.val) / m = s.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
          simp only [hmod, decide_true, Bool.true_and, unidx]
          have hsEq : (⟨(s.val * m + j.val) / m, by
              have : (s.val * m + j.val) / m < t := by rw [hdiv]; exact s.isLt
              exact this⟩ : Fin t) = s := Fin.ext hdiv
          rw [hsEq, Bool.and_comm]
        · intro j' hj'
          have hmod : (s.val * m + j'.val) % m = j'.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j'.isLt]
          have hne : j'.val ≠ j.val := fun h => hj' (Fin.ext h)
          simp [hmod, hne])
    (by
      -- Surjectivity of `coeff` via `vdot_surj_of_linIndep hMV_li`!
      intro target
      have hcol : ∀ j : Fin m, ∃ col : Vec n, ∀ s : Fin t,
          vdot (MV s) col = target ⟨s.val * m + j.val, by
            have h1 : s.val * m + j.val < (s.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
            have h2 : (s.val + 1) * m ≤ t * m := Nat.mul_le_mul_right m s.isLt
            omega⟩ := fun j => vdot_surj_of_linIndep hMV_li _
      let A : Mat n m := fun i j => Classical.choose (hcol j) i
      refine ⟨(A, fun _ _ => false), funext fun idx => ?_⟩
      have hm : 0 < m := by
        cases m with
        | zero => simp at idx; exact idx.elim0
        | succ _ => exact Nat.zero_lt_succ _
      dsimp only [coeff]
      have hspec := Classical.choose_spec (hcol ⟨idx.val % m, Nat.mod_lt _ hm⟩)
        ⟨idx.val / m, Nat.div_lt_of_lt_mul (Nat.mul_comm t m ▸ idx.isLt)⟩
      rw [show (fun i => A i ⟨idx.val % m, Nat.mod_lt _ hm⟩) =
        Classical.choose (hcol ⟨idx.val % m, Nat.mod_lt _ hm⟩) from rfl, hspec]
      exact congrArg target (Fin.ext (by dsimp; rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val m)))
    (by
      -- `heq`: `qVec Mstar (sh z u) = xor (qVec Mstar z) (vdot (coeff z) u)`
      intro z u
      rw [hshift_q Mstar z u]
      congr 1
      simp only [vdot]
      rw [xorFin_mul t m]
      refine xorFin_congr fun s => xorFin_congr fun j => ?_
      have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hdiv : (s.val * m + j.val) / m = s.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (s.val * m + j.val) % m = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      simp only [coeff, unidx, MV]
      have hsEq : (⟨(s.val * m + j.val) / m, by rw [hdiv]; exact s.isLt⟩ : Fin t) = s := Fin.ext hdiv
      have hjEq : (⟨(s.val * m + j.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := Fin.ext hmod
      rw [hsEq, hjEq, Bool.and_comm]
      rfl)
    (by
      -- `hinv`: every `qVec (Bh i)` is invariant under `sh`!
      intro f hf z u
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
      rw [hshift_q (Bh i) z u]
      have hz : xorFin t (fun s => xorFin m (fun j =>
          unidx u s j && vdot (matMulVec (unflatMat (Bh i)) (V s)) (fun r => z.1 r j))) = false := by
        rw [xorFin_congr fun s => xorFin_congr fun j => by
          rw [hVmem s (Bh i) (hBh.2.1 i), vdot_zero_left, Bool.and_false]]
        rw [xorFin_congr fun _ => xorFin_zero m, xorFin_zero t]
      rw [hz, Bool.xor_false])
    (.base _ ⟨Mstar, hMstar, rfl⟩)
    (by
      intro f hf
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
      exact .base _ ⟨Bh i, hHW _ (hBh.2.1 i), rfl⟩)
    prog
  refine ⟨r, by rw [← ht_eq, Nat.mul_comm]; exact hr, ?_⟩
  apply decode progG
  exact aff_subspaceFamily_of_basis hBh (fun i =>
    .base _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))

/-- **Master Quotient-Rank Elimination Theorem (`quotient_rrank_elim`):**
    For ANY dimensions `n, m, p` and ANY nested subspaces `G ⊆ W ⊆ F_2^{n × p}`,
    an unrestricted `k`-AND circuit for `W` reduces to an `r`-AND circuit for `G`
    with `k = m * (rrank W - rrank G) + r`. -/
theorem quotient_rrank_elim {n m p : Nat} :
    ∀ (d : Nat) {k : Nat} {G W : Subspace (n * p)},
      dim W - dim G = d →
      (∀ w, G.mem w → W.mem w) →
      Program k (rectInputs n m p) (subspaceFamily W) →
      ∃ r, k = m * (rrank W - rrank G) + r ∧
           Program r (rectInputs n m p) (subspaceFamily G) := by
  intro d
  induction d with
  | zero =>
    intro k G W hd hGW prog
    have hdimEq : dim G = dim W := by have := dim_mono hGW; omega
    have hWG : ∀ w, W.mem w → G.mem w := by
      intro w hw
      obtain ⟨Bg, hBg⟩ := exists_basis_dim G
      obtain ⟨Bw, hBw⟩ := exists_basis_dim W
      have hBasW : IsBasis W Bg := by
        refine ⟨hBg.1, fun i => hGW _ (hBg.2.1 i), fun v hv => Classical.byContradiction fun hnsp => ?_⟩
        let B1 : Fin (dim G + 1) → Vec (n * p) := Fin.cases v Bg
        have hli1 : LinIndep B1 := by
          intro c hc
          have hc0 : c 0 = false := by
            cases h0 : c 0
            · rfl
            · exfalso; apply hnsp; refine ⟨fun i => c i.succ, ?_⟩
              rw [vcomb_succ, h0, vscale_true] at hc
              exact (vxor_eq_zero_iff _ _).mp hc
          intro i; refine Fin.cases hc0 (fun j => ?_) i
          rw [vcomb_succ, hc0, vscale_false, vxor_zero_left] at hc
          exact hBg.1 (fun r => c r.succ) hc j
        have hle := linIndep_le_span hli1 (fun i =>
          Fin.cases (hBw.2.2 v hv) (fun j => hBw.2.2 _ (hGW _ (hBg.2.1 j))) i)
        omega
      exact span_mem_of_basis hBg.2.1 (hBasW.2.2 w hw)
    have hrr : rrank W = rrank G := Nat.le_antisymm (rrank_mono hWG) (rrank_mono hGW)
    refine ⟨k, by rw [hrr, Nat.sub_self, Nat.mul_zero, Nat.zero_add], ?_⟩
    exact decode prog (fun f ⟨w, hw, hf⟩ => .base _ ⟨w, hGW w hw, hf⟩)
  | succ d ih =>
    intro k G W hd hGW prog
    have hlt : dim G < dim W := by omega
    obtain ⟨H, Mstar, hGH, hHW, hMstar, hdimH, hcover⟩ := extend_to_hyperplane hGW hlt
    obtain ⟨r1, hr1, progH⟩ := step_rrank_elim hHW hMstar hcover prog
    obtain ⟨r2, hr2, progG⟩ := ih (by omega : dim H - dim G = d) hGH progH
    have hrr1 : rrank G ≤ rrank H := rrank_mono hGH
    have hrr2 : rrank H ≤ rrank W := rrank_mono hHW
    refine ⟨r2, ?_, progG⟩
    have hadd : m * (rrank W - rrank H) + m * (rrank H - rrank G) = m * (rrank W - rrank G) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega

/-- Corollary: computing a subspace `W` costs at least `m * rrank W` AND gates. -/
theorem rrank_lower {n m p k : Nat} (W : Subspace (n * p))
    (prog : Program k (rectInputs n m p) (subspaceFamily W)) :
    m * rrank W ≤ k := by
  let Z : Subspace (n * p) := {
    mem := fun v => v = vzero
    zero_mem := rfl
    add_mem := by rintro _ _ rfl rfl; exact vxor_zero_left vzero
  }
  have hZW : ∀ w, Z.mem w → W.mem w := by rintro _ rfl; exact W.zero_mem
  have hrrZ : rrank Z = 0 := by
    unfold rrank
    have hker : dim (kerRight Z) = dim (fullSpace p) :=
      dim_eq_of_mem_iff fun v => ⟨fun _ => trivial, fun _ => by
        rintro _ rfl; funext i; exact vdot_zero_left v⟩
    rw [hker, dim_fullSpace, Nat.sub_self]
  obtain ⟨r, hr, _⟩ := quotient_rrank_elim (dim W - dim Z) rfl hZW prog
  rw [hrrZ, Nat.sub_zero] at hr
  omega

/-! ### 6. Transpose Symmetry (`⟨n, m, p⟩ ↔ ⟨p, m, n⟩`) and Left-Rank Elimination -/

def swapDom {n m p : Nat} (z : RectDom p m n) : RectDom n m p :=
  (fun i j => z.2 j i, fun j k => z.1 k j)

def matTransposeVec {n p : Nat} (w : Vec (n * p)) : Vec (p * n) :=
  flatMat (fun k i => unflatMat w i k)

theorem matTransposeVec_xor {n p : Nat} (u v : Vec (n * p)) :
    matTransposeVec (vxor u v) = vxor (matTransposeVec u) (matTransposeVec v) := by
  funext idx
  have hn : 0 < n := by
    cases n with
    | zero => simp at idx; exact idx.elim0
    | succ _ => exact Nat.zero_lt_succ _
  simp only [matTransposeVec, flatMat, unflatMat, vxor]

theorem qVec_pull_swapDom {n m p : Nat} (w : Vec (n * p)) :
    pull (swapDom (n := n) (m := m) (p := p)) (qVec w) = qVec (matTransposeVec w) := by
  funext z
  simp only [pull, qVec, qMat, matProdEntry, swapDom, matTransposeVec, unflatMat_flatMat]
  rw [xorFin_comm n p]
  refine xorFin_congr fun k => xorFin_congr fun i => ?_
  congr 1
  exact xorFin_congr fun j => Bool.and_comm _ _

def transposeSubspace {n p : Nat} (W : Subspace (n * p)) : Subspace (p * n) where
  mem u := ∃ w, W.mem w ∧ matTransposeVec w = u
  zero_mem := ⟨vzero, W.zero_mem, funext fun idx => by
    have hn : 0 < n := by
      cases n with
      | zero => simp at idx; exact idx.elim0
      | succ _ => exact Nat.zero_lt_succ _
    simp [matTransposeVec, flatMat, unflatMat_zero, vzero]⟩
  add_mem := by
    rintro _ _ ⟨w1, hw1, rfl⟩ ⟨w2, hw2, rfl⟩
    exact ⟨vxor w1 w2, W.add_mem hw1 hw2, matTransposeVec_xor w1 w2⟩

theorem program_transpose {n m p k : Nat} {W : Subspace (n * p)}
    (prog : Program k (rectInputs n m p) (subspaceFamily W)) :
    Program k (rectInputs p m n) (subspaceFamily (transposeSubspace W)) := by
  have hp := programPull prog swapDom (C := rectInputs p m n) (by
    rintro f (⟨i, j, rfl⟩ | ⟨j, k, rfl⟩)
    · exact .base _ (Or.inr ⟨j, i, rfl⟩)
    · exact .base _ (Or.inl ⟨k, j, rfl⟩))
  apply decode hp
  rintro _ ⟨u, ⟨w, hw, rfl⟩, rfl⟩
  rw [← qVec_pull_swapDom]
  exact .base _ ⟨qVec w, ⟨w, hw, rfl⟩, rfl⟩

theorem rectOutputs_transpose {n m p k : Nat}
    (prog : Program k (rectInputs n m p) (rectOutputs n m p)) :
    Program k (rectInputs p m n) (rectOutputs p m n) := by
  have hp := programPull prog swapDom (C := rectInputs p m n) (by
    rintro f (⟨i, j, rfl⟩ | ⟨j, k, rfl⟩)
    · exact .base _ (Or.inr ⟨j, i, rfl⟩)
    · exact .base _ (Or.inl ⟨k, j, rfl⟩))
  apply decode hp
  rintro _ ⟨k, i, rfl⟩
  have heq : matProdEntry k i = pull (swapDom (n := n) (m := m) (p := p)) (matProdEntry i k) := by
    funext z; simp only [pull, matProdEntry, swapDom]
    exact xorFin_congr fun j => Bool.and_comm _ _
  rw [heq]
  exact .base _ ⟨matProdEntry i k, ⟨i, k, rfl⟩, rfl⟩

theorem kerRight_fullSpace (n p : Nat) (hn : 1 ≤ n) :
    rrank (fullSpace (n * p)) = p := by
  unfold rrank
  have hker : ∀ v, (kerRight (fullSpace (n * p))).mem v → v = vzero := by
    intro v hv
    funext k
    let E : Mat n p := fun i c => decide (i = ⟨0, hn⟩) && decide (c = k)
    have h0 := congrFun (hv (flatMat E) trivial) ⟨0, hn⟩
    simp only [matMulVec, unflatMat_flatMat, vdot, vzero, E] at h0
    rw [xorFin_single k _ (fun c hc => by
      have hne : ¬ (c = k) := hc
      simp [hne])] at h0
    simp only [decide_true, Bool.true_and] at h0
    exact h0
  have hdim0 : dim (kerRight (fullSpace (n * p))) = 0 := by
    apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
    refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun v hv => ⟨fun i => i.elim0, ?_⟩⟩
    rw [hker v hv]; rfl
  rw [hdim0, Nat.sub_zero]

/-! ### 7. The `2 × p` Nilpotent Pair Lemma (`MC ≥ 3m`), Grassmann Lemma, and Cut Induction -/

def pair2 {α : Type} (x y : α) : Fin 2 → α := fun i => if i.val = 0 then x else y

def mat2 {p : Nat} (r0 r1 : Vec p) : Vec (2 * p) :=
  flatMat (pair2 r0 r1)

theorem unflatMat_mat2_0 {p : Nat} (r0 r1 : Vec p) :
    unflatMat (mat2 r0 r1) ⟨0, by omega⟩ = r0 := by
  funext k; simp [mat2, unflatMat_flatMat, pair2]

theorem unflatMat_mat2_1 {p : Nat} (r0 r1 : Vec p) :
    unflatMat (mat2 r0 r1) ⟨1, by omega⟩ = r1 := by
  funext k; simp [mat2, unflatMat_flatMat, pair2]

theorem mat2_eq_unflat {p : Nat} (w : Vec (2 * p)) :
    w = mat2 (unflatMat w ⟨0, by omega⟩) (unflatMat w ⟨1, by omega⟩) := by
  have h : unflatMat w = pair2 (unflatMat w ⟨0, by omega⟩) (unflatMat w ⟨1, by omega⟩) := by
    funext i k
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  calc w = flatMat (unflatMat w) := (flatMat_unflatMat w).symm
    _ = mat2 (unflatMat w ⟨0, by omega⟩) (unflatMat w ⟨1, by omega⟩) := congrArg flatMat h

theorem mat2_xor {p : Nat} (a0 a1 b0 b1 : Vec p) :
    vxor (mat2 a0 a1) (mat2 b0 b1) = mat2 (vxor a0 b0) (vxor a1 b1) := by
  rw [mat2_eq_unflat (vxor (mat2 a0 a1) (mat2 b0 b1))]
  congr 1 <;> funext k
  · change xor (unflatMat (mat2 a0 a1) ⟨0, by omega⟩ k) (unflatMat (mat2 b0 b1) ⟨0, by omega⟩ k) = _
    rw [unflatMat_mat2_0, unflatMat_mat2_0]; rfl
  · change xor (unflatMat (mat2 a0 a1) ⟨1, by omega⟩ k) (unflatMat (mat2 b0 b1) ⟨1, by omega⟩ k) = _
    rw [unflatMat_mat2_1, unflatMat_mat2_1]; rfl

theorem qVec_mat2 {m p : Nat} (r0 r1 : Vec p) (z : RectDom 2 m p) :
    qVec (mat2 r0 r1) z =
      xor (xorFin m (fun j => z.1 ⟨0, by omega⟩ j && vdot r0 (z.2 j)))
          (xorFin m (fun j => z.1 ⟨1, by omega⟩ j && vdot r1 (z.2 j))) := by
  simp only [qVec, qMat, matProdEntry, xorFin, Bool.xor_false]
  have hrow : ∀ (i : Fin 2) (r : Vec p),
      xorFin p (fun k => r k && xorFin m (fun j => z.1 i j && z.2 j k)) =
      xorFin m (fun j => z.1 i j && vdot r (z.2 j)) := fun i r => by
    rw [xorFin_congr fun k => (xorFin_and_left m (r k) _).symm, xorFin_comm]
    refine xorFin_congr fun j => ?_
    simp only [vdot]
    rw [← xorFin_and_left]
    exact xorFin_congr fun k => by cases r k <;> cases z.1 i j <;> cases z.2 j k <;> rfl
  have h0 : unflatMat (mat2 r0 r1) ⟨0, by omega⟩ = r0 := unflatMat_mat2_0 r0 r1
  have h1 : unflatMat (mat2 r0 r1) ⟨1, by omega⟩ = r1 := unflatMat_mat2_1 r0 r1
  change xor (xorFin p (fun k => unflatMat (mat2 r0 r1) ⟨0, by omega⟩ k &&
                xorFin m (fun j => z.1 ⟨0, by omega⟩ j && z.2 j k)))
             (xorFin p (fun k => unflatMat (mat2 r0 r1) ⟨1, by omega⟩ k &&
                xorFin m (fun j => z.1 ⟨1, by omega⟩ j && z.2 j k))) = _
  rw [h0, h1, hrow ⟨0, by omega⟩ r0, hrow ⟨1, by omega⟩ r1]

/-- **Nilpotent `2 × p` Pair Lower Bound (`3m`):**
    If `v, w ∈ Vec p` are linearly independent (`v ≠ 0`, `w ≠ 0`, `w ≠ v`), then
    `G = span(mat2 v 0, mat2 w v)` requires at least `3 * m` AND gates! -/
theorem nilpotent_pair_lower_3m {m p k : Nat} (v w : Vec p)
    (hv : v ≠ vzero) (hw : w ≠ vzero) (hvw : w ≠ v)
    (prog : Program k (rectInputs 2 m p) (subspaceFamily (spanSubspace (pair2 (mat2 v vzero) (mat2 w v))))) :
    3 * m ≤ k := by
  let Bpair : Fin 2 → Vec (2 * p) := pair2 (mat2 v vzero) (mat2 w v)
  let G := spanSubspace Bpair
  -- Linear independence of `[v, w]` in `Vec p` gives a dual vector `zDual` with `vdot v zDual = false`, `vdot w zDual = true`!
  let vw : Fin 2 → Vec p := pair2 v w
  have hvw_li : LinIndep vw := by
    intro c hc
    have h01 : vxor (vscale (c ⟨0, by omega⟩) v) (vscale (c ⟨1, by omega⟩) w) = vzero := by
      funext idx
      have hidx := congrFun hc idx
      simpa [vcomb, xorFin, vw, pair2, vscale, vxor, vzero] using hidx
    cases hc0 : c ⟨0, by omega⟩ <;> cases hc1 : c ⟨1, by omega⟩
    · intro i; match i with | ⟨0, _⟩ => exact hc0 | ⟨1, _⟩ => exact hc1
    · exfalso; rw [hc0, hc1, vscale_false, vscale_true, vxor_zero_left] at h01; exact hw h01
    · exfalso; rw [hc0, hc1, vscale_true, vscale_false, vxor_zero_right] at h01; exact hv h01
    · exfalso; rw [hc0, hc1, vscale_true, vscale_true] at h01
      exact hvw ((vxor_eq_zero_iff v w).mp h01).symm
  obtain ⟨zDual, hzDual⟩ := vdot_surj_of_linIndep hvw_li (pair2 false true)
  have hzv : vdot v zDual = false := hzDual ⟨0, by omega⟩
  have hzw : vdot w zDual = true := hzDual ⟨1, by omega⟩
  -- Pick coordinate `k0` with `v k0 = true`!
  have hex_k0 : ∃ k0 : Fin p, v k0 = true :=
    Classical.byContradiction fun hnone =>
      hv (funext fun k => match hvk : v k with | false => rfl | true => False.elim (hnone ⟨k, hvk⟩))
  obtain ⟨k0, hk0⟩ := hex_k0
  -- Mixed shift of `m + m` private variables: row 1 of `A` (`uA`) AND `zDual`-direction of `B` (`uB`)!
  let uA (u : Vec (m + m)) (j : Fin m) : Bool := u ⟨j.val, by omega⟩
  let uB (u : Vec (m + m)) (j : Fin m) : Bool := u ⟨m + j.val, by omega⟩
  let sh : RectDom 2 m p → Vec (m + m) → RectDom 2 m p := fun z u =>
    (fun i j => xor (z.1 i j) (decide (i = ⟨1, by omega⟩) && uA u j),
     fun j k => xor (z.2 j k) (uB u j && zDual k))
  let coeff : RectDom 2 m p → Vec (m + m) := fun z idx =>
    if h : idx.val < m then vdot v (z.2 ⟨idx.val, h⟩)
    else z.1 ⟨0, by omega⟩ ⟨idx.val - m, by omega⟩
  have hdot_shift : ∀ (r : Vec p) (z : RectDom 2 m p) (u : Vec (m + m)) (j : Fin m),
      vdot r (fun k => xor (z.2 j k) (uB u j && zDual k)) =
      xor (vdot r (z.2 j)) (uB u j && vdot r zDual) := fun r z u j => by
    have h1 : (fun k => xor (z.2 j k) (uB u j && zDual k)) = vxor (z.2 j) (vscale (uB u j) zDual) := rfl
    rw [h1, vdot_xor_right]
    congr 1
    cases uB u j
    · rw [vscale_false, vdot_zero_right]; rfl
    · rw [vscale_true]; simp
  -- Eliminate `m + m` private variables using `extra = qVec (mat2 w v)` preserving `[qVec (mat2 v vzero)]`!
  obtain ⟨r, hr, prog0⟩ := eliminate_vec (N := m + m) (qVec (mat2 w v)) [qVec (mat2 v vzero)] sh coeff
    (by
      rintro f (⟨i, j, rfl⟩ | ⟨j, k, rfl⟩)
      · refine ⟨if i = ⟨1, by omega⟩ then vbasis ⟨j.val, by omega⟩ else vzero, fun x u => ?_⟩
        by_cases hi : i = ⟨1, by omega⟩
        · simp only [sh, hi, decide_true, Bool.true_and, ↓reduceIte, vdot_vbasis_left, uA]
        · simp only [sh, hi, decide_false, Bool.false_and, ↓reduceIte, vdot_zero_left, Bool.xor_false]
      · refine ⟨if zDual k then vbasis ⟨m + j.val, by omega⟩ else vzero, fun x u => ?_⟩
        cases hzk : zDual k
        · simp [sh, hzk, vdot_zero_left]
        · simp [sh, hzk, vdot_vbasis_left, uB])
    (by
      intro target
      let A : Mat 2 m := fun i j => if i = ⟨0, by omega⟩ then target ⟨m + j.val, by omega⟩ else false
      let B : Mat m p := fun j k => decide (k = k0) && target ⟨j.val, by omega⟩
      refine ⟨(A, B), funext fun idx => ?_⟩
      dsimp only [coeff]
      by_cases hlt : idx.val < m
      · simp only [hlt, ↓reduceDIte, vdot, B]
        rw [xorFin_single k0 _ (fun k hk => by simp [hk])]
        simp [hk0]
      · simp only [hlt, ↓reduceDIte, A, ↓reduceIte]
        exact congrArg target (Fin.ext (by dsimp; omega)))
    (by
      intro z u
      rw [qVec_mat2, qVec_mat2]
      dsimp only [sh]
      have h0 : xorFin m (fun j =>
          xor (z.1 ⟨0, by omega⟩ j) (decide ((⟨0, by omega⟩ : Fin 2) = ⟨1, by omega⟩) && uA u j) &&
          vdot w (fun k => xor (z.2 j k) (uB u j && zDual k))) =
          xor (xorFin m (fun j => z.1 ⟨0, by omega⟩ j && vdot w (z.2 j)))
              (xorFin m (fun j => z.1 ⟨0, by omega⟩ j && uB u j)) := by
        rw [← xorFin_xor]
        refine xorFin_congr fun j => ?_
        rw [hdot_shift w z u j, hzw, Bool.and_true]
        simp only [show (decide ((⟨0, by omega⟩ : Fin 2) = ⟨1, by omega⟩)) = false by decide,
          Bool.false_and, Bool.xor_false]
        cases z.1 ⟨0, by omega⟩ j <;> cases vdot w (z.2 j) <;> cases uB u j <;> rfl
      have h1 : xorFin m (fun j =>
          xor (z.1 ⟨1, by omega⟩ j) (decide ((⟨1, by omega⟩ : Fin 2) = ⟨1, by omega⟩) && uA u j) &&
          vdot v (fun k => xor (z.2 j k) (uB u j && zDual k))) =
          xor (xorFin m (fun j => z.1 ⟨1, by omega⟩ j && vdot v (z.2 j)))
              (xorFin m (fun j => uA u j && vdot v (z.2 j))) := by
        rw [← xorFin_xor]
        refine xorFin_congr fun j => ?_
        rw [hdot_shift v z u j, hzv, Bool.and_false, Bool.xor_false]
        simp only [decide_true, Bool.true_and]
        cases z.1 ⟨1, by omega⟩ j <;> cases uA u j <;> cases vdot v (z.2 j) <;> rfl
      rw [h0, h1]
      have hdot : vdot (coeff z) u =
          xor (xorFin m (fun j => uA u j && vdot v (z.2 j)))
              (xorFin m (fun j => z.1 ⟨0, by omega⟩ j && uB u j)) := by
        simp only [vdot]; rw [xorFin_add]
        congr 1
        · exact xorFin_congr fun j => by simp [coeff, uA, j.isLt, Bool.and_comm]; rfl
        · exact xorFin_congr fun j => by
            have hnot : ¬ (m + j.val < m) := by omega
            have hsub : m + j.val - m = j.val := by omega
            simp [coeff, uB, hnot, hsub]
      rw [hdot]
      generalize xorFin m (fun j => z.1 ⟨0, by omega⟩ j && vdot w (z.2 j)) = a
      generalize xorFin m (fun j => z.1 ⟨1, by omega⟩ j && vdot v (z.2 j)) = b
      generalize xorFin m (fun j => z.1 ⟨0, by omega⟩ j && uB u j) = c
      generalize xorFin m (fun j => uA u j && vdot v (z.2 j)) = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl)
    (by
      intro f hf z u
      simp only [List.mem_singleton] at hf; subst hf
      rw [qVec_mat2, qVec_mat2]
      dsimp only [sh]
      have h0 : xorFin m (fun j =>
          xor (z.1 ⟨0, by omega⟩ j) (decide ((⟨0, by omega⟩ : Fin 2) = ⟨1, by omega⟩) && uA u j) &&
          vdot v (fun k => xor (z.2 j k) (uB u j && zDual k))) =
          xorFin m (fun j => z.1 ⟨0, by omega⟩ j && vdot v (z.2 j)) := by
        refine xorFin_congr fun j => ?_
        rw [hdot_shift v z u j, hzv, Bool.and_false, Bool.xor_false]
        simp only [show (decide ((⟨0, by omega⟩ : Fin 2) = ⟨1, by omega⟩)) = false by decide,
          Bool.false_and, Bool.xor_false]
      have h1 : xorFin m (fun j =>
          xor (z.1 ⟨1, by omega⟩ j) (decide ((⟨1, by omega⟩ : Fin 2) = ⟨1, by omega⟩) && uA u j) &&
          vdot vzero (fun k => xor (z.2 j k) (uB u j && zDual k))) =
          xorFin m (fun j => z.1 ⟨1, by omega⟩ j && vdot vzero (z.2 j)) := by
        simp only [vdot_zero_left, Bool.and_false]
      rw [h0, h1])
    (.base _ ⟨mat2 w v, ⟨vbasis ⟨1, by omega⟩, (vcomb_basis ⟨1, by omega⟩ Bpair).symm⟩, rfl⟩)
    (by
      intro f hf; simp only [List.mem_singleton] at hf; subst hf
      exact .base _ ⟨mat2 v vzero, ⟨vbasis ⟨0, by omega⟩, (vcomb_basis ⟨0, by omega⟩ Bpair).symm⟩, rfl⟩)
    prog
  -- Now the surviving `qVec (mat2 v vzero)` has `rrank = 1`, costing at least `m` more gates!
  let G0 : Subspace (2 * p) := spanSubspace (fun _ : Fin 1 => mat2 v vzero)
  have progG0 : Program r (rectInputs 2 m p) (subspaceFamily G0) := by
    apply decode prog0
    rintro _ ⟨w0, ⟨c, rfl⟩, rfl⟩
    cases hc : c 0
    · have h0 : vcomb c (fun _ : Fin 1 => mat2 v vzero) = vzero := by
        funext idx; simp [vcomb, xorFin, hc, vzero]
      rw [h0, qVec_zero]; exact .konst false
    · have h1 : vcomb c (fun _ : Fin 1 => mat2 v vzero) = mat2 v vzero := by
        funext idx; simp [vcomb, xorFin, hc]
      rw [h1]; exact .base _ (List.mem_singleton.mpr rfl)
  have hrrG0 : 1 ≤ rrank G0 := by
    unfold rrank
    have hlt : dim (kerRight G0) < p := by
      -- `kerRight G0` is a proper subspace of `fullSpace p` since `vbasis k0 ∉ kerRight G0`!
      have hne : ¬ (kerRight G0).mem (vbasis k0) := by
        intro hmem
        have h0 := congrFun (hmem (mat2 v vzero) ⟨fun _ => true, by funext idx; simp [vcomb, xorFin]⟩) ⟨0, by omega⟩
        simp only [matMulVec, unflatMat_mat2_0, vdot_vbasis_right, vzero, hk0] at h0
        cases h0
      obtain ⟨Bk, hBk⟩ := exists_basis_dim (kerRight G0)
      let B1 : Fin (dim (kerRight G0) + 1) → Vec p := Fin.cases (vbasis k0) Bk
      have hli1 : LinIndep B1 := by
        intro c hc
        have hc0 : c 0 = false := by
          cases h0 : c 0
          · rfl
          · exfalso; apply hne
            rw [vcomb_succ, h0, vscale_true] at hc
            have heq : vbasis k0 = vcomb (fun i => c i.succ) Bk := (vxor_eq_zero_iff _ _).mp hc
            rw [heq]; exact span_mem_of_basis hBk.2.1 ⟨_, rfl⟩
        intro i; refine Fin.cases hc0 (fun j => ?_) i
        rw [vcomb_succ, hc0, vscale_false, vxor_zero_left] at hc
        exact hBk.1 (fun t => c t.succ) hc j
      have hle := linIndep_le_dim hli1
      omega
    omega
  have hr_lb := rrank_lower G0 progG0
  have : m ≤ m * rrank G0 := Nat.le_mul_of_pos_right m (by omega)
  omega

/-- **Type-1 Full-Column Lower Bound (`2m`):**
    For any nonzero `v ∈ Vec p`, `G = span(mat2 v 0, mat2 0 v)` requires at least `2 * m` AND gates. -/
theorem full_col_lower_2m {m p k : Nat} (v : Vec p) (hv : v ≠ vzero)
    (prog : Program k (rectInputs 2 m p) (subspaceFamily (spanSubspace (pair2 (mat2 v vzero) (mat2 vzero v))))) :
    2 * m ≤ k := by
  let Bcol : Fin 2 → Vec (2 * p) := pair2 (mat2 v vzero) (mat2 vzero v)
  let G := spanSubspace Bcol
  have htr := program_transpose prog
  have hrr_tr : rrank (transposeSubspace G) = 2 := by
    unfold rrank
    have hex_k0 : ∃ k0 : Fin p, v k0 = true :=
      Classical.byContradiction fun hnone =>
        hv (funext fun k => match hvk : v k with | false => rfl | true => False.elim (hnone ⟨k, hvk⟩))
    obtain ⟨k0, hk0⟩ := hex_k0
    have hker0 : ∀ u : Vec 2, (kerRight (transposeSubspace G)).mem u → u = vzero := by
      intro u hu
      have h0 := congrFun (hu (matTransposeVec (mat2 v vzero))
        ⟨mat2 v vzero, ⟨vbasis ⟨0, by omega⟩, (vcomb_basis ⟨0, by omega⟩ Bcol).symm⟩, rfl⟩) k0
      have h1 := congrFun (hu (matTransposeVec (mat2 vzero v))
        ⟨mat2 vzero v, ⟨vbasis ⟨1, by omega⟩, (vcomb_basis ⟨1, by omega⟩ Bcol).symm⟩, rfl⟩) k0
      simp only [matMulVec, matTransposeVec, unflatMat_flatMat, vdot, xorFin, Bool.xor_false, vzero] at h0 h1
      have hsucc : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).succ = ⟨1, by omega⟩ := rfl
      rw [hsucc] at h0 h1
      have hm00 : unflatMat (mat2 v vzero) ⟨0, by omega⟩ k0 = true := by rw [unflatMat_mat2_0]; exact hk0
      have hm01 : unflatMat (mat2 v vzero) ⟨1, by omega⟩ k0 = false := by rw [unflatMat_mat2_1]; rfl
      have hm10 : unflatMat (mat2 vzero v) ⟨0, by omega⟩ k0 = false := by rw [unflatMat_mat2_0]; rfl
      have hm11 : unflatMat (mat2 vzero v) ⟨1, by omega⟩ k0 = true := by rw [unflatMat_mat2_1]; exact hk0
      rw [hm00, hm01] at h0; rw [hm10, hm11] at h1
      funext i
      match i with
      | ⟨0, _⟩ => simpa [vzero] using h0
      | ⟨1, _⟩ => simpa [vzero] using h1
    have hdim0 : dim (kerRight (transposeSubspace G)) = 0 := by
      apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
      refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun u hu => ⟨fun i => i.elim0, ?_⟩⟩
      rw [hker0 u hu]; rfl
    rw [hdim0]
  have hlb := rrank_lower (transposeSubspace G) htr
  rw [hrr_tr, Nat.mul_comm] at hlb
  exact hlb

/-- **Row-Span Dimension Identity for `2 × p` Subspaces:**
    `dim (rowSpan2 W) = rrank W`. -/
def rowSpan2 {p : Nat} (W : Subspace (2 * p)) : Subspace p where
  mem r := ∃ w1 w2, W.mem w1 ∧ W.mem w2 ∧
    r = vxor (unflatMat w1 ⟨0, by omega⟩) (unflatMat w2 ⟨1, by omega⟩)
  zero_mem := ⟨vzero, vzero, W.zero_mem, W.zero_mem, (vxor_zero_left vzero).symm⟩
  add_mem := by
    rintro _ _ ⟨a1, a2, ha1, ha2, rfl⟩ ⟨b1, b2, hb1, hb2, rfl⟩
    refine ⟨vxor a1 b1, vxor a2 b2, W.add_mem ha1 hb1, W.add_mem ha2 hb2, funext fun k => ?_⟩
    simp only [vxor, unflatMat_xor]
    generalize unflatMat a1 ⟨0, by omega⟩ k = x1
    generalize unflatMat b1 ⟨0, by omega⟩ k = x2
    generalize unflatMat a2 ⟨1, by omega⟩ k = y1
    generalize unflatMat b2 ⟨1, by omega⟩ k = y2
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl

theorem dim_rowSpan2_eq_rrank {p : Nat} (W : Subspace (2 * p)) :
    dim (rowSpan2 W) = rrank W := by
  let S := rowSpan2 W
  obtain ⟨Bs, hBs⟩ := exists_basis_dim S
  let evalS : Vec p → Vec (dim S) := fun v i => vdot (Bs i) v
  have hlin : ∀ u v, evalS (vxor u v) = vxor (evalS u) (evalS v) := fun u v =>
    funext fun i => vdot_xor_right (Bs i) u v
  have hrn := rank_nullity (fullSpace p) evalS hlin
  rw [dim_fullSpace] at hrn
  have hker_eq : dim (kerIn (fullSpace p) evalS hlin) = dim (kerRight W) := by
    apply dim_eq_of_mem_iff
    intro v
    constructor
    · intro hv w hw; funext i
      have hi_mem : S.mem (unflatMat w i) := by
        match i with
        | ⟨0, _⟩ => exact ⟨w, vzero, hw, W.zero_mem, (vxor_zero_right _).symm⟩
        | ⟨1, _⟩ => exact ⟨vzero, w, W.zero_mem, hw, (vxor_zero_left _).symm⟩
      obtain ⟨c, hc⟩ := hBs.2.2 _ hi_mem
      change vdot (unflatMat w i) v = false
      rw [hc, vdot_vcomb_left]
      rw [xorFin_congr fun j => by
        have hj := congrFun hv.2 j
        simp only [evalS, vzero] at hj
        rw [hj, Bool.and_false]]
      exact xorFin_zero _
    · intro hv
      refine ⟨trivial, funext fun j => ?_⟩
      obtain ⟨w1, w2, hw1, hw2, hBsj⟩ := hBs.2.1 j
      simp only [evalS, vzero, hBsj, vdot_xor_left]
      have h1 := congrFun (hv w1 hw1) ⟨0, by omega⟩
      have h2 := congrFun (hv w2 hw2) ⟨1, by omega⟩
      simp only [matMulVec, vzero] at h1 h2
      rw [h1, h2]; rfl
  have him_eq : dim (imOf (fullSpace p) evalS hlin) = dim S := by
    rw [dim_eq_of_mem_iff (W2 := fullSpace (dim S)) fun y =>
      ⟨fun _ => trivial, fun _ => by
        obtain ⟨x, hx⟩ := vdot_surj_of_linIndep hBs.1 y
        exact ⟨x, trivial, funext hx⟩⟩, dim_fullSpace]
  rw [hker_eq, him_eq] at hrn
  unfold rrank
  change dim S = p - dim (kerRight W)
  omega

/-- **Grassmann `2 × p` Subspace Elimination Theorem:**
    Every subspace `W ⊆ F_2^{2 × p}` with `rrank W + 1 ≤ dim W` requires at least
    `(rrank W + 1) * m` AND gates! -/
theorem two_by_p_subspace_elim_lower {m p k : Nat} (W : Subspace (2 * p))
    (hdim : rrank W + 1 ≤ dim W)
    (prog : Program k (rectInputs 2 m p) (subspaceFamily W)) :
    (rrank W + 1) * m ≤ k := by
  let pi1 : Vec (2 * p) → Vec p := fun w => unflatMat w ⟨1, by omega⟩
  have hpi1_lin : ∀ u v, pi1 (vxor u v) = vxor (pi1 u) (pi1 v) := fun _ _ => rfl
  let K0_mat := kerIn W pi1 hpi1_lin
  let pi0 : Vec (2 * p) → Vec p := fun w => unflatMat w ⟨0, by omega⟩
  have hpi0_lin : ∀ u v, pi0 (vxor u v) = vxor (pi0 u) (pi0 v) := fun _ _ => rfl
  let A := imOf K0_mat pi0 hpi0_lin
  let B := imOf W pi1 hpi1_lin
  let S := rowSpan2 W
  -- `dim A = dim K0_mat` because `pi0` is injective on `K0_mat`!
  have hdimA : dim A = dim K0_mat := by
    have hrn := rank_nullity K0_mat pi0 hpi0_lin
    have hker0 : dim (kerIn K0_mat pi0 hpi0_lin) = 0 := by
      apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
      refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun w hw => ⟨fun i => i.elim0, ?_⟩⟩
      rw [mat2_eq_unflat w]
      have h0 : unflatMat w ⟨0, by omega⟩ = vzero := hw.2
      have h1 : unflatMat w ⟨1, by omega⟩ = vzero := hw.1.2
      rw [h0, h1]
      funext idx
      have hp : 0 < p := by
        cases p with
        | zero => simp at idx; exact idx.elim0
        | succ _ => exact Nat.zero_lt_succ _
      simp [mat2, flatMat, pair2, vzero, vcomb, xorFin]
    change dim K0_mat = dim (kerIn K0_mat pi0 hpi0_lin) + dim A at hrn
    omega
  have hrnW : dim W = dim K0_mat + dim B := rank_nullity W pi1 hpi1_lin
  have hdimS : dim S = rrank W := dim_rowSpan2_eq_rrank W
  have hAS : ∀ v, A.mem v → S.mem v := by
    rintro _ ⟨w, ⟨hw, _⟩, rfl⟩
    exact ⟨w, vzero, hw, W.zero_mem, (vxor_zero_right _).symm⟩
  have hBS : ∀ v, B.mem v → S.mem v := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨vzero, w, W.zero_mem, hw, (vxor_zero_left _).symm⟩
  -- Grassmann intersection: `dim S = rrank W < dim W = dim A + dim B`!
  obtain ⟨v, hv_nz, hvA, hvB⟩ := grassmann_inter hAS hBS (by omega)
  obtain ⟨w0, ⟨hw0W, hw0_r1⟩, hv_eq0⟩ := hvA
  obtain ⟨w1, hw1W, hv_eq1⟩ := hvB
  have hm0 : W.mem (mat2 v vzero) := by
    have heq : mat2 v vzero = w0 := by
      rw [mat2_eq_unflat w0, ← hv_eq0, ← hw0_r1]
    rw [heq]; exact hw0W
  let u := unflatMat w1 ⟨0, by omega⟩
  have hm1 : W.mem (mat2 u v) := by
    have heq : mat2 u v = w1 := by
      rw [mat2_eq_unflat w1, ← hv_eq1]
    rw [heq]; exact hw1W
  have hcomb2 : ∀ (c : Fin 2 → Bool) (x y : Vec (2 * p)),
      vcomb c (pair2 x y) = vxor (vscale (c ⟨0, by omega⟩) x) (vscale (c ⟨1, by omega⟩) y) := by
    intro c x y; funext idx
    simp only [vcomb, xorFin, Bool.xor_false, vxor, vscale]
    have hsucc : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).succ = ⟨1, by omega⟩ := rfl
    rw [hsucc]; simp [pair2]
  have hType1 : W.mem (mat2 vzero v) → (rrank W + 1) * m ≤ k := fun hm01 => by
    let G := spanSubspace (pair2 (mat2 v vzero) (mat2 vzero v))
    have hGW : ∀ w, G.mem w → W.mem w := fun w hw =>
      span_mem_of_basis (fun i => by
        match i with | ⟨0, _⟩ => exact hm0 | ⟨1, _⟩ => exact hm01) hw
    have hrrG : rrank G ≤ 1 := by
      rw [← dim_rowSpan2_eq_rrank G]
      have hsub : ∀ r, (rowSpan2 G).mem r → (spanSubspace (fun _ : Fin 1 => v)).mem r := by
        rintro _ ⟨a, b, ⟨ca, rfl⟩, ⟨cb, rfl⟩, rfl⟩
        have ha0 : unflatMat (vcomb ca (pair2 (mat2 v vzero) (mat2 vzero v))) ⟨0, by omega⟩ =
            vscale (ca ⟨0, by omega⟩) v := by
          rw [hcomb2]; funext idx
          change xor (unflatMat (vscale (ca ⟨0, by omega⟩) (mat2 v vzero)) ⟨0, by omega⟩ idx)
                     (unflatMat (vscale (ca ⟨1, by omega⟩) (mat2 vzero v)) ⟨0, by omega⟩ idx) = _
          cases ca ⟨0, by omega⟩ <;> cases ca ⟨1, by omega⟩ <;>
            simp only [vscale_false, vscale_true, unflatMat_zero, unflatMat_mat2_0, vzero, vscale,
              Bool.xor_false, Bool.false_and, Bool.true_and]
        have hb1 : unflatMat (vcomb cb (pair2 (mat2 v vzero) (mat2 vzero v))) ⟨1, by omega⟩ =
            vscale (cb ⟨1, by omega⟩) v := by
          rw [hcomb2]; funext idx
          change xor (unflatMat (vscale (cb ⟨0, by omega⟩) (mat2 v vzero)) ⟨1, by omega⟩ idx)
                     (unflatMat (vscale (cb ⟨1, by omega⟩) (mat2 vzero v)) ⟨1, by omega⟩ idx) = _
          cases cb ⟨0, by omega⟩ <;> cases cb ⟨1, by omega⟩ <;>
            simp only [vscale_false, vscale_true, unflatMat_zero, unflatMat_mat2_1, vzero, vscale,
              Bool.false_xor, Bool.xor_false, Bool.false_and, Bool.true_and]
        rw [ha0, hb1]
        refine ⟨fun _ => xor (ca ⟨0, by omega⟩) (cb ⟨1, by omega⟩), funext fun idx => ?_⟩
        simp only [vcomb, xorFin, Bool.xor_false, vxor, vscale]
        cases ca ⟨0, by omega⟩ <;> cases cb ⟨1, by omega⟩ <;> cases v idx <;> rfl
      have hle := dim_mono hsub
      have hle1 : dim (spanSubspace (fun _ : Fin 1 => v)) ≤ 1 := by
        obtain ⟨Bs, hBs⟩ := exists_basis_dim (spanSubspace (fun _ : Fin 1 => v))
        exact linIndep_le_span hBs.1 (fun i => hBs.2.1 i)
      omega
    obtain ⟨r, hr, progG⟩ := quotient_rrank_elim (dim W - dim G) rfl hGW prog
    have h2m := full_col_lower_2m v hv_nz progG
    have hrr1 : 1 ≤ rrank W := by
      by_cases h0 : rrank W = 0
      · exfalso
        have hS0 : dim S = 0 := by rw [hdimS, h0]
        exact hv_nz (eq_zero_of_dim_zero hS0 (hAS v ⟨w0, ⟨hw0W, hw0_r1⟩, hv_eq0⟩))
      · omega
    have hmul : m * (rrank W - rrank G) + 2 * m ≥ (rrank W + 1) * m := by
      have h1 : rrank W - rrank G + 2 ≥ rrank W + 1 := by omega
      calc m * (rrank W - rrank G) + 2 * m
          = (rrank W - rrank G + 2) * m := by rw [Nat.add_mul, Nat.mul_comm]
        _ ≥ (rrank W + 1) * m := Nat.mul_le_mul_right m h1
    omega
  by_cases hu0 : u = vzero
  · rw [hu0] at hm1; exact hType1 hm1
  · by_cases huv : u = v
    · rw [huv] at hm1
      have hm01 : W.mem (mat2 vzero v) := by
        have heq : mat2 vzero v = vxor (mat2 v vzero) (mat2 v v) := by
          rw [mat2_xor, vxor_self, vxor_zero_left]
        rw [heq]; exact W.add_mem hm0 hm1
      exact hType1 hm01
    · -- Type 2: Nilpotent `2 × 2` pair `mat2 v 0, mat2 u v ∈ W` (`rrank G ≤ 2`, `MC(G) ≥ 3m`)!
      let G := spanSubspace (pair2 (mat2 v vzero) (mat2 u v))
      have hGW : ∀ w, G.mem w → W.mem w := fun w hw =>
        span_mem_of_basis (fun i => by
          match i with | ⟨0, _⟩ => exact hm0 | ⟨1, _⟩ => exact hm1) hw
      have hrrG : rrank G ≤ 2 := by
        rw [← dim_rowSpan2_eq_rrank G]
        let U2 : Fin 2 → Vec p := pair2 v u
        have hsub : ∀ r, (rowSpan2 G).mem r → (spanSubspace U2).mem r := by
          rintro _ ⟨a, b, ⟨ca, rfl⟩, ⟨cb, rfl⟩, rfl⟩
          have ha0 : unflatMat (vcomb ca (pair2 (mat2 v vzero) (mat2 u v))) ⟨0, by omega⟩ =
              vxor (vscale (ca ⟨0, by omega⟩) v) (vscale (ca ⟨1, by omega⟩) u) := by
            rw [hcomb2]; funext idx
            change xor (unflatMat (vscale (ca ⟨0, by omega⟩) (mat2 v vzero)) ⟨0, by omega⟩ idx)
                       (unflatMat (vscale (ca ⟨1, by omega⟩) (mat2 u v)) ⟨0, by omega⟩ idx) = _
            cases ca ⟨0, by omega⟩ <;> cases ca ⟨1, by omega⟩ <;>
              simp only [vscale_false, vscale_true, unflatMat_zero, unflatMat_mat2_0, vscale, vxor,
                Bool.false_xor, Bool.xor_false, Bool.false_and, Bool.true_and]
          have hb1 : unflatMat (vcomb cb (pair2 (mat2 v vzero) (mat2 u v))) ⟨1, by omega⟩ =
              vscale (cb ⟨1, by omega⟩) v := by
            rw [hcomb2]; funext idx
            change xor (unflatMat (vscale (cb ⟨0, by omega⟩) (mat2 v vzero)) ⟨1, by omega⟩ idx)
                       (unflatMat (vscale (cb ⟨1, by omega⟩) (mat2 u v)) ⟨1, by omega⟩ idx) = _
            cases cb ⟨0, by omega⟩ <;> cases cb ⟨1, by omega⟩ <;>
              simp only [vscale_false, vscale_true, unflatMat_zero, unflatMat_mat2_1, vzero, vscale,
                Bool.false_xor, Bool.xor_false, Bool.false_and, Bool.true_and]
          rw [ha0, hb1]
          refine ⟨pair2 (xor (ca ⟨0, by omega⟩) (cb ⟨1, by omega⟩)) (ca ⟨1, by omega⟩), funext fun idx => ?_⟩
          simp only [vcomb, xorFin, Bool.xor_false, vxor, vscale, U2]
          have hsucc : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).succ = ⟨1, by omega⟩ := rfl
          rw [hsucc]; simp only [pair2, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
          cases ca ⟨0, by omega⟩ <;> cases ca ⟨1, by omega⟩ <;> cases cb ⟨1, by omega⟩ <;> cases v idx <;> cases u idx <;> rfl
        have hle := dim_mono hsub
        have hle2 : dim (spanSubspace U2) ≤ 2 := by
          obtain ⟨Bs, hBs⟩ := exists_basis_dim (spanSubspace U2)
          exact linIndep_le_span hBs.1 (fun i => hBs.2.1 i)
        omega
      obtain ⟨r, hr, progG⟩ := quotient_rrank_elim (dim W - dim G) rfl hGW prog
      have h3m := nilpotent_pair_lower_3m v u hv_nz hu0 huv progG
      have hmul : m * (rrank W - rrank G) + 3 * m ≥ (rrank W + 1) * m := by
        have h1 : rrank W - rrank G + 3 ≥ rrank W + 1 := by omega
        calc m * (rrank W - rrank G) + 3 * m
            = (rrank W - rrank G + 3) * m := by rw [Nat.add_mul, Nat.mul_comm]
          _ ≥ (rrank W + 1) * m := Nat.mul_le_mul_right m h1
      omega

/-- Direct basis-level last-gate cut on a subspace `W`:
    peeling one last gate from a `(k + 1)`-gate circuit for `W` (`dim W ≥ 1`) yields
    a codimension-1 subspace `H ⊂ W` computed by the `k`-gate prefix. -/
theorem lastCut_subspace {n m p k : Nat} (W : Subspace (n * p)) (hd : 1 ≤ dim W)
    (prog : Program (k + 1) (rectInputs n m p) (subspaceFamily W)) :
    ∃ H : Subspace (n * p),
      (∀ w, H.mem w → W.mem w) ∧
      dim H + 1 = dim W ∧
      Program k (rectInputs n m p) (subspaceFamily H) := by
  obtain ⟨C, wGate, pref, dec⟩ := lastCut prog
  obtain ⟨B, hB⟩ := exists_basis_dim W
  have hdecB : ∀ i : Fin (dim W), ∃ (c : Bool) (b : Signal (RectDom n m p)),
      Aff C b ∧ qVec (B i) = plus b (scale c wGate) := fun i =>
    dec (qVec (B i)) ⟨B i, hB.2.1 i, rfl⟩
  let cB : Fin (dim W) → Bool := fun i => Classical.choose (hdecB i)
  let bB : Fin (dim W) → Signal (RectDom n m p) := fun i => Classical.choose (Classical.choose_spec (hdecB i))
  have hbB_aff : ∀ i, Aff C (bB i) := fun i => (Classical.choose_spec (Classical.choose_spec (hdecB i))).1
  have hbB_eq : ∀ i, qVec (B i) = plus (bB i) (scale (cB i) wGate) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hdecB i))).2
  let d' := dim W - 1
  have hd' : dim W = d' + 1 := by omega
  -- Swap a `true` entry of `cB` to index `0` if one exists!
  let B0 : Fin (d' + 1) → Vec (n * p) := fun i => B ⟨i.val, by omega⟩
  let c0 : Fin (d' + 1) → Bool := fun i => cB ⟨i.val, by omega⟩
  let b0 : Fin (d' + 1) → Signal (RectDom n m p) := fun i => bB ⟨i.val, by omega⟩
  have hB0_bas : IsBasis W B0 := by
    refine ⟨?_, fun i => hB.2.1 _, fun v hv => ?_⟩
    · intro c hc i
      let c' : Fin (dim W) → Bool := fun j => c ⟨j.val, by omega⟩
      have hc' : vcomb c' B = vzero := by
        funext idx; have hidx := congrFun hc idx
        simp only [vcomb, vzero] at hidx ⊢
        rw [xorFin_cast hd']; exact hidx
      exact hB.1 c' hc' ⟨i.val, by omega⟩
    · obtain ⟨c, rfl⟩ := hB.2.2 v hv
      refine ⟨fun i => c ⟨i.val, by omega⟩, funext fun idx => ?_⟩
      simp only [vcomb]
      rw [xorFin_cast hd']
  by_cases hex : ∃ p0 : Fin (d' + 1), c0 p0 = true
  · obtain ⟨p0, hp0⟩ := hex
    let B1 : Fin (d' + 1) → Vec (n * p) := fun i => B0 (swap0 p0 i)
    let c1 : Fin (d' + 1) → Bool := fun i => c0 (swap0 p0 i)
    let b1 : Fin (d' + 1) → Signal (RectDom n m p) := fun i => b0 (swap0 p0 i)
    have hli1 : LinIndep B1 := linIndep_swap0 p0 hB0_bas.1
    have hc10 : c1 0 = true := by dsimp only [c1]; rw [swap0_zero]; exact hp0
    let BH : Fin d' → Vec (n * p) := fun i =>
      if c1 i.succ then vxor (B1 i.succ) (B1 0) else B1 i.succ
    have hBH_li : LinIndep BH := by
      intro a ha i
      let a0 : Bool := xorFin d' (fun j => a j && c1 j.succ)
      let aF : Fin (d' + 1) → Bool := Fin.cases a0 a
      have hF : vcomb aF B1 = vzero := by
        funext idx
        have hidx := congrFun ha idx
        simp only [vcomb, vzero] at hidx ⊢
        change xor (a0 && B1 0 idx) (xorFin d' (fun j => a j && B1 j.succ idx)) = false
        rw [← hidx]
        have hterm : ∀ j : Fin d',
            (a j && BH j idx) = xor (a j && c1 j.succ && B1 0 idx) (a j && B1 j.succ idx) := by
          intro j; simp only [BH]
          cases hc1j : c1 j.succ
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and, Bool.false_xor]
          · simp only [↓reduceIte, Bool.and_true, vxor]
            cases a j <;> cases B1 j.succ idx <;> cases B1 0 idx <;> rfl
        rw [xorFin_congr hterm, xorFin_xor, xorFin_and_right]
      exact hli1 aF hF i.succ
    let H := spanSubspace BH
    have hBH_bas : IsBasis H BH := ⟨hBH_li, fun i => ⟨vbasis i, (vcomb_basis i BH).symm⟩, fun _ hv => hv⟩
    have hBH_W : ∀ i, W.mem (BH i) := fun i => by
      simp only [BH]
      cases c1 i.succ
      · exact hB0_bas.2.1 _
      · exact W.add_mem (hB0_bas.2.1 _) (hB0_bas.2.1 _)
    have hBH_aff : ∀ i, Aff C (qVec (BH i)) := fun i => by
      simp only [BH]
      cases hci : c1 i.succ
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have heq : qVec (B1 i.succ) = b1 i.succ := by
          have h := hbB_eq ⟨(swap0 p0 i.succ).val, by omega⟩
          change qVec (B1 i.succ) = plus (b1 i.succ) (scale (c1 i.succ) wGate) at h
          rw [h, hci]; funext x; simp [plus, scale]
        rw [heq]; exact hbB_aff _
      · simp only [↓reduceIte]
        have h1 := hbB_eq ⟨(swap0 p0 i.succ).val, by omega⟩
        have h0 := hbB_eq ⟨(swap0 p0 0).val, by omega⟩
        change qVec (B1 i.succ) = plus (b1 i.succ) (scale (c1 i.succ) wGate) at h1
        change qVec (B1 0) = plus (b1 0) (scale (c1 0) wGate) at h0
        rw [qVec_xor, h1, h0, hci, hc10]
        have hcancel : plus (plus (b1 i.succ) (scale true wGate)) (plus (b1 0) (scale true wGate)) =
            plus (b1 i.succ) (b1 0) := by
          funext x; simp only [plus, scale, Bool.true_and]
          cases b1 i.succ x <;> cases b1 0 x <;> cases wGate x <;> rfl
        rw [hcancel]
        exact .add (hbB_aff _) (hbB_aff _)
    refine ⟨H, fun w hw => span_mem_of_basis hBH_W hw, by rw [dim_eq_of_isBasis hBH_bas]; omega, ?_⟩
    exact decode pref (aff_subspaceFamily_of_basis hBH_bas hBH_aff)
  · -- All `c0 i = false`: drop `B0 0`, keep `BH i = B0 i.succ`!
    have hall : ∀ i : Fin (d' + 1), c0 i = false := fun i => by
      cases hi : c0 i
      · rfl
      · exact False.elim (hex ⟨i, hi⟩)
    let BH : Fin d' → Vec (n * p) := fun i => B0 i.succ
    have hBH_li : LinIndep BH := fun a ha i => by
      have hF : vcomb (Fin.cases false a) B0 = vzero := by
        rw [vcomb_succ, Fin.cases_zero, vscale_false, vxor_zero_left]
        exact ha
      exact hB0_bas.1 _ hF i.succ
    let H := spanSubspace BH
    have hBH_bas : IsBasis H BH := ⟨hBH_li, fun i => ⟨vbasis i, (vcomb_basis i BH).symm⟩, fun _ hv => hv⟩
    have hBH_aff : ∀ i, Aff C (qVec (BH i)) := fun i => by
      have h := hbB_eq ⟨i.succ.val, by omega⟩
      change qVec (BH i) = plus (b0 i.succ) (scale (c0 i.succ) wGate) at h
      rw [h, hall i.succ]
      have : plus (b0 i.succ) (scale false wGate) = b0 i.succ := funext fun x => by simp [plus, scale]
      rw [this]; exact hbB_aff _
    refine ⟨H, fun w hw => span_mem_of_basis (fun i => hB0_bas.2.1 i.succ) hw,
      by rw [dim_eq_of_isBasis hBH_bas]; omega, ?_⟩
    exact decode pref (aff_subspaceFamily_of_basis hBH_bas hBH_aff)

/-- **The `2 × p` Subspace Lower Bound Theorem (`two_by_p_subspace_lower`):**
    For EVERY `m ≥ 1`, EVERY `p`, and EVERY subspace `W ⊆ F_2^{2 × p}` with `rrank W + 1 ≤ dim W`:
      `(rrank W + 1) * m + (dim W - rrank W - 1) ≤ k`. -/
theorem two_by_p_subspace_lower {m p : Nat} (hm : 1 ≤ m) :
    ∀ (d : Nat) {k : Nat} (W : Subspace (2 * p)),
      dim W = d →
      rrank W + 1 ≤ d →
      Program k (rectInputs 2 m p) (subspaceFamily W) →
      (rrank W + 1) * m + (d - rrank W - 1) ≤ k := by
  intro d
  induction d with
  | zero => intro _ _ _ hle _; omega
  | succ d ih =>
    intro k W hd hle prog
    by_cases heq : d + 1 = rrank W + 1
    · have hbase := two_by_p_subspace_elim_lower W (by omega) prog
      omega
    · have hstrict : rrank W + 2 ≤ d + 1 := by omega
      by_cases hdrop : ∃ H : Subspace (2 * p),
          (∀ w, H.mem w → W.mem w) ∧ dim H = d ∧ rrank H < rrank W
      · -- Case A: Some hyperplane `H ⊂ W` strictly drops `rrank`! Use `quotient_rrank_elim`!
        obtain ⟨H, hHW, hdimH, hrrH⟩ := hdrop
        obtain ⟨r, hr, progH⟩ := quotient_rrank_elim (dim W - dim H) rfl hHW prog
        have hih := ih H hdimH (by omega) progH
        have hmul : m * (rrank W - rrank H) + (rrank H + 1) * m = (rrank W + 1) * m := by
          rw [Nat.mul_comm m, ← Nat.add_mul]; congr 1; omega
        omega
      · -- Case B: EVERY hyperplane `H ⊂ W` preserves `rrank`! Peel the last gate!
        have hk_pos : 1 ≤ k := by
          have hbase := two_by_p_subspace_elim_lower W (by omega) prog
          have hrr_pos : 1 ≤ rrank W + 1 := by omega
          have : 1 ≤ (rrank W + 1) * m := Nat.mul_pos hrr_pos hm
          omega
        cases k with
        | zero => omega
        | succ k' =>
          obtain ⟨H, hHW, hdimH, progH⟩ := lastCut_subspace W (by omega) prog
          have hdimH' : dim H = d := by omega
          have hrr_le : rrank H ≤ rrank W := rrank_mono hHW
          have hrr_eq : rrank H = rrank W := by
            by_cases hlt : rrank H < rrank W
            · exact False.elim (hdrop ⟨H, hHW, hdimH', hlt⟩)
            · omega
          have hih := ih H hdimH' (by omega) progH
          rw [hrr_eq] at hih
          omega

/-! ### 8. General Rectangular `⟨n, m, p⟩` and Square `⟨n, n, n⟩` Unrestricted Lower Bounds -/

/-- **General `⟨2, m, p⟩` Rectangular Lower Bound:**
    For every `m ≥ 1` and `p ≥ 1`, binary `(2 × m) · (m × p)` matrix multiplication
    requires at least `(p + 1) * m + (p - 1)` AND gates. -/
theorem two_by_p_matrix_lower {m p k : Nat} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (prog : Program k (rectInputs 2 m p) (rectOutputs 2 m p)) :
    (p + 1) * m + (p - 1) ≤ k := by
  have hpW := program_subspace_of_rectOutputs prog
  have hrr := kerRight_fullSpace 2 p (by omega)
  have hdim := dim_fullSpace (2 * p)
  have h := two_by_p_subspace_lower hm (2 * p) (fullSpace (2 * p)) hdim (by omega) hpW
  rw [hrr] at h
  omega

/-- **Exact `⟨1, m, p⟩` Single-Row Lower Bound:**
    Binary `(1 × m) · (m × p)` requires at least `m * p` AND gates. -/
theorem rect_one_row_lower {m p k : Nat}
    (prog : Program k (rectInputs 1 m p) (rectOutputs 1 m p)) :
    m * p ≤ k := by
  have hpW := program_subspace_of_rectOutputs prog
  have h := rrank_lower (fullSpace (1 * p)) hpW
  rwa [kerRight_fullSpace 1 p (by omega)] at h

/-- **Exact `⟨n, m, 1⟩` Single-Column Lower Bound:**
    Binary `(n × m) · (m × 1)` requires at least `n * m` AND gates. -/
theorem rect_one_col_lower {n m k : Nat}
    (prog : Program k (rectInputs n m 1) (rectOutputs n m 1)) :
    n * m ≤ k := by
  have h := rect_one_row_lower (rectOutputs_transpose prog)
  rw [Nat.mul_comm] at h
  exact h

/-- **General Rectangular Lower Bound (Right-Asymmetric Form):**
    For all `n ≥ 2`, `m ≥ 1`, `p ≥ 1`:
      `(n + p - 1) * m + (p - 1) ≤ MC_∧(⟨n, m, p⟩)`. -/
theorem general_rect_matrix_lower_right {n m p k : Nat} (hn : 2 ≤ n) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (prog : Program k (rectInputs n m p) (rectOutputs n m p)) :
    (n + p - 1) * m + (p - 1) ≤ k := by
  -- Embed the top 2 rows `Mat 2 p` into `Mat n p`, and eliminate the remaining `n - 2` rows via transpose + `quotient_rrank_elim`!
  let top2 : Subspace (n * p) := {
    mem := fun w => ∀ i : Fin n, 2 ≤ i.val → ∀ c : Fin p, unflatMat w i c = false
    zero_mem := fun _ _ _ => rfl
    add_mem := fun hu hv i hi c => by simp [unflatMat_xor, hu i hi c, hv i hi c]
  }
  have hpW := program_subspace_of_rectOutputs prog
  have htrW := program_transpose hpW
  -- In the transposed problem `(p × m) · (m × n)`, `transposeSubspace top2` vanishes on columns `≥ 2`!
  have hsubTr : ∀ u, (transposeSubspace top2).mem u → (transposeSubspace (fullSpace (n * p))).mem u :=
    fun u ⟨w, _, hw⟩ => ⟨w, trivial, hw⟩
  obtain ⟨r, hr, progTr2⟩ := quotient_rrank_elim
    (dim (transposeSubspace (fullSpace (n * p))) - dim (transposeSubspace top2)) rfl hsubTr htrW
  -- `rrank (transposeSubspace (fullSpace (n * p))) = n` and `rrank (transposeSubspace top2) ≤ 2`!
  have hrrFull : rrank (transposeSubspace (fullSpace (n * p))) = n := by
    have hker : dim (kerRight (transposeSubspace (fullSpace (n * p)))) =
        dim (kerRight (fullSpace (p * n))) := by
      apply dim_eq_of_mem_iff
      intro v
      constructor
      · intro hv u _
        apply hv u
        refine ⟨flatMat (fun i c => unflatMat u c i), trivial, ?_⟩
        unfold matTransposeVec
        simp only [unflatMat_flatMat]
        exact flatMat_unflatMat u
      · intro hv u _
        exact hv u trivial
    unfold rrank
    rw [hker]
    exact kerRight_fullSpace p n hp
  have hrrTop2 : rrank (transposeSubspace top2) ≤ 2 := by
    unfold rrank
    -- Every basis vector `vbasis i` with `2 ≤ i.val` lies in `kerRight (transposeSubspace top2)`!
    let Bker : Fin (n - 2) → Vec n := fun t => vbasis ⟨2 + t.val, by omega⟩
    have hli : LinIndep Bker := by
      intro c hc t
      have h0 := congrFun hc ⟨2 + t.val, by omega⟩
      simp only [vcomb, vzero, Bker, vbasis] at h0
      rw [xorFin_single t _ (fun s hs => by
        have hne : (⟨2 + s.val, by omega⟩ : Fin n) ≠ ⟨2 + t.val, by omega⟩ := fun heq =>
          hs (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
        simp [hne])] at h0
      simpa using h0
    have hmem : ∀ t : Fin (n - 2), (kerRight (transposeSubspace top2)).mem (Bker t) := by
      intro t u ⟨w, hw, hwu⟩
      rw [← hwu]; funext c
      simp only [matMulVec, matTransposeVec, unflatMat_flatMat, Bker, vdot_vbasis_right, vzero]
      exact hw ⟨2 + t.val, by omega⟩ (by dsimp; omega) c
    obtain ⟨Bk, hBk⟩ := exists_basis_dim (kerRight (transposeSubspace top2))
    have hle := linIndep_le_span hli (fun t => hBk.2.2 _ (hmem t))
    omega
  -- Pull `progTr2` back to `(2 × m) · (m × p)` by zero-padding `A : Mat 2 m` to `Mat n m`!
  let embedDom : RectDom 2 m p → RectDom p m n := fun z =>
    (fun c j => z.2 j c,
     fun j i => if h : i.val < 2 then z.1 ⟨i.val, h⟩ j else false)
  have prog2_pull : Program r (rectInputs 2 m p) (rectOutputs 2 m p) := by
    have hpPull := programPull progTr2 embedDom (C := rectInputs 2 m p) (by
      rintro f (⟨c, j, rfl⟩ | ⟨j, i, rfl⟩)
      · exact .base _ (Or.inr ⟨j, c, rfl⟩)
      · by_cases hi : i.val < 2
        · refine .base _ (Or.inl ⟨⟨i.val, hi⟩, j, funext fun z => by simp [pull, embedDom, hi]⟩)
        · have hz : pull embedDom (fun z : RectDom p m n => z.2 j i) = fun _ => false :=
            funext fun z => by simp [pull, embedDom, hi]
          rw [hz]; exact .konst false)
    apply decode hpPull
    rintro _ ⟨i, c, rfl⟩
    let E : Mat n p := fun r' c' => decide (r'.val = i.val) && decide (c' = c)
    have hE_mem : top2.mem (flatMat E) := by
      intro r' hr' c'
      rw [unflatMat_flatMat]; dsimp only [E]
      have hne : r'.val ≠ i.val := by omega
      simp [hne]
    have heq : pull embedDom (qVec (matTransposeVec (flatMat E))) = matProdEntry i c := by
      funext z
      simp only [pull, qVec, qMat, matTransposeVec, unflatMat_flatMat, matProdEntry, embedDom, E]
      rw [xorFin_single c]
      · rw [xorFin_single ⟨i.val, by omega⟩]
        · simp only [decide_true, Bool.and_true, Bool.true_and, i.isLt, ↓reduceDIte]
          exact xorFin_congr fun j => Bool.and_comm _ _
        · intro r' hr'
          have hne : r'.val ≠ i.val := fun h => hr' (Fin.ext h)
          simp [hne]
      · intro c' hc'
        rw [xorFin_congr (g := fun _ => false) (fun r' => by simp [hc']), xorFin_zero]
    rw [← heq]
    exact .base _ ⟨qVec (matTransposeVec (flatMat E)), ⟨_, ⟨flatMat E, hE_mem, rfl⟩, rfl⟩, rfl⟩
  have h2p := two_by_p_matrix_lower hm hp prog2_pull
  have hmul : m * (rrank (transposeSubspace (fullSpace (n * p))) - rrank (transposeSubspace top2)) + (p + 1) * m ≥
      (n + p - 1) * m := by
    rw [hrrFull]
    have h1 : (n - rrank (transposeSubspace top2)) + (p + 1) ≥ n + p - 1 := by omega
    calc m * (n - rrank (transposeSubspace top2)) + (p + 1) * m
        = (n - rrank (transposeSubspace top2)) * m + (p + 1) * m := by rw [Nat.mul_comm]
      _ = (n - rrank (transposeSubspace top2) + (p + 1)) * m := (Nat.add_mul _ _ _).symm
      _ ≥ (n + p - 1) * m := Nat.mul_le_mul_right m h1
  omega

/-- **General Rectangular Lower Bound (Left-Asymmetric Form):**
    For all `n ≥ 1`, `m ≥ 1`, `p ≥ 2`:
      `(n + p - 1) * m + (n - 1) ≤ MC_∧(⟨n, m, p⟩)`. -/
theorem general_rect_matrix_lower_left {n m p k : Nat} (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : 2 ≤ p)
    (prog : Program k (rectInputs n m p) (rectOutputs n m p)) :
    (n + p - 1) * m + (n - 1) ≤ k := by
  have h := general_rect_matrix_lower_right hp hm hn (rectOutputs_transpose prog)
  have heq : (p + n - 1) * m = (n + p - 1) * m := by congr 1; omega
  omega

/-- **General Rectangular Matrix Multiplication Lower Bound (`⟨n, m, p⟩`):**
    For EVERY `n ≥ 2`, `m ≥ 1`, `p ≥ 2`, every unrestricted Boolean XOR–AND circuit
    computing binary `(n × m) · (m × p)` matrix multiplication requires at least
      `(n + p - 1) * m + max n p - 1` AND gates! -/
theorem general_rect_matrix_lower {n m p k : Nat} (hn : 2 ≤ n) (hm : 1 ≤ m) (hp : 2 ≤ p)
    (prog : Program k (rectInputs n m p) (rectOutputs n m p)) :
    (n + p - 1) * m + max n p - 1 ≤ k := by
  have hR := general_rect_matrix_lower_right hn hm (by omega) prog
  have hL := general_rect_matrix_lower_left (by omega) hm hp prog
  omega

/-! ### 9. Canonical `GeneralSharingUpper` Interface Bridge & Headline Theorems -/

private theorem xorList_finRange_eq_xorFin (m : Nat) :
    ∀ {X : Type} (f : Fin m → Bool) (z : X)
      (g : Fin m → Signal X), (∀ j, g j z = f j) →
      xorList ((List.finRange m).map g) z = xorFin m f := by
  induction m with
  | zero => intro _ _ _ _ _; rfl
  | succ m ih =>
    intro X f z g hg
    rw [List.finRange_succ, List.map_cons, List.map_map]
    change xor (g ⟨0, Nat.zero_lt_succ m⟩ z)
      (xorList ((List.finRange m).map (g ∘ Fin.succ)) z) =
      xor (f ⟨0, Nat.zero_lt_succ m⟩) (xorFin m (fun i => f i.succ))
    rw [hg ⟨0, Nat.zero_lt_succ m⟩, ih (fun i => f i.succ) z (g ∘ Fin.succ) (fun i => hg i.succ)]

theorem rectOutputsN_eq_rectOutputs (n c : Nat) :
    rectOutputsN n c = rectOutputs n n c := by
  funext f
  apply propext
  constructor <;> (rintro ⟨i, j, rfl⟩; refine ⟨i, j, funext fun z => ?_⟩)
  · exact xorList_finRange_eq_xorFin n _ z (fun k => mul (fun z => z.1 i k) (fun z => z.2 k j)) (fun _ => rfl)
  · exact (xorList_finRange_eq_xorFin n _ z (fun k => mul (fun z => z.1 i k) (fun z => z.2 k j)) (fun _ => rfl)).symm

/-- **General Rectangular `⟨n, n, c⟩` Lower Bound (Canonical Interface):**
    For all `n ≥ 2` and `c ≥ 1`,
      `(n + c - 1) * n + (c - 1) ≤ MC_∧(⟨n, n, c⟩)`. -/
theorem general_rect_n_c_lower {n c k : Nat} (hn : 2 ≤ n) (hc : 1 ≤ c)
    (prog : Program k (rectInputsN n c) (rectOutputsN n c)) :
    (n + c - 1) * n + (c - 1) ≤ k := by
  rw [rectOutputsN_eq_rectOutputs] at prog
  exact general_rect_matrix_lower_right hn (by omega) hc prog

/-- **General Rectangular `⟨n, n, c⟩` Symmetric Lower Bound (Canonical Interface):**
    For all `n ≥ 2` and `c ≥ 2`,
      `(n + c - 1) * n + max n c - 1 ≤ MC_∧(⟨n, n, c⟩)`. -/
theorem general_rect_n_c_lower_max {n c k : Nat} (hn : 2 ≤ n) (hc : 2 ≤ c)
    (prog : Program k (rectInputsN n c) (rectOutputsN n c)) :
    (n + c - 1) * n + max n c - 1 ≤ k := by
  rw [rectOutputsN_eq_rectOutputs] at prog
  exact general_rect_matrix_lower hn (by omega) hc prog

/-- **Unrestricted Boolean Alder–Strassen Theorem (`general_n_matrix_lower`):**
    For EVERY `n ≥ 1`, every unrestricted Boolean XOR–AND circuit (arbitrary depth,
    arbitrary fan-out, arbitrary nonlinear feedback) computing binary `n × n` matrix
    multiplication over `F_2` requires at least **`2 * n^2 - 1` AND gates**. -/
theorem general_n_matrix_lower {n k : Nat} (hn : 1 ≤ n)
    (prog : Program k (rectInputsN n n) (rectOutputsN n n)) :
    2 * n * n - 1 ≤ k := by
  by_cases h2 : 2 ≤ n
  · have h := general_rect_n_c_lower h2 hn prog
    have heq : (n + n - 1) * n + (n - 1) = 2 * n * n - 1 := by
      have h1 : (n + n - 1) * n + n = (n + n) * n := by
        have : n + n - 1 + 1 = n + n := by omega
        rw [← Nat.add_one_mul, this]
      have h2' : (n + n) * n = 2 * n * n := by
        rw [Nat.two_mul, Nat.add_mul]
      omega
    omega
  · have h1 : n = 1 := by omega
    subst h1
    rw [rectOutputsN_eq_rectOutputs] at prog
    have h := rect_one_row_lower prog
    omega

/-- **General `n × n` Two-Sided Unconditional Bounds (`general_n_matrix_bounds`):**
    For EVERY `n ≥ 1`:
      `2 * n^2 - 1 ≤ MC_∧(⟨n, n, n⟩) ≤ n(n - 1)/2 + n · n(n + 1)/2`. -/
theorem general_n_matrix_bounds (n : Nat) (hn : 1 ≤ n) :
    Program (n * (n - 1) / 2 + n * (n * (n + 1) / 2)) (rectInputsN n n) (rectOutputsN n n) ∧
    ∀ k, Program k (rectInputsN n n) (rectOutputsN n n) → 2 * n * n - 1 ≤ k :=
  ⟨general_rect_upper n n, fun _ p => general_n_matrix_lower hn p⟩

/-- **Exact Unrestricted Multiplicative Complexity of `⟨2, 2, c⟩` for EVERY `c ≥ 1`:**
    Matching `GeneralSharingUpper.general_rect_upper 2 c` to the exact single AND gate:
      `MC_∧(⟨2, 2, c⟩) = 3 * c + 1` for all `c ≥ 1`! -/
theorem two_by_two_by_c_exact (c : Nat) (hc : 1 ≤ c) :
    Program (3 * c + 1) (rectInputsN 2 c) (rectOutputsN 2 c) ∧
    ∀ k, Program k (rectInputsN 2 c) (rectOutputsN 2 c) → 3 * c + 1 ≤ k := by
  constructor
  · have hu := general_rect_upper 2 c
    have heq : 2 * (2 - 1) / 2 + c * (2 * (2 + 1) / 2) = 3 * c + 1 := by omega
    rwa [heq] at hu
  · intro k p
    have hl := general_rect_n_c_lower (n := 2) (c := c) (by omega) hc p
    omega

/-- **Unconditional 31-AND Lower Bound & Two-Sided Bounds for Binary `4 × 4` Matrix Multiplication:**
    `31 ≤ MC_∧(⟨4, 4, 4⟩) ≤ 46`. -/
theorem four_by_four_lower_31 {k : Nat}
    (prog : Program k (rectInputsN 4 4) (rectOutputsN 4 4)) : 31 ≤ k :=
  general_n_matrix_lower (n := 4) (by omega) prog

theorem four_by_four_bounds :
    Program 46 (rectInputsN 4 4) (rectOutputsN 4 4) ∧
    ∀ k, Program k (rectInputsN 4 4) (rectOutputsN 4 4) → 31 ≤ k :=
  ⟨four_by_four_upper_46, fun _ p => four_by_four_lower_31 p⟩

/-- **Unconditional 49-AND Lower Bound for Binary `5 × 5` Matrix Multiplication.** -/
theorem five_by_five_lower_49 {k : Nat}
    (prog : Program k (rectInputsN 5 5) (rectOutputsN 5 5)) : 49 ≤ k :=
  general_n_matrix_lower (n := 5) (by omega) prog

#print axioms quotient_rrank_elim
#print axioms rrank_lower
#print axioms nilpotent_pair_lower_3m
#print axioms two_by_p_subspace_elim_lower
#print axioms two_by_p_subspace_lower
#print axioms two_by_p_matrix_lower
#print axioms rect_one_row_lower
#print axioms rect_one_col_lower
#print axioms general_rect_matrix_lower
#print axioms general_rect_n_c_lower
#print axioms general_rect_n_c_lower_max
#print axioms general_n_matrix_lower
#print axioms general_n_matrix_bounds
#print axioms two_by_two_by_c_exact
#print axioms four_by_four_lower_31
#print axioms four_by_four_bounds
#print axioms five_by_five_lower_49

end BeyondStrassen.GeneralNMatrixLower
