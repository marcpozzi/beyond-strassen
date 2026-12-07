import Restriction
import OptimalQuadraticPairLower
import ThreeByThreeLowerModel

/-! # General `r + d` Unrestricted Lower Bound for `d`-Dimensional Nonsingular Quadratic Spaces

    100% pure-kernel Lean 4.36.0 theory (zero `sorry`, zero `native_decide`, zero Mathlib,
    standard axioms `[propext, Classical.choice, Quot.sound]` only):

    1. **Scalar Nondegenerate Lower Bound (`nondegenerate_lower_r`):**
       Every nondegenerate quadratic form on `Vec (2 * r)` (`r ≥ 1`) requires at least `r` AND gates
       in the unrestricted Boolean XOR–AND model.
    2. **General Pair Lower Bound at `r ≥ 1` (`nonsingular_pair_lower_r_plus_1`):**
       Every nonsingular quadratic pair `(f, g)` on `Vec (2 * r)` (`r ≥ 1`) requires at least
       `r + 1` AND gates (tight at `r = 2`, where `GF(2^2)` multiplication takes 3 AND gates).
    3. **Main Theorem (`nonsingular_space_lower_r_plus_d`):**
       For ALL `r ≥ 3`, ALL `d ≥ 2`, and ANY family `fs : Fin d → Vec (2 * r) → Bool` of
       quadratic forms whose every nonzero `F_2`-linear combination is `Nondegenerate`,
       every unrestricted Boolean XOR–AND circuit computing all `fs i` requires at least
       **`r + d` AND gates**:
         `Program k (vecInputs (2 * r)) (fun h => ∃ i : Fin d, h = fs i) → r + d ≤ k`.
    4. **Direct `3 × 3` Matrix-Product Corollary (`space_95_161_267_lower12`):**
       The 3-dimensional invertible matrix-product space `D = [95, 161, 267]` on `BitVec 18`
       (`r = 9, d = 3`) unconditionally requires at least `12` AND gates without any orbit search
       or certificate replay. -/
namespace BeyondStrassen.NonsingularSpaceLower

open Restriction
open OptimalQuadraticPairLower

/-! ### 1. Index-Skipping and `xorFin` Algebraic Helpers -/

/-- Skip index `i0` inside `Fin (d + 1)`, injecting `Fin d` onto `{j : Fin (d + 1) | j ≠ i0}`. -/
def skipIdx {d : Nat} (i0 : Fin (d + 1)) (i : Fin d) : Fin (d + 1) :=
  if i.val < i0.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipIdx_ne {d : Nat} (i0 : Fin (d + 1)) (i : Fin d) : skipIdx i0 i ≠ i0 := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only [skipIdx] at hv
  split at hv <;> (dsimp only at hv; omega)

theorem skipIdx_inj {d : Nat} (i0 : Fin (d + 1)) {i j : Fin d}
    (h : skipIdx i0 i = skipIdx i0 j) : i = j := by
  have hv := congrArg Fin.val h
  dsimp only [skipIdx] at hv
  ext
  split at hv <;> split at hv <;> (dsimp only at hv; omega)

/-- Inverse of `skipIdx i0` on `{j : Fin (d + 1) | j ≠ i0}`. -/
def unskipIdx {d : Nat} (i0 j : Fin (d + 1)) (hne : j ≠ i0) : Fin d :=
  if h : j.val < i0.val then ⟨j.val, by omega⟩
  else ⟨j.val - 1, by
    have hneVal : j.val ≠ i0.val := fun hv => hne (Fin.ext hv)
    omega⟩

theorem unskipIdx_skipIdx {d : Nat} (i0 : Fin (d + 1)) (i : Fin d) :
    unskipIdx i0 (skipIdx i0 i) (skipIdx_ne i0 i) = i := by
  ext
  dsimp only [unskipIdx, skipIdx]
  split
  · simp
  · rename_i hge
    have hnot : ¬ (i.val + 1 < i0.val) := by omega
    simp [hnot]

theorem skipIdx_zero {d : Nat} (i : Fin d) :
    skipIdx ⟨0, Nat.zero_lt_succ d⟩ i = i.succ := by
  ext
  simp [skipIdx]

theorem skipIdx_succ_zero {d : Nat} (j : Fin (d + 1)) :
    skipIdx j.succ ⟨0, Nat.zero_lt_succ d⟩ = ⟨0, Nat.zero_lt_succ (d + 1)⟩ := by
  ext
  simp [skipIdx]

theorem skipIdx_succ_succ {d : Nat} (j : Fin (d + 1)) (i : Fin d) :
    skipIdx j.succ i.succ = (skipIdx j i).succ := by
  ext
  simp only [skipIdx, Fin.val_succ]
  split
  · rename_i h1
    have h2 : i.val < j.val := by omega
    simp [h2]
  · rename_i h1
    have h2 : ¬ (i.val < j.val) := by omega
    simp [h2]

/-- Factor out term `i0` from an `xorFin (d + 1)` sum. -/
theorem xorFin_skipIdx (d : Nat) (i0 : Fin (d + 1)) (F : Fin (d + 1) → Bool) :
    xorFin (d + 1) F = xor (F i0) (xorFin d (fun i => F (skipIdx i0 i))) := by
  induction d with
  | zero =>
    have hi0 : i0 = ⟨0, by omega⟩ := by ext; omega
    subst hi0
    simp [xorFin]
  | succ d ih =>
    refine Fin.cases ?_ ?_ i0
    · change xor (F ⟨0, Nat.zero_lt_succ (d + 1)⟩) (xorFin (d + 1) (fun i => F i.succ)) =
        xor (F ⟨0, Nat.zero_lt_succ (d + 1)⟩) (xorFin (d + 1) (fun i => F (skipIdx ⟨0, Nat.zero_lt_succ (d + 1)⟩ i)))
      exact congrArg (xor _) (xorFin_congr fun i => by rw [skipIdx_zero])
    · intro j
      change xor (F ⟨0, Nat.zero_lt_succ (d + 1)⟩) (xorFin (d + 1) (fun i => F i.succ)) =
        xor (F j.succ) (xor (F (skipIdx j.succ ⟨0, Nat.zero_lt_succ d⟩))
          (xorFin d (fun i => F (skipIdx j.succ i.succ))))
      rw [ih j (fun i => F i.succ), skipIdx_succ_zero]
      have htail : xorFin d (fun i => F (skipIdx j i).succ) =
          xorFin d (fun i => F (skipIdx j.succ i.succ)) :=
        xorFin_congr fun i => by rw [skipIdx_succ_succ]
      rw [htail]
      generalize F ⟨0, Nat.zero_lt_succ (d + 1)⟩ = a
      generalize F j.succ = b
      generalize xorFin d (fun i => F (skipIdx j.succ i.succ)) = c
      cases a <;> cases b <;> cases c <;> rfl

theorem xorFin_and_right (n : Nat) (f : Fin n → Bool) (b : Bool) :
    xorFin n (fun i => f i && b) = (xorFin n f && b) := by
  rw [xorFin_congr fun i => Bool.and_comm (f i) b, xorFin_and_left, Bool.and_comm]

theorem exists_true_of_ne_vzero {m : Nat} {v : Vec m} (hv : v ≠ vzero) :
    ∃ i : Fin m, v i = true := by
  by_cases hall : allFin m (fun i => !v i) = true
  · exfalso
    apply hv
    funext i
    have hi := allFin_true_iff.mp hall i
    simpa [vzero] using hi
  · have haux : ∀ (n : Nat) (P : Fin n → Bool),
        allFin n (fun i => !P i) = false → ∃ i : Fin n, P i = true := by
      intro n
      induction n with
      | zero => intro P hp; simp [allFin] at hp
      | succ n ih =>
        intro P hp
        simp only [allFin] at hp
        cases h0 : P ⟨0, Nat.zero_lt_succ n⟩
        · simp only [h0, Bool.not_false, Bool.true_and] at hp
          obtain ⟨j, hj⟩ := ih (fun i => P i.succ) hp
          exact ⟨j.succ, hj⟩
        · exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
    exact haux m v (Bool.eq_false_iff.mpr hall)

/-! ### 2. Padding Circuits and Low-`r` Base Bounds (`r ≥ 1`) -/

/-- Any `k`-gate circuit can be padded to `k + d` gates by appending dummy `false && false` gates. -/
theorem program_pad {X : Type} {k : Nat} (d : Nat) {B T : Family X}
    (p : Program k B T) : Program (k + d) B T := by
  induction d with
  | zero => exact p
  | succ d ih =>
    have hstep : ∀ {n : Nat} {B0 T0 : Family X}, Program n B0 T0 → Program (n + 1) B0 T0 := by
      intro n B0 T0 prog
      refine .gate (.konst false) (.konst false) ?_
      exact programPull prog id (fun f hf => .base f (Or.inl hf)) |> fun hp =>
        decode hp (fun f hf => .base f ⟨f, hf, rfl⟩)
    exact hstep ih

/-- Extract all `k` gates of a `Program k (vecInputs m) T` into explicit triangular-feedback form. -/
theorem extract_all_gates {m k : Nat} {T : Family (Vec m)}
    (p : Program k (vecInputs m) T) :
    ∃ (gs : Fin k → Signal (Vec m))
      (cL cR : Fin k → Bool)
      (aL aR : Fin k → Vec m)
      (α β : Fin k → Fin k → Bool),
      (∀ i j : Fin k, i.val ≤ j.val → α i j = false ∧ β i j = false) ∧
      (∀ i : Fin k,
        gs i = mul
          (fun x => xor (cL i) (xor (vdot (aL i) x) (xorFin k (fun j => α i j && gs j x))))
          (fun x => xor (cR i) (xor (vdot (aR i) x) (xorFin k (fun j => β i j && gs j x))))) ∧
      (∀ f, T f → Aff (addWires (vecInputs m) gs) f) := by
  have hgen : ∀ (rem d n : Nat) (_hn : d + rem = n) (gs0 : Fin d → Signal (Vec m))
      (cL0 cR0 : Fin d → Bool) (aL0 aR0 : Fin d → Vec m) (α0 β0 : Fin d → Fin d → Bool),
      (∀ i j : Fin d, i.val ≤ j.val → α0 i j = false ∧ β0 i j = false) →
      (∀ i : Fin d,
        gs0 i = mul
          (fun x => xor (cL0 i) (xor (vdot (aL0 i) x) (xorFin d (fun j => α0 i j && gs0 j x))))
          (fun x => xor (cR0 i) (xor (vdot (aR0 i) x) (xorFin d (fun j => β0 i j && gs0 j x))))) →
      Program rem (addWires (vecInputs m) gs0) T →
      ∃ (gs : Fin n → Signal (Vec m))
        (cL cR : Fin n → Bool) (aL aR : Fin n → Vec m) (α β : Fin n → Fin n → Bool),
        (∀ i j : Fin n, i.val ≤ j.val → α i j = false ∧ β i j = false) ∧
        (∀ i : Fin n,
          gs i = mul
            (fun x => xor (cL i) (xor (vdot (aL i) x) (xorFin n (fun j => α i j && gs j x))))
            (fun x => xor (cR i) (xor (vdot (aR i) x) (xorFin n (fun j => β i j && gs j x))))) ∧
        (∀ f, T f → Aff (addWires (vecInputs m) gs) f) := by
    intro rem
    induction rem with
    | zero =>
      intro d n hn gs0 cL0 cR0 aL0 aR0 α0 β0 htri0 hg0 prog
      have hdn : d = n := by omega
      subst hdn
      cases prog with
      | done dec => exact ⟨gs0, cL0, cR0, aL0, aR0, α0, β0, htri0, hg0, dec⟩
    | succ rem ih =>
      intro d n hn gs0 cL0 cR0 aL0 aR0 α0 β0 htri0 hg0 prog
      cases prog with
      | @gate _ _ _ L R hL hR tail =>
        obtain ⟨cl, al, γl, rfl⟩ := aff_addWires_decomp hL
        obtain ⟨cr, ar, γr, rfl⟩ := aff_addWires_decomp hR
        let gNew : Signal (Vec m) := mul
          (fun x => xor cl (xor (vdot al x) (xorFin d (fun j => γl j && gs0 j x))))
          (fun x => xor cr (xor (vdot ar x) (xorFin d (fun j => γr j && gs0 j x))))
        let gs1 : Fin (d + 1) → Signal (Vec m) := fun i =>
          if h : i.val < d then gs0 ⟨i.val, h⟩ else gNew
        let cL1 : Fin (d + 1) → Bool := fun i => if h : i.val < d then cL0 ⟨i.val, h⟩ else cl
        let cR1 : Fin (d + 1) → Bool := fun i => if h : i.val < d then cR0 ⟨i.val, h⟩ else cr
        let aL1 : Fin (d + 1) → Vec m := fun i => if h : i.val < d then aL0 ⟨i.val, h⟩ else al
        let aR1 : Fin (d + 1) → Vec m := fun i => if h : i.val < d then aR0 ⟨i.val, h⟩ else ar
        let α1 : Fin (d + 1) → Fin (d + 1) → Bool := fun i j =>
          if hj : j.val < d then
            if hi : i.val < d then α0 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else γl ⟨j.val, hj⟩
          else false
        let β1 : Fin (d + 1) → Fin (d + 1) → Bool := fun i j =>
          if hj : j.val < d then
            if hi : i.val < d then β0 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else γr ⟨j.val, hj⟩
          else false
        have htri1 : ∀ i j : Fin (d + 1), i.val ≤ j.val → α1 i j = false ∧ β1 i j = false := by
          intro i j hij
          by_cases hj : j.val < d
          · have hi : i.val < d := Nat.lt_of_le_of_lt hij hj
            simpa [α1, β1, hj, hi] using htri0 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
          · simp [α1, β1, hj]
        have hxor_ext : ∀ (f : Fin (d + 1) → Bool), f ⟨d, Nat.lt_succ_self d⟩ = false →
            xorFin (d + 1) f = xorFin d (fun j => f j.castSucc) := by
          intro f hf
          rw [xorFin_last d f, hf, Bool.xor_false]
        have hg1 : ∀ i : Fin (d + 1),
            gs1 i = mul
              (fun x => xor (cL1 i) (xor (vdot (aL1 i) x) (xorFin (d + 1) (fun j => α1 i j && gs1 j x))))
              (fun x => xor (cR1 i) (xor (vdot (aR1 i) x) (xorFin (d + 1) (fun j => β1 i j && gs1 j x)))) := by
          intro i
          by_cases hi : i.val < d
          · have h1 := hg0 ⟨i.val, hi⟩
            simp only [gs1, cL1, cR1, aL1, aR1, hi, ↓reduceDIte]
            rw [h1]; congr 1 <;> funext x
            · congr 2; rw [hxor_ext _ (by simp [α1])]
              exact (xorFin_congr fun j => by simp [α1, hi]).symm
            · congr 2; rw [hxor_ext _ (by simp [β1])]
              exact (xorFin_congr fun j => by simp [β1, hi]).symm
          · simp only [gs1, cL1, cR1, aL1, aR1, hi, ↓reduceDIte, gNew]
            congr 1 <;> funext x
            · congr 2; rw [hxor_ext _ (by simp [α1])]
              exact (xorFin_congr fun j => by simp [α1, hi]).symm
            · congr 2; rw [hxor_ext _ (by simp [β1])]
              exact (xorFin_congr fun j => by simp [β1, hi]).symm
        have hfam : addWires (vecInputs m) gs1 = addWire (addWires (vecInputs m) gs0) gNew := by
          have hcast : (fun i : Fin d => gs1 i.castSucc) = gs0 := funext fun i => by simp [gs1, i.isLt]
          have hlast : gs1 ⟨d, Nat.lt_succ_self d⟩ = gNew := by simp [gs1]
          change addWire (addWires (vecInputs m) (fun i : Fin d => gs1 i.castSucc))
            (gs1 ⟨d, Nat.lt_succ_self d⟩) = _
          rw [hcast, hlast]
        rw [← hfam] at tail
        exact ih (d + 1) n (by omega) gs1 cL1 cR1 aL1 aR1 α1 β1 htri1 hg1 tail
  exact hgen k 0 k (by omega) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) p

/-- A nondegenerate quadratic form on `Vec (2 * r)` (`r ≥ 1`) cannot be computed in fewer than `r` AND gates. -/
theorem nondegenerate_lower_r {r k : Nat} (hr : 1 ≤ r)
    {f : Vec (2 * r) → Bool} (hf : IsQuadratic f) (hnd : Nondegenerate f)
    (p : Program k (vecInputs (2 * r)) (fun h => h = f)) : r ≤ k := by
  cases r with
  | zero => omega
  | succ m =>
    by_cases hlt : k < m + 1
    · exfalso
      have hrem : Program m (vecInputs (2 * (m + 1))) (fun h => h = f) := by
        have hpad := program_pad (m - k) p
        have heq : k + (m - k) = m := by omega
        rwa [heq] at hpad
      obtain ⟨gs, cL, cR, aL, aR, α, β, htri, hgi, hdec⟩ := extract_all_gates hrem
      -- Append one dummy `false && false` gate at index `m`
      let gs' : Fin (m + 1) → Signal (Vec (2 * (m + 1))) := fun i =>
        if h : i.val < m then gs ⟨i.val, h⟩ else mul (fun _ => false) (fun _ => false)
      let cL' : Fin (m + 1) → Bool := fun i => if h : i.val < m then cL ⟨i.val, h⟩ else false
      let cR' : Fin (m + 1) → Bool := fun i => if h : i.val < m then cR ⟨i.val, h⟩ else false
      let aL' : Fin (m + 1) → Vec (2 * (m + 1)) := fun i => if h : i.val < m then aL ⟨i.val, h⟩ else vzero
      let aR' : Fin (m + 1) → Vec (2 * (m + 1)) := fun i => if h : i.val < m then aR ⟨i.val, h⟩ else vzero
      let α' : Fin (m + 1) → Fin (m + 1) → Bool := fun i j =>
        if hi : i.val < m then
          if hj : j.val < m then α ⟨i.val, hi⟩ ⟨j.val, hj⟩ else false
        else false
      let β' : Fin (m + 1) → Fin (m + 1) → Bool := fun i j =>
        if hi : i.val < m then
          if hj : j.val < m then β ⟨i.val, hi⟩ ⟨j.val, hj⟩ else false
        else false
      have htri' : ∀ i j : Fin (m + 1), i.val ≤ j.val → α' i j = false ∧ β' i j = false := by
        intro i j hij
        by_cases hi : i.val < m
        · by_cases hj : j.val < m
          · simpa [α', β', hi, hj] using htri ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
          · simp [α', β', hi, hj]
        · simp [α', β', hi]
      have hgi' : ∀ i : Fin (m + 1),
          gs' i = mul
            (fun x => xor (cL' i) (xor (vdot (aL' i) x) (xorFin (m + 1) (fun j => α' i j && gs' j x))))
            (fun x => xor (cR' i) (xor (vdot (aR' i) x) (xorFin (m + 1) (fun j => β' i j && gs' j x)))) := by
        intro i
        by_cases hi : i.val < m
        · simp only [gs', cL', cR', aL', aR', hi, ↓reduceDIte]
          rw [hgi ⟨i.val, hi⟩]
          congr 1 <;> funext x
          · congr 2
            rw [xorFin_last m]
            simp only [α', hi, Nat.lt_irrefl, ↓reduceDIte, Bool.false_and, Bool.xor_false]
            exact (xorFin_congr fun j => by simp [j.isLt]).symm
          · congr 2
            rw [xorFin_last m]
            simp only [β', hi, Nat.lt_irrefl, ↓reduceDIte, Bool.false_and, Bool.xor_false]
            exact (xorFin_congr fun j => by simp [j.isLt]).symm
        · simp only [gs', cL', cR', aL', aR', hi, ↓reduceDIte]
          congr 1 <;> funext x <;>
            simp [vdot_zero_left, α', β', hi, xorFin_zero]
      have haff_f : Aff (addWires (vecInputs (2 * (m + 1))) gs') f := by
        have hf0 := hdec f rfl
        have hfam : addWires (vecInputs (2 * (m + 1))) gs' =
            addWire (addWires (vecInputs (2 * (m + 1))) gs) (gs' ⟨m, Nat.lt_succ_self m⟩) := by
          change addWire (addWires (vecInputs (2 * (m + 1))) (fun i : Fin m => gs' i.castSucc)) _ = _
          have hcast : (fun i : Fin m => gs' i.castSucc) = gs := funext fun i => by
            simp [gs', i.isLt]
          rw [hcast]
        rw [hfam]
        exact weaken hf0
      obtain ⟨M, A, _, _, hMspec, hMA, _, _, _, _⟩ :=
        optimal_scalar_saturation gs' cL' cR' aL' aR' α' β' htri' hgi' hf hnd haff_f
      let ilast : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      have haL_zero : aL' ilast = vzero := by simp [aL', ilast]
      let e : Vec (2 * (m + 1)) := vbasis ⟨2 * ilast.val, by omega⟩
      have h1 := (hMspec (A e) ilast).1
      rw [hMA e, haL_zero, vdot_zero_left] at h1
      simp [e, vbasis] at h1
    · omega

/-- For EVERY `r ≥ 1` (including `r = 2`), any nonsingular quadratic pair `(f, g)` on `Vec (2 * r)`
    requires at least `r + 1` AND gates. (At `r = 2`, this gives `3 ≤ MC(GF(2^2))`, matching
    Karatsuba's 3-AND upper bound!) -/
theorem nonsingular_pair_lower_r_plus_1 {r k : Nat} (hr : 1 ≤ r)
    {f g : Vec (2 * r) → Bool}
    (hf : IsQuadratic f)
    (hndf : Nondegenerate f) (hndg : Nondegenerate g) (hndfg : Nondegenerate (plus f g))
    (p : Program k (vecInputs (2 * r)) (fun h => h = f ∨ h = g)) :
    r + 1 ≤ k := by
  by_cases hle : k ≤ r
  · exfalso
    have hp_r : Program r (vecInputs (2 * r)) (fun h => h = f ∨ h = g) := by
      have hpad := program_pad (r - k) p
      have heq : k + (r - k) = r := by omega
      rwa [heq] at hpad
    obtain ⟨gs, cL, cR, aL, aR, α, β, htri, hgi, hdec⟩ := extract_all_gates hp_r
    obtain ⟨M, A, c0, a0, hMspec, hMA, _, _, hgs_raw, hf_eq⟩ :=
      optimal_scalar_saturation gs cL cR aL aR α β htri hgi hf hndf (hdec f (Or.inl rfl))
    obtain ⟨c1, a1, γ, hg_eq⟩ := aff_addWires_decomp (hdec g (Or.inr rfl))
    have hpolar_g : ∀ u v : Vec (2 * r),
        polar g u v = xorFin r (fun i => γ i &&
          xor (vdot (aL i) u && vdot (aR i) v) (vdot (aL i) v && vdot (aR i) u)) := by
      intro u v
      rw [hg_eq]
      have h1 : (fun x => xor c1 (xor (vdot a1 x) (xorFin r (fun i => γ i && gs i x)))) =
          plus (fun x => xor c1 (vdot a1 x)) (fun x => xorFin r (fun i => γ i && gs i x)) := by
        funext x; simp only [plus]
        generalize vdot a1 x = d; generalize xorFin r (fun i => γ i && gs i x) = s
        cases c1 <;> cases d <;> cases s <;> rfl
      rw [h1, polar_plus, polar_affine, Bool.false_xor, polar_xorFin]
      refine xorFin_congr fun i => ?_
      cases γ i
      · simp [polar]
      · simp only [Bool.true_and, hgs_raw i]
        exact polar_mul_affine (cL i) (cR i) (aL i) (aR i) u v
    by_cases hall : ∀ i : Fin r, γ i = true
    · -- Then `plus f g` has identically zero polar form, contradicting `hndfg`!
      have hpolar_fg : ∀ u v : Vec (2 * r), polar (plus f g) u v = false := by
        intro u v
        rw [polar_plus, hpolar_g u v]
        have hpolar_f : polar f u v = xorFin r (fun i =>
            xor (vdot (aL i) u && vdot (aR i) v) (vdot (aL i) v && vdot (aR i) u)) := by
          rw [hf_eq]
          have h1 : (fun x => xor c0 (xor (vdot a0 x) (xorFin r (fun i => gs i x)))) =
              plus (fun x => xor c0 (vdot a0 x)) (fun x => xorFin r (fun i => gs i x)) := by
            funext x; simp only [plus]
            generalize vdot a0 x = d; generalize xorFin r (fun i => gs i x) = s
            cases c0 <;> cases d <;> cases s <;> rfl
          rw [h1, polar_plus, polar_affine, Bool.false_xor, polar_xorFin]
          refine xorFin_congr fun i => ?_
          rw [hgs_raw i]
          exact polar_mul_affine (cL i) (cR i) (aL i) (aR i) u v
        have hsame : xorFin r (fun i => γ i &&
            xor (vdot (aL i) u && vdot (aR i) v) (vdot (aL i) v && vdot (aR i) u)) = polar f u v := by
          rw [hpolar_f]
          exact xorFin_congr fun i => by simp [hall i]
        rw [hsame]
        exact Bool.xor_self _
      have hv_nz : (vbasis ⟨0, by omega⟩ : Vec (2 * r)) ≠ vzero := by
        intro heq
        have := congrFun heq ⟨0, by omega⟩
        simp [vbasis, vzero] at this
      obtain ⟨u, hu⟩ := hndfg (vbasis ⟨0, by omega⟩) hv_nz
      rw [hpolar_fg u _] at hu
      cases hu
    · -- Some `γ i0 = false`: then `v = A (vbasis (2 * i0))` is nonzero and in `ker(polar g)`!
      have hex_false : ∃ i0 : Fin r, γ i0 = false := by
        by_cases h : allFin r γ = true
        · exfalso; exact hall (allFin_true_iff.mp h)
        · obtain ⟨i0, hi0⟩ := exists_true_of_ne_vzero (v := fun i => !γ i) (by
            intro heq; apply h; apply allFin_true_iff.mpr; intro i
            have hi := congrFun heq i
            cases hgi : γ i <;> simp [hgi, vzero] at hi ⊢)
          exact ⟨i0, by simpa using hi0⟩
      obtain ⟨i0, hi0⟩ := hex_false
      let v : Vec (2 * r) := A (vbasis ⟨2 * i0.val, by omega⟩)
      have hv_nz : v ≠ vzero := by
        intro heq
        have hM := (hMspec v i0).1
        rw [hMA, heq, vdot_zero_right] at hM
        simp [vbasis] at hM
      obtain ⟨u, hu⟩ := hndg v hv_nz
      rw [hpolar_g u v] at hu
      have hzero : xorFin r (fun i => γ i &&
          xor (vdot (aL i) u && vdot (aR i) v) (vdot (aL i) v && vdot (aR i) u)) = false := by
        rw [xorFin_congr fun i => ?_]
        · exact xorFin_zero r
        · have hL := (hMspec v i).1
          have hR := (hMspec v i).2
          rw [hMA] at hL hR
          have hR0 : vdot (aR i) v = false := by
            rw [← hR]; simp only [vbasis]
            have hne : (⟨2 * i0.val, by omega⟩ : Fin (2 * r)) ≠ ⟨2 * i.val + 1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            simp [hne]
          by_cases hii : i = i0
          · subst hii; simp [hi0]
          · have hL0 : vdot (aL i) v = false := by
              rw [← hL]; simp only [vbasis]
              have hne : (⟨2 * i0.val, by omega⟩ : Fin (2 * r)) ≠ ⟨2 * i.val, by omega⟩ := by
                intro h; apply hii; ext; have := congrArg Fin.val h; dsimp only at this; omega
              simp [hne]
            simp [hL0, hR0]
      rw [hzero] at hu
      cases hu
  · omega

/-! ### 3. Main Theorem: `r + d` Lower Bound for `d`-Dimensional Nonsingular Quadratic Spaces -/

/-- **Main Theorem (`nonsingular_space_lower_r_plus_d`):**
    For ALL `r ≥ 3`, ALL `d ≥ 2`, and ANY family `fs : Fin d → Vec (2 * r) → Bool` of
    quadratic forms such that EVERY nonzero linear combination is `Nondegenerate`,
    ANY unrestricted Boolean XOR–AND circuit computing all `fs i` requires at least
    **`r + d` AND gates**! -/
theorem nonsingular_space_lower_r_plus_d {r d k : Nat}
    (hr : 3 ≤ r) (hd : 2 ≤ d)
    (fs : Fin d → Vec (2 * r) → Bool)
    (hquad : ∀ i : Fin d, IsQuadratic (fs i))
    (hnd : ∀ c : Fin d → Bool, (∃ i : Fin d, c i = true) →
      Nondegenerate (fun x => xorFin d (fun i => c i && fs i x)))
    (p : Program k (vecInputs (2 * r)) (fun h => ∃ i : Fin d, h = fs i)) :
    r + d ≤ k := by
  -- Induct on `m = d - 2` (`d = m + 2`)
  have hgen : ∀ (m : Nat) {k : Nat} (fs : Fin (m + 2) → Vec (2 * r) → Bool),
      (∀ i : Fin (m + 2), IsQuadratic (fs i)) →
      (∀ c : Fin (m + 2) → Bool, (∃ i : Fin (m + 2), c i = true) →
        Nondegenerate (fun x => xorFin (m + 2) (fun i => c i && fs i x))) →
      Program k (vecInputs (2 * r)) (fun h => ∃ i : Fin (m + 2), h = fs i) →
      r + (m + 2) ≤ k := by
    intro m
    induction m with
    | zero =>
      intro k fs hq hnd0 prog
      let f0 : Vec (2 * r) → Bool := fs ⟨0, by omega⟩
      let f1 : Vec (2 * r) → Bool := fs ⟨1, by omega⟩
      have hnd_f0 : Nondegenerate f0 := by
        have h := hnd0 (fun i => decide (i.val = 0)) ⟨⟨0, by omega⟩, rfl⟩
        have heq : (fun x => xorFin 2 (fun i => decide (i.val = 0) && fs i x)) = f0 := by
          funext x; simp [xorFin, f0]
        rwa [heq] at h
      have hnd_f1 : Nondegenerate f1 := by
        have h := hnd0 (fun i => decide (i.val = 1)) ⟨⟨1, by omega⟩, rfl⟩
        have heq : (fun x => xorFin 2 (fun i => decide (i.val = 1) && fs i x)) = f1 := by
          funext x; simp [xorFin, f1]
        rwa [heq] at h
      have hnd_f01 : Nondegenerate (plus f0 f1) := by
        have h := hnd0 (fun _ => true) ⟨⟨0, by omega⟩, rfl⟩
        have heq : (fun x => xorFin 2 (fun i => true && fs i x)) = plus f0 f1 := by
          funext x; simp [xorFin, plus, f0, f1]
        rwa [heq] at h
      have p2 : Program k (vecInputs (2 * r)) (fun h => h = f0 ∨ h = f1) := by
        refine decode prog ?_
        rintro h (rfl | rfl)
        · exact .base _ ⟨⟨0, by omega⟩, rfl⟩
        · exact .base _ ⟨⟨1, by omega⟩, rfl⟩
      exact nonsingular_pair_lower_r_plus_2 hr (hq ⟨0, by omega⟩) (hq ⟨1, by omega⟩)
        hnd_f0 hnd_f1 hnd_f01 p2
    | succ m ih =>
      intro k fs hq hnd0 prog
      let d0 : Nat := m + 2
      -- Note `m + 1 + 2 = d0 + 1`
      cases k with
      | zero =>
        -- Drop the last form and apply IH to get `r + d0 ≤ 0`, impossible!
        let gs : Fin d0 → Vec (2 * r) → Bool := fun i => fs i.castSucc
        have hq_gs : ∀ i : Fin d0, IsQuadratic (gs i) := fun i => hq i.castSucc
        have hnd_gs : ∀ c : Fin d0 → Bool, (∃ i : Fin d0, c i = true) →
            Nondegenerate (fun x => xorFin d0 (fun i => c i && gs i x)) := by
          intro c ⟨i1, hi1⟩
          let c' : Fin (d0 + 1) → Bool := fun j =>
            if h : j.val < d0 then c ⟨j.val, h⟩ else false
          have hc'_nz : ∃ j : Fin (d0 + 1), c' j = true :=
            ⟨i1.castSucc, by simp [c', i1.isLt, hi1]⟩
          have h := hnd0 c' hc'_nz
          have heq : (fun x => xorFin (d0 + 1) (fun j => c' j && fs j x)) =
              (fun x => xorFin d0 (fun i => c i && gs i x)) := by
            funext x
            rw [xorFin_last d0]
            simp only [c', Nat.lt_irrefl, ↓reduceDIte, Bool.false_and, Bool.xor_false]
            exact xorFin_congr fun i => by simp [i.isLt, gs]
          rwa [heq] at h
        have p0 : Program 0 (vecInputs (2 * r)) (fun h => ∃ i : Fin d0, h = gs i) :=
          decode prog (by rintro _ ⟨i, rfl⟩; exact .base _ ⟨i.castSucc, rfl⟩)
        have hle := ih gs hq_gs hnd_gs p0
        omega
      | succ k' =>
        -- Peel the last gate using `lastCut`!
        obtain ⟨C, w, pref, hdec⟩ := lastCut prog
        have hex_i : ∀ i : Fin (d0 + 1),
            ∃ (c : Bool) (b : Signal (Vec (2 * r))), Aff C b ∧ fs i = plus b (scale c w) :=
          fun i => hdec (fs i) ⟨i, rfl⟩
        let γ : Fin (d0 + 1) → Bool := fun i => Classical.choose (hex_i i)
        let bs : Fin (d0 + 1) → Signal (Vec (2 * r)) :=
          fun i => Classical.choose (Classical.choose_spec (hex_i i))
        have hbs : ∀ i : Fin (d0 + 1), Aff C (bs i) :=
          fun i => (Classical.choose_spec (Classical.choose_spec (hex_i i))).1
        have hfs_eq : ∀ i : Fin (d0 + 1), fs i = plus (bs i) (scale (γ i) w) :=
          fun i => (Classical.choose_spec (Classical.choose_spec (hex_i i))).2
        by_cases hγ : ∃ i0 : Fin (d0 + 1), γ i0 = true
        · -- Case 1: Some `γ i0 = true`. Cancel `w` on the hyperplane of `d0` forms!
          obtain ⟨i0, hi0⟩ := hγ
          let gs : Fin d0 → Vec (2 * r) → Bool := fun i =>
            if γ (skipIdx i0 i) then plus (fs (skipIdx i0 i)) (fs i0)
            else fs (skipIdx i0 i)
          have hq_gs : ∀ i : Fin d0, IsQuadratic (gs i) := by
            intro i; dsimp only [gs]
            cases γ (skipIdx i0 i)
            · exact hq (skipIdx i0 i)
            · exact quad_plus (hq (skipIdx i0 i)) (hq i0)
          have haff_gs : ∀ i : Fin d0, Aff C (gs i) := by
            intro i; dsimp only [gs]
            cases hγi : γ (skipIdx i0 i)
            · have heq : fs (skipIdx i0 i) = bs (skipIdx i0 i) := by
                rw [hfs_eq (skipIdx i0 i), hγi]
                funext x; simp [plus, scale]
              rw [heq]; exact hbs (skipIdx i0 i)
            · have heq : plus (fs (skipIdx i0 i)) (fs i0) = plus (bs (skipIdx i0 i)) (bs i0) := by
                rw [hfs_eq (skipIdx i0 i), hfs_eq i0, hγi, hi0]
                funext x; simp only [plus, scale, Bool.true_and]
                generalize bs (skipIdx i0 i) x = a; generalize bs i0 x = b; generalize w x = z
                cases a <;> cases b <;> cases z <;> rfl
              rw [heq]; exact .add (hbs (skipIdx i0 i)) (hbs i0)
          have hnd_gs : ∀ c : Fin d0 → Bool, (∃ i : Fin d0, c i = true) →
              Nondegenerate (fun x => xorFin d0 (fun i => c i && gs i x)) := by
            intro c ⟨i1, hi1⟩
            let c0 : Bool := xorFin d0 (fun i => c i && γ (skipIdx i0 i))
            let c' : Fin (d0 + 1) → Bool := fun j =>
              if h : j = i0 then c0 else c (unskipIdx i0 j h)
            have hc'_nz : ∃ j : Fin (d0 + 1), c' j = true := by
              refine ⟨skipIdx i0 i1, ?_⟩
              simp only [c', skipIdx_ne i0 i1, ↓reduceDIte, unskipIdx_skipIdx]
              exact hi1
            have h := hnd0 c' hc'_nz
            have heq : (fun x => xorFin (d0 + 1) (fun j => c' j && fs j x)) =
                (fun x => xorFin d0 (fun i => c i && gs i x)) := by
              funext x
              rw [xorFin_skipIdx d0 i0 (fun j => c' j && fs j x)]
              have hc'_i0 : c' i0 = c0 := by simp [c']
              have hc'_skip : ∀ i : Fin d0, c' (skipIdx i0 i) = c i := fun i => by
                simp only [c', skipIdx_ne i0 i, ↓reduceDIte, unskipIdx_skipIdx]
              rw [hc'_i0, xorFin_congr fun i => by rw [hc'_skip i]]
              have hterm : ∀ i : Fin d0,
                  (c i && gs i x) = xor (c i && fs (skipIdx i0 i) x)
                    ((c i && γ (skipIdx i0 i)) && fs i0 x) := by
                intro i; dsimp only [gs]
                cases γ (skipIdx i0 i) <;> simp only [Bool.false_eq_true, ↓reduceIte, plus] <;>
                  cases c i <;> cases fs (skipIdx i0 i) x <;> cases fs i0 x <;> rfl
              rw [xorFin_congr hterm, xorFin_xor, xorFin_and_right, Bool.xor_comm]
            rwa [heq] at h
          have p' : Program k' (vecInputs (2 * r)) (fun h => ∃ i : Fin d0, h = gs i) :=
            decode pref (by rintro _ ⟨i, rfl⟩; exact haff_gs i)
          have hle := ih gs hq_gs hnd_gs p'
          omega
        · -- Case 2: Every `γ i = false`, so every `fs i` already lies in `Aff C`!
          have hall_false : ∀ i : Fin (d0 + 1), γ i = false := fun i => by
            cases h : γ i
            · rfl
            · exact absurd ⟨i, h⟩ hγ
          let gs : Fin d0 → Vec (2 * r) → Bool := fun i => fs i.castSucc
          have hq_gs : ∀ i : Fin d0, IsQuadratic (gs i) := fun i => hq i.castSucc
          have haff_gs : ∀ i : Fin d0, Aff C (gs i) := fun i => by
            have heq : gs i = bs i.castSucc := by
              dsimp only [gs]
              rw [hfs_eq i.castSucc, hall_false i.castSucc]
              funext x; simp [plus, scale]
            rw [heq]; exact hbs i.castSucc
          have hnd_gs : ∀ c : Fin d0 → Bool, (∃ i : Fin d0, c i = true) →
              Nondegenerate (fun x => xorFin d0 (fun i => c i && gs i x)) := by
            intro c ⟨i1, hi1⟩
            let c' : Fin (d0 + 1) → Bool := fun j =>
              if h : j.val < d0 then c ⟨j.val, h⟩ else false
            have hc'_nz : ∃ j : Fin (d0 + 1), c' j = true :=
              ⟨i1.castSucc, by simp [c', i1.isLt, hi1]⟩
            have h := hnd0 c' hc'_nz
            have heq : (fun x => xorFin (d0 + 1) (fun j => c' j && fs j x)) =
                (fun x => xorFin d0 (fun i => c i && gs i x)) := by
              funext x
              rw [xorFin_last d0]
              simp only [c', Nat.lt_irrefl, ↓reduceDIte, Bool.false_and, Bool.xor_false]
              exact xorFin_congr fun i => by simp [i.isLt, gs]
            rwa [heq] at h
          have p' : Program k' (vecInputs (2 * r)) (fun h => ∃ i : Fin d0, h = gs i) :=
            decode pref (by rintro _ ⟨i, rfl⟩; exact haff_gs i)
          have hle := ih gs hq_gs hnd_gs p'
          omega
  have hd_eq : d = (d - 2) + 2 := by omega
  revert fs hquad hnd p
  rw [hd_eq]
  intro fs hquad hnd p
  exact hgen (d - 2) fs hquad hnd p

/-- Convenience corollary when the targets `fs i` lie in the affine span of a larger output family `T`. -/
theorem nonsingular_space_lower_of_aff {r d k : Nat} {T : Family (Vec (2 * r))}
    (hr : 3 ≤ r) (hd : 2 ≤ d)
    (fs : Fin d → Vec (2 * r) → Bool)
    (hquad : ∀ i : Fin d, IsQuadratic (fs i))
    (hnd : ∀ c : Fin d → Bool, (∃ i : Fin d, c i = true) →
      Nondegenerate (fun x => xorFin d (fun i => c i && fs i x)))
    (hT : ∀ i : Fin d, Aff T (fs i))
    (p : Program k (vecInputs (2 * r)) T) :
    r + d ≤ k :=
  nonsingular_space_lower_r_plus_d hr hd fs hquad hnd
    (decode p (by rintro _ ⟨i, rfl⟩; exact hT i))

/-! ### 4. Direct Corollary: Dim-3 Matrix-Product Space `D = [95, 161, 267]` Needs `≥ 12` AND Gates -/

open ThreeByThreeLower

/-- Explicit `3 × 3` matrix product over `F_2` for two 9-bit masks. -/
def mat3Mul (m1 m2 : Mask) (i j : Fin 3) : Bool :=
  xorFin 3 fun k => mat3Entry m1 i k && mat3Entry m2 k j

/-- Computable certificate that `inv` is the two-sided `3 × 3` inverse of `m` over `F_2`. -/
def mat3IsInv (m inv : Mask) : Bool :=
  allFin 3 fun i => allFin 3 fun j =>
    (mat3Mul m inv i j == decide (i = j)) && (mat3Mul inv m i j == decide (i = j))

/-- Any `3 × 3` mask `m` with a witnessed inverse `inv` yields a nondegenerate quadratic form `qVec m`. -/
theorem qVec_nondegenerate_of_inv (m inv : Mask) (hinv : mat3IsInv m inv = true) :
    Nondegenerate (qVec m) := by
  have hMR : ∀ i j : Fin 3, mat3Mul m inv i j = decide (i = j) := by
    intro i j
    have h1 := allFin_true_iff.mp (allFin_true_iff.mp hinv i) j
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).1
  have hML : ∀ i j : Fin 3, mat3Mul inv m i j = decide (i = j) := by
    intro i j
    have h1 := allFin_true_iff.mp (allFin_true_iff.mp hinv i) j
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).2
  have hleft : ∀ w : Fin 3 → Bool, (∃ i, w i = true) →
      ∃ j : Fin 3, xorFin 3 (fun i => mat3Entry m i j && w i) = true := by
    intro w ⟨i0, hi0⟩
    by_cases hall : allFin 3 (fun j => !(xorFin 3 (fun i => mat3Entry m i j && w i))) = true
    · exfalso
      have h0 : ∀ j : Fin 3, xorFin 3 (fun i => mat3Entry m i j && w i) = false := fun j => by
        have := allFin_true_iff.mp hall j
        simpa using this
      have hrec : w i0 = false := by
        have hsum : xorFin 3 (fun j => xorFin 3 (fun i => mat3Entry m i j && w i) && mat3Entry inv j i0) = false := by
          rw [xorFin_congr (g := fun _ => false) (fun j => by rw [h0 j]; rfl), xorFin_zero 3]
        have hcomm : xorFin 3 (fun j => xorFin 3 (fun i => mat3Entry m i j && w i) && mat3Entry inv j i0) =
            xorFin 3 (fun i => w i && mat3Mul m inv i i0) := by
          rw [xorFin_congr fun j => (xorFin_and_right 3 _ _).symm, xorFin_comm 3 3]
          refine xorFin_congr fun i => ?_
          dsimp only [mat3Mul]
          rw [← xorFin_and_left]
          exact xorFin_congr fun j => by
            cases mat3Entry m i j <;> cases w i <;> cases mat3Entry inv j i0 <;> rfl
        rw [hcomm] at hsum
        rw [xorFin_single i0] at hsum
        · rw [hMR i0 i0] at hsum; simpa using hsum
        · intro i hii; rw [hMR i i0]; simp [hii]
      rw [hi0] at hrec; cases hrec
    · obtain ⟨j, hj⟩ := exists_true_of_ne_vzero (v := fun j => xorFin 3 (fun i => mat3Entry m i j && w i)) (by
        intro heq; apply hall; apply allFin_true_iff.mpr; intro j
        have := congrFun heq j; simp [vzero] at this; simp [this])
      exact ⟨j, hj⟩
  have hright : ∀ w : Fin 3 → Bool, (∃ j, w j = true) →
      ∃ i : Fin 3, xorFin 3 (fun j => mat3Entry m i j && w j) = true := by
    intro w ⟨j0, hj0⟩
    by_cases hall : allFin 3 (fun i => !(xorFin 3 (fun j => mat3Entry m i j && w j))) = true
    · exfalso
      have h0 : ∀ i : Fin 3, xorFin 3 (fun j => mat3Entry m i j && w j) = false := fun i => by
        have := allFin_true_iff.mp hall i
        simpa using this
      have hrec : w j0 = false := by
        have hsum : xorFin 3 (fun i => mat3Entry inv j0 i && xorFin 3 (fun j => mat3Entry m i j && w j)) = false := by
          rw [xorFin_congr (g := fun _ => false) (fun i => by rw [h0 i]; exact Bool.and_false _), xorFin_zero 3]
        have hcomm : xorFin 3 (fun i => mat3Entry inv j0 i && xorFin 3 (fun j => mat3Entry m i j && w j)) =
            xorFin 3 (fun j => mat3Mul inv m j0 j && w j) := by
          rw [xorFin_congr fun i => (xorFin_and_left 3 _ _).symm, xorFin_comm 3 3]
          refine xorFin_congr fun j => ?_
          dsimp only [mat3Mul]
          rw [← xorFin_and_right]
          exact xorFin_congr fun i => by
            cases mat3Entry inv j0 i <;> cases mat3Entry m i j <;> cases w j <;> rfl
        rw [hcomm] at hsum
        rw [xorFin_single j0] at hsum
        · rw [hML j0 j0] at hsum; simpa using hsum
        · intro j hjj
          have hne : j0 ≠ j := fun h => hjj h.symm
          rw [hML j0 j]; simp [hne]
      rw [hj0] at hrec; cases hrec
    · obtain ⟨i, hi⟩ := exists_true_of_ne_vzero (v := fun i => xorFin 3 (fun j => mat3Entry m i j && w j)) (by
        intro heq; apply hall; apply allFin_true_iff.mpr; intro i
        have := congrFun heq i; simp [vzero] at this; simp [this])
      exact ⟨i, hi⟩
  intro v hv
  obtain ⟨idx, hidx⟩ := exists_true_of_ne_vzero hv
  by_cases hlt : idx.val < 9
  · let k0 : Fin 3 := ⟨idx.val % 3, by omega⟩
    let w : Fin 3 → Bool := fun i => v ⟨3 * i.val + k0.val, by omega⟩
    have hw_nz : ∃ i, w i = true := ⟨⟨idx.val / 3, by omega⟩, by
      dsimp only [w, k0]
      have : (⟨3 * (idx.val / 3) + idx.val % 3, by omega⟩ : Fin 18) = idx := by ext; dsimp only; omega
      rw [this]; exact hidx⟩
    obtain ⟨j0, hj0⟩ := hleft w hw_nz
    refine ⟨vbasis ⟨9 + 3 * k0.val + j0.val, by omega⟩, ?_⟩
    rw [polar_qVec]; dsimp only [block3Polar]
    rw [xorFin_single k0]
    · rw [← hj0]
      refine xorFin_congr fun i => ?_
      rw [xorFin_single j0]
      · simp only [vbasis]
        have hne : (⟨9 + 3 * k0.val + j0.val, by omega⟩ : Fin 18) ≠ ⟨3 * i.val + k0.val, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        simp [hne, w, Bool.and_comm]
      · intro j hjj
        simp only [vbasis]
        have h1 : (⟨9 + 3 * k0.val + j0.val, by omega⟩ : Fin 18) ≠ ⟨3 * i.val + k0.val, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        have h2 : (⟨9 + 3 * k0.val + j0.val, by omega⟩ : Fin 18) ≠ ⟨9 + 3 * k0.val + j.val, by omega⟩ := by
          intro heq; apply hjj; ext; have := congrArg Fin.val heq; dsimp only at this; omega
        simp [h1, h2]
    · intro k hkk
      rw [xorFin_congr fun i => xorFin_congr fun j => ?_]
      · rw [xorFin_congr fun _ => xorFin_zero 3, xorFin_zero 3]
      · simp only [vbasis]
        have h1 : (⟨9 + 3 * k0.val + j0.val, by omega⟩ : Fin 18) ≠ ⟨3 * i.val + k.val, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        have h2 : (⟨9 + 3 * k0.val + j0.val, by omega⟩ : Fin 18) ≠ ⟨9 + 3 * k.val + j.val, by omega⟩ := by
          intro heq; apply hkk; ext; have := congrArg Fin.val heq; dsimp only at this; omega
        simp [h1, h2]
  · let k0 : Fin 3 := ⟨(idx.val - 9) / 3, by omega⟩
    let w : Fin 3 → Bool := fun j => v ⟨9 + 3 * k0.val + j.val, by omega⟩
    have hw_nz : ∃ j, w j = true := ⟨⟨(idx.val - 9) % 3, by omega⟩, by
      dsimp only [w, k0]
      have : (⟨9 + 3 * ((idx.val - 9) / 3) + (idx.val - 9) % 3, by omega⟩ : Fin 18) = idx := by ext; dsimp only; omega
      rw [this]; exact hidx⟩
    obtain ⟨i0, hi0⟩ := hright w hw_nz
    refine ⟨vbasis ⟨3 * i0.val + k0.val, by omega⟩, ?_⟩
    rw [polar_qVec]; dsimp only [block3Polar]
    rw [xorFin_single k0]
    · rw [xorFin_single i0]
      · rw [← hi0]
        refine xorFin_congr fun j => ?_
        simp only [vbasis]
        have hne : (⟨3 * i0.val + k0.val, by omega⟩ : Fin 18) ≠ ⟨9 + 3 * k0.val + j.val, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        simp [hne, w]
      · intro i hii
        rw [xorFin_congr fun j => ?_]
        · exact xorFin_zero 3
        · simp only [vbasis]
          have h1 : (⟨3 * i0.val + k0.val, by omega⟩ : Fin 18) ≠ ⟨3 * i.val + k0.val, by omega⟩ := by
            intro heq; apply hii; ext; have := congrArg Fin.val heq; dsimp only at this; omega
          have h2 : (⟨3 * i0.val + k0.val, by omega⟩ : Fin 18) ≠ ⟨9 + 3 * k0.val + j.val, by omega⟩ := by
            intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
          simp [h1, h2]
    · intro k hkk
      rw [xorFin_congr fun i => xorFin_congr fun j => ?_]
      · rw [xorFin_congr fun _ => xorFin_zero 3, xorFin_zero 3]
      · simp only [vbasis]
        have h1 : (⟨3 * i0.val + k0.val, by omega⟩ : Fin 18) ≠ ⟨3 * i.val + k.val, by omega⟩ := by
          intro heq; apply hkk; ext; have := congrArg Fin.val heq; dsimp only at this; omega
        have h2 : (⟨3 * i0.val + k0.val, by omega⟩ : Fin 18) ≠ ⟨9 + 3 * k.val + j.val, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        simp [h1, h2]

theorem qVec_xor (a b : Mask) : qVec (a ^^^ b) = plus (qVec a) (qVec b) :=
  funext fun v => congrFun (q_xor a b) (ofVec18 v)

/-- The 3 basis masks of the `3 × 3` invertible space `D = [95, 161, 267]`. -/
def maskD : Fin 3 → Mask
  | ⟨0, _⟩ => 95
  | ⟨1, _⟩ => 161
  | ⟨2, _⟩ => 267

/-- Explicit `3 × 3` inverse witnesses over `F_2` for all 7 nonzero combinations of `D = [95, 161, 267]`. -/
private def invD : Bool → Bool → Bool → Mask
  | true,  false, false => 244  -- inv(95)
  | false, true,  false => 161  -- inv(161)
  | true,  true,  false => 443  -- inv(254)
  | false, false, true  => 282  -- inv(267)
  | true,  false, true  => 85   -- inv(340)
  | false, true,  true  => 335  -- inv(426)
  | true,  true,  true  => 494  -- inv(501)
  | false, false, false => 0

private def maskDCombo (b0 b1 b2 : Bool) : Mask :=
  (if b0 then (95 : Mask) else 0) ^^^
  (if b1 then (161 : Mask) else 0) ^^^
  (if b2 then (267 : Mask) else 0)

/-- **Corollary (`space_95_161_267_lower12`):**
    The 3-dimensional invertible matrix-product space `D = [95, 161, 267]` on `BitVec 18`
    requires at least **12 AND gates** in any unrestricted Boolean XOR–AND circuit!
    (Direct 1-step corollary of `nonsingular_space_lower_r_plus_d` at `r = 9, d = 3`,
    with zero orbit search and zero certificate replay.) -/
theorem space_95_161_267_lower12 {k : Nat}
    (p : Program k inputs (outputs [95, 161, 267])) : 12 ≤ k := by
  let fs : Fin 3 → Vec 18 → Bool := fun i => qVec (maskD i)
  have hpull : Program k (vecInputs 18) (fun h => ∃ i : Fin 3, h = fs i) := by
    have hp := programPull p ofVec18 (C := vecInputs 18) (by
      rintro f ⟨i, hi, rfl⟩
      exact .base _ ⟨⟨i, hi⟩, funext fun v => by simp [pull, input, ofVec18_getLsbD _ _ hi]⟩)
    refine decode hp ?_
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    match i, hi with
    | 0, _ => exact .base _ ⟨q 95,  by simp [outputs, ThreeByThreeLowerCore.Out], rfl⟩
    | 1, _ => exact .base _ ⟨q 161, by simp [outputs, ThreeByThreeLowerCore.Out], rfl⟩
    | 2, _ => exact .base _ ⟨q 267, by simp [outputs, ThreeByThreeLowerCore.Out], rfl⟩
  have hnd : ∀ c : Fin 3 → Bool, (∃ i : Fin 3, c i = true) →
      Nondegenerate (fun x => xorFin 3 (fun i => c i && fs i x)) := by
    intro c ⟨i0, hi0⟩
    let b0 := c ⟨0, by decide⟩
    let b1 := c ⟨1, by decide⟩
    let b2 := c ⟨2, by decide⟩
    have hcombo : (fun x => xorFin 3 (fun i => c i && fs i x)) = qVec (maskDCombo b0 b1 b2) := by
      funext x
      have hq0 : qVec 0 x = false := by simp [qVec, q, qAux]
      have hstep : ∀ (b : Bool) (m : Mask), (b && qVec m x) = qVec (if b then m else 0) x := by
        intro b m; cases b
        · exact hq0.symm
        · simp
      change xor (b0 && qVec 95 x) (xor (b1 && qVec 161 x) (xor (b2 && qVec 267 x) false)) =
        qVec (maskDCombo b0 b1 b2) x
      simp only [maskDCombo, qVec_xor, plus, Bool.xor_false]
      rw [hstep, hstep, hstep]
      generalize qVec (if b0 then 95 else 0) x = u0
      generalize qVec (if b1 then 161 else 0) x = u1
      generalize qVec (if b2 then 267 else 0) x = u2
      cases u0 <;> cases u1 <;> cases u2 <;> rfl
    rw [hcombo]
    have hnz : ¬ (b0 = false ∧ b1 = false ∧ b2 = false) := by
      rintro ⟨h0, h1, h2⟩
      obtain ⟨iv, hiv⟩ := i0
      match iv, hiv with
      | 0, _ => exact Bool.false_ne_true (h0 ▸ hi0)
      | 1, _ => exact Bool.false_ne_true (h1 ▸ hi0)
      | 2, _ => exact Bool.false_ne_true (h2 ▸ hi0)
    have hinv_ok : mat3IsInv (maskDCombo b0 b1 b2) (invD b0 b1 b2) = true := by
      revert hnz
      cases b0 <;> cases b1 <;> cases b2 <;> first | (intro h; exact absurd ⟨rfl, rfl, rfl⟩ h) | (intro _; decide)
    exact qVec_nondegenerate_of_inv (maskDCombo b0 b1 b2) (invD b0 b1 b2) hinv_ok
  exact nonsingular_space_lower_r_plus_d (r := 9) (d := 3) (by omega) (by omega)
    fs (fun i => qVec_isQuadratic (maskD i)) hnd hpull

#print axioms nondegenerate_lower_r
#print axioms nonsingular_pair_lower_r_plus_1
#print axioms nonsingular_space_lower_r_plus_d
#print axioms nonsingular_space_lower_of_aff
#print axioms space_95_161_267_lower12

end BeyondStrassen.NonsingularSpaceLower
