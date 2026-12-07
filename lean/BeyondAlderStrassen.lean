import GeneralNMatrixLower
import ThreeByThreeUnconditional18

/-! # Beyond Alder–Strassen: Unconditional Breaking & Division-Algebra Dichotomy (`∀ n ≥ 3`)

    Pure-kernel Lean 4.36.0 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
    zero Mathlib, standard axioms `[propext, Classical.choice, Quot.sound]` only) establishing:

    1. **Linear-Algebraic Matrix Engine (`perpSubspace`, `matRank`, `GL_n × GL_p` invariance,
       `quotient_lrank_elim`, `mixed_border_elim`):**
       Orthogonal complements `V^⊥` with `dim V + dim V^⊥ = N` and `(V^⊥)^⊥ = V`, matrix rank
       with row-rank = column-rank and subadditivity, unrestricted-circuit invariance under
       invertible left/right basis changes, left-rank quotient elimination, and the generalized
       `(1, 1)` mixed `(A, B)` border elimination (`+ 2 * m` gates).
    2. **Unconditional Rectangular Alder–Strassen Breaking (`dim_three_subspace_lower_3m`,
       `rect_breaks_alder_strassen_np_3m`):**
       Every 3-dimensional subspace `W ⊆ F_2^{n × p}` needs `≥ 3 * m` AND gates, hence for
       ALL `n, m, p` with `3 ≤ n * p` and `1 ≤ m`,
         `n * p + 3 * m - 3 ≤ MC_∧(⟨n, m, p⟩)`,
       strictly beating the Alder–Strassen bound `(n + p - 1) * m + max n p - 1` by `Ω(n²)`
       on infinitely many formats `⟨n, m, n⟩` (`n ≥ 2 * m`, e.g., `⟨4, 2, 4⟩ ≥ 19 > 17`,
       `⟨5, 2, 5⟩ ≥ 28 > 22`).
    3. **Dual-Rank Collapse Theorem (`dual_rank_collapse_lower`, all `n ≥ 4`, `1 ≤ t ≤ n`,
       and `n = 3, t ≤ 2`):**
       If peeling `t ≤ n` last gates hits a matrix of rank `≤ n - 2` for the first time at
       step `t`, three-step elimination (`quotient_rrank_elim` + `quotient_lrank_elim` +
       `two_by_p_subspace_lower`) forces `2 * n² - t ≤ MC_∧(V_t^⊥)`, hence `2 * n² ≤ k`.
    4. **Exact Division-Algebra Duality & Border-Kernel Rank-1 Collapse
       (`division_algebra_duality`, `singular_n_subspace_lower`, all `n ≥ 3`):**
       An `n`-dimensional subspace `V ⊆ F_2^{n × n}` is an all-invertible division algebra
       (semifield) iff `V^⊥` contains no rank-1 matrix. Whenever `V` contains a singular matrix
       (and min rank `≥ n - 1`), the Border-Kernel Lemma (`2n - 2 > n` for `n ≥ 3`) yields a
       full column, full row, or nilpotent pair in `V^⊥` (with clean pure-algebra closures for
       the `n = 3, d = 1` and `n = 4, d = 2` edge cases), forcing `2 * n² - n ≤ MC_∧(V^⊥)`.
    5. **Unconditional Singular-Hyperplane Breaking & Division-Algebra Dichotomy (`∀ n ≥ 3`):**
       - `singular_hyperplane_breaks_alder_strassen`: For EVERY `n ≥ 3` and EVERY nonzero
         singular matrix `C ∈ F_2^{n × n}`, `2 * n² - 1 ≤ MC_∧(C^⊥)` (strictly beating the
         Alder–Strassen hyperplane bound `2 * n² - 2` in unrestricted arbitrary-depth circuits).
       - `beyond_alder_strassen_division_dichotomy`: For EVERY `n ≥ 3` and EVERY unrestricted
         arbitrary-depth circuit `Program k` for `⟨n, n, n⟩`, EITHER `2 * n² ≤ k` OR
         `k = 2 * n² - 1` and peeling the last `n` gates produces an `n`-dimensional
         all-invertible division algebra `V_n` whose `(2 * n² - n - 1)`-gate prefix computes
         `V_n^⊥` (rank-1-free).
    6. **Unconditional `2 * n²` Lower Bounds for All `n ≥ 3`:**
       - `singular_last_gate_lower_2n2`: every unrestricted arbitrary-depth circuit whose last
         gate has a singular output mask requires `≥ 2 * n²` AND gates (`∀ n ≥ 3`).
       - `sink_layer_breaks_alder_strassen`: every unrestricted arbitrary-depth circuit with a
         parallel sink layer whose output masks are not contained in a division algebra (in
         particular, any circuit with `> n` linearly independent sink masks or any singular
         sink mask) requires `≥ 2 * n²` AND gates (`∀ n ≥ 3`).
       - `quadratic_circuit_lower_2n2`: EVERY depth-1 quadratic Boolean circuit (arbitrary
         non-bilinear `A·A`, `B·B`, `A·B` products allowed!) computing `⟨n, n, n⟩` requires
         `≥ 2 * n²` AND gates for EVERY `n ≥ 3` (`4×4 ≥ 32`, `5×5 ≥ 50`, …).
       - `three_by_three_unconditional_2n2`: unconditional `18 = 2 * 3² ≤ k` for arbitrary-depth
         `3 × 3` circuits (closing the unique `n = 3` division algebra `GF(8)`). -/

namespace BeyondStrassen.BeyondAlderStrassen

open Restriction
open GeneralSharingUpper
open GeneralNMatrixLower

/-! ### Section 1: Orthogonal Complements, Matrix Rank, and `GL_n × GL_p` Invariance -/

theorem mem_iff_of_sub_dim_eq {N : Nat} {G W : Subspace N}
    (hGW : ∀ v, G.mem v → W.mem v) (hd : dim G = dim W) :
    ∀ v, G.mem v ↔ W.mem v := by
  obtain ⟨E, _, _, _, hspan⟩ := subspace_complement hGW
  intro v
  constructor
  · exact hGW v
  · intro hvW
    obtain ⟨g, c, hg, rfl⟩ := hspan v hvW
    have hc0 : vcomb c E = vzero := by
      funext idx; simp only [vcomb, vzero]
      have h0 : dim W - dim G = 0 := by omega
      rw [xorFin_cast h0]; rfl
    rw [hc0, vxor_zero_right]
    exact hg

theorem eq_subspace_of_mem_iff {N : Nat} {W1 W2 : Subspace N}
    (h : ∀ v, W1.mem v ↔ W2.mem v) : W1 = W2 := by
  cases W1; cases W2
  simp only [Subspace.mk.injEq]
  funext v
  exact propext (h v)

/-- Orthogonal complement `V^⊥` of a subspace `V ⊆ Vec N` under `vdot`. -/
def perpSubspace {N : Nat} (V : Subspace N) : Subspace N where
  mem := fun w => ∀ v, V.mem v → vdot v w = false
  zero_mem := fun v _ => vdot_zero_right v
  add_mem := fun hw1 hw2 v hv => by rw [vdot_xor_right, hw1 v hv, hw2 v hv]; rfl

theorem dim_perpSubspace {N : Nat} (V : Subspace N) :
    dim V + dim (perpSubspace V) = N := by
  obtain ⟨B, hB⟩ := exists_basis_dim V
  let f : Vec N → Vec (dim V) := fun w i => vdot (B i) w
  have hf_lin : ∀ u v, f (vxor u v) = vxor (f u) (f v) := fun u v => by
    funext i; exact vdot_xor_right (B i) u v
  have hrn := rank_nullity (fullSpace N) f hf_lin
  have hker_dim : dim (kerIn (fullSpace N) f hf_lin) = dim (perpSubspace V) := by
    apply dim_eq_of_mem_iff
    intro w
    constructor
    · intro ⟨_, hfw⟩ v hv
      obtain ⟨c, rfl⟩ := hB.2.2 v hv
      rw [vdot_vcomb_left]
      have h0 : ∀ i : Fin (dim V), (c i && vdot (B i) w) = false := fun i => by
        have hi := congrFun hfw i
        simp only [f, vzero] at hi
        rw [hi, Bool.and_false]
      rw [xorFin_congr h0, xorFin_zero]
    · intro hw
      refine ⟨trivial, funext fun i => ?_⟩
      exact hw (B i) (hB.2.1 i)
  have him_dim : dim (imOf (fullSpace N) f hf_lin) = dim V := by
    calc dim (imOf (fullSpace N) f hf_lin)
        = dim (fullSpace (dim V)) := by
            apply dim_eq_of_mem_iff
            intro t
            constructor
            · intro _; trivial
            · intro _
              obtain ⟨w, hw⟩ := vdot_surj_of_linIndep hB.1 t
              exact ⟨w, trivial, funext hw⟩
      _ = dim V := dim_fullSpace (dim V)
  rw [dim_fullSpace, hker_dim, him_dim] at hrn
  omega

theorem perpSubspace_anti {N : Nat} {V1 V2 : Subspace N}
    (hsub : ∀ v, V1.mem v → V2.mem v) :
    ∀ w, (perpSubspace V2).mem w → (perpSubspace V1).mem w :=
  fun _ hw v hv => hw v (hsub v hv)

theorem perpSubspace_perp_iff {N : Nat} (V : Subspace N) :
    ∀ v, V.mem v ↔ (perpSubspace (perpSubspace V)).mem v := by
  have hsub : ∀ v, V.mem v → (perpSubspace (perpSubspace V)).mem v :=
    fun v hv w hw => by rw [vdot_comm]; exact hw v hv
  have h1 := dim_perpSubspace V
  have h2 := dim_perpSubspace (perpSubspace V)
  exact mem_iff_of_sub_dim_eq hsub (by omega)

/-- Intersection of two subspaces of `Vec N`. -/
def interSubspace {N : Nat} (A B : Subspace N) : Subspace N where
  mem := fun v => A.mem v ∧ B.mem v
  zero_mem := ⟨A.zero_mem, B.zero_mem⟩
  add_mem := fun ha hb => ⟨A.add_mem ha.1 hb.1, B.add_mem ha.2 hb.2⟩

/-- Sum of two subspaces `A + B ⊆ Vec N`. -/
def sumSubspace {N : Nat} (A B : Subspace N) : Subspace N where
  mem := fun v => ∃ a b, A.mem a ∧ B.mem b ∧ v = vxor a b
  zero_mem := ⟨vzero, vzero, A.zero_mem, B.zero_mem, (vxor_zero_left vzero).symm⟩
  add_mem := by
    rintro _ _ ⟨a1, b1, ha1, hb1, rfl⟩ ⟨a2, b2, ha2, hb2, rfl⟩
    refine ⟨vxor a1 a2, vxor b1 b2, A.add_mem ha1 ha2, B.add_mem hb1 hb2, ?_⟩
    funext i; simp only [vxor]
    cases a1 i <;> cases b1 i <;> cases a2 i <;> cases b2 i <;> rfl

theorem perpSubspace_sum_iff {N : Nat} (A B : Subspace N) (w : Vec N) :
    (perpSubspace (sumSubspace A B)).mem w ↔ (interSubspace (perpSubspace A) (perpSubspace B)).mem w := by
  constructor
  · intro hw
    refine ⟨fun a ha => hw a ⟨a, vzero, ha, B.zero_mem, (vxor_zero_right a).symm⟩,
            fun b hb => hw b ⟨vzero, b, A.zero_mem, hb, (vxor_zero_left b).symm⟩⟩
  · rintro ⟨hwA, hwB⟩ _ ⟨a, b, ha, hb, rfl⟩
    rw [vdot_xor_left, hwA a ha, hwB b hb]; rfl

theorem perpSubspace_inter_iff {N : Nat} (A B : Subspace N) (v : Vec N) :
    (perpSubspace (interSubspace A B)).mem v ↔ (sumSubspace (perpSubspace A) (perpSubspace B)).mem v := by
  have h1 : ∀ w, (perpSubspace (sumSubspace (perpSubspace A) (perpSubspace B))).mem w ↔
      (interSubspace A B).mem w := by
    intro w
    rw [perpSubspace_sum_iff]
    constructor
    · rintro ⟨hA, hB⟩; exact ⟨(perpSubspace_perp_iff A w).mpr hA, (perpSubspace_perp_iff B w).mpr hB⟩
    · rintro ⟨hA, hB⟩; exact ⟨(perpSubspace_perp_iff A w).mp hA, (perpSubspace_perp_iff B w).mp hB⟩
  have heq : perpSubspace (sumSubspace (perpSubspace A) (perpSubspace B)) = interSubspace A B :=
    eq_subspace_of_mem_iff h1
  rw [← heq]
  exact (perpSubspace_perp_iff (sumSubspace (perpSubspace A) (perpSubspace B)) v).symm

theorem dim_inter_add_dim_sum {N : Nat} (A B : Subspace N) :
    dim (interSubspace A B) + dim (sumSubspace A B) = dim A + dim B := by
  have hsub : ∀ v, (interSubspace A B).mem v → B.mem v := fun _ hv => hv.2
  have hle : dim (interSubspace A B) ≤ dim B := dim_mono hsub
  obtain ⟨BK, hBK_li, hBK_B, hBK_disj, hspanB⟩ := subspace_complement hsub
  let t := dim B - dim (interSubspace A B)
  obtain ⟨BA, hBA⟩ := exists_basis_dim A
  let BC : Fin (dim A + t) → Vec N := fun i =>
    if h : i.val < dim A then BA ⟨i.val, h⟩ else BK ⟨i.val - dim A, by omega⟩
  have hBC_bas : IsBasis (sumSubspace A B) BC := by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc i
      let cA : Fin (dim A) → Bool := fun j => c ⟨j.val, by omega⟩
      let cK : Fin t → Bool := fun j => c ⟨dim A + j.val, by omega⟩
      let vA := vcomb cA BA
      let vK := vcomb cK BK
      have hsum : vxor vA vK = vzero := by
        funext idx
        have hidx := congrFun hc idx
        simp only [vcomb, vzero] at hidx
        rw [xorFin_add] at hidx
        have hL : xorFin (dim A) (fun j => c ⟨j.val, by omega⟩ && BC ⟨j.val, by omega⟩ idx) = vA idx := by
          apply xorFin_congr; intro j; simp [BC, j.isLt, cA]
        have hR : xorFin t (fun j => c ⟨dim A + j.val, by omega⟩ && BC ⟨dim A + j.val, by omega⟩ idx) = vK idx := by
          apply xorFin_congr; intro j
          have hnot : ¬ (dim A + j.val < dim A) := by omega
          simp only [BC, hnot, ↓reduceDIte, cK]
          have heq : dim A + j.val - dim A = j.val := by omega
          simp [heq]
        rw [hL, hR] at hidx
        exact hidx
      have hvEq : vA = vK := (vxor_eq_zero_iff vA vK).mp hsum
      have hvA_mem : A.mem vA := span_mem_of_basis hBA.2.1 ⟨cA, rfl⟩
      have hvK_B : B.mem vK := span_mem_of_basis hBK_B ⟨cK, rfl⟩
      have hvK_I : (interSubspace A B).mem vK := ⟨hvEq ▸ hvA_mem, hvK_B⟩
      have hcK0 : ∀ j : Fin t, cK j = false := hBK_disj cK hvK_I
      have hvK0 : vK = vzero := by
        have : cK = fun _ => false := funext hcK0
        simp only [vK, this]; exact vcomb_zero BK
      have hvA0 : vA = vzero := hvEq.trans hvK0
      by_cases hi : i.val < dim A
      · exact hBA.1 cA hvA0 ⟨i.val, hi⟩
      · have hidx_eq : i = ⟨dim A + (i.val - dim A), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx_eq]
        exact hcK0 ⟨i.val - dim A, by omega⟩
    · intro i
      by_cases hi : i.val < dim A
      · simp only [BC, hi, ↓reduceDIte]
        exact ⟨BA ⟨i.val, hi⟩, vzero, hBA.2.1 _, B.zero_mem, (vxor_zero_right _).symm⟩
      · simp only [BC, hi, ↓reduceDIte]
        exact ⟨vzero, BK ⟨i.val - dim A, by omega⟩, A.zero_mem, hBK_B _, (vxor_zero_left _).symm⟩
    · rintro _ ⟨a, b, ha, hb, rfl⟩
      obtain ⟨ab, cK, hab, rfl⟩ := hspanB b hb
      have ha' : A.mem (vxor a ab) := A.add_mem ha hab.1
      obtain ⟨cA, hcA⟩ := hBA.2.2 _ ha'
      refine ⟨fun i => if h : i.val < dim A then cA ⟨i.val, h⟩ else cK ⟨i.val - dim A, by omega⟩, ?_⟩
      funext idx
      simp only [vcomb]
      rw [xorFin_add]
      have hL : xorFin (dim A) (fun j => (if h : j.val < dim A then cA ⟨j.val, h⟩ else cK ⟨j.val - dim A, by omega⟩) && BC ⟨j.val, by omega⟩ idx) = vxor a ab idx := by
        rw [hcA]; apply xorFin_congr; intro j; simp [BC, j.isLt]
      have hR : xorFin t (fun j => (if h : dim A + j.val < dim A then cA ⟨dim A + j.val, h⟩ else cK ⟨dim A + j.val - dim A, by omega⟩) && BC ⟨dim A + j.val, by omega⟩ idx) = vcomb cK BK idx := by
        apply xorFin_congr; intro j
        have hnot : ¬ (dim A + j.val < dim A) := by omega
        have heq : dim A + j.val - dim A = j.val := by omega
        simp [BC, hnot, heq]
      rw [hL, hR]
      simp only [vxor, Bool.xor_assoc]
  rw [dim_eq_of_isBasis hBC_bas]
  omega

theorem dim_inter_ge {N : Nat} (A B : Subspace N) :
    dim A + dim B ≤ dim (interSubspace A B) + N := by
  have h1 := dim_inter_add_dim_sum A B
  have h2 := dim_le (sumSubspace A B)
  omega

theorem dim_span_le {N k : Nat} (B : Fin k → Vec N) : dim (spanSubspace B) ≤ k := by
  obtain ⟨Bs, hBs⟩ := exists_basis_dim (spanSubspace B)
  exact linIndep_le_span hBs.1 (fun i => hBs.2.1 i)

/-! #### Matrix Operations, Outer Products, and Matrix Rank -/

/-- Rank-1 outer product `u v^T` as a flattened vector in `Vec (n * p)`. -/
def outerMat {n p : Nat} (u : Vec n) (v : Vec p) : Vec (n * p) :=
  flatMat (fun i j => u i && v j)

theorem unflatMat_outerMat {n p : Nat} (u : Vec n) (v : Vec p) (i : Fin n) (j : Fin p) :
    unflatMat (outerMat u v) i j = (u i && v j) := by
  simp [outerMat, unflatMat_flatMat]

theorem vdot_flatMat {n p : Nat} (A B : Mat n p) :
    vdot (flatMat A) (flatMat B) =
      xorFin n (fun i => xorFin p (fun j => A i j && B i j)) := by
  unfold vdot
  rw [xorFin_mul]
  apply xorFin_congr; intro i
  apply xorFin_congr; intro j
  simp [flatMat]
  have hdiv : (i.val * p + j.val) / p = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt),
        Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  simp [hdiv, Nat.mod_eq_of_lt j.isLt]

theorem vdot_unflatMat {n p : Nat} (u v : Vec (n * p)) :
    vdot u v = xorFin n (fun i => vdot (unflatMat u i) (unflatMat v i)) := by
  have h := vdot_flatMat (unflatMat u) (unflatMat v)
  rw [flatMat_unflatMat, flatMat_unflatMat] at h
  exact h

theorem vdot_outerMat_left {n p : Nat} (u : Vec n) (v : Vec p) (M : Vec (n * p)) :
    vdot (outerMat u v) M = vdot u (matMulVec (unflatMat M) v) := by
  rw [vdot_unflatMat]
  apply xorFin_congr; intro i
  simp only [unflatMat_outerMat, matMulVec, vdot]
  rw [← xorFin_and_left]
  apply xorFin_congr; intro j
  cases u i <;> cases v j <;> cases unflatMat M i j <;> rfl

theorem vdot_outerMat_right {n p : Nat} (M : Vec (n * p)) (u : Vec n) (v : Vec p) :
    vdot M (outerMat u v) = vdot u (matMulVec (unflatMat M) v) := by
  rw [vdot_comm]; exact vdot_outerMat_left u v M

/-- Left multiplication of a matrix `M : Mat n p` by a row vector `u : Vec n`: `u^T M : Vec p`. -/
def vecMulMat {n p : Nat} (u : Vec n) (M : Mat n p) : Vec p :=
  fun j => xorFin n (fun i => u i && M i j)

theorem vecMulMat_xor_left {n p : Nat} (u1 u2 : Vec n) (M : Mat n p) :
    vecMulMat (vxor u1 u2) M = vxor (vecMulMat u1 M) (vecMulMat u2 M) := by
  funext j; simp only [vecMulMat, vxor]
  rw [← xorFin_xor]
  apply xorFin_congr; intro i
  cases u1 i <;> cases u2 i <;> cases M i j <;> rfl

theorem vecMulMat_xor_right {n p : Nat} (u : Vec n) (M1 M2 : Mat n p) :
    vecMulMat u (fun i j => xor (M1 i j) (M2 i j)) = vxor (vecMulMat u M1) (vecMulMat u M2) := by
  funext j; simp only [vecMulMat, vxor]
  rw [← xorFin_xor]
  apply xorFin_congr; intro i
  cases u i <;> cases M1 i j <;> cases M2 i j <;> rfl

theorem vdot_vecMulMat {n p : Nat} (u : Vec n) (M : Mat n p) (v : Vec p) :
    vdot (vecMulMat u M) v = vdot u (matMulVec M v) := by
  simp only [vdot, vecMulMat, matMulVec]
  rw [xorFin_congr (fun j => (xorFin_and_right n (fun i => u i && M i j) (v j)).symm)]
  rw [xorFin_comm]
  apply xorFin_congr; intro i
  rw [← xorFin_and_left]
  apply xorFin_congr; intro j
  cases u i <;> cases M i j <;> cases v j <;> rfl

theorem vecMulMat_vbasis {n p : Nat} (i0 : Fin n) (M : Mat n p) :
    vecMulMat (vbasis i0) M = M i0 := by
  funext j; simp only [vecMulMat, vbasis]
  rw [xorFin_single i0 _ (fun i hi => by simp [hi.symm])]
  simp

theorem matMulVec_vbasis {n p : Nat} (M : Mat n p) (j0 : Fin p) :
    matMulVec M (vbasis j0) = fun i => M i j0 := by
  funext i; simp only [matMulVec, vdot_vbasis_right]

/-- Row space of a single matrix `M ∈ Vec (n * p)`. -/
def matRowSpace {n p : Nat} (M : Vec (n * p)) : Subspace p :=
  imOf (fullSpace n) (fun u => vecMulMat u (unflatMat M))
    (fun u1 u2 => vecMulMat_xor_left u1 u2 (unflatMat M))

/-- Column space of a single matrix `M ∈ Vec (n * p)`. -/
def matColSpace {n p : Nat} (M : Vec (n * p)) : Subspace n :=
  imOf (fullSpace p) (fun v => matMulVec (unflatMat M) v)
    (fun v1 v2 => matMulVec_xor_right (unflatMat M) v1 v2)

/-- Rank of a single matrix `M ∈ Vec (n * p)` (dimension of its row space). -/
noncomputable def matRank {n p : Nat} (M : Vec (n * p)) : Nat := dim (matRowSpace M)

/-- Left kernel `{u : Vec n | u^T M = 0}` of a single matrix `M`. -/
def matKerLeft {n p : Nat} (M : Vec (n * p)) : Subspace n :=
  kerIn (fullSpace n) (fun u => vecMulMat u (unflatMat M))
    (fun u1 u2 => vecMulMat_xor_left u1 u2 (unflatMat M))

/-- Right kernel `{v : Vec p | M v = 0}` of a single matrix `M`. -/
def matKerRight {n p : Nat} (M : Vec (n * p)) : Subspace p :=
  kerIn (fullSpace p) (fun v => matMulVec (unflatMat M) v)
    (fun v1 v2 => matMulVec_xor_right (unflatMat M) v1 v2)

theorem matKerLeft_eq_perp_colSpace {n p : Nat} (M : Vec (n * p)) :
    ∀ u, (matKerLeft M).mem u ↔ (perpSubspace (matColSpace M)).mem u := by
  intro u
  constructor
  · rintro ⟨_, hu⟩ _ ⟨v, _, rfl⟩
    dsimp only at hu
    rw [vdot_comm, ← vdot_vecMulMat, hu, vdot_zero_left]
  · intro hu
    refine ⟨trivial, funext fun j => ?_⟩
    have hj := hu (matMulVec (unflatMat M) (vbasis j)) ⟨vbasis j, trivial, rfl⟩
    rw [vdot_comm, ← vdot_vecMulMat, vdot_vbasis_right] at hj
    exact hj

theorem matKerRight_eq_perp_rowSpace {n p : Nat} (M : Vec (n * p)) :
    ∀ v, (matKerRight M).mem v ↔ (perpSubspace (matRowSpace M)).mem v := by
  intro v
  constructor
  · rintro ⟨_, hv⟩ _ ⟨u, _, rfl⟩
    dsimp only at hv
    rw [vdot_vecMulMat, hv, vdot_zero_right]
  · intro hv
    refine ⟨trivial, funext fun i => ?_⟩
    have hi := hv (vecMulMat (vbasis i) (unflatMat M)) ⟨vbasis i, trivial, rfl⟩
    rw [vdot_vecMulMat, vdot_vbasis_left] at hi
    exact hi

theorem dim_matKerLeft_add_rank {n p : Nat} (M : Vec (n * p)) :
    dim (matKerLeft M) + matRank M = n := by
  have hrn := rank_nullity (fullSpace n) (fun u => vecMulMat u (unflatMat M))
    (fun u1 u2 => vecMulMat_xor_left u1 u2 (unflatMat M))
  rw [dim_fullSpace] at hrn
  exact hrn.symm

theorem dim_matColSpace_eq_rank {n p : Nat} (M : Vec (n * p)) :
    dim (matColSpace M) = matRank M := by
  have h1 := dim_matKerLeft_add_rank M
  have h2 := dim_perpSubspace (matColSpace M)
  have h3 : dim (matKerLeft M) = dim (perpSubspace (matColSpace M)) :=
    dim_eq_of_mem_iff (matKerLeft_eq_perp_colSpace M)
  omega

theorem dim_matKerRight_add_rank {n p : Nat} (M : Vec (n * p)) :
    dim (matKerRight M) + matRank M = p := by
  have hrn := rank_nullity (fullSpace p) (fun v => matMulVec (unflatMat M) v)
    (fun v1 v2 => matMulVec_xor_right (unflatMat M) v1 v2)
  rw [dim_fullSpace] at hrn
  change p = dim (matKerRight M) + dim (matColSpace M) at hrn
  rw [dim_matColSpace_eq_rank] at hrn
  exact hrn.symm

theorem matRank_le_left {n p : Nat} (M : Vec (n * p)) : matRank M ≤ n := by
  have := dim_matKerLeft_add_rank M; omega

theorem matRank_le_right {n p : Nat} (M : Vec (n * p)) : matRank M ≤ p := by
  have := dim_matKerRight_add_rank M; omega

theorem matRank_eq_zero_iff {n p : Nat} (M : Vec (n * p)) :
    matRank M = 0 ↔ M = vzero := by
  constructor
  · intro h0
    have hker : dim (matKerLeft M) = n := by have := dim_matKerLeft_add_rank M; omega
    have hall : ∀ u, (matKerLeft M).mem u := fun u =>
      (mem_iff_of_sub_dim_eq (G := matKerLeft M) (W := fullSpace n) (fun _ _ => trivial)
        (by rw [hker, dim_fullSpace]) u).mpr trivial
    rw [← flatMat_unflatMat M]
    have hM : unflatMat M = fun _ _ => false := by
      funext i j
      have hi : vecMulMat (vbasis i) (unflatMat M) = vzero := (hall (vbasis i)).2
      rw [vecMulMat_vbasis] at hi
      exact congrFun hi j
    rw [hM]; funext idx; simp [flatMat, vzero]
  · rintro rfl
    apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
    refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    refine ⟨fun i => i.elim0, funext fun j => ?_⟩
    simp [vcomb, xorFin, vecMulMat, unflatMat_zero, Bool.and_false, xorFin_zero]

theorem matRank_transpose {n p : Nat} (M : Vec (n * p)) :
    matRank (matTransposeVec M) = matRank M := by
  rw [← dim_matColSpace_eq_rank M]
  apply dim_eq_of_mem_iff
  intro w
  constructor
  · rintro ⟨v, _, rfl⟩
    refine ⟨v, trivial, funext fun i => ?_⟩
    simp only [matMulVec, vecMulMat, matTransposeVec, unflatMat_flatMat, vdot]
    apply xorFin_congr; intro j; exact Bool.and_comm _ _
  · rintro ⟨v, _, rfl⟩
    refine ⟨v, trivial, funext fun i => ?_⟩
    simp only [matMulVec, vecMulMat, matTransposeVec, unflatMat_flatMat, vdot]
    apply xorFin_congr; intro j; exact Bool.and_comm _ _

theorem matRank_add_le {n p : Nat} (M1 M2 : Vec (n * p)) :
    matRank (vxor M1 M2) ≤ matRank M1 + matRank M2 := by
  have hsub : ∀ w, (matRowSpace (vxor M1 M2)).mem w →
      (sumSubspace (matRowSpace M1) (matRowSpace M2)).mem w := by
    rintro _ ⟨u, _, rfl⟩
    refine ⟨vecMulMat u (unflatMat M1), vecMulMat u (unflatMat M2), ⟨u, trivial, rfl⟩, ⟨u, trivial, rfl⟩, ?_⟩
    have hx : unflatMat (vxor M1 M2) = fun i j => xor (unflatMat M1 i j) (unflatMat M2 i j) := by
      funext i j; exact unflatMat_xor M1 M2 i j
    change vecMulMat u (unflatMat (vxor M1 M2)) = _
    rw [hx, vecMulMat_xor_right]
  have hle := dim_mono hsub
  have hsum := dim_inter_add_dim_sum (matRowSpace M1) (matRowSpace M2)
  change matRank (vxor M1 M2) ≤ dim (sumSubspace (matRowSpace M1) (matRowSpace M2)) at hle
  change dim (interSubspace _ _) + dim (sumSubspace _ _) = matRank M1 + matRank M2 at hsum
  omega

theorem matRank_outer_le_one {n p : Nat} (u : Vec n) (v : Vec p) :
    matRank (outerMat u v) ≤ 1 := by
  have hsub : ∀ w, (matRowSpace (outerMat u v)).mem w → (spanSubspace (fun _ : Fin 1 => v)).mem w := by
    rintro _ ⟨x, _, rfl⟩
    refine ⟨fun _ => vdot x u, funext fun j => ?_⟩
    simp only [vcomb, xorFin, Bool.xor_false, vecMulMat, unflatMat_outerMat, vdot]
    rw [← xorFin_and_right]
    apply xorFin_congr; intro i
    cases x i <;> cases u i <;> cases v j <;> rfl
  exact Nat.le_trans (dim_mono hsub) (dim_span_le _)

theorem matRank_le_of_rows_sub {n p : Nat} (M : Vec (n * p)) (U : Subspace n)
    (hU : ∀ u, U.mem u → (matKerLeft M).mem u) :
    matRank M ≤ n - dim U := by
  have hle := dim_mono hU
  have hr := dim_matKerLeft_add_rank M
  omega

theorem matRank_le_of_cols_sub {n p : Nat} (M : Vec (n * p)) (K : Subspace p)
    (hK : ∀ v, K.mem v → (matKerRight M).mem v) :
    matRank M ≤ p - dim K := by
  have hle := dim_mono hK
  have hr := dim_matKerRight_add_rank M
  omega

/-! #### Matrix Multiplication & Invertible `GL_n × GL_p` Basis Changes -/

def matMulMat {a b c : Nat} (X : Mat a b) (Y : Mat b c) : Mat a c :=
  fun i j => xorFin b (fun t => X i t && Y t j)

def matTrans {a b : Nat} (X : Mat a b) : Mat b a := fun i j => X j i

def idMat (n : Nat) : Mat n n := fun i j => decide (i = j)

theorem matMulMat_assoc {a b c d : Nat} (X : Mat a b) (Y : Mat b c) (Z : Mat c d) :
    matMulMat (matMulMat X Y) Z = matMulMat X (matMulMat Y Z) := by
  funext i l; simp only [matMulMat]
  rw [xorFin_congr (fun s => (xorFin_and_right b (fun t => X i t && Y t s) (Z s l)).symm)]
  rw [xorFin_comm]
  apply xorFin_congr; intro t
  rw [← xorFin_and_left]
  apply xorFin_congr; intro s
  cases X i t <;> cases Y t s <;> cases Z s l <;> rfl

theorem matMulMat_id_left {a b : Nat} (X : Mat a b) : matMulMat (idMat a) X = X := by
  funext i j; simp only [matMulMat, idMat]
  rw [xorFin_single i _ (fun t ht => by simp [ht.symm])]
  simp

theorem matMulMat_id_right {a b : Nat} (X : Mat a b) : matMulMat X (idMat b) = X := by
  funext i j; simp only [matMulMat, idMat]
  rw [xorFin_single j _ (fun t ht => by simp [ht])]
  simp

theorem matTrans_matMulMat {a b c : Nat} (X : Mat a b) (Y : Mat b c) :
    matTrans (matMulMat X Y) = matMulMat (matTrans Y) (matTrans X) := by
  funext j i; simp only [matTrans, matMulMat]
  apply xorFin_congr; intro t; exact Bool.and_comm _ _

theorem matMulVec_matMulMat {a b c : Nat} (X : Mat a b) (Y : Mat b c) (v : Vec c) :
    matMulVec (matMulMat X Y) v = matMulVec X (matMulVec Y v) := by
  funext i; simp only [matMulVec, matMulMat, vdot]
  rw [xorFin_congr (fun j => (xorFin_and_right b (fun t => X i t && Y t j) (v j)).symm)]
  rw [xorFin_comm]
  apply xorFin_congr; intro t
  rw [← xorFin_and_left]
  apply xorFin_congr; intro j
  cases X i t <;> cases Y t j <;> cases v j <;> rfl

theorem vecMulMat_matMulMat {a b c : Nat} (u : Vec a) (X : Mat a b) (Y : Mat b c) :
    vecMulMat u (matMulMat X Y) = vecMulMat (vecMulMat u X) Y := by
  funext j; simp only [vecMulMat, matMulMat]
  rw [xorFin_congr (fun t => (xorFin_and_right a (fun i => u i && X i t) (Y t j)).symm)]
  rw [xorFin_comm]
  apply xorFin_congr; intro i
  rw [← xorFin_and_left]
  apply xorFin_congr; intro t
  cases u i <;> cases X i t <;> cases Y t j <;> rfl

structure InvMat (n : Nat) where
  mat : Mat n n
  inv : Mat n n
  mul_inv : matMulMat mat inv = idMat n
  inv_mul : matMulMat inv mat = idMat n

def InvMat.trans {n : Nat} (P : InvMat n) : InvMat n where
  mat := matTrans P.mat
  inv := matTrans P.inv
  mul_inv := by rw [← matTrans_matMulMat, P.inv_mul]; funext i j; simp [matTrans, idMat, eq_comm]
  inv_mul := by rw [← matTrans_matMulMat, P.mul_inv]; funext i j; simp [matTrans, idMat, eq_comm]

def InvMat.symm {n : Nat} (P : InvMat n) : InvMat n where
  mat := P.inv
  inv := P.mat
  mul_inv := P.inv_mul
  inv_mul := P.mul_inv

/-- Build an invertible `n × n` matrix whose rows are any basis `B : Fin n → Vec n` of `fullSpace n`. -/
theorem invMat_of_basis {n : Nat} (B : Fin n → Vec n) (hli : LinIndep B) :
    ∃ P : InvMat n, ∀ i : Fin n, P.mat i = B i := by
  obtain ⟨_, D, hD⟩ := dual_basis_and_le B hli
  let M : Mat n n := fun i j => B i j
  let Minv : Mat n n := fun j k => D k j
  have h1 : matMulMat M Minv = idMat n := by
    funext i k; simp only [matMulMat, M, Minv, idMat]
    change vdot (B i) (D k) = decide (i = k)
    exact hD i k
  have hB_bas : IsBasis (fullSpace n) B := by
    refine ⟨hli, fun _ => trivial, fun v _ => ?_⟩
    have hsp := mem_iff_of_sub_dim_eq (G := spanSubspace B) (W := fullSpace n) (fun _ _ => trivial)
      (by
        have hbas : IsBasis (spanSubspace B) B := ⟨hli, fun i => ⟨vbasis i, (vcomb_basis i B).symm⟩, fun _ h => h⟩
        rw [dim_eq_of_isBasis hbas, dim_fullSpace]) v
    exact hsp.mpr trivial
  have h2 : matMulMat Minv M = idMat n := by
    funext j1 j2
    have hrow : vecMulMat (vbasis j1) (matMulMat Minv M) = vecMulMat (vbasis j1) (idMat n) := by
      obtain ⟨c, hc⟩ := hB_bas.2.2 (vbasis j1) trivial
      rw [hc]
      have hB_eq : ∀ i, vecMulMat (B i) (matMulMat Minv M) = B i := fun i => by
        change vecMulMat (M i) (matMulMat Minv M) = M i
        rw [← vecMulMat_vbasis i M, ← vecMulMat_matMulMat, ← matMulMat_assoc, h1, matMulMat_id_left, vecMulMat_vbasis]
      have hlin : ∀ (a : Fin n → Bool) (X : Mat n n),
          vecMulMat (vcomb a B) X = vcomb a (fun i => vecMulMat (B i) X) := fun a X => by
        funext l; simp only [vecMulMat, vcomb]
        rw [xorFin_congr (fun t => (xorFin_and_right n (fun i => a i && B i t) (X t l)).symm)]
        rw [xorFin_comm]
        apply xorFin_congr; intro i
        rw [← xorFin_and_left]
        apply xorFin_congr; intro t
        cases a i <;> cases B i t <;> cases X t l <;> rfl
      rw [hlin c (matMulMat Minv M), hlin c (idMat n)]
      congr 1; funext i; rw [hB_eq i]
      funext l; simp only [vecMulMat, idMat]
      rw [xorFin_single l _ (fun t ht => by simp [ht])]; simp
    have h := congrFun hrow j2
    simpa [vecMulMat_vbasis] using h
  exact ⟨⟨M, Minv, h1, h2⟩, fun _ => rfl⟩

/-- Extend any linearly independent `k`-tuple `u : Fin k → Vec n` to an invertible `n × n` matrix
    whose first `k` rows are `u 0, …, u (k-1)`. -/
theorem invMat_extending {n k : Nat} (u : Fin k → Vec n) (hli : LinIndep u) :
    ∃ P : InvMat n, ∀ i : Fin k, P.mat ⟨i.val, Nat.lt_of_lt_of_le i.isLt (linIndep_le_dim hli)⟩ = u i := by
  have hk : k ≤ n := linIndep_le_dim hli
  obtain ⟨m, B, _, hbas, hext⟩ := extend_to_basis (fullSpace n) (n - k) k (by omega) u hli (fun _ => trivial)
  have hm : m = n := by rw [← dim_fullSpace n]; exact (dim_eq_of_isBasis hbas).symm
  let B' : Fin n → Vec n := fun i => B ⟨i.val, by omega⟩
  have hli' : LinIndep B' := by
    intro c hc i
    let c' : Fin m → Bool := fun j => c ⟨j.val, by omega⟩
    have hc' : vcomb c' B = vzero := by
      funext idx; have h0 := congrFun hc idx
      simp only [vcomb, vzero] at h0 ⊢
      rw [xorFin_cast hm]; exact h0
    exact hbas.1 c' hc' ⟨i.val, by omega⟩
  obtain ⟨P, hP⟩ := invMat_of_basis B' hli'
  refine ⟨P, fun i => ?_⟩
  rw [hP]
  exact hext i

/-- Left-action of `P : Mat n n` on matrix space `Vec (n * p)`: `M ↦ P * M`. -/
def leftAct {n p : Nat} (P : Mat n n) (w : Vec (n * p)) : Vec (n * p) :=
  flatMat (matMulMat P (unflatMat w))

/-- Right-action of `Q : Mat p p` on matrix space `Vec (n * p)`: `M ↦ M * Q`. -/
def rightAct {n p : Nat} (Q : Mat p p) (w : Vec (n * p)) : Vec (n * p) :=
  flatMat (matMulMat (unflatMat w) Q)

theorem leftAct_zero {n p : Nat} (P : Mat n n) : leftAct (p := p) P vzero = vzero := by
  funext idx; simp [leftAct, flatMat, matMulMat, unflatMat_zero, Bool.and_false, xorFin_zero, vzero]

theorem leftAct_xor {n p : Nat} (P : Mat n n) (u v : Vec (n * p)) :
    leftAct P (vxor u v) = vxor (leftAct P u) (leftAct P v) := by
  rw [← flatMat_unflatMat (vxor (leftAct P u) (leftAct P v))]
  unfold leftAct; congr 1; funext i j
  rw [unflatMat_xor, unflatMat_flatMat, unflatMat_flatMat]
  simp only [matMulMat]
  rw [← xorFin_xor]
  apply xorFin_congr; intro t
  rw [unflatMat_xor]
  cases P i t <;> cases unflatMat u t j <;> cases unflatMat v t j <;> rfl

theorem leftAct_comp {n p : Nat} (P1 P2 : Mat n n) (w : Vec (n * p)) :
    leftAct P1 (leftAct P2 w) = leftAct (matMulMat P1 P2) w := by
  unfold leftAct; rw [unflatMat_flatMat, matMulMat_assoc]

theorem leftAct_id {n p : Nat} (w : Vec (n * p)) : leftAct (idMat n) w = w := by
  unfold leftAct; rw [matMulMat_id_left, flatMat_unflatMat]

theorem rightAct_zero {n p : Nat} (Q : Mat p p) : rightAct (n := n) Q vzero = vzero := by
  funext idx; simp [rightAct, flatMat, matMulMat, unflatMat_zero, Bool.false_and, xorFin_zero, vzero]

theorem rightAct_xor {n p : Nat} (Q : Mat p p) (u v : Vec (n * p)) :
    rightAct Q (vxor u v) = vxor (rightAct Q u) (rightAct Q v) := by
  rw [← flatMat_unflatMat (vxor (rightAct Q u) (rightAct Q v))]
  unfold rightAct; congr 1; funext i j
  rw [unflatMat_xor, unflatMat_flatMat, unflatMat_flatMat]
  simp only [matMulMat]
  rw [← xorFin_xor]
  apply xorFin_congr; intro t
  rw [unflatMat_xor]
  cases unflatMat u i t <;> cases unflatMat v i t <;> cases Q t j <;> rfl

theorem rightAct_comp {n p : Nat} (Q1 Q2 : Mat p p) (w : Vec (n * p)) :
    rightAct Q1 (rightAct Q2 w) = rightAct (matMulMat Q2 Q1) w := by
  unfold rightAct; rw [unflatMat_flatMat, matMulMat_assoc]

theorem rightAct_id {n p : Nat} (w : Vec (n * p)) : rightAct (idMat p) w = w := by
  unfold rightAct; rw [matMulMat_id_right, flatMat_unflatMat]

theorem vdot_leftAct_adj {n p : Nat} (P : Mat n n) (u v : Vec (n * p)) :
    vdot (leftAct P u) v = vdot u (leftAct (matTrans P) v) := by
  rw [vdot_unflatMat, vdot_unflatMat]
  simp only [leftAct, unflatMat_flatMat, matMulMat, matTrans, vdot]
  rw [xorFin_congr fun i => xorFin_congr fun j =>
    (xorFin_and_right n (fun t => P i t && unflatMat u t j) (unflatMat v i j)).symm]
  rw [xorFin_congr fun i => xorFin_comm p n _]
  rw [xorFin_comm n n _]
  apply xorFin_congr; intro t
  rw [xorFin_comm n p _]
  apply xorFin_congr; intro j
  rw [← xorFin_and_left]
  apply xorFin_congr; intro i
  cases P i t <;> cases unflatMat u t j <;> cases unflatMat v i j <;> rfl

theorem vdot_rightAct_adj {n p : Nat} (Q : Mat p p) (u v : Vec (n * p)) :
    vdot (rightAct Q u) v = vdot u (rightAct (matTrans Q) v) := by
  rw [vdot_unflatMat, vdot_unflatMat]
  apply xorFin_congr; intro i
  simp only [rightAct, unflatMat_flatMat, matMulMat, matTrans, vdot]
  rw [xorFin_congr (fun j => (xorFin_and_right p (fun t => unflatMat u i t && Q t j) (unflatMat v i j)).symm)]
  rw [xorFin_comm]
  apply xorFin_congr; intro t
  rw [← xorFin_and_left]
  apply xorFin_congr; intro j
  cases unflatMat u i t <;> cases Q t j <;> cases unflatMat v i j <;> rfl

/-- Image of a subspace `W ⊆ Vec (n * p)` under invertible left action `P * ·`. -/
def leftSubspace {n p : Nat} (P : InvMat n) (W : Subspace (n * p)) : Subspace (n * p) where
  mem := fun w => W.mem (leftAct P.inv w)
  zero_mem := by rw [leftAct_zero]; exact W.zero_mem
  add_mem := fun h1 h2 => by rw [leftAct_xor]; exact W.add_mem h1 h2

/-- Image of a subspace `W ⊆ Vec (n * p)` under invertible right action `· * Q`. -/
def rightSubspace {n p : Nat} (Q : InvMat p) (W : Subspace (n * p)) : Subspace (n * p) where
  mem := fun w => W.mem (rightAct Q.inv w)
  zero_mem := by rw [rightAct_zero]; exact W.zero_mem
  add_mem := fun h1 h2 => by rw [rightAct_xor]; exact W.add_mem h1 h2

theorem leftSubspace_mem_iff {n p : Nat} (P : InvMat n) (W : Subspace (n * p)) (w : Vec (n * p)) :
    (leftSubspace P W).mem (leftAct P.mat w) ↔ W.mem w := by
  change W.mem (leftAct P.inv (leftAct P.mat w)) ↔ W.mem w
  rw [leftAct_comp, P.inv_mul, leftAct_id]

theorem rightSubspace_mem_iff {n p : Nat} (Q : InvMat p) (W : Subspace (n * p)) (w : Vec (n * p)) :
    (rightSubspace Q W).mem (rightAct Q.mat w) ↔ W.mem w := by
  change W.mem (rightAct Q.inv (rightAct Q.mat w)) ↔ W.mem w
  rw [rightAct_comp, Q.mul_inv, rightAct_id]

theorem dim_leftSubspace {n p : Nat} (P : InvMat n) (W : Subspace (n * p)) :
    dim (leftSubspace P W) = dim W := by
  have hrn := rank_nullity W (leftAct P.mat) (leftAct_xor P.mat)
  have hker : dim (kerIn W (leftAct P.mat) (leftAct_xor P.mat)) = 0 := by
    apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
    refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun v hv => ⟨fun i => i.elim0, ?_⟩⟩
    have h0 : leftAct P.inv (leftAct P.mat v) = leftAct P.inv vzero := congrArg (leftAct P.inv) hv.2
    rw [leftAct_comp, P.inv_mul, leftAct_id, leftAct_zero] at h0
    rw [h0]; rfl
  have him : dim (imOf W (leftAct P.mat) (leftAct_xor P.mat)) = dim (leftSubspace P W) := by
    apply dim_eq_of_mem_iff; intro w
    constructor
    · rintro ⟨u, hu, rfl⟩; exact (leftSubspace_mem_iff P W u).mpr hu
    · intro hw; refine ⟨leftAct P.inv w, hw, ?_⟩; rw [leftAct_comp, P.mul_inv, leftAct_id]
  omega

theorem dim_rightSubspace {n p : Nat} (Q : InvMat p) (W : Subspace (n * p)) :
    dim (rightSubspace Q W) = dim W := by
  have hrn := rank_nullity W (rightAct Q.mat) (rightAct_xor Q.mat)
  have hker : dim (kerIn W (rightAct Q.mat) (rightAct_xor Q.mat)) = 0 := by
    apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
    refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun v hv => ⟨fun i => i.elim0, ?_⟩⟩
    have h0 : rightAct Q.inv (rightAct Q.mat v) = rightAct Q.inv vzero := congrArg (rightAct Q.inv) hv.2
    rw [rightAct_comp, Q.mul_inv, rightAct_id, rightAct_zero] at h0
    rw [h0]; rfl
  have him : dim (imOf W (rightAct Q.mat) (rightAct_xor Q.mat)) = dim (rightSubspace Q W) := by
    apply dim_eq_of_mem_iff; intro w
    constructor
    · rintro ⟨u, hu, rfl⟩; exact (rightSubspace_mem_iff Q W u).mpr hu
    · intro hw; refine ⟨rightAct Q.inv w, hw, ?_⟩; rw [rightAct_comp, Q.inv_mul, rightAct_id]
  omega

theorem matRank_leftAct {n p : Nat} (P : InvMat n) (M : Vec (n * p)) :
    matRank (leftAct P.mat M) = matRank M := by
  apply dim_eq_of_mem_iff; intro w
  constructor
  · rintro ⟨u, _, rfl⟩
    refine ⟨vecMulMat u P.mat, trivial, ?_⟩
    simp only [leftAct, unflatMat_flatMat, vecMulMat_matMulMat]
  · rintro ⟨u, _, rfl⟩
    refine ⟨vecMulMat u P.inv, trivial, ?_⟩
    simp only [leftAct, unflatMat_flatMat, ← vecMulMat_matMulMat, ← matMulMat_assoc, P.inv_mul, matMulMat_id_left]

theorem matRank_rightAct {n p : Nat} (Q : InvMat p) (M : Vec (n * p)) :
    matRank (rightAct Q.mat M) = matRank M := by
  rw [← dim_matColSpace_eq_rank (rightAct Q.mat M), ← dim_matColSpace_eq_rank M]
  apply dim_eq_of_mem_iff; intro w
  constructor
  · rintro ⟨v, _, rfl⟩
    refine ⟨matMulVec Q.mat v, trivial, ?_⟩
    simp only [rightAct, unflatMat_flatMat, matMulVec_matMulMat]
  · rintro ⟨v, _, rfl⟩
    refine ⟨matMulVec Q.inv v, trivial, ?_⟩
    simp only [rightAct, unflatMat_flatMat, ← matMulVec_matMulMat, matMulMat_assoc, Q.mul_inv, matMulMat_id_right]

theorem perpSubspace_leftSubspace_iff {n p : Nat} (P : InvMat n) (V : Subspace (n * p)) (w : Vec (n * p)) :
    (perpSubspace (leftSubspace P V)).mem w ↔ (leftSubspace P.trans.symm (perpSubspace V)).mem w := by
  constructor
  · intro hw v hv
    have h1 := hw (leftAct P.mat v) ((leftSubspace_mem_iff P V v).mpr hv)
    rw [vdot_leftAct_adj] at h1
    exact h1
  · intro hw u hu
    have h1 : vdot (leftAct P.inv u) (leftAct (matTrans P.mat) w) = false := hw (leftAct P.inv u) hu
    rw [← vdot_leftAct_adj, leftAct_comp, P.mul_inv, leftAct_id] at h1
    exact h1

theorem perpSubspace_rightSubspace_iff {n p : Nat} (Q : InvMat p) (V : Subspace (n * p)) (w : Vec (n * p)) :
    (perpSubspace (rightSubspace Q V)).mem w ↔ (rightSubspace Q.trans.symm (perpSubspace V)).mem w := by
  constructor
  · intro hw v hv
    have h1 := hw (rightAct Q.mat v) ((rightSubspace_mem_iff Q V v).mpr hv)
    rw [vdot_rightAct_adj] at h1
    exact h1
  · intro hw u hu
    have h1 : vdot (rightAct Q.inv u) (rightAct (matTrans Q.mat) w) = false := hw (rightAct Q.inv u) hu
    rw [← vdot_rightAct_adj, rightAct_comp, Q.inv_mul, rightAct_id] at h1
    exact h1

theorem qMat_leftMul {n m p : Nat} (X : Mat n n) (M : Mat n p) (A : Mat n m) (B : Mat m p) :
    qMat M (matMulMat X A, B) = qMat (matMulMat (matTrans X) M) (A, B) := by
  simp only [qMat, matProdEntry, matMulMat, matTrans]
  have h1 : ∀ i c,
      (M i c && xorFin m (fun j => xorFin n (fun t => X i t && A t j) && B j c)) =
      xorFin n (fun t => (X i t && M i c) && xorFin m (fun j => A t j && B j c)) := fun i c => by
    rw [xorFin_congr fun j => (xorFin_and_right n (fun t => X i t && A t j) (B j c)).symm]
    rw [xorFin_comm m n, ← xorFin_and_left]
    apply xorFin_congr; intro t
    rw [← xorFin_and_left, ← xorFin_and_left]
    apply xorFin_congr; intro j
    cases M i c <;> cases X i t <;> cases A t j <;> cases B j c <;> rfl
  rw [xorFin_congr fun i => xorFin_congr fun c => h1 i c]
  rw [xorFin_congr fun i => xorFin_comm p n _, xorFin_comm n n _]
  apply xorFin_congr; intro t
  rw [xorFin_comm n p _]
  apply xorFin_congr; intro c
  rw [← xorFin_and_right]

/-- Unrestricted Boolean circuits for `subspaceFamily W` are invariant under invertible left action `P`! -/
theorem program_leftSubspace {n m p k : Nat} (P : InvMat n) {W : Subspace (n * p)}
    (prog : Program k (rectInputs n m p) (subspaceFamily W)) :
    Program k (rectInputs n m p) (subspaceFamily (leftSubspace P W)) := by
  let s : RectDom n m p → RectDom n m p := fun z => (matMulMat (matTrans P.mat) z.1, z.2)
  have hinputs : ∀ f, rectInputs n m p f → Aff (rectInputs n m p) (pull s f) := by
    rintro f (⟨i, j, rfl⟩ | ⟨j, c, rfl⟩)
    · have heq : pull s (fun z : RectDom n m p => z.1 i j) =
          fun z => xorFin n (fun t => P.mat t i && z.1 t j) := rfl
      rw [heq]
      suffices ∀ (r : Nat) (F : Fin r → Bool) (G : Fin r → Signal (RectDom n m p)),
          (∀ t, Aff (rectInputs n m p) (G t)) →
          Aff (rectInputs n m p) (fun z => xorFin r (fun t => F t && G t z)) from
        this n (fun t => P.mat t i) (fun t z => z.1 t j) (fun t => .base _ (Or.inl ⟨t, j, rfl⟩))
      intro r; induction r with
      | zero => intro _ _ _; exact .konst false
      | succ r ih =>
        intro F G hG
        have hstep : (fun z => xorFin (r + 1) (fun t => F t && G t z)) =
            plus (scale (F ⟨0, Nat.zero_lt_succ r⟩) (G ⟨0, Nat.zero_lt_succ r⟩))
                 (fun z => xorFin r (fun t => F t.succ && G t.succ z)) := by
          funext z; rfl
        rw [hstep]
        apply Aff.add
        · cases F ⟨0, Nat.zero_lt_succ r⟩
          · exact .konst false
          · have hsc : scale true (G ⟨0, Nat.zero_lt_succ r⟩) = G ⟨0, Nat.zero_lt_succ r⟩ :=
              funext fun _ => Bool.true_and _
            rw [hsc]; exact hG ⟨0, Nat.zero_lt_succ r⟩
        · exact ih (fun t => F t.succ) (fun t => G t.succ) (fun t => hG t.succ)
    · exact .base _ (Or.inr ⟨j, c, rfl⟩)
  have hp := programPull prog s hinputs
  apply decode hp
  rintro _ ⟨w, hw, rfl⟩
  have hpull : pull s (qVec (leftAct P.inv w)) = qVec w := by
    funext z
    change qMat (unflatMat (leftAct P.inv w)) (matMulMat (matTrans P.mat) z.1, z.2) = qMat (unflatMat w) (z.1, z.2)
    rw [qMat_leftMul]
    have htr : matTrans (matTrans P.mat) = P.mat := rfl
    rw [htr, leftAct, unflatMat_flatMat, ← matMulMat_assoc, P.mul_inv, matMulMat_id_left]
  rw [← hpull]
  exact .base _ ⟨qVec (leftAct P.inv w), ⟨leftAct P.inv w, hw, rfl⟩, rfl⟩

theorem matTransposeVec_invol {n p : Nat} (w : Vec (n * p)) :
    matTransposeVec (matTransposeVec w) = w := by
  rw [← flatMat_unflatMat w]
  unfold matTransposeVec
  simp only [unflatMat_flatMat]

theorem transposeSubspace_invol {n p : Nat} (W : Subspace (n * p)) :
    ∀ w, (transposeSubspace (transposeSubspace W)).mem w ↔ W.mem w := by
  intro w
  constructor
  · rintro ⟨u, ⟨w', hw', rfl⟩, rfl⟩
    rw [matTransposeVec_invol]; exact hw'
  · intro hw
    exact ⟨matTransposeVec w, ⟨w, hw, rfl⟩, matTransposeVec_invol w⟩

theorem matTransposeVec_rightAct {n p : Nat} (Q : Mat p p) (w : Vec (n * p)) :
    matTransposeVec (rightAct Q w) = leftAct (matTrans Q) (matTransposeVec w) := by
  unfold matTransposeVec rightAct leftAct
  simp only [unflatMat_flatMat]
  congr 1; funext j i
  simp only [matMulMat, matTrans]
  apply xorFin_congr; intro t; exact Bool.and_comm _ _

/-- Unrestricted Boolean circuits for `subspaceFamily W` are invariant under invertible right action `Q`! -/
theorem program_rightSubspace {n m p k : Nat} (Q : InvMat p) {W : Subspace (n * p)}
    (prog : Program k (rectInputs n m p) (subspaceFamily W)) :
    Program k (rectInputs n m p) (subspaceFamily (rightSubspace Q W)) := by
  have h1 := program_leftSubspace Q.trans (program_transpose prog)
  have h2 := program_transpose h1
  apply decode h2
  rintro _ ⟨w, hw, rfl⟩
  refine .base _ ⟨w, ?_, rfl⟩
  refine ⟨matTransposeVec w, ?_, matTransposeVec_invol w⟩
  change (transposeSubspace W).mem (leftAct (matTrans Q.inv) (matTransposeVec w))
  refine ⟨rightAct Q.inv w, hw, ?_⟩
  exact matTransposeVec_rightAct Q.inv w

/-! #### Left Kernel, Left Rank, Left Quotient Elimination, and Exact Dual Peeling -/

/-- Left kernel `{u : Vec n | ∀ M ∈ W, u^T M = 0}` of a matrix subspace `W ⊆ Vec (n * p)`. -/
def kerLeft {n p : Nat} (W : Subspace (n * p)) : Subspace n where
  mem u := ∀ w, W.mem w → vecMulMat u (unflatMat w) = vzero
  zero_mem := fun _ _ => funext fun _ => by simp [vecMulMat, Bool.false_and, xorFin_zero, vzero]
  add_mem hu hv := fun w hw => by rw [vecMulMat_xor_left, hu w hw, hv w hw, vxor_zero_left]

theorem kerLeft_iff_kerRight_transpose {n p : Nat} (W : Subspace (n * p)) (u : Vec n) :
    (kerLeft W).mem u ↔ (kerRight (transposeSubspace W)).mem u := by
  constructor
  · rintro hu _ ⟨w, hw, rfl⟩
    funext c
    have hc := congrFun (hu w hw) c
    simp only [matMulVec, matTransposeVec, unflatMat_flatMat, vdot, vecMulMat, vzero] at hc ⊢
    rw [xorFin_congr fun i => Bool.and_comm _ _]
    exact hc
  · intro hu w hw
    funext c
    have hc := congrFun (hu (matTransposeVec w) ⟨w, hw, rfl⟩) c
    simp only [matMulVec, matTransposeVec, unflatMat_flatMat, vdot, vecMulMat, vzero] at hc ⊢
    rw [xorFin_congr fun i => Bool.and_comm _ _]
    exact hc

/-- Left rank of a matrix subspace `W ⊆ Vec (n * p)`: `n - dim (kerLeft W) = rrank (W^T)`. -/
noncomputable def lrank {n p : Nat} (W : Subspace (n * p)) : Nat :=
  rrank (transposeSubspace W)

theorem lrank_eq_sub_dim_kerLeft {n p : Nat} (W : Subspace (n * p)) :
    lrank W = n - dim (kerLeft W) := by
  unfold lrank rrank
  rw [dim_eq_of_mem_iff (kerLeft_iff_kerRight_transpose W)]

theorem lrank_mono {n p : Nat} {G W : Subspace (n * p)} (hGW : ∀ w, G.mem w → W.mem w) :
    lrank G ≤ lrank W :=
  rrank_mono (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hGW w hw, rfl⟩)

theorem lrank_le {n p : Nat} (W : Subspace (n * p)) : lrank W ≤ n :=
  rrank_le (transposeSubspace W)

theorem dim_transposeSubspace {n p : Nat} (W : Subspace (n * p)) :
    dim (transposeSubspace W) = dim W := by
  have hrn := rank_nullity W matTransposeVec matTransposeVec_xor
  have hker : dim (kerIn W matTransposeVec matTransposeVec_xor) = 0 := by
    apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
    refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun w hw => ⟨fun i => i.elim0, ?_⟩⟩
    have h0 := congrArg matTransposeVec hw.2
    rw [matTransposeVec_invol] at h0
    have hz : matTransposeVec (n := p) (p := n) vzero = vzero := by
      funext idx
      have hp : 0 < p := by cases p with | zero => simp at idx; exact idx.elim0 | succ _ => exact Nat.zero_lt_succ _
      simp [matTransposeVec, flatMat, unflatMat_zero, vzero]
    rw [hz] at h0; rw [h0]; rfl
  have him : dim (imOf W matTransposeVec matTransposeVec_xor) = dim (transposeSubspace W) :=
    dim_eq_of_mem_iff fun _ => Iff.rfl
  omega

/-- Left-rank quotient elimination: reduces a circuit for `W` to `G ⊆ W` eliminating `m * (lrank W - lrank G)` gates. -/
theorem quotient_lrank_elim {n m p k : Nat} {G W : Subspace (n * p)}
    (hGW : ∀ w, G.mem w → W.mem w)
    (prog : Program k (rectInputs n m p) (subspaceFamily W)) :
    ∃ r, k = m * (lrank W - lrank G) + r ∧
         Program r (rectInputs n m p) (subspaceFamily G) := by
  have hsub : ∀ u, (transposeSubspace G).mem u → (transposeSubspace W).mem u := by
    rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hGW w hw, rfl⟩
  obtain ⟨r, hr, progTr⟩ := quotient_rrank_elim (dim (transposeSubspace W) - dim (transposeSubspace G))
    rfl hsub (program_transpose prog)
  refine ⟨r, hr, ?_⟩
  apply decode (program_transpose progTr)
  rintro _ ⟨w, hw, rfl⟩
  exact .base _ ⟨w, (transposeSubspace_invol G w).mpr hw, rfl⟩

theorem lrank_lower {n m p k : Nat} (W : Subspace (n * p))
    (prog : Program k (rectInputs n m p) (subspaceFamily W)) :
    m * lrank W ≤ k :=
  rrank_lower (transposeSubspace W) (program_transpose prog)

/-- Exact dual-space last-gate peeling on `V^⊥`:
    either the last gate was redundant (`Program k` already computes `V^⊥`), OR there is a dual vector
    `D ∉ V` such that `V' = V + span(D)` has `dim V' = dim V + 1` and `Program k` computes `(V')^⊥`. -/
theorem lastCut_perp {n m p k : Nat} (V : Subspace (n * p))
    (prog : Program (k + 1) (rectInputs n m p) (subspaceFamily (perpSubspace V))) :
    Program k (rectInputs n m p) (subspaceFamily (perpSubspace V)) ∨
    ∃ D : Vec (n * p), ¬ V.mem D ∧
      dim (sumSubspace V (spanSubspace (fun _ : Fin 1 => D))) = dim V + 1 ∧
      Program k (rectInputs n m p)
        (subspaceFamily (perpSubspace (sumSubspace V (spanSubspace (fun _ : Fin 1 => D))))) := by
  let W := perpSubspace V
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
  by_cases hex : ∃ i0 : Fin (dim W), cB i0 = true
  · right
    obtain ⟨i0, hi0⟩ := hex
    obtain ⟨D, hD⟩ := vdot_surj_of_linIndep hB.1 cB
    have hD_not_V : ¬ V.mem D := by
      intro hDV
      have h0 : vdot D (B i0) = false := hB.2.1 i0 D hDV
      rw [vdot_comm, hD i0, hi0] at h0
      cases h0
    let S1 := spanSubspace (fun _ : Fin 1 => D)
    let V' := sumSubspace V S1
    have hD_nz : D ≠ vzero := fun h0 => hD_not_V (h0 ▸ V.zero_mem)
    have hdimS1 : dim S1 = 1 := by
      apply dim_eq_of_isBasis (B := fun _ : Fin 1 => D)
      refine ⟨?_, fun _ => ⟨fun _ => true, funext fun idx => by simp [vcomb, xorFin]⟩, fun _ h => h⟩
      intro c hc i
      have h0 : i = 0 := Fin.ext (by omega)
      rw [h0]
      cases hc0 : c 0
      · rfl
      · exfalso; apply hD_nz
        funext idx; have hidx := congrFun hc idx
        simpa [vcomb, xorFin, hc0, vzero] using hidx
    have hdimI : dim (interSubspace V S1) = 0 := by
      apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
      refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun v hv => ⟨fun i => i.elim0, ?_⟩⟩
      obtain ⟨c, rfl⟩ := hv.2
      cases hc0 : c 0
      · funext idx; simp [vcomb, xorFin, hc0]
      · exfalso; apply hD_not_V
        have hEq : vcomb c (fun _ : Fin 1 => D) = D := funext fun idx => by simp [vcomb, xorFin, hc0]
        rw [← hEq]; exact hv.1
    have hdimV' : dim V' = dim V + 1 := by
      have hsum := dim_inter_add_dim_sum V S1
      change dim (interSubspace V S1) + dim V' = dim V + dim S1 at hsum
      omega
    refine ⟨D, hD_not_V, hdimV', ?_⟩
    apply decode pref
    rintro _ ⟨w, hw, rfl⟩
    have hwW : W.mem w := fun v hv => hw v ⟨v, vzero, hv, S1.zero_mem, (vxor_zero_right v).symm⟩
    have hwD : vdot D w = false := hw D ⟨vzero, D, V.zero_mem, ⟨fun _ => true, funext fun idx => by simp [vcomb, xorFin]⟩, (vxor_zero_left D).symm⟩
    obtain ⟨a, rfl⟩ := hB.2.2 w hwW
    have hdot_a : xorFin (dim W) (fun i => a i && cB i) = false := by
      rw [vdot_vcomb_right] at hwD
      rw [xorFin_congr fun i => by rw [vdot_comm, hD i]] at hwD
      exact hwD
    have hq_eq : qVec (vcomb a B) = fun z => xorFin (dim W) (fun i => a i && bB i z) := by
      funext z
      have hlin : ∀ (d : Nat) (coeff : Fin d → Bool) (vecs : Fin d → Vec (n * p)),
          qVec (vcomb coeff vecs) z = xorFin d (fun i => coeff i && qVec (vecs i) z) := by
        intro d; induction d with
        | zero =>
          intro coeff vecs
          have h0 : vcomb coeff vecs = vzero := funext fun _ => rfl
          rw [h0, qVec_zero]; rfl
        | succ d ih =>
          intro coeff vecs
          rw [vcomb_succ, qVec_xor, qVec_vscale]
          simp only [plus, scale, xorFin]
          rw [ih (fun i => coeff i.succ) (fun i => vecs i.succ)]
          rfl
      rw [hlin (dim W) a B]
      have hstep : ∀ i : Fin (dim W),
          (a i && qVec (B i) z) = xor (a i && bB i z) ((a i && cB i) && wGate z) := fun i => by
        rw [hbB_eq i]; simp only [plus, scale]
        cases a i <;> cases bB i z <;> cases cB i <;> cases wGate z <;> rfl
      rw [xorFin_congr hstep, xorFin_xor, xorFin_and_right, hdot_a, Bool.false_and, Bool.xor_false]
    rw [hq_eq]
    suffices ∀ (d : Nat) (coeff : Fin d → Bool) (sigs : Fin d → Signal (RectDom n m p)),
        (∀ i, Aff C (sigs i)) → Aff C (fun z => xorFin d (fun i => coeff i && sigs i z)) from
      this (dim W) a bB hbB_aff
    intro d; induction d with
    | zero => intro _ _ _; exact .konst false
    | succ d ih =>
      intro coeff sigs hsigs
      have hsp : (fun z => xorFin (d + 1) (fun i => coeff i && sigs i z)) =
          plus (scale (coeff 0) (sigs 0)) (fun z => xorFin d (fun i => coeff i.succ && sigs i.succ z)) := by
        funext z; rfl
      rw [hsp]
      apply Aff.add
      · cases coeff 0
        · exact .konst false
        · have hsc : scale true (sigs 0) = sigs 0 := funext fun _ => Bool.true_and _
          rw [hsc]; exact hsigs 0
      · exact ih (fun i => coeff i.succ) (fun i => sigs i.succ) (fun i => hsigs i.succ)
  · left
    have hall : ∀ i : Fin (dim W), cB i = false := fun i => by
      cases hi : cB i
      · rfl
      · exact False.elim (hex ⟨i, hi⟩)
    apply decode pref
    apply aff_subspaceFamily_of_basis hB
    intro i
    have heq : qVec (B i) = bB i := by
      rw [hbB_eq i, hall i]; funext z; simp [plus, scale]
    rw [heq]; exact hbB_aff i

/-! ### Section 2: Rank Invariance, Top-2 Projection, and Unconditional Rectangular Alder–Strassen Breaking -/

theorem rrank_leftSubspace {n p : Nat} (P : InvMat n) (W : Subspace (n * p)) :
    rrank (leftSubspace P W) = rrank W := by
  unfold rrank
  congr 1
  apply dim_eq_of_mem_iff
  intro v
  constructor
  · intro hv w hw
    have h1 := hv (leftAct P.mat w) ((leftSubspace_mem_iff P W w).mpr hw)
    have h2 : matMulVec P.inv (matMulVec (unflatMat (leftAct P.mat w)) v) = matMulVec P.inv vzero :=
      congrArg (matMulVec P.inv) h1
    simp only [leftAct, unflatMat_flatMat, ← matMulVec_matMulMat, ← matMulMat_assoc, P.inv_mul,
      matMulMat_id_left] at h2
    rw [h2]; funext i; exact vdot_zero_right _
  · intro hv u hu
    have h1 := hv (leftAct P.inv u) hu
    have h2 : matMulVec P.mat (matMulVec (unflatMat (leftAct P.inv u)) v) = matMulVec P.mat vzero :=
      congrArg (matMulVec P.mat) h1
    simp only [leftAct, unflatMat_flatMat, ← matMulVec_matMulMat, ← matMulMat_assoc, P.mul_inv,
      matMulMat_id_left] at h2
    rw [h2]; funext i; exact vdot_zero_right _

theorem lrank_leftSubspace {n p : Nat} (P : InvMat n) (W : Subspace (n * p)) :
    lrank (leftSubspace P W) = lrank W := by
  rw [lrank_eq_sub_dim_kerLeft, lrank_eq_sub_dim_kerLeft]
  congr 1
  let f : Vec n → Vec n := fun u => vecMulMat u P.mat
  have hf_lin : ∀ u1 u2, f (vxor u1 u2) = vxor (f u1) (f u2) := fun u1 u2 => vecMulMat_xor_left u1 u2 P.mat
  have hrn := rank_nullity (kerLeft (leftSubspace P W)) f hf_lin
  have hker0 : dim (kerIn (kerLeft (leftSubspace P W)) f hf_lin) = 0 := by
    apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
    refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun u hu => ⟨fun i => i.elim0, ?_⟩⟩
    have h0 : vecMulMat (vecMulMat u P.mat) P.inv = vecMulMat vzero P.inv := congrArg (fun x => vecMulMat x P.inv) hu.2
    rw [← vecMulMat_matMulMat, P.mul_inv] at h0
    have hid : vecMulMat u (idMat n) = u := by
      funext j; simp only [vecMulMat, idMat]
      rw [xorFin_single j _ (fun i hi => by simp [hi])]; simp
    have hz : vecMulMat vzero P.inv = vzero := funext fun j => by simp [vecMulMat, vzero, xorFin_zero]
    rw [hid, hz] at h0; rw [h0]; rfl
  have him : dim (imOf (kerLeft (leftSubspace P W)) f hf_lin) = dim (kerLeft W) := by
    apply dim_eq_of_mem_iff; intro u
    constructor
    · rintro ⟨x, hx, rfl⟩ w hw
      have h1 := hx (leftAct P.mat w) ((leftSubspace_mem_iff P W w).mpr hw)
      simpa [leftAct, unflatMat_flatMat, vecMulMat_matMulMat, f] using h1
    · intro hu
      refine ⟨vecMulMat u P.inv, ?_, ?_⟩
      · intro w hw
        have h1 := hu (leftAct P.inv w) hw
        simpa [leftAct, unflatMat_flatMat, vecMulMat_matMulMat] using h1
      · dsimp only [f]; rw [← vecMulMat_matMulMat, P.inv_mul]
        funext j; simp only [vecMulMat, idMat]
        rw [xorFin_single j _ (fun i hi => by simp [hi])]; simp
  omega

theorem rrank_rightSubspace {n p : Nat} (Q : InvMat p) (W : Subspace (n * p)) :
    rrank (rightSubspace Q W) = rrank W := by
  have htr : ∀ u, (transposeSubspace (rightSubspace Q W)).mem u ↔
      (leftSubspace Q.trans (transposeSubspace W)).mem u := by
    intro u; constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨rightAct Q.inv w, hw, matTransposeVec_rightAct Q.inv w⟩
    · rintro ⟨w, hw, hEq⟩
      refine ⟨rightAct Q.mat w, (rightSubspace_mem_iff Q W w).mpr hw, ?_⟩
      have h1 := congrArg (leftAct (matTrans Q.mat)) hEq
      change leftAct (matTrans Q.mat) (matTransposeVec w) =
        leftAct (matTrans Q.mat) (leftAct (matTrans Q.inv) u) at h1
      rw [leftAct_comp, ← matTrans_matMulMat, Q.inv_mul] at h1
      have hid : matTrans (idMat p) = idMat p := funext fun i => funext fun j => by simp [matTrans, idMat, eq_comm]
      rw [hid, leftAct_id] at h1
      rw [matTransposeVec_rightAct, h1]
  unfold rrank
  congr 1
  have hker_eq : ∀ v, (kerRight (rightSubspace Q W)).mem v ↔
      (kerLeft (transposeSubspace (rightSubspace Q W))).mem v := fun v => by
    rw [kerLeft_iff_kerRight_transpose]
    constructor
    · rintro hv _ ⟨u, ⟨w, hw, rfl⟩, rfl⟩; rw [matTransposeVec_invol]; exact hv w hw
    · intro hv w hw; exact hv w ((transposeSubspace_invol _ w).mpr hw)
  have hker_W : ∀ v, (kerRight W).mem v ↔ (kerLeft (transposeSubspace W)).mem v := fun v => by
    rw [kerLeft_iff_kerRight_transpose]
    constructor
    · rintro hv _ ⟨u, ⟨w, hw, rfl⟩, rfl⟩; rw [matTransposeVec_invol]; exact hv w hw
    · intro hv w hw; exact hv w ((transposeSubspace_invol _ w).mpr hw)
  have hl := lrank_leftSubspace Q.trans (transposeSubspace W)
  rw [lrank_eq_sub_dim_kerLeft, lrank_eq_sub_dim_kerLeft] at hl
  have hdim1 : dim (kerLeft (leftSubspace Q.trans (transposeSubspace W))) =
      dim (kerLeft (transposeSubspace (rightSubspace Q W))) :=
    dim_eq_of_mem_iff fun v => ⟨fun hv u hu => hv u ((htr u).mp hu), fun hv u hu => hv u ((htr u).mpr hu)⟩
  have hdim2 : dim (kerRight (rightSubspace Q W)) = dim (kerLeft (transposeSubspace (rightSubspace Q W))) :=
    dim_eq_of_mem_iff hker_eq
  have hdim3 : dim (kerRight W) = dim (kerLeft (transposeSubspace W)) :=
    dim_eq_of_mem_iff hker_W
  have hle1 := dim_le (kerLeft (transposeSubspace (rightSubspace Q W)))
  have hle2 := dim_le (kerLeft (transposeSubspace W))
  omega

theorem lrank_rightSubspace {n p : Nat} (Q : InvMat p) (W : Subspace (n * p)) :
    lrank (rightSubspace Q W) = lrank W := by
  have htr : ∀ u, (transposeSubspace (rightSubspace Q W)).mem u ↔
      (leftSubspace Q.trans (transposeSubspace W)).mem u := by
    intro u; constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨rightAct Q.inv w, hw, matTransposeVec_rightAct Q.inv w⟩
    · rintro ⟨w, hw, hEq⟩
      refine ⟨rightAct Q.mat w, (rightSubspace_mem_iff Q W w).mpr hw, ?_⟩
      have h1 := congrArg (leftAct (matTrans Q.mat)) hEq
      change leftAct (matTrans Q.mat) (matTransposeVec w) =
        leftAct (matTrans Q.mat) (leftAct (matTrans Q.inv) u) at h1
      rw [leftAct_comp, ← matTrans_matMulMat, Q.inv_mul] at h1
      have hid : matTrans (idMat p) = idMat p := funext fun i => funext fun j => by simp [matTrans, idMat, eq_comm]
      rw [hid, leftAct_id] at h1
      rw [matTransposeVec_rightAct, h1]
  unfold lrank rrank
  congr 1
  have hker_eq : dim (kerRight (transposeSubspace (rightSubspace Q W))) =
      dim (kerRight (leftSubspace Q.trans (transposeSubspace W))) :=
    dim_eq_of_mem_iff fun v => ⟨fun hv u hu => hv u ((htr u).mpr hu), fun hv u hu => hv u ((htr u).mp hu)⟩
  have hr := rrank_leftSubspace Q.trans (transposeSubspace W)
  unfold rrank at hr
  have hle1 := dim_le (kerRight (leftSubspace Q.trans (transposeSubspace W)))
  have hle2 := dim_le (kerRight (transposeSubspace W))
  omega

/-- Fundamental rank-dimension inequality: `dim W ≤ lrank W * rrank W`. -/
theorem dim_le_lrank_mul_rrank {n p : Nat} (W : Subspace (n * p)) :
    dim W ≤ lrank W * rrank W := by
  have hL : ∀ u, (kerLeft W).mem u → (fullSpace n).mem u := fun _ _ => trivial
  have hR : ∀ v, (kerRight W).mem v → (fullSpace p).mem v := fun _ _ => trivial
  obtain ⟨U, _, _, _, hUspan⟩ := subspace_complement hL
  obtain ⟨V, _, _, _, hVspan⟩ := subspace_complement hR
  let a := dim (fullSpace n) - dim (kerLeft W)
  let b := dim (fullSpace p) - dim (kerRight W)
  have ha : a = lrank W := by
    change dim (fullSpace n) - dim (kerLeft W) = lrank W
    rw [lrank_eq_sub_dim_kerLeft, dim_fullSpace]
  have hb : b = rrank W := by
    change dim (fullSpace p) - dim (kerRight W) = rrank W
    unfold rrank; rw [dim_fullSpace]
  let phi : Vec (n * p) → Vec (a * b) := fun w =>
    flatMat (fun (i : Fin a) (j : Fin b) => vdot (U i) (matMulVec (unflatMat w) (V j)))
  have hphi_lin : ∀ w1 w2, phi (vxor w1 w2) = vxor (phi w1) (phi w2) := by
    intro w1 w2
    rw [← flatMat_unflatMat (vxor (phi w1) (phi w2))]
    unfold phi; congr 1; funext i j
    rw [unflatMat_xor, unflatMat_flatMat, unflatMat_flatMat]
    have hx : unflatMat (vxor w1 w2) = fun r c => xor (unflatMat w1 r c) (unflatMat w2 r c) := rfl
    rw [hx, matMulVec_xor_left, vdot_xor_right]
  have hrn := rank_nullity W phi hphi_lin
  have hker0 : dim (kerIn W phi hphi_lin) = 0 := by
    apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
    refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun w ⟨hwW, hphi0⟩ => ⟨fun i => i.elim0, ?_⟩⟩
    have hUV : ∀ (i : Fin a) (j : Fin b), vdot (U i) (matMulVec (unflatMat w) (V j)) = false := by
      intro i j
      have h := congrFun (congrFun (congrArg unflatMat hphi0) i) j
      simpa [phi, unflatMat_flatMat, unflatMat_zero] using h
    have hall_u : ∀ (u : Vec n) (j : Fin b), vdot u (matMulVec (unflatMat w) (V j)) = false := by
      intro u j
      obtain ⟨k, c, hk, rfl⟩ := hUspan u trivial
      rw [vdot_xor_left, ← vdot_vecMulMat, hk w hwW, vdot_zero_left, Bool.false_xor]
      rw [vdot_vcomb_left]
      rw [xorFin_congr fun i => by rw [hUV i j, Bool.and_false], xorFin_zero]
    have hMV0 : ∀ j : Fin b, matMulVec (unflatMat w) (V j) = vzero := fun j => funext fun r => by
      have h := hall_u (vbasis r) j
      rwa [vdot_vbasis_left] at h
    have hall_v : ∀ v : Vec p, matMulVec (unflatMat w) v = vzero := by
      intro v
      obtain ⟨k, c, hk, rfl⟩ := hVspan v trivial
      rw [matMulVec_xor_right, hk w hwW, vxor_zero_left]
      rw [lin_vcomb (matMulVec (unflatMat w)) (matMulVec_xor_right _)]
      have hz : (fun j => matMulVec (unflatMat w) (V j)) = (fun _ => vzero) := funext hMV0
      rw [hz]; funext r; simp [vcomb, vzero, xorFin_zero]
    have hw0 : w = vzero := by
      rw [← flatMat_unflatMat w]
      have hM0 : unflatMat w = fun _ _ => false := funext fun r => funext fun c => by
        have hc := congrFun (hall_v (vbasis c)) r
        simpa [matMulVec, vdot_vbasis_right, vzero] using hc
      rw [hM0]; funext idx; simp [flatMat, vzero]
    rw [hw0]; rfl
  have him_le : dim (imOf W phi hphi_lin) ≤ a * b := dim_le _
  have hab : a * b = lrank W * rrank W := by rw [ha, hb]
  omega

/-- Row-reversal permutation matrix `i ↦ n - 1 - i`. -/
def revInvMat (n : Nat) : InvMat n where
  mat := fun i j => decide (i.val + j.val + 1 = n)
  inv := fun i j => decide (i.val + j.val + 1 = n)
  mul_inv := by
    funext i j; simp only [matMulMat, idMat]
    let t0 : Fin n := ⟨n - 1 - i.val, by omega⟩
    rw [xorFin_single t0 _ (fun t ht => by
      have hne : i.val + t.val + 1 ≠ n := fun h => ht (Fin.ext (by dsimp [t0]; omega))
      simp [hne])]
    have h1 : i.val + t0.val + 1 = n := by dsimp [t0]; omega
    simp only [h1, decide_true, Bool.true_and]
    by_cases hij : i = j
    · subst hij; simp [h1, Nat.add_comm]
    · have hne : t0.val + j.val + 1 ≠ n := fun h => hij (Fin.ext (by dsimp [t0] at h; omega))
      simp [hij, hne]
  inv_mul := by
    funext i j; simp only [matMulMat, idMat]
    let t0 : Fin n := ⟨n - 1 - i.val, by omega⟩
    rw [xorFin_single t0 _ (fun t ht => by
      have hne : i.val + t.val + 1 ≠ n := fun h => ht (Fin.ext (by dsimp [t0]; omega))
      simp [hne])]
    have h1 : i.val + t0.val + 1 = n := by dsimp [t0]; omega
    simp only [h1, decide_true, Bool.true_and]
    by_cases hij : i = j
    · subst hij; simp [h1, Nat.add_comm]
    · have hne : t0.val + j.val + 1 ≠ n := fun h => hij (Fin.ext (by dsimp [t0] at h; omega))
      simp [hij, hne]

def InvMat.mul {n : Nat} (A B : InvMat n) : InvMat n where
  mat := matMulMat A.mat B.mat
  inv := matMulMat B.inv A.inv
  mul_inv := by rw [matMulMat_assoc, ← matMulMat_assoc B.mat, B.mul_inv, matMulMat_id_left, A.mul_inv]
  inv_mul := by rw [matMulMat_assoc, ← matMulMat_assoc A.inv, A.inv_mul, matMulMat_id_left, B.inv_mul]

/-- Extend any linearly independent `k`-tuple to an invertible `n × n` matrix whose LAST `k` rows
    are `u 0, …, u (k-1)` (in reverse order, i.e., `P.mat (n - 1 - i) = u i`). -/
theorem invMat_extending_tail {n k : Nat} (u : Fin k → Vec n) (hli : LinIndep u) :
    ∃ P : InvMat n, ∀ i : Fin k,
      P.mat ⟨n - 1 - i.val, by have := linIndep_le_dim hli; omega⟩ = u i := by
  have hk : k ≤ n := linIndep_le_dim hli
  obtain ⟨P0, hP0⟩ := invMat_extending u hli
  refine ⟨(revInvMat n).mul P0, fun i => funext fun c => ?_⟩
  simp only [InvMat.mul, matMulMat, revInvMat]
  let t0 : Fin n := ⟨i.val, by omega⟩
  rw [xorFin_single t0 _ (fun t ht => by
    have hne : (n - 1 - i.val) + t.val + 1 ≠ n := fun h => ht (Fin.ext (by dsimp [t0]; omega))
    simp [hne])]
  have h1 : (n - 1 - i.val) + t0.val + 1 = n := by dsimp [t0]; omega
  simp only [h1, decide_true, Bool.true_and]
  exact congrFun (hP0 i) c

/-- Put any subspace `K ⊆ kerLeft W` of dimension `n - r` into the bottom `n - r` zero rows
    of `leftSubspace P W`! -/
theorem leftSubspace_vanish_rows {n p r : Nat} {W : Subspace (n * p)} {K : Subspace n}
    (hK : ∀ u, K.mem u → (kerLeft W).mem u) (hdim : dim K = n - r) (hr : r ≤ n) :
    ∃ P : InvMat n, ∀ w, (leftSubspace P W).mem w →
      ∀ i : Fin n, r ≤ i.val → ∀ c : Fin p, unflatMat w i c = false := by
  obtain ⟨Bk, hBk⟩ := exists_basis_dim K
  obtain ⟨P, hP⟩ := invMat_extending_tail Bk hBk.1
  refine ⟨P, fun w hw i hi c => ?_⟩
  have hw' : w = leftAct P.mat (leftAct P.inv w) := by rw [leftAct_comp, P.mul_inv, leftAct_id]
  have hi_lt : n - 1 - i.val < dim K := by omega
  let idx : Fin (dim K) := ⟨n - 1 - i.val, hi_lt⟩
  have hrow : P.mat i = Bk idx := by
    have hEq : (⟨n - 1 - idx.val, by have := linIndep_le_dim hBk.1; omega⟩ : Fin n) = i :=
      Fin.ext (by dsimp [idx]; omega)
    rw [← hEq]; exact hP idx
  have hzero : vecMulMat (P.mat i) (unflatMat (leftAct P.inv w)) = vzero := by
    rw [hrow]; exact hK (Bk idx) (hBk.2.1 idx) (leftAct P.inv w) hw
  have hc := congrFun hzero c
  rw [hw']
  simpa [leftAct, unflatMat_flatMat, matMulMat, vecMulMat, vzero] using hc

/-- Projection of a `W ⊆ F_2^{n × p}` supported on rows `0, 1` onto `F_2^{2 × p}`. -/
def projTop2 {n p : Nat} (hn : 2 ≤ n) (G : Subspace (n * p)) : Subspace (2 * p) where
  mem u := ∃ w, G.mem w ∧ ∀ i : Fin 2, unflatMat u i = unflatMat w ⟨i.val, by omega⟩
  zero_mem := ⟨vzero, G.zero_mem, fun _ => rfl⟩
  add_mem := by
    rintro _ _ ⟨w1, hw1, h1⟩ ⟨w2, hw2, h2⟩
    refine ⟨vxor w1 w2, G.add_mem hw1 hw2, fun i => funext fun c => ?_⟩
    rw [unflatMat_xor, unflatMat_xor, congrFun (h1 i) c, congrFun (h2 i) c]

def dropTop2 {n p : Nat} (hn : 2 ≤ n) (w : Vec (n * p)) : Vec (2 * p) :=
  mat2 (unflatMat w ⟨0, by omega⟩) (unflatMat w ⟨1, by omega⟩)

theorem dropTop2_xor {n p : Nat} (hn : 2 ≤ n) (u v : Vec (n * p)) :
    dropTop2 hn (vxor u v) = vxor (dropTop2 hn u) (dropTop2 hn v) := by
  unfold dropTop2
  rw [mat2_xor]; rfl

theorem dim_projTop2 {n p : Nat} (hn : 2 ≤ n) {G : Subspace (n * p)}
    (hvan : ∀ w, G.mem w → ∀ i : Fin n, 2 ≤ i.val → ∀ c : Fin p, unflatMat w i c = false) :
    dim (projTop2 hn G) = dim G := by
  have hrn := rank_nullity G (dropTop2 hn) (dropTop2_xor hn)
  have hker0 : dim (kerIn G (dropTop2 hn) (dropTop2_xor hn)) = 0 := by
    apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
    refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun w ⟨hwG, h0⟩ => ⟨fun i => i.elim0, ?_⟩⟩
    have hw0 : w = vzero := by
      rw [← flatMat_unflatMat w]
      have hM0 : unflatMat w = fun _ _ => false := funext fun i => funext fun c => by
        by_cases hi : i.val < 2
        · match i, hi with
          | ⟨0, _⟩, _ =>
            have h : unflatMat (dropTop2 hn w) ⟨0, by omega⟩ c = false :=
              congrFun (congrFun (congrArg unflatMat h0) ⟨0, by omega⟩) c
            rw [dropTop2, unflatMat_mat2_0] at h
            exact h
          | ⟨1, _⟩, _ =>
            have h : unflatMat (dropTop2 hn w) ⟨1, by omega⟩ c = false :=
              congrFun (congrFun (congrArg unflatMat h0) ⟨1, by omega⟩) c
            rw [dropTop2, unflatMat_mat2_1] at h
            exact h
          | ⟨k + 2, _⟩, hi => exact False.elim (by dsimp at hi; omega)
        · exact hvan w hwG i (by omega) c
      rw [hM0]; funext idx; simp [flatMat, vzero]
    rw [hw0]; rfl
  have him : dim (imOf G (dropTop2 hn) (dropTop2_xor hn)) = dim (projTop2 hn G) := by
    apply dim_eq_of_mem_iff; intro u
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, hw, fun i => ?_⟩
      match i with
      | ⟨0, _⟩ => exact unflatMat_mat2_0 _ _
      | ⟨1, _⟩ => exact unflatMat_mat2_1 _ _
    · rintro ⟨w, hw, hEq⟩
      refine ⟨w, hw, ?_⟩
      rw [mat2_eq_unflat u]
      unfold dropTop2
      rw [hEq ⟨0, by omega⟩, hEq ⟨1, by omega⟩]
  omega

theorem rrank_projTop2 {n p : Nat} (hn : 2 ≤ n) {G : Subspace (n * p)}
    (hvan : ∀ w, G.mem w → ∀ i : Fin n, 2 ≤ i.val → ∀ c : Fin p, unflatMat w i c = false) :
    rrank (projTop2 hn G) = rrank G := by
  unfold rrank; congr 1
  apply dim_eq_of_mem_iff; intro v
  constructor
  · intro hv w hw
    funext i
    by_cases hi : i.val < 2
    · have h := congrFun (hv (dropTop2 hn w) ⟨w, hw, fun j => by
        match j with
        | ⟨0, _⟩ => exact unflatMat_mat2_0 _ _
        | ⟨1, _⟩ => exact unflatMat_mat2_1 _ _⟩) ⟨i.val, hi⟩
      match i, hi with
      | ⟨0, _⟩, _ =>
        change vdot (unflatMat (dropTop2 hn w) ⟨0, by omega⟩) v = false at h
        rw [dropTop2, unflatMat_mat2_0] at h
        exact h
      | ⟨1, _⟩, _ =>
        change vdot (unflatMat (dropTop2 hn w) ⟨1, by omega⟩) v = false at h
        rw [dropTop2, unflatMat_mat2_1] at h
        exact h
      | ⟨k + 2, _⟩, hi => exact False.elim (by dsimp at hi; omega)
    · simp only [matMulVec, vdot, vzero]
      rw [xorFin_congr (g := fun _ => false) (fun c => by rw [hvan w hw i (by omega) c]; rfl), xorFin_zero]
  · rintro hv u ⟨w, hw, hEq⟩
    funext i
    have h := congrFun (hv w hw) ⟨i.val, by omega⟩
    simpa [matMulVec, hEq i, vzero] using h

/-- Restrict a circuit computing a subspace `G ⊆ F_2^{n × p}` supported on rows `0, 1`
    to a circuit on `RectDom 2 m p` computing `projTop2 hn G`. -/
theorem program_restrict_top2 {n m p k : Nat} (hn : 2 ≤ n) {G : Subspace (n * p)}
    (hvan : ∀ w, G.mem w → ∀ i : Fin n, 2 ≤ i.val → ∀ c : Fin p, unflatMat w i c = false)
    (prog : Program k (rectInputs n m p) (subspaceFamily G)) :
    Program k (rectInputs 2 m p) (subspaceFamily (projTop2 hn G)) := by
  let embed : RectDom 2 m p → RectDom n m p := fun z =>
    (fun i j => if h : i.val < 2 then z.1 ⟨i.val, h⟩ j else false, z.2)
  have hp := programPull prog embed (C := rectInputs 2 m p) (by
    rintro f (⟨i, j, rfl⟩ | ⟨j, c, rfl⟩)
    · by_cases hi : i.val < 2
      · exact .base _ (Or.inl ⟨⟨i.val, hi⟩, j, funext fun z => by simp [pull, embed, hi]⟩)
      · have hz : pull embed (fun z : RectDom n m p => z.1 i j) = fun _ => false :=
          funext fun z => by simp [pull, embed, hi]
        rw [hz]; exact .konst false
    · exact .base _ (Or.inr ⟨j, c, rfl⟩))
  apply decode hp
  rintro _ ⟨u, ⟨w, hw, hEq⟩, rfl⟩
  have hpull : pull embed (qVec w) = qVec u := by
    funext z
    simp only [pull, qVec, qMat, matProdEntry, embed]
    have hsplit : n = 2 + (n - 2) := by omega
    rw [xorFin_cast hsplit, xorFin_add]
    have htail : xorFin (n - 2) (fun t => xorFin p (fun c =>
        unflatMat w ⟨2 + t.val, by omega⟩ c &&
          xorFin m (fun j => (if h : (2 + t.val) < 2 then z.1 ⟨2 + t.val, h⟩ j else false) && z.2 j c))) = false := by
      rw [xorFin_congr (g := fun _ => false) (fun t => by
        rw [xorFin_congr (g := fun _ => false) (fun c => by rw [hvan w hw ⟨2 + t.val, by omega⟩ (by dsimp; omega) c]; rfl),
            xorFin_zero]), xorFin_zero]
    rw [htail, Bool.xor_false]
    apply xorFin_congr; intro i
    apply xorFin_congr; intro c
    rw [hEq i]
    congr 1
    apply xorFin_congr; intro j
    simp [i.isLt]
  rw [← hpull]
  exact .base _ ⟨qVec w, ⟨w, hw, rfl⟩, rfl⟩

/-- **Three-Dimensional Subspace Lower Bound (`3 * m`):**
    Every 3-dimensional subspace `W ⊆ F_2^{n × p}` requires at least `3 * m` AND gates. -/
theorem dim_three_subspace_lower_3m {n m p k : Nat} (W : Subspace (n * p))
    (hdim : dim W = 3)
    (prog : Program k (rectInputs n m p) (subspaceFamily W)) :
    3 * m ≤ k := by
  by_cases hL : 3 ≤ lrank W
  · have h := lrank_lower W prog
    have h1 : 3 * m ≤ m * lrank W := by rw [Nat.mul_comm 3 m]; exact Nat.mul_le_mul_left m hL
    omega
  · by_cases hR : 3 ≤ rrank W
    · have h := rrank_lower W prog
      have h1 : 3 * m ≤ m * rrank W := by rw [Nat.mul_comm 3 m]; exact Nat.mul_le_mul_left m hR
      omega
    · have hprod := dim_le_lrank_mul_rrank W
      have hL2 : lrank W = 2 := Classical.byContradiction fun hne => by
        have hle1 : lrank W ≤ 1 := by omega
        have hle2 : rrank W ≤ 2 := by omega
        have : lrank W * rrank W ≤ 1 * 2 := Nat.mul_le_mul hle1 hle2
        omega
      have hR2 : rrank W = 2 := Classical.byContradiction fun hne => by
        have hle1 : rrank W ≤ 1 := by omega
        have : lrank W * rrank W ≤ 2 * 1 := Nat.mul_le_mul (by omega) hle1
        omega
      have hn : 2 ≤ n := by have := lrank_le W; omega
      have hdimK : dim (kerLeft W) = n - 2 := by
        have := lrank_eq_sub_dim_kerLeft W
        have := dim_le (kerLeft W)
        omega
      obtain ⟨P, hvan⟩ := leftSubspace_vanish_rows (r := 2) (W := W) (K := kerLeft W) (fun _ h => h) hdimK hn
      let W' := leftSubspace P W
      have prog' : Program k (rectInputs n m p) (subspaceFamily W') := program_leftSubspace P prog
      have prog2 : Program k (rectInputs 2 m p) (subspaceFamily (projTop2 hn W')) :=
        program_restrict_top2 hn hvan prog'
      have hdim2 : dim (projTop2 hn W') = 3 := by rw [dim_projTop2 hn hvan, dim_leftSubspace, hdim]
      have hrr2 : rrank (projTop2 hn W') = 2 := by rw [rrank_projTop2 hn hvan, rrank_leftSubspace, hR2]
      have hlb := two_by_p_subspace_elim_lower (projTop2 hn W') (by omega) prog2
      rw [hrr2] at hlb
      exact hlb

/-- **Unconditional Rectangular Alder–Strassen Breaking (`n * p + 3 * m - 3 ≤ k`):**
    For EVERY `n, m, p` with `3 ≤ n * p` and `1 ≤ m`, every unrestricted Boolean XOR–AND circuit
    computing `⟨n, m, p⟩` requires at least `n * p + 3 * m - 3` AND gates. -/
theorem rect_breaks_alder_strassen_np_3m {n m p k : Nat} (hnp : 3 ≤ n * p) (hm : 1 ≤ m)
    (prog : Program k (rectInputs n m p) (rectOutputs n m p)) :
    n * p + 3 * m - 3 ≤ k := by
  have hsub : ∀ (t : Nat) {k : Nat} (W : Subspace (n * p)),
      t + 3 = dim W → Program k (rectInputs n m p) (subspaceFamily W) → t + 3 * m ≤ k := by
    intro t
    induction t with
    | zero =>
      intro k W hd progW
      have h := dim_three_subspace_lower_3m W (by omega) progW
      omega
    | succ t ih =>
      intro k W hd progW
      have hrr_pos : 1 ≤ rrank W := Classical.byContradiction fun h0 => by
        have hr0 : rrank W = 0 := by omega
        have hprod := dim_le_lrank_mul_rrank W
        rw [hr0, Nat.mul_zero] at hprod
        omega
      have hk_pos : 1 ≤ k := by
        have h1 := rrank_lower W progW
        have h2 : 1 ≤ m * rrank W := Nat.mul_pos hm hrr_pos
        omega
      cases k with
      | zero => omega
      | succ k' =>
        obtain ⟨H, _, hdimH, progH⟩ := lastCut_subspace W (by omega) progW
        have hih := ih H (by omega) progH
        omega
  have h0 := hsub (n * p - 3) (fullSpace (n * p)) (by rw [dim_fullSpace]; omega)
    (program_subspace_of_rectOutputs prog)
  omega

/-- Strict breaking margin over Alder–Strassen `(n + n - 1) * m + n - 1` on `⟨n, m, n⟩`:
    strictly greater whenever `(m = 1 ∧ 3 ≤ n)` or `(2 ≤ m ∧ 2 * m ≤ n)`, growing as `Ω(n²)`. -/
theorem rect_breaks_alder_strassen_strict {n m : Nat}
    (h : (m = 1 ∧ 3 ≤ n) ∨ (2 ≤ m ∧ 2 * m ≤ n)) :
    (n + n - 1) * m + n - 1 < n * n + 3 * m - 3 := by
  rcases h with ⟨rfl, hn⟩ | ⟨hm, hn⟩
  · have hmul : 3 * n ≤ n * n := Nat.mul_le_mul_right n hn
    omega
  · have hmul2 : (n + n - 1) * m = 2 * m * n - m := by
      have h1 : (n + n) * m = 2 * m * n := by
        rw [Nat.add_mul, ← Nat.two_mul, Nat.mul_assoc, Nat.mul_comm n m, ← Nat.mul_assoc]
      have h2 : (n + n - 1) * m + m = (n + n) * m := by
        have : n + n - 1 + 1 = n + n := by omega
        rw [← Nat.add_one_mul, this]
      omega
    have hdiff : 2 * m * n + (n - 2 * m) ≤ n * n := by
      calc 2 * m * n + (n - 2 * m)
          ≤ 2 * m * n + (n - 2 * m) * n := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
        _ = (2 * m + (n - 2 * m)) * n := (Nat.add_mul _ _ _).symm
        _ = n * n := by congr 1; omega
    have hpos : m ≤ 2 * m * n := by
      calc m = m * 1 := (Nat.mul_one m).symm
        _ ≤ (2 * m) * n := Nat.mul_le_mul (by omega) (by omega)
    omega

theorem four_by_two_by_four_lower_19 {k : Nat}
    (prog : Program k (rectInputs 4 2 4) (rectOutputs 4 2 4)) : 19 ≤ k :=
  rect_breaks_alder_strassen_np_3m (by omega) (by omega) prog

theorem five_by_two_by_five_lower_28 {k : Nat}
    (prog : Program k (rectInputs 5 2 5) (rectOutputs 5 2 5)) : 28 ≤ k :=
  rect_breaks_alder_strassen_np_3m (by omega) (by omega) prog

theorem six_by_three_by_six_lower_42 {k : Nat}
    (prog : Program k (rectInputs 6 3 6) (rectOutputs 6 3 6)) : 42 ≤ k :=
  rect_breaks_alder_strassen_np_3m (by omega) (by omega) prog

/-! ### Section 3: Generalized `(1, 1)` Mixed `(A, B)` Border Elimination (`mixed_border_elim`) -/

/-- Subspace of matrices in `W ⊆ F_2^{(n'+1) × (p'+1)}` whose last row and last column both vanish. -/
def borderZeroSubspace {n' p' : Nat} (W : Subspace ((n' + 1) * (p' + 1))) :
    Subspace ((n' + 1) * (p' + 1)) where
  mem w := W.mem w ∧
    (∀ c : Fin (p' + 1), unflatMat w ⟨n', Nat.lt_succ_self n'⟩ c = false) ∧
    (∀ r : Fin (n' + 1), unflatMat w r ⟨p', Nat.lt_succ_self p'⟩ = false)
  zero_mem := ⟨W.zero_mem, fun _ => rfl, fun _ => rfl⟩
  add_mem := fun h1 h2 => ⟨W.add_mem h1.1 h2.1,
    fun c => by rw [unflatMat_xor, h1.2.1 c, h2.2.1 c]; rfl,
    fun r => by rw [unflatMat_xor, h1.2.2 r, h2.2.2 r]; rfl⟩

/-- **Generalized `(1, 1)` Mixed `(A, B)` Border Elimination Theorem (`mixed_border_elim`):**
    If `M* ∈ W ⊆ F_2^{(n'+1) × (p'+1)}` has `M*[n', p'] = 0`, nonzero last row, and nonzero
    last column, then simultaneously shifting row `n'` of `A` (`m` private variables) and column
    `p'` of `B` (`m` private variables) eliminates `2 * m` AND gates while preserving the entire
    subspace `borderZeroSubspace W`. -/
theorem mixed_border_elim {n' m p' k : Nat} {W : Subspace ((n' + 1) * (p' + 1))}
    (Mstar : Vec ((n' + 1) * (p' + 1))) (hMstar : W.mem Mstar)
    (hcorner : unflatMat Mstar ⟨n', Nat.lt_succ_self n'⟩ ⟨p', Nat.lt_succ_self p'⟩ = false)
    (hrow : ∃ c1 : Fin (p' + 1), unflatMat Mstar ⟨n', Nat.lt_succ_self n'⟩ c1 = true)
    (hcol : ∃ r1 : Fin (n' + 1), unflatMat Mstar r1 ⟨p', Nat.lt_succ_self p'⟩ = true)
    (prog : Program k (rectInputs (n' + 1) m (p' + 1)) (subspaceFamily W)) :
    ∃ r, k = (m + m) + r ∧
      Program r (rectInputs (n' + 1) m (p' + 1)) (subspaceFamily (borderZeroSubspace W)) := by
  obtain ⟨c1, hc1⟩ := hrow
  obtain ⟨r1, hr1⟩ := hcol
  let r0 : Fin (n' + 1) := ⟨n', Nat.lt_succ_self n'⟩
  let c0 : Fin (p' + 1) := ⟨p', Nat.lt_succ_self p'⟩
  let uA (u : Vec (m + m)) (j : Fin m) : Bool := u ⟨j.val, by omega⟩
  let uB (u : Vec (m + m)) (j : Fin m) : Bool := u ⟨m + j.val, by omega⟩
  let sh : RectDom (n' + 1) m (p' + 1) → Vec (m + m) → RectDom (n' + 1) m (p' + 1) := fun z u =>
    (fun i j => xor (z.1 i j) (decide (i = r0) && uA u j),
     fun j c => xor (z.2 j c) (decide (c = c0) && uB u j))
  let coeff : RectDom (n' + 1) m (p' + 1) → Vec (m + m) := fun z idx =>
    if h : idx.val < m then
      vdot (unflatMat Mstar r0) (z.2 ⟨idx.val, h⟩)
    else
      vdot (fun i => unflatMat Mstar i c0) (fun i => z.1 i ⟨idx.val - m, by omega⟩)
  -- Key identity: how ANY `qVec w` transforms under `sh`!
  have hshift_q : ∀ (w : Vec ((n' + 1) * (p' + 1))) (z : RectDom (n' + 1) m (p' + 1)) (u : Vec (m + m)),
      qVec w (sh z u) =
        xor (qVec w z)
          (xor (xorFin m (fun j => uA u j && vdot (unflatMat w r0) (z.2 j)))
            (xor (xorFin m (fun j => uB u j && vdot (fun i => unflatMat w i c0) (fun i => z.1 i j)))
                 (unflatMat w r0 c0 && xorFin m (fun j => uA u j && uB u j)))) := by
    intro w z u
    simp only [qVec, qMat, matProdEntry, sh]
    have hprod : ∀ (i : Fin (n' + 1)) (c : Fin (p' + 1)) (j : Fin m),
        (xor (z.1 i j) (decide (i = r0) && uA u j) && xor (z.2 j c) (decide (c = c0) && uB u j)) =
        xor (z.1 i j && z.2 j c)
          (xor ((decide (i = r0) && uA u j) && z.2 j c)
            (xor (z.1 i j && (decide (c = c0) && uB u j))
                 ((decide (i = r0) && decide (c = c0)) && (uA u j && uB u j)))) := fun i c j => by
      cases z.1 i j <;> cases z.2 j c <;> cases decide (i = r0) <;>
        cases decide (c = c0) <;> cases uA u j <;> cases uB u j <;> rfl
    rw [xorFin_congr fun i => xorFin_congr fun c => by
      rw [xorFin_congr (hprod i c), xorFin_xor, xorFin_xor, xorFin_xor]]
    have hdist : ∀ (a b1 b2 b3 b4 : Bool),
        (a && xor b1 (xor b2 (xor b3 b4))) =
        xor (a && b1) (xor (a && b2) (xor (a && b3) (a && b4))) := fun a b1 b2 b3 b4 => by
      cases a <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl
    rw [xorFin_congr fun i => xorFin_congr fun c => hdist _ _ _ _ _]
    rw [xorFin_congr fun i => by rw [xorFin_xor, xorFin_xor, xorFin_xor]]
    rw [xorFin_xor, xorFin_xor, xorFin_xor]
    congr 1; congr 1
    · -- Term 1: `uA` term collapses to `i = r0`!
      rw [xorFin_single r0 _ (fun i hi => by
        rw [xorFin_congr (g := fun _ => false) (fun c => by
          rw [xorFin_congr (g := fun _ => false) (fun j => by simp [hi]), xorFin_zero, Bool.and_false]),
          xorFin_zero])]
      rw [xorFin_congr fun c => (xorFin_and_left m (unflatMat w r0 c) _).symm]
      rw [xorFin_comm (p' + 1) m]
      apply xorFin_congr; intro j
      simp only [vdot, ← xorFin_and_left]
      apply xorFin_congr; intro c
      cases unflatMat w r0 c <;> cases uA u j <;> cases z.2 j c <;> simp
    · congr 1
      · -- Term 2: `uB` term collapses to `c = c0`!
        rw [xorFin_congr fun i => xorFin_single c0 _ (fun c hc => by
          rw [xorFin_congr (g := fun _ => false) (fun j => by simp [hc]), xorFin_zero, Bool.and_false])]
        rw [xorFin_congr fun i => (xorFin_and_left m (unflatMat w i c0) _).symm]
        rw [xorFin_comm (n' + 1) m]
        apply xorFin_congr; intro j
        simp only [vdot, ← xorFin_and_left]
        apply xorFin_congr; intro i
        cases unflatMat w i c0 <;> cases z.1 i j <;> cases uB u j <;> simp
      · -- Term 3: bilinear corner term collapses to `(i, c) = (r0, c0)`!
        rw [xorFin_single r0 _ (fun i hi => by
          rw [xorFin_congr (g := fun _ => false) (fun c => by
            rw [xorFin_congr (g := fun _ => false) (fun j => by simp [hi]), xorFin_zero, Bool.and_false]),
            xorFin_zero])]
        rw [xorFin_single c0 _ (fun c hc => by
          rw [xorFin_congr (g := fun _ => false) (fun j => by simp [hc]), xorFin_zero, Bool.and_false])]
        simp only [decide_true, Bool.true_and]
  -- Prepare basis list of `borderZeroSubspace W` for `eliminate_vec`!
  let G := borderZeroSubspace W
  obtain ⟨Bg, hBg⟩ := exists_basis_dim G
  let Glist : List (Signal (RectDom (n' + 1) m (p' + 1))) :=
    (List.finRange (dim G)).map (fun i => qVec (Bg i))
  obtain ⟨r, hr, progG⟩ := eliminate_vec (N := m + m) (qVec Mstar) Glist sh coeff
    (by
      rintro f (⟨i, j, rfl⟩ | ⟨j, c, rfl⟩)
      · refine ⟨if i = r0 then vbasis ⟨j.val, by omega⟩ else vzero, fun z u => ?_⟩
        by_cases hi : i = r0
        · simp only [sh, hi, decide_true, Bool.true_and, ↓reduceIte, vdot_vbasis_left, uA]
        · simp only [sh, hi, decide_false, Bool.false_and, ↓reduceIte, vdot_zero_left, Bool.xor_false]
      · refine ⟨if c = c0 then vbasis ⟨m + j.val, by omega⟩ else vzero, fun z u => ?_⟩
        by_cases hc : c = c0
        · simp only [sh, hc, decide_true, Bool.true_and, ↓reduceIte, vdot_vbasis_left, uB]
        · simp only [sh, hc, decide_false, Bool.false_and, ↓reduceIte, vdot_zero_left, Bool.xor_false])
    (by
      intro target
      let A : Mat (n' + 1) m := fun i j => decide (i = r1) && target ⟨m + j.val, by omega⟩
      let B : Mat m (p' + 1) := fun j c => decide (c = c1) && target ⟨j.val, by omega⟩
      refine ⟨(A, B), funext fun idx => ?_⟩
      dsimp only [coeff]
      by_cases hlt : idx.val < m
      · simp only [hlt, ↓reduceDIte, vdot, B]
        rw [xorFin_single c1 _ (fun c hc => by simp [hc])]
        simp only [decide_true, Bool.true_and]
        have hM : unflatMat Mstar r0 c1 = true := hc1
        rw [hM, Bool.true_and]
      · simp only [hlt, ↓reduceDIte, vdot, A]
        rw [xorFin_single r1 _ (fun i hi => by simp [hi])]
        simp only [decide_true, Bool.true_and]
        have hM : unflatMat Mstar r1 c0 = true := hr1
        have hidx : (⟨m + (idx.val - m), by omega⟩ : Fin (m + m)) = idx := Fin.ext (by dsimp; omega)
        rw [hM, hidx, Bool.true_and])
    (by
      intro z u
      rw [hshift_q Mstar z u, hcorner, Bool.false_and, Bool.xor_false]
      congr 1
      simp only [vdot]; rw [xorFin_add]
      congr 1
      · apply xorFin_congr; intro j
        simp only [coeff, j.isLt, ↓reduceDIte, uA, Bool.and_comm]; rfl
      · apply xorFin_congr; intro j
        have hnot : ¬ (m + j.val < m) := by omega
        have hsub : m + j.val - m = j.val := by omega
        simp only [coeff, hnot, ↓reduceDIte, hsub, uB, Bool.and_comm]; rfl)
    (by
      intro f hf z u
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
      have hgi := hBg.2.1 i
      rw [hshift_q (Bg i) z u]
      have hcor0 : unflatMat (Bg i) r0 c0 = false := hgi.2.1 c0
      have hrow0 : unflatMat (Bg i) r0 = vzero := funext fun c => hgi.2.1 c
      have hcol0 : (fun r => unflatMat (Bg i) r c0) = vzero := funext fun r => hgi.2.2 r
      rw [hcor0, Bool.false_and, Bool.xor_false, hrow0, hcol0]
      simp only [vdot_zero_left, Bool.and_false, xorFin_zero, Bool.xor_false])
    (.base _ ⟨Mstar, hMstar, rfl⟩)
    (by
      intro f hf
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
      exact .base _ ⟨Bg i, (hBg.2.1 i).1, rfl⟩)
    prog
  refine ⟨r, hr, ?_⟩
  apply decode progG
  exact aff_subspaceFamily_of_basis hBg (fun i =>
    .base _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))

/-- Restrict a `borderZeroSubspace W ⊆ F_2^{(n'+1) × (p'+1)}` onto its top-left `n' × p'` corner. -/
def cornerSubspace {n' p' : Nat} (W : Subspace ((n' + 1) * (p' + 1))) : Subspace (n' * p') where
  mem u := ∃ w, (borderZeroSubspace W).mem w ∧
    ∀ (i : Fin n') (c : Fin p'), unflatMat u i c = unflatMat w ⟨i.val, by omega⟩ ⟨c.val, by omega⟩
  zero_mem := ⟨vzero, (borderZeroSubspace W).zero_mem, fun _ _ => rfl⟩
  add_mem := by
    rintro _ _ ⟨w1, hw1, h1⟩ ⟨w2, hw2, h2⟩
    refine ⟨vxor w1 w2, (borderZeroSubspace W).add_mem hw1 hw2, fun i c => ?_⟩
    rw [unflatMat_xor, unflatMat_xor, h1 i c, h2 i c]

theorem program_restrict_corner {n' m p' k : Nat} {W : Subspace ((n' + 1) * (p' + 1))}
    (prog : Program k (rectInputs (n' + 1) m (p' + 1)) (subspaceFamily (borderZeroSubspace W))) :
    Program k (rectInputs n' m p') (subspaceFamily (cornerSubspace W)) := by
  let embed : RectDom n' m p' → RectDom (n' + 1) m (p' + 1) := fun z =>
    (fun i j => if h : i.val < n' then z.1 ⟨i.val, h⟩ j else false,
     fun j c => if h : c.val < p' then z.2 j ⟨c.val, h⟩ else false)
  have hp := programPull prog embed (C := rectInputs n' m p') (by
    rintro f (⟨i, j, rfl⟩ | ⟨j, c, rfl⟩)
    · by_cases hi : i.val < n'
      · exact .base _ (Or.inl ⟨⟨i.val, hi⟩, j, funext fun z => by simp [pull, embed, hi]⟩)
      · have hz : pull embed (fun z : RectDom (n' + 1) m (p' + 1) => z.1 i j) = fun _ => false :=
          funext fun z => by simp [pull, embed, hi]
        rw [hz]; exact .konst false
    · by_cases hc : c.val < p'
      · exact .base _ (Or.inr ⟨j, ⟨c.val, hc⟩, funext fun z => by simp [pull, embed, hc]⟩)
      · have hz : pull embed (fun z : RectDom (n' + 1) m (p' + 1) => z.2 j c) = fun _ => false :=
          funext fun z => by simp [pull, embed, hc]
        rw [hz]; exact .konst false)
  apply decode hp
  rintro _ ⟨u, ⟨w, hw, hEq⟩, rfl⟩
  have hpull : pull embed (qVec w) = qVec u := by
    funext z
    simp only [pull, qVec, qMat, matProdEntry, embed]
    rw [xorFin_last n']
    have hlastRow : xorFin (p' + 1) (fun c => unflatMat w ⟨n', Nat.lt_succ_self n'⟩ c &&
        xorFin m (fun j => (if h : n' < n' then z.1 ⟨n', h⟩ j else false) &&
          (if hc : c.val < p' then z.2 j ⟨c.val, hc⟩ else false))) = false := by
      rw [xorFin_congr (g := fun _ => false) (fun c => by rw [hw.2.1 c]; rfl), xorFin_zero]
    rw [hlastRow, Bool.xor_false]
    apply xorFin_congr; intro i
    rw [xorFin_last p']
    have hlastCol : unflatMat w i.castSucc ⟨p', Nat.lt_succ_self p'⟩ = false := hw.2.2 i.castSucc
    rw [hlastCol, Bool.false_and, Bool.xor_false]
    apply xorFin_congr; intro c
    change (unflatMat w ⟨i.val, by omega⟩ ⟨c.val, by omega⟩ && _) = _
    rw [hEq i c]
    congr 1
    apply xorFin_congr; intro j
    simp [i.isLt, c.isLt]
  rw [← hpull]
  exact .base _ ⟨qVec w, ⟨w, hw, rfl⟩, rfl⟩

/-! ### Section 4: Dual-Rank Collapse Theorem (`dual_rank_collapse_lower`, all `n ≥ 3`, `1 ≤ t ≤ n`) -/

/-- Matrices in `Vec (n * n)` whose every row belongs to a subspace `K ⊆ Vec n`. -/
def rowInSubspace {n : Nat} (K : Subspace n) : Subspace (n * n) where
  mem M := ∀ i : Fin n, K.mem (unflatMat M i)
  zero_mem := fun _ => K.zero_mem
  add_mem := fun h1 h2 i => K.add_mem (h1 i) (h2 i)

theorem matRank_le_of_rowInSubspace {n : Nat} {K : Subspace n} {M : Vec (n * n)}
    (hM : (rowInSubspace K).mem M) : matRank M ≤ dim K := by
  apply dim_mono
  rintro _ ⟨u, _, rfl⟩
  change K.mem (vecMulMat u (unflatMat M))
  have heq : vecMulMat u (unflatMat M) = vcomb u (fun i => unflatMat M i) := rfl
  rw [heq]
  exact span_mem_of_basis hM ⟨u, rfl⟩

theorem perpSubspace_rowInSubspace_iff {n : Nat} (K : Subspace n) (M : Vec (n * n)) :
    (perpSubspace (rowInSubspace K)).mem M ↔ ∀ k : Vec n, K.mem k → matMulVec (unflatMat M) k = vzero := by
  constructor
  · intro hM k hk
    funext i
    have hO : (rowInSubspace K).mem (outerMat (vbasis i) k) := by
      intro r
      have hr : unflatMat (outerMat (vbasis i) k) r = vscale (vbasis i r) k :=
        funext fun c => unflatMat_outerMat (vbasis i) k r c
      rw [hr]
      cases vbasis i r
      · rw [vscale_false]; exact K.zero_mem
      · rw [vscale_true]; exact hk
    have h0 := hM (outerMat (vbasis i) k) hO
    rw [vdot_outerMat_left, vdot_vbasis_left] at h0
    exact h0
  · intro hM L hL
    rw [vdot_unflatMat]
    rw [xorFin_congr (g := fun _ => false) (fun i => by
      have hi := congrFun (hM (unflatMat L i) (hL i)) i
      simp only [matMulVec, vzero] at hi
      rw [vdot_comm]; exact hi)]
    exact xorFin_zero n

theorem outerMat_xor_right {n p : Nat} (u : Vec n) (v1 v2 : Vec p) :
    outerMat u (vxor v1 v2) = vxor (outerMat u v1) (outerMat u v2) := by
  rw [← flatMat_unflatMat (vxor (outerMat u v1) (outerMat u v2))]
  unfold outerMat; congr 1; funext i; funext j
  rw [unflatMat_xor, unflatMat_flatMat, unflatMat_flatMat]
  simp only [vxor]
  cases u i <;> cases v1 j <;> cases v2 j <;> rfl

/-- Matrices of the form `outerMat u v` for a fixed nonzero `u : Vec n`. -/
def leftOuterSubspace {n : Nat} (u : Vec n) : Subspace (n * n) :=
  imOf (fullSpace n) (fun v => outerMat u v) (outerMat_xor_right u)

theorem dim_leftOuterSubspace {n : Nat} {u : Vec n} (hu : u ≠ vzero) :
    dim (leftOuterSubspace u) = n := by
  have hex : ∃ i0 : Fin n, u i0 = true := Classical.byContradiction fun hnone =>
    hu (funext fun i => match hi : u i with | false => rfl | true => False.elim (hnone ⟨i, hi⟩))
  obtain ⟨i0, hi0⟩ := hex
  have hrn := rank_nullity (fullSpace n) (fun v => outerMat u v) (outerMat_xor_right u)
  have hker0 : dim (kerIn (fullSpace n) (fun v => outerMat u v) (outerMat_xor_right u)) = 0 := by
    apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
    refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun v hv => ⟨fun i => i.elim0, ?_⟩⟩
    have hv0 : v = vzero := funext fun j => by
      have h := congrFun (congrFun (congrArg unflatMat hv.2) i0) j
      simp only [unflatMat_outerMat, hi0, Bool.true_and, unflatMat_zero] at h
      exact h
    rw [hv0]; rfl
  rw [dim_fullSpace] at hrn
  change n = dim (kerIn (fullSpace n) (fun v => outerMat u v) (outerMat_xor_right u)) + dim (leftOuterSubspace u) at hrn
  omega

theorem dim_inter_leftOuter_rowIn_le {n : Nat} {u : Vec n} (hu : u ≠ vzero) (K : Subspace n) :
    dim (interSubspace (leftOuterSubspace u) (rowInSubspace K)) ≤ dim K := by
  have hex : ∃ i0 : Fin n, u i0 = true := Classical.byContradiction fun hnone =>
    hu (funext fun i => match hi : u i with | false => rfl | true => False.elim (hnone ⟨i, hi⟩))
  obtain ⟨i0, hi0⟩ := hex
  let pi : Vec (n * n) → Vec n := fun M => unflatMat M i0
  have hpi_lin : ∀ M1 M2, pi (vxor M1 M2) = vxor (pi M1) (pi M2) := fun _ _ => rfl
  let I := interSubspace (leftOuterSubspace u) (rowInSubspace K)
  have hrn := rank_nullity I pi hpi_lin
  have hker0 : dim (kerIn I pi hpi_lin) = 0 := by
    apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
    refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, ?_⟩
    rintro M ⟨⟨⟨v, _, hM⟩, _⟩, h0⟩
    refine ⟨fun i => i.elim0, ?_⟩
    have hv0 : v = vzero := funext fun j => by
      have hj := congrFun h0 j
      rw [← hM] at hj
      simp only [pi, unflatMat_outerMat, hi0, Bool.true_and, vzero] at hj
      exact hj
    rw [← hM, hv0]; funext idx; simp [outerMat, flatMat, vzero, vcomb, xorFin]
  have him_sub : ∀ v, (imOf I pi hpi_lin).mem v → K.mem v := by
    rintro _ ⟨M, ⟨_, hMK⟩, rfl⟩
    exact hMK i0
  have him_le := dim_mono him_sub
  change dim (interSubspace (leftOuterSubspace u) (rowInSubspace K)) =
    dim (kerIn I pi hpi_lin) + dim (imOf I pi hpi_lin) at hrn
  omega

/-- Universal full-`rrank` lemma for `V^⊥` when `dim V ≤ n` and `V` has a hyperplane (or all of `V`)
    with minimum rank `≥ 2` (`n ≥ 3`). -/
theorem rrank_perp_eq_n {n : Nat} (hn : 3 ≤ n) {Vprev V : Subspace (n * n)}
    (hsub : ∀ v, Vprev.mem v → V.mem v) (hdimV : dim V ≤ n)
    (hdimPrev : dim Vprev + 1 = dim V ∨ dim Vprev = dim V)
    (hminPrev : ∀ v, Vprev.mem v → v ≠ vzero → 2 ≤ matRank v) :
    rrank (perpSubspace V) = n := by
  unfold rrank
  have hker0 : ∀ v, (kerRight (perpSubspace V)).mem v → v = vzero := by
    intro v hv
    exact Classical.byContradiction fun hvnz => by
      let Uv : Subspace (n * n) := transposeSubspace (leftOuterSubspace v)
      have hUv_sub : ∀ M, Uv.mem M → V.mem M := by
        rintro _ ⟨_, ⟨u, _, rfl⟩, rfl⟩
        rw [perpSubspace_perp_iff V]
        intro w hw
        have htr : matTransposeVec (outerMat v u) = outerMat u v := by
          unfold matTransposeVec outerMat
          simp only [unflatMat_flatMat]
          congr 1; funext i; funext j; exact Bool.and_comm _ _
        rw [htr, vdot_outerMat_right, hv w hw, vdot_zero_right]
      have hdimUv : dim Uv = n := by rw [dim_transposeSubspace, dim_leftOuterSubspace hvnz]
      have hle := dim_mono hUv_sub
      have hdimEq : dim V = n := by omega
      have hUv_eq : ∀ M, Uv.mem M ↔ V.mem M := mem_iff_of_sub_dim_eq hUv_sub (by omega)
      have hprev_pos : 1 ≤ dim Vprev := by omega
      obtain ⟨Bp, hBp⟩ := exists_basis_dim Vprev
      let M0 := Bp ⟨0, hprev_pos⟩
      have hM0_prev : Vprev.mem M0 := hBp.2.1 ⟨0, hprev_pos⟩
      have hM0_nz : M0 ≠ vzero := fun h0 => by
        have hc := hBp.1 (vbasis ⟨0, hprev_pos⟩) (by rw [vcomb_basis]; exact h0) ⟨0, hprev_pos⟩
        simp [vbasis] at hc
      have hM0_Uv : Uv.mem M0 := (hUv_eq M0).mpr (hsub M0 hM0_prev)
      obtain ⟨_, ⟨u0, _, h1⟩, h2⟩ := hM0_Uv
      have hrk1 : matRank M0 ≤ 1 := by
        rw [← h2, ← h1, matRank_transpose]; exact matRank_outer_le_one v u0
      have hrk2 := hminPrev M0 hM0_prev hM0_nz
      omega
  have hdim0 : dim (kerRight (perpSubspace V)) = 0 := by
    apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
    refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun v hv => ⟨fun i => i.elim0, ?_⟩⟩
    rw [hker0 v hv]; rfl
  rw [hdim0, Nat.sub_zero]

/-- Universal full-`lrank` lemma for `H_K = {M ∈ V^⊥ | ∀ k ∈ K, M k = 0}`:
    whenever `Vprev ⊆ V` has `dim V ≤ dim Vprev + 1`, every nonzero `M ∈ Vprev` has
    `matRank M ≥ n - 1`, and `dim K + 3 ≤ n`, we have `lrank H_K = n`! -/
theorem lrank_zeroCols_eq_n {n : Nat} {Vprev V : Subspace (n * n)} {K : Subspace n}
    (hsub : ∀ v, Vprev.mem v → V.mem v) (hcodim : dim V ≤ dim Vprev + 1)
    (hminPrev : ∀ v, Vprev.mem v → v ≠ vzero → n - 1 ≤ matRank v)
    (hd : dim K + 3 ≤ n) :
    lrank (interSubspace (perpSubspace V) (perpSubspace (rowInSubspace K))) = n := by
  let HK := interSubspace (perpSubspace V) (perpSubspace (rowInSubspace K))
  rw [lrank_eq_sub_dim_kerLeft]
  have hker0 : ∀ u, (kerLeft HK).mem u → u = vzero := by
    intro u hu
    exact Classical.byContradiction fun hunz => by
      have hperpHK : ∀ M, (perpSubspace HK).mem M ↔ (sumSubspace V (rowInSubspace K)).mem M := by
        intro M
        rw [perpSubspace_inter_iff]
        constructor
        · rintro ⟨a, b, ha, hb, rfl⟩
          exact ⟨a, b, (perpSubspace_perp_iff V a).mpr ha, (perpSubspace_perp_iff (rowInSubspace K) b).mpr hb, rfl⟩
        · rintro ⟨a, b, ha, hb, rfl⟩
          exact ⟨a, b, (perpSubspace_perp_iff V a).mp ha, (perpSubspace_perp_iff (rowInSubspace K) b).mp hb, rfl⟩
      have hUu_in_VL : ∀ M, (leftOuterSubspace u).mem M → (sumSubspace V (rowInSubspace K)).mem M := by
        rintro _ ⟨v, _, rfl⟩
        rw [← hperpHK]
        intro M hM
        rw [vdot_outerMat_right, ← vdot_vecMulMat, hu M hM, vdot_zero_left]
      let S := interSubspace (leftOuterSubspace u) (sumSubspace Vprev (rowInSubspace K))
      have hS_sub : ∀ M, (sumSubspace (leftOuterSubspace u) (sumSubspace Vprev (rowInSubspace K))).mem M →
          (sumSubspace V (rowInSubspace K)).mem M := by
        rintro _ ⟨a, b, ha, ⟨v0, l, hv0, hl, rfl⟩, rfl⟩
        obtain ⟨va, la, hva, hla, rfl⟩ := hUu_in_VL a ha
        refine ⟨vxor va v0, vxor la l, V.add_mem hva (hsub v0 hv0), (rowInSubspace K).add_mem hla hl, ?_⟩
        funext idx; simp only [vxor]
        cases va idx <;> cases la idx <;> cases v0 idx <;> cases l idx <;> rfl
      have hdim_sum_le : dim (sumSubspace V (rowInSubspace K)) ≤
          dim (sumSubspace Vprev (rowInSubspace K)) + 1 := by
        have hsub0 : ∀ M, (interSubspace Vprev (rowInSubspace K)).mem M → (interSubspace V (rowInSubspace K)).mem M :=
          fun M hM => ⟨hsub M hM.1, hM.2⟩
        have h1 := dim_inter_add_dim_sum V (rowInSubspace K)
        have h2 := dim_inter_add_dim_sum Vprev (rowInSubspace K)
        have h3 := dim_mono hsub0
        omega
      have hdimS : n - 1 ≤ dim S := by
        have h1 := dim_inter_add_dim_sum (leftOuterSubspace u) (sumSubspace Vprev (rowInSubspace K))
        change dim S + dim (sumSubspace (leftOuterSubspace u) (sumSubspace Vprev (rowInSubspace K))) =
          dim (leftOuterSubspace u) + dim (sumSubspace Vprev (rowInSubspace K)) at h1
        have h2 := dim_mono hS_sub
        have h3 := dim_leftOuterSubspace hunz
        omega
      -- Every `M ∈ S` satisfies `M ∈ L_K` because `M = v0 + l` gives `matRank v0 ≤ 1 + dim K ≤ n - 2 ⟹ v0 = 0`!
      have hS_in_LK : ∀ M, S.mem M → (interSubspace (leftOuterSubspace u) (rowInSubspace K)).mem M := by
        rintro M ⟨hMu, ⟨v0, l, hv0, hl, rfl⟩⟩
        have hv0_eq : v0 = vxor (vxor v0 l) l := by rw [vxor_assoc, vxor_self, vxor_zero_right]
        have hrk_M : matRank (vxor v0 l) ≤ 1 := by
          obtain ⟨v, _, hEq⟩ := hMu; rw [← hEq]; exact matRank_outer_le_one u v
        have hrk_l : matRank l ≤ dim K := matRank_le_of_rowInSubspace hl
        have hrk_v0 : matRank v0 ≤ 1 + dim K := by
          rw [hv0_eq]
          exact Nat.le_trans (matRank_add_le (vxor v0 l) l) (Nat.add_le_add hrk_M hrk_l)
        have hv0_zero : v0 = vzero := Classical.byContradiction fun hnz => by
          have := hminPrev v0 hv0 hnz; omega
        rw [hv0_zero, vxor_zero_left] at hMu ⊢
        exact ⟨hMu, hl⟩
      have hleK := Nat.le_trans (dim_mono hS_in_LK) (dim_inter_leftOuter_rowIn_le hunz K)
      omega
  have hdim0 : dim (kerLeft HK) = 0 := by
    apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
    refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun u hu => ⟨fun i => i.elim0, ?_⟩⟩
    rw [hker0 u hu]; rfl
  rw [hdim0, Nat.sub_zero]

/-- Top-2 rows subspace `{M : Vec (n * n) | rows 2..n-1 of M are zero}`. -/
def top2Space (n : Nat) : Subspace (n * n) where
  mem M := ∀ i : Fin n, 2 ≤ i.val → ∀ c : Fin n, unflatMat M i c = false
  zero_mem := fun _ _ _ => rfl
  add_mem := fun h1 h2 i hi c => by rw [unflatMat_xor, h1 i hi c, h2 i hi c]; rfl

theorem dim_top2Space {n : Nat} (hn : 2 ≤ n) : dim (top2Space n) = 2 * n := by
  have hrn := rank_nullity (top2Space n) (dropTop2 hn) (dropTop2_xor hn)
  have hker0 : dim (kerIn (top2Space n) (dropTop2 hn) (dropTop2_xor hn)) = 0 := by
    apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
    refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun w ⟨hwT, h0⟩ => ⟨fun i => i.elim0, ?_⟩⟩
    have hw0 : w = vzero := by
      rw [← flatMat_unflatMat w]
      have hM0 : unflatMat w = fun _ _ => false := funext fun i => funext fun c => by
        by_cases hi : i.val < 2
        · match i, hi with
          | ⟨0, _⟩, _ =>
            have h : unflatMat (dropTop2 hn w) ⟨0, by omega⟩ c = false :=
              congrFun (congrFun (congrArg unflatMat h0) ⟨0, by omega⟩) c
            rw [dropTop2, unflatMat_mat2_0] at h; exact h
          | ⟨1, _⟩, _ =>
            have h : unflatMat (dropTop2 hn w) ⟨1, by omega⟩ c = false :=
              congrFun (congrFun (congrArg unflatMat h0) ⟨1, by omega⟩) c
            rw [dropTop2, unflatMat_mat2_1] at h; exact h
          | ⟨k + 2, _⟩, hi => exact False.elim (by dsimp at hi; omega)
        · exact hwT i (by omega) c
      rw [hM0]; funext idx; simp [flatMat, vzero]
    rw [hw0]; rfl
  have him : dim (imOf (top2Space n) (dropTop2 hn) (dropTop2_xor hn)) = 2 * n := by
    calc dim (imOf (top2Space n) (dropTop2 hn) (dropTop2_xor hn))
        = dim (fullSpace (2 * n)) := by
            apply dim_eq_of_mem_iff; intro u
            refine ⟨fun _ => trivial, fun _ => ?_⟩
            let w : Vec (n * n) := flatMat (fun i c =>
              if h : i.val < 2 then unflatMat u ⟨i.val, h⟩ c else false)
            refine ⟨w, fun i hi c => by simp [w, unflatMat_flatMat, show ¬ (i.val < 2) by omega], ?_⟩
            rw [mat2_eq_unflat u]; unfold dropTop2
            congr 1 <;> funext c <;> simp [w, unflatMat_flatMat]
      _ = 2 * n := dim_fullSpace (2 * n)
  omega

/-- Any `G ⊆ top2Space n` satisfies `dim G ≤ 2 * rrank G` (and `lrank G ≤ 2`). -/
theorem dim_le_two_mul_rrank_of_top2 {n : Nat} (hn : 2 ≤ n) {G : Subspace (n * n)}
    (hG : ∀ w, G.mem w → (top2Space n).mem w) :
    lrank G ≤ 2 ∧ dim G ≤ 2 * rrank G := by
  have hL : lrank G ≤ 2 := by
    rw [lrank_eq_sub_dim_kerLeft]
    let Bker : Fin (n - 2) → Vec n := fun t => vbasis ⟨2 + t.val, by omega⟩
    have hli : LinIndep Bker := by
      intro c hc t
      have h0 := congrFun hc ⟨2 + t.val, by omega⟩
      simp only [vcomb, vzero, Bker, vbasis] at h0
      rw [xorFin_single t _ (fun s hs => by
        have hne : (⟨2 + s.val, by omega⟩ : Fin n) ≠ ⟨2 + t.val, by omega⟩ := fun h =>
          hs (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        simp [hne])] at h0
      simpa using h0
    have hmem : ∀ t, (kerLeft G).mem (Bker t) := fun t w hw => by
      funext c; rw [vecMulMat_vbasis]; exact hG w hw ⟨2 + t.val, by omega⟩ (by dsimp; omega) c
    obtain ⟨Bk, hBk⟩ := exists_basis_dim (kerLeft G)
    have hle := linIndep_le_span hli (fun t => hBk.2.2 _ (hmem t))
    omega
  have hprod := dim_le_lrank_mul_rrank G
  have h2 : lrank G * rrank G ≤ 2 * rrank G := Nat.mul_le_mul_right (rrank G) hL
  exact ⟨hL, Nat.le_trans hprod h2⟩

/-- Core 3-step elimination on `W = V^⊥` given `G = W ∩ top2Space n` with `dim G ≥ rrank G + 1`
    and `lrank H_K = n`, yielding `(2 * n - 1) * n + (dim G - rrank G - 1) ≤ k`! -/
theorem three_step_top2_lower {n k : Nat} (hn : 2 ≤ n) {W : Subspace (n * n)}
    (hrrW : rrank W = n)
    (G : Subspace (n * n))
    (hGW : ∀ w, G.mem w → W.mem w)
    (hGtop : ∀ w, G.mem w → (top2Space n).mem w)
    (hdimG : rrank G + 1 ≤ dim G)
    (hHK_lrank : lrank (interSubspace W (perpSubspace (rowInSubspace (kerRight G)))) = n)
    (prog : Program k (rectInputs n n n) (subspaceFamily W)) :
    (2 * n - 1) * n + (dim G - rrank G - 1) ≤ k := by
  let K := kerRight G
  let HK := interSubspace W (perpSubspace (rowInSubspace K))
  have hHK_W : ∀ w, HK.mem w → W.mem w := fun _ hw => hw.1
  have hG_HK : ∀ w, G.mem w → HK.mem w := fun w hw =>
    ⟨hGW w hw, (perpSubspace_rowInSubspace_iff K w).mpr (fun v hv => hv w hw)⟩
  -- Step 1: `quotient_rrank_elim` from `W` to `HK` (`rrank HK ≤ rrank G`)!
  have hrrHK_le : rrank HK ≤ rrank G := by
    unfold rrank
    have hKsub : ∀ v, (kerRight G).mem v → (kerRight HK).mem v := fun v hv w hw =>
      (perpSubspace_rowInSubspace_iff K w).mp hw.2 v hv
    have := dim_mono hKsub
    omega
  obtain ⟨r1, hr1, progHK⟩ := quotient_rrank_elim (dim W - dim HK) rfl hHK_W prog
  -- Step 2: `quotient_lrank_elim` from `HK` to `G` (`lrank HK = n`, `lrank G ≤ 2`)!
  obtain ⟨r2, hr2, progG⟩ := quotient_lrank_elim hG_HK progHK
  have hL_G : lrank G ≤ 2 := (dim_le_two_mul_rrank_of_top2 hn hGtop).1
  -- Step 3: `program_restrict_top2` + `two_by_p_subspace_lower` on `G`!
  have progG2 := program_restrict_top2 hn hGtop progG
  have h2p := two_by_p_subspace_lower (m := n) (p := n) (by omega) (dim (projTop2 hn G))
    (projTop2 hn G) rfl (by rw [dim_projTop2 hn hGtop, rrank_projTop2 hn hGtop]; exact hdimG) progG2
  rw [dim_projTop2 hn hGtop, rrank_projTop2 hn hGtop] at h2p
  -- Combine: `n * (n - rrank HK) + n * (n - lrank G) + (rrank G + 1) * n ≥ (2 * n - 1) * n`!
  have hrrG_le : rrank G ≤ n := rrank_le G
  have hcoeff : (n - rrank HK) + (n - lrank G) + (rrank G + 1) ≥ 2 * n - 1 := by omega
  have hmul : n * (rrank W - rrank HK) + n * (lrank HK - lrank G) + (rrank G + 1) * n ≥ (2 * n - 1) * n := by
    rw [hrrW, hHK_lrank]
    calc n * (n - rrank HK) + n * (n - lrank G) + (rrank G + 1) * n
        = (n - rrank HK) * n + (n - lrank G) * n + (rrank G + 1) * n := by
            rw [Nat.mul_comm n (n - rrank HK), Nat.mul_comm n (n - lrank G)]
      _ = ((n - rrank HK) + (n - lrank G) + (rrank G + 1)) * n := by
            rw [← Nat.add_mul, ← Nat.add_mul]
      _ ≥ (2 * n - 1) * n := Nat.mul_le_mul_right n hcoeff
  omega

/-- Edge-case `n = 3, d = 1` closure: if `W ⊆ F_2^{3 × 3}` has `dim W = 6`, `rrank W = 3`,
    and `G = W ∩ top2Space 3` has `3 ≤ dim G` and `rrank G = 2`, then `15 + (dim G - 3) ≤ k`! -/
theorem n3_d1_top2_closure {k : Nat} {W : Subspace (3 * 3)}
    (hdimW : dim W = 6) (hrrW : rrank W = 3)
    (hdimG_ge : 3 ≤ dim (interSubspace W (top2Space 3)))
    (hrrG : rrank (interSubspace W (top2Space 3)) = 2)
    (prog : Program k (rectInputs 3 3 3) (subspaceFamily W)) :
    15 + (dim (interSubspace W (top2Space 3)) - 3) ≤ k := by
  let G := interSubspace W (top2Space 3)
  let K := kerRight G
  let HK := interSubspace W (perpSubspace (rowInSubspace K))
  change 3 ≤ dim G at hdimG_ge
  change rrank G = 2 at hrrG
  by_cases hL : lrank HK = 3
  · have h := three_step_top2_lower (n := 3) (by omega) hrrW G (fun _ hw => hw.1) (fun _ hw => hw.2)
      (by omega) hL prog
    rw [hrrG] at h
    change 15 + (dim G - 3) ≤ k
    omega
  · -- `lrank HK ≤ 2`! Put the 1-dimensional `K = kerRight G` into column 2 via `Q : InvMat 3`!
    have hdimK : dim K = 1 := by unfold K; unfold rrank at hrrG; have := dim_le (kerRight G); omega
    obtain ⟨Bk, hBk⟩ := exists_basis_dim K
    obtain ⟨Q0, hQ0⟩ := invMat_extending_tail Bk hBk.1
    let Q : InvMat 3 := Q0.trans
    let W' := rightSubspace Q W
    let G' := interSubspace W' (top2Space 3)
    have prog' : Program k (rectInputs 3 3 3) (subspaceFamily W') := program_rightSubspace Q prog
    have hG'_iff : ∀ w, G'.mem w ↔ (rightSubspace Q G).mem w := by
      intro w; constructor
      · rintro ⟨hwW, hwT⟩
        refine ⟨hwW, fun i hi c => ?_⟩
        simp only [rightAct, unflatMat_flatMat, matMulMat]
        rw [xorFin_congr (g := fun _ => false) (fun t => by rw [hwT i hi t]; rfl), xorFin_zero]
      · rintro ⟨hwW, hwT⟩
        refine ⟨hwW, fun i hi c => ?_⟩
        have hw' : unflatMat w = matMulMat (unflatMat (rightAct Q.inv w)) Q.mat := by
          have h := congrArg unflatMat (show rightAct Q.mat (rightAct Q.inv w) = w by
            rw [rightAct_comp, Q.inv_mul, rightAct_id])
          simpa [rightAct, unflatMat_flatMat] using h.symm
        rw [hw']; simp only [matMulMat]
        rw [xorFin_congr (g := fun _ => false) (fun t => by rw [hwT i hi t]; rfl), xorFin_zero]
    have hdimG' : dim G' = dim G := by rw [dim_eq_of_mem_iff hG'_iff, dim_rightSubspace]
    have hrrG' : rrank G' = 2 := by
      rw [show G' = rightSubspace Q G from eq_subspace_of_mem_iff hG'_iff, rrank_rightSubspace, hrrG]
    have hcol2Q : matMulVec Q.mat (vbasis ⟨2, by omega⟩) = Bk ⟨0, by omega⟩ := by
      funext i; simp only [matMulVec, vdot_vbasis_right, Q, InvMat.trans, matTrans]
      have h := hQ0 ⟨0, by omega⟩
      have hidx : (⟨3 - 1 - 0, by omega⟩ : Fin 3) = ⟨2, by omega⟩ := rfl
      rw [hidx] at h
      exact congrFun h i
    have he2_K' : (kerRight G').mem (vbasis ⟨2, by omega⟩) := by
      intro w hw
      have hwG : G.mem (rightAct Q.inv w) := (hG'_iff w).mp hw
      have hw' : unflatMat w = matMulMat (unflatMat (rightAct Q.inv w)) Q.mat := by
        have h := congrArg unflatMat (show rightAct Q.mat (rightAct Q.inv w) = w by
          rw [rightAct_comp, Q.inv_mul, rightAct_id])
        simpa [rightAct, unflatMat_flatMat] using h.symm
      rw [hw', matMulVec_matMulMat, hcol2Q]
      exact hBk.2.1 ⟨0, by omega⟩ (rightAct Q.inv w) hwG
    have hG'_col2 : ∀ w, G'.mem w → ∀ r : Fin 3, unflatMat w r ⟨2, by omega⟩ = false := fun w hw r => by
      have h := congrFun (he2_K' w hw) r
      simpa [matMulVec, vdot_vbasis_right, vzero] using h
    have hG'_border : ∀ w, G'.mem w ↔ (borderZeroSubspace W').mem w := by
      intro w; constructor
      · intro hw
        exact ⟨hw.1, fun c => hw.2 ⟨2, by omega⟩ (by dsimp; omega) c, hG'_col2 w hw⟩
      · rintro ⟨hwW, hrow2, _⟩
        refine ⟨hwW, fun i hi c => ?_⟩
        have hi2 : i = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi2]; exact hrow2 c
    let HK' : Subspace (3 * 3) := {
      mem w := W'.mem w ∧ ∀ r : Fin 3, unflatMat w r ⟨2, by omega⟩ = false
      zero_mem := ⟨W'.zero_mem, fun _ => rfl⟩
      add_mem := fun h1 h2 => ⟨W'.add_mem h1.1 h2.1, fun r => by rw [unflatMat_xor, h1.2 r, h2.2 r]; rfl⟩
    }
    have hHK'_iff : ∀ w, HK'.mem w ↔ (rightSubspace Q HK).mem w := by
      intro w; constructor
      · rintro ⟨hwW, hcol2⟩
        refine ⟨hwW, (perpSubspace_rowInSubspace_iff K (rightAct Q.inv w)).mpr fun k hk => ?_⟩
        obtain ⟨c, rfl⟩ := hBk.2.2 k hk
        cases hc0 : c ⟨0, by omega⟩
        · have hk0 : vcomb c Bk = vzero := funext fun idx => by
            simp only [vcomb, vzero]; rw [xorFin_cast hdimK]; simp [xorFin, hc0]
          rw [hk0]; funext i; exact vdot_zero_right _
        · have hk1 : vcomb c Bk = Bk ⟨0, by omega⟩ := funext fun idx => by
            simp only [vcomb]; rw [xorFin_cast hdimK]; simp [xorFin, hc0]
          rw [hk1, ← hcol2Q, ← matMulVec_matMulMat]
          have hw' : matMulMat (unflatMat (rightAct Q.inv w)) Q.mat = unflatMat w := by
            have := congrArg unflatMat (show rightAct Q.mat (rightAct Q.inv w) = w by rw [rightAct_comp, Q.inv_mul, rightAct_id])
            simpa [rightAct, unflatMat_flatMat] using this
          rw [hw']; funext r; simp only [matMulVec, vdot_vbasis_right, vzero]; exact hcol2 r
      · rintro ⟨hwW, hK⟩
        refine ⟨hwW, fun r => ?_⟩
        have h0 := (perpSubspace_rowInSubspace_iff K (rightAct Q.inv w)).mp hK (Bk ⟨0, by omega⟩) (hBk.2.1 ⟨0, by omega⟩)
        rw [← hcol2Q, ← matMulVec_matMulMat] at h0
        have hw' : matMulMat (unflatMat (rightAct Q.inv w)) Q.mat = unflatMat w := by
          have := congrArg unflatMat (show rightAct Q.mat (rightAct Q.inv w) = w by rw [rightAct_comp, Q.inv_mul, rightAct_id])
          simpa [rightAct, unflatMat_flatMat] using this
        rw [hw'] at h0
        have hr := congrFun h0 r
        simpa [matMulVec, vdot_vbasis_right, vzero] using hr
    have hL_HK' : lrank HK' ≤ 2 := by
      have heq : HK' = rightSubspace Q HK := eq_subspace_of_mem_iff hHK'_iff
      rw [heq, lrank_rightSubspace]
      have := lrank_le HK; omega
    have hG'_in_HK' : ∀ w, G'.mem w → HK'.mem w := fun w hw => ⟨hw.1, hG'_col2 w hw⟩
    have hG'_top : ∀ w, G'.mem w → (top2Space 3).mem w := fun _ hw => hw.2
    have hL_G' : lrank G' = 2 := by
      have h1 := (dim_le_two_mul_rrank_of_top2 (n := 3) (by omega) hG'_top).1
      have h2 := dim_le_lrank_mul_rrank G'
      rw [hrrG', hdimG'] at h2
      omega
    have hkerL_sub : ∀ u, (kerLeft HK').mem u → (kerLeft G').mem u := fun u hu w hw => hu w (hG'_in_HK' w hw)
    have hkerL_eq : ∀ u, (kerLeft HK').mem u ↔ (kerLeft G').mem u := by
      apply mem_iff_of_sub_dim_eq hkerL_sub
      have h1 := lrank_eq_sub_dim_kerLeft HK'
      have h2 := lrank_eq_sub_dim_kerLeft G'
      have h3 := dim_le (kerLeft HK')
      have h4 := dim_le (kerLeft G')
      have h5 := dim_mono hkerL_sub
      omega
    have he2_kerL_G' : (kerLeft G').mem (vbasis ⟨2, by omega⟩) := fun w hw => by
      funext c; rw [vecMulMat_vbasis]; exact hw.2 ⟨2, by omega⟩ (by dsimp; omega) c
    have he2_kerL_HK' : (kerLeft HK').mem (vbasis ⟨2, by omega⟩) := (hkerL_eq _).mpr he2_kerL_G'
    have hHK'_eq_G' : ∀ w, HK'.mem w → G'.mem w := fun w hw =>
      ⟨hw.1, fun i hi c => by
        have hi2 : i = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi2]
        have h := congrFun (he2_kerL_HK' w hw) c
        rwa [vecMulMat_vbasis] at h⟩
    let f22 : Vec (3 * 3) → Vec 1 := fun w _ => unflatMat w ⟨2, by omega⟩ ⟨2, by omega⟩
    have hf22_lin : ∀ u v, f22 (vxor u v) = vxor (f22 u) (f22 v) := fun _ _ => rfl
    let Z := kerIn W' f22 hf22_lin
    have hdimZ : 5 ≤ dim Z := by
      have hrn := rank_nullity W' f22 hf22_lin
      change dim W' = dim Z + dim (imOf W' f22 hf22_lin) at hrn
      have h1 : dim (imOf W' f22 hf22_lin) ≤ 1 := dim_le _
      have h2 : dim W' = 6 := by rw [dim_rightSubspace, hdimW]
      omega
    have hdimG'_le4 : dim G' ≤ 4 := by
      have := (dim_le_two_mul_rrank_of_top2 (n := 3) (by omega) hG'_top).2
      rw [hrrG'] at this; omega
    have hG'_sub_Z : ∀ w, G'.mem w → Z.mem w := fun w hw =>
      ⟨hw.1, funext fun _ => hw.2 ⟨2, by omega⟩ (by dsimp; omega) ⟨2, by omega⟩⟩
    obtain ⟨E, _, hEZ, hEdisj, _⟩ := subspace_complement hG'_sub_Z
    have hposE : 0 < dim Z - dim G' := by omega
    let Mstar := E ⟨0, hposE⟩
    have hM_Z : Z.mem Mstar := hEZ ⟨0, hposE⟩
    have hM_not_G' : ¬ G'.mem Mstar := fun hGmem => by
      have h0 := hEdisj (vbasis ⟨0, hposE⟩) (by rw [vcomb_basis]; exact hGmem) ⟨0, hposE⟩
      simp [vbasis] at h0
    have hcor : unflatMat Mstar ⟨2, by omega⟩ ⟨2, by omega⟩ = false := congrFun hM_Z.2 0
    have hrow2 : ∃ c1 : Fin 3, unflatMat Mstar ⟨2, by omega⟩ c1 = true :=
      Classical.byContradiction fun hnone => hM_not_G' ⟨hM_Z.1, fun i hi c => by
        have hi2 : i = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi2]
        match hc : unflatMat Mstar ⟨2, by omega⟩ c with
        | false => rfl
        | true => exact False.elim (hnone ⟨c, hc⟩)⟩
    have hcol2 : ∃ r1 : Fin 3, unflatMat Mstar r1 ⟨2, by omega⟩ = true :=
      Classical.byContradiction fun hnone => hM_not_G' (hHK'_eq_G' Mstar ⟨hM_Z.1, fun r =>
        match hr : unflatMat Mstar r ⟨2, by omega⟩ with
        | false => rfl
        | true => False.elim (hnone ⟨r, hr⟩)⟩)
    obtain ⟨r, hr, progB⟩ := mixed_border_elim (n' := 2) (m := 3) (p' := 2) Mstar hM_Z.1 hcor hrow2 hcol2 prog'
    have progG' : Program r (rectInputs 3 3 3) (subspaceFamily G') := by
      apply decode progB
      rintro _ ⟨w, hw, rfl⟩
      exact .base _ ⟨w, (hG'_border w).mp hw, rfl⟩
    have progG2 := program_restrict_top2 (n := 3) (by omega) hG'_top progG'
    have hdim2 : dim (projTop2 (by omega) G') = dim G := by
      rw [dim_projTop2 (by omega) hG'_top, hdimG']
    have hrr2 : rrank (projTop2 (by omega) G') = 2 := by
      rw [rrank_projTop2 (by omega) hG'_top, hrrG']
    have h2p := two_by_p_subspace_lower (m := 3) (p := 3) (by omega) (dim (projTop2 (by omega) G'))
      (projTop2 (by omega) G') rfl (by omega) progG2
    rw [hdim2, hrr2] at h2p
    change 15 + (dim G - 3) ≤ k
    omega

/-- **Dual-Rank Collapse Theorem (`dual_rank_collapse_lower`, ALL `n ≥ 3` and `1 ≤ t ≤ n`):**
    If `Vprev ⊂ V ⊆ F_2^{n × n}` has `dim Vprev + 1 = dim V = t ≤ n`, every nonzero matrix in
    `Vprev` has rank `≥ n - 1`, and `V \ Vprev` contains a matrix `C` of rank `≤ n - 2`, then
    every unrestricted XOR–AND circuit computing `V^⊥` requires at least **`2 * n^2 - t` AND gates**! -/
theorem dual_rank_collapse_lower {n t k : Nat} (hn : 3 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (Vprev V : Subspace (n * n))
    (hsub : ∀ v, Vprev.mem v → V.mem v)
    (hdimPrev : dim Vprev + 1 = dim V)
    (hdimV : dim V = t)
    (hminPrev : ∀ v, Vprev.mem v → v ≠ vzero → n - 1 ≤ matRank v)
    (C : Vec (n * n)) (hCV : V.mem C) (hCnot : ¬ Vprev.mem C) (hCrank : matRank C ≤ n - 2)
    (prog : Program k (rectInputs n n n) (subspaceFamily (perpSubspace V))) :
    2 * n * n - t ≤ k := by
  -- Step 1: Change row basis so rows `0, 1` of `C` are zero!
  have hkerC : 2 ≤ dim (matKerLeft C) := by have := dim_matKerLeft_add_rank C; omega
  obtain ⟨Bc, hBc⟩ := exists_basis_dim (matKerLeft C)
  let U2 : Fin 2 → Vec n := fun i => Bc ⟨i.val, by omega⟩
  have hU2_li : LinIndep U2 := by
    intro c hc i
    let cF : Fin (dim (matKerLeft C)) → Bool := fun j => if h : j.val < 2 then c ⟨j.val, h⟩ else false
    have hF : vcomb cF Bc = vzero := by
      funext idx; have hidx := congrFun hc idx
      simp only [vcomb, vzero] at hidx ⊢
      have hsp : dim (matKerLeft C) = 2 + (dim (matKerLeft C) - 2) := by omega
      rw [xorFin_cast hsp, xorFin_add]
      have htail : xorFin (dim (matKerLeft C) - 2) (fun j => cF ⟨2 + j.val, by omega⟩ && Bc ⟨2 + j.val, by omega⟩ idx) = false := by
        rw [xorFin_congr (g := fun _ => false) (fun j => by simp [cF, show ¬ (2 + j.val < 2) by omega]), xorFin_zero]
      rw [htail, Bool.xor_false]
      rw [← hidx]
      exact xorFin_congr fun j => by simp [cF, j.isLt, U2]
    have h0 := hBc.1 cF hF ⟨i.val, by omega⟩
    simpa [cF, i.isLt] using h0
  obtain ⟨P, hP⟩ := invMat_extending U2 hU2_li
  let V' := leftSubspace P V
  let Vprev' := leftSubspace P Vprev
  let C' := leftAct P.mat C
  let W' := perpSubspace V'
  have progW' : Program k (rectInputs n n n) (subspaceFamily W') := by
    apply decode (program_leftSubspace P.trans.symm prog)
    rintro _ ⟨w, hw, rfl⟩
    exact .base _ ⟨w, (perpSubspace_leftSubspace_iff P V w).mp hw, rfl⟩
  have hC'_rows01 : ∀ i : Fin n, i.val < 2 → ∀ c : Fin n, unflatMat C' i c = false := by
    intro i hi c
    have hrow : P.mat i = U2 ⟨i.val, hi⟩ := hP ⟨i.val, hi⟩
    have hker : vecMulMat (P.mat i) (unflatMat C) = vzero := by
      rw [hrow]; exact (hBc.2.1 ⟨i.val, by omega⟩).2
    have hc := congrFun hker c
    simpa [C', leftAct, unflatMat_flatMat, matMulMat, vecMulMat, vzero] using hc
  -- Step 2: `G = W' ∩ top2Space n` has `2 * n - t + 1 ≤ dim G`!
  let G := interSubspace W' (top2Space n)
  have hdimV' : dim V' = t := by rw [dim_leftSubspace, hdimV]
  have hdimVprev' : dim Vprev' = t - 1 := by rw [dim_leftSubspace]; omega
  have hsub' : ∀ v, Vprev'.mem v → V'.mem v := fun v hv => hsub _ hv
  have hC'_V' : V'.mem C' := (leftSubspace_mem_iff P V C).mpr hCV
  have hC'_not : ¬ Vprev'.mem C' := fun h => hCnot ((leftSubspace_mem_iff P Vprev C).mp h)
  have hV'_span : ∀ v, V'.mem v → Vprev'.mem v ∨ Vprev'.mem (vxor v C') := by
    let S := sumSubspace Vprev' (spanSubspace (fun _ : Fin 1 => C'))
    have hSV : ∀ v, S.mem v → V'.mem v := by
      rintro _ ⟨a, _, ha, ⟨cf, rfl⟩, rfl⟩
      cases hc0 : cf 0
      · have h0 : vcomb cf (fun _ : Fin 1 => C') = vzero := funext fun idx => by simp [vcomb, xorFin, hc0, vzero]
        rw [h0, vxor_zero_right]; exact hsub' a ha
      · have h1 : vcomb cf (fun _ : Fin 1 => C') = C' := funext fun idx => by simp [vcomb, xorFin, hc0]
        rw [h1]; exact V'.add_mem (hsub' a ha) hC'_V'
    have hC'_nz : C' ≠ vzero := fun h0 => hC'_not (h0 ▸ Vprev'.zero_mem)
    have hdimS1 : dim (spanSubspace (fun _ : Fin 1 => C')) = 1 := by
      apply dim_eq_of_isBasis (B := fun _ : Fin 1 => C')
      refine ⟨?_, fun _ => ⟨fun _ => true, funext fun idx => by simp [vcomb, xorFin]⟩, fun _ h => h⟩
      intro c hc i; have hi : i = 0 := Fin.ext (by omega); rw [hi]
      cases hc0 : c 0
      · rfl
      · exfalso; apply hC'_nz; funext idx; have := congrFun hc idx; simpa [vcomb, xorFin, hc0, vzero] using this
    have hdimI : dim (interSubspace Vprev' (spanSubspace (fun _ : Fin 1 => C'))) = 0 := by
      apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
      refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun v hv => ⟨fun i => i.elim0, ?_⟩⟩
      obtain ⟨cf, rfl⟩ := hv.2
      cases hc0 : cf 0
      · funext idx; simp [vcomb, xorFin, hc0]
      · exfalso; apply hC'_not
        have h1 : vcomb cf (fun _ : Fin 1 => C') = C' := funext fun idx => by simp [vcomb, xorFin, hc0]
        rw [← h1]; exact hv.1
    have hdimS : dim S = dim V' := by
      have hsum := dim_inter_add_dim_sum Vprev' (spanSubspace (fun _ : Fin 1 => C'))
      change dim (interSubspace Vprev' _) + dim S = dim Vprev' + dim (spanSubspace _) at hsum
      omega
    intro v hv
    obtain ⟨a, _, ha, ⟨cf, rfl⟩, rfl⟩ := (mem_iff_of_sub_dim_eq hSV hdimS v).mpr hv
    cases hc0 : cf 0
    · left; have h0 : vcomb cf (fun _ : Fin 1 => C') = vzero := funext fun idx => by simp [vcomb, xorFin, hc0, vzero]
      rw [h0, vxor_zero_right]; exact ha
    · right; have h1 : vcomb cf (fun _ : Fin 1 => C') = C' := funext fun idx => by simp [vcomb, xorFin, hc0]
      rw [h1, vxor_assoc, vxor_self, vxor_zero_right]; exact ha
  obtain ⟨Bprev, hBprev⟩ := exists_basis_dim Vprev'
  let evalPrev : Vec (n * n) → Vec (dim Vprev') := fun M i => vdot (Bprev i) M
  have heval_lin : ∀ M1 M2, evalPrev (vxor M1 M2) = vxor (evalPrev M1) (evalPrev M2) := fun M1 M2 =>
    funext fun i => vdot_xor_right (Bprev i) M1 M2
  have hG_eq_ker : ∀ M, G.mem M ↔ (kerIn (top2Space n) evalPrev heval_lin).mem M := by
    intro M; constructor
    · rintro ⟨hMW, hMT⟩
      refine ⟨hMT, funext fun i => hMW (Bprev i) (hsub' _ (hBprev.2.1 i))⟩
    · rintro ⟨hMT, hker⟩
      have hMC' : vdot C' M = false := by
        rw [vdot_unflatMat]
        rw [xorFin_congr (g := fun _ => false) (fun i => by
          by_cases hi : i.val < 2
          · simp only [vdot]; rw [xorFin_congr (g := fun _ => false) (fun c => by rw [hC'_rows01 i hi c]; rfl), xorFin_zero]
          · simp only [vdot]; rw [xorFin_congr (g := fun _ => false) (fun c => by rw [hMT i (by omega) c, Bool.and_false]), xorFin_zero])]
        exact xorFin_zero n
      have hMprev : ∀ v, Vprev'.mem v → vdot v M = false := fun v hv => by
        obtain ⟨cf, rfl⟩ := hBprev.2.2 v hv
        rw [vdot_vcomb_left]
        rw [xorFin_congr (g := fun _ => false) (fun i => by
          have hi := congrFun hker i; simp only [evalPrev, vzero] at hi; rw [hi, Bool.and_false]), xorFin_zero]
      refine ⟨fun v hv => ?_, hMT⟩
      rcases hV'_span v hv with h1 | h2
      · exact hMprev v h1
      · have h0 := hMprev (vxor v C') h2
        rw [vdot_xor_left, hMC', Bool.xor_false] at h0
        exact h0
  have hdimG_ge : 2 * n - t + 1 ≤ dim G := by
    rw [dim_eq_of_mem_iff hG_eq_ker]
    have hrn := rank_nullity (top2Space n) evalPrev heval_lin
    rw [dim_top2Space (by omega)] at hrn
    have him_le : dim (imOf (top2Space n) evalPrev heval_lin) ≤ dim Vprev' := dim_le _
    omega
  -- Step 3: `2 * d ≤ t - 1` where `d = dim (kerRight G) = n - rrank G`!
  have hG_top : ∀ w, G.mem w → (top2Space n).mem w := fun _ hw => hw.2
  have hG_2rr := (dim_le_two_mul_rrank_of_top2 (by omega) hG_top).2
  have hrrG_le : rrank G ≤ n := rrank_le G
  let d := dim (kerRight G)
  have hd_eq : rrank G + d = n := by unfold d rrank; have := dim_le (kerRight G); omega
  have h2d : 2 * d ≤ t - 1 := by omega
  have hminPrev' : ∀ v, Vprev'.mem v → v ≠ vzero → n - 1 ≤ matRank v := by
    intro v hv hnz
    have hnz' : leftAct P.inv v ≠ vzero := fun h0 => hnz (by
      have := congrArg (leftAct P.mat) h0; rw [leftAct_comp, P.mul_inv, leftAct_id, leftAct_zero] at this; exact this)
    have h := hminPrev (leftAct P.inv v) hv hnz'
    have hEq : matRank (leftAct P.mat (leftAct P.inv v)) = matRank (leftAct P.inv v) := matRank_leftAct P _
    rw [leftAct_comp, P.mul_inv, leftAct_id] at hEq
    omega
  have hrrW' : rrank W' = n :=
    rrank_perp_eq_n hn hsub' (by omega) (Or.inl (by omega)) (fun v hv hnz => by have := hminPrev' v hv hnz; omega)
  by_cases hd_small : d + 3 ≤ n
  · -- General case: ALL `n ≥ 4` (and `n = 3, t ≤ 2`)!
    have hHK_L := lrank_zeroCols_eq_n (K := kerRight G) hsub' (by omega) hminPrev' hd_small
    have h3 := three_step_top2_lower (by omega) hrrW' G (fun _ hw => hw.1) (fun _ hw => hw.2) (by omega) hHK_L progW'
    have h2n2 : (2 * n - 1) * n + n = 2 * n * n := by
      have h1 : 2 * n - 1 + 1 = 2 * n := by omega
      rw [← Nat.add_one_mul, h1]
    omega
  · -- Unique residual case: `n = 3, t = 3, d = 1`!
    have hn3 : n = 3 := by omega
    subst hn3
    have ht3 : t = 3 := by omega
    subst ht3
    have hd1 : d = 1 := by omega
    have hrrG2 : rrank G = 2 := by omega
    have hdimW' : dim W' = 6 := by
      have h1 := dim_perpSubspace V'
      change dim V' + dim W' = 3 * 3 at h1
      omega
    have hcl := n3_d1_top2_closure hdimW' hrrW' (show 3 ≤ dim G by omega) hrrG2 progW'
    omega

/-! ### Section 5: Exact Division-Algebra Duality & Border-Kernel Rank-1 Collapse (`∀ n ≥ 3`) -/

/-- **Exact Division-Algebra Duality (`division_algebra_duality`, ALL `n`):**
    An `n`-dimensional subspace `V ⊆ F_2^{n × n}` is an all-invertible division algebra
    (every nonzero `M ∈ V` has full rank `n`) IF AND ONLY IF its orthogonal complement `V^⊥`
    contains NO rank-1 matrix `outerMat u v` (`u ≠ 0, v ≠ 0`). -/
theorem division_algebra_duality {n : Nat} (V : Subspace (n * n)) (hdimV : dim V = n) :
    (∀ M, V.mem M → M ≠ vzero → matRank M = n) ↔
    (∀ u v : Vec n, u ≠ vzero → v ≠ vzero → ¬ (perpSubspace V).mem (outerMat u v)) := by
  constructor
  · intro hall u v hu hv hmem
    let f : Vec (n * n) → Vec n := fun M => matMulVec (unflatMat M) v
    have hf_lin : ∀ M1 M2, f (vxor M1 M2) = vxor (f M1) (f M2) := fun M1 M2 =>
      matMulVec_xor_left (unflatMat M1) (unflatMat M2) v
    have hrn := rank_nullity V f hf_lin
    have hker0 : dim (kerIn V f hf_lin) = 0 := by
      apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
      refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun M ⟨hMV, hMv0⟩ => ⟨fun i => i.elim0, ?_⟩⟩
      have hM0 : M = vzero := Classical.byContradiction fun hnz => by
        have hrk : matRank M = n := hall M hMV hnz
        have hkerM : dim (matKerRight M) = 0 := by have := dim_matKerRight_add_rank M; omega
        exact hv (eq_zero_of_dim_zero hkerM ⟨trivial, hMv0⟩)
      rw [hM0]; rfl
    have him_all : ∀ y, (imOf V f hf_lin).mem y := fun y =>
      (mem_iff_of_sub_dim_eq (G := imOf V f hf_lin) (W := fullSpace n) (fun _ _ => trivial)
        (by rw [dim_fullSpace]; omega) y).mpr trivial
    have hex : ∃ i0 : Fin n, u i0 = true := Classical.byContradiction fun hnone =>
      hu (funext fun i => match hi : u i with | false => rfl | true => False.elim (hnone ⟨i, hi⟩))
    obtain ⟨i0, hi0⟩ := hex
    obtain ⟨M, hMV, hMv⟩ := him_all (vbasis i0)
    have h0 := hmem M hMV
    rw [vdot_outerMat_right] at h0
    change vdot u (f M) = false at h0
    rw [hMv, vdot_vbasis_right, hi0] at h0
    cases h0
  · intro hno M hMV hMnz
    exact Classical.byContradiction fun hne => by
      have hlt : matRank M < n := by have := matRank_le_left M; omega
      have hker_pos : 1 ≤ dim (matKerRight M) := by have := dim_matKerRight_add_rank M; omega
      obtain ⟨Bk, hBk⟩ := exists_basis_dim (matKerRight M)
      let v := Bk ⟨0, hker_pos⟩
      have hv_nz : v ≠ vzero := fun h0 => by
        have hc := hBk.1 (vbasis ⟨0, hker_pos⟩) (by rw [vcomb_basis]; exact h0) ⟨0, hker_pos⟩
        simp [vbasis] at hc
      have hMv : matMulVec (unflatMat M) v = vzero := (hBk.2.1 ⟨0, hker_pos⟩).2
      let f : Vec (n * n) → Vec n := fun X => matMulVec (unflatMat X) v
      have hf_lin : ∀ X1 X2, f (vxor X1 X2) = vxor (f X1) (f X2) := fun X1 X2 =>
        matMulVec_xor_left (unflatMat X1) (unflatMat X2) v
      have hrn := rank_nullity V f hf_lin
      have hker_ge1 : 1 ≤ dim (kerIn V f hf_lin) := by
        have hS : ∀ X, (spanSubspace (fun _ : Fin 1 => M)).mem X → (kerIn V f hf_lin).mem X := by
          rintro _ ⟨c, rfl⟩
          cases hc0 : c 0
          · have h0 : vcomb c (fun _ : Fin 1 => M) = vzero := funext fun idx => by simp [vcomb, xorFin, hc0, vzero]
            rw [h0]; exact (kerIn V f hf_lin).zero_mem
          · have h1 : vcomb c (fun _ : Fin 1 => M) = M := funext fun idx => by simp [vcomb, xorFin, hc0]
            rw [h1]; exact ⟨hMV, hMv⟩
        have hdimS : dim (spanSubspace (fun _ : Fin 1 => M)) = 1 := by
          apply dim_eq_of_isBasis (B := fun _ : Fin 1 => M)
          refine ⟨?_, fun _ => ⟨fun _ => true, funext fun idx => by simp [vcomb, xorFin]⟩, fun _ h => h⟩
          intro c hc i; have hi : i = 0 := Fin.ext (by omega); rw [hi]
          cases hc0 : c 0
          · rfl
          · exfalso; apply hMnz; funext idx; have := congrFun hc idx; simpa [vcomb, xorFin, hc0, vzero] using this
        have := dim_mono hS
        omega
      have hperp_pos : 1 ≤ dim (perpSubspace (imOf V f hf_lin)) := by
        have := dim_perpSubspace (imOf V f hf_lin); omega
      obtain ⟨Bu, hBu⟩ := exists_basis_dim (perpSubspace (imOf V f hf_lin))
      let u := Bu ⟨0, hperp_pos⟩
      have hu_nz : u ≠ vzero := fun h0 => by
        have hc := hBu.1 (vbasis ⟨0, hperp_pos⟩) (by rw [vcomb_basis]; exact h0) ⟨0, hperp_pos⟩
        simp [vbasis] at hc
      apply hno u v hu_nz hv_nz
      intro X hXV
      rw [vdot_outerMat_right, vdot_comm]
      exact hBu.2.1 ⟨0, hperp_pos⟩ (f X) ⟨X, hXV, rfl⟩

/-! #### Finite Pigeonhole & Block-Diagonal Helpers for the `n = 4, d = 2` Closure -/

private theorem nat_list_pigeonhole_length :
    ∀ (L1 L2 : List Nat), L1.Nodup → (∀ x ∈ L1, x ∈ L2) → L1.length ≤ L2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, L2, hnodup, hsub => by
    have ha_in : a ∈ L2 := hsub a (.head _)
    have ha_notin : a ∉ as := (List.nodup_cons.mp hnodup).1
    have has_nodup : as.Nodup := (List.nodup_cons.mp hnodup).2
    have hsub' : ∀ x ∈ as, x ∈ L2.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun h => ha_notin (by subst h; exact hx))).mpr (hsub x (.tail _ hx))
    have ih := nat_list_pigeonhole_length as (L2.erase a) has_nodup hsub'
    have hlen : (L2.erase a).length + 1 = L2.length := by
      rw [List.length_erase_of_mem ha_in]
      have hpos : 0 < L2.length := List.length_pos_of_mem ha_in
      omega
    simp only [List.length_cons]
    omega

private theorem nat_list_pigeonhole_exists {f : Nat → Nat} {L1 L2 : List Nat}
    (hnodup : L1.Nodup)
    (hinj : ∀ x ∈ L1, ∀ y ∈ L1, f x = f y → x = y)
    (hlt : L2.length < L1.length) :
    ∃ x ∈ L1, f x ∉ L2 :=
  Classical.byContradiction fun hnone => by
    have hall : ∀ y ∈ L1.map f, y ∈ L2 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact Classical.byContradiction fun hnot => hnone ⟨x, hx, hnot⟩
    have hmap_nodup : (L1.map f).Nodup := by
      clear hall hlt hnone
      induction L1 with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        rw [List.map_cons, List.nodup_cons]
        have ha_notin : a ∉ as := (List.nodup_cons.mp hnodup).1
        have has_nodup : as.Nodup := (List.nodup_cons.mp hnodup).2
        refine ⟨?_, ih has_nodup (fun x hx y hy => hinj x (.tail _ hx) y (.tail _ hy))⟩
        intro hmem
        obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
        exact ha_notin (hinj a (.head _) b (.tail _ hb) hfb.symm ▸ hb)
    have hle := nat_list_pigeonhole_length (L1.map f) L2 hmap_nodup hall
    rw [List.length_map] at hle
    omega

private def enc4 (v : Vec (2 * 2)) : Nat :=
  (if v 0 then 1 else 0) +
  (if v 1 then 2 else 0) +
  (if v 2 then 4 else 0) +
  (if v 3 then 8 else 0)

private def dec4 (k : Nat) : Vec (2 * 2) := fun i =>
  match i with
  | ⟨0, _⟩ => k % 2 == 1
  | ⟨1, _⟩ => (k / 2) % 2 == 1
  | ⟨2, _⟩ => (k / 4) % 2 == 1
  | ⟨3, _⟩ => (k / 8) % 2 == 1

private theorem dec4_enc4 (v : Vec (2 * 2)) : dec4 (enc4 v) = v := by
  funext i
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
    (match i with
    | ⟨0, _⟩ => simp [dec4, enc4, h0, h1, h2, h3]
    | ⟨1, _⟩ => simp [dec4, enc4, h0, h1, h2, h3]
    | ⟨2, _⟩ => simp [dec4, enc4, h0, h1, h2, h3]
    | ⟨3, _⟩ => simp [dec4, enc4, h0, h1, h2, h3])

private theorem enc4_lt (v : Vec (2 * 2)) : enc4 v < 16 := by
  unfold enc4
  cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> decide

private theorem enc4_dec4 {k : Nat} (hk : k < 16) : enc4 (dec4 k) = k := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | n + 16, hk => omega

private def mkVec2 (a b : Bool) : Vec 2 := fun i => if i.val = 0 then a else b

private theorem rk1_of_mem_rk1Nats {k : Nat} (hk : k ∈ ([1, 2, 3, 4, 8, 12, 5, 10, 15] : List Nat)) :
    ∃ u v : Vec 2, u ≠ vzero ∧ v ≠ vzero ∧ dec4 k = outerMat u v := by
  have hcheck : ∀ (u0 u1 v0 v1 : Bool),
      (u0 = true ∨ u1 = true) → (v0 = true ∨ v1 = true) → mkVec2 u0 u1 ≠ vzero ∧ mkVec2 v0 v1 ≠ vzero := by
    intro u0 u1 v0 v1 hu hv
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hu with h0 | h1
      · have := congrFun h ⟨0, by omega⟩; simp [mkVec2, h0, vzero] at this
      · have := congrFun h ⟨1, by omega⟩; simp [mkVec2, h1, vzero] at this
    · rcases hv with h0 | h1
      · have := congrFun h ⟨0, by omega⟩; simp [mkVec2, h0, vzero] at this
      · have := congrFun h ⟨1, by omega⟩; simp [mkVec2, h1, vzero] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨mkVec2 true false, mkVec2 true false, (hcheck true false true false (.inl rfl) (.inl rfl)).1,
      (hcheck true false true false (.inl rfl) (.inl rfl)).2, funext fun i => by match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => simp [dec4, outerMat, flatMat, mkVec2]⟩
  · exact ⟨mkVec2 true false, mkVec2 false true, (hcheck true false false true (.inl rfl) (.inr rfl)).1,
      (hcheck true false false true (.inl rfl) (.inr rfl)).2, funext fun i => by match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => simp [dec4, outerMat, flatMat, mkVec2]⟩
  · exact ⟨mkVec2 true false, mkVec2 true true, (hcheck true false true true (.inl rfl) (.inl rfl)).1,
      (hcheck true false true true (.inl rfl) (.inl rfl)).2, funext fun i => by match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => simp [dec4, outerMat, flatMat, mkVec2]⟩
  · exact ⟨mkVec2 false true, mkVec2 true false, (hcheck false true true false (.inr rfl) (.inl rfl)).1,
      (hcheck false true true false (.inr rfl) (.inl rfl)).2, funext fun i => by match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => simp [dec4, outerMat, flatMat, mkVec2]⟩
  · exact ⟨mkVec2 false true, mkVec2 false true, (hcheck false true false true (.inr rfl) (.inr rfl)).1,
      (hcheck false true false true (.inr rfl) (.inr rfl)).2, funext fun i => by match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => simp [dec4, outerMat, flatMat, mkVec2]⟩
  · exact ⟨mkVec2 false true, mkVec2 true true, (hcheck false true true true (.inr rfl) (.inl rfl)).1,
      (hcheck false true true true (.inr rfl) (.inl rfl)).2, funext fun i => by match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => simp [dec4, outerMat, flatMat, mkVec2]⟩
  · exact ⟨mkVec2 true true, mkVec2 true false, (hcheck true true true false (.inl rfl) (.inl rfl)).1,
      (hcheck true true true false (.inl rfl) (.inl rfl)).2, funext fun i => by match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => simp [dec4, outerMat, flatMat, mkVec2]⟩
  · exact ⟨mkVec2 true true, mkVec2 false true, (hcheck true true false true (.inl rfl) (.inr rfl)).1,
      (hcheck true true false true (.inl rfl) (.inr rfl)).2, funext fun i => by match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => simp [dec4, outerMat, flatMat, mkVec2]⟩
  · exact ⟨mkVec2 true true, mkVec2 true true, (hcheck true true true true (.inl rfl) (.inl rfl)).1,
      (hcheck true true true true (.inl rfl) (.inl rfl)).2, funext fun i => by match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => simp [dec4, outerMat, flatMat, mkVec2]⟩

/-- Any nonzero `u : Vec 2` can be mapped to `vbasis 0` by an involutive `InvMat 2`. -/
private theorem exists_invMat2_to_e0 (u : Vec 2) (hu : u ≠ vzero) :
    ∃ M : InvMat 2, matMulVec M.mat u = vbasis ⟨0, by omega⟩ := by
  cases h0 : u 0 <;> cases h1 : u 1
  · exfalso; apply hu; funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1
  · let S : Mat 2 2 := fun i j => decide (i ≠ j)
    have hSS : matMulMat S S = idMat 2 := by
      funext i; funext j; match i, j with | ⟨0,_⟩,⟨0,_⟩ | ⟨0,_⟩,⟨1,_⟩ | ⟨1,_⟩,⟨0,_⟩ | ⟨1,_⟩,⟨1,_⟩ => simp [matMulMat, idMat, xorFin, S]
    refine ⟨⟨S, S, hSS, hSS⟩, ?_⟩
    funext i; match i with | ⟨0, _⟩ => simp [matMulVec, vdot, xorFin, S, h1, vbasis] | ⟨1, _⟩ => simp [matMulVec, vdot, xorFin, S, h0, vbasis]
  · refine ⟨⟨idMat 2, idMat 2, matMulMat_id_left _, matMulMat_id_left _⟩, ?_⟩
    funext i; match i with | ⟨0, _⟩ => simp [matMulVec, vdot, xorFin, idMat, h0, vbasis] | ⟨1, _⟩ => simp [matMulVec, vdot, xorFin, idMat, h1, vbasis]
  · let L : Mat 2 2 := fun i j => decide (j.val ≤ i.val)
    have hLL : matMulMat L L = idMat 2 := by
      funext i; funext j; match i, j with | ⟨0,_⟩,⟨0,_⟩ | ⟨0,_⟩,⟨1,_⟩ | ⟨1,_⟩,⟨0,_⟩ | ⟨1,_⟩,⟨1,_⟩ => simp [matMulMat, idMat, xorFin, L]
    refine ⟨⟨L, L, hLL, hLL⟩, ?_⟩
    funext i; match i with | ⟨0, _⟩ => simp [matMulVec, vdot, xorFin, L, h0, vbasis] | ⟨1, _⟩ => simp [matMulVec, vdot, xorFin, L, h0, h1, vbasis]

/-- Lift `M : InvMat 2` to block-diagonal `diag(I_2, M) : InvMat 4`. -/
private def blkDiag4 (M : InvMat 2) : InvMat 4 where
  mat i j :=
    if hi : i.val < 2 then decide (i = j)
    else if hj : 2 ≤ j.val then M.mat ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩
    else false
  inv i j :=
    if hi : i.val < 2 then decide (i = j)
    else if hj : 2 ≤ j.val then M.inv ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩
    else false
  mul_inv := by
    funext i j
    by_cases hi : i.val < 2
    · simp only [matMulMat, idMat]
      rw [xorFin_single i _ (fun t ht => by simp [hi, ht.symm])]
      simp [hi]
    · simp only [matMulMat, idMat]
      have hsplit : ∀ f : Fin 4 → Bool,
          xorFin 4 f = xor (xor (f ⟨0, by omega⟩) (f ⟨1, by omega⟩))
                           (xor (f ⟨2, by omega⟩) (f ⟨3, by omega⟩)) := fun f => by
        simp only [xorFin, Bool.xor_false, Bool.xor_assoc]; rfl
      rw [hsplit]
      by_cases hj : j.val < 2
      · have hne : i ≠ j := fun h => by subst h; omega
        simp [hi, show ¬ (2 ≤ j.val) by omega, hne]
      · have h01 : ¬ (2 ≤ (0 : Nat)) := by omega
        have h11 : ¬ (2 ≤ (1 : Nat)) := by omega
        have hj' : 2 ≤ j.val := by omega
        have hmul := congrFun (congrFun M.mul_inv ⟨i.val - 2, by omega⟩) ⟨j.val - 2, by omega⟩
        simp only [matMulMat, xorFin, Bool.xor_false, idMat] at hmul
        simp only [hi, ↓reduceDIte, hj', show ¬ ((0 : Nat) ≥ 2) by omega, show ¬ ((1 : Nat) ≥ 2) by omega,
          show ¬ ((2 : Nat) < 2) by omega, show ¬ ((3 : Nat) < 2) by omega, show (2 : Nat) ≥ 2 by omega,
          show (3 : Nat) ≥ 2 by omega, Bool.false_and, Bool.xor_false, Bool.false_xor]
        have h0 : (⟨2 - 2, by omega⟩ : Fin 2) = ⟨0, by omega⟩ := rfl
        have h1 : (⟨3 - 2, by omega⟩ : Fin 2) = ⟨1, by omega⟩ := rfl
        have hsucc : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).succ = ⟨1, by omega⟩ := rfl
        rw [hsucc] at hmul
        change xor (M.mat ⟨i.val - 2, by omega⟩ ⟨0, by omega⟩ && M.inv ⟨0, by omega⟩ ⟨j.val - 2, by omega⟩)
                   (M.mat ⟨i.val - 2, by omega⟩ ⟨1, by omega⟩ && M.inv ⟨1, by omega⟩ ⟨j.val - 2, by omega⟩) =
               decide (i = j)
        rw [hmul]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.val - 2, by omega⟩ : Fin 2) ≠ ⟨j.val - 2, by omega⟩ := fun h =>
            hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          simp [hij, hne]
  inv_mul := by
    funext i j
    by_cases hi : i.val < 2
    · simp only [matMulMat, idMat]
      rw [xorFin_single i _ (fun t ht => by simp [hi, ht.symm])]
      simp [hi]
    · simp only [matMulMat, idMat]
      have hsplit : ∀ f : Fin 4 → Bool,
          xorFin 4 f = xor (xor (f ⟨0, by omega⟩) (f ⟨1, by omega⟩))
                           (xor (f ⟨2, by omega⟩) (f ⟨3, by omega⟩)) := fun f => by
        simp only [xorFin, Bool.xor_false, Bool.xor_assoc]; rfl
      rw [hsplit]
      by_cases hj : j.val < 2
      · have hne : i ≠ j := fun h => by subst h; omega
        simp [hi, show ¬ (2 ≤ j.val) by omega, hne]
      · have hj' : 2 ≤ j.val := by omega
        have hmul := congrFun (congrFun M.inv_mul ⟨i.val - 2, by omega⟩) ⟨j.val - 2, by omega⟩
        simp only [matMulMat, xorFin, Bool.xor_false, idMat] at hmul
        simp only [hi, ↓reduceDIte, hj', show ¬ ((0 : Nat) ≥ 2) by omega, show ¬ ((1 : Nat) ≥ 2) by omega,
          show ¬ ((2 : Nat) < 2) by omega, show ¬ ((3 : Nat) < 2) by omega, show (2 : Nat) ≥ 2 by omega,
          show (3 : Nat) ≥ 2 by omega, Bool.false_and, Bool.xor_false, Bool.false_xor]
        have hsucc : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).succ = ⟨1, by omega⟩ := rfl
        rw [hsucc] at hmul
        change xor (M.inv ⟨i.val - 2, by omega⟩ ⟨0, by omega⟩ && M.mat ⟨0, by omega⟩ ⟨j.val - 2, by omega⟩)
                   (M.inv ⟨i.val - 2, by omega⟩ ⟨1, by omega⟩ && M.mat ⟨1, by omega⟩ ⟨j.val - 2, by omega⟩) =
               decide (i = j)
        rw [hmul]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.val - 2, by omega⟩ : Fin 2) ≠ ⟨j.val - 2, by omega⟩ := fun h =>
            hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          simp [hij, hne]

private def mkOffDiag4 (B' C' : Vec (2 * 2)) : Vec (4 * 4) :=
  flatMat fun i c =>
    if hi : i.val < 2 then
      if hc : 2 ≤ c.val then unflatMat B' ⟨i.val, hi⟩ ⟨c.val - 2, by omega⟩ else false
    else
      if hc : c.val < 2 then unflatMat C' ⟨i.val - 2, by omega⟩ ⟨c.val, hc⟩ else false

private def blkTR4 (M : Vec (4 * 4)) : Vec (2 * 2) :=
  flatMat fun i j => unflatMat M ⟨i.val, by omega⟩ ⟨2 + j.val, by omega⟩

private def blkBL4 (M : Vec (4 * 4)) : Vec (2 * 2) :=
  flatMat fun i j => unflatMat M ⟨2 + i.val, by omega⟩ ⟨j.val, by omega⟩

/-- **Edge-Case `n = 4, d = 2` Closure (`29 ≥ 28`):**
    If `V ⊆ F_2^{4 × 4}` has `dim V = 4`, `minRank(V \ {0}) ≥ 3`, and `G = V^⊥ ∩ top2Space 4`
    has `dim G ≥ 4` and `rrank G = 2`, then Pigeonhole (`9 + 9 > 15`) + union bound (`12 > 4`)
    yields two successive `mixed_border_elim` steps (`+8` + `+8`) reducing to `fullSpace (2 * 2)`
    (`+13`), proving `29 ≤ k` (hence `28 = 2 * 4^2 - 4 ≤ k`)! -/
theorem n4_d2_top2_closure {k : Nat} (V : Subspace (4 * 4))
    (hdimV : dim V = 4)
    (hminV : ∀ M, V.mem M → M ≠ vzero → 3 ≤ matRank M)
    (hdimG_ge : 4 ≤ dim (interSubspace (perpSubspace V) (top2Space 4)))
    (hrrG : rrank (interSubspace (perpSubspace V) (top2Space 4)) = 2)
    (prog : Program k (rectInputs 4 4 4) (subspaceFamily (perpSubspace V))) :
    28 ≤ k := by
  let W := perpSubspace V
  let G := interSubspace W (top2Space 4)
  change 4 ≤ dim G at hdimG_ge
  change rrank G = 2 at hrrG
  let K := kerRight G
  have hdimK : dim K = 2 := by unfold K; unfold rrank at hrrG; have := dim_le (kerRight G); omega
  obtain ⟨Bk, hBk⟩ := exists_basis_dim K
  obtain ⟨Q0, hQ0⟩ := invMat_extending_tail Bk hBk.1
  let Q : InvMat 4 := Q0.trans
  -- Transform `W' = rightSubspace Q W = perpSubspace V'` where `V' = rightSubspace Q.trans.symm V`!
  let W' := rightSubspace Q W
  let V' := rightSubspace Q.trans.symm V
  have prog' : Program k (rectInputs 4 4 4) (subspaceFamily W') := program_rightSubspace Q prog
  have hW'_eq : ∀ w, W'.mem w ↔ (perpSubspace V').mem w := by
    intro w
    have h := perpSubspace_rightSubspace_iff Q.trans.symm V w
    have hQ : Q.trans.symm.trans.symm = Q := by
      cases Q; rfl
    rw [hQ] at h
    exact h.symm
  have hdimV' : dim V' = 4 := by rw [dim_rightSubspace, hdimV]
  have hminV' : ∀ M, V'.mem M → M ≠ vzero → 3 ≤ matRank M := by
    intro M hM hnz
    have hnz' : rightAct Q.trans.symm.inv M ≠ vzero := fun h0 => hnz (by
      have := congrArg (rightAct Q.trans.symm.mat) h0
      rw [rightAct_comp, Q.trans.symm.inv_mul, rightAct_id, rightAct_zero] at this; exact this)
    have h1 := hminV (rightAct Q.trans.symm.inv M) hM hnz'
    have h2 := matRank_rightAct Q.trans.symm (rightAct Q.trans.symm.inv M)
    rw [rightAct_comp, Q.trans.symm.inv_mul, rightAct_id] at h2
    omega
  -- `G' = W' ∩ top2Space 4 = rightSubspace Q G` has `dim G' = 4` and vanishes on rows `{2, 3}` AND cols `{2, 3}`!
  let G' := interSubspace W' (top2Space 4)
  have hG'_iff : ∀ w, G'.mem w ↔ (rightSubspace Q G).mem w := by
    intro w; constructor
    · rintro ⟨hwW, hwT⟩
      refine ⟨hwW, fun i hi c => ?_⟩
      simp only [rightAct, unflatMat_flatMat, matMulMat]
      rw [xorFin_congr (g := fun _ => false) (fun t => by rw [hwT i hi t]; rfl), xorFin_zero]
    · rintro ⟨hwW, hwT⟩
      refine ⟨hwW, fun i hi c => ?_⟩
      have hw' : unflatMat w = matMulMat (unflatMat (rightAct Q.inv w)) Q.mat := by
        have h := congrArg unflatMat (show rightAct Q.mat (rightAct Q.inv w) = w by
          rw [rightAct_comp, Q.inv_mul, rightAct_id])
        simpa [rightAct, unflatMat_flatMat] using h.symm
      rw [hw']; simp only [matMulMat]
      rw [xorFin_congr (g := fun _ => false) (fun t => by rw [hwT i hi t]; rfl), xorFin_zero]
  have hdimG' : 4 ≤ dim G' := by rw [dim_eq_of_mem_iff hG'_iff, dim_rightSubspace]; exact hdimG_ge
  let TL : Subspace (4 * 4) := {
    mem w := ∀ (i c : Fin 4), (2 ≤ i.val ∨ 2 ≤ c.val) → unflatMat w i c = false
    zero_mem := fun _ _ _ => rfl
    add_mem := fun h1 h2 i c hic => by rw [unflatMat_xor, h1 i c hic, h2 i c hic]; rfl
  }
  have hG'_sub_TL : ∀ w, G'.mem w → TL.mem w := by
    intro w hw i c hic
    rcases hic with hi | hc
    · exact hw.2 i hi c
    · have hwG : G.mem (rightAct Q.inv w) := (hG'_iff w).mp hw
      have hw' : unflatMat w = matMulMat (unflatMat (rightAct Q.inv w)) Q.mat := by
        have h := congrArg unflatMat (show rightAct Q.mat (rightAct Q.inv w) = w by
          rw [rightAct_comp, Q.inv_mul, rightAct_id])
        simpa [rightAct, unflatMat_flatMat] using h.symm
      let t : Fin (dim K) := ⟨3 - c.val, by omega⟩
      have hcol : matMulVec Q.mat (vbasis c) = Bk t := by
        funext r; simp only [matMulVec, vdot_vbasis_right, Q, InvMat.trans, matTrans]
        have h := hQ0 t
        have hidx : (⟨4 - 1 - t.val, by omega⟩ : Fin 4) = c := Fin.ext (by dsimp [t]; omega)
        rw [hidx] at h; exact congrFun h r
      have h0 : matMulVec (unflatMat w) (vbasis c) = vzero := by
        rw [hw', matMulVec_matMulMat, hcol]
        exact hBk.2.1 t (rightAct Q.inv w) hwG
      have hr := congrFun h0 i
      simpa [matMulVec, vdot_vbasis_right, vzero] using hr
  have hdimTL : dim TL = 4 := by
    let projTL : Vec (4 * 4) → Vec (2 * 2) := fun w =>
      flatMat fun i j => unflatMat w ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    have hlin : ∀ u v, projTL (vxor u v) = vxor (projTL u) (projTL v) := by
      intro u v; rw [← flatMat_unflatMat (vxor (projTL u) (projTL v))]
      dsimp only [projTL]; congr 1; funext i; funext j
      change xor (unflatMat u _ _) (unflatMat v _ _) = unflatMat (vxor _ _) i j
      rw [unflatMat_xor, unflatMat_flatMat, unflatMat_flatMat]
    have hrn := rank_nullity TL projTL hlin
    have hker0 : dim (kerIn TL projTL hlin) = 0 := by
      apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
      refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun w ⟨hwTL, h0⟩ => ⟨fun i => i.elim0, ?_⟩⟩
      have hw0 : w = vzero := by
        rw [← flatMat_unflatMat w]
        have hM0 : unflatMat w = fun _ _ => false := funext fun i => funext fun c => by
          by_cases hic : 2 ≤ i.val ∨ 2 ≤ c.val
          · exact hwTL i c hic
          · have h := congrFun (congrFun (congrArg unflatMat h0) ⟨i.val, by omega⟩) ⟨c.val, by omega⟩
            simpa [projTL, unflatMat_flatMat, unflatMat_zero] using h
        rw [hM0]; funext idx; simp [flatMat, vzero]
      rw [hw0]; rfl
    have him : dim (imOf TL projTL hlin) = 4 := by
      calc dim (imOf TL projTL hlin) = dim (fullSpace (2 * 2)) := by
            apply dim_eq_of_mem_iff; intro u
            refine ⟨fun _ => trivial, fun _ => ?_⟩
            let w : Vec (4 * 4) := flatMat fun i c =>
              if hi : i.val < 2 then if hc : c.val < 2 then unflatMat u ⟨i.val, hi⟩ ⟨c.val, hc⟩ else false else false
            refine ⟨w, fun i c hic => by
              rw [unflatMat_flatMat]
              rcases hic with hi | hc
              · simp [show ¬ (i.val < 2) by omega]
              · by_cases hi : i.val < 2 <;> simp [hi, show ¬ (c.val < 2) by omega], ?_⟩
            rw [← flatMat_unflatMat u]; unfold projTL; congr 1; funext i; funext j
            simp [w, unflatMat_flatMat, i.isLt, j.isLt]
        _ = 4 := dim_fullSpace 4
    omega
  have hTL_in_W' : ∀ w, TL.mem w → W'.mem w := fun w hw =>
    ((mem_iff_of_sub_dim_eq hG'_sub_TL (by have := dim_mono hG'_sub_TL; omega) w).mpr hw).1
  -- Hence EVERY `M ∈ V'` has top-left `2 × 2` block `= 0`!
  have hV'_TL0 : ∀ M, V'.mem M → ∀ (i c : Fin 4), i.val < 2 → c.val < 2 → unflatMat M i c = false := by
    intro M hMV i c hi hc
    let Eic : Vec (4 * 4) := outerMat (vbasis i) (vbasis c)
    have hE_TL : TL.mem Eic := fun r s hrs => by
      rw [unflatMat_outerMat]
      rcases hrs with hr | hs
      · have hne : i ≠ r := fun h => by subst h; omega
        simp [vbasis, hne]
      · have hne : c ≠ s := fun h => by subst h; omega
        simp [vbasis, hne]
    have h0 := (hW'_eq Eic).mp (hTL_in_W' Eic hE_TL) M hMV
    rw [vdot_outerMat_right, matMulVec_vbasis, vdot_vbasis_left] at h0
    exact h0
  -- Exact dot product `vdot M (mkOffDiag4 B' C') = xor (vdot (blkTR4 M) B') (vdot (blkBL4 M) C')`!
  have hvdot_off : ∀ (M : Vec (4 * 4)) (B' C' : Vec (2 * 2)),
      vdot M (mkOffDiag4 B' C') = xor (vdot (blkTR4 M) B') (vdot (blkBL4 M) C') := by
    intro M B' C'
    rw [vdot_unflatMat, vdot_unflatMat, vdot_unflatMat]
    have hsp4 : ∀ f : Fin 4 → Bool,
        xorFin 4 f = xor (xorFin 2 (fun i : Fin 2 => f ⟨i.val, by omega⟩))
                         (xorFin 2 (fun i : Fin 2 => f ⟨2 + i.val, by omega⟩)) := fun f => by
      simp only [xorFin, Bool.xor_false, Bool.xor_assoc]; rfl
    rw [hsp4]
    congr 1
    · apply xorFin_congr; intro i
      simp only [vdot, hsp4, blkTR4, mkOffDiag4, unflatMat_flatMat, i.isLt, ↓reduceDIte]
      have h0 : xorFin 2 (fun j : Fin 2 => unflatMat M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ &&
          (if hc : 2 ≤ j.val then unflatMat B' ⟨i.val, i.isLt⟩ ⟨j.val - 2, by omega⟩ else false)) = false := by
        rw [xorFin_congr (g := fun _ => false) (fun j => by simp [show ¬ (2 ≤ j.val) by omega]), xorFin_zero]
      rw [h0, Bool.false_xor]
      apply xorFin_congr; intro j
      have hj2 : 2 ≤ 2 + j.val := by omega
      have hsub : 2 + j.val - 2 = j.val := by omega
      simp [hj2, hsub]
    · apply xorFin_congr; intro i
      simp only [vdot, hsp4, blkBL4, mkOffDiag4, unflatMat_flatMat, show ¬ (2 + i.val < 2) by omega, ↓reduceDIte]
      have h1 : xorFin 2 (fun j : Fin 2 => unflatMat M ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ &&
          (if hc : 2 + j.val < 2 then unflatMat C' ⟨2 + i.val - 2, by omega⟩ ⟨2 + j.val, hc⟩ else false)) = false := by
        rw [xorFin_congr (g := fun _ => false) (fun j => by simp [show ¬ (2 + j.val < 2) by omega]), xorFin_zero]
      rw [h1, Bool.xor_false]
      apply xorFin_congr; intro j
      have hsub : 2 + i.val - 2 = i.val := by omega
      simp [j.isLt, hsub]
  -- `blkTR4` and `blkBL4` are both injective on `V'` (since `minRank V' ≥ 3`)!
  obtain ⟨BV, hBV⟩ := exists_basis_dim V'
  let BV4 : Fin 4 → Vec (4 * 4) := fun s => BV ⟨s.val, by omega⟩
  have hBV4_bas : IsBasis V' BV4 := by
    refine ⟨fun c hc i => ?_, fun i => hBV.2.1 _, fun v hv => ?_⟩
    · let c' : Fin (dim V') → Bool := fun j => c ⟨j.val, by omega⟩
      have hc' : vcomb c' BV = vzero := funext fun idx => by
        have h := congrFun hc idx; simp only [vcomb, vzero] at h ⊢; rw [xorFin_cast hdimV']; exact h
      exact hBV.1 c' hc' ⟨i.val, by omega⟩
    · obtain ⟨c, rfl⟩ := hBV.2.2 v hv
      refine ⟨fun i => c ⟨i.val, by omega⟩, funext fun idx => ?_⟩
      simp only [vcomb]; rw [xorFin_cast hdimV']
  let BB : Fin 4 → Vec (2 * 2) := fun s => blkTR4 (BV4 s)
  let BC : Fin 4 → Vec (2 * 2) := fun s => blkBL4 (BV4 s)
  have hblkTR_lin : ∀ u v, blkTR4 (vxor u v) = vxor (blkTR4 u) (blkTR4 v) := fun u v => by
    rw [← flatMat_unflatMat (vxor (blkTR4 u) (blkTR4 v))]
    dsimp only [blkTR4]; congr 1; funext i; funext j
    change xor (unflatMat u _ _) (unflatMat v _ _) = unflatMat (vxor _ _) i j
    rw [unflatMat_xor, unflatMat_flatMat, unflatMat_flatMat]
  have hblkBL_lin : ∀ u v, blkBL4 (vxor u v) = vxor (blkBL4 u) (blkBL4 v) := fun u v => by
    rw [← flatMat_unflatMat (vxor (blkBL4 u) (blkBL4 v))]
    dsimp only [blkBL4]; congr 1; funext i; funext j
    change xor (unflatMat u _ _) (unflatMat v _ _) = unflatMat (vxor _ _) i j
    rw [unflatMat_xor, unflatMat_flatMat, unflatMat_flatMat]
  have hBB_li : LinIndep BB := by
    intro c hc s
    let M := vcomb c BV4
    have hM_V' : V'.mem M := span_mem_of_basis hBV4_bas.2.1 ⟨c, rfl⟩
    have hTR0 : blkTR4 M = vzero := by rw [lin_vcomb blkTR4 hblkTR_lin]; exact hc
    have hrows01 : ∀ i : Fin 2, (matKerLeft M).mem (vbasis ⟨i.val, by omega⟩) := fun i =>
      ⟨trivial, funext fun col => by
        change vecMulMat (vbasis ⟨i.val, by omega⟩) (unflatMat M) col = false
        rw [vecMulMat_vbasis]
        by_cases hcol : col.val < 2
        · exact hV'_TL0 M hM_V' ⟨i.val, by omega⟩ col i.isLt hcol
        · have h := congrFun (congrFun (congrArg unflatMat hTR0) i) ⟨col.val - 2, by omega⟩
          simp only [blkTR4, unflatMat_flatMat, unflatMat_zero] at h
          have heq : (⟨2 + (col.val - 2), by omega⟩ : Fin 4) = col := Fin.ext (by dsimp; omega)
          rwa [heq] at h⟩
    have hli2 : LinIndep (fun i : Fin 2 => vbasis (N := 4) ⟨i.val, by omega⟩) := by
      intro a ha i; have := congrFun ha ⟨i.val, by omega⟩
      simp only [vcomb, vzero, vbasis] at this
      rw [xorFin_single i _ (fun j hj => by
        have hne : (⟨j.val, by omega⟩ : Fin 4) ≠ ⟨i.val, by omega⟩ := fun h => hj (Fin.ext (by have := congrArg Fin.val h; exact this))
        simp [hne])] at this
      simpa using this
    have hker2 : 2 ≤ dim (matKerLeft M) := by
      obtain ⟨Bker, hBker⟩ := exists_basis_dim (matKerLeft M)
      exact linIndep_le_span hli2 (fun i => hBker.2.2 _ (hrows01 i))
    have hM0 : M = vzero := Classical.byContradiction fun hnz => by
      have := hminV' M hM_V' hnz; have := dim_matKerLeft_add_rank M; omega
    exact hBV4_bas.1 c hM0 s
  have hBC_li : LinIndep BC := by
    intro c hc s
    let M := vcomb c BV4
    have hM_V' : V'.mem M := span_mem_of_basis hBV4_bas.2.1 ⟨c, rfl⟩
    have hBL0 : blkBL4 M = vzero := by rw [lin_vcomb blkBL4 hblkBL_lin]; exact hc
    have hcols01 : ∀ j : Fin 2, (matKerRight M).mem (vbasis ⟨j.val, by omega⟩) := fun j =>
      ⟨trivial, funext fun row => by
        change matMulVec (unflatMat M) (vbasis ⟨j.val, by omega⟩) row = false
        rw [matMulVec_vbasis]
        by_cases hrow : row.val < 2
        · exact hV'_TL0 M hM_V' row ⟨j.val, by omega⟩ hrow j.isLt
        · have h := congrFun (congrFun (congrArg unflatMat hBL0) ⟨row.val - 2, by omega⟩) j
          simp only [blkBL4, unflatMat_flatMat, unflatMat_zero] at h
          have heq : (⟨2 + (row.val - 2), by omega⟩ : Fin 4) = row := Fin.ext (by dsimp; omega)
          rwa [heq] at h⟩
    have hli2 : LinIndep (fun j : Fin 2 => vbasis (N := 4) ⟨j.val, by omega⟩) := by
      intro a ha j; have := congrFun ha ⟨j.val, by omega⟩
      simp only [vcomb, vzero, vbasis] at this
      rw [xorFin_single j _ (fun i hi => by
        have hne : (⟨i.val, by omega⟩ : Fin 4) ≠ ⟨j.val, by omega⟩ := fun h => hi (Fin.ext (by have := congrArg Fin.val h; exact this))
        simp [hne])] at this
      simpa using this
    have hker2 : 2 ≤ dim (matKerRight M) := by
      obtain ⟨Bker, hBker⟩ := exists_basis_dim (matKerRight M)
      exact linIndep_le_span hli2 (fun j => hBker.2.2 _ (hcols01 j))
    have hM0 : M = vzero := Classical.byContradiction fun hnz => by
      have := hminV' M hM_V' hnz; have := dim_matKerRight_add_rank M; omega
    exact hBV4_bas.1 c hM0 s
  -- Build the dual bijection `phiStar : Vec (2 * 2) → Vec (2 * 2)`!
  let phiStar : Vec (2 * 2) → Vec (2 * 2) := fun B' =>
    Classical.choose (vdot_surj_of_linIndep hBC_li (fun s => vdot (BB s) B'))
  have hphi_spec : ∀ B' s, vdot (BC s) (phiStar B') = vdot (BB s) B' := fun B' =>
    Classical.choose_spec (vdot_surj_of_linIndep hBC_li (fun s => vdot (BB s) B'))
  have hphi_mem : ∀ B', W'.mem (mkOffDiag4 B' (phiStar B')) := fun B' => by
    rw [hW'_eq]
    intro M hMV
    obtain ⟨c, rfl⟩ := hBV4_bas.2.2 M hMV
    rw [vdot_vcomb_left]
    rw [xorFin_congr (g := fun _ => false) (fun s => by
      rw [hvdot_off, hphi_spec B' s, Bool.xor_self, Bool.and_false]), xorFin_zero]
  have hphi_inj_clean : ∀ B1 B2, phiStar B1 = phiStar B2 → B1 = B2 := by
    intro B1 B2 heq
    apply (vxor_eq_zero_iff B1 B2).mp
    funext idx
    have hBB_span : ∀ u : Vec (2 * 2), (spanSubspace BB).mem u := fun u =>
      (mem_iff_of_sub_dim_eq (G := spanSubspace BB) (W := fullSpace (2 * 2)) (fun _ _ => trivial)
        (by
          have hbas : IsBasis (spanSubspace BB) BB := ⟨hBB_li, fun i => ⟨vbasis i, (vcomb_basis i BB).symm⟩, fun _ h => h⟩
          rw [dim_eq_of_isBasis hbas, dim_fullSpace]) u).mpr trivial
    obtain ⟨c, hc⟩ := hBB_span (vbasis idx)
    have h0 : vdot (vbasis idx) (vxor B1 B2) = false := by
      rw [hc, vdot_vcomb_left]
      rw [xorFin_congr (g := fun _ => false) (fun s => by
        rw [vdot_xor_right, ← hphi_spec B1 s, ← hphi_spec B2 s, heq, Bool.xor_self, Bool.and_false]), xorFin_zero]
    simpa [vdot_vbasis_left, vzero] using h0
  -- Pigeonhole #1 (`9 > 7`): find rank-1 `B' = outerMat uB vB` with rank-1 `phiStar B' = outerMat uC vC`!
  let fNat : Nat → Nat := fun x => enc4 (phiStar (dec4 x))
  let rk1Nats : List Nat := [1, 2, 3, 4, 8, 12, 5, 10, 15]
  let badNats : List Nat := [0, 6, 7, 9, 11, 13, 14]
  have hfNat_inj : ∀ x ∈ rk1Nats, ∀ y ∈ rk1Nats, fNat x = fNat y → x = y := by
    intro x hx y hy hxy
    have hdec : phiStar (dec4 x) = phiStar (dec4 y) := by
      have := congrArg dec4 hxy; simpa [fNat, dec4_enc4] using this
    have hxy' : dec4 x = dec4 y := hphi_inj_clean _ _ hdec
    have hlt_x : x < 16 := by simp only [rk1Nats, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    have hlt_y : y < 16 := by simp only [rk1Nats, List.mem_cons, List.not_mem_nil, or_false] at hy; omega
    have := congrArg enc4 hxy'
    rwa [enc4_dec4 hlt_x, enc4_dec4 hlt_y] at this
  obtain ⟨kB, hkB_in, hfkB_not⟩ := nat_list_pigeonhole_exists (f := fNat) (L1 := rk1Nats) (L2 := badNats)
    (by decide) hfNat_inj (by decide)
  have hfkB_in : fNat kB ∈ rk1Nats := by
    have hlt : fNat kB < 16 := enc4_lt _
    simp only [badNats, List.mem_cons, List.not_mem_nil, or_false] at hfkB_not
    simp only [rk1Nats, List.mem_cons, List.not_mem_nil, or_false]
    omega
  obtain ⟨uB, vB, huB_nz, hvB_nz, hB_eq⟩ := rk1_of_mem_rk1Nats hkB_in
  obtain ⟨uC, vC, huC_nz, hvC_nz, hC_eq⟩ := rk1_of_mem_rk1Nats hfkB_in
  have hphi_rk1 : phiStar (outerMat uB vB) = outerMat uC vC := by
    rw [← hB_eq, ← hC_eq]; exact (dec4_enc4 _).symm
  -- Normalize `M2 = mkOffDiag4 (outerMat uB vB) (outerMat uC vC)` via block-diagonal `P_blk, Q_blk`!
  obtain ⟨P2, hP2⟩ := exists_invMat2_to_e0 uC huC_nz
  obtain ⟨Q2, hQ2⟩ := exists_invMat2_to_e0 vB hvB_nz
  let Pblk : InvMat 4 := blkDiag4 P2
  let Qblk : InvMat 4 := blkDiag4 Q2.trans
  let W'' := rightSubspace Qblk (leftSubspace Pblk W')
  have prog'' : Program k (rectInputs 4 4 4) (subspaceFamily W'') :=
    program_rightSubspace Qblk (program_leftSubspace Pblk prog')
  -- Check how `leftAct Pblk.mat` + `rightAct Qblk.mat` transforms `TL` and `mkOffDiag4 B' C'`!
  have hblk_off : ∀ B' C' : Vec (2 * 2),
      rightAct Qblk.mat (leftAct Pblk.mat (mkOffDiag4 B' C')) =
      mkOffDiag4 (rightAct Q2.trans.mat B') (leftAct P2.mat C') := by
    intro B' C'
    rw [← flatMat_unflatMat (rightAct Qblk.mat (leftAct Pblk.mat (mkOffDiag4 B' C')))]
    unfold mkOffDiag4; congr 1; funext i; funext c
    simp only [rightAct, leftAct, unflatMat_flatMat, matMulMat, Pblk, Qblk, blkDiag4]
    have hsp4 : ∀ f : Fin 4 → Bool,
        xorFin 4 f = xor (xor (f ⟨0, by omega⟩) (f ⟨1, by omega⟩))
                         (xor (f ⟨2, by omega⟩) (f ⟨3, by omega⟩)) := fun f => by
      simp only [xorFin, Bool.xor_false, Bool.xor_assoc]; rfl
    by_cases hi : i.val < 2
    · rw [xorFin_congr fun t => by
        rw [xorFin_single i _ (fun s hs => by simp [hi, hs.symm])]]
      by_cases hc : 2 ≤ c.val
      · simp only [hi, ↓reduceDIte, hc, decide_true, Bool.true_and]
        rw [hsp4]
        simp only [show ¬ (2 ≤ (0 : Nat)) by omega, show ¬ (2 ≤ (1 : Nat)) by omega,
          show (2 : Nat) ≥ 2 by omega, show (3 : Nat) ≥ 2 by omega,
          show ¬ ((2 : Nat) < 2) by omega, show ¬ ((3 : Nat) < 2) by omega,
          ↓reduceDIte, Bool.false_and, Bool.xor_false, Bool.false_xor]
        simp only [xorFin, Bool.xor_false]
        rfl
      · simp only [hi, ↓reduceDIte, hc]
        rw [hsp4]
        simp only [show ¬ (2 ≤ (0 : Nat)) by omega, show ¬ (2 ≤ (1 : Nat)) by omega,
          show ¬ ((2 : Nat) < 2) by omega, show ¬ ((3 : Nat) < 2) by omega,
          ↓reduceDIte, Bool.false_and, Bool.and_false, Bool.xor_false]
    · by_cases hc : c.val < 2
      · simp only [hi, ↓reduceDIte, hc]
        rw [xorFin_single c _ (fun t ht => by
          by_cases ht2 : t.val < 2
          · simp [ht2, ht]
          · simp [ht2, show ¬ (2 ≤ c.val) by omega])]
        simp only [hc, ↓reduceDIte, decide_true, Bool.and_true]
        rw [hsp4]
        simp only [show ¬ (2 ≤ (0 : Nat)) by omega, show ¬ (2 ≤ (1 : Nat)) by omega,
          show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega,
          show ¬ ((2 : Nat) < 2) by omega, show ¬ ((3 : Nat) < 2) by omega,
          show (2 : Nat) ≥ 2 by omega, show (3 : Nat) ≥ 2 by omega,
          ↓reduceDIte, Bool.false_and, Bool.xor_false, Bool.false_xor]
        simp only [xorFin, Bool.xor_false]
        rfl
      · simp only [hi, ↓reduceDIte, hc]
        rw [xorFin_congr (g := fun _ => false) (fun t => by
          by_cases ht2 : t.val < 2
          · have hne : t ≠ c := fun h => by subst h; omega
            simp [ht2, hne]
          · rw [xorFin_congr (g := fun _ => false) (fun s => by
              by_cases hs2 : s.val < 2
              · simp [hs2, show ¬ (2 ≤ s.val) by omega]
              · simp [hs2, ht2]), xorFin_zero, Bool.false_and]), xorFin_zero]
  have hmem_W'' : ∀ B' : Vec (2 * 2),
      W''.mem (mkOffDiag4 (rightAct Q2.trans.mat B') (leftAct P2.mat (phiStar B'))) := by
    intro B'
    rw [← hblk_off B' (phiStar B')]
    exact (rightSubspace_mem_iff Qblk _ _).mpr ((leftSubspace_mem_iff Pblk W' _).mpr (hphi_mem B'))
  have hTL_in_W'' : ∀ w, TL.mem w → W''.mem w := by
    intro w hwTL
    have hfix : rightAct Qblk.mat (leftAct Pblk.mat w) = w := by
      rw [← flatMat_unflatMat (rightAct Qblk.mat (leftAct Pblk.mat w)), ← flatMat_unflatMat w]
      congr 1; funext i; funext c
      simp only [rightAct, leftAct, unflatMat_flatMat, matMulMat, Pblk, Qblk, blkDiag4]
      by_cases hi : i.val < 2
      · rw [xorFin_congr fun t => by
          rw [xorFin_single i _ (fun s hs => by simp [hi, hs.symm])]]
        by_cases hc : c.val < 2
        · rw [xorFin_single c _ (fun t ht => by
            by_cases ht2 : t.val < 2
            · simp [ht2, ht]
            · simp [ht2, show ¬ (2 ≤ c.val) by omega])]
          simp [hi, hc]
        · rw [xorFin_congr (g := fun _ => false) (fun t => by
            by_cases ht2 : t.val < 2
            · have hne : t ≠ c := fun h => by subst h; omega
              simp [ht2, hne]
            · rw [hwTL i t (Or.inr (by omega))]; simp), xorFin_zero]
          exact (hwTL i c (Or.inr (by omega))).symm
      · rw [xorFin_congr (g := fun _ => false) (fun t => by
          rw [xorFin_congr (g := fun _ => false) (fun s => by
            by_cases hs2 : 2 ≤ s.val
            · rw [hwTL s t (Or.inl hs2), Bool.and_false]
            · simp [hi, hs2]), xorFin_zero, Bool.false_and]), xorFin_zero]
        exact (hwTL i c (Or.inl (by omega))).symm
    rw [← hfix]
    exact (rightSubspace_mem_iff Qblk _ _).mpr ((leftSubspace_mem_iff Pblk W' _).mpr (hTL_in_W' w hwTL))
  -- Define `psi : Vec 4 → Vec 4` giving `mkOffDiag4 X (psi X) ∈ W''` (bijection!), and check `M2'`:
  let psi : Vec (2 * 2) → Vec (2 * 2) := fun X => leftAct P2.mat (phiStar (rightAct Q2.trans.inv X))
  have hpsi_mem : ∀ X, W''.mem (mkOffDiag4 X (psi X)) := fun X => by
    have h := hmem_W'' (rightAct Q2.trans.inv X)
    rw [rightAct_comp, Q2.trans.inv_mul, rightAct_id] at h
    exact h
  have hpsi_inj : ∀ X1 X2, psi X1 = psi X2 → X1 = X2 := by
    intro X1 X2 heq
    have h1 := congrArg (leftAct P2.inv) heq
    simp only [psi, leftAct_comp, P2.inv_mul, leftAct_id] at h1
    have h2 := hphi_inj_clean _ _ h1
    have h3 := congrArg (rightAct Q2.trans.mat) h2
    simpa [rightAct_comp, Q2.trans.inv_mul, rightAct_id] using h3
  -- Pigeonhole #2 (`12 > 4`): pick `X3` with col 1 nonzero AND `psi X3` with row 1 nonzero!
  let col1NzNats : List Nat := [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  let row1ZeroNats : List Nat := [0, 1, 2, 3]
  let gNat : Nat → Nat := fun x => enc4 (psi (dec4 x))
  have hgNat_inj : ∀ x ∈ col1NzNats, ∀ y ∈ col1NzNats, gNat x = gNat y → x = y := by
    intro x hx y hy hxy
    have hdec : psi (dec4 x) = psi (dec4 y) := by
      have := congrArg dec4 hxy; simpa [gNat, dec4_enc4] using this
    have hxy' : dec4 x = dec4 y := hpsi_inj _ _ hdec
    have hlt_x : x < 16 := by simp only [col1NzNats, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    have hlt_y : y < 16 := by simp only [col1NzNats, List.mem_cons, List.not_mem_nil, or_false] at hy; omega
    have := congrArg enc4 hxy'
    rwa [enc4_dec4 hlt_x, enc4_dec4 hlt_y] at this
  obtain ⟨k3, hk3_in, hgk3_not⟩ := nat_list_pigeonhole_exists (f := gNat) (L1 := col1NzNats) (L2 := row1ZeroNats)
    (by decide) hgNat_inj (by decide)
  let X3 := dec4 k3
  let M3 := mkOffDiag4 X3 (psi X3)
  have hM3_mem : W''.mem M3 := hpsi_mem X3
  have hM3_cor : unflatMat M3 ⟨3, by omega⟩ ⟨3, by omega⟩ = false := by
    simp only [M3, mkOffDiag4, unflatMat_flatMat, show ¬ ((3 : Nat) < 2) by decide, ↓reduceDIte]
  have hM3_col3 : ∃ r1 : Fin 4, unflatMat M3 r1 ⟨3, by omega⟩ = true := by
    have hnz : X3 1 = true ∨ X3 3 = true := by
      simp only [col1NzNats, List.mem_cons, List.not_mem_nil, or_false] at hk3_in
      unfold X3
      rcases hk3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | left; decide | right; decide
    rcases hnz with h1 | h3
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [M3, mkOffDiag4, unflatMat_flatMat]
      exact h1
    · refine ⟨⟨1, by omega⟩, ?_⟩
      simp only [M3, mkOffDiag4, unflatMat_flatMat]
      exact h3
  have hM3_row3 : ∃ c1 : Fin 4, unflatMat M3 ⟨3, by omega⟩ c1 = true := by
    have hlt : enc4 (psi X3) < 16 := enc4_lt _
    simp only [row1ZeroNats, List.mem_cons, List.not_mem_nil, or_false] at hgk3_not
    change ¬ (enc4 (psi X3) = 0 ∨ enc4 (psi X3) = 1 ∨ enc4 (psi X3) = 2 ∨ enc4 (psi X3) = 3) at hgk3_not
    have hge4 : 4 ≤ enc4 (psi X3) := by omega
    have hnz : psi X3 2 = true ∨ psi X3 3 = true := by
      unfold enc4 at hge4
      cases h0 : psi X3 0 <;> cases h1 : psi X3 1 <;> cases h2 : psi X3 2 <;> cases h3 : psi X3 3 <;>
        simp [h0, h1, h2, h3] at hge4 ⊢
    rcases hnz with h2 | h3
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [M3, mkOffDiag4, unflatMat_flatMat]
      exact h2
    · refine ⟨⟨1, by omega⟩, ?_⟩
      simp only [M3, mkOffDiag4, unflatMat_flatMat]
      exact h3
  -- Step 1: `mixed_border_elim` on `4 × 4` with `M3` (`+8` gates) → `cornerSubspace W''` (`3 × 3`)!
  obtain ⟨r1, hr1, progB1⟩ := mixed_border_elim (n' := 3) (m := 4) (p' := 3) M3 hM3_mem hM3_cor hM3_row3 hM3_col3 prog''
  have progW3 := program_restrict_corner progB1
  -- Construct `M2' = mkOffDiag4 (outerMat uB e_0) (outerMat e_0 vC) ∈ borderZeroSubspace W''`!
  have hB2_eq : rightAct Q2.trans.mat (outerMat uB vB) = outerMat uB (vbasis ⟨0, by omega⟩) := by
    rw [← flatMat_unflatMat (rightAct Q2.trans.mat (outerMat uB vB))]
    unfold outerMat; congr 1; funext i; funext j
    simp only [rightAct, unflatMat_flatMat, matMulMat, InvMat.trans, matTrans]
    have hq := congrFun hQ2 j
    simp only [matMulVec, vdot] at hq
    rw [← hq, ← xorFin_and_left]
    apply xorFin_congr; intro t
    cases uB i <;> cases vB t <;> cases Q2.mat j t <;> rfl
  have hC2_eq : leftAct P2.mat (outerMat uC vC) = outerMat (vbasis ⟨0, by omega⟩) vC := by
    rw [← flatMat_unflatMat (leftAct P2.mat (outerMat uC vC))]
    unfold outerMat; congr 1; funext i; funext j
    simp only [leftAct, unflatMat_flatMat, matMulMat]
    have hp := congrFun hP2 i
    simp only [matMulVec, vdot] at hp
    rw [← hp, ← xorFin_and_right]
    apply xorFin_congr; intro t
    cases P2.mat i t <;> cases uC t <;> cases vC j <;> rfl
  let M2' : Vec (4 * 4) := mkOffDiag4 (outerMat uB (vbasis ⟨0, by omega⟩)) (outerMat (vbasis ⟨0, by omega⟩) vC)
  have hM2'_mem : W''.mem M2' := by
    have h := hmem_W'' (outerMat uB vB)
    rwa [hphi_rk1, hB2_eq, hC2_eq] at h
  have hM2'_border : (borderZeroSubspace W'').mem M2' := by
    refine ⟨hM2'_mem, fun c => ?_, fun r => ?_⟩
    · simp only [M2', mkOffDiag4, unflatMat_flatMat, show ¬ ((3 : Nat) < 2) by omega, ↓reduceDIte]
      by_cases hc : c.val < 2
      · simp [hc, unflatMat_outerMat, vbasis]
      · simp [hc]
    · simp only [M2', mkOffDiag4, unflatMat_flatMat]
      by_cases hr : r.val < 2
      · simp [hr, unflatMat_outerMat, vbasis]
      · simp [hr, show ¬ ((3 : Nat) < 2) by omega]
  let M2_3 : Vec (3 * 3) := flatMat fun i c => unflatMat M2' ⟨i.val, by omega⟩ ⟨c.val, by omega⟩
  have hM2_3_mem : (cornerSubspace W'').mem M2_3 :=
    ⟨M2', hM2'_border, fun i c => by simp [M2_3, unflatMat_flatMat]⟩
  have hM2_3_cor : unflatMat M2_3 ⟨2, by omega⟩ ⟨2, by omega⟩ = false := by
    simp [M2_3, M2', mkOffDiag4, unflatMat_flatMat]
  have hM2_3_col2 : ∃ r1 : Fin 3, unflatMat M2_3 r1 ⟨2, by omega⟩ = true := by
    have hex : ∃ i0 : Fin 2, uB i0 = true := Classical.byContradiction fun hnone =>
      huB_nz (funext fun i => match hi : uB i with | false => rfl | true => False.elim (hnone ⟨i, hi⟩))
    obtain ⟨i0, hi0⟩ := hex
    refine ⟨⟨i0.val, by omega⟩, ?_⟩
    simp [M2_3, M2', mkOffDiag4, unflatMat_flatMat, i0.isLt, unflatMat_outerMat, vbasis, hi0]
  have hM2_3_row2 : ∃ c1 : Fin 3, unflatMat M2_3 ⟨2, by omega⟩ c1 = true := by
    have hex : ∃ j0 : Fin 2, vC j0 = true := Classical.byContradiction fun hnone =>
      hvC_nz (funext fun j => match hj : vC j with | false => rfl | true => False.elim (hnone ⟨j, hj⟩))
    obtain ⟨j0, hj0⟩ := hex
    refine ⟨⟨j0.val, by omega⟩, ?_⟩
    simp [M2_3, M2', mkOffDiag4, unflatMat_flatMat, j0.isLt, unflatMat_outerMat, vbasis, hj0]
  -- Step 2: `mixed_border_elim` on `3 × 3` with `M2_3` (`+8` gates) → `cornerSubspace (cornerSubspace W'') = fullSpace (2 * 2)`!
  obtain ⟨r2, hr2, progB2⟩ := mixed_border_elim (n' := 2) (m := 4) (p' := 2) M2_3 hM2_3_mem hM2_3_cor hM2_3_row2 hM2_3_col2 progW3
  have progW2 := program_restrict_corner progB2
  have hfull2 : ∀ u : Vec (2 * 2), (cornerSubspace (cornerSubspace W'')).mem u := by
    intro u
    let w4 : Vec (4 * 4) := flatMat fun i c =>
      if hi : i.val < 2 then if hc : c.val < 2 then unflatMat u ⟨i.val, hi⟩ ⟨c.val, hc⟩ else false else false
    have hw4_TL : TL.mem w4 := fun i c hic => by
      rw [unflatMat_flatMat]
      rcases hic with hi | hc
      · simp [show ¬ (i.val < 2) by omega]
      · by_cases hi : i.val < 2 <;> simp [hi, show ¬ (c.val < 2) by omega]
    let w3 : Vec (3 * 3) := flatMat fun i c =>
      if hi : i.val < 2 then if hc : c.val < 2 then unflatMat u ⟨i.val, hi⟩ ⟨c.val, hc⟩ else false else false
    have hw3_mem : (cornerSubspace W'').mem w3 :=
      ⟨w4, ⟨hTL_in_W'' w4 hw4_TL, fun c => hw4_TL ⟨3, by omega⟩ c (Or.inl (by dsimp; omega)),
            fun r => hw4_TL r ⟨3, by omega⟩ (Or.inr (by dsimp; omega))⟩,
       fun i c => by simp [w3, w4, unflatMat_flatMat]⟩
    refine ⟨w3, ⟨hw3_mem, fun c => by simp [w3, unflatMat_flatMat],
            fun r => by by_cases hr : r.val < 2 <;> simp [w3, unflatMat_flatMat, hr]⟩,
      fun i c => by simp [w3, unflatMat_flatMat, i.isLt, c.isLt]⟩
  have progFull2 : Program r2 (rectInputs 2 4 2) (subspaceFamily (fullSpace (2 * 2))) :=
    decode progW2 (fun _ ⟨u, _, hf⟩ => .base _ ⟨u, hfull2 u, hf⟩)
  have h13 := two_by_p_subspace_lower (m := 4) (p := 2) (by omega) 4 (fullSpace (2 * 2))
    (dim_fullSpace 4) (by rw [kerRight_fullSpace 2 2 (by omega)]; omega) progFull2
  rw [kerRight_fullSpace 2 2 (by omega)] at h13
  omega

/-- **Border-Kernel Rank-1 Collapse Theorem (`singular_n_subspace_lower`, ALL `n ≥ 3`):**
    For EVERY `n ≥ 3` and EVERY `n`-dimensional subspace `V ⊆ F_2^{n × n}` with minimum rank
    `≥ n - 1` containing at least one singular nonzero matrix (`matRank < n`), every unrestricted
    Boolean XOR–AND circuit computing `V^⊥` requires at least **`2 * n^2 - n` AND gates**! -/
theorem singular_n_subspace_lower {n k : Nat} (hn : 3 ≤ n) (V : Subspace (n * n))
    (hdimV : dim V = n)
    (hmin : ∀ M, V.mem M → M ≠ vzero → n - 1 ≤ matRank M)
    (hsing : ∃ M, V.mem M ∧ M ≠ vzero ∧ matRank M < n)
    (prog : Program k (rectInputs n n n) (subspaceFamily (perpSubspace V))) :
    2 * n * n - n ≤ k := by
  -- Step 1: `division_algebra_duality` gives a rank-1 matrix `outerMat u0 v0 ∈ V^⊥`!
  have hex_rk1 : ∃ u0 v0 : Vec n, u0 ≠ vzero ∧ v0 ≠ vzero ∧ (perpSubspace V).mem (outerMat u0 v0) :=
    Classical.byContradiction fun hnone => by
      obtain ⟨M, hMV, hMnz, hMlt⟩ := hsing
      have hall := (division_algebra_duality V hdimV).mpr (fun u v hu hv hmem => hnone ⟨u, v, hu, hv, hmem⟩)
      have := hall M hMV hMnz; omega
  obtain ⟨u0, v0, hu0, hv0, hrk1⟩ := hex_rk1
  -- Step 2: Move `outerMat u0 v0` to `E_{0,0} = outerMat e_0 e_0 ∈ W1 = perpSubspace V1`!
  have hli_u0 : LinIndep (fun _ : Fin 1 => u0) := fun c hc i => by
    have hi : i = 0 := Fin.ext (by omega); rw [hi]
    cases hc0 : c 0
    · rfl
    · exfalso; apply hu0; funext idx; have := congrFun hc idx; simpa [vcomb, xorFin, hc0, vzero] using this
  have hli_v0 : LinIndep (fun _ : Fin 1 => v0) := fun c hc i => by
    have hi : i = 0 := Fin.ext (by omega); rw [hi]
    cases hc0 : c 0
    · rfl
    · exfalso; apply hv0; funext idx; have := congrFun hc idx; simpa [vcomb, xorFin, hc0, vzero] using this
  obtain ⟨P0, hP0⟩ := invMat_extending (fun _ : Fin 1 => u0) hli_u0
  obtain ⟨Q0, hQ0⟩ := invMat_extending (fun _ : Fin 1 => v0) hli_v0
  -- `P0.trans.mat * e_0 = u0` and `Q0.mat` has row `0 = v0`, so `P0.trans.inv * u0 = e_0` and `v0 * Q0.inv = e_0`!
  let V1 := rightSubspace Q0.trans (leftSubspace P0 V)
  let W1 := perpSubspace V1
  have hW1_iff : ∀ w, W1.mem w ↔ (rightSubspace Q0.symm (leftSubspace P0.trans.symm (perpSubspace V))).mem w := by
    intro w
    rw [perpSubspace_rightSubspace_iff]
    have hQ : Q0.trans.trans.symm = Q0.symm := by cases Q0; rfl
    rw [hQ]
    change (perpSubspace (leftSubspace P0 V)).mem (rightAct Q0.mat w) ↔ _
    exact perpSubspace_leftSubspace_iff P0 V (rightAct Q0.mat w)
  have progW1 : Program k (rectInputs n n n) (subspaceFamily W1) := by
    apply decode (program_rightSubspace Q0.symm (program_leftSubspace P0.trans.symm prog))
    rintro _ ⟨w, hw, rfl⟩
    exact .base _ ⟨w, (hW1_iff w).mp hw, rfl⟩
  have hdimV1 : dim V1 = n := by rw [dim_rightSubspace, dim_leftSubspace, hdimV]
  have hminV1 : ∀ M, V1.mem M → M ≠ vzero → n - 1 ≤ matRank M := by
    intro M hM hnz
    have h1 := matRank_rightAct Q0.trans (rightAct Q0.trans.inv M)
    rw [rightAct_comp, Q0.trans.inv_mul, rightAct_id] at h1
    have h2 := matRank_leftAct P0 (leftAct P0.inv (rightAct Q0.trans.inv M))
    rw [leftAct_comp, P0.mul_inv, leftAct_id] at h2
    have hnz' : leftAct P0.inv (rightAct Q0.trans.inv M) ≠ vzero := fun h0 => hnz (by
      have h3 := congrArg (rightAct Q0.trans.mat) (congrArg (leftAct P0.mat) h0)
      rw [leftAct_comp, P0.mul_inv, leftAct_id, rightAct_comp, Q0.trans.inv_mul, rightAct_id,
          leftAct_zero, rightAct_zero] at h3; exact h3)
    have h3 := hmin _ hM hnz'
    omega
  have hE00_W1 : W1.mem (outerMat (vbasis ⟨0, by omega⟩) (vbasis ⟨0, by omega⟩)) := by
    rw [hW1_iff]
    have hAct : leftAct P0.trans.mat (rightAct Q0.mat (outerMat (vbasis ⟨0, by omega⟩) (vbasis ⟨0, by omega⟩))) =
        outerMat u0 v0 := by
      rw [← flatMat_unflatMat (leftAct P0.trans.mat (rightAct Q0.mat (outerMat (vbasis ⟨0, by omega⟩) (vbasis ⟨0, by omega⟩))))]
      unfold outerMat; congr 1; funext i; funext j
      simp only [leftAct, rightAct, unflatMat_flatMat, matMulMat, InvMat.trans, matTrans]
      rw [xorFin_single ⟨0, by omega⟩ _ (fun t ht => by
        rw [xorFin_congr (g := fun _ => false) (fun s => by simp [vbasis, ht.symm]), xorFin_zero, Bool.and_false])]
      rw [xorFin_single ⟨0, by omega⟩ _ (fun s hs => by simp [vbasis, hs.symm])]
      simp only [vbasis, decide_true, Bool.true_and]
      rw [congrFun (hP0 ⟨0, by omega⟩) i, congrFun (hQ0 ⟨0, by omega⟩) j]
    change (perpSubspace V).mem (leftAct P0.trans.mat (rightAct Q0.mat _))
    rwa [hAct]
  -- Step 3: Border-Kernel Lemma (`2 * (n - 1) > n` for `n ≥ 3`) yields nonzero `(u1, v1)` putting
  -- `borderMat u1 v1 ∈ W1` (with `(0, 0)` entry 0)!
  let borderMat : Vec ((n - 1) + (n - 1)) → Vec (n * n) := fun x =>
    flatMat fun i j =>
      if hi : i.val = 0 then
        if hj : j.val = 0 then false else x ⟨(n - 1) + (j.val - 1), by omega⟩
      else
        if hj : j.val = 0 then x ⟨i.val - 1, by omega⟩ else false
  have hborder_lin : ∀ x y, borderMat (vxor x y) = vxor (borderMat x) (borderMat y) := fun x y => by
    rw [← flatMat_unflatMat (vxor (borderMat x) (borderMat y))]
    unfold borderMat; congr 1; funext i; funext j
    rw [unflatMat_xor, unflatMat_flatMat, unflatMat_flatMat]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj, vxor]
  obtain ⟨BV1, hBV1⟩ := exists_basis_dim V1
  let phiB : Vec ((n - 1) + (n - 1)) → Vec (dim V1) := fun x s => vdot (BV1 s) (borderMat x)
  have hphiB_lin : ∀ x y, phiB (vxor x y) = vxor (phiB x) (phiB y) := fun x y => funext fun s => by
    simp only [phiB, hborder_lin, vdot_xor_right]; rfl
  have hkerB_pos : 1 ≤ dim (kerIn (fullSpace ((n - 1) + (n - 1))) phiB hphiB_lin) := by
    have hrn := rank_nullity (fullSpace ((n - 1) + (n - 1))) phiB hphiB_lin
    rw [dim_fullSpace] at hrn
    have him_le : dim (imOf (fullSpace ((n - 1) + (n - 1))) phiB hphiB_lin) ≤ dim V1 := dim_le _
    omega
  obtain ⟨Bker, hBker⟩ := exists_basis_dim (kerIn (fullSpace ((n - 1) + (n - 1))) phiB hphiB_lin)
  let x0 := Bker ⟨0, hkerB_pos⟩
  have hx0_nz : x0 ≠ vzero := fun h0 => by
    have hc := hBker.1 (vbasis ⟨0, hkerB_pos⟩) (by rw [vcomb_basis]; exact h0) ⟨0, hkerB_pos⟩
    simp [vbasis] at hc
  have hMb_W1 : W1.mem (borderMat x0) := by
    intro M hMV
    obtain ⟨c, rfl⟩ := hBV1.2.2 M hMV
    rw [vdot_vcomb_left]
    rw [xorFin_congr (g := fun _ => false) (fun s => by
      have hs := congrFun (hBker.2.1 ⟨0, hkerB_pos⟩).2 s
      simp only [phiB, vzero] at hs
      rw [hs, Bool.and_false]), xorFin_zero]
  let u1 : Vec n := fun i => if h : i.val = 0 then false else x0 ⟨i.val - 1, by omega⟩
  let v1 : Vec n := fun j => if h : j.val = 0 then false else x0 ⟨(n - 1) + (j.val - 1), by omega⟩
  have hMb_eq : borderMat x0 = vxor (outerMat u1 (vbasis ⟨0, by omega⟩)) (outerMat (vbasis ⟨0, by omega⟩) v1) := by
    rw [← flatMat_unflatMat (vxor _ _)]
    unfold borderMat; congr 1; funext i; funext j
    rw [unflatMat_xor, unflatMat_outerMat, unflatMat_outerMat]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp [hi, hj, u1, v1]
    · have hi0 : (⟨0, by omega⟩ : Fin n) = i := Fin.ext hi.symm
      simp [hi, hj, u1, v1, vbasis, hi0]
    · have hj0 : (⟨0, by omega⟩ : Fin n) = j := Fin.ext hj.symm
      simp [hi, hj, u1, v1, vbasis, hj0]
    · have hine : (⟨0, by omega⟩ : Fin n) ≠ i := fun h => hi (congrArg Fin.val h).symm
      have hjne : (⟨0, by omega⟩ : Fin n) ≠ j := fun h => hj (congrArg Fin.val h).symm
      simp [hi, hj, u1, v1, vbasis, hine, hjne]
  have huv_nz : u1 ≠ vzero ∨ v1 ≠ vzero := Classical.byContradiction fun hboth => by
    have hu10 : u1 = vzero := Classical.byContradiction fun h => hboth (Or.inl h)
    have hv10 : v1 = vzero := Classical.byContradiction fun h => hboth (Or.inr h)
    apply hx0_nz; funext idx
    by_cases hlt : idx.val < n - 1
    · have h := congrFun hu10 ⟨idx.val + 1, by omega⟩
      simpa [u1, vzero] using h
    · have h := congrFun hv10 ⟨idx.val - (n - 1) + 1, by omega⟩
      have hidx : (⟨(n - 1) + (idx.val - (n - 1)), by omega⟩ : Fin ((n - 1) + (n - 1))) = idx :=
        Fin.ext (by dsimp; omega)
      simp only [v1, vzero, show idx.val - (n - 1) + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, hidx] at h
      exact h
  -- Shared closure once we have `V*` (`dim = n`, `minRank ≥ n - 1`), `W* = perpSubspace V*`, `Program k ... W*`,
  -- AND `G = W* ∩ top2Space n` contains EITHER full-col `{E_{00}, E_{10}}` OR nilpotent `{E_{00}, E_{01}+E_{10}}`!
  have hfinish : ∀ (Vs : Subspace (n * n)),
      dim Vs = n →
      (∀ M, Vs.mem M → M ≠ vzero → n - 1 ≤ matRank M) →
      Program k (rectInputs n n n) (subspaceFamily (perpSubspace Vs)) →
      (perpSubspace Vs).mem (outerMat (vbasis ⟨0, by omega⟩) (vbasis ⟨0, by omega⟩)) →
      ((perpSubspace Vs).mem (outerMat (vbasis ⟨1, by omega⟩) (vbasis ⟨0, by omega⟩)) ∨
       (perpSubspace Vs).mem (vxor (outerMat (vbasis ⟨1, by omega⟩) (vbasis ⟨0, by omega⟩))
                                   (outerMat (vbasis ⟨0, by omega⟩) (vbasis ⟨1, by omega⟩)))) →
      2 * n * n - n ≤ k := by
    intro Vs hdimVs hminVs progWs hE00 hWit
    let Ws := perpSubspace Vs
    let G := interSubspace Ws (top2Space n)
    have hG_top : ∀ w, G.mem w → (top2Space n).mem w := fun _ hw => hw.2
    -- `dim G ≥ 2 * n - n = n`!
    obtain ⟨BVs, hBVs⟩ := exists_basis_dim Vs
    let evalVs : Vec (n * n) → Vec (dim Vs) := fun M s => vdot (BVs s) M
    have heval_lin : ∀ M1 M2, evalVs (vxor M1 M2) = vxor (evalVs M1) (evalVs M2) := fun M1 M2 =>
      funext fun s => vdot_xor_right (BVs s) M1 M2
    have hG_eq : ∀ M, G.mem M ↔ (kerIn (top2Space n) evalVs heval_lin).mem M := by
      intro M; constructor
      · rintro ⟨hMW, hMT⟩; exact ⟨hMT, funext fun s => hMW (BVs s) (hBVs.2.1 s)⟩
      · rintro ⟨hMT, hker⟩
        refine ⟨fun v hv => ?_, hMT⟩
        obtain ⟨c, rfl⟩ := hBVs.2.2 v hv
        rw [vdot_vcomb_left]
        rw [xorFin_congr (g := fun _ => false) (fun s => by
          have hs := congrFun hker s; simp only [evalVs, vzero] at hs; rw [hs, Bool.and_false]), xorFin_zero]
    have hdimG_ge : n ≤ dim G := by
      rw [dim_eq_of_mem_iff hG_eq]
      have hrn := rank_nullity (top2Space n) evalVs heval_lin
      rw [dim_top2Space (by omega)] at hrn
      have him_le : dim (imOf (top2Space n) evalVs heval_lin) ≤ dim Vs := dim_le _
      omega
    have hrrWs : rrank Ws = n :=
      rrank_perp_eq_n hn (fun _ h => h) (by omega) (Or.inr rfl) (fun v hv hnz => by have := hminVs v hv hnz; omega)
    have hLWs : lrank Ws = n := by
      have htrV : ∀ v, (transposeSubspace Vs).mem v → v ≠ vzero → 2 ≤ matRank v := by
        rintro _ ⟨M, hM, rfl⟩ hnz
        have hMnz : M ≠ vzero := fun h0 => hnz (by rw [h0]; funext idx; simp [matTransposeVec, flatMat, unflatMat_zero, vzero])
        rw [matRank_transpose]; have := hminVs M hM hMnz; omega
      have htr_perp : ∀ w, (transposeSubspace Ws).mem w ↔ (perpSubspace (transposeSubspace Vs)).mem w := by
        intro w; constructor
        · rintro ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
          have hdot : vdot (matTransposeVec v) (matTransposeVec u) = vdot v u := by
            rw [vdot_unflatMat, vdot_unflatMat]
            simp only [matTransposeVec, unflatMat_flatMat, vdot]
            rw [xorFin_comm n n]
          rw [hdot]; exact hu v hv
        · intro hw
          refine ⟨matTransposeVec w, fun v hv => ?_, matTransposeVec_invol w⟩
          have h := hw (matTransposeVec v) ⟨v, hv, rfl⟩
          have hdot : vdot (matTransposeVec v) w = vdot v (matTransposeVec w) := by
            rw [vdot_unflatMat, vdot_unflatMat]
            simp only [matTransposeVec, unflatMat_flatMat, vdot]
            rw [xorFin_comm n n]
          rwa [← hdot]
      unfold lrank
      rw [show transposeSubspace Ws = perpSubspace (transposeSubspace Vs) from eq_subspace_of_mem_iff htr_perp]
      exact rrank_perp_eq_n hn (fun _ h => h) (by rw [dim_transposeSubspace]; omega) (Or.inr rfl) htrV
    have hG_2rr := (dim_le_two_mul_rrank_of_top2 (by omega) hG_top).2
    have hrrG_le : rrank G ≤ n := rrank_le G
    let d := dim (kerRight G)
    have hd_eq : rrank G + d = n := by unfold d rrank; have := dim_le (kerRight G); omega
    have h2d : 2 * d ≤ n := by omega
    have h2n2 : (2 * n - 1) * n = 2 * n * n - n := by
      have h1 : (2 * n - 1) * n + n = 2 * n * n := by
        have : 2 * n - 1 + 1 = 2 * n := by omega
        rw [← Nat.add_one_mul, this]
      omega
    by_cases hd0 : d = 0
    · -- Subcase 1: `d = 0` (`rrank G = n`)! Eliminate `n - 2` rows, then use `full_col_lower_2m` or `nilpotent_pair_lower_3m`!
      have hrrG_n : rrank G = n := by omega
      have hn2 : 2 ≤ n := by omega
      obtain ⟨r1, hr1, progG⟩ := quotient_lrank_elim (G := G) (fun _ hw => hw.1) progWs
      have hLG : lrank G ≤ 2 := (dim_le_two_mul_rrank_of_top2 hn2 hG_top).1
      have progG2 := program_restrict_top2 hn2 hG_top progG
      have hrrG2 : rrank (projTop2 hn2 G) = n := by rw [rrank_projTop2 hn2 hG_top, hrrG_n]
      have hE00_G2 : (projTop2 hn2 G).mem (mat2 (vbasis ⟨0, by omega⟩) vzero) := by
        refine ⟨outerMat (vbasis ⟨0, by omega⟩) (vbasis ⟨0, by omega⟩),
          ⟨hE00, fun i hi c => by
            rw [unflatMat_outerMat]
            have hne : (⟨0, by omega⟩ : Fin n) ≠ i := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp [vbasis, hne]⟩, ?_⟩
        intro i; match i with
        | ⟨0, _⟩ => funext c; rw [unflatMat_mat2_0, unflatMat_outerMat]; simp [vbasis]
        | ⟨1, _⟩ => funext c; rw [unflatMat_mat2_1, unflatMat_outerMat]; simp [vbasis, vzero]
      have he0_nz : (vbasis (N := n) ⟨0, by omega⟩) ≠ vzero := fun h => by
        have := congrFun h ⟨0, by omega⟩; simp [vbasis, vzero] at this
      have hr1_ge : (n + 1) * n ≤ r1 := by
        rcases hWit with hE10 | hNil
        · -- Case A: Full column `span(mat2 e_0 0, mat2 0 e_0)`!
          have hE10_G2 : (projTop2 hn2 G).mem (mat2 vzero (vbasis ⟨0, by omega⟩)) := by
            refine ⟨outerMat (vbasis ⟨1, by omega⟩) (vbasis ⟨0, by omega⟩),
              ⟨hE10, fun i hi c => by
                rw [unflatMat_outerMat]
                have hne : (⟨1, by omega⟩ : Fin n) ≠ i := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                simp [vbasis, hne]⟩, ?_⟩
            intro i; match i with
            | ⟨0, _⟩ => funext c; rw [unflatMat_mat2_0, unflatMat_outerMat]; simp [vbasis, vzero]
            | ⟨1, _⟩ => funext c; rw [unflatMat_mat2_1, unflatMat_outerMat]; simp [vbasis]
          let SA := spanSubspace (pair2 (mat2 (vbasis (N := n) ⟨0, by omega⟩) vzero) (mat2 vzero (vbasis (N := n) ⟨0, by omega⟩)))
          have hSA_sub : ∀ w, SA.mem w → (projTop2 hn2 G).mem w := fun w hw =>
            span_mem_of_basis (fun i => by match i with | ⟨0, _⟩ => exact hE00_G2 | ⟨1, _⟩ => exact hE10_G2) hw
          have hrrSA : rrank SA ≤ 1 := by
            rw [← dim_rowSpan2_eq_rrank SA]
            have hsub : ∀ r, (rowSpan2 SA).mem r → (spanSubspace (fun _ : Fin 1 => vbasis ⟨0, by omega⟩)).mem r := by
              rintro _ ⟨a, b, ⟨ca, rfl⟩, ⟨cb, rfl⟩, rfl⟩
              refine ⟨fun _ => xor (ca ⟨0, by omega⟩) (cb ⟨1, by omega⟩), funext fun idx => ?_⟩
              simp only [vcomb, xorFin, Bool.xor_false, vxor]
              have ha0 : unflatMat (vcomb ca (pair2 (mat2 (vbasis ⟨0, by omega⟩) vzero) (mat2 vzero (vbasis ⟨0, by omega⟩)))) ⟨0, by omega⟩ idx =
                  (ca ⟨0, by omega⟩ && vbasis ⟨0, by omega⟩ idx) := by
                change xor (ca ⟨0, by omega⟩ && unflatMat (mat2 (vbasis ⟨0, by omega⟩) vzero) ⟨0, by omega⟩ idx)
                  (xor (ca ⟨1, by omega⟩ && unflatMat (mat2 vzero (vbasis ⟨0, by omega⟩)) ⟨0, by omega⟩ idx) false) = _
                rw [unflatMat_mat2_0, unflatMat_mat2_0]; simp [vzero]
              have hb1 : unflatMat (vcomb cb (pair2 (mat2 (vbasis ⟨0, by omega⟩) vzero) (mat2 vzero (vbasis ⟨0, by omega⟩)))) ⟨1, by omega⟩ idx =
                  (cb ⟨1, by omega⟩ && vbasis ⟨0, by omega⟩ idx) := by
                change xor (cb ⟨0, by omega⟩ && unflatMat (mat2 (vbasis ⟨0, by omega⟩) vzero) ⟨1, by omega⟩ idx)
                  (xor (cb ⟨1, by omega⟩ && unflatMat (mat2 vzero (vbasis ⟨0, by omega⟩)) ⟨1, by omega⟩ idx) false) = _
                rw [unflatMat_mat2_1, unflatMat_mat2_1]; simp [vzero]
              rw [ha0, hb1]
              cases ca ⟨0, by omega⟩ <;> cases cb ⟨1, by omega⟩ <;> cases vbasis (N := n) ⟨0, by omega⟩ idx <;> rfl
            exact Nat.le_trans (dim_mono hsub) (dim_span_le _)
          obtain ⟨r2, hr2, progSA⟩ := quotient_rrank_elim (dim (projTop2 hn2 G) - dim SA) rfl hSA_sub progG2
          have h2n := full_col_lower_2m (vbasis ⟨0, by omega⟩) he0_nz progSA
          rw [hrrG2] at hr2
          have hcoeff : (n - rrank SA) + 2 ≥ n + 1 := by omega
          have hmul : n * (n - rrank SA) + 2 * n ≥ (n + 1) * n := by
            calc n * (n - rrank SA) + 2 * n
                = (n - rrank SA + 2) * n := by rw [Nat.add_mul, Nat.mul_comm]
              _ ≥ (n + 1) * n := Nat.mul_le_mul_right n hcoeff
          omega
        · -- Case C: Nilpotent pair `span(mat2 e_0 0, mat2 e_1 e_0)`!
          have hNil_G2 : (projTop2 hn2 G).mem (mat2 (vbasis ⟨1, by omega⟩) (vbasis ⟨0, by omega⟩)) := by
            refine ⟨vxor (outerMat (vbasis ⟨1, by omega⟩) (vbasis ⟨0, by omega⟩))
                         (outerMat (vbasis ⟨0, by omega⟩) (vbasis ⟨1, by omega⟩)),
              ⟨hNil, fun i hi c => by
                rw [unflatMat_xor, unflatMat_outerMat, unflatMat_outerMat]
                have hne0 : (⟨0, by omega⟩ : Fin n) ≠ i := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                have hne1 : (⟨1, by omega⟩ : Fin n) ≠ i := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                simp [vbasis, hne0, hne1]⟩, ?_⟩
            intro i; match i with
            | ⟨0, _⟩ => funext c; rw [unflatMat_mat2_0, unflatMat_xor, unflatMat_outerMat, unflatMat_outerMat]; simp [vbasis]
            | ⟨1, _⟩ => funext c; rw [unflatMat_mat2_1, unflatMat_xor, unflatMat_outerMat, unflatMat_outerMat]; simp [vbasis]
          let SC := spanSubspace (pair2 (mat2 (vbasis (N := n) ⟨0, by omega⟩) vzero) (mat2 (vbasis (N := n) ⟨1, by omega⟩) (vbasis (N := n) ⟨0, by omega⟩)))
          have hSC_sub : ∀ w, SC.mem w → (projTop2 hn2 G).mem w := fun w hw =>
            span_mem_of_basis (fun i => by match i with | ⟨0, _⟩ => exact hE00_G2 | ⟨1, _⟩ => exact hNil_G2) hw
          have hrrSC : rrank SC ≤ 2 := by
            rw [← dim_rowSpan2_eq_rrank SC]
            let U2 := pair2 (vbasis (N := n) ⟨0, by omega⟩) (vbasis (N := n) ⟨1, by omega⟩)
            have hsub : ∀ r, (rowSpan2 SC).mem r → (spanSubspace U2).mem r := by
              rintro _ ⟨a, b, ⟨ca, rfl⟩, ⟨cb, rfl⟩, rfl⟩
              refine ⟨pair2 (xor (ca ⟨0, by omega⟩) (cb ⟨1, by omega⟩)) (ca ⟨1, by omega⟩), funext fun idx => ?_⟩
              have ha0 : unflatMat (vcomb ca (pair2 (mat2 (vbasis ⟨0, by omega⟩) vzero)
                    (mat2 (vbasis ⟨1, by omega⟩) (vbasis ⟨0, by omega⟩)))) ⟨0, by omega⟩ idx =
                  xor (ca ⟨0, by omega⟩ && vbasis ⟨0, by omega⟩ idx) (ca ⟨1, by omega⟩ && vbasis ⟨1, by omega⟩ idx) := by
                change xor (ca ⟨0, by omega⟩ && unflatMat (mat2 (vbasis ⟨0, by omega⟩) vzero) ⟨0, by omega⟩ idx)
                  (xor (ca ⟨1, by omega⟩ && unflatMat (mat2 (vbasis ⟨1, by omega⟩) (vbasis ⟨0, by omega⟩)) ⟨0, by omega⟩ idx) false) = _
                rw [unflatMat_mat2_0, unflatMat_mat2_0]; simp
              have hb1 : unflatMat (vcomb cb (pair2 (mat2 (vbasis ⟨0, by omega⟩) vzero)
                    (mat2 (vbasis ⟨1, by omega⟩) (vbasis ⟨0, by omega⟩)))) ⟨1, by omega⟩ idx =
                  (cb ⟨1, by omega⟩ && vbasis ⟨0, by omega⟩ idx) := by
                change xor (cb ⟨0, by omega⟩ && unflatMat (mat2 (vbasis ⟨0, by omega⟩) vzero) ⟨1, by omega⟩ idx)
                  (xor (cb ⟨1, by omega⟩ && unflatMat (mat2 (vbasis ⟨1, by omega⟩) (vbasis ⟨0, by omega⟩)) ⟨1, by omega⟩ idx) false) = _
                rw [unflatMat_mat2_1, unflatMat_mat2_1]; simp [vzero]
              simp only [vxor, vcomb, xorFin, Bool.xor_false, U2]
              have hsucc : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).succ = ⟨1, by omega⟩ := rfl
              rw [hsucc, ha0, hb1]
              simp only [pair2, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
              cases ca ⟨0, by omega⟩ <;> cases ca ⟨1, by omega⟩ <;> cases cb ⟨1, by omega⟩ <;>
                cases vbasis (N := n) ⟨0, by omega⟩ idx <;> cases vbasis (N := n) ⟨1, by omega⟩ idx <;> rfl
            exact Nat.le_trans (dim_mono hsub) (dim_span_le _)
          obtain ⟨r2, hr2, progSC⟩ := quotient_rrank_elim (dim (projTop2 hn2 G) - dim SC) rfl hSC_sub progG2
          have he1_nz : (vbasis (N := n) ⟨1, by omega⟩) ≠ vzero := fun h => by
            have := congrFun h ⟨1, by omega⟩; simp [vbasis, vzero] at this
          have he01_ne : (vbasis (N := n) ⟨1, by omega⟩) ≠ vbasis ⟨0, by omega⟩ := fun h => by
            have := congrFun h ⟨1, by omega⟩; simp [vbasis] at this
          have h3n := nilpotent_pair_lower_3m (vbasis ⟨0, by omega⟩) (vbasis ⟨1, by omega⟩) he0_nz he1_nz he01_ne progSC
          rw [hrrG2] at hr2
          have hcoeff : (n - rrank SC) + 3 ≥ n + 1 := by omega
          have hmul : n * (n - rrank SC) + 3 * n ≥ (n + 1) * n := by
            calc n * (n - rrank SC) + 3 * n
                = (n - rrank SC + 3) * n := by rw [Nat.add_mul, Nat.mul_comm]
              _ ≥ (n + 1) * n := Nat.mul_le_mul_right n hcoeff
          omega
      rw [hLWs] at hr1
      have hcoeff : (n - lrank G) + (n + 1) ≥ 2 * n - 1 := by omega
      have hmul : n * (n - lrank G) + (n + 1) * n ≥ (2 * n - 1) * n := by
        calc n * (n - lrank G) + (n + 1) * n
            = (n - lrank G + (n + 1)) * n := by rw [Nat.add_mul (n - lrank G) (n + 1) n, Nat.mul_comm n (n - lrank G)]
          _ ≥ (2 * n - 1) * n := Nat.mul_le_mul_right n hcoeff
      omega
    · -- `1 ≤ d`!
      by_cases hd_small : d + 3 ≤ n
      · -- Subcase 2: `1 ≤ d` and `d + 3 ≤ n` (ALL `n ≥ 5`, plus `n = 4, d = 1`)!
        have hHK_L := lrank_zeroCols_eq_n (Vprev := Vs) (V := Vs) (K := kerRight G)
          (fun _ h => h) (by omega) hminVs hd_small
        have h3 := three_step_top2_lower (by omega) hrrWs G (fun _ hw => hw.1) hG_top (by omega) hHK_L progWs
        omega
      · -- Only two residual cases: `(n = 3, d = 1)` and `(n = 4, d = 2)`!
        by_cases hn3 : n = 3
        · subst hn3
          have hdimWs : dim Ws = 6 := by have := dim_perpSubspace Vs; change dim Vs + dim Ws = 3 * 3 at this; omega
          have hrrG2 : rrank G = 2 := by omega
          have hcl := n3_d1_top2_closure hdimWs hrrWs hdimG_ge hrrG2 progWs
          omega
        · have hn4 : n = 4 := by omega
          subst hn4
          have hrrG2 : rrank G = 2 := by omega
          exact n4_d2_top2_closure Vs hdimVs hminVs hdimG_ge hrrG2 progWs
  -- Step 4: Dispatch on the 3 border-kernel cases `(u1 ≠ 0, v1 = 0)`, `(u1 = 0, v1 ≠ 0)`, `(u1 ≠ 0, v1 ≠ 0)`!
  have hli_e0 : ∀ w : Vec n, w ⟨0, by omega⟩ = false → w ≠ vzero →
      LinIndep (pair2 (vbasis (N := n) ⟨0, by omega⟩) w) := by
    intro w hw0 hwnz c hc
    have hc0 : c ⟨0, by omega⟩ = false := by
      have h0 := congrFun hc ⟨0, by omega⟩
      have hsucc : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).succ = ⟨1, by omega⟩ := rfl
      simp only [vcomb, xorFin, Bool.xor_false, hsucc, pair2, ↓reduceIte, show (1 : Nat) ≠ 0 by decide,
        vbasis, hw0, Bool.and_false, Bool.xor_false, vzero, decide_true, Bool.and_true] at h0
      exact h0
    have hc1 : c ⟨1, by omega⟩ = false := by
      cases h1 : c ⟨1, by omega⟩
      · rfl
      · exfalso; apply hwnz; funext idx
        have hi := congrFun hc idx
        have hsucc : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).succ = ⟨1, by omega⟩ := rfl
        simp only [vcomb, xorFin, Bool.xor_false, hsucc, pair2, ↓reduceIte, show (1 : Nat) ≠ 0 by decide,
          hc0, h1, Bool.false_and, Bool.true_and, Bool.false_xor, vzero] at hi
        exact hi
    intro i; match i with | ⟨0, _⟩ => exact hc0 | ⟨1, _⟩ => exact hc1
  by_cases hu1 : u1 ≠ vzero
  · by_cases hv1 : v1 ≠ vzero
    · -- Case C (`u1 ≠ 0, v1 ≠ 0`): nilpotent pair `{E_{00}, E_{10} + E_{01}}`!
      obtain ⟨P1, hP1⟩ := invMat_extending (pair2 (vbasis ⟨0, by omega⟩) u1) (hli_e0 u1 (by simp [u1]) hu1)
      obtain ⟨Q1, hQ1⟩ := invMat_extending (pair2 (vbasis ⟨0, by omega⟩) v1) (hli_e0 v1 (by simp [v1]) hv1)
      let V2 := rightSubspace Q1.trans (leftSubspace P1 V1)
      have hW2_iff : ∀ w, (perpSubspace V2).mem w ↔ (rightSubspace Q1.symm (leftSubspace P1.trans.symm W1)).mem w := by
        intro w; rw [perpSubspace_rightSubspace_iff]
        have hQ : Q1.trans.trans.symm = Q1.symm := by cases Q1; rfl
        rw [hQ]; change (perpSubspace (leftSubspace P1 V1)).mem (rightAct Q1.mat w) ↔ _
        exact perpSubspace_leftSubspace_iff P1 V1 (rightAct Q1.mat w)
      have progW2 : Program k (rectInputs n n n) (subspaceFamily (perpSubspace V2)) :=
        decode (program_rightSubspace Q1.symm (program_leftSubspace P1.trans.symm progW1))
          (fun _ ⟨w, hw, hf⟩ => .base _ ⟨w, (hW2_iff w).mp hw, hf⟩)
      have hact_outer : ∀ (a b : Fin 2),
          leftAct P1.trans.mat (rightAct Q1.mat (outerMat (vbasis ⟨a.val, by omega⟩) (vbasis ⟨b.val, by omega⟩))) =
          outerMat (pair2 (vbasis ⟨0, by omega⟩) u1 a) (pair2 (vbasis ⟨0, by omega⟩) v1 b) := by
        intro a b
        rw [← flatMat_unflatMat (leftAct P1.trans.mat (rightAct Q1.mat _))]
        unfold outerMat; congr 1; funext i; funext j
        simp only [leftAct, rightAct, unflatMat_flatMat, matMulMat, InvMat.trans, matTrans]
        rw [xorFin_single ⟨a.val, by omega⟩ _ (fun t ht => by
          rw [xorFin_congr (g := fun _ => false) (fun s => by simp [vbasis, ht.symm]), xorFin_zero, Bool.and_false])]
        rw [xorFin_single ⟨b.val, by omega⟩ _ (fun s hs => by simp [vbasis, hs.symm])]
        simp only [vbasis, decide_true, Bool.true_and]
        rw [congrFun (hP1 a) i, congrFun (hQ1 b) j]
      have hE00_2 : (perpSubspace V2).mem (outerMat (vbasis ⟨0, by omega⟩) (vbasis ⟨0, by omega⟩)) := by
        rw [hW2_iff]; change W1.mem (leftAct P1.trans.mat (rightAct Q1.mat _))
        rw [hact_outer ⟨0, by omega⟩ ⟨0, by omega⟩]; exact hE00_W1
      have hNil_2 : (perpSubspace V2).mem (vxor (outerMat (vbasis ⟨1, by omega⟩) (vbasis ⟨0, by omega⟩))
                                                (outerMat (vbasis ⟨0, by omega⟩) (vbasis ⟨1, by omega⟩))) := by
        rw [hW2_iff]; change W1.mem (leftAct P1.trans.mat (rightAct Q1.mat _))
        rw [rightAct_xor, leftAct_xor, hact_outer ⟨1, by omega⟩ ⟨0, by omega⟩, hact_outer ⟨0, by omega⟩ ⟨1, by omega⟩]
        simp only [pair2, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
        rw [← hMb_eq]; exact hMb_W1
      exact hfinish V2 (by rw [dim_rightSubspace, dim_leftSubspace, hdimV1]) (by
        intro M hM hnz
        have h1 := matRank_rightAct Q1.trans (rightAct Q1.trans.inv M)
        rw [rightAct_comp, Q1.trans.inv_mul, rightAct_id] at h1
        have h2 := matRank_leftAct P1 (leftAct P1.inv (rightAct Q1.trans.inv M))
        rw [leftAct_comp, P1.mul_inv, leftAct_id] at h2
        have hnz' : leftAct P1.inv (rightAct Q1.trans.inv M) ≠ vzero := fun h0 => hnz (by
          have h3 := congrArg (rightAct Q1.trans.mat) (congrArg (leftAct P1.mat) h0)
          rw [leftAct_comp, P1.mul_inv, leftAct_id, rightAct_comp, Q1.trans.inv_mul, rightAct_id,
              leftAct_zero, rightAct_zero] at h3; exact h3)
        have h3 := hminV1 _ hM hnz'; omega) progW2 hE00_2 (Or.inr hNil_2)
    · -- Case A (`u1 ≠ 0, v1 = 0`): full column `{E_{00}, E_{10}}`!
      have hv10 : v1 = vzero := Classical.byContradiction hv1
      obtain ⟨P1, hP1⟩ := invMat_extending (pair2 (vbasis ⟨0, by omega⟩) u1) (hli_e0 u1 (by simp [u1]) hu1)
      let V2 := leftSubspace P1 V1
      have hW2_iff : ∀ w, (perpSubspace V2).mem w ↔ (leftSubspace P1.trans.symm W1).mem w :=
        perpSubspace_leftSubspace_iff P1 V1
      have progW2 : Program k (rectInputs n n n) (subspaceFamily (perpSubspace V2)) :=
        decode (program_leftSubspace P1.trans.symm progW1)
          (fun _ ⟨w, hw, hf⟩ => .base _ ⟨w, (hW2_iff w).mp hw, hf⟩)
      have hact_outer : ∀ (a : Fin 2),
          leftAct P1.trans.mat (outerMat (vbasis (N := n) ⟨a.val, by have := a.isLt; omega⟩) (vbasis (N := n) ⟨0, by omega⟩)) =
          outerMat (pair2 (vbasis (N := n) ⟨0, by omega⟩) u1 a) (vbasis (N := n) ⟨0, by omega⟩) := by
        intro a
        rw [← flatMat_unflatMat (leftAct P1.trans.mat _)]
        unfold outerMat; congr 1; funext i; funext j
        simp only [leftAct, unflatMat_flatMat, matMulMat, InvMat.trans, matTrans]
        rw [xorFin_single ⟨a.val, by have := a.isLt; omega⟩ _ (fun t ht => by simp [vbasis, ht.symm])]
        simp only [vbasis, decide_true, Bool.true_and]
        rw [congrFun (hP1 a) i]
      have hE00_2 : (perpSubspace V2).mem (outerMat (vbasis ⟨0, by omega⟩) (vbasis ⟨0, by omega⟩)) := by
        rw [hW2_iff]; change W1.mem (leftAct P1.trans.mat _)
        rw [hact_outer ⟨0, by omega⟩]; exact hE00_W1
      have hE10_2 : (perpSubspace V2).mem (outerMat (vbasis ⟨1, by omega⟩) (vbasis ⟨0, by omega⟩)) := by
        rw [hW2_iff]; change W1.mem (leftAct P1.trans.mat _)
        rw [hact_outer ⟨1, by omega⟩]; simp only [pair2, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        have hMb' : borderMat x0 = outerMat u1 (vbasis ⟨0, by omega⟩) := by
          rw [hMb_eq, hv10]
          have hz : outerMat (vbasis (N := n) ⟨0, by omega⟩) (vzero (N := n)) = vzero := funext fun idx => by
            simp [outerMat, flatMat, vzero]
          rw [hz, vxor_zero_right]
        rw [← hMb']; exact hMb_W1
      exact hfinish V2 (by rw [dim_leftSubspace, hdimV1]) (by
        intro M hM hnz
        have h2 := matRank_leftAct P1 (leftAct P1.inv M)
        rw [leftAct_comp, P1.mul_inv, leftAct_id] at h2
        have hnz' : leftAct P1.inv M ≠ vzero := fun h0 => hnz (by
          have h3 := congrArg (leftAct P1.mat) h0
          rw [leftAct_comp, P1.mul_inv, leftAct_id, leftAct_zero] at h3; exact h3)
        have h3 := hminV1 _ hM hnz'; omega) progW2 hE00_2 (Or.inl hE10_2)
  · -- Case B (`u1 = 0, v1 ≠ 0`): transpose `W1`, then full column `{E_{00}, E_{10}}`!
    have hu10 : u1 = vzero := Classical.byContradiction hu1
    have hv1 : v1 ≠ vzero := by rcases huv_nz with h | h; exact False.elim (hu1 h); exact h
    let V1t := transposeSubspace V1
    have hW1t_iff : ∀ w, (perpSubspace V1t).mem w ↔ (transposeSubspace W1).mem w := by
      intro w; constructor
      · intro hw
        refine ⟨matTransposeVec w, fun v hv => ?_, matTransposeVec_invol w⟩
        have h := hw (matTransposeVec v) ⟨v, hv, rfl⟩
        have hdot : vdot (matTransposeVec v) w = vdot v (matTransposeVec w) := by
          rw [vdot_unflatMat, vdot_unflatMat]; simp only [matTransposeVec, unflatMat_flatMat, vdot]; rw [xorFin_comm n n]
        rwa [← hdot]
      · rintro ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        have hdot : vdot (matTransposeVec v) (matTransposeVec u) = vdot v u := by
          rw [vdot_unflatMat, vdot_unflatMat]; simp only [matTransposeVec, unflatMat_flatMat, vdot]; rw [xorFin_comm n n]
        rw [hdot]; exact hu v hv
    have progW1t : Program k (rectInputs n n n) (subspaceFamily (perpSubspace V1t)) :=
      decode (program_transpose progW1) (fun _ ⟨w, hw, hf⟩ => .base _ ⟨w, (hW1t_iff w).mp hw, hf⟩)
    obtain ⟨P1, hP1⟩ := invMat_extending (pair2 (vbasis ⟨0, by omega⟩) v1) (hli_e0 v1 (by simp [v1]) hv1)
    let V2 := leftSubspace P1 V1t
    have hW2_iff : ∀ w, (perpSubspace V2).mem w ↔ (leftSubspace P1.trans.symm (perpSubspace V1t)).mem w :=
      perpSubspace_leftSubspace_iff P1 V1t
    have progW2 : Program k (rectInputs n n n) (subspaceFamily (perpSubspace V2)) :=
      decode (program_leftSubspace P1.trans.symm progW1t)
        (fun _ ⟨w, hw, hf⟩ => .base _ ⟨w, (hW2_iff w).mp hw, hf⟩)
    have hact_outer : ∀ (a : Fin 2),
        leftAct P1.trans.mat (outerMat (vbasis (N := n) ⟨a.val, by have := a.isLt; omega⟩) (vbasis (N := n) ⟨0, by omega⟩)) =
        outerMat (pair2 (vbasis (N := n) ⟨0, by omega⟩) v1 a) (vbasis (N := n) ⟨0, by omega⟩) := by
      intro a
      rw [← flatMat_unflatMat (leftAct P1.trans.mat _)]
      unfold outerMat; congr 1; funext i; funext j
      simp only [leftAct, unflatMat_flatMat, matMulMat, InvMat.trans, matTrans]
      rw [xorFin_single ⟨a.val, by have := a.isLt; omega⟩ _ (fun t ht => by simp [vbasis, ht.symm])]
      simp only [vbasis, decide_true, Bool.true_and]
      rw [congrFun (hP1 a) i]
    have htr_outer : ∀ a b : Vec n, matTransposeVec (outerMat a b) = outerMat b a := fun a b => by
      unfold matTransposeVec outerMat; simp only [unflatMat_flatMat]
      congr 1; funext i; funext j; exact Bool.and_comm _ _
    have hE00_2 : (perpSubspace V2).mem (outerMat (vbasis ⟨0, by omega⟩) (vbasis ⟨0, by omega⟩)) := by
      rw [hW2_iff]; change (perpSubspace V1t).mem (leftAct P1.trans.mat _)
      rw [hact_outer ⟨0, by omega⟩, hW1t_iff]
      exact ⟨outerMat (vbasis ⟨0, by omega⟩) (vbasis ⟨0, by omega⟩), hE00_W1, htr_outer _ _⟩
    have hE10_2 : (perpSubspace V2).mem (outerMat (vbasis ⟨1, by omega⟩) (vbasis ⟨0, by omega⟩)) := by
      rw [hW2_iff]; change (perpSubspace V1t).mem (leftAct P1.trans.mat _)
      rw [hact_outer ⟨1, by omega⟩]; simp only [pair2, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      rw [hW1t_iff]
      have hMb' : borderMat x0 = outerMat (vbasis ⟨0, by omega⟩) v1 := by
        rw [hMb_eq, hu10]
        have hz : outerMat (vzero (N := n)) (vbasis (N := n) ⟨0, by omega⟩) = vzero := funext fun idx => by
          simp [outerMat, flatMat, vzero]
        rw [hz, vxor_zero_left]
      exact ⟨borderMat x0, hMb_W1, by rw [hMb', htr_outer]⟩
    exact hfinish V2 (by rw [dim_leftSubspace, dim_transposeSubspace, hdimV1]) (by
      intro M hM hnz
      have h2 := matRank_leftAct P1 (leftAct P1.inv M)
      rw [leftAct_comp, P1.mul_inv, leftAct_id] at h2
      obtain ⟨M0, hM0, hEq⟩ := hM
      have hM0nz : M0 ≠ vzero := fun h0 => hnz (by
        have h3 := congrArg (leftAct P1.mat) hEq
        rw [leftAct_comp, P1.mul_inv, leftAct_id, h0] at h3
        have hz : matTransposeVec (n := n) (p := n) vzero = vzero := funext fun idx => by
          simp [matTransposeVec, flatMat, unflatMat_zero, vzero]
        rw [hz, leftAct_zero] at h3; exact h3.symm)
      have h3 := hminV1 M0 hM0 hM0nz
      rw [h2, ← hEq, matRank_transpose]; exact h3) progW2 hE00_2 (Or.inl hE10_2)

/-! ### Section 6: Unconditional Singular-Hyperplane Breaking & Division-Algebra Dichotomy (`∀ n ≥ 3`) -/

/-- Master inductive dual peeling from `V` (`dim V ≤ n`, `minRank(V \ {0}) ≥ n - 1`):
    either `2 * n^2 - dim V ≤ k`, OR peeling `n - dim V` gates reaches an `n`-dimensional
    all-invertible division algebra `Vn ⊇ V` (with `Vn^⊥` rank-1-free) computed in `k - (n - dim V)` gates. -/
theorem peel_to_division_algebra {n : Nat} (hn : 3 ≤ n) :
    ∀ (d : Nat) {k : Nat} (V : Subspace (n * n)),
      n - dim V = d →
      dim V ≤ n →
      (∀ M, V.mem M → M ≠ vzero → n - 1 ≤ matRank M) →
      Program k (rectInputs n n n) (subspaceFamily (perpSubspace V)) →
      (2 * n * n - dim V ≤ k) ∨
      ∃ Vn : Subspace (n * n),
        (∀ v, V.mem v → Vn.mem v) ∧
        dim Vn = n ∧
        (∀ M, Vn.mem M → M ≠ vzero → matRank M = n) ∧
        (∀ u v : Vec n, u ≠ vzero → v ≠ vzero → ¬ (perpSubspace Vn).mem (outerMat u v)) ∧
        Program (k - d) (rectInputs n n n) (subspaceFamily (perpSubspace Vn)) := by
  intro d
  induction d with
  | zero =>
    intro k V hd hle hmin prog
    have hdimV : dim V = n := by omega
    by_cases hsing : ∃ M, V.mem M ∧ M ≠ vzero ∧ matRank M < n
    · left
      rw [hdimV]
      exact singular_n_subspace_lower hn V hdimV hmin hsing prog
    · right
      have hall : ∀ M, V.mem M → M ≠ vzero → matRank M = n := fun M hMV hMnz =>
        Classical.byContradiction fun hne => by
          have hlt : matRank M < n := by have := matRank_le_left M; omega
          exact hsing ⟨M, hMV, hMnz, hlt⟩
      refine ⟨V, fun _ h => h, hdimV, hall, (division_algebra_duality V hdimV).mp hall, ?_⟩
      simpa using prog
  | succ d ih =>
    intro k V hd hle hmin prog
    have hltV : dim V < n := by omega
    have hrrW : rrank (perpSubspace V) = n :=
      rrank_perp_eq_n hn (fun _ h => h) hle (Or.inr rfl) (fun v hv hnz => by have := hmin v hv hnz; omega)
    have hk_pos : 1 ≤ k := by
      have h1 := rrank_lower (perpSubspace V) prog
      rw [hrrW] at h1
      have h3 : 9 ≤ n * n := Nat.mul_le_mul hn hn
      omega
    cases k with
    | zero => omega
    | succ k' =>
      rcases lastCut_perp V prog with progFree | ⟨D, hDnot, hdimV', progV'⟩
      · -- Free gate drop: force `C0 = E_{00} ∉ V` (rank 1 ≤ n - 2) and invoke `dual_rank_collapse_lower`!
        left
        let C0 : Vec (n * n) := outerMat (vbasis ⟨0, by omega⟩) (vbasis ⟨0, by omega⟩)
        have hC0_nz : C0 ≠ vzero := fun h0 => by
          have h := congrFun (congrFun (congrArg unflatMat h0) ⟨0, by omega⟩) ⟨0, by omega⟩
          simp [C0, unflatMat_outerMat, vbasis, unflatMat_zero] at h
        have hC0_rk : matRank C0 ≤ n - 2 := by
          have h1 : matRank C0 ≤ 1 := matRank_outer_le_one (vbasis (N := n) ⟨0, by omega⟩) (vbasis (N := n) ⟨0, by omega⟩)
          omega
        have hC0_not : ¬ V.mem C0 := fun hV => by have := hmin C0 hV hC0_nz; omega
        let S1 := spanSubspace (fun _ : Fin 1 => C0)
        let V' := sumSubspace V S1
        have hdimS1 : dim S1 = 1 := by
          apply dim_eq_of_isBasis (B := fun _ : Fin 1 => C0)
          refine ⟨?_, fun _ => ⟨fun _ => true, funext fun idx => by simp [vcomb, xorFin]⟩, fun _ h => h⟩
          intro c hc i; have hi : i = 0 := Fin.ext (by omega); rw [hi]
          cases hc0 : c 0
          · rfl
          · exfalso; apply hC0_nz; funext idx; have := congrFun hc idx; simpa [vcomb, xorFin, hc0, vzero] using this
        have hdimI : dim (interSubspace V S1) = 0 := by
          apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
          refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun v hv => ⟨fun i => i.elim0, ?_⟩⟩
          obtain ⟨c, rfl⟩ := hv.2
          cases hc0 : c 0
          · funext idx; simp [vcomb, xorFin, hc0]
          · exfalso; apply hC0_not
            have h1 : vcomb c (fun _ : Fin 1 => C0) = C0 := funext fun idx => by simp [vcomb, xorFin, hc0]
            rw [← h1]; exact hv.1
        have hdimV' : dim V' = dim V + 1 := by
          have hsum := dim_inter_add_dim_sum V S1
          change dim (interSubspace V S1) + dim V' = dim V + dim S1 at hsum
          omega
        have hsubVV' : ∀ v, V.mem v → V'.mem v := fun v hv =>
          ⟨v, vzero, hv, S1.zero_mem, (vxor_zero_right v).symm⟩
        have hC0_V' : V'.mem C0 :=
          ⟨vzero, C0, V.zero_mem, ⟨fun _ => true, funext fun idx => by simp [vcomb, xorFin]⟩, (vxor_zero_left C0).symm⟩
        have progV' : Program k' (rectInputs n n n) (subspaceFamily (perpSubspace V')) :=
          decode progFree (fun _ ⟨w, hw, hf⟩ => .base _ ⟨w, perpSubspace_anti hsubVV' w hw, hf⟩)
        have hlb := dual_rank_collapse_lower hn (t := dim V + 1) (by omega) (by omega)
          V V' hsubVV' (by omega) hdimV' hmin C0 hC0_V' hC0_not hC0_rk progV'
        omega
      · -- Active gate cut `V' = V + span(D)`!
        let V' := sumSubspace V (spanSubspace (fun _ : Fin 1 => D))
        change dim V' = dim V + 1 at hdimV'
        have hsubVV' : ∀ v, V.mem v → V'.mem v := fun v hv =>
          ⟨v, vzero, hv, (spanSubspace _).zero_mem, (vxor_zero_right v).symm⟩
        by_cases hlow : ∃ C, V'.mem C ∧ C ≠ vzero ∧ matRank C ≤ n - 2
        · left
          obtain ⟨C, hCV', hCnz, hCrk⟩ := hlow
          have hCnot : ¬ V.mem C := fun hCV => by have := hmin C hCV hCnz; omega
          have hlb := dual_rank_collapse_lower hn (t := dim V + 1) (by omega) (by omega)
            V V' hsubVV' (by omega) hdimV' hmin C hCV' hCnot hCrk progV'
          omega
        · have hminV' : ∀ M, V'.mem M → M ≠ vzero → n - 1 ≤ matRank M := fun M hMV' hMnz =>
            Classical.byContradiction fun hlt => hlow ⟨M, hMV', hMnz, by omega⟩
          rcases ih V' (by omega) (by omega) hminV' progV' with hlb | ⟨Vn, hV'Vn, hdimVn, hall, hno, progVn⟩
          · left; omega
          · right
            refine ⟨Vn, fun v hv => hV'Vn v (hsubVV' v hv), hdimVn, hall, hno, ?_⟩
            have hsub : k' - d = (k' + 1) - (d + 1) := by omega
            rwa [hsub] at progVn

/-- **Unconditional Singular-Hyperplane Alder–Strassen Breaking (`∀ n ≥ 3`):**
    For EVERY `n ≥ 3` and EVERY nonzero singular matrix `C ∈ F_2^{n × n}` (`matRank C ≤ n - 1`),
    every unrestricted arbitrary-depth Boolean XOR–AND circuit computing the hyperplane `C^⊥`
    requires at least **`2 * n^2 - 1` AND gates** (strictly beating the Alder–Strassen hyperplane
    bound `2 * n^2 - 2`)! -/
theorem singular_hyperplane_breaks_alder_strassen {n k : Nat} (hn : 3 ≤ n)
    (C : Vec (n * n)) (hCnz : C ≠ vzero) (hCsing : matRank C ≤ n - 1)
    (prog : Program k (rectInputs n n n) (subspaceFamily (perpSubspace (spanSubspace (fun _ : Fin 1 => C))))) :
    2 * n * n - 1 ≤ k := by
  let V1 := spanSubspace (fun _ : Fin 1 => C)
  have hdimV1 : dim V1 = 1 := by
    apply dim_eq_of_isBasis (B := fun _ : Fin 1 => C)
    refine ⟨?_, fun _ => ⟨fun _ => true, funext fun idx => by simp [vcomb, xorFin]⟩, fun _ h => h⟩
    intro c hc i; have hi : i = 0 := Fin.ext (by omega); rw [hi]
    cases hc0 : c 0
    · rfl
    · exfalso; apply hCnz; funext idx; have := congrFun hc idx; simpa [vcomb, xorFin, hc0, vzero] using this
  have hC_V1 : V1.mem C := ⟨fun _ => true, funext fun idx => by simp [vcomb, xorFin]⟩
  by_cases hlow : matRank C ≤ n - 2
  · let V0 : Subspace (n * n) := {
      mem := fun v => v = vzero
      zero_mem := rfl
      add_mem := by rintro _ _ rfl rfl; exact vxor_zero_left vzero
    }
    have hdimV0 : dim V0 = 0 := by
      apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
      refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, ?_⟩
      rintro _ rfl; exact ⟨fun i => i.elim0, rfl⟩
    exact dual_rank_collapse_lower hn (t := 1) (by omega) (by omega)
      V0 V1 (by rintro _ rfl; exact V1.zero_mem) (by omega) hdimV1
      (by rintro _ rfl hnz; exact False.elim (hnz rfl)) C hC_V1 hCnz hlow prog
  · have hminV1 : ∀ M, V1.mem M → M ≠ vzero → n - 1 ≤ matRank M := by
      rintro _ ⟨c, rfl⟩ hnz
      cases hc0 : c 0
      · exfalso; apply hnz; funext idx; simp [vcomb, xorFin, hc0, vzero]
      · have hEq : vcomb c (fun _ : Fin 1 => C) = C := funext fun idx => by simp [vcomb, xorFin, hc0]
        rw [hEq]; omega
    rcases peel_to_division_algebra hn (n - dim V1) V1 rfl (by omega) hminV1 prog with hlb | ⟨Vn, hV1Vn, _, hall, _, _⟩
    · rw [hdimV1] at hlb; exact hlb
    · exfalso; have := hall C (hV1Vn C hC_V1) hCnz; omega

/-- **Unconditional Division-Algebra Dichotomy (`beyond_alder_strassen_division_dichotomy`, `∀ n ≥ 3`):**
    For EVERY `n ≥ 3` and EVERY unrestricted arbitrary-depth Boolean XOR–AND circuit `Program k`
    computing binary `n × n` matrix multiplication:
      EITHER `2 * n^2 ≤ k` (breaking Alder–Strassen unconditionally),
      OR `k = 2 * n^2 - 1` and peeling the last `n` gates produces an `n`-dimensional all-invertible
      division algebra `Vn ⊆ F_2^{n × n}` whose rank-1-free orthogonal complement `Vn^⊥` is computed
      by a `(2 * n^2 - n - 1)`-gate circuit! -/
theorem beyond_alder_strassen_division_dichotomy {n k : Nat} (hn : 3 ≤ n)
    (prog : Program k (rectInputs n n n) (rectOutputs n n n)) :
    (2 * n * n ≤ k) ∨
    (k = 2 * n * n - 1 ∧
      ∃ Vn : Subspace (n * n),
        dim Vn = n ∧
        (∀ M, Vn.mem M → M ≠ vzero → matRank M = n) ∧
        (∀ u v : Vec n, u ≠ vzero → v ≠ vzero → ¬ (perpSubspace Vn).mem (outerMat u v)) ∧
        Program (2 * n * n - n - 1) (rectInputs n n n) (subspaceFamily (perpSubspace Vn))) := by
  have hAS : 2 * n * n - 1 ≤ k := by
    have hprogN : Program k (rectInputsN n n) (rectOutputsN n n) := by
      rw [rectOutputsN_eq_rectOutputs]; exact prog
    exact general_n_matrix_lower (by omega) hprogN
  let V0 : Subspace (n * n) := {
    mem := fun v => v = vzero
    zero_mem := rfl
    add_mem := by rintro _ _ rfl rfl; exact vxor_zero_left vzero
  }
  have hdimV0 : dim V0 = 0 := by
    apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
    refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, ?_⟩
    rintro _ rfl; exact ⟨fun i => i.elim0, rfl⟩
  have progV0 : Program k (rectInputs n n n) (subspaceFamily (perpSubspace V0)) :=
    decode (program_subspace_of_rectOutputs prog) (fun _ ⟨w, _, hf⟩ => .base _ ⟨w, trivial, hf⟩)
  rcases peel_to_division_algebra hn (n - dim V0) V0 rfl (by omega)
      (by rintro _ rfl hnz; exact False.elim (hnz rfl)) progV0 with hlb | ⟨Vn, _, hdimVn, hall, hno, progVn⟩
  · left; rw [hdimV0, Nat.sub_zero] at hlb; exact hlb
  · by_cases h2n2 : 2 * n * n ≤ k
    · left; exact h2n2
    · right
      have hkEq : k = 2 * n * n - 1 := by omega
      refine ⟨hkEq, Vn, hdimVn, hall, hno, ?_⟩
      have hrem : k - (n - dim V0) = 2 * n * n - n - 1 := by rw [hdimV0, hkEq]; omega
      rwa [hrem] at progVn

/-! ### Section 7: Unconditional `2 * n^2` Lower Bounds (`∀ n ≥ 3` Singular-Last-Gate, Sink-Layer, Quadratic & `3×3`) -/

/-- **Singular-Last-Gate Breaking (`singular_last_gate_lower_2n2`, `∀ n ≥ 3`):**
    If an unrestricted arbitrary-depth `(k + 1)`-gate circuit for `⟨n, n, n⟩` has a last gate
    whose output incidence matrix `D ∈ F_2^{n × n}` is singular (`matRank D ≤ n - 1`, including zero),
    then `2 * n^2 ≤ k + 1`! -/
theorem singular_last_gate_lower_2n2 {n k : Nat} (hn : 3 ≤ n)
    (C : Family (RectDom n n n)) (wGate : Signal (RectDom n n n))
    (pref : Program k (rectInputs n n n) C)
    (D : Vec (n * n)) (hDsing : matRank D ≤ n - 1)
    (hdec : ∀ (i c : Fin n), ∃ b : Signal (RectDom n n n),
      Aff C b ∧ matProdEntry i c = plus b (scale (unflatMat D i c) wGate)) :
    2 * n * n ≤ k + 1 := by
  by_cases hD0 : D = vzero
  · have prog0 : Program k (rectInputs n n n) (rectOutputs n n n) := by
      apply decode pref
      rintro _ ⟨i, c, rfl⟩
      obtain ⟨b, hb, hEq⟩ := hdec i c
      rw [hD0, unflatMat_zero] at hEq
      have hEq' : matProdEntry i c = b := by rw [hEq]; funext z; simp [plus, scale]
      rw [hEq']; exact hb
    have hprogN : Program k (rectInputsN n n) (rectOutputsN n n) := by
      rw [rectOutputsN_eq_rectOutputs]; exact prog0
    have hAS := general_n_matrix_lower (by omega) hprogN
    omega
  · let bMat : Fin n → Fin n → Signal (RectDom n n n) := fun i c => Classical.choose (hdec i c)
    have hbAff : ∀ i c, Aff C (bMat i c) := fun i c => (Classical.choose_spec (hdec i c)).1
    have hbEq : ∀ i c, matProdEntry i c = plus (bMat i c) (scale (unflatMat D i c) wGate) :=
      fun i c => (Classical.choose_spec (hdec i c)).2
    have progHyp : Program k (rectInputs n n n) (subspaceFamily (perpSubspace (spanSubspace (fun _ : Fin 1 => D)))) := by
      apply decode pref
      rintro _ ⟨w, hw, rfl⟩
      have hDw : vdot D w = false := hw D ⟨fun _ => true, funext fun idx => by simp [vcomb, xorFin]⟩
      have hq_eq : qVec w = fun z => xorFin n (fun i => xorFin n (fun c => unflatMat w i c && bMat i c z)) := by
        funext z
        simp only [qVec, qMat]
        have hstep : ∀ i c,
            (unflatMat w i c && matProdEntry i c z) =
            xor (unflatMat w i c && bMat i c z) ((unflatMat D i c && unflatMat w i c) && wGate z) := fun i c => by
          rw [hbEq i c]; simp only [plus, scale]
          cases unflatMat w i c <;> cases bMat i c z <;> cases unflatMat D i c <;> cases wGate z <;> rfl
        rw [xorFin_congr fun i => xorFin_congr fun c => hstep i c]
        rw [xorFin_congr fun i => xorFin_xor n _ _, xorFin_xor n]
        have hcancel : xorFin n (fun i => xorFin n (fun c => (unflatMat D i c && unflatMat w i c) && wGate z)) = false := by
          rw [xorFin_congr fun i => xorFin_and_right n (fun c => unflatMat D i c && unflatMat w i c) (wGate z)]
          rw [xorFin_and_right]
          have hdot : xorFin n (fun i => xorFin n (fun c => unflatMat D i c && unflatMat w i c)) = vdot D w :=
            (vdot_unflatMat D w).symm
          rw [hdot, hDw, Bool.false_and]
        rw [hcancel, Bool.xor_false]
      rw [hq_eq]
      have haff_fin : ∀ (r : Nat) (F : Fin r → Bool) (G : Fin r → Signal (RectDom n n n)),
          (∀ i, Aff C (G i)) → Aff C (fun z => xorFin r (fun i => F i && G i z)) := by
        intro r; induction r with
        | zero => intro _ _ _; exact .konst false
        | succ r ih =>
          intro F G hG
          have hsp : (fun z => xorFin (r + 1) (fun i => F i && G i z)) =
              plus (scale (F 0) (G 0)) (fun z => xorFin r (fun i => F i.succ && G i.succ z)) := by
            funext z; rfl
          rw [hsp]
          apply Aff.add
          · cases F 0
            · exact .konst false
            · have hsc : scale true (G 0) = G 0 := funext fun _ => Bool.true_and _
              rw [hsc]; exact hG 0
          · exact ih (fun i => F i.succ) (fun i => G i.succ) (fun i => hG i.succ)
      have haff_sum : ∀ (r : Nat) (G : Fin r → Signal (RectDom n n n)),
          (∀ i, Aff C (G i)) → Aff C (fun z => xorFin r (fun i => G i z)) := by
        intro r; induction r with
        | zero => intro _ _; exact .konst false
        | succ r ih =>
          intro G hG
          have hsp : (fun z => xorFin (r + 1) (fun i => G i z)) =
              plus (G 0) (fun z => xorFin r (fun i => G i.succ z)) := by funext z; rfl
          rw [hsp]; exact .add (hG 0) (ih (fun i => G i.succ) (fun i => hG i.succ))
      exact haff_sum n (fun i z => xorFin n (fun c => unflatMat w i c && bMat i c z))
        (fun i => haff_fin n (fun c => unflatMat w i c) (fun c => bMat i c) (fun c => hbAff i c))
    have hlb := singular_hyperplane_breaks_alder_strassen hn D hD0 hDsing progHyp
    omega

/-- Pure-kernel order-preserving injection `Fin m ↪ Fin (m + 1)` skipping index `p`. -/
def skipFin {m : Nat} (p : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if h : i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipFin_injective {m : Nat} (p : Fin (m + 1)) {i j : Fin m}
    (h : skipFin p i = skipFin p j) : i = j := by
  have hv := congrArg Fin.val h
  unfold skipFin at hv
  by_cases hi : i.val < p.val <;> by_cases hj : j.val < p.val <;> simp [hi, hj] at hv <;> exact Fin.ext (by omega)

theorem skipFin_last {m : Nat} (i : Fin m) : skipFin (Fin.last m) i = i.castSucc := by
  apply Fin.ext; unfold skipFin Fin.last; simp [i.isLt]

theorem xorFin_skipFin : ∀ (m : Nat) (p : Fin (m + 1)) (f : Fin (m + 1) → Bool),
    xorFin (m + 1) f = xor (f p) (xorFin m (fun i => f (skipFin p i)))
  | 0, p, f => by
    have hp : p = 0 := Fin.ext (by omega)
    subst hp; simp [xorFin]
  | m + 1, p, f => by
    refine Fin.cases ?_ (fun p' => ?_) p
    · change xor (f 0) (xorFin (m + 1) (fun i => f i.succ)) =
        xor (f 0) (xorFin (m + 1) (fun i => f (skipFin 0 i)))
      congr 1
    · change xor (f 0) (xorFin (m + 1) (fun i => f i.succ)) =
        xor (f p'.succ) (xor (f (skipFin p'.succ 0)) (xorFin m (fun i => f (skipFin p'.succ i.succ))))
      rw [xorFin_skipFin m p' (fun i => f i.succ)]
      have h0 : skipFin p'.succ 0 = 0 := Fin.ext (by unfold skipFin; simp)
      rw [h0]
      have hrest : xorFin m (fun i => f (skipFin p'.succ i.succ)) =
          xorFin m (fun i => f (skipFin p' i).succ) := by
        apply xorFin_congr; intro i
        have h : skipFin p'.succ i.succ = (skipFin p' i).succ := by
          apply Fin.ext; unfold skipFin
          by_cases hlt : i.val < p'.val
          · simp [hlt, show i.val + 1 < p'.val + 1 by omega]
          · simp [hlt, show ¬ (i.val + 1 < p'.val + 1) by omega]
        rw [h]
      rw [hrest]
      generalize f 0 = a; generalize f p'.succ = b; generalize xorFin m (fun i => f (skipFin p' i).succ) = d
      cases a <;> cases b <;> cases d <;> rfl

/-- **5-Line Division-Algebra Pigeonhole Lemma (`exists_singular_n_subset`):**
    Any `n + 1` linearly independent `n × n` matrices over `F_2` contain an `n`-element subset
    whose span contains a nonzero singular matrix (`matRank ≤ n - 1`). -/
theorem exists_singular_n_subset {n : Nat} (hn : 1 ≤ n) (M : Fin (n + 1) → Vec (n * n))
    (hli : LinIndep M) :
    ∃ (j : Fin (n + 1)) (Y : Vec (n * n)),
      (spanSubspace (fun i : Fin n => M (skipFin j i))).mem Y ∧
      Y ≠ vzero ∧ matRank Y ≤ n - 1 := by
  let Vlast := spanSubspace (fun i : Fin n => M i.castSucc)
  have hli_last : LinIndep (fun i : Fin n => M i.castSucc) := fun c hc i => by
    let cF : Fin (n + 1) → Bool := fun t => if h : t.val < n then c ⟨t.val, h⟩ else false
    have hF : vcomb cF M = vzero := funext fun idx => by
      have h0 := congrFun hc idx; simp only [vcomb, vzero] at h0 ⊢
      rw [xorFin_last n]
      have hlast : cF ⟨n, Nat.lt_succ_self n⟩ = false := by simp [cF]
      rw [hlast, Bool.false_and, Bool.xor_false, ← h0]
      exact xorFin_congr fun t => by simp [cF, t.isLt]
    have h0 := hli cF hF i.castSucc
    simpa [cF, i.isLt] using h0
  have hdim_last : dim Vlast = n :=
    dim_eq_of_isBasis ⟨hli_last, fun i => ⟨vbasis i, (vcomb_basis i (fun k : Fin n => M k.castSucc)).symm⟩, fun _ h => h⟩
  by_cases hsing : ∃ Y, Vlast.mem Y ∧ Y ≠ vzero ∧ matRank Y ≤ n - 1
  · obtain ⟨Y, hYV, hYnz, hYrk⟩ := hsing
    refine ⟨Fin.last n, Y, ?_, hYnz, hYrk⟩
    obtain ⟨c, rfl⟩ := hYV
    refine ⟨c, funext fun idx => ?_⟩
    simp only [vcomb]
    exact xorFin_congr fun i => by rw [skipFin_last]
  · -- `Vlast` is all-invertible! Let `S = ∑_{t=0}^n M t ≠ 0`, pick a nonzero row `i0` of `S`!
    have hall : ∀ Y, Vlast.mem Y → Y ≠ vzero → matRank Y = n := fun Y hY hnz =>
      Classical.byContradiction fun hne => hsing ⟨Y, hY, hnz, by have := matRank_le_left Y; omega⟩
    let S := vcomb (fun _ => true) M
    have hSnz : S ≠ vzero := fun h0 => by
      have := hli (fun _ => true) h0 ⟨0, by omega⟩; cases this
    have hex_i0 : ∃ i0 : Fin n, unflatMat S i0 ≠ vzero := Classical.byContradiction fun hnone =>
      hSnz (by
        rw [← flatMat_unflatMat S]
        have hM0 : unflatMat S = fun _ _ => false := funext fun i => funext fun c => by
          have hi : unflatMat S i = vzero := Classical.byContradiction fun hnz => hnone ⟨i, hnz⟩
          exact congrFun hi c
        rw [hM0]; funext idx; simp [flatMat, vzero])
    obtain ⟨i0, hi0⟩ := hex_i0
    let rowMap : Vec (n * n) → Vec n := fun X => unflatMat X i0
    have hrow_lin : ∀ X1 X2, rowMap (vxor X1 X2) = vxor (rowMap X1) (rowMap X2) := fun _ _ => rfl
    have hrn := rank_nullity Vlast rowMap hrow_lin
    have hker0 : dim (kerIn Vlast rowMap hrow_lin) = 0 := by
      apply dim_eq_of_isBasis (B := fun i : Fin 0 => i.elim0)
      refine ⟨fun _ _ i => i.elim0, fun i => i.elim0, fun X ⟨hXV, hrow0⟩ => ⟨fun i => i.elim0, ?_⟩⟩
      have hX0 : X = vzero := Classical.byContradiction fun hXnz => by
        have hrk := hall X hXV hXnz
        have hkerL : (matKerLeft X).mem (vbasis i0) := ⟨trivial, by
          change vecMulMat (vbasis i0) (unflatMat X) = vzero
          rw [vecMulMat_vbasis]; exact hrow0⟩
        have hkerL0 : dim (matKerLeft X) = 0 := by have := dim_matKerLeft_add_rank X; omega
        have h0 := eq_zero_of_dim_zero hkerL0 hkerL
        have := congrFun h0 i0; simp [vbasis, vzero] at this
      rw [hX0]; rfl
    have hsurj : ∀ r : Vec n, (imOf Vlast rowMap hrow_lin).mem r := fun r =>
      (mem_iff_of_sub_dim_eq (G := imOf Vlast rowMap hrow_lin) (W := fullSpace n) (fun _ _ => trivial)
        (by rw [dim_fullSpace]; omega) r).mpr trivial
    obtain ⟨X, ⟨c, rfl⟩, hXrow⟩ := hsurj (unflatMat (M (Fin.last n)) i0)
    have hex_false : ∃ j0 : Fin n, c j0 = false := Classical.byContradiction fun hnone => by
      have hall_true : ∀ i : Fin n, c i = true := fun i =>
        match hci : c i with | true => rfl | false => False.elim (hnone ⟨i, hci⟩)
      have hSX : vxor (vcomb c (fun i : Fin n => M i.castSucc)) (M (Fin.last n)) = S := by
        funext idx; simp only [S, vcomb, vxor]
        rw [xorFin_last n, Bool.true_and]
        congr 1
        exact xorFin_congr fun i => by rw [hall_true i]
      apply hi0
      rw [← hSX]
      funext col; rw [unflatMat_xor]
      have h := congrFun hXrow col
      dsimp only [rowMap] at h
      rw [h, Bool.xor_self]; rfl
    obtain ⟨j0, hj0⟩ := hex_false
    let Y := vxor (vcomb c (fun i : Fin n => M i.castSucc)) (M (Fin.last n))
    have hYnz : Y ≠ vzero := fun h0 => by
      let cF : Fin (n + 1) → Bool := fun t => if h : t.val < n then c ⟨t.val, h⟩ else true
      have hF : vcomb cF M = vzero := funext fun idx => by
        have hidx := congrFun h0 idx; simp only [Y, vcomb, vxor, vzero] at hidx ⊢
        rw [xorFin_last n]
        have hlast : cF ⟨n, Nat.lt_succ_self n⟩ = true := by simp [cF]
        rw [hlast, Bool.true_and, ← hidx]
        congr 1
        exact xorFin_congr fun i => by simp [cF, i.isLt]
      have hlast0 := hli cF hF (Fin.last n)
      simp [cF, Fin.last] at hlast0
    have hYrk : matRank Y ≤ n - 1 := by
      have hrowY0 : (matKerLeft Y).mem (vbasis i0) := ⟨trivial, by
        change vecMulMat (vbasis i0) (unflatMat Y) = vzero
        rw [vecMulMat_vbasis]; funext col; simp only [Y, unflatMat_xor, vzero]
        have h := congrFun hXrow col; dsimp only [rowMap] at h; rw [h, Bool.xor_self]⟩
      have hker1 : 1 ≤ dim (matKerLeft Y) := by
        have hS : ∀ u, (spanSubspace (fun _ : Fin 1 => vbasis (N := n) i0)).mem u → (matKerLeft Y).mem u := by
          rintro _ ⟨a, rfl⟩
          cases ha : a 0
          · have h0 : vcomb a (fun _ : Fin 1 => vbasis (N := n) i0) = vzero := funext fun idx => by simp [vcomb, xorFin, ha, vzero]
            rw [h0]; exact (matKerLeft Y).zero_mem
          · have h1 : vcomb a (fun _ : Fin 1 => vbasis (N := n) i0) = vbasis i0 := funext fun idx => by simp [vcomb, xorFin, ha]
            rw [h1]; exact hrowY0
        have hdim1 : dim (spanSubspace (fun _ : Fin 1 => vbasis (N := n) i0)) = 1 := by
          apply dim_eq_of_isBasis (B := fun _ : Fin 1 => vbasis i0)
          refine ⟨?_, fun _ => ⟨fun _ => true, funext fun idx => by simp [vcomb, xorFin]⟩, fun _ h => h⟩
          intro a ha i; have hi : i = 0 := Fin.ext (by omega); rw [hi]
          cases ha0 : a 0
          · rfl
          · exfalso; have := congrFun ha i0; simp [vcomb, xorFin, ha0, vbasis, vzero] at this
        have := dim_mono hS; omega
      have := dim_matKerLeft_add_rank Y; omega
    refine ⟨j0.castSucc, Y, ?_, hYnz, hYrk⟩
    let cFull : Fin (n + 1) → Bool := fun t => if h : t.val < n then c ⟨t.val, h⟩ else true
    refine ⟨fun i => cFull (skipFin j0.castSucc i), funext fun idx => ?_⟩
    have hY_full : Y idx = xorFin (n + 1) (fun t => cFull t && M t idx) := by
      simp only [Y, vxor, vcomb]; rw [xorFin_last n]
      have hlast : cFull ⟨n, Nat.lt_succ_self n⟩ = true := by simp [cFull]
      rw [hlast, Bool.true_and]; congr 1
      exact xorFin_congr fun i => by simp [cFull, i.isLt]
    rw [hY_full, xorFin_skipFin n j0.castSucc (fun t => cFull t && M t idx)]
    have hj0_false : cFull j0.castSucc = false := by simp [cFull, j0.isLt, hj0]
    rw [hj0_false, Bool.false_and, Bool.false_xor]
    rfl

/-- Append one AND gate to the end of an arbitrary `Program k B C`. -/
theorem program_append_gate {X : Type} {k : Nat} {B C : Family X} {u v : Signal X}
    (prog : Program k B C) (hu : Aff C u) (hv : Aff C v) :
    Program (k + 1) B (addWire C (mul u v)) := by
  induction prog with
  | done dec =>
    exact .gate (affPull (i := id) dec hu) (affPull (i := id) dec hv)
      (.done fun f hf => by
        rcases hf with hC | rfl
        · exact weaken (dec f hC)
        · exact .base _ (Or.inr rfl))
  | gate ha hb _ ih =>
    exact .gate ha hb (ih hu hv)

/-- Unrestricted Boolean circuit with `r` arbitrary-depth prefix AND gates followed by `s`
    parallel sink AND gates (whose operands may depend affinely on inputs and ALL `r` prefix
    gates, and whose outputs combine affinely into binary `n × n` matrix multiplication). -/
structure SinkLayerCircuit (n r s : Nat) where
  prefixFam : Family (RectDom n n n)
  prefixProg : Program r (rectInputs n n n) prefixFam
  sinkL : Fin s → Signal (RectDom n n n)
  sinkR : Fin s → Signal (RectDom n n n)
  sinkL_aff : ∀ t, Aff prefixFam (sinkL t)
  sinkR_aff : ∀ t, Aff prefixFam (sinkR t)
  mask : Fin s → Vec (n * n)
  base : Fin n → Fin n → Signal (RectDom n n n)
  base_aff : ∀ i c, Aff prefixFam (base i c)
  correct : ∀ i c z,
    matProdEntry i c z =
      xor (base i c z) (xorFin s (fun t => unflatMat (mask t) i c && mul (sinkL t) (sinkR t) z))

/-- Arbitrary non-bilinear depth-1 quadratic Boolean circuit computing binary `n × n` matrix
    multiplication (`A · A`, `B · B`, `A · B`, and constant terms all allowed in every gate!). -/
abbrev QuadCircuit (n k : Nat) := SinkLayerCircuit n 0 k

/-- Compile a `SinkLayerCircuit n r s` keeping all sink gates EXCEPT those in an injective
    `m`-subset `idx : Fin m → Fin s`, producing a `(r + (s - m))`-gate circuit computing
    `perpSubspace (span {mask (idx i) | i : Fin m})`! -/
theorem compile_sink_excluding {n r s m : Nat} (circ : SinkLayerCircuit n r s)
    (idx : Fin m → Fin s) (hinj : ∀ i j, idx i = idx j → i = j) (hm : m ≤ s) :
    Program (r + (s - m)) (rectInputs n n n)
      (subspaceFamily (perpSubspace (spanSubspace (fun i : Fin m => circ.mask (idx i))))) := by
  let inIdx (t : Fin s) : Bool := (List.finRange m).any (fun i => decide (idx i = t))
  have hinIdx_iff : ∀ t, inIdx t = true ↔ ∃ i : Fin m, idx i = t := fun t => by
    simp only [inIdx, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
  let kept : List (Fin s) := (List.finRange s).filter (fun t => !inIdx t)
  have hkept_len : kept.length = s - m := by
    have hsplit : ∀ (α : Type) (p : α → Bool) (L : List α),
        (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
      intro α p L; induction L with
      | nil => rfl
      | cons a as ih =>
        simp only [List.filter_cons]
        cases p a <;> simp [List.length_cons] <;> omega
    have htot := hsplit (Fin s) inIdx (List.finRange s)
    rw [List.length_finRange] at htot
    -- `((List.finRange s).filter inIdx).length = m` via bijection with `(List.finRange m).map idx`!
    have hnodup_im : ((List.finRange m).map idx).Nodup := by
      have haux : ∀ (L : List (Fin m)), L.Nodup → (L.map idx).Nodup := by
        intro L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons a as ih =>
          intro hnd; rw [List.map_cons, List.nodup_cons]
          have h1 := (List.nodup_cons.mp hnd).1
          have h2 := (List.nodup_cons.mp hnd).2
          refine ⟨fun hmem => ?_, ih h2⟩
          obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hmem
          exact h1 (hinj b a hEq ▸ hb)
      exact haux (List.finRange m) (List.nodup_finRange m)
    have hnodup_filter : ∀ {α : Type} (p : α → Bool) (L : List α), L.Nodup → (L.filter p).Nodup := by
      intro α p L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons a as ih =>
        intro hnd
        have h1 := (List.nodup_cons.mp hnd).1
        have h2 := (List.nodup_cons.mp hnd).2
        simp only [List.filter_cons]
        cases p a
        · exact ih h2
        · simp only [↓reduceIte, List.nodup_cons]
          exact ⟨fun hm => h1 (List.mem_filter.mp hm).1, ih h2⟩
    have hnodup_filt : ((List.finRange s).filter inIdx).Nodup :=
      hnodup_filter inIdx (List.finRange s) (List.nodup_finRange s)
    have hmem_eq : ∀ t : Fin s, t ∈ (List.finRange s).filter inIdx ↔ t ∈ (List.finRange m).map idx := by
      intro t; simp only [List.mem_filter, List.mem_finRange, true_and, hinIdx_iff, List.mem_map]
    have hlen_le : ∀ {α : Type} [DecidableEq α] (A B : List α), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
      intro α _ A; induction A with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a as ih =>
        intro B hnd hsub
        have ha : a ∈ B := hsub a (.head _)
        have hnot : a ∉ as := (List.nodup_cons.mp hnd).1
        have hsub' : ∀ x ∈ as, x ∈ B.erase a := fun x hx =>
          (List.mem_erase_of_ne (fun h => hnot (by subst h; exact hx))).mpr (hsub x (.tail _ hx))
        have h1 := ih (B.erase a) (List.nodup_cons.mp hnd).2 hsub'
        rw [List.length_erase_of_mem ha] at h1
        have hpos : 0 < B.length := List.length_pos_of_mem ha
        simp only [List.length_cons]; omega
    have hle1 := hlen_le ((List.finRange s).filter inIdx) ((List.finRange m).map idx) hnodup_filt (fun t ht => (hmem_eq t).mp ht)
    have hle2 := hlen_le ((List.finRange m).map idx) ((List.finRange s).filter inIdx) hnodup_im (fun t ht => (hmem_eq t).mpr ht)
    rw [List.length_map, List.length_finRange] at hle1 hle2
    change ((List.finRange s).filter inIdx).length + kept.length = s at htot
    omega
  -- Append every gate `t ∈ kept` onto `circ.prefixProg`!
  let addList (F : Family (RectDom n n n)) (L : List (Fin s)) : Family (RectDom n n n) :=
    fun f => F f ∨ ∃ t ∈ L, f = mul (circ.sinkL t) (circ.sinkR t)
  have hbuild : ∀ (L : List (Fin s)),
      Program (r + L.length) (rectInputs n n n) (addList circ.prefixFam L) := by
    intro L; induction L with
    | nil =>
      refine decode circ.prefixProg ?_
      rintro f (hf | ⟨_, h, _⟩)
      · exact .base f hf
      · cases h
    | cons t ts ih =>
      have hstep := program_append_gate ih
        (affPull (i := id) (fun g hg => .base g (Or.inl hg)) (circ.sinkL_aff t))
        (affPull (i := id) (fun g hg => .base g (Or.inl hg)) (circ.sinkR_aff t))
      have hlen : r + (t :: ts).length = (r + ts.length) + 1 := by simp [List.length_cons]; omega
      rw [hlen]
      refine decode hstep ?_
      rintro f (hpre | ⟨t', ht', rfl⟩)
      · exact .base f (Or.inl (Or.inl hpre))
      · rcases List.mem_cons.mp ht' with rfl | ht''
        · exact .base _ (Or.inr rfl)
        · exact .base _ (Or.inl (Or.inr ⟨t', ht'', rfl⟩))
  have progKept := hbuild kept
  rw [hkept_len] at progKept
  apply decode progKept
  rintro _ ⟨w, hw, rfl⟩
  -- Expand `qVec w` into base part + surviving sink gates `t ∈ kept`!
  have hq_eq : qVec w = fun z =>
      xor (xorFin n (fun i => xorFin n (fun c => unflatMat w i c && circ.base i c z)))
          (xorFin s (fun t => vdot (circ.mask t) w && mul (circ.sinkL t) (circ.sinkR t) z)) := by
    funext z
    simp only [qVec, qMat]
    rw [xorFin_congr fun i => xorFin_congr fun c => by rw [circ.correct i c z]]
    have hdist : ∀ (a b c : Bool), (a && xor b c) = xor (a && b) (a && c) := fun a b c => by
      cases a <;> cases b <;> cases c <;> rfl
    rw [xorFin_congr fun i => xorFin_congr fun c => hdist _ _ _]
    rw [xorFin_congr fun i => xorFin_xor n _ _, xorFin_xor n]
    congr 1
    rw [xorFin_congr fun i => xorFin_congr fun c => (xorFin_and_left s (unflatMat w i c) _).symm]
    rw [xorFin_congr fun i => xorFin_comm n s _, xorFin_comm n s _]
    apply xorFin_congr; intro t
    rw [vdot_unflatMat]
    rw [← xorFin_and_right]
    apply xorFin_congr; intro i
    simp only [vdot, ← xorFin_and_right]
    apply xorFin_congr; intro c
    cases unflatMat w i c <;> cases unflatMat (circ.mask t) i c <;> cases mul (circ.sinkL t) (circ.sinkR t) z <;> rfl
  rw [hq_eq]
  have haff_fin : ∀ (d : Nat) (F : Fin d → Bool) (G : Fin d → Signal (RectDom n n n)),
      (∀ i, F i = true → Aff (addList circ.prefixFam kept) (G i)) →
      Aff (addList circ.prefixFam kept) (fun z => xorFin d (fun i => F i && G i z)) := by
    intro d; induction d with
    | zero => intro _ _ _; exact .konst false
    | succ d ih =>
      intro F G hG
      have hsp : (fun z => xorFin (d + 1) (fun i => F i && G i z)) =
          plus (scale (F 0) (G 0)) (fun z => xorFin d (fun i => F i.succ && G i.succ z)) := by funext z; rfl
      rw [hsp]
      apply Aff.add
      · cases h0 : F 0
        · exact .konst false
        · have hsc : scale true (G 0) = G 0 := funext fun _ => Bool.true_and _
          rw [hsc]; exact hG 0 h0
      · exact ih (fun i => F i.succ) (fun i => G i.succ) (fun i hi => hG i.succ hi)
  have haff_sum : ∀ (d : Nat) (G : Fin d → Signal (RectDom n n n)),
      (∀ i, Aff (addList circ.prefixFam kept) (G i)) →
      Aff (addList circ.prefixFam kept) (fun z => xorFin d (fun i => G i z)) := by
    intro d; induction d with
    | zero => intro _ _; exact .konst false
    | succ d ih =>
      intro G hG
      have hsp : (fun z => xorFin (d + 1) (fun i => G i z)) =
          plus (G 0) (fun z => xorFin d (fun i => G i.succ z)) := by funext z; rfl
      rw [hsp]; exact .add (hG 0) (ih (fun i => G i.succ) (fun i => hG i.succ))
  apply Aff.add
  · exact haff_sum n (fun i z => xorFin n (fun c => unflatMat w i c && circ.base i c z))
      (fun i => haff_fin n (fun c => unflatMat w i c) (fun c => circ.base i c)
        (fun c _ => affPull (i := id) (fun g hg => .base g (Or.inl hg)) (circ.base_aff i c)))
  · exact haff_fin s (fun t => vdot (circ.mask t) w) (fun t => mul (circ.sinkL t) (circ.sinkR t))
      (fun t ht => by
        have hnotIn : inIdx t = false := by
          cases hin : inIdx t
          · rfl
          · exfalso
            obtain ⟨i, rfl⟩ := (hinIdx_iff t).mp hin
            have h0 := hw (circ.mask (idx i)) ⟨vbasis i, (vcomb_basis i (fun k : Fin m => circ.mask (idx k))).symm⟩
            rw [h0] at ht; cases ht
        exact .base _ (Or.inr ⟨t, List.mem_filter.mpr ⟨List.mem_finRange t, by simp [hnotIn]⟩, rfl⟩))

/-- Extract `k = dim (spanSubspace M)` distinct indices forming a basis of `spanSubspace M`. -/
private theorem exists_linIndep_indices {N s : Nat} (M : Fin s → Vec N) :
    ∃ (idx : Fin (dim (spanSubspace M)) → Fin s),
      (∀ i j, idx i = idx j → i = j) ∧
      LinIndep (fun i => M (idx i)) := by
  -- Greedy induction over `t ≤ s`: maintain an injective list of indices whose masks are a basis of `span {M 0, …, M (t-1)}`!
  suffices ∀ (t : Nat) (ht : t ≤ s),
      ∃ (d : Nat) (idx : Fin d → Fin s),
        (∀ i j, idx i = idx j → i = j) ∧
        LinIndep (fun i => M (idx i)) ∧
        ∀ j : Fin t, (spanSubspace (fun i => M (idx i))).mem (M ⟨j.val, by omega⟩) by
    obtain ⟨d, idx, hinj, hli, hsp⟩ := this s (Nat.le_refl s)
    have hbas : IsBasis (spanSubspace M) (fun i => M (idx i)) := by
      refine ⟨hli, fun i => ⟨vbasis (idx i), (vcomb_basis (idx i) M).symm⟩, ?_⟩
      rintro _ ⟨c, rfl⟩
      exact span_mem_of_basis (fun j => hsp j) ⟨c, rfl⟩
    have hd : d = dim (spanSubspace M) := (dim_eq_of_isBasis hbas).symm
    subst hd
    exact ⟨idx, hinj, hli⟩
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨0, fun i => i.elim0, fun i => i.elim0, fun _ _ i => i.elim0, fun j => j.elim0⟩
  | succ t ih =>
    intro ht
    obtain ⟨d, idx, hinj, hli, hsp⟩ := ih (by omega)
    let jNew : Fin s := ⟨t, ht⟩
    by_cases hmem : (spanSubspace (fun i => M (idx i))).mem (M jNew)
    · refine ⟨d, idx, hinj, hli, fun j => ?_⟩
      by_cases hlt : j.val < t
      · exact hsp ⟨j.val, hlt⟩
      · have hEq : (⟨j.val, by omega⟩ : Fin s) = jNew := Fin.ext (by dsimp [jNew]; omega)
        rw [hEq]; exact hmem
    · let idx' : Fin (d + 1) → Fin s := Fin.cases jNew idx
      have hinj' : ∀ i j, idx' i = idx' j → i = j := by
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun _ => rfl) (fun j' h => ?_) j
          exfalso; apply hmem
          change jNew = idx j' at h; rw [h]
          exact ⟨vbasis j', (vcomb_basis j' (fun k => M (idx k))).symm⟩
        · refine Fin.cases (fun h => ?_) (fun j' h => congrArg Fin.succ (hinj i' j' h)) j
          exfalso; apply hmem
          change idx i' = jNew at h; rw [← h]
          exact ⟨vbasis i', (vcomb_basis i' (fun k => M (idx k))).symm⟩
      have hli' : LinIndep (fun i => M (idx' i)) := by
        intro c hc
        have hc0 : c 0 = false := by
          cases h0 : c 0
          · rfl
          · exfalso; apply hmem
            rw [vcomb_succ, h0, vscale_true] at hc
            have hEq : M jNew = vcomb (fun i => c i.succ) (fun i => M (idx i)) :=
              (vxor_eq_zero_iff _ _).mp hc
            exact ⟨fun i => c i.succ, hEq⟩
        intro i; refine Fin.cases hc0 (fun j => ?_) i
        rw [vcomb_succ, hc0, vscale_false, vxor_zero_left] at hc
        exact hli (fun a => c a.succ) hc j
      refine ⟨d + 1, idx', hinj', hli', fun j => ?_⟩
      by_cases hlt : j.val < t
      · obtain ⟨c, hc⟩ := hsp ⟨j.val, hlt⟩
        refine ⟨Fin.cases false c, ?_⟩
        rw [vcomb_succ, Fin.cases_zero, vscale_false, vxor_zero_left]
        exact hc
      · have hEq : (⟨j.val, by omega⟩ : Fin s) = jNew := Fin.ext (by dsimp [jNew]; omega)
        rw [hEq]; exact ⟨vbasis 0, (vcomb_basis 0 (fun i => M (idx' i))).symm⟩

/-- **Unconditional Parallel Sink-Layer Alder–Strassen Breaking (`sink_layer_breaks_alder_strassen`, `∀ n ≥ 3`):**
    For EVERY `n ≥ 3`, EVERY unrestricted arbitrary-depth Boolean circuit with a parallel sink layer
    whose output masks span a subspace of dimension `≥ n + 1` (i.e., `> n` linearly independent sink
    masks) requires at least **`2 * n^2` AND gates**! -/
theorem sink_layer_breaks_alder_strassen {n r s : Nat} (hn : 3 ≤ n)
    (circ : SinkLayerCircuit n r s)
    (hdim : n + 1 ≤ dim (spanSubspace circ.mask)) :
    2 * n * n ≤ r + s := by
  obtain ⟨idxAll, hinjAll, hliAll⟩ := exists_linIndep_indices circ.mask
  let idx1 : Fin (n + 1) → Fin s := fun i => idxAll ⟨i.val, by omega⟩
  have hinj1 : ∀ i j, idx1 i = idx1 j → i = j := fun i j h => by
    have := hinjAll _ _ h
    exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; exact this)
  have hli1 : LinIndep (fun i => circ.mask (idx1 i)) := by
    intro c hc i
    let cF : Fin (dim (spanSubspace circ.mask)) → Bool := fun j =>
      if h : j.val < n + 1 then c ⟨j.val, h⟩ else false
    have hF : vcomb cF (fun j => circ.mask (idxAll j)) = vzero := funext fun x => by
      have h0 := congrFun hc x; simp only [vcomb, vzero] at h0 ⊢
      have hsp : dim (spanSubspace circ.mask) = (n + 1) + (dim (spanSubspace circ.mask) - (n + 1)) := by omega
      rw [xorFin_cast hsp, xorFin_add]
      have htail : xorFin (dim (spanSubspace circ.mask) - (n + 1))
          (fun j => cF ⟨n + 1 + j.val, by omega⟩ && circ.mask (idxAll ⟨n + 1 + j.val, by omega⟩) x) = false := by
        rw [xorFin_congr (g := fun _ => false) (fun j => by simp [cF, show ¬ (n + 1 + j.val < n + 1) by omega]), xorFin_zero]
      rw [htail, Bool.xor_false, ← h0]
      exact xorFin_congr fun j => by simp [cF, j.isLt, idx1]
    have h0 := hliAll cF hF ⟨i.val, by omega⟩
    simpa [cF, i.isLt] using h0
  -- Extract an `n`-element subset `idxN : Fin n → Fin s` whose span `Vn` contains a nonzero singular matrix!
  obtain ⟨jDrop, Y, hYVn, hYnz, hYrk⟩ := exists_singular_n_subset (by omega) (fun i => circ.mask (idx1 i)) hli1
  let idxN : Fin n → Fin s := fun i => idx1 (skipFin jDrop i)
  have hinjN : ∀ i j, idxN i = idxN j → i = j := fun i j h => skipFin_injective jDrop (hinj1 _ _ h)
  have hliN : LinIndep (fun i => circ.mask (idxN i)) := fun c hc i => by
    let cFull : Fin (n + 1) → Bool := fun t =>
      if h : t.val < jDrop.val then c ⟨t.val, by have := jDrop.isLt; omega⟩
      else if h2 : t.val = jDrop.val then false
      else c ⟨t.val - 1, by have := t.isLt; omega⟩
    have hF : vcomb cFull (fun t => circ.mask (idx1 t)) = vzero := funext fun x => by
      have h0 := congrFun hc x; simp only [vcomb, vzero] at h0 ⊢
      rw [xorFin_skipFin n jDrop, show cFull jDrop = false by simp [cFull], Bool.false_and, Bool.false_xor, ← h0]
      apply xorFin_congr; intro j
      by_cases hlt : j.val < jDrop.val
      · have hsa : skipFin jDrop j = ⟨j.val, by omega⟩ := by unfold skipFin; simp [hlt]
        simp [cFull, idxN, hsa, hlt]
      · have hsa : skipFin jDrop j = ⟨j.val + 1, by omega⟩ := by unfold skipFin; simp [hlt]
        simp [cFull, idxN, hsa, show ¬ (j.val + 1 < jDrop.val) by omega, show j.val + 1 ≠ jDrop.val by omega]
    have h0 := hli1 cFull hF (skipFin jDrop i)
    by_cases hlt : i.val < jDrop.val
    · have hsa : skipFin jDrop i = ⟨i.val, by omega⟩ := by unfold skipFin; simp [hlt]
      simpa [cFull, hsa, hlt] using h0
    · have hsa : skipFin jDrop i = ⟨i.val + 1, by omega⟩ := by unfold skipFin; simp [hlt]
      simpa [cFull, hsa, show ¬ (i.val + 1 < jDrop.val) by omega, show i.val + 1 ≠ jDrop.val by omega] using h0
  have hs_ge : n ≤ s := by
    have hle : dim (spanSubspace circ.mask) ≤ s := dim_span_le circ.mask
    omega
  -- Prefix subspaces `Vt t = span {mask (idxN 0), …, mask (idxN (t-1))}` (`0 ≤ t ≤ n`)!
  let Vt (t : Nat) (ht : t ≤ n) : Subspace (n * n) :=
    spanSubspace (fun i : Fin t => circ.mask (idxN ⟨i.val, by omega⟩))
  have hdimVt : ∀ (t : Nat) (ht : t ≤ n), dim (Vt t ht) = t := fun t ht => by
    apply dim_eq_of_isBasis (B := fun i : Fin t => circ.mask (idxN ⟨i.val, by omega⟩))
    refine ⟨?_, fun i => ⟨vbasis i, (vcomb_basis i (fun k : Fin t => circ.mask (idxN ⟨k.val, by omega⟩))).symm⟩, fun _ h => h⟩
    intro c hc i
    let cF : Fin n → Bool := fun j => if h : j.val < t then c ⟨j.val, h⟩ else false
    have hF : vcomb cF (fun j => circ.mask (idxN j)) = vzero := funext fun x => by
      have h0 := congrFun hc x; simp only [vcomb, vzero] at h0 ⊢
      have hsp : n = t + (n - t) := by omega
      rw [xorFin_cast hsp, xorFin_add]
      have htail : xorFin (n - t) (fun j => cF ⟨t + j.val, by omega⟩ && circ.mask (idxN ⟨t + j.val, by omega⟩) x) = false := by
        rw [xorFin_congr (g := fun _ => false) (fun j => by simp [cF, show ¬ (t + j.val < t) by omega]), xorFin_zero]
      rw [htail, Bool.xor_false, ← h0]
      exact xorFin_congr fun j => by simp [cF, j.isLt]
    have h0 := hliN cF hF ⟨i.val, by omega⟩
    simpa [cF, i.isLt] using h0
  have hprogVt : ∀ (t : Nat) (ht : t ≤ n),
      Program (r + (s - t)) (rectInputs n n n) (subspaceFamily (perpSubspace (Vt t ht))) := fun t ht =>
    compile_sink_excluding circ (fun i : Fin t => idxN ⟨i.val, by omega⟩)
      (fun i j h => Fin.ext (by have := congrArg Fin.val (hinjN _ _ h); dsimp at this; exact this)) (by omega)
  -- Walk `t = 0, 1, …, n`: either hit rank `≤ n - 2` at first `t` (`dual_rank_collapse_lower`),
  -- or all of `Vt n` has min rank `≥ n - 1` and contains singular `Y` (`singular_n_subspace_lower`)!
  suffices ∀ (t : Nat) (ht : t ≤ n),
      (∀ M, (Vt t ht).mem M → M ≠ vzero → n - 1 ≤ matRank M) ∨ 2 * n * n ≤ r + s by
    rcases this n (Nat.le_refl n) with hminN | hdone
    · have hVn_eq : ∀ v, (Vt n (Nat.le_refl n)).mem v ↔ (spanSubspace (fun i : Fin n => circ.mask (idxN i))).mem v :=
        fun _ => Iff.rfl
      have hlb := singular_n_subspace_lower hn (Vt n (Nat.le_refl n)) (hdimVt n (Nat.le_refl n)) hminN
        ⟨Y, (hVn_eq Y).mpr hYVn, hYnz, by omega⟩ (hprogVt n (Nat.le_refl n))
      omega
    · exact hdone
  intro t
  induction t with
  | zero =>
    intro _
    left; rintro _ ⟨c, rfl⟩ hnz
    exfalso; apply hnz; funext idx; rfl
  | succ t ih =>
    intro ht
    rcases ih (by omega) with hminPrev | hdone
    · by_cases hlow : ∃ C, (Vt (t + 1) ht).mem C ∧ C ≠ vzero ∧ matRank C ≤ n - 2
      · right
        obtain ⟨C, hCV, hCnz, hCrk⟩ := hlow
        have hsub : ∀ v, (Vt t (by omega)).mem v → (Vt (t + 1) ht).mem v := by
          rintro _ ⟨c, rfl⟩
          refine ⟨fun i => if h : i.val < t then c ⟨i.val, h⟩ else false, funext fun x => ?_⟩
          simp only [vcomb]; rw [xorFin_last t]
          simp only [show ¬ (t < t) by omega, ↓reduceDIte, Bool.false_and, Bool.xor_false]
          exact xorFin_congr fun i => by simp [i.isLt]
        have hCnot : ¬ (Vt t (by omega)).mem C := fun h => by have := hminPrev C h hCnz; omega
        have hlb := dual_rank_collapse_lower hn (t := t + 1) (by omega) ht
          (Vt t (by omega)) (Vt (t + 1) ht) hsub (by rw [hdimVt t (by omega), hdimVt (t + 1) ht])
          (hdimVt (t + 1) ht) hminPrev C hCV hCnot hCrk (hprogVt (t + 1) ht)
        omega
      · left; intro M hM hnz
        exact Classical.byContradiction fun hlt => hlow ⟨M, hM, hnz, by omega⟩
    · right; exact hdone

/-- **Unconditional `2 * n^2` Lower Bound for Arbitrary Non-Bilinear Depth-1 Quadratic Circuits (`∀ n ≥ 3`):**
    EVERY depth-1 quadratic Boolean circuit (arbitrary non-bilinear `A·A`, `B·B`, `A·B`, and constant
    terms allowed in every AND gate!) computing binary `n × n` matrix multiplication requires at
    least **`2 * n^2` AND gates** for EVERY `n ≥ 3`! -/
theorem quadratic_circuit_lower_2n2 {n k : Nat} (hn : 3 ≤ n) (circ : QuadCircuit n k) :
    2 * n * n ≤ k := by
  -- First show `dim (spanSubspace circ.mask) = n * n` (if `< n * n`, some `w ≠ 0` is affine → `Program 0` → contradiction!).
  have hdimFull : dim (spanSubspace circ.mask) = n * n := by
    apply Classical.byContradiction; intro hne
    have hlt : dim (spanSubspace circ.mask) < n * n := by have := dim_le (spanSubspace circ.mask); omega
    have hperp_pos : 1 ≤ dim (perpSubspace (spanSubspace circ.mask)) := by
      have := dim_perpSubspace (spanSubspace circ.mask); omega
    obtain ⟨Bp, hBp⟩ := exists_basis_dim (perpSubspace (spanSubspace circ.mask))
    let w := Bp ⟨0, hperp_pos⟩
    have hw_nz : w ≠ vzero := fun h0 => by
      have hc := hBp.1 (vbasis ⟨0, hperp_pos⟩) (by rw [vcomb_basis]; exact h0) ⟨0, hperp_pos⟩
      simp [vbasis] at hc
    have hw_perp : (perpSubspace (spanSubspace circ.mask)).mem w := hBp.2.1 ⟨0, hperp_pos⟩
    -- Compile excluding ALL `k` sink gates (`idx = id : Fin k → Fin k`) → `Program 0` for `perpSubspace (span circ.mask)`!
    have prog0 := compile_sink_excluding circ id (fun _ _ h => h) (Nat.le_refl k)
    rw [Nat.sub_self] at prog0
    have hrr_pos : 1 ≤ rrank (perpSubspace (spanSubspace circ.mask)) := by
      apply Classical.byContradiction; intro h0
      have hr0 : rrank (perpSubspace (spanSubspace circ.mask)) = 0 := by omega
      have hprod := dim_le_lrank_mul_rrank (perpSubspace (spanSubspace circ.mask))
      rw [hr0, Nat.mul_zero] at hprod; omega
    have hlb := rrank_lower (perpSubspace (spanSubspace circ.mask)) prog0
    have hpos : 1 ≤ n * rrank (perpSubspace (spanSubspace circ.mask)) := Nat.mul_pos (by omega) hrr_pos
    omega
  have hn1 : n + 1 ≤ n * n := by
    have h1 : 3 * n ≤ n * n := Nat.mul_le_mul_right n hn
    omega
  have hlb := sink_layer_breaks_alder_strassen hn circ (by omega)
  omega

/-- **Unconditional Arbitrary-Depth `3 × 3` Breaking (`18 = 2 * 3^2 ≤ k`):**
    Closes the unique `n = 3` division algebra `GF(8)` via `ThreeByThreeUnconditional18`. -/
theorem three_by_three_unconditional_2n2 {k : Nat}
    (prog : Program k (rectInputsN 3 3) (rectOutputsN 3 3)) :
    2 * 3 * 3 ≤ k :=
  ThreeByThreeUnconditional18.three_by_three_unconditional_lower18 prog

/-! #### Concrete Specializations for `4 × 4` and `5 × 5` -/

theorem four_by_four_singular_hyperplane_lower_31 {k : Nat}
    (C : Vec (4 * 4)) (hCnz : C ≠ vzero) (hCsing : matRank C ≤ 3)
    (prog : Program k (rectInputs 4 4 4) (subspaceFamily (perpSubspace (spanSubspace (fun _ : Fin 1 => C))))) :
    31 ≤ k :=
  singular_hyperplane_breaks_alder_strassen (n := 4) (by omega) C hCnz hCsing prog

theorem five_by_five_singular_hyperplane_lower_49 {k : Nat}
    (C : Vec (5 * 5)) (hCnz : C ≠ vzero) (hCsing : matRank C ≤ 4)
    (prog : Program k (rectInputs 5 5 5) (subspaceFamily (perpSubspace (spanSubspace (fun _ : Fin 1 => C))))) :
    49 ≤ k :=
  singular_hyperplane_breaks_alder_strassen (n := 5) (by omega) C hCnz hCsing prog

theorem four_by_four_quadratic_lower_32 {k : Nat} (circ : QuadCircuit 4 k) : 32 ≤ k :=
  quadratic_circuit_lower_2n2 (n := 4) (by omega) circ

theorem five_by_five_quadratic_lower_50 {k : Nat} (circ : QuadCircuit 5 k) : 50 ≤ k :=
  quadratic_circuit_lower_2n2 (n := 5) (by omega) circ

/-! #### Axiom Audit on Every Exported Headline Theorem -/

#print axioms dim_three_subspace_lower_3m
#print axioms rect_breaks_alder_strassen_np_3m
#print axioms rect_breaks_alder_strassen_strict
#print axioms four_by_two_by_four_lower_19
#print axioms five_by_two_by_five_lower_28
#print axioms six_by_three_by_six_lower_42
#print axioms mixed_border_elim
#print axioms dual_rank_collapse_lower
#print axioms division_algebra_duality
#print axioms n4_d2_top2_closure
#print axioms singular_n_subspace_lower
#print axioms singular_hyperplane_breaks_alder_strassen
#print axioms beyond_alder_strassen_division_dichotomy
#print axioms singular_last_gate_lower_2n2
#print axioms exists_singular_n_subset
#print axioms sink_layer_breaks_alder_strassen
#print axioms quadratic_circuit_lower_2n2
#print axioms three_by_three_unconditional_2n2
#print axioms four_by_four_singular_hyperplane_lower_31
#print axioms five_by_five_singular_hyperplane_lower_49
#print axioms four_by_four_quadratic_lower_32
#print axioms five_by_five_quadratic_lower_50

end BeyondStrassen.BeyondAlderStrassen
