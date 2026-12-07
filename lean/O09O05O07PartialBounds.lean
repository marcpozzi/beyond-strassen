import All22HybridExact
import ShareLower

/-! Pure-kernel Lean 4 formalization of sharp partial-sharing bounds and structural
    obstructions on the remaining open frontiers:

    ### Part 1 — Option 1: The 15 Codimension-1 Hyperplanes for Full `(AB, A'C)` (`O08 [9] + O09 [6]`)
    1. `isHyperplane_iff_mask`, `isHyperplane_isLinearSubspace`, `census_15_hyperplanes`:
       Out of all 67 linear subspaces of `M₂(𝔽₂)`, exactly `15` are codimension-1 hyperplanes
       (dimension 3), partitioned disjointly into `O08` (9 spaces, single shared entry) and
       `O09` (6 spaces, shared trace).
    2. `all_9_O08_hyperplanes_ab_ac_exact_14`:
       For ALL 9 hyperplanes of `O08` (and `O10`), exact `MC(AB, A'C | A' - A ∈ L) = 14`,
       bridging the general `FullPairDom L` model to `ShareLower.single_entry_lower`.
    3. `o09_ab_ac_rank1_col_restriction_lower_13` & `o09_ab_ac_rank1_col_restriction_exact_13`:
       Pure-algebra exact `13` on `O09` (`tr(A) = tr(A')`) on the direct subtype `C.a = false`
       (via `GeneralNDirectSum.peel_mul_bit` `-2` + `shared_trace_2x2_and_vec_exact` `11`).
    4. `all_6_O09_hyperplanes_ab_ac_bounds` & `all_15_hyperplanes_ab_ac_classification`:
       For ALL 6 shared-trace hyperplanes of `O09`, `13 ≤ MC(AB, A'C | A' - A ∈ L) ≤ 14`.
    5. `o09_ab_ac_orbit1_hyperplane_lower_13` & `o09_ab_ac_orbit1_hyperplane_exact_13`:
       Pure-algebra exact `13` on the Orbit-1 `(rk 0, rk 1)` 7-output hyperplane of `O09 (AB, A'C)`
       dropping `(A'C)_{00}` (via `GeneralNDirectSum.eliminate_section_family` `-2` + `11`).
    6. `o09_ab_ac_tr0_upper_12`, `o09_ab_ac_tr0_subtype_upper_12`, `o09_ab_ac_tr1_subtype_upper_12`,
       `o09_ab_ac_shared_trBC_upper_13`:
       Explicit `12`-gate circuits on BOTH trace fibers (`tr = 0` and `tr = 1`, witnessing the
       trace-fiber collapse barrier) and an explicit `13`-gate circuit on `tr(B) = tr(C)`.

    ### Part 2 — Option 3: `O05` and `O07` Oracle-Batch, `s = 3` Hyperplane Obstruction, & `3s` Collapses
    7. `o05_s1_oracle_lower_4`, `o07_s1_oracle_lower_4`, `o05_all_s_oracle_lower`,
       `o07_all_s_oracle_lower`, `o05_s2_oracle_lower_7`, `o07_s2_oracle_lower_7`:
       For ALL `s ≥ 1`, `3s + 1 ≤ MC` even when an arbitrary 2-bit Boolean oracle of the
       shared invariants (`(c, t)` for `O05`, `(u, v)` for `O07`) is provided at zero cost;
       in particular `4 ≤ MC` at `s = 1` and `7 ≤ MC` at `s = 2`.
    8. `o05_a_restriction_peel_3`, `o05_s3_a_hyperplane_lower_11`,
       `o05_s3_a_hyperplane_subtype_lower_11`, `o05_s2_a_hyperplane_oracle_lower_7`,
       `o05_s3_affine_surj_count_2044`, `o05_s3_affine_surj_lower_11`:
       Pure-algebra `3`-gate peel of an `O05` block under any restriction `a = L(u)` for which
       `(c, L ⊕ t)` is surjective onto `𝔽₂²`, proving that at `s = 3` restricting `a₃ = L(other)`
       still requires `≥ 11` AND gates (kernel-proved on `2,044` of all `2,048` affine `a₃`-hyperplanes)
       and `≥ 7` on the `s = 2` oracle hyperplane.
    9. `o05_c0_upper_3s`, `o05_t0_upper_3s`, `o05_ct_upper_3s`,
       `o07_u0_upper_3s`, `o07_v0_upper_3s`, `o07_uv_upper_3s`:
       Explicit `3s`-gate circuits (`9` at `s = 3`) on ALL 3 shared-invariant hyperplanes of
       both `O05` (`c = 0, t = 0, c = t`) and `O07` (`u = 0, v = 0, u = v`), formally witnessing
       the `3s` collapse barrier that blocks standard first-gate restriction proofs of `12`.

    Zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only. -/
namespace BeyondStrassen.O09O05O07PartialBounds

open BeyondStrassen.Restriction
open BeyondStrassen.Matrix
open BeyondStrassen.ShareUpperAll
open BeyondStrassen.TwoByTwoBatchLower
open BeyondStrassen.SharedRowColBatchLower
open BeyondStrassen.SharedTraceColLower
open BeyondStrassen.GeneralNDirectSum
open BeyondStrassen.Complete67Classification
open BeyondStrassen.AllSBatchClassification
open BeyondStrassen.All22HybridExact

/-! ### Part 1: Full `(AB, A'C)` Across All 15 Codimension-1 Hyperplanes (`O08 [9] + O09 [6]`) -/

/-- Domain for computing two full `2 × 2` matrix products `(A B, (A ⊕ Δ) C)` with `Δ ∈ L`. -/
structure FullPairDom (L : M → Prop) where
  A : M
  Δ : M
  inL : L Δ
  B : M
  C : M

/-- Raw Boolean input signals of `FullPairDom L` (`A`, `A ⊕ Δ`, `B`, `C`). -/
def fullPairInputs (L : M → Prop) : Family (FullPairDom L) := fun f =>
  MatrixLower.ports (fun z => z.A) f ∨
  MatrixLower.ports (fun z => addM z.A z.Δ) f ∨
  MatrixLower.ports (fun z => z.B) f ∨
  MatrixLower.ports (fun z => z.C) f

/-- Target outputs of `(A B, (A ⊕ Δ) C)` (8 scalar Boolean entries). -/
def fullPairOutputs (L : M → Prop) : Family (FullPairDom L) := fun f =>
  MatrixLower.ports (fun z => multiply z.A z.B) f ∨
  MatrixLower.ports (fun z => multiply (addM z.A z.Δ) z.C) f

/-- Exact unrestricted multiplicative complexity `n` for `(A B, (A ⊕ Δ) C)` on `L`. -/
def ExactFullPairMC (L : M → Prop) (n : Nat) : Prop :=
  (∀ {k : Nat}, Program k (fullPairInputs L) (fullPairOutputs L) → n ≤ k) ∧
  Program n (fullPairInputs L) (fullPairOutputs L)

/-- Canonical `O08` codimension-1 hyperplane `{Δ ∈ M₂(𝔽₂) : d = 0}` (shared entry `A_22 = A'_22`). -/
def singleEntryPlane (Δ : M) : Prop :=
  Δ.d = false

/-- Standard linear-algebra definition of a codimension-1 hyperplane of `M₂(𝔽₂)`:
    `L = ker(Δ ↦ tr(Φ Δ))` for a nonzero matrix `Φ ∈ M₂(𝔽₂) \ {0}`. -/
def IsHyperplane (L : M → Prop) : Prop :=
  ∃ Φ : M, Φ ≠ Matrix.zero ∧ ∀ Δ : M, L Δ ↔ Matrix.trace (multiply Φ Δ) = false

def isSingleEntryM (m : M) : Bool := !m.d

def isHyperplaneMask (mask : Nat) : Bool :=
  (allM.filter (hasMask mask)).length == 8

private theorem isSingleEntryM_iff (Δ : M) : singleEntryPlane Δ ↔ isSingleEntryM Δ = true := by
  rcases Δ with ⟨a, b, c, d⟩; simp [singleEntryPlane, isSingleEntryM]

private theorem isTrM_iff' (Δ : M) : trPlane Δ ↔ isTrM Δ = true := by
  rcases Δ with ⟨a, b, c, d⟩; simp [trPlane, isTrM]

private def hyperplaneMaskOf (Φ : M) : Nat :=
  allM.foldl (fun acc Δ => if !Matrix.trace (multiply Φ Δ) then acc ||| (1 <<< toMask Δ) else acc) 0

private theorem hyperplaneMaskOf_hasMask :
    allM.all (fun Φ =>
      allM.all (fun Δ =>
        hasMask (hyperplaneMaskOf Φ) Δ == !Matrix.trace (multiply Φ Δ))) = true := by
  decide

private theorem nonzero_hyperplanes_match_15 :
    (allM.filter (fun Φ => Φ != Matrix.zero)).all (fun Φ =>
      allSubspaceMasks67.contains (hyperplaneMaskOf Φ) &&
      isHyperplaneMask (hyperplaneMaskOf Φ)) = true ∧
    (allSubspaceMasks67.filter isHyperplaneMask).all (fun mask =>
      (allM.filter (fun Φ => Φ != Matrix.zero)).any (fun Φ =>
        hyperplaneMaskOf Φ == mask)) = true := by
  decide

/-- **Exact `Bool ↔ Prop` Bridge for Codimension-1 Hyperplanes:**
    A predicate `L : M → Prop` is a codimension-1 hyperplane `ker(Δ ↦ tr(Φ Δ))` (`Φ ≠ 0`)
    if and only if it equals `hasMask mask · = true` for one of the 15 hyperplane masks
    in `allSubspaceMasks67.filter isHyperplaneMask`. -/
theorem isHyperplane_iff_mask (L : M → Prop) :
    IsHyperplane L ↔
      ∃ mask ∈ allSubspaceMasks67, isHyperplaneMask mask = true ∧
        ∀ Δ : M, L Δ ↔ hasMask mask Δ = true := by
  constructor
  · rintro ⟨Φ, hΦ0, hL⟩
    have hΦm : Φ ∈ allM.filter (fun X => X != Matrix.zero) :=
      List.mem_filter.mpr ⟨mem_allM Φ, bne_iff_ne.mpr hΦ0⟩
    have h1 := List.all_eq_true.mp nonzero_hyperplanes_match_15.1 Φ hΦm
    rcases Bool.and_eq_true_iff.mp h1 with ⟨hmem, hhyp⟩
    refine ⟨hyperplaneMaskOf Φ, List.elem_iff.mp hmem, hhyp, fun Δ => ?_⟩
    have hhm := List.all_eq_true.mp (List.all_eq_true.mp hyperplaneMaskOf_hasMask Φ (mem_allM Φ)) Δ (mem_allM Δ)
    have hhm' : hasMask (hyperplaneMaskOf Φ) Δ = !Matrix.trace (multiply Φ Δ) := beq_iff_eq.mp hhm
    rw [hL Δ, hhm']
    cases Matrix.trace (multiply Φ Δ) <;> simp
  · rintro ⟨mask, hmem, hhyp, hL⟩
    have hmf : mask ∈ allSubspaceMasks67.filter isHyperplaneMask := List.mem_filter.mpr ⟨hmem, hhyp⟩
    have h2 := List.all_eq_true.mp nonzero_hyperplanes_match_15.2 mask hmf
    obtain ⟨Φ, hΦf, hΦeq⟩ := List.any_eq_true.mp h2
    have hΦ0 : Φ ≠ Matrix.zero := bne_iff_ne.mp (List.mem_filter.mp hΦf).2
    have hmeq : hyperplaneMaskOf Φ = mask := beq_iff_eq.mp hΦeq
    refine ⟨Φ, hΦ0, fun Δ => ?_⟩
    have hhm := List.all_eq_true.mp (List.all_eq_true.mp hyperplaneMaskOf_hasMask Φ (mem_allM Φ)) Δ (mem_allM Δ)
    have hhm' : hasMask mask Δ = !Matrix.trace (multiply Φ Δ) := hmeq ▸ beq_iff_eq.mp hhm
    rw [hL Δ, hhm']
    cases Matrix.trace (multiply Φ Δ) <;> simp

/-- Every codimension-1 hyperplane of `M₂(𝔽₂)` is a linear subspace. -/
theorem isHyperplane_isLinearSubspace {L : M → Prop} (hH : IsHyperplane L) :
    IsLinearSubspace L := by
  obtain ⟨mask, hmem, _, hL⟩ := (isHyperplane_iff_mask L).mp hH
  have hsub := mask_in_67_isLinearSubspace mask hmem
  exact ⟨(hL Matrix.zero).mpr hsub.1, fun x y hx hy => (hL (addM x y)).mpr (hsub.2 x y ((hL x).mp hx) ((hL y).mp hy))⟩

/-- **Pure-Kernel 15-Hyperplane Census:**
    Out of all 67 linear subspaces of `M₂(𝔽₂)`, exactly `15` are codimension-1 hyperplanes
    (dimension 3, cardinality 8), partitioned disjointly into `O08` (`9` single-entry spaces)
    and `O09` (`6` shared-trace spaces). -/
theorem census_15_hyperplanes :
    let hyps := allSubspaceMasks67.filter isHyperplaneMask
    hyps.length = 15 ∧
    (hyps.filter (containsConjOf isSingleEntryM)).length = 9 ∧
    (hyps.filter (containsConjOf isTrM)).length = 6 ∧
    (hyps.filter (fun m => containsConjOf isSingleEntryM m && containsConjOf isTrM m)).length = 0 ∧
    hyps.all (fun m => containsConjOf isSingleEntryM m || containsConjOf isTrM m) = true := by
  decide

private theorem pull_single_prod {X : Type} {B : Family X} (A R : X → M)
    (hA : ∀ f, MatrixLower.ports A f → Aff B f)
    (hR : ∀ f, MatrixLower.ports R f → Aff B f) :
    Program 7 B (MatrixLower.ports (fun z => multiply (A z) (R z))) := by
  let proj : X → RectDom 2 := fun z =>
    (A z,
      (fun j => if j.val == 0 then (R z).a else (R z).b,
       fun j => if j.val == 0 then (R z).c else (R z).d))
  have hp := programPull (two_by_two_batch_upper 2) proj (C := B) (by
    rintro f (rfl | rfl | rfl | rfl | ⟨⟨j, hj⟩, rfl⟩ | ⟨⟨j, hj⟩, rfl⟩)
    · exact hA _ (Or.inl rfl)
    · exact hA _ (Or.inr (Or.inl rfl))
    · exact hA _ (Or.inr (Or.inr (Or.inl rfl)))
    · exact hA _ (Or.inr (Or.inr (Or.inr rfl)))
    · match j with
      | 0 => exact hR _ (Or.inl rfl)
      | 1 => exact hR _ (Or.inr (Or.inl rfl))
      | _ + 2 => omega
    · match j with
      | 0 => exact hR _ (Or.inr (Or.inr (Or.inl rfl)))
      | 1 => exact hR _ (Or.inr (Or.inr (Or.inr rfl)))
      | _ + 2 => omega)
  apply decode hp
  rintro f (rfl | rfl | rfl | rfl)
  · exact .base _ ⟨_, Or.inl ⟨⟨0, by omega⟩, rfl⟩, rfl⟩
  · exact .base _ ⟨_, Or.inl ⟨⟨1, by omega⟩, rfl⟩, rfl⟩
  · exact .base _ ⟨_, Or.inr ⟨⟨0, by omega⟩, rfl⟩, rfl⟩
  · exact .base _ ⟨_, Or.inr ⟨⟨1, by omega⟩, rfl⟩, rfl⟩

/-- Universal `14`-gate upper bound (`7 + 7` via Strassen) for `(AB, A'C)` on every `L`. -/
theorem fullPair_upper_14 (L : M → Prop) :
    Program 14 (fullPairInputs L) (fullPairOutputs L) := by
  have p1 : Program 7 (fullPairInputs L) (MatrixLower.ports (fun z : FullPairDom L => multiply z.A z.B)) :=
    pull_single_prod (fun z : FullPairDom L => z.A) (fun z : FullPairDom L => z.B)
      (fun _ h => .base _ (Or.inl h))
      (fun _ h => .base _ (Or.inr (Or.inr (Or.inl h))))
  have p2 : Program 7 (fullPairInputs L) (MatrixLower.ports (fun z : FullPairDom L => multiply (addM z.A z.Δ) z.C)) :=
    pull_single_prod (fun z : FullPairDom L => addM z.A z.Δ) (fun z : FullPairDom L => z.C)
      (fun _ h => .base _ (Or.inr (Or.inl h)))
      (fun _ h => .base _ (Or.inr (Or.inr (Or.inr h))))
  exact CopyUpper.join p1 p2

private theorem aff_scale_sig' {X : Type} {B : Family X} (c : Bool) {f : Signal X} (hf : Aff B f) :
    Aff B (fun z => c && f z) := by
  cases c
  · exact .konst false
  · simpa using hf

private theorem aff_ports_mul_left {X : Type} {B : Family X} (P : M) (A : X → M)
    (hA : ∀ f, MatrixLower.ports A f → Aff B f) :
    ∀ f, MatrixLower.ports (fun z => multiply P (A z)) f → Aff B f := by
  have ha := hA _ (Or.inl rfl)
  have hb := hA _ (Or.inr (Or.inl rfl))
  have hc := hA _ (Or.inr (Or.inr (Or.inl rfl)))
  have hd := hA _ (Or.inr (Or.inr (Or.inr rfl)))
  rintro f (rfl | rfl | rfl | rfl)
  · exact .add (aff_scale_sig' P.a ha) (aff_scale_sig' P.b hc)
  · exact .add (aff_scale_sig' P.a hb) (aff_scale_sig' P.b hd)
  · exact .add (aff_scale_sig' P.c ha) (aff_scale_sig' P.d hc)
  · exact .add (aff_scale_sig' P.c hb) (aff_scale_sig' P.d hd)

private theorem aff_ports_mul_right {X : Type} {B : Family X} (A : X → M) (Q : M)
    (hA : ∀ f, MatrixLower.ports A f → Aff B f) :
    ∀ f, MatrixLower.ports (fun z => multiply (A z) Q) f → Aff B f := by
  have ha := hA _ (Or.inl rfl)
  have hb := hA _ (Or.inr (Or.inl rfl))
  have hc := hA _ (Or.inr (Or.inr (Or.inl rfl)))
  have hd := hA _ (Or.inr (Or.inr (Or.inr rfl)))
  have hcomm : ∀ (c : Bool) (g : Signal X), (fun z => g z && c) = (fun z => c && g z) :=
    fun c g => funext fun z => Bool.and_comm _ _
  rintro f (rfl | rfl | rfl | rfl)
  · change Aff B (fun z => xor ((A z).a && Q.a) ((A z).b && Q.c))
    rw [show (fun z => xor ((A z).a && Q.a) ((A z).b && Q.c)) =
        plus (fun z => Q.a && (A z).a) (fun z => Q.c && (A z).b) from
        funext fun z => by simp [plus, Bool.and_comm]]
    exact .add (aff_scale_sig' Q.a ha) (aff_scale_sig' Q.c hb)
  · change Aff B (fun z => xor ((A z).a && Q.b) ((A z).b && Q.d))
    rw [show (fun z => xor ((A z).a && Q.b) ((A z).b && Q.d)) =
        plus (fun z => Q.b && (A z).a) (fun z => Q.d && (A z).b) from
        funext fun z => by simp [plus, Bool.and_comm]]
    exact .add (aff_scale_sig' Q.b ha) (aff_scale_sig' Q.d hb)
  · change Aff B (fun z => xor ((A z).c && Q.a) ((A z).d && Q.c))
    rw [show (fun z => xor ((A z).c && Q.a) ((A z).d && Q.c)) =
        plus (fun z => Q.a && (A z).c) (fun z => Q.c && (A z).d) from
        funext fun z => by simp [plus, Bool.and_comm]]
    exact .add (aff_scale_sig' Q.a hc) (aff_scale_sig' Q.c hd)
  · change Aff B (fun z => xor ((A z).c && Q.b) ((A z).d && Q.d))
    rw [show (fun z => xor ((A z).c && Q.b) ((A z).d && Q.d)) =
        plus (fun z => Q.b && (A z).c) (fun z => Q.d && (A z).d) from
        funext fun z => by simp [plus, Bool.and_comm]]
    exact .add (aff_scale_sig' Q.b hc) (aff_scale_sig' Q.d hd)

private theorem dot_assoc' (a b c d e f g h : Bool) :
    Matrix.dot (Matrix.dot a b c e) (Matrix.dot a b d f) g h =
    Matrix.dot a b (Matrix.dot c d g h) (Matrix.dot e f g h) := by
  have hcheck : ∀ a b c d e f g h : Bool,
      Matrix.dot (Matrix.dot a b c e) (Matrix.dot a b d f) g h =
      Matrix.dot a b (Matrix.dot c d g h) (Matrix.dot e f g h) := by decide
  exact hcheck a b c d e f g h

private theorem multiply_assoc' (X Y Z : M) :
    multiply (multiply X Y) Z = multiply X (multiply Y Z) := by
  rcases X with ⟨x0, x1, x2, x3⟩; rcases Y with ⟨y0, y1, y2, y3⟩; rcases Z with ⟨z0, z1, z2, z3⟩
  simp only [multiply, M.mk.injEq]
  exact ⟨dot_assoc' x0 x1 y0 y1 y2 y3 z0 z2, dot_assoc' x0 x1 y0 y1 y2 y3 z1 z3,
         dot_assoc' x2 x3 y0 y1 y2 y3 z0 z2, dot_assoc' x2 x3 y0 y1 y2 y3 z1 z3⟩

private theorem multiply_id_left (X : M) : multiply Matrix.identity X = X := by
  rcases X with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem multiply_id_right (X : M) : multiply X Matrix.identity = X := by
  rcases X with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem conj_addM' (P Q X Y : M) :
    addM (multiply (multiply P X) Q) (multiply (multiply P Y) Q) =
      multiply (multiply P (addM X Y)) Q := by
  have hL : ∀ (A U V : M), addM (multiply A U) (multiply A V) = multiply A (addM U V) := by
    rintro ⟨a0, a1, a2, a3⟩ ⟨u0, u1, u2, u3⟩ ⟨v0, v1, v2, v3⟩
    have hdot : ∀ p0 p1 q0 q1 r0 r1 : Bool,
        xor (xor (p0 && q0) (p1 && q1)) (xor (p0 && r0) (p1 && r1)) =
        xor (p0 && xor q0 r0) (p1 && xor q1 r1) := by decide
    simp only [addM, multiply, Matrix.dot, M.mk.injEq]
    exact ⟨hdot a0 a1 u0 u2 v0 v2, hdot a0 a1 u1 u3 v1 v3,
           hdot a2 a3 u0 u2 v0 v2, hdot a2 a3 u1 u3 v1 v3⟩
  have hR : ∀ (U V B : M), addM (multiply U B) (multiply V B) = multiply (addM U V) B := by
    rintro ⟨u0, u1, u2, u3⟩ ⟨v0, v1, v2, v3⟩ ⟨b0, b1, b2, b3⟩
    have hdot : ∀ p0 p1 q0 q1 r0 r1 : Bool,
        xor (xor (p0 && r0) (p1 && r1)) (xor (q0 && r0) (q1 && r1)) =
        xor (xor p0 q0 && r0) (xor p1 q1 && r1) := by decide
    simp only [addM, multiply, Matrix.dot, M.mk.injEq]
    exact ⟨hdot u0 u1 v0 v1 b0 b2, hdot u0 u1 v0 v1 b1 b3,
           hdot u2 u3 v2 v3 b0 b2, hdot u2 u3 v2 v3 b1 b3⟩
  rw [hR, hL]

private theorem mat_inv_recover (P Q A B : M) (hP : det P = true) (hQ : det Q = true) :
    multiply (adj P) (multiply (multiply (multiply P A) Q) (multiply (adj Q) B)) = multiply A B := by
  have hPi := (two_sided_inverse P hP).2
  have hQi := (two_sided_inverse Q hQ).1
  rw [multiply_assoc' (multiply P A) Q (multiply (adj Q) B),
      ← multiply_assoc' Q (adj Q) B, hQi, multiply_id_left,
      ← multiply_assoc' (adj P) (multiply P A) B,
      ← multiply_assoc' (adj P) P A, hPi, multiply_id_left]

private theorem xor_cancel_left' (x y : Bool) : xor x (xor x y) = y := by
  cases x <;> cases y <;> rfl

private theorem addM_cancel_left' (X Y : M) : addM X (addM X Y) = Y := by
  rcases X with ⟨a1, b1, c1, d1⟩; rcases Y with ⟨a2, b2, c2, d2⟩
  simp only [addM, xor_cancel_left']

/-- `(GL₂ × GL₂)`-conjugation transport for full `(AB, A'C)` pairs:
    if `P L₀ Q ⊆ L` for invertible `P, Q ∈ GL₂(𝔽₂)`, any `k`-gate circuit on `L` yields
    a `k`-gate circuit on `L₀`. -/
theorem fullPair_conjugate_lower {L0 L : M → Prop} (P Q : M) (hP : det P = true) (hQ : det Q = true)
    (hsub : ∀ Δ, L0 Δ → L (multiply (multiply P Δ) Q)) {k : Nat}
    (p : Program k (fullPairInputs L) (fullPairOutputs L)) :
    Program k (fullPairInputs L0) (fullPairOutputs L0) := by
  let emb : FullPairDom L0 → FullPairDom L := fun z =>
    { A := multiply (multiply P z.A) Q,
      Δ := multiply (multiply P z.Δ) Q,
      inL := hsub _ z.inL,
      B := multiply (adj Q) z.B,
      C := multiply (adj Q) z.C }
  have hp := programPull p emb (C := fullPairInputs L0) (by
    rintro f (hA | hAp | hB | hC)
    · have hm := aff_ports_mul_right (B := fullPairInputs L0) (fun z : FullPairDom L0 => multiply P z.A) Q
        (aff_ports_mul_left (B := fullPairInputs L0) P (fun z : FullPairDom L0 => z.A) (fun _ h => .base _ (Or.inl h)))
      rcases hA with rfl | rfl | rfl | rfl
      · exact hm _ (Or.inl rfl)
      · exact hm _ (Or.inr (Or.inl rfl))
      · exact hm _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact hm _ (Or.inr (Or.inr (Or.inr rfl)))
    · have hEq : ∀ z : FullPairDom L0,
          addM (emb z).A (emb z).Δ = multiply (multiply P (addM z.A z.Δ)) Q :=
        fun z => conj_addM' P Q z.A z.Δ
      have hm := aff_ports_mul_right (B := fullPairInputs L0) (fun z : FullPairDom L0 => multiply P (addM z.A z.Δ)) Q
        (aff_ports_mul_left (B := fullPairInputs L0) P (fun z : FullPairDom L0 => addM z.A z.Δ) (fun _ h => .base _ (Or.inr (Or.inl h))))
      rcases hAp with rfl | rfl | rfl | rfl
      · rw [show pull emb (fun z : FullPairDom L => (addM z.A z.Δ).a) =
            fun z => (multiply (multiply P (addM z.A z.Δ)) Q).a from funext fun z => congrArg M.a (hEq z)]
        exact hm _ (Or.inl rfl)
      · rw [show pull emb (fun z : FullPairDom L => (addM z.A z.Δ).b) =
            fun z => (multiply (multiply P (addM z.A z.Δ)) Q).b from funext fun z => congrArg M.b (hEq z)]
        exact hm _ (Or.inr (Or.inl rfl))
      · rw [show pull emb (fun z : FullPairDom L => (addM z.A z.Δ).c) =
            fun z => (multiply (multiply P (addM z.A z.Δ)) Q).c from funext fun z => congrArg M.c (hEq z)]
        exact hm _ (Or.inr (Or.inr (Or.inl rfl)))
      · rw [show pull emb (fun z : FullPairDom L => (addM z.A z.Δ).d) =
            fun z => (multiply (multiply P (addM z.A z.Δ)) Q).d from funext fun z => congrArg M.d (hEq z)]
        exact hm _ (Or.inr (Or.inr (Or.inr rfl)))
    · have hm := aff_ports_mul_left (B := fullPairInputs L0) (adj Q) (fun z : FullPairDom L0 => z.B)
        (fun _ h => .base _ (Or.inr (Or.inr (Or.inl h))))
      rcases hB with rfl | rfl | rfl | rfl
      · exact hm _ (Or.inl rfl)
      · exact hm _ (Or.inr (Or.inl rfl))
      · exact hm _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact hm _ (Or.inr (Or.inr (Or.inr rfl)))
    · have hm := aff_ports_mul_left (B := fullPairInputs L0) (adj Q) (fun z : FullPairDom L0 => z.C)
        (fun _ h => .base _ (Or.inr (Or.inr (Or.inr h))))
      rcases hC with rfl | rfl | rfl | rfl
      · exact hm _ (Or.inl rfl)
      · exact hm _ (Or.inr (Or.inl rfl))
      · exact hm _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact hm _ (Or.inr (Or.inr (Or.inr rfl))))
  apply decode hp
  rintro f (hAB | hAC)
  · have hEq : ∀ z : FullPairDom L0,
        multiply z.A z.B = multiply (adj P) (multiply (emb z).A (emb z).B) :=
      fun z => (mat_inv_recover P Q z.A z.B hP hQ).symm
    have hm := aff_ports_mul_left (B := image emb (fullPairOutputs L)) (adj P)
      (fun z : FullPairDom L0 => multiply (emb z).A (emb z).B)
      (fun g hg => by
        rcases hg with rfl | rfl | rfl | rfl
        · exact .base _ ⟨_, Or.inl (Or.inl rfl), rfl⟩
        · exact .base _ ⟨_, Or.inl (Or.inr (Or.inl rfl)), rfl⟩
        · exact .base _ ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
        · exact .base _ ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))), rfl⟩)
    rcases hAB with rfl | rfl | rfl | rfl
    · simpa [hEq] using hm _ (Or.inl rfl)
    · simpa [hEq] using hm _ (Or.inr (Or.inl rfl))
    · simpa [hEq] using hm _ (Or.inr (Or.inr (Or.inl rfl)))
    · simpa [hEq] using hm _ (Or.inr (Or.inr (Or.inr rfl)))
  · have hEq : ∀ z : FullPairDom L0,
        multiply (addM z.A z.Δ) z.C =
          multiply (adj P) (multiply (addM (emb z).A (emb z).Δ) (emb z).C) := fun z => by
      dsimp only [emb]; rw [conj_addM', mat_inv_recover P Q (addM z.A z.Δ) z.C hP hQ]
    have hm := aff_ports_mul_left (B := image emb (fullPairOutputs L)) (adj P)
      (fun z : FullPairDom L0 => multiply (addM (emb z).A (emb z).Δ) (emb z).C)
      (fun g hg => by
        rcases hg with rfl | rfl | rfl | rfl
        · exact .base _ ⟨_, Or.inr (Or.inl rfl), rfl⟩
        · exact .base _ ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact .base _ ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
        · exact .base _ ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩)
    rcases hAC with rfl | rfl | rfl | rfl
    · simpa [hEq] using hm _ (Or.inl rfl)
    · simpa [hEq] using hm _ (Or.inr (Or.inl rfl))
    · simpa [hEq] using hm _ (Or.inr (Or.inr (Or.inl rfl)))
    · simpa [hEq] using hm _ (Or.inr (Or.inr (Or.inr rfl)))

/-- **All 9 `O08` Single-Entry Hyperplanes Exact `14` (`all_9_O08_hyperplanes_ab_ac_exact_14`):**
    For EVERY subspace `L` containing a `(GL₂ × GL₂)`-conjugate of `singleEntryPlane`
    (all 9 hyperplanes of `O08` and `O10`), computing `(A B, A' C)` with `A' - A ∈ L`
    requires **exactly `14`** unrestricted AND gates (`7 + 7`, zero sharing). -/
theorem all_9_O08_hyperplanes_ab_ac_exact_14 (L : M → Prop)
    (hconj : ContainsConjugate singleEntryPlane L) :
    ExactFullPairMC L 14 := by
  refine ⟨fun {k} p => ?_, fullPair_upper_14 L⟩
  obtain ⟨P, Q, hP, hQ, hsub⟩ := hconj
  have p0 := fullPair_conjugate_lower P Q hP hQ hsub p
  let emb : ShareLower.SEDom → FullPairDom singleEntryPlane := fun x =>
    { A := ⟨x.1 0, x.1 1, x.1 2, x.1 6⟩,
      Δ := ⟨xor (x.1 0) (x.1 3), xor (x.1 1) (x.1 4), xor (x.1 2) (x.1 5), false⟩,
      inL := rfl,
      B := ⟨x.2 0, x.2 1, x.2 2, x.2 3⟩,
      C := ⟨x.2 4, x.2 5, x.2 6, x.2 7⟩ }
  have hAp : ∀ x : ShareLower.SEDom,
      addM (emb x).A (emb x).Δ = ⟨x.1 3, x.1 4, x.1 5, x.1 6⟩ := fun x => by
    simp only [emb, addM, xor_cancel_left', Bool.xor_false]
  have hp := programPull p0 emb (C := ShareLower.seOracleInputs) (by
    rintro f (hA | hA' | hB | hC)
    · rcases hA with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inr (Or.inl ⟨⟨0, by omega⟩, rfl⟩))
      · exact .base _ (Or.inr (Or.inl ⟨⟨1, by omega⟩, rfl⟩))
      · exact .base _ (Or.inr (Or.inl ⟨⟨2, by omega⟩, rfl⟩))
      · exact .base _ (Or.inl ⟨id, rfl⟩)
    · rcases hA' with rfl | rfl | rfl | rfl
      · rw [show pull emb (fun z : FullPairDom singleEntryPlane => (addM z.A z.Δ).a) = fun x => x.1 3 from
            funext fun x => congrArg M.a (hAp x)]
        exact .base _ (Or.inr (Or.inl ⟨⟨3, by omega⟩, rfl⟩))
      · rw [show pull emb (fun z : FullPairDom singleEntryPlane => (addM z.A z.Δ).b) = fun x => x.1 4 from
            funext fun x => congrArg M.b (hAp x)]
        exact .base _ (Or.inr (Or.inl ⟨⟨4, by omega⟩, rfl⟩))
      · rw [show pull emb (fun z : FullPairDom singleEntryPlane => (addM z.A z.Δ).c) = fun x => x.1 5 from
            funext fun x => congrArg M.c (hAp x)]
        exact .base _ (Or.inr (Or.inl ⟨⟨5, by omega⟩, rfl⟩))
      · rw [show pull emb (fun z : FullPairDom singleEntryPlane => (addM z.A z.Δ).d) = fun x => x.1 6 from
            funext fun x => congrArg M.d (hAp x)]
        exact .base _ (Or.inl ⟨id, rfl⟩)
    · rcases hB with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inr (Or.inr ⟨0, rfl⟩))
      · exact .base _ (Or.inr (Or.inr ⟨1, rfl⟩))
      · exact .base _ (Or.inr (Or.inr ⟨2, rfl⟩))
      · exact .base _ (Or.inr (Or.inr ⟨3, rfl⟩))
    · rcases hC with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inr (Or.inr ⟨4, rfl⟩))
      · exact .base _ (Or.inr (Or.inr ⟨5, rfl⟩))
      · exact .base _ (Or.inr (Or.inr ⟨6, rfl⟩))
      · exact .base _ (Or.inr (Or.inr ⟨7, rfl⟩)))
  apply ShareLower.single_entry_lower
  apply decode hp
  rintro f ⟨g, hg, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine .base _ ⟨_, Or.inl (Or.inl rfl), funext fun x => ?_⟩
    simp [pull, emb, multiply, Matrix.dot, ShareLower.outMask, ShareLower.outBit,
          ShareLower.b0, ShareLower.b1, ShareLower.b2, ShareLower.b3,
          ShareLower.b4, ShareLower.b5, ShareLower.b6, ShareLower.b7]
  · refine .base _ ⟨_, Or.inl (Or.inr (Or.inl rfl)), funext fun x => ?_⟩
    simp [pull, emb, multiply, Matrix.dot, ShareLower.outMask, ShareLower.outBit,
          ShareLower.b0, ShareLower.b1, ShareLower.b2, ShareLower.b3,
          ShareLower.b4, ShareLower.b5, ShareLower.b6, ShareLower.b7]
  · refine .base _ ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl))), funext fun x => ?_⟩
    simp [pull, emb, multiply, Matrix.dot, ShareLower.outMask, ShareLower.outBit,
          ShareLower.b0, ShareLower.b1, ShareLower.b2, ShareLower.b3,
          ShareLower.b4, ShareLower.b5, ShareLower.b6, ShareLower.b7]
  · refine .base _ ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))), funext fun x => ?_⟩
    simp [pull, emb, multiply, Matrix.dot, ShareLower.outMask, ShareLower.outBit,
          ShareLower.b0, ShareLower.b1, ShareLower.b2, ShareLower.b3,
          ShareLower.b4, ShareLower.b5, ShareLower.b6, ShareLower.b7]
  · refine .base _ ⟨_, Or.inr (Or.inl rfl), funext fun x => ?_⟩
    simp [pull, hAp, emb, multiply, Matrix.dot, ShareLower.outMask, ShareLower.outBit,
          ShareLower.b0, ShareLower.b1, ShareLower.b2, ShareLower.b3,
          ShareLower.b4, ShareLower.b5, ShareLower.b6, ShareLower.b7]
  · refine .base _ ⟨_, Or.inr (Or.inr (Or.inl rfl)), funext fun x => ?_⟩
    simp [pull, hAp, emb, multiply, Matrix.dot, ShareLower.outMask, ShareLower.outBit,
          ShareLower.b0, ShareLower.b1, ShareLower.b2, ShareLower.b3,
          ShareLower.b4, ShareLower.b5, ShareLower.b6, ShareLower.b7]
  · refine .base _ ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), funext fun x => ?_⟩
    simp [pull, hAp, emb, multiply, Matrix.dot, ShareLower.outMask, ShareLower.outBit,
          ShareLower.b0, ShareLower.b1, ShareLower.b2, ShareLower.b3,
          ShareLower.b4, ShareLower.b5, ShareLower.b6, ShareLower.b7]
  · refine .base _ ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), funext fun x => ?_⟩
    simp [pull, hAp, emb, multiply, Matrix.dot, ShareLower.outMask, ShareLower.outBit,
          ShareLower.b0, ShareLower.b1, ShareLower.b2, ShareLower.b3,
          ShareLower.b4, ShareLower.b5, ShareLower.b6, ShareLower.b7]

/-- **Pure-Algebra `O09` Rank-1 Input Restriction Lower Bound (`≥ 13`):**
    On shared trace `trPlane` (`tr(A) = tr(A')`), even AFTER restricting the entry `C.a := false`
    (so `C = [[0, f'], [g', h']]`), computing `(A B, A' C)` still requires at least `13` AND gates:
    peel `2` gates via `peel_mul_bit` on `g'` (multiplying linearly independent `[b', d']`),
    then invoke `shared_trace_2x2_and_vec_exact` (`11`). -/
theorem o09_ab_ac_rank1_col_restriction_lower_13 {k : Nat}
    (p : Program k
      (extBitInputs (sharedTraceHybridInputs 2 1))
      (fun f : Signal (SharedTraceHybridDom 2 1 × Bool) =>
        (∃ g, sharedTraceHybridOutputs 2 1 g ∧ f = fun q => g q.1) ∨
        f = (fun q => q.1.b ⟨0, by omega⟩ && q.2) ∨
        f = (fun q => xor (q.1.a ⟨0, by omega⟩) (xor q.1.A0.a q.1.A0.d) && q.2))) :
    13 ≤ k := by
  let f0 : Signal (SharedTraceHybridDom 2 1) := fun u => u.b ⟨0, by omega⟩
  let f1 : Signal (SharedTraceHybridDom 2 1) := fun u => xor (u.a ⟨0, by omega⟩) (xor u.A0.a u.A0.d)
  have hLI : LinIndepModConst [f0, f1] := by
    intro mask hlen hany c hconst
    match mask with
    | [m0, m1] =>
      let mkDom (a0 b0 : Bool) : SharedTraceHybridDom 2 1 :=
        { A0 := Matrix.zero, Y0 := fun _ => false, Y1 := fun _ => false,
          a := fun _ => a0, b := fun _ => b0, c' := fun _ => false,
          x0 := fun _ => false, x1 := fun _ => false }
      have h00 := congrFun hconst (mkDom false false)
      have h01 := congrFun hconst (mkDom false true)
      have h10 := congrFun hconst (mkDom true false)
      cases m0 <;> cases m1
      · simp [anyTrue] at hany
      · simp [xorSub, f1, mkDom, Matrix.zero] at h00 h10
        rw [← h00] at h10; cases h10
      · simp [xorSub, f0, mkDom] at h00 h01
        rw [← h00] at h01; cases h01
      · simp [xorSub, plus, f0, f1, mkDom, Matrix.zero] at h00 h01
        rw [h00] at h01; cases h01
    | [] | [_] | _ :: _ :: _ :: _ => simp at hlen
  have p' : Program k (extBitInputs (sharedTraceHybridInputs 2 1))
      (extBitTargets (sharedTraceHybridOutputs 2 1) [f0, f1]) := by
    apply decode p
    rintro f (⟨g, hg, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact .base _ (Or.inl ⟨g, hg, rfl⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact .base _ (Or.inr (Or.inl rfl))
      · exact .base _ (Or.inr (Or.inr rfl))
  obtain ⟨h2, pr⟩ := peel_mul_bit hLI p'
  have h11 := shared_trace_2x2_and_vec_exact.1 pr
  simp only [List.length_cons, List.length_nil] at h2 h11
  omega

/-- **All 6 `O09` Shared-Trace Hyperplanes Sharp Bounds (`13 ≤ MC ≤ 14`, Pure Algebra):**
    For EVERY one of the 6 shared-trace hyperplanes `L` (`ContainsConjugate trPlane L`),
    `13 ≤ MC(AB, A'C | A' - A ∈ L) ≤ 14`. -/
theorem all_6_O09_hyperplanes_ab_ac_bounds (L : M → Prop)
    (hconj : ContainsConjugate trPlane L) :
    (∀ {k : Nat}, Program k (fullPairInputs L) (fullPairOutputs L) → 13 ≤ k) ∧
    Program 14 (fullPairInputs L) (fullPairOutputs L) := by
  refine ⟨fun {k} p => ?_, fullPair_upper_14 L⟩
  obtain ⟨P, Q, hP, hQ, hsub⟩ := hconj
  have p0 := fullPair_conjugate_lower P Q hP hQ hsub p
  let emb : SharedTraceHybridDom 2 1 × Bool → FullPairDom trPlane := fun ⟨u, g'⟩ =>
    let A' : M := ⟨u.a ⟨0, by omega⟩, u.b ⟨0, by omega⟩, u.c' ⟨0, by omega⟩,
                   xor (u.a ⟨0, by omega⟩) (xor u.A0.a u.A0.d)⟩
    { A := u.A0,
      Δ := addM u.A0 A',
      inL := by
        change xor u.A0.a (u.a ⟨0, by omega⟩) =
          xor u.A0.d (xor (u.a ⟨0, by omega⟩) (xor u.A0.a u.A0.d))
        cases u.A0.a <;> cases u.A0.d <;> cases u.a ⟨0, by omega⟩ <;> rfl,
      B := ⟨u.Y0 ⟨0, by omega⟩, u.Y0 ⟨1, by omega⟩, u.Y1 ⟨0, by omega⟩, u.Y1 ⟨1, by omega⟩⟩,
      C := ⟨false, u.x0 ⟨0, by omega⟩, g', u.x1 ⟨0, by omega⟩⟩ }
  have hAp : ∀ q : SharedTraceHybridDom 2 1 × Bool,
      addM (emb q).A (emb q).Δ =
        ⟨q.1.a ⟨0, by omega⟩, q.1.b ⟨0, by omega⟩, q.1.c' ⟨0, by omega⟩,
         xor (q.1.a ⟨0, by omega⟩) (xor q.1.A0.a q.1.A0.d)⟩ := fun ⟨u, g'⟩ =>
    addM_cancel_left' u.A0 _
  have hp := programPull p0 emb (C := extBitInputs (sharedTraceHybridInputs 2 1)) (by
    rintro f (hA | hA' | hB | hC)
    · rcases hA with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inl ⟨_, Or.inl (Or.inl rfl), rfl⟩)
      · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inl rfl)), rfl⟩)
      · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl))), rfl⟩)
      · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))), rfl⟩)
    · rcases hA' with rfl | rfl | rfl | rfl
      · rw [show pull emb (fun z : FullPairDom trPlane => (addM z.A z.Δ).a) = fun q => q.1.a ⟨0, by omega⟩ from
            funext fun q => by simp [pull, hAp]]
        exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inl rfl⟩), rfl⟩)
      · rw [show pull emb (fun z : FullPairDom trPlane => (addM z.A z.Δ).b) = fun q => q.1.b ⟨0, by omega⟩ from
            funext fun q => by simp [pull, hAp]]
        exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inr (Or.inl rfl)⟩), rfl⟩)
      · rw [show pull emb (fun z : FullPairDom trPlane => (addM z.A z.Δ).c) = fun q => q.1.c' ⟨0, by omega⟩ from
            funext fun q => by simp [pull, hAp]]
        exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inr (Or.inr (Or.inl rfl))⟩), rfl⟩)
      · have heq : pull emb (fun z : FullPairDom trPlane => (addM z.A z.Δ).d) =
            plus (fun q => q.1.a ⟨0, by omega⟩) (plus (fun q => q.1.A0.a) (fun q => q.1.A0.d)) :=
          funext fun q => by simp [pull, hAp, plus]
        rw [heq]
        exact .add (.base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inl rfl⟩), rfl⟩))
          (.add (.base _ (Or.inl ⟨_, Or.inl (Or.inl rfl), rfl⟩))
                (.base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))), rfl⟩)))
    · rcases hB with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inl ⟨_, Or.inr (Or.inl ⟨⟨0, by omega⟩, Or.inl rfl⟩), rfl⟩)
      · exact .base _ (Or.inl ⟨_, Or.inr (Or.inl ⟨⟨1, by omega⟩, Or.inl rfl⟩), rfl⟩)
      · exact .base _ (Or.inl ⟨_, Or.inr (Or.inl ⟨⟨0, by omega⟩, Or.inr rfl⟩), rfl⟩)
      · exact .base _ (Or.inl ⟨_, Or.inr (Or.inl ⟨⟨1, by omega⟩, Or.inr rfl⟩), rfl⟩)
    · rcases hC with rfl | rfl | rfl | rfl
      · exact .konst false
      · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩), rfl⟩)
      · exact .base _ (Or.inr rfl)
      · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩), rfl⟩))
  apply o09_ab_ac_rank1_col_restriction_lower_13
  apply decode hp
  rintro f (⟨g, hg, rfl⟩ | rfl | rfl)
  · rcases hg with ⟨⟨j, hj⟩, rfl | rfl⟩ | ⟨⟨i, hi⟩, rfl | rfl⟩
    · match j with
      | 0 => exact .base _ ⟨_, Or.inl (Or.inl rfl), rfl⟩
      | 1 => exact .base _ ⟨_, Or.inl (Or.inr (Or.inl rfl)), rfl⟩
      | _ + 2 => omega
    · match j with
      | 0 => exact .base _ ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
      | 1 => exact .base _ ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
      | _ + 2 => omega
    · match i with
      | 0 => exact .base _ ⟨_, Or.inr (Or.inr (Or.inl rfl)), funext fun q => by simp [pull, emb, multiply, Matrix.dot, addM_cancel_left']⟩
      | _ + 1 => omega
    · match i with
      | 0 => exact .base _ ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), funext fun q => by simp [pull, emb, multiply, Matrix.dot, addM_cancel_left']⟩
      | _ + 1 => omega
  · refine .base _ ⟨_, Or.inr (Or.inl rfl), funext fun q => ?_⟩
    simp [pull, emb, multiply, Matrix.dot, addM_cancel_left']
  · refine .base _ ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), funext fun q => ?_⟩
    simp [pull, emb, multiply, Matrix.dot, addM_cancel_left']

/-- **Universal 15-Hyperplane Classification Theorem (`all_15_hyperplanes_ab_ac_classification`):**
    For EVERY codimension-1 hyperplane `L ≤ M₂(𝔽₂)` (`IsHyperplane L`), `L` belongs to
    EXACTLY ONE of the two hyperplane orbits:
    - **`O08` (9 rank-1 functionals):** `ContainsConjugate singleEntryPlane L` and exact `MC(AB, A'C | L) = 14`;
    - **`O09` (6 invertible functionals):** `ContainsConjugate trPlane L` and `13 ≤ MC(AB, A'C | L) ≤ 14`. -/
theorem all_15_hyperplanes_ab_ac_classification (L : M → Prop) (hH : IsHyperplane L) :
    (ContainsConjugate singleEntryPlane L ∧ ¬ ContainsConjugate trPlane L ∧ ExactFullPairMC L 14) ∨
    (ContainsConjugate trPlane L ∧ ¬ ContainsConjugate singleEntryPlane L ∧
      (∀ {k : Nat}, Program k (fullPairInputs L) (fullPairOutputs L) → 13 ≤ k) ∧
      Program 14 (fullPairInputs L) (fullPairOutputs L)) := by
  obtain ⟨mask, hmem, hhyp, hLmask⟩ := (isHyperplane_iff_mask L).mp hH
  have hmf : mask ∈ allSubspaceMasks67.filter isHyperplaneMask := List.mem_filter.mpr ⟨hmem, hhyp⟩
  have hcov := List.all_eq_true.mp census_15_hyperplanes.2.2.2.2 mask hmf
  have hdisj : ¬ (containsConjOf isSingleEntryM mask = true ∧ containsConjOf isTrM mask = true) := by
    intro ⟨h1, h2⟩
    have hm : mask ∈ (allSubspaceMasks67.filter isHyperplaneMask).filter
        (fun m => containsConjOf isSingleEntryM m && containsConjOf isTrM m) :=
      List.mem_filter.mpr ⟨hmf, by simp [h1, h2]⟩
    have hlen := census_15_hyperplanes.2.2.2.1
    rw [List.length_eq_zero_iff] at hlen
    rw [hlen] at hm
    cases hm
  rcases Bool.or_eq_true_iff.mp hcov with hse | htr
  · left
    have hconj : ContainsConjugate singleEntryPlane L :=
      (containsConjOf_iff isSingleEntryM_iff hLmask).mp hse
    have hnot : ¬ ContainsConjugate trPlane L := fun ht =>
      hdisj ⟨hse, (containsConjOf_iff isTrM_iff' hLmask).mpr ht⟩
    exact ⟨hconj, hnot, all_9_O08_hyperplanes_ab_ac_exact_14 L hconj⟩
  · right
    have hconj : ContainsConjugate trPlane L :=
      (containsConjOf_iff isTrM_iff' hLmask).mp htr
    have hnot : ¬ ContainsConjugate singleEntryPlane L := fun hs =>
      hdisj ⟨(containsConjOf_iff isSingleEntryM_iff hLmask).mpr hs, htr⟩
    have hb := all_6_O09_hyperplanes_ab_ac_bounds L hconj
    exact ⟨hconj, hnot, hb.1, hb.2⟩

private theorem prod_c0_upper_6 {X : Type} {B : Family X} (A R : X → M)
    (hca : ∀ z, (R z).a = false)
    (hA : ∀ f, MatrixLower.ports A f → Aff B f)
    (hR : ∀ f, MatrixLower.ports R f → Aff B f) :
    Program 6 B (MatrixLower.ports (fun z => multiply (A z) (R z))) := by
  have ha := hA _ (Or.inl rfl); have hb := hA _ (Or.inr (Or.inl rfl))
  have hc := hA _ (Or.inr (Or.inr (Or.inl rfl))); have hd := hA _ (Or.inr (Or.inr (Or.inr rfl)))
  have hf := hR _ (Or.inr (Or.inl rfl)); have hg := hR _ (Or.inr (Or.inr (Or.inl rfl)))
  have hh := hR _ (Or.inr (Or.inr (Or.inr rfl)))
  refine .gate hb hg
    (.gate (weaken hd) (weaken hg)
      (.gate (weaken (weaken ha)) (weaken (weaken hf))
        (.gate (weaken (weaken (weaken hb))) (weaken (weaken (weaken hh)))
          (.gate (weaken (weaken (weaken (weaken hc)))) (weaken (weaken (weaken (weaken hf))))
            (.gate (weaken (weaken (weaken (weaken (weaken hd))))) (weaken (weaken (weaken (weaken (weaken hh)))))
              (.done ?_))))))
  rintro f (rfl | rfl | rfl | rfl)
  · have heq : (fun z => (multiply (A z) (R z)).a) = mul (fun z => (A z).b) (fun z => (R z).c) :=
      funext fun z => by simp [multiply, Matrix.dot, mul, hca z]
    rw [heq]; exact .base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
  · exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inr rfl))))) (.base _ (Or.inl (Or.inl (Or.inr rfl))))
  · have heq : (fun z => (multiply (A z) (R z)).c) = mul (fun z => (A z).d) (fun z => (R z).c) :=
      funext fun z => by simp [multiply, Matrix.dot, mul, hca z]
    rw [heq]; exact .base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
  · exact .add (.base _ (Or.inl (Or.inr rfl))) (.base _ (Or.inr rfl))

private theorem ports_image {X Y : Type} {emb : X → Y} {F : Family Y} {G : Y → M}
    (hG : ∀ g, MatrixLower.ports G g → F g) :
    ∀ f, MatrixLower.ports (fun x => G (emb x)) f → Aff (image emb F) f := by
  rintro f (rfl | rfl | rfl | rfl)
  · exact .base _ ⟨_, hG _ (Or.inl rfl), rfl⟩
  · exact .base _ ⟨_, hG _ (Or.inr (Or.inl rfl)), rfl⟩
  · exact .base _ ⟨_, hG _ (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
  · exact .base _ ⟨_, hG _ (Or.inr (Or.inr (Or.inr rfl))), rfl⟩

/-- **Exact `MC = 13` on `FullPairDom trPlane` under the Rank-1 Entry Restriction `C.a = false`:**
    Directly on the subtype `{ z : FullPairDom trPlane // z.C.a = false }`, exact unrestricted
    multiplicative complexity is `13` (`7 + 6` upper bound matching the pure-algebra `peel_mul_bit`
    lower bound `2 + 11 = 13`). -/
theorem o09_ab_ac_rank1_col_restriction_exact_13 :
    let Dom := { z : FullPairDom trPlane // z.C.a = false }
    let Inp := image (Subtype.val : Dom → FullPairDom trPlane) (fullPairInputs trPlane)
    let Out := image (Subtype.val : Dom → FullPairDom trPlane) (fullPairOutputs trPlane)
    (∀ {k : Nat}, Program k Inp Out → 13 ≤ k) ∧ Program 13 Inp Out := by
  let Dom := { z : FullPairDom trPlane // z.C.a = false }
  let Inp := image (Subtype.val : Dom → FullPairDom trPlane) (fullPairInputs trPlane)
  let Out := image (Subtype.val : Dom → FullPairDom trPlane) (fullPairOutputs trPlane)
  refine ⟨fun {k} p => ?_, ?_⟩
  · let emb : SharedTraceHybridDom 2 1 × Bool → Dom := fun ⟨u, g'⟩ =>
      let A' : M := ⟨u.a ⟨0, by omega⟩, u.b ⟨0, by omega⟩, u.c' ⟨0, by omega⟩,
                     xor (u.a ⟨0, by omega⟩) (xor u.A0.a u.A0.d)⟩
      ⟨{ A := u.A0,
         Δ := addM u.A0 A',
         inL := by
           change xor u.A0.a (u.a ⟨0, by omega⟩) =
             xor u.A0.d (xor (u.a ⟨0, by omega⟩) (xor u.A0.a u.A0.d))
           cases u.A0.a <;> cases u.A0.d <;> cases u.a ⟨0, by omega⟩ <;> rfl,
         B := ⟨u.Y0 ⟨0, by omega⟩, u.Y0 ⟨1, by omega⟩, u.Y1 ⟨0, by omega⟩, u.Y1 ⟨1, by omega⟩⟩,
         C := ⟨false, u.x0 ⟨0, by omega⟩, g', u.x1 ⟨0, by omega⟩⟩ }, rfl⟩
    have hAp : ∀ q : SharedTraceHybridDom 2 1 × Bool,
        addM (emb q).val.A (emb q).val.Δ =
          ⟨q.1.a ⟨0, by omega⟩, q.1.b ⟨0, by omega⟩, q.1.c' ⟨0, by omega⟩,
           xor (q.1.a ⟨0, by omega⟩) (xor q.1.A0.a q.1.A0.d)⟩ := fun ⟨u, g'⟩ =>
      addM_cancel_left' u.A0 _
    have hp := programPull p emb (C := extBitInputs (sharedTraceHybridInputs 2 1)) (by
      rintro _ ⟨f, (hA | hA' | hB | hC), rfl⟩
      · rcases hA with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inl ⟨_, Or.inl (Or.inl rfl), rfl⟩)
        · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inl rfl)), rfl⟩)
        · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl))), rfl⟩)
        · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))), rfl⟩)
      · rcases hA' with rfl | rfl | rfl | rfl
        · rw [show pull emb (pull Subtype.val (fun z : FullPairDom trPlane => (addM z.A z.Δ).a)) = fun q => q.1.a ⟨0, by omega⟩ from
              funext fun q => by simp [pull, hAp]]
          exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inl rfl⟩), rfl⟩)
        · rw [show pull emb (pull Subtype.val (fun z : FullPairDom trPlane => (addM z.A z.Δ).b)) = fun q => q.1.b ⟨0, by omega⟩ from
              funext fun q => by simp [pull, hAp]]
          exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inr (Or.inl rfl)⟩), rfl⟩)
        · rw [show pull emb (pull Subtype.val (fun z : FullPairDom trPlane => (addM z.A z.Δ).c)) = fun q => q.1.c' ⟨0, by omega⟩ from
              funext fun q => by simp [pull, hAp]]
          exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inr (Or.inr (Or.inl rfl))⟩), rfl⟩)
        · have heq : pull emb (pull Subtype.val (fun z : FullPairDom trPlane => (addM z.A z.Δ).d)) =
              plus (fun q => q.1.a ⟨0, by omega⟩) (plus (fun q => q.1.A0.a) (fun q => q.1.A0.d)) :=
            funext fun q => by simp [pull, hAp, plus]
          rw [heq]
          exact .add (.base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inl rfl⟩), rfl⟩))
            (.add (.base _ (Or.inl ⟨_, Or.inl (Or.inl rfl), rfl⟩))
                  (.base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))), rfl⟩)))
      · rcases hB with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inl ⟨_, Or.inr (Or.inl ⟨⟨0, by omega⟩, Or.inl rfl⟩), rfl⟩)
        · exact .base _ (Or.inl ⟨_, Or.inr (Or.inl ⟨⟨1, by omega⟩, Or.inl rfl⟩), rfl⟩)
        · exact .base _ (Or.inl ⟨_, Or.inr (Or.inl ⟨⟨0, by omega⟩, Or.inr rfl⟩), rfl⟩)
        · exact .base _ (Or.inl ⟨_, Or.inr (Or.inl ⟨⟨1, by omega⟩, Or.inr rfl⟩), rfl⟩)
      · rcases hC with rfl | rfl | rfl | rfl
        · exact .konst false
        · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩), rfl⟩)
        · exact .base _ (Or.inr rfl)
        · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩), rfl⟩))
    apply o09_ab_ac_rank1_col_restriction_lower_13
    apply decode hp
    rintro f (⟨g, hg, rfl⟩ | rfl | rfl)
    · rcases hg with ⟨⟨j, hj⟩, rfl | rfl⟩ | ⟨⟨i, hi⟩, rfl | rfl⟩
      · match j with
        | 0 => exact .base _ ⟨_, ⟨_, Or.inl (Or.inl rfl), rfl⟩, rfl⟩
        | 1 => exact .base _ ⟨_, ⟨_, Or.inl (Or.inr (Or.inl rfl)), rfl⟩, rfl⟩
        | _ + 2 => omega
      · match j with
        | 0 => exact .base _ ⟨_, ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl))), rfl⟩, rfl⟩
        | 1 => exact .base _ ⟨_, ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))), rfl⟩, rfl⟩
        | _ + 2 => omega
      · match i with
        | 0 => exact .base _ ⟨_, ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩, funext fun q => by simp [pull, emb, multiply, Matrix.dot, addM_cancel_left']⟩
        | _ + 1 => omega
      · match i with
        | 0 => exact .base _ ⟨_, ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩, funext fun q => by simp [pull, emb, multiply, Matrix.dot, addM_cancel_left']⟩
        | _ + 1 => omega
    · refine .base _ ⟨_, ⟨_, Or.inr (Or.inl rfl), rfl⟩, funext fun q => ?_⟩
      simp [pull, emb, multiply, Matrix.dot, addM_cancel_left']
    · refine .base _ ⟨_, ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩, funext fun q => ?_⟩
      simp [pull, emb, multiply, Matrix.dot, addM_cancel_left']
  · have p1 : Program 7 Inp (MatrixLower.ports (fun z : Dom => multiply z.val.A z.val.B)) :=
      pull_single_prod (fun z : Dom => z.val.A) (fun z : Dom => z.val.B)
        (ports_image (fun _ h => Or.inl h))
        (ports_image (fun _ h => Or.inr (Or.inr (Or.inl h))))
    have p2 : Program 6 Inp (MatrixLower.ports (fun z : Dom => multiply (addM z.val.A z.val.Δ) z.val.C)) :=
      prod_c0_upper_6 (fun z : Dom => addM z.val.A z.val.Δ) (fun z : Dom => z.val.C) (fun z => z.property)
        (ports_image (F := fullPairInputs trPlane) (G := fun z => addM z.A z.Δ) (fun _ h => Or.inr (Or.inl h)))
        (ports_image (F := fullPairInputs trPlane) (G := fun z => z.C) (fun _ h => Or.inr (Or.inr (Or.inr h))))
    apply decode (CopyUpper.join p1 p2)
    rintro _ ⟨f, (hAB | hAC), rfl⟩
    · rcases hAB with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inl (Or.inl rfl))
      · exact .base _ (Or.inl (Or.inr (Or.inl rfl)))
      · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
    · rcases hAC with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inr (Or.inl rfl))
      · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- **Pure-Algebra Orbit-1 `(rk 0, rk 1)` Output Hyperplane Lower Bound (`≥ 13`) on `O09`:**
    Computing the 7 outputs of `(AB, A'C)` on `trPlane` obtained by dropping `(A'C)_{00}`
    (leaving all 4 entries of `AB` plus `(A'C)_{01}, (A'C)_{10}, (A'C)_{11}`) requires at least
    `13` unrestricted AND gates: eliminate private `(C.a, C.c)` via `(A'C)_{10}` (`-2`),
    leaving `SharedTraceHybridDom 2 1` (`11`). -/
theorem o09_ab_ac_orbit1_hyperplane_lower_13 {k : Nat}
    (p : Program k (fullPairInputs trPlane)
      (fun f : Signal (FullPairDom trPlane) =>
        MatrixLower.ports (fun z => multiply z.A z.B) f ∨
        f = (fun z => (multiply (addM z.A z.Δ) z.C).b) ∨
        f = (fun z => (multiply (addM z.A z.Δ) z.C).c) ∨
        f = (fun z => (multiply (addM z.A z.Δ) z.C).d))) :
    13 ≤ k := by
  let U := SharedTraceHybridDom 2 1
  let emb : U × PrivateVariables.Bits 2 → FullPairDom trPlane := fun ⟨u, ⟨e', g', ()⟩⟩ =>
    let A' : M := ⟨u.a ⟨0, by omega⟩, u.b ⟨0, by omega⟩, u.c' ⟨0, by omega⟩,
                   xor (u.a ⟨0, by omega⟩) (xor u.A0.a u.A0.d)⟩
    { A := u.A0,
      Δ := addM u.A0 A',
      inL := by
        change xor u.A0.a (u.a ⟨0, by omega⟩) =
          xor u.A0.d (xor (u.a ⟨0, by omega⟩) (xor u.A0.a u.A0.d))
        cases u.A0.a <;> cases u.A0.d <;> cases u.a ⟨0, by omega⟩ <;> rfl,
      B := ⟨u.Y0 ⟨0, by omega⟩, u.Y0 ⟨1, by omega⟩, u.Y1 ⟨0, by omega⟩, u.Y1 ⟨1, by omega⟩⟩,
      C := ⟨e', u.x0 ⟨0, by omega⟩, g', u.x1 ⟨0, by omega⟩⟩ }
  have hAp : ∀ q : U × PrivateVariables.Bits 2,
      addM (emb q).A (emb q).Δ =
        ⟨q.1.a ⟨0, by omega⟩, q.1.b ⟨0, by omega⟩, q.1.c' ⟨0, by omega⟩,
         xor (q.1.a ⟨0, by omega⟩) (xor q.1.A0.a q.1.A0.d)⟩ := fun ⟨u, ⟨e', g', ()⟩⟩ =>
    addM_cancel_left' u.A0 _
  have hp := programPull p emb (C := PrivateVariables.Mixed 2 (sharedTraceHybridInputs 2 1)) (by
    rintro f (hA | hA' | hB | hC)
    · rcases hA with rfl | rfl | rfl | rfl
      · exact .base _ ⟨fun u => u.A0.a, PrivateVariables.zero 2, .signal (Or.inl (Or.inl rfl)),
          funext fun ⟨u, ⟨e', g', ()⟩⟩ => by simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      · exact .base _ ⟨fun u => u.A0.b, PrivateVariables.zero 2, .signal (Or.inl (Or.inr (Or.inl rfl))),
          funext fun ⟨u, ⟨e', g', ()⟩⟩ => by simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      · exact .base _ ⟨fun u => u.A0.c, PrivateVariables.zero 2, .signal (Or.inl (Or.inr (Or.inr (Or.inl rfl)))),
          funext fun ⟨u, ⟨e', g', ()⟩⟩ => by simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      · exact .base _ ⟨fun u => u.A0.d, PrivateVariables.zero 2, .signal (Or.inl (Or.inr (Or.inr (Or.inr rfl)))),
          funext fun ⟨u, ⟨e', g', ()⟩⟩ => by simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
    · rcases hA' with rfl | rfl | rfl | rfl
      · exact .base _ ⟨fun u => u.a ⟨0, by omega⟩, PrivateVariables.zero 2,
          .signal (Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inl rfl⟩)),
          funext fun q => by simp [pull, hAp, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      · exact .base _ ⟨fun u => u.b ⟨0, by omega⟩, PrivateVariables.zero 2,
          .signal (Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inr (Or.inl rfl)⟩)),
          funext fun q => by simp [pull, hAp, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      · exact .base _ ⟨fun u => u.c' ⟨0, by omega⟩, PrivateVariables.zero 2,
          .signal (Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inr (Or.inr (Or.inl rfl))⟩)),
          funext fun q => by simp [pull, hAp, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      · exact .base _ ⟨fun u => xor (u.a ⟨0, by omega⟩) (xor u.A0.a u.A0.d), PrivateVariables.zero 2,
          .add (.signal (Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inl rfl⟩)))
               (.add (.signal (Or.inl (Or.inl rfl))) (.signal (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))),
          funext fun q => by simp [pull, hAp, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
    · rcases hB with rfl | rfl | rfl | rfl
      · exact .base _ ⟨fun u => u.Y0 ⟨0, by omega⟩, PrivateVariables.zero 2,
          .signal (Or.inr (Or.inl ⟨⟨0, by omega⟩, Or.inl rfl⟩)),
          funext fun ⟨u, ⟨e', g', ()⟩⟩ => by simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      · exact .base _ ⟨fun u => u.Y0 ⟨1, by omega⟩, PrivateVariables.zero 2,
          .signal (Or.inr (Or.inl ⟨⟨1, by omega⟩, Or.inl rfl⟩)),
          funext fun ⟨u, ⟨e', g', ()⟩⟩ => by simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      · exact .base _ ⟨fun u => u.Y1 ⟨0, by omega⟩, PrivateVariables.zero 2,
          .signal (Or.inr (Or.inl ⟨⟨0, by omega⟩, Or.inr rfl⟩)),
          funext fun ⟨u, ⟨e', g', ()⟩⟩ => by simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      · exact .base _ ⟨fun u => u.Y1 ⟨1, by omega⟩, PrivateVariables.zero 2,
          .signal (Or.inr (Or.inl ⟨⟨1, by omega⟩, Or.inr rfl⟩)),
          funext fun ⟨u, ⟨e', g', ()⟩⟩ => by simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
    · rcases hC with rfl | rfl | rfl | rfl
      · exact .base _ ⟨fun _ => false, (true, false, ()), .const false,
          funext fun ⟨u, ⟨e', g', ()⟩⟩ => by simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot]⟩
      · exact .base _ ⟨fun u => u.x0 ⟨0, by omega⟩, PrivateVariables.zero 2,
          .signal (Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)),
          funext fun ⟨u, ⟨e', g', ()⟩⟩ => by simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      · exact .base _ ⟨fun _ => false, (false, true, ()), .const false,
          funext fun ⟨u, ⟨e', g', ()⟩⟩ => by simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot]⟩
      · exact .base _ ⟨fun u => u.x1 ⟨0, by omega⟩, PrivateVariables.zero 2,
          .signal (Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)),
          funext fun ⟨u, ⟨e', g', ()⟩⟩ => by simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩)
  let cVec : U → PrivateVariables.Bits 2 := fun u =>
    (u.c' ⟨0, by omega⟩, xor (u.a ⟨0, by omega⟩) (xor u.A0.a u.A0.d), ())
  have hsurj : ∀ t : PrivateVariables.Bits 2, ∃ u : U, cVec u = t := fun ⟨t0, t1, ()⟩ =>
    ⟨{ A0 := Matrix.zero, Y0 := fun _ => false, Y1 := fun _ => false,
       a := fun _ => t1, b := fun _ => false, c' := fun _ => t0,
       x0 := fun _ => false, x1 := fun _ => false }, by simp [cVec, Matrix.zero]⟩
  have hmem : image emb
      (fun f : Signal (FullPairDom trPlane) =>
        MatrixLower.ports (fun z => multiply z.A z.B) f ∨
        f = (fun z => (multiply (addM z.A z.Δ) z.C).b) ∨
        f = (fun z => (multiply (addM z.A z.Δ) z.C).c) ∨
        f = (fun z => (multiply (addM z.A z.Δ) z.C).d))
      (fun q => PrivateVariables.target 2 (fun _ => false) cVec q.1 q.2) := by
    refine ⟨fun z => (multiply (addM z.A z.Δ) z.C).c, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    funext ⟨u, ⟨e', g', ()⟩⟩
    simp [pull, emb, multiply, Matrix.dot, cVec, PrivateVariables.target, PrivateVariables.dot, addM_cancel_left']
  obtain ⟨r, sec, hr, pr⟩ := eliminate_section_family k 2 (sharedTraceHybridInputs 2 1)
    (fun _ => false) cVec hsurj _ hmem hp
  have h11 : 11 ≤ r := by
    apply shared_trace_2x2_and_vec_exact.1
    apply decode pr
    rintro f (⟨⟨j, hj⟩, rfl | rfl⟩ | ⟨⟨i, hi⟩, rfl | rfl⟩)
    · match j with
      | 0 => exact .base _ ⟨_, ⟨_, Or.inl (Or.inl rfl), rfl⟩, rfl⟩
      | 1 => exact .base _ ⟨_, ⟨_, Or.inl (Or.inr (Or.inl rfl)), rfl⟩, rfl⟩
      | _ + 2 => omega
    · match j with
      | 0 => exact .base _ ⟨_, ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl))), rfl⟩, rfl⟩
      | 1 => exact .base _ ⟨_, ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))), rfl⟩, rfl⟩
      | _ + 2 => omega
    · match i with
      | 0 => exact .base _ ⟨_, ⟨_, Or.inr (Or.inl rfl), rfl⟩,
          funext fun u => by simp [pull, PrivateVariables.liftSection, emb, multiply, Matrix.dot, addM_cancel_left']⟩
      | _ + 1 => omega
    · match i with
      | 0 => exact .base _ ⟨_, ⟨_, Or.inr (Or.inr (Or.inr rfl)), rfl⟩,
          funext fun u => by simp [pull, PrivateVariables.liftSection, emb, multiply, Matrix.dot, addM_cancel_left']⟩
      | _ + 1 => omega
  omega

/-- **Exact `MC = 13` on the Orbit-1 `(rk 0, rk 1)` Output Hyperplane of `O09 (AB, A'C)`:**
    Dropping `(A'C)_{00}` has exact unrestricted multiplicative complexity `13` (`7 + 6` upper bound
    matching `o09_ab_ac_orbit1_hyperplane_lower_13`). -/
theorem o09_ab_ac_orbit1_hyperplane_exact_13 :
    let T : Family (FullPairDom trPlane) := fun f =>
      MatrixLower.ports (fun z => multiply z.A z.B) f ∨
      f = (fun z => (multiply (addM z.A z.Δ) z.C).b) ∨
      f = (fun z => (multiply (addM z.A z.Δ) z.C).c) ∨
      f = (fun z => (multiply (addM z.A z.Δ) z.C).d)
    (∀ {k : Nat}, Program k (fullPairInputs trPlane) T → 13 ≤ k) ∧
    Program 13 (fullPairInputs trPlane) T := by
  refine ⟨fun p => o09_ab_ac_orbit1_hyperplane_lower_13 p, ?_⟩
  have p1 : Program 7 (fullPairInputs trPlane) (MatrixLower.ports (fun z : FullPairDom trPlane => multiply z.A z.B)) :=
    pull_single_prod (fun z : FullPairDom trPlane => z.A) (fun z : FullPairDom trPlane => z.B)
      (fun _ h => .base _ (Or.inl h)) (fun _ h => .base _ (Or.inr (Or.inr (Or.inl h))))
  have ha' : Aff (fullPairInputs trPlane) (fun z : FullPairDom trPlane => (addM z.A z.Δ).a) := .base _ (Or.inr (Or.inl (Or.inl rfl)))
  have hb' : Aff (fullPairInputs trPlane) (fun z : FullPairDom trPlane => (addM z.A z.Δ).b) := .base _ (Or.inr (Or.inl (Or.inr (Or.inl rfl))))
  have hc' : Aff (fullPairInputs trPlane) (fun z : FullPairDom trPlane => (addM z.A z.Δ).c) := .base _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
  have hd' : Aff (fullPairInputs trPlane) (fun z : FullPairDom trPlane => (addM z.A z.Δ).d) := .base _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
  have he' : Aff (fullPairInputs trPlane) (fun z : FullPairDom trPlane => z.C.a) := .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hf' : Aff (fullPairInputs trPlane) (fun z : FullPairDom trPlane => z.C.b) := .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hg' : Aff (fullPairInputs trPlane) (fun z : FullPairDom trPlane => z.C.c) := .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hh' : Aff (fullPairInputs trPlane) (fun z : FullPairDom trPlane => z.C.d) := .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have p2 : Program 6 (fullPairInputs trPlane)
      (fun f : Signal (FullPairDom trPlane) =>
        f = (fun z => (multiply (addM z.A z.Δ) z.C).b) ∨
        f = (fun z => (multiply (addM z.A z.Δ) z.C).c) ∨
        f = (fun z => (multiply (addM z.A z.Δ) z.C).d)) := by
    refine .gate ha' hf'
      (.gate (weaken hb') (weaken hh')
        (.gate (weaken (weaken hc')) (weaken (weaken he'))
          (.gate (weaken (weaken (weaken hd'))) (weaken (weaken (weaken hg')))
            (.gate (weaken (weaken (weaken (weaken hc')))) (weaken (weaken (weaken (weaken hf'))))
              (.gate (weaken (weaken (weaken (weaken (weaken hd'))))) (weaken (weaken (weaken (weaken (weaken hh')))))
                (.done ?_))))))
    rintro f (rfl | rfl | rfl)
    · exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))))
                 (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
    · exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
                 (.base _ (Or.inl (Or.inl (Or.inr rfl))))
    · exact .add (.base _ (Or.inl (Or.inr rfl))) (.base _ (Or.inr rfl))
  exact CopyUpper.join p1 p2

/-- Domain for `(AB, A'C)` restricted to `tr(A) = tr(A') = 0`. -/
structure Tr0PairDom where
  A : M
  A' : M
  htA : Matrix.trace A = false
  htA' : Matrix.trace A' = false
  B : M
  C : M

def tr0PairInputs : Family Tr0PairDom := fun f =>
  MatrixLower.ports (fun z => z.A) f ∨ MatrixLower.ports (fun z => z.A') f ∨
  MatrixLower.ports (fun z => z.B) f ∨ MatrixLower.ports (fun z => z.C) f

def tr0PairOutputs : Family Tr0PairDom := fun f =>
  MatrixLower.ports (fun z => multiply z.A z.B) f ∨
  MatrixLower.ports (fun z => multiply z.A' z.C) f

/-- Unified Strassen `6`-gate circuit given `p₁ = tr(A) && tr(R)` already in `Aff B`.
    Specializes immediately to `tr(A) = 0` (`p₁ = 0`), `tr(A) = 1` (`p₁ = tr(R)`), and
    shared `tr(A) = tr(A'), tr(B) = tr(C)` (`p₁ = p'₁` computed once). -/
private theorem strassen_with_p1_upper_6 {X : Type} {B : Family X} (A R : X → M)
    (hp1 : Aff B (fun z => Matrix.trace (A z) && Matrix.trace (R z)))
    (hA : ∀ f, MatrixLower.ports A f → Aff B f)
    (hR : ∀ f, MatrixLower.ports R f → Aff B f) :
    Program 6 B (MatrixLower.ports (fun z => multiply (A z) (R z))) := by
  have ha := hA _ (Or.inl rfl); have hb := hA _ (Or.inr (Or.inl rfl))
  have hc := hA _ (Or.inr (Or.inr (Or.inl rfl))); have hd := hA _ (Or.inr (Or.inr (Or.inr rfl)))
  have he := hR _ (Or.inl rfl); have hf := hR _ (Or.inr (Or.inl rfl))
  have hg := hR _ (Or.inr (Or.inr (Or.inl rfl))); have hh := hR _ (Or.inr (Or.inr (Or.inr rfl)))
  refine .gate (.add hc hd) he
    (.gate (weaken ha) (weaken (.add hf hh))
      (.gate (weaken (weaken hd)) (weaken (weaken (.add hg he)))
        (.gate (weaken (weaken (weaken (.add ha hb)))) (weaken (weaken (weaken hh)))
          (.gate (weaken (weaken (weaken (weaken (.add hc ha))))) (weaken (weaken (weaken (weaken (.add he hf)))))
            (.gate (weaken (weaken (weaken (weaken (weaken (.add hb hd)))))) (weaken (weaken (weaken (weaken (weaken (.add hg hh))))))
              (.done ?_))))))
  have hcheck : ∀ a b c d e f g h : Bool,
      let p1 := xor a d && xor e h
      let p2 := xor c d && e
      let p3 := a && xor f h
      let p4 := d && xor g e
      let p5 := xor a b && h
      let p6 := xor c a && xor e f
      let p7 := xor b d && xor g h
      xor (xor p1 p4) (xor p5 p7) = xor (a && e) (b && g) ∧
      xor p3 p5 = xor (a && f) (b && h) ∧
      xor p2 p4 = xor (c && e) (d && g) ∧
      xor (xor p1 p2) (xor p3 p6) = xor (c && f) (d && h) := by decide
  rintro f (rfl | rfl | rfl | rfl)
  · have heq : (fun z => (multiply (A z) (R z)).a) =
        plus (plus (fun z => Matrix.trace (A z) && Matrix.trace (R z))
                   (mul (fun z => (A z).d) (plus (fun z => (R z).c) (fun z => (R z).a))))
             (plus (mul (plus (fun z => (A z).a) (fun z => (A z).b)) (fun z => (R z).d))
                   (mul (plus (fun z => (A z).b) (fun z => (A z).d)) (plus (fun z => (R z).c) (fun z => (R z).d)))) :=
      funext fun z => by
        simp only [multiply, Matrix.dot, Matrix.trace, plus, mul]
        exact (hcheck (A z).a (A z).b (A z).c (A z).d (R z).a (R z).b (R z).c (R z).d).1.symm
    rw [heq]
    exact .add (.add (weaken (weaken (weaken (weaken (weaken (weaken hp1))))))
                     (.base _ (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
               (.add (.base _ (Or.inl (Or.inl (Or.inr rfl)))) (.base _ (Or.inr rfl)))
  · have heq : (fun z => (multiply (A z) (R z)).b) =
        plus (mul (fun z => (A z).a) (plus (fun z => (R z).b) (fun z => (R z).d)))
             (mul (plus (fun z => (A z).a) (fun z => (A z).b)) (fun z => (R z).d)) :=
      funext fun z => by
        simp only [multiply, Matrix.dot, plus, mul]
        exact (hcheck (A z).a (A z).b (A z).c (A z).d (R z).a (R z).b (R z).c (R z).d).2.1.symm
    rw [heq]
    exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
               (.base _ (Or.inl (Or.inl (Or.inr rfl))))
  · have heq : (fun z => (multiply (A z) (R z)).c) =
        plus (mul (plus (fun z => (A z).c) (fun z => (A z).d)) (fun z => (R z).a))
             (mul (fun z => (A z).d) (plus (fun z => (R z).c) (fun z => (R z).a))) :=
      funext fun z => by
        simp only [multiply, Matrix.dot, plus, mul]
        exact (hcheck (A z).a (A z).b (A z).c (A z).d (R z).a (R z).b (R z).c (R z).d).2.2.1.symm
    rw [heq]
    exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))))
               (.base _ (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
  · have heq : (fun z => (multiply (A z) (R z)).d) =
        plus (plus (fun z => Matrix.trace (A z) && Matrix.trace (R z))
                   (mul (plus (fun z => (A z).c) (fun z => (A z).d)) (fun z => (R z).a)))
             (plus (mul (fun z => (A z).a) (plus (fun z => (R z).b) (fun z => (R z).d)))
                   (mul (plus (fun z => (A z).c) (fun z => (A z).a)) (plus (fun z => (R z).a) (fun z => (R z).b)))) :=
      funext fun z => by
        simp only [multiply, Matrix.dot, Matrix.trace, plus, mul]
        exact (hcheck (A z).a (A z).b (A z).c (A z).d (R z).a (R z).b (R z).c (R z).d).2.2.2.symm
    rw [heq]
    exact .add (.add (weaken (weaken (weaken (weaken (weaken (weaken hp1))))))
                     (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))))
               (.add (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
                     (.base _ (Or.inl (Or.inr rfl))))

private theorem trPlane_same_trace (z : FullPairDom trPlane) :
    Matrix.trace (addM z.A z.Δ) = Matrix.trace z.A := by
  have h := z.inL
  unfold trPlane at h
  simp only [Matrix.trace, addM]
  cases h1 : z.A.a <;> cases h2 : z.A.d <;> cases h3 : z.Δ.a <;> cases h4 : z.Δ.d <;> simp_all

/-- **Explicit `12`-Gate Collapse Witness on `O09 (AB, A'C)` at `tr(A) = tr(A') = 0`:**
    When the shared trace is restricted to `0`, Strassen's `p₁ = (a ⊕ d)(e ⊕ h)` vanishes
    identically on both blocks, collapsing `(AB, A'C)` to `6 + 6 = 12` AND gates. -/
theorem o09_ab_ac_tr0_upper_12 :
    Program 12 tr0PairInputs tr0PairOutputs :=
  CopyUpper.join
    (strassen_with_p1_upper_6 (B := tr0PairInputs) (fun z : Tr0PairDom => z.A) (fun z : Tr0PairDom => z.B)
      (by rw [show (fun z : Tr0PairDom => Matrix.trace z.A && Matrix.trace z.B) = fun _ => false from
            funext fun z => by simp [z.htA]]; exact .konst false)
      (fun _ h => .base _ (Or.inl h)) (fun _ h => .base _ (Or.inr (Or.inr (Or.inl h)))))
    (strassen_with_p1_upper_6 (B := tr0PairInputs) (fun z : Tr0PairDom => z.A') (fun z : Tr0PairDom => z.C)
      (by rw [show (fun z : Tr0PairDom => Matrix.trace z.A' && Matrix.trace z.C) = fun _ => false from
            funext fun z => by simp [z.htA']]; exact .konst false)
      (fun _ h => .base _ (Or.inr (Or.inl h))) (fun _ h => .base _ (Or.inr (Or.inr (Or.inr h)))))

/-- **Direct Subtype `12`-Gate Collapse on `FullPairDom trPlane` at `tr(A) = 0` (and hence `tr(A') = 0`):** -/
theorem o09_ab_ac_tr0_subtype_upper_12 :
    let Dom := { z : FullPairDom trPlane // Matrix.trace z.A = false }
    Program 12 (image (Subtype.val : Dom → FullPairDom trPlane) (fullPairInputs trPlane))
               (image (Subtype.val : Dom → FullPairDom trPlane) (fullPairOutputs trPlane)) := by
  let Dom := { z : FullPairDom trPlane // Matrix.trace z.A = false }
  let Inp := image (Subtype.val : Dom → FullPairDom trPlane) (fullPairInputs trPlane)
  have p1 := strassen_with_p1_upper_6 (B := Inp) (fun z : Dom => z.val.A) (fun z : Dom => z.val.B)
    (by rw [show (fun z : Dom => Matrix.trace z.val.A && Matrix.trace z.val.B) = fun _ => false from
          funext fun z => by simp [z.property]]; exact .konst false)
    (ports_image (fun _ h => Or.inl h))
    (ports_image (fun _ h => Or.inr (Or.inr (Or.inl h))))
  have p2 := strassen_with_p1_upper_6 (B := Inp) (fun z : Dom => addM z.val.A z.val.Δ) (fun z : Dom => z.val.C)
    (by rw [show (fun z : Dom => Matrix.trace (addM z.val.A z.val.Δ) && Matrix.trace z.val.C) = fun _ => false from
          funext fun z => by simp [trPlane_same_trace z.val, z.property]]; exact .konst false)
    (ports_image (F := fullPairInputs trPlane) (G := fun z => addM z.A z.Δ) (fun _ h => Or.inr (Or.inl h)))
    (ports_image (F := fullPairInputs trPlane) (G := fun z => z.C) (fun _ h => Or.inr (Or.inr (Or.inr h))))
  apply decode (CopyUpper.join p1 p2)
  rintro _ ⟨f, (hAB | hAC), rfl⟩
  · rcases hAB with rfl | rfl | rfl | rfl
    · exact .base _ (Or.inl (Or.inl rfl))
    · exact .base _ (Or.inl (Or.inr (Or.inl rfl)))
    · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
    · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
  · rcases hAC with rfl | rfl | rfl | rfl
    · exact .base _ (Or.inr (Or.inl rfl))
    · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- **Direct Subtype `12`-Gate Collapse on `FullPairDom trPlane` at `tr(A) = 1` (and hence `tr(A') = 1`):**
    When `tr(A) = tr(A') = 1`, Strassen's `p₁ = e ⊕ h` and `p'₁ = e' ⊕ h'` are linear,
    so BOTH trace fibers (`t = 0` AND `t = 1`) collapse `(AB, A'C)` to `6 + 6 = 12` AND gates! -/
theorem o09_ab_ac_tr1_subtype_upper_12 :
    let Dom := { z : FullPairDom trPlane // Matrix.trace z.A = true }
    Program 12 (image (Subtype.val : Dom → FullPairDom trPlane) (fullPairInputs trPlane))
               (image (Subtype.val : Dom → FullPairDom trPlane) (fullPairOutputs trPlane)) := by
  let Dom := { z : FullPairDom trPlane // Matrix.trace z.A = true }
  let Inp := image (Subtype.val : Dom → FullPairDom trPlane) (fullPairInputs trPlane)
  have hp1B : Aff Inp (fun z : Dom => Matrix.trace z.val.A && Matrix.trace z.val.B) := by
    rw [show (fun z : Dom => Matrix.trace z.val.A && Matrix.trace z.val.B) =
          plus (fun z => z.val.B.a) (fun z => z.val.B.d) from
        funext fun z => by rw [z.property]; rfl]
    exact .add (.base _ ⟨_, Or.inr (Or.inr (Or.inl (Or.inl rfl))), rfl⟩)
               (.base _ ⟨_, Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl))))), rfl⟩)
  have hp1C : Aff Inp (fun z : Dom => Matrix.trace (addM z.val.A z.val.Δ) && Matrix.trace z.val.C) := by
    rw [show (fun z : Dom => Matrix.trace (addM z.val.A z.val.Δ) && Matrix.trace z.val.C) =
          plus (fun z => z.val.C.a) (fun z => z.val.C.d) from
        funext fun z => by rw [trPlane_same_trace z.val, z.property]; rfl]
    exact .add (.base _ ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩)
               (.base _ ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), rfl⟩)
  have p1 := strassen_with_p1_upper_6 (B := Inp) (fun z : Dom => z.val.A) (fun z : Dom => z.val.B) hp1B
    (ports_image (F := fullPairInputs trPlane) (G := fun z => z.A) (fun _ h => Or.inl h))
    (ports_image (F := fullPairInputs trPlane) (G := fun z => z.B) (fun _ h => Or.inr (Or.inr (Or.inl h))))
  have p2 := strassen_with_p1_upper_6 (B := Inp) (fun z : Dom => addM z.val.A z.val.Δ) (fun z : Dom => z.val.C) hp1C
    (ports_image (F := fullPairInputs trPlane) (G := fun z => addM z.A z.Δ) (fun _ h => Or.inr (Or.inl h)))
    (ports_image (F := fullPairInputs trPlane) (G := fun z => z.C) (fun _ h => Or.inr (Or.inr (Or.inr h))))
  apply decode (CopyUpper.join p1 p2)
  rintro _ ⟨f, (hAB | hAC), rfl⟩
  · rcases hAB with rfl | rfl | rfl | rfl
    · exact .base _ (Or.inl (Or.inl rfl))
    · exact .base _ (Or.inl (Or.inr (Or.inl rfl)))
    · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
    · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
  · rcases hAC with rfl | rfl | rfl | rfl
    · exact .base _ (Or.inr (Or.inl rfl))
    · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- **Direct Subtype `13`-Gate Shared-`p₁` Circuit on `FullPairDom trPlane` when `tr(B) = tr(C)`:**
    Computing the single shared gate `p₁ = tr(A) && tr(B) = tr(A') && tr(C)` once saves 1 gate
    across `(AB, A'C)` (`1 + 6 + 6 = 13` AND gates). -/
theorem o09_ab_ac_shared_trBC_upper_13 :
    let Dom := { z : FullPairDom trPlane // Matrix.trace z.B = Matrix.trace z.C }
    Program 13 (image (Subtype.val : Dom → FullPairDom trPlane) (fullPairInputs trPlane))
               (image (Subtype.val : Dom → FullPairDom trPlane) (fullPairOutputs trPlane)) := by
  let Dom := { z : FullPairDom trPlane // Matrix.trace z.B = Matrix.trace z.C }
  let Inp := image (Subtype.val : Dom → FullPairDom trPlane) (fullPairInputs trPlane)
  have htrA : Aff Inp (fun z : Dom => Matrix.trace z.val.A) :=
    .add (.base _ ⟨_, Or.inl (Or.inl rfl), rfl⟩)
         (.base _ ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))), rfl⟩)
  have htrB : Aff Inp (fun z : Dom => Matrix.trace z.val.B) :=
    .add (.base _ ⟨_, Or.inr (Or.inr (Or.inl (Or.inl rfl))), rfl⟩)
         (.base _ ⟨_, Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl))))), rfl⟩)
  refine .gate htrA htrB ?_
  let Inp1 := addWire Inp (mul (fun z : Dom => Matrix.trace z.val.A) (fun z : Dom => Matrix.trace z.val.B))
  have p1 := strassen_with_p1_upper_6 (B := Inp1) (fun z : Dom => z.val.A) (fun z : Dom => z.val.B)
    (.base _ (Or.inr rfl))
    (fun f hf => weaken (ports_image (F := fullPairInputs trPlane) (G := fun z => z.A) (fun _ h => Or.inl h) f hf))
    (fun f hf => weaken (ports_image (F := fullPairInputs trPlane) (G := fun z => z.B) (fun _ h => Or.inr (Or.inr (Or.inl h))) f hf))
  have p2 := strassen_with_p1_upper_6 (B := Inp1) (fun z : Dom => addM z.val.A z.val.Δ) (fun z : Dom => z.val.C)
    (by rw [show (fun z : Dom => Matrix.trace (addM z.val.A z.val.Δ) && Matrix.trace z.val.C) =
              mul (fun z : Dom => Matrix.trace z.val.A) (fun z : Dom => Matrix.trace z.val.B) from
            funext fun z => by simp [trPlane_same_trace z.val, z.property, mul]]
        exact .base _ (Or.inr rfl))
    (fun f hf => weaken (ports_image (F := fullPairInputs trPlane) (G := fun z => addM z.A z.Δ) (fun _ h => Or.inr (Or.inl h)) f hf))
    (fun f hf => weaken (ports_image (F := fullPairInputs trPlane) (G := fun z => z.C) (fun _ h => Or.inr (Or.inr (Or.inr h))) f hf))
  apply decode (CopyUpper.join p1 p2)
  rintro _ ⟨f, (hAB | hAC), rfl⟩
  · rcases hAB with rfl | rfl | rfl | rfl
    · exact .base _ (Or.inl (Or.inl rfl))
    · exact .base _ (Or.inl (Or.inr (Or.inl rfl)))
    · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
    · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
  · rcases hAC with rfl | rfl | rfl | rfl
    · exact .base _ (Or.inr (Or.inl rfl))
    · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-! ### Part 2: `O05` & `O07` Oracle-Batch Bounds, `s = 3` Hyperplane Obstruction, & `3s` Collapses -/

/-- `O05` batch inputs augmented with an arbitrary Boolean oracle of the two shared invariants `(c, t)`. -/
def o05OracleInputs (s : Nat) : Family (O05VecDom s) := fun f =>
  o05VecInputs s f ∨ ∃ φ : Bool → Bool → Bool, f = fun z => φ z.c z.t

/-- `O07` batch inputs augmented with an arbitrary Boolean oracle of the two shared invariants `(u, v)`. -/
def o07OracleInputs (s : Nat) : Family (O07VecDom s) := fun f =>
  o07VecInputs s f ∨ ∃ φ : Bool → Bool → Bool, f = fun z => φ z.u z.v

private theorem bool2_poly (φ : Bool → Bool → Bool) (x y : Bool) :
    let c00 := φ false false
    let c10 := xor c00 (φ true false)
    let c01 := xor c00 (φ false true)
    let c11 := xor (xor c00 (φ true false)) (xor (φ false true) (φ true true))
    φ x y = xor c00 (xor (c10 && x) (xor (c01 && y) (c11 && (x && y)))) := by
  generalize h00 : φ false false = b00
  generalize h10 : φ true false = b10
  generalize h01 : φ false true = b01
  generalize h11 : φ true true = b11
  cases x <;> cases y
  · rw [h00]; cases b00 <;> cases b10 <;> cases b01 <;> cases b11 <;> rfl
  · rw [h01]; cases b00 <;> cases b10 <;> cases b01 <;> cases b11 <;> rfl
  · rw [h10]; cases b00 <;> cases b10 <;> cases b01 <;> cases b11 <;> rfl
  · rw [h11]; cases b00 <;> cases b10 <;> cases b01 <;> cases b11 <;> rfl

private theorem aff_bool2_oracle {X : Type} {B : Family X} {x y : Signal X}
    (hx : Aff B x) (hy : Aff B y) (φ : Bool → Bool → Bool) :
    Aff (addWire B (mul x y)) (fun z => φ (x z) (y z)) := by
  let c00 := φ false false
  let c10 := xor c00 (φ true false)
  let c01 := xor c00 (φ false true)
  let c11 := xor (xor c00 (φ true false)) (xor (φ false true) (φ true true))
  have heq : (fun z => φ (x z) (y z)) =
      plus (fun _ => c00)
        (plus (fun z => c10 && x z)
          (plus (fun z => c01 && y z) (fun z => c11 && mul x y z))) :=
    funext fun z => bool2_poly φ (x z) (y z)
  rw [heq]
  exact .add (.konst c00)
    (.add (aff_scale_sig' c10 (weaken hx))
      (.add (aff_scale_sig' c01 (weaken hy))
            (aff_scale_sig' c11 (.base _ (Or.inr rfl)))))

/-- Base case at `s = 1`: `MC(O05, s = 1 | oracle(c, t)) ≥ 4`, bridged directly to
    `SingleColOracleLower.o05_single_col_lower`. -/
theorem o05_s1_oracle_lower_4 {k : Nat}
    (p : Program k (o05OracleInputs 1) (o05VecOutputs 1)) : 4 ≤ k := by
  let emb : PolarOracleEngine.Vec 6 → O05VecDom 1 := fun z =>
    { c := z ⟨2, by omega⟩,
      t := xor (z ⟨0, by omega⟩) (z ⟨3, by omega⟩),
      a := fun _ => z ⟨0, by omega⟩,
      b := fun _ => z ⟨1, by omega⟩,
      x0 := fun _ => z ⟨4, by omega⟩,
      x1 := fun _ => z ⟨5, by omega⟩ }
  have hp := programPull p emb (C := PolarOracleEngine.oracleInputs 6 [4, 9]) (by
    rintro f ((rfl | rfl | ⟨_, rfl | rfl | rfl | rfl⟩) | ⟨φ, rfl⟩)
    · exact .base _ (Or.inl ⟨⟨2, by omega⟩, rfl⟩)
    · exact .add (.base _ (Or.inl ⟨⟨0, by omega⟩, rfl⟩)) (.base _ (Or.inl ⟨⟨3, by omega⟩, rfl⟩))
    · exact .base _ (Or.inl ⟨⟨0, by omega⟩, rfl⟩)
    · exact .base _ (Or.inl ⟨⟨1, by omega⟩, rfl⟩)
    · exact .base _ (Or.inl ⟨⟨4, by omega⟩, rfl⟩)
    · exact .base _ (Or.inl ⟨⟨5, by omega⟩, rfl⟩)
    · refine .base _ (Or.inr fun x v hv => ?_)
      have h4 := hv 4 (.head _)
      have h9 := hv 9 (.tail _ (.head _))
      have hfin6 : List.finRange 6 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
                                      ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] := rfl
      simp only [PolarOracleEngine.dotVec, hfin6, List.foldr, SharedTraceColCheck.bit11,
                 SharedTraceColCheck.b0, SharedTraceColCheck.b1, SharedTraceColCheck.b2,
                 SharedTraceColCheck.b3, SharedTraceColCheck.b4, SharedTraceColCheck.b5] at h4 h9
      have hv2 : v ⟨2, by omega⟩ = false := by simpa using h4
      have hv03 : xor (v ⟨0, by omega⟩) (v ⟨3, by omega⟩) = false := by simpa using h9
      have hc : (emb (PolarOracleEngine.xorVec x v)).c = (emb x).c := by
        simp only [emb, PolarOracleEngine.xorVec, hv2, Bool.xor_false]
      have ht : (emb (PolarOracleEngine.xorVec x v)).t = (emb x).t := by
        simp only [emb, PolarOracleEngine.xorVec]
        cases hx0 : x ⟨0, by omega⟩ <;> cases hx3 : x ⟨3, by omega⟩ <;>
        cases hv0 : v ⟨0, by omega⟩ <;> cases hv3 : v ⟨3, by omega⟩ <;> simp_all
      simp [pull, hc, ht])
  apply SingleColOracleLower.o05_single_col_lower
  apply decode hp
  rintro _ ⟨m, hm, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · refine .base _ ⟨_, ⟨⟨0, by omega⟩, Or.inl rfl⟩, funext fun z => ?_⟩
    simp [pull, emb, PolarOracleEngine.comb4, SingleColOracleLower.ayF,
          SharedTraceColCheck.b0, SharedTraceColCheck.b1, SharedTraceColCheck.b2, SharedTraceColCheck.b3]
  · refine .base _ ⟨_, ⟨⟨0, by omega⟩, Or.inr rfl⟩, funext fun z => ?_⟩
    simp only [pull, emb, PolarOracleEngine.comb4, SingleColOracleLower.ayF,
          SharedTraceColCheck.b0, SharedTraceColCheck.b1, SharedTraceColCheck.b2, SharedTraceColCheck.b3]
    cases z ⟨0, by omega⟩ <;> cases z ⟨2, by omega⟩ <;> cases z ⟨3, by omega⟩ <;>
    cases z ⟨4, by omega⟩ <;> cases z ⟨5, by omega⟩ <;> rfl

/-- Base case at `s = 1`: `MC(O07, s = 1 | oracle(u, v)) ≥ 4`, bridged directly to
    `SingleColOracleLower.o07_single_col_lower`. -/
theorem o07_s1_oracle_lower_4 {k : Nat}
    (p : Program k (o07OracleInputs 1) (o07VecOutputs 1)) : 4 ≤ k := by
  let emb : PolarOracleEngine.Vec 6 → O07VecDom 1 := fun z =>
    { u := xor (z ⟨1, by omega⟩) (z ⟨2, by omega⟩),
      v := xor (xor (z ⟨0, by omega⟩) (z ⟨1, by omega⟩)) (z ⟨3, by omega⟩),
      a := fun _ => z ⟨0, by omega⟩,
      b := fun _ => z ⟨1, by omega⟩,
      x0 := fun _ => z ⟨4, by omega⟩,
      x1 := fun _ => z ⟨5, by omega⟩ }
  have hp := programPull p emb (C := PolarOracleEngine.oracleInputs 6 [6, 11]) (by
    rintro f ((rfl | rfl | ⟨_, rfl | rfl | rfl | rfl⟩) | ⟨φ, rfl⟩)
    · exact .add (.base _ (Or.inl ⟨⟨1, by omega⟩, rfl⟩)) (.base _ (Or.inl ⟨⟨2, by omega⟩, rfl⟩))
    · exact .add (.add (.base _ (Or.inl ⟨⟨0, by omega⟩, rfl⟩)) (.base _ (Or.inl ⟨⟨1, by omega⟩, rfl⟩)))
                 (.base _ (Or.inl ⟨⟨3, by omega⟩, rfl⟩))
    · exact .base _ (Or.inl ⟨⟨0, by omega⟩, rfl⟩)
    · exact .base _ (Or.inl ⟨⟨1, by omega⟩, rfl⟩)
    · exact .base _ (Or.inl ⟨⟨4, by omega⟩, rfl⟩)
    · exact .base _ (Or.inl ⟨⟨5, by omega⟩, rfl⟩)
    · refine .base _ (Or.inr fun x v hv => ?_)
      have h6 := hv 6 (.head _)
      have h11 := hv 11 (.tail _ (.head _))
      have hfin6 : List.finRange 6 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
                                      ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] := rfl
      simp only [PolarOracleEngine.dotVec, hfin6, List.foldr, SharedTraceColCheck.bit11,
                 SharedTraceColCheck.b0, SharedTraceColCheck.b1, SharedTraceColCheck.b2,
                 SharedTraceColCheck.b3, SharedTraceColCheck.b4, SharedTraceColCheck.b5] at h6 h11
      have hv12 : xor (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) = false := by simpa using h6
      have hv013 : xor (v ⟨0, by omega⟩) (xor (v ⟨1, by omega⟩) (v ⟨3, by omega⟩)) = false := by simpa using h11
      have hu : (emb (PolarOracleEngine.xorVec x v)).u = (emb x).u := by
        simp only [emb, PolarOracleEngine.xorVec]
        cases hx1 : x ⟨1, by omega⟩ <;> cases hx2 : x ⟨2, by omega⟩ <;>
        cases hv1 : v ⟨1, by omega⟩ <;> cases hv2 : v ⟨2, by omega⟩ <;> simp_all
      have hv' : (emb (PolarOracleEngine.xorVec x v)).v = (emb x).v := by
        simp only [emb, PolarOracleEngine.xorVec]
        cases hx0 : x ⟨0, by omega⟩ <;> cases hx1 : x ⟨1, by omega⟩ <;> cases hx3 : x ⟨3, by omega⟩ <;>
        cases hv0 : v ⟨0, by omega⟩ <;> cases hv1 : v ⟨1, by omega⟩ <;> cases hv3 : v ⟨3, by omega⟩ <;> simp_all
      simp [pull, hu, hv'])
  apply SingleColOracleLower.o07_single_col_lower
  apply decode hp
  rintro _ ⟨m, hm, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · refine .base _ ⟨_, ⟨⟨0, by omega⟩, Or.inl rfl⟩, funext fun z => ?_⟩
    simp [pull, emb, PolarOracleEngine.comb4, SingleColOracleLower.ayF,
          SharedTraceColCheck.b0, SharedTraceColCheck.b1, SharedTraceColCheck.b2, SharedTraceColCheck.b3]
  · refine .base _ ⟨_, ⟨⟨0, by omega⟩, Or.inr rfl⟩, funext fun z => ?_⟩
    simp only [pull, emb, PolarOracleEngine.comb4, SingleColOracleLower.ayF,
          SharedTraceColCheck.b0, SharedTraceColCheck.b1, SharedTraceColCheck.b2, SharedTraceColCheck.b3]
    cases z ⟨0, by omega⟩ <;> cases z ⟨1, by omega⟩ <;> cases z ⟨2, by omega⟩ <;>
    cases z ⟨3, by omega⟩ <;> cases z ⟨4, by omega⟩ <;> cases z ⟨5, by omega⟩ <;> rfl

/-- **All-`s` Oracle-Batch Lower Bound for `O05` (`≥ 3s + 1`, ALL `s ≥ 1`):**
    Even if an arbitrary Boolean oracle of the two shared invariants `(c, t)` is given for free,
    computing `s` matrix-vector products on `O05` requires at least `3s + 1` AND gates. -/
theorem o05_all_s_oracle_lower (s : Nat) (hs : 1 ≤ s) {k : Nat}
    (p : Program k (o05OracleInputs s) (o05VecOutputs s)) : 3 * s + 1 ≤ k := by
  by_cases hs1 : s = 1
  · subst hs1
    exact o05_s1_oracle_lower_4 p
  · have hs2 : 2 ≤ s := by omega
    have p' : Program (k + 1) (o05VecInputs s) (o05VecOutputs s) := by
      refine .gate (.base _ (Or.inl rfl)) (.base _ (Or.inr (Or.inl rfl))) ?_
      have hp := programPull p id (C := addWire (o05VecInputs s) (mul (fun z => z.c) (fun z => z.t))) (by
        rintro f (hf | ⟨φ, rfl⟩)
        · exact .base _ (Or.inl hf)
        · exact aff_bool2_oracle (.base _ (Or.inl rfl)) (.base _ (Or.inr (Or.inl rfl))) φ)
      exact decode hp (fun f hf => .base _ ⟨f, hf, rfl⟩)
    have h := o05_vec_batch_lower s hs2 p'
    omega

/-- **All-`s` Oracle-Batch Lower Bound for `O07` (`≥ 3s + 1`, ALL `s ≥ 1`):**
    Even if an arbitrary Boolean oracle of the two shared invariants `(u, v)` is given for free,
    computing `s` matrix-vector products on `O07` requires at least `3s + 1` AND gates. -/
theorem o07_all_s_oracle_lower (s : Nat) (hs : 1 ≤ s) {k : Nat}
    (p : Program k (o07OracleInputs s) (o07VecOutputs s)) : 3 * s + 1 ≤ k := by
  by_cases hs1 : s = 1
  · subst hs1
    exact o07_s1_oracle_lower_4 p
  · have hs2 : 2 ≤ s := by omega
    have p' : Program (k + 1) (o07VecInputs s) (o07VecOutputs s) := by
      refine .gate (.base _ (Or.inl rfl)) (.base _ (Or.inr (Or.inl rfl))) ?_
      have hp := programPull p id (C := addWire (o07VecInputs s) (mul (fun z => z.u) (fun z => z.v))) (by
        rintro f (hf | ⟨φ, rfl⟩)
        · exact .base _ (Or.inl hf)
        · exact aff_bool2_oracle (.base _ (Or.inl rfl)) (.base _ (Or.inr (Or.inl rfl))) φ)
      exact decode hp (fun f hf => .base _ ⟨f, hf, rfl⟩)
    have h := o07_vec_batch_lower s hs2 p'
    omega

/-- Corollary at `s = 2`: `MC(O05, s = 2 | oracle(c, t)) ≥ 7`. -/
theorem o05_s2_oracle_lower_7 {k : Nat}
    (p : Program k (o05OracleInputs 2) (o05VecOutputs 2)) : 7 ≤ k :=
  o05_all_s_oracle_lower 2 (by omega) p

/-- Corollary at `s = 2`: `MC(O07, s = 2 | oracle(u, v)) ≥ 7`. -/
theorem o07_s2_oracle_lower_7 {k : Nat}
    (p : Program k (o07OracleInputs 2) (o07VecOutputs 2)) : 7 ≤ k :=
  o07_all_s_oracle_lower 2 (by omega) p

/-- **Pure-Algebra 3-Gate Peel for Restricted `O05` Blocks (`a := L(u)`):**
    When `a` in an `O05` block is fixed to an arbitrary function `L(u)` such that
    `u ↦ (cSig u, L u ⊕ tSig u)` is surjective onto `𝔽₂²`, peeling that restricted block
    still saves `3` AND gates (`-1` via private `b` in `y₀`, then `-2` via private `(x₀, x₁)` in `y₁`). -/
theorem o05_a_restriction_peel_3 {U : Type} {k : Nat}
    (cSig tSig L : U → Bool)
    (hsurj : ∀ bc bd : Bool, ∃ u : U, cSig u = bc ∧ xor (L u) (tSig u) = bd)
    {K : Family U} (rest : Family U)
    (p : Program k
      (fun f : Signal (U × Bool × Bool × Bool) =>
        (∃ g, K g ∧ f = fun z => g z.1) ∨
        f = (fun z => z.2.1) ∨ f = (fun z => z.2.2.1) ∨ f = (fun z => z.2.2.2))
      (fun f =>
        (∃ g, rest g ∧ f = fun z => g z.1) ∨
        f = (fun z => xor (L z.1 && z.2.2.1) (z.2.1 && z.2.2.2)) ∨
        f = (fun z => xor (cSig z.1 && z.2.2.1) (xor (L z.1) (tSig z.1) && z.2.2.2)))) :
    ∃ r, k = 3 + r ∧ Program r K rest := by
  let U1 := U × PrivateVariables.Bits 2
  let K1 : Family U1 := PrivateVariables.Mixed 2 K
  let emb1 : U1 × PrivateVariables.Bits 1 → U × Bool × Bool × Bool :=
    fun ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨b, ()⟩⟩ => (u, b, x0, x1)
  have hp1 := programPull p emb1 (C := PrivateVariables.Mixed 1 K1) (by
    rintro f (⟨g, hg, rfl⟩ | rfl | rfl | rfl)
    · exact .base _ ⟨fun u1 => g u1.1, PrivateVariables.zero 1,
        .signal ⟨g, PrivateVariables.zero 2, .signal hg,
          funext fun ⟨u, ⟨x0, x1, ()⟩⟩ => by simp [PrivateVariables.mix, PrivateVariables.dot_zero]⟩,
        funext fun ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨b, ()⟩⟩ => by simp [pull, emb1, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
    · exact .base _ ⟨fun _ => false, (true, ()), .const false,
        funext fun ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨b, ()⟩⟩ => by simp [pull, emb1, PrivateVariables.mix, PrivateVariables.dot]⟩
    · exact .base _ ⟨fun u1 => u1.2.1, PrivateVariables.zero 1,
        .signal ⟨fun _ => false, (true, false, ()), .const false,
          funext fun ⟨u, ⟨x0, x1, ()⟩⟩ => by simp [PrivateVariables.mix, PrivateVariables.dot]⟩,
        funext fun ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨b, ()⟩⟩ => by simp [pull, emb1, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
    · exact .base _ ⟨fun u1 => u1.2.2.1, PrivateVariables.zero 1,
        .signal ⟨fun _ => false, (false, true, ()), .const false,
          funext fun ⟨u, ⟨x0, x1, ()⟩⟩ => by simp [PrivateVariables.mix, PrivateVariables.dot]⟩,
        funext fun ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨b, ()⟩⟩ => by simp [pull, emb1, PrivateVariables.mix, PrivateVariables.dot_zero]⟩)
  have hsurj1 : ∀ t : PrivateVariables.Bits 1, ∃ u1 : U1, (u1.2.2.1, ()) = t := fun ⟨t0, ()⟩ => by
    obtain ⟨u0, _, _⟩ := hsurj false false
    exact ⟨(u0, (false, t0, ())), rfl⟩
  have hmem1 : image emb1
      (fun f =>
        (∃ g, rest g ∧ f = fun z => g z.1) ∨
        f = (fun z => xor (L z.1 && z.2.2.1) (z.2.1 && z.2.2.2)) ∨
        f = (fun z => xor (cSig z.1 && z.2.2.1) (xor (L z.1) (tSig z.1) && z.2.2.2)))
      (fun q => PrivateVariables.target 1 (fun u1 => L u1.1 && u1.2.1) (fun u1 => (u1.2.2.1, ())) q.1 q.2) := by
    refine ⟨fun z => xor (L z.1 && z.2.2.1) (z.2.1 && z.2.2.2), Or.inr (Or.inl rfl), ?_⟩
    funext ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨b, ()⟩⟩
    simp [pull, emb1, PrivateVariables.target, PrivateVariables.dot, Bool.and_comm]
  obtain ⟨r1, sec1, hr1, p1⟩ := eliminate_section_family k 1 K1
    (fun u1 => L u1.1 && u1.2.1) (fun u1 => (u1.2.2.1, ())) hsurj1 _ hmem1 hp1
  have hsurj2 : ∀ t : PrivateVariables.Bits 2, ∃ u : U, (cSig u, xor (L u) (tSig u), ()) = t :=
    fun ⟨bc, bd, ()⟩ => by
      obtain ⟨u, h1, h2⟩ := hsurj bc bd
      exact ⟨u, by simp [h1, h2]⟩
  have hmem2 : image (PrivateVariables.liftSection sec1) (image emb1
      (fun f =>
        (∃ g, rest g ∧ f = fun z => g z.1) ∨
        f = (fun z => xor (L z.1 && z.2.2.1) (z.2.1 && z.2.2.2)) ∨
        f = (fun z => xor (cSig z.1 && z.2.2.1) (xor (L z.1) (tSig z.1) && z.2.2.2))))
      (fun q => PrivateVariables.target 2 (fun _ => false) (fun u => (cSig u, xor (L u) (tSig u), ())) q.1 q.2) := by
    refine ⟨_, ⟨fun z => xor (cSig z.1 && z.2.2.1) (xor (L z.1) (tSig z.1) && z.2.2.2),
                Or.inr (Or.inr rfl), rfl⟩, ?_⟩
    funext ⟨u, ⟨x0, x1, ()⟩⟩
    simp [pull, PrivateVariables.liftSection, emb1, PrivateVariables.target, PrivateVariables.dot]
  obtain ⟨r2, sec2, hr2, p2⟩ := eliminate_section_family r1 2 K
    (fun _ => false) (fun u => (cSig u, xor (L u) (tSig u), ())) hsurj2 _ hmem2 p1
  refine ⟨r2, by omega, decode p2 ?_⟩
  intro g hg
  exact .base _ ⟨_, ⟨_, ⟨_, Or.inl ⟨g, hg, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- **Pure-Algebra `s = 3` Hyperplane Lower Bound on `O05` (`≥ 11`):**
    On `O05VecDom 3`, restricting `a₂ := L(c, t, block 0, block 1)` for ANY function `L`
    such that `(c, L ⊕ t)` is surjective onto `𝔽₂²` (which covers `a₂ = 0`, `a₂ = c`, `a₂ = a₀`,
    and `2,044` of all `2,048` affine functions of the other 10 variables!) STILL requires
    at least `11` unrestricted AND gates (`3 + 8`). -/
theorem o05_s3_a_hyperplane_lower_11 (L : O05VecDom 2 → Bool)
    (hsurj : ∀ bc bd : Bool, ∃ u : O05VecDom 2, u.c = bc ∧ xor (L u) u.t = bd) {k : Nat}
    (p : Program k
      (fun f : Signal (O05VecDom 2 × Bool × Bool × Bool) =>
        (∃ g, o05VecInputs 2 g ∧ f = fun z => g z.1) ∨
        f = (fun z => z.2.1) ∨ f = (fun z => z.2.2.1) ∨ f = (fun z => z.2.2.2))
      (fun f =>
        (∃ g, o05VecOutputs 2 g ∧ f = fun z => g z.1) ∨
        f = (fun z => xor (L z.1 && z.2.2.1) (z.2.1 && z.2.2.2)) ∨
        f = (fun z => xor (z.1.c && z.2.2.1) (xor (L z.1) z.1.t && z.2.2.2)))) :
    11 ≤ k := by
  obtain ⟨r, hr, pr⟩ := o05_a_restriction_peel_3
    (fun u : O05VecDom 2 => u.c) (fun u : O05VecDom 2 => u.t) L hsurj (o05VecOutputs 2) p
  have h8 := o05_vec_batch_lower 2 (by omega) pr
  omega

/-- Projection dropping the final block of `O05VecDom (s + 1)` to `O05VecDom s`. -/
def o05DropLast {s : Nat} (z : O05VecDom (s + 1)) : O05VecDom s :=
  { c := z.c, t := z.t,
    a := fun i => z.a i.castSucc, b := fun i => z.b i.castSucc,
    x0 := fun i => z.x0 i.castSucc, x1 := fun i => z.x1 i.castSucc }

/-- **Direct Subtype `s = 3` Hyperplane Lower Bound on `O05VecDom 3` (`≥ 11`):**
    For ANY affine function `L : O05VecDom 2 → Bool` (`Aff (o05VecInputs 2) L`) such that
    `(c, L ⊕ t)` is surjective onto `𝔽₂²`, the restricted subtype
    `{ z : O05VecDom 3 // z.a ⟨2, _⟩ = L (o05DropLast z) }` STILL requires `≥ 11` AND gates! -/
theorem o05_s3_a_hyperplane_subtype_lower_11 (L : O05VecDom 2 → Bool)
    (hLaff : Aff (o05VecInputs 2) L)
    (hsurj : ∀ bc bd : Bool, ∃ u : O05VecDom 2, u.c = bc ∧ xor (L u) u.t = bd) {k : Nat}
    (p : Program k
      (image (Subtype.val : { z : O05VecDom 3 // z.a ⟨2, by omega⟩ = L (o05DropLast z) } → O05VecDom 3)
        (o05VecInputs 3))
      (image (Subtype.val : { z : O05VecDom 3 // z.a ⟨2, by omega⟩ = L (o05DropLast z) } → O05VecDom 3)
        (o05VecOutputs 3))) :
    11 ≤ k := by
  let Dom := { z : O05VecDom 3 // z.a ⟨2, by omega⟩ = L (o05DropLast z) }
  let emb : O05VecDom 2 × Bool × Bool × Bool → Dom := fun ⟨u, b2, x20, x21⟩ =>
    ⟨{ c := u.c, t := u.t,
       a := Fin.lastCases (L u) u.a,
       b := Fin.lastCases b2 u.b,
       x0 := Fin.lastCases x20 u.x0,
       x1 := Fin.lastCases x21 u.x1 }, by
      have hdrop : o05DropLast
          ({ c := u.c, t := u.t, a := Fin.lastCases (L u) u.a, b := Fin.lastCases b2 u.b,
             x0 := Fin.lastCases x20 u.x0, x1 := Fin.lastCases x21 u.x1 } : O05VecDom 3) = u := by
        cases u; simp [o05DropLast]
      rw [hdrop]; rfl⟩
  let InpP : Family (O05VecDom 2 × Bool × Bool × Bool) := fun f =>
    (∃ g, o05VecInputs 2 g ∧ f = fun z => g z.1) ∨
    f = (fun z => z.2.1) ∨ f = (fun z => z.2.2.1) ∨ f = (fun z => z.2.2.2)
  have hLpull : Aff InpP (fun q => L q.1) :=
    affPull (i := Prod.fst) (fun g hg => .base _ (Or.inl ⟨g, hg, rfl⟩)) hLaff
  have hp := programPull p emb (C := InpP) (by
    rintro _ ⟨f, (rfl | rfl | ⟨i, hi⟩), rfl⟩
    · exact .base _ (Or.inl ⟨_, Or.inl rfl, rfl⟩)
    · exact .base _ (Or.inl ⟨_, Or.inr (Or.inl rfl), rfl⟩)
    · revert hi
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · rintro (rfl | rfl | rfl | rfl)
        · exact hLpull
        · exact .base _ (Or.inr (Or.inl rfl))
        · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
        · exact .base _ (Or.inr (Or.inr (Or.inr rfl)))
      · rintro (rfl | rfl | rfl | rfl)
        · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨i', Or.inl rfl⟩), funext fun ⟨u, _⟩ => by simp [pull, emb]⟩)
        · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨i', Or.inr (Or.inl rfl)⟩), funext fun ⟨u, _⟩ => by simp [pull, emb]⟩)
        · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨i', Or.inr (Or.inr (Or.inl rfl))⟩), funext fun ⟨u, _⟩ => by simp [pull, emb]⟩)
        · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨i', Or.inr (Or.inr (Or.inr rfl))⟩), funext fun ⟨u, _⟩ => by simp [pull, emb]⟩))
  apply o05_s3_a_hyperplane_lower_11 L hsurj
  apply decode hp
  rintro f (⟨g, ⟨i, rfl | rfl⟩, rfl⟩ | rfl | rfl)
  · exact .base _ ⟨_, ⟨_, ⟨i.castSucc, Or.inl rfl⟩, rfl⟩, funext fun ⟨u, _⟩ => by simp [pull, emb]⟩
  · exact .base _ ⟨_, ⟨_, ⟨i.castSucc, Or.inr rfl⟩, rfl⟩, funext fun ⟨u, _⟩ => by simp [pull, emb]⟩
  · exact .base _ ⟨_, ⟨_, ⟨Fin.last 2, Or.inl rfl⟩, rfl⟩, funext fun ⟨u, _⟩ => by simp only [pull, emb, Fin.lastCases_last]⟩
  · exact .base _ ⟨_, ⟨_, ⟨Fin.last 2, Or.inr rfl⟩, rfl⟩, funext fun ⟨u, _⟩ => by simp only [pull, emb, Fin.lastCases_last]⟩

/-- **Pure-Algebra `s = 2` Oracle Hyperplane Lower Bound on `O05` (`≥ 7`):**
    Even WITH an arbitrary 2-bit Boolean oracle `oracle(c, t)` of the shared invariants,
    restricting `a₁ := L(c, t, block 0)` on `O05VecDom 2` for any affine `L` with surjective
    `(c, L ⊕ t)` (`124/128` affine functions!) STILL requires `≥ 7` AND gates (`3 + 4`). -/
theorem o05_s2_a_hyperplane_oracle_lower_7 (L : O05VecDom 1 → Bool)
    (hLaff : Aff (o05OracleInputs 1) L)
    (hsurj : ∀ bc bd : Bool, ∃ u : O05VecDom 1, u.c = bc ∧ xor (L u) u.t = bd) {k : Nat}
    (p : Program k
      (image (Subtype.val : { z : O05VecDom 2 // z.a ⟨1, by omega⟩ = L (o05DropLast z) } → O05VecDom 2)
        (o05OracleInputs 2))
      (image (Subtype.val : { z : O05VecDom 2 // z.a ⟨1, by omega⟩ = L (o05DropLast z) } → O05VecDom 2)
        (o05VecOutputs 2))) :
    7 ≤ k := by
  let Dom := { z : O05VecDom 2 // z.a ⟨1, by omega⟩ = L (o05DropLast z) }
  let emb : O05VecDom 1 × Bool × Bool × Bool → Dom := fun ⟨u, b1, x10, x11⟩ =>
    ⟨{ c := u.c, t := u.t,
       a := Fin.lastCases (L u) u.a,
       b := Fin.lastCases b1 u.b,
       x0 := Fin.lastCases x10 u.x0,
       x1 := Fin.lastCases x11 u.x1 }, by
      have hdrop : o05DropLast
          ({ c := u.c, t := u.t, a := Fin.lastCases (L u) u.a, b := Fin.lastCases b1 u.b,
             x0 := Fin.lastCases x10 u.x0, x1 := Fin.lastCases x11 u.x1 } : O05VecDom 2) = u := by
        cases u; simp [o05DropLast]
      rw [hdrop]; rfl⟩
  let InpP : Family (O05VecDom 1 × Bool × Bool × Bool) := fun f =>
    (∃ g, o05OracleInputs 1 g ∧ f = fun z => g z.1) ∨
    f = (fun z => z.2.1) ∨ f = (fun z => z.2.2.1) ∨ f = (fun z => z.2.2.2)
  have hLpull : Aff InpP (fun q => L q.1) :=
    affPull (i := Prod.fst) (fun g hg => .base _ (Or.inl ⟨g, hg, rfl⟩)) hLaff
  have hp := programPull p emb (C := InpP) (by
    rintro _ ⟨f, ((rfl | rfl | ⟨i, hi⟩) | ⟨φ, rfl⟩), rfl⟩
    · exact .base _ (Or.inl ⟨_, Or.inl (Or.inl rfl), rfl⟩)
    · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inl rfl)), rfl⟩)
    · revert hi
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · rintro (rfl | rfl | rfl | rfl)
        · exact hLpull
        · exact .base _ (Or.inr (Or.inl rfl))
        · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
        · exact .base _ (Or.inr (Or.inr (Or.inr rfl)))
      · rintro (rfl | rfl | rfl | rfl)
        · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inr ⟨i', Or.inl rfl⟩)), funext fun ⟨u, _⟩ => by simp [pull, emb]⟩)
        · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inr ⟨i', Or.inr (Or.inl rfl)⟩)), funext fun ⟨u, _⟩ => by simp [pull, emb]⟩)
        · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inr ⟨i', Or.inr (Or.inr (Or.inl rfl))⟩)), funext fun ⟨u, _⟩ => by simp [pull, emb]⟩)
        · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inr ⟨i', Or.inr (Or.inr (Or.inr rfl))⟩)), funext fun ⟨u, _⟩ => by simp [pull, emb]⟩)
    · exact .base _ (Or.inl ⟨_, Or.inr ⟨φ, rfl⟩, rfl⟩))
  have hp2 : Program k InpP
      (fun f =>
        (∃ g, o05VecOutputs 1 g ∧ f = fun z => g z.1) ∨
        f = (fun z => xor (L z.1 && z.2.2.1) (z.2.1 && z.2.2.2)) ∨
        f = (fun z => xor (z.1.c && z.2.2.1) (xor (L z.1) z.1.t && z.2.2.2))) := by
    apply decode hp
    rintro f (⟨g, ⟨i, rfl | rfl⟩, rfl⟩ | rfl | rfl)
    · exact .base _ ⟨_, ⟨_, ⟨i.castSucc, Or.inl rfl⟩, rfl⟩, funext fun ⟨u, _⟩ => by simp [pull, emb]⟩
    · exact .base _ ⟨_, ⟨_, ⟨i.castSucc, Or.inr rfl⟩, rfl⟩, funext fun ⟨u, _⟩ => by simp [pull, emb]⟩
    · exact .base _ ⟨_, ⟨_, ⟨Fin.last 1, Or.inl rfl⟩, rfl⟩, funext fun ⟨u, _⟩ => by simp only [pull, emb, Fin.lastCases_last]⟩
    · exact .base _ ⟨_, ⟨_, ⟨Fin.last 1, Or.inr rfl⟩, rfl⟩, funext fun ⟨u, _⟩ => by simp only [pull, emb, Fin.lastCases_last]⟩
  obtain ⟨r, hr, pr⟩ := o05_a_restriction_peel_3
    (fun u : O05VecDom 1 => u.c) (fun u : O05VecDom 1 => u.t) L hsurj (o05VecOutputs 1) hp2
  have h4 := o05_s1_oracle_lower_4 pr
  omega

/-- Evaluate an affine function specified by `(mask : Nat, const : Bool)` on the 10 coordinates
    `(c, t, a₀, b₀, x₀₀, x₀₁, a₁, b₁, x₁₀, x₁₁)` of `O05VecDom 2`. -/
def o05AffineEval2 (mask : Nat) (const : Bool) (u : O05VecDom 2) : Bool :=
  xor const
    (xor (mask.testBit 0 && u.c)
    (xor (mask.testBit 1 && u.t)
    (xor (mask.testBit 2 && u.a ⟨0, by omega⟩)
    (xor (mask.testBit 3 && u.b ⟨0, by omega⟩)
    (xor (mask.testBit 4 && u.x0 ⟨0, by omega⟩)
    (xor (mask.testBit 5 && u.x1 ⟨0, by omega⟩)
    (xor (mask.testBit 6 && u.a ⟨1, by omega⟩)
    (xor (mask.testBit 7 && u.b ⟨1, by omega⟩)
    (xor (mask.testBit 8 && u.x0 ⟨1, by omega⟩)
         (mask.testBit 9 && u.x1 ⟨1, by omega⟩))))))))))

/-- Predicate checking that `mask < 1024` has at least one nonzero coefficient in `L ⊕ t`
    outside `c` (so `u ↦ (u.c, o05AffineEval2 mask const u ⊕ u.t)` is surjective onto `𝔽₂²`). -/
def isSurjO05Mask2 (mask : Nat) : Bool :=
  ((mask ^^^ 2) &&& 1022) != 0

private theorem nat_testBit_lt_pow {x k : Nat} (h : x < 2 ^ k) : x.testBit k = false := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

private theorem isSurjO05Mask2_ge4 (m : Nat) (hge : 4 ≤ m) (hlt : m < 1024) :
    isSurjO05Mask2 m = true := by
  unfold isSurjO05Mask2
  cases h : (((m ^^^ 2) &&& 1022) != 0)
  · exfalso
    have hzero : ((m ^^^ 2) &&& 1022) = 0 := by simpa using h
    have h01 : m % 2 = 0 ∨ m % 2 = 1 := by omega
    have hm : m = (m % 2) + 2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hbit : (((m ^^^ 2) &&& 1022)).testBit i = false := by rw [hzero]; simp
      simp only [Nat.testBit_and, Nat.testBit_xor] at hbit
      by_cases hi0 : i = 0
      · subst hi0
        have hm0 : m.testBit 0 = ((m % 2) != 0) := by simp [Nat.testBit]
        rw [hm0]; rcases h01 with h0 | h0 <;> rw [h0] <;> decide
      · by_cases hi10 : i < 10
        · have h19 : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
          have h1022 : (1022 : Nat).testBit i = true := by
            rcases h19 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have h2eq : (2 : Nat).testBit i = ((m % 2) + 2).testBit i := by
            rcases h19 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (rcases h01 with h0 | h0 <;> rw [h0] <;> decide)
          rw [h1022, Bool.and_true] at hbit
          rw [← h2eq]
          cases h1 : m.testBit i <;> cases h2 : (2 : Nat).testBit i <;> simp_all
        · have hpow : 1024 ≤ 2 ^ i := by
            have hk : i = (i - 10) + 10 := by omega
            rw [hk, Nat.pow_add]; have h1 : 1 ≤ 2 ^ (i - 10) := Nat.one_le_two_pow; omega
          have hlt2 : m % 2 < 2 := Nat.mod_lt m (by omega)
          rw [nat_testBit_lt_pow (by omega : m < 2 ^ i),
              nat_testBit_lt_pow (by omega : (m % 2) + 2 < 2 ^ i)]
    have hlt2 : m % 2 < 2 := Nat.mod_lt m (by omega)
    omega
  · rfl

private theorem count_surj_range (n : Nat) (hge : 4 ≤ n) (hle : n ≤ 1024) :
    ((List.range n).filter isSurjO05Mask2).length = n - 2 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 4
    · have hk3 : k = 3 := by omega
      subst hk3; decide
    · rw [List.range_succ, List.filter_append, List.length_append, ih (by omega) (by omega)]
      have ht : isSurjO05Mask2 k = true := isSurjO05Mask2_ge4 k (by omega) (by omega)
      simp [ht]; omega

/-- **Pure-Kernel Count of Surjective Affine `a₂`-Hyperplanes on `O05 (s = 3)` (`2,044 / 2,048`):**
    Exactly `1,022` of all `1,024` linear masks (hence `2,044` of all `2,048` affine functions
    `(mask, const)` on the 10 remaining variables of `O05VecDom 3`) satisfy `isSurjO05Mask2`. -/
theorem o05_s3_affine_surj_count_2044 :
    ((List.range 1024).filter isSurjO05Mask2).length = 1022 ∧
    ((List.range 1024).filter isSurjO05Mask2).length * 2 = 2044 := by
  have h := count_surj_range 1024 (by omega) (by omega)
  omega

private theorem o05AffineEval2_aff (mask : Nat) (const : Bool) :
    Aff (o05VecInputs 2) (o05AffineEval2 mask const) := by
  have hc : Aff (o05VecInputs 2) (fun u => u.c) := .base _ (Or.inl rfl)
  have ht : Aff (o05VecInputs 2) (fun u => u.t) := .base _ (Or.inr (Or.inl rfl))
  have ha0 : Aff (o05VecInputs 2) (fun u => u.a ⟨0, by omega⟩) := .base _ (Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inl rfl⟩))
  have hb0 : Aff (o05VecInputs 2) (fun u => u.b ⟨0, by omega⟩) := .base _ (Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inr (Or.inl rfl)⟩))
  have hx00 : Aff (o05VecInputs 2) (fun u => u.x0 ⟨0, by omega⟩) := .base _ (Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inr (Or.inr (Or.inl rfl))⟩))
  have hx01 : Aff (o05VecInputs 2) (fun u => u.x1 ⟨0, by omega⟩) := .base _ (Or.inr (Or.inr ⟨⟨0, by omega⟩, Or.inr (Or.inr (Or.inr rfl))⟩))
  have ha1 : Aff (o05VecInputs 2) (fun u => u.a ⟨1, by omega⟩) := .base _ (Or.inr (Or.inr ⟨⟨1, by omega⟩, Or.inl rfl⟩))
  have hb1 : Aff (o05VecInputs 2) (fun u => u.b ⟨1, by omega⟩) := .base _ (Or.inr (Or.inr ⟨⟨1, by omega⟩, Or.inr (Or.inl rfl)⟩))
  have hx10 : Aff (o05VecInputs 2) (fun u => u.x0 ⟨1, by omega⟩) := .base _ (Or.inr (Or.inr ⟨⟨1, by omega⟩, Or.inr (Or.inr (Or.inl rfl))⟩))
  have hx11 : Aff (o05VecInputs 2) (fun u => u.x1 ⟨1, by omega⟩) := .base _ (Or.inr (Or.inr ⟨⟨1, by omega⟩, Or.inr (Or.inr (Or.inr rfl))⟩))
  exact .add (.konst const)
    (.add (aff_scale_sig' (mask.testBit 0) hc)
    (.add (aff_scale_sig' (mask.testBit 1) ht)
    (.add (aff_scale_sig' (mask.testBit 2) ha0)
    (.add (aff_scale_sig' (mask.testBit 3) hb0)
    (.add (aff_scale_sig' (mask.testBit 4) hx00)
    (.add (aff_scale_sig' (mask.testBit 5) hx01)
    (.add (aff_scale_sig' (mask.testBit 6) ha1)
    (.add (aff_scale_sig' (mask.testBit 7) hb1)
    (.add (aff_scale_sig' (mask.testBit 8) hx10)
          (aff_scale_sig' (mask.testBit 9) hx11))))))))))

private theorem isSurjO05Mask2_exists_bit (mask : Nat) (h : isSurjO05Mask2 mask = true) :
    mask.testBit 1 = false ∨ mask.testBit 2 = true ∨ mask.testBit 3 = true ∨
    mask.testBit 4 = true ∨ mask.testBit 5 = true ∨ mask.testBit 6 = true ∨
    mask.testBit 7 = true ∨ mask.testBit 8 = true ∨ mask.testBit 9 = true := by
  apply Classical.byContradiction
  intro hnot
  have h1 : mask.testBit 1 = true := by cases h' : mask.testBit 1; exact False.elim (hnot (Or.inl h')); rfl
  have h2 : mask.testBit 2 = false := by cases h' : mask.testBit 2; rfl; exact False.elim (hnot (Or.inr (Or.inl h')))
  have h3 : mask.testBit 3 = false := by cases h' : mask.testBit 3; rfl; exact False.elim (hnot (Or.inr (Or.inr (Or.inl h'))))
  have h4 : mask.testBit 4 = false := by cases h' : mask.testBit 4; rfl; exact False.elim (hnot (Or.inr (Or.inr (Or.inr (Or.inl h')))))
  have h5 : mask.testBit 5 = false := by cases h' : mask.testBit 5; rfl; exact False.elim (hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))
  have h6 : mask.testBit 6 = false := by cases h' : mask.testBit 6; rfl; exact False.elim (hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))))
  have h7 : mask.testBit 7 = false := by cases h' : mask.testBit 7; rfl; exact False.elim (hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))))
  have h8 : mask.testBit 8 = false := by cases h' : mask.testBit 8; rfl; exact False.elim (hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))))))
  have h9 : mask.testBit 9 = false := by cases h' : mask.testBit 9; rfl; exact False.elim (hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))))))
  have hzero : ((mask ^^^ 2) &&& 1022) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    match i with
    | 0 => cases mask.testBit 0 <;> decide
    | 1 => rw [h1]; decide
    | 2 => rw [h2]; decide
    | 3 => rw [h3]; decide
    | 4 => rw [h4]; decide
    | 5 => rw [h5]; decide
    | 6 => rw [h6]; decide
    | 7 => rw [h7]; decide
    | 8 => rw [h8]; decide
    | 9 => rw [h9]; decide
    | n + 10 =>
      have h1022 : (1022 : Nat).testBit (n + 10) = false := by
        apply nat_testBit_lt_pow
        have hpow : 1024 ≤ 2 ^ (n + 10) := by
          rw [Nat.pow_add]; have hge : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
        omega
      simp [h1022]
  simp [isSurjO05Mask2, hzero] at h

/-- **Soundness of the `2,044/2,048` Affine Hyperplane Obstruction on `O05 (s = 3)`:**
    For EVERY `(mask, const)` with `isSurjO05Mask2 mask = true` (`2,044` of `2,048` affine
    functions), restricting `a₂ = o05AffineEval2 mask const (o05DropLast z)` on `O05VecDom 3`
    still requires at least `11` unrestricted AND gates! -/
theorem o05_s3_affine_surj_lower_11 (mask : Nat) (const : Bool)
    (hsurjM : isSurjO05Mask2 mask = true) {k : Nat}
    (p : Program k
      (image (Subtype.val : { z : O05VecDom 3 // z.a ⟨2, by omega⟩ = o05AffineEval2 mask const (o05DropLast z) } → O05VecDom 3)
        (o05VecInputs 3))
      (image (Subtype.val : { z : O05VecDom 3 // z.a ⟨2, by omega⟩ = o05AffineEval2 mask const (o05DropLast z) } → O05VecDom 3)
        (o05VecOutputs 3))) :
    11 ≤ k := by
  apply o05_s3_a_hyperplane_subtype_lower_11 (o05AffineEval2 mask const) (o05AffineEval2_aff mask const) ?_ p
  intro bc bd
  let mkU (v1 v2 v3 v4 v5 v6 v7 v8 v9 : Bool) : O05VecDom 2 :=
    { c := bc, t := v1,
      a := fun i => match i.val with | 0 => v2 | _ => v6,
      b := fun i => match i.val with | 0 => v3 | _ => v7,
      x0 := fun i => match i.val with | 0 => v4 | _ => v8,
      x1 := fun i => match i.val with | 0 => v5 | _ => v9 }
  let base := xor const (mask.testBit 0 && bc)
  rcases isSurjO05Mask2_exists_bit mask hsurjM with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · refine ⟨mkU (xor bd base) false false false false false false false false, rfl, ?_⟩
    simp only [o05AffineEval2, mkU, h1, base, Bool.and_false, Bool.false_and, Bool.xor_false]
    cases const <;> cases (mask.testBit 0 && bc) <;> cases bd <;> rfl
  · refine ⟨mkU false (xor bd base) false false false false false false false, rfl, ?_⟩
    simp only [o05AffineEval2, mkU, h2, base, Bool.and_false, Bool.true_and, Bool.xor_false, Bool.false_xor]
    cases const <;> cases (mask.testBit 0 && bc) <;> cases bd <;> rfl
  · refine ⟨mkU false false (xor bd base) false false false false false false, rfl, ?_⟩
    simp only [o05AffineEval2, mkU, h3, base, Bool.and_false, Bool.true_and, Bool.xor_false, Bool.false_xor]
    cases const <;> cases (mask.testBit 0 && bc) <;> cases bd <;> rfl
  · refine ⟨mkU false false false (xor bd base) false false false false false, rfl, ?_⟩
    simp only [o05AffineEval2, mkU, h4, base, Bool.and_false, Bool.true_and, Bool.xor_false, Bool.false_xor]
    cases const <;> cases (mask.testBit 0 && bc) <;> cases bd <;> rfl
  · refine ⟨mkU false false false false (xor bd base) false false false false, rfl, ?_⟩
    simp only [o05AffineEval2, mkU, h5, base, Bool.and_false, Bool.true_and, Bool.xor_false, Bool.false_xor]
    cases const <;> cases (mask.testBit 0 && bc) <;> cases bd <;> rfl
  · refine ⟨mkU false false false false false (xor bd base) false false false, rfl, ?_⟩
    simp only [o05AffineEval2, mkU, h6, base, Bool.and_false, Bool.true_and, Bool.xor_false, Bool.false_xor]
    cases const <;> cases (mask.testBit 0 && bc) <;> cases bd <;> rfl
  · refine ⟨mkU false false false false false false (xor bd base) false false, rfl, ?_⟩
    simp only [o05AffineEval2, mkU, h7, base, Bool.and_false, Bool.true_and, Bool.xor_false, Bool.false_xor]
    cases const <;> cases (mask.testBit 0 && bc) <;> cases bd <;> rfl
  · refine ⟨mkU false false false false false false false (xor bd base) false, rfl, ?_⟩
    simp only [o05AffineEval2, mkU, h8, base, Bool.and_false, Bool.true_and, Bool.xor_false, Bool.false_xor]
    cases const <;> cases (mask.testBit 0 && bc) <;> cases bd <;> rfl
  · refine ⟨mkU false false false false false false false false (xor bd base), rfl, ?_⟩
    simp only [o05AffineEval2, mkU, h9, base, Bool.and_false, Bool.true_and, Bool.xor_false, Bool.false_xor]
    cases const <;> cases (mask.testBit 0 && bc) <;> cases bd <;> rfl

/-- Helper: build a `3s`-gate upper bound by induction when every block `i : Fin s` costs `3` gates. -/
private theorem batch_upper_3s_of_blocks {X : Type} {B : Family X} (s : Nat)
    (y0 y1 : Fin s → Signal X)
    (hblock : ∀ i : Fin s, Program 3 B (fun f => f = y0 i ∨ f = y1 i)) :
    Program (3 * s) B (fun f => ∃ i : Fin s, f = y0 i ∨ f = y1 i) := by
  induction s with
  | zero =>
    refine .done ?_
    rintro f ⟨i, _⟩; exact i.elim0
  | succ s ih =>
    have pPrev : Program (3 * s) B (fun f => ∃ i : Fin s, f = y0 i.castSucc ∨ f = y1 i.castSucc) :=
      ih (fun i => y0 i.castSucc) (fun i => y1 i.castSucc) (fun i => hblock i.castSucc)
    have pLast : Program 3 B (fun f => f = y0 (Fin.last s) ∨ f = y1 (Fin.last s)) :=
      hblock (Fin.last s)
    have hjoin := CopyUpper.join pPrev pLast
    have heq : 3 * s + 3 = 3 * (s + 1) := by omega
    rw [heq] at hjoin
    apply decode hjoin
    rintro f ⟨i, hi⟩
    revert hi
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rintro (rfl | rfl)
      · exact .base _ (Or.inr (Or.inl rfl))
      · exact .base _ (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl)
      · exact .base _ (Or.inl ⟨j, Or.inl rfl⟩)
      · exact .base _ (Or.inl ⟨j, Or.inr rfl⟩)

/-- **Explicit `3s`-Gate Collapse Witness on `O05` at `c = 0`** (`9` gates at `s = 3`):
    Every block uses 3 gates: `a x₀`, `b x₁`, `(a ⊕ t) x₁`. -/
theorem o05_c0_upper_3s (s : Nat) :
    Program (3 * s)
      (image (fun z : {z : O05VecDom s // z.c = false} => z.val) (o05VecInputs s))
      (image (fun z : {z : O05VecDom s // z.c = false} => z.val) (o05VecOutputs s)) := by
  let emb : {z : O05VecDom s // z.c = false} → O05VecDom s := Subtype.val
  let B := image emb (o05VecInputs s)
  have ht : Aff B (fun z => z.val.t) := .base _ ⟨_, Or.inr (Or.inl rfl), rfl⟩
  have hp := batch_upper_3s_of_blocks (B := B) s
    (fun i z => xor (z.val.a i && z.val.x0 i) (z.val.b i && z.val.x1 i))
    (fun i z => xor (z.val.c && z.val.x0 i) (xor (z.val.a i) z.val.t && z.val.x1 i)) (fun i => by
      have ha : Aff B (fun z => z.val.a i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inl rfl⟩), rfl⟩
      have hb : Aff B (fun z => z.val.b i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩), rfl⟩
      have hx0 : Aff B (fun z => z.val.x0 i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩), rfl⟩
      have hx1 : Aff B (fun z => z.val.x1 i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩), rfl⟩
      refine .gate ha hx0 (.gate (weaken hb) (weaken hx1)
        (.gate (weaken (weaken (.add ha ht))) (weaken (weaken hx1)) (.done ?_)))
      rintro f (rfl | rfl)
      · exact .add (.base _ (Or.inl (Or.inl (Or.inr rfl)))) (.base _ (Or.inl (Or.inr rfl)))
      · have heq : (fun z : {z : O05VecDom s // z.c = false} =>
            xor (z.val.c && z.val.x0 i) (xor (z.val.a i) z.val.t && z.val.x1 i)) =
            mul (plus (fun z => z.val.a i) (fun z => z.val.t)) (fun z => z.val.x1 i) :=
          funext fun z => by simp [z.property, mul, plus]
        rw [heq]; exact .base _ (Or.inr rfl))
  apply decode hp
  rintro f ⟨_, ⟨i, rfl | rfl⟩, rfl⟩
  · exact .base _ ⟨i, Or.inl rfl⟩
  · exact .base _ ⟨i, Or.inr rfl⟩

/-- **Explicit `3s`-Gate Collapse Witness on `O05` at `t = 0`** (`9` gates at `s = 3`):
    Every block uses 3 gates: `a (x₀ ⊕ x₁)`, `(a ⊕ b) x₁`, `(a ⊕ c) x₀`. -/
theorem o05_t0_upper_3s (s : Nat) :
    Program (3 * s)
      (image (fun z : {z : O05VecDom s // z.t = false} => z.val) (o05VecInputs s))
      (image (fun z : {z : O05VecDom s // z.t = false} => z.val) (o05VecOutputs s)) := by
  let emb : {z : O05VecDom s // z.t = false} → O05VecDom s := Subtype.val
  let B := image emb (o05VecInputs s)
  have hc : Aff B (fun z => z.val.c) := .base _ ⟨_, Or.inl rfl, rfl⟩
  have hp := batch_upper_3s_of_blocks (B := B) s
    (fun i z => xor (z.val.a i && z.val.x0 i) (z.val.b i && z.val.x1 i))
    (fun i z => xor (z.val.c && z.val.x0 i) (xor (z.val.a i) z.val.t && z.val.x1 i)) (fun i => by
      have ha : Aff B (fun z => z.val.a i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inl rfl⟩), rfl⟩
      have hb : Aff B (fun z => z.val.b i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩), rfl⟩
      have hx0 : Aff B (fun z => z.val.x0 i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩), rfl⟩
      have hx1 : Aff B (fun z => z.val.x1 i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩), rfl⟩
      refine .gate ha (.add hx0 hx1)
        (.gate (weaken (.add ha hb)) (weaken hx1)
          (.gate (weaken (weaken (.add ha hc))) (weaken (weaken hx0)) (.done ?_)))
      rintro f (rfl | rfl)
      · have heq : (fun z : {z : O05VecDom s // z.t = false} =>
            xor (z.val.a i && z.val.x0 i) (z.val.b i && z.val.x1 i)) =
            plus (mul (fun z => z.val.a i) (plus (fun z => z.val.x0 i) (fun z => z.val.x1 i)))
                 (mul (plus (fun z => z.val.a i) (fun z => z.val.b i)) (fun z => z.val.x1 i)) :=
          funext fun z => by
            simp only [plus, mul]
            cases z.val.a i <;> cases z.val.b i <;> cases z.val.x0 i <;> cases z.val.x1 i <;> rfl
        rw [heq]; exact .add (.base _ (Or.inl (Or.inl (Or.inr rfl)))) (.base _ (Or.inl (Or.inr rfl)))
      · have heq : (fun z : {z : O05VecDom s // z.t = false} =>
            xor (z.val.c && z.val.x0 i) (xor (z.val.a i) z.val.t && z.val.x1 i)) =
            plus (mul (fun z => z.val.a i) (plus (fun z => z.val.x0 i) (fun z => z.val.x1 i)))
                 (mul (plus (fun z => z.val.a i) (fun z => z.val.c)) (fun z => z.val.x0 i)) :=
          funext fun z => by
            simp only [plus, mul, z.property]
            cases z.val.a i <;> cases z.val.c <;> cases z.val.x0 i <;> cases z.val.x1 i <;> rfl
        rw [heq]; exact .add (.base _ (Or.inl (Or.inl (Or.inr rfl)))) (.base _ (Or.inr rfl)))
  apply decode hp
  rintro f ⟨_, ⟨i, rfl | rfl⟩, rfl⟩
  · exact .base _ ⟨i, Or.inl rfl⟩
  · exact .base _ ⟨i, Or.inr rfl⟩

/-- **Explicit `3s`-Gate Collapse Witness on `O05` at `c = t`** (`9` gates at `s = 3`):
    Every block uses 3 gates: `a x₀`, `b x₁`, `(a ⊕ t) (x₀ ⊕ x₁)`. -/
theorem o05_ct_upper_3s (s : Nat) :
    Program (3 * s)
      (image (fun z : {z : O05VecDom s // z.c = z.t} => z.val) (o05VecInputs s))
      (image (fun z : {z : O05VecDom s // z.c = z.t} => z.val) (o05VecOutputs s)) := by
  let emb : {z : O05VecDom s // z.c = z.t} → O05VecDom s := Subtype.val
  let B := image emb (o05VecInputs s)
  have ht : Aff B (fun z => z.val.t) := .base _ ⟨_, Or.inr (Or.inl rfl), rfl⟩
  have hp := batch_upper_3s_of_blocks (B := B) s
    (fun i z => xor (z.val.a i && z.val.x0 i) (z.val.b i && z.val.x1 i))
    (fun i z => xor (z.val.c && z.val.x0 i) (xor (z.val.a i) z.val.t && z.val.x1 i)) (fun i => by
      have ha : Aff B (fun z => z.val.a i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inl rfl⟩), rfl⟩
      have hb : Aff B (fun z => z.val.b i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩), rfl⟩
      have hx0 : Aff B (fun z => z.val.x0 i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩), rfl⟩
      have hx1 : Aff B (fun z => z.val.x1 i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩), rfl⟩
      refine .gate ha hx0 (.gate (weaken hb) (weaken hx1)
        (.gate (weaken (weaken (.add ha ht))) (weaken (weaken (.add hx0 hx1))) (.done ?_)))
      rintro f (rfl | rfl)
      · exact .add (.base _ (Or.inl (Or.inl (Or.inr rfl)))) (.base _ (Or.inl (Or.inr rfl)))
      · have heq : (fun z : {z : O05VecDom s // z.c = z.t} =>
            xor (z.val.c && z.val.x0 i) (xor (z.val.a i) z.val.t && z.val.x1 i)) =
            plus (mul (fun z => z.val.a i) (fun z => z.val.x0 i))
                 (mul (plus (fun z => z.val.a i) (fun z => z.val.t))
                      (plus (fun z => z.val.x0 i) (fun z => z.val.x1 i))) :=
          funext fun z => by
            simp only [plus, mul, z.property]
            cases z.val.a i <;> cases z.val.t <;> cases z.val.x0 i <;> cases z.val.x1 i <;> rfl
        rw [heq]; exact .add (.base _ (Or.inl (Or.inl (Or.inr rfl)))) (.base _ (Or.inr rfl)))
  apply decode hp
  rintro f ⟨_, ⟨i, rfl | rfl⟩, rfl⟩
  · exact .base _ ⟨i, Or.inl rfl⟩
  · exact .base _ ⟨i, Or.inr rfl⟩

/-- **Explicit `3s`-Gate Collapse Witness on `O07` at `u = 0`** (`9` gates at `s = 3`):
    Every block uses 3 gates: `b (x₀ ⊕ x₁)`, `(a ⊕ b) x₀`, `(a ⊕ v) x₁`. -/
theorem o07_u0_upper_3s (s : Nat) :
    Program (3 * s)
      (image (fun z : {z : O07VecDom s // z.u = false} => z.val) (o07VecInputs s))
      (image (fun z : {z : O07VecDom s // z.u = false} => z.val) (o07VecOutputs s)) := by
  let emb : {z : O07VecDom s // z.u = false} → O07VecDom s := Subtype.val
  let B := image emb (o07VecInputs s)
  have hv : Aff B (fun z => z.val.v) := .base _ ⟨_, Or.inr (Or.inl rfl), rfl⟩
  have hp := batch_upper_3s_of_blocks (B := B) s
    (fun i z => xor (z.val.a i && z.val.x0 i) (z.val.b i && z.val.x1 i))
    (fun i z => xor (xor (z.val.b i) z.val.u && z.val.x0 i)
                    (xor (xor (z.val.a i) (z.val.b i)) z.val.v && z.val.x1 i)) (fun i => by
      have ha : Aff B (fun z => z.val.a i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inl rfl⟩), rfl⟩
      have hb : Aff B (fun z => z.val.b i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩), rfl⟩
      have hx0 : Aff B (fun z => z.val.x0 i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩), rfl⟩
      have hx1 : Aff B (fun z => z.val.x1 i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩), rfl⟩
      refine .gate hb (.add hx0 hx1)
        (.gate (weaken (.add ha hb)) (weaken hx0)
          (.gate (weaken (weaken (.add ha hv))) (weaken (weaken hx1)) (.done ?_)))
      rintro f (rfl | rfl)
      · have heq : (fun z : {z : O07VecDom s // z.u = false} =>
            xor (z.val.a i && z.val.x0 i) (z.val.b i && z.val.x1 i)) =
            plus (mul (fun z => z.val.b i) (plus (fun z => z.val.x0 i) (fun z => z.val.x1 i)))
                 (mul (plus (fun z => z.val.a i) (fun z => z.val.b i)) (fun z => z.val.x0 i)) :=
          funext fun z => by
            simp only [plus, mul]
            cases z.val.a i <;> cases z.val.b i <;> cases z.val.x0 i <;> cases z.val.x1 i <;> rfl
        rw [heq]; exact .add (.base _ (Or.inl (Or.inl (Or.inr rfl)))) (.base _ (Or.inl (Or.inr rfl)))
      · have heq : (fun z : {z : O07VecDom s // z.u = false} =>
            xor (xor (z.val.b i) z.val.u && z.val.x0 i)
                (xor (xor (z.val.a i) (z.val.b i)) z.val.v && z.val.x1 i)) =
            plus (mul (fun z => z.val.b i) (plus (fun z => z.val.x0 i) (fun z => z.val.x1 i)))
                 (mul (plus (fun z => z.val.a i) (fun z => z.val.v)) (fun z => z.val.x1 i)) :=
          funext fun z => by
            simp only [plus, mul, z.property]
            cases z.val.a i <;> cases z.val.b i <;> cases z.val.v <;> cases z.val.x0 i <;> cases z.val.x1 i <;> rfl
        rw [heq]; exact .add (.base _ (Or.inl (Or.inl (Or.inr rfl)))) (.base _ (Or.inr rfl)))
  apply decode hp
  rintro f ⟨_, ⟨i, rfl | rfl⟩, rfl⟩
  · exact .base _ ⟨i, Or.inl rfl⟩
  · exact .base _ ⟨i, Or.inr rfl⟩

/-- **Explicit `3s`-Gate Collapse Witness on `O07` at `v = 0`** (`9` gates at `s = 3`):
    Every block uses 3 gates: `a (x₀ ⊕ x₁)`, `(a ⊕ b) x₁`, `(b ⊕ u) x₀`. -/
theorem o07_v0_upper_3s (s : Nat) :
    Program (3 * s)
      (image (fun z : {z : O07VecDom s // z.v = false} => z.val) (o07VecInputs s))
      (image (fun z : {z : O07VecDom s // z.v = false} => z.val) (o07VecOutputs s)) := by
  let emb : {z : O07VecDom s // z.v = false} → O07VecDom s := Subtype.val
  let B := image emb (o07VecInputs s)
  have hu : Aff B (fun z => z.val.u) := .base _ ⟨_, Or.inl rfl, rfl⟩
  have hp := batch_upper_3s_of_blocks (B := B) s
    (fun i z => xor (z.val.a i && z.val.x0 i) (z.val.b i && z.val.x1 i))
    (fun i z => xor (xor (z.val.b i) z.val.u && z.val.x0 i)
                    (xor (xor (z.val.a i) (z.val.b i)) z.val.v && z.val.x1 i)) (fun i => by
      have ha : Aff B (fun z => z.val.a i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inl rfl⟩), rfl⟩
      have hb : Aff B (fun z => z.val.b i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩), rfl⟩
      have hx0 : Aff B (fun z => z.val.x0 i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩), rfl⟩
      have hx1 : Aff B (fun z => z.val.x1 i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩), rfl⟩
      refine .gate ha (.add hx0 hx1)
        (.gate (weaken (.add ha hb)) (weaken hx1)
          (.gate (weaken (weaken (.add hb hu))) (weaken (weaken hx0)) (.done ?_)))
      rintro f (rfl | rfl)
      · have heq : (fun z : {z : O07VecDom s // z.v = false} =>
            xor (z.val.a i && z.val.x0 i) (z.val.b i && z.val.x1 i)) =
            plus (mul (fun z => z.val.a i) (plus (fun z => z.val.x0 i) (fun z => z.val.x1 i)))
                 (mul (plus (fun z => z.val.a i) (fun z => z.val.b i)) (fun z => z.val.x1 i)) :=
          funext fun z => by
            simp only [plus, mul]
            cases z.val.a i <;> cases z.val.b i <;> cases z.val.x0 i <;> cases z.val.x1 i <;> rfl
        rw [heq]; exact .add (.base _ (Or.inl (Or.inl (Or.inr rfl)))) (.base _ (Or.inl (Or.inr rfl)))
      · have heq : (fun z : {z : O07VecDom s // z.v = false} =>
            xor (xor (z.val.b i) z.val.u && z.val.x0 i)
                (xor (xor (z.val.a i) (z.val.b i)) z.val.v && z.val.x1 i)) =
            plus (mul (plus (fun z => z.val.a i) (fun z => z.val.b i)) (fun z => z.val.x1 i))
                 (mul (plus (fun z => z.val.b i) (fun z => z.val.u)) (fun z => z.val.x0 i)) :=
          funext fun z => by
            simp only [plus, mul, z.property]
            cases z.val.a i <;> cases z.val.b i <;> cases z.val.u <;> cases z.val.x0 i <;> cases z.val.x1 i <;> rfl
        rw [heq]; exact .add (.base _ (Or.inl (Or.inr rfl))) (.base _ (Or.inr rfl)))
  apply decode hp
  rintro f ⟨_, ⟨i, rfl | rfl⟩, rfl⟩
  · exact .base _ ⟨i, Or.inl rfl⟩
  · exact .base _ ⟨i, Or.inr rfl⟩

/-- **Explicit `3s`-Gate Collapse Witness on `O07` at `u = v`** (`9` gates at `s = 3`):
    Every block uses 3 gates: `a x₀`, `b x₁`, `(a ⊕ b ⊕ u) (x₀ ⊕ x₁)`. -/
theorem o07_uv_upper_3s (s : Nat) :
    Program (3 * s)
      (image (fun z : {z : O07VecDom s // z.u = z.v} => z.val) (o07VecInputs s))
      (image (fun z : {z : O07VecDom s // z.u = z.v} => z.val) (o07VecOutputs s)) := by
  let emb : {z : O07VecDom s // z.u = z.v} → O07VecDom s := Subtype.val
  let B := image emb (o07VecInputs s)
  have hu : Aff B (fun z => z.val.u) := .base _ ⟨_, Or.inl rfl, rfl⟩
  have hp := batch_upper_3s_of_blocks (B := B) s
    (fun i z => xor (z.val.a i && z.val.x0 i) (z.val.b i && z.val.x1 i))
    (fun i z => xor (xor (z.val.b i) z.val.u && z.val.x0 i)
                    (xor (xor (z.val.a i) (z.val.b i)) z.val.v && z.val.x1 i)) (fun i => by
      have ha : Aff B (fun z => z.val.a i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inl rfl⟩), rfl⟩
      have hb : Aff B (fun z => z.val.b i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩), rfl⟩
      have hx0 : Aff B (fun z => z.val.x0 i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩), rfl⟩
      have hx1 : Aff B (fun z => z.val.x1 i) := .base _ ⟨_, Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩), rfl⟩
      refine .gate ha hx0 (.gate (weaken hb) (weaken hx1)
        (.gate (weaken (weaken (.add (.add ha hb) hu))) (weaken (weaken (.add hx0 hx1))) (.done ?_)))
      rintro f (rfl | rfl)
      · exact .add (.base _ (Or.inl (Or.inl (Or.inr rfl)))) (.base _ (Or.inl (Or.inr rfl)))
      · have heq : (fun z : {z : O07VecDom s // z.u = z.v} =>
            xor (xor (z.val.b i) z.val.u && z.val.x0 i)
                (xor (xor (z.val.a i) (z.val.b i)) z.val.v && z.val.x1 i)) =
            plus (mul (fun z => z.val.a i) (fun z => z.val.x0 i))
                 (mul (plus (plus (fun z => z.val.a i) (fun z => z.val.b i)) (fun z => z.val.u))
                      (plus (fun z => z.val.x0 i) (fun z => z.val.x1 i))) :=
          funext fun z => by
            simp only [plus, mul, ← z.property]
            cases z.val.a i <;> cases z.val.b i <;> cases z.val.u <;> cases z.val.x0 i <;> cases z.val.x1 i <;> rfl
        rw [heq]; exact .add (.base _ (Or.inl (Or.inl (Or.inr rfl)))) (.base _ (Or.inr rfl)))
  apply decode hp
  rintro f ⟨_, ⟨i, rfl | rfl⟩, rfl⟩
  · exact .base _ ⟨i, Or.inl rfl⟩
  · exact .base _ ⟨i, Or.inr rfl⟩

#print axioms isHyperplane_iff_mask
#print axioms isHyperplane_isLinearSubspace
#print axioms census_15_hyperplanes
#print axioms fullPair_upper_14
#print axioms fullPair_conjugate_lower
#print axioms all_9_O08_hyperplanes_ab_ac_exact_14
#print axioms o09_ab_ac_rank1_col_restriction_lower_13
#print axioms all_6_O09_hyperplanes_ab_ac_bounds
#print axioms all_15_hyperplanes_ab_ac_classification
#print axioms o09_ab_ac_rank1_col_restriction_exact_13
#print axioms o09_ab_ac_orbit1_hyperplane_lower_13
#print axioms o09_ab_ac_orbit1_hyperplane_exact_13
#print axioms o09_ab_ac_tr0_upper_12
#print axioms o09_ab_ac_tr0_subtype_upper_12
#print axioms o09_ab_ac_tr1_subtype_upper_12
#print axioms o09_ab_ac_shared_trBC_upper_13
#print axioms o05_s1_oracle_lower_4
#print axioms o07_s1_oracle_lower_4
#print axioms o05_all_s_oracle_lower
#print axioms o07_all_s_oracle_lower
#print axioms o05_s2_oracle_lower_7
#print axioms o07_s2_oracle_lower_7
#print axioms o05_a_restriction_peel_3
#print axioms o05_s3_a_hyperplane_lower_11
#print axioms o05_s3_a_hyperplane_subtype_lower_11
#print axioms o05_s2_a_hyperplane_oracle_lower_7
#print axioms o05_s3_affine_surj_count_2044
#print axioms o05_s3_affine_surj_lower_11
#print axioms o05_c0_upper_3s
#print axioms o05_t0_upper_3s
#print axioms o05_ct_upper_3s
#print axioms o07_u0_upper_3s
#print axioms o07_v0_upper_3s
#print axioms o07_uv_upper_3s

end BeyondStrassen.O09O05O07PartialBounds
