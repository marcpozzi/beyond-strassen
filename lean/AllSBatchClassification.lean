import Complete67Classification

/-! # Complete All-`s` 67/67 Batch Classification & Pure-Algebra Shared-Trace Direct Sum

    This module extends the `s = 2` 67/67 classification (`Complete67Classification`) to
    arbitrary batch sizes `s ≥ 2` for `(A₀ x₀, …, A_{s-1} x_{s-1} | A_i ⊕ A_j ∈ L)` over `𝔽₂`,
    using 100% pure-algebra, zero-search proofs:

    1. **Exact All-`s` Characterization of the Diagonal-Sharing Threshold (`3s + 1`):**
       For EVERY `s ≥ 2` and EVERY linear subspace `L ≤ M₂(𝔽₂)` (all 67 subspaces):
         `MC(A₀ x₀, …, A_{s-1} x_{s-1} | A_i ⊕ A_j ∈ L) = 3s + 1`
       if and only if `L` is `(GL₂ × GL₂)`-conjugate into the off-diagonal plane `{a = d = 0}`
       (`exact_batch_mc_eq_3s1_iff`).

    2. **Pure-Algebra Exact Direct-Sum `4s` and Hybrid `(3c + 1) + 4m` for Shared Trace (`O09`):**
       A brand-new 4-gate block-peeling engine (`peel_o09_block_4`, zero search!) eliminates
       private `(b, c)` (`-2` gates) and then peels the residual `(a, x₀, x₁)` block (`-2` gates)
       by guarded first-gate elimination. Instant corollaries:
       * `shared_trace_vec_batch_lower` & `all_6_O09_spaces_batch_lower`:
           exact `MC = 4s` for ALL `s ≥ 0` on all 6 shared-trace hyperplanes (`O09`),
           superseding the 419-tree certificate at `s = 2` with a pure-algebra proof for all `s`.
       * `shared_trace_hybrid_exact`:
           exact `MC(A₀ Y, A₁ x₁, …, Aₘ xₘ | tr(Aᵢ) = tr(A₀)) = (3c + 1) + 4m` for all `c ≥ 1, m ≥ 0`,
           in particular `MC(A B, A' y | tr(A) = tr(A')) = 11` (`shared_trace_2x2_and_vec_exact`).

    3. **Pure-Algebra 3-Gate Peels for `O05` and `O07` (`≥ 3s + 2` for all `s ≥ 2`):**
       * `peel_o05_block_3`: eliminates `(a, b)` (`-2`) + guard `x₁ = 0` + eliminates `x₀` (`-1`),
         lifting `O05ColLower` (`s = 2: MC = 8`) to `3s + 2 ≤ MC ≤ 4s` for all `s ≥ 2` (all 9 spaces).
       * `peel_o07_block_3`: first-gate + guarded elimination (`-3`),
         lifting `O07ColLower` (`s = 2: MC = 8`) to `3s + 2 ≤ MC ≤ 4s` for all `s ≥ 2` (both spaces).

    4. **Sharp 34 / 22 / 11 Trichotomy across All 67 Subspaces (`complete_all_s_67_classification`):**
       * **34 spaces** (`O00 [1], O01 [9], O02 [6], O06 [18]`): exact `3s + 1` for all `s ≥ 1`.
       * **22 spaces** (`O03 [3], O04 [3], O08 [9], O09 [6], O10 [1]`): exact `4s` for all `s ≥ 0`
         (100% pure algebra, zero search!).
       * **11 spaces** (`O05 [9], O07 [2]`): exact `8` at `s = 2`, and `3s + 2 ≤ MC ≤ 4s` for all `s ≥ 2`.

    100% pure-kernel Lean 4 verification: zero `sorry`, zero `native_decide`, standard axioms only. -/
namespace BeyondStrassen.AllSBatchClassification

open BeyondStrassen.Restriction
open BeyondStrassen.Matrix
open BeyondStrassen.ShareUpper
open BeyondStrassen.ShareUpperAll
open BeyondStrassen.TwoByTwoBatchLower
open BeyondStrassen.SharedRowColBatchLower
open BeyondStrassen.SharedTraceColLower
open BeyondStrassen.O07ColLower
open BeyondStrassen.O05ColLower
open BeyondStrassen.Complete67Classification

/-! ### 1. All-`s` Batch Domain, Conjugation Transport, and Universal Bounds -/

/-- Domain for `s` matrix-vector products `(A₀ x₀, …, A_{s-1} x_{s-1})` whose pairwise
    left-matrix differences `A_i ⊕ A_j` all lie in a linear subspace `L ≤ M₂(𝔽₂)`. -/
structure VecBatchDom (L : M → Prop) (s : Nat) where
  A : Fin s → M
  pairDiff : ∀ i j : Fin s, L (addM (A i) (A j))
  x0 : Fin s → Bool
  x1 : Fin s → Bool

/-- Raw Boolean input signals for `VecBatchDom L s`. -/
def vecBatchInputs (L : M → Prop) (s : Nat) : Family (VecBatchDom L s) := fun f =>
  (∃ i : Fin s, MatrixLower.ports (fun z => z.A i) f) ∨
  (∃ i : Fin s, f = (fun z => z.x0 i) ∨ f = (fun z => z.x1 i))

/-- Target output signals `(A_i x_i)` (`2s` Boolean functions) for `VecBatchDom L s`. -/
def vecBatchOutputs (L : M → Prop) (s : Nat) : Family (VecBatchDom L s) := fun f =>
  ∃ i : Fin s,
    f = (fun z => xor ((z.A i).a && z.x0 i) ((z.A i).b && z.x1 i)) ∨
    f = (fun z => xor ((z.A i).c && z.x0 i) ((z.A i).d && z.x1 i))

/-- Exact unrestricted multiplicative complexity `m` for `s` matrix-vector products on `L`. -/
def ExactBatchMC (L : M → Prop) (s m : Nat) : Prop :=
  (∀ {k : Nat}, Program k (vecBatchInputs L s) (vecBatchOutputs L s) → m ≤ k) ∧
  Program m (vecBatchInputs L s) (vecBatchOutputs L s)

private def mulVec (A : M) (v0 v1 : Bool) : Bool × Bool :=
  (xor (A.a && v0) (A.b && v1), xor (A.c && v0) (A.d && v1))

private theorem mulVec_assoc (P A : M) (v0 v1 : Bool) :
    mulVec (multiply P A) v0 v1 = mulVec P (mulVec A v0 v1).1 (mulVec A v0 v1).2 := by
  rcases P with ⟨p0, p1, p2, p3⟩; rcases A with ⟨a0, a1, a2, a3⟩
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;>
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
  cases v0 <;> cases v1 <;> rfl

private theorem mulVec_inv_cancel (P : M) (hP : det P = true) (v0 v1 : Bool) :
    mulVec (adj P) (mulVec P v0 v1).1 (mulVec P v0 v1).2 = (v0, v1) := by
  rcases P with ⟨p0, p1, p2, p3⟩
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;>
    simp [det] at hP <;> cases v0 <;> cases v1 <;> rfl

private theorem mulVec_inv_cancel_r (P : M) (hP : det P = true) (v0 v1 : Bool) :
    mulVec P (mulVec (adj P) v0 v1).1 (mulVec (adj P) v0 v1).2 = (v0, v1) := by
  rcases P with ⟨p0, p1, p2, p3⟩
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;>
    simp [det] at hP <;> cases v0 <;> cases v1 <;> rfl

private theorem mul_add_dist (P Q X Y : M) :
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

private theorem aff_lin2 {X : Type} {B : Family X} (b0 b1 : Bool) {s0 s1 : Signal X}
    (h0 : Aff B s0) (h1 : Aff B s1) :
    Aff B (fun z => xor (b0 && s0 z) (b1 && s1 z)) := by
  cases b0 <;> cases b1
  · simpa using (Aff.konst false (B := B))
  · simpa using h1
  · simpa using h0
  · exact Aff.add h0 h1

/-- **`GL₂ × GL₂` Conjugation Transport for Arbitrary Batch Size `s`:**
    If `P · L₁ · Q ⊆ L₂` with `P, Q ∈ GL₂(𝔽₂)`, then any `k`-gate circuit on `VecBatchDom L₂ s`
    transports to a `k`-gate circuit on `VecBatchDom L₁ s`. -/
theorem vec_batch_conjugate_lower {L1 L2 : M → Prop} (P Q : M)
    (hP : det P = true) (hQ : det Q = true)
    (hmap : ∀ Δ, L1 Δ → L2 (multiply (multiply P Δ) Q))
    {s k : Nat} (p : Program k (vecBatchInputs L2 s) (vecBatchOutputs L2 s)) :
    Program k (vecBatchInputs L1 s) (vecBatchOutputs L1 s) := by
  let emb : VecBatchDom L1 s → VecBatchDom L2 s := fun z =>
    { A := fun i => multiply (multiply P (z.A i)) Q
      pairDiff := fun i j => by
        rw [mul_add_dist]
        exact hmap _ (z.pairDiff i j)
      x0 := fun i => (mulVec (adj Q) (z.x0 i) (z.x1 i)).1
      x1 := fun i => (mulVec (adj Q) (z.x0 i) (z.x1 i)).2 }
  have hp := programPull p emb (C := vecBatchInputs L1 s) (by
    rintro f (⟨i, hA⟩ | ⟨i, rfl | rfl⟩)
    · have hready : MatrixLower.Ready (vecBatchInputs L1 s) (fun z => z.A i) :=
        ⟨.base _ (Or.inl ⟨i, Or.inl rfl⟩),
         .base _ (Or.inl ⟨i, Or.inr (Or.inl rfl)⟩),
         .base _ (Or.inl ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩),
         .base _ (Or.inl ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩)⟩
      have hR := (hready.left P).right Q
      rcases hA with rfl | rfl | rfl | rfl
      · exact hR.a
      · exact hR.b
      · exact hR.c
      · exact hR.d
    · exact aff_lin2 (adj Q).a (adj Q).b
        (.base _ (Or.inr ⟨i, Or.inl rfl⟩)) (.base _ (Or.inr ⟨i, Or.inr rfl⟩))
    · exact aff_lin2 (adj Q).c (adj Q).d
        (.base _ (Or.inr ⟨i, Or.inl rfl⟩)) (.base _ (Or.inr ⟨i, Or.inr rfl⟩)))
  apply decode hp
  have hmul : ∀ (z : VecBatchDom L1 s) (i : Fin s),
      mulVec ((emb z).A i) ((emb z).x0 i) ((emb z).x1 i) =
      mulVec P (mulVec (z.A i) (z.x0 i) (z.x1 i)).1 (mulVec (z.A i) (z.x0 i) (z.x1 i)).2 := by
    intro z i
    dsimp only [emb]
    rw [mulVec_assoc, mulVec_assoc, mulVec_inv_cancel_r Q hQ]
  rintro f ⟨i, rfl | rfl⟩
  · have hp0 : Aff (image emb (vecBatchOutputs L2 s))
        (fun z => (mulVec ((emb z).A i) ((emb z).x0 i) ((emb z).x1 i)).1) :=
      .base _ ⟨_, ⟨i, Or.inl rfl⟩, rfl⟩
    have hp1 : Aff (image emb (vecBatchOutputs L2 s))
        (fun z => (mulVec ((emb z).A i) ((emb z).x0 i) ((emb z).x1 i)).2) :=
      .base _ ⟨_, ⟨i, Or.inr rfl⟩, rfl⟩
    have h := aff_lin2 (adj P).a (adj P).b hp0 hp1
    have hEq : (fun z : VecBatchDom L1 s =>
        xor ((adj P).a && (mulVec ((emb z).A i) ((emb z).x0 i) ((emb z).x1 i)).1)
            ((adj P).b && (mulVec ((emb z).A i) ((emb z).x0 i) ((emb z).x1 i)).2)) =
      (fun z : VecBatchDom L1 s => xor ((z.A i).a && z.x0 i) ((z.A i).b && z.x1 i)) := by
      funext z
      have hc := congrArg Prod.fst
        (mulVec_inv_cancel P hP (mulVec (z.A i) (z.x0 i) (z.x1 i)).1
                                (mulVec (z.A i) (z.x0 i) (z.x1 i)).2)
      rw [← hmul z i] at hc
      exact hc
    rw [hEq] at h; exact h
  · have hp0 : Aff (image emb (vecBatchOutputs L2 s))
        (fun z => (mulVec ((emb z).A i) ((emb z).x0 i) ((emb z).x1 i)).1) :=
      .base _ ⟨_, ⟨i, Or.inl rfl⟩, rfl⟩
    have hp1 : Aff (image emb (vecBatchOutputs L2 s))
        (fun z => (mulVec ((emb z).A i) ((emb z).x0 i) ((emb z).x1 i)).2) :=
      .base _ ⟨_, ⟨i, Or.inr rfl⟩, rfl⟩
    have h := aff_lin2 (adj P).c (adj P).d hp0 hp1
    have hEq : (fun z : VecBatchDom L1 s =>
        xor ((adj P).c && (mulVec ((emb z).A i) ((emb z).x0 i) ((emb z).x1 i)).1)
            ((adj P).d && (mulVec ((emb z).A i) ((emb z).x0 i) ((emb z).x1 i)).2)) =
      (fun z : VecBatchDom L1 s => xor ((z.A i).c && z.x0 i) ((z.A i).d && z.x1 i)) := by
      funext z
      have hc := congrArg Prod.snd
        (mulVec_inv_cancel P hP (mulVec (z.A i) (z.x0 i) (z.x1 i)).1
                                (mulVec (z.A i) (z.x0 i) (z.x1 i)).2)
      rw [← hmul z i] at hc
      exact hc
    rw [hEq] at h; exact h

private theorem single_vec_upper_4 {X : Type} {K : Family X}
    {a b c d x0 x1 : Signal X}
    (ha : Aff K a) (hb : Aff K b) (hc : Aff K c) (hd : Aff K d)
    (hx0 : Aff K x0) (hx1 : Aff K x1) :
    Program 4 K (fun f =>
      f = (fun z => xor (a z && x0 z) (b z && x1 z)) ∨
      f = (fun z => xor (c z && x0 z) (d z && x1 z))) := by
  refine .gate ha hx0
    (.gate (weaken hb) (weaken hx1)
      (.gate (weaken (weaken hc)) (weaken (weaken hx0))
        (.gate (weaken (weaken (weaken hd))) (weaken (weaken (weaken hx1)))
          (.done ?_))))
  rintro f (rfl | rfl)
  · exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
               (.base _ (Or.inl (Or.inl (Or.inr rfl))))
  · exact .add (.base _ (Or.inl (Or.inr rfl)))
               (.base _ (Or.inr rfl))

/-- Trivial `4s`-gate upper bound for `VecBatchDom L s` on EVERY `L : M → Prop` and EVERY `s`. -/
theorem all_subspaces_batch_upper_4s (L : M → Prop) (s : Nat) :
    Program (4 * s) (vecBatchInputs L s) (vecBatchOutputs L s) := by
  induction s with
  | zero => exact .done (fun _ ⟨i, _⟩ => i.elim0)
  | succ s ih =>
    let proj : VecBatchDom L (s + 1) → VecBatchDom L s := fun z =>
      { A := fun i => z.A i.castSucc
        pairDiff := fun i j => z.pairDiff i.castSucc j.castSucc
        x0 := fun i => z.x0 i.castSucc
        x1 := fun i => z.x1 i.castSucc }
    have pPrev : Program (4 * s) (vecBatchInputs L (s + 1))
        (fun f => ∃ i : Fin s,
          f = (fun z => xor ((z.A i.castSucc).a && z.x0 i.castSucc) ((z.A i.castSucc).b && z.x1 i.castSucc)) ∨
          f = (fun z => xor ((z.A i.castSucc).c && z.x0 i.castSucc) ((z.A i.castSucc).d && z.x1 i.castSucc))) := by
      have hp := programPull ih proj (C := vecBatchInputs L (s + 1)) (by
        rintro f (⟨i, hA⟩ | ⟨i, rfl | rfl⟩)
        · rcases hA with rfl | rfl | rfl | rfl
          · exact .base _ (Or.inl ⟨i.castSucc, Or.inl rfl⟩)
          · exact .base _ (Or.inl ⟨i.castSucc, Or.inr (Or.inl rfl)⟩)
          · exact .base _ (Or.inl ⟨i.castSucc, Or.inr (Or.inr (Or.inl rfl))⟩)
          · exact .base _ (Or.inl ⟨i.castSucc, Or.inr (Or.inr (Or.inr rfl))⟩)
        · exact .base _ (Or.inr ⟨i.castSucc, Or.inl rfl⟩)
        · exact .base _ (Or.inr ⟨i.castSucc, Or.inr rfl⟩))
      apply decode hp
      rintro f ⟨i, rfl | rfl⟩
      · exact .base _ ⟨_, ⟨i, Or.inl rfl⟩, rfl⟩
      · exact .base _ ⟨_, ⟨i, Or.inr rfl⟩, rfl⟩
    have pLast : Program 4 (vecBatchInputs L (s + 1))
        (fun f =>
          f = (fun z => xor ((z.A (Fin.last s)).a && z.x0 (Fin.last s)) ((z.A (Fin.last s)).b && z.x1 (Fin.last s))) ∨
          f = (fun z => xor ((z.A (Fin.last s)).c && z.x0 (Fin.last s)) ((z.A (Fin.last s)).d && z.x1 (Fin.last s)))) :=
      single_vec_upper_4
        (.base _ (Or.inl ⟨Fin.last s, Or.inl rfl⟩))
        (.base _ (Or.inl ⟨Fin.last s, Or.inr (Or.inl rfl)⟩))
        (.base _ (Or.inl ⟨Fin.last s, Or.inr (Or.inr (Or.inl rfl))⟩))
        (.base _ (Or.inl ⟨Fin.last s, Or.inr (Or.inr (Or.inr rfl))⟩))
        (.base _ (Or.inr ⟨Fin.last s, Or.inl rfl⟩))
        (.base _ (Or.inr ⟨Fin.last s, Or.inr rfl⟩))
    have hjoin := CopyUpper.join pPrev pLast
    have heq : 4 * s + 4 = 4 * (s + 1) := by omega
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

/-- Explicit `(3s + 1)`-gate XOR–AND circuit on the canonical off-diagonal plane
    `offDiagPlane = {Δ : a = d = 0}` for EVERY `s ≥ 1`, via `ShareUpper.batch`. -/
theorem offDiagPlane_batch_upper (s : Nat) (hs : 1 ≤ s) :
    Program (3 * s + 1) (vecBatchInputs offDiagPlane s) (vecBatchOutputs offDiagPlane s) := by
  let i0 : Fin s := ⟨0, hs⟩
  let col (i : Fin s) : Column (VecBatchDom offDiagPlane s) :=
    { b := fun z => (z.A i).b, c := fun z => (z.A i).c,
      u := fun z => z.x0 i, v := fun z => z.x1 i }
  let cols : List (Column (VecBatchDom offDiagPlane s)) := (List.finRange s).map col
  have hlen : cols.length = s := by simp [cols]
  have ha : Aff (vecBatchInputs offDiagPlane s) (fun z => (z.A i0).a) :=
    .base _ (Or.inl ⟨i0, Or.inl rfl⟩)
  have hd : Aff (vecBatchInputs offDiagPlane s) (fun z => (z.A i0).d) :=
    .base _ (Or.inl ⟨i0, Or.inr (Or.inr (Or.inr rfl))⟩)
  have hp := ShareUpper.batch ha hd cols (by
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact ⟨.base _ (Or.inl ⟨i, Or.inr (Or.inl rfl)⟩),
           .base _ (Or.inl ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩),
           .base _ (Or.inr ⟨i, Or.inl rfl⟩),
           .base _ (Or.inr ⟨i, Or.inr rfl⟩)⟩)
  rw [hlen] at hp
  have hxor_eq : ∀ x y : Bool, xor x y = false → x = y := by decide
  apply decode hp
  rintro f ⟨i, rfl | rfl⟩
  · refine .base _ ⟨col i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, Or.inl ?_⟩
    funext z
    have haEq : (z.A i0).a = (z.A i).a := hxor_eq _ _ (z.pairDiff i0 i).1
    simp only [top, plus, mul, col, haEq]
  · refine .base _ ⟨col i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, Or.inr ?_⟩
    funext z
    have hdEq : (z.A i0).d = (z.A i).d := hxor_eq _ _ (z.pairDiff i0 i).2
    simp only [bot, plus, mul, col, hdEq]

/-- Any `L` that is `(GL₂ × GL₂)`-conjugate into `offDiagPlane` admits a `(3s + 1)`-gate circuit
    for EVERY `s ≥ 1`. -/
theorem off_diag_conjugate_batch_upper (L : M → Prop) (h : OffDiagConjugate L)
    (s : Nat) (hs : 1 ≤ s) :
    Program (3 * s + 1) (vecBatchInputs L s) (vecBatchOutputs L s) := by
  obtain ⟨P, Q, hP, hQ, hsub⟩ := h
  exact vec_batch_conjugate_lower P Q hP hQ hsub (offDiagPlane_batch_upper s hs)

/-- Universal lower bound `3s + 1 ≤ k` for EVERY `L` containing `0` and EVERY `s ≥ 1`
    (specializing `A_i = A` embeds `⟨2, 2, s⟩` into `VecBatchDom L s`). -/
theorem all_subspaces_batch_lower_ge_3s1 (L : M → Prop) (h0 : L Matrix.zero)
    (s : Nat) (hs : 1 ≤ s)
    {k : Nat} (p : Program k (vecBatchInputs L s) (vecBatchOutputs L s)) :
    3 * s + 1 ≤ k := by
  have hself : ∀ A : M, addM A A = Matrix.zero := fun ⟨a, b, c, d⟩ => by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  let emb : RectDom s → VecBatchDom L s := fun z =>
    { A := fun _ => z.1
      pairDiff := fun _ _ => by rw [hself]; exact h0
      x0 := z.2.1
      x1 := z.2.2 }
  have hp := programPull p emb (C := rectInputs s) (by
    rintro f (⟨i, hA⟩ | ⟨i, rfl | rfl⟩)
    · rcases hA with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inl rfl)
      · exact .base _ (Or.inr (Or.inl rfl))
      · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))))))
  exact two_by_two_batch_lower (c := s) hs (by
    apply decode hp
    rintro f (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact .base _ ⟨_, ⟨i, Or.inl rfl⟩, rfl⟩
    · exact .base _ ⟨_, ⟨i, Or.inr rfl⟩, rfl⟩)

/-! ### 2. Reusable `PrivateVariables` Peeling Combinators -/

private theorem pv_add_xor_output {D : Type} {k : Nat} {B : (D → Bool) → Prop}
    {f g : D → Bool} {outs : List (D → Bool)}
    (hf : f ∈ outs) (hg : g ∈ outs)
    (p : PrivateVariables.Program k B outs) :
    PrivateVariables.Program k B ((fun d => xor (f d) (g d)) :: outs) := by
  induction p with
  | done hd =>
    exact .done (fun h hh => by
      rcases List.mem_cons.mp hh with rfl | hh
      · exact .add (hd f hf) (hd g hg)
      · exact hd h hh)
  | gate h1 h2 _ ih => exact .gate h1 h2 (ih hf hg)

private theorem const_or_surj {U : Type} (u0 : U) (f : U → Bool) :
    (∃ c : Bool, ∀ u : U, f u = c) ∨ (∀ b : Bool, ∃ u : U, f u = b) := by
  by_cases h : ∀ u : U, f u = f u0
  · exact Or.inl ⟨f u0, h⟩
  · right
    have ⟨u1, hu1⟩ : ∃ u : U, f u ≠ f u0 := Classical.not_forall.mp h
    intro b
    cases hb0 : f u0 <;> cases b
    · exact ⟨u0, hb0⟩
    · exact ⟨u1, by cases hb1 : f u1 <;> simp_all⟩
    · exact ⟨u1, by cases hb1 : f u1 <;> simp_all⟩
    · exact ⟨u0, hb0⟩

private theorem surj_or_surj {U : Type} (u0 : U) (f g : U → Bool)
    (hxor : ∀ b : Bool, ∃ u : U, xor (f u) (g u) = b) :
    (∀ b : Bool, ∃ u : U, f u = b) ∨ (∀ b : Bool, ∃ u : U, g u = b) := by
  rcases const_or_surj u0 f with ⟨cf, hcf⟩ | hf
  · rcases const_or_surj u0 g with ⟨cg, hcg⟩ | hg
    · exfalso
      obtain ⟨u, hu⟩ := hxor (!(xor cf cg))
      rw [hcf u, hcg u] at hu
      cases xor cf cg <;> simp at hu
    · exact Or.inr hg
  · exact Or.inl hf

private theorem surj_bits1 {U : Type} (s : U → Bool) (hs : ∀ b : Bool, ∃ u : U, s u = b) :
    ∀ t : PrivateVariables.Bits 1, ∃ u : U, (s u, ()) = t := by
  rintro ⟨b, ⟨⟩⟩
  obtain ⟨u, hu⟩ := hs b
  exact ⟨u, by simp [hu]⟩

private theorem pv_kill_one_section {U : Type} {n r : Nat} {K : (U → Bool) → Prop}
    {gate y0 y1 : U × PrivateVariables.Bits n → Bool}
    {rest : List (U → Bool)}
    (emb : U × PrivateVariables.Bits 1 → U × PrivateVariables.Bits n)
    (hemb_fst : ∀ z, (emb z).1 = z.1)
    (move : ∀ h, PrivateVariables.Mixed n K h →
      PrivateVariables.Aff (PrivateVariables.Mixed 1 K) (PrivateVariables.pull emb h))
    (hgate : PrivateVariables.Aff (PrivateVariables.Mixed 1 K) (PrivateVariables.pull emb gate))
    (tail : PrivateVariables.Program r
      (fun h => PrivateVariables.Mixed n K h ∨ h = gate)
      (y0 :: y1 :: rest.map (fun g p => g p.1)))
    (b s : U → Bool) (hs : ∀ c : Bool, ∃ u : U, s u = c)
    (htgt :
      (PrivateVariables.pull emb y0 =
        fun z => PrivateVariables.target 1 b (fun u => (s u, ())) z.1 z.2) ∨
      (PrivateVariables.pull emb y1 =
        fun z => PrivateVariables.target 1 b (fun u => (s u, ())) z.1 z.2)) :
    ∃ r', r = 1 + r' ∧ PrivateVariables.Program r' K rest := by
  have p1 : PrivateVariables.Program r (PrivateVariables.Mixed 1 K)
      ((y0 :: y1 :: rest.map (fun g p => g p.1)).map (PrivateVariables.pull emb)) := by
    apply tail.transport
    rintro h (hh | rfl)
    · exact move h hh
    · exact hgate
  have hmem : (fun z : U × PrivateVariables.Bits 1 =>
      PrivateVariables.target 1 b (fun u => (s u, ())) z.1 z.2) ∈
      (y0 :: y1 :: rest.map (fun g p => g p.1)).map (PrivateVariables.pull emb) := by
    rcases htgt with h0 | h1
    · rw [← h0]; exact List.Mem.head _
    · rw [← h1]; exact List.Mem.tail _ (List.Mem.head _)
  obtain ⟨r', v, hr', p2⟩ := PrivateVariables.eliminate_section r 1 K b
    (fun u => (s u, ())) (surj_bits1 s hs) _ hmem p1
  refine ⟨r', hr', p2.outputs (fun g hg => ?_)⟩
  apply List.mem_map.mpr
  refine ⟨fun z => g z.1, ?_, funext fun u => rfl⟩
  apply List.Mem.tail; apply List.Mem.tail
  apply List.mem_map.mpr
  exact ⟨fun p => g p.1, List.mem_map.mpr ⟨g, hg, rfl⟩,
    funext fun z => by simp [PrivateVariables.pull, hemb_fst]⟩

private theorem pv_kill_one_section_ext {U : Type} {n r : Nat} {K : (U → Bool) → Prop}
    {K' : (U × Bool → Bool) → Prop}
    (hK'_set0 : ∀ h, K' h → PrivateVariables.Aff K (PrivateVariables.pull (fun u => (u, false)) h))
    {gate y0 y1 : U × PrivateVariables.Bits n → Bool}
    {rest : List (U → Bool)}
    (emb : (U × Bool) × PrivateVariables.Bits 1 → U × PrivateVariables.Bits n)
    (hemb_fst : ∀ z, (emb z).1 = z.1.1)
    (move : ∀ h, PrivateVariables.Mixed n K h →
      PrivateVariables.Aff (PrivateVariables.Mixed 1 K') (PrivateVariables.pull emb h))
    (hgate : PrivateVariables.Aff (PrivateVariables.Mixed 1 K') (PrivateVariables.pull emb gate))
    (tail : PrivateVariables.Program r
      (fun h => PrivateVariables.Mixed n K h ∨ h = gate)
      (y0 :: y1 :: rest.map (fun g p => g p.1)))
    (b s : U × Bool → Bool) (hs : ∀ c : Bool, ∃ u : U × Bool, s u = c)
    (htgt :
      (PrivateVariables.pull emb y0 =
        fun z => PrivateVariables.target 1 b (fun u => (s u, ())) z.1 z.2) ∨
      (PrivateVariables.pull emb y1 =
        fun z => PrivateVariables.target 1 b (fun u => (s u, ())) z.1 z.2)) :
    ∃ r', r = 1 + r' ∧ PrivateVariables.Program r' K rest := by
  have p1 : PrivateVariables.Program r (PrivateVariables.Mixed 1 K')
      ((y0 :: y1 :: rest.map (fun g p => g p.1)).map (PrivateVariables.pull emb)) := by
    apply tail.transport
    rintro h (hh | rfl)
    · exact move h hh
    · exact hgate
  have hmem : (fun z : (U × Bool) × PrivateVariables.Bits 1 =>
      PrivateVariables.target 1 b (fun u => (s u, ())) z.1 z.2) ∈
      (y0 :: y1 :: rest.map (fun g p => g p.1)).map (PrivateVariables.pull emb) := by
    rcases htgt with h0 | h1
    · rw [← h0]; exact List.Mem.head _
    · rw [← h1]; exact List.Mem.tail _ (List.Mem.head _)
  obtain ⟨r', v, hr', p2⟩ := PrivateVariables.eliminate_section r 1 K' b
    (fun u => (s u, ())) (surj_bits1 s hs) _ hmem p1
  have p3 := p2.transport hK'_set0
  refine ⟨r', hr', p3.outputs (fun g hg => ?_)⟩
  apply List.mem_map.mpr
  refine ⟨fun uz : U × Bool => g uz.1, ?_, funext fun u => rfl⟩
  apply List.mem_map.mpr
  refine ⟨fun z : (U × Bool) × PrivateVariables.Bits 1 => g z.1.1, ?_, funext fun uz => rfl⟩
  apply List.Mem.tail; apply List.Mem.tail
  apply List.mem_map.mpr
  exact ⟨fun p => g p.1, List.mem_map.mpr ⟨g, hg, rfl⟩,
    funext fun z => by simp [PrivateVariables.pull, hemb_fst]⟩

private theorem pv_aff_scale {D : Type} {B : (D → Bool) → Prop} (c : Bool) {f : D → Bool}
    (hf : PrivateVariables.Aff B f) :
    PrivateVariables.Aff B (fun d => c && f d) := by
  cases c
  · simpa using (PrivateVariables.Aff.const false (B := B))
  · simpa using hf

private theorem pv_aff_pull_mix3 {U : Type} {K : (U → Bool) → Prop}
    (emb : U × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 3)
    (a_pub x0_pub x1_pub : U → Bool)
    (ha_pub : PrivateVariables.Aff K a_pub)
    (hx0_pub : PrivateVariables.Aff K x0_pub)
    (hx1_pub : PrivateVariables.Aff K x1_pub)
    (α_v ξ0_v ξ1_v : Bool)
    (hemb : ∀ u v, emb (u, (v, ())) =
      (u, (xor (a_pub u) (α_v && v),
           xor (x0_pub u) (ξ0_v && v),
           xor (x1_pub u) (ξ1_v && v), ()))) :
    ∀ h, PrivateVariables.Mixed 3 K h →
      PrivateVariables.Aff (PrivateVariables.Mixed 1 K) (PrivateVariables.pull emb h) := by
  rintro h ⟨e, ⟨m0, m1, m2, ⟨⟩⟩, he, rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨fun u => xor (e u) (xor (m0 && a_pub u) (xor (m1 && x0_pub u) (m2 && x1_pub u))),
          (xor (m0 && α_v) (xor (m1 && ξ0_v) (m2 && ξ1_v)), ()),
          .add he (.add (pv_aff_scale m0 ha_pub) (.add (pv_aff_scale m1 hx0_pub) (pv_aff_scale m2 hx1_pub))),
          ?_⟩
  funext ⟨u, ⟨v, ⟨⟩⟩⟩
  simp only [PrivateVariables.pull, hemb, PrivateVariables.mix, PrivateVariables.dot, Bool.xor_false]
  generalize e u = eu; generalize a_pub u = ap; generalize x0_pub u = xp; generalize x1_pub u = yp
  cases eu <;> cases ap <;> cases xp <;> cases yp <;>
  cases m0 <;> cases m1 <;> cases m2 <;> cases α_v <;> cases ξ0_v <;> cases ξ1_v <;> cases v <;> rfl

/-! ### 3. Pure-Algebra Exact `4s` and Hybrid `(3c + 1) + 4m` for Shared Trace (`O09`) -/

/-- Helper for `peel_G_block`: kills 1 gate in `tail` whenever one operand `L = f(u) ⊕ w · (a, x0, x1)`
    of the first gate has `w ∉ {(0,0,0), (0,1,1)}`. -/
private theorem peel_G_good_operand {U : Type} {r : Nat} {K : (U → Bool) → Prop}
    (t : U → Bool) (ht : ∀ b : Bool, ∃ u : U, t u = b)
    (rest : List (U → Bool))
    (y0' y1' : U × PrivateVariables.Bits 3 → Bool)
    (hy0 : ∀ (u : U) (a x0 : Bool), y0' (u, (a, x0, false, ())) = (a && x0))
    (hy1 : ∀ (u : U) (a x1 : Bool), y1' (u, (a, false, x1, ())) = (xor a (t u) && x1))
    (f : U → Bool) (hfK : PrivateVariables.Aff K f)
    (α ξ0 ξ1 : Bool) (hgood : ¬ (α = false ∧ ξ0 = false ∧ ξ1 = false))
    (hnot011 : ¬ (α = false ∧ ξ0 = true ∧ ξ1 = true))
    (L2 : U × PrivateVariables.Bits 3 → Bool) (hL2 : PrivateVariables.Mixed 3 K L2)
    (tail : PrivateVariables.Program r
      (fun h => PrivateVariables.Mixed 3 K h ∨
        h = fun p => PrivateVariables.mix 3 f (α, ξ0, ξ1, ()) p && L2 p)
      (y0' :: y1' :: rest.map (fun g p => g p.1))) :
    ∃ r', r = 1 + r' ∧ PrivateVariables.Program r' K rest := by
  obtain ⟨u0, _⟩ := ht false
  cases α <;> cases ξ0 <;> cases ξ1
  · exact absurd ⟨rfl, rfl, rfl⟩ hgood
  · -- (0, 0, 1): L1 = f(u) ⊕ x1
    rcases const_or_surj u0 f with ⟨c, hfc⟩ | hfSurj
    · -- f ≡ c: set x1 := false, keep (u, x0) public, a private
      let K' : (U × Bool → Bool) → Prop := fun h =>
        (∃ g, K g ∧ h = fun uz => g uz.1) ∨ h = Prod.snd
      let emb : (U × Bool) × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 3 :=
        fun ⟨⟨u, x0⟩, ⟨a, ()⟩⟩ => (u, (a, x0, false, ()))
      have hmove : ∀ h, PrivateVariables.Mixed 3 K h →
          PrivateVariables.Aff (PrivateVariables.Mixed 1 K') (PrivateVariables.pull emb h) := by
        rintro h ⟨e, ⟨m0, m1, m2, ⟨⟩⟩, he, rfl⟩
        apply PrivateVariables.Aff.signal
        refine ⟨fun uz => xor (e uz.1) (m1 && uz.2), (m0, ()),
          .add (he.transport (fun g hg => .signal (Or.inl ⟨g, hg, rfl⟩)))
               (pv_aff_scale m1 (.signal (Or.inr rfl))), ?_⟩
        funext ⟨⟨u, x0⟩, ⟨a, ()⟩⟩
        simp only [PrivateVariables.pull, emb, PrivateVariables.mix, PrivateVariables.dot,
          Bool.and_false, Bool.xor_false]
        generalize e u = eu; cases eu <;> cases m0 <;> cases m1 <;> cases a <;> cases x0 <;> rfl
      refine pv_kill_one_section_ext (K' := K')
        (fun h hh => by
          rcases hh with ⟨g, hg, rfl⟩ | rfl
          · exact .signal hg
          · exact .const false)
        emb (fun _ => rfl) hmove ?_ tail (fun _ => false) Prod.snd
        (fun b => ⟨(u0, b), rfl⟩) (Or.inl ?_)
      · have hL1 : PrivateVariables.pull emb (PrivateVariables.mix 3 f (false, false, true, ())) =
            fun _ => c := by
          funext ⟨⟨u, x0⟩, ⟨a, ()⟩⟩
          simp [PrivateVariables.pull, emb, PrivateVariables.mix, PrivateVariables.dot, hfc u]
        have hEq : PrivateVariables.pull emb
            (fun p => PrivateVariables.mix 3 f (false, false, true, ()) p && L2 p) =
            fun z => c && PrivateVariables.pull emb L2 z := by
          funext z
          change (PrivateVariables.pull emb (PrivateVariables.mix 3 f (false, false, true, ())) z &&
                  PrivateVariables.pull emb L2 z) = _
          rw [hL1]
        rw [hEq]; exact pv_aff_scale c (hmove L2 hL2)
      · funext ⟨⟨u, x0⟩, ⟨a, ()⟩⟩
        simp [PrivateVariables.pull, emb, hy0, PrivateVariables.target, PrivateVariables.dot, Bool.and_comm]
    · -- f surjective: set x0 := false, x1 := f(u), a private
      let emb : U × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 3 :=
        fun ⟨u, ⟨a, ()⟩⟩ => (u, (a, false, f u, ()))
      refine pv_kill_one_section emb (fun _ => rfl)
        (pv_aff_pull_mix3 emb (fun _ => false) (fun _ => false) f
          (.const false) (.const false) hfK true false false (fun _ _ => by simp [emb]))
        (?_) tail (fun u => t u && f u) f hfSurj (Or.inr ?_)
      · have hEq : PrivateVariables.pull emb
            (fun p => PrivateVariables.mix 3 f (false, false, true, ()) p && L2 p) =
            fun _ => false := by
          funext ⟨u, ⟨a, ()⟩⟩
          simp [PrivateVariables.pull, emb, PrivateVariables.mix, PrivateVariables.dot]
        rw [hEq]; exact .const false
      · funext ⟨u, ⟨a, ()⟩⟩
        simp only [PrivateVariables.pull, emb, hy1, PrivateVariables.target, PrivateVariables.dot, Bool.xor_false]
        cases a <;> cases t u <;> cases f u <;> rfl
  · -- (0, 1, 0): L1 = f(u) ⊕ x0
    rcases const_or_surj u0 f with ⟨c, hfc⟩ | hfSurj
    · -- f ≡ c: set x0 := false, keep (u, x1) public, a private
      let K' : (U × Bool → Bool) → Prop := fun h =>
        (∃ g, K g ∧ h = fun uz => g uz.1) ∨ h = Prod.snd
      let emb : (U × Bool) × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 3 :=
        fun ⟨⟨u, x1⟩, ⟨a, ()⟩⟩ => (u, (a, false, x1, ()))
      have hmove : ∀ h, PrivateVariables.Mixed 3 K h →
          PrivateVariables.Aff (PrivateVariables.Mixed 1 K') (PrivateVariables.pull emb h) := by
        rintro h ⟨e, ⟨m0, m1, m2, ⟨⟩⟩, he, rfl⟩
        apply PrivateVariables.Aff.signal
        refine ⟨fun uz => xor (e uz.1) (m2 && uz.2), (m0, ()),
          .add (he.transport (fun g hg => .signal (Or.inl ⟨g, hg, rfl⟩)))
               (pv_aff_scale m2 (.signal (Or.inr rfl))), ?_⟩
        funext ⟨⟨u, x1⟩, ⟨a, ()⟩⟩
        simp only [PrivateVariables.pull, emb, PrivateVariables.mix, PrivateVariables.dot,
          Bool.and_false, Bool.xor_false]
        generalize e u = eu; cases eu <;> cases m0 <;> cases m2 <;> cases a <;> cases x1 <;> rfl
      refine pv_kill_one_section_ext (K' := K')
        (fun h hh => by
          rcases hh with ⟨g, hg, rfl⟩ | rfl
          · exact .signal hg
          · exact .const false)
        emb (fun _ => rfl) hmove ?_ tail (fun uz => t uz.1 && uz.2) Prod.snd
        (fun b => ⟨(u0, b), rfl⟩) (Or.inr ?_)
      · have hL1 : PrivateVariables.pull emb (PrivateVariables.mix 3 f (false, true, false, ())) =
            fun _ => c := by
          funext ⟨⟨u, x1⟩, ⟨a, ()⟩⟩
          simp [PrivateVariables.pull, emb, PrivateVariables.mix, PrivateVariables.dot, hfc u]
        have hEq : PrivateVariables.pull emb
            (fun p => PrivateVariables.mix 3 f (false, true, false, ()) p && L2 p) =
            fun z => c && PrivateVariables.pull emb L2 z := by
          funext z
          change (PrivateVariables.pull emb (PrivateVariables.mix 3 f (false, true, false, ())) z &&
                  PrivateVariables.pull emb L2 z) = _
          rw [hL1]
        rw [hEq]; exact pv_aff_scale c (hmove L2 hL2)
      · funext ⟨⟨u, x1⟩, ⟨a, ()⟩⟩
        simp only [PrivateVariables.pull, emb, hy1, PrivateVariables.target, PrivateVariables.dot, Bool.xor_false]
        cases a <;> cases t u <;> cases x1 <;> rfl
    · -- f surjective: set x0 := f(u), x1 := false, a private
      let emb : U × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 3 :=
        fun ⟨u, ⟨a, ()⟩⟩ => (u, (a, f u, false, ()))
      refine pv_kill_one_section emb (fun _ => rfl)
        (pv_aff_pull_mix3 emb (fun _ => false) f (fun _ => false)
          (.const false) hfK (.const false) true false false (fun _ _ => by simp [emb]))
        (?_) tail (fun _ => false) f hfSurj (Or.inl ?_)
      · have hEq : PrivateVariables.pull emb
            (fun p => PrivateVariables.mix 3 f (false, true, false, ()) p && L2 p) =
            fun _ => false := by
          funext ⟨u, ⟨a, ()⟩⟩
          simp [PrivateVariables.pull, emb, PrivateVariables.mix, PrivateVariables.dot]
        rw [hEq]; exact .const false
      · funext ⟨u, ⟨a, ()⟩⟩
        simp [PrivateVariables.pull, emb, hy0, PrivateVariables.target, PrivateVariables.dot, Bool.and_comm]
  · exact absurd ⟨rfl, rfl, rfl⟩ hnot011
  · -- (1, 0, 0): L1 = f(u) ⊕ a
    rcases const_or_surj u0 f with ⟨c, hfc⟩ | hfSurj
    · -- f ≡ c: a := c, x0 := false, x1 private → y1' = (c ⊕ t u) && x1
      let emb : U × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 3 :=
        fun ⟨u, ⟨x1, ()⟩⟩ => (u, (c, false, x1, ()))
      refine pv_kill_one_section emb (fun _ => rfl)
        (pv_aff_pull_mix3 emb (fun _ => c) (fun _ => false) (fun _ => false)
          (.const c) (.const false) (.const false) false false true (fun _ _ => by simp [emb]))
        (?_) tail (fun _ => false) (fun u => xor c (t u))
        (fun b => by obtain ⟨u, hu⟩ := ht (xor c b); exact ⟨u, by rw [hu]; cases c <;> cases b <;> rfl⟩)
        (Or.inr ?_)
      · have hEq : PrivateVariables.pull emb
            (fun p => PrivateVariables.mix 3 f (true, false, false, ()) p && L2 p) =
            fun _ => false := by
          funext ⟨u, ⟨x1, ()⟩⟩
          simp [PrivateVariables.pull, emb, PrivateVariables.mix, PrivateVariables.dot, hfc u]
        rw [hEq]; exact .const false
      · funext ⟨u, ⟨x1, ()⟩⟩
        simp [PrivateVariables.pull, emb, hy1, PrivateVariables.target, PrivateVariables.dot]
    · -- f surjective: a := f(u), x1 := false, x0 private → y0' = f u && x0
      let emb : U × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 3 :=
        fun ⟨u, ⟨x0, ()⟩⟩ => (u, (f u, x0, false, ()))
      refine pv_kill_one_section emb (fun _ => rfl)
        (pv_aff_pull_mix3 emb f (fun _ => false) (fun _ => false)
          hfK (.const false) (.const false) false true false (fun _ _ => by simp [emb]))
        (?_) tail (fun _ => false) f hfSurj (Or.inl ?_)
      · have hEq : PrivateVariables.pull emb
            (fun p => PrivateVariables.mix 3 f (true, false, false, ()) p && L2 p) =
            fun _ => false := by
          funext ⟨u, ⟨x0, ()⟩⟩
          simp [PrivateVariables.pull, emb, PrivateVariables.mix, PrivateVariables.dot]
        rw [hEq]; exact .const false
      · funext ⟨u, ⟨x0, ()⟩⟩
        simp [PrivateVariables.pull, emb, hy0, PrivateVariables.target, PrivateVariables.dot]
  · -- (1, 0, 1): L1 = f(u) ⊕ a ⊕ x1
    rcases const_or_surj u0 f with ⟨c, hfc⟩ | hfSurj
    · -- f ≡ c: a := c ⊕ x1, x0 := false, x1 private → y1' = ((c ⊕ x1) ⊕ t u) && x1 = (true ⊕ c ⊕ t u) && x1
      let emb : U × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 3 :=
        fun ⟨u, ⟨x1, ()⟩⟩ => (u, (xor c x1, false, x1, ()))
      refine pv_kill_one_section emb (fun _ => rfl)
        (pv_aff_pull_mix3 emb (fun _ => c) (fun _ => false) (fun _ => false)
          (.const c) (.const false) (.const false) true false true (fun _ _ => by simp [emb]))
        (?_) tail (fun _ => false) (fun u => xor (xor true c) (t u))
        (fun b => by
          obtain ⟨u, hu⟩ := ht (xor (xor true c) b)
          exact ⟨u, by rw [hu]; cases c <;> cases b <;> rfl⟩)
        (Or.inr ?_)
      · have hEq : PrivateVariables.pull emb
            (fun p => PrivateVariables.mix 3 f (true, false, true, ()) p && L2 p) =
            fun _ => false := by
          funext ⟨u, ⟨x1, ()⟩⟩
          simp only [PrivateVariables.pull, emb, PrivateVariables.mix, PrivateVariables.dot,
            hfc u, Bool.true_and, Bool.false_and, Bool.xor_false, Bool.false_xor]
          cases c <;> cases x1 <;> rfl
        rw [hEq]; exact .const false
      · funext ⟨u, ⟨x1, ()⟩⟩
        simp only [PrivateVariables.pull, emb, hy1, PrivateVariables.target, PrivateVariables.dot,
          Bool.xor_false, Bool.false_xor]
        cases c <;> cases t u <;> cases x1 <;> rfl
    · -- f surjective: a := f(u), x1 := false, x0 private → y0' = f u && x0
      let emb : U × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 3 :=
        fun ⟨u, ⟨x0, ()⟩⟩ => (u, (f u, x0, false, ()))
      refine pv_kill_one_section emb (fun _ => rfl)
        (pv_aff_pull_mix3 emb f (fun _ => false) (fun _ => false)
          hfK (.const false) (.const false) false true false (fun _ _ => by simp [emb]))
        (?_) tail (fun _ => false) f hfSurj (Or.inl ?_)
      · have hEq : PrivateVariables.pull emb
            (fun p => PrivateVariables.mix 3 f (true, false, true, ()) p && L2 p) =
            fun _ => false := by
          funext ⟨u, ⟨x0, ()⟩⟩
          simp [PrivateVariables.pull, emb, PrivateVariables.mix, PrivateVariables.dot]
        rw [hEq]; exact .const false
      · funext ⟨u, ⟨x0, ()⟩⟩
        simp [PrivateVariables.pull, emb, hy0, PrivateVariables.target, PrivateVariables.dot]
  · -- (1, 1, 0): L1 = f(u) ⊕ a ⊕ x0
    rcases const_or_surj u0 (fun u => xor (f u) (t u)) with ⟨c, hftc⟩ | hftSurj
    · -- f u ⊕ t u ≡ c, so f u = c ⊕ t u: set a := f u ⊕ x0, x1 := false, x0 private → y0' = (true ⊕ f u) && x0
      let emb : U × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 3 :=
        fun ⟨u, ⟨x0, ()⟩⟩ => (u, (xor (f u) x0, x0, false, ()))
      refine pv_kill_one_section emb (fun _ => rfl)
        (pv_aff_pull_mix3 emb f (fun _ => false) (fun _ => false)
          hfK (.const false) (.const false) true true false (fun _ _ => by simp [emb]))
        (?_) tail (fun _ => false) (fun u => xor true (f u))
        (fun b => by
          obtain ⟨u, hu⟩ := ht (xor (xor true c) b)
          have hfu : f u = xor c (t u) := by
            have h := hftc u
            generalize f u = fu at h ⊢; generalize t u = tu at h ⊢
            cases fu <;> cases tu <;> cases c <;> simp_all
          exact ⟨u, by rw [hfu, hu]; cases c <;> cases b <;> rfl⟩)
        (Or.inl ?_)
      · have hEq : PrivateVariables.pull emb
            (fun p => PrivateVariables.mix 3 f (true, true, false, ()) p && L2 p) =
            fun _ => false := by
          funext ⟨u, ⟨x0, ()⟩⟩
          simp only [PrivateVariables.pull, emb, PrivateVariables.mix, PrivateVariables.dot,
            Bool.true_and, Bool.false_and, Bool.xor_false]
          cases f u <;> cases x0 <;> rfl
        rw [hEq]; exact .const false
      · funext ⟨u, ⟨x0, ()⟩⟩
        simp only [PrivateVariables.pull, emb, hy0, PrivateVariables.target, PrivateVariables.dot,
          Bool.xor_false, Bool.false_xor]
        cases f u <;> cases x0 <;> rfl
    · -- f ⊕ t surjective: a := f(u), x0 := false, x1 private → y1' = (f u ⊕ t u) && x1
      let emb : U × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 3 :=
        fun ⟨u, ⟨x1, ()⟩⟩ => (u, (f u, false, x1, ()))
      refine pv_kill_one_section emb (fun _ => rfl)
        (pv_aff_pull_mix3 emb f (fun _ => false) (fun _ => false)
          hfK (.const false) (.const false) false false true (fun _ _ => by simp [emb]))
        (?_) tail (fun _ => false) (fun u => xor (f u) (t u)) hftSurj (Or.inr ?_)
      · have hEq : PrivateVariables.pull emb
            (fun p => PrivateVariables.mix 3 f (true, true, false, ()) p && L2 p) =
            fun _ => false := by
          funext ⟨u, ⟨x1, ()⟩⟩
          simp [PrivateVariables.pull, emb, PrivateVariables.mix, PrivateVariables.dot]
        rw [hEq]; exact .const false
      · funext ⟨u, ⟨x1, ()⟩⟩
        simp [PrivateVariables.pull, emb, hy1, PrivateVariables.target, PrivateVariables.dot]
  · -- (1, 1, 1): L1 = f(u) ⊕ a ⊕ x0 ⊕ x1
    rcases const_or_surj u0 f with ⟨c, hfc⟩ | hfSurj
    · -- f ≡ c: a := c ⊕ x1, x0 := false, x1 private → y1' = (true ⊕ c ⊕ t u) && x1
      let emb : U × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 3 :=
        fun ⟨u, ⟨x1, ()⟩⟩ => (u, (xor c x1, false, x1, ()))
      refine pv_kill_one_section emb (fun _ => rfl)
        (pv_aff_pull_mix3 emb (fun _ => c) (fun _ => false) (fun _ => false)
          (.const c) (.const false) (.const false) true false true (fun _ _ => by simp [emb]))
        (?_) tail (fun _ => false) (fun u => xor (xor true c) (t u))
        (fun b => by
          obtain ⟨u, hu⟩ := ht (xor (xor true c) b)
          exact ⟨u, by rw [hu]; cases c <;> cases b <;> rfl⟩)
        (Or.inr ?_)
      · have hEq : PrivateVariables.pull emb
            (fun p => PrivateVariables.mix 3 f (true, true, true, ()) p && L2 p) =
            fun _ => false := by
          funext ⟨u, ⟨x1, ()⟩⟩
          simp only [PrivateVariables.pull, emb, PrivateVariables.mix, PrivateVariables.dot,
            hfc u, Bool.true_and, Bool.xor_false, Bool.false_xor]
          cases c <;> cases x1 <;> rfl
        rw [hEq]; exact .const false
      · funext ⟨u, ⟨x1, ()⟩⟩
        simp only [PrivateVariables.pull, emb, hy1, PrivateVariables.target, PrivateVariables.dot,
          Bool.xor_false, Bool.false_xor]
        cases c <;> cases t u <;> cases x1 <;> rfl
    · -- f surjective: a := f u ⊕ x0, x1 := false, x0 private → y0' = (true ⊕ f u) && x0
      let emb : U × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 3 :=
        fun ⟨u, ⟨x0, ()⟩⟩ => (u, (xor (f u) x0, x0, false, ()))
      refine pv_kill_one_section emb (fun _ => rfl)
        (pv_aff_pull_mix3 emb f (fun _ => false) (fun _ => false)
          hfK (.const false) (.const false) true true false (fun _ _ => by simp [emb]))
        (?_) tail (fun _ => false) (fun u => xor true (f u))
        (fun b => by
          obtain ⟨u, hu⟩ := hfSurj (!b)
          exact ⟨u, by rw [hu]; cases b <;> rfl⟩)
        (Or.inl ?_)
      · have hEq : PrivateVariables.pull emb
            (fun p => PrivateVariables.mix 3 f (true, true, true, ()) p && L2 p) =
            fun _ => false := by
          funext ⟨u, ⟨x0, ()⟩⟩
          simp only [PrivateVariables.pull, emb, PrivateVariables.mix, PrivateVariables.dot,
            Bool.true_and, Bool.xor_false]
          cases f u <;> cases x0 <;> rfl
        rw [hEq]; exact .const false
      · funext ⟨u, ⟨x0, ()⟩⟩
        simp only [PrivateVariables.pull, emb, hy0, PrivateVariables.target, PrivateVariables.dot,
          Bool.xor_false, Bool.false_xor]
        cases f u <;> cases x0 <;> rfl

/-- Helper for `peel_G_block`: handles the remaining `(0, 1, 1)` vs `(0, *, *)` case
    where neither operand reads `a`. -/
private theorem peel_G_011_operand {U : Type} {r : Nat} {K : (U → Bool) → Prop}
    (t : U → Bool) (ht : ∀ b : Bool, ∃ u : U, t u = b)
    (rest : List (U → Bool))
    (y0' y1' : U × PrivateVariables.Bits 3 → Bool)
    (hy0 : ∀ (u : U) (a x0 : Bool), y0' (u, (a, x0, false, ())) = (a && x0))
    (f1 f2 : U → Bool) (hf1K : PrivateVariables.Aff K f1) (hf2K : PrivateVariables.Aff K f2)
    (ξ20 ξ21 : Bool)
    (tail : PrivateVariables.Program r
      (fun h => PrivateVariables.Mixed 3 K h ∨
        h = fun p => PrivateVariables.mix 3 f1 (false, true, true, ()) p &&
                     PrivateVariables.mix 3 f2 (false, ξ20, ξ21, ()) p)
      (y0' :: y1' :: rest.map (fun g p => g p.1))) :
    ∃ r', r = 1 + r' ∧ PrivateVariables.Program r' K rest := by
  obtain ⟨u0, _⟩ := ht false
  rcases const_or_surj u0 f1 with ⟨c1, hf1c⟩ | hf1Surj
  · -- f1 ≡ c1: neither operand reads `a`; move gate into public K' on (u, z), kill `a`, set z := false
    let g_pub : U × Bool → Bool := fun uz =>
      xor c1 uz.2 && xor (f2 uz.1) (ξ20 && uz.2)
    let K' : (U × Bool → Bool) → Prop := fun h =>
      (∃ g, K g ∧ h = fun uz => g uz.1) ∨ h = Prod.snd ∨ h = g_pub
    let emb : (U × Bool) × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 3 :=
      fun ⟨⟨u, z⟩, ⟨a, ()⟩⟩ => (u, (a, z, false, ()))
    refine pv_kill_one_section_ext (K' := K')
      (fun h hh => by
        rcases hh with ⟨g, hg, rfl⟩ | rfl | rfl
        · exact .signal hg
        · exact .const false
        · have hEq : PrivateVariables.pull (fun u : U => (u, false)) g_pub = fun u => c1 && f2 u := by
            funext u; simp [PrivateVariables.pull, g_pub]
          rw [hEq]; exact pv_aff_scale c1 hf2K)
      emb (fun _ => rfl)
      (by
        rintro h ⟨e, ⟨m0, m1, m2, ⟨⟩⟩, he, rfl⟩
        apply PrivateVariables.Aff.signal
        refine ⟨fun uz => xor (e uz.1) (m1 && uz.2), (m0, ()),
          .add (he.transport (fun g hg => .signal (Or.inl ⟨g, hg, rfl⟩)))
               (pv_aff_scale m1 (.signal (Or.inr (Or.inl rfl)))), ?_⟩
        funext ⟨⟨u, z⟩, ⟨a, ()⟩⟩
        simp only [PrivateVariables.pull, emb, PrivateVariables.mix, PrivateVariables.dot,
          Bool.and_false, Bool.xor_false]
        generalize e u = eu; cases eu <;> cases m0 <;> cases m1 <;> cases a <;> cases z <;> rfl)
      (?_) tail (fun _ => false) Prod.snd (fun b => ⟨(u0, b), rfl⟩) (Or.inl ?_)
    · apply PrivateVariables.Aff.signal
      refine ⟨g_pub, PrivateVariables.zero 1, .signal (Or.inr (Or.inr rfl)), ?_⟩
      funext ⟨⟨u, z⟩, ⟨a, ()⟩⟩
      simp [PrivateVariables.pull, emb, PrivateVariables.mix, PrivateVariables.dot,
        PrivateVariables.zero, g_pub, hf1c u]
    · funext ⟨⟨u, z⟩, ⟨a, ()⟩⟩
      simp [PrivateVariables.pull, emb, hy0, PrivateVariables.target, PrivateVariables.dot, Bool.and_comm]
  · -- f1 surjective: set x0 := f1(u), x1 := false, a private → L1 vanishes, y0' = a && f1(u)
    let emb : U × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 3 :=
      fun ⟨u, ⟨a, ()⟩⟩ => (u, (a, f1 u, false, ()))
    refine pv_kill_one_section emb (fun _ => rfl)
      (pv_aff_pull_mix3 emb (fun _ => false) f1 (fun _ => false)
        (.const false) hf1K (.const false) true false false (fun _ _ => by simp [emb]))
      (?_) tail (fun _ => false) f1 hf1Surj (Or.inl ?_)
    · have hEq : PrivateVariables.pull emb
          (fun p => PrivateVariables.mix 3 f1 (false, true, true, ()) p &&
                    PrivateVariables.mix 3 f2 (false, ξ20, ξ21, ()) p) =
          fun _ => false := by
        funext ⟨u, ⟨a, ()⟩⟩
        simp [PrivateVariables.pull, emb, PrivateVariables.mix, PrivateVariables.dot]
      rw [hEq]; exact .const false
    · funext ⟨u, ⟨a, ()⟩⟩
      simp [PrivateVariables.pull, emb, hy0, PrivateVariables.target, PrivateVariables.dot, Bool.and_comm]

/-- **Core 2-Gate Guarded-Peel Engine (`peel_G_block`):**
    Any circuit on `Mixed 3 K` computing `rest(u)` plus any two functions `y0', y1'` whose
    restrictions to `x1 = 0` and `x0 = 0` are `a x0` and `(a ⊕ t(u)) x1` (for surjective `t`)
    requires at least `2` gates beyond `rest(u)` — pure algebra, zero search! -/
theorem peel_G_block {U : Type} {k : Nat} {K : (U → Bool) → Prop}
    (t : U → Bool) (ht : ∀ b : Bool, ∃ u : U, t u = b)
    (rest : List (U → Bool))
    (y0' y1' : U × PrivateVariables.Bits 3 → Bool)
    (hy0 : ∀ (u : U) (a x0 : Bool), y0' (u, (a, x0, false, ())) = (a && x0))
    (hy1 : ∀ (u : U) (a x1 : Bool), y1' (u, (a, false, x1, ())) = (xor a (t u) && x1))
    (p : PrivateVariables.Program k (PrivateVariables.Mixed 3 K)
      (y0' :: y1' :: rest.map (fun g p => g p.1))) :
    ∃ r, k = 2 + r ∧ PrivateVariables.Program r K rest := by
  induction k generalizing K with
  | zero =>
    cases p with
    | done hd =>
      exfalso
      obtain ⟨e, ⟨m0, m1, m2, ⟨⟩⟩, _, he⟩ := (hd y0' (.head _)).split 3
      obtain ⟨u0, _⟩ := ht false
      have h00 := congrFun he (u0, (false, false, false, ()))
      have h10 := congrFun he (u0, (true,  false, false, ()))
      have h01 := congrFun he (u0, (false, true,  false, ()))
      have h11 := congrFun he (u0, (true,  true,  false, ()))
      simp only [hy0, PrivateVariables.mix, PrivateVariables.dot,
        Bool.and_false, Bool.false_and, Bool.true_and, Bool.xor_false, Bool.false_xor] at h00 h10 h01 h11
      generalize e u0 = eu at h00 h10 h01 h11
      revert h00 h10 h01 h11
      cases eu <;> cases m0 <;> cases m1 <;> decide
  | succ r ih =>
    cases p with
    | @gate _ _ _ L1 L2 hL1 hL2 tail =>
      obtain ⟨f1, ⟨α1, ξ10, ξ11, ⟨⟩⟩, hf1K, rfl⟩ := hL1.split 3
      obtain ⟨f2, ⟨α2, ξ20, ξ21, ⟨⟩⟩, hf2K, rfl⟩ := hL2.split 3
      by_cases h1good : ¬ (α1 = false ∧ ξ10 = false ∧ ξ11 = false) ∧
                        ¬ (α1 = false ∧ ξ10 = true ∧ ξ11 = true)
      · obtain ⟨r', hr', pr'⟩ := peel_G_good_operand t ht rest y0' y1' hy0 hy1
          f1 hf1K α1 ξ10 ξ11 h1good.1 h1good.2
          (PrivateVariables.mix 3 f2 (α2, ξ20, ξ21, ()))
          ⟨f2, (α2, ξ20, ξ21, ()), hf2K, rfl⟩ tail
        exact ⟨r', by omega, pr'⟩
      · by_cases h2good : ¬ (α2 = false ∧ ξ20 = false ∧ ξ21 = false) ∧
                          ¬ (α2 = false ∧ ξ20 = true ∧ ξ21 = true)
        · have tail' : PrivateVariables.Program r
              (fun h => PrivateVariables.Mixed 3 K h ∨
                h = fun p => PrivateVariables.mix 3 f2 (α2, ξ20, ξ21, ()) p &&
                             PrivateVariables.mix 3 f1 (α1, ξ10, ξ11, ()) p)
              (y0' :: y1' :: rest.map (fun g p => g p.1)) := by
            have hcomm : (fun p => PrivateVariables.mix 3 f1 (α1, ξ10, ξ11, ()) p &&
                                   PrivateVariables.mix 3 f2 (α2, ξ20, ξ21, ()) p) =
                         (fun p => PrivateVariables.mix 3 f2 (α2, ξ20, ξ21, ()) p &&
                                   PrivateVariables.mix 3 f1 (α1, ξ10, ξ11, ()) p) :=
              funext fun p => Bool.and_comm _ _
            rw [← hcomm]; exact tail
          obtain ⟨r', hr', pr'⟩ := peel_G_good_operand t ht rest y0' y1' hy0 hy1
            f2 hf2K α2 ξ20 ξ21 h2good.1 h2good.2
            (PrivateVariables.mix 3 f1 (α1, ξ10, ξ11, ()))
            ⟨f1, (α1, ξ10, ξ11, ()), hf1K, rfl⟩ tail'
          exact ⟨r', by omega, pr'⟩
        · -- Both masks are in {(0,0,0), (0,1,1)}
          have h1cases : (α1 = false ∧ ξ10 = false ∧ ξ11 = false) ∨
                         (α1 = false ∧ ξ10 = true ∧ ξ11 = true) := by
            cases α1 <;> cases ξ10 <;> cases ξ11 <;> simp_all
          have h2cases : (α2 = false ∧ ξ20 = false ∧ ξ21 = false) ∨
                         (α2 = false ∧ ξ20 = true ∧ ξ21 = true) := by
            cases α2 <;> cases ξ20 <;> cases ξ21 <;> simp_all
          rcases h1cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · rcases h2cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · -- Both pure public! Push gate into K and recurse.
              have pp := PrivateVariables.public_gate 3 tail
              obtain ⟨r', hr', pr'⟩ := ih pp
              exact ⟨r' + 1, by omega, .gate hf1K hf2K pr'⟩
            · -- L1 = (0,0,0), L2 = (0,1,1): swap to put (0,1,1) first
              have tail' : PrivateVariables.Program r
                  (fun h => PrivateVariables.Mixed 3 K h ∨
                    h = fun p => PrivateVariables.mix 3 f2 (false, true, true, ()) p &&
                                 PrivateVariables.mix 3 f1 (false, false, false, ()) p)
                  (y0' :: y1' :: rest.map (fun g p => g p.1)) := by
                have hcomm : (fun p => PrivateVariables.mix 3 f1 (false, false, false, ()) p &&
                                       PrivateVariables.mix 3 f2 (false, true, true, ()) p) =
                             (fun p => PrivateVariables.mix 3 f2 (false, true, true, ()) p &&
                                       PrivateVariables.mix 3 f1 (false, false, false, ()) p) :=
                  funext fun p => Bool.and_comm _ _
                rw [← hcomm]; exact tail
              obtain ⟨r', hr', pr'⟩ := peel_G_011_operand t ht rest y0' y1' hy0
                f2 f1 hf2K hf1K false false tail'
              exact ⟨r', by omega, pr'⟩
          · -- L1 = (0,1,1), L2 has α2 = false
            have hα2 : α2 = false := by rcases h2cases with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact h
            subst hα2
            obtain ⟨r', hr', pr'⟩ := peel_G_011_operand t ht rest y0' y1' hy0
              f1 f2 hf1K hf2K ξ20 ξ21 tail
            exact ⟨r', by omega, pr'⟩

/-- **Shared-Trace (`O09`) 4-Gate Block-Peeling Theorem (Pure Algebra, Zero Search!):**
    Peeling one shared-trace matrix-vector block `(a x₀ ⊕ b x₁, c x₀ ⊕ (a ⊕ t(u)) x₁)`
    with surjective `t : U → Bool` ALWAYS costs `4` unrestricted AND gates while preserving
    any arbitrary public family `K` and any finite list of public outputs `rest`. -/
theorem peel_o09_block_4 {U : Type} {k : Nat}
    (t : U → Bool) (ht : ∀ b : Bool, ∃ u : U, t u = b)
    {K : Family U} (rest : List (Signal U))
    (p : Program k
      (fun f : Signal (U × Bool × Bool × Bool × Bool × Bool) =>
        (∃ g, K g ∧ f = fun z => g z.1) ∨
        f = (fun z => z.2.1) ∨ f = (fun z => z.2.2.1) ∨
        f = (fun z => z.2.2.2.1) ∨ f = (fun z => z.2.2.2.2.1) ∨ f = (fun z => z.2.2.2.2.2))
      (fun f =>
        (∃ g ∈ rest, f = fun z => g z.1) ∨
        f = (fun z => xor (z.2.1 && z.2.2.2.2.1) (z.2.2.1 && z.2.2.2.2.2)) ∨
        f = (fun z => xor (z.2.2.2.1 && z.2.2.2.2.1) (xor z.2.1 (t z.1) && z.2.2.2.2.2)))) :
    ∃ r, k = 4 + r ∧ Program r K (fun f => f ∈ rest) := by
  let U1 := U × PrivateVariables.Bits 3
  let K1 : (U1 → Bool) → Prop := PrivateVariables.Mixed 3 K
  let emb1 : U1 × PrivateVariables.Bits 2 → U × Bool × Bool × Bool × Bool × Bool :=
    fun ⟨⟨u, ⟨a, x0, x1, ()⟩⟩, ⟨b, c, ()⟩⟩ => (u, a, b, c, x0, x1)
  let tc0 : (U1 → Bool) × (U1 → PrivateVariables.Bits 2) :=
    (fun u1 => u1.2.1 && u1.2.2.1, fun u1 => (u1.2.2.2.1, false, ()))
  let tc1 : (U1 → Bool) × (U1 → PrivateVariables.Bits 2) :=
    (fun u1 => xor u1.2.1 (t u1.1) && u1.2.2.2.1, fun u1 => (false, u1.2.2.1, ()))
  let y0_1 : U1 × PrivateVariables.Bits 2 → Bool :=
    fun z => PrivateVariables.target 2 tc0.1 tc0.2 z.1 z.2
  let y1_1 : U1 × PrivateVariables.Bits 2 → Bool :=
    fun z => PrivateVariables.target 2 tc1.1 tc1.2 z.1 z.2
  let outs1 : List (U1 × PrivateVariables.Bits 2 → Bool) :=
    y0_1 :: y1_1 :: rest.map (fun g z => g z.1.1)
  have p1_res : Program k (PrivateVariables.Mixed 2 K1) (fun f => f ∈ outs1) := by
    have hp := programPull p emb1 (C := PrivateVariables.Mixed 2 K1) (by
      rintro f (⟨g, hg, rfl⟩ | rfl | rfl | rfl | rfl | rfl)
      · exact .base _ ⟨fun u1 => g u1.1, PrivateVariables.zero 2,
          .signal ⟨g, PrivateVariables.zero 3, .signal hg,
            by funext ⟨u, ⟨a, x0, x1, ()⟩⟩; simp [PrivateVariables.mix, PrivateVariables.dot_zero]⟩,
          by funext ⟨⟨u, ⟨a, x0, x1, ()⟩⟩, ⟨b, c, ()⟩⟩; simp [pull, emb1, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      · exact .base _ ⟨fun u1 => u1.2.1, PrivateVariables.zero 2,
          .signal ⟨fun _ => false, (true, false, false, ()), .const false,
            by funext ⟨u, ⟨a, x0, x1, ()⟩⟩; simp [PrivateVariables.mix, PrivateVariables.dot]⟩,
          by funext ⟨⟨u, ⟨a, x0, x1, ()⟩⟩, ⟨b, c, ()⟩⟩; simp [pull, emb1, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      · exact .base _ ⟨fun _ => false, (true, false, ()), .const false,
          by funext ⟨⟨u, ⟨a, x0, x1, ()⟩⟩, ⟨b, c, ()⟩⟩; simp [pull, emb1, PrivateVariables.mix, PrivateVariables.dot]⟩
      · exact .base _ ⟨fun _ => false, (false, true, ()), .const false,
          by funext ⟨⟨u, ⟨a, x0, x1, ()⟩⟩, ⟨b, c, ()⟩⟩; simp [pull, emb1, PrivateVariables.mix, PrivateVariables.dot]⟩
      · exact .base _ ⟨fun u1 => u1.2.2.1, PrivateVariables.zero 2,
          .signal ⟨fun _ => false, (false, true, false, ()), .const false,
            by funext ⟨u, ⟨a, x0, x1, ()⟩⟩; simp [PrivateVariables.mix, PrivateVariables.dot]⟩,
          by funext ⟨⟨u, ⟨a, x0, x1, ()⟩⟩, ⟨b, c, ()⟩⟩; simp [pull, emb1, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      · exact .base _ ⟨fun u1 => u1.2.2.2.1, PrivateVariables.zero 2,
          .signal ⟨fun _ => false, (false, false, true, ()), .const false,
            by funext ⟨u, ⟨a, x0, x1, ()⟩⟩; simp [PrivateVariables.mix, PrivateVariables.dot]⟩,
          by funext ⟨⟨u, ⟨a, x0, x1, ()⟩⟩, ⟨b, c, ()⟩⟩; simp [pull, emb1, PrivateVariables.mix, PrivateVariables.dot_zero]⟩)
    apply decode hp
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · refine .base _ ⟨_, Or.inr (Or.inl rfl), ?_⟩
      funext ⟨⟨u, ⟨a, x0, x1, ()⟩⟩, ⟨b, c, ()⟩⟩
      simp [pull, emb1, y0_1, tc0, PrivateVariables.target, PrivateVariables.dot, Bool.and_comm]
    rcases List.mem_cons.mp hf with rfl | hf
    · refine .base _ ⟨_, Or.inr (Or.inr rfl), ?_⟩
      funext ⟨⟨u, ⟨a, x0, x1, ()⟩⟩, ⟨b, c, ()⟩⟩
      simp [pull, emb1, y1_1, tc1, PrivateVariables.target, PrivateVariables.dot, Bool.and_comm]
      exact Bool.xor_comm _ _
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      exact .base _ ⟨_, Or.inl ⟨g, hg, rfl⟩, rfl⟩
  have hindep : PrivateVariables.MultiIndep 2 [tc0, tc1] := by
    rintro ⟨vb, vc, ⟨⟩⟩ hv
    obtain ⟨u0, _⟩ := ht false
    cases vb
    · cases vc
      · exact absurd rfl hv
      · refine ⟨tc1, List.Mem.tail _ (.head _),
          (u0, (false, false, false, ())), (u0, (false, true, false, ())), ?_⟩
        simp [tc1, PrivateVariables.dot]
    · refine ⟨tc0, .head _,
        (u0, (false, false, false, ())), (u0, (false, false, true, ())), ?_⟩
      simp [tc0, PrivateVariables.dot]
  have pv1 := HardPair.program_bridge p1_res (fun _ h => .signal h) outs1 (fun _ h => h)
  obtain ⟨k1, sec, hk1, pv2⟩ := PrivateVariables.eliminate_multi k 2 K1 [tc0, tc1] hindep outs1
    (fun tc htc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at htc
      rcases htc with rfl | rfl
      · exact .head _
      · exact .tail _ (.head _)) pv1
  -- Step 2: Peel the residual 2 gates via `peel_G_block`
  let y0' : U1 → Bool := PrivateVariables.pull (PrivateVariables.liftSection sec) y0_1
  let y1' : U1 → Bool := PrivateVariables.pull (PrivateVariables.liftSection sec) y1_1
  have pv2' : PrivateVariables.Program k1 (PrivateVariables.Mixed 3 K)
      (y0' :: y1' :: rest.map (fun g p => g p.1)) := by
    apply pv2.outputs
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact .head _
    rcases List.mem_cons.mp hf with rfl | hf
    · exact .tail _ (.head _)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      exact .tail _ (.tail _ (List.mem_map.mpr
        ⟨fun z => g z.1.1, List.mem_map.mpr ⟨g, hg, rfl⟩, rfl⟩))
  obtain ⟨r, hr, pv3⟩ := peel_G_block t ht rest y0' y1'
    (fun u a x0 => by
      simp [y0', y0_1, tc0, PrivateVariables.pull, PrivateVariables.liftSection,
            PrivateVariables.target, PrivateVariables.dot])
    (fun u a x1 => by
      simp [y1', y1_1, tc1, PrivateVariables.pull, PrivateVariables.liftSection,
            PrivateVariables.target, PrivateVariables.dot])
    pv2'
  exact ⟨r, by omega, CopyIndex.liftProgram pv3⟩

/-- Domain for `s` matrix-vector products `Aᵢ xᵢ` sharing the trace `tr(Aᵢ) = tr`. -/
structure SharedTraceVecDom (s : Nat) where
  tr : Bool
  a : Fin s → Bool
  b : Fin s → Bool
  c : Fin s → Bool
  x0 : Fin s → Bool
  x1 : Fin s → Bool

def sharedTraceVecInputs (s : Nat) : Family (SharedTraceVecDom s) := fun f =>
  f = (fun z => z.tr) ∨
  (∃ i : Fin s,
    f = (fun z => z.a i) ∨ f = (fun z => z.b i) ∨ f = (fun z => z.c i) ∨
    f = (fun z => z.x0 i) ∨ f = (fun z => z.x1 i))

def sharedTraceVecOutputs (s : Nat) : Family (SharedTraceVecDom s) := fun f =>
  ∃ i : Fin s,
    f = (fun z => xor (z.a i && z.x0 i) (z.b i && z.x1 i)) ∨
    f = (fun z => xor (z.c i && z.x0 i) (xor (z.a i) z.tr && z.x1 i))

/-- **Shared-Trace (`O09`) Exact All-`s` Direct-Sum Lower Bound (Pure Algebra, Zero Search!):**
    Computing `s` matrix-vector products `A₀ x₀, …, A_{s-1} x_{s-1}` with a shared trace
    requires at least `4s` unrestricted AND gates for EVERY `s : Nat`. -/
theorem shared_trace_vec_batch_lower (s : Nat) {k : Nat}
    (p : Program k (sharedTraceVecInputs s) (sharedTraceVecOutputs s)) : 4 * s ≤ k := by
  induction s generalizing k with
  | zero => omega
  | succ s ih =>
    let rest : List (Signal (SharedTraceVecDom s)) :=
      (List.finRange s).flatMap (fun i =>
        [fun z => xor (z.a i && z.x0 i) (z.b i && z.x1 i),
         fun z => xor (z.c i && z.x0 i) (xor (z.a i) z.tr && z.x1 i)])
    let emb : SharedTraceVecDom s × Bool × Bool × Bool × Bool × Bool → SharedTraceVecDom (s + 1) :=
      fun ⟨z, aS, bS, cS, x0S, x1S⟩ =>
        { tr := z.tr
          a := Fin.lastCases aS z.a, b := Fin.lastCases bS z.b, c := Fin.lastCases cS z.c
          x0 := Fin.lastCases x0S z.x0, x1 := Fin.lastCases x1S z.x1 }
    let Cpull : Family (SharedTraceVecDom s × Bool × Bool × Bool × Bool × Bool) := fun f =>
      (∃ g, sharedTraceVecInputs s g ∧ f = fun w => g w.1) ∨
      f = (fun w => w.2.1) ∨ f = (fun w => w.2.2.1) ∨
      f = (fun w => w.2.2.2.1) ∨ f = (fun w => w.2.2.2.2.1) ∨ f = (fun w => w.2.2.2.2.2)
    have hp := programPull p emb (C := Cpull) (by
      rintro f (rfl | ⟨i, hi⟩)
      · exact .base _ (Or.inl ⟨fun z => z.tr, Or.inl rfl, rfl⟩)
      · revert hi
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact .base _ (Or.inr (Or.inl (by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb])))
          · exact .base _ (Or.inr (Or.inr (Or.inl (by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]))))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl (by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb])))))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]))))))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]))))))
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact .base _ (Or.inl ⟨fun z => z.a j, Or.inr ⟨j, Or.inl rfl⟩,
              by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]⟩)
          · exact .base _ (Or.inl ⟨fun z => z.b j, Or.inr ⟨j, Or.inr (Or.inl rfl)⟩,
              by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]⟩)
          · exact .base _ (Or.inl ⟨fun z => z.c j, Or.inr ⟨j, Or.inr (Or.inr (Or.inl rfl))⟩,
              by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]⟩)
          · exact .base _ (Or.inl ⟨fun z => z.x0 j, Or.inr ⟨j, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩,
              by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]⟩)
          · exact .base _ (Or.inl ⟨fun z => z.x1 j, Or.inr ⟨j, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩,
              by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]⟩))
    have pblock : Program k Cpull (fun f =>
        (∃ g ∈ rest, f = fun w => g w.1) ∨
        f = (fun w => xor (w.2.1 && w.2.2.2.2.1) (w.2.2.1 && w.2.2.2.2.2)) ∨
        f = (fun w => xor (w.2.2.2.1 && w.2.2.2.2.1) (xor w.2.1 w.1.tr && w.2.2.2.2.2))) := by
      apply decode hp
      rintro f (⟨g, hg, rfl⟩ | rfl | rfl)
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · refine .base _ ⟨_, ⟨j.castSucc, Or.inl rfl⟩, ?_⟩
          funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]
        · refine .base _ ⟨_, ⟨j.castSucc, Or.inr rfl⟩, ?_⟩
          funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]
      · refine .base _ ⟨_, ⟨Fin.last s, Or.inl rfl⟩, ?_⟩
        funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]
      · refine .base _ ⟨_, ⟨Fin.last s, Or.inr rfl⟩, ?_⟩
        funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]
    have ht : ∀ b : Bool, ∃ z : SharedTraceVecDom s, z.tr = b := fun b =>
      ⟨{ tr := b, a := fun _ => false, b := fun _ => false, c := fun _ => false,
         x0 := fun _ => false, x1 := fun _ => false }, rfl⟩
    obtain ⟨r, hr, pr⟩ := peel_o09_block_4 (fun z : SharedTraceVecDom s => z.tr) ht rest pblock
    have pr' : Program r (sharedTraceVecInputs s) (sharedTraceVecOutputs s) := by
      apply decode pr
      rintro f ⟨j, rfl | rfl⟩
      · exact .base _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, .head _⟩)
      · exact .base _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, .tail _ (.head _)⟩)
    have h4s := ih pr'
    omega

/-- **All-6-Spaces Shared-Trace (`O09`) All-`s` Lower Bound (Pure Algebra, Zero Search!):**
    Any linear difference space `L` containing a `(GL₂ × GL₂)`-conjugate of `trPlane`
    (covering all 6 spaces of `O09` and `O10`) satisfies `4s ≤ MC(L, s)` for EVERY `s : Nat`. -/
theorem all_6_O09_spaces_batch_lower (L : M → Prop)
    (hconj : ContainsConjugate trPlane L) (s : Nat)
    {k : Nat} (p : Program k (vecBatchInputs L s) (vecBatchOutputs L s)) : 4 * s ≤ k := by
  obtain ⟨P, Q, hP, hQ, hsub⟩ := hconj
  have p0 := vec_batch_conjugate_lower P Q hP hQ hsub p
  let emb : SharedTraceVecDom s → VecBatchDom trPlane s := fun z =>
    { A := fun i => ⟨z.a i, z.b i, z.c i, xor (z.a i) z.tr⟩
      pairDiff := fun i j => by
        show xor (z.a i) (z.a j) = xor (xor (z.a i) z.tr) (xor (z.a j) z.tr)
        cases z.a i <;> cases z.a j <;> cases z.tr <;> rfl
      x0 := z.x0
      x1 := z.x1 }
  have hp := programPull p0 emb (C := sharedTraceVecInputs s) (by
    rintro f (⟨i, hA⟩ | ⟨i, rfl | rfl⟩)
    · rcases hA with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inr ⟨i, Or.inl rfl⟩)
      · exact .base _ (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)
      · exact .base _ (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)
      · exact .add (.base _ (Or.inr ⟨i, Or.inl rfl⟩)) (.base _ (Or.inl rfl))
    · exact .base _ (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)
    · exact .base _ (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩))
  apply shared_trace_vec_batch_lower s
  apply decode hp
  rintro f ⟨i, rfl | rfl⟩
  · exact .base _ ⟨_, ⟨i, Or.inl rfl⟩, rfl⟩
  · exact .base _ ⟨_, ⟨i, Or.inr rfl⟩, rfl⟩

/-- Domain for the shared-trace hybrid batch `(A₀ Y, A₁ x₁, …, Aₘ xₘ)` where `Y` is `2 × c`
    and every `Aᵢ` (`i ∈ Fin m`) satisfies `tr(Aᵢ) = tr(A₀)`. -/
structure SharedTraceHybridDom (c m : Nat) where
  A0 : M
  Y0 : Fin c → Bool
  Y1 : Fin c → Bool
  a : Fin m → Bool
  b : Fin m → Bool
  c' : Fin m → Bool
  x0 : Fin m → Bool
  x1 : Fin m → Bool

def sharedTraceHybridInputs (c m : Nat) : Family (SharedTraceHybridDom c m) := fun f =>
  MatrixLower.ports (fun z => z.A0) f ∨
  (∃ j : Fin c, f = (fun z => z.Y0 j) ∨ f = (fun z => z.Y1 j)) ∨
  (∃ i : Fin m,
    f = (fun z => z.a i) ∨ f = (fun z => z.b i) ∨ f = (fun z => z.c' i) ∨
    f = (fun z => z.x0 i) ∨ f = (fun z => z.x1 i))

def sharedTraceHybridOutputs (c m : Nat) : Family (SharedTraceHybridDom c m) := fun f =>
  (∃ j : Fin c,
    f = (fun z => xor (z.A0.a && z.Y0 j) (z.A0.b && z.Y1 j)) ∨
    f = (fun z => xor (z.A0.c && z.Y0 j) (z.A0.d && z.Y1 j))) ∨
  (∃ i : Fin m,
    f = (fun z => xor (z.a i && z.x0 i) (z.b i && z.x1 i)) ∨
    f = (fun z => xor (z.c' i && z.x0 i) (xor (z.a i) (xor z.A0.a z.A0.d) && z.x1 i)))

/-- **Shared-Trace Hybrid Lower Bound (Pure Algebra, Zero Search!):**
    For ALL `c ≥ 1` and ALL `m : Nat`,
      `MC(A₀ Y, A₁ x₁, …, Aₘ xₘ | tr(Aᵢ) = tr(A₀)) ≥ (3c + 1) + 4m`. -/
theorem shared_trace_hybrid_lower (c m : Nat) (hc : 1 ≤ c) {k : Nat}
    (p : Program k (sharedTraceHybridInputs c m) (sharedTraceHybridOutputs c m)) :
    (3 * c + 1) + 4 * m ≤ k := by
  induction m generalizing k with
  | zero =>
    let emb : RectDom c → SharedTraceHybridDom c 0 := fun z =>
      { A0 := z.1, Y0 := z.2.1, Y1 := z.2.2,
        a := Fin.elim0, b := Fin.elim0, c' := Fin.elim0, x0 := Fin.elim0, x1 := Fin.elim0 }
    have hp := programPull p emb (C := rectInputs c) (by
      rintro f (hA | ⟨j, rfl | rfl⟩ | ⟨i, _⟩)
      · rcases hA with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inl rfl)
        · exact .base _ (Or.inr (Or.inl rfl))
        · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
        · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩)))))
      · exact i.elim0)
    have hlb := two_by_two_batch_lower (c := c) hc (by
      apply decode hp
      rintro f (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact .base _ ⟨_, Or.inl ⟨j, Or.inl rfl⟩, rfl⟩
      · exact .base _ ⟨_, Or.inl ⟨j, Or.inr rfl⟩, rfl⟩)
    omega
  | succ m ih =>
    let rest : List (Signal (SharedTraceHybridDom c m)) :=
      ((List.finRange c).flatMap (fun j =>
        [fun z => xor (z.A0.a && z.Y0 j) (z.A0.b && z.Y1 j),
         fun z => xor (z.A0.c && z.Y0 j) (z.A0.d && z.Y1 j)])) ++
      ((List.finRange m).flatMap (fun i =>
        [fun z => xor (z.a i && z.x0 i) (z.b i && z.x1 i),
         fun z => xor (z.c' i && z.x0 i) (xor (z.a i) (xor z.A0.a z.A0.d) && z.x1 i)]))
    let emb : SharedTraceHybridDom c m × Bool × Bool × Bool × Bool × Bool →
        SharedTraceHybridDom c (m + 1) :=
      fun ⟨z, aS, bS, cS, x0S, x1S⟩ =>
        { A0 := z.A0, Y0 := z.Y0, Y1 := z.Y1,
          a := Fin.lastCases aS z.a, b := Fin.lastCases bS z.b, c' := Fin.lastCases cS z.c',
          x0 := Fin.lastCases x0S z.x0, x1 := Fin.lastCases x1S z.x1 }
    let Cpull : Family (SharedTraceHybridDom c m × Bool × Bool × Bool × Bool × Bool) := fun f =>
      (∃ g, sharedTraceHybridInputs c m g ∧ f = fun w => g w.1) ∨
      f = (fun w => w.2.1) ∨ f = (fun w => w.2.2.1) ∨
      f = (fun w => w.2.2.2.1) ∨ f = (fun w => w.2.2.2.2.1) ∨ f = (fun w => w.2.2.2.2.2)
    have hp := programPull p emb (C := Cpull) (by
      rintro f (hA | ⟨j, rfl | rfl⟩ | ⟨i, hi⟩)
      · rcases hA with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inl ⟨fun z => z.A0.a, Or.inl (Or.inl rfl), rfl⟩)
        · exact .base _ (Or.inl ⟨fun z => z.A0.b, Or.inl (Or.inr (Or.inl rfl)), rfl⟩)
        · exact .base _ (Or.inl ⟨fun z => z.A0.c, Or.inl (Or.inr (Or.inr (Or.inl rfl))), rfl⟩)
        · exact .base _ (Or.inl ⟨fun z => z.A0.d, Or.inl (Or.inr (Or.inr (Or.inr rfl))), rfl⟩)
      · exact .base _ (Or.inl ⟨fun z => z.Y0 j, Or.inr (Or.inl ⟨j, Or.inl rfl⟩), rfl⟩)
      · exact .base _ (Or.inl ⟨fun z => z.Y1 j, Or.inr (Or.inl ⟨j, Or.inr rfl⟩), rfl⟩)
      · revert hi
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact .base _ (Or.inr (Or.inl (by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb])))
          · exact .base _ (Or.inr (Or.inr (Or.inl (by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]))))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl (by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb])))))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]))))))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]))))))
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact .base _ (Or.inl ⟨fun z => z.a i', Or.inr (Or.inr ⟨i', Or.inl rfl⟩),
              by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]⟩)
          · exact .base _ (Or.inl ⟨fun z => z.b i', Or.inr (Or.inr ⟨i', Or.inr (Or.inl rfl)⟩),
              by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]⟩)
          · exact .base _ (Or.inl ⟨fun z => z.c' i', Or.inr (Or.inr ⟨i', Or.inr (Or.inr (Or.inl rfl))⟩),
              by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]⟩)
          · exact .base _ (Or.inl ⟨fun z => z.x0 i', Or.inr (Or.inr ⟨i', Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩),
              by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]⟩)
          · exact .base _ (Or.inl ⟨fun z => z.x1 i', Or.inr (Or.inr ⟨i', Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩),
              by funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]⟩))
    have pblock : Program k Cpull (fun f =>
        (∃ g ∈ rest, f = fun w => g w.1) ∨
        f = (fun w => xor (w.2.1 && w.2.2.2.2.1) (w.2.2.1 && w.2.2.2.2.2)) ∨
        f = (fun w => xor (w.2.2.2.1 && w.2.2.2.2.1) (xor w.2.1 (xor w.1.A0.a w.1.A0.d) && w.2.2.2.2.2))) := by
      apply decode hp
      rintro f (⟨g, hg, rfl⟩ | rfl | rfl)
      · rcases List.mem_append.mp hg with hY | hX
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hY
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl
          · exact .base _ ⟨_, Or.inl ⟨j, Or.inl rfl⟩, rfl⟩
          · exact .base _ ⟨_, Or.inl ⟨j, Or.inr rfl⟩, rfl⟩
        · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hX
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · refine .base _ ⟨_, Or.inr ⟨i.castSucc, Or.inl rfl⟩, ?_⟩
            funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]
          · refine .base _ ⟨_, Or.inr ⟨i.castSucc, Or.inr rfl⟩, ?_⟩
            funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]
      · refine .base _ ⟨_, Or.inr ⟨Fin.last m, Or.inl rfl⟩, ?_⟩
        funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]
      · refine .base _ ⟨_, Or.inr ⟨Fin.last m, Or.inr rfl⟩, ?_⟩
        funext ⟨z, aS, bS, cS, x0S, x1S⟩; simp [pull, emb]
    have ht : ∀ b : Bool, ∃ z : SharedTraceHybridDom c m, xor z.A0.a z.A0.d = b := fun b =>
      ⟨{ A0 := ⟨b, false, false, false⟩, Y0 := fun _ => false, Y1 := fun _ => false,
         a := fun _ => false, b := fun _ => false, c' := fun _ => false,
         x0 := fun _ => false, x1 := fun _ => false }, by simp⟩
    obtain ⟨r, hr, pr⟩ := peel_o09_block_4
      (fun z : SharedTraceHybridDom c m => xor z.A0.a z.A0.d) ht rest pblock
    have pr' : Program r (sharedTraceHybridInputs c m) (sharedTraceHybridOutputs c m) := by
      apply decode pr
      rintro f (⟨j, rfl | rfl⟩ | ⟨i, rfl | rfl⟩)
      · exact .base _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, .head _⟩))
      · exact .base _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, .tail _ (.head _)⟩))
      · exact .base _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, .head _⟩))
      · exact .base _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, .tail _ (.head _)⟩))
    have hlb := ih pr'
    omega

/-- Matching upper bound `(3c + 1) + 4m` for the shared-trace hybrid batch (`c, m : Nat`). -/
theorem shared_trace_hybrid_upper (c m : Nat) :
    Program ((3 * c + 1) + 4 * m) (sharedTraceHybridInputs c m) (sharedTraceHybridOutputs c m) := by
  induction m with
  | zero =>
    let proj : SharedTraceHybridDom c 0 → RectDom c := fun z => (z.A0, (z.Y0, z.Y1))
    have hp := programPull (two_by_two_batch_upper c) proj (C := sharedTraceHybridInputs c 0) (by
      rintro f (rfl | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact .base _ (Or.inl (Or.inl rfl))
      · exact .base _ (Or.inl (Or.inr (Or.inl rfl)))
      · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      · exact .base _ (Or.inr (Or.inl ⟨j, Or.inl rfl⟩))
      · exact .base _ (Or.inr (Or.inl ⟨j, Or.inr rfl⟩)))
    have heq : (3 * c + 1) + 4 * 0 = 3 * c + 1 := by omega
    rw [heq]
    apply decode hp
    rintro f (⟨j, rfl | rfl⟩ | ⟨i, _⟩)
    · exact .base _ ⟨_, Or.inl ⟨j, rfl⟩, rfl⟩
    · exact .base _ ⟨_, Or.inr ⟨j, rfl⟩, rfl⟩
    · exact i.elim0
  | succ m ih =>
    let proj : SharedTraceHybridDom c (m + 1) → SharedTraceHybridDom c m := fun z =>
      { A0 := z.A0, Y0 := z.Y0, Y1 := z.Y1,
        a := fun i => z.a i.castSucc, b := fun i => z.b i.castSucc, c' := fun i => z.c' i.castSucc,
        x0 := fun i => z.x0 i.castSucc, x1 := fun i => z.x1 i.castSucc }
    have pPrev : Program ((3 * c + 1) + 4 * m) (sharedTraceHybridInputs c (m + 1))
        (image proj (sharedTraceHybridOutputs c m)) :=
      programPull ih proj (C := sharedTraceHybridInputs c (m + 1)) (by
        rintro f (hA | ⟨j, rfl | rfl⟩ | ⟨i, rfl | rfl | rfl | rfl | rfl⟩)
        · rcases hA with rfl | rfl | rfl | rfl
          · exact .base _ (Or.inl (Or.inl rfl))
          · exact .base _ (Or.inl (Or.inr (Or.inl rfl)))
          · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
          · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
        · exact .base _ (Or.inr (Or.inl ⟨j, Or.inl rfl⟩))
        · exact .base _ (Or.inr (Or.inl ⟨j, Or.inr rfl⟩))
        · exact .base _ (Or.inr (Or.inr ⟨i.castSucc, Or.inl rfl⟩))
        · exact .base _ (Or.inr (Or.inr ⟨i.castSucc, Or.inr (Or.inl rfl)⟩))
        · exact .base _ (Or.inr (Or.inr ⟨i.castSucc, Or.inr (Or.inr (Or.inl rfl))⟩))
        · exact .base _ (Or.inr (Or.inr ⟨i.castSucc, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩))
        · exact .base _ (Or.inr (Or.inr ⟨i.castSucc, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)))
    have pLast : Program 4 (sharedTraceHybridInputs c (m + 1))
        (fun f =>
          f = (fun z => xor (z.a (Fin.last m) && z.x0 (Fin.last m)) (z.b (Fin.last m) && z.x1 (Fin.last m))) ∨
          f = (fun z => xor (z.c' (Fin.last m) && z.x0 (Fin.last m))
                            (xor (z.a (Fin.last m)) (xor z.A0.a z.A0.d) && z.x1 (Fin.last m)))) :=
      single_vec_upper_4
        (.base _ (Or.inr (Or.inr ⟨Fin.last m, Or.inl rfl⟩)))
        (.base _ (Or.inr (Or.inr ⟨Fin.last m, Or.inr (Or.inl rfl)⟩)))
        (.base _ (Or.inr (Or.inr ⟨Fin.last m, Or.inr (Or.inr (Or.inl rfl))⟩)))
        (.add (.base _ (Or.inr (Or.inr ⟨Fin.last m, Or.inl rfl⟩)))
              (.add (.base _ (Or.inl (Or.inl rfl))) (.base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))))
        (.base _ (Or.inr (Or.inr ⟨Fin.last m, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)))
        (.base _ (Or.inr (Or.inr ⟨Fin.last m, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)))
    have hjoin := CopyUpper.join pPrev pLast
    have heq : (3 * c + 1) + 4 * m + 4 = (3 * c + 1) + 4 * (m + 1) := by omega
    rw [heq] at hjoin
    apply decode hjoin
    rintro f (⟨j, rfl | rfl⟩ | ⟨i, hi⟩)
    · exact .base _ (Or.inl ⟨_, Or.inl ⟨j, Or.inl rfl⟩, rfl⟩)
    · exact .base _ (Or.inl ⟨_, Or.inl ⟨j, Or.inr rfl⟩, rfl⟩)
    · revert hi
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · rintro (rfl | rfl)
        · exact .base _ (Or.inr (Or.inl rfl))
        · exact .base _ (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl)
        · exact .base _ (Or.inl ⟨_, Or.inr ⟨i', Or.inl rfl⟩, rfl⟩)
        · exact .base _ (Or.inl ⟨_, Or.inr ⟨i', Or.inr rfl⟩, rfl⟩)

/-- **Exact Unrestricted Complexity `(3c + 1) + 4m` for Shared-Trace Hybrid Batches (`c ≥ 1, m ≥ 0`).** -/
theorem shared_trace_hybrid_exact (c m : Nat) (hc : 1 ≤ c) :
    (∀ {k : Nat}, Program k (sharedTraceHybridInputs c m) (sharedTraceHybridOutputs c m) →
      (3 * c + 1) + 4 * m ≤ k) ∧
    Program ((3 * c + 1) + 4 * m) (sharedTraceHybridInputs c m) (sharedTraceHybridOutputs c m) :=
  ⟨shared_trace_hybrid_lower c m hc, shared_trace_hybrid_upper c m⟩

/-- **Exact Unrestricted Complexity `11 = 7 + 4` for `(A B, A' y | tr(A) = tr(A'))`:**
    Zero sharing between a full `2 × 2` matrix product and a `2 × 1` matrix-vector product
    sharing the trace. -/
theorem shared_trace_2x2_and_vec_exact :
    (∀ {k : Nat}, Program k (sharedTraceHybridInputs 2 1) (sharedTraceHybridOutputs 2 1) → 11 ≤ k) ∧
    Program 11 (sharedTraceHybridInputs 2 1) (sharedTraceHybridOutputs 2 1) :=
  shared_trace_hybrid_exact 2 1 (by omega)

/-! ### 4. All-`s` Row/Column Bridge (`O03`, `O04`, `O08`, `O10`) & All 22 Exact-`4s` Spaces -/

/-- Any `L` containing a `(GL₂ × GL₂)`-conjugate of `rowPlane` or `colPlane` satisfies `4s ≤ k`
    for EVERY `s : Nat` (covering all 16 spaces of `O03 ∪ O04 ∪ O08 ∪ O10`). -/
theorem all_16_row_or_col_spaces_batch_lower (L : M → Prop)
    (hconj : ContainsConjugate rowPlane L ∨ ContainsConjugate colPlane L) (s : Nat)
    {k : Nat} (p : Program k (vecBatchInputs L s) (vecBatchOutputs L s)) : 4 * s ≤ k := by
  rcases hconj with ⟨P, Q, hP, hQ, hrow⟩ | ⟨P, Q, hP, hQ, hcol⟩
  · have p0 := vec_batch_conjugate_lower P Q hP hQ hrow p
    let emb : SharedRowVecDom s → VecBatchDom rowPlane s := fun z =>
      { A := fun i => ⟨z.a i, z.b i, z.c, z.d⟩
        pairDiff := fun _ _ => ⟨Bool.xor_self _, Bool.xor_self _⟩
        x0 := z.x0, x1 := z.x1 }
    have hp := programPull p0 emb (C := sharedRowVecInputs s) (by
      rintro f (⟨i, hA⟩ | ⟨i, rfl | rfl⟩)
      · rcases hA with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inr ⟨i, Or.inl rfl⟩)
        · exact .base _ (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)
        · exact .base _ (Or.inl ⟨Prod.fst, rfl⟩)
        · exact .base _ (Or.inl ⟨Prod.snd, rfl⟩)
      · exact .base _ (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)
      · exact .base _ (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩))
    apply shared_row_vec_batch_lower s
    apply decode hp
    rintro f ⟨i, rfl | rfl⟩
    · exact .base _ ⟨_, ⟨i, Or.inl rfl⟩, rfl⟩
    · exact .base _ ⟨_, ⟨i, Or.inr rfl⟩, rfl⟩
  · have p0 := vec_batch_conjugate_lower P Q hP hQ hcol p
    let emb : SharedColVecDom s → VecBatchDom colPlane s := fun z =>
      { A := fun i => ⟨z.a i, z.b, z.c i, z.d⟩
        pairDiff := fun _ _ => ⟨Bool.xor_self _, Bool.xor_self _⟩
        x0 := z.x0, x1 := z.x1 }
    have hp := programPull p0 emb (C := sharedColVecInputs s) (by
      rintro f (⟨i, hA⟩ | ⟨i, rfl | rfl⟩)
      · rcases hA with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inr ⟨i, Or.inl rfl⟩)
        · exact .base _ (Or.inl ⟨Prod.fst, rfl⟩)
        · exact .base _ (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)
        · exact .base _ (Or.inl ⟨Prod.snd, rfl⟩)
      · exact .base _ (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)
      · exact .base _ (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩))
    apply shared_col_vec_batch_lower s
    apply decode hp
    rintro f ⟨i, rfl | rfl⟩
    · exact .base _ ⟨_, ⟨i, Or.inl rfl⟩, rfl⟩
    · exact .base _ ⟨_, ⟨i, Or.inr rfl⟩, rfl⟩

/-- **Exact All-`s` Direct Sum (`MC = 4s`) for All 22 Spaces of `O03 ∪ O04 ∪ O08 ∪ O09 ∪ O10`:**
    100% pure algebra, zero search, valid for EVERY `s : Nat`. -/
theorem all_22_direct_sum_spaces_batch_exact (L : M → Prop)
    (hconj : ContainsConjugate rowPlane L ∨ ContainsConjugate colPlane L ∨ ContainsConjugate trPlane L)
    (s : Nat) : ExactBatchMC L s (4 * s) := by
  refine ⟨fun p => ?_, all_subspaces_batch_upper_4s L s⟩
  rcases hconj with hrow | hcol | htr
  · exact all_16_row_or_col_spaces_batch_lower L (Or.inl hrow) s p
  · exact all_16_row_or_col_spaces_batch_lower L (Or.inr hcol) s p
  · exact all_6_O09_spaces_batch_lower L htr s p

/-! ### 5. Pure-Algebra 3-Gate Peels for `O05` and `O07` (`≥ 3s + 2` for All `s ≥ 2`) -/

/-- **Pure-Algebra 3-Gate Peel for `O05`:**
    Peeling one `O05` matrix-vector block `(a x₀ ⊕ b x₁, c(u) x₀ ⊕ (a ⊕ t(u)) x₁)`
    with surjective `c(u)` costs at least `3` AND gates:
    eliminate private `(a, b)` via `a x₀ ⊕ b x₁` (`-2`), guard `x₁ := 0`,
    then eliminate private `x₀` via `c(u) x₀` (`-1`). -/
theorem peel_o05_block_3 {U : Type} {k : Nat}
    (cSig tSig : U → Bool) (hc : ∀ b : Bool, ∃ u : U, cSig u = b)
    {K : Family U} (rest : List (Signal U))
    (p : Program k
      (fun f : Signal (U × Bool × Bool × Bool × Bool) =>
        (∃ g, K g ∧ f = fun z => g z.1) ∨
        f = (fun z => z.2.1) ∨ f = (fun z => z.2.2.1) ∨
        f = (fun z => z.2.2.2.1) ∨ f = (fun z => z.2.2.2.2))
      (fun f =>
        (∃ g ∈ rest, f = fun z => g z.1) ∨
        f = (fun z => xor (z.2.1 && z.2.2.2.1) (z.2.2.1 && z.2.2.2.2)) ∨
        f = (fun z => xor (cSig z.1 && z.2.2.2.1) (xor z.2.1 (tSig z.1) && z.2.2.2.2)))) :
    ∃ r, k = 3 + r ∧ Program r K (fun f => f ∈ rest) := by
  let U1 := U × PrivateVariables.Bits 2
  let K1 : (U1 → Bool) → Prop := PrivateVariables.Mixed 2 K
  let emb1 : U1 × PrivateVariables.Bits 2 → U × Bool × Bool × Bool × Bool :=
    fun ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨a, b, ()⟩⟩ => (u, a, b, x0, x1)
  let y0_1 : U1 × PrivateVariables.Bits 2 → Bool :=
    fun z => PrivateVariables.target 2 (fun _ => false) Prod.snd z.1 z.2
  let y1_1 : U1 × PrivateVariables.Bits 2 → Bool :=
    fun z => xor (cSig z.1.1 && z.1.2.1) (xor z.2.1 (tSig z.1.1) && z.1.2.2.1)
  let outs1 : List (U1 × PrivateVariables.Bits 2 → Bool) :=
    y0_1 :: y1_1 :: rest.map (fun g z => g z.1.1)
  have p1_res : Program k (PrivateVariables.Mixed 2 K1) (fun f => f ∈ outs1) := by
    have hp := programPull p emb1 (C := PrivateVariables.Mixed 2 K1) (by
      rintro f (⟨g, hg, rfl⟩ | rfl | rfl | rfl | rfl)
      · exact .base _ ⟨fun u1 => g u1.1, PrivateVariables.zero 2,
          .signal ⟨g, PrivateVariables.zero 2, .signal hg,
            by funext ⟨u, ⟨x0, x1, ()⟩⟩; simp [PrivateVariables.mix, PrivateVariables.dot_zero]⟩,
          by funext ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨a, b, ()⟩⟩; simp [pull, emb1, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      · exact .base _ ⟨fun _ => false, (true, false, ()), .const false,
          by funext ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨a, b, ()⟩⟩; simp [pull, emb1, PrivateVariables.mix, PrivateVariables.dot]⟩
      · exact .base _ ⟨fun _ => false, (false, true, ()), .const false,
          by funext ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨a, b, ()⟩⟩; simp [pull, emb1, PrivateVariables.mix, PrivateVariables.dot]⟩
      · exact .base _ ⟨fun u1 => u1.2.1, PrivateVariables.zero 2,
          .signal ⟨fun _ => false, (true, false, ()), .const false,
            by funext ⟨u, ⟨x0, x1, ()⟩⟩; simp [PrivateVariables.mix, PrivateVariables.dot]⟩,
          by funext ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨a, b, ()⟩⟩; simp [pull, emb1, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      · exact .base _ ⟨fun u1 => u1.2.2.1, PrivateVariables.zero 2,
          .signal ⟨fun _ => false, (false, true, ()), .const false,
            by funext ⟨u, ⟨x0, x1, ()⟩⟩; simp [PrivateVariables.mix, PrivateVariables.dot]⟩,
          by funext ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨a, b, ()⟩⟩; simp [pull, emb1, PrivateVariables.mix, PrivateVariables.dot_zero]⟩)
    apply decode hp
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · refine .base _ ⟨_, Or.inr (Or.inl rfl), ?_⟩
      funext ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨a, b, ()⟩⟩
      simp [pull, emb1, y0_1, PrivateVariables.target, PrivateVariables.dot, Bool.and_comm]
    rcases List.mem_cons.mp hf with rfl | hf
    · exact .base _ ⟨_, Or.inr (Or.inr rfl), rfl⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      exact .base _ ⟨_, Or.inl ⟨g, hg, rfl⟩, rfl⟩
  have hsurj1 : ∀ v : PrivateVariables.Bits 2, ∃ u1 : U1, u1.2 = v := fun v => by
    obtain ⟨u0, _⟩ := hc false
    exact ⟨(u0, v), rfl⟩
  have pv1 := HardPair.program_bridge p1_res (fun _ h => .signal h) outs1 (fun _ h => h)
  obtain ⟨r1, v1, hr1, pv2⟩ := PrivateVariables.eliminate_section k 2 K1
    (fun _ => false) Prod.snd hsurj1 outs1 (.head _) pv1
  -- Step 2: Guard x1 := false and eliminate x0 via `cSig(u) && x0` (-1 gate)
  let guard : U × PrivateVariables.Bits 1 → U1 := fun ⟨u, ⟨x0, ()⟩⟩ => (u, (x0, false, ()))
  have pv3 : PrivateVariables.Program r1 (PrivateVariables.Mixed 1 K)
      ((outs1.map (PrivateVariables.pull (PrivateVariables.liftSection v1))).map
        (PrivateVariables.pull guard)) := by
    apply pv2.transport
    rintro h ⟨e, ⟨m0, m1, ⟨⟩⟩, he, rfl⟩
    apply PrivateVariables.Aff.signal
    refine ⟨e, (m0, ()), he, ?_⟩
    funext ⟨u, ⟨x0, ()⟩⟩
    simp [PrivateVariables.pull, guard, PrivateVariables.mix, PrivateVariables.dot]
  have hmem2 : (fun z : U × PrivateVariables.Bits 1 =>
      PrivateVariables.target 1 (fun _ => false) (fun u => (cSig u, ())) z.1 z.2) ∈
      (outs1.map (PrivateVariables.pull (PrivateVariables.liftSection v1))).map
        (PrivateVariables.pull guard) := by
    apply List.mem_map.mpr
    refine ⟨PrivateVariables.pull (PrivateVariables.liftSection v1) y1_1,
      List.mem_map.mpr ⟨y1_1, .tail _ (.head _), rfl⟩, ?_⟩
    funext ⟨u, ⟨x0, ()⟩⟩
    simp [PrivateVariables.pull, guard, PrivateVariables.liftSection, y1_1,
          PrivateVariables.target, PrivateVariables.dot]
  obtain ⟨r2, v2, hr2, pv4⟩ := PrivateVariables.eliminate_section r1 1 K
    (fun _ => false) (fun u => (cSig u, ())) (surj_bits1 cSig hc) _ hmem2 pv3
  refine ⟨r2, by omega, CopyIndex.liftProgram (pv4.outputs (fun g hg => ?_))⟩
  apply List.mem_map.mpr
  refine ⟨fun z : U × PrivateVariables.Bits 1 => g z.1, ?_, funext fun u => rfl⟩
  apply List.mem_map.mpr
  refine ⟨fun u1 : U1 => g u1.1, ?_, funext fun z => rfl⟩
  apply List.mem_map.mpr
  exact ⟨fun z => g z.1.1, .tail _ (.tail _ (List.mem_map.mpr ⟨g, hg, rfl⟩)), rfl⟩

/-- Domain for `s` matrix-vector products on `O05 = {Δ : c = 0 ∧ a = d}`. -/
structure O05VecDom (s : Nat) where
  c : Bool
  t : Bool
  a : Fin s → Bool
  b : Fin s → Bool
  x0 : Fin s → Bool
  x1 : Fin s → Bool

def o05VecInputs (s : Nat) : Family (O05VecDom s) := fun f =>
  f = (fun z => z.c) ∨ f = (fun z => z.t) ∨
  (∃ i : Fin s,
    f = (fun z => z.a i) ∨ f = (fun z => z.b i) ∨
    f = (fun z => z.x0 i) ∨ f = (fun z => z.x1 i))

def o05VecOutputs (s : Nat) : Family (O05VecDom s) := fun f =>
  ∃ i : Fin s,
    f = (fun z => xor (z.a i && z.x0 i) (z.b i && z.x1 i)) ∨
    f = (fun z => xor (z.c && z.x0 i) (xor (z.a i) z.t && z.x1 i))

/-- All-`s` lower bound `3s + 2 ≤ k` on `O05VecDom s` for EVERY `s ≥ 2`. -/
theorem o05_vec_batch_lower (s : Nat) (hs : 2 ≤ s) {k : Nat}
    (p : Program k (o05VecInputs s) (o05VecOutputs s)) : 3 * s + 2 ≤ k := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  induction m generalizing k with
  | zero =>
    -- Base case `s = 2`: pull back to `VecSpaceDom o05Plane` and invoke `all_9_O05_spaces_col_lower`
    let emb : VecSpaceDom o05Plane → O05VecDom 2 := fun z =>
      { c := z.A.c
        t := xor z.A.a z.A.d
        a := fun i => if i.val == 0 then z.A.a else (addM z.A z.Δ).a
        b := fun i => if i.val == 0 then z.A.b else (addM z.A z.Δ).b
        x0 := fun i => if i.val == 0 then z.x0 else z.y0
        x1 := fun i => if i.val == 0 then z.x1 else z.y1 }
    have hp := programPull p emb (C := vecSpaceInputs o05Plane) (by
      rintro f (rfl | rfl | ⟨i, hi⟩)
      · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact .add (.base _ (Or.inl (Or.inl rfl)))
                   (.base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
      · match i with
        | ⟨0, _⟩ =>
          rcases hi with rfl | rfl | rfl | rfl
          · exact .base _ (Or.inl (Or.inl rfl))
          · exact .base _ (Or.inl (Or.inr (Or.inl rfl)))
          · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | ⟨1, _⟩ =>
          rcases hi with rfl | rfl | rfl | rfl
          · exact .base _ (Or.inr (Or.inl (Or.inl rfl)))
          · exact .base _ (Or.inr (Or.inl (Or.inr (Or.inl rfl))))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        | ⟨_ + 2, hlt⟩ => omega)
    have h8 : 8 ≤ k := by
      refine all_9_O05_spaces_col_lower o05Plane
        ⟨Matrix.identity, Matrix.identity, rfl, rfl, fun Δ hΔ => by
          have : multiply (multiply Matrix.identity Δ) Matrix.identity = Δ := by
            rcases Δ with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl
          rw [this]; exact hΔ⟩ ?_
      apply decode hp
      rintro f (rfl | rfl | rfl | rfl)
      · exact .base _ ⟨_, ⟨⟨0, by omega⟩, Or.inl rfl⟩, rfl⟩
      · refine .base _ ⟨_, ⟨⟨0, by omega⟩, Or.inr rfl⟩, ?_⟩
        funext z; simp only [pull, emb, beq_self_eq_true, ↓reduceIte]
        cases z.A.a <;> cases z.A.d <;> cases z.A.c <;> cases z.x0 <;> cases z.x1 <;> rfl
      · exact .base _ ⟨_, ⟨⟨1, by omega⟩, Or.inl rfl⟩, rfl⟩
      · refine .base _ ⟨_, ⟨⟨1, by omega⟩, Or.inr rfl⟩, ?_⟩
        funext z
        have hc0 : z.Δ.c = false := z.inL.1
        have had : z.Δ.a = z.Δ.d := z.inL.2
        simp only [pull, emb, addM, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hc0, had]
        cases z.A.a <;> cases z.A.c <;> cases z.A.d <;> cases z.Δ.d <;> cases z.y0 <;> cases z.y1 <;> rfl
    omega
  | succ m ih =>
    let n := m + 2
    have p' : Program k (o05VecInputs (n + 1)) (o05VecOutputs (n + 1)) := p
    let rest : List (Signal (O05VecDom n)) :=
      (List.finRange n).flatMap (fun i =>
        [fun z => xor (z.a i && z.x0 i) (z.b i && z.x1 i),
         fun z => xor (z.c && z.x0 i) (xor (z.a i) z.t && z.x1 i)])
    let emb : O05VecDom n × Bool × Bool × Bool × Bool → O05VecDom (n + 1) :=
      fun ⟨z, aS, bS, x0S, x1S⟩ =>
        { c := z.c, t := z.t,
          a := Fin.lastCases aS z.a, b := Fin.lastCases bS z.b,
          x0 := Fin.lastCases x0S z.x0, x1 := Fin.lastCases x1S z.x1 }
    let Cpull : Family (O05VecDom n × Bool × Bool × Bool × Bool) := fun f =>
      (∃ g, o05VecInputs n g ∧ f = fun w => g w.1) ∨
      f = (fun w => w.2.1) ∨ f = (fun w => w.2.2.1) ∨
      f = (fun w => w.2.2.2.1) ∨ f = (fun w => w.2.2.2.2)
    have hp := programPull p' emb (C := Cpull) (by
      rintro f (rfl | rfl | ⟨i, hi⟩)
      · exact .base _ (Or.inl ⟨fun z => z.c, Or.inl rfl, rfl⟩)
      · exact .base _ (Or.inl ⟨fun z => z.t, Or.inr (Or.inl rfl), rfl⟩)
      · revert hi
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rintro (rfl | rfl | rfl | rfl)
          · exact .base _ (Or.inr (Or.inl (by funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb])))
          · exact .base _ (Or.inr (Or.inr (Or.inl (by funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb]))))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl (by funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb])))))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (by funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb])))))
        · rintro (rfl | rfl | rfl | rfl)
          · exact .base _ (Or.inl ⟨fun z => z.a j, Or.inr (Or.inr ⟨j, Or.inl rfl⟩),
              by funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb]⟩)
          · exact .base _ (Or.inl ⟨fun z => z.b j, Or.inr (Or.inr ⟨j, Or.inr (Or.inl rfl)⟩),
              by funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb]⟩)
          · exact .base _ (Or.inl ⟨fun z => z.x0 j, Or.inr (Or.inr ⟨j, Or.inr (Or.inr (Or.inl rfl))⟩),
              by funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb]⟩)
          · exact .base _ (Or.inl ⟨fun z => z.x1 j, Or.inr (Or.inr ⟨j, Or.inr (Or.inr (Or.inr rfl))⟩),
              by funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb]⟩))
    have pblock : Program k Cpull (fun f =>
        (∃ g ∈ rest, f = fun w => g w.1) ∨
        f = (fun w => xor (w.2.1 && w.2.2.2.1) (w.2.2.1 && w.2.2.2.2)) ∨
        f = (fun w => xor (w.1.c && w.2.2.2.1) (xor w.2.1 w.1.t && w.2.2.2.2))) := by
      apply decode hp
      rintro f (⟨g, hg, rfl⟩ | rfl | rfl)
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · refine .base _ ⟨_, ⟨j.castSucc, Or.inl rfl⟩, ?_⟩
          funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb]
        · refine .base _ ⟨_, ⟨j.castSucc, Or.inr rfl⟩, ?_⟩
          funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb]
      · refine .base _ ⟨_, ⟨Fin.last n, Or.inl rfl⟩, ?_⟩
        funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb]
      · refine .base _ ⟨_, ⟨Fin.last n, Or.inr rfl⟩, ?_⟩
        funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb]
    have hcSurj : ∀ b : Bool, ∃ z : O05VecDom n, z.c = b := fun b =>
      ⟨{ c := b, t := false, a := fun _ => false, b := fun _ => false,
         x0 := fun _ => false, x1 := fun _ => false }, rfl⟩
    obtain ⟨r, hr, pr⟩ := peel_o05_block_3
      (fun z : O05VecDom n => z.c) (fun z : O05VecDom n => z.t) hcSurj rest pblock
    have pr' : Program r (o05VecInputs n) (o05VecOutputs n) := by
      apply decode pr
      rintro f ⟨j, rfl | rfl⟩
      · exact .base _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, .head _⟩)
      · exact .base _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, .tail _ (.head _)⟩)
    have hprev := ih (by omega) pr'
    omega

/-- **All-9-Spaces `O05` All-`s` Lower Bound (`3s + 2 ≤ MC`, all `s ≥ 2`).** -/
theorem all_9_O05_spaces_batch_lower (L : M → Prop)
    (hconj : ContainsConjugate o05Plane L) (s : Nat) (hs : 2 ≤ s)
    {k : Nat} (p : Program k (vecBatchInputs L s) (vecBatchOutputs L s)) : 3 * s + 2 ≤ k := by
  obtain ⟨P, Q, hP, hQ, hsub⟩ := hconj
  have p0 := vec_batch_conjugate_lower P Q hP hQ hsub p
  let emb : O05VecDom s → VecBatchDom o05Plane s := fun z =>
    { A := fun i => ⟨z.a i, z.b i, z.c, xor (z.a i) z.t⟩
      pairDiff := fun i j =>
        ⟨Bool.xor_self _, by
          show xor (z.a i) (z.a j) = xor (xor (z.a i) z.t) (xor (z.a j) z.t)
          cases z.a i <;> cases z.a j <;> cases z.t <;> rfl⟩
      x0 := z.x0, x1 := z.x1 }
  have hp := programPull p0 emb (C := o05VecInputs s) (by
    rintro f (⟨i, hA⟩ | ⟨i, rfl | rfl⟩)
    · rcases hA with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inr (Or.inr ⟨i, Or.inl rfl⟩))
      · exact .base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩))
      · exact .base _ (Or.inl rfl)
      · exact .add (.base _ (Or.inr (Or.inr ⟨i, Or.inl rfl⟩))) (.base _ (Or.inr (Or.inl rfl)))
    · exact .base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩))
    · exact .base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩)))
  apply o05_vec_batch_lower s hs
  apply decode hp
  rintro f ⟨i, rfl | rfl⟩
  · exact .base _ ⟨_, ⟨i, Or.inl rfl⟩, rfl⟩
  · exact .base _ ⟨_, ⟨i, Or.inr rfl⟩, rfl⟩

/-! #### Pure-Algebra 3-Gate Peel for `O07` (`𝔽₄` Field Plane) -/

private theorem o07_subcase_1a_or_1b {U : Type} {r : Nat} {K : (U → Bool) → Prop}
    {gate y0 y1 : U × PrivateVariables.Bits 4 → Bool}
    {rest : List (U → Bool)}
    (emb : (U × Bool) × PrivateVariables.Bits 2 → U × PrivateVariables.Bits 4)
    (hemb_fst : ∀ z, (emb z).1 = z.1.1)
    (move : ∀ h, PrivateVariables.Mixed 4 K h →
      PrivateVariables.Aff
        (PrivateVariables.Mixed 2 (fun h' : U × Bool → Bool =>
          (∃ g, K g ∧ h' = fun um => g um.1) ∨ h' = Prod.snd))
        (PrivateVariables.pull emb h))
    (hgate : PrivateVariables.pull emb gate = fun _ => false)
    (tail : PrivateVariables.Program r
      (fun h => PrivateVariables.Mixed 4 K h ∨ h = gate)
      (y0 :: y1 :: rest.map (fun g p => g p.1)))
    (tc0 tc1 : ((U × Bool) → Bool) × ((U × Bool) → PrivateVariables.Bits 2))
    (htc0 : PrivateVariables.pull emb y0 =
      fun z => PrivateVariables.target 2 tc0.1 tc0.2 z.1 z.2)
    (htc1 : PrivateVariables.pull emb y1 =
      fun z => PrivateVariables.target 2 tc1.1 tc1.2 z.1 z.2)
    (hindep : PrivateVariables.MultiIndep 2 [tc0, tc1]) :
    ∃ r', r = 2 + r' ∧ PrivateVariables.Program r' K rest := by
  let K' : (U × Bool → Bool) → Prop := fun h' =>
    (∃ g, K g ∧ h' = fun um => g um.1) ∨ h' = Prod.snd
  have p1 : PrivateVariables.Program r (PrivateVariables.Mixed 2 K')
      ((y0 :: y1 :: rest.map (fun g p => g p.1)).map (PrivateVariables.pull emb)) := by
    apply tail.transport
    rintro h (hh | rfl)
    · exact move h hh
    · rw [hgate]; exact .const false
  have hsub : ∀ tc ∈ ([tc0, tc1] : List _),
      (fun z : (U × Bool) × PrivateVariables.Bits 2 =>
        PrivateVariables.target 2 tc.1 tc.2 z.1 z.2) ∈
      (y0 :: y1 :: rest.map (fun g p => g p.1)).map (PrivateVariables.pull emb) := by
    intro tc htc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htc
    rcases htc with rfl | rfl
    · rw [← htc0]; exact .head _
    · rw [← htc1]; exact .tail _ (.head _)
  obtain ⟨r', sec, hr', p2⟩ := PrivateVariables.eliminate_multi r 2 K' [tc0, tc1] hindep _ hsub p1
  have p3 := p2.transport (s := fun u : U => (u, false)) (C := K) (fun h hh => by
    rcases hh with ⟨g, hg, rfl⟩ | rfl
    · exact .signal hg
    · exact .const false)
  refine ⟨r', hr', p3.outputs (fun g hg => ?_)⟩
  apply List.mem_map.mpr
  refine ⟨fun um : U × Bool => g um.1, ?_, funext fun u => rfl⟩
  apply List.mem_map.mpr
  refine ⟨fun z : (U × Bool) × PrivateVariables.Bits 2 => g z.1.1, ?_, funext fun um => rfl⟩
  apply List.Mem.tail; apply List.Mem.tail
  apply List.mem_map.mpr
  exact ⟨fun p => g p.1, List.mem_map.mpr ⟨g, hg, rfl⟩,
    funext fun z => by simp [PrivateVariables.pull, hemb_fst]⟩

private theorem o07_subcase_1c_finish {U : Type} {r : Nat} {K : (U → Bool) → Prop}
    {gate y0 y1 : U × PrivateVariables.Bits 4 → Bool}
    {rest : List (U → Bool)}
    (emb1 : (U × PrivateVariables.Bits 2) × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 4)
    (hemb1_fst : ∀ z, (emb1 z).1 = z.1.1)
    (move1 : ∀ h, PrivateVariables.Mixed 4 K h →
      PrivateVariables.Aff (PrivateVariables.Mixed 1 (PrivateVariables.Mixed 2 K))
        (PrivateVariables.pull emb1 h))
    (hgate : PrivateVariables.pull emb1 gate = fun _ => false)
    (tail : PrivateVariables.Program r
      (fun h => PrivateVariables.Mixed 4 K h ∨ h = gate)
      (y0 :: y1 :: rest.map (fun g p => g p.1)))
    (b1 s1 : U × PrivateVariables.Bits 2 → Bool)
    (hs1 : ∀ c : Bool, ∃ u1 : U × PrivateVariables.Bits 2, s1 u1 = c)
    (hy0_tgt : PrivateVariables.pull emb1 y0 =
      fun z => PrivateVariables.target 1 b1 (fun u1 => (s1 u1, ())) z.1 z.2)
    (gA gB : U × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 2)
    (hgA_fst : ∀ z, (gA z).1 = z.1) (hgB_fst : ∀ z, (gB z).1 = z.1)
    (hgA_move : ∀ h, PrivateVariables.Mixed 2 K h →
      PrivateVariables.Aff (PrivateVariables.Mixed 1 K) (PrivateVariables.pull gA h))
    (hgB_move : ∀ h, PrivateVariables.Mixed 2 K h →
      PrivateVariables.Aff (PrivateVariables.Mixed 1 K) (PrivateVariables.pull gB h))
    (cA cB : U → Bool)
    (hsurj_or : (∀ b : Bool, ∃ u : U, cA u = b) ∨ (∀ b : Bool, ∃ u : U, cB u = b))
    (hA_eq : ∀ (sec : U × PrivateVariables.Bits 2 → PrivateVariables.Bits 1)
               (u : U) (t : Bool),
      y1 (emb1 (gA (u, (t, ())), sec (gA (u, (t, ()))))) = (cA u && t))
    (hB_eq : ∀ (sec : U × PrivateVariables.Bits 2 → PrivateVariables.Bits 1)
               (u : U) (t : Bool),
      xor (y0 (emb1 (gB (u, (t, ())), sec (gB (u, (t, ()))))))
          (y1 (emb1 (gB (u, (t, ())), sec (gB (u, (t, ())))))) = (cB u && t)) :
    ∃ r', r = 2 + r' ∧ PrivateVariables.Program r' K rest := by
  -- Prepend y0 ⊕ y1 to the outputs of tail (0 extra gates)
  have tail_xor := pv_add_xor_output (.head _) (.tail _ (.head _)) tail
  -- Transport along emb1 (`gate` vanishes!)
  have p1 : PrivateVariables.Program r (PrivateVariables.Mixed 1 (PrivateVariables.Mixed 2 K))
      (((fun d => xor (y0 d) (y1 d)) :: y0 :: y1 :: rest.map (fun g p => g p.1)).map
        (PrivateVariables.pull emb1)) := by
    apply tail_xor.transport
    rintro h (hh | rfl)
    · exact move1 h hh
    · rw [hgate]; exact .const false
  have hmem1 : (fun z : (U × PrivateVariables.Bits 2) × PrivateVariables.Bits 1 =>
      PrivateVariables.target 1 b1 (fun u1 => (s1 u1, ())) z.1 z.2) ∈
      ((fun d => xor (y0 d) (y1 d)) :: y0 :: y1 :: rest.map (fun g p => g p.1)).map
        (PrivateVariables.pull emb1) := by
    rw [← hy0_tgt]; exact .tail _ (.head _)
  -- Eliminate the single private matrix bit (-1 gate)
  obtain ⟨r1, sec, hr1, p2⟩ := PrivateVariables.eliminate_section r 1 (PrivateVariables.Mixed 2 K)
    b1 (fun u1 => (s1 u1, ())) (surj_bits1 s1 hs1) _ hmem1 p1
  rcases hsurj_or with hA_surj | hB_surj
  · -- Guard A on y1' (-1 gate)
    have p3 := p2.transport hgA_move
    have hmemA : (fun z : U × PrivateVariables.Bits 1 =>
        PrivateVariables.target 1 (fun _ => false) (fun u => (cA u, ())) z.1 z.2) ∈
        ((((fun d => xor (y0 d) (y1 d)) :: y0 :: y1 :: rest.map (fun g p => g p.1)).map
          (PrivateVariables.pull emb1)).map (PrivateVariables.pull (PrivateVariables.liftSection sec))).map
          (PrivateVariables.pull gA) := by
      apply List.mem_map.mpr
      refine ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨y1, .tail _ (.tail _ (.head _)), rfl⟩, rfl⟩, ?_⟩
      funext ⟨u, ⟨t, ()⟩⟩
      simp only [PrivateVariables.pull, PrivateVariables.liftSection,
        PrivateVariables.target, PrivateVariables.dot, Bool.xor_false, Bool.false_xor]
      exact hA_eq sec u t
    obtain ⟨r', v, hr', p4⟩ := PrivateVariables.eliminate_section r1 1 K
      (fun _ => false) (fun u => (cA u, ())) (surj_bits1 cA hA_surj) _ hmemA p3
    refine ⟨r', by omega, p4.outputs (fun g hg => ?_)⟩
    apply List.mem_map.mpr
    refine ⟨fun z : U × PrivateVariables.Bits 1 => g z.1, ?_, funext fun u => rfl⟩
    apply List.mem_map.mpr
    refine ⟨fun u1 : U × PrivateVariables.Bits 2 => g u1.1, ?_,
      funext fun z => by simp [PrivateVariables.pull, hgA_fst]⟩
    apply List.mem_map.mpr
    refine ⟨fun z : (U × PrivateVariables.Bits 2) × PrivateVariables.Bits 1 => g z.1.1, ?_,
      funext fun u1 => rfl⟩
    apply List.mem_map.mpr
    exact ⟨fun p => g p.1, .tail _ (.tail _ (.tail _ (List.mem_map.mpr ⟨g, hg, rfl⟩))),
      funext fun z => by simp [PrivateVariables.pull, hemb1_fst]⟩
  · -- Guard B on (y0 ⊕ y1)' (-1 gate)
    have p3 := p2.transport hgB_move
    have hmemB : (fun z : U × PrivateVariables.Bits 1 =>
        PrivateVariables.target 1 (fun _ => false) (fun u => (cB u, ())) z.1 z.2) ∈
        ((((fun d => xor (y0 d) (y1 d)) :: y0 :: y1 :: rest.map (fun g p => g p.1)).map
          (PrivateVariables.pull emb1)).map (PrivateVariables.pull (PrivateVariables.liftSection sec))).map
          (PrivateVariables.pull gB) := by
      apply List.mem_map.mpr
      refine ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨fun d => xor (y0 d) (y1 d), .head _, rfl⟩, rfl⟩, ?_⟩
      funext ⟨u, ⟨t, ()⟩⟩
      simp only [PrivateVariables.pull, PrivateVariables.liftSection,
        PrivateVariables.target, PrivateVariables.dot, Bool.xor_false, Bool.false_xor]
      exact hB_eq sec u t
    obtain ⟨r', v, hr', p4⟩ := PrivateVariables.eliminate_section r1 1 K
      (fun _ => false) (fun u => (cB u, ())) (surj_bits1 cB hB_surj) _ hmemB p3
    refine ⟨r', by omega, p4.outputs (fun g hg => ?_)⟩
    apply List.mem_map.mpr
    refine ⟨fun z : U × PrivateVariables.Bits 1 => g z.1, ?_, funext fun u => rfl⟩
    apply List.mem_map.mpr
    refine ⟨fun u1 : U × PrivateVariables.Bits 2 => g u1.1, ?_,
      funext fun z => by simp [PrivateVariables.pull, hgB_fst]⟩
    apply List.mem_map.mpr
    refine ⟨fun z : (U × PrivateVariables.Bits 2) × PrivateVariables.Bits 1 => g z.1.1, ?_,
      funext fun u1 => rfl⟩
    apply List.mem_map.mpr
    exact ⟨fun p => g p.1, .tail _ (.tail _ (.tail _ (List.mem_map.mpr ⟨g, hg, rfl⟩))),
      funext fun z => by simp [PrivateVariables.pull, hemb1_fst]⟩

private theorem peel_o07_nonzero_L1 {U : Type} {r : Nat} {K : (U → Bool) → Prop}
    (uSig vSig : U → Bool)
    (huv : ∀ bu bv : Bool, ∃ u : U, uSig u = bu ∧ vSig u = bv)
    (rest : List (U → Bool))
    (f : U → Bool) (hfK : PrivateVariables.Aff K f)
    (α β ξ0 ξ1 : Bool) (hnz : ¬ (α = false ∧ β = false ∧ ξ0 = false ∧ ξ1 = false))
    (gate : U × PrivateVariables.Bits 4 → Bool)
    (hkill : ∀ p, PrivateVariables.mix 4 f (α, β, ξ0, ξ1, ()) p = false → gate p = false)
    (tail : PrivateVariables.Program r
      (fun h => PrivateVariables.Mixed 4 K h ∨ h = gate)
      ((fun p : U × PrivateVariables.Bits 4 => xor (p.2.1 && p.2.2.2.1) (p.2.2.1 && p.2.2.2.2.1)) ::
       (fun p : U × PrivateVariables.Bits 4 =>
          xor (xor p.2.2.1 (uSig p.1) && p.2.2.2.1)
              (xor (xor p.2.1 p.2.2.1) (vSig p.1) && p.2.2.2.2.1)) ::
       rest.map (fun g p => g p.1))) :
    ∃ r', r = 2 + r' ∧ PrivateVariables.Program r' K rest := by
  obtain ⟨u0, _, _⟩ := huv false false
  let K' : (U × Bool → Bool) → Prop := fun h' =>
    (∃ g, K g ∧ h' = fun um => g um.1) ∨ h' = Prod.snd
  have hfK' : PrivateVariables.Aff K' (fun um : U × Bool => f um.1) :=
    hfK.transport (fun g hg => .signal (Or.inl ⟨g, hg, rfl⟩))
  -- Helper for 1a/1b move proofs
  have hmove_2 : ∀ (emb : (U × Bool) × PrivateVariables.Bits 2 → U × PrivateVariables.Bits 4)
      (cA cB cX0 cX1 : U × Bool → Bool)
      (hcA : PrivateVariables.Aff K' cA) (hcB : PrivateVariables.Aff K' cB)
      (hcX0 : PrivateVariables.Aff K' cX0) (hcX1 : PrivateVariables.Aff K' cX1)
      (a0 a1 b0 b1 x00 x01 x10 x11 : Bool)
      (hemb : ∀ um v0 v1, emb (um, (v0, v1, ())) =
        (um.1,
          (xor (cA um) (xor (a0 && v0) (a1 && v1)),
           xor (cB um) (xor (b0 && v0) (b1 && v1)),
           xor (cX0 um) (xor (x00 && v0) (x01 && v1)),
           xor (cX1 um) (xor (x10 && v0) (x11 && v1)), ()))),
      ∀ h, PrivateVariables.Mixed 4 K h →
        PrivateVariables.Aff (PrivateVariables.Mixed 2 K') (PrivateVariables.pull emb h) := by
    intro emb cA cB cX0 cX1 hcA hcB hcX0 hcX1 a0 a1 b0 b1 x00 x01 x10 x11 hemb
    rintro h ⟨e, ⟨m0, m1, m2, m3, ⟨⟩⟩, he, rfl⟩
    apply PrivateVariables.Aff.signal
    refine ⟨fun um => xor (e um.1)
              (xor (m0 && cA um) (xor (m1 && cB um) (xor (m2 && cX0 um) (m3 && cX1 um)))),
            (xor (m0 && a0) (xor (m1 && b0) (xor (m2 && x00) (m3 && x10))),
             xor (m0 && a1) (xor (m1 && b1) (xor (m2 && x01) (m3 && x11))), ()),
            .add (he.transport (fun g hg => .signal (Or.inl ⟨g, hg, rfl⟩)))
              (.add (pv_aff_scale m0 hcA)
                (.add (pv_aff_scale m1 hcB) (.add (pv_aff_scale m2 hcX0) (pv_aff_scale m3 hcX1)))),
            ?_⟩
    funext ⟨um, ⟨v0, v1, ⟨⟩⟩⟩
    simp only [PrivateVariables.pull, hemb, PrivateVariables.mix, PrivateVariables.dot, Bool.xor_false]
    generalize e um.1 = eu; generalize cA um = ca; generalize cB um = cb
    generalize cX0 um = cx; generalize cX1 um = cy
    have hlin : ∀ (m c p q v w : Bool),
        (m && xor c (xor (p && v) (q && w))) =
        xor (m && c) (xor ((m && p) && v) ((m && q) && w)) := by decide
    rw [hlin m0 ca a0 a1 v0 v1, hlin m1 cb b0 b1 v0 v1,
        hlin m2 cx x00 x01 v0 v1, hlin m3 cy x10 x11 v0 v1]
    have hrearr : ∀ (z0 c0 c1 c2 c3 p0 p1 p2 p3 q0 q1 q2 q3 : Bool),
        xor z0 (xor (xor c0 (xor p0 q0)) (xor (xor c1 (xor p1 q1))
          (xor (xor c2 (xor p2 q2)) (xor c3 (xor p3 q3))))) =
        xor (xor z0 (xor c0 (xor c1 (xor c2 c3))))
            (xor (xor p0 (xor p1 (xor p2 p3))) (xor q0 (xor q1 (xor q2 q3)))) := by
      intro z0 c0 c1 c2 c3 p0 p1 p2 p3 q0 q1 q2 q3
      simp only [Bool.xor_left_comm, Bool.xor_comm]
    have hdist : ∀ (u0 u1 u2 u3 v : Bool),
        (xor u0 (xor u1 (xor u2 u3)) && v) =
        xor (u0 && v) (xor (u1 && v) (xor (u2 && v) (u3 && v))) := by decide
    rw [hdist _ _ _ _ v0, hdist _ _ _ _ v1]
    exact hrearr _ _ _ _ _ _ _ _ _ _ _ _ _
  by_cases hξ : ξ0 = false ∧ ξ1 = false
  · -- Subcase 1a: `(ξ0, ξ1) = (false, false)`, `(α, β) ≠ (false, false)`
    obtain ⟨rfl, rfl⟩ := hξ
    cases α <;> cases β
    · exact absurd ⟨rfl, rfl, rfl, rfl⟩ hnz
    · -- (0, 1): b = f u, free a = m, private (x0, x1)
      let emb : (U × Bool) × PrivateVariables.Bits 2 → U × PrivateVariables.Bits 4 :=
        fun ⟨⟨u, m⟩, ⟨x0, x1, ()⟩⟩ => (u, (m, f u, x0, x1, ()))
      refine o07_subcase_1a_or_1b emb (fun _ => rfl)
        (hmove_2 emb Prod.snd (fun um => f um.1) (fun _ => false) (fun _ => false)
          (.signal (Or.inr rfl)) hfK' (.const false) (.const false)
          false false false false true false false true (fun ⟨_, _⟩ _ _ => by simp [emb]))
        (funext fun ⟨⟨u, m⟩, ⟨x0, x1, ()⟩⟩ => hkill _ (by
          simp [emb, PrivateVariables.mix, PrivateVariables.dot]))
        tail
        (fun _ => false, fun um => (um.2, f um.1, ()))
        (fun _ => false, fun um => (xor (f um.1) (uSig um.1), xor (xor um.2 (f um.1)) (vSig um.1), ()))
        (funext fun ⟨⟨u, m⟩, ⟨x0, x1, ()⟩⟩ => by
          simp [PrivateVariables.pull, emb, PrivateVariables.target, PrivateVariables.dot])
        (funext fun ⟨⟨u, m⟩, ⟨x0, x1, ()⟩⟩ => by
          simp [PrivateVariables.pull, emb, PrivateVariables.target, PrivateVariables.dot])
        (by
          rintro ⟨v0, v1, ⟨⟩⟩ hv
          cases v0
          · cases v1
            · exact absurd rfl hv
            · refine ⟨_, .tail _ (.head _), (u0, false), (u0, true), ?_⟩
              simp only [PrivateVariables.dot, Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
              cases f u0 <;> cases vSig u0 <;> decide
          · refine ⟨_, .head _, (u0, false), (u0, true), ?_⟩
            simp only [PrivateVariables.dot, Bool.and_true, Bool.xor_false]
            cases f u0 <;> cases v1 <;> decide)
    · -- (1, 0): a = f u, free b = m, private (x0, x1)
      let emb : (U × Bool) × PrivateVariables.Bits 2 → U × PrivateVariables.Bits 4 :=
        fun ⟨⟨u, m⟩, ⟨x0, x1, ()⟩⟩ => (u, (f u, m, x0, x1, ()))
      refine o07_subcase_1a_or_1b emb (fun _ => rfl)
        (hmove_2 emb (fun um => f um.1) Prod.snd (fun _ => false) (fun _ => false)
          hfK' (.signal (Or.inr rfl)) (.const false) (.const false)
          false false false false true false false true (fun ⟨_, _⟩ _ _ => by simp [emb]))
        (funext fun ⟨⟨u, m⟩, ⟨x0, x1, ()⟩⟩ => hkill _ (by
          simp [emb, PrivateVariables.mix, PrivateVariables.dot]))
        tail
        (fun _ => false, fun um => (f um.1, um.2, ()))
        (fun _ => false, fun um => (xor um.2 (uSig um.1), xor (xor (f um.1) um.2) (vSig um.1), ()))
        (funext fun ⟨⟨u, m⟩, ⟨x0, x1, ()⟩⟩ => by
          simp [PrivateVariables.pull, emb, PrivateVariables.target, PrivateVariables.dot])
        (funext fun ⟨⟨u, m⟩, ⟨x0, x1, ()⟩⟩ => by
          simp [PrivateVariables.pull, emb, PrivateVariables.target, PrivateVariables.dot])
        (by
          rintro ⟨v0, v1, ⟨⟩⟩ hv
          cases v1
          · cases v0
            · exact absurd rfl hv
            · refine ⟨_, .tail _ (.head _), (u0, false), (u0, true), ?_⟩
              simp only [PrivateVariables.dot, Bool.and_false, Bool.and_true, Bool.xor_false]
              cases uSig u0 <;> decide
          · refine ⟨_, .head _, (u0, false), (u0, true), ?_⟩
            simp only [PrivateVariables.dot, Bool.and_true, Bool.xor_false]
            cases f u0 <;> cases v0 <;> decide)
    · -- (1, 1): a = m ⊕ f u, free b = m, private (x0, x1)
      let emb : (U × Bool) × PrivateVariables.Bits 2 → U × PrivateVariables.Bits 4 :=
        fun ⟨⟨u, m⟩, ⟨x0, x1, ()⟩⟩ => (u, (xor m (f u), m, x0, x1, ()))
      refine o07_subcase_1a_or_1b emb (fun _ => rfl)
        (hmove_2 emb (fun um => xor um.2 (f um.1)) Prod.snd (fun _ => false) (fun _ => false)
          (.add (.signal (Or.inr rfl)) hfK') (.signal (Or.inr rfl)) (.const false) (.const false)
          false false false false true false false true (fun ⟨_, _⟩ _ _ => by simp [emb]))
        (funext fun ⟨⟨u, m⟩, ⟨x0, x1, ()⟩⟩ => hkill _ (by
          simp only [emb, PrivateVariables.mix, PrivateVariables.dot,
            Bool.true_and, Bool.false_and, Bool.xor_false]
          cases f u <;> cases m <;> rfl))
        tail
        (fun _ => false, fun um => (xor um.2 (f um.1), um.2, ()))
        (fun _ => false, fun um => (xor um.2 (uSig um.1), xor (f um.1) (vSig um.1), ()))
        (funext fun ⟨⟨u, m⟩, ⟨x0, x1, ()⟩⟩ => by
          simp [PrivateVariables.pull, emb, PrivateVariables.target, PrivateVariables.dot])
        (funext fun ⟨⟨u, m⟩, ⟨x0, x1, ()⟩⟩ => by
          simp only [PrivateVariables.pull, emb, PrivateVariables.target, PrivateVariables.dot,
            Bool.xor_false, Bool.false_xor]
          cases m <;> cases f u <;> cases uSig u <;> cases vSig u <;> cases x0 <;> cases x1 <;> rfl)
        (by
          rintro ⟨v0, v1, ⟨⟩⟩ hv
          cases v0 <;> cases v1
          · exact absurd rfl hv
          · refine ⟨_, .head _, (u0, false), (u0, true), ?_⟩
            simp [PrivateVariables.dot]
          · refine ⟨_, .head _, (u0, false), (u0, true), ?_⟩
            simp only [PrivateVariables.dot, Bool.and_false, Bool.and_true, Bool.xor_false]
            cases f u0 <;> decide
          · refine ⟨_, .tail _ (.head _), (u0, false), (u0, true), ?_⟩
            simp only [PrivateVariables.dot, Bool.and_true, Bool.xor_false]
            cases uSig u0 <;> cases f u0 <;> cases vSig u0 <;> decide)
  · by_cases hαβ : α = false ∧ β = false
    · -- Subcase 1b: `(α, β) = (false, false)`, `(ξ0, ξ1) ≠ (false, false)`
      obtain ⟨rfl, rfl⟩ := hαβ
      cases ξ0 <;> cases ξ1
      · exact absurd ⟨rfl, rfl⟩ hξ
      · -- (0, 1): x1 = f u, free x0 = t, private (a, b)
        let emb : (U × Bool) × PrivateVariables.Bits 2 → U × PrivateVariables.Bits 4 :=
          fun ⟨⟨u, t⟩, ⟨a, b, ()⟩⟩ => (u, (a, b, t, f u, ()))
        refine o07_subcase_1a_or_1b emb (fun _ => rfl)
          (hmove_2 emb (fun _ => false) (fun _ => false) Prod.snd (fun um => f um.1)
            (.const false) (.const false) (.signal (Or.inr rfl)) hfK'
            true false false true false false false false (fun ⟨_, _⟩ _ _ => by simp [emb]))
          (funext fun ⟨⟨u, t⟩, ⟨a, b, ()⟩⟩ => hkill _ (by
            simp [emb, PrivateVariables.mix, PrivateVariables.dot]))
          tail
          (fun _ => false, fun um => (um.2, f um.1, ()))
          (fun um => xor (uSig um.1 && um.2) (vSig um.1 && f um.1),
           fun um => (f um.1, xor um.2 (f um.1), ()))
          (funext fun ⟨⟨u, t⟩, ⟨a, b, ()⟩⟩ => by
            simp [PrivateVariables.pull, emb, PrivateVariables.target, PrivateVariables.dot, Bool.and_comm])
          (funext fun ⟨⟨u, t⟩, ⟨a, b, ()⟩⟩ => by
            simp only [PrivateVariables.pull, emb, PrivateVariables.target, PrivateVariables.dot, Bool.xor_false]
            cases a <;> cases b <;> cases t <;> cases f u <;> cases uSig u <;> cases vSig u <;> rfl)
          (by
            rintro ⟨v0, v1, ⟨⟩⟩ hv
            cases v0
            · cases v1
              · exact absurd rfl hv
              · refine ⟨_, .tail _ (.head _), (u0, false), (u0, true), ?_⟩
                simp only [PrivateVariables.dot, Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
                cases f u0 <;> decide
            · refine ⟨_, .head _, (u0, false), (u0, true), ?_⟩
              simp only [PrivateVariables.dot, Bool.and_true, Bool.xor_false]
              cases f u0 <;> cases v1 <;> decide)
      · -- (1, 0): x0 = f u, free x1 = t, private (a, b)
        let emb : (U × Bool) × PrivateVariables.Bits 2 → U × PrivateVariables.Bits 4 :=
          fun ⟨⟨u, t⟩, ⟨a, b, ()⟩⟩ => (u, (a, b, f u, t, ()))
        refine o07_subcase_1a_or_1b emb (fun _ => rfl)
          (hmove_2 emb (fun _ => false) (fun _ => false) (fun um => f um.1) Prod.snd
            (.const false) (.const false) hfK' (.signal (Or.inr rfl))
            true false false true false false false false (fun ⟨_, _⟩ _ _ => by simp [emb]))
          (funext fun ⟨⟨u, t⟩, ⟨a, b, ()⟩⟩ => hkill _ (by
            simp [emb, PrivateVariables.mix, PrivateVariables.dot]))
          tail
          (fun _ => false, fun um => (f um.1, um.2, ()))
          (fun um => xor (uSig um.1 && f um.1) (vSig um.1 && um.2),
           fun um => (um.2, xor (f um.1) um.2, ()))
          (funext fun ⟨⟨u, t⟩, ⟨a, b, ()⟩⟩ => by
            simp [PrivateVariables.pull, emb, PrivateVariables.target, PrivateVariables.dot, Bool.and_comm])
          (funext fun ⟨⟨u, t⟩, ⟨a, b, ()⟩⟩ => by
            simp only [PrivateVariables.pull, emb, PrivateVariables.target, PrivateVariables.dot, Bool.xor_false]
            cases a <;> cases b <;> cases t <;> cases f u <;> cases uSig u <;> cases vSig u <;> rfl)
          (by
            rintro ⟨v0, v1, ⟨⟩⟩ hv
            cases v1
            · cases v0
              · exact absurd rfl hv
              · refine ⟨_, .tail _ (.head _), (u0, false), (u0, true), ?_⟩
                simp [PrivateVariables.dot]
            · refine ⟨_, .head _, (u0, false), (u0, true), ?_⟩
              simp only [PrivateVariables.dot, Bool.and_true, Bool.xor_false]
              cases f u0 <;> cases v0 <;> decide)
      · -- (1, 1): x0 = t ⊕ f u, free x1 = t, private (a, b)
        let emb : (U × Bool) × PrivateVariables.Bits 2 → U × PrivateVariables.Bits 4 :=
          fun ⟨⟨u, t⟩, ⟨a, b, ()⟩⟩ => (u, (a, b, xor t (f u), t, ()))
        refine o07_subcase_1a_or_1b emb (fun _ => rfl)
          (hmove_2 emb (fun _ => false) (fun _ => false) (fun um => xor um.2 (f um.1)) Prod.snd
            (.const false) (.const false) (.add (.signal (Or.inr rfl)) hfK') (.signal (Or.inr rfl))
            true false false true false false false false (fun ⟨_, _⟩ _ _ => by simp [emb]))
          (funext fun ⟨⟨u, t⟩, ⟨a, b, ()⟩⟩ => hkill _ (by
            simp only [emb, PrivateVariables.mix, PrivateVariables.dot,
              Bool.true_and, Bool.false_and, Bool.xor_false, Bool.false_xor]
            cases f u <;> cases t <;> rfl))
          tail
          (fun _ => false, fun um => (xor um.2 (f um.1), um.2, ()))
          (fun um => xor (uSig um.1 && xor um.2 (f um.1)) (vSig um.1 && um.2),
           fun um => (um.2, f um.1, ()))
          (funext fun ⟨⟨u, t⟩, ⟨a, b, ()⟩⟩ => by
            simp [PrivateVariables.pull, emb, PrivateVariables.target, PrivateVariables.dot, Bool.and_comm])
          (funext fun ⟨⟨u, t⟩, ⟨a, b, ()⟩⟩ => by
            simp only [PrivateVariables.pull, emb, PrivateVariables.target, PrivateVariables.dot, Bool.xor_false]
            cases a <;> cases b <;> cases t <;> cases f u <;> cases uSig u <;> cases vSig u <;> rfl)
          (by
            rintro ⟨v0, v1, ⟨⟩⟩ hv
            cases v0 <;> cases v1
            · exact absurd rfl hv
            · refine ⟨_, .head _, (u0, false), (u0, true), ?_⟩
              simp [PrivateVariables.dot]
            · refine ⟨_, .head _, (u0, false), (u0, true), ?_⟩
              simp only [PrivateVariables.dot, Bool.and_false, Bool.and_true, Bool.xor_false]
              cases f u0 <;> decide
            · refine ⟨_, .tail _ (.head _), (u0, false), (u0, true), ?_⟩
              simp only [PrivateVariables.dot, Bool.and_true, Bool.xor_false]
              cases f u0 <;> decide)
    · -- Subcase 1c: BOTH `(α, β) ≠ (false, false)` AND `(ξ0, ξ1) ≠ (false, false)`!
      let zf : Bool → Bool → Bool := fun x0 x1 => xor (ξ0 && x0) (ξ1 && x1)
      have hzAff : PrivateVariables.Aff (PrivateVariables.Mixed 2 K)
          (fun u1 : U × PrivateVariables.Bits 2 => xor (f u1.1) (zf u1.2.1 u1.2.2.1)) :=
        .signal ⟨f, (ξ0, ξ1, ()), hfK, by
          funext ⟨u, ⟨x0, x1, ()⟩⟩; simp [PrivateVariables.mix, PrivateVariables.dot, zf]⟩
      -- Reusable guard transport lemmas for (t, t), (false, t), (t, false)
      have hguard_tt : ∀ h, PrivateVariables.Mixed 2 K h →
          PrivateVariables.Aff (PrivateVariables.Mixed 1 K)
            (PrivateVariables.pull (fun z : U × PrivateVariables.Bits 1 => (z.1, (z.2.1, z.2.1, ()))) h) := by
        rintro h ⟨e, ⟨m0, m1, ⟨⟩⟩, he, rfl⟩
        apply PrivateVariables.Aff.signal
        refine ⟨e, (xor m0 m1, ()), he, ?_⟩
        funext ⟨u, ⟨t, ()⟩⟩
        simp only [PrivateVariables.pull, PrivateVariables.mix, PrivateVariables.dot, Bool.xor_false]
        cases e u <;> cases m0 <;> cases m1 <;> cases t <;> rfl
      have hguard_0t : ∀ h, PrivateVariables.Mixed 2 K h →
          PrivateVariables.Aff (PrivateVariables.Mixed 1 K)
            (PrivateVariables.pull (fun z : U × PrivateVariables.Bits 1 => (z.1, (false, z.2.1, ()))) h) := by
        rintro h ⟨e, ⟨m0, m1, ⟨⟩⟩, he, rfl⟩
        apply PrivateVariables.Aff.signal
        refine ⟨e, (m1, ()), he, ?_⟩
        funext ⟨u, ⟨t, ()⟩⟩
        simp [PrivateVariables.pull, PrivateVariables.mix, PrivateVariables.dot]
      have hguard_t0 : ∀ h, PrivateVariables.Mixed 2 K h →
          PrivateVariables.Aff (PrivateVariables.Mixed 1 K)
            (PrivateVariables.pull (fun z : U × PrivateVariables.Bits 1 => (z.1, (z.2.1, false, ()))) h) := by
        rintro h ⟨e, ⟨m0, m1, ⟨⟩⟩, he, rfl⟩
        apply PrivateVariables.Aff.signal
        refine ⟨e, (m0, ()), he, ?_⟩
        funext ⟨u, ⟨t, ()⟩⟩
        simp [PrivateVariables.pull, PrivateVariables.mix, PrivateVariables.dot]
      -- Helper for move1 in Subcase 1c
      have hmove1 : ∀ (emb1 : (U × PrivateVariables.Bits 2) × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 4)
          (aU bU : U × PrivateVariables.Bits 2 → Bool)
          (haU : PrivateVariables.Aff (PrivateVariables.Mixed 2 K) aU)
          (hbU : PrivateVariables.Aff (PrivateVariables.Mixed 2 K) bU)
          (aM bM : Bool)
          (hemb1 : ∀ u x0 x1 m, emb1 ((u, (x0, x1, ())), (m, ())) =
            (u, (xor (aU (u, (x0, x1, ()))) (aM && m),
                 xor (bU (u, (x0, x1, ()))) (bM && m), x0, x1, ()))),
          ∀ h, PrivateVariables.Mixed 4 K h →
            PrivateVariables.Aff (PrivateVariables.Mixed 1 (PrivateVariables.Mixed 2 K))
              (PrivateVariables.pull emb1 h) := by
        intro emb1 aU bU haU hbU aM bM hemb1
        rintro h ⟨e, ⟨m0, m1, m2, m3, ⟨⟩⟩, he, rfl⟩
        apply PrivateVariables.Aff.signal
        have he2 : PrivateVariables.Aff (PrivateVariables.Mixed 2 K)
            (fun u1 : U × PrivateVariables.Bits 2 =>
              xor (e u1.1) (xor (m2 && u1.2.1) (m3 && u1.2.2.1))) :=
          .signal ⟨e, (m2, m3, ()), he, by
            funext ⟨u, ⟨x0, x1, ()⟩⟩; simp [PrivateVariables.mix, PrivateVariables.dot]⟩
        refine ⟨fun u1 => xor (xor (e u1.1) (xor (m2 && u1.2.1) (m3 && u1.2.2.1)))
                  (xor (m0 && aU u1) (m1 && bU u1)),
                (xor (m0 && aM) (m1 && bM), ()),
                .add he2 (.add (pv_aff_scale m0 haU) (pv_aff_scale m1 hbU)), ?_⟩
        funext ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨m, ()⟩⟩
        simp only [PrivateVariables.pull, hemb1, PrivateVariables.mix, PrivateVariables.dot, Bool.xor_false]
        generalize e u = eu; generalize aU (u, (x0, x1, ())) = au; generalize bU (u, (x0, x1, ())) = bu
        have hbool : ∀ (eu au bu m0 m1 m2 m3 aM bM m x0 x1 : Bool),
            xor eu (xor (m0 && xor au (aM && m)) (xor (m1 && xor bu (bM && m)) (xor (m2 && x0) (m3 && x1)))) =
            xor (xor (xor eu (xor (m2 && x0) (m3 && x1))) (xor (m0 && au) (m1 && bu)))
                (xor (m0 && aM) (m1 && bM) && m) := by
          intro eu au bu m0 m1 m2 m3 aM bM m x0 x1
          have h1 : (m0 && xor au (aM && m)) = xor (m0 && au) ((m0 && aM) && m) := by
            cases m0 <;> cases au <;> cases aM <;> cases m <;> rfl
          have h2 : (m1 && xor bu (bM && m)) = xor (m1 && bu) ((m1 && bM) && m) := by
            cases m1 <;> cases bu <;> cases bM <;> cases m <;> rfl
          have h3 : (xor (m0 && aM) (m1 && bM) && m) = xor ((m0 && aM) && m) ((m1 && bM) && m) := by
            cases m0 <;> cases aM <;> cases m1 <;> cases bM <;> cases m <;> rfl
          rw [h1, h2, h3]
          simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]
        exact hbool eu au bu m0 m1 m2 m3 aM bM m x0 x1
      cases α <;> cases β
      · exact absurd ⟨rfl, rfl⟩ hαβ
      · -- (0, 1): b = f u ⊕ z(x0, x1), free m = a
        let emb1 : (U × PrivateVariables.Bits 2) × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 4 :=
          fun ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨m, ()⟩⟩ => (u, (m, xor (f u) (zf x0 x1), x0, x1, ()))
        let cA : U → Bool := fun u => xor (uSig u) (xor (f u) ξ0)
        let cB : U → Bool := fun u => xor (xor (uSig u) (vSig u)) (xor (f u) (xor ξ0 ξ1))
        refine o07_subcase_1c_finish emb1 (fun _ => rfl)
          (hmove1 emb1 (fun _ => false) (fun u1 => xor (f u1.1) (zf u1.2.1 u1.2.2.1))
            (.const false) hzAff true false (fun _ _ _ _ => by simp [emb1]))
          (funext fun ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨m, ()⟩⟩ => hkill _ (by
            simp only [emb1, PrivateVariables.mix, PrivateVariables.dot, zf,
              Bool.true_and, Bool.false_and, Bool.xor_false, Bool.false_xor]
            cases f u <;> cases ξ0 <;> cases ξ1 <;> cases x0 <;> cases x1 <;> rfl))
          tail
          (fun u1 => xor (f u1.1) (zf u1.2.1 u1.2.2.1) && u1.2.2.1)
          (fun u1 => u1.2.1)
          (fun b => ⟨(u0, (b, false, ())), rfl⟩)
          (funext fun ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨m, ()⟩⟩ => by
            simp only [PrivateVariables.pull, emb1, PrivateVariables.target, PrivateVariables.dot,
              Bool.xor_false]
            cases m <;> cases f u <;> cases zf x0 x1 <;> cases x0 <;> cases x1 <;> rfl)
          (fun z => (z.1, (z.2.1, false, ()))) (fun z => (z.1, (z.2.1, z.2.1, ())))
          (fun _ => rfl) (fun _ => rfl) hguard_t0 hguard_tt cA cB
          (surj_or_surj u0 cA cB (fun b => by
            obtain ⟨u, _, hv⟩ := huv false (xor ξ1 b)
            refine ⟨u, ?_⟩
            show xor (xor (uSig u) (xor (f u) ξ0)) (xor (xor (uSig u) (vSig u)) (xor (f u) (xor ξ0 ξ1))) = b
            rw [hv]; cases uSig u <;> cases f u <;> cases ξ0 <;> cases ξ1 <;> cases b <;> rfl))
          (fun sec u t => by
            simp only [emb1, cA, zf, Bool.and_false, Bool.xor_false]
            cases f u <;> cases uSig u <;> cases ξ0 <;> cases t <;> rfl)
          (fun sec u t => by
            simp only [emb1, cB, zf]
            generalize (sec (u, (t, t, ()))).1 = m
            cases m <;> cases f u <;> cases uSig u <;> cases vSig u <;>
            cases ξ0 <;> cases ξ1 <;> cases t <;> rfl)
      · -- (1, 0): a = f u ⊕ z(x0, x1), free m = b
        let emb1 : (U × PrivateVariables.Bits 2) × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 4 :=
          fun ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨m, ()⟩⟩ => (u, (xor (f u) (zf x0 x1), m, x0, x1, ()))
        let cA : U → Bool := fun u => xor (xor (uSig u) (vSig u)) (xor (f u) (xor ξ0 ξ1))
        let cB : U → Bool := fun u => xor (vSig u) (xor (f u) ξ1)
        refine o07_subcase_1c_finish emb1 (fun _ => rfl)
          (hmove1 emb1 (fun u1 => xor (f u1.1) (zf u1.2.1 u1.2.2.1)) (fun _ => false)
            hzAff (.const false) false true (fun _ _ _ _ => by simp [emb1]))
          (funext fun ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨m, ()⟩⟩ => hkill _ (by
            simp only [emb1, PrivateVariables.mix, PrivateVariables.dot, zf,
              Bool.true_and, Bool.false_and, Bool.xor_false, Bool.false_xor]
            cases f u <;> cases ξ0 <;> cases ξ1 <;> cases x0 <;> cases x1 <;> rfl))
          tail
          (fun u1 => xor (f u1.1) (zf u1.2.1 u1.2.2.1) && u1.2.1)
          (fun u1 => u1.2.2.1)
          (fun b => ⟨(u0, (false, b, ())), rfl⟩)
          (funext fun ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨m, ()⟩⟩ => by
            simp only [PrivateVariables.pull, emb1, PrivateVariables.target, PrivateVariables.dot,
              Bool.xor_false]
            cases m <;> cases f u <;> cases zf x0 x1 <;> cases x0 <;> cases x1 <;> rfl)
          (fun z => (z.1, (z.2.1, z.2.1, ()))) (fun z => (z.1, (false, z.2.1, ())))
          (fun _ => rfl) (fun _ => rfl) hguard_tt hguard_0t cA cB
          (surj_or_surj u0 cA cB (fun b => by
            obtain ⟨u, hu, _⟩ := huv (xor ξ0 b) false
            refine ⟨u, ?_⟩
            show xor (xor (xor (uSig u) (vSig u)) (xor (f u) (xor ξ0 ξ1))) (xor (vSig u) (xor (f u) ξ1)) = b
            rw [hu]; cases vSig u <;> cases f u <;> cases ξ0 <;> cases ξ1 <;> cases b <;> rfl))
          (fun sec u t => by
            simp only [emb1, cA, zf]
            generalize (sec (u, (t, t, ()))).1 = m
            cases m <;> cases f u <;> cases uSig u <;> cases vSig u <;>
            cases ξ0 <;> cases ξ1 <;> cases t <;> rfl)
          (fun sec u t => by
            simp only [emb1, cB, zf, Bool.and_false, Bool.false_xor]
            generalize (sec (u, (false, t, ()))).1 = m
            cases m <;> cases f u <;> cases vSig u <;> cases ξ1 <;> cases t <;> rfl)
      · -- (1, 1): a = m ⊕ f u ⊕ z(x0, x1), free m = b
        let emb1 : (U × PrivateVariables.Bits 2) × PrivateVariables.Bits 1 → U × PrivateVariables.Bits 4 :=
          fun ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨m, ()⟩⟩ => (u, (xor (xor (f u) (zf x0 x1)) m, m, x0, x1, ()))
        let cA : U → Bool := fun u => xor (vSig u) (xor (f u) ξ1)
        let cB : U → Bool := fun u => xor (uSig u) (xor (f u) ξ0)
        refine o07_subcase_1c_finish emb1 (fun _ => rfl)
          (hmove1 emb1 (fun u1 => xor (f u1.1) (zf u1.2.1 u1.2.2.1)) (fun _ => false)
            hzAff (.const false) true true (fun _ _ _ _ => by simp [emb1]))
          (funext fun ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨m, ()⟩⟩ => hkill _ (by
            simp only [emb1, PrivateVariables.mix, PrivateVariables.dot, zf,
              Bool.true_and, Bool.xor_false]
            cases m <;> cases f u <;> cases ξ0 <;> cases ξ1 <;> cases x0 <;> cases x1 <;> rfl))
          tail
          (fun u1 => xor (f u1.1) (zf u1.2.1 u1.2.2.1) && u1.2.1)
          (fun u1 => xor u1.2.1 u1.2.2.1)
          (fun b => ⟨(u0, (b, false, ())), by simp⟩)
          (funext fun ⟨⟨u, ⟨x0, x1, ()⟩⟩, ⟨m, ()⟩⟩ => by
            simp only [PrivateVariables.pull, emb1, PrivateVariables.target, PrivateVariables.dot,
              Bool.xor_false]
            cases m <;> cases f u <;> cases zf x0 x1 <;> cases x0 <;> cases x1 <;> rfl)
          (fun z => (z.1, (false, z.2.1, ()))) (fun z => (z.1, (z.2.1, false, ())))
          (fun _ => rfl) (fun _ => rfl) hguard_0t hguard_t0 cA cB
          (surj_or_surj u0 cA cB (fun b => by
            obtain ⟨u, hu, hv⟩ := huv (xor (xor ξ0 ξ1) b) false
            refine ⟨u, ?_⟩
            show xor (xor (vSig u) (xor (f u) ξ1)) (xor (uSig u) (xor (f u) ξ0)) = b
            rw [hu, hv]; cases f u <;> cases ξ0 <;> cases ξ1 <;> cases b <;> rfl))
          (fun sec u t => by
            simp only [emb1, cA, zf, Bool.and_false, Bool.false_xor]
            generalize (sec (u, (false, t, ()))).1 = m
            cases m <;> cases f u <;> cases vSig u <;> cases ξ1 <;> cases t <;> rfl)
          (fun sec u t => by
            simp only [emb1, cB, zf, Bool.and_false, Bool.xor_false]
            generalize (sec (u, (t, false, ()))).1 = m
            cases m <;> cases f u <;> cases uSig u <;> cases ξ0 <;> cases t <;> rfl)

/-- **Pure-Algebra 3-Gate Peel for `O07` (`𝔽₄` Field Plane):**
    Peeling one `O07` matrix-vector block
    `(a x₀ ⊕ b x₁, (b ⊕ u(z)) x₀ ⊕ (a ⊕ b ⊕ v(z)) x₁)` with surjective `(u, v)`
    ALWAYS costs at least `3` unrestricted AND gates — zero search! -/
theorem peel_o07_block_3_pv {U : Type} {k : Nat} {K : (U → Bool) → Prop}
    (uSig vSig : U → Bool)
    (huv : ∀ bu bv : Bool, ∃ u : U, uSig u = bu ∧ vSig u = bv)
    (rest : List (U → Bool))
    (p : PrivateVariables.Program k (PrivateVariables.Mixed 4 K)
      ((fun p : U × PrivateVariables.Bits 4 => xor (p.2.1 && p.2.2.2.1) (p.2.2.1 && p.2.2.2.2.1)) ::
       (fun p : U × PrivateVariables.Bits 4 =>
          xor (xor p.2.2.1 (uSig p.1) && p.2.2.2.1)
              (xor (xor p.2.1 p.2.2.1) (vSig p.1) && p.2.2.2.2.1)) ::
       rest.map (fun g p => g p.1))) :
    ∃ r, k = 3 + r ∧ PrivateVariables.Program r K rest := by
  induction k generalizing K with
  | zero =>
    cases p with
    | done hd =>
      exfalso
      obtain ⟨e, ⟨m0, m1, m2, m3, ⟨⟩⟩, _, he⟩ := (hd _ (.head _)).split 4
      obtain ⟨u0, _, _⟩ := huv false false
      have h00 := congrFun he (u0, (false, false, false, false, ()))
      have h10 := congrFun he (u0, (true,  false, false, false, ()))
      have h01 := congrFun he (u0, (false, false, true,  false, ()))
      have h11 := congrFun he (u0, (true,  false, true,  false, ()))
      simp only [PrivateVariables.mix, PrivateVariables.dot,
        Bool.and_false, Bool.false_and, Bool.true_and, Bool.xor_false, Bool.false_xor] at h00 h10 h01 h11
      generalize e u0 = eu at h00 h10 h01 h11
      revert h00 h10 h01 h11
      cases eu <;> cases m0 <;> cases m2 <;> decide
  | succ r ih =>
    cases p with
    | @gate _ _ _ L1 L2 hL1 hL2 tail =>
      obtain ⟨f1, ⟨α1, β1, ξ10, ξ11, ⟨⟩⟩, hf1K, rfl⟩ := hL1.split 4
      obtain ⟨f2, ⟨α2, β2, ξ20, ξ21, ⟨⟩⟩, hf2K, rfl⟩ := hL2.split 4
      by_cases h1nz : ¬ (α1 = false ∧ β1 = false ∧ ξ10 = false ∧ ξ11 = false)
      · obtain ⟨r', hr', pr'⟩ := peel_o07_nonzero_L1 uSig vSig huv rest f1 hf1K α1 β1 ξ10 ξ11 h1nz
          (fun p => PrivateVariables.mix 4 f1 (α1, β1, ξ10, ξ11, ()) p &&
                    PrivateVariables.mix 4 f2 (α2, β2, ξ20, ξ21, ()) p)
          (fun p hp => by simp [hp]) tail
        exact ⟨r', by omega, pr'⟩
      · by_cases h2nz : ¬ (α2 = false ∧ β2 = false ∧ ξ20 = false ∧ ξ21 = false)
        · obtain ⟨r', hr', pr'⟩ := peel_o07_nonzero_L1 uSig vSig huv rest f2 hf2K α2 β2 ξ20 ξ21 h2nz
            (fun p => PrivateVariables.mix 4 f1 (α1, β1, ξ10, ξ11, ()) p &&
                      PrivateVariables.mix 4 f2 (α2, β2, ξ20, ξ21, ()) p)
            (fun p hp => by simp [hp]) tail
          exact ⟨r', by omega, pr'⟩
        · have h1z : α1 = false ∧ β1 = false ∧ ξ10 = false ∧ ξ11 = false := by
            cases α1 <;> cases β1 <;> cases ξ10 <;> cases ξ11 <;> simp_all
          have h2z : α2 = false ∧ β2 = false ∧ ξ20 = false ∧ ξ21 = false := by
            cases α2 <;> cases β2 <;> cases ξ20 <;> cases ξ21 <;> simp_all
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h1z
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h2z
          have pp := PrivateVariables.public_gate 4 tail
          obtain ⟨r', hr', pr'⟩ := ih pp
          exact ⟨r' + 1, by omega, .gate hf1K hf2K pr'⟩

/-- Domain for `s` matrix-vector products on `O07 = f4Plane = {Δ : b = c ∧ a ⊕ b ⊕ d = 0}`. -/
structure O07VecDom (s : Nat) where
  u : Bool
  v : Bool
  a : Fin s → Bool
  b : Fin s → Bool
  x0 : Fin s → Bool
  x1 : Fin s → Bool

def o07VecInputs (s : Nat) : Family (O07VecDom s) := fun f =>
  f = (fun z => z.u) ∨ f = (fun z => z.v) ∨
  (∃ i : Fin s,
    f = (fun z => z.a i) ∨ f = (fun z => z.b i) ∨
    f = (fun z => z.x0 i) ∨ f = (fun z => z.x1 i))

def o07VecOutputs (s : Nat) : Family (O07VecDom s) := fun f =>
  ∃ i : Fin s,
    f = (fun z => xor (z.a i && z.x0 i) (z.b i && z.x1 i)) ∨
    f = (fun z => xor (xor (z.b i) z.u && z.x0 i) (xor (xor (z.a i) (z.b i)) z.v && z.x1 i))

/-- All-`s` lower bound `3s + 2 ≤ k` on `O07VecDom s` for EVERY `s ≥ 2`. -/
theorem o07_vec_batch_lower (s : Nat) (hs : 2 ≤ s) {k : Nat}
    (p : Program k (o07VecInputs s) (o07VecOutputs s)) : 3 * s + 2 ≤ k := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  induction m generalizing k with
  | zero =>
    -- Base case `s = 2`: pull back to `VecSpaceDom f4Plane` and invoke `all_2_O07_spaces_col_lower`
    let emb : VecSpaceDom f4Plane → O07VecDom 2 := fun z =>
      { u := xor z.A.b z.A.c
        v := xor (xor z.A.a z.A.b) z.A.d
        a := fun i => if i.val == 0 then z.A.a else (addM z.A z.Δ).a
        b := fun i => if i.val == 0 then z.A.b else (addM z.A z.Δ).b
        x0 := fun i => if i.val == 0 then z.x0 else z.y0
        x1 := fun i => if i.val == 0 then z.x1 else z.y1 }
    have hp := programPull p emb (C := vecSpaceInputs f4Plane) (by
      rintro f (rfl | rfl | ⟨i, hi⟩)
      · exact .add (.base _ (Or.inl (Or.inr (Or.inl rfl))))
                   (.base _ (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
      · exact .add (.add (.base _ (Or.inl (Or.inl rfl)))
                         (.base _ (Or.inl (Or.inr (Or.inl rfl)))))
                   (.base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
      · match i with
        | ⟨0, _⟩ =>
          rcases hi with rfl | rfl | rfl | rfl
          · exact .base _ (Or.inl (Or.inl rfl))
          · exact .base _ (Or.inl (Or.inr (Or.inl rfl)))
          · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | ⟨1, _⟩ =>
          rcases hi with rfl | rfl | rfl | rfl
          · exact .base _ (Or.inr (Or.inl (Or.inl rfl)))
          · exact .base _ (Or.inr (Or.inl (Or.inr (Or.inl rfl))))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        | ⟨_ + 2, hlt⟩ => omega)
    have h8 : 8 ≤ k := by
      refine all_2_O07_spaces_col_lower f4Plane
        ⟨Matrix.identity, Matrix.identity, rfl, rfl, fun Δ hΔ => by
          have : multiply (multiply Matrix.identity Δ) Matrix.identity = Δ := by
            rcases Δ with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl
          rw [this]; exact hΔ⟩ ?_
      apply decode hp
      rintro f (rfl | rfl | rfl | rfl)
      · exact .base _ ⟨_, ⟨⟨0, by omega⟩, Or.inl rfl⟩, rfl⟩
      · refine .base _ ⟨_, ⟨⟨0, by omega⟩, Or.inr rfl⟩, ?_⟩
        funext z; simp only [pull, emb, beq_self_eq_true, ↓reduceIte]
        cases z.A.a <;> cases z.A.b <;> cases z.A.c <;> cases z.A.d <;> cases z.x0 <;> cases z.x1 <;> rfl
      · exact .base _ ⟨_, ⟨⟨1, by omega⟩, Or.inl rfl⟩, rfl⟩
      · refine .base _ ⟨_, ⟨⟨1, by omega⟩, Or.inr rfl⟩, ?_⟩
        funext ⟨⟨aa, ab, ac, ad⟩, ⟨da, db, dc, dd⟩, ⟨hbc, habd⟩, x0, x1, y0, y1⟩
        simp only [pull, emb, addM, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        revert hbc habd
        cases da <;> cases db <;> cases dc <;> cases dd <;> intro hbc habd
        all_goals
          first
          | (exfalso; revert hbc habd; decide)
          | (cases aa <;> cases ab <;> cases ac <;> cases ad <;> cases y0 <;> cases y1 <;> rfl)
    omega
  | succ m ih =>
    let n := m + 2
    have p' : Program k (o07VecInputs (n + 1)) (o07VecOutputs (n + 1)) := p
    let rest : List (Signal (O07VecDom n)) :=
      (List.finRange n).flatMap (fun i =>
        [fun z => xor (z.a i && z.x0 i) (z.b i && z.x1 i),
         fun z => xor (xor (z.b i) z.u && z.x0 i) (xor (xor (z.a i) (z.b i)) z.v && z.x1 i)])
    let emb : O07VecDom n × PrivateVariables.Bits 4 → O07VecDom (n + 1) :=
      fun ⟨z, ⟨aS, bS, x0S, x1S, ()⟩⟩ =>
        { u := z.u, v := z.v,
          a := Fin.lastCases aS z.a, b := Fin.lastCases bS z.b,
          x0 := Fin.lastCases x0S z.x0, x1 := Fin.lastCases x1S z.x1 }
    let outs : List (O07VecDom n × PrivateVariables.Bits 4 → Bool) :=
      (fun p => xor (p.2.1 && p.2.2.2.1) (p.2.2.1 && p.2.2.2.2.1)) ::
      (fun p => xor (xor p.2.2.1 p.1.u && p.2.2.2.1)
                    (xor (xor p.2.1 p.2.2.1) p.1.v && p.2.2.2.2.1)) ::
      rest.map (fun g p => g p.1)
    have p_res : Program k (PrivateVariables.Mixed 4 (o07VecInputs n)) (fun f => f ∈ outs) := by
      have hp := programPull p' emb (C := PrivateVariables.Mixed 4 (o07VecInputs n)) (by
        rintro f (rfl | rfl | ⟨i, hi⟩)
        · exact .base _ ⟨fun z => z.u, PrivateVariables.zero 4, .signal (Or.inl rfl),
            by funext ⟨z, ⟨aS, bS, x0S, x1S, ()⟩⟩; simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
        · exact .base _ ⟨fun z => z.v, PrivateVariables.zero 4, .signal (Or.inr (Or.inl rfl)),
            by funext ⟨z, ⟨aS, bS, x0S, x1S, ()⟩⟩; simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
        · revert hi
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rintro (rfl | rfl | rfl | rfl)
            · exact .base _ ⟨fun _ => false, (true, false, false, false, ()), .const false,
                by funext ⟨z, ⟨aS, bS, x0S, x1S, ()⟩⟩; simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot]⟩
            · exact .base _ ⟨fun _ => false, (false, true, false, false, ()), .const false,
                by funext ⟨z, ⟨aS, bS, x0S, x1S, ()⟩⟩; simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot]⟩
            · exact .base _ ⟨fun _ => false, (false, false, true, false, ()), .const false,
                by funext ⟨z, ⟨aS, bS, x0S, x1S, ()⟩⟩; simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot]⟩
            · exact .base _ ⟨fun _ => false, (false, false, false, true, ()), .const false,
                by funext ⟨z, ⟨aS, bS, x0S, x1S, ()⟩⟩; simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot]⟩
          · rintro (rfl | rfl | rfl | rfl)
            · exact .base _ ⟨fun z => z.a j, PrivateVariables.zero 4, .signal (Or.inr (Or.inr ⟨j, Or.inl rfl⟩)),
                by funext ⟨z, ⟨aS, bS, x0S, x1S, ()⟩⟩; simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
            · exact .base _ ⟨fun z => z.b j, PrivateVariables.zero 4, .signal (Or.inr (Or.inr ⟨j, Or.inr (Or.inl rfl)⟩)),
                by funext ⟨z, ⟨aS, bS, x0S, x1S, ()⟩⟩; simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
            · exact .base _ ⟨fun z => z.x0 j, PrivateVariables.zero 4, .signal (Or.inr (Or.inr ⟨j, Or.inr (Or.inr (Or.inl rfl))⟩)),
                by funext ⟨z, ⟨aS, bS, x0S, x1S, ()⟩⟩; simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
            · exact .base _ ⟨fun z => z.x1 j, PrivateVariables.zero 4, .signal (Or.inr (Or.inr ⟨j, Or.inr (Or.inr (Or.inr rfl))⟩)),
                by funext ⟨z, ⟨aS, bS, x0S, x1S, ()⟩⟩; simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩)
      apply decode hp
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · refine .base _ ⟨_, ⟨Fin.last n, Or.inl rfl⟩, ?_⟩
        funext ⟨z, ⟨aS, bS, x0S, x1S, ()⟩⟩; simp [pull, emb]
      rcases List.mem_cons.mp hf with rfl | hf
      · refine .base _ ⟨_, ⟨Fin.last n, Or.inr rfl⟩, ?_⟩
        funext ⟨z, ⟨aS, bS, x0S, x1S, ()⟩⟩; simp [pull, emb]
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · refine .base _ ⟨_, ⟨j.castSucc, Or.inl rfl⟩, ?_⟩
          funext ⟨z, ⟨aS, bS, x0S, x1S, ()⟩⟩; simp [pull, emb]
        · refine .base _ ⟨_, ⟨j.castSucc, Or.inr rfl⟩, ?_⟩
          funext ⟨z, ⟨aS, bS, x0S, x1S, ()⟩⟩; simp [pull, emb]
    have pv := HardPair.program_bridge p_res (fun _ h => .signal h) outs (fun _ h => h)
    have huv : ∀ bu bv : Bool, ∃ z : O07VecDom n, z.u = bu ∧ z.v = bv := fun bu bv =>
      ⟨{ u := bu, v := bv, a := fun _ => false, b := fun _ => false,
         x0 := fun _ => false, x1 := fun _ => false }, rfl, rfl⟩
    obtain ⟨r, hr, pv_red⟩ := peel_o07_block_3_pv
      (fun z : O07VecDom n => z.u) (fun z : O07VecDom n => z.v) huv rest pv
    have pr' : Program r (o07VecInputs n) (o07VecOutputs n) := by
      apply decode (CopyIndex.liftProgram pv_red)
      rintro f ⟨j, rfl | rfl⟩
      · exact .base _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, .head _⟩)
      · exact .base _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, .tail _ (.head _)⟩)
    have hprev := ih (by omega) pr'
    omega

/-- **All-2-Spaces `O07` All-`s` Lower Bound (`3s + 2 ≤ MC`, all `s ≥ 2`).** -/
theorem all_2_O07_spaces_batch_lower (L : M → Prop)
    (hconj : ContainsConjugate f4Plane L) (s : Nat) (hs : 2 ≤ s)
    {k : Nat} (p : Program k (vecBatchInputs L s) (vecBatchOutputs L s)) : 3 * s + 2 ≤ k := by
  obtain ⟨P, Q, hP, hQ, hsub⟩ := hconj
  have p0 := vec_batch_conjugate_lower P Q hP hQ hsub p
  let emb : O07VecDom s → VecBatchDom f4Plane s := fun z =>
    { A := fun i => ⟨z.a i, z.b i, xor (z.b i) z.u, xor (xor (z.a i) (z.b i)) z.v⟩
      pairDiff := fun i j =>
        ⟨by
          show xor (z.b i) (z.b j) = xor (xor (z.b i) z.u) (xor (z.b j) z.u)
          cases z.b i <;> cases z.b j <;> cases z.u <;> rfl,
         by
          show xor (xor (z.a i) (z.a j))
                (xor (xor (z.b i) (z.b j))
                     (xor (xor (xor (z.a i) (z.b i)) z.v) (xor (xor (z.a j) (z.b j)) z.v))) = false
          cases z.a i <;> cases z.a j <;> cases z.b i <;> cases z.b j <;> cases z.v <;> rfl⟩
      x0 := z.x0, x1 := z.x1 }
  have hp := programPull p0 emb (C := o07VecInputs s) (by
    rintro f (⟨i, hA⟩ | ⟨i, rfl | rfl⟩)
    · rcases hA with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inr (Or.inr ⟨i, Or.inl rfl⟩))
      · exact .base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩))
      · exact .add (.base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩))) (.base _ (Or.inl rfl))
      · exact .add (.add (.base _ (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)))
                         (.base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩))))
                   (.base _ (Or.inr (Or.inl rfl)))
    · exact .base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩))
    · exact .base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩)))
  apply o07_vec_batch_lower s hs
  apply decode hp
  rintro f ⟨i, rfl | rfl⟩
  · exact .base _ ⟨_, ⟨i, Or.inl rfl⟩, rfl⟩
  · exact .base _ ⟨_, ⟨i, Or.inr rfl⟩, rfl⟩

/-! ### 6. Master All-`s` 67/67 Classification Theorems -/

/-- **All-`s` Non-Off-Diagonal Obstruction Lower Bound:**
    For EVERY `s ≥ 2` and EVERY linear subspace `L ≤ M₂(𝔽₂)` that is NOT `(GL₂ × GL₂)`-conjugate
    into `offDiagPlane`, computing `s` matrix-vector products on `L` requires at least `3s + 2`
    unrestricted AND gates (strictly beating the `3s + 1` diagonal-sharing threshold!). -/
theorem non_offdiag_batch_lower_ge_3s2 (L : M → Prop) (hL : IsLinearSubspace L)
    (hnot : ¬ OffDiagConjugate L) (s : Nat) (hs : 2 ≤ s)
    {k : Nat} (p : Program k (vecBatchInputs L s) (vecBatchOutputs L s)) : 3 * s + 2 ≤ k := by
  rcases non_offdiag_has_obstruction L hL hnot with hrow | hcol | htr | ho05 | ho07
  · have h4s := all_16_row_or_col_spaces_batch_lower L (Or.inl hrow) s p; omega
  · have h4s := all_16_row_or_col_spaces_batch_lower L (Or.inr hcol) s p; omega
  · have h4s := all_6_O09_spaces_batch_lower L htr s p; omega
  · exact all_9_O05_spaces_batch_lower L ho05 s hs p
  · exact all_2_O07_spaces_batch_lower L ho07 s hs p

/-- **Master All-`s` Characterization Theorem (`MC = 3s + 1` iff Off-Diagonal-Conjugate):**
    For EVERY batch size `s ≥ 2` and EVERY linear subspace `L ≤ M₂(𝔽₂)` (all 67 subspaces):
      `MC(A₀ x₀, …, A_{s-1} x_{s-1} | A_i ⊕ A_j ∈ L) = 3s + 1`
    if and only if `L` is `(GL₂ × GL₂)`-conjugate into the off-diagonal plane `{a = d = 0}`. -/
theorem exact_batch_mc_eq_3s1_iff (L : M → Prop) (hL : IsLinearSubspace L)
    (s : Nat) (hs : 2 ≤ s) :
    ExactBatchMC L s (3 * s + 1) ↔ OffDiagConjugate L := by
  constructor
  · intro h3s1
    exact Classical.byContradiction fun hnot => by
      have hlb := non_offdiag_batch_lower_ge_3s2 L hL hnot s hs h3s1.2
      omega
  · intro hoff
    exact ⟨all_subspaces_batch_lower_ge_3s1 L hL.1 s (by omega),
           off_diag_conjugate_batch_upper L hoff s (by omega)⟩

/-- **Complete All-`s` 67/67 Trichotomy Theorem:**
    For EVERY linear subspace `L ≤ M₂(𝔽₂)` and EVERY batch size `s ≥ 2`, `L` falls into one
    of three exhaustive regimes across all 67 subspaces (34 / 22 / 11):
    1. **34 off-diagonal-conjugate spaces** (`O00, O01, O02, O06`):
       exact multiplicative complexity `3s + 1`.
    2. **22 exact direct-sum spaces** (`O03, O04, O08, O09, O10`):
       exact multiplicative complexity `4s` (zero sharing, 100% pure algebra for all `s ≥ 0`).
    3. **11 remaining obstructed spaces** (`O05, O07`):
       strictly above `3s + 1`, with `3s + 2 ≤ MC ≤ 4s` for all `s ≥ 2` (and exact `8` at `s = 2`). -/
theorem complete_all_s_67_classification (L : M → Prop) (hL : IsLinearSubspace L)
    (s : Nat) (hs : 2 ≤ s) :
    (OffDiagConjugate L ∧ ExactBatchMC L s (3 * s + 1)) ∨
    ((ContainsConjugate rowPlane L ∨ ContainsConjugate colPlane L ∨ ContainsConjugate trPlane L) ∧
      ExactBatchMC L s (4 * s)) ∨
    (¬ OffDiagConjugate L ∧
      (ContainsConjugate o05Plane L ∨ ContainsConjugate f4Plane L) ∧
      (∀ {k : Nat}, Program k (vecBatchInputs L s) (vecBatchOutputs L s) → 3 * s + 2 ≤ k) ∧
      Program (4 * s) (vecBatchInputs L s) (vecBatchOutputs L s)) := by
  by_cases hoff : OffDiagConjugate L
  · exact Or.inl ⟨hoff, all_subspaces_batch_lower_ge_3s1 L hL.1 s (by omega),
                  off_diag_conjugate_batch_upper L hoff s (by omega)⟩
  · rcases non_offdiag_has_obstruction L hL hoff with hrow | hcol | htr | ho05 | ho07
    · exact Or.inr (Or.inl ⟨Or.inl hrow,
        all_22_direct_sum_spaces_batch_exact L (Or.inl hrow) s⟩)
    · exact Or.inr (Or.inl ⟨Or.inr (Or.inl hcol),
        all_22_direct_sum_spaces_batch_exact L (Or.inr (Or.inl hcol)) s⟩)
    · exact Or.inr (Or.inl ⟨Or.inr (Or.inr htr),
        all_22_direct_sum_spaces_batch_exact L (Or.inr (Or.inr htr)) s⟩)
    · exact Or.inr (Or.inr ⟨hoff, Or.inl ho05,
        all_9_O05_spaces_batch_lower L ho05 s hs, all_subspaces_batch_upper_4s L s⟩)
    · exact Or.inr (Or.inr ⟨hoff, Or.inr ho07,
        all_2_O07_spaces_batch_lower L ho07 s hs, all_subspaces_batch_upper_4s L s⟩)

/-- Exact complexity `0` at `s = 0` for every `L`. -/
theorem exact_batch_mc_s0 (L : M → Prop) : ExactBatchMC L 0 0 :=
  ⟨fun _ => Nat.zero_le _, all_subspaces_batch_upper_4s L 0⟩

/-- Exact complexity `4` at `s = 1` for every linear subspace `L`. -/
theorem exact_batch_mc_s1 (L : M → Prop) (hL : IsLinearSubspace L) : ExactBatchMC L 1 4 :=
  ⟨all_subspaces_batch_lower_ge_3s1 L hL.1 1 (by omega), all_subspaces_batch_upper_4s L 1⟩

/-- Exact equivalence between the `s = 2` pair model (`VecSpaceDom L`) and the `s = 2`
    instance of the general batch model (`VecBatchDom L 2`) for every linear subspace `L`. -/
theorem vec_space_iff_vec_batch_2 (L : M → Prop) (hL : IsLinearSubspace L) (k : Nat) :
    Program k (vecSpaceInputs L) (vecSpaceOutputs L) ↔
    Program k (vecBatchInputs L 2) (vecBatchOutputs L 2) := by
  have haddSelf : ∀ X : M, addM X X = Matrix.zero := fun ⟨a, b, c, d⟩ => by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  have haddCancel : ∀ X Y : M, addM X (addM X Y) = Y := fun ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ => by
    cases a1 <;> cases b1 <;> cases c1 <;> cases d1 <;>
    cases a2 <;> cases b2 <;> cases c2 <;> cases d2 <;> rfl
  have haddComm : ∀ X Y : M, addM X Y = addM Y X := fun ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ => by
    simp only [addM, Bool.xor_comm]
  constructor
  · intro p
    let emb : VecBatchDom L 2 → VecSpaceDom L := fun z =>
      { A := z.A ⟨0, by omega⟩
        Δ := addM (z.A ⟨0, by omega⟩) (z.A ⟨1, by omega⟩)
        inL := z.pairDiff ⟨0, by omega⟩ ⟨1, by omega⟩
        x0 := z.x0 ⟨0, by omega⟩, x1 := z.x1 ⟨0, by omega⟩
        y0 := z.x0 ⟨1, by omega⟩, y1 := z.x1 ⟨1, by omega⟩ }
    have hA1 : ∀ z : VecBatchDom L 2, addM (emb z).A (emb z).Δ = z.A ⟨1, by omega⟩ := fun z =>
      haddCancel _ _
    have hp := programPull p emb (C := vecBatchInputs L 2) (by
      rintro f (hA | hAp | rfl | rfl | rfl | rfl)
      · rcases hA with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inl ⟨⟨0, by omega⟩, Or.inl rfl⟩)
        · exact .base _ (Or.inl ⟨⟨0, by omega⟩, Or.inr (Or.inl rfl)⟩)
        · exact .base _ (Or.inl ⟨⟨0, by omega⟩, Or.inr (Or.inr (Or.inl rfl))⟩)
        · exact .base _ (Or.inl ⟨⟨0, by omega⟩, Or.inr (Or.inr (Or.inr rfl))⟩)
      · rcases hAp with rfl | rfl | rfl | rfl
        · have heq : pull emb (fun s : VecSpaceDom L => (addM s.A s.Δ).a) = fun z => (z.A ⟨1, by omega⟩).a :=
            funext fun z => congrArg M.a (hA1 z)
          rw [heq]; exact .base _ (Or.inl ⟨⟨1, by omega⟩, Or.inl rfl⟩)
        · have heq : pull emb (fun s : VecSpaceDom L => (addM s.A s.Δ).b) = fun z => (z.A ⟨1, by omega⟩).b :=
            funext fun z => congrArg M.b (hA1 z)
          rw [heq]; exact .base _ (Or.inl ⟨⟨1, by omega⟩, Or.inr (Or.inl rfl)⟩)
        · have heq : pull emb (fun s : VecSpaceDom L => (addM s.A s.Δ).c) = fun z => (z.A ⟨1, by omega⟩).c :=
            funext fun z => congrArg M.c (hA1 z)
          rw [heq]; exact .base _ (Or.inl ⟨⟨1, by omega⟩, Or.inr (Or.inr (Or.inl rfl))⟩)
        · have heq : pull emb (fun s : VecSpaceDom L => (addM s.A s.Δ).d) = fun z => (z.A ⟨1, by omega⟩).d :=
            funext fun z => congrArg M.d (hA1 z)
          rw [heq]; exact .base _ (Or.inl ⟨⟨1, by omega⟩, Or.inr (Or.inr (Or.inr rfl))⟩)
      · exact .base _ (Or.inr ⟨⟨0, by omega⟩, Or.inl rfl⟩)
      · exact .base _ (Or.inr ⟨⟨0, by omega⟩, Or.inr rfl⟩)
      · exact .base _ (Or.inr ⟨⟨1, by omega⟩, Or.inl rfl⟩)
      · exact .base _ (Or.inr ⟨⟨1, by omega⟩, Or.inr rfl⟩))
    apply decode hp
    rintro f ⟨⟨i, hi⟩, hfi⟩
    match i with
    | 0 =>
      rcases hfi with rfl | rfl
      · exact .base _ ⟨_, Or.inl rfl, rfl⟩
      · exact .base _ ⟨_, Or.inr (Or.inl rfl), rfl⟩
    | 1 =>
      rcases hfi with rfl | rfl
      · refine .base _ ⟨_, Or.inr (Or.inr (Or.inl rfl)), funext fun z => by simp [pull, emb, haddCancel]⟩
      · refine .base _ ⟨_, Or.inr (Or.inr (Or.inr rfl)), funext fun z => by simp [pull, emb, haddCancel]⟩
    | _ + 2 => omega
  · intro p
    let emb : VecSpaceDom L → VecBatchDom L 2 := fun z =>
      { A := fun i => if i.val == 0 then z.A else addM z.A z.Δ
        pairDiff := fun ⟨i, hi⟩ ⟨j, hj⟩ => by
          match i, j with
          | 0, 0 => simp only [beq_self_eq_true, ↓reduceIte, haddSelf]; exact hL.1
          | 1, 1 => simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, haddSelf]; exact hL.1
          | 0, 1 => simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, haddCancel]; exact z.inL
          | 1, 0 => simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [haddComm, haddCancel]; exact z.inL
          | _ + 2, _ => omega
          | _, _ + 2 => omega
        x0 := fun i => if i.val == 0 then z.x0 else z.y0
        x1 := fun i => if i.val == 0 then z.x1 else z.y1 }
    have hp := programPull p emb (C := vecSpaceInputs L) (by
      rintro f (⟨⟨i, hi⟩, hA⟩ | ⟨⟨i, hi⟩, hxi⟩)
      · match i with
        | 0 =>
          rcases hA with rfl | rfl | rfl | rfl
          · exact .base _ (Or.inl (Or.inl rfl))
          · exact .base _ (Or.inl (Or.inr (Or.inl rfl)))
          · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
          · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
        | 1 =>
          rcases hA with rfl | rfl | rfl | rfl
          · exact .base _ (Or.inr (Or.inl (Or.inl rfl)))
          · exact .base _ (Or.inr (Or.inl (Or.inr (Or.inl rfl))))
          · exact .base _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
          · exact .base _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
        | _ + 2 => omega
      · match i with
        | 0 =>
          rcases hxi with rfl | rfl
          · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | 1 =>
          rcases hxi with rfl | rfl
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        | _ + 2 => omega)
    apply decode hp
    rintro f (rfl | rfl | rfl | rfl)
    · exact .base _ ⟨_, ⟨⟨0, by omega⟩, Or.inl rfl⟩, rfl⟩
    · exact .base _ ⟨_, ⟨⟨0, by omega⟩, Or.inr rfl⟩, rfl⟩
    · exact .base _ ⟨_, ⟨⟨1, by omega⟩, Or.inl rfl⟩, rfl⟩
    · exact .base _ ⟨_, ⟨⟨1, by omega⟩, Or.inr rfl⟩, rfl⟩

/-- Exact equivalence `ExactVecMC L m ↔ ExactBatchMC L 2 m` for every linear subspace `L`. -/
theorem exact_vec_mc_iff_exact_batch_mc_2 (L : M → Prop) (hL : IsLinearSubspace L) (m : Nat) :
    ExactVecMC L m ↔ ExactBatchMC L 2 m := by
  constructor
  · rintro ⟨hlb, hub⟩
    exact ⟨fun p => hlb ((vec_space_iff_vec_batch_2 L hL _).mpr p),
           (vec_space_iff_vec_batch_2 L hL m).mp hub⟩
  · rintro ⟨hlb, hub⟩
    exact ⟨fun p => hlb ((vec_space_iff_vec_batch_2 L hL _).mp p),
           (vec_space_iff_vec_batch_2 L hL m).mpr hub⟩

/-- **Pure-Algebra Zero-Search Reproof of Shared-Trace `O09` at `s = 2`:**
    Recovers `ExactVecMC L 8` for all 6 shared-trace hyperplanes purely from `peel_o09_block_4`,
    without invoking the 419-tree polar certificate. -/
theorem all_6_O09_spaces_s2_pure_algebra (L : M → Prop) (hL : IsLinearSubspace L)
    (hconj : ContainsConjugate trPlane L) : ExactVecMC L 8 :=
  (exact_vec_mc_iff_exact_batch_mc_2 L hL 8).mpr
    (all_22_direct_sum_spaces_batch_exact L (Or.inr (Or.inr hconj)) 2)

#print axioms exact_batch_mc_s0
#print axioms exact_batch_mc_s1
#print axioms vec_space_iff_vec_batch_2
#print axioms exact_vec_mc_iff_exact_batch_mc_2
#print axioms all_6_O09_spaces_s2_pure_algebra
#print axioms vec_batch_conjugate_lower
#print axioms all_subspaces_batch_upper_4s
#print axioms offDiagPlane_batch_upper
#print axioms off_diag_conjugate_batch_upper
#print axioms all_subspaces_batch_lower_ge_3s1
#print axioms peel_G_block
#print axioms peel_o09_block_4
#print axioms shared_trace_vec_batch_lower
#print axioms all_6_O09_spaces_batch_lower
#print axioms shared_trace_hybrid_lower
#print axioms shared_trace_hybrid_upper
#print axioms shared_trace_hybrid_exact
#print axioms shared_trace_2x2_and_vec_exact
#print axioms all_16_row_or_col_spaces_batch_lower
#print axioms all_22_direct_sum_spaces_batch_exact
#print axioms peel_o05_block_3
#print axioms o05_vec_batch_lower
#print axioms all_9_O05_spaces_batch_lower
#print axioms peel_o07_block_3_pv
#print axioms o07_vec_batch_lower
#print axioms all_2_O07_spaces_batch_lower
#print axioms non_offdiag_batch_lower_ge_3s2
#print axioms exact_batch_mc_eq_3s1_iff
#print axioms complete_all_s_67_classification

end BeyondStrassen.AllSBatchClassification
