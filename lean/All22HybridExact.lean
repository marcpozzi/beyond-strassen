import GeneralNDirectSum
import AllSBatchClassification
import TwoByTwoBatchLower
import Complete67Classification

/-! Pure-kernel, zero-search Lean 4 formalization of the **All-22 Direct-Sum Hybrid Exact
    Theorem**:
      `MC(A₀ Y, A₁ x₁, …, Aₘ xₘ | Aᵢ - A₀ ∈ L) = (3c + 1) + 4m`   (∀ c ≥ 1, m ≥ 0)
    across ALL 22 direct-sum linear difference spaces `L ≤ M₂(𝔽₂)` (`O03 [3] + O04 [3] +
    O08 [9] + O09 [6] + O10 [1]`).

    In particular, at `c = 2, m = 1`, EVERY one of the 22 direct-sum spaces satisfies
      `MC(A B, A' y | A' - A ∈ L) = 11`   (exact `7 + 4`, zero sharing),
    extending the previous `O03` (`c = 2`) and `O09` results to `O04` (shared column),
    `O08` (single entry), and `O10` (full `M₂(𝔽₂)`), unified across all 22/22 spaces.

    Zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only. -/
namespace BeyondStrassen.All22HybridExact

open BeyondStrassen.Restriction
open BeyondStrassen.Matrix
open BeyondStrassen.ShareUpperAll
open BeyondStrassen.TwoByTwoBatchLower
open BeyondStrassen.SharedRowColBatchLower
open BeyondStrassen.SharedTraceColLower
open BeyondStrassen.GeneralNDirectSum
open BeyondStrassen.Complete67Classification
open BeyondStrassen.AllSBatchClassification

/-! ### 1. General Hybrid Domain `(A₀ Y, A₁ x₁, …, Aₘ xₘ)` over an Arbitrary Difference Space `L` -/

/-- Domain for a `2 × 2` by `2 × c` product `A₀ Y` together with `m` matrix-vector products
    `A₁ x₁, …, Aₘ xₘ` whose left matrices all satisfy `Aᵢ ⊕ A₀ ∈ L` and `Aᵢ ⊕ Aⱼ ∈ L`. -/
structure HybridBatchDom (L : M → Prop) (c m : Nat) where
  A0 : M
  y0 : Fin c → Bool
  y1 : Fin c → Bool
  A  : Fin m → M
  diff0 : ∀ i : Fin m, L (addM (A i) A0)
  pairDiff : ∀ i j : Fin m, L (addM (A i) (A j))
  x0 : Fin m → Bool
  x1 : Fin m → Bool

/-- Raw Boolean input signals of `HybridBatchDom L c m`. -/
def hybridBatchInputs (L : M → Prop) (c m : Nat) : Family (HybridBatchDom L c m) := fun f =>
  (f = (fun z => z.A0.a) ∨ f = (fun z => z.A0.b) ∨
   f = (fun z => z.A0.c) ∨ f = (fun z => z.A0.d)) ∨
  (∃ j : Fin c, f = (fun z => z.y0 j) ∨ f = (fun z => z.y1 j)) ∨
  (∃ i : Fin m,
    f = (fun z => (z.A i).a) ∨ f = (fun z => (z.A i).b) ∨
    f = (fun z => (z.A i).c) ∨ f = (fun z => (z.A i).d) ∨
    f = (fun z => z.x0 i) ∨ f = (fun z => z.x1 i))

/-- Scalar output signals of `(A₀ Y, A₁ x₁, …, Aₘ xₘ)`. -/
def hybridBatchOutputs (L : M → Prop) (c m : Nat) : Family (HybridBatchDom L c m) := fun f =>
  (∃ j : Fin c,
    f = (fun z => xor (z.A0.a && z.y0 j) (z.A0.b && z.y1 j)) ∨
    f = (fun z => xor (z.A0.c && z.y0 j) (z.A0.d && z.y1 j))) ∨
  (∃ i : Fin m,
    f = (fun z => xor ((z.A i).a && z.x0 i) ((z.A i).b && z.x1 i)) ∨
    f = (fun z => xor ((z.A i).c && z.x0 i) ((z.A i).d && z.x1 i)))

/-- Exact unrestricted multiplicative complexity `n` for `HybridBatchDom L c m`. -/
def ExactHybridMC (L : M → Prop) (c m n : Nat) : Prop :=
  (∀ {k : Nat}, Program k (hybridBatchInputs L c m) (hybridBatchOutputs L c m) → n ≤ k) ∧
  Program n (hybridBatchInputs L c m) (hybridBatchOutputs L c m)

/-! ### 2. Universal Upper Bound `(3c + 1) + 4m` -/

private theorem single_vec_upper_4' {X : Type} {B : Family X}
    {a b c d x0 x1 : Signal X}
    (ha : Aff B a) (hb : Aff B b) (hc : Aff B c) (hd : Aff B d)
    (hx0 : Aff B x0) (hx1 : Aff B x1) :
    Program 4 B (fun f =>
      f = (fun z => xor (a z && x0 z) (b z && x1 z)) ∨
      f = (fun z => xor (c z && x0 z) (d z && x1 z))) := by
  refine .gate ha hx0
    (.gate (weaken hb) (weaken hx1)
      (.gate (weaken (weaken hc)) (weaken (weaken hx0))
        (.gate (weaken (weaken (weaken hd))) (weaken (weaken (weaken hx1)))
          (.done ?_))))
  rintro f (rfl | rfl)
  · exact .add
      (.base _ (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
      (.base _ (Or.inl (Or.inl (Or.inr rfl))))
  · exact .add
      (.base _ (Or.inl (Or.inr rfl)))
      (.base _ (Or.inr rfl))

/-- Universal `(3c + 1) + 4m` AND-gate upper bound for `(A₀ Y, A₁ x₁, …, Aₘ xₘ)` on EVERY
    difference space `L` (`c, m : Nat`). -/
theorem hybrid_batch_upper (L : M → Prop) (c m : Nat) :
    Program ((3 * c + 1) + 4 * m) (hybridBatchInputs L c m) (hybridBatchOutputs L c m) := by
  induction m with
  | zero =>
    let proj : HybridBatchDom L c 0 → RectDom c := fun z => (z.A0, (z.y0, z.y1))
    have hp := programPull (two_by_two_batch_upper c) proj (C := hybridBatchInputs L c 0) (by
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
    let proj : HybridBatchDom L c (m + 1) → HybridBatchDom L c m := fun z =>
      { A0 := z.A0, y0 := z.y0, y1 := z.y1,
        A := fun i => z.A i.castSucc,
        diff0 := fun i => z.diff0 i.castSucc,
        pairDiff := fun i j => z.pairDiff i.castSucc j.castSucc,
        x0 := fun i => z.x0 i.castSucc, x1 := fun i => z.x1 i.castSucc }
    have pPrev : Program ((3 * c + 1) + 4 * m) (hybridBatchInputs L c (m + 1))
        (image proj (hybridBatchOutputs L c m)) :=
      programPull ih proj (C := hybridBatchInputs L c (m + 1)) (by
        rintro f (hA | ⟨j, rfl | rfl⟩ | ⟨i, rfl | rfl | rfl | rfl | rfl | rfl⟩)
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
        · exact .base _ (Or.inr (Or.inr ⟨i.castSucc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩))
        · exact .base _ (Or.inr (Or.inr ⟨i.castSucc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩)))
    have pLast : Program 4 (hybridBatchInputs L c (m + 1))
        (fun f =>
          f = (fun z => xor ((z.A (Fin.last m)).a && z.x0 (Fin.last m))
                            ((z.A (Fin.last m)).b && z.x1 (Fin.last m))) ∨
          f = (fun z => xor ((z.A (Fin.last m)).c && z.x0 (Fin.last m))
                            ((z.A (Fin.last m)).d && z.x1 (Fin.last m)))) :=
      single_vec_upper_4'
        (.base _ (Or.inr (Or.inr ⟨Fin.last m, Or.inl rfl⟩)))
        (.base _ (Or.inr (Or.inr ⟨Fin.last m, Or.inr (Or.inl rfl)⟩)))
        (.base _ (Or.inr (Or.inr ⟨Fin.last m, Or.inr (Or.inr (Or.inl rfl))⟩)))
        (.base _ (Or.inr (Or.inr ⟨Fin.last m, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)))
        (.base _ (Or.inr (Or.inr ⟨Fin.last m, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)))
        (.base _ (Or.inr (Or.inr ⟨Fin.last m, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩)))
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

/-! ### 3. `(GL₂ × GL₂)`-Conjugation Transport for Hybrid Batches -/

private theorem aff_scale_sig {X : Type} {B : Family X} (c : Bool) {f : Signal X} (hf : Aff B f) :
    Aff B (fun z => c && f z) := by
  cases c
  · exact .konst false
  · simpa using hf

private theorem aff_mul_entry {X : Type} {B : Family X} (P Q : M) (A : X → M)
    (ha : Aff B (fun z => (A z).a)) (hb : Aff B (fun z => (A z).b))
    (hc : Aff B (fun z => (A z).c)) (hd : Aff B (fun z => (A z).d)) :
    Aff B (fun z => (multiply (multiply P (A z)) Q).a) ∧
    Aff B (fun z => (multiply (multiply P (A z)) Q).b) ∧
    Aff B (fun z => (multiply (multiply P (A z)) Q).c) ∧
    Aff B (fun z => (multiply (multiply P (A z)) Q).d) := by
  have hL : ∀ (P0 : M),
      Aff B (fun z => (multiply P0 (A z)).a) ∧
      Aff B (fun z => (multiply P0 (A z)).b) ∧
      Aff B (fun z => (multiply P0 (A z)).c) ∧
      Aff B (fun z => (multiply P0 (A z)).d) := fun P0 =>
    ⟨.add (aff_scale_sig P0.a ha) (aff_scale_sig P0.b hc),
     .add (aff_scale_sig P0.a hb) (aff_scale_sig P0.b hd),
     .add (aff_scale_sig P0.c ha) (aff_scale_sig P0.d hc),
     .add (aff_scale_sig P0.c hb) (aff_scale_sig P0.d hd)⟩
  obtain ⟨la, lb, lc, ld⟩ := hL P
  have hcomm : ∀ (c : Bool) (g : Signal X), (fun z => g z && c) = (fun z => c && g z) :=
    fun c g => funext fun z => Bool.and_comm _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Aff B (fun z => xor ((multiply P (A z)).a && Q.a) ((multiply P (A z)).b && Q.c))
    rw [show (fun z => xor ((multiply P (A z)).a && Q.a) ((multiply P (A z)).b && Q.c)) =
        plus (fun z => Q.a && (multiply P (A z)).a) (fun z => Q.c && (multiply P (A z)).b) from
        funext fun z => by simp [plus, Bool.and_comm]]
    exact .add (aff_scale_sig Q.a la) (aff_scale_sig Q.c lb)
  · change Aff B (fun z => xor ((multiply P (A z)).a && Q.b) ((multiply P (A z)).b && Q.d))
    rw [show (fun z => xor ((multiply P (A z)).a && Q.b) ((multiply P (A z)).b && Q.d)) =
        plus (fun z => Q.b && (multiply P (A z)).a) (fun z => Q.d && (multiply P (A z)).b) from
        funext fun z => by simp [plus, Bool.and_comm]]
    exact .add (aff_scale_sig Q.b la) (aff_scale_sig Q.d lb)
  · change Aff B (fun z => xor ((multiply P (A z)).c && Q.a) ((multiply P (A z)).d && Q.c))
    rw [show (fun z => xor ((multiply P (A z)).c && Q.a) ((multiply P (A z)).d && Q.c)) =
        plus (fun z => Q.a && (multiply P (A z)).c) (fun z => Q.c && (multiply P (A z)).d) from
        funext fun z => by simp [plus, Bool.and_comm]]
    exact .add (aff_scale_sig Q.a lc) (aff_scale_sig Q.c ld)
  · change Aff B (fun z => xor ((multiply P (A z)).c && Q.b) ((multiply P (A z)).d && Q.d))
    rw [show (fun z => xor ((multiply P (A z)).c && Q.b) ((multiply P (A z)).d && Q.d)) =
        plus (fun z => Q.b && (multiply P (A z)).c) (fun z => Q.d && (multiply P (A z)).d) from
        funext fun z => by simp [plus, Bool.and_comm]]
    exact .add (aff_scale_sig Q.b lc) (aff_scale_sig Q.d ld)

private theorem conj_addM (P Q X Y : M) :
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

private theorem vec_inv_recover (P Q A : M) (hP : det P = true) (hQ : det Q = true) (x0 x1 : Bool) :
    let Pi := adj P; let Qi := adj Q
    let B := multiply (multiply P A) Q
    let u0 := xor (Qi.a && x0) (Qi.b && x1)
    let u1 := xor (Qi.c && x0) (Qi.d && x1)
    let v0 := xor (B.a && u0) (B.b && u1)
    let v1 := xor (B.c && u0) (B.d && u1)
    xor (Pi.a && v0) (Pi.b && v1) = xor (A.a && x0) (A.b && x1) ∧
    xor (Pi.c && v0) (Pi.d && v1) = xor (A.c && x0) (A.d && x1) := by
  have hPm : P ∈ gl2 := List.mem_filter.mpr ⟨by rcases P with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide, hP⟩
  have hQm : Q ∈ gl2 := List.mem_filter.mpr ⟨by rcases Q with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide, hQ⟩
  have hcheck : gl2.all (fun P => gl2.all (fun Q =>
      allM.all (fun A => [false, true].all (fun x0 => [false, true].all (fun x1 =>
        let Pi := adj P; let Qi := adj Q
        let B := multiply (multiply P A) Q
        let u0 := xor (Qi.a && x0) (Qi.b && x1)
        let u1 := xor (Qi.c && x0) (Qi.d && x1)
        let v0 := xor (B.a && u0) (B.b && u1)
        let v1 := xor (B.c && u0) (B.d && u1)
        (xor (Pi.a && v0) (Pi.b && v1) == xor (A.a && x0) (A.b && x1)) &&
        (xor (Pi.c && v0) (Pi.d && v1) == xor (A.c && x0) (A.d && x1))))))) = true := by decide
  have hAm : A ∈ allM := by
    rcases A with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide
  have h0 := List.all_eq_true.mp hcheck P hPm
  have h1 := List.all_eq_true.mp h0 Q hQm
  have h2 := List.all_eq_true.mp h1 A hAm
  have h3 := List.all_eq_true.mp h2 x0 (by cases x0 <;> simp)
  have h4 := List.all_eq_true.mp h3 x1 (by cases x1 <;> simp)
  simpa [Bool.and_eq_true, beq_iff_eq] using h4

/-- `(GL₂ × GL₂)`-conjugation transport for hybrid batches: if `P L₀ Q ⊆ L` for invertible
    `P, Q ∈ GL₂(𝔽₂)`, any `k`-gate circuit for `HybridBatchDom L c m` yields a `k`-gate circuit
    for `HybridBatchDom L₀ c m`. -/
theorem hybrid_batch_conjugate_lower {L0 L : M → Prop} (P Q : M) (hP : det P = true) (hQ : det Q = true)
    (hsub : ∀ Δ, L0 Δ → L (multiply (multiply P Δ) Q)) (c m k : Nat)
    (p : Program k (hybridBatchInputs L c m) (hybridBatchOutputs L c m)) :
    Program k (hybridBatchInputs L0 c m) (hybridBatchOutputs L0 c m) := by
  let Pi := adj P
  let Qi := adj Q
  let emb : HybridBatchDom L0 c m → HybridBatchDom L c m := fun z =>
    { A0 := multiply (multiply P z.A0) Q,
      y0 := fun j => xor (Qi.a && z.y0 j) (Qi.b && z.y1 j),
      y1 := fun j => xor (Qi.c && z.y0 j) (Qi.d && z.y1 j),
      A  := fun i => multiply (multiply P (z.A i)) Q,
      diff0 := fun i => by rw [conj_addM]; exact hsub _ (z.diff0 i),
      pairDiff := fun i j => by rw [conj_addM]; exact hsub _ (z.pairDiff i j),
      x0 := fun i => xor (Qi.a && z.x0 i) (Qi.b && z.x1 i),
      x1 := fun i => xor (Qi.c && z.x0 i) (Qi.d && z.x1 i) }
  have hp := programPull p emb (C := hybridBatchInputs L0 c m) (by
    rintro f (hA0 | ⟨j, rfl | rfl⟩ | ⟨i, hAi⟩)
    · have hm := aff_mul_entry (B := hybridBatchInputs L0 c m) P Q (fun z : HybridBatchDom L0 c m => z.A0)
        (.base _ (Or.inl (Or.inl rfl)))
        (.base _ (Or.inl (Or.inr (Or.inl rfl))))
        (.base _ (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
        (.base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
      rcases hA0 with rfl | rfl | rfl | rfl
      · exact hm.1
      · exact hm.2.1
      · exact hm.2.2.1
      · exact hm.2.2.2
    · exact .add (aff_scale_sig Qi.a (.base _ (Or.inr (Or.inl ⟨j, Or.inl rfl⟩))))
                 (aff_scale_sig Qi.b (.base _ (Or.inr (Or.inl ⟨j, Or.inr rfl⟩))))
    · exact .add (aff_scale_sig Qi.c (.base _ (Or.inr (Or.inl ⟨j, Or.inl rfl⟩))))
                 (aff_scale_sig Qi.d (.base _ (Or.inr (Or.inl ⟨j, Or.inr rfl⟩))))
    · have hm := aff_mul_entry (B := hybridBatchInputs L0 c m) P Q (fun z : HybridBatchDom L0 c m => z.A i)
        (.base _ (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)))
        (.base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)))
        (.base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)))
        (.base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)))
      rcases hAi with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hm.1
      · exact hm.2.1
      · exact hm.2.2.1
      · exact hm.2.2.2
      · exact .add (aff_scale_sig Qi.a (.base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩))))
                   (aff_scale_sig Qi.b (.base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩))))
      · exact .add (aff_scale_sig Qi.c (.base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩))))
                   (aff_scale_sig Qi.d (.base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩)))))
  apply decode hp
  rintro f (⟨j, rfl | rfl⟩ | ⟨i, rfl | rfl⟩)
  · have hrec : (fun z : HybridBatchDom L0 c m => xor (z.A0.a && z.y0 j) (z.A0.b && z.y1 j)) =
        plus (fun z => Pi.a && pull emb (fun w => xor (w.A0.a && w.y0 j) (w.A0.b && w.y1 j)) z)
             (fun z => Pi.b && pull emb (fun w => xor (w.A0.c && w.y0 j) (w.A0.d && w.y1 j)) z) :=
      funext fun z => ((vec_inv_recover P Q z.A0 hP hQ (z.y0 j) (z.y1 j)).1).symm
    rw [hrec]
    exact .add
      (aff_scale_sig Pi.a (.base _ ⟨_, Or.inl ⟨j, Or.inl rfl⟩, rfl⟩))
      (aff_scale_sig Pi.b (.base _ ⟨_, Or.inl ⟨j, Or.inr rfl⟩, rfl⟩))
  · have hrec : (fun z : HybridBatchDom L0 c m => xor (z.A0.c && z.y0 j) (z.A0.d && z.y1 j)) =
        plus (fun z => Pi.c && pull emb (fun w => xor (w.A0.a && w.y0 j) (w.A0.b && w.y1 j)) z)
             (fun z => Pi.d && pull emb (fun w => xor (w.A0.c && w.y0 j) (w.A0.d && w.y1 j)) z) :=
      funext fun z => ((vec_inv_recover P Q z.A0 hP hQ (z.y0 j) (z.y1 j)).2).symm
    rw [hrec]
    exact .add
      (aff_scale_sig Pi.c (.base _ ⟨_, Or.inl ⟨j, Or.inl rfl⟩, rfl⟩))
      (aff_scale_sig Pi.d (.base _ ⟨_, Or.inl ⟨j, Or.inr rfl⟩, rfl⟩))
  · have hrec : (fun z : HybridBatchDom L0 c m => xor ((z.A i).a && z.x0 i) ((z.A i).b && z.x1 i)) =
        plus (fun z => Pi.a && pull emb (fun w => xor ((w.A i).a && w.x0 i) ((w.A i).b && w.x1 i)) z)
             (fun z => Pi.b && pull emb (fun w => xor ((w.A i).c && w.x0 i) ((w.A i).d && w.x1 i)) z) :=
      funext fun z => ((vec_inv_recover P Q (z.A i) hP hQ (z.x0 i) (z.x1 i)).1).symm
    rw [hrec]
    exact .add
      (aff_scale_sig Pi.a (.base _ ⟨_, Or.inr ⟨i, Or.inl rfl⟩, rfl⟩))
      (aff_scale_sig Pi.b (.base _ ⟨_, Or.inr ⟨i, Or.inr rfl⟩, rfl⟩))
  · have hrec : (fun z : HybridBatchDom L0 c m => xor ((z.A i).c && z.x0 i) ((z.A i).d && z.x1 i)) =
        plus (fun z => Pi.c && pull emb (fun w => xor ((w.A i).a && w.x0 i) ((w.A i).b && w.x1 i)) z)
             (fun z => Pi.d && pull emb (fun w => xor ((w.A i).c && w.x0 i) ((w.A i).d && w.x1 i)) z) :=
      funext fun z => ((vec_inv_recover P Q (z.A i) hP hQ (z.x0 i) (z.x1 i)).2).symm
    rw [hrec]
    exact .add
      (aff_scale_sig Pi.c (.base _ ⟨_, Or.inr ⟨i, Or.inl rfl⟩, rfl⟩))
      (aff_scale_sig Pi.d (.base _ ⟨_, Or.inr ⟨i, Or.inr rfl⟩, rfl⟩))

/-! ### 4. Exact `(3c + 1) + 4m` Lower Bounds on `rowPlane` (`O03`), `colPlane` (`O04`), `trPlane` (`O09`) -/

private theorem dotN2_eq (a b : VecN 2) :
    dotN 2 a b = xor (a ⟨0, by omega⟩ && b ⟨0, by omega⟩) (a ⟨1, by omega⟩ && b ⟨1, by omega⟩) := by
  have hfin : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
  unfold dotN; rw [hfin]; simp

private theorem hybrid_base_m0_lower (L : M → Prop) (c k : Nat) (hc : 1 ≤ c)
    (p : Program k (hybridBatchInputs L c 0) (hybridBatchOutputs L c 0)) :
    3 * c + 1 ≤ k := by
  let emb : RectDom c → HybridBatchDom L c 0 := fun q =>
    { A0 := q.1, y0 := q.2.1, y1 := q.2.2,
      A := Fin.elim0, diff0 := fun i => i.elim0, pairDiff := fun i => i.elim0,
      x0 := Fin.elim0, x1 := Fin.elim0 }
  have hp := programPull p emb (C := rectInputs c) (by
    rintro f ((rfl | rfl | rfl | rfl) | ⟨j, rfl | rfl⟩ | ⟨i, _⟩)
    · exact .base _ (Or.inl rfl)
    · exact .base _ (Or.inr (Or.inl rfl))
    · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩)))))
    · exact i.elim0)
  apply two_by_two_batch_lower hc
  apply decode hp
  rintro f (⟨j, rfl⟩ | ⟨j, rfl⟩)
  · exact .base _ ⟨_, Or.inl ⟨j, Or.inl rfl⟩, rfl⟩
  · exact .base _ ⟨_, Or.inl ⟨j, Or.inr rfl⟩, rfl⟩

/-- **Shared-Row (`O03`) Hybrid Lower Bound (All `c ≥ 1, m ≥ 0`, Pure Algebra):**
    Peels `4` gates per vector block using `GeneralNDirectSum.peel_shared_row_n_block (n := 2)`. -/
theorem rowPlane_hybrid_lower (c : Nat) (hc : 1 ≤ c) :
    ∀ (m k : Nat),
      Program k (hybridBatchInputs rowPlane c m) (hybridBatchOutputs rowPlane c m) →
      (3 * c + 1) + 4 * m ≤ k
  | 0, k, p => by
    have := hybrid_base_m0_lower rowPlane c k hc p; omega
  | m + 1, k, p => by
    let r0 : Fin 2 := ⟨1, by omega⟩
    let rowU : HybridBatchDom rowPlane c m → VecN 2 := fun u j =>
      if j.val = 0 then u.A0.c else u.A0.d
    let emb : SharedRowBlockDom 2 (HybridBatchDom rowPlane c m) → HybridBatchDom rowPlane c (m + 1) :=
      fun ⟨u, A, x⟩ =>
        let Alast : M := ⟨A ⟨0, by omega⟩ ⟨0, by omega⟩, A ⟨0, by omega⟩ ⟨1, by omega⟩, u.A0.c, u.A0.d⟩
        { A0 := u.A0, y0 := u.y0, y1 := u.y1,
          A := Fin.lastCases Alast u.A,
          diff0 := Fin.lastCases (by simp [rowPlane, addM, Alast]) (fun i' => by simpa using u.diff0 i'),
          pairDiff := fun i j => by
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · refine Fin.lastCases (by simp [rowPlane, addM, Alast]) (fun j' => ?_) j
              have hj := u.diff0 j'
              simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
              exact ⟨by simpa [addM, Alast, Bool.xor_comm] using hj.1,
                     by simpa [addM, Alast, Bool.xor_comm] using hj.2⟩
            · refine Fin.lastCases ?_ (fun j' => by simpa using u.pairDiff i' j') j
              simpa [rowPlane, addM, Alast] using u.diff0 i',
          x0 := Fin.lastCases (x ⟨0, by omega⟩) u.x0,
          x1 := Fin.lastCases (x ⟨1, by omega⟩) u.x1 }
    have hp : Program k (sharedRowBlockInputs r0 (hybridBatchInputs rowPlane c m))
        (sharedRowBlockTargets r0 rowU (hybridBatchOutputs rowPlane c m)) := by
      have hp1 := programPull p emb
        (C := sharedRowBlockInputs r0 (hybridBatchInputs rowPlane c m)) (by
          rintro f (hA0 | ⟨j, rfl | rfl⟩ | ⟨i, hAi⟩)
          · rcases hA0 with rfl | rfl | rfl | rfl
            · exact .base _ (Or.inl ⟨_, Or.inl (Or.inl rfl), rfl⟩)
            · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inl rfl)), rfl⟩)
            · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl))), rfl⟩)
            · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))), rfl⟩)
          · exact .base _ (Or.inl ⟨_, Or.inr (Or.inl ⟨j, Or.inl rfl⟩), rfl⟩)
          · exact .base _ (Or.inl ⟨_, Or.inr (Or.inl ⟨j, Or.inr rfl⟩), rfl⟩)
          · revert hAi
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
              · exact .base _ (Or.inr (Or.inl ⟨⟨0, by omega⟩, ⟨0, by omega⟩, by simp [r0],
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩))
              · exact .base _ (Or.inr (Or.inl ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [r0],
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩))
              · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl))),
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩)
              · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))),
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩)
              · exact .base _ (Or.inr (Or.inr ⟨⟨0, by omega⟩, funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩))
              · exact .base _ (Or.inr (Or.inr ⟨⟨1, by omega⟩, funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩))
            · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
              · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨i', Or.inl rfl⟩),
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩)
              · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨i', Or.inr (Or.inl rfl)⟩),
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩)
              · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨i', Or.inr (Or.inr (Or.inl rfl))⟩),
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩)
              · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨i', Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩),
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩)
              · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨i', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩),
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩)
              · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨i', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩),
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩))
      refine decode hp1 ?_
      rintro f (⟨_, (⟨j, rfl | rfl⟩ | ⟨i, rfl | rfl⟩), rfl⟩ | ⟨i, rfl⟩)
      · exact .base _ ⟨_, Or.inl ⟨j, Or.inl rfl⟩, rfl⟩
      · exact .base _ ⟨_, Or.inl ⟨j, Or.inr rfl⟩, rfl⟩
      · refine .base _ ⟨_, Or.inr ⟨i.castSucc, Or.inl rfl⟩, funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩
      · refine .base _ ⟨_, Or.inr ⟨i.castSucc, Or.inr rfl⟩, funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩
      · match i with
        | ⟨0, _⟩ =>
          refine .base _ ⟨_, Or.inr ⟨Fin.last m, Or.inl rfl⟩, funext fun ⟨u, A, x⟩ => ?_⟩
          simp [pull, emb, dotN2_eq, r0]
        | ⟨1, _⟩ =>
          refine .base _ ⟨_, Or.inr ⟨Fin.last m, Or.inr rfl⟩, funext fun ⟨u, A, x⟩ => ?_⟩
          simp [pull, emb, dotN2_eq, r0, rowU]
    have hsurj : ∀ v : VecN 2, ∃ u : HybridBatchDom rowPlane c m, rowU u = v := fun v =>
      ⟨{ A0 := ⟨false, false, v ⟨0, by omega⟩, v ⟨1, by omega⟩⟩,
         y0 := fun _ => false, y1 := fun _ => false,
         A := fun _ => ⟨false, false, v ⟨0, by omega⟩, v ⟨1, by omega⟩⟩,
         diff0 := fun _ => ⟨Bool.xor_self _, Bool.xor_self _⟩,
         pairDiff := fun _ _ => ⟨Bool.xor_self _, Bool.xor_self _⟩,
         x0 := fun _ => false, x1 := fun _ => false },
       funext fun j => by match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl⟩
    obtain ⟨hle, pr⟩ := peel_shared_row_n_block r0 (hybridBatchInputs rowPlane c m)
      (hybridBatchOutputs rowPlane c m) rowU hsurj hp
    have ih := rowPlane_hybrid_lower c hc m (k - 2 * 2) pr
    omega

/-- **Shared-Column (`O04`) Hybrid Lower Bound (All `c ≥ 1, m ≥ 0`, Pure Algebra):**
    Peels `4` gates per vector block using `GeneralNDirectSum.peel_shared_col_n_block (n := 2)`
    (guarded private-variable elimination + `peel_mul_bit`) down to `A₀ Y` (`3c + 1`)! -/
theorem colPlane_hybrid_lower (c : Nat) (hc : 1 ≤ c) :
    ∀ (m k : Nat),
      Program k (hybridBatchInputs colPlane c m) (hybridBatchOutputs colPlane c m) →
      (3 * c + 1) + 4 * m ≤ k
  | 0, k, p => by
    have := hybrid_base_m0_lower colPlane c k hc p; omega
  | m + 1, k, p => by
    let c0 : Fin 2 := ⟨1, by omega⟩
    let colU : HybridBatchDom colPlane c m → VecN 2 := fun u i =>
      if i.val = 0 then u.A0.b else u.A0.d
    let emb : SharedColBlockDom 2 (HybridBatchDom colPlane c m) → HybridBatchDom colPlane c (m + 1) :=
      fun ⟨u, A, x⟩ =>
        let Alast : M := ⟨A ⟨0, by omega⟩ ⟨0, by omega⟩, u.A0.b, A ⟨1, by omega⟩ ⟨0, by omega⟩, u.A0.d⟩
        { A0 := u.A0, y0 := u.y0, y1 := u.y1,
          A := Fin.lastCases Alast u.A,
          diff0 := Fin.lastCases (by simp [colPlane, addM, Alast]) (fun i' => by simpa using u.diff0 i'),
          pairDiff := fun i j => by
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · refine Fin.lastCases (by simp [colPlane, addM, Alast]) (fun j' => ?_) j
              have hj := u.diff0 j'
              simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
              exact ⟨by simpa [addM, Alast, Bool.xor_comm] using hj.1,
                     by simpa [addM, Alast, Bool.xor_comm] using hj.2⟩
            · refine Fin.lastCases ?_ (fun j' => by simpa using u.pairDiff i' j') j
              simpa [colPlane, addM, Alast] using u.diff0 i',
          x0 := Fin.lastCases (x ⟨0, by omega⟩) u.x0,
          x1 := Fin.lastCases (x ⟨1, by omega⟩) u.x1 }
    have hp : Program k (sharedColBlockInputs c0 (hybridBatchInputs colPlane c m))
        (sharedColBlockTargets c0 colU (hybridBatchOutputs colPlane c m)) := by
      have hp1 := programPull p emb
        (C := sharedColBlockInputs c0 (hybridBatchInputs colPlane c m)) (by
          rintro f (hA0 | ⟨j, rfl | rfl⟩ | ⟨i, hAi⟩)
          · rcases hA0 with rfl | rfl | rfl | rfl
            · exact .base _ (Or.inl ⟨_, Or.inl (Or.inl rfl), rfl⟩)
            · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inl rfl)), rfl⟩)
            · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl))), rfl⟩)
            · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))), rfl⟩)
          · exact .base _ (Or.inl ⟨_, Or.inr (Or.inl ⟨j, Or.inl rfl⟩), rfl⟩)
          · exact .base _ (Or.inl ⟨_, Or.inr (Or.inl ⟨j, Or.inr rfl⟩), rfl⟩)
          · revert hAi
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
              · exact .base _ (Or.inr (Or.inl ⟨⟨0, by omega⟩, ⟨0, by omega⟩, by simp [c0],
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩))
              · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inl rfl)),
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩)
              · exact .base _ (Or.inr (Or.inl ⟨⟨1, by omega⟩, ⟨0, by omega⟩, by simp [c0],
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩))
              · exact .base _ (Or.inl ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))),
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩)
              · exact .base _ (Or.inr (Or.inr ⟨⟨0, by omega⟩, funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩))
              · exact .base _ (Or.inr (Or.inr ⟨⟨1, by omega⟩, funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩))
            · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
              · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨i', Or.inl rfl⟩),
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩)
              · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨i', Or.inr (Or.inl rfl)⟩),
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩)
              · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨i', Or.inr (Or.inr (Or.inl rfl))⟩),
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩)
              · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨i', Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩),
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩)
              · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨i', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩),
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩)
              · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr ⟨i', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩),
                  funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩))
      refine decode hp1 ?_
      rintro f (⟨_, (⟨j, rfl | rfl⟩ | ⟨i, rfl | rfl⟩), rfl⟩ | ⟨i, rfl⟩)
      · exact .base _ ⟨_, Or.inl ⟨j, Or.inl rfl⟩, rfl⟩
      · exact .base _ ⟨_, Or.inl ⟨j, Or.inr rfl⟩, rfl⟩
      · refine .base _ ⟨_, Or.inr ⟨i.castSucc, Or.inl rfl⟩, funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩
      · refine .base _ ⟨_, Or.inr ⟨i.castSucc, Or.inr rfl⟩, funext fun ⟨u, A, x⟩ => by simp [pull, emb]⟩
      · match i with
        | ⟨0, _⟩ =>
          refine .base _ ⟨_, Or.inr ⟨Fin.last m, Or.inl rfl⟩, funext fun ⟨u, A, x⟩ => ?_⟩
          simp [pull, emb, dotN2_eq, c0, colU]
        | ⟨1, _⟩ =>
          refine .base _ ⟨_, Or.inr ⟨Fin.last m, Or.inr rfl⟩, funext fun ⟨u, A, x⟩ => ?_⟩
          simp [pull, emb, dotN2_eq, c0, colU]
    have hsurj : ∀ v : VecN 2, ∃ u : HybridBatchDom colPlane c m, colU u = v := fun v =>
      ⟨{ A0 := ⟨false, v ⟨0, by omega⟩, false, v ⟨1, by omega⟩⟩,
         y0 := fun _ => false, y1 := fun _ => false,
         A := fun _ => ⟨false, v ⟨0, by omega⟩, false, v ⟨1, by omega⟩⟩,
         diff0 := fun _ => ⟨Bool.xor_self _, Bool.xor_self _⟩,
         pairDiff := fun _ _ => ⟨Bool.xor_self _, Bool.xor_self _⟩,
         x0 := fun _ => false, x1 := fun _ => false },
       funext fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl⟩
    obtain ⟨hle, pr⟩ := peel_shared_col_n_block c0 (hybridBatchInputs colPlane c m)
      (hybridBatchOutputs colPlane c m) colU hsurj hp
    have ih := colPlane_hybrid_lower c hc m (k - 2 * 2) pr
    omega

/-- **Shared-Trace (`O09`) Hybrid Lower Bound (All `c ≥ 1, m ≥ 0`, Pure Algebra):**
    Direct bridge to `AllSBatchClassification.shared_trace_hybrid_lower`. -/
theorem trPlane_hybrid_lower (c m k : Nat) (hc : 1 ≤ c)
    (p : Program k (hybridBatchInputs trPlane c m) (hybridBatchOutputs trPlane c m)) :
    (3 * c + 1) + 4 * m ≤ k := by
  let emb : SharedTraceHybridDom c m → HybridBatchDom trPlane c m := fun z =>
    { A0 := z.A0, y0 := z.Y0, y1 := z.Y1,
      A := fun i => ⟨z.a i, z.b i, z.c' i, xor (z.a i) (xor z.A0.a z.A0.d)⟩,
      diff0 := fun i => by
        change xor (z.a i) z.A0.a = xor (xor (z.a i) (xor z.A0.a z.A0.d)) z.A0.d
        cases z.a i <;> cases z.A0.a <;> cases z.A0.d <;> rfl,
      pairDiff := fun i j => by
        change xor (z.a i) (z.a j) =
          xor (xor (z.a i) (xor z.A0.a z.A0.d)) (xor (z.a j) (xor z.A0.a z.A0.d))
        cases z.a i <;> cases z.a j <;> cases z.A0.a <;> cases z.A0.d <;> rfl,
      x0 := z.x0, x1 := z.x1 }
  have hp := programPull p emb (C := sharedTraceHybridInputs c m) (by
    rintro f (hA0 | ⟨j, rfl | rfl⟩ | ⟨i, hAi⟩)
    · rcases hA0 with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inl (Or.inl rfl))
      · exact .base _ (Or.inl (Or.inr (Or.inl rfl)))
      · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
    · exact .base _ (Or.inr (Or.inl ⟨j, Or.inl rfl⟩))
    · exact .base _ (Or.inr (Or.inl ⟨j, Or.inr rfl⟩))
    · rcases hAi with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .base _ (Or.inr (Or.inr ⟨i, Or.inl rfl⟩))
      · exact .base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩))
      · exact .base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩))
      · exact .add (.base _ (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)))
              (.add (.base _ (Or.inl (Or.inl rfl))) (.base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))))
      · exact .base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩))
      · exact .base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)))
  apply shared_trace_hybrid_lower c m hc
  apply decode hp
  rintro f (⟨j, rfl | rfl⟩ | ⟨i, rfl | rfl⟩)
  · exact .base _ ⟨_, Or.inl ⟨j, Or.inl rfl⟩, rfl⟩
  · exact .base _ ⟨_, Or.inl ⟨j, Or.inr rfl⟩, rfl⟩
  · exact .base _ ⟨_, Or.inr ⟨i, Or.inl rfl⟩, rfl⟩
  · exact .base _ ⟨_, Or.inr ⟨i, Or.inr rfl⟩, rfl⟩

/-! ### 5. Master Unified Theorem: Exact `(3c + 1) + 4m` Across All 22/22 Direct-Sum Spaces
    and Complete 67/67 Hybrid Classification (`34` at `3(c+m)+1`, `22` at `(3c+1)+4m`, `11` sharp) -/

/-- The 22 direct-sum linear difference spaces of `M₂(𝔽₂)`:
    `O03` (3) + `O04` (3) + `O08` (9) + `O09` (6) + `O10` (1) = 22. -/
def IsDirectSum22 (L : M → Prop) : Prop :=
  ContainsConjugate rowPlane L ∨ ContainsConjugate colPlane L ∨ ContainsConjugate trPlane L

private theorem isRowM_iff (Δ : M) : rowPlane Δ ↔ isRowM Δ = true := by
  rcases Δ with ⟨a, b, c, d⟩; simp [rowPlane, isRowM]

private theorem isColM_iff (Δ : M) : colPlane Δ ↔ isColM Δ = true := by
  rcases Δ with ⟨a, b, c, d⟩; simp [colPlane, isColM]

private theorem isTrM_iff (Δ : M) : trPlane Δ ↔ isTrM Δ = true := by
  rcases Δ with ⟨a, b, c, d⟩; simp [trPlane, isTrM]

/-- **Exact `Bool ↔ Prop` Bridge for `IsDirectSum22`:**
    For any subspace `L` represented by bitmask `mask`, `IsDirectSum22 L` holds if and only
    if the computable mask predicate `isDirectSum4sMask mask` evaluates to `true`. -/
theorem isDirectSum22_iff_mask {L : M → Prop} {mask : Nat}
    (hLmask : ∀ m, L m ↔ hasMask mask m = true) :
    IsDirectSum22 L ↔ isDirectSum4sMask mask = true := by
  unfold IsDirectSum22 isDirectSum4sMask
  simp only [Bool.or_eq_true,
    containsConjOf_iff isRowM_iff hLmask,
    containsConjOf_iff isColM_iff hLmask,
    containsConjOf_iff isTrM_iff hLmask]
  exact ⟨fun h => by rcases h with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h,
         fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)⟩

private def isInDirectSum5OrbitsMask (mask : Nat) : Bool :=
  isSameOrbitMask (span4Mask 1 2 0 0) mask ||   -- O03 (3)
  isSameOrbitMask (span4Mask 1 0 4 0) mask ||   -- O04 (3)
  isSameOrbitMask (span4Mask 1 2 4 0) mask ||   -- O08 (9)
  isSameOrbitMask (span4Mask 0 2 4 9) mask ||   -- O09 (6)
  isSameOrbitMask (span4Mask 1 2 4 8) mask      -- O10 (1)

/-- Pure-kernel census & exact 5-orbit partition:
    Out of all 67 linear subspaces of `M₂(𝔽₂)`, `isDirectSum4sMask` selects **literally** the
    22 subspaces `O03 [3] + O04 [3] + O08 [9] + O09 [6] + O10 [1]`, disjoint from the 34
    off-diagonal spaces and the 11 `O05`/`O07` spaces. -/
theorem census_22_direct_sum_spaces :
    (allSubspaceMasks67.filter isDirectSum4sMask).length = 22 ∧
    allSubspaceMasks67.all (fun m => isDirectSum4sMask m == isInDirectSum5OrbitsMask m) = true ∧
    (allSubspaceMasks67.filter (fun m => isOffDiagConjMask m && isDirectSum4sMask m)).length = 0 ∧
    (allSubspaceMasks67.filter (fun m => isDirectSum4sMask m && isO05OrO07OnlyMask m)).length = 0 ∧
    (allSubspaceMasks67.filter isOffDiagConjMask).length = 34 ∧
    (allSubspaceMasks67.filter isO05OrO07OnlyMask).length = 11 := by
  decide

/-- **Universal Lower Bound `3(c + m) + 1 ≤ k` on All 67 Linear Subspaces (`0 ∈ L`):**
    Specializing `Aᵢ = A₀` embeds `RectDom (c + m)` into `HybridBatchDom L c m`, yielding
    `3(c + m) + 1 ≤ k` for every `c + m ≥ 1` via `TwoByTwoBatchLower.two_by_two_batch_lower`. -/
theorem all_67_hybrid_lower_3cm1 (L : M → Prop) (h0 : L Matrix.zero) (c m : Nat) (hcm : 1 ≤ c + m)
    {k : Nat} (p : Program k (hybridBatchInputs L c m) (hybridBatchOutputs L c m)) :
    3 * (c + m) + 1 ≤ k := by
  have hadd0 : ∀ A : M, addM A A = Matrix.zero := fun A => by
    rcases A with ⟨a, b, c', d⟩; cases a <;> cases b <;> cases c' <;> cases d <;> rfl
  let emb : RectDom (c + m) → HybridBatchDom L c m := fun q =>
    { A0 := q.1,
      y0 := fun j => q.2.1 ⟨j.val, by omega⟩,
      y1 := fun j => q.2.2 ⟨j.val, by omega⟩,
      A  := fun _ => q.1,
      diff0 := fun _ => by rw [hadd0]; exact h0,
      pairDiff := fun _ _ => by rw [hadd0]; exact h0,
      x0 := fun i => q.2.1 ⟨c + i.val, by omega⟩,
      x1 := fun i => q.2.2 ⟨c + i.val, by omega⟩ }
  have hp := programPull p emb (C := rectInputs (c + m)) (by
    rintro f ((rfl | rfl | rfl | rfl) | ⟨j, rfl | rfl⟩ | ⟨i, rfl | rfl | rfl | rfl | rfl | rfl⟩)
    · exact .base _ (Or.inl rfl)
    · exact .base _ (Or.inr (Or.inl rfl))
    · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨j.val, by omega⟩, rfl⟩)))))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨j.val, by omega⟩, rfl⟩)))))
    · exact .base _ (Or.inl rfl)
    · exact .base _ (Or.inr (Or.inl rfl))
    · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨c + i.val, by omega⟩, rfl⟩)))))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨c + i.val, by omega⟩, rfl⟩))))))
  apply two_by_two_batch_lower hcm
  apply decode hp
  rintro f (⟨j, rfl⟩ | ⟨j, rfl⟩)
  · by_cases hj : j.val < c
    · refine .base _ ⟨_, Or.inl ⟨⟨j.val, hj⟩, Or.inl rfl⟩, funext fun q => ?_⟩
      simp [pull, emb]
    · refine .base _ ⟨_, Or.inr ⟨⟨j.val - c, by omega⟩, Or.inl rfl⟩, funext fun q => ?_⟩
      have heq : (⟨c + (j.val - c), by omega⟩ : Fin (c + m)) = j := Fin.ext (by simp; omega)
      simp [pull, emb, heq]
  · by_cases hj : j.val < c
    · refine .base _ ⟨_, Or.inl ⟨⟨j.val, hj⟩, Or.inr rfl⟩, funext fun q => ?_⟩
      simp [pull, emb]
    · refine .base _ ⟨_, Or.inr ⟨⟨j.val - c, by omega⟩, Or.inr rfl⟩, funext fun q => ?_⟩
      have heq : (⟨c + (j.val - c), by omega⟩ : Fin (c + m)) = j := Fin.ext (by simp; omega)
      simp [pull, emb, heq]

/-- Explicit `3(c + m) + 1`-gate circuit on the canonical off-diagonal plane `{a = d = 0}`
    sharing the single diagonal product `A₀.a && A₀.d` across all `c` columns of `Y` and
    all `m` vector blocks `Aᵢ xᵢ`. -/
theorem offDiagPlane_hybrid_upper (c m : Nat) :
    Program (3 * (c + m) + 1) (hybridBatchInputs offDiagPlane c m)
      (hybridBatchOutputs offDiagPlane c m) := by
  let yCols : List (ShareUpper.Column (HybridBatchDom offDiagPlane c m)) :=
    (List.finRange c).map fun j =>
      ⟨fun z => z.A0.b, fun z => z.A0.c, fun z => z.y0 j, fun z => z.y1 j⟩
  let xCols : List (ShareUpper.Column (HybridBatchDom offDiagPlane c m)) :=
    (List.finRange m).map fun i =>
      ⟨fun z => (z.A i).b, fun z => (z.A i).c, fun z => z.x0 i, fun z => z.x1 i⟩
  let cols := yCols ++ xCols
  have hlen : cols.length = c + m := by simp [cols, yCols, xCols]
  have hp := ShareUpper.batch (K := hybridBatchInputs offDiagPlane c m)
    (a := fun z => z.A0.a) (d := fun z => z.A0.d)
    (.base _ (Or.inl (Or.inl rfl)))
    (.base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
    cols
    (fun w hw => by
      rcases List.mem_append.mp hw with hy | hx
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
        exact ⟨.base _ (Or.inl (Or.inr (Or.inl rfl))),
               .base _ (Or.inl (Or.inr (Or.inr (Or.inl rfl)))),
               .base _ (Or.inr (Or.inl ⟨j, Or.inl rfl⟩)),
               .base _ (Or.inr (Or.inl ⟨j, Or.inr rfl⟩))⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact ⟨.base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)),
               .base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)),
               .base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)),
               .base _ (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩))⟩)
  rw [hlen] at hp
  have hdiag : ∀ (z : HybridBatchDom offDiagPlane c m) (i : Fin m),
      (z.A i).a = z.A0.a ∧ (z.A i).d = z.A0.d := fun z i => by
    have hd := z.diff0 i
    unfold offDiagPlane addM at hd
    exact ⟨by cases h1 : (z.A i).a <;> cases h2 : z.A0.a <;> simp_all,
           by cases h1 : (z.A i).d <;> cases h2 : z.A0.d <;> simp_all⟩
  apply decode hp
  rintro f (⟨j, rfl | rfl⟩ | ⟨i, rfl | rfl⟩)
  · exact .base _ ⟨⟨fun z => z.A0.b, fun z => z.A0.c, fun z => z.y0 j, fun z => z.y1 j⟩,
      List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩), Or.inl rfl⟩
  · exact .base _ ⟨⟨fun z => z.A0.b, fun z => z.A0.c, fun z => z.y0 j, fun z => z.y1 j⟩,
      List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩), Or.inr rfl⟩
  · refine .base _ ⟨⟨fun z => (z.A i).b, fun z => (z.A i).c, fun z => z.x0 i, fun z => z.x1 i⟩,
      List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩), Or.inl ?_⟩
    funext z; simp [ShareUpper.top, plus, mul, (hdiag z i).1]
  · refine .base _ ⟨⟨fun z => (z.A i).b, fun z => (z.A i).c, fun z => z.x0 i, fun z => z.x1 i⟩,
      List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩), Or.inr ?_⟩
    funext z; simp [ShareUpper.bot, plus, mul, (hdiag z i).2]

/-- **All-34 Off-Diagonal Hybrid Exact Theorem (`all_34_offdiag_hybrid_exact`):**
    For EVERY one of the 34 off-diagonal-conjugate linear subspaces `L` and EVERY `c ≥ 1, m ≥ 0`,
    `MC(A₀ Y, A₁ x₁, …, Aₘ xₘ | Aᵢ - A₀ ∈ L) = 3(c + m) + 1`. -/
theorem all_34_offdiag_hybrid_exact (L : M → Prop) (h0 : L Matrix.zero)
    (hoff : OffDiagConjugate L) (c m : Nat) (hc : 1 ≤ c) :
    ExactHybridMC L c m (3 * (c + m) + 1) := by
  obtain ⟨P, Q, hP, hQ, hsub⟩ := hoff
  exact ⟨fun p => all_67_hybrid_lower_3cm1 L h0 c m (by omega) p,
         hybrid_batch_conjugate_lower P Q hP hQ hsub c m _ (offDiagPlane_hybrid_upper c m)⟩

/-- Corollary: on ALL 34 off-diagonal spaces, `MC(A B, A' y | A' - A ∈ L) = 10`. -/
theorem all_34_offdiag_ab_ay_eq_10 (L : M → Prop) (h0 : L Matrix.zero)
    (hoff : OffDiagConjugate L) :
    ExactHybridMC L 2 1 10 :=
  all_34_offdiag_hybrid_exact L h0 hoff 2 1 (by omega)

/-- **All-22 Direct-Sum Hybrid Exact Theorem (`all_22_direct_sum_hybrid_exact`):**
    For EVERY one of the 22 direct-sum linear difference spaces `L` (`O03 [3] + O04 [3] +
    O08 [9] + O09 [6] + O10 [1]`) and EVERY `c ≥ 1, m ≥ 0`, the exact unrestricted Boolean
    multiplicative complexity of `(A₀ Y, A₁ x₁, …, Aₘ xₘ)` is `(3c + 1) + 4m`. -/
theorem all_22_direct_sum_hybrid_exact (L : M → Prop) (hDS : IsDirectSum22 L)
    (c m : Nat) (hc : 1 ≤ c) :
    ExactHybridMC L c m ((3 * c + 1) + 4 * m) := by
  refine ⟨fun {k} p => ?_, hybrid_batch_upper L c m⟩
  rcases hDS with ⟨P, Q, hP, hQ, hsub⟩ | ⟨P, Q, hP, hQ, hsub⟩ | ⟨P, Q, hP, hQ, hsub⟩
  · exact rowPlane_hybrid_lower c hc m k (hybrid_batch_conjugate_lower P Q hP hQ hsub c m k p)
  · exact colPlane_hybrid_lower c hc m k (hybrid_batch_conjugate_lower P Q hP hQ hsub c m k p)
  · exact trPlane_hybrid_lower c m k hc (hybrid_batch_conjugate_lower P Q hP hQ hsub c m k p)

/-- **Headline Corollary (`all_22_direct_sum_ab_ay_eq_11`):**
    For EVERY one of the 22 direct-sum linear difference spaces `L` (`O03, O04, O08, O09, O10`),
    computing a full `2 × 2` matrix product `A B` together with a `2 × 1` matrix-vector product
    `A' y` (`A' - A ∈ L`) requires **exactly `11`** unrestricted Boolean AND gates (`7 + 4`,
    zero sharing). -/
theorem all_22_direct_sum_ab_ay_eq_11 (L : M → Prop) (hDS : IsDirectSum22 L) :
    ExactHybridMC L 2 1 11 :=
  all_22_direct_sum_hybrid_exact L hDS 2 1 (by omega)

/-- **Complete 67/67 Hybrid Classification Theorem (`complete_67_hybrid_classification`):**
    For EVERY linear subspace `L ≤ M₂(𝔽₂)` (`IsLinearSubspace L`) and EVERY `c ≥ 1, m ≥ 0`,
    `L` falls into the exact `34 / 22 / 11` trichotomy for `(A₀ Y, A₁ x₁, …, Aₘ xₘ)`:
    - **34 off-diagonal spaces (`O00, O01, O02, O06`):** exact `3(c + m) + 1` (`10` for `(AB, A'y)`);
    - **22 direct-sum spaces (`O03, O04, O08, O09, O10`):** exact `(3c + 1) + 4m` (`11` for `(AB, A'y)`);
    - **11 remaining spaces (`O05, O07`):** `3(c + m) + 1 ≤ MC ≤ (3c + 1) + 4m`. -/
theorem complete_67_hybrid_classification (L : M → Prop) (hL : IsLinearSubspace L)
    (c m : Nat) (hc : 1 ≤ c) :
    (OffDiagConjugate L ∧ ExactHybridMC L c m (3 * (c + m) + 1)) ∨
    (IsDirectSum22 L ∧ ExactHybridMC L c m ((3 * c + 1) + 4 * m)) ∨
    ((ContainsConjugate BeyondStrassen.O05ColLower.o05Plane L ∨
      ContainsConjugate BeyondStrassen.O07ColLower.f4Plane L) ∧
      ¬ OffDiagConjugate L ∧ ¬ IsDirectSum22 L ∧
      (∀ {k : Nat}, Program k (hybridBatchInputs L c m) (hybridBatchOutputs L c m) →
        3 * (c + m) + 1 ≤ k) ∧
      Program ((3 * c + 1) + 4 * m) (hybridBatchInputs L c m) (hybridBatchOutputs L c m)) := by
  by_cases hoff : OffDiagConjugate L
  · exact Or.inl ⟨hoff, all_34_offdiag_hybrid_exact L hL.1 hoff c m hc⟩
  · by_cases hds : IsDirectSum22 L
    · exact Or.inr (Or.inl ⟨hds, all_22_direct_sum_hybrid_exact L hds c m hc⟩)
    · have hobs := non_offdiag_has_obstruction L hL hoff
      rcases hobs with hrow | hcol | htr | ho05 | ho07
      · exact False.elim (hds (Or.inl hrow))
      · exact False.elim (hds (Or.inr (Or.inl hcol)))
      · exact False.elim (hds (Or.inr (Or.inr htr)))
      · exact Or.inr (Or.inr ⟨Or.inl ho05, hoff, hds,
          fun p => all_67_hybrid_lower_3cm1 L hL.1 c m (by omega) p,
          hybrid_batch_upper L c m⟩)
      · exact Or.inr (Or.inr ⟨Or.inr ho07, hoff, hds,
          fun p => all_67_hybrid_lower_3cm1 L hL.1 c m (by omega) p,
          hybrid_batch_upper L c m⟩)

#print axioms hybrid_batch_upper
#print axioms hybrid_batch_conjugate_lower
#print axioms rowPlane_hybrid_lower
#print axioms colPlane_hybrid_lower
#print axioms trPlane_hybrid_lower
#print axioms isDirectSum22_iff_mask
#print axioms census_22_direct_sum_spaces
#print axioms all_67_hybrid_lower_3cm1
#print axioms offDiagPlane_hybrid_upper
#print axioms all_34_offdiag_hybrid_exact
#print axioms all_34_offdiag_ab_ay_eq_10
#print axioms all_22_direct_sum_hybrid_exact
#print axioms all_22_direct_sum_ab_ay_eq_11
#print axioms complete_67_hybrid_classification

end BeyondStrassen.All22HybridExact
