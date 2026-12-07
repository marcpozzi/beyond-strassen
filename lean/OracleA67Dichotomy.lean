import GeneralNDirectSum
import AllSBatchClassification

/-! # Complete 67/67 Single-Block Oracle-`A` Sharp Dichotomy (`MC((A ⊕ Δ) y | oracle(A))`)

    100% pure-algebra, zero-search Lean 4 formalization proving the exact unrestricted
    multiplicative complexity of computing a single `2 × 2` matrix-vector product
    `(A ⊕ Δ) y` when an **arbitrary Boolean oracle of all 4 entries of `A`** (all `65,536`
    Boolean functions of `A`) is given for free, while `Δ ∈ L` and `y ∈ 𝔽₂²` are raw inputs:

      `MC((A ⊕ Δ) y | oracle(A)) = 3`  if `L` is `(GL₂ × GL₂)`-conjugate into `O06 = {a = d = 0}` (34 spaces),
      `MC((A ⊕ Δ) y | oracle(A)) = 4`  for ALL remaining 33 subspaces (`O03, O04, O05, O07, O08, O09, O10`).

    New pure-algebra engines introduced in this module (zero search, zero `sorry`, zero `native_decide`):
    1. **Two-Gate Oracle Range Bound (`two_gate_oracle_range_le_4`)**:
       Any `2`-gate unrestricted circuit over `oracle(U) ∪ {y₀, y₁}` computing a linear map
       `M(u) y = (a(u) y₀ ⊕ b(u) y₁, c(u) y₀ ⊕ d(u) y₁)` forces `M(u)` to factor through just
       two Boolean coordinates `(p(u), q(u))` — taking at most `4` distinct values in `M₂(𝔽₂)`.
    2. **Universal Nonlinear-Feedback Collapse (`two_gate_single_bit_factorization`)**:
       Any `2`-gate unrestricted circuit (with arbitrary nonlinear feedback `g₂ → g₃`!) over
       `K ∪ {y}` computing `(r₀(u) ⊕ φ₀(u) y, r₁(u) ⊕ φ₁(u) y)` with linearly independent `φ₀, φ₁`
       mod constants forces BOTH outputs' `y = 0` parts (in an invertible `GL₂` basis) to factor
       as `p · Φ₂` and `q · Φ₃` modulo `Aff K` (the nonlinear feedback `g₂ → g₃` vanishes
       identically via `x(x ⊕ 1) = 0` over `𝔽₂`!).
    3. **Pure-Algebra Lower Bounds `MC = 4` on `O07` (`𝔽₄`) and `O05` (upper-triangular equal-diag)**
       even with an arbitrary Boolean oracle of `A` — explaining structurally why `O07` and `O05`
       reject every `O06`-style shared-matrix-gate saving.
    4. **Complete 67/67 Exact Dichotomy (`complete_67_oracleA_dichotomy`)** bridging every
       linear subspace `L ≤ M₂(𝔽₂)` (`Complete67Classification.isLinearSubspace`).

    Zero `sorry`, zero `native_decide`, standard axioms only. -/
namespace BeyondStrassen.OracleA67Dichotomy

open BeyondStrassen.Restriction
open BeyondStrassen.Matrix
open BeyondStrassen.SharedRowColBatchLower
open BeyondStrassen.SharedTraceColLower
open BeyondStrassen.O05ColLower
open BeyondStrassen.O07ColLower
open BeyondStrassen.GeneralNDirectSum
open BeyondStrassen.Complete67Classification
open BeyondStrassen.AllSBatchClassification

/-! ### 1. Domain, Conjugation Transport, and Universal Upper Bounds (`3` on `O06`, `4` on all) -/

/-- Domain for a single matrix-vector product `(A ⊕ Δ) y` with `Δ ∈ L` and arbitrary `A ∈ M₂(𝔽₂)`. -/
structure OracleABlockDom (L : M → Prop) where
  A : M
  Δ : M
  inL : L Δ
  y0 : Bool
  y1 : Bool

/-- Inputs for `OracleABlockDom L`: an ARBITRARY Boolean oracle of `A` plus raw `Δ` and `(y0, y1)`. -/
def oracleABlockInputs (L : M → Prop) : Family (OracleABlockDom L) := fun f =>
  (∃ φ : M → Bool, f = fun z => φ z.A) ∨
  MatrixLower.ports (fun z => z.Δ) f ∨
  f = (fun z => z.y0) ∨
  f = (fun z => z.y1)

/-- Outputs for `OracleABlockDom L`: the 2 entries of `(A ⊕ Δ) y`. -/
def oracleABlockOutputs (L : M → Prop) : Family (OracleABlockDom L) := fun f =>
  f = (fun z => xor ((addM z.A z.Δ).a && z.y0) ((addM z.A z.Δ).b && z.y1)) ∨
  f = (fun z => xor ((addM z.A z.Δ).c && z.y0) ((addM z.A z.Δ).d && z.y1))

private def mulVec2 (A : M) (v0 v1 : Bool) : Bool × Bool :=
  (xor (A.a && v0) (A.b && v1), xor (A.c && v0) (A.d && v1))

private theorem mulVec2_assoc (P A : M) (v0 v1 : Bool) :
    mulVec2 (multiply P A) v0 v1 = mulVec2 P (mulVec2 A v0 v1).1 (mulVec2 A v0 v1).2 := by
  rcases P with ⟨p0, p1, p2, p3⟩; rcases A with ⟨a0, a1, a2, a3⟩
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;>
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
  cases v0 <;> cases v1 <;> rfl

private theorem mulVec2_inv_cancel (P : M) (hP : det P = true) (v0 v1 : Bool) :
    mulVec2 (adj P) (mulVec2 P v0 v1).1 (mulVec2 P v0 v1).2 = (v0, v1) := by
  rcases P with ⟨p0, p1, p2, p3⟩
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;>
    simp [det] at hP <;> cases v0 <;> cases v1 <;> rfl

private theorem mulVec2_inv_cancel_r (P : M) (hP : det P = true) (v0 v1 : Bool) :
    mulVec2 P (mulVec2 (adj P) v0 v1).1 (mulVec2 (adj P) v0 v1).2 = (v0, v1) := by
  rcases P with ⟨p0, p1, p2, p3⟩
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;>
    simp [det] at hP <;> cases v0 <;> cases v1 <;> rfl

private theorem mul_add_dist2 (P Q X Y : M) :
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

private theorem aff_lin2' {X : Type} {B : Family X} (b0 b1 : Bool) {s0 s1 : Signal X}
    (h0 : Aff B s0) (h1 : Aff B s1) :
    Aff B (fun z => xor (b0 && s0 z) (b1 && s1 z)) := by
  cases b0 <;> cases b1
  · simpa using (Aff.konst false (B := B))
  · simpa using h1
  · simpa using h0
  · exact Aff.add h0 h1

/-- **`GL₂ × GL₂` Conjugation Transport for Single-Block Oracle-`A` Complexity:**
    If `P · L1 · Q ⊆ L2` with `P, Q ∈ GL₂(𝔽₂)`, then any `k`-gate circuit on `L2`
    transports to a `k`-gate circuit on `L1`. -/
theorem oracleA_block_conjugate {L1 L2 : M → Prop} (P Q : M)
    (hP : det P = true) (hQ : det Q = true)
    (hmap : ∀ Δ, L1 Δ → L2 (multiply (multiply P Δ) Q))
    {k : Nat} (p : Program k (oracleABlockInputs L2) (oracleABlockOutputs L2)) :
    Program k (oracleABlockInputs L1) (oracleABlockOutputs L1) := by
  let emb : OracleABlockDom L1 → OracleABlockDom L2 := fun z =>
    { A := multiply (multiply P z.A) Q
      Δ := multiply (multiply P z.Δ) Q
      inL := hmap z.Δ z.inL
      y0 := (mulVec2 (adj Q) z.y0 z.y1).1
      y1 := (mulVec2 (adj Q) z.y0 z.y1).2 }
  have hp := programPull p emb (C := oracleABlockInputs L1) (by
    rintro f (⟨φ, rfl⟩ | hΔ | rfl | rfl)
    · exact .base _ (Or.inl ⟨fun A => φ (multiply (multiply P A) Q), rfl⟩)
    · have hready : MatrixLower.Ready (oracleABlockInputs L1) (fun z => z.Δ) :=
        ⟨.base _ (Or.inr (Or.inl (Or.inl rfl))),
         .base _ (Or.inr (Or.inl (Or.inr (Or.inl rfl)))),
         .base _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))),
         .base _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))⟩
      have hR := (hready.left P).right Q
      rcases hΔ with rfl | rfl | rfl | rfl
      · exact hR.a
      · exact hR.b
      · exact hR.c
      · exact hR.d
    · exact aff_lin2' (adj Q).a (adj Q).b
        (.base _ (Or.inr (Or.inr (Or.inl rfl)))) (.base _ (Or.inr (Or.inr (Or.inr rfl))))
    · exact aff_lin2' (adj Q).c (adj Q).d
        (.base _ (Or.inr (Or.inr (Or.inl rfl)))) (.base _ (Or.inr (Or.inr (Or.inr rfl)))))
  apply decode hp
  have hmul : ∀ z : OracleABlockDom L1,
      mulVec2 (addM (emb z).A (emb z).Δ) (emb z).y0 (emb z).y1 =
      mulVec2 P (mulVec2 (addM z.A z.Δ) z.y0 z.y1).1 (mulVec2 (addM z.A z.Δ) z.y0 z.y1).2 := by
    intro z; dsimp only [emb]
    rw [mul_add_dist2, mulVec2_assoc, mulVec2_assoc, mulVec2_inv_cancel_r Q hQ]
  rintro f (rfl | rfl)
  · have hp0 : Aff (image emb (oracleABlockOutputs L2))
        (fun z => (mulVec2 (addM (emb z).A (emb z).Δ) (emb z).y0 (emb z).y1).1) :=
      .base _ ⟨_, Or.inl rfl, rfl⟩
    have hp1 : Aff (image emb (oracleABlockOutputs L2))
        (fun z => (mulVec2 (addM (emb z).A (emb z).Δ) (emb z).y0 (emb z).y1).2) :=
      .base _ ⟨_, Or.inr rfl, rfl⟩
    have h := aff_lin2' (adj P).a (adj P).b hp0 hp1
    have hEq : (fun z : OracleABlockDom L1 =>
        xor ((adj P).a && (mulVec2 (addM (emb z).A (emb z).Δ) (emb z).y0 (emb z).y1).1)
            ((adj P).b && (mulVec2 (addM (emb z).A (emb z).Δ) (emb z).y0 (emb z).y1).2)) =
      (fun z : OracleABlockDom L1 => xor ((addM z.A z.Δ).a && z.y0) ((addM z.A z.Δ).b && z.y1)) := by
      funext z
      have hc := congrArg Prod.fst
        (mulVec2_inv_cancel P hP (mulVec2 (addM z.A z.Δ) z.y0 z.y1).1
                                 (mulVec2 (addM z.A z.Δ) z.y0 z.y1).2)
      rw [← hmul z] at hc; exact hc
    rw [hEq] at h; exact h
  · have hp0 : Aff (image emb (oracleABlockOutputs L2))
        (fun z => (mulVec2 (addM (emb z).A (emb z).Δ) (emb z).y0 (emb z).y1).1) :=
      .base _ ⟨_, Or.inl rfl, rfl⟩
    have hp1 : Aff (image emb (oracleABlockOutputs L2))
        (fun z => (mulVec2 (addM (emb z).A (emb z).Δ) (emb z).y0 (emb z).y1).2) :=
      .base _ ⟨_, Or.inr rfl, rfl⟩
    have h := aff_lin2' (adj P).c (adj P).d hp0 hp1
    have hEq : (fun z : OracleABlockDom L1 =>
        xor ((adj P).c && (mulVec2 (addM (emb z).A (emb z).Δ) (emb z).y0 (emb z).y1).1)
            ((adj P).d && (mulVec2 (addM (emb z).A (emb z).Δ) (emb z).y0 (emb z).y1).2)) =
      (fun z : OracleABlockDom L1 => xor ((addM z.A z.Δ).c && z.y0) ((addM z.A z.Δ).d && z.y1)) := by
      funext z
      have hc := congrArg Prod.snd
        (mulVec2_inv_cancel P hP (mulVec2 (addM z.A z.Δ) z.y0 z.y1).1
                                 (mulVec2 (addM z.A z.Δ) z.y0 z.y1).2)
      rw [← hmul z] at hc; exact hc
    rw [hEq] at h; exact h

/-- Universal naive `4`-gate upper bound for `OracleABlockDom L` on EVERY `L : M → Prop`. -/
theorem oracleA_block_upper_4 (L : M → Prop) :
    Program 4 (oracleABlockInputs L) (oracleABlockOutputs L) := by
  have ha : Aff (oracleABlockInputs L) (fun z : OracleABlockDom L => (addM z.A z.Δ).a) :=
    .add (.base _ (Or.inl ⟨fun A => A.a, rfl⟩)) (.base _ (Or.inr (Or.inl (Or.inl rfl))))
  have hb : Aff (oracleABlockInputs L) (fun z : OracleABlockDom L => (addM z.A z.Δ).b) :=
    .add (.base _ (Or.inl ⟨fun A => A.b, rfl⟩)) (.base _ (Or.inr (Or.inl (Or.inr (Or.inl rfl)))))
  have hc : Aff (oracleABlockInputs L) (fun z : OracleABlockDom L => (addM z.A z.Δ).c) :=
    .add (.base _ (Or.inl ⟨fun A => A.c, rfl⟩)) (.base _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))
  have hd : Aff (oracleABlockInputs L) (fun z : OracleABlockDom L => (addM z.A z.Δ).d) :=
    .add (.base _ (Or.inl ⟨fun A => A.d, rfl⟩)) (.base _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl))))))
  have hy0 : Aff (oracleABlockInputs L) (fun z : OracleABlockDom L => z.y0) :=
    .base _ (Or.inr (Or.inr (Or.inl rfl)))
  have hy1 : Aff (oracleABlockInputs L) (fun z : OracleABlockDom L => z.y1) :=
    .base _ (Or.inr (Or.inr (Or.inr rfl)))
  refine .gate ha hy0
    (.gate (weaken hb) (weaken hy1)
      (.gate (weaken (weaken hc)) (weaken (weaken hy0))
        (.gate (weaken (weaken (weaken hd))) (weaken (weaken (weaken hy1)))
          (.done ?_))))
  rintro f (rfl | rfl)
  · exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
               (.base _ (Or.inl (Or.inl (Or.inr rfl))))
  · exact .add (.base _ (Or.inl (Or.inr rfl)))
               (.base _ (Or.inr rfl))

/-- Explicit `3`-gate upper bound on `offDiagPlane` (`O06`: `Δ.a = false ∧ Δ.d = false`):
      `g0 = (a ⊕ y1)(d ⊕ y0)`
      `g1 = (b ⊕ Δ.b ⊕ d ⊕ y0) y1`
      `g2 = (c ⊕ Δ.c ⊕ a ⊕ y1) y0`
      `o0 = g0 ⊕ g1 ⊕ (a && d)`,  `o1 = g0 ⊕ g2 ⊕ (a && d)`. -/
theorem oracleA_offDiag_upper_3 :
    Program 3 (oracleABlockInputs offDiagPlane) (oracleABlockOutputs offDiagPlane) := by
  let B := oracleABlockInputs offDiagPlane
  have ha : Aff B (fun z => z.A.a) := .base _ (Or.inl ⟨fun A => A.a, rfl⟩)
  have hb : Aff B (fun z => z.A.b) := .base _ (Or.inl ⟨fun A => A.b, rfl⟩)
  have hc : Aff B (fun z => z.A.c) := .base _ (Or.inl ⟨fun A => A.c, rfl⟩)
  have hd : Aff B (fun z => z.A.d) := .base _ (Or.inl ⟨fun A => A.d, rfl⟩)
  have had : Aff B (fun z => z.A.a && z.A.d) := .base _ (Or.inl ⟨fun A => A.a && A.d, rfl⟩)
  have hdb : Aff B (fun z => z.Δ.b) := .base _ (Or.inr (Or.inl (Or.inr (Or.inl rfl))))
  have hdc : Aff B (fun z => z.Δ.c) := .base _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
  have hy0 : Aff B (fun z => z.y0) := .base _ (Or.inr (Or.inr (Or.inl rfl)))
  have hy1 : Aff B (fun z => z.y1) := .base _ (Or.inr (Or.inr (Or.inr rfl)))
  let g0 : Signal (OracleABlockDom offDiagPlane) := mul (plus (fun z => z.A.a) (fun z => z.y1))
    (plus (fun z => z.A.d) (fun z => z.y0))
  let g1 : Signal (OracleABlockDom offDiagPlane) :=
    mul (plus (plus (fun z => z.A.b) (fun z => z.Δ.b)) (plus (fun z => z.A.d) (fun z => z.y0))) (fun z => z.y1)
  let g2 : Signal (OracleABlockDom offDiagPlane) :=
    mul (plus (plus (fun z => z.A.c) (fun z => z.Δ.c)) (plus (fun z => z.A.a) (fun z => z.y1))) (fun z => z.y0)
  refine .gate (.add ha hy1) (.add hd hy0)
    (.gate (weaken (.add (.add hb hdb) (.add hd hy0))) (weaken hy1)
      (.gate (weaken (weaken (.add (.add hc hdc) (.add ha hy1)))) (weaken (weaken hy0))
        (.done ?_)))
  rintro f (rfl | rfl)
  · have heq : (fun z : OracleABlockDom offDiagPlane => xor ((addM z.A z.Δ).a && z.y0) ((addM z.A z.Δ).b && z.y1)) =
        plus (plus g0 g1) (fun z => z.A.a && z.A.d) := by
      funext z
      obtain ⟨hza, _⟩ := z.inL
      simp only [addM, hza, plus, mul, g0, g1]
      generalize z.A.a = a; generalize z.A.b = b; generalize z.A.d = d
      generalize z.Δ.b = db; generalize z.y0 = y0; generalize z.y1 = y1
      cases a <;> cases b <;> cases d <;> cases db <;> cases y0 <;> cases y1 <;> rfl
    rw [heq]
    exact .add (.add (.base _ (Or.inl (Or.inl (Or.inr rfl)))) (.base _ (Or.inl (Or.inr rfl))))
               (weaken (weaken (weaken had)))
  · have heq : (fun z : OracleABlockDom offDiagPlane => xor ((addM z.A z.Δ).c && z.y0) ((addM z.A z.Δ).d && z.y1)) =
        plus (plus g0 g2) (fun z => z.A.a && z.A.d) := by
      funext z
      obtain ⟨_, hzd⟩ := z.inL
      simp only [addM, hzd, plus, mul, g0, g2]
      generalize z.A.a = a; generalize z.A.c = c; generalize z.A.d = d
      generalize z.Δ.c = dc; generalize z.y0 = y0; generalize z.y1 = y1
      cases a <;> cases c <;> cases d <;> cases dc <;> cases y0 <;> cases y1 <;> rfl
    rw [heq]
    exact .add (.add (.base _ (Or.inl (Or.inl (Or.inr rfl)))) (.base _ (Or.inr rfl)))
               (weaken (weaken (weaken had)))

/-! ### 2. Pure-Algebra Engine 1: Two-Gate Oracle Range Bound (`two_gate_oracle_range_le_4`) -/

/-- Inputs `oracle(U) ∪ {y0, y1}` on `U × Bool × Bool`. -/
def ora2Inputs (U : Type) : Family (U × Bool × Bool) := fun f =>
  (∃ φ : U → Bool, f = fun q => φ q.1) ∨
  f = (fun q => q.2.1) ∨ f = (fun q => q.2.2)

private theorem aff_ora2_decomp {U : Type} {f : Signal (U × Bool × Bool)}
    (hf : Aff (ora2Inputs U) f) :
    ∃ (h : U → Bool) (c0 c1 : Bool),
      f = fun q => xor (h q.1) (xor (c0 && q.2.1) (c1 && q.2.2)) := by
  induction hf with
  | konst b =>
    exact ⟨fun _ => b, false, false, funext fun _ => by simp⟩
  | base g hg =>
    rcases hg with ⟨φ, rfl⟩ | rfl | rfl
    · exact ⟨φ, false, false, funext fun _ => by simp⟩
    · exact ⟨fun _ => false, true, false, funext fun _ => by simp⟩
    · exact ⟨fun _ => false, false, true, funext fun _ => by simp⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨h1, a0, a1, rfl⟩ := ih1
    obtain ⟨h2, b0, b1, rfl⟩ := ih2
    refine ⟨fun u => xor (h1 u) (h2 u), xor a0 b0, xor a1 b1, funext fun ⟨u, y0, y1⟩ => ?_⟩
    simp only [plus]
    cases h1 u <;> cases h2 u <;> cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases y0 <;> cases y1 <;> rfl

/-- Inputs `oracle(U) ∪ {y}` on `U × Bool`. -/
def ora1Inputs (U : Type) : Family (U × Bool) := fun f =>
  (∃ φ : U → Bool, f = fun q => φ q.1) ∨ f = (fun q => q.2)

private theorem aff_ora1_decomp {U : Type} {f : Signal (U × Bool)}
    (hf : Aff (ora1Inputs U) f) :
    ∃ (h : U → Bool) (c : Bool), f = fun q => xor (h q.1) (c && q.2) := by
  induction hf with
  | konst b => exact ⟨fun _ => b, false, funext fun _ => by simp⟩
  | base g hg =>
    rcases hg with ⟨φ, rfl⟩ | rfl
    · exact ⟨φ, false, funext fun _ => by simp⟩
    · exact ⟨fun _ => false, true, funext fun _ => by simp⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨h1, a, rfl⟩ := ih1; obtain ⟨h2, b, rfl⟩ := ih2
    refine ⟨fun u => xor (h1 u) (h2 u), xor a b, funext fun ⟨u, y⟩ => ?_⟩
    simp only [plus]; cases h1 u <;> cases h2 u <;> cases a <;> cases b <;> cases y <;> rfl

/-- Helper: A 1-gate circuit over `oracle(U) ∪ {y}` computing `(r0 ⊕ φ0 y, r1 ⊕ φ1 y)` forces
    both `φ0` and `φ1` to lie in `span(1, p)` for a single Boolean function `p : U → Bool`. -/
private theorem one_gate_ora1_deriv {U : Type} {r0 r1 φ0 φ1 : U → Bool}
    (p : Program 1 (ora1Inputs U) (fun f =>
      f = (fun q => xor (r0 q.1) (φ0 q.1 && q.2)) ∨
      f = (fun q => xor (r1 q.1) (φ1 q.1 && q.2)))) :
    ∃ (q : U → Bool) (c00 c01 c10 c11 : Bool),
      (∀ u, φ0 u = xor c00 (c01 && q u)) ∧ (∀ u, φ1 u = xor c10 (c11 && q u)) := by
  cases p with
  | @gate _ _ _ L R hL hR rest =>
    cases rest with
    | done dec =>
      have hd0 := dec _ (Or.inl rfl)
      have hd1 := dec _ (Or.inr rfl)
      obtain ⟨s0, b0, hb0, heq0⟩ := lastCoefficient hd0
      obtain ⟨s1, b1, hb1, heq1⟩ := lastCoefficient hd1
      obtain ⟨h0, d0, rfl⟩ := aff_ora1_decomp hb0
      obtain ⟨h1, d1, rfl⟩ := aff_ora1_decomp hb1
      let q : U → Bool := fun u => xor (mul L R (u, true)) (mul L R (u, false))
      refine ⟨q, d0, s0, d1, s1, ?_, ?_⟩
      · intro u
        have ht := congrFun heq0 (u, true)
        have hf := congrFun heq0 (u, false)
        simp only [plus, scale, Bool.and_true, Bool.and_false, Bool.xor_false] at ht hf
        dsimp only [q]
        generalize r0 u = R0 at ht hf; generalize φ0 u = P0 at ht ⊢; generalize h0 u = H0 at ht hf
        generalize mul L R (u, true) = G1 at ht ⊢; generalize mul L R (u, false) = G0 at hf ⊢
        revert ht hf
        cases R0 <;> cases P0 <;> cases H0 <;> cases d0 <;> cases s0 <;> cases G1 <;> cases G0 <;> decide
      · intro u
        have ht := congrFun heq1 (u, true)
        have hf := congrFun heq1 (u, false)
        simp only [plus, scale, Bool.and_true, Bool.and_false, Bool.xor_false] at ht hf
        dsimp only [q]
        generalize r1 u = R1 at ht hf; generalize φ1 u = P1 at ht ⊢; generalize h1 u = H1 at ht hf
        generalize mul L R (u, true) = G1 at ht ⊢; generalize mul L R (u, false) = G0 at hf ⊢
        revert ht hf
        cases R1 <;> cases P1 <;> cases H1 <;> cases d1 <;> cases s1 <;> cases G1 <;> cases G0 <;> decide

private theorem bool_eval4_core (A B H d0 d1 s1 s2 x00 x10 x01 x11 y00 y10 y01 y11 : Bool)
    (h00 : false = xor (xor H (s1 && x00)) (s2 && y00))
    (h10 : A = xor (xor (xor H d0) (s1 && x10)) (s2 && y10))
    (h01 : B = xor (xor (xor H d1) (s1 && x01)) (s2 && y01))
    (h11 : xor A B = xor (xor (xor H (xor d0 d1)) (s1 && x11)) (s2 && y11)) :
    A = xor d0 (xor (s1 && xor x10 x00) (s2 && xor y10 y00)) ∧
    B = xor d1 (xor (s1 && xor x01 x00) (s2 && xor y01 y00)) ∧
    xor (s1 && xor (xor x00 x10) (xor x01 x11)) (s2 && xor (xor y00 y10) (xor y01 y11)) = false := by
  have hH : H = xor (s1 && x00) (s2 && y00) := by
    generalize (s1 && x00) = u at h00 ⊢; generalize (s2 && y00) = v at h00 ⊢
    revert h00; cases H <;> cases u <;> cases v <;> decide
  subst hH
  have hA : A = xor d0 (xor (s1 && xor x10 x00) (s2 && xor y10 y00)) := by
    rw [h10]; cases d0 <;> cases s1 <;> cases s2 <;> cases x00 <;> cases x10 <;> cases y00 <;> cases y10 <;> rfl
  have hB : B = xor d1 (xor (s1 && xor x01 x00) (s2 && xor y01 y00)) := by
    rw [h01]; cases d1 <;> cases s1 <;> cases s2 <;> cases x00 <;> cases x01 <;> cases y00 <;> cases y01 <;> rfl
  refine ⟨hA, hB, ?_⟩
  have hx1 : xor (s1 && xor x10 x00) (s1 && xor x01 x00) = (s1 && xor x10 x01) := by
    cases s1 <;> cases x00 <;> cases x10 <;> cases x01 <;> rfl
  have hy1 : xor (s2 && xor y10 y00) (s2 && xor y01 y00) = (s2 && xor y10 y01) := by
    cases s2 <;> cases y00 <;> cases y10 <;> cases y01 <;> rfl
  have hx2 : xor (s1 && x00) (s1 && x11) = (s1 && xor x00 x11) := by
    cases s1 <;> cases x00 <;> cases x11 <;> rfl
  have hy2 : xor (s2 && y00) (s2 && y11) = (s2 && xor y00 y11) := by
    cases s2 <;> cases y00 <;> cases y11 <;> rfl
  have hx3 : xor (s1 && xor x10 x01) (s1 && xor x00 x11) = (s1 && xor (xor x00 x10) (xor x01 x11)) := by
    cases s1 <;> cases x00 <;> cases x10 <;> cases x01 <;> cases x11 <;> rfl
  have hy3 : xor (s2 && xor y10 y01) (s2 && xor y00 y11) = (s2 && xor (xor y00 y10) (xor y01 y11)) := by
    cases s2 <;> cases y00 <;> cases y10 <;> cases y01 <;> cases y11 <;> rfl
  have hAB : xor A B = xor (xor d0 d1) (xor (s1 && xor x10 x01) (s2 && xor y10 y01)) := by
    rw [hA, hB]
    have hrearr : ∀ a b c d e f : Bool, xor (xor a (xor b c)) (xor d (xor e f)) =
        xor (xor a d) (xor (xor b e) (xor c f)) := by decide
    rw [hrearr, hx1, hy1]
  have hR : xor (xor (xor (xor (s1 && x00) (s2 && y00)) (xor d0 d1)) (s1 && x11)) (s2 && y11) =
      xor (xor d0 d1) (xor (s1 && xor x00 x11) (s2 && xor y00 y11)) := by
    have hrearr : ∀ a b c d e : Bool, xor (xor (xor (xor a b) c) d) e =
        xor c (xor (xor a d) (xor b e)) := by decide
    rw [hrearr, hx2, hy2]
  rw [hAB, hR] at h11
  rw [← hx3, ← hy3]
  generalize xor d0 d1 = D at h11
  generalize (s1 && xor x10 x01) = U1 at h11 ⊢; generalize (s2 && xor y10 y01) = V1 at h11 ⊢
  generalize (s1 && xor x00 x11) = U2 at h11 ⊢; generalize (s2 && xor y00 y11) = V2 at h11 ⊢
  revert h11; cases D <;> cases U1 <;> cases V1 <;> cases U2 <;> cases V2 <;> decide

private theorem bool_dep_g1_eq (s1 t1 s2 t2 fa1 fb1 fa2 fb2 : Bool)
    (hdep : xor (s1 && t2) (t1 && s2) = false)
    (hP : (if s1 || s2 then xor ((xor fa1 s1) && (xor fb1 s2)) (fa1 && fb1)
           else xor ((xor fa1 t1) && (xor fb1 t2)) (fa1 && fb1)) =
          (if s1 || s2 then xor ((xor fa2 s1) && (xor fb2 s2)) (fa2 && fb2)
           else xor ((xor fa2 t1) && (xor fb2 t2)) (fa2 && fb2))) :
    xor ((xor fa1 s1) && (xor fb1 s2)) (fa1 && fb1) =
      xor ((xor fa2 s1) && (xor fb2 s2)) (fa2 && fb2) ∧
    xor ((xor fa1 t1) && (xor fb1 t2)) (fa1 && fb1) =
      xor ((xor fa2 t1) && (xor fb2 t2)) (fa2 && fb2) := by
  revert hdep hP
  cases s1 <;> cases t1 <;> cases s2 <;> cases t2 <;>
  cases fa1 <;> cases fb1 <;> cases fa2 <;> cases fb2 <;> decide

private theorem bool_det_g2_eq (U10 U01 V10 V01 a1 b1 a2 b2 : Bool)
    (hq1 : xor (xor (a1 && b1) (xor a1 U10 && xor b1 V10))
               (xor (xor a1 U01 && xor b1 V01) (xor a1 (xor U10 U01) && xor b1 (xor V10 V01))) = false)
    (hq2 : xor (xor (a2 && b2) (xor a2 U10 && xor b2 V10))
               (xor (xor a2 U01 && xor b2 V01) (xor a2 (xor U10 U01) && xor b2 (xor V10 V01))) = false)
    (hQ : (if U10 || V10 then xor (xor a1 U10 && xor b1 V10) (a1 && b1)
           else xor (xor a1 U01 && xor b1 V01) (a1 && b1)) =
          (if U10 || V10 then xor (xor a2 U10 && xor b2 V10) (a2 && b2)
           else xor (xor a2 U01 && xor b2 V01) (a2 && b2))) :
    xor (xor a1 U10 && xor b1 V10) (a1 && b1) = xor (xor a2 U10 && xor b2 V10) (a2 && b2) ∧
    xor (xor a1 U01 && xor b1 V01) (a1 && b1) = xor (xor a2 U01 && xor b2 V01) (a2 && b2) := by
  revert hq1 hq2 hQ
  cases U10 <;> cases U01 <;> cases V10 <;> cases V01 <;>
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> decide

/-- **Pure-Algebra Engine 1 (`two_gate_oracle_range_le_4`):**
    If a `2`-gate unrestricted Boolean circuit over `oracle(U) ∪ {y₀, y₁}` computes a linear
    map `M(u) y = (a(u) y₀ ⊕ b(u) y₁, c(u) y₀ ⊕ d(u) y₁)`, then there exist TWO Boolean
    functions `p, q : U → Bool` such that `M(u)` depends ONLY on `(p(u), q(u))`!
    In particular, `M(u)` can take AT MOST `4` distinct values in `M₂(𝔽₂)`. -/
theorem two_gate_oracle_range_le_4 {U : Type} {a b c d : U → Bool}
    (prog : Program 2 (ora2Inputs U) (fun f =>
      f = (fun q => xor (a q.1 && q.2.1) (b q.1 && q.2.2)) ∨
      f = (fun q => xor (c q.1 && q.2.1) (d q.1 && q.2.2)))) :
    ∃ (p q : U → Bool), ∀ u1 u2 : U,
      p u1 = p u2 → q u1 = q u2 →
      a u1 = a u2 ∧ b u1 = b u2 ∧ c u1 = c u2 ∧ d u1 = d u2 := by
  -- Helper for restricting a 2-gate program along `L = 0` when `(s, t) ≠ (0, 0)`!
  have restrict_line : ∀ {f0 : U → Bool} {s t : Bool} {g1 : Signal (U × Bool × Bool)},
      (s = true ∨ t = true) →
      (∀ q, xor (f0 q.1) (xor (s && q.2.1) (t && q.2.2)) = false → g1 q = false) →
      Program 1 (addWire (ora2Inputs U) g1) (fun f =>
        f = (fun q => xor (a q.1 && q.2.1) (b q.1 && q.2.2)) ∨
        f = (fun q => xor (c q.1 && q.2.1) (d q.1 && q.2.2))) →
      ∃ (φ : U → Bool), ∀ u1 u2 : U, φ u1 = φ u2 →
        (xor (t && a u1) (s && b u1) = xor (t && a u2) (s && b u2)) ∧
        (xor (t && c u1) (s && d u1) = xor (t && c u2) (s && d u2)) := by
    intro f0 s t g1 hst hkill tail
    let emb : U × Bool → U × Bool × Bool := fun ⟨u, y⟩ =>
      if s then (u, xor (f0 u) (t && y), y)
      else (u, y, f0 u)
    have hemb_zero : ∀ q : U × Bool, g1 (emb q) = false := fun ⟨u, y⟩ => by
      apply hkill
      cases s <;> cases t <;> simp_all [emb]
    have hp1 : Program 1 (ora1Inputs U) (fun f =>
        f = (fun q => xor (if s then a q.1 && f0 q.1 else b q.1 && f0 q.1)
                          (xor (t && a q.1) (s && b q.1) && q.2)) ∨
        f = (fun q => xor (if s then c q.1 && f0 q.1 else d q.1 && f0 q.1)
                          (xor (t && c q.1) (s && d q.1) && q.2))) := by
      have hp := programPull tail emb (C := ora1Inputs U) (by
        rintro f ((⟨φ, rfl⟩ | rfl | rfl) | hEq)
        · exact .base _ (Or.inl ⟨φ, funext fun ⟨u, y⟩ => by cases s <;> simp [pull, emb]⟩)
        · cases s
          · exact .base _ (Or.inr (funext fun ⟨u, y⟩ => by simp [pull, emb]))
          · cases t
            · exact .base _ (Or.inl ⟨f0, funext fun ⟨u, y⟩ => by simp [pull, emb]⟩)
            · exact .add (.base _ (Or.inl ⟨f0, rfl⟩)) (.base _ (Or.inr rfl))
        · cases s
          · exact .base _ (Or.inl ⟨f0, funext fun ⟨u, y⟩ => by simp [pull, emb]⟩)
          · exact .base _ (Or.inr (funext fun ⟨u, y⟩ => by simp [pull, emb]))
        · rw [hEq]
          have hz : pull emb g1 = fun _ => false := funext hemb_zero
          rw [hz]; exact .konst false)
      refine decode hp ?_
      rintro f (rfl | rfl)
      · refine .base _ ⟨_, Or.inl rfl, funext fun ⟨u, y⟩ => ?_⟩
        cases s <;> cases t <;> simp_all [pull, emb]
        · cases a u <;> cases b u <;> cases f0 u <;> cases y <;> rfl
        · cases a u <;> cases b u <;> cases f0 u <;> cases y <;> rfl
      · refine .base _ ⟨_, Or.inr rfl, funext fun ⟨u, y⟩ => ?_⟩
        cases s <;> cases t <;> simp_all [pull, emb]
        · cases c u <;> cases d u <;> cases f0 u <;> cases y <;> rfl
        · cases c u <;> cases d u <;> cases f0 u <;> cases y <;> rfl
    obtain ⟨φ, c00, c01, c10, c11, h0, h1⟩ := one_gate_ora1_deriv
      (r0 := fun u => if s then a u && f0 u else b u && f0 u)
      (r1 := fun u => if s then c u && f0 u else d u && f0 u)
      (φ0 := fun u => xor (t && a u) (s && b u))
      (φ1 := fun u => xor (t && c u) (s && d u)) hp1
    exact ⟨φ, fun u1 u2 hφ => ⟨by rw [h0 u1, h0 u2, hφ], by rw [h1 u1, h1 u2, hφ]⟩⟩
  -- Unwrap the first gate `g1 = L1 * R1`
  cases prog with
  | @gate _ _ _ L1 R1 hL1 hR1 tail1 =>
    obtain ⟨f1, s1, t1, rfl⟩ := aff_ora2_decomp hL1
    obtain ⟨f2, s2, t2, rfl⟩ := aff_ora2_decomp hR1
    by_cases hindep : xor (s1 && t2) (t1 && s2) = true
    · -- Subcase 1.1: `(s1, t1)` and `(s2, t2)` are linearly independent -> restrict `L1 = 0` AND `R1 = 0`!
      have hst1 : s1 = true ∨ t1 = true := by cases s1 <;> cases t1 <;> cases s2 <;> cases t2 <;> simp_all
      have hst2 : s2 = true ∨ t2 = true := by cases s1 <;> cases t1 <;> cases s2 <;> cases t2 <;> simp_all
      obtain ⟨p, hp⟩ := restrict_line (f0 := f1) (s := s1) (t := t1) hst1 (fun q hq => by simp [mul, hq]) tail1
      obtain ⟨q, hq⟩ := restrict_line (f0 := f2) (s := s2) (t := t2) hst2 (fun r hr => by simp [mul, hr]) tail1
      refine ⟨p, q, fun u1 u2 hpq hqq => ?_⟩
      obtain ⟨ha1, hc1⟩ := hp u1 u2 hpq
      obtain ⟨ha2, hc2⟩ := hq u1 u2 hqq
      have hinv2 : ∀ (s1 t1 s2 t2 x1 x2 y1 y2 : Bool),
          xor (s1 && t2) (t1 && s2) = true →
          xor (t1 && x1) (s1 && y1) = xor (t1 && x2) (s1 && y2) →
          xor (t2 && x1) (s2 && y1) = xor (t2 && x2) (s2 && y2) →
          x1 = x2 ∧ y1 = y2 := by decide
      obtain ⟨ha, hb⟩ := hinv2 s1 t1 s2 t2 (a u1) (a u2) (b u1) (b u2) hindep ha1 ha2
      obtain ⟨hc, hd⟩ := hinv2 s1 t1 s2 t2 (c u1) (c u2) (d u1) (d u2) hindep hc1 hc2
      exact ⟨ha, hb, hc, hd⟩
    · -- Subcase 1.2: `(s1, t1)` and `(s2, t2)` are linearly dependent -> `g1` depends on at most ONE y-direction!
      -- Unwrap gate 2 (`g2 = L2 * R2`) and output decoders explicitly!
      cases tail1 with
      | @gate _ _ _ L2 R2 hL2 hR2 tail2 =>
        cases tail2 with
        | done dec =>
          obtain ⟨e2, bL2, hbL2, hL2eq⟩ := lastCoefficient hL2
          obtain ⟨f2g, bR2, hbR2, hR2eq⟩ := lastCoefficient hR2
          obtain ⟨A0, A1, A2, rfl⟩ := aff_ora2_decomp hbL2
          obtain ⟨B0, B1, B2, rfl⟩ := aff_ora2_decomp hbR2
          obtain ⟨o02, r0_1, hr0_1, ho0⟩ := lastCoefficient (dec _ (Or.inl rfl))
          obtain ⟨o01, b0, hb0, hr0⟩ := lastCoefficient hr0_1
          obtain ⟨o12, r1_1, hr1_1, ho1⟩ := lastCoefficient (dec _ (Or.inr rfl))
          obtain ⟨o11, b1, hb1, hr1⟩ := lastCoefficient hr1_1
          obtain ⟨h0, d00, d01, rfl⟩ := aff_ora2_decomp hb0
          obtain ⟨h1, d10, d11, rfl⟩ := aff_ora2_decomp hb1
          let g1 : Signal (U × Bool × Bool) := mul
            (fun q => xor (f1 q.1) (xor (s1 && q.2.1) (t1 && q.2.2)))
            (fun q => xor (f2 q.1) (xor (s2 && q.2.1) (t2 && q.2.2)))
          let g2 : Signal (U × Bool × Bool) := mul L2 R2
          -- Since `s1 t2 ⊕ t1 s2 = false`, `g1(u, y0, y1) = g1(u,0,0) ⊕ dx(u) y0 ⊕ dy(u) y1`
          -- where `(dx u, dy u)` depends ONLY on `p u` (a single bit!).
          -- Consequently `L2(u, y0, y1) = a0'(u) ⊕ u10(u) y0 ⊕ u01(u) y1` and
          -- `R2(u, y0, y1) = b0'(u) ⊕ v10(u) y0 ⊕ v01(u) y1` with `(u10, u01, v10, v01)` determined by `p u`!
          -- And `Q(g2)(u) = (u10 && v01) ⊕ (u01 && v10) = false` forces `(u10, v10)` and `(u01, v01)` to be
          -- linearly dependent over `𝔽₂`, so `(Δ10 g2(u), Δ01 g2(u))` is determined by a single bit `q u`!
          let dx : U → Bool := fun u => xor (g1 (u, true, false)) (g1 (u, false, false))
          let dy : U → Bool := fun u => xor (g1 (u, false, true)) (g1 (u, false, false))
          let p : U → Bool := fun u => if s1 || s2 then dx u else dy u
          let u10 : U → Bool := fun u => xor A1 (e2 && dx u)
          let u01 : U → Bool := fun u => xor A2 (e2 && dy u)
          let v10 : U → Bool := fun u => xor B1 (f2g && dx u)
          let v01 : U → Bool := fun u => xor B2 (f2g && dy u)
          let q : U → Bool := fun u =>
            if u10 u || v10 u then xor (g2 (u, true, false)) (g2 (u, false, false))
            else xor (g2 (u, false, true)) (g2 (u, false, false))
          refine ⟨p, q, fun u1 u2 hp hq => ?_⟩
          -- Extract the 4 evaluations at `(0,0), (1,0), (0,1), (1,1)` for BOTH `u1` and `u2`!
          have heval : ∀ u : U,
              a u = xor d00 (xor (o01 && xor (g1 (u, true, false)) (g1 (u, false, false)))
                                 (o02 && xor (g2 (u, true, false)) (g2 (u, false, false)))) ∧
              b u = xor d01 (xor (o01 && xor (g1 (u, false, true)) (g1 (u, false, false)))
                                 (o02 && xor (g2 (u, false, true)) (g2 (u, false, false)))) ∧
              c u = xor d10 (xor (o11 && xor (g1 (u, true, false)) (g1 (u, false, false)))
                                 (o12 && xor (g2 (u, true, false)) (g2 (u, false, false)))) ∧
              d u = xor d11 (xor (o11 && xor (g1 (u, false, true)) (g1 (u, false, false)))
                                 (o12 && xor (g2 (u, false, true)) (g2 (u, false, false)))) ∧
              xor (o01 && xor (xor (g1 (u, false, false)) (g1 (u, true, false)))
                              (xor (g1 (u, false, true)) (g1 (u, true, true))))
                  (o02 && xor (xor (g2 (u, false, false)) (g2 (u, true, false)))
                              (xor (g2 (u, false, true)) (g2 (u, true, true)))) = false ∧
              xor (o11 && xor (xor (g1 (u, false, false)) (g1 (u, true, false)))
                              (xor (g1 (u, false, true)) (g1 (u, true, true))))
                  (o12 && xor (xor (g2 (u, false, false)) (g2 (u, true, false)))
                              (xor (g2 (u, false, true)) (g2 (u, true, true)))) = false := by
            intro u
            have e0_00 := congrFun ho0 (u, false, false); rw [hr0] at e0_00
            have e0_10 := congrFun ho0 (u, true, false);  rw [hr0] at e0_10
            have e0_01 := congrFun ho0 (u, false, true);  rw [hr0] at e0_01
            have e0_11 := congrFun ho0 (u, true, true);   rw [hr0] at e0_11
            have e1_00 := congrFun ho1 (u, false, false); rw [hr1] at e1_00
            have e1_10 := congrFun ho1 (u, true, false);  rw [hr1] at e1_10
            have e1_01 := congrFun ho1 (u, false, true);  rw [hr1] at e1_01
            have e1_11 := congrFun ho1 (u, true, true);   rw [hr1] at e1_11
            simp only [plus, scale, Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor] at e0_00 e0_10 e0_01 e0_11 e1_00 e1_10 e1_01 e1_11
            change false = _ at e0_00; change a u = _ at e0_10; change b u = _ at e0_01; change xor (a u) (b u) = _ at e0_11
            change false = _ at e1_00; change c u = _ at e1_10; change d u = _ at e1_01; change xor (c u) (d u) = _ at e1_11
            have h0res := bool_eval4_core (a u) (b u) (h0 u) d00 d01 o01 o02
              (g1 (u, false, false)) (g1 (u, true, false)) (g1 (u, false, true)) (g1 (u, true, true))
              (g2 (u, false, false)) (g2 (u, true, false)) (g2 (u, false, true)) (g2 (u, true, true))
              (by simpa [g1, g2] using e0_00)
              (by simpa [g1, g2] using e0_10)
              (by simpa [g1, g2] using e0_01)
              (by simpa [g1, g2] using e0_11)
            have h1res := bool_eval4_core (c u) (d u) (h1 u) d10 d11 o11 o12
              (g1 (u, false, false)) (g1 (u, true, false)) (g1 (u, false, true)) (g1 (u, true, true))
              (g2 (u, false, false)) (g2 (u, true, false)) (g2 (u, false, true)) (g2 (u, true, true))
              (by simpa [g1, g2] using e1_00)
              (by simpa [g1, g2] using e1_10)
              (by simpa [g1, g2] using e1_01)
              (by simpa [g1, g2] using e1_11)
            exact ⟨h0res.1, h0res.2.1, h1res.1, h1res.2.1, h0res.2.2, h1res.2.2⟩
          obtain ⟨ha1, hb1, hc1, hd1, hq01, hq11⟩ := heval u1
          obtain ⟨ha2, hb2, hc2, hd2, hq02, hq12⟩ := heval u2
          have hdep : xor (s1 && t2) (t1 && s2) = false := by
            cases h : xor (s1 && t2) (t1 && s2)
            · rfl
            · exact absurd h hindep
          have hg1_lin : ∀ u : U,
              g1 (u, true, false) = xor (g1 (u, false, false)) (dx u) ∧
              g1 (u, false, true) = xor (g1 (u, false, false)) (dy u) ∧
              g1 (u, true, true) = xor (g1 (u, false, false)) (xor (dx u) (dy u)) ∧
              xor (xor (g1 (u, false, false)) (g1 (u, true, false)))
                  (xor (g1 (u, false, true)) (g1 (u, true, true))) = false := by
            intro u
            dsimp only [dx, dy, g1, mul]
            generalize f1 u = F1; generalize f2 u = F2
            revert hdep
            cases s1 <;> cases t1 <;> cases s2 <;> cases t2 <;> cases F1 <;> cases F2 <;> decide
          have hdxdy : dx u1 = dx u2 ∧ dy u1 = dy u2 := by
            have hp' : (if s1 || s2 then xor ((xor (f1 u1) s1) && (xor (f2 u1) s2)) (f1 u1 && f2 u1)
                        else xor ((xor (f1 u1) t1) && (xor (f2 u1) t2)) (f1 u1 && f2 u1)) =
                       (if s1 || s2 then xor ((xor (f1 u2) s1) && (xor (f2 u2) s2)) (f1 u2 && f2 u2)
                        else xor ((xor (f1 u2) t1) && (xor (f2 u2) t2)) (f1 u2 && f2 u2)) := by
              simpa [p, dx, dy, g1, mul] using hp
            simpa [dx, dy, g1, mul] using bool_dep_g1_eq s1 t1 s2 t2 (f1 u1) (f2 u1) (f1 u2) (f2 u2) hdep hp'
          obtain ⟨hdx, hdy⟩ := hdxdy
          rw [(hg1_lin u1).2.2.2, Bool.and_false, Bool.false_xor] at hq01 hq11
          rw [(hg1_lin u2).2.2.2, Bool.and_false, Bool.false_xor] at hq02 hq12
          rw [ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2]
          by_cases ho2 : o02 = false ∧ o12 = false
          · obtain ⟨ho02, ho12⟩ := ho2
            have h1x : xor (g1 (u1, true, false)) (g1 (u1, false, false)) =
                xor (g1 (u2, true, false)) (g1 (u2, false, false)) := hdx
            have h1y : xor (g1 (u1, false, true)) (g1 (u1, false, false)) =
                xor (g1 (u2, false, true)) (g1 (u2, false, false)) := hdy
            exact ⟨by rw [ho02, Bool.false_and, Bool.false_and, h1x],
                   by rw [ho02, Bool.false_and, Bool.false_and, h1y],
                   by rw [ho12, Bool.false_and, Bool.false_and, h1x],
                   by rw [ho12, Bool.false_and, Bool.false_and, h1y]⟩
          · have hQg2_1 : xor (xor (g2 (u1, false, false)) (g2 (u1, true, false)))
                (xor (g2 (u1, false, true)) (g2 (u1, true, true))) = false := by
              cases h0 : o02
              · cases h1 : o12
                · exact absurd ⟨h0, h1⟩ ho2
                · rw [h1, Bool.true_and] at hq11; exact hq11
              · rw [h0, Bool.true_and] at hq01; exact hq01
            have hQg2_2 : xor (xor (g2 (u2, false, false)) (g2 (u2, true, false)))
                (xor (g2 (u2, false, true)) (g2 (u2, true, true))) = false := by
              cases h0 : o02
              · cases h1 : o12
                · exact absurd ⟨h0, h1⟩ ho2
                · rw [h1, Bool.true_and] at hq12; exact hq12
              · rw [h0, Bool.true_and] at hq02; exact hq02
            let a0' : U → Bool := fun u => xor (A0 u) (e2 && g1 (u, false, false))
            let b0' : U → Bool := fun u => xor (B0 u) (f2g && g1 (u, false, false))
            have hlin1 : ∀ xA xG xD A1 e2 : Bool,
                xor (xor xA A1) (e2 && xor xG xD) = xor (xor xA (e2 && xG)) (xor A1 (e2 && xD)) := by decide
            have hlin2 : ∀ xA xG xDx xDy A1 A2 e2 : Bool,
                xor (xor xA (xor A1 A2)) (e2 && xor xG (xor xDx xDy)) =
                xor (xor xA (e2 && xG)) (xor (xor A1 (e2 && xDx)) (xor A2 (e2 && xDy))) := by decide
            have hg2_form : ∀ u : U,
                g2 (u, false, false) = (a0' u && b0' u) ∧
                g2 (u, true, false) = (xor (a0' u) (u10 u) && xor (b0' u) (v10 u)) ∧
                g2 (u, false, true) = (xor (a0' u) (u01 u) && xor (b0' u) (v01 u)) ∧
                g2 (u, true, true) = (xor (a0' u) (xor (u10 u) (u01 u)) && xor (b0' u) (xor (v10 u) (v01 u))) := by
              intro u
              obtain ⟨h10, h01, h11, _⟩ := hg1_lin u
              have evalG2 : ∀ y0 y1,
                  g2 (u, y0, y1) =
                    ((xor (xor (A0 u) (xor (A1 && y0) (A2 && y1))) (e2 && g1 (u, y0, y1))) &&
                     (xor (xor (B0 u) (xor (B1 && y0) (B2 && y1))) (f2g && g1 (u, y0, y1)))) := fun y0 y1 => by
                dsimp only [g2, mul]; rw [hL2eq, hR2eq]; rfl
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [evalG2]; simp only [a0', b0', Bool.and_false, Bool.xor_false]
              · rw [evalG2, h10]; simp only [a0', b0', u10, v10, Bool.and_true, Bool.and_false, Bool.xor_false, hlin1]
              · rw [evalG2, h01]; simp only [a0', b0', u01, v01, Bool.and_true, Bool.and_false, Bool.false_xor, hlin1]
              · rw [evalG2, h11]; simp only [a0', b0', u10, u01, v10, v01, Bool.and_true, hlin2]
            have hu10 : u10 u1 = u10 u2 := by simp [u10, hdx]
            have hu01 : u01 u1 = u01 u2 := by simp [u01, hdy]
            have hv10 : v10 u1 = v10 u2 := by simp [v10, hdx]
            have hv01 : v01 u1 = v01 u2 := by simp [v01, hdy]
            obtain ⟨f00_1, f10_1, f01_1, f11_1⟩ := hg2_form u1
            obtain ⟨f00_2, f10_2, f01_2, f11_2⟩ := hg2_form u2
            rw [f00_1, f10_1, f01_1, f11_1] at hQg2_1
            rw [f00_2, f10_2, f01_2, f11_2, ← hu10, ← hu01, ← hv10, ← hv01] at hQg2_2
            have hq' : (if u10 u1 || v10 u1 then xor (xor (a0' u1) (u10 u1) && xor (b0' u1) (v10 u1)) (a0' u1 && b0' u1)
                        else xor (xor (a0' u1) (u01 u1) && xor (b0' u1) (v01 u1)) (a0' u1 && b0' u1)) =
                       (if u10 u1 || v10 u1 then xor (xor (a0' u2) (u10 u1) && xor (b0' u2) (v10 u1)) (a0' u2 && b0' u2)
                        else xor (xor (a0' u2) (u01 u1) && xor (b0' u2) (v01 u1)) (a0' u2 && b0' u2)) := by
              dsimp only [q] at hq
              rw [f00_1, f10_1, f01_1, f00_2, f10_2, f01_2, ← hu10, ← hu01, ← hv10, ← hv01] at hq
              exact hq
            obtain ⟨hdw10, hdw01⟩ := bool_det_g2_eq (u10 u1) (u01 u1) (v10 u1) (v01 u1)
              (a0' u1) (b0' u1) (a0' u2) (b0' u2) hQg2_1 hQg2_2 hq'
            have hdw10' : xor (g2 (u1, true, false)) (g2 (u1, false, false)) =
                xor (g2 (u2, true, false)) (g2 (u2, false, false)) := by
              rw [f00_1, f10_1, f00_2, f10_2, ← hu10, ← hv10]; exact hdw10
            have hdw01' : xor (g2 (u1, false, true)) (g2 (u1, false, false)) =
                xor (g2 (u2, false, true)) (g2 (u2, false, false)) := by
              rw [f00_1, f01_1, f00_2, f01_2, ← hu01, ← hv01]; exact hdw01
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [show xor (g1 (u1, true, false)) (g1 (u1, false, false)) = dx u1 from rfl,
                  show xor (g1 (u2, true, false)) (g1 (u2, false, false)) = dx u2 from rfl, hdx, hdw10']
            · rw [show xor (g1 (u1, false, true)) (g1 (u1, false, false)) = dy u1 from rfl,
                  show xor (g1 (u2, false, true)) (g1 (u2, false, false)) = dy u2 from rfl, hdy, hdw01']
            · rw [show xor (g1 (u1, true, false)) (g1 (u1, false, false)) = dx u1 from rfl,
                  show xor (g1 (u2, true, false)) (g1 (u2, false, false)) = dx u2 from rfl, hdx, hdw10']
            · rw [show xor (g1 (u1, false, true)) (g1 (u1, false, false)) = dy u1 from rfl,
                  show xor (g1 (u2, false, true)) (g1 (u2, false, false)) = dy u2 from rfl, hdy, hdw01']

/-- Pigeonhole on `5` items into `Bool × Bool` (`4` values): two distinct indices collide! -/
private theorem pigeonhole_5_4 (f : Fin 5 → Bool × Bool) :
    ∃ i j : Fin 5, i ≠ j ∧ f i = f j := by
  have h : ∀ (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : Bool),
      (a0, b0) = (a1, b1) ∨ (a0, b0) = (a2, b2) ∨ (a0, b0) = (a3, b3) ∨ (a0, b0) = (a4, b4) ∨
      (a1, b1) = (a2, b2) ∨ (a1, b1) = (a3, b3) ∨ (a1, b1) = (a4, b4) ∨
      (a2, b2) = (a3, b3) ∨ (a2, b2) = (a4, b4) ∨ (a3, b3) = (a4, b4) := by decide
  rcases h (f 0).1 (f 0).2 (f 1).1 (f 1).2 (f 2).1 (f 2).2 (f 3).1 (f 3).2 (f 4).1 (f 4).2 with
    h01 | h02 | h03 | h04 | h12 | h13 | h14 | h23 | h24 | h34
  · exact ⟨0, 1, by decide, h01⟩
  · exact ⟨0, 2, by decide, h02⟩
  · exact ⟨0, 3, by decide, h03⟩
  · exact ⟨0, 4, by decide, h04⟩
  · exact ⟨1, 2, by decide, h12⟩
  · exact ⟨1, 3, by decide, h13⟩
  · exact ⟨1, 4, by decide, h14⟩
  · exact ⟨2, 3, by decide, h23⟩
  · exact ⟨2, 4, by decide, h24⟩
  · exact ⟨3, 4, by decide, h34⟩

/-- Helper: Pad a `Program k` to `Program (k + 1)` by inserting a dummy `false * false` gate. -/
private theorem program_pad_one {X : Type} {k : Nat} {B T : Family X}
    (p : Program k B T) : Program (k + 1) B T :=
  .gate (.konst false) (.konst false)
    (decode (programPull p id (C := addWire B (mul (fun _ => false) (fun _ => false)))
      (fun g hg => .base g (Or.inl hg)))
      (fun f hf => .base f ⟨f, hf, rfl⟩))

/-- Helper: Pad a `Program k` to `Program m` whenever `k ≤ m`. -/
private theorem program_pad {X : Type} {k m : Nat} {B T : Family X}
    (h : k ≤ m) (p : Program k B T) : Program m B T := by
  obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
  clear h
  induction d with
  | zero => exact p
  | succ d ih => exact program_pad_one ih

/-- Helper: Any `Program 2` over `ora2Inputs U` computing `M(u) y` fails whenever `M(u)` takes
    at least `5` distinct values in `M₂(𝔽₂)`. -/
theorem two_gate_oracle_no_5_values {U : Type} {a b c d : U → Bool}
    (prog : Program 2 (ora2Inputs U) (fun f =>
      f = (fun q => xor (a q.1 && q.2.1) (b q.1 && q.2.2)) ∨
      f = (fun q => xor (c q.1 && q.2.1) (d q.1 && q.2.2))))
    (pts : Fin 5 → U)
    (hdist : ∀ i j : Fin 5, i ≠ j →
      (a (pts i), b (pts i), c (pts i), d (pts i)) ≠ (a (pts j), b (pts j), c (pts j), d (pts j))) :
    False := by
  obtain ⟨p, q, hpq⟩ := two_gate_oracle_range_le_4 prog
  obtain ⟨i, j, hne, heq⟩ := pigeonhole_5_4 (fun idx => (p (pts idx), q (pts idx)))
  have hp : p (pts i) = p (pts j) := congrArg Prod.fst heq
  have hq : q (pts i) = q (pts j) := congrArg Prod.snd heq
  obtain ⟨ha, hb, hc, hd⟩ := hpq (pts i) (pts j) hp hq
  exact hdist i j hne (by rw [ha, hb, hc, hd])

/-! ### 3. Universal `3`-Gate Lower Bound for EVERY Subspace `L` with `0 ∈ L` -/

/-- Even with an arbitrary Boolean oracle of `A` and `Δ = 0`, `A y` requires at least `3` AND gates! -/
theorem oracleA_block_lower_3 {L : M → Prop} (hL0 : L ⟨false, false, false, false⟩)
    {k : Nat} (p : Program k (oracleABlockInputs L) (oracleABlockOutputs L)) :
    3 ≤ k := by
  by_cases hge : 3 ≤ k
  · exact hge
  · exfalso
    let p2 : Program 2 (oracleABlockInputs L) (oracleABlockOutputs L) := program_pad (by omega : k ≤ 2) p
    let emb : M × Bool × Bool → OracleABlockDom L := fun ⟨A, y0, y1⟩ =>
      ⟨A, ⟨false, false, false, false⟩, hL0, y0, y1⟩
    have hp2 : Program 2 (ora2Inputs M) (fun f =>
        f = (fun q => xor (q.1.a && q.2.1) (q.1.b && q.2.2)) ∨
        f = (fun q => xor (q.1.c && q.2.1) (q.1.d && q.2.2))) := by
      have hpull := programPull p2 emb (C := ora2Inputs M) (by
        rintro f (⟨φ, rfl⟩ | hΔ | rfl | rfl)
        · exact .base _ (Or.inl ⟨φ, rfl⟩)
        · rcases hΔ with rfl | rfl | rfl | rfl <;> exact .konst false
        · exact .base _ (Or.inr (Or.inl rfl))
        · exact .base _ (Or.inr (Or.inr rfl)))
      refine decode hpull ?_
      rintro f (rfl | rfl)
      · exact .base _ ⟨_, Or.inl rfl, funext fun ⟨A, y0, y1⟩ => by simp [pull, emb, addM]⟩
      · exact .base _ ⟨_, Or.inr rfl, funext fun ⟨A, y0, y1⟩ => by simp [pull, emb, addM]⟩
    let pts : Fin 5 → M := fun i => match i.val with
      | 0 => ⟨false, false, false, false⟩
      | 1 => ⟨true,  false, false, false⟩
      | 2 => ⟨false, true,  false, false⟩
      | 3 => ⟨false, false, true,  false⟩
      | _ => ⟨false, false, false, true⟩
    exact two_gate_oracle_no_5_values hp2 pts (by decide)

/-! ### 4. Pure-Algebra Engine 2: Universal Nonlinear-Feedback Collapse (`two_gate_single_bit_factorization`) -/

/-- Inputs `K ∪ {y}` on `U × Bool`. -/
def kBitInputs {U : Type} (K : Family U) : Family (U × Bool) := fun f =>
  (∃ g, K g ∧ f = fun q => g q.1) ∨ f = (fun q => q.2)

private theorem aff_kBit_decomp {U : Type} {K : Family U} {f : Signal (U × Bool)}
    (hf : Aff (kBitInputs K) f) :
    ∃ (h : Signal U) (c : Bool), Aff K h ∧ f = fun q => xor (h q.1) (c && q.2) := by
  induction hf with
  | konst b => exact ⟨fun _ => b, false, .konst b, funext fun _ => by simp⟩
  | base g hg =>
    rcases hg with ⟨g0, hg0, rfl⟩ | rfl
    · exact ⟨g0, false, .base g0 hg0, funext fun _ => by simp⟩
    · exact ⟨fun _ => false, true, .konst false, funext fun _ => by simp⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨h1, c1, hh1, rfl⟩ := ih1
    obtain ⟨h2, c2, hh2, rfl⟩ := ih2
    refine ⟨plus h1 h2, xor c1 c2, .add hh1 hh2, funext fun ⟨u, y⟩ => ?_⟩
    simp only [plus]; cases h1 u <;> cases h2 u <;> cases c1 <;> cases c2 <;> cases y <;> rfl

/-- **Pure-Algebra Engine 2 — Universal Nonlinear-Feedback Collapse (`two_gate_single_bit_factorization`):**
    Any `2`-gate unrestricted Boolean circuit (with arbitrary nonlinear feedback `g₂ → g₃`!)
    over `K ∪ {y}` computing `(r₀(u) ⊕ φ₀(u) y, r₁(u) ⊕ φ₁(u) y)` where `(φ₀, φ₁) : U → Bool × Bool`
    is surjective forces BOTH outputs (in an invertible `GL₂(𝔽₂)` basis `[[u2,v2],[u3,v3]]`)
    to factor bilinearly at `y = 0` modulo `Aff K`!
    The nonlinear feedback `g₂ → g₃` collapses identically via `x(x ⊕ 1) = 0` over `𝔽₂`. -/
theorem two_gate_single_bit_factorization {U : Type} {K : Family U}
    {r0 r1 φ0 φ1 : Signal U}
    (hsurj : ∀ b0 b1 : Bool, ∃ u : U, φ0 u = b0 ∧ φ1 u = b1)
    (prog : Program 2 (kBitInputs K) (fun f =>
      f = (fun q => xor (r0 q.1) (φ0 q.1 && q.2)) ∨
      f = (fun q => xor (r1 q.1) (φ1 q.1 && q.2)))) :
    ∃ (u2 v2 u3 v3 γ2 γ3 : Bool) (p q B2 B3 : Signal U),
      xor (u2 && v3) (v2 && u3) = true ∧
      Aff K p ∧ Aff K q ∧ Aff K B2 ∧ Aff K B3 ∧
      (∀ u : U, xor (xor (u2 && r0 u) (v2 && r1 u)) (B2 u) =
        (p u && xor (xor (u2 && φ0 u) (v2 && φ1 u)) γ2)) ∧
      (∀ u : U, xor (xor (u3 && r0 u) (v3 && r1 u)) (B3 u) =
        (q u && xor (xor (u3 && φ0 u) (v3 && φ1 u)) γ3)) := by
  cases prog with
  | @gate _ _ _ L2 R2 hL2 hR2 tail1 =>
    cases tail1 with
    | @gate _ _ _ L3 R3 hL3 hR3 tail2 =>
      cases tail2 with
      | done dec =>
        obtain ⟨p2, s2, hp2, rfl⟩ := aff_kBit_decomp hL2
        obtain ⟨q2, t2, hq2, rfl⟩ := aff_kBit_decomp hR2
        obtain ⟨e3, bL3, hbL3, hL3eq⟩ := lastCoefficient hL3
        obtain ⟨f3, bR3, hbR3, hR3eq⟩ := lastCoefficient hR3
        obtain ⟨p3, s3, hp3, rfl⟩ := aff_kBit_decomp hbL3
        obtain ⟨q3, t3, hq3, rfl⟩ := aff_kBit_decomp hbR3
        obtain ⟨s03, rem0, hrem0, ho0⟩ := lastCoefficient (dec _ (Or.inl rfl))
        obtain ⟨s02, base0, hbase0, hrem0eq⟩ := lastCoefficient hrem0
        obtain ⟨s13, rem1, hrem1, ho1⟩ := lastCoefficient (dec _ (Or.inr rfl))
        obtain ⟨s12, base1, hbase1, hrem1eq⟩ := lastCoefficient hrem1
        obtain ⟨h0, c0, hh0, rfl⟩ := aff_kBit_decomp hbase0
        obtain ⟨h1, c1, hh1, rfl⟩ := aff_kBit_decomp hbase1
        let g2 : Signal (U × Bool) := mul (fun q => xor (p2 q.1) (s2 && q.2)) (fun q => xor (q2 q.1) (t2 && q.2))
        let g3 : Signal (U × Bool) := mul L3 R3
        -- Evaluate outputs at `y = false` and `y = true`
        have ho0_0 : ∀ u, r0 u = xor (h0 u) (xor (s02 && g2 (u, false)) (s03 && g3 (u, false))) := fun u => by
          have h := congrFun ho0 (u, false); rw [hrem0eq] at h
          simpa [g2, g3, plus, scale, Bool.xor_assoc] using h
        have ho0_1 : ∀ u, φ0 u = xor c0 (xor (s02 && xor (g2 (u, true)) (g2 (u, false)))
            (s03 && xor (g3 (u, true)) (g3 (u, false)))) := fun u => by
          have hf := ho0_0 u
          have ht := congrFun ho0 (u, true); rw [hrem0eq] at ht
          simp only [plus, scale, Bool.and_true] at ht
          change xor (r0 u) (φ0 u) = xor (xor (xor (h0 u) c0) (s02 && g2 (u, true))) (s03 && g3 (u, true)) at ht
          rw [hf] at ht
          generalize h0 u = H at ht; generalize φ0 u = P at ht
          generalize g2 (u, false) = A0 at ht ⊢; generalize g2 (u, true) = A1 at ht ⊢
          generalize g3 (u, false) = B0 at ht ⊢; generalize g3 (u, true) = B1 at ht ⊢
          revert ht
          cases H <;> cases P <;> cases c0 <;> cases s02 <;> cases s03 <;>
          cases A0 <;> cases A1 <;> cases B0 <;> cases B1 <;> decide
        have ho1_0 : ∀ u, r1 u = xor (h1 u) (xor (s12 && g2 (u, false)) (s13 && g3 (u, false))) := fun u => by
          have h := congrFun ho1 (u, false); rw [hrem1eq] at h
          simpa [g2, g3, plus, scale, Bool.xor_assoc] using h
        have ho1_1 : ∀ u, φ1 u = xor c1 (xor (s12 && xor (g2 (u, true)) (g2 (u, false)))
            (s13 && xor (g3 (u, true)) (g3 (u, false)))) := fun u => by
          have hf := ho1_0 u
          have ht := congrFun ho1 (u, true); rw [hrem1eq] at ht
          simp only [plus, scale, Bool.and_true] at ht
          change xor (r1 u) (φ1 u) = xor (xor (xor (h1 u) c1) (s12 && g2 (u, true))) (s13 && g3 (u, true)) at ht
          rw [hf] at ht
          generalize h1 u = H at ht; generalize φ1 u = P at ht
          generalize g2 (u, false) = A0 at ht ⊢; generalize g2 (u, true) = A1 at ht ⊢
          generalize g3 (u, false) = B0 at ht ⊢; generalize g3 (u, true) = B1 at ht ⊢
          revert ht
          cases H <;> cases P <;> cases c1 <;> cases s12 <;> cases s13 <;>
          cases A0 <;> cases A1 <;> cases B0 <;> cases B1 <;> decide
        -- Step 1: Decoder matrix `S = [[s02, s03], [s12, s13]]` MUST be invertible over `𝔽₂`!
        have hdetS : xor (s02 && s13) (s03 && s12) = true := by
          cases hsing : xor (s02 && s13) (s03 && s12)
          · exfalso
            have hker : ∃ a b : Bool, (a = true ∨ b = true) ∧
                xor (a && s02) (b && s12) = false ∧ xor (a && s03) (b && s13) = false := by
              revert hsing; cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;> decide
            obtain ⟨a, b, hab, hk2, hk3⟩ := hker
            have hconst : ∀ u, xor (a && φ0 u) (b && φ1 u) = xor (a && c0) (b && c1) := fun u => by
              rw [ho0_1 u, ho1_1 u]
              generalize xor (g2 (u, true)) (g2 (u, false)) = D2
              generalize xor (g3 (u, true)) (g3 (u, false)) = D3
              revert hk2 hk3
              cases a <;> cases b <;> cases c0 <;> cases c1 <;>
              cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;> cases D2 <;> cases D3 <;> decide
            have hneq : ∃ b0 b1 : Bool, xor (a && b0) (b && b1) ≠ xor (a && c0) (b && c1) := by
              revert hab; cases a <;> cases b <;> cases c0 <;> cases c1 <;> decide
            obtain ⟨b0, b1, hne⟩ := hneq
            obtain ⟨u, hu0, hu1⟩ := hsurj b0 b1
            exact hne (by rw [← hu0, ← hu1]; exact hconst u)
          · rfl
        -- Inverse of `S` over `𝔽₂` is its adjugate `[[s13, s03], [s12, s02]]`!
        let u2 := s13; let v2 := s03; let u3 := s12; let v3 := s02
        let γ2 := xor (u2 && c0) (v2 && c1)
        let γ3 := xor (u3 && c0) (v3 && c1)
        let B2 : Signal U := fun u => xor (u2 && h0 u) (v2 && h1 u)
        let B3 : Signal U := fun u => xor (u3 && h0 u) (v3 && h1 u)
        have hB2 : Aff K B2 := aff_lin2' u2 v2 hh0 hh1
        have hB3 : Aff K B3 := aff_lin2' u3 v3 hh0 hh1
        let Φ2 : Signal U := fun u => xor (xor (u2 && φ0 u) (v2 && φ1 u)) γ2
        let Φ3 : Signal U := fun u => xor (xor (u3 && φ0 u) (v3 && φ1 u)) γ3
        have hdetU : xor (u2 && v3) (v2 && u3) = true := by
          dsimp only [u2, v2, u3, v3]; revert hdetS
          cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;> decide
        have hΦsurj : ∀ b2 b3 : Bool, ∃ u : U, Φ2 u = b2 ∧ Φ3 u = b3 := fun b2 b3 => by
          have hinv : ∃ b0 b1 : Bool,
              xor (xor (u2 && b0) (v2 && b1)) γ2 = b2 ∧
              xor (xor (u3 && b0) (v3 && b1)) γ3 = b3 := by
            revert hdetU
            cases u2 <;> cases v2 <;> cases u3 <;> cases v3 <;>
            cases γ2 <;> cases γ3 <;> cases b2 <;> cases b3 <;> decide
          obtain ⟨b0, b1, hb0, hb1⟩ := hinv
          obtain ⟨u, hu0, hu1⟩ := hsurj b0 b1
          exact ⟨u, by dsimp only [Φ2]; rw [hu0, hu1]; exact hb0, by dsimp only [Φ3]; rw [hu0, hu1]; exact hb1⟩
        have hg2_0 : ∀ u, g2 (u, false) = xor (xor (u2 && r0 u) (v2 && r1 u)) (B2 u) := fun u => by
          rw [ho0_0 u, ho1_0 u]; dsimp only [u2, v2, B2]
          generalize h0 u = H0; generalize h1 u = H1; generalize g2 (u, false) = G2; generalize g3 (u, false) = G3
          revert hdetS
          cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;> cases H0 <;> cases H1 <;> cases G2 <;> cases G3 <;> decide
        have hg3_0 : ∀ u, g3 (u, false) = xor (xor (u3 && r0 u) (v3 && r1 u)) (B3 u) := fun u => by
          rw [ho0_0 u, ho1_0 u]; dsimp only [u3, v3, B3]
          generalize h0 u = H0; generalize h1 u = H1; generalize g2 (u, false) = G2; generalize g3 (u, false) = G3
          revert hdetS
          cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;> cases H0 <;> cases H1 <;> cases G2 <;> cases G3 <;> decide
        have hdg2 : ∀ u, xor (g2 (u, true)) (g2 (u, false)) = Φ2 u := fun u => by
          dsimp only [Φ2, u2, v2, γ2]
          rw [ho0_1 u, ho1_1 u]
          generalize xor (g2 (u, true)) (g2 (u, false)) = D2
          generalize xor (g3 (u, true)) (g3 (u, false)) = D3
          revert hdetS
          cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;> cases c0 <;> cases c1 <;> cases D2 <;> cases D3 <;> decide
        have hdg3 : ∀ u, xor (g3 (u, true)) (g3 (u, false)) = Φ3 u := fun u => by
          dsimp only [Φ3, u3, v3, γ3]
          rw [ho0_1 u, ho1_1 u]
          generalize xor (g2 (u, true)) (g2 (u, false)) = D2
          generalize xor (g3 (u, true)) (g3 (u, false)) = D3
          revert hdetS
          cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;> cases c0 <;> cases c1 <;> cases D2 <;> cases D3 <;> decide
        -- Step 2: Factor `g2(u, false) = (p u && Φ2 u)` with `p ∈ Aff K`!
        have hp_ex : ∃ p : Signal U, Aff K p ∧ ∀ u, g2 (u, false) = (p u && Φ2 u) := by
          cases s2 <;> cases t2
          · -- `(false, false)`: `Φ2 = false` everywhere, contradicting `hΦsurj`!
            obtain ⟨u, hu, _⟩ := hΦsurj true false
            have h := hdg2 u; simp [g2, mul] at h; rw [hu] at h; cases h
          · -- `(false, true)`: `Δ_y g2 = p2`, so `g2(0) = p2 && q2 = q2 && Φ2`!
            refine ⟨q2, hq2, fun u => ?_⟩
            have h := hdg2 u; simp only [g2, mul, Bool.false_and, Bool.true_and, Bool.xor_false] at h ⊢
            generalize p2 u = P at h ⊢; generalize q2 u = Q at h ⊢; generalize Φ2 u = F at h ⊢
            revert h; cases P <;> cases Q <;> cases F <;> decide
          · -- `(true, false)`: `Δ_y g2 = q2`, so `g2(0) = p2 && Φ2`!
            refine ⟨p2, hp2, fun u => ?_⟩
            have h := hdg2 u; simp only [g2, mul, Bool.false_and, Bool.true_and, Bool.xor_false] at h ⊢
            generalize p2 u = P at h ⊢; generalize q2 u = Q at h ⊢; generalize Φ2 u = F at h ⊢
            revert h; cases P <;> cases Q <;> cases F <;> decide
          · -- `(true, true)`: `Δ_y g2 = p2 ⊕ q2 ⊕ true`, so `g2(0) = p2 && Φ2`!
            refine ⟨p2, hp2, fun u => ?_⟩
            have h := hdg2 u; simp only [g2, mul, Bool.true_and, Bool.xor_false] at h ⊢
            generalize p2 u = P at h ⊢; generalize q2 u = Q at h ⊢; generalize Φ2 u = F at h ⊢
            revert h; cases P <;> cases Q <;> cases F <;> decide
        -- Step 3: Factor `g3(u, false) = (q u && Φ3 u)` with `q ∈ Aff K` (nonlinear feedback collapses via `x(x⊕1)=0`!)
        have hg3_eval : ∀ u,
            g3 (u, false) = (xor (p3 u) (e3 && g2 (u, false)) && xor (q3 u) (f3 && g2 (u, false))) ∧
            g3 (u, true) = (xor (xor (p3 u) s3) (e3 && xor (g2 (u, false)) (Φ2 u)) &&
                            xor (xor (q3 u) t3) (f3 && xor (g2 (u, false)) (Φ2 u))) := fun u => by
          have hg2t : g2 (u, true) = xor (g2 (u, false)) (Φ2 u) := by
            have h := hdg2 u; generalize g2 (u, true) = A at h ⊢; generalize g2 (u, false) = B at h ⊢; generalize Φ2 u = C at h ⊢
            revert h; cases A <;> cases B <;> cases C <;> decide
          constructor
          · dsimp only [g3, mul]; rw [hL3eq, hR3eq]; simp [g2, plus, scale]
          · dsimp only [g3, mul]; rw [hL3eq, hR3eq]; simp [g2, plus, scale, hg2t]
        have hq_ex : ∃ q : Signal U, Aff K q ∧ ∀ u, g3 (u, false) = (q u && Φ3 u) := by
          cases e3 <;> cases f3
          · -- `(false, false)`: depth-1, identical to `g2`!
            cases s3 <;> cases t3
            · obtain ⟨u, _, hu⟩ := hΦsurj false true
              have h := hdg3 u; obtain ⟨h0', h1'⟩ := hg3_eval u; rw [h0', h1'] at h; simp at h; rw [hu] at h; cases h
            · refine ⟨q3, hq3, fun u => ?_⟩
              have h := hdg3 u; obtain ⟨h0', h1'⟩ := hg3_eval u; rw [h0', h1'] at h; rw [h0']
              simp only [Bool.false_and, Bool.xor_false] at h ⊢
              generalize p3 u = P at h ⊢; generalize q3 u = Q at h ⊢; generalize Φ3 u = F at h ⊢
              revert h; cases P <;> cases Q <;> cases F <;> decide
            · refine ⟨p3, hp3, fun u => ?_⟩
              have h := hdg3 u; obtain ⟨h0', h1'⟩ := hg3_eval u; rw [h0', h1'] at h; rw [h0']
              simp only [Bool.false_and, Bool.xor_false] at h ⊢
              generalize p3 u = P at h ⊢; generalize q3 u = Q at h ⊢; generalize Φ3 u = F at h ⊢
              revert h; cases P <;> cases Q <;> cases F <;> decide
            · refine ⟨p3, hp3, fun u => ?_⟩
              have h := hdg3 u; obtain ⟨h0', h1'⟩ := hg3_eval u; rw [h0', h1'] at h; rw [h0']
              simp only [Bool.false_and, Bool.xor_false] at h ⊢
              generalize p3 u = P at h ⊢; generalize q3 u = Q at h ⊢; generalize Φ3 u = F at h ⊢
              revert h; cases P <;> cases Q <;> cases F <;> decide
          · -- `(false, true)`: feedback on R3 only!
            cases s3
            · -- `s3 = false`: `Δ_y g3 = p3 && (t3 ⊕ Φ2)` -> pick `Φ2 = t3, Φ3 = true`!
              exfalso
              obtain ⟨u, h2u, h3u⟩ := hΦsurj t3 true
              have h := hdg3 u; obtain ⟨h0', h1'⟩ := hg3_eval u; rw [h0', h1', h2u, h3u] at h
              generalize p3 u = P at h; generalize q3 u = Q at h; generalize g2 (u, false) = G at h
              revert h; cases t3 <;> cases P <;> cases Q <;> cases G <;> decide
            · -- `s3 = true`: `g3(0) = p3 && Φ3` identically via `p3 && (p3 ⊕ 1) = 0`!
              refine ⟨p3, hp3, fun u => ?_⟩
              have h := hdg3 u; obtain ⟨h0', h1'⟩ := hg3_eval u; rw [h0', h1'] at h; rw [h0']
              generalize p3 u = P at h ⊢; generalize q3 u = Q at h ⊢
              generalize g2 (u, false) = G at h ⊢; generalize Φ2 u = F2 at h ⊢; generalize Φ3 u = F3 at h ⊢
              revert h; cases t3 <;> cases P <;> cases Q <;> cases G <;> cases F2 <;> cases F3 <;> decide
          · -- `(true, false)`: feedback on L3 only!
            cases t3
            · -- `t3 = false`: `Δ_y g3 = (s3 ⊕ Φ2) && q3` -> pick `Φ2 = s3, Φ3 = true`!
              exfalso
              obtain ⟨u, h2u, h3u⟩ := hΦsurj s3 true
              have h := hdg3 u; obtain ⟨h0', h1'⟩ := hg3_eval u; rw [h0', h1', h2u, h3u] at h
              generalize p3 u = P at h; generalize q3 u = Q at h; generalize g2 (u, false) = G at h
              revert h; cases s3 <;> cases P <;> cases Q <;> cases G <;> decide
            · -- `t3 = true`: `g3(0) = q3 && Φ3` identically via `q3 && (q3 ⊕ 1) = 0`!
              refine ⟨q3, hq3, fun u => ?_⟩
              have h := hdg3 u; obtain ⟨h0', h1'⟩ := hg3_eval u; rw [h0', h1'] at h; rw [h0']
              generalize p3 u = P at h ⊢; generalize q3 u = Q at h ⊢
              generalize g2 (u, false) = G at h ⊢; generalize Φ2 u = F2 at h ⊢; generalize Φ3 u = F3 at h ⊢
              revert h; cases s3 <;> cases P <;> cases Q <;> cases G <;> cases F2 <;> cases F3 <;> decide
          · -- `(true, true)`: feedback on BOTH L3 and R3!
            cases s3 <;> cases t3
            · -- `s3 = t3 = false`: pick `Φ2 = false, Φ3 = true`!
              exfalso
              obtain ⟨u, h2u, h3u⟩ := hΦsurj false true
              have h := hdg3 u; obtain ⟨h0', h1'⟩ := hg3_eval u; rw [h0', h1', h2u, h3u] at h
              generalize p3 u = P at h; generalize q3 u = Q at h; generalize g2 (u, false) = G at h
              revert h; cases P <;> cases Q <;> cases G <;> decide
            · -- `s3 = false, t3 = true`: `g3(0) = (p3 ⊕ q3 ⊕ true) && Φ3`!
              refine ⟨plus (plus p3 q3) (fun _ => true), .add (.add hp3 hq3) (.konst true), fun u => ?_⟩
              have h := hdg3 u; obtain ⟨h0', h1'⟩ := hg3_eval u; rw [h0', h1'] at h; rw [h0']
              simp only [plus]
              generalize p3 u = P at h ⊢; generalize q3 u = Q at h ⊢
              generalize g2 (u, false) = G at h ⊢; generalize Φ2 u = F2 at h ⊢; generalize Φ3 u = F3 at h ⊢
              revert h; cases P <;> cases Q <;> cases G <;> cases F2 <;> cases F3 <;> decide
            · -- `s3 = true, t3 = false`: `g3(0) = (p3 ⊕ q3 ⊕ true) && Φ3`!
              refine ⟨plus (plus p3 q3) (fun _ => true), .add (.add hp3 hq3) (.konst true), fun u => ?_⟩
              have h := hdg3 u; obtain ⟨h0', h1'⟩ := hg3_eval u; rw [h0', h1'] at h; rw [h0']
              simp only [plus]
              generalize p3 u = P at h ⊢; generalize q3 u = Q at h ⊢
              generalize g2 (u, false) = G at h ⊢; generalize Φ2 u = F2 at h ⊢; generalize Φ3 u = F3 at h ⊢
              revert h; cases P <;> cases Q <;> cases G <;> cases F2 <;> cases F3 <;> decide
            · -- `s3 = t3 = true`: pick `Φ2 = true, Φ3 = true`!
              exfalso
              obtain ⟨u, h2u, h3u⟩ := hΦsurj true true
              have h := hdg3 u; obtain ⟨h0', h1'⟩ := hg3_eval u; rw [h0', h1', h2u, h3u] at h
              generalize p3 u = P at h; generalize q3 u = Q at h; generalize g2 (u, false) = G at h
              revert h; cases P <;> cases Q <;> cases G <;> decide
        obtain ⟨p, hpK, hp_eq⟩ := hp_ex
        obtain ⟨q, hqK, hq_eq⟩ := hq_ex
        exact ⟨u2, v2, u3, v3, γ2, γ3, p, q, B2, B3, hdetU, hpK, hqK, hB2, hB3,
          fun u => (hg2_0 u).symm.trans (hp_eq u),
          fun u => (hg3_0 u).symm.trans (hq_eq u)⟩

/-! ### 5. Pure-Algebra `4`-Gate Lower Bounds on `O07` (`f4Plane`) and `O05` (`o05Plane`) -/

abbrev K1Dom := M × Bool × Bool

def k1Inputs : Family K1Dom := fun f =>
  (∃ φ : M → Bool, f = fun u => φ u.1) ∨ f = (fun u => u.2.1) ∨ f = (fun u => u.2.2)

abbrev Plane2Dom := K1Dom × Bool × Bool

def plane2Inputs : Family Plane2Dom := fun f =>
  (∃ g, k1Inputs g ∧ f = fun q => g q.1) ∨ f = (fun q => q.2.1) ∨ f = (fun q => q.2.2)

private theorem aff_k1_decomp {f : Signal K1Dom} (hf : Aff k1Inputs f) :
    ∃ (h : M → Bool) (c d : Bool),
      f = fun u => xor (h u.1) (xor (c && u.2.1) (d && u.2.2)) :=
  aff_ora2_decomp hf

private theorem aff_plane2_decomp {f : Signal Plane2Dom} (hf : Aff plane2Inputs f) :
    ∃ (h : M → Bool) (c d l0 l1 : Bool),
      f = fun q => xor (xor (h q.1.1) (xor (c && q.1.2.1) (d && q.1.2.2)))
                       (xor (l0 && q.2.1) (l1 && q.2.2)) := by
  induction hf with
  | konst b => exact ⟨fun _ => b, false, false, false, false, funext fun _ => by simp⟩
  | base g hg =>
    rcases hg with ⟨g0, hg0, rfl⟩ | rfl | rfl
    · obtain ⟨h, c, d, rfl⟩ := aff_k1_decomp (.base g0 hg0)
      exact ⟨h, c, d, false, false, funext fun _ => by simp⟩
    · exact ⟨fun _ => false, false, false, true, false, funext fun _ => by simp⟩
    · exact ⟨fun _ => false, false, false, false, true, funext fun _ => by simp⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨h1, c1, d1, l01, l11, rfl⟩ := ih1
    obtain ⟨h2, c2, d2, l02, l12, rfl⟩ := ih2
    refine ⟨fun A => xor (h1 A) (h2 A), xor c1 c2, xor d1 d2, xor l01 l02, xor l11 l12,
      funext fun ⟨⟨A, α, β⟩, y0, y1⟩ => ?_⟩
    have hre : ∀ a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 : Bool,
        xor (xor (xor a1 (xor b1 c1)) (xor d1 e1)) (xor (xor a2 (xor b2 c2)) (xor d2 e2)) =
        xor (xor (xor a1 a2) (xor (xor b1 b2) (xor c1 c2))) (xor (xor d1 d2) (xor e1 e2)) := by
      intro a1 a2 b1 b2 c1 c2 d1 d2 e1 e2
      have h4 : ∀ x1 y1 x2 y2 : Bool, xor (xor x1 y1) (xor x2 y2) = xor (xor x1 x2) (xor y1 y2) := by decide
      rw [h4 (xor a1 (xor b1 c1)) (xor d1 e1) (xor a2 (xor b2 c2)) (xor d2 e2),
          h4 a1 (xor b1 c1) a2 (xor b2 c2), h4 b1 c1 b2 c2, h4 d1 e1 d2 e2]
    have hd : ∀ x y z : Bool, xor (x && z) (y && z) = (xor x y && z) := by decide
    simp only [plus]; rw [hre, hd, hd, hd, hd]

private theorem xor_rearr_4x2 (u1 u2 v1 v2 p1 p2 q1 q2 : Bool) :
    xor (xor (xor u1 u2) (xor v1 v2)) (xor (xor p1 p2) (xor q1 q2)) =
    xor (xor (xor u1 v1) (xor p1 q1)) (xor (xor u2 v2) (xor p2 q2)) := by
  have h4 : ∀ x1 y1 x2 y2 : Bool, xor (xor x1 y1) (xor x2 y2) = xor (xor x1 x2) (xor y1 y2) := by decide
  rw [h4 (xor u1 u2) (xor v1 v2) (xor p1 p2) (xor q1 q2),
      h4 u1 u2 p1 p2, h4 v1 v2 q1 q2,
      h4 (xor u1 p1) (xor u2 p2) (xor v1 q1) (xor v2 q2),
      h4 u1 p1 v1 q1, h4 u2 p2 v2 q2]

private theorem list_nodup_getElem_inj {α : Type} : ∀ (L : List α), L.Nodup →
    ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), L[i] = L[j] → i = j
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | x :: xs, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
    exfalso
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hmem : xs[j]'(Nat.lt_of_succ_lt_succ hj) ∈ xs := List.getElem_mem _
    have heq' : x = xs[j]'(Nat.lt_of_succ_lt_succ hj) := heq
    rw [← heq'] at hmem
    exact hx hmem
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
    exfalso
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hmem : xs[i]'(Nat.lt_of_succ_lt_succ hi) ∈ xs := List.getElem_mem _
    have heq' : xs[i]'(Nat.lt_of_succ_lt_succ hi) = x := heq
    rw [heq'] at hmem
    exact hx hmem
  | x :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    have htl : xs.Nodup := (List.nodup_cons.mp hnd).2
    have := list_nodup_getElem_inj xs htl i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq
    omega

private theorem bool_diff_elim (H d s1 c0 c1 s2 g20 g21 s3 g30 g31 : Bool)
    (h0' : xor (xor H (s1 && c0)) (xor (s2 && g20) (s3 && g30)) = false) :
    xor (xor (xor (xor H d) (s1 && c1)) (s2 && g21)) (s3 && g31) =
    xor (xor d (s1 && xor c1 c0)) (xor (s2 && xor g21 g20) (s3 && xor g31 g30)) := by
  have hd' : ∀ a b c : Bool, xor (a && b) (a && c) = (a && xor b c) := by decide
  rw [← hd', ← hd', ← hd']
  have hH : H = xor (s1 && c0) (xor (s2 && g20) (s3 && g30)) := by
    generalize (s1 && c0) = X at h0' ⊢; generalize (s2 && g20) = Y at h0' ⊢; generalize (s3 && g30) = Z at h0' ⊢
    revert h0'; cases H <;> cases X <;> cases Y <;> cases Z <;> decide
  rw [hH]
  generalize (s1 && c0) = X0; generalize (s1 && c1) = X1
  generalize (s2 && g20) = Y0; generalize (s2 && g21) = Y1
  generalize (s3 && g30) = Z0; generalize (s3 && g31) = Z1
  cases d <;> cases X0 <;> cases X1 <;> cases Y0 <;> cases Y1 <;> cases Z0 <;> cases Z1 <;> rfl

private theorem bool_lin2_ker (x0 x1 u2 s2 v2 t2 P Q X Y γ0 γ1 : Bool)
    (hkP : xor (x0 && u2) (x1 && v2) = false)
    (hkQ : xor (x0 && s2) (x1 && t2) = false)
    (e0 : xor (u2 && P) (s2 && Q) = xor X γ0)
    (e1 : xor (v2 && P) (t2 && Q) = xor Y γ1) :
    xor (x0 && X) (x1 && Y) = xor (x0 && γ0) (x1 && γ1) := by
  have hcomb : xor (x0 && xor (u2 && P) (s2 && Q)) (x1 && xor (v2 && P) (t2 && Q)) =
      xor (x0 && xor X γ0) (x1 && xor Y γ1) := by rw [e0, e1]
  have hL : xor (x0 && xor (u2 && P) (s2 && Q)) (x1 && xor (v2 && P) (t2 && Q)) =
      xor (xor (x0 && u2) (x1 && v2) && P) (xor (x0 && s2) (x1 && t2) && Q) := by
    have h1 : ∀ a b c d e f : Bool, xor (a && xor (b && P) (c && Q)) (d && xor (e && P) (f && Q)) =
        xor (xor (a && b) (d && e) && P) (xor (a && c) (d && f) && Q) := by
      cases P <;> cases Q <;> decide
    exact h1 x0 u2 s2 x1 v2 t2
  rw [hL, hkP, hkQ] at hcomb
  simp only [Bool.false_and, Bool.xor_false] at hcomb
  revert hcomb; cases x0 <;> cases x1 <;> cases X <;> cases Y <;> cases γ0 <;> cases γ1 <;> decide

/-- **Lemma 5.1 (`k1_bilinear_master_eq`):**
    If `Ψ · E ⊕ B = p · Φ` on `K1Dom` with `p, B ∈ Aff k1Inputs`, then:
    1. `α β`-cancellation: `(s && d) ⊕ (t && c) = (x && dp) ⊕ (y && cp)`;
    2. `α`-diff eq and `β`-diff eq across any `A1, A2 ∈ M`;
    3. **`p`-free Master Identity**:
       `((y && s) ⊕ (x && t)) && δf = (((y && c) ⊕ (x && d)) && δΨ) ⊕ (((s && d) ⊕ (t && c)) && δΦ)`! -/
private theorem k1_bilinear_master_eq
    {ΨA ΦA f : M → Bool} {s t x y γ c d : Bool}
    {p B : Signal K1Dom} (hp : Aff k1Inputs p) (hB : Aff k1Inputs B)
    (heq : ∀ u : K1Dom,
      xor ((xor (ΨA u.1) (xor (s && u.2.1) (t && u.2.2))) &&
           (xor (f u.1) (xor (c && u.2.1) (d && u.2.2)))) (B u) =
      (p u && xor (xor (ΦA u.1) (xor (x && u.2.1) (y && u.2.2))) γ)) :
    ∃ (hpA : M → Bool) (cp dp : Bool),
      p = (fun u => xor (hpA u.1) (xor (cp && u.2.1) (dp && u.2.2))) ∧
      xor (s && d) (t && c) = xor (x && dp) (y && cp) ∧
      (∀ A1 A2 : M,
        xor (xor (s && xor (f A1) (f A2)) (c && xor (ΨA A1) (ΨA A2)))
            (xor (x && xor (hpA A1) (hpA A2)) (cp && xor (ΦA A1) (ΦA A2))) = false) ∧
      (∀ A1 A2 : M,
        xor (xor (t && xor (f A1) (f A2)) (d && xor (ΨA A1) (ΨA A2)))
            (xor (y && xor (hpA A1) (hpA A2)) (dp && xor (ΦA A1) (ΦA A2))) = false) ∧
      (∀ A1 A2 : M,
        (xor (y && s) (x && t) && xor (f A1) (f A2)) =
        xor (xor (y && c) (x && d) && xor (ΨA A1) (ΨA A2))
            (xor (s && d) (t && c) && xor (ΦA A1) (ΦA A2))) := by
  obtain ⟨hpA, cp, dp, rfl⟩ := aff_k1_decomp hp
  obtain ⟨hBA, cB, dB, rfl⟩ := aff_k1_decomp hB
  -- Extract the 3 `(α, β)` derivative equations at any `A : M`!
  have hAt : ∀ A : M,
      xor (s && d) (t && c) = xor (x && dp) (y && cp) ∧
      xor (xor (s && f A) (c && ΨA A)) (xor (x && hpA A) (cp && ΦA A)) =
        xor cB (xor (s && c) (xor (x && cp) (cp && γ))) ∧
      xor (xor (t && f A) (d && ΨA A)) (xor (y && hpA A) (dp && ΦA A)) =
        xor dB (xor (t && d) (xor (y && dp) (dp && γ))) := by
    intro A
    have h00 := heq (A, false, false)
    have h10 := heq (A, true, false)
    have h01 := heq (A, false, true)
    have h11 := heq (A, true, true)
    -- Pure Boolean identity for `Δ_α`, `Δ_β`, `Δ_{αβ}` of `(ψ ⊕ s α ⊕ t β)(f ⊕ c α ⊕ d β) ⊕ (b ⊕ cB α ⊕ dB β) = (p ⊕ cp α ⊕ dp β)(φ ⊕ x α ⊕ y β ⊕ γ)`:
    -- Eliminate `b` first via `h00`!
    have h1 : ∀ (ψ f' b p' φ' s' c' cB' x' cp' γ' : Bool),
        xor (ψ && f') b = (p' && xor φ' γ') →
        xor (xor ψ s' && xor f' c') (xor b cB') = (xor p' cp' && xor (xor φ' x') γ') →
        xor (xor (s' && f') (c' && ψ)) (xor (x' && p') (cp' && φ')) =
          xor cB' (xor (s' && c') (xor (x' && cp') (cp' && γ'))) := by
      intro ψ f' b p' φ' s' c' cB' x' cp' γ' ha hb
      have hda : xor (xor ψ s' && xor f' c') (ψ && f') = xor (xor (s' && f') (c' && ψ)) (s' && c') := by
        cases ψ <;> cases f' <;> cases s' <;> cases c' <;> rfl
      have hdp : xor (xor p' cp' && xor (xor φ' x') γ') (p' && xor φ' γ') =
          xor (xor (x' && p') (cp' && φ')) (xor (x' && cp') (cp' && γ')) := by
        cases p' <;> cases cp' <;> cases φ' <;> cases x' <;> cases γ' <;> rfl
      have hxor := congrArg (xor · (xor (ψ && f') b)) hb
      have hL : xor (xor (xor ψ s' && xor f' c') (xor b cB')) (xor (ψ && f') b) =
          xor (xor (xor ψ s' && xor f' c') (ψ && f')) cB' := by
        generalize (xor ψ s' && xor f' c') = U; generalize (ψ && f') = V
        cases U <;> cases V <;> cases b <;> cases cB' <;> rfl
      rw [hL, ha, hda, hdp] at hxor
      generalize xor (s' && f') (c' && ψ) = L1 at hxor ⊢
      generalize xor (x' && p') (cp' && φ') = L2 at hxor ⊢
      generalize (s' && c') = C1 at hxor ⊢
      generalize xor (x' && cp') (cp' && γ') = C2 at hxor ⊢
      revert hxor; cases L1 <;> cases L2 <;> cases C1 <;> cases C2 <;> cases cB' <;> decide
    have hα : xor (xor (s && f A) (c && ΨA A)) (xor (x && hpA A) (cp && ΦA A)) =
        xor cB (xor (s && c) (xor (x && cp) (cp && γ))) :=
      h1 (ΨA A) (f A) (hBA A) (hpA A) (ΦA A) s c cB x cp γ
        (by simpa using h00) (by simpa using h10)
    have hβ : xor (xor (t && f A) (d && ΨA A)) (xor (y && hpA A) (dp && ΦA A)) =
        xor dB (xor (t && d) (xor (y && dp) (dp && γ))) :=
      h1 (ΨA A) (f A) (hBA A) (hpA A) (ΦA A) t d dB y dp γ
        (by simpa using h00) (by simpa using h01)
    have hαβ : xor (s && d) (t && c) = xor (x && dp) (y && cp) := by
      have hqL : ∀ (ψ f' s' t' c' d' : Bool),
          xor (xor (ψ && f') (xor ψ s' && xor f' c'))
              (xor (xor ψ t' && xor f' d') (xor ψ (xor s' t') && xor f' (xor c' d'))) =
          xor (s' && d') (t' && c') := by
        intro ψ f' s' t' c' d'
        cases ψ <;> cases f' <;> cases s' <;> cases t' <;> cases c' <;> cases d' <;> rfl
      have hqB : ∀ (b cB' dB' : Bool),
          xor (xor b (xor b cB')) (xor (xor b dB') (xor b (xor cB' dB'))) = false := by decide
      have hqR : ∀ (p' φ' cp' dp' x' y' γ' : Bool),
          xor (xor (p' && xor φ' γ') (xor p' cp' && xor (xor φ' x') γ'))
              (xor (xor p' dp' && xor (xor φ' y') γ') (xor p' (xor cp' dp') && xor (xor φ' (xor x' y')) γ')) =
          xor (x' && dp') (y' && cp') := by
        intro p' φ' cp' dp' x' y' γ'
        cases p' <;> cases φ' <;> cases cp' <;> cases dp' <;> cases x' <;> cases y' <;> cases γ' <;> rfl
      have hcomb :
          xor (xor (xor (ΨA A && f A) (hBA A)) (xor (xor (ΨA A) s && xor (f A) c) (xor (hBA A) cB)))
              (xor (xor (xor (ΨA A) t && xor (f A) d) (xor (hBA A) dB))
                   (xor (xor (ΨA A) (xor s t) && xor (f A) (xor c d)) (xor (hBA A) (xor cB dB)))) =
          xor (xor (hpA A && xor (ΦA A) γ) (xor (hpA A) cp && xor (xor (ΦA A) x) γ))
              (xor (xor (hpA A) dp && xor (xor (ΦA A) y) γ)
                   (xor (hpA A) (xor cp dp) && xor (xor (ΦA A) (xor x y)) γ)) := by
        simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor] at h00 h10 h01 h11
        rw [h00, h10, h01, h11]
      have hsep : ∀ a0 b0 a1 b1 a2 b2 a3 b3 : Bool,
          xor (xor (xor a0 b0) (xor a1 b1)) (xor (xor a2 b2) (xor a3 b3)) =
          xor (xor (xor a0 a1) (xor a2 a3)) (xor (xor b0 b1) (xor b2 b3)) :=
        fun a0 b0 a1 b1 a2 b2 a3 b3 => xor_rearr_4x2 a0 b0 a1 b1 a2 b2 a3 b3
      rw [hsep, hqL, hqB, Bool.xor_false, hqR] at hcomb
      exact hcomb
    exact ⟨hαβ, hα, hβ⟩
  have hab := (hAt ⟨false, false, false, false⟩).1
  have hdiffα : ∀ A1 A2 : M,
      xor (xor (s && xor (f A1) (f A2)) (c && xor (ΨA A1) (ΨA A2)))
          (xor (x && xor (hpA A1) (hpA A2)) (cp && xor (ΦA A1) (ΦA A2))) = false := fun A1 A2 => by
    have h1 := (hAt A1).2.1
    have h2 := (hAt A2).2.1
    have h12 := h1.trans h2.symm
    have hlem : ∀ a b c d x1 x2 y1 y2 z1 z2 w1 w2 : Bool,
        xor (xor (a && x1) (b && y1)) (xor (c && z1) (d && w1)) =
        xor (xor (a && x2) (b && y2)) (xor (c && z2) (d && w2)) →
        xor (xor (a && xor x1 x2) (b && xor y1 y2)) (xor (c && xor z1 z2) (d && xor w1 w2)) = false := by
      intro a b c d x1 x2 y1 y2 z1 z2 w1 w2 he
      have hd' : ∀ u v1 v2 : Bool, xor (u && v1) (u && v2) = (u && xor v1 v2) := by decide
      rw [← hd', ← hd', ← hd', ← hd', xor_rearr_4x2, he, Bool.xor_self]
    exact hlem s c x cp (f A1) (f A2) (ΨA A1) (ΨA A2) (hpA A1) (hpA A2) (ΦA A1) (ΦA A2) h12
  have hdiffβ : ∀ A1 A2 : M,
      xor (xor (t && xor (f A1) (f A2)) (d && xor (ΨA A1) (ΨA A2)))
          (xor (y && xor (hpA A1) (hpA A2)) (dp && xor (ΦA A1) (ΦA A2))) = false := fun A1 A2 => by
    have h1 := (hAt A1).2.2
    have h2 := (hAt A2).2.2
    have h12 := h1.trans h2.symm
    have hlem : ∀ a b c d x1 x2 y1 y2 z1 z2 w1 w2 : Bool,
        xor (xor (a && x1) (b && y1)) (xor (c && z1) (d && w1)) =
        xor (xor (a && x2) (b && y2)) (xor (c && z2) (d && w2)) →
        xor (xor (a && xor x1 x2) (b && xor y1 y2)) (xor (c && xor z1 z2) (d && xor w1 w2)) = false := by
      intro a b c d x1 x2 y1 y2 z1 z2 w1 w2 he
      have hd' : ∀ u v1 v2 : Bool, xor (u && v1) (u && v2) = (u && xor v1 v2) := by decide
      rw [← hd', ← hd', ← hd', ← hd', xor_rearr_4x2, he, Bool.xor_self]
    exact hlem t d y dp (f A1) (f A2) (ΨA A1) (ΨA A2) (hpA A1) (hpA A2) (ΦA A1) (ΦA A2) h12
  refine ⟨hpA, cp, dp, rfl, hab, hdiffα, hdiffβ, fun A1 A2 => ?_⟩
  have hα := hdiffα A1 A2
  have hβ := hdiffβ A1 A2
  -- Eliminate `hpA A1 ⊕ hpA A2` via `y && hα ⊕ x && hβ`, then substitute `hab : y cp ⊕ x dp = s d ⊕ t c`!
  have helim : ∀ (s t x y c d cp dp df dΨ dhp dΦ : Bool),
      xor (s && d) (t && c) = xor (x && dp) (y && cp) →
      xor (xor (s && df) (c && dΨ)) (xor (x && dhp) (cp && dΦ)) = false →
      xor (xor (t && df) (d && dΨ)) (xor (y && dhp) (dp && dΦ)) = false →
      (xor (y && s) (x && t) && df) =
      xor (xor (y && c) (x && d) && dΨ) (xor (s && d) (t && c) && dΦ) := by
    intro s t x y c d cp dp df dΨ dhp dΦ h1 h2 h3
    have hcomb : xor (y && xor (xor (s && df) (c && dΨ)) (xor (x && dhp) (cp && dΦ)))
                     (x && xor (xor (t && df) (d && dΨ)) (xor (y && dhp) (dp && dΦ))) = false := by
      rw [h2, h3]; simp
    have hsim : xor (y && xor (xor (s && df) (c && dΨ)) (xor (x && dhp) (cp && dΦ)))
                    (x && xor (xor (t && df) (d && dΨ)) (xor (y && dhp) (dp && dΦ))) =
        xor (xor (xor (y && s) (x && t) && df) (xor (y && c) (x && d) && dΨ))
            (xor (y && cp) (x && dp) && dΦ) := by
      have ha : ∀ u v w : Bool, (u && xor v w) = xor (u && v) (u && w) := by decide
      have hm : ∀ u v w : Bool, (u && (v && w)) = ((u && v) && w) := by decide
      have hre : ∀ a1 b1 c1 d1 a2 b2 c2 d2 : Bool,
          xor (xor (xor a1 b1) (xor c1 d1)) (xor (xor a2 b2) (xor c2 d2)) =
          xor (xor (xor a1 a2) (xor b1 b2)) (xor (xor c1 c2) (xor d1 d2)) :=
        fun a1 b1 c1 d1 a2 b2 c2 d2 => (xor_rearr_4x2 a1 a2 b1 b2 c1 c2 d1 d2).symm
      have hd' : ∀ u v w : Bool, xor (u && w) (v && w) = (xor u v && w) := by decide
      have hkill : xor ((y && x) && dhp) ((x && y) && dhp) = false := by
        cases x <;> cases y <;> cases dhp <;> rfl
      rw [ha, ha, ha, ha, ha, ha, hm, hm, hm, hm, hm, hm, hm, hm, hre, hd', hd', hkill, hd', Bool.false_xor]
    rw [hsim] at hcomb
    have h1' : xor (y && cp) (x && dp) = xor (s && d) (t && c) := by
      rw [Bool.xor_comm (y && cp), ← h1]
    rw [h1'] at hcomb
    generalize (xor (y && s) (x && t) && df) = U at hcomb ⊢
    generalize (xor (y && c) (x && d) && dΨ) = V at hcomb ⊢
    generalize (xor (s && d) (t && c) && dΦ) = W at hcomb ⊢
    revert hcomb; cases U <;> cases V <;> cases W <;> decide
  exact helim s t x y c d cp dp (xor (f A1) (f A2)) (xor (ΨA A1) (ΨA A2))
    (xor (hpA A1) (hpA A2)) (xor (ΦA A1) (ΦA A2)) hab hα hβ

/-- **Lemma 5.2 (`mul_in_k1_linindep_zero_delta`):**
    If `P, Q ∈ Aff k1Inputs` satisfy `mul P Q ∈ Aff k1Inputs` AND their `A`-parts `(hp, hq)`
    are jointly surjective onto `Bool × Bool`, then BOTH `P` and `Q` have ZERO `(α, β)`-part! -/
private theorem mul_in_k1_linindep_zero_delta
    {hp hq : M → Bool} {cp dp cq dq : Bool}
    (hmul : Aff k1Inputs (fun u : K1Dom =>
      xor (hp u.1) (xor (cp && u.2.1) (dp && u.2.2)) &&
      xor (hq u.1) (xor (cq && u.2.1) (dq && u.2.2))))
    (hsurj : ∀ b1 b2 : Bool, ∃ A : M, hp A = b1 ∧ hq A = b2) :
    cp = false ∧ dp = false ∧ cq = false ∧ dq = false := by
  obtain ⟨hB, cB, dB, hBeq⟩ := aff_k1_decomp hmul
  have hdα : ∀ A : M, xor (xor (cp && hq A) (cq && hp A)) (cp && cq) = cB := fun A => by
    have h0 := congrFun hBeq (A, false, false)
    have h1 := congrFun hBeq (A, true, false)
    simp only [Bool.and_false, Bool.and_true, Bool.xor_false] at h0 h1
    generalize hp A = P at h0 h1 ⊢; generalize hq A = Q at h0 h1 ⊢; generalize hB A = B at h0 h1
    revert h0 h1; cases P <;> cases Q <;> cases B <;> cases cp <;> cases cq <;> cases cB <;> decide
  have hdβ : ∀ A : M, xor (xor (dp && hq A) (dq && hp A)) (dp && dq) = dB := fun A => by
    have h0 := congrFun hBeq (A, false, false)
    have h1 := congrFun hBeq (A, false, true)
    simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor] at h0 h1
    generalize hp A = P at h0 h1 ⊢; generalize hq A = Q at h0 h1 ⊢; generalize hB A = B at h0 h1
    revert h0 h1; cases P <;> cases Q <;> cases B <;> cases dp <;> cases dq <;> cases dB <;> decide
  obtain ⟨A00, h00p, h00q⟩ := hsurj false false
  obtain ⟨A10, h10p, h10q⟩ := hsurj true false
  obtain ⟨A01, h01p, h01q⟩ := hsurj false true
  have hα00 := hdα A00; rw [h00p, h00q] at hα00
  have hα10 := hdα A10; rw [h10p, h10q] at hα10
  have hα01 := hdα A01; rw [h01p, h01q] at hα01
  have hβ00 := hdβ A00; rw [h00p, h00q] at hβ00
  have hβ10 := hdβ A10; rw [h10p, h10q] at hβ10
  have hβ01 := hdβ A01; rw [h01p, h01q] at hβ01
  have hcpq : cp = false ∧ cq = false := by
    revert hα00 hα10 hα01; cases cp <;> cases cq <;> cases cB <;> decide
  have hdpq : dp = false ∧ dq = false := by
    revert hβ00 hβ10 hβ01; cases dp <;> cases dq <;> cases dB <;> decide
  exact ⟨hcpq.1, hdpq.1, hcpq.2, hdpq.2⟩

/-- Helper: Pigeonhole on `9` items into `Bool`: at least `5` distinct items share the same Boolean value! -/
private theorem pigeonhole_9_2 (g : Fin 9 → Bool) :
    ∃ (b : Bool) (idx : Fin 5 → Fin 9),
      (∀ i j : Fin 5, i ≠ j → idx i ≠ idx j) ∧ ∀ i : Fin 5, g (idx i) = b := by
  let lF := (List.finRange 9).filter (fun i => !(g i))
  let lT := (List.finRange 9).filter (fun i => g i)
  have hsum : lF.length + lT.length = 9 := by
    have hpart : ∀ (L : List (Fin 9)),
        (L.filter (fun i => !(g i))).length + (L.filter (fun i => g i)).length = L.length := by
      intro L; induction L with
      | nil => rfl
      | cons x xs ih => cases hgx : g x <;> simp [hgx] <;> omega
    simpa [lF, lT, List.length_finRange] using hpart (List.finRange 9)
  have hndF : lF.Nodup := (List.nodup_finRange 9).filter _
  have hndT : lT.Nodup := (List.nodup_finRange 9).filter _
  by_cases h5 : 5 ≤ lF.length
  · refine ⟨false, fun i => lF[i.val]'(by omega), fun i j hne heq => ?_, fun i => ?_⟩
    · exact hne (Fin.ext (list_nodup_getElem_inj lF hndF i.val j.val (by omega) (by omega) heq))
    · have hmem : lF[i.val]'(by omega) ∈ lF := List.getElem_mem _
      have hfilt := (List.mem_filter.mp hmem).2
      cases h : g (lF[i.val]'(by omega)) <;> simp_all
  · have h5T : 5 ≤ lT.length := by omega
    refine ⟨true, fun i => lT[i.val]'(by omega), fun i j hne heq => ?_, fun i => ?_⟩
    · exact hne (Fin.ext (list_nodup_getElem_inj lT hndT i.val j.val (by omega) (by omega) heq))
    · have hmem : lT[i.val]'(by omega) ∈ lT := List.getElem_mem _
      exact (List.mem_filter.mp hmem).2

/-- **Lemma 5.3 (`plane2_g1_pure_y_impossible`):**
    On any `2`-parameter plane `Δ(α, β)` where EVERY nonzero `(u, v)` has either
    `u a' ⊕ v c'` OR `u b' ⊕ v d'` carrying a nonzero `(α, β)`-part, NO `2`-gate tail
    after a pure-`(y0, y1)` gate `g1` can compute `(A ⊕ Δ(α, β)) y`! -/
private theorem plane2_g1_pure_y_impossible
    {da0 da1 db0 db1 dc0 dc1 dd0 dd1 : Bool}
    (hnonzero_delta : ∀ u v : Bool, (u = true ∨ v = true) →
      (xor (u && da0) (v && dc0) = true ∨ xor (u && da1) (v && dc1) = true) ∨
      (xor (u && db0) (v && dd0) = true ∨ xor (u && db1) (v && dd1) = true))
    {g1 : Signal Plane2Dom}
    (hg1_y : ∀ u1 u2 : K1Dom, ∀ y0 y1 : Bool, g1 (u1, y0, y1) = g1 (u2, y0, y1))
    (tail : Program 2 (addWire plane2Inputs g1) (fun f =>
      f = (fun q => xor (xor q.1.1.a (xor (da0 && q.1.2.1) (da1 && q.1.2.2)) && q.2.1)
                        (xor q.1.1.b (xor (db0 && q.1.2.1) (db1 && q.1.2.2)) && q.2.2)) ∨
      f = (fun q => xor (xor q.1.1.c (xor (dc0 && q.1.2.1) (dc1 && q.1.2.2)) && q.2.1)
                        (xor q.1.1.d (xor (dd0 && q.1.2.1) (dd1 && q.1.2.2)) && q.2.2)))) :
    False := by
  let u0 : K1Dom := (⟨false, false, false, false⟩, false, false)
  let c00 := g1 (u0, false, false)
  let c10 := g1 (u0, true, false)
  let c01 := g1 (u0, false, true)
  cases tail with
  | @gate _ _ _ L2 R2 hL2 hR2 tail2 =>
    cases tail2 with
    | @gate _ _ _ L3 R3 hL3 hR3 tail3 =>
      cases tail3 with
      | done dec =>
        obtain ⟨e2, bL2, hbL2, hL2eq⟩ := lastCoefficient hL2
        obtain ⟨f2, bR2, hbR2, hR2eq⟩ := lastCoefficient hR2
        obtain ⟨hP, cP, dP, s2, t2, rfl⟩ := aff_plane2_decomp hbL2
        obtain ⟨hQ, cQ, dQ, u2', v2', rfl⟩ := aff_plane2_decomp hbR2
        obtain ⟨s03, r0_2, hr0_2, ho0⟩ := lastCoefficient (dec _ (Or.inl rfl))
        obtain ⟨s02, r0_1, hr0_1, hr0_2eq⟩ := lastCoefficient hr0_2
        obtain ⟨s01, b0, hb0, hr0_1eq⟩ := lastCoefficient hr0_1
        obtain ⟨s13, r1_2, hr1_2, ho1⟩ := lastCoefficient (dec _ (Or.inr rfl))
        obtain ⟨s12, r1_1, hr1_1, hr1_2eq⟩ := lastCoefficient hr1_2
        obtain ⟨s11, b1, hb1, hr1_1eq⟩ := lastCoefficient hr1_1
        obtain ⟨hh0, ch0, dh0, d00, d01, rfl⟩ := aff_plane2_decomp hb0
        obtain ⟨hh1, ch1, dh1, d10, d11, rfl⟩ := aff_plane2_decomp hb1
        let g2 : Signal Plane2Dom := mul L2 R2
        let g3 : Signal Plane2Dom := mul L3 R3
        let a' : K1Dom → Bool := fun u => xor u.1.a (xor (da0 && u.2.1) (da1 && u.2.2))
        let b' : K1Dom → Bool := fun u => xor u.1.b (xor (db0 && u.2.1) (db1 && u.2.2))
        let c' : K1Dom → Bool := fun u => xor u.1.c (xor (dc0 && u.2.1) (dc1 && u.2.2))
        let d' : K1Dom → Bool := fun u => xor u.1.d (xor (dd0 && u.2.1) (dd1 && u.2.2))
        -- Evaluate `o0, o1` at `(0,0)`, `(1,0)`, `(0,1)`!
        have hg1_00 : ∀ u, g1 (u, false, false) = c00 := fun u => hg1_y u u0 false false
        have hg1_10 : ∀ u, g1 (u, true, false) = c10 := fun u => hg1_y u u0 true false
        have hg1_01 : ∀ u, g1 (u, false, true) = c01 := fun u => hg1_y u u0 false true
        let H0 : K1Dom → Bool := fun u => xor (hh0 u.1) (xor (ch0 && u.2.1) (dh0 && u.2.2))
        let H1 : K1Dom → Bool := fun u => xor (hh1 u.1) (xor (ch1 && u.2.1) (dh1 && u.2.2))
        have ho0_00 : ∀ u, xor (xor (H0 u) (s01 && c00)) (xor (s02 && g2 (u, false, false)) (s03 && g3 (u, false, false))) = false := fun u => by
          have h := congrFun ho0 (u, false, false); rw [hr0_2eq, hr0_1eq] at h
          simp only [plus, scale, Bool.and_false, Bool.xor_false, hg1_00] at h
          change false = xor (xor (xor (H0 u) (s01 && c00)) (s02 && g2 (u, false, false))) (s03 && g3 (u, false, false)) at h
          have hx : ∀ x y z : Bool, false = xor (xor x y) z → xor x (xor y z) = false := by decide
          exact hx _ _ _ h
        have ho1_00 : ∀ u, xor (xor (H1 u) (s11 && c00)) (xor (s12 && g2 (u, false, false)) (s13 && g3 (u, false, false))) = false := fun u => by
          have h := congrFun ho1 (u, false, false); rw [hr1_2eq, hr1_1eq] at h
          simp only [plus, scale, Bool.and_false, Bool.xor_false, hg1_00] at h
          change false = xor (xor (xor (H1 u) (s11 && c00)) (s12 && g2 (u, false, false))) (s13 && g3 (u, false, false)) at h
          have hx : ∀ x y z : Bool, false = xor (xor x y) z → xor x (xor y z) = false := by decide
          exact hx _ _ _ h
        have ho0_10 : ∀ u, a' u = xor (xor d00 (s01 && xor c10 c00))
            (xor (s02 && xor (g2 (u, true, false)) (g2 (u, false, false)))
                 (s03 && xor (g3 (u, true, false)) (g3 (u, false, false)))) := fun u => by
          have h0 := ho0_00 u
          have h1 := congrFun ho0 (u, true, false); rw [hr0_2eq, hr0_1eq] at h1
          simp only [plus, scale, Bool.and_false, Bool.and_true, Bool.xor_false, hg1_10] at h1
          change a' u = xor (xor (xor (xor (H0 u) d00) (s01 && c10)) (s02 && g2 (u, true, false))) (s03 && g3 (u, true, false)) at h1
          rw [h1]; exact bool_diff_elim _ _ _ _ _ _ _ _ _ _ _ h0
        have ho1_10 : ∀ u, c' u = xor (xor d10 (s11 && xor c10 c00))
            (xor (s12 && xor (g2 (u, true, false)) (g2 (u, false, false)))
                 (s13 && xor (g3 (u, true, false)) (g3 (u, false, false)))) := fun u => by
          have h0 := ho1_00 u
          have h1 := congrFun ho1 (u, true, false); rw [hr1_2eq, hr1_1eq] at h1
          simp only [plus, scale, Bool.and_false, Bool.and_true, Bool.xor_false, hg1_10] at h1
          change c' u = xor (xor (xor (xor (H1 u) d10) (s11 && c10)) (s12 && g2 (u, true, false))) (s13 && g3 (u, true, false)) at h1
          rw [h1]; exact bool_diff_elim _ _ _ _ _ _ _ _ _ _ _ h0
        have ho0_01 : ∀ u, b' u = xor (xor d01 (s01 && xor c01 c00))
            (xor (s02 && xor (g2 (u, false, true)) (g2 (u, false, false)))
                 (s03 && xor (g3 (u, false, true)) (g3 (u, false, false)))) := fun u => by
          have h0 := ho0_00 u
          have h1 := congrFun ho0 (u, false, true); rw [hr0_2eq, hr0_1eq] at h1
          simp only [plus, scale, Bool.and_false, Bool.and_true, Bool.false_xor, hg1_01] at h1
          change b' u = xor (xor (xor (xor (H0 u) d01) (s01 && c01)) (s02 && g2 (u, false, true))) (s03 && g3 (u, false, true)) at h1
          rw [h1]; exact bool_diff_elim _ _ _ _ _ _ _ _ _ _ _ h0
        have ho1_01 : ∀ u, d' u = xor (xor d11 (s11 && xor c01 c00))
            (xor (s12 && xor (g2 (u, false, true)) (g2 (u, false, false)))
                 (s13 && xor (g3 (u, false, true)) (g3 (u, false, false)))) := fun u => by
          have h0 := ho1_00 u
          have h1 := congrFun ho1 (u, false, true); rw [hr1_2eq, hr1_1eq] at h1
          simp only [plus, scale, Bool.and_false, Bool.and_true, Bool.false_xor, hg1_01] at h1
          change d' u = xor (xor (xor (xor (H1 u) d11) (s11 && c01)) (s12 && g2 (u, false, true))) (s13 && g3 (u, false, true)) at h1
          rw [h1]; exact bool_diff_elim _ _ _ _ _ _ _ _ _ _ _ h0
        -- Step 1: Decoder matrix `S = [[s02, s03], [s12, s13]]` MUST be invertible (since `(a', c')` is surjective on `A`)!
        have hdetS : xor (s02 && s13) (s03 && s12) = true := by
          cases hsing : xor (s02 && s13) (s03 && s12)
          · exfalso
            have hker : ∃ u v : Bool, (u = true ∨ v = true) ∧
                xor (u && s02) (v && s12) = false ∧ xor (u && s03) (v && s13) = false := by
              revert hsing; cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;> decide
            obtain ⟨u, v, huv, hk2, hk3⟩ := hker
            have hconst : ∀ A : M, xor (u && A.a) (v && A.c) =
                xor (u && xor d00 (s01 && xor c10 c00)) (v && xor d10 (s11 && xor c10 c00)) := fun A => by
              have h0 := ho0_10 (A, false, false); have h1 := ho1_10 (A, false, false)
              simp only [a', c', Bool.and_false, Bool.xor_false] at h0 h1
              rw [h0, h1]
              generalize xor d00 (s01 && xor c10 c00) = C0; generalize xor d10 (s11 && xor c10 c00) = C1
              generalize xor (g2 ((A, false, false), true, false)) (g2 ((A, false, false), false, false)) = D2
              generalize xor (g3 ((A, false, false), true, false)) (g3 ((A, false, false), false, false)) = D3
              revert hk2 hk3
              cases u <;> cases v <;> cases C0 <;> cases C1 <;>
              cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;> cases D2 <;> cases D3 <;> decide
            have h0 := hconst ⟨false, false, false, false⟩
            have h1 := hconst ⟨u, false, !u && v, false⟩
            have h12 := h0.trans h1.symm
            revert h12 huv; cases u <;> cases v <;> decide
          · rfl
        -- Invert `S`: row 0 of `S⁻¹` is `(u2, v2) = (s13, s03) ≠ (0, 0)`!
        let u2 := s13; let v2 := s03
        have huv2 : u2 = true ∨ v2 = true := by
          dsimp only [u2, v2]; revert hdetS; cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;> decide
        -- 1. `g2(u, 0, 0) = P2'(u) && Q2'(u) ∈ Aff k1Inputs`!
        let P2' : K1Dom → Bool := fun u => xor (xor (hP u.1) (e2 && c00)) (xor (cP && u.2.1) (dP && u.2.2))
        let Q2' : K1Dom → Bool := fun u => xor (xor (hQ u.1) (f2 && c00)) (xor (cQ && u.2.1) (dQ && u.2.2))
        have hg2_00_eq : ∀ u, g2 (u, false, false) = (P2' u && Q2' u) := fun u => by
          dsimp only [g2, mul, P2', Q2']; rw [hL2eq, hR2eq]
          simp only [plus, scale, Bool.and_false, Bool.xor_false, hg1_00]
          have hx : ∀ a b c : Bool, xor (xor a b) c = xor (xor a c) b := by decide
          congr 1
          · exact hx _ _ _
          · exact hx _ _ _
        have hg2_00_aff : Aff k1Inputs (fun u => P2' u && Q2' u) := by
          have hlin : (fun u : K1Dom => P2' u && Q2' u) =
              fun u => xor (u2 && xor (H0 u) (s01 && c00)) (v2 && xor (H1 u) (s11 && c00)) := by
            funext u
            rw [← hg2_00_eq u]
            have h0 := ho0_00 u; have h1 := ho1_00 u
            dsimp only [u2, v2]
            generalize xor (H0 u) (s01 && c00) = X0 at h0 ⊢
            generalize xor (H1 u) (s11 && c00) = X1 at h1 ⊢
            generalize g2 (u, false, false) = G2 at h0 h1 ⊢
            generalize g3 (u, false, false) = G3 at h0 h1
            revert hdetS h0 h1
            cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;>
            cases X0 <;> cases X1 <;> cases G2 <;> cases G3 <;> decide
          rw [hlin]
          have hH0 : Aff k1Inputs (fun u => xor (H0 u) (s01 && c00)) :=
            .add (.add (.base _ (Or.inl ⟨hh0, rfl⟩))
              (aff_lin2' ch0 dh0 (.base _ (Or.inr (Or.inl rfl))) (.base _ (Or.inr (Or.inr rfl)))))
              (.konst (s01 && c00))
          have hH1 : Aff k1Inputs (fun u => xor (H1 u) (s11 && c00)) :=
            .add (.add (.base _ (Or.inl ⟨hh1, rfl⟩))
              (aff_lin2' ch1 dh1 (.base _ (Or.inr (Or.inl rfl))) (.base _ (Or.inr (Or.inr rfl)))))
              (.konst (s11 && c00))
          exact aff_lin2' u2 v2 hH0 hH1
        -- 2. `Δ_{y0} g2|_{y1=0}` and `Δ_{y1} g2|_{y0=0}` both lie in `span(1, P2', Q2')` AND equal `u2 a' ⊕ v2 c' ⊕ const` and `u2 b' ⊕ v2 d' ⊕ const`!
        let s2' := xor s2 (e2 && xor c10 c00)
        let u2'' := xor u2' (f2 && xor c10 c00)
        let t2' := xor t2 (e2 && xor c01 c00)
        let v2'' := xor v2' (f2 && xor c01 c00)
        have hΦ0 : ∃ γ0 : Bool, ∀ u : K1Dom,
            xor (u2'' && P2' u) (s2' && Q2' u) = xor (xor (u2 && a' u) (v2 && c' u)) γ0 := by
          refine ⟨xor (xor (u2 && xor d00 (s01 && xor c10 c00)) (v2 && xor d10 (s11 && xor c10 c00))) (s2' && u2''), fun u => ?_⟩
          have hd2 : xor (g2 (u, true, false)) (g2 (u, false, false)) =
              xor (xor (u2'' && P2' u) (s2' && Q2' u)) (s2' && u2'') := by
            have h0 := hg2_00_eq u
            have h1 : g2 (u, true, false) = (xor (P2' u) s2' && xor (Q2' u) u2'') := by
              dsimp only [g2, mul, P2', Q2', s2', u2'']; rw [hL2eq, hR2eq]
              simp only [plus, scale, Bool.and_false, Bool.and_true, Bool.xor_false, hg1_10]
              have hx : ∀ a b s e c0 c1 : Bool,
                  xor (xor (xor a b) s) (e && c1) = xor (xor (xor a (e && c0)) b) (xor s (e && xor c1 c0)) := by decide
              rw [hx, hx]
            rw [h0, h1]
            generalize P2' u = P; generalize Q2' u = Q
            cases P <;> cases Q <;> cases s2' <;> cases u2'' <;> rfl
          have h0 := ho0_10 u; have h1 := ho1_10 u
          dsimp only [u2, v2]
          generalize a' u = A0 at h0 ⊢; generalize c' u = C0 at h1 ⊢
          generalize xor d00 (s01 && xor c10 c00) = K0 at h0 ⊢
          generalize xor d10 (s11 && xor c10 c00) = K1 at h1 ⊢
          generalize xor (g2 (u, true, false)) (g2 (u, false, false)) = D2 at h0 h1 hd2
          generalize xor (g3 (u, true, false)) (g3 (u, false, false)) = D3 at h0 h1
          have hinv : D2 = xor (xor (s13 && A0) (s03 && C0)) (xor (s13 && K0) (s03 && K1)) := by
            rw [h0, h1]; revert hdetS
            cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;>
            cases K0 <;> cases K1 <;> cases D2 <;> cases D3 <;> decide
          generalize (s2' && u2'') = SU at hd2 ⊢
          generalize xor (u2'' && P2' u) (s2' && Q2' u) = LP at hd2 ⊢
          generalize xor (s13 && A0) (s03 && C0) = X at hinv ⊢
          generalize xor (s13 && K0) (s03 && K1) = Y at hinv ⊢
          revert hd2 hinv; cases D2 <;> cases LP <;> cases SU <;> cases X <;> cases Y <;> decide
        have hΦ1 : ∃ γ1 : Bool, ∀ u : K1Dom,
            xor (v2'' && P2' u) (t2' && Q2' u) = xor (xor (u2 && b' u) (v2 && d' u)) γ1 := by
          refine ⟨xor (xor (u2 && xor d01 (s01 && xor c01 c00)) (v2 && xor d11 (s11 && xor c01 c00))) (t2' && v2''), fun u => ?_⟩
          have hd2 : xor (g2 (u, false, true)) (g2 (u, false, false)) =
              xor (xor (v2'' && P2' u) (t2' && Q2' u)) (t2' && v2'') := by
            have h0 := hg2_00_eq u
            have h1 : g2 (u, false, true) = (xor (P2' u) t2' && xor (Q2' u) v2'') := by
              dsimp only [g2, mul, P2', Q2', t2', v2'']; rw [hL2eq, hR2eq]
              simp only [plus, scale, Bool.and_false, Bool.and_true, Bool.false_xor, hg1_01]
              have hx : ∀ a b s e c0 c1 : Bool,
                  xor (xor (xor a b) s) (e && c1) = xor (xor (xor a (e && c0)) b) (xor s (e && xor c1 c0)) := by decide
              congr 1
              · exact hx _ _ _ _ _ _
              · exact hx _ _ _ _ _ _
            rw [h0, h1]
            generalize P2' u = P; generalize Q2' u = Q
            cases P <;> cases Q <;> cases t2' <;> cases v2'' <;> rfl
          have h0 := ho0_01 u; have h1 := ho1_01 u
          dsimp only [u2, v2]
          generalize b' u = B0 at h0 ⊢; generalize d' u = D0 at h1 ⊢
          generalize xor d01 (s01 && xor c01 c00) = K0 at h0 ⊢
          generalize xor d11 (s11 && xor c01 c00) = K1 at h1 ⊢
          generalize xor (g2 (u, false, true)) (g2 (u, false, false)) = D2 at h0 h1 hd2
          generalize xor (g3 (u, false, true)) (g3 (u, false, false)) = D3 at h0 h1
          have hinv : D2 = xor (xor (s13 && B0) (s03 && D0)) (xor (s13 && K0) (s03 && K1)) := by
            rw [h0, h1]; revert hdetS
            cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;>
            cases K0 <;> cases K1 <;> cases D2 <;> cases D3 <;> decide
          generalize (t2' && v2'') = TV at hd2 ⊢
          generalize xor (v2'' && P2' u) (t2' && Q2' u) = LP at hd2 ⊢
          generalize xor (s13 && B0) (s03 && D0) = X at hinv ⊢
          generalize xor (s13 && K0) (s03 && K1) = Y at hinv ⊢
          revert hd2 hinv; cases D2 <;> cases LP <;> cases TV <;> cases X <;> cases Y <;> decide
        obtain ⟨γ0, hΦ0⟩ := hΦ0
        obtain ⟨γ1, hΦ1⟩ := hΦ1
        -- 3. `(hP ⊕ e2 c00, hQ ⊕ f2 c00)` MUST be surjective onto `Bool × Bool`, because `u2 a ⊕ v2 c` and `u2 b ⊕ v2 d` are independent!
        have hdetPQ : xor (u2'' && t2') (s2' && v2'') = true := by
          cases hsing : xor (u2'' && t2') (s2' && v2'')
          · exfalso
            have hker : ∃ x0 x1 : Bool, (x0 = true ∨ x1 = true) ∧
                xor (x0 && u2'') (x1 && v2'') = false ∧ xor (x0 && s2') (x1 && t2') = false := by
              revert hsing; cases u2'' <;> cases s2' <;> cases v2'' <;> cases t2' <;> decide
            obtain ⟨x0, x1, hx01, hkP, hkQ⟩ := hker
            have hconst : ∀ A : M, xor (x0 && xor (u2 && A.a) (v2 && A.c)) (x1 && xor (u2 && A.b) (v2 && A.d)) =
                xor (x0 && γ0) (x1 && γ1) := fun A => by
              have e0 := hΦ0 (A, false, false); have e1 := hΦ1 (A, false, false)
              simp only [a', b', c', d', Bool.and_false, Bool.xor_false] at e0 e1
              exact bool_lin2_ker x0 x1 u2'' s2' v2'' t2' (P2' (A, false, false)) (Q2' (A, false, false))
                (xor (u2 && A.a) (v2 && A.c)) (xor (u2 && A.b) (v2 && A.d)) γ0 γ1 hkP hkQ e0 e1
            have h0 := hconst ⟨false, false, false, false⟩
            have h1 := hconst ⟨x0 && u2, (!x0 && x1) && u2, x0 && (!u2 && v2), (!x0 && x1) && (!u2 && v2)⟩
            have h12 := h0.trans h1.symm
            revert h12 huv2 hx01; cases u2 <;> cases v2 <;> cases x0 <;> cases x1 <;> decide
          · rfl
        have hsurjPQ : ∀ b1 b2 : Bool, ∃ A : M,
            xor (hP A) (e2 && c00) = b1 ∧ xor (hQ A) (f2 && c00) = b2 := fun b1 b2 => by
          let y0_t := xor (xor (u2'' && b1) (s2' && b2)) γ0
          let y1_t := xor (xor (v2'' && b1) (t2' && b2)) γ1
          have hM_ex : ∃ A : M, xor (u2 && A.a) (v2 && A.c) = y0_t ∧ xor (u2 && A.b) (v2 && A.d) = y1_t := by
            cases hu : u2
            · have hv : v2 = true := by rcases huv2 with h | h <;> simp_all
              exact ⟨⟨false, false, y0_t, y1_t⟩, by simp [hv], by simp [hv]⟩
            · exact ⟨⟨y0_t, y1_t, false, false⟩, by simp, by simp⟩
          obtain ⟨A, hA0, hA1⟩ := hM_ex
          refine ⟨A, ?_⟩
          have e0 := hΦ0 (A, false, false); have e1 := hΦ1 (A, false, false)
          simp only [P2', Q2', a', b', c', d', Bool.and_false, Bool.xor_false] at e0 e1
          rw [hA0] at e0; rw [hA1] at e1
          dsimp only [y0_t, y1_t] at e0 e1
          generalize xor (hP A) (e2 && c00) = P at e0 e1 ⊢
          generalize xor (hQ A) (f2 && c00) = Q at e0 e1 ⊢
          revert hdetPQ e0 e1
          cases u2'' <;> cases s2' <;> cases v2'' <;> cases t2' <;>
          cases P <;> cases Q <;> cases b1 <;> cases b2 <;> cases γ0 <;> cases γ1 <;> decide
        -- 4. Apply Lemma 5.2 -> `cP = dP = cQ = dQ = false`!
        obtain ⟨hcP, hdP, hcQ, hdQ⟩ := mul_in_k1_linindep_zero_delta hg2_00_aff hsurjPQ
        -- 5. Therefore BOTH `u2 a' ⊕ v2 c'` AND `u2 b' ⊕ v2 d'` have ZERO `(α, β)`-part -> contradicts `hnonzero_delta`!
        have hzero_α0 : xor (u2 && da0) (v2 && dc0) = false := by
          have e0 := hΦ0 (⟨false, false, false, false⟩, false, false)
          have e1 := hΦ0 (⟨false, false, false, false⟩, true, false)
          simp only [P2', Q2', a', c', hcP, hdP, hcQ, hdQ, Bool.false_and, Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor] at e0 e1
          have h12 := e0.symm.trans e1
          revert h12; cases u2 <;> cases v2 <;> cases da0 <;> cases dc0 <;> cases γ0 <;> decide
        have hzero_β0 : xor (u2 && da1) (v2 && dc1) = false := by
          have e0 := hΦ0 (⟨false, false, false, false⟩, false, false)
          have e1 := hΦ0 (⟨false, false, false, false⟩, false, true)
          simp only [P2', Q2', a', c', hcP, hdP, hcQ, hdQ, Bool.false_and, Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor] at e0 e1
          have h12 := e0.symm.trans e1
          revert h12; cases u2 <;> cases v2 <;> cases da1 <;> cases dc1 <;> cases γ0 <;> decide
        have hzero_α1 : xor (u2 && db0) (v2 && dd0) = false := by
          have e0 := hΦ1 (⟨false, false, false, false⟩, false, false)
          have e1 := hΦ1 (⟨false, false, false, false⟩, true, false)
          simp only [P2', Q2', b', d', hcP, hdP, hcQ, hdQ, Bool.false_and, Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor] at e0 e1
          have h12 := e0.symm.trans e1
          revert h12; cases u2 <;> cases v2 <;> cases db0 <;> cases dd0 <;> cases γ1 <;> decide
        have hzero_β1 : xor (u2 && db1) (v2 && dd1) = false := by
          have e0 := hΦ1 (⟨false, false, false, false⟩, false, false)
          have e1 := hΦ1 (⟨false, false, false, false⟩, false, true)
          simp only [P2', Q2', b', d', hcP, hdP, hcQ, hdQ, Bool.false_and, Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor] at e0 e1
          have h12 := e0.symm.trans e1
          revert h12; cases u2 <;> cases v2 <;> cases db1 <;> cases dd1 <;> cases γ1 <;> decide
        rcases hnonzero_delta u2 v2 huv2 with (h | h) | (h | h) <;> simp_all

/-- **Lemma 5.4 (`plane2_g1_pure_A_impossible`):**
    If `g1 = L1 * R1` has `L1`, `R1`, or `L1 ⊕ R1` of the form `fun q => f q.1.1` (pure `oracle(A)`),
    then restricting `α = β = false` on the majority fiber `f A = b0` (`≥ 5` distinct matrices)
    makes `g1` affine -> contradicts `two_gate_oracle_no_5_values`! -/
private theorem plane2_g1_pure_A_impossible
    {da0 da1 db0 db1 dc0 dc1 dd0 dd1 : Bool}
    {L1 R1 : Signal Plane2Dom} (hL1 : Aff plane2Inputs L1) (hR1 : Aff plane2Inputs R1)
    (tail : Program 2 (addWire plane2Inputs (mul L1 R1)) (fun f =>
      f = (fun q => xor (xor q.1.1.a (xor (da0 && q.1.2.1) (da1 && q.1.2.2)) && q.2.1)
                        (xor q.1.1.b (xor (db0 && q.1.2.1) (db1 && q.1.2.2)) && q.2.2)) ∨
      f = (fun q => xor (xor q.1.1.c (xor (dc0 && q.1.2.1) (dc1 && q.1.2.2)) && q.2.1)
                        (xor q.1.1.d (xor (dd0 && q.1.2.1) (dd1 && q.1.2.2)) && q.2.2))))
    (f : M → Bool)
    (hcase : (L1 = fun q => f q.1.1) ∨ (R1 = fun q => f q.1.1) ∨ (plus L1 R1 = fun q => f q.1.1)) :
    False := by
  let M9 : Fin 9 → M := fun i => match i.val with
    | 0 => ⟨false, false, false, false⟩
    | 1 => ⟨true,  false, false, false⟩
    | 2 => ⟨false, true,  false, false⟩
    | 3 => ⟨false, false, true,  false⟩
    | 4 => ⟨false, false, false, true⟩
    | 5 => ⟨true,  true,  false, false⟩
    | 6 => ⟨true,  false, true,  false⟩
    | 7 => ⟨true,  false, false, true⟩
    | _ => ⟨false, true,  true,  false⟩
  obtain ⟨b0, idx, hidx_inj, hidx_val⟩ := pigeonhole_9_2 (fun i => f (M9 i))
  let pts : Fin 5 → M := fun i => M9 (idx i)
  let emb : Fin 5 × Bool × Bool → Plane2Dom := fun ⟨i, y0, y1⟩ => ((pts i, false, false), y0, y1)
  have hbase : ∀ g, plane2Inputs g → Aff (ora2Inputs (Fin 5)) (pull emb g) := by
    rintro g (⟨g0, hg0, rfl⟩ | rfl | rfl)
    · rcases hg0 with ⟨φ, rfl⟩ | rfl | rfl
      · exact .base _ (Or.inl ⟨fun i => φ (pts i), rfl⟩)
      · exact .konst false
      · exact .konst false
    · exact .base _ (Or.inr (Or.inl rfl))
    · exact .base _ (Or.inr (Or.inr rfl))
  have hL1p : Aff (ora2Inputs (Fin 5)) (pull emb L1) := affPull hbase hL1
  have hR1p : Aff (ora2Inputs (Fin 5)) (pull emb R1) := affPull hbase hR1
  have hg1_aff : Aff (ora2Inputs (Fin 5)) (pull emb (mul L1 R1)) := by
    rcases hcase with hL | hR | hS
    · cases hb : b0
      · have hz : pull emb (mul L1 R1) = fun _ => false := funext fun ⟨i, y0, y1⟩ => by
          simp [pull, emb, mul, hL, pts, hidx_val i, hb]
        rw [hz]; exact .konst false
      · have hz : pull emb (mul L1 R1) = pull emb R1 := funext fun ⟨i, y0, y1⟩ => by
          simp [pull, emb, mul, hL, pts, hidx_val i, hb]
        rw [hz]; exact hR1p
    · cases hb : b0
      · have hz : pull emb (mul L1 R1) = fun _ => false := funext fun ⟨i, y0, y1⟩ => by
          simp [pull, emb, mul, hR, pts, hidx_val i, hb]
        rw [hz]; exact .konst false
      · have hz : pull emb (mul L1 R1) = pull emb L1 := funext fun ⟨i, y0, y1⟩ => by
          simp [pull, emb, mul, hR, pts, hidx_val i, hb]
        rw [hz]; exact hL1p
    · cases hb : b0
      · have hz : pull emb (mul L1 R1) = pull emb L1 := funext fun ⟨i, y0, y1⟩ => by
          have hs := congrFun hS ((pts i, false, false), y0, y1)
          simp only [plus, pts, hidx_val i, hb] at hs
          simp only [pull, emb, mul]
          generalize L1 ((pts i, false, false), y0, y1) = L at hs ⊢
          generalize R1 ((pts i, false, false), y0, y1) = R at hs ⊢
          revert hs; cases L <;> cases R <;> decide
        rw [hz]; exact hL1p
      · have hz : pull emb (mul L1 R1) = fun _ => false := funext fun ⟨i, y0, y1⟩ => by
          have hs := congrFun hS ((pts i, false, false), y0, y1)
          simp only [plus, pts, hidx_val i, hb] at hs
          simp only [pull, emb, mul]
          generalize L1 ((pts i, false, false), y0, y1) = L at hs ⊢
          generalize R1 ((pts i, false, false), y0, y1) = R at hs ⊢
          revert hs; cases L <;> cases R <;> decide
        rw [hz]; exact .konst false
  have hp2 : Program 2 (ora2Inputs (Fin 5)) (fun g =>
      g = (fun q => xor ((pts q.1).a && q.2.1) ((pts q.1).b && q.2.2)) ∨
      g = (fun q => xor ((pts q.1).c && q.2.1) ((pts q.1).d && q.2.2))) := by
    have hpull := programPull tail emb (C := ora2Inputs (Fin 5)) (by
      rintro g (hg | rfl)
      · exact hbase g hg
      · exact hg1_aff)
    refine decode hpull ?_
    rintro g (rfl | rfl)
    · exact .base _ ⟨_, Or.inl rfl, funext fun ⟨i, y0, y1⟩ => by simp [pull, emb]⟩
    · exact .base _ ⟨_, Or.inr rfl, funext fun ⟨i, y0, y1⟩ => by simp [pull, emb]⟩
  have hM9_inj : ∀ a b : Fin 9, a ≠ b →
      ((M9 a).a, (M9 a).b, (M9 a).c, (M9 a).d) ≠ ((M9 b).a, (M9 b).b, (M9 b).c, (M9 b).d) := by decide
  exact two_gate_oracle_no_5_values
    (a := fun i => (pts i).a) (b := fun i => (pts i).b)
    (c := fun i => (pts i).c) (d := fun i => (pts i).d)
    hp2 id (fun i j hne => hM9_inj (idx i) (idx j) (hidx_inj i j hne))

/-- **Lemma 5.5 (`plane2_restrict_factor_factorize`):**
    If a nonzero `y`-factor `E(u) ⊕ l0 y0 ⊕ l1 y1` kills `g1 = L1 * R1` into `Aff plane2Inputs`
    when set to `false` (true for `L1`, `R1`, and `L1 ⊕ R1`!), then restricting `E(u) ⊕ l0 y0 ⊕ l1 y1 = false`
    invokes `two_gate_single_bit_factorization` over `k1Inputs`! -/
private theorem plane2_restrict_factor_factorize
    {da0 da1 db0 db1 dc0 dc1 dd0 dd1 : Bool}
    {L1 R1 : Signal Plane2Dom} (hL1 : Aff plane2Inputs L1) (_hR1 : Aff plane2Inputs R1)
    (tail : Program 2 (addWire plane2Inputs (mul L1 R1)) (fun f =>
      f = (fun q => xor (xor q.1.1.a (xor (da0 && q.1.2.1) (da1 && q.1.2.2)) && q.2.1)
                        (xor q.1.1.b (xor (db0 && q.1.2.1) (db1 && q.1.2.2)) && q.2.2)) ∨
      f = (fun q => xor (xor q.1.1.c (xor (dc0 && q.1.2.1) (dc1 && q.1.2.2)) && q.2.1)
                        (xor q.1.1.d (xor (dd0 && q.1.2.1) (dd1 && q.1.2.2)) && q.2.2))))
    (fE : M → Bool) (cE dE l0 l1 : Bool) (hl : l0 = true ∨ l1 = true)
    (hfac :
      (L1 = fun q => xor (xor (fE q.1.1) (xor (cE && q.1.2.1) (dE && q.1.2.2))) (xor (l0 && q.2.1) (l1 && q.2.2))) ∨
      (R1 = fun q => xor (xor (fE q.1.1) (xor (cE && q.1.2.1) (dE && q.1.2.2))) (xor (l0 && q.2.1) (l1 && q.2.2))) ∨
      (plus L1 R1 = fun q => xor (xor (fE q.1.1) (xor (cE && q.1.2.1) (dE && q.1.2.2))) (xor (l0 && q.2.1) (l1 && q.2.2)))) :
    let E : K1Dom → Bool := fun u => xor (fE u.1) (xor (cE && u.2.1) (dE && u.2.2))
    let a' : K1Dom → Bool := fun u => xor u.1.a (xor (da0 && u.2.1) (da1 && u.2.2))
    let b' : K1Dom → Bool := fun u => xor u.1.b (xor (db0 && u.2.1) (db1 && u.2.2))
    let c' : K1Dom → Bool := fun u => xor u.1.c (xor (dc0 && u.2.1) (dc1 && u.2.2))
    let d' : K1Dom → Bool := fun u => xor u.1.d (xor (dd0 && u.2.1) (dd1 && u.2.2))
    let ψ0 : K1Dom → Bool := fun u => if l0 then a' u else b' u
    let ψ1 : K1Dom → Bool := fun u => if l0 then c' u else d' u
    let φ0 : K1Dom → Bool := fun u => xor (l1 && a' u) (l0 && b' u)
    let φ1 : K1Dom → Bool := fun u => xor (l1 && c' u) (l0 && d' u)
    ∃ (u2 v2 u3 v3 γ2 γ3 : Bool) (p q B2 B3 : Signal K1Dom),
      xor (u2 && v3) (v2 && u3) = true ∧
      Aff k1Inputs p ∧ Aff k1Inputs q ∧ Aff k1Inputs B2 ∧ Aff k1Inputs B3 ∧
      (∀ u : K1Dom, xor (xor (u2 && (ψ0 u && E u)) (v2 && (ψ1 u && E u))) (B2 u) =
        (p u && xor (xor (u2 && φ0 u) (v2 && φ1 u)) γ2)) ∧
      (∀ u : K1Dom, xor (xor (u3 && (ψ0 u && E u)) (v3 && (ψ1 u && E u))) (B3 u) =
        (q u && xor (xor (u3 && φ0 u) (v3 && φ1 u)) γ3)) := by
  intro E a' b' c' d' ψ0 ψ1 φ0 φ1
  let emb : K1Dom × Bool → Plane2Dom := fun ⟨u, y⟩ =>
    if l0 then (u, xor (E u) (l1 && y), y) else (u, y, E u)
  have hEaff : Aff (kBitInputs k1Inputs) (fun q : K1Dom × Bool => E q.1) :=
    .add (.base _ (Or.inl ⟨fun u => fE u.1, Or.inl ⟨fE, rfl⟩, rfl⟩))
      (aff_lin2' cE dE (.base _ (Or.inl ⟨fun u => u.2.1, Or.inr (Or.inl rfl), rfl⟩))
                       (.base _ (Or.inl ⟨fun u => u.2.2, Or.inr (Or.inr rfl), rfl⟩)))
  have hbase : ∀ g, plane2Inputs g → Aff (kBitInputs k1Inputs) (pull emb g) := by
    rintro g (⟨g0, hg0, rfl⟩ | rfl | rfl)
    · exact .base _ (Or.inl ⟨g0, hg0, funext fun ⟨u, y⟩ => by cases l0 <;> rfl⟩)
    · cases l0
      · exact .base _ (Or.inr (funext fun ⟨u, y⟩ => rfl))
      · cases l1
        · have heq : pull emb (fun q => q.2.1) = fun q => E q.1 := funext fun ⟨u, y⟩ => by simp [pull, emb]
          rw [heq]; exact hEaff
        · have heq : pull emb (fun q => q.2.1) = plus (fun q => E q.1) (fun q => q.2) :=
            funext fun ⟨u, y⟩ => by simp [pull, emb, plus]
          rw [heq]; exact .add hEaff (.base _ (Or.inr rfl))
    · cases l0
      · have heq : pull emb (fun q => q.2.2) = fun q => E q.1 := funext fun ⟨u, y⟩ => by simp [pull, emb]
        rw [heq]; exact hEaff
      · exact .base _ (Or.inr (funext fun ⟨u, y⟩ => rfl))
  have hemb_zero : ∀ q : K1Dom × Bool,
      xor (E (emb q).1) (xor (l0 && (emb q).2.1) (l1 && (emb q).2.2)) = false := fun ⟨u, y⟩ => by
    cases l0 <;> cases l1 <;> simp_all [emb]
  have hg1_aff : Aff (kBitInputs k1Inputs) (pull emb (mul L1 R1)) := by
    rcases hfac with hL | hR | hS
    · have hz : pull emb (mul L1 R1) = fun _ => false := funext fun q => by
        simp only [pull, mul, hL]; rw [hemb_zero q]; rfl
      rw [hz]; exact .konst false
    · have hz : pull emb (mul L1 R1) = fun _ => false := funext fun q => by
        simp only [pull, mul, hR]; rw [hemb_zero q]; simp
      rw [hz]; exact .konst false
    · have hz : pull emb (mul L1 R1) = pull emb L1 := funext fun q => by
        have hs := congrFun hS (emb q)
        have hz0 := hemb_zero q
        simp only [plus] at hs
        rw [hz0] at hs
        simp only [pull, mul]
        generalize L1 (emb q) = L at hs ⊢; generalize R1 (emb q) = R at hs ⊢
        revert hs; cases L <;> cases R <;> decide
      rw [hz]; exact affPull hbase hL1
  have hp2 : Program 2 (kBitInputs k1Inputs) (fun f =>
      f = (fun q => xor (ψ0 q.1 && E q.1) (φ0 q.1 && q.2)) ∨
      f = (fun q => xor (ψ1 q.1 && E q.1) (φ1 q.1 && q.2))) := by
    have hpull := programPull tail emb (C := kBitInputs k1Inputs) (by
      rintro f (hf | rfl)
      · exact hbase f hf
      · exact hg1_aff)
    refine decode hpull ?_
    rintro f (rfl | rfl)
    · refine .base _ ⟨_, Or.inl rfl, funext fun ⟨u, y⟩ => ?_⟩
      dsimp only [pull, emb, ψ0, φ0, a', b']
      cases l0 <;> cases l1
      · cases hl with | inl h => cases h | inr h => cases h
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.xor_false]
        exact Bool.xor_comm _ _
      · simp only [↓reduceIte, Bool.false_and, Bool.true_and, Bool.xor_false, Bool.false_xor]
      · simp only [↓reduceIte, Bool.true_and]
        generalize xor u.1.a (xor (da0 && u.2.1) (da1 && u.2.2)) = A'
        generalize xor u.1.b (xor (db0 && u.2.1) (db1 && u.2.2)) = B'
        generalize E u = E'
        cases A' <;> cases B' <;> cases E' <;> cases y <;> rfl
    · refine .base _ ⟨_, Or.inr rfl, funext fun ⟨u, y⟩ => ?_⟩
      dsimp only [pull, emb, ψ1, φ1, c', d']
      cases l0 <;> cases l1
      · cases hl with | inl h => cases h | inr h => cases h
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.xor_false]
        exact Bool.xor_comm _ _
      · simp only [↓reduceIte, Bool.false_and, Bool.true_and, Bool.xor_false, Bool.false_xor]
      · simp only [↓reduceIte, Bool.true_and]
        generalize xor u.1.c (xor (dc0 && u.2.1) (dc1 && u.2.2)) = C'
        generalize xor u.1.d (xor (dd0 && u.2.1) (dd1 && u.2.2)) = D'
        generalize E u = E'
        cases C' <;> cases D' <;> cases E' <;> cases y <;> rfl
  have hsurj : ∀ b0 b1 : Bool, ∃ u : K1Dom, φ0 u = b0 ∧ φ1 u = b1 := fun b0 b1 => by
    cases l0
    · have hl1 : l1 = true := by rcases hl with h | h <;> simp_all
      exact ⟨(⟨b0, false, b1, false⟩, false, false), by simp [φ0, a', b', hl1], by simp [φ1, c', d', hl1]⟩
    · exact ⟨(⟨false, b0, false, b1⟩, false, false), by simp [φ0, a', b'], by simp [φ1, c', d']⟩
  exact two_gate_single_bit_factorization hsurj hp2

private theorem bool_lin2_split (l0 l1 u v a b c d da db dc dd : Bool) :
    xor (u && xor (l1 && xor a da) (l0 && xor b db))
        (v && xor (l1 && xor c dc) (l0 && xor d dd)) =
    xor (xor (l1 && xor (u && a) (v && c)) (l0 && xor (u && b) (v && d)))
        (xor (l1 && xor (u && da) (v && dc)) (l0 && xor (u && db) (v && dd))) := by
  have h1 : ∀ c x y : Bool, (c && xor x y) = xor (c && x) (c && y) := by decide
  have h4 : ∀ x1 y1 x2 y2 : Bool, xor (xor x1 y1) (xor x2 y2) = xor (xor x1 x2) (xor y1 y2) := by decide
  have h2 : ∀ u v l0 l1 x1 x2 x3 x4 : Bool,
      xor (u && xor (l1 && x1) (l0 && x2)) (v && xor (l1 && x3) (l0 && x4)) =
      xor (l1 && xor (u && x1) (v && x3)) (l0 && xor (u && x2) (v && x4)) := by
    intro u v l0 l1 x1 x2 x3 x4
    rw [h1, h1, h1, h1, h4]
    congr 1
    · cases u <;> cases v <;> cases l1 <;> cases x1 <;> cases x3 <;> rfl
    · cases u <;> cases v <;> cases l0 <;> cases x2 <;> cases x4 <;> rfl
  rw [h2, h1 u a da, h1 v c dc, h4 (u && a) (u && da) (v && c) (v && dc),
      h1 l1 (xor (u && a) (v && c)) (xor (u && da) (v && dc)),
      h1 u b db, h1 v d dd, h4 (u && b) (u && db) (v && d) (v && dd),
      h1 l0 (xor (u && b) (v && d)) (xor (u && db) (v && dd)),
      h4]

private def allB1 (g : Bool → Bool) : Bool := g false && g true
private theorem allB1_spec {g : Bool → Bool} (h : allB1 g = true) (b : Bool) : g b = true := by
  cases b <;> simp_all [allB1]

private def checkO07BasisZero (l0 l1 u2 v2 u3 v3 cE dE : Bool) : Bool :=
  if !(l0 || l1) || !(xor (u2 && v3) (v2 && u3)) then true
  else
    let s2 := if l0 then u2 else v2
    let t2 := if l0 then v2 else xor u2 v2
    let x2 := xor (l1 && u2) (l0 && v2)
    let y2 := xor (l1 && v2) (l0 && xor u2 v2)
    let s3 := if l0 then u3 else v3
    let t3 := if l0 then v3 else xor u3 v3
    let x3 := xor (l1 && u3) (l0 && v3)
    let y3 := xor (l1 && v3) (l0 && xor u3 v3)
    let eqAt (a b c d : Bool) : Bool :=
      let ψ2 := if l0 then xor (u2 && a) (v2 && c) else xor (u2 && b) (v2 && d)
      let φ2 := xor (l1 && xor (u2 && a) (v2 && c)) (l0 && xor (u2 && b) (v2 && d))
      let ψ3 := if l0 then xor (u3 && a) (v3 && c) else xor (u3 && b) (v3 && d)
      let φ3 := xor (l1 && xor (u3 && a) (v3 && c)) (l0 && xor (u3 && b) (v3 && d))
      (xor (xor (y2 && cE) (x2 && dE) && ψ2) (xor (s2 && dE) (t2 && cE) && φ2)) ==
      (xor (xor (y3 && cE) (x3 && dE) && ψ3) (xor (s3 && dE) (t3 && cE) && φ3))
    if eqAt true false false false && eqAt false true false false &&
       eqAt false false true false && eqAt false false false true
    then !cE && !dE
    else true

private theorem all_o07_basis_zero_ok :
    (allB1 fun l0 => allB1 fun l1 => allB1 fun u2 => allB1 fun v2 =>
     allB1 fun u3 => allB1 fun v3 => allB1 fun cE => allB1 fun dE =>
       checkO07BasisZero l0 l1 u2 v2 u3 v3 cE dE) = true := by decide

private theorem bool_o07_basis_zero (l0 l1 u2 v2 u3 v3 cE dE : Bool)
    (hl : l0 = true ∨ l1 = true) (hdet : xor (u2 && v3) (v2 && u3) = true) :
    let s_ (u v : Bool) := if l0 then u else v
    let t_ (u v : Bool) := if l0 then v else xor u v
    let x_ (u v : Bool) := xor (l1 && u) (l0 && v)
    let y_ (u v : Bool) := xor (l1 && v) (l0 && xor u v)
    let ΨA (u v : Bool) (a b c d : Bool) := if l0 then xor (u && a) (v && c) else xor (u && b) (v && d)
    let ΦA (u v : Bool) (a b c d : Bool) := xor (l1 && xor (u && a) (v && c)) (l0 && xor (u && b) (v && d))
    let eqAt (a b c d : Bool) : Prop :=
      xor (xor (y_ u2 v2 && cE) (x_ u2 v2 && dE) && ΨA u2 v2 a b c d)
          (xor (s_ u2 v2 && dE) (t_ u2 v2 && cE) && ΦA u2 v2 a b c d) =
      xor (xor (y_ u3 v3 && cE) (x_ u3 v3 && dE) && ΨA u3 v3 a b c d)
          (xor (s_ u3 v3 && dE) (t_ u3 v3 && cE) && ΦA u3 v3 a b c d)
    eqAt true false false false → eqAt false true false false →
    eqAt false false true false → eqAt false false false true →
    cE = false ∧ dE = false := by
  intro s_ t_ x_ y_ ΨA ΦA eqAt h00 h01 h10 h11
  dsimp only [eqAt, s_, t_, x_, y_, ΨA, ΦA] at h00 h01 h10 h11
  have hok := allB1_spec (allB1_spec (allB1_spec (allB1_spec (allB1_spec (allB1_spec
    (allB1_spec (allB1_spec all_o07_basis_zero_ok l0) l1) u2) v2) u3) v3) cE) dE
  have hor : (l0 || l1) = true := by rcases hl with h | h <;> simp [h]
  unfold checkO07BasisZero at hok
  rw [hor, hdet] at hok
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hok
  have h00b : (_ == _) = true := beq_iff_eq.mpr h00
  have h01b : (_ == _) = true := beq_iff_eq.mpr h01
  have h10b : (_ == _) = true := beq_iff_eq.mpr h10
  have h11b : (_ == _) = true := beq_iff_eq.mpr h11
  simp only [h00b, h01b, h10b, h11b, Bool.and_self, ↓reduceIte] at hok
  cases cE <;> cases dE <;> simp_all

private theorem bool_o07_hL (l0 u v a b c d α β E : Bool) :
    xor (u && ((if l0 then xor a (xor (true && α) (false && β))
                else xor b (xor (false && α) (true && β))) && E))
        (v && ((if l0 then xor c (xor (false && α) (true && β))
                else xor d (xor (true && α) (true && β))) && E)) =
    (xor (if l0 then xor (u && a) (v && c) else xor (u && b) (v && d))
         (xor ((if l0 then u else v) && α) ((if l0 then v else xor u v) && β)) && E) := by
  have hdE : ∀ u v X Y E : Bool, xor (u && (X && E)) (v && (Y && E)) = (xor (u && X) (v && Y) && E) := by decide
  rw [hdE]; congr 1
  have hlin : ∀ u v a0 a1 a2 b0 b1 b2 : Bool,
      xor (u && xor a0 (xor a1 a2)) (v && xor b0 (xor b1 b2)) =
      xor (xor (u && a0) (v && b0)) (xor (xor (u && a1) (v && b1)) (xor (u && a2) (v && b2))) := by
    intro u v a0 a1 a2 b0 b1 b2
    have h1 : ∀ c x y : Bool, (c && xor x y) = xor (c && x) (c && y) := by decide
    have h4 : ∀ x1 y1 x2 y2 : Bool, xor (xor x1 y1) (xor x2 y2) = xor (xor x1 x2) (xor y1 y2) := by decide
    rw [h1, h1, h1, h1,
        h4 (u && a0) (xor (u && a1) (u && a2)) (v && b0) (xor (v && b1) (v && b2)),
        h4 (u && a1) (u && a2) (v && b1) (v && b2)]
  cases l0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hlin]; congr 1
    have hb : ∀ u v α β : Bool,
        xor (xor (u && (false && α)) (v && (true && α))) (xor (u && (true && β)) (v && (true && β))) =
        xor (v && α) (xor u v && β) := by decide
    exact hb u v α β
  · simp only [↓reduceIte]
    rw [hlin]; congr 1
    have ha : ∀ u v α β : Bool,
        xor (xor (u && (true && α)) (v && (false && α))) (xor (u && (false && β)) (v && (true && β))) =
        xor (u && α) (v && β) := by decide
    exact ha u v α β

private theorem bool_o07_hR (l0 l1 u v a b c d α β : Bool) :
    xor (u && xor (l1 && xor a (xor (true && α) (false && β)))
                  (l0 && xor b (xor (false && α) (true && β))))
        (v && xor (l1 && xor c (xor (false && α) (true && β)))
                  (l0 && xor d (xor (true && α) (true && β)))) =
    xor (xor (l1 && xor (u && a) (v && c)) (l0 && xor (u && b) (v && d)))
        (xor (xor (l1 && u) (l0 && v) && α) (xor (l1 && v) (l0 && xor u v) && β)) := by
  rw [bool_lin2_split]; congr 1
  have hαβ : ∀ l0 l1 u v α β : Bool,
      xor (l1 && xor (u && xor (true && α) (false && β)) (v && xor (false && α) (true && β)))
          (l0 && xor (u && xor (false && α) (true && β)) (v && xor (true && α) (true && β))) =
      xor (xor (l1 && u) (l0 && v) && α) (xor (l1 && v) (l0 && xor u v) && β) := by decide
  exact hαβ l0 l1 u v α β

/-- Helper: On `O07` (`f4Plane`), every nonzero `y`-factor `E ⊕ l0 y0 ⊕ l1 y1` of `g1` MUST have `E` constant! -/
private theorem o07_factor_must_be_const
    {L1 R1 : Signal Plane2Dom} (hL1 : Aff plane2Inputs L1) (hR1 : Aff plane2Inputs R1)
    (tail : Program 2 (addWire plane2Inputs (mul L1 R1)) (fun f =>
      f = (fun q => xor (xor q.1.1.a (xor (true && q.1.2.1) (false && q.1.2.2)) && q.2.1)
                        (xor q.1.1.b (xor (false && q.1.2.1) (true && q.1.2.2)) && q.2.2)) ∨
      f = (fun q => xor (xor q.1.1.c (xor (false && q.1.2.1) (true && q.1.2.2)) && q.2.1)
                        (xor q.1.1.d (xor (true && q.1.2.1) (true && q.1.2.2)) && q.2.2))))
    (fE : M → Bool) (cE dE l0 l1 : Bool) (hl : l0 = true ∨ l1 = true)
    (hfac :
      (L1 = fun q => xor (xor (fE q.1.1) (xor (cE && q.1.2.1) (dE && q.1.2.2))) (xor (l0 && q.2.1) (l1 && q.2.2))) ∨
      (R1 = fun q => xor (xor (fE q.1.1) (xor (cE && q.1.2.1) (dE && q.1.2.2))) (xor (l0 && q.2.1) (l1 && q.2.2))) ∨
      (plus L1 R1 = fun q => xor (xor (fE q.1.1) (xor (cE && q.1.2.1) (dE && q.1.2.2))) (xor (l0 && q.2.1) (l1 && q.2.2)))) :
    cE = false ∧ dE = false ∧ ∀ A1 A2 : M, fE A1 = fE A2 := by
  obtain ⟨u2, v2, u3, v3, γ2, γ3, p, q, B2, B3, hdet, hp, hq, hB2, hB3, heq2, heq3⟩ :=
    plane2_restrict_factor_factorize hL1 hR1 tail fE cE dE l0 l1 hl hfac
  -- Write `Ψ_k = u_k ψ0 ⊕ v_k ψ1` and `Φ_k = u_k φ0 ⊕ v_k φ1` explicitly for `k ∈ {2, 3}`!
  let ΨA (u v : Bool) (A : M) : Bool :=
    if l0 then xor (u && A.a) (v && A.c) else xor (u && A.b) (v && A.d)
  let ΦA (u v : Bool) (A : M) : Bool :=
    xor (l1 && xor (u && A.a) (v && A.c)) (l0 && xor (u && A.b) (v && A.d))
  let s_ (u v : Bool) : Bool := if l0 then u else v
  let t_ (u v : Bool) : Bool := if l0 then v else xor u v
  let x_ (u v : Bool) : Bool := xor (l1 && u) (l0 && v)
  let y_ (u v : Bool) : Bool := xor (l1 && v) (l0 && xor u v)
  have hre_k : ∀ (u v γ : Bool) (pk Bk : Signal K1Dom),
      Aff k1Inputs pk → Aff k1Inputs Bk →
      (∀ w : K1Dom,
        xor (xor (u && ((if l0 then xor w.1.a (xor (true && w.2.1) (false && w.2.2))
                         else xor w.1.b (xor (false && w.2.1) (true && w.2.2))) &&
                        xor (fE w.1) (xor (cE && w.2.1) (dE && w.2.2))))
                 (v && ((if l0 then xor w.1.c (xor (false && w.2.1) (true && w.2.2))
                         else xor w.1.d (xor (true && w.2.1) (true && w.2.2))) &&
                        xor (fE w.1) (xor (cE && w.2.1) (dE && w.2.2))))) (Bk w) =
        (pk w && xor (xor (u && xor (l1 && xor w.1.a (xor (true && w.2.1) (false && w.2.2)))
                                    (l0 && xor w.1.b (xor (false && w.2.1) (true && w.2.2))))
                          (v && xor (l1 && xor w.1.c (xor (false && w.2.1) (true && w.2.2)))
                                    (l0 && xor w.1.d (xor (true && w.2.1) (true && w.2.2))))) γ)) →
      ∀ A1 A2 : M,
        (xor (y_ u v && s_ u v) (x_ u v && t_ u v) && xor (fE A1) (fE A2)) =
        xor (xor (y_ u v && cE) (x_ u v && dE) && xor (ΨA u v A1) (ΨA u v A2))
            (xor (s_ u v && dE) (t_ u v && cE) && xor (ΦA u v A1) (ΦA u v A2)) := by
    intro u v γ pk Bk hpk hBk hk
    have hmatch : ∀ w : K1Dom,
        xor ((xor (ΨA u v w.1) (xor (s_ u v && w.2.1) (t_ u v && w.2.2))) &&
             (xor (fE w.1) (xor (cE && w.2.1) (dE && w.2.2)))) (Bk w) =
        (pk w && xor (xor (ΦA u v w.1) (xor (x_ u v && w.2.1) (y_ u v && w.2.2))) γ) := fun ⟨A, α, β⟩ => by
      have h1 := hk (A, α, β)
      rw [← bool_o07_hL l0 u v A.a A.b A.c A.d α β (xor (fE A) (xor (cE && α) (dE && β))),
          ← bool_o07_hR l0 l1 u v A.a A.b A.c A.d α β]
      exact h1
    obtain ⟨_, _, _, _, _, _, _, hmaster⟩ := k1_bilinear_master_eq hpk hBk hmatch
    exact hmaster
  have hm2 := hre_k u2 v2 γ2 p B2 hp hB2 heq2
  have hm3 := hre_k u3 v3 γ3 q B3 hq hB3 heq3
  have hdet_o07 : ∀ u v : Bool, (u = true ∨ v = true) →
      xor (y_ u v && s_ u v) (x_ u v && t_ u v) = true := by
    intro u v huv; dsimp only [s_, t_, x_, y_]
    revert hl huv; cases l0 <;> cases l1 <;> cases u <;> cases v <;> decide
  have huv2 : u2 = true ∨ v2 = true := by revert hdet; cases u2 <;> cases v2 <;> cases u3 <;> cases v3 <;> decide
  have huv3 : u3 = true ∨ v3 = true := by revert hdet; cases u2 <;> cases v2 <;> cases u3 <;> cases v3 <;> decide
  have hd2 := hdet_o07 u2 v2 huv2
  have hd3 := hdet_o07 u3 v3 huv3
  have hcd0 : cE = false ∧ dE = false := by
    let Z : M := ⟨false, false, false, false⟩
    have hzero : ∀ A : M,
        xor (xor (y_ u2 v2 && cE) (x_ u2 v2 && dE) && ΨA u2 v2 A)
            (xor (s_ u2 v2 && dE) (t_ u2 v2 && cE) && ΦA u2 v2 A) =
        xor (xor (y_ u3 v3 && cE) (x_ u3 v3 && dE) && ΨA u3 v3 A)
            (xor (s_ u3 v3 && dE) (t_ u3 v3 && cE) && ΦA u3 v3 A) := fun A => by
      have e2 := hm2 A Z; have e3 := hm3 A Z
      rw [hd2, Bool.true_and] at e2; rw [hd3, Bool.true_and] at e3
      have hzΨ : ∀ u v, ΨA u v Z = false := fun u v => by cases l0 <;> cases u <;> cases v <;> rfl
      have hzΦ : ∀ u v, ΦA u v Z = false := fun u v => by cases l0 <;> cases l1 <;> cases u <;> cases v <;> rfl
      simp only [hzΨ, hzΦ, Bool.xor_false] at e2 e3
      exact e2.symm.trans e3
    exact bool_o07_basis_zero l0 l1 u2 v2 u3 v3 cE dE hl hdet
      (hzero ⟨true,  false, false, false⟩) (hzero ⟨false, true,  false, false⟩)
      (hzero ⟨false, false, true,  false⟩) (hzero ⟨false, false, false, true⟩)
  obtain ⟨hc0, hd0⟩ := hcd0
  refine ⟨hc0, hd0, fun A1 A2 => ?_⟩
  have e2 := hm2 A1 A2
  rw [hd2, hc0, hd0] at e2
  simp only [Bool.true_and, Bool.and_false, Bool.xor_false, Bool.false_and] at e2
  cases h1 : fE A1 <;> cases h2 : fE A2 <;> simp [h1, h2] at e2 ⊢

/-- **Pure-Algebra `O07` (`f4Plane`) Oracle-`A` `4`-Gate Lower Bound (`o07_oracleA_lower_4`):**
    Even with an arbitrary Boolean oracle of all 4 entries of `A`, computing `(A ⊕ Δ) y`
    on `f4Plane` requires `4` unrestricted AND gates! -/
theorem o07_oracleA_lower_4 {k : Nat}
    (p : Program k (oracleABlockInputs f4Plane) (oracleABlockOutputs f4Plane)) :
    4 ≤ k := by
  by_cases hge : 4 ≤ k
  · exact hge
  · exfalso
    let p3 : Program 3 (oracleABlockInputs f4Plane) (oracleABlockOutputs f4Plane) :=
      program_pad (by omega : k ≤ 3) p
    let emb : Plane2Dom → OracleABlockDom f4Plane := fun ⟨⟨A, α, β⟩, y0, y1⟩ =>
      ⟨A, ⟨α, β, β, xor α β⟩, by simp [f4Plane]; cases α <;> cases β <;> rfl, y0, y1⟩
    have hp3 : Program 3 plane2Inputs (fun f =>
        f = (fun q => xor (xor q.1.1.a (xor (true && q.1.2.1) (false && q.1.2.2)) && q.2.1)
                          (xor q.1.1.b (xor (false && q.1.2.1) (true && q.1.2.2)) && q.2.2)) ∨
        f = (fun q => xor (xor q.1.1.c (xor (false && q.1.2.1) (true && q.1.2.2)) && q.2.1)
                          (xor q.1.1.d (xor (true && q.1.2.1) (true && q.1.2.2)) && q.2.2))) := by
      have hpull := programPull p3 emb (C := plane2Inputs) (by
        rintro f (⟨φ, rfl⟩ | hΔ | rfl | rfl)
        · exact .base _ (Or.inl ⟨fun u => φ u.1, Or.inl ⟨φ, rfl⟩, rfl⟩)
        · rcases hΔ with rfl | rfl | rfl | rfl
          · exact .base _ (Or.inl ⟨fun u => u.2.1, Or.inr (Or.inl rfl), rfl⟩)
          · exact .base _ (Or.inl ⟨fun u => u.2.2, Or.inr (Or.inr rfl), rfl⟩)
          · exact .base _ (Or.inl ⟨fun u => u.2.2, Or.inr (Or.inr rfl), rfl⟩)
          · exact .add (.base _ (Or.inl ⟨fun u => u.2.1, Or.inr (Or.inl rfl), rfl⟩))
                       (.base _ (Or.inl ⟨fun u => u.2.2, Or.inr (Or.inr rfl), rfl⟩))
        · exact .base _ (Or.inr (Or.inl rfl))
        · exact .base _ (Or.inr (Or.inr rfl)))
      refine decode hpull ?_
      rintro f (rfl | rfl)
      · exact .base _ ⟨_, Or.inl rfl, funext fun ⟨⟨A, α, β⟩, y0, y1⟩ => by simp [pull, emb, addM]⟩
      · exact .base _ ⟨_, Or.inr rfl, funext fun ⟨⟨A, α, β⟩, y0, y1⟩ => by simp [pull, emb, addM]⟩
    -- Unwrap gate 1: `g1 = L1 * R1`
    cases hp3 with
    | @gate _ _ _ L1 R1 hL1 hR1 tail =>
      obtain ⟨f1, c1, d1, l01, l11, rfl⟩ := aff_plane2_decomp hL1
      obtain ⟨f2, c2, d2, l02, l12, rfl⟩ := aff_plane2_decomp hR1
      let L1' : Signal Plane2Dom := fun q =>
        xor (xor (f1 q.1.1) (xor (c1 && q.1.2.1) (d1 && q.1.2.2))) (xor (l01 && q.2.1) (l11 && q.2.2))
      let R1' : Signal Plane2Dom := fun q =>
        xor (xor (f2 q.1.1) (xor (c2 && q.1.2.1) (d2 && q.1.2.2))) (xor (l02 && q.2.1) (l12 && q.2.2))
      have hinv_beta : ∀ (a1 b1 c1 d1 a2 b2 c2 d2 x1 x2 : Bool),
          (a1, xor b1 x1, xor c1 x1, xor d1 x1) = (a2, xor b2 x2, xor c2 x2, xor d2 x2) →
          (a1, xor b1 c1, xor c1 d1) = (a2, xor b2 c2, xor c2 d2) := by
        intro a1 b1 c1 d1 a2 b2 c2 d2 x1 x2 h
        have ha : a1 = a2 := congrArg Prod.fst h
        have hb : xor b1 x1 = xor b2 x2 := congrArg (fun p => p.2.1) h
        have hc : xor c1 x1 = xor c2 x2 := congrArg (fun p => p.2.2.1) h
        have hd : xor d1 x1 = xor d2 x2 := congrArg (fun p => p.2.2.2) h
        have hbc : xor b1 c1 = xor b2 c2 := by
          revert hb hc; cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> cases x1 <;> cases x2 <;> decide
        have hcd : xor c1 d1 = xor c2 d2 := by
          revert hc hd; cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;> cases x1 <;> cases x2 <;> decide
        rw [ha, hbc, hcd]
      have hinv_alpha : ∀ (a1 b1 c1 d1 a2 b2 c2 d2 x1 x2 : Bool),
          (xor a1 x1, b1, c1, xor d1 x1) = (xor a2 x2, b2, c2, xor d2 x2) →
          (b1, c1, xor a1 d1) = (b2, c2, xor a2 d2) := by
        intro a1 b1 c1 d1 a2 b2 c2 d2 x1 x2 h
        have ha : xor a1 x1 = xor a2 x2 := congrArg Prod.fst h
        have hb : b1 = b2 := congrArg (fun p => p.2.1) h
        have hc : c1 = c2 := congrArg (fun p => p.2.2.1) h
        have hd : xor d1 x1 = xor d2 x2 := congrArg (fun p => p.2.2.2) h
        have had : xor a1 d1 = xor a2 d2 := by
          revert ha hd; cases a1 <;> cases a2 <;> cases d1 <;> cases d2 <;> cases x1 <;> cases x2 <;> decide
        rw [hb, hc, had]
      -- Helper for Case A (`(l0, l1) = (false, false)`): kills ANY factor `L1'`, `R1'`, or `L1' ⊕ R1'`!
      have hCaseA : ∀ (fA : M → Bool) (cA dA : Bool),
          (L1' = fun q => xor (fA q.1.1) (xor (cA && q.1.2.1) (dA && q.1.2.2))) ∨
          (R1' = fun q => xor (fA q.1.1) (xor (cA && q.1.2.1) (dA && q.1.2.2))) ∨
          (plus L1' R1' = fun q => xor (fA q.1.1) (xor (cA && q.1.2.1) (dA && q.1.2.2))) →
          False := by
        intro fA cA dA hfacA
        cases cA <;> cases dA
        · -- Pure `oracle(A)` -> Lemma 5.4!
          have hfacA' : (L1' = fun q => fA q.1.1) ∨ (R1' = fun q => fA q.1.1) ∨ (plus L1' R1' = fun q => fA q.1.1) := by
            simpa using hfacA
          exact plane2_g1_pure_A_impossible hL1 hR1 tail fA hfacA'
        · -- `cA = false, dA = true`: set `α = false, β = fA A` -> `(a, b ⊕ c, c ⊕ d)` invariant (`8 ≥ 5` values)!
          let embA : M × Bool × Bool → Plane2Dom := fun ⟨A, y0, y1⟩ => ((A, false, fA A), y0, y1)
          have hbaseA : ∀ g, plane2Inputs g → Aff (ora2Inputs M) (pull embA g) := by
            rintro g (⟨g0, hg0, rfl⟩ | rfl | rfl)
            · rcases hg0 with ⟨φ, rfl⟩ | rfl | rfl
              · exact .base _ (Or.inl ⟨φ, rfl⟩)
              · exact .konst false
              · exact .base _ (Or.inl ⟨fA, rfl⟩)
            · exact .base _ (Or.inr (Or.inl rfl))
            · exact .base _ (Or.inr (Or.inr rfl))
          have hg1A : Aff (ora2Inputs M) (pull embA (mul L1' R1')) := by
            rcases hfacA with h1' | h2' | hS'
            · have hz : pull embA (mul L1' R1') = fun _ => false := funext fun ⟨A, y0, y1⟩ => by
                simp only [pull, embA, mul, h1']; cases fA A <;> rfl
              rw [hz]; exact .konst false
            · have hz : pull embA (mul L1' R1') = fun _ => false := funext fun ⟨A, y0, y1⟩ => by
                simp only [pull, embA, mul, h2']; cases fA A <;> simp
              rw [hz]; exact .konst false
            · have hz : pull embA (mul L1' R1') = pull embA L1' := funext fun ⟨A, y0, y1⟩ => by
                have hs := congrFun hS' ((A, false, fA A), y0, y1)
                simp only [plus, Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_self] at hs
                simp only [pull, embA, mul]
                generalize L1' ((A, false, fA A), y0, y1) = X at hs ⊢
                generalize R1' ((A, false, fA A), y0, y1) = Y at hs ⊢
                revert hs; cases X <;> cases Y <;> decide
              rw [hz]; exact affPull hbaseA hL1
          have hp2 : Program 2 (ora2Inputs M) (fun g =>
              g = (fun q => xor (q.1.a && q.2.1) (xor q.1.b (fA q.1) && q.2.2)) ∨
              g = (fun q => xor (xor q.1.c (fA q.1) && q.2.1) (xor q.1.d (fA q.1) && q.2.2))) := by
            have hp' := programPull tail embA (C := ora2Inputs M) (by
              rintro g (hg | rfl)
              · exact hbaseA g hg
              · exact hg1A)
            refine decode hp' ?_
            rintro g (rfl | rfl)
            · exact .base _ ⟨_, Or.inl rfl, funext fun ⟨A, y0, y1⟩ => by simp [pull, embA]⟩
            · exact .base _ ⟨_, Or.inr rfl, funext fun ⟨A, y0, y1⟩ => by simp [pull, embA]⟩
          let pts : Fin 5 → M := fun i => match i.val with
            | 0 => ⟨false, false, false, false⟩
            | 1 => ⟨true,  false, false, false⟩
            | 2 => ⟨false, true,  false, false⟩
            | 3 => ⟨false, false, false, true⟩
            | _ => ⟨true,  true,  false, false⟩
          exact two_gate_oracle_no_5_values
            (a := fun A => A.a) (b := fun A => xor A.b (fA A))
            (c := fun A => xor A.c (fA A)) (d := fun A => xor A.d (fA A))
            hp2 pts (fun i j hne heq => by
              have htrip := hinv_beta (pts i).a (pts i).b (pts i).c (pts i).d
                (pts j).a (pts j).b (pts j).c (pts j).d (fA (pts i)) (fA (pts j)) heq
              have h5 : ∀ i j : Fin 5, i ≠ j →
                  ((pts i).a, xor (pts i).b (pts i).c, xor (pts i).c (pts i).d) ≠
                  ((pts j).a, xor (pts j).b (pts j).c, xor (pts j).c (pts j).d) := by decide
              exact h5 i j hne htrip)
        · -- `cA = true, dA = false`: set `α = fA A, β = false` -> `(b, c, a ⊕ d)` invariant (`8 ≥ 5` values)!
          let embA : M × Bool × Bool → Plane2Dom := fun ⟨A, y0, y1⟩ => ((A, fA A, false), y0, y1)
          have hbaseA : ∀ g, plane2Inputs g → Aff (ora2Inputs M) (pull embA g) := by
            rintro g (⟨g0, hg0, rfl⟩ | rfl | rfl)
            · rcases hg0 with ⟨φ, rfl⟩ | rfl | rfl
              · exact .base _ (Or.inl ⟨φ, rfl⟩)
              · exact .base _ (Or.inl ⟨fA, rfl⟩)
              · exact .konst false
            · exact .base _ (Or.inr (Or.inl rfl))
            · exact .base _ (Or.inr (Or.inr rfl))
          have hg1A : Aff (ora2Inputs M) (pull embA (mul L1' R1')) := by
            rcases hfacA with h1' | h2' | hS'
            · have hz : pull embA (mul L1' R1') = fun _ => false := funext fun ⟨A, y0, y1⟩ => by
                simp only [pull, embA, mul, h1']; cases fA A <;> rfl
              rw [hz]; exact .konst false
            · have hz : pull embA (mul L1' R1') = fun _ => false := funext fun ⟨A, y0, y1⟩ => by
                simp only [pull, embA, mul, h2']; cases fA A <;> simp
              rw [hz]; exact .konst false
            · have hz : pull embA (mul L1' R1') = pull embA L1' := funext fun ⟨A, y0, y1⟩ => by
                have hs := congrFun hS' ((A, fA A, false), y0, y1)
                simp only [plus, Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_self] at hs
                simp only [pull, embA, mul]
                generalize L1' ((A, fA A, false), y0, y1) = X at hs ⊢
                generalize R1' ((A, fA A, false), y0, y1) = Y at hs ⊢
                revert hs; cases X <;> cases Y <;> decide
              rw [hz]; exact affPull hbaseA hL1
          have hp2 : Program 2 (ora2Inputs M) (fun g =>
              g = (fun q => xor (xor q.1.a (fA q.1) && q.2.1) (q.1.b && q.2.2)) ∨
              g = (fun q => xor (q.1.c && q.2.1) (xor q.1.d (fA q.1) && q.2.2))) := by
            have hp' := programPull tail embA (C := ora2Inputs M) (by
              rintro g (hg | rfl)
              · exact hbaseA g hg
              · exact hg1A)
            refine decode hp' ?_
            rintro g (rfl | rfl)
            · exact .base _ ⟨_, Or.inl rfl, funext fun ⟨A, y0, y1⟩ => by simp [pull, embA]⟩
            · exact .base _ ⟨_, Or.inr rfl, funext fun ⟨A, y0, y1⟩ => by simp [pull, embA]⟩
          let pts : Fin 5 → M := fun i => match i.val with
            | 0 => ⟨false, false, false, false⟩
            | 1 => ⟨false, true,  false, false⟩
            | 2 => ⟨false, false, true,  false⟩
            | 3 => ⟨true,  false, false, false⟩
            | _ => ⟨false, true,  true,  false⟩
          exact two_gate_oracle_no_5_values
            (a := fun A => xor A.a (fA A)) (b := fun A => A.b)
            (c := fun A => A.c) (d := fun A => xor A.d (fA A))
            hp2 pts (fun i j hne heq => by
              have htrip := hinv_alpha (pts i).a (pts i).b (pts i).c (pts i).d
                (pts j).a (pts j).b (pts j).c (pts j).d (fA (pts i)) (fA (pts j)) heq
              have h5 : ∀ i j : Fin 5, i ≠ j →
                  ((pts i).b, (pts i).c, xor (pts i).a (pts i).d) ≠
                  ((pts j).b, (pts j).c, xor (pts j).a (pts j).d) := by decide
              exact h5 i j hne htrip)
        · -- `cA = true, dA = true`: set `α = false, β = fA A` (same `(a, b ⊕ c, c ⊕ d)` invariant!)
          let embA : M × Bool × Bool → Plane2Dom := fun ⟨A, y0, y1⟩ => ((A, false, fA A), y0, y1)
          have hbaseA : ∀ g, plane2Inputs g → Aff (ora2Inputs M) (pull embA g) := by
            rintro g (⟨g0, hg0, rfl⟩ | rfl | rfl)
            · rcases hg0 with ⟨φ, rfl⟩ | rfl | rfl
              · exact .base _ (Or.inl ⟨φ, rfl⟩)
              · exact .konst false
              · exact .base _ (Or.inl ⟨fA, rfl⟩)
            · exact .base _ (Or.inr (Or.inl rfl))
            · exact .base _ (Or.inr (Or.inr rfl))
          have hg1A : Aff (ora2Inputs M) (pull embA (mul L1' R1')) := by
            rcases hfacA with h1' | h2' | hS'
            · have hz : pull embA (mul L1' R1') = fun _ => false := funext fun ⟨A, y0, y1⟩ => by
                simp only [pull, embA, mul, h1']; cases fA A <;> rfl
              rw [hz]; exact .konst false
            · have hz : pull embA (mul L1' R1') = fun _ => false := funext fun ⟨A, y0, y1⟩ => by
                simp only [pull, embA, mul, h2']; cases fA A <;> simp
              rw [hz]; exact .konst false
            · have hz : pull embA (mul L1' R1') = pull embA L1' := funext fun ⟨A, y0, y1⟩ => by
                have hs := congrFun hS' ((A, false, fA A), y0, y1)
                simp only [plus, Bool.and_false, Bool.true_and, Bool.false_xor, Bool.xor_self] at hs
                simp only [pull, embA, mul]
                generalize L1' ((A, false, fA A), y0, y1) = X at hs ⊢
                generalize R1' ((A, false, fA A), y0, y1) = Y at hs ⊢
                revert hs; cases X <;> cases Y <;> decide
              rw [hz]; exact affPull hbaseA hL1
          have hp2 : Program 2 (ora2Inputs M) (fun g =>
              g = (fun q => xor (q.1.a && q.2.1) (xor q.1.b (fA q.1) && q.2.2)) ∨
              g = (fun q => xor (xor q.1.c (fA q.1) && q.2.1) (xor q.1.d (fA q.1) && q.2.2))) := by
            have hp' := programPull tail embA (C := ora2Inputs M) (by
              rintro g (hg | rfl)
              · exact hbaseA g hg
              · exact hg1A)
            refine decode hp' ?_
            rintro g (rfl | rfl)
            · exact .base _ ⟨_, Or.inl rfl, funext fun ⟨A, y0, y1⟩ => by simp [pull, embA]⟩
            · exact .base _ ⟨_, Or.inr rfl, funext fun ⟨A, y0, y1⟩ => by simp [pull, embA]⟩
          let pts : Fin 5 → M := fun i => match i.val with
            | 0 => ⟨false, false, false, false⟩
            | 1 => ⟨true,  false, false, false⟩
            | 2 => ⟨false, true,  false, false⟩
            | 3 => ⟨false, false, false, true⟩
            | _ => ⟨true,  true,  false, false⟩
          exact two_gate_oracle_no_5_values
            (a := fun A => A.a) (b := fun A => xor A.b (fA A))
            (c := fun A => xor A.c (fA A)) (d := fun A => xor A.d (fA A))
            hp2 pts (fun i j hne heq => by
              have htrip := hinv_beta (pts i).a (pts i).b (pts i).c (pts i).d
                (pts j).a (pts j).b (pts j).c (pts j).d (fA (pts i)) (fA (pts j)) heq
              have h5 : ∀ i j : Fin 5, i ≠ j →
                  ((pts i).a, xor (pts i).b (pts i).c, xor (pts i).c (pts i).d) ≠
                  ((pts j).a, xor (pts j).b (pts j).c, xor (pts j).c (pts j).d) := by decide
              exact h5 i j hne htrip)
      -- Now split on whether `L1` or `R1` has `(l0, l1) = (false, false)`:
      by_cases hl1 : l01 = true ∨ l11 = true
      · by_cases hl2 : l02 = true ∨ l12 = true
        · -- BOTH `L1` and `R1` have nonzero `y`-parts -> BOTH have constant `E` -> `g1` depends ONLY on `(y0, y1)` -> Lemma 5.3!
          obtain ⟨hc1, hd1, hf1⟩ := o07_factor_must_be_const hL1 hR1 tail f1 c1 d1 l01 l11 hl1 (Or.inl rfl)
          obtain ⟨hc2, hd2, hf2⟩ := o07_factor_must_be_const hL1 hR1 tail f2 c2 d2 l02 l12 hl2 (Or.inr (Or.inl rfl))
          exact plane2_g1_pure_y_impossible
            (da0 := true) (da1 := false) (db0 := false) (db1 := true)
            (dc0 := false) (dc1 := true) (dd0 := true) (dd1 := true)
            (by decide)
            (fun u1 u2 y0 y1 => by
              simp only [mul, hc1, hd1, hc2, hd2, Bool.false_and, Bool.xor_false, hf1 u1.1 u2.1, hf2 u1.1 u2.1])
            tail
        · have hl02 : l02 = false := by cases l02 <;> simp_all
          have hl12 : l12 = false := by cases l12 <;> simp_all
          exact hCaseA f2 c2 d2 (Or.inr (Or.inl (funext fun q => by simp [R1', hl02, hl12])))
      · have hl01 : l01 = false := by cases l01 <;> simp_all
        have hl11 : l11 = false := by cases l11 <;> simp_all
        exact hCaseA f1 c1 d1 (Or.inl (funext fun q => by simp [L1', hl01, hl11]))

/-! ### 5C. Pure-Algebra `4`-Gate Lower Bound on `O05` (`o05Plane`) -/

private theorem bool_o05_hL (l0 u v a b c d α β E : Bool) :
    xor (u && ((if l0 then xor a (xor (true && α) (false && β))
                else xor b (xor (false && α) (true && β))) && E))
        (v && ((if l0 then xor c (xor (false && α) (false && β))
                else xor d (xor (true && α) (false && β))) && E)) =
    (xor (if l0 then xor (u && a) (v && c) else xor (u && b) (v && d))
         (xor ((if l0 then u else v) && α) ((if l0 then false else u) && β)) && E) := by
  have hdE : ∀ u v X Y E : Bool, xor (u && (X && E)) (v && (Y && E)) = (xor (u && X) (v && Y) && E) := by decide
  rw [hdE]; congr 1
  have hlin : ∀ u v a0 a1 a2 b0 b1 b2 : Bool,
      xor (u && xor a0 (xor a1 a2)) (v && xor b0 (xor b1 b2)) =
      xor (xor (u && a0) (v && b0)) (xor (xor (u && a1) (v && b1)) (xor (u && a2) (v && b2))) := by
    intro u v a0 a1 a2 b0 b1 b2
    have h1 : ∀ c x y : Bool, (c && xor x y) = xor (c && x) (c && y) := by decide
    have h4 : ∀ x1 y1 x2 y2 : Bool, xor (xor x1 y1) (xor x2 y2) = xor (xor x1 x2) (xor y1 y2) := by decide
    rw [h1, h1, h1, h1,
        h4 (u && a0) (xor (u && a1) (u && a2)) (v && b0) (xor (v && b1) (v && b2)),
        h4 (u && a1) (u && a2) (v && b1) (v && b2)]
  cases l0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hlin]; congr 1
    have hb : ∀ u v α β : Bool,
        xor (xor (u && (false && α)) (v && (true && α))) (xor (u && (true && β)) (v && (false && β))) =
        xor (v && α) (u && β) := by decide
    exact hb u v α β
  · simp only [↓reduceIte]
    rw [hlin]; congr 1
    have ha : ∀ u v α β : Bool,
        xor (xor (u && (true && α)) (v && (false && α))) (xor (u && (false && β)) (v && (false && β))) =
        xor (u && α) (false && β) := by decide
    exact ha u v α β

private theorem bool_o05_hR (l0 l1 u v a b c d α β : Bool) :
    xor (u && xor (l1 && xor a (xor (true && α) (false && β)))
                  (l0 && xor b (xor (false && α) (true && β))))
        (v && xor (l1 && xor c (xor (false && α) (false && β)))
                  (l0 && xor d (xor (true && α) (false && β)))) =
    xor (xor (l1 && xor (u && a) (v && c)) (l0 && xor (u && b) (v && d)))
        (xor (xor (l1 && u) (l0 && v) && α) ((l0 && u) && β)) := by
  rw [bool_lin2_split]; congr 1
  have hαβ : ∀ l0 l1 u v α β : Bool,
      xor (l1 && xor (u && xor (true && α) (false && β)) (v && xor (false && α) (false && β)))
          (l0 && xor (u && xor (false && α) (true && β)) (v && xor (true && α) (false && β))) =
      xor (xor (l1 && u) (l0 && v) && α) ((l0 && u) && β) := by decide
  exact hαβ l0 l1 u v α β

private def checkO05BothUZero (l0 l1 v2 v3 cE dE : Bool) : Bool :=
  if !(l0 || l1) || (v2 == v3) then true
  else
    let s2 := if l0 then true else v2
    let t2 := if l0 then false else true
    let x2 := xor (l1 && true) (l0 && v2)
    let y2 := l0
    let s3 := if l0 then true else v3
    let t3 := if l0 then false else true
    let x3 := xor (l1 && true) (l0 && v3)
    let y3 := l0
    let eqAt (a b c d : Bool) : Bool :=
      let ψ2 := if l0 then xor a (v2 && c) else xor b (v2 && d)
      let φ2 := xor (l1 && xor a (v2 && c)) (l0 && xor b (v2 && d))
      let ψ3 := if l0 then xor a (v3 && c) else xor b (v3 && d)
      let φ3 := xor (l1 && xor a (v3 && c)) (l0 && xor b (v3 && d))
      (xor (xor (y2 && cE) (x2 && dE) && ψ2) (xor (s2 && dE) (t2 && cE) && φ2)) ==
      (xor (xor (y3 && cE) (x3 && dE) && ψ3) (xor (s3 && dE) (t3 && cE) && φ3))
    if eqAt true false false false && eqAt false true false false &&
       eqAt false false true false && eqAt false false false true
    then !cE && !dE
    else true

private theorem all_o05_both_u_zero_ok :
    (allB1 fun l0 => allB1 fun l1 => allB1 fun v2 => allB1 fun v3 =>
     allB1 fun cE => allB1 fun dE =>
       checkO05BothUZero l0 l1 v2 v3 cE dE) = true := by decide

private theorem bool_o05_both_u_zero (l0 l1 v2 v3 cE dE : Bool)
    (hl : l0 = true ∨ l1 = true) (hvne : v2 ≠ v3) :
    let s2 := if l0 then true else v2
    let t2 := if l0 then false else true
    let x2 := xor (l1 && true) (l0 && v2)
    let y2 := l0
    let s3 := if l0 then true else v3
    let t3 := if l0 then false else true
    let x3 := xor (l1 && true) (l0 && v3)
    let y3 := l0
    let eqAt (a b c d : Bool) : Prop :=
      xor (xor (y2 && cE) (x2 && dE) && (if l0 then xor a (v2 && c) else xor b (v2 && d)))
          (xor (s2 && dE) (t2 && cE) && xor (l1 && xor a (v2 && c)) (l0 && xor b (v2 && d))) =
      xor (xor (y3 && cE) (x3 && dE) && (if l0 then xor a (v3 && c) else xor b (v3 && d)))
          (xor (s3 && dE) (t3 && cE) && xor (l1 && xor a (v3 && c)) (l0 && xor b (v3 && d)))
    eqAt true false false false → eqAt false true false false →
    eqAt false false true false → eqAt false false false true →
    cE = false ∧ dE = false := by
  intro s2 t2 x2 y2 s3 t3 x3 y3 eqAt h00 h01 h10 h11
  dsimp only [eqAt, s2, t2, x2, y2, s3, t3, x3, y3] at h00 h01 h10 h11
  have hok := allB1_spec (allB1_spec (allB1_spec (allB1_spec (allB1_spec
    (allB1_spec all_o05_both_u_zero_ok l0) l1) v2) v3) cE) dE
  have hor : (l0 || l1) = true := by rcases hl with h | h <;> simp [h]
  have hneq : (v2 == v3) = false := by cases hv2 : v2 <;> cases hv3 : v3 <;> simp_all
  unfold checkO05BothUZero at hok
  rw [hor, hneq] at hok
  simp only [Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hok
  have h00b : (_ == _) = true := beq_iff_eq.mpr h00
  have h01b : (_ == _) = true := beq_iff_eq.mpr h01
  have h10b : (_ == _) = true := beq_iff_eq.mpr h10
  have h11b : (_ == _) = true := beq_iff_eq.mpr h11
  simp only [h00b, h01b, h10b, h11b, Bool.and_self, ↓reduceIte] at hok
  cases cE <;> cases dE <;> simp_all

/-- **Pure-Algebra `O05` Factor Classification (`o05_factor_classify`):**
    On `o05Plane`, for ANY nonzero `y`-factor `E ⊕ l0 y0 ⊕ l1 y1` of `g1`:
    * If `l0 = false` (`λ = (0, 1)`): `E` MUST BE CONSTANT (`cE = dE = false` and `fE A1 = fE A2`)!
    * If `l0 = true` (`λ ∈ {(1, 0), (1, 1)}`): `dE = false` AND `∃ w : Bool, ∀ A1 A2, fE A1 ⊕ fE A2 = cE && ((A1.a ⊕ A2.a) ⊕ w && (A1.c ⊕ A2.c))`! -/
private theorem o05_factor_classify
    {L1 R1 : Signal Plane2Dom} (hL1 : Aff plane2Inputs L1) (hR1 : Aff plane2Inputs R1)
    (tail : Program 2 (addWire plane2Inputs (mul L1 R1)) (fun f =>
      f = (fun q => xor (xor q.1.1.a (xor (true && q.1.2.1) (false && q.1.2.2)) && q.2.1)
                        (xor q.1.1.b (xor (false && q.1.2.1) (true && q.1.2.2)) && q.2.2)) ∨
      f = (fun q => xor (xor q.1.1.c (xor (false && q.1.2.1) (false && q.1.2.2)) && q.2.1)
                        (xor q.1.1.d (xor (true && q.1.2.1) (false && q.1.2.2)) && q.2.2))))
    (fE : M → Bool) (cE dE l0 l1 : Bool) (hl : l0 = true ∨ l1 = true)
    (hfac :
      (L1 = fun q => xor (xor (fE q.1.1) (xor (cE && q.1.2.1) (dE && q.1.2.2))) (xor (l0 && q.2.1) (l1 && q.2.2))) ∨
      (R1 = fun q => xor (xor (fE q.1.1) (xor (cE && q.1.2.1) (dE && q.1.2.2))) (xor (l0 && q.2.1) (l1 && q.2.2))) ∨
      (plus L1 R1 = fun q => xor (xor (fE q.1.1) (xor (cE && q.1.2.1) (dE && q.1.2.2))) (xor (l0 && q.2.1) (l1 && q.2.2)))) :
    (l0 = false → cE = false ∧ dE = false ∧ ∀ A1 A2 : M, fE A1 = fE A2) ∧
    (l0 = true → dE = false ∧ ∃ w : Bool, ∀ A1 A2 : M,
      xor (fE A1) (fE A2) = (cE && xor (xor A1.a A2.a) (w && xor A1.c A2.c))) := by
  obtain ⟨u2, v2, u3, v3, γ2, γ3, p, q, B2, B3, hdet, hp, hq, hB2, hB3, heq2, heq3⟩ :=
    plane2_restrict_factor_factorize hL1 hR1 tail fE cE dE l0 l1 hl hfac
  let ΨA (u v : Bool) (A : M) : Bool :=
    if l0 then xor (u && A.a) (v && A.c) else xor (u && A.b) (v && A.d)
  let ΦA (u v : Bool) (A : M) : Bool :=
    xor (l1 && xor (u && A.a) (v && A.c)) (l0 && xor (u && A.b) (v && A.d))
  let s_ (u v : Bool) : Bool := if l0 then u else v
  let t_ (u _ : Bool) : Bool := if l0 then false else u
  let x_ (u v : Bool) : Bool := xor (l1 && u) (l0 && v)
  let y_ (u _ : Bool) : Bool := l0 && u
  -- Apply `k1_bilinear_master_eq` uniformly to any `(u, v, γ, pk, Bk)`!
  have hbil : ∀ (u v γ : Bool) (pk Bk : Signal K1Dom),
      Aff k1Inputs pk → Aff k1Inputs Bk →
      (∀ w : K1Dom,
        xor (xor (u && ((if l0 then xor w.1.a (xor (true && w.2.1) (false && w.2.2))
                         else xor w.1.b (xor (false && w.2.1) (true && w.2.2))) &&
                        xor (fE w.1) (xor (cE && w.2.1) (dE && w.2.2))))
                 (v && ((if l0 then xor w.1.c (xor (false && w.2.1) (false && w.2.2))
                         else xor w.1.d (xor (true && w.2.1) (false && w.2.2))) &&
                        xor (fE w.1) (xor (cE && w.2.1) (dE && w.2.2))))) (Bk w) =
        (pk w && xor (xor (u && xor (l1 && xor w.1.a (xor (true && w.2.1) (false && w.2.2)))
                                    (l0 && xor w.1.b (xor (false && w.2.1) (true && w.2.2))))
                          (v && xor (l1 && xor w.1.c (xor (false && w.2.1) (false && w.2.2)))
                                    (l0 && xor w.1.d (xor (true && w.2.1) (false && w.2.2))))) γ)) →
      ∃ (hpA : M → Bool) (cp dp : Bool),
        xor (s_ u v && dE) (t_ u v && cE) = xor (x_ u v && dp) (y_ u v && cp) ∧
        (∀ A1 A2 : M,
          xor (xor (s_ u v && xor (fE A1) (fE A2)) (cE && xor (ΨA u v A1) (ΨA u v A2)))
              (xor (x_ u v && xor (hpA A1) (hpA A2)) (cp && xor (ΦA u v A1) (ΦA u v A2))) = false) ∧
        (∀ A1 A2 : M,
          xor (xor (t_ u v && xor (fE A1) (fE A2)) (dE && xor (ΨA u v A1) (ΨA u v A2)))
              (xor (y_ u v && xor (hpA A1) (hpA A2)) (dp && xor (ΦA u v A1) (ΦA u v A2))) = false) ∧
        (∀ A1 A2 : M,
          (xor (y_ u v && s_ u v) (x_ u v && t_ u v) && xor (fE A1) (fE A2)) =
          xor (xor (y_ u v && cE) (x_ u v && dE) && xor (ΨA u v A1) (ΨA u v A2))
              (xor (s_ u v && dE) (t_ u v && cE) && xor (ΦA u v A1) (ΦA u v A2))) := by
    intro u v γ pk Bk hpk hBk hk
    have hmatch : ∀ w : K1Dom,
        xor ((xor (ΨA u v w.1) (xor (s_ u v && w.2.1) (t_ u v && w.2.2))) &&
             (xor (fE w.1) (xor (cE && w.2.1) (dE && w.2.2)))) (Bk w) =
        (pk w && xor (xor (ΦA u v w.1) (xor (x_ u v && w.2.1) (y_ u v && w.2.2))) γ) := fun ⟨A, α, β⟩ => by
      have h1 := hk (A, α, β)
      rw [← bool_o05_hL l0 u v A.a A.b A.c A.d α β (xor (fE A) (xor (cE && α) (dE && β))),
          ← bool_o05_hR l0 l1 u v A.a A.b A.c A.d α β]
      exact h1
    obtain ⟨hpA, cp, dp, _, hab, hα, hβ, hm⟩ := k1_bilinear_master_eq hpk hBk hmatch
    exact ⟨hpA, cp, dp, hab, hα, hβ, hm⟩
  obtain ⟨hpA2, cp2, dp2, hab2, hα2, hβ2, hm2⟩ := hbil u2 v2 γ2 p B2 hp hB2 heq2
  obtain ⟨hpA3, cp3, dp3, hab3, hα3, hβ3, hm3⟩ := hbil u3 v3 γ3 q B3 hq hB3 heq3
  -- Notice `det(Φ_Δ, Ψ_Δ) = y_ s_ ⊕ x_ t_ = u` when `(l0, l1) ≠ (false, false)`!
  have hdet_u : ∀ u v : Bool, xor (y_ u v && s_ u v) (x_ u v && t_ u v) = u := by
    intro u v; dsimp only [s_, t_, x_, y_]; revert hl; cases l0 <;> cases l1 <;> cases u <;> cases v <;> decide
  -- Helper when BOTH `u2 = true` and `u3 = true` -> `cE = dE = false` and `fE` constant!
  have hboth_u : u2 = true → u3 = true → cE = false ∧ dE = false ∧ ∀ A1 A2 : M, fE A1 = fE A2 := by
    intro hu2 hu3
    have hvne : v2 ≠ v3 := by
      intro heq; subst hu2 hu3 heq; simp at hdet
    let Z : M := ⟨false, false, false, false⟩
    have hzero : ∀ A : M,
        xor (xor (y_ true v2 && cE) (x_ true v2 && dE) && ΨA true v2 A)
            (xor (s_ true v2 && dE) (t_ true v2 && cE) && ΦA true v2 A) =
        xor (xor (y_ true v3 && cE) (x_ true v3 && dE) && ΨA true v3 A)
            (xor (s_ true v3 && dE) (t_ true v3 && cE) && ΦA true v3 A) := fun A => by
      have e2 := hm2 A Z; have e3 := hm3 A Z
      rw [hdet_u, hu2, Bool.true_and] at e2; rw [hdet_u, hu3, Bool.true_and] at e3
      have hzΨ : ∀ v, ΨA true v Z = false := fun v => by cases l0 <;> cases v <;> rfl
      have hzΦ : ∀ v, ΦA true v Z = false := fun v => by cases l0 <;> cases l1 <;> cases v <;> rfl
      simp only [hzΨ, hzΦ, Bool.xor_false] at e2 e3
      exact e2.symm.trans e3
    have hcd : cE = false ∧ dE = false := by
      have e00 := hzero ⟨true,  false, false, false⟩
      have e01 := hzero ⟨false, true,  false, false⟩
      have e10 := hzero ⟨false, false, true,  false⟩
      have e11 := hzero ⟨false, false, false, true⟩
      dsimp only [ΨA, ΦA, s_, t_, x_, y_] at e00 e01 e10 e11
      simp only [Bool.true_and, Bool.and_true] at e00 e01 e10 e11
      -- Match `l1 && true` in `bool_o05_both_u_zero`:
      have h00' : (xor (xor (l0 && cE) (xor (l1 && true) (l0 && v2) && dE) && (if l0 then xor true (v2 && false) else xor false (v2 && false)))
          (xor ((if l0 then true else v2) && dE) ((if l0 then false else true) && cE) && xor (l1 && xor true (v2 && false)) (l0 && xor false (v2 && false)))) =
          (xor (xor (l0 && cE) (xor (l1 && true) (l0 && v3) && dE) && (if l0 then xor true (v3 && false) else xor false (v3 && false)))
          (xor ((if l0 then true else v3) && dE) ((if l0 then false else true) && cE) && xor (l1 && xor true (v3 && false)) (l0 && xor false (v3 && false)))) := by
        simpa [Bool.and_true] using e00
      have h01' : (xor (xor (l0 && cE) (xor (l1 && true) (l0 && v2) && dE) && (if l0 then xor false (v2 && false) else xor true (v2 && false)))
          (xor ((if l0 then true else v2) && dE) ((if l0 then false else true) && cE) && xor (l1 && xor false (v2 && false)) (l0 && xor true (v2 && false)))) =
          (xor (xor (l0 && cE) (xor (l1 && true) (l0 && v3) && dE) && (if l0 then xor false (v3 && false) else xor true (v3 && false)))
          (xor ((if l0 then true else v3) && dE) ((if l0 then false else true) && cE) && xor (l1 && xor false (v3 && false)) (l0 && xor true (v3 && false)))) := by
        simpa [Bool.and_true] using e01
      have h10' : (xor (xor (l0 && cE) (xor (l1 && true) (l0 && v2) && dE) && (if l0 then xor false (v2 && true) else xor false (v2 && false)))
          (xor ((if l0 then true else v2) && dE) ((if l0 then false else true) && cE) && xor (l1 && xor false (v2 && true)) (l0 && xor false (v2 && false)))) =
          (xor (xor (l0 && cE) (xor (l1 && true) (l0 && v3) && dE) && (if l0 then xor false (v3 && true) else xor false (v3 && false)))
          (xor ((if l0 then true else v3) && dE) ((if l0 then false else true) && cE) && xor (l1 && xor false (v3 && true)) (l0 && xor false (v3 && false)))) := by
        simpa [Bool.and_true] using e10
      have h11' : (xor (xor (l0 && cE) (xor (l1 && true) (l0 && v2) && dE) && (if l0 then xor false (v2 && false) else xor false (v2 && true)))
          (xor ((if l0 then true else v2) && dE) ((if l0 then false else true) && cE) && xor (l1 && xor false (v2 && false)) (l0 && xor false (v2 && true)))) =
          (xor (xor (l0 && cE) (xor (l1 && true) (l0 && v3) && dE) && (if l0 then xor false (v3 && false) else xor false (v3 && true)))
          (xor ((if l0 then true else v3) && dE) ((if l0 then false else true) && cE) && xor (l1 && xor false (v3 && false)) (l0 && xor false (v3 && true)))) := by
        simpa [Bool.and_true] using e11
      exact bool_o05_both_u_zero l0 l1 v2 v3 cE dE hl hvne h00' h01' h10' h11'
    refine ⟨hcd.1, hcd.2, fun A1 A2 => ?_⟩
    have e2 := hm2 A1 A2
    rw [hdet_u, hu2, hcd.1, hcd.2] at e2
    simp only [Bool.true_and, Bool.and_false, Bool.xor_false, Bool.false_and] at e2
    cases h1 : fE A1 <;> cases h2 : fE A2 <;> simp [h1, h2] at e2 ⊢
  -- Helper for one-`u` case (`u_a = true, u_b = false, v_b = true`)!
  have hone_u : ∀ (va : Bool) (hpa : M → Bool) (cpa dpa : Bool) (hpb : M → Bool) (cpb dpb : Bool),
      (xor (s_ false true && dE) (t_ false true && cE) = xor (x_ false true && dpb) (y_ false true && cpb)) →
      (∀ A1 A2 : M,
        xor (xor (s_ false true && xor (fE A1) (fE A2)) (cE && xor (ΨA false true A1) (ΨA false true A2)))
            (xor (x_ false true && xor (hpb A1) (hpb A2)) (cpb && xor (ΦA false true A1) (ΦA false true A2))) = false) →
      (∀ A1 A2 : M,
        xor (xor (t_ false true && xor (fE A1) (fE A2)) (dE && xor (ΨA false true A1) (ΨA false true A2)))
            (xor (y_ false true && xor (hpb A1) (hpb A2)) (dpb && xor (ΦA false true A1) (ΦA false true A2))) = false) →
      (∀ A1 A2 : M,
        (xor (y_ true va && s_ true va) (x_ true va && t_ true va) && xor (fE A1) (fE A2)) =
        xor (xor (y_ true va && cE) (x_ true va && dE) && xor (ΨA true va A1) (ΨA true va A2))
            (xor (s_ true va && dE) (t_ true va && cE) && xor (ΦA true va A1) (ΦA true va A2))) →
      (l0 = false → cE = false ∧ dE = false ∧ ∀ A1 A2 : M, fE A1 = fE A2) ∧
      (l0 = true → dE = false ∧ ∃ w : Bool, ∀ A1 A2 : M,
        xor (fE A1) (fE A2) = (cE && xor (xor A1.a A2.a) (w && xor A1.c A2.c))) := by
    intro va _ _ _ hpb cpb dpb hab_b hα_b hβ_b hm_a
    constructor
    · intro hl0
      have hl1 : l1 = true := by
        rcases hl with h | h
        · rw [hl0] at h; cases h
        · exact h
      -- On `l0 = false, l1 = true`: gate `b` (`u = false, v = true`) has `s = true, t = false, x = false, y = false`!
      have hd0 : dE = false := by
        simpa [s_, t_, x_, y_, hl0, hl1] using hab_b
      -- Gate `a` (`u = true`) with `dE = false` gives `fE A1 ⊕ fE A2 = cE && ((A1.a ⊕ A2.a) ⊕ va && (A1.c ⊕ A2.c))`!
      have hfa : ∀ A1 A2 : M, xor (fE A1) (fE A2) = (cE && xor (xor A1.a A2.a) (va && xor A1.c A2.c)) := fun A1 A2 => by
        have e := hm_a A1 A2
        rw [hdet_u, hd0] at e
        simp only [s_, t_, x_, y_, ΦA, hl0, hl1, Bool.false_eq_true, ↓reduceIte,
          Bool.true_and, Bool.false_and, Bool.and_false, Bool.xor_false, Bool.false_xor] at e
        rw [e]; congr 1
        cases A1.a <;> cases A2.a <;> cases A1.c <;> cases A2.c <;> cases va <;> rfl
      -- Gate `b` `α`-diff gives `(fE A1 ⊕ fE A2) ⊕ cE (A1.d ⊕ A2.d) ⊕ cpb (A1.c ⊕ A2.c) = false`!
      -- Evaluate at `A1 = E00, A2 = 0` -> `cE = false`!
      have hc0 : cE = false := by
        have eb := hα_b ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
        have ea := hfa ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
        simp only [s_, x_, ΨA, ΦA, hl0, hl1, Bool.false_eq_true, ↓reduceIte,
          Bool.true_and, Bool.false_and, Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_self] at eb ea
        rw [ea] at eb; exact eb
      refine ⟨hc0, hd0, fun A1 A2 => ?_⟩
      have e := hfa A1 A2; rw [hc0, Bool.false_and] at e
      cases h1 : fE A1 <;> cases h2 : fE A2 <;> simp [h1, h2] at e ⊢
    · intro hl0
      -- On `l0 = true`: gate `b` (`u = false, v = true`) has `s = false, t = false, x = true, y = false`!
      have hdpb : dpb = false := by
        have h := hab_b
        simp only [s_, t_, x_, y_, hl0, ↓reduceIte, Bool.false_and, Bool.and_false, Bool.true_and,
          Bool.xor_false, Bool.false_xor] at h
        exact h.symm
      -- Gate `b` `β`-diff at `A1 = E10, A2 = 0` gives `dE = false`!
      have hd0 : dE = false := by
        have eb := hβ_b ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
        simp only [t_, y_, ΨA, hl0, hdpb, ↓reduceIte, Bool.false_and, Bool.and_false, Bool.and_true,
          Bool.true_and, Bool.xor_false, Bool.false_xor, Bool.xor_self] at eb
        exact eb
      refine ⟨hd0, va, fun A1 A2 => ?_⟩
      have e := hm_a A1 A2
      rw [hdet_u, hd0] at e
      simp only [s_, t_, x_, y_, ΨA, hl0, ↓reduceIte, Bool.true_and, Bool.false_and,
        Bool.and_false, Bool.xor_false] at e
      rw [e]; congr 1
      cases A1.a <;> cases A2.a <;> cases A1.c <;> cases A2.c <;> cases va <;> rfl
  -- Clear heavy consumed hypotheses before case split so `rw` does not reduce them:
  clear heq2 heq3 hbil tail L1 R1 hL1 hR1 hfac hp hq hB2 hB3
  -- Split on `(u2, u3)` (cannot be `(false, false)` since `det = true`!):
  cases hu2 : u2 <;> cases hu3 : u3
  · exfalso; rw [hu2, hu3] at hdet; revert hdet; cases v2 <;> cases v3 <;> decide
  · have hv2 : v2 = true := by rw [hu2, hu3] at hdet; revert hdet; cases v2 <;> cases v3 <;> decide
    rw [hu2, hv2] at hab2 hα2 hβ2
    rw [hu3] at hm3
    exact hone_u v3 hpA3 cp3 dp3 hpA2 cp2 dp2 hab2 hα2 hβ2 hm3
  · have hv3 : v3 = true := by rw [hu2, hu3] at hdet; revert hdet; cases v2 <;> cases v3 <;> decide
    rw [hu3, hv3] at hab3 hα3 hβ3
    rw [hu2] at hm2
    exact hone_u v2 hpA2 cp2 dp2 hpA3 cp3 dp3 hab3 hα3 hβ3 hm2
  · obtain ⟨hc0, hd0, hf0⟩ := hboth_u hu2 hu3
    exact ⟨fun _ => ⟨hc0, hd0, hf0⟩, fun _ => ⟨hd0, false, fun A1 A2 => by rw [hc0, hf0 A1 A2]; simp⟩⟩

private theorem bool_diff_elim2 (X Y H d0 d1 s2 g20 g21 s3 g30 g31 : Bool)
    (h0' : X = xor (xor (xor H d0) (s2 && g20)) (s3 && g30))
    (h1' : xor X Y = xor (xor (xor H (xor d0 d1)) (s2 && g21)) (s3 && g31)) :
    Y = xor d1 (xor (s2 && xor g21 g20) (s3 && xor g31 g30)) := by
  have hd' : ∀ a b c : Bool, xor (a && b) (a && c) = (a && xor b c) := by decide
  rw [← hd', ← hd']
  have hY : Y = xor (xor X Y) X := by cases X <;> cases Y <;> rfl
  rw [hY, h1', h0']
  generalize (s2 && g20) = A0; generalize (s2 && g21) = A1
  generalize (s3 && g30) = B0; generalize (s3 && g31) = B1
  cases H <;> cases d0 <;> cases d1 <;> cases A0 <;> cases A1 <;> cases B0 <;> cases B1 <;> rfl

private theorem bool_inv2_s (s02 s03 s12 s13 d01 d11 D2 D3 : Bool)
    (hdet : xor (s02 && s13) (s03 && s12) = true) :
    D2 = xor (xor (s13 && xor d01 (xor (s02 && D2) (s03 && D3)))
                  (s03 && xor d11 (xor (s12 && D2) (s13 && D3))))
             (xor (s13 && d01) (s03 && d11)) := by
  revert hdet; cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;>
  cases d01 <;> cases d11 <;> cases D2 <;> cases D3 <;> decide

private theorem bool_surj_2x2 (u2' s2 v2' t2 P Q b1 b2 γ0 γ1 : Bool)
    (hdet : xor (u2' && t2) (s2 && v2') = true)
    (e0 : xor (u2' && P) (s2 && Q) = xor (xor (xor (u2' && b1) (s2 && b2)) γ0) γ0)
    (e1 : xor (v2' && P) (t2 && Q) = xor (xor (xor (v2' && b1) (t2 && b2)) γ1) γ1) :
    P = b1 ∧ Q = b2 := by
  have h0 : xor (u2' && xor P b1) (s2 && xor Q b2) = false := by
    have hx : ∀ x y : Bool, xor (xor x y) y = x := by decide
    rw [hx] at e0
    have hl : ∀ a p q c r s : Bool, xor (a && p) (c && q) = xor (a && r) (c && s) →
        xor (a && xor p r) (c && xor q s) = false := by decide
    exact hl u2' P Q s2 b1 b2 e0
  have h1 : xor (v2' && xor P b1) (t2 && xor Q b2) = false := by
    have hx : ∀ x y : Bool, xor (xor x y) y = x := by decide
    rw [hx] at e1
    have hl : ∀ a p q c r s : Bool, xor (a && p) (c && q) = xor (a && r) (c && s) →
        xor (a && xor p r) (c && xor q s) = false := by decide
    exact hl v2' P Q t2 b1 b2 e1
  have h00 : xor P b1 = false ∧ xor Q b2 = false := by
    generalize xor P b1 = dP at h0 h1; generalize xor Q b2 = dQ at h0 h1
    revert hdet h0 h1
    cases u2' <;> cases s2 <;> cases v2' <;> cases t2 <;> cases dP <;> cases dQ <;> decide
  exact ⟨by have h := h00.1; revert h; cases P <;> cases b1 <;> decide,
         by have h := h00.2; revert h; cases Q <;> cases b2 <;> decide⟩

private theorem bool_hdα_step (P Q Ea B e2 f2 cB : Bool)
    (h0 : (xor P (e2 && Ea) && xor Q (f2 && Ea)) = B)
    (h1 : (xor P (e2 && xor Ea true) && xor Q (f2 && xor Ea true)) = xor B cB) :
    xor (xor (f2 && P) (e2 && Q)) (e2 && f2) = cB := by
  revert h0 h1
  cases P <;> cases Q <;> cases Ea <;> cases B <;> cases e2 <;> cases f2 <;> cases cB <;> decide

private theorem bool_y_deriv_extract (K P Q U V cP cQ b : Bool)
    (h0 : false = xor K (xor (xor (V && P) (U && Q)) (U && V)))
    (h1 : b = xor K (xor (xor (V && xor P cP) (U && xor Q cQ)) (U && V))) :
    xor (V && cP) (U && cQ) = b := by
  have hx : xor (xor (V && P) (U && Q)) (xor (V && xor P cP) (U && xor Q cQ)) = b := by
    generalize xor (V && P) (U && Q) = X at h0 ⊢
    generalize xor (V && xor P cP) (U && xor Q cQ) = Y at h1 ⊢
    generalize (U && V) = W at h0 h1
    revert h0 h1; cases K <;> cases W <;> cases X <;> cases Y <;> cases b <;> decide
  rw [← hx]
  cases P <;> cases Q <;> cases U <;> cases V <;> cases cP <;> cases cQ <;> rfl

private theorem bool_xor_eq_sol (X K Y : Bool) (h : xor X K = Y) : X = xor K Y := by
  revert h; cases X <;> cases K <;> cases Y <;> decide

private theorem bool_xor_eq_sol2 (X Y K1 K2 : Bool)
    (h : xor (xor K1 Y) X = xor K1 K2) : X = xor K2 Y := by
  revert h; cases X <;> cases Y <;> cases K1 <;> cases K2 <;> decide

/-- **Canonical `O05` First-Gate Kill (`o05_g1_canon_impossible`):**
    No `2`-gate tail after `g1 = (a ⊕ w c ⊕ α ⊕ y0) && y1` can compute `O05`!
    Proof:
    1. Restricting `y1 = 0` and `y0 = E(u)` forces `(P2_A, Q2_A)` surjective with `P2 && Q2 ∈ Aff k1Inputs`,
       so Lemma 5.2 forces `cP2 = dP2 = cQ2 = dQ2 = false` (pure `oracle(A)`), hence `u2 = false, v2 = true`.
    2. Restricting `(y0, y1) = (false, true)` gives `g2(u, 0, 1) ∈ Aff k1Inputs`, forcing `e2 = f2 = false`,
       so `g2` has ZERO `(α, β)`-dependence everywhere!
    3. Therefore `o0` must use `g3` (`s03 = true, s13 = false`), `P3 && Q3 ∈ Aff k1Inputs` forces
       `cp3 dq3 ⊕ dp3 cq3 = 0`, while `Δ_α (Δ_{y0} g3|_{y1=0}) = 1` and `Δ_β (Δ_{y1} g3|_{y0=0}) = 1` force
       `(cp3, cq3) = (dp3, dq3) ≠ (0, 0)`, contradicting `Δ_β (Δ_{y0} g3|_{y1=0}) = 0`! -/
private theorem o05_g1_canon_impossible (w : Bool)
    (tail : Program 2 (addWire plane2Inputs (fun q : Plane2Dom =>
      xor (xor (xor q.1.1.a (w && q.1.1.c)) q.1.2.1) q.2.1 && q.2.2))
      (fun f =>
        f = (fun q => xor (xor q.1.1.a (xor (true && q.1.2.1) (false && q.1.2.2)) && q.2.1)
                          (xor q.1.1.b (xor (false && q.1.2.1) (true && q.1.2.2)) && q.2.2)) ∨
        f = (fun q => xor (xor q.1.1.c (xor (false && q.1.2.1) (false && q.1.2.2)) && q.2.1)
                          (xor q.1.1.d (xor (true && q.1.2.1) (false && q.1.2.2)) && q.2.2)))) :
    False := by
  let E : K1Dom → Bool := fun u => xor (xor u.1.a (w && u.1.c)) u.2.1
  let g1 : Signal Plane2Dom := fun q => xor (E q.1) q.2.1 && q.2.2
  cases tail with
  | @gate _ _ _ L2 R2 hL2 hR2 tail2 =>
    cases tail2 with
    | @gate _ _ _ L3 R3 hL3 hR3 tail3 =>
      cases tail3 with
      | done dec =>
        obtain ⟨e2, bL2, hbL2, hL2eq⟩ := lastCoefficient hL2
        obtain ⟨f2, bR2, hbR2, hR2eq⟩ := lastCoefficient hR2
        obtain ⟨hP, cP, dP, s2, t2, rfl⟩ := aff_plane2_decomp hbL2
        obtain ⟨hQ, cQ, dQ, u2', v2', rfl⟩ := aff_plane2_decomp hbR2
        obtain ⟨e32, rL3, hrL3, hL3eq⟩ := lastCoefficient hL3
        obtain ⟨e31, bL3, hbL3, hrL3eq⟩ := lastCoefficient hrL3
        obtain ⟨f32, rR3, hrR3, hR3eq⟩ := lastCoefficient hR3
        obtain ⟨f31, bR3, hbR3, hrR3eq⟩ := lastCoefficient hrR3
        obtain ⟨hP3, cP3, dP3, s3, t3, rfl⟩ := aff_plane2_decomp hbL3
        obtain ⟨hQ3, cQ3, dQ3, u3', v3', rfl⟩ := aff_plane2_decomp hbR3
        obtain ⟨s03, r0_2, hr0_2, ho0⟩ := lastCoefficient (dec _ (Or.inl rfl))
        obtain ⟨s02, r0_1, hr0_1, hr0_2eq⟩ := lastCoefficient hr0_2
        obtain ⟨s01, b0, hb0, hr0_1eq⟩ := lastCoefficient hr0_1
        obtain ⟨s13, r1_2, hr1_2, ho1⟩ := lastCoefficient (dec _ (Or.inr rfl))
        obtain ⟨s12, r1_1, hr1_1, hr1_2eq⟩ := lastCoefficient hr1_2
        obtain ⟨s11, b1, hb1, hr1_1eq⟩ := lastCoefficient hr1_1
        obtain ⟨hh0, ch0, dh0, d00, d01, rfl⟩ := aff_plane2_decomp hb0
        obtain ⟨hh1, ch1, dh1, d10, d11, rfl⟩ := aff_plane2_decomp hb1
        let g2 : Signal Plane2Dom := mul L2 R2
        let g3 : Signal Plane2Dom := mul L3 R3
        let P2 : K1Dom → Bool := fun u => xor (hP u.1) (xor (cP && u.2.1) (dP && u.2.2))
        let Q2 : K1Dom → Bool := fun u => xor (hQ u.1) (xor (cQ && u.2.1) (dQ && u.2.2))
        let H0 : K1Dom → Bool := fun u => xor (hh0 u.1) (xor (ch0 && u.2.1) (dh0 && u.2.2))
        let H1 : K1Dom → Bool := fun u => xor (hh1 u.1) (xor (ch1 && u.2.1) (dh1 && u.2.2))
        have hg1_y1_0 : ∀ u y0, g1 (u, y0, false) = false := fun _ _ => by simp [g1]
        have hg1_y0_E : ∀ u y1, g1 (u, E u, y1) = false := fun u y1 => by simp [g1]
        have ho0_eval : ∀ u y0 y1,
            xor (xor u.1.a u.2.1 && y0) (xor u.1.b u.2.2 && y1) =
            xor (xor (xor (xor (H0 u) (xor (d00 && y0) (d01 && y1))) (s01 && g1 (u, y0, y1)))
                     (s02 && g2 (u, y0, y1))) (s03 && g3 (u, y0, y1)) := fun u y0 y1 => by
          have h := congrFun ho0 (u, y0, y1); rw [hr0_2eq, hr0_1eq] at h
          simpa [H0, g1, g2, g3, E, plus, scale] using h
        have ho1_eval : ∀ u y0 y1,
            xor (u.1.c && y0) (xor u.1.d u.2.1 && y1) =
            xor (xor (xor (xor (H1 u) (xor (d10 && y0) (d11 && y1))) (s11 && g1 (u, y0, y1)))
                     (s12 && g2 (u, y0, y1))) (s13 && g3 (u, y0, y1)) := fun u y0 y1 => by
          have h := congrFun ho1 (u, y0, y1); rw [hr1_2eq, hr1_1eq] at h
          simpa [H1, g1, g2, g3, E, plus, scale] using h
        -- Along `y1 = 0`: `g1 = 0`! Extract `o0(u, 0, 0) = 0`, `o1(u, 0, 0) = 0`, `Δ_{y0} o0|_{y1=0}`, `Δ_{y0} o1|_{y1=0}`!
        have ho0_00 : ∀ u, xor (H0 u) (xor (s02 && g2 (u, false, false)) (s03 && g3 (u, false, false))) = false := fun u => by
          have h := ho0_eval u false false
          simp only [hg1_y1_0, Bool.and_false, Bool.xor_false] at h
          generalize H0 u = X at h ⊢; generalize (s02 && g2 (u, false, false)) = Y at h ⊢; generalize (s03 && g3 (u, false, false)) = Z at h ⊢
          revert h; cases X <;> cases Y <;> cases Z <;> decide
        have ho1_00 : ∀ u, xor (H1 u) (xor (s12 && g2 (u, false, false)) (s13 && g3 (u, false, false))) = false := fun u => by
          have h := ho1_eval u false false
          simp only [hg1_y1_0, Bool.and_false, Bool.xor_false] at h
          generalize H1 u = X at h ⊢; generalize (s12 && g2 (u, false, false)) = Y at h ⊢; generalize (s13 && g3 (u, false, false)) = Z at h ⊢
          revert h; cases X <;> cases Y <;> cases Z <;> decide
        have ho0_10 : ∀ u, xor u.1.a u.2.1 = xor d00
            (xor (s02 && xor (g2 (u, true, false)) (g2 (u, false, false)))
                 (s03 && xor (g3 (u, true, false)) (g3 (u, false, false)))) := fun u => by
          have h0 := ho0_00 u
          have h1 := ho0_eval u true false
          simp only [hg1_y1_0, Bool.and_true, Bool.and_false, Bool.xor_false] at h1
          rw [h1]
          have hd' := bool_diff_elim (H0 u) d00 false false false s02 (g2 (u, false, false)) (g2 (u, true, false))
            s03 (g3 (u, false, false)) (g3 (u, true, false)) (by simpa using h0)
          simpa using hd'
        have ho1_10 : ∀ u, u.1.c = xor d10
            (xor (s12 && xor (g2 (u, true, false)) (g2 (u, false, false)))
                 (s13 && xor (g3 (u, true, false)) (g3 (u, false, false)))) := fun u => by
          have h0 := ho1_00 u
          have h1 := ho1_eval u true false
          simp only [hg1_y1_0, Bool.and_true, Bool.and_false, Bool.xor_false] at h1
          rw [h1]
          have hd' := bool_diff_elim (H1 u) d10 false false false s12 (g2 (u, false, false)) (g2 (u, true, false))
            s13 (g3 (u, false, false)) (g3 (u, true, false)) (by simpa using h0)
          simpa using hd'
        -- Step 1: `S = [[s02, s03], [s12, s13]]` is invertible (since `(a, c)` is surjective on `A`)!
        have hdetS : xor (s02 && s13) (s03 && s12) = true := by
          cases hsing : xor (s02 && s13) (s03 && s12)
          · exfalso
            have hker : ∃ u v : Bool, (u = true ∨ v = true) ∧
                xor (u && s02) (v && s12) = false ∧ xor (u && s03) (v && s13) = false := by
              revert hsing; cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;> decide
            obtain ⟨u, v, huv, hk2, hk3⟩ := hker
            have hconst : ∀ A : M, xor (u && A.a) (v && A.c) = xor (u && d00) (v && d10) := fun A => by
              have h0 := ho0_10 (A, false, false); have h1 := ho1_10 (A, false, false)
              simp only [Bool.xor_false] at h0; rw [h0, h1]
              generalize xor (g2 ((A, false, false), true, false)) (g2 ((A, false, false), false, false)) = D2
              generalize xor (g3 ((A, false, false), true, false)) (g3 ((A, false, false), false, false)) = D3
              revert hk2 hk3
              cases u <;> cases v <;> cases d00 <;> cases d10 <;>
              cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;> cases D2 <;> cases D3 <;> decide
            have h0 := hconst ⟨false, false, false, false⟩
            have h1 := hconst ⟨u, false, !u && v, false⟩
            have h12 := h0.trans h1.symm
            revert h12 huv; cases u <;> cases v <;> decide
          · rfl
        let u2 := s13; let v2 := s03
        have huv2 : u2 = true ∨ v2 = true := by
          dsimp only [u2, v2]; revert hdetS; cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;> decide
        -- 1a. `g2(u, 0, 0) = P2 u && Q2 u ∈ Aff k1Inputs`!
        have hg2_00_eq : ∀ u, g2 (u, false, false) = (P2 u && Q2 u) := fun u => by
          dsimp only [g2, mul, P2, Q2]; rw [hL2eq, hR2eq]
          simp [plus, scale]
        have hg2_00_aff : Aff k1Inputs (fun u => P2 u && Q2 u) := by
          have hlin : (fun u : K1Dom => P2 u && Q2 u) = fun u => xor (u2 && H0 u) (v2 && H1 u) := by
            funext u; rw [← hg2_00_eq u]
            have h0 := ho0_00 u; have h1 := ho1_00 u; dsimp only [u2, v2]
            generalize H0 u = X0 at h0 ⊢; generalize H1 u = X1 at h1 ⊢
            generalize g2 (u, false, false) = G2 at h0 h1 ⊢; generalize g3 (u, false, false) = G3 at h0 h1
            revert hdetS h0 h1
            cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;>
            cases X0 <;> cases X1 <;> cases G2 <;> cases G3 <;> decide
          rw [hlin]
          have hH0 : Aff k1Inputs H0 :=
            .add (.base _ (Or.inl ⟨hh0, rfl⟩))
              (aff_lin2' ch0 dh0 (.base _ (Or.inr (Or.inl rfl))) (.base _ (Or.inr (Or.inr rfl))))
          have hH1 : Aff k1Inputs H1 :=
            .add (.base _ (Or.inl ⟨hh1, rfl⟩))
              (aff_lin2' ch1 dh1 (.base _ (Or.inr (Or.inl rfl))) (.base _ (Or.inr (Or.inr rfl))))
          exact aff_lin2' u2 v2 hH0 hH1
        -- 1b. `Δ_{y0} g2|_{y1=0}` gives `u2' P2 ⊕ s2 Q2 = u2 (a ⊕ α) ⊕ v2 c ⊕ γ0`!
        have hΦ0 : ∃ γ0 : Bool, ∀ u : K1Dom,
            xor (u2' && P2 u) (s2 && Q2 u) = xor (xor (u2 && xor u.1.a u.2.1) (v2 && u.1.c)) γ0 := by
          refine ⟨xor (xor (u2 && d00) (v2 && d10)) (s2 && u2'), fun u => ?_⟩
          have hd2 : xor (g2 (u, true, false)) (g2 (u, false, false)) =
              xor (xor (u2' && P2 u) (s2 && Q2 u)) (s2 && u2') := by
            rw [hg2_00_eq u]
            have h1 : g2 (u, true, false) = (xor (P2 u) s2 && xor (Q2 u) u2') := by
              dsimp only [g2, mul, P2, Q2]; rw [hL2eq, hR2eq]; simp [plus, scale]
            rw [h1]; generalize P2 u = P; generalize Q2 u = Q
            cases P <;> cases Q <;> cases s2 <;> cases u2' <;> rfl
          have h0 := ho0_10 u; have h1 := ho1_10 u; dsimp only [u2, v2]
          generalize xor u.1.a u.2.1 = A0 at h0 ⊢; generalize u.1.c = C0 at h1 ⊢
          generalize xor (g2 (u, true, false)) (g2 (u, false, false)) = D2 at h0 h1 hd2
          generalize xor (g3 (u, true, false)) (g3 (u, false, false)) = D3 at h0 h1
          have hinv : D2 = xor (xor (s13 && A0) (s03 && C0)) (xor (s13 && d00) (s03 && d10)) := by
            rw [h0, h1]; revert hdetS
            cases s02 <;> cases s03 <;> cases s12 <;> cases s13 <;>
            cases d00 <;> cases d10 <;> cases D2 <;> cases D3 <;> decide
          generalize (s2 && u2') = SU at hd2 ⊢; generalize xor (u2' && P2 u) (s2 && Q2 u) = LP at hd2 ⊢
          generalize xor (s13 && A0) (s03 && C0) = X at hinv ⊢; generalize xor (s13 && d00) (s03 && d10) = Y at hinv ⊢
          revert hd2 hinv; cases D2 <;> cases LP <;> cases SU <;> cases X <;> cases Y <;> decide
        -- 1c. Along `y0 = E u` (`g1 = 0`!): `Δ_{y1} g2|_{y0 = E u}` gives
        --     `v2' P2 ⊕ t2 Q2 = u2 (b ⊕ β) ⊕ v2 (d ⊕ α) ⊕ ((v2' && s2 ⊕ t2 && u2') && E u) ⊕ γ1`!
        let mE := xor (v2' && s2) (t2 && u2')
        have hΦ1 : ∃ γ1 : Bool, ∀ u : K1Dom,
            xor (v2' && P2 u) (t2 && Q2 u) =
            xor (xor (xor (u2 && xor u.1.b u.2.2) (v2 && xor u.1.d u.2.1)) (mE && E u)) γ1 := by
          refine ⟨xor (xor (u2 && d01) (v2 && d11)) (t2 && v2'), fun u => ?_⟩
          have ho0_E : xor u.1.b u.2.2 = xor d01
              (xor (s02 && xor (g2 (u, E u, true)) (g2 (u, E u, false)))
                   (s03 && xor (g3 (u, E u, true)) (g3 (u, E u, false)))) := by
            have h0 := ho0_eval u (E u) false
            have h1 := ho0_eval u (E u) true
            simp only [hg1_y0_E, Bool.and_false, Bool.and_true, Bool.xor_false] at h0 h1
            exact bool_diff_elim2 _ _ (H0 u) (d00 && E u) d01 s02 _ _ s03 _ _ h0 h1
          have ho1_E : xor u.1.d u.2.1 = xor d11
              (xor (s12 && xor (g2 (u, E u, true)) (g2 (u, E u, false)))
                   (s13 && xor (g3 (u, E u, true)) (g3 (u, E u, false)))) := by
            have h0 := ho1_eval u (E u) false
            have h1 := ho1_eval u (E u) true
            simp only [hg1_y0_E, Bool.and_false, Bool.and_true, Bool.xor_false] at h0 h1
            exact bool_diff_elim2 _ _ (H1 u) (d10 && E u) d11 s12 _ _ s13 _ _ h0 h1
          have hd2 : xor (g2 (u, E u, true)) (g2 (u, E u, false)) =
              xor (xor (xor (v2' && P2 u) (t2 && Q2 u)) (mE && E u)) (t2 && v2') := by
            have h0' : g2 (u, E u, false) = (xor (P2 u) (s2 && E u) && xor (Q2 u) (u2' && E u)) := by
              dsimp only [g2, mul, P2, Q2]; rw [hL2eq, hR2eq]
              simp [plus, scale]
            have h1' : g2 (u, E u, true) = (xor (xor (P2 u) (s2 && E u)) t2 && xor (xor (Q2 u) (u2' && E u)) v2') := by
              dsimp only [g2, mul, P2, Q2]; rw [hL2eq, hR2eq]
              have hz : xor (xor (xor u.1.a (w && u.1.c)) u.2.1) (E u) = false := Bool.xor_self (E u)
              simp only [plus, scale, hz, Bool.and_false, Bool.and_true, Bool.xor_false]
              have hx : ∀ a b c : Bool, xor a (xor b c) = xor (xor a b) c := by decide
              congr 1
              · exact hx _ _ _
              · exact hx _ _ _
            rw [h0', h1']; dsimp only [mE]
            generalize P2 u = P; generalize Q2 u = Q; generalize E u = Ev
            cases P <;> cases Q <;> cases Ev <;> cases s2 <;> cases t2 <;> cases u2' <;> cases v2' <;> rfl
          dsimp only [u2, v2]
          generalize xor u.1.b u.2.2 = B0 at ho0_E ⊢; generalize xor u.1.d u.2.1 = D0 at ho1_E ⊢
          generalize xor (g2 (u, E u, true)) (g2 (u, E u, false)) = D2 at ho0_E ho1_E hd2
          generalize xor (g3 (u, E u, true)) (g3 (u, E u, false)) = D3 at ho0_E ho1_E
          have hinv : D2 = xor (xor (s13 && B0) (s03 && D0)) (xor (s13 && d01) (s03 && d11)) := by
            rw [ho0_E, ho1_E]; exact bool_inv2_s s02 s03 s12 s13 d01 d11 D2 D3 hdetS
          generalize (t2 && v2') = TV at hd2 ⊢; generalize (mE && E u) = ME at hd2 ⊢
          generalize xor (v2' && P2 u) (t2 && Q2 u) = LP at hd2 ⊢
          generalize xor (s13 && B0) (s03 && D0) = X at hinv ⊢; generalize xor (s13 && d01) (s03 && d11) = Y at hinv ⊢
          revert hd2 hinv; cases D2 <;> cases LP <;> cases ME <;> cases TV <;> cases X <;> cases Y <;> decide
        obtain ⟨γ0, hΦ0⟩ := hΦ0
        obtain ⟨γ1, hΦ1⟩ := hΦ1
        -- Step 2: `(hP, hQ)` MUST be surjective on `M`!
        have hdetPQ : xor (u2' && t2) (s2 && v2') = true := by
          cases hsing : xor (u2' && t2) (s2 && v2')
          · exfalso
            have hker : ∃ x0 x1 : Bool, (x0 = true ∨ x1 = true) ∧
                xor (x0 && u2') (x1 && v2') = false ∧ xor (x0 && s2) (x1 && t2) = false := by
              revert hsing; cases u2' <;> cases s2 <;> cases v2' <;> cases t2 <;> decide
            obtain ⟨x0, x1, hx01, hkP, hkQ⟩ := hker
            have hconst : ∀ A : M,
                xor (x0 && xor (u2 && A.a) (v2 && A.c))
                    (x1 && xor (xor (u2 && A.b) (v2 && A.d)) (mE && xor A.a (w && A.c))) =
                xor (x0 && γ0) (x1 && γ1) := fun A => by
              have e0 := hΦ0 (A, false, false); have e1 := hΦ1 (A, false, false)
              simp only [E, Bool.xor_false] at e0 e1
              exact bool_lin2_ker x0 x1 u2' s2 v2' t2 (P2 (A, false, false)) (Q2 (A, false, false))
                (xor (u2 && A.a) (v2 && A.c))
                (xor (xor (u2 && A.b) (v2 && A.d)) (mE && xor A.a (w && A.c))) γ0 γ1 hkP hkQ e0 e1
            cases hx1 : x1
            · have hx0 : x0 = true := by
                rcases hx01 with h | h
                · exact h
                · rw [hx1] at h; cases h
              have h0 := hconst ⟨false, false, false, false⟩
              have h1 := hconst ⟨u2, false, !u2 && v2, false⟩
              have h12 := h0.trans h1.symm
              simp only [hx0, hx1, Bool.false_and, Bool.and_false, Bool.true_and, Bool.xor_false, Bool.false_xor] at h12
              revert h12 huv2; cases u2 <;> cases v2 <;> decide
            · have h0 := hconst ⟨false, false, false, false⟩
              have h1 := hconst ⟨false, u2, false, !u2 && v2⟩
              have h12 := h0.trans h1.symm
              simp only [hx1, Bool.and_false, Bool.true_and, Bool.xor_false, Bool.false_xor] at h12
              revert h12 huv2; cases x0 <;> cases u2 <;> cases v2 <;> decide
          · rfl
        have hsurjPQ : ∀ b1 b2 : Bool, ∃ A : M, hP A = b1 ∧ hQ A = b2 := fun b1 b2 => by
          let y0_t := xor (xor (u2' && b1) (s2 && b2)) γ0
          let y1_t := xor (xor (v2' && b1) (t2 && b2)) γ1
          -- Pick `(a, c)` so `u2 a ⊕ v2 c = y0_t`, then pick `(b, d)` so `u2 b ⊕ v2 d = y1_t ⊕ mE(a ⊕ w c)`!
          let aV := if u2 then y0_t else false
          let cV := if u2 then false else y0_t
          let rhs := xor y1_t (mE && xor aV (w && cV))
          let bV := if u2 then rhs else false
          let dV := if u2 then false else rhs
          let A : M := ⟨aV, bV, cV, dV⟩
          have hA0 : xor (u2 && A.a) (v2 && A.c) = y0_t := by
            dsimp only [A, aV, cV]; revert huv2; cases u2 <;> cases v2 <;> cases y0_t <;> decide
          have hA1 : xor (xor (u2 && A.b) (v2 && A.d)) (mE && xor A.a (w && A.c)) = y1_t := by
            dsimp only [A, bV, dV, rhs]
            generalize (mE && xor aV (w && cV)) = Z
            revert huv2; cases u2 <;> cases v2 <;> cases y1_t <;> cases Z <;> decide
          refine ⟨A, ?_⟩
          have e0 := hΦ0 (A, false, false); have e1 := hΦ1 (A, false, false)
          simp only [P2, Q2, E, Bool.and_false, Bool.xor_false] at e0 e1
          rw [hA0] at e0; rw [hA1] at e1
          exact bool_surj_2x2 u2' s2 v2' t2 (hP A) (hQ A) b1 b2 γ0 γ1 hdetPQ e0 e1
        -- Step 3: Apply Lemma 5.2 -> `cP = dP = cQ = dQ = false`!
        obtain ⟨hcP, hdP, hcQ, hdQ⟩ := mul_in_k1_linindep_zero_delta hg2_00_aff hsurjPQ
        -- Therefore `u2 = false` (from `α`-deriv of `hΦ0`), hence `v2 = true`, i.e., `s13 = false, s03 = true, s12 = true`!
        have hu2f : u2 = false := by
          have e0 := hΦ0 (⟨false, false, false, false⟩, false, false)
          have e1 := hΦ0 (⟨false, false, false, false⟩, true, false)
          simp only [P2, Q2, hcP, hdP, hcQ, hdQ, Bool.false_and, Bool.and_false, Bool.xor_false, Bool.false_xor] at e0 e1
          have h12 := e0.symm.trans e1
          revert h12; cases u2 <;> cases γ0 <;> decide
        have hv2t : v2 = true := by
          rcases huv2 with h | h
          · rw [hu2f] at h; cases h
          · exact h
        have hs13 : s13 = false := hu2f
        have hs03 : s03 = true := hv2t
        have hs12 : s12 = true := by
          rw [hs13, hs03] at hdetS; revert hdetS; cases s12 <;> cases s02 <;> decide
        -- Step 4: Restrict `(y0, y1) = (false, true)` -> `g2(u, 0, 1) ∈ Aff k1Inputs`, forcing `e2 = f2 = false`!
        have hg2_01_aff : Aff k1Inputs (fun u => g2 (u, false, true)) := by
          have heq : (fun u : K1Dom => g2 (u, false, true)) =
              fun u => xor (xor (xor u.1.d u.2.1) (xor (H1 u) d11)) (s11 && E u) := by
            funext u
            have h := ho1_eval u false true
            simp only [hs12, hs13, g1, Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor, Bool.false_and] at h
            generalize xor u.1.d u.2.1 = D at h ⊢; generalize xor (H1 u) d11 = H at h ⊢
            generalize (s11 && E u) = S at h ⊢; generalize g2 (u, false, true) = G at h ⊢
            revert h; cases D <;> cases H <;> cases S <;> cases G <;> decide
          rw [heq]
          have hH1 : Aff k1Inputs H1 :=
            .add (.base _ (Or.inl ⟨hh1, rfl⟩))
              (aff_lin2' ch1 dh1 (.base _ (Or.inr (Or.inl rfl))) (.base _ (Or.inr (Or.inr rfl))))
          have hE : Aff k1Inputs E :=
            .add (.base _ (Or.inl ⟨fun A => xor A.a (w && A.c), rfl⟩)) (.base _ (Or.inr (Or.inl rfl)))
          have hd' : Aff k1Inputs (fun u : K1Dom => xor u.1.d u.2.1) :=
            .add (.base _ (Or.inl ⟨fun A => A.d, rfl⟩)) (.base _ (Or.inr (Or.inl rfl)))
          have hsE : Aff k1Inputs (fun u : K1Dom => s11 && E u) := by
            cases s11
            · simpa using (Aff.konst false : Aff k1Inputs (fun _ => false))
            · simpa using hE
          exact .add (.add hd' (.add hH1 (.konst d11))) hsE
        have he2f2 : e2 = false ∧ f2 = false := by
          obtain ⟨hB, cB, dB, hBeq⟩ := aff_k1_decomp hg2_01_aff
          -- Evaluate `g2((A, α, false), false, true)` at `α = false` vs `α = true`!
          have hdα : ∀ A : M, xor (xor (f2 && xor (hP A) t2) (e2 && xor (hQ A) v2')) (e2 && f2) = cB := fun A => by
            have h0 := congrFun hBeq (A, false, false)
            have h1 := congrFun hBeq (A, true, false)
            have ev : ∀ α : Bool, g2 ((A, α, false), false, true) =
                (xor (xor (hP A) t2) (e2 && xor (xor A.a (w && A.c)) α) &&
                 xor (xor (hQ A) v2') (f2 && xor (xor A.a (w && A.c)) α)) := fun α => by
              dsimp only [g2, mul]; rw [hL2eq, hR2eq]
              simp only [plus, scale, hcP, hdP, hcQ, hdQ,
                Bool.false_and, Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
            rw [ev false] at h0; rw [ev true] at h1
            simp only [Bool.and_false, Bool.and_true, Bool.xor_false] at h0 h1
            exact bool_hdα_step (xor (hP A) t2) (xor (hQ A) v2') (xor A.a (w && A.c)) (hB A) e2 f2 cB h0 h1
          obtain ⟨A00, h00p, h00q⟩ := hsurjPQ t2 v2'
          obtain ⟨A10, h10p, h10q⟩ := hsurjPQ (!t2) v2'
          obtain ⟨A01, h01p, h01q⟩ := hsurjPQ t2 (!v2')
          have e00 := hdα A00; rw [h00p, h00q] at e00
          have e10 := hdα A10; rw [h10p, h10q] at e10
          have e01 := hdα A01; rw [h01p, h01q] at e01
          revert e00 e10 e01; cases t2 <;> cases v2' <;> cases e2 <;> cases f2 <;> cases cB <;> decide
        obtain ⟨he2f, hf2f⟩ := he2f2
        -- Therefore `g2((A, α, β), y0, y1)` is COMPLETELY INDEPENDENT OF `(α, β)`!
        have hg2_indep : ∀ A α1 β1 α2 β2 y0 y1,
            g2 ((A, α1, β1), y0, y1) = g2 ((A, α2, β2), y0, y1) := fun A α1 β1 α2 β2 y0 y1 => by
          dsimp only [g2, mul]; rw [hL2eq, hR2eq]
          simp [plus, scale, hcP, hdP, hcQ, hdQ, he2f, hf2f]
        have hg2_indep' : ∀ A α1 β1 α2 β2 y0 y1,
            mul L2 R2 ((A, α1, β1), y0, y1) = g2 ((A, α2, β2), y0, y1) := hg2_indep
        -- Step 5: Final 3-line kill on `g3`!
        -- Express `g3(u, 0, 0) = P3(u) && Q3(u)` where `P3(A,α,β) = p3A(A) ⊕ cP3 α ⊕ dP3 β`, `Q3(A,α,β) = q3A(A) ⊕ cQ3 α ⊕ dQ3 β`:
        let Z : M := ⟨false, false, false, false⟩
        let p3A : M → Bool := fun A => xor (hP3 A) (e32 && g2 ((A, false, false), false, false))
        let q3A : M → Bool := fun A => xor (hQ3 A) (f32 && g2 ((A, false, false), false, false))
        have hg3_00 : ∀ A α β, g3 ((A, α, β), false, false) =
            (xor (p3A A) (xor (cP3 && α) (dP3 && β)) && xor (q3A A) (xor (cQ3 && α) (dQ3 && β))) := fun A α β => by
          dsimp only [g3, mul, p3A, q3A]; rw [hL3eq, hrL3eq, hR3eq, hrR3eq]
          simp only [plus, scale, Bool.and_false, Bool.xor_false]
          rw [hg2_indep' A α β false false false false]
          have hx : ∀ a b c : Bool, xor (xor a b) c = xor (xor a c) b := by decide
          congr 1
          · exact hx _ _ _
          · exact hx _ _ _
        -- 5a. From `ho0_00`: `g3(u, 0, 0) = H0 u ⊕ s02 g2(u, 0, 0)` has ZERO `α β` quadratic term -> `cP3 dQ3 ⊕ dP3 cQ3 = false`!
        have hdet3 : xor (cP3 && dQ3) (dP3 && cQ3) = false := by
          have hg3_lin : ∀ α β, g3 ((Z, α, β), false, false) =
              xor (xor (hh0 Z) (s02 && g2 ((Z, false, false), false, false))) (xor (ch0 && α) (dh0 && β)) := fun α β => by
            have h := ho0_00 (Z, α, β); rw [hs03, Bool.true_and, hg2_indep Z α β false false false false] at h
            dsimp only [H0] at h
            generalize hh0 Z = H at h ⊢; generalize (ch0 && α) = A at h ⊢; generalize (dh0 && β) = B at h ⊢
            generalize (s02 && g2 ((Z, false, false), false, false)) = G2 at h ⊢
            generalize g3 ((Z, α, β), false, false) = G3 at h ⊢
            revert h; cases H <;> cases A <;> cases B <;> cases G2 <;> cases G3 <;> decide
          have e00 := (hg3_00 Z false false).symm.trans (hg3_lin false false)
          have e10 := (hg3_00 Z true  false).symm.trans (hg3_lin true  false)
          have e01 := (hg3_00 Z false true ).symm.trans (hg3_lin false true )
          have e11 := (hg3_00 Z true  true ).symm.trans (hg3_lin true  true )
          have hq : xor (xor (xor (p3A Z) (xor (cP3 && false) (dP3 && false)) && xor (q3A Z) (xor (cQ3 && false) (dQ3 && false)))
                             (xor (p3A Z) (xor (cP3 && true)  (dP3 && false)) && xor (q3A Z) (xor (cQ3 && true)  (dQ3 && false))))
                        (xor (xor (p3A Z) (xor (cP3 && false) (dP3 && true))  && xor (q3A Z) (xor (cQ3 && false) (dQ3 && true)))
                             (xor (p3A Z) (xor (cP3 && true)  (dP3 && true))  && xor (q3A Z) (xor (cQ3 && true)  (dQ3 && true)))) =
                    xor (xor (xor (xor (hh0 Z) (s02 && g2 ((Z, false, false), false, false))) (xor (ch0 && false) (dh0 && false)))
                             (xor (xor (hh0 Z) (s02 && g2 ((Z, false, false), false, false))) (xor (ch0 && true)  (dh0 && false))))
                        (xor (xor (xor (hh0 Z) (s02 && g2 ((Z, false, false), false, false))) (xor (ch0 && false) (dh0 && true)))
                             (xor (xor (hh0 Z) (s02 && g2 ((Z, false, false), false, false))) (xor (ch0 && true)  (dh0 && true)))) := by
            rw [e00, e10, e01, e11]
          have hR : xor (xor (xor (xor (hh0 Z) (s02 && g2 ((Z, false, false), false, false))) (xor (ch0 && false) (dh0 && false)))
                             (xor (xor (hh0 Z) (s02 && g2 ((Z, false, false), false, false))) (xor (ch0 && true)  (dh0 && false))))
                        (xor (xor (xor (hh0 Z) (s02 && g2 ((Z, false, false), false, false))) (xor (ch0 && false) (dh0 && true)))
                             (xor (xor (hh0 Z) (s02 && g2 ((Z, false, false), false, false))) (xor (ch0 && true)  (dh0 && true)))) = false := by
            generalize xor (hh0 Z) (s02 && g2 ((Z, false, false), false, false)) = K
            cases K <;> cases ch0 <;> cases dh0 <;> rfl
          rw [hR] at hq
          generalize p3A Z = P at hq; generalize q3A Z = Q at hq
          revert hq; cases P <;> cases Q <;> cases cP3 <;> cases dP3 <;> cases cQ3 <;> cases dQ3 <;> decide
        -- 5b. Along `y1 = 0`, `g3((Z, α, β), 1, 0) ⊕ g3((Z, α, β), 0, 0) = α ⊕ const`!
        let U0 := xor s3 (e32 && xor (g2 ((Z, false, false), true, false)) (g2 ((Z, false, false), false, false)))
        let V0 := xor u3' (f32 && xor (g2 ((Z, false, false), true, false)) (g2 ((Z, false, false), false, false)))
        have hg3_y0_deriv : ∀ α β,
            xor (g3 ((Z, α, β), true, false)) (g3 ((Z, α, β), false, false)) =
            xor (xor (V0 && xor (p3A Z) (xor (cP3 && α) (dP3 && β)))
                     (U0 && xor (q3A Z) (xor (cQ3 && α) (dQ3 && β)))) (U0 && V0) := fun α β => by
          rw [hg3_00 Z α β]
          have h1 : g3 ((Z, α, β), true, false) =
              (xor (xor (p3A Z) (xor (cP3 && α) (dP3 && β))) U0 &&
               xor (xor (q3A Z) (xor (cQ3 && α) (dQ3 && β))) V0) := by
            dsimp only [g3, mul, p3A, q3A, U0, V0]; rw [hL3eq, hrL3eq, hR3eq, hrR3eq]
            simp only [plus, scale, Bool.and_false, Bool.and_true, Bool.xor_false]
            rw [hg2_indep' Z α β false false true false]
            have hx : ∀ a b s e g0 g1 : Bool,
                xor (xor (xor a b) s) (e && g1) = xor (xor (xor a (e && g0)) b) (xor s (e && xor g1 g0)) := by decide
            congr 1
            · exact hx _ _ _ _ _ _
            · exact hx _ _ _ _ _ _
          rw [h1]
          generalize xor (p3A Z) (xor (cP3 && α) (dP3 && β)) = P
          generalize xor (q3A Z) (xor (cQ3 && α) (dQ3 && β)) = Q
          cases P <;> cases Q <;> cases U0 <;> cases V0 <;> rfl
        have hα_y0 : xor (V0 && cP3) (U0 && cQ3) = true := by
          have h0 := ho0_10 (Z, false, false); have h1 := ho0_10 (Z, true, false)
          rw [hs03, Bool.true_and, hg3_y0_deriv false false] at h0
          rw [hs03, Bool.true_and, hg3_y0_deriv true  false, hg2_indep Z true false false false true false,
              hg2_indep Z true false false false false false] at h1
          simp only [Z, Bool.false_xor] at h0 h1
          have h0' : false = xor (xor d00 (s02 && xor (g2 ((Z, false, false), true, false)) (g2 ((Z, false, false), false, false))))
              (xor (xor (V0 && p3A Z) (U0 && q3A Z)) (U0 && V0)) := by simpa [Bool.xor_assoc] using h0
          have h1' : true = xor (xor d00 (s02 && xor (g2 ((Z, false, false), true, false)) (g2 ((Z, false, false), false, false))))
              (xor (xor (V0 && xor (p3A Z) cP3) (U0 && xor (q3A Z) cQ3)) (U0 && V0)) := by simpa [Bool.xor_assoc] using h1
          exact bool_y_deriv_extract _ (p3A Z) (q3A Z) U0 V0 cP3 cQ3 true h0' h1'
        have hβ_y0 : xor (V0 && dP3) (U0 && dQ3) = false := by
          have h0 := ho0_10 (Z, false, false); have h1 := ho0_10 (Z, false, true)
          rw [hs03, Bool.true_and, hg3_y0_deriv false false] at h0
          rw [hs03, Bool.true_and, hg3_y0_deriv false true, hg2_indep Z false true false false true false,
              hg2_indep Z false true false false false false] at h1
          simp only [Z, Bool.false_xor] at h0 h1
          have h0' : false = xor (xor d00 (s02 && xor (g2 ((Z, false, false), true, false)) (g2 ((Z, false, false), false, false))))
              (xor (xor (V0 && p3A Z) (U0 && q3A Z)) (U0 && V0)) := by simpa [Bool.xor_assoc] using h0
          have h1' : false = xor (xor d00 (s02 && xor (g2 ((Z, false, false), true, false)) (g2 ((Z, false, false), false, false))))
              (xor (xor (V0 && xor (p3A Z) dP3) (U0 && xor (q3A Z) dQ3)) (U0 && V0)) := by simpa [Bool.xor_assoc] using h1
          exact bool_y_deriv_extract _ (p3A Z) (q3A Z) U0 V0 dP3 dQ3 false h0' h1'
        -- 5c. Along `y0 = 0`, `α = 0`: `g1((Z, 0, β), 0, y1) = 0`, `g2` has ZERO `β`-dependence, yet `Δ_β (Δ_{y1} g3) = true`!
        have hd3_nz : dP3 = true ∨ dQ3 = true := by
          let U1 := xor t3 (e32 && xor (g2 ((Z, false, false), false, true)) (g2 ((Z, false, false), false, false)))
          let V1 := xor v3' (f32 && xor (g2 ((Z, false, false), false, true)) (g2 ((Z, false, false), false, false)))
          have hg3_y1 : ∀ β,
              xor (g3 ((Z, false, β), false, true)) (g3 ((Z, false, β), false, false)) =
              xor (xor (V1 && xor (p3A Z) (dP3 && β)) (U1 && xor (q3A Z) (dQ3 && β))) (U1 && V1) := fun β => by
            have h0 := hg3_00 Z false β
            simp only [Bool.and_false, Bool.false_xor] at h0
            rw [h0]
            have h1 : g3 ((Z, false, β), false, true) =
                (xor (xor (p3A Z) (dP3 && β)) U1 && xor (xor (q3A Z) (dQ3 && β)) V1) := by
              dsimp only [g3, mul, p3A, q3A, U1, V1]; rw [hL3eq, hrL3eq, hR3eq, hrR3eq]
              simp only [plus, scale, Z, Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
              rw [hg2_indep' Z false β false false false true]
              have hx : ∀ a b s e g0 g1 : Bool,
                  xor (xor (xor a b) s) (e && g1) = xor (xor (xor a (e && g0)) b) (xor s (e && xor g1 g0)) := by decide
              congr 1
              · exact hx _ _ _ _ _ _
              · exact hx _ _ _ _ _ _
            rw [h1]
            generalize xor (p3A Z) (dP3 && β) = P; generalize xor (q3A Z) (dQ3 && β) = Q
            cases P <;> cases Q <;> cases U1 <;> cases V1 <;> rfl
          have ho0_01 : ∀ β, β = xor d01
              (xor (s02 && xor (g2 ((Z, false, false), false, true)) (g2 ((Z, false, false), false, false)))
                   (xor (g3 ((Z, false, β), false, true)) (g3 ((Z, false, β), false, false)))) := fun β => by
            have h0 := ho0_00 (Z, false, β)
            have h1 := ho0_eval (Z, false, β) false true
            simp only [g1, E, Z, hs03, Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor, Bool.true_and] at h0 h1
            rw [hg2_indep Z false β false false false false] at h0
            rw [hg2_indep Z false β false false false true] at h1
            have hd' := bool_diff_elim (H0 (Z, false, β)) d01 false false false s02
              (g2 ((Z, false, false), false, false)) (g2 ((Z, false, false), false, true))
              true (g3 ((Z, false, β), false, false)) (g3 ((Z, false, β), false, true)) (by simpa [Z] using h0)
            exact h1.trans (by simpa [Z] using hd')
          have e0 := ho0_01 false; have e1 := ho0_01 true
          rw [hg3_y1 false] at e0; rw [hg3_y1 true] at e1
          have e0' : false = xor (xor d01 (s02 && xor (g2 ((Z, false, false), false, true)) (g2 ((Z, false, false), false, false))))
              (xor (xor (V1 && p3A Z) (U1 && q3A Z)) (U1 && V1)) := by simpa [Bool.xor_assoc] using e0
          have e1' : true = xor (xor d01 (s02 && xor (g2 ((Z, false, false), false, true)) (g2 ((Z, false, false), false, false))))
              (xor (xor (V1 && xor (p3A Z) dP3) (U1 && xor (q3A Z) dQ3)) (U1 && V1)) := by simpa [Bool.xor_assoc] using e1
          have hβ1 := bool_y_deriv_extract _ (p3A Z) (q3A Z) U1 V1 dP3 dQ3 true e0' e1'
          revert hβ1; cases dP3 <;> cases dQ3 <;> cases U1 <;> cases V1 <;> decide
        -- 5d. `hdet3 + hα_y0 + hd3_nz + hβ_y0` is an immediate 6-Bool contradiction!
        revert hdet3 hα_y0 hβ_y0 hd3_nz
        cases cP3 <;> cases cQ3 <;> cases dP3 <;> cases dQ3 <;> cases U0 <;> cases V0 <;> decide

/-- **Pure-Algebra `O05` (`o05Plane`) Oracle-`A` `4`-Gate Lower Bound (`o05_oracleA_lower_4`):**
    Even with an arbitrary Boolean oracle of all 4 entries of `A`, computing `(A ⊕ Δ) y`
    on `o05Plane` requires `4` unrestricted AND gates! -/
theorem o05_oracleA_lower_4 {k : Nat}
    (p : Program k (oracleABlockInputs o05Plane) (oracleABlockOutputs o05Plane)) :
    4 ≤ k := by
  by_cases hge : 4 ≤ k
  · exact hge
  · exfalso
    let p3 : Program 3 (oracleABlockInputs o05Plane) (oracleABlockOutputs o05Plane) :=
      program_pad (by omega : k ≤ 3) p
    let emb : Plane2Dom → OracleABlockDom o05Plane := fun ⟨⟨A, α, β⟩, y0, y1⟩ =>
      ⟨A, ⟨α, β, false, α⟩, by simp [o05Plane], y0, y1⟩
    have hp3 : Program 3 plane2Inputs (fun f =>
        f = (fun q => xor (xor q.1.1.a (xor (true && q.1.2.1) (false && q.1.2.2)) && q.2.1)
                          (xor q.1.1.b (xor (false && q.1.2.1) (true && q.1.2.2)) && q.2.2)) ∨
        f = (fun q => xor (xor q.1.1.c (xor (false && q.1.2.1) (false && q.1.2.2)) && q.2.1)
                          (xor q.1.1.d (xor (true && q.1.2.1) (false && q.1.2.2)) && q.2.2))) := by
      have hpull := programPull p3 emb (C := plane2Inputs) (by
        rintro f (⟨φ, rfl⟩ | hΔ | rfl | rfl)
        · exact .base _ (Or.inl ⟨fun u => φ u.1, Or.inl ⟨φ, rfl⟩, rfl⟩)
        · rcases hΔ with rfl | rfl | rfl | rfl
          · exact .base _ (Or.inl ⟨fun u => u.2.1, Or.inr (Or.inl rfl), rfl⟩)
          · exact .base _ (Or.inl ⟨fun u => u.2.2, Or.inr (Or.inr rfl), rfl⟩)
          · exact .konst false
          · exact .base _ (Or.inl ⟨fun u => u.2.1, Or.inr (Or.inl rfl), rfl⟩)
        · exact .base _ (Or.inr (Or.inl rfl))
        · exact .base _ (Or.inr (Or.inr rfl)))
      refine decode hpull ?_
      rintro f (rfl | rfl)
      · exact .base _ ⟨_, Or.inl rfl, funext fun ⟨⟨A, α, β⟩, y0, y1⟩ => by simp [pull, emb, addM]⟩
      · exact .base _ ⟨_, Or.inr rfl, funext fun ⟨⟨A, α, β⟩, y0, y1⟩ => by simp [pull, emb, addM]⟩
    cases hp3 with
    | @gate _ _ _ L1 R1 hL1 hR1 tail =>
      obtain ⟨f1, c1, d1, l01, l11, rfl⟩ := aff_plane2_decomp hL1
      obtain ⟨f2, c2, d2, l02, l12, rfl⟩ := aff_plane2_decomp hR1
      let L1' : Signal Plane2Dom := fun q =>
        xor (xor (f1 q.1.1) (xor (c1 && q.1.2.1) (d1 && q.1.2.2))) (xor (l01 && q.2.1) (l11 && q.2.2))
      let R1' : Signal Plane2Dom := fun q =>
        xor (xor (f2 q.1.1) (xor (c2 && q.1.2.1) (d2 && q.1.2.2))) (xor (l02 && q.2.1) (l12 && q.2.2))
      have hinv_alpha : ∀ (a1 b1 c1 d1 a2 b2 c2 d2 x1 x2 : Bool),
          (xor a1 x1, b1, c1, xor d1 x1) = (xor a2 x2, b2, c2, xor d2 x2) →
          (b1, c1, xor a1 d1) = (b2, c2, xor a2 d2) := by
        intro a1 b1 c1 d1 a2 b2 c2 d2 x1 x2 h
        have ha : xor a1 x1 = xor a2 x2 := congrArg Prod.fst h
        have hb : b1 = b2 := congrArg (fun p => p.2.1) h
        have hc : c1 = c2 := congrArg (fun p => p.2.2.1) h
        have hd : xor d1 x1 = xor d2 x2 := congrArg (fun p => p.2.2.2) h
        have had : xor a1 d1 = xor a2 d2 := by
          revert ha hd; cases a1 <;> cases a2 <;> cases d1 <;> cases d2 <;> cases x1 <;> cases x2 <;> decide
        rw [hb, hc, had]
      -- Helper for Case A (`(l0, l1) = (false, false)`): kills `L1'`, `R1'`, or `L1' ⊕ R1'`!
      have hCaseA : ∀ (fA : M → Bool) (cA dA : Bool),
          (L1' = fun q => xor (fA q.1.1) (xor (cA && q.1.2.1) (dA && q.1.2.2))) ∨
          (R1' = fun q => xor (fA q.1.1) (xor (cA && q.1.2.1) (dA && q.1.2.2))) ∨
          (plus L1' R1' = fun q => xor (fA q.1.1) (xor (cA && q.1.2.1) (dA && q.1.2.2))) →
          False := by
        intro fA cA dA hfacA
        cases cA <;> cases dA
        · have hfacA' : (L1' = fun q => fA q.1.1) ∨ (R1' = fun q => fA q.1.1) ∨ (plus L1' R1' = fun q => fA q.1.1) := by
            simpa using hfacA
          exact plane2_g1_pure_A_impossible hL1 hR1 tail fA hfacA'
        · -- `cA = false, dA = true`: set `α = false, β = fA A` -> `(a, c, d)` invariant (`8 ≥ 5` values)!
          let embA : M × Bool × Bool → Plane2Dom := fun ⟨A, y0, y1⟩ => ((A, false, fA A), y0, y1)
          have hbaseA : ∀ g, plane2Inputs g → Aff (ora2Inputs M) (pull embA g) := by
            rintro g (⟨g0, hg0, rfl⟩ | rfl | rfl)
            · rcases hg0 with ⟨φ, rfl⟩ | rfl | rfl
              · exact .base _ (Or.inl ⟨φ, rfl⟩)
              · exact .konst false
              · exact .base _ (Or.inl ⟨fA, rfl⟩)
            · exact .base _ (Or.inr (Or.inl rfl))
            · exact .base _ (Or.inr (Or.inr rfl))
          have hg1A : Aff (ora2Inputs M) (pull embA (mul L1' R1')) := by
            rcases hfacA with h1' | h2' | hS'
            · have hz : pull embA (mul L1' R1') = fun _ => false := funext fun ⟨A, y0, y1⟩ => by
                simp only [pull, embA, mul, h1']; cases fA A <;> rfl
              rw [hz]; exact .konst false
            · have hz : pull embA (mul L1' R1') = fun _ => false := funext fun ⟨A, y0, y1⟩ => by
                simp only [pull, embA, mul, h2']; cases fA A <;> simp
              rw [hz]; exact .konst false
            · have hz : pull embA (mul L1' R1') = pull embA L1' := funext fun ⟨A, y0, y1⟩ => by
                have hs := congrFun hS' ((A, false, fA A), y0, y1)
                simp only [plus, Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_self] at hs
                simp only [pull, embA, mul]
                generalize L1' ((A, false, fA A), y0, y1) = X at hs ⊢
                generalize R1' ((A, false, fA A), y0, y1) = Y at hs ⊢
                revert hs; cases X <;> cases Y <;> decide
              rw [hz]; exact affPull hbaseA hL1
          have hp2 : Program 2 (ora2Inputs M) (fun g =>
              g = (fun q => xor (q.1.a && q.2.1) (xor q.1.b (fA q.1) && q.2.2)) ∨
              g = (fun q => xor (q.1.c && q.2.1) (q.1.d && q.2.2))) := by
            have hp' := programPull tail embA (C := ora2Inputs M) (by
              rintro g (hg | rfl)
              · exact hbaseA g hg
              · exact hg1A)
            refine decode hp' ?_
            rintro g (rfl | rfl)
            · exact .base _ ⟨_, Or.inl rfl, funext fun ⟨A, y0, y1⟩ => by simp [pull, embA]⟩
            · exact .base _ ⟨_, Or.inr rfl, funext fun ⟨A, y0, y1⟩ => by simp [pull, embA]⟩
          let pts : Fin 5 → M := fun i => match i.val with
            | 0 => ⟨false, false, false, false⟩
            | 1 => ⟨true,  false, false, false⟩
            | 2 => ⟨false, false, true,  false⟩
            | 3 => ⟨false, false, false, true⟩
            | _ => ⟨true,  false, true,  false⟩
          exact two_gate_oracle_no_5_values
            (a := fun A => A.a) (b := fun A => xor A.b (fA A))
            (c := fun A => A.c) (d := fun A => A.d)
            hp2 pts (fun i j hne heq => by
              have htrip : ((pts i).a, (pts i).c, (pts i).d) = ((pts j).a, (pts j).c, (pts j).d) :=
                Prod.ext (congrArg (fun p : Bool × Bool × Bool × Bool => p.1) heq)
                  (Prod.ext (congrArg (fun p : Bool × Bool × Bool × Bool => p.2.2.1) heq)
                            (congrArg (fun p : Bool × Bool × Bool × Bool => p.2.2.2) heq))
              have h5 : ∀ i j : Fin 5, i ≠ j →
                  ((pts i).a, (pts i).c, (pts i).d) ≠ ((pts j).a, (pts j).c, (pts j).d) := by decide
              exact h5 i j hne htrip)
        · -- `cA = true, dA = false`: set `α = fA A, β = false` -> `(b, c, a ⊕ d)` invariant (`8 ≥ 5` values)!
          let embA : M × Bool × Bool → Plane2Dom := fun ⟨A, y0, y1⟩ => ((A, fA A, false), y0, y1)
          have hbaseA : ∀ g, plane2Inputs g → Aff (ora2Inputs M) (pull embA g) := by
            rintro g (⟨g0, hg0, rfl⟩ | rfl | rfl)
            · rcases hg0 with ⟨φ, rfl⟩ | rfl | rfl
              · exact .base _ (Or.inl ⟨φ, rfl⟩)
              · exact .base _ (Or.inl ⟨fA, rfl⟩)
              · exact .konst false
            · exact .base _ (Or.inr (Or.inl rfl))
            · exact .base _ (Or.inr (Or.inr rfl))
          have hg1A : Aff (ora2Inputs M) (pull embA (mul L1' R1')) := by
            rcases hfacA with h1' | h2' | hS'
            · have hz : pull embA (mul L1' R1') = fun _ => false := funext fun ⟨A, y0, y1⟩ => by
                simp only [pull, embA, mul, h1']; cases fA A <;> rfl
              rw [hz]; exact .konst false
            · have hz : pull embA (mul L1' R1') = fun _ => false := funext fun ⟨A, y0, y1⟩ => by
                simp only [pull, embA, mul, h2']; cases fA A <;> simp
              rw [hz]; exact .konst false
            · have hz : pull embA (mul L1' R1') = pull embA L1' := funext fun ⟨A, y0, y1⟩ => by
                have hs := congrFun hS' ((A, fA A, false), y0, y1)
                simp only [plus, Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_self] at hs
                simp only [pull, embA, mul]
                generalize L1' ((A, fA A, false), y0, y1) = X at hs ⊢
                generalize R1' ((A, fA A, false), y0, y1) = Y at hs ⊢
                revert hs; cases X <;> cases Y <;> decide
              rw [hz]; exact affPull hbaseA hL1
          have hp2 : Program 2 (ora2Inputs M) (fun g =>
              g = (fun q => xor (xor q.1.a (fA q.1) && q.2.1) (q.1.b && q.2.2)) ∨
              g = (fun q => xor (q.1.c && q.2.1) (xor q.1.d (fA q.1) && q.2.2))) := by
            have hp' := programPull tail embA (C := ora2Inputs M) (by
              rintro g (hg | rfl)
              · exact hbaseA g hg
              · exact hg1A)
            refine decode hp' ?_
            rintro g (rfl | rfl)
            · exact .base _ ⟨_, Or.inl rfl, funext fun ⟨A, y0, y1⟩ => by simp [pull, embA]⟩
            · exact .base _ ⟨_, Or.inr rfl, funext fun ⟨A, y0, y1⟩ => by simp [pull, embA]⟩
          let pts : Fin 5 → M := fun i => match i.val with
            | 0 => ⟨false, false, false, false⟩
            | 1 => ⟨false, true,  false, false⟩
            | 2 => ⟨false, false, true,  false⟩
            | 3 => ⟨true,  false, false, false⟩
            | _ => ⟨false, true,  true,  false⟩
          exact two_gate_oracle_no_5_values
            (a := fun A => xor A.a (fA A)) (b := fun A => A.b)
            (c := fun A => A.c) (d := fun A => xor A.d (fA A))
            hp2 pts (fun i j hne heq => by
              have htrip := hinv_alpha (pts i).a (pts i).b (pts i).c (pts i).d
                (pts j).a (pts j).b (pts j).c (pts j).d (fA (pts i)) (fA (pts j)) heq
              have h5 : ∀ i j : Fin 5, i ≠ j →
                  ((pts i).b, (pts i).c, xor (pts i).a (pts i).d) ≠
                  ((pts j).b, (pts j).c, xor (pts j).a (pts j).d) := by decide
              exact h5 i j hne htrip)
        · -- `cA = true, dA = true`: set `α = false, β = fA A` -> `(a, c, d)` invariant (`8 ≥ 5` values)!
          let embA : M × Bool × Bool → Plane2Dom := fun ⟨A, y0, y1⟩ => ((A, false, fA A), y0, y1)
          have hbaseA : ∀ g, plane2Inputs g → Aff (ora2Inputs M) (pull embA g) := by
            rintro g (⟨g0, hg0, rfl⟩ | rfl | rfl)
            · rcases hg0 with ⟨φ, rfl⟩ | rfl | rfl
              · exact .base _ (Or.inl ⟨φ, rfl⟩)
              · exact .konst false
              · exact .base _ (Or.inl ⟨fA, rfl⟩)
            · exact .base _ (Or.inr (Or.inl rfl))
            · exact .base _ (Or.inr (Or.inr rfl))
          have hg1A : Aff (ora2Inputs M) (pull embA (mul L1' R1')) := by
            rcases hfacA with h1' | h2' | hS'
            · have hz : pull embA (mul L1' R1') = fun _ => false := funext fun ⟨A, y0, y1⟩ => by
                simp only [pull, embA, mul, h1']; cases fA A <;> rfl
              rw [hz]; exact .konst false
            · have hz : pull embA (mul L1' R1') = fun _ => false := funext fun ⟨A, y0, y1⟩ => by
                simp only [pull, embA, mul, h2']; cases fA A <;> simp
              rw [hz]; exact .konst false
            · have hz : pull embA (mul L1' R1') = pull embA L1' := funext fun ⟨A, y0, y1⟩ => by
                have hs := congrFun hS' ((A, false, fA A), y0, y1)
                simp only [plus, Bool.and_false, Bool.true_and, Bool.false_xor, Bool.xor_self] at hs
                simp only [pull, embA, mul]
                generalize L1' ((A, false, fA A), y0, y1) = X at hs ⊢
                generalize R1' ((A, false, fA A), y0, y1) = Y at hs ⊢
                revert hs; cases X <;> cases Y <;> decide
              rw [hz]; exact affPull hbaseA hL1
          have hp2 : Program 2 (ora2Inputs M) (fun g =>
              g = (fun q => xor (q.1.a && q.2.1) (xor q.1.b (fA q.1) && q.2.2)) ∨
              g = (fun q => xor (q.1.c && q.2.1) (q.1.d && q.2.2))) := by
            have hp' := programPull tail embA (C := ora2Inputs M) (by
              rintro g (hg | rfl)
              · exact hbaseA g hg
              · exact hg1A)
            refine decode hp' ?_
            rintro g (rfl | rfl)
            · exact .base _ ⟨_, Or.inl rfl, funext fun ⟨A, y0, y1⟩ => by simp [pull, embA]⟩
            · exact .base _ ⟨_, Or.inr rfl, funext fun ⟨A, y0, y1⟩ => by simp [pull, embA]⟩
          let pts : Fin 5 → M := fun i => match i.val with
            | 0 => ⟨false, false, false, false⟩
            | 1 => ⟨true,  false, false, false⟩
            | 2 => ⟨false, false, true,  false⟩
            | 3 => ⟨false, false, false, true⟩
            | _ => ⟨true,  false, true,  false⟩
          exact two_gate_oracle_no_5_values
            (a := fun A => A.a) (b := fun A => xor A.b (fA A))
            (c := fun A => A.c) (d := fun A => A.d)
            hp2 pts (fun i j hne heq => by
              have htrip : ((pts i).a, (pts i).c, (pts i).d) = ((pts j).a, (pts j).c, (pts j).d) :=
                Prod.ext (congrArg (fun p : Bool × Bool × Bool × Bool => p.1) heq)
                  (Prod.ext (congrArg (fun p : Bool × Bool × Bool × Bool => p.2.2.1) heq)
                            (congrArg (fun p : Bool × Bool × Bool × Bool => p.2.2.2) heq))
              have h5 : ∀ i j : Fin 5, i ≠ j →
                  ((pts i).a, (pts i).c, (pts i).d) ≠ ((pts j).a, (pts j).c, (pts j).d) := by decide
              exact h5 i j hne htrip)
      -- Eliminate any `(l0, l1) = (0, 0)` among `L1', R1', L1' ⊕ R1'`!
      have hne1 : l01 = true ∨ l11 = true := by
        cases h0 : l01 <;> cases h1 : l11
        · exact absurd (hCaseA f1 c1 d1 (Or.inl (funext fun q => by simp [L1', h0, h1]))) id
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
      have hne2 : l02 = true ∨ l12 = true := by
        cases h0 : l02 <;> cases h1 : l12
        · exact absurd (hCaseA f2 c2 d2 (Or.inr (Or.inl (funext fun q => by simp [R1', h0, h1])))) id
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
      have hne12 : xor l01 l02 = true ∨ xor l11 l12 = true := by
        cases h0 : xor l01 l02 <;> cases h1 : xor l11 l12
        · exfalso
          have hl0eq : l01 = l02 := by revert h0; cases l01 <;> cases l02 <;> decide
          have hl1eq : l11 = l12 := by revert h1; cases l11 <;> cases l12 <;> decide
          exact hCaseA (fun A => xor (f1 A) (f2 A)) (xor c1 c2) (xor d1 d2) (Or.inr (Or.inr (funext fun ⟨⟨A, α, β⟩, y0, y1⟩ => by
            simp only [plus, L1', R1', hl0eq, hl1eq]
            generalize f1 A = F1; generalize f2 A = F2; generalize xor (l02 && y0) (l12 && y1) = Y
            have h4 : ∀ x1 y1 x2 y2 : Bool, xor (xor x1 y1) (xor x2 y2) = xor (xor x1 x2) (xor y1 y2) := by decide
            have hd' : ∀ a b z : Bool, xor (a && z) (b && z) = (xor a b && z) := by decide
            rw [h4 (xor F1 (xor (c1 && α) (d1 && β))) Y (xor F2 (xor (c2 && α) (d2 && β))) Y,
                Bool.xor_self, Bool.xor_false,
                h4 F1 (xor (c1 && α) (d1 && β)) F2 (xor (c2 && α) (d2 && β)),
                h4 (c1 && α) (d1 && β) (c2 && α) (d2 && β), hd', hd'])))
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
      -- Classify all three factors `L1'`, `R1'`, and `L1' ⊕ R1'`!
      have hS_eq : plus L1' R1' = fun q =>
          xor (xor (xor (f1 q.1.1) (f2 q.1.1)) (xor (xor c1 c2 && q.1.2.1) (xor d1 d2 && q.1.2.2)))
              (xor (xor l01 l02 && q.2.1) (xor l11 l12 && q.2.2)) := funext fun ⟨⟨A, α, β⟩, y0, y1⟩ => by
        simp only [plus, L1', R1']
        have h4 : ∀ x1 y1 x2 y2 : Bool, xor (xor x1 y1) (xor x2 y2) = xor (xor x1 x2) (xor y1 y2) := by decide
        have hd' : ∀ a b z : Bool, xor (a && z) (b && z) = (xor a b && z) := by decide
        rw [h4 (xor (f1 A) (xor (c1 && α) (d1 && β))) (xor (l01 && y0) (l11 && y1))
               (xor (f2 A) (xor (c2 && α) (d2 && β))) (xor (l02 && y0) (l12 && y1)),
            h4 (f1 A) (xor (c1 && α) (d1 && β)) (f2 A) (xor (c2 && α) (d2 && β)),
            h4 (c1 && α) (d1 && β) (c2 && α) (d2 && β),
            h4 (l01 && y0) (l11 && y1) (l02 && y0) (l12 && y1),
            hd', hd', hd', hd']
      have hcl1 := o05_factor_classify hL1 hR1 tail f1 c1 d1 l01 l11 hne1 (Or.inl rfl)
      have hcl2 := o05_factor_classify hL1 hR1 tail f2 c2 d2 l02 l12 hne2 (Or.inr (Or.inl rfl))
      have hclS := o05_factor_classify hL1 hR1 tail (fun A => xor (f1 A) (f2 A)) (xor c1 c2) (xor d1 d2)
        (xor l01 l02) (xor l11 l12) hne12 (Or.inr (Or.inr hS_eq))
      -- Helper: transport `tail` from `mul L1' R1'` to `g1_canon w` whenever `mul L1' R1' = plus (g1_canon w) aff`!
      have hkill_canon : ∀ (w : Bool) (aff : Signal Plane2Dom), Aff plane2Inputs aff →
          (∀ q, mul L1' R1' q = xor (xor (xor (xor q.1.1.a (w && q.1.1.c)) q.1.2.1) q.2.1 && q.2.2) (aff q)) →
          False := by
        intro w aff haff heq
        let gC : Signal Plane2Dom := fun q => xor (xor (xor q.1.1.a (w && q.1.1.c)) q.1.2.1) q.2.1 && q.2.2
        have htail' : Program 2 (addWire plane2Inputs gC) (fun f =>
            f = (fun q => xor (xor q.1.1.a (xor (true && q.1.2.1) (false && q.1.2.2)) && q.2.1)
                              (xor q.1.1.b (xor (false && q.1.2.1) (true && q.1.2.2)) && q.2.2)) ∨
            f = (fun q => xor (xor q.1.1.c (xor (false && q.1.2.1) (false && q.1.2.2)) && q.2.1)
                              (xor q.1.1.d (xor (true && q.1.2.1) (false && q.1.2.2)) && q.2.2))) := by
          have hp := programPull tail id (C := addWire plane2Inputs gC) (by
            rintro g (hg | rfl)
            · exact .base g (Or.inl hg)
            · have hEq : pull id (mul L1' R1') = plus gC aff := funext heq
              rw [hEq]; exact .add (.base gC (Or.inr rfl)) (weaken haff))
          exact decode hp (fun f hf => .base f ⟨f, hf, rfl⟩)
        exact o05_g1_canon_impossible w htail'
      -- Helper: `Aff plane2Inputs` for `E_w(A, α) = a ⊕ w c ⊕ α`
      have hAff_Ew : ∀ (w k0 k1 k2 k3 : Bool),
          Aff plane2Inputs (fun q : Plane2Dom =>
            xor (xor (k0 && (xor (xor q.1.1.a (w && q.1.1.c)) q.1.2.1)) (k1 && q.2.1))
                (xor (k2 && q.2.2) k3)) := fun w k0 k1 k2 k3 => by
        have hEw : Aff plane2Inputs (fun q : Plane2Dom => xor (xor q.1.1.a (w && q.1.1.c)) q.1.2.1) :=
          .add (.base _ (Or.inl ⟨fun u => xor u.1.a (w && u.1.c), Or.inl ⟨fun A => xor A.a (w && A.c), rfl⟩, rfl⟩))
               (.base _ (Or.inl ⟨fun u => u.2.1, Or.inr (Or.inl rfl), rfl⟩))
        have hy0 : Aff plane2Inputs (fun q : Plane2Dom => q.2.1) := .base _ (Or.inr (Or.inl rfl))
        have hy1 : Aff plane2Inputs (fun q : Plane2Dom => q.2.2) := .base _ (Or.inr (Or.inr rfl))
        exact .add (aff_lin2' k0 k1 hEw hy0) (aff_lin2' k2 true hy1 (.konst k3))
      -- Helper: if `L1'` and `R1'` BOTH have constant `E`, kill via Lemma 5.3!
      have hkill_pure_y : c1 = false → d1 = false → (∀ A1 A2, f1 A1 = f1 A2) →
          c2 = false → d2 = false → (∀ A1 A2, f2 A1 = f2 A2) → False :=
        fun hc1 hd1 hf1 hc2 hd2 hf2 =>
          plane2_g1_pure_y_impossible
            (da0 := true) (da1 := false) (db0 := false) (db1 := true)
            (dc0 := false) (dc1 := false) (dd0 := true) (dd1 := false)
            (by decide)
            (fun u1 u2 y0 y1 => by
              simp only [mul, hc1, hd1, hc2, hd2, Bool.false_and, Bool.xor_false, hf1 u1.1 u2.1, hf2 u1.1 u2.1])
            tail
      -- Now split the 6 valid `(l01, l11, l02, l12)` pairs (exact permutations of `{(1,0), (0,1), (1,1)}`!):
      let Z : M := ⟨false, false, false, false⟩
      cases hl01 : l01 <;> cases hl11 : l11 <;> cases hl02 : l02 <;> cases hl12 : l12
      · rcases hne1 with h | h <;> simp [hl01, hl11] at h
      · rcases hne1 with h | h <;> simp [hl01, hl11] at h
      · rcases hne1 with h | h <;> simp [hl01, hl11] at h
      · rcases hne1 with h | h <;> simp [hl01, hl11] at h
      · rcases hne2 with h | h <;> simp [hl02, hl12] at h
      · rcases hne12 with h | h <;> simp [hl01, hl02, hl11, hl12] at h
      · -- `L1' ~ y1`, `R1' ~ y0`: `L1'` has constant `E`, `R1'` has `d2 = 0` and `f2(A) = f2(0) ⊕ c2(a ⊕ w c)`!
        obtain ⟨hc1, hd1, hf1⟩ := hcl1.1 hl01
        obtain ⟨hd2, w, hf2⟩ := hcl2.2 hl02
        cases hc2 : c2
        · exact hkill_pure_y hc1 hd1 hf1 hc2 hd2 (fun A1 A2 => by
            have h := hf2 A1 A2; rw [hc2, Bool.false_and] at h
            cases h1 : f2 A1 <;> cases h2 : f2 A2 <;> simp [h1, h2] at h ⊢)
        · -- `L1' = k1 ⊕ y1`, `R1' = (E_w ⊕ k2) ⊕ y0` -> `L1' * R1' = (E_w ⊕ y0) y1 ⊕ aff`!
          let k1 := f1 Z; let k2 := f2 Z
          exact hkill_canon w (fun q => xor (xor (k1 && xor (xor q.1.1.a (w && q.1.1.c)) q.1.2.1) (k1 && q.2.1))
              (xor (k2 && q.2.2) (k1 && k2))) (hAff_Ew w k1 k1 k2 (k1 && k2)) (fun ⟨⟨A, α, β⟩, y0, y1⟩ => by
            have hf1' : f1 A = k1 := hf1 A Z
            have hf2' : f2 A = xor k2 (xor A.a (w && A.c)) := by
              have h := hf2 A Z; rw [hc2] at h
              simp only [Z, Bool.true_and, Bool.xor_false] at h
              exact bool_xor_eq_sol (f2 A) k2 (xor A.a (w && A.c)) h
            simp only [mul, L1', R1', hl01, hl11, hl02, hl12, hc1, hd1, hc2, hd2, hf1', hf2',
              Bool.false_and, Bool.true_and, Bool.xor_false, Bool.false_xor]
            rw [Bool.xor_assoc k2 (xor A.a (w && A.c)) α]
            generalize xor (xor A.a (w && A.c)) α = Ew
            cases Ew <;> cases k1 <;> cases k2 <;> cases y0 <;> cases y1 <;> rfl)
      · -- `L1' ~ y1`, `R1' ~ y0 ⊕ y1`: `L1' * R1' = (E_w ⊕ y0 ⊕ y1) y1 ⊕ aff = (E_w ⊕ y0 ⊕ 1) y1 ⊕ aff = (E_w ⊕ y0) y1 ⊕ aff'`!
        obtain ⟨hc1, hd1, hf1⟩ := hcl1.1 hl01
        obtain ⟨hd2, w, hf2⟩ := hcl2.2 hl02
        cases hc2 : c2
        · exact hkill_pure_y hc1 hd1 hf1 hc2 hd2 (fun A1 A2 => by
            have h := hf2 A1 A2; rw [hc2, Bool.false_and] at h
            cases h1 : f2 A1 <;> cases h2 : f2 A2 <;> simp [h1, h2] at h ⊢)
        · let k1 := f1 Z; let k2 := f2 Z
          exact hkill_canon w (fun q => xor (xor (k1 && xor (xor q.1.1.a (w && q.1.1.c)) q.1.2.1) (k1 && q.2.1))
              (xor (xor (xor k1 k2) true && q.2.2) (k1 && k2))) (hAff_Ew w k1 k1 (xor (xor k1 k2) true) (k1 && k2))
            (fun ⟨⟨A, α, β⟩, y0, y1⟩ => by
            have hf1' : f1 A = k1 := hf1 A Z
            have hf2' : f2 A = xor k2 (xor A.a (w && A.c)) := by
              have h := hf2 A Z; rw [hc2] at h
              simp only [Z, Bool.true_and, Bool.xor_false] at h
              exact bool_xor_eq_sol (f2 A) k2 (xor A.a (w && A.c)) h
            simp only [mul, L1', R1', hl01, hl11, hl02, hl12, hc1, hd1, hc2, hd2, hf1', hf2',
              Bool.false_and, Bool.true_and, Bool.xor_false, Bool.false_xor]
            rw [Bool.xor_assoc k2 (xor A.a (w && A.c)) α]
            generalize xor (xor A.a (w && A.c)) α = Ew
            cases Ew <;> cases k1 <;> cases k2 <;> cases y0 <;> cases y1 <;> rfl)
      · rcases hne2 with h | h <;> simp [hl02, hl12] at h
      · -- `L1' ~ y0`, `R1' ~ y1`: symmetric to `L1' ~ y1, R1' ~ y0`!
        obtain ⟨hd1, w, hf1⟩ := hcl1.2 hl01
        obtain ⟨hc2, hd2, hf2⟩ := hcl2.1 hl02
        cases hc1 : c1
        · exact hkill_pure_y hc1 hd1 (fun A1 A2 => by
            have h := hf1 A1 A2; rw [hc1, Bool.false_and] at h
            cases h1 : f1 A1 <;> cases h2 : f1 A2 <;> simp [h1, h2] at h ⊢) hc2 hd2 hf2
        · let k1 := f1 Z; let k2 := f2 Z
          exact hkill_canon w (fun q => xor (xor (k2 && xor (xor q.1.1.a (w && q.1.1.c)) q.1.2.1) (k2 && q.2.1))
              (xor (k1 && q.2.2) (k1 && k2))) (hAff_Ew w k2 k2 k1 (k1 && k2)) (fun ⟨⟨A, α, β⟩, y0, y1⟩ => by
            have hf2' : f2 A = k2 := hf2 A Z
            have hf1' : f1 A = xor k1 (xor A.a (w && A.c)) := by
              have h := hf1 A Z; rw [hc1] at h
              simp only [Z, Bool.true_and, Bool.xor_false] at h
              exact bool_xor_eq_sol (f1 A) k1 (xor A.a (w && A.c)) h
            simp only [mul, L1', R1', hl01, hl11, hl02, hl12, hc1, hd1, hc2, hd2, hf1', hf2',
              Bool.false_and, Bool.true_and, Bool.xor_false, Bool.false_xor]
            rw [Bool.xor_assoc k1 (xor A.a (w && A.c)) α]
            generalize xor (xor A.a (w && A.c)) α = Ew
            cases Ew <;> cases k1 <;> cases k2 <;> cases y0 <;> cases y1 <;> rfl)
      · rcases hne12 with h | h <;> simp [hl01, hl02, hl11, hl12] at h
      · -- `L1' ~ y0`, `R1' ~ y0 ⊕ y1`: then `L1' ⊕ R1' ~ y1` has constant `E`!
        obtain ⟨hd1, w, hf1⟩ := hcl1.2 hl01
        obtain ⟨hcS, hdS, hfS⟩ := hclS.1 (by simp [hl01, hl02])
        have hc2 : c2 = c1 := by cases c1 <;> cases c2 <;> simp at hcS ⊢
        have hd2 : d2 = false := by rw [hd1] at hdS; cases d2 <;> simp at hdS ⊢
        cases hc1 : c1
        · rw [hc1] at hc2
          exact hkill_pure_y hc1 hd1
            (fun A1 A2 => by
              have h := hf1 A1 A2; rw [hc1, Bool.false_and] at h
              cases h1 : f1 A1 <;> cases h2 : f1 A2 <;> simp [h1, h2] at h ⊢)
            hc2 hd2 (fun A1 A2 => by
              have h1 := hf1 A1 A2; rw [hc1, Bool.false_and] at h1
              have hS := hfS A1 A2
              cases a1 : f1 A1 <;> cases a2 : f1 A2 <;> cases b1 : f2 A1 <;> cases b2 : f2 A2 <;>
                simp [a1, a2, b1, b2] at h1 hS ⊢)
        · rw [hc1] at hc2
          let k1 := f1 Z; let k2 := f2 Z
          exact hkill_canon w (fun q => xor (xor (xor (xor k1 k2) true && xor (xor q.1.1.a (w && q.1.1.c)) q.1.2.1)
              (xor (xor k1 k2) true && q.2.1)) (xor (k1 && q.2.2) (k1 && k2)))
            (hAff_Ew w (xor (xor k1 k2) true) (xor (xor k1 k2) true) k1 (k1 && k2))
            (fun ⟨⟨A, α, β⟩, y0, y1⟩ => by
            have hf1' : f1 A = xor k1 (xor A.a (w && A.c)) := by
              have h := hf1 A Z; rw [hc1] at h
              simp only [Z, Bool.true_and, Bool.xor_false] at h
              exact bool_xor_eq_sol (f1 A) k1 (xor A.a (w && A.c)) h
            have hf2' : f2 A = xor k2 (xor A.a (w && A.c)) := by
              have hS := hfS A Z; rw [hf1'] at hS
              exact bool_xor_eq_sol2 (f2 A) (xor A.a (w && A.c)) k1 k2 hS
            simp only [mul, L1', R1', hl01, hl11, hl02, hl12, hc1, hd1, hc2, hd2, hf1', hf2',
              Bool.false_and, Bool.true_and, Bool.xor_false]
            rw [Bool.xor_assoc k1 (xor A.a (w && A.c)) α, Bool.xor_assoc k2 (xor A.a (w && A.c)) α]
            generalize xor (xor A.a (w && A.c)) α = Ew
            cases Ew <;> cases k1 <;> cases k2 <;> cases y0 <;> cases y1 <;> rfl)
      · rcases hne2 with h | h <;> simp [hl02, hl12] at h
      · -- `L1' ~ y0 ⊕ y1`, `R1' ~ y1`: symmetric to `L1' ~ y1, R1' ~ y0 ⊕ y1`!
        obtain ⟨hd1, w, hf1⟩ := hcl1.2 hl01
        obtain ⟨hc2, hd2, hf2⟩ := hcl2.1 hl02
        cases hc1 : c1
        · exact hkill_pure_y hc1 hd1 (fun A1 A2 => by
            have h := hf1 A1 A2; rw [hc1, Bool.false_and] at h
            cases h1 : f1 A1 <;> cases h2 : f1 A2 <;> simp [h1, h2] at h ⊢) hc2 hd2 hf2
        · let k1 := f1 Z; let k2 := f2 Z
          exact hkill_canon w (fun q => xor (xor (k2 && xor (xor q.1.1.a (w && q.1.1.c)) q.1.2.1) (k2 && q.2.1))
              (xor (xor (xor k1 k2) true && q.2.2) (k1 && k2))) (hAff_Ew w k2 k2 (xor (xor k1 k2) true) (k1 && k2))
            (fun ⟨⟨A, α, β⟩, y0, y1⟩ => by
            have hf2' : f2 A = k2 := hf2 A Z
            have hf1' : f1 A = xor k1 (xor A.a (w && A.c)) := by
              have h := hf1 A Z; rw [hc1] at h
              simp only [Z, Bool.true_and, Bool.xor_false] at h
              exact bool_xor_eq_sol (f1 A) k1 (xor A.a (w && A.c)) h
            simp only [mul, L1', R1', hl01, hl11, hl02, hl12, hc1, hd1, hc2, hd2, hf1', hf2',
              Bool.false_and, Bool.true_and, Bool.xor_false, Bool.false_xor]
            rw [Bool.xor_assoc k1 (xor A.a (w && A.c)) α]
            generalize xor (xor A.a (w && A.c)) α = Ew
            cases Ew <;> cases k1 <;> cases k2 <;> cases y0 <;> cases y1 <;> rfl)
      · -- `L1' ~ y0 ⊕ y1`, `R1' ~ y0`: symmetric to `L1' ~ y0, R1' ~ y0 ⊕ y1`!
        obtain ⟨hd1, w, hf1⟩ := hcl1.2 hl01
        obtain ⟨hcS, hdS, hfS⟩ := hclS.1 (by simp [hl01, hl02])
        have hc2 : c2 = c1 := by cases c1 <;> cases c2 <;> simp at hcS ⊢
        have hd2 : d2 = false := by rw [hd1] at hdS; cases d2 <;> simp at hdS ⊢
        cases hc1 : c1
        · rw [hc1] at hc2
          exact hkill_pure_y hc1 hd1
            (fun A1 A2 => by
              have h := hf1 A1 A2; rw [hc1, Bool.false_and] at h
              cases h1 : f1 A1 <;> cases h2 : f1 A2 <;> simp [h1, h2] at h ⊢)
            hc2 hd2 (fun A1 A2 => by
              have h1 := hf1 A1 A2; rw [hc1, Bool.false_and] at h1
              have hS := hfS A1 A2
              cases a1 : f1 A1 <;> cases a2 : f1 A2 <;> cases b1 : f2 A1 <;> cases b2 : f2 A2 <;>
                simp [a1, a2, b1, b2] at h1 hS ⊢)
        · rw [hc1] at hc2
          let k1 := f1 Z; let k2 := f2 Z
          exact hkill_canon w (fun q => xor (xor (xor (xor k1 k2) true && xor (xor q.1.1.a (w && q.1.1.c)) q.1.2.1)
              (xor (xor k1 k2) true && q.2.1)) (xor (k2 && q.2.2) (k1 && k2)))
            (hAff_Ew w (xor (xor k1 k2) true) (xor (xor k1 k2) true) k2 (k1 && k2))
            (fun ⟨⟨A, α, β⟩, y0, y1⟩ => by
            have hf1' : f1 A = xor k1 (xor A.a (w && A.c)) := by
              have h := hf1 A Z; rw [hc1] at h
              simp only [Z, Bool.true_and, Bool.xor_false] at h
              exact bool_xor_eq_sol (f1 A) k1 (xor A.a (w && A.c)) h
            have hf2' : f2 A = xor k2 (xor A.a (w && A.c)) := by
              have hS := hfS A Z; rw [hf1'] at hS
              exact bool_xor_eq_sol2 (f2 A) (xor A.a (w && A.c)) k1 k2 hS
            simp only [mul, L1', R1', hl01, hl11, hl02, hl12, hc1, hd1, hc2, hd2, hf1', hf2',
              Bool.false_and, Bool.true_and, Bool.xor_false]
            rw [Bool.xor_assoc k1 (xor A.a (w && A.c)) α, Bool.xor_assoc k2 (xor A.a (w && A.c)) α]
            generalize xor (xor A.a (w && A.c)) α = Ew
            cases Ew <;> cases k1 <;> cases k2 <;> cases y0 <;> cases y1 <;> rfl)
      · rcases hne12 with h | h <;> simp [hl01, hl02, hl11, hl12] at h

/-! ### 6. Direct `4`-Gate Lower Bounds on `O03`, `O04`, `O09` & Complete 67/67 Oracle-`A` Dichotomy -/

/-- Exact `4`-gate lower bound on `rowPlane` (`O03`: `Δ.c = false ∧ Δ.d = false`) via `peel_shared_row_n_block`. -/
theorem o03_oracleA_lower_4 {k : Nat}
    (p : Program k (oracleABlockInputs rowPlane) (oracleABlockOutputs rowPlane)) :
    4 ≤ k := by
  let B : Family M := fun f => ∃ φ : M → Bool, f = φ
  let r0 : Fin 2 := ⟨1, by decide⟩
  let rowU : M → VecN 2 := fun A j => match j.val with | 0 => A.c | _ => A.d
  let emb : SharedRowBlockDom 2 M → OracleABlockDom rowPlane := fun ⟨A, Mat, x⟩ =>
    ⟨A, ⟨xor A.a (Mat ⟨0, by decide⟩ ⟨0, by decide⟩),
         xor A.b (Mat ⟨0, by decide⟩ ⟨1, by decide⟩), false, false⟩,
     ⟨rfl, rfl⟩, x ⟨0, by decide⟩, x ⟨1, by decide⟩⟩
  have hp : Program k (sharedRowBlockInputs r0 B) (sharedRowBlockTargets r0 rowU (fun _ => False)) := by
    have hpull := programPull p emb (C := sharedRowBlockInputs r0 B) (by
      rintro f (⟨φ, rfl⟩ | hΔ | rfl | rfl)
      · exact .base _ (Or.inl ⟨φ, ⟨φ, rfl⟩, rfl⟩)
      · rcases hΔ with rfl | rfl | rfl | rfl
        · exact .add (.base _ (Or.inl ⟨fun A => A.a, ⟨fun A => A.a, rfl⟩, rfl⟩))
                     (.base _ (Or.inr (Or.inl ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by decide, rfl⟩)))
        · exact .add (.base _ (Or.inl ⟨fun A => A.b, ⟨fun A => A.b, rfl⟩, rfl⟩))
                     (.base _ (Or.inr (Or.inl ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, rfl⟩)))
        · exact .konst false
        · exact .konst false
      · exact .base _ (Or.inr (Or.inr ⟨⟨0, by decide⟩, rfl⟩))
      · exact .base _ (Or.inr (Or.inr ⟨⟨1, by decide⟩, rfl⟩)))
    have hfin2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl
    refine decode hpull ?_
    rintro f (⟨_, hF, _⟩ | ⟨i, rfl⟩)
    · exact False.elim hF
    · rcases i with ⟨i, hi⟩
      match i with
      | 0 =>
        refine .base _ ⟨_, Or.inl rfl, funext fun ⟨A, Mat, x⟩ => ?_⟩
        simp only [pull, emb, addM, dotN, hfin2, r0, List.foldr_cons, List.foldr_nil, Bool.xor_false]
        have hne : (⟨0, hi⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by intro h; cases h
        simp only [hne, ↓reduceIte]
        have hx : ∀ a m : Bool, xor a (xor a m) = m := by decide
        rw [hx, hx]
      | 1 =>
        refine .base _ ⟨_, Or.inr rfl, funext fun ⟨A, Mat, x⟩ => ?_⟩
        simp only [pull, emb, addM, dotN, hfin2, r0, rowU, List.foldr_cons, List.foldr_nil, Bool.xor_false, ↓reduceIte]
  have hsurj : ∀ v : VecN 2, ∃ A : M, rowU A = v := fun v =>
    ⟨⟨false, false, v ⟨0, by decide⟩, v ⟨1, by decide⟩⟩, funext fun ⟨j, hj⟩ => by match j with | 0 => rfl | 1 => rfl⟩
  exact (peel_shared_row_n_block r0 B (fun _ => False) rowU hsurj hp).1

/-- Exact `4`-gate lower bound on `colPlane` (`O04`: `Δ.b = false ∧ Δ.d = false`) via `peel_shared_col_n_block`. -/
theorem o04_oracleA_lower_4 {k : Nat}
    (p : Program k (oracleABlockInputs colPlane) (oracleABlockOutputs colPlane)) :
    4 ≤ k := by
  let B : Family M := fun f => ∃ φ : M → Bool, f = φ
  let c0 : Fin 2 := ⟨1, by decide⟩
  let colU : M → VecN 2 := fun A i => match i.val with | 0 => A.b | _ => A.d
  let emb : SharedColBlockDom 2 M → OracleABlockDom colPlane := fun ⟨A, Mat, x⟩ =>
    ⟨A, ⟨xor A.a (Mat ⟨0, by decide⟩ ⟨0, by decide⟩), false,
         xor A.c (Mat ⟨1, by decide⟩ ⟨0, by decide⟩), false⟩,
     ⟨rfl, rfl⟩, x ⟨0, by decide⟩, x ⟨1, by decide⟩⟩
  have hp : Program k (sharedColBlockInputs c0 B) (sharedColBlockTargets c0 colU (fun _ => False)) := by
    have hpull := programPull p emb (C := sharedColBlockInputs c0 B) (by
      rintro f (⟨φ, rfl⟩ | hΔ | rfl | rfl)
      · exact .base _ (Or.inl ⟨φ, ⟨φ, rfl⟩, rfl⟩)
      · rcases hΔ with rfl | rfl | rfl | rfl
        · exact .add (.base _ (Or.inl ⟨fun A => A.a, ⟨fun A => A.a, rfl⟩, rfl⟩))
                     (.base _ (Or.inr (Or.inl ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by decide, rfl⟩)))
        · exact .konst false
        · exact .add (.base _ (Or.inl ⟨fun A => A.c, ⟨fun A => A.c, rfl⟩, rfl⟩))
                     (.base _ (Or.inr (Or.inl ⟨⟨1, by decide⟩, ⟨0, by decide⟩, by decide, rfl⟩)))
        · exact .konst false
      · exact .base _ (Or.inr (Or.inr ⟨⟨0, by decide⟩, rfl⟩))
      · exact .base _ (Or.inr (Or.inr ⟨⟨1, by decide⟩, rfl⟩)))
    have hfin2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl
    refine decode hpull ?_
    rintro f (⟨_, hF, _⟩ | ⟨i, rfl⟩)
    · exact False.elim hF
    · rcases i with ⟨i, hi⟩
      match i with
      | 0 =>
        refine .base _ ⟨_, Or.inl rfl, funext fun ⟨A, Mat, x⟩ => ?_⟩
        simp only [pull, emb, addM, dotN, hfin2, c0, colU, List.foldr_cons, List.foldr_nil, Bool.xor_false]
        have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
        simp only [hne, ↓reduceIte]
        have hx : ∀ a m : Bool, xor a (xor a m) = m := by decide
        rw [hx]
      | 1 =>
        refine .base _ ⟨_, Or.inr rfl, funext fun ⟨A, Mat, x⟩ => ?_⟩
        simp only [pull, emb, addM, dotN, hfin2, c0, colU, List.foldr_cons, List.foldr_nil, Bool.xor_false]
        have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
        simp only [hne, ↓reduceIte]
        have hx : ∀ a m : Bool, xor a (xor a m) = m := by decide
        rw [hx]
  have hsurj : ∀ v : VecN 2, ∃ A : M, colU A = v := fun v =>
    ⟨⟨false, v ⟨0, by decide⟩, false, v ⟨1, by decide⟩⟩, funext fun ⟨i, hi⟩ => by match i with | 0 => rfl | 1 => rfl⟩
  exact (peel_shared_col_n_block c0 B (fun _ => False) colU hsurj hp).1

/-- Exact `4`-gate lower bound on `trPlane` (`O09`: `Δ.a = Δ.d`) via `peel_o09_block_4`. -/
theorem o09_oracleA_lower_4 {k : Nat}
    (p : Program k (oracleABlockInputs trPlane) (oracleABlockOutputs trPlane)) :
    4 ≤ k := by
  let K : Family M := fun f => ∃ φ : M → Bool, f = φ
  let t : M → Bool := fun A => xor A.a A.d
  let emb : M × Bool × Bool × Bool × Bool × Bool → OracleABlockDom trPlane :=
    fun ⟨A, a', b', c', y0, y1⟩ =>
      ⟨A, ⟨xor A.a a', xor A.b b', xor A.c c', xor A.a a'⟩, rfl, y0, y1⟩
  have hp : Program k
      (fun f : Signal (M × Bool × Bool × Bool × Bool × Bool) =>
        (∃ g, K g ∧ f = fun z => g z.1) ∨
        f = (fun z => z.2.1) ∨ f = (fun z => z.2.2.1) ∨
        f = (fun z => z.2.2.2.1) ∨ f = (fun z => z.2.2.2.2.1) ∨ f = (fun z => z.2.2.2.2.2))
      (fun f =>
        (∃ g ∈ ([] : List (Signal M)), f = fun z => g z.1) ∨
        f = (fun z => xor (z.2.1 && z.2.2.2.2.1) (z.2.2.1 && z.2.2.2.2.2)) ∨
        f = (fun z => xor (z.2.2.2.1 && z.2.2.2.2.1) (xor z.2.1 (t z.1) && z.2.2.2.2.2))) := by
    have hpull := programPull p emb (C := fun f : Signal (M × Bool × Bool × Bool × Bool × Bool) =>
      (∃ g, K g ∧ f = fun z => g z.1) ∨
      f = (fun z => z.2.1) ∨ f = (fun z => z.2.2.1) ∨
      f = (fun z => z.2.2.2.1) ∨ f = (fun z => z.2.2.2.2.1) ∨ f = (fun z => z.2.2.2.2.2)) (by
      rintro f (⟨φ, rfl⟩ | hΔ | rfl | rfl)
      · exact .base _ (Or.inl ⟨φ, ⟨φ, rfl⟩, rfl⟩)
      · rcases hΔ with rfl | rfl | rfl | rfl
        · exact .add (.base _ (Or.inl ⟨fun A => A.a, ⟨fun A => A.a, rfl⟩, rfl⟩))
                     (.base _ (Or.inr (Or.inl rfl)))
        · exact .add (.base _ (Or.inl ⟨fun A => A.b, ⟨fun A => A.b, rfl⟩, rfl⟩))
                     (.base _ (Or.inr (Or.inr (Or.inl rfl))))
        · exact .add (.base _ (Or.inl ⟨fun A => A.c, ⟨fun A => A.c, rfl⟩, rfl⟩))
                     (.base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact .add (.base _ (Or.inl ⟨fun A => A.a, ⟨fun A => A.a, rfl⟩, rfl⟩))
                     (.base _ (Or.inr (Or.inl rfl)))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    refine decode hpull ?_
    rintro f (⟨_, hnil, _⟩ | rfl | rfl)
    · cases hnil
    · refine .base _ ⟨_, Or.inl rfl, funext fun ⟨A, a', b', c', y0, y1⟩ => ?_⟩
      simp only [pull, emb, addM]
      have hx : ∀ x y : Bool, xor x (xor x y) = y := by decide
      rw [hx, hx]
    · refine .base _ ⟨_, Or.inr rfl, funext fun ⟨A, a', b', c', y0, y1⟩ => ?_⟩
      simp only [pull, emb, addM, t]
      have hx : ∀ x y : Bool, xor x (xor x y) = y := by decide
      have hd : ∀ a d a' : Bool, xor d (xor a a') = xor a' (xor a d) := by decide
      rw [hx, hd]
  have ht : ∀ b : Bool, ∃ A : M, t A = b := fun b => ⟨⟨b, false, false, false⟩, by simp [t]⟩
  obtain ⟨r, hr, _⟩ := peel_o09_block_4 t ht [] hp
  omega

/-- Exact unrestricted multiplicative complexity `m` for `OracleABlockDom L`. -/
def ExactOracleAMC (L : M → Prop) (m : Nat) : Prop :=
  (∀ {k : Nat}, Program k (oracleABlockInputs L) (oracleABlockOutputs L) → m ≤ k) ∧
  Program m (oracleABlockInputs L) (oracleABlockOutputs L)

/-- **MAIN THEOREM — Complete 67/67 Single-Block Oracle-`A` Sharp Dichotomy (`complete_67_oracleA_dichotomy`):**
    Even when an **arbitrary Boolean oracle of all 4 entries of `A`** (all `65,536` Boolean
    functions of `A`) is given for free, for EVERY one of the `67` linear subspaces `L ≤ M₂(𝔽₂)`:
    * **34 spaces (`OffDiagConjugate L`: `O00, O01, O02, O06`)**: `MC((A ⊕ Δ) y | oracle(A)) = 3` (EXACT);
    * **33 spaces (`¬ OffDiagConjugate L`: `O03, O04, O05, O07, O08, O09, O10`)**: `MC((A ⊕ Δ) y | oracle(A)) = 4` (EXACT)!

    100% pure-algebra proof (zero search, zero `sorry`, zero `native_decide`, standard axioms only). -/
theorem complete_67_oracleA_dichotomy (L : M → Prop) (hL : IsLinearSubspace L) :
    (OffDiagConjugate L ∧ ExactOracleAMC L 3) ∨
    (¬ OffDiagConjugate L ∧ ExactOracleAMC L 4) := by
  by_cases hoff : OffDiagConjugate L
  · left
    obtain ⟨P, Q, hP, hQ, hmap⟩ := hoff
    exact ⟨⟨P, Q, hP, hQ, hmap⟩,
      fun p => oracleA_block_lower_3 hL.1 p,
      oracleA_block_conjugate P Q hP hQ hmap oracleA_offDiag_upper_3⟩
  · right
    refine ⟨hoff, fun p => ?_, oracleA_block_upper_4 L⟩
    rcases non_offdiag_has_obstruction L hL hoff with
      ⟨U, V, hU, hV, hmap⟩ | ⟨U, V, hU, hV, hmap⟩ | ⟨U, V, hU, hV, hmap⟩ |
      ⟨U, V, hU, hV, hmap⟩ | ⟨U, V, hU, hV, hmap⟩
    · exact o03_oracleA_lower_4 (oracleA_block_conjugate U V hU hV hmap p)
    · exact o04_oracleA_lower_4 (oracleA_block_conjugate U V hU hV hmap p)
    · exact o09_oracleA_lower_4 (oracleA_block_conjugate U V hU hV hmap p)
    · exact o05_oracleA_lower_4 (oracleA_block_conjugate U V hU hV hmap p)
    · exact o07_oracleA_lower_4 (oracleA_block_conjugate U V hU hV hmap p)

#print axioms oracleA_offDiag_upper_3
#print axioms oracleA_block_lower_3
#print axioms two_gate_oracle_range_le_4
#print axioms two_gate_single_bit_factorization
#print axioms o03_oracleA_lower_4
#print axioms o04_oracleA_lower_4
#print axioms o05_oracleA_lower_4
#print axioms o07_oracleA_lower_4
#print axioms o09_oracleA_lower_4
#print axioms complete_67_oracleA_dichotomy

end BeyondStrassen.OracleA67Dichotomy
