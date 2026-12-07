import ShareUpperAll
import TwoByTwoBatchLower
import SharedRowColBatchLower
import SharedTraceColLower
import O07ColLower
import O05ColLower

/-! # Complete 67/67 Classification of Linear Difference Spaces for `(A x, A' y)` over `𝔽₂`

    For EVERY linear subspace `L ≤ M₂(𝔽₂)` (all 67 subspaces, across all 11 `(GL₂ × GL₂)`-orbits),
    the exact unrestricted multiplicative complexity of computing `(A x, (A ⊕ Δ) y)` for `Δ ∈ L` is:

      * `7` if and only if `L` is `(GL₂ × GL₂)`-conjugate into the off-diagonal plane
        `{Δ : a = d = 0}` (34 subspaces: `O00` [1], `O01` [9], `O02` [6], `O06` [18]);
      * `8` if and only if `L` is NOT `(GL₂ × GL₂)`-conjugate into `{Δ : a = d = 0}`
        (33 subspaces: `O03` [3], `O04` [3], `O05` [9], `O07` [2], `O08` [9], `O09` [6], `O10` [1]),
        in which case `L` contains a `(GL₂ × GL₂)`-conjugate of one of the 5 minimal obstructions
        `{rowPlane (O03), colPlane (O04), o05Plane (O05), f4Plane (O07), trPlane (O09)}`.

    100% pure-kernel Lean 4 verification: zero `sorry`, zero `native_decide`, standard axioms only. -/
namespace BeyondStrassen.Complete67Classification

open Restriction Matrix ShareUpper ShareUpperAll
open SharedRowColBatchLower SharedTraceColLower O07ColLower O05ColLower

/-! ### 1. Core Definitions -/

/-- A predicate `L : M → Prop` is a linear subspace of `M₂(𝔽₂)` iff it contains `0`
    and is closed under entrywise XOR (`addM`). -/
def IsLinearSubspace (L : M → Prop) : Prop :=
  L Matrix.zero ∧ ∀ X Y, L X → L Y → L (addM X Y)

/-- The canonical off-diagonal plane `{Δ ∈ M₂(𝔽₂) : a = 0 ∧ d = 0}`. -/
def offDiagPlane (Δ : M) : Prop :=
  Δ.a = false ∧ Δ.d = false

/-- `L` is `(GL₂ × GL₂)`-conjugate into `offDiagPlane`. -/
def OffDiagConjugate (L : M → Prop) : Prop :=
  ∃ P Q : M, det P = true ∧ det Q = true ∧
    ∀ Δ, L Δ → offDiagPlane (multiply (multiply P Δ) Q)

/-- `L` contains a `(GL₂ × GL₂)`-conjugate of `P`. -/
def ContainsConjugate (P L : M → Prop) : Prop :=
  ∃ U V : M, det U = true ∧ det V = true ∧
    ∀ Δ, P Δ → L (multiply (multiply U Δ) V)

/-- Exact unrestricted multiplicative complexity `m` for `(A x, (A ⊕ Δ) y)` on `L`. -/
def ExactVecMC (L : M → Prop) (m : Nat) : Prop :=
  (∀ {k : Nat}, Program k (vecSpaceInputs L) (vecSpaceOutputs L) → m ≤ k) ∧
  Program m (vecSpaceInputs L) (vecSpaceOutputs L)

/-! ### 2. Universal Bounds: `7 ≤ MC(L) ≤ 8`, and `MC(L) ≤ 7` for Off-Diagonal-Conjugate `L` -/

/-- Explicit 7-gate XOR-AND circuit for `(A x, A' y)` on the canonical off-diagonal plane
    `offDiagPlane = {Δ : a = d = 0}` via `ShareUpper.batch` with 2 columns. -/
theorem offDiagPlane_vec_upper :
    Program 7 (vecSpaceInputs offDiagPlane) (vecSpaceOutputs offDiagPlane) := by
  let col1 : Column (VecSpaceDom offDiagPlane) :=
    { b := fun z => z.A.b, c := fun z => z.A.c, u := fun z => z.x0, v := fun z => z.x1 }
  let col2 : Column (VecSpaceDom offDiagPlane) :=
    { b := fun z => (addM z.A z.Δ).b, c := fun z => (addM z.A z.Δ).c,
      u := fun z => z.y0, v := fun z => z.y1 }
  have ha : Aff (vecSpaceInputs offDiagPlane) (fun z => z.A.a) := .base _ (Or.inl (Or.inl rfl))
  have hd : Aff (vecSpaceInputs offDiagPlane) (fun z => z.A.d) := .base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
  have hp := ShareUpper.batch ha hd [col1, col2] (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨.base _ (Or.inl (Or.inr (Or.inl rfl))),
             .base _ (Or.inl (Or.inr (Or.inr (Or.inl rfl)))),
             .base _ (Or.inr (Or.inr (Or.inl rfl))),
             .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · exact ⟨.base _ (Or.inr (Or.inl (Or.inr (Or.inl rfl)))),
             .base _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))),
             .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
             .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩)
  apply decode hp
  rintro f (rfl | rfl | rfl | rfl)
  · exact .base _ ⟨col1, .head _, Or.inl rfl⟩
  · exact .base _ ⟨col1, .head _, Or.inr rfl⟩
  · refine .base _ ⟨col2, .tail _ (.head _), Or.inl ?_⟩
    funext z; simp only [top, plus, mul, addM, col2, z.inL.1, Bool.xor_false]
  · refine .base _ ⟨col2, .tail _ (.head _), Or.inr ?_⟩
    funext z; simp only [bot, plus, mul, addM, col2, z.inL.2, Bool.xor_false]

/-- Any `L` that is `(GL₂ × GL₂)`-conjugate into `offDiagPlane` admits a 7-gate circuit. -/
theorem off_diag_conjugate_vec_upper (L : M → Prop) (h : OffDiagConjugate L) :
    Program 7 (vecSpaceInputs L) (vecSpaceOutputs L) := by
  obtain ⟨P, Q, hP, hQ, hsub⟩ := h
  exact vec_space_conjugate_lower P Q hP hQ hsub offDiagPlane_vec_upper

/-- Trivial 8-gate circuit for `(A x, (A ⊕ Δ) y)` on any `L : M → Prop`. -/
theorem all_subspaces_vec_upper_8 (L : M → Prop) :
    Program 8 (vecSpaceInputs L) (vecSpaceOutputs L) := by
  have ha : Aff (vecSpaceInputs L) (fun z => z.A.a) := .base _ (Or.inl (Or.inl rfl))
  have hb : Aff (vecSpaceInputs L) (fun z => z.A.b) := .base _ (Or.inl (Or.inr (Or.inl rfl)))
  have hc : Aff (vecSpaceInputs L) (fun z => z.A.c) := .base _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  have hd : Aff (vecSpaceInputs L) (fun z => z.A.d) := .base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
  have ha' : Aff (vecSpaceInputs L) (fun z => (addM z.A z.Δ).a) := .base _ (Or.inr (Or.inl (Or.inl rfl)))
  have hb' : Aff (vecSpaceInputs L) (fun z => (addM z.A z.Δ).b) := .base _ (Or.inr (Or.inl (Or.inr (Or.inl rfl))))
  have hc' : Aff (vecSpaceInputs L) (fun z => (addM z.A z.Δ).c) := .base _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
  have hd' : Aff (vecSpaceInputs L) (fun z => (addM z.A z.Δ).d) := .base _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
  have hx0 : Aff (vecSpaceInputs L) (fun z => z.x0) := .base _ (Or.inr (Or.inr (Or.inl rfl)))
  have hx1 : Aff (vecSpaceInputs L) (fun z => z.x1) := .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hy0 : Aff (vecSpaceInputs L) (fun z => z.y0) := .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hy1 : Aff (vecSpaceInputs L) (fun z => z.y1) := .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  refine .gate ha hx0
    (.gate (weaken hb) (weaken hx1)
      (.gate (weaken (weaken hc)) (weaken (weaken hx0))
        (.gate (weaken (weaken (weaken hd))) (weaken (weaken (weaken hx1)))
          (.gate (weaken (weaken (weaken (weaken ha')))) (weaken (weaken (weaken (weaken hy0))))
            (.gate (weaken (weaken (weaken (weaken (weaken hb'))))) (weaken (weaken (weaken (weaken (weaken hy1)))))
              (.gate (weaken (weaken (weaken (weaken (weaken (weaken hc')))))) (weaken (weaken (weaken (weaken (weaken (weaken hy0))))))
                (.gate (weaken (weaken (weaken (weaken (weaken (weaken (weaken hd'))))))) (weaken (weaken (weaken (weaken (weaken (weaken (weaken hy1)))))))
                  (.done ?_))))))))
  rintro f (rfl | rfl | rfl | rfl)
  · exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))))))
               (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))))
  · exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))))
               (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
  · exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
               (.base _ (Or.inl (Or.inl (Or.inr rfl))))
  · exact .add (.base _ (Or.inl (Or.inr rfl)))
               (.base _ (Or.inr rfl))

/-- Universal lower bound `7 ≤ k` for every `L` containing `0` (via `TwoByTwoBatchLower` at `c = 2`). -/
theorem all_subspaces_vec_lower_ge_7 (L : M → Prop) (h0 : L Matrix.zero)
    {k : Nat} (p : Program k (vecSpaceInputs L) (vecSpaceOutputs L)) : 7 ≤ k := by
  let emb : TwoByTwoBatchLower.RectDom 2 → VecSpaceDom L := fun z =>
    { A := z.1, Δ := Matrix.zero, inL := h0,
      x0 := z.2.1 ⟨0, by omega⟩, x1 := z.2.2 ⟨0, by omega⟩,
      y0 := z.2.1 ⟨1, by omega⟩, y1 := z.2.2 ⟨1, by omega⟩ }
  have hadd0 : ∀ A : M, addM A Matrix.zero = A := fun ⟨a, b, c, d⟩ => by
    simp [addM, Matrix.zero]
  have hp := programPull p emb (C := TwoByTwoBatchLower.rectInputs 2) (by
    rintro f (hA | hAp | rfl | rfl | rfl | rfl)
    · rcases hA with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inl rfl)
      · exact .base _ (Or.inr (Or.inl rfl))
      · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rcases hAp with rfl | rfl | rfl | rfl
      · have heq : pull emb (fun s : VecSpaceDom L => (addM s.A s.Δ).a) = fun z => z.1.a :=
          funext fun z => by simp [pull, emb, hadd0]
        rw [heq]; exact .base _ (Or.inl rfl)
      · have heq : pull emb (fun s : VecSpaceDom L => (addM s.A s.Δ).b) = fun z => z.1.b :=
          funext fun z => by simp [pull, emb, hadd0]
        rw [heq]; exact .base _ (Or.inr (Or.inl rfl))
      · have heq : pull emb (fun s : VecSpaceDom L => (addM s.A s.Δ).c) = fun z => z.1.c :=
          funext fun z => by simp [pull, emb, hadd0]
        rw [heq]; exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
      · have heq : pull emb (fun s : VecSpaceDom L => (addM s.A s.Δ).d) = fun z => z.1.d :=
          funext fun z => by simp [pull, emb, hadd0]
        rw [heq]; exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨0, by omega⟩, rfl⟩)))))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨0, by omega⟩, rfl⟩)))))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨1, by omega⟩, rfl⟩)))))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨1, by omega⟩, rfl⟩))))))
  have h7 := TwoByTwoBatchLower.two_by_two_batch_lower (c := 2) (by omega) (by
    apply decode hp
    rintro f (⟨⟨j, hj⟩, rfl⟩ | ⟨⟨j, hj⟩, rfl⟩)
    · match j with
      | 0 => exact .base _ ⟨_, Or.inl rfl, rfl⟩
      | 1 => exact .base _ ⟨_, Or.inr (Or.inr (Or.inl rfl)), funext fun z => by simp [pull, emb, hadd0]⟩
      | _ + 2 => omega
    · match j with
      | 0 => exact .base _ ⟨_, Or.inr (Or.inl rfl), rfl⟩
      | 1 => exact .base _ ⟨_, Or.inr (Or.inr (Or.inr rfl)), funext fun z => by simp [pull, emb, hadd0]⟩
      | _ + 2 => omega)
  omega

/-! ### 3. Exact Upper-Triangular Basis Decomposition for Arbitrary `L : M → Prop` -/

def toMask (m : M) : Nat :=
  (if m.a then 1 else 0) + (if m.b then 2 else 0) + (if m.c then 4 else 0) + (if m.d then 8 else 0)

theorem ofMask_toMask (m : M) : ofMask (toMask m) = m := by
  rcases m with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem toMask_ofMask (n : Nat) (hn : n < 16) : toMask (ofMask n) = n := by
  match n with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
  | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
  | _ + 16 => omega

private def lin4 (c0 c1 c2 c3 : Bool) (b0 b1 b2 b3 : M) : M :=
  addM (scaleM c0 b0) (addM (scaleM c1 b1) (addM (scaleM c2 b2) (scaleM c3 b3)))

private def inSpan4 (b0 b1 b2 b3 m : M) : Bool :=
  [false, true].any fun c0 =>
  [false, true].any fun c1 =>
  [false, true].any fun c2 =>
  [false, true].any fun c3 =>
    lin4 c0 c1 c2 c3 b0 b1 b2 b3 == m

private theorem inSpan4_iff (b0 b1 b2 b3 m : M) :
    inSpan4 b0 b1 b2 b3 m = true ↔
      ∃ c0 c1 c2 c3 : Bool, lin4 c0 c1 c2 c3 b0 b1 b2 b3 = m := by
  unfold inSpan4
  simp only [List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq]
  constructor
  · rintro ⟨c0, _, c1, _, c2, _, c3, _, h⟩; exact ⟨c0, c1, c2, c3, h⟩
  · rintro ⟨c0, c1, c2, c3, h⟩
    refine ⟨c0, ?_, c1, ?_, c2, ?_, c3, ?_, h⟩ <;> (cases ‹Bool› <;> simp)

private theorem addM_self_zero (x : M) : addM x x = Matrix.zero := by
  rcases x with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem addM_zero_left (x : M) : addM Matrix.zero x = x := by
  rcases x with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem addM_zero_right (x : M) : addM x Matrix.zero = x := by
  rcases x with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem addM_assoc (x y z : M) : addM (addM x y) z = addM x (addM y z) := by
  rcases x with ⟨a1, b1, c1, d1⟩; rcases y with ⟨a2, b2, c2, d2⟩; rcases z with ⟨a3, b3, c3, d3⟩
  simp only [addM, Bool.xor_assoc]

private theorem addM_comm (x y : M) : addM x y = addM y x := by
  rcases x with ⟨a1, b1, c1, d1⟩; rcases y with ⟨a2, b2, c2, d2⟩
  simp only [addM, Bool.xor_comm]

private theorem addM_cancel_right (x y : M) : addM (addM x y) y = x := by
  rw [addM_assoc, addM_self_zero, addM_zero_right]

private theorem scaleM_mem {L : M → Prop} (hL : IsLinearSubspace L) (c : Bool) {x : M} (hx : L x) :
    L (scaleM c x) := by
  cases c
  · have : scaleM false x = Matrix.zero := by cases x; rfl
    rw [this]; exact hL.1
  · have : scaleM true x = x := by cases x; rfl
    rw [this]; exact hx

/-- Every linear subspace `L : M → Prop` has an upper-triangular generating 4-tuple
    `(r0, r1, r2, r3) ∈ [0,1] × [0,2,3] × [0,4..7] × [0,8..15]`. -/
private theorem exists_triangular_basis (L : M → Prop) (hL : IsLinearSubspace L) :
    ∃ r0 ∈ ([0, 1] : List Nat),
    ∃ r1 ∈ ([0, 2, 3] : List Nat),
    ∃ r2 ∈ ([0, 4, 5, 6, 7] : List Nat),
    ∃ r3 ∈ ([0, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat),
      ∀ m : M, L m ↔ inSpan4 (ofMask r0) (ofMask r1) (ofMask r2) (ofMask r3) m = true := by
  have h0 : ∃ r0 ∈ ([0, 1] : List Nat),
      L (ofMask r0) ∧
      (r0 = 0 → ∀ m : M, m.b = false → m.c = false → m.d = false → L m → m.a = false) ∧
      (r0 ≠ 0 → (ofMask r0).a = true ∧ (ofMask r0).b = false ∧ (ofMask r0).c = false ∧ (ofMask r0).d = false) := by
    by_cases ha : L ⟨true, false, false, false⟩
    · exact ⟨1, by decide, ha, fun h => by omega, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    · refine ⟨0, by decide, hL.1, fun _ m hb hc hd hm => ?_, fun h => absurd rfl h⟩
      rcases m with ⟨a, b, c, d⟩; simp only at hb hc hd; subst hb; subst hc; subst hd
      cases a with | false => rfl | true => exact absurd hm ha
  have h1 : ∃ r1 ∈ ([0, 2, 3] : List Nat),
      L (ofMask r1) ∧
      (r1 = 0 → ∀ m : M, m.c = false → m.d = false → L m → m.b = false) ∧
      (r1 ≠ 0 → (ofMask r1).b = true ∧ (ofMask r1).c = false ∧ (ofMask r1).d = false) := by
    by_cases hb : ∃ a : Bool, L ⟨a, true, false, false⟩
    · obtain ⟨a, hLa⟩ := hb
      cases a
      · exact ⟨2, by decide, hLa, fun h => by omega, fun _ => ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨3, by decide, hLa, fun h => by omega, fun _ => ⟨rfl, rfl, rfl⟩⟩
    · refine ⟨0, by decide, hL.1, fun _ m hc hd hm => ?_, fun h => absurd rfl h⟩
      rcases m with ⟨a, b, c, d⟩; simp only at hc hd; subst hc; subst hd
      cases b with | false => rfl | true => exact absurd ⟨a, hm⟩ hb
  have h2 : ∃ r2 ∈ ([0, 4, 5, 6, 7] : List Nat),
      L (ofMask r2) ∧
      (r2 = 0 → ∀ m : M, m.d = false → L m → m.c = false) ∧
      (r2 ≠ 0 → (ofMask r2).c = true ∧ (ofMask r2).d = false) := by
    by_cases hc : ∃ a b : Bool, L ⟨a, b, true, false⟩
    · obtain ⟨a, b, hLab⟩ := hc
      cases a <;> cases b
      · exact ⟨4, by decide, hLab, fun h => by omega, fun _ => ⟨rfl, rfl⟩⟩
      · exact ⟨6, by decide, hLab, fun h => by omega, fun _ => ⟨rfl, rfl⟩⟩
      · exact ⟨5, by decide, hLab, fun h => by omega, fun _ => ⟨rfl, rfl⟩⟩
      · exact ⟨7, by decide, hLab, fun h => by omega, fun _ => ⟨rfl, rfl⟩⟩
    · refine ⟨0, by decide, hL.1, fun _ m hd hm => ?_, fun h => absurd rfl h⟩
      rcases m with ⟨a, b, c, d⟩; simp only at hd; subst hd
      cases c with | false => rfl | true => exact absurd ⟨a, b, hm⟩ hc
  have h3 : ∃ r3 ∈ ([0, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat),
      L (ofMask r3) ∧
      (r3 = 0 → ∀ m : M, L m → m.d = false) ∧
      (r3 ≠ 0 → (ofMask r3).d = true) := by
    by_cases hd : ∃ a b c : Bool, L ⟨a, b, c, true⟩
    · obtain ⟨a, b, c, hLabc⟩ := hd
      cases a <;> cases b <;> cases c
      · exact ⟨8, by decide, hLabc, fun h => by omega, fun _ => rfl⟩
      · exact ⟨12, by decide, hLabc, fun h => by omega, fun _ => rfl⟩
      · exact ⟨10, by decide, hLabc, fun h => by omega, fun _ => rfl⟩
      · exact ⟨14, by decide, hLabc, fun h => by omega, fun _ => rfl⟩
      · exact ⟨9, by decide, hLabc, fun h => by omega, fun _ => rfl⟩
      · exact ⟨13, by decide, hLabc, fun h => by omega, fun _ => rfl⟩
      · exact ⟨11, by decide, hLabc, fun h => by omega, fun _ => rfl⟩
      · exact ⟨15, by decide, hLabc, fun h => by omega, fun _ => rfl⟩
    · refine ⟨0, by decide, hL.1, fun _ m hm => ?_, fun h => absurd rfl h⟩
      rcases m with ⟨a, b, c, d⟩
      cases d with | false => rfl | true => exact absurd ⟨a, b, c, hm⟩ hd
  obtain ⟨r0, hr0, hL0, h0z, h0nz⟩ := h0
  obtain ⟨r1, hr1, hL1, h1z, h1nz⟩ := h1
  obtain ⟨r2, hr2, hL2, h2z, h2nz⟩ := h2
  obtain ⟨r3, hr3, hL3, h3z, h3nz⟩ := h3
  let b0 := ofMask r0; let b1 := ofMask r1; let b2 := ofMask r2; let b3 := ofMask r3
  refine ⟨r0, hr0, r1, hr1, r2, hr2, r3, hr3, fun m => ?_⟩
  rw [inSpan4_iff]
  constructor
  · intro hm
    -- Eliminate d using b3
    have hd_step : ∃ c3 : Bool, L (addM m (scaleM c3 b3)) ∧ (addM m (scaleM c3 b3)).d = false := by
      cases hmd : m.d with
      | false =>
        refine ⟨false, ?_, ?_⟩
        · have : scaleM false b3 = Matrix.zero := by cases b3; rfl
          rw [this, addM_zero_right]; exact hm
        · simp [addM, scaleM, hmd]
      | true =>
        have hr3nz : r3 ≠ 0 := fun hz => by have := h3z hz m hm; rw [hmd] at this; cases this
        have hbd : b3.d = true := h3nz hr3nz
        refine ⟨true, hL.2 m _ hm (scaleM_mem hL true hL3), ?_⟩
        simp [addM, scaleM, hmd, hbd]
    obtain ⟨c3, hm3, hm3d⟩ := hd_step
    let m3 := addM m (scaleM c3 b3)
    -- Eliminate c using b2
    have hc_step : ∃ c2 : Bool, L (addM m3 (scaleM c2 b2)) ∧
        (addM m3 (scaleM c2 b2)).c = false ∧ (addM m3 (scaleM c2 b2)).d = false := by
      cases hmc : m3.c with
      | false =>
        refine ⟨false, ?_, ?_, ?_⟩
        · have : scaleM false b2 = Matrix.zero := by cases b2; rfl
          rw [this, addM_zero_right]; exact hm3
        · simp [addM, scaleM, hmc]
        · show xor m3.d (false && b2.d) = false; rw [hm3d]; rfl
      | true =>
        have hr2nz : r2 ≠ 0 := fun hz => by have := h2z hz m3 hm3d hm3; rw [hmc] at this; cases this
        obtain ⟨hbc, hbd⟩ := h2nz hr2nz
        refine ⟨true, hL.2 m3 _ hm3 (scaleM_mem hL true hL2), ?_, ?_⟩
        · show xor m3.c (true && b2.c) = false; rw [hmc, show b2.c = true from hbc]; rfl
        · show xor m3.d (true && b2.d) = false; rw [hm3d, show b2.d = false from hbd]; rfl
    obtain ⟨c2, hm2, hm2c, hm2d⟩ := hc_step
    let m2 := addM m3 (scaleM c2 b2)
    -- Eliminate b using b1
    have hb_step : ∃ c1 : Bool, L (addM m2 (scaleM c1 b1)) ∧
        (addM m2 (scaleM c1 b1)).b = false ∧ (addM m2 (scaleM c1 b1)).c = false ∧ (addM m2 (scaleM c1 b1)).d = false := by
      cases hmb : m2.b with
      | false =>
        refine ⟨false, ?_, ?_, ?_, ?_⟩
        · have : scaleM false b1 = Matrix.zero := by cases b1; rfl
          rw [this, addM_zero_right]; exact hm2
        · simp [addM, scaleM, hmb]
        · show xor m2.c (false && b1.c) = false; rw [hm2c]; rfl
        · show xor m2.d (false && b1.d) = false; rw [hm2d]; rfl
      | true =>
        have hr1nz : r1 ≠ 0 := fun hz => by have := h1z hz m2 hm2c hm2d hm2; rw [hmb] at this; cases this
        obtain ⟨hbb, hbc, hbd⟩ := h1nz hr1nz
        refine ⟨true, hL.2 m2 _ hm2 (scaleM_mem hL true hL1), ?_, ?_, ?_⟩
        · show xor m2.b (true && b1.b) = false; rw [hmb, show b1.b = true from hbb]; rfl
        · show xor m2.c (true && b1.c) = false; rw [hm2c, show b1.c = false from hbc]; rfl
        · show xor m2.d (true && b1.d) = false; rw [hm2d, show b1.d = false from hbd]; rfl
    obtain ⟨c1, hm1, hm1b, hm1c, hm1d⟩ := hb_step
    let m1 := addM m2 (scaleM c1 b1)
    -- Eliminate a using b0
    have ha_step : ∃ c0 : Bool, addM m1 (scaleM c0 b0) = Matrix.zero := by
      cases hma : m1.a with
      | false =>
        refine ⟨false, ?_⟩
        show M.mk (xor m1.a (false && b0.a)) (xor m1.b (false && b0.b))
                  (xor m1.c (false && b0.c)) (xor m1.d (false && b0.d)) = M.mk false false false false
        rw [hma, hm1b, hm1c, hm1d]; rfl
      | true =>
        have hr0nz : r0 ≠ 0 := fun hz => by have := h0z hz m1 hm1b hm1c hm1d hm1; rw [hma] at this; cases this
        obtain ⟨hba, hbb, hbc, hbd⟩ := h0nz hr0nz
        refine ⟨true, ?_⟩
        show M.mk (xor m1.a (true && b0.a)) (xor m1.b (true && b0.b))
                  (xor m1.c (true && b0.c)) (xor m1.d (true && b0.d)) = M.mk false false false false
        rw [hma, hm1b, hm1c, hm1d, show b0.a = true from hba, show b0.b = false from hbb,
            show b0.c = false from hbc, show b0.d = false from hbd]; rfl
    obtain ⟨c0, hm0⟩ := ha_step
    refine ⟨c0, c1, c2, c3, ?_⟩
    -- Reconstruct m = lin4 c0 c1 c2 c3 b0 b1 b2 b3 from addM m1 (scaleM c0 b0) = 0
    have e0 : m1 = scaleM c0 b0 := by
      have := congrArg (fun x => addM x (scaleM c0 b0)) hm0
      rw [addM_cancel_right, addM_zero_left] at this; exact this
    have e1 : m2 = addM (scaleM c0 b0) (scaleM c1 b1) := by
      have := congrArg (fun x => addM x (scaleM c1 b1)) e0
      dsimp only [m1] at this; rw [addM_cancel_right] at this; exact this
    have e2 : m3 = addM (scaleM c0 b0) (addM (scaleM c1 b1) (scaleM c2 b2)) := by
      have := congrArg (fun x => addM x (scaleM c2 b2)) e1
      dsimp only [m2] at this; rw [addM_cancel_right, addM_assoc] at this; exact this
    have e3 : m = addM (scaleM c0 b0) (addM (scaleM c1 b1) (addM (scaleM c2 b2) (scaleM c3 b3))) := by
      have := congrArg (fun x => addM x (scaleM c3 b3)) e2
      dsimp only [m3] at this; rw [addM_cancel_right, addM_assoc, addM_assoc] at this; exact this
    exact e3.symm
  · rintro ⟨c0, c1, c2, c3, rfl⟩
    exact hL.2 _ _ (scaleM_mem hL c0 hL0)
      (hL.2 _ _ (scaleM_mem hL c1 hL1)
        (hL.2 _ _ (scaleM_mem hL c2 hL2) (scaleM_mem hL c3 hL3)))

/-! ### 4. Pure-Kernel Exhaustive Classification of All 67 Subspaces -/

def span4Mask (r0 r1 r2 r3 : Nat) : Nat :=
  let s0 := (1 <<< 0) ||| (1 <<< r0)
  let s1 := s0 ||| (1 <<< r1) ||| (1 <<< (r0 ^^^ r1))
  let s2 := s1 ||| (1 <<< r2) ||| (1 <<< (r0 ^^^ r2)) ||| (1 <<< (r1 ^^^ r2)) ||| (1 <<< (r0 ^^^ r1 ^^^ r2))
  s2 ||| (1 <<< r3) ||| (1 <<< (r0 ^^^ r3)) ||| (1 <<< (r1 ^^^ r3)) ||| (1 <<< (r0 ^^^ r1 ^^^ r3)) |||
    (1 <<< (r2 ^^^ r3)) ||| (1 <<< (r0 ^^^ r2 ^^^ r3)) ||| (1 <<< (r1 ^^^ r2 ^^^ r3)) ||| (1 <<< (r0 ^^^ r1 ^^^ r2 ^^^ r3))

def isRowM (m : M) : Bool := !m.c && !m.d
def isColM (m : M) : Bool := !m.b && !m.d
def isO05M (m : M) : Bool := !m.c && (m.a == m.d)
def isO07M (m : M) : Bool := (m.b == m.c) && !(xor m.a (xor m.b m.d))
def isTrM (m : M) : Bool := m.a == m.d

def hasMask (mask : Nat) (m : M) : Bool := mask.testBit (toMask m)

def isOffDiagConjMask (mask : Nat) : Bool :=
  gl2.any fun P => gl2.any fun Q =>
    allM.all fun Δ => !hasMask mask Δ || isOffDiagM (multiply (multiply P Δ) Q)

def containsConjOf (pred : M → Bool) (mask : Nat) : Bool :=
  gl2.any fun P => gl2.any fun Q =>
    allM.all fun Δ => !pred Δ || hasMask mask (multiply (multiply P Δ) Q)

def hasAnyObstructionMask (mask : Nat) : Bool :=
  containsConjOf isRowM mask ||
  containsConjOf isColM mask ||
  containsConjOf isO05M mask ||
  containsConjOf isO07M mask ||
  containsConjOf isTrM mask

/-- Canonical 16-bit membership masks of all 67 subspaces (one per RREF basis in `allRREF4`). -/
def allSubspaceMasks67 : List Nat :=
  [0, 1].flatMap fun r0 =>
  [0, 2, 3].flatMap fun r1 =>
  [0, 4, 5, 6, 7].flatMap fun r2 =>
  ([0, 8, 9, 10, 11, 12, 13, 14, 15].filter (fun r3 => isRREF4 r0 r1 r2 r3)).map
    (fun r3 => span4Mask r0 r1 r2 r3)

def isDirectSum4sMask (mask : Nat) : Bool :=
  containsConjOf isRowM mask ||
  containsConjOf isColM mask ||
  containsConjOf isTrM mask

def isO05OrO07OnlyMask (mask : Nat) : Bool :=
  !isOffDiagConjMask mask && !isDirectSum4sMask mask &&
  (containsConjOf isO05M mask || containsConjOf isO07M mask)

/-- Exact count of the 67 distinct linear subspaces of `M₂(𝔽₂)`:
    34 off-diagonal-conjugate (`MC = 7` at `s = 2`, `3s + 1` for all `s ≥ 1`),
    22 exact direct-sum (`O03 [3] ∪ O04 [3] ∪ O08 [9] ∪ O09 [6] ∪ O10 [1]`, `4s` for all `s ≥ 0`),
    11 remaining obstructed (`O05 [9] ∪ O07 [2]`, `8` at `s = 2`, `3s + 2 ≤ MC ≤ 4s` for all `s ≥ 2`). -/
theorem census_67_classification :
    allSubspaceMasks67.length = 67 ∧
    allSubspaceMasks67.Nodup ∧
    (allSubspaceMasks67.filter isOffDiagConjMask).length = 34 ∧
    (allSubspaceMasks67.filter (fun m => !isOffDiagConjMask m)).length = 33 ∧
    (allSubspaceMasks67.filter hasAnyObstructionMask).length = 33 ∧
    (allSubspaceMasks67.filter isDirectSum4sMask).length = 22 ∧
    (allSubspaceMasks67.filter isO05OrO07OnlyMask).length = 11 := by
  decide

/-- Every triangular generating tuple `(r0, r1, r2, r3)` lands in `allSubspaceMasks67`. -/
private theorem all_270_in_67 :
    ([0, 1].all fun r0 =>
     [0, 2, 3].all fun r1 =>
     [0, 4, 5, 6, 7].all fun r2 =>
     [0, 8, 9, 10, 11, 12, 13, 14, 15].all fun r3 =>
       allSubspaceMasks67.contains (span4Mask r0 r1 r2 r3)) = true := by
  decide

/-- Every one of the 67 linear subspaces is EITHER off-diagonal-conjugate OR contains
    a `(GL₂ × GL₂)`-conjugate of one of the 5 minimal obstructions `{O03, O04, O05, O07, O09}`. -/
private theorem all_67_covered :
    allSubspaceMasks67.all (fun mask => isOffDiagConjMask mask || hasAnyObstructionMask mask) = true := by
  decide

/-- Helper: `hasMask (span4Mask r0 r1 r2 r3) m = inSpan4 (ofMask r0) (ofMask r1) (ofMask r2) (ofMask r3) m`. -/
private theorem hasMask_span4Mask (r0 r1 r2 r3 : Nat)
    (hr0 : r0 < 16) (hr1 : r1 < 16) (hr2 : r2 < 16) (hr3 : r3 < 16) (m : M) :
    hasMask (span4Mask r0 r1 r2 r3) m = inSpan4 (ofMask r0) (ofMask r1) (ofMask r2) (ofMask r3) m := by
  have h1bit : ∀ k j : Nat, (1 <<< k).testBit j = (k == j) := fun k j => by
    rw [Nat.testBit_shiftLeft]
    by_cases hkj : k = j
    · subst hkj; simp
    · rw [beq_false_of_ne hkj]
      by_cases hle : k ≤ j
      · cases hd : j - k with
        | zero => omega
        | succ d => simp [hle, Nat.testBit_succ]
      · simp [hle]
  have hxor : ∀ a b : Nat, a < 16 → b < 16 →
      toMask (addM (ofMask a) (ofMask b)) = a ^^^ b := by
    intro a b ha hb
    have hfin : ∀ i j : Fin 16, toMask (addM (ofMask i.val) (ofMask j.val)) = i.val ^^^ j.val := by decide
    exact hfin ⟨a, ha⟩ ⟨b, hb⟩
  have hxor_lt : ∀ a b : Nat, a < 16 → b < 16 → a ^^^ b < 16 := by
    intro a b ha hb
    have hfin : ∀ i j : Fin 16, i.val ^^^ j.val < 16 := by decide
    exact hfin ⟨a, ha⟩ ⟨b, hb⟩
  have hlin : ∀ c0 c1 c2 c3 : Bool,
      toMask (lin4 c0 c1 c2 c3 (ofMask r0) (ofMask r1) (ofMask r2) (ofMask r3)) =
        (if c0 then r0 else 0) ^^^ (if c1 then r1 else 0) ^^^
        (if c2 then r2 else 0) ^^^ (if c3 then r3 else 0) := by
    intro c0 c1 c2 c3
    have hsc : ∀ (c : Bool) (r : Nat), scaleM c (ofMask r) = ofMask (if c then r else 0) := fun c r => by
      cases c <;> simp [scaleM, ofMask]
    unfold lin4
    rw [hsc c0 r0, hsc c1 r1, hsc c2 r2, hsc c3 r3]
    have hlt0 : (if c0 then r0 else 0) < 16 := by split <;> omega
    have hlt1 : (if c1 then r1 else 0) < 16 := by split <;> omega
    have hlt2 : (if c2 then r2 else 0) < 16 := by split <;> omega
    have hlt3 : (if c3 then r3 else 0) < 16 := by split <;> omega
    have h23 := hxor _ _ hlt2 hlt3
    have h23_lt := hxor_lt _ _ hlt2 hlt3
    have e23 : addM (ofMask (if c2 then r2 else 0)) (ofMask (if c3 then r3 else 0)) =
        ofMask ((if c2 then r2 else 0) ^^^ (if c3 then r3 else 0)) := by rw [← h23, ofMask_toMask]
    rw [e23]
    have h123 := hxor _ _ hlt1 h23_lt
    have h123_lt := hxor_lt _ _ hlt1 h23_lt
    have e123 : addM (ofMask (if c1 then r1 else 0)) (ofMask ((if c2 then r2 else 0) ^^^ (if c3 then r3 else 0))) =
        ofMask ((if c1 then r1 else 0) ^^^ ((if c2 then r2 else 0) ^^^ (if c3 then r3 else 0))) := by
      rw [← h123, ofMask_toMask]
    rw [e123, hxor _ _ hlt0 h123_lt]
    simp only [Nat.xor_assoc]
  have h16 : ∀ x : M, (x == m) = (toMask x == toMask m) := fun x => by
    by_cases h : x = m
    · subst h; simp
    · rw [beq_false_of_ne h]
      symm; apply beq_false_of_ne; intro ht; apply h; rw [← ofMask_toMask x, ← ofMask_toMask m, ht]
  unfold hasMask span4Mask inSpan4
  simp only [Nat.testBit_or, h1bit, List.any_cons, List.any_nil, Bool.or_false, h16, hlin,
    Bool.false_eq_true, ↓reduceIte, Nat.zero_xor, Nat.xor_zero]
  generalize toMask m = tm
  generalize (0 == tm) = b00
  generalize (r0 == tm) = b01
  generalize (r1 == tm) = b02
  generalize (r0 ^^^ r1 == tm) = b03
  generalize (r2 == tm) = b04
  generalize (r0 ^^^ r2 == tm) = b05
  generalize (r1 ^^^ r2 == tm) = b06
  generalize (r0 ^^^ r1 ^^^ r2 == tm) = b07
  generalize (r3 == tm) = b08
  generalize (r0 ^^^ r3 == tm) = b09
  generalize (r1 ^^^ r3 == tm) = b10
  generalize (r0 ^^^ r1 ^^^ r3 == tm) = b11
  generalize (r2 ^^^ r3 == tm) = b12
  generalize (r0 ^^^ r2 ^^^ r3 == tm) = b13
  generalize (r1 ^^^ r2 ^^^ r3 == tm) = b14
  generalize (r0 ^^^ r1 ^^^ r2 ^^^ r3 == tm) = b15
  simp only [Bool.or_comm, Bool.or_left_comm]

theorem mem_allM (m : M) : m ∈ allM := by
  rcases m with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem mem_gl2_iff (P : M) : P ∈ gl2 ↔ det P = true := by
  constructor
  · intro h; exact (List.mem_filter.mp h).2
  · intro h; exact List.mem_filter.mpr ⟨mem_allM P, h⟩

theorem containsConjOf_sound {pred : M → Bool} {Pprop : M → Prop}
    (hpred : ∀ Δ, Pprop Δ → pred Δ = true)
    {L : M → Prop} {mask : Nat} (hLmask : ∀ m, L m ↔ hasMask mask m = true)
    (h : containsConjOf pred mask = true) :
    ContainsConjugate Pprop L := by
  unfold containsConjOf at h
  obtain ⟨P, hPm, hQex⟩ := List.any_eq_true.mp h
  obtain ⟨Q, hQm, hall⟩ := List.any_eq_true.mp hQex
  refine ⟨P, Q, (List.mem_filter.mp hPm).2, (List.mem_filter.mp hQm).2, fun Δ hΔ => ?_⟩
  have h0 := List.all_eq_true.mp hall Δ (mem_allM Δ)
  rw [hpred Δ hΔ] at h0
  simp only [Bool.not_true, Bool.false_or] at h0
  exact (hLmask _).mpr h0

theorem containsConjOf_iff {pred : M → Bool} {Pprop : M → Prop}
    (hpred : ∀ Δ, Pprop Δ ↔ pred Δ = true)
    {L : M → Prop} {mask : Nat} (hLmask : ∀ m, L m ↔ hasMask mask m = true) :
    containsConjOf pred mask = true ↔ ContainsConjugate Pprop L := by
  constructor
  · exact containsConjOf_sound (fun Δ h => (hpred Δ).mp h) hLmask
  · rintro ⟨P, Q, hP, hQ, hsub⟩
    unfold containsConjOf
    refine List.any_eq_true.mpr ⟨P, (mem_gl2_iff P).mpr hP,
      List.any_eq_true.mpr ⟨Q, (mem_gl2_iff Q).mpr hQ,
        List.all_eq_true.mpr fun Δ _ => ?_⟩⟩
    cases hp : pred Δ
    · simp
    · simp only [Bool.not_true, Bool.false_or]
      exact (hLmask _).mp (hsub Δ ((hpred Δ).mpr hp))

theorem isOffDiagConjMask_iff {L : M → Prop} {mask : Nat}
    (hLmask : ∀ m, L m ↔ hasMask mask m = true) :
    isOffDiagConjMask mask = true ↔ OffDiagConjugate L := by
  constructor
  · intro hoff
    unfold isOffDiagConjMask at hoff
    obtain ⟨P, hPm, hQex⟩ := List.any_eq_true.mp hoff
    obtain ⟨Q, hQm, hall⟩ := List.any_eq_true.mp hQex
    refine ⟨P, Q, (List.mem_filter.mp hPm).2, (List.mem_filter.mp hQm).2, fun Δ hΔ => ?_⟩
    have h0 := List.all_eq_true.mp hall Δ (mem_allM Δ)
    rw [(hLmask Δ).mp hΔ] at h0
    simp only [Bool.not_true, Bool.false_or, isOffDiagM, Bool.and_eq_true, Bool.not_eq_true'] at h0
    exact h0
  · rintro ⟨P, Q, hP, hQ, hsub⟩
    unfold isOffDiagConjMask
    refine List.any_eq_true.mpr ⟨P, (mem_gl2_iff P).mpr hP,
      List.any_eq_true.mpr ⟨Q, (mem_gl2_iff Q).mpr hQ,
        List.all_eq_true.mpr fun Δ _ => ?_⟩⟩
    cases hm : hasMask mask Δ
    · simp
    · have h0 := hsub Δ ((hLmask Δ).mpr hm)
      simp [isOffDiagM, h0.1, h0.2]

/-- **Universal `Bool ↔ Prop` 67-Subspace Representation Theorem:**
    Every linear subspace `L : M → Prop` equals `hasMask mask · = true` for a canonical
    bitmask `mask ∈ allSubspaceMasks67`. -/
theorem exists_mask_in_67 (L : M → Prop) (hL : IsLinearSubspace L) :
    ∃ mask ∈ allSubspaceMasks67, ∀ m : M, L m ↔ hasMask mask m = true := by
  obtain ⟨r0, hr0, r1, hr1, r2, hr2, r3, hr3, hspan⟩ := exists_triangular_basis L hL
  have hr0_lt : r0 < 16 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr0; rcases hr0 with rfl|rfl <;> omega
  have hr1_lt : r1 < 16 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl|rfl|rfl <;> omega
  have hr2_lt : r2 < 16 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr2; rcases hr2 with rfl|rfl|rfl|rfl|rfl <;> omega
  have hr3_lt : r3 < 16 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr3; rcases hr3 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  refine ⟨span4Mask r0 r1 r2 r3, ?_, fun m => by
    rw [hspan m, hasMask_span4Mask r0 r1 r2 r3 hr0_lt hr1_lt hr2_lt hr3_lt]⟩
  have h0 := List.all_eq_true.mp all_270_in_67 r0 hr0
  have h1 := List.all_eq_true.mp h0 r1 hr1
  have h2 := List.all_eq_true.mp h1 r2 hr2
  have h3 := List.all_eq_true.mp h2 r3 hr3
  exact List.elem_iff.mp h3

private theorem all_67_are_subspaces :
    allSubspaceMasks67.all (fun mask =>
      hasMask mask Matrix.zero &&
      allM.all (fun x => allM.all (fun y =>
        !(hasMask mask x && hasMask mask y) || hasMask mask (addM x y)))) = true := by
  decide

/-- Every canonical bitmask in `allSubspaceMasks67` defines a genuine linear subspace of `M₂(𝔽₂)`. -/
theorem mask_in_67_isLinearSubspace (mask : Nat) (hmem : mask ∈ allSubspaceMasks67) :
    IsLinearSubspace (fun m => hasMask mask m = true) := by
  have h := List.all_eq_true.mp all_67_are_subspaces mask hmem
  rcases Bool.and_eq_true_iff.mp h with ⟨h0, hadd⟩
  refine ⟨h0, fun x y hx hy => ?_⟩
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hadd x (mem_allM x)) y (mem_allM y)
  simp only [hx, hy, Bool.and_self, Bool.not_true, Bool.false_or] at h1
  exact h1

/-! ### 5. Exact 11-Orbit Breakdown (`O00..O10`) -/

/-- Exact GL₂ × GL₂ orbit census:
    * `MC = 7` (34 spaces): `O00` (1), `O01` (9), `O02` (6), `O06` (18);
    * `MC = 8` (33 spaces): `O03` (3), `O04` (3), `O05` (9), `O07` (2), `O08` (9), `O09` (6), `O10` (1). -/
def maskPopCount (mask : Nat) : Nat :=
  allM.foldl (fun acc m => if hasMask mask m then acc + 1 else acc) 0

def isSameOrbitMask (m1 m2 : Nat) : Bool :=
  gl2.any fun P => gl2.any fun Q =>
    allM.all fun Δ => hasMask m1 Δ == hasMask m2 (multiply (multiply P Δ) Q)

def orbitSize (repMask : Nat) : Nat :=
  (allSubspaceMasks67.filter (fun m => isSameOrbitMask repMask m)).length

theorem census_11_orbits :
    -- MC = 7 orbits (sum = 34):
    orbitSize (span4Mask 0 0 0 0) = 1 ∧     -- O00: {0}
    orbitSize (span4Mask 1 0 0 0) = 9 ∧     -- O01: 1D rank-1 lines
    orbitSize (span4Mask 0 0 0 9) = 6 ∧     -- O02: 1D invertible lines
    orbitSize (span4Mask 0 2 4 0) = 18 ∧    -- O06: 2D off-diagonal plane (1 invertible)
    -- MC = 8 orbits (sum = 33):
    orbitSize (span4Mask 1 2 0 0) = 3 ∧     -- O03: 2D shared-row plane (0 invertibles)
    orbitSize (span4Mask 1 0 4 0) = 3 ∧     -- O04: 2D shared-column plane (0 invertibles)
    orbitSize (span4Mask 0 2 0 9) = 9 ∧     -- O05: 2D span(I, E12) (2 invertibles)
    orbitSize (span4Mask 0 0 7 9) = 2 ∧     -- O07: 2D F4 field plane (3 invertibles)
    orbitSize (span4Mask 1 2 4 0) = 9 ∧     -- O08: 3D zero-entry hyperplanes
    orbitSize (span4Mask 0 2 4 9) = 6 ∧     -- O09: 3D shared-trace hyperplanes
    orbitSize (span4Mask 1 2 4 8) = 1 := by -- O10: full space M2(F2)
  decide

/-! ### 6. Master Classification Theorems (All 67/67 Subspaces) -/

/-- **5-Obstruction Structural Theorem:** Every linear subspace `L ≤ M₂(𝔽₂)` that is NOT
    `(GL₂ × GL₂)`-conjugate into `offDiagPlane` contains a `(GL₂ × GL₂)`-conjugate of one
    of the 5 minimal obstructions (`rowPlane`, `colPlane`, `trPlane`, `o05Plane`, `f4Plane`). -/
theorem non_offdiag_has_obstruction (L : M → Prop) (hL : IsLinearSubspace L)
    (hnot : ¬ OffDiagConjugate L) :
    ContainsConjugate rowPlane L ∨
    ContainsConjugate colPlane L ∨
    ContainsConjugate trPlane L ∨
    ContainsConjugate o05Plane L ∨
    ContainsConjugate f4Plane L := by
  obtain ⟨r0, hr0, r1, hr1, r2, hr2, r3, hr3, hspan⟩ := exists_triangular_basis L hL
  have hr0_lt : r0 < 16 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr0; rcases hr0 with rfl|rfl <;> omega
  have hr1_lt : r1 < 16 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl|rfl|rfl <;> omega
  have hr2_lt : r2 < 16 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr2; rcases hr2 with rfl|rfl|rfl|rfl|rfl <;> omega
  have hr3_lt : r3 < 16 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr3; rcases hr3 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  let mask := span4Mask r0 r1 r2 r3
  have hLmask : ∀ m : M, L m ↔ hasMask mask m = true := fun m => by
    rw [hspan m]; simp only [mask, hasMask_span4Mask r0 r1 r2 r3 hr0_lt hr1_lt hr2_lt hr3_lt]
  have hmem67 : mask ∈ allSubspaceMasks67 := by
    have h0 := List.all_eq_true.mp all_270_in_67 r0 hr0
    have h1 := List.all_eq_true.mp h0 r1 hr1
    have h2 := List.all_eq_true.mp h1 r2 hr2
    have h3 := List.all_eq_true.mp h2 r3 hr3
    exact List.elem_iff.mp h3
  have hcov := List.all_eq_true.mp all_67_covered mask hmem67
  rcases Bool.or_eq_true_iff.mp hcov with hoff | hobs
  · exfalso; apply hnot
    unfold isOffDiagConjMask at hoff
    obtain ⟨P, hPm, hQex⟩ := List.any_eq_true.mp hoff
    obtain ⟨Q, hQm, hall⟩ := List.any_eq_true.mp hQex
    refine ⟨P, Q, (List.mem_filter.mp hPm).2, (List.mem_filter.mp hQm).2, fun Δ hΔ => ?_⟩
    have h0 := List.all_eq_true.mp hall Δ (mem_allM Δ)
    rw [(hLmask Δ).mp hΔ] at h0
    simp only [Bool.not_true, Bool.false_or, isOffDiagM, Bool.and_eq_true, Bool.not_eq_true'] at h0
    exact h0
  · unfold hasAnyObstructionMask at hobs
    simp only [Bool.or_eq_true] at hobs
    rcases hobs with (((hrow | hcol) | ho05) | ho07) | htr
    · exact Or.inl (containsConjOf_sound
        (Pprop := rowPlane) (fun Δ h => by simp [isRowM, h.1, h.2]) hLmask hrow)
    · exact Or.inr (Or.inl (containsConjOf_sound
        (Pprop := colPlane) (fun Δ h => by simp [isColM, h.1, h.2]) hLmask hcol))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (containsConjOf_sound
        (Pprop := o05Plane) (fun Δ h => by simp [isO05M, h.1, h.2]) hLmask ho05))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (containsConjOf_sound
        (Pprop := f4Plane) (fun Δ h => by rcases Δ with ⟨a, b, c, d⟩; simp only [f4Plane, isO07M] at h ⊢; cases a <;> cases b <;> cases c <;> cases d <;> simp_all) hLmask ho07))))
    · exact Or.inr (Or.inr (Or.inl (containsConjOf_sound
        (Pprop := trPlane) (fun Δ h => by simp only [isTrM]; exact beq_iff_eq.mpr h) hLmask htr)))

/-- **Structural Obstruction Theorem:** Every linear subspace `L ≤ M₂(𝔽₂)` that is NOT
    `(GL₂ × GL₂)`-conjugate into `offDiagPlane` contains a `(GL₂ × GL₂)`-conjugate of one
    of the 5 minimal obstructions (`rowPlane`, `colPlane`, `o05Plane`, `f4Plane`, `trPlane`),
    hence has unrestricted multiplicative complexity `≥ 8` for `(A x, A' y)`. -/
theorem non_offdiag_vec_lower_8 (L : M → Prop) (hL : IsLinearSubspace L)
    (hnot : ¬ OffDiagConjugate L)
    {k : Nat} (p : Program k (vecSpaceInputs L) (vecSpaceOutputs L)) : 8 ≤ k := by
  rcases non_offdiag_has_obstruction L hL hnot with
      ⟨P, Q, hP, hQ, hsub⟩ | ⟨P, Q, hP, hQ, hsub⟩ | ⟨P, Q, hP, hQ, hsub⟩ |
      ⟨P, Q, hP, hQ, hsub⟩ | ⟨P, Q, hP, hQ, hsub⟩
  · exact all_O03_O04_O08_vec_lower L ⟨P, Q, hP, hQ, Or.inl hsub⟩ p
  · exact all_O03_O04_O08_vec_lower L ⟨P, Q, hP, hQ, Or.inr hsub⟩ p
  · exact all_6_shared_trace_col_lower L ⟨P, Q, hP, hQ, hsub⟩ p
  · exact all_9_O05_spaces_col_lower L ⟨P, Q, hP, hQ, hsub⟩ p
  · exact all_2_O07_spaces_col_lower L ⟨P, Q, hP, hQ, hsub⟩ p

/-- **Complete 67/67 Classification Theorem (Exact Dichotomy):**
    For EVERY linear subspace `L ≤ M₂(𝔽₂)`, the exact unrestricted multiplicative complexity
    of `(A x, (A ⊕ Δ) y)` is `7` if `L` is `(GL₂ × GL₂)`-conjugate into the off-diagonal plane
    `{Δ : a = d = 0}`, and `8` otherwise. -/
theorem complete_67_classification (L : M → Prop) (hL : IsLinearSubspace L) :
    (OffDiagConjugate L ∧ ExactVecMC L 7) ∨
    (¬ OffDiagConjugate L ∧ ExactVecMC L 8) := by
  by_cases hoff : OffDiagConjugate L
  · exact Or.inl ⟨hoff, all_subspaces_vec_lower_ge_7 L hL.1, off_diag_conjugate_vec_upper L hoff⟩
  · exact Or.inr ⟨hoff, non_offdiag_vec_lower_8 L hL hoff, all_subspaces_vec_upper_8 L⟩

/-- Exact characterization of `MC(L) = 7`. -/
theorem exact_mc_eq_7_iff (L : M → Prop) (hL : IsLinearSubspace L) :
    ExactVecMC L 7 ↔ OffDiagConjugate L := by
  constructor
  · intro h7
    exact Classical.byContradiction fun hnot => by
      have h8 := non_offdiag_vec_lower_8 L hL hnot h7.2
      omega
  · intro hoff
    exact ⟨all_subspaces_vec_lower_ge_7 L hL.1, off_diag_conjugate_vec_upper L hoff⟩

/-- Exact characterization of `MC(L) = 8`. -/
theorem exact_mc_eq_8_iff (L : M → Prop) (hL : IsLinearSubspace L) :
    ExactVecMC L 8 ↔ ¬ OffDiagConjugate L := by
  constructor
  · intro h8 hoff
    have hle := h8.1 (off_diag_conjugate_vec_upper L hoff)
    omega
  · intro hnot
    exact ⟨non_offdiag_vec_lower_8 L hL hnot, all_subspaces_vec_upper_8 L⟩

#print axioms offDiagPlane_vec_upper
#print axioms off_diag_conjugate_vec_upper
#print axioms all_subspaces_vec_upper_8
#print axioms all_subspaces_vec_lower_ge_7
#print axioms census_67_classification
#print axioms census_11_orbits
#print axioms non_offdiag_has_obstruction
#print axioms non_offdiag_vec_lower_8
#print axioms containsConjOf_iff
#print axioms isOffDiagConjMask_iff
#print axioms exists_mask_in_67
#print axioms mask_in_67_isLinearSubspace
#print axioms complete_67_classification
#print axioms exact_mc_eq_7_iff
#print axioms exact_mc_eq_8_iff

end BeyondStrassen.Complete67Classification
