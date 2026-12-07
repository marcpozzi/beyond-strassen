import GeneralNDirectSum
import AllSBatchClassification

/-! # General `n × n` Rank-1 & Rank-2 Hyperplane Exact Direct-Sum Theorem (`MC = n² s`),
    Arbitrary-Base Hybrid Theorem (`+ n² m`), All-`n` Embedded `2 × 2` Classification,
    and Explicit `3 × 3` 343/511-Hyperplane Theorem

    Pure-kernel, zero-search Lean 4 formalization establishing:

    1. **General `n × n` Outer-Frame `(2m + 1)`-Gate Inductive Block Peel (`peel_outer_frame`,
       `peel_to_subblock`):**
       For ANY `r ≤ n` and ANY `n × n` matrix-vector block `(A, x)` over an arbitrary base
       `(U, B, rest)` whose constraint is supported on the top-left `r × r` submatrix,
       eliminating the outer frame peels `n² - r²` unrestricted AND gates while leaving `B`,
       `rest`, and the exact residual `r × r` block completely untouched.

    2. **General `n × n` Rank-1 & Rank-2 Hyperplane Exact Direct-Sum Theorem (`MC = n² s`):**
       For ALL `n ≥ 2`, ALL `s ≥ 0`, and EVERY nonzero `Φ ∈ M_n(𝔽₂)` of rank `1` or `2`
       (both via `(GL_n × GL_n)`-equivalence to `diag₁` / `diag₂` AND constructively proved for
       every rank-1 outer product `u ⊗ v` and every rank-2 sum `u₁ ⊗ v₁ ⊕ u₂ ⊗ v₂`):
         `MC(A₁ x₁, …, Aₛ xₛ | tr(Φ Aᵢ) = tr(Φ Aⱼ)) = n² s`
       — even when an arbitrary Boolean oracle of `tr(Φ A₁)` is given for free!

    3. **General `n × n` Arbitrary-Base Hybrid Direct Sum (`+ n² m`):**
       Attaching `m` additional `n × n` matrix-vector blocks sharing any rank-1 or rank-2
       hyperplane functional `tr(Φ Aᵢ) = t(u)` (with surjective `t : U → Bool`) to ANY base
       `(U, B, rest)` (finite `rest`) adds at least `n² m` unrestricted AND gates.

    4. **All-`n` Embedded `2 × 2` 67/67 Subspace Lift (`embedded_2x2_all_n_67_classification`):**
       Lifts the complete `2 × 2` all-`s` 67-subspace trichotomy (`AllSBatchClassification`)
       to ALL `n ≥ 2` for every `n × n` difference space constrained on a `2 × 2` submatrix:
       * 34 spaces (`O00, O01, O02, O06`): exact `(n² - 1) s + 1` for all `s ≥ 1`;
       * 22 spaces (`O03, O04, O08, O09, O10`): exact `n² s` for all `s ≥ 0`;
       * 11 spaces (`O05, O07`): exact `2 n²` at `s = 2`, and `[(n² - 1) s + 2, n² s]` for `s ≥ 2`.

    5. **Explicit `3 × 3` 343/511-Hyperplane Theorem (`three_by_three_343_of_511_hyperplanes_exact`):**
       Out of all `511` nonzero hyperplanes of `M₃(𝔽₂)`, exact count `49` have rank `1` and
       exact count `294` have rank `2` (`343 / 511 = 67.1%`), and EVERY ONE of those `343`
       hyperplanes satisfies exact `MC = 9 s` for ALL `s ≥ 0` (raw and arbitrary oracle).

    Zero `sorry`, zero `native_decide`, standard axioms only. -/
namespace BeyondStrassen.GeneralNRank2DirectSum

open BeyondStrassen.Restriction
open BeyondStrassen.GeneralNDirectSum
open BeyondStrassen.AllSBatchClassification

/-! ### 1. General `n × n` Matrix Algebra over `𝔽₂` & `GL_n × GL_n` Conjugation -/

/-- Matrix multiplication over `𝔽₂` on `MatN n`. -/
def matMulN (n : Nat) (P A : MatN n) : MatN n :=
  fun i j => dotN n (P i) (fun k => A k j)

/-- Identity matrix in `MatN n`. -/
def idMatN (n : Nat) : MatN n :=
  fun i j => i == j

/-- Entrywise XOR of two `n × n` matrices. -/
def addMatN (n : Nat) (A B : MatN n) : MatN n :=
  fun i j => xor (A i j) (B i j)

/-- Transpose of an `n × n` matrix. -/
def transMatN (n : Nat) (A : MatN n) : MatN n :=
  fun i j => A j i

/-- Trace of the matrix product `Φ · A`: `tr(Φ A) = ⊕_{i,j} Φ_{i,j} A_{j,i}`. -/
def trProdN (n : Nat) (Φ A : MatN n) : Bool :=
  (List.finRange n).foldr (fun i acc => xor (dotN n (Φ i) (fun j => A j i)) acc) false

/-- Invertibility in `GL_n(𝔽₂)`. -/
def InvertibleN (n : Nat) (P : MatN n) : Prop :=
  ∃ Pinv : MatN n, matMulN n Pinv P = idMatN n ∧ matMulN n P Pinv = idMatN n

/-- Canonical rank-1 diagonal matrix `E_{0,0}` (for `1 ≤ n`). -/
def diag1Mat (n : Nat) : MatN n :=
  fun i j => (i.val == 0) && (j.val == 0)

/-- Canonical rank-2 diagonal matrix `E_{0,0} ⊕ E_{1,1}` (for `2 ≤ n`). -/
def diag2Mat (n : Nat) : MatN n :=
  fun i j => ((i.val == 0) && (j.val == 0)) || ((i.val == 1) && (j.val == 1))

private theorem xor_foldr_add {α : Type} :
    ∀ (L : List α) (f g : α → Bool),
      L.foldr (fun x acc => xor (xor (f x) (g x)) acc) false =
      xor (L.foldr (fun x acc => xor (f x) acc) false)
          (L.foldr (fun x acc => xor (g x) acc) false)
  | [], _, _ => rfl
  | x :: xs, f, g => by
    simp only [List.foldr_cons, xor_foldr_add xs f g]
    generalize f x = a; generalize g x = b
    generalize xs.foldr (fun x acc => xor (f x) acc) false = c
    generalize xs.foldr (fun x acc => xor (g x) acc) false = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem xor_foldr_and_left {α : Type} (c : Bool) :
    ∀ (L : List α) (f : α → Bool),
      (c && L.foldr (fun x acc => xor (f x) acc) false) =
      L.foldr (fun x acc => xor (c && f x) acc) false
  | [], _ => by cases c <;> rfl
  | x :: xs, f => by
    simp only [List.foldr_cons]
    cases c
    · simp only [Bool.false_and, Bool.false_xor]
      have ih := xor_foldr_and_left false xs f
      simp only [Bool.false_and, Bool.false_xor] at ih
      exact ih
    · simp only [Bool.true_and]

private theorem xor_foldr_and_right {α : Type} (c : Bool) (L : List α) (f : α → Bool) :
    (L.foldr (fun x acc => xor (f x) acc) false && c) =
    L.foldr (fun x acc => xor (f x && c) acc) false := by
  rw [Bool.and_comm, xor_foldr_and_left]
  congr 1; funext x acc; rw [Bool.and_comm]

private theorem xor_foldr_swap {α β : Type} :
    ∀ (L1 : List α) (L2 : List β) (f : α → β → Bool),
      L1.foldr (fun a acc1 => xor (L2.foldr (fun b acc2 => xor (f a b) acc2) false) acc1) false =
      L2.foldr (fun b acc2 => xor (L1.foldr (fun a acc1 => xor (f a b) acc1) false) acc2) false
  | [], L2, f => by
    induction L2 with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.foldr_cons, List.foldr_nil, Bool.false_xor] at ih ⊢
      exact ih
  | a :: as, L2, f => by
    simp only [List.foldr_cons]
    rw [xor_foldr_swap as L2 f, ← xor_foldr_add L2]

private theorem xor_foldr_false {α : Type} :
    ∀ (L : List α) (f : α → Bool), (∀ x ∈ L, f x = false) →
      L.foldr (fun x acc => xor (f x) acc) false = false
  | [], _, _ => rfl
  | x :: xs, f, h => by
    simp [List.foldr_cons, h x (.head _), xor_foldr_false xs f (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem xor_foldr_single {α : Type} [DecidableEq α] (a : α) :
    ∀ (L : List α), L.Nodup → a ∈ L →
      ∀ (f : α → Bool), (∀ x ∈ L, x ≠ a → f x = false) →
        L.foldr (fun x acc => xor (f x) acc) false = f a
  | [], _, ha, _, _ => by cases ha
  | x :: xs, hnd, ha, f, hz => by
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    simp only [List.foldr_cons]
    by_cases hxa : x = a
    · subst hxa
      rw [xor_foldr_false xs f (fun y hy => hz y (List.mem_cons_of_mem _ hy) (fun h => hx_not (h ▸ hy)))]
      simp
    · have ha_xs : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | htl
        · exact absurd rfl hxa
        · exact htl
      rw [hz x (.head _) hxa, Bool.false_xor]
      exact xor_foldr_single a xs hnd_xs ha_xs f (fun y hy => hz y (List.mem_cons_of_mem _ hy))

theorem dotN_comm (n : Nat) (a b : VecN n) : dotN n a b = dotN n b a := by
  unfold dotN
  congr 1; funext j acc; rw [Bool.and_comm]

theorem dotN_add_left (n : Nat) (a b c : VecN n) :
    dotN n (fun j => xor (a j) (b j)) c = xor (dotN n a c) (dotN n b c) := by
  unfold dotN
  have h : (fun j acc => xor (xor (a j) (b j) && c j) acc) =
           (fun j acc => xor (xor (a j && c j) (b j && c j)) acc) := by
    funext j acc; cases a j <;> cases b j <;> cases c j <;> rfl
  rw [h]; exact xor_foldr_add (List.finRange n) (fun j => a j && c j) (fun j => b j && c j)

theorem dotN_add_right (n : Nat) (a b c : VecN n) :
    dotN n a (fun j => xor (b j) (c j)) = xor (dotN n a b) (dotN n a c) := by
  rw [dotN_comm, dotN_add_left, dotN_comm n b a, dotN_comm n c a]

theorem matVecN_assoc (n : Nat) (P A : MatN n) (x : VecN n) :
    matVecN n (matMulN n P A) x = matVecN n P (matVecN n A x) := by
  funext i
  simp only [matVecN, matMulN, dotN]
  calc (List.finRange n).foldr (fun j acc =>
          xor ((List.finRange n).foldr (fun k acc2 => xor (P i k && A k j) acc2) false && x j) acc) false
      = (List.finRange n).foldr (fun j acc =>
          xor ((List.finRange n).foldr (fun k acc2 => xor ((P i k && A k j) && x j) acc2) false) acc) false := by
        congr 1; funext j acc; rw [xor_foldr_and_right]
    _ = (List.finRange n).foldr (fun k acc =>
          xor ((List.finRange n).foldr (fun j acc2 => xor ((P i k && A k j) && x j) acc2) false) acc) false :=
        xor_foldr_swap (List.finRange n) (List.finRange n) (fun j k => (P i k && A k j) && x j)
    _ = (List.finRange n).foldr (fun k acc =>
          xor (P i k && (List.finRange n).foldr (fun j acc2 => xor (A k j && x j) acc2) false) acc) false := by
        congr 1; funext k acc
        rw [xor_foldr_and_left]
        congr 1; congr 1; funext j acc2; rw [Bool.and_assoc]

theorem matVecN_id (n : Nat) (x : VecN n) : matVecN n (idMatN n) x = x := by
  funext i
  simp only [matVecN, idMatN, dotN]
  have h := xor_foldr_single i (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)
    (fun j => (i == j) && x j) (fun j _ hji => by
      have hne : (i == j) = false := beq_false_of_ne (Ne.symm hji)
      simp [hne])
  simpa using h

theorem matMulN_assoc (n : Nat) (P A Q : MatN n) :
    matMulN n (matMulN n P A) Q = matMulN n P (matMulN n A Q) := by
  funext i j
  have h := congrFun (matVecN_assoc n P A (fun k => Q k j)) i
  exact h

theorem matMulN_add_left (n : Nat) (A B C : MatN n) :
    matMulN n (addMatN n A B) C = addMatN n (matMulN n A C) (matMulN n B C) := by
  funext i j; exact dotN_add_left n (A i) (B i) (fun k => C k j)

theorem matMulN_add_right (n : Nat) (A B C : MatN n) :
    matMulN n A (addMatN n B C) = addMatN n (matMulN n A B) (matMulN n A C) := by
  funext i j; exact dotN_add_right n (A i) (fun k => B k j) (fun k => C k j)

theorem matMulN_id_left (n : Nat) (A : MatN n) : matMulN n (idMatN n) A = A := by
  funext i j; exact congrFun (matVecN_id n (fun k => A k j)) i

theorem matMulN_id_right (n : Nat) (A : MatN n) : matMulN n A (idMatN n) = A := by
  funext i j
  simp only [matMulN, idMatN, dotN]
  have h := xor_foldr_single j (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j)
    (fun k => A i k && (k == j)) (fun k _ hkj => by
      have hne : (k == j) = false := beq_false_of_ne hkj
      simp [hne])
  simpa using h

theorem trProdN_add_right (n : Nat) (Φ A B : MatN n) :
    trProdN n Φ (addMatN n A B) = xor (trProdN n Φ A) (trProdN n Φ B) := by
  unfold trProdN
  have h : (fun i acc => xor (dotN n (Φ i) (fun j => addMatN n A B j i)) acc) =
           (fun i acc => xor (xor (dotN n (Φ i) (fun j => A j i)) (dotN n (Φ i) (fun j => B j i))) acc) := by
    funext i acc
    change xor (dotN n (Φ i) (fun j => xor (A j i) (B j i))) acc = _
    rw [dotN_add_right]
  rw [h]
  exact xor_foldr_add (List.finRange n)
    (fun i => dotN n (Φ i) (fun j => A j i))
    (fun i => dotN n (Φ i) (fun j => B j i))

theorem trProdN_comm (n : Nat) (A B : MatN n) : trProdN n A B = trProdN n B A := by
  unfold trProdN dotN
  rw [xor_foldr_swap]
  congr 1; funext j acc; congr 1; congr 1; funext i acc2; rw [Bool.and_comm]

theorem trProdN_mul_left (n : Nat) (Φ P A : MatN n) :
    trProdN n Φ (matMulN n P A) = trProdN n (matMulN n Φ P) A := by
  unfold trProdN
  have hL : ∀ i, dotN n (Φ i) (fun j => matMulN n P A j i) =
      (List.finRange n).foldr (fun k acc =>
        xor ((List.finRange n).foldr (fun j acc2 => xor (Φ i j && P j k && A k i) acc2) false) acc) false := by
    intro i
    simp only [matMulN, dotN]
    calc (List.finRange n).foldr (fun j acc =>
            xor (Φ i j && (List.finRange n).foldr (fun k acc2 => xor (P j k && A k i) acc2) false) acc) false
        = (List.finRange n).foldr (fun j acc =>
            xor ((List.finRange n).foldr (fun k acc2 => xor (Φ i j && (P j k && A k i)) acc2) false) acc) false := by
          congr 1; funext j acc; rw [xor_foldr_and_left]
      _ = (List.finRange n).foldr (fun k acc =>
            xor ((List.finRange n).foldr (fun j acc2 => xor (Φ i j && (P j k && A k i)) acc2) false) acc) false :=
          xor_foldr_swap (List.finRange n) (List.finRange n) (fun j k => Φ i j && (P j k && A k i))
      _ = _ := by congr 1; funext k acc; congr 1; congr 1; funext j acc2; rw [Bool.and_assoc]
  have hR : ∀ i, dotN n (matMulN n Φ P i) (fun k => A k i) =
      (List.finRange n).foldr (fun k acc =>
        xor ((List.finRange n).foldr (fun j acc2 => xor (Φ i j && P j k && A k i) acc2) false) acc) false := by
    intro i
    simp only [matMulN, dotN]
    congr 1; funext k acc; rw [xor_foldr_and_right]
  congr 1; funext i acc; rw [hL i, hR i]

theorem trProdN_cycle (n : Nat) (Φ P A Q : MatN n) :
    trProdN n Φ (matMulN n P (matMulN n A Q)) =
    trProdN n (matMulN n Q (matMulN n Φ P)) A := by
  rw [trProdN_mul_left, trProdN_comm, ← trProdN_mul_left, trProdN_comm]

theorem invertibleN_mul {n : Nat} {P Q : MatN n}
    (hP : InvertibleN n P) (hQ : InvertibleN n Q) : InvertibleN n (matMulN n P Q) := by
  obtain ⟨Pi, hPi1, hPi2⟩ := hP
  obtain ⟨Qi, hQi1, hQi2⟩ := hQ
  refine ⟨matMulN n Qi Pi, ?_, ?_⟩
  · rw [matMulN_assoc, ← matMulN_assoc n Pi P Q, hPi1, matMulN_id_left, hQi1]
  · rw [matMulN_assoc, ← matMulN_assoc n Q Qi Pi, hQi2, matMulN_id_left, hPi2]

theorem invertibleN_id (n : Nat) : InvertibleN n (idMatN n) :=
  ⟨idMatN n, matMulN_id_left n _, matMulN_id_left n _⟩

theorem trProdN_diag1 {n : Nat} (hn : 1 ≤ n) (A : MatN n) :
    trProdN n (diag1Mat n) A = A ⟨0, hn⟩ ⟨0, hn⟩ := by
  unfold trProdN diag1Mat dotN
  have h0 : (⟨0, hn⟩ : Fin n) ∈ List.finRange n := List.mem_finRange _
  rw [xor_foldr_single ⟨0, hn⟩ (List.finRange n) (List.nodup_finRange n) h0]
  · rw [xor_foldr_single ⟨0, hn⟩ (List.finRange n) (List.nodup_finRange n) h0]
    · simp
    · intro j _ hj
      have hjne : (j.val == 0) = false := beq_false_of_ne (fun h => hj (Fin.ext h))
      simp [hjne]
  · intro i _ hi
    have hine : (i.val == 0) = false := beq_false_of_ne (fun h => hi (Fin.ext h))
    exact xor_foldr_false (List.finRange n) _ (fun j _ => by simp [hine])

theorem trProdN_diag2 {n : Nat} (hn : 2 ≤ n) (A : MatN n) :
    trProdN n (diag2Mat n) A = xor (A ⟨0, by omega⟩ ⟨0, by omega⟩) (A ⟨1, by omega⟩ ⟨1, by omega⟩) := by
  let f0 : Fin n → Bool := fun i =>
    (List.finRange n).foldr (fun j acc => xor (((i.val == 0) && (j.val == 0)) && A j i) acc) false
  let f1 : Fin n → Bool := fun i =>
    (List.finRange n).foldr (fun j acc => xor (((i.val == 1) && (j.val == 1)) && A j i) acc) false
  have hsplit : trProdN n (diag2Mat n) A =
      xor ((List.finRange n).foldr (fun i acc => xor (f0 i) acc) false)
          ((List.finRange n).foldr (fun i acc => xor (f1 i) acc) false) := by
    unfold trProdN diag2Mat dotN
    have hinner : ∀ i : Fin n,
        (List.finRange n).foldr (fun j acc =>
          xor ((((i.val == 0) && (j.val == 0)) || ((i.val == 1) && (j.val == 1))) && A j i) acc) false =
        xor (f0 i) (f1 i) := by
      intro i
      have hdisj : ∀ j : Fin n,
          ((((i.val == 0) && (j.val == 0)) || ((i.val == 1) && (j.val == 1))) && A j i) =
          xor (((i.val == 0) && (j.val == 0)) && A j i) (((i.val == 1) && (j.val == 1)) && A j i) := by
        intro j
        by_cases h0 : i.val = 0
        · simp [h0]
        · have h0b : (i.val == 0) = false := beq_false_of_ne h0
          simp [h0b]
      have hfn : (fun j acc =>
          xor ((((i.val == 0) && (j.val == 0)) || ((i.val == 1) && (j.val == 1))) && A j i) acc) =
          (fun j acc => xor (xor (((i.val == 0) && (j.val == 0)) && A j i)
                                 (((i.val == 1) && (j.val == 1)) && A j i)) acc) := by
        funext j acc; rw [hdisj j]
      rw [hfn]
      exact xor_foldr_add (List.finRange n) _ _
    have hfn2 : (fun i acc => xor ((List.finRange n).foldr (fun j acc2 =>
          xor ((((i.val == 0) && (j.val == 0)) || ((i.val == 1) && (j.val == 1))) && A j i) acc2) false) acc) =
          (fun i acc => xor (xor (f0 i) (f1 i)) acc) := by
      funext i acc; rw [hinner i]
    rw [hfn2]
    exact xor_foldr_add (List.finRange n) f0 f1
  rw [hsplit]
  have hf0 : (List.finRange n).foldr (fun i acc => xor (f0 i) acc) false =
      A ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ List.finRange n := List.mem_finRange _
    rw [xor_foldr_single ⟨0, by omega⟩ (List.finRange n) (List.nodup_finRange n) h0]
    · simp only [f0]
      rw [xor_foldr_single ⟨0, by omega⟩ (List.finRange n) (List.nodup_finRange n) h0]
      · simp
      · intro j _ hj
        have hjne : (j.val == 0) = false := beq_false_of_ne (fun h => hj (Fin.ext h))
        simp [hjne]
    · intro i _ hi
      have hine : (i.val == 0) = false := beq_false_of_ne (fun h => hi (Fin.ext h))
      exact xor_foldr_false (List.finRange n) _ (fun j _ => by simp [hine])
  have hf1 : (List.finRange n).foldr (fun i acc => xor (f1 i) acc) false =
      A ⟨1, by omega⟩ ⟨1, by omega⟩ := by
    have h1 : (⟨1, by omega⟩ : Fin n) ∈ List.finRange n := List.mem_finRange _
    rw [xor_foldr_single ⟨1, by omega⟩ (List.finRange n) (List.nodup_finRange n) h1]
    · simp only [f1]
      rw [xor_foldr_single ⟨1, by omega⟩ (List.finRange n) (List.nodup_finRange n) h1]
      · simp
      · intro j _ hj
        have hjne : (j.val == 1) = false := beq_false_of_ne (fun h => hj (Fin.ext h))
        simp [hjne]
    · intro i _ hi
      have hine : (i.val == 1) = false := beq_false_of_ne (fun h => hi (Fin.ext h))
      exact xor_foldr_false (List.finRange n) _ (fun j _ => by simp [hine])
  rw [hf0, hf1]

private theorem aff_foldr_xor {X α : Type} {B : Family X} :
    ∀ (L : List α) (f : α → Signal X), (∀ a ∈ L, Aff B (f a)) →
      Aff B (fun z => L.foldr (fun a acc => xor (f a z) acc) false)
  | [], _, _ => .konst false
  | a :: as, f, hf =>
    .add (hf a (.head _)) (aff_foldr_xor as f (fun b hb => hf b (List.mem_cons_of_mem _ hb)))

private theorem aff_const_and {X : Type} {B : Family X} (c : Bool) {s : Signal X} (hs : Aff B s) :
    Aff B (fun z => c && s z) := by
  cases c
  · simpa using (Aff.konst false (B := B))
  · simpa using hs

private theorem aff_dotN_const_left {X : Type} {n : Nat} {B : Family X}
    (c : VecN n) (s : Fin n → Signal X) (hs : ∀ j, Aff B (s j)) :
    Aff B (fun z => dotN n c (fun j => s j z)) := by
  unfold dotN
  exact aff_foldr_xor (List.finRange n) (fun j z => c j && s j z)
    (fun j _ => aff_const_and (c j) (hs j))

private theorem aff_dotN_const_right {X : Type} {n : Nat} {B : Family X}
    (s : Fin n → Signal X) (c : VecN n) (hs : ∀ j, Aff B (s j)) :
    Aff B (fun z => dotN n (fun j => s j z) c) := by
  have heq : (fun z => dotN n (fun j => s j z) c) = (fun z => dotN n c (fun j => s j z)) :=
    funext fun z => dotN_comm n _ _
  rw [heq]; exact aff_dotN_const_left c s hs

/-! ### 2. Constructive Self-Inverse Elementary Matrices (`rank 1` & `rank 2` → `diag1` / `diag2`) -/

/-- Swap matrix exchanging coordinates `p` and `q` (self-inverse over `𝔽₂`). -/
def swapMat (n : Nat) (p q : Fin n) : MatN n :=
  fun i j =>
    if i = p then (j == q)
    else if i = q then (j == p)
    else (j == i)

theorem swapMat_mul_vec (n : Nat) (p q : Fin n) (v : VecN n) :
    matVecN n (swapMat n p q) v = fun i => if i = p then v q else if i = q then v p else v i := by
  funext i
  simp only [matVecN, swapMat, dotN]
  by_cases hip : i = p
  · subst hip; simp only [↓reduceIte]
    have h := xor_foldr_single q (List.finRange n) (List.nodup_finRange n) (List.mem_finRange q)
      (fun j => (j == q) && v j) (fun j _ hj => by simp [beq_false_of_ne hj])
    simpa using h
  · by_cases hiq : i = q
    · subst hiq; simp only [hip, ↓reduceIte]
      have h := xor_foldr_single p (List.finRange n) (List.nodup_finRange n) (List.mem_finRange p)
        (fun j => (j == p) && v j) (fun j _ hj => by simp [beq_false_of_ne hj])
      simpa using h
    · simp only [hip, hiq, ↓reduceIte]
      have h := xor_foldr_single i (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)
        (fun j => (j == i) && v j) (fun j _ hj => by simp [beq_false_of_ne hj])
      simpa using h

theorem swapMat_inv (n : Nat) (p q : Fin n) : InvertibleN n (swapMat n p q) := by
  have hsq : matMulN n (swapMat n p q) (swapMat n p q) = idMatN n := by
    funext i j
    have h1 : matMulN n (swapMat n p q) (swapMat n p q) i j =
        matVecN n (swapMat n p q) (matVecN n (swapMat n p q) (fun k => idMatN n k j)) i := by
      rw [← matVecN_assoc]
      have hid := matMulN_id_right n (matMulN n (swapMat n p q) (swapMat n p q))
      exact congrFun (congrFun hid.symm i) j
    rw [h1, swapMat_mul_vec, swapMat_mul_vec]
    by_cases hip : i = p <;> by_cases hiq : i = q <;> by_cases hpq : p = q <;>
      simp [hip, hiq, hpq, Ne.symm, idMatN]
  exact ⟨swapMat n p q, hsq, hsq⟩

/-- Column-`p` elimination matrix: adds coordinate `p` to every coordinate `i ≠ p` with `u i = true`.
    Self-inverse over `𝔽₂`! -/
def elimColMat (n : Nat) (p : Fin n) (u : VecN n) : MatN n :=
  fun i j => if i = p then (j == p) else xor (j == i) ((j == p) && u i)

theorem elimColMat_mul_vec (n : Nat) (p : Fin n) (u v : VecN n) :
    matVecN n (elimColMat n p u) v =
      fun i => if i = p then v p else xor (v i) (u i && v p) := by
  funext i
  simp only [matVecN, elimColMat, dotN]
  by_cases hip : i = p
  · subst hip; simp only [↓reduceIte]
    have h := xor_foldr_single i (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)
      (fun j => (j == i) && v j) (fun j _ hj => by simp [beq_false_of_ne hj])
    simpa using h
  · simp only [hip, ↓reduceIte]
    have hsplit : (fun j acc => xor (xor (j == i) ((j == p) && u i) && v j) acc) =
        (fun j acc => xor (xor ((j == i) && v j) (((j == p) && u i) && v j)) acc) := by
      funext j acc; cases (j == i) <;> cases ((j == p) && u i) <;> cases v j <;> rfl
    rw [hsplit, xor_foldr_add]
    have h1 := xor_foldr_single i (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)
      (fun j => (j == i) && v j) (fun j _ hj => by simp [beq_false_of_ne hj])
    have h2 := xor_foldr_single p (List.finRange n) (List.nodup_finRange n) (List.mem_finRange p)
      (fun j => ((j == p) && u i) && v j) (fun j _ hj => by simp [beq_false_of_ne hj])
    rw [h1, h2]; simp

theorem elimColMat_inv (n : Nat) (p : Fin n) (u : VecN n) : InvertibleN n (elimColMat n p u) := by
  have hsq : matMulN n (elimColMat n p u) (elimColMat n p u) = idMatN n := by
    funext i j
    have h1 : matMulN n (elimColMat n p u) (elimColMat n p u) i j =
        matVecN n (elimColMat n p u) (matVecN n (elimColMat n p u) (fun k => idMatN n k j)) i := by
      rw [← matVecN_assoc]
      have hid := matMulN_id_right n (matMulN n (elimColMat n p u) (elimColMat n p u))
      exact congrFun (congrFun hid.symm i) j
    rw [h1, elimColMat_mul_vec, elimColMat_mul_vec]
    by_cases hip : i = p
    · subst hip; simp [idMatN]
    · simp only [hip, ↓reduceIte, idMatN]
      cases (i == j) <;> cases u i <;> cases (p == j) <;> rfl
  exact ⟨elimColMat n p u, hsq, hsq⟩

/-- Standard basis vector `e_k : VecN n`. -/
def stdBasis (n : Nat) (k : Fin n) : VecN n := fun i => i == k

/-- Any nonzero `u : VecN n` (`1 ≤ n`) can be mapped to `e_0` by an invertible matrix `P ∈ GL_n(𝔽₂)`. -/
theorem map_nonzero_to_e0 {n : Nat} (hn : 1 ≤ n) (u : VecN n) (hu : ∃ p, u p = true) :
    ∃ P : MatN n, InvertibleN n P ∧ matVecN n P u = stdBasis n ⟨0, hn⟩ := by
  obtain ⟨p, hp⟩ := hu
  let e0 : Fin n := ⟨0, hn⟩
  let S := swapMat n e0 p
  let u1 := matVecN n S u
  have hu1_0 : u1 e0 = true := by
    simp only [u1, S, swapMat_mul_vec, ↓reduceIte, hp]
  let E := elimColMat n e0 u1
  refine ⟨matMulN n E S, invertibleN_mul (elimColMat_inv n e0 u1) (swapMat_inv n e0 p), ?_⟩
  rw [matVecN_assoc]
  funext i
  simp only [E, elimColMat_mul_vec, stdBasis]
  by_cases hi : i = e0
  · subst hi; simp [u1, hu1_0, e0]
  · simp only [hi, ↓reduceIte]
    have hne : (i == ⟨0, hn⟩) = false := beq_false_of_ne hi
    rw [hne]
    change xor (u1 i) (u1 i && u1 e0) = false
    rw [hu1_0]; cases u1 i <;> rfl

/-- Any two linearly independent vectors `u1, u2 : VecN n` (`2 ≤ n`) can be mapped simultaneously
    to `(e_0, e_1)` by an invertible matrix `P ∈ GL_n(𝔽₂)`. -/
theorem map_indep2_to_e0_e1 {n : Nat} (hn : 2 ≤ n) (u1 u2 : VecN n)
    (hu1 : ∃ p, u1 p = true) (hu2 : ∃ q, u2 q = true)
    (hne : ∃ r, u1 r ≠ u2 r) :
    ∃ P : MatN n, InvertibleN n P ∧
      matVecN n P u1 = stdBasis n ⟨0, by omega⟩ ∧
      matVecN n P u2 = stdBasis n ⟨1, by omega⟩ := by
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  obtain ⟨P1, hP1_inv, hP1_u1⟩ := map_nonzero_to_e0 (by omega) u1 hu1
  let v2 := matVecN n P1 u2
  -- Show v2 has some coordinate q ≠ e0 with v2 q = true
  have hv2_off : ∃ q : Fin n, q ≠ e0 ∧ v2 q = true := by
    apply Classical.byContradiction
    intro hall
    have hall' : ∀ q : Fin n, q ≠ e0 → v2 q = false := by
      intro q hq; cases hv : v2 q
      · rfl
      · exact False.elim (hall ⟨q, hq, hv⟩)
    obtain ⟨P1i, hP1iL, _⟩ := hP1_inv
    cases hv0 : v2 e0
    · -- Then v2 = 0, contradicting hu2
      have hv2z : v2 = fun _ => false := funext fun q => by
        by_cases hq : q = e0
        · subst hq; exact hv0
        · exact hall' q hq
      have hu2z : u2 = fun _ => false := by
        have h := congrArg (matVecN n P1i) hv2z
        rw [← matVecN_assoc, hP1iL, matVecN_id] at h
        rw [h]; funext i; exact xor_foldr_false (List.finRange n) _ (fun j _ => by simp)
      obtain ⟨q, hq⟩ := hu2
      rw [hu2z] at hq; cases hq
    · -- Then v2 = e_0 = P1 u1, contradicting hne
      have hv2e0 : v2 = matVecN n P1 u1 := by
        rw [hP1_u1]; funext q; simp only [stdBasis]
        by_cases hq : q = e0
        · subst hq; simp [hv0, e0]
        · have hne0 : (q == ⟨0, by omega⟩) = false := beq_false_of_ne hq
          simp [hall' q hq, hne0]
      have hu21 : u2 = u1 := by
        have h := congrArg (matVecN n P1i) hv2e0
        rw [← matVecN_assoc, ← matVecN_assoc, hP1iL, matVecN_id, matVecN_id] at h
        exact h
      obtain ⟨r, hr⟩ := hne
      exact hr (congrFun hu21.symm r)
  obtain ⟨q, hq_ne0, hq_true⟩ := hv2_off
  let S2 := swapMat n e1 q
  let w2 := matVecN n S2 v2
  have hw2_1 : w2 e1 = true := by
    simp only [w2, S2, swapMat_mul_vec, ↓reduceIte, hq_true]
  have hS2_e0 : matVecN n S2 (stdBasis n e0) = stdBasis n e0 := by
    funext i
    simp only [S2, swapMat_mul_vec, stdBasis]
    have he10 : e1 ≠ e0 := fun h => by have := congrArg Fin.val h; simp [e0, e1] at this
    by_cases hi1 : i = e1
    · subst hi1; simp [beq_false_of_ne hq_ne0, beq_false_of_ne he10]
    · by_cases hiq : i = q
      · subst hiq; simp [beq_false_of_ne he10, beq_false_of_ne hq_ne0]
      · simp [hi1, hiq]
  let E2 := elimColMat n e1 w2
  have hE2_e0 : matVecN n E2 (stdBasis n e0) = stdBasis n e0 := by
    funext i
    simp only [E2, elimColMat_mul_vec, stdBasis]
    have he10 : (e1 == e0) = false := beq_false_of_ne (fun h => by have := congrArg Fin.val h; simp [e0, e1] at this)
    by_cases hi1 : i = e1
    · subst hi1; simp [he10]
    · simp [hi1, he10]
  refine ⟨matMulN n E2 (matMulN n S2 P1),
    invertibleN_mul (elimColMat_inv n e1 w2) (invertibleN_mul (swapMat_inv n e1 q) hP1_inv), ?_, ?_⟩
  · rw [matVecN_assoc, matVecN_assoc, hP1_u1, hS2_e0, hE2_e0]
  · rw [matVecN_assoc, matVecN_assoc]
    funext i
    change matVecN n E2 w2 i = stdBasis n e1 i
    simp only [E2, elimColMat_mul_vec, stdBasis]
    by_cases hi1 : i = e1
    · subst hi1; simp [hw2_1]
    · simp [hi1, hw2_1, beq_false_of_ne hi1]

/-- Equivalence up to `GL_n(𝔽₂) × GL_n(𝔽₂)` to `diag1Mat n` (rank 1) or `diag2Mat n` (rank 2). -/
def EquivDiag1 (n : Nat) (Φ : MatN n) : Prop :=
  ∃ P Q : MatN n, InvertibleN n P ∧ InvertibleN n Q ∧
    matMulN n Q (matMulN n Φ P) = diag1Mat n

def EquivDiag2 (n : Nat) (Φ : MatN n) : Prop :=
  ∃ P Q : MatN n, InvertibleN n P ∧ InvertibleN n Q ∧
    matMulN n Q (matMulN n Φ P) = diag2Mat n

private theorem matMulN_outer {n : Nat} (A : MatN n) (u v : VecN n) (B : MatN n) :
    matMulN n A (matMulN n (fun i j => u i && v j) B) =
      fun i j => matVecN n A u i && matVecN n (transMatN n B) v j := by
  funext i j
  simp only [matMulN, matVecN, transMatN, dotN]
  have h1 : ∀ k, (List.finRange n).foldr (fun l acc => xor ((u k && v l) && B l j) acc) false =
      (u k && (List.finRange n).foldr (fun l acc => xor (B l j && v l) acc) false) := by
    intro k
    rw [xor_foldr_and_left]
    congr 1; funext l acc; rw [Bool.and_assoc, Bool.and_comm (v l) (B l j)]
  have h2 : (fun k acc => xor (A i k && (List.finRange n).foldr (fun l acc2 => xor ((u k && v l) && B l j) acc2) false) acc) =
      (fun k acc => xor ((A i k && u k) && (List.finRange n).foldr (fun l acc2 => xor (B l j && v l) acc2) false) acc) := by
    funext k acc; rw [h1 k, Bool.and_assoc]
  rw [h2, ← xor_foldr_and_right]

private theorem transMatN_inv {n : Nat} {P : MatN n} (hP : InvertibleN n P) :
    InvertibleN n (transMatN n P) := by
  obtain ⟨Pi, hL, hR⟩ := hP
  have hbeq : ∀ a b : Fin n, (a == b) = (b == a) := fun a b => by
    by_cases h : a = b
    · subst h; simp
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  refine ⟨transMatN n Pi, ?_, ?_⟩
  · funext i j
    have h := congrFun (congrFun hR j) i
    simp only [matMulN, transMatN, idMatN] at h ⊢
    rw [dotN_comm, hbeq]; exact h
  · funext i j
    have h := congrFun (congrFun hL j) i
    simp only [matMulN, transMatN, idMatN] at h ⊢
    rw [dotN_comm, hbeq]; exact h

/-- Every rank-1 outer product `Φ i j = u i && v j` (`u ≠ 0, v ≠ 0`) satisfies `EquivDiag1 n Φ`. -/
theorem rank1_outer_equiv_diag1 {n : Nat} (hn : 1 ≤ n) (u v : VecN n)
    (hu : ∃ p, u p = true) (hv : ∃ q, v q = true) :
    EquivDiag1 n (fun i j => u i && v j) := by
  obtain ⟨Q, hQ, hQu⟩ := map_nonzero_to_e0 hn u hu
  obtain ⟨Pt, hPt, hPtv⟩ := map_nonzero_to_e0 hn v hv
  refine ⟨transMatN n Pt, Q, transMatN_inv hPt, hQ, ?_⟩
  rw [matMulN_outer]
  have htrans : transMatN n (transMatN n Pt) = Pt := rfl
  rw [htrans, hQu, hPtv]
  funext i j
  have h0 : ∀ k : Fin n, (k == ⟨0, hn⟩) = (k.val == 0) := fun k => by
    by_cases hk : k.val = 0
    · have : k = ⟨0, hn⟩ := Fin.ext hk; simp [this]
    · have : k ≠ ⟨0, hn⟩ := fun h => hk (congrArg Fin.val h); simp [beq_false_of_ne this, beq_false_of_ne hk]
  simp only [diag1Mat, stdBasis, h0]

/-- Every rank-2 sum `Φ i j = xor (u1 i && v1 j) (u2 i && v2 j)` with linearly independent
    `(u1, u2)` and `(v1, v2)` satisfies `EquivDiag2 n Φ`. -/
theorem rank2_outer_equiv_diag2 {n : Nat} (hn : 2 ≤ n) (u1 u2 v1 v2 : VecN n)
    (hu1 : ∃ p, u1 p = true) (hu2 : ∃ q, u2 q = true) (hune : ∃ r, u1 r ≠ u2 r)
    (hv1 : ∃ p, v1 p = true) (hv2 : ∃ q, v2 q = true) (hvne : ∃ r, v1 r ≠ v2 r) :
    EquivDiag2 n (fun i j => xor (u1 i && v1 j) (u2 i && v2 j)) := by
  obtain ⟨Q, hQ, hQu1, hQu2⟩ := map_indep2_to_e0_e1 hn u1 u2 hu1 hu2 hune
  obtain ⟨Pt, hPt, hPtv1, hPtv2⟩ := map_indep2_to_e0_e1 hn v1 v2 hv1 hv2 hvne
  refine ⟨transMatN n Pt, Q, transMatN_inv hPt, hQ, ?_⟩
  have hadd : (fun i j => xor (u1 i && v1 j) (u2 i && v2 j)) =
      addMatN n (fun i j => u1 i && v1 j) (fun i j => u2 i && v2 j) := rfl
  rw [hadd, matMulN_add_left, matMulN_add_right, matMulN_outer, matMulN_outer]
  have htrans : transMatN n (transMatN n Pt) = Pt := rfl
  rw [htrans, hQu1, hQu2, hPtv1, hPtv2]
  have h0 : ∀ k : Fin n, (k == ⟨0, by omega⟩) = (k.val == 0) := fun k => by
    by_cases hk : k.val = 0
    · have : k = ⟨0, by omega⟩ := Fin.ext hk; simp [this]
    · have : k ≠ ⟨0, by omega⟩ := fun h => hk (congrArg Fin.val h); simp [beq_false_of_ne this, beq_false_of_ne hk]
  have h1 : ∀ k : Fin n, (k == ⟨1, by omega⟩) = (k.val == 1) := fun k => by
    by_cases hk : k.val = 1
    · have : k = ⟨1, by omega⟩ := Fin.ext hk; simp [this]
    · have : k ≠ ⟨1, by omega⟩ := fun h => hk (congrArg Fin.val h); simp [beq_false_of_ne this, beq_false_of_ne hk]
  funext i j
  simp only [addMatN, diag2Mat, stdBasis, h0, h1]
  by_cases hi0 : i.val = 0
  · simp [hi0]
  · have hi0b : (i.val == 0) = false := beq_false_of_ne hi0
    simp [hi0b]

/-! ### 3. Outer-Frame `(2m + 1)`-Gate Inductive Block Peel (`peel_outer_frame`, `peel_to_subblock`) -/

private theorem dotList_finRange_eq {n : Nat} (a b : VecN n) :
    dotList (List.finRange n) a b = dotN n a b := by
  let rec go : ∀ (L : List (Fin n)), dotList L a b = L.foldr (fun j acc => xor (a j && b j) acc) false
    | [] => rfl
    | _ :: js => congrArg (xor _) (go js)
  exact go (List.finRange n)

private theorem dotList_comm {n : Nat} :
    ∀ (L : List (Fin n)) (a b : VecN n), dotList L a b = dotList L b a
  | [], _, _ => rfl
  | j :: js, a, b => by simp [dotList, Bool.and_comm, dotList_comm js a b]

private theorem packBits_ext' {n : Nat} :
    ∀ (L : List (Fin n)) (u w : VecN n), (∀ k ∈ L, u k = w k) → packBits L u = packBits L w
  | [], _, _, _ => rfl
  | x :: xs, u, w, h => by
    simp only [packBits, h x (.head _), packBits_ext' xs u w (fun k hk => h k (List.mem_cons_of_mem _ hk))]

private theorem packBits_writeBits' {n : Nat} :
    ∀ (L : List (Fin n)) (_ : L.Nodup) (bs : PrivateVariables.Bits L.length) (v : VecN n),
      packBits L (writeBits L bs v) = bs
  | [], _, (), _ => rfl
  | j :: js, hnd, (b, bs), v => by
    obtain ⟨hj_notin, hnd_js⟩ := List.nodup_cons.mp hnd
    simp only [packBits, writeBits, ↓reduceIte]
    congr 1
    have hfun : ∀ k ∈ js, (if k = j then b else writeBits js bs v k) = writeBits js bs v k := by
      intro k hk
      have hne : k ≠ j := fun h => hj_notin (h ▸ hk)
      simp [hne]
    rw [packBits_ext' js _ (writeBits js bs v) hfun, packBits_writeBits' js hnd_js bs v]

private theorem pv_dot_packBits' {n : Nat} :
    ∀ (L : List (Fin n)) (a b : VecN n),
      PrivateVariables.dot L.length (packBits L a) (packBits L b) = dotList L a b
  | [], _, _ => rfl
  | j :: js, a, b => by
    change xor (a j && b j) (PrivateVariables.dot js.length (packBits js a) (packBits js b)) =
      xor (a j && b j) (dotList js a b)
    rw [pv_dot_packBits' js a b]

private def eMask' {n : Nat} (k : Fin n) : (M : List (Fin n)) → PrivateVariables.Bits M.length
  | [] => ()
  | x :: xs => (x == k, eMask' k xs)

private theorem writeBits_coord_aff' {U : Type} {B : Family U} {n : Nat}
    (L : List (Fin n)) (hnd : L.Nodup) (k : Fin n) (v : VecN n) (hk : k ∈ L) :
    Restriction.Aff (PrivateVariables.Mixed L.length B)
      (fun q : U × PrivateVariables.Bits L.length => writeBits L q.2 v k) := by
  have hzero : ∀ (T : List (Fin n)), k ∉ T →
      ∀ bsT, PrivateVariables.dot T.length (eMask' k T) bsT = false := by
    intro T
    induction T with
    | nil => intro _ _; rfl
    | cons y ys ihy =>
      intro hk_not ⟨by1, bs1⟩
      have hne : (y == k) = false := beq_false_of_ne (fun h => hk_not (h ▸ .head _))
      change xor ((y == k) && by1) (PrivateVariables.dot ys.length (eMask' k ys) bs1) = false
      rw [hne, ihy (fun h => hk_not (List.mem_cons_of_mem _ h)) bs1]; rfl
  have hdot : ∀ (M : List (Fin n)) (_ : M.Nodup) (_ : k ∈ M) (bs : PrivateVariables.Bits M.length),
      PrivateVariables.dot M.length (eMask' k M) bs = writeBits M bs v k := by
    intro M
    induction M with
    | nil => intro _ hm; cases hm
    | cons x xs ih =>
      intro hndM hmM ⟨b, bs⟩
      obtain ⟨hx_notin, hnd_xs⟩ := List.nodup_cons.mp hndM
      by_cases hkx : k = x
      · subst hkx
        change xor ((k == k) && b) (PrivateVariables.dot xs.length (eMask' k xs) bs) =
          (if k = k then b else writeBits xs bs v k)
        rw [hzero xs hx_notin bs]; simp
      · have hne : (x == k) = false := beq_false_of_ne (fun h => hkx h.symm)
        have hkm : k ∈ xs := by
          rcases List.mem_cons.mp hmM with rfl | htl
          · exact False.elim (hkx rfl)
          · exact htl
        change xor ((x == k) && b) (PrivateVariables.dot xs.length (eMask' k xs) bs) =
          (if k = x then b else writeBits xs bs v k)
        rw [hne]; simp [hkx, ih hnd_xs hkm bs]
  refine .base _ ⟨fun _ => false, eMask' k L, .const false, funext fun ⟨_, bs⟩ => ?_⟩
  simp only [PrivateVariables.mix, Bool.false_xor]
  exact (hdot L hnd hk bs).symm

/-- `dotN (m + 1)` splits into `dotN m` on the first `m` entries plus the `Fin.last m` term. -/
theorem dotN_succ (m : Nat) (a b : VecN (m + 1)) :
    dotN (m + 1) a b =
      xor (dotN m (fun j => a j.castSucc) (fun j => b j.castSucc)) (a (Fin.last m) && b (Fin.last m)) := by
  unfold dotN
  have hfin : List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
    apply List.ext_getElem
    · simp [List.length_finRange]
    · intro i h1 h2
      simp only [List.length_finRange] at h1
      by_cases hi : i < m
      · rw [List.getElem_append_left (by simp [List.length_finRange, hi])]
        simp [List.getElem_finRange, Fin.castSucc]
      · have hieq : i = m := by omega
        subst hieq
        rw [List.getElem_append_right (by simp [List.length_finRange])]
        simp [List.getElem_finRange, Fin.last]
  rw [hfin, List.foldr_append, List.foldr_cons, List.foldr_nil, Bool.xor_false, List.foldr_map]
  have hpush : ∀ (L : List (Fin m)) (f : Fin m → Bool) (init : Bool),
      L.foldr (fun j acc => xor (f j) acc) init = xor (L.foldr (fun j acc => xor (f j) acc) false) init := by
    intro L f init
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, ih]
      cases f x <;> cases xs.foldr (fun j acc => xor (f j) acc) false <;> cases init <;> rfl
  exact hpush (List.finRange m) (fun j => a j.castSucc && b j.castSucc) (a (Fin.last m) && b (Fin.last m))

/-- Domain extending an inner `m × m` block `(innerA u, innerX u)` on `U` by one outer
    L-shaped frame `(lastRow, lastCol, xLast)` to form an `(m + 1) × (m + 1)` block. -/
abbrev OuterFrameDom (m : Nat) (U : Type) := U × VecN (m + 1) × VecN m × Bool

/-- Inputs for `OuterFrameDom m U`. -/
def outerFrameInputs {m : Nat} {U : Type} (B : Family U) : Family (OuterFrameDom m U) :=
  fun f =>
    (∃ g, B g ∧ f = fun q => g q.1) ∨
    (∃ j : Fin (m + 1), f = fun q => q.2.1 j) ∨
    (∃ i : Fin m, f = fun q => q.2.2.1 i) ∨
    (f = fun q => q.2.2.2)

/-- Targets for `OuterFrameDom m U`: `rest(U)` plus the `m + 1` outputs of the `(m + 1) × (m + 1)`
    matrix-vector product around `(innerA u, innerX u)`. -/
def outerFrameTargets {m : Nat} {U : Type} (innerA : U → MatN m) (innerX : U → VecN m)
    (rest : Family U) : Family (OuterFrameDom m U) :=
  fun f =>
    (∃ g, rest g ∧ f = fun q => g q.1) ∨
    (∃ i : Fin m, f = fun q => xor (dotN m (innerA q.1 i) (innerX q.1)) (q.2.2.1 i && q.2.2.2)) ∨
    (f = fun q => dotN (m + 1) q.2.1 (Fin.lastCases q.2.2.2 (innerX q.1)))

/-- **Outer-Frame `(2m + 1)`-Gate Inductive Block Peel (`peel_outer_frame`):**
    Peels the `(m + 1)` entries of the last row and the `m` entries of the last column above it,
    saving `2m + 1` unrestricted AND gates while leaving ANY base family `B`, ANY `rest`, and
    the exact residual `m × m` block `(innerA u) · (innerX u)` completely untouched! -/
theorem peel_outer_frame {m k : Nat} {U : Type} (B rest : Family U)
    (innerA : U → MatN m) (innerX : U → VecN m)
    (hxSurj : ∀ v : VecN m, ∃ u : U, innerX u = v)
    (p : Restriction.Program k (outerFrameInputs B) (outerFrameTargets innerA innerX rest)) :
    2 * m + 1 ≤ k ∧
      Restriction.Program (k - (2 * m + 1)) B
        (fun f => rest f ∨ ∃ i : Fin m, f = fun u => dotN m (innerA u i) (innerX u)) := by
  -- Step 1: Eliminate the `m + 1` private entries of `lastRow` via `eliminate_section_family`
  let U1 := U × VecN m × Bool
  let B1 : Family U1 := fun f =>
    (∃ g, B g ∧ f = fun q => g q.1) ∨
    (∃ i : Fin m, f = fun q => q.2.1 i) ∨
    (f = fun q => q.2.2)
  let emb1 : U1 × PrivateVariables.Bits (List.finRange (m + 1)).length → OuterFrameDom m U :=
    fun ⟨⟨u, lc, xl⟩, bs⟩ => (u, writeBits (List.finRange (m + 1)) bs (fun _ => false), lc, xl)
  have hp1 : Restriction.Program k (PrivateVariables.Mixed (List.finRange (m + 1)).length B1)
      (Restriction.image emb1 (outerFrameTargets innerA innerX rest)) := by
    apply Restriction.programPull p emb1
    rintro f (⟨g, hg, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩ | rfl)
    · exact .base _ ⟨fun q => g q.1, PrivateVariables.zero _, .signal (Or.inl ⟨g, hg, rfl⟩),
        funext fun ⟨⟨u, lc, xl⟩, bs⟩ => by simp [Restriction.pull, emb1, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
    · have haff := writeBits_coord_aff' (U := U1) (B := B1) (List.finRange (m + 1))
        (List.nodup_finRange (m + 1)) j (fun _ => false) (List.mem_finRange j)
      have heq : Restriction.pull emb1 (fun q : OuterFrameDom m U => q.2.1 j) =
          fun q => writeBits (List.finRange (m + 1)) q.2 (fun _ => false) j := by
        funext ⟨⟨u, lc, xl⟩, bs⟩; simp [Restriction.pull, emb1]
      rw [heq]; exact haff
    · exact .base _ ⟨fun q => q.2.1 i, PrivateVariables.zero _, .signal (Or.inr (Or.inl ⟨i, rfl⟩)),
        funext fun ⟨⟨u, lc, xl⟩, bs⟩ => by simp [Restriction.pull, emb1, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
    · exact .base _ ⟨fun q => q.2.2, PrivateVariables.zero _, .signal (Or.inr (Or.inr rfl)),
        funext fun ⟨⟨u, lc, xl⟩, bs⟩ => by simp [Restriction.pull, emb1, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
  have hsurj1 : ∀ t : PrivateVariables.Bits (List.finRange (m + 1)).length,
      ∃ q : U1, packBits (List.finRange (m + 1)) (Fin.lastCases q.2.2 (innerX q.1)) = t := fun t => by
    let v : VecN (m + 1) := writeBits (List.finRange (m + 1)) t (fun _ => false)
    obtain ⟨u0, hu0⟩ := hxSurj (fun j => v j.castSucc)
    refine ⟨(u0, fun _ => false, v (Fin.last m)), ?_⟩
    have hvec : Fin.lastCases (v (Fin.last m)) (innerX u0) = v := by
      funext j; refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp
      · simp [hu0]
    rw [hvec, packBits_writeBits' (List.finRange (m + 1)) (List.nodup_finRange (m + 1)) t (fun _ => false)]
  have hmem1 : Restriction.image emb1 (outerFrameTargets innerA innerX rest)
      (fun q => PrivateVariables.target (List.finRange (m + 1)).length (fun _ => false)
        (fun u1 => packBits (List.finRange (m + 1)) (Fin.lastCases u1.2.2 (innerX u1.1))) q.1 q.2) := by
    refine ⟨fun q => dotN (m + 1) q.2.1 (Fin.lastCases q.2.2.2 (innerX q.1)), Or.inr (Or.inr rfl),
      funext fun ⟨⟨u, lc, xl⟩, bs⟩ => ?_⟩
    simp only [Restriction.pull, emb1, PrivateVariables.target, Bool.false_xor]
    rw [← dotList_finRange_eq, dotList_comm, ← pv_dot_packBits',
        packBits_writeBits' (List.finRange (m + 1)) (List.nodup_finRange (m + 1)) bs (fun _ => false)]
  obtain ⟨r1, _, hr1, pr1⟩ := eliminate_section_family k (List.finRange (m + 1)).length B1
    (fun _ => false)
    (fun u1 => packBits (List.finRange (m + 1)) (Fin.lastCases u1.2.2 (innerX u1.1)))
    hsurj1 _ hmem1 hp1
  rw [List.length_finRange] at hr1
  have pr1' : Restriction.Program r1 B1
      (fun f => (∃ g, rest g ∧ f = fun q => g q.1) ∨
        ∃ i : Fin m, f = fun q => xor (dotN m (innerA q.1 i) (innerX q.1)) (q.2.1 i && q.2.2)) := by
    apply Restriction.decode pr1
    rintro f (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
    · exact .base _ ⟨Restriction.pull emb1 (fun q => g q.1),
        ⟨fun q => g q.1, Or.inl ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
    · exact .base _ ⟨Restriction.pull emb1
          (fun q => xor (dotN m (innerA q.1 i) (innerX q.1)) (q.2.2.1 i && q.2.2.2)),
        ⟨_, Or.inr (Or.inl ⟨i, rfl⟩), rfl⟩, rfl⟩
  -- Step 2: Eliminate the `m` private entries of `lastCol` one by one (`-m` gates),
  -- preserving `xLast = false → y'_i = dotN m (innerA u i) (innerX u)`!
  have hStep2 : ∀ (rem done : List (Fin m)), rem.Nodup → (∀ i ∈ rem, i ∉ done) →
      ∀ {k' : Nat} (T : Family U1),
        (∀ g, rest g → T (fun q => g q.1)) →
        (∀ i ∈ rem, T (fun q => xor (dotN m (innerA q.1 i) (innerX q.1)) (q.2.1 i && q.2.2))) →
        (∀ i ∈ done, ∃ y' : Signal U1, T y' ∧
          ∀ u lc, y' (u, lc, false) = dotN m (innerA u i) (innerX u)) →
        Restriction.Program k'
          (fun f : Signal U1 =>
            (∃ g, B g ∧ f = fun q => g q.1) ∨
            (∃ i ∈ rem, f = fun q => q.2.1 i) ∨
            (f = fun q => q.2.2))
          T →
        ∃ (r2 : Nat) (T2 : Family (U × Bool)),
          r2 + rem.length = k' ∧
          (∀ g, rest g → T2 (fun q => g q.1)) ∧
          (∀ i ∈ rem ++ done, ∃ y' : Signal (U × Bool), T2 y' ∧
            ∀ u, y' (u, false) = dotN m (innerA u i) (innerX u)) ∧
          Restriction.Program r2
            (fun f : Signal (U × Bool) => (∃ g, B g ∧ f = fun q => g q.1) ∨ f = fun q => q.2)
            T2 := by
    intro rem
    induction rem with
    | nil =>
      intro done _ _ k' T hTrest _ hTdone pk
      let emb0 : U × Bool → U1 := fun ⟨u, xl⟩ => (u, fun _ => false, xl)
      have hp0 := Restriction.programPull pk emb0
        (C := fun f : Signal (U × Bool) => (∃ g, B g ∧ f = fun q => g q.1) ∨ f = fun q => q.2) (by
          rintro f (⟨g, hg, rfl⟩ | ⟨i, hi, _⟩ | rfl)
          · exact .base _ (Or.inl ⟨g, hg, rfl⟩)
          · cases hi
          · exact .base _ (Or.inr rfl))
      refine ⟨k', Restriction.image emb0 T, by simp, ?_, ?_, hp0⟩
      · intro g hg; exact ⟨fun q => g q.1, hTrest g hg, rfl⟩
      · intro i hi
        obtain ⟨y', hy'T, hy'eq⟩ := hTdone i hi
        exact ⟨Restriction.pull emb0 y', ⟨y', hy'T, rfl⟩, fun u => hy'eq u (fun _ => false)⟩
    | cons i is ih =>
      intro done hnd hdisj k' T hTrest hTrem hTdone pk
      obtain ⟨hi_not_is, hnd_is⟩ := List.nodup_cons.mp hnd
      have hi_not_done : i ∉ done := hdisj i (.head _)
      let B_pub : Family U1 := fun f =>
        (∃ g, B g ∧ f = fun q => g q.1) ∨
        (∃ j ∈ is, f = fun q => q.2.1 j) ∨
        (f = fun q => q.2.2)
      let embI : U1 × PrivateVariables.Bits 1 → U1 := fun ⟨⟨u, lc, xl⟩, ⟨b, ()⟩⟩ =>
        (u, fun j => if j = i then b else lc j, xl)
      have hpI : Restriction.Program k' (PrivateVariables.Mixed 1 B_pub) (Restriction.image embI T) := by
        apply Restriction.programPull pk embI
        rintro f (⟨g, hg, rfl⟩ | ⟨j, hj, rfl⟩ | rfl)
        · exact .base _ ⟨fun q => g q.1, PrivateVariables.zero 1, .signal (Or.inl ⟨g, hg, rfl⟩),
            funext fun ⟨⟨u, lc, xl⟩, ⟨b, ()⟩⟩ => by simp [Restriction.pull, embI, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
        · rcases List.mem_cons.mp hj with rfl | hj_is
          · refine .base _ ⟨fun _ => false, (true, ()), .const false, funext fun ⟨⟨u, lc, xl⟩, ⟨b, ()⟩⟩ => ?_⟩
            simp [Restriction.pull, embI, PrivateVariables.mix, PrivateVariables.dot]
          · have hne : j ≠ i := fun h => hi_not_is (h ▸ hj_is)
            exact .base _ ⟨fun q => q.2.1 j, PrivateVariables.zero 1,
              .signal (Or.inr (Or.inl ⟨j, hj_is, rfl⟩)),
              funext fun ⟨⟨u, lc, xl⟩, ⟨b, ()⟩⟩ => by
                simp [Restriction.pull, embI, hne, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
        · exact .base _ ⟨fun q => q.2.2, PrivateVariables.zero 1, .signal (Or.inr (Or.inr rfl)),
            funext fun ⟨⟨u, lc, xl⟩, ⟨b, ()⟩⟩ => by simp [Restriction.pull, embI, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      have hsurjI : ∀ t : PrivateVariables.Bits 1, ∃ q : U1, (q.2.2, ()) = t := by
        rintro ⟨b, ⟨⟩⟩
        obtain ⟨u0, _⟩ := hxSurj (fun _ => false)
        exact ⟨(u0, fun _ => false, b), rfl⟩
      have hmemI : Restriction.image embI T
          (fun q => PrivateVariables.target 1
            (fun u1 => dotN m (innerA u1.1 i) (innerX u1.1))
            (fun u1 => (u1.2.2, ())) q.1 q.2) := by
        refine ⟨fun q => xor (dotN m (innerA q.1 i) (innerX q.1)) (q.2.1 i && q.2.2),
          hTrem i (.head _), funext fun ⟨⟨u, lc, xl⟩, ⟨b, ()⟩⟩ => ?_⟩
        simp [Restriction.pull, embI, PrivateVariables.target, PrivateVariables.dot, Bool.and_comm]
      obtain ⟨rI, secI, hkrI, prI⟩ := eliminate_section_family k' 1 B_pub
        (fun u1 => dotN m (innerA u1.1 i) (innerX u1.1))
        (fun u1 => (u1.2.2, ())) hsurjI _ hmemI hpI
      let T' : Family U1 := Restriction.image (PrivateVariables.liftSection secI) (Restriction.image embI T)
      have hT'_rest : ∀ g, rest g → T' (fun q => g q.1) := fun g hg =>
        ⟨Restriction.pull embI (fun q => g q.1), ⟨fun q => g q.1, hTrest g hg, rfl⟩, rfl⟩
      have hT'_rem : ∀ j ∈ is, T' (fun q => xor (dotN m (innerA q.1 j) (innerX q.1)) (q.2.1 j && q.2.2)) := by
        intro j hj
        have hne : j ≠ i := fun h => hi_not_is (h ▸ hj)
        refine ⟨Restriction.pull embI (fun q => xor (dotN m (innerA q.1 j) (innerX q.1)) (q.2.1 j && q.2.2)),
          ⟨_, hTrem j (List.mem_cons_of_mem _ hj), rfl⟩, ?_⟩
        funext ⟨u, lc, xl⟩
        simp [Restriction.pull, PrivateVariables.liftSection, embI, hne]
      have hT'_done : ∀ j ∈ i :: done, ∃ y' : Signal U1, T' y' ∧
          ∀ u lc, y' (u, lc, false) = dotN m (innerA u j) (innerX u) := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj_done
        · refine ⟨Restriction.pull (PrivateVariables.liftSection secI)
              (Restriction.pull embI (fun q => xor (dotN m (innerA q.1 j) (innerX q.1)) (q.2.1 j && q.2.2))),
            ⟨_, ⟨_, hTrem j (.head _), rfl⟩, rfl⟩, fun u lc => ?_⟩
          simp [Restriction.pull, PrivateVariables.liftSection, embI]
        · obtain ⟨y', hy'T, hy'eq⟩ := hTdone j hj_done
          refine ⟨Restriction.pull (PrivateVariables.liftSection secI) (Restriction.pull embI y'),
            ⟨_, ⟨y', hy'T, rfl⟩, rfl⟩, fun u lc => ?_⟩
          simp only [Restriction.pull, PrivateVariables.liftSection, embI]
          exact hy'eq u _
      have hdisj' : ∀ j ∈ is, j ∉ i :: done := fun j hj hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hi_not_is hj
        · exact hdisj j (List.mem_cons_of_mem _ hj) hm'
      obtain ⟨r2, T2, hr2, hT2rest, hT2done, pr2⟩ := ih (i :: done) hnd_is hdisj' T' hT'_rest hT'_rem hT'_done prI
      refine ⟨r2, T2, by simp only [List.length_cons]; omega, hT2rest, ?_, pr2⟩
      intro j hj
      have hj' : j ∈ is ++ (i :: done) := by
        rcases List.mem_append.mp hj with hj1 | hj2
        · rcases List.mem_cons.mp hj1 with rfl | hj1'
          · exact List.mem_append_right _ (.head _)
          · exact List.mem_append_left _ hj1'
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj2)
      exact hT2done j hj'
  have pr1_in : Restriction.Program r1
      (fun f : Signal U1 =>
        (∃ g, B g ∧ f = fun q => g q.1) ∨
        (∃ i ∈ List.finRange m, f = fun q => q.2.1 i) ∨
        (f = fun q => q.2.2))
      (fun f => (∃ g, rest g ∧ f = fun q => g q.1) ∨
        ∃ i : Fin m, f = fun q => xor (dotN m (innerA q.1 i) (innerX q.1)) (q.2.1 i && q.2.2)) := by
    have hp := Restriction.programPull pr1' id
      (C := fun f : Signal U1 =>
        (∃ g, B g ∧ f = fun q => g q.1) ∨
        (∃ i ∈ List.finRange m, f = fun q => q.2.1 i) ∨
        (f = fun q => q.2.2)) (by
        rintro f (h | ⟨i, rfl⟩ | rfl)
        · exact .base _ (Or.inl h)
        · exact .base _ (Or.inr (Or.inl ⟨i, List.mem_finRange i, rfl⟩))
        · exact .base _ (Or.inr (Or.inr rfl)))
    exact Restriction.decode hp (fun f hf => .base f ⟨f, hf, rfl⟩)
  obtain ⟨r2, T2, hr2, hT2rest, hT2done, pr2⟩ := hStep2 (List.finRange m) []
    (List.nodup_finRange m) (fun _ _ h => List.not_mem_nil h) _
    (fun g hg => Or.inl ⟨g, hg, rfl⟩)
    (fun i _ => Or.inr ⟨i, rfl⟩)
    (fun _ h => False.elim (List.not_mem_nil h))
    pr1_in
  rw [List.length_finRange] at hr2
  rw [List.append_nil] at hT2done
  -- Step 3: Guard `xLast := false`!
  let guard : U → U × Bool := fun u => (u, false)
  have hp_final : Restriction.Program r2 B
      (fun f => rest f ∨ ∃ i : Fin m, f = fun u => dotN m (innerA u i) (innerX u)) := by
    have hg := Restriction.programPull pr2 guard (C := B) (by
      rintro f (⟨g, hg, rfl⟩ | rfl)
      · exact .base g hg
      · exact .konst false)
    refine Restriction.decode hg ?_
    rintro f (hf | ⟨i, rfl⟩)
    · exact .base _ ⟨fun q => f q.1, hT2rest f hf, rfl⟩
    · obtain ⟨y', hy'T, hy'eq⟩ := hT2done i (List.mem_finRange i)
      exact .base _ ⟨y', hy'T, funext fun u => (hy'eq u).symm⟩
  have hle : 2 * m + 1 ≤ k := by omega
  have heq : k - (2 * m + 1) = r2 := by omega
  exact ⟨hle, heq ▸ hp_final⟩

/-- Merge an `r`-vector `x0` and a `d`-vector `x1` into an `(r + d)`-vector. -/
def concatVec (r d : Nat) (x0 : VecN r) (x1 : VecN d) : VecN (r + d) :=
  fun j =>
    if h : j.val < r then x0 ⟨j.val, h⟩
    else x1 ⟨j.val - r, by omega⟩

/-- Overlay a top-left `r × r` matrix `A0` onto an `(r + d) × (r + d)` matrix `A`. -/
def overlayTopLeft (r d : Nat) (A0 : MatN r) (A : MatN (r + d)) : MatN (r + d) :=
  fun i j =>
    if h : i.val < r ∧ j.val < r then A0 ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
    else A i j

/-- Domain extending an inner `r × r` block `(innerA u, innerX u)` on `U` to an
    `(r + d) × (r + d)` block with arbitrary outer matrix entries and `d` extra vector entries. -/
abbrev SubblockExtDom (r d : Nat) (U : Type) := U × MatN (r + d) × VecN d

def subblockExtInputs {r d : Nat} {U : Type} (B : Family U) : Family (SubblockExtDom r d U) :=
  fun f =>
    (∃ g, B g ∧ f = fun q => g q.1) ∨
    (∃ i j : Fin (r + d), ¬ (i.val < r ∧ j.val < r) ∧ f = fun q => q.2.1 i j) ∨
    (∃ j : Fin d, f = fun q => q.2.2 j)

def subblockExtTargets {r d : Nat} {U : Type} (innerA : U → MatN r) (innerX : U → VecN r)
    (rest : Family U) : Family (SubblockExtDom r d U) :=
  fun f =>
    (∃ g, rest g ∧ f = fun q => g q.1) ∨
    (∃ i : Fin (r + d), f = fun q =>
      dotN (r + d) (overlayTopLeft r d (innerA q.1) q.2.1 i) (concatVec r d (innerX q.1) q.2.2))

/-- **Iterated Subblock Peel (`peel_to_subblock`):**
    Peels `(r + d)² - r²` unrestricted AND gates from an `(r + d) × (r + d)` block whose
    only constraint is supported on the top-left `r × r` submatrix, leaving ANY `B`, ANY `rest`,
    and the exact residual `r × r` block `(innerA u) · (innerX u)` completely untouched! -/
theorem peel_to_subblock (r : Nat) :
    ∀ (d : Nat) {k : Nat} {U : Type} (B rest : Family U)
      (innerA : U → MatN r) (innerX : U → VecN r),
      (∀ v : VecN r, ∃ u : U, innerX u = v) →
      Restriction.Program k (subblockExtInputs (r := r) (d := d) B)
        (subblockExtTargets innerA innerX rest) →
      (r + d) * (r + d) - r * r ≤ k ∧
        Restriction.Program (k - ((r + d) * (r + d) - r * r)) B
          (fun f => rest f ∨ ∃ i : Fin r, f = fun u => dotN r (innerA u i) (innerX u))
  | 0, k, U, B, rest, innerA, innerX, _, p => by
    let emb0 : U → SubblockExtDom r 0 U := fun u => (u, fun _ _ => false, Fin.elim0)
    have hp0 := Restriction.programPull p emb0 (C := B) (by
      rintro f (⟨g, hg, rfl⟩ | ⟨i, j, hnot, rfl⟩ | ⟨j, rfl⟩)
      · exact .base g hg
      · exact False.elim (hnot ⟨i.isLt, j.isLt⟩)
      · exact j.elim0)
    have hp0' : Restriction.Program k B
        (fun f => rest f ∨ ∃ i : Fin r, f = fun u => dotN r (innerA u i) (innerX u)) := by
      refine Restriction.decode hp0 ?_
      rintro f (hf | ⟨i, rfl⟩)
      · exact .base _ ⟨fun q => f q.1, Or.inl ⟨f, hf, rfl⟩, rfl⟩
      · refine .base _ ⟨_, Or.inr ⟨i, rfl⟩, funext fun u => ?_⟩
        simp only [Restriction.pull, emb0]
        congr 1
        · funext j; simp [overlayTopLeft, i.isLt, j.isLt]
        · funext j; simp [concatVec, j.isLt]
    have h0 : (r + 0) * (r + 0) - r * r = 0 := by simp
    rw [h0, Nat.sub_zero]
    exact ⟨Nat.zero_le k, hp0'⟩
  | d + 1, k, U, B, rest, innerA, innerX, hxSurj, p => by
    -- Peel the outermost frame `(r + d + 1) → (r + d)` via `peel_outer_frame`, then recurse on `d`!
    let U' := SubblockExtDom r d U
    let B' : Family U' := subblockExtInputs (r := r) (d := d) B
    let innerA' : U' → MatN (r + d) := fun q => overlayTopLeft r d (innerA q.1) q.2.1
    let innerX' : U' → VecN (r + d) := fun q => concatVec r d (innerX q.1) q.2.2
    let emb : OuterFrameDom (r + d) U' → SubblockExtDom r (d + 1) U :=
      fun ⟨⟨u, A_in, x_in⟩, lastRow, lastCol, xLast⟩ =>
        (u,
         fun i j =>
           Fin.lastCases (lastRow j) (fun i' =>
             Fin.lastCases (lastCol i') (fun j' => A_in i' j') j) i,
         Fin.lastCases xLast x_in)
    have hconcat : ∀ (q : OuterFrameDom (r + d) U'),
        concatVec r (d + 1) (innerX q.1.1) (emb q).2.2 =
        Fin.lastCases q.2.2.2 (innerX' q.1) := by
      rintro ⟨⟨u, A_in, x_in⟩, lastRow, lastCol, xLast⟩
      funext j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [concatVec, emb, Fin.val_last, Fin.lastCases_last]
        have hnot : ¬ (r + d < r) := by omega
        simp only [show r.add d = r + d from rfl, hnot, ↓reduceDIte]
        have hidx : (⟨r + d - r, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp [Fin.val_last])
        rw [hidx, Fin.lastCases_last]
      · simp only [concatVec, innerX', emb, Fin.val_castSucc, Fin.lastCases_castSucc]
        by_cases hj : j'.val < r
        · simp [hj]
        · simp only [hj, ↓reduceDIte]
          have hjlt : j'.val < r + d := j'.isLt
          have hidx : (⟨j'.val - r, by omega⟩ : Fin (d + 1)) = (⟨j'.val - r, by omega⟩ : Fin d).castSucc := rfl
          rw [hidx, Fin.lastCases_castSucc]
    have hoverlay_cast : ∀ (q : OuterFrameDom (r + d) U') (i' : Fin (r + d)),
        overlayTopLeft r (d + 1) (innerA q.1.1) (emb q).2.1 i'.castSucc =
        Fin.lastCases (q.2.2.1 i') (innerA' q.1 i') := by
      rintro ⟨⟨u, A_in, x_in⟩, lastRow, lastCol, xLast⟩ i'
      funext j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [overlayTopLeft, emb, Fin.val_castSucc, Fin.val_last, Fin.lastCases_castSucc, Fin.lastCases_last]
        have hnot : ¬ (i'.val < r ∧ r + d < r) := by omega
        simp only [show r.add d = r + d from rfl, hnot, ↓reduceDIte]
      · simp only [overlayTopLeft, innerA', emb, Fin.val_castSucc, Fin.lastCases_castSucc]
    have hoverlay_last : ∀ (q : OuterFrameDom (r + d) U'),
        overlayTopLeft r (d + 1) (innerA q.1.1) (emb q).2.1 (Fin.last (r + d)) = q.2.1 := by
      rintro ⟨⟨u, A_in, x_in⟩, lastRow, lastCol, xLast⟩
      funext j
      simp only [overlayTopLeft, emb, Fin.val_last]
      have hnot : ¬ (r + d < r ∧ j.val < r) := by omega
      simp only [hnot, ↓reduceDIte]
      change Fin.lastCases (lastRow j)
        (fun i' => Fin.lastCases (lastCol i') (fun j' => A_in i' j') j) (Fin.last (r + d)) = lastRow j
      rw [Fin.lastCases_last]
    have hp_frame : Restriction.Program k (outerFrameInputs (m := r + d) B')
        (outerFrameTargets innerA' innerX' (fun f => ∃ g, rest g ∧ f = fun q : U' => g q.1)) := by
      have hp1 := Restriction.programPull p emb (C := outerFrameInputs (m := r + d) B') (by
        rintro f (⟨g, hg, rfl⟩ | ⟨i, j, hnot, rfl⟩ | ⟨j, rfl⟩)
        · exact .base _ (Or.inl ⟨fun q => g q.1, Or.inl ⟨g, hg, rfl⟩,
            funext fun ⟨⟨u, A_in, x_in⟩, lastRow, lastCol, xLast⟩ => rfl⟩)
        · revert hnot
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro _
            exact .base _ (Or.inr (Or.inl ⟨j, funext fun ⟨⟨u, A_in, x_in⟩, lastRow, lastCol, xLast⟩ => by
              simp [Restriction.pull, emb]⟩))
          · refine Fin.lastCases ?_ (fun j' => ?_) j
            · intro _
              exact .base _ (Or.inr (Or.inr (Or.inl ⟨i', funext fun ⟨⟨u, A_in, x_in⟩, lastRow, lastCol, xLast⟩ => by
                simp [Restriction.pull, emb]⟩)))
            · intro hnot
              exact .base _ (Or.inl ⟨fun q => q.2.1 i' j',
                Or.inr (Or.inl ⟨i', j', hnot, rfl⟩),
                funext fun ⟨⟨u, A_in, x_in⟩, lastRow, lastCol, xLast⟩ => by
                  simp [Restriction.pull, emb]⟩)
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · exact .base _ (Or.inr (Or.inr (Or.inr (funext fun ⟨⟨u, A_in, x_in⟩, lastRow, lastCol, xLast⟩ => by
              simp [Restriction.pull, emb]))))
          · exact .base _ (Or.inl ⟨fun q => q.2.2 j', Or.inr (Or.inr ⟨j', rfl⟩),
              funext fun ⟨⟨u, A_in, x_in⟩, lastRow, lastCol, xLast⟩ => by
                simp [Restriction.pull, emb]⟩))
      refine Restriction.decode hp1 ?_
      rintro f (⟨_, ⟨g, hg, rfl⟩, rfl⟩ | ⟨i', rfl⟩ | rfl)
      · exact .base _ ⟨fun q => g q.1, Or.inl ⟨g, hg, rfl⟩,
          funext fun ⟨⟨u, A_in, x_in⟩, lastRow, lastCol, xLast⟩ => rfl⟩
      · refine .base _ ⟨_, Or.inr ⟨i'.castSucc, rfl⟩, funext fun q => ?_⟩
        simp only [Restriction.pull]
        rw [hoverlay_cast q i', hconcat q]
        change (dotN (r + d) (innerA' q.1 i') (innerX' q.1) ^^ (q.2.2.1 i' && q.2.2.2)) =
          dotN (r + d + 1) (Fin.lastCases (q.2.2.1 i') (innerA' q.1 i')) (Fin.lastCases q.2.2.2 (innerX' q.1))
        symm
        simpa using dotN_succ (r + d)
          (Fin.lastCases (q.2.2.1 i') (innerA' q.1 i')) (Fin.lastCases q.2.2.2 (innerX' q.1))
      · refine .base _ ⟨_, Or.inr ⟨Fin.last (r + d), rfl⟩, funext fun q => ?_⟩
        simp only [Restriction.pull]
        rw [hoverlay_last q, hconcat q]; rfl
    have hxSurj' : ∀ v : VecN (r + d), ∃ q : U', innerX' q = v := fun v => by
      obtain ⟨u0, hu0⟩ := hxSurj (fun j => v ⟨j.val, by omega⟩)
      refine ⟨(u0, fun _ _ => false, fun j => v ⟨r + j.val, by omega⟩), funext fun j => ?_⟩
      simp only [innerX', concatVec]
      by_cases hj : j.val < r
      · simp [hj, hu0]
      · simp only [hj, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
    obtain ⟨hle1, pr1⟩ := peel_outer_frame B' (fun f => ∃ g, rest g ∧ f = fun q : U' => g q.1)
      innerA' innerX' hxSurj' hp_frame
    have pr1' : Restriction.Program (k - (2 * (r + d) + 1)) B'
        (subblockExtTargets innerA innerX rest) := by
      refine Restriction.decode pr1 ?_
      rintro f (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
      · exact .base _ (Or.inl ⟨g, hg, rfl⟩)
      · exact .base _ (Or.inr ⟨i, rfl⟩)
    obtain ⟨hle2, pr2⟩ := peel_to_subblock r d B rest innerA innerX hxSurj pr1'
    have hsq : (r + (d + 1)) * (r + (d + 1)) - r * r =
        (2 * (r + d) + 1) + ((r + d) * (r + d) - r * r) := by
      have hle_rr : r * r ≤ (r + d) * (r + d) := Nat.mul_le_mul (by omega) (by omega)
      have h1 : (r + (d + 1)) * (r + (d + 1)) = (r + d) * (r + d) + (2 * (r + d) + 1) := by
        have hstep : r + (d + 1) = (r + d) + 1 := by omega
        rw [hstep, Nat.succ_mul, Nat.mul_succ]; omega
      omega
    have hle_tot : (r + (d + 1)) * (r + (d + 1)) - r * r ≤ k := by omega
    have hsub_eq : k - ((r + (d + 1)) * (r + (d + 1)) - r * r) =
        (k - (2 * (r + d) + 1)) - ((r + d) * (r + d) - r * r) := by omega
    exact ⟨hle_tot, hsub_eq ▸ pr2⟩

/-! ### 4. `n²`-Gate Block Peels for Rank-1 (`n ≥ 1`) and Rank-2 (`n ≥ 2`) Hyperplanes -/

/-- One `n × n` block `(A, x)` constrained by the canonical rank-1 hyperplane `A 0 0 = t u`. -/
abbrev Rank1BlockDom (n : Nat) (U : Type) := U × MatN n × VecN n

def rank1BlockInputs {n : Nat} {U : Type} (B : Family U) : Family (Rank1BlockDom n U) :=
  fun f =>
    (∃ g, B g ∧ f = fun q => g q.1) ∨
    (∃ i j : Fin n, ¬ (i.val = 0 ∧ j.val = 0) ∧ f = fun q => q.2.1 i j) ∨
    (∃ j : Fin n, f = fun q => q.2.2 j)

def rank1BlockTargets {n : Nat} (_hn : 1 ≤ n) {U : Type} (t : U → Bool)
    (rest : Family U) : Family (Rank1BlockDom n U) :=
  fun f =>
    (∃ g, rest g ∧ f = fun q => g q.1) ∨
    (∃ i : Fin n, f = fun q =>
      dotN n (fun j => if i.val = 0 ∧ j.val = 0 then t q.1 else q.2.1 i j) q.2.2)

/-- **Canonical Rank-1 Hyperplane `n²`-Gate Block Peel (`peel_rank1_block_n`, `n ≥ 1`):**
    Peels `n²` unrestricted AND gates for ANY `B` (including arbitrary oracles) and ANY `rest`. -/
theorem peel_rank1_block_n {n k : Nat} (hn : 1 ≤ n) {U : Type}
    (B rest : Family U) (t : U → Bool) (ht : ∀ b : Bool, ∃ u : U, t u = b)
    (p : Restriction.Program k (rank1BlockInputs B) (rank1BlockTargets hn t rest)) :
    n * n ≤ k ∧ Restriction.Program (k - n * n) B rest := by
  obtain ⟨d, hd⟩ : ∃ d, n = 1 + d := ⟨n - 1, by omega⟩
  subst hd
  let U1 := U × Bool
  let B1 : Family U1 := extBitInputs B
  let innerA : U1 → MatN 1 := fun q _ _ => t q.1
  let innerX : U1 → VecN 1 := fun q _ => q.2
  let rest1 : Family U1 := fun f => ∃ g, rest g ∧ f = fun q => g q.1
  let emb : SubblockExtDom 1 d U1 → Rank1BlockDom (1 + d) U :=
    fun ⟨⟨u, x0⟩, A, xrest⟩ => (u, A, concatVec 1 d (fun _ => x0) xrest)
  have hp1 : Restriction.Program k (subblockExtInputs (r := 1) (d := d) B1)
      (subblockExtTargets innerA innerX rest1) := by
    have hp := Restriction.programPull p emb (C := subblockExtInputs (r := 1) (d := d) B1) (by
      rintro f (⟨g, hg, rfl⟩ | ⟨i, j, hnot, rfl⟩ | ⟨j, rfl⟩)
      · exact .base _ (Or.inl ⟨fun q => g q.1, Or.inl ⟨g, hg, rfl⟩, rfl⟩)
      · have hnot' : ¬ (i.val < 1 ∧ j.val < 1) := by omega
        exact .base _ (Or.inr (Or.inl ⟨i, j, hnot', rfl⟩))
      · by_cases hj : j.val < 1
        · exact .base _ (Or.inl ⟨fun q => q.2, Or.inr rfl,
            funext fun ⟨⟨u, x0⟩, A, xrest⟩ => by simp [Restriction.pull, emb, concatVec, hj]⟩)
        · exact .base _ (Or.inr (Or.inr ⟨⟨j.val - 1, by omega⟩,
            funext fun ⟨⟨u, x0⟩, A, xrest⟩ => by simp [Restriction.pull, emb, concatVec, hj]⟩)))
    refine Restriction.decode hp ?_
    rintro f (⟨_, ⟨g, hg, rfl⟩, rfl⟩ | ⟨i, rfl⟩)
    · exact .base _ ⟨fun q => g q.1, Or.inl ⟨g, hg, rfl⟩, rfl⟩
    · refine .base _ ⟨_, Or.inr ⟨i, rfl⟩, funext fun ⟨⟨u, x0⟩, A, xrest⟩ => ?_⟩
      simp only [Restriction.pull, emb]
      congr 1; funext j
      by_cases h : i.val = 0 ∧ j.val = 0
      · simp [overlayTopLeft, innerA, h]
      · have hlt : ¬ (i.val < 1 ∧ j.val < 1) := by omega
        simp only [overlayTopLeft, h, hlt, ↓reduceDIte, ↓reduceIte]
  have hx1Surj : ∀ v : VecN 1, ∃ q : U1, innerX q = v := fun v => by
    obtain ⟨u0, _⟩ := ht false
    exact ⟨(u0, v ⟨0, by omega⟩), funext fun j => by
      have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hj]⟩
  obtain ⟨hle1, pr1⟩ := peel_to_subblock 1 d B1 rest1 innerA innerX hx1Surj hp1
  have pr1_bit : Restriction.Program (k - ((1 + d) * (1 + d) - 1 * 1))
      (extBitInputs B) (extBitTargets rest [t]) := by
    refine Restriction.decode pr1 ?_
    rintro f (⟨g, hg, rfl⟩ | ⟨fi, hfi, rfl⟩)
    · exact .base _ (Or.inl ⟨g, hg, rfl⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfi
      subst hfi
      refine .base _ (Or.inr ⟨⟨0, by omega⟩, funext fun ⟨u, x0⟩ => ?_⟩)
      have hfin1 : List.finRange 1 = [⟨0, by omega⟩] := rfl
      simp [dotN, hfin1, innerA, innerX]
  have hindep : LinIndepModConst [t] := by
    intro c hclen hct
    cases c with
    | nil => cases hclen
    | cons b bs =>
      cases bs with
      | nil =>
        have hb : b = true := by simpa [SharedRowColBatchLower.anyTrue] using hct
        subst hb
        intro constVal heq
        obtain ⟨u0, hu0⟩ := ht (!constVal)
        have h := congrFun heq u0
        simp [SharedRowColBatchLower.xorSub, plus, hu0] at h
      | cons _ _ => simp at hclen
  obtain ⟨hle2, pr2⟩ := peel_mul_bit hindep pr1_bit
  simp only [List.length_cons, List.length_nil] at hle2 pr2
  have h1d_ge1 : 1 ≤ (1 + d) * (1 + d) := Nat.mul_le_mul (by omega : 1 ≤ 1 + d) (by omega : 1 ≤ 1 + d)
  have hle_tot : (1 + d) * (1 + d) ≤ k := by omega
  have heq : k - (1 + d) * (1 + d) = k - ((1 + d) * (1 + d) - 1 * 1) - 1 := by omega
  exact ⟨hle_tot, heq ▸ pr2⟩

/-- One `n × n` block `(A, x)` (`2 ≤ n`) constrained by the canonical rank-2 hyperplane
    `A 0 0 ⊕ A 1 1 = t u` (i.e. `A 1 1 := A 0 0 ⊕ t u`). -/
abbrev Rank2BlockDom (n : Nat) (U : Type) := U × MatN n × VecN n

def rank2BlockInputs {n : Nat} {U : Type} (B : Family U) : Family (Rank2BlockDom n U) :=
  fun f =>
    (∃ g, B g ∧ f = fun q => g q.1) ∨
    (∃ i j : Fin n, ¬ (i.val = 1 ∧ j.val = 1) ∧ f = fun q => q.2.1 i j) ∨
    (∃ j : Fin n, f = fun q => q.2.2 j)

def rank2BlockTargets {n : Nat} (hn : 2 ≤ n) {U : Type} (t : U → Bool)
    (rest : Family U) : Family (Rank2BlockDom n U) :=
  fun f =>
    (∃ g, rest g ∧ f = fun q => g q.1) ∨
    (∃ i : Fin n, f = fun q =>
      dotN n (fun j =>
        if i.val = 1 ∧ j.val = 1 then xor (q.2.1 ⟨0, by omega⟩ ⟨0, by omega⟩) (t q.1)
        else q.2.1 i j) q.2.2)

/-- **Canonical Rank-2 Hyperplane `n²`-Gate Block Peel (`peel_rank2_block_n`, `n ≥ 2`):**
    Peels `n² - 4` gates via `peel_to_subblock 2` and then peels the residual `4` gates via
    `AllSBatchClassification.peel_o09_block_4` — total **`n²` unrestricted AND gates** for ANY
    base family `B` (including arbitrary Boolean oracles!) and ANY finite list of base targets `rest`! -/
theorem peel_rank2_block_n {n k : Nat} (hn : 2 ≤ n) {U : Type}
    (B : Family U) (rest : List (Signal U))
    (t : U → Bool) (ht : ∀ b : Bool, ∃ u : U, t u = b)
    (p : Restriction.Program k (rank2BlockInputs B) (rank2BlockTargets hn t (fun f => f ∈ rest))) :
    n * n ≤ k ∧ Restriction.Program (k - n * n) B (fun f => f ∈ rest) := by
  obtain ⟨d, hd⟩ : ∃ d, n = 2 + d := ⟨n - 2, by omega⟩
  subst hd
  let U2 := U × Bool × Bool × Bool × Bool × Bool
  let B2 : Family U2 := fun f =>
    (∃ g, B g ∧ f = fun z => g z.1) ∨
    f = (fun z => z.2.1) ∨ f = (fun z => z.2.2.1) ∨
    f = (fun z => z.2.2.2.1) ∨ f = (fun z => z.2.2.2.2.1) ∨ f = (fun z => z.2.2.2.2.2)
  let innerA : U2 → MatN 2 := fun z i j =>
    match i.val, j.val with
    | 0, 0 => z.2.1
    | 0, _ => z.2.2.1
    | _, 0 => z.2.2.2.1
    | _, _ => xor z.2.1 (t z.1)
  let innerX : U2 → VecN 2 := fun z j =>
    match j.val with
    | 0 => z.2.2.2.2.1
    | _ => z.2.2.2.2.2
  let rest2 : Family U2 := fun f => ∃ g ∈ rest, f = fun z => g z.1
  let emb : SubblockExtDom 2 d U2 → Rank2BlockDom (2 + d) U :=
    fun ⟨z, A, xrest⟩ =>
      (z.1,
       fun i j =>
         if i.val = 0 ∧ j.val = 0 then z.2.1
         else if i.val = 0 ∧ j.val = 1 then z.2.2.1
         else if i.val = 1 ∧ j.val = 0 then z.2.2.2.1
         else A i j,
       concatVec 2 d (innerX z) xrest)
  have hp1 : Restriction.Program k (subblockExtInputs (r := 2) (d := d) B2)
      (subblockExtTargets innerA innerX rest2) := by
    have hp := Restriction.programPull p emb (C := subblockExtInputs (r := 2) (d := d) B2) (by
      rintro f (⟨g, hg, rfl⟩ | ⟨i, j, hnot, rfl⟩ | ⟨j, rfl⟩)
      · exact .base _ (Or.inl ⟨fun z => g z.1, Or.inl ⟨g, hg, rfl⟩, rfl⟩)
      · by_cases h00 : i.val = 0 ∧ j.val = 0
        · exact .base _ (Or.inl ⟨fun z => z.2.1, Or.inr (Or.inl rfl),
            funext fun ⟨z, A, xrest⟩ => by simp [Restriction.pull, emb, h00]⟩)
        · by_cases h01 : i.val = 0 ∧ j.val = 1
          · exact .base _ (Or.inl ⟨fun z => z.2.2.1, Or.inr (Or.inr (Or.inl rfl)),
              funext fun ⟨z, A, xrest⟩ => by simp [Restriction.pull, emb, h01]⟩)
          · by_cases h10 : i.val = 1 ∧ j.val = 0
            · exact .base _ (Or.inl ⟨fun z => z.2.2.2.1, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
                funext fun ⟨z, A, xrest⟩ => by simp [Restriction.pull, emb, h10]⟩)
            · have houter : ¬ (i.val < 2 ∧ j.val < 2) := by omega
              exact .base _ (Or.inr (Or.inl ⟨i, j, houter,
                funext fun ⟨z, A, xrest⟩ => by
                  simp only [Restriction.pull, emb]
                  rw [ite_eq_right (fun h => absurd h h00),
                      ite_eq_right (fun h => absurd h h01),
                      ite_eq_right (fun h => absurd h h10)]⟩))
      · by_cases hj0 : j.val = 0
        · exact .base _ (Or.inl ⟨fun z => z.2.2.2.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
            funext fun ⟨z, A, xrest⟩ => by
              simp [Restriction.pull, emb, concatVec, innerX, hj0]⟩)
        · by_cases hj1 : j.val = 1
          · exact .base _ (Or.inl ⟨fun z => z.2.2.2.2.2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
              funext fun ⟨z, A, xrest⟩ => by
                simp [Restriction.pull, emb, concatVec, innerX, hj1]⟩)
          · have hge : ¬ (j.val < 2) := by omega
            exact .base _ (Or.inr (Or.inr ⟨⟨j.val - 2, by omega⟩,
              funext fun ⟨z, A, xrest⟩ => by simp [Restriction.pull, emb, concatVec, hge]⟩)))
    refine Restriction.decode hp ?_
    rintro f (⟨_, ⟨g, hg, rfl⟩, rfl⟩ | ⟨i, rfl⟩)
    · exact .base _ ⟨fun q => g q.1, Or.inl ⟨g, hg, rfl⟩, rfl⟩
    · refine .base _ ⟨_, Or.inr ⟨i, rfl⟩, funext fun ⟨z, A, xrest⟩ => ?_⟩
      simp only [Restriction.pull, emb]
      congr 1; funext j
      by_cases hlt : i.val < 2 ∧ j.val < 2
      · simp only [overlayTopLeft, hlt]
        have hi2 : i.val = 0 ∨ i.val = 1 := by omega
        have hj2 : j.val = 0 ∨ j.val = 1 := by omega
        rcases hi2 with hi0 | hi1 <;> rcases hj2 with hj0 | hj1
        · simp [innerA, hi0, hj0]
        · simp [innerA, hi0, hj1]
        · simp [innerA, hi1, hj0]
        · simp [innerA, hi1, hj1]
      · have h11 : ¬ (i.val = 1 ∧ j.val = 1) := by omega
        have h00 : ¬ (i.val = 0 ∧ j.val = 0) := by omega
        have h01 : ¬ (i.val = 0 ∧ j.val = 1) := by omega
        have h10 : ¬ (i.val = 1 ∧ j.val = 0) := by omega
        simp only [overlayTopLeft, hlt, ↓reduceDIte]
        rw [ite_eq_right (fun h => absurd h h11),
            ite_eq_right (fun h => absurd h h00),
            ite_eq_right (fun h => absurd h h01),
            ite_eq_right (fun h => absurd h h10)]
  have hx2Surj : ∀ v : VecN 2, ∃ z : U2, innerX z = v := fun v => by
    obtain ⟨u0, _⟩ := ht false
    refine ⟨(u0, false, false, false, v ⟨0, by omega⟩, v ⟨1, by omega⟩), funext fun j => ?_⟩
    have hj : j.val = 0 ∨ j.val = 1 := by omega
    rcases hj with h0 | h1
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext h0; rw [hj_eq]; rfl
    · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext h1; rw [hj_eq]; rfl
  obtain ⟨hle1, pr1⟩ := peel_to_subblock 2 d B2 rest2 innerA innerX hx2Surj hp1
  have pr1_o09 : Restriction.Program (k - ((2 + d) * (2 + d) - 2 * 2)) B2
      (fun f =>
        (∃ g ∈ rest, f = fun z => g z.1) ∨
        f = (fun z => xor (z.2.1 && z.2.2.2.2.1) (z.2.2.1 && z.2.2.2.2.2)) ∨
        f = (fun z => xor (z.2.2.2.1 && z.2.2.2.2.1) (xor z.2.1 (t z.1) && z.2.2.2.2.2))) := by
    have hfin2 : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
    refine Restriction.decode pr1 ?_
    rintro f (⟨g, hg, rfl⟩ | rfl | rfl)
    · exact .base _ (Or.inl ⟨g, hg, rfl⟩)
    · refine .base _ (Or.inr ⟨⟨0, by omega⟩, funext fun z => ?_⟩)
      simp [dotN, hfin2, innerA, innerX]
    · refine .base _ (Or.inr ⟨⟨1, by omega⟩, funext fun z => ?_⟩)
      simp [dotN, hfin2, innerA, innerX]
  obtain ⟨r, hr, pr2⟩ := peel_o09_block_4 t ht rest pr1_o09
  have h2d_ge4 : 4 ≤ (2 + d) * (2 + d) := Nat.mul_le_mul (by omega : 2 ≤ 2 + d) (by omega : 2 ≤ 2 + d)
  have hle_tot : (2 + d) * (2 + d) ≤ k := by omega
  have heq : k - (2 + d) * (2 + d) = r := by omega
  exact ⟨hle_tot, heq ▸ pr2⟩

/-! ### 5. General `n × n` Hyperplane Batch Domain, Conjugation Transport, & Exact `MC = n² s` -/

/-- Domain for `s` `n × n` matrix-vector products `(A₁ x₁, …, Aₛ xₛ)` sharing the hyperplane
    functional `tr(Φ Aᵢ) = t` across all `i : Fin s`. -/
structure HyperplaneBatchDom (n : Nat) (Φ : MatN n) (s : Nat) where
  t : Bool
  A : Fin s → MatN n
  htr : ∀ i : Fin s, trProdN n Φ (A i) = t
  x : Fin s → VecN n

/-- Inputs WITH AN ARBITRARY BOOLEAN ORACLE of the shared hyperplane bit `t = tr(Φ Aᵢ)`
    (plus all matrix entries `A i r c` and vector entries `x i j`). -/
def hyperplaneBatchOracleInputs (n : Nat) (Φ : MatN n) (s : Nat) :
    Family (HyperplaneBatchDom n Φ s) :=
  fun f =>
    (∃ φ : Bool → Bool, f = fun d => φ d.t) ∨
    (∃ (i : Fin s) (r c : Fin n), f = fun d => d.A i r c) ∨
    (∃ (i : Fin s) (j : Fin n), f = fun d => d.x i j)

/-- Raw inputs (no oracle) for `HyperplaneBatchDom n Φ s`. -/
def hyperplaneBatchRawInputs (n : Nat) (Φ : MatN n) (s : Nat) :
    Family (HyperplaneBatchDom n Φ s) :=
  fun f =>
    (∃ (i : Fin s) (r c : Fin n), f = fun d => d.A i r c) ∨
    (∃ (i : Fin s) (j : Fin n), f = fun d => d.x i j)

/-- Target outputs `(A₁ x₁, …, Aₛ xₛ)` (`n * s` Boolean outputs). -/
def hyperplaneBatchOutputs (n : Nat) (Φ : MatN n) (s : Nat) :
    Family (HyperplaneBatchDom n Φ s) :=
  fun f => ∃ (i : Fin s) (r : Fin n), f = fun d => matVecN n (d.A i) (d.x i) r

/-- **`GL_n × GL_n` Conjugation Transport for Hyperplane Batches (with Arbitrary Oracle):**
    If `Q · Φ · P = Ψ` with `P, Q ∈ GL_n(𝔽₂)`, then any `k`-gate circuit on the `Φ`-hyperplane
    transports to a `k`-gate circuit on the `Ψ`-hyperplane! -/
theorem hyperplane_batch_conjugate_lower {n s k : Nat} {Φ Ψ : MatN n}
    (P Q : MatN n) (hP : InvertibleN n P) (hQ : InvertibleN n Q)
    (hconj : matMulN n Q (matMulN n Φ P) = Ψ)
    (p : Restriction.Program k (hyperplaneBatchOracleInputs n Φ s) (hyperplaneBatchOutputs n Φ s)) :
    Restriction.Program k (hyperplaneBatchOracleInputs n Ψ s) (hyperplaneBatchOutputs n Ψ s) := by
  obtain ⟨Pi, hPiL, hPiR⟩ := hP
  obtain ⟨Qi, hQiL, hQiR⟩ := hQ
  let emb : HyperplaneBatchDom n Ψ s → HyperplaneBatchDom n Φ s := fun d =>
    { t := d.t
      A := fun i => matMulN n P (matMulN n (d.A i) Q)
      htr := fun i => by rw [trProdN_cycle, hconj, d.htr i]
      x := fun i => matVecN n Qi (d.x i) }
  have hp := Restriction.programPull p emb (C := hyperplaneBatchOracleInputs n Ψ s) (by
    rintro f (⟨φ, rfl⟩ | ⟨i, r, c, rfl⟩ | ⟨i, j, rfl⟩)
    · exact .base _ (Or.inl ⟨φ, rfl⟩)
    · change Aff (hyperplaneBatchOracleInputs n Ψ s)
        (fun d => dotN n (P r) (fun l => dotN n (d.A i l) (fun m => Q m c)))
      exact aff_dotN_const_left (P r) _ (fun l =>
        aff_dotN_const_right _ (fun m => Q m c) (fun m =>
          .base _ (Or.inr (Or.inl ⟨i, l, m, rfl⟩))))
    · change Aff (hyperplaneBatchOracleInputs n Ψ s) (fun d => dotN n (Qi j) (d.x i))
      exact aff_dotN_const_left (Qi j) _ (fun m => .base _ (Or.inr (Or.inr ⟨i, m, rfl⟩))))
  refine Restriction.decode hp ?_
  rintro _ ⟨i, r, rfl⟩
  have hrec : ∀ d : HyperplaneBatchDom n Ψ s,
      matVecN n (d.A i) (d.x i) r =
      dotN n (Pi r) (fun l => matVecN n ((emb d).A i) ((emb d).x i) l) := by
    intro d
    change matVecN n (d.A i) (d.x i) r = matVecN n Pi (matVecN n ((emb d).A i) ((emb d).x i)) r
    dsimp only [emb]
    rw [← matVecN_assoc, ← matVecN_assoc,
        ← matMulN_assoc n Pi P _, hPiL, matMulN_id_left,
        matMulN_assoc, hQiR, matMulN_id_right]
  have heq : (fun d : HyperplaneBatchDom n Ψ s => matVecN n (d.A i) (d.x i) r) =
      (fun d => dotN n (Pi r) (fun l => Restriction.pull emb (fun e => matVecN n (e.A i) (e.x i) l) d)) :=
    funext hrec
  rw [heq]
  exact aff_dotN_const_left (Pi r) _ (fun l => .base _ ⟨_, ⟨i, l, rfl⟩, rfl⟩)

/-- Canonical rank-1 hyperplane lower bound: `n² s ≤ k` for ALL `n ≥ 1, s ≥ 0` (with oracle!). -/
theorem general_diag1_hyperplane_lower (n : Nat) (hn : 1 ≤ n) :
    ∀ (s k : Nat),
      Restriction.Program k (hyperplaneBatchOracleInputs n (diag1Mat n) s)
        (hyperplaneBatchOutputs n (diag1Mat n) s) →
      n * n * s ≤ k
  | 0, _, _ => Nat.zero_le _
  | s + 1, k, p => by
    let emb : Rank1BlockDom n (HyperplaneBatchDom n (diag1Mat n) s) →
        HyperplaneBatchDom n (diag1Mat n) (s + 1) :=
      fun ⟨u, A, x⟩ =>
        { t := u.t
          A := Fin.lastCases (fun i j => if i.val = 0 ∧ j.val = 0 then u.t else A i j) u.A
          htr := fun i => by
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · simp [trProdN_diag1 hn]
            · simpa using u.htr i'
          x := Fin.lastCases x u.x }
    have hp : Restriction.Program k
        (rank1BlockInputs (hyperplaneBatchOracleInputs n (diag1Mat n) s))
        (rank1BlockTargets hn (fun u => u.t) (hyperplaneBatchOutputs n (diag1Mat n) s)) := by
      have hp1 := Restriction.programPull p emb
        (C := rank1BlockInputs (hyperplaneBatchOracleInputs n (diag1Mat n) s)) (by
          rintro f (⟨φ, rfl⟩ | ⟨i, r, c, rfl⟩ | ⟨i, j, rfl⟩)
          · exact .base _ (Or.inl ⟨fun u => φ u.t, Or.inl ⟨φ, rfl⟩, rfl⟩)
          · refine Fin.lastCases ?_ (fun i' => ?_) i
            · by_cases h00 : r.val = 0 ∧ c.val = 0
              · exact .base _ (Or.inl ⟨fun u => u.t, Or.inl ⟨id, rfl⟩,
                  funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb, h00]⟩)
              · exact .base _ (Or.inr (Or.inl ⟨r, c, h00,
                  funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb, h00]⟩))
            · exact .base _ (Or.inl ⟨fun u => u.A i' r c, Or.inr (Or.inl ⟨i', r, c, rfl⟩),
                funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb]⟩)
          · refine Fin.lastCases ?_ (fun i' => ?_) i
            · exact .base _ (Or.inr (Or.inr ⟨j, funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb]⟩))
            · exact .base _ (Or.inl ⟨fun u => u.x i' j, Or.inr (Or.inr ⟨i', j, rfl⟩),
                funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb]⟩))
      refine Restriction.decode hp1 ?_
      rintro f (⟨_, ⟨i, r, rfl⟩, rfl⟩ | ⟨r, rfl⟩)
      · exact .base _ ⟨_, ⟨i.castSucc, r, rfl⟩, funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb]⟩
      · exact .base _ ⟨_, ⟨Fin.last s, r, rfl⟩, funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb, matVecN]⟩
    have ht : ∀ b : Bool, ∃ u : HyperplaneBatchDom n (diag1Mat n) s, u.t = b := fun b =>
      ⟨{ t := b, A := fun _ i j => if i.val = 0 ∧ j.val = 0 then b else false
         htr := fun _ => by simp [trProdN_diag1 hn], x := fun _ _ => false }, rfl⟩
    obtain ⟨hle, pr⟩ := peel_rank1_block_n hn (hyperplaneBatchOracleInputs n (diag1Mat n) s)
      (hyperplaneBatchOutputs n (diag1Mat n) s) (fun u => u.t) ht hp
    have ih := general_diag1_hyperplane_lower n hn s (k - n * n) pr
    rw [Nat.mul_succ]; omega

/-- Canonical rank-2 hyperplane lower bound: `n² s ≤ k` for ALL `n ≥ 2, s ≥ 0` (with oracle!). -/
theorem general_diag2_hyperplane_lower (n : Nat) (hn : 2 ≤ n) :
    ∀ (s k : Nat),
      Restriction.Program k (hyperplaneBatchOracleInputs n (diag2Mat n) s)
        (hyperplaneBatchOutputs n (diag2Mat n) s) →
      n * n * s ≤ k
  | 0, _, _ => Nat.zero_le _
  | s + 1, k, p => by
    let restList : List (Signal (HyperplaneBatchDom n (diag2Mat n) s)) :=
      (List.finRange s).flatMap (fun i =>
        (List.finRange n).map (fun r d => matVecN n (d.A i) (d.x i) r))
    let emb : Rank2BlockDom n (HyperplaneBatchDom n (diag2Mat n) s) →
        HyperplaneBatchDom n (diag2Mat n) (s + 1) :=
      fun ⟨u, A, x⟩ =>
        { t := u.t
          A := Fin.lastCases (fun i j =>
            if i.val = 1 ∧ j.val = 1 then xor (A ⟨0, by omega⟩ ⟨0, by omega⟩) u.t
            else A i j) u.A
          htr := fun i => by
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · simp only [Fin.lastCases_last, trProdN_diag2 hn]
              have h01 : ¬ (0 = 1 ∧ 0 = 1) := by decide
              simp only [h01, ↓reduceIte, and_self]
              cases A ⟨0, by omega⟩ ⟨0, by omega⟩ <;> cases u.t <;> rfl
            · simpa using u.htr i'
          x := Fin.lastCases x u.x }
    have hp : Restriction.Program k
        (rank2BlockInputs (hyperplaneBatchOracleInputs n (diag2Mat n) s))
        (rank2BlockTargets hn (fun u => u.t) (fun f => f ∈ restList)) := by
      have hp1 := Restriction.programPull p emb
        (C := rank2BlockInputs (hyperplaneBatchOracleInputs n (diag2Mat n) s)) (by
          rintro f (⟨φ, rfl⟩ | ⟨i, r, c, rfl⟩ | ⟨i, j, rfl⟩)
          · exact .base _ (Or.inl ⟨fun u => φ u.t, Or.inl ⟨φ, rfl⟩, rfl⟩)
          · refine Fin.lastCases ?_ (fun i' => ?_) i
            · by_cases h11 : r.val = 1 ∧ c.val = 1
              · have h00not : ¬ ((⟨0, by omega⟩ : Fin n).val = 1 ∧ (⟨0, by omega⟩ : Fin n).val = 1) := by simp
                have ha00 : Aff (rank2BlockInputs (hyperplaneBatchOracleInputs n (diag2Mat n) s))
                    (fun q : Rank2BlockDom n (HyperplaneBatchDom n (diag2Mat n) s) =>
                      q.2.1 ⟨0, by omega⟩ ⟨0, by omega⟩) :=
                  .base _ (Or.inr (Or.inl ⟨⟨0, by omega⟩, ⟨0, by omega⟩, h00not, rfl⟩))
                have ht0 : Aff (rank2BlockInputs (hyperplaneBatchOracleInputs n (diag2Mat n) s))
                    (fun q : Rank2BlockDom n (HyperplaneBatchDom n (diag2Mat n) s) => q.1.t) :=
                  .base _ (Or.inl ⟨fun u => u.t, Or.inl ⟨id, rfl⟩, rfl⟩)
                have heq : Restriction.pull emb (fun d => d.A (Fin.last s) r c) =
                    fun q => xor (q.2.1 ⟨0, by omega⟩ ⟨0, by omega⟩) q.1.t := by
                  funext ⟨u, A, x⟩; simp [Restriction.pull, emb, h11]
                rw [heq]; exact .add ha00 ht0
              · exact .base _ (Or.inr (Or.inl ⟨r, c, h11,
                  funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb, h11]⟩))
            · exact .base _ (Or.inl ⟨fun u => u.A i' r c, Or.inr (Or.inl ⟨i', r, c, rfl⟩),
                funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb]⟩)
          · refine Fin.lastCases ?_ (fun i' => ?_) i
            · exact .base _ (Or.inr (Or.inr ⟨j, funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb]⟩))
            · exact .base _ (Or.inl ⟨fun u => u.x i' j, Or.inr (Or.inr ⟨i', j, rfl⟩),
                funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb]⟩))
      refine Restriction.decode hp1 ?_
      rintro f (⟨g, hg, rfl⟩ | ⟨r, rfl⟩)
      · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hg
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hi
        exact .base _ ⟨_, ⟨i.castSucc, r, rfl⟩, funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb]⟩
      · exact .base _ ⟨_, ⟨Fin.last s, r, rfl⟩, funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb, matVecN]⟩
    have ht : ∀ b : Bool, ∃ u : HyperplaneBatchDom n (diag2Mat n) s, u.t = b := fun b =>
      ⟨{ t := b, A := fun _ i j => if i.val = 0 ∧ j.val = 0 then b else false
         htr := fun _ => by simp [trProdN_diag2 hn], x := fun _ _ => false }, rfl⟩
    obtain ⟨hle, pr⟩ := peel_rank2_block_n hn (hyperplaneBatchOracleInputs n (diag2Mat n) s)
      restList (fun u => u.t) ht hp
    have pr' : Restriction.Program (k - n * n) (hyperplaneBatchOracleInputs n (diag2Mat n) s)
        (hyperplaneBatchOutputs n (diag2Mat n) s) := by
      refine Restriction.decode pr ?_
      rintro _ ⟨i, r, rfl⟩
      exact .base _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩⟩)
    have ih := general_diag2_hyperplane_lower n hn s (k - n * n) pr'
    rw [Nat.mul_succ]; omega

/-- Matching naive `n² s`-gate upper bound using raw inputs only (no oracle). -/
theorem hyperplane_batch_upper (n : Nat) (Φ : MatN n) (s : Nat) :
    Restriction.Program (n * n * s) (hyperplaneBatchRawInputs n Φ s) (hyperplaneBatchOutputs n Φ s) := by
  have hp := matVec_batch_upper n s (B := hyperplaneBatchRawInputs n Φ s)
    (fun i r c d => d.A i r c) (fun i j d => d.x i j)
    (fun i r c => .base _ (Or.inl ⟨i, r, c, rfl⟩))
    (fun i j => .base _ (Or.inr ⟨i, j, rfl⟩))
  refine Restriction.decode hp ?_
  rintro _ ⟨i, r, rfl⟩
  exact .base _ ⟨i, r, rfl⟩

private theorem lift_raw_to_oracle_hp {n s k : Nat} {Φ : MatN n}
    (p : Restriction.Program k (hyperplaneBatchRawInputs n Φ s) (hyperplaneBatchOutputs n Φ s)) :
    Restriction.Program k (hyperplaneBatchOracleInputs n Φ s) (hyperplaneBatchOutputs n Φ s) := by
  have hp := Restriction.programPull p id (C := hyperplaneBatchOracleInputs n Φ s) (by
    rintro f (h | h)
    · exact .base _ (Or.inr (Or.inl h))
    · exact .base _ (Or.inr (Or.inr h)))
  exact Restriction.decode hp (fun f hf => .base f ⟨f, hf, rfl⟩)

/-- **MAIN THEOREM 1 — General `n × n` Rank-1 & Rank-2 Hyperplane Exact Direct-Sum Theorem (`MC = n² s`):**
    For ALL `n ≥ 2`, ALL `s ≥ 0`, and EVERY `Φ : MatN n` of rank `1` (`EquivDiag1 n Φ`) or
    rank `2` (`EquivDiag2 n Φ`), exact unrestricted multiplicative complexity of
    `(A₁ x₁, …, Aₛ xₛ | tr(Φ Aᵢ) = tr(Φ Aⱼ))` equals `n² s` — BOTH raw AND with an arbitrary
    Boolean oracle of the shared hyperplane bit `tr(Φ A₁)`! -/
theorem general_rank_le_2_hyperplane_exact (n : Nat) (hn : 2 ≤ n) (Φ : MatN n)
    (hrk : EquivDiag1 n Φ ∨ EquivDiag2 n Φ) (s : Nat) :
    ((∀ {k : Nat}, Restriction.Program k (hyperplaneBatchRawInputs n Φ s)
        (hyperplaneBatchOutputs n Φ s) → n * n * s ≤ k) ∧
      Restriction.Program (n * n * s) (hyperplaneBatchRawInputs n Φ s)
        (hyperplaneBatchOutputs n Φ s)) ∧
    ((∀ {k : Nat}, Restriction.Program k (hyperplaneBatchOracleInputs n Φ s)
        (hyperplaneBatchOutputs n Φ s) → n * n * s ≤ k) ∧
      Restriction.Program (n * n * s) (hyperplaneBatchOracleInputs n Φ s)
        (hyperplaneBatchOutputs n Φ s)) := by
  have hlb : ∀ {k : Nat}, Restriction.Program k (hyperplaneBatchOracleInputs n Φ s)
      (hyperplaneBatchOutputs n Φ s) → n * n * s ≤ k := by
    intro k p
    rcases hrk with ⟨P, Q, hP, hQ, hconj⟩ | ⟨P, Q, hP, hQ, hconj⟩
    · exact general_diag1_hyperplane_lower n (by omega) s k
        (hyperplane_batch_conjugate_lower P Q hP hQ hconj p)
    · exact general_diag2_hyperplane_lower n hn s k
        (hyperplane_batch_conjugate_lower P Q hP hQ hconj p)
  exact ⟨⟨fun p => hlb (lift_raw_to_oracle_hp p), hyperplane_batch_upper n Φ s⟩,
         ⟨fun p => hlb p, lift_raw_to_oracle_hp (hyperplane_batch_upper n Φ s)⟩⟩

/-- Direct outer-product formulation for rank-1 `Φ = u ⊗ v` (`n ≥ 1, s ≥ 0`). -/
theorem general_rank1_outer_hyperplane_exact (n : Nat) (hn : 1 ≤ n) (u v : VecN n)
    (hu : ∃ p, u p = true) (hv : ∃ q, v q = true) (s : Nat) :
    (∀ {k : Nat}, Restriction.Program k (hyperplaneBatchOracleInputs n (fun i j => u i && v j) s)
      (hyperplaneBatchOutputs n (fun i j => u i && v j) s) → n * n * s ≤ k) ∧
    Restriction.Program (n * n * s) (hyperplaneBatchRawInputs n (fun i j => u i && v j) s)
      (hyperplaneBatchOutputs n (fun i j => u i && v j) s) := by
  obtain ⟨P, Q, hP, hQ, hconj⟩ := rank1_outer_equiv_diag1 hn u v hu hv
  exact ⟨fun p => general_diag1_hyperplane_lower n hn s _
    (hyperplane_batch_conjugate_lower P Q hP hQ hconj p),
    hyperplane_batch_upper n _ s⟩

/-- Direct outer-product formulation for rank-2 `Φ = u₁ ⊗ v₁ ⊕ u₂ ⊗ v₂` (`n ≥ 2, s ≥ 0`). -/
theorem general_rank2_outer_hyperplane_exact (n : Nat) (hn : 2 ≤ n) (u1 u2 v1 v2 : VecN n)
    (hu1 : ∃ p, u1 p = true) (hu2 : ∃ q, u2 q = true) (hune : ∃ r, u1 r ≠ u2 r)
    (hv1 : ∃ p, v1 p = true) (hv2 : ∃ q, v2 q = true) (hvne : ∃ r, v1 r ≠ v2 r) (s : Nat) :
    (∀ {k : Nat}, Restriction.Program k
        (hyperplaneBatchOracleInputs n (fun i j => xor (u1 i && v1 j) (u2 i && v2 j)) s)
        (hyperplaneBatchOutputs n (fun i j => xor (u1 i && v1 j) (u2 i && v2 j)) s) → n * n * s ≤ k) ∧
    Restriction.Program (n * n * s)
        (hyperplaneBatchRawInputs n (fun i j => xor (u1 i && v1 j) (u2 i && v2 j)) s)
        (hyperplaneBatchOutputs n (fun i j => xor (u1 i && v1 j) (u2 i && v2 j)) s) := by
  have hrk := rank2_outer_equiv_diag2 hn u1 u2 v1 v2 hu1 hu2 hune hv1 hv2 hvne
  exact ⟨(general_rank_le_2_hyperplane_exact n hn _ (Or.inr hrk) s).2.1,
         (general_rank_le_2_hyperplane_exact n hn _ (Or.inr hrk) s).1.2⟩

/-! ### 6. Arbitrary-Base General `n × n` Hybrid Direct-Sum Theorem (`+ n² m`) -/

/-- Hybrid domain attaching `m` `n × n` blocks `(A_i, x_i)` sharing `tr(Φ A_i) = t(u)`
    to ANY public base `U`. -/
structure HybridRank2Dom (n : Nat) (Φ : MatN n) (U : Type) (t : U → Bool) (m : Nat) where
  base : U
  A : Fin m → MatN n
  htr : ∀ i : Fin m, trProdN n Φ (A i) = t base
  x : Fin m → VecN n

def hybridRank2Inputs {n : Nat} {Φ : MatN n} {U : Type} {t : U → Bool} {m : Nat}
    (B : Family U) : Family (HybridRank2Dom n Φ U t m) :=
  fun f =>
    (∃ g, B g ∧ f = fun d => g d.base) ∨
    (∃ (i : Fin m) (r c : Fin n), f = fun d => d.A i r c) ∨
    (∃ (i : Fin m) (j : Fin n), f = fun d => d.x i j)

def hybridRank2Outputs {n : Nat} {Φ : MatN n} {U : Type} {t : U → Bool} {m : Nat}
    (rest : List (Signal U)) : Family (HybridRank2Dom n Φ U t m) :=
  fun f =>
    (∃ g ∈ rest, f = fun d => g d.base) ∨
    (∃ (i : Fin m) (r : Fin n), f = fun d => matVecN n (d.A i) (d.x i) r)

/-- **MAIN THEOREM 2 — General `n × n` Arbitrary-Base Hybrid Direct-Sum Theorem (`+ n² m`):**
    Attaching `m` additional `n × n` blocks sharing ANY rank-1 or rank-2 hyperplane
    functional `tr(Φ A_i) = t(u)` (with surjective `t : U → Bool`, `t ∈ Aff B`) to ANY base
    `(U, B, rest)` adds at least `n² m` unrestricted AND gates! -/
theorem general_rank_le_2_hybrid_lower {n : Nat} (hn : 2 ≤ n) (Φ : MatN n)
    (hrk : EquivDiag1 n Φ ∨ EquivDiag2 n Φ)
    {U : Type} (B : Family U) (rest : List (Signal U))
    (t : U → Bool) (htB : Aff B t) (ht : ∀ b : Bool, ∃ u : U, t u = b) :
    ∀ (m k : Nat),
      Restriction.Program k (hybridRank2Inputs (Φ := Φ) (t := t) (m := m) B)
        (hybridRank2Outputs rest) →
      n * n * m ≤ k ∧ Restriction.Program (k - n * n * m) B (fun f => f ∈ rest) := by
  -- Transport `Φ` to `Ψ ∈ {diag1Mat n, diag2Mat n}` once via `(P, Q)`!
  have hconj_step : ∀ {Ψ : MatN n} (P Q : MatN n), InvertibleN n P → InvertibleN n Q →
      matMulN n Q (matMulN n Φ P) = Ψ →
      ∀ {m k : Nat},
        Restriction.Program k (hybridRank2Inputs (Φ := Φ) (t := t) (m := m) B) (hybridRank2Outputs rest) →
        Restriction.Program k (hybridRank2Inputs (Φ := Ψ) (t := t) (m := m) B) (hybridRank2Outputs rest) := by
    intro Ψ P Q hP hQ hconj m k p
    obtain ⟨Pi, hPiL, _⟩ := hP
    obtain ⟨Qi, _, hQiR⟩ := hQ
    let emb : HybridRank2Dom n Ψ U t m → HybridRank2Dom n Φ U t m := fun d =>
      { base := d.base
        A := fun i => matMulN n P (matMulN n (d.A i) Q)
        htr := fun i => by rw [trProdN_cycle, hconj, d.htr i]
        x := fun i => matVecN n Qi (d.x i) }
    have hp := Restriction.programPull p emb (C := hybridRank2Inputs B) (by
      rintro f (⟨g, hg, rfl⟩ | ⟨i, r, c, rfl⟩ | ⟨i, j, rfl⟩)
      · exact .base _ (Or.inl ⟨g, hg, rfl⟩)
      · change Aff (hybridRank2Inputs B)
          (fun d => dotN n (P r) (fun l => dotN n (d.A i l) (fun j' => Q j' c)))
        exact aff_dotN_const_left (P r) _ (fun l =>
          aff_dotN_const_right _ (fun j' => Q j' c) (fun j' =>
            .base _ (Or.inr (Or.inl ⟨i, l, j', rfl⟩))))
      · change Aff (hybridRank2Inputs B) (fun d => dotN n (Qi j) (d.x i))
        exact aff_dotN_const_left (Qi j) _ (fun j' => .base _ (Or.inr (Or.inr ⟨i, j', rfl⟩))))
    refine Restriction.decode hp ?_
    rintro f (⟨g, hg, rfl⟩ | ⟨i, r, rfl⟩)
    · exact .base _ ⟨fun d => g d.base, Or.inl ⟨g, hg, rfl⟩, rfl⟩
    · have hrec : ∀ d : HybridRank2Dom n Ψ U t m,
          matVecN n (d.A i) (d.x i) r =
          dotN n (Pi r) (fun l => matVecN n ((emb d).A i) ((emb d).x i) l) := by
        intro d
        change matVecN n (d.A i) (d.x i) r = matVecN n Pi (matVecN n ((emb d).A i) ((emb d).x i)) r
        dsimp only [emb]
        rw [← matVecN_assoc, ← matVecN_assoc,
            ← matMulN_assoc n Pi P _, hPiL, matMulN_id_left,
            matMulN_assoc, hQiR, matMulN_id_right]
      have heq : (fun d : HybridRank2Dom n Ψ U t m => matVecN n (d.A i) (d.x i) r) =
          (fun d => dotN n (Pi r) (fun l => Restriction.pull emb (fun e => matVecN n (e.A i) (e.x i) l) d)) :=
        funext hrec
      rw [heq]
      exact aff_dotN_const_left (Pi r) _ (fun l => .base _ ⟨_, Or.inr ⟨i, l, rfl⟩, rfl⟩)
  -- Helper for canonical `diag1Mat n`
  have hdiag1 : ∀ (m k : Nat),
      Restriction.Program k (hybridRank2Inputs (Φ := diag1Mat n) (t := t) (m := m) B)
        (hybridRank2Outputs rest) →
      n * n * m ≤ k ∧ Restriction.Program (k - n * n * m) B (fun f => f ∈ rest) := by
    intro m
    induction m with
    | zero =>
      intro k p
      let emb0 : U → HybridRank2Dom n (diag1Mat n) U t 0 := fun u =>
        { base := u, A := Fin.elim0, htr := fun i => i.elim0, x := Fin.elim0 }
      have hp0 := Restriction.programPull p emb0 (C := B) (by
        rintro f (⟨g, hg, rfl⟩ | ⟨i, _⟩ | ⟨i, _⟩)
        · exact .base g hg
        · exact i.elim0
        · exact i.elim0)
      refine ⟨Nat.zero_le k, Restriction.decode hp0 ?_⟩
      intro f hf; exact .base _ ⟨fun d => f d.base, Or.inl ⟨f, hf, rfl⟩, rfl⟩
    | succ m ih =>
      intro k p
      let emb : Rank1BlockDom n (HybridRank2Dom n (diag1Mat n) U t m) →
          HybridRank2Dom n (diag1Mat n) U t (m + 1) :=
        fun ⟨d, A, x⟩ =>
          { base := d.base
            A := Fin.lastCases (fun i j => if i.val = 0 ∧ j.val = 0 then t d.base else A i j) d.A
            htr := fun i => by
              refine Fin.lastCases ?_ (fun i' => ?_) i
              · simp [trProdN_diag1 (by omega : 1 ≤ n)]
              · simpa using d.htr i'
            x := Fin.lastCases x d.x }
      have ht_aff : Aff (rank1BlockInputs (hybridRank2Inputs (Φ := diag1Mat n) (t := t) (m := m) B))
          (fun q : Rank1BlockDom n (HybridRank2Dom n (diag1Mat n) U t m) => t q.1.base) :=
        affPull (i := fun q : Rank1BlockDom n (HybridRank2Dom n (diag1Mat n) U t m) => q.1.base)
          (fun g hg => .base _ (Or.inl ⟨fun d => g d.base, Or.inl ⟨g, hg, rfl⟩, rfl⟩)) htB
      have hp : Restriction.Program k
          (rank1BlockInputs (hybridRank2Inputs (Φ := diag1Mat n) (t := t) (m := m) B))
          (rank1BlockTargets (by omega : 1 ≤ n) (fun d => t d.base) (hybridRank2Outputs rest)) := by
        have hp1 := Restriction.programPull p emb
          (C := rank1BlockInputs (hybridRank2Inputs B)) (by
            rintro f (⟨g, hg, rfl⟩ | ⟨i, r, c, rfl⟩ | ⟨i, j, rfl⟩)
            · exact .base _ (Or.inl ⟨fun d => g d.base, Or.inl ⟨g, hg, rfl⟩, rfl⟩)
            · refine Fin.lastCases ?_ (fun i' => ?_) i
              · by_cases h00 : r.val = 0 ∧ c.val = 0
                · have heq : Restriction.pull emb (fun d => d.A (Fin.last m) r c) = fun q => t q.1.base := by
                    funext ⟨d, A, x⟩; simp [Restriction.pull, emb, h00]
                  rw [heq]; exact ht_aff
                · exact .base _ (Or.inr (Or.inl ⟨r, c, h00,
                    funext fun ⟨d, A, x⟩ => by simp [Restriction.pull, emb, h00]⟩))
              · exact .base _ (Or.inl ⟨fun d => d.A i' r c, Or.inr (Or.inl ⟨i', r, c, rfl⟩),
                  funext fun ⟨d, A, x⟩ => by simp [Restriction.pull, emb]⟩)
            · refine Fin.lastCases ?_ (fun i' => ?_) i
              · exact .base _ (Or.inr (Or.inr ⟨j, funext fun ⟨d, A, x⟩ => by simp [Restriction.pull, emb]⟩))
              · exact .base _ (Or.inl ⟨fun d => d.x i' j, Or.inr (Or.inr ⟨i', j, rfl⟩),
                  funext fun ⟨d, A, x⟩ => by simp [Restriction.pull, emb]⟩))
        refine Restriction.decode hp1 ?_
        rintro f (⟨_, ⟨g, hg, rfl⟩ | ⟨i, r, rfl⟩, rfl⟩ | ⟨r, rfl⟩)
        · exact .base _ ⟨fun d => g d.base, Or.inl ⟨g, hg, rfl⟩, rfl⟩
        · exact .base _ ⟨_, Or.inr ⟨i.castSucc, r, rfl⟩, funext fun ⟨d, A, x⟩ => by simp [Restriction.pull, emb]⟩
        · exact .base _ ⟨_, Or.inr ⟨Fin.last m, r, rfl⟩, funext fun ⟨d, A, x⟩ => by simp [Restriction.pull, emb, matVecN]⟩
      have ht' : ∀ b : Bool, ∃ d : HybridRank2Dom n (diag1Mat n) U t m, t d.base = b := fun b => by
        obtain ⟨u0, hu0⟩ := ht b
        exact ⟨{ base := u0, A := fun _ i j => if i.val = 0 ∧ j.val = 0 then b else false
                 htr := fun _ => by simp [trProdN_diag1 (by omega : 1 ≤ n), hu0],
                 x := fun _ _ => false }, hu0⟩
      obtain ⟨hle1, pr1⟩ := peel_rank1_block_n (by omega : 1 ≤ n)
        (hybridRank2Inputs (Φ := diag1Mat n) (t := t) (m := m) B)
        (hybridRank2Outputs rest) (fun d => t d.base) ht' hp
      obtain ⟨hle2, pr2⟩ := ih (k - n * n) pr1
      have hmul : n * n * (m + 1) = n * n * m + n * n := Nat.mul_succ _ _
      have hle : n * n * (m + 1) ≤ k := by omega
      have heq : k - n * n * (m + 1) = k - n * n - n * n * m := by omega
      exact ⟨hle, heq ▸ pr2⟩
  -- Helper for canonical `diag2Mat n`
  have hdiag2 : ∀ (m k : Nat),
      Restriction.Program k (hybridRank2Inputs (Φ := diag2Mat n) (t := t) (m := m) B)
        (hybridRank2Outputs rest) →
      n * n * m ≤ k ∧ Restriction.Program (k - n * n * m) B (fun f => f ∈ rest) := by
    intro m
    induction m with
    | zero =>
      intro k p
      let emb0 : U → HybridRank2Dom n (diag2Mat n) U t 0 := fun u =>
        { base := u, A := Fin.elim0, htr := fun i => i.elim0, x := Fin.elim0 }
      have hp0 := Restriction.programPull p emb0 (C := B) (by
        rintro f (⟨g, hg, rfl⟩ | ⟨i, _⟩ | ⟨i, _⟩)
        · exact .base g hg
        · exact i.elim0
        · exact i.elim0)
      refine ⟨Nat.zero_le k, Restriction.decode hp0 ?_⟩
      intro f hf; exact .base _ ⟨fun d => f d.base, Or.inl ⟨f, hf, rfl⟩, rfl⟩
    | succ m ih =>
      intro k p
      let restList : List (Signal (HybridRank2Dom n (diag2Mat n) U t m)) :=
        rest.map (fun g d => g d.base) ++
        (List.finRange m).flatMap (fun i =>
          (List.finRange n).map (fun r d => matVecN n (d.A i) (d.x i) r))
      let emb : Rank2BlockDom n (HybridRank2Dom n (diag2Mat n) U t m) →
          HybridRank2Dom n (diag2Mat n) U t (m + 1) :=
        fun ⟨d, A, x⟩ =>
          { base := d.base
            A := Fin.lastCases (fun i j =>
              if i.val = 1 ∧ j.val = 1 then xor (A ⟨0, by omega⟩ ⟨0, by omega⟩) (t d.base)
              else A i j) d.A
            htr := fun i => by
              refine Fin.lastCases ?_ (fun i' => ?_) i
              · simp only [Fin.lastCases_last, trProdN_diag2 hn]
                have h01 : ¬ (0 = 1 ∧ 0 = 1) := by decide
                simp only [h01, ↓reduceIte, and_self]
                cases A ⟨0, by omega⟩ ⟨0, by omega⟩ <;> cases t d.base <;> rfl
              · simpa using d.htr i'
            x := Fin.lastCases x d.x }
      have ht_aff : Aff (rank2BlockInputs (hybridRank2Inputs (Φ := diag2Mat n) (t := t) (m := m) B))
          (fun q : Rank2BlockDom n (HybridRank2Dom n (diag2Mat n) U t m) => t q.1.base) :=
        affPull (i := fun q : Rank2BlockDom n (HybridRank2Dom n (diag2Mat n) U t m) => q.1.base)
          (fun g hg => .base _ (Or.inl ⟨fun d => g d.base, Or.inl ⟨g, hg, rfl⟩, rfl⟩)) htB
      have hp : Restriction.Program k
          (rank2BlockInputs (hybridRank2Inputs (Φ := diag2Mat n) (t := t) (m := m) B))
          (rank2BlockTargets hn (fun d => t d.base) (fun f => f ∈ restList)) := by
        have hp1 := Restriction.programPull p emb
          (C := rank2BlockInputs (hybridRank2Inputs B)) (by
            rintro f (⟨g, hg, rfl⟩ | ⟨i, r, c, rfl⟩ | ⟨i, j, rfl⟩)
            · exact .base _ (Or.inl ⟨fun d => g d.base, Or.inl ⟨g, hg, rfl⟩, rfl⟩)
            · refine Fin.lastCases ?_ (fun i' => ?_) i
              · by_cases h11 : r.val = 1 ∧ c.val = 1
                · have h00not : ¬ ((⟨0, by omega⟩ : Fin n).val = 1 ∧ (⟨0, by omega⟩ : Fin n).val = 1) := by simp
                  have ha00 : Aff (rank2BlockInputs (hybridRank2Inputs B))
                      (fun q : Rank2BlockDom n (HybridRank2Dom n (diag2Mat n) U t m) =>
                        q.2.1 ⟨0, by omega⟩ ⟨0, by omega⟩) :=
                    .base _ (Or.inr (Or.inl ⟨⟨0, by omega⟩, ⟨0, by omega⟩, h00not, rfl⟩))
                  have heq : Restriction.pull emb (fun d => d.A (Fin.last m) r c) =
                      fun q => xor (q.2.1 ⟨0, by omega⟩ ⟨0, by omega⟩) (t q.1.base) := by
                    funext ⟨d, A, x⟩; simp [Restriction.pull, emb, h11]
                  rw [heq]; exact .add ha00 ht_aff
                · exact .base _ (Or.inr (Or.inl ⟨r, c, h11,
                    funext fun ⟨d, A, x⟩ => by simp [Restriction.pull, emb, h11]⟩))
              · exact .base _ (Or.inl ⟨fun d => d.A i' r c, Or.inr (Or.inl ⟨i', r, c, rfl⟩),
                  funext fun ⟨d, A, x⟩ => by simp [Restriction.pull, emb]⟩)
            · refine Fin.lastCases ?_ (fun i' => ?_) i
              · exact .base _ (Or.inr (Or.inr ⟨j, funext fun ⟨d, A, x⟩ => by simp [Restriction.pull, emb]⟩))
              · exact .base _ (Or.inl ⟨fun d => d.x i' j, Or.inr (Or.inr ⟨i', j, rfl⟩),
                  funext fun ⟨d, A, x⟩ => by simp [Restriction.pull, emb]⟩))
        refine Restriction.decode hp1 ?_
        rintro f (⟨g, hg, rfl⟩ | ⟨r, rfl⟩)
        · rcases List.mem_append.mp hg with hbase | hblk
          · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hbase
            exact .base _ ⟨fun d => g0 d.base, Or.inl ⟨g0, hg0, rfl⟩, rfl⟩
          · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hblk
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hi
            exact .base _ ⟨_, Or.inr ⟨i.castSucc, r, rfl⟩, funext fun ⟨d, A, x⟩ => by simp [Restriction.pull, emb]⟩
        · exact .base _ ⟨_, Or.inr ⟨Fin.last m, r, rfl⟩, funext fun ⟨d, A, x⟩ => by simp [Restriction.pull, emb, matVecN]⟩
      have ht' : ∀ b : Bool, ∃ d : HybridRank2Dom n (diag2Mat n) U t m, t d.base = b := fun b => by
        obtain ⟨u0, hu0⟩ := ht b
        exact ⟨{ base := u0, A := fun _ i j => if i.val = 0 ∧ j.val = 0 then b else false
                 htr := fun _ => by simp [trProdN_diag2 hn, hu0],
                 x := fun _ _ => false }, hu0⟩
      obtain ⟨hle1, pr1⟩ := peel_rank2_block_n hn
        (hybridRank2Inputs (Φ := diag2Mat n) (t := t) (m := m) B)
        restList (fun d => t d.base) ht' hp
      have pr1' : Restriction.Program (k - n * n)
          (hybridRank2Inputs (Φ := diag2Mat n) (t := t) (m := m) B) (hybridRank2Outputs rest) := by
        refine Restriction.decode pr1 ?_
        rintro f (⟨g, hg, rfl⟩ | ⟨i, r, rfl⟩)
        · exact .base _ (List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩))
        · exact .base _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
            List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩⟩))
      obtain ⟨hle2, pr2⟩ := ih (k - n * n) pr1'
      have hmul : n * n * (m + 1) = n * n * m + n * n := Nat.mul_succ _ _
      have hle : n * n * (m + 1) ≤ k := by omega
      have heq : k - n * n * (m + 1) = k - n * n - n * n * m := by omega
      exact ⟨hle, heq ▸ pr2⟩
  intro m k p
  rcases hrk with ⟨P, Q, hP, hQ, hconj⟩ | ⟨P, Q, hP, hQ, hconj⟩
  · exact hdiag1 m k (hconj_step P Q hP hQ hconj p)
  · exact hdiag2 m k (hconj_step P Q hP hQ hconj p)

/-! ### 7. All-`n` Embedded `2 × 2` 67/67 Subspace Lift (`n ≥ 2`) -/

/-- Extract the top-left `2 × 2` submatrix of an `n × n` matrix (`2 ≤ n`). -/
def topLeft2x2 {n : Nat} (hn : 2 ≤ n) (A : MatN n) : Matrix.M :=
  ⟨A ⟨0, by omega⟩ ⟨0, by omega⟩, A ⟨0, by omega⟩ ⟨1, by omega⟩,
   A ⟨1, by omega⟩ ⟨0, by omega⟩, A ⟨1, by omega⟩ ⟨1, by omega⟩⟩

/-- Domain for `s` `n × n` matrix-vector products `(A_0 x_0, …, A_{s-1} x_{s-1})` whose
    top-left `2 × 2` pairwise differences lie in a linear subspace `L ≤ M₂(𝔽₂)`, with all
    other `n² - 4` entries per block unconstrained. -/
structure Embedded2x2BatchDom (n : Nat) (hn : 2 ≤ n) (L : Matrix.M → Prop) (s : Nat) where
  A : Fin s → MatN n
  pairDiff : ∀ i j : Fin s, L (SharedRowColBatchLower.addM (topLeft2x2 hn (A i)) (topLeft2x2 hn (A j)))
  x : Fin s → VecN n

def embedded2x2Inputs {n : Nat} (hn : 2 ≤ n) (L : Matrix.M → Prop) (s : Nat) :
    Family (Embedded2x2BatchDom n hn L s) :=
  fun f =>
    (∃ (i : Fin s) (r c : Fin n), f = fun d => d.A i r c) ∨
    (∃ (i : Fin s) (j : Fin n), f = fun d => d.x i j)

def embedded2x2Outputs {n : Nat} (hn : 2 ≤ n) (L : Matrix.M → Prop) (s : Nat) :
    Family (Embedded2x2BatchDom n hn L s) :=
  fun f => ∃ (i : Fin s) (r : Fin n), f = fun d => matVecN n (d.A i) (d.x i) r

/-- Peeling all `s` outer frames from `Embedded2x2BatchDom n hn L s` saves `s * (n² - 4)` gates,
    reducing directly to the `2 × 2` batch `VecBatchDom L s`! -/
theorem peel_embedded_2x2_outer_frames (n : Nat) (hn : 2 ≤ n) (L : Matrix.M → Prop)
    (hL0 : L ⟨false, false, false, false⟩) (s : Nat) :
    ∀ {k : Nat},
      Restriction.Program k (embedded2x2Inputs hn L s) (embedded2x2Outputs hn L s) →
      s * (n * n - 4) ≤ k ∧
        Restriction.Program (k - s * (n * n - 4)) (vecBatchInputs L s) (vecBatchOutputs L s) := by
  obtain ⟨d, hd⟩ : ∃ d, n = 2 + d := ⟨n - 2, by omega⟩
  subst hd
  -- Peeling one block at a time via `peel_to_subblock 2 d`!
  -- Generalize over `m` blocks still having size `(2+d)×(2+d)` while `s - m` blocks are already `2×2`!
  have hgen : ∀ (m : Nat) (hm : m ≤ s) {k : Nat},
      Restriction.Program k
        (fun f : Signal (VecBatchDom L s × (Fin m → MatN (2 + d) × VecN d)) =>
          (∃ g, vecBatchInputs L s g ∧ f = fun q => g q.1) ∨
          (∃ (t : Fin m) (r c : Fin (2 + d)), ¬ (r.val < 2 ∧ c.val < 2) ∧ f = fun q => (q.2 t).1 r c) ∨
          (∃ (t : Fin m) (j : Fin d), f = fun q => (q.2 t).2 j))
        (fun f =>
          (∃ (i : Fin s) (_ : m ≤ i.val),
            f = (fun q => xor ((q.1.A i).a && q.1.x0 i) ((q.1.A i).b && q.1.x1 i)) ∨
            f = (fun q => xor ((q.1.A i).c && q.1.x0 i) ((q.1.A i).d && q.1.x1 i))) ∨
          (∃ (t : Fin m) (r : Fin (2 + d)),
            f = fun q =>
              dotN (2 + d)
                (overlayTopLeft 2 d
                  (fun r0 c0 => match r0.val, c0.val with
                    | 0, 0 => (q.1.A ⟨t.val, by omega⟩).a
                    | 0, _ => (q.1.A ⟨t.val, by omega⟩).b
                    | _, 0 => (q.1.A ⟨t.val, by omega⟩).c
                    | _, _ => (q.1.A ⟨t.val, by omega⟩).d)
                  (q.2 t).1 r)
                (concatVec 2 d
                  (fun j0 => match j0.val with
                    | 0 => q.1.x0 ⟨t.val, by omega⟩
                    | _ => q.1.x1 ⟨t.val, by omega⟩)
                  (q.2 t).2))) →
      m * ((2 + d) * (2 + d) - 4) ≤ k ∧
        Restriction.Program (k - m * ((2 + d) * (2 + d) - 4)) (vecBatchInputs L s) (vecBatchOutputs L s) := by
    intro m
    induction m with
    | zero =>
      intro _ k p
      let emb0 : VecBatchDom L s → VecBatchDom L s × (Fin 0 → MatN (2 + d) × VecN d) :=
        fun z => (z, Fin.elim0)
      have hp0 := Restriction.programPull p emb0 (C := vecBatchInputs L s) (by
        rintro f (⟨g, hg, rfl⟩ | ⟨t, _⟩ | ⟨t, _⟩)
        · exact .base g hg
        · exact t.elim0
        · exact t.elim0)
      rw [Nat.zero_mul, Nat.sub_zero]
      refine ⟨Nat.zero_le k, ?_⟩
      refine Restriction.decode hp0 ?_
      rintro f ⟨i, rfl | rfl⟩
      · exact .base _ ⟨_, Or.inl ⟨i, Nat.zero_le _, Or.inl rfl⟩, rfl⟩
      · exact .base _ ⟨_, Or.inl ⟨i, Nat.zero_le _, Or.inr rfl⟩, rfl⟩
    | succ m ih =>
      intro hm k p
      let U_m := VecBatchDom L s × (Fin m → MatN (2 + d) × VecN d)
      let B_m : Family U_m := fun f =>
        (∃ g, vecBatchInputs L s g ∧ f = fun q => g q.1) ∨
        (∃ (t : Fin m) (r c : Fin (2 + d)), ¬ (r.val < 2 ∧ c.val < 2) ∧ f = fun q => (q.2 t).1 r c) ∨
        (∃ (t : Fin m) (j : Fin d), f = fun q => (q.2 t).2 j)
      let innerA_m : U_m → MatN 2 := fun q r0 c0 =>
        match r0.val, c0.val with
        | 0, 0 => (q.1.A ⟨m, by omega⟩).a
        | 0, _ => (q.1.A ⟨m, by omega⟩).b
        | _, 0 => (q.1.A ⟨m, by omega⟩).c
        | _, _ => (q.1.A ⟨m, by omega⟩).d
      let innerX_m : U_m → VecN 2 := fun q j0 =>
        match j0.val with
        | 0 => q.1.x0 ⟨m, by omega⟩
        | _ => q.1.x1 ⟨m, by omega⟩
      let rest_m : Family U_m := fun f =>
        (∃ (i : Fin s) (_ : m + 1 ≤ i.val),
          f = (fun q => xor ((q.1.A i).a && q.1.x0 i) ((q.1.A i).b && q.1.x1 i)) ∨
          f = (fun q => xor ((q.1.A i).c && q.1.x0 i) ((q.1.A i).d && q.1.x1 i))) ∨
        (∃ (t : Fin m) (r : Fin (2 + d)),
          f = fun q =>
            dotN (2 + d)
              (overlayTopLeft 2 d
                (fun r0 c0 => match r0.val, c0.val with
                  | 0, 0 => (q.1.A ⟨t.val, by omega⟩).a
                  | 0, _ => (q.1.A ⟨t.val, by omega⟩).b
                  | _, 0 => (q.1.A ⟨t.val, by omega⟩).c
                  | _, _ => (q.1.A ⟨t.val, by omega⟩).d)
                (q.2 t).1 r)
              (concatVec 2 d
                (fun j0 => match j0.val with
                  | 0 => q.1.x0 ⟨t.val, by omega⟩
                  | _ => q.1.x1 ⟨t.val, by omega⟩)
                (q.2 t).2))
      let emb : SubblockExtDom 2 d U_m → VecBatchDom L s × (Fin (m + 1) → MatN (2 + d) × VecN d) :=
        fun ⟨⟨z, prev⟩, Alast, xlast⟩ => (z, Fin.lastCases (Alast, xlast) prev)
      have hp1 : Restriction.Program k (subblockExtInputs (r := 2) (d := d) B_m)
          (subblockExtTargets innerA_m innerX_m rest_m) := by
        have hp' := Restriction.programPull p emb (C := subblockExtInputs (r := 2) (d := d) B_m) (by
          rintro f (⟨g, hg, rfl⟩ | ⟨t, r, c, hnot, rfl⟩ | ⟨t, j, rfl⟩)
          · exact .base _ (Or.inl ⟨fun q => g q.1, Or.inl ⟨g, hg, rfl⟩, rfl⟩)
          · refine Fin.lastCases ?_ (fun t' => ?_) t
            · exact .base _ (Or.inr (Or.inl ⟨r, c, hnot, funext fun ⟨⟨z, prev⟩, Alast, xlast⟩ => by
                simp [Restriction.pull, emb]⟩))
            · exact .base _ (Or.inl ⟨fun q => (q.2 t').1 r c, Or.inr (Or.inl ⟨t', r, c, hnot, rfl⟩),
                funext fun ⟨⟨z, prev⟩, Alast, xlast⟩ => by simp [Restriction.pull, emb]⟩)
          · refine Fin.lastCases ?_ (fun t' => ?_) t
            · exact .base _ (Or.inr (Or.inr ⟨j, funext fun ⟨⟨z, prev⟩, Alast, xlast⟩ => by
                simp [Restriction.pull, emb]⟩))
            · exact .base _ (Or.inl ⟨fun q => (q.2 t').2 j, Or.inr (Or.inr ⟨t', j, rfl⟩),
                funext fun ⟨⟨z, prev⟩, Alast, xlast⟩ => by simp [Restriction.pull, emb]⟩))
        refine Restriction.decode hp' ?_
        rintro f (⟨_, ⟨i, hi, rfl | rfl⟩ | ⟨t, r, rfl⟩, rfl⟩ | ⟨r, rfl⟩)
        · exact .base _ ⟨_, Or.inl ⟨i, hi, Or.inl rfl⟩, rfl⟩
        · exact .base _ ⟨_, Or.inl ⟨i, hi, Or.inr rfl⟩, rfl⟩
        · exact .base _ ⟨_, Or.inr ⟨t.castSucc, r, rfl⟩, funext fun ⟨⟨z, prev⟩, Alast, xlast⟩ => by
            simp [Restriction.pull, emb]⟩
        · exact .base _ ⟨_, Or.inr ⟨Fin.last m, r, rfl⟩, funext fun ⟨⟨z, prev⟩, Alast, xlast⟩ => by
            simp [Restriction.pull, emb, innerA_m, innerX_m]⟩
      have hxSurj_m : ∀ v : VecN 2, ∃ q : U_m, innerX_m q = v := fun v => by
        refine ⟨({ A := fun _ => ⟨false, false, false, false⟩
                   pairDiff := fun _ _ => by simpa [SharedRowColBatchLower.addM] using hL0
                   x0 := fun _ => v ⟨0, by omega⟩
                   x1 := fun _ => v ⟨1, by omega⟩ },
                 fun _ => (fun _ _ => false, fun _ => false)), funext fun j => ?_⟩
        have hj : j.val = 0 ∨ j.val = 1 := by omega
        rcases hj with h0 | h1
        · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext h0; rw [hj_eq]; rfl
        · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext h1; rw [hj_eq]; rfl
      obtain ⟨hle1, pr1⟩ := peel_to_subblock 2 d B_m rest_m innerA_m innerX_m hxSurj_m hp1
      have hfin2 : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
      have pr1' : Restriction.Program (k - ((2 + d) * (2 + d) - 2 * 2)) B_m
          (fun f =>
            (∃ (i : Fin s) (_ : m ≤ i.val),
              f = (fun q => xor ((q.1.A i).a && q.1.x0 i) ((q.1.A i).b && q.1.x1 i)) ∨
              f = (fun q => xor ((q.1.A i).c && q.1.x0 i) ((q.1.A i).d && q.1.x1 i))) ∨
            (∃ (t : Fin m) (r : Fin (2 + d)),
              f = fun q =>
                dotN (2 + d)
                  (overlayTopLeft 2 d
                    (fun r0 c0 => match r0.val, c0.val with
                      | 0, 0 => (q.1.A ⟨t.val, by omega⟩).a
                      | 0, _ => (q.1.A ⟨t.val, by omega⟩).b
                      | _, 0 => (q.1.A ⟨t.val, by omega⟩).c
                      | _, _ => (q.1.A ⟨t.val, by omega⟩).d)
                    (q.2 t).1 r)
                  (concatVec 2 d
                    (fun j0 => match j0.val with
                      | 0 => q.1.x0 ⟨t.val, by omega⟩
                      | _ => q.1.x1 ⟨t.val, by omega⟩)
                    (q.2 t).2))) := by
        refine Restriction.decode pr1 ?_
        rintro f (⟨i, hi, hrow⟩ | ⟨t, r, rfl⟩)
        · by_cases him : i.val = m
          · have hieq : i = ⟨m, by omega⟩ := Fin.ext him
            rw [hieq] at hrow
            rcases hrow with rfl | rfl
            · refine .base _ (Or.inr ⟨⟨0, by omega⟩, funext fun q => ?_⟩)
              simp [dotN, hfin2, innerA_m, innerX_m]
            · refine .base _ (Or.inr ⟨⟨1, by omega⟩, funext fun q => ?_⟩)
              simp [dotN, hfin2, innerA_m, innerX_m]
          · exact .base _ (Or.inl (Or.inl ⟨i, by omega, hrow⟩))
        · exact .base _ (Or.inl (Or.inr ⟨t, r, rfl⟩))
      obtain ⟨hle2, pr2⟩ := ih (by omega) pr1'
      have hmul : (m + 1) * ((2 + d) * (2 + d) - 4) =
          m * ((2 + d) * (2 + d) - 4) + ((2 + d) * (2 + d) - 4) := Nat.succ_mul _ _
      have hle : (m + 1) * ((2 + d) * (2 + d) - 4) ≤ k := by omega
      have heq : k - (m + 1) * ((2 + d) * (2 + d) - 4) =
          k - ((2 + d) * (2 + d) - 2 * 2) - m * ((2 + d) * (2 + d) - 4) := by omega
      exact ⟨hle, heq ▸ pr2⟩
  intro k p
  let embTop : VecBatchDom L s × (Fin s → MatN (2 + d) × VecN d) →
      Embedded2x2BatchDom (2 + d) hn L s := fun ⟨z, ext⟩ =>
    { A := fun i => overlayTopLeft 2 d
        (fun r0 c0 => match r0.val, c0.val with
          | 0, 0 => (z.A i).a | 0, _ => (z.A i).b | _, 0 => (z.A i).c | _, _ => (z.A i).d)
        (ext i).1
      pairDiff := fun i j => by
        have htl : ∀ t : Fin s, topLeft2x2 hn (overlayTopLeft 2 d
            (fun r0 c0 => match r0.val, c0.val with
              | 0, 0 => (z.A t).a | 0, _ => (z.A t).b | _, 0 => (z.A t).c | _, _ => (z.A t).d)
            (ext t).1) = z.A t := fun t => by
          cases hA : z.A t with
          | mk a b c d => simp [topLeft2x2, overlayTopLeft]
        rw [htl i, htl j]; exact z.pairDiff i j
      x := fun i => concatVec 2 d (fun j0 => match j0.val with | 0 => z.x0 i | _ => z.x1 i) (ext i).2 }
  have hp_init := Restriction.programPull p embTop
    (C := fun f : Signal (VecBatchDom L s × (Fin s → MatN (2 + d) × VecN d)) =>
      (∃ g, vecBatchInputs L s g ∧ f = fun q => g q.1) ∨
      (∃ (t : Fin s) (r c : Fin (2 + d)), ¬ (r.val < 2 ∧ c.val < 2) ∧ f = fun q => (q.2 t).1 r c) ∨
      (∃ (t : Fin s) (j : Fin d), f = fun q => (q.2 t).2 j)) (by
      rintro f (⟨i, r, c, rfl⟩ | ⟨i, j, rfl⟩)
      · by_cases hlt : r.val < 2 ∧ c.val < 2
        · have hr : r.val = 0 ∨ r.val = 1 := by omega
          have hc : c.val = 0 ∨ c.val = 1 := by omega
          rcases hr with hr0 | hr1 <;> rcases hc with hc0 | hc1
          · exact .base _ (Or.inl ⟨fun z => (z.A i).a, Or.inl ⟨i, Or.inl rfl⟩,
              funext fun ⟨z, ext⟩ => by simp [Restriction.pull, embTop, overlayTopLeft, hr0, hc0]⟩)
          · exact .base _ (Or.inl ⟨fun z => (z.A i).b, Or.inl ⟨i, Or.inr (Or.inl rfl)⟩,
              funext fun ⟨z, ext⟩ => by simp [Restriction.pull, embTop, overlayTopLeft, hr0, hc1]⟩)
          · exact .base _ (Or.inl ⟨fun z => (z.A i).c, Or.inl ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩,
              funext fun ⟨z, ext⟩ => by simp [Restriction.pull, embTop, overlayTopLeft, hr1, hc0]⟩)
          · exact .base _ (Or.inl ⟨fun z => (z.A i).d, Or.inl ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩,
              funext fun ⟨z, ext⟩ => by simp [Restriction.pull, embTop, overlayTopLeft, hr1, hc1]⟩)
        · exact .base _ (Or.inr (Or.inl ⟨i, r, c, hlt,
            funext fun ⟨z, ext⟩ => by simp [Restriction.pull, embTop, overlayTopLeft, hlt]⟩))
      · by_cases hj : j.val < 2
        · have hj2 : j.val = 0 ∨ j.val = 1 := by omega
          rcases hj2 with hj0 | hj1
          · exact .base _ (Or.inl ⟨fun z => z.x0 i, Or.inr ⟨i, Or.inl rfl⟩,
              funext fun ⟨z, ext⟩ => by simp [Restriction.pull, embTop, concatVec, hj0]⟩)
          · exact .base _ (Or.inl ⟨fun z => z.x1 i, Or.inr ⟨i, Or.inr rfl⟩,
              funext fun ⟨z, ext⟩ => by simp [Restriction.pull, embTop, concatVec, hj1]⟩)
        · exact .base _ (Or.inr (Or.inr ⟨i, ⟨j.val - 2, by omega⟩,
            funext fun ⟨z, ext⟩ => by simp [Restriction.pull, embTop, concatVec, hj]⟩)))
  apply hgen s (Nat.le_refl s)
  refine Restriction.decode hp_init ?_
  rintro f (⟨i, hi, _⟩ | ⟨t, r, rfl⟩)
  · exact absurd hi (Nat.not_le.mpr i.isLt)
  · exact .base _ ⟨_, ⟨t, r, rfl⟩, rfl⟩

/-- Upper-bound lifting for `Embedded2x2BatchDom n hn L s`: any `k0`-gate circuit for the
    `2 × 2` batch `VecBatchDom L s` lifts to a `k0 + s * (n² - 4)`-gate circuit for the
    `n × n` embedded batch! -/
theorem embedded_2x2_upper_lift (n : Nat) (hn : 2 ≤ n) (L : Matrix.M → Prop) (s k0 : Nat)
    (p0 : Restriction.Program k0 (vecBatchInputs L s) (vecBatchOutputs L s)) :
    Restriction.Program (k0 + s * (n * n - 4))
      (embedded2x2Inputs hn L s) (embedded2x2Outputs hn L s) := by
  let D := Embedded2x2BatchDom n hn L s
  let B := embedded2x2Inputs hn L s
  let proj : D → VecBatchDom L s := fun d =>
    { A := fun i => topLeft2x2 hn (d.A i)
      pairDiff := d.pairDiff
      x0 := fun i => d.x i ⟨0, by omega⟩
      x1 := fun i => d.x i ⟨1, by omega⟩ }
  -- Pull `p0` back to `D`, obtaining all `2 × 2` top-left products in `k0` gates.
  have hp0 : Restriction.Program k0 B
      (fun f => B f ∨ ∃ (i : Fin s),
        f = (fun d => xor (d.A i ⟨0, by omega⟩ ⟨0, by omega⟩ && d.x i ⟨0, by omega⟩)
                          (d.A i ⟨0, by omega⟩ ⟨1, by omega⟩ && d.x i ⟨1, by omega⟩)) ∨
        f = (fun d => xor (d.A i ⟨1, by omega⟩ ⟨0, by omega⟩ && d.x i ⟨0, by omega⟩)
                          (d.A i ⟨1, by omega⟩ ⟨1, by omega⟩ && d.x i ⟨1, by omega⟩))) := by
    have hpull := Restriction.programPull p0 proj (C := B) (by
      rintro f (⟨i, hA⟩ | ⟨i, rfl | rfl⟩)
      · rcases hA with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inl ⟨i, ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩)
        · exact .base _ (Or.inl ⟨i, ⟨0, by omega⟩, ⟨1, by omega⟩, rfl⟩)
        · exact .base _ (Or.inl ⟨i, ⟨1, by omega⟩, ⟨0, by omega⟩, rfl⟩)
        · exact .base _ (Or.inl ⟨i, ⟨1, by omega⟩, ⟨1, by omega⟩, rfl⟩)
      · exact .base _ (Or.inr ⟨i, ⟨0, by omega⟩, rfl⟩)
      · exact .base _ (Or.inr ⟨i, ⟨1, by omega⟩, rfl⟩))
    -- Use `program_to_validGates`? No, even simpler: preserve `B` via `program_comp`!
    -- Wait: `hpull` doesn't output `B`; add `B` to the target using `program_to_validGates`!
    obtain ⟨gs, hlen, hvg, hdec⟩ := program_to_validGates hpull
    have hrec : ∀ (l : List (Signal D)), ValidGates B l →
        Restriction.Program l.length B (Wires B l) := by
      intro l hl
      induction hl with
      | nil => exact .done (fun f hf => .base f hf)
      | cons hgs hu hv ih =>
        have hp := program_append_gate ih hu hv
        refine Restriction.decode (by simpa [List.length_cons] using hp) ?_
        intro f hf
        exact .base f (by simpa [Wires, addWire] using hf)
    have hpg := hlen ▸ hrec gs hvg
    refine Restriction.decode hpg ?_
    rintro f (hf | ⟨i, rfl | rfl⟩)
    · have hmem : ∀ (l : List (Signal D)), B f → Wires B l f := by
        intro l hf'
        induction l with
        | nil => exact hf'
        | cons _ _ ihl => exact Or.inl ihl
      exact .base f (hmem gs hf)
    · exact hdec _ ⟨_, ⟨i, Or.inl rfl⟩, rfl⟩
    · exact hdec _ ⟨_, ⟨i, Or.inr rfl⟩, rfl⟩
  -- For a list of outer pairs `(r, c)` with `¬(r < 2 ∧ c < 2)` on block `i`, append 1 gate per pair!
  let outerPairs : List (Fin n × Fin n) :=
    ((List.finRange n).flatMap (fun r => (List.finRange n).map (fun c => (r, c)))).filter
      (fun rc => !(decide (rc.1.val < 2 && rc.2.val < 2)))
  have houter_len : outerPairs.length = n * n - 4 := by
    let allPairs : List (Fin n × Fin n) :=
      (List.finRange n).flatMap (fun r => (List.finRange n).map (fun c => (r, c)))
    let innerPairs : List (Fin n × Fin n) :=
      allPairs.filter (fun rc => decide (rc.1.val < 2 && rc.2.val < 2))
    have hall_len : allPairs.length = n * n := by
      have hflat : ∀ (L : List (Fin n)),
          (L.flatMap (fun r => (List.finRange n).map (fun c => (r, c)))).length = L.length * n := by
        intro L; induction L with
        | nil => simp
        | cons x xs ih => simp [List.length_append, List.length_finRange, ih, Nat.succ_mul]; omega
      rw [hflat, List.length_finRange]
    have hpart : ∀ {α : Type} (p : α → Bool) (L : List α),
        (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
      intro α p L; induction L with
      | nil => rfl
      | cons x xs ih => cases hpx : p x <;> simp [hpx] <;> omega
    have hinner_eq : innerPairs =
        [(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨1, by omega⟩),
         (⟨1, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨1, by omega⟩)] := by
      have hfin_split : ∃ rest : List (Fin n),
          List.finRange n = ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: rest ∧ ∀ x ∈ rest, 2 ≤ x.val := by
        obtain ⟨d, hd⟩ : ∃ d, n = 2 + d := ⟨n - 2, by omega⟩
        subst hd
        refine ⟨(List.finRange d).map (fun j => ⟨2 + j.val, by omega⟩), ?_, ?_⟩
        · apply List.ext_getElem
          · simp [List.length_finRange]; omega
          · intro idx h1 h2
            simp only [List.length_finRange] at h1
            match idx with
            | 0 => simp [List.getElem_finRange]
            | 1 => simp [List.getElem_finRange]
            | k + 2 => simp [List.getElem_finRange]; omega
        · intro x hx
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
          dsimp; omega
      obtain ⟨rest, hrest, hge2⟩ := hfin_split
      have hfilt_rest : ∀ (r : Fin n),
          (rest.map (fun c => (r, c))).filter (fun rc => decide (rc.1.val < 2 && rc.2.val < 2)) = [] := by
        intro r
        exact List.filter_eq_nil_iff.mpr (fun x hx => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
          have := hge2 c hc; simp; omega)
      have hfilt_ge2 : ∀ (r : Fin n), 2 ≤ r.val →
          ((List.finRange n).map (fun c => (r, c))).filter (fun rc => decide (rc.1.val < 2 && rc.2.val < 2)) = [] := by
        intro r hr
        exact List.filter_eq_nil_iff.mpr (fun x hx => by
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
          simp; omega)
      have hfilt_row : ∀ (r : Fin n), r.val < 2 →
          ((List.finRange n).map (fun c => (r, c))).filter (fun rc => decide (rc.1.val < 2 && rc.2.val < 2)) =
          [(r, ⟨0, by omega⟩), (r, ⟨1, by omega⟩)] := by
        intro r hr
        rw [hrest, List.map_cons, List.map_cons, List.filter_cons, List.filter_cons, hfilt_rest r]
        simp [hr]
      have hflat_ge2 : ∀ (L : List (Fin n)), (∀ x ∈ L, 2 ≤ x.val) →
          (L.flatMap (fun r => (List.finRange n).map (fun c => (r, c)))).filter
            (fun rc => decide (rc.1.val < 2 && rc.2.val < 2)) = [] := by
        intro L hL
        induction L with
        | nil => rfl
        | cons x xs ih =>
          rw [List.flatMap_cons, List.filter_append, hfilt_ge2 x (hL x (.head _)), List.nil_append]
          exact ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
      have hall_split : allPairs =
          ((List.finRange n).map (fun c => ((⟨0, by omega⟩ : Fin n), c))) ++
          (((List.finRange n).map (fun c => ((⟨1, by omega⟩ : Fin n), c))) ++
           rest.flatMap (fun r => (List.finRange n).map (fun c => (r, c)))) := by
        change (List.finRange n).flatMap (fun r => (List.finRange n).map (fun c => (r, c))) = _
        rw [hrest, List.flatMap_cons, List.flatMap_cons]
      change allPairs.filter (fun rc => decide (rc.1.val < 2 && rc.2.val < 2)) = _
      rw [hall_split, List.filter_append, List.filter_append,
          hfilt_row ⟨0, by omega⟩ (by simp), hfilt_row ⟨1, by omega⟩ (by simp), hflat_ge2 rest hge2]
      rfl
    have hsum := hpart (fun rc : Fin n × Fin n => decide (rc.1.val < 2 && rc.2.val < 2)) allPairs
    change innerPairs.length + outerPairs.length = allPairs.length at hsum
    rw [hall_len, hinner_eq] at hsum
    simp only [List.length_cons, List.length_nil] at hsum
    omega
  -- Append `s * outerPairs.length` gates for all outer `(i, r, c)` products!
  let C0 : Family D := fun f => B f ∨ ∃ (i : Fin s),
    f = (fun d => xor (d.A i ⟨0, by omega⟩ ⟨0, by omega⟩ && d.x i ⟨0, by omega⟩)
                      (d.A i ⟨0, by omega⟩ ⟨1, by omega⟩ && d.x i ⟨1, by omega⟩)) ∨
    f = (fun d => xor (d.A i ⟨1, by omega⟩ ⟨0, by omega⟩ && d.x i ⟨0, by omega⟩)
                      (d.A i ⟨1, by omega⟩ ⟨1, by omega⟩ && d.x i ⟨1, by omega⟩))
  have haddPairs : ∀ (C : Family D) (i : Fin s) (ps : List (Fin n × Fin n)),
      (∀ f, B f → Aff C f) →
      ∃ C' : Family D, Restriction.Program ps.length C C' ∧
        (∀ f, C f → Aff C' f) ∧
        (∀ rc ∈ ps, Aff C' (fun d => d.A i rc.1 rc.2 && d.x i rc.2)) := by
    intro C i ps hBC
    induction ps with
    | nil => exact ⟨C, .done (fun f hf => .base f hf), fun f hf => .base f hf, fun _ h => by cases h⟩
    | cons rc rcs ih =>
      obtain ⟨C1, p1, hCC1, hrcs⟩ := ih
      have hA : Aff C1 (fun d : D => d.A i rc.1 rc.2) :=
        affPull (i := id) hCC1 (hBC _ (Or.inl ⟨i, rc.1, rc.2, rfl⟩))
      have hx : Aff C1 (fun d : D => d.x i rc.2) :=
        affPull (i := id) hCC1 (hBC _ (Or.inr ⟨i, rc.2, rfl⟩))
      refine ⟨addWire C1 (mul (fun d => d.A i rc.1 rc.2) (fun d => d.x i rc.2)),
        program_append_gate p1 hA hx, fun f hf => weaken (hCC1 f hf), ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact .base _ (Or.inr rfl)
      · exact weaken (hrcs p htl)
  have haddBlocks : ∀ (bs : List (Fin s)),
      ∃ C' : Family D, Restriction.Program (bs.length * outerPairs.length) C0 C' ∧
        (∀ f, C0 f → Aff C' f) ∧
        (∀ i ∈ bs, ∀ rc ∈ outerPairs, Aff C' (fun d => d.A i rc.1 rc.2 && d.x i rc.2)) := by
    intro bs
    induction bs with
    | nil =>
      rw [List.length_nil, Nat.zero_mul]
      exact ⟨C0, .done (fun f hf => .base f hf), fun f hf => .base f hf, fun _ h => by cases h⟩
    | cons i is ih =>
      obtain ⟨C1, p1, hC01, hprev⟩ := ih
      obtain ⟨C2, p2, hC12, hcur⟩ := haddPairs C1 i outerPairs (fun f hf => hC01 f (Or.inl hf))
      have hlen : is.length * outerPairs.length + outerPairs.length =
          (i :: is).length * outerPairs.length := by simp [List.length_cons, Nat.succ_mul]
      refine ⟨C2, hlen ▸ program_comp p1 p2, fun f hf => affPull (i := id) hC12 (hC01 f hf), ?_⟩
      intro j hj rc hrc
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hcur rc hrc
      · exact affPull (i := id) hC12 (hprev j htl rc hrc)
  obtain ⟨Cfinal, pext, hC0f, houter_aff⟩ := haddBlocks (List.finRange s)
  rw [List.length_finRange, houter_len] at pext
  have pfull : Restriction.Program (k0 + s * (n * n - 4)) B Cfinal := program_comp hp0 pext
  -- Decode all `matVecN n (d.A i) (d.x i) r` from `Cfinal`!
  refine Restriction.decode pfull ?_
  rintro _ ⟨i, r, rfl⟩
  have hmem_outer : ∀ (r' c' : Fin n), ¬ (r'.val < 2 ∧ c'.val < 2) → (r', c') ∈ outerPairs := by
    intro r' c' hnot
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨r', List.mem_finRange r',
      List.mem_map.mpr ⟨c', List.mem_finRange c', rfl⟩⟩, ?_⟩
    by_cases hr' : r'.val < 2
    · have hc' : ¬ (c'.val < 2) := fun hc => hnot ⟨hr', hc⟩
      simp [hr', hc']
    · simp [hr']
  by_cases hr2 : r.val < 2
  · -- Row 0 or 1: split `List.finRange n = [0, 1] ++ rest`
    obtain ⟨rest, hrest, hge2⟩ : ∃ rest : List (Fin n),
        List.finRange n = ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: rest ∧ ∀ x ∈ rest, 2 ≤ x.val := by
      obtain ⟨d, hd⟩ : ∃ d, n = 2 + d := ⟨n - 2, by omega⟩
      subst hd
      refine ⟨(List.finRange d).map (fun j => ⟨2 + j.val, by omega⟩), ?_, ?_⟩
      · apply List.ext_getElem
        · simp [List.length_finRange]; omega
        · intro idx h1 h2
          simp only [List.length_finRange] at h1
          match idx with
          | 0 => simp [List.getElem_finRange]
          | 1 => simp [List.getElem_finRange]
          | k + 2 => simp [List.getElem_finRange]; omega
      · intro x hx; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; dsimp; omega
    have hsplit : (fun d : D => matVecN n (d.A i) (d.x i) r) =
        fun d => xor (xor (d.A i r ⟨0, by omega⟩ && d.x i ⟨0, by omega⟩)
                          (d.A i r ⟨1, by omega⟩ && d.x i ⟨1, by omega⟩))
                     (rest.foldr (fun c acc => xor (d.A i r c && d.x i c) acc) false) := by
      funext d
      simp only [matVecN, dotN, hrest, List.foldr_cons]
      generalize (d.A i r ⟨0, by omega⟩ && d.x i ⟨0, by omega⟩) = u
      generalize (d.A i r ⟨1, by omega⟩ && d.x i ⟨1, by omega⟩) = v
      generalize rest.foldr (fun c acc => xor (d.A i r c && d.x i c) acc) false = w
      cases u <;> cases v <;> cases w <;> rfl
    rw [hsplit]
    have hrest_aff : Aff Cfinal (fun d : D => rest.foldr (fun c acc => xor (d.A i r c && d.x i c) acc) false) :=
      aff_foldr_xor rest (fun c (d : D) => d.A i r c && d.x i c) (fun c hc =>
        houter_aff i (List.mem_finRange i) (r, c) (hmem_outer r c (by have := hge2 c hc; omega)))
    have hr01 : r.val = 0 ∨ r.val = 1 := by omega
    rcases hr01 with hr0 | hr1
    · have hreq : r = ⟨0, by omega⟩ := Fin.ext hr0
      have h0 : Aff Cfinal (fun d : D =>
          xor (d.A i r ⟨0, by omega⟩ && d.x i ⟨0, by omega⟩)
              (d.A i r ⟨1, by omega⟩ && d.x i ⟨1, by omega⟩)) := by
        have heq : (fun d : D => xor (d.A i r ⟨0, by omega⟩ && d.x i ⟨0, by omega⟩)
            (d.A i r ⟨1, by omega⟩ && d.x i ⟨1, by omega⟩)) =
            (fun d : D => xor (d.A i ⟨0, by omega⟩ ⟨0, by omega⟩ && d.x i ⟨0, by omega⟩)
            (d.A i ⟨0, by omega⟩ ⟨1, by omega⟩ && d.x i ⟨1, by omega⟩)) := funext fun d => by rw [hreq]
        rw [heq]; exact hC0f _ (Or.inr ⟨i, Or.inl rfl⟩)
      exact .add h0 hrest_aff
    · have hreq : r = ⟨1, by omega⟩ := Fin.ext hr1
      have h1 : Aff Cfinal (fun d : D =>
          xor (d.A i r ⟨0, by omega⟩ && d.x i ⟨0, by omega⟩)
              (d.A i r ⟨1, by omega⟩ && d.x i ⟨1, by omega⟩)) := by
        have heq : (fun d : D => xor (d.A i r ⟨0, by omega⟩ && d.x i ⟨0, by omega⟩)
            (d.A i r ⟨1, by omega⟩ && d.x i ⟨1, by omega⟩)) =
            (fun d : D => xor (d.A i ⟨1, by omega⟩ ⟨0, by omega⟩ && d.x i ⟨0, by omega⟩)
            (d.A i ⟨1, by omega⟩ ⟨1, by omega⟩ && d.x i ⟨1, by omega⟩)) := funext fun d => by rw [hreq]
        rw [heq]; exact hC0f _ (Or.inr ⟨i, Or.inr rfl⟩)
      exact .add h1 hrest_aff
  · -- Row `r ≥ 2`: every entry `(r, c)` is in `outerPairs`!
    unfold matVecN dotN
    exact aff_foldr_xor (List.finRange n) (fun c (d : D) => d.A i r c && d.x i c) (fun c _ =>
      houter_aff i (List.mem_finRange i) (r, c) (hmem_outer r c (by omega)))

/-- **MAIN THEOREM 3 — All-`n` Embedded `2 × 2` 67/67 Subspace Classification (`n ≥ 2`):**
    Lifts the complete 67-subspace all-`s` trichotomy of `AllSBatchClassification` to EVERY
    dimension `n ≥ 2` for `n × n` matrices constrained on their top-left `2 × 2` submatrix:
    * **34 spaces (`OffDiagConjugate L`: `O00, O01, O02, O06`)**: exact `MC = (n² - 1) s + 1` for ALL `s ≥ 2`;
    * **22 spaces (`ContainsConjugate` row/col/trace: `O03, O04, O08, O09, O10`)**: exact `MC = n² s` for ALL `s ≥ 0`;
    * **11 spaces (`O05, O07`)**: exact `2 n²` at `s = 2`, and `(n² - 1) s + 2 ≤ MC ≤ n² s` for `s ≥ 2`. -/
theorem embedded_2x2_all_n_67_classification (n : Nat) (hn : 2 ≤ n)
    (L : Matrix.M → Prop) (hL : Complete67Classification.IsLinearSubspace L)
    (s : Nat) (hs : 2 ≤ s) :
    (Complete67Classification.OffDiagConjugate L ∧
      (∀ {k : Nat}, Restriction.Program k (embedded2x2Inputs hn L s) (embedded2x2Outputs hn L s) →
        (n * n - 1) * s + 1 ≤ k) ∧
      Restriction.Program ((n * n - 1) * s + 1) (embedded2x2Inputs hn L s) (embedded2x2Outputs hn L s)) ∨
    ((Complete67Classification.ContainsConjugate SharedRowColBatchLower.rowPlane L ∨
      Complete67Classification.ContainsConjugate SharedRowColBatchLower.colPlane L ∨
      Complete67Classification.ContainsConjugate SharedTraceColLower.trPlane L) ∧
      (∀ {k : Nat}, Restriction.Program k (embedded2x2Inputs hn L s) (embedded2x2Outputs hn L s) →
        n * n * s ≤ k) ∧
      Restriction.Program (n * n * s) (embedded2x2Inputs hn L s) (embedded2x2Outputs hn L s)) ∨
    (¬ Complete67Classification.OffDiagConjugate L ∧
      (Complete67Classification.ContainsConjugate O05ColLower.o05Plane L ∨
       Complete67Classification.ContainsConjugate O07ColLower.f4Plane L) ∧
      (∀ {k : Nat}, Restriction.Program k (embedded2x2Inputs hn L s) (embedded2x2Outputs hn L s) →
        (n * n - 1) * s + 2 ≤ k) ∧
      Restriction.Program (n * n * s) (embedded2x2Inputs hn L s) (embedded2x2Outputs hn L s)) := by
  have hL0 : L ⟨false, false, false, false⟩ := hL.1
  have hnn4 : 4 ≤ n * n := Nat.mul_le_mul hn hn
  have hsplit : s * (n * n - 4) + 3 * s = (n * n - 1) * s := by
    have h1 : (n * n - 4) + 3 = n * n - 1 := by omega
    calc s * (n * n - 4) + 3 * s = s * (n * n - 4) + s * 3 := by rw [Nat.mul_comm 3 s]
      _ = s * ((n * n - 4) + 3) := (Nat.mul_add s _ _).symm
      _ = s * (n * n - 1) := by rw [h1]
      _ = (n * n - 1) * s := Nat.mul_comm _ _
  have hsplit4 : 4 * s + s * (n * n - 4) = n * n * s := by
    have h1 : 4 + (n * n - 4) = n * n := by omega
    calc 4 * s + s * (n * n - 4) = s * 4 + s * (n * n - 4) := by rw [Nat.mul_comm 4 s]
      _ = s * (4 + (n * n - 4)) := (Nat.mul_add s _ _).symm
      _ = s * (n * n) := by rw [h1]
      _ = n * n * s := Nat.mul_comm _ _
  rcases complete_all_s_67_classification L hL s hs with
    ⟨hoff, hlb, hub⟩ | ⟨hobs, hlb, hub⟩ | ⟨hnoff, hobs, hlb, hub⟩
  · left
    refine ⟨hoff, ?_, ?_⟩
    · intro k p
      obtain ⟨hle, pr⟩ := peel_embedded_2x2_outer_frames n hn L hL0 s p
      have h22 := hlb pr; omega
    · have hu := embedded_2x2_upper_lift n hn L s (3 * s + 1) hub
      have hEq : 3 * s + 1 + s * (n * n - 4) = (n * n - 1) * s + 1 := by omega
      exact hEq ▸ hu
  · right; left
    refine ⟨hobs, ?_, ?_⟩
    · intro k p
      obtain ⟨hle, pr⟩ := peel_embedded_2x2_outer_frames n hn L hL0 s p
      have h22 := hlb pr; omega
    · have hu := embedded_2x2_upper_lift n hn L s (4 * s) hub
      exact hsplit4 ▸ hu
  · right; right
    refine ⟨hnoff, hobs, ?_, ?_⟩
    · intro k p
      obtain ⟨hle, pr⟩ := peel_embedded_2x2_outer_frames n hn L hL0 s p
      have h22 := hlb pr; omega
    · have hu := embedded_2x2_upper_lift n hn L s (4 * s) hub
      exact hsplit4 ▸ hu

/-! ### 8. Explicit `3 × 3` 343/511-Hyperplane Exact Theorem (`MC = 9 s` for ALL `s ≥ 0`) -/

/-- Pure-`Bool` representation of a `3 × 3` matrix over `𝔽₂` (instant kernel checks). -/
structure M3 where
  a00 : Bool
  a01 : Bool
  a02 : Bool
  a10 : Bool
  a11 : Bool
  a12 : Bool
  a20 : Bool
  a21 : Bool
  a22 : Bool
  deriving DecidableEq

def M3.ofMatN (A : MatN 3) : M3 :=
  ⟨A ⟨0, by decide⟩ ⟨0, by decide⟩, A ⟨0, by decide⟩ ⟨1, by decide⟩, A ⟨0, by decide⟩ ⟨2, by decide⟩,
   A ⟨1, by decide⟩ ⟨0, by decide⟩, A ⟨1, by decide⟩ ⟨1, by decide⟩, A ⟨1, by decide⟩ ⟨2, by decide⟩,
   A ⟨2, by decide⟩ ⟨0, by decide⟩, A ⟨2, by decide⟩ ⟨1, by decide⟩, A ⟨2, by decide⟩ ⟨2, by decide⟩⟩

def M3.zero : M3 := ⟨false, false, false, false, false, false, false, false, false⟩

def M3.det (A : M3) : Bool :=
  xor (xor (A.a00 && xor (A.a11 && A.a22) (A.a12 && A.a21))
           (A.a01 && xor (A.a10 && A.a22) (A.a12 && A.a20)))
      (A.a02 && xor (A.a10 && A.a21) (A.a11 && A.a20))

/-- Determinant of `Φ : MatN 3` over `𝔽₂`. -/
def det3N (Φ : MatN 3) : Bool := (M3.ofMatN Φ).det

/-- Pure-`Bool` exact rank of a `3 × 3` matrix over `𝔽₂` (`0, 1, 2, 3`, zero matrix multiplies!). -/
def M3.rank (A : M3) : Nat :=
  let r0 : Bool × Bool × Bool := (A.a00, A.a01, A.a02)
  let r1 : Bool × Bool × Bool := (A.a10, A.a11, A.a12)
  let r2 : Bool × Bool × Bool := (A.a20, A.a21, A.a22)
  let z : Bool × Bool × Bool := (false, false, false)
  if A.det then 3
  else if r0 == z && r1 == z && r2 == z then 0
  else
    let allEq (v : Bool × Bool × Bool) : Bool :=
      (r0 == z || r0 == v) && (r1 == z || r1 == v) && (r2 == z || r2 == v)
    if (r0 != z && allEq r0) || (r1 != z && allEq r1) || (r2 != z && allEq r2) then 1
    else 2

/-- Depth-9 binary-tree quantifier over all `512` `3 × 3` Boolean matrices `M3`
    (zero recursion depth issues, instant kernel evaluation!). -/
def sumM3 (f : M3 → Nat) : Nat :=
  let s1 (g : Bool → Nat) : Nat := g false + g true
  s1 fun a00 => s1 fun a01 => s1 fun a02 =>
  s1 fun a10 => s1 fun a11 => s1 fun a12 =>
  s1 fun a20 => s1 fun a21 => s1 fun a22 =>
    f ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩

private def allB (g : Bool → Bool) : Bool := g false && g true

private theorem allB_spec {g : Bool → Bool} (h : allB g = true) (b : Bool) : g b = true := by
  cases b <;> simp_all [allB]

def forallM3 (p : M3 → Bool) : Bool :=
  allB fun a00 => allB fun a01 => allB fun a02 =>
  allB fun a10 => allB fun a11 => allB fun a12 =>
  allB fun a20 => allB fun a21 => allB fun a22 =>
    p ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩

theorem forallM3_spec (p : M3 → Bool) (h : forallM3 p = true) (A : M3) : p A = true := by
  rcases A with ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩
  exact allB_spec (allB_spec (allB_spec (allB_spec (allB_spec
    (allB_spec (allB_spec (allB_spec (allB_spec h a00) a01) a02) a10) a11) a12) a20) a21) a22

def count3Rank (r : Nat) : Nat :=
  sumM3 (fun A => if A.rank == r then 1 else 0)

theorem count3_rank1 : count3Rank 1 = 49 := by decide
theorem count3_rank2 : count3Rank 2 = 294 := by decide
theorem count3_rank3 : count3Rank 3 = 168 := by decide

/-- Explicit cofactor/row-dependence witness for singular `3 × 3` matrices over `𝔽₂` (instant!). -/
private def depWitness3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Bool) : Bool × Bool × Bool :=
  let c0 := xor (a11 && a22) (a12 && a21)
  let c1 := xor (a01 && a22) (a02 && a21)
  let c2 := xor (a01 && a12) (a02 && a11)
  if c0 || c1 || c2 then (c0, c1, c2)
  else
    let d0 := xor (a10 && a22) (a12 && a20)
    let d1 := xor (a00 && a22) (a02 && a20)
    let d2 := xor (a00 && a12) (a02 && a10)
    if d0 || d1 || d2 then (d0, d1, d2)
    else
      let e0 := xor (a10 && a21) (a11 && a20)
      let e1 := xor (a00 && a21) (a01 && a20)
      let e2 := xor (a00 && a11) (a01 && a10)
      if e0 || e1 || e2 then (e0, e1, e2)
      else if !a00 && !a01 && !a02 then (true, false, false)
      else if !a10 && !a11 && !a12 then (false, true, false)
      else (true, true, false)

private def checkDepWitness3 (A : M3) : Bool :=
  if A.det then true
  else
    let w := depWitness3 A.a00 A.a01 A.a02 A.a10 A.a11 A.a12 A.a20 A.a21 A.a22
    (w.1 || w.2.1 || w.2.2) &&
    !(xor (w.1 && A.a00) (xor (w.2.1 && A.a10) (w.2.2 && A.a20))) &&
    !(xor (w.1 && A.a01) (xor (w.2.1 && A.a11) (w.2.2 && A.a21))) &&
    !(xor (w.1 && A.a02) (xor (w.2.1 && A.a12) (w.2.2 && A.a22)))

private theorem all_depWitness3_ok : forallM3 checkDepWitness3 = true := by decide

/-- Pure-algebra row dependence for singular `3 × 3` matrices over `𝔽₂`:
    If `det3N Φ = false`, then some nonempty subset of the 3 rows of `Φ` XORs to zero! -/
private theorem det3N_false_row_dep (Φ : MatN 3) (h : det3N Φ = false) :
    ∃ (c0 c1 c2 : Bool), (c0 = true ∨ c1 = true ∨ c2 = true) ∧
      ∀ j : Fin 3,
        xor (c0 && Φ ⟨0, by decide⟩ j)
            (xor (c1 && Φ ⟨1, by decide⟩ j) (c2 && Φ ⟨2, by decide⟩ j)) = false := by
  let A := M3.ofMatN Φ
  have hok := forallM3_spec checkDepWitness3 all_depWitness3_ok A
  have hdet : A.det = false := h
  simp only [checkDepWitness3, hdet, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨hne, h0⟩, h1⟩, h2⟩ := hok
  let w := depWitness3 A.a00 A.a01 A.a02 A.a10 A.a11 A.a12 A.a20 A.a21 A.a22
  refine ⟨w.1, w.2.1, w.2.2, ?_, fun ⟨j, hj⟩ => ?_⟩
  · cases h1' : w.1 <;> cases h2' : w.2.1 <;> cases h3' : w.2.2 <;> simp_all [w]
  · match j with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2

private theorem vec3_eq_of_forall {v w : VecN 3} (h : ∀ j : Fin 3, v j = w j) : v = w := funext h

/-- **Every nonzero singular `3 × 3` matrix over `𝔽₂` is `(GL₃ × GL₃)`-equivalent to `diag1` or `diag2`!**
    Proved purely algebraically via `det3N_false_row_dep` + `rank1_outer_equiv_diag1` + `rank2_outer_equiv_diag2`! -/
theorem singular_nonzero_3x3_equiv_diag1_or_diag2 (Φ : MatN 3)
    (hne : Φ ≠ fun _ _ => false) (hsing : det3N Φ = false) :
    EquivDiag1 3 Φ ∨ EquivDiag2 3 Φ := by
  obtain ⟨c0, c1, c2, hcne, hdep⟩ := det3N_false_row_dep Φ hsing
  -- Write `Φ` in terms of two of its rows `v1, v2 : VecN 3` using the linear relation `c0 r0 ⊕ c1 r1 ⊕ c2 r2 = 0`!
  -- Specifically, pick `i_elim` with `c_{i_elim} = true`, and express `Φ i_elim` as a combination of the other two rows!
  have h2rows : ∃ (u1 u2 v1 v2 : VecN 3),
      ∀ i j : Fin 3, Φ i j = xor (u1 i && v1 j) (u2 i && v2 j) := by
    let i0 : Fin 3 := ⟨0, by decide⟩
    let i1 : Fin 3 := ⟨1, by decide⟩
    let i2 : Fin 3 := ⟨2, by decide⟩
    by_cases hc0 : c0 = true
    · subst hc0
      refine ⟨fun i => match i.val with | 0 => c1 | 1 => true | _ => false,
              fun i => match i.val with | 0 => c2 | 1 => false | _ => true,
              Φ i1, Φ i2, fun ⟨i, hi⟩ j => ?_⟩
      match i with
      | 0 =>
        have hd := hdep j; simp only [Bool.true_and] at hd
        dsimp only
        change Φ i0 j = xor (c1 && Φ i1 j) (c2 && Φ i2 j)
        have hxor : ∀ x y z : Bool, xor x (xor y z) = false → x = xor y z := by decide
        exact hxor _ _ _ hd
      | 1 => simp [i1]
      | 2 => simp [i2]
    · have hc0f : c0 = false := by cases c0 <;> simp_all
      subst hc0f
      by_cases hc1 : c1 = true
      · subst hc1
        refine ⟨fun i => match i.val with | 0 => true | 1 => false | _ => false,
                fun i => match i.val with | 0 => false | 1 => c2 | _ => true,
                Φ i0, Φ i2, fun ⟨i, hi⟩ j => ?_⟩
        match i with
        | 0 => simp [i0]
        | 1 =>
          have hd := hdep j; simp only [Bool.false_and, Bool.false_xor, Bool.true_and] at hd
          dsimp only
          change Φ i1 j = xor (false && Φ i0 j) (c2 && Φ i2 j)
          have hxor : ∀ x z : Bool, xor x z = false → x = xor false z := by decide
          exact hxor _ _ hd
        | 2 => simp [i2]
      · have hc1f : c1 = false := by cases c1 <;> simp_all
        subst hc1f
        have hc2t : c2 = true := by rcases hcne with h | h | h <;> simp_all
        subst hc2t
        refine ⟨fun i => match i.val with | 0 => true | 1 => false | _ => false,
                fun i => match i.val with | 0 => false | 1 => true | _ => false,
                Φ i0, Φ i1, fun ⟨i, hi⟩ j => ?_⟩
        match i with
        | 0 => simp [i0]
        | 1 => simp [i1]
        | 2 =>
          have hd := hdep j; simp only [Bool.false_and, Bool.false_xor, Bool.true_and] at hd
          simpa [i2] using hd
  obtain ⟨u1, u2, v1, v2, hΦ⟩ := h2rows
  have hΦ_eq : Φ = fun i j => xor (u1 i && v1 j) (u2 i && v2 j) := funext fun i => funext fun j => hΦ i j
  -- Helper: a `VecN 3` is either identically false or has a true coordinate!
  have hvec_dec : ∀ w : VecN 3, (∀ k, w k = false) ∨ (∃ k, w k = true) := fun w => by
    cases h0 : w ⟨0, by decide⟩
    · cases h1 : w ⟨1, by decide⟩
      · cases h2 : w ⟨2, by decide⟩
        · left; rintro ⟨k, hk⟩; match k with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
        · exact Or.inr ⟨⟨2, by decide⟩, h2⟩
      · exact Or.inr ⟨⟨1, by decide⟩, h1⟩
    · exact Or.inr ⟨⟨0, by decide⟩, h0⟩
  have hvec_eq_dec : ∀ w1 w2 : VecN 3, (w1 = w2) ∨ (∃ k, w1 k ≠ w2 k) := fun w1 w2 => by
    rcases hvec_dec (fun k => xor (w1 k) (w2 k)) with hz | ⟨k, hk⟩
    · left; funext k; have := hz k; cases h1 : w1 k <;> cases h2 : w2 k <;> simp_all
    · right; exact ⟨k, fun heq => by rw [heq, Bool.xor_self] at hk; cases hk⟩
  -- Helper: if `Φ = u ⊗ v`, then `u ≠ 0 ∧ v ≠ 0` (since `Φ ≠ 0`), giving `EquivDiag1`!
  have hrank1 : ∀ u v : VecN 3, Φ = (fun i j => u i && v j) → EquivDiag1 3 Φ := fun u v h => by
    rcases hvec_dec u with hu0 | hu
    · exfalso; apply hne; rw [h]; funext i j; simp [hu0 i]
    · rcases hvec_dec v with hv0 | hv
      · exfalso; apply hne; rw [h]; funext i j; simp [hv0 j]
      · rw [h]; exact rank1_outer_equiv_diag1 (by omega) u v hu hv
  -- Collapse degenerate rank-2 sums to rank-1, otherwise apply `rank2_outer_equiv_diag2`!
  rcases hvec_dec u1 with hu1z | hu1
  · exact Or.inl (hrank1 u2 v2 (by rw [hΦ_eq]; funext i j; simp [hu1z i]))
  rcases hvec_dec u2 with hu2z | hu2
  · exact Or.inl (hrank1 u1 v1 (by rw [hΦ_eq]; funext i j; simp [hu2z i]))
  rcases hvec_dec v1 with hv1z | hv1
  · exact Or.inl (hrank1 u2 v2 (by rw [hΦ_eq]; funext i j; simp [hv1z j]))
  rcases hvec_dec v2 with hv2z | hv2
  · exact Or.inl (hrank1 u1 v1 (by rw [hΦ_eq]; funext i j; simp [hv2z j]))
  rcases hvec_eq_dec u1 u2 with rfl | hune
  · exact Or.inl (hrank1 u1 (fun j => xor (v1 j) (v2 j)) (by
      rw [hΦ_eq]; funext i j; cases u1 i <;> cases v1 j <;> cases v2 j <;> rfl))
  rcases hvec_eq_dec v1 v2 with rfl | hvne
  · exact Or.inl (hrank1 (fun i => xor (u1 i) (u2 i)) v1 (by
      rw [hΦ_eq]; funext i j; cases u1 i <;> cases u2 i <;> cases v1 j <;> rfl))
  exact Or.inr (hΦ_eq ▸ rank2_outer_equiv_diag2 (by omega) u1 u2 v1 v2 hu1 hu2 hune hv1 hv2 hvne)

/-- **MAIN THEOREM 4 — Explicit `3 × 3` 343/511-Hyperplane Exact Direct-Sum Theorem (`MC = 9 s`):**
    For EVERY nonzero singular `3 × 3` matrix `Φ : MatN 3` (`Φ ≠ 0 ∧ det3N Φ = false` — exact
    count `49 + 294 = 343` out of `511` nonzero hyperplanes of `M₃(𝔽₂)`), and for EVERY `s ≥ 0`:
      `MC(A₁ x₁, …, Aₛ xₛ | tr(Φ Aᵢ) = tr(Φ Aⱼ)) = 9 s`
    — both raw AND with an arbitrary Boolean oracle of the hyperplane bit `tr(Φ A₁)`! -/
theorem three_by_three_343_of_511_hyperplanes_exact (Φ : MatN 3)
    (hne : Φ ≠ fun _ _ => false) (hsing : det3N Φ = false) (s : Nat) :
    ((∀ {k : Nat}, Restriction.Program k (hyperplaneBatchRawInputs 3 Φ s)
        (hyperplaneBatchOutputs 3 Φ s) → 9 * s ≤ k) ∧
      Restriction.Program (9 * s) (hyperplaneBatchRawInputs 3 Φ s)
        (hyperplaneBatchOutputs 3 Φ s)) ∧
    ((∀ {k : Nat}, Restriction.Program k (hyperplaneBatchOracleInputs 3 Φ s)
        (hyperplaneBatchOutputs 3 Φ s) → 9 * s ≤ k) ∧
      Restriction.Program (9 * s) (hyperplaneBatchOracleInputs 3 Φ s)
        (hyperplaneBatchOutputs 3 Φ s)) :=
  general_rank_le_2_hyperplane_exact 3 (by omega) Φ
    (singular_nonzero_3x3_equiv_diag1_or_diag2 Φ hne hsing) s

#print axioms peel_outer_frame
#print axioms peel_to_subblock
#print axioms peel_rank1_block_n
#print axioms peel_rank2_block_n
#print axioms rank1_outer_equiv_diag1
#print axioms rank2_outer_equiv_diag2
#print axioms general_rank_le_2_hyperplane_exact
#print axioms general_rank1_outer_hyperplane_exact
#print axioms general_rank2_outer_hyperplane_exact
#print axioms general_rank_le_2_hybrid_lower
#print axioms embedded_2x2_all_n_67_classification
#print axioms count3_rank1
#print axioms count3_rank2
#print axioms count3_rank3
#print axioms three_by_three_343_of_511_hyperplanes_exact

end BeyondStrassen.GeneralNRank2DirectSum
