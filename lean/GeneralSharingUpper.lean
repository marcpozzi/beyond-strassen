import CopyUpper

/-! Pure-kernel Lean 4 formalization of the general `n × n` symmetric-pair
    precomputation scheme for unrestricted Boolean XOR--AND circuits over `F_2`:

    For any `n ≥ 1`, precomputing only the `C(n, 2) = n(n-1)/2` transpose-pair
    off-diagonal products `A_{ij} ∧ A_{ji}` (`i < j`) allows every matrix-vector
    column `A · x` to be computed using `n(n+1)/2` AND gates:
      - `C(n, 2)` symmetric-pair mixed gates: `G_{ij} = (A_{ij} ⊕ x_i) ∧ (A_{ji} ⊕ x_j)`
      - `n` diagonal correction gates: `D_i = (A_{ii} ⊕ ∑_{j ≠ i} (A_{ji} ⊕ x_j)) ∧ x_i`
    satisfying the exact F_2 identity
      `(A · x)_i = D_i ⊕ ∑_{j < i} (G_{ji} ⊕ A_{ji} A_{ij}) ⊕ ∑_{j > i} (G_{ij} ⊕ A_{ij} A_{ji})`.

    Immediate pure-kernel theorems:
      1. `general_rect_upper`: `MC(⟨n, n, c⟩) ≤ n(n-1)/2 + c · n(n+1)/2` for all `n, c`.
      2. `general_shared_batch_upper`: For `s ≥ 1` binary `n × n` matrix products
         `(A_0 B_0, …, A_{s-1} B_{s-1})` sharing only the `n(n-1)/2` nonlinear bits
         `A_r(i, j) ∧ A_r(j, i)` (`i < j`) while all matrix entries may otherwise differ,
         `MC ≤ s · n^2 (n+1)/2 + n(n-1)/2`.
      3. `three_by_three_upper_21`: `MC(⟨3, 3, 3⟩) ≤ 21` (strictly below Laderman's 23
         bilinear rank over `F_2`).
      4. `three_by_three_batch_upper`: `MC ≤ 18s + 3` for `s ≥ 1` partially shared 3×3 products.
      5. `four_by_four_upper_46`: `MC(⟨4, 4, 4⟩) ≤ 46` (strictly below AlphaTensor's 47
         bilinear rank over `F_2` and Strassen's `7^2 = 49`).
      6. `four_by_four_batch_upper`: `MC ≤ 40s + 6` for `s ≥ 1` partially shared 4×4 products. -/
namespace BeyondStrassen.GeneralSharingUpper
open BeyondStrassen.Restriction

/-! ### 1. Exact F_2 list-XOR and pair-list helpers -/

def xorList {X : Type} : List (Signal X) → Signal X
  | [] => fun _ => false
  | f :: fs => plus f (xorList fs)

private theorem aff_xorList {X : Type} {B : Family X} :
    ∀ {L : List (Signal X)}, (∀ f ∈ L, Aff B f) → Aff B (xorList L)
  | [], _ => .konst false
  | f :: _fs, h => .add (h f (.head _)) (aff_xorList (fun g hg => h g (.tail _ hg)))

private theorem xorList_eval {X : Type} (L : List (Signal X)) (z : X) :
    xorList L z = L.foldr (fun f acc => xor (f z) acc) false := by
  induction L with
  | nil => rfl
  | cons f fs ih =>
    change xor (f z) (xorList fs z) = xor (f z) (fs.foldr (fun g acc => xor (g z) acc) false)
    rw [ih]

private theorem xor_foldr_add {α : Type} (L : List α) (f g : α → Bool) :
    L.foldr (fun a acc => xor (xor (f a) (g a)) acc) false =
      xor (L.foldr (fun a acc => xor (f a) acc) false)
          (L.foldr (fun a acc => xor (g a) acc) false) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldr_cons, ih]
    generalize as.foldr (fun b acc => xor (f b) acc) false = r1
    generalize as.foldr (fun b acc => xor (g b) acc) false = r2
    cases f a <;> cases g a <;> cases r1 <;> cases r2 <;> rfl

private theorem xor_foldr_and_right {α : Type} (L : List α) (f : α → Bool) (x : Bool) :
    L.foldr (fun a acc => xor (f a && x) acc) false =
      (L.foldr (fun a acc => xor (f a) acc) false && x) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldr_cons, ih]
    generalize as.foldr (fun b acc => xor (f b) acc) false = r
    cases f a <;> cases x <;> cases r <;> rfl

private theorem xor_foldr_filter_split {α : Type} (L : List α) (p : α → Bool) (f : α → Bool) :
    L.foldr (fun a acc => xor (f a) acc) false =
      xor ((L.filter p).foldr (fun a acc => xor (f a) acc) false)
          ((L.filter (fun a => !p a)).foldr (fun a acc => xor (f a) acc) false) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldr_cons, List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.foldr_cons, ih]
      generalize (as.filter p).foldr (fun b acc => xor (f b) acc) false = r1
      generalize (as.filter (fun b => !p b)).foldr (fun b acc => xor (f b) acc) false = r2
      cases f a <;> cases r1 <;> cases r2 <;> rfl
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.foldr_cons, ih]
      generalize (as.filter p).foldr (fun b acc => xor (f b) acc) false = r1
      generalize (as.filter (fun b => !p b)).foldr (fun b acc => xor (f b) acc) false = r2
      cases f a <;> cases r1 <;> cases r2 <;> rfl

private theorem xor_foldr_map {α β : Type} (L : List α) (g : α → β) (f : β → Bool) :
    (L.map g).foldr (fun b acc => xor (f b) acc) false =
      L.foldr (fun a acc => xor (f (g a)) acc) false := by
  induction L with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.foldr_cons, ih]

private theorem xor_foldr_singleton_eq {n : Nat} (i : Fin n) (f : Fin n → Bool) :
    ((List.finRange n).filter (fun j => j == i)).foldr (fun j acc => xor (f j) acc) false = f i := by
  have haux : ∀ (L : List (Fin n)), L.Nodup → i ∈ L →
      (L.filter (fun j => j == i)).foldr (fun j acc => xor (f j) acc) false = f i := by
    intro L
    induction L with
    | nil => intro _ hi; cases hi
    | cons a as ih =>
      intro hnd hi
      rw [List.nodup_cons] at hnd
      simp only [List.filter_cons]
      by_cases ha : a = i
      · subst ha
        have hnot : (as.filter (fun j => j == a)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx
          have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
          simp [beq_false_of_ne hne]
        simp [hnot]
      · have hbeq : (a == i) = false := beq_false_of_ne ha
        simp only [hbeq]
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact False.elim (ha rfl)
        · exact ih hnd.2 hmem
  exact haux (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)

/-- Ordered list of all strictly increasing index pairs `(i, j)` with `i.val < j.val` in `Fin n`. -/
def upperPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun i =>
    ((List.finRange n).filter (fun j => decide (i.val < j.val))).map (fun j => (i, j)))

private theorem upperPairs_mem {n : Nat} (i j : Fin n) :
    (i, j) ∈ upperPairs n ↔ i.val < j.val := by
  simp only [upperPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
             List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hlt, heq⟩
    have h1 : i' = i := congrArg Prod.fst heq
    have h2 : j' = j := congrArg Prod.snd heq
    subst h1; subst h2; exact hlt
  · intro hlt
    exact ⟨i, j, hlt, rfl⟩

private theorem two_dvd_mul_succ (m : Nat) : ∃ q, (m + 1) * m = 2 * q := by
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q + (m + 1), ?_⟩
    have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
      rw [Nat.mul_comm (m + 1 + 1) (m + 1), Nat.mul_add, Nat.mul_add]
      omega
    omega

/-- Exact pair count `|(upperPairs n)| = n * (n - 1) / 2`. -/
theorem upperPairs_length (n : Nat) : (upperPairs n).length = n * (n - 1) / 2 := by
  have hfilt : ∀ (m : Nat) (k : Nat), k ≤ m →
      ((List.finRange m).filter (fun j : Fin m => decide (k < j.val))).length = m - 1 - k := by
    intro m
    induction m with
    | zero => intro k hk; cases Nat.eq_zero_of_le_zero hk; rfl
    | succ m ih =>
      intro k hk
      rw [List.finRange_succ, List.filter_cons, List.filter_map]
      simp only [Fin.val_zero, Nat.not_lt_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
                 List.length_map]
      by_cases hk0 : k = 0
      · subst hk0
        have hall : (List.finRange m).filter ((fun j : Fin (m + 1) => decide (0 < j.val)) ∘ Fin.succ) =
            List.finRange m := by
          apply List.filter_eq_self.mpr
          intro j _
          simp
        rw [hall, List.length_finRange]; omega
      · have hpred : (List.finRange m).filter ((fun j : Fin (m + 1) => decide (k < j.val)) ∘ Fin.succ) =
            (List.finRange m).filter (fun j : Fin m => decide (k - 1 < j.val)) := by
          congr 1; funext j; simp only [Function.comp, Fin.val_succ]
          by_cases h : k < j.val + 1
          · have h' : k - 1 < j.val := by omega
            simp [h, h']
          · have h' : ¬ (k - 1 < j.val) := by omega
            simp [h, h']
        rw [hpred, ih (k - 1) (by omega)]; omega
  have hsum : ∀ (L : List (Fin n)),
      (L.flatMap (fun i => ((List.finRange n).filter (fun j => decide (i.val < j.val))).map (fun j => (i, j)))).length =
      (L.map (fun i => n - 1 - i.val)).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.map_cons, List.sum_cons]
      rw [hfilt n a.val (by omega), ih]
  rw [upperPairs, hsum]
  have htri : ∀ m : Nat,
      ((List.finRange m).map (fun i : Fin m => m - 1 - i.val)).sum = m * (m - 1) / 2 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
      have heq : (List.finRange m).map ((fun i : Fin (m + 1) => m - i.val) ∘ Fin.succ) =
          (List.finRange m).map (fun i : Fin m => m - 1 - i.val) := by
        apply List.map_congr_left
        intro j _
        simp only [Function.comp, Fin.val_succ]
        omega
      rw [heq, ih]
      cases m with
      | zero => rfl
      | succ m' =>
        obtain ⟨q, hq⟩ := two_dvd_mul_succ m'
        have hmul : (m' + 1) * (m' + 1 - 1) = 2 * q := by
          have : m' + 1 - 1 = m' := by omega
          rw [this, hq]
        have hmul2 : (m' + 1 + 1) * (m' + 1) = 2 * (q + (m' + 1)) := by
          have : (m' + 1 + 1) * (m' + 1) = (m' + 1) * m' + 2 * (m' + 1) := by
            rw [Nat.mul_comm (m' + 1 + 1) (m' + 1), Nat.mul_add, Nat.mul_add]
            omega
          omega
        rw [hmul, hmul2]
        omega
  exact htri n

/-! ### 2. Generic sequential gate-batch builder -/

/-- Append a list of AND gates `(u, v)` whose operands are all already affine in `B`,
    yielding `Aff`-access to every gate product `mul u v` as well as all prior signals `B`. -/
private theorem addGateList {X : Type} {B : Family X} (gates : List (Signal X × Signal X))
    (hok : ∀ g ∈ gates, Aff B g.1 ∧ Aff B g.2) :
    Program gates.length B (fun f => B f ∨ ∃ g ∈ gates, f = mul g.1 g.2) := by
  induction gates generalizing B with
  | nil =>
    exact .done (by
      rintro f (hB | ⟨_, h, _⟩)
      · exact .base f hB
      · cases h)
  | cons p ps ih =>
    obtain ⟨hu, hv⟩ := hok p (.head _)
    apply Program.gate hu hv
    have hrest := ih (B := addWire B (mul p.1 p.2))
      (fun g hg => ⟨weaken (hok g (.tail _ hg)).1, weaken (hok g (.tail _ hg)).2⟩)
    apply decode hrest
    rintro f (hB | ⟨g, hg, rfl⟩)
    · exact .base f (Or.inl (Or.inl hB))
    · rcases List.mem_cons.mp hg with rfl | htail
      · exact .base _ (Or.inl (Or.inr rfl))
      · exact .base _ (Or.inr ⟨g, htail, rfl⟩)

/-! ### 3. General `n × n` column circuit (`n(n+1)/2` AND gates given the `C(n, 2)` pregates) -/

/-- Exact F_2 scalar identity underlying the symmetric-pair scheme. -/
private theorem pair_scalar_id (a b u v : Bool) :
    xor ((xor a u) && (xor b v)) (a && b) = xor (xor (a && v) (b && u)) (u && v) := by
  cases a <;> cases b <;> cases u <;> cases v <;> rfl

/-- Standard `n`-entry binary matrix-vector product `(A · x)_i = ⊕_j (A_{ij} ∧ x_j)`. -/
def matVecEntry {X : Type} {n : Nat} (A : Fin n → Fin n → Signal X) (x : Fin n → Signal X)
    (i : Fin n) : Signal X :=
  xorList ((List.finRange n).map (fun j => mul (A i j) (x j)))

/-- **General `n × n` Column Theorem:**
    If all `n^2` entries of `A`, all `n` entries of `x`, and the `n(n-1)/2` off-diagonal
    products `A_{ij} ∧ A_{ji}` (`i < j`) are already affine in `K`, then all `n` entries
    of `A · x` can be computed using `n(n+1)/2` AND gates. -/
theorem column_with_pregates {X : Type} {K : Family X} (n : Nat)
    (A : Fin n → Fin n → Signal X) (x : Fin n → Signal X)
    (hA : ∀ i j : Fin n, Aff K (A i j))
    (hx : ∀ i : Fin n, Aff K (x i))
    (hP : ∀ i j : Fin n, i.val < j.val → Aff K (mul (A i j) (A j i))) :
    Program (n * (n + 1) / 2) K (fun f => ∃ i : Fin n, f = matVecEntry A x i) := by
  let pairGates : List (Signal X × Signal X) :=
    (upperPairs n).map (fun ij => (plus (A ij.1 ij.2) (x ij.1), plus (A ij.2 ij.1) (x ij.2)))
  let diagCoeff (i : Fin n) : Signal X :=
    plus (A i i) (xorList (((List.finRange n).filter (fun j => !(j == i))).map
      (fun j => plus (A j i) (x j))))
  let diagGates : List (Signal X × Signal X) :=
    (List.finRange n).map (fun i => (diagCoeff i, x i))
  let allGates := pairGates ++ diagGates
  have hlen : allGates.length = n * (n + 1) / 2 := by
    simp only [allGates, pairGates, diagGates, List.length_append, List.length_map,
               upperPairs_length, List.length_finRange]
    cases n with
    | zero => rfl
    | succ m =>
      obtain ⟨q, hq⟩ := two_dvd_mul_succ m
      have h1 : (m + 1) * (m + 1 - 1) = 2 * q := by
        have : m + 1 - 1 = m := by omega
        rw [this, hq]
      have h3 : (m + 1) * (m + 1 + 1) = 2 * (q + (m + 1)) := by
        rw [Nat.mul_add (m + 1) m 2, hq]; omega
      rw [h1, h3]; omega
  have hok : ∀ g ∈ allGates, Aff K g.1 ∧ Aff K g.2 := by
    intro g hg
    rcases List.mem_append.mp hg with hp | hd
    · obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨.add (hA i j) (hx i), .add (hA j i) (hx j)⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
      refine ⟨.add (hA i i) (aff_xorList (fun f hf => ?_)), hx i⟩
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
      exact .add (hA j i) (hx j)
  have prog := addGateList allGates hok
  rw [hlen] at prog
  let W := fun f => K f ∨ ∃ g ∈ allGates, f = mul g.1 g.2
  have affK : ∀ {f}, Aff K f → Aff W f :=
    fun hf => affPull (i := id) (fun g hg => .base g (Or.inl hg)) hf
  apply decode prog
  rintro _ ⟨i, rfl⟩
  let Gsym (j : Fin n) : Signal X :=
    if hlt : i.val < j.val then
      plus (mul (plus (A i j) (x i)) (plus (A j i) (x j))) (mul (A i j) (A j i))
    else
      plus (mul (plus (A j i) (x j)) (plus (A i j) (x i))) (mul (A j i) (A i j))
  have hGsym_aff : ∀ j : Fin n, j ≠ i → Aff W (Gsym j) := by
    intro j hne
    unfold Gsym
    split
    · next hlt =>
      have hmem : (plus (A i j) (x i), plus (A j i) (x j)) ∈ allGates :=
        List.mem_append_left _ (List.mem_map.mpr ⟨(i, j), (upperPairs_mem i j).mpr hlt, rfl⟩)
      exact .add (.base _ (Or.inr ⟨_, hmem, rfl⟩)) (affK (hP i j hlt))
    · next hnot =>
      have hgt : j.val < i.val := by
        have hv : j.val ≠ i.val := fun h => hne (Fin.ext h)
        omega
      have hmem : (plus (A j i) (x j), plus (A i j) (x i)) ∈ allGates :=
        List.mem_append_left _ (List.mem_map.mpr ⟨(j, i), (upperPairs_mem j i).mpr hgt, rfl⟩)
      exact .add (.base _ (Or.inr ⟨_, hmem, rfl⟩)) (affK (hP j i hgt))
  have hDi_aff : Aff W (mul (diagCoeff i) (x i)) := by
    have hmem : (diagCoeff i, x i) ∈ allGates :=
      List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    exact .base _ (Or.inr ⟨_, hmem, rfl⟩)
  let expr : Signal X :=
    plus (mul (diagCoeff i) (x i))
      (xorList (((List.finRange n).filter (fun j => !(j == i))).map Gsym))
  have hexpr_aff : Aff W expr := by
    refine .add hDi_aff (aff_xorList (fun f hf => ?_))
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
    have hne : j ≠ i := by
      have hbf := (List.mem_filter.mp hj).2
      intro heq; subst heq; simp at hbf
    exact hGsym_aff j hne
  have heq_entry : matVecEntry A x i = expr := by
    funext z
    simp only [matVecEntry, expr, plus, mul, diagCoeff, xorList_eval, xor_foldr_map]
    -- Rewrite `Gsym j z` into `(A i j z && x j z) ^^ ((A j i z ^^ x j z) && x i z)`!
    have hG_eval : ∀ j : Fin n,
        Gsym j z = xor (A i j z && x j z) ((xor (A j i z) (x j z)) && x i z) := by
      intro j
      unfold Gsym
      split
      · simp only [plus, mul]
        rw [pair_scalar_id]
        cases A i j z <;> cases A j i z <;> cases x i z <;> cases x j z <;> rfl
      · simp only [plus, mul]
        rw [pair_scalar_id]
        cases A i j z <;> cases A j i z <;> cases x i z <;> cases x j z <;> rfl
    have hG_fold :
        ((List.finRange n).filter (fun j => !(j == i))).foldr (fun j acc => xor (Gsym j z) acc) false =
        xor (((List.finRange n).filter (fun j => !(j == i))).foldr (fun j acc => xor (A i j z && x j z) acc) false)
            (((List.finRange n).filter (fun j => !(j == i))).foldr (fun j acc => xor (xor (A j i z) (x j z)) acc) false && x i z) := by
      have hcongr : ∀ (L : List (Fin n)),
          L.foldr (fun j acc => xor (Gsym j z) acc) false =
          L.foldr (fun j acc => xor (xor (A i j z && x j z) ((xor (A j i z) (x j z)) && x i z)) acc) false := by
        intro L; induction L with
        | nil => rfl
        | cons a as ih => simp only [List.foldr_cons, hG_eval]
      rw [hcongr, xor_foldr_add, xor_foldr_and_right]
    rw [hG_fold]
    rw [xor_foldr_filter_split (List.finRange n) (fun j => j == i) (fun j => A i j z && x j z)]
    rw [xor_foldr_singleton_eq i (fun j => A i j z && x j z)]
    generalize ((List.finRange n).filter (fun j => !(j == i))).foldr
        (fun j acc => xor (A i j z && x j z) acc) false = S_other
    generalize ((List.finRange n).filter (fun j => !(j == i))).foldr
        (fun j acc => xor (xor (A j i z) (x j z)) acc) false = S_corr
    cases A i i z <;> cases x i z <;> cases S_other <;> cases S_corr <;> rfl
  rw [heq_entry]
  exact hexpr_aff

/-! ### 4. General `n × n` by `n × c` Rectangular Upper Bound & Partially Shared Batch Theorem -/

abbrev Mat (r c : Nat) := Fin r → Fin c → Bool
abbrev RectDomN (n c : Nat) := Mat n n × Mat n c

def rectInputsN (n c : Nat) : Family (RectDomN n c) := fun f =>
  (∃ i j : Fin n, f = fun z => z.1 i j) ∨
  (∃ i : Fin n, ∃ j : Fin c, f = fun z => z.2 i j)

def rectOutputsN (n c : Nat) : Family (RectDomN n c) := fun f =>
  ∃ (i : Fin n) (j : Fin c),
    f = matVecEntry (fun r k z => z.1 r k) (fun k z => z.2 k j) i

private theorem joinColumnList {X : Type} {K : Family X} (n : Nat)
    (cols : List ((Fin n → Fin n → Signal X) × (Fin n → Signal X)))
    (hok : ∀ c ∈ cols,
      (∀ i j, Aff K (c.1 i j)) ∧
      (∀ i, Aff K (c.2 i)) ∧
      (∀ i j, i.val < j.val → Aff K (mul (c.1 i j) (c.1 j i)))) :
    Program (cols.length * (n * (n + 1) / 2)) K
      (fun f => ∃ c ∈ cols, ∃ i : Fin n, f = matVecEntry c.1 c.2 i) := by
  induction cols with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    exact .done (by rintro _ ⟨_, h, _⟩; cases h)
  | cons c cs ih =>
    obtain ⟨hA, hx, hP⟩ := hok c (.head _)
    have pHead := column_with_pregates n c.1 c.2 hA hx hP
    have pTail := ih (fun c' hc' => hok c' (.tail _ hc'))
    rw [List.length_cons, Nat.succ_mul]
    apply decode (CopyUpper.join pTail pHead)
    rintro f ⟨c', hc', i, rfl⟩
    rcases List.mem_cons.mp hc' with rfl | htail
    · exact .base _ (Or.inr ⟨i, rfl⟩)
    · exact .base _ (Or.inl ⟨c', htail, i, rfl⟩)

/-- **General Rectangular `⟨n, n, c⟩` Upper Bound:**
    Computing `A · B` (`n × n` by `n × c`) over `F_2` takes at most
    `n(n-1)/2 + c · n(n+1)/2` unrestricted Boolean AND gates. -/
theorem general_rect_upper (n c : Nat) :
    Program (n * (n - 1) / 2 + c * (n * (n + 1) / 2)) (rectInputsN n c) (rectOutputsN n c) := by
  let pregates : List (Signal (RectDomN n c) × Signal (RectDomN n c)) :=
    (upperPairs n).map (fun ij => (fun z => z.1 ij.1 ij.2, fun z => z.1 ij.2 ij.1))
  have hpre_len : pregates.length = n * (n - 1) / 2 := by
    simp [pregates, upperPairs_length]
  have hpre_ok : ∀ g ∈ pregates, Aff (rectInputsN n c) g.1 ∧ Aff (rectInputsN n c) g.2 := by
    intro g hg
    obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨.base _ (Or.inl ⟨i, j, rfl⟩), .base _ (Or.inl ⟨j, i, rfl⟩)⟩
  let K1 : Family (RectDomN n c) := fun f => rectInputsN n c f ∨ ∃ g ∈ pregates, f = mul g.1 g.2
  have pPre : Program (n * (n - 1) / 2) (rectInputsN n c) K1 := hpre_len ▸ addGateList pregates hpre_ok
  let cols : List ((Fin n → Fin n → Signal (RectDomN n c)) × (Fin n → Signal (RectDomN n c))) :=
    (List.finRange c).map (fun j => (fun r k z => z.1 r k, fun k z => z.2 k j))
  have hcols_len : cols.length = c := by simp [cols]
  have pCols0 : Program (cols.length * (n * (n + 1) / 2)) K1
      (fun f => ∃ col ∈ cols, ∃ i : Fin n, f = matVecEntry col.1 col.2 i) := by
    apply joinColumnList n cols
    intro col hcol
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hcol
    refine ⟨fun r k => .base _ (Or.inl (Or.inl ⟨r, k, rfl⟩)),
            fun k => .base _ (Or.inl (Or.inr ⟨k, j, rfl⟩)),
            fun r k hlt => .base _ (Or.inr ⟨_, List.mem_map.mpr ⟨(r, k), (upperPairs_mem r k).mpr hlt, rfl⟩, rfl⟩)⟩
  have hmul : cols.length * (n * (n + 1) / 2) = c * (n * (n + 1) / 2) := by rw [hcols_len]
  have pCols : Program (c * (n * (n + 1) / 2)) K1
      (fun f => ∃ col ∈ cols, ∃ i : Fin n, f = matVecEntry col.1 col.2 i) := hmul ▸ pCols0
  -- Chain `pPre` followed by `pCols`!
  have chain : ∀ {X : Type} {k1 k2 : Nat} {B M T : Family X},
      Program k1 B M → Program k2 M T → Program (k1 + k2) B T := by
    intro X k1 k2 B M T p1 p2
    induction p1 generalizing k2 T with
    | done dec =>
      rw [Nat.zero_add]
      exact decode (programPull p2 id (C := _) dec) (fun f hf => .base _ ⟨f, hf, rfl⟩)
    | @gate k1 B M u v hu hv rest ih =>
      rw [Nat.succ_add]
      exact .gate hu hv (ih p2)
  apply decode (chain pPre pCols)
  rintro _ ⟨i, j, rfl⟩
  exact .base _ ⟨(fun r k z => z.1 r k, fun k z => z.2 k j),
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, i, rfl⟩

/-- Promised domain of `s ≥ 1` binary `n × n` matrix products `(A_0 B_0, …, A_{s-1} B_{s-1})`
    where all left matrices share only the `n(n-1)/2` off-diagonal pair products
    `A_r(i, j) ∧ A_r(j, i) = A_0(i, j) ∧ A_0(j, i)` (`i < j`), while all individual
    entries (including all `n` diagonal entries!) may differ freely. -/
structure SharedPairBatchDom (n s : Nat) (hs : 1 ≤ s) where
  A : Fin s → Mat n n
  B : Fin s → Mat n n
  shared : ∀ (r : Fin s) (i j : Fin n), i.val < j.val →
    (A r i j && A r j i) = (A ⟨0, hs⟩ i j && A ⟨0, hs⟩ j i)

def sharedPairBatchInputs (n s : Nat) (hs : 1 ≤ s) : Family (SharedPairBatchDom n s hs) := fun f =>
  (∃ (r : Fin s) (i j : Fin n), f = fun z => z.A r i j) ∨
  (∃ (r : Fin s) (i j : Fin n), f = fun z => z.B r i j)

def sharedPairBatchOutputs (n s : Nat) (hs : 1 ≤ s) : Family (SharedPairBatchDom n s hs) := fun f =>
  ∃ (r : Fin s) (i j : Fin n),
    f = matVecEntry (fun p q z => z.A r p q) (fun q z => z.B r q j) i

/-- **General Partially Shared `n × n` Batch Upper Bound:**
    Computing `s ≥ 1` binary `n × n` matrix products sharing only the `n(n-1)/2` nonlinear
    off-diagonal pair products requires at most `n(n-1)/2 + s · n · (n(n+1)/2)` AND gates. -/
theorem general_shared_batch_upper (n s : Nat) (hs : 1 ≤ s) :
    Program (n * (n - 1) / 2 + (s * n) * (n * (n + 1) / 2))
      (sharedPairBatchInputs n s hs) (sharedPairBatchOutputs n s hs) := by
  let pregates : List (Signal (SharedPairBatchDom n s hs) × Signal (SharedPairBatchDom n s hs)) :=
    (upperPairs n).map (fun ij => (fun z => z.A ⟨0, hs⟩ ij.1 ij.2, fun z => z.A ⟨0, hs⟩ ij.2 ij.1))
  have hpre_len : pregates.length = n * (n - 1) / 2 := by
    simp [pregates, upperPairs_length]
  have hpre_ok : ∀ g ∈ pregates,
      Aff (sharedPairBatchInputs n s hs) g.1 ∧ Aff (sharedPairBatchInputs n s hs) g.2 := by
    intro g hg
    obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨.base _ (Or.inl ⟨⟨0, hs⟩, i, j, rfl⟩), .base _ (Or.inl ⟨⟨0, hs⟩, j, i, rfl⟩)⟩
  let K1 : Family (SharedPairBatchDom n s hs) :=
    fun f => sharedPairBatchInputs n s hs f ∨ ∃ g ∈ pregates, f = mul g.1 g.2
  have pPre : Program (n * (n - 1) / 2) (sharedPairBatchInputs n s hs) K1 :=
    hpre_len ▸ addGateList pregates hpre_ok
  let cols : List ((Fin n → Fin n → Signal (SharedPairBatchDom n s hs)) ×
                   (Fin n → Signal (SharedPairBatchDom n s hs))) :=
    (List.finRange s).flatMap (fun r =>
      (List.finRange n).map (fun j => (fun p q z => z.A r p q, fun q z => z.B r q j)))
  have hcols_len : cols.length = s * n := by
    have haux : ∀ (L : List (Fin s)),
        (L.flatMap (fun r => (List.finRange n).map (fun j : Fin n =>
          ((fun p q (z : SharedPairBatchDom n s hs) => z.A r p q),
           (fun q (z : SharedPairBatchDom n s hs) => z.B r q j))))).length = L.length * n := by
      intro L
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
                   List.length_cons, Nat.succ_mul, ih]
        omega
    simpa [cols] using haux (List.finRange s)
  have pCols0 : Program (cols.length * (n * (n + 1) / 2)) K1
      (fun f => ∃ col ∈ cols, ∃ i : Fin n, f = matVecEntry col.1 col.2 i) := by
    apply joinColumnList n cols
    intro col hcol
    obtain ⟨r, _, hj⟩ := List.mem_flatMap.mp hcol
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
    refine ⟨fun p q => .base _ (Or.inl (Or.inl ⟨r, p, q, rfl⟩)),
            fun q => .base _ (Or.inl (Or.inr ⟨r, q, j, rfl⟩)),
            fun p q hlt => ?_⟩
    have heq : mul (fun z : SharedPairBatchDom n s hs => z.A r p q) (fun z => z.A r q p) =
        mul (fun z : SharedPairBatchDom n s hs => z.A ⟨0, hs⟩ p q) (fun z => z.A ⟨0, hs⟩ q p) :=
      funext (fun z => z.shared r p q hlt)
    rw [heq]
    exact .base _ (Or.inr ⟨_, List.mem_map.mpr ⟨(p, q), (upperPairs_mem p q).mpr hlt, rfl⟩, rfl⟩)
  have hmul : cols.length * (n * (n + 1) / 2) = (s * n) * (n * (n + 1) / 2) := by rw [hcols_len]
  have pCols : Program ((s * n) * (n * (n + 1) / 2)) K1
      (fun f => ∃ col ∈ cols, ∃ i : Fin n, f = matVecEntry col.1 col.2 i) := hmul ▸ pCols0
  have chain : ∀ {X : Type} {k1 k2 : Nat} {B M T : Family X},
      Program k1 B M → Program k2 M T → Program (k1 + k2) B T := by
    intro X k1 k2 B M T p1 p2
    induction p1 generalizing k2 T with
    | done dec =>
      rw [Nat.zero_add]
      exact decode (programPull p2 id (C := _) dec) (fun f hf => .base _ ⟨f, hf, rfl⟩)
    | @gate k1 B M u v hu hv rest ih =>
      rw [Nat.succ_add]
      exact .gate hu hv (ih p2)
  apply decode (chain pPre pCols)
  rintro _ ⟨r, i, j, rfl⟩
  exact .base _ ⟨(fun p q z => z.A r p q, fun q z => z.B r q j),
    List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩,
    i, rfl⟩

/-! ### 5. Headline Concrete Instantiations (`n = 3` and `n = 4`) -/

/-- **21-AND unrestricted Boolean circuit for `3 × 3` binary matrix multiplication over `F_2`:**
    Strictly beats Laderman's bilinear rank 23 by 2 AND gates. -/
theorem three_by_three_upper_21 :
    Program 21 (rectInputsN 3 3) (rectOutputsN 3 3) :=
  general_rect_upper 3 3

/-- **`18s + 3` partially shared `3 × 3` batch upper bound (all `s ≥ 1`):**
    Sharing only the 3 quadratic bits `(a_{12} a_{21}, a_{13} a_{31}, a_{23} a_{32})` across `s`
    left matrices beats `21s` by `3(s - 1)` gates and Laderman's `23s` by `5s - 3` gates. -/
theorem three_by_three_batch_upper (s : Nat) (hs : 1 ≤ s) :
    Program (18 * s + 3) (sharedPairBatchInputs 3 s hs) (sharedPairBatchOutputs 3 s hs) := by
  have h := general_shared_batch_upper 3 s hs
  have heq : 3 * (3 - 1) / 2 + s * 3 * (3 * (3 + 1) / 2) = 18 * s + 3 := by omega
  rwa [heq] at h

/-- **46-AND unrestricted Boolean circuit for `4 × 4` binary matrix multiplication over `F_2`:**
    Strictly beats AlphaTensor's 47 bilinear rank over `F_2` by 1 gate and Strassen's `7^2 = 49` by 3 gates. -/
theorem four_by_four_upper_46 :
    Program 46 (rectInputsN 4 4) (rectOutputsN 4 4) :=
  general_rect_upper 4 4

/-- **`40s + 6` partially shared `4 × 4` batch upper bound (all `s ≥ 1`):**
    Sharing only the 6 quadratic bits `a_{ij} a_{ji}` (`i < j`) across `s` left matrices
    beats `46s` by `6(s - 1)` gates and `47s` by `7s - 6` gates. -/
theorem four_by_four_batch_upper (s : Nat) (hs : 1 ≤ s) :
    Program (40 * s + 6) (sharedPairBatchInputs 4 s hs) (sharedPairBatchOutputs 4 s hs) := by
  have h := general_shared_batch_upper 4 s hs
  have heq : 4 * (4 - 1) / 2 + s * 4 * (4 * (4 + 1) / 2) = 40 * s + 6 := by omega
  rwa [heq] at h

#print axioms column_with_pregates
#print axioms general_rect_upper
#print axioms general_shared_batch_upper
#print axioms three_by_three_upper_21
#print axioms three_by_three_batch_upper
#print axioms four_by_four_upper_46
#print axioms four_by_four_batch_upper

end BeyondStrassen.GeneralSharingUpper
