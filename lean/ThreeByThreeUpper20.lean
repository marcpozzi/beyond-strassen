import GeneralSharingUpper

/-! # Anchored-Winograd Rectangular Upper Bounds & Zero-Pregate 21-AND 3×3 Circuit

    Pure-kernel Lean 4 formalization (zero `sorry`, zero `native_decide`, standard axioms
    `[propext, Classical.choice, Quot.sound]` only) of two new unrestricted Boolean XOR–AND
    circuit discoveries over `F_2`:

    1. **The Anchored-Winograd Rectangular Theorem (`anchored_winograd_n2p`, `anchored_winograd_n_2r_p`):**
       For every `n ≥ 0`, `p ≥ 1`, multiplying an `n × 2` matrix `A` by a `2 × p` matrix `B`
       over `F_2` requires at most `n * p + n + p - 1` AND gates:
         - `p - 1` anchored `B`-column pregates: `P_j = (B_{0,j} ⊕ B_{0,0}) ∧ B_{1,j}` (`j ≥ 1`)
         - `n * (p + 1)` row gates: for each row `i`,
             `G_{i,0} = A_{i,0} ∧ (A_{i,1} ⊕ B_{0,0})`,
             `H_{i,0} = A_{i,1} ∧ (A_{i,0} ⊕ B_{1,0})`,
             `M_{i,j} = (A_{i,0} ⊕ B_{1,j}) ∧ (A_{i,1} ⊕ B_{0,j} ⊕ B_{0,0})` (`j ≥ 1`),
         giving exact `F_2` identities
             `(A · B)_{i,0} = G_{i,0} ⊕ H_{i,0}`,
             `(A · B)_{i,j} = M_{i,j} ⊕ G_{i,0} ⊕ P_j` (`j ≥ 1`).
       Summing `r` independent inner `2`-slices yields `MC(⟨n, 2r, p⟩) ≤ r · (np + n + p - 1)`.
       Concrete record-breaking corollaries (strictly beating bilinear rank, Winograd's
       `np + n + p`, and `GeneralSharingUpper`'s restricted bounds):
         - `three_two_three_upper_14`: `MC(⟨3, 2, 3⟩) ≤ 14` (beats Hopcroft–Kerr bilinear 15 & Winograd 15)
         - `four_two_four_upper_23`:   `MC(⟨4, 2, 4⟩) ≤ 23` (beats F_2 bilinear 26, GSU split 26, Winograd 24)
         - `three_four_three_upper_28`: `MC(⟨3, 4, 3⟩) ≤ 28` (beats GSU(4) restriction 30 & Winograd 30)
         - `five_two_five_upper_34`:   `MC(⟨5, 2, 5⟩) ≤ 34` (beats Winograd 35)
       And for `s ≥ 1` partially shared `⟨n, 2r, p⟩` batches sharing only the `r(p - 1)`
       anchored `B`-column bits: `MC ≤ r(p - 1) + s · r n (p + 1)`.

    2. **Zero-Pregate 21-AND 3×3 Circuit (`three_by_three_upper_21_zero_pregate`):**
       Pure-kernel algebraic verification of a brand-new 21-AND unrestricted circuit for
       binary `3 × 3` matrix multiplication (`Program 21 (rectInputsN 3 3) (rectOutputsN 3 3)`)
       discovered by alternating-bivector flip-graph search. Unlike `GeneralSharingUpper`'s
       21-gate circuit (3 pure `A×A` pregates, 9 semi-`B`, 9 mixed), this circuit has
       **zero** pure `A×A` gates and **zero** pure `B×B` gates (`zero_pregate_no_pure_AA_or_BB`),
       proving it lies outside the `GL_3(F_2)^3 ⋊ Z_2` orbit of `GeneralSharingUpper`. -/
namespace BeyondStrassen.ThreeByThreeUpper20
open BeyondStrassen.Restriction
open BeyondStrassen.GeneralSharingUpper

/-! ### 1. General Rectangular `⟨n, m, p⟩` Matrix Multiplication Interface -/

abbrev GenRectDom (n m p : Nat) := Mat n m × Mat m p

def genRectInputs (n m p : Nat) : Family (GenRectDom n m p) := fun f =>
  (∃ (i : Fin n) (k : Fin m), f = fun z => z.1 i k) ∨
  (∃ (k : Fin m) (j : Fin p), f = fun z => z.2 k j)

def genMatEntry {X : Type} {n m p : Nat}
    (A : Fin n → Fin m → Signal X) (B : Fin m → Fin p → Signal X)
    (i : Fin n) (j : Fin p) : Signal X :=
  xorList ((List.finRange m).map (fun k => mul (A i k) (B k j)))

def genRectOutputs (n m p : Nat) : Family (GenRectDom n m p) := fun f =>
  ∃ (i : Fin n) (j : Fin p),
    f = genMatEntry (fun r k z => z.1 r k) (fun k c z => z.2 k c) i j

theorem genRectInputs_eq_rectInputsN (n c : Nat) :
    genRectInputs n n c = rectInputsN n c := rfl

theorem genRectOutputs_eq_rectOutputsN (n c : Nat) :
    genRectOutputs n n c = rectOutputsN n c := rfl

/-! ### 2. Generic Gate-Batch and Program-Chaining Helpers -/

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

private theorem chainProgram {X : Type} {k1 k2 : Nat} {B M T : Family X}
    (p1 : Program k1 B M) (p2 : Program k2 M T) : Program (k1 + k2) B T := by
  induction p1 generalizing k2 T with
  | done dec =>
    rw [Nat.zero_add]
    exact decode (programPull p2 id (C := _) dec) (fun f hf => .base _ ⟨f, hf, rfl⟩)
  | @gate k1 B M u v hu hv rest ih =>
    rw [Nat.succ_add]
    exact .gate hu hv (ih p2)

private theorem xorList_eval {X : Type} (L : List (Signal X)) (z : X) :
    xorList L z = L.foldr (fun f acc => xor (f z) acc) false := by
  induction L with
  | nil => rfl
  | cons f fs ih =>
    change xor (f z) (xorList fs z) = xor (f z) (fs.foldr (fun g acc => xor (g z) acc) false)
    rw [ih]

private theorem xor_foldr_map {α β : Type} (L : List α) (g : α → β) (f : β → Bool) :
    (L.map g).foldr (fun b acc => xor (f b) acc) false =
      L.foldr (fun a acc => xor (f (g a)) acc) false := by
  induction L with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.foldr_cons, ih]

private theorem xor_foldr_append {α : Type} (L1 L2 : List α) (f : α → Bool) :
    (L1 ++ L2).foldr (fun a acc => xor (f a) acc) false =
      xor (L1.foldr (fun a acc => xor (f a) acc) false)
          (L2.foldr (fun a acc => xor (f a) acc) false) := by
  induction L1 with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append, List.foldr_cons, ih]
    generalize as.foldr (fun b acc => xor (f b) acc) false = r1
    generalize L2.foldr (fun b acc => xor (f b) acc) false = r2
    cases f a <;> cases r1 <;> cases r2 <;> rfl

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

private theorem xor_foldr_and_left {α : Type} (L : List α) (x : Bool) (f : α → Bool) :
    L.foldr (fun a acc => xor (x && f a) acc) false =
      (x && L.foldr (fun a acc => xor (f a) acc) false) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldr_cons, ih]
    generalize as.foldr (fun b acc => xor (f b) acc) false = r
    cases x <;> cases f a <;> cases r <;> rfl

private theorem xor_foldr_and_right {α : Type} (L : List α) (f : α → Bool) (x : Bool) :
    L.foldr (fun a acc => xor (f a && x) acc) false =
      (L.foldr (fun a acc => xor (f a) acc) false && x) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldr_cons, ih]
    generalize as.foldr (fun b acc => xor (f b) acc) false = r
    cases f a <;> cases x <;> cases r <;> rfl

private theorem aff_xorList {X : Type} {B : Family X} :
    ∀ {L : List (Signal X)}, (∀ f ∈ L, Aff B f) → Aff B (xorList L)
  | [], _ => .konst false
  | f :: _fs, h => .add (h f (.head _)) (aff_xorList (fun g hg => h g (.tail _ hg)))

/-! ### 3. The Anchored-Winograd General Rectangular Theorem (`⟨n, 2, p⟩` & `⟨n, 2r, p⟩`) -/

private theorem anchored_col0_id (u v x0 y0 : Bool) :
    xor (u && xor v x0) (v && xor u y0) = xor (u && x0) (v && y0) := by
  cases u <;> cases v <;> cases x0 <;> cases y0 <;> rfl

private theorem anchored_colj_id (u v x0 xj yj : Bool) :
    xor (xor ((xor u yj) && (xor v (xor xj x0))) (u && xor v x0)) ((xor xj x0) && yj) =
      xor (u && xj) (v && yj) := by
  cases u <;> cases v <;> cases x0 <;> cases xj <;> cases yj <;> rfl

private def nonZeroCols (p : Nat) : List (Fin p) :=
  (List.finRange p).filter (fun j => decide (0 < j.val))

private theorem nonZeroCols_mem {p : Nat} (j : Fin p) :
    j ∈ nonZeroCols p ↔ 0 < j.val := by
  simp [nonZeroCols, List.mem_filter, List.mem_finRange]

private theorem nonZeroCols_length (p : Nat) : (nonZeroCols p).length = p - 1 := by
  cases p with
  | zero => rfl
  | succ m =>
    unfold nonZeroCols
    rw [List.finRange_succ, List.filter_cons, List.filter_map]
    simp only [Fin.val_zero, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
               List.length_map, Nat.add_sub_cancel]
    have hall : (List.finRange m).filter ((fun j : Fin (m + 1) => decide (0 < j.val)) ∘ Fin.succ) =
        List.finRange m := by
      apply List.filter_eq_self.mpr
      intro j _; simp [Function.comp]
    rw [hall, List.length_finRange]

/-- **Anchored-Winograd Core Slice Theorem:**
    Given affine access to an `n × 2` matrix `A`, a `2 × p` matrix `B` (`p ≥ 1`),
    and the `p - 1` anchored `B`-column pregates `(B_{0,j} ⊕ B_{0,0}) ∧ B_{1,j}` (`j ≥ 1`),
    computing all `n * p` entries of `A · B` takes `n * (p + 1)` AND gates. -/
theorem slice2_with_pregates {X : Type} {K : Family X} (n p : Nat) (hp : 1 ≤ p)
    (A : Fin n → Fin 2 → Signal X) (B : Fin 2 → Fin p → Signal X)
    (hA : ∀ i k, Aff K (A i k))
    (hB : ∀ k j, Aff K (B k j))
    (hP : ∀ j : Fin p, 0 < j.val →
      Aff K (mul (plus (B ⟨0, by decide⟩ j) (B ⟨0, by decide⟩ ⟨0, hp⟩)) (B ⟨1, by decide⟩ j))) :
    Program (n * (p + 1)) K (fun f => ∃ (i : Fin n) (j : Fin p), f = genMatEntry A B i j) := by
  let j0 : Fin p := ⟨0, hp⟩
  let rowGates (i : Fin n) : List (Signal X × Signal X) :=
    (A i ⟨0, by decide⟩, plus (A i ⟨1, by decide⟩) (B ⟨0, by decide⟩ j0)) ::
    (A i ⟨1, by decide⟩, plus (A i ⟨0, by decide⟩) (B ⟨1, by decide⟩ j0)) ::
    (nonZeroCols p).map (fun j =>
      (plus (A i ⟨0, by decide⟩) (B ⟨1, by decide⟩ j),
       plus (A i ⟨1, by decide⟩) (plus (B ⟨0, by decide⟩ j) (B ⟨0, by decide⟩ j0))))
  let allGates : List (Signal X × Signal X) := (List.finRange n).flatMap rowGates
  have hrow_len : ∀ i : Fin n, (rowGates i).length = p + 1 := by
    intro i
    simp only [rowGates, List.length_cons, List.length_map, nonZeroCols_length]
    omega
  have hall_len : allGates.length = n * (p + 1) := by
    have haux : ∀ (L : List (Fin n)), (L.flatMap rowGates).length = L.length * (p + 1) := by
      intro L
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append, hrow_len, ih, List.length_cons, Nat.succ_mul]
        omega
    simpa [allGates] using haux (List.finRange n)
  have hok : ∀ g ∈ allGates, Aff K g.1 ∧ Aff K g.2 := by
    intro g hg
    obtain ⟨i, _, hmem⟩ := List.mem_flatMap.mp hg
    simp only [rowGates, List.mem_cons, List.mem_map] at hmem
    rcases hmem with rfl | rfl | ⟨j, _, rfl⟩
    · exact ⟨hA i ⟨0, by decide⟩, .add (hA i ⟨1, by decide⟩) (hB ⟨0, by decide⟩ j0)⟩
    · exact ⟨hA i ⟨1, by decide⟩, .add (hA i ⟨0, by decide⟩) (hB ⟨1, by decide⟩ j0)⟩
    · exact ⟨.add (hA i ⟨0, by decide⟩) (hB ⟨1, by decide⟩ j),
             .add (hA i ⟨1, by decide⟩) (.add (hB ⟨0, by decide⟩ j) (hB ⟨0, by decide⟩ j0))⟩
  have prog := hall_len ▸ addGateList allGates hok
  let W := fun f => K f ∨ ∃ g ∈ allGates, f = mul g.1 g.2
  have affK : ∀ {f}, Aff K f → Aff W f :=
    fun hf => affPull (i := id) (fun g hg => .base g (Or.inl hg)) hf
  apply decode prog
  rintro _ ⟨i, j, rfl⟩
  have hGi0 : Aff W (mul (A i ⟨0, by decide⟩) (plus (A i ⟨1, by decide⟩) (B ⟨0, by decide⟩ j0))) := by
    refine .base _ (Or.inr ⟨(A i ⟨0, by decide⟩, plus (A i ⟨1, by decide⟩) (B ⟨0, by decide⟩ j0)),
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩, rfl⟩)
    simp [rowGates]
  by_cases hj0 : j.val = 0
  · have hjeq : j = j0 := Fin.ext hj0
    subst hjeq
    have hHi0 : Aff W (mul (A i ⟨1, by decide⟩) (plus (A i ⟨0, by decide⟩) (B ⟨1, by decide⟩ j0))) := by
      refine .base _ (Or.inr ⟨(A i ⟨1, by decide⟩, plus (A i ⟨0, by decide⟩) (B ⟨1, by decide⟩ j0)),
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩, rfl⟩)
      simp [rowGates]
    have heq : genMatEntry A B i j0 =
        plus (mul (A i ⟨0, by decide⟩) (plus (A i ⟨1, by decide⟩) (B ⟨0, by decide⟩ j0)))
             (mul (A i ⟨1, by decide⟩) (plus (A i ⟨0, by decide⟩) (B ⟨1, by decide⟩ j0))) := by
      funext z
      simp only [genMatEntry, xorList, plus, mul, List.finRange_succ, List.finRange_zero,
                 List.map_cons, List.map_nil, Bool.xor_false]
      exact (anchored_col0_id (A i ⟨0, by decide⟩ z) (A i ⟨1, by decide⟩ z)
               (B ⟨0, by decide⟩ j0 z) (B ⟨1, by decide⟩ j0 z)).symm
    rw [heq]
    exact .add hGi0 hHi0
  · have hjpos : 0 < j.val := by omega
    have hMij : Aff W (mul (plus (A i ⟨0, by decide⟩) (B ⟨1, by decide⟩ j))
                           (plus (A i ⟨1, by decide⟩) (plus (B ⟨0, by decide⟩ j) (B ⟨0, by decide⟩ j0)))) := by
      refine .base _ (Or.inr ⟨(plus (A i ⟨0, by decide⟩) (B ⟨1, by decide⟩ j),
                               plus (A i ⟨1, by decide⟩) (plus (B ⟨0, by decide⟩ j) (B ⟨0, by decide⟩ j0))),
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩, rfl⟩)
      simp only [rowGates, List.mem_cons, List.mem_map]
      right; right
      exact ⟨j, (nonZeroCols_mem j).mpr hjpos, rfl⟩
    have heq : genMatEntry A B i j =
        plus (plus (mul (plus (A i ⟨0, by decide⟩) (B ⟨1, by decide⟩ j))
                        (plus (A i ⟨1, by decide⟩) (plus (B ⟨0, by decide⟩ j) (B ⟨0, by decide⟩ j0))))
                   (mul (A i ⟨0, by decide⟩) (plus (A i ⟨1, by decide⟩) (B ⟨0, by decide⟩ j0))))
             (mul (plus (B ⟨0, by decide⟩ j) (B ⟨0, by decide⟩ j0)) (B ⟨1, by decide⟩ j)) := by
      funext z
      simp only [genMatEntry, xorList, plus, mul, List.finRange_succ, List.finRange_zero,
                 List.map_cons, List.map_nil, Bool.xor_false]
      exact (anchored_colj_id (A i ⟨0, by decide⟩ z) (A i ⟨1, by decide⟩ z)
               (B ⟨0, by decide⟩ j0 z) (B ⟨0, by decide⟩ j z) (B ⟨1, by decide⟩ j z)).symm
    rw [heq]
    exact .add (.add hMij hGi0) (affK (hP j hjpos))

/-- **Anchored-Winograd `⟨n, 2, p⟩` Upper Bound (all `n ≥ 0`, `p ≥ 1`):**
    Multiplying an `n × 2` matrix by a `2 × p` matrix over `F_2` takes at most
    `n * p + n + p - 1` unrestricted Boolean AND gates. -/
theorem anchored_winograd_n2p (n p : Nat) (hp : 1 ≤ p) :
    Program (n * p + n + p - 1) (genRectInputs n 2 p) (genRectOutputs n 2 p) := by
  let j0 : Fin p := ⟨0, hp⟩
  let pregates : List (Signal (GenRectDom n 2 p) × Signal (GenRectDom n 2 p)) :=
    (nonZeroCols p).map (fun j =>
      (plus (fun z => z.2 ⟨0, by decide⟩ j) (fun z => z.2 ⟨0, by decide⟩ j0),
       fun z => z.2 ⟨1, by decide⟩ j))
  have hpre_len : pregates.length = p - 1 := by simp [pregates, nonZeroCols_length]
  have hpre_ok : ∀ g ∈ pregates, Aff (genRectInputs n 2 p) g.1 ∧ Aff (genRectInputs n 2 p) g.2 := by
    intro g hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨.add (.base _ (Or.inr ⟨⟨0, by decide⟩, j, rfl⟩))
                (.base _ (Or.inr ⟨⟨0, by decide⟩, j0, rfl⟩)),
           .base _ (Or.inr ⟨⟨1, by decide⟩, j, rfl⟩)⟩
  let K1 : Family (GenRectDom n 2 p) :=
    fun f => genRectInputs n 2 p f ∨ ∃ g ∈ pregates, f = mul g.1 g.2
  have pPre : Program (p - 1) (genRectInputs n 2 p) K1 := hpre_len ▸ addGateList pregates hpre_ok
  have pBody : Program (n * (p + 1)) K1 (genRectOutputs n 2 p) :=
    slice2_with_pregates (K := K1) n p hp
      (fun r k (z : GenRectDom n 2 p) => z.1 r k) (fun k c (z : GenRectDom n 2 p) => z.2 k c)
      (fun r k => .base _ (Or.inl (Or.inl ⟨r, k, rfl⟩)))
      (fun k c => .base _ (Or.inl (Or.inr ⟨k, c, rfl⟩)))
      (fun j hj => .base _ (Or.inr ⟨(plus (fun z : GenRectDom n 2 p => z.2 ⟨0, by decide⟩ j)
                                          (fun z => z.2 ⟨0, by decide⟩ j0),
                                     fun z => z.2 ⟨1, by decide⟩ j),
        List.mem_map.mpr ⟨j, (nonZeroCols_mem j).mpr hj, rfl⟩, rfl⟩))
  have hcount : (p - 1) + n * (p + 1) = n * p + n + p - 1 := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  exact hcount ▸ chainProgram pPre pBody

/-- Sum of `r` independent `2`-wide slices equals `genMatEntry` for inner dimension `2 * r`. -/
private theorem genMatEntry_even_split {X : Type} {n r p : Nat}
    (A : Fin n → Fin (2 * r) → Signal X) (B : Fin (2 * r) → Fin p → Signal X)
    (i : Fin n) (j : Fin p) :
    genMatEntry A B i j =
      xorList ((List.finRange r).map (fun q =>
        genMatEntry (fun i' (b : Fin 2) => A i' ⟨2 * q.val + b.val, by omega⟩)
                    (fun (b : Fin 2) j' => B ⟨2 * q.val + b.val, by omega⟩ j') i j)) := by
  funext z
  simp only [genMatEntry, xorList_eval, xor_foldr_map, mul]
  have haux : ∀ (m : Nat) (F : Fin (2 * m) → Bool),
      (List.finRange (2 * m)).foldr (fun k acc => xor (F k) acc) false =
      (List.finRange m).foldr (fun q acc =>
        xor (xor (F ⟨2 * q.val, by omega⟩) (xor (F ⟨2 * q.val + 1, by omega⟩) false)) acc) false := by
    intro m
    induction m with
    | zero => intro F; rfl
    | succ m ih =>
      intro F
      have hcast :
          (List.finRange (2 * (m + 1))).foldr (fun x acc => xor (F x) acc) false =
          xor (F ⟨0, by omega⟩) (xor (F ⟨1, by omega⟩)
            ((List.finRange (2 * m)).foldr (fun y acc => xor (F ⟨y.val + 2, by omega⟩) acc) false)) := by
        have hstep : ∀ (t : Nat) (G : Fin (t + 2) → Bool),
            (List.finRange (t + 2)).foldr (fun x acc => xor (G x) acc) false =
            xor (G ⟨0, by omega⟩) (xor (G ⟨1, by omega⟩)
              ((List.finRange t).foldr (fun y acc => xor (G ⟨y.val + 2, by omega⟩) acc) false)) := by
          intro t G
          rw [List.finRange_succ, List.foldr_cons, xor_foldr_map]
          rw [List.finRange_succ, List.foldr_cons, xor_foldr_map]
          rfl
        have hEq : 2 * (m + 1) = 2 * m + 2 := by omega
        cases hEq
        exact hstep (2 * m) F
      rw [hcast]
      rw [List.finRange_succ, List.foldr_cons, xor_foldr_map]
      simp only [Fin.val_zero, Fin.val_succ, Nat.mul_zero, Nat.zero_add, Bool.xor_false]
      have ih' := ih (fun y => F ⟨y.val + 2, by omega⟩)
      rw [ih']
      have hcongr : ∀ (L : List (Fin m)),
          L.foldr (fun q acc =>
            xor (xor (F ⟨2 * q.val + 2, by omega⟩) (xor (F ⟨2 * q.val + 1 + 2, by omega⟩) false)) acc) false =
          L.foldr (fun q acc =>
            xor (xor (F ⟨2 * (q.val + 1), by omega⟩) (F ⟨2 * (q.val + 1) + 1, by omega⟩)) acc) false := by
        intro L
        induction L with
        | nil => rfl
        | cons a as ihl =>
          rw [List.foldr_cons, List.foldr_cons, ihl, Bool.xor_false]
          have h1 : (⟨2 * a.val + 2, by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * (a.val + 1), by omega⟩ := by
            ext; dsimp only; omega
          have h2' : (⟨2 * a.val + 1 + 2, by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * (a.val + 1) + 1, by omega⟩ := by
            ext; dsimp only; omega
          rw [h1, h2']
      rw [hcongr]
      generalize (List.finRange m).foldr (fun q acc =>
        xor (xor (F ⟨2 * (q.val + 1), by omega⟩) (F ⟨2 * (q.val + 1) + 1, by omega⟩)) acc) false = R
      cases F ⟨0, by omega⟩ <;> cases F ⟨1, by omega⟩ <;> cases R <;> rfl
  have h := haux r (fun k => A i k z && B k j z)
  rw [h]
  refine congrArg (fun g => (List.finRange r).foldr g false) ?_
  funext q acc
  simp only [List.finRange_succ, List.finRange_zero, List.foldr_cons]
  rfl

/-- **Anchored-Winograd `⟨n, 2r, p⟩` General Upper Bound (all `n, r ≥ 0`, `p ≥ 1`):**
    Multiplying an `n × (2r)` matrix by a `(2r) × p` matrix over `F_2` takes at most
    `r * (n * p + n + p - 1)` unrestricted Boolean AND gates. -/
theorem anchored_winograd_n_2r_p (n r p : Nat) (hp : 1 ≤ p) :
    Program (r * (n * p + n + p - 1)) (genRectInputs n (2 * r) p) (genRectOutputs n (2 * r) p) := by
  let sliceOut (q : Fin r) : Family (GenRectDom n (2 * r) p) :=
    fun f => ∃ (i : Fin n) (j : Fin p),
      f = genMatEntry (fun i' (b : Fin 2) z => z.1 i' ⟨2 * q.val + b.val, by omega⟩)
                      (fun (b : Fin 2) j' z => z.2 ⟨2 * q.val + b.val, by omega⟩ j') i j
  have hslice : ∀ q : Fin r,
      Program (n * p + n + p - 1) (genRectInputs n (2 * r) p) (sliceOut q) := by
    intro q
    let proj : GenRectDom n (2 * r) p → GenRectDom n 2 p :=
      fun z => (fun i b => z.1 i ⟨2 * q.val + b.val, by omega⟩,
                fun b j => z.2 ⟨2 * q.val + b.val, by omega⟩ j)
    have hp1 := programPull (anchored_winograd_n2p n p hp) proj (C := genRectInputs n (2 * r) p) (by
      rintro _ (⟨i, b, rfl⟩ | ⟨b, j, rfl⟩)
      · exact .base _ (Or.inl ⟨i, ⟨2 * q.val + b.val, by omega⟩, rfl⟩)
      · exact .base _ (Or.inr ⟨⟨2 * q.val + b.val, by omega⟩, j, rfl⟩))
    apply decode hp1
    rintro _ ⟨i, j, rfl⟩
    exact .base _ ⟨_, ⟨i, j, rfl⟩, rfl⟩
  have hjoinList : ∀ (L : List (Fin r)),
      Program (L.length * (n * p + n + p - 1)) (genRectInputs n (2 * r) p)
        (fun f => ∃ q ∈ L, sliceOut q f) := by
    intro L
    induction L with
    | nil =>
      simp only [List.length_nil, Nat.zero_mul]
      exact .done (by rintro _ ⟨_, h, _⟩; cases h)
    | cons q qs ih =>
      have hmul : qs.length * (n * p + n + p - 1) + (n * p + n + p - 1) =
          (q :: qs).length * (n * p + n + p - 1) := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      refine hmul ▸ decode (CopyUpper.join ih (hslice q)) ?_
      rintro f ⟨q', hq', hf⟩
      rcases List.mem_cons.mp hq' with rfl | htl
      · exact .base _ (Or.inr hf)
      · exact .base _ (Or.inl ⟨q', htl, hf⟩)
  have hfull : Program (r * (n * p + n + p - 1)) (genRectInputs n (2 * r) p)
      (fun f => ∃ q : Fin r, sliceOut q f) := by
    have h0 := hjoinList (List.finRange r)
    rw [List.length_finRange] at h0
    apply decode h0
    rintro f ⟨q, hf⟩
    exact .base _ ⟨q, List.mem_finRange q, hf⟩
  apply decode hfull
  rintro _ ⟨i, j, rfl⟩
  rw [genMatEntry_even_split]
  apply aff_xorList
  intro f hf
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hf
  exact .base _ ⟨q, i, j, rfl⟩

/-! ### 4. Partially Shared Anchored-Winograd Batch Theorem (`r(p - 1) + s · r n (p + 1)`) -/

/-- Domain of `s ≥ 1` binary `⟨n, 2r, p⟩` products sharing only the `r(p - 1)` anchored
    quadratic `B`-column bits `(B_{2q,j} ⊕ B_{2q,0}) ∧ B_{2q+1,j}` (`j ≥ 1`). -/
structure SharedAnchoredBatchDom (n r p s : Nat) (hp : 1 ≤ p) (hs : 1 ≤ s) where
  A : Fin s → Mat n (2 * r)
  B : Fin s → Mat (2 * r) p
  shared : ∀ (t : Fin s) (q : Fin r) (j : Fin p), 0 < j.val →
    (xor (B t ⟨2 * q.val, by omega⟩ j) (B t ⟨2 * q.val, by omega⟩ ⟨0, hp⟩) &&
      B t ⟨2 * q.val + 1, by omega⟩ j) =
    (xor (B ⟨0, hs⟩ ⟨2 * q.val, by omega⟩ j) (B ⟨0, hs⟩ ⟨2 * q.val, by omega⟩ ⟨0, hp⟩) &&
      B ⟨0, hs⟩ ⟨2 * q.val + 1, by omega⟩ j)

def sharedAnchoredInputs (n r p s : Nat) (hp : 1 ≤ p) (hs : 1 ≤ s) :
    Family (SharedAnchoredBatchDom n r p s hp hs) := fun f =>
  (∃ (t : Fin s) (i : Fin n) (k : Fin (2 * r)), f = fun z => z.A t i k) ∨
  (∃ (t : Fin s) (k : Fin (2 * r)) (j : Fin p), f = fun z => z.B t k j)

def sharedAnchoredOutputs (n r p s : Nat) (hp : 1 ≤ p) (hs : 1 ≤ s) :
    Family (SharedAnchoredBatchDom n r p s hp hs) := fun f =>
  ∃ (t : Fin s) (i : Fin n) (j : Fin p),
    f = genMatEntry (fun i' k' z => z.A t i' k') (fun k' j' z => z.B t k' j') i j

/-- **Anchored-Winograd Shared-Batch Upper Bound:**
    `s ≥ 1` binary `⟨n, 2r, p⟩` products sharing only the `r(p - 1)` anchored `B`-column
    bits take at most `r * (p - 1) + s * (r * n * (p + 1))` AND gates. -/
theorem anchored_winograd_shared_batch (n r p s : Nat) (hp : 1 ≤ p) (hs : 1 ≤ s) :
    Program (r * (p - 1) + s * (r * n * (p + 1)))
      (sharedAnchoredInputs n r p s hp hs) (sharedAnchoredOutputs n r p s hp hs) := by
  let j0 : Fin p := ⟨0, hp⟩
  let t0 : Fin s := ⟨0, hs⟩
  let slicePregates (q : Fin r) :
      List (Signal (SharedAnchoredBatchDom n r p s hp hs) ×
            Signal (SharedAnchoredBatchDom n r p s hp hs)) :=
    (nonZeroCols p).map (fun j =>
      (plus (fun z : SharedAnchoredBatchDom n r p s hp hs => z.B t0 ⟨2 * q.val, by omega⟩ j)
            (fun z : SharedAnchoredBatchDom n r p s hp hs => z.B t0 ⟨2 * q.val, by omega⟩ j0),
       fun z : SharedAnchoredBatchDom n r p s hp hs => z.B t0 ⟨2 * q.val + 1, by omega⟩ j))
  let pregates := (List.finRange r).flatMap slicePregates
  have hpre_len : pregates.length = r * (p - 1) := by
    have haux : ∀ (L : List (Fin r)), (L.flatMap slicePregates).length = L.length * (p - 1) := by
      intro L
      induction L with
      | nil => simp
      | cons a as ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]
        simp only [slicePregates, List.length_map, nonZeroCols_length]
        omega
    simpa [pregates] using haux (List.finRange r)
  have hpre_ok : ∀ g ∈ pregates,
      Aff (sharedAnchoredInputs n r p s hp hs) g.1 ∧ Aff (sharedAnchoredInputs n r p s hp hs) g.2 := by
    intro g hg
    obtain ⟨q, _, hj⟩ := List.mem_flatMap.mp hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
    exact ⟨.add (.base _ (Or.inr ⟨t0, ⟨2 * q.val, by omega⟩, j, rfl⟩))
                (.base _ (Or.inr ⟨t0, ⟨2 * q.val, by omega⟩, j0, rfl⟩)),
           .base _ (Or.inr ⟨t0, ⟨2 * q.val + 1, by omega⟩, j, rfl⟩)⟩
  let K1 : Family (SharedAnchoredBatchDom n r p s hp hs) :=
    fun f => sharedAnchoredInputs n r p s hp hs f ∨ ∃ g ∈ pregates, f = mul g.1 g.2
  have pPre : Program (r * (p - 1)) (sharedAnchoredInputs n r p s hp hs) K1 :=
    hpre_len ▸ addGateList pregates hpre_ok
  let slices : List (Fin s × Fin r) :=
    (List.finRange s).flatMap (fun t => (List.finRange r).map (fun q => (t, q)))
  have hslices_len : slices.length = s * r := by
    have haux : ∀ (L : List (Fin s)),
        (L.flatMap (fun t => (List.finRange r).map (fun q => (t, q)))).length = L.length * r := by
      intro L
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
                   ih, List.length_cons, Nat.succ_mul]
        omega
    simpa [slices] using haux (List.finRange s)
  let sliceOut (tq : Fin s × Fin r) : Family (SharedAnchoredBatchDom n r p s hp hs) :=
    fun f => ∃ (i : Fin n) (j : Fin p),
      f = genMatEntry (fun i' (b : Fin 2) z => z.A tq.1 i' ⟨2 * tq.2.val + b.val, by omega⟩)
                      (fun (b : Fin 2) j' z => z.B tq.1 ⟨2 * tq.2.val + b.val, by omega⟩ j') i j
  have hone : ∀ tq : Fin s × Fin r, Program (n * (p + 1)) K1 (sliceOut tq) := by
    rintro ⟨t, q⟩
    refine slice2_with_pregates (K := K1) n p hp
      (fun i' (b : Fin 2) (z : SharedAnchoredBatchDom n r p s hp hs) => z.A t i' ⟨2 * q.val + b.val, by omega⟩)
      (fun (b : Fin 2) j' (z : SharedAnchoredBatchDom n r p s hp hs) => z.B t ⟨2 * q.val + b.val, by omega⟩ j')
      (fun i' b => .base _ (Or.inl (Or.inl ⟨t, i', ⟨2 * q.val + b.val, by omega⟩, rfl⟩)))
      (fun b j' => .base _ (Or.inl (Or.inr ⟨t, ⟨2 * q.val + b.val, by omega⟩, j', rfl⟩)))
      (fun j hj => ?_)
    have heq : mul (plus (fun z : SharedAnchoredBatchDom n r p s hp hs => z.B t ⟨2 * q.val + 0, by omega⟩ j)
                         (fun z => z.B t ⟨2 * q.val + 0, by omega⟩ j0))
                   (fun z => z.B t ⟨2 * q.val + 1, by omega⟩ j) =
               mul (plus (fun z : SharedAnchoredBatchDom n r p s hp hs => z.B t0 ⟨2 * q.val, by omega⟩ j)
                         (fun z => z.B t0 ⟨2 * q.val, by omega⟩ j0))
                   (fun z => z.B t0 ⟨2 * q.val + 1, by omega⟩ j) :=
      funext (fun z => z.shared t q j hj)
    rw [heq]
    exact .base _ (Or.inr ⟨(plus (fun z : SharedAnchoredBatchDom n r p s hp hs => z.B t0 ⟨2 * q.val, by omega⟩ j)
                                 (fun z => z.B t0 ⟨2 * q.val, by omega⟩ j0),
                            fun z => z.B t0 ⟨2 * q.val + 1, by omega⟩ j),
      List.mem_flatMap.mpr ⟨q, List.mem_finRange q,
        List.mem_map.mpr ⟨j, (nonZeroCols_mem j).mpr hj, rfl⟩⟩, rfl⟩)
  have hjoin : ∀ (L : List (Fin s × Fin r)),
      Program (L.length * (n * (p + 1))) K1 (fun f => ∃ tq ∈ L, sliceOut tq f) := by
    intro L
    induction L with
    | nil =>
      simp only [List.length_nil, Nat.zero_mul]
      exact .done (by rintro _ ⟨_, h, _⟩; cases h)
    | cons tq tqs ih =>
      have hstep : tqs.length * (n * (p + 1)) + n * (p + 1) = (tq :: tqs).length * (n * (p + 1)) := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      refine hstep ▸ decode (CopyUpper.join ih (hone tq)) ?_
      rintro f ⟨x, hx, hf⟩
      rcases List.mem_cons.mp hx with rfl | htl
      · exact .base _ (Or.inr hf)
      · exact .base _ (Or.inl ⟨x, htl, hf⟩)
  have hmul : slices.length * (n * (p + 1)) = s * (r * n * (p + 1)) := by
    rw [hslices_len, Nat.mul_assoc, Nat.mul_assoc]
  have pBody : Program (s * (r * n * (p + 1))) K1 (fun f => ∃ tq ∈ slices, sliceOut tq f) :=
    hmul ▸ hjoin slices
  apply decode (chainProgram pPre pBody)
  rintro _ ⟨t, i, j, rfl⟩
  rw [genMatEntry_even_split]
  apply aff_xorList
  intro f hf
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hf
  exact .base _ ⟨(t, q),
    List.mem_flatMap.mpr ⟨t, List.mem_finRange t, List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩⟩,
    i, j, rfl⟩

/-! ### 5. Concrete Record-Breaking Rectangular Corollaries -/

/-- **14-AND circuit for binary `3 × 2` by `2 × 3` matrix multiplication (`⟨3, 2, 3⟩`):**
    Strictly beats Hopcroft–Kerr's exact bilinear rank 15, Winograd's 15, and `GeneralSharingUpper`'s 16! -/
theorem three_two_three_upper_14 :
    Program 14 (genRectInputs 3 2 3) (genRectOutputs 3 2 3) :=
  anchored_winograd_n2p 3 3 (by decide)

/-- **23-AND circuit for binary `4 × 2` by `2 × 4` matrix multiplication (`⟨4, 2, 4⟩`):**
    Strictly beats bilinear rank 26 over `F_2` by 3 gates, `GeneralSharingUpper`'s split 26 by 3 gates,
    and Winograd's 24 by 1 gate! -/
theorem four_two_four_upper_23 :
    Program 23 (genRectInputs 4 2 4) (genRectOutputs 4 2 4) :=
  anchored_winograd_n2p 4 4 (by decide)

/-- **28-AND circuit for binary `3 × 4` by `4 × 3` matrix multiplication (`⟨3, 4, 3⟩`):**
    Strictly beats `GeneralSharingUpper(4)`'s restriction (30) and Winograd (30) by 2 gates! -/
theorem three_four_three_upper_28 :
    Program 28 (genRectInputs 3 4 3) (genRectOutputs 3 4 3) :=
  anchored_winograd_n_2r_p 3 2 3 (by decide)

/-- **34-AND circuit for binary `5 × 2` by `2 × 5` matrix multiplication (`⟨5, 2, 5⟩`):**
    Strictly beats Winograd's 35! -/
theorem five_two_five_upper_34 :
    Program 34 (genRectInputs 5 2 5) (genRectOutputs 5 2 5) :=
  anchored_winograd_n2p 5 5 (by decide)

/-! ### 6. Pure-Kernel Verification of the Zero-Pregate 21-AND 3×3 Circuit (`topo-3`)

    Discovered by alternating-bivector flip-graph search (`experiments/search_3x3_upper20_flip_v4.cpp`).
    Every one of the 21 gates touches BOTH `A` and `B` (0 pure `A×A` pregates, 0 pure `B×B` pregates,
    2 pure bilinear `A×B`, 7 semi-`A`, 4 semi-`B`, 8 fully mixed), placing it outside the
    `GL_3(F_2)^3 ⋊ Z_2` orbit of `GeneralSharingUpper.three_by_three_upper_21`. -/

def zeroPregateGates : List (Nat × Nat × Nat) := [
  (6, 4130, 5),
  (22563, 203810, 4),
  (9664, 200864, 128),
  (384, 4256, 320),
  (48, 4096, 40),
  (36, 66567, 7),
  (56, 201736, 48),
  (32, 66560, 511),
  (800, 103488, 64),
  (512, 103432, 8),
  (9223, 200738, 2),
  (22584, 203824, 32),
  (9272, 200752, 16),
  (548, 103425, 1),
  (7, 201729, 6),
  (9216, 200736, 146),
  (448, 201792, 384),
  (544, 103424, 73),
  (22560, 203808, 292),
  (288, 66784, 448),
  (22752, 203936, 256)
]

def zeroPregateLin : List Nat := [6, 7, 5, 0, 56, 24, 160, 224, 96]

/-- Structural invariant theorem: NONE of the 21 gates in `zeroPregateGates` is pure `A×A`
    (all bits < 9) or pure `B×B` (all bits ≥ 9), proving it is `GL_3(F_2)^3 ⋊ Z_2`-inequivalent
    to `GeneralSharingUpper.three_by_three_upper_21` (which has 3 pure `A×A` pregates). -/
theorem zero_pregate_no_pure_AA_or_BB :
    zeroPregateGates.all (fun g =>
      let aMask := 511
      let bMask := 511 * 512
      let u := g.1; let v := g.2.1
      !(((u &&& bMask) == 0) && ((v &&& bMask) == 0)) &&
      !(((u &&& aMask) == 0) && ((v &&& aMask) == 0))) = true := by
  decide

private def var3 (k : Fin 18) (z : RectDomN 3 3) : Bool :=
  if h : k.val < 9 then
    z.1 ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩
  else
    z.2 ⟨(k.val - 9) / 3, by omega⟩ ⟨(k.val - 9) % 3, by omega⟩

private def linSig (u : Nat) : Signal (RectDomN 3 3) :=
  xorList ((List.finRange 18).map (fun k =>
    if u.testBit k.val then var3 k else fun _ => false))

private theorem aff_linSig (u : Nat) : Aff (rectInputsN 3 3) (linSig u) := by
  apply aff_xorList
  intro f hf
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
  cases u.testBit k.val
  · exact .konst false
  · simp only [↓reduceIte]
    change Aff (rectInputsN 3 3) (fun z => var3 k z)
    by_cases h : k.val < 9
    · have heq : (fun z => var3 k z) = (fun z => z.1 ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩) := by
        funext z; simp [var3, h]
      rw [heq]
      exact .base _ (Or.inl ⟨⟨k.val / 3, by omega⟩, ⟨k.val % 3, by omega⟩, rfl⟩)
    · have heq : (fun z => var3 k z) = (fun z => z.2 ⟨(k.val - 9) / 3, by omega⟩ ⟨(k.val - 9) % 3, by omega⟩) := by
        funext z; simp [var3, h]
      rw [heq]
      exact .base _ (Or.inr ⟨⟨(k.val - 9) / 3, by omega⟩, ⟨(k.val - 9) % 3, by omega⟩, rfl⟩)

private def evalLinList (u : Nat) (x : Fin 18 → Bool) (L : List (Fin 18)) : Bool :=
  L.foldr (fun k acc => xor (u.testBit k.val && x k) acc) false

private theorem linSig_eval (u : Nat) (z : RectDomN 3 3) :
    linSig u z = evalLinList u (fun k => var3 k z) (List.finRange 18) := by
  simp only [linSig, evalLinList, xorList_eval, xor_foldr_map]
  refine congrArg (fun g => (List.finRange 18).foldr g false) ?_
  funext k acc
  cases u.testBit k.val <;> rfl

private def listPairs (L : List (Fin 18)) : List (Fin 18 × Fin 18) :=
  match L with
  | [] => []
  | a :: as => as.map (fun b => (a, b)) ++ listPairs as

private theorem listPairs_finRange18 : listPairs (List.finRange 18) = upperPairs 18 := by
  decide

/-- Pure-kernel algebraic expansion of `(u · x) ∧ (v · x)` over `F_2` into its diagonal
    linear part `(u &&& v) · x` plus its strictly upper-triangular alternating part `u ∧ v`. -/
private theorem evalLinList_mul (u v : Nat) (x : Fin 18 → Bool) (L : List (Fin 18)) :
    (evalLinList u x L && evalLinList v x L) =
      xor (evalLinList (u &&& v) x L)
          ((listPairs L).foldr (fun ij acc =>
            xor ((xor (u.testBit ij.1.val && v.testBit ij.2.val)
                      (u.testBit ij.2.val && v.testBit ij.1.val)) && (x ij.1 && x ij.2)) acc) false) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    have hcons : ∀ w, evalLinList w x (a :: as) = xor (w.testBit a.val && x a) (evalLinList w x as) :=
      fun _ => rfl
    rw [hcons u, hcons v, hcons (u &&& v)]
    simp only [listPairs, xor_foldr_append, xor_foldr_map, Nat.testBit_and]
    have hcross :
        as.foldr (fun b acc =>
          xor ((xor (u.testBit a.val && v.testBit b.val)
                    (u.testBit b.val && v.testBit a.val)) && (x a && x b)) acc) false =
        xor ((u.testBit a.val && x a) && evalLinList v x as)
            ((v.testBit a.val && x a) && evalLinList u x as) := by
      have h1 : ∀ b : Fin 18,
          ((xor (u.testBit a.val && v.testBit b.val)
                (u.testBit b.val && v.testBit a.val)) && (x a && x b)) =
          xor ((u.testBit a.val && x a) && (v.testBit b.val && x b))
              ((v.testBit a.val && x a) && (u.testBit b.val && x b)) := by
        intro b
        cases u.testBit a.val <;> cases v.testBit a.val <;>
          cases u.testBit b.val <;> cases v.testBit b.val <;>
          cases x a <;> cases x b <;> rfl
      have hcongr :
          as.foldr (fun b acc =>
            xor ((xor (u.testBit a.val && v.testBit b.val)
                      (u.testBit b.val && v.testBit a.val)) && (x a && x b)) acc) false =
          as.foldr (fun b acc =>
            xor (xor ((u.testBit a.val && x a) && (v.testBit b.val && x b))
                     ((v.testBit a.val && x a) && (u.testBit b.val && x b))) acc) false := by
        refine congrArg (fun g => as.foldr g false) ?_
        funext b acc
        rw [h1 b]
      rw [hcongr, xor_foldr_add, xor_foldr_and_left, xor_foldr_and_left]
      rfl
    rw [hcross]
    have hsplit : ∀ (p q r1 r2 : Bool),
        (xor p r1 && xor q r2) = xor (xor (p && q) (xor (p && r2) (q && r1))) (r1 && r2) := by
      intro p q r1 r2; cases p <;> cases q <;> cases r1 <;> cases r2 <;> rfl
    rw [hsplit, ih]
    have hdiag : ((u.testBit a.val && x a) && (v.testBit a.val && x a)) =
        ((u.testBit a.val && v.testBit a.val) && x a) := by
      cases u.testBit a.val <;> cases v.testBit a.val <;> cases x a <;> rfl
    rw [hdiag]
    generalize ((u.testBit a.val && v.testBit a.val) && x a) = d0
    generalize ((u.testBit a.val && x a) && evalLinList v x as) = c1
    generalize ((v.testBit a.val && x a) && evalLinList u x as) = c2
    generalize evalLinList (u &&& v) x as = drest
    generalize (listPairs as).foldr (fun ij acc =>
      xor ((xor (u.testBit ij.1.val && v.testBit ij.2.val)
                (u.testBit ij.2.val && v.testBit ij.1.val)) && (x ij.1 && x ij.2)) acc) false = qrest
    cases d0 <;> cases c1 <;> cases c2 <;> cases drest <;> cases qrest <;> rfl

private def gateLinCoeff (s : Fin 9) (k : Fin 18) : Bool :=
  xor ((zeroPregateLin.getD s.val 0).testBit k.val)
      (zeroPregateGates.foldr (fun g acc =>
        xor (g.2.2.testBit s.val && (g.1 &&& g.2.1).testBit k.val) acc) false)

private def gateQuadCoeff (s : Fin 9) (ij : Fin 18 × Fin 18) : Bool :=
  zeroPregateGates.foldr (fun g acc =>
    xor (g.2.2.testBit s.val &&
         xor (g.1.testBit ij.1.val && g.2.1.testBit ij.2.val)
             (g.1.testBit ij.2.val && g.2.1.testBit ij.1.val)) acc) false

private def mm3TargetQuadCoeff (s : Fin 9) (ij : Fin 18 × Fin 18) : Bool :=
  let r := s.val / 3
  let c := s.val % 3
  (List.finRange 3).any (fun k =>
    ij.1.val == 3 * r + k.val && ij.2.val == 9 + 3 * k.val + c)

private theorem zeroPregate_lin_cancel :
    (List.finRange 9).all (fun s =>
      (List.finRange 18).all (fun k => !gateLinCoeff s k)) = true := by
  decide

private def checkQuadS (s : Fin 9) : Bool :=
  (List.finRange 18).all (fun i =>
    (List.finRange 18).all (fun j =>
      !(decide (i.val < j.val)) || (gateQuadCoeff s (i, j) == mm3TargetQuadCoeff s (i, j))))

private theorem checkQuadS_all (s : Fin 9) : checkQuadS s = true := by
  rcases s with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact (by decide : checkQuadS ⟨0, by decide⟩ = true)
  | 1, _ => exact (by decide : checkQuadS ⟨1, by decide⟩ = true)
  | 2, _ => exact (by decide : checkQuadS ⟨2, by decide⟩ = true)
  | 3, _ => exact (by decide : checkQuadS ⟨3, by decide⟩ = true)
  | 4, _ => exact (by decide : checkQuadS ⟨4, by decide⟩ = true)
  | 5, _ => exact (by decide : checkQuadS ⟨5, by decide⟩ = true)
  | 6, _ => exact (by decide : checkQuadS ⟨6, by decide⟩ = true)
  | 7, _ => exact (by decide : checkQuadS ⟨7, by decide⟩ = true)
  | 8, _ => exact (by decide : checkQuadS ⟨8, by decide⟩ = true)

private theorem upperPairs18_lt :
    (upperPairs 18).all (fun ij => decide (ij.1.val < ij.2.val)) = true := by
  decide

private theorem zeroPregate_quad_eq (s : Fin 9) (ij : Fin 18 × Fin 18) (hij : ij ∈ upperPairs 18) :
    gateQuadCoeff s ij = mm3TargetQuadCoeff s ij := by
  have hlt : decide (ij.1.val < ij.2.val) = true := List.all_eq_true.mp upperPairs18_lt ij hij
  have h1 := List.all_eq_true.mp (checkQuadS_all s) ij.1 (List.mem_finRange ij.1)
  have h2 := List.all_eq_true.mp h1 ij.2 (List.mem_finRange ij.2)
  rw [hlt] at h2
  exact beq_iff_eq.mp (by simpa using h2)

private theorem xor_foldr_swap {α β : Type} (L1 : List α) (L2 : List β) (f : α → β → Bool) :
    L1.foldr (fun a acc => xor (L2.foldr (fun b acc2 => xor (f a b) acc2) false) acc) false =
      L2.foldr (fun b acc2 => xor (L1.foldr (fun a acc => xor (f a b) acc) false) acc2) false := by
  induction L1 with
  | nil =>
    induction L2 with
    | nil => rfl
    | cons b bs ih2 =>
      simp only [List.foldr_nil, List.foldr_cons, Bool.false_xor] at ih2 ⊢
      exact ih2
  | cons a as ih1 =>
    simp only [List.foldr_cons, ih1]
    rw [← xor_foldr_add]

private theorem eval_target_quad (i j : Fin 3) (z : RectDomN 3 3) :
    matVecEntry (fun r k z => z.1 r k) (fun k z => z.2 k j) i z =
      (upperPairs 18).foldr (fun ij acc =>
        xor (mm3TargetQuadCoeff ⟨3 * i.val + j.val, by omega⟩ ij &&
             (var3 ij.1 z && var3 ij.2 z)) acc) false := by
  let s : Fin 9 := ⟨3 * i.val + j.val, by omega⟩
  have hfold : ∀ (P : Fin 18 × Fin 18 → Bool) (f : Fin 18 × Fin 18 → Bool),
      (upperPairs 18).foldr (fun ij acc => xor (P ij && f ij) acc) false =
      ((upperPairs 18).filter P).foldr (fun ij acc => xor (f ij) acc) false := by
    intro P f
    have haux : ∀ (L : List (Fin 18 × Fin 18)),
        L.foldr (fun ij acc => xor (P ij && f ij) acc) false =
        (L.filter P).foldr (fun ij acc => xor (f ij) acc) false := by
      intro L; induction L with
      | nil => rfl
      | cons a as ih =>
        simp only [List.foldr_cons, List.filter_cons]
        cases hPa : P a <;> simp [ih]
    exact haux (upperPairs 18)
  rw [hfold]
  have hfilt : (upperPairs 18).filter (mm3TargetQuadCoeff s) =
      [(⟨3 * i.val + 0, by omega⟩, ⟨9 + 3 * 0 + j.val, by omega⟩),
       (⟨3 * i.val + 1, by omega⟩, ⟨9 + 3 * 1 + j.val, by omega⟩),
       (⟨3 * i.val + 2, by omega⟩, ⟨9 + 3 * 2 + j.val, by omega⟩)] := by
    revert i j
    decide
  rw [hfilt]
  simp only [matVecEntry, xorList_eval, xor_foldr_map, List.finRange_succ, List.finRange_zero,
             List.foldr_cons, List.foldr_nil, mul, var3]
  have h0 : 3 * i.val + 0 < 9 := by omega
  have h1 : 3 * i.val + 1 < 9 := by omega
  have h2 : 3 * i.val + 2 < 9 := by omega
  have hb0 : ¬ (9 + 3 * 0 + j.val < 9) := by omega
  have hb1 : ¬ (9 + 3 * 1 + j.val < 9) := by omega
  have hb2 : ¬ (9 + 3 * 2 + j.val < 9) := by omega
  simp only [h0, h1, h2, hb0, hb1, hb2, ↓reduceDIte]
  have hf : ∀ (a b : Nat) (ha : a < 3) (hb : b < 3),
      (⟨(3 * a + b) / 3, by omega⟩ : Fin 3) = ⟨a, ha⟩ ∧
      (⟨(3 * a + b) % 3, by omega⟩ : Fin 3) = ⟨b, hb⟩ := by
    intro a b ha hb; constructor <;> ext <;> dsimp only <;> omega
  have hg : ∀ (a b : Nat) (ha : a < 3) (hb : b < 3),
      (⟨(9 + 3 * a + b - 9) / 3, by omega⟩ : Fin 3) = ⟨a, ha⟩ ∧
      (⟨(9 + 3 * a + b - 9) % 3, by omega⟩ : Fin 3) = ⟨b, hb⟩ := by
    intro a b ha hb; constructor <;> ext <;> dsimp only <;> omega
  simp only [(hf i.val 0 i.isLt (by omega)).1, (hf i.val 0 i.isLt (by omega)).2,
             (hf i.val 1 i.isLt (by omega)).1, (hf i.val 1 i.isLt (by omega)).2,
             (hf i.val 2 i.isLt (by omega)).1, (hf i.val 2 i.isLt (by omega)).2,
             (hg 0 j.val (by omega) j.isLt).1, (hg 0 j.val (by omega) j.isLt).2,
             (hg 1 j.val (by omega) j.isLt).1, (hg 1 j.val (by omega) j.isLt).2,
             (hg 2 j.val (by omega) j.isLt).1, (hg 2 j.val (by omega) j.isLt).2]
  rfl

/-- **Zero-Pregate 21-AND Circuit for Binary `3 × 3` Matrix Multiplication:**
    Pure-kernel verification of `Program 21 (rectInputsN 3 3) (rectOutputsN 3 3)` using
    `zeroPregateGates` (0 pure `A×A` pregates, 0 pure `B×B` pregates, coupling all 3 columns of `B`). -/
theorem three_by_three_upper_21_zero_pregate :
    Program 21 (rectInputsN 3 3) (rectOutputsN 3 3) := by
  let gates : List (Signal (RectDomN 3 3) × Signal (RectDomN 3 3)) :=
    zeroPregateGates.map (fun g => (linSig g.1, linSig g.2.1))
  have hlen : gates.length = 21 := by rfl
  have hok : ∀ g ∈ gates, Aff (rectInputsN 3 3) g.1 ∧ Aff (rectInputsN 3 3) g.2 := by
    intro g hg
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨aff_linSig t.1, aff_linSig t.2.1⟩
  have prog := hlen ▸ addGateList gates hok
  let W := fun f => rectInputsN 3 3 f ∨ ∃ g ∈ gates, f = mul g.1 g.2
  have affIn : ∀ {f}, Aff (rectInputsN 3 3) f → Aff W f :=
    fun hf => affPull (i := id) (fun g hg => .base g (Or.inl hg)) hf
  apply decode prog
  rintro _ ⟨i, j, rfl⟩
  let s : Fin 9 := ⟨3 * i.val + j.val, by omega⟩
  let expr : Signal (RectDomN 3 3) :=
    plus (linSig (zeroPregateLin.getD s.val 0))
      (xorList (zeroPregateGates.map (fun g =>
        if g.2.2.testBit s.val then mul (linSig g.1) (linSig g.2.1) else fun _ => false)))
  have hexpr_aff : Aff W expr := by
    refine .add (affIn (aff_linSig _)) (aff_xorList (fun f hf => ?_))
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
    cases t.2.2.testBit s.val
    · exact .konst false
    · simp only [↓reduceIte]
      exact .base _ (Or.inr ⟨(linSig t.1, linSig t.2.1),
        List.mem_map.mpr ⟨t, ht, rfl⟩, rfl⟩)
  have heq : matVecEntry (fun r k z => z.1 r k) (fun k z => z.2 k j) i = expr := by
    funext z
    rw [eval_target_quad i j z]
    simp only [expr, plus, xorList_eval, xor_foldr_map, linSig_eval]
    have hgate_expand : ∀ g : Nat × Nat × Nat,
        (if g.2.2.testBit s.val then mul (linSig g.1) (linSig g.2.1) else fun _ => false) z =
        xor (evalLinList (if g.2.2.testBit s.val then g.1 &&& g.2.1 else 0) (fun k => var3 k z) (List.finRange 18))
            ((upperPairs 18).foldr (fun ij acc =>
              xor ((g.2.2.testBit s.val &&
                    xor (g.1.testBit ij.1.val && g.2.1.testBit ij.2.val)
                        (g.1.testBit ij.2.val && g.2.1.testBit ij.1.val)) &&
                   (var3 ij.1 z && var3 ij.2 z)) acc) false) := by
      intro g
      cases hb : g.2.2.testBit s.val
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        have hz1 : evalLinList 0 (fun k => var3 k z) (List.finRange 18) = false := by
          have : ∀ L : List (Fin 18), evalLinList 0 (fun k => var3 k z) L = false := by
            intro L; induction L with
            | nil => rfl
            | cons a as ih =>
              simp only [evalLinList, List.foldr_cons, Nat.zero_testBit, Bool.false_and, Bool.false_xor] at ih ⊢
              exact ih
          exact this _
        have hz2 : (upperPairs 18).foldr (fun _ acc => xor false acc) false = false := by
          have : ∀ L : List (Fin 18 × Fin 18), L.foldr (fun _ acc => xor false acc) false = false := by
            intro L; induction L with
            | nil => rfl
            | cons a as ih =>
              rw [List.foldr_cons, Bool.false_xor, ih]
          exact this _
        rw [hz1, hz2]; rfl
      · simp only [↓reduceIte, Bool.true_and, mul, linSig_eval]
        rw [evalLinList_mul, listPairs_finRange18]
    have hstep1 :
        zeroPregateGates.foldr (fun g acc =>
          xor ((if g.2.2.testBit s.val then mul (linSig g.1) (linSig g.2.1) else fun _ => false) z) acc) false =
        xor (zeroPregateGates.foldr (fun g acc =>
              xor ((List.finRange 18).foldr (fun k acc2 =>
                xor ((g.2.2.testBit s.val && (g.1 &&& g.2.1).testBit k.val) && var3 k z) acc2) false) acc) false)
            (zeroPregateGates.foldr (fun g acc =>
              xor ((upperPairs 18).foldr (fun ij acc2 =>
                xor ((g.2.2.testBit s.val &&
                      xor (g.1.testBit ij.1.val && g.2.1.testBit ij.2.val)
                          (g.1.testBit ij.2.val && g.2.1.testBit ij.1.val)) &&
                     (var3 ij.1 z && var3 ij.2 z)) acc2) false) acc) false) := by
      have hcongr :
          zeroPregateGates.foldr (fun g acc =>
            xor ((if g.2.2.testBit s.val then mul (linSig g.1) (linSig g.2.1) else fun _ => false) z) acc) false =
          zeroPregateGates.foldr (fun g acc =>
            xor (xor ((List.finRange 18).foldr (fun k acc2 =>
                        xor ((g.2.2.testBit s.val && (g.1 &&& g.2.1).testBit k.val) && var3 k z) acc2) false)
                     ((upperPairs 18).foldr (fun ij acc2 =>
                        xor ((g.2.2.testBit s.val &&
                              xor (g.1.testBit ij.1.val && g.2.1.testBit ij.2.val)
                                  (g.1.testBit ij.2.val && g.2.1.testBit ij.1.val)) &&
                             (var3 ij.1 z && var3 ij.2 z)) acc2) false)) acc) false := by
        refine congrArg (fun fn => zeroPregateGates.foldr fn false) ?_
        funext g acc
        rw [hgate_expand g]
        congr 2
        simp only [evalLinList]
        refine congrArg (fun fn => (List.finRange 18).foldr fn false) ?_
        funext k acc2
        cases g.2.2.testBit s.val <;> simp
      rw [hcongr, xor_foldr_add]
    rw [hstep1]
    rw [xor_foldr_swap zeroPregateGates (List.finRange 18)]
    rw [xor_foldr_swap zeroPregateGates (upperPairs 18)]
    -- Combine linear parts and show they vanish via `zeroPregate_lin_cancel`!
    have hlin_zero :
        xor (evalLinList (zeroPregateLin.getD s.val 0) (fun k => var3 k z) (List.finRange 18))
            ((List.finRange 18).foldr (fun k acc =>
              xor (zeroPregateGates.foldr (fun g acc2 =>
                xor ((g.2.2.testBit s.val && (g.1 &&& g.2.1).testBit k.val) && var3 k z) acc2) false) acc) false) = false := by
      simp only [evalLinList]
      rw [← xor_foldr_add]
      have hlin_s : ∀ k ∈ List.finRange 18, gateLinCoeff s k = false := by
        intro k hk
        have h1 := List.all_eq_true.mp zeroPregate_lin_cancel s (List.mem_finRange s)
        have h2 := List.all_eq_true.mp h1 k hk
        simpa using h2
      have hterm : ∀ k ∈ List.finRange 18,
          xor ((zeroPregateLin.getD s.val 0).testBit k.val && var3 k z)
              (zeroPregateGates.foldr (fun g acc2 =>
                xor ((g.2.2.testBit s.val && (g.1 &&& g.2.1).testBit k.val) && var3 k z) acc2) false) = false := by
        intro k hk
        rw [xor_foldr_and_right]
        have hlc : gateLinCoeff s k = false := hlin_s k hk
        simp only [gateLinCoeff] at hlc
        have hd : ∀ a b x : Bool, xor (a && x) (b && x) = (xor a b && x) := by
          intro a b x; cases a <;> cases b <;> cases x <;> rfl
        rw [hd, hlc, Bool.false_and]
      have hfold_zero : ∀ (L : List (Fin 18)) (f : Fin 18 → Bool),
          (∀ k ∈ L, f k = false) → L.foldr (fun k acc => xor (f k) acc) false = false := by
        intro L f hf; induction L with
        | nil => rfl
        | cons a as ih => simp [hf a (.head _), ih (fun k hk => hf k (.tail _ hk))]
      exact hfold_zero _ _ hterm
    -- Combine quadratic part and match target via `zeroPregate_quad_match`!
    have hquad_eq :
        (upperPairs 18).foldr (fun ij acc =>
          xor (zeroPregateGates.foldr (fun g acc2 =>
            xor ((g.2.2.testBit s.val &&
                  xor (g.1.testBit ij.1.val && g.2.1.testBit ij.2.val)
                      (g.1.testBit ij.2.val && g.2.1.testBit ij.1.val)) &&
                 (var3 ij.1 z && var3 ij.2 z)) acc2) false) acc) false =
        (upperPairs 18).foldr (fun ij acc =>
          xor (mm3TargetQuadCoeff s ij && (var3 ij.1 z && var3 ij.2 z)) acc) false := by
      have hqs : ∀ ij ∈ upperPairs 18, gateQuadCoeff s ij = mm3TargetQuadCoeff s ij :=
        fun ij hij => zeroPregate_quad_eq s ij hij
      have hcongr : ∀ (L : List (Fin 18 × Fin 18)),
          (∀ ij ∈ L, gateQuadCoeff s ij = mm3TargetQuadCoeff s ij) →
          L.foldr (fun ij acc =>
            xor (zeroPregateGates.foldr (fun g acc2 =>
              xor ((g.2.2.testBit s.val &&
                    xor (g.1.testBit ij.1.val && g.2.1.testBit ij.2.val)
                        (g.1.testBit ij.2.val && g.2.1.testBit ij.1.val)) &&
                   (var3 ij.1 z && var3 ij.2 z)) acc2) false) acc) false =
          L.foldr (fun ij acc =>
            xor (mm3TargetQuadCoeff s ij && (var3 ij.1 z && var3 ij.2 z)) acc) false := by
        intro L hL; induction L with
        | nil => rfl
        | cons a as ih =>
          simp only [List.foldr_cons]
          rw [xor_foldr_and_right]
          change xor (gateQuadCoeff s a && (var3 a.1 z && var3 a.2 z)) _ = _
          rw [hL a (.head _), ih (fun ij hij => hL ij (.tail _ hij))]
      exact hcongr (upperPairs 18) hqs
    rw [← Bool.xor_assoc, hlin_zero, Bool.false_xor, hquad_eq]
  rw [heq]
  exact hexpr_aff

#print axioms anchored_winograd_n2p
#print axioms anchored_winograd_n_2r_p
#print axioms anchored_winograd_shared_batch
#print axioms three_two_three_upper_14
#print axioms four_two_four_upper_23
#print axioms three_four_three_upper_28
#print axioms five_two_five_upper_34
#print axioms zero_pregate_no_pure_AA_or_BB
#print axioms three_by_three_upper_21_zero_pregate

end BeyondStrassen.ThreeByThreeUpper20
