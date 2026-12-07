import ShareLower

/-! Infinite-family separation for single-entry sharing in pure-kernel Lean 4:
    For EVERY batch size s ≥ 2, computing s binary 2×2 matrix products
    (A_1 B_1, ..., A_s B_s) where all left matrices share a single entry
    (A_i)_22 = d requires at least 6s + 2 unrestricted Boolean AND gates —
    even when an arbitrary Boolean oracle of d is provided at zero cost.

    This strictly separates single-entry sharing from diagonal-product sharing
    (whose exact optimum is 6s + 1 for all s ≥ 1) across every batch size s ≥ 2.

    We also prove the conjugate corollary covering all 9 single-entry 3D
    difference spaces (orbit O08) and independent matrices (O10) at s = 2. -/
namespace BeyondStrassen.SingleEntryBatchLower
open BeyondStrassen.Restriction
open BeyondStrassen.Matrix
open BeyondStrassen.ShareLower
open PrivateVariables

/-! ### 1. Batch domain, oracle inputs, outputs, and hyperplanes -/

/-- Private inputs of a single block: top row and bottom-left of A_i, plus B_i. -/
abbrev BlockIn := (Bool × Bool × Bool) × M

/-- Domain for s products sharing the single entry d = (A_i)_22. -/
abbrev BatchDom (s : Nat) := Bool × (Fin s → BlockIn)

def blockLeft (d : Bool) (blk : BlockIn) : M :=
  ⟨blk.1.1, blk.1.2.1, blk.1.2.2, d⟩

def blockProd (d : Bool) (blk : BlockIn) : M :=
  multiply (blockLeft d blk) blk.2

/-- Free initial signals: every Boolean function of the shared bit d, plus all
    7s private input bits across the s blocks. -/
def batchOracleInputs (s : Nat) (f : Signal (BatchDom s)) : Prop :=
  (∃ φ : Bool → Bool, f = fun x => φ x.1) ∨
  (∃ i : Fin s,
    f = (fun x => (x.2 i).1.1) ∨
    f = (fun x => (x.2 i).1.2.1) ∨
    f = (fun x => (x.2 i).1.2.2) ∨
    MatrixLower.ports (fun x => (x.2 i).2) f)

def matDot (X Y : M) : Bool :=
  xor (X.a && Y.a) (xor (X.b && Y.b) (xor (X.c && Y.c) (X.d && Y.d)))

def batchDot : (s : Nat) → (Fin s → M) → (Fin s → M) → Bool
  | 0, _, _ => false
  | s + 1, A, B =>
    xor (batchDot s (fun i => A i.castSucc) (fun i => B i.castSucc))
        (matDot (A (Fin.last s)) (B (Fin.last s)))

def batchLinear (s : Nat) (C : Fin s → M) (x : BatchDom s) : Bool :=
  batchDot s C (fun i => blockProd x.1 (x.2 i))

def batchOutputs (s : Nat) : Family (BatchDom s) :=
  fun f => ∃ i : Fin s, MatrixLower.ports (fun x => blockProd x.1 (x.2 i)) f

def batchHyperplane (s : Nat) (D : Fin s → M) : Family (BatchDom s) :=
  fun f => ∃ C : Fin s → M, batchDot s C D = false ∧ f = batchLinear s C

/-! ### 2. Algebraic lemmas for matDot, batchDot, and finite hyperplane generators -/

private theorem matDot_add_left (X Y Z : M) :
    matDot (MatrixLower.linearSum X Y) Z = xor (matDot X Z) (matDot Y Z) := by
  rcases X with ⟨xa, xb, xc, xd⟩; rcases Y with ⟨ya, yb, yc, yd⟩; rcases Z with ⟨za, zb, zc, zd⟩
  simp only [matDot, MatrixLower.linearSum]
  have h : ∀ u v w : Bool, (xor u v && w) = xor (u && w) (v && w) := by
    intro u v w; cases u <;> cases v <;> cases w <;> rfl
  simp only [h]
  generalize (xa && za) = a0; generalize (ya && za) = b0
  generalize (xb && zb) = a1; generalize (yb && zb) = b1
  generalize (xc && zc) = a2; generalize (yc && zc) = b2
  generalize (xd && zd) = a3; generalize (yd && zd) = b3
  cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;>
  cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> rfl

private theorem matDot_zero_left (Z : M) : matDot Matrix.zero Z = false := by
  simp [matDot, Matrix.zero]

private theorem matDot_zero_right (X : M) : matDot X Matrix.zero = false := by
  simp [matDot, Matrix.zero]

private theorem batchDot_add_left :
    ∀ (s : Nat) (A B Z : Fin s → M),
      batchDot s (fun i => MatrixLower.linearSum (A i) (B i)) Z =
        xor (batchDot s A Z) (batchDot s B Z) := by
  intro s
  induction s with
  | zero => intro _ _ _; rfl
  | succ s ih =>
    intro A B Z
    simp only [batchDot, ih, matDot_add_left]
    generalize batchDot s (fun i => A i.castSucc) (fun i => Z i.castSucc) = a
    generalize batchDot s (fun i => B i.castSucc) (fun i => Z i.castSucc) = b
    generalize matDot (A (Fin.last s)) (Z (Fin.last s)) = c
    generalize matDot (B (Fin.last s)) (Z (Fin.last s)) = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem batchDot_zero_left :
    ∀ (s : Nat) (Z : Fin s → M), batchDot s (fun _ => Matrix.zero) Z = false := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih => intro Z; simp [batchDot, ih, matDot_zero_left]

private theorem batchDot_zero_right :
    ∀ (s : Nat) (A : Fin s → M), batchDot s A (fun _ => Matrix.zero) = false := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih => intro A; simp [batchDot, ih, matDot_zero_right]

private theorem castSucc_ne_last {n : Nat} (j : Fin n) : j.castSucc ≠ Fin.last n := by
  intro h
  have hv : j.val = n := by simpa using congrArg Fin.val h
  exact Nat.ne_of_lt j.isLt hv

private theorem castSucc_val_eq {n : Nat} {j : Fin n} {idx : Fin (n + 1)} (h : j.castSucc = idx) :
    j.val = idx.val := by
  simpa using congrArg Fin.val h

private theorem multiply_adj_right (x : M) (hx : det x = true) : multiply x (adj x) = identity :=
  (two_sided_inverse x hx).1

private theorem multiply_adj_left (x : M) (hx : det x = true) : multiply (adj x) x = identity :=
  (two_sided_inverse x hx).2

private theorem multiply_id_right (x : M) : multiply x identity = x := (multiply_identity x).1
private theorem multiply_id_left (x : M) : multiply identity x = x := (multiply_identity x).2

private theorem batchDot_replace :
    ∀ (m : Nat) (x y : Fin m → M) (idx : Fin m) (u v : M),
      batchDot m (fun j => if j = idx then u else x j)
                 (fun j => if j = idx then v else y j) =
      xor (batchDot m x y) (xor (matDot (x idx) (y idx)) (matDot u v)) := by
  intro m
  induction m with
  | zero => intro _ _ idx; exact idx.elim0
  | succ m ihm =>
    intro x y idx u v
    by_cases hidx : idx = Fin.last m
    · subst hidx
      have heq : (fun j : Fin m => if j.castSucc = Fin.last m then u else x j.castSucc) =
          (fun j => x j.castSucc) := funext (fun j => by simp [castSucc_ne_last])
      have heq2 : (fun j : Fin m => if j.castSucc = Fin.last m then v else y j.castSucc) =
          (fun j => y j.castSucc) := funext (fun j => by simp [castSucc_ne_last])
      simp only [batchDot, heq, heq2, ↓reduceIte]
      generalize batchDot m (fun j => x j.castSucc) (fun j => y j.castSucc) = s1
      generalize matDot (x (Fin.last m)) (y (Fin.last m)) = s2
      generalize matDot u v = s3
      cases s1 <;> cases s2 <;> cases s3 <;> rfl
    · have hlt : idx.val < m := by
        have := idx.isLt; have : idx.val ≠ m := fun h => hidx (Fin.ext h); omega
      let idx' : Fin m := ⟨idx.val, hlt⟩
      have hcast : idx'.castSucc = idx := Fin.ext rfl
      have hne : Fin.last m ≠ idx := Ne.symm hidx
      simp only [batchDot, hne, ↓reduceIte]
      have h1 : (fun j : Fin m => if j.castSucc = idx then u else x j.castSucc) =
          (fun j : Fin m => if j = idx' then u else x j.castSucc) :=
        funext (fun j => by
          by_cases hj : j = idx'
          · subst hj; simp [hcast]
          · have hneq : j.castSucc ≠ idx := fun h => hj (Fin.ext (castSucc_val_eq h))
            simp [hj, hneq])
      have h2 : (fun j : Fin m => if j.castSucc = idx then v else y j.castSucc) =
          (fun j : Fin m => if j = idx' then v else y j.castSucc) :=
        funext (fun j => by
          by_cases hj : j = idx'
          · subst hj; simp [hcast]
          · have hneq : j.castSucc ≠ idx := fun h => hj (Fin.ext (castSucc_val_eq h))
            simp [hj, hneq])
      rw [h1, h2, ihm (fun j => x j.castSucc) (fun j => y j.castSucc) idx' u v, hcast]
      generalize batchDot m (fun j => x j.castSucc) (fun j => y j.castSucc) = s1
      generalize matDot (x idx) (y idx) = s2
      generalize matDot u v = s3
      generalize matDot (x (Fin.last m)) (y (Fin.last m)) = s4
      cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> rfl

private def swapLast (s : Nat) (k : Fin (s + 1)) (i : Fin (s + 1)) : Fin (s + 1) :=
  if i == k then Fin.last s else if i == Fin.last s then k else i

private theorem swapLast_invol (s : Nat) (k i : Fin (s + 1)) :
    swapLast s k (swapLast s k i) = i := by
  unfold swapLast
  by_cases h1 : i = k
  · subst h1
    by_cases h2 : i = Fin.last s
    · subst h2; simp
    · have hne : (Fin.last s == i) = false := beq_false_of_ne (Ne.symm h2)
      simp [hne]
  · by_cases h2 : i = Fin.last s
    · subst h2
      have hne : (Fin.last s == k) = false := beq_false_of_ne h1
      simp [hne]
    · have hne1 : (i == k) = false := beq_false_of_ne h1
      have hne2 : (i == Fin.last s) = false := beq_false_of_ne h2
      simp [hne1, hne2]

private theorem batchDot_swapLast (s : Nat) (k : Fin (s + 1)) (A B : Fin (s + 1) → M) :
    batchDot (s + 1) (A ∘ swapLast s k) (B ∘ swapLast s k) = batchDot (s + 1) A B := by
  by_cases hk : k = Fin.last s
  · subst hk
    have hsw : swapLast s (Fin.last s) = id := funext (fun i => by
      unfold swapLast; by_cases h : i = Fin.last s <;> simp [h])
    rw [hsw]; rfl
  · have hlt : k.val < s := by
      have := k.isLt; have : k.val ≠ s := fun h => hk (Fin.ext h); omega
    let k' : Fin s := ⟨k.val, hlt⟩
    have hk'c : k'.castSucc = k := Fin.ext rfl
    have hne : (Fin.last s == k) = false := beq_false_of_ne (Ne.symm hk)
    simp only [batchDot, Function.comp_apply]
    have hswLast : swapLast s k (Fin.last s) = k := by simp [swapLast, hne]
    rw [hswLast]
    have hsub1 : (fun i : Fin s => A (swapLast s k i.castSucc)) =
        (fun i : Fin s => if i = k' then A (Fin.last s) else A i.castSucc) :=
      funext (fun i => by
        unfold swapLast
        have hnl : (i.castSucc == Fin.last s) = false := beq_false_of_ne (castSucc_ne_last i)
        by_cases hi : i = k'
        · subst hi; simp [hk'c]
        · have hnk : (i.castSucc == k) = false :=
            beq_false_of_ne (fun h => hi (Fin.ext (castSucc_val_eq h)))
          simp [hi, hnk, hnl])
    have hsub2 : (fun i : Fin s => B (swapLast s k i.castSucc)) =
        (fun i : Fin s => if i = k' then B (Fin.last s) else B i.castSucc) :=
      funext (fun i => by
        unfold swapLast
        have hnl : (i.castSucc == Fin.last s) = false := beq_false_of_ne (castSucc_ne_last i)
        by_cases hi : i = k'
        · subst hi; simp [hk'c]
        · have hnk : (i.castSucc == k) = false :=
            beq_false_of_ne (fun h => hi (Fin.ext (castSucc_val_eq h)))
          simp [hi, hnk, hnl])
    rw [hsub1, hsub2, batchDot_replace, hk'c]
    generalize batchDot s (fun i => A i.castSucc) (fun i => B i.castSucc) = s1
    generalize matDot (A k) (B k) = s2
    generalize matDot (A (Fin.last s)) (B (Fin.last s)) = s3
    cases s1 <;> cases s2 <;> cases s3 <;> rfl

-- Finite generating list for `batchHyperplane s D`.
private def entryBit (X : M) (e : Fin 4) : Bool :=
  match e.val with
  | 0 => X.a | 1 => X.b | 2 => X.c | _ => X.d

private def unitMat (e : Fin 4) : M :=
  match e.val with
  | 0 => ⟨true, false, false, false⟩
  | 1 => ⟨false, true, false, false⟩
  | 2 => ⟨false, false, true, false⟩
  | _ => ⟨false, false, false, true⟩

private def singleMask (s : Nat) (i : Fin s) (e : Fin 4) : Fin s → M :=
  fun j => if j == i then unitMat e else Matrix.zero

private theorem matDot_unitMat (e : Fin 4) (Y : M) :
    matDot (unitMat e) Y = entryBit Y e := by
  rcases e with ⟨ev, hev⟩
  match ev, hev with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [matDot, unitMat, entryBit]

private theorem batchDot_singleMask :
    ∀ (s : Nat) (i : Fin s) (e : Fin 4) (D : Fin s → M),
      batchDot s (singleMask s i e) D = entryBit (D i) e := by
  intro s
  induction s with
  | zero => intro i; exact i.elim0
  | succ s ih =>
    intro i e D
    simp only [batchDot, singleMask]
    by_cases hlast : i = Fin.last s
    · subst hlast
      have h0 : (fun j : Fin s => if j.castSucc == Fin.last s then unitMat e else Matrix.zero) =
          (fun _ => Matrix.zero) :=
        funext (fun j => by
          have : (j.castSucc == Fin.last s) = false := beq_false_of_ne (castSucc_ne_last j)
          simp [this])
      rw [h0, batchDot_zero_left]
      simp [matDot_unitMat]
    · have hlt : i.val < s := by
        have := i.isLt; have : i.val ≠ s := fun h => hlast (Fin.ext h); omega
      let i' : Fin s := ⟨i.val, hlt⟩
      have hcast : i'.castSucc = i := Fin.ext rfl
      have hne : (Fin.last s == i) = false := beq_false_of_ne (Ne.symm hlast)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, matDot_zero_left, Bool.xor_false]
      have heq : (fun j : Fin s => if j.castSucc == i then unitMat e else Matrix.zero) =
          singleMask s i' e :=
        funext (fun j => by
          unfold singleMask
          by_cases hj : j = i'
          · subst hj; simp [hcast]
          · have h1 : (j == i') = false := beq_false_of_ne hj
            have h2 : (j.castSucc == i) = false :=
              beq_false_of_ne (fun h => hj (Fin.ext (castSucc_val_eq h)))
            simp [h1, h2])
      rw [heq, ih i' e (fun j => D j.castSucc), hcast]

private def allPairs : (s : Nat) → List (Fin s × Fin 4)
  | 0 => []
  | s + 1 =>
    (allPairs s).map (fun p => (p.1.castSucc, p.2)) ++
      [(Fin.last s, 0), (Fin.last s, 1), (Fin.last s, 2), (Fin.last s, 3)]

private def findPivot (s : Nat) (D : Fin s → M) : Option (Fin s × Fin 4) :=
  (allPairs s).find? (fun p => entryBit (D p.1) p.2)

private def hpGenMasks (s : Nat) (D : Fin s → M) : List (Fin s → M) :=
  match findPivot s D with
  | none => (allPairs s).map (fun q => singleMask s q.1 q.2)
  | some piv =>
    (allPairs s).map (fun q =>
      if entryBit (D q.1) q.2 then
        fun i => MatrixLower.linearSum (singleMask s q.1 q.2 i) (singleMask s piv.1 piv.2 i)
      else singleMask s q.1 q.2)

private theorem mem_allPairs : ∀ (s : Nat) (i : Fin s) (e : Fin 4), (i, e) ∈ allPairs s := by
  intro s
  induction s with
  | zero => intro i; exact i.elim0
  | succ s ih =>
    intro i e
    simp only [allPairs, List.mem_append, List.mem_map]
    by_cases hlast : i = Fin.last s
    · subst hlast; right
      rcases e with ⟨ev, hev⟩
      match ev, hev with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp
    · left
      have hlt : i.val < s := by
        have := i.isLt; have : i.val ≠ s := fun h => hlast (Fin.ext h); omega
      refine ⟨(⟨i.val, hlt⟩, e), ih ⟨i.val, hlt⟩ e, ?_⟩
      exact Prod.ext (Fin.ext rfl) rfl

private theorem hpGenMasks_orth (s : Nat) (D : Fin s → M) (C : Fin s → M)
    (hC : C ∈ hpGenMasks s D) : batchDot s C D = false := by
  unfold hpGenMasks at hC
  cases hp : findPivot s D with
  | none =>
    rw [hp] at hC
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hC
    rw [batchDot_singleMask]
    have hnone := List.find?_eq_none.mp hp q hq
    cases hb : entryBit (D q.1) q.2
    · rfl
    · exact False.elim (hnone hb)
  | some piv =>
    rw [hp] at hC
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hC
    have hpiv : entryBit (D piv.1) piv.2 = true :=
      List.find?_some (p := fun p : Fin s × Fin 4 => entryBit (D p.1) p.2) hp
    cases hq : entryBit (D q.1) q.2
    · simp [hq, batchDot_singleMask]
    · simp only [hq, ↓reduceIte, batchDot_add_left, batchDot_singleMask, hpiv]
      rfl

private theorem aff_xor_const {X : Type} {B : Family X} (c : Bool) {f : Signal X}
    (hf : Restriction.Aff B f) : Restriction.Aff B (fun x => c && f x) := by
  cases c
  · simpa using Restriction.Aff.konst false
  · simpa using hf

private theorem hpGenMasks_span {s : Nat} (D : Fin s → M) {B : Family (BatchDom s)}
    (hB : ∀ C ∈ hpGenMasks s D, Restriction.Aff B (batchLinear s C))
    (M0 : Fin s → M) (horth : batchDot s M0 D = false) :
    Restriction.Aff B (batchLinear s M0) := by
  cases hp : findPivot s D with
  | none =>
    have one : ∀ (i : Fin s) (e : Fin 4),
        Restriction.Aff B (fun x => entryBit (blockProd x.1 (x.2 i)) e) := by
      intro i e
      have hmem : singleMask s i e ∈ hpGenMasks s D := by
        unfold hpGenMasks; rw [hp]
        exact List.mem_map.mpr ⟨(i, e), mem_allPairs s i e, rfl⟩
      have ha := hB _ hmem
      have heq : batchLinear s (singleMask s i e) = fun x => entryBit (blockProd x.1 (x.2 i)) e :=
        funext (fun x => batchDot_singleMask s i e _)
      exact heq ▸ ha
    have aux : ∀ (n : Nat) (f : Fin n → Fin s),
        Restriction.Aff B (fun x => batchDot n (fun i => M0 (f i)) (fun i => blockProd x.1 (x.2 (f i)))) := by
      intro n
      induction n with
      | zero => intro _; exact .konst false
      | succ n ih =>
        intro f
        have hprev := ih (fun i => f i.castSucc)
        have hlast : Restriction.Aff B (fun x => matDot (M0 (f (Fin.last n))) (blockProd x.1 (x.2 (f (Fin.last n))))) := by
          unfold matDot
          exact .add (aff_xor_const _ (one (f (Fin.last n)) 0))
            (.add (aff_xor_const _ (one (f (Fin.last n)) 1))
              (.add (aff_xor_const _ (one (f (Fin.last n)) 2))
                    (aff_xor_const _ (one (f (Fin.last n)) 3))))
        exact .add hprev hlast
    exact aux s id
  | some piv =>
    let pivSig : Signal (BatchDom s) := fun x => entryBit (blockProd x.1 (x.2 piv.1)) piv.2
    have one : ∀ (i : Fin s) (e : Fin 4),
        Restriction.Aff B (fun x => xor (entryBit (blockProd x.1 (x.2 i)) e)
                                        (entryBit (D i) e && pivSig x)) := by
      intro i e
      have hmem : (if entryBit (D i) e then
          (fun j => MatrixLower.linearSum (singleMask s i e j) (singleMask s piv.1 piv.2 j))
          else singleMask s i e) ∈ hpGenMasks s D := by
        unfold hpGenMasks; rw [hp]
        exact List.mem_map.mpr ⟨(i, e), mem_allPairs s i e, rfl⟩
      have ha := hB _ hmem
      cases hd : entryBit (D i) e
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at ha
        have heq : batchLinear s (singleMask s i e) =
            fun x => xor (entryBit (blockProd x.1 (x.2 i)) e) (false && pivSig x) :=
          funext (fun x => by simp [batchLinear, batchDot_singleMask])
        exact heq ▸ ha
      · simp only [hd, ↓reduceIte] at ha
        have heq : batchLinear s (fun j => MatrixLower.linearSum (singleMask s i e j) (singleMask s piv.1 piv.2 j)) =
            fun x => xor (entryBit (blockProd x.1 (x.2 i)) e) (true && pivSig x) :=
          funext (fun x => by simp [batchLinear, batchDot_add_left, batchDot_singleMask, pivSig])
        exact heq ▸ ha
    have aux : ∀ (n : Nat) (f : Fin n → Fin s),
        Restriction.Aff B (fun x =>
          xor (batchDot n (fun i => M0 (f i)) (fun i => blockProd x.1 (x.2 (f i))))
              (batchDot n (fun i => M0 (f i)) (fun i => D (f i)) && pivSig x)) := by
      intro n
      induction n with
      | zero => intro _; exact .konst false
      | succ n ih =>
        intro f
        have hprev := ih (fun i => f i.castSucc)
        let idx := f (Fin.last n)
        have h0 := aff_xor_const (M0 idx).a (one idx 0)
        have h1 := aff_xor_const (M0 idx).b (one idx 1)
        have h2 := aff_xor_const (M0 idx).c (one idx 2)
        have h3 := aff_xor_const (M0 idx).d (one idx 3)
        have hsum := Restriction.Aff.add hprev (.add h0 (.add h1 (.add h2 h3)))
        have heq : (Restriction.plus
            (fun x => xor (batchDot n (fun i => M0 (f i.castSucc)) (fun i => blockProd x.1 (x.2 (f i.castSucc))))
                 (batchDot n (fun i => M0 (f i.castSucc)) (fun i => D (f i.castSucc)) && pivSig x))
            (Restriction.plus (fun x => (M0 idx).a && xor (entryBit (blockProd x.1 (x.2 idx)) 0) (entryBit (D idx) 0 && pivSig x))
            (Restriction.plus (fun x => (M0 idx).b && xor (entryBit (blockProd x.1 (x.2 idx)) 1) (entryBit (D idx) 1 && pivSig x))
            (Restriction.plus (fun x => (M0 idx).c && xor (entryBit (blockProd x.1 (x.2 idx)) 2) (entryBit (D idx) 2 && pivSig x))
                              (fun x => (M0 idx).d && xor (entryBit (blockProd x.1 (x.2 idx)) 3) (entryBit (D idx) 3 && pivSig x)))))) =
            (fun x => xor (batchDot (n + 1) (fun i => M0 (f i)) (fun i => blockProd x.1 (x.2 (f i))))
                          (batchDot (n + 1) (fun i => M0 (f i)) (fun i => D (f i)) && pivSig x)) := by
          funext x
          simp only [Restriction.plus, batchDot, matDot, entryBit, idx]
          generalize batchDot n (fun i => M0 (f i.castSucc)) (fun i => blockProd x.1 (x.2 (f i.castSucc))) = p1
          generalize batchDot n (fun i => M0 (f i.castSucc)) (fun i => D (f i.castSucc)) = q1
          generalize pivSig x = w
          have hd : ∀ m a b : Bool, (m && xor a (b && w)) = xor (m && a) ((m && b) && w) := by
            intro m a b; cases m <;> cases a <;> cases b <;> cases w <;> rfl
          simp only [hd]
          generalize ((M0 (f (Fin.last n))).a && (blockProd x.1 (x.2 (f (Fin.last n)))).a) = a0
          generalize ((M0 (f (Fin.last n))).b && (blockProd x.1 (x.2 (f (Fin.last n)))).b) = a1
          generalize ((M0 (f (Fin.last n))).c && (blockProd x.1 (x.2 (f (Fin.last n)))).c) = a2
          generalize ((M0 (f (Fin.last n))).d && (blockProd x.1 (x.2 (f (Fin.last n)))).d) = a3
          generalize ((M0 (f (Fin.last n))).a && (D (f (Fin.last n))).a) = d0
          generalize ((M0 (f (Fin.last n))).b && (D (f (Fin.last n))).b) = d1
          generalize ((M0 (f (Fin.last n))).c && (D (f (Fin.last n))).c) = d2
          generalize ((M0 (f (Fin.last n))).d && (D (f (Fin.last n))).d) = d3
          have hx : ∀ x1 x2 y1 y2 : Bool, xor (xor x1 (y1 && w)) (xor x2 (y2 && w)) =
              xor (xor x1 x2) (xor y1 y2 && w) := by
            intro x1 x2 y1 y2; cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases w <;> rfl
          rw [hx a2 a3 d2 d3, hx a1 (xor a2 a3) d1 (xor d2 d3),
              hx a0 (xor a1 (xor a2 a3)) d0 (xor d1 (xor d2 d3)), hx p1 _ q1 _]
        exact heq ▸ hsum
    have hfull := aux s id
    have hfin : (fun x => xor (batchDot s M0 (fun i => blockProd x.1 (x.2 i)))
                              (batchDot s M0 D && pivSig x)) = batchLinear s M0 := by
      funext x; simp [batchLinear, horth]
    exact hfin ▸ hfull

/-! ### 3. Last-block normalization (preserving d) and 3-orbit 6-gate peeling -/

private def rowSym (fl : Bool) : M :=
  if fl then ⟨true, true, false, true⟩ else ⟨true, false, false, true⟩

private def transpM (X : M) : M := ⟨X.a, X.c, X.b, X.d⟩

private def normRowOracle (d : M) : Bool × M :=
  if !d.c && !d.d then
    let q : M :=
      if d.a && !d.b then ⟨true, false, false, true⟩
      else if !d.a && d.b then ⟨false, true, true, false⟩
      else ⟨true, true, false, true⟩
    (false, q)
  else
    let q : M :=
      if d.c && !d.d then ⟨true, false, false, true⟩
      else if !d.c && d.d then ⟨false, true, true, false⟩
      else ⟨true, true, false, true⟩
    let d1 := multiply d q
    (d1.a, q)

private theorem normRowOracle_spec (d : M) (hd : d ≠ Matrix.zero) :
    let (fl, q) := normRowOracle d
    let p := rowSym fl
    let r := MatrixLower.rotate p q d
    det p = true ∧ det q = true ∧
    (r = ⟨true, false, false, false⟩ ∨
     r = ⟨false, false, true, false⟩ ∨
     r = ⟨false, true, true, false⟩) := by
  obtain ⟨a, b, c, e⟩ := d
  cases a <;> cases b <;> cases c <;> cases e
  · exact False.elim (hd rfl)
  all_goals decide

private theorem matDot_rotate_adj (p q X Y : M) :
    matDot (MatrixLower.rotate (transpM p) (transpM q) X) Y =
      matDot X (MatrixLower.rotate p q Y) := by
  rcases p with ⟨pa, pb, pc, pd⟩; rcases q with ⟨qa, qb, qc, qd⟩
  rcases X with ⟨xa, xb, xc, xd⟩; rcases Y with ⟨ya, yb, yc, yd⟩
  -- Prove by separating left (p) and right (q) rotations!
  have hL : ∀ (P U V : M), matDot (multiply (transpM P) U) V = matDot U (multiply P V) := by
    rintro ⟨p1, p2, p3, p4⟩ ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩
    cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;>
    cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;>
    cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> rfl
  have hR : ∀ (Q U V : M), matDot (multiply U (transpM Q)) V = matDot U (multiply V Q) := by
    rintro ⟨q1, q2, q3, q4⟩ ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩
    cases q1 <;> cases q2 <;> cases q3 <;> cases q4 <;>
    cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;>
    cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> rfl
  unfold MatrixLower.rotate
  rw [hL, hR, multiply_assoc]

private theorem rotate_cancel_adj (p q Y : M) (hp : det p = true) (hq : det q = true) :
    MatrixLower.rotate p q (MatrixLower.rotate (adj p) (adj q) Y) = Y := by
  unfold MatrixLower.rotate
  rw [← multiply_assoc, ← multiply_assoc, multiply_adj_right p hp, multiply_id_left,
      multiply_assoc, multiply_adj_left q hq, multiply_id_right]

private def twistLast (s : Nat) (fl : Bool) (q : M) (x : BatchDom (s + 1)) : BatchDom (s + 1) :=
  (x.1, fun i =>
    if i == Fin.last s then
      let A := multiply (adj (rowSym fl)) (blockLeft x.1 (x.2 i))
      ((A.a, A.b, A.c), multiply (x.2 i).2 (adj q))
    else x.2 i)

private theorem blockLeft_twist (fl : Bool) (d : Bool) (blk : BlockIn) :
    let A := multiply (adj (rowSym fl)) (blockLeft d blk)
    blockLeft d ((A.a, A.b, A.c), multiply blk.2 (adj Matrix.zero)) = A := by
  rcases blk with ⟨⟨a, b, c⟩, B⟩
  cases fl <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem twistLast_inputs (s : Nat) (fl : Bool) (q : M) (f : Signal (BatchDom (s + 1)))
    (hf : batchOracleInputs (s + 1) f) :
    Restriction.Aff (batchOracleInputs (s + 1)) (Restriction.pull (twistLast s fl q) f) := by
  rcases hf with ⟨φ, rfl⟩ | ⟨i, hi⟩
  · exact .base _ (Or.inl ⟨φ, rfl⟩)
  · by_cases hlast : i = Fin.last s
    · subst hlast
      have hA : MatrixLower.Ready (batchOracleInputs (s + 1)) (fun x : BatchDom (s + 1) => blockLeft x.1 (x.2 (Fin.last s))) :=
        ⟨.base _ (Or.inr ⟨Fin.last s, Or.inl rfl⟩),
         .base _ (Or.inr ⟨Fin.last s, Or.inr (Or.inl rfl)⟩),
         .base _ (Or.inr ⟨Fin.last s, Or.inr (Or.inr (Or.inl rfl))⟩),
         .base _ (Or.inl ⟨id, rfl⟩)⟩
      have hB : MatrixLower.Ready (batchOracleInputs (s + 1)) (fun x : BatchDom (s + 1) => (x.2 (Fin.last s)).2) :=
        ⟨.base _ (Or.inr ⟨Fin.last s, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩),
         .base _ (Or.inr ⟨Fin.last s, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩),
         .base _ (Or.inr ⟨Fin.last s, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩),
         .base _ (Or.inr ⟨Fin.last s, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩)⟩
      rcases hi with rfl | rfl | rfl | hBp
      · have e : Restriction.pull (twistLast s fl q) (fun x => (x.2 (Fin.last s)).1.1) =
            fun x => (multiply (adj (rowSym fl)) (blockLeft x.1 (x.2 (Fin.last s)))).a :=
          funext (fun x => by simp [Restriction.pull, twistLast])
        exact e ▸ (hA.left (adj (rowSym fl))).a
      · have e : Restriction.pull (twistLast s fl q) (fun x => (x.2 (Fin.last s)).1.2.1) =
            fun x => (multiply (adj (rowSym fl)) (blockLeft x.1 (x.2 (Fin.last s)))).b :=
          funext (fun x => by simp [Restriction.pull, twistLast])
        exact e ▸ (hA.left (adj (rowSym fl))).b
      · have e : Restriction.pull (twistLast s fl q) (fun x => (x.2 (Fin.last s)).1.2.2) =
            fun x => (multiply (adj (rowSym fl)) (blockLeft x.1 (x.2 (Fin.last s)))).c :=
          funext (fun x => by simp [Restriction.pull, twistLast])
        exact e ▸ (hA.left (adj (rowSym fl))).c
      · rcases hBp with rfl | rfl | rfl | rfl
        · have e : Restriction.pull (twistLast s fl q) (fun x => (x.2 (Fin.last s)).2.a) =
              fun x => (multiply (x.2 (Fin.last s)).2 (adj q)).a :=
            funext (fun x => by simp [Restriction.pull, twistLast])
          exact e ▸ (hB.right (adj q)).a
        · have e : Restriction.pull (twistLast s fl q) (fun x => (x.2 (Fin.last s)).2.b) =
              fun x => (multiply (x.2 (Fin.last s)).2 (adj q)).b :=
            funext (fun x => by simp [Restriction.pull, twistLast])
          exact e ▸ (hB.right (adj q)).b
        · have e : Restriction.pull (twistLast s fl q) (fun x => (x.2 (Fin.last s)).2.c) =
              fun x => (multiply (x.2 (Fin.last s)).2 (adj q)).c :=
            funext (fun x => by simp [Restriction.pull, twistLast])
          exact e ▸ (hB.right (adj q)).c
        · have e : Restriction.pull (twistLast s fl q) (fun x => (x.2 (Fin.last s)).2.d) =
              fun x => (multiply (x.2 (Fin.last s)).2 (adj q)).d :=
            funext (fun x => by simp [Restriction.pull, twistLast])
          exact e ▸ (hB.right (adj q)).d
    · have heq : Restriction.pull (twistLast s fl q) f = f := by
        rcases hi with rfl | rfl | rfl | hBp
        · funext x; simp [Restriction.pull, twistLast, hlast]
        · funext x; simp [Restriction.pull, twistLast, hlast]
        · funext x; simp [Restriction.pull, twistLast, hlast]
        · rcases hBp with rfl | rfl | rfl | rfl <;> (funext x; simp [Restriction.pull, twistLast, hlast])
      rw [heq]
      exact .base _ (Or.inr ⟨i, hi⟩)

private theorem aff_unbridge {D : Type} {B : (D → Bool) → Prop} {f : D → Bool}
    (h : PrivateVariables.Aff B f) : Restriction.Aff B f := by
  induction h with
  | const c => exact .konst c
  | signal hf => exact .base _ hf
  | add _ _ ih jh => exact .add ih jh

private theorem program_unbridge {D : Type} {k : Nat} {B : (D → Bool) → Prop} {outs : List (D → Bool)}
    (p : PrivateVariables.Program k B outs) :
    Restriction.Program k B (fun f => f ∈ outs) := by
  induction p with
  | done h => exact .done (fun f hf => aff_unbridge (h f hf))
  | gate hf hg _ ih => exact .gate (aff_unbridge hf) (aff_unbridge hg) ih

private theorem lift_mixed {U : Type} {n : Nat} {C : (U → Bool) → Prop}
    {f : U → Bool} (hf : C f) : Mixed n C (fun z => f z.1) :=
  ⟨f, PrivateVariables.zero n, .signal hf, funext (fun _ => by simp [mix, PrivateVariables.dot_zero])⟩

private theorem aff_eq {D : Type} {B : (D → Bool) → Prop} {f g : D → Bool}
    (h : PrivateVariables.Aff B f) (e : ∀ x, g x = f x) : PrivateVariables.Aff B g :=
  (funext e).symm ▸ h

private theorem priv_mixed {U : Type} (n : Nat) (C : (U → Bool) → Prop) (m : Bits n) :
    Mixed n C (fun z => PrivateVariables.dot n m z.2) :=
  ⟨fun _ => false, m, .const false, funext (fun _ => by simp [mix])⟩

private def snocBlk {s : Nat} (xs : Fin s → BlockIn) (last : BlockIn) : Fin (s + 1) → BlockIn :=
  fun i => if h : i.val < s then xs ⟨i.val, h⟩ else last

private theorem snocBlk_castSucc {s : Nat} (xs : Fin s → BlockIn) (last : BlockIn) (i : Fin s) :
    snocBlk xs last i.castSucc = xs i := by
  simp [snocBlk, i.isLt]

private theorem snocBlk_last {s : Nat} (xs : Fin s → BlockIn) (last : BlockIn) :
    snocBlk xs last (Fin.last s) = last := by
  simp [snocBlk]

private def extZero {s : Nat} (C : Fin s → M) : Fin (s + 1) → M :=
  fun i => if h : i.val < s then C ⟨i.val, h⟩ else Matrix.zero

private theorem batchDot_extZero {s : Nat} (C : Fin s → M) (D : Fin (s + 1) → M) :
    batchDot (s + 1) (extZero C) D = batchDot s C (fun i => D i.castSucc) := by
  simp only [batchDot]
  have h1 : (fun i : Fin s => extZero C i.castSucc) = C := funext (fun i => by simp [extZero, i.isLt])
  have h2 : extZero C (Fin.last s) = Matrix.zero := by simp [extZero]
  rw [h1, h2, matDot_zero_left, Bool.xor_false]

private theorem batchLinear_extZero {s : Nat} (C : Fin s → M) (z : BatchDom s) (last : BlockIn) :
    batchLinear (s + 1) (extZero C) (z.1, snocBlk z.2 last) = batchLinear s C z := by
  simp only [batchLinear, batchDot_extZero]
  congr 1; funext i; rw [snocBlk_castSucc]

private def onlyLast {s : Nat} (X : M) : Fin (s + 1) → M :=
  fun i => if i == Fin.last s then X else Matrix.zero

private theorem batchDot_onlyLast {s : Nat} (X : M) (D : Fin (s + 1) → M) :
    batchDot (s + 1) (onlyLast X) D = matDot X (D (Fin.last s)) := by
  simp only [batchDot]
  have h1 : (fun i : Fin s => onlyLast X i.castSucc) = fun _ => Matrix.zero :=
    funext (fun i => by
      have : (i.castSucc == Fin.last s) = false := beq_false_of_ne (castSucc_ne_last i)
      simp [onlyLast, this])
  have h2 : onlyLast X (Fin.last s) = X := by simp [onlyLast]
  rw [h1, batchDot_zero_left, h2, Bool.false_xor]

/-- Peeling step (Cases 1 & 2: D_last ∈ {E_11, E_21}): eliminate (e, g) [+2],
    (a, b) [+2], (f, h) [+2] from Block `last`, preserving every output of
    `batchHyperplane s D_rest` on the first s blocks. -/
private theorem peel_case12 (s : Nat) (useTop : Bool) (D : Fin (s + 1) → M)
    (hDlast : D (Fin.last s) = if useTop then ⟨false, false, true, false⟩ else ⟨true, false, false, false⟩)
    {k : Nat} (p : Restriction.Program k (batchOracleInputs (s + 1)) (batchHyperplane (s + 1) D)) :
    ∃ r, k = 6 + r ∧
      Restriction.Program r (batchOracleInputs s) (batchHyperplane s (fun i => D i.castSucc)) := by
  let Z := BatchDom s
  let Zc := Z × Bool -- adds c_last
  let U2 := Zc × Bits 2 -- adds (f, h)
  let U4 := U2 × Bits 2 -- adds (a, b)
  let U6 := U4 × Bits 2 -- adds (e, g)
  let C_c : (Zc → Bool) → Prop := fun f =>
    (∃ g, batchOracleInputs s g ∧ f = fun u => g u.1) ∨ f = fun u => u.2
  let M6 := Mixed 2 (Mixed 2 (Mixed 2 C_c))
  let ch : U6 → BatchDom (s + 1) := fun z =>
    (z.1.1.1.1.1, snocBlk z.1.1.1.1.2
      ((z.1.2.1, z.1.2.2.1, z.1.1.1.2), ⟨z.2.1, z.1.1.2.1, z.2.2.1, z.1.1.2.2.1⟩))
  have mapIn (f : Signal (BatchDom (s + 1))) (hf : batchOracleInputs (s + 1) f) :
      PrivateVariables.Aff M6 (Restriction.pull ch f) := by
    have p1 := PrivateVariables.Aff.signal (priv_mixed 2 (Mixed 2 (Mixed 2 C_c)) (true, false, ()))
    have p2 := PrivateVariables.Aff.signal (priv_mixed 2 (Mixed 2 (Mixed 2 C_c)) (false, true, ()))
    have q1 := PrivateVariables.Aff.signal (lift_mixed (n := 2) (priv_mixed 2 (Mixed 2 C_c) (true, false, ())))
    have q2 := PrivateVariables.Aff.signal (lift_mixed (n := 2) (priv_mixed 2 (Mixed 2 C_c) (false, true, ())))
    have r1 := PrivateVariables.Aff.signal (lift_mixed (n := 2) (lift_mixed (n := 2) (priv_mixed 2 C_c (true, false, ()))))
    have r2 := PrivateVariables.Aff.signal (lift_mixed (n := 2) (lift_mixed (n := 2) (priv_mixed 2 C_c (false, true, ()))))
    have hc := PrivateVariables.Aff.signal (lift_mixed (n := 2) (lift_mixed (n := 2) (lift_mixed (n := 2) (C := C_c) (Or.inr rfl))))
    have lift3 : ∀ {g : Z → Bool}, batchOracleInputs s g →
        PrivateVariables.Aff M6 (fun z : U6 => g z.1.1.1.1) :=
      fun hg => .signal (lift_mixed (lift_mixed (lift_mixed (C := C_c) (Or.inl ⟨_, hg, rfl⟩))))
    simp [PrivateVariables.dot] at p1 p2 q1 q2 r1 r2
    rcases hf with ⟨φ, rfl⟩ | ⟨i, hi⟩
    · exact lift3 (Or.inl ⟨φ, rfl⟩)
    · by_cases hlast : i = Fin.last s
      · subst hlast
        rcases hi with rfl | rfl | rfl | hBp
        · exact aff_eq q1 (fun z => by simp [Restriction.pull, ch, snocBlk_last])
        · exact aff_eq q2 (fun z => by simp [Restriction.pull, ch, snocBlk_last])
        · exact aff_eq hc (fun z => by simp [Restriction.pull, ch, snocBlk_last])
        · rcases hBp with rfl | rfl | rfl | rfl
          · exact aff_eq p1 (fun z => by simp [Restriction.pull, ch, snocBlk_last])
          · exact aff_eq r1 (fun z => by simp [Restriction.pull, ch, snocBlk_last])
          · exact aff_eq p2 (fun z => by simp [Restriction.pull, ch, snocBlk_last])
          · exact aff_eq r2 (fun z => by simp [Restriction.pull, ch, snocBlk_last])
      · have hlt : i.val < s := by
          have := i.isLt; have : i.val ≠ s := fun h => hlast (Fin.ext h); omega
        let i' : Fin s := ⟨i.val, hlt⟩
        have hcast : i'.castSucc = i := Fin.ext rfl
        rw [← hcast] at hi
        rcases hi with rfl | rfl | rfl | hBp
        · exact aff_eq (lift3 (Or.inr ⟨i', Or.inl rfl⟩)) (fun z => by simp [Restriction.pull, ch, snocBlk_castSucc])
        · exact aff_eq (lift3 (Or.inr ⟨i', Or.inr (Or.inl rfl)⟩)) (fun z => by simp [Restriction.pull, ch, snocBlk_castSucc])
        · exact aff_eq (lift3 (Or.inr ⟨i', Or.inr (Or.inr (Or.inl rfl))⟩)) (fun z => by simp [Restriction.pull, ch, snocBlk_castSucc])
        · rcases hBp with rfl | rfl | rfl | rfl
          · exact aff_eq (lift3 (Or.inr ⟨i', Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)) (fun z => by simp [Restriction.pull, ch, snocBlk_castSucc])
          · exact aff_eq (lift3 (Or.inr ⟨i', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)) (fun z => by simp [Restriction.pull, ch, snocBlk_castSucc])
          · exact aff_eq (lift3 (Or.inr ⟨i', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩)) (fun z => by simp [Restriction.pull, ch, snocBlk_castSucc])
          · exact aff_eq (lift3 (Or.inr ⟨i', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩)) (fun z => by simp [Restriction.pull, ch, snocBlk_castSucc])
  let Drest : Fin s → M := fun i => D i.castSucc
  let restGens := hpGenMasks s Drest
  let o1 : U6 → Bool := fun z =>
    if useTop then xor (z.1.2.1 && z.2.1) (z.1.2.2.1 && z.2.2.1)
    else xor (z.1.1.1.2 && z.2.1) (z.1.1.1.1.1 && z.2.2.1)
  let o2 : U4 → Bool := fun u => xor (u.2.1 && u.1.2.1) (u.2.2.1 && u.1.2.2.1)
  let o3 : U2 → Bool := fun u => xor (u.1.2 && u.2.1) (u.1.1.1 && u.2.2.1)
  let outs6 : List (U6 → Bool) :=
    o1 :: (fun z => o2 z.1) :: (fun z => o3 z.1.1) ::
      restGens.map (fun C z => batchLinear s C z.1.1.1.1)
  have p1 : PrivateVariables.Program k M6 outs6 := by
    have pp := Restriction.programPull p ch (C := image ch (batchOracleInputs (s + 1))) (fun f hf => .base _ ⟨f, hf, rfl⟩)
    apply HardPair.program_bridge pp (by rintro _ ⟨f, hf, rfl⟩; exact mapIn f hf)
    intro f hf
    simp only [outs6, List.mem_cons, List.mem_map] at hf
    rcases hf with rfl | rfl | rfl | ⟨C, hC, rfl⟩
    · let X1 : M := if useTop then ⟨true, false, false, false⟩ else ⟨false, false, true, false⟩
      refine ⟨batchLinear (s + 1) (onlyLast X1), ⟨onlyLast X1, ?_, rfl⟩, ?_⟩
      · rw [batchDot_onlyLast, hDlast]; cases useTop <;> decide
      · funext z
        simp only [Restriction.pull, batchLinear, batchDot_onlyLast, ch, snocBlk_last,
                   blockProd, blockLeft, Matrix.multiply, Matrix.dot, o1, X1]
        cases useTop <;> simp [matDot]
    · refine ⟨batchLinear (s + 1) (onlyLast ⟨false, true, false, false⟩),
              ⟨onlyLast ⟨false, true, false, false⟩, ?_, rfl⟩, ?_⟩
      · rw [batchDot_onlyLast, hDlast]; cases useTop <;> decide
      · funext z
        simp only [Restriction.pull, batchLinear, batchDot_onlyLast, ch, snocBlk_last,
                   blockProd, blockLeft, Matrix.multiply, Matrix.dot, o2, matDot]
        simp
    · refine ⟨batchLinear (s + 1) (onlyLast ⟨false, false, false, true⟩),
              ⟨onlyLast ⟨false, false, false, true⟩, ?_, rfl⟩, ?_⟩
      · rw [batchDot_onlyLast, hDlast]; cases useTop <;> decide
      · funext z
        simp only [Restriction.pull, batchLinear, batchDot_onlyLast, ch, snocBlk_last,
                   blockProd, blockLeft, Matrix.multiply, Matrix.dot, o3, matDot]
        simp
    · refine ⟨batchLinear (s + 1) (extZero C), ⟨extZero C, ?_, rfl⟩, ?_⟩
      · rw [batchDot_extZero]; exact hpGenMasks_orth s Drest C hC
      · funext z; exact (batchLinear_extZero C z.1.1.1.1 _).symm
  -- Step 1: eliminate (e, g) [+2]
  let c1 : U4 → Bits 2 := fun u =>
    if useTop then (u.2.1, u.2.2.1, ()) else (u.1.1.2, u.1.1.1.1, ())
  have surj1 : ∀ t : Bits 2, ∃ u : U4, c1 u = t := by
    rintro ⟨t1, t2, ⟨⟩⟩
    cases useTop
    · exact ⟨((( (t2, fun _ => ((false, false, false), Matrix.zero)), t1), (false, false, ())), (false, false, ())), rfl⟩
    · exact ⟨((( (false, fun _ => ((false, false, false), Matrix.zero)), false), (false, false, ())), (t1, t2, ())), rfl⟩
  have eq1 : (fun z : U4 × Bits 2 => PrivateVariables.target 2 (fun _ => false) c1 z.1 z.2) = o1 := by
    funext ⟨⟨⟨⟨z, c⟩, f, h, ⟨⟩⟩, a, b, ⟨⟩⟩, e, g, ⟨⟩⟩
    cases useTop <;> simp [PrivateVariables.target, c1, o1, PrivateVariables.dot]
  obtain ⟨r1, _, hr1, p2⟩ := eliminate_section k 2 (Mixed 2 (Mixed 2 C_c))
    (fun _ => false) c1 surj1 outs6 (eq1 ▸ .head _) p1
  let outs4 : List (U4 → Bool) :=
    o2 :: (fun u => o3 u.1) :: restGens.map (fun C u => batchLinear s C u.1.1.1)
  have p2' : PrivateVariables.Program r1 (Mixed 2 (Mixed 2 C_c)) outs4 := by
    apply p2.outputs
    intro f hf
    simp only [outs4, List.mem_cons, List.mem_map] at hf
    rcases hf with rfl | rfl | ⟨C, hC, rfl⟩
    · exact List.mem_map.mpr ⟨_, .tail _ (.head _), rfl⟩
    · exact List.mem_map.mpr ⟨_, .tail _ (.tail _ (.head _)), rfl⟩
    · exact List.mem_map.mpr ⟨_, .tail _ (.tail _ (.tail _ (List.mem_map.mpr ⟨C, hC, rfl⟩))), rfl⟩
  -- Step 2: eliminate (a, b) [+2]
  let c2 : U2 → Bits 2 := fun u => (u.2.1, u.2.2.1, ())
  have surj2 : ∀ t : Bits 2, ∃ u : U2, c2 u = t := by
    rintro ⟨t1, t2, ⟨⟩⟩
    exact ⟨(((false, fun _ => ((false, false, false), Matrix.zero)), false), (t1, t2, ())), rfl⟩
  have eq2 : (fun z : U2 × Bits 2 => PrivateVariables.target 2 (fun _ => false) c2 z.1 z.2) = o2 := by
    funext ⟨⟨⟨z, c⟩, f, h, ⟨⟩⟩, a, b, ⟨⟩⟩
    simp [PrivateVariables.target, c2, o2, PrivateVariables.dot, Bool.and_comm]
  obtain ⟨r2, _, hr2, p3⟩ := eliminate_section r1 2 (Mixed 2 C_c)
    (fun _ => false) c2 surj2 outs4 (eq2 ▸ .head _) p2'
  let outs2 : List (U2 → Bool) := o3 :: restGens.map (fun C u => batchLinear s C u.1.1)
  have p3' : PrivateVariables.Program r2 (Mixed 2 C_c) outs2 := by
    apply p3.outputs
    intro f hf
    simp only [outs2, List.mem_cons, List.mem_map] at hf
    rcases hf with rfl | ⟨C, hC, rfl⟩
    · exact List.mem_map.mpr ⟨_, .tail _ (.head _), rfl⟩
    · exact List.mem_map.mpr ⟨_, .tail _ (.tail _ (List.mem_map.mpr ⟨C, hC, rfl⟩)), rfl⟩
  -- Step 3: eliminate (f, h) [+2]
  let c3 : Zc → Bits 2 := fun u => (u.2, u.1.1, ())
  have surj3 : ∀ t : Bits 2, ∃ u : Zc, c3 u = t := by
    rintro ⟨t1, t2, ⟨⟩⟩
    exact ⟨((t2, fun _ => ((false, false, false), Matrix.zero)), t1), rfl⟩
  have eq3 : (fun z : Zc × Bits 2 => PrivateVariables.target 2 (fun _ => false) c3 z.1 z.2) = o3 := by
    funext ⟨⟨z, c⟩, f, h, ⟨⟩⟩
    simp [PrivateVariables.target, c3, o3, PrivateVariables.dot]
  obtain ⟨r3, _, hr3, p4⟩ := eliminate_section r2 2 C_c
    (fun _ => false) c3 surj3 outs2 (eq3 ▸ .head _) p3'
  -- Specialize c_last := false to return to `batchOracleInputs s`.
  have p4r := program_unbridge p4
  have p5 := Restriction.programPull p4r (fun z : Z => (z, false)) (C := batchOracleInputs s) (by
    rintro f (⟨g, hg, rfl⟩ | rfl)
    · exact .base g hg
    · exact .konst false)
  refine ⟨r3, by omega, ?_⟩
  apply Restriction.decode p5
  rintro f ⟨M0, hM0, rfl⟩
  apply hpGenMasks_span Drest _ M0 hM0
  intro C hC
  apply Restriction.Aff.base
  refine ⟨fun u : Zc => batchLinear s C u.1,
    List.mem_map.mpr ⟨_, .tail _ (List.mem_map.mpr ⟨C, hC, rfl⟩), rfl⟩, rfl⟩

/-- Peeling step (Case 3: D_last = E_12 + E_21): eliminate (a, b, e, g) [+4]
    from b_last ⊕ c_last = af + bh + ce + dg, then (f, h) [+2] from d_last = cf + dh,
    preserving every output of `batchHyperplane s D_rest` on the first s blocks. -/
private theorem peel_case3 (s : Nat) (D : Fin (s + 1) → M)
    (hDlast : D (Fin.last s) = ⟨false, true, true, false⟩)
    {k : Nat} (p : Restriction.Program k (batchOracleInputs (s + 1)) (batchHyperplane (s + 1) D)) :
    ∃ r, k = 6 + r ∧
      Restriction.Program r (batchOracleInputs s) (batchHyperplane s (fun i => D i.castSucc)) := by
  let Z := BatchDom s
  let Zc := Z × Bool -- adds c_last
  let U2 := Zc × Bits 2 -- adds (f, h)
  let U6 := U2 × Bits 4 -- adds (a, b, e, g)
  let C_c : (Zc → Bool) → Prop := fun f =>
    (∃ g, batchOracleInputs s g ∧ f = fun u => g u.1) ∨ f = fun u => u.2
  let M6 := Mixed 4 (Mixed 2 C_c)
  let ch : U6 → BatchDom (s + 1) := fun z =>
    (z.1.1.1.1, snocBlk z.1.1.1.2
      ((z.2.1, z.2.2.1, z.1.1.2), ⟨z.2.2.2.1, z.1.2.1, z.2.2.2.2.1, z.1.2.2.1⟩))
  have mapIn (f : Signal (BatchDom (s + 1))) (hf : batchOracleInputs (s + 1) f) :
      PrivateVariables.Aff M6 (Restriction.pull ch f) := by
    have v1 := PrivateVariables.Aff.signal (priv_mixed 4 (Mixed 2 C_c) (true, false, false, false, ()))
    have v2 := PrivateVariables.Aff.signal (priv_mixed 4 (Mixed 2 C_c) (false, true, false, false, ()))
    have v3 := PrivateVariables.Aff.signal (priv_mixed 4 (Mixed 2 C_c) (false, false, true, false, ()))
    have v4 := PrivateVariables.Aff.signal (priv_mixed 4 (Mixed 2 C_c) (false, false, false, true, ()))
    have r1 := PrivateVariables.Aff.signal (lift_mixed (n := 4) (priv_mixed 2 C_c (true, false, ())))
    have r2 := PrivateVariables.Aff.signal (lift_mixed (n := 4) (priv_mixed 2 C_c (false, true, ())))
    have hc := PrivateVariables.Aff.signal (lift_mixed (n := 4) (lift_mixed (n := 2) (C := C_c) (Or.inr rfl)))
    have lift2 : ∀ {g : Z → Bool}, batchOracleInputs s g →
        PrivateVariables.Aff M6 (fun z : U6 => g z.1.1.1) :=
      fun hg => .signal (lift_mixed (lift_mixed (C := C_c) (Or.inl ⟨_, hg, rfl⟩)))
    simp [PrivateVariables.dot] at v1 v2 v3 v4 r1 r2
    rcases hf with ⟨φ, rfl⟩ | ⟨i, hi⟩
    · exact lift2 (Or.inl ⟨φ, rfl⟩)
    · by_cases hlast : i = Fin.last s
      · subst hlast
        rcases hi with rfl | rfl | rfl | hBp
        · exact aff_eq v1 (fun z => by simp [Restriction.pull, ch, snocBlk_last])
        · exact aff_eq v2 (fun z => by simp [Restriction.pull, ch, snocBlk_last])
        · exact aff_eq hc (fun z => by simp [Restriction.pull, ch, snocBlk_last])
        · rcases hBp with rfl | rfl | rfl | rfl
          · exact aff_eq v3 (fun z => by simp [Restriction.pull, ch, snocBlk_last])
          · exact aff_eq r1 (fun z => by simp [Restriction.pull, ch, snocBlk_last])
          · exact aff_eq v4 (fun z => by simp [Restriction.pull, ch, snocBlk_last])
          · exact aff_eq r2 (fun z => by simp [Restriction.pull, ch, snocBlk_last])
      · have hlt : i.val < s := by
          have := i.isLt; have : i.val ≠ s := fun h => hlast (Fin.ext h); omega
        let i' : Fin s := ⟨i.val, hlt⟩
        have hcast : i'.castSucc = i := Fin.ext rfl
        rw [← hcast] at hi
        rcases hi with rfl | rfl | rfl | hBp
        · exact aff_eq (lift2 (Or.inr ⟨i', Or.inl rfl⟩)) (fun z => by simp [Restriction.pull, ch, snocBlk_castSucc])
        · exact aff_eq (lift2 (Or.inr ⟨i', Or.inr (Or.inl rfl)⟩)) (fun z => by simp [Restriction.pull, ch, snocBlk_castSucc])
        · exact aff_eq (lift2 (Or.inr ⟨i', Or.inr (Or.inr (Or.inl rfl))⟩)) (fun z => by simp [Restriction.pull, ch, snocBlk_castSucc])
        · rcases hBp with rfl | rfl | rfl | rfl
          · exact aff_eq (lift2 (Or.inr ⟨i', Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)) (fun z => by simp [Restriction.pull, ch, snocBlk_castSucc])
          · exact aff_eq (lift2 (Or.inr ⟨i', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)) (fun z => by simp [Restriction.pull, ch, snocBlk_castSucc])
          · exact aff_eq (lift2 (Or.inr ⟨i', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩)) (fun z => by simp [Restriction.pull, ch, snocBlk_castSucc])
          · exact aff_eq (lift2 (Or.inr ⟨i', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩)) (fun z => by simp [Restriction.pull, ch, snocBlk_castSucc])
  let Drest : Fin s → M := fun i => D i.castSucc
  let restGens := hpGenMasks s Drest
  let o1 : U6 → Bool := fun z =>
    xor (xor (z.2.1 && z.1.2.1) (z.2.2.1 && z.1.2.2.1))
        (xor (z.1.1.2 && z.2.2.2.1) (z.1.1.1.1 && z.2.2.2.2.1))
  let o2 : U2 → Bool := fun u => xor (u.1.2 && u.2.1) (u.1.1.1 && u.2.2.1)
  let outs6 : List (U6 → Bool) :=
    o1 :: (fun z => o2 z.1) :: restGens.map (fun C z => batchLinear s C z.1.1.1)
  have p1 : PrivateVariables.Program k M6 outs6 := by
    have pp := Restriction.programPull p ch (C := image ch (batchOracleInputs (s + 1))) (fun f hf => .base _ ⟨f, hf, rfl⟩)
    apply HardPair.program_bridge pp (by rintro _ ⟨f, hf, rfl⟩; exact mapIn f hf)
    intro f hf
    simp only [outs6, List.mem_cons, List.mem_map] at hf
    rcases hf with rfl | rfl | ⟨C, hC, rfl⟩
    · refine ⟨batchLinear (s + 1) (onlyLast ⟨false, true, true, false⟩),
              ⟨onlyLast ⟨false, true, true, false⟩, ?_, rfl⟩, ?_⟩
      · rw [batchDot_onlyLast, hDlast]; decide
      · funext z
        simp only [Restriction.pull, batchLinear, batchDot_onlyLast, ch, snocBlk_last,
                   blockProd, blockLeft, Matrix.multiply, Matrix.dot, o1, matDot]
        simp
    · refine ⟨batchLinear (s + 1) (onlyLast ⟨false, false, false, true⟩),
              ⟨onlyLast ⟨false, false, false, true⟩, ?_, rfl⟩, ?_⟩
      · rw [batchDot_onlyLast, hDlast]; decide
      · funext z
        simp only [Restriction.pull, batchLinear, batchDot_onlyLast, ch, snocBlk_last,
                   blockProd, blockLeft, Matrix.multiply, Matrix.dot, o2, matDot]
        simp
    · refine ⟨batchLinear (s + 1) (extZero C), ⟨extZero C, ?_, rfl⟩, ?_⟩
      · rw [batchDot_extZero]; exact hpGenMasks_orth s Drest C hC
      · funext z; exact (batchLinear_extZero C z.1.1.1 _).symm
  -- Step 1: eliminate (a, b, e, g) [+4]
  let c1 : U2 → Bits 4 := fun u => (u.2.1, u.2.2.1, u.1.2, u.1.1.1, ())
  have surj1 : ∀ t : Bits 4, ∃ u : U2, c1 u = t := by
    rintro ⟨t1, t2, t3, t4, ⟨⟩⟩
    exact ⟨(((t4, fun _ => ((false, false, false), Matrix.zero)), t3), (t1, t2, ())), rfl⟩
  have eq1 : (fun z : U2 × Bits 4 => PrivateVariables.target 4 (fun _ => false) c1 z.1 z.2) = o1 := by
    funext ⟨⟨⟨⟨d, bs⟩, c⟩, f, h, ⟨⟩⟩, a, b, e, g, ⟨⟩⟩
    cases d <;> cases c <;> cases f <;> cases h <;>
      cases a <;> cases b <;> cases e <;> cases g <;> rfl
  obtain ⟨r1, _, hr1, p2⟩ := eliminate_section k 4 (Mixed 2 C_c)
    (fun _ => false) c1 surj1 outs6 (eq1 ▸ .head _) p1
  let outs2 : List (U2 → Bool) := o2 :: restGens.map (fun C u => batchLinear s C u.1.1)
  have p2' : PrivateVariables.Program r1 (Mixed 2 C_c) outs2 := by
    apply p2.outputs
    intro f hf
    simp only [outs2, List.mem_cons, List.mem_map] at hf
    rcases hf with rfl | ⟨C, hC, rfl⟩
    · exact List.mem_map.mpr ⟨_, .tail _ (.head _), rfl⟩
    · exact List.mem_map.mpr ⟨_, .tail _ (.tail _ (List.mem_map.mpr ⟨C, hC, rfl⟩)), rfl⟩
  -- Step 2: eliminate (f, h) [+2]
  let c2 : Zc → Bits 2 := fun u => (u.2, u.1.1, ())
  have surj2 : ∀ t : Bits 2, ∃ u : Zc, c2 u = t := by
    rintro ⟨t1, t2, ⟨⟩⟩
    exact ⟨((t2, fun _ => ((false, false, false), Matrix.zero)), t1), rfl⟩
  have eq2 : (fun z : Zc × Bits 2 => PrivateVariables.target 2 (fun _ => false) c2 z.1 z.2) = o2 := by
    funext ⟨⟨z, c⟩, f, h, ⟨⟩⟩
    simp [PrivateVariables.target, c2, o2, PrivateVariables.dot]
  obtain ⟨r2, _, hr2, p3⟩ := eliminate_section r1 2 C_c
    (fun _ => false) c2 surj2 outs2 (eq2 ▸ .head _) p2'
  have p3r := program_unbridge p3
  have p4 := Restriction.programPull p3r (fun z : Z => (z, false)) (C := batchOracleInputs s) (by
    rintro f (⟨g, hg, rfl⟩ | rfl)
    · exact .base g hg
    · exact .konst false)
  refine ⟨r2, by omega, ?_⟩
  apply Restriction.decode p4
  rintro f ⟨M0, hM0, rfl⟩
  apply hpGenMasks_span Drest _ M0 hM0
  intro C hC
  apply Restriction.Aff.base
  refine ⟨fun u : Zc => batchLinear s C u.1,
    List.mem_map.mpr ⟨_, .tail _ (List.mem_map.mpr ⟨C, hC, rfl⟩), rfl⟩, rfl⟩

/-- Peel ANY active block (where D_i ≠ 0), costing +6 gates and leaving the
    corresponding hyperplane on the remaining s blocks. -/
private theorem peel_active_block (s : Nat) (D : Fin (s + 1) → M)
    (i0 : Fin (s + 1)) (hactive : D i0 ≠ Matrix.zero)
    {k : Nat} (p : Restriction.Program k (batchOracleInputs (s + 1)) (batchHyperplane (s + 1) D)) :
    ∃ (r : Nat) (D' : Fin s → M), k = 6 + r ∧
      Restriction.Program r (batchOracleInputs s) (batchHyperplane s D') := by
  -- Step 1: swap block `i0` into `Fin.last s`.
  let sw := swapLast s i0
  let swDom : BatchDom (s + 1) → BatchDom (s + 1) := fun x => (x.1, x.2 ∘ sw)
  let D1 : Fin (s + 1) → M := D ∘ sw
  have hD1last : D1 (Fin.last s) ≠ Matrix.zero := by
    have hsw : sw (Fin.last s) = i0 := by
      unfold sw swapLast
      by_cases h : Fin.last s = i0
      · subst h; simp
      · have hne : (Fin.last s == i0) = false := beq_false_of_ne h
        simp [hne]
    simpa [D1, Function.comp_apply, hsw] using hactive
  have p1 : Restriction.Program k (batchOracleInputs (s + 1)) (batchHyperplane (s + 1) D1) := by
    have pp := Restriction.programPull p swDom (C := batchOracleInputs (s + 1)) (by
      rintro f (⟨φ, rfl⟩ | ⟨i, hi⟩)
      · exact .base _ (Or.inl ⟨φ, rfl⟩)
      · rcases hi with rfl | rfl | rfl | hBp
        · exact .base _ (Or.inr ⟨sw i, Or.inl rfl⟩)
        · exact .base _ (Or.inr ⟨sw i, Or.inr (Or.inl rfl)⟩)
        · exact .base _ (Or.inr ⟨sw i, Or.inr (Or.inr (Or.inl rfl))⟩)
        · rcases hBp with rfl | rfl | rfl | rfl
          · exact .base _ (Or.inr ⟨sw i, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)
          · exact .base _ (Or.inr ⟨sw i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
          · exact .base _ (Or.inr ⟨sw i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩)
          · exact .base _ (Or.inr ⟨sw i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩))
    apply Restriction.decode pp
    rintro f ⟨C, hCD, rfl⟩
    apply Restriction.Aff.base
    refine ⟨batchLinear (s + 1) (C ∘ sw), ⟨C ∘ sw, ?_, rfl⟩, ?_⟩
    · have := batchDot_swapLast s i0 C D1
      have hDD : D1 ∘ sw = D := funext (fun i => by simp [D1, sw, swapLast_invol])
      rw [hDD] at this
      rw [this, hCD]
    · funext x
      exact (batchDot_swapLast s i0 C (fun i => blockProd x.1 (x.2 i))).symm
  -- Step 2: normalize `D1 (Fin.last s)` via `normRowOracle` (preserving `d`).
  let fl := (normRowOracle (D1 (Fin.last s))).1
  let q := (normRowOracle (D1 (Fin.last s))).2
  let pm := rowSym fl
  have hspec := normRowOracle_spec (D1 (Fin.last s)) hD1last
  change det pm = true ∧ det q = true ∧
    (MatrixLower.rotate pm q (D1 (Fin.last s)) = ⟨true, false, false, false⟩ ∨
     MatrixLower.rotate pm q (D1 (Fin.last s)) = ⟨false, false, true, false⟩ ∨
     MatrixLower.rotate pm q (D1 (Fin.last s)) = ⟨false, true, true, false⟩) at hspec
  let D2 : Fin (s + 1) → M := fun i =>
    if i == Fin.last s then MatrixLower.rotate pm q (D1 (Fin.last s)) else D1 i
  have p2 : Restriction.Program k (batchOracleInputs (s + 1)) (batchHyperplane (s + 1) D2) := by
    have pp := Restriction.programPull p1 (twistLast s fl q) (twistLast_inputs s fl q)
    apply Restriction.decode pp
    rintro f ⟨C, hCD2, rfl⟩
    let Cpre : Fin (s + 1) → M := fun i =>
      if i == Fin.last s then MatrixLower.rotate (transpM pm) (transpM q) (C (Fin.last s)) else C i
    apply Restriction.Aff.base
    refine ⟨batchLinear (s + 1) Cpre, ⟨Cpre, ?_, rfl⟩, ?_⟩
    · simp only [batchDot] at hCD2 ⊢
      have h1 : (fun i : Fin s => Cpre i.castSucc) = (fun i => C i.castSucc) :=
        funext (fun i => by simp [Cpre, castSucc_ne_last i])
      have h2 : (fun i : Fin s => D2 i.castSucc) = (fun i => D1 i.castSucc) :=
        funext (fun i => by simp [D2, castSucc_ne_last i])
      rw [h1]
      rw [h2] at hCD2
      simp only [Cpre, D2, beq_self_eq_true, ↓reduceIte] at hCD2 ⊢
      rw [matDot_rotate_adj]
      exact hCD2
    · funext x
      simp only [Restriction.pull, batchLinear, batchDot]
      have h1 : (fun i : Fin s => Cpre i.castSucc) = (fun i => C i.castSucc) :=
        funext (fun i => by simp [Cpre, castSucc_ne_last i])
      have h2 : (fun i : Fin s => blockProd (twistLast s fl q x).1 ((twistLast s fl q x).2 i.castSucc)) =
          (fun i : Fin s => blockProd x.1 (x.2 i.castSucc)) :=
        funext (fun i => by simp [twistLast, castSucc_ne_last i])
      rw [h1, h2]
      simp only [Cpre, beq_self_eq_true, ↓reduceIte]
      have hprod : blockProd (twistLast s fl q x).1 ((twistLast s fl q x).2 (Fin.last s)) =
          MatrixLower.rotate (adj pm) (adj q) (blockProd x.1 (x.2 (Fin.last s))) := by
        simp only [twistLast, beq_self_eq_true, ↓reduceIte, blockProd, MatrixLower.rotate]
        have hbl := blockLeft_twist fl x.1 (x.2 (Fin.last s))
        dsimp only at hbl
        have hbl' : blockLeft x.1 (((multiply (adj pm) (blockLeft x.1 (x.2 (Fin.last s)))).a,
            (multiply (adj pm) (blockLeft x.1 (x.2 (Fin.last s)))).b,
            (multiply (adj pm) (blockLeft x.1 (x.2 (Fin.last s)))).c),
            multiply (x.2 (Fin.last s)).2 (adj q)) =
            multiply (adj pm) (blockLeft x.1 (x.2 (Fin.last s))) := hbl
        rw [hbl', multiply_assoc, ← multiply_assoc (blockLeft _ _)]
      rw [hprod, matDot_rotate_adj, rotate_cancel_adj pm q _ hspec.1 hspec.2.1]
  -- Step 3: peel the normalized last block in all 3 orbits!
  rcases hspec.2.2 with h1 | h2 | h3
  · obtain ⟨r, hr, pr⟩ := peel_case12 s false D2 (by simp [D2, h1]) p2
    exact ⟨r, fun i => D2 i.castSucc, hr, pr⟩
  · obtain ⟨r, hr, pr⟩ := peel_case12 s true D2 (by simp [D2, h2]) p2
    exact ⟨r, fun i => D2 i.castSucc, hr, pr⟩
  · obtain ⟨r, hr, pr⟩ := peel_case3 s D2 (by simp [D2, h3]) p2
    exact ⟨r, fun i => D2 i.castSucc, hr, pr⟩

/-! ### 4. Base case s = 2 from ShareLower and induction for all s ≥ 2 -/

private def checkOrthOne (norm : Nat) : Bool :=
  (hpGens [1, 2, 4, 8, 16, 32, 64, 128] norm).all (fun h => !(dot8 h norm))

private def checkOrthRange : Nat → Nat → Nat → Bool
  | 0, lo, len => if len == 0 then true else checkOrthOne lo
  | fuel + 1, lo, len =>
    if len <= 1 then (if len == 0 then true else checkOrthOne lo)
    else
      let half := len / 2
      checkOrthRange fuel lo half && checkOrthRange fuel (lo + half) (len - half)

private theorem checkOrthRange_sound :
    ∀ fuel lo len, checkOrthRange fuel lo len = true → len ≤ 2 ^ fuel →
    ∀ i, lo ≤ i → i < lo + len → checkOrthOne i = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len hchk hlen i hlo hhi
    have h1 : len = 1 := by omega
    subst h1
    have hi : i = lo := by omega
    rw [hi]
    simpa [checkOrthRange] using hchk
  | succ fuel ih =>
    intro lo len hchk hlen i hlo hhi
    simp only [checkOrthRange] at hchk
    split at hchk
    · have h1 : len = 1 := by omega
      subst h1
      have hi : i = lo := by omega
      rw [hi]
      simpa using hchk
    · simp only [Bool.and_eq_true] at hchk
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
      by_cases hlt : i < lo + len / 2
      · exact ih lo (len / 2) hchk.1 (by omega) i hlo hlt
      · exact ih (lo + len / 2) (len - len / 2) hchk.2 (by omega) i (by omega) (by omega)

private theorem hpGens_root_orth (norm : Nat) (hlt : norm < 256) :
    (hpGens [1, 2, 4, 8, 16, 32, 64, 128] norm).all (fun h => !(dot8 h norm)) = true :=
  checkOrthRange_sound 8 0 256 (by decide) (by decide) norm (Nat.zero_le norm) (by omega)

private def toBatch2 (x : SEDom) : BatchDom 2 :=
  (x.1 6, fun i =>
    if i.val == 0 then
      ((x.1 0, x.1 1, x.1 2), ⟨x.2 0, x.2 1, x.2 2, x.2 3⟩)
    else
      ((x.1 3, x.1 4, x.1 5), ⟨x.2 4, x.2 5, x.2 6, x.2 7⟩))

private def unpack2 (m : Nat) : Fin 2 → M := fun i =>
  if i.val == 0 then ⟨b0 m, b1 m, b2 m, b3 m⟩ else ⟨b4 m, b5 m, b6 m, b7 m⟩

private theorem toBatch2_inputs (f : Signal (BatchDom 2)) (hf : batchOracleInputs 2 f) :
    Restriction.Aff seOracleInputs (Restriction.pull toBatch2 f) := by
  rcases hf with ⟨φ, rfl⟩ | ⟨⟨iv, hiv⟩, hi⟩
  · exact .base _ (Or.inl ⟨φ, rfl⟩)
  · match iv, hiv with
    | 0, _ =>
      rcases hi with rfl | rfl | rfl | hBp
      · exact .base _ (Or.inr (Or.inl ⟨0, rfl⟩))
      · exact .base _ (Or.inr (Or.inl ⟨1, rfl⟩))
      · exact .base _ (Or.inr (Or.inl ⟨2, rfl⟩))
      · rcases hBp with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inr (Or.inr ⟨0, rfl⟩))
        · exact .base _ (Or.inr (Or.inr ⟨1, rfl⟩))
        · exact .base _ (Or.inr (Or.inr ⟨2, rfl⟩))
        · exact .base _ (Or.inr (Or.inr ⟨3, rfl⟩))
    | 1, _ =>
      rcases hi with rfl | rfl | rfl | hBp
      · exact .base _ (Or.inr (Or.inl ⟨3, rfl⟩))
      · exact .base _ (Or.inr (Or.inl ⟨4, rfl⟩))
      · exact .base _ (Or.inr (Or.inl ⟨5, rfl⟩))
      · rcases hBp with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inr (Or.inr ⟨4, rfl⟩))
        · exact .base _ (Or.inr (Or.inr ⟨5, rfl⟩))
        · exact .base _ (Or.inr (Or.inr ⟨6, rfl⟩))
        · exact .base _ (Or.inr (Or.inr ⟨7, rfl⟩))

private theorem batchLinear_toBatch2 (m : Nat) (x : SEDom) :
    batchLinear 2 (unpack2 m) (toBatch2 x) = outMask m x := by
  simp only [batchLinear, batchDot, unpack2, toBatch2, matDot, blockProd, blockLeft,
             Matrix.multiply, Matrix.dot, outMask, outBit, Bool.false_xor, Bool.xor_assoc]
  rfl

private theorem pack8_lt256 (c0 c1 c2 c3 c4 c5 c6 c7 : Bool) :
    pack8 c0 c1 c2 c3 c4 c5 c6 c7 < 256 := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;>
  cases c4 <;> cases c5 <;> cases c6 <;> cases c7 <;> decide

private theorem dot8_pack8_eq (m : Nat) (D : Fin 2 → M) :
    dot8 m (pack8 (D 0).a (D 0).b (D 0).c (D 0).d (D 1).a (D 1).b (D 1).c (D 1).d) =
      batchDot 2 (unpack2 m) D := by
  have hb : ∀ c0 c1 c2 c3 c4 c5 c6 c7 : Bool,
      b0 (pack8 c0 c1 c2 c3 c4 c5 c6 c7) = c0 ∧ b1 (pack8 c0 c1 c2 c3 c4 c5 c6 c7) = c1 ∧
      b2 (pack8 c0 c1 c2 c3 c4 c5 c6 c7) = c2 ∧ b3 (pack8 c0 c1 c2 c3 c4 c5 c6 c7) = c3 ∧
      b4 (pack8 c0 c1 c2 c3 c4 c5 c6 c7) = c4 ∧ b5 (pack8 c0 c1 c2 c3 c4 c5 c6 c7) = c5 ∧
      b6 (pack8 c0 c1 c2 c3 c4 c5 c6 c7) = c6 ∧ b7 (pack8 c0 c1 c2 c3 c4 c5 c6 c7) = c7 := by
    intro c0 c1 c2 c3 c4 c5 c6 c7
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;>
    cases c4 <;> cases c5 <;> cases c6 <;> cases c7 <;> decide
  have h := hb (D 0).a (D 0).b (D 0).c (D 0).d (D 1).a (D 1).b (D 1).c (D 1).d
  simp only [dot8, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
             h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, batchDot, unpack2, matDot,
             Bool.false_xor, Bool.xor_assoc]
  rfl

private theorem base_hyperplane_s2 (D : Fin 2 → M) (hD : ∃ i : Fin 2, D i ≠ Matrix.zero)
    {k : Nat} (p : Restriction.Program k (batchOracleInputs 2) (batchHyperplane 2 D)) :
    13 ≤ k := by
  let norm := pack8 (D 0).a (D 0).b (D 0).c (D 0).d (D 1).a (D 1).b (D 1).c (D 1).d
  have hlt : norm < 256 := pack8_lt256 _ _ _ _ _ _ _ _
  have hpos : 1 ≤ norm := by
    apply Classical.byContradiction
    intro h0
    have hz : norm = 0 := by omega
    have hzero : ∀ c0 c1 c2 c3 c4 c5 c6 c7 : Bool,
        pack8 c0 c1 c2 c3 c4 c5 c6 c7 = 0 →
        c0 = false ∧ c1 = false ∧ c2 = false ∧ c3 = false ∧
        c4 = false ∧ c5 = false ∧ c6 = false ∧ c7 = false := by
      intro c0 c1 c2 c3 c4 c5 c6 c7
      cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;>
      cases c4 <;> cases c5 <;> cases c6 <;> cases c7 <;> decide
    have hall := hzero _ _ _ _ _ _ _ _ hz
    obtain ⟨⟨iv, hiv⟩, hne⟩ := hD
    match iv, hiv with
    | 0, _ =>
      apply hne
      rcases h0' : D 0 with ⟨a, b, c, d⟩
      rw [h0'] at hall
      change D 0 = Matrix.zero
      rw [h0']
      simp only [Matrix.zero, M.mk.injEq]
      exact ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1⟩
    | 1, _ =>
      apply hne
      rcases h1' : D 1 with ⟨a, b, c, d⟩
      rw [h1'] at hall
      change D 1 = Matrix.zero
      rw [h1']
      simp only [Matrix.zero, M.mk.injEq]
      exact ⟨hall.2.2.2.2.1, hall.2.2.2.2.2.1, hall.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2⟩
  have pSE : Restriction.Program k seOracleInputs
      (outSpace (hpGens [1, 2, 4, 8, 16, 32, 64, 128] norm)) := by
    have pp := Restriction.programPull p toBatch2 toBatch2_inputs
    apply Restriction.decode pp
    rintro f ⟨h, hh, rfl⟩
    apply Restriction.Aff.base
    refine ⟨batchLinear 2 (unpack2 h), ⟨unpack2 h, ?_, rfl⟩,
            funext (fun x => (batchLinear_toBatch2 h x).symm)⟩
    have horth := List.all_eq_true.mp (hpGens_root_orth norm hlt) h hh
    simp only [Bool.not_eq_true'] at horth
    rw [← dot8_pack8_eq h D]
    exact horth
  exact single_entry_hyperplane_lower norm hpos hlt pSE

/-- Hyperplane Lower Bound for ALL s ≥ 2: every nonzero output hyperplane of
    `s` products sharing `(A_i)_22 = d` requires at least `6s + 1` unrestricted
    AND gates, even with an arbitrary Boolean oracle of `d`. -/
theorem batch_hyperplane_lower (s : Nat) (hs : 2 ≤ s) :
    ∀ (D : Fin s → M), (∃ i : Fin s, D i ≠ Matrix.zero) →
    ∀ {k : Nat}, Restriction.Program k (batchOracleInputs s) (batchHyperplane s D) →
      6 * s + 1 ≤ k := by
  induction s with
  | zero => omega
  | succ s ih =>
    intro D hD k p
    by_cases hs2 : s + 1 = 2
    · have h1 : s = 1 := by omega
      subst h1
      exact base_hyperplane_s2 D hD p
    · have hs' : 2 ≤ s := by omega
      obtain ⟨i0, hactive⟩ := hD
      obtain ⟨r, D', hr, pr⟩ := peel_active_block s D i0 hactive p
      by_cases hD' : ∃ j : Fin s, D' j ≠ Matrix.zero
      · have hrec := ih hs' D' hD' pr
        omega
      · -- D' = 0 everywhere, so `pr` computes ALL 4s outputs and hence ANY hyperplane!
        let D0 : Fin s → M := singleMask s ⟨0, by omega⟩ 0
        have hD0 : ∃ j : Fin s, D0 j ≠ Matrix.zero := by
          refine ⟨⟨0, by omega⟩, ?_⟩
          simp [D0, singleMask, unitMat, Matrix.zero]
        have pr0 : Restriction.Program r (batchOracleInputs s) (batchHyperplane s D0) := by
          apply Restriction.decode pr
          rintro f ⟨C, _, rfl⟩
          apply Restriction.Aff.base
          refine ⟨C, ?_, rfl⟩
          have hDz : D' = fun _ => Matrix.zero := funext (fun j =>
            Classical.byContradiction (fun hne => hD' ⟨j, hne⟩))
          rw [hDz, batchDot_zero_right]
        have hrec := ih hs' D0 hD0 pr0
        omega

/-- Main Infinite-Family Separation Theorem:
    For EVERY batch size `s ≥ 2`, computing `s` binary 2×2 matrix products
    `(A_1 B_1, ..., A_s B_s)` whose left matrices share the single entry
    `(A_i)_22 = d` requires at least `6s + 2` unrestricted Boolean AND gates —
    even when an arbitrary Boolean oracle of `d` is provided at zero cost. -/
theorem single_entry_batch_lower (s : Nat) (hs : 2 ≤ s) {k : Nat}
    (p : Restriction.Program k (batchOracleInputs s) (batchOutputs s)) :
    6 * s + 2 ≤ k := by
  let D0 : Fin s → M := singleMask s ⟨0, by omega⟩ 0
  have hD0 : ∃ j : Fin s, D0 j ≠ Matrix.zero := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp [D0, singleMask, unitMat, Matrix.zero]
  have decAll : ∀ (C : Fin s → M),
      Restriction.Aff (batchOutputs s) (batchLinear s C) := by
    intro C
    have one : ∀ (i : Fin s) (e : Fin 4),
        Restriction.Aff (batchOutputs s) (fun x => entryBit (blockProd x.1 (x.2 i)) e) := by
      intro i ⟨ev, hev⟩
      match ev, hev with
      | 0, _ => exact .base _ ⟨i, Or.inl rfl⟩
      | 1, _ => exact .base _ ⟨i, Or.inr (Or.inl rfl)⟩
      | 2, _ => exact .base _ ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩
      | 3, _ => exact .base _ ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩
    have aux : ∀ (n : Nat) (f : Fin n → Fin s),
        Restriction.Aff (batchOutputs s) (fun x => batchDot n (fun i => C (f i)) (fun i => blockProd x.1 (x.2 (f i)))) := by
      intro n
      induction n with
      | zero => intro _; exact .konst false
      | succ n ihn =>
        intro f
        have hprev := ihn (fun i => f i.castSucc)
        have hlast : Restriction.Aff (batchOutputs s)
            (fun x => matDot (C (f (Fin.last n))) (blockProd x.1 (x.2 (f (Fin.last n))))) := by
          unfold matDot
          exact .add (aff_xor_const _ (one (f (Fin.last n)) 0))
            (.add (aff_xor_const _ (one (f (Fin.last n)) 1))
              (.add (aff_xor_const _ (one (f (Fin.last n)) 2))
                    (aff_xor_const _ (one (f (Fin.last n)) 3))))
        exact .add hprev hlast
    exact aux s id
  cases k with
  | zero =>
    have p0 : Restriction.Program 0 (batchOracleInputs s) (batchHyperplane s D0) :=
      Restriction.decode p (by rintro f ⟨C, _, rfl⟩; exact decAll C)
    have := batch_hyperplane_lower s hs D0 hD0 p0
    omega
  | succ k' =>
    obtain ⟨C, w, pref, dec⟩ := Restriction.lastCut p
    -- Extract the last-gate coefficient matrix `D : Fin s → M` across all 4s outputs!
    have hcoeff : ∀ (i : Fin s), ∃ (Di : M) (ba bb bc bd : Signal (BatchDom s)),
        Restriction.Aff C ba ∧ Restriction.Aff C bb ∧ Restriction.Aff C bc ∧ Restriction.Aff C bd ∧
        (fun x => (blockProd x.1 (x.2 i)).a) = Restriction.plus ba (Restriction.scale Di.a w) ∧
        (fun x => (blockProd x.1 (x.2 i)).b) = Restriction.plus bb (Restriction.scale Di.b w) ∧
        (fun x => (blockProd x.1 (x.2 i)).c) = Restriction.plus bc (Restriction.scale Di.c w) ∧
        (fun x => (blockProd x.1 (x.2 i)).d) = Restriction.plus bd (Restriction.scale Di.d w) := by
      intro i
      obtain ⟨ca, ba, hba, ea⟩ := dec _ ⟨i, Or.inl rfl⟩
      obtain ⟨cb, bb, hbb, eb⟩ := dec _ ⟨i, Or.inr (Or.inl rfl)⟩
      obtain ⟨cc, bc, hbc, ec⟩ := dec _ ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩
      obtain ⟨cd, bd, hbd, ed⟩ := dec _ ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩
      exact ⟨⟨ca, cb, cc, cd⟩, ba, bb, bc, bd, hba, hbb, hbc, hbd, ea, eb, ec, ed⟩
    -- Build D via Classical.choose (already in standard axioms alongside Quot.sound/propext)
    let D : Fin s → M := fun i => Classical.choose (hcoeff i)
    have hlin : ∀ (M0 : Fin s → M),
        ∃ b : Signal (BatchDom s), Restriction.Aff C b ∧
          batchLinear s M0 = Restriction.plus b (Restriction.scale (batchDot s M0 D) w) := by
      intro M0
      have aux : ∀ (n : Nat) (f : Fin n → Fin s),
          ∃ b : Signal (BatchDom s), Restriction.Aff C b ∧
            (fun x => batchDot n (fun i => M0 (f i)) (fun i => blockProd x.1 (x.2 (f i)))) =
              Restriction.plus b (Restriction.scale (batchDot n (fun i => M0 (f i)) (fun i => D (f i))) w) := by
        intro n
        induction n with
        | zero =>
          intro _
          exact ⟨fun _ => false, .konst false, funext (fun _ => by simp [batchDot, Restriction.plus, Restriction.scale])⟩
        | succ n ihn =>
          intro f
          obtain ⟨b1, hb1, e1⟩ := ihn (fun i => f i.castSucc)
          let idx := f (Fin.last n)
          have hs_idx := Classical.choose_spec (hcoeff idx)
          obtain ⟨ba, bb, bc, bd, hba, hbb, hbc, hbd, ea, eb, ec, ed⟩ := hs_idx
          let b2 : Signal (BatchDom s) := fun x =>
            xor ((M0 idx).a && ba x) (xor ((M0 idx).b && bb x) (xor ((M0 idx).c && bc x) ((M0 idx).d && bd x)))
          have hb2 : Restriction.Aff C b2 :=
            .add (aff_xor_const _ hba) (.add (aff_xor_const _ hbb) (.add (aff_xor_const _ hbc) (aff_xor_const _ hbd)))
          refine ⟨Restriction.plus b1 b2, .add hb1 hb2, ?_⟩
          funext x
          have h1x := congrFun e1 x
          have hax := congrFun ea x; have hbx := congrFun eb x
          have hcx := congrFun ec x; have hdx := congrFun ed x
          simp only [batchDot, Restriction.plus, Restriction.scale, matDot, b2, idx] at h1x hax hbx hcx hdx ⊢
          rw [h1x, hax, hbx, hcx, hdx]
          generalize b1 x = u1; generalize batchDot n (fun i => M0 (f i.castSucc)) (fun i => D (f i.castSucc)) = q1
          generalize w x = wx
          generalize (M0 (f (Fin.last n))).a = ma; generalize (M0 (f (Fin.last n))).b = mb
          generalize (M0 (f (Fin.last n))).c = mc; generalize (M0 (f (Fin.last n))).d = md
          generalize (D (f (Fin.last n))).a = da; generalize (D (f (Fin.last n))).b = db
          generalize (D (f (Fin.last n))).c = dc; generalize (D (f (Fin.last n))).d = dd
          generalize ba x = fa; generalize bb x = fb; generalize bc x = fc; generalize bd x = fd
          have hd : ∀ m a b : Bool, (m && xor a (b && wx)) = xor (m && a) ((m && b) && wx) := by
            intro m a b; cases m <;> cases a <;> cases b <;> cases wx <;> rfl
          simp only [hd]
          generalize (ma && fa) = a0; generalize (mb && fb) = a1; generalize (mc && fc) = a2; generalize (md && fd) = a3
          generalize (ma && da) = d0; generalize (mb && db) = d1; generalize (mc && dc) = d2; generalize (md && dd) = d3
          have hx : ∀ x1 x2 y1 y2 : Bool, xor (xor x1 (y1 && wx)) (xor x2 (y2 && wx)) =
              xor (xor x1 x2) (xor y1 y2 && wx) := by
            intro x1 x2 y1 y2; cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases wx <;> rfl
          rw [hx a2 a3 d2 d3, hx a1 (xor a2 a3) d1 (xor d2 d3),
              hx a0 (xor a1 (xor a2 a3)) d0 (xor d1 (xor d2 d3)), hx u1 _ q1 _]
      exact aux s id
    by_cases hD : ∃ i : Fin s, D i ≠ Matrix.zero
    · have prefHp : Restriction.Program k' (batchOracleInputs s) (batchHyperplane s D) := by
        apply Restriction.decode pref
        rintro f ⟨M0, hM0, rfl⟩
        obtain ⟨b, hb, eb⟩ := hlin M0
        have eq : batchLinear s M0 = b := by
          rw [eb, hM0]; funext x; simp [Restriction.plus, Restriction.scale]
        exact eq ▸ hb
      have hrec := batch_hyperplane_lower s hs D hD prefHp
      omega
    · have hDz : D = fun _ => Matrix.zero := funext (fun i =>
        Classical.byContradiction (fun hne => hD ⟨i, hne⟩))
      have prefHp : Restriction.Program k' (batchOracleInputs s) (batchHyperplane s D0) := by
        apply Restriction.decode pref
        rintro f ⟨M0, _, rfl⟩
        obtain ⟨b, hb, eb⟩ := hlin M0
        have eq : batchLinear s M0 = b := by
          rw [eb, hDz, batchDot_zero_right]; funext x; simp [Restriction.plus, Restriction.scale]
        exact eq ▸ hb
      have hrec := batch_hyperplane_lower s hs D0 hD0 prefHp
      omega

/-! ### 5. Corollary: all 9 single-entry 3D difference spaces (orbit O08) require 14 ANDs -/

/-- Domain for `(AB, A'C)` under the general single-entry constraint `(P A Q)_22 = (P A' Q)_22`
    parametrized by `(A, B, A', C)` with `A' = A + adj(P) * Δ * adj(Q)` where `Δ_22 = 0`. -/
abbrev ConjSEDom := M × M × (Bool × Bool × Bool) × M

def conjLeft1 (x : ConjSEDom) : M := x.1
def conjLeft2 (P Q : M) (x : ConjSEDom) : M :=
  MatrixLower.linearSum x.1 (MatrixLower.rotate (adj P) (adj Q) ⟨x.2.2.1.1, x.2.2.1.2.1, x.2.2.1.2.2, false⟩)

def conjSEInputs (P Q : M) (f : Signal ConjSEDom) : Prop :=
  MatrixLower.ports conjLeft1 f ∨
  MatrixLower.ports (fun x => x.2.1) f ∨
  MatrixLower.ports (conjLeft2 P Q) f ∨
  MatrixLower.ports (fun x => x.2.2.2) f

def conjSEOutputs (P Q : M) (f : Signal ConjSEDom) : Prop :=
  MatrixLower.ports (fun x => multiply (conjLeft1 x) x.2.1) f ∨
  MatrixLower.ports (fun x => multiply (conjLeft2 P Q x) x.2.2.2) f

/-- Every one of the 9 single-entry 3D linear difference spaces (orbit O08,
    generated by `{adj(P) E_ij adj(Q) : (i,j) ≠ (2,2)}` for invertible `P, Q ∈ GL_2(F_2)`)
    requires at least 14 unrestricted Boolean AND gates. -/
theorem all_9_single_entry_spaces_lower (P Q : M) (hP : det P = true) (hQ : det Q = true)
    {k : Nat} (p : Restriction.Program k (conjSEInputs P Q) (conjSEOutputs P Q)) :
    14 ≤ k := by
  -- Pull back along `embed : BatchDom 2 → ConjSEDom` sending `(d, blk0, blk1)` to
  -- `A = adj(P) A0 adj(Q)`, `B = Q B0`, `A' = adj(P) A1 adj(Q)`, `C = Q C0`!
  let embed : BatchDom 2 → ConjSEDom := fun x =>
    let A0 := blockLeft x.1 (x.2 0)
    let A1 := blockLeft x.1 (x.2 1)
    let Δ := MatrixLower.linearSum A0 A1
    (MatrixLower.rotate (adj P) (adj Q) A0,
     multiply Q (x.2 0).2,
     (Δ.a, Δ.b, Δ.c),
     multiply Q (x.2 1).2)
  have hA1 : ∀ x : BatchDom 2, conjLeft2 P Q (embed x) = MatrixLower.rotate (adj P) (adj Q) (blockLeft x.1 (x.2 1)) := by
    intro x
    simp only [conjLeft2, embed]
    have hΔd : (MatrixLower.linearSum (blockLeft x.1 (x.2 0)) (blockLeft x.1 (x.2 1))).d = false := by
      simp [MatrixLower.linearSum, blockLeft]
    have hΔeq : (⟨(MatrixLower.linearSum (blockLeft x.1 (x.2 0)) (blockLeft x.1 (x.2 1))).a,
                  (MatrixLower.linearSum (blockLeft x.1 (x.2 0)) (blockLeft x.1 (x.2 1))).b,
                  (MatrixLower.linearSum (blockLeft x.1 (x.2 0)) (blockLeft x.1 (x.2 1))).c, false⟩ : M) =
        MatrixLower.linearSum (blockLeft x.1 (x.2 0)) (blockLeft x.1 (x.2 1)) := by
      rw [← hΔd]
    rw [hΔeq, MatrixLower.rotate_add]
    generalize MatrixLower.rotate (adj P) (adj Q) (blockLeft x.1 (x.2 0)) = u
    generalize MatrixLower.rotate (adj P) (adj Q) (blockLeft x.1 (x.2 1)) = v
    rcases u with ⟨ua, ub, uc, ud⟩; rcases v with ⟨va, vb, vc, vd⟩
    simp only [MatrixLower.linearSum]
    cases ua <;> cases ub <;> cases uc <;> cases ud <;>
    cases va <;> cases vb <;> cases vc <;> cases vd <;> rfl
  have hReadyA0 : MatrixLower.Ready (batchOracleInputs 2) (fun x : BatchDom 2 => blockLeft x.1 (x.2 0)) :=
    ⟨.base _ (Or.inr ⟨0, Or.inl rfl⟩), .base _ (Or.inr ⟨0, Or.inr (Or.inl rfl)⟩),
     .base _ (Or.inr ⟨0, Or.inr (Or.inr (Or.inl rfl))⟩), .base _ (Or.inl ⟨id, rfl⟩)⟩
  have hReadyA1 : MatrixLower.Ready (batchOracleInputs 2) (fun x : BatchDom 2 => blockLeft x.1 (x.2 1)) :=
    ⟨.base _ (Or.inr ⟨1, Or.inl rfl⟩), .base _ (Or.inr ⟨1, Or.inr (Or.inl rfl)⟩),
     .base _ (Or.inr ⟨1, Or.inr (Or.inr (Or.inl rfl))⟩), .base _ (Or.inl ⟨id, rfl⟩)⟩
  have hReadyB0 : MatrixLower.Ready (batchOracleInputs 2) (fun x : BatchDom 2 => (x.2 0).2) :=
    ⟨.base _ (Or.inr ⟨0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩),
     .base _ (Or.inr ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩),
     .base _ (Or.inr ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩),
     .base _ (Or.inr ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩)⟩
  have hReadyB1 : MatrixLower.Ready (batchOracleInputs 2) (fun x : BatchDom 2 => (x.2 1).2) :=
    ⟨.base _ (Or.inr ⟨1, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩),
     .base _ (Or.inr ⟨1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩),
     .base _ (Or.inr ⟨1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩),
     .base _ (Or.inr ⟨1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩)⟩
  have pp := Restriction.programPull p embed (C := batchOracleInputs 2) (by
    rintro f (h1 | h2 | h3 | h4)
    · exact ((hReadyA0.right (adj Q)).left (adj P)).get _ (by
        rcases h1 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl)))
    · exact (hReadyB0.left Q).get _ (by
        rcases h2 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl)))
    · have h3' : MatrixLower.ports (fun x : BatchDom 2 => MatrixLower.rotate (adj P) (adj Q) (blockLeft x.1 (x.2 1)))
          (Restriction.pull embed f) := by
        rcases h3 with rfl | rfl | rfl | rfl
        · exact Or.inl (funext (fun x => congrArg M.a (hA1 x)))
        · exact Or.inr (Or.inl (funext (fun x => congrArg M.b (hA1 x))))
        · exact Or.inr (Or.inr (Or.inl (funext (fun x => congrArg M.c (hA1 x)))))
        · exact Or.inr (Or.inr (Or.inr (funext (fun x => congrArg M.d (hA1 x)))))
      exact ((hReadyA1.right (adj Q)).left (adj P)).get _ h3'
    · exact (hReadyB1.left Q).get _ (by
        rcases h4 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))))
  have hP0 : ∀ x : BatchDom 2, multiply (conjLeft1 (embed x)) (embed x).2.1 =
      multiply (adj P) (blockProd x.1 (x.2 0)) := by
    intro x
    simp only [conjLeft1, embed, MatrixLower.rotate, blockProd]
    rw [multiply_assoc, multiply_assoc, ← multiply_assoc (adj Q), multiply_adj_left Q hQ,
        multiply_id_left, ← multiply_assoc]
  have hP1 : ∀ x : BatchDom 2, multiply (conjLeft2 P Q (embed x)) (embed x).2.2.2 =
      multiply (adj P) (blockProd x.1 (x.2 1)) := by
    intro x
    rw [hA1 x]
    simp only [embed, MatrixLower.rotate, blockProd]
    rw [multiply_assoc, multiply_assoc, ← multiply_assoc (adj Q), multiply_adj_left Q hQ,
        multiply_id_left, ← multiply_assoc]
  have pBatch : Restriction.Program k (batchOracleInputs 2) (batchOutputs 2) := by
    apply Restriction.decode pp
    have hR0 : MatrixLower.Ready (image embed (conjSEOutputs P Q))
        (fun x : BatchDom 2 => multiply (adj P) (blockProd x.1 (x.2 0))) :=
      ⟨.base _ ⟨_, Or.inl (Or.inl rfl), funext (fun x => congrArg M.a (hP0 x).symm)⟩,
       .base _ ⟨_, Or.inl (Or.inr (Or.inl rfl)), funext (fun x => congrArg M.b (hP0 x).symm)⟩,
       .base _ ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl))), funext (fun x => congrArg M.c (hP0 x).symm)⟩,
       .base _ ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))), funext (fun x => congrArg M.d (hP0 x).symm)⟩⟩
    have hR1 : MatrixLower.Ready (image embed (conjSEOutputs P Q))
        (fun x : BatchDom 2 => multiply (adj P) (blockProd x.1 (x.2 1))) :=
      ⟨.base _ ⟨_, Or.inr (Or.inl rfl), funext (fun x => congrArg M.a (hP1 x).symm)⟩,
       .base _ ⟨_, Or.inr (Or.inr (Or.inl rfl)), funext (fun x => congrArg M.b (hP1 x).symm)⟩,
       .base _ ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), funext (fun x => congrArg M.c (hP1 x).symm)⟩,
       .base _ ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), funext (fun x => congrArg M.d (hP1 x).symm)⟩⟩
    have h0' : (fun x : BatchDom 2 => multiply P (multiply (adj P) (blockProd x.1 (x.2 0)))) =
        (fun x => blockProd x.1 (x.2 0)) := funext (fun x => by
      rw [← multiply_assoc, multiply_adj_right P hP, multiply_id_left])
    have h1' : (fun x : BatchDom 2 => multiply P (multiply (adj P) (blockProd x.1 (x.2 1)))) =
        (fun x => blockProd x.1 (x.2 1)) := funext (fun x => by
      rw [← multiply_assoc, multiply_adj_right P hP, multiply_id_left])
    rintro f ⟨⟨iv, hiv⟩, hi⟩
    match iv, hiv with
    | 0, _ => exact (h0' ▸ hR0.left P).get f hi
    | 1, _ => exact (h1' ▸ hR1.left P).get f hi
  exact single_entry_batch_lower 2 (Nat.le_refl 2) pBatch

#print axioms batch_hyperplane_lower
#print axioms single_entry_batch_lower
#print axioms all_9_single_entry_spaces_lower
end BeyondStrassen.SingleEntryBatchLower
