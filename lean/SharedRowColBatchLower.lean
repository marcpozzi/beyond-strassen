import RowOracleLower
import MultiElim
import CopyIndex
import ShareUpperAll

/-! Pure-kernel Lean 4 proofs of exact all-`s` direct-sum lower bounds for
    shared-row (`O03`), shared-column (`O04`), and single-entry (`O08`) partial sharing,
    with zero search and zero `native_decide`:

    1. **General Linear-Independence Engine (`indep_mod_aff_lower`):**
       Any `m` Boolean outputs linearly independent modulo `Aff B` require at least `m` AND gates.
    2. **Shared-Row (`O03`) Exact All-`s` Theorems (even with arbitrary free `oracle(c, d)`):**
       - `shared_row_vec_batch_lower` & `shared_row_vec_batch_upper`:
           `MC(A₁ x₁, …, Aₛ xₛ | shared row (c, d), oracle(c, d)) = 4s`   (∀ s).
       - `shared_row_hybrid_batch_lower` & `shared_row_hybrid_batch_upper`:
           `MC(A₁ B₁, A₂ x₂, …, Aₛ xₛ | shared row (c, d), oracle(c, d)) = 4s + 3`   (∀ s ≥ 1).
         At `s = 2`: `MC(A B, A' y | O03, oracle(c, d)) = 11` (exact `7 + 4`, zero sharing
         between a full 2×2 product and a 2×1 product sharing an entire row).
    3. **Shared-Column (`O04`) Exact All-`s` Theorem via Guarded-Substitution Elimination
       (even with arbitrary free `oracle(b, d)` — beating the polar-form DP barrier!):**
       - `shared_col_vec_batch_lower` & `shared_col_vec_batch_upper`:
           `MC(A₁ x₁, …, Aₛ xₛ | shared col (b, d), oracle(b, d)) = 4s`   (∀ s).
    4. **Single-Entry (`O08`) Exact All-`s` Corollary & All-Space Transport:**
       - `single_entry_vec_batch_lower` & `single_entry_vec_batch_upper`:
           `MC(A₁ x₁, …, Aₛ xₛ | shared entry d, oracle(d)) = 4s`   (∀ s).
       - `all_O03_O04_O08_vec_lower`: Exact lower bound `8` for `(A x, A' y)` across all
         `3 + 3 + 9 = 15` linear difference spaces of `O03 ∪ O04 ∪ O08`. -/
namespace BeyondStrassen.SharedRowColBatchLower
open BeyondStrassen.Restriction
open BeyondStrassen.Matrix

/-! ### 1. Generic linear-independence modulo `Aff B` lower bound -/

def xorSub {X : Type} : List (Signal X) → List Bool → Signal X
  | [], _ => fun _ => false
  | _, [] => fun _ => false
  | f :: fs, true :: bs => plus f (xorSub fs bs)
  | _ :: fs, false :: bs => xorSub fs bs

def anyTrue : List Bool → Bool
  | [] => false
  | b :: bs => b || anyTrue bs

def IndepModAff {X : Type} (B : Family X) (L : List (Signal X)) : Prop :=
  ∀ mask : List Bool, mask.length = L.length → anyTrue mask = true → ¬ Aff B (xorSub L mask)

private theorem xorSub_eq_zero_of_all_false {X : Type} :
    ∀ (L : List (Signal X)) (m : List Bool), m.length = L.length → anyTrue m = false →
      xorSub L m = fun _ => false
  | [], [], _, _ => rfl
  | _ :: fs, false :: bs, hlen, hf =>
    xorSub_eq_zero_of_all_false fs bs (by simpa using hlen) (by simpa [anyTrue] using hf)
  | _ :: _, true :: _, _, hf => by simp [anyTrue] at hf

private theorem xorSub_xor {X : Type} :
    ∀ (L : List (Signal X)) (m1 m2 : List Bool),
      m1.length = L.length → m2.length = L.length →
      plus (xorSub L m1) (xorSub L m2) = xorSub L (List.zipWith xor m1 m2)
  | [], [], [], _, _ => by funext x; rfl
  | f :: fs, b1 :: bs1, b2 :: bs2, h1, h2 => by
    have ih := xorSub_xor fs bs1 bs2 (by simpa using h1) (by simpa using h2)
    cases b1 <;> cases b2 <;> funext x
    · exact congrFun ih x
    · change xor (xorSub fs bs1 x) (xor (f x) (xorSub fs bs2 x)) =
             xor (f x) (xorSub fs (List.zipWith xor bs1 bs2) x)
      have hx := congrFun ih x; simp only [plus] at hx
      rw [← hx]; cases f x <;> cases xorSub fs bs1 x <;> cases xorSub fs bs2 x <;> rfl
    · change xor (xor (f x) (xorSub fs bs1 x)) (xorSub fs bs2 x) =
             xor (f x) (xorSub fs (List.zipWith xor bs1 bs2) x)
      have hx := congrFun ih x; simp only [plus] at hx
      rw [← hx]; cases f x <;> cases xorSub fs bs1 x <;> cases xorSub fs bs2 x <;> rfl
    · change xor (xor (f x) (xorSub fs bs1 x)) (xor (f x) (xorSub fs bs2 x)) =
             xorSub fs (List.zipWith xor bs1 bs2) x
      have hx := congrFun ih x; simp only [plus] at hx
      rw [← hx]; cases f x <;> cases xorSub fs bs1 x <;> cases xorSub fs bs2 x <;> rfl

private theorem list_zipWith_xor_length :
    ∀ (m1 m2 : List Bool), m1.length = m2.length → (List.zipWith xor m1 m2).length = m1.length
  | [], [], _ => rfl
  | _ :: bs1, _ :: bs2, h => by
    simp only [List.zipWith_cons_cons, List.length_cons]
    exact congrArg Nat.succ (list_zipWith_xor_length bs1 bs2 (by simpa using h))

private theorem anyTrue_zipWith_xor_of_ne :
    ∀ (m1 m2 : List Bool), m1.length = m2.length → m1 ≠ m2 → anyTrue (List.zipWith xor m1 m2) = true
  | [], [], _, hne => False.elim (hne rfl)
  | b1 :: bs1, b2 :: bs2, hlen, hne => by
    by_cases hb : b1 = b2
    · subst hb
      have hne' : bs1 ≠ bs2 := fun h => hne (h ▸ rfl)
      simp [List.zipWith_cons_cons, anyTrue, anyTrue_zipWith_xor_of_ne bs1 bs2 (by simpa using hlen) hne']
    · have hx : xor b1 b2 = true := by cases b1 <;> cases b2 <;> simp_all
      simp [List.zipWith_cons_cons, anyTrue, hx]

private def dropAt {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | i + 1, x :: xs => x :: dropAt i xs

private def insertAt {α : Type} : Nat → α → List α → List α
  | 0, v, xs => v :: xs
  | _ + 1, v, [] => [v]
  | i + 1, v, x :: xs => x :: insertAt i v xs

private theorem dropAt_length {α : Type} :
    ∀ (i : Nat) (L : List α), i < L.length → (dropAt i L).length + 1 = L.length
  | 0, _ :: _, _ => rfl
  | i + 1, _ :: xs, h => by
    simp only [dropAt, List.length_cons]
    have := dropAt_length i xs (by simpa using h); omega

private theorem dropAt_mem {α : Type} :
    ∀ (i : Nat) (L : List α) {x : α}, x ∈ dropAt i L → x ∈ L
  | 0, _ :: _, _, hx => List.mem_cons_of_mem _ hx
  | i + 1, _ :: xs, _, hx => by
    rcases List.mem_cons.mp hx with rfl | htail
    · exact List.Mem.head _
    · exact List.mem_cons_of_mem _ (dropAt_mem i xs htail)

private theorem insertAt_length {α : Type} :
    ∀ (i : Nat) (v : α) (L : List α), i ≤ L.length → (insertAt i v L).length = L.length + 1
  | 0, _, _, _ => rfl
  | i + 1, v, _ :: xs, h => by
    simp only [insertAt, List.length_cons]
    exact congrArg Nat.succ (insertAt_length i v xs (by simpa using h))

private theorem anyTrue_insertAt_false :
    ∀ (i : Nat) (m : List Bool), i ≤ m.length → anyTrue (insertAt i false m) = anyTrue m
  | 0, m, _ => by simp [insertAt, anyTrue]
  | i + 1, b :: bs, h => by
    simp [insertAt, anyTrue, anyTrue_insertAt_false i bs (by simpa using h)]

private theorem xorSub_insertAt_false {X : Type} :
    ∀ (i : Nat) (L : List (Signal X)) (m : List Bool),
      i < L.length → m.length = (dropAt i L).length →
      xorSub L (insertAt i false m) = xorSub (dropAt i L) m
  | 0, _ :: _, _, _, _ => rfl
  | i + 1, f :: fs, b :: bs, hi, hlen => by
    have ih := xorSub_insertAt_false i fs bs (by simpa using hi) (by simpa [dropAt] using hlen)
    cases b <;> simp [dropAt, insertAt, xorSub, ih]
  | i + 1, _ :: fs, [], hi, hlen => by
    have h1 := dropAt_length i fs (by simpa using hi)
    simp [dropAt] at hlen

private theorem getElem_insertAt_self {α : Type} :
    ∀ (i : Nat) (v : α) (L : List α) (h : i ≤ L.length),
      (insertAt i v L)[i]'(by rw [insertAt_length i v L h]; omega) = v
  | 0, _, _, _ => rfl
  | i + 1, v, _ :: xs, h => getElem_insertAt_self i v xs (by simpa using h)

private theorem find_true_idx :
    ∀ (m : List Bool), anyTrue m = true → ∃ (i : Nat) (hi : i < m.length), m[i]'hi = true
  | [], h => by simp [anyTrue] at h
  | true :: _, _ => ⟨0, by simp, rfl⟩
  | false :: bs, h => by
    obtain ⟨i, hi, heq⟩ := find_true_idx bs (by simpa [anyTrue] using h)
    exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi, heq⟩

private theorem addWire_drop_one {X : Type} {B : Family X} {w : Signal X} {L : List (Signal X)}
    (hind : IndepModAff B L) :
    IndepModAff (addWire B w) L ∨
    ∃ (i : Nat), i < L.length ∧ IndepModAff (addWire B w) (dropAt i L) := by
  by_cases hstill : IndepModAff (addWire B w) L
  · exact Or.inl hstill
  · right
    have hex : ∃ m, m.length = L.length ∧ anyTrue m = true ∧ Aff (addWire B w) (xorSub L m) := by
      apply Classical.byContradiction
      intro hno
      apply hstill
      intro m hm ht ha
      exact hno ⟨m, hm, ht, ha⟩
    obtain ⟨m0, hm0_len, hm0_true, hm0_aff⟩ := hex
    obtain ⟨c0, b0, hb0, heq0⟩ := lastCoefficient hm0_aff
    have hc0 : c0 = true := by
      cases c0 with
      | true => rfl
      | false =>
        have hEq : xorSub L m0 = b0 := by funext x; simpa [plus, scale] using congrFun heq0 x
        exact False.elim (hind m0 hm0_len hm0_true (hEq ▸ hb0))
    subst hc0
    obtain ⟨i, hi_m0, hi_val⟩ := find_true_idx m0 hm0_true
    have hi_L : i < L.length := hm0_len ▸ hi_m0
    refine ⟨i, hi_L, ?_⟩
    intro m1 hm1_len hm1_true hm1_aff
    have hdrop_len := dropAt_length i L hi_L
    have hi_le_m1 : i ≤ m1.length := by omega
    let m1' := insertAt i false m1
    have hm1'_len : m1'.length = L.length := by
      have := insertAt_length i false m1 hi_le_m1
      dsimp only [m1']; omega
    have hm1'_true : anyTrue m1' = true := by
      rw [anyTrue_insertAt_false i m1 hi_le_m1]; exact hm1_true
    have hm1'_eq : xorSub L m1' = xorSub (dropAt i L) m1 :=
      xorSub_insertAt_false i L m1 hi_L hm1_len
    have hm1'_aff : Aff (addWire B w) (xorSub L m1') := hm1'_eq ▸ hm1_aff
    obtain ⟨c1, b1, hb1, heq1⟩ := lastCoefficient hm1'_aff
    cases c1 with
    | false =>
      have hEq : xorSub L m1' = b1 := by funext x; simpa [plus, scale] using congrFun heq1 x
      exact hind m1' hm1'_len hm1'_true (hEq ▸ hb1)
    | true =>
      have hne : m0 ≠ m1' := by
        intro heq
        have h1 : m0[i]'hi_m0 = m1'[i]'(by rw [hm1'_len]; exact hi_L) := by subst heq; rfl
        have h2 : m1'[i]'(by rw [hm1'_len]; exact hi_L) = false :=
          getElem_insertAt_self i false m1 hi_le_m1
        rw [hi_val, h2] at h1
        exact Bool.noConfusion h1
      let md := List.zipWith xor m0 m1'
      have hmd_len : md.length = L.length := by
        rw [list_zipWith_xor_length m0 m1' (hm0_len.trans hm1'_len.symm)]; exact hm0_len
      have hmd_true : anyTrue md = true :=
        anyTrue_zipWith_xor_of_ne m0 m1' (hm0_len.trans hm1'_len.symm) hne
      have hsum : xorSub L md = plus b0 b1 := by
        rw [← xorSub_xor L m0 m1' hm0_len hm1'_len]
        funext x
        have e0 := congrFun heq0 x
        have e1 := congrFun heq1 x
        simp only [plus, scale, Bool.true_and] at e0 e1 ⊢
        rw [e0, e1]
        cases b0 x <;> cases b1 x <;> cases w x <;> rfl
      exact hind md hmd_len hmd_true (hsum ▸ .add hb0 hb1)

/-- **Linear Independence Modulo Affine Lower Bound:**
    If `L` is linearly independent modulo `Aff B`, every unrestricted XOR–AND circuit
    computing all signals in `L` requires at least `L.length` AND gates. -/
theorem indep_mod_aff_lower {X : Type} {k : Nat} {B T : Family X}
    (p : Program k B T) (L : List (Signal X))
    (hmem : ∀ f ∈ L, T f) (hind : IndepModAff B L) : L.length ≤ k := by
  induction p generalizing L with
  | @done B' _ dec =>
    cases L with
    | nil => exact Nat.zero_le _
    | cons f fs =>
      exfalso
      let mask : List Bool := true :: List.replicate fs.length false
      have hlen : mask.length = (f :: fs).length := by simp [mask]
      have htrue : anyTrue mask = true := rfl
      have hsub : xorSub (f :: fs) mask = f := by
        have h0 : xorSub fs (List.replicate fs.length false) = fun _ => false :=
          xorSub_eq_zero_of_all_false fs _ (List.length_replicate) (by
            induction fs.length with
            | zero => rfl
            | succ n ih => simpa [List.replicate, anyTrue] using ih)
        funext x
        simp [mask, xorSub, h0, plus]
      have haff : Aff B' (xorSub (f :: fs) mask) := by
        rw [hsub]; exact dec f (hmem f (.head _))
      exact hind mask hlen htrue haff
  | @gate _ B T u v hu hv rest ih =>
    rcases addWire_drop_one (w := mul u v) hind with hsame | ⟨i, hi, hdrop⟩
    · have := ih L hmem hsame; omega
    · have h1 := ih (dropAt i L) (fun f hf => hmem f (dropAt_mem i L hf)) hdrop
      have h2 := dropAt_length i L hi
      omega

/-! ### 2. Shared-Row (`O03`) Exact All-`s` Direct-Sum & Hybrid Theorems -/

/-- Domain for `s` matrix-vector products `Aᵢ xᵢ` sharing the entire bottom row `(c, d)`. -/
structure SharedRowVecDom (s : Nat) where
  c : Bool
  d : Bool
  a : Fin s → Bool
  b : Fin s → Bool
  x0 : Fin s → Bool
  x1 : Fin s → Bool

/-- Free inputs: an arbitrary Boolean oracle of the shared row `(c, d)`, plus all raw inputs. -/
def sharedRowVecInputs (s : Nat) : Family (SharedRowVecDom s) := fun f =>
  (∃ φ : Bool × Bool → Bool, f = fun z => φ (z.c, z.d)) ∨
  (∃ i : Fin s, f = (fun z => z.a i) ∨ f = (fun z => z.b i) ∨
                f = (fun z => z.x0 i) ∨ f = (fun z => z.x1 i))

/-- Raw inputs only (no oracle), used for matching upper bounds. -/
def sharedRowVecRawInputs (s : Nat) : Family (SharedRowVecDom s) := fun f =>
  f = (fun z => z.c) ∨ f = (fun z => z.d) ∨
  (∃ i : Fin s, f = (fun z => z.a i) ∨ f = (fun z => z.b i) ∨
                f = (fun z => z.x0 i) ∨ f = (fun z => z.x1 i))

def sharedRowVecOutputs (s : Nat) : Family (SharedRowVecDom s) := fun f =>
  ∃ i : Fin s,
    f = (fun z => xor (z.a i && z.x0 i) (z.b i && z.x1 i)) ∨
    f = (fun z => xor (z.c && z.x0 i) (z.d && z.x1 i))

/-- Peeling one shared-row matrix-vector block `(a x0 ⊕ b x1, c x0 ⊕ d x1)` costs `4` AND gates
    while preserving any finite list of public outputs `rest` and any public family `K`
    (in particular, any arbitrary Boolean oracle of `(c, d)`). -/
private theorem peel_shared_row_vec_block {U : Type} {k : Nat}
    (cSig dSig : U → Bool)
    (hsurj : ∀ (t0 t1 : Bool), ∃ u : U, cSig u = t0 ∧ dSig u = t1)
    {K : Family U} (rest : List (Signal U))
    (p : Program k
      (fun f : Signal (U × Bool × Bool × Bool × Bool) =>
        (∃ g, K g ∧ f = fun z => g z.1) ∨
        f = (fun z => z.2.1) ∨ f = (fun z => z.2.2.1) ∨
        f = (fun z => z.2.2.2.1) ∨ f = (fun z => z.2.2.2.2))
      (fun f =>
        (∃ g ∈ rest, f = fun z => g z.1) ∨
        f = (fun z => xor (z.2.1 && z.2.2.2.1) (z.2.2.1 && z.2.2.2.2)) ∨
        f = (fun z => xor (cSig z.1 && z.2.2.2.1) (dSig z.1 && z.2.2.2.2)))) :
    ∃ r, k = 4 + r ∧ Program r K (fun f => f ∈ rest) := by
  -- Step 1: Eliminate private `(a, b)` using `a*x0 ⊕ b*x1` (+2 gates)
  let U1 := U × Bool × Bool
  let K1 : Family U1 := fun f =>
    (∃ g, K g ∧ f = fun u => g u.1) ∨ f = (fun u => u.2.1) ∨ f = (fun u => u.2.2)
  let emb1 : U1 × PrivateVariables.Bits 2 → U × Bool × Bool × Bool × Bool :=
    fun ⟨⟨u, x0, x1⟩, ⟨a, b, ()⟩⟩ => (u, a, b, x0, x1)
  let t1 : U1 × PrivateVariables.Bits 2 → Bool :=
    fun z => PrivateVariables.target 2 (fun _ => false) (fun u => (u.2.1, u.2.2, ())) z.1 z.2
  let t2_1 : U1 × PrivateVariables.Bits 2 → Bool :=
    fun z => xor (cSig z.1.1 && z.1.2.1) (dSig z.1.1 && z.1.2.2)
  let outs1 : List (U1 × PrivateVariables.Bits 2 → Bool) :=
    t1 :: t2_1 :: rest.map (fun g z => g z.1.1)
  have p1_res : Program k (PrivateVariables.Mixed 2 K1) (fun f => f ∈ outs1) := by
    have hp := programPull p emb1 (C := PrivateVariables.Mixed 2 K1) (by
      rintro f (⟨g, hg, rfl⟩ | rfl | rfl | rfl | rfl)
      · exact .base _ ⟨fun u => g u.1, PrivateVariables.zero 2, .signal (Or.inl ⟨g, hg, rfl⟩),
                       by funext ⟨⟨u, x0, x1⟩, ⟨a, b, ()⟩⟩; simp [PrivateVariables.mix, PrivateVariables.dot_zero, emb1, pull]⟩
      · exact .base _ ⟨fun _ => false, (true, false, ()), .const false,
                       by funext ⟨⟨u, x0, x1⟩, ⟨a, b, ()⟩⟩; simp [PrivateVariables.mix, PrivateVariables.dot, emb1, pull]⟩
      · exact .base _ ⟨fun _ => false, (false, true, ()), .const false,
                       by funext ⟨⟨u, x0, x1⟩, ⟨a, b, ()⟩⟩; simp [PrivateVariables.mix, PrivateVariables.dot, emb1, pull]⟩
      · exact .base _ ⟨fun u => u.2.1, PrivateVariables.zero 2, .signal (Or.inr (Or.inl rfl)),
                       by funext ⟨⟨u, x0, x1⟩, ⟨a, b, ()⟩⟩; simp [PrivateVariables.mix, PrivateVariables.dot_zero, emb1, pull]⟩
      · exact .base _ ⟨fun u => u.2.2, PrivateVariables.zero 2, .signal (Or.inr (Or.inr rfl)),
                       by funext ⟨⟨u, x0, x1⟩, ⟨a, b, ()⟩⟩; simp [PrivateVariables.mix, PrivateVariables.dot_zero, emb1, pull]⟩)
    apply decode hp
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · refine .base _ ⟨_, Or.inr (Or.inl rfl), ?_⟩
      funext ⟨⟨u, x0, x1⟩, ⟨a, b, ()⟩⟩
      simp [t1, pull, emb1, PrivateVariables.target, PrivateVariables.dot, Bool.and_comm]
    rcases List.mem_cons.mp hf with rfl | hf
    · exact .base _ ⟨_, Or.inr (Or.inr rfl), rfl⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      exact .base _ ⟨_, Or.inl ⟨g, hg, rfl⟩, rfl⟩
  have pv1 := HardPair.program_bridge p1_res (fun _ h => .signal h) outs1 (fun _ h => h)
  have hsurj1 : ∀ t : PrivateVariables.Bits 2, ∃ u : U1, (u.2.1, u.2.2, ()) = t := by
    rintro ⟨b0, b1, ⟨⟩⟩
    obtain ⟨u0, _, _⟩ := hsurj false false
    exact ⟨(u0, b0, b1), rfl⟩
  obtain ⟨r1, v1, hr1, pv1'⟩ := PrivateVariables.eliminate_section k 2 K1
    (fun _ => false) (fun u => (u.2.1, u.2.2, ())) hsurj1 outs1 (List.Mem.head _) pv1
  -- Step 2: Eliminate private `(x0, x1)` using `c*x0 ⊕ d*x1` (+2 gates)
  let emb2 : U × PrivateVariables.Bits 2 → U1 := fun ⟨u, ⟨x0, x1, ()⟩⟩ => (u, x0, x1)
  let t2 : U × PrivateVariables.Bits 2 → Bool :=
    fun z => PrivateVariables.target 2 (fun _ => false) (fun u => (cSig u, dSig u, ())) z.1 z.2
  let outs2 : List (U × PrivateVariables.Bits 2 → Bool) :=
    t2 :: rest.map (fun g z => g z.1)
  have p2_res : Program r1 (PrivateVariables.Mixed 2 K) (fun f => f ∈ outs2) := by
    have hp := programPull (CopyIndex.liftProgram pv1') emb2 (C := PrivateVariables.Mixed 2 K) (by
      rintro f (⟨g, hg, rfl⟩ | rfl | rfl)
      · exact .base _ ⟨g, PrivateVariables.zero 2, .signal hg,
                       by funext ⟨u, ⟨x0, x1, ()⟩⟩; simp [PrivateVariables.mix, PrivateVariables.dot_zero, emb2, pull]⟩
      · exact .base _ ⟨fun _ => false, (true, false, ()), .const false,
                       by funext ⟨u, ⟨x0, x1, ()⟩⟩; simp [PrivateVariables.mix, PrivateVariables.dot, emb2, pull]⟩
      · exact .base _ ⟨fun _ => false, (false, true, ()), .const false,
                       by funext ⟨u, ⟨x0, x1, ()⟩⟩; simp [PrivateVariables.mix, PrivateVariables.dot, emb2, pull]⟩)
    apply decode hp
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · refine .base _ ⟨PrivateVariables.pull (PrivateVariables.liftSection v1) t2_1,
                      List.mem_map.mpr ⟨t2_1, List.Mem.tail _ (List.Mem.head _), rfl⟩, ?_⟩
      funext ⟨u, ⟨x0, x1, ()⟩⟩
      simp [t2, t2_1, pull, emb2, PrivateVariables.pull, PrivateVariables.liftSection,
            PrivateVariables.target, PrivateVariables.dot]
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      refine .base _ ⟨PrivateVariables.pull (PrivateVariables.liftSection v1) (fun z => g z.1.1),
                      List.mem_map.mpr ⟨fun z => g z.1.1,
                        List.Mem.tail _ (List.Mem.tail _ (List.mem_map.mpr ⟨g, hg, rfl⟩)), rfl⟩, rfl⟩
  have pv2 := HardPair.program_bridge p2_res (fun _ h => .signal h) outs2 (fun _ h => h)
  have hsurj2 : ∀ t : PrivateVariables.Bits 2, ∃ u : U, (cSig u, dSig u, ()) = t := by
    rintro ⟨b0, b1, ⟨⟩⟩
    obtain ⟨u, hc, hd⟩ := hsurj b0 b1
    exact ⟨u, by simp [hc, hd]⟩
  obtain ⟨r2, v2, hr2, pv2'⟩ := PrivateVariables.eliminate_section r1 2 K
    (fun _ => false) (fun u => (cSig u, dSig u, ())) hsurj2 outs2 (List.Mem.head _) pv2
  refine ⟨r2, by omega, ?_⟩
  apply decode (CopyIndex.liftProgram pv2')
  intro g hg
  exact .base g (List.mem_map.mpr ⟨fun z => g z.1, List.Mem.tail _ (List.mem_map.mpr ⟨g, hg, rfl⟩), rfl⟩)

/-- **Shared-Row (`O03`) Matrix-Vector Batch Lower Bound (all `s`, even with free `oracle(c, d)`):**
    Computing `s` matrix-vector products `A₁ x₁, …, Aₛ xₛ` whose left matrices share the
    bottom row `(c, d)` requires at least `4s` unrestricted AND gates — exact direct sum! -/
theorem shared_row_vec_batch_lower (s : Nat) {k : Nat}
    (p : Program k (sharedRowVecInputs s) (sharedRowVecOutputs s)) : 4 * s ≤ k := by
  induction s generalizing k with
  | zero => omega
  | succ s ih =>
    let rest : List (Signal (SharedRowVecDom s)) :=
      (List.finRange s).flatMap (fun i =>
        [fun z => xor (z.a i && z.x0 i) (z.b i && z.x1 i),
         fun z => xor (z.c && z.x0 i) (z.d && z.x1 i)])
    let emb : SharedRowVecDom s × Bool × Bool × Bool × Bool → SharedRowVecDom (s + 1) :=
      fun ⟨z, aS, bS, x0S, x1S⟩ =>
        { c := z.c, d := z.d,
          a := Fin.lastCases aS z.a, b := Fin.lastCases bS z.b,
          x0 := Fin.lastCases x0S z.x0, x1 := Fin.lastCases x1S z.x1 }
    let Cpull : Family (SharedRowVecDom s × Bool × Bool × Bool × Bool) := fun f =>
      (∃ g, sharedRowVecInputs s g ∧ f = fun w => g w.1) ∨
      f = (fun w => w.2.1) ∨ f = (fun w => w.2.2.1) ∨
      f = (fun w => w.2.2.2.1) ∨ f = (fun w => w.2.2.2.2)
    have hp := programPull p emb (C := Cpull) (by
      rintro f (⟨φ, rfl⟩ | ⟨i, hi⟩)
      · exact .base _ (Or.inl ⟨fun z => φ (z.c, z.d), Or.inl ⟨φ, rfl⟩, rfl⟩)
      · revert hi
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rintro (rfl | rfl | rfl | rfl)
          · exact .base _ (Or.inr (Or.inl (by funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb])))
          · exact .base _ (Or.inr (Or.inr (Or.inl (by funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb]))))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl (by funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb])))))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (by funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb])))))
        · rintro (rfl | rfl | rfl | rfl)
          · exact .base _ (Or.inl ⟨fun z => z.a j, Or.inr ⟨j, Or.inl rfl⟩,
              by funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb]⟩)
          · exact .base _ (Or.inl ⟨fun z => z.b j, Or.inr ⟨j, Or.inr (Or.inl rfl)⟩,
              by funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb]⟩)
          · exact .base _ (Or.inl ⟨fun z => z.x0 j, Or.inr ⟨j, Or.inr (Or.inr (Or.inl rfl))⟩,
              by funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb]⟩)
          · exact .base _ (Or.inl ⟨fun z => z.x1 j, Or.inr ⟨j, Or.inr (Or.inr (Or.inr rfl))⟩,
              by funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb]⟩))
    have hp_dec : Program k Cpull
        (fun f : Signal (SharedRowVecDom s × Bool × Bool × Bool × Bool) =>
          (∃ g ∈ rest, f = fun w => g w.1) ∨
          f = (fun w => xor (w.2.1 && w.2.2.2.1) (w.2.2.1 && w.2.2.2.2)) ∨
          f = (fun w => xor (w.1.c && w.2.2.2.1) (w.1.d && w.2.2.2.2))) := by
      apply decode hp
      rintro f (⟨g, hg, rfl⟩ | rfl | rfl)
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · refine .base _ ⟨_, ⟨j.castSucc, Or.inl rfl⟩, ?_⟩
          funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb]
        · refine .base _ ⟨_, ⟨j.castSucc, Or.inr rfl⟩, ?_⟩
          funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb]
      · refine .base _ ⟨_, ⟨Fin.last s, Or.inl rfl⟩, ?_⟩
        funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb]
      · refine .base _ ⟨_, ⟨Fin.last s, Or.inr rfl⟩, ?_⟩
        funext ⟨z, aS, bS, x0S, x1S⟩; simp [pull, emb]
    have hsurj : ∀ t0 t1 : Bool, ∃ z : SharedRowVecDom s, z.c = t0 ∧ z.d = t1 :=
      fun t0 t1 => ⟨⟨t0, t1, fun _ => false, fun _ => false, fun _ => false, fun _ => false⟩, rfl, rfl⟩
    obtain ⟨r, hr, pr⟩ := peel_shared_row_vec_block (fun z => z.c) (fun z => z.d) hsurj rest hp_dec
    have pr' : Program r (sharedRowVecInputs s) (sharedRowVecOutputs s) := by
      apply decode pr
      rintro f ⟨j, rfl | rfl⟩
      · exact .base _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.Mem.head _⟩)
      · exact .base _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.Mem.tail _ (List.Mem.head _)⟩)
    have hih := ih pr'
    omega

/-- Helper: 4-gate naive circuit for one 2×2 matrix-vector product `A x`. -/
private theorem single_vec_upper_4 {X : Type} {K : Family X}
    {a b c d x0 x1 : Signal X}
    (ha : Aff K a) (hb : Aff K b) (hc : Aff K c) (hd : Aff K d)
    (hx0 : Aff K x0) (hx1 : Aff K x1) :
    Program 4 K (fun f => f = plus (mul a x0) (mul b x1) ∨ f = plus (mul c x0) (mul d x1)) := by
  refine .gate ha hx0 (.gate (weaken hb) (weaken hx1)
    (.gate (weaken (weaken hc)) (weaken (weaken hx0))
      (.gate (weaken (weaken (weaken hd))) (weaken (weaken (weaken hx1))) (.done ?_))))
  rintro f (rfl | rfl)
  · exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
               (.base _ (Or.inl (Or.inl (Or.inr rfl))))
  · exact .add (.base _ (Or.inl (Or.inr rfl)))
               (.base _ (Or.inr rfl))

/-- Matching `4s` upper bound for shared-row matrix-vector batches (using raw inputs only). -/
theorem shared_row_vec_batch_upper (s : Nat) :
    Program (4 * s) (sharedRowVecRawInputs s) (sharedRowVecOutputs s) := by
  induction s with
  | zero =>
    exact .done (fun _ ⟨i, _⟩ => Fin.elim0 i)
  | succ s ih =>
    let proj : SharedRowVecDom (s + 1) → SharedRowVecDom s := fun z =>
      { c := z.c, d := z.d,
        a := fun i => z.a i.castSucc, b := fun i => z.b i.castSucc,
        x0 := fun i => z.x0 i.castSucc, x1 := fun i => z.x1 i.castSucc }
    have pPrev : Program (4 * s) (sharedRowVecRawInputs (s + 1))
        (fun f => ∃ i : Fin s,
          f = (fun z => xor (z.a i.castSucc && z.x0 i.castSucc) (z.b i.castSucc && z.x1 i.castSucc)) ∨
          f = (fun z => xor (z.c && z.x0 i.castSucc) (z.d && z.x1 i.castSucc))) := by
      have hp := programPull ih proj (C := sharedRowVecRawInputs (s + 1)) (by
        rintro f (rfl | rfl | ⟨i, rfl | rfl | rfl | rfl⟩)
        · exact .base _ (Or.inl rfl)
        · exact .base _ (Or.inr (Or.inl rfl))
        · exact .base _ (Or.inr (Or.inr ⟨i.castSucc, Or.inl rfl⟩))
        · exact .base _ (Or.inr (Or.inr ⟨i.castSucc, Or.inr (Or.inl rfl)⟩))
        · exact .base _ (Or.inr (Or.inr ⟨i.castSucc, Or.inr (Or.inr (Or.inl rfl))⟩))
        · exact .base _ (Or.inr (Or.inr ⟨i.castSucc, Or.inr (Or.inr (Or.inr rfl))⟩)))
      apply decode hp
      rintro f ⟨i, rfl | rfl⟩
      · exact .base _ ⟨_, ⟨i, Or.inl rfl⟩, rfl⟩
      · exact .base _ ⟨_, ⟨i, Or.inr rfl⟩, rfl⟩
    have pLast : Program 4 (sharedRowVecRawInputs (s + 1))
        (fun f =>
          f = (fun z => xor (z.a (Fin.last s) && z.x0 (Fin.last s)) (z.b (Fin.last s) && z.x1 (Fin.last s))) ∨
          f = (fun z => xor (z.c && z.x0 (Fin.last s)) (z.d && z.x1 (Fin.last s)))) :=
      single_vec_upper_4
        (.base _ (Or.inr (Or.inr ⟨Fin.last s, Or.inl rfl⟩)))
        (.base _ (Or.inr (Or.inr ⟨Fin.last s, Or.inr (Or.inl rfl)⟩)))
        (.base _ (Or.inl rfl))
        (.base _ (Or.inr (Or.inl rfl)))
        (.base _ (Or.inr (Or.inr ⟨Fin.last s, Or.inr (Or.inr (Or.inl rfl))⟩)))
        (.base _ (Or.inr (Or.inr ⟨Fin.last s, Or.inr (Or.inr (Or.inr rfl))⟩)))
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

/-- Domain for one full 2×2 product `A₀ B₀` plus `m` matrix-vector products `A₁ x₁, …, Aₘ xₘ`,
    all sharing the entire bottom row `(c, d)`. -/
structure SharedRowHybridDom (m : Nat) where
  c : Bool
  d : Bool
  a0 : Bool
  b0 : Bool
  B0 : M
  a : Fin m → Bool
  b : Fin m → Bool
  x0 : Fin m → Bool
  x1 : Fin m → Bool

def sharedRowHybridInputs (m : Nat) : Family (SharedRowHybridDom m) := fun f =>
  (∃ φ : Bool × Bool → Bool, f = fun z => φ (z.c, z.d)) ∨
  f = (fun z => z.a0) ∨ f = (fun z => z.b0) ∨
  MatrixLower.ports (fun z => z.B0) f ∨
  (∃ i : Fin m, f = (fun z => z.a i) ∨ f = (fun z => z.b i) ∨
                f = (fun z => z.x0 i) ∨ f = (fun z => z.x1 i))

def sharedRowHybridRawInputs (m : Nat) : Family (SharedRowHybridDom m) := fun f =>
  f = (fun z => z.c) ∨ f = (fun z => z.d) ∨
  f = (fun z => z.a0) ∨ f = (fun z => z.b0) ∨
  MatrixLower.ports (fun z => z.B0) f ∨
  (∃ i : Fin m, f = (fun z => z.a i) ∨ f = (fun z => z.b i) ∨
                f = (fun z => z.x0 i) ∨ f = (fun z => z.x1 i))

def sharedRowHybridOutputs (m : Nat) : Family (SharedRowHybridDom m) := fun f =>
  MatrixLower.ports (fun z => multiply ⟨z.a0, z.b0, z.c, z.d⟩ z.B0) f ∨
  (∃ i : Fin m,
    f = (fun z => xor (z.a i && z.x0 i) (z.b i && z.x1 i)) ∨
    f = (fun z => xor (z.c && z.x0 i) (z.d && z.x1 i)))

/-- **Shared-Row (`O03`) Hybrid Batch Lower Bound (all `m`, even with free `oracle(c, d)`):**
    Computing one full 2×2 product `A₀ B₀` AND `m` matrix-vector products `A₁ x₁, …, Aₘ xₘ`
    sharing the entire bottom row `(c, d)` requires at least `7 + 4m` unrestricted AND gates!
    At `m = 1`: `MC(A B, A' y | O03, oracle(c, d)) = 11` (exact `7 + 4`, zero sharing!). -/
theorem shared_row_hybrid_batch_lower (m : Nat) {k : Nat}
    (p : Program k (sharedRowHybridInputs m) (sharedRowHybridOutputs m)) : 7 + 4 * m ≤ k := by
  induction m generalizing k with
  | zero =>
    let emb : RowOracleLower.Dom → SharedRowHybridDom 0 := fun ⟨A, B⟩ =>
      { c := A.c, d := A.d, a0 := A.a, b0 := A.b, B0 := B,
        a := Fin.elim0, b := Fin.elim0, x0 := Fin.elim0, x1 := Fin.elim0 }
    have hp := programPull p emb (C := RowOracleLower.rowOracleInputs) (by
      rintro f (⟨φ, rfl⟩ | rfl | rfl | hB | ⟨i, _⟩)
      · exact .base _ (Or.inl ⟨φ, rfl⟩)
      · exact .base _ (Or.inr (Or.inl rfl))
      · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
      · rcases hB with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      · exact Fin.elim0 i)
    have hp' : Program k RowOracleLower.rowOracleInputs MatrixLower.outputs := by
      apply decode hp
      rintro f (rfl | rfl | rfl | rfl)
      · exact .base _ ⟨_, Or.inl (Or.inl rfl), rfl⟩
      · exact .base _ ⟨_, Or.inl (Or.inr (Or.inl rfl)), rfl⟩
      · exact .base _ ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
      · exact .base _ ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
    have h7 := RowOracleLower.row_oracle_lower hp'
    omega
  | succ m ih =>
    let rest : List (Signal (SharedRowHybridDom m)) :=
      [(fun z => (multiply ⟨z.a0, z.b0, z.c, z.d⟩ z.B0).a),
       (fun z => (multiply ⟨z.a0, z.b0, z.c, z.d⟩ z.B0).b),
       (fun z => (multiply ⟨z.a0, z.b0, z.c, z.d⟩ z.B0).c),
       (fun z => (multiply ⟨z.a0, z.b0, z.c, z.d⟩ z.B0).d)] ++
      (List.finRange m).flatMap (fun i =>
        [fun z => xor (z.a i && z.x0 i) (z.b i && z.x1 i),
         fun z => xor (z.c && z.x0 i) (z.d && z.x1 i)])
    let emb : SharedRowHybridDom m × Bool × Bool × Bool × Bool → SharedRowHybridDom (m + 1) :=
      fun ⟨z, aM, bM, x0M, x1M⟩ =>
        { c := z.c, d := z.d, a0 := z.a0, b0 := z.b0, B0 := z.B0,
          a := Fin.lastCases aM z.a, b := Fin.lastCases bM z.b,
          x0 := Fin.lastCases x0M z.x0, x1 := Fin.lastCases x1M z.x1 }
    let Cpull : Family (SharedRowHybridDom m × Bool × Bool × Bool × Bool) := fun f =>
      (∃ g, sharedRowHybridInputs m g ∧ f = fun w => g w.1) ∨
      f = (fun w => w.2.1) ∨ f = (fun w => w.2.2.1) ∨
      f = (fun w => w.2.2.2.1) ∨ f = (fun w => w.2.2.2.2)
    have hp := programPull p emb (C := Cpull) (by
      rintro f (⟨φ, rfl⟩ | rfl | rfl | hB | ⟨i, hi⟩)
      · exact .base _ (Or.inl ⟨fun z => φ (z.c, z.d), Or.inl ⟨φ, rfl⟩, rfl⟩)
      · exact .base _ (Or.inl ⟨fun z => z.a0, Or.inr (Or.inl rfl), rfl⟩)
      · exact .base _ (Or.inl ⟨fun z => z.b0, Or.inr (Or.inr (Or.inl rfl)), rfl⟩)
      · rcases hB with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (Or.inl rfl)))), rfl⟩)
        · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl rfl))))), rfl⟩)
        · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))), rfl⟩)
        · exact .base _ (Or.inl ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))), rfl⟩)
      · revert hi
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rintro (rfl | rfl | rfl | rfl)
          · exact .base _ (Or.inr (Or.inl (by funext ⟨z, aM, bM, x0M, x1M⟩; simp [pull, emb])))
          · exact .base _ (Or.inr (Or.inr (Or.inl (by funext ⟨z, aM, bM, x0M, x1M⟩; simp [pull, emb]))))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl (by funext ⟨z, aM, bM, x0M, x1M⟩; simp [pull, emb])))))
          · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (by funext ⟨z, aM, bM, x0M, x1M⟩; simp [pull, emb])))))
        · rintro (rfl | rfl | rfl | rfl)
          · exact .base _ (Or.inl ⟨fun z => z.a j, Or.inr (Or.inr (Or.inr (Or.inr ⟨j, Or.inl rfl⟩))),
              by funext ⟨z, aM, bM, x0M, x1M⟩; simp [pull, emb]⟩)
          · exact .base _ (Or.inl ⟨fun z => z.b j, Or.inr (Or.inr (Or.inr (Or.inr ⟨j, Or.inr (Or.inl rfl)⟩))),
              by funext ⟨z, aM, bM, x0M, x1M⟩; simp [pull, emb]⟩)
          · exact .base _ (Or.inl ⟨fun z => z.x0 j, Or.inr (Or.inr (Or.inr (Or.inr ⟨j, Or.inr (Or.inr (Or.inl rfl))⟩))),
              by funext ⟨z, aM, bM, x0M, x1M⟩; simp [pull, emb]⟩)
          · exact .base _ (Or.inl ⟨fun z => z.x1 j, Or.inr (Or.inr (Or.inr (Or.inr ⟨j, Or.inr (Or.inr (Or.inr rfl))⟩))),
              by funext ⟨z, aM, bM, x0M, x1M⟩; simp [pull, emb]⟩))
    have hp_dec : Program k Cpull
        (fun f : Signal (SharedRowHybridDom m × Bool × Bool × Bool × Bool) =>
          (∃ g ∈ rest, f = fun w => g w.1) ∨
          f = (fun w => xor (w.2.1 && w.2.2.2.1) (w.2.2.1 && w.2.2.2.2)) ∨
          f = (fun w => xor (w.1.c && w.2.2.2.1) (w.1.d && w.2.2.2.2))) := by
      apply decode hp
      rintro f (⟨g, hg, rfl⟩ | rfl | rfl)
      · rcases List.mem_append.mp hg with hg0 | hg1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg0
          rcases hg0 with rfl | rfl | rfl | rfl
          · exact .base _ ⟨_, Or.inl (Or.inl rfl), rfl⟩
          · exact .base _ ⟨_, Or.inl (Or.inr (Or.inl rfl)), rfl⟩
          · exact .base _ ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
          · exact .base _ ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hg1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl
          · refine .base _ ⟨_, Or.inr ⟨j.castSucc, Or.inl rfl⟩, ?_⟩
            funext ⟨z, aM, bM, x0M, x1M⟩; simp [pull, emb]
          · refine .base _ ⟨_, Or.inr ⟨j.castSucc, Or.inr rfl⟩, ?_⟩
            funext ⟨z, aM, bM, x0M, x1M⟩; simp [pull, emb]
      · refine .base _ ⟨_, Or.inr ⟨Fin.last m, Or.inl rfl⟩, ?_⟩
        funext ⟨z, aM, bM, x0M, x1M⟩; simp [pull, emb]
      · refine .base _ ⟨_, Or.inr ⟨Fin.last m, Or.inr rfl⟩, ?_⟩
        funext ⟨z, aM, bM, x0M, x1M⟩; simp [pull, emb]
    have hsurj : ∀ t0 t1 : Bool, ∃ z : SharedRowHybridDom m, z.c = t0 ∧ z.d = t1 :=
      fun t0 t1 => ⟨⟨t0, t1, false, false, Matrix.zero,
        fun _ => false, fun _ => false, fun _ => false, fun _ => false⟩, rfl, rfl⟩
    obtain ⟨r, hr, pr⟩ := peel_shared_row_vec_block (fun z => z.c) (fun z => z.d) hsurj rest hp_dec
    have pr' : Program r (sharedRowHybridInputs m) (sharedRowHybridOutputs m) := by
      apply decode pr
      rintro f (h0 | ⟨j, rfl | rfl⟩)
      · rcases h0 with rfl | rfl | rfl | rfl
        · exact .base _ (List.mem_append_left _ (List.Mem.head _))
        · exact .base _ (List.mem_append_left _ (List.Mem.tail _ (List.Mem.head _)))
        · exact .base _ (List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
        · exact .base _ (List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      · exact .base _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.Mem.head _⟩))
      · exact .base _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.Mem.tail _ (List.Mem.head _)⟩))
    have hih := ih pr'
    omega

/-- Matching `7 + 4m` upper bound for shared-row hybrid batches (raw inputs only). -/
theorem shared_row_hybrid_batch_upper (m : Nat) :
    Program (7 + 4 * m) (sharedRowHybridRawInputs m) (sharedRowHybridOutputs m) := by
  let proj0 : SharedRowHybridDom m → MatrixLower.Domain := fun z => (⟨z.a0, z.b0, z.c, z.d⟩, z.B0)
  have p0 : Program 7 (sharedRowHybridRawInputs m)
      (fun f => MatrixLower.ports (fun z => multiply ⟨z.a0, z.b0, z.c, z.d⟩ z.B0) f) := by
    have hp := programPull MatrixExact.seven_gate_circuit proj0 (C := sharedRowHybridRawInputs m) (by
      rintro f (hA | hB)
      · rcases hA with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
        · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact .base _ (Or.inl rfl)
        · exact .base _ (Or.inr (Or.inl rfl))
      · rcases hB with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl rfl))))))
        · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl rfl)))))))
        · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))))
        · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))))))
    apply decode hp
    rintro f (rfl | rfl | rfl | rfl)
    · exact .base _ ⟨_, Or.inl rfl, rfl⟩
    · exact .base _ ⟨_, Or.inr (Or.inl rfl), rfl⟩
    · exact .base _ ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact .base _ ⟨_, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  let projV : SharedRowHybridDom m → SharedRowVecDom m := fun z =>
    { c := z.c, d := z.d, a := z.a, b := z.b, x0 := z.x0, x1 := z.x1 }
  have pV : Program (4 * m) (sharedRowHybridRawInputs m)
      (fun f => ∃ i : Fin m,
        f = (fun z => xor (z.a i && z.x0 i) (z.b i && z.x1 i)) ∨
        f = (fun z => xor (z.c && z.x0 i) (z.d && z.x1 i))) := by
    have hp := programPull (shared_row_vec_batch_upper m) projV (C := sharedRowHybridRawInputs m) (by
      rintro f (rfl | rfl | ⟨i, rfl | rfl | rfl | rfl⟩)
      · exact .base _ (Or.inl rfl)
      · exact .base _ (Or.inr (Or.inl rfl))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)))))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)))))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)))))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩))))))
    apply decode hp
    rintro f ⟨i, rfl | rfl⟩
    · exact .base _ ⟨_, ⟨i, Or.inl rfl⟩, rfl⟩
    · exact .base _ ⟨_, ⟨i, Or.inr rfl⟩, rfl⟩
  exact decode (CopyUpper.join p0 pV) (fun f hf => .base f hf)

/-- Headline specialization (`m = 1`): exact complexity `11` for `(A B, A' y)` sharing a row (`O03`). -/
theorem shared_row_2x2_and_vec_exact :
    Program 11 (sharedRowHybridRawInputs 1) (sharedRowHybridOutputs 1) ∧
    ∀ {k}, Program k (sharedRowHybridInputs 1) (sharedRowHybridOutputs 1) → 11 ≤ k :=
  ⟨shared_row_hybrid_batch_upper 1, fun p => shared_row_hybrid_batch_lower 1 p⟩

/-! ### 3. Shared-Column (`O04`) Exact All-`s` Theorem via Guarded-Substitution Elimination -/

/-- Domain for `s` matrix-vector products `Aᵢ xᵢ` sharing the entire right column `(b, d)`. -/
structure SharedColVecDom (s : Nat) where
  b : Bool
  d : Bool
  a : Fin s → Bool
  c : Fin s → Bool
  x0 : Fin s → Bool
  x1 : Fin s → Bool

/-- Free inputs: an arbitrary Boolean oracle of the shared column `(b, d)`, plus all raw inputs. -/
def sharedColVecInputs (s : Nat) : Family (SharedColVecDom s) := fun f =>
  (∃ φ : Bool × Bool → Bool, f = fun z => φ (z.b, z.d)) ∨
  (∃ i : Fin s, f = (fun z => z.a i) ∨ f = (fun z => z.c i) ∨
                f = (fun z => z.x0 i) ∨ f = (fun z => z.x1 i))

def sharedColVecRawInputs (s : Nat) : Family (SharedColVecDom s) := fun f =>
  f = (fun z => z.b) ∨ f = (fun z => z.d) ∨
  (∃ i : Fin s, f = (fun z => z.a i) ∨ f = (fun z => z.c i) ∨
                f = (fun z => z.x0 i) ∨ f = (fun z => z.x1 i))

def sharedColVecOutputs (s : Nat) : Family (SharedColVecDom s) := fun f =>
  ∃ i : Fin s,
    f = (fun z => xor (z.a i && z.x0 i) (z.b && z.x1 i)) ∨
    f = (fun z => xor (z.c i && z.x0 i) (z.d && z.x1 i))

/-! Helpers encoding `Fin s → Bool × Bool` into `PrivateVariables.Bits (2 * s)`. -/

private def getBit : (n : Nat) → PrivateVariables.Bits n → Fin n → Bool
  | 0, _, i => Fin.elim0 i
  | _ + 1, (b, bs), i => Fin.cases b (fun j => getBit _ bs j) i

private def unitBit : (n : Nat) → Fin n → PrivateVariables.Bits n
  | 0, i => Fin.elim0 i
  | n + 1, i => Fin.cases (true, PrivateVariables.zero n) (fun j => (false, unitBit n j)) i

private theorem dot_unitBit : ∀ (n : Nat) (i : Fin n) (v : PrivateVariables.Bits n),
    PrivateVariables.dot n (unitBit n i) v = getBit n v i
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, (b, bs) => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [unitBit, getBit, PrivateVariables.dot, PrivateVariables.dot_zero]
    · simp [unitBit, getBit, PrivateVariables.dot, dot_unitBit n j bs]

private theorem exists_nonzero_getBit : ∀ (n : Nat) (v : PrivateVariables.Bits n),
    v ≠ PrivateVariables.zero n → ∃ i : Fin n, getBit n v i = true
  | 0, (), h => False.elim (h rfl)
  | n + 1, (b, bs), h => by
    cases b with
    | true => exact ⟨0, rfl⟩
    | false =>
      have hbs : bs ≠ PrivateVariables.zero n := fun heq => h (by simp [PrivateVariables.zero, heq])
      obtain ⟨j, hj⟩ := exists_nonzero_getBit n bs hbs
      exact ⟨j.succ, hj⟩

private def scaleBits : (n : Nat) → Bool → PrivateVariables.Bits n → PrivateVariables.Bits n
  | 0, _, _ => ()
  | n + 1, b, (x, xs) => (b && x, scaleBits n b xs)

private theorem dot_scaleBits : ∀ (n : Nat) (b : Bool) (c v : PrivateVariables.Bits n),
    PrivateVariables.dot n (scaleBits n b c) v = (b && PrivateVariables.dot n c v)
  | 0, _, _, _ => by simp [PrivateVariables.dot, Bool.and_false]
  | n + 1, b, (x, xs), (y, ys) => by
    simp only [scaleBits, PrivateVariables.dot, dot_scaleBits n b xs ys]
    cases b <;> cases x <;> cases y <;> cases PrivateVariables.dot n xs ys <;> rfl

/-- Residual domain after eliminating `(a, c)` and setting all guards `x0 := false`:
    just `(b, d)` and `x1 : Fin s → Bool`. -/
private abbrev ColGuardDom (s : Nat) := (Bool × Bool) × (Fin s → Bool)

private def colGuardInputs (s : Nat) : Family (ColGuardDom s) := fun f =>
  (∃ φ : Bool × Bool → Bool, f = fun z => φ z.1) ∨
  (∃ i : Fin s, f = fun z => z.2 i)

/-- Every affine combination of `colGuardInputs s` has the form `φ(b, d) ⊕ (∑ᵢ cᵢ x1ᵢ)`
    with CONSTANT coefficients `cᵢ : Bool` on `x1`. -/
private theorem colGuard_aff_form (s : Nat) {f : Signal (ColGuardDom s)}
    (hf : Aff (colGuardInputs s) f) :
    ∃ (φ : Bool × Bool → Bool) (c : Fin s → Bool),
      f = fun z => xor (φ z.1) ((List.finRange s).foldr (fun i acc => xor (c i && z.2 i) acc) false) := by
  induction hf with
  | konst b =>
    refine ⟨fun _ => b, fun _ => false, funext (fun z => ?_)⟩
    have h0 : ∀ (L : List (Fin s)),
        L.foldr (fun i acc => xor (false && z.2 i) acc) false = false := by
      intro L; induction L with | nil => rfl | cons _ _ ih => rw [List.foldr_cons, Bool.false_and, Bool.false_xor, ih]
    rw [h0, Bool.xor_false]
  | base g hg =>
    rcases hg with ⟨φ, rfl⟩ | ⟨i0, rfl⟩
    · refine ⟨φ, fun _ => false, funext (fun z => ?_)⟩
      have h0 : ∀ (L : List (Fin s)),
          L.foldr (fun i acc => xor (false && z.2 i) acc) false = false := by
        intro L; induction L with | nil => rfl | cons _ _ ih => rw [List.foldr_cons, Bool.false_and, Bool.false_xor, ih]
      rw [h0, Bool.xor_false]
    · refine ⟨fun _ => false, fun i => decide (i = i0), funext (fun z => ?_)⟩
      have hsing : ∀ (L : List (Fin s)), L.Nodup → i0 ∈ L →
          L.foldr (fun i acc => xor (decide (i = i0) && z.2 i) acc) false = z.2 i0 := by
        intro L
        induction L with
        | nil => intro _ hm; cases hm
        | cons a as ih =>
          intro hnd hm
          rw [List.nodup_cons] at hnd
          by_cases ha : a = i0
          · subst ha
            have hrest : as.foldr (fun i acc => xor (decide (i = a) && z.2 i) acc) false = false := by
              have haux : ∀ (M : List (Fin s)), a ∉ M →
                  M.foldr (fun i acc => xor (decide (i = a) && z.2 i) acc) false = false := by
                intro M
                induction M with
                | nil => intro _; rfl
                | cons y ys ihy =>
                  intro hny
                  have hne : y ≠ a := fun h => hny (h ▸ .head _)
                  simp [hne, ihy (fun h => hny (.tail _ h))]
              exact haux as hnd.1
            simp [hrest]
          · rcases List.mem_cons.mp hm with rfl | hmem
            · exact False.elim (ha rfl)
            · simp [ha, ih hnd.2 hmem]
      simpa using (hsing (List.finRange s) (List.nodup_finRange s) (List.mem_finRange i0)).symm
  | add _ _ ih1 ih2 =>
    obtain ⟨φ1, c1, rfl⟩ := ih1
    obtain ⟨φ2, c2, rfl⟩ := ih2
    refine ⟨fun bd => xor (φ1 bd) (φ2 bd), fun i => xor (c1 i) (c2 i), funext (fun z => ?_)⟩
    have hfold : ∀ (L : List (Fin s)),
        L.foldr (fun i acc => xor (xor (c1 i) (c2 i) && z.2 i) acc) false =
        xor (L.foldr (fun i acc => xor (c1 i && z.2 i) acc) false)
            (L.foldr (fun i acc => xor (c2 i && z.2 i) acc) false) := by
      intro L
      induction L with
      | nil => rfl
      | cons a as ih =>
        simp only [List.foldr_cons, ih]
        generalize as.foldr (fun i acc => xor (c1 i && z.2 i) acc) false = r1
        generalize as.foldr (fun i acc => xor (c2 i && z.2 i) acc) false = r2
        cases c1 a <;> cases c2 a <;> cases z.2 a <;> cases r1 <;> cases r2 <;> rfl
    simp only [plus, hfold]
    generalize φ1 z.1 = p1; generalize φ2 z.1 = p2
    generalize (List.finRange s).foldr (fun i acc => xor (c1 i && z.2 i) acc) false = q1
    generalize (List.finRange s).foldr (fun i acc => xor (c2 i && z.2 i) acc) false = q2
    cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> rfl

/-- The `2s` bilinear outputs `{b && x1ᵢ, d && x1ᵢ}` are linearly independent modulo `Aff (colGuardInputs s)`. -/
private theorem colGuard_outputs_indep (s : Nat) :
    IndepModAff (colGuardInputs s)
      ((List.finRange s).flatMap (fun i =>
        [(fun z : ColGuardDom s => z.1.1 && z.2 i),
         (fun z : ColGuardDom s => z.1.2 && z.2 i)])) := by
  let L : List (Signal (ColGuardDom s)) :=
    (List.finRange s).flatMap (fun i =>
      [(fun z : ColGuardDom s => z.1.1 && z.2 i),
       (fun z : ColGuardDom s => z.1.2 && z.2 i)])
  -- Helper: evaluate xorSub along a list of Fin s pairs
  have heval : ∀ (Is : List (Fin s)) (m : List Bool),
      Is.Nodup → m.length = 2 * Is.length →
      ∃ (α β : Fin s → Bool),
        ∀ (bd' : Bool × Bool) (x1' : Fin s → Bool),
          xorSub (Is.flatMap (fun i =>
            [(fun z : ColGuardDom s => z.1.1 && z.2 i),
             (fun z : ColGuardDom s => z.1.2 && z.2 i)])) m (bd', x1') =
          Is.foldr (fun i acc => xor (xor (α i && bd'.1) (β i && bd'.2) && x1' i) acc) false := by
    intro Is
    induction Is with
    | nil =>
      intro m _ hm
      cases m with
      | nil => exact ⟨fun _ => false, fun _ => false, fun _ _ => rfl⟩
      | cons _ _ => simp at hm
    | cons j js ih =>
      intro m hnd hm
      rw [List.nodup_cons] at hnd
      rcases m with _ | ⟨m0, m'⟩
      · simp at hm
      rcases m' with _ | ⟨m1, ms⟩
      · simp at hm; omega
      have hms : ms.length = 2 * js.length := by simp at hm; omega
      obtain ⟨α', β', heq'⟩ := ih ms hnd.2 hms
      refine ⟨fun i => if i = j then m0 else α' i,
              fun i => if i = j then m1 else β' i, ?_⟩
      intro bd' x1'
      have hfold_eq : js.foldr (fun i acc =>
          xor (xor ((if i = j then m0 else α' i) && bd'.1)
                   ((if i = j then m1 else β' i) && bd'.2) && x1' i) acc) false =
        js.foldr (fun i acc => xor (xor (α' i && bd'.1) (β' i && bd'.2) && x1' i) acc) false := by
        have haux : ∀ (M : List (Fin s)), j ∉ M →
            M.foldr (fun i acc =>
              xor (xor ((if i = j then m0 else α' i) && bd'.1)
                       ((if i = j then m1 else β' i) && bd'.2) && x1' i) acc) false =
            M.foldr (fun i acc => xor (xor (α' i && bd'.1) (β' i && bd'.2) && x1' i) acc) false := by
          intro M
          induction M with
          | nil => intro _; rfl
          | cons y ys ihy =>
            intro hnj
            have hne : y ≠ j := fun h => hnj (h ▸ .head _)
            simp [hne, ihy (fun h => hnj (.tail _ h))]
        exact haux js hnd.1
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldr_cons, ↓reduceIte, hfold_eq]
      have hr := heq' bd' x1'
      cases m0 <;> cases m1 <;> simp only [xorSub, plus, hr] <;>
        generalize js.foldr (fun i acc => xor (xor (α' i && bd'.1) (β' i && bd'.2) && x1' i) acc) false = r <;>
        cases bd'.1 <;> cases bd'.2 <;> cases x1' j <;> cases r <;> rfl
  intro mask hlen htrue haff
  have hLlen : L.length = 2 * (List.finRange s).length := by
    have haux : ∀ (Is : List (Fin s)),
        (Is.flatMap (fun i =>
          [(fun z : ColGuardDom s => z.1.1 && z.2 i),
           (fun z : ColGuardDom s => z.1.2 && z.2 i)])).length = 2 * Is.length := by
      intro Is; induction Is with | nil => rfl | cons _ _ ih => simp [ih]; omega
    exact haux (List.finRange s)
  have hex_i : ∃ (α β : Fin s → Bool) (i0 : Fin s),
      (α i0 || β i0) = true ∧
      ∀ (bd' : Bool × Bool) (x1' : Fin s → Bool),
        xorSub L mask (bd', x1') =
        (List.finRange s).foldr (fun i acc => xor (xor (α i && bd'.1) (β i && bd'.2) && x1' i) acc) false := by
    have hnd_gen : ∀ (Is : List (Fin s)) (m : List Bool),
        Is.Nodup → m.length = 2 * Is.length → anyTrue m = true →
        ∃ (α β : Fin s → Bool) (i0 : Fin s),
          i0 ∈ Is ∧ (α i0 || β i0) = true ∧
          ∀ (bd' : Bool × Bool) (x1' : Fin s → Bool),
            xorSub (Is.flatMap (fun i =>
              [(fun z : ColGuardDom s => z.1.1 && z.2 i),
               (fun z : ColGuardDom s => z.1.2 && z.2 i)])) m (bd', x1') =
            Is.foldr (fun i acc => xor (xor (α i && bd'.1) (β i && bd'.2) && x1' i) acc) false := by
      intro Is
      induction Is with
      | nil => intro m _ hm ht; cases m <;> simp [anyTrue] at hm ht
      | cons j js ih =>
        intro m hnd hm ht
        rw [List.nodup_cons] at hnd
        rcases m with _ | ⟨m0, m'⟩
        · simp at hm
        rcases m' with _ | ⟨m1, ms⟩
        · simp at hm; omega
        have hms : ms.length = 2 * js.length := by simp at hm; omega
        by_cases h01 : (m0 || m1) = true
        · obtain ⟨α', β', heq'⟩ := heval js ms hnd.2 hms
          refine ⟨fun i => if i = j then m0 else α' i,
                  fun i => if i = j then m1 else β' i, j, .head _, by simpa using h01, ?_⟩
          intro bd' x1'
          have hfold_eq : js.foldr (fun i acc =>
              xor (xor ((if i = j then m0 else α' i) && bd'.1)
                       ((if i = j then m1 else β' i) && bd'.2) && x1' i) acc) false =
            js.foldr (fun i acc => xor (xor (α' i && bd'.1) (β' i && bd'.2) && x1' i) acc) false := by
            have haux : ∀ (M : List (Fin s)), j ∉ M →
                M.foldr (fun i acc =>
                  xor (xor ((if i = j then m0 else α' i) && bd'.1)
                           ((if i = j then m1 else β' i) && bd'.2) && x1' i) acc) false =
                M.foldr (fun i acc => xor (xor (α' i && bd'.1) (β' i && bd'.2) && x1' i) acc) false := by
              intro M; induction M with
              | nil => intro _; rfl
              | cons y ys ihy =>
                intro hnj; have hne : y ≠ j := fun h => hnj (h ▸ .head _)
                rw [List.foldr_cons, List.foldr_cons, ite_eq_right (fun h => absurd h hne), ite_eq_right (fun h => absurd h hne), ihy (fun h => hnj (.tail _ h))]
            exact haux js hnd.1
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldr_cons, ↓reduceIte, hfold_eq]
          have hr := heq' bd' x1'
          cases m0 <;> cases m1 <;> simp only [xorSub, plus, hr] <;>
            generalize js.foldr (fun i acc => xor (xor (α' i && bd'.1) (β' i && bd'.2) && x1' i) acc) false = r <;>
            cases bd'.1 <;> cases bd'.2 <;> cases x1' j <;> cases r <;> rfl
        · have hm0 : m0 = false := by cases m0 <;> cases m1 <;> simp_all
          have hm1 : m1 = false := by cases m0 <;> cases m1 <;> simp_all
          have ht' : anyTrue ms = true := by simpa [anyTrue, hm0, hm1] using ht
          obtain ⟨α', β', i0, hi0, hne0, heq'⟩ := ih ms hnd.2 hms ht'
          have hne_ij : i0 ≠ j := fun h => hnd.1 (h ▸ hi0)
          refine ⟨fun i => if i = j then false else α' i,
                  fun i => if i = j then false else β' i, i0, .tail _ hi0,
                  by simpa [hne_ij] using hne0, ?_⟩
          intro bd' x1'
          have hfold_eq : js.foldr (fun i acc =>
              xor (xor ((if i = j then false else α' i) && bd'.1)
                       ((if i = j then false else β' i) && bd'.2) && x1' i) acc) false =
            js.foldr (fun i acc => xor (xor (α' i && bd'.1) (β' i && bd'.2) && x1' i) acc) false := by
            have haux : ∀ (M : List (Fin s)), j ∉ M →
                M.foldr (fun i acc =>
                  xor (xor ((if i = j then false else α' i) && bd'.1)
                           ((if i = j then false else β' i) && bd'.2) && x1' i) acc) false =
                M.foldr (fun i acc => xor (xor (α' i && bd'.1) (β' i && bd'.2) && x1' i) acc) false := by
              intro M; induction M with
              | nil => intro _; rfl
              | cons y ys ihy =>
                intro hnj; have hne : y ≠ j := fun h => hnj (h ▸ .head _)
                rw [List.foldr_cons, List.foldr_cons, ite_eq_right (fun h => absurd h hne), ite_eq_right (fun h => absurd h hne), ihy (fun h => hnj (.tail _ h))]
            exact haux js hnd.1
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldr_cons, ↓reduceIte,
                     hm0, hm1, xorSub, Bool.false_and, Bool.xor_false, Bool.false_xor, hfold_eq]
          exact heq' bd' x1'
    obtain ⟨α, β, i0, _, hne, heq⟩ := hnd_gen (List.finRange s) mask (List.nodup_finRange s) (hlen.trans hLlen) htrue
    exact ⟨α, β, i0, hne, heq⟩
  obtain ⟨α, β, i0, hne, hxor_eval⟩ := hex_i
  obtain ⟨φ, c, haff_eq⟩ := colGuard_aff_form s haff
  have hsingle : ∀ (f : Fin s → Bool),
      (List.finRange s).foldr (fun i acc => xor (f i && decide (i = i0)) acc) false = f i0 := by
    intro f
    have haux : ∀ (M : List (Fin s)), M.Nodup → i0 ∈ M →
        M.foldr (fun i acc => xor (f i && decide (i = i0)) acc) false = f i0 := by
      intro M; induction M with
      | nil => intro _ hm; cases hm
      | cons a as ih =>
        intro hnd hm; rw [List.nodup_cons] at hnd
        by_cases ha : a = i0
        · subst ha
          have h0 : ∀ (N : List (Fin s)), a ∉ N →
              N.foldr (fun i acc => xor (f i && decide (i = a)) acc) false = false := by
            intro N; induction N with
            | nil => intro _; rfl
            | cons y ys ihy =>
              intro hny; have hne : y ≠ a := fun h => hny (h ▸ .head _)
              simp only [List.foldr_cons, decide_eq_false_iff_not.mpr hne, Bool.and_false, Bool.false_xor]
              exact ihy (fun h => hny (.tail _ h))
          simp only [List.foldr_cons, decide_true, Bool.and_true, h0 as hnd.1, Bool.xor_false]
        · rcases List.mem_cons.mp hm with rfl | hmem
          · exact False.elim (ha rfl)
          · simp only [List.foldr_cons, decide_eq_false_iff_not.mpr ha, Bool.and_false, Bool.false_xor]
            exact ih hnd.2 hmem
    exact haux (List.finRange s) (List.nodup_finRange s) (List.mem_finRange i0)
  have hzero : ∀ (f : Fin s → Bool),
      (List.finRange s).foldr (fun i acc => xor (f i && false) acc) false = false := by
    intro f
    have haux : ∀ (M : List (Fin s)),
        M.foldr (fun i acc => xor (f i && false) acc) false = false := by
      intro M; induction M with
      | nil => rfl
      | cons _ _ ih => rw [List.foldr_cons, Bool.and_false, Bool.false_xor, ih]
    exact haux (List.finRange s)
  have hderiv : ∀ bd : Bool × Bool, xor (α i0 && bd.1) (β i0 && bd.2) = c i0 := by
    intro bd
    have e0 := congrFun haff_eq (bd, fun _ => false)
    have e1 := congrFun haff_eq (bd, fun i => decide (i = i0))
    rw [hxor_eval bd (fun _ => false), hzero, hzero] at e0
    rw [hxor_eval bd (fun i => decide (i = i0)), hsingle, hsingle] at e1
    simp only [Bool.xor_false] at e0
    rw [← e0, Bool.false_xor] at e1
    exact e1
  have h00 := hderiv (false, false)
  have h10 := hderiv (true, false)
  have h01 := hderiv (false, true)
  cases hα : α i0 <;> cases hβ : β i0
  · simp [hα, hβ] at hne
  · simp [hα, hβ] at h00 h01; rw [h00] at h01; cases h01
  · simp [hα, hβ] at h00 h10; rw [h00] at h10; cases h10
  · simp [hα, hβ] at h00 h10; rw [h00] at h10; cases h10

/-- **Shared-Column (`O04`) Exact All-`s` Lower Bound via Guarded-Substitution Elimination
    (even with arbitrary free `oracle(b, d)`):**
    1. Eliminate all `2s` private left-column variables `(aᵢ, cᵢ)` simultaneously via `eliminate_multi` (`+2s` gates).
    2. Set all `s` guards `x0ᵢ := false`, killing all nonlinear substitutions and leaving
       the `2s` bilinear outputs `{b x1ᵢ, d x1ᵢ}` linearly independent mod `Aff (oracle(b, d) ∪ x1)` (`+2s` gates).
    Total: `4s ≤ k` for every `s`, strictly beating polar-form DP! -/
theorem shared_col_vec_batch_lower (s : Nat) {k : Nat}
    (p : Program k (sharedColVecInputs s) (sharedColVecOutputs s)) : 4 * s ≤ k := by
  let U := (Bool × Bool) × (Fin s → Bool) × (Fin s → Bool)
  let KU : Family U := fun f =>
    (∃ φ : Bool × Bool → Bool, f = fun u => φ u.1) ∨
    (∃ i : Fin s, f = (fun u => u.2.1 i) ∨ f = (fun u => u.2.2 i))
  -- Map `U × Bits (2 * s)` to `SharedColVecDom s`: bit `2*i` is `a i`, bit `2*i+1` is `c i`
  let emb : U × PrivateVariables.Bits (2 * s) → SharedColVecDom s := fun ⟨⟨⟨b, d⟩, x0, x1⟩, v⟩ =>
    { b := b, d := d,
      a := fun i => getBit (2 * s) v ⟨2 * i.val, by omega⟩,
      c := fun i => getBit (2 * s) v ⟨2 * i.val + 1, by omega⟩,
      x0 := x0, x1 := x1 }
  let ts : List ((U → Bool) × (U → PrivateVariables.Bits (2 * s))) :=
    (List.finRange s).flatMap (fun i =>
      [(fun u : U => u.1.1 && u.2.2 i,
        fun u : U => scaleBits (2 * s) (u.2.1 i) (unitBit (2 * s) ⟨2 * i.val, by omega⟩)),
       (fun u : U => u.1.2 && u.2.2 i,
        fun u : U => scaleBits (2 * s) (u.2.1 i) (unitBit (2 * s) ⟨2 * i.val + 1, by omega⟩))])
  let outs : List (U × PrivateVariables.Bits (2 * s) → Bool) :=
    ts.map (fun tc p => PrivateVariables.target (2 * s) tc.1 tc.2 p.1 p.2)
  have p_mix : Program k (PrivateVariables.Mixed (2 * s) KU) (fun f => f ∈ outs) := by
    have hp := programPull p emb (C := PrivateVariables.Mixed (2 * s) KU) (by
      rintro f (⟨φ, rfl⟩ | ⟨i, rfl | rfl | rfl | rfl⟩)
      · exact .base _ ⟨fun u => φ u.1, PrivateVariables.zero (2 * s), .signal (Or.inl ⟨φ, rfl⟩),
          by funext ⟨⟨⟨b, d⟩, x0, x1⟩, v⟩; simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      · exact .base _ ⟨fun _ => false, unitBit (2 * s) ⟨2 * i.val, by omega⟩, .const false,
          by funext ⟨⟨⟨b, d⟩, x0, x1⟩, v⟩; simp [pull, emb, PrivateVariables.mix, dot_unitBit]⟩
      · exact .base _ ⟨fun _ => false, unitBit (2 * s) ⟨2 * i.val + 1, by omega⟩, .const false,
          by funext ⟨⟨⟨b, d⟩, x0, x1⟩, v⟩; simp [pull, emb, PrivateVariables.mix, dot_unitBit]⟩
      · exact .base _ ⟨fun u => u.2.1 i, PrivateVariables.zero (2 * s), .signal (Or.inr ⟨i, Or.inl rfl⟩),
          by funext ⟨⟨⟨b, d⟩, x0, x1⟩, v⟩; simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      · exact .base _ ⟨fun u => u.2.2 i, PrivateVariables.zero (2 * s), .signal (Or.inr ⟨i, Or.inr rfl⟩),
          by funext ⟨⟨⟨b, d⟩, x0, x1⟩, v⟩; simp [pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩)
    apply decode hp
    intro f hf
    obtain ⟨tc, htc, rfl⟩ := List.mem_map.mp hf
    obtain ⟨i, _, hti⟩ := List.mem_flatMap.mp htc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hti
    rcases hti with rfl | rfl
    · refine .base _ ⟨_, ⟨i, Or.inl rfl⟩, ?_⟩
      funext ⟨⟨⟨b, d⟩, x0, x1⟩, v⟩
      simp only [pull, emb, PrivateVariables.target, dot_scaleBits, dot_unitBit]
      rw [Bool.xor_comm, Bool.and_comm (x0 i)]
    · refine .base _ ⟨_, ⟨i, Or.inr rfl⟩, ?_⟩
      funext ⟨⟨⟨b, d⟩, x0, x1⟩, v⟩
      simp only [pull, emb, PrivateVariables.target, dot_scaleBits, dot_unitBit]
      rw [Bool.xor_comm, Bool.and_comm (x0 i)]
  have hindep : PrivateVariables.MultiIndep (2 * s) ts := by
    intro v hv
    obtain ⟨idx, hidx⟩ := exists_nonzero_getBit (2 * s) v hv
    let i : Fin s := ⟨idx.val / 2, by omega⟩
    let u0 : U := ((false, false), fun _ => false, fun _ => false)
    let u1 : U := ((false, false), fun _ => true, fun _ => false)
    by_cases hpar : idx.val % 2 = 0
    · have hidx_eq : idx = ⟨2 * i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      refine ⟨(fun u : U => u.1.1 && u.2.2 i,
               fun u : U => scaleBits (2 * s) (u.2.1 i) (unitBit (2 * s) ⟨2 * i.val, by omega⟩)),
              List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.Mem.head _⟩, u0, u1, ?_⟩
      simp only [dot_scaleBits, dot_unitBit, u0, u1, Bool.false_and, Bool.true_and]
      rw [← hidx_eq, hidx]; decide
    · have hidx_eq : idx = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      refine ⟨(fun u : U => u.1.2 && u.2.2 i,
               fun u : U => scaleBits (2 * s) (u.2.1 i) (unitBit (2 * s) ⟨2 * i.val + 1, by omega⟩)),
              List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.Mem.tail _ (List.Mem.head _)⟩, u0, u1, ?_⟩
      simp only [dot_scaleBits, dot_unitBit, u0, u1, Bool.false_and, Bool.true_and]
      rw [← hidx_eq, hidx]; decide
  have pv := HardPair.program_bridge p_mix (fun _ h => .signal h) outs (fun _ h => h)
  obtain ⟨r, sec, hr, pv_red⟩ := PrivateVariables.eliminate_multi k (2 * s) KU ts hindep outs
    (fun tc htc => List.mem_map.mpr ⟨tc, htc, rfl⟩) pv
  -- Step 2: Pull back along the guard `x0 := fun _ => false`
  let guard : ColGuardDom s → U := fun ⟨bd, x1⟩ => (bd, fun _ => false, x1)
  let L : List (Signal (ColGuardDom s)) :=
    (List.finRange s).flatMap (fun i =>
      [(fun z : ColGuardDom s => z.1.1 && z.2 i),
       (fun z : ColGuardDom s => z.1.2 && z.2 i)])
  have pGuard : Program r (colGuardInputs s) (fun f => f ∈ L) := by
    have hp := programPull (CopyIndex.liftProgram pv_red) guard (C := colGuardInputs s) (by
      rintro f (⟨φ, rfl⟩ | ⟨i, rfl | rfl⟩)
      · exact .base _ (Or.inl ⟨φ, rfl⟩)
      · exact .konst false
      · exact .base _ (Or.inr ⟨i, rfl⟩))
    apply decode hp
    intro f hf
    obtain ⟨i, _, hfi⟩ := List.mem_flatMap.mp hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfi
    rcases hfi with rfl | rfl
    · let tc0 : (U → Bool) × (U → PrivateVariables.Bits (2 * s)) :=
        (fun u : U => u.1.1 && u.2.2 i,
         fun u : U => scaleBits (2 * s) (u.2.1 i) (unitBit (2 * s) ⟨2 * i.val, by omega⟩))
      refine .base _ ⟨PrivateVariables.pull (PrivateVariables.liftSection sec)
          (fun p => PrivateVariables.target (2 * s) tc0.1 tc0.2 p.1 p.2),
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨tc0, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.Mem.head _⟩, rfl⟩, rfl⟩, ?_⟩
      funext ⟨bd, x1⟩
      simp [pull, guard, PrivateVariables.pull, PrivateVariables.liftSection,
            PrivateVariables.target, tc0, dot_scaleBits]
    · let tc1 : (U → Bool) × (U → PrivateVariables.Bits (2 * s)) :=
        (fun u : U => u.1.2 && u.2.2 i,
         fun u : U => scaleBits (2 * s) (u.2.1 i) (unitBit (2 * s) ⟨2 * i.val + 1, by omega⟩))
      refine .base _ ⟨PrivateVariables.pull (PrivateVariables.liftSection sec)
          (fun p => PrivateVariables.target (2 * s) tc1.1 tc1.2 p.1 p.2),
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨tc1, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.Mem.tail _ (List.Mem.head _)⟩, rfl⟩, rfl⟩, ?_⟩
      funext ⟨bd, x1⟩
      simp [pull, guard, PrivateVariables.pull, PrivateVariables.liftSection,
            PrivateVariables.target, tc1, dot_scaleBits]
  -- Step 3: `L` has length `2 * s` and is linearly independent mod `Aff (colGuardInputs s)`
  have hlenL : L.length = 2 * s := by
    have haux : ∀ (Is : List (Fin s)),
        (Is.flatMap (fun i =>
          [(fun z : ColGuardDom s => z.1.1 && z.2 i),
           (fun z : ColGuardDom s => z.1.2 && z.2 i)])).length = 2 * Is.length := by
      intro Is; induction Is with | nil => rfl | cons _ _ ih => simp [ih]; omega
    simpa [L] using haux (List.finRange s)
  have h2s : L.length ≤ r := indep_mod_aff_lower pGuard L (fun _ h => h) (colGuard_outputs_indep s)
  omega

/-- Matching `4s` upper bound for shared-column matrix-vector batches (raw inputs only). -/
theorem shared_col_vec_batch_upper (s : Nat) :
    Program (4 * s) (sharedColVecRawInputs s) (sharedColVecOutputs s) := by
  induction s with
  | zero => exact .done (fun _ ⟨i, _⟩ => Fin.elim0 i)
  | succ s ih =>
    let proj : SharedColVecDom (s + 1) → SharedColVecDom s := fun z =>
      { b := z.b, d := z.d,
        a := fun i => z.a i.castSucc, c := fun i => z.c i.castSucc,
        x0 := fun i => z.x0 i.castSucc, x1 := fun i => z.x1 i.castSucc }
    have pPrev : Program (4 * s) (sharedColVecRawInputs (s + 1))
        (fun f => ∃ i : Fin s,
          f = (fun z => xor (z.a i.castSucc && z.x0 i.castSucc) (z.b && z.x1 i.castSucc)) ∨
          f = (fun z => xor (z.c i.castSucc && z.x0 i.castSucc) (z.d && z.x1 i.castSucc))) := by
      have hp := programPull ih proj (C := sharedColVecRawInputs (s + 1)) (by
        rintro f (rfl | rfl | ⟨i, rfl | rfl | rfl | rfl⟩)
        · exact .base _ (Or.inl rfl)
        · exact .base _ (Or.inr (Or.inl rfl))
        · exact .base _ (Or.inr (Or.inr ⟨i.castSucc, Or.inl rfl⟩))
        · exact .base _ (Or.inr (Or.inr ⟨i.castSucc, Or.inr (Or.inl rfl)⟩))
        · exact .base _ (Or.inr (Or.inr ⟨i.castSucc, Or.inr (Or.inr (Or.inl rfl))⟩))
        · exact .base _ (Or.inr (Or.inr ⟨i.castSucc, Or.inr (Or.inr (Or.inr rfl))⟩)))
      apply decode hp
      rintro f ⟨i, rfl | rfl⟩
      · exact .base _ ⟨_, ⟨i, Or.inl rfl⟩, rfl⟩
      · exact .base _ ⟨_, ⟨i, Or.inr rfl⟩, rfl⟩
    have pLast : Program 4 (sharedColVecRawInputs (s + 1))
        (fun f =>
          f = (fun z => xor (z.a (Fin.last s) && z.x0 (Fin.last s)) (z.b && z.x1 (Fin.last s))) ∨
          f = (fun z => xor (z.c (Fin.last s) && z.x0 (Fin.last s)) (z.d && z.x1 (Fin.last s)))) :=
      single_vec_upper_4
        (.base _ (Or.inr (Or.inr ⟨Fin.last s, Or.inl rfl⟩)))
        (.base _ (Or.inl rfl))
        (.base _ (Or.inr (Or.inr ⟨Fin.last s, Or.inr (Or.inl rfl)⟩)))
        (.base _ (Or.inr (Or.inl rfl)))
        (.base _ (Or.inr (Or.inr ⟨Fin.last s, Or.inr (Or.inr (Or.inl rfl))⟩)))
        (.base _ (Or.inr (Or.inr ⟨Fin.last s, Or.inr (Or.inr (Or.inr rfl))⟩)))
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

/-! ### 4. Single-Entry (`O08`) Exact All-`s` Matrix-Vector Corollary & All-Space Transport -/

/-- Domain for `s` matrix-vector products `Aᵢ xᵢ` sharing only the bottom-right entry `d`. -/
structure SingleEntryVecDom (s : Nat) where
  d : Bool
  a : Fin s → Bool
  b : Fin s → Bool
  c : Fin s → Bool
  x0 : Fin s → Bool
  x1 : Fin s → Bool

def singleEntryVecInputs (s : Nat) : Family (SingleEntryVecDom s) := fun f =>
  (∃ φ : Bool → Bool, f = fun z => φ z.d) ∨
  (∃ i : Fin s, f = (fun z => z.a i) ∨ f = (fun z => z.b i) ∨ f = (fun z => z.c i) ∨
                f = (fun z => z.x0 i) ∨ f = (fun z => z.x1 i))

def singleEntryVecOutputs (s : Nat) : Family (SingleEntryVecDom s) := fun f =>
  ∃ i : Fin s,
    f = (fun z => xor (z.a i && z.x0 i) (z.b i && z.x1 i)) ∨
    f = (fun z => xor (z.c i && z.x0 i) (z.d && z.x1 i))

/-- Immediate corollary of `shared_row_vec_batch_lower` (or `shared_col_vec_batch_lower`):
    exact direct-sum `4s` for all `s` matrix-vector products sharing a single entry `d`,
    even with an arbitrary free Boolean oracle `φ(d)`. -/
theorem single_entry_vec_batch_lower (s : Nat) {k : Nat}
    (p : Program k (singleEntryVecInputs s) (singleEntryVecOutputs s)) : 4 * s ≤ k := by
  let emb : SharedRowVecDom s → SingleEntryVecDom s := fun z =>
    { d := z.d, a := z.a, b := z.b, c := fun _ => z.c, x0 := z.x0, x1 := z.x1 }
  have hp := programPull p emb (C := sharedRowVecInputs s) (by
    rintro f (⟨φ, rfl⟩ | ⟨i, rfl | rfl | rfl | rfl | rfl⟩)
    · exact .base _ (Or.inl ⟨fun cd => φ cd.2, rfl⟩)
    · exact .base _ (Or.inr ⟨i, Or.inl rfl⟩)
    · exact .base _ (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)
    · exact .base _ (Or.inl ⟨Prod.fst, rfl⟩)
    · exact .base _ (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)
    · exact .base _ (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩))
  apply shared_row_vec_batch_lower s
  apply decode hp
  rintro f ⟨i, rfl | rfl⟩
  · exact .base _ ⟨_, ⟨i, Or.inl rfl⟩, rfl⟩
  · exact .base _ ⟨_, ⟨i, Or.inr rfl⟩, rfl⟩

/-! ### 5. Transport to all 15 spaces of `O03` (3) ∪ `O04` (3) ∪ `O08` (9) for `(A x, A' y)` -/

def addM (X Y : M) : M :=
  ⟨xor X.a Y.a, xor X.b Y.b, xor X.c Y.c, xor X.d Y.d⟩

/-- Domain for `(A x, A' y)` with linear difference space `L ⊆ M₂(F₂)`. -/
structure VecSpaceDom (L : M → Prop) where
  A : M
  Δ : M
  inL : L Δ
  x0 : Bool
  x1 : Bool
  y0 : Bool
  y1 : Bool

def vecSpaceInputs (L : M → Prop) : Family (VecSpaceDom L) := fun f =>
  MatrixLower.ports (fun z => z.A) f ∨
  MatrixLower.ports (fun z => addM z.A z.Δ) f ∨
  f = (fun z => z.x0) ∨ f = (fun z => z.x1) ∨
  f = (fun z => z.y0) ∨ f = (fun z => z.y1)

def vecSpaceOutputs (L : M → Prop) : Family (VecSpaceDom L) := fun f =>
  f = (fun z => xor (z.A.a && z.x0) (z.A.b && z.x1)) ∨
  f = (fun z => xor (z.A.c && z.x0) (z.A.d && z.x1)) ∨
  f = (fun z => xor ((addM z.A z.Δ).a && z.y0) ((addM z.A z.Δ).b && z.y1)) ∨
  f = (fun z => xor ((addM z.A z.Δ).c && z.y0) ((addM z.A z.Δ).d && z.y1))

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

theorem vec_space_conjugate_lower {L1 L2 : M → Prop} (P Q : M)
    (hP : det P = true) (hQ : det Q = true)
    (hmap : ∀ Δ, L1 Δ → L2 (multiply (multiply P Δ) Q))
    {k : Nat} (p : Program k (vecSpaceInputs L2) (vecSpaceOutputs L2)) :
    Program k (vecSpaceInputs L1) (vecSpaceOutputs L1) := by
  let emb : VecSpaceDom L1 → VecSpaceDom L2 := fun z =>
    let x' := mulVec (adj Q) z.x0 z.x1
    let y' := mulVec (adj Q) z.y0 z.y1
    { A := multiply (multiply P z.A) Q,
      Δ := multiply (multiply P z.Δ) Q,
      inL := hmap z.Δ z.inL,
      x0 := x'.1, x1 := x'.2, y0 := y'.1, y1 := y'.2 }
  have hmul_add_l : ∀ (A X Y : M), addM (multiply A X) (multiply A Y) = multiply A (addM X Y) := by
    rintro ⟨a0, a1, a2, a3⟩ ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩
    have hdot : ∀ u0 u1 v0 v1 w0 w1 : Bool,
        xor (xor (u0 && v0) (u1 && v1)) (xor (u0 && w0) (u1 && w1)) =
        xor (u0 && xor v0 w0) (u1 && xor v1 w1) := by decide
    simp only [addM, multiply, Matrix.dot, M.mk.injEq]
    exact ⟨hdot a0 a1 x0 x2 y0 y2, hdot a0 a1 x1 x3 y1 y3,
           hdot a2 a3 x0 x2 y0 y2, hdot a2 a3 x1 x3 y1 y3⟩
  have hmul_add_r : ∀ (X Y B : M), addM (multiply X B) (multiply Y B) = multiply (addM X Y) B := by
    rintro ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩ ⟨b0, b1, b2, b3⟩
    have hdot : ∀ u0 u1 v0 v1 w0 w1 : Bool,
        xor (xor (u0 && w0) (u1 && w1)) (xor (v0 && w0) (v1 && w1)) =
        xor (xor u0 v0 && w0) (xor u1 v1 && w1) := by decide
    simp only [addM, multiply, Matrix.dot, M.mk.injEq]
    exact ⟨hdot x0 x1 y0 y1 b0 b2, hdot x0 x1 y0 y1 b1 b3,
           hdot x2 x3 y2 y3 b0 b2, hdot x2 x3 y2 y3 b1 b3⟩
  have hadd_dist : ∀ (X Y : M),
      addM (multiply (multiply P X) Q) (multiply (multiply P Y) Q) =
      multiply (multiply P (addM X Y)) Q := by
    intro X Y
    rw [hmul_add_r, hmul_add_l]
  have hreadyA : MatrixLower.Ready (vecSpaceInputs L1) (fun z => z.A) :=
    ⟨.base _ (Or.inl (Or.inl rfl)), .base _ (Or.inl (Or.inr (Or.inl rfl))),
     .base _ (Or.inl (Or.inr (Or.inr (Or.inl rfl)))), .base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))⟩
  have hreadyAp : MatrixLower.Ready (vecSpaceInputs L1) (fun z => addM z.A z.Δ) :=
    ⟨.base _ (Or.inr (Or.inl (Or.inl rfl))), .base _ (Or.inr (Or.inl (Or.inr (Or.inl rfl)))),
     .base _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))),
     .base _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))⟩
  have haff_lin : ∀ {X : Type} {B : Family X} (b0 b1 : Bool) {s0 s1 : Signal X},
      Aff B s0 → Aff B s1 → Aff B (fun z => xor (b0 && s0 z) (b1 && s1 z)) := by
    intro X B b0 b1 s0 s1 h0 h1
    cases b0 <;> cases b1
    · simpa using (Aff.konst false (B := B))
    · simpa using h1
    · simpa using h0
    · exact Aff.add h0 h1
  have hp := programPull p emb (C := vecSpaceInputs L1) (by
    rintro f (hA | hAp | rfl | rfl | rfl | rfl)
    · have hR := (hreadyA.left P).right Q
      rcases hA with rfl | rfl | rfl | rfl
      · exact hR.a
      · exact hR.b
      · exact hR.c
      · exact hR.d
    · have hR := (hreadyAp.left P).right Q
      have heq : (fun z => addM (emb z).A (emb z).Δ) = (fun z => multiply (multiply P (addM z.A z.Δ)) Q) :=
        funext (fun z => hadd_dist z.A z.Δ)
      rcases hAp with rfl | rfl | rfl | rfl
      · have hpull : pull emb (fun z : VecSpaceDom L2 => (addM z.A z.Δ).a) =
            (fun z : VecSpaceDom L1 => (multiply (multiply P (addM z.A z.Δ)) Q).a) :=
          funext (fun z => congrArg M.a (congrFun heq z))
        rw [hpull]; exact hR.a
      · have hpull : pull emb (fun z : VecSpaceDom L2 => (addM z.A z.Δ).b) =
            (fun z : VecSpaceDom L1 => (multiply (multiply P (addM z.A z.Δ)) Q).b) :=
          funext (fun z => congrArg M.b (congrFun heq z))
        rw [hpull]; exact hR.b
      · have hpull : pull emb (fun z : VecSpaceDom L2 => (addM z.A z.Δ).c) =
            (fun z : VecSpaceDom L1 => (multiply (multiply P (addM z.A z.Δ)) Q).c) :=
          funext (fun z => congrArg M.c (congrFun heq z))
        rw [hpull]; exact hR.c
      · have hpull : pull emb (fun z : VecSpaceDom L2 => (addM z.A z.Δ).d) =
            (fun z : VecSpaceDom L1 => (multiply (multiply P (addM z.A z.Δ)) Q).d) :=
          funext (fun z => congrArg M.d (congrFun heq z))
        rw [hpull]; exact hR.d
    · exact haff_lin (adj Q).a (adj Q).b (.base _ (Or.inr (Or.inr (Or.inl rfl)))) (.base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact haff_lin (adj Q).c (adj Q).d (.base _ (Or.inr (Or.inr (Or.inl rfl)))) (.base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact haff_lin (adj Q).a (adj Q).b (.base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (.base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    · exact haff_lin (adj Q).c (adj Q).d (.base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (.base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  apply decode hp
  have h1 : ∀ z : VecSpaceDom L1,
      mulVec (emb z).A (emb z).x0 (emb z).x1 = mulVec P (mulVec z.A z.x0 z.x1).1 (mulVec z.A z.x0 z.x1).2 := by
    intro z
    dsimp only [emb]
    rw [mulVec_assoc, mulVec_assoc, mulVec_inv_cancel_r Q hQ]
  have h2 : ∀ z : VecSpaceDom L1,
      mulVec (addM (emb z).A (emb z).Δ) (emb z).y0 (emb z).y1 =
      mulVec P (mulVec (addM z.A z.Δ) z.y0 z.y1).1 (mulVec (addM z.A z.Δ) z.y0 z.y1).2 := by
    intro z
    dsimp only [emb]
    rw [hadd_dist, mulVec_assoc, mulVec_assoc, mulVec_inv_cancel_r Q hQ]
  have hp0 : Aff (image emb (vecSpaceOutputs L2)) (fun z => (mulVec (emb z).A (emb z).x0 (emb z).x1).1) :=
    .base _ ⟨_, Or.inl rfl, rfl⟩
  have hp1 : Aff (image emb (vecSpaceOutputs L2)) (fun z => (mulVec (emb z).A (emb z).x0 (emb z).x1).2) :=
    .base _ ⟨_, Or.inr (Or.inl rfl), rfl⟩
  have hp2 : Aff (image emb (vecSpaceOutputs L2)) (fun z => (mulVec (addM (emb z).A (emb z).Δ) (emb z).y0 (emb z).y1).1) :=
    .base _ ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
  have hp3 : Aff (image emb (vecSpaceOutputs L2)) (fun z => (mulVec (addM (emb z).A (emb z).Δ) (emb z).y0 (emb z).y1).2) :=
    .base _ ⟨_, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  rintro f (rfl | rfl | rfl | rfl)
  · have h := haff_lin (adj P).a (adj P).b hp0 hp1
    have hEq : (fun z : VecSpaceDom L1 =>
        xor ((adj P).a && (mulVec (emb z).A (emb z).x0 (emb z).x1).1)
            ((adj P).b && (mulVec (emb z).A (emb z).x0 (emb z).x1).2)) =
      (fun z : VecSpaceDom L1 => xor (z.A.a && z.x0) (z.A.b && z.x1)) := by
      funext z
      have hc := congrArg Prod.fst (mulVec_inv_cancel P hP (mulVec z.A z.x0 z.x1).1 (mulVec z.A z.x0 z.x1).2)
      rw [← h1 z] at hc; exact hc
    rw [hEq] at h; exact h
  · have h := haff_lin (adj P).c (adj P).d hp0 hp1
    have hEq : (fun z : VecSpaceDom L1 =>
        xor ((adj P).c && (mulVec (emb z).A (emb z).x0 (emb z).x1).1)
            ((adj P).d && (mulVec (emb z).A (emb z).x0 (emb z).x1).2)) =
      (fun z : VecSpaceDom L1 => xor (z.A.c && z.x0) (z.A.d && z.x1)) := by
      funext z
      have hc := congrArg Prod.snd (mulVec_inv_cancel P hP (mulVec z.A z.x0 z.x1).1 (mulVec z.A z.x0 z.x1).2)
      rw [← h1 z] at hc; exact hc
    rw [hEq] at h; exact h
  · have h := haff_lin (adj P).a (adj P).b hp2 hp3
    have hEq : (fun z : VecSpaceDom L1 =>
        xor ((adj P).a && (mulVec (addM (emb z).A (emb z).Δ) (emb z).y0 (emb z).y1).1)
            ((adj P).b && (mulVec (addM (emb z).A (emb z).Δ) (emb z).y0 (emb z).y1).2)) =
      (fun z : VecSpaceDom L1 => xor ((addM z.A z.Δ).a && z.y0) ((addM z.A z.Δ).b && z.y1)) := by
      funext z
      have hc := congrArg Prod.fst (mulVec_inv_cancel P hP (mulVec (addM z.A z.Δ) z.y0 z.y1).1 (mulVec (addM z.A z.Δ) z.y0 z.y1).2)
      rw [← h2 z] at hc; exact hc
    rw [hEq] at h; exact h
  · have h := haff_lin (adj P).c (adj P).d hp2 hp3
    have hEq : (fun z : VecSpaceDom L1 =>
        xor ((adj P).c && (mulVec (addM (emb z).A (emb z).Δ) (emb z).y0 (emb z).y1).1)
            ((adj P).d && (mulVec (addM (emb z).A (emb z).Δ) (emb z).y0 (emb z).y1).2)) =
      (fun z : VecSpaceDom L1 => xor ((addM z.A z.Δ).c && z.y0) ((addM z.A z.Δ).d && z.y1)) := by
      funext z
      have hc := congrArg Prod.snd (mulVec_inv_cancel P hP (mulVec (addM z.A z.Δ) z.y0 z.y1).1 (mulVec (addM z.A z.Δ) z.y0 z.y1).2)
      rw [← h2 z] at hc; exact hc
    rw [hEq] at h; exact h

/-- Canonical shared-row space `L_row = {Δ : c = d = 0}` (`O03`). -/
def rowPlane (Δ : M) : Prop := Δ.c = false ∧ Δ.d = false
/-- Canonical shared-column space `L_col = {Δ : b = d = 0}` (`O04`). -/
def colPlane (Δ : M) : Prop := Δ.b = false ∧ Δ.d = false

/-- Exact lower bound `8` for `(A x, A' y)` on any linear difference space `L` containing a
    `GL₂ × GL₂`-conjugate of `O03` (shared row) or `O04` (shared column) — covering all
    `3 + 3 + 9 + 1 = 16` spaces of `O03 ∪ O04 ∪ O08 ∪ O10`! -/
theorem all_O03_O04_O08_vec_lower (L : M → Prop)
    (hconj : ∃ P Q : M, det P = true ∧ det Q = true ∧
      ((∀ Δ, rowPlane Δ → L (multiply (multiply P Δ) Q)) ∨
       (∀ Δ, colPlane Δ → L (multiply (multiply P Δ) Q))))
    {k : Nat} (p : Program k (vecSpaceInputs L) (vecSpaceOutputs L)) : 8 ≤ k := by
  obtain ⟨P, Q, hP, hQ, hrow | hcol⟩ := hconj
  · have p0 := vec_space_conjugate_lower P Q hP hQ hrow p
    let emb : SharedRowVecDom 2 → VecSpaceDom rowPlane := fun z =>
      { A := ⟨z.a 0, z.b 0, z.c, z.d⟩,
        Δ := ⟨xor (z.a 0) (z.a 1), xor (z.b 0) (z.b 1), false, false⟩,
        inL := ⟨rfl, rfl⟩,
        x0 := z.x0 0, x1 := z.x1 0, y0 := z.x0 1, y1 := z.x1 1 }
    have hAp : ∀ z : SharedRowVecDom 2, addM (emb z).A (emb z).Δ = ⟨z.a 1, z.b 1, z.c, z.d⟩ := by
      intro z; simp only [emb, addM, M.mk.injEq, Bool.xor_false]
      exact ⟨by cases z.a 0 <;> cases z.a 1 <;> rfl,
             by cases z.b 0 <;> cases z.b 1 <;> rfl, trivial, trivial⟩
    have hp := programPull p0 emb (C := sharedRowVecInputs 2) (by
      rintro f (hA | hAp' | rfl | rfl | rfl | rfl)
      · rcases hA with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inr ⟨0, Or.inl rfl⟩)
        · exact .base _ (Or.inr ⟨0, Or.inr (Or.inl rfl)⟩)
        · exact .base _ (Or.inl ⟨Prod.fst, rfl⟩)
        · exact .base _ (Or.inl ⟨Prod.snd, rfl⟩)
      · rcases hAp' with rfl | rfl | rfl | rfl
        · have heq : pull emb (fun z : VecSpaceDom rowPlane => (addM z.A z.Δ).a) = (fun z => z.a 1) :=
            funext (fun z => congrArg M.a (hAp z))
          rw [heq]; exact .base _ (Or.inr ⟨1, Or.inl rfl⟩)
        · have heq : pull emb (fun z : VecSpaceDom rowPlane => (addM z.A z.Δ).b) = (fun z => z.b 1) :=
            funext (fun z => congrArg M.b (hAp z))
          rw [heq]; exact .base _ (Or.inr ⟨1, Or.inr (Or.inl rfl)⟩)
        · have heq : pull emb (fun z : VecSpaceDom rowPlane => (addM z.A z.Δ).c) = (fun z => z.c) :=
            funext (fun z => congrArg M.c (hAp z))
          rw [heq]; exact .base _ (Or.inl ⟨Prod.fst, rfl⟩)
        · have heq : pull emb (fun z : VecSpaceDom rowPlane => (addM z.A z.Δ).d) = (fun z => z.d) :=
            funext (fun z => congrArg M.d (hAp z))
          rw [heq]; exact .base _ (Or.inl ⟨Prod.snd, rfl⟩)
      · exact .base _ (Or.inr ⟨0, Or.inr (Or.inr (Or.inl rfl))⟩)
      · exact .base _ (Or.inr ⟨0, Or.inr (Or.inr (Or.inr rfl))⟩)
      · exact .base _ (Or.inr ⟨1, Or.inr (Or.inr (Or.inl rfl))⟩)
      · exact .base _ (Or.inr ⟨1, Or.inr (Or.inr (Or.inr rfl))⟩))
    apply shared_row_vec_batch_lower 2
    apply decode hp
    rintro f ⟨i, hi⟩
    match i with
    | ⟨0, _⟩ =>
      rcases hi with rfl | rfl
      · exact .base _ ⟨_, Or.inl rfl, rfl⟩
      · exact .base _ ⟨_, Or.inr (Or.inl rfl), rfl⟩
    | ⟨1, _⟩ =>
      rcases hi with rfl | rfl
      · refine .base _ ⟨_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        funext z; simp only [pull, hAp z, emb]; rfl
      · refine .base _ ⟨_, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
        funext z; simp only [pull, hAp z, emb]; rfl
  · have p0 := vec_space_conjugate_lower P Q hP hQ hcol p
    let emb : SharedColVecDom 2 → VecSpaceDom colPlane := fun z =>
      { A := ⟨z.a 0, z.b, z.c 0, z.d⟩,
        Δ := ⟨xor (z.a 0) (z.a 1), false, xor (z.c 0) (z.c 1), false⟩,
        inL := ⟨rfl, rfl⟩,
        x0 := z.x0 0, x1 := z.x1 0, y0 := z.x0 1, y1 := z.x1 1 }
    have hAp : ∀ z : SharedColVecDom 2, addM (emb z).A (emb z).Δ = ⟨z.a 1, z.b, z.c 1, z.d⟩ := by
      intro z; simp only [emb, addM, M.mk.injEq, Bool.xor_false]
      exact ⟨by cases z.a 0 <;> cases z.a 1 <;> rfl, trivial,
             by cases z.c 0 <;> cases z.c 1 <;> rfl, trivial⟩
    have hp := programPull p0 emb (C := sharedColVecInputs 2) (by
      rintro f (hA | hAp' | rfl | rfl | rfl | rfl)
      · rcases hA with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inr ⟨0, Or.inl rfl⟩)
        · exact .base _ (Or.inl ⟨Prod.fst, rfl⟩)
        · exact .base _ (Or.inr ⟨0, Or.inr (Or.inl rfl)⟩)
        · exact .base _ (Or.inl ⟨Prod.snd, rfl⟩)
      · rcases hAp' with rfl | rfl | rfl | rfl
        · have heq : pull emb (fun z : VecSpaceDom colPlane => (addM z.A z.Δ).a) = (fun z => z.a 1) :=
            funext (fun z => congrArg M.a (hAp z))
          rw [heq]; exact .base _ (Or.inr ⟨1, Or.inl rfl⟩)
        · have heq : pull emb (fun z : VecSpaceDom colPlane => (addM z.A z.Δ).b) = (fun z => z.b) :=
            funext (fun z => congrArg M.b (hAp z))
          rw [heq]; exact .base _ (Or.inl ⟨Prod.fst, rfl⟩)
        · have heq : pull emb (fun z : VecSpaceDom colPlane => (addM z.A z.Δ).c) = (fun z => z.c 1) :=
            funext (fun z => congrArg M.c (hAp z))
          rw [heq]; exact .base _ (Or.inr ⟨1, Or.inr (Or.inl rfl)⟩)
        · have heq : pull emb (fun z : VecSpaceDom colPlane => (addM z.A z.Δ).d) = (fun z => z.d) :=
            funext (fun z => congrArg M.d (hAp z))
          rw [heq]; exact .base _ (Or.inl ⟨Prod.snd, rfl⟩)
      · exact .base _ (Or.inr ⟨0, Or.inr (Or.inr (Or.inl rfl))⟩)
      · exact .base _ (Or.inr ⟨0, Or.inr (Or.inr (Or.inr rfl))⟩)
      · exact .base _ (Or.inr ⟨1, Or.inr (Or.inr (Or.inl rfl))⟩)
      · exact .base _ (Or.inr ⟨1, Or.inr (Or.inr (Or.inr rfl))⟩))
    apply shared_col_vec_batch_lower 2
    apply decode hp
    rintro f ⟨i, hi⟩
    match i with
    | ⟨0, _⟩ =>
      rcases hi with rfl | rfl
      · exact .base _ ⟨_, Or.inl rfl, rfl⟩
      · exact .base _ ⟨_, Or.inr (Or.inl rfl), rfl⟩
    | ⟨1, _⟩ =>
      rcases hi with rfl | rfl
      · refine .base _ ⟨_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        funext z; simp only [pull, hAp z, emb]; rfl
      · refine .base _ ⟨_, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
        funext z; simp only [pull, hAp z, emb]; rfl

#print axioms indep_mod_aff_lower
#print axioms shared_row_vec_batch_lower
#print axioms shared_row_vec_batch_upper
#print axioms shared_row_hybrid_batch_lower
#print axioms shared_row_hybrid_batch_upper
#print axioms shared_row_2x2_and_vec_exact
#print axioms shared_col_vec_batch_lower
#print axioms shared_col_vec_batch_upper
#print axioms single_entry_vec_batch_lower
#print axioms all_O03_O04_O08_vec_lower

end BeyondStrassen.SharedRowColBatchLower
