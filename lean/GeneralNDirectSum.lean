import SharedRowColBatchLower
import MultiElim
import PrivateVariables

/-! Pure-kernel, zero-search Lean 4 formalization of the **General `n × n` Exact Direct-Sum
    Theorem** (`MC(A₁ x₁, …, Aₛ xₛ) = n² s` for ALL `n ≥ 1, s ≥ 0`) across shared-row,
    shared-column, and single-shared-entry partial sharing — even when an arbitrary Boolean
    oracle of the shared row, shared column, or shared entry is given for free.

    Key ingredients (100% pure algebra, zero `sorry`, zero `native_decide`, standard axioms only):
    1. **Redundant-Gate Quotient Lemma (`drop_affine_relations`)**:
       If a `k`-gate unrestricted Boolean circuit over base family `B` admits `r` linearly
       independent affine relations `⊕_{j ∈ S_t} g_j ∈ Aff B` among its gate wires, then
       `r ≤ k` and all its wires can be computed in `k - r` AND gates over `B`.
    2. **Shared-Bit Multiplicative Peeling Lemma (`peel_mul_bit`)**:
       If a `k`-gate circuit over `B ∪ {x}` on `U × Bool` computes an arbitrary family `rest(U)`
       together with `{f_t(u) && x : t = 1..r}` where `{f_1, …, f_r}` are linearly independent
       modulo constants on `U`, then `r ≤ k` and `rest(U)` can be computed in `k - r` AND gates
       over `B` (for ANY base family `B`, including arbitrary Boolean oracles on `U`).
    3. **Family-Level Private-Variable Elimination (`eliminate_section_family`)**:
       Lifts `PrivateVariables.eliminate_section` directly to `Restriction.Program` with an
       arbitrary target family `T`, returning a section `v : U → Bits m` saving `m` AND gates.
    4. **General `n × n` Shared-Row Exact Direct-Sum & Hybrid Block Peel (`n ≥ 1, s ≥ 0`)**:
       - `peel_shared_row_n_block`: peels `n²` gates per block preserving arbitrary `rest(U)`.
       - `general_shared_row_vec_batch_exact`: `MC = n² s` even with arbitrary `oracle(sharedRow)`.
    5. **General `n × n` Shared-Column Exact Direct-Sum & Hybrid Block Peel (`n ≥ 1, s ≥ 0`)**:
       - `peel_shared_col_n_block`: peels `n(n - 1)` gates via guarded private-variable
         elimination + `n` gates via `peel_mul_bit` = `n²` gates per block preserving `rest(U)`.
       - `general_shared_col_vec_batch_exact`: `MC = n² s` even with arbitrary `oracle(sharedCol)`.
    6. **General `n × n` Single-Entry Exact Direct-Sum (`n ≥ 1, s ≥ 0`)**:
       - `general_single_entry_vec_batch_exact`: `MC = n² s` even with arbitrary `oracle(entry)`. -/
namespace BeyondStrassen.GeneralNDirectSum

open BeyondStrassen.Restriction
open BeyondStrassen.SharedRowColBatchLower

/-! ### 1. Redundant-Gate Quotient Lemma (`drop_affine_relations`) -/

/-- Family consisting of base family `B` together with a list `gs` of gate wires (newest first). -/
def Wires {X : Type} (B : Family X) : List (Signal X) → Family X
  | [] => B
  | g :: gs => addWire (Wires B gs) g

/-- `ValidGates B gs` means `gs` (listed newest first) is a valid sequence of AND gates over `B`. -/
inductive ValidGates {X : Type} (B : Family X) : List (Signal X) → Prop where
  | nil : ValidGates B []
  | cons {gs : List (Signal X)} {u v : Signal X}
      (hgs : ValidGates B gs)
      (hu : Aff (Wires B gs) u) (hv : Aff (Wires B gs) v) :
      ValidGates B (mul u v :: gs)

private theorem aff_mono {X : Type} {B C : Family X} (hBC : ∀ f, B f → C f)
    {f : Signal X} (hf : Aff B f) : Aff C f :=
  affPull (i := id) (fun g hg => .base g (hBC g hg)) hf

private theorem aff_trans {X : Type} {B C : Family X} (hBC : ∀ f, B f → Aff C f)
    {f : Signal X} (hf : Aff B f) : Aff C f :=
  affPull (i := id) hBC hf

private theorem wires_mem_base {X : Type} {B : Family X} :
    ∀ (gs : List (Signal X)) {f : Signal X}, B f → Wires B gs f
  | [], _, hf => hf
  | _ :: gs, _, hf => Or.inl (wires_mem_base gs hf)

private theorem wires_append_equiv {X : Type} (B : Family X) (w : Signal X) :
    ∀ (gs : List (Signal X)) (f : Signal X),
      Wires (addWire B w) gs f ↔ Wires B (gs ++ [w]) f
  | [], _ => Iff.rfl
  | g :: gs, f => by
    simp only [List.cons_append, Wires, addWire]
    constructor
    · rintro (h | rfl)
      · exact Or.inl ((wires_append_equiv B w gs f).mp h)
      · exact Or.inr rfl
    · rintro (h | rfl)
      · exact Or.inl ((wires_append_equiv B w gs f).mpr h)
      · exact Or.inr rfl

private theorem validGates_prepend {X : Type} {B : Family X} {u v : Signal X}
    (hu : Aff B u) (hv : Aff B v) :
    ∀ {gs : List (Signal X)}, ValidGates (addWire B (mul u v)) gs →
      ValidGates B (gs ++ [mul u v])
  | [], .nil => .cons .nil hu hv
  | _ :: gs, .cons hgs ha hb => by
    simp only [List.cons_append]
    refine .cons (validGates_prepend hu hv hgs) ?_ ?_
    · exact aff_mono (fun f hf => (wires_append_equiv B (mul u v) gs f).mp hf) ha
    · exact aff_mono (fun f hf => (wires_append_equiv B (mul u v) gs f).mp hf) hb

theorem program_to_validGates {X : Type} {k : Nat} {B T : Family X}
    (p : Restriction.Program k B T) :
    ∃ gs : List (Signal X), gs.length = k ∧ ValidGates B gs ∧
      ∀ f, T f → Aff (Wires B gs) f := by
  induction p with
  | done dec => exact ⟨[], rfl, .nil, dec⟩
  | @gate k B T u v hu hv rest ih =>
    obtain ⟨gs, hlen, hvg, hdec⟩ := ih
    refine ⟨gs ++ [mul u v], by simp [hlen], validGates_prepend hu hv hvg, fun f hf => ?_⟩
    exact aff_mono (fun g hg => (wires_append_equiv B (mul u v) gs g).mp hg) (hdec f hf)

theorem program_append_gate {X : Type} {k : Nat} {B C : Family X} {u v : Signal X}
    (p : Restriction.Program k B C) (hu : Aff C u) (hv : Aff C v) :
    Restriction.Program (k + 1) B (addWire C (mul u v)) := by
  induction p with
  | done dec =>
    have hu' := aff_trans dec hu
    have hv' := aff_trans dec hv
    refine .gate hu' hv' (.done ?_)
    rintro f (hf | rfl)
    · exact weaken (dec f hf)
    · exact .base _ (Or.inr rfl)
  | gate ha hb _ ih => exact .gate ha hb (ih hu hv)

theorem program_comp {X : Type} {k1 k2 : Nat} {B C D : Family X}
    (p1 : Restriction.Program k1 B C) (p2 : Restriction.Program k2 C D) :
    Restriction.Program (k1 + k2) B D := by
  induction p1 generalizing k2 D with
  | @done B0 _ dec =>
    have h := Restriction.programPull p2 id (C := B0) (fun f hf => dec f hf)
    simpa using Restriction.decode h (fun f hf => .base f ⟨f, hf, rfl⟩)
  | gate ha hb _ ih =>
    rw [Nat.succ_add]
    exact .gate ha hb (ih p2)

theorem validGates_pull {X Y : Type} {B : Family X} {C : Family Y} (i : Y → X)
    (hBC : ∀ f, B f → Aff C (Restriction.pull i f)) :
    ∀ {gs : List (Signal X)}, ValidGates B gs →
      ValidGates C (gs.map (Restriction.pull i)) ∧
      (∀ f, Wires B gs f → Aff (Wires C (gs.map (Restriction.pull i))) (Restriction.pull i f))
  | [], .nil => ⟨.nil, hBC⟩
  | _ :: gs, @ValidGates.cons _ _ _ u v hgs hu hv => by
    obtain ⟨hvg', hmap⟩ := validGates_pull i hBC hgs
    have hu' : Aff (Wires C (gs.map (Restriction.pull i))) (Restriction.pull i u) :=
      affPull hmap hu
    have hv' : Aff (Wires C (gs.map (Restriction.pull i))) (Restriction.pull i v) :=
      affPull hmap hv
    have hmul : Restriction.pull i (mul u v) = mul (Restriction.pull i u) (Restriction.pull i v) := rfl
    refine ⟨by rw [List.map_cons, hmul]; exact .cons hvg' hu' hv', ?_⟩
    rintro f (hf | rfl)
    · rw [List.map_cons]
      exact weaken (hmap f hf)
    · rw [List.map_cons]
      exact .base _ (Or.inr rfl)

private theorem plus_assoc {X : Type} (a b c : Signal X) :
    plus (plus a b) c = plus a (plus b c) := by
  funext x; simp only [plus]; cases a x <;> cases b x <;> cases c x <;> rfl

private theorem plus_self {X : Type} (a : Signal X) : plus a a = fun _ => false := by
  funext x; simp only [plus]; cases a x <;> rfl

private theorem plus_false_right {X : Type} (a : Signal X) : plus a (fun _ => false) = a := by
  funext x; simp only [plus]; cases a x <;> rfl

theorem aff_wires_decomp {X : Type} {B : Family X} :
    ∀ (gs : List (Signal X)) {f : Signal X}, Aff (Wires B gs) f →
      ∃ (b : Signal X) (m : List Bool), Aff B b ∧ m.length = gs.length ∧
        f = plus b (xorSub gs m)
  | [], f, hf => ⟨f, [], hf, rfl, (plus_false_right f).symm⟩
  | g :: gs, f, hf => by
    obtain ⟨c, b1, hb1, hfeq⟩ := lastCoefficient hf
    obtain ⟨b, m, hb, hmlen, hb1eq⟩ := aff_wires_decomp gs hb1
    refine ⟨b, c :: m, hb, by simp [hmlen], ?_⟩
    rw [hfeq, hb1eq]
    funext x
    cases c <;> simp only [xorSub, plus, scale, Bool.false_and, Bool.true_and]
    · cases b x <;> cases xorSub gs m x <;> rfl
    · cases b x <;> cases g x <;> cases xorSub gs m x <;> rfl

private theorem aff_xorSub_wires {X : Type} {B : Family X} :
    ∀ (gs : List (Signal X)) (m : List Bool), Aff (Wires B gs) (xorSub gs m)
  | [], _ => .konst false
  | _ :: _, [] => .konst false
  | g :: gs, true :: ms =>
    .add (.base g (Or.inr rfl)) (weaken (aff_xorSub_wires gs ms))
  | _ :: gs, false :: ms => weaken (aff_xorSub_wires gs ms)

/-- Bitwise XOR of two Boolean masks of equal length. -/
def xorMask : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => xor a b :: xorMask as bs

private theorem xorMask_length :
    ∀ (m1 m2 : List Bool), m1.length = m2.length → (xorMask m1 m2).length = m1.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => congrArg Nat.succ (xorMask_length as bs (by simpa using h))

private theorem xorMask_comm : ∀ (m1 m2 : List Bool), xorMask m1 m2 = xorMask m2 m1
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [xorMask, xorMask_comm as bs]
    cases a <;> cases b <;> rfl

private theorem xorMask_assoc :
    ∀ (m1 m2 m3 : List Bool), xorMask (xorMask m1 m2) m3 = xorMask m1 (xorMask m2 m3)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | a :: as, b :: bs, c :: cs => by
    simp only [xorMask, xorMask_assoc as bs cs]
    cases a <;> cases b <;> cases c <;> rfl

private theorem xorMask_false_left :
    ∀ (k : Nat) (m : List Bool), m.length = k → xorMask (List.replicate k false) m = m
  | 0, [], _ => rfl
  | k + 1, b :: bs, h => by
    simp only [List.replicate_succ, xorMask, Bool.false_xor]
    exact congrArg (b :: ·) (xorMask_false_left k bs (by simpa using h))

private theorem xorMask_false_right (k : Nat) (m : List Bool) (h : m.length = k) :
    xorMask m (List.replicate k false) = m := by
  rw [xorMask_comm, xorMask_false_left k m h]

private theorem xorMask_self :
    ∀ (m : List Bool), xorMask m m = List.replicate m.length false
  | [] => rfl
  | b :: bs => by
    simp only [xorMask, List.length_cons, List.replicate_succ, Bool.xor_self]
    exact congrArg (false :: ·) (xorMask_self bs)

private theorem xorSub_xorMask {X : Type} :
    ∀ (gs : List (Signal X)) (m1 m2 : List Bool),
      m1.length = gs.length → m2.length = gs.length →
      plus (xorSub gs m1) (xorSub gs m2) = xorSub gs (xorMask m1 m2)
  | [], [], [], _, _ => by funext x; rfl
  | g :: gs, b1 :: bs1, b2 :: bs2, h1, h2 => by
    have ih := xorSub_xorMask gs bs1 bs2 (by simpa using h1) (by simpa using h2)
    cases b1 <;> cases b2 <;> funext x
    · exact congrFun ih x
    · have hx := congrFun ih x; simp only [plus] at hx
      change xor (xorSub gs bs1 x) (xor (g x) (xorSub gs bs2 x)) =
             xor (g x) (xorSub gs (xorMask bs1 bs2) x)
      rw [← hx]; cases g x <;> cases xorSub gs bs1 x <;> cases xorSub gs bs2 x <;> rfl
    · have hx := congrFun ih x; simp only [plus] at hx
      change xor (xor (g x) (xorSub gs bs1 x)) (xorSub gs bs2 x) =
             xor (g x) (xorSub gs (xorMask bs1 bs2) x)
      rw [← hx]; cases g x <;> cases xorSub gs bs1 x <;> cases xorSub gs bs2 x <;> rfl
    · have hx := congrFun ih x; simp only [plus] at hx
      change xor (xor (g x) (xorSub gs bs1 x)) (xor (g x) (xorSub gs bs2 x)) =
             xorSub gs (xorMask bs1 bs2) x
      rw [← hx]; cases g x <;> cases xorSub gs bs1 x <;> cases xorSub gs bs2 x <;> rfl

/-- Linear combination of a list of `k`-bit masks selected by `c`. -/
def xorMasks (k : Nat) : List (List Bool) → List Bool → List Bool
  | [], _ => List.replicate k false
  | _, [] => List.replicate k false
  | m :: ms, true :: cs => xorMask m (xorMasks k ms cs)
  | _ :: ms, false :: cs => xorMasks k ms cs

private theorem xorMasks_length (k : Nat) :
    ∀ (M : List (List Bool)) (c : List Bool),
      (∀ m ∈ M, m.length = k) → (xorMasks k M c).length = k
  | [], _, _ => List.length_replicate
  | _ :: _, [], _ => List.length_replicate
  | m :: ms, false :: cs, hM =>
    xorMasks_length k ms cs (fun x hx => hM x (List.mem_cons_of_mem _ hx))
  | m :: ms, true :: cs, hM => by
    have hm : m.length = k := hM m (.head _)
    have htl := xorMasks_length k ms cs (fun x hx => hM x (List.mem_cons_of_mem _ hx))
    rw [xorMasks, xorMask_length m _ (by omega), hm]

/-- `LinIndepMasks k M` means every mask in `M` has length `k` and no nonempty subset XORs to `0`. -/
def LinIndepMasks (k : Nat) (M : List (List Bool)) : Prop :=
  (∀ m ∈ M, m.length = k) ∧
  ∀ c : List Bool, c.length = M.length → anyTrue c = true → anyTrue (xorMasks k M c) = true

private theorem xorMasks_cons_false (k : Nat) :
    ∀ (M : List (List Bool)) (c : List Bool),
      (∀ m ∈ M, m.length = k) →
      xorMasks (k + 1) (M.map (false :: ·)) c = false :: xorMasks k M c
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | m :: ms, false :: cs, hM =>
    xorMasks_cons_false k ms cs (fun x hx => hM x (List.mem_cons_of_mem _ hx))
  | m :: ms, true :: cs, hM => by
    simp only [List.map_cons, xorMasks]
    rw [xorMasks_cons_false k ms cs (fun x hx => hM x (List.mem_cons_of_mem _ hx))]
    rfl

private theorem all_head_false_map_tail :
    ∀ (M : List (List Bool)),
      (∀ m ∈ M, ∃ t, m = false :: t) →
      (M.map List.tail).map (false :: ·) = M
  | [], _ => rfl
  | m :: ms, h => by
    obtain ⟨t, rfl⟩ := h m (.head _)
    simp only [List.map_cons, List.tail_cons]
    exact congrArg ((false :: t) :: ·)
      (all_head_false_map_tail ms (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- Eliminate the leading bit from all masks in `M` using a pivot tail `t0` (whose head was `true`). -/
private def elimHead (t0 : List Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | (true :: t) :: ms => xorMask t t0 :: elimHead t0 ms
  | (false :: t) :: ms => t :: elimHead t0 ms
  | [] :: ms => [] :: elimHead t0 ms

private theorem elimHead_length (t0 : List Bool) :
    ∀ (M : List (List Bool)), (elimHead t0 M).length = M.length
  | [] => rfl
  | [] :: ms => congrArg Nat.succ (elimHead_length t0 ms)
  | (true :: _) :: ms => congrArg Nat.succ (elimHead_length t0 ms)
  | (false :: _) :: ms => congrArg Nat.succ (elimHead_length t0 ms)

private theorem elimHead_mask_length (k : Nat) (t0 : List Bool) (ht0 : t0.length = k) :
    ∀ (M : List (List Bool)), (∀ m ∈ M, m.length = k + 1) →
      ∀ m' ∈ elimHead t0 M, m'.length = k
  | [], _, _, hm => by cases hm
  | [] :: _, hM, _, _ => by have := hM [] (.head _); simp at this
  | (false :: t) :: ms, hM, m', hm => by
    rcases List.mem_cons.mp hm with hm' | htl
    · rw [hm']; have := hM (false :: t) (.head _); simpa using this
    · exact elimHead_mask_length k t0 ht0 ms (fun x hx => hM x (List.mem_cons_of_mem _ hx)) m' htl
  | (true :: t) :: ms, hM, m', hm => by
    rcases List.mem_cons.mp hm with hm' | htl
    · rw [hm']
      have ht : t.length = k := by have := hM (true :: t) (.head _); simpa using this
      rw [xorMask_length t t0 (by omega), ht]
    · exact elimHead_mask_length k t0 ht0 ms (fun x hx => hM x (List.mem_cons_of_mem _ hx)) m' htl

/-- Parity of the head bits picked by `c` in `M`. -/
private def headParity : List (List Bool) → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | (b :: _) :: ms, true :: cs => xor b (headParity ms cs)
  | [] :: ms, true :: cs => headParity ms cs
  | _ :: ms, false :: cs => headParity ms cs

private theorem xorMasks_elimHead (k : Nat) (t0 : List Bool) (ht0 : t0.length = k) :
    ∀ (M : List (List Bool)) (c : List Bool),
      (∀ m ∈ M, m.length = k + 1) → c.length = M.length →
      let p := headParity M c
      xorMasks (k + 1) M c =
        p :: (if p then xorMask t0 (xorMasks k (elimHead t0 M) c) else xorMasks k (elimHead t0 M) c)
  | [], [], _, _ => by
    simp [headParity, xorMasks, elimHead, List.replicate_succ]
  | [] :: _, _ :: _, hM, _ => by have := hM [] (.head _); simp at this
  | (false :: t) :: ms, false :: cs, hM, hc => by
    have ih := xorMasks_elimHead k t0 ht0 ms cs
      (fun x hx => hM x (List.mem_cons_of_mem _ hx)) (by simpa using hc)
    simpa [headParity, xorMasks, elimHead] using ih
  | (true :: t) :: ms, false :: cs, hM, hc => by
    have ih := xorMasks_elimHead k t0 ht0 ms cs
      (fun x hx => hM x (List.mem_cons_of_mem _ hx)) (by simpa using hc)
    simpa [headParity, xorMasks, elimHead] using ih
  | (false :: t) :: ms, true :: cs, hM, hc => by
    have ih := xorMasks_elimHead k t0 ht0 ms cs
      (fun x hx => hM x (List.mem_cons_of_mem _ hx)) (by simpa using hc)
    simp only [headParity, Bool.false_xor, xorMasks, elimHead]
    rw [ih]
    cases hp : headParity ms cs <;> simp only [xorMask, Bool.false_xor, ↓reduceIte]
    · rfl
    · rw [← xorMask_assoc, xorMask_comm t t0, xorMask_assoc]
  | (true :: t) :: ms, true :: cs, hM, hc => by
    have ih := xorMasks_elimHead k t0 ht0 ms cs
      (fun x hx => hM x (List.mem_cons_of_mem _ hx)) (by simpa using hc)
    have ht : t.length = k := by have := hM (true :: t) (.head _); simpa using this
    simp only [headParity, Bool.true_xor, xorMasks, elimHead]
    rw [ih]
    cases hp : headParity ms cs <;> simp only [xorMask, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · congr 1
      rw [xorMask_comm t t0, ← xorMask_assoc, ← xorMask_assoc, xorMask_self, ht0,
          xorMask_false_left k t ht]
    · congr 1
      exact (xorMask_assoc t t0 _).symm

private theorem exists_pivot_split :
    ∀ (M : List (List Bool)),
      (∃ m ∈ M, ∃ t, m = true :: t) →
      ∃ (pref suff : List (List Bool)) (t0 : List Bool),
        M = pref ++ (true :: t0) :: suff
  | [], ⟨_, hm, _⟩ => by cases hm
  | m :: ms, ⟨m', hm', t, hmt⟩ => by
    rcases List.mem_cons.mp hm' with rfl | htl
    · exact ⟨[], ms, t, by simp [hmt]⟩
    · obtain ⟨pref, suff, t0, heq⟩ := exists_pivot_split ms ⟨m', htl, t, hmt⟩
      exact ⟨m :: pref, suff, t0, by simp [heq]⟩

private theorem xorMasks_append (k : Nat) :
    ∀ (A B : List (List Bool)) (cA cB : List Bool),
      (∀ m ∈ A, m.length = k) → (∀ m ∈ B, m.length = k) →
      cA.length = A.length → cB.length = B.length →
      xorMasks k (A ++ B) (cA ++ cB) = xorMask (xorMasks k A cA) (xorMasks k B cB)
  | [], B, [], cB, _, hB, _, _ => by
    simp only [List.nil_append, xorMasks]
    rw [xorMask_false_left k _ (xorMasks_length k B cB hB)]
  | m :: A, B, false :: cA, cB, hA, hB, hcA, hcB => by
    simp only [List.cons_append, xorMasks]
    exact xorMasks_append k A B cA cB
      (fun x hx => hA x (List.mem_cons_of_mem _ hx)) hB (by simpa using hcA) hcB
  | m :: A, B, true :: cA, cB, hA, hB, hcA, hcB => by
    simp only [List.cons_append, xorMasks]
    rw [xorMasks_append k A B cA cB
      (fun x hx => hA x (List.mem_cons_of_mem _ hx)) hB (by simpa using hcA) hcB,
      xorMask_assoc]

private theorem anyTrue_append :
    ∀ (a b : List Bool), anyTrue (a ++ b) = (anyTrue a || anyTrue b)
  | [], b => by simp [anyTrue]
  | x :: xs, b => by simp [anyTrue, anyTrue_append xs b, Bool.or_assoc]

private theorem anyTrue_replicate_false : ∀ (k : Nat), anyTrue (List.replicate k false) = false
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, anyTrue, anyTrue_replicate_false k]

private theorem elimHead_aff {X : Type} {B : Family X} {g : Signal X} {gs : List (Signal X)}
    (t0 : List Bool) (ht0_len : t0.length = gs.length)
    (ht0_aff : Aff B (xorSub (g :: gs) (true :: t0))) :
    ∀ (M : List (List Bool)),
      (∀ m ∈ M, m.length = gs.length + 1) →
      (∀ m ∈ M, Aff B (xorSub (g :: gs) m)) →
      ∀ m' ∈ elimHead t0 M, Aff B (xorSub gs m')
  | [], _, _, _, hm => by cases hm
  | [] :: _, hlen, _, _, _ => by have := hlen [] (.head _); simp at this
  | (false :: t) :: ms, hlen, haff, m', hm => by
    rcases List.mem_cons.mp hm with hm' | htl
    · rw [hm']; exact haff (false :: t) (.head _)
    · exact elimHead_aff t0 ht0_len ht0_aff ms
        (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
        (fun x hx => haff x (List.mem_cons_of_mem _ hx)) m' htl
  | (true :: t) :: ms, hlen, haff, m', hm => by
    rcases List.mem_cons.mp hm with hm' | htl
    · rw [hm']
      have ht_len : t.length = gs.length := by have := hlen (true :: t) (.head _); simpa using this
      have ht_aff := haff (true :: t) (.head _)
      have hsum : plus (xorSub (g :: gs) (true :: t)) (xorSub (g :: gs) (true :: t0)) =
          xorSub gs (xorMask t t0) := by
        rw [xorSub_xorMask (g :: gs) (true :: t) (true :: t0)
          (by simp [ht_len]) (by simp [ht0_len])]
        simp [xorMask, xorSub]
      rw [← hsum]
      exact .add ht_aff ht0_aff
    · exact elimHead_aff t0 ht0_len ht0_aff ms
        (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
        (fun x hx => haff x (List.mem_cons_of_mem _ hx)) m' htl

/-- **Redundant-Gate Quotient Lemma (`drop_affine_relations`):**
    If a `k`-gate valid sequence `gs` over `B` satisfies `r` linearly independent affine
    relations `⊕_{j ∈ S_t} g_j ∈ Aff B`, then `r ≤ k` and every wire of `gs` can be computed
    in `k - r` AND gates over `B`. -/
theorem drop_affine_relations {X : Type} {B : Family X} :
    ∀ {gs : List (Signal X)}, ValidGates B gs →
      ∀ (M : List (List Bool)),
        LinIndepMasks gs.length M →
        (∀ m ∈ M, Aff B (xorSub gs m)) →
        M.length ≤ gs.length ∧ Restriction.Program (gs.length - M.length) B (Wires B gs)
  | [], .nil, M, hLI, _ => by
    cases M with
    | nil => exact ⟨Nat.le_refl 0, .done (fun f hf => .base f hf)⟩
    | cons m ms =>
      have h := hLI.2 (true :: List.replicate ms.length false)
        (by simp [List.length_replicate]) (by simp [anyTrue])
      have hm0 : m.length = 0 := hLI.1 m (.head _)
      cases m with
      | nil => simp [xorMasks, xorMask, anyTrue] at h
      | cons _ _ => simp at hm0
  | _ :: gs, @ValidGates.cons _ _ _ u v hgs hu hv, M, hLI, haff => by
    let g := mul u v
    by_cases hpiv : ∃ m ∈ M, ∃ t, m = true :: t
    · -- Case B: some relation uses the last gate `g` -> drop `g` and eliminate its bit from `M`
      obtain ⟨pref, suff, t0, hMeq⟩ := exists_pivot_split M hpiv
      have ht0_mem : true :: t0 ∈ M := by rw [hMeq]; simp
      have ht0_len : t0.length = gs.length := by
        have := hLI.1 (true :: t0) ht0_mem; simpa using this
      have ht0_aff : Aff B (xorSub (g :: gs) (true :: t0)) := haff (true :: t0) ht0_mem
      have hg_aff : Aff (Wires B gs) g := by
        have h1 : Aff (Wires B gs) (plus g (xorSub gs t0)) :=
          aff_mono (fun f hf => wires_mem_base gs hf) ht0_aff
        have h2 : Aff (Wires B gs) (xorSub gs t0) := aff_xorSub_wires gs t0
        have heq : g = plus (plus g (xorSub gs t0)) (xorSub gs t0) := by
          rw [plus_assoc, plus_self, plus_false_right]
        rw [heq]; exact .add h1 h2
      let M_rest := elimHead t0 (pref ++ suff)
      have hps_len : ∀ m ∈ pref ++ suff, m.length = gs.length + 1 := fun m hm => by
        apply hLI.1 m; rw [hMeq]
        rcases List.mem_append.mp hm with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      have hps_aff : ∀ m ∈ pref ++ suff, Aff B (xorSub (g :: gs) m) := fun m hm => by
        apply haff m; rw [hMeq]
        rcases List.mem_append.mp hm with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      have hMR_len : M_rest.length = pref.length + suff.length := by
        simp [M_rest, elimHead_length]
      have hM_len : M.length = pref.length + suff.length + 1 := by
        rw [hMeq]; simp; omega
      have hMR_LI : LinIndepMasks gs.length M_rest := by
        refine ⟨elimHead_mask_length gs.length t0 ht0_len (pref ++ suff) hps_len, ?_⟩
        intro c hc_len hc_any
        let c1 := c.take pref.length
        let c2 := c.drop pref.length
        have hc12 : c = c1 ++ c2 := (List.take_append_drop pref.length c).symm
        have hc1_len : c1.length = pref.length := by simp only [c1, List.length_take]; omega
        have hc2_len : c2.length = suff.length := by simp only [c2, List.length_drop]; omega
        let p := headParity (pref ++ suff) c
        let cFull := c1 ++ (p :: c2)
        have hcFull_len : cFull.length = M.length := by
          simp only [cFull, List.length_append, List.length_cons, hc1_len, hc2_len]; omega
        have hcFull_any : anyTrue cFull = true := by
          have h12 : (anyTrue c1 || anyTrue c2) = true := by
            rw [← anyTrue_append, ← hc12]; exact hc_any
          simp only [cFull, anyTrue_append, anyTrue]
          cases p <;> cases h1 : anyTrue c1 <;> cases h2 : anyTrue c2 <;> simp_all
        have hfull_nz := hLI.2 cFull hcFull_len hcFull_any
        simp only [List.length_cons] at hfull_nz
        have hpref_len : ∀ m ∈ pref, m.length = gs.length + 1 :=
          fun m hm => hps_len m (List.mem_append_left _ hm)
        have hsuff_len : ∀ m ∈ suff, m.length = gs.length + 1 :=
          fun m hm => hps_len m (List.mem_append_right _ hm)
        have h1 : xorMasks (gs.length + 1) M cFull =
            xorMask (xorMasks (gs.length + 1) (pref ++ suff) c)
              (if p then true :: t0 else List.replicate (gs.length + 1) false) := by
          rw [hMeq, hc12]
          simp only [cFull]
          rw [xorMasks_append (gs.length + 1) pref ((true :: t0) :: suff) c1 (p :: c2)
                hpref_len
                (by intro m hm; rcases List.mem_cons.mp hm with rfl | h2; exact hLI.1 _ ht0_mem; exact hsuff_len m h2)
                hc1_len (by simp [hc2_len])]
          rw [xorMasks_append (gs.length + 1) pref suff c1 c2 hpref_len hsuff_len hc1_len hc2_len]
          cases p
          · simp only [xorMasks, Bool.false_eq_true, ↓reduceIte]
            have hxl : (xorMask (xorMasks (gs.length + 1) pref c1) (xorMasks (gs.length + 1) suff c2)).length =
                gs.length + 1 := by
              rw [xorMask_length _ _ (by rw [xorMasks_length _ _ _ hpref_len, xorMasks_length _ _ _ hsuff_len]),
                  xorMasks_length _ _ _ hpref_len]
            rw [xorMask_false_right (gs.length + 1) _ hxl]
          · simp only [xorMasks, ↓reduceIte]
            rw [xorMask_comm (true :: t0) (xorMasks (gs.length + 1) suff c2), xorMask_assoc]
        have h2 := xorMasks_elimHead gs.length t0 ht0_len (pref ++ suff) c hps_len (by simp; omega)
        rw [h1, h2] at hfull_nz
        have hmr_len' : (xorMasks gs.length M_rest c).length = gs.length :=
          xorMasks_length gs.length M_rest c (elimHead_mask_length gs.length t0 ht0_len (pref ++ suff) hps_len)
        cases hp : headParity (pref ++ suff) c
        · simp only [p, hp, Bool.false_eq_true, ↓reduceIte] at hfull_nz
          rw [xorMask_false_right (gs.length + 1) _ (by simp [hmr_len', M_rest])] at hfull_nz
          simpa [anyTrue, M_rest] using hfull_nz
        · simp only [p, hp, ↓reduceIte] at hfull_nz
          have hcancel : xorMask (true :: xorMask t0 (xorMasks gs.length M_rest c)) (true :: t0) =
              false :: xorMasks gs.length M_rest c := by
            simp only [xorMask, Bool.xor_self]
            congr 1
            rw [xorMask_comm t0 (xorMasks gs.length M_rest c), xorMask_assoc, xorMask_self, ht0_len,
                xorMask_false_right gs.length _ hmr_len']
          change anyTrue (xorMask (true :: xorMask t0 (xorMasks gs.length M_rest c)) (true :: t0)) = true at hfull_nz
          rw [hcancel] at hfull_nz
          simpa [anyTrue] using hfull_nz
      obtain ⟨hle, pr⟩ := drop_affine_relations hgs M_rest hMR_LI
        (elimHead_aff t0 ht0_len ht0_aff (pref ++ suff) hps_len hps_aff)
      have hlen_eq : gs.length - M_rest.length = (g :: gs).length - M.length := by
        simp only [List.length_cons]; omega
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      rw [← hlen_eq]
      apply Restriction.decode pr
      rintro f (hf | rfl)
      · exact .base f hf
      · exact hg_aff
    · -- Case A: every mask in `M` has head `false` -> drop head, recurse on `gs`, re-attach `g`
      have hall_false : ∀ m ∈ M, ∃ t, m = false :: t := fun m hm => by
        have hlen := hLI.1 m hm
        cases m with
        | nil => simp at hlen
        | cons b t =>
          cases b
          · exact ⟨t, rfl⟩
          · exact False.elim (hpiv ⟨true :: t, hm, t, rfl⟩)
      let M' := M.map List.tail
      have hM'_len : M'.length = M.length := List.length_map _
      have hM'_mlen : ∀ m' ∈ M', m'.length = gs.length := fun m' hm' => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm'
        obtain ⟨t, rfl⟩ := hall_false m hm
        have := hLI.1 (false :: t) hm; simpa using this
      have hM'_LI : LinIndepMasks gs.length M' := by
        refine ⟨hM'_mlen, fun c hc_len hc_any => ?_⟩
        have hfull := hLI.2 c (by omega) hc_any
        simp only [List.length_cons] at hfull
        have hmap_eq : M'.map (false :: ·) = M := all_head_false_map_tail M hall_false
        rw [← hmap_eq, xorMasks_cons_false gs.length M' c hM'_mlen] at hfull
        simpa [anyTrue] using hfull
      have hM'_aff : ∀ m' ∈ M', Aff B (xorSub gs m') := fun m' hm' => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm'
        obtain ⟨t, rfl⟩ := hall_false m hm
        simpa [xorSub] using haff (false :: t) hm
      obtain ⟨hle, pr⟩ := drop_affine_relations hgs M' hM'_LI hM'_aff
      have hlen_eq : gs.length - M'.length + 1 = (g :: gs).length - M.length := by
        simp only [List.length_cons]; omega
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      rw [← hlen_eq]
      exact program_append_gate pr hu hv

/-! ### 2. Shared-Bit Multiplicative Peeling Lemma (`peel_mul_bit`) -/

/-- `LinIndepModConst V` means no nonempty XOR subset of `V` is a constant Boolean function. -/
def LinIndepModConst {U : Type} (V : List (Signal U)) : Prop :=
  ∀ c : List Bool, c.length = V.length → anyTrue c = true →
    ∀ constVal : Bool, xorSub V c ≠ fun _ => constVal

/-- Base inputs on `U × Bool`: all lifted signals from `B`, plus the fresh bit `x = Prod.snd`. -/
def extBitInputs {U : Type} (B : Family U) : Family (U × Bool) :=
  fun h => (∃ b, B b ∧ h = fun q => b q.1) ∨ h = fun q => q.2

/-- Targets on `U × Bool`: lifted `rest(U)` plus `{f(u) && x : f ∈ V}`. -/
def extBitTargets {U : Type} (rest : Family U) (V : List (Signal U)) : Family (U × Bool) :=
  fun h => (∃ g, rest g ∧ h = fun q => g q.1) ∨ ∃ f ∈ V, h = fun q => f q.1 && q.2

private theorem aff_extBit_decomp {U : Type} {B : Family U} {h : Signal (U × Bool)}
    (hh : Aff (extBitInputs B) h) :
    ∃ (a : Signal U) (α : Bool), Aff B a ∧ h = fun q => xor (a q.1) (α && q.2) := by
  induction hh with
  | base f hf =>
    rcases hf with ⟨b, hb, rfl⟩ | rfl
    · exact ⟨b, false, .base b hb, funext fun q => by simp⟩
    · exact ⟨fun _ => false, true, .konst false, funext fun q => by simp⟩
  | konst c =>
    exact ⟨fun _ => c, false, .konst c, funext fun q => by simp⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨a1, α1, ha1, heq1⟩ := ih1
    obtain ⟨a2, α2, ha2, heq2⟩ := ih2
    refine ⟨plus a1 a2, xor α1 α2, .add ha1 ha2, funext fun q => ?_⟩
    simp only [plus, heq1, heq2]
    cases a1 q.1 <;> cases a2 q.1 <;> cases α1 <;> cases α2 <;> cases q.2 <;> rfl

private theorem xorSub_pull {X Y : Type} (i : Y → X) :
    ∀ (gs : List (Signal X)) (m : List Bool) (y : Y),
      xorSub (gs.map (Restriction.pull i)) m y = xorSub gs m (i y)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: gs, false :: ms, y => xorSub_pull i gs ms y
  | g :: gs, true :: ms, y => by
    simp only [List.map_cons, xorSub, plus, Restriction.pull, xorSub_pull i gs ms y]

private theorem xorSub_eq_zero_of_all_false' {X : Type} :
    ∀ (L : List (Signal X)) (m : List Bool), m.length = L.length → anyTrue m = false →
      xorSub L m = fun _ => false
  | [], [], _, _ => rfl
  | _ :: fs, false :: bs, hlen, hf =>
    xorSub_eq_zero_of_all_false' fs bs (by simpa using hlen) (by simpa [anyTrue] using hf)
  | _ :: _, true :: _, _, hf => by simp [anyTrue] at hf

private theorem xorSub_list_combine {U : Type} (gs : List (Signal (U × Bool))) :
    ∀ (V : List (Signal U)) (A : List (Signal U)) (Alphas : List Bool) (M : List (List Bool))
      (c : List Bool)
      (hA : A.length = V.length) (hAl : Alphas.length = V.length)
      (hM : M.length = V.length) (_ : c.length = V.length),
      (∀ m ∈ M, m.length = gs.length) →
      (∀ i (hi : i < V.length),
        (fun q : U × Bool => V[i] q.1 && q.2) =
          fun q => xor (xor ((A[i]'(hA ▸ hi)) q.1) ((Alphas[i]'(hAl ▸ hi)) && q.2))
                       (xorSub gs (M[i]'(hM ▸ hi)) q)) →
      ∃ (aC : Signal U) (αC : Bool),
        (fun q : U × Bool => xorSub V c q.1 && q.2) =
          fun q => xor (xor (aC q.1) (αC && q.2)) (xorSub gs (xorMasks gs.length M c) q)
  | [], [], [], [], [], _, _, _, _, _, _ =>
    ⟨fun _ => false, false, funext fun q => by
      have hz : xorSub gs (List.replicate gs.length false) q = false := by
        have := xorSub_eq_zero_of_all_false' gs (List.replicate gs.length false)
          List.length_replicate (anyTrue_replicate_false gs.length)
        exact congrFun this q
      simp [xorSub, xorMasks, hz]⟩
  | f :: fs, a :: as, α :: αs, m :: ms, b :: bs, hA, hAl, hM, hc, hMlen, hEq => by
    obtain ⟨aC, αC, hih⟩ := xorSub_list_combine gs fs as αs ms bs
      (by simpa using hA) (by simpa using hAl) (by simpa using hM) (by simpa using hc)
      (fun x hx => hMlen x (List.mem_cons_of_mem _ hx))
      (fun i hi => by
        have h := hEq (i + 1) (by simp; omega)
        simpa using h)
    cases b
    · exact ⟨aC, αC, by simpa [xorSub, xorMasks] using hih⟩
    · have h0 := hEq 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      refine ⟨plus a aC, xor α αC, funext fun q => ?_⟩
      have h0q := congrFun h0 q
      have hihq := congrFun hih q
      have hxm := congrFun (xorSub_xorMask gs m (xorMasks gs.length ms bs)
        (hMlen m (.head _))
        (xorMasks_length gs.length ms bs (fun x hx => hMlen x (List.mem_cons_of_mem _ hx)))) q
      simp only [xorSub, xorMasks, plus] at h0q hihq hxm ⊢
      rw [← hxm]
      have hdist : (xor (f q.1) (xorSub fs bs q.1) && q.2) =
          xor (f q.1 && q.2) (xorSub fs bs q.1 && q.2) := by
        cases f q.1 <;> cases xorSub fs bs q.1 <;> cases q.2 <;> rfl
      rw [hdist, h0q, hihq]
      generalize a q.1 = x1; generalize aC q.1 = x2
      generalize α = y1; generalize αC = y2; generalize q.2 = z
      generalize xorSub gs m q = g1; generalize xorSub gs (xorMasks gs.length ms bs) q = g2
      cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z <;> cases g1 <;> cases g2 <;> rfl

/-- **Shared-Bit Multiplicative Peeling Lemma (`peel_mul_bit`):**
    If a `k`-gate unrestricted Boolean circuit over `B ∪ {x}` on `U × Bool` computes `rest(U)`
    and `{f(u) && x : f ∈ V}` where `V` is linearly independent modulo constants on `U`,
    then `V.length ≤ k` and `rest(U)` is computable in `k - V.length` AND gates over `B`. -/
theorem peel_mul_bit {U : Type} {k : Nat} {B rest : Family U} {V : List (Signal U)}
    (hLI : LinIndepModConst V)
    (p : Restriction.Program k (extBitInputs B) (extBitTargets rest V)) :
    V.length ≤ k ∧ Restriction.Program (k - V.length) B rest := by
  obtain ⟨gs, hgs_len, hvalid, hdec⟩ := program_to_validGates p
  have hEx : ∀ f ∈ V, ∃ (a : Signal U) (α : Bool) (m : List Bool),
      Aff B a ∧ m.length = gs.length ∧
      (fun q : U × Bool => f q.1 && q.2) =
        fun q => xor (xor (a q.1) (α && q.2)) (xorSub gs m q) := by
    intro f hf
    have haff := hdec (fun q => f q.1 && q.2) (Or.inr ⟨f, hf, rfl⟩)
    obtain ⟨b, m, hb, hmlen, heq⟩ := aff_wires_decomp gs haff
    obtain ⟨a, α, ha, hbeq⟩ := aff_extBit_decomp hb
    refine ⟨a, α, m, ha, hmlen, funext fun q => ?_⟩
    have hq := congrFun heq q
    have hbq := congrFun hbeq q
    simp only [plus] at hq
    rw [hq, hbq]
  have hList : ∀ (L : List (Signal U)),
      (∀ f ∈ L, ∃ (a : Signal U) (α : Bool) (m : List Bool),
        Aff B a ∧ m.length = gs.length ∧
        (fun q : U × Bool => f q.1 && q.2) =
          fun q => xor (xor (a q.1) (α && q.2)) (xorSub gs m q)) →
      ∃ (A : List (Signal U)) (Alphas : List Bool) (M : List (List Bool))
        (hAl : A.length = L.length) (hAll : Alphas.length = L.length) (hMl : M.length = L.length),
        (∀ a ∈ A, Aff B a) ∧ (∀ m ∈ M, m.length = gs.length) ∧
        (∀ i (hi : i < L.length),
          (fun q : U × Bool => L[i] q.1 && q.2) =
            fun q => xor (xor ((A[i]'(hAl ▸ hi)) q.1) ((Alphas[i]'(hAll ▸ hi)) && q.2))
                         (xorSub gs (M[i]'(hMl ▸ hi)) q)) := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨[], [], [], rfl, rfl, rfl, ?_, ?_, ?_⟩
      · intro _ h; cases h
      · intro _ h; cases h
      · intro _ hi; simp at hi
    | cons f fs ih =>
      intro hL
      obtain ⟨a, α, m, ha, hmlen, heq⟩ := hL f (.head _)
      obtain ⟨A, Alphas, M, hAl, hAll, hMl, hAaff, hMlen, hEqs⟩ :=
        ih (fun g hg => hL g (List.mem_cons_of_mem _ hg))
      refine ⟨a :: A, α :: Alphas, m :: M, by simp [hAl], by simp [hAll], by simp [hMl],
        ?_, ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | htl; exact ha; exact hAaff x htl
      · intro x hx; rcases List.mem_cons.mp hx with rfl | htl; exact hmlen; exact hMlen x htl
      · intro i hi
        cases i with
        | zero => simpa using heq
        | succ j => simpa using hEqs j (by simpa using hi)
  obtain ⟨A, Alphas, M, hAl, hAll, hMl, hAaff, hMlen, hEqs⟩ := hList V hEx
  have hMLI : LinIndepMasks gs.length M := by
    refine ⟨hMlen, fun c hc_len hc_any => ?_⟩
    apply Classical.byContradiction
    intro hne
    have hfalse : anyTrue (xorMasks gs.length M c) = false := by
      cases h : anyTrue (xorMasks gs.length M c)
      · rfl
      · exact False.elim (hne h)
    have hzero : xorSub gs (xorMasks gs.length M c) = fun _ => false :=
      xorSub_eq_zero_of_all_false' gs _ (xorMasks_length gs.length M c hMlen) hfalse
    obtain ⟨aC, αC, hcomb⟩ := xorSub_list_combine gs V A Alphas M c hAl hAll hMl (by omega) hMlen hEqs
    have hconst : xorSub V c = fun _ => αC := by
      funext u
      have h0 := congrFun hcomb (u, false)
      have h1 := congrFun hcomb (u, true)
      have hz0 := congrFun hzero (u, false)
      have hz1 := congrFun hzero (u, true)
      simp only [Bool.and_false, Bool.and_true, hz0, hz1, Bool.xor_false] at h0 h1
      rw [← h0] at h1
      simpa using h1
    exact hLI c (by omega) hc_any αC hconst
  let i0 : U → U × Bool := fun u => (u, false)
  have hmapB : ∀ h, extBitInputs B h → Aff B (Restriction.pull i0 h) := by
    rintro h (⟨b, hb, rfl⟩ | rfl)
    · exact .base b hb
    · exact .konst false
  obtain ⟨hvalid0, hwireMap0⟩ := validGates_pull i0 hmapB hvalid
  let gs0 := gs.map (Restriction.pull i0)
  have hgs0_len : gs0.length = gs.length := List.length_map _
  have hMaff0 : ∀ m ∈ M, Aff B (xorSub gs0 m) := by
    intro m hm
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hm
    have hEq := hEqs idx (by omega)
    have hxor_eq : xorSub gs0 (M[idx]) = A[idx]'(by omega) := by
      funext u
      have h0 := congrFun hEq (u, false)
      simp only [Bool.and_false, Bool.xor_false] at h0
      rw [xorSub_pull i0 gs (M[idx]) u]
      have h1 : xor ((A[idx]'(by omega)) u) (xorSub gs (M[idx]) (u, false)) = false := h0.symm
      generalize (A[idx]'(by omega)) u = x at h1 ⊢
      generalize xorSub gs (M[idx]) (u, false) = y at h1 ⊢
      cases x <;> cases y <;> first | rfl | cases h1
    rw [hxor_eq]
    exact hAaff _ (List.getElem_mem _)
  obtain ⟨hle, pr0⟩ := drop_affine_relations hvalid0 M (hgs0_len.symm ▸ hMLI) hMaff0
  rw [hgs0_len, hgs_len, hMl] at hle pr0
  refine ⟨hle, Restriction.decode pr0 ?_⟩
  intro g hg
  have haff := hdec (fun q => g q.1) (Or.inl ⟨g, hg, rfl⟩)
  exact affPull hwireMap0 haff

/-! ### 3. Family-Level Private-Variable Elimination (`eliminate_section_family`) -/

private theorem toPV_aff {X : Type} {B : Family X} {C : (X → Bool) → Prop}
    (hBC : ∀ f, B f → PrivateVariables.Aff C f) {f : Signal X} (hf : Restriction.Aff B f) :
    PrivateVariables.Aff C f := by
  induction hf with
  | base g hg => exact hBC g hg
  | konst c => exact .const c
  | add _ _ ih1 ih2 => exact .add ih1 ih2

private theorem fromPV_aff {X : Type} {B : (X → Bool) → Prop} {C : Family X}
    (hBC : ∀ f, B f → Restriction.Aff C f) {f : X → Bool} (hf : PrivateVariables.Aff B f) :
    Restriction.Aff C f := by
  induction hf with
  | const c => exact .konst c
  | signal hf => exact hBC _ hf
  | add _ _ ih1 ih2 => exact .add ih1 ih2

private theorem pv_aff_to_rest {X : Type} {B : Family X} {f : Signal X}
    (hf : PrivateVariables.Aff B f) : Restriction.Aff B f :=
  fromPV_aff (fun _ h => .base _ h) hf

private theorem rest_aff_to_pv {X : Type} {B : Family X} {f : Signal X}
    (hf : Restriction.Aff B f) : PrivateVariables.Aff B f :=
  toPV_aff (fun _ h => .signal h) hf

private theorem at_zero_family {U : Type} {k : Nat} {B : Family U}
    {T : Family (U × PrivateVariables.Bits 0)}
    (p : Restriction.Program k (PrivateVariables.Mixed 0 B) T) :
    Restriction.Program k B (Restriction.image (PrivateVariables.liftSection (fun _ : U => PrivateVariables.zero 0)) T) := by
  apply Restriction.programPull p (PrivateVariables.liftSection (fun _ : U => PrivateVariables.zero 0))
  rintro f ⟨a, m, ha, rfl⟩
  have e : Restriction.pull (PrivateVariables.liftSection (fun _ : U => PrivateVariables.zero 0))
      (PrivateVariables.mix 0 a m) = a := by
    funext u; simp [Restriction.pull, PrivateVariables.liftSection, PrivateVariables.mix, PrivateVariables.dot]
  rw [e]
  exact pv_aff_to_rest ha

private theorem public_gate_family {U : Type} (m : Nat) {B : Family U}
    {a e : U → Bool} {k : Nat} {T : Family (U × PrivateVariables.Bits m)}
    (tail : Restriction.Program k
      (addWire (PrivateVariables.Mixed m B)
        (mul (PrivateVariables.mix m a (PrivateVariables.zero m))
             (PrivateVariables.mix m e (PrivateVariables.zero m)))) T) :
    Restriction.Program k (PrivateVariables.Mixed m (addWire B (mul a e))) T := by
  have q := Restriction.programPull tail id
    (C := PrivateVariables.Mixed m (addWire B (mul a e))) (by
      rintro j (hj | rfl)
      · rcases hj with ⟨t, ms, ht, rfl⟩
        exact .base _ ⟨t, ms, ht.weaken (fun _ z => Or.inl z), rfl⟩
      · refine .base _ ⟨mul a e, PrivateVariables.zero m, .signal (Or.inr rfl), ?_⟩
        funext z
        simp [Restriction.pull, mul, PrivateVariables.mix, PrivateVariables.dot_zero])
  exact Restriction.decode q (fun f hf => .base f ⟨f, hf, rfl⟩)

private theorem cut_section_family {U : Type} {m : Nat} {mask : PrivateVariables.Bits (m + 1)}
    (piv : PrivateVariables.Pivot m mask)
    {B : Family U} {a b : U → Bool} {c : U → PrivateVariables.Bits (m + 1)}
    (ha : PrivateVariables.Aff B a) (surj : ∀ t, ∃ u, c u = t)
    {k : Nat} {w : Signal (U × PrivateVariables.Bits (m + 1))}
    {T : Family (U × PrivateVariables.Bits (m + 1))}
    (kill : ∀ d, PrivateVariables.mix (m + 1) a mask d = false → w d = false)
    (tail : Restriction.Program k (addWire (PrivateVariables.Mixed (m + 1) B) w) T)
    (mem : T (fun q => PrivateVariables.target (m + 1) b c q.1 q.2)) :
    ∃ b' c', (∀ t, ∃ u, c' u = t) ∧
      Restriction.image (PrivateVariables.chart piv a) T
        (fun z => PrivateVariables.target m b' c' z.1 z.2) ∧
      Restriction.Program k (PrivateVariables.Mixed m B)
        (Restriction.image (PrivateVariables.chart piv a) T) := by
  refine ⟨fun u => xor (b u) ((piv.coeffs (c u)).1 && a u), _,
    PrivateVariables.chart_surjective piv c surj, ?_, ?_⟩
  · exact ⟨_, mem, (funext (PrivateVariables.chart_target piv a b c)).symm⟩
  · apply Restriction.programPull tail (PrivateVariables.chart piv a)
    rintro j (hj | hw)
    · exact pv_aff_to_rest (PrivateVariables.chart_mix piv ha j hj)
    · rw [hw]
      have he : Restriction.pull (PrivateVariables.chart piv a) w = fun _ => false :=
        funext (fun z => kill _ (PrivateVariables.chart_kill piv a z))
      rw [he]
      exact .konst false

/-- **Family-Level Private-Variable Elimination (`eliminate_section_family`):**
    Eliminates `m` private variables from an arbitrary `Restriction.Program` with target
    family `T`, saving `m` AND gates and preserving every target in `T` along a section
    `v : U → Bits m`. -/
theorem eliminate_section_family {U : Type} (k m : Nat) (B : Family U)
    (b : U → Bool) (c : U → PrivateVariables.Bits m) (surj : ∀ t, ∃ u, c u = t)
    (T : Family (U × PrivateVariables.Bits m))
    (mem : T (fun q => PrivateVariables.target m b c q.1 q.2))
    (p : Restriction.Program k (PrivateVariables.Mixed m B) T) :
    ∃ (r : Nat) (v : U → PrivateVariables.Bits m),
      k = m + r ∧
      Restriction.Program r B (Restriction.image (PrivateVariables.liftSection v) T) := by
  induction k generalizing m B b c T with
  | zero =>
    cases m with
    | zero => exact ⟨0, _, rfl, at_zero_family p⟩
    | succ m =>
      cases p with
      | done hd =>
        exact False.elim (PrivateVariables.target_not_affine b c surj (rest_aff_to_pv (hd _ mem)))
  | succ k ih =>
    cases m with
    | zero => exact ⟨_, _, by omega, at_zero_family p⟩
    | succ m =>
      cases p with
      | @gate _ _ _ f g hf hg tail =>
        obtain ⟨a, ma, ha, ef⟩ := (rest_aff_to_pv hf).split _
        obtain ⟨e, ms, he, eg⟩ := (rest_aff_to_pv hg).split _
        subst f; subst g
        rcases PrivateVariables.find_pivot m ma with hma | hp
        · rcases PrivateVariables.find_pivot m ms with hms | hp
          · rw [hma, hms] at tail
            have pp := public_gate_family _ tail
            obtain ⟨r, v, hr, pr⟩ := ih _ _ b c surj T mem pp
            exact ⟨r + 1, v, by omega, .gate (pv_aff_to_rest ha) (pv_aff_to_rest he) pr⟩
          · obtain ⟨piv⟩ := hp
            obtain ⟨b', c', sc, mem', pp⟩ := cut_section_family piv he surj
              (fun d hd => by change (_ && PrivateVariables.mix _ e ms d) = false; rw [hd]; simp)
              tail mem
            obtain ⟨r, v, hr, pr⟩ := ih _ _ b' c' sc _ mem' pp
            refine ⟨r, fun u => (PrivateVariables.chart piv e (PrivateVariables.liftSection v u)).2,
              by omega, Restriction.decode pr ?_⟩
            rintro _ ⟨f, hf, rfl⟩
            refine .base _ ⟨Restriction.pull (PrivateVariables.chart piv e) f, ⟨f, hf, rfl⟩, rfl⟩
        · obtain ⟨piv⟩ := hp
          obtain ⟨b', c', sc, mem', pp⟩ := cut_section_family piv ha surj
            (fun d hd => by change (PrivateVariables.mix _ a ma d && _) = false; rw [hd]; simp)
            tail mem
          obtain ⟨r, v, hr, pr⟩ := ih _ _ b' c' sc _ mem' pp
          refine ⟨r, fun u => (PrivateVariables.chart piv a (PrivateVariables.liftSection v u)).2,
            by omega, Restriction.decode pr ?_⟩
          rintro _ ⟨f, hf, rfl⟩
          refine .base _ ⟨Restriction.pull (PrivateVariables.chart piv a) f, ⟨f, hf, rfl⟩, rfl⟩

/-! ### 4. `Fin n` Vector Helpers & `PrivateVariables.Bits n` Bridge -/

abbrev VecN (n : Nat) := Fin n → Bool
abbrev MatN (n : Nat) := Fin n → Fin n → Bool

def dotN (n : Nat) (a b : VecN n) : Bool :=
  (List.finRange n).foldr (fun j acc => xor (a j && b j) acc) false

def matVecN (n : Nat) (A : MatN n) (x : VecN n) (i : Fin n) : Bool :=
  dotN n (A i) x

/-- Dot product over a list of indices. -/
def dotList {n : Nat} : List (Fin n) → VecN n → VecN n → Bool
  | [], _, _ => false
  | j :: js, a, b => xor (a j && b j) (dotList js a b)

private theorem dotList_eq_foldr {n : Nat} :
    ∀ (L : List (Fin n)) (a b : VecN n),
      dotList L a b = L.foldr (fun j acc => xor (a j && b j) acc) false
  | [], _, _ => rfl
  | _ :: js, a, b => congrArg (xor _) (dotList_eq_foldr js a b)

private theorem dotList_finRange {n : Nat} (a b : VecN n) :
    dotList (List.finRange n) a b = dotN n a b :=
  dotList_eq_foldr (List.finRange n) a b

/-- Pack entries of `v` at indices `L` into `PrivateVariables.Bits L.length`. -/
def packBits {n : Nat} : (L : List (Fin n)) → VecN n → PrivateVariables.Bits L.length
  | [], _ => ()
  | j :: js, v => (v j, packBits js v)

/-- Update `v` at indices `L` using values from `PrivateVariables.Bits L.length`. -/
def writeBits {n : Nat} : (L : List (Fin n)) → PrivateVariables.Bits L.length → VecN n → VecN n
  | [], _, v => v
  | j :: js, (b, bs), v => fun k => if k = j then b else writeBits js bs v k

private theorem writeBits_not_mem {n : Nat} :
    ∀ (L : List (Fin n)) (bs : PrivateVariables.Bits L.length) (v : VecN n) {k : Fin n},
      k ∉ L → writeBits L bs v k = v k
  | [], _, _, _, _ => rfl
  | j :: js, (b, bs), v, k, hk => by
    have hne : k ≠ j := fun h => hk (h ▸ .head _)
    have htl : k ∉ js := fun h => hk (List.mem_cons_of_mem _ h)
    simp [writeBits, hne, writeBits_not_mem js bs v htl]

private theorem packBits_ext {n : Nat} :
    ∀ (L : List (Fin n)) (u w : VecN n), (∀ k ∈ L, u k = w k) → packBits L u = packBits L w
  | [], _, _, _ => rfl
  | x :: xs, u, w, h => by
    simp only [packBits, h x (.head _), packBits_ext xs u w (fun k hk => h k (List.mem_cons_of_mem _ hk))]

private theorem packBits_writeBits {n : Nat} :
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
    rw [packBits_ext js _ (writeBits js bs v) hfun, packBits_writeBits js hnd_js bs v]

private theorem pv_dot_packBits {n : Nat} :
    ∀ (L : List (Fin n)) (a b : VecN n),
      PrivateVariables.dot L.length (packBits L a) (packBits L b) = dotList L a b
  | [], _, _ => rfl
  | j :: js, a, b => by
    change xor (a j && b j) (PrivateVariables.dot js.length (packBits js a) (packBits js b)) =
      xor (a j && b j) (dotList js a b)
    rw [pv_dot_packBits js a b]

private theorem packBits_surj {n : Nat} (L : List (Fin n)) (hnd : L.Nodup) :
    ∀ t : PrivateVariables.Bits L.length, ∃ v : VecN n, packBits L v = t :=
  fun t => ⟨writeBits L t (fun _ => false), packBits_writeBits L hnd t (fun _ => false)⟩

private theorem dotList_split {n : Nat} (c0 : Fin n) :
    ∀ (L : List (Fin n)) (_ : L.Nodup) (_ : c0 ∈ L) (a b : VecN n),
      dotList L a b = xor (a c0 && b c0) (dotList (L.filter (· != c0)) a b)
  | [], _, hc0, _, _ => by cases hc0
  | j :: js, hnd, hc0, a, b => by
    obtain ⟨hj_notin, hnd_js⟩ := List.nodup_cons.mp hnd
    by_cases hjeq : j = c0
    · subst hjeq
      have hfilt : js.filter (· != j) = js :=
        List.filter_eq_self.mpr (fun x hx => bne_iff_ne.mpr (fun h => hj_notin (h ▸ hx)))
      simp [dotList, hfilt]
    · have hc0_js : c0 ∈ js := by
        rcases List.mem_cons.mp hc0 with rfl | htl
        · exact False.elim (hjeq rfl)
        · exact htl
      have hne_b : (j != c0) = true := bne_iff_ne.mpr hjeq
      simp only [dotList, List.filter_cons, hne_b, ↓reduceIte]
      rw [dotList_split c0 js hnd_js hc0_js a b]
      generalize (a j && b j) = x1
      generalize (a c0 && b c0) = x2
      generalize dotList (js.filter (· != c0)) a b = x3
      cases x1 <;> cases x2 <;> cases x3 <;> rfl

private theorem dotList_zero_of_all_false {n : Nat} :
    ∀ (L : List (Fin n)) (a b : VecN n),
      (∀ j ∈ L, b j = false) → dotList L a b = false
  | [], _, _, _ => rfl
  | j :: js, a, b, h => by
    simp [dotList, h j (.head _),
      dotList_zero_of_all_false js a b (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem filter_ne_nodup {n : Nat} (i0 : Fin n) :
    ((List.finRange n).filter (· != i0)).Nodup :=
  (List.nodup_finRange n).filter _

private theorem filter_ne_length {n : Nat} (i0 : Fin n) :
    ((List.finRange n).filter (· != i0)).length + 1 = n := by
  have haux : ∀ (L : List (Fin n)), L.Nodup → i0 ∈ L →
      (L.filter (· != i0)).length + 1 = L.length := by
    intro L
    induction L with
    | nil => intro _ hm; cases hm
    | cons x xs ih =>
      intro hnd hm
      obtain ⟨hx_notin, hnd_xs⟩ := List.nodup_cons.mp hnd
      by_cases hxeq : x = i0
      · subst hxeq
        have hfilt : xs.filter (· != x) = xs :=
          List.filter_eq_self.mpr (fun y hy => bne_iff_ne.mpr (fun h => hx_notin (h ▸ hy)))
        simp [hfilt]
      · have hm' : i0 ∈ xs := by
          rcases List.mem_cons.mp hm with rfl | htl
          · exact False.elim (hxeq rfl)
          · exact htl
        have hne : (x != i0) = true := bne_iff_ne.mpr hxeq
        simp only [List.filter_cons, hne, ↓reduceIte, List.length_cons]
        have := ih hnd_xs hm'; omega
  have h := haux (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i0)
  simpa [List.length_finRange] using h

private def eMask {n : Nat} (k : Fin n) : (M : List (Fin n)) → PrivateVariables.Bits M.length
  | [] => ()
  | x :: xs => (x == k, eMask k xs)

private theorem writeBits_coord_aff {U : Type} {B : Family U} {n : Nat} :
    ∀ (L : List (Fin n)) (_ : L.Nodup) (k : Fin n) (v : VecN n),
      k ∈ L →
      Restriction.Aff (PrivateVariables.Mixed L.length B)
        (fun q : U × PrivateVariables.Bits L.length => writeBits L q.2 v k) := by
  intro L hnd k v hk
  have hzero : ∀ (T : List (Fin n)), k ∉ T →
      ∀ bsT, PrivateVariables.dot T.length (eMask k T) bsT = false := by
    intro T
    induction T with
    | nil => intro _ _; rfl
    | cons y ys ihy =>
      intro hk_not ⟨by1, bs1⟩
      have hne : (y == k) = false := beq_false_of_ne (fun h => hk_not (h ▸ .head _))
      change xor ((y == k) && by1) (PrivateVariables.dot ys.length (eMask k ys) bs1) = false
      rw [hne, ihy (fun h => hk_not (List.mem_cons_of_mem _ h)) bs1]
      rfl
  have hdot : ∀ (M : List (Fin n)) (_ : M.Nodup) (_ : k ∈ M) (bs : PrivateVariables.Bits M.length),
      PrivateVariables.dot M.length (eMask k M) bs = writeBits M bs v k := by
    intro M
    induction M with
    | nil => intro _ hm; cases hm
    | cons x xs ih =>
      intro hndM hmM ⟨b, bs⟩
      obtain ⟨hx_notin, hnd_xs⟩ := List.nodup_cons.mp hndM
      by_cases hkx : k = x
      · subst hkx
        change xor ((k == k) && b) (PrivateVariables.dot xs.length (eMask k xs) bs) =
          (if k = k then b else writeBits xs bs v k)
        rw [hzero xs hx_notin bs]; simp
      · have hne : (x == k) = false := beq_false_of_ne (fun h => hkx h.symm)
        have hkm : k ∈ xs := by
          rcases List.mem_cons.mp hmM with rfl | htl
          · exact False.elim (hkx rfl)
          · exact htl
        change xor ((x == k) && b) (PrivateVariables.dot xs.length (eMask k xs) bs) =
          (if k = x then b else writeBits xs bs v k)
        rw [hne]; simp [hkx, ih hnd_xs hkm bs]
  refine .base _ ⟨fun _ => false, eMask k L, .const false, funext fun ⟨u, bs⟩ => ?_⟩
  simp only [PrivateVariables.mix, Bool.false_xor]
  exact (hdot L hnd hk bs).symm

/-- Build an explicit `n * n`-gate upper bound computing `A x` for `A : MatN n`, `x : VecN n`. -/
private theorem matVec_upper_block {X : Type} {n : Nat} {B : Family X}
    (A : Fin n → Fin n → Signal X) (x : Fin n → Signal X)
    (hA : ∀ i j, Restriction.Aff B (A i j))
    (hx : ∀ j, Restriction.Aff B (x j)) :
    ∀ (rows : List (Fin n)),
      ∃ C : Family X, Restriction.Program (rows.length * n) B C ∧
        (∀ f, B f → Restriction.Aff C f) ∧
        (∀ i ∈ rows, Restriction.Aff C (fun d => dotN n (fun j => A i j d) (fun j => x j d))) := by
  intro rows
  induction rows with
  | nil =>
    have h0 : ([ ] : List (Fin n)).length * n = 0 := by simp
    rw [h0]
    exact ⟨B, .done (fun f hf => .base f hf), fun f hf => .base f hf, fun _ h => by cases h⟩
  | cons r rs ih =>
    obtain ⟨C1, p1, hB1, houts1⟩ := ih
    have hA1 : ∀ i j, Restriction.Aff C1 (A i j) := fun i j => aff_trans hB1 (hA i j)
    have hx1 : ∀ j, Restriction.Aff C1 (x j) := fun j => aff_trans hB1 (hx j)
    let rec go : (cols : List (Fin n)) →
        ∃ C2 : Family X, Restriction.Program cols.length C1 C2 ∧
          (∀ f, C1 f → Restriction.Aff C2 f) ∧
          Restriction.Aff C2 (fun d => dotList cols (fun j => A r j d) (fun j => x j d))
      | [] => ⟨C1, .done (fun f hf => .base f hf), fun f hf => .base f hf, .konst false⟩
      | j :: js => by
        obtain ⟨Ca, pa, hBa, hda⟩ := go js
        have hAj := aff_trans hBa (hA1 r j)
        have hxj := aff_trans hBa (hx1 j)
        refine ⟨addWire Ca (mul (A r j) (x j)), program_append_gate pa hAj hxj,
          fun f hf => weaken (hBa f hf), ?_⟩
        exact .add (.base _ (Or.inr rfl)) (weaken hda)
    obtain ⟨C2, p2, hC12, hr2⟩ := go (List.finRange n)
    rw [List.length_finRange] at p2
    have hlen : rs.length * n + n = (r :: rs).length * n := by
      simp [List.length_cons, Nat.succ_mul]
    refine ⟨C2, hlen ▸ program_comp p1 p2, fun f hf => aff_trans hC12 (hB1 f hf), ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | htl
    · simpa [dotList_finRange] using hr2
    · exact aff_trans hC12 (houts1 i htl)

/-- Build an explicit `(n * n * s)`-gate upper bound for `s` `n × n` matrix-vector products. -/
theorem matVec_batch_upper {X : Type} (n s : Nat) {B : Family X}
    (As : Fin s → Fin n → Fin n → Signal X) (xs : Fin s → Fin n → Signal X)
    (hA : ∀ t i j, Restriction.Aff B (As t i j))
    (hx : ∀ t j, Restriction.Aff B (xs t j)) :
    Restriction.Program (n * n * s) B
      (fun f => ∃ (t : Fin s) (i : Fin n),
        f = fun d => dotN n (fun j => As t i j d) (fun j => xs t j d)) := by
  have haux : ∀ (bs : List (Fin s)),
      ∃ C : Family X, Restriction.Program (n * n * bs.length) B C ∧
        (∀ f, B f → Restriction.Aff C f) ∧
        (∀ t ∈ bs, ∀ i : Fin n,
          Restriction.Aff C (fun d => dotN n (fun j => As t i j d) (fun j => xs t j d))) := by
    intro bs
    induction bs with
    | nil =>
      exact ⟨B, .done (fun f hf => .base f hf), fun f hf => .base f hf, fun _ h => by cases h⟩
    | cons t ts ih =>
      obtain ⟨C1, p1, hB1, houts1⟩ := ih
      obtain ⟨C2, p2, hC12, ht2⟩ := matVec_upper_block
        (As t) (xs t) (fun i j => aff_trans hB1 (hA t i j)) (fun j => aff_trans hB1 (hx t j))
        (List.finRange n)
      rw [List.length_finRange] at p2
      have hlen : n * n * ts.length + n * n = n * n * (t :: ts).length := by
        simp [List.length_cons, Nat.mul_succ]
      refine ⟨C2, hlen ▸ program_comp p1 p2, fun f hf => aff_trans hC12 (hB1 f hf), ?_⟩
      intro t' ht' i
      rcases List.mem_cons.mp ht' with rfl | htl
      · exact ht2 i (List.mem_finRange i)
      · exact aff_trans hC12 (houts1 t' htl i)
  obtain ⟨C, p, _, houts⟩ := haux (List.finRange s)
  rw [List.length_finRange] at p
  exact Restriction.decode p (by rintro _ ⟨t, i, rfl⟩; exact houts t (List.mem_finRange t) i)

/-! ### 5. General `n × n` Shared-Row Exact Direct-Sum Theorem (`MC = n² s`, all `n ≥ 1, s ≥ 0`) -/

/-- One additional `n × n` block `(A, x)` sharing row `r0` with public state `U`. -/
abbrev SharedRowBlockDom (n : Nat) (U : Type) := U × MatN n × VecN n

/-- Inputs for `U` plus one `n × n` shared-row block `(A, x)` (row `r0` equals `rowU`). -/
def sharedRowBlockInputs {n : Nat} {U : Type} (r0 : Fin n) (B : Family U) :
    Family (SharedRowBlockDom n U) :=
  fun f =>
    (∃ g, B g ∧ f = fun q => g q.1) ∨
    (∃ i j : Fin n, i ≠ r0 ∧ f = fun q => q.2.1 i j) ∨
    (∃ j : Fin n, f = fun q => q.2.2 j)

/-- Targets for `U` plus `n` outputs of `A' x` where row `r0` of `A'` is `rowU`. -/
def sharedRowBlockTargets {n : Nat} {U : Type} (r0 : Fin n) (rowU : U → VecN n)
    (rest : Family U) : Family (SharedRowBlockDom n U) :=
  fun f =>
    (∃ g, rest g ∧ f = fun q => g q.1) ∨
    (∃ i : Fin n, f = fun q =>
      dotN n (if i = r0 then rowU q.1 else q.2.1 i) q.2.2)

private def finSnoc {α : Type} {s : Nat} (f : Fin s → α) (a : α) : Fin (s + 1) → α :=
  Fin.lastCases a f

/-- **General `n × n` Shared-Row Block Peeling Lemma (`peel_shared_row_n_block`):**
    Peels `n²` AND gates from one `n × n` block sharing row `r0` (when `rowU : U → VecN n`
    is surjective), leaving ANY base family `B` (including arbitrary oracles on `U`) and ANY
    `rest(U)` completely untouched. -/
theorem peel_shared_row_n_block {n k : Nat} {U : Type} (r0 : Fin n)
    (B rest : Family U) (rowU : U → VecN n) (hrowSurj : ∀ v : VecN n, ∃ u : U, rowU u = v)
    (p : Restriction.Program k (sharedRowBlockInputs r0 B) (sharedRowBlockTargets r0 rowU rest)) :
    n * n ≤ k ∧ Restriction.Program (k - n * n) B rest := by
  have hStep1 : ∀ (rows : List (Fin n)), rows.Nodup → r0 ∉ rows →
      ∀ {k' : Nat},
        Restriction.Program k'
          (fun f : Signal (SharedRowBlockDom n U) =>
            (∃ g, B g ∧ f = fun q => g q.1) ∨
            (∃ i ∈ rows, ∃ j : Fin n, f = fun q => q.2.1 i j) ∨
            (∃ j : Fin n, f = fun q => q.2.2 j))
          (fun f : Signal (SharedRowBlockDom n U) =>
            (∃ g, rest g ∧ f = fun q => g q.1) ∨
            (f = fun q => dotN n (rowU q.1) q.2.2) ∨
            (∃ i ∈ rows, f = fun q => dotN n (q.2.1 i) q.2.2)) →
        ∃ r : Nat, r + rows.length * n = k' ∧
          Restriction.Program r
            (fun f : Signal (U × VecN n) => (∃ g, B g ∧ f = fun q => g q.1) ∨ ∃ j : Fin n, f = fun q => q.2 j)
            (fun f : Signal (U × VecN n) => (∃ g, rest g ∧ f = fun q => g q.1) ∨ f = fun q => dotN n (rowU q.1) q.2) := by
    intro rows
    induction rows with
    | nil =>
      intro _ _ k' p0
      let emb : U × VecN n → SharedRowBlockDom n U := fun q => (q.1, fun _ _ => false, q.2)
      have hp := Restriction.programPull p0 emb
        (C := fun f : Signal (U × VecN n) => (∃ g, B g ∧ f = fun q => g q.1) ∨ ∃ j : Fin n, f = fun q => q.2 j) (by
          rintro f (⟨g, hg, rfl⟩ | ⟨i, hi, _⟩ | ⟨j, rfl⟩)
          · exact .base _ (Or.inl ⟨g, hg, rfl⟩)
          · cases hi
          · exact .base _ (Or.inr ⟨j, rfl⟩))
      refine ⟨k', by simp, Restriction.decode hp ?_⟩
      rintro f (⟨g, hg, rfl⟩ | rfl)
      · exact .base _ ⟨fun q => g q.1, Or.inl ⟨g, hg, rfl⟩, rfl⟩
      · exact .base _ ⟨fun q => dotN n (rowU q.1) q.2.2, Or.inr (Or.inl rfl), rfl⟩
    | cons r rs ih =>
      intro hnd hr0 k' pk
      obtain ⟨hr_notin, hnd_rs⟩ := List.nodup_cons.mp hnd
      have hr0_rs : r0 ∉ rs := fun h => hr0 (List.mem_cons_of_mem _ h)
      let D := SharedRowBlockDom n U
      let B_pub : Family D := fun f =>
        (∃ g, B g ∧ f = fun q => g q.1) ∨
        (∃ i ∈ rs, ∃ j : Fin n, f = fun q => q.2.1 i j) ∨
        (∃ j : Fin n, f = fun q => q.2.2 j)
      let T_pub : Family D := fun f =>
        (∃ g, rest g ∧ f = fun q => g q.1) ∨
        (f = fun q => dotN n (rowU q.1) q.2.2) ∨
        (∃ i ∈ rs, f = fun q => dotN n (q.2.1 i) q.2.2)
      let emb : D × PrivateVariables.Bits (List.finRange n).length → D := fun q =>
        (q.1.1, fun i => if i = r then writeBits (List.finRange n) q.2 (fun _ => false) else q.1.2.1 i, q.1.2.2)
      have hpk' : Restriction.Program k'
          (fun f : Signal D =>
            (∃ g, B g ∧ f = fun q => g q.1) ∨
            (∃ i ∈ r :: rs, ∃ j : Fin n, f = fun q => q.2.1 i j) ∨
            (∃ j : Fin n, f = fun q => q.2.2 j))
          (fun f : Signal D => T_pub f ∨ f = fun q => dotN n (q.2.1 r) q.2.2) := by
        refine Restriction.decode pk ?_
        rintro f ((⟨g, hg, rfl⟩ | rfl | ⟨i, hi, rfl⟩) | rfl)
        · exact .base _ (Or.inl ⟨g, hg, rfl⟩)
        · exact .base _ (Or.inr (Or.inl rfl))
        · exact .base _ (Or.inr (Or.inr ⟨i, List.mem_cons_of_mem _ hi, rfl⟩))
        · exact .base _ (Or.inr (Or.inr ⟨r, .head _, rfl⟩))
      have hp_emb : Restriction.Program k' (PrivateVariables.Mixed (List.finRange n).length B_pub)
          (Restriction.image emb
            (fun f : Signal D => T_pub f ∨ f = fun q => dotN n (q.2.1 r) q.2.2)) := by
        apply Restriction.programPull hpk' emb
        rintro f (⟨g, hg, rfl⟩ | ⟨i, hi, j, rfl⟩ | ⟨j, rfl⟩)
        · exact .base _ ⟨fun d => g d.1, PrivateVariables.zero _, .signal (Or.inl ⟨g, hg, rfl⟩),
            funext fun _ => by simp [Restriction.pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
        · rcases List.mem_cons.mp hi with rfl | hi_rs
          · have haff := writeBits_coord_aff (U := D) (B := B_pub) (List.finRange n)
              (List.nodup_finRange n) j (fun _ => false) (List.mem_finRange j)
            have heq : Restriction.pull emb (fun q : D => q.2.1 i j) =
                fun q => writeBits (List.finRange n) q.2 (fun _ => false) j := by
              funext q; simp [Restriction.pull, emb]
            rw [heq]; exact haff
          · have hne : i ≠ r := fun h => hr_notin (h ▸ hi_rs)
            exact .base _ ⟨fun d => d.2.1 i j, PrivateVariables.zero _,
              .signal (Or.inr (Or.inl ⟨i, hi_rs, j, rfl⟩)),
              funext fun _ => by simp [Restriction.pull, emb, hne, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
        · exact .base _ ⟨fun d => d.2.2 j, PrivateVariables.zero _, .signal (Or.inr (Or.inr ⟨j, rfl⟩)),
            funext fun _ => by simp [Restriction.pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      have hsurj_x : ∀ t : PrivateVariables.Bits (List.finRange n).length,
          ∃ d : D, packBits (List.finRange n) d.2.2 = t := fun t => by
        obtain ⟨u0, _⟩ := hrowSurj (fun _ => false)
        obtain ⟨x, hx⟩ := packBits_surj (List.finRange n) (List.nodup_finRange n) t
        exact ⟨(u0, fun _ _ => false, x), hx⟩
      have hmem_r : Restriction.image emb
          (fun f : Signal D => T_pub f ∨ f = fun q => dotN n (q.2.1 r) q.2.2)
          (fun q => PrivateVariables.target (List.finRange n).length (fun _ => false)
            (fun d => packBits (List.finRange n) d.2.2) q.1 q.2) := by
        refine ⟨fun q => dotN n (q.2.1 r) q.2.2, Or.inr rfl, funext fun ⟨d, bs⟩ => ?_⟩
        simp only [Restriction.pull, emb, ↓reduceIte, PrivateVariables.target, Bool.false_xor]
        have hdot_symm : ∀ (L : List (Fin n)) (a b : VecN n), dotList L a b = dotList L b a := by
          intro L; induction L with
          | nil => intro _ _; rfl
          | cons j js ihL => intro a b; simp [dotList, Bool.and_comm, ihL]
        rw [← dotList_finRange, hdot_symm, ← pv_dot_packBits,
            packBits_writeBits (List.finRange n) (List.nodup_finRange n) bs (fun _ => false)]
      obtain ⟨r1, v1, hkr1, pr1⟩ := eliminate_section_family k' (List.finRange n).length B_pub
        (fun _ => false) (fun d => packBits (List.finRange n) d.2.2) hsurj_x _ hmem_r hp_emb
      rw [List.length_finRange] at hkr1
      have pr1' : Restriction.Program r1 B_pub T_pub := by
        apply Restriction.decode pr1
        rintro f (⟨g, hg, rfl⟩ | rfl | ⟨i, hi, rfl⟩)
        · exact .base _ ⟨Restriction.pull emb (fun q : D => g q.1),
            ⟨fun q => g q.1, Or.inl (Or.inl ⟨g, hg, rfl⟩), rfl⟩, rfl⟩
        · exact .base _ ⟨Restriction.pull emb (fun q : D => dotN n (rowU q.1) q.2.2),
            ⟨fun q => dotN n (rowU q.1) q.2.2, Or.inl (Or.inr (Or.inl rfl)), rfl⟩, rfl⟩
        · have hne : i ≠ r := fun h => hr_notin (h ▸ hi)
          refine .base _ ⟨Restriction.pull emb (fun q : D => dotN n (q.2.1 i) q.2.2),
            ⟨fun q => dotN n (q.2.1 i) q.2.2, Or.inl (Or.inr (Or.inr ⟨i, hi, rfl⟩)), rfl⟩, ?_⟩
          funext d; simp [Restriction.pull, PrivateVariables.liftSection, emb, hne]
      obtain ⟨r2, hr2, pr2⟩ := ih hnd_rs hr0_rs pr1'
      exact ⟨r2, by simp only [List.length_cons, Nat.succ_mul]; omega, pr2⟩
  -- Apply Step 1 to `allPrivRows := (List.finRange n).filter (· != r0)`
  let privRows := (List.finRange n).filter (· != r0)
  have hpriv_nd : privRows.Nodup := filter_ne_nodup r0
  have hpriv_not : r0 ∉ privRows := by simp [privRows]
  have hpriv_len : privRows.length + 1 = n := filter_ne_length r0
  have hp_step1 : Restriction.Program k
      (fun f : Signal (SharedRowBlockDom n U) =>
        (∃ g, B g ∧ f = fun q => g q.1) ∨
        (∃ i ∈ privRows, ∃ j : Fin n, f = fun q => q.2.1 i j) ∨
        (∃ j : Fin n, f = fun q => q.2.2 j))
      (fun f : Signal (SharedRowBlockDom n U) =>
        (∃ g, rest g ∧ f = fun q => g q.1) ∨
        (f = fun q => dotN n (rowU q.1) q.2.2) ∨
        (∃ i ∈ privRows, f = fun q => dotN n (q.2.1 i) q.2.2)) := by
    have hp1 := Restriction.programPull p id
      (C := fun f : Signal (SharedRowBlockDom n U) =>
        (∃ g, B g ∧ f = fun q => g q.1) ∨
        (∃ i ∈ privRows, ∃ j : Fin n, f = fun q => q.2.1 i j) ∨
        (∃ j : Fin n, f = fun q => q.2.2 j)) (by
        rintro f (⟨g, hg, rfl⟩ | ⟨i, j, hne, rfl⟩ | ⟨j, rfl⟩)
        · exact .base _ (Or.inl ⟨g, hg, rfl⟩)
        · exact .base _ (Or.inr (Or.inl ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, bne_iff_ne.mpr hne⟩, j, rfl⟩))
        · exact .base _ (Or.inr (Or.inr ⟨j, rfl⟩)))
    refine Restriction.decode hp1 ?_
    rintro f (⟨g, hg, rfl⟩ | rfl | ⟨i, hi, rfl⟩)
    · exact .base _ ⟨fun q => g q.1, Or.inl ⟨g, hg, rfl⟩, rfl⟩
    · refine .base _ ⟨_, Or.inr ⟨r0, rfl⟩, funext fun q => by simp [Restriction.pull]⟩
    · have hne : i ≠ r0 := bne_iff_ne.mp (List.mem_filter.mp hi).2
      refine .base _ ⟨_, Or.inr ⟨i, rfl⟩, funext fun q => by simp [Restriction.pull, hne]⟩
  obtain ⟨r1, hr1, pr1⟩ := hStep1 privRows hpriv_nd hpriv_not hp_step1
  -- Step 2: Eliminate `x : VecN n` (`n` private variables) from `dotN n (rowU u) x`!
  let embX : U × PrivateVariables.Bits (List.finRange n).length → U × VecN n :=
    fun q => (q.1, writeBits (List.finRange n) q.2 (fun _ => false))
  have hp2 : Restriction.Program r1 (PrivateVariables.Mixed (List.finRange n).length B)
      (Restriction.image embX (fun f : Signal (U × VecN n) =>
        (∃ g, rest g ∧ f = fun q => g q.1) ∨ f = fun q => dotN n (rowU q.1) q.2)) := by
    apply Restriction.programPull pr1 embX
    rintro f (⟨g, hg, rfl⟩ | ⟨j, rfl⟩)
    · exact .base _ ⟨g, PrivateVariables.zero _, .signal hg,
        funext fun _ => by simp [Restriction.pull, embX, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
    · exact writeBits_coord_aff (U := U) (B := B) (List.finRange n)
        (List.nodup_finRange n) j (fun _ => false) (List.mem_finRange j)
  have hsurj_row : ∀ t : PrivateVariables.Bits (List.finRange n).length,
      ∃ u : U, packBits (List.finRange n) (rowU u) = t := fun t => by
    obtain ⟨v, hv⟩ := packBits_surj (List.finRange n) (List.nodup_finRange n) t
    obtain ⟨u, hu⟩ := hrowSurj v
    exact ⟨u, by rw [hu, hv]⟩
  have hmem_row : Restriction.image embX (fun f : Signal (U × VecN n) =>
      (∃ g, rest g ∧ f = fun q => g q.1) ∨ f = fun q => dotN n (rowU q.1) q.2)
      (fun q => PrivateVariables.target (List.finRange n).length (fun _ => false)
        (fun u => packBits (List.finRange n) (rowU u)) q.1 q.2) := by
    refine ⟨fun q => dotN n (rowU q.1) q.2, Or.inr rfl, funext fun ⟨u, bs⟩ => ?_⟩
    simp only [Restriction.pull, embX, PrivateVariables.target, Bool.false_xor]
    rw [← dotList_finRange, ← pv_dot_packBits,
        packBits_writeBits (List.finRange n) (List.nodup_finRange n) bs (fun _ => false)]
  obtain ⟨r2, v2, hr2, pr2⟩ := eliminate_section_family r1 (List.finRange n).length B
    (fun _ => false) (fun u => packBits (List.finRange n) (rowU u)) hsurj_row _ hmem_row hp2
  rw [List.length_finRange] at hr2
  have hnn : r2 + n * n = k := by
    have hmul : privRows.length * n + n = n * n := by
      have : (privRows.length + 1) * n = n * n := by rw [hpriv_len]
      simpa [Nat.succ_mul] using this
    omega
  refine ⟨by omega, ?_⟩
  have heq : k - n * n = r2 := by omega
  rw [heq]
  apply Restriction.decode pr2
  intro g hg
  exact .base _ ⟨Restriction.pull embX (fun q : U × VecN n => g q.1),
    ⟨fun q => g q.1, Or.inl ⟨g, hg, rfl⟩, rfl⟩, rfl⟩

/-- Domain for `s` `n × n` matrix-vector products sharing row `r0 : Fin n`. -/
abbrev SharedRowBatchDom (n : Nat) (s : Nat) := VecN n × (Fin s → MatN n × VecN n)

/-- Inputs for `SharedRowBatchDom n s` WITH AN ARBITRARY BOOLEAN ORACLE of the shared row. -/
def sharedRowBatchOracleInputs (n : Nat) (r0 : Fin n) (s : Nat) : Family (SharedRowBatchDom n s) :=
  fun f =>
    (∃ φ : VecN n → Bool, f = fun d => φ d.1) ∨
    (∃ (t : Fin s) (i j : Fin n), i ≠ r0 ∧ f = fun d => (d.2 t).1 i j) ∨
    (∃ (t : Fin s) (j : Fin n), f = fun d => (d.2 t).2 j)

/-- Raw inputs (no oracle) for `SharedRowBatchDom n s`. -/
def sharedRowBatchRawInputs (n : Nat) (r0 : Fin n) (s : Nat) : Family (SharedRowBatchDom n s) :=
  fun f =>
    (∃ j : Fin n, f = fun d => d.1 j) ∨
    (∃ (t : Fin s) (i j : Fin n), i ≠ r0 ∧ f = fun d => (d.2 t).1 i j) ∨
    (∃ (t : Fin s) (j : Fin n), f = fun d => (d.2 t).2 j)

/-- Outputs for `SharedRowBatchDom n s`: `n * s` scalar entries of `(A_1 x_1, …, A_s x_s)`. -/
def sharedRowBatchOutputs (n : Nat) (r0 : Fin n) (s : Nat) : Family (SharedRowBatchDom n s) :=
  fun f => ∃ (t : Fin s) (i : Fin n),
    f = fun d => dotN n (if i = r0 then d.1 else (d.2 t).1 i) (d.2 t).2

/-- **General `n × n` Shared-Row Lower Bound (`general_shared_row_vec_batch_lower`):**
    For ALL `n ≥ 1`, `r0 : Fin n`, and `s ≥ 0`, computing `(A_1 x_1, …, A_s x_s)` with shared
    row `r0` requires at least `n² s` AND gates — even with an arbitrary Boolean oracle of the
    shared row! -/
theorem general_shared_row_vec_batch_lower (n : Nat) (r0 : Fin n) :
    ∀ (s k : Nat),
      Restriction.Program k (sharedRowBatchOracleInputs n r0 s) (sharedRowBatchOutputs n r0 s) →
      n * n * s ≤ k
  | 0, _, _ => Nat.zero_le _
  | s + 1, k, p => by
    let emb : SharedRowBlockDom n (SharedRowBatchDom n s) → SharedRowBatchDom n (s + 1) :=
      fun ⟨u, A, x⟩ => (u.1, finSnoc u.2 (A, x))
    have hp : Restriction.Program k
        (sharedRowBlockInputs r0 (sharedRowBatchOracleInputs n r0 s))
        (sharedRowBlockTargets r0 (fun u => u.1) (sharedRowBatchOutputs n r0 s)) := by
      have hp1 := Restriction.programPull p emb
        (C := sharedRowBlockInputs r0 (sharedRowBatchOracleInputs n r0 s)) (by
          rintro f (⟨φ, rfl⟩ | ⟨t, i, j, hne, rfl⟩ | ⟨t, j, rfl⟩)
          · exact .base _ (Or.inl ⟨fun u => φ u.1, Or.inl ⟨φ, rfl⟩, rfl⟩)
          · refine Fin.lastCases ?_ ?_ t
            · exact .base _ (Or.inr (Or.inl ⟨i, j, hne, funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb, finSnoc]⟩))
            · intro t'
              exact .base _ (Or.inl ⟨fun u => (u.2 t').1 i j, Or.inr (Or.inl ⟨t', i, j, hne, rfl⟩),
                funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb, finSnoc]⟩)
          · refine Fin.lastCases ?_ ?_ t
            · exact .base _ (Or.inr (Or.inr ⟨j, funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb, finSnoc]⟩))
            · intro t'
              exact .base _ (Or.inl ⟨fun u => (u.2 t').2 j, Or.inr (Or.inr ⟨t', j, rfl⟩),
                funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb, finSnoc]⟩))
      refine Restriction.decode hp1 ?_
      rintro f (⟨_, ⟨t, i, rfl⟩, rfl⟩ | ⟨i, rfl⟩)
      · refine .base _ ⟨_, ⟨t.castSucc, i, rfl⟩, funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb, finSnoc]⟩
      · refine .base _ ⟨_, ⟨Fin.last s, i, rfl⟩, funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb, finSnoc]⟩
    obtain ⟨hle, pr⟩ := peel_shared_row_n_block r0 (sharedRowBatchOracleInputs n r0 s)
      (sharedRowBatchOutputs n r0 s) (fun u => u.1)
      (fun v => ⟨(v, fun _ => (fun _ _ => false, fun _ => false)), rfl⟩) hp
    have ih := general_shared_row_vec_batch_lower n r0 s (k - n * n) pr
    rw [Nat.mul_succ]; omega

/-- Matching naive `n² s`-gate upper bound using raw inputs only (no oracle). -/
theorem general_shared_row_vec_batch_upper (n : Nat) (r0 : Fin n) (s : Nat) :
    Restriction.Program (n * n * s) (sharedRowBatchRawInputs n r0 s) (sharedRowBatchOutputs n r0 s) := by
  have hp := matVec_batch_upper n s (B := sharedRowBatchRawInputs n r0 s)
    (fun t i j d => (if i = r0 then d.1 else (d.2 t).1 i) j)
    (fun t j d => (d.2 t).2 j)
    (fun t i j => by
      by_cases hi : i = r0
      · subst hi; exact .base _ (Or.inl ⟨j, funext fun d => by simp⟩)
      · exact .base _ (Or.inr (Or.inl ⟨t, i, j, hi, funext fun d => by simp [hi]⟩)))
    (fun t j => .base _ (Or.inr (Or.inr ⟨t, j, rfl⟩)))
  refine Restriction.decode hp ?_
  rintro _ ⟨t, i, rfl⟩
  exact .base _ ⟨t, i, rfl⟩

/-- **Exact General `n × n` Shared-Row Direct-Sum Theorem (`MC = n² s`, ∀ `n ≥ 1, s ≥ 0`):** -/
theorem general_shared_row_vec_batch_exact (n : Nat) (r0 : Fin n) (s : Nat) :
    (∀ {k : Nat}, Restriction.Program k (sharedRowBatchOracleInputs n r0 s)
      (sharedRowBatchOutputs n r0 s) → n * n * s ≤ k) ∧
    Restriction.Program (n * n * s) (sharedRowBatchRawInputs n r0 s) (sharedRowBatchOutputs n r0 s) :=
  ⟨fun p => general_shared_row_vec_batch_lower n r0 s _ p, general_shared_row_vec_batch_upper n r0 s⟩

/-! ### 6. General `n × n` Shared-Column Exact Direct-Sum Theorem (`MC = n² s`, all `n ≥ 1, s ≥ 0`) -/

/-- One additional `n × n` block `(A, x)` sharing column `c0` with public state `U`. -/
abbrev SharedColBlockDom (n : Nat) (U : Type) := U × MatN n × VecN n

/-- Inputs for `U` plus one `n × n` shared-column block `(A, x)` (col `c0` equals `colU`). -/
def sharedColBlockInputs {n : Nat} {U : Type} (c0 : Fin n) (B : Family U) :
    Family (SharedColBlockDom n U) :=
  fun f =>
    (∃ g, B g ∧ f = fun q => g q.1) ∨
    (∃ i j : Fin n, j ≠ c0 ∧ f = fun q => q.2.1 i j) ∨
    (∃ j : Fin n, f = fun q => q.2.2 j)

/-- Targets for `U` plus `n` outputs of `A' x` where col `c0` of `A'` is `colU`. -/
def sharedColBlockTargets {n : Nat} {U : Type} (c0 : Fin n) (colU : U → VecN n)
    (rest : Family U) : Family (SharedColBlockDom n U) :=
  fun f =>
    (∃ g, rest g ∧ f = fun q => g q.1) ∨
    (∃ i : Fin n, f = fun q =>
      dotN n (fun j => if j = c0 then colU q.1 i else q.2.1 i j) q.2.2)

/-- Linear independence modulo constants of `{colU u i : i ∈ Fin n}` when `colU` is surjective. -/
private theorem col_linIndepModConst {n : Nat} {U : Type}
    (colU : U → VecN n) (hcolSurj : ∀ v : VecN n, ∃ u : U, colU u = v) :
    LinIndepModConst ((List.finRange n).map (fun i u => colU u i)) := by
  intro c hc_len hc_any constVal heq
  -- Find an index `idx` where `c[idx] = true`
  have hfind : ∀ (L : List (Fin n)) (m : List Bool), L.Nodup → m.length = L.length →
      anyTrue m = true → ∃ i0 ∈ L,
        xorSub (L.map (fun i u => colU u i)) m (Classical.choose (hcolSurj (fun _ => false))) ≠
        xorSub (L.map (fun i u => colU u i)) m (Classical.choose (hcolSurj (fun j => j == i0))) := by
    intro L m hnd hml hany
    -- First show `xorSub (L.map (fun i u => colU u i)) m u` at `colU u = v`
    have heval : ∀ (M : List (Fin n)) (bm : List Bool) (u : U),
        (∀ i ∈ M, colU u i = false) →
        xorSub (M.map (fun i u => colU u i)) bm u = false := by
      intro M
      induction M with
      | nil => intro _ _ _; rfl
      | cons x xs ihM =>
        intro bm u hz
        cases bm with
        | nil => rfl
        | cons b bs =>
          cases b
          · exact ihM bs u (fun y hy => hz y (List.mem_cons_of_mem _ hy))
          · simp [List.map_cons, xorSub, plus, hz x (.head _),
              ihM bs u (fun y hy => hz y (List.mem_cons_of_mem _ hy))]
    -- Pick the first `true` position in `m`!
    have hex_i0 : ∀ (M : List (Fin n)) (bm : List Bool), M.Nodup → bm.length = M.length →
        anyTrue bm = true →
        ∃ i0 ∈ M, ∀ u : U, colU u = (fun j => j == i0) →
          xorSub (M.map (fun i u => colU u i)) bm u = true := by
      intro M
      induction M with
      | nil => intro bm _ hlen hany; cases bm <;> simp [anyTrue] at hlen hany
      | cons x xs ihM =>
        intro bm hndM hlen hany
        obtain ⟨hx_notin, hnd_xs⟩ := List.nodup_cons.mp hndM
        cases bm with
        | nil => simp at hlen
        | cons b bs =>
          cases b
          · obtain ⟨i0, hi0, htr⟩ := ihM bs hnd_xs (by simpa using hlen) (by simpa [anyTrue] using hany)
            exact ⟨i0, List.mem_cons_of_mem _ hi0, htr⟩
          · refine ⟨x, .head _, fun u hu => ?_⟩
            have hrest : xorSub (xs.map (fun i u => colU u i)) bs u = false :=
              heval xs bs u (fun y hy => by rw [hu]; exact beq_false_of_ne (fun h => hx_notin (h ▸ hy)))
            simp [List.map_cons, xorSub, plus, hu, hrest]
    obtain ⟨i0, hi0, htr⟩ := hex_i0 L m hnd hml hany
    refine ⟨i0, hi0, ?_⟩
    have h0 := heval L m (Classical.choose (hcolSurj (fun _ => false)))
      (fun i _ => by rw [Classical.choose_spec (hcolSurj (fun _ => false))])
    have h1 := htr (Classical.choose (hcolSurj (fun j => j == i0)))
      (Classical.choose_spec (hcolSurj (fun j => j == i0)))
    rw [h0, h1]; decide
  obtain ⟨i0, _, hne⟩ := hfind (List.finRange n) c (List.nodup_finRange n) (by simpa using hc_len) hc_any
  have h0 := congrFun heq (Classical.choose (hcolSurj (fun _ => false)))
  have h1 := congrFun heq (Classical.choose (hcolSurj (fun j => j == i0)))
  exact hne (h0.trans h1.symm)

/-- **General `n × n` Shared-Column Block Peeling Lemma (`peel_shared_col_n_block`):**
    Peels `n²` AND gates from one `n × n` block sharing column `c0` (when `colU : U → VecN n`
    is surjective): first `n(n - 1)` gates via guard-preserving private-variable elimination
    of the `n - 1` private columns in each row, then `n` gates via `peel_mul_bit` after pulling
    back along the guard `∀ j ≠ c0, x j = false`. Leaves ANY base family `B` (including
    arbitrary oracles on `U`) and ANY `rest(U)` completely untouched! -/
theorem peel_shared_col_n_block {n k : Nat} {U : Type} (c0 : Fin n)
    (B rest : Family U) (colU : U → VecN n) (hcolSurj : ∀ v : VecN n, ∃ u : U, colU u = v)
    (p : Restriction.Program k (sharedColBlockInputs c0 B) (sharedColBlockTargets c0 colU rest)) :
    n * n ≤ k ∧ Restriction.Program (k - n * n) B rest := by
  let privCols : List (Fin n) := (List.finRange n).filter (· != c0)
  have hpc_nd : privCols.Nodup := filter_ne_nodup c0
  have hpc_len : privCols.length + 1 = n := filter_ne_length c0
  have hpc_not : c0 ∉ privCols := by simp [privCols]
  -- Step 1: Eliminate the `n - 1` private entries of each row `i ∈ rem`, preserving the guard
  -- invariant `(∀ j ∈ privCols, x j = false) → y'_i = colU u i && x c0` for all `i ∈ done`!
  let D := SharedColBlockDom n U
  have hStep1 : ∀ (rem done : List (Fin n)), rem.Nodup → (∀ i ∈ done, i ∉ rem) →
      ∀ {k' : Nat} {T : Family D},
        (∀ g, rest g → T (fun q => g q.1)) →
        (∀ i ∈ rem, T (fun q => dotN n (fun j => if j = c0 then colU q.1 i else q.2.1 i j) q.2.2)) →
        (∀ i ∈ done, ∃ y' : Signal D, T y' ∧
          ∀ q : D, (∀ j ∈ privCols, q.2.2 j = false) → y' q = (colU q.1 i && q.2.2 c0)) →
        Restriction.Program k'
          (fun f : Signal D =>
            (∃ g, B g ∧ f = fun q => g q.1) ∨
            (∃ i ∈ rem, ∃ j ∈ privCols, f = fun q => q.2.1 i j) ∨
            (∃ j : Fin n, f = fun q => q.2.2 j)) T →
        ∃ (r : Nat) (T' : Family (U × VecN n)),
          r + rem.length * privCols.length = k' ∧
          (∀ g, rest g → T' (fun q => g q.1)) ∧
          (∀ i ∈ rem ++ done, ∃ y' : Signal (U × VecN n), T' y' ∧
            ∀ q : U × VecN n, (∀ j ∈ privCols, q.2 j = false) → y' q = (colU q.1 i && q.2 c0)) ∧
          Restriction.Program r
            (fun f : Signal (U × VecN n) => (∃ g, B g ∧ f = fun q => g q.1) ∨ ∃ j : Fin n, f = fun q => q.2 j) T' := by
    intro rem
    induction rem with
    | nil =>
      intro done _ _ k' T hrest _ hdone p0
      let emb : U × VecN n → D := fun q => (q.1, fun _ _ => false, q.2)
      have hp := Restriction.programPull p0 emb
        (C := fun f : Signal (U × VecN n) => (∃ g, B g ∧ f = fun q => g q.1) ∨ ∃ j : Fin n, f = fun q => q.2 j) (by
          rintro f (⟨g, hg, rfl⟩ | ⟨i, hi, _⟩ | ⟨j, rfl⟩)
          · exact .base _ (Or.inl ⟨g, hg, rfl⟩)
          · cases hi
          · exact .base _ (Or.inr ⟨j, rfl⟩))
      refine ⟨k', Restriction.image emb T, by simp,
        fun g hg => ⟨fun q => g q.1, hrest g hg, rfl⟩,
        fun i hi => by
          obtain ⟨y', hy'T, hy'g⟩ := hdone i (by simpa using hi)
          exact ⟨Restriction.pull emb y', ⟨y', hy'T, rfl⟩, fun q hq => hy'g (emb q) hq⟩,
        hp⟩
    | cons r rs ih =>
      intro done hnd hdisj k' T hrest hrem hdone pk
      obtain ⟨hr_notin, hnd_rs⟩ := List.nodup_cons.mp hnd
      let B_pub : Family D := fun f =>
        (∃ g, B g ∧ f = fun q => g q.1) ∨
        (∃ i ∈ rs, ∃ j ∈ privCols, f = fun q => q.2.1 i j) ∨
        (∃ j : Fin n, f = fun q => q.2.2 j)
      let emb : D × PrivateVariables.Bits privCols.length → D := fun q =>
        (q.1.1, fun i => if i = r then writeBits privCols q.2 (q.1.2.1 r) else q.1.2.1 i, q.1.2.2)
      have hp_emb : Restriction.Program k' (PrivateVariables.Mixed privCols.length B_pub)
          (Restriction.image emb T) := by
        apply Restriction.programPull pk emb
        rintro f (⟨g, hg, rfl⟩ | ⟨i, hi, j, hj, rfl⟩ | ⟨j, rfl⟩)
        · exact .base _ ⟨fun d => g d.1, PrivateVariables.zero _, .signal (Or.inl ⟨g, hg, rfl⟩),
            funext fun _ => by simp [Restriction.pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
        · rcases List.mem_cons.mp hi with rfl | hi_rs
          · have haff := writeBits_coord_aff (U := D) (B := B_pub) privCols hpc_nd j (fun _ => false) hj
            have hsame : ∀ bs (v1 v2 : VecN n), writeBits privCols bs v1 j = writeBits privCols bs v2 j := by
              intro bs v1 v2
              have : ∀ (L : List (Fin n)) (bsL : PrivateVariables.Bits L.length),
                  j ∈ L → writeBits L bsL v1 j = writeBits L bsL v2 j := by
                intro L
                induction L with
                | nil => intro _ hm; cases hm
                | cons x xs ihL =>
                  intro ⟨bx, bsx⟩ hm
                  by_cases hjx : j = x
                  · simp [writeBits, hjx]
                  · have hjm : j ∈ xs := by rcases List.mem_cons.mp hm with rfl | htl; exact False.elim (hjx rfl); exact htl
                    simp [writeBits, hjx, ihL bsx hjm]
              exact this privCols bs hj
            have heq : Restriction.pull emb (fun q : D => q.2.1 i j) =
                fun q => writeBits privCols q.2 (fun _ => false) j := by
              funext q; simp only [Restriction.pull, emb, ↓reduceIte]; exact hsame q.2 _ _
            rw [heq]; exact haff
          · have hne : i ≠ r := fun h => hr_notin (h ▸ hi_rs)
            exact .base _ ⟨fun d => d.2.1 i j, PrivateVariables.zero _,
              .signal (Or.inr (Or.inl ⟨i, hi_rs, j, hj, rfl⟩)),
              funext fun _ => by simp [Restriction.pull, emb, hne, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
        · exact .base _ ⟨fun d => d.2.2 j, PrivateVariables.zero _, .signal (Or.inr (Or.inr ⟨j, rfl⟩)),
            funext fun _ => by simp [Restriction.pull, emb, PrivateVariables.mix, PrivateVariables.dot_zero]⟩
      have hsurj_x : ∀ t : PrivateVariables.Bits privCols.length,
          ∃ d : D, packBits privCols d.2.2 = t := fun t => by
        obtain ⟨u0, _⟩ := hcolSurj (fun _ => false)
        obtain ⟨x, hx⟩ := packBits_surj privCols hpc_nd t
        exact ⟨(u0, fun _ _ => false, x), hx⟩
      have hmem_r : Restriction.image emb T
          (fun q => PrivateVariables.target privCols.length
            (fun d => colU d.1 r && d.2.2 c0)
            (fun d => packBits privCols d.2.2) q.1 q.2) := by
        refine ⟨fun q => dotN n (fun j => if j = c0 then colU q.1 r else q.2.1 r j) q.2.2,
          hrem r (.head _), funext fun ⟨d, bs⟩ => ?_⟩
        simp only [Restriction.pull, emb, ↓reduceIte, PrivateVariables.target]
        rw [← dotList_finRange, dotList_split c0 (List.finRange n) (List.nodup_finRange n) (List.mem_finRange c0)]
        simp only [↓reduceIte]
        congr 1
        symm
        have hdot_symm : ∀ (L : List (Fin n)) (a b : VecN n), dotList L a b = dotList L b a := by
          intro L; induction L with
          | nil => intro _ _; rfl
          | cons j js ihL => intro a b; simp [dotList, Bool.and_comm, ihL]
        change dotList privCols (fun j => if j = c0 then colU d.1 r else writeBits privCols bs (d.2.1 r) j) d.2.2 = _
        have hdot_eq : dotList privCols
            (fun j => if j = c0 then colU d.1 r else writeBits privCols bs (d.2.1 r) j) d.2.2 =
            dotList privCols (writeBits privCols bs (d.2.1 r)) d.2.2 := by
          have : ∀ (L : List (Fin n)), c0 ∉ L → ∀ (a1 a2 b : VecN n),
              (∀ j ∈ L, a1 j = a2 j) → dotList L a1 b = dotList L a2 b := by
            intro L; induction L with
            | nil => intro _ _ _ _ _; rfl
            | cons j js ihL =>
              intro hc0 a1 a2 b h
              simp [dotList, h j (.head _),
                ihL (fun h' => hc0 (List.mem_cons_of_mem _ h')) a1 a2 b (fun k hk => h k (List.mem_cons_of_mem _ hk))]
          exact this privCols hpc_not _ _ _ (fun j hj => by have hne : j ≠ c0 := fun h => hpc_not (h ▸ hj); simp [hne])
        rw [hdot_eq, hdot_symm, ← pv_dot_packBits, packBits_writeBits privCols hpc_nd bs (d.2.1 r)]
      obtain ⟨r1, v1, hkr1, pr1⟩ := eliminate_section_family k' privCols.length B_pub
        (fun d => colU d.1 r && d.2.2 c0) (fun d => packBits privCols d.2.2) hsurj_x _ hmem_r hp_emb
      let T1 := Restriction.image (PrivateVariables.liftSection v1) (Restriction.image emb T)
      have hT1_rest : ∀ g, rest g → T1 (fun q => g q.1) := fun g hg =>
        ⟨Restriction.pull emb (fun q : D => g q.1), ⟨fun q => g q.1, hrest g hg, rfl⟩, rfl⟩
      have hT1_rem : ∀ i ∈ rs, T1 (fun q => dotN n (fun j => if j = c0 then colU q.1 i else q.2.1 i j) q.2.2) := by
        intro i hi
        have hne : i ≠ r := fun h => hr_notin (h ▸ hi)
        refine ⟨Restriction.pull emb (fun q : D => dotN n (fun j => if j = c0 then colU q.1 i else q.2.1 i j) q.2.2),
          ⟨_, hrem i (List.mem_cons_of_mem _ hi), rfl⟩, funext fun d => ?_⟩
        simp [Restriction.pull, PrivateVariables.liftSection, emb, hne]
      have hT1_done : ∀ i ∈ r :: done, ∃ y' : Signal D, T1 y' ∧
          ∀ q : D, (∀ j ∈ privCols, q.2.2 j = false) → y' q = (colU q.1 i && q.2.2 c0) := by
        intro i hi
        rcases List.mem_cons.mp hi with hi_eq | hi_done
        · subst hi_eq
          refine ⟨Restriction.pull (PrivateVariables.liftSection v1)
              (fun q => PrivateVariables.target privCols.length
                (fun d => colU d.1 i && d.2.2 c0) (fun d => packBits privCols d.2.2) q.1 q.2),
            ⟨_, hmem_r, rfl⟩, fun d hd => ?_⟩
          simp only [Restriction.pull, PrivateVariables.liftSection, PrivateVariables.target]
          have hdot0 : PrivateVariables.dot privCols.length (packBits privCols d.2.2) (v1 d) = false := by
            have : packBits privCols d.2.2 = PrivateVariables.zero privCols.length := by
              have hz : ∀ (L : List (Fin n)), (∀ j ∈ L, d.2.2 j = false) →
                  packBits L d.2.2 = PrivateVariables.zero L.length := by
                intro L; induction L with
                | nil => intro _; rfl
                | cons j js ihL =>
                  intro h
                  simp [packBits, PrivateVariables.zero, h j (.head _),
                    ihL (fun k hk => h k (List.mem_cons_of_mem _ hk))]
              exact hz privCols hd
            rw [this, PrivateVariables.dot_zero]
          rw [hdot0, Bool.xor_false]
        · obtain ⟨y', hy'T, hy'g⟩ := hdone i hi_done
          refine ⟨Restriction.pull (PrivateVariables.liftSection v1) (Restriction.pull emb y'),
            ⟨Restriction.pull emb y', ⟨y', hy'T, rfl⟩, rfl⟩, fun d hd => ?_⟩
          exact hy'g (emb (d, v1 d)) hd
      have hdisj' : ∀ i ∈ r :: done, i ∉ rs := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi_done
        · exact hr_notin
        · exact fun h => hdisj i hi_done (List.mem_cons_of_mem _ h)
      obtain ⟨r2, T2, hr2, hT2_rest, hT2_done, pr2⟩ :=
        ih (r :: done) hnd_rs hdisj' hT1_rest hT1_rem hT1_done pr1
      refine ⟨r2, T2, by simp only [List.length_cons, Nat.succ_mul]; omega, hT2_rest, ?_, pr2⟩
      intro i hi
      apply hT2_done i
      simp only [List.mem_append, List.mem_cons] at hi ⊢
      rcases hi with (rfl | h1) | h2
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)
  have hp_in : Restriction.Program k
      (fun f : Signal D =>
        (∃ g, B g ∧ f = fun q => g q.1) ∨
        (∃ i ∈ List.finRange n, ∃ j ∈ privCols, f = fun q => q.2.1 i j) ∨
        (∃ j : Fin n, f = fun q => q.2.2 j))
      (sharedColBlockTargets c0 colU rest) := by
    have h1 := Restriction.programPull p id
      (C := fun f : Signal D =>
        (∃ g, B g ∧ f = fun q => g q.1) ∨
        (∃ i ∈ List.finRange n, ∃ j ∈ privCols, f = fun q => q.2.1 i j) ∨
        (∃ j : Fin n, f = fun q => q.2.2 j)) (by
        rintro f (⟨g, hg, rfl⟩ | ⟨i, j, hne, rfl⟩ | ⟨j, rfl⟩)
        · exact .base _ (Or.inl ⟨g, hg, rfl⟩)
        · exact .base _ (Or.inr (Or.inl ⟨i, List.mem_finRange i, j,
            List.mem_filter.mpr ⟨List.mem_finRange j, bne_iff_ne.mpr hne⟩, rfl⟩))
        · exact .base _ (Or.inr (Or.inr ⟨j, rfl⟩)))
    exact Restriction.decode h1 (fun f hf => .base f ⟨f, hf, rfl⟩)
  obtain ⟨r1, T1, hr1, hT1_rest, hT1_done, pr1⟩ := hStep1 (List.finRange n) []
    (List.nodup_finRange n) (fun _ h => by cases h)
    (fun g hg => Or.inl ⟨g, hg, rfl⟩)
    (fun i _ => Or.inr ⟨i, rfl⟩)
    (fun _ h => by cases h)
    hp_in
  rw [List.length_finRange] at hr1
  rw [List.append_nil] at hT1_done
  -- Step 2: Pull back `pr1` along the guard `x j := if j = c0 then b else false`!
  let guard : U × Bool → U × VecN n := fun q => (q.1, fun j => if j = c0 then q.2 else false)
  let Vcol : List (Signal U) := (List.finRange n).map (fun i u => colU u i)
  have hp_bit : Restriction.Program r1 (extBitInputs B) (extBitTargets rest Vcol) := by
    have hg := Restriction.programPull pr1 guard (C := extBitInputs B) (by
      rintro f (⟨g, hg, rfl⟩ | ⟨j, rfl⟩)
      · exact .base _ (Or.inl ⟨g, hg, rfl⟩)
      · by_cases hj : j = c0
        · subst hj; exact .base _ (Or.inr (funext fun q => by simp [Restriction.pull, guard]))
        · have hz : Restriction.pull guard (fun q : U × VecN n => q.2 j) = fun _ => false :=
            funext fun q => by simp [Restriction.pull, guard, hj]
          rw [hz]; exact .konst false)
    refine Restriction.decode hg ?_
    rintro f (⟨g, hg, rfl⟩ | ⟨fi, hfi, rfl⟩)
    · exact .base _ ⟨fun q => g q.1, hT1_rest g hg, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hfi
      obtain ⟨y', hy'T, hy'g⟩ := hT1_done i hi
      refine .base _ ⟨y', hy'T, funext fun q => ?_⟩
      have hguard : ∀ j ∈ privCols, (guard q).2 j = false := fun j hj => by
        have hne : j ≠ c0 := bne_iff_ne.mp (List.mem_filter.mp hj).2
        simp [guard, hne]
      have hval := hy'g (guard q) hguard
      simpa [Restriction.pull, guard] using hval.symm
  -- Step 3: Apply `peel_mul_bit` to peel the remaining `n` AND gates!
  obtain ⟨hle_bit, pr_final⟩ := peel_mul_bit (col_linIndepModConst colU hcolSurj) hp_bit
  have hVcol_len : Vcol.length = n := by simp [Vcol, List.length_finRange]
  rw [hVcol_len] at hle_bit pr_final
  have hnn : n * privCols.length + n = n * n := by
    have : n * (privCols.length + 1) = n * n := by rw [hpc_len]
    simpa [Nat.mul_succ] using this
  have hle : n * n ≤ k := by omega
  have heq : k - n * n = r1 - n := by omega
  exact ⟨hle, heq ▸ pr_final⟩

/-- Domain for `s` `n × n` matrix-vector products sharing column `c0 : Fin n`. -/
abbrev SharedColBatchDom (n : Nat) (s : Nat) := VecN n × (Fin s → MatN n × VecN n)

/-- Inputs for `SharedColBatchDom n s` WITH AN ARBITRARY BOOLEAN ORACLE of the shared column. -/
def sharedColBatchOracleInputs (n : Nat) (c0 : Fin n) (s : Nat) : Family (SharedColBatchDom n s) :=
  fun f =>
    (∃ φ : VecN n → Bool, f = fun d => φ d.1) ∨
    (∃ (t : Fin s) (i j : Fin n), j ≠ c0 ∧ f = fun d => (d.2 t).1 i j) ∨
    (∃ (t : Fin s) (j : Fin n), f = fun d => (d.2 t).2 j)

/-- Raw inputs (no oracle) for `SharedColBatchDom n s`. -/
def sharedColBatchRawInputs (n : Nat) (c0 : Fin n) (s : Nat) : Family (SharedColBatchDom n s) :=
  fun f =>
    (∃ i : Fin n, f = fun d => d.1 i) ∨
    (∃ (t : Fin s) (i j : Fin n), j ≠ c0 ∧ f = fun d => (d.2 t).1 i j) ∨
    (∃ (t : Fin s) (j : Fin n), f = fun d => (d.2 t).2 j)

/-- Outputs for `SharedColBatchDom n s`: `n * s` scalar entries of `(A_1 x_1, …, A_s x_s)`. -/
def sharedColBatchOutputs (n : Nat) (c0 : Fin n) (s : Nat) : Family (SharedColBatchDom n s) :=
  fun f => ∃ (t : Fin s) (i : Fin n),
    f = fun d => dotN n (fun j => if j = c0 then d.1 i else (d.2 t).1 i j) (d.2 t).2

/-- **General `n × n` Shared-Column Lower Bound (`general_shared_col_vec_batch_lower`):**
    For ALL `n ≥ 1`, `c0 : Fin n`, and `s ≥ 0`, computing `(A_1 x_1, …, A_s x_s)` with shared
    column `c0` requires at least `n² s` AND gates — even with an arbitrary Boolean oracle of
    the shared column! -/
theorem general_shared_col_vec_batch_lower (n : Nat) (c0 : Fin n) :
    ∀ (s k : Nat),
      Restriction.Program k (sharedColBatchOracleInputs n c0 s) (sharedColBatchOutputs n c0 s) →
      n * n * s ≤ k
  | 0, _, _ => Nat.zero_le _
  | s + 1, k, p => by
    let emb : SharedColBlockDom n (SharedColBatchDom n s) → SharedColBatchDom n (s + 1) :=
      fun ⟨u, A, x⟩ => (u.1, finSnoc u.2 (A, x))
    have hp : Restriction.Program k
        (sharedColBlockInputs c0 (sharedColBatchOracleInputs n c0 s))
        (sharedColBlockTargets c0 (fun u => u.1) (sharedColBatchOutputs n c0 s)) := by
      have hp1 := Restriction.programPull p emb
        (C := sharedColBlockInputs c0 (sharedColBatchOracleInputs n c0 s)) (by
          rintro f (⟨φ, rfl⟩ | ⟨t, i, j, hne, rfl⟩ | ⟨t, j, rfl⟩)
          · exact .base _ (Or.inl ⟨fun u => φ u.1, Or.inl ⟨φ, rfl⟩, rfl⟩)
          · refine Fin.lastCases ?_ ?_ t
            · exact .base _ (Or.inr (Or.inl ⟨i, j, hne, funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb, finSnoc]⟩))
            · intro t'
              exact .base _ (Or.inl ⟨fun u => (u.2 t').1 i j, Or.inr (Or.inl ⟨t', i, j, hne, rfl⟩),
                funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb, finSnoc]⟩)
          · refine Fin.lastCases ?_ ?_ t
            · exact .base _ (Or.inr (Or.inr ⟨j, funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb, finSnoc]⟩))
            · intro t'
              exact .base _ (Or.inl ⟨fun u => (u.2 t').2 j, Or.inr (Or.inr ⟨t', j, rfl⟩),
                funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb, finSnoc]⟩))
      refine Restriction.decode hp1 ?_
      rintro f (⟨_, ⟨t, i, rfl⟩, rfl⟩ | ⟨i, rfl⟩)
      · refine .base _ ⟨_, ⟨t.castSucc, i, rfl⟩, funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb, finSnoc]⟩
      · refine .base _ ⟨_, ⟨Fin.last s, i, rfl⟩, funext fun ⟨u, A, x⟩ => by simp [Restriction.pull, emb, finSnoc]⟩
    obtain ⟨hle, pr⟩ := peel_shared_col_n_block c0 (sharedColBatchOracleInputs n c0 s)
      (sharedColBatchOutputs n c0 s) (fun u => u.1)
      (fun v => ⟨(v, fun _ => (fun _ _ => false, fun _ => false)), rfl⟩) hp
    have ih := general_shared_col_vec_batch_lower n c0 s (k - n * n) pr
    rw [Nat.mul_succ]; omega

/-- Matching naive `n² s`-gate upper bound using raw inputs only (no oracle). -/
theorem general_shared_col_vec_batch_upper (n : Nat) (c0 : Fin n) (s : Nat) :
    Restriction.Program (n * n * s) (sharedColBatchRawInputs n c0 s) (sharedColBatchOutputs n c0 s) := by
  have hp := matVec_batch_upper n s (B := sharedColBatchRawInputs n c0 s)
    (fun t i j d => if j = c0 then d.1 i else (d.2 t).1 i j)
    (fun t j d => (d.2 t).2 j)
    (fun t i j => by
      by_cases hj : j = c0
      · subst hj; exact .base _ (Or.inl ⟨i, funext fun d => by simp⟩)
      · exact .base _ (Or.inr (Or.inl ⟨t, i, j, hj, funext fun d => by simp [hj]⟩)))
    (fun t j => .base _ (Or.inr (Or.inr ⟨t, j, rfl⟩)))
  refine Restriction.decode hp ?_
  rintro _ ⟨t, i, rfl⟩
  exact .base _ ⟨t, i, rfl⟩

/-- **Exact General `n × n` Shared-Column Direct-Sum Theorem (`MC = n² s`, ∀ `n ≥ 1, s ≥ 0`):** -/
theorem general_shared_col_vec_batch_exact (n : Nat) (c0 : Fin n) (s : Nat) :
    (∀ {k : Nat}, Restriction.Program k (sharedColBatchOracleInputs n c0 s)
      (sharedColBatchOutputs n c0 s) → n * n * s ≤ k) ∧
    Restriction.Program (n * n * s) (sharedColBatchRawInputs n c0 s) (sharedColBatchOutputs n c0 s) :=
  ⟨fun p => general_shared_col_vec_batch_lower n c0 s _ p, general_shared_col_vec_batch_upper n c0 s⟩

/-! ### 7. General `n × n` Single-Entry Exact Direct-Sum Theorem (`MC = n² s`, all `n ≥ 1, s ≥ 0`) -/

/-- Domain for `s` `n × n` matrix-vector products sharing a single entry `(r0, c0)`. -/
abbrev SingleEntryBatchDom (n : Nat) (s : Nat) := Bool × (Fin s → MatN n × VecN n)

/-- Inputs for `SingleEntryBatchDom n s` WITH AN ARBITRARY BOOLEAN ORACLE of the shared entry. -/
def singleEntryBatchOracleInputs (n : Nat) (r0 c0 : Fin n) (s : Nat) :
    Family (SingleEntryBatchDom n s) :=
  fun f =>
    (∃ φ : Bool → Bool, f = fun d => φ d.1) ∨
    (∃ (t : Fin s) (i j : Fin n), (i ≠ r0 ∨ j ≠ c0) ∧ f = fun d => (d.2 t).1 i j) ∨
    (∃ (t : Fin s) (j : Fin n), f = fun d => (d.2 t).2 j)

/-- Raw inputs (no oracle) for `SingleEntryBatchDom n s`. -/
def singleEntryBatchRawInputs (n : Nat) (r0 c0 : Fin n) (s : Nat) :
    Family (SingleEntryBatchDom n s) :=
  fun f =>
    (f = fun d => d.1) ∨
    (∃ (t : Fin s) (i j : Fin n), (i ≠ r0 ∨ j ≠ c0) ∧ f = fun d => (d.2 t).1 i j) ∨
    (∃ (t : Fin s) (j : Fin n), f = fun d => (d.2 t).2 j)

/-- Outputs for `SingleEntryBatchDom n s`: `n * s` scalar entries of `(A_1 x_1, …, A_s x_s)`. -/
def singleEntryBatchOutputs (n : Nat) (r0 c0 : Fin n) (s : Nat) :
    Family (SingleEntryBatchDom n s) :=
  fun f => ∃ (t : Fin s) (i : Fin n),
    f = fun d => dotN n (fun j => if i = r0 ∧ j = c0 then d.1 else (d.2 t).1 i j) (d.2 t).2

/-- **General `n × n` Single-Entry Lower Bound (`general_single_entry_vec_batch_lower`):**
    Immediate corollary of `general_shared_row_vec_batch_lower` by specializing row `r0` across
    all `s` blocks to be identical. Holds for ALL `n ≥ 1`, `(r0, c0)`, `s ≥ 0`, even with an
    arbitrary Boolean oracle of the shared entry! -/
theorem general_single_entry_vec_batch_lower (n : Nat) (r0 c0 : Fin n) (s k : Nat)
    (p : Restriction.Program k (singleEntryBatchOracleInputs n r0 c0 s)
      (singleEntryBatchOutputs n r0 c0 s)) :
    n * n * s ≤ k := by
  let emb : SharedRowBatchDom n s → SingleEntryBatchDom n s :=
    fun ⟨row, blocks⟩ =>
      (row c0, fun t => (fun i j => if i = r0 then row j else (blocks t).1 i j, (blocks t).2))
  have hp : Restriction.Program k (sharedRowBatchOracleInputs n r0 s)
      (sharedRowBatchOutputs n r0 s) := by
    have hp1 := Restriction.programPull p emb (C := sharedRowBatchOracleInputs n r0 s) (by
      rintro f (⟨φ, rfl⟩ | ⟨t, i, j, hne, rfl⟩ | ⟨t, j, rfl⟩)
      · exact .base _ (Or.inl ⟨fun row => φ (row c0), rfl⟩)
      · by_cases hi : i = r0
        · subst hi
          exact .base _ (Or.inl ⟨fun row => row j, funext fun ⟨row, blocks⟩ => by simp [Restriction.pull, emb]⟩)
        · exact .base _ (Or.inr (Or.inl ⟨t, i, j, hi, funext fun ⟨row, blocks⟩ => by simp [Restriction.pull, emb, hi]⟩))
      · exact .base _ (Or.inr (Or.inr ⟨t, j, rfl⟩)))
    refine Restriction.decode hp1 ?_
    rintro _ ⟨t, i, rfl⟩
    refine .base _ ⟨_, ⟨t, i, rfl⟩, funext fun ⟨row, blocks⟩ => ?_⟩
    simp only [Restriction.pull, emb]
    congr 1
    funext j
    by_cases hi : i = r0
    · by_cases hj : j = c0 <;> simp [hi, hj]
    · simp [hi]
  exact general_shared_row_vec_batch_lower n r0 s k hp

/-- Matching naive `n² s`-gate upper bound using raw inputs only (no oracle). -/
theorem general_single_entry_vec_batch_upper (n : Nat) (r0 c0 : Fin n) (s : Nat) :
    Restriction.Program (n * n * s) (singleEntryBatchRawInputs n r0 c0 s)
      (singleEntryBatchOutputs n r0 c0 s) := by
  have hp := matVec_batch_upper n s (B := singleEntryBatchRawInputs n r0 c0 s)
    (fun t i j d => if i = r0 ∧ j = c0 then d.1 else (d.2 t).1 i j)
    (fun t j d => (d.2 t).2 j)
    (fun t i j => by
      by_cases hrc : i = r0 ∧ j = c0
      · exact .base _ (Or.inl (funext fun d => by simp [hrc]))
      · have hor : i ≠ r0 ∨ j ≠ c0 := by
          by_cases hi : i = r0
          · exact Or.inr (fun hj => hrc ⟨hi, hj⟩)
          · exact Or.inl hi
        exact .base _ (Or.inr (Or.inl ⟨t, i, j, hor, funext fun d => by simp [hrc]⟩)))
    (fun t j => .base _ (Or.inr (Or.inr ⟨t, j, rfl⟩)))
  refine Restriction.decode hp ?_
  rintro _ ⟨t, i, rfl⟩
  exact .base _ ⟨t, i, rfl⟩

/-- **Exact General `n × n` Single-Entry Direct-Sum Theorem (`MC = n² s`, ∀ `n ≥ 1, s ≥ 0`):** -/
theorem general_single_entry_vec_batch_exact (n : Nat) (r0 c0 : Fin n) (s : Nat) :
    (∀ {k : Nat}, Restriction.Program k (singleEntryBatchOracleInputs n r0 c0 s)
      (singleEntryBatchOutputs n r0 c0 s) → n * n * s ≤ k) ∧
    Restriction.Program (n * n * s) (singleEntryBatchRawInputs n r0 c0 s)
      (singleEntryBatchOutputs n r0 c0 s) :=
  ⟨fun p => general_single_entry_vec_batch_lower n r0 c0 s _ p,
   general_single_entry_vec_batch_upper n r0 c0 s⟩

private theorem lift_raw_to_oracle {X : Type} {k : Nat} {Raw Ora T : Family X}
    (hsub : ∀ f, Raw f → Ora f) (p : Restriction.Program k Raw T) :
    Restriction.Program k Ora T := by
  have hp := Restriction.programPull p id (C := Ora) (fun f hf => .base f (hsub f hf))
  exact Restriction.decode hp (fun f hf => .base f ⟨f, hf, rfl⟩)

/-- Explicit raw-input AND oracle-input exactness (`MC = n² s`) for general `n × n` shared-row batches. -/
theorem general_shared_row_vec_batch_raw_and_oracle_exact (n : Nat) (r0 : Fin n) (s : Nat) :
    ((∀ {k : Nat}, Restriction.Program k (sharedRowBatchRawInputs n r0 s)
        (sharedRowBatchOutputs n r0 s) → n * n * s ≤ k) ∧
      Restriction.Program (n * n * s) (sharedRowBatchRawInputs n r0 s)
        (sharedRowBatchOutputs n r0 s)) ∧
    ((∀ {k : Nat}, Restriction.Program k (sharedRowBatchOracleInputs n r0 s)
        (sharedRowBatchOutputs n r0 s) → n * n * s ≤ k) ∧
      Restriction.Program (n * n * s) (sharedRowBatchOracleInputs n r0 s)
        (sharedRowBatchOutputs n r0 s)) := by
  have hsub : ∀ f, sharedRowBatchRawInputs n r0 s f → sharedRowBatchOracleInputs n r0 s f := by
    rintro f (⟨j, rfl⟩ | h | h)
    · exact Or.inl ⟨fun v => v j, rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  exact ⟨⟨fun p => general_shared_row_vec_batch_lower n r0 s _ (lift_raw_to_oracle hsub p),
          general_shared_row_vec_batch_upper n r0 s⟩,
         ⟨fun p => general_shared_row_vec_batch_lower n r0 s _ p,
          lift_raw_to_oracle hsub (general_shared_row_vec_batch_upper n r0 s)⟩⟩

/-- Explicit raw-input AND oracle-input exactness (`MC = n² s`) for general `n × n` shared-column batches. -/
theorem general_shared_col_vec_batch_raw_and_oracle_exact (n : Nat) (c0 : Fin n) (s : Nat) :
    ((∀ {k : Nat}, Restriction.Program k (sharedColBatchRawInputs n c0 s)
        (sharedColBatchOutputs n c0 s) → n * n * s ≤ k) ∧
      Restriction.Program (n * n * s) (sharedColBatchRawInputs n c0 s)
        (sharedColBatchOutputs n c0 s)) ∧
    ((∀ {k : Nat}, Restriction.Program k (sharedColBatchOracleInputs n c0 s)
        (sharedColBatchOutputs n c0 s) → n * n * s ≤ k) ∧
      Restriction.Program (n * n * s) (sharedColBatchOracleInputs n c0 s)
        (sharedColBatchOutputs n c0 s)) := by
  have hsub : ∀ f, sharedColBatchRawInputs n c0 s f → sharedColBatchOracleInputs n c0 s f := by
    rintro f (⟨i, rfl⟩ | h | h)
    · exact Or.inl ⟨fun v => v i, rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  exact ⟨⟨fun p => general_shared_col_vec_batch_lower n c0 s _ (lift_raw_to_oracle hsub p),
          general_shared_col_vec_batch_upper n c0 s⟩,
         ⟨fun p => general_shared_col_vec_batch_lower n c0 s _ p,
          lift_raw_to_oracle hsub (general_shared_col_vec_batch_upper n c0 s)⟩⟩

/-- Explicit raw-input AND oracle-input exactness (`MC = n² s`) for general `n × n` single-entry batches. -/
theorem general_single_entry_vec_batch_raw_and_oracle_exact (n : Nat) (r0 c0 : Fin n) (s : Nat) :
    ((∀ {k : Nat}, Restriction.Program k (singleEntryBatchRawInputs n r0 c0 s)
        (singleEntryBatchOutputs n r0 c0 s) → n * n * s ≤ k) ∧
      Restriction.Program (n * n * s) (singleEntryBatchRawInputs n r0 c0 s)
        (singleEntryBatchOutputs n r0 c0 s)) ∧
    ((∀ {k : Nat}, Restriction.Program k (singleEntryBatchOracleInputs n r0 c0 s)
        (singleEntryBatchOutputs n r0 c0 s) → n * n * s ≤ k) ∧
      Restriction.Program (n * n * s) (singleEntryBatchOracleInputs n r0 c0 s)
        (singleEntryBatchOutputs n r0 c0 s)) := by
  have hsub : ∀ f, singleEntryBatchRawInputs n r0 c0 s f → singleEntryBatchOracleInputs n r0 c0 s f := by
    rintro f (rfl | h | h)
    · exact Or.inl ⟨id, rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  exact ⟨⟨fun p => general_single_entry_vec_batch_lower n r0 c0 s _ (lift_raw_to_oracle hsub p),
          general_single_entry_vec_batch_upper n r0 c0 s⟩,
         ⟨fun p => general_single_entry_vec_batch_lower n r0 c0 s _ p,
          lift_raw_to_oracle hsub (general_single_entry_vec_batch_upper n r0 c0 s)⟩⟩

#print axioms drop_affine_relations
#print axioms peel_mul_bit
#print axioms eliminate_section_family
#print axioms peel_shared_row_n_block
#print axioms peel_shared_col_n_block
#print axioms general_shared_row_vec_batch_exact
#print axioms general_shared_col_vec_batch_exact
#print axioms general_single_entry_vec_batch_exact
#print axioms general_shared_row_vec_batch_raw_and_oracle_exact
#print axioms general_shared_col_vec_batch_raw_and_oracle_exact
#print axioms general_single_entry_vec_batch_raw_and_oracle_exact

end BeyondStrassen.GeneralNDirectSum
