import OptimalQuadraticPairLower
import ThreeByThreeLowerDecode
import ThreeByThreeLowerSymmetry

/-! # Surplus-1 Rigidity (`MC(f, g) ≥ r + 3` for All `r ≥ 9`) and Unconditional 3×3 Orbit Lifts

    100% pure-algebra, zero-search proof in Lean 4.36.0 kernel logic (zero `sorry`,
    zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

    1. **Finite Linear-Subspace & Alternating-Form Engine (`LinSub`, `ker_subadd`,
       `ker_even_codim`, `gauss_sum_sq_le_sub`, `peel_quad_shift`):**
       Subspace product-intersection inequality, symplectic even-codimension theorem
       (`|W| = 4^k · |ker_W(B)|`), affine-coset quadratic Gauss sums, and iterated
       `correlation_gate` peeling for low-dimensional nonlinear shifts `Ψ(t) = x₀ ⊕ A t ⊕ ∑ q_k u_k`.
    2. **Surplus-0 Two-Gate Tail & Redundant/Unused Gate Elimination (`surplus_zero_two_gate_tail`,
       `redundant_gate_contra`, `unused_zerofb_gate_contra`):**
       Any redundant or unused zero-feedback gate in an `(r + 1)`-gate prefix computing `h₀`
       reduces to `optimal_scalar_saturation` + 2-gate tail (`2^(4r) ≤ 2^(3r + 4)`), impossible
       for all `r ≥ 5`.
    3. **Chronological Greedy Basis & Exact Triangular Port Bijection (`chronological_greedy_basis`):**
       Every `(r + 1)`-gate prefix on `Vec (2 * r)` computing a nondegenerate quadratic form `h₀`
       admits a chronological greedy basis of `2r` raw linear rows leaving exactly two dependent
       rows `d₁ < d₂` in gates `p ≤ q`, inducing an exact nonlinear bijection `Ψ : Vec (2*r) → Vec (2*r)`.
    4. **Surplus-1 Feedback Rank-2 Collapse & `nonsingular_pair_lower_r_plus_3` (`∀ r ≥ 9`):**
       In both `p = q` and `p < q`, the 2nd-, 3rd-, and 4th-derivative equations force
       non-redundant circuits to have `N_p = 0` (when `p = q`) or `N_q = 0` (when `p < q`) and
       clean feedback span dimension `≤ 2`, yielding `r + 3 ≤ k` for every `r ≥ 9` and every
       nondegenerate quadratic triple `(f, g, f ⊕ g)` on `Vec (2 * r)`.
    5. **Concrete Unconditional 3×3 Orbit Lifts & Sharpness Controls:**
       - `pair_123_174_lower12`: unconditional `12 ≤ MC(q 123, q 174)` (orbit 191: `11 → 12`).
       - `gf8_triple_95_161_267_lower13`: unconditional `13 ≤ MC(q 95, q 161, q 267)` (orbit 419: `12 → 13`).
       - `pair_176_272_lower8` & `pair_176_272_upper9`: `8 ≤ MC(q 176, q 272) ≤ 9` (orbit 19: `7 → 8`).
       - `semisingular_pair_lower_r_plus_1` & `pair_92_140_lower10`: `10 ≤ MC(q 92, q 140)` (orbit 100: `9 → 10`).
       - `r4_nonsingular_pair_upper6`: explicit 6-gate circuit at `r = 4`, proving `r + 3` fails at `r = 4`. -/
namespace BeyondStrassen.SurplusOneRigidity

open Restriction
open CompatibleGlobalDualNorm
open OptimalQuadraticPairLower

local instance {m : Nat} : DecidableEq (Vec m) := vec_decEq

/-! ### 1. Finite Linear Subspaces `LinSub`, Alternating Forms, and Subspace Gauss Sums -/

/-- A linear subspace of `Vec m`, represented by a duplicate-free list closed under `vxor`. -/
structure LinSub (m : Nat) where
  vecs : List (Vec m)
  nodup : NoDup vecs
  zero_mem : vzero ∈ vecs
  xor_mem : ∀ u ∈ vecs, ∀ v ∈ vecs, vxor u v ∈ vecs

/-- An alternating bilinear form over `F_2` on `Vec m`. -/
structure IsAltBilin {m : Nat} (B : Vec m → Vec m → Bool) : Prop where
  linear_left : ∀ u1 u2 v, B (vxor u1 u2) v = xor (B u1 v) (B u2 v)
  symm : ∀ u v, B u v = B v u
  diag : ∀ u, B u u = false

theorem IsAltBilin.linear_right {m : Nat} {B : Vec m → Vec m → Bool} (hB : IsAltBilin B)
    (u v1 v2 : Vec m) : B u (vxor v1 v2) = xor (B u v1) (B u v2) := by
  rw [hB.symm, hB.linear_left, hB.symm v1 u, hB.symm v2 u]

theorem IsAltBilin.zero_left {m : Nat} {B : Vec m → Vec m → Bool} (hB : IsAltBilin B)
    (v : Vec m) : B vzero v = false := by
  have h := hB.linear_left vzero vzero v
  rw [vxor_self] at h
  cases hb : B vzero v <;> simp [hb] at h ⊢

theorem IsAltBilin.zero_right {m : Nat} {B : Vec m → Vec m → Bool} (hB : IsAltBilin B)
    (u : Vec m) : B u vzero = false := by
  rw [hB.symm]; exact hB.zero_left u

theorem polar_isAltBilin {m : Nat} {f : Vec m → Bool} (hf : IsQuadratic f) :
    IsAltBilin (polar f) :=
  ⟨hf.polar_linear_left, polar_symm f, polar_diag f⟩

theorem IsAltBilin.vscale_left {m : Nat} {B : Vec m → Vec m → Bool} (hB : IsAltBilin B)
    (b : Bool) (u v : Vec m) : B (vscale b u) v = (b && B u v) := by
  cases b
  · rw [vscale_false, hB.zero_left]; rfl
  · rw [vscale_true]; simp

theorem IsAltBilin.vxorFin_left {m n : Nat} {B : Vec m → Vec m → Bool} (hB : IsAltBilin B)
    (F : Fin n → Vec m) (v : Vec m) : B (vxorFin n F) v = xorFin n (fun i => B (F i) v) := by
  induction n with
  | zero =>
    have hz : vxorFin (m := m) 0 F = vzero := funext fun _ => rfl
    rw [hz, hB.zero_left]; rfl
  | succ n ih =>
    have hsplit : vxorFin (n + 1) F = vxor (vxorFin n (fun i => F i.castSucc)) (F ⟨n, Nat.lt_succ_self n⟩) :=
      funext fun j => by simp only [vxorFin, vxor, xorFin_last]
    rw [hsplit, hB.linear_left, ih, xorFin_last]

theorem IsAltBilin.expand {m : Nat} {B : Vec m → Vec m → Bool} (hB : IsAltBilin B) (x y : Vec m) :
    B x y = xorFin m (fun a => xorFin m (fun b => (x a && y b) && B (vbasis a) (vbasis b))) := by
  calc B x y
      = B (vxorFin m (fun a => vscale (x a) (vbasis a))) y := by rw [← vec_eq_vxorFin_vbasis x]
    _ = xorFin m (fun a => B (vscale (x a) (vbasis a)) y) := hB.vxorFin_left _ y
    _ = xorFin m (fun a => xorFin m (fun b => (x a && y b) && B (vbasis a) (vbasis b))) :=
      xorFin_congr fun a => by
        rw [hB.vscale_left]
        calc (x a && B (vbasis a) y)
            = (x a && B y (vbasis a)) := by rw [hB.symm]
          _ = (x a && B (vxorFin m (fun b => vscale (y b) (vbasis b))) (vbasis a)) := by rw [← vec_eq_vxorFin_vbasis y]
          _ = (x a && xorFin m (fun b => B (vscale (y b) (vbasis b)) (vbasis a))) := by rw [hB.vxorFin_left]
          _ = xorFin m (fun b => x a && B (vscale (y b) (vbasis b)) (vbasis a)) := by rw [← xorFin_and_left]
          _ = xorFin m (fun b => (x a && y b) && B (vbasis a) (vbasis b)) :=
            xorFin_congr fun b => by
              rw [hB.vscale_left, hB.symm (vbasis b) (vbasis a)]
              cases x a <;> cases y b <;> cases B (vbasis a) (vbasis b) <;> rfl

theorem vxor_inj_left {m : Nat} (a : Vec m) : ∀ x y : Vec m, vxor a x = vxor a y → x = y := by
  intro x y h
  have h1 : vxor a (vxor a x) = vxor a (vxor a y) := congrArg (vxor a) h
  simpa [← vxor_assoc, vxor_self, vxor_zero_left] using h1

theorem vxor_inj_right {m : Nat} (a : Vec m) : ∀ x y : Vec m, vxor x a = vxor y a → x = y := by
  intro x y h
  rw [vxor_comm x a, vxor_comm y a] at h
  exact vxor_inj_left a x y h

theorem vxor_cancel_left {m : Nat} (a b : Vec m) : vxor a (vxor a b) = b := by
  rw [← vxor_assoc, vxor_self, vxor_zero_left]

theorem vxor_cancel_right {m : Nat} (a b : Vec m) : vxor (vxor a b) b = a := by
  rw [vxor_assoc, vxor_self, vxor_zero_right]

def LinSub.all (m : Nat) : LinSub m where
  vecs := allVec m
  nodup := allVec_nodup m
  zero_mem := mem_allVec m vzero
  xor_mem := fun _ _ _ _ => mem_allVec m _

theorem LinSub.length_pos {m : Nat} (W : LinSub m) : 0 < W.vecs.length := by
  cases h : W.vecs with
  | nil => have := W.zero_mem; rw [h] at this; cases this
  | cons _ _ => simp

def LinSub.filterLinear {m : Nat} (W : LinSub m) (L : Vec m → Bool)
    (hL : ∀ u v, L (vxor u v) = xor (L u) (L v)) : LinSub m where
  vecs := W.vecs.filter (fun v => !L v)
  nodup := nodup_filter _ W.nodup
  zero_mem := by
    refine List.mem_filter.mpr ⟨W.zero_mem, ?_⟩
    have h0 := hL vzero vzero
    rw [vxor_self] at h0
    cases h : L vzero <;> simp [h] at h0 ⊢
  xor_mem := by
    intro u hu v hv
    have hu' := List.mem_filter.mp hu
    have hv' := List.mem_filter.mp hv
    refine List.mem_filter.mpr ⟨W.xor_mem u hu'.1 v hv'.1, ?_⟩
    have hlu : L u = false := by simpa using hu'.2
    have hlv : L v = false := by simpa using hv'.2
    simp [hL, hlu, hlv]

theorem filter_partition_length {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.length_cons] <;> omega

theorem LinSub.filterLinear_length_eq {m : Nat} (W : LinSub m) (L : Vec m → Bool)
    (hL : ∀ u v, L (vxor u v) = xor (L u) (L v))
    (hex : ∃ v0 ∈ W.vecs, L v0 = true) :
    W.vecs.length = 2 * (W.filterLinear L hL).vecs.length := by
  obtain ⟨v0, hv0W, hv0L⟩ := hex
  have hpart := filter_partition_length W.vecs L
  have h1 : (W.vecs.filter L).length ≤ (W.vecs.filter (fun v => !L v)).length := by
    have hmap := nodup_length_le
      (nodup_map (vxor_inj_right v0) (nodup_filter L W.nodup))
      (l2 := W.vecs.filter (fun v => !L v)) (fun y hy => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
        have hu' := List.mem_filter.mp hu
        refine List.mem_filter.mpr ⟨W.xor_mem u hu'.1 v0 hv0W, ?_⟩
        simp [hL, hu'.2, hv0L])
    simpa [List.length_map] using hmap
  have h2 : (W.vecs.filter (fun v => !L v)).length ≤ (W.vecs.filter L).length := by
    have hmap := nodup_length_le
      (nodup_map (vxor_inj_right v0) (nodup_filter (fun v => !L v) W.nodup))
      (l2 := W.vecs.filter L) (fun y hy => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
        have hu' := List.mem_filter.mp hu
        have hlu : L u = false := by simpa using hu'.2
        refine List.mem_filter.mpr ⟨W.xor_mem u hu'.1 v0 hv0W, ?_⟩
        simp [hL, hlu, hv0L])
    simpa [List.length_map] using hmap
  change W.vecs.length = 2 * (W.vecs.filter (fun v => !L v)).length
  omega

theorem LinSub.filterLinear_length_ge {m : Nat} (W : LinSub m) (L : Vec m → Bool)
    (hL : ∀ u v, L (vxor u v) = xor (L u) (L v)) :
    W.vecs.length ≤ 2 * (W.filterLinear L hL).vecs.length := by
  by_cases hex : ∃ v0 ∈ W.vecs, L v0 = true
  · have := W.filterLinear_length_eq L hL hex; omega
  · have hall : ∀ v ∈ W.vecs, L v = false := by
      intro v hv
      cases h : L v
      · rfl
      · exact False.elim (hex ⟨v, hv, h⟩)
    have heq : (W.filterLinear L hL).vecs = W.vecs := by
      apply List.filter_eq_self.mpr
      intro v hv; simp [hall v hv]
    rw [heq]; omega

def LinSub.inter {m : Nat} (W1 W2 : LinSub m) : LinSub m where
  vecs := W1.vecs.filter (fun v => decide (v ∈ W2.vecs))
  nodup := nodup_filter _ W1.nodup
  zero_mem := List.mem_filter.mpr ⟨W1.zero_mem, decide_eq_true W2.zero_mem⟩
  xor_mem := by
    intro u hu v hv
    have hu' := List.mem_filter.mp hu
    have hv' := List.mem_filter.mp hv
    exact List.mem_filter.mpr ⟨W1.xor_mem u hu'.1 v hv'.1,
      decide_eq_true (W2.xor_mem u (of_decide_eq_true hu'.2) v (of_decide_eq_true hv'.2))⟩

private theorem list_sum_nat_le {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ a ∈ l, f a ≤ c) : (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h a (.head _)
    have has := ih (fun x hx => h x (.tail _ hx))
    omega

private theorem list_sum_nat_swap {α β : Type} (la : List α) (lb : List β) (F : α → β → Nat) :
    (la.map (fun a => (lb.map (fun b => F a b)).sum)).sum =
    (lb.map (fun b => (la.map (fun a => F a b)).sum)).sum := by
  induction la with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction lb with
    | nil => rfl
    | cons b bs ihb => simp only [List.map_cons, List.sum_cons, ← ihb]; rfl
  | cons a as iha =>
    simp only [List.map_cons, List.sum_cons, iha]
    clear iha
    induction lb with
    | nil => rfl
    | cons b bs ihb => simp only [List.map_cons, List.sum_cons] at ihb ⊢; omega

private theorem filter_length_eq_sum_indicator {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map (fun a => if p a then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem sum_indicator_eq_one_of_mem {α : Type} [DecidableEq α] {l : List α}
    (hnd : NoDup l) {x : α} (hx : x ∈ l) :
    (l.map (fun a => if decide (a = x) then 1 else 0)).sum = 1 := by
  induction hnd with
  | nil => cases hx
  | @cons y ys hy _ ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · have h0 : (ys.map (fun a => if decide (a = x) then 1 else 0)).sum = 0 := by
        have hle := list_sum_nat_le ys (fun a => if decide (a = x) then 1 else 0) 0 (fun a ha => by
          have hne : a ≠ x := fun heq => hy (heq ▸ ha)
          simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, Nat.le_refl])
        omega
      rw [h0]; simp
    · have hne : y ≠ x := fun heq => hy (heq ▸ htl)
      simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, ih htl, Nat.zero_add]

/-- **Subspace Product-Intersection Inequality (`LinSub.mul_le_inter`):**
    If `W1, W2 ⊆ W` are linear subspaces of `Vec m`, then `|W1| · |W2| ≤ |W| · |W1 ∩ W2|`. -/
theorem LinSub.mul_le_inter {m : Nat} (W W1 W2 : LinSub m)
    (h1 : ∀ u ∈ W1.vecs, u ∈ W.vecs) (h2 : ∀ v ∈ W2.vecs, v ∈ W.vecs) :
    W1.vecs.length * W2.vecs.length ≤ W.vecs.length * (W1.inter W2).vecs.length := by
  -- Double count pairs `(u, v) ∈ W1 × W2` by their sum `w = vxor u v ∈ W`!
  have hcount :
      W1.vecs.length * W2.vecs.length =
      (W.vecs.map (fun w =>
        (W1.vecs.map (fun u =>
          (W2.vecs.map (fun v => if decide (vxor u v = w) then 1 else 0)).sum)).sum)).sum := by
    rw [list_sum_nat_swap W.vecs W1.vecs]
    have hinner : ∀ u ∈ W1.vecs,
        (W.vecs.map (fun w => (W2.vecs.map (fun v => if decide (vxor u v = w) then 1 else 0)).sum)).sum =
        W2.vecs.length := by
      intro u hu
      rw [list_sum_nat_swap W.vecs W2.vecs]
      have h1v : ∀ v ∈ W2.vecs,
          (W.vecs.map (fun w => if decide (vxor u v = w) then 1 else 0)).sum = 1 := by
        intro v hv
        have hmem : vxor u v ∈ W.vecs := W.xor_mem u (h1 u hu) v (h2 v hv)
        have heq := sum_indicator_eq_one_of_mem W.nodup hmem
        suffices hs : (W.vecs.map (fun w => if decide (vxor u v = w) then 1 else 0)).sum =
            (W.vecs.map (fun a => if decide (a = vxor u v) then 1 else 0)).sum by omega
        congr 1; apply List.map_congr_left; intro w _
        by_cases h : vxor u v = w
        · simp only [decide_eq_true h, decide_eq_true h.symm]
        · have h' : w ≠ vxor u v := fun e => h e.symm
          simp only [decide_eq_false h, decide_eq_false h']
      have hsum : ∀ (L : List (Vec m)), (∀ v ∈ L, (W.vecs.map (fun w => if decide (vxor u v = w) then 1 else 0)).sum = 1) →
          (L.map (fun v => (W.vecs.map (fun w => if decide (vxor u v = w) then 1 else 0)).sum)).sum = L.length := by
        intro L hL; induction L with
        | nil => rfl
        | cons x xs ihL =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, hL x (.head _),
            ihL (fun y hy => hL y (.tail _ hy))]
          omega
      exact hsum W2.vecs h1v
    have hsum1 : ∀ (L : List (Vec m)), (∀ u ∈ L,
        (W.vecs.map (fun w => (W2.vecs.map (fun v => if decide (vxor u v = w) then 1 else 0)).sum)).sum = W2.vecs.length) →
        (L.map (fun u => (W.vecs.map (fun w => (W2.vecs.map (fun v => if decide (vxor u v = w) then 1 else 0)).sum)).sum)).sum =
        L.length * W2.vecs.length := by
      intro L hL; induction L with
      | nil => simp
      | cons x xs ihL =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, hL x (.head _),
          ihL (fun y hy => hL y (.tail _ hy))]
        omega
    exact (hsum1 W1.vecs hinner).symm
  rw [hcount]
  refine list_sum_nat_le W.vecs _ (W1.inter W2).vecs.length (fun w _ => ?_)
  -- For fixed `w`, each `u ∈ W1` has at most 1 `v ∈ W2` with `vxor u v = w`, namely `v = vxor u w`!
  have hfiber :
      (W1.vecs.map (fun u => (W2.vecs.map (fun v => if decide (vxor u v = w) then 1 else 0)).sum)).sum =
      (W1.vecs.filter (fun u => decide (vxor u w ∈ W2.vecs))).length := by
    rw [filter_length_eq_sum_indicator]
    congr 1; apply List.map_congr_left; intro u _
    by_cases hm : vxor u w ∈ W2.vecs
    · simp only [decide_eq_true hm, ↓reduceIte]
      have h1 := sum_indicator_eq_one_of_mem W2.nodup hm
      suffices hs : (W2.vecs.map (fun v => if decide (vxor u v = w) then 1 else 0)).sum =
          (W2.vecs.map (fun a => if decide (a = vxor u w) then 1 else 0)).sum by omega
      congr 1; apply List.map_congr_left; intro v _
      have hiff : vxor u v = w ↔ v = vxor u w := by
        constructor
        · intro he; rw [← he, vxor_cancel_left]
        · rintro rfl; exact vxor_cancel_left u w
      by_cases hv : v = vxor u w
      · simp only [decide_eq_true hv, decide_eq_true (hiff.mpr hv)]
      · have hv' : vxor u v ≠ w := fun he => hv (hiff.mp he)
        simp only [decide_eq_false hv, decide_eq_false hv']
    · simp only [decide_eq_false hm, Bool.false_eq_true, ↓reduceIte]
      have hle := list_sum_nat_le W2.vecs (fun v => if decide (vxor u v = w) then 1 else 0) 0 (fun v hv => by
        have hne : vxor u v ≠ w := fun he => hm (by rw [← he, vxor_cancel_left]; exact hv)
        simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, Nat.le_refl])
      omega
  rw [hfiber]
  let F := W1.vecs.filter (fun u => decide (vxor u w ∈ W2.vecs))
  change F.length ≤ (W1.inter W2).vecs.length
  cases hF : F with
  | nil => simp
  | cons u0 rest =>
    have hu0 : u0 ∈ F := by rw [hF]; exact .head _
    have hu0_1 : u0 ∈ W1.vecs := (List.mem_filter.mp hu0).1
    have hu0_2 : vxor u0 w ∈ W2.vecs := of_decide_eq_true (List.mem_filter.mp hu0).2
    have hmap := nodup_length_le
      (nodup_map (vxor_inj_left u0) (nodup_filter _ W1.nodup))
      (l2 := (W1.inter W2).vecs) (fun z hz => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
        have hu1 : u ∈ W1.vecs := (List.mem_filter.mp hu).1
        have hu2 : vxor u w ∈ W2.vecs := of_decide_eq_true (List.mem_filter.mp hu).2
        refine List.mem_filter.mpr ⟨W1.xor_mem u0 hu0_1 u hu1, decide_eq_true ?_⟩
        have heq : vxor u0 u = vxor (vxor u0 w) (vxor u w) := by
          funext i; simp only [vxor]
          cases u0 i <;> cases u i <;> cases w i <;> rfl
        rw [heq]
        exact W2.xor_mem _ hu0_2 _ hu2)
    have hlenF : F.length = (u0 :: rest).length := congrArg List.length hF
    rw [← hlenF]
    simpa only [F, List.length_map] using hmap

/-- Kernel of an alternating bilinear form `B` restricted to a linear subspace `W`. -/
def LinSub.ker {m : Nat} (W : LinSub m) (B : Vec m → Vec m → Bool) (hB : IsAltBilin B) : LinSub m where
  vecs := W.vecs.filter (fun y => W.vecs.all (fun x => !B x y))
  nodup := nodup_filter _ W.nodup
  zero_mem := by
    refine List.mem_filter.mpr ⟨W.zero_mem, List.all_eq_true.mpr fun x _ => ?_⟩
    simp [hB.zero_right]
  xor_mem := by
    intro u hu v hv
    have hu' := List.mem_filter.mp hu
    have hv' := List.mem_filter.mp hv
    refine List.mem_filter.mpr ⟨W.xor_mem u hu'.1 v hv'.1, List.all_eq_true.mpr fun x hx => ?_⟩
    have hxu : B x u = false := by simpa using List.all_eq_true.mp hu'.2 x hx
    have hxv : B x v = false := by simpa using List.all_eq_true.mp hv'.2 x hx
    simp [hB.linear_right, hxu, hxv]

theorem LinSub.mem_ker_iff {m : Nat} (W : LinSub m) (B : Vec m → Vec m → Bool) (hB : IsAltBilin B)
    (y : Vec m) :
    y ∈ (W.ker B hB).vecs ↔ y ∈ W.vecs ∧ ∀ x ∈ W.vecs, B x y = false := by
  simp only [LinSub.ker, List.mem_filter, List.all_eq_true, Bool.not_eq_true']

/-- **Kernel Subadditivity (`LinSub.ker_subadd`):**
    If `B1 = xor B2 B3` on `W`, then `|ker_W(B2)| · |ker_W(B3)| ≤ |W| · |ker_W(B1)|`. -/
theorem LinSub.ker_subadd {m : Nat} (W : LinSub m)
    (B1 B2 B3 : Vec m → Vec m → Bool)
    (h1 : IsAltBilin B1) (h2 : IsAltBilin B2) (h3 : IsAltBilin B3)
    (hsum : ∀ x ∈ W.vecs, ∀ y ∈ W.vecs, B1 x y = xor (B2 x y) (B3 x y)) :
    (W.ker B2 h2).vecs.length * (W.ker B3 h3).vecs.length ≤
      W.vecs.length * (W.ker B1 h1).vecs.length := by
  have hmul := W.mul_le_inter (W.ker B2 h2) (W.ker B3 h3)
    (fun u hu => ((W.mem_ker_iff B2 h2 u).mp hu).1)
    (fun v hv => ((W.mem_ker_iff B3 h3 v).mp hv).1)
  have hsub : ((W.ker B2 h2).inter (W.ker B3 h3)).vecs.length ≤ (W.ker B1 h1).vecs.length := by
    refine nodup_length_le ((W.ker B2 h2).inter (W.ker B3 h3)).nodup (fun y hy => ?_)
    have hy' := List.mem_filter.mp hy
    have hy2 := (W.mem_ker_iff B2 h2 y).mp hy'.1
    have hy3 := (W.mem_ker_iff B3 h3 y).mp (of_decide_eq_true hy'.2)
    refine (W.mem_ker_iff B1 h1 y).mpr ⟨hy2.1, fun x hx => ?_⟩
    rw [hsum x hx y hy2.1, hy2.2 x hx, hy3.2 x hx]; rfl
  have hle := Nat.mul_le_mul_left W.vecs.length hsub
  omega

/-- Restricting an alternating form to a codimension-1 subspace increases kernel size by at most 2×. -/
theorem LinSub.ker_filter_le {m : Nat} (W : LinSub m) (L : Vec m → Bool)
    (hL : ∀ u v, L (vxor u v) = xor (L u) (L v))
    (B : Vec m → Vec m → Bool) (hB : IsAltBilin B) :
    ((W.filterLinear L hL).ker B hB).vecs.length ≤ 2 * (W.ker B hB).vecs.length := by
  let W' := W.filterLinear L hL
  by_cases hex : ∃ w0 ∈ W.vecs, L w0 = true
  · obtain ⟨w0, hw0W, hw0L⟩ := hex
    let K' := W'.ker B hB
    let K0 := K'.filterLinear (fun y => B w0 y) (fun u v => hB.linear_right w0 u v)
    have hge := K'.filterLinear_length_ge (fun y => B w0 y) (fun u v => hB.linear_right w0 u v)
    have hsub : K0.vecs.length ≤ (W.ker B hB).vecs.length := by
      refine nodup_length_le K0.nodup (fun y hy => ?_)
      have hy' := List.mem_filter.mp hy
      have hyK := (W'.mem_ker_iff B hB y).mp hy'.1
      have hyW : y ∈ W.vecs := (List.mem_filter.mp hyK.1).1
      have hbw0 : B w0 y = false := by simpa using hy'.2
      refine (W.mem_ker_iff B hB y).mpr ⟨hyW, fun x hx => ?_⟩
      cases hlx : L x
      · exact hyK.2 x (List.mem_filter.mpr ⟨hx, by simp [hlx]⟩)
      · have hx' : vxor x w0 ∈ W'.vecs :=
          List.mem_filter.mpr ⟨W.xor_mem x hx w0 hw0W, by simp [hL, hlx, hw0L]⟩
        have h0 := hyK.2 (vxor x w0) hx'
        rw [hB.linear_left, hbw0, Bool.xor_false] at h0
        exact h0
    dsimp only [K0, K', W'] at hge hsub
    omega
  · have hsub : (W'.ker B hB).vecs.length ≤ (W.ker B hB).vecs.length := by
      refine nodup_length_le (W'.ker B hB).nodup (fun y hy => ?_)
      have hyK := (W'.mem_ker_iff B hB y).mp hy
      have hyW : y ∈ W.vecs := (List.mem_filter.mp hyK.1).1
      refine (W.mem_ker_iff B hB y).mpr ⟨hyW, fun x hx => ?_⟩
      have hlx : L x = false := by
        cases h : L x
        · rfl
        · exact False.elim (hex ⟨x, hx, h⟩)
      exact hyK.2 x (List.mem_filter.mpr ⟨hx, by simp [hlx]⟩)
    dsimp only [W'] at hsub
    omega

/-- **Symplectic Even-Codimension Theorem (`LinSub.ker_even_codim`):**
    For EVERY alternating bilinear form `B` on EVERY linear subspace `W`,
    `|W| = 4^k · |ker_W(B)|` for some `k : Nat`! -/
theorem LinSub.ker_even_codim {m : Nat} (W : LinSub m) (B : Vec m → Vec m → Bool)
    (hB : IsAltBilin B) :
    ∃ k : Nat, W.vecs.length = 4 ^ k * (W.ker B hB).vecs.length := by
  suffices hgen : ∀ n (W : LinSub m), W.vecs.length ≤ n →
      ∃ k : Nat, W.vecs.length = 4 ^ k * (W.ker B hB).vecs.length from
    hgen W.vecs.length W (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro W hW; have := W.length_pos; omega
  | succ n ih =>
    intro W hW
    by_cases hall : ∀ u ∈ W.vecs, ∀ v ∈ W.vecs, B u v = false
    · refine ⟨0, ?_⟩
      have heq : (W.ker B hB).vecs = W.vecs := by
        apply List.filter_eq_self.mpr
        intro y hy
        exact List.all_eq_true.mpr fun x hx => by simp [hall x hx y hy]
      rw [heq]; simp
    · -- Find `u, v ∈ W` with `B u v = true` (classically!)
      have hex : ∃ u ∈ W.vecs, ∃ v ∈ W.vecs, B u v = true := by
        refine Classical.byContradiction fun hno => ?_
        apply hall; intro u hu v hv
        cases hb : B u v
        · rfl
        · exact False.elim (hno ⟨u, hu, v, hv, hb⟩)
      obtain ⟨u, hu, v, hv, huv⟩ := hex
      let W1 := W.filterLinear (fun x => B x u) (fun a b => hB.linear_left a b u)
      let W2 := W1.filterLinear (fun x => B x v) (fun a b => hB.linear_left a b v)
      have hlen1 : W.vecs.length = 2 * W1.vecs.length :=
        W.filterLinear_length_eq _ _ ⟨v, hv, by rw [hB.symm]; exact huv⟩
      have hu1 : u ∈ W1.vecs := List.mem_filter.mpr ⟨hu, by simp [hB.diag]⟩
      have hlen2 : W1.vecs.length = 2 * W2.vecs.length :=
        W1.filterLinear_length_eq _ _ ⟨u, hu1, huv⟩
      have hpos2 := W2.length_pos
      have hlt2 : W2.vecs.length ≤ n := by omega
      obtain ⟨k', hk'⟩ := ih W2 hlt2
      -- Show `W2.ker B` and `W.ker B` have the exact same elements!
      have hker_eq : (W2.ker B hB).vecs.length = (W.ker B hB).vecs.length := by
        have h1 : (W2.ker B hB).vecs.length ≤ (W.ker B hB).vecs.length := by
          refine nodup_length_le (W2.ker B hB).nodup (fun y hy => ?_)
          have hy2 := (W2.mem_ker_iff B hB y).mp hy
          have hy1 := List.mem_filter.mp hy2.1
          have hy0 := List.mem_filter.mp hy1.1
          have hyW : y ∈ W.vecs := hy0.1
          have hbu : B y u = false := by simpa using hy0.2
          have hbv : B y v = false := by simpa using hy1.2
          refine (W.mem_ker_iff B hB y).mpr ⟨hyW, fun x hx => ?_⟩
          let x' := vxor x (vxor (vscale (B x v) u) (vscale (B x u) v))
          have hx'W : x' ∈ W.vecs := by
            have ha : vscale (B x v) u ∈ W.vecs := by
              cases B x v
              · rw [vscale_false]; exact W.zero_mem
              · rw [vscale_true]; exact hu
            have hb : vscale (B x u) v ∈ W.vecs := by
              cases B x u
              · rw [vscale_false]; exact W.zero_mem
              · rw [vscale_true]; exact hv
            exact W.xor_mem x hx _ (W.xor_mem _ ha _ hb)
          have hBsc : ∀ b a c, B (vscale b a) c = (b && B a c) := fun b a c => by
            cases b
            · rw [vscale_false, hB.zero_left]; rfl
            · rw [vscale_true]; simp
          have hx'u : B x' u = false := by
            simp only [x', hB.linear_left, hBsc, hB.diag, hB.symm v u, huv]
            cases B x u <;> cases B x v <;> rfl
          have hx'v : B x' v = false := by
            simp only [x', hB.linear_left, hBsc, hB.diag, huv]
            cases B x u <;> cases B x v <;> rfl
          have hx'2 : x' ∈ W2.vecs :=
            List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hx'W, by simp [hx'u]⟩, by simp [hx'v]⟩
          have h0 := hy2.2 x' hx'2
          simp only [x', hB.linear_left, hBsc, hB.symm u y, hbu, hB.symm v y, hbv,
            Bool.and_false, Bool.xor_false] at h0
          exact h0
        have h2 : (W.ker B hB).vecs.length ≤ (W2.ker B hB).vecs.length := by
          refine nodup_length_le (W.ker B hB).nodup (fun y hy => ?_)
          have hyW := (W.mem_ker_iff B hB y).mp hy
          have hyu : B y u = false := by rw [hB.symm]; exact hyW.2 u hu
          have hyv : B y v = false := by rw [hB.symm]; exact hyW.2 v hv
          have hy2 : y ∈ W2.vecs :=
            List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hyW.1, by simp [hyu]⟩, by simp [hyv]⟩
          refine (W2.mem_ker_iff B hB y).mpr ⟨hy2, fun x hx => ?_⟩
          exact hyW.2 x (List.mem_filter.mp (List.mem_filter.mp hx).1).1
        omega
      refine ⟨k' + 1, ?_⟩
      rw [hlen1, hlen2, hk', hker_eq, Nat.pow_succ]
      calc 2 * (2 * (4 ^ k' * (W.ker B hB).vecs.length))
          = (2 * 2) * (4 ^ k' * (W.ker B hB).vecs.length) := by rw [Nat.mul_assoc]
        _ = 4 * (4 ^ k' * (W.ker B hB).vecs.length) := rfl
        _ = 4 ^ k' * 4 * (W.ker B hB).vecs.length := by rw [← Nat.mul_assoc, Nat.mul_comm 4 (4 ^ k')]

/-- Bijection invariance of `charSum` over duplicate-free lists of equal length. -/
theorem charSum_bij {m : Nat} {l1 l2 : List (Vec m)} {g : Vec m → Vec m}
    (h1 : NoDup l1) (h2 : NoDup l2)
    (hinj : ∀ x ∈ l1, ∀ y ∈ l1, g x = g y → x = y)
    (hmap : ∀ x ∈ l1, g x ∈ l2)
    (hlen : l1.length = l2.length)
    (f : Vec m → Bool) :
    charSum l1 (fun x => f (g x)) = charSum l2 f := by
  have hperm : ∀ (A B : List (Vec m)), NoDup A → NoDup B →
      (∀ x ∈ A, x ∈ B) → A.length = B.length → charSum A f = charSum B f := by
    intro A
    induction A with
    | nil =>
      intro B _ _ _ hl
      cases B with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons a as ih =>
      intro B hA hB hsub hl
      cases hA with
      | cons ha hnd_as =>
        have ham : a ∈ B := hsub a (.head _)
        -- Split B around `a` via `B.erase a`
        have her : ∀ (L : List (Vec m)), a ∈ L →
            charSum L f = character (f a) + charSum (L.erase a) f := by
          intro L hL
          induction L with
          | nil => cases hL
          | cons b bs ihL =>
            simp only [List.erase_cons, charSum, List.map_cons, List.sum_cons]
            by_cases hba : b = a
            · subst hba; simp
            · have hbf : (b == a) = false := beq_false_of_ne hba
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hL with rfl | htl
              · exact absurd rfl hba
              · have := ihL htl; simp only [charSum] at this; omega
        have hnd_er : ∀ (L : List (Vec m)), NoDup L → NoDup (L.erase a) := by
          intro L hL
          induction hL with
          | nil => exact .nil
          | @cons b bs hb _ ihL =>
            simp only [List.erase_cons]
            by_cases hba : b = a
            · subst hba; simpa using ‹NoDup bs›
            · have hbf : (b == a) = false := beq_false_of_ne hba
              simp only [hbf, Bool.false_eq_true, ↓reduceIte]
              refine .cons (fun hm => hb ?_) ihL
              exact List.mem_of_mem_erase hm
        have hlen_er : ∀ (L : List (Vec m)), a ∈ L → (L.erase a).length + 1 = L.length := by
          intro L hL
          induction L with
          | nil => cases hL
          | cons b bs ihL =>
            simp only [List.erase_cons]
            by_cases hba : b = a
            · subst hba; simp
            · have hbf : (b == a) = false := beq_false_of_ne hba
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
              rcases List.mem_cons.mp hL with rfl | htl
              · exact absurd rfl hba
              · have := ihL htl; omega
        have hmem_er : ∀ (L : List (Vec m)) (x : Vec m), x ∈ L → x ≠ a → x ∈ L.erase a := by
          intro L x hx hne
          induction L with
          | nil => cases hx
          | cons b bs ihL =>
            simp only [List.erase_cons]
            by_cases hba : b = a
            · subst hba; simp only [beq_self_eq_true, ↓reduceIte]
              rcases List.mem_cons.mp hx with rfl | htl
              · exact absurd rfl hne
              · exact htl
            · have hbf : (b == a) = false := beq_false_of_ne hba
              simp only [hbf, Bool.false_eq_true, ↓reduceIte]
              rcases List.mem_cons.mp hx with rfl | htl
              · exact .head _
              · exact .tail _ (ihL htl)
        rw [her B ham]
        have htail := ih (B.erase a) hnd_as (hnd_er B hB)
          (fun x hx => hmem_er B x (hsub x (.tail _ hx)) (fun heq => ha (heq ▸ hx)))
          (by have := hlen_er B ham; simp only [List.length_cons] at hl; omega)
        simp only [charSum, List.map_cons, List.sum_cons] at htail ⊢
        omega
  have hnd_map : NoDup (l1.map g) := by
    have haux : ∀ (L : List (Vec m)), NoDup L → (∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y) → NoDup (L.map g) := by
      intro L hL hi
      induction hL with
      | nil => exact .nil
      | @cons a as ha _ ihL =>
        refine .cons (fun hm => ?_) (ihL (fun x hx y hy => hi x (.tail _ hx) y (.tail _ hy)))
        obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
        have := hi x (.tail _ hx) a (.head _) heq
        subst this; exact ha hx
    exact haux l1 h1 hinj
  rw [← charSum_map l1 g f]
  exact hperm (l1.map g) l2 hnd_map h2
    (fun y hy => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact hmap x hx)
    (by simp [hlen])

theorem LinSub.charSum_translate {m : Nat} (W : LinSub m) (y : Vec m) (hy : y ∈ W.vecs)
    (f : Vec m → Bool) :
    charSum W.vecs (fun x => f (vxor x y)) = charSum W.vecs f :=
  charSum_bij W.nodup W.nodup (fun a _ b _ h => vxor_inj_right y a b h)
    (fun x hx => W.xor_mem x hx y hy) rfl f

private theorem list_sum_int_mul_left (c : Int) (l : List Int) :
    (l.map (fun a => c * a)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem list_sum_int_mul_right (l : List Int) (c : Int) :
    (l.map (fun a => a * c)).sum = l.sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

private theorem list_sum_int_swap {α β : Type} (la : List α) (lb : List β) (F : α → β → Int) :
    (la.map (fun a => (lb.map (fun b => F a b)).sum)).sum =
    (lb.map (fun b => (la.map (fun a => F a b)).sum)).sum := by
  induction la with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction lb with
    | nil => rfl
    | cons b bs ihb => simp only [List.map_cons, List.sum_cons, ← ihb]; rfl
  | cons a as iha =>
    simp only [List.map_cons, List.sum_cons, iha]
    clear iha
    induction lb with
    | nil => rfl
    | cons b bs ihb => simp only [List.map_cons, List.sum_cons] at ihb ⊢; omega

/-- **Subspace / Affine-Coset Quadratic Gauss-Sum Bound (`LinSub.gauss_sum_sq_le`):**
    For any linear subspace `W`, shift `x0`, and quadratic `R : Vec m → Bool`,
    `(∑_{x ∈ W} (-1)^(R (x0 ⊕ x)))^2 ≤ |W| · |ker_W(B_R)|`! -/
theorem LinSub.gauss_sum_sq_le {m : Nat} (W : LinSub m) (x0 : Vec m)
    {R : Vec m → Bool} (hR : IsQuadratic R) :
    charSum W.vecs (fun x => R (vxor x0 x)) * charSum W.vecs (fun x => R (vxor x0 x)) ≤
      (W.vecs.length : Int) * ((W.ker (polar R) (polar_isAltBilin hR)).vecs.length : Int) := by
  let R' : Vec m → Bool := fun x => R (vxor x0 x)
  have hpol_eq : ∀ u v, polar R' u v = polar R u v := fun u v => by
    have h1 := quad_2deriv hR x0 u v
    simpa only [R', polar, vxor_zero_right] using h1
  have hR' : IsQuadratic R' := ⟨fun u1 u2 v => by
    rw [hpol_eq, hpol_eq, hpol_eq]; exact hR.polar_linear_left u1 u2 v⟩
  have hsq : charSum W.vecs R' * charSum W.vecs R' =
      (W.vecs.map (fun y =>
        character (xor (R' y) (R' vzero)) * charSum W.vecs (fun x => polar R x y))).sum := by
    have h1 : charSum W.vecs R' * charSum W.vecs R' =
        (W.vecs.map (fun x => character (R' x) * charSum W.vecs R')).sum := by
      change (W.vecs.map (fun x => character (R' x))).sum * charSum W.vecs R' = _
      rw [← list_sum_int_mul_right, List.map_map]; rfl
    rw [h1]
    have h2 : (W.vecs.map (fun x => character (R' x) * charSum W.vecs R')).sum =
        (W.vecs.map (fun x => (W.vecs.map (fun y => character (R' x) * character (R' (vxor x y)))).sum)).sum := by
      congr 1; apply List.map_congr_left; intro x hx
      rw [← W.charSum_translate x hx R']
      have hcomm : charSum W.vecs (fun y => R' (vxor y x)) = charSum W.vecs (fun y => R' (vxor x y)) :=
        charSum_congr _ fun y => by rw [vxor_comm]
      rw [hcomm, charSum, ← list_sum_int_mul_left, List.map_map]; rfl
    rw [h2, list_sum_int_swap]
    congr 1; apply List.map_congr_left; intro y _
    have hterm : ∀ x, character (R' x) * character (R' (vxor x y)) =
        character (xor (R' y) (R' vzero)) * character (polar R x y) := fun x => by
      rw [← character_xor, ← character_xor, ← hpol_eq x y, quad_eval_xor R' x y]
      generalize R' x = a; generalize R' y = b; generalize R' vzero = c; generalize polar R' x y = p
      cases a <;> cases b <;> cases c <;> cases p <;> rfl
    simp only [charSum, ← list_sum_int_mul_left, List.map_map]
    congr 1; apply List.map_congr_left; intro x _; exact hterm x
  rw [hsq]
  have hle : ∀ (l : List (Vec m)),
      (l.map (fun y => character (xor (R' y) (R' vzero)) * charSum W.vecs (fun x => polar R x y))).sum ≤
      (W.vecs.length : Int) * ((l.filter (fun y => W.vecs.all (fun x => !polar R x y))).length : Int) := by
    intro l
    induction l with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases hk : W.vecs.all (fun x => !polar R x y)
      · have hnz : ∃ x0 ∈ W.vecs, polar R x0 y = true := by
          refine Classical.byContradiction fun hno => ?_
          have hall : W.vecs.all (fun x => !polar R x y) = true :=
            List.all_eq_true.mpr fun x hx => by
              cases hb : polar R x y
              · rfl
              · exact False.elim (hno ⟨x, hx, hb⟩)
          rw [hall] at hk; cases hk
        obtain ⟨u0, hu0W, hu0⟩ := hnz
        have htr := W.charSum_translate u0 hu0W (fun x => polar R x y)
        have hneg : charSum W.vecs (fun x => polar R (vxor x u0) y) = -charSum W.vecs (fun x => polar R x y) := by
          rw [charSum_congr _ (g := fun x => !polar R x y) (fun x => by
            rw [hR.polar_linear_left, hu0]; cases polar R x y <;> rfl)]
          exact charSum_neg W.vecs _
        have hzero : charSum W.vecs (fun x => polar R x y) = 0 := by omega
        rw [hzero]; simp only [Int.mul_zero, Int.zero_add, Bool.false_eq_true, ↓reduceIte]; exact ih
      · have hall0 : ∀ x ∈ W.vecs, polar R x y = false := fun x hx => by
          simpa using List.all_eq_true.mp hk x hx
        have hfull : charSum W.vecs (fun x => polar R x y) = (W.vecs.length : Int) := by
          have : charSum W.vecs (fun x => polar R x y) = charSum W.vecs (fun _ => false) := by
            simp only [charSum]; congr 1; apply List.map_congr_left; intro x hx; rw [hall0 x hx]
          rw [this, charSum_const_false]
        rw [hfull]
        have hchar : character (xor (R' y) (R' vzero)) * (W.vecs.length : Int) ≤ (W.vecs.length : Int) := by
          have hnn : (0 : Int) ≤ (W.vecs.length : Int) := Int.natCast_nonneg _
          cases xor (R' y) (R' vzero) <;> simp only [character, Bool.false_eq_true, ↓reduceIte] <;> omega
        simp only [↓reduceIte, List.length_cons, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
        omega
  exact hle W.vecs

/-! ### 2. 16-Point 4th Derivative & Iterated `correlation_gate` Shift Peeling -/

/-- **16-Point 4th Derivative (`quad_4deriv`):**
    For any quadratic `f : Vec m → Bool`, the 16-point 4th derivative of
    `f(x0 ⊕ u·a ⊕ v·b ⊕ w·c ⊕ z·d ⊕ (u&&v)·N1 ⊕ (w&&z)·N2)` equals `polar f N1 N2`! -/
theorem quad_4deriv {m : Nat} {f : Vec m → Bool} (hf : IsQuadratic f)
    (x0 a b c d N1 N2 : Vec m) :
    let F := fun (u v w z : Bool) =>
      f (vxor x0 (vxor (vscale u a) (vxor (vscale v b) (vxor (vscale w c)
        (vxor (vscale z d) (vxor (vscale (u && v) N1) (vscale (w && z) N2)))))))
    let D3 := fun (u v w : Bool) => xor (F u v w false) (F u v w true)
    let D2 := fun (u v : Bool) => xor (D3 u v false) (D3 u v true)
    xor (xor (D2 false false) (D2 true false)) (xor (D2 false true) (D2 true true)) =
      polar f N1 N2 := by
  intro F D3 D2
  have hD3 : ∀ u v w : Bool,
      D3 u v w = xor (xor (f (vxor d (vscale w N2))) (f vzero))
        (polar f (vxor x0 (vxor (vscale u a) (vxor (vscale v b) (vxor (vscale w c) (vscale (u && v) N1)))))
                 (vxor d (vscale w N2))) := by
    intro u v w
    dsimp only [D3, F]
    let B := vxor x0 (vxor (vscale u a) (vxor (vscale v b) (vxor (vscale w c) (vscale (u && v) N1))))
    have h0 : vxor x0 (vxor (vscale u a) (vxor (vscale v b) (vxor (vscale w c)
        (vxor (vscale false d) (vxor (vscale (u && v) N1) (vscale (w && false) N2)))))) = B := by
      simp only [B, vscale_false, Bool.and_false, vxor_zero_left, vxor_zero_right]
    have h1 : vxor x0 (vxor (vscale u a) (vxor (vscale v b) (vxor (vscale w c)
        (vxor (vscale true d) (vxor (vscale (u && v) N1) (vscale (w && true) N2)))))) =
        vxor B (vxor d (vscale w N2)) := by
      funext i; simp only [B, vxor, vscale_true, Bool.and_true]
      cases x0 i <;> cases (vscale u a i) <;> cases (vscale v b i) <;> cases (vscale w c i) <;>
      cases d i <;> cases (vscale (u && v) N1 i) <;> cases (vscale w N2 i) <;> rfl
    rw [h0, h1, quad_eval_xor f B (vxor d (vscale w N2))]
    generalize f B = fb; generalize f (vxor d (vscale w N2)) = fd; generalize f vzero = f0
    generalize polar f B (vxor d (vscale w N2)) = p
    cases fb <;> cases fd <;> cases f0 <;> cases p <;> rfl
  have hD2 : ∀ u v : Bool,
      D2 u v = xor (xor (f (vxor d N2)) (f d))
        (xor (polar f c d)
          (xor (polar f (vxor x0 (vxor (vscale u a) (vxor (vscale v b) (vxor c (vscale (u && v) N1))))) N2)
               false)) := by
    intro u v
    dsimp only [D2]
    rw [hD3 u v false, hD3 u v true]
    simp only [vscale_false, vscale_true, vxor_zero_left, vxor_zero_right,
      hf.polar_linear_left, polar_linear_right hf]
    generalize f (vxor d N2) = fdn; generalize f d = fd; generalize f vzero = f0
    generalize polar f x0 d = pxd; generalize polar f (vscale u a) d = pad
    generalize polar f (vscale v b) d = pbd; generalize polar f (vscale (u && v) N1) d = p1d
    generalize polar f c d = pcd
    generalize polar f x0 N2 = pxn; generalize polar f (vscale u a) N2 = pan
    generalize polar f (vscale v b) N2 = pbn; generalize polar f c N2 = pcn
    generalize polar f (vscale (u && v) N1) N2 = p1n
    cases fdn <;> cases fd <;> cases f0 <;> cases pxd <;> cases pad <;> cases pbd <;>
    cases p1d <;> cases pcd <;> cases pxn <;> cases pan <;> cases pbn <;> cases pcn <;> cases p1n <;> rfl
  rw [hD2 false false, hD2 true false, hD2 false true, hD2 true true]
  simp only [hf.polar_linear_left, polar_vscale_left, Bool.false_and, Bool.true_and,
    Bool.and_false, Bool.xor_false]
  generalize xor (f (vxor d N2)) (f d) = K1
  generalize polar f c d = K2
  generalize polar f x0 N2 = px; generalize polar f a N2 = pa
  generalize polar f b N2 = pb; generalize polar f c N2 = pc; generalize polar f N1 N2 = p12
  cases K1 <;> cases K2 <;> cases px <;> cases pa <;> cases pb <;> cases pc <;> cases p12 <;> rfl

/-- Single-step quadratic shift peeling via `CompatibleGlobalDualNorm.correlation_gate`:
    peeling `vscale (q t) u` from `h1 (vxor (bx t) (vscale (q t) u))` loses at most a factor of `2`
    and replaces the shift by linear combinations of `q t` and `polar h1 (bx t) u`. -/
theorem peel_quad_shift_step {m : Nat} (xs : List (Vec m)) {h1 : Vec m → Bool}
    (bx : Vec m → Vec m) (a q : Vec m → Bool) (u : Vec m) :
    ∃ (c0 c1 c2 : Bool),
      let a' : Vec m → Bool := fun t =>
        xor (a t) (xor (c0 && xor (h1 u) (h1 vzero)) (xor (c1 && q t) (c2 && polar h1 (bx t) u)))
      charSum xs (fun t => xor (h1 (vxor (bx t) (vscale (q t) u))) (a t)) ≤
        2 * charSum xs (fun t => xor (h1 (bx t)) (a' t)) ∧
      -charSum xs (fun t => xor (h1 (vxor (bx t) (vscale (q t) u))) (a t)) ≤
        2 * charSum xs (fun t => xor (h1 (bx t)) (a' t)) ∨
      charSum xs (fun t => xor (h1 (vxor (bx t) (vscale (q t) u))) (a t)) ≤
        -(2 * charSum xs (fun t => xor (h1 (bx t)) (a' t))) ∧
      -charSum xs (fun t => xor (h1 (vxor (bx t) (vscale (q t) u))) (a t)) ≤
        -(2 * charSum xs (fun t => xor (h1 (bx t)) (a' t))) := by
  let L : Vec m → Bool := q
  let R : Vec m → Bool := fun t => xor (xor (h1 u) (h1 vzero)) (polar h1 (bx t) u)
  have heq : (fun t => xor (h1 (vxor (bx t) (vscale (q t) u))) (a t)) =
      (fun t => xor (h1 (bx t)) (plus a (mul L R) t)) := by
    funext t
    simp only [plus, mul, L, R]
    cases hq : q t
    · rw [vscale_false, vxor_zero_right]; simp
    · rw [vscale_true, quad_eval_xor h1 (bx t) u]
      generalize h1 (bx t) = b; generalize h1 u = hu; generalize h1 vzero = h0
      generalize polar h1 (bx t) u = p; generalize a t = at'
      cases b <;> cases hu <;> cases h0 <;> cases p <;> cases at' <;> rfl
  have hgate := correlation_gate xs (fun t => h1 (bx t)) a L R
  change 2 * charSum xs (fun t => xor (h1 (bx t)) (plus a (mul L R) t)) =
      charSum xs (fun t => xor (h1 (bx t)) (a t)) +
      charSum xs (fun t => xor (h1 (bx t)) (plus a L t)) +
      charSum xs (fun t => xor (h1 (bx t)) (plus a R t)) -
      charSum xs (fun t => xor (h1 (bx t)) (plus a (plus L R) t)) at hgate
  rw [heq]
  let S := charSum xs (fun t => xor (h1 (bx t)) (plus a (mul L R) t))
  let S0 := charSum xs (fun t => xor (h1 (bx t)) (a t))
  let S1 := charSum xs (fun t => xor (h1 (bx t)) (plus a L t))
  let S2 := charSum xs (fun t => xor (h1 (bx t)) (plus a R t))
  let S3 := charSum xs (fun t => xor (h1 (bx t)) (plus a (plus L R) t))
  have hmax : (S ≤ 2 * S0 ∧ -S ≤ 2 * S0) ∨ (S ≤ -(2 * S0) ∧ -S ≤ -(2 * S0)) ∨
      (S ≤ 2 * S1 ∧ -S ≤ 2 * S1) ∨ (S ≤ -(2 * S1) ∧ -S ≤ -(2 * S1)) ∨
      (S ≤ 2 * S2 ∧ -S ≤ 2 * S2) ∨ (S ≤ -(2 * S2) ∧ -S ≤ -(2 * S2)) ∨
      (S ≤ 2 * S3 ∧ -S ≤ 2 * S3) ∨ (S ≤ -(2 * S3) ∧ -S ≤ -(2 * S3)) := by
    dsimp only [S, S0, S1, S2, S3] at hgate ⊢; omega
  rcases hmax with h | h | h | h | h | h | h | h
  · refine ⟨false, false, false, Or.inl ?_⟩
    have hc : charSum xs (fun t => xor (h1 (bx t)) (xor (a t) (xor (false && xor (h1 u) (h1 vzero)) (xor (false && q t) (false && polar h1 (bx t) u))))) = S0 :=
      charSum_congr xs fun t => by simp
    rw [hc]; exact h
  · refine ⟨false, false, false, Or.inr ?_⟩
    have hc : charSum xs (fun t => xor (h1 (bx t)) (xor (a t) (xor (false && xor (h1 u) (h1 vzero)) (xor (false && q t) (false && polar h1 (bx t) u))))) = S0 :=
      charSum_congr xs fun t => by simp
    rw [hc]; exact h
  · refine ⟨false, true, false, Or.inl ?_⟩
    have hc : charSum xs (fun t => xor (h1 (bx t)) (xor (a t) (xor (false && xor (h1 u) (h1 vzero)) (xor (true && q t) (false && polar h1 (bx t) u))))) = S1 :=
      charSum_congr xs fun t => by simp [plus, L]
    rw [hc]; exact h
  · refine ⟨false, true, false, Or.inr ?_⟩
    have hc : charSum xs (fun t => xor (h1 (bx t)) (xor (a t) (xor (false && xor (h1 u) (h1 vzero)) (xor (true && q t) (false && polar h1 (bx t) u))))) = S1 :=
      charSum_congr xs fun t => by simp [plus, L]
    rw [hc]; exact h
  · refine ⟨true, false, true, Or.inl ?_⟩
    have hc : charSum xs (fun t => xor (h1 (bx t)) (xor (a t) (xor (true && xor (h1 u) (h1 vzero)) (xor (false && q t) (true && polar h1 (bx t) u))))) = S2 :=
      charSum_congr xs fun t => by simp [plus, R]
    rw [hc]; exact h
  · refine ⟨true, false, true, Or.inr ?_⟩
    have hc : charSum xs (fun t => xor (h1 (bx t)) (xor (a t) (xor (true && xor (h1 u) (h1 vzero)) (xor (false && q t) (true && polar h1 (bx t) u))))) = S2 :=
      charSum_congr xs fun t => by simp [plus, R]
    rw [hc]; exact h
  · refine ⟨true, true, true, Or.inl ?_⟩
    have hc : charSum xs (fun t => xor (h1 (bx t)) (xor (a t) (xor (true && xor (h1 u) (h1 vzero)) (xor (true && q t) (true && polar h1 (bx t) u))))) = S3 :=
      charSum_congr xs fun t => by
        simp only [plus, L, R, Bool.true_and]
        generalize h1 (bx t) = b; generalize a t = at'; generalize xor (h1 u) (h1 vzero) = hu
        generalize q t = qt; generalize polar h1 (bx t) u = p
        cases b <;> cases at' <;> cases hu <;> cases qt <;> cases p <;> rfl
    rw [hc]; exact h
  · refine ⟨true, true, true, Or.inr ?_⟩
    have hc : charSum xs (fun t => xor (h1 (bx t)) (xor (a t) (xor (true && xor (h1 u) (h1 vzero)) (xor (true && q t) (true && polar h1 (bx t) u))))) = S3 :=
      charSum_congr xs fun t => by
        simp only [plus, L, R, Bool.true_and]
        generalize h1 (bx t) = b; generalize a t = at'; generalize xor (h1 u) (h1 vzero) = hu
        generalize q t = qt; generalize polar h1 (bx t) u = p
        cases b <;> cases at' <;> cases hu <;> cases qt <;> cases p <;> rfl
    rw [hc]; exact h

/-- **Iterated `d`-Shift Peeling (`peel_quad_shift`):**
    Peels `d` arbitrary nonlinear shifts `∑_{k < d} q_k(t) · u_k` out of `h1(bx(t) ⊕ ∑ q_k u_k)`
    with factor `2^d`, replacing them by linear combinations of `q_k(t)` and `polar h1 (bx t) (u k)`! -/
theorem peel_quad_shift {m : Nat} (xs : List (Vec m)) {h1 : Vec m → Bool} (hh1 : IsQuadratic h1)
    (bx : Vec m → Vec m) (d : Nat) (u : Fin d → Vec m) (q : Fin d → Vec m → Bool)
    (a : Vec m → Bool) :
    ∃ (c : Bool) (α β : Fin d → Bool),
      let a' : Vec m → Bool := fun t =>
        xor (a t) (xor c (xor (xorFin d (fun k => α k && q k t))
                              (xorFin d (fun k => β k && polar h1 (bx t) (u k)))))
      let S0 := charSum xs (fun t => xor (h1 (vxor (bx t) (vxorFin d (fun k => vscale (q k t) (u k))))) (a t))
      let S1 := charSum xs (fun t => xor (h1 (bx t)) (a' t))
      S0 * S0 ≤ ((4 ^ d : Nat) : Int) * (S1 * S1) := by
  induction d generalizing a with
  | zero =>
    refine ⟨false, fun i => i.elim0, fun i => i.elim0, ?_⟩
    dsimp only
    have h0 : ∀ t, vxorFin (m := m) 0 (fun k => vscale (q k t) (u k)) = vzero := fun _ => funext fun _ => rfl
    have heq : charSum xs (fun t => xor (h1 (vxor (bx t) (vxorFin 0 (fun k => vscale (q k t) (u k))))) (a t)) =
        charSum xs (fun t => xor (h1 (bx t)) (xor (a t) (xor false (xor (xorFin 0 (fun k => (fun i => i.elim0) k && q k t))
          (xorFin 0 (fun k => (fun i => i.elim0) k && polar h1 (bx t) (u k))))))) :=
      charSum_congr xs fun t => by rw [h0 t, vxor_zero_right]; simp [xorFin]
    rw [heq]; simp
  | succ d ih =>
    let uPre : Fin d → Vec m := fun k => u k.castSucc
    let qPre : Fin d → Vec m → Bool := fun k => q k.castSucc
    let uLast : Vec m := u ⟨d, Nat.lt_succ_self d⟩
    let qLast : Vec m → Bool := q ⟨d, Nat.lt_succ_self d⟩
    let bx1 : Vec m → Vec m := fun t => vxor (bx t) (vxorFin d (fun k => vscale (qPre k t) (uPre k)))
    have hsplit : ∀ t, vxor (bx t) (vxorFin (d + 1) (fun k => vscale (q k t) (u k))) =
        vxor (bx1 t) (vscale (qLast t) uLast) := fun t => by
      dsimp only [bx1, uPre, qPre, uLast, qLast]
      rw [vxor_assoc]; congr 1
      funext i; simp only [vxorFin, vxor, xorFin_last]
    obtain ⟨c0, c1, c2, hstep⟩ := peel_quad_shift_step xs bx1 a qLast uLast
    have hpol_bx1 : ∀ t, polar h1 (bx1 t) uLast =
        xor (polar h1 (bx t) uLast) (xorFin d (fun k => (qPre k t && polar h1 (uPre k) uLast))) := fun t => by
      dsimp only [bx1]
      rw [hh1.polar_linear_left, polar_vxorFin_left hh1]
      congr 1; exact xorFin_congr fun k => polar_vscale_left h1 _ _ _
    let aMid : Vec m → Bool := fun t =>
      xor (a t) (xor (c0 && xor (h1 uLast) (h1 vzero))
        (xor (c1 && qLast t)
             (xor (c2 && polar h1 (bx t) uLast)
                  (xorFin d (fun k => (c2 && polar h1 (uPre k) uLast) && qPre k t)))))
    have haMid_eq : ∀ t,
        xor (a t) (xor (c0 && xor (h1 uLast) (h1 vzero)) (xor (c1 && qLast t) (c2 && polar h1 (bx1 t) uLast))) =
        aMid t := fun t => by
      dsimp only [aMid]
      rw [hpol_bx1 t]
      have hdist : (c2 && xor (polar h1 (bx t) uLast) (xorFin d (fun k => qPre k t && polar h1 (uPre k) uLast))) =
          xor (c2 && polar h1 (bx t) uLast) (xorFin d (fun k => (c2 && polar h1 (uPre k) uLast) && qPre k t)) := by
        have h1' : (c2 && xorFin d (fun k => qPre k t && polar h1 (uPre k) uLast)) =
            xorFin d (fun k => (c2 && polar h1 (uPre k) uLast) && qPre k t) := by
          rw [← xorFin_and_left]
          exact xorFin_congr fun k => by
            cases c2 <;> cases qPre k t <;> cases polar h1 (uPre k) uLast <;> rfl
        rw [← h1']
        cases c2 <;> cases polar h1 (bx t) uLast <;>
          cases xorFin d (fun k => qPre k t && polar h1 (uPre k) uLast) <;> rfl
      rw [hdist]
    have hsq1 :
        charSum xs (fun t => xor (h1 (vxor (bx t) (vxorFin (d + 1) (fun k => vscale (q k t) (u k))))) (a t)) *
        charSum xs (fun t => xor (h1 (vxor (bx t) (vxorFin (d + 1) (fun k => vscale (q k t) (u k))))) (a t)) ≤
        4 * (charSum xs (fun t => xor (h1 (bx1 t)) (aMid t)) * charSum xs (fun t => xor (h1 (bx1 t)) (aMid t))) := by
      rw [charSum_congr xs fun t => by rw [hsplit t]]
      have hmid_c : charSum xs (fun t => xor (h1 (bx1 t)) (xor (a t) (xor (c0 && xor (h1 uLast) (h1 vzero)) (xor (c1 && qLast t) (c2 && polar h1 (bx1 t) uLast))))) =
          charSum xs (fun t => xor (h1 (bx1 t)) (aMid t)) :=
        charSum_congr xs fun t => by rw [haMid_eq t]
      dsimp only at hstep
      rw [hmid_c] at hstep
      let X := charSum xs (fun t => xor (h1 (vxor (bx1 t) (vscale (qLast t) uLast))) (a t))
      let Y := charSum xs (fun t => xor (h1 (bx1 t)) (aMid t))
      change (X ≤ 2 * Y ∧ -X ≤ 2 * Y) ∨ (X ≤ -(2 * Y) ∧ -X ≤ -(2 * Y)) at hstep
      change X * X ≤ 4 * (Y * Y)
      rcases hstep with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · have hnn : 0 ≤ 2 * Y := by omega
        by_cases hX : 0 ≤ X
        · have hm := Int.mul_le_mul h1' h1' hX hnn
          have h4 : (2 * Y) * (2 * Y) = 4 * (Y * Y) := by
            rw [Int.mul_assoc, Int.mul_left_comm Y 2 Y, ← Int.mul_assoc 2 2]; rfl
          omega
        · have hm := Int.mul_le_mul h2' h2' (by omega) hnn
          have h4 : (2 * Y) * (2 * Y) = 4 * (Y * Y) := by
            rw [Int.mul_assoc, Int.mul_left_comm Y 2 Y, ← Int.mul_assoc 2 2]; rfl
          have hneg : (-X) * (-X) = X * X := Int.neg_mul_neg X X
          omega
      · have hnn : 0 ≤ -(2 * Y) := by omega
        by_cases hX : 0 ≤ X
        · have hm := Int.mul_le_mul h1' h1' hX hnn
          have h4 : (-(2 * Y)) * (-(2 * Y)) = 4 * (Y * Y) := by
            rw [Int.neg_mul_neg, Int.mul_assoc, Int.mul_left_comm Y 2 Y, ← Int.mul_assoc 2 2]; rfl
          omega
        · have hm := Int.mul_le_mul h2' h2' (by omega) hnn
          have h4 : (-(2 * Y)) * (-(2 * Y)) = 4 * (Y * Y) := by
            rw [Int.neg_mul_neg, Int.mul_assoc, Int.mul_left_comm Y 2 Y, ← Int.mul_assoc 2 2]; rfl
          have hneg : (-X) * (-X) = X * X := Int.neg_mul_neg X X
          omega
    obtain ⟨cPre, αPre, βPre, hih⟩ := ih uPre qPre aMid
    let cTot : Bool := xor (c0 && xor (h1 uLast) (h1 vzero)) cPre
    let αTot : Fin (d + 1) → Bool := fun k =>
      if hk : k.val < d then xor (c2 && polar h1 (uPre ⟨k.val, hk⟩) uLast) (αPre ⟨k.val, hk⟩) else c1
    let βTot : Fin (d + 1) → Bool := fun k =>
      if hk : k.val < d then βPre ⟨k.val, hk⟩ else c2
    refine ⟨cTot, αTot, βTot, ?_⟩
    dsimp only at hih ⊢
    have haTot : ∀ t,
        xor (aMid t) (xor cPre (xor (xorFin d (fun k => αPre k && qPre k t))
          (xorFin d (fun k => βPre k && polar h1 (bx t) (uPre k))))) =
        xor (a t) (xor cTot (xor (xorFin (d + 1) (fun k => αTot k && q k t))
          (xorFin (d + 1) (fun k => βTot k && polar h1 (bx t) (u k))))) := fun t => by
      have hα : xorFin (d + 1) (fun k => αTot k && q k t) =
          xor (xor (xorFin d (fun k => (c2 && polar h1 (uPre k) uLast) && qPre k t))
                   (xorFin d (fun k => αPre k && qPre k t)))
              (c1 && qLast t) := by
        rw [xorFin_last d, ← xorFin_xor]
        congr 1
        · exact xorFin_congr fun k => by
            simp only [αTot, Fin.val_castSucc, k.isLt, ↓reduceDIte, qPre]
            cases (c2 && polar h1 (uPre k) uLast) <;> cases αPre k <;> cases q k.castSucc t <;> rfl
        · simp [αTot, qLast]
      have hβ : xorFin (d + 1) (fun k => βTot k && polar h1 (bx t) (u k)) =
          xor (xorFin d (fun k => βPre k && polar h1 (bx t) (uPre k)))
              (c2 && polar h1 (bx t) uLast) := by
        rw [xorFin_last d]
        congr 1
        · exact xorFin_congr fun k => by simp [βTot, Fin.val_castSucc, k.isLt, uPre]
        · simp [βTot, uLast]
      rw [hα, hβ]
      dsimp only [aMid, cTot]
      generalize a t = v0; generalize (c0 && xor (h1 uLast) (h1 vzero)) = v1
      generalize (c1 && qLast t) = v2; generalize (c2 && polar h1 (bx t) uLast) = v3
      generalize xorFin d (fun k => (c2 && polar h1 (uPre k) uLast) && qPre k t) = v4
      generalize cPre = v5; generalize xorFin d (fun k => αPre k && qPre k t) = v6
      generalize xorFin d (fun k => βPre k && polar h1 (bx t) (uPre k)) = v7
      cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> cases v6 <;> cases v7 <;> rfl
    have hcongr : charSum xs (fun t => xor (h1 (bx t)) (xor (aMid t) (xor cPre (xor (xorFin d (fun k => αPre k && qPre k t)) (xorFin d (fun k => βPre k && polar h1 (bx t) (uPre k))))))) =
        charSum xs (fun t => xor (h1 (bx t)) (xor (a t) (xor cTot (xor (xorFin (d + 1) (fun k => αTot k && q k t)) (xorFin (d + 1) (fun k => βTot k && polar h1 (bx t) (u k))))))) :=
      charSum_congr xs fun t => by rw [haTot t]
    rw [hcongr] at hih
    have hpow : ((4 ^ (d + 1) : Nat) : Int) = 4 * ((4 ^ d : Nat) : Int) := by
      have : 4 ^ (d + 1) = 4 * 4 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      have h4 : (4 : Int) = ((4 : Nat) : Int) := rfl
      rw [h4, ← Int.natCast_mul, this]
    rw [hpow, Int.mul_assoc]
    have hmul4 := Int.mul_le_mul_of_nonneg_left hih (by omega : (0 : Int) ≤ 4)
    dsimp only [bx1] at hsq1
    omega

/-! ### 3. Surplus-0 Two-Gate Tail & Semisingular Pair (`r + 1`) Theorems -/

/-- From `optimal_scalar_saturation`, any `r`-gate prefix computing nondegenerate `h0` has
    `(correlation (allVec (2*r)) h1 a)^2 ≤ 2^(3*r)` for every `a ∈ Aff B_r`. -/
theorem optimal_prefix_corr_sq_le {r : Nat}
    (gs : Fin r → Signal (Vec (2 * r)))
    (cL cR : Fin r → Bool) (aL aR : Fin r → Vec (2 * r))
    (α β : Fin r → Fin r → Bool)
    (htri : ∀ i j : Fin r, i.val ≤ j.val → α i j = false ∧ β i j = false)
    (hgi : ∀ i : Fin r,
      gs i = mul
        (fun x => xor (cL i) (xor (vdot (aL i) x) (xorFin r (fun j => α i j && gs j x))))
        (fun x => xor (cR i) (xor (vdot (aR i) x) (xorFin r (fun j => β i j && gs j x)))))
    {h0 h1 : Vec (2 * r) → Bool}
    (hq0 : IsQuadratic h0) (hq1 : IsQuadratic h1)
    (hnd0 : Nondegenerate h0) (hnd1 : Nondegenerate h1) (hnd01 : Nondegenerate (plus h0 h1))
    (hh0_aff : Aff (addWires (vecInputs (2 * r)) gs) h0)
    (a : Signal (Vec (2 * r))) (ha : Aff (addWires (vecInputs (2 * r)) gs) a) :
    correlation (allVec (2 * r)) h1 a * correlation (allVec (2 * r)) h1 a ≤ ((2 ^ (3 * r) : Nat) : Int) := by
  obtain ⟨M, A, c0, a0, hM_spec, hMA, hAM, hM_lin, hgs_raw, hh0_eq⟩ :=
    optimal_scalar_saturation gs cL cR aL aR α β htri hgi hq0 hnd0 hh0_aff
  obtain ⟨ca, aa, S, ha_eq⟩ := aff_addWires_decomp ha
  let R : Vec (2 * r) → Bool := plus h1 a
  have ha_plus : a = plus (fun x => xor ca (vdot aa x)) (fun x => xorFin r (fun i => S i && gs i x)) := by
    rw [ha_eq]; funext x; simp [plus]
  have hh0_plus : h0 = plus (fun x => xor c0 (vdot a0 x)) (fun x => xorFin r (fun i => gs i x)) := by
    rw [hh0_eq]; funext x; simp [plus]
  have hq_a : IsQuadratic a := by
    rw [ha_plus]
    refine quad_plus (quad_affine ca aa) (quad_xorFin _ fun i => ?_)
    cases S i
    · have h := quad_affine (m := 2 * r) false vzero
      have hz : (fun x : Vec (2 * r) => xor false (vdot vzero x)) = (fun x => false && gs i x) :=
        funext fun x => by simp [vdot_zero_left]
      rwa [hz] at h
    · simpa [hgs_raw i] using quad_mul_affine (cL i) (cR i) (aL i) (aR i)
  have hqR : IsQuadratic R := quad_plus hq1 hq_a
  have hpol_a : ∀ u v, polar a u v =
      xorFin r (fun i => S i && xor (vdot (aL i) u && vdot (aR i) v) (vdot (aL i) v && vdot (aR i) u)) := by
    intro u v
    rw [ha_plus, polar_plus, polar_affine, Bool.false_xor, polar_xorFin]
    exact xorFin_congr fun i => by
      cases S i
      · simp [polar]
      · simp only [Bool.true_and, hgs_raw i, polar_mul_affine]
  have hpol_h0 : ∀ u v, polar h0 u v =
      xorFin r (fun i => xor (vdot (aL i) u && vdot (aR i) v) (vdot (aL i) v && vdot (aR i) u)) := by
    intro u v
    rw [hh0_plus, polar_plus, polar_affine, Bool.false_xor, polar_xorFin]
    exact xorFin_congr fun i => by rw [hgs_raw i, polar_mul_affine]
  have hker_cl : ∀ u1 ∈ kerList R, ∀ u2 ∈ kerList R, vxor u1 u2 ∈ kerList R := by
    intro u1 hu1 u2 hu2
    refine List.mem_filter.mpr ⟨mem_allVec _ _, (kerPred_true_iff hqR _).mpr fun x => ?_⟩
    rw [polar_linear_right hqR,
        (kerPred_true_iff hqR u1).mp (List.mem_filter.mp hu1).2 x,
        (kerPred_true_iff hqR u2).mp (List.mem_filter.mp hu2).2 x]; rfl
  have hK_cl : ∀ (mask : Fin r → Bool),
      let Km := (allVec (2 * r)).filter (fun v => blockZero mask (M v))
      ∀ v1 ∈ Km, ∀ v2 ∈ Km, vxor v1 v2 ∈ Km := by
    intro mask Km v1 hv1 v2 hv2
    refine List.mem_filter.mpr ⟨mem_allVec _ _, ?_⟩
    have h1' := allFin_true_iff.mp (List.mem_filter.mp hv1).2
    have h2' := allFin_true_iff.mp (List.mem_filter.mp hv2).2
    refine allFin_true_iff.mpr fun i => ?_
    have a1 := h1' i; have a2 := h2' i
    rw [hM_lin]; simp only [vxor]
    cases hm : mask i
    · simp
    · simp only [hm, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at a1 a2 ⊢
      rw [a1.1, a1.2, a2.1, a2.2]; simp
  have hB1 : (kerList R).length * 4 ^ countFalse r S ≤ 2 ^ (2 * r) := by
    let KS := (allVec (2 * r)).filter (fun v => blockZero S (M v))
    have hlenS : KS.length = 4 ^ countFalse r S := by
      rw [filter_bijection_length M A hMA hAM (blockZero S), blockZero_filter_length]
    rw [← hlenS]
    refine nodup_flatMap_vxor (nodup_filter _ (allVec_nodup _)) (nodup_filter _ (allVec_nodup _))
      hker_cl (hK_cl S) ?_
    intro u hu v hv heq; subst heq
    by_cases huz : u = vzero
    · exact huz
    · exfalso
      obtain ⟨w, hw⟩ := hnd1 u huz
      have hR0 : polar R w u = false := (kerPred_true_iff hqR u).mp (List.mem_filter.mp hu).2 w
      have hS0 := allFin_true_iff.mp (List.mem_filter.mp hv).2
      have ha0 : polar a w u = false := by
        rw [hpol_a]
        rw [xorFin_congr fun i => ?_]
        · exact xorFin_zero r
        · cases hSi : S i
          · rfl
          · have hi := hS0 i
            simp only [hSi, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hi
            rw [(hM_spec u i).1] at hi; rw [(hM_spec u i).2] at hi
            rw [hi.1, hi.2]; simp
      simp only [R, polar_plus, hw, ha0] at hR0; cases hR0
  have hB2 : (kerList R).length * 4 ^ countFalse r (fun i => !S i) ≤ 2 ^ (2 * r) := by
    let KSc := (allVec (2 * r)).filter (fun v => blockZero (fun i => !S i) (M v))
    have hlenSc : KSc.length = 4 ^ countFalse r (fun i => !S i) := by
      rw [filter_bijection_length M A hMA hAM (blockZero (fun i => !S i)), blockZero_filter_length]
    rw [← hlenSc]
    refine nodup_flatMap_vxor (nodup_filter _ (allVec_nodup _)) (nodup_filter _ (allVec_nodup _))
      hker_cl (hK_cl (fun i => !S i)) ?_
    intro u hu v hv heq; subst heq
    by_cases huz : u = vzero
    · exact huz
    · exfalso
      obtain ⟨w, hw⟩ := hnd01 u huz
      have hR0 : polar R w u = false := (kerPred_true_iff hqR u).mp (List.mem_filter.mp hu).2 w
      have hSc0 := allFin_true_iff.mp (List.mem_filter.mp hv).2
      have hdiff0 : xor (polar h0 w u) (polar a w u) = false := by
        rw [hpol_h0, hpol_a, ← xorFin_xor]
        rw [xorFin_congr fun i => ?_]
        · exact xorFin_zero r
        · cases hSi : S i
          · have hi := hSc0 i
            simp only [hSi, Bool.not_false, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hi
            rw [(hM_spec u i).1] at hi; rw [(hM_spec u i).2] at hi
            rw [hi.1, hi.2]; simp
          · simp
      simp only [polar_plus] at hw
      simp only [R, polar_plus] at hR0
      generalize polar h0 w u = p0 at hw hdiff0
      generalize polar h1 w u = p1 at hw hR0
      generalize polar a w u = pa at hR0 hdiff0
      cases p0 <;> cases p1 <;> cases pa <;> simp at hw hR0 hdiff0
  have hker_le : (kerList R).length ≤ 2 ^ r := by
    have hmul := Nat.mul_le_mul hB1 hB2
    have hpow : 4 ^ countFalse r S * 4 ^ countFalse r (fun i => !S i) = 2 ^ (2 * r) := by
      rw [← Nat.pow_add, countFalse_compl]; have h4 : (4 : Nat) = 2 ^ 2 := rfl; rw [h4, ← Nat.pow_mul]
    have hrearr : (kerList R).length * 4 ^ countFalse r S *
        ((kerList R).length * 4 ^ countFalse r (fun i => !S i)) =
        (kerList R).length * (kerList R).length * 2 ^ (2 * r) := by rw [← hpow]; ac_rfl
    rw [hrearr] at hmul
    have hsq_le : (kerList R).length * (kerList R).length ≤ 2 ^ (2 * r) :=
      Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
    have h2r : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [← Nat.pow_add, Nat.two_mul]
    rw [h2r] at hsq_le
    by_cases hgt : (kerList R).length ≤ 2 ^ r
    · exact hgt
    · exfalso
      have hlt1 : 2 ^ r < (kerList R).length := by omega
      have hmul_lt : 2 ^ r * 2 ^ r < (kerList R).length * (kerList R).length :=
        Nat.mul_lt_mul_of_lt_of_lt hlt1 hlt1
      omega
  have hgsq := gauss_sum_sq_le hqR
  have hcorr_eq : correlation (allVec (2 * r)) h1 a = charSum (allVec (2 * r)) R := rfl
  rw [hcorr_eq]
  have h2 : ((2 ^ (2 * r) : Nat) : Int) * ((kerList R).length : Int) ≤
      ((2 ^ (2 * r) : Nat) : Int) * ((2 ^ r : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hker_le) (Int.natCast_nonneg _)
  have h3 : ((2 ^ (2 * r) : Nat) : Int) * ((2 ^ r : Nat) : Int) = ((2 ^ (3 * r) : Nat) : Int) := by
    have : 2 ^ (2 * r) * 2 ^ r = 2 ^ (3 * r) := by rw [← Nat.pow_add]; congr 1; omega
    rw [← Int.natCast_mul, this]
  omega

/-- **Surplus-0 Two-Gate Tail Obstruction (`surplus_zero_two_gate_tail`):**
    For `r ≥ 5`, if `r` gates `gs` compute nondegenerate `h0`, then `2` additional gates CANNOT
    compute `h1` (for any nondegenerate triple `h0, h1, h0 ⊕ h1`). -/
theorem surplus_zero_two_gate_tail {r : Nat} (hr : 5 ≤ r)
    (gs : Fin r → Signal (Vec (2 * r)))
    (cL cR : Fin r → Bool) (aL aR : Fin r → Vec (2 * r))
    (α β : Fin r → Fin r → Bool)
    (htri : ∀ i j : Fin r, i.val ≤ j.val → α i j = false ∧ β i j = false)
    (hgi : ∀ i : Fin r,
      gs i = mul
        (fun x => xor (cL i) (xor (vdot (aL i) x) (xorFin r (fun j => α i j && gs j x))))
        (fun x => xor (cR i) (xor (vdot (aR i) x) (xorFin r (fun j => β i j && gs j x)))))
    {h0 h1 : Vec (2 * r) → Bool}
    (hq0 : IsQuadratic h0) (hq1 : IsQuadratic h1)
    (hnd0 : Nondegenerate h0) (hnd1 : Nondegenerate h1) (hnd01 : Nondegenerate (plus h0 h1))
    (hh0_aff : Aff (addWires (vecInputs (2 * r)) gs) h0)
    (ptail : Program 2 (addWires (vecInputs (2 * r)) gs) (fun f => f = h1)) :
    False := by
  let B_r := addWires (vecInputs (2 * r)) gs
  -- Use `program_bound` with `M := 2^(3*r/2)`? Even cleaner: pick an explicit `a ∈ Aff B_r`
  -- by applying `correlation_gate` twice (via `peel` on the two tail gates)!
  cases ptail with
  | @gate _ _ _ L1 R1 hL1 hR1 tail1 =>
    cases tail1 with
    | @gate _ _ _ L2 R2 hL2 hR2 tail2 =>
      cases tail2 with
      | done dec =>
        have hh1_2 : Aff (addWire (addWire B_r (mul L1 R1)) (mul L2 R2)) h1 := dec h1 rfl
        have hstep_abs : ∀ {B : Family (Vec (2 * r))} {u v : Signal (Vec (2 * r))} {M : Int},
            0 ≤ M →
            (∀ a, Aff B a → -M ≤ correlation (allVec (2 * r)) h1 a ∧ correlation (allVec (2 * r)) h1 a ≤ M) →
            Aff B u → Aff B v →
            ∀ f, Aff (addWire B (mul u v)) f →
              -(2 * M) ≤ correlation (allVec (2 * r)) h1 f ∧ correlation (allVec (2 * r)) h1 f ≤ 2 * M := by
          intro B u v M hM hbd hu hv f hf
          obtain ⟨c, b, hb, he⟩ := lastCoefficient hf
          have h0' := hbd b hb
          cases c
          · have : f = b := by rw [he]; funext x; simp [plus, scale]
            rw [this]; omega
          · have : f = plus b (mul u v) := by rw [he]; funext x; simp [plus, scale]
            rw [this]
            have h1' := hbd (plus b u) (.add hb hu)
            have h2' := hbd (plus b v) (.add hb hv)
            have h3' := hbd (plus b (plus u v)) (.add hb (.add hu hv))
            have hid := correlation_gate (allVec (2 * r)) h1 b u v
            omega
        -- Avoid square roots: just find the max-abs `a` among `Aff B_r`? No: pick `M = 2^(2*r - 2) - 1`?
        -- Even cleaner: take `M := 2 ^ (2 * r - 2) - 1`! Since `4 * M < 2^(2*r)`!
        -- Wait: for EVERY `a ∈ Aff B_r`, `Corr^2 ≤ 2^(3*r) < (2^(2*r - 2))^2 = 2^(4*r - 4)` (since `3*r < 4*r - 4` for `r ≥ 5`!!)!
        -- So `|Corr(h1, a)| < 2^(2*r - 2)`, i.e., `|Corr(h1, a)| ≤ 2^(2*r - 2) - 1`!!
        let M : Int := ((2 ^ (2 * r - 2) : Nat) : Int) - 1
        have hM_nn : 0 ≤ M := by
          have : 1 ≤ 2 ^ (2 * r - 2) := Nat.one_le_pow _ _ (by omega)
          omega
        have hbd0 : ∀ a, Aff B_r a → -M ≤ correlation (allVec (2 * r)) h1 a ∧ correlation (allVec (2 * r)) h1 a ≤ M := by
          intro a ha
          have hsq := optimal_prefix_corr_sq_le gs cL cR aL aR α β htri hgi hq0 hq1 hnd0 hnd1 hnd01 hh0_aff a ha
          have hlt : 2 ^ (3 * r) < 2 ^ (2 * r - 2) * 2 ^ (2 * r - 2) := by
            rw [← Nat.pow_add]
            exact Nat.pow_lt_pow_right (by omega) (by omega)
          have hltI : ((2 ^ (3 * r) : Nat) : Int) < ((2 ^ (2 * r - 2) : Nat) : Int) * ((2 ^ (2 * r - 2) : Nat) : Int) := by
            rw [← Int.natCast_mul]; exact Int.ofNat_lt.mpr hlt
          let z := correlation (allVec (2 * r)) h1 a
          let B : Int := ((2 ^ (2 * r - 2) : Nat) : Int)
          have hBnn : 0 ≤ B := Int.natCast_nonneg _
          change -M ≤ z ∧ z ≤ M
          constructor
          · refine Classical.byContradiction fun hneg => ?_
            have hge : B ≤ -z := by dsimp only [M, B] at hneg ⊢; omega
            have hm := Int.mul_le_mul hge hge hBnn (by omega)
            rw [Int.neg_mul_neg] at hm
            dsimp only [z, B] at hm; omega
          · refine Classical.byContradiction fun hpos => ?_
            have hge : B ≤ z := by dsimp only [M, B] at hpos ⊢; omega
            have hm := Int.mul_le_mul hge hge hBnn (by omega)
            dsimp only [z, B] at hm; omega
        have hbd1 := hstep_abs hM_nn hbd0 hL1 hR1
        have hbd2 := hstep_abs (by omega : 0 ≤ 2 * M) hbd1 hL2 hR2 h1 hh1_2
        have hself : correlation (allVec (2 * r)) h1 h1 = ((2 ^ (2 * r) : Nat) : Int) := by
          rw [correlation_self, allVec_length]
        rw [hself] at hbd2
        have h4 : 4 * 2 ^ (2 * r - 2) = 2 ^ (2 * r) := by
          have : 4 = 2 ^ 2 := rfl
          rw [this, ← Nat.pow_add]; congr 1; omega
        have h4I : 4 * ((2 ^ (2 * r - 2) : Nat) : Int) = ((2 ^ (2 * r) : Nat) : Int) := by
          have h4c : (4 : Int) = ((4 : Nat) : Int) := rfl
          rw [h4c, ← Int.natCast_mul, h4]
        omega

/-- **Semisingular Pair Theorem (`semisingular_pair_lower_r_plus_1`):**
    For EVERY `r ≥ 1` and ANY quadratic forms `f, g : Vec (2 * r) → Bool` such that BOTH `f` and `g`
    are nondegenerate and `f ⊕ g` is non-affine (has nonzero polar form), every unrestricted circuit
    computing `(f, g)` requires at least `r + 1` AND gates! -/
theorem semisingular_pair_lower_r_plus_1 {r k : Nat}
    {f g : Vec (2 * r) → Bool}
    (hfq : IsQuadratic f) (hgq : IsQuadratic g)
    (hfnd : Nondegenerate f) (hgnd : Nondegenerate g)
    (hfg_nz : ∃ u v : Vec (2 * r), polar (plus f g) u v = true)
    (p : Program k (vecInputs (2 * r)) (fun h => h = f ∨ h = g)) :
    r + 1 ≤ k := by
  by_cases hge : r + 1 ≤ k
  · exact hge
  · exfalso
    have hpad : ∀ {d : Nat} {B T : Family (Vec (2 * r))},
        Program k B T → Program (k + d) B T := by
      intro d; induction d with
      | zero => intro _ _ p0; simpa using p0
      | succ d ih =>
        intro B T p0
        have heq : k + (d + 1) = (k + d) + 1 := by omega
        rw [heq]
        exact .gate (.konst false) (.konst false)
          (programPull (ih p0) id (fun h hh => .base h (Or.inl hh)) |> fun pp =>
            decode pp (fun h hh => .base h ⟨h, hh, rfl⟩))
    have pr1 : Program (r + 1) (vecInputs (2 * r)) (fun h => h = f ∨ h = g) := by
      have h0 := hpad (d := r + 1 - k) p
      have heq : k + (r + 1 - k) = r + 1 := by omega
      rwa [heq] at h0
    -- Wait: pad to `r` gates directly (since `k ≤ r`)!
    have pr : Program r (vecInputs (2 * r)) (fun h => h = f ∨ h = g) := by
      have h0 := hpad (d := r - k) p
      have heq : k + (r - k) = r := by omega
      rwa [heq] at h0
    -- Append 1 dummy gate so we can call `extract_prefix`!
    have pr' : Program (r + 1) (vecInputs (2 * r)) (fun h => h = f ∨ h = g) := by
      have hadd : ∀ {n : Nat} {B T : Family (Vec (2 * r))},
          Program n B T → Program (n + 1) B T := by
        intro n; induction n with
        | zero =>
          intro B T p0
          cases p0 with
          | done dec =>
            exact .gate (.konst false) (.konst false) (.done fun h hh => weaken (dec h hh))
        | succ n ih =>
          intro B T p0
          cases p0 with
          | gate hu hv rest => exact .gate hu hv (ih rest)
      exact hadd pr
    -- Actually even simpler: extract the `r` gates of `pr` via `pr1` where the LAST gate is dummy!
    have hex : ∃ (gs : Fin r → Signal (Vec (2 * r)))
        (cL cR : Fin r → Bool) (aL aR : Fin r → Vec (2 * r)) (α β : Fin r → Fin r → Bool),
        (∀ i j : Fin r, i.val ≤ j.val → α i j = false ∧ β i j = false) ∧
        (∀ i : Fin r,
          gs i = mul
            (fun x => xor (cL i) (xor (vdot (aL i) x) (xorFin r (fun j => α i j && gs j x))))
            (fun x => xor (cR i) (xor (vdot (aR i) x) (xorFin r (fun j => β i j && gs j x))))) ∧
        Aff (addWires (vecInputs (2 * r)) gs) f ∧
        Aff (addWires (vecInputs (2 * r)) gs) g := by
      -- Append 1 dummy gate at the END of `pr`!
      have htail : ∀ {n : Nat} {B T : Family (Vec (2 * r))},
          Program n B T → ∃ C, Program n B C ∧ (∀ h, T h → Aff C h) := by
        intro n; induction n with
        | zero =>
          intro B T p0; cases p0 with
          | done dec => exact ⟨B, .done (fun h hh => .base h hh), dec⟩
        | succ n ih =>
          intro B T p0; cases p0 with
          | gate hu hv rest =>
            obtain ⟨C, hp, hd⟩ := ih rest
            exact ⟨C, .gate hu hv hp, hd⟩
      -- Use `extract_prefix` on `pr` with a dummy `(r+1)`-th gate appended at the END!
      have happ : ∀ {n : Nat} {B T : Family (Vec (2 * r))},
          Program n B T → Program (n + 1) B (fun h => h = f ∨ h = g) → True := fun _ _ => trivial
      have hlast : ∀ {n : Nat} {B T : Family (Vec (2 * r))},
          Program n B T → Program (n + 1) B T := by
        intro n; induction n with
        | zero =>
          intro B T p0; cases p0 with
          | done dec => exact .gate (.konst false) (.konst false) (.done fun h hh => weaken (dec h hh))
        | succ n ih =>
          intro B T p0; cases p0 with
          | gate hu hv rest => exact .gate hu hv (ih rest)
      -- Even simpler: prove by direct induction just like `extract_prefix` that `Program r` gives `gs` + `Aff`!
      have hgen : ∀ (m0 d n : Nat) (_ : d + m0 = n) (gs0 : Fin d → Signal (Vec (2 * r)))
          (cL0 cR0 : Fin d → Bool) (aL0 aR0 : Fin d → Vec (2 * r)) (α0 β0 : Fin d → Fin d → Bool),
          (∀ i j : Fin d, i.val ≤ j.val → α0 i j = false ∧ β0 i j = false) →
          (∀ i : Fin d,
            gs0 i = mul
              (fun x => xor (cL0 i) (xor (vdot (aL0 i) x) (xorFin d (fun j => α0 i j && gs0 j x))))
              (fun x => xor (cR0 i) (xor (vdot (aR0 i) x) (xorFin d (fun j => β0 i j && gs0 j x))))) →
          Program m0 (addWires (vecInputs (2 * r)) gs0) (fun h => h = f ∨ h = g) →
          ∃ (gs : Fin n → Signal (Vec (2 * r)))
            (cL cR : Fin n → Bool) (aL aR : Fin n → Vec (2 * r)) (α β : Fin n → Fin n → Bool),
            (∀ i j : Fin n, i.val ≤ j.val → α i j = false ∧ β i j = false) ∧
            (∀ i : Fin n,
              gs i = mul
                (fun x => xor (cL i) (xor (vdot (aL i) x) (xorFin n (fun j => α i j && gs j x))))
                (fun x => xor (cR i) (xor (vdot (aR i) x) (xorFin n (fun j => β i j && gs j x))))) ∧
            Aff (addWires (vecInputs (2 * r)) gs) f ∧
            Aff (addWires (vecInputs (2 * r)) gs) g := by
        intro m0; induction m0 with
        | zero =>
          intro d n hn gs0 cL0 cR0 aL0 aR0 α0 β0 htri0 hg0 prog
          have hdn : d = n := by omega
          subst hdn
          cases prog with
          | done dec => exact ⟨gs0, cL0, cR0, aL0, aR0, α0, β0, htri0, hg0, dec f (Or.inl rfl), dec g (Or.inr rfl)⟩
        | succ m0 ih =>
          intro d n hn gs0 cL0 cR0 aL0 aR0 α0 β0 htri0 hg0 prog
          cases prog with
          | @gate _ _ _ L R hL hR tail =>
            obtain ⟨cl, al, γl, rfl⟩ := aff_addWires_decomp hL
            obtain ⟨cr, ar, γr, rfl⟩ := aff_addWires_decomp hR
            let gNew : Signal (Vec (2 * r)) := mul
              (fun x => xor cl (xor (vdot al x) (xorFin d (fun j => γl j && gs0 j x))))
              (fun x => xor cr (xor (vdot ar x) (xorFin d (fun j => γr j && gs0 j x))))
            let gs1 : Fin (d + 1) → Signal (Vec (2 * r)) := fun i => if h : i.val < d then gs0 ⟨i.val, h⟩ else gNew
            let cL1 : Fin (d + 1) → Bool := fun i => if h : i.val < d then cL0 ⟨i.val, h⟩ else cl
            let cR1 : Fin (d + 1) → Bool := fun i => if h : i.val < d then cR0 ⟨i.val, h⟩ else cr
            let aL1 : Fin (d + 1) → Vec (2 * r) := fun i => if h : i.val < d then aL0 ⟨i.val, h⟩ else al
            let aR1 : Fin (d + 1) → Vec (2 * r) := fun i => if h : i.val < d then aR0 ⟨i.val, h⟩ else ar
            let α1 : Fin (d + 1) → Fin (d + 1) → Bool := fun i j =>
              if hj : j.val < d then (if hi : i.val < d then α0 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else γl ⟨j.val, hj⟩) else false
            let β1 : Fin (d + 1) → Fin (d + 1) → Bool := fun i j =>
              if hj : j.val < d then (if hi : i.val < d then β0 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else γr ⟨j.val, hj⟩) else false
            have htri1 : ∀ i j : Fin (d + 1), i.val ≤ j.val → α1 i j = false ∧ β1 i j = false := by
              intro i j hij
              by_cases hj : j.val < d
              · have hi : i.val < d := Nat.lt_of_le_of_lt hij hj
                simpa [α1, β1, hj, hi] using htri0 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
              · simp [α1, β1, hj]
            have hxor_ext : ∀ (F : Fin (d + 1) → Bool), F ⟨d, Nat.lt_succ_self d⟩ = false →
                xorFin (d + 1) F = xorFin d (fun j => F j.castSucc) := fun F hF => by
              rw [xorFin_last d F, hF, Bool.xor_false]
            have hg1 : ∀ i : Fin (d + 1),
                gs1 i = mul
                  (fun x => xor (cL1 i) (xor (vdot (aL1 i) x) (xorFin (d + 1) (fun j => α1 i j && gs1 j x))))
                  (fun x => xor (cR1 i) (xor (vdot (aR1 i) x) (xorFin (d + 1) (fun j => β1 i j && gs1 j x)))) := by
              intro i
              by_cases hi : i.val < d
              · have h1 := hg0 ⟨i.val, hi⟩
                simp only [gs1, cL1, cR1, aL1, aR1, hi, ↓reduceDIte]
                rw [h1]; congr 1 <;> funext x
                · congr 2; rw [hxor_ext _ (by simp [α1])]; exact (xorFin_congr fun j => by simp [α1, hi]).symm
                · congr 2; rw [hxor_ext _ (by simp [β1])]; exact (xorFin_congr fun j => by simp [β1, hi]).symm
              · simp only [gs1, cL1, cR1, aL1, aR1, hi, ↓reduceDIte, gNew]
                congr 1 <;> funext x
                · congr 2; rw [hxor_ext _ (by simp [α1])]; exact (xorFin_congr fun j => by simp [α1, hi]).symm
                · congr 2; rw [hxor_ext _ (by simp [β1])]; exact (xorFin_congr fun j => by simp [β1, hi]).symm
            have hfam : addWires (vecInputs (2 * r)) gs1 = addWire (addWires (vecInputs (2 * r)) gs0) gNew := by
              have hcast : (fun i : Fin d => gs1 i.castSucc) = gs0 := funext fun i => by simp [gs1, i.isLt]
              have hlast : gs1 ⟨d, Nat.lt_succ_self d⟩ = gNew := by simp [gs1]
              change addWire (addWires (vecInputs (2 * r)) (fun i : Fin d => gs1 i.castSucc))
                (gs1 ⟨d, Nat.lt_succ_self d⟩) = _
              rw [hcast, hlast]
            rw [← hfam] at tail
            exact ih (d + 1) n (by omega) gs1 cL1 cR1 aL1 aR1 α1 β1 htri1 hg1 tail
      exact hgen r 0 r (by omega) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
        (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
        (fun i => i.elim0) (fun i => i.elim0) pr
    obtain ⟨gs, cL, cR, aL, aR, α, β, htri, hgi, hf_aff, hg_aff⟩ := hex
    obtain ⟨M, A, cf, af, hM_spec, hMA, _, _, hgs_raw, hf_eq⟩ :=
      optimal_scalar_saturation gs cL cR aL aR α β htri hgi hfq hfnd hf_aff
    obtain ⟨_, _, cg, ag, _, _, _, _, _, hg_eq⟩ :=
      optimal_scalar_saturation gs cL cR aL aR α β htri hgi hgq hgnd hg_aff
    obtain ⟨u, v, huv⟩ := hfg_nz
    have hfg_aff : plus f g = fun x => xor (xor cf cg) (vdot (vxor af ag) x) := by
      funext x; rw [plus, hf_eq, hg_eq, vdot_xor_left]; dsimp only
      generalize cf = b1; generalize cg = b2; generalize vdot af x = d1
      generalize vdot ag x = d2; generalize xorFin r (fun i => gs i x) = s
      cases b1 <;> cases b2 <;> cases d1 <;> cases d2 <;> cases s <;> rfl
    rw [hfg_aff, polar_affine] at huv
    cases huv

/-! ### 4. Redundant/Unused Gate Elimination, Chronological Greedy Basis, and Triangular Port Bijection -/

private def removeIdx {n : Nat} (idx : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if _ : i.val < idx.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private theorem removeIdx_ne {n : Nat} (idx : Fin (n + 1)) (i : Fin n) : removeIdx idx i ≠ idx := by
  intro heq
  have hv : (removeIdx idx i).val = idx.val := congrArg Fin.val heq
  unfold removeIdx at hv
  by_cases h : i.val < idx.val <;> simp only [h, ↓reduceDIte] at hv <;> omega

private theorem removeIdx_lt_iff {n : Nat} (idx : Fin (n + 1)) (i j : Fin n) :
    (removeIdx idx i).val < (removeIdx idx j).val ↔ i.val < j.val := by
  unfold removeIdx
  by_cases hi : i.val < idx.val <;> by_cases hj : j.val < idx.val <;>
    simp only [hi, hj, ↓reduceDIte] <;> omega

private theorem removeIdx_le_iff {n : Nat} (idx : Fin (n + 1)) (i j : Fin n) :
    (removeIdx idx i).val ≤ (removeIdx idx j).val ↔ i.val ≤ j.val := by
  unfold removeIdx
  by_cases hi : i.val < idx.val <;> by_cases hj : j.val < idx.val <;>
    simp only [hi, hj, ↓reduceDIte] <;> omega

private def compressIdx {n : Nat} (idx j : Fin (n + 1)) (hne : j ≠ idx) : Fin n :=
  if h : j.val < idx.val then ⟨j.val, by omega⟩
  else ⟨j.val - 1, by have : j.val ≠ idx.val := fun e => hne (Fin.ext e); omega⟩

private theorem removeIdx_compressIdx {n : Nat} (idx j : Fin (n + 1)) (hne : j ≠ idx) :
    removeIdx idx (compressIdx idx j hne) = j := by
  apply Fin.ext
  unfold removeIdx compressIdx
  have hne' : j.val ≠ idx.val := fun e => hne (Fin.ext e)
  by_cases h : j.val < idx.val
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]
    have hge : ¬(j.val - 1 < idx.val) := by omega
    simp only [hge, ↓reduceDIte]; omega

private theorem xorFin_removeIdx {n : Nat} (idx : Fin (n + 1)) (F : Fin (n + 1) → Bool)
    (hidx : F idx = false) :
    xorFin (n + 1) F = xorFin n (fun i => F (removeIdx idx i)) := by
  induction n with
  | zero =>
    have h0 : idx = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (by omega)
    subst h0
    simp only [xorFin, hidx, Bool.false_xor]
  | succ n ih =>
    rw [xorFin_last (n + 1) F]
    by_cases hlast : idx.val = n + 1
    · have hidx_eq : idx = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hlast
      rw [hidx_eq] at hidx
      rw [hidx, Bool.xor_false]
      exact xorFin_congr fun i => by
        congr 1; apply Fin.ext; unfold removeIdx
        have hi : i.val < idx.val := by omega
        simp only [hi, ↓reduceDIte, Fin.val_castSucc]
    · have hlt : idx.val < n + 1 := by omega
      let idx' : Fin (n + 1) := ⟨idx.val, hlt⟩
      have hidx' : F idx'.castSucc = false := by
        have : idx'.castSucc = idx := Fin.ext rfl
        rw [this]; exact hidx
      rw [ih idx' (fun i => F i.castSucc) hidx', xorFin_last n]
      congr 1
      · exact xorFin_congr fun i => by
          congr 1; apply Fin.ext; unfold removeIdx
          by_cases h : i.val < idx.val
          · have h1 : i.val < idx'.val := h
            simp only [h1, h, ↓reduceDIte, Fin.val_castSucc]
          · have h1 : ¬i.val < idx'.val := h
            simp only [h1, h, ↓reduceDIte, Fin.val_castSucc]
      · congr 1; apply Fin.ext; unfold removeIdx
        have hnot : ¬(n < idx.val) := by omega
        simp only [hnot, ↓reduceDIte]

private theorem xorFin_split_idx {n : Nat} (idx : Fin (n + 1)) (F : Fin (n + 1) → Bool) :
    xorFin (n + 1) F = xor (F idx) (xorFin n (fun i => F (removeIdx idx i))) := by
  let G : Fin (n + 1) → Bool := fun j => if j = idx then false else F j
  have hFG : xorFin (n + 1) F = xor (F idx) (xorFin (n + 1) G) := by
    let H : Fin (n + 1) → Bool := fun j => if j = idx then F idx else false
    have hsum : ∀ j, F j = xor (H j) (G j) := fun j => by
      by_cases h : j = idx <;> simp [H, G, h]
    rw [xorFin_congr hsum, xorFin_xor, xorFin_single idx H (fun j hj => by simp [H, hj])]
    simp [H]
  rw [hFG, xorFin_removeIdx idx G (by simp [G])]
  congr 1
  exact xorFin_congr fun i => by simp [G, removeIdx_ne idx i]

private theorem aff_of_sub_family {X : Type} {B1 B2 : Family X}
    (hsub : ∀ f, B1 f → Aff B2 f) {f : Signal X} (hf : Aff B1 f) : Aff B2 f := by
  induction hf with
  | konst c => exact .konst c
  | base g hg => exact hsub g hg
  | add _ _ ih1 ih2 => exact .add ih1 ih2

private theorem addWires_base_mem {X : Type} {B : Family X} {k : Nat} {gs : Fin k → Signal X}
    {f : Signal X} (hf : B f) : addWires B gs f := by
  induction k with
  | zero => exact hf
  | succ k ih => exact Or.inl (ih (gs := fun i => gs i.castSucc))

private theorem addWires_gate_mem {X : Type} {B : Family X} {k : Nat} (gs : Fin k → Signal X)
    (i : Fin k) : addWires B gs (gs i) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    by_cases hi : i.val < k
    · exact Or.inl (ih (fun j => gs j.castSucc) ⟨i.val, hi⟩)
    · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
      subst heq; exact Or.inr rfl

private theorem aff_vdot {m : Nat} {B : Family (Vec m)}
    (hin : ∀ i : Fin m, B (fun x => x i)) (a : Vec m) :
    Aff B (fun x => vdot a x) := by
  have hgen : ∀ (n : Nat) (f : Fin n → Signal (Vec m)),
      (∀ i, Aff B (f i)) → Aff B (fun x => xorFin n (fun i => f i x)) := by
    intro n; induction n with
    | zero => intro _ _; exact .konst false
    | succ n ih =>
      intro f hf
      have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
      have h2 := hf ⟨n, Nat.lt_succ_self n⟩
      have heq : (fun x => xorFin (n + 1) (fun i => f i x)) =
          plus (fun x => xorFin n (fun i => f i.castSucc x)) (f ⟨n, Nat.lt_succ_self n⟩) := by
        funext x; rw [xorFin_last]; rfl
      rw [heq]; exact .add h1 h2
  refine hgen m (fun i x => a i && x i) (fun i => ?_)
  cases a i
  · exact .konst false
  · have h : (fun x : Vec m => true && x i) = (fun x => x i) := funext fun _ => Bool.true_and _
    rw [h]; exact .base _ (hin i)

private theorem aff_of_decomp {m k : Nat} {gs : Fin k → Signal (Vec m)}
    (c : Bool) (a : Vec m) (γ : Fin k → Bool) :
    Aff (addWires (vecInputs m) gs)
      (fun x => xor c (xor (vdot a x) (xorFin k (fun i => γ i && gs i x)))) := by
  have hc : Aff (addWires (vecInputs m) gs) (fun _ => c) := .konst c
  have ha : Aff (addWires (vecInputs m) gs) (fun x => vdot a x) :=
    aff_vdot (fun i => addWires_base_mem ⟨i, rfl⟩) a
  have hg : Aff (addWires (vecInputs m) gs) (fun x => xorFin k (fun i => γ i && gs i x)) := by
    have hgen : ∀ (n : Nat) (f : Fin n → Signal (Vec m)),
        (∀ i, Aff (addWires (vecInputs m) gs) (f i)) →
        Aff (addWires (vecInputs m) gs) (fun x => xorFin n (fun i => f i x)) := by
      intro n; induction n with
      | zero => intro _ _; exact .konst false
      | succ n ih =>
        intro f hf
        have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
        have h2 := hf ⟨n, Nat.lt_succ_self n⟩
        have heq : (fun x => xorFin (n + 1) (fun i => f i x)) =
            plus (fun x => xorFin n (fun i => f i.castSucc x)) (f ⟨n, Nat.lt_succ_self n⟩) := by
          funext x; rw [xorFin_last]; rfl
        rw [heq]; exact .add h1 h2
    refine hgen k (fun i x => γ i && gs i x) (fun i => ?_)
    cases γ i
    · exact .konst false
    · simpa using Aff.base (gs i) (addWires_gate_mem gs i)
  exact .add hc (.add ha hg)

/-- **Redundant Gate Elimination (`redundant_gate_contra`):**
    For `r ≥ 5`, if gate `idx` of an `(r + 1)`-gate prefix computing nondegenerate `h0`
    lies in the affine span of the earlier gates `0 .. idx - 1`, and `h1` is computed in 1 extra gate,
    then removing `gs idx` reduces to `surplus_zero_two_gate_tail` → `False`. -/
theorem redundant_gate_contra {r : Nat} (hr : 5 ≤ r)
    (gs : Fin (r + 1) → Signal (Vec (2 * r)))
    (cL cR : Fin (r + 1) → Bool) (aL aR : Fin (r + 1) → Vec (2 * r))
    (α β : Fin (r + 1) → Fin (r + 1) → Bool)
    (htri : ∀ i j : Fin (r + 1), i.val ≤ j.val → α i j = false ∧ β i j = false)
    (hgi : ∀ i : Fin (r + 1),
      gs i = mul
        (fun x => xor (cL i) (xor (vdot (aL i) x) (xorFin (r + 1) (fun j => α i j && gs j x))))
        (fun x => xor (cR i) (xor (vdot (aR i) x) (xorFin (r + 1) (fun j => β i j && gs j x)))))
    {h0 h1 : Vec (2 * r) → Bool}
    (hq0 : IsQuadratic h0) (hq1 : IsQuadratic h1)
    (hnd0 : Nondegenerate h0) (hnd1 : Nondegenerate h1) (hnd01 : Nondegenerate (plus h0 h1))
    (hh0_aff : Aff (addWires (vecInputs (2 * r)) gs) h0)
    {Lu Rv : Signal (Vec (2 * r))}
    (hLu : Aff (addWires (vecInputs (2 * r)) gs) Lu)
    (hRv : Aff (addWires (vecInputs (2 * r)) gs) Rv)
    (hh1_1 : Aff (addWire (addWires (vecInputs (2 * r)) gs) (mul Lu Rv)) h1)
    (idx : Fin (r + 1)) (cr : Bool) (ar : Vec (2 * r)) (ρ : Fin (r + 1) → Bool)
    (hρ_tri : ∀ j : Fin (r + 1), idx.val ≤ j.val → ρ j = false)
    (hred : ∀ x, gs idx x = xor cr (xor (vdot ar x) (xorFin (r + 1) (fun j => ρ j && gs j x)))) :
    False := by
  let gs' : Fin r → Signal (Vec (2 * r)) := fun i => gs (removeIdx idx i)
  let cL' : Fin r → Bool := fun i => xor (cL (removeIdx idx i)) (α (removeIdx idx i) idx && cr)
  let cR' : Fin r → Bool := fun i => xor (cR (removeIdx idx i)) (β (removeIdx idx i) idx && cr)
  let aL' : Fin r → Vec (2 * r) := fun i => vxor (aL (removeIdx idx i)) (vscale (α (removeIdx idx i) idx) ar)
  let aR' : Fin r → Vec (2 * r) := fun i => vxor (aR (removeIdx idx i)) (vscale (β (removeIdx idx i) idx) ar)
  let α' : Fin r → Fin r → Bool := fun i j =>
    xor (α (removeIdx idx i) (removeIdx idx j)) (α (removeIdx idx i) idx && ρ (removeIdx idx j))
  let β' : Fin r → Fin r → Bool := fun i j =>
    xor (β (removeIdx idx i) (removeIdx idx j)) (β (removeIdx idx i) idx && ρ (removeIdx idx j))
  have htri' : ∀ i j : Fin r, i.val ≤ j.val → α' i j = false ∧ β' i j = false := by
    intro i j hij
    have hij' : (removeIdx idx i).val ≤ (removeIdx idx j).val := (removeIdx_le_iff idx i j).mpr hij
    have h1 := htri (removeIdx idx i) (removeIdx idx j) hij'
    have hα : (α (removeIdx idx i) idx && ρ (removeIdx idx j)) = false := by
      cases h : α (removeIdx idx i) idx
      · rfl
      · have hlt : idx.val < (removeIdx idx i).val := by
          refine Classical.byContradiction fun hge => ?_
          have hle : (removeIdx idx i).val ≤ idx.val := by omega
          have := (htri (removeIdx idx i) idx hle).1; rw [this] at h; cases h
        have hρ0 : ρ (removeIdx idx j) = false := hρ_tri (removeIdx idx j) (by omega)
        simp [hρ0]
    have hβ : (β (removeIdx idx i) idx && ρ (removeIdx idx j)) = false := by
      cases h : β (removeIdx idx i) idx
      · rfl
      · have hlt : idx.val < (removeIdx idx i).val := by
          refine Classical.byContradiction fun hge => ?_
          have hle : (removeIdx idx i).val ≤ idx.val := by omega
          have := (htri (removeIdx idx i) idx hle).2; rw [this] at h; cases h
        have hρ0 : ρ (removeIdx idx j) = false := hρ_tri (removeIdx idx j) (by omega)
        simp [hρ0]
    simp [α', β', h1.1, h1.2, hα, hβ]
  have hred_rm : ∀ x, gs idx x = xor cr (xor (vdot ar x) (xorFin r (fun j => ρ (removeIdx idx j) && gs' j x))) := by
    intro x; rw [hred x]
    congr 2
    rw [xorFin_removeIdx idx (fun j => ρ j && gs j x) (by rw [hρ_tri idx (Nat.le_refl _)]; rfl)]
  have hsub_gate : ∀ (c : Bool) (a : Vec (2 * r)) (w : Fin (r + 1) → Bool) (x : Vec (2 * r)),
      xor c (xor (vdot a x) (xorFin (r + 1) (fun j => w j && gs j x))) =
      xor (xor c (w idx && cr))
        (xor (vdot (vxor a (vscale (w idx) ar)) x)
             (xorFin r (fun j => xor (w (removeIdx idx j)) (w idx && ρ (removeIdx idx j)) && gs' j x))) := by
    intro c a w x
    rw [xorFin_split_idx idx (fun j => w j && gs j x), hred_rm x, vdot_xor_left]
    have hvsc : vdot (vscale (w idx) ar) x = (w idx && vdot ar x) := by
      cases w idx
      · rw [vscale_false, vdot_zero_left]; rfl
      · rw [vscale_true]; simp
    rw [hvsc]
    have hxf : xorFin r (fun j => xor (w (removeIdx idx j)) (w idx && ρ (removeIdx idx j)) && gs' j x) =
        xor (xorFin r (fun j => w (removeIdx idx j) && gs' j x))
            (w idx && xorFin r (fun j => ρ (removeIdx idx j) && gs' j x)) := by
      rw [← xorFin_and_left, ← xorFin_xor]
      exact xorFin_congr fun j => by
        cases w (removeIdx idx j) <;> cases w idx <;> cases ρ (removeIdx idx j) <;> cases gs' j x <;> rfl
    rw [hxf]
    generalize c = vc; generalize vdot a x = va; generalize w idx = vw; generalize cr = vcr
    generalize vdot ar x = var; generalize xorFin r (fun j => ρ (removeIdx idx j) && gs' j x) = vρ
    generalize xorFin r (fun j => w (removeIdx idx j) && gs' j x) = vrest
    cases vc <;> cases va <;> cases vw <;> cases vcr <;> cases var <;> cases vρ <;> cases vrest <;> rfl
  have hgi' : ∀ i : Fin r,
      gs' i = mul
        (fun x => xor (cL' i) (xor (vdot (aL' i) x) (xorFin r (fun j => α' i j && gs' j x))))
        (fun x => xor (cR' i) (xor (vdot (aR' i) x) (xorFin r (fun j => β' i j && gs' j x)))) := by
    intro i; dsimp only [gs']; rw [hgi (removeIdx idx i)]
    congr 1 <;> funext x
    · exact hsub_gate (cL (removeIdx idx i)) (aL (removeIdx idx i)) (α (removeIdx idx i)) x
    · exact hsub_gate (cR (removeIdx idx i)) (aR (removeIdx idx i)) (β (removeIdx idx i)) x
  have hsub_aff : ∀ f, Aff (addWires (vecInputs (2 * r)) gs) f → Aff (addWires (vecInputs (2 * r)) gs') f := by
    refine fun f hf => aff_of_sub_family (fun g hg => ?_) hf
    -- Prove every generator of `addWires (vecInputs (2*r)) gs` is in `Aff (addWires (vecInputs (2*r)) gs')`!
    have hmem : ∀ (k : Nat) (hs : Fin k → Signal (Vec (2 * r))) (g : Signal (Vec (2 * r))),
        addWires (vecInputs (2 * r)) hs g → vecInputs (2 * r) g ∨ ∃ j : Fin k, g = hs j := by
      intro k; induction k with
      | zero => intro _ g hg; exact Or.inl hg
      | succ k ih =>
        intro hs g hg
        rcases hg with hpre | hlast
        · rcases ih (fun i => hs i.castSucc) g hpre with hi | ⟨j, rfl⟩
          · exact Or.inl hi
          · exact Or.inr ⟨j.castSucc, rfl⟩
        · exact Or.inr ⟨⟨k, Nat.lt_succ_self k⟩, hlast⟩
    rcases hmem (r + 1) gs g hg with hin | ⟨j, rfl⟩
    · exact .base g (addWires_base_mem hin)
    · by_cases hj : j = idx
      · subst hj
        have heq : gs j = fun x => xor cr (xor (vdot ar x) (xorFin r (fun i => ρ (removeIdx j i) && gs' i x))) :=
          funext hred_rm
        rw [heq]; exact aff_of_decomp cr ar (fun i => ρ (removeIdx j i))
      · have hgj : gs j = gs' (compressIdx idx j hj) := by
          dsimp only [gs']; rw [removeIdx_compressIdx idx j hj]
        rw [hgj]; exact .base _ (addWires_gate_mem gs' _)
  have hh0' : Aff (addWires (vecInputs (2 * r)) gs') h0 := hsub_aff h0 hh0_aff
  have hLu' : Aff (addWires (vecInputs (2 * r)) gs') Lu := hsub_aff Lu hLu
  have hRv' : Aff (addWires (vecInputs (2 * r)) gs') Rv := hsub_aff Rv hRv
  have hh1' : Aff (addWire (addWires (vecInputs (2 * r)) gs') (mul Lu Rv)) h1 := by
    refine aff_of_sub_family (fun g hg => ?_) hh1_1
    rcases hg with hpre | rfl
    · exact weaken (hsub_aff g (.base g hpre))
    · exact .base _ (Or.inr rfl)
  have ptail : Program 2 (addWires (vecInputs (2 * r)) gs') (fun f => f = h1) :=
    .gate hLu' hRv' (.gate (.konst false) (.konst false) (.done fun f hf => by
      subst hf; exact weaken hh1'))
  exact surplus_zero_two_gate_tail hr gs' cL' cR' aL' aR' α' β' htri' hgi' hq0 hq1 hnd0 hnd1 hnd01 hh0' ptail

/-- **Unused Zero-Feedback Gate Elimination (`unused_zerofb_gate_contra`):**
    For `r ≥ 5`, if gate `idx` of an `(r + 1)`-gate prefix has zero feedback into ALL gates
    AND `h0` does not use `gs idx`, then moving `gs idx` into the 2-gate tail for `h1`
    contradicts `surplus_zero_two_gate_tail`. -/
theorem unused_zerofb_gate_contra {r : Nat} (hr : 5 ≤ r)
    (gs : Fin (r + 1) → Signal (Vec (2 * r)))
    (cL cR : Fin (r + 1) → Bool) (aL aR : Fin (r + 1) → Vec (2 * r))
    (α β : Fin (r + 1) → Fin (r + 1) → Bool)
    (htri : ∀ i j : Fin (r + 1), i.val ≤ j.val → α i j = false ∧ β i j = false)
    (hgi : ∀ i : Fin (r + 1),
      gs i = mul
        (fun x => xor (cL i) (xor (vdot (aL i) x) (xorFin (r + 1) (fun j => α i j && gs j x))))
        (fun x => xor (cR i) (xor (vdot (aR i) x) (xorFin (r + 1) (fun j => β i j && gs j x)))))
    {h0 h1 : Vec (2 * r) → Bool}
    (hq0 : IsQuadratic h0) (hq1 : IsQuadratic h1)
    (hnd0 : Nondegenerate h0) (hnd1 : Nondegenerate h1) (hnd01 : Nondegenerate (plus h0 h1))
    {Lu Rv : Signal (Vec (2 * r))}
    (hLu : Aff (addWires (vecInputs (2 * r)) gs) Lu)
    (hRv : Aff (addWires (vecInputs (2 * r)) gs) Rv)
    (hh1_1 : Aff (addWire (addWires (vecInputs (2 * r)) gs) (mul Lu Rv)) h1)
    (idx : Fin (r + 1))
    (hfb0 : ∀ i : Fin (r + 1), α i idx = false ∧ β i idx = false)
    (hh0_no : Aff (addWires (vecInputs (2 * r)) (fun i : Fin r => gs (removeIdx idx i))) h0) :
    False := by
  let gs' : Fin r → Signal (Vec (2 * r)) := fun i => gs (removeIdx idx i)
  let cL' : Fin r → Bool := fun i => cL (removeIdx idx i)
  let cR' : Fin r → Bool := fun i => cR (removeIdx idx i)
  let aL' : Fin r → Vec (2 * r) := fun i => aL (removeIdx idx i)
  let aR' : Fin r → Vec (2 * r) := fun i => aR (removeIdx idx i)
  let α' : Fin r → Fin r → Bool := fun i j => α (removeIdx idx i) (removeIdx idx j)
  let β' : Fin r → Fin r → Bool := fun i j => β (removeIdx idx i) (removeIdx idx j)
  have htri' : ∀ i j : Fin r, i.val ≤ j.val → α' i j = false ∧ β' i j = false :=
    fun i j hij => htri (removeIdx idx i) (removeIdx idx j) ((removeIdx_le_iff idx i j).mpr hij)
  have hgi' : ∀ i : Fin r,
      gs' i = mul
        (fun x => xor (cL' i) (xor (vdot (aL' i) x) (xorFin r (fun j => α' i j && gs' j x))))
        (fun x => xor (cR' i) (xor (vdot (aR' i) x) (xorFin r (fun j => β' i j && gs' j x)))) := by
    intro i; dsimp only [gs']; rw [hgi (removeIdx idx i)]
    congr 1 <;> funext x
    · congr 2; exact xorFin_removeIdx idx (fun j => α (removeIdx idx i) j && gs j x) (by rw [(hfb0 _).1]; rfl)
    · congr 2; exact xorFin_removeIdx idx (fun j => β (removeIdx idx i) j && gs j x) (by rw [(hfb0 _).2]; rfl)
  let Lidx : Signal (Vec (2 * r)) :=
    fun x => xor (cL idx) (xor (vdot (aL idx) x) (xorFin r (fun j => α idx (removeIdx idx j) && gs' j x)))
  let Ridx : Signal (Vec (2 * r)) :=
    fun x => xor (cR idx) (xor (vdot (aR idx) x) (xorFin r (fun j => β idx (removeIdx idx j) && gs' j x)))
  have hgs_idx : gs idx = mul Lidx Ridx := by
    rw [hgi idx]; congr 1 <;> funext x
    · congr 2; exact xorFin_removeIdx idx (fun j => α idx j && gs j x) (by rw [(hfb0 idx).1]; rfl)
    · congr 2; exact xorFin_removeIdx idx (fun j => β idx j && gs j x) (by rw [(hfb0 idx).2]; rfl)
  have hLidx : Aff (addWires (vecInputs (2 * r)) gs') Lidx := aff_of_decomp (cL idx) (aL idx) _
  have hRidx : Aff (addWires (vecInputs (2 * r)) gs') Ridx := aff_of_decomp (cR idx) (aR idx) _
  have hsub_aff : ∀ f, Aff (addWires (vecInputs (2 * r)) gs) f →
      Aff (addWire (addWires (vecInputs (2 * r)) gs') (mul Lidx Ridx)) f := by
    refine fun f hf => aff_of_sub_family (fun g hg => ?_) hf
    have hmem : ∀ (k : Nat) (hs : Fin k → Signal (Vec (2 * r))) (g : Signal (Vec (2 * r))),
        addWires (vecInputs (2 * r)) hs g → vecInputs (2 * r) g ∨ ∃ j : Fin k, g = hs j := by
      intro k; induction k with
      | zero => intro _ g hg; exact Or.inl hg
      | succ k ih =>
        intro hs g hg
        rcases hg with hpre | hlast
        · rcases ih (fun i => hs i.castSucc) g hpre with hi | ⟨j, rfl⟩
          · exact Or.inl hi
          · exact Or.inr ⟨j.castSucc, rfl⟩
        · exact Or.inr ⟨⟨k, Nat.lt_succ_self k⟩, hlast⟩
    rcases hmem (r + 1) gs g hg with hin | ⟨j, rfl⟩
    · exact weaken (.base g (addWires_base_mem hin))
    · by_cases hj : j = idx
      · subst hj; rw [hgs_idx]; exact .base _ (Or.inr rfl)
      · have hgj : gs j = gs' (compressIdx idx j hj) := by
          dsimp only [gs']; rw [removeIdx_compressIdx idx j hj]
        rw [hgj]; exact weaken (.base _ (addWires_gate_mem gs' _))
  have hLu' := hsub_aff Lu hLu
  have hRv' := hsub_aff Rv hRv
  have hh1' : Aff (addWire (addWire (addWires (vecInputs (2 * r)) gs') (mul Lidx Ridx)) (mul Lu Rv)) h1 := by
    refine aff_of_sub_family (fun g hg => ?_) hh1_1
    rcases hg with hpre | rfl
    · exact weaken (hsub_aff g (.base g hpre))
    · exact .base _ (Or.inr rfl)
  have ptail : Program 2 (addWires (vecInputs (2 * r)) gs') (fun f => f = h1) :=
    .gate hLidx hRidx (.gate hLu' hRv' (.done fun f hf => by subst hf; exact hh1'))
  exact surplus_zero_two_gate_tail hr gs' cL' cR' aL' aR' α' β' htri' hgi' hq0 hq1 hnd0 hnd1 hnd01 hh0_no ptail

/-- Orthogonal complement of a `LinSub m` with respect to `vdot`. -/
def LinSub.ortho {m : Nat} (S : LinSub m) : LinSub m where
  vecs := (allVec m).filter (fun v => S.vecs.all (fun u => !vdot u v))
  nodup := nodup_filter _ (allVec_nodup m)
  zero_mem := List.mem_filter.mpr ⟨mem_allVec m vzero,
    List.all_eq_true.mpr fun u _ => by simp [vdot_zero_right]⟩
  xor_mem := by
    intro v1 hv1 v2 hv2
    have h1 := List.mem_filter.mp hv1
    have h2 := List.mem_filter.mp hv2
    refine List.mem_filter.mpr ⟨mem_allVec m _, List.all_eq_true.mpr fun u hu => ?_⟩
    have hu1 : vdot u v1 = false := by simpa using List.all_eq_true.mp h1.2 u hu
    have hu2 : vdot u v2 = false := by simpa using List.all_eq_true.mp h2.2 u hu
    simp [vdot_xor_right, hu1, hu2]

/-- **Fourier Orthogonality Identity (`LinSub.ortho_mul_eq`):**
    For every linear subspace `S` of `Vec m`, `|S| · |S^⊥| = 2^m`. -/
theorem LinSub.ortho_mul_eq {m : Nat} (S : LinSub m) :
    S.vecs.length * (S.ortho).vecs.length = 2 ^ m := by
  have hway1 : (S.vecs.map (fun u => charSum (allVec m) (fun v => vdot u v))).sum = ((2 ^ m : Nat) : Int) := by
    have hgen : ∀ (l : List (Vec m)), NoDup l →
        (l.map (fun u => charSum (allVec m) (fun v => vdot u v))).sum =
        if vzero ∈ l then ((2 ^ m : Nat) : Int) else 0 := by
      intro l hl
      induction hl with
      | nil => simp
      | @cons a as ha _ ih =>
        simp only [List.map_cons, List.sum_cons]
        by_cases haz : a = vzero
        · subst haz
          have hmem_cons : vzero ∈ vzero :: as := .head _
          simp only [hmem_cons, ↓reduceIte, ha] at ih ⊢
          have hcz : charSum (allVec m) (fun v => vdot vzero v) = ((2 ^ m : Nat) : Int) := by
            rw [charSum_congr _ (g := fun _ => false) (fun v => vdot_zero_left v),
                charSum_const_false, allVec_length]
          omega
        · have hmem_iff : vzero ∈ a :: as ↔ vzero ∈ as := by
            simp only [List.mem_cons]
            constructor
            · rintro (rfl | h); exact absurd rfl haz; exact h
            · exact Or.inr
          have hcz : charSum (allVec m) (fun v => vdot a v) = 0 := by
            have hnz : ∃ v, vdot a v = true := by
              refine Classical.byContradiction fun hno => haz ?_
              funext i
              cases hai : a i
              · rfl
              · exact False.elim (hno ⟨vbasis i, by rw [vdot_vbasis_right, hai]⟩)
            exact charSum_linear_nonzero (fun v => vdot a v) (vdot_xor_right a) hnz
          rw [hcz, Int.zero_add, ih]
          by_cases hmem : vzero ∈ as
          · simp [hmem_iff.mpr hmem, hmem]
          · simp [show ¬vzero ∈ a :: as from fun h => hmem (hmem_iff.mp h), hmem]
    rw [hgen S.vecs S.nodup]; simp [S.zero_mem]
  have hway2 : (S.vecs.map (fun u => charSum (allVec m) (fun v => vdot u v))).sum =
      (S.vecs.length : Int) * ((S.ortho).vecs.length : Int) := by
    have hsw : (S.vecs.map (fun u => charSum (allVec m) (fun v => vdot u v))).sum =
        ((allVec m).map (fun v => charSum S.vecs (fun u => vdot u v))).sum := by
      simp only [charSum]; exact list_sum_int_swap S.vecs (allVec m) (fun u v => character (vdot u v))
    rw [hsw]
    have hgen : ∀ (l : List (Vec m)),
        (l.map (fun v => charSum S.vecs (fun u => vdot u v))).sum =
        (S.vecs.length : Int) * ((l.filter (fun v => S.vecs.all (fun u => !vdot u v))).length : Int) := by
      intro l; induction l with
      | nil => simp
      | cons v vs ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases hk : S.vecs.all (fun u => !vdot u v)
        · have hnz : ∃ u0 ∈ S.vecs, vdot u0 v = true := by
            refine Classical.byContradiction fun hno => ?_
            have hall : S.vecs.all (fun u => !vdot u v) = true :=
              List.all_eq_true.mpr fun u hu => by
                cases hb : vdot u v
                · rfl
                · exact False.elim (hno ⟨u, hu, hb⟩)
            rw [hall] at hk; cases hk
          obtain ⟨u0, hu0S, hu0⟩ := hnz
          have htr := S.charSum_translate u0 hu0S (fun u => vdot u v)
          have hneg : charSum S.vecs (fun u => vdot (vxor u u0) v) = -charSum S.vecs (fun u => vdot u v) := by
            rw [charSum_congr _ (g := fun u => !vdot u v) (fun u => by
              rw [vdot_xor_left, hu0]; cases vdot u v <;> rfl)]
            exact charSum_neg S.vecs _
          have hzero : charSum S.vecs (fun u => vdot u v) = 0 := by omega
          rw [hzero]; simp only [Int.zero_add, Bool.false_eq_true, ↓reduceIte]; exact ih
        · have hall0 : ∀ u ∈ S.vecs, vdot u v = false := fun u hu => by
            simpa using List.all_eq_true.mp hk u hu
          have hfull : charSum S.vecs (fun u => vdot u v) = (S.vecs.length : Int) := by
            have : charSum S.vecs (fun u => vdot u v) = charSum S.vecs (fun _ => false) := by
              simp only [charSum]; congr 1; apply List.map_congr_left; intro u hu; rw [hall0 u hu]
            rw [this, charSum_const_false]
          rw [hfull]; simp only [↓reduceIte, List.length_cons, Int.natCast_add, Int.natCast_one,
            Int.mul_add, Int.mul_one]
          omega
    exact hgen (allVec m)
  have heqI : ((S.vecs.length * (S.ortho).vecs.length : Nat) : Int) = ((2 ^ m : Nat) : Int) := by
    rw [Int.natCast_mul]; omega
  exact Int.ofNat.inj heqI

/-- **Chronological Greedy Basis (`chronological_greedy_basis`):**
    For any `2r + 2` vectors `rows : Fin (2 * r + 2) → Vec (2 * r)` with trivial common kernel,
    chronological greedy selection produces strictly increasing basis indices `basisRow : Fin (2*r) → Fin (2*r+2)`
    and exactly two dependent indices `d1 < d2`, each an `F_2`-linear combination of strictly earlier basis rows. -/
theorem chronological_greedy_basis {r : Nat} (rows : Fin (2 * r + 2) → Vec (2 * r))
    (hker : ∀ v : Vec (2 * r), (∀ s : Fin (2 * r + 2), vdot (rows s) v = false) → v = vzero) :
    ∃ (d1 d2 : Fin (2 * r + 2)) (basisRow : Fin (2 * r) → Fin (2 * r + 2))
      (dep1 dep2 : Fin (2 * r) → Bool),
      d1.val < d2.val ∧
      (∀ u v : Fin (2 * r), u.val < v.val → (basisRow u).val < (basisRow v).val) ∧
      (∀ u : Fin (2 * r), basisRow u ≠ d1 ∧ basisRow u ≠ d2) ∧
      (∀ s : Fin (2 * r + 2), s = d1 ∨ s = d2 ∨ ∃ u : Fin (2 * r), basisRow u = s) ∧
      (∀ u : Fin (2 * r), dep1 u = true → (basisRow u).val < d1.val) ∧
      (∀ u : Fin (2 * r), dep2 u = true → (basisRow u).val < d2.val) ∧
      rows d1 = vxorFin (2 * r) (fun u => vscale (dep1 u) (rows (basisRow u))) ∧
      rows d2 = vxorFin (2 * r) (fun u => vscale (dep2 u) (rows (basisRow u))) := by
  -- Induction on prefix length `t ≤ 2*r + 2`!
  have hstep : ∀ (t : Nat), t ≤ 2 * r + 2 →
      ∃ (B D : List (Fin (2 * r + 2))) (S : LinSub (2 * r)),
        B.length + D.length = t ∧
        S.vecs.length = 2 ^ B.length ∧
        (∀ x ∈ B, x.val < t) ∧ (∀ x ∈ D, x.val < t) ∧
        (∀ i j (hi : i < B.length) (hj : j < B.length), i < j → (B[i]'hi).val < (B[j]'hj).val) ∧
        (∀ i j (hi : i < D.length) (hj : j < D.length), i < j → (D[i]'hi).val < (D[j]'hj).val) ∧
        (∀ s : Fin (2 * r + 2), s.val < t → (s ∈ B ∧ ¬s ∈ D) ∨ (s ∈ D ∧ ¬s ∈ B)) ∧
        (∀ u ∈ S.vecs, ∃ c : Fin (2 * r + 2) → Bool,
          (∀ s, c s = true → s ∈ B) ∧ u = vxorFin (2 * r + 2) (fun s => vscale (c s) (rows s))) ∧
        (∀ s : Fin (2 * r + 2), s.val < t → rows s ∈ S.vecs) ∧
        (∀ d ∈ D, ∃ c : Fin (2 * r + 2) → Bool,
          (∀ s, c s = true → s ∈ B ∧ s.val < d.val) ∧
          rows d = vxorFin (2 * r + 2) (fun s => vscale (c s) (rows s))) := by
    intro t; induction t with
    | zero =>
      intro _
      let S0 : LinSub (2 * r) := {
        vecs := [vzero]
        nodup := .cons (by simp) .nil
        zero_mem := .head _
        xor_mem := by
          intro u hu v hv
          have hu' : u = vzero := by simpa using hu
          have hv' : v = vzero := by simpa using hv
          subst hu'; subst hv'; rw [vxor_self]; exact .head _
      }
      refine ⟨[], [], S0, rfl, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h),
        (fun _ _ hi => nomatch hi), (fun _ _ hi => nomatch hi),
        (fun _ hs => absurd hs (Nat.not_lt_zero _)), ?_,
        (fun _ hs => absurd hs (Nat.not_lt_zero _)), (fun _ h => nomatch h)⟩
      intro u hu
      have hu' : u = vzero := by simpa [S0] using hu
      subst hu'
      refine ⟨fun _ => false, (fun _ h => nomatch h), ?_⟩
      funext i; simp [vxorFin, vscale, xorFin_zero, vzero]
    | succ t ih =>
      intro ht
      obtain ⟨B, D, S, hlen, hSlen, hBlt, hDlt, hBinc, hDinc, hpart, hSrep, hSall, hDrep⟩ :=
        ih (by omega)
      let st : Fin (2 * r + 2) := ⟨t, ht⟩
      have hst_notB : ¬st ∈ B := fun hm => by have := hBlt st hm; dsimp only [st] at this; omega
      have hst_notD : ¬st ∈ D := fun hm => by have := hDlt st hm; dsimp only [st] at this; omega
      by_cases hmem : rows st ∈ S.vecs
      · -- Dependent! Append `st` to `D`.
        obtain ⟨cst, hcstB, hcsteq⟩ := hSrep (rows st) hmem
        refine ⟨B, D ++ [st], S, by simp; omega, hSlen,
          fun x hx => Nat.lt_succ_of_lt (hBlt x hx),
          fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · exact Nat.lt_succ_of_lt (hDlt x h1)
            · have : x = st := by simpa using h2
              subst this; exact Nat.lt_succ_self t,
          hBinc, ?_, ?_, hSrep, ?_, ?_⟩
        · intro i j hi hj hij
          simp only [List.length_append, List.length_singleton] at hi hj
          by_cases hjD : j < D.length
          · have hiD : i < D.length := by omega
            rw [List.getElem_append_left hiD, List.getElem_append_left hjD]
            exact hDinc i j hiD hjD hij
          · have hiD : i < D.length := by omega
            rw [List.getElem_append_left hiD, List.getElem_append_right (by omega : D.length ≤ j)]
            have h0 : j - D.length = 0 := by omega
            simp only [h0, List.getElem_singleton]
            exact hDlt (D[i]'hiD) (List.getElem_mem hiD)
        · intro s hs
          by_cases hslt : s.val < t
          · rcases hpart s hslt with ⟨hb, hnd⟩ | ⟨hd, hnb⟩
            · exact Or.inl ⟨hb, fun hm => by
                rcases List.mem_append.mp hm with h1 | h2
                · exact hnd h1
                · have : s = st := by simpa using h2
                  subst this; exact absurd hslt (Nat.lt_irrefl t)⟩
            · exact Or.inr ⟨List.mem_append.mpr (Or.inl hd), hnb⟩
          · have hse : s = st := Fin.ext (by dsimp only [st]; omega)
            subst hse
            exact Or.inr ⟨List.mem_append.mpr (Or.inr (.head _)), hst_notB⟩
        · intro s hs
          by_cases hslt : s.val < t
          · exact hSall s hslt
          · have hse : s = st := Fin.ext (by dsimp only [st]; omega)
            subst hse; exact hmem
        · intro d hd
          rcases List.mem_append.mp hd with h1 | h2
          · exact hDrep d h1
          · have hde : d = st := by simpa using h2
            subst hde
            exact ⟨cst, fun s hcs => ⟨hcstB s hcs, hBlt s (hcstB s hcs)⟩, hcsteq⟩
      · -- Independent! Append `st` to `B` and double `S`!
        let S' : LinSub (2 * r) := {
          vecs := S.vecs ++ S.vecs.map (vxor (rows st))
          nodup := by
            refine nodup_append S.nodup (nodup_map (vxor_inj_left (rows st)) S.nodup) (fun x hxS hxm => ?_)
            obtain ⟨y, hyS, heq⟩ := List.mem_map.mp hxm
            have hr : rows st = vxor x y := by
              rw [← heq, vxor_cancel_right]
            exact hmem (hr ▸ S.xor_mem x hxS y hyS)
          zero_mem := List.mem_append.mpr (Or.inl S.zero_mem)
          xor_mem := by
            intro u hu v hv
            rcases List.mem_append.mp hu with hu1 | hu2 <;>
            rcases List.mem_append.mp hv with hv1 | hv2
            · exact List.mem_append.mpr (Or.inl (S.xor_mem u hu1 v hv1))
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv2
              refine List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨vxor u y, S.xor_mem u hu1 y hy, ?_⟩))
              rw [vxor_comm (rows st) (vxor u y), vxor_assoc, vxor_comm y (rows st)]
            · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu2
              refine List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨vxor x v, S.xor_mem x hx v hv1, ?_⟩))
              rw [vxor_assoc]
            · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu2
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv2
              have heq : vxor (vxor (rows st) x) (vxor (rows st) y) = vxor x y := by
                funext i; simp only [vxor]
                cases rows st i <;> cases x i <;> cases y i <;> rfl
              rw [heq]; exact List.mem_append.mpr (Or.inl (S.xor_mem x hx y hy))
        }
        refine ⟨B ++ [st], D, S', by simp; omega, ?_,
          fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · exact Nat.lt_succ_of_lt (hBlt x h1)
            · have : x = st := by simpa using h2
              subst this; exact Nat.lt_succ_self t,
          fun x hx => Nat.lt_succ_of_lt (hDlt x hx),
          ?_, hDinc, ?_, ?_, ?_, ?_⟩
        · simp only [S', List.length_append, List.length_map, List.length_singleton, hSlen, Nat.pow_succ]
          omega
        · intro i j hi hj hij
          simp only [List.length_append, List.length_singleton] at hi hj
          by_cases hjB : j < B.length
          · have hiB : i < B.length := by omega
            rw [List.getElem_append_left hiB, List.getElem_append_left hjB]
            exact hBinc i j hiB hjB hij
          · have hiB : i < B.length := by omega
            rw [List.getElem_append_left hiB, List.getElem_append_right (by omega : B.length ≤ j)]
            have h0 : j - B.length = 0 := by omega
            simp only [h0, List.getElem_singleton]
            exact hBlt (B[i]'hiB) (List.getElem_mem hiB)
        · intro s hs
          by_cases hslt : s.val < t
          · rcases hpart s hslt with ⟨hb, hnd⟩ | ⟨hd, hnb⟩
            · exact Or.inl ⟨List.mem_append.mpr (Or.inl hb), hnd⟩
            · exact Or.inr ⟨hd, fun hm => by
                rcases List.mem_append.mp hm with h1 | h2
                · exact hnb h1
                · have : s = st := by simpa using h2
                  subst this; exact absurd hslt (Nat.lt_irrefl t)⟩
          · have hse : s = st := Fin.ext (by dsimp only [st]; omega)
            subst hse
            exact Or.inl ⟨List.mem_append.mpr (Or.inr (.head _)), hst_notD⟩
        · intro u hu
          rcases List.mem_append.mp hu with h1 | h2
          · obtain ⟨c, hcB, hceq⟩ := hSrep u h1
            exact ⟨c, fun s hcs => List.mem_append.mpr (Or.inl (hcB s hcs)), hceq⟩
          · obtain ⟨x, hxS, rfl⟩ := List.mem_map.mp h2
            obtain ⟨c, hcB, hceq⟩ := hSrep x hxS
            let c' : Fin (2 * r + 2) → Bool := fun s => if s = st then true else c s
            refine ⟨c', fun s hcs => ?_, ?_⟩
            · by_cases hse : s = st
              · subst hse; exact List.mem_append.mpr (Or.inr (.head _))
              · simp only [c', hse, ↓reduceIte] at hcs
                exact List.mem_append.mpr (Or.inl (hcB s hcs))
            · rw [hceq]
              have hcst : c st = false := by
                cases h : c st
                · rfl
                · exact False.elim (hst_notB (hcB st h))
              funext i; simp only [vxor, vxorFin]
              have hsplit : xorFin (2 * r + 2) (fun s => vscale (c' s) (rows s) i) =
                  xor (rows st i) (xorFin (2 * r + 2) (fun s => vscale (c s) (rows s) i)) := by
                have hxor : ∀ s, vscale (c' s) (rows s) i =
                    xor (if s = st then rows st i else false) (vscale (c s) (rows s) i) := fun s => by
                  by_cases hse : s = st
                  · subst hse; simp [c', hcst, vscale]
                  · simp [c', hse]
                rw [xorFin_congr hxor, xorFin_xor,
                    xorFin_single st (fun s => if s = st then rows st i else false) (fun s hne => by simp [hne])]
                simp
              exact hsplit.symm
        · intro s hs
          by_cases hslt : s.val < t
          · exact List.mem_append.mpr (Or.inl (hSall s hslt))
          · have hse : s = st := Fin.ext (by dsimp only [st]; omega)
            subst hse
            refine List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨vzero, S.zero_mem, vxor_zero_right _⟩))
        · intro d hd
          obtain ⟨c, hcB, hceq⟩ := hDrep d hd
          exact ⟨c, fun s hcs => ⟨List.mem_append.mpr (Or.inl (hcB s hcs).1), (hcB s hcs).2⟩, hceq⟩
  obtain ⟨B, D, S, hlen, hSlen, _, _, hBinc, hDinc, hpart, _, hSall, hDrep⟩ :=
    hstep (2 * r + 2) (Nat.le_refl _)
  -- `S.ortho` has ONLY `vzero`!
  have hortho1 : (S.ortho).vecs.length = 1 := by
    have hle : (S.ortho).vecs.length ≤ 1 := by
      have := nodup_length_le (S.ortho).nodup (l2 := [vzero]) (fun v hv => by
        have hv' := List.mem_filter.mp hv
        have hall0 := List.all_eq_true.mp hv'.2
        have hvz : v = vzero := hker v fun s => by
          simpa using hall0 (rows s) (hSall s s.isLt)
        subst hvz; exact .head _)
      simpa using this
    have hpos := (S.ortho).length_pos
    omega
  have hS_pow : 2 ^ B.length = 2 ^ (2 * r) := by
    have hm := S.ortho_mul_eq
    rw [hSlen, hortho1, Nat.mul_one] at hm; exact hm
  have hBlen : B.length = 2 * r := by
    refine Classical.byContradiction fun hne => ?_
    by_cases hlt : B.length < 2 * r
    · have := Nat.pow_lt_pow_right (a := 2) (by omega) hlt; omega
    · have hgt : 2 * r < B.length := by omega
      have := Nat.pow_lt_pow_right (a := 2) (by omega) hgt; omega
  have hDlen : D.length = 2 := by omega
  let d1 : Fin (2 * r + 2) := D[0]'(by omega)
  let d2 : Fin (2 * r + 2) := D[1]'(by omega)
  have hd12 : d1.val < d2.val := hDinc 0 1 (by omega) (by omega) (by omega)
  let basisRow : Fin (2 * r) → Fin (2 * r + 2) := fun u => B[u.val]'(by omega)
  have hB_strict : ∀ u v : Fin (2 * r), u.val < v.val → (basisRow u).val < (basisRow v).val :=
    fun u v huv => hBinc u.val v.val (by omega) (by omega) huv
  have hd_mem : ∀ x, x ∈ D ↔ x = d1 ∨ x = d2 := by
    cases hDeq : D with
    | nil => simp [hDeq] at hDlen
    | cons a rest =>
      cases rest with
      | nil => simp [hDeq] at hDlen
      | cons b tail =>
        cases tail with
        | nil =>
          intro x
          have ha : d1 = a := by simp [d1, hDeq]
          have hb : d2 = b := by simp [d2, hDeq]
          simp [ha, hb]
        | cons _ _ => simp [hDeq] at hDlen
  have hB_mem : ∀ x, x ∈ B ↔ ∃ u : Fin (2 * r), basisRow u = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨⟨i, by omega⟩, rfl⟩
    · rintro ⟨u, rfl⟩; exact List.getElem_mem (by omega)
  have hdisj : ∀ u : Fin (2 * r), basisRow u ≠ d1 ∧ basisRow u ≠ d2 := by
    intro u
    have huB : basisRow u ∈ B := (hB_mem _).mpr ⟨u, rfl⟩
    have hnotD : ¬basisRow u ∈ D := by
      rcases hpart (basisRow u) (basisRow u).isLt with ⟨_, hnd⟩ | ⟨_, hnb⟩
      · exact hnd
      · exact absurd huB hnb
    exact ⟨fun e => hnotD ((hd_mem _).mpr (Or.inl e)), fun e => hnotD ((hd_mem _).mpr (Or.inr e))⟩
  have hcov : ∀ s : Fin (2 * r + 2), s = d1 ∨ s = d2 ∨ ∃ u : Fin (2 * r), basisRow u = s := by
    intro s
    rcases hpart s s.isLt with ⟨hb, _⟩ | ⟨hd, _⟩
    · exact Or.inr (Or.inr ((hB_mem s).mp hb))
    · rcases (hd_mem s).mp hd with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  -- Convert `c : Fin (2*r + 2) → Bool` supported on `B` into `dep : Fin (2*r) → Bool`!
  have hconv : ∀ d ∈ D, ∃ dep : Fin (2 * r) → Bool,
      (∀ u, dep u = true → (basisRow u).val < d.val) ∧
      rows d = vxorFin (2 * r) (fun u => vscale (dep u) (rows (basisRow u))) := by
    intro d hd
    obtain ⟨c, hcB, hceq⟩ := hDrep d hd
    refine ⟨fun u => c (basisRow u), fun u hu => (hcB (basisRow u) hu).2, ?_⟩
    rw [hceq]
    -- Show `vxorFin (2*r + 2)` of `c s · rows s` equals `vxorFin (2*r)` of `c (basisRow u) · rows (basisRow u)`!
    funext i; simp only [vxorFin]
    -- Prove `xorFin (2*r + 2) F = xorFin (2*r) (fun u => F (basisRow u))` whenever `F d1 = false ∧ F d2 = false`!
    have hcd1 : c d1 = false := by
      cases h : c d1
      · rfl
      · exfalso
        have hd1B := (hcB d1 h).1
        rcases hpart d1 d1.isLt with ⟨_, hnd⟩ | ⟨_, hnb⟩
        · exact hnd ((hd_mem d1).mpr (Or.inl rfl))
        · exact hnb hd1B
    have hcd2 : c d2 = false := by
      cases h : c d2
      · rfl
      · exfalso
        have hd2B := (hcB d2 h).1
        rcases hpart d2 d2.isLt with ⟨_, hnd⟩ | ⟨_, hnb⟩
        · exact hnd ((hd_mem d2).mpr (Or.inr rfl))
        · exact hnb hd2B
    -- Use `xorFin_removeIdx` twice! First remove `d2`, then remove `d1`!
    let F : Fin (2 * r + 2) → Bool := fun s => vscale (c s) (rows s) i
    have hFd2 : F d2 = false := by simp [F, hcd2, vscale]
    rw [xorFin_removeIdx d2 F hFd2]
    let d1' : Fin (2 * r + 1) := ⟨d1.val, by omega⟩
    have hd1'_rm : removeIdx d2 d1' = d1 := by
      apply Fin.ext; unfold removeIdx; simp [d1', hd12]
    have hFd1' : F (removeIdx d2 d1') = false := by rw [hd1'_rm]; simp [F, hcd1, vscale]
    rw [xorFin_removeIdx d1' (fun j => F (removeIdx d2 j)) hFd1']
    -- Now prove `∀ u : Fin (2 * r), removeIdx d2 (removeIdx d1' u) = basisRow u`!
    -- Both `u ↦ removeIdx d2 (removeIdx d1' u)` and `basisRow` are strictly increasing bijections
    -- `Fin (2*r) → {s : Fin (2*r + 2) | s ≠ d1 ∧ s ≠ d2}`, hence EQUAL!
    let g : Fin (2 * r) → Fin (2 * r + 2) := fun u => removeIdx d2 (removeIdx d1' u)
    have hg_strict : ∀ u v : Fin (2 * r), u.val < v.val → (g u).val < (g v).val := by
      intro u v huv
      exact (removeIdx_lt_iff d2 _ _).mpr ((removeIdx_lt_iff d1' u v).mpr huv)
    have hg_ne : ∀ u : Fin (2 * r), g u ≠ d1 ∧ g u ≠ d2 := by
      intro u
      refine ⟨fun heq => ?_, removeIdx_ne d2 _⟩
      have h1 : removeIdx d2 (removeIdx d1' u) = removeIdx d2 d1' := by rw [hd1'_rm]; exact heq
      have h2 : removeIdx d1' u = d1' := by
        apply Fin.ext
        have hlt := removeIdx_lt_iff d2 (removeIdx d1' u) d1'
        have hgt := removeIdx_lt_iff d2 d1' (removeIdx d1' u)
        omega
      exact removeIdx_ne d1' u h2
    have hg_eq : ∀ u : Fin (2 * r), g u = basisRow u := by
      -- Prove by strong induction on `u.val` that `(g u).val = (basisRow u).val`!
      have hval : ∀ (k : Nat) (hk : k < 2 * r), (g ⟨k, hk⟩).val = (basisRow ⟨k, hk⟩).val := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hle1 : (basisRow ⟨0, hk⟩).val ≤ (g ⟨0, hk⟩).val := by
            rcases hcov (g ⟨0, hk⟩) with h1 | h2 | ⟨v, hv⟩
            · exact absurd h1 (hg_ne _).1
            · exact absurd h2 (hg_ne _).2
            · rw [← hv]
              by_cases hv0 : v.val = 0
              · have : v = ⟨0, hk⟩ := Fin.ext hv0; subst this; exact Nat.le_refl _
              · exact Nat.le_of_lt (hB_strict ⟨0, hk⟩ v (by dsimp only; omega))
          have hle2 : (g ⟨0, hk⟩).val ≤ (basisRow ⟨0, hk⟩).val := by
            have him : ∃ v : Fin (2 * r), g v = basisRow ⟨0, hk⟩ := by
              have hne2 := (hdisj ⟨0, hk⟩).2
              let j := compressIdx d2 (basisRow ⟨0, hk⟩) hne2
              have hne1 : j ≠ d1' := fun e => (hdisj ⟨0, hk⟩).1 (by
                have hrm := removeIdx_compressIdx d2 (basisRow ⟨0, hk⟩) hne2
                change removeIdx d2 j = basisRow ⟨0, hk⟩ at hrm
                rw [← hrm, e, hd1'_rm])
              exact ⟨compressIdx d1' j hne1, by
                dsimp only [g]; rw [removeIdx_compressIdx, removeIdx_compressIdx]⟩
            obtain ⟨v, hv⟩ := him
            rw [← hv]
            by_cases hv0 : v.val = 0
            · have : v = ⟨0, hk⟩ := Fin.ext hv0; subst this; exact Nat.le_refl _
            · exact Nat.le_of_lt (hg_strict ⟨0, hk⟩ v (by dsimp only; omega))
          omega
        | succ k ih =>
          intro hk
          have hk0 : k < 2 * r := by omega
          have hprev := ih hk0
          have hle1 : (basisRow ⟨k + 1, hk⟩).val ≤ (g ⟨k + 1, hk⟩).val := by
            rcases hcov (g ⟨k + 1, hk⟩) with h1 | h2 | ⟨v, hv⟩
            · exact absurd h1 (hg_ne _).1
            · exact absurd h2 (hg_ne _).2
            · rw [← hv]
              have hgt : k < v.val := by
                refine Classical.byContradiction fun hle => ?_
                have hlv : v.val ≤ k := by omega
                have h1 : (basisRow v).val ≤ (basisRow ⟨k, hk0⟩).val := by
                  by_cases hve : v.val = k
                  · have : v = ⟨k, hk0⟩ := Fin.ext hve; rw [this]; exact Nat.le_refl _
                  · exact Nat.le_of_lt (hB_strict v ⟨k, hk0⟩ (by dsimp only; omega))
                have h2 : (g ⟨k, hk0⟩).val < (g ⟨k + 1, hk⟩).val := hg_strict ⟨k, hk0⟩ ⟨k + 1, hk⟩ (by dsimp only; omega)
                omega
              by_cases hve : v.val = k + 1
              · have : v = ⟨k + 1, hk⟩ := Fin.ext hve; rw [this]; exact Nat.le_refl _
              · exact Nat.le_of_lt (hB_strict ⟨k + 1, hk⟩ v (by dsimp only; omega))
          have hle2 : (g ⟨k + 1, hk⟩).val ≤ (basisRow ⟨k + 1, hk⟩).val := by
            have hne2 := (hdisj ⟨k + 1, hk⟩).2
            let j := compressIdx d2 (basisRow ⟨k + 1, hk⟩) hne2
            have hne1 : j ≠ d1' := fun e => (hdisj ⟨k + 1, hk⟩).1 (by
              have hrm := removeIdx_compressIdx d2 (basisRow ⟨k + 1, hk⟩) hne2
              change removeIdx d2 j = basisRow ⟨k + 1, hk⟩ at hrm
              rw [← hrm, e, hd1'_rm])
            let v := compressIdx d1' j hne1
            have hv : g v = basisRow ⟨k + 1, hk⟩ := by
              dsimp only [g, v, j]; rw [removeIdx_compressIdx, removeIdx_compressIdx]
            rw [← hv]
            have hgt : k < v.val := by
              refine Classical.byContradiction fun hle => ?_
              have hlv : v.val ≤ k := by omega
              have h1 : (g v).val ≤ (g ⟨k, hk0⟩).val := by
                by_cases hve : v.val = k
                · have : v = ⟨k, hk0⟩ := Fin.ext hve; rw [this]; exact Nat.le_refl _
                · exact Nat.le_of_lt (hg_strict v ⟨k, hk0⟩ (by dsimp only; omega))
              have h2 : (basisRow ⟨k, hk0⟩).val < (basisRow ⟨k + 1, hk⟩).val :=
                hB_strict ⟨k, hk0⟩ ⟨k + 1, hk⟩ (by dsimp only; omega)
              omega
            by_cases hve : v.val = k + 1
            · have : v = ⟨k + 1, hk⟩ := Fin.ext hve; rw [this]; exact Nat.le_refl _
            · exact Nat.le_of_lt (hg_strict ⟨k + 1, hk⟩ v (by dsimp only; omega))
          omega
      intro u; exact Fin.ext (hval u.val u.isLt)
    exact xorFin_congr fun u => by change F (g u) = F (basisRow u); rw [hg_eq u]
  obtain ⟨dep1, hdep1_lt, hdep1_eq⟩ := hconv d1 ((hd_mem d1).mpr (Or.inl rfl))
  obtain ⟨dep2, hdep2_lt, hdep2_eq⟩ := hconv d2 ((hd_mem d2).mpr (Or.inr rfl))
  exact ⟨d1, d2, basisRow, dep1, dep2, hd12, hB_strict, hdisj, hcov, hdep1_lt, hdep2_lt, hdep1_eq, hdep2_eq⟩

/-- Packaged **Triangular Port Bijection** for an `(r + 1)`-gate prefix computing nondegenerate `h0`. -/
structure SurplusOnePortForm (r : Nat) (gs : Fin (r + 1) → Signal (Vec (2 * r)))
    (α β : Fin (r + 1) → Fin (r + 1) → Bool) where
  d1 : Fin (2 * r + 2)
  d2 : Fin (2 * r + 2)
  hd12 : d1.val < d2.val
  basisRow : Fin (2 * r) → Fin (2 * r + 2)
  hB_strict : ∀ u v : Fin (2 * r), u.val < v.val → (basisRow u).val < (basisRow v).val
  hB_ne : ∀ u : Fin (2 * r), basisRow u ≠ d1 ∧ basisRow u ≠ d2
  hB_cov : ∀ s : Fin (2 * r + 2), s = d1 ∨ s = d2 ∨ ∃ u : Fin (2 * r), basisRow u = s
  M : Vec (2 * r) → Vec (2 * r)
  A : Vec (2 * r) → Vec (2 * r)
  hMA : ∀ t, M (A t) = t
  hAM : ∀ x, A (M x) = x
  hM_lin : ∀ x y, M (vxor x y) = vxor (M x) (M y)
  hA_lin : ∀ t1 t2, A (vxor t1 t2) = vxor (A t1) (A t2)
  x0 : Vec (2 * r)
  fb : Fin (r + 1) → Vec (2 * r)
  N : Fin (r + 1) → Vec (2 * r)
  hN_def : ∀ j, N j = A (fb j)
  hfb_spec : ∀ j u, fb j u =
    if (basisRow u).val % 2 == 0
    then α ⟨(basisRow u).val / 2, by omega⟩ j
    else β ⟨(basisRow u).val / 2, by omega⟩ j
  hfb_tri : ∀ j u, (basisRow u).val / 2 ≤ j.val → fb j u = false
  gStar : Vec (2 * r) → Fin (r + 1) → Bool
  Φ : Vec (2 * r) → Vec (2 * r)
  Ψ : Vec (2 * r) → Vec (2 * r)
  hΨ_def : ∀ t, Ψ t = vxor x0 (vxor (A t) (vxorFin (r + 1) (fun j => vscale (gStar t j) (N j))))
  hΦΨ : ∀ t, Φ (Ψ t) = t
  hΨΦ : ∀ x, Ψ (Φ x) = x
  hgs_star : ∀ t i, gs i (Ψ t) = gStar t i
  -- Exact port formulas for clean gates (`i ≠ p` and `i ≠ q`), `p`, and `q`!
  const1 : Bool
  dep1 : Fin (2 * r) → Bool
  fbD1 : Fin (r + 1) → Bool
  hdep1_lt : ∀ u, dep1 u = true → (basisRow u).val < d1.val
  hfbD1_tri : ∀ j, d1.val / 2 ≤ j.val → fbD1 j = false
  const2 : Bool
  dep2 : Fin (2 * r) → Bool
  fbD2 : Fin (r + 1) → Bool
  hdep2_lt : ∀ u, dep2 u = true → (basisRow u).val < d2.val
  hfbD2_tri : ∀ j, d2.val / 2 ≤ j.val → fbD2 j = false
  hport_clean : ∀ (i : Fin (r + 1)) (uL uR : Fin (2 * r)),
    (basisRow uL).val = 2 * i.val → (basisRow uR).val = 2 * i.val + 1 →
    ∀ t, gStar t i = (t uL && t uR)
  hport_eq : d1.val / 2 = d2.val / 2 →
    ∀ t, gStar t ⟨d1.val / 2, by omega⟩ =
      (xor const1 (xor (xorFin (2 * r) (fun u => dep1 u && t u))
                       (xorFin (r + 1) (fun j => fbD1 j && gStar t j))) &&
       xor const2 (xor (xorFin (2 * r) (fun u => dep2 u && t u))
                       (xorFin (r + 1) (fun j => fbD2 j && gStar t j))))
  hport_lt_p : d1.val / 2 < d2.val / 2 →
    ∀ (up : Fin (2 * r)), (basisRow up).val / 2 = d1.val / 2 →
    ∀ t, gStar t ⟨d1.val / 2, by omega⟩ =
      (t up && xor (xor const1 (dep1 up))
        (xor (xorFin (2 * r) (fun u => (if u = up then false else dep1 u) && t u))
             (xorFin (r + 1) (fun j => fbD1 j && gStar t j))))
  hport_lt_q : d1.val / 2 < d2.val / 2 →
    ∀ (uq : Fin (2 * r)), (basisRow uq).val / 2 = d2.val / 2 →
    ∀ t, gStar t ⟨d2.val / 2, by omega⟩ =
      (t uq && xor (xor const2 (dep2 uq))
        (xor (xorFin (2 * r) (fun u => (if u = uq then false else dep2 u) && t u))
             (xorFin (r + 1) (fun j => fbD2 j && gStar t j))))
  -- Also remember raw non-basis feedback rows for `unused_zerofb_gate_contra`!
  hraw_fbD1 : ∀ j, fbD1 j = xor
    (if d1.val % 2 == 0 then α ⟨d1.val / 2, by omega⟩ j else β ⟨d1.val / 2, by omega⟩ j)
    (xorFin (2 * r) (fun u => dep1 u && fb j u))
  hraw_fbD2 : ∀ j, fbD2 j = xor
    (if d2.val % 2 == 0 then α ⟨d2.val / 2, by omega⟩ j else β ⟨d2.val / 2, by omega⟩ j)
    (xorFin (2 * r) (fun u => dep2 u && fb j u))

/-- Construction of `SurplusOnePortForm` for any `(r + 1)`-gate prefix computing nondegenerate `h0`. -/
theorem exists_port_form {r : Nat}
    (gs : Fin (r + 1) → Signal (Vec (2 * r)))
    (cL cR : Fin (r + 1) → Bool) (aL aR : Fin (r + 1) → Vec (2 * r))
    (α β : Fin (r + 1) → Fin (r + 1) → Bool)
    (htri : ∀ i j : Fin (r + 1), i.val ≤ j.val → α i j = false ∧ β i j = false)
    (hgi : ∀ i : Fin (r + 1),
      gs i = mul
        (fun x => xor (cL i) (xor (vdot (aL i) x) (xorFin (r + 1) (fun j => α i j && gs j x))))
        (fun x => xor (cR i) (xor (vdot (aR i) x) (xorFin (r + 1) (fun j => β i j && gs j x)))))
    {h0 : Vec (2 * r) → Bool} (hnd0 : Nondegenerate h0)
    (hh0_aff : Aff (addWires (vecInputs (2 * r)) gs) h0) :
    Nonempty (SurplusOnePortForm r gs α β) := by
  let rows : Fin (2 * r + 2) → Vec (2 * r) := fun s =>
    if s.val % 2 == 0 then aL ⟨s.val / 2, by omega⟩ else aR ⟨s.val / 2, by omega⟩
  let rowConst : Fin (2 * r + 2) → Bool := fun s =>
    if s.val % 2 == 0 then cL ⟨s.val / 2, by omega⟩ else cR ⟨s.val / 2, by omega⟩
  let rowFb : Fin (2 * r + 2) → Fin (r + 1) → Bool := fun s j =>
    if s.val % 2 == 0 then α ⟨s.val / 2, by omega⟩ j else β ⟨s.val / 2, by omega⟩ j
  let rowPort : Fin (2 * r + 2) → Vec (2 * r) → Bool := fun s x =>
    xor (rowConst s) (xor (vdot (rows s) x) (xorFin (r + 1) (fun j => rowFb s j && gs j x)))
  have hrowFb_tri : ∀ s j, s.val / 2 ≤ j.val → rowFb s j = false := by
    intro s j hsj
    have h := htri ⟨s.val / 2, by omega⟩ j hsj
    dsimp only [rowFb]; cases s.val % 2 == 0 <;> simp [h.1, h.2]
  have hgs_rows : ∀ i : Fin (r + 1), ∀ x,
      gs i x = (rowPort ⟨2 * i.val, by omega⟩ x && rowPort ⟨2 * i.val + 1, by omega⟩ x) := by
    intro i x
    rw [hgi i]; dsimp only [mul, rowPort, rowConst, rows, rowFb]
    have h1 : (2 * i.val) % 2 = 0 := by omega
    have h2 : (2 * i.val) / 2 = i.val := by omega
    have h3 : (2 * i.val + 1) % 2 = 1 := by omega
    have h4 : (2 * i.val + 1) / 2 = i.val := by omega
    simp only [h1, h3, beq_self_eq_true, ↓reduceIte]
    have hf1 : (⟨(2 * i.val) / 2, by omega⟩ : Fin (r + 1)) = i := Fin.ext h2
    have hf2 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin (r + 1)) = i := Fin.ext h4
    have hne : (1 == 0) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hf1, hf2]
  -- Prove common kernel of `rows` is trivial from `hnd0`!
  have hker : ∀ v : Vec (2 * r), (∀ s, vdot (rows s) v = false) → v = vzero := by
    intro v hv
    obtain ⟨c0, a0, γ, hh0_eq⟩ := aff_addWires_decomp hh0_aff
    have hgs_inv : ∀ (k : Nat) (hk : k < r + 1) (x : Vec (2 * r)), gs ⟨k, hk⟩ (vxor x v) = gs ⟨k, hk⟩ x := by
      intro k
      refine Nat.strongRecOn (motive := fun k => ∀ (hk : k < r + 1) (x : Vec (2 * r)), gs ⟨k, hk⟩ (vxor x v) = gs ⟨k, hk⟩ x) k fun k ih hk x => ?_
      have hport_inv : ∀ (s : Fin (2 * r + 2)), s.val / 2 = k → rowPort s (vxor x v) = rowPort s x := by
        intro s hs
        dsimp only [rowPort]
        rw [vdot_xor_right, hv s, Bool.xor_false]
        congr 2
        exact xorFin_congr fun j => by
          by_cases hjk : j.val < k
          · rw [ih j.val hjk j.isLt x]
          · have h0 := hrowFb_tri s j (by omega); simp [h0]
      rw [hgs_rows ⟨k, hk⟩, hgs_rows ⟨k, hk⟩,
          hport_inv ⟨2 * k, by omega⟩ (by dsimp only; omega),
          hport_inv ⟨2 * k + 1, by omega⟩ (by dsimp only; omega)]
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨u, hu⟩ := hnd0 v hne
    have hp0 : polar h0 u v = false := by
      simp only [polar, hh0_eq, vdot_xor_right, vdot_zero_right]
      have h1 : ∀ i, gs i (vxor u v) = gs i u := fun i => hgs_inv i.val i.isLt u
      have h2 : ∀ i, gs i v = gs i vzero := fun i => by
        have := hgs_inv i.val i.isLt vzero; rwa [vxor_zero_left] at this
      have hxf1 : xorFin (r + 1) (fun i => γ i && gs i (vxor u v)) =
          xorFin (r + 1) (fun i => γ i && gs i u) := xorFin_congr fun i => by rw [h1 i]
      have hxf2 : xorFin (r + 1) (fun i => γ i && gs i v) =
          xorFin (r + 1) (fun i => γ i && gs i vzero) := xorFin_congr fun i => by rw [h2 i]
      rw [hxf1, hxf2]
      generalize c0 = vc; generalize vdot a0 u = vu; generalize vdot a0 v = vv
      generalize xorFin (r + 1) (fun i => γ i && gs i u) = su
      generalize xorFin (r + 1) (fun i => γ i && gs i vzero) = s0
      cases vc <;> cases vu <;> cases vv <;> cases su <;> cases s0 <;> rfl
    rw [hp0] at hu; cases hu
  obtain ⟨d1, d2, basisRow, dep1, dep2, hd12, hB_strict, hB_ne, hB_cov, hdep1_lt, hdep2_lt, hdep1_eq, hdep2_eq⟩ :=
    chronological_greedy_basis rows hker
  let M : Vec (2 * r) → Vec (2 * r) := fun x u => vdot (rows (basisRow u)) x
  have hM_lin : ∀ x y, M (vxor x y) = vxor (M x) (M y) := fun x y =>
    funext fun u => vdot_xor_right (rows (basisRow u)) x y
  have hM_ker : ∀ x, M x = vzero → x = vzero := by
    intro x hx
    have hdot : ∀ (n : Nat) (F : Fin n → Vec (2 * r)),
        vdot (vxorFin n F) x = xorFin n (fun u => vdot (F u) x) := by
      intro n F; simp only [vdot, vxorFin]
      have h1 : xorFin (2 * r) (fun i => xorFin n (fun u => F u i) && x i) =
          xorFin (2 * r) (fun i => xorFin n (fun u => F u i && x i)) :=
        xorFin_congr fun i => by
          rw [Bool.and_comm, ← xorFin_and_left]
          exact xorFin_congr fun u => Bool.and_comm _ _
      rw [h1, xorFin_comm]
    refine hker x fun s => ?_
    rcases hB_cov s with rfl | rfl | ⟨u, rfl⟩
    · rw [hdep1_eq, hdot]
      rw [xorFin_congr fun u => by
        have hmu : vdot (rows (basisRow u)) x = false := congrFun hx u
        cases dep1 u
        · rw [vscale_false, vdot_zero_left]
        · rw [vscale_true, hmu]]
      exact xorFin_zero (2 * r)
    · rw [hdep2_eq, hdot]
      rw [xorFin_congr fun u => by
        have hmu : vdot (rows (basisRow u)) x = false := congrFun hx u
        cases dep2 u
        · rw [vscale_false, vdot_zero_left]
        · rw [vscale_true, hmu]]
      exact xorFin_zero (2 * r)
    · exact congrFun hx u
  obtain ⟨A, hMA, hAM, hA_lin, _⟩ := lin_inv_of_ker_trivial M hM_lin hM_ker
  let c0Vec : Vec (2 * r) := fun u => rowConst (basisRow u)
  let x0 : Vec (2 * r) := A c0Vec
  let fb : Fin (r + 1) → Vec (2 * r) := fun j u => rowFb (basisRow u) j
  let N : Fin (r + 1) → Vec (2 * r) := fun j => A (fb j)
  let const1 : Bool := xor (rowConst d1) (xorFin (2 * r) (fun u => dep1 u && rowConst (basisRow u)))
  let const2 : Bool := xor (rowConst d2) (xorFin (2 * r) (fun u => dep2 u && rowConst (basisRow u)))
  let fbD1 : Fin (r + 1) → Bool := fun j => xor (rowFb d1 j) (xorFin (2 * r) (fun u => dep1 u && fb j u))
  let fbD2 : Fin (r + 1) → Bool := fun j => xor (rowFb d2 j) (xorFin (2 * r) (fun u => dep2 u && fb j u))
  have hfb_tri : ∀ j u, (basisRow u).val / 2 ≤ j.val → fb j u = false :=
    fun j u hle => hrowFb_tri (basisRow u) j hle
  have hfbD1_tri : ∀ j, d1.val / 2 ≤ j.val → fbD1 j = false := by
    intro j hj
    dsimp only [fbD1]
    rw [hrowFb_tri d1 j hj, Bool.false_xor]
    rw [xorFin_congr fun u => by
      cases hd : dep1 u
      · rfl
      · have hlt := hdep1_lt u hd
        have hle : (basisRow u).val / 2 ≤ j.val := by omega
        rw [hfb_tri j u hle]; rfl]
    exact xorFin_zero (2 * r)
  have hfbD2_tri : ∀ j, d2.val / 2 ≤ j.val → fbD2 j = false := by
    intro j hj
    dsimp only [fbD2]
    rw [hrowFb_tri d2 j hj, Bool.false_xor]
    rw [xorFin_congr fun u => by
      cases hd : dep2 u
      · rfl
      · have hlt := hdep2_lt u hd
        have hle : (basisRow u).val / 2 ≤ j.val := by omega
        rw [hfb_tri j u hle]; rfl]
    exact xorFin_zero (2 * r)
  -- Inverse map on basis rows: given `s` not `d1, d2`, find its unique `u`.
  have hB_inj : ∀ u v : Fin (2 * r), basisRow u = basisRow v → u = v := by
    intro u v heq
    apply Fin.ext
    by_cases hlt : u.val < v.val
    · have := hB_strict u v hlt; rw [heq] at this; omega
    · by_cases hgt : v.val < u.val
      · have := hB_strict v u hgt; rw [heq] at this; omega
      · omega
  let findBasis : Fin (2 * r + 2) → Option (Fin (2 * r)) := fun s =>
    (List.finRange (2 * r)).find? (fun u => decide (basisRow u = s))
  have hfind_some : ∀ u : Fin (2 * r), findBasis (basisRow u) = some u := by
    intro u
    cases hf : findBasis (basisRow u) with
    | none =>
      have hnone := List.find?_eq_none.mp hf u (List.mem_finRange u)
      simp at hnone
    | some v =>
      have hv := List.find?_some hf
      have heq : basisRow v = basisRow u := of_decide_eq_true hv
      rw [hB_inj v u heq]
  have hfind_none : ∀ s, (s = d1 ∨ s = d2) → findBasis s = none := by
    intro s hs
    refine List.find?_eq_none.mpr fun u _ => ?_
    simp only [decide_eq_true_eq]
    rcases hs with rfl | rfl
    · exact (hB_ne u).1
    · exact (hB_ne u).2
  -- Define `gStar (t : Vec (2 * r))` recursively on gate index `k = 0 .. r`!
  let portOf (t : Vec (2 * r)) (prev : Fin (r + 1) → Bool) (s : Fin (2 * r + 2)) : Bool :=
    if s = d1 then
      xor const1 (xor (xorFin (2 * r) (fun u => dep1 u && t u))
                      (xorFin (r + 1) (fun j => fbD1 j && if j.val < s.val / 2 then prev j else false)))
    else if s = d2 then
      xor const2 (xor (xorFin (2 * r) (fun u => dep2 u && t u))
                      (xorFin (r + 1) (fun j => fbD2 j && if j.val < s.val / 2 then prev j else false)))
    else match findBasis s with
      | some u => t u
      | none => false
  let gStarStep (t : Vec (2 * r)) (n : Nat) (prev : Fin (r + 1) → Bool) : Fin (r + 1) → Bool :=
    fun i =>
      if i.val < n then prev i
      else if i.val = n then
        portOf t prev ⟨2 * i.val, by omega⟩ && portOf t prev ⟨2 * i.val + 1, by omega⟩
      else false
  let gStarAux (t : Vec (2 * r)) : Nat → (Fin (r + 1) → Bool) :=
    Nat.rec (fun _ => false) (fun n prev => gStarStep t n prev)
  have hgStarAux_stable : ∀ (t : Vec (2 * r)) (m n : Nat) (hmn : n ≤ m) (i : Fin (r + 1)),
      i.val < n → gStarAux t m i = gStarAux t n i := by
    intro t m
    induction m with
    | zero => intro n hmn i hi; omega
    | succ m ih =>
      intro n hmn i hi
      by_cases hnm : n = m + 1
      · subst hnm; rfl
      · have hle : n ≤ m := by omega
        have him : i.val < m := by omega
        change gStarStep t m (gStarAux t m) i = gStarAux t n i
        simp only [gStarStep, him, ↓reduceIte]
        exact ih n hle i hi
  let gStar : Vec (2 * r) → Fin (r + 1) → Bool := fun t i => gStarAux t (r + 1) i
  have hgStar_unfold : ∀ (t : Vec (2 * r)) (i : Fin (r + 1)),
      gStar t i =
      (portOf t (gStar t) ⟨2 * i.val, by omega⟩ &&
       portOf t (gStar t) ⟨2 * i.val + 1, by omega⟩) := by
    intro t i
    have h1 : gStar t i = gStarAux t (i.val + 1) i :=
      hgStarAux_stable t (r + 1) (i.val + 1) i.isLt i (Nat.lt_succ_self i.val)
    rw [h1]
    change gStarStep t i.val (gStarAux t i.val) i = _
    have hnot : ¬(i.val < i.val) := Nat.lt_irrefl i.val
    simp only [gStarStep, hnot, ↓reduceIte]
    have hport_congr : ∀ (s : Fin (2 * r + 2)), s.val / 2 = i.val →
        portOf t (gStarAux t i.val) s = portOf t (gStar t) s := by
      intro s hs; dsimp only [portOf]
      split
      · congr 2; exact xorFin_congr fun j => by
          by_cases hlt : j.val < s.val / 2
          · have hlt' : j.val < i.val := by omega
            simp only [hlt, ↓reduceIte]
            have hst := hgStarAux_stable t (r + 1) i.val (by omega) j hlt'
            exact congrArg (fbD1 j && ·) hst.symm
          · simp [hlt]
      · split
        · congr 2; exact xorFin_congr fun j => by
            by_cases hlt : j.val < s.val / 2
            · have hlt' : j.val < i.val := by omega
              simp only [hlt, ↓reduceIte]
              have hst := hgStarAux_stable t (r + 1) i.val (by omega) j hlt'
              exact congrArg (fbD2 j && ·) hst.symm
            · simp [hlt]
        · rfl
    rw [hport_congr ⟨2 * i.val, by omega⟩ (by dsimp only; omega),
        hport_congr ⟨2 * i.val + 1, by omega⟩ (by dsimp only; omega)]
  -- Rewrite `portOf` cleanly for `d1`, `d2`, and `basisRow u`!
  have hportOf_basis : ∀ t u,
      portOf t (gStar t) (basisRow u) = t u := by
    intro t u
    have hne := hB_ne u
    simp only [portOf, hne.1, hne.2, ↓reduceIte, hfind_some u]
  have hportOf_d1 : ∀ t,
      portOf t (gStar t) d1 =
      xor const1 (xor (xorFin (2 * r) (fun u => dep1 u && t u))
                      (xorFin (r + 1) (fun j => fbD1 j && gStar t j))) := by
    intro t; simp only [portOf, ↓reduceIte]
    congr 2; exact xorFin_congr fun j => by
      by_cases hj : j.val < d1.val / 2
      · simp [hj]
      · have h0 := hfbD1_tri j (by omega); simp [h0]
  have hportOf_d2 : ∀ t,
      portOf t (gStar t) d2 =
      xor const2 (xor (xorFin (2 * r) (fun u => dep2 u && t u))
                      (xorFin (r + 1) (fun j => fbD2 j && gStar t j))) := by
    intro t
    have hne : d2 ≠ d1 := fun e => by rw [e] at hd12; omega
    simp only [portOf, hne, ↓reduceIte]
    congr 2; exact xorFin_congr fun j => by
      by_cases hj : j.val < d2.val / 2
      · simp [hj]
      · have h0 := hfbD2_tri j (by omega); simp [h0]
  let Φ : Vec (2 * r) → Vec (2 * r) := fun x u => rowPort (basisRow u) x
  let Ψ : Vec (2 * r) → Vec (2 * r) := fun t =>
    vxor x0 (vxor (A t) (vxorFin (r + 1) (fun j => vscale (gStar t j) (N j))))
  -- Express `rowPort d1 x` and `rowPort d2 x` in terms of `Φ x` and `gs j x`!
  have hrowPort_dep : ∀ (d : Fin (2 * r + 2)) (dep : Fin (2 * r) → Bool),
      rows d = vxorFin (2 * r) (fun u => vscale (dep u) (rows (basisRow u))) →
      ∀ x, rowPort d x =
        xor (xor (rowConst d) (xorFin (2 * r) (fun u => dep u && rowConst (basisRow u))))
          (xor (xorFin (2 * r) (fun u => dep u && Φ x u))
               (xorFin (r + 1) (fun j => xor (rowFb d j) (xorFin (2 * r) (fun u => dep u && fb j u)) && gs j x))) := by
    intro d dep hdeq x
    dsimp only [rowPort, Φ]
    have hdot : vdot (rows d) x = xorFin (2 * r) (fun u => dep u && vdot (rows (basisRow u)) x) := by
      rw [hdeq]; simp only [vdot, vxorFin]
      have h1 : xorFin (2 * r) (fun i => xorFin (2 * r) (fun u => vscale (dep u) (rows (basisRow u)) i) && x i) =
          xorFin (2 * r) (fun i => xorFin (2 * r) (fun u => dep u && (rows (basisRow u) i && x i))) :=
        xorFin_congr fun i => by
          rw [Bool.and_comm, ← xorFin_and_left]
          exact xorFin_congr fun u => by simp only [vscale]; cases dep u <;> cases rows (basisRow u) i <;> cases x i <;> rfl
      rw [h1, xorFin_comm]
      exact xorFin_congr fun u => by rw [← xorFin_and_left]
    rw [hdot]
    have hΦ_exp : xorFin (2 * r) (fun u => dep u && rowPort (basisRow u) x) =
        xor (xorFin (2 * r) (fun u => dep u && rowConst (basisRow u)))
          (xor (xorFin (2 * r) (fun u => dep u && vdot (rows (basisRow u)) x))
               (xorFin (r + 1) (fun j => xorFin (2 * r) (fun u => dep u && fb j u) && gs j x))) := by
      have hsub : ∀ u, (dep u && rowPort (basisRow u) x) =
          xor (dep u && rowConst (basisRow u))
            (xor (dep u && vdot (rows (basisRow u)) x)
                 (xorFin (r + 1) (fun j => (dep u && fb j u) && gs j x))) := fun u => by
        dsimp only [rowPort, fb]
        have h1 : (dep u && xorFin (r + 1) (fun j => rowFb (basisRow u) j && gs j x)) =
            xorFin (r + 1) (fun j => (dep u && rowFb (basisRow u) j) && gs j x) := by
          rw [← xorFin_and_left]
          exact xorFin_congr fun j => by cases dep u <;> cases rowFb (basisRow u) j <;> cases gs j x <;> rfl
        rw [← h1]
        cases dep u <;> cases rowConst (basisRow u) <;> cases vdot (rows (basisRow u)) x <;>
          cases xorFin (r + 1) (fun j => rowFb (basisRow u) j && gs j x) <;> rfl
      rw [xorFin_congr hsub, xorFin_xor, xorFin_xor]
      congr 2
      rw [xorFin_comm]
      exact xorFin_congr fun j => by
        rw [Bool.and_comm, ← xorFin_and_left]
        exact xorFin_congr fun u => Bool.and_comm _ _
    rw [hΦ_exp]
    have hfb_exp : xorFin (r + 1) (fun j => xor (rowFb d j) (xorFin (2 * r) (fun u => dep u && fb j u)) && gs j x) =
        xor (xorFin (r + 1) (fun j => rowFb d j && gs j x))
            (xorFin (r + 1) (fun j => xorFin (2 * r) (fun u => dep u && fb j u) && gs j x)) := by
      rw [← xorFin_xor]
      exact xorFin_congr fun j => by
        cases rowFb d j <;> cases xorFin (2 * r) (fun u => dep u && fb j u) <;> cases gs j x <;> rfl
    rw [hfb_exp]
    generalize rowConst d = v1; generalize xorFin (2 * r) (fun u => dep u && rowConst (basisRow u)) = v2
    generalize xorFin (2 * r) (fun u => dep u && vdot (rows (basisRow u)) x) = v3
    generalize xorFin (r + 1) (fun j => rowFb d j && gs j x) = v4
    generalize xorFin (r + 1) (fun j => xorFin (2 * r) (fun u => dep u && fb j u) && gs j x) = v5
    cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> rfl
  have hrowPort_d1 : ∀ x, rowPort d1 x =
      xor const1 (xor (xorFin (2 * r) (fun u => dep1 u && Φ x u))
                      (xorFin (r + 1) (fun j => fbD1 j && gs j x))) :=
    hrowPort_dep d1 dep1 hdep1_eq
  have hrowPort_d2 : ∀ x, rowPort d2 x =
      xor const2 (xor (xorFin (2 * r) (fun u => dep2 u && Φ x u))
                      (xorFin (r + 1) (fun j => fbD2 j && gs j x))) :=
    hrowPort_dep d2 dep2 hdep2_eq
  -- Key strong induction: for every `t`, `Φ (Ψ t) = t` and `gs i (Ψ t) = gStar t i`!
  have hM_Ψ : ∀ t u, M (Ψ t) u = xor (c0Vec u) (xor (t u) (xorFin (r + 1) (fun j => gStar t j && fb j u))) := by
    intro t u
    have hM0 : M vzero = vzero := by
      have h := hM_lin vzero vzero; rw [vxor_self] at h
      funext i; have hi := congrFun h i; simp only [vxor] at hi
      cases hm : M vzero i
      · rfl
      · simp [hm] at hi
    have hM_eq : M (Ψ t) = vxor c0Vec (vxor t (vxorFin (r + 1) (fun j => vscale (gStar t j) (fb j)))) := by
      dsimp only [Ψ, x0, N]
      rw [hM_lin, hM_lin, hMA, hMA, lin_vxorFin M hM_lin hM0]
      congr 2; exact vxorFin_congr fun j => by rw [lin_vscale M hM0, hMA]
    have hu := congrFun hM_eq u
    simpa only [vxor, vxorFin, vscale] using hu
  have hind : ∀ t (k : Nat) (hk : k < r + 1),
      (∀ u : Fin (2 * r), (basisRow u).val / 2 = k → Φ (Ψ t) u = t u) ∧
      gs ⟨k, hk⟩ (Ψ t) = gStar t ⟨k, hk⟩ := by
    intro t k
    refine Nat.strongRecOn (motive := fun k => ∀ (hk : k < r + 1),
      (∀ u : Fin (2 * r), (basisRow u).val / 2 = k → Φ (Ψ t) u = t u) ∧
      gs ⟨k, hk⟩ (Ψ t) = gStar t ⟨k, hk⟩) k fun k ih hk => ?_
    have hΦ_k : ∀ u : Fin (2 * r), (basisRow u).val / 2 = k → Φ (Ψ t) u = t u := by
      intro u hu
      dsimp only [Φ, rowPort]
      change xor (c0Vec u) (xor (M (Ψ t) u) (xorFin (r + 1) (fun j => fb j u && gs j (Ψ t)))) = t u
      rw [hM_Ψ t u]
      have hxf : xorFin (r + 1) (fun j => fb j u && gs j (Ψ t)) =
          xorFin (r + 1) (fun j => gStar t j && fb j u) :=
        xorFin_congr fun j => by
          by_cases hjk : j.val < k
          · rw [(ih j.val hjk j.isLt).2, Bool.and_comm]
          · have h0 := hfb_tri j u (by omega); simp [h0]
      rw [hxf]
      generalize c0Vec u = a; generalize t u = b; generalize xorFin (r + 1) (fun j => gStar t j && fb j u) = c
      cases a <;> cases b <;> cases c <;> rfl
    have hΦ_le : ∀ u : Fin (2 * r), (basisRow u).val / 2 ≤ k → Φ (Ψ t) u = t u := by
      intro u hu
      by_cases heq : (basisRow u).val / 2 = k
      · exact hΦ_k u heq
      · exact (ih ((basisRow u).val / 2) (by omega) (by omega)).1 u rfl
    have hrow_k : ∀ (s : Fin (2 * r + 2)), s.val / 2 = k →
        rowPort s (Ψ t) = portOf t (gStar t) s := by
      intro s hs
      rcases hB_cov s with rfl | rfl | ⟨u, rfl⟩
      · rw [hrowPort_d1, hportOf_d1]
        congr 1; congr 1
        · exact xorFin_congr fun u => by
            cases hd : dep1 u
            · rfl
            · have hlt := hdep1_lt u hd
              rw [hΦ_le u (by omega)]
        · exact xorFin_congr fun j => by
            by_cases hjk : j.val < k
            · rw [(ih j.val hjk j.isLt).2]
            · have h0 := hfbD1_tri j (by omega); simp [h0]
      · rw [hrowPort_d2, hportOf_d2]
        congr 1; congr 1
        · exact xorFin_congr fun u => by
            cases hd : dep2 u
            · rfl
            · have hlt := hdep2_lt u hd
              rw [hΦ_le u (by omega)]
        · exact xorFin_congr fun j => by
            by_cases hjk : j.val < k
            · rw [(ih j.val hjk j.isLt).2]
            · have h0 := hfbD2_tri j (by omega); simp [h0]
      · rw [hportOf_basis]
        exact hΦ_k u hs
    refine ⟨hΦ_k, ?_⟩
    rw [hgs_rows ⟨k, hk⟩ (Ψ t), hgStar_unfold t ⟨k, hk⟩,
        hrow_k ⟨2 * k, by omega⟩ (by dsimp only; omega),
        hrow_k ⟨2 * k + 1, by omega⟩ (by dsimp only; omega)]
  have hΦΨ : ∀ t, Φ (Ψ t) = t := fun t => funext fun u =>
    (hind t ((basisRow u).val / 2) (by omega)).1 u rfl
  have hgs_star : ∀ t i, gs i (Ψ t) = gStar t i := fun t i =>
    (hind t i.val i.isLt).2
  have hΨΦ : ∀ x, Ψ (Φ x) = x := by
    intro x
    have hg_eq : ∀ (k : Nat) (hk : k < r + 1), gStar (Φ x) ⟨k, hk⟩ = gs ⟨k, hk⟩ x := by
      intro k
      refine Nat.strongRecOn (motive := fun k => ∀ (hk : k < r + 1), gStar (Φ x) ⟨k, hk⟩ = gs ⟨k, hk⟩ x) k fun k ih hk => ?_
      have hrow_k : ∀ (s : Fin (2 * r + 2)), s.val / 2 = k →
          portOf (Φ x) (gStar (Φ x)) s = rowPort s x := by
        intro s hs
        rcases hB_cov s with rfl | rfl | ⟨u, rfl⟩
        · rw [hportOf_d1, hrowPort_d1]
          congr 2; exact xorFin_congr fun j => by
            by_cases hjk : j.val < k
            · rw [ih j.val hjk j.isLt]
            · have h0 := hfbD1_tri j (by omega); simp [h0]
        · rw [hportOf_d2, hrowPort_d2]
          congr 2; exact xorFin_congr fun j => by
            by_cases hjk : j.val < k
            · rw [ih j.val hjk j.isLt]
            · have h0 := hfbD2_tri j (by omega); simp [h0]
        · rw [hportOf_basis]
      rw [hgStar_unfold (Φ x) ⟨k, hk⟩, hgs_rows ⟨k, hk⟩ x,
          hrow_k ⟨2 * k, by omega⟩ (by dsimp only; omega),
          hrow_k ⟨2 * k + 1, by omega⟩ (by dsimp only; omega)]
    have hMeq : M (Ψ (Φ x)) = M x := by
      funext u
      rw [hM_Ψ (Φ x) u]
      dsimp only [Φ, rowPort, c0Vec, fb]
      have hxf : xorFin (r + 1) (fun j => gStar (Φ x) j && rowFb (basisRow u) j) =
          xorFin (r + 1) (fun j => rowFb (basisRow u) j && gs j x) :=
        xorFin_congr fun j => by rw [hg_eq j.val j.isLt, Bool.and_comm]
      rw [hxf]
      change xor (rowConst (basisRow u))
        (xor (xor (rowConst (basisRow u)) (xor (M x u) (xorFin (r + 1) (fun j => rowFb (basisRow u) j && gs j x))))
             (xorFin (r + 1) (fun j => rowFb (basisRow u) j && gs j x))) = M x u
      generalize rowConst (basisRow u) = a; generalize M x u = b
      generalize xorFin (r + 1) (fun j => rowFb (basisRow u) j && gs j x) = c
      cases a <;> cases b <;> cases c <;> rfl
    have := congrArg A hMeq
    rwa [hAM, hAM] at this
  -- Clean/special port identities!
  have hport_clean : ∀ (i : Fin (r + 1)) (uL uR : Fin (2 * r)),
      (basisRow uL).val = 2 * i.val → (basisRow uR).val = 2 * i.val + 1 →
      ∀ t, gStar t i = (t uL && t uR) := by
    intro i uL uR hL hR t
    rw [hgStar_unfold t i]
    have h1 : (⟨2 * i.val, by omega⟩ : Fin (2 * r + 2)) = basisRow uL := Fin.ext hL.symm
    have h2 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * r + 2)) = basisRow uR := Fin.ext hR.symm
    rw [h1, h2, hportOf_basis, hportOf_basis]
  have hport_eq : d1.val / 2 = d2.val / 2 →
      ∀ t, gStar t ⟨d1.val / 2, by omega⟩ =
        (xor const1 (xor (xorFin (2 * r) (fun u => dep1 u && t u))
                         (xorFin (r + 1) (fun j => fbD1 j && gStar t j))) &&
         xor const2 (xor (xorFin (2 * r) (fun u => dep2 u && t u))
                         (xorFin (r + 1) (fun j => fbD2 j && gStar t j)))) := by
    intro heq t
    have h1 : (⟨2 * (d1.val / 2), by omega⟩ : Fin (2 * r + 2)) = d1 := Fin.ext (by dsimp only; omega)
    have h2 : (⟨2 * (d1.val / 2) + 1, by omega⟩ : Fin (2 * r + 2)) = d2 := Fin.ext (by dsimp only; omega)
    rw [hgStar_unfold t ⟨d1.val / 2, by omega⟩, h1, h2, hportOf_d1, hportOf_d2]
  have hport_absorb : ∀ (up : Fin (2 * r)) (c : Bool) (dep : Fin (2 * r) → Bool) (rest : Bool) (t : Vec (2 * r)),
      (t up && xor c (xor (xorFin (2 * r) (fun u => dep u && t u)) rest)) =
      (t up && xor (xor c (dep up)) (xor (xorFin (2 * r) (fun u => (if u = up then false else dep u) && t u)) rest)) := by
    intro up c dep rest t
    have hsp : xorFin (2 * r) (fun u => dep u && t u) =
        xor (dep up && t up) (xorFin (2 * r) (fun u => (if u = up then false else dep u) && t u)) := by
      have h1 : ∀ u, (dep u && t u) = xor (if u = up then dep up && t up else false)
          ((if u = up then false else dep u) && t u) := fun u => by
        by_cases h : u = up <;> simp [h]
      rw [xorFin_congr h1, xorFin_xor,
          xorFin_single up (fun u => if u = up then dep up && t up else false) (fun u hu => by simp [hu])]
      simp
    rw [hsp]
    generalize t up = b; generalize c = vc; generalize dep up = vd
    generalize xorFin (2 * r) (fun u => (if u = up then false else dep u) && t u) = v1; generalize rest = v2
    cases b <;> cases vc <;> cases vd <;> cases v1 <;> cases v2 <;> rfl
  have hport_lt_p : d1.val / 2 < d2.val / 2 →
      ∀ (up : Fin (2 * r)), (basisRow up).val / 2 = d1.val / 2 →
      ∀ t, gStar t ⟨d1.val / 2, by omega⟩ =
        (t up && xor (xor const1 (dep1 up))
          (xor (xorFin (2 * r) (fun u => (if u = up then false else dep1 u) && t u))
               (xorFin (r + 1) (fun j => fbD1 j && gStar t j)))) := by
    intro _ up hup t
    rw [hgStar_unfold t ⟨d1.val / 2, by omega⟩]
    have hne : basisRow up ≠ d1 := (hB_ne up).1
    have hne_val : (basisRow up).val ≠ d1.val := fun e => hne (Fin.ext e)
    by_cases heven : d1.val % 2 = 0
    · have h1 : (⟨2 * (d1.val / 2), by omega⟩ : Fin (2 * r + 2)) = d1 := Fin.ext (by dsimp only; omega)
      have h2 : (⟨2 * (d1.val / 2) + 1, by omega⟩ : Fin (2 * r + 2)) = basisRow up := Fin.ext (by dsimp only; omega)
      rw [h1, h2, hportOf_d1, hportOf_basis, Bool.and_comm, hport_absorb]
    · have h1 : (⟨2 * (d1.val / 2), by omega⟩ : Fin (2 * r + 2)) = basisRow up := Fin.ext (by dsimp only; omega)
      have h2 : (⟨2 * (d1.val / 2) + 1, by omega⟩ : Fin (2 * r + 2)) = d1 := Fin.ext (by dsimp only; omega)
      rw [h1, h2, hportOf_basis, hportOf_d1, hport_absorb]
  have hport_lt_q : d1.val / 2 < d2.val / 2 →
      ∀ (uq : Fin (2 * r)), (basisRow uq).val / 2 = d2.val / 2 →
      ∀ t, gStar t ⟨d2.val / 2, by omega⟩ =
        (t uq && xor (xor const2 (dep2 uq))
          (xor (xorFin (2 * r) (fun u => (if u = uq then false else dep2 u) && t u))
               (xorFin (r + 1) (fun j => fbD2 j && gStar t j)))) := by
    intro _ uq huq t
    rw [hgStar_unfold t ⟨d2.val / 2, by omega⟩]
    have hne : basisRow uq ≠ d2 := (hB_ne uq).2
    have hne_val : (basisRow uq).val ≠ d2.val := fun e => hne (Fin.ext e)
    by_cases heven : d2.val % 2 = 0
    · have h1 : (⟨2 * (d2.val / 2), by omega⟩ : Fin (2 * r + 2)) = d2 := Fin.ext (by dsimp only; omega)
      have h2 : (⟨2 * (d2.val / 2) + 1, by omega⟩ : Fin (2 * r + 2)) = basisRow uq := Fin.ext (by dsimp only; omega)
      rw [h1, h2, hportOf_d2, hportOf_basis, Bool.and_comm, hport_absorb]
    · have h1 : (⟨2 * (d2.val / 2), by omega⟩ : Fin (2 * r + 2)) = basisRow uq := Fin.ext (by dsimp only; omega)
      have h2 : (⟨2 * (d2.val / 2) + 1, by omega⟩ : Fin (2 * r + 2)) = d2 := Fin.ext (by dsimp only; omega)
      rw [h1, h2, hportOf_basis, hportOf_d2, hport_absorb]
  exact ⟨{
    d1 := d1, d2 := d2, hd12 := hd12, basisRow := basisRow,
    hB_strict := hB_strict, hB_ne := hB_ne, hB_cov := hB_cov,
    M := M, A := A, hMA := hMA, hAM := hAM, hM_lin := hM_lin, hA_lin := hA_lin,
    x0 := x0, fb := fb, N := N, hN_def := fun _ => rfl,
    hfb_spec := fun _ _ => rfl, hfb_tri := hfb_tri,
    gStar := gStar, Φ := Φ, Ψ := Ψ, hΨ_def := fun _ => rfl,
    hΦΨ := hΦΨ, hΨΦ := hΨΦ, hgs_star := hgs_star,
    const1 := const1, dep1 := dep1, fbD1 := fbD1, hdep1_lt := hdep1_lt, hfbD1_tri := hfbD1_tri,
    const2 := const2, dep2 := dep2, fbD2 := fbD2, hdep2_lt := hdep2_lt, hfbD2_tri := hfbD2_tri,
    hport_clean := hport_clean, hport_eq := hport_eq, hport_lt_p := hport_lt_p, hport_lt_q := hport_lt_q,
    hraw_fbD1 := fun _ => rfl, hraw_fbD2 := fun _ => rfl
  }⟩

/-! ### 5. Surplus-1 Rigidity — Case 1 (`p = q`) -/

/-- Helper: extract a single `a ∈ Aff B` with `2 * |Corr(h1, a)| ≥ 2^(2*r)` from a 1-gate tail. -/
private theorem one_gate_tail_corr {m : Nat} (hm : 1 ≤ m) {B : Family (Vec m)}
    {h1 Lu Rv : Signal (Vec m)}
    (hLu : Aff B Lu) (hRv : Aff B Rv)
    (hh1 : Aff (addWire B (mul Lu Rv)) h1) :
    ∃ a : Signal (Vec m), Aff B a ∧
      ((2 ^ (2 * m - 2) : Nat) : Int) ≤
        correlation (allVec m) h1 a * correlation (allVec m) h1 a := by
  -- Use `lastCoefficient hh1` + `correlation_gate`!
  obtain ⟨c, b, hb, heq⟩ := lastCoefficient hh1
  have hself : correlation (allVec m) h1 h1 = ((2 ^ m : Nat) : Int) := by
    rw [correlation_self, allVec_length]
  cases c
  · have h1b : h1 = b := by rw [heq]; funext x; simp [plus, scale]
    refine ⟨b, hb, ?_⟩
    rw [← h1b, hself]
    have hle : 2 ^ (2 * m - 2) ≤ 2 ^ m * 2 ^ m := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hleI : ((2 ^ (2 * m - 2) : Nat) : Int) ≤ ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) := by
      rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr hle
    exact hleI
  · have h1b : h1 = plus b (mul Lu Rv) := by rw [heq]; funext x; simp [plus, scale]
    have hgate := correlation_gate (allVec m) h1 b Lu Rv
    rw [← h1b, hself] at hgate
    -- `2 * 2^m = C0 + C1 + C2 - C3`, so at least one `|Ci| ≥ 2^(m-1)` (and `4 * Ci^2 ≥ 2^(2m)`!)
    let C0 := correlation (allVec m) h1 b
    let C1 := correlation (allVec m) h1 (plus b Lu)
    let C2 := correlation (allVec m) h1 (plus b Rv)
    let C3 := correlation (allVec m) h1 (plus b (plus Lu Rv))
    change 2 * ((2 ^ m : Nat) : Int) = C0 + C1 + C2 - C3 at hgate
    have h2m : ∀ C : Int, ((2 ^ m : Nat) : Int) ≤ 2 * C ∨ ((2 ^ m : Nat) : Int) ≤ -(2 * C) →
        ((2 ^ (2 * m - 2) : Nat) : Int) ≤ C * C := by
      intro C hC
      have hsq : ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) ≤ 4 * (C * C) := by
        have hnn : (0 : Int) ≤ ((2 ^ m : Nat) : Int) := Int.natCast_nonneg _
        rcases hC with h1 | h2
        · have hm := Int.mul_le_mul h1 h1 hnn (by omega)
          have h4 : (2 * C) * (2 * C) = 4 * (C * C) := by
            rw [Int.mul_assoc, Int.mul_left_comm C 2 C, ← Int.mul_assoc 2 2]; rfl
          omega
        · have hm := Int.mul_le_mul h2 h2 hnn (by omega)
          have h4 : (-(2 * C)) * (-(2 * C)) = 4 * (C * C) := by
            rw [Int.neg_mul_neg, Int.mul_assoc, Int.mul_left_comm C 2 C, ← Int.mul_assoc 2 2]; rfl
          omega
      have h4le : 4 * 2 ^ (2 * m - 2) ≤ 2 ^ m * 2 ^ m := by
        have h4 : (4 : Nat) = 2 ^ 2 := rfl
        rw [h4, ← Nat.pow_add, ← Nat.pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have h4leI : 4 * ((2 ^ (2 * m - 2) : Nat) : Int) ≤ ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) := by
        have h4c : (4 : Int) = ((4 : Nat) : Int) := rfl
        rw [h4c, ← Int.natCast_mul, ← Int.natCast_mul]; exact Int.ofNat_le.mpr h4le
      omega
    have hdisj :
        (((2 ^ m : Nat) : Int) ≤ 2 * C0 ∨ ((2 ^ m : Nat) : Int) ≤ -(2 * C0)) ∨
        (((2 ^ m : Nat) : Int) ≤ 2 * C1 ∨ ((2 ^ m : Nat) : Int) ≤ -(2 * C1)) ∨
        (((2 ^ m : Nat) : Int) ≤ 2 * C2 ∨ ((2 ^ m : Nat) : Int) ≤ -(2 * C2)) ∨
        (((2 ^ m : Nat) : Int) ≤ 2 * C3 ∨ ((2 ^ m : Nat) : Int) ≤ -(2 * C3)) := by omega
    rcases hdisj with h | h | h | h
    · exact ⟨b, hb, h2m C0 h⟩
    · exact ⟨plus b Lu, .add hb hLu, h2m C1 h⟩
    · exact ⟨plus b Rv, .add hb hRv, h2m C2 h⟩
    · exact ⟨plus b (plus Lu Rv), .add hb (.add hLu hRv), h2m C3 h⟩

/-- Helper: if a Boolean function `G` on `Vec (2*r)` has vanishing cross-block 2nd derivative
    everywhere on `blocks < p` and does not depend on blocks `≥ p`, then `G` is a sum of
    per-block degree-`≤ 2` polynomials over blocks `< p`! -/
private theorem block_decomp_of_cross_deriv_zero {r : Nat} (p : Nat) (hp : p ≤ r)
    (G : Vec (2 * r) → Bool)
    (hdep : ∀ t1 t2 : Vec (2 * r), (∀ u : Fin (2 * r), u.val < 2 * p → t1 u = t2 u) → G t1 = G t2)
    (hcross : ∀ (t0 : Vec (2 * r)) (a b : Fin (2 * r)),
      a.val < 2 * p → b.val < 2 * p → a.val / 2 ≠ b.val / 2 →
      xor (xor (G t0) (G (vxor t0 (vbasis a))))
          (xor (G (vxor t0 (vbasis b))) (G (vxor (vxor t0 (vbasis a)) (vbasis b)))) = false) :
    ∃ (cG : Bool) (αG : Vec (2 * r)) (δG : Fin r → Bool),
      (∀ u : Fin (2 * r), 2 * p ≤ u.val → αG u = false) ∧
      (∀ j : Fin r, p ≤ j.val → δG j = false) ∧
      ∀ t : Vec (2 * r),
        G t = xor cG (xor (vdot αG t) (xorFin r (fun j => δG j && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)))) := by
  -- Define `proj k t`: keeps ONLY blocks `< k` (zeros coordinates `≥ 2*k`)!
  let proj (k : Nat) (t : Vec (2 * r)) : Vec (2 * r) := fun u => if u.val < 2 * k then t u else false
  let singleBlk (j : Fin r) (t : Vec (2 * r)) : Vec (2 * r) :=
    fun u => if u.val / 2 = j.val then t u else false
  -- First show `G (proj k t) = G vzero ^^ xorFin k (fun j => G (singleBlk j t) ^^ G vzero)` for `k ≤ p`!
  have hblk_diff : ∀ (t1 t2 : Vec (2 * r)) (j : Fin r), j.val < p →
      (∀ u : Fin (2 * r), u.val < 2 * p → u.val / 2 ≠ j.val → t2 u = false) →
      (∀ u : Fin (2 * r), u.val / 2 = j.val → t1 u = false) →
      xor (G (vxor t1 t2)) (G t1) = xor (G t2) (G vzero) := by
    intro t1 t2 j hj ht2 ht1
    -- Flip coordinates of `t1` with `u.val < 2*p` one by one to `false` using `hcross`!
    have hstep1 : ∀ (x : Vec (2 * r)) (a : Fin (2 * r)), a.val < 2 * p → a.val / 2 ≠ j.val →
        (∀ u : Fin (2 * r), u.val / 2 = j.val → x u = false) →
        xor (G (vxor (vxor x (vbasis a)) t2)) (G (vxor x (vbasis a))) = xor (G (vxor x t2)) (G x) := by
      intro x a ha hne _
      let u0 : Fin (2 * r) := ⟨2 * j.val, by omega⟩
      let u1 : Fin (2 * r) := ⟨2 * j.val + 1, by omega⟩
      have ht2_eq : ∀ y : Vec (2 * r), G (vxor y t2) =
          G (vxor (vxor y (vscale (t2 u0) (vbasis u0))) (vscale (t2 u1) (vbasis u1))) := by
        intro y; refine hdep _ _ fun u hu => ?_
        simp only [vxor, vscale, vbasis]
        by_cases hju : u.val / 2 = j.val
        · by_cases h0 : u = u0
          · subst h0; have hne01 : u1 ≠ u0 := fun e => by have := congrArg Fin.val e; dsimp only [u0, u1] at this; omega
            simp [hne01]
          · have h1 : u = u1 := Fin.ext (by
              have hne0 : u.val ≠ 2 * j.val := fun e => h0 (Fin.ext e)
              dsimp only [u1]; omega)
            subst h1; have hne01 : u0 ≠ u1 := fun e => by have := congrArg Fin.val e; dsimp only [u0, u1] at this; omega
            simp [hne01]
        · have h0 : u0 ≠ u := fun e => hju (by rw [← e]; dsimp only [u0]; omega)
          have h1 : u1 ≠ u := fun e => hju (by rw [← e]; dsimp only [u1]; omega)
          simp [h0, h1, ht2 u hu hju]
      rw [ht2_eq (vxor x (vbasis a)), ht2_eq x]
      have hne0 : a.val / 2 ≠ u0.val / 2 := by dsimp only [u0]; omega
      have hne1 : a.val / 2 ≠ u1.val / 2 := by dsimp only [u1]; omega
      have hc0 : ∀ z : Vec (2 * r),
          xor (G (vxor (vxor z (vbasis a)) (vscale (t2 u0) (vbasis u0)))) (G (vxor z (vbasis a))) =
          xor (G (vxor z (vscale (t2 u0) (vbasis u0)))) (G z) := fun z => by
        cases t2 u0
        · simp [vscale_false, vxor_zero_right]
        · rw [vscale_true]
          have h := hcross z a u0 ha (by dsimp only [u0]; omega) hne0
          generalize G z = v0 at h ⊢; generalize G (vxor z (vbasis a)) = v1 at h ⊢
          generalize G (vxor z (vbasis u0)) = v2 at h ⊢
          generalize G (vxor (vxor z (vbasis a)) (vbasis u0)) = v3 at h ⊢
          cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> simp at h ⊢
      have hc1 : ∀ z : Vec (2 * r),
          xor (G (vxor (vxor z (vbasis a)) (vscale (t2 u1) (vbasis u1)))) (G (vxor z (vbasis a))) =
          xor (G (vxor z (vscale (t2 u1) (vbasis u1)))) (G z) := fun z => by
        cases t2 u1
        · simp [vscale_false, vxor_zero_right]
        · rw [vscale_true]
          have h := hcross z a u1 ha (by dsimp only [u1]; omega) hne1
          generalize G z = v0 at h ⊢; generalize G (vxor z (vbasis a)) = v1 at h ⊢
          generalize G (vxor z (vbasis u1)) = v2 at h ⊢
          generalize G (vxor (vxor z (vbasis a)) (vbasis u1)) = v3 at h ⊢
          cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> simp at h ⊢
      have h1 := hc0 x
      have h2 := hc1 (vxor x (vscale (t2 u0) (vbasis u0)))
      have hcomm : vxor (vxor x (vscale (t2 u0) (vbasis u0))) (vbasis a) =
          vxor (vxor x (vbasis a)) (vscale (t2 u0) (vbasis u0)) := by
        rw [vxor_assoc, vxor_comm (vscale (t2 u0) (vbasis u0)), ← vxor_assoc]
      rw [hcomm] at h2
      generalize G x = g0 at h1; generalize G (vxor x (vbasis a)) = g1 at h1 ⊢
      generalize G (vxor x (vscale (t2 u0) (vbasis u0))) = g2 at h1 h2
      generalize G (vxor (vxor x (vbasis a)) (vscale (t2 u0) (vbasis u0))) = g3 at h1 h2
      generalize G (vxor (vxor x (vscale (t2 u0) (vbasis u0))) (vscale (t2 u1) (vbasis u1))) = g4 at h2 ⊢
      generalize G (vxor (vxor (vxor x (vbasis a)) (vscale (t2 u0) (vbasis u0))) (vscale (t2 u1) (vbasis u1))) = g5 at h2 ⊢
      cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;> cases g4 <;> cases g5 <;> simp at h1 h2 ⊢
    -- Induct on prefix `k ≤ 2*p`: `x_k u := if u.val < k then t1 u else false`!
    have hind : ∀ (k : Nat), k ≤ 2 * p →
        let xk : Vec (2 * r) := fun u => if u.val < k then t1 u else false
        xor (G (vxor xk t2)) (G xk) = xor (G t2) (G vzero) := by
      intro k; induction k with
      | zero =>
        intro _; dsimp only
        have hz : (fun u : Fin (2 * r) => if u.val < 0 then t1 u else false) = vzero :=
          funext fun u => by simp [vzero]
        rw [hz, vxor_zero_left]
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        let xk : Vec (2 * r) := fun u => if u.val < k then t1 u else false
        let xk1 : Vec (2 * r) := fun u => if u.val < k + 1 then t1 u else false
        change xor (G (vxor xk1 t2)) (G xk1) = xor (G t2) (G vzero)
        let ak : Fin (2 * r) := ⟨k, by omega⟩
        cases htk : t1 ak
        · have heq : xk1 = xk := funext fun u => by
            dsimp only [xk1, xk]
            by_cases hu : u.val < k
            · have hu1 : u.val < k + 1 := by omega
              simp [hu, hu1]
            · by_cases huk : u.val = k
              · have hue : u = ak := Fin.ext huk
                subst hue
                have hlt1 : ak.val < k + 1 := by dsimp only [ak]; omega
                simp [htk, hu, hlt1]
              · have hu1 : ¬u.val < k + 1 := by omega
                simp [hu, hu1]
          rw [heq]; exact hprev
        · have hne : ak.val / 2 ≠ j.val := fun he => by
            have := ht1 ak he; rw [htk] at this; cases this
          have heq : xk1 = vxor xk (vbasis ak) := funext fun u => by
            dsimp only [xk1, xk, vxor, vbasis]
            by_cases hu : u.val < k
            · have hu1 : u.val < k + 1 := by omega
              have hne' : ak ≠ u := fun e => by rw [← e] at hu; dsimp only [ak] at hu; omega
              simp [hu, hu1, hne']
            · by_cases huk : u.val = k
              · have hue : u = ak := Fin.ext huk
                subst hue
                have hlt1 : ak.val < k + 1 := by dsimp only [ak]; omega
                simp [htk, hu, hlt1]
              · have hu1 : ¬u.val < k + 1 := by omega
                have hne' : ak ≠ u := fun e => huk (congrArg Fin.val e).symm
                simp [hu, hu1, hne']
          have hxk0 : ∀ u : Fin (2 * r), u.val / 2 = j.val → xk u = false := fun u hu => by
            dsimp only [xk]; split
            · exact ht1 u hu
            · rfl
          rw [heq, hstep1 xk ak (by dsimp only [ak]; omega) hne hxk0]
          exact hprev
    have h2p := hind (2 * p) (Nat.le_refl _)
    dsimp only at h2p
    have h1 : G (vxor t1 t2) = G (vxor (fun u => if u.val < 2 * p then t1 u else false) t2) :=
      hdep _ _ fun u hu => by simp [vxor, hu]
    have h2 : G t1 = G (fun u => if u.val < 2 * p then t1 u else false) :=
      hdep _ _ fun u hu => by simp [hu]
    rw [h1, h2]; exact h2p
  -- Now induct on `k ≤ p` to decompose `G (proj k t)`!
  have hsum_blk : ∀ (k : Nat) (hk : k ≤ p) (t : Vec (2 * r)),
      G (proj k t) = xor (G vzero) (xorFin k (fun j => xor (G (singleBlk ⟨j.val, by omega⟩ t)) (G vzero))) := by
    intro k; induction k with
    | zero =>
      intro _ t
      have hz : proj 0 t = vzero := funext fun u => by simp [proj, vzero]
      rw [hz]; simp [xorFin]
    | succ k ih =>
      intro hk t
      have hprev := ih (by omega) t
      let jk : Fin r := ⟨k, by omega⟩
      have hsplit : proj (k + 1) t = vxor (proj k t) (singleBlk jk t) := funext fun u => by
        dsimp only [proj, singleBlk, vxor, jk]
        by_cases hu : u.val < 2 * k
        · have hu1 : u.val < 2 * (k + 1) := by omega
          have hne : u.val / 2 ≠ k := by omega
          simp [hu, hu1, hne]
        · by_cases hu1 : u.val < 2 * (k + 1)
          · have he : u.val / 2 = k := by omega
            simp [hu, hu1, he]
          · have hne : u.val / 2 ≠ k := by omega
            simp [hu, hu1, hne]
      have hd := hblk_diff (proj k t) (singleBlk jk t) jk (by dsimp only [jk]; omega)
        (fun u _ hne => by simp [singleBlk, hne])
        (fun u he => by
          dsimp only [proj]
          have hnot : ¬u.val < 2 * k := by dsimp only [jk] at he; omega
          simp [hnot])
      rw [hsplit]
      rw [xorFin_last k]
      have hcast : xorFin k (fun j => xor (G (singleBlk ⟨j.val, by omega⟩ t)) (G vzero)) =
          xorFin k (fun j => xor (G (singleBlk ⟨j.castSucc.val, by omega⟩ t)) (G vzero)) := rfl
      rw [← hcast]
      generalize G (vxor (proj k t) (singleBlk jk t)) = v1 at hd ⊢
      generalize G (proj k t) = v2 at hd hprev
      generalize G (singleBlk jk t) = v3 at hd ⊢
      generalize G vzero = v0 at hd hprev ⊢
      generalize xorFin k (fun j => xor (G (singleBlk ⟨j.val, by omega⟩ t)) v0) = vs at hprev ⊢
      cases v1 <;> cases v2 <;> cases v3 <;> cases v0 <;> cases vs <;> simp at hd hprev ⊢
  -- Expand each 2-bit block `G (singleBlk j t) ^^ G vzero` explicitly!
  let αG : Vec (2 * r) := fun u =>
    if u.val < 2 * p then xor (G (vbasis u)) (G vzero) else false
  let δG : Fin r → Bool := fun j =>
    if j.val < p then
      xor (xor (G vzero) (G (vbasis ⟨2 * j.val, by omega⟩)))
          (xor (G (vbasis ⟨2 * j.val + 1, by omega⟩))
               (G (vxor (vbasis ⟨2 * j.val, by omega⟩) (vbasis ⟨2 * j.val + 1, by omega⟩))))
    else false
  refine ⟨G vzero, αG, δG, fun u hu => by simp [αG]; omega, fun j hj => by simp [δG]; omega, fun t => ?_⟩
  have hGt : G t = G (proj p t) := hdep t (proj p t) fun u hu => by simp [proj, hu]
  rw [hGt, hsum_blk p (Nat.le_refl p) t]
  congr 1
  -- Match `xorFin p (fun j => G (singleBlk j t) ^^ G vzero)` with `vdot αG t ^^ xorFin r (δG j && t_{2j} && t_{2j+1})`!
  have hblk_2bit : ∀ (j : Fin r), j.val < p →
      xor (G (singleBlk j t)) (G vzero) =
      xor (xor (αG ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val, by omega⟩)
               (αG ⟨2 * j.val + 1, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩))
          (δG j && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)) := by
    intro j hj
    let u0 : Fin (2 * r) := ⟨2 * j.val, by omega⟩
    let u1 : Fin (2 * r) := ⟨2 * j.val + 1, by omega⟩
    have h0lt : u0.val < 2 * p := by dsimp only [u0]; omega
    have h1lt : u1.val < 2 * p := by dsimp only [u1]; omega
    have hsb : singleBlk j t = vxor (vscale (t u0) (vbasis u0)) (vscale (t u1) (vbasis u1)) := by
      funext u; dsimp only [singleBlk, vxor, vscale, vbasis]
      by_cases hju : u.val / 2 = j.val
      · by_cases h0 : u = u0
        · subst h0; have hne01 : u1 ≠ u0 := fun e => by have := congrArg Fin.val e; dsimp only [u0, u1] at this; omega
          simp [hju, hne01]
        · have h1 : u = u1 := Fin.ext (by
            have hne0 : u.val ≠ 2 * j.val := fun e => h0 (Fin.ext e)
            dsimp only [u1]; omega)
          subst h1; have hne01 : u0 ≠ u1 := fun e => by have := congrArg Fin.val e; dsimp only [u0, u1] at this; omega
          simp [hju, hne01]
      · have h0 : u0 ≠ u := fun e => hju (by rw [← e]; dsimp only [u0]; omega)
        have h1 : u1 ≠ u := fun e => hju (by rw [← e]; dsimp only [u1]; omega)
        simp [hju, h0, h1]
    rw [hsb]
    change xor (G (vxor (vscale (t u0) (vbasis u0)) (vscale (t u1) (vbasis u1)))) (G vzero) =
      xor (xor (αG u0 && t u0) (αG u1 && t u1)) (δG j && (t u0 && t u1))
    dsimp only [αG, δG]
    simp only [h0lt, h1lt, hj, ↓reduceIte]
    cases t u0 <;> cases t u1
    · simp [vscale_false, vxor_zero_left]
    · simp only [vscale_false, vscale_true, vxor_zero_left, Bool.and_false, Bool.and_true,
        Bool.false_xor, Bool.xor_false]
    · simp only [vscale_false, vscale_true, vxor_zero_right, Bool.and_false, Bool.and_true,
        Bool.xor_false]
    · simp only [vscale_true, Bool.and_true]
      generalize G vzero = v0; generalize G (vbasis u0) = v1; generalize G (vbasis u1) = v2
      generalize G (vxor (vbasis u0) (vbasis u1)) = v3
      cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> rfl
  -- Combine over all `r` blocks (`j ≥ p` contributes `false`)!
  have hvdot_pair : ∀ (k : Nat) (hk : k ≤ r),
      xorFin (2 * k) (fun u => αG ⟨u.val, by omega⟩ && t ⟨u.val, by omega⟩) =
      xorFin k (fun j => xor (αG ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val, by omega⟩)
                             (αG ⟨2 * j.val + 1, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      change xorFin ((2 * k + 1) + 1) (fun u => αG ⟨u.val, by omega⟩ && t ⟨u.val, by omega⟩) = _
      rw [xorFin_last (2 * k + 1), xorFin_last (2 * k), xorFin_last k]
      simp only [Fin.val_castSucc]
      rw [← ih (by omega), Bool.xor_assoc]
  have hxp_eq : ∀ (k : Nat) (hk : k ≤ r) (F : Fin r → Bool),
      (∀ j : Fin r, k ≤ j.val → F j = false) →
      xorFin r F = xorFin k (fun j => F ⟨j.val, by omega⟩) := by
    intro k hk F hF
    have hgen : ∀ (n : Nat) (hn : n ≤ r),
        k ≤ n →
        xorFin n (fun j => F ⟨j.val, by omega⟩) = xorFin k (fun j => F ⟨j.val, by omega⟩) := by
      intro n; induction n with
      | zero =>
        intro _ hkn
        have : k = 0 := by omega
        subst this; rfl
      | succ n ih =>
        intro hn hkn
        by_cases heq : k = n + 1
        · subst heq; rfl
        · rw [xorFin_last n]
          have h0 : F ⟨n, by omega⟩ = false := hF ⟨n, by omega⟩ (by dsimp only; omega)
          rw [h0, Bool.xor_false]
          exact ih (by omega) (by omega)
    exact hgen r (Nat.le_refl r) hk
  have hvdot_eq : vdot αG t = xorFin r (fun j =>
      xor (αG ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val, by omega⟩)
          (αG ⟨2 * j.val + 1, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)) := by
    dsimp only [vdot]
    exact hvdot_pair r (Nat.le_refl r)
  rw [hvdot_eq, ← xorFin_xor]
  rw [hxp_eq p hp (fun j => xor (xor (αG ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val, by omega⟩)
                                     (αG ⟨2 * j.val + 1, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩))
                                (δG j && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)))
    (fun j hj => by
      have h0 : ¬(2 * j.val < 2 * p) := by omega
      have h1 : ¬(2 * j.val + 1 < 2 * p) := by omega
      have h2 : ¬(j.val < p) := by omega
      simp [αG, δG, h0, h1, h2])]
  exact xorFin_congr fun j => hblk_2bit ⟨j.val, by omega⟩ j.isLt

/-- Helper for Case 1 (`p = q`): closed form of `basisRow`, `gStar` on clean gates and gate `p`,
    plus `pf.N p = vzero` and `γ p = true`. -/
private theorem surplus1_case_eq_basis {r : Nat}
    {gs : Fin (r + 1) → Signal (Vec (2 * r))}
    {α β : Fin (r + 1) → Fin (r + 1) → Bool}
    (pf : SurplusOnePortForm r gs α β)
    (hpq : pf.d1.val / 2 = pf.d2.val / 2) :
    let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
    (∀ u : Fin (2 * r), (pf.basisRow u).val = if u.val < 2 * p.val then u.val else u.val + 2) ∧
    (∀ (j : Fin r) (t : Vec (2 * r)),
      pf.gStar t (removeIdx p j) = (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)) := by
  let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
  have hd1_val : pf.d1.val = 2 * p.val := by have := pf.hd12; dsimp only [p]; omega
  have hd2_val : pf.d2.val = 2 * p.val + 1 := by have := pf.hd12; dsimp only [p]; omega
  have hB_closed : ∀ u : Fin (2 * r),
      (pf.basisRow u).val = if u.val < 2 * p.val then u.val else u.val + 2 := by
    let g : Fin (2 * r) → Fin (2 * r + 2) := fun u =>
      if h : u.val < 2 * p.val then ⟨u.val, by omega⟩ else ⟨u.val + 2, by omega⟩
    have hg_strict : ∀ u v : Fin (2 * r), u.val < v.val → (g u).val < (g v).val := by
      intro u v huv; dsimp only [g]
      by_cases hu : u.val < 2 * p.val <;> by_cases hv : v.val < 2 * p.val <;>
        simp only [hu, hv, ↓reduceDIte] <;> omega
    have hg_ne : ∀ u : Fin (2 * r), g u ≠ pf.d1 ∧ g u ≠ pf.d2 := by
      intro u; dsimp only [g]
      by_cases hu : u.val < 2 * p.val <;> simp only [hu, ↓reduceDIte] <;>
        exact ⟨fun e => by have := congrArg Fin.val e; dsimp only at this; omega,
               fun e => by have := congrArg Fin.val e; dsimp only at this; omega⟩
    have hcov_g : ∀ s : Fin (2 * r + 2), s ≠ pf.d1 → s ≠ pf.d2 → ∃ u : Fin (2 * r), g u = s := by
      intro s hs1 hs2
      have hne1 : s.val ≠ 2 * p.val := fun e => hs1 (Fin.ext (by omega))
      have hne2 : s.val ≠ 2 * p.val + 1 := fun e => hs2 (Fin.ext (by omega))
      by_cases hs : s.val < 2 * p.val
      · refine ⟨⟨s.val, by omega⟩, Fin.ext ?_⟩; dsimp only [g]; simp [hs]
      · refine ⟨⟨s.val - 2, by omega⟩, Fin.ext ?_⟩
        dsimp only [g]; have hnot : ¬(s.val - 2 < 2 * p.val) := by omega
        simp only [hnot, ↓reduceDIte]; omega
    have hval : ∀ (k : Nat) (hk : k < 2 * r), (pf.basisRow ⟨k, hk⟩).val = (g ⟨k, hk⟩).val := by
      intro k; induction k with
      | zero =>
        intro hk
        have hle1 : (pf.basisRow ⟨0, hk⟩).val ≤ (g ⟨0, hk⟩).val := by
          rcases pf.hB_cov (g ⟨0, hk⟩) with h1 | h2 | ⟨v, hv⟩
          · exact absurd h1 (hg_ne _).1
          · exact absurd h2 (hg_ne _).2
          · rw [← hv]
            by_cases hv0 : v.val = 0
            · have : v = ⟨0, hk⟩ := Fin.ext hv0; rw [this]; exact Nat.le_refl _
            · exact Nat.le_of_lt (pf.hB_strict ⟨0, hk⟩ v (by dsimp only; omega))
        have hle2 : (g ⟨0, hk⟩).val ≤ (pf.basisRow ⟨0, hk⟩).val := by
          obtain ⟨v, hv⟩ := hcov_g (pf.basisRow ⟨0, hk⟩) (pf.hB_ne _).1 (pf.hB_ne _).2
          rw [← hv]
          by_cases hv0 : v.val = 0
          · have : v = ⟨0, hk⟩ := Fin.ext hv0; rw [this]; exact Nat.le_refl _
          · exact Nat.le_of_lt (hg_strict ⟨0, hk⟩ v (by dsimp only; omega))
        omega
      | succ k ih =>
        intro hk
        have hk0 : k < 2 * r := by omega
        have hprev := ih hk0
        have hle1 : (pf.basisRow ⟨k + 1, hk⟩).val ≤ (g ⟨k + 1, hk⟩).val := by
          rcases pf.hB_cov (g ⟨k + 1, hk⟩) with h1 | h2 | ⟨v, hv⟩
          · exact absurd h1 (hg_ne _).1
          · exact absurd h2 (hg_ne _).2
          · rw [← hv]
            have hgt : k < v.val := by
              refine Classical.byContradiction fun hle => ?_
              have h1 : (pf.basisRow v).val ≤ (pf.basisRow ⟨k, hk0⟩).val := by
                by_cases hve : v.val = k
                · have : v = ⟨k, hk0⟩ := Fin.ext hve; rw [this]; exact Nat.le_refl _
                · exact Nat.le_of_lt (pf.hB_strict v ⟨k, hk0⟩ (by dsimp only; omega))
              have h2 := hg_strict ⟨k, hk0⟩ ⟨k + 1, hk⟩ (by dsimp only; omega)
              omega
            by_cases hve : v.val = k + 1
            · have : v = ⟨k + 1, hk⟩ := Fin.ext hve; rw [this]; exact Nat.le_refl _
            · exact Nat.le_of_lt (pf.hB_strict ⟨k + 1, hk⟩ v (by dsimp only; omega))
        have hle2 : (g ⟨k + 1, hk⟩).val ≤ (pf.basisRow ⟨k + 1, hk⟩).val := by
          obtain ⟨v, hv⟩ := hcov_g (pf.basisRow ⟨k + 1, hk⟩) (pf.hB_ne _).1 (pf.hB_ne _).2
          rw [← hv]
          have hgt : k < v.val := by
            refine Classical.byContradiction fun hle => ?_
            have h1 : (g v).val ≤ (g ⟨k, hk0⟩).val := by
              by_cases hve : v.val = k
              · have : v = ⟨k, hk0⟩ := Fin.ext hve; rw [this]; exact Nat.le_refl _
              · exact Nat.le_of_lt (hg_strict v ⟨k, hk0⟩ (by dsimp only; omega))
            have h2 := pf.hB_strict ⟨k, hk0⟩ ⟨k + 1, hk⟩ (by dsimp only; omega)
            omega
          by_cases hve : v.val = k + 1
          · have : v = ⟨k + 1, hk⟩ := Fin.ext hve; rw [this]; exact Nat.le_refl _
          · exact Nat.le_of_lt (hg_strict ⟨k + 1, hk⟩ v (by dsimp only; omega))
        omega
    intro u
    have := hval u.val u.isLt
    dsimp only [g] at this
    by_cases hu : u.val < 2 * p.val <;> simp only [hu, ↓reduceDIte, ↓reduceIte] at this ⊢ <;> exact this
  refine ⟨hB_closed, fun j t => ?_⟩
  refine pf.hport_clean (removeIdx p j) ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ ?_ ?_ t
  · rw [hB_closed]; dsimp only [removeIdx]
    by_cases hj : j.val < p.val
    · have h2 : 2 * j.val < 2 * p.val := by omega
      simp only [hj, h2, ↓reduceDIte, ↓reduceIte]
    · have h2 : ¬(2 * j.val < 2 * p.val) := by omega
      simp only [hj, h2, ↓reduceDIte, ↓reduceIte]; omega
  · rw [hB_closed]; dsimp only [removeIdx]
    by_cases hj : j.val < p.val
    · have h2 : 2 * j.val + 1 < 2 * p.val := by omega
      simp only [hj, h2, ↓reduceDIte, ↓reduceIte]
    · have h2 : ¬(2 * j.val + 1 < 2 * p.val) := by omega
      simp only [hj, h2, ↓reduceDIte, ↓reduceIte]; omega

private theorem surplus1_case_eq_Np_zero {r : Nat} (hr : 5 ≤ r)
    (gs : Fin (r + 1) → Signal (Vec (2 * r)))
    (cL cR : Fin (r + 1) → Bool) (aL aR : Fin (r + 1) → Vec (2 * r))
    (α β : Fin (r + 1) → Fin (r + 1) → Bool)
    (htri : ∀ i j : Fin (r + 1), i.val ≤ j.val → α i j = false ∧ β i j = false)
    (hgi : ∀ i : Fin (r + 1),
      gs i = mul
        (fun x => xor (cL i) (xor (vdot (aL i) x) (xorFin (r + 1) (fun j => α i j && gs j x))))
        (fun x => xor (cR i) (xor (vdot (aR i) x) (xorFin (r + 1) (fun j => β i j && gs j x)))))
    {h0 h1 : Vec (2 * r) → Bool}
    (hq0 : IsQuadratic h0) (hq1 : IsQuadratic h1)
    (hnd0 : Nondegenerate h0) (hnd1 : Nondegenerate h1) (hnd01 : Nondegenerate (plus h0 h1))
    {c0 : Bool} {a0 : Vec (2 * r)} {γ : Fin (r + 1) → Bool}
    (hh0_eq : h0 = fun x => xor c0 (xor (vdot a0 x) (xorFin (r + 1) (fun i => γ i && gs i x))))
    {Lu Rv : Signal (Vec (2 * r))}
    (hLu : Aff (addWires (vecInputs (2 * r)) gs) Lu)
    (hRv : Aff (addWires (vecInputs (2 * r)) gs) Rv)
    (hh1_1 : Aff (addWire (addWires (vecInputs (2 * r)) gs) (mul Lu Rv)) h1)
    (pf : SurplusOnePortForm r gs α β)
    (hpq : pf.d1.val / 2 = pf.d2.val / 2) :
    let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
    pf.N p = vzero ∧ γ p = true := by
  let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
  have hh0_aff : Aff (addWires (vecInputs (2 * r)) gs) h0 := by rw [hh0_eq]; exact aff_of_decomp c0 a0 γ
  have hd1_val : pf.d1.val = 2 * p.val := by have := pf.hd12; dsimp only [p]; omega
  have hd2_val : pf.d2.val = 2 * p.val + 1 := by have := pf.hd12; dsimp only [p]; omega
  obtain ⟨hB_closed, hgStar_clean⟩ := surplus1_case_eq_basis pf hpq
  change ∀ u : Fin (2 * r), (pf.basisRow u).val = if u.val < 2 * p.val then u.val else u.val + 2 at hB_closed
  let gate : Fin r → Fin (r + 1) := removeIdx p
  -- Explicit formula for `pf.gStar t p` purely in terms of `t` (on coords `< 2*p`)!
  let ℓL : Vec (2 * r) := pf.dep1
  let ℓR : Vec (2 * r) := pf.dep2
  let σL : Fin r → Bool := fun j => pf.fbD1 (gate j)
  let σR : Fin r → Bool := fun j => pf.fbD2 (gate j)
  have hℓL_hi : ∀ u : Fin (2 * r), 2 * p.val ≤ u.val → ℓL u = false := by
    intro u hu
    cases h : ℓL u
    · rfl
    · exfalso; have hlt := pf.hdep1_lt u h; rw [hB_closed] at hlt
      have hnot : ¬(u.val < 2 * p.val) := by omega
      simp only [hnot, ↓reduceIte] at hlt; omega
  have hℓR_hi : ∀ u : Fin (2 * r), 2 * p.val ≤ u.val → ℓR u = false := by
    intro u hu
    cases h : ℓR u
    · rfl
    · exfalso; have hlt := pf.hdep2_lt u h; rw [hB_closed] at hlt
      have hnot : ¬(u.val < 2 * p.val) := by omega
      simp only [hnot, ↓reduceIte] at hlt; omega
  have hσL_hi : ∀ j : Fin r, p.val ≤ j.val → σL j = false := by
    intro j hj
    refine pf.hfbD1_tri (gate j) ?_
    dsimp only [gate, removeIdx]; have hnot : ¬(j.val < p.val) := by omega
    simp only [hnot, ↓reduceDIte]; omega
  have hσR_hi : ∀ j : Fin r, p.val ≤ j.val → σR j = false := by
    intro j hj
    refine pf.hfbD2_tri (gate j) ?_
    dsimp only [gate, removeIdx]; have hnot : ¬(j.val < p.val) := by omega
    simp only [hnot, ↓reduceDIte]; omega
  let Lp : Vec (2 * r) → Bool := fun t =>
    xor pf.const1 (xor (vdot ℓL t) (xorFin r (fun j => σL j && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩))))
  let Rp : Vec (2 * r) → Bool := fun t =>
    xor pf.const2 (xor (vdot ℓR t) (xorFin r (fun j => σR j && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩))))
  have hgStar_p : ∀ t, pf.gStar t p = (Lp t && Rp t) := by
    intro t
    rw [pf.hport_eq hpq t]
    dsimp only [Lp, Rp, vdot, ℓL, ℓR, σL, σR]
    congr 1
    · congr 2
      rw [xorFin_removeIdx p (fun j => pf.fbD1 j && pf.gStar t j) (by rw [pf.hfbD1_tri p (Nat.le_refl _)]; rfl)]
      exact xorFin_congr fun j => by rw [hgStar_clean j t]
    · congr 2
      rw [xorFin_removeIdx p (fun j => pf.fbD2 j && pf.gStar t j) (by rw [pf.hfbD2_tri p (by dsimp only [p]; omega)]; rfl)]
      exact xorFin_congr fun j => by rw [hgStar_clean j t]
  have hgStar_p_dep : ∀ t1 t2 : Vec (2 * r), (∀ u : Fin (2 * r), u.val < 2 * p.val → t1 u = t2 u) →
      pf.gStar t1 p = pf.gStar t2 p := by
    intro t1 t2 heq
    rw [hgStar_p t1, hgStar_p t2]
    have hL : Lp t1 = Lp t2 := by
      dsimp only [Lp, vdot]; congr 1; congr 1
      · exact xorFin_congr fun u => by
          by_cases hu : u.val < 2 * p.val
          · rw [heq u hu]
          · rw [hℓL_hi u (by omega)]; rfl
      · exact xorFin_congr fun j => by
          by_cases hj : j.val < p.val
          · rw [heq ⟨2 * j.val, by omega⟩ (by dsimp only; omega),
                heq ⟨2 * j.val + 1, by omega⟩ (by dsimp only; omega)]
          · rw [hσL_hi j (by omega)]; rfl
    have hR : Rp t1 = Rp t2 := by
      dsimp only [Rp, vdot]; congr 1; congr 1
      · exact xorFin_congr fun u => by
          by_cases hu : u.val < 2 * p.val
          · rw [heq u hu]
          · rw [hℓR_hi u (by omega)]; rfl
      · exact xorFin_congr fun j => by
          by_cases hj : j.val < p.val
          · rw [heq ⟨2 * j.val, by omega⟩ (by dsimp only; omega),
                heq ⟨2 * j.val + 1, by omega⟩ (by dsimp only; omega)]
          · rw [hσR_hi j (by omega)]; rfl
    rw [hL, hR]
  -- Clean feedback vectors `fbc j = pf.fb (gate j)` and `Nc j = pf.N (gate j)`!
  let fbc : Fin r → Vec (2 * r) := fun j => pf.fb (gate j)
  let Nc : Fin r → Vec (2 * r) := fun j => pf.N (gate j)
  have hfbc_tri : ∀ (j : Fin r) (u : Fin (2 * r)), u.val / 2 ≤ j.val → fbc j u = false := by
    intro j u hu
    refine pf.hfb_tri (gate j) u ?_
    rw [hB_closed u]; dsimp only [gate, removeIdx]
    by_cases hj : j.val < p.val <;> by_cases hup : u.val < 2 * p.val <;>
      simp only [hj, hup, ↓reduceDIte, ↓reduceIte] <;> omega
  have hfbp_lo : ∀ u : Fin (2 * r), u.val < 2 * p.val → pf.fb p u = false := by
    intro u hu
    refine pf.hfb_tri p u ?_
    rw [hB_closed u]; simp only [hu, ↓reduceIte]; omega
  have hΨ_split : ∀ t, pf.Ψ t =
      vxor pf.x0 (vxor (pf.A t)
        (vxor (vscale (pf.gStar t p) (pf.N p))
              (vxorFin r (fun j => vscale (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩) (Nc j))))) := by
    intro t; rw [pf.hΨ_def t]
    congr 2; funext i; simp only [vxorFin]
    rw [xorFin_split_idx p (fun j => vscale (pf.gStar t j) (pf.N j) i)]
    congr 1; exact xorFin_congr fun j => by rw [hgStar_clean j t]
  -- Decompose `h0`!
  have hh0_Ψ : ∀ t, h0 (pf.Ψ t) =
      xor c0 (xor (vdot a0 (pf.Ψ t))
        (xor (γ p && pf.gStar t p)
             (xorFin r (fun j => γ (gate j) && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩))))) := by
    intro t; rw [hh0_eq]; dsimp only
    congr 2
    rw [xorFin_split_idx p (fun i => γ i && gs i (pf.Ψ t)), pf.hgs_star t p]
    congr 1; exact xorFin_congr fun j => by rw [pf.hgs_star t (gate j), hgStar_clean j t]
  -- Helper: `A vzero = vzero` and `A (vxorFin ...) = ...`
  have hA0 : pf.A vzero = vzero := by
    have h := pf.hA_lin vzero vzero; rw [vxor_self] at h
    funext i; have hi := congrFun h i; simp only [vxor] at hi
    cases hm : pf.A vzero i
    · rfl
    · simp [hm] at hi
  -- Helper: `polar h0 u (A v) = 0` for all `v` implies `u = 0`!
  have hpol_A_zero : ∀ u : Vec (2 * r), (∀ m : Fin (2 * r), polar h0 u (pf.A (vbasis m)) = false) → u = vzero := by
    intro u hu
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨w, hw⟩ := hnd0 u hne
    have hMw : w = pf.A (pf.M w) := (pf.hAM w).symm
    rw [hMw, vec_eq_vxorFin_vbasis (pf.M w), lin_vxorFin pf.A pf.hA_lin hA0, polar_vxorFin_left hq0] at hw
    have h0' : xorFin (2 * r) (fun m => polar h0 (pf.A (vscale (pf.M w m) (vbasis m))) u) = false := by
      rw [xorFin_congr (g := fun _ => false) fun m => by
        rw [lin_vscale pf.A hA0, polar_vscale_left, polar_symm, hu m, Bool.and_false]]
      exact xorFin_zero (2 * r)
    rw [h0'] at hw; cases hw
  -- **STEP 1: Prove `pf.N p = vzero`!**
  have hNp_zero : pf.N p = vzero := by
    refine Classical.byContradiction fun hNp_nz => ?_
    -- Show `∃ m : Fin (2*r), 2 * p.val ≤ m.val ∧ polar h0 (pf.N p) (pf.A (vbasis m)) = true`!
    have hex_m : ∃ m : Fin (2 * r), 2 * p.val ≤ m.val ∧ polar h0 (pf.N p) (pf.A (vbasis m)) = true := by
      refine Classical.byContradiction fun hno => ?_
      have hNp_hi0 : ∀ m : Fin (2 * r), 2 * p.val ≤ m.val → polar h0 (pf.N p) (pf.A (vbasis m)) = false := by
        intro m hm; cases hb : polar h0 (pf.N p) (pf.A (vbasis m))
        · rfl
        · exact False.elim (hno ⟨m, hm, hb⟩)
      -- Then for EVERY `a` with `2*p ≤ a` and EVERY `b` with `b/2 ≠ a/2`, `polar h0 (A e_a) (A e_b) = false`!
      have hoff : ∀ a b : Fin (2 * r), 2 * p.val ≤ a.val → a.val / 2 ≠ b.val / 2 →
          polar h0 (pf.A (vbasis a)) (pf.A (vbasis b)) = false := by
        intro a b ha hne
        -- Evaluate `h0 (Ψ (u e_a ⊕ v e_b))`!
        let tOf (u v : Bool) : Vec (2 * r) := vxor (vscale u (vbasis a)) (vscale v (vbasis b))
        have hclean0 : ∀ (u v : Bool) (j : Fin r), (tOf u v ⟨2 * j.val, by omega⟩ && tOf u v ⟨2 * j.val + 1, by omega⟩) = false := by
          intro u v j
          have hdis : ¬(a.val / 2 = j.val ∧ b.val / 2 = j.val) := fun ⟨h1, h2⟩ => hne (by omega)
          dsimp only [tOf, vxor, vscale, vbasis]
          by_cases ha0 : a.val = 2 * j.val
          · have ha1 : a ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
            have hb1 : b ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => hdis ⟨by omega, by have := congrArg Fin.val e; dsimp only at this; omega⟩
            simp [ha1, hb1]
          · by_cases hb0 : b.val = 2 * j.val
            · have ha1 : a ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => hdis ⟨by have := congrArg Fin.val e; dsimp only at this; omega, by omega⟩
              have hb1 : b ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
              simp [ha1, hb1]
            · have ha' : a ≠ ⟨2 * j.val, by omega⟩ := fun e => ha0 (congrArg Fin.val e)
              have hb' : b ≠ ⟨2 * j.val, by omega⟩ := fun e => hb0 (congrArg Fin.val e)
              simp [ha', hb']
        have hgp_indep : ∀ u v, pf.gStar (tOf u v) p = pf.gStar (tOf false v) p := fun u v =>
          hgStar_p_dep _ _ fun s hs => by
            have hne_as : a ≠ s := fun e => by rw [← e] at hs; omega
            simp [tOf, vxor, vscale, vbasis, hne_as]
        let g0 := pf.gStar (tOf false false) p
        let g1 := pf.gStar (tOf false true) p
        let Δ := xor g0 g1
        have hgp_lin : ∀ u v, pf.gStar (tOf u v) p = xor g0 (v && Δ) := fun u v => by
          rw [hgp_indep u v]; cases v
          · simp [g0]
          · simp only [Bool.true_and, Δ, g0, g1]; cases pf.gStar (tOf false false) p <;> cases pf.gStar (tOf false true) p <;> rfl
        have hΨ_uv : ∀ u v, pf.Ψ (tOf u v) =
            vxor (vxor pf.x0 (vscale g0 (pf.N p)))
              (vxor (vscale u (pf.A (vbasis a))) (vscale v (vxor (pf.A (vbasis b)) (vscale Δ (pf.N p))))) := fun u v => by
          rw [hΨ_split (tOf u v), hgp_lin u v]
          have hxf0 : vxorFin r (fun j => vscale (tOf u v ⟨2 * j.val, by omega⟩ && tOf u v ⟨2 * j.val + 1, by omega⟩) (Nc j)) = vzero := by
            rw [vxorFin_congr fun j => by rw [hclean0 u v j, vscale_false]]; exact vxorFin_zero r
          rw [hxf0, vxor_zero_right]
          dsimp only [tOf]
          rw [pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0]
          funext i; simp only [vxor, vscale]
          cases pf.x0 i <;> cases u <;> cases pf.A (vbasis a) i <;> cases v <;>
            cases pf.A (vbasis b) i <;> cases g0 <;> cases Δ <;> cases pf.N p i <;> rfl
        have h2q := quad_2deriv hq0 (vxor pf.x0 (vscale g0 (pf.N p))) (pf.A (vbasis a)) (vxor (pf.A (vbasis b)) (vscale Δ (pf.N p)))
        -- Compare with circuit side `hh0_Ψ` (whose 2nd deriv in `(u, v)` is `false`!)
        have hcirc : ∀ u v, h0 (pf.Ψ (tOf u v)) =
            xor c0 (xor (vdot a0 (pf.Ψ (tOf u v))) (γ p && xor g0 (v && Δ))) := fun u v => by
          rw [hh0_Ψ (tOf u v), hgp_lin u v]
          have hxf0 : xorFin r (fun j => γ (gate j) && (tOf u v ⟨2 * j.val, by omega⟩ && tOf u v ⟨2 * j.val + 1, by omega⟩)) = false := by
            rw [xorFin_congr fun j => by rw [hclean0 u v j, Bool.and_false]]; exact xorFin_zero r
          rw [hxf0, Bool.xor_false]
        have h2c : xor (xor (h0 (pf.Ψ (tOf false false))) (h0 (pf.Ψ (tOf true false))))
                       (xor (h0 (pf.Ψ (tOf false true))) (h0 (pf.Ψ (tOf true true)))) = false := by
          rw [hcirc false false, hcirc true false, hcirc false true, hcirc true true,
              hΨ_uv false false, hΨ_uv true false, hΨ_uv false true, hΨ_uv true true]
          simp only [vscale_false, vscale_true, vxor_zero_left, vxor_zero_right, vdot_xor_right,
            Bool.false_and, Bool.true_and, Bool.xor_false]
          generalize c0 = vc; generalize vdot a0 pf.x0 = vx; generalize vdot a0 (vscale g0 (pf.N p)) = v0
          generalize vdot a0 (pf.A (vbasis a)) = va; generalize vdot a0 (pf.A (vbasis b)) = vb
          generalize vdot a0 (vscale Δ (pf.N p)) = v1; generalize γ p = vγ; generalize g0 = vg; generalize Δ = vΔ
          cases vc <;> cases vx <;> cases v0 <;> cases va <;> cases vb <;> cases v1 <;> cases vγ <;> cases vg <;> cases vΔ <;> rfl
        have h00 := hΨ_uv false false; simp only [vscale_false, vxor_zero_right] at h00
        have h10 := hΨ_uv true false; simp only [vscale_true, vscale_false, vxor_zero_right] at h10
        have h01 := hΨ_uv false true; simp only [vscale_false, vscale_true, vxor_zero_left] at h01
        have h11 := hΨ_uv true true; simp only [vscale_true] at h11
        rw [h00, h10, h01, h11] at h2c
        rw [h2q] at h2c
        rw [polar_linear_right hq0, polar_symm h0 (pf.A (vbasis a)) (vscale Δ (pf.N p)),
            polar_vscale_left, hNp_hi0 a ha, Bool.and_false, Bool.xor_false] at h2c
        exact h2c
      -- Therefore every block `j ≥ p` has `polar h0 (A e_{2j}) (A e_{2j+1}) = true`!
      have hdiag_hi : ∀ j : Fin r, p.val ≤ j.val →
          polar h0 (pf.A (vbasis ⟨2 * j.val, by omega⟩)) (pf.A (vbasis ⟨2 * j.val + 1, by omega⟩)) = true := by
        intro j hj
        cases hb : polar h0 (pf.A (vbasis ⟨2 * j.val, by omega⟩)) (pf.A (vbasis ⟨2 * j.val + 1, by omega⟩))
        · exfalso
          have hAe_nz : pf.A (vbasis ⟨2 * j.val, by omega⟩) ≠ vzero := fun ez => by
            have := congrArg pf.M ez; rw [pf.hMA] at this
            have hM0 : pf.M vzero = vzero := by
              have h := pf.hM_lin vzero vzero; rw [vxor_self] at h
              funext i; have hi := congrFun h i; simp only [vxor] at hi
              cases hm : pf.M vzero i
              · rfl
              · simp [hm] at hi
            rw [hM0] at this
            have h0 := congrFun this ⟨2 * j.val, by omega⟩; simp [vbasis, vzero] at h0
          refine hAe_nz (hpol_A_zero _ fun m => ?_)
          by_cases hjm : m.val / 2 = j.val
          · by_cases hm0 : m = ⟨2 * j.val, by omega⟩
            · rw [hm0]; exact polar_diag h0 _
            · have hm1 : m = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by
                have hne : m.val ≠ 2 * j.val := fun e => hm0 (Fin.ext e)
                dsimp only; omega)
              rw [hm1]; exact hb
          · exact hoff ⟨2 * j.val, by omega⟩ m (by dsimp only; omega) (by dsimp only; omega)
        · rfl
      -- Now deduce `pf.fb p = vzero`, contradicting `pf.N p ≠ vzero`!
      have hfbp0 : pf.fb p = vzero := by
        funext u
        by_cases hu : u.val < 2 * p.val
        · exact hfbp_lo u hu
        · let j : Fin r := ⟨u.val / 2, by omega⟩
          let u' : Fin (2 * r) := ⟨if u.val % 2 = 0 then u.val + 1 else u.val - 1, by split <;> omega⟩
          have hu'_hi : 2 * p.val ≤ u'.val := by dsimp only [u']; split <;> omega
          have hu'_eq : polar h0 (pf.N p) (pf.A (vbasis u')) = pf.fb p u := by
            have h1 : pf.N p = vxorFin (2 * r) (fun s => pf.A (vscale (pf.fb p s) (vbasis s))) := by
              rw [pf.hN_def p, ← lin_vxorFin pf.A pf.hA_lin hA0, ← vec_eq_vxorFin_vbasis (pf.fb p)]
            rw [h1, polar_vxorFin_left hq0]
            rw [xorFin_single u _ (fun s hs => by
              rw [lin_vscale pf.A hA0, polar_vscale_left]
              by_cases hsu : s.val / 2 = u.val / 2
              · have hsu' : s = u' := Fin.ext (by
                  have hne : s.val ≠ u.val := fun e => hs (Fin.ext e)
                  dsimp only [u']; split <;> omega)
                rw [hsu', polar_diag]; simp
              · rw [polar_symm, hoff u' s hu'_hi (by dsimp only [u']; split <;> omega)]; simp)]
            rw [lin_vscale pf.A hA0, polar_vscale_left]
            have hpair : polar h0 (pf.A (vbasis u)) (pf.A (vbasis u')) = true := by
              have hdj := hdiag_hi j (by dsimp only [j]; omega)
              by_cases hev : u.val % 2 = 0
              · have h1 : u = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp only [j]; omega)
                have h2 : u' = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp only [j, u']; simp [hev]; omega)
                exact (congrArg (fun x => polar h0 (pf.A (vbasis x)) _) h1).trans
                  ((congrArg (fun y => polar h0 _ (pf.A (vbasis y))) h2).trans hdj)
              · have h1 : u' = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp only [j, u']; simp [hev]; omega)
                have h2 : u = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp only [j]; omega)
                rw [polar_symm]
                exact (congrArg (fun x => polar h0 (pf.A (vbasis x)) _) h1).trans
                  ((congrArg (fun y => polar h0 _ (pf.A (vbasis y))) h2).trans hdj)
            rw [hpair, Bool.and_true]
          have h0 := hNp_hi0 u' hu'_hi
          rw [hu'_eq] at h0; exact h0
      exact hNp_nz (by rw [pf.hN_def p, hfbp0, hA0])
    -- Now use `m` (with `2*p ≤ m` and `polar h0 (pf.N p) (pf.A (vbasis m)) = true`) to kill cross-block 2nd derivs of `gStar · p`!
    obtain ⟨m, hm_hi, hm_pol⟩ := hex_m
    have hcross : ∀ (t0 : Vec (2 * r)) (a b : Fin (2 * r)),
        a.val < 2 * p.val → b.val < 2 * p.val → a.val / 2 ≠ b.val / 2 →
        xor (xor (pf.gStar t0 p) (pf.gStar (vxor t0 (vbasis a)) p))
            (xor (pf.gStar (vxor t0 (vbasis b)) p) (pf.gStar (vxor (vxor t0 (vbasis a)) (vbasis b)) p)) = false := by
      intro t0 a b ha hb hne
      -- Replace `t0` by `t0'` zeroed on coordinates `≥ 2*p`!
      let t0' : Vec (2 * r) := fun u => if u.val < 2 * p.val then t0 u else false
      have heq_t0 : ∀ (u v : Bool),
          pf.gStar (vxor t0 (vxor (vscale u (vbasis a)) (vscale v (vbasis b)))) p =
          pf.gStar (vxor t0' (vxor (vscale u (vbasis a)) (vscale v (vbasis b)))) p := fun u v =>
        hgStar_p_dep _ _ fun s hs => by simp [t0', vxor, hs]
      let tOf (u v w : Bool) : Vec (2 * r) :=
        vxor t0' (vxor (vscale u (vbasis a)) (vxor (vscale v (vbasis b)) (vscale w (vbasis m))))
      have hgp_w : ∀ u v w, pf.gStar (tOf u v w) p = pf.gStar (tOf u v false) p := fun u v w =>
        hgStar_p_dep _ _ fun s hs => by
          have hne_ms : m ≠ s := fun e => by rw [← e] at hs; omega
          simp [tOf, vxor, vscale, vbasis, hne_ms]
      -- Compute `h0 (Ψ (tOf u v false)) ^^ h0 (Ψ (tOf u v true))`!
      have hΨ_w : ∀ u v, pf.Ψ (tOf u v true) = vxor (pf.Ψ (tOf u v false)) (pf.A (vbasis m)) := by
        intro u v
        rw [hΨ_split (tOf u v true), hΨ_split (tOf u v false), hgp_w u v true]
        have hclean_w : ∀ j : Fin r,
            (tOf u v true ⟨2 * j.val, by omega⟩ && tOf u v true ⟨2 * j.val + 1, by omega⟩) =
            (tOf u v false ⟨2 * j.val, by omega⟩ && tOf u v false ⟨2 * j.val + 1, by omega⟩) := by
          intro j
          by_cases hjm : j.val = m.val / 2
          · -- On block `m/2 ≥ p`, `t0'` is 0 AND `a, b` are `< 2*p`, so the partner of `m` is `false`!
            have h0lt : ¬(2 * j.val < 2 * p.val) := by omega
            have h1lt : ¬(2 * j.val + 1 < 2 * p.val) := by omega
            have ha0 : a ≠ ⟨2 * j.val, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
            have hb0 : b ≠ ⟨2 * j.val, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
            have ha1 : a ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
            have hb1 : b ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
            by_cases hm0 : m.val = 2 * j.val
            · have hm1 : m ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
              simp [tOf, t0', h1lt, vxor, vscale, vbasis, ha1, hb1, hm1]
            · have hm' : m ≠ ⟨2 * j.val, by omega⟩ := fun e => hm0 (congrArg Fin.val e)
              simp [tOf, t0', h0lt, vxor, vscale, vbasis, ha0, hb0, hm']
          · have hm0 : m ≠ ⟨2 * j.val, by omega⟩ := fun e => hjm (by rw [e]; dsimp only; omega)
            have hm1 : m ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => hjm (by rw [e]; dsimp only; omega)
            simp [tOf, vxor, vscale, vbasis, hm0, hm1]
        have hxf : vxorFin r (fun j => vscale (tOf u v true ⟨2 * j.val, by omega⟩ && tOf u v true ⟨2 * j.val + 1, by omega⟩) (Nc j)) =
            vxorFin r (fun j => vscale (tOf u v false ⟨2 * j.val, by omega⟩ && tOf u v false ⟨2 * j.val + 1, by omega⟩) (Nc j)) :=
          vxorFin_congr fun j => by rw [hclean_w j]
        rw [hxf]
        have hAt : pf.A (tOf u v true) = vxor (pf.A (tOf u v false)) (pf.A (vbasis m)) := by
          rw [← pf.hA_lin]; congr 1; funext s; simp only [tOf, vxor, vscale, vbasis]
          cases t0' s <;> cases (u && decide (a = s)) <;> cases (v && decide (b = s)) <;> cases decide (m = s) <;> rfl
        rw [hAt]
        funext i; simp only [vxor]
        cases pf.x0 i <;> cases pf.A (tOf u v false) i <;> cases pf.A (vbasis m) i <;>
          cases (vscale (pf.gStar (tOf u v false) p) (pf.N p) i) <;>
          cases (vxorFin r (fun j => vscale (tOf u v false ⟨2 * j.val, by omega⟩ && tOf u v false ⟨2 * j.val + 1, by omega⟩) (Nc j)) i) <;> rfl
      -- Compute `h0 (Ψ (tOf u v true)) ^^ h0 (Ψ (tOf u v false))` on the circuit side: CONSTANT `vdot a0 (A e_m)`!
      have hdiff_c : ∀ u v, xor (h0 (pf.Ψ (tOf u v false))) (h0 (pf.Ψ (tOf u v true))) = vdot a0 (pf.A (vbasis m)) := by
        intro u v
        rw [hh0_Ψ (tOf u v false), hh0_Ψ (tOf u v true), hΨ_w u v, hgp_w u v true, vdot_xor_right]
        have hclean_w : ∀ j : Fin r,
            (tOf u v true ⟨2 * j.val, by omega⟩ && tOf u v true ⟨2 * j.val + 1, by omega⟩) =
            (tOf u v false ⟨2 * j.val, by omega⟩ && tOf u v false ⟨2 * j.val + 1, by omega⟩) := by
          intro j
          by_cases hjm : j.val = m.val / 2
          · have h0lt : ¬(2 * j.val < 2 * p.val) := by omega
            have h1lt : ¬(2 * j.val + 1 < 2 * p.val) := by omega
            have ha0 : a ≠ ⟨2 * j.val, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
            have hb0 : b ≠ ⟨2 * j.val, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
            have ha1 : a ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
            have hb1 : b ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
            by_cases hm0 : m.val = 2 * j.val
            · have hm1 : m ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
              simp [tOf, t0', h1lt, vxor, vscale, vbasis, ha1, hb1, hm1]
            · have hm' : m ≠ ⟨2 * j.val, by omega⟩ := fun e => hm0 (congrArg Fin.val e)
              simp [tOf, t0', h0lt, vxor, vscale, vbasis, ha0, hb0, hm']
          · have hm0 : m ≠ ⟨2 * j.val, by omega⟩ := fun e => hjm (by rw [e]; dsimp only; omega)
            have hm1 : m ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => hjm (by rw [e]; dsimp only; omega)
            simp [tOf, vxor, vscale, vbasis, hm0, hm1]
        have hxf : xorFin r (fun j => γ (gate j) && (tOf u v true ⟨2 * j.val, by omega⟩ && tOf u v true ⟨2 * j.val + 1, by omega⟩)) =
            xorFin r (fun j => γ (gate j) && (tOf u v false ⟨2 * j.val, by omega⟩ && tOf u v false ⟨2 * j.val + 1, by omega⟩)) :=
          xorFin_congr fun j => by rw [hclean_w j]
        rw [hxf]
        generalize c0 = vc; generalize vdot a0 (pf.Ψ (tOf u v false)) = v1; generalize vdot a0 (pf.A (vbasis m)) = vm
        generalize (γ p && pf.gStar (tOf u v false) p) = vp
        generalize xorFin r (fun j => γ (gate j) && (tOf u v false ⟨2 * j.val, by omega⟩ && tOf u v false ⟨2 * j.val + 1, by omega⟩)) = vr
        cases vc <;> cases v1 <;> cases vm <;> cases vp <;> cases vr <;> rfl
      -- Compute the SAME difference on the quadratic side!
      have hdiff_q : ∀ u v, xor (h0 (pf.Ψ (tOf u v false))) (h0 (pf.Ψ (tOf u v true))) =
          xor (xor (h0 (pf.A (vbasis m))) (h0 vzero)) (polar h0 (pf.Ψ (tOf u v false)) (pf.A (vbasis m))) := fun u v => by
        rw [hΨ_w u v, quad_eval_xor h0]
        generalize h0 (pf.Ψ (tOf u v false)) = v1; generalize h0 (pf.A (vbasis m)) = v2
        generalize h0 vzero = v3; generalize polar h0 (pf.Ψ (tOf u v false)) (pf.A (vbasis m)) = v4
        cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> rfl
      -- Therefore the 2nd derivative in `(u, v)` of `polar h0 (pf.Ψ (tOf u v false)) (A e_m)` is `false`!
      have h2pol0 : xor (xor (polar h0 (pf.Ψ (tOf false false false)) (pf.A (vbasis m)))
                             (polar h0 (pf.Ψ (tOf true false false)) (pf.A (vbasis m))))
                        (xor (polar h0 (pf.Ψ (tOf false true false)) (pf.A (vbasis m)))
                             (polar h0 (pf.Ψ (tOf true true false)) (pf.A (vbasis m)))) = false := by
        have h00 := (hdiff_q false false).symm.trans (hdiff_c false false)
        have h10 := (hdiff_q true false).symm.trans (hdiff_c true false)
        have h01 := (hdiff_q false true).symm.trans (hdiff_c false true)
        have h11 := (hdiff_q true true).symm.trans (hdiff_c true true)
        generalize xor (h0 (pf.A (vbasis m))) (h0 vzero) = K at h00 h10 h01 h11
        generalize vdot a0 (pf.A (vbasis m)) = C at h00 h10 h01 h11
        generalize polar h0 (pf.Ψ (tOf false false false)) (pf.A (vbasis m)) = p00 at h00 ⊢
        generalize polar h0 (pf.Ψ (tOf true false false)) (pf.A (vbasis m)) = p10 at h10 ⊢
        generalize polar h0 (pf.Ψ (tOf false true false)) (pf.A (vbasis m)) = p01 at h01 ⊢
        generalize polar h0 (pf.Ψ (tOf true true false)) (pf.A (vbasis m)) = p11 at h11 ⊢
        cases K <;> cases C <;> cases p00 <;> cases p10 <;> cases p01 <;> cases p11 <;> simp at h00 h10 h01 h11 ⊢
      -- Now notice `pf.Ψ (tOf u v false) = affine(u, v) ⊕ gStar(tOf u v false, p) · N_p`!
      have hΨ_uv_xor : vxor (vxor (pf.Ψ (tOf false false false)) (pf.Ψ (tOf true false false)))
          (vxor (pf.Ψ (tOf false true false)) (pf.Ψ (tOf true true false))) =
          vscale (xor (xor (pf.gStar (tOf false false false) p) (pf.gStar (tOf true false false) p))
                      (xor (pf.gStar (tOf false true false) p) (pf.gStar (tOf true true false) p))) (pf.N p) := by
        rw [hΨ_split (tOf false false false), hΨ_split (tOf true false false),
            hΨ_split (tOf false true false), hΨ_split (tOf true true false)]
        have hAt_sum : vxor (vxor (pf.A (tOf false false false)) (pf.A (tOf true false false)))
            (vxor (pf.A (tOf false true false)) (pf.A (tOf true true false))) = vzero := by
          rw [← pf.hA_lin, ← pf.hA_lin, ← pf.hA_lin]
          have h0 : vxor (vxor (tOf false false false) (tOf true false false))
              (vxor (tOf false true false) (tOf true true false)) = vzero := by
            funext s; simp only [tOf, vxor, vscale, vbasis, vzero]
            cases t0' s <;> cases decide (a = s) <;> cases decide (b = s) <;> rfl
          rw [h0, hA0]
        have hclean_sum : ∀ j : Fin r,
            xor (xor (tOf false false false ⟨2 * j.val, by omega⟩ && tOf false false false ⟨2 * j.val + 1, by omega⟩)
                     (tOf true false false ⟨2 * j.val, by omega⟩ && tOf true false false ⟨2 * j.val + 1, by omega⟩))
                (xor (tOf false true false ⟨2 * j.val, by omega⟩ && tOf false true false ⟨2 * j.val + 1, by omega⟩)
                     (tOf true true false ⟨2 * j.val, by omega⟩ && tOf true true false ⟨2 * j.val + 1, by omega⟩)) = false := by
          intro j
          by_cases ha_j : a.val / 2 = j.val
          · have hb_j : b.val / 2 ≠ j.val := by omega
            have hb0 : b ≠ ⟨2 * j.val, by omega⟩ := fun e => hb_j (by rw [e]; dsimp only; omega)
            have hb1 : b ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => hb_j (by rw [e]; dsimp only; omega)
            simp [tOf, vxor, vscale, vbasis, hb0, hb1]
          · have ha0 : a ≠ ⟨2 * j.val, by omega⟩ := fun e => ha_j (by rw [e]; dsimp only; omega)
            have ha1 : a ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => ha_j (by rw [e]; dsimp only; omega)
            simp [tOf, vxor, vscale, vbasis, ha0, ha1]
        funext i
        have hA_i := congrFun hAt_sum i
        simp only [vxor, vzero] at hA_i
        have hxf_i : xor (xor (vxorFin r (fun j => vscale (tOf false false false ⟨2 * j.val, by omega⟩ && tOf false false false ⟨2 * j.val + 1, by omega⟩) (Nc j)) i)
                              (vxorFin r (fun j => vscale (tOf true false false ⟨2 * j.val, by omega⟩ && tOf true false false ⟨2 * j.val + 1, by omega⟩) (Nc j)) i))
                         (xor (vxorFin r (fun j => vscale (tOf false true false ⟨2 * j.val, by omega⟩ && tOf false true false ⟨2 * j.val + 1, by omega⟩) (Nc j)) i)
                              (vxorFin r (fun j => vscale (tOf true true false ⟨2 * j.val, by omega⟩ && tOf true true false ⟨2 * j.val + 1, by omega⟩) (Nc j)) i)) = false := by
          simp only [vxorFin, ← xorFin_xor]
          rw [xorFin_congr (g := fun _ => false) fun j => by
            have hc := hclean_sum j
            dsimp only [vscale]
            generalize (tOf false false false ⟨2 * j.val, by omega⟩ && tOf false false false ⟨2 * j.val + 1, by omega⟩) = b00 at hc ⊢
            generalize (tOf true false false ⟨2 * j.val, by omega⟩ && tOf true false false ⟨2 * j.val + 1, by omega⟩) = b10 at hc ⊢
            generalize (tOf false true false ⟨2 * j.val, by omega⟩ && tOf false true false ⟨2 * j.val + 1, by omega⟩) = b01 at hc ⊢
            generalize (tOf true true false ⟨2 * j.val, by omega⟩ && tOf true true false ⟨2 * j.val + 1, by omega⟩) = b11 at hc ⊢
            cases b00 <;> cases b10 <;> cases b01 <;> cases b11 <;> cases Nc j i <;> simp at hc ⊢]
          exact xorFin_zero r
        simp only [vxor, vscale]
        generalize pf.x0 i = vx0
        generalize pf.A (tOf false false false) i = a00 at hA_i ⊢
        generalize pf.A (tOf true false false) i = a10 at hA_i ⊢
        generalize pf.A (tOf false true false) i = a01 at hA_i ⊢
        generalize pf.A (tOf true true false) i = a11 at hA_i ⊢
        generalize pf.gStar (tOf false false false) p = g00
        generalize pf.gStar (tOf true false false) p = g10
        generalize pf.gStar (tOf false true false) p = g01
        generalize pf.gStar (tOf true true false) p = g11
        generalize pf.N p i = vn
        generalize vxorFin r (fun j => vscale (tOf false false false ⟨2 * j.val, by omega⟩ && tOf false false false ⟨2 * j.val + 1, by omega⟩) (Nc j)) i = c00 at hxf_i ⊢
        generalize vxorFin r (fun j => vscale (tOf true false false ⟨2 * j.val, by omega⟩ && tOf true false false ⟨2 * j.val + 1, by omega⟩) (Nc j)) i = c10 at hxf_i ⊢
        generalize vxorFin r (fun j => vscale (tOf false true false ⟨2 * j.val, by omega⟩ && tOf false true false ⟨2 * j.val + 1, by omega⟩) (Nc j)) i = c01 at hxf_i ⊢
        generalize vxorFin r (fun j => vscale (tOf true true false ⟨2 * j.val, by omega⟩ && tOf true true false ⟨2 * j.val + 1, by omega⟩) (Nc j)) i = c11 at hxf_i ⊢
        have hxor_rearr : ∀ x1 x2 x3 x4 y1 y2 y3 y4 : Bool,
            xor (xor (xor x1 y1) (xor x2 y2)) (xor (xor x3 y3) (xor x4 y4)) =
            xor (xor (xor x1 x2) (xor x3 x4)) (xor (xor y1 y2) (xor y3 y4)) := by
          intro x1 x2 x3 x4 y1 y2 y3 y4
          cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases y1 <;> cases y2 <;> cases y3 <;> cases y4 <;> rfl
        rw [hxor_rearr vx0 vx0 vx0 vx0]
        rw [hxor_rearr a00 a10 a01 a11]
        rw [hxor_rearr (g00 && vn) (g10 && vn) (g01 && vn) (g11 && vn)]
        have hx0_4 : xor (xor vx0 vx0) (xor vx0 vx0) = false := by cases vx0 <;> rfl
        rw [hx0_4, hA_i, hxf_i, Bool.false_xor, Bool.false_xor, Bool.xor_false]
        cases g00 <;> cases g10 <;> cases g01 <;> cases g11 <;> cases vn <;> rfl
      rw [← hq0.polar_linear_left, ← hq0.polar_linear_left, ← hq0.polar_linear_left, hΨ_uv_xor,
          polar_vscale_left, hm_pol, Bool.and_true] at h2pol0
      have h00 : tOf false false false = t0' := by simp [tOf, vscale_false, vxor_zero_right]
      have h10 : tOf true false false = vxor t0' (vbasis a) := by simp [tOf, vscale_true, vscale_false, vxor_zero_right]
      have h01 : tOf false true false = vxor t0' (vbasis b) := by simp [tOf, vscale_true, vscale_false, vxor_zero_left, vxor_zero_right]
      have h11 : tOf true true false = vxor (vxor t0' (vbasis a)) (vbasis b) := by
        simp [tOf, vscale_true, vscale_false, vxor_zero_right, vxor_assoc]
      rw [h00, h10, h01, h11] at h2pol0
      have e00 := heq_t0 false false; simp only [vscale_false, vxor_zero_right] at e00
      have e10 := heq_t0 true false; simp only [vscale_true, vscale_false, vxor_zero_right] at e10
      have e01 := heq_t0 false true; simp only [vscale_false, vscale_true, vxor_zero_left] at e01
      have e11 := heq_t0 true true; simp only [vscale_true, ← vxor_assoc] at e11
      rw [e00, e10, e01, e11]; exact h2pol0
    -- By `block_decomp_of_cross_deriv_zero`, `pf.gStar t p` is a sum of linear + block-diagonal `< p`!
    obtain ⟨cG, αG, δG, hαG_hi, hδG_hi, hG_eq⟩ :=
      block_decomp_of_cross_deriv_zero p.val (by omega) (fun t => pf.gStar t p) hgStar_p_dep hcross
    -- Substitute `t = pf.Φ x` to express `gs p x` in `Aff(vecInputs, gs_{< p})`!
    -- From `x = pf.Ψ (pf.Φ x)`, applying `pf.M` gives `pf.Φ x u = pf.M pf.x0 u ⊕ pf.M x u ⊕ ∑_j pf.fb j u && gs j x`!
    have hM0 : pf.M vzero = vzero := by
      have h := pf.hM_lin vzero vzero; rw [vxor_self] at h
      funext i; have hi := congrFun h i; simp only [vxor] at hi
      cases hm : pf.M vzero i
      · rfl
      · simp [hm] at hi
    have hΦ_eq : ∀ x u, pf.Φ x u =
        xor (pf.M pf.x0 u) (xor (pf.M x u) (xorFin (r + 1) (fun j => pf.fb j u && gs j x))) := by
      intro x u
      have h1 : pf.M x = pf.M (pf.Ψ (pf.Φ x)) := by rw [pf.hΨΦ x]
      rw [pf.hΨ_def (pf.Φ x), pf.hM_lin, pf.hM_lin, pf.hMA, lin_vxorFin pf.M pf.hM_lin hM0] at h1
      have h2 : vxorFin (r + 1) (fun j => pf.M (vscale (pf.gStar (pf.Φ x) j) (pf.N j))) =
          vxorFin (r + 1) (fun j => vscale (gs j x) (pf.fb j)) :=
        vxorFin_congr fun j => by
          rw [lin_vscale pf.M hM0, pf.hN_def j, pf.hMA]
          have hgj : pf.gStar (pf.Φ x) j = gs j x := by
            have := pf.hgs_star (pf.Φ x) j; rw [pf.hΨΦ x] at this; exact this.symm
          rw [hgj]
      rw [h2] at h1
      have hu := congrFun h1 u
      simp only [vxor, vxorFin, vscale] at hu
      have hcomm : xorFin (r + 1) (fun j => gs j x && pf.fb j u) =
          xorFin (r + 1) (fun j => pf.fb j u && gs j x) :=
        xorFin_congr fun j => Bool.and_comm _ _
      rw [hcomm] at hu
      generalize pf.M x u = mx at hu ⊢; generalize pf.M pf.x0 u = m0 at hu ⊢
      generalize pf.Φ x u = ph at hu ⊢; generalize xorFin (r + 1) (fun j => pf.fb j u && gs j x) = fbv at hu ⊢
      cases mx <;> cases m0 <;> cases ph <;> cases fbv <;> simp at hu ⊢
    -- Compute `cr`, `ar`, `ρ` so that `gs p x = cr ⊕ vdot ar x ⊕ ∑_{j < p} ρ j && gs j x`!
    let cr : Bool := xor cG (vdot αG (pf.M pf.x0))
    let ar : Vec (2 * r) := fun i => vdot αG (pf.M (vbasis i))
    let ρ : Fin (r + 1) → Bool := fun j =>
      xor (vdot αG (pf.fb j))
          (if hj : j.val < p.val then δG ⟨j.val, by omega⟩ else false)
    have hρ_tri : ∀ j : Fin (r + 1), p.val ≤ j.val → ρ j = false := by
      intro j hj
      dsimp only [ρ]
      have hnot : ¬(j.val < p.val) := by omega
      simp only [hnot, ↓reduceDIte, Bool.xor_false]
      dsimp only [vdot]
      rw [xorFin_congr (g := fun _ => false) fun u => by
        by_cases hu : u.val < 2 * p.val
        · have h0 : pf.fb j u = false := by
            refine pf.hfb_tri j u ?_
            rw [hB_closed u]; simp only [hu, ↓reduceIte]; omega
          rw [h0, Bool.and_false]
        · rw [hαG_hi u (by omega)]; rfl]
      exact xorFin_zero (2 * r)
    have hred : ∀ x, gs p x = xor cr (xor (vdot ar x) (xorFin (r + 1) (fun j => ρ j && gs j x))) := by
      intro x
      have hgp : gs p x = pf.gStar (pf.Φ x) p := by
        have := pf.hgs_star (pf.Φ x) p; rwa [pf.hΨΦ x] at this
      rw [hgp, hG_eq (pf.Φ x)]
      have hvdot_Φ : vdot αG (pf.Φ x) =
          xor (vdot αG (pf.M pf.x0))
            (xor (vdot ar x) (xorFin (r + 1) (fun j => vdot αG (pf.fb j) && gs j x))) := by
        have hMx : vdot αG (pf.M x) = vdot ar x := by
          have hMx_eq : pf.M x = vxorFin (2 * r) (fun i => pf.M (vscale (x i) (vbasis i))) := by
            rw [← lin_vxorFin pf.M pf.hM_lin hM0, ← vec_eq_vxorFin_vbasis x]
          rw [hMx_eq]
          dsimp only [vdot, vxorFin, ar]
          have h1 : xorFin (2 * r) (fun u => αG u && xorFin (2 * r) (fun i => pf.M (vscale (x i) (vbasis i)) u)) =
              xorFin (2 * r) (fun u => xorFin (2 * r) (fun i => x i && (αG u && pf.M (vbasis i) u))) :=
            xorFin_congr fun u => by
              rw [← xorFin_and_left]
              exact xorFin_congr fun i => by
                rw [lin_vscale pf.M hM0]; simp only [vscale]
                cases αG u <;> cases x i <;> cases pf.M (vbasis i) u <;> rfl
          rw [h1, xorFin_comm]
          exact xorFin_congr fun i => by
            rw [Bool.and_comm (xorFin (2 * r) _) (x i), ← xorFin_and_left]
        rw [← hMx]
        dsimp only [vdot]
        have hsub : ∀ u, (αG u && pf.Φ x u) =
            xor (αG u && pf.M pf.x0 u)
              (xor (αG u && pf.M x u)
                   (xorFin (r + 1) (fun j => (αG u && pf.fb j u) && gs j x))) := fun u => by
          rw [hΦ_eq x u]
          have h1 : (αG u && xorFin (r + 1) (fun j => pf.fb j u && gs j x)) =
              xorFin (r + 1) (fun j => (αG u && pf.fb j u) && gs j x) := by
            rw [← xorFin_and_left]
            exact xorFin_congr fun j => by cases αG u <;> cases pf.fb j u <;> cases gs j x <;> rfl
          rw [← h1]
          cases αG u <;> cases pf.M pf.x0 u <;> cases pf.M x u <;>
            cases xorFin (r + 1) (fun j => pf.fb j u && gs j x) <;> rfl
        rw [xorFin_congr hsub, xorFin_xor, xorFin_xor]
        congr 2
        rw [xorFin_comm]
        exact xorFin_congr fun j => by
          rw [Bool.and_comm, ← xorFin_and_left]
          exact xorFin_congr fun u => Bool.and_comm _ _
      have hδ_eq : xorFin r (fun j => δG j && (pf.Φ x ⟨2 * j.val, by omega⟩ && pf.Φ x ⟨2 * j.val + 1, by omega⟩)) =
          xorFin (r + 1) (fun j => (if hj : j.val < p.val then δG ⟨j.val, by omega⟩ else false) && gs j x) := by
        rw [xorFin_removeIdx p (fun j => (if hj : j.val < p.val then δG ⟨j.val, by omega⟩ else false) && gs j x)
              (by simp [Nat.lt_irrefl])]
        exact xorFin_congr fun j => by
          have hgj : (pf.Φ x ⟨2 * j.val, by omega⟩ && pf.Φ x ⟨2 * j.val + 1, by omega⟩) = gs (gate j) x := by
            rw [← hgStar_clean j (pf.Φ x)]
            have h1 := pf.hgs_star (pf.Φ x) (gate j); rw [pf.hΨΦ x] at h1; exact h1.symm
          rw [hgj]
          dsimp only [gate, removeIdx]
          by_cases hj : j.val < p.val
          · simp only [hj, ↓reduceDIte]
          · simp only [hj, ↓reduceDIte, hδG_hi j (by omega)]
            have hnot : ¬(j.val + 1 < p.val) := by omega
            simp [hnot]
      rw [hvdot_Φ, hδ_eq]
      have hρ_split : xorFin (r + 1) (fun j => ρ j && gs j x) =
          xor (xorFin (r + 1) (fun j => vdot αG (pf.fb j) && gs j x))
              (xorFin (r + 1) (fun j => (if hj : j.val < p.val then δG ⟨j.val, by omega⟩ else false) && gs j x)) := by
        rw [← xorFin_xor]
        exact xorFin_congr fun j => by
          dsimp only [ρ]
          cases vdot αG (pf.fb j) <;> cases (if hj : j.val < p.val then δG ⟨j.val, by omega⟩ else false) <;>
            cases gs j x <;> rfl
      rw [hρ_split]
      dsimp only [cr]
      generalize cG = v1; generalize vdot αG (pf.M pf.x0) = v2; generalize vdot ar x = v3
      generalize xorFin (r + 1) (fun j => vdot αG (pf.fb j) && gs j x) = v4
      generalize xorFin (r + 1) (fun j => (if hj : j.val < p.val then δG ⟨j.val, by omega⟩ else false) && gs j x) = v5
      cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> rfl
    exact redundant_gate_contra (by omega) gs cL cR aL aR α β htri hgi hq0 hq1 hnd0 hnd1 hnd01 hh0_aff
      hLu hRv hh1_1 p cr ar ρ hρ_tri hred
  -- Since `pf.N p = vzero`, `pf.fb p = vzero` and ALL gates have zero feedback from `p`!
  have hfbp_zero : pf.fb p = vzero := by
    have := congrArg pf.M (pf.hN_def p)
    rw [pf.hMA, hNp_zero] at this
    have hM0 : pf.M vzero = vzero := by
      have h := pf.hM_lin vzero vzero; rw [vxor_self] at h
      funext i; have hi := congrFun h i; simp only [vxor] at hi
      cases hm : pf.M vzero i
      · rfl
      · simp [hm] at hi
    rw [hM0] at this; exact this.symm
  have hαβp_zero : ∀ i : Fin (r + 1), α i p = false ∧ β i p = false := by
    intro i
    by_cases hip : i = p
    · subst hip; exact htri p p (Nat.le_refl _)
    · let j : Fin r := compressIdx p i hip
      have hj : gate j = i := removeIdx_compressIdx p i hip
      have h0L : pf.fb p ⟨2 * j.val, by omega⟩ = false := congrFun hfbp_zero _
      have h0R : pf.fb p ⟨2 * j.val + 1, by omega⟩ = false := congrFun hfbp_zero _
      have hfb_at : ∀ (u : Fin (2 * r)) (k : Nat) (hk : k < 2 * r + 2),
          (pf.basisRow u).val = k →
          pf.fb p u = if k % 2 == 0 then α ⟨k / 2, by omega⟩ p else β ⟨k / 2, by omega⟩ p := by
        intro u k hk hval; rw [pf.hfb_spec p u]; subst hval; rfl
      have hj_val : (gate j).val = i.val := congrArg Fin.val hj
      have hvalL : (pf.basisRow ⟨2 * j.val, by omega⟩).val = 2 * i.val := by
        rw [hB_closed, ← hj_val]; dsimp only [gate, removeIdx]
        by_cases hjp : j.val < p.val
        · have h2 : 2 * j.val < 2 * p.val := by omega
          simp only [hjp, h2, ↓reduceDIte, ↓reduceIte]
        · have h2 : ¬(2 * j.val < 2 * p.val) := by omega
          simp only [hjp, h2, ↓reduceDIte, ↓reduceIte]; omega
      have hvalR : (pf.basisRow ⟨2 * j.val + 1, by omega⟩).val = 2 * i.val + 1 := by
        rw [hB_closed, ← hj_val]; dsimp only [gate, removeIdx]
        by_cases hjp : j.val < p.val
        · have h2 : 2 * j.val + 1 < 2 * p.val := by omega
          simp only [hjp, h2, ↓reduceDIte, ↓reduceIte]
        · have h2 : ¬(2 * j.val + 1 < 2 * p.val) := by omega
          simp only [hjp, h2, ↓reduceDIte, ↓reduceIte]; omega
      rw [hfb_at ⟨2 * j.val, by omega⟩ (2 * i.val) (by omega) hvalL] at h0L
      rw [hfb_at ⟨2 * j.val + 1, by omega⟩ (2 * i.val + 1) (by omega) hvalR] at h0R
      have hev : (2 * i.val) % 2 = 0 := by omega
      have hod : (2 * i.val + 1) % 2 = 1 := by omega
      have hdivL : (⟨(2 * i.val) / 2, by omega⟩ : Fin (r + 1)) = i := Fin.ext (by dsimp only; omega)
      have hdivR : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin (r + 1)) = i := Fin.ext (by dsimp only; omega)
      simp only [hev, beq_self_eq_true, ↓reduceIte, hdivL] at h0L
      have h10 : (1 == 0) = false := rfl
      simp only [hod, h10, Bool.false_eq_true, ↓reduceIte, hdivR] at h0R
      exact ⟨h0L, h0R⟩
  -- **STEP 2: Prove `γ p = true`!**
  have hγp : γ p = true := by
    cases hγ : γ p
    · exfalso
      have hh0_no : Aff (addWires (vecInputs (2 * r)) (fun j : Fin r => gs (removeIdx p j))) h0 := by
        have heq : h0 = fun x => xor c0 (xor (vdot a0 x) (xorFin r (fun j => γ (removeIdx p j) && gs (removeIdx p j) x))) := by
          rw [hh0_eq]; funext x; congr 2
          exact xorFin_removeIdx p (fun i => γ i && gs i x) (by rw [hγ]; rfl)
        rw [heq]; exact aff_of_decomp c0 a0 (fun j => γ (removeIdx p j))
      exact unused_zerofb_gate_contra hr gs cL cR aL aR α β htri hgi hq0 hq1 hnd0 hnd1 hnd01
        hLu hRv hh1_1 p hαβp_zero hh0_no
    · rfl
  exact ⟨hNp_zero, hγp⟩

/-- Helper for Case 1 (`p = q`): exact 2nd-, 3rd-, and 4th-derivative identities. -/
private theorem surplus1_case_eq_derivs {r : Nat}
    {gs : Fin (r + 1) → Signal (Vec (2 * r))}
    {α β : Fin (r + 1) → Fin (r + 1) → Bool}
    {h0 : Vec (2 * r) → Bool} (hq0 : IsQuadratic h0)
    {c0 : Bool} {a0 : Vec (2 * r)} {γ : Fin (r + 1) → Bool}
    (hh0_eq : h0 = fun x => xor c0 (xor (vdot a0 x) (xorFin (r + 1) (fun i => γ i && gs i x))))
    (pf : SurplusOnePortForm r gs α β)
    (hpq : pf.d1.val / 2 = pf.d2.val / 2)
    (hNp_zero : pf.N ⟨pf.d1.val / 2, by omega⟩ = vzero)
    (hγp : γ ⟨pf.d1.val / 2, by omega⟩ = true) :
    let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
    let gate : Fin r → Fin (r + 1) := removeIdx p
    (∀ a b : Fin (2 * r), a.val / 2 ≠ b.val / 2 →
      polar h0 (pf.A (vbasis a)) (pf.A (vbasis b)) = xor (pf.dep1 a && pf.dep2 b) (pf.dep2 a && pf.dep1 b)) ∧
    (∀ (j : Fin r) (m : Fin (2 * r)), m.val / 2 ≠ j.val →
      polar h0 (pf.N (gate j)) (pf.A (vbasis m)) = xor (pf.fbD1 (gate j) && pf.dep2 m) (pf.fbD2 (gate j) && pf.dep1 m)) ∧
    (∀ j k : Fin r, j ≠ k →
      polar h0 (pf.N (gate j)) (pf.N (gate k)) =
        xor (pf.fbD1 (gate j) && pf.fbD2 (gate k)) (pf.fbD2 (gate j) && pf.fbD1 (gate k))) := by
  let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
  obtain ⟨_, hgStar_clean⟩ := surplus1_case_eq_basis pf hpq
  let gate : Fin r → Fin (r + 1) := removeIdx p
  let ℓL : Vec (2 * r) := pf.dep1
  let ℓR : Vec (2 * r) := pf.dep2
  let σL : Fin r → Bool := fun j => pf.fbD1 (gate j)
  let σR : Fin r → Bool := fun j => pf.fbD2 (gate j)
  let Lp : Vec (2 * r) → Bool := fun t =>
    xor pf.const1 (xor (vdot ℓL t) (xorFin r (fun j => σL j && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩))))
  let Rp : Vec (2 * r) → Bool := fun t =>
    xor pf.const2 (xor (vdot ℓR t) (xorFin r (fun j => σR j && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩))))
  have hgStar_p : ∀ t, pf.gStar t p = (Lp t && Rp t) := by
    intro t; rw [pf.hport_eq hpq t]; dsimp only [Lp, Rp, vdot, ℓL, ℓR, σL, σR]; congr 1
    · congr 2
      rw [xorFin_removeIdx p (fun j => pf.fbD1 j && pf.gStar t j) (by rw [pf.hfbD1_tri p (Nat.le_refl _)]; rfl)]
      exact xorFin_congr fun j => by rw [hgStar_clean j t]
    · congr 2
      rw [xorFin_removeIdx p (fun j => pf.fbD2 j && pf.gStar t j) (by rw [pf.hfbD2_tri p (by dsimp only [p]; omega)]; rfl)]
      exact xorFin_congr fun j => by rw [hgStar_clean j t]
  let Nc : Fin r → Vec (2 * r) := fun j => pf.N (gate j)
  have hΨ_clean : ∀ t, pf.Ψ t =
      vxor pf.x0 (vxor (pf.A t) (vxorFin r (fun j => vscale (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩) (Nc j)))) := by
    intro t; rw [pf.hΨ_def t]
    congr 2; funext i; simp only [vxorFin]
    rw [xorFin_split_idx p (fun j => vscale (pf.gStar t j) (pf.N j) i), hNp_zero]
    simp only [vscale, vzero, Bool.and_false, Bool.false_xor]
    exact xorFin_congr fun j => by rw [hgStar_clean j t]
  have hh0_Ψ : ∀ t, h0 (pf.Ψ t) =
      xor c0 (xor (vdot a0 (pf.Ψ t))
        (xor (γ p && pf.gStar t p)
             (xorFin r (fun j => γ (gate j) && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩))))) := by
    intro t; rw [hh0_eq]; dsimp only; congr 2
    rw [xorFin_split_idx p (fun i => γ i && gs i (pf.Ψ t)), pf.hgs_star t p]
    congr 1; exact xorFin_congr fun j => by rw [pf.hgs_star t (gate j), hgStar_clean j t]
  have hA0 : pf.A vzero = vzero := by
    have h := pf.hA_lin vzero vzero; rw [vxor_self] at h
    funext i; have hi := congrFun h i; simp only [vxor] at hi
    cases hm : pf.A vzero i
    · rfl
    · simp [hm] at hi
  -- **STEP 3: Derive the Exact 2nd-, 3rd-, and 4th-Derivative Equations!**
  -- (3a) Off-block 2nd derivative:
  have hdeg2 : ∀ a b : Fin (2 * r), a.val / 2 ≠ b.val / 2 →
      polar h0 (pf.A (vbasis a)) (pf.A (vbasis b)) = xor (ℓL a && ℓR b) (ℓR a && ℓL b) := by
    intro a b hne
    let tOf (u v : Bool) : Vec (2 * r) := vxor (vscale u (vbasis a)) (vscale v (vbasis b))
    have hclean0 : ∀ (u v : Bool) (j : Fin r), (tOf u v ⟨2 * j.val, by omega⟩ && tOf u v ⟨2 * j.val + 1, by omega⟩) = false := by
      intro u v j
      have hdis : ¬(a.val / 2 = j.val ∧ b.val / 2 = j.val) := fun ⟨h1, h2⟩ => hne (by omega)
      dsimp only [tOf, vxor, vscale, vbasis]
      by_cases ha0 : a.val = 2 * j.val
      · have ha1 : a ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
        have hb1 : b ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => hdis ⟨by omega, by have := congrArg Fin.val e; dsimp only at this; omega⟩
        simp [ha1, hb1]
      · by_cases hb0 : b.val = 2 * j.val
        · have ha1 : a ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => hdis ⟨by have := congrArg Fin.val e; dsimp only at this; omega, by omega⟩
          have hb1 : b ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
          simp [ha1, hb1]
        · have ha' : a ≠ ⟨2 * j.val, by omega⟩ := fun e => ha0 (congrArg Fin.val e)
          have hb' : b ≠ ⟨2 * j.val, by omega⟩ := fun e => hb0 (congrArg Fin.val e)
          simp [ha', hb']
    have hΨ_uv : ∀ u v, pf.Ψ (tOf u v) = vxor pf.x0 (vxor (vscale u (pf.A (vbasis a))) (vscale v (pf.A (vbasis b)))) := fun u v => by
      rw [hΨ_clean (tOf u v)]
      have hxf0 : vxorFin r (fun j => vscale (tOf u v ⟨2 * j.val, by omega⟩ && tOf u v ⟨2 * j.val + 1, by omega⟩) (Nc j)) = vzero := by
        rw [vxorFin_congr fun j => by rw [hclean0 u v j, vscale_false]]; exact vxorFin_zero r
      rw [hxf0, vxor_zero_right]
      dsimp only [tOf]; rw [pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0]
    have hgp_uv : ∀ u v, pf.gStar (tOf u v) p =
        (xor pf.const1 (xor (u && ℓL a) (v && ℓL b)) && xor pf.const2 (xor (u && ℓR a) (v && ℓR b))) := fun u v => by
      rw [hgStar_p (tOf u v)]; dsimp only [Lp, Rp]
      have hxfL : xorFin r (fun j => σL j && (tOf u v ⟨2 * j.val, by omega⟩ && tOf u v ⟨2 * j.val + 1, by omega⟩)) = false := by
        rw [xorFin_congr (g := fun _ => false) fun j => by rw [hclean0 u v j, Bool.and_false]]; exact xorFin_zero r
      have hxfR : xorFin r (fun j => σR j && (tOf u v ⟨2 * j.val, by omega⟩ && tOf u v ⟨2 * j.val + 1, by omega⟩)) = false := by
        rw [xorFin_congr (g := fun _ => false) fun j => by rw [hclean0 u v j, Bool.and_false]]; exact xorFin_zero r
      rw [hxfL, hxfR, Bool.xor_false, Bool.xor_false]
      have hdot : ∀ ℓ : Vec (2 * r), vdot ℓ (tOf u v) = xor (u && ℓ a) (v && ℓ b) := fun ℓ => by
        dsimp only [tOf]; rw [vdot_xor_right]
        have h1 : ∀ c (e : Fin (2 * r)), vdot ℓ (vscale c (vbasis e)) = (c && ℓ e) := fun c e => by
          cases c
          · rw [vscale_false, vdot_zero_right]; rfl
          · rw [vscale_true, vdot_vbasis_right]; simp
        rw [h1, h1]
      rw [hdot ℓL, hdot ℓR]
    have hh0_uv : ∀ u v, h0 (pf.Ψ (tOf u v)) =
        xor c0 (xor (vdot a0 (pf.Ψ (tOf u v))) (pf.gStar (tOf u v) p)) := fun u v => by
      rw [hh0_Ψ (tOf u v), hγp, Bool.true_and]
      have hxf0 : xorFin r (fun j => γ (gate j) && (tOf u v ⟨2 * j.val, by omega⟩ && tOf u v ⟨2 * j.val + 1, by omega⟩)) = false := by
        rw [xorFin_congr (g := fun _ => false) fun j => by rw [hclean0 u v j, Bool.and_false]]; exact xorFin_zero r
      rw [hxf0, Bool.xor_false]
    have h2q := quad_2deriv hq0 pf.x0 (pf.A (vbasis a)) (pf.A (vbasis b))
    have h00 : pf.Ψ (tOf false false) = pf.x0 := by rw [hΨ_uv]; simp [vscale_false, vxor_zero_right]
    have h10 : pf.Ψ (tOf true false) = vxor pf.x0 (pf.A (vbasis a)) := by rw [hΨ_uv]; simp [vscale_true, vscale_false, vxor_zero_right]
    have h01 : pf.Ψ (tOf false true) = vxor pf.x0 (pf.A (vbasis b)) := by rw [hΨ_uv]; simp [vscale_false, vscale_true, vxor_zero_left]
    have h11 : pf.Ψ (tOf true true) = vxor pf.x0 (vxor (pf.A (vbasis a)) (pf.A (vbasis b))) := by rw [hΨ_uv]; simp [vscale_true]
    rw [← h11, ← h10, ← h01, ← h00] at h2q
    rw [← h2q, hh0_uv false false, hh0_uv true false, hh0_uv false true, hh0_uv true true,
        h00, h10, h01, h11, hgp_uv false false, hgp_uv true false, hgp_uv false true, hgp_uv true true]
    simp only [vdot_xor_right, Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_false]
    generalize c0 = vc; generalize vdot a0 pf.x0 = vx; generalize vdot a0 (pf.A (vbasis a)) = va
    generalize vdot a0 (pf.A (vbasis b)) = vb; generalize pf.const1 = c1; generalize pf.const2 = c2
    generalize ℓL a = la; generalize ℓL b = lb; generalize ℓR a = ra; generalize ℓR b = rb
    cases vc <;> cases vx <;> cases va <;> cases vb <;> cases c1 <;> cases c2 <;>
      cases la <;> cases lb <;> cases ra <;> cases rb <;> rfl
  -- (3b) 3rd derivative for `j : Fin r`, `m : Fin (2*r)` with `m/2 ≠ j`:
  have hdeg3 : ∀ (j : Fin r) (m : Fin (2 * r)), m.val / 2 ≠ j.val →
      polar h0 (Nc j) (pf.A (vbasis m)) = xor (σL j && ℓR m) (σR j && ℓL m) := by
    intro j m hne
    let u0 : Fin (2 * r) := ⟨2 * j.val, by omega⟩
    let u1 : Fin (2 * r) := ⟨2 * j.val + 1, by omega⟩
    let tOf (u v w : Bool) : Vec (2 * r) :=
      vxor (vscale u (vbasis u0)) (vxor (vscale v (vbasis u1)) (vscale w (vbasis m)))
    have hclean_uv : ∀ (u v w : Bool) (k : Fin r),
        (tOf u v w ⟨2 * k.val, by omega⟩ && tOf u v w ⟨2 * k.val + 1, by omega⟩) =
        if k = j then (u && v) else false := by
      intro u v w k
      by_cases hkj : k = j
      · subst hkj
        have hm0 : m ≠ u0 := fun e => hne (by rw [e]; dsimp only [u0]; omega)
        have hm1 : m ≠ u1 := fun e => hne (by rw [e]; dsimp only [u1]; omega)
        have h01 : u0 ≠ u1 := fun e => by have := congrArg Fin.val e; dsimp only [u0, u1] at this; omega
        have h10 : u1 ≠ u0 := h01.symm
        change (tOf u v w u0 && tOf u v w u1) = if k = k then (u && v) else false
        simp [tOf, vxor, vscale, vbasis, hm0, hm1, h01, h10]
      · simp only [hkj, ↓reduceIte]
        have hkj_val : k.val ≠ j.val := fun e => hkj (Fin.ext e)
        have hu0_0 : u0 ≠ ⟨2 * k.val, by omega⟩ := fun e => hkj_val (by have := congrArg Fin.val e; dsimp only [u0] at this; omega)
        have hu1_0 : u1 ≠ ⟨2 * k.val, by omega⟩ := fun e => hkj_val (by have := congrArg Fin.val e; dsimp only [u1] at this; omega)
        have hu0_1 : u0 ≠ ⟨2 * k.val + 1, by omega⟩ := fun e => hkj_val (by have := congrArg Fin.val e; dsimp only [u0] at this; omega)
        have hu1_1 : u1 ≠ ⟨2 * k.val + 1, by omega⟩ := fun e => hkj_val (by have := congrArg Fin.val e; dsimp only [u1] at this; omega)
        by_cases hm0 : m.val = 2 * k.val
        · have hm1 : m ≠ ⟨2 * k.val + 1, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
          simp [tOf, vxor, vscale, vbasis, hu0_1, hu1_1, hm1]
        · have hm' : m ≠ ⟨2 * k.val, by omega⟩ := fun e => hm0 (congrArg Fin.val e)
          simp [tOf, vxor, vscale, vbasis, hu0_0, hu1_0, hm']
    have hΨ_uvw : ∀ u v w, pf.Ψ (tOf u v w) =
        vxor pf.x0 (vxor (vscale u (pf.A (vbasis u0)))
          (vxor (vscale v (pf.A (vbasis u1)))
            (vxor (vscale w (pf.A (vbasis m))) (vscale (u && v) (Nc j))))) := fun u v w => by
      rw [hΨ_clean (tOf u v w)]
      have hxf : vxorFin r (fun k => vscale (tOf u v w ⟨2 * k.val, by omega⟩ && tOf u v w ⟨2 * k.val + 1, by omega⟩) (Nc k)) =
          vscale (u && v) (Nc j) := by
        rw [vxorFin_congr fun k => by rw [hclean_uv u v w k]]
        rw [vxorFin_single j (fun k => vscale (if k = j then (u && v) else false) (Nc k)) (fun k hk => by simp [hk, vscale_false])]
        simp
      rw [hxf]
      dsimp only [tOf]
      rw [pf.hA_lin, pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0, lin_vscale pf.A hA0]
      simp only [vxor_assoc]
    have hgp_uvw : ∀ u v w, pf.gStar (tOf u v w) p =
        (xor pf.const1 (xor (xor (u && ℓL u0) (xor (v && ℓL u1) (w && ℓL m))) (σL j && (u && v))) &&
         xor pf.const2 (xor (xor (u && ℓR u0) (xor (v && ℓR u1) (w && ℓR m))) (σR j && (u && v)))) := fun u v w => by
      rw [hgStar_p (tOf u v w)]; dsimp only [Lp, Rp]
      have hxfL : xorFin r (fun k => σL k && (tOf u v w ⟨2 * k.val, by omega⟩ && tOf u v w ⟨2 * k.val + 1, by omega⟩)) =
          (σL j && (u && v)) := by
        rw [xorFin_congr fun k => by rw [hclean_uv u v w k]]
        rw [xorFin_single j _ (fun k hk => by simp [hk])]; simp
      have hxfR : xorFin r (fun k => σR k && (tOf u v w ⟨2 * k.val, by omega⟩ && tOf u v w ⟨2 * k.val + 1, by omega⟩)) =
          (σR j && (u && v)) := by
        rw [xorFin_congr fun k => by rw [hclean_uv u v w k]]
        rw [xorFin_single j _ (fun k hk => by simp [hk])]; simp
      have hdot : ∀ ℓ : Vec (2 * r), vdot ℓ (tOf u v w) = xor (u && ℓ u0) (xor (v && ℓ u1) (w && ℓ m)) := fun ℓ => by
        dsimp only [tOf]; rw [vdot_xor_right, vdot_xor_right]
        have h1 : ∀ c (e : Fin (2 * r)), vdot ℓ (vscale c (vbasis e)) = (c && ℓ e) := fun c e => by
          cases c
          · rw [vscale_false, vdot_zero_right]; rfl
          · rw [vscale_true, vdot_vbasis_right]; simp
        rw [h1, h1, h1]
      rw [hxfL, hxfR, hdot ℓL, hdot ℓR]
    have hh0_uvw : ∀ u v w, h0 (pf.Ψ (tOf u v w)) =
        xor c0 (xor (vdot a0 (pf.Ψ (tOf u v w))) (xor (pf.gStar (tOf u v w) p) (γ (gate j) && (u && v)))) := fun u v w => by
      rw [hh0_Ψ (tOf u v w), hγp, Bool.true_and]
      congr 2; congr 1
      rw [xorFin_congr fun k => by rw [hclean_uv u v w k]]
      rw [xorFin_single j _ (fun k hk => by simp [hk])]; simp
    have h3q := quad_3deriv hq0 pf.x0 (pf.A (vbasis u0)) (pf.A (vbasis u1)) (pf.A (vbasis m)) (Nc j)
    dsimp only at h3q
    have hF_eq : ∀ u v w, h0 (vxor pf.x0 (vxor (vscale u (pf.A (vbasis u0)))
        (vxor (vscale v (pf.A (vbasis u1))) (vxor (vscale w (pf.A (vbasis m))) (vscale (u && v) (Nc j)))))) =
        h0 (pf.Ψ (tOf u v w)) := fun u v w => by rw [hΨ_uvw u v w]
    -- Compute the `w`-difference cleanly via a 6-Boolean identity!
    have hw_diff : ∀ u v : Bool,
        xor (h0 (pf.Ψ (tOf u v false))) (h0 (pf.Ψ (tOf u v true))) =
        xor (vdot a0 (pf.A (vbasis m)))
          (xor (xor (xor pf.const1 (xor (xor (u && ℓL u0) (v && ℓL u1)) (σL j && (u && v))) && ℓR m)
                    (xor pf.const2 (xor (xor (u && ℓR u0) (v && ℓR u1)) (σR j && (u && v))) && ℓL m))
               (ℓL m && ℓR m)) := by
      intro u v
      rw [hh0_uvw u v false, hh0_uvw u v true]
      have hΨ_diff : pf.Ψ (tOf u v true) = vxor (pf.Ψ (tOf u v false)) (pf.A (vbasis m)) := by
        rw [hΨ_uvw u v true, hΨ_uvw u v false]
        funext i; simp only [vxor, vscale_false, vscale_true, vzero]
        cases pf.x0 i <;> cases vscale u (pf.A (vbasis u0)) i <;> cases vscale v (pf.A (vbasis u1)) i <;>
          cases pf.A (vbasis m) i <;> cases vscale (u && v) (Nc j) i <;> rfl
      rw [hΨ_diff, vdot_xor_right, hgp_uvw u v false, hgp_uvw u v true]
      simp only [Bool.false_and, Bool.true_and, Bool.xor_false]
      have hL1 : xor pf.const1 (xor (xor (u && ℓL u0) (xor (v && ℓL u1) (ℓL m))) (σL j && (u && v))) =
          xor (xor pf.const1 (xor (xor (u && ℓL u0) (v && ℓL u1)) (σL j && (u && v)))) (ℓL m) := by
        generalize pf.const1 = a; generalize (u && ℓL u0) = b; generalize (v && ℓL u1) = c
        generalize ℓL m = d; generalize (σL j && (u && v)) = e
        cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
      have hR1 : xor pf.const2 (xor (xor (u && ℓR u0) (xor (v && ℓR u1) (ℓR m))) (σR j && (u && v))) =
          xor (xor pf.const2 (xor (xor (u && ℓR u0) (v && ℓR u1)) (σR j && (u && v)))) (ℓR m) := by
        generalize pf.const2 = a; generalize (u && ℓR u0) = b; generalize (v && ℓR u1) = c
        generalize ℓR m = d; generalize (σR j && (u && v)) = e
        cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
      rw [hL1, hR1]
      generalize c0 = vc; generalize vdot a0 (pf.Ψ (tOf u v false)) = vd; generalize vdot a0 (pf.A (vbasis m)) = vm
      generalize xor pf.const1 (xor (xor (u && ℓL u0) (v && ℓL u1)) (σL j && (u && v))) = L0
      generalize xor pf.const2 (xor (xor (u && ℓR u0) (v && ℓR u1)) (σR j && (u && v))) = R0
      generalize ℓL m = lm; generalize ℓR m = rm; generalize (γ (gate j) && (u && v)) = vg
      cases vc <;> cases vd <;> cases vm <;> cases L0 <;> cases R0 <;> cases lm <;> cases rm <;> cases vg <;> rfl
    rw [← h3q]
    rw [hF_eq false false false, hF_eq false false true, hF_eq true false false, hF_eq true false true,
        hF_eq false true false, hF_eq false true true, hF_eq true true false, hF_eq true true true]
    rw [hw_diff false false, hw_diff true false, hw_diff false true, hw_diff true true]
    have h3_rearr : ∀ (K lm rm : Bool) (L00 L10 L01 L11 R00 R10 R01 R11 : Bool),
        xor (xor (xor K (xor (xor (L00 && rm) (R00 && lm)) (lm && rm)))
                 (xor K (xor (xor (L10 && rm) (R10 && lm)) (lm && rm))))
            (xor (xor K (xor (xor (L01 && rm) (R01 && lm)) (lm && rm)))
                 (xor K (xor (xor (L11 && rm) (R11 && lm)) (lm && rm)))) =
        xor (xor (xor L00 L10) (xor L01 L11) && rm) (xor (xor R00 R10) (xor R01 R11) && lm) := by
      intro K lm rm L00 L10 L01 L11 R00 R10 R01 R11
      have h1 : ∀ a b c d : Bool,
          xor (xor K (xor (xor a b) (lm && rm))) (xor K (xor (xor c d) (lm && rm))) = xor (xor a c) (xor b d) := by
        intro a b c d; cases K <;> cases lm <;> cases rm <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl
      rw [h1, h1]
      have h2 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
          xor (xor (xor a0 a1) (xor b0 b1)) (xor (xor a2 a3) (xor b2 b3)) =
          xor (xor (xor a0 a1) (xor a2 a3)) (xor (xor b0 b1) (xor b2 b3)) := by
        intro a0 a1 a2 a3 b0 b1 b2 b3
        cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
      rw [h2]; congr 1
      · cases L00 <;> cases L10 <;> cases L01 <;> cases L11 <;> cases rm <;> rfl
      · cases R00 <;> cases R10 <;> cases R01 <;> cases R11 <;> cases lm <;> rfl
    rw [h3_rearr]
    have h4_blk : ∀ c a b σ : Bool,
        xor (xor (xor c (xor (xor (false && a) (false && b)) (σ && (false && false))))
                 (xor c (xor (xor (true && a) (false && b)) (σ && (true && false)))))
            (xor (xor c (xor (xor (false && a) (true && b)) (σ && (false && true))))
                 (xor c (xor (xor (true && a) (true && b)) (σ && (true && true))))) = σ := by
      intro c a b σ; cases c <;> cases a <;> cases b <;> cases σ <;> rfl
    rw [h4_blk, h4_blk]
  -- (3c) 4th derivative for `j, k : Fin r` with `j ≠ k`:
  have hdeg4 : ∀ j k : Fin r, j ≠ k →
      polar h0 (Nc j) (Nc k) = xor (σL j && σR k) (σR j && σL k) := by
    intro j k hjk
    let u0 : Fin (2 * r) := ⟨2 * j.val, by omega⟩
    let u1 : Fin (2 * r) := ⟨2 * j.val + 1, by omega⟩
    let v0 : Fin (2 * r) := ⟨2 * k.val, by omega⟩
    let v1 : Fin (2 * r) := ⟨2 * k.val + 1, by omega⟩
    let tOf (u v w z : Bool) : Vec (2 * r) :=
      vxor (vscale u (vbasis u0)) (vxor (vscale v (vbasis u1))
        (vxor (vscale w (vbasis v0)) (vscale z (vbasis v1))))
    have hjk_val : j.val ≠ k.val := fun e => hjk (Fin.ext e)
    have hclean_uv : ∀ (u v w z : Bool) (i : Fin r),
        (tOf u v w z ⟨2 * i.val, by omega⟩ && tOf u v w z ⟨2 * i.val + 1, by omega⟩) =
        if i = j then (u && v) else if i = k then (w && z) else false := by
      intro u v w z i
      by_cases hij : i = j
      · subst hij
        have h01 : u0 ≠ u1 := fun e => by have := congrArg Fin.val e; dsimp only [u0, u1] at this; omega
        have hv00 : v0 ≠ u0 := fun e => hjk_val (by have := congrArg Fin.val e; dsimp only [u0, v0] at this; omega)
        have hv10 : v1 ≠ u0 := fun e => hjk_val (by have := congrArg Fin.val e; dsimp only [u0, v1] at this; omega)
        have hv01 : v0 ≠ u1 := fun e => hjk_val (by have := congrArg Fin.val e; dsimp only [u1, v0] at this; omega)
        have hv11 : v1 ≠ u1 := fun e => hjk_val (by have := congrArg Fin.val e; dsimp only [u1, v1] at this; omega)
        change (tOf u v w z u0 && tOf u v w z u1) = if i = i then (u && v) else _
        simp [tOf, vxor, vscale, vbasis, h01, h01.symm, hv00, hv10, hv01, hv11]
      · by_cases hik : i = k
        · subst hik
          have h01 : v0 ≠ v1 := fun e => by have := congrArg Fin.val e; dsimp only [v0, v1] at this; omega
          have hu00 : u0 ≠ v0 := fun e => hjk_val (by have := congrArg Fin.val e; dsimp only [u0, v0] at this; omega)
          have hu10 : u1 ≠ v0 := fun e => hjk_val (by have := congrArg Fin.val e; dsimp only [u1, v0] at this; omega)
          have hu01 : u0 ≠ v1 := fun e => hjk_val (by have := congrArg Fin.val e; dsimp only [u0, v1] at this; omega)
          have hu11 : u1 ≠ v1 := fun e => hjk_val (by have := congrArg Fin.val e; dsimp only [u1, v1] at this; omega)
          change (tOf u v w z v0 && tOf u v w z v1) = if i = j then _ else if i = i then (w && z) else false
          simp [tOf, vxor, vscale, vbasis, hjk.symm, h01, h01.symm, hu00, hu10, hu01, hu11]
        · simp only [hij, hik, ↓reduceIte]
          have hij_v : i.val ≠ j.val := fun e => hij (Fin.ext e)
          have hik_v : i.val ≠ k.val := fun e => hik (Fin.ext e)
          have hu0 : u0 ≠ ⟨2 * i.val, by omega⟩ := fun e => hij_v (by have := congrArg Fin.val e; dsimp only [u0] at this; omega)
          have hu1 : u1 ≠ ⟨2 * i.val, by omega⟩ := fun e => hij_v (by have := congrArg Fin.val e; dsimp only [u1] at this; omega)
          have hv0 : v0 ≠ ⟨2 * i.val, by omega⟩ := fun e => hik_v (by have := congrArg Fin.val e; dsimp only [v0] at this; omega)
          have hv1 : v1 ≠ ⟨2 * i.val, by omega⟩ := fun e => hik_v (by have := congrArg Fin.val e; dsimp only [v1] at this; omega)
          simp [tOf, vxor, vscale, vbasis, hu0, hu1, hv0, hv1]
    have hΨ_uvwz : ∀ u v w z, pf.Ψ (tOf u v w z) =
        vxor pf.x0 (vxor (vscale u (pf.A (vbasis u0)))
          (vxor (vscale v (pf.A (vbasis u1)))
            (vxor (vscale w (pf.A (vbasis v0)))
              (vxor (vscale z (pf.A (vbasis v1)))
                (vxor (vscale (u && v) (Nc j)) (vscale (w && z) (Nc k))))))) := fun u v w z => by
      rw [hΨ_clean (tOf u v w z)]
      have hxf : vxorFin r (fun i => vscale (tOf u v w z ⟨2 * i.val, by omega⟩ && tOf u v w z ⟨2 * i.val + 1, by omega⟩) (Nc i)) =
          vxor (vscale (u && v) (Nc j)) (vscale (w && z) (Nc k)) := by
        rw [vxorFin_congr fun i => by rw [hclean_uv u v w z i]]
        funext s; simp only [vxor, vxorFin]
        have hsplit : ∀ i : Fin r,
            vscale (if i = j then (u && v) else if i = k then (w && z) else false) (Nc i) s =
            xor (if i = j then vscale (u && v) (Nc j) s else false)
                (if i = k then vscale (w && z) (Nc k) s else false) := fun i => by
          by_cases hij : i = j
          · subst hij; simp [hjk]
          · by_cases hik : i = k
            · subst hik; simp [hij]
            · simp [hij, hik, vscale_false, vzero]
        rw [xorFin_congr hsplit, xorFin_xor,
            xorFin_single j _ (fun i hi => by simp [hi]),
            xorFin_single k _ (fun i hi => by simp [hi])]
        simp
      rw [hxf]
      dsimp only [tOf]
      rw [pf.hA_lin, pf.hA_lin, pf.hA_lin,
          lin_vscale pf.A hA0, lin_vscale pf.A hA0, lin_vscale pf.A hA0, lin_vscale pf.A hA0]
      simp only [vxor_assoc]
    have hdot_uvwz : ∀ (ℓ : Vec (2 * r)) (u v w z : Bool),
        vdot ℓ (tOf u v w z) = xor (xor (u && ℓ u0) (v && ℓ u1)) (xor (w && ℓ v0) (z && ℓ v1)) := fun ℓ u v w z => by
      dsimp only [tOf]; rw [vdot_xor_right, vdot_xor_right, vdot_xor_right]
      have h1 : ∀ c (e : Fin (2 * r)), vdot ℓ (vscale c (vbasis e)) = (c && ℓ e) := fun c e => by
        cases c
        · rw [vscale_false, vdot_zero_right]; rfl
        · rw [vscale_true, vdot_vbasis_right]; simp
      rw [h1, h1, h1, h1, Bool.xor_assoc]
    have hgp_uvwz : ∀ u v w z, pf.gStar (tOf u v w z) p =
        (xor (xor pf.const1 (xor (xor (u && ℓL u0) (v && ℓL u1)) (σL j && (u && v))))
             (xor (xor (w && ℓL v0) (z && ℓL v1)) (σL k && (w && z))) &&
         xor (xor pf.const2 (xor (xor (u && ℓR u0) (v && ℓR u1)) (σR j && (u && v))))
             (xor (xor (w && ℓR v0) (z && ℓR v1)) (σR k && (w && z)))) := fun u v w z => by
      rw [hgStar_p (tOf u v w z)]; dsimp only [Lp, Rp]
      have hxf : ∀ (σ : Fin r → Bool),
          xorFin r (fun i => σ i && (tOf u v w z ⟨2 * i.val, by omega⟩ && tOf u v w z ⟨2 * i.val + 1, by omega⟩)) =
          xor (σ j && (u && v)) (σ k && (w && z)) := fun σ => by
        rw [xorFin_congr fun i => by rw [hclean_uv u v w z i]]
        have hsp : ∀ i : Fin r, (σ i && (if i = j then (u && v) else if i = k then (w && z) else false)) =
            xor (if i = j then (σ j && (u && v)) else false) (if i = k then (σ k && (w && z)) else false) := fun i => by
          by_cases hij : i = j
          · subst hij; simp [hjk]
          · by_cases hik : i = k
            · subst hik; simp [hij]
            · simp [hij, hik]
        rw [xorFin_congr hsp, xorFin_xor,
            xorFin_single j _ (fun i hi => by simp [hi]),
            xorFin_single k _ (fun i hi => by simp [hi])]
        simp
      rw [hdot_uvwz ℓL, hdot_uvwz ℓR, hxf σL, hxf σR]
      congr 1
      · generalize pf.const1 = a; generalize xor (u && ℓL u0) (v && ℓL u1) = b
        generalize xor (w && ℓL v0) (z && ℓL v1) = c; generalize (σL j && (u && v)) = d; generalize (σL k && (w && z)) = e
        cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
      · generalize pf.const2 = a; generalize xor (u && ℓR u0) (v && ℓR u1) = b
        generalize xor (w && ℓR v0) (z && ℓR v1) = c; generalize (σR j && (u && v)) = d; generalize (σR k && (w && z)) = e
        cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
    -- In `h0(Ψ(u,v,w,z))`, EVERY term other than `gStar(tOf u v w z, p)` splits as `f1(u,v) ^^ f2(w,z)` (whose 4th deriv is 0)!
    have h4_split : ∀ (f1 f2 : Bool → Bool → Bool) (g : Bool → Bool → Bool → Bool → Bool),
        let F := fun u v w z => xor (xor (f1 u v) (f2 w z)) (g u v w z)
        let D3 := fun u v w => xor (F u v w false) (F u v w true)
        let D2 := fun u v => xor (D3 u v false) (D3 u v true)
        let g3 := fun u v w => xor (g u v w false) (g u v w true)
        let g2 := fun u v => xor (g3 u v false) (g3 u v true)
        xor (xor (D2 false false) (D2 true false)) (xor (D2 false true) (D2 true true)) =
        xor (xor (g2 false false) (g2 true false)) (xor (g2 false true) (g2 true true)) := by
      intro f1 f2 g F D3 D2 g3 g2
      have hD3 : ∀ u v w, D3 u v w = xor (xor (f2 w false) (f2 w true)) (g3 u v w) := fun u v w => by
        dsimp only [D3, F, g3]
        generalize f1 u v = a; generalize f2 w false = b; generalize f2 w true = c
        generalize g u v w false = d; generalize g u v w true = e
        cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
      have hD2 : ∀ u v, D2 u v = xor (xor (xor (f2 false false) (f2 false true)) (xor (f2 true false) (f2 true true))) (g2 u v) := fun u v => by
        dsimp only [D2, g2]; rw [hD3, hD3]
        generalize xor (f2 false false) (f2 false true) = a; generalize xor (f2 true false) (f2 true true) = b
        generalize g3 u v false = c; generalize g3 u v true = d
        cases a <;> cases b <;> cases c <;> cases d <;> rfl
      rw [hD2, hD2, hD2, hD2]
      generalize xor (xor (f2 false false) (f2 false true)) (xor (f2 true false) (f2 true true)) = K
      generalize g2 false false = a; generalize g2 true false = b; generalize g2 false true = c; generalize g2 true true = d
      cases K <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl
    have h4_prod : ∀ (L1 R1 L2 R2 : Bool → Bool → Bool),
        let g := fun u v w z => (xor (L1 u v) (L2 w z) && xor (R1 u v) (R2 w z))
        let g3 := fun u v w => xor (g u v w false) (g u v w true)
        let g2 := fun u v => xor (g3 u v false) (g3 u v true)
        let dL1 := xor (xor (L1 false false) (L1 true false)) (xor (L1 false true) (L1 true true))
        let dR1 := xor (xor (R1 false false) (R1 true false)) (xor (R1 false true) (R1 true true))
        let dL2 := xor (xor (L2 false false) (L2 false true)) (xor (L2 true false) (L2 true true))
        let dR2 := xor (xor (R2 false false) (R2 false true)) (xor (R2 true false) (R2 true true))
        xor (xor (g2 false false) (g2 true false)) (xor (g2 false true) (g2 true true)) =
        xor (dL1 && dR2) (dR1 && dL2) := by
      intro L1 R1 L2 R2 g g3 g2 dL1 dR1 dL2 dR2
      have hg3 : ∀ u v w, g3 u v w =
          xor (xor (L1 u v && xor (R2 w false) (R2 w true)) (R1 u v && xor (L2 w false) (L2 w true)))
              (xor (L2 w false && R2 w false) (L2 w true && R2 w true)) := fun u v w => by
        dsimp only [g3, g]
        generalize L1 u v = a; generalize R1 u v = b; generalize L2 w false = c
        generalize R2 w false = d; generalize L2 w true = e; generalize R2 w true = f
        cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
      have hg2 : ∀ u v, g2 u v =
          xor (xor (L1 u v && dR2) (R1 u v && dL2))
              (xor (xor (L2 false false && R2 false false) (L2 false true && R2 false true))
                   (xor (L2 true false && R2 true false) (L2 true true && R2 true true))) := fun u v => by
        dsimp only [g2, dL2, dR2]; rw [hg3, hg3]
        generalize L1 u v = a; generalize R1 u v = b
        generalize xor (R2 false false) (R2 false true) = r0; generalize xor (R2 true false) (R2 true true) = r1
        generalize xor (L2 false false) (L2 false true) = l0; generalize xor (L2 true false) (L2 true true) = l1
        generalize xor (L2 false false && R2 false false) (L2 false true && R2 false true) = k0
        generalize xor (L2 true false && R2 true false) (L2 true true && R2 true true) = k1
        cases a <;> cases b <;> cases r0 <;> cases r1 <;> cases l0 <;> cases l1 <;> cases k0 <;> cases k1 <;> rfl
      rw [hg2, hg2, hg2, hg2]
      generalize xor (xor (L2 false false && R2 false false) (L2 false true && R2 false true))
                     (xor (L2 true false && R2 true false) (L2 true true && R2 true true)) = K
      have hkillK : ∀ x0 x1 x2 x3 y0 y1 y2 y3 : Bool,
          xor (xor (xor (xor x0 y0) K) (xor (xor x1 y1) K))
              (xor (xor (xor x2 y2) K) (xor (xor x3 y3) K)) =
          xor (xor (xor x0 x1) (xor x2 x3)) (xor (xor y0 y1) (xor y2 y3)) := by
        intro x0 x1 x2 x3 y0 y1 y2 y3
        have hpair : ∀ a b c d : Bool, xor (xor (xor a b) K) (xor (xor c d) K) = xor (xor a c) (xor b d) := by
          intro a b c d; cases K <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl
        rw [hpair, hpair]
        cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases y0 <;> cases y1 <;> cases y2 <;> cases y3 <;> rfl
      rw [hkillK]
      dsimp only [dL1, dR1]
      congr 1
      · cases L1 false false <;> cases L1 true false <;> cases L1 false true <;> cases L1 true true <;> cases dR2 <;> rfl
      · cases R1 false false <;> cases R1 true false <;> cases R1 false true <;> cases R1 true true <;> cases dL2 <;> rfl
    have hh0_split : ∀ u v w z, h0 (pf.Ψ (tOf u v w z)) =
        xor (xor (xor c0 (xor (vdot a0 (vxor pf.x0 (vxor (vscale u (pf.A (vbasis u0))) (vxor (vscale v (pf.A (vbasis u1))) (vscale (u && v) (Nc j))))))
                               (γ (gate j) && (u && v))))
                 (xor (vdot a0 (vxor (vscale w (pf.A (vbasis v0))) (vxor (vscale z (pf.A (vbasis v1))) (vscale (w && z) (Nc k)))))
                      (γ (gate k) && (w && z))))
            (pf.gStar (tOf u v w z) p) := fun u v w z => by
      rw [hh0_Ψ (tOf u v w z), hγp, Bool.true_and, hΨ_uvwz u v w z]
      have hxf : xorFin r (fun i => γ (gate i) && (tOf u v w z ⟨2 * i.val, by omega⟩ && tOf u v w z ⟨2 * i.val + 1, by omega⟩)) =
          xor (γ (gate j) && (u && v)) (γ (gate k) && (w && z)) := by
        rw [xorFin_congr fun i => by rw [hclean_uv u v w z i]]
        have hsp : ∀ i : Fin r, (γ (gate i) && (if i = j then (u && v) else if i = k then (w && z) else false)) =
            xor (if i = j then (γ (gate j) && (u && v)) else false) (if i = k then (γ (gate k) && (w && z)) else false) := fun i => by
          by_cases hij : i = j
          · subst hij; simp [hjk]
          · by_cases hik : i = k
            · subst hik; simp [hij]
            · simp [hij, hik]
        rw [xorFin_congr hsp, xorFin_xor,
            xorFin_single j _ (fun i hi => by simp [hi]),
            xorFin_single k _ (fun i hi => by simp [hi])]
        simp
      rw [hxf]
      simp only [vdot_xor_right]
      generalize c0 = vc; generalize vdot a0 pf.x0 = vx
      generalize vdot a0 (vscale u (pf.A (vbasis u0))) = a1; generalize vdot a0 (vscale v (pf.A (vbasis u1))) = a2
      generalize vdot a0 (vscale w (pf.A (vbasis v0))) = a3; generalize vdot a0 (vscale z (pf.A (vbasis v1))) = a4
      generalize vdot a0 (vscale (u && v) (Nc j)) = a5; generalize vdot a0 (vscale (w && z) (Nc k)) = a6
      generalize (γ (gate j) && (u && v)) = g1; generalize (γ (gate k) && (w && z)) = g2
      generalize pf.gStar (tOf u v w z) p = gp
      -- Group into 3 chunks so `cases` has only 6 vars!
      have hre2 : ∀ y1 y2 y3 y4 y5 y6 : Bool,
          xor y1 (xor y2 (xor y3 (xor y4 (xor y5 y6)))) = xor (xor y1 (xor y2 y5)) (xor y3 (xor y4 y6)) := by
        intro y1 y2 y3 y4 y5 y6; cases y1 <;> cases y2 <;> cases y3 <;> cases y4 <;> cases y5 <;> cases y6 <;> rfl
      rw [hre2 a1 a2 a3 a4 a5 a6]
      generalize xor a1 (xor a2 a5) = U; generalize xor a3 (xor a4 a6) = V
      cases vc <;> cases vx <;> cases U <;> cases V <;> cases g1 <;> cases g2 <;> cases gp <;> rfl
    have h4q := quad_4deriv hq0 pf.x0 (pf.A (vbasis u0)) (pf.A (vbasis u1))
      (pf.A (vbasis v0)) (pf.A (vbasis v1)) (Nc j) (Nc k)
    rw [← h4q]
    have hF_eq : ∀ u v w z,
        h0 (vxor pf.x0 (vxor (vscale u (pf.A (vbasis u0))) (vxor (vscale v (pf.A (vbasis u1)))
          (vxor (vscale w (pf.A (vbasis v0))) (vxor (vscale z (pf.A (vbasis v1)))
            (vxor (vscale (u && v) (Nc j)) (vscale (w && z) (Nc k)))))))) =
        h0 (pf.Ψ (tOf u v w z)) := fun u v w z => by rw [hΨ_uvwz u v w z]
    dsimp only
    simp only [hF_eq, hh0_split]
    let f1 : Bool → Bool → Bool := fun u v =>
      xor c0 (xor (vdot a0 (vxor pf.x0 (vxor (vscale u (pf.A (vbasis u0))) (vxor (vscale v (pf.A (vbasis u1))) (vscale (u && v) (Nc j))))))
                  (γ (gate j) && (u && v)))
    let f2 : Bool → Bool → Bool := fun w z =>
      xor (vdot a0 (vxor (vscale w (pf.A (vbasis v0))) (vxor (vscale z (pf.A (vbasis v1))) (vscale (w && z) (Nc k)))))
          (γ (gate k) && (w && z))
    let g4 : Bool → Bool → Bool → Bool → Bool := fun u v w z => pf.gStar (tOf u v w z) p
    have hsp := h4_split f1 f2 g4
    dsimp only at hsp
    change (let F := fun u v w z => xor (xor (f1 u v) (f2 w z)) (g4 u v w z)
            let D3 := fun u v w => xor (F u v w false) (F u v w true)
            let D2 := fun u v => xor (D3 u v false) (D3 u v true)
            xor (xor (D2 false false) (D2 true false)) (xor (D2 false true) (D2 true true))) = _
    dsimp only
    rw [hsp]
    let L1 : Bool → Bool → Bool := fun u v => xor pf.const1 (xor (xor (u && ℓL u0) (v && ℓL u1)) (σL j && (u && v)))
    let R1 : Bool → Bool → Bool := fun u v => xor pf.const2 (xor (xor (u && ℓR u0) (v && ℓR u1)) (σR j && (u && v)))
    let L2 : Bool → Bool → Bool := fun w z => xor (xor (w && ℓL v0) (z && ℓL v1)) (σL k && (w && z))
    let R2 : Bool → Bool → Bool := fun w z => xor (xor (w && ℓR v0) (z && ℓR v1)) (σR k && (w && z))
    have hpr := h4_prod L1 R1 L2 R2
    dsimp only at hpr
    have hg4_eq : ∀ u v w z, g4 u v w z = (xor (L1 u v) (L2 w z) && xor (R1 u v) (R2 w z)) := hgp_uvwz
    simp only [hg4_eq]
    rw [hpr]
    have hd_calc : ∀ (c a b σ : Bool),
        xor (xor (xor c (xor (xor (false && a) (false && b)) (σ && (false && false))))
                 (xor c (xor (xor (true && a) (false && b)) (σ && (true && false)))))
            (xor (xor c (xor (xor (false && a) (true && b)) (σ && (false && true))))
                 (xor c (xor (xor (true && a) (true && b)) (σ && (true && true))))) = σ := by
      intro c a b σ; cases c <;> cases a <;> cases b <;> cases σ <;> rfl
    have hd_calc0 : ∀ (a b σ : Bool),
        xor (xor (xor (xor (false && a) (false && b)) (σ && (false && false)))
                 (xor (xor (false && a) (true && b)) (σ && (false && true))))
            (xor (xor (xor (true && a) (false && b)) (σ && (true && false)))
                 (xor (xor (true && a) (true && b)) (σ && (true && true)))) = σ := by
      intro a b σ; cases a <;> cases b <;> cases σ <;> rfl
    dsimp only [L1, R1, L2, R2]
    rw [hd_calc, hd_calc, hd_calc0, hd_calc0]
  exact ⟨hdeg2, hdeg3, hdeg4⟩

/-- Helper for Case 1 (`p = q`): Feedback Rank-2 Collapse (`dim span{Nc j} ≤ 2`). -/
private theorem surplus1_case_eq_rank2 {r : Nat}
    {gs : Fin (r + 1) → Signal (Vec (2 * r))}
    {α β : Fin (r + 1) → Fin (r + 1) → Bool}
    {h0 : Vec (2 * r) → Bool} (hq0 : IsQuadratic h0) (hnd0 : Nondegenerate h0)
    {c0 : Bool} {a0 : Vec (2 * r)} {γ : Fin (r + 1) → Bool}
    (hh0_eq : h0 = fun x => xor c0 (xor (vdot a0 x) (xorFin (r + 1) (fun i => γ i && gs i x))))
    (pf : SurplusOnePortForm r gs α β)
    (hpq : pf.d1.val / 2 = pf.d2.val / 2)
    (hNp_zero : pf.N ⟨pf.d1.val / 2, by omega⟩ = vzero)
    (hγp : γ ⟨pf.d1.val / 2, by omega⟩ = true) :
    let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
    (∀ a b : Fin (2 * r), a.val / 2 ≠ b.val / 2 →
      polar h0 (pf.A (vbasis a)) (pf.A (vbasis b)) = xor (pf.dep1 a && pf.dep2 b) (pf.dep2 a && pf.dep1 b)) ∧
    ∃ (u1 u2 : Vec (2 * r)) (c1 c2 : Fin r → Bool),
      ∀ j : Fin r, pf.N (removeIdx p j) = vxor (vscale (c1 j) u1) (vscale (c2 j) u2) := by
  let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
  obtain ⟨hB_closed, _⟩ := surplus1_case_eq_basis pf hpq
  change ∀ u : Fin (2 * r), (pf.basisRow u).val = if u.val < 2 * p.val then u.val else u.val + 2 at hB_closed
  obtain ⟨hdeg2, hdeg3, hdeg4⟩ := surplus1_case_eq_derivs hq0 hh0_eq pf hpq hNp_zero hγp
  let gate : Fin r → Fin (r + 1) := removeIdx p
  let ℓL : Vec (2 * r) := pf.dep1
  let ℓR : Vec (2 * r) := pf.dep2
  let σL : Fin r → Bool := fun j => pf.fbD1 (gate j)
  let σR : Fin r → Bool := fun j => pf.fbD2 (gate j)
  let fbc : Fin r → Vec (2 * r) := fun j => pf.fb (gate j)
  let Nc : Fin r → Vec (2 * r) := fun j => pf.N (gate j)
  have hfbc_tri : ∀ (j : Fin r) (u : Fin (2 * r)), u.val / 2 ≤ j.val → fbc j u = false := by
    intro j u hu
    refine pf.hfb_tri (gate j) u ?_
    rw [hB_closed u]; dsimp only [gate, removeIdx]
    by_cases hj : j.val < p.val <;> by_cases hup : u.val < 2 * p.val <;>
      simp only [hj, hup, ↓reduceDIte, ↓reduceIte] <;> omega
  have hA0 : pf.A vzero = vzero := by
    have h := pf.hA_lin vzero vzero; rw [vxor_self] at h
    funext i; have hi := congrFun h i; simp only [vxor] at hi
    cases hm : pf.A vzero i
    · rfl
    · simp [hm] at hi
  have hpol_A_zero : ∀ u : Vec (2 * r), (∀ m : Fin (2 * r), polar h0 u (pf.A (vbasis m)) = false) → u = vzero := by
    intro u hu
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨w, hw⟩ := hnd0 u hne
    have hMw : w = pf.A (pf.M w) := (pf.hAM w).symm
    rw [hMw, vec_eq_vxorFin_vbasis (pf.M w), lin_vxorFin pf.A pf.hA_lin hA0, polar_vxorFin_left hq0] at hw
    have h0' : xorFin (2 * r) (fun m => polar h0 (pf.A (vscale (pf.M w m) (vbasis m))) u) = false := by
      rw [xorFin_congr (g := fun _ => false) fun m => by
        rw [lin_vscale pf.A hA0, polar_vscale_left, polar_symm, hu m, Bool.and_false]]
      exact xorFin_zero (2 * r)
    rw [h0'] at hw; cases hw
  -- **STEP 4: Feedback Rank-2 Collapse (`∃ u1 u2, ∀ j, Nc j ∈ span{u1, u2}`)!**
  -- Construct `vL, vR` via `lin_inv_of_ker_trivial` on `T v m := polar h0 v (A e_m)`!
  let T : Vec (2 * r) → Vec (2 * r) := fun v m => polar h0 v (pf.A (vbasis m))
  have hT_lin : ∀ u v, T (vxor u v) = vxor (T u) (T v) := fun u v =>
    funext fun m => hq0.polar_linear_left u v (pf.A (vbasis m))
  have hT_ker : ∀ u, T u = vzero → u = vzero := fun u hu =>
    hpol_A_zero u fun m => congrFun hu m
  obtain ⟨Tinv, hTTinv, _, _, _⟩ := lin_inv_of_ker_trivial T hT_lin hT_ker
  let vL : Vec (2 * r) := Tinv ℓL
  let vR : Vec (2 * r) := Tinv ℓR
  have hvL_pol : ∀ m : Fin (2 * r), polar h0 vL (pf.A (vbasis m)) = ℓL m := fun m => congrFun (hTTinv ℓL) m
  have hvR_pol : ∀ m : Fin (2 * r), polar h0 vR (pf.A (vbasis m)) = ℓR m := fun m => congrFun (hTTinv ℓR) m
  let W : Fin r → Vec (2 * r) := fun j => vxor (Nc j) (vxor (vscale (σL j) vR) (vscale (σR j) vL))
  let μ : Fin r → Bool := fun j => xor (σL j) (vdot ℓL (fbc j))
  let ν : Fin r → Bool := fun j => xor (σR j) (vdot ℓR (fbc j))
  -- Key property 1: `m/2 ≠ j → polar h0 (W j) (A e_m) = false`!
  have hW_off : ∀ (j : Fin r) (m : Fin (2 * r)), m.val / 2 ≠ j.val →
      polar h0 (W j) (pf.A (vbasis m)) = false := by
    intro j m hne
    dsimp only [W]
    rw [hq0.polar_linear_left, hq0.polar_linear_left, polar_vscale_left, polar_vscale_left,
        hdeg3 j m hne, hvR_pol m, hvL_pol m]
    cases (σL j && ℓR m) <;> cases (σR j && ℓL m) <;> rfl
  -- Key property 2: `m/2 ≤ j → polar h0 (W j) (A e_m) = xor (μ j && ℓR m) (ν j && ℓL m)`!
  have hW_le : ∀ (j : Fin r) (m : Fin (2 * r)), m.val / 2 ≤ j.val →
      polar h0 (W j) (pf.A (vbasis m)) = xor (μ j && ℓR m) (ν j && ℓL m) := by
    intro j m hle
    have hNc_m : polar h0 (Nc j) (pf.A (vbasis m)) = xor (vdot ℓL (fbc j) && ℓR m) (vdot ℓR (fbc j) && ℓL m) := by
      have hNc_eq : Nc j = vxorFin (2 * r) (fun s => pf.A (vscale (fbc j s) (vbasis s))) := by
        calc Nc j = pf.A (fbc j) := pf.hN_def (gate j)
          _ = pf.A (vxorFin (2 * r) (fun s => vscale (fbc j s) (vbasis s))) := by rw [← vec_eq_vxorFin_vbasis (fbc j)]
          _ = vxorFin (2 * r) (fun s => pf.A (vscale (fbc j s) (vbasis s))) := lin_vxorFin pf.A pf.hA_lin hA0 _
      rw [hNc_eq, polar_vxorFin_left hq0]
      have hterm : ∀ s : Fin (2 * r), polar h0 (pf.A (vscale (fbc j s) (vbasis s))) (pf.A (vbasis m)) =
          xor ((ℓL s && fbc j s) && ℓR m) ((ℓR s && fbc j s) && ℓL m) := fun s => by
        rw [lin_vscale pf.A hA0, polar_vscale_left]
        cases hs : fbc j s
        · simp
        · have hgt : j.val < s.val / 2 := by
            refine Classical.byContradiction fun hle' => ?_
            have := hfbc_tri j s (by omega); rw [this] at hs; cases hs
          rw [Bool.true_and, hdeg2 s m (by omega)]
          simp only [Bool.and_true]; rfl
      rw [xorFin_congr hterm, xorFin_xor]
      congr 1
      · dsimp only [vdot]; rw [Bool.and_comm, ← xorFin_and_left]; exact xorFin_congr fun s => by
          cases ℓL s <;> cases fbc j s <;> cases ℓR m <;> rfl
      · dsimp only [vdot]; rw [Bool.and_comm, ← xorFin_and_left]; exact xorFin_congr fun s => by
          cases ℓR s <;> cases fbc j s <;> cases ℓL m <;> rfl
    dsimp only [W, μ, ν]
    rw [hq0.polar_linear_left, hq0.polar_linear_left, polar_vscale_left, polar_vscale_left,
        hNc_m, hvR_pol m, hvL_pol m]
    generalize vdot ℓL (fbc j) = a; generalize vdot ℓR (fbc j) = b
    generalize σL j = c; generalize σR j = d; generalize ℓL m = lm; generalize ℓR m = rm
    cases a <;> cases b <;> cases c <;> cases d <;> cases lm <;> cases rm <;> rfl
  -- Key property 3: `W j = vzero` whenever `(μ j && ℓR m) ^^ (ν j && ℓL m) = false` for `m/2 = j`!
  have hW_eq_zero : ∀ j : Fin r,
      (∀ m : Fin (2 * r), m.val / 2 = j.val → xor (μ j && ℓR m) (ν j && ℓL m) = false) →
      W j = vzero := by
    intro j hm
    refine hpol_A_zero (W j) fun m => ?_
    by_cases hjm : m.val / 2 = j.val
    · rw [hW_le j m (by omega)]; exact hm m hjm
    · exact hW_off j m hjm
  -- Key property 4: `W j = vzero → ∀ k, xor (σL j && ν k) (σR j && μ k) = false`!
  -- First prove for ALL `j ≤ k` (even without `W j = 0`!), and for `j > k` when `W j = 0`!
  have hσμν_le : ∀ j k : Fin r, j.val ≤ k.val → xor (σL j && ν k) (σR j && μ k) = false := by
    intro j k hjk
    have hpol_expand : polar h0 (Nc j) (Nc k) = xor (σL j && vdot ℓR (fbc k)) (σR j && vdot ℓL (fbc k)) := by
      have hNk_eq : Nc k = vxorFin (2 * r) (fun s => pf.A (vscale (fbc k s) (vbasis s))) := by
        calc Nc k = pf.A (fbc k) := pf.hN_def (gate k)
          _ = pf.A (vxorFin (2 * r) (fun s => vscale (fbc k s) (vbasis s))) := by rw [← vec_eq_vxorFin_vbasis (fbc k)]
          _ = vxorFin (2 * r) (fun s => pf.A (vscale (fbc k s) (vbasis s))) := lin_vxorFin pf.A pf.hA_lin hA0 _
      rw [hNk_eq, polar_symm, polar_vxorFin_left hq0]
      have hterm : ∀ s : Fin (2 * r), polar h0 (pf.A (vscale (fbc k s) (vbasis s))) (Nc j) =
          xor (σL j && (ℓR s && fbc k s)) (σR j && (ℓL s && fbc k s)) := fun s => by
        rw [lin_vscale pf.A hA0, polar_vscale_left, polar_symm]
        cases hs : fbc k s
        · simp
        · have hgt : k.val < s.val / 2 := by
            refine Classical.byContradiction fun hle' => ?_
            have := hfbc_tri k s (by omega); rw [this] at hs; cases hs
          rw [Bool.true_and, hdeg3 j s (by omega)]
          simp only [Bool.and_true]; rfl
      rw [xorFin_congr hterm, xorFin_xor, xorFin_and_left, xorFin_and_left]
      rfl
    have hpol_d4 : polar h0 (Nc j) (Nc k) = xor (σL j && σR k) (σR j && σL k) := by
      by_cases heq : j = k
      · subst heq; rw [polar_diag]; cases σL j <;> cases σR j <;> rfl
      · exact hdeg4 j k heq
    rw [hpol_d4] at hpol_expand
    dsimp only [μ, ν]
    generalize σL j = a at hpol_expand ⊢; generalize σR j = b at hpol_expand ⊢
    generalize σL k = c at hpol_expand ⊢; generalize σR k = d at hpol_expand ⊢
    generalize vdot ℓL (fbc k) = e at hpol_expand ⊢; generalize vdot ℓR (fbc k) = f at hpol_expand ⊢
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp at hpol_expand ⊢
  have hσμν_of_W0 : ∀ j k : Fin r, W j = vzero → xor (σL j && ν k) (σR j && μ k) = false := by
    intro j k hWj
    by_cases hjk : j.val ≤ k.val
    · exact hσμν_le j k hjk
    · have hne : k ≠ j := fun e => by subst e; omega
      have hNc_j : Nc j = vxor (vscale (σL j) vR) (vscale (σR j) vL) := by
        exact (vxor_eq_zero_iff _ _).mp hWj
      have hpol_k : polar h0 (Nc k) (Nc j) = xor (σL j && vdot ℓR (fbc k)) (σR j && vdot ℓL (fbc k)) := by
        rw [hNc_j, polar_linear_right hq0, polar_symm h0 (Nc k) (vscale (σL j) vR), polar_vscale_left,
            polar_symm h0 (Nc k) (vscale (σR j) vL), polar_vscale_left]
        have hpol_v : ∀ (v ℓ : Vec (2 * r)), (∀ m, polar h0 v (pf.A (vbasis m)) = ℓ m) →
            polar h0 v (Nc k) = vdot ℓ (fbc k) := fun v ℓ hv => by
          have hNk : Nc k = vxorFin (2 * r) (fun s => pf.A (vscale (fbc k s) (vbasis s))) := by
            calc Nc k = pf.A (fbc k) := pf.hN_def (gate k)
              _ = pf.A (vxorFin (2 * r) (fun s => vscale (fbc k s) (vbasis s))) := by rw [← vec_eq_vxorFin_vbasis (fbc k)]
              _ = vxorFin (2 * r) (fun s => pf.A (vscale (fbc k s) (vbasis s))) := lin_vxorFin pf.A pf.hA_lin hA0 _
          rw [hNk, polar_symm, polar_vxorFin_left hq0]
          dsimp only [vdot]
          exact xorFin_congr fun s => by
            rw [lin_vscale pf.A hA0, polar_vscale_left, polar_symm, hv s, Bool.and_comm]
        rw [hpol_v vR ℓR hvR_pol, hpol_v vL ℓL hvL_pol]
      have h4 := hdeg4 k j hne
      rw [h4] at hpol_k
      change xor (σL k && σR j) (σR k && σL j) = _ at hpol_k
      dsimp only [μ, ν]
      generalize σL j = a at hpol_k ⊢; generalize σR j = b at hpol_k ⊢
      generalize σL k = c at hpol_k ⊢; generalize σR k = d at hpol_k ⊢
      generalize vdot ℓL (fbc k) = e at hpol_k ⊢; generalize vdot ℓR (fbc k) = f at hpol_k ⊢
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp at hpol_k ⊢
  -- Helper: find the maximum `k : Fin r` satisfying a predicate `P : Fin r → Bool` if one exists!
  have exists_max_fin : ∀ (P : Fin r → Bool), (∃ j : Fin r, P j = true) →
      ∃ k : Fin r, P k = true ∧ ∀ j : Fin r, k.val < j.val → P j = false := by
    intro P hex
    have hgen : ∀ (n : Nat), n ≤ r → (∃ j : Fin r, j.val < n ∧ P j = true) →
        ∃ k : Fin r, k.val < n ∧ P k = true ∧ ∀ j : Fin r, k.val < j.val → j.val < n → P j = false := by
      intro n; induction n with
      | zero => intro _ ⟨_, hj, _⟩; omega
      | succ n ih =>
        intro hn ⟨j0, hj0, hPj0⟩
        cases hPn : P ⟨n, by omega⟩
        · have hj0_lt : j0.val < n := by
            by_cases he : j0.val = n
            · have : j0 = ⟨n, by omega⟩ := Fin.ext he; rw [this, hPn] at hPj0; cases hPj0
            · omega
          obtain ⟨k, hkn, hPk, hmax⟩ := ih (by omega) ⟨j0, hj0_lt, hPj0⟩
          refine ⟨k, by omega, hPk, fun j hkj hjn => ?_⟩
          by_cases hje : j.val = n
          · have : j = ⟨n, by omega⟩ := Fin.ext hje; rw [this]; exact hPn
          · exact hmax j hkj (by omega)
        · exact ⟨⟨n, by omega⟩, by dsimp only; omega, hPn, fun j hkj hjn => by dsimp only at hkj; omega⟩
    obtain ⟨j0, hPj0⟩ := hex
    obtain ⟨k, _, hPk, hmax⟩ := hgen r (Nat.le_refl r) ⟨j0, j0.isLt, hPj0⟩
    exact ⟨k, hPk, fun j hkj => hmax j hkj j.isLt⟩
  -- **Rank-2 Span Theorem for `Nc`!**
  have hrank2 : ∃ (u1 u2 : Vec (2 * r)) (c1 c2 : Fin r → Bool),
      ∀ j : Fin r, Nc j = vxor (vscale (c1 j) u1) (vscale (c2 j) u2) := by
    by_cases hA : ∀ j : Fin r, μ j = false ∧ ν j = false
    · -- Subcase A: all `(μ j, ν j) = (0, 0)` -> all `W j = 0` -> spanned by `vR, vL`!
      refine ⟨vR, vL, σL, σR, fun j => ?_⟩
      have hWj : W j = vzero := hW_eq_zero j fun m _ => by simp [(hA j).1, (hA j).2]
      exact (vxor_eq_zero_iff _ _).mp hWj
    · -- There exists some `j` with `(μ j, ν j) ≠ (0, 0)`! Pick the LAST such `k2`!
      have hex2 : ∃ j : Fin r, (μ j || ν j) = true := by
        refine Classical.byContradiction fun hno => hA fun j => ?_
        cases h1 : μ j <;> cases h2 : ν j
        · exact ⟨rfl, rfl⟩
        · exact False.elim (hno ⟨j, by simp [h1, h2]⟩)
        · exact False.elim (hno ⟨j, by simp [h1, h2]⟩)
        · exact False.elim (hno ⟨j, by simp [h1, h2]⟩)
      obtain ⟨k2, hk2_nz, hk2_max⟩ := exists_max_fin (fun j => μ j || ν j) hex2
      by_cases hB : ∀ j : Fin r, (μ j && ν k2) = (ν j && μ k2)
      · -- Subcase B: all `(μ j, ν j)` are multiples of `(μ k2, ν k2)`!
        -- Every `j ≠ k2` has `W j = vzero`!
        have hWj0 : ∀ j : Fin r, j ≠ k2 → W j = vzero := by
          intro j hne
          by_cases hgt : k2.val < j.val
          · have h0 := hk2_max j hgt
            have hμ0 : μ j = false := by cases h : μ j <;> simp [h] at h0 ⊢
            have hν0 : ν j = false := by cases h : ν j <;> simp [h] at h0 ⊢
            exact hW_eq_zero j fun m _ => by simp [hμ0, hν0]
          · have hlt : j.val < k2.val := by have : j.val ≠ k2.val := fun e => hne (Fin.ext e); omega
            refine hW_eq_zero j fun m hm => ?_
            -- For `m/2 = j < k2`, `polar h0 (W k2) (A e_m) = 0` gives `(μ k2 && ℓR m) ^^ (ν k2 && ℓL m) = 0`!
            have hk2m := hW_off k2 m (by omega)
            rw [hW_le k2 m (by omega)] at hk2m
            have hcol := hB j
            generalize μ j = a at hcol ⊢; generalize ν j = b at hcol ⊢
            generalize μ k2 = c at hk2_nz hk2m hcol; generalize ν k2 = d at hk2_nz hk2m hcol
            generalize ℓR m = rm at hk2m ⊢; generalize ℓL m = lm at hk2m ⊢
            cases a <;> cases b <;> cases c <;> cases d <;> cases rm <;> cases lm <;> simp at hk2_nz hk2m hcol ⊢
        let u1 : Vec (2 * r) := vxor (vscale (μ k2) vR) (vscale (ν k2) vL)
        let u2 : Vec (2 * r) := Nc k2
        let c1 : Fin r → Bool := fun j => if j = k2 then false else (if μ k2 then σL j else σR j)
        let c2 : Fin r → Bool := fun j => decide (j = k2)
        refine ⟨u1, u2, c1, c2, fun j => ?_⟩
        by_cases hjk : j = k2
        · subst hjk; simp [c1, c2, u2, vscale_false, vscale_true, vxor_zero_left]
        · have hW0 := hWj0 j hjk
          have hNc : Nc j = vxor (vscale (σL j) vR) (vscale (σR j) vL) := (vxor_eq_zero_iff _ _).mp hW0
          have hrel := hσμν_of_W0 j k2 hW0
          rw [hNc]
          simp only [c1, c2, hjk, ↓reduceIte, decide_eq_false hjk, vscale_false, vxor_zero_right, u1]
          funext s; simp only [vxor, vscale]
          generalize μ k2 = c at hk2_nz hrel ⊢; generalize ν k2 = d at hk2_nz hrel ⊢
          generalize σL j = sl at hrel ⊢; generalize σR j = sr at hrel ⊢
          cases c <;> cases d <;> cases sl <;> cases sr <;> cases vR s <;> cases vL s <;> simp at hk2_nz hrel ⊢
      · -- Subcase C: there exists `j` independent from `k2`! Pick the LAST such `k1`!
        have hex1 : ∃ j : Fin r, xor (μ j && ν k2) (ν j && μ k2) = true := by
          refine Classical.byContradiction fun hno => hB fun j => ?_
          cases h1 : (μ j && ν k2) <;> cases h2 : (ν j && μ k2)
          · rfl
          · exact False.elim (hno ⟨j, by simp [h1, h2]⟩)
          · exact False.elim (hno ⟨j, by simp [h1, h2]⟩)
          · rfl
        obtain ⟨k1, hk1_ind, hk1_max⟩ := exists_max_fin (fun j => xor (μ j && ν k2) (ν j && μ k2)) hex1
        have hk1_lt : k1.val < k2.val := by
          refine Classical.byContradiction fun hge => ?_
          by_cases he : k1 = k2
          · rcases he with rfl; cases h1 : μ k1 <;> cases h2 : ν k1 <;> simp [h1, h2] at hk1_ind
          · have hgt : k2.val < k1.val := by have : k1.val ≠ k2.val := fun e => he (Fin.ext e); omega
            have h0 := hk2_max k1 hgt
            cases h1 : μ k1 <;> cases h2 : ν k1 <;> simp [h1, h2] at h0 hk1_ind
        -- Every `j ∉ {k1, k2}` has `W j = vzero`, and hence `Nc j = vzero`!
        have hNc0 : ∀ j : Fin r, j ≠ k1 → j ≠ k2 → Nc j = vzero := by
          intro j hj1 hj2
          have hW0 : W j = vzero := by
            by_cases hgt2 : k2.val < j.val
            · have h0 := hk2_max j hgt2
              have hμ0 : μ j = false := by cases h : μ j <;> simp [h] at h0 ⊢
              have hν0 : ν j = false := by cases h : ν j <;> simp [h] at h0 ⊢
              exact hW_eq_zero j fun m _ => by simp [hμ0, hν0]
            · by_cases hgt1 : k1.val < j.val
              · have hlt2 : j.val < k2.val := by have : j.val ≠ k2.val := fun e => hj2 (Fin.ext e); omega
                have hcol := hk1_max j hgt1
                refine hW_eq_zero j fun m hm => ?_
                have hk2m := hW_off k2 m (by omega)
                rw [hW_le k2 m (by omega)] at hk2m
                generalize μ j = a at hcol ⊢; generalize ν j = b at hcol ⊢
                generalize μ k2 = c at hk2_nz hk2m hcol; generalize ν k2 = d at hk2_nz hk2m hcol
                generalize ℓR m = rm at hk2m ⊢; generalize ℓL m = lm at hk2m ⊢
                cases a <;> cases b <;> cases c <;> cases d <;> cases rm <;> cases lm <;> simp at hk2_nz hk2m hcol ⊢
              · have hlt1 : j.val < k1.val := by have : j.val ≠ k1.val := fun e => hj1 (Fin.ext e); omega
                refine hW_eq_zero j fun m hm => ?_
                have hk1m := hW_off k1 m (by omega)
                rw [hW_le k1 m (by omega)] at hk1m
                have hk2m := hW_off k2 m (by omega)
                rw [hW_le k2 m (by omega)] at hk2m
                generalize μ k1 = a at hk1_ind hk1m; generalize ν k1 = b at hk1_ind hk1m
                generalize μ k2 = c at hk1_ind hk2m; generalize ν k2 = d at hk1_ind hk2m
                generalize ℓR m = rm at hk1m hk2m ⊢; generalize ℓL m = lm at hk1m hk2m ⊢
                cases a <;> cases b <;> cases c <;> cases d <;> cases rm <;> cases lm <;> simp at hk1_ind hk1m hk2m ⊢
          have hrel1 := hσμν_of_W0 j k1 hW0
          have hrel2 := hσμν_of_W0 j k2 hW0
          have hσ0 : σL j = false ∧ σR j = false := by
            generalize μ k1 = a at hk1_ind hrel1; generalize ν k1 = b at hk1_ind hrel1
            generalize μ k2 = c at hk1_ind hrel2; generalize ν k2 = d at hk1_ind hrel2
            generalize σL j = sl at hrel1 hrel2 ⊢; generalize σR j = sr at hrel1 hrel2 ⊢
            cases a <;> cases b <;> cases c <;> cases d <;> cases sl <;> cases sr <;> simp at hk1_ind hrel1 hrel2 ⊢
          have hNc := (vxor_eq_zero_iff _ _).mp hW0
          rw [hNc, hσ0.1, hσ0.2, vscale_false, vscale_false, vxor_zero_left]
        refine ⟨Nc k1, Nc k2, fun j => decide (j = k1), fun j => decide (j = k2), fun j => ?_⟩
        by_cases hj1 : j = k1
        · have hne : j ≠ k2 := fun e => by rw [← hj1, e] at hk1_lt; omega
          subst hj1
          simp [hne, vscale_true, vscale_false, vxor_zero_right]
        · by_cases hj2 : j = k2
          · subst hj2; simp [hj1, vscale_true, vscale_false, vxor_zero_left]
          · rw [hNc0 j hj1 hj2]; simp [hj1, hj2, vscale_false, vxor_zero_left]
  exact ⟨hdeg2, hrank2⟩

/-- **Case 1 (`p = q`) of Surplus-1 Rigidity:**
    Impossible for all `r ≥ 9`! -/
theorem surplus1_case_eq {r : Nat} (hr : 9 ≤ r)
    (gs : Fin (r + 1) → Signal (Vec (2 * r)))
    (cL cR : Fin (r + 1) → Bool) (aL aR : Fin (r + 1) → Vec (2 * r))
    (α β : Fin (r + 1) → Fin (r + 1) → Bool)
    (htri : ∀ i j : Fin (r + 1), i.val ≤ j.val → α i j = false ∧ β i j = false)
    (hgi : ∀ i : Fin (r + 1),
      gs i = mul
        (fun x => xor (cL i) (xor (vdot (aL i) x) (xorFin (r + 1) (fun j => α i j && gs j x))))
        (fun x => xor (cR i) (xor (vdot (aR i) x) (xorFin (r + 1) (fun j => β i j && gs j x)))))
    {h0 h1 : Vec (2 * r) → Bool}
    (hq0 : IsQuadratic h0) (hq1 : IsQuadratic h1)
    (hnd0 : Nondegenerate h0) (hnd1 : Nondegenerate h1) (hnd01 : Nondegenerate (plus h0 h1))
    (hh0_aff : Aff (addWires (vecInputs (2 * r)) gs) h0)
    {Lu Rv : Signal (Vec (2 * r))}
    (hLu : Aff (addWires (vecInputs (2 * r)) gs) Lu)
    (hRv : Aff (addWires (vecInputs (2 * r)) gs) Rv)
    (hh1_1 : Aff (addWire (addWires (vecInputs (2 * r)) gs) (mul Lu Rv)) h1)
    (pf : SurplusOnePortForm r gs α β)
    (hpq : pf.d1.val / 2 = pf.d2.val / 2) :
    False := by
  let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
  let gate : Fin r → Fin (r + 1) := removeIdx p
  let ℓL : Vec (2 * r) := pf.dep1
  let ℓR : Vec (2 * r) := pf.dep2
  let Nc : Fin r → Vec (2 * r) := fun j => pf.N (gate j)
  obtain ⟨c0, a0, γ, hh0_eq⟩ := aff_addWires_decomp hh0_aff
  obtain ⟨_, hgStar_clean⟩ := surplus1_case_eq_basis pf hpq
  obtain ⟨hNp_zero, hγp⟩ := surplus1_case_eq_Np_zero (by omega) gs cL cR aL aR α β htri hgi
    hq0 hq1 hnd0 hnd1 hnd01 hh0_eq hLu hRv hh1_1 pf hpq
  obtain ⟨hdeg2, hrank2⟩ := surplus1_case_eq_rank2 hq0 hnd0 hh0_eq pf hpq hNp_zero hγp
  have hΨ_clean : ∀ t, pf.Ψ t =
      vxor pf.x0 (vxor (pf.A t) (vxorFin r (fun j => vscale (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩) (Nc j)))) := by
    intro t; rw [pf.hΨ_def t]
    congr 2; funext i; simp only [vxorFin]
    rw [xorFin_split_idx p (fun j => vscale (pf.gStar t j) (pf.N j) i), hNp_zero]
    simp only [vscale, vzero, Bool.and_false, Bool.false_xor]
    exact xorFin_congr fun j => by rw [hgStar_clean j t]
  have hA0 : pf.A vzero = vzero := by
    have h := pf.hA_lin vzero vzero; rw [vxor_self] at h
    funext i; have hi := congrFun h i; simp only [vxor] at hi
    cases hm : pf.A vzero i
    · rfl
    · simp [hm] at hi
  have hpol_A_zero : ∀ u : Vec (2 * r), (∀ m : Fin (2 * r), polar h0 u (pf.A (vbasis m)) = false) → u = vzero := by
    intro u hu
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨w, hw⟩ := hnd0 u hne
    have hMw : w = pf.A (pf.M w) := (pf.hAM w).symm
    rw [hMw, vec_eq_vxorFin_vbasis (pf.M w), lin_vxorFin pf.A pf.hA_lin hA0, polar_vxorFin_left hq0] at hw
    have h0' : xorFin (2 * r) (fun m => polar h0 (pf.A (vscale (pf.M w m) (vbasis m))) u) = false := by
      rw [xorFin_congr (g := fun _ => false) fun m => by
        rw [lin_vscale pf.A hA0, polar_vscale_left, polar_symm, hu m, Bool.and_false]]
      exact xorFin_zero (2 * r)
    rw [h0'] at hw; cases hw
  -- **STEP 5: Peel the 2-Dimensional Shift, Bound `|ker(R)|`, and Contradict `9 ≤ r`!**
  obtain ⟨u1, u2, c1, c2, hNc_span⟩ := hrank2
  obtain ⟨a_raw, ha_raw, hcorr_lb⟩ := one_gate_tail_corr (by omega) hLu hRv hh1_1
  -- Flip `(h1, a_raw)` to `(plus h0 h1, plus h0 a_raw)` if `a_raw` uses `gs p`!
  obtain ⟨ca_r, aa_r, Sa_r, ha_r_eq⟩ := aff_addWires_decomp ha_raw
  have hfinal_contra : ∀ (h1' : Vec (2 * r) → Bool),
      IsQuadratic h1' → Nondegenerate h1' → Nondegenerate (plus h0 h1') →
      ∀ (ca : Bool) (aa : Vec (2 * r)) (S : Fin r → Bool),
      let a' : Vec (2 * r) → Bool := fun x =>
        xor ca (xor (vdot aa x) (xorFin r (fun j => S j && gs (gate j) x)))
      ((2 ^ (2 * (2 * r) - 2) : Nat) : Int) ≤
        correlation (allVec (2 * r)) h1' a' * correlation (allVec (2 * r)) h1' a' →
      False := by
    intro h1' hq1' hnd1' hnd01' ca aa S a' hlb
    let uVec : Fin 2 → Vec (2 * r) := fun k => if k.val = 0 then u1 else u2
    let qShift : Fin 2 → Vec (2 * r) → Bool := fun k t =>
      xorFin r (fun j => (if k.val = 0 then c1 j else c2 j) && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩))
    have hΨ_shift : ∀ t, pf.Ψ t =
        vxor (vxor pf.x0 (pf.A t)) (vxorFin 2 (fun k => vscale (qShift k t) (uVec k))) := by
      intro t; rw [hΨ_clean t, ← vxor_assoc]; congr 1
      funext i; simp only [vxorFin, vscale, uVec, qShift]
      rw [xorFin_last 1, xorFin_last 0, xorFin, Bool.false_xor]
      simp only [Fin.val_castSucc, ↓reduceIte, Nat.one_ne_zero]
      have h1 : (xorFin r (fun j => c1 j && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)) && u1 i) =
          xorFin r (fun j => (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩) && (c1 j && u1 i)) := by
        rw [Bool.and_comm, ← xorFin_and_left]
        exact xorFin_congr fun j => by cases c1 j <;> cases t ⟨2 * j.val, by omega⟩ <;> cases t ⟨2 * j.val + 1, by omega⟩ <;> cases u1 i <;> rfl
      have h2 : (xorFin r (fun j => c2 j && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)) && u2 i) =
          xorFin r (fun j => (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩) && (c2 j && u2 i)) := by
        rw [Bool.and_comm, ← xorFin_and_left]
        exact xorFin_congr fun j => by cases c2 j <;> cases t ⟨2 * j.val, by omega⟩ <;> cases t ⟨2 * j.val + 1, by omega⟩ <;> cases u2 i <;> rfl
      rw [h1, h2, ← xorFin_xor]
      exact xorFin_congr fun j => by
        dsimp only [Nc, gate]; rw [hNc_span j]; simp only [vxor, vscale]
        cases (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩) <;> cases (c1 j && u1 i) <;> cases (c2 j && u2 i) <;> rfl
    -- Change variables `x = pf.Ψ t` in `correlation (allVec (2*r)) h1' a'`!
    have hcorr_Ψ : correlation (allVec (2 * r)) h1' a' =
        charSum (allVec (2 * r)) (fun t => xor (h1' (pf.Ψ t)) (a' (pf.Ψ t))) := by
      change charSum (allVec (2 * r)) (fun x => xor (h1' x) (a' x)) = _
      exact (charSum_bij (allVec_nodup _) (allVec_nodup _)
        (fun t1 _ t2 _ h => by have := congrArg pf.Φ h; rwa [pf.hΦΨ, pf.hΦΨ] at this)
        (fun _ _ => mem_allVec _ _) rfl (fun x => xor (h1' x) (a' x))).symm
    rw [hcorr_Ψ] at hlb
    have hcorr_shift : charSum (allVec (2 * r)) (fun t => xor (h1' (pf.Ψ t)) (a' (pf.Ψ t))) =
        charSum (allVec (2 * r)) (fun t => xor (h1' (vxor (vxor pf.x0 (pf.A t)) (vxorFin 2 (fun k => vscale (qShift k t) (uVec k))))) (a' (pf.Ψ t))) :=
      charSum_congr _ fun t => by rw [hΨ_shift t]
    rw [hcorr_shift] at hlb
    obtain ⟨cP, αP, βP, hpeel⟩ := peel_quad_shift (allVec (2 * r)) hq1' (fun t => vxor pf.x0 (pf.A t)) 2 uVec qShift (fun t => a' (pf.Ψ t))
    dsimp only at hpeel
    -- Express `aP t` as `affine(t) ⊕ blockDiag S'' t`!
    let S'' : Fin r → Bool := fun j =>
      xor (xor (S j) (vdot aa (Nc j)))
          (xor (αP ⟨0, by omega⟩ && c1 j) (αP ⟨1, by omega⟩ && c2 j))
    let blkQ (mask : Fin r → Bool) (t : Vec (2 * r)) : Bool :=
      xorFin r (fun j => mask j && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩))
    have hblkQ_quad : ∀ mask : Fin r → Bool, IsQuadratic (blkQ mask) := fun mask => by
      refine quad_xorFin _ fun j => ?_
      cases mask j
      · have h := quad_affine (m := 2 * r) false vzero
        have hz : (fun t : Vec (2 * r) => xor false (vdot vzero t)) =
            (fun t => false && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)) :=
          funext fun t => by simp [vdot_zero_left]
        rwa [hz] at h
      · have h := quad_mul_affine (m := 2 * r) false false (vbasis ⟨2 * j.val, by omega⟩) (vbasis ⟨2 * j.val + 1, by omega⟩)
        have heq : (fun t : Vec (2 * r) => (xor false (vdot (vbasis ⟨2 * j.val, by omega⟩) t)) &&
            (xor false (vdot (vbasis ⟨2 * j.val + 1, by omega⟩) t))) =
            (fun t => true && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)) :=
          funext fun t => by simp [vdot_vbasis_left]
        rwa [heq] at h
    have hblkQ_pol : ∀ (mask : Fin r → Bool) (x y : Vec (2 * r)),
        polar (blkQ mask) x y =
        xorFin r (fun j => mask j && xor (x ⟨2 * j.val, by omega⟩ && y ⟨2 * j.val + 1, by omega⟩)
                                         (y ⟨2 * j.val, by omega⟩ && x ⟨2 * j.val + 1, by omega⟩)) := by
      intro mask x y; dsimp only [blkQ]
      rw [polar_xorFin]
      exact xorFin_congr fun j => by
        cases mask j
        · simp [polar]
        · have heq : (fun t : Vec (2 * r) => true && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)) =
              (fun t => (xor false (vdot (vbasis ⟨2 * j.val, by omega⟩) t)) &&
                        (xor false (vdot (vbasis ⟨2 * j.val + 1, by omega⟩) t))) :=
            funext fun t => by simp [vdot_vbasis_left]
          rw [heq, polar_mul_affine]; simp [vdot_vbasis_left]
    -- Show the peeled exponent `R` is quadratic with `polar R x y = polar h1' (A x) (A y) ^^ polar (blkQ S'') x y`!
    let aP : Vec (2 * r) → Bool := fun t =>
      xor (a' (pf.Ψ t)) (xor cP (xor (xorFin 2 (fun k => αP k && qShift k t))
                                     (xorFin 2 (fun k => βP k && polar h1' (vxor pf.x0 (pf.A t)) (uVec k)))))
    let R : Vec (2 * r) → Bool := fun t => xor (h1' (vxor pf.x0 (pf.A t))) (aP t)
    have haP_split : ∃ (cL' : Bool) (aL' : Vec (2 * r)),
        aP = plus (fun t => xor cL' (vdot aL' t)) (blkQ S'') := by
      let cL' : Bool := xor ca (xor (vdot aa pf.x0) (xor cP (xorFin 2 (fun k => βP k && polar h1' pf.x0 (uVec k)))))
      let aL' : Vec (2 * r) := fun i =>
        xor (vdot aa (pf.A (vbasis i))) (xorFin 2 (fun k => βP k && polar h1' (pf.A (vbasis i)) (uVec k)))
      refine ⟨cL', aL', funext fun t => ?_⟩
      dsimp only [aP, plus, blkQ, S'', cL', aL']
      have ha_Ψ : a' (pf.Ψ t) = xor (xor ca (vdot aa pf.x0))
          (xor (vdot aa (pf.A t)) (xorFin r (fun j => xor (S j) (vdot aa (Nc j)) && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)))) := by
        dsimp only [a']
        have hgs : xorFin r (fun j => S j && gs (gate j) (pf.Ψ t)) =
            xorFin r (fun j => S j && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)) :=
          xorFin_congr fun j => by rw [pf.hgs_star t (gate j), hgStar_clean j t]
        rw [hgs, hΨ_clean t, vdot_xor_right, vdot_xor_right]
        have hvxf : vdot aa (vxorFin r (fun j => vscale (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩) (Nc j))) =
            xorFin r (fun j => vdot aa (Nc j) && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)) := by
          simp only [vdot, vxorFin, vscale]
          have h1 : xorFin (2 * r) (fun i => aa i && xorFin r (fun j => (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩) && Nc j i)) =
              xorFin (2 * r) (fun i => xorFin r (fun j => (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩) && (aa i && Nc j i))) :=
            xorFin_congr fun i => by
              rw [← xorFin_and_left]
              exact xorFin_congr fun j => by cases aa i <;> cases (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩) <;> cases Nc j i <;> rfl
          rw [h1, xorFin_comm]
          exact xorFin_congr fun j => by rw [xorFin_and_left]; exact Bool.and_comm _ _
        rw [hvxf]
        have hcomb : xor (xorFin r (fun j => vdot aa (Nc j) && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)))
                         (xorFin r (fun j => S j && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩))) =
            xorFin r (fun j => xor (S j) (vdot aa (Nc j)) && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)) := by
          rw [← xorFin_xor]
          exact xorFin_congr fun j => by
            cases S j <;> cases vdot aa (Nc j) <;> cases (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩) <;> rfl
        generalize ca = v1; generalize vdot aa pf.x0 = v2; generalize vdot aa (pf.A t) = v3
        rw [← hcomb]
        generalize xorFin r (fun j => vdot aa (Nc j) && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)) = v4
        generalize xorFin r (fun j => S j && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)) = v5
        cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> rfl
      have hα_exp : xorFin 2 (fun k => αP k && qShift k t) =
          xorFin r (fun j => xor (αP ⟨0, by omega⟩ && c1 j) (αP ⟨1, by omega⟩ && c2 j) &&
            (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)) := by
        rw [xorFin_last 1, xorFin_last 0, xorFin, Bool.false_xor]
        dsimp only [qShift]
        simp only [Fin.castSucc_mk, ↓reduceIte, Nat.one_ne_zero, ← xorFin_and_left, ← xorFin_xor]
        exact xorFin_congr fun j => by
          cases αP ⟨0, by omega⟩ <;> cases αP ⟨1, by omega⟩ <;> cases c1 j <;> cases c2 j <;>
            cases (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩) <;> rfl
      have hβ_exp : xorFin 2 (fun k => βP k && polar h1' (vxor pf.x0 (pf.A t)) (uVec k)) =
          xor (xorFin 2 (fun k => βP k && polar h1' pf.x0 (uVec k)))
              (xorFin 2 (fun k => βP k && polar h1' (pf.A t) (uVec k))) := by
        rw [← xorFin_xor]
        exact xorFin_congr fun k => by
          rw [hq1'.polar_linear_left]
          cases βP k <;> cases polar h1' pf.x0 (uVec k) <;> cases polar h1' (pf.A t) (uVec k) <;> rfl
      have hlin_t : vdot aL' t =
          xor (vdot aa (pf.A t)) (xorFin 2 (fun k => βP k && polar h1' (pf.A t) (uVec k))) := by
        have ht_eq : pf.A t = vxorFin (2 * r) (fun i => pf.A (vscale (t i) (vbasis i))) := by
          rw [← lin_vxorFin pf.A pf.hA_lin hA0, ← vec_eq_vxorFin_vbasis t]
        rw [ht_eq]
        dsimp only [aL']
        have hv1 : vdot aa (vxorFin (2 * r) (fun i => pf.A (vscale (t i) (vbasis i)))) =
            xorFin (2 * r) (fun i => vdot aa (pf.A (vbasis i)) && t i) := by
          simp only [vdot, vxorFin]
          have h1 : xorFin (2 * r) (fun u => aa u && xorFin (2 * r) (fun i => pf.A (vscale (t i) (vbasis i)) u)) =
              xorFin (2 * r) (fun u => xorFin (2 * r) (fun i => t i && (aa u && pf.A (vbasis i) u))) :=
            xorFin_congr fun u => by
              rw [← xorFin_and_left]
              exact xorFin_congr fun i => by
                rw [lin_vscale pf.A hA0]; simp only [vscale]
                cases aa u <;> cases t i <;> cases pf.A (vbasis i) u <;> rfl
          rw [h1, xorFin_comm]
          exact xorFin_congr fun i => by rw [xorFin_and_left]; exact Bool.and_comm _ _
        have hv2 : xorFin 2 (fun k => βP k && polar h1' (vxorFin (2 * r) (fun i => pf.A (vscale (t i) (vbasis i)))) (uVec k)) =
            xorFin (2 * r) (fun i => xorFin 2 (fun k => βP k && polar h1' (pf.A (vbasis i)) (uVec k)) && t i) := by
          have h2_in : xorFin 2 (fun k => βP k && polar h1' (vxorFin (2 * r) (fun i => pf.A (vscale (t i) (vbasis i)))) (uVec k)) =
              xorFin 2 (fun k => xorFin (2 * r) (fun i => t i && (βP k && polar h1' (pf.A (vbasis i)) (uVec k)))) :=
            xorFin_congr fun k => by
              rw [polar_vxorFin_left hq1', ← xorFin_and_left]
              exact xorFin_congr fun i => by
                rw [lin_vscale pf.A hA0, polar_vscale_left]
                cases βP k <;> cases t i <;> cases polar h1' (pf.A (vbasis i)) (uVec k) <;> rfl
          rw [h2_in, xorFin_comm]
          exact xorFin_congr fun i => by
            rw [xorFin_and_left]; exact Bool.and_comm _ _
        rw [hv1, hv2, ← xorFin_xor]
        change xorFin (2 * r) (fun i => xor (vdot aa (pf.A (vbasis i))) (xorFin 2 (fun k => βP k && polar h1' (pf.A (vbasis i)) (uVec k))) && t i) = _
        exact xorFin_congr fun i => by
          cases vdot aa (pf.A (vbasis i)) <;> cases xorFin 2 (fun k => βP k && polar h1' (pf.A (vbasis i)) (uVec k)) <;>
            cases t i <;> rfl
      rw [ha_Ψ, hα_exp, hβ_exp, hlin_t]
      have hS_comb : xor (xorFin r (fun j => xor (S j) (vdot aa (Nc j)) && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)))
                         (xorFin r (fun j => xor (αP ⟨0, by omega⟩ && c1 j) (αP ⟨1, by omega⟩ && c2 j) && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩))) =
          xorFin r (fun j => xor (xor (S j) (vdot aa (Nc j))) (xor (αP ⟨0, by omega⟩ && c1 j) (αP ⟨1, by omega⟩ && c2 j)) &&
            (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)) := by
        rw [← xorFin_xor]
        exact xorFin_congr fun j => by
          cases xor (S j) (vdot aa (Nc j)) <;> cases xor (αP ⟨0, by omega⟩ && c1 j) (αP ⟨1, by omega⟩ && c2 j) <;>
            cases (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩) <;> rfl
      rw [← hS_comb]
      generalize ca = v1; generalize vdot aa pf.x0 = v2; generalize cP = v3
      generalize xorFin 2 (fun k => βP k && polar h1' pf.x0 (uVec k)) = v4
      generalize vdot aa (pf.A t) = v5; generalize xorFin 2 (fun k => βP k && polar h1' (pf.A t) (uVec k)) = v6
      generalize xorFin r (fun j => xor (S j) (vdot aa (Nc j)) && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)) = v7
      generalize xorFin r (fun j => xor (αP ⟨0, by omega⟩ && c1 j) (αP ⟨1, by omega⟩ && c2 j) && (t ⟨2 * j.val, by omega⟩ && t ⟨2 * j.val + 1, by omega⟩)) = v8
      cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> cases v6 <;> cases v7 <;> cases v8 <;> rfl
    obtain ⟨cL', aL', haP_eq⟩ := haP_split
    have hq_h1A : IsQuadratic (fun t => h1' (vxor pf.x0 (pf.A t))) := ⟨fun u1 u2 v => by
      have hp : ∀ x y, polar (fun t => h1' (vxor pf.x0 (pf.A t))) x y = polar h1' (pf.A x) (pf.A y) := fun x y => by
        have h := quad_2deriv hq1' pf.x0 (pf.A x) (pf.A y)
        simpa only [polar, pf.hA_lin, hA0, vxor_zero_right] using h
      rw [hp, hp, hp, pf.hA_lin, hq1'.polar_linear_left]⟩
    have hq_aP : IsQuadratic aP := by rw [haP_eq]; exact quad_plus (quad_affine cL' aL') (hblkQ_quad S'')
    have hqR : IsQuadratic R := quad_plus hq_h1A hq_aP
    have hpol_R : ∀ x y, polar R x y = xor (polar h1' (pf.A x) (pf.A y)) (polar (blkQ S'') x y) := fun x y => by
      have hp1 : polar (fun t => h1' (vxor pf.x0 (pf.A t))) x y = polar h1' (pf.A x) (pf.A y) := by
        have h := quad_2deriv hq1' pf.x0 (pf.A x) (pf.A y)
        simpa only [polar, pf.hA_lin, hA0, vxor_zero_right] using h
      have hp2 : polar aP x y = polar (blkQ S'') x y := by
        rw [haP_eq, polar_plus, polar_affine, Bool.false_xor]
      change polar (plus (fun t => h1' (vxor pf.x0 (pf.A t))) aP) x y = _
      rw [polar_plus, hp1, hp2]
    -- Apply `LinSub.gauss_sum_sq_le` on `W0 := LinSub.all (2 * r)`!
    let W0 := LinSub.all (2 * r)
    have hgs := W0.gauss_sum_sq_le vzero hqR
    have hR0 : charSum W0.vecs (fun x => R (vxor vzero x)) = charSum (allVec (2 * r)) R :=
      charSum_congr _ fun x => by rw [vxor_zero_left]
    rw [hR0] at hgs
    -- Bound `|W0.ker (polar R)|` via `LinSub.ker_subadd`!
    let B1 : Vec (2 * r) → Vec (2 * r) → Bool := fun x y => polar h1' (pf.A x) (pf.A y)
    let B01 : Vec (2 * r) → Vec (2 * r) → Bool := fun x y => polar (plus h0 h1') (pf.A x) (pf.A y)
    let B0 : Vec (2 * r) → Vec (2 * r) → Bool := fun x y => polar h0 (pf.A x) (pf.A y)
    let Ba : Vec (2 * r) → Vec (2 * r) → Bool := polar (blkQ S'')
    let B0a : Vec (2 * r) → Vec (2 * r) → Bool := fun x y => xor (B0 x y) (Ba x y)
    have hB1 : IsAltBilin B1 := ⟨fun u1 u2 v => by dsimp only [B1]; rw [pf.hA_lin, hq1'.polar_linear_left],
      fun u v => polar_symm h1' _ _, fun u => polar_diag h1' _⟩
    have hB01 : IsAltBilin B01 := ⟨fun u1 u2 v => by dsimp only [B01]; rw [pf.hA_lin, (quad_plus hq0 hq1').polar_linear_left],
      fun u v => polar_symm (plus h0 h1') _ _, fun u => polar_diag (plus h0 h1') _⟩
    have hBa : IsAltBilin Ba := polar_isAltBilin (hblkQ_quad S'')
    have hB0a : IsAltBilin B0a := ⟨fun u1 u2 v => by
        dsimp only [B0a, B0]; rw [pf.hA_lin, hq0.polar_linear_left, hBa.linear_left]
        cases polar h0 (pf.A u1) (pf.A v) <;> cases polar h0 (pf.A u2) (pf.A v) <;>
          cases Ba u1 v <;> cases Ba u2 v <;> rfl,
      fun u v => by dsimp only [B0a, B0]; rw [polar_symm, hBa.symm],
      fun u => by dsimp only [B0a, B0]; rw [polar_diag, hBa.diag]; rfl⟩
    have hker_nd : ∀ (f : Vec (2 * r) → Bool) (hf : IsQuadratic f) (hnd : Nondegenerate f)
        (hBf : IsAltBilin (fun x y => polar f (pf.A x) (pf.A y))),
        (W0.ker (fun x y => polar f (pf.A x) (pf.A y)) hBf).vecs.length = 1 := by
      intro f hf hnd hBf
      have hle : (W0.ker (fun x y => polar f (pf.A x) (pf.A y)) hBf).vecs.length ≤ 1 := by
        have := nodup_length_le (W0.ker _ hBf).nodup (l2 := [vzero]) (fun y hy => by
          have hy' := (W0.mem_ker_iff _ hBf y).mp hy
          have hy0 : y = vzero := by
            refine Classical.byContradiction fun hne => ?_
            have hAy_nz : pf.A y ≠ vzero := fun e => hne (by
              have h1 := congrArg pf.M e
              rw [pf.hMA] at h1
              have hM0 : pf.M vzero = vzero := by
                have h := pf.hM_lin vzero vzero; rw [vxor_self] at h
                funext i; have hi := congrFun h i; simp only [vxor] at hi
                cases hm : pf.M vzero i
                · rfl
                · simp [hm] at hi
              rw [hM0] at h1; exact h1)
            obtain ⟨w, hw⟩ := hnd (pf.A y) hAy_nz
            have h0 := hy'.2 (pf.M w) (mem_allVec _ _)
            rw [pf.hAM w] at h0; rw [h0] at hw; cases hw
          subst hy0; exact .head _)
        simpa using this
      have hpos := (W0.ker _ hBf).length_pos
      omega
    have hker_B1 : (W0.ker B1 hB1).vecs.length = 1 := hker_nd h1' hq1' hnd1' hB1
    have hker_B01 : (W0.ker B01 hB01).vecs.length = 1 := hker_nd (plus h0 h1') (quad_plus hq0 hq1') hnd01' hB01
    -- Lower bound `|ker Ba| ≥ 4^(countFalse r S'')`!
    have hker_Ba : 4 ^ countFalse r S'' ≤ (W0.ker Ba hBa).vecs.length := by
      rw [← blockZero_filter_length r S'']
      refine nodup_length_le (nodup_filter _ (allVec_nodup _)) (fun y hy => ?_)
      have hy0 := allFin_true_iff.mp (List.mem_filter.mp hy).2
      refine (W0.mem_ker_iff Ba hBa y).mpr ⟨mem_allVec _ _, fun x _ => ?_⟩
      dsimp only [Ba]; rw [hblkQ_pol]
      rw [xorFin_congr fun j => by
        cases hSj : S'' j
        · rfl
        · have hj := hy0 j; simp only [hSj, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hj
          rw [hj.1, hj.2]; simp]
      exact xorFin_zero r
    -- Show `d' j` is `true` for all but at most ONE `j : Fin r`!
    let d' : Fin r → Bool := fun j =>
      xor (B0 (vbasis ⟨2 * j.val, by omega⟩) (vbasis ⟨2 * j.val + 1, by omega⟩))
          (xor (ℓL ⟨2 * j.val, by omega⟩ && ℓR ⟨2 * j.val + 1, by omega⟩)
               (ℓR ⟨2 * j.val, by omega⟩ && ℓL ⟨2 * j.val + 1, by omega⟩))
    have hB0_formula : ∀ x y : Vec (2 * r),
        B0 x y = xor (polar (blkQ d') x y) (xor (vdot ℓL x && vdot ℓR y) (vdot ℓR x && vdot ℓL y)) := by
      -- Check on basis vectors `vbasis a, vbasis b`, then extend by bilinearity!
      have hbas : ∀ a b : Fin (2 * r),
          B0 (vbasis a) (vbasis b) =
          xor (polar (blkQ d') (vbasis a) (vbasis b))
              (xor (ℓL a && ℓR b) (ℓR a && ℓL b)) := by
        intro a b
        by_cases hsame : a.val / 2 = b.val / 2
        · have hj_lt : a.val / 2 < r := by omega
          have hpol_d : polar (blkQ d') (vbasis a) (vbasis b) =
              if a = b then false else d' ⟨a.val / 2, hj_lt⟩ := by
            rw [hblkQ_pol]
            rw [xorFin_single ⟨a.val / 2, hj_lt⟩ _ (fun i hi => by
              have hiv : i.val ≠ a.val / 2 := fun e => hi (Fin.ext e)
              have ha0 : a ≠ ⟨2 * i.val, by omega⟩ := fun e => hiv (by have := congrArg Fin.val e; dsimp only at this; omega)
              have ha1 : a ≠ ⟨2 * i.val + 1, by omega⟩ := fun e => hiv (by have := congrArg Fin.val e; dsimp only at this; omega)
              simp [vbasis, ha0, ha1])]
            by_cases hab : a = b
            · subst hab; simp [vbasis]
            · simp only [hab, ↓reduceIte]
              have hab_v : a.val ≠ b.val := fun e => hab (Fin.ext e)
              let jv := a.val / 2
              have hjv_lt : jv < r := hj_lt
              have h2j0 : 2 * jv < 2 * r := by omega
              have h2j1 : 2 * jv + 1 < 2 * r := by omega
              by_cases ha0 : a.val = 2 * jv
              · have ha' : a = ⟨2 * jv, h2j0⟩ := Fin.ext ha0
                have hb' : b = ⟨2 * jv + 1, h2j1⟩ := Fin.ext (by dsimp only [jv] at hsame ⊢; omega)
                have hne01 : (⟨2 * jv, h2j0⟩ : Fin (2 * r)) ≠ ⟨2 * jv + 1, h2j1⟩ := fun e => by
                  have := congrArg Fin.val e; dsimp only at this; omega
                change (d' ⟨jv, hjv_lt⟩ && xor (vbasis a ⟨2 * jv, h2j0⟩ && vbasis b ⟨2 * jv + 1, h2j1⟩)
                  (vbasis b ⟨2 * jv, h2j0⟩ && vbasis a ⟨2 * jv + 1, h2j1⟩)) = d' ⟨jv, hjv_lt⟩
                rw [ha', hb']; simp [vbasis, hne01, hne01.symm]
              · have ha' : a = ⟨2 * jv + 1, h2j1⟩ := Fin.ext (by dsimp only [jv]; omega)
                have hb' : b = ⟨2 * jv, h2j0⟩ := Fin.ext (by dsimp only [jv] at hsame ⊢; omega)
                have hne01 : (⟨2 * jv + 1, h2j1⟩ : Fin (2 * r)) ≠ ⟨2 * jv, h2j0⟩ := fun e => by
                  have := congrArg Fin.val e; dsimp only at this; omega
                change (d' ⟨jv, hjv_lt⟩ && xor (vbasis a ⟨2 * jv, h2j0⟩ && vbasis b ⟨2 * jv + 1, h2j1⟩)
                  (vbasis b ⟨2 * jv, h2j0⟩ && vbasis a ⟨2 * jv + 1, h2j1⟩)) = d' ⟨jv, hjv_lt⟩
                rw [ha', hb']; simp [vbasis, hne01, hne01.symm]
          rw [hpol_d]
          by_cases hab : a = b
          · subst hab; simp only [↓reduceIte, Bool.false_xor, B0, polar_diag]
            cases ℓL a <;> cases ℓR a <;> rfl
          · simp only [hab, ↓reduceIte]
            have hab_v : a.val ≠ b.val := fun e => hab (Fin.ext e)
            let jv := a.val / 2
            have hjv_lt : jv < r := hj_lt
            have h2j0 : 2 * jv < 2 * r := by omega
            have h2j1 : 2 * jv + 1 < 2 * r := by omega
            by_cases ha0 : a.val = 2 * jv
            · have ha' : a = ⟨2 * jv, h2j0⟩ := Fin.ext ha0
              have hb' : b = ⟨2 * jv + 1, h2j1⟩ := Fin.ext (by dsimp only [jv] at hsame ⊢; omega)
              change B0 (vbasis a) (vbasis b) = xor (d' ⟨jv, hjv_lt⟩) (xor (ℓL a && ℓR b) (ℓR a && ℓL b))
              rw [ha', hb']; dsimp only [d']
              generalize B0 (vbasis ⟨2 * jv, h2j0⟩) (vbasis ⟨2 * jv + 1, h2j1⟩) = v0
              generalize xor (ℓL ⟨2 * jv, h2j0⟩ && ℓR ⟨2 * jv + 1, h2j1⟩)
                             (ℓR ⟨2 * jv, h2j0⟩ && ℓL ⟨2 * jv + 1, h2j1⟩) = v1
              cases v0 <;> cases v1 <;> rfl
            · have ha' : a = ⟨2 * jv + 1, h2j1⟩ := Fin.ext (by dsimp only [jv]; omega)
              have hb' : b = ⟨2 * jv, h2j0⟩ := Fin.ext (by dsimp only [jv] at hsame ⊢; omega)
              change B0 (vbasis a) (vbasis b) = xor (d' ⟨jv, hjv_lt⟩) (xor (ℓL a && ℓR b) (ℓR a && ℓL b))
              rw [ha', hb']; dsimp only [d']
              have hsym : B0 (vbasis ⟨2 * jv + 1, h2j1⟩) (vbasis ⟨2 * jv, h2j0⟩) =
                  B0 (vbasis ⟨2 * jv, h2j0⟩) (vbasis ⟨2 * jv + 1, h2j1⟩) := polar_symm h0 _ _
              rw [hsym, Bool.and_comm (ℓL ⟨2 * jv + 1, h2j1⟩), Bool.and_comm (ℓR ⟨2 * jv + 1, h2j1⟩)]
              generalize B0 (vbasis ⟨2 * jv, h2j0⟩) (vbasis ⟨2 * jv + 1, h2j1⟩) = v0
              generalize (ℓL ⟨2 * jv, h2j0⟩ && ℓR ⟨2 * jv + 1, h2j1⟩) = a1
              generalize (ℓR ⟨2 * jv, h2j0⟩ && ℓL ⟨2 * jv + 1, h2j1⟩) = a2
              cases v0 <;> cases a1 <;> cases a2 <;> rfl
        · dsimp only [B0]; rw [hdeg2 a b hsame]
          have hpol0 : polar (blkQ d') (vbasis a) (vbasis b) = false := by
            rw [hblkQ_pol]
            rw [xorFin_congr (g := fun _ => false) fun j => by
              have hdis : ¬(a.val / 2 = j.val ∧ b.val / 2 = j.val) := fun ⟨h1, h2⟩ => hsame (by omega)
              by_cases ha : a.val / 2 = j.val
              · have hb : b.val / 2 ≠ j.val := fun e => hdis ⟨ha, e⟩
                have hb0 : b ≠ ⟨2 * j.val, by omega⟩ := fun e => hb (by have := congrArg Fin.val e; dsimp only at this; omega)
                have hb1 : b ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => hb (by have := congrArg Fin.val e; dsimp only at this; omega)
                simp [vbasis, hb0, hb1]
              · have ha0 : a ≠ ⟨2 * j.val, by omega⟩ := fun e => ha (by have := congrArg Fin.val e; dsimp only at this; omega)
                have ha1 : a ≠ ⟨2 * j.val + 1, by omega⟩ := fun e => ha (by have := congrArg Fin.val e; dsimp only at this; omega)
                simp [vbasis, ha0, ha1]]
            exact xorFin_zero r
          rw [hpol0, Bool.false_xor]
      -- Bilinear extension:
      intro x y
      have hB0_ab : IsAltBilin B0 := ⟨fun u1 u2 v => by dsimp only [B0]; rw [pf.hA_lin, hq0.polar_linear_left],
        fun u v => polar_symm h0 _ _, fun u => polar_diag h0 _⟩
      have hB0_bi := hB0_ab.expand x y
      have hR_bi : xor (polar (blkQ d') x y) (xor (vdot ℓL x && vdot ℓR y) (vdot ℓR x && vdot ℓL y)) =
          xorFin (2 * r) (fun a => xorFin (2 * r) (fun b => (x a && y b) &&
            xor (polar (blkQ d') (vbasis a) (vbasis b)) (xor (ℓL a && ℓR b) (ℓR a && ℓL b)))) := by
        have h1 := (polar_isAltBilin (hblkQ_quad d')).expand x y
        have h2 : ∀ (u1 u2 : Vec (2 * r)), (vdot u1 x && vdot u2 y) =
            xorFin (2 * r) (fun a => xorFin (2 * r) (fun b => (x a && y b) && (u1 a && u2 b))) := fun u1 u2 => by
          dsimp only [vdot]
          rw [Bool.and_comm, ← xorFin_and_left]
          exact xorFin_congr fun a => by
            rw [Bool.and_comm, ← xorFin_and_left]
            exact xorFin_congr fun b => by cases x a <;> cases y b <;> cases u1 a <;> cases u2 b <;> rfl
        rw [h1, h2 ℓL ℓR, h2 ℓR ℓL, ← xorFin_xor, ← xorFin_xor]
        exact xorFin_congr fun a => by
          rw [← xorFin_xor, ← xorFin_xor]
          exact xorFin_congr fun b => by
            cases (x a && y b) <;> cases polar (blkQ d') (vbasis a) (vbasis b) <;>
              cases (ℓL a && ℓR b) <;> cases (ℓR a && ℓL b) <;> rfl
      rw [hB0_bi, hR_bi]
      exact xorFin_congr fun a => xorFin_congr fun b => by rw [hbas a b]
    have hd'_at_most_one : ∃ i1 : Fin r, ∀ j : Fin r, j ≠ i1 → d' j = true := by
      by_cases hall : ∀ j : Fin r, d' j = true
      · exact ⟨⟨0, by omega⟩, fun j _ => hall j⟩
      · have hex : ∃ i1 : Fin r, d' i1 = false := by
          refine Classical.byContradiction fun hno => hall fun j => ?_
          cases h : d' j
          · exact False.elim (hno ⟨j, h⟩)
          · rfl
        obtain ⟨i1, hi1⟩ := hex
        refine ⟨i1, fun j hne => ?_⟩
        cases hdj : d' j
        · exfalso
          -- 4-dim subspace `V = {v | v zero outside blocks {i1, j}}` has `|V| = 16`, filtered by `vdot ℓL, vdot ℓR` has `|V'| ≥ 4 > 1`!
          let mask : Fin r → Bool := fun k => !(decide (k = i1) || decide (k = j))
          let V : LinSub (2 * r) := {
            vecs := (allVec (2 * r)).filter (blockZero mask)
            nodup := nodup_filter _ (allVec_nodup _)
            zero_mem := List.mem_filter.mpr ⟨mem_allVec _ _, allFin_true_iff.mpr fun k => by simp [vzero]⟩
            xor_mem := by
              intro u hu v hv
              refine List.mem_filter.mpr ⟨mem_allVec _ _, allFin_true_iff.mpr fun k => ?_⟩
              have hu' := allFin_true_iff.mp (List.mem_filter.mp hu).2 k
              have hv' := allFin_true_iff.mp (List.mem_filter.mp hv).2 k
              cases hm : mask k
              · simp
              · simp only [hm, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hu' hv' ⊢
                simp [vxor, hu'.1, hu'.2, hv'.1, hv'.2]
          }
          have hV_len : 16 ≤ V.vecs.length := by
            have hlen : V.vecs.length = 4 ^ countFalse r mask := blockZero_filter_length r mask
            rw [hlen]
            -- Prove `2 ≤ countFalse r mask` since `mask i1 = false`, `mask j = false`, `i1 ≠ j`!
            have hcf : 2 ≤ countFalse r mask := by
              have haux : ∀ (n : Nat) (f : Fin n → Bool) (a b : Fin n), a ≠ b → f a = false → f b = false → 2 ≤ countFalse n f := by
                intro n; induction n with
                | zero => intro _ a; exact a.elim0
                | succ n ih =>
                  intro f a b hab ha hb
                  simp only [countFalse]
                  have h1 : ∀ (k : Nat) (g : Fin k → Bool) (c : Fin k), g c = false → 1 ≤ countFalse k g := by
                    intro k; induction k with
                    | zero => intro _ c; exact c.elim0
                    | succ k ihk =>
                      intro g c hc; simp only [countFalse]
                      by_cases hc0 : c.val = 0
                      · have : c = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hc0
                        rw [this] at hc; rw [hc]; simp
                      · have hc' : (⟨c.val - 1, by omega⟩ : Fin k).succ = c := Fin.ext (by dsimp only [Fin.succ]; omega)
                        have := ihk (fun x => g x.succ) ⟨c.val - 1, by omega⟩ (by rw [hc']; exact hc)
                        cases g ⟨0, Nat.zero_lt_succ k⟩ <;> simp <;> omega
                  by_cases ha0 : a.val = 0
                  · have hb0 : b.val ≠ 0 := fun e => hab (Fin.ext (by omega))
                    have ha' : a = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext ha0
                    rw [ha'] at ha; rw [ha]; simp only [Bool.false_eq_true, ↓reduceIte]
                    have hb' : (⟨b.val - 1, by omega⟩ : Fin n).succ = b := Fin.ext (by dsimp only [Fin.succ]; omega)
                    have := h1 n (fun x => f x.succ) ⟨b.val - 1, by omega⟩ (by rw [hb']; exact hb)
                    omega
                  · by_cases hb0 : b.val = 0
                    · have hb' : b = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hb0
                      rw [hb'] at hb; rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
                      have ha' : (⟨a.val - 1, by omega⟩ : Fin n).succ = a := Fin.ext (by dsimp only [Fin.succ]; omega)
                      have := h1 n (fun x => f x.succ) ⟨a.val - 1, by omega⟩ (by rw [ha']; exact ha)
                      omega
                    · have ha' : (⟨a.val - 1, by omega⟩ : Fin n).succ = a := Fin.ext (by dsimp only [Fin.succ]; omega)
                      have hb' : (⟨b.val - 1, by omega⟩ : Fin n).succ = b := Fin.ext (by dsimp only [Fin.succ]; omega)
                      have := ih (fun x => f x.succ) ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
                        (fun e => hab (Fin.ext (by have := congrArg Fin.val e; dsimp only at this; omega)))
                        (by rw [ha']; exact ha) (by rw [hb']; exact hb)
                      cases f ⟨0, Nat.zero_lt_succ n⟩ <;> simp <;> omega
              exact haux r mask i1 j hne.symm (by simp [mask]) (by simp [mask])
            have h42 : 4 ^ 2 ≤ 4 ^ countFalse r mask := Nat.pow_le_pow_right (by omega) hcf
            exact Nat.le_trans (by decide) h42
          let V1 := V.filterLinear (vdot ℓL) (vdot_xor_right ℓL)
          let V2 := V1.filterLinear (vdot ℓR) (vdot_xor_right ℓR)
          have hV2_len : 4 ≤ V2.vecs.length := by
            have h1 := V.filterLinear_length_ge (vdot ℓL) (vdot_xor_right ℓL)
            have h2 := V1.filterLinear_length_ge (vdot ℓR) (vdot_xor_right ℓR)
            dsimp only [V1, V2] at h1 h2 ⊢; omega
          have hex_nz : ∃ v ∈ V2.vecs, v ≠ vzero := by
            refine Classical.byContradiction fun hno => ?_
            have hle1 : V2.vecs.length ≤ 1 := by
              have := nodup_length_le V2.nodup (l2 := [vzero]) (fun v hv => by
                have hvz : v = vzero := Classical.byContradiction fun hne => hno ⟨v, hv, hne⟩
                subst hvz; exact .head _)
              simpa using this
            omega
          obtain ⟨v, hv2, hv_nz⟩ := hex_nz
          have hv2' := List.mem_filter.mp hv2
          have hv1' := List.mem_filter.mp hv2'.1
          have hvV := List.mem_filter.mp hv1'.1
          have hℓL0 : vdot ℓL v = false := by simpa using hv1'.2
          have hℓR0 : vdot ℓR v = false := by simpa using hv2'.2
          have hbz := allFin_true_iff.mp hvV.2
          have hAv_nz : pf.A v ≠ vzero := fun e => hv_nz (by
            have := congrArg pf.M e; rw [pf.hMA] at this
            have hM0 : pf.M vzero = vzero := by
              have h := pf.hM_lin vzero vzero; rw [vxor_self] at h
              funext i; have hi := congrFun h i; simp only [vxor] at hi
              cases hm : pf.M vzero i
              · rfl
              · simp [hm] at hi
            rw [hM0] at this; exact this)
          refine hAv_nz (hpol_A_zero (pf.A v) fun m => ?_)
          change B0 v (vbasis m) = false
          rw [hB0_formula, hℓL0, hℓR0, Bool.false_and, Bool.false_and, Bool.xor_false, Bool.xor_false, hblkQ_pol]
          rw [xorFin_congr (g := fun _ => false) fun k => by
            by_cases hk1 : k = i1
            · subst hk1; rw [hi1]; rfl
            · by_cases hkj : k = j
              · subst hkj; rw [hdj]; rfl
              · have hk := hbz k
                simp only [mask, decide_eq_false hk1, decide_eq_false hkj, Bool.or_false, Bool.not_false,
                  Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hk
                rw [hk.1, hk.2]; simp]
          exact xorFin_zero r
        · rfl
    obtain ⟨i1, hi1⟩ := hd'_at_most_one
    -- Lower bound `16 * |ker B0a| ≥ 4^(countFalse r (!S''))`!
    have hker_B0a : 4 ^ countFalse r (fun j => !S'' j) ≤ 16 * (W0.ker B0a hB0a).vecs.length := by
      let mask2 : Fin r → Bool := fun j => !S'' j || decide (j = i1)
      let Wsc : LinSub (2 * r) := {
        vecs := (allVec (2 * r)).filter (blockZero mask2)
        nodup := nodup_filter _ (allVec_nodup _)
        zero_mem := List.mem_filter.mpr ⟨mem_allVec _ _, allFin_true_iff.mpr fun k => by simp [vzero]⟩
        xor_mem := by
          intro u hu v hv
          refine List.mem_filter.mpr ⟨mem_allVec _ _, allFin_true_iff.mpr fun k => ?_⟩
          have hu' := allFin_true_iff.mp (List.mem_filter.mp hu).2 k
          have hv' := allFin_true_iff.mp (List.mem_filter.mp hv).2 k
          cases hm : mask2 k
          · simp
          · simp only [hm, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hu' hv' ⊢
            simp [vxor, hu'.1, hu'.2, hv'.1, hv'.2]
      }
      have hcf_diff : countFalse r (fun j => !S'' j) ≤ countFalse r mask2 + 1 := by
        have haux : ∀ (n : Nat) (f g : Fin n → Bool) (idx : Fin n),
            (∀ j : Fin n, j ≠ idx → f j = g j) → countFalse n f ≤ countFalse n g + 1 := by
          intro n; induction n with
          | zero => intro _ _ idx; exact idx.elim0
          | succ n ih =>
            intro f g idx hfg; simp only [countFalse]
            by_cases hidx : idx.val = 0
            · have heq : countFalse n (fun j => f j.succ) = countFalse n (fun j => g j.succ) := by
                have hcongr : (fun j : Fin n => f j.succ) = (fun j : Fin n => g j.succ) :=
                  funext fun j => hfg j.succ (fun e => by have := congrArg Fin.val e; dsimp only [Fin.succ] at this; omega)
                rw [hcongr]
              cases f ⟨0, Nat.zero_lt_succ n⟩ <;> cases g ⟨0, Nat.zero_lt_succ n⟩ <;> simp <;> omega
            · have hfirst : f ⟨0, Nat.zero_lt_succ n⟩ = g ⟨0, Nat.zero_lt_succ n⟩ :=
                hfg ⟨0, Nat.zero_lt_succ n⟩ (fun e => hidx (congrArg Fin.val e).symm)
              have hrec := ih (fun j => f j.succ) (fun j => g j.succ) ⟨idx.val - 1, by omega⟩
                (fun j hj => hfg j.succ (fun e => hj (Fin.ext (by have := congrArg Fin.val e; dsimp only [Fin.succ] at this ⊢; omega))))
              rw [hfirst]; cases g ⟨0, Nat.zero_lt_succ n⟩ <;> simp <;> omega
        exact haux r (fun j => !S'' j) mask2 i1 (fun j hj => by simp [mask2, hj])
      have hWsc_len : 4 ^ countFalse r (fun j => !S'' j) ≤ 4 * Wsc.vecs.length := by
        have hlen : Wsc.vecs.length = 4 ^ countFalse r mask2 := blockZero_filter_length r mask2
        rw [hlen, Nat.mul_comm, ← Nat.pow_succ]
        exact Nat.pow_le_pow_right (by omega) hcf_diff
      let K1 := Wsc.filterLinear (vdot ℓL) (vdot_xor_right ℓL)
      let K2 := K1.filterLinear (vdot ℓR) (vdot_xor_right ℓR)
      have hK2_len : Wsc.vecs.length ≤ 4 * K2.vecs.length := by
        have h1 := Wsc.filterLinear_length_ge (vdot ℓL) (vdot_xor_right ℓL)
        have h2 := K1.filterLinear_length_ge (vdot ℓR) (vdot_xor_right ℓR)
        dsimp only [K1, K2] at h1 h2 ⊢; omega
      have hK2_sub : K2.vecs.length ≤ (W0.ker B0a hB0a).vecs.length := by
        refine nodup_length_le K2.nodup (fun y hy => ?_)
        have hy2 := List.mem_filter.mp hy
        have hy1 := List.mem_filter.mp hy2.1
        have hy0 := List.mem_filter.mp hy1.1
        have hℓL0 : vdot ℓL y = false := by simpa using hy1.2
        have hℓR0 : vdot ℓR y = false := by simpa using hy2.2
        have hbz := allFin_true_iff.mp hy0.2
        refine (W0.mem_ker_iff B0a hB0a y).mpr ⟨mem_allVec _ _, fun x _ => ?_⟩
        dsimp only [B0a, Ba]
        rw [hB0_formula x y, hℓL0, hℓR0, Bool.and_false, Bool.and_false, Bool.xor_false, Bool.xor_false,
            hblkQ_pol, hblkQ_pol, ← xorFin_xor]
        rw [xorFin_congr (g := fun _ => false) fun j => by
          by_cases hj1 : j = i1
          · subst hj1
            have hj := hbz j
            simp only [mask2, decide_true, Bool.or_true, Bool.not_true, Bool.false_or,
              Bool.and_eq_true, Bool.not_eq_true'] at hj
            rw [hj.1, hj.2]; simp
          · cases hSj : S'' j
            · have hj := hbz j
              simp only [mask2, hSj, Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or,
                Bool.and_eq_true, Bool.not_eq_true'] at hj
              rw [hj.1, hj.2]; simp
            · rw [hi1 j hj1]; simp]
        exact xorFin_zero r
      omega
    -- Combine via `LinSub.ker_subadd`!
    have hsub1 : (W0.ker (polar R) (polar_isAltBilin hqR)).vecs.length * (W0.ker Ba hBa).vecs.length ≤
        W0.vecs.length * (W0.ker B1 hB1).vecs.length :=
      W0.ker_subadd B1 (polar R) Ba hB1 (polar_isAltBilin hqR) hBa (fun x _ y _ => by
        rw [hpol_R x y]; dsimp only [B1, Ba]
        cases polar h1' (pf.A x) (pf.A y) <;> cases polar (blkQ S'') x y <;> rfl)
    have hsub2 : (W0.ker (polar R) (polar_isAltBilin hqR)).vecs.length * (W0.ker B0a hB0a).vecs.length ≤
        W0.vecs.length * (W0.ker B01 hB01).vecs.length :=
      W0.ker_subadd B01 (polar R) B0a hB01 (polar_isAltBilin hqR) hB0a (fun x _ y _ => by
        rw [hpol_R x y]; dsimp only [B01, B0a, B0, Ba]; rw [polar_plus]
        cases polar h0 (pf.A x) (pf.A y) <;> cases polar h1' (pf.A x) (pf.A y) <;> cases polar (blkQ S'') x y <;> rfl)
    have hW0_len : W0.vecs.length = 2 ^ (2 * r) := allVec_length (2 * r)
    rw [hker_B1, Nat.mul_one, hW0_len] at hsub1
    rw [hker_B01, Nat.mul_one, hW0_len] at hsub2
    let Klen := (W0.ker (polar R) (polar_isAltBilin hqR)).vecs.length
    have hK1 : Klen * 4 ^ countFalse r S'' ≤ 2 ^ (2 * r) :=
      Nat.le_trans (Nat.mul_le_mul_left Klen hker_Ba) hsub1
    have hK2 : Klen * 4 ^ countFalse r (fun j => !S'' j) ≤ 16 * 2 ^ (2 * r) := by
      have hm := Nat.mul_le_mul_left Klen hker_B0a
      have hre : Klen * (16 * (W0.ker B0a hB0a).vecs.length) = 16 * (Klen * (W0.ker B0a hB0a).vecs.length) := by ac_rfl
      rw [hre] at hm
      exact Nat.le_trans hm (Nat.mul_le_mul_left 16 hsub2)
    have hKlen_le : Klen ≤ 4 * 2 ^ r := by
      have hmul := Nat.mul_le_mul hK1 hK2
      have hpow : 4 ^ countFalse r S'' * 4 ^ countFalse r (fun j => !S'' j) = 2 ^ (2 * r) := by
        rw [← Nat.pow_add, countFalse_compl]; have h4 : (4 : Nat) = 2 ^ 2 := rfl; rw [h4, ← Nat.pow_mul]
      have hre1 : Klen * 4 ^ countFalse r S'' * (Klen * 4 ^ countFalse r (fun j => !S'' j)) =
          Klen * Klen * 2 ^ (2 * r) := by rw [← hpow]; ac_rfl
      have hre2 : 2 ^ (2 * r) * (16 * 2 ^ (2 * r)) = (4 * 2 ^ r) * (4 * 2 ^ r) * 2 ^ (2 * r) := by
        have h2r : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [← Nat.pow_add, Nat.two_mul]
        have h16 : (16 : Nat) = 4 * 4 := rfl
        rw [h2r, h16]; ac_rfl
      rw [hre1, hre2] at hmul
      have hsq : Klen * Klen ≤ (4 * 2 ^ r) * (4 * 2 ^ r) :=
        Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
      refine Classical.byContradiction fun hgt => ?_
      have hlt : 4 * 2 ^ r < Klen := by omega
      have hmlt := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
    -- Final arithmetic contradiction (`2^(4*r - 2) ≤ 16 * 2^(2*r) * (4 * 2^r) = 2^(3*r + 6)`, false for `9 ≤ r`)!
    have hS1_le : charSum (allVec (2 * r)) R * charSum (allVec (2 * r)) R ≤
        ((2 ^ (2 * r) : Nat) : Int) * ((4 * 2 ^ r : Nat) : Int) := by
      rw [hW0_len] at hgs
      have hm := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hKlen_le) (Int.natCast_nonneg (2 ^ (2 * r)))
      dsimp only [Klen] at hm; omega
    have hS0_le : ((2 ^ (2 * (2 * r) - 2) : Nat) : Int) ≤
        ((16 : Nat) : Int) * (((2 ^ (2 * r) : Nat) : Int) * ((4 * 2 ^ r : Nat) : Int)) := by
      have hm := Int.mul_le_mul_of_nonneg_left hS1_le (by omega : (0 : Int) ≤ ((4 ^ 2 : Nat) : Int))
      have h16 : (4 ^ 2 : Nat) = 16 := rfl
      rw [h16] at hm hpeel
      change charSum (allVec (2 * r)) _ * charSum (allVec (2 * r)) _ ≤ ((16 : Nat) : Int) * (charSum (allVec (2 * r)) R * charSum (allVec (2 * r)) R) at hpeel
      omega
    have hpow_rhs : 16 * (2 ^ (2 * r) * (4 * 2 ^ r)) = 2 ^ (3 * r + 6) := by
      have h64 : 16 * (2 ^ (2 * r) * (4 * 2 ^ r)) = 64 * (2 ^ (2 * r) * 2 ^ r) := by
        rw [Nat.mul_left_comm (2 ^ (2 * r)) 4 (2 ^ r), ← Nat.mul_assoc]
      have h6 : (64 : Nat) = 2 ^ 6 := rfl
      rw [h64, h6, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hlt_nat : 2 ^ (3 * r + 6) < 2 ^ (2 * (2 * r) - 2) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    have hlt_int : ((16 : Nat) : Int) * (((2 ^ (2 * r) : Nat) : Int) * ((4 * 2 ^ r : Nat) : Int)) <
        ((2 ^ (2 * (2 * r) - 2) : Nat) : Int) := by
      rw [← Int.natCast_mul, ← Int.natCast_mul, hpow_rhs]; exact Int.ofNat_lt.mpr hlt_nat
    omega
  -- Dispatch on `Sa_r p`!
  cases hSap : Sa_r p
  · refine hfinal_contra h1 hq1 hnd1 hnd01 ca_r aa_r (fun j => Sa_r (gate j)) ?_
    have ha_eq : a_raw = fun x => xor ca_r (xor (vdot aa_r x) (xorFin r (fun j => Sa_r (gate j) && gs (gate j) x))) := by
      rw [ha_r_eq]; funext x; congr 2
      exact xorFin_removeIdx p (fun i => Sa_r i && gs i x) (by rw [hSap]; rfl)
    rw [← ha_eq]; exact hcorr_lb
  · have hnd001 : Nondegenerate (plus h0 (plus h0 h1)) := by
      have heq : plus h0 (plus h0 h1) = h1 := funext fun x => by
        simp only [plus]; cases h0 x <;> cases h1 x <;> rfl
      rw [heq]; exact hnd1
    refine hfinal_contra (plus h0 h1) (quad_plus hq0 hq1) hnd01 hnd001
      (xor c0 ca_r) (vxor a0 aa_r) (fun j => xor (γ (gate j)) (Sa_r (gate j))) ?_
    have ha_eq : plus h0 a_raw = fun x => xor (xor c0 ca_r) (xor (vdot (vxor a0 aa_r) x)
        (xorFin r (fun j => xor (γ (gate j)) (Sa_r (gate j)) && gs (gate j) x))) := by
      funext x; simp only [plus]; rw [hh0_eq, ha_r_eq, vdot_xor_left]; dsimp only
      have hcomb : xor (xorFin (r + 1) (fun i => γ i && gs i x)) (xorFin (r + 1) (fun i => Sa_r i && gs i x)) =
          xorFin r (fun j => xor (γ (gate j)) (Sa_r (gate j)) && gs (gate j) x) := by
        rw [← xorFin_xor]
        have h1 : xorFin (r + 1) (fun i => xor (γ i && gs i x) (Sa_r i && gs i x)) =
            xorFin (r + 1) (fun i => xor (γ i) (Sa_r i) && gs i x) :=
          xorFin_congr fun i => by cases γ i <;> cases Sa_r i <;> cases gs i x <;> rfl
        rw [h1]
        exact xorFin_removeIdx p (fun i => xor (γ i) (Sa_r i) && gs i x) (by rw [hγp, hSap]; rfl)
      generalize c0 = v1; generalize ca_r = v2; generalize vdot a0 x = v3; generalize vdot aa_r x = v4
      rw [← hcomb]
      generalize xorFin (r + 1) (fun i => γ i && gs i x) = v5; generalize xorFin (r + 1) (fun i => Sa_r i && gs i x) = v6
      cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> cases v6 <;> rfl
    have hcorr_eq : correlation (allVec (2 * r)) (plus h0 h1) (plus h0 a_raw) =
        correlation (allVec (2 * r)) h1 a_raw :=
      charSum_congr _ fun x => by simp only [plus]; cases h0 x <;> cases h1 x <;> cases a_raw x <;> rfl
    rw [← ha_eq, hcorr_eq]; exact hcorr_lb

/-! ## Section 6: Case 2 (`p < q`) and `nonsingular_pair_lower_r_plus_3` -/

/-- Sum of `Nat` values over `Fin n`. -/
private def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

private theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, h ⟨n, Nat.lt_succ_self n⟩, ih (fun i => h i.castSucc)]

private theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem sumFin_const {n : Nat} (c : Nat) :
    sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin, ih, Nat.succ_mul]

private theorem sumFin_split_idx {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → Nat) :
    sumFin (n + 1) f = f p + sumFin n (fun j => f (removeIdx p j)) := by
  induction n with
  | zero =>
    have hp : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hp; simp [sumFin]
  | succ n ih =>
    by_cases hp : p.val = n + 1
    · have hp' : p = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hp
      subst hp'
      change sumFin (n + 1) (fun i => f i.castSucc) + f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
        f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ + sumFin (n + 1) (fun j => f (removeIdx ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ j))
      have hcongr : sumFin (n + 1) (fun j => f (removeIdx ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ j)) =
          sumFin (n + 1) (fun i => f i.castSucc) :=
        sumFin_congr fun j => by
          congr 1; apply Fin.ext; dsimp only [removeIdx, Fin.castSucc]
          have hlt : j.val < n + 1 := j.isLt
          simp [hlt]
      rw [hcongr]; omega
    · let p' : Fin (n + 1) := ⟨p.val, by omega⟩
      have hp_eq : p'.castSucc = p := Fin.ext rfl
      have hrec := ih p' (fun i => f i.castSucc)
      have hlast : removeIdx p ⟨n, Nat.lt_succ_self n⟩ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
        apply Fin.ext; dsimp only [removeIdx]
        have hnot : ¬(n < p.val) := by omega
        simp [hnot]
      have hcast : ∀ j : Fin n, removeIdx p j.castSucc = (removeIdx p' j).castSucc := fun j => by
        apply Fin.ext; dsimp only [removeIdx, Fin.castSucc, p']
        by_cases hj : j.val < p.val <;> simp [hj]
      have hsum_cast : sumFin n (fun j => f (removeIdx p j.castSucc)) =
          sumFin n (fun j => f (removeIdx p' j).castSucc) :=
        sumFin_congr fun j => by rw [hcast j]
      change sumFin (n + 1) (fun i => f i.castSucc) + f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
        f p + (sumFin n (fun j => f (removeIdx p j.castSucc)) + f (removeIdx p ⟨n, Nat.lt_succ_self n⟩))
      rw [hrec, hp_eq, hlast, hsum_cast]; omega

private theorem countFalse_eq_sumFin (n : Nat) (f : Fin n → Bool) :
    countFalse n f = sumFin n (fun i => if f i then 0 else 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countFalse]
    rw [ih (fun i => f i.succ)]
    have hsplit := sumFin_split_idx (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) (fun i => if f i then 0 else 1)
    rw [hsplit]; rfl

/-- Coordinate-mask filter: `v` vanishes on every coordinate where `fix i = true`. -/
private def coordMask {n : Nat} (fix : Fin n → Bool) (v : Vec n) : Bool :=
  allFin n (fun i => !fix i || !v i)

private theorem coordMask_filter_length (n : Nat) (fix : Fin n → Bool) :
    ((allVec n).filter (coordMask fix)).length = 2 ^ countFalse n fix := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hall : allVec (n + 1) =
        (allVec n).map (vcons false) ++ (allVec n).map (vcons true) := rfl
    rw [hall, List.filter_append, List.length_append, List.filter_map, List.filter_map,
        List.length_map, List.length_map]
    have hstep : ∀ (b : Bool) (v : Vec n),
        coordMask fix (vcons b v) = ((!fix ⟨0, Nat.zero_lt_succ n⟩ || !b) && coordMask (fun i => fix i.succ) v) := by
      intro b v
      simp only [coordMask, allFin, vcons]
      rfl
    have hfalse : (allVec n).filter (coordMask fix ∘ vcons false) =
        (allVec n).filter (coordMask (fun i => fix i.succ)) := by
      refine List.filter_congr fun v _ => ?_
      change coordMask fix (vcons false v) = _
      rw [hstep false v]; simp
    have htrue : (allVec n).filter (coordMask fix ∘ vcons true) =
        if fix ⟨0, Nat.zero_lt_succ n⟩ then [] else (allVec n).filter (coordMask (fun i => fix i.succ)) := by
      cases hf0 : fix ⟨0, Nat.zero_lt_succ n⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine List.filter_congr fun v _ => ?_
        change coordMask fix (vcons true v) = _
        rw [hstep true v, hf0]; simp
      · simp only [↓reduceIte]
        have heq : (allVec n).filter (coordMask fix ∘ vcons true) = (allVec n).filter (fun _ => false) := by
          refine List.filter_congr fun v _ => ?_
          change coordMask fix (vcons true v) = false
          rw [hstep true v, hf0]; simp
        rw [heq]; clear heq
        induction (allVec n) with
        | nil => rfl
        | cons _ _ ihL => exact ihL
    rw [hfalse, htrue]
    simp only [countFalse]
    cases fix ⟨0, Nat.zero_lt_succ n⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, ih (fun i => fix i.succ), Nat.add_comm 1, Nat.pow_succ]; omega
    · simp only [↓reduceIte, List.length_nil, Nat.add_zero, Nat.zero_add, ih (fun i => fix i.succ)]

/-- `LinSub` of all vectors vanishing where `fix i = true`. -/
private def coordZeroSub {n : Nat} (fix : Fin n → Bool) : LinSub n where
  vecs := (allVec n).filter (coordMask fix)
  nodup := nodup_filter _ (allVec_nodup n)
  zero_mem := List.mem_filter.mpr ⟨mem_allVec n vzero, allFin_true_iff.mpr fun i => by simp [vzero]⟩
  xor_mem := by
    intro u hu v hv
    refine List.mem_filter.mpr ⟨mem_allVec n _, allFin_true_iff.mpr fun i => ?_⟩
    have hu' := allFin_true_iff.mp (List.mem_filter.mp hu).2 i
    have hv' := allFin_true_iff.mp (List.mem_filter.mp hv).2 i
    cases hf : fix i
    · simp
    · simp only [hf, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hu' hv' ⊢
      simp [vxor, hu', hv']

private theorem mem_coordZeroSub_iff {n : Nat} (fix : Fin n → Bool) (v : Vec n) :
    v ∈ (coordZeroSub fix).vecs ↔ ∀ i, fix i = true → v i = false := by
  constructor
  · intro hv i hi
    have h := allFin_true_iff.mp (List.mem_filter.mp hv).2 i
    simp only [hi, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h
    exact h
  · intro hv
    refine List.mem_filter.mpr ⟨mem_allVec n v, allFin_true_iff.mpr fun i => ?_⟩
    cases hf : fix i
    · simp
    · simp [hv i hf]

private theorem coordZeroSub_length {n : Nat} (fix : Fin n → Bool) :
    (coordZeroSub fix).vecs.length = 2 ^ countFalse n fix :=
  coordMask_filter_length n fix

/-- Splitting a `charSum` over `allVec n` on a single coordinate `idx` into `v idx = false` and `v idx = true`. -/
private theorem charSum_split_coord {n : Nat} (idx : Fin n) (F : Vec n → Bool) :
    charSum (allVec n) F =
      charSum (coordZeroSub (fun i => decide (i = idx))).vecs F +
      charSum (coordZeroSub (fun i => decide (i = idx))).vecs (fun s => F (vxor (vbasis idx) s)) := by
  let H := coordZeroSub (fun i => decide (i = idx))
  have hpart : ∀ (l : List (Vec n)),
      charSum l F = charSum (l.filter (fun v => !v idx)) F + charSum (l.filter (fun v => v idx)) F := by
    intro l; induction l with
    | nil => simp [charSum]
    | cons x xs ih =>
      dsimp only [charSum] at ih ⊢
      cases hx : x idx <;> simp [hx, ih] <;> omega
  rw [hpart (allVec n)]
  have h0 : (allVec n).filter (fun v => !v idx) = H.vecs := by
    refine List.filter_congr fun v _ => ?_
    change (!v idx) = coordMask (fun i => decide (i = idx)) v
    cases hv : v idx
    · symm; refine allFin_true_iff.mpr fun i => ?_
      by_cases hi : i = idx
      · subst hi; simp [hv]
      · simp [hi]
    · symm; refine Bool.eq_false_iff.mpr fun hall => ?_
      have := allFin_true_iff.mp hall idx
      simp [hv] at this
  have h1 : charSum ((allVec n).filter (fun v => v idx)) F =
      charSum H.vecs (fun s => F (vxor (vbasis idx) s)) := by
    have hbij := charSum_bij (l2 := (allVec n).filter (fun v => v idx)) (g := fun s => vxor (vbasis idx) s)
      H.nodup (nodup_filter _ (allVec_nodup n))
      (fun a _ b _ e => by
        have := congrArg (vxor (vbasis idx)) e
        rwa [← vxor_assoc, ← vxor_assoc, vxor_self, vxor_zero_left, vxor_zero_left] at this)
      (fun s hs => by
        have hs0 : s idx = false := (mem_coordZeroSub_iff _ s).mp hs idx (decide_eq_true rfl)
        exact List.mem_filter.mpr ⟨mem_allVec n _, by simp [vxor, vbasis, hs0]⟩)
      (by
        have hlenH : H.vecs.length = 2 ^ (n - 1) := by
          rw [coordZeroSub_length, countFalse_eq_sumFin]
          cases n with
          | zero => exact idx.elim0
          | succ m =>
            rw [sumFin_split_idx idx]
            have h0' : (if decide (idx = idx) then 0 else 1) = 0 := by simp
            have hrest : sumFin m (fun j => if decide (removeIdx idx j = idx) then 0 else 1) = m := by
              have hc : sumFin m (fun j => if decide (removeIdx idx j = idx) then 0 else 1) = sumFin m (fun _ => 1) :=
                sumFin_congr fun j => by
                  have hne : removeIdx idx j ≠ idx := by
                    intro e; have hv := congrArg Fin.val e; dsimp only [removeIdx] at hv
                    by_cases hj : j.val < idx.val <;> simp [hj] at hv <;> omega
                  simp [hne]
              rw [hc, sumFin_const]; omega
            rw [h0', hrest]; simp
        have hlen1 : ((allVec n).filter (fun v => v idx)).length = 2 ^ (n - 1) := by
          have hsum : ((allVec n).filter (fun v => !v idx)).length + ((allVec n).filter (fun v => v idx)).length =
              (allVec n).length := by
            have aux : ∀ l : List (Vec n),
                (l.filter (fun v => !v idx)).length + (l.filter (fun v => v idx)).length = l.length := by
              intro l; induction l with
              | nil => rfl
              | cons x xs ih => cases hx : x idx <;> simp [hx] <;> omega
            exact aux (allVec n)
          rw [h0, hlenH, allVec_length] at hsum
          cases n with
          | zero => exact idx.elim0
          | succ m => simp only [Nat.add_sub_cancel, Nat.pow_succ] at hsum ⊢; omega
        rw [hlenH, hlen1])
      F
    exact hbij.symm
  rw [h0, h1]

/-- Integer Cauchy-Schwarz helper: `A² ≤ 16 M ∧ B² ≤ 64 M → (A + B)² ≤ 144 M`. -/
private theorem int_sq_add_16_64 {A B M : Int} (hA : A * A ≤ 16 * M) (hB : B * B ≤ 64 * M) :
    (A + B) * (A + B) ≤ 144 * M := by
  have hsq : 0 ≤ (2 * A - B) * (2 * A - B) := by
    have : ∀ x : Int, 0 ≤ x * x := fun x => by
      by_cases hx : 0 ≤ x
      · exact Int.mul_nonneg hx hx
      · have hnx : 0 ≤ -x := by omega
        have := Int.mul_nonneg hnx hnx
        have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
        omega
    exact this (2 * A - B)
  have hexp1 : (2 * A - B) * (2 * A - B) = 4 * (A * A) - 4 * (A * B) + B * B := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : 2 * A * (2 * A) = 4 * (A * A) := by
      rw [Int.mul_assoc, Int.mul_left_comm A 2 A, ← Int.mul_assoc]; rfl
    have h2 : 2 * A * B = 2 * (A * B) := Int.mul_assoc 2 A B
    have h3 : B * (2 * A) = 2 * (A * B) := by rw [Int.mul_comm B, Int.mul_assoc]
    rw [h1, h2, h3]; omega
  have hexp2 : (A + B) * (A + B) = A * A + 2 * (A * B) + B * B := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm B A]; omega
  omega

/-- Integer Cauchy-Schwarz helper: `A² ≤ 4 M ∧ B² ≤ 4 M → (A + B)² ≤ 16 M`. -/
private theorem int_sq_add_4_4 {A B M : Int} (hA : A * A ≤ 4 * M) (hB : B * B ≤ 4 * M) :
    (A + B) * (A + B) ≤ 16 * M := by
  have hsq : 0 ≤ (A - B) * (A - B) := by
    have : ∀ x : Int, 0 ≤ x * x := fun x => by
      by_cases hx : 0 ≤ x
      · exact Int.mul_nonneg hx hx
      · have hnx : 0 ≤ -x := by omega
        have := Int.mul_nonneg hnx hnx
        have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
        omega
    exact this (A - B)
  have hexp1 : (A - B) * (A - B) = A * A - 2 * (A * B) + B * B := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm B A]; omega
  have hexp2 : (A + B) * (A + B) = A * A + 2 * (A * B) + B * B := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm B A]; omega
  omega

/-- Clean gate map for Case 2 (`p < q`): maps `Fin (r - 1)` in order to `Fin (r + 1) \ {p, q}`. -/
private def cgate {r : Nat} (p q : Fin (r + 1)) (_ : p.val < q.val) (j : Fin (r - 1)) : Fin (r + 1) :=
  if j.val < p.val then ⟨j.val, by omega⟩
  else if j.val + 1 < q.val then ⟨j.val + 1, by omega⟩
  else ⟨j.val + 2, by omega⟩

/-- Left coordinate in `Fin (2 * r)` of clean gate `j` when `p < q`. -/
private def uL {r : Nat} (p q : Fin (r + 1)) (_ : p.val < q.val) (j : Fin (r - 1)) : Fin (2 * r) :=
  if j.val < p.val then ⟨2 * j.val, by omega⟩
  else if j.val + 1 < q.val then ⟨2 * j.val + 1, by omega⟩
  else ⟨2 * j.val + 2, by omega⟩

/-- Right coordinate in `Fin (2 * r)` of clean gate `j` when `p < q`. -/
private def uR {r : Nat} (p q : Fin (r + 1)) (hpq : p.val < q.val) (j : Fin (r - 1)) : Fin (2 * r) :=
  ⟨(uL p q hpq j).val + 1, by
    dsimp only [uL]
    by_cases h1 : j.val < p.val
    · simp only [h1, ↓reduceIte]; omega
    · by_cases h2 : j.val + 1 < q.val <;> simp only [h1, h2, ↓reduceIte] <;> omega⟩

/-- Basis coordinate of gate `p`'s unique basis port when `p < q`. -/
private def upIdx {r : Nat} (p q : Fin (r + 1)) (_ : p.val < q.val) : Fin (2 * r) :=
  ⟨2 * p.val, by omega⟩

/-- Basis coordinate of gate `q`'s unique basis port when `p < q`. -/
private def uqIdx {r : Nat} (p q : Fin (r + 1)) (_ : p.val < q.val) : Fin (2 * r) :=
  ⟨2 * q.val - 1, by omega⟩

private theorem cgate_lt_iff {r : Nat} {p q : Fin (r + 1)} (hpq : p.val < q.val) (j1 j2 : Fin (r - 1)) :
    (cgate p q hpq j1).val < (cgate p q hpq j2).val ↔ j1.val < j2.val := by
  dsimp only [cgate]
  by_cases a1 : j1.val < p.val <;> by_cases a2 : j1.val + 1 < q.val <;>
    by_cases b1 : j2.val < p.val <;> by_cases b2 : j2.val + 1 < q.val <;>
    simp only [a1, a2, b1, b2, ↓reduceIte] <;> omega

private theorem cgate_inj {r : Nat} {p q : Fin (r + 1)} (hpq : p.val < q.val) {j1 j2 : Fin (r - 1)}
    (h : cgate p q hpq j1 = cgate p q hpq j2) : j1 = j2 := by
  apply Fin.ext
  have hv : (cgate p q hpq j1).val = (cgate p q hpq j2).val := congrArg Fin.val h
  by_cases h1 : j1.val < j2.val
  · have := (cgate_lt_iff hpq j1 j2).mpr h1; omega
  · by_cases h2 : j2.val < j1.val
    · have := (cgate_lt_iff hpq j2 j1).mpr h2; omega
    · omega

private theorem cgate_ne_p {r : Nat} {p q : Fin (r + 1)} (hpq : p.val < q.val) (j : Fin (r - 1)) :
    cgate p q hpq j ≠ p := by
  intro e; have hv := congrArg Fin.val e; dsimp only [cgate] at hv
  by_cases h1 : j.val < p.val <;> by_cases h2 : j.val + 1 < q.val <;>
    simp only [h1, h2, ↓reduceIte] at hv <;> omega

private theorem cgate_ne_q {r : Nat} {p q : Fin (r + 1)} (hpq : p.val < q.val) (j : Fin (r - 1)) :
    cgate p q hpq j ≠ q := by
  intro e; have hv := congrArg Fin.val e; dsimp only [cgate] at hv
  by_cases h1 : j.val < p.val <;> by_cases h2 : j.val + 1 < q.val <;>
    simp only [h1, h2, ↓reduceIte] at hv <;> omega

private theorem cgate_surj {r : Nat} {p q : Fin (r + 1)} (hpq : p.val < q.val) (i : Fin (r + 1)) :
    i = p ∨ i = q ∨ ∃ j : Fin (r - 1), cgate p q hpq j = i := by
  by_cases hip : i = p
  · exact Or.inl hip
  · by_cases hiq : i = q
    · exact Or.inr (Or.inl hiq)
    · right; right
      have hip_v : i.val ≠ p.val := fun e => hip (Fin.ext e)
      have hiq_v : i.val ≠ q.val := fun e => hiq (Fin.ext e)
      by_cases h1 : i.val < p.val
      · refine ⟨⟨i.val, by omega⟩, Fin.ext ?_⟩; dsimp only [cgate]; simp [h1]
      · by_cases h2 : i.val < q.val
        · refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩; dsimp only [cgate]
          have ha : ¬(i.val - 1 < p.val) := by omega
          have hb : i.val - 1 + 1 < q.val := by omega
          simp only [ha, hb, ↓reduceIte]; omega
        · refine ⟨⟨i.val - 2, by omega⟩, Fin.ext ?_⟩; dsimp only [cgate]
          have ha : ¬(i.val - 2 < p.val) := by omega
          have hb : ¬(i.val - 2 + 1 < q.val) := by omega
          simp only [ha, hb, ↓reduceIte]; omega

private theorem up_lt_uq {r : Nat} {p q : Fin (r + 1)} (hpq : p.val < q.val) :
    (upIdx p q hpq).val < (uqIdx p q hpq).val := by
  dsimp only [upIdx, uqIdx]; omega

private theorem uL_ne_up {r : Nat} {p q : Fin (r + 1)} (hpq : p.val < q.val) (j : Fin (r - 1)) :
    uL p q hpq j ≠ upIdx p q hpq := by
  intro e; have hv := congrArg Fin.val e; dsimp only [uL, upIdx] at hv
  by_cases h1 : j.val < p.val <;> by_cases h2 : j.val + 1 < q.val <;>
    simp only [h1, h2, ↓reduceIte] at hv <;> omega

private theorem uR_ne_up {r : Nat} {p q : Fin (r + 1)} (hpq : p.val < q.val) (j : Fin (r - 1)) :
    uR p q hpq j ≠ upIdx p q hpq := by
  intro e; have hv := congrArg Fin.val e; dsimp only [uR, uL, upIdx] at hv
  by_cases h1 : j.val < p.val <;> by_cases h2 : j.val + 1 < q.val <;>
    simp only [h1, h2, ↓reduceIte] at hv <;> omega

private theorem uL_ne_uq {r : Nat} {p q : Fin (r + 1)} (hpq : p.val < q.val) (j : Fin (r - 1)) :
    uL p q hpq j ≠ uqIdx p q hpq := by
  intro e; have hv := congrArg Fin.val e; dsimp only [uL, uqIdx] at hv
  by_cases h1 : j.val < p.val <;> by_cases h2 : j.val + 1 < q.val <;>
    simp only [h1, h2, ↓reduceIte] at hv <;> omega

private theorem uR_ne_uq {r : Nat} {p q : Fin (r + 1)} (hpq : p.val < q.val) (j : Fin (r - 1)) :
    uR p q hpq j ≠ uqIdx p q hpq := by
  intro e; have hv := congrArg Fin.val e; dsimp only [uR, uL, uqIdx] at hv
  by_cases h1 : j.val < p.val <;> by_cases h2 : j.val + 1 < q.val <;>
    simp only [h1, h2, ↓reduceIte] at hv <;> omega

private theorem uL_ne_uR_any {r : Nat} {p q : Fin (r + 1)} (hpq : p.val < q.val) (j k : Fin (r - 1)) :
    uL p q hpq j ≠ uR p q hpq k := by
  intro e; have hv := congrArg Fin.val e; dsimp only [uR, uL] at hv
  by_cases a1 : j.val < p.val <;> by_cases a2 : j.val + 1 < q.val <;>
    by_cases b1 : k.val < p.val <;> by_cases b2 : k.val + 1 < q.val <;>
    simp only [a1, a2, b1, b2, ↓reduceIte] at hv <;> omega

private theorem uL_inj {r : Nat} {p q : Fin (r + 1)} (hpq : p.val < q.val) {j k : Fin (r - 1)}
    (h : uL p q hpq j = uL p q hpq k) : j = k := by
  apply Fin.ext; have hv := congrArg Fin.val h; dsimp only [uL] at hv
  by_cases a1 : j.val < p.val <;> by_cases a2 : j.val + 1 < q.val <;>
    by_cases b1 : k.val < p.val <;> by_cases b2 : k.val + 1 < q.val <;>
    simp only [a1, a2, b1, b2, ↓reduceIte] at hv <;> omega

private theorem uR_inj {r : Nat} {p q : Fin (r + 1)} (hpq : p.val < q.val) {j k : Fin (r - 1)}
    (h : uR p q hpq j = uR p q hpq k) : j = k := by
  apply uL_inj hpq; apply Fin.ext
  have hv := congrArg Fin.val h; dsimp only [uR] at hv; omega

private theorem coord_decomp {r : Nat} {p q : Fin (r + 1)} (hpq : p.val < q.val) (u : Fin (2 * r)) :
    u = upIdx p q hpq ∨ u = uqIdx p q hpq ∨
    ∃ j : Fin (r - 1), u = uL p q hpq j ∨ u = uR p q hpq j := by
  by_cases hup : u = upIdx p q hpq
  · exact Or.inl hup
  · by_cases huq : u = uqIdx p q hpq
    · exact Or.inr (Or.inl huq)
    · right; right
      have hup_v : u.val ≠ 2 * p.val := fun e => hup (Fin.ext e)
      have huq_v : u.val ≠ 2 * q.val - 1 := fun e => huq (Fin.ext e)
      by_cases h1 : u.val < 2 * p.val
      · refine ⟨⟨u.val / 2, by omega⟩, ?_⟩
        by_cases he : u.val % 2 = 0
        · left; apply Fin.ext; dsimp only [uL]; simp only [show u.val / 2 < p.val by omega, ↓reduceIte]; omega
        · right; apply Fin.ext; dsimp only [uR, uL]; simp only [show u.val / 2 < p.val by omega, ↓reduceIte]; omega
      · by_cases h2 : u.val < 2 * q.val - 1
        · refine ⟨⟨(u.val - 1) / 2, by omega⟩, ?_⟩
          have ha : ¬((u.val - 1) / 2 < p.val) := by omega
          have hb : (u.val - 1) / 2 + 1 < q.val := by omega
          by_cases he : (u.val - 1) % 2 = 0
          · left; apply Fin.ext; dsimp only [uL]; simp only [ha, hb, ↓reduceIte]; omega
          · right; apply Fin.ext; dsimp only [uR, uL]; simp only [ha, hb, ↓reduceIte]; omega
        · refine ⟨⟨(u.val - 2) / 2, by omega⟩, ?_⟩
          have ha : ¬((u.val - 2) / 2 < p.val) := by omega
          have hb : ¬((u.val - 2) / 2 + 1 < q.val) := by omega
          by_cases he : (u.val - 2) % 2 = 0
          · left; apply Fin.ext; dsimp only [uL]; simp only [ha, hb, ↓reduceIte]; omega
          · right; apply Fin.ext; dsimp only [uR, uL]; simp only [ha, hb, ↓reduceIte]; omega

/-- Split `xorFin (r + 1)` into `p`, `q`, and clean gates `cgate`. -/
private theorem xorFin_split_pq {r : Nat} (hr : 1 ≤ r) {p q : Fin (r + 1)} (hpq : p.val < q.val)
    (f : Fin (r + 1) → Bool) :
    xorFin (r + 1) f = xor (f p) (xor (f q) (xorFin (r - 1) (fun j => f (cgate p q hpq j)))) := by
  rw [xorFin_split_idx p f]
  congr 1
  have hrm : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨m, rfl⟩ := hrm
  let q' : Fin (m + 1) := ⟨q.val - 1, by omega⟩
  have hq'_rm : removeIdx p q' = q := by
    apply Fin.ext; dsimp only [removeIdx, q']
    have hnot : ¬(q.val - 1 < p.val) := by omega
    simp only [hnot, ↓reduceDIte]; omega
  rw [xorFin_split_idx q' (fun j => f (removeIdx p j)), hq'_rm]
  congr 1
  have hcomp : ∀ j : Fin m, removeIdx p (removeIdx q' j) = cgate p q hpq j := fun j => by
    apply Fin.ext; dsimp only [removeIdx, cgate, q']
    by_cases h1 : j.val < q.val - 1
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j.val < p.val
      · simp only [h2, ↓reduceDIte, ↓reduceIte]
      · have h3 : j.val + 1 < q.val := by omega
        simp only [h2, h3, ↓reduceDIte, ↓reduceIte]
    · have h2 : ¬(j.val < p.val) := by omega
      have h3 : ¬(j.val + 1 < q.val) := by omega
      have h4 : ¬(j.val + 1 < p.val) := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
  exact xorFin_congr fun j => by rw [hcomp j]

/-- Split `xorFin (2 * r)` into `up`, `uq`, and clean pairs `(uL j, uR j)`. -/
private theorem xorFin_split_coords {r : Nat} (hr : 1 ≤ r) {p q : Fin (r + 1)} (hpq : p.val < q.val)
    (f : Fin (2 * r) → Bool) :
    xorFin (2 * r) f =
      xor (f (upIdx p q hpq))
        (xor (f (uqIdx p q hpq))
          (xorFin (r - 1) (fun j => xor (f (uL p q hpq j)) (f (uR p q hpq j))))) := by
  have hrm : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨m, rfl⟩ := hrm
  let up := upIdx p q hpq
  let uq := uqIdx p q hpq
  change xorFin (2 * m + 1 + 1) f = _
  rw [xorFin_split_idx (n := 2 * m + 1) up f]
  congr 1
  let uq' : Fin (2 * m + 1) := ⟨uq.val - 1, by dsimp only [uq, uqIdx]; omega⟩
  have huq'_rm : removeIdx up uq' = uq := by
    apply Fin.ext; dsimp only [removeIdx, uq', up, uq, upIdx, uqIdx]
    have hnot : ¬(2 * q.val - 1 - 1 < 2 * p.val) := by omega
    simp only [hnot, ↓reduceDIte]; omega
  rw [xorFin_split_idx (n := 2 * m) uq' (fun u => f (removeIdx up u)), huq'_rm]
  congr 1
  -- Pair the remaining `2 * m` indices!
  have hpairs : ∀ (k : Nat) (g : Fin (2 * k) → Bool),
      xorFin (2 * k) g = xorFin k (fun j => xor (g ⟨2 * j.val, by omega⟩) (g ⟨2 * j.val + 1, by omega⟩)) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro g
      change xorFin (2 * k + 1 + 1) g = _
      rw [xorFin_last (2 * k + 1) g, xorFin_last (2 * k) (fun i => g i.castSucc)]
      rw [ih (fun i => g i.castSucc.castSucc), xorFin_last k]
      have h0 : ∀ a b c : Bool, xor (xor a b) c = xor a (xor b c) := fun a b c => by
        cases a <;> cases b <;> cases c <;> rfl
      rw [h0]; rfl
  rw [hpairs m (fun u => f (removeIdx up (removeIdx uq' u)))]
  exact xorFin_congr fun j => by
    have hjm1 : 2 * j.val < Nat.mul 2 m := by have := j.isLt; change 2 * j.val < 2 * m; omega
    have hjm2 : 2 * j.val + 1 < Nat.mul 2 m := by have := j.isLt; change 2 * j.val + 1 < 2 * m; omega
    have hL : removeIdx up (removeIdx uq' ⟨2 * j.val, hjm1⟩) = uL p q hpq j := by
      apply Fin.ext; dsimp only [removeIdx, uL, up, uq', upIdx, uq, uqIdx]
      by_cases a : 2 * j.val < 2 * q.val - 1 - 1
      · simp only [a, ↓reduceDIte]
        by_cases b : 2 * j.val < 2 * p.val
        · have b' : j.val < p.val := by omega
          simp only [b, b', ↓reduceDIte, ↓reduceIte]
        · have b' : ¬(j.val < p.val) := by omega
          have c' : j.val + 1 < q.val := by omega
          simp only [b, b', c', ↓reduceDIte, ↓reduceIte]
      · have b' : ¬(j.val < p.val) := by omega
        have c' : ¬(j.val + 1 < q.val) := by omega
        have d : ¬(2 * j.val + 1 < 2 * p.val) := by omega
        simp only [a, b', c', d, ↓reduceDIte, ↓reduceIte]
    have hR : removeIdx up (removeIdx uq' ⟨2 * j.val + 1, hjm2⟩) = uR p q hpq j := by
      apply Fin.ext; dsimp only [removeIdx, uR, uL, up, uq', upIdx, uq, uqIdx]
      by_cases a : 2 * j.val + 1 < 2 * q.val - 1 - 1
      · simp only [a, ↓reduceDIte]
        by_cases b : 2 * j.val + 1 < 2 * p.val
        · have b' : j.val < p.val := by omega
          simp only [b, b', ↓reduceDIte, ↓reduceIte]
        · have b' : ¬(j.val < p.val) := by omega
          have c' : j.val + 1 < q.val := by omega
          simp only [b, b', c', ↓reduceDIte, ↓reduceIte]
      · have b' : ¬(j.val < p.val) := by omega
        have c' : ¬(j.val + 1 < q.val) := by omega
        have d : ¬(2 * j.val + 1 + 1 < 2 * p.val) := by omega
        simp only [a, b', c', d, ↓reduceDIte, ↓reduceIte]
    rw [hL, hR]

/-- Split `sumFin (2 * r)` into `up`, `uq`, and clean pairs `(uL j, uR j)`. -/
private theorem sumFin_split_coords {r : Nat} (hr : 1 ≤ r) {p q : Fin (r + 1)} (hpq : p.val < q.val)
    (f : Fin (2 * r) → Nat) :
    sumFin (2 * r) f =
      f (upIdx p q hpq) + f (uqIdx p q hpq) +
        sumFin (r - 1) (fun j => f (uL p q hpq j) + f (uR p q hpq j)) := by
  have hrm : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨m, rfl⟩ := hrm
  let up := upIdx p q hpq
  let uq := uqIdx p q hpq
  change sumFin (2 * m + 1 + 1) f = _
  rw [sumFin_split_idx (n := 2 * m + 1) up f]
  let uq' : Fin (2 * m + 1) := ⟨uq.val - 1, by dsimp only [uq, uqIdx]; omega⟩
  have huq'_rm : removeIdx up uq' = uq := by
    apply Fin.ext; dsimp only [removeIdx, uq', up, uq, upIdx, uqIdx]
    have hnot : ¬(2 * q.val - 1 - 1 < 2 * p.val) := by omega
    simp only [hnot, ↓reduceDIte]; omega
  rw [sumFin_split_idx (n := 2 * m) uq' (fun u => f (removeIdx up u)), huq'_rm]
  have hpairs : ∀ (k : Nat) (g : Fin (2 * k) → Nat),
      sumFin (2 * k) g = sumFin k (fun j => g ⟨2 * j.val, by omega⟩ + g ⟨2 * j.val + 1, by omega⟩) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro g
      change sumFin (2 * k + 1 + 1) g = _
      simp only [sumFin]
      rw [ih (fun i => g i.castSucc.castSucc)]
      have hc : sumFin k (fun j => g (⟨2 * j.val, by omega⟩ : Fin (2 * k)).castSucc.castSucc +
            g (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)).castSucc.castSucc) =
          sumFin k (fun i => g ⟨2 * i.castSucc.val, by omega⟩ + g ⟨2 * i.castSucc.val + 1, by omega⟩) :=
        sumFin_congr fun j => rfl
      rw [hc]
      have hlast1 : g (⟨2 * k, by omega⟩ : Fin (2 * k + 1)).castSucc = g ⟨2 * k, by omega⟩ := rfl
      rw [hlast1]; omega
  rw [hpairs m (fun u => f (removeIdx up (removeIdx uq' u)))]
  have hcongr : sumFin m (fun j => f (removeIdx up (removeIdx uq' ⟨2 * j.val, by have := j.isLt; change 2 * j.val < 2 * m; omega⟩)) +
      f (removeIdx up (removeIdx uq' ⟨2 * j.val + 1, by have := j.isLt; change 2 * j.val + 1 < 2 * m; omega⟩))) =
      sumFin m (fun j => f (uL p q hpq j) + f (uR p q hpq j)) :=
    sumFin_congr fun j => by
      have hjm1 : 2 * j.val < Nat.mul 2 m := by have := j.isLt; change 2 * j.val < 2 * m; omega
      have hjm2 : 2 * j.val + 1 < Nat.mul 2 m := by have := j.isLt; change 2 * j.val + 1 < 2 * m; omega
      have hL : removeIdx up (removeIdx uq' ⟨2 * j.val, hjm1⟩) = uL p q hpq j := by
        apply Fin.ext; dsimp only [removeIdx, uL, up, uq', upIdx, uq, uqIdx]
        by_cases a : 2 * j.val < 2 * q.val - 1 - 1
        · simp only [a, ↓reduceDIte]
          by_cases b : 2 * j.val < 2 * p.val
          · have b' : j.val < p.val := by omega
            simp only [b, b', ↓reduceDIte, ↓reduceIte]
          · have b' : ¬(j.val < p.val) := by omega
            have c' : j.val + 1 < q.val := by omega
            simp only [b, b', c', ↓reduceDIte, ↓reduceIte]
        · have b' : ¬(j.val < p.val) := by omega
          have c' : ¬(j.val + 1 < q.val) := by omega
          have d : ¬(2 * j.val + 1 < 2 * p.val) := by omega
          simp only [a, b', c', d, ↓reduceDIte, ↓reduceIte]
      have hR : removeIdx up (removeIdx uq' ⟨2 * j.val + 1, hjm2⟩) = uR p q hpq j := by
        apply Fin.ext; dsimp only [removeIdx, uR, uL, up, uq', upIdx, uq, uqIdx]
        by_cases a : 2 * j.val + 1 < 2 * q.val - 1 - 1
        · simp only [a, ↓reduceDIte]
          by_cases b : 2 * j.val + 1 < 2 * p.val
          · have b' : j.val < p.val := by omega
            simp only [b, b', ↓reduceDIte, ↓reduceIte]
          · have b' : ¬(j.val < p.val) := by omega
            have c' : j.val + 1 < q.val := by omega
            simp only [b, b', c', ↓reduceDIte, ↓reduceIte]
        · have b' : ¬(j.val < p.val) := by omega
          have c' : ¬(j.val + 1 < q.val) := by omega
          have d : ¬(2 * j.val + 1 + 1 < 2 * p.val) := by omega
          simp only [a, b', c', d, ↓reduceDIte, ↓reduceIte]
      rw [hL, hR]
  rw [hcongr]; dsimp only [up, uq]
  change f (upIdx p q hpq) + (f (uqIdx p q hpq) + sumFin m (fun j => f (uL p q hpq j) + f (uR p q hpq j))) =
    f (upIdx p q hpq) + f (uqIdx p q hpq) + sumFin m (fun j => f (uL p q hpq j) + f (uR p q hpq j))
  omega

/-- **Sub-lemma 6.2 (`surplus1_case_lt_basis`):**
    Exact closed form of `pf.basisRow`, clean gate evaluations `gStar t (cgate j)`,
    and port formulas for `p` and `q` when `p < q`. -/
private theorem surplus1_case_lt_basis {r : Nat} (hr : 1 ≤ r)
    {gs : Fin (r + 1) → Signal (Vec (2 * r))}
    {α β : Fin (r + 1) → Fin (r + 1) → Bool}
    (pf : SurplusOnePortForm r gs α β)
    (hpq : pf.d1.val / 2 < pf.d2.val / 2) :
    let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
    let q : Fin (r + 1) := ⟨pf.d2.val / 2, by omega⟩
    let up := upIdx p q hpq
    let uq := uqIdx p q hpq
    let dp1 : Vec (2 * r) := fun u => if u = up then false else pf.dep1 u
    let dp2 : Vec (2 * r) := fun u => if u = uq then false else pf.dep2 u
    let c1' : Bool := xor pf.const1 (pf.dep1 up)
    let c2' : Bool := xor pf.const2 (pf.dep2 uq)
    let D1 : Vec (2 * r) → Bool := fun t =>
      xor c1' (xor (vdot dp1 t) (xorFin (r - 1) (fun j => pf.fbD1 (cgate p q hpq j) && (t (uL p q hpq j) && t (uR p q hpq j)))))
    let D2 : Vec (2 * r) → Bool := fun t =>
      xor c2' (xor (vdot dp2 t)
        (xor (pf.fbD2 p && (t up && D1 t))
          (xorFin (r - 1) (fun j => pf.fbD2 (cgate p q hpq j) && (t (uL p q hpq j) && t (uR p q hpq j))))))
    (∀ u : Fin (2 * r), (pf.basisRow u).val =
      if u.val < pf.d1.val then u.val
      else if u.val + 1 < pf.d2.val then u.val + 1
      else u.val + 2) ∧
    (pf.basisRow up).val / 2 = p.val ∧
    (pf.basisRow uq).val / 2 = q.val ∧
    (∀ j : Fin (r - 1), (pf.basisRow (uL p q hpq j)).val = 2 * (cgate p q hpq j).val ∧
      (pf.basisRow (uR p q hpq j)).val = 2 * (cgate p q hpq j).val + 1) ∧
    (∀ j : Fin (r - 1), ∀ t, pf.gStar t (cgate p q hpq j) = (t (uL p q hpq j) && t (uR p q hpq j))) ∧
    (∀ t, pf.gStar t p = (t up && D1 t)) ∧
    (∀ t, pf.gStar t q = (t uq && D2 t)) ∧
    (∀ u : Fin (2 * r), up.val ≤ u.val → dp1 u = false) ∧
    (∀ u : Fin (2 * r), uq.val ≤ u.val → dp2 u = false) := by
  let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
  let q : Fin (r + 1) := ⟨pf.d2.val / 2, by omega⟩
  have hpq' : p.val < q.val := hpq
  let up := upIdx p q hpq'
  let uq := uqIdx p q hpq'
  have hd12 : pf.d1.val < pf.d2.val := pf.hd12
  -- Closed form of `pf.basisRow`:
  have hB_closed : ∀ u : Fin (2 * r), (pf.basisRow u).val =
      if u.val < pf.d1.val then u.val
      else if u.val + 1 < pf.d2.val then u.val + 1
      else u.val + 2 := by
    let target : Nat → Nat := fun k =>
      if k < pf.d1.val then k else if k + 1 < pf.d2.val then k + 1 else k + 2
    have hge : ∀ k : Nat, (hk : k < 2 * r) → target k ≤ (pf.basisRow ⟨k, hk⟩).val := by
      intro k; induction k with
      | zero =>
        intro hk
        have hne1 : (pf.basisRow ⟨0, hk⟩).val ≠ pf.d1.val := fun e => (pf.hB_ne ⟨0, hk⟩).1 (Fin.ext e)
        have hne2 : (pf.basisRow ⟨0, hk⟩).val ≠ pf.d2.val := fun e => (pf.hB_ne ⟨0, hk⟩).2 (Fin.ext e)
        dsimp only [target]
        by_cases h1 : 0 < pf.d1.val
        · simp only [h1, ↓reduceIte]; omega
        · by_cases h2 : 1 < pf.d2.val <;> simp only [h1, h2, ↓reduceIte] <;> omega
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hlt := pf.hB_strict (⟨k, by omega⟩ : Fin (2 * r)) ⟨k + 1, hk⟩ (by dsimp only; omega)
        have hne1 : (pf.basisRow ⟨k + 1, hk⟩).val ≠ pf.d1.val := fun e => (pf.hB_ne _).1 (Fin.ext e)
        have hne2 : (pf.basisRow ⟨k + 1, hk⟩).val ≠ pf.d2.val := fun e => (pf.hB_ne _).2 (Fin.ext e)
        dsimp only [target] at hprev ⊢
        by_cases a1 : k < pf.d1.val <;> by_cases a2 : k + 1 < pf.d2.val <;>
          by_cases b1 : k + 1 < pf.d1.val <;> by_cases b2 : k + 1 + 1 < pf.d2.val <;>
          simp only [a1, a2, b1, b2, ↓reduceIte] at hprev ⊢ <;> omega
    have hle : ∀ k : Nat, (hk : k < 2 * r) → (pf.basisRow ⟨2 * r - 1 - k, by omega⟩).val ≤ target (2 * r - 1 - k) := by
      intro k; induction k with
      | zero =>
        intro hk
        have hd2_lt := pf.d2.isLt
        have hlt_max := (pf.basisRow ⟨2 * r - 1 - 0, by omega⟩).isLt
        have hne1 : (pf.basisRow ⟨2 * r - 1 - 0, by omega⟩).val ≠ pf.d1.val := fun e => (pf.hB_ne _).1 (Fin.ext e)
        have hne2 : (pf.basisRow ⟨2 * r - 1 - 0, by omega⟩).val ≠ pf.d2.val := fun e => (pf.hB_ne _).2 (Fin.ext e)
        dsimp only [target]
        by_cases h1 : 2 * r - 1 - 0 < pf.d1.val
        · simp only [h1, ↓reduceIte]; omega
        · by_cases h2 : 2 * r - 1 - 0 + 1 < pf.d2.val <;> simp only [h1, h2, ↓reduceIte] <;> omega
      | succ k ih =>
        intro hk
        have hd2_lt := pf.d2.isLt
        have hnext := ih (by omega)
        have hlt := pf.hB_strict (⟨2 * r - 1 - (k + 1), by omega⟩ : Fin (2 * r)) ⟨2 * r - 1 - k, by omega⟩ (by dsimp only; omega)
        have hne1 : (pf.basisRow ⟨2 * r - 1 - (k + 1), by omega⟩).val ≠ pf.d1.val := fun e => (pf.hB_ne _).1 (Fin.ext e)
        have hne2 : (pf.basisRow ⟨2 * r - 1 - (k + 1), by omega⟩).val ≠ pf.d2.val := fun e => (pf.hB_ne _).2 (Fin.ext e)
        dsimp only [target] at hnext ⊢
        by_cases a1 : 2 * r - 1 - k < pf.d1.val <;> by_cases a2 : 2 * r - 1 - k + 1 < pf.d2.val <;>
          by_cases b1 : 2 * r - 1 - (k + 1) < pf.d1.val <;> by_cases b2 : 2 * r - 1 - (k + 1) + 1 < pf.d2.val <;>
          simp only [a1, a2, b1, b2, ↓reduceIte] at hnext ⊢ <;> omega
    intro u
    have hu_lt := u.isLt
    have h1 := hge u.val hu_lt
    have h2 := hle (2 * r - 1 - u.val) (by omega)
    have hu_eq : (⟨2 * r - 1 - (2 * r - 1 - u.val), by omega⟩ : Fin (2 * r)) = u := Fin.ext (by dsimp only; omega)
    have hval_eq : 2 * r - 1 - (2 * r - 1 - u.val) = u.val := by omega
    rw [hu_eq, hval_eq] at h2
    have hu_eq2 : (⟨u.val, hu_lt⟩ : Fin (2 * r)) = u := rfl
    rw [hu_eq2] at h1
    exact Nat.le_antisymm h2 h1
  have hB_up : (pf.basisRow up).val / 2 = p.val := by
    rw [hB_closed up]; dsimp only [up, upIdx, p]
    by_cases h1 : 2 * (pf.d1.val / 2) < pf.d1.val
    · simp only [h1, ↓reduceIte]; omega
    · have h2 : 2 * (pf.d1.val / 2) + 1 < pf.d2.val := by omega
      simp only [h1, h2, ↓reduceIte]; omega
  have hB_uq : (pf.basisRow uq).val / 2 = q.val := by
    rw [hB_closed uq]; dsimp only [uq, uqIdx, q]
    have h1 : ¬(2 * (pf.d2.val / 2) - 1 < pf.d1.val) := by omega
    by_cases h2 : 2 * (pf.d2.val / 2) - 1 + 1 < pf.d2.val
    · simp only [h1, h2, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte]; omega
  have hB_clean : ∀ j : Fin (r - 1),
      (pf.basisRow (uL p q hpq' j)).val = 2 * (cgate p q hpq' j).val ∧
      (pf.basisRow (uR p q hpq' j)).val = 2 * (cgate p q hpq' j).val + 1 := by
    intro j
    constructor
    · rw [hB_closed (uL p q hpq' j)]; dsimp only [uL, cgate]
      by_cases a1 : j.val < p.val
      · have h1 : 2 * j.val < pf.d1.val := by dsimp only [p] at a1; omega
        simp only [a1, h1, ↓reduceIte]
      · by_cases a2 : j.val + 1 < q.val
        · have h1 : ¬(2 * j.val + 1 < pf.d1.val) := by dsimp only [p] at a1; omega
          have h2 : 2 * j.val + 1 + 1 < pf.d2.val := by dsimp only [q] at a2; omega
          simp only [a1, a2, h1, h2, ↓reduceIte]; omega
        · have h1 : ¬(2 * j.val + 2 < pf.d1.val) := by dsimp only [p] at a1; omega
          have h2 : ¬(2 * j.val + 2 + 1 < pf.d2.val) := by dsimp only [q] at a2; omega
          simp only [a1, a2, h1, h2, ↓reduceIte]; omega
    · rw [hB_closed (uR p q hpq' j)]; dsimp only [uR, uL, cgate]
      by_cases a1 : j.val < p.val
      · have h1 : 2 * j.val + 1 < pf.d1.val := by dsimp only [p] at a1; omega
        simp only [a1, h1, ↓reduceIte]
      · by_cases a2 : j.val + 1 < q.val
        · have h1 : ¬(2 * j.val + 1 + 1 < pf.d1.val) := by dsimp only [p] at a1; omega
          have h2 : 2 * j.val + 1 + 1 + 1 < pf.d2.val := by dsimp only [q] at a2; omega
          simp only [a1, a2, h1, h2, ↓reduceIte]; omega
        · have h1 : ¬(2 * j.val + 2 + 1 < pf.d1.val) := by dsimp only [p] at a1; omega
          have h2 : ¬(2 * j.val + 2 + 1 + 1 < pf.d2.val) := by dsimp only [q] at a2; omega
          simp only [a1, a2, h1, h2, ↓reduceIte]; omega
  have hgStar_clean : ∀ j : Fin (r - 1), ∀ t,
      pf.gStar t (cgate p q hpq' j) = (t (uL p q hpq' j) && t (uR p q hpq' j)) := fun j t =>
    pf.hport_clean (cgate p q hpq' j) (uL p q hpq' j) (uR p q hpq' j) (hB_clean j).1 (hB_clean j).2 t
  have hgStar_p : ∀ t, pf.gStar t p =
      (t up && xor (xor pf.const1 (pf.dep1 up))
        (xor (vdot (fun u => if u = up then false else pf.dep1 u) t)
          (xorFin (r - 1) (fun j => pf.fbD1 (cgate p q hpq' j) && (t (uL p q hpq' j) && t (uR p q hpq' j)))))) := by
    intro t
    have h := pf.hport_lt_p hpq up hB_up t
    rw [h]; congr 3
    rw [xorFin_split_pq hr hpq' (fun j => pf.fbD1 j && pf.gStar t j)]
    have h0p : pf.fbD1 p = false := pf.hfbD1_tri p (by dsimp only [p]; omega)
    have h0q : pf.fbD1 q = false := pf.hfbD1_tri q (by dsimp only [q]; omega)
    rw [h0p, h0q, Bool.false_and, Bool.false_and, Bool.false_xor, Bool.false_xor]
    exact xorFin_congr fun j => by rw [hgStar_clean j t]
  have hgStar_q : ∀ t, pf.gStar t q =
      (t uq && xor (xor pf.const2 (pf.dep2 uq))
        (xor (vdot (fun u => if u = uq then false else pf.dep2 u) t)
          (xor (pf.fbD2 p && (t up && xor (xor pf.const1 (pf.dep1 up))
              (xor (vdot (fun u => if u = up then false else pf.dep1 u) t)
                (xorFin (r - 1) (fun j => pf.fbD1 (cgate p q hpq' j) && (t (uL p q hpq' j) && t (uR p q hpq' j)))))))
            (xorFin (r - 1) (fun j => pf.fbD2 (cgate p q hpq' j) && (t (uL p q hpq' j) && t (uR p q hpq' j))))))) := by
    intro t
    have h := pf.hport_lt_q hpq uq hB_uq t
    rw [h]; congr 3
    rw [xorFin_split_pq hr hpq' (fun j => pf.fbD2 j && pf.gStar t j)]
    have h0q : pf.fbD2 q = false := pf.hfbD2_tri q (by dsimp only [q]; omega)
    rw [h0q, Bool.false_and, Bool.false_xor, hgStar_p t]
    congr 1
    exact xorFin_congr fun j => by rw [hgStar_clean j t]
  have hdp1_hi : ∀ u : Fin (2 * r), up.val ≤ u.val → (if u = up then false else pf.dep1 u) = false := by
    intro u hu
    by_cases h : u = up
    · simp [h]
    · simp only [h, ↓reduceIte]
      cases hd : pf.dep1 u
      · rfl
      · exfalso
        have hlt := pf.hdep1_lt u hd
        rw [hB_closed u] at hlt
        have hu_gt : up.val < u.val := by have : u.val ≠ up.val := fun e => h (Fin.ext e); omega
        dsimp only [up, upIdx, p] at hu_gt
        by_cases a1 : u.val < pf.d1.val
        · simp only [a1, ↓reduceIte] at hlt; omega
        · by_cases a2 : u.val + 1 < pf.d2.val <;> simp only [a1, a2, ↓reduceIte] at hlt <;> omega
  have hdp2_hi : ∀ u : Fin (2 * r), uq.val ≤ u.val → (if u = uq then false else pf.dep2 u) = false := by
    intro u hu
    by_cases h : u = uq
    · simp [h]
    · simp only [h, ↓reduceIte]
      cases hd : pf.dep2 u
      · rfl
      · exfalso
        have hlt := pf.hdep2_lt u hd
        rw [hB_closed u] at hlt
        have hu_gt : uq.val < u.val := by have : u.val ≠ uq.val := fun e => h (Fin.ext e); omega
        dsimp only [uq, uqIdx, q] at hu_gt
        by_cases a1 : u.val < pf.d1.val
        · simp only [a1, ↓reduceIte] at hlt; omega
        · by_cases a2 : u.val + 1 < pf.d2.val <;> simp only [a1, a2, ↓reduceIte] at hlt <;> omega
  exact ⟨hB_closed, hB_up, hB_uq, hB_clean, hgStar_clean, hgStar_p, hgStar_q, hdp1_hi, hdp2_hi⟩

/-- **Sub-lemma 6.3a (`surplus1_case_lt_E0`):**
    Clean-block `E_0` orthogonalities (`hdeg2_E0`, `hdeg3_E0`, `hdeg4_E0`) for Case 2 (`p < q`). -/
private theorem surplus1_case_lt_E0 {r : Nat} (hr : 1 ≤ r)
    {gs : Fin (r + 1) → Signal (Vec (2 * r))}
    {α β : Fin (r + 1) → Fin (r + 1) → Bool}
    {h0 : Vec (2 * r) → Bool} (hq0 : IsQuadratic h0)
    {c0 : Bool} {a0 : Vec (2 * r)} {γ : Fin (r + 1) → Bool}
    (hh0_eq : h0 = fun x => xor c0 (xor (vdot a0 x) (xorFin (r + 1) (fun i => γ i && gs i x))))
    (pf : SurplusOnePortForm r gs α β)
    (hpq : pf.d1.val / 2 < pf.d2.val / 2) :
    let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
    let q : Fin (r + 1) := ⟨pf.d2.val / 2, by omega⟩
    (∀ (j k : Fin (r - 1)), j ≠ k →
      polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uL p q hpq k))) = false ∧
      polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uR p q hpq k))) = false ∧
      polar h0 (pf.A (vbasis (uR p q hpq j))) (pf.A (vbasis (uL p q hpq k))) = false ∧
      polar h0 (pf.A (vbasis (uR p q hpq j))) (pf.A (vbasis (uR p q hpq k))) = false) ∧
    (∀ (j k : Fin (r - 1)), j ≠ k →
      polar h0 (pf.N (cgate p q hpq j)) (pf.A (vbasis (uL p q hpq k))) = false ∧
      polar h0 (pf.N (cgate p q hpq j)) (pf.A (vbasis (uR p q hpq k))) = false) := by
  let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
  let q : Fin (r + 1) := ⟨pf.d2.val / 2, by omega⟩
  have hpq : p.val < q.val := hpq
  let up := upIdx p q hpq
  let uq := uqIdx p q hpq
  have huL_up : ∀ j, uL p q hpq j ≠ up := uL_ne_up hpq
  have huR_up : ∀ j, uR p q hpq j ≠ up := uR_ne_up hpq
  have huL_uq : ∀ j, uL p q hpq j ≠ uq := uL_ne_uq hpq
  have huR_uq : ∀ j, uR p q hpq j ≠ uq := uR_ne_uq hpq
  obtain ⟨_, _, _, _, hgStar_clean, hgStar_p, hgStar_q, _, _⟩ :=
    surplus1_case_lt_basis hr pf hpq
  have hA0 : pf.A vzero = vzero := by
    have h := pf.hA_lin vzero vzero; rw [vxor_self] at h
    funext i; have hi := congrFun h i; simp only [vxor] at hi
    cases hm : pf.A vzero i
    · rfl
    · simp [hm] at hi
  have hh0_Ψ : ∀ t, h0 (pf.Ψ t) =
      xor c0 (xor (vdot a0 (pf.Ψ t))
        (xor (γ p && pf.gStar t p)
          (xor (γ q && pf.gStar t q)
            (xorFin (r - 1) (fun j => γ (cgate p q hpq j) && (t (uL p q hpq j) && t (uR p q hpq j))))))) := by
    intro t; rw [hh0_eq]; dsimp only; congr 2
    rw [xorFin_split_pq hr hpq (fun i => γ i && gs i (pf.Ψ t))]
    rw [pf.hgs_star t p, pf.hgs_star t q]
    congr 2
    exact xorFin_congr fun j => by rw [pf.hgs_star t (cgate p q hpq j), hgStar_clean j t]
  have hΨ_split : ∀ t, pf.Ψ t =
      vxor pf.x0 (vxor (pf.A t)
        (vxor (vscale (pf.gStar t p) (pf.N p))
          (vxor (vscale (pf.gStar t q) (pf.N q))
            (vxorFin (r - 1) (fun j => vscale (t (uL p q hpq j) && t (uR p q hpq j)) (pf.N (cgate p q hpq j))))))) := by
    intro t; rw [pf.hΨ_def t]; congr 2; funext i
    simp only [vxor, vxorFin]
    rw [xorFin_split_pq hr hpq (fun j => vscale (pf.gStar t j) (pf.N j) i)]
    congr 2
    exact xorFin_congr fun j => by rw [hgStar_clean j t]
  -- Helper: `pf.Ψ vzero = pf.x0`!
  have hΨ_zero : pf.Ψ vzero = pf.x0 := by
    rw [hΨ_split vzero, hA0, hgStar_p vzero, hgStar_q vzero]
    simp only [vzero, Bool.false_and, vscale_false, vxor_zero_left]
    have hz : vxorFin (r - 1) (fun _ => (vzero : Vec (2 * r))) = vzero := funext fun i => by
      simp only [vxorFin, vzero]; exact xorFin_zero (r - 1)
    rw [hz, vxor_zero_right]
  -- **STEP 1: `E_0` Clean-Block Orthogonality (`hdeg2_E0`, `hdeg3_E0`, `hdeg4_E0`)!**
  -- Helper for evaluating `h0(pf.Ψ t)` on `E_0 = {t | t up = false ∧ t uq = false}`!
  have hΨ_E0 : ∀ t, t up = false → t uq = false →
      pf.Ψ t = vxor pf.x0 (vxor (pf.A t)
        (vxorFin (r - 1) (fun j => vscale (t (uL p q hpq j) && t (uR p q hpq j)) (pf.N (cgate p q hpq j))))) := by
    intro t htp htq; rw [hΨ_split t, hgStar_p t, hgStar_q t, htp, htq]
    simp [vscale_false, vxor_zero_left]
  have hh0_E0 : ∀ t, t up = false → t uq = false →
      h0 (pf.Ψ t) = xor c0 (xor (vdot a0 (pf.Ψ t))
        (xorFin (r - 1) (fun j => γ (cgate p q hpq j) && (t (uL p q hpq j) && t (uR p q hpq j))))) := by
    intro t htp htq; rw [hh0_Ψ t, hgStar_p t, hgStar_q t, htp, htq]; simp
  have hdeg2_pair : ∀ (a b : Fin (2 * r)),
      a ≠ up → a ≠ uq → b ≠ up → b ≠ uq →
      (∀ j : Fin (r - 1), ¬((a = uL p q hpq j ∧ b = uR p q hpq j) ∨ (a = uR p q hpq j ∧ b = uL p q hpq j))) →
      polar h0 (pf.A (vbasis a)) (pf.A (vbasis b)) = false := by
    intro a b ha_p ha_q hb_p hb_q hdiff
    let tOf (u v : Bool) : Vec (2 * r) := vxor (vscale u (vbasis a)) (vscale v (vbasis b))
    have ht_zero : ∀ u v (j : Fin (r - 1)), (tOf u v (uL p q hpq j) && tOf u v (uR p q hpq j)) = false := by
      intro u v j
      have hnot := hdiff j
      by_cases h1 : a = uL p q hpq j
      · have h2 : b ≠ uR p q hpq j := fun e => hnot (Or.inl ⟨h1, e⟩)
        have h3 : a ≠ uR p q hpq j := by rw [h1]; exact uL_ne_uR_any hpq j j
        simp [tOf, vxor, vscale, vbasis, h2, h3]
      · by_cases h2 : a = uR p q hpq j
        · have h3 : b ≠ uL p q hpq j := fun e => hnot (Or.inr ⟨h2, e⟩)
          simp [tOf, vxor, vscale, vbasis, h1, h3]
        · by_cases h3 : b = uL p q hpq j
          · have h4 : b ≠ uR p q hpq j := by rw [h3]; exact uL_ne_uR_any hpq j j
            simp [tOf, vxor, vscale, vbasis, h2, h4]
          · simp [tOf, vxor, vscale, vbasis, h1, h3]
    have hΨ_uv : ∀ u v, pf.Ψ (tOf u v) = vxor pf.x0 (vxor (vscale u (pf.A (vbasis a))) (vscale v (pf.A (vbasis b)))) := by
      intro u v
      have htp : tOf u v up = false := by simp [tOf, vxor, vscale, vbasis, ha_p, hb_p]
      have htq : tOf u v uq = false := by simp [tOf, vxor, vscale, vbasis, ha_q, hb_q]
      rw [hΨ_E0 (tOf u v) htp htq]
      have hz : vxorFin (r - 1) (fun j => vscale (tOf u v (uL p q hpq j) && tOf u v (uR p q hpq j)) (pf.N (cgate p q hpq j))) = vzero :=
        funext fun i => by
          simp only [vxorFin, vzero]
          rw [xorFin_congr (g := fun _ => false) fun j => by rw [ht_zero u v j]; rfl]
          exact xorFin_zero (r - 1)
      rw [hz, vxor_zero_right, pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0]
    have hF_aff : ∀ u v, h0 (pf.Ψ (tOf u v)) =
        xor c0 (vdot a0 (vxor pf.x0 (vxor (vscale u (pf.A (vbasis a))) (vscale v (pf.A (vbasis b)))))) := by
      intro u v
      have htp : tOf u v up = false := by simp [tOf, vxor, vscale, vbasis, ha_p, hb_p]
      have htq : tOf u v uq = false := by simp [tOf, vxor, vscale, vbasis, ha_q, hb_q]
      rw [hh0_E0 (tOf u v) htp htq, hΨ_uv u v]
      rw [xorFin_congr (g := fun _ => false) fun j => by rw [ht_zero u v j, Bool.and_false]]
      rw [xorFin_zero (r - 1), Bool.xor_false]
    have h2 := quad_2deriv hq0 pf.x0 (pf.A (vbasis a)) (pf.A (vbasis b))
    have h00 : h0 pf.x0 = h0 (pf.Ψ (tOf false false)) := by rw [hΨ_uv]; simp [vscale_false, vxor_zero_right]
    have h10 : h0 (vxor pf.x0 (pf.A (vbasis a))) = h0 (pf.Ψ (tOf true false)) := by rw [hΨ_uv]; simp [vscale_true, vscale_false, vxor_zero_right]
    have h01 : h0 (vxor pf.x0 (pf.A (vbasis b))) = h0 (pf.Ψ (tOf false true)) := by rw [hΨ_uv]; simp [vscale_true, vscale_false, vxor_zero_left]
    have h11 : h0 (vxor pf.x0 (vxor (pf.A (vbasis a)) (pf.A (vbasis b)))) = h0 (pf.Ψ (tOf true true)) := by rw [hΨ_uv]; simp [vscale_true]
    rw [← h2, h00, h10, h01, h11, hF_aff false false, hF_aff true false, hF_aff false true, hF_aff true true]
    simp only [vscale_false, vscale_true, vxor_zero_left, vxor_zero_right, vdot_xor_right]
    generalize c0 = vc; generalize vdot a0 pf.x0 = vx; generalize vdot a0 (pf.A (vbasis a)) = va; generalize vdot a0 (pf.A (vbasis b)) = vb
    cases vc <;> cases vx <;> cases va <;> cases vb <;> rfl
  have hdeg2_E0 : ∀ (j k : Fin (r - 1)), j ≠ k →
      polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uL p q hpq k))) = false ∧
      polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uR p q hpq k))) = false ∧
      polar h0 (pf.A (vbasis (uR p q hpq j))) (pf.A (vbasis (uL p q hpq k))) = false ∧
      polar h0 (pf.A (vbasis (uR p q hpq j))) (pf.A (vbasis (uR p q hpq k))) = false := by
    intro j k hjk
    refine ⟨hdeg2_pair _ _ (uL_ne_up hpq j) (uL_ne_uq hpq j) (uL_ne_up hpq k) (uL_ne_uq hpq k) fun m hm => ?_,
            hdeg2_pair _ _ (uL_ne_up hpq j) (uL_ne_uq hpq j) (uR_ne_up hpq k) (uR_ne_uq hpq k) fun m hm => ?_,
            hdeg2_pair _ _ (uR_ne_up hpq j) (uR_ne_uq hpq j) (uL_ne_up hpq k) (uL_ne_uq hpq k) fun m hm => ?_,
            hdeg2_pair _ _ (uR_ne_up hpq j) (uR_ne_uq hpq j) (uR_ne_up hpq k) (uR_ne_uq hpq k) fun m hm => ?_⟩
    · rcases hm with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact uL_ne_uR_any hpq k m h2
      · exact uL_ne_uR_any hpq j m h1
    · rcases hm with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact hjk ((uL_inj hpq h1).trans (uR_inj hpq h2).symm)
      · exact uL_ne_uR_any hpq j m h1
    · rcases hm with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact uL_ne_uR_any hpq m j h1.symm
      · exact hjk ((uR_inj hpq h1).trans (uL_inj hpq h2).symm)
    · rcases hm with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact uL_ne_uR_any hpq m j h1.symm
      · exact uL_ne_uR_any hpq m k h2.symm
  -- Helper: `hdeg3_E0` via `quad_3deriv` on `t = u e_{uL j} ⊕ v e_{uR j} ⊕ w e_m`!
  have hdeg3_coord : ∀ (j : Fin (r - 1)) (m : Fin (2 * r)),
      m ≠ up → m ≠ uq → m ≠ uL p q hpq j → m ≠ uR p q hpq j →
      polar h0 (pf.N (cgate p q hpq j)) (pf.A (vbasis m)) = false := by
    intro j m hm_p hm_q hm_L hm_R
    let tOf (u v w : Bool) : Vec (2 * r) :=
      vxor (vscale u (vbasis (uL p q hpq j))) (vxor (vscale v (vbasis (uR p q hpq j))) (vscale w (vbasis m)))
    have ht_gate : ∀ u v w (i : Fin (r - 1)),
        (tOf u v w (uL p q hpq i) && tOf u v w (uR p q hpq i)) = if i = j then (u && v) else false := by
      intro u v w i
      by_cases hij : i = j
      · subst hij
        have hLR : uL p q hpq i ≠ uR p q hpq i := uL_ne_uR_any hpq i i
        simp [tOf, vxor, vscale, vbasis, hLR, hLR.symm, hm_L, hm_R]
      · simp only [hij, ↓reduceIte]
        have h1 : uL p q hpq j ≠ uL p q hpq i := fun e => hij (uL_inj hpq e).symm
        have h2 : uL p q hpq j ≠ uR p q hpq i := uL_ne_uR_any hpq j i
        have h3 : uR p q hpq j ≠ uL p q hpq i := (uL_ne_uR_any hpq i j).symm
        have h4 : uR p q hpq j ≠ uR p q hpq i := fun e => hij (uR_inj hpq e).symm
        by_cases h5 : m = uL p q hpq i
        · have h6 : m ≠ uR p q hpq i := by rw [h5]; exact uL_ne_uR_any hpq i i
          simp [tOf, vxor, vscale, vbasis, h2, h4, h6]
        · simp [tOf, vxor, vscale, vbasis, h1, h3, h5]
    have hΨ_uvw : ∀ u v w, pf.Ψ (tOf u v w) =
        vxor (pf.Ψ (tOf u v false)) (vscale w (pf.A (vbasis m))) := by
      intro u v w
      have htp : ∀ w', tOf u v w' up = false := fun w' => by
        simp [tOf, vxor, vscale, vbasis, huL_up j, huR_up j, hm_p]
      have htq : ∀ w', tOf u v w' uq = false := fun w' => by
        simp [tOf, vxor, vscale, vbasis, huL_uq j, huR_uq j, hm_q]
      rw [hΨ_E0 (tOf u v w) (htp w) (htq w), hΨ_E0 (tOf u v false) (htp false) (htq false)]
      have hxf : vxorFin (r - 1) (fun i => vscale (tOf u v w (uL p q hpq i) && tOf u v w (uR p q hpq i)) (pf.N (cgate p q hpq i))) =
          vxorFin (r - 1) (fun i => vscale (tOf u v false (uL p q hpq i) && tOf u v false (uR p q hpq i)) (pf.N (cgate p q hpq i))) :=
        funext fun s => by simp only [vxorFin]; exact xorFin_congr fun i => by rw [ht_gate u v w i, ht_gate u v false i]
      rw [hxf]
      have hA_w : pf.A (tOf u v w) = vxor (pf.A (tOf u v false)) (vscale w (pf.A (vbasis m))) := by
        have ht_w : tOf u v w = vxor (tOf u v false) (vscale w (vbasis m)) := funext fun s => by
          simp only [tOf, vxor, vscale, Bool.false_and, Bool.xor_false]
          cases (u && vbasis (uL p q hpq j) s) <;> cases (v && vbasis (uR p q hpq j) s) <;> cases (w && vbasis m s) <;> rfl
        rw [ht_w, pf.hA_lin, lin_vscale pf.A hA0]
      rw [hA_w]
      funext s; simp only [vxor]
      generalize pf.x0 s = a; generalize pf.A (tOf u v false) s = b
      generalize vscale w (pf.A (vbasis m)) s = c
      generalize vxorFin (r - 1) (fun i => vscale (tOf u v false (uL p q hpq i) && tOf u v false (uR p q hpq i)) (pf.N (cgate p q hpq i))) s = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    -- Flipping `w` changes `h0 (pf.Ψ (tOf u v w))` by a CONSTANT `vdot a0 (pf.A (vbasis m))`!
    have hdiff_const : ∀ u v, xor (h0 (pf.Ψ (tOf u v true))) (h0 (pf.Ψ (tOf u v false))) =
        vdot a0 (pf.A (vbasis m)) := by
      intro u v
      have htp : ∀ w', tOf u v w' up = false := fun w' => by
        simp [tOf, vxor, vscale, vbasis, huL_up j, huR_up j, hm_p]
      have htq : ∀ w', tOf u v w' uq = false := fun w' => by
        simp [tOf, vxor, vscale, vbasis, huL_uq j, huR_uq j, hm_q]
      rw [hh0_E0 (tOf u v true) (htp true) (htq true), hh0_E0 (tOf u v false) (htp false) (htq false)]
      rw [hΨ_uvw u v true, vscale_true, vdot_xor_right]
      have hxf : xorFin (r - 1) (fun i => γ (cgate p q hpq i) && (tOf u v true (uL p q hpq i) && tOf u v true (uR p q hpq i))) =
          xorFin (r - 1) (fun i => γ (cgate p q hpq i) && (tOf u v false (uL p q hpq i) && tOf u v false (uR p q hpq i))) :=
        xorFin_congr fun i => by rw [ht_gate u v true i, ht_gate u v false i]
      rw [hxf]
      generalize c0 = a; generalize vdot a0 (pf.Ψ (tOf u v false)) = b; generalize vdot a0 (pf.A (vbasis m)) = c
      generalize xorFin (r - 1) (fun i => γ (cgate p q hpq i) && (tOf u v false (uL p q hpq i) && tOf u v false (uR p q hpq i))) = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    -- Now express `h0(Ψ(u, v, true)) ^^ h0(Ψ(u, v, false))` via `polar h0` and take the `(u, v)` 2nd deriv!
    have hpol_uv : ∀ u v, xor (h0 (pf.Ψ (tOf u v true))) (h0 (pf.Ψ (tOf u v false))) =
        xor (xor (h0 (pf.A (vbasis m))) (h0 vzero)) (polar h0 (pf.Ψ (tOf u v false)) (pf.A (vbasis m))) := by
      intro u v
      rw [hΨ_uvw u v true, vscale_true]
      dsimp only [polar]
      generalize h0 (vxor (pf.Ψ (tOf u v false)) (pf.A (vbasis m))) = a
      generalize h0 (pf.Ψ (tOf u v false)) = b
      generalize h0 (pf.A (vbasis m)) = c
      generalize h0 vzero = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    have hΨ_uv0 : ∀ u v, pf.Ψ (tOf u v false) =
        vxor pf.x0 (vxor (vscale u (pf.A (vbasis (uL p q hpq j))))
          (vxor (vscale v (pf.A (vbasis (uR p q hpq j))))
            (vscale (u && v) (pf.N (cgate p q hpq j))))) := by
      intro u v
      have htp : tOf u v false up = false := by simp [tOf, vxor, vscale, vbasis, huL_up j, huR_up j]
      have htq : tOf u v false uq = false := by simp [tOf, vxor, vscale, vbasis, huL_uq j, huR_uq j]
      rw [hΨ_E0 (tOf u v false) htp htq]
      have hxf : vxorFin (r - 1) (fun i => vscale (tOf u v false (uL p q hpq i) && tOf u v false (uR p q hpq i)) (pf.N (cgate p q hpq i))) =
          vscale (u && v) (pf.N (cgate p q hpq j)) := funext fun s => by
        simp only [vxorFin]
        rw [xorFin_single j _ (fun i hi => by rw [ht_gate u v false i]; simp [hi, vscale_false, vzero])]
        rw [ht_gate u v false j]; simp
      rw [hxf]
      have hA_eq : pf.A (tOf u v false) = vxor (vscale u (pf.A (vbasis (uL p q hpq j)))) (vscale v (pf.A (vbasis (uR p q hpq j)))) := by
        have ht0 : tOf u v false = vxor (vscale u (vbasis (uL p q hpq j))) (vscale v (vbasis (uR p q hpq j))) := by
          simp [tOf, vscale_false, vxor_zero_right]
        rw [ht0, pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0]
      rw [hA_eq, vxor_assoc]
    have hsum4 : xor (xor (polar h0 (pf.Ψ (tOf false false false)) (pf.A (vbasis m)))
                          (polar h0 (pf.Ψ (tOf true false false)) (pf.A (vbasis m))))
                     (xor (polar h0 (pf.Ψ (tOf false true false)) (pf.A (vbasis m)))
                          (polar h0 (pf.Ψ (tOf true true false)) (pf.A (vbasis m)))) = false := by
      have h00 := hdiff_const false false; rw [hpol_uv] at h00
      have h10 := hdiff_const true false; rw [hpol_uv] at h10
      have h01 := hdiff_const false true; rw [hpol_uv] at h01
      have h11 := hdiff_const true true; rw [hpol_uv] at h11
      generalize xor (h0 (pf.A (vbasis m))) (h0 vzero) = K at h00 h10 h01 h11
      generalize vdot a0 (pf.A (vbasis m)) = C at h00 h10 h01 h11
      generalize polar h0 (pf.Ψ (tOf false false false)) (pf.A (vbasis m)) = p00 at h00 ⊢
      generalize polar h0 (pf.Ψ (tOf true false false)) (pf.A (vbasis m)) = p10 at h10 ⊢
      generalize polar h0 (pf.Ψ (tOf false true false)) (pf.A (vbasis m)) = p01 at h01 ⊢
      generalize polar h0 (pf.Ψ (tOf true true false)) (pf.A (vbasis m)) = p11 at h11 ⊢
      cases K <;> cases C <;> cases p00 <;> cases p10 <;> cases p01 <;> cases p11 <;> simp at h00 h10 h01 h11 ⊢
    rw [hΨ_uv0 false false, hΨ_uv0 true false, hΨ_uv0 false true, hΨ_uv0 true true] at hsum4
    simp only [Bool.false_and, Bool.true_and, vscale_false, vscale_true, vxor_zero_left, vxor_zero_right,
      hq0.polar_linear_left] at hsum4
    generalize polar h0 pf.x0 (pf.A (vbasis m)) = v0 at hsum4
    generalize polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis m)) = v1 at hsum4
    generalize polar h0 (pf.A (vbasis (uR p q hpq j))) (pf.A (vbasis m)) = v2 at hsum4
    generalize polar h0 (pf.N (cgate p q hpq j)) (pf.A (vbasis m)) = v3 at hsum4 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> simp at hsum4 ⊢
  have hdeg3_E0 : ∀ (j k : Fin (r - 1)), j ≠ k →
      polar h0 (pf.N (cgate p q hpq j)) (pf.A (vbasis (uL p q hpq k))) = false ∧
      polar h0 (pf.N (cgate p q hpq j)) (pf.A (vbasis (uR p q hpq k))) = false := fun j k hjk =>
    ⟨hdeg3_coord j (uL p q hpq k) (uL_ne_up hpq k) (uL_ne_uq hpq k) (fun e => hjk (uL_inj hpq e).symm) (uL_ne_uR_any hpq k j),
     hdeg3_coord j (uR p q hpq k) (uR_ne_up hpq k) (uR_ne_uq hpq k) (uL_ne_uR_any hpq j k).symm (fun e => hjk (uR_inj hpq e).symm)⟩
  exact ⟨hdeg2_E0, hdeg3_E0⟩

/-- **Sub-lemma 6.3a' (`surplus1_case_lt_deg4`):**
    Distinct clean feedbacks are `h0`-orthogonal (`polar h0 (Nc j) (Nc k) = false` for `j ≠ k`). -/
private theorem surplus1_case_lt_deg4 {r : Nat} (hr : 1 ≤ r)
    {gs : Fin (r + 1) → Signal (Vec (2 * r))}
    {α β : Fin (r + 1) → Fin (r + 1) → Bool}
    {h0 : Vec (2 * r) → Bool} (hq0 : IsQuadratic h0)
    {c0 : Bool} {a0 : Vec (2 * r)} {γ : Fin (r + 1) → Bool}
    (hh0_eq : h0 = fun x => xor c0 (xor (vdot a0 x) (xorFin (r + 1) (fun i => γ i && gs i x))))
    (pf : SurplusOnePortForm r gs α β)
    (hpq : pf.d1.val / 2 < pf.d2.val / 2) :
    let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
    let q : Fin (r + 1) := ⟨pf.d2.val / 2, by omega⟩
    ∀ (j k : Fin (r - 1)), j ≠ k →
      polar h0 (pf.N (cgate p q hpq j)) (pf.N (cgate p q hpq k)) = false := by
  let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
  let q : Fin (r + 1) := ⟨pf.d2.val / 2, by omega⟩
  have hpq : p.val < q.val := hpq
  let up := upIdx p q hpq
  let uq := uqIdx p q hpq
  have huL_up : ∀ j, uL p q hpq j ≠ up := uL_ne_up hpq
  have huR_up : ∀ j, uR p q hpq j ≠ up := uR_ne_up hpq
  have huL_uq : ∀ j, uL p q hpq j ≠ uq := uL_ne_uq hpq
  have huR_uq : ∀ j, uR p q hpq j ≠ uq := uR_ne_uq hpq
  obtain ⟨_, _, _, _, hgStar_clean, hgStar_p, hgStar_q, _, _⟩ :=
    surplus1_case_lt_basis hr pf hpq
  have hA0 : pf.A vzero = vzero := by
    have h := pf.hA_lin vzero vzero; rw [vxor_self] at h
    funext i; have hi := congrFun h i; simp only [vxor] at hi
    cases hm : pf.A vzero i
    · rfl
    · simp [hm] at hi
  have hΨ_E0 : ∀ t, t up = false → t uq = false →
      pf.Ψ t = vxor pf.x0 (vxor (pf.A t)
        (vxorFin (r - 1) (fun j => vscale (t (uL p q hpq j) && t (uR p q hpq j)) (pf.N (cgate p q hpq j))))) := by
    intro t htp htq
    rw [pf.hΨ_def t]; congr 2; funext i; simp only [vxorFin]
    rw [xorFin_split_pq hr hpq (fun j => vscale (pf.gStar t j) (pf.N j) i), hgStar_p t, hgStar_q t, htp, htq]
    simp only [Bool.false_and, vscale_false, vzero, Bool.false_xor]
    exact xorFin_congr fun j => by rw [hgStar_clean j t]
  have hh0_E0 : ∀ t, t up = false → t uq = false →
      h0 (pf.Ψ t) = xor c0 (xor (vdot a0 (pf.Ψ t))
        (xorFin (r - 1) (fun j => γ (cgate p q hpq j) && (t (uL p q hpq j) && t (uR p q hpq j))))) := by
    intro t htp htq
    rw [hh0_eq]; dsimp only; congr 2
    rw [xorFin_split_pq hr hpq (fun i => γ i && gs i (pf.Ψ t)), pf.hgs_star t p, pf.hgs_star t q,
        hgStar_p t, hgStar_q t, htp, htq]
    simp only [Bool.false_and, Bool.and_false, Bool.false_xor]
    exact xorFin_congr fun j => by rw [pf.hgs_star t (cgate p q hpq j), hgStar_clean j t]
  dsimp only; intro j k hjk
  let tOf (u1 u2 v1 v2 : Bool) : Vec (2 * r) :=
    vxor (vxor (vscale u1 (vbasis (uL p q hpq j))) (vscale u2 (vbasis (uR p q hpq j))))
         (vxor (vscale v1 (vbasis (uL p q hpq k))) (vscale v2 (vbasis (uR p q hpq k))))
  have ht_gate : ∀ u1 u2 v1 v2 (i : Fin (r - 1)),
      (tOf u1 u2 v1 v2 (uL p q hpq i) && tOf u1 u2 v1 v2 (uR p q hpq i)) =
      if i = j then (u1 && u2) else if i = k then (v1 && v2) else false := by
    intro u1 u2 v1 v2 i
    have hLRi := uL_ne_uR_any hpq i i
    have hjL_kL : uL p q hpq j ≠ uL p q hpq k := fun e => hjk (uL_inj hpq e)
    have hjR_kR : uR p q hpq j ≠ uR p q hpq k := fun e => hjk (uR_inj hpq e)
    by_cases hij : i = j
    · subst hij
      simp [tOf, vxor, vscale, vbasis, hLRi, hLRi.symm, hjL_kL.symm, hjR_kR.symm,
        uL_ne_uR_any hpq k i, (uL_ne_uR_any hpq i k).symm]
    · by_cases hik : i = k
      · subst hik
        simp [tOf, vxor, vscale, vbasis, hij, hLRi, hLRi.symm, hjL_kL, hjR_kR,
          uL_ne_uR_any hpq j i, (uL_ne_uR_any hpq i j).symm]
      · simp only [hij, hik, ↓reduceIte]
        have h1 : uL p q hpq j ≠ uL p q hpq i := fun e => hij (uL_inj hpq e).symm
        have h2 : uR p q hpq j ≠ uL p q hpq i := (uL_ne_uR_any hpq i j).symm
        have h3 : uL p q hpq k ≠ uL p q hpq i := fun e => hik (uL_inj hpq e).symm
        have h4 : uR p q hpq k ≠ uL p q hpq i := (uL_ne_uR_any hpq i k).symm
        simp [tOf, vxor, vscale, vbasis, h1, h2, h3, h4]
  let A1 := pf.A (vbasis (uL p q hpq j))
  let A2 := pf.A (vbasis (uR p q hpq j))
  let B1 := pf.A (vbasis (uL p q hpq k))
  let B2 := pf.A (vbasis (uR p q hpq k))
  let Nj := pf.N (cgate p q hpq j)
  let Nk := pf.N (cgate p q hpq k)
  have hΨ_4 : ∀ b1 b2 c1 c2, pf.Ψ (tOf b1 b2 c1 c2) =
      vxor pf.x0 (vxor (vscale b1 A1) (vxor (vscale b2 A2) (vxor (vscale c1 B1) (vxor (vscale c2 B2)
        (vxor (vscale (b1 && b2) Nj) (vscale (c1 && c2) Nk)))))) := by
    intro b1 b2 c1 c2
    have htp : tOf b1 b2 c1 c2 up = false := by simp [tOf, vxor, vscale, vbasis, huL_up j, huR_up j, huL_up k, huR_up k]
    have htq : tOf b1 b2 c1 c2 uq = false := by simp [tOf, vxor, vscale, vbasis, huL_uq j, huR_uq j, huL_uq k, huR_uq k]
    rw [hΨ_E0 _ htp htq]
    have hxf : vxorFin (r - 1) (fun i => vscale (tOf b1 b2 c1 c2 (uL p q hpq i) && tOf b1 b2 c1 c2 (uR p q hpq i)) (pf.N (cgate p q hpq i))) =
        vxor (vscale (b1 && b2) Nj) (vscale (c1 && c2) Nk) := funext fun s => by
      simp only [vxorFin, vxor]
      have hsum := xorFin_congr (n := r - 1)
        (f := fun i => vscale (tOf b1 b2 c1 c2 (uL p q hpq i) && tOf b1 b2 c1 c2 (uR p q hpq i)) (pf.N (cgate p q hpq i)) s)
        (g := fun i => xor (if i = j then vscale (b1 && b2) Nj s else false)
                           (if i = k then vscale (c1 && c2) Nk s else false))
        (fun i => by
          rw [ht_gate b1 b2 c1 c2 i]
          by_cases hij : i = j
          · subst hij; simp [hjk]; rfl
          · by_cases hik : i = k
            · subst hik; simp [hij]; rfl
            · simp [hij, hik, vscale_false, vzero])
      rw [hsum, xorFin_xor, xorFin_single j _ (fun i hi => by simp [hi]), xorFin_single k _ (fun i hi => by simp [hi])]
      simp
    have hA_eq : pf.A (tOf b1 b2 c1 c2) =
        vxor (vxor (vscale b1 A1) (vscale b2 A2)) (vxor (vscale c1 B1) (vscale c2 B2)) := by
      dsimp only [tOf, A1, A2, B1, B2]
      rw [pf.hA_lin, pf.hA_lin, pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0, lin_vscale pf.A hA0, lin_vscale pf.A hA0]
    rw [hxf, hA_eq]; simp only [vxor_assoc]
  let f1 : Bool → Bool → Bool := fun b1 b2 =>
    xor c0 (xor (vdot a0 (vxor pf.x0 (vxor (vscale b1 A1) (vxor (vscale b2 A2) (vscale (b1 && b2) Nj)))))
                (γ (cgate p q hpq j) && (b1 && b2)))
  let f2 : Bool → Bool → Bool := fun c1 c2 =>
    xor (vdot a0 (vxor (vscale c1 B1) (vxor (vscale c2 B2) (vscale (c1 && c2) Nk))))
        (γ (cgate p q hpq k) && (c1 && c2))
  have hterm : ∀ b1 b2 c1 c2,
      h0 (vxor pf.x0 (vxor (vscale b1 A1) (vxor (vscale b2 A2) (vxor (vscale c1 B1) (vxor (vscale c2 B2)
        (vxor (vscale (b1 && b2) Nj) (vscale (c1 && c2) Nk))))))) = xor (f1 b1 b2) (f2 c1 c2) := by
    intro b1 b2 c1 c2
    rw [← hΨ_4 b1 b2 c1 c2]
    have htp : tOf b1 b2 c1 c2 up = false := by simp [tOf, vxor, vscale, vbasis, huL_up j, huR_up j, huL_up k, huR_up k]
    have htq : tOf b1 b2 c1 c2 uq = false := by simp [tOf, vxor, vscale, vbasis, huL_uq j, huR_uq j, huL_uq k, huR_uq k]
    rw [hh0_E0 _ htp htq, hΨ_4 b1 b2 c1 c2]
    have hsum : xorFin (r - 1) (fun i => γ (cgate p q hpq i) && (tOf b1 b2 c1 c2 (uL p q hpq i) && tOf b1 b2 c1 c2 (uR p q hpq i))) =
        xor (γ (cgate p q hpq j) && (b1 && b2)) (γ (cgate p q hpq k) && (c1 && c2)) := by
      have hs := xorFin_congr (n := r - 1)
        (f := fun i => γ (cgate p q hpq i) && (tOf b1 b2 c1 c2 (uL p q hpq i) && tOf b1 b2 c1 c2 (uR p q hpq i)))
        (g := fun i => xor (if i = j then (γ (cgate p q hpq j) && (b1 && b2)) else false)
                           (if i = k then (γ (cgate p q hpq k) && (c1 && c2)) else false))
        (fun i => by
          rw [ht_gate b1 b2 c1 c2 i]
          by_cases hij : i = j
          · subst hij; simp [hjk]
          · by_cases hik : i = k
            · subst hik; simp [hij]
            · simp [hij, hik])
      rw [hs, xorFin_xor, xorFin_single j _ (fun i hi => by simp [hi]), xorFin_single k _ (fun i hi => by simp [hi])]
      simp
    rw [hsum]; dsimp only [f1, f2]; simp only [vdot_xor_right]
    generalize c0 = v0; generalize vdot a0 pf.x0 = v1
    generalize vdot a0 (vscale b1 A1) = v2; generalize vdot a0 (vscale b2 A2) = v3
    generalize vdot a0 (vscale c1 B1) = v4; generalize vdot a0 (vscale c2 B2) = v5
    generalize vdot a0 (vscale (b1 && b2) Nj) = v6; generalize vdot a0 (vscale (c1 && c2) Nk) = v7
    generalize (γ (cgate p q hpq j) && (b1 && b2)) = v8; generalize (γ (cgate p q hpq k) && (c1 && c2)) = v9
    have ha : xor v2 (xor v3 (xor v4 (xor v5 (xor v6 v7)))) =
        xor (xor v2 (xor v3 v6)) (xor v4 (xor v5 v7)) := by
      cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> cases v6 <;> cases v7 <;> rfl
    rw [ha]
    generalize xor v2 (xor v3 v6) = va; generalize xor v4 (xor v5 v7) = vb
    cases v0 <;> cases v1 <;> cases va <;> cases vb <;> cases v8 <;> cases v9 <;> rfl
  have h4q := quad_4deriv hq0 pf.x0 A1 A2 B1 B2 Nj Nk
  rw [← h4q]
  dsimp only
  simp only [hterm]
  have hpair : ∀ (y x0 x1 x2 x3 : Bool),
      xor (xor (xor y x0) (xor y x1)) (xor (xor y x2) (xor y x3)) = xor (xor x0 x1) (xor x2 x3) := fun y x0 x1 x2 x3 => by
    cases y <;> cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl
  rw [hpair, hpair, hpair, hpair]
  generalize xor (xor (f2 false false) (f2 false true)) (xor (f2 true false) (f2 true true)) = s
  cases s <;> rfl

/-- **Sub-lemma 6.3b (`surplus1_case_lt_structure`):**
    Establishes all remaining algebraic rigidity identities for Case 2 (`p < q`):
    - `pf.N q = vzero` and `γ q = true`,
    - exact `A e_{uq}` pairings (`dp2`, `fbD2`),
    - `A e_{up}` and `pf.N p` orthogonality to clean coords `> p` (and exact pairing `< p`),
    - `d j = true` for all clean `j > p`, and at most ONE clean `j` with `d j = false`! -/
private theorem surplus1_case_lt_structure {r : Nat} (hr : 5 ≤ r)
    (gs : Fin (r + 1) → Signal (Vec (2 * r)))
    (cL cR : Fin (r + 1) → Bool) (aL aR : Fin (r + 1) → Vec (2 * r))
    (α β : Fin (r + 1) → Fin (r + 1) → Bool)
    (htri : ∀ i j : Fin (r + 1), i.val ≤ j.val → α i j = false ∧ β i j = false)
    (hgi : ∀ i : Fin (r + 1),
      gs i = mul
        (fun x => xor (cL i) (xor (vdot (aL i) x) (xorFin (r + 1) (fun j => α i j && gs j x))))
        (fun x => xor (cR i) (xor (vdot (aR i) x) (xorFin (r + 1) (fun j => β i j && gs j x)))))
    {h0 h1 : Vec (2 * r) → Bool}
    (hq0 : IsQuadratic h0) (hq1 : IsQuadratic h1)
    (hnd0 : Nondegenerate h0) (hnd1 : Nondegenerate h1) (hnd01 : Nondegenerate (plus h0 h1))
    {c0 : Bool} {a0 : Vec (2 * r)} {γ : Fin (r + 1) → Bool}
    (hh0_eq : h0 = fun x => xor c0 (xor (vdot a0 x) (xorFin (r + 1) (fun i => γ i && gs i x))))
    {Lu Rv : Signal (Vec (2 * r))}
    (hLu : Aff (addWires (vecInputs (2 * r)) gs) Lu)
    (hRv : Aff (addWires (vecInputs (2 * r)) gs) Rv)
    (hh1_1 : Aff (addWire (addWires (vecInputs (2 * r)) gs) (mul Lu Rv)) h1)
    (pf : SurplusOnePortForm r gs α β)
    (hpq : pf.d1.val / 2 < pf.d2.val / 2) :
    let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
    let q : Fin (r + 1) := ⟨pf.d2.val / 2, by omega⟩
    let up := upIdx p q hpq
    let uq := uqIdx p q hpq
    let dp2 : Vec (2 * r) := fun u => if u = uq then false else pf.dep2 u
    pf.N q = vzero ∧
    γ q = true ∧
    (∀ u : Fin (2 * r), u ≠ uq → polar h0 (pf.A (vbasis u)) (pf.A (vbasis uq)) = dp2 u) ∧
    (∀ j : Fin (r - 1), polar h0 (pf.N (cgate p q hpq j)) (pf.A (vbasis uq)) = pf.fbD2 (cgate p q hpq j)) ∧
    (∀ j : Fin (r - 1), p.val < (cgate p q hpq j).val →
      polar h0 (pf.A (vbasis up)) (pf.A (vbasis (uL p q hpq j))) = false ∧
      polar h0 (pf.A (vbasis up)) (pf.A (vbasis (uR p q hpq j))) = false) ∧
    (∀ j : Fin (r - 1), (cgate p q hpq j).val < p.val →
      polar h0 (pf.N p) (pf.A (vbasis (uL p q hpq j))) = (pf.fb p uq && dp2 (uL p q hpq j)) ∧
      polar h0 (pf.N p) (pf.A (vbasis (uR p q hpq j))) = (pf.fb p uq && dp2 (uR p q hpq j))) ∧
    (∀ j : Fin (r - 1), p.val < (cgate p q hpq j).val →
      polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uR p q hpq j))) = true) ∧
    (∀ j1 j2 : Fin (r - 1), j1 ≠ j2 →
      polar h0 (pf.A (vbasis (uL p q hpq j1))) (pf.A (vbasis (uR p q hpq j1))) = false →
      polar h0 (pf.A (vbasis (uL p q hpq j2))) (pf.A (vbasis (uR p q hpq j2))) = false → False) := by
  let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
  let q : Fin (r + 1) := ⟨pf.d2.val / 2, by omega⟩
  have hpq : p.val < q.val := hpq
  let up := upIdx p q hpq
  let uq := uqIdx p q hpq
  let dp1 : Vec (2 * r) := fun u => if u = up then false else pf.dep1 u
  let dp2 : Vec (2 * r) := fun u => if u = uq then false else pf.dep2 u
  let c1' : Bool := xor pf.const1 (pf.dep1 up)
  let c2' : Bool := xor pf.const2 (pf.dep2 uq)
  let D1 : Vec (2 * r) → Bool := fun t =>
    xor c1' (xor (vdot dp1 t) (xorFin (r - 1) (fun j => pf.fbD1 (cgate p q hpq j) && (t (uL p q hpq j) && t (uR p q hpq j)))))
  let D2 : Vec (2 * r) → Bool := fun t =>
    xor c2' (xor (vdot dp2 t)
      (xor (pf.fbD2 p && (t up && D1 t))
        (xorFin (r - 1) (fun j => pf.fbD2 (cgate p q hpq j) && (t (uL p q hpq j) && t (uR p q hpq j))))))
  obtain ⟨hB_closed, hB_up, hB_uq, hB_clean, hgStar_clean, hgStar_p, hgStar_q, hdp1_hi, hdp2_hi⟩ :=
    surplus1_case_lt_basis (by omega) pf hpq
  change ∀ j : Fin (r - 1), (pf.basisRow (uL p q hpq j)).val = 2 * (cgate p q hpq j).val ∧
    (pf.basisRow (uR p q hpq j)).val = 2 * (cgate p q hpq j).val + 1 at hB_clean
  change ∀ t, pf.gStar t p = (t up && D1 t) at hgStar_p
  change ∀ t, pf.gStar t q = (t uq && D2 t) at hgStar_q
  change ∀ u : Fin (2 * r), up.val ≤ u.val → dp1 u = false at hdp1_hi
  change ∀ u : Fin (2 * r), uq.val ≤ u.val → dp2 u = false at hdp2_hi
  have hup_lt_uq : up.val < uq.val := up_lt_uq hpq
  have hup_ne_uq : up ≠ uq := fun e => by rw [e] at hup_lt_uq; omega
  have huL_up : ∀ j, uL p q hpq j ≠ up := uL_ne_up hpq
  have huR_up : ∀ j, uR p q hpq j ≠ up := uR_ne_up hpq
  have huL_uq : ∀ j, uL p q hpq j ≠ uq := uL_ne_uq hpq
  have huR_uq : ∀ j, uR p q hpq j ≠ uq := uR_ne_uq hpq
  have hvscale_zero : ∀ b : Bool, vscale b (vzero : Vec (2 * r)) = vzero := fun b => funext fun _ => by simp [vscale, vzero]
  obtain ⟨hdeg2_E0, hdeg3_E0⟩ := surplus1_case_lt_E0 (by omega) hq0 hh0_eq pf hpq
  have hh0_aff : Aff (addWires (vecInputs (2 * r)) gs) h0 := by rw [hh0_eq]; exact aff_of_decomp c0 a0 γ
  have hA0 : pf.A vzero = vzero := by
    have h := pf.hA_lin vzero vzero; rw [vxor_self] at h
    funext i; have hi := congrFun h i; simp only [vxor] at hi
    cases hm : pf.A vzero i
    · rfl
    · simp [hm] at hi
  have hM0 : pf.M vzero = vzero := by
    have h := pf.hM_lin vzero vzero; rw [vxor_self] at h
    funext i; have hi := congrFun h i; simp only [vxor] at hi
    cases hm : pf.M vzero i
    · rfl
    · simp [hm] at hi
  have hpol_A_zero : ∀ u : Vec (2 * r), (∀ m : Fin (2 * r), polar h0 u (pf.A (vbasis m)) = false) → u = vzero := by
    intro u hu
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨w, hw⟩ := hnd0 u hne
    have hMw : w = pf.A (pf.M w) := (pf.hAM w).symm
    rw [hMw, vec_eq_vxorFin_vbasis (pf.M w), lin_vxorFin pf.A pf.hA_lin hA0, polar_vxorFin_left hq0] at hw
    have h0' : xorFin (2 * r) (fun m => polar h0 (pf.A (vscale (pf.M w m) (vbasis m))) u) = false := by
      rw [xorFin_congr (g := fun _ => false) fun m => by
        rw [lin_vscale pf.A hA0, polar_vscale_left, polar_symm, hu m, Bool.and_false]]
      exact xorFin_zero (2 * r)
    rw [h0'] at hw; cases hw
  have hΦ_eq : ∀ (x : Vec (2 * r)) (u : Fin (2 * r)),
      pf.Φ x u = xor (pf.M pf.x0 u) (xor (vdot (fun i => pf.M (vbasis i) u) x)
        (xorFin (r + 1) (fun j => pf.fb j u && gs j x))) := by
    intro x u
    have h1 := congrArg pf.M (pf.hΨ_def (pf.Φ x))
    rw [pf.hΨΦ x, pf.hM_lin, pf.hM_lin, pf.hMA, lin_vxorFin pf.M pf.hM_lin hM0] at h1
    have hMx : pf.M x u = vdot (fun i => pf.M (vbasis i) u) x := by
      have hx : pf.M x = vxorFin (2 * r) (fun i => pf.M (vscale (x i) (vbasis i))) := by
        rw [← lin_vxorFin pf.M pf.hM_lin hM0, ← vec_eq_vxorFin_vbasis x]
      rw [hx]; simp only [vxorFin, vdot]
      exact xorFin_congr fun i => by rw [lin_vscale pf.M hM0]; simp [vscale, Bool.and_comm]
    have hN : vxorFin (r + 1) (fun j => pf.M (vscale (pf.gStar (pf.Φ x) j) (pf.N j))) u =
        xorFin (r + 1) (fun j => pf.fb j u && gs j x) := by
      simp only [vxorFin]
      exact xorFin_congr fun j => by
        rw [lin_vscale pf.M hM0, pf.hN_def j, pf.hMA]
        have hgj := pf.hgs_star (pf.Φ x) j; rw [pf.hΨΦ x] at hgj
        rw [hgj]; simp [vscale, Bool.and_comm]
    have hu := congrFun h1 u
    simp only [vxor] at hu
    rw [hMx, hN] at hu
    generalize pf.M pf.x0 u = a at hu ⊢; generalize vdot (fun i => pf.M (vbasis i) u) x = b at hu ⊢
    generalize pf.Φ x u = c at hu ⊢; generalize xorFin (r + 1) (fun j => pf.fb j u && gs j x) = d at hu ⊢
    cases a <;> cases b <;> cases c <;> cases d <;> simp at hu ⊢
  have hh0_Ψ : ∀ t, h0 (pf.Ψ t) =
      xor c0 (xor (vdot a0 (pf.Ψ t))
        (xor (γ p && pf.gStar t p)
          (xor (γ q && pf.gStar t q)
            (xorFin (r - 1) (fun j => γ (cgate p q hpq j) && (t (uL p q hpq j) && t (uR p q hpq j))))))) := by
    intro t; rw [hh0_eq]; dsimp only; congr 2
    rw [xorFin_split_pq (by omega) hpq (fun i => γ i && gs i (pf.Ψ t))]
    rw [pf.hgs_star t p, pf.hgs_star t q]
    congr 2
    exact xorFin_congr fun j => by rw [pf.hgs_star t (cgate p q hpq j), hgStar_clean j t]
  have hΨ_split : ∀ t, pf.Ψ t =
      vxor pf.x0 (vxor (pf.A t)
        (vxor (vscale (pf.gStar t p) (pf.N p))
          (vxor (vscale (pf.gStar t q) (pf.N q))
            (vxorFin (r - 1) (fun j => vscale (t (uL p q hpq j) && t (uR p q hpq j)) (pf.N (cgate p q hpq j))))))) := by
    intro t; rw [pf.hΨ_def t]; congr 2; funext i
    simp only [vxor, vxorFin]
    rw [xorFin_split_pq (by omega) hpq (fun j => vscale (pf.gStar t j) (pf.N j) i)]
    congr 2
    exact xorFin_congr fun j => by rw [hgStar_clean j t]
  have hΨ_zero : pf.Ψ vzero = pf.x0 := by
    rw [hΨ_split vzero, hA0, hgStar_p vzero, hgStar_q vzero]
    simp only [vzero, Bool.false_and, vscale_false, vxor_zero_left]
    have hz : vxorFin (r - 1) (fun _ => (vzero : Vec (2 * r))) = vzero := funext fun i => by
      simp only [vxorFin, vzero]; exact xorFin_zero (r - 1)
    rw [hz, vxor_zero_right]
  have hΨ_E0 : ∀ t, t up = false → t uq = false →
      pf.Ψ t = vxor pf.x0 (vxor (pf.A t)
        (vxorFin (r - 1) (fun j => vscale (t (uL p q hpq j) && t (uR p q hpq j)) (pf.N (cgate p q hpq j))))) := by
    intro t htp htq; rw [hΨ_split t, hgStar_p t, hgStar_q t, htp, htq]
    simp [vscale_false, vxor_zero_left]
  -- **STEP 2: Master Flip Identity for Clean Coords `k > q` (and `k > p` when `t uq = false`)!**
  have hflip_hi : ∀ (j : Fin (r - 1)) (k : Fin (2 * r)),
      (k = uL p q hpq j ∨ k = uR p q hpq j) →
      p.val < (cgate p q hpq j).val →
      ∀ t : Vec (2 * r), t (uL p q hpq j) = false → t (uR p q hpq j) = false →
        (q.val < (cgate p q hpq j).val ∨ t uq = false) →
        polar h0 (vxor (pf.Ψ t) pf.x0) (pf.A (vbasis k)) = false := by
    intro j k hk hjp t htL htR hq_or
    have hk_ne_up : k ≠ up := by rcases hk with rfl | rfl; exact uL_ne_up hpq j; exact uR_ne_up hpq j
    have hk_ne_uq : k ≠ uq := by rcases hk with rfl | rfl; exact uL_ne_uq hpq j; exact uR_ne_uq hpq j
    -- Check `pf.gStar (vxor t (vbasis k)) i = pf.gStar t i` for ALL `i : Fin (r + 1)`!
    have hg_clean_eq : ∀ i : Fin (r - 1),
        (vxor t (vbasis k) (uL p q hpq i) && vxor t (vbasis k) (uR p q hpq i)) =
        (t (uL p q hpq i) && t (uR p q hpq i)) := by
      intro i
      by_cases hij : i = j
      · subst hij
        rcases hk with rfl | rfl
        · have hne := uL_ne_uR_any hpq i i
          simp [vxor, vbasis, htL, htR, hne]
        · have hne := (uL_ne_uR_any hpq i i).symm
          simp [vxor, vbasis, htL, htR, hne]
      · have hkL : k ≠ uL p q hpq i := by
          rcases hk with rfl | rfl
          · exact fun e => hij (uL_inj hpq e).symm
          · exact (uL_ne_uR_any hpq i j).symm
        have hkR : k ≠ uR p q hpq i := by
          rcases hk with rfl | rfl
          · exact uL_ne_uR_any hpq j i
          · exact fun e => hij (uR_inj hpq e).symm
        simp [vxor, vbasis, hkL, hkR]
    have hdp1_k : dp1 k = false := by
      refine hdp1_hi k ?_
      have hk_gt : up.val < k.val := by
        rcases hk with rfl | rfl <;>
        · dsimp only [up, upIdx, uR, uL, cgate] at hjp ⊢
          by_cases a1 : j.val < p.val <;> by_cases a2 : j.val + 1 < q.val <;>
            simp only [a1, a2, ↓reduceIte] at hjp ⊢ <;> omega
      omega
    have hD1_eq : D1 (vxor t (vbasis k)) = D1 t := by
      dsimp only [D1]; congr 2
      · rw [vdot_xor_right, vdot_vbasis_right, hdp1_k, Bool.xor_false]
      · exact xorFin_congr fun i => by rw [hg_clean_eq i]
    have hgp_eq : pf.gStar (vxor t (vbasis k)) p = pf.gStar t p := by
      rw [hgStar_p, hgStar_p]
      have ht_up : vxor t (vbasis k) up = t up := by simp [vxor, vbasis, hk_ne_up]
      rw [ht_up, hD1_eq]
    have hgq_eq : pf.gStar (vxor t (vbasis k)) q = pf.gStar t q := by
      rw [hgStar_q, hgStar_q]
      have ht_uq : vxor t (vbasis k) uq = t uq := by simp [vxor, vbasis, hk_ne_uq]
      rw [ht_uq]
      rcases hq_or with hjq | htq0
      · congr 1
        have hdp2_k : dp2 k = false := by
          refine hdp2_hi k ?_
          have hk_gt : uq.val < k.val := by
            rcases hk with rfl | rfl <;>
            · dsimp only [uq, uqIdx, uR, uL, cgate] at hjq ⊢
              by_cases a1 : j.val < p.val <;> by_cases a2 : j.val + 1 < q.val <;>
                simp only [a1, a2, ↓reduceIte] at hjq ⊢ <;> omega
          omega
        dsimp only [D2]; congr 2
        · rw [vdot_xor_right, vdot_vbasis_right, hdp2_k, Bool.xor_false]
        · congr 1
          · have ht_up : vxor t (vbasis k) up = t up := by simp [vxor, vbasis, hk_ne_up]
            rw [ht_up, hD1_eq]
          · exact xorFin_congr fun i => by rw [hg_clean_eq i]
      · rw [htq0]; simp
    have hΨ_k : pf.Ψ (vxor t (vbasis k)) = vxor (pf.Ψ t) (pf.A (vbasis k)) := by
      rw [hΨ_split (vxor t (vbasis k)), hΨ_split t, pf.hA_lin, hgp_eq, hgq_eq]
      have hxf : vxorFin (r - 1) (fun i => vscale (vxor t (vbasis k) (uL p q hpq i) && vxor t (vbasis k) (uR p q hpq i)) (pf.N (cgate p q hpq i))) =
          vxorFin (r - 1) (fun i => vscale (t (uL p q hpq i) && t (uR p q hpq i)) (pf.N (cgate p q hpq i))) :=
        funext fun s => by simp only [vxorFin]; exact xorFin_congr fun i => by rw [hg_clean_eq i]
      rw [hxf]
      funext s; simp only [vxor]
      generalize pf.x0 s = a; generalize pf.A t s = b; generalize pf.A (vbasis k) s = c
      generalize (vscale (pf.gStar t p) (pf.N p) s ^^ (vscale (pf.gStar t q) (pf.N q) s ^^
        vxorFin (r - 1) (fun i => vscale (t (uL p q hpq i) && t (uR p q hpq i)) (pf.N (cgate p q hpq i))) s)) = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    have hdiff_t : xor (h0 (pf.Ψ (vxor t (vbasis k)))) (h0 (pf.Ψ t)) = vdot a0 (pf.A (vbasis k)) := by
      rw [hh0_Ψ (vxor t (vbasis k)), hh0_Ψ t, hΨ_k, vdot_xor_right, hgp_eq, hgq_eq]
      have hxf : xorFin (r - 1) (fun i => γ (cgate p q hpq i) && (vxor t (vbasis k) (uL p q hpq i) && vxor t (vbasis k) (uR p q hpq i))) =
          xorFin (r - 1) (fun i => γ (cgate p q hpq i) && (t (uL p q hpq i) && t (uR p q hpq i))) :=
        xorFin_congr fun i => by rw [hg_clean_eq i]
      rw [hxf]
      generalize c0 = a; generalize vdot a0 (pf.Ψ t) = b; generalize vdot a0 (pf.A (vbasis k)) = c
      generalize xor (γ p && pf.gStar t p) (xor (γ q && pf.gStar t q)
        (xorFin (r - 1) (fun i => γ (cgate p q hpq i) && (t (uL p q hpq i) && t (uR p q hpq i))))) = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    have hdiff_0 : xor (h0 (vxor pf.x0 (pf.A (vbasis k)))) (h0 pf.x0) = vdot a0 (pf.A (vbasis k)) := by
      have ht0_L : (vzero : Vec (2 * r)) (uL p q hpq j) = false := rfl
      have ht0_R : (vzero : Vec (2 * r)) (uR p q hpq j) = false := rfl
      have hΨ_k0 : pf.Ψ (vbasis k) = vxor pf.x0 (pf.A (vbasis k)) := by
        rw [hΨ_split (vbasis k), hgStar_p (vbasis k), hgStar_q (vbasis k)]
        have hkL : vbasis k up = false := by simp [vbasis, hk_ne_up]
        have hkR : vbasis k uq = false := by simp [vbasis, hk_ne_uq]
        rw [hkL, hkR]; simp only [Bool.false_and, vscale_false, vxor_zero_left]
        have hxf : vxorFin (r - 1) (fun i => vscale (vbasis k (uL p q hpq i) && vbasis k (uR p q hpq i)) (pf.N (cgate p q hpq i))) = vzero :=
          funext fun s => by
            simp only [vxorFin, vzero]
            rw [xorFin_congr (g := fun _ => false) fun i => by
              by_cases h1 : k = uL p q hpq i
              · have h2 : k ≠ uR p q hpq i := by rw [h1]; exact uL_ne_uR_any hpq i i
                simp [vbasis, h2, vscale_false, vzero]
              · simp [vbasis, h1, vscale_false, vzero]]
            exact xorFin_zero (r - 1)
        rw [hxf, vxor_zero_right]
      rw [← hΨ_k0, ← hΨ_zero, hh0_Ψ (vbasis k), hh0_Ψ vzero, hΨ_k0, hΨ_zero, vdot_xor_right,
          hgStar_p (vbasis k), hgStar_q (vbasis k), hgStar_p vzero, hgStar_q vzero]
      have hkL : vbasis k up = false := by simp [vbasis, hk_ne_up]
      have hkR : vbasis k uq = false := by simp [vbasis, hk_ne_uq]
      rw [hkL, hkR]
      have hxf1 : xorFin (r - 1) (fun i => γ (cgate p q hpq i) && (vbasis k (uL p q hpq i) && vbasis k (uR p q hpq i))) = false := by
        rw [xorFin_congr (g := fun _ => false) fun i => by
          by_cases h1 : k = uL p q hpq i
          · have h2 : k ≠ uR p q hpq i := by rw [h1]; exact uL_ne_uR_any hpq i i
            simp [vbasis, h2]
          · simp [vbasis, h1]]
        exact xorFin_zero (r - 1)
      have hxf0 : xorFin (r - 1) (fun i => γ (cgate p q hpq i) && ((vzero : Vec (2 * r)) (uL p q hpq i) && (vzero : Vec (2 * r)) (uR p q hpq i))) = false := by
        rw [xorFin_congr (g := fun _ => false) fun i => by simp [vzero]]
        exact xorFin_zero (r - 1)
      rw [hxf1, hxf0]
      simp only [vzero, Bool.false_and, Bool.and_false, Bool.xor_false]
      generalize c0 = a; generalize vdot a0 pf.x0 = b; generalize vdot a0 (pf.A (vbasis k)) = c
      cases a <;> cases b <;> cases c <;> rfl
    rw [hΨ_k] at hdiff_t
    have hpt : polar h0 (pf.Ψ t) (pf.A (vbasis k)) =
        xor (xor (h0 (vxor (pf.Ψ t) (pf.A (vbasis k)))) (h0 (pf.Ψ t)))
            (xor (h0 (pf.A (vbasis k))) (h0 vzero)) := by
      dsimp only [polar]
      generalize h0 (vxor (pf.Ψ t) (pf.A (vbasis k))) = a; generalize h0 (pf.Ψ t) = b
      generalize h0 (pf.A (vbasis k)) = c; generalize h0 vzero = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    have hp0 : polar h0 pf.x0 (pf.A (vbasis k)) =
        xor (xor (h0 (vxor pf.x0 (pf.A (vbasis k)))) (h0 pf.x0))
            (xor (h0 (pf.A (vbasis k))) (h0 vzero)) := by
      dsimp only [polar]
      generalize h0 (vxor pf.x0 (pf.A (vbasis k))) = a; generalize h0 pf.x0 = b
      generalize h0 (pf.A (vbasis k)) = c; generalize h0 vzero = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    rw [hq0.polar_linear_left, hpt, hp0, hdiff_t, hdiff_0]
    generalize vdot a0 (pf.A (vbasis k)) = d0; generalize xor (h0 (pf.A (vbasis k))) (h0 vzero) = d1
    cases d0 <;> cases d1 <;> rfl
  -- **STEP 3: `D1` and `D2` are Non-Constant (via `redundant_gate_contra`)!**
  have hD1_nonconst : ∃ s : Vec (2 * r), (∀ u, up.val ≤ u.val → s u = false) ∧ D1 s ≠ c1' := by
    refine Classical.byContradiction fun hconst => ?_
    have hD1_eq : ∀ t, D1 t = c1' := by
      intro t
      let s : Vec (2 * r) := fun u => if u.val < up.val then t u else false
      have hs_hi : ∀ u, up.val ≤ u.val → s u = false := fun u hu => by
        have hnot : ¬(u.val < up.val) := by omega
        dsimp only [s]; simp [hnot]
      have hD1_ts : D1 t = D1 s := by
        dsimp only [D1]; congr 2
        · dsimp only [vdot]; exact xorFin_congr fun u => by
            by_cases hlt : u.val < up.val
            · simp [s, hlt]
            · rw [hdp1_hi u (by omega)]; simp
        · exact xorFin_congr fun j => by
            by_cases hjp : j.val < p.val
            · have hL : (uL p q hpq j).val < up.val := by dsimp only [uL, up, upIdx]; simp only [hjp, ↓reduceIte]; omega
              have hR : (uR p q hpq j).val < up.val := by dsimp only [uR, uL, up, upIdx]; simp only [hjp, ↓reduceIte]; omega
              simp [s, hL, hR]
            · have hfb0 : pf.fbD1 (cgate p q hpq j) = false := pf.hfbD1_tri (cgate p q hpq j) (by
                dsimp only [cgate, p] at hjp ⊢
                by_cases h2 : j.val + 1 < q.val <;> simp only [hjp, h2, ↓reduceIte] <;> omega)
              rw [hfb0]; simp
      rw [hD1_ts]
      exact Classical.byContradiction fun hne => hconst ⟨s, hs_hi, hne⟩
    have hred : ∃ (cr : Bool) (ar : Vec (2 * r)) (ρ : Fin (r + 1) → Bool),
        (∀ j, p.val ≤ j.val → ρ j = false) ∧
        ∀ x, gs p x = xor cr (xor (vdot ar x) (xorFin (r + 1) (fun j => ρ j && gs j x))) := by
      cases hc1 : c1'
      · refine ⟨false, vzero, fun _ => false, fun _ _ => rfl, fun x => ?_⟩
        have h := pf.hgs_star (pf.Φ x) p
        rw [pf.hΨΦ, hgStar_p, hD1_eq, hc1, Bool.and_false] at h
        rw [h]; simp [vdot_zero_left, xorFin_zero]
      · refine ⟨pf.M pf.x0 up, fun i => pf.M (vbasis i) up, fun j => pf.fb j up,
          fun j hj => pf.hfb_tri j up (by rw [hB_up]; exact hj), fun x => ?_⟩
        have h := pf.hgs_star (pf.Φ x) p
        rw [pf.hΨΦ, hgStar_p, hD1_eq, hc1, Bool.and_true] at h
        rw [h, hΦ_eq x up]
    obtain ⟨cr, ar, ρ, hρ_tri, hred_eq⟩ := hred
    exact redundant_gate_contra hr gs cL cR aL aR α β htri hgi hq0 hq1 hnd0 hnd1 hnd01 hh0_aff hLu hRv hh1_1 p cr ar ρ hρ_tri hred_eq
  have hD2_nonconst : ∃ s : Vec (2 * r), (∀ u, uq.val ≤ u.val → s u = false) ∧ D2 s ≠ c2' := by
    refine Classical.byContradiction fun hconst => ?_
    have hD2_eq : ∀ t, D2 t = c2' := by
      intro t
      let s : Vec (2 * r) := fun u => if u.val < uq.val then t u else false
      have hs_hi : ∀ u, uq.val ≤ u.val → s u = false := fun u hu => by
        have hnot : ¬(u.val < uq.val) := by omega
        dsimp only [s]; simp [hnot]
      have hD1_ts : D1 t = D1 s := by
        dsimp only [D1]; congr 2
        · dsimp only [vdot]; exact xorFin_congr fun u => by
            by_cases hlt : u.val < up.val
            · have hlt2 : u.val < uq.val := by omega
              simp [s, hlt2]
            · rw [hdp1_hi u (by omega)]; simp
        · exact xorFin_congr fun j => by
            by_cases hjp : j.val < p.val
            · have hL : (uL p q hpq j).val < uq.val := by dsimp only [uL, uq, uqIdx]; simp only [hjp, ↓reduceIte]; omega
              have hR : (uR p q hpq j).val < uq.val := by dsimp only [uR, uL, uq, uqIdx]; simp only [hjp, ↓reduceIte]; omega
              simp [s, hL, hR]
            · have hfb0 : pf.fbD1 (cgate p q hpq j) = false := pf.hfbD1_tri (cgate p q hpq j) (by
                dsimp only [cgate, p] at hjp ⊢
                by_cases h2 : j.val + 1 < q.val <;> simp only [hjp, h2, ↓reduceIte] <;> omega)
              rw [hfb0]; simp
      have hD2_ts : D2 t = D2 s := by
        dsimp only [D2]; congr 2
        · dsimp only [vdot]; exact xorFin_congr fun u => by
            by_cases hlt : u.val < uq.val
            · simp [s, hlt]
            · rw [hdp2_hi u (by omega)]; simp
        · congr 1
          · simp only [s, hup_lt_uq, ↓reduceIte, hD1_ts]
          · exact xorFin_congr fun j => by
              by_cases hjq : (cgate p q hpq j).val < q.val
              · have hL : (uL p q hpq j).val < uq.val := by
                  dsimp only [uL, uq, uqIdx, cgate] at hjq ⊢
                  by_cases a1 : j.val < p.val <;> by_cases a2 : j.val + 1 < q.val <;>
                    simp only [a1, a2, ↓reduceIte] at hjq ⊢ <;> omega
                have hR : (uR p q hpq j).val < uq.val := by
                  dsimp only [uR, uL, uq, uqIdx, cgate] at hjq ⊢
                  by_cases a1 : j.val < p.val <;> by_cases a2 : j.val + 1 < q.val <;>
                    simp only [a1, a2, ↓reduceIte] at hjq ⊢ <;> omega
                simp [s, hL, hR]
              · have hfb0 : pf.fbD2 (cgate p q hpq j) = false := pf.hfbD2_tri (cgate p q hpq j) (by
                  have hq_val : q.val = pf.d2.val / 2 := rfl; omega)
                rw [hfb0]; simp
      rw [hD2_ts]
      exact Classical.byContradiction fun hne => hconst ⟨s, hs_hi, hne⟩
    have hred : ∃ (cr : Bool) (ar : Vec (2 * r)) (ρ : Fin (r + 1) → Bool),
        (∀ j, q.val ≤ j.val → ρ j = false) ∧
        ∀ x, gs q x = xor cr (xor (vdot ar x) (xorFin (r + 1) (fun j => ρ j && gs j x))) := by
      cases hc2 : c2'
      · refine ⟨false, vzero, fun _ => false, fun _ _ => rfl, fun x => ?_⟩
        have h := pf.hgs_star (pf.Φ x) q
        rw [pf.hΨΦ, hgStar_q, hD2_eq, hc2, Bool.and_false] at h
        rw [h]; simp [vdot_zero_left, xorFin_zero]
      · refine ⟨pf.M pf.x0 uq, fun i => pf.M (vbasis i) uq, fun j => pf.fb j uq,
          fun j hj => pf.hfb_tri j uq (by rw [hB_uq]; exact hj), fun x => ?_⟩
        have h := pf.hgs_star (pf.Φ x) q
        rw [pf.hΨΦ, hgStar_q, hD2_eq, hc2, Bool.and_true] at h
        rw [h, hΦ_eq x uq]
    obtain ⟨cr, ar, ρ, hρ_tri, hred_eq⟩ := hred
    exact redundant_gate_contra hr gs cL cR aL aR α β htri hgi hq0 hq1 hnd0 hnd1 hnd01 hh0_aff hLu hRv hh1_1 q cr ar ρ hρ_tri hred_eq
  -- **STEP 4: `d j = true` for all clean `j > q`, hence `pf.N q = vzero` and `γ q = true`!**
  have hΨ_up_b : vxor (pf.Ψ (vbasis up)) pf.x0 = vxor (pf.A (vbasis up)) (vscale c1' (pf.N p)) := by
    rw [hΨ_split (vbasis up), hgStar_p (vbasis up), hgStar_q (vbasis up)]
    have hD1_up : D1 (vbasis up) = c1' := by
      dsimp only [D1]
      rw [vdot_vbasis_right, hdp1_hi up (Nat.le_refl _), Bool.false_xor]
      rw [xorFin_congr (g := fun _ => false) fun j => by simp [vbasis, (huL_up j).symm]]
      rw [xorFin_zero (r - 1), Bool.xor_false]
    have hxf : vxorFin (r - 1) (fun j => vscale (vbasis up (uL p q hpq j) && vbasis up (uR p q hpq j)) (pf.N (cgate p q hpq j))) = vzero :=
      funext fun s => by
        simp only [vxorFin, vzero]
        rw [xorFin_congr (g := fun _ => false) fun j => by simp [vbasis, (huL_up j).symm, vscale_false, vzero]]
        exact xorFin_zero (r - 1)
    rw [hD1_up, hxf]
    funext s; simp only [vxor, vbasis, hup_ne_uq, decide_true, decide_false, vscale, vzero, Bool.false_and, Bool.true_and, Bool.xor_false]
    cases pf.x0 s <;> cases pf.A (vbasis up) s <;> cases (c1' && pf.N p s) <;> rfl
  have hΨ_uq_b : vxor (pf.Ψ (vbasis uq)) pf.x0 = vxor (pf.A (vbasis uq)) (vscale c2' (pf.N q)) := by
    rw [hΨ_split (vbasis uq), hgStar_p (vbasis uq), hgStar_q (vbasis uq)]
    have hD2_uq : D2 (vbasis uq) = c2' := by
      dsimp only [D2]
      rw [vdot_vbasis_right, hdp2_hi uq (Nat.le_refl _), Bool.false_xor]
      have hup0 : vbasis uq up = false := by simp [vbasis, hup_ne_uq.symm]
      rw [hup0, Bool.false_and, Bool.and_false, Bool.false_xor]
      rw [xorFin_congr (g := fun _ => false) fun j => by simp [vbasis, (huL_uq j).symm]]
      rw [xorFin_zero (r - 1), Bool.xor_false]
    have hxf : vxorFin (r - 1) (fun j => vscale (vbasis uq (uL p q hpq j) && vbasis uq (uR p q hpq j)) (pf.N (cgate p q hpq j))) = vzero :=
      funext fun s => by
        simp only [vxorFin, vzero]
        rw [xorFin_congr (g := fun _ => false) fun j => by simp [vbasis, (huL_uq j).symm, vscale_false, vzero]]
        exact xorFin_zero (r - 1)
    rw [hD2_uq, hxf]
    funext s; simp only [vxor, vbasis, hup_ne_uq.symm, decide_true, decide_false, vscale, vzero, Bool.false_and, Bool.true_and, Bool.xor_false, Bool.false_xor]
    cases pf.x0 s <;> cases pf.A (vbasis uq) s <;> cases (c2' && pf.N q s) <;> rfl
  have hd_gt_q : ∀ j : Fin (r - 1), q.val < (cgate p q hpq j).val →
      polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uR p q hpq j))) = true := by
    intro j hjq
    refine Classical.byContradiction fun hne => ?_
    have hd0 : polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uR p q hpq j))) = false := by
      cases h : polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uR p q hpq j)))
      · rfl
      · exact False.elim (hne h)
    -- Show `A e_{uL j}` is orthogonal to ALL clean `A e_m`, to `v_p`, and to `v_q`, hence to ALL `A e_u`!
    have horth_clean : ∀ (i : Fin (r - 1)),
        polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uL p q hpq i))) = false ∧
        polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uR p q hpq i))) = false := by
      intro i
      by_cases hij : i = j
      · subst hij; exact ⟨polar_diag h0 _, hd0⟩
      · exact ⟨(hdeg2_E0 j i (Ne.symm hij)).1, (hdeg2_E0 j i (Ne.symm hij)).2.1⟩
    have horth_vp : polar h0 (pf.A (vbasis (uL p q hpq j))) (vxor (pf.A (vbasis up)) (vscale c1' (pf.N p))) = false := by
      rw [polar_symm, ← hΨ_up_b]
      exact hflip_hi j (uL p q hpq j) (Or.inl rfl) (by omega) (vbasis up)
        (by simp [vbasis, (huL_up j).symm]) (by simp [vbasis, (huR_up j).symm]) (Or.inl hjq)
    have horth_vq : polar h0 (pf.A (vbasis (uL p q hpq j))) (vxor (pf.A (vbasis uq)) (vscale c2' (pf.N q))) = false := by
      rw [polar_symm, ← hΨ_uq_b]
      exact hflip_hi j (uL p q hpq j) (Or.inl rfl) (by omega) (vbasis uq)
        (by simp [vbasis, (huL_uq j).symm]) (by simp [vbasis, (huR_uq j).symm]) (Or.inl hjq)
    have horth_Nq : polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.N q) = false := by
      rw [pf.hN_def q, vec_eq_vxorFin_vbasis (pf.fb q), lin_vxorFin pf.A pf.hA_lin hA0, polar_symm, polar_vxorFin_left hq0]
      rw [xorFin_congr (g := fun _ => false) fun u => by
        rw [lin_vscale pf.A hA0, polar_vscale_left, polar_symm]
        rcases coord_decomp hpq u with rfl | rfl | ⟨i, rfl | rfl⟩
        · have h0 : pf.fb q up = false := pf.hfb_tri q up (by rw [hB_up]; omega)
          rw [h0]; rfl
        · have h0 : pf.fb q uq = false := pf.hfb_tri q uq (by rw [hB_uq]; omega)
          rw [h0]; rfl
        · rw [(horth_clean i).1, Bool.and_false]
        · rw [(horth_clean i).2, Bool.and_false]]
      exact xorFin_zero (2 * r)
    have horth_uq : polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis uq)) = false := by
      rw [polar_linear_right hq0, polar_symm h0 _ (vscale c2' (pf.N q)), polar_vscale_left, polar_symm h0 (pf.N q),
          horth_Nq, Bool.and_false, Bool.xor_false] at horth_vq
      exact horth_vq
    have horth_Np : polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.N p) = false := by
      rw [pf.hN_def p, vec_eq_vxorFin_vbasis (pf.fb p), lin_vxorFin pf.A pf.hA_lin hA0, polar_symm, polar_vxorFin_left hq0]
      rw [xorFin_congr (g := fun _ => false) fun u => by
        rw [lin_vscale pf.A hA0, polar_vscale_left, polar_symm]
        rcases coord_decomp hpq u with rfl | rfl | ⟨i, rfl | rfl⟩
        · have h0 : pf.fb p up = false := pf.hfb_tri p up (by rw [hB_up]; omega)
          rw [h0]; rfl
        · rw [horth_uq, Bool.and_false]
        · rw [(horth_clean i).1, Bool.and_false]
        · rw [(horth_clean i).2, Bool.and_false]]
      exact xorFin_zero (2 * r)
    have horth_up : polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis up)) = false := by
      rw [polar_linear_right hq0, polar_symm h0 _ (vscale c1' (pf.N p)), polar_vscale_left, polar_symm h0 (pf.N p),
          horth_Np, Bool.and_false, Bool.xor_false] at horth_vp
      exact horth_vp
    have hzero : pf.A (vbasis (uL p q hpq j)) = vzero := hpol_A_zero _ fun m => by
      rcases coord_decomp hpq m with rfl | rfl | ⟨i, rfl | rfl⟩
      · exact horth_up
      · exact horth_uq
      · exact (horth_clean i).1
      · exact (horth_clean i).2
    have hv0 : vbasis (uL p q hpq j) = vzero := by
      have := congrArg pf.M hzero; rwa [pf.hMA, hM0] at this
    have := congrFun hv0 (uL p q hpq j); simp [vbasis, vzero] at this
  -- Now prove `pf.N q = vzero`!
  have hNq_zero : pf.N q = vzero := by
    obtain ⟨s, hs_hi, hs_ne⟩ := hD2_nonconst
    have hs_uq : s uq = false := hs_hi uq (Nat.le_refl _)
    -- First show `polar h0 (pf.N q) (A e_k) = false` for all clean `k` with `cgate (blk k) > q`!
    have hpol_Nq_hi : ∀ (j : Fin (r - 1)) (k : Fin (2 * r)),
        (k = uL p q hpq j ∨ k = uR p q hpq j) → q.val < (cgate p q hpq j).val →
        polar h0 (pf.N q) (pf.A (vbasis k)) = false := by
      intro j k hk hjq
      have hL_ge : uq.val ≤ (uL p q hpq j).val := by
        dsimp only [uL, uq, uqIdx, cgate] at hjq ⊢
        by_cases a1 : j.val < p.val <;> by_cases a2 : j.val + 1 < q.val <;>
          simp only [a1, a2, ↓reduceIte] at hjq ⊢ <;> omega
      have hR_ge : uq.val ≤ (uR p q hpq j).val := by dsimp only [uR]; omega
      have hsL : s (uL p q hpq j) = false := hs_hi _ hL_ge
      have hsR : s (uR p q hpq j) = false := hs_hi _ hR_ge
      have h1 := hflip_hi j k hk (by omega) s hsL hsR (Or.inl hjq)
      have h2 := hflip_hi j k hk (by omega) (vxor s (vbasis uq))
        (by simp [vxor, vbasis, hsL, (huL_uq j).symm])
        (by simp [vxor, vbasis, hsR, (huR_uq j).symm]) (Or.inl hjq)
      have h3 := hflip_hi j k hk (by omega) (vbasis uq)
        (by simp [vbasis, (huL_uq j).symm]) (by simp [vbasis, (huR_uq j).symm]) (Or.inl hjq)
      -- Compute `vxor (pf.Ψ (vxor s (vbasis uq))) (pf.Ψ s)`!
      have hdiff_s : vxor (pf.Ψ (vxor s (vbasis uq))) (pf.Ψ s) =
          vxor (pf.A (vbasis uq)) (vscale (D2 s) (pf.N q)) := by
        have hcg_eq : ∀ i : Fin (r - 1),
            (vxor s (vbasis uq) (uL p q hpq i) && vxor s (vbasis uq) (uR p q hpq i)) =
            (s (uL p q hpq i) && s (uR p q hpq i)) := fun i => by
          simp [vxor, vbasis, (huL_uq i).symm, (huR_uq i).symm]
        have hD1_eq : D1 (vxor s (vbasis uq)) = D1 s := by
          dsimp only [D1]; congr 2
          · rw [vdot_xor_right, vdot_vbasis_right, hdp1_hi uq (by omega), Bool.xor_false]
          · exact xorFin_congr fun i => by rw [hcg_eq i]
        have hgp_eq : pf.gStar (vxor s (vbasis uq)) p = pf.gStar s p := by
          rw [hgStar_p, hgStar_p]; simp [vxor, vbasis, hup_ne_uq.symm, hD1_eq]
        have hD2_eq : D2 (vxor s (vbasis uq)) = D2 s := by
          dsimp only [D2]; congr 2
          · rw [vdot_xor_right, vdot_vbasis_right, hdp2_hi uq (Nat.le_refl _), Bool.xor_false]
          · congr 1
            · simp [vxor, vbasis, hup_ne_uq.symm, hD1_eq]
            · exact xorFin_congr fun i => by rw [hcg_eq i]
        have hgq1 : pf.gStar (vxor s (vbasis uq)) q = D2 s := by
          rw [hgStar_q, hD2_eq]; simp [vxor, vbasis, hs_uq]
        have hgq0 : pf.gStar s q = false := by rw [hgStar_q, hs_uq]; rfl
        rw [hΨ_split (vxor s (vbasis uq)), hΨ_split s, pf.hA_lin, hgp_eq, hgq1, hgq0, vscale_false, vxor_zero_left]
        have hxf : vxorFin (r - 1) (fun i => vscale (vxor s (vbasis uq) (uL p q hpq i) && vxor s (vbasis uq) (uR p q hpq i)) (pf.N (cgate p q hpq i))) =
            vxorFin (r - 1) (fun i => vscale (s (uL p q hpq i) && s (uR p q hpq i)) (pf.N (cgate p q hpq i))) :=
          funext fun u => by simp only [vxorFin]; exact xorFin_congr fun i => by rw [hcg_eq i]
        rw [hxf]
        funext u; simp only [vxor]
        generalize pf.x0 u = a; generalize pf.A s u = b; generalize pf.A (vbasis uq) u = c
        generalize vscale (pf.gStar s p) (pf.N p) u = d; generalize vscale (D2 s) (pf.N q) u = e
        generalize vxorFin (r - 1) (fun i => vscale (s (uL p q hpq i) && s (uR p q hpq i)) (pf.N (cgate p q hpq i))) u = f
        cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
      have hcomb : polar h0 (vscale (xor (D2 s) c2') (pf.N q)) (pf.A (vbasis k)) = false := by
        have hvec : vscale (xor (D2 s) c2') (pf.N q) =
            vxor (vxor (vxor (pf.Ψ (vxor s (vbasis uq))) pf.x0) (vxor (pf.Ψ s) pf.x0))
                 (vxor (pf.Ψ (vbasis uq)) pf.x0) := by
          have h12 : vxor (vxor (pf.Ψ (vxor s (vbasis uq))) pf.x0) (vxor (pf.Ψ s) pf.x0) =
              vxor (pf.Ψ (vxor s (vbasis uq))) (pf.Ψ s) := by
            funext u; simp only [vxor]
            cases pf.Ψ (vxor s (vbasis uq)) u <;> cases pf.Ψ s u <;> cases pf.x0 u <;> rfl
          rw [h12, hdiff_s, hΨ_uq_b]
          funext u; simp only [vxor, vscale]
          cases pf.A (vbasis uq) u <;> cases D2 s <;> cases c2' <;> cases pf.N q u <;> rfl
        rw [hvec, hq0.polar_linear_left, hq0.polar_linear_left, h1, h2, h3]; rfl
      rw [polar_vscale_left] at hcomb
      cases hd : D2 s <;> cases hc : c2' <;> simp [hd, hc] at hs_ne hcomb ⊢
      · exact hcomb
      · exact hcomb
    -- Since `fb q` is only supported on clean coords `> q` and `d j = true` for `j > q`, `fb q = vzero`!
    have hfbq_zero : pf.fb q = vzero := by
      funext u
      rcases coord_decomp hpq u with rfl | rfl | ⟨j, rfl | rfl⟩
      · exact pf.hfb_tri q up (by rw [hB_up]; omega)
      · exact pf.hfb_tri q uq (by rw [hB_uq]; omega)
      · by_cases hjq : q.val < (cgate p q hpq j).val
        · have h0 := hpol_Nq_hi j (uR p q hpq j) (Or.inr rfl) hjq
          rw [pf.hN_def q, vec_eq_vxorFin_vbasis (pf.fb q), lin_vxorFin pf.A pf.hA_lin hA0, polar_vxorFin_left hq0] at h0
          rw [xorFin_single (uL p q hpq j) _ (fun w hw => by
            rw [lin_vscale pf.A hA0, polar_vscale_left]
            rcases coord_decomp hpq w with rfl | rfl | ⟨i, rfl | rfl⟩
            · rw [pf.hfb_tri q up (by rw [hB_up]; omega)]; rfl
            · rw [pf.hfb_tri q uq (by rw [hB_uq]; omega)]; rfl
            · have hij : i ≠ j := fun e => hw (by rw [e])
              rw [(hdeg2_E0 i j hij).2.1, Bool.and_false]
            · by_cases hij : i = j
              · subst hij; rw [polar_diag, Bool.and_false]
              · rw [(hdeg2_E0 i j hij).2.2.2, Bool.and_false])] at h0
          rw [lin_vscale pf.A hA0, polar_vscale_left, hd_gt_q j hjq, Bool.and_true] at h0
          exact h0
        · exact pf.hfb_tri q (uL p q hpq j) (by have hB := (hB_clean j).1; omega)
      · by_cases hjq : q.val < (cgate p q hpq j).val
        · have h0 := hpol_Nq_hi j (uL p q hpq j) (Or.inl rfl) hjq
          rw [pf.hN_def q, vec_eq_vxorFin_vbasis (pf.fb q), lin_vxorFin pf.A pf.hA_lin hA0, polar_vxorFin_left hq0] at h0
          rw [xorFin_single (uR p q hpq j) _ (fun w hw => by
            rw [lin_vscale pf.A hA0, polar_vscale_left]
            rcases coord_decomp hpq w with rfl | rfl | ⟨i, rfl | rfl⟩
            · rw [pf.hfb_tri q up (by rw [hB_up]; omega)]; rfl
            · rw [pf.hfb_tri q uq (by rw [hB_uq]; omega)]; rfl
            · by_cases hij : i = j
              · subst hij; rw [polar_diag, Bool.and_false]
              · rw [(hdeg2_E0 i j hij).1, Bool.and_false]
            · have hij : i ≠ j := fun e => hw (by rw [e])
              rw [(hdeg2_E0 i j hij).2.2.1, Bool.and_false])] at h0
          rw [lin_vscale pf.A hA0, polar_vscale_left, polar_symm, hd_gt_q j hjq, Bool.and_true] at h0
          exact h0
        · exact pf.hfb_tri q (uR p q hpq j) (by have hB := (hB_clean j).2; omega)
    rw [pf.hN_def q, hfbq_zero, hA0]
  -- Prove `γ q = true` via `unused_zerofb_gate_contra`!
  have hγq : γ q = true := by
    cases hγ : γ q
    · exfalso
      have hfbq0 : pf.fb q = vzero := by
        have := congrArg pf.M (pf.hN_def q); rw [pf.hMA, hNq_zero, hM0] at this; exact this.symm
      have hαβq : ∀ i : Fin (r + 1), α i q = false ∧ β i q = false := by
        intro i
        rcases cgate_surj hpq i with rfl | rfl | ⟨j, rfl⟩
        · exact htri p q (by omega)
        · exact htri q q (Nat.le_refl _)
        · have hL := congrFun hfbq0 (uL p q hpq j)
          have hR := congrFun hfbq0 (uR p q hpq j)
          rw [pf.hfb_spec q (uL p q hpq j)] at hL
          rw [pf.hfb_spec q (uR p q hpq j)] at hR
          have hL1 : (pf.basisRow (uL p q hpq j)).val % 2 == 0 := by rw [(hB_clean j).1]; simp
          have hR1 : ((pf.basisRow (uR p q hpq j)).val % 2 == 0) = false := by rw [(hB_clean j).2]; simp
          have hL2 : (⟨(pf.basisRow (uL p q hpq j)).val / 2, by omega⟩ : Fin (r + 1)) = cgate p q hpq j :=
            Fin.ext (by dsimp only; rw [(hB_clean j).1]; omega)
          have hR2 : (⟨(pf.basisRow (uR p q hpq j)).val / 2, by omega⟩ : Fin (r + 1)) = cgate p q hpq j :=
            Fin.ext (by dsimp only; rw [(hB_clean j).2]; omega)
          simp only [hL1, ↓reduceIte, hL2] at hL
          simp only [hR1, Bool.false_eq_true, ↓reduceIte, hR2] at hR
          exact ⟨hL, hR⟩
      have hh0_no : Aff (addWires (vecInputs (2 * r)) (fun i : Fin r => gs (removeIdx q i))) h0 := by
        have heq : h0 = fun x => xor c0 (xor (vdot a0 x) (xorFin r (fun i => γ (removeIdx q i) && gs (removeIdx q i) x))) := by
          rw [hh0_eq]; funext x; congr 2
          exact xorFin_removeIdx q (fun i => γ i && gs i x) (by rw [hγ]; rfl)
        rw [heq]; exact aff_of_decomp c0 a0 (fun i => γ (removeIdx q i))
      exact unused_zerofb_gate_contra hr gs cL cR aL aR α β htri hgi hq0 hq1 hnd0 hnd1 hnd01 hLu hRv hh1_1 q hαβq hh0_no
    · rfl
  -- **STEP 5: Master Identity for Gate `q` (Exact `A e_{uq}` Pairings)!**
  have hmaster_q : ∀ t : Vec (2 * r), t uq = false →
      polar h0 (vxor (pf.Ψ t) pf.x0) (pf.A (vbasis uq)) = xor (D2 t) c2' := by
    intro t htq
    have hcg_eq : ∀ i : Fin (r - 1),
        (vxor t (vbasis uq) (uL p q hpq i) && vxor t (vbasis uq) (uR p q hpq i)) =
        (t (uL p q hpq i) && t (uR p q hpq i)) := fun i => by
      simp [vxor, vbasis, (huL_uq i).symm, (huR_uq i).symm]
    have hD1_eq : D1 (vxor t (vbasis uq)) = D1 t := by
      dsimp only [D1]; congr 2
      · rw [vdot_xor_right, vdot_vbasis_right, hdp1_hi uq (by omega), Bool.xor_false]
      · exact xorFin_congr fun i => by rw [hcg_eq i]
    have hgp_eq : pf.gStar (vxor t (vbasis uq)) p = pf.gStar t p := by
      rw [hgStar_p, hgStar_p]; simp [vxor, vbasis, hup_ne_uq.symm, hD1_eq]
    have hD2_eq : D2 (vxor t (vbasis uq)) = D2 t := by
      dsimp only [D2]; congr 2
      · rw [vdot_xor_right, vdot_vbasis_right, hdp2_hi uq (Nat.le_refl _), Bool.xor_false]
      · congr 1
        · simp [vxor, vbasis, hup_ne_uq.symm, hD1_eq]
        · exact xorFin_congr fun i => by rw [hcg_eq i]
    have hgq1 : pf.gStar (vxor t (vbasis uq)) q = D2 t := by
      rw [hgStar_q, hD2_eq]; simp [vxor, vbasis, htq]
    have hgq0 : pf.gStar t q = false := by rw [hgStar_q, htq]; rfl
    have hΨ_uq : pf.Ψ (vxor t (vbasis uq)) = vxor (pf.Ψ t) (pf.A (vbasis uq)) := by
      rw [hΨ_split (vxor t (vbasis uq)), hΨ_split t, pf.hA_lin, hgp_eq, hNq_zero]
      simp only [hvscale_zero, vxor_zero_left]
      have hxf : vxorFin (r - 1) (fun i => vscale (vxor t (vbasis uq) (uL p q hpq i) && vxor t (vbasis uq) (uR p q hpq i)) (pf.N (cgate p q hpq i))) =
          vxorFin (r - 1) (fun i => vscale (t (uL p q hpq i) && t (uR p q hpq i)) (pf.N (cgate p q hpq i))) :=
        funext fun s => by simp only [vxorFin]; exact xorFin_congr fun i => by rw [hcg_eq i]
      rw [hxf]
      funext s; simp only [vxor]
      generalize pf.x0 s = a; generalize pf.A t s = b; generalize pf.A (vbasis uq) s = c
      generalize (vscale (pf.gStar t p) (pf.N p) s ^^
        vxorFin (r - 1) (fun i => vscale (t (uL p q hpq i) && t (uR p q hpq i)) (pf.N (cgate p q hpq i))) s) = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    have hdiff_t : xor (h0 (pf.Ψ (vxor t (vbasis uq)))) (h0 (pf.Ψ t)) = xor (vdot a0 (pf.A (vbasis uq))) (D2 t) := by
      rw [hh0_Ψ (vxor t (vbasis uq)), hh0_Ψ t, hΨ_uq, vdot_xor_right, hgp_eq, hgq1, hgq0, hγq]
      have hxf : xorFin (r - 1) (fun i => γ (cgate p q hpq i) && (vxor t (vbasis uq) (uL p q hpq i) && vxor t (vbasis uq) (uR p q hpq i))) =
          xorFin (r - 1) (fun i => γ (cgate p q hpq i) && (t (uL p q hpq i) && t (uR p q hpq i))) :=
        xorFin_congr fun i => by rw [hcg_eq i]
      rw [hxf]
      simp only [Bool.true_and, Bool.and_false, Bool.false_xor]
      generalize c0 = a; generalize vdot a0 (pf.Ψ t) = b; generalize vdot a0 (pf.A (vbasis uq)) = c
      generalize (γ p && pf.gStar t p) = d; generalize D2 t = e
      generalize xorFin (r - 1) (fun i => γ (cgate p q hpq i) && (t (uL p q hpq i) && t (uR p q hpq i))) = f
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
    have hdiff_0 : xor (h0 (vxor pf.x0 (pf.A (vbasis uq)))) (h0 pf.x0) = xor (vdot a0 (pf.A (vbasis uq))) c2' := by
      have hΨ_uq0 : pf.Ψ (vbasis uq) = vxor pf.x0 (pf.A (vbasis uq)) := by
        have h := hΨ_uq_b; rw [hNq_zero, hvscale_zero, vxor_zero_right] at h
        have := congrArg (vxor pf.x0) h
        have hl : vxor pf.x0 (vxor (pf.Ψ (vbasis uq)) pf.x0) = pf.Ψ (vbasis uq) := by
          funext s; simp only [vxor]; cases pf.x0 s <;> cases pf.Ψ (vbasis uq) s <;> rfl
        rw [hl] at this; exact this
      rw [← hΨ_uq0, ← hΨ_zero, hh0_Ψ (vbasis uq), hh0_Ψ vzero, hΨ_uq0, hΨ_zero, vdot_xor_right,
          hgStar_p (vbasis uq), hgStar_q (vbasis uq), hgStar_p vzero, hgStar_q vzero, hγq]
      have hD2_b : D2 (vbasis uq) = c2' := by
        dsimp only [D2]
        rw [vdot_vbasis_right, hdp2_hi uq (Nat.le_refl _), Bool.false_xor]
        have hup0 : vbasis uq up = false := by simp [vbasis, hup_ne_uq.symm]
        rw [hup0, Bool.false_and, Bool.and_false, Bool.false_xor]
        rw [xorFin_congr (g := fun _ => false) fun j => by simp [vbasis, (huL_uq j).symm]]
        rw [xorFin_zero (r - 1), Bool.xor_false]
      have hup0 : vbasis uq up = false := by simp [vbasis, hup_ne_uq.symm]
      have hxf1 : xorFin (r - 1) (fun j => γ (cgate p q hpq j) && (vbasis uq (uL p q hpq j) && vbasis uq (uR p q hpq j))) = false := by
        rw [xorFin_congr (g := fun _ => false) fun j => by simp [vbasis, (huL_uq j).symm]]
        exact xorFin_zero (r - 1)
      have hxf0 : xorFin (r - 1) (fun j => γ (cgate p q hpq j) && ((vzero : Vec (2 * r)) (uL p q hpq j) && (vzero : Vec (2 * r)) (uR p q hpq j))) = false := by
        rw [xorFin_congr (g := fun _ => false) fun j => by simp [vzero]]
        exact xorFin_zero (r - 1)
      rw [hD2_b, hup0, hxf1, hxf0]
      simp [vbasis, vzero]
      generalize c0 = a; generalize vdot a0 pf.x0 = b; generalize vdot a0 (pf.A (vbasis uq)) = c; generalize c2' = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    rw [hΨ_uq] at hdiff_t
    have hpt : polar h0 (pf.Ψ t) (pf.A (vbasis uq)) =
        xor (xor (h0 (vxor (pf.Ψ t) (pf.A (vbasis uq)))) (h0 (pf.Ψ t)))
            (xor (h0 (pf.A (vbasis uq))) (h0 vzero)) := by
      dsimp only [polar]
      generalize h0 (vxor (pf.Ψ t) (pf.A (vbasis uq))) = a; generalize h0 (pf.Ψ t) = b
      generalize h0 (pf.A (vbasis uq)) = c; generalize h0 vzero = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    have hp0 : polar h0 pf.x0 (pf.A (vbasis uq)) =
        xor (xor (h0 (vxor pf.x0 (pf.A (vbasis uq)))) (h0 pf.x0))
            (xor (h0 (pf.A (vbasis uq))) (h0 vzero)) := by
      dsimp only [polar]
      generalize h0 (vxor pf.x0 (pf.A (vbasis uq))) = a; generalize h0 pf.x0 = b
      generalize h0 (pf.A (vbasis uq)) = c; generalize h0 vzero = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    rw [hq0.polar_linear_left, hpt, hp0, hdiff_t, hdiff_0]
    generalize vdot a0 (pf.A (vbasis uq)) = d0; generalize xor (h0 (pf.A (vbasis uq))) (h0 vzero) = d1
    generalize D2 t = e1; generalize c2' = e2
    cases d0 <;> cases d1 <;> cases e1 <;> cases e2 <;> rfl
  -- Specialize `hmaster_q`:
  have hpol_clean_uq : ∀ (m : Fin (2 * r)), m ≠ up → m ≠ uq →
      polar h0 (pf.A (vbasis m)) (pf.A (vbasis uq)) = dp2 m := by
    intro m hm_p hm_q
    have hm := hmaster_q (vbasis m) (by simp [vbasis, hm_q])
    have hΨ_m : vxor (pf.Ψ (vbasis m)) pf.x0 = pf.A (vbasis m) := by
      rw [hΨ_E0 (vbasis m) (by simp [vbasis, hm_p]) (by simp [vbasis, hm_q])]
      have hxf : vxorFin (r - 1) (fun j => vscale (vbasis m (uL p q hpq j) && vbasis m (uR p q hpq j)) (pf.N (cgate p q hpq j))) = vzero :=
        funext fun s => by
          simp only [vxorFin, vzero]
          rw [xorFin_congr (g := fun _ => false) fun j => by
            by_cases h1 : m = uL p q hpq j
            · have h2 : m ≠ uR p q hpq j := by rw [h1]; exact uL_ne_uR_any hpq j j
              simp [vbasis, h2, vscale_false, vzero]
            · simp [vbasis, h1, vscale_false, vzero]]
          exact xorFin_zero (r - 1)
      rw [hxf, vxor_zero_right]
      funext s; simp only [vxor]; cases pf.x0 s <;> cases pf.A (vbasis m) s <;> rfl
    have hD2_m : D2 (vbasis m) = xor c2' (dp2 m) := by
      dsimp only [D2]; rw [vdot_vbasis_right]
      have hup0 : vbasis m up = false := by simp [vbasis, hm_p]
      rw [hup0, Bool.false_and, Bool.and_false, Bool.false_xor]
      rw [xorFin_congr (g := fun _ => false) fun j => by
        by_cases h1 : m = uL p q hpq j
        · have h2 : m ≠ uR p q hpq j := by rw [h1]; exact uL_ne_uR_any hpq j j
          simp [vbasis, h2]
        · simp [vbasis, h1]]
      rw [xorFin_zero (r - 1), Bool.xor_false]
    rw [hΨ_m, hD2_m] at hm
    generalize c2' = c at hm; generalize dp2 m = d at hm ⊢
    generalize polar h0 (pf.A (vbasis m)) (pf.A (vbasis uq)) = x at hm ⊢
    cases c <;> cases d <;> cases x <;> simp at hm ⊢
  have hpol_Nc_uq : ∀ j : Fin (r - 1),
      polar h0 (pf.N (cgate p q hpq j)) (pf.A (vbasis uq)) = pf.fbD2 (cgate p q hpq j) := by
    intro j
    let t := vxor (vbasis (uL p q hpq j)) (vbasis (uR p q hpq j))
    have htp : t up = false := by simp [t, vxor, vbasis, huL_up j, huR_up j]
    have htq : t uq = false := by simp [t, vxor, vbasis, huL_uq j, huR_uq j]
    have hm := hmaster_q t htq
    have ht_g : ∀ i : Fin (r - 1), (t (uL p q hpq i) && t (uR p q hpq i)) = decide (i = j) := by
      intro i
      by_cases hij : i = j
      · subst hij; have hLR := uL_ne_uR_any hpq i i; simp [t, vxor, vbasis, hLR, hLR.symm]
      · have h1 : uL p q hpq j ≠ uL p q hpq i := fun e => hij (uL_inj hpq e).symm
        have h2 : uR p q hpq j ≠ uL p q hpq i := (uL_ne_uR_any hpq i j).symm
        simp [t, vxor, vbasis, hij, h1, h2]
    have hΨ_t : vxor (pf.Ψ t) pf.x0 =
        vxor (pf.A (vbasis (uL p q hpq j))) (vxor (pf.A (vbasis (uR p q hpq j))) (pf.N (cgate p q hpq j))) := by
      rw [hΨ_E0 t htp htq, pf.hA_lin]
      have hxf : vxorFin (r - 1) (fun i => vscale (t (uL p q hpq i) && t (uR p q hpq i)) (pf.N (cgate p q hpq i))) =
          pf.N (cgate p q hpq j) := funext fun s => by
        simp only [vxorFin]
        rw [xorFin_single j _ (fun i hi => by rw [ht_g i]; simp [hi, vscale_false, vzero])]
        rw [ht_g j]; simp [vscale_true]
      rw [hxf]
      funext s; simp only [vxor]
      cases pf.x0 s <;> cases pf.A (vbasis (uL p q hpq j)) s <;> cases pf.A (vbasis (uR p q hpq j)) s <;> cases pf.N (cgate p q hpq j) s <;> rfl
    have hD2_t : D2 t = xor c2' (xor (xor (dp2 (uL p q hpq j)) (dp2 (uR p q hpq j))) (pf.fbD2 (cgate p q hpq j))) := by
      dsimp only [D2]; rw [htp, Bool.false_and, Bool.and_false, Bool.false_xor]
      rw [vdot_xor_right, vdot_vbasis_right, vdot_vbasis_right]
      rw [xorFin_single j _ (fun i hi => by rw [ht_g i]; simp [hi])]
      rw [ht_g j]; simp
    rw [hΨ_t, hD2_t, hq0.polar_linear_left, hq0.polar_linear_left,
        hpol_clean_uq (uL p q hpq j) (uL_ne_up hpq j) (uL_ne_uq hpq j),
        hpol_clean_uq (uR p q hpq j) (uR_ne_up hpq j) (uR_ne_uq hpq j)] at hm
    generalize dp2 (uL p q hpq j) = a at hm; generalize dp2 (uR p q hpq j) = b at hm
    generalize c2' = c at hm; generalize pf.fbD2 (cgate p q hpq j) = d at hm ⊢
    generalize polar h0 (pf.N (cgate p q hpq j)) (pf.A (vbasis uq)) = e at hm ⊢
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp at hm ⊢
  have hpol_Np_uq_and_up_uq :
      polar h0 (pf.N p) (pf.A (vbasis uq)) = pf.fbD2 p ∧
      polar h0 (pf.A (vbasis up)) (pf.A (vbasis uq)) = dp2 up := by
    obtain ⟨s, hs_hi, hs_ne⟩ := hD1_nonconst
    have hs_up : s up = false := hs_hi up (Nat.le_refl _)
    have hs_uq : s uq = false := hs_hi uq (by omega)
    have h1 := hmaster_q s hs_uq
    have h2 := hmaster_q (vxor s (vbasis up)) (by simp [vxor, vbasis, hs_uq, hup_ne_uq])
    have h3 := hmaster_q (vbasis up) (by simp [vbasis, hup_ne_uq])
    have hcg_eq : ∀ i : Fin (r - 1),
        (vxor s (vbasis up) (uL p q hpq i) && vxor s (vbasis up) (uR p q hpq i)) =
        (s (uL p q hpq i) && s (uR p q hpq i)) := fun i => by
      simp [vxor, vbasis, (huL_up i).symm, (huR_up i).symm]
    have hD1_eq : D1 (vxor s (vbasis up)) = D1 s := by
      dsimp only [D1]; congr 2
      · rw [vdot_xor_right, vdot_vbasis_right, hdp1_hi up (Nat.le_refl _), Bool.xor_false]
      · exact xorFin_congr fun i => by rw [hcg_eq i]
    have hdiff_Ψ : vxor (pf.Ψ (vxor s (vbasis up))) (pf.Ψ s) =
        vxor (pf.A (vbasis up)) (vscale (D1 s) (pf.N p)) := by
      rw [hΨ_split (vxor s (vbasis up)), hΨ_split s, pf.hA_lin, hNq_zero]
      simp only [hvscale_zero, vxor_zero_left]
      have hgp1 : pf.gStar (vxor s (vbasis up)) p = D1 s := by rw [hgStar_p, hD1_eq]; simp [vxor, vbasis, hs_up]
      have hgp0 : pf.gStar s p = false := by rw [hgStar_p, hs_up]; rfl
      rw [hgp1, hgp0, vscale_false, vxor_zero_left]
      have hxf : vxorFin (r - 1) (fun i => vscale (vxor s (vbasis up) (uL p q hpq i) && vxor s (vbasis up) (uR p q hpq i)) (pf.N (cgate p q hpq i))) =
          vxorFin (r - 1) (fun i => vscale (s (uL p q hpq i) && s (uR p q hpq i)) (pf.N (cgate p q hpq i))) :=
        funext fun u => by simp only [vxorFin]; exact xorFin_congr fun i => by rw [hcg_eq i]
      rw [hxf]
      funext u; simp only [vxor]
      generalize pf.x0 u = a; generalize pf.A s u = b; generalize pf.A (vbasis up) u = c
      generalize vscale (D1 s) (pf.N p) u = d
      generalize vxorFin (r - 1) (fun i => vscale (s (uL p q hpq i) && s (uR p q hpq i)) (pf.N (cgate p q hpq i))) u = e
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
    have hD2_diff : xor (D2 (vxor s (vbasis up))) (D2 s) = xor (dp2 up) (pf.fbD2 p && D1 s) := by
      dsimp only [D2]
      rw [vdot_xor_right, vdot_vbasis_right, hs_up, Bool.false_and, Bool.and_false, Bool.false_xor]
      have hup1 : vxor s (vbasis up) up = true := by simp [vxor, vbasis, hs_up]
      rw [hup1, Bool.true_and, hD1_eq]
      have hxf : xorFin (r - 1) (fun i => pf.fbD2 (cgate p q hpq i) && (vxor s (vbasis up) (uL p q hpq i) && vxor s (vbasis up) (uR p q hpq i))) =
          xorFin (r - 1) (fun i => pf.fbD2 (cgate p q hpq i) && (s (uL p q hpq i) && s (uR p q hpq i))) :=
        xorFin_congr fun i => by rw [hcg_eq i]
      rw [hxf]
      generalize c2' = a; generalize vdot dp2 s = b; generalize dp2 up = c
      generalize (pf.fbD2 p && D1 s) = d
      generalize xorFin (r - 1) (fun i => pf.fbD2 (cgate p q hpq i) && (s (uL p q hpq i) && s (uR p q hpq i))) = e
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
    have hD2_up : D2 (vbasis up) = xor c2' (xor (dp2 up) (pf.fbD2 p && c1')) := by
      dsimp only [D2]; rw [vdot_vbasis_right]
      have hD1_up : D1 (vbasis up) = c1' := by
        dsimp only [D1]; rw [vdot_vbasis_right, hdp1_hi up (Nat.le_refl _), Bool.false_xor]
        rw [xorFin_congr (g := fun _ => false) fun i => by simp [vbasis, (huL_up i).symm]]
        rw [xorFin_zero (r - 1), Bool.xor_false]
      rw [hD1_up]
      rw [xorFin_congr (g := fun _ => false) fun i => by simp [vbasis, (huL_up i).symm]]
      rw [xorFin_zero (r - 1), Bool.xor_false]; simp [vbasis]
    rw [hΨ_up_b, hD2_up, hq0.polar_linear_left, polar_vscale_left] at h3
    have h12 : polar h0 (vxor (pf.A (vbasis up)) (vscale (D1 s) (pf.N p))) (pf.A (vbasis uq)) =
        xor (dp2 up) (pf.fbD2 p && D1 s) := by
      have hvec : vxor (pf.A (vbasis up)) (vscale (D1 s) (pf.N p)) =
          vxor (vxor (pf.Ψ (vxor s (vbasis up))) pf.x0) (vxor (pf.Ψ s) pf.x0) := by
        rw [← hdiff_Ψ]; funext u; simp only [vxor]
        cases pf.Ψ (vxor s (vbasis up)) u <;> cases pf.Ψ s u <;> cases pf.x0 u <;> rfl
      rw [hvec, hq0.polar_linear_left, h2, h1, ← hD2_diff]
      cases D2 (vxor s (vbasis up)) <;> cases D2 s <;> cases c2' <;> rfl
    rw [hq0.polar_linear_left, polar_vscale_left] at h12
    generalize polar h0 (pf.A (vbasis up)) (pf.A (vbasis uq)) = a at h3 h12 ⊢
    generalize polar h0 (pf.N p) (pf.A (vbasis uq)) = b at h3 h12 ⊢
    generalize dp2 up = c at h3 h12 ⊢; generalize pf.fbD2 p = d at h3 h12 ⊢
    generalize D1 s = e at h12 hs_ne; generalize c1' = f at h3 hs_ne; generalize c2' = g at h3
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> simp at h3 h12 hs_ne ⊢
  have hpol_uq_all : ∀ u : Fin (2 * r), u ≠ uq → polar h0 (pf.A (vbasis u)) (pf.A (vbasis uq)) = dp2 u := by
    intro u huq
    by_cases hup : u = up
    · subst hup; exact hpol_Np_uq_and_up_uq.2
    · exact hpol_clean_uq u hup huq
  -- **STEP 6: `A e_{up}` and `pf.N p` Pairings with Clean Coords + `d j = true` for `j > p`!**
  have hpol_up_hi : ∀ j : Fin (r - 1), p.val < (cgate p q hpq j).val →
      polar h0 (pf.A (vbasis up)) (pf.A (vbasis (uL p q hpq j))) = false ∧
      polar h0 (pf.A (vbasis up)) (pf.A (vbasis (uR p q hpq j))) = false := by
    obtain ⟨s, hs_hi, hs_ne⟩ := hD1_nonconst
    have hs_up : s up = false := hs_hi up (Nat.le_refl _)
    have hs_uq : s uq = false := hs_hi uq (by omega)
    have hhelper : ∀ (j : Fin (r - 1)) (k : Fin (2 * r)),
        (k = uL p q hpq j ∨ k = uR p q hpq j) → p.val < (cgate p q hpq j).val →
        polar h0 (pf.A (vbasis up)) (pf.A (vbasis k)) = false := by
      intro j k hk hjp
      have hL_ge : up.val ≤ (uL p q hpq j).val := by
        dsimp only [uL, up, upIdx, cgate] at hjp ⊢
        by_cases a1 : j.val < p.val <;> by_cases a2 : j.val + 1 < q.val <;>
          simp only [a1, a2, ↓reduceIte] at hjp ⊢ <;> omega
      have hR_ge : up.val ≤ (uR p q hpq j).val := by dsimp only [uR]; omega
      have hsL : s (uL p q hpq j) = false := hs_hi _ hL_ge
      have hsR : s (uR p q hpq j) = false := hs_hi _ hR_ge
      have h1 := hflip_hi j k hk hjp s hsL hsR (Or.inr hs_uq)
      have h2 := hflip_hi j k hk hjp (vxor s (vbasis up))
        (by simp [vxor, vbasis, hsL, (huL_up j).symm])
        (by simp [vxor, vbasis, hsR, (huR_up j).symm])
        (Or.inr (by simp [vxor, vbasis, hs_uq, hup_ne_uq]))
      have h3 := hflip_hi j k hk hjp (vbasis up)
        (by simp [vbasis, (huL_up j).symm]) (by simp [vbasis, (huR_up j).symm])
        (Or.inr (by simp [vbasis, hup_ne_uq]))
      have hcg_eq : ∀ i : Fin (r - 1),
          (vxor s (vbasis up) (uL p q hpq i) && vxor s (vbasis up) (uR p q hpq i)) =
          (s (uL p q hpq i) && s (uR p q hpq i)) := fun i => by
        simp [vxor, vbasis, (huL_up i).symm, (huR_up i).symm]
      have hD1_eq : D1 (vxor s (vbasis up)) = D1 s := by
        dsimp only [D1]; congr 2
        · rw [vdot_xor_right, vdot_vbasis_right, hdp1_hi up (Nat.le_refl _), Bool.xor_false]
        · exact xorFin_congr fun i => by rw [hcg_eq i]
      have hdiff_Ψ : vxor (pf.Ψ (vxor s (vbasis up))) (pf.Ψ s) =
          vxor (pf.A (vbasis up)) (vscale (D1 s) (pf.N p)) := by
        rw [hΨ_split (vxor s (vbasis up)), hΨ_split s, pf.hA_lin, hNq_zero]
        simp only [hvscale_zero, vxor_zero_left]
        have hgp1 : pf.gStar (vxor s (vbasis up)) p = D1 s := by rw [hgStar_p, hD1_eq]; simp [vxor, vbasis, hs_up]
        have hgp0 : pf.gStar s p = false := by rw [hgStar_p, hs_up]; rfl
        rw [hgp1, hgp0, vscale_false, vxor_zero_left]
        have hxf : vxorFin (r - 1) (fun i => vscale (vxor s (vbasis up) (uL p q hpq i) && vxor s (vbasis up) (uR p q hpq i)) (pf.N (cgate p q hpq i))) =
            vxorFin (r - 1) (fun i => vscale (s (uL p q hpq i) && s (uR p q hpq i)) (pf.N (cgate p q hpq i))) :=
          funext fun u => by simp only [vxorFin]; exact xorFin_congr fun i => by rw [hcg_eq i]
        rw [hxf]
        funext u; simp only [vxor]
        generalize pf.x0 u = a; generalize pf.A s u = b; generalize pf.A (vbasis up) u = c
        generalize vscale (D1 s) (pf.N p) u = d
        generalize vxorFin (r - 1) (fun i => vscale (s (uL p q hpq i) && s (uR p q hpq i)) (pf.N (cgate p q hpq i))) u = e
        cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
      rw [hΨ_up_b, hq0.polar_linear_left, polar_vscale_left] at h3
      have h12 : polar h0 (vxor (pf.A (vbasis up)) (vscale (D1 s) (pf.N p))) (pf.A (vbasis k)) = false := by
        have hvec : vxor (pf.A (vbasis up)) (vscale (D1 s) (pf.N p)) =
            vxor (vxor (pf.Ψ (vxor s (vbasis up))) pf.x0) (vxor (pf.Ψ s) pf.x0) := by
          rw [← hdiff_Ψ]; funext u; simp only [vxor]
          cases pf.Ψ (vxor s (vbasis up)) u <;> cases pf.Ψ s u <;> cases pf.x0 u <;> rfl
        rw [hvec, hq0.polar_linear_left, h2, h1]; rfl
      rw [hq0.polar_linear_left, polar_vscale_left] at h12
      generalize polar h0 (pf.A (vbasis up)) (pf.A (vbasis k)) = a at h3 h12 ⊢
      generalize polar h0 (pf.N p) (pf.A (vbasis k)) = b at h3 h12
      generalize D1 s = e at h12 hs_ne; generalize c1' = f at h3 hs_ne
      cases a <;> cases b <;> cases e <;> cases f <;> simp at h3 h12 hs_ne ⊢
    intro j hjp
    exact ⟨hhelper j (uL p q hpq j) (Or.inl rfl) hjp, hhelper j (uR p q hpq j) (Or.inr rfl) hjp⟩
  have hpol_Np_lo : ∀ j : Fin (r - 1), (cgate p q hpq j).val < p.val →
      polar h0 (pf.N p) (pf.A (vbasis (uL p q hpq j))) = (pf.fb p uq && dp2 (uL p q hpq j)) ∧
      polar h0 (pf.N p) (pf.A (vbasis (uR p q hpq j))) = (pf.fb p uq && dp2 (uR p q hpq j)) := by
    intro j hjp
    have haux : ∀ k : Fin (2 * r), (k = uL p q hpq j ∨ k = uR p q hpq j) →
        polar h0 (pf.N p) (pf.A (vbasis k)) = (pf.fb p uq && dp2 k) := by
      intro k hk
      have hNp_eq : pf.N p = vxorFin (2 * r) (fun u => pf.A (vscale (pf.fb p u) (vbasis u))) := by
        rw [pf.hN_def p, ← lin_vxorFin pf.A pf.hA_lin hA0, ← vec_eq_vxorFin_vbasis (pf.fb p)]
      rw [hNp_eq, polar_vxorFin_left hq0]
      rw [xorFin_single uq _ (fun u hu => by
        rw [lin_vscale pf.A hA0, polar_vscale_left]
        rcases coord_decomp hpq u with rfl | rfl | ⟨i, rfl | rfl⟩
        · rw [pf.hfb_tri p up (by rw [hB_up]; omega)]; rfl
        · exact False.elim (hu rfl)
        · by_cases hi : (cgate p q hpq i).val ≤ p.val
          · rw [pf.hfb_tri p (uL p q hpq i) (by have hB := (hB_clean i).1; omega)]; rfl
          · have hij : i ≠ j := fun e => by subst e; omega
            rcases hk with rfl | rfl
            · rw [(hdeg2_E0 i j hij).1, Bool.and_false]
            · rw [(hdeg2_E0 i j hij).2.1, Bool.and_false]
        · by_cases hi : (cgate p q hpq i).val ≤ p.val
          · rw [pf.hfb_tri p (uR p q hpq i) (by have hB := (hB_clean i).2; omega)]; rfl
          · have hij : i ≠ j := fun e => by subst e; omega
            rcases hk with rfl | rfl
            · rw [(hdeg2_E0 i j hij).2.2.1, Bool.and_false]
            · rw [(hdeg2_E0 i j hij).2.2.2, Bool.and_false])]
      rw [lin_vscale pf.A hA0, polar_vscale_left, polar_symm]
      have hk_ne_uq : k ≠ uq := by rcases hk with rfl | rfl; exact uL_ne_uq hpq j; exact uR_ne_uq hpq j
      rw [hpol_uq_all k hk_ne_uq]
    exact ⟨haux (uL p q hpq j) (Or.inl rfl), haux (uR p q hpq j) (Or.inr rfl)⟩
  -- **STEP 7: `d j = true` for ALL clean `j > p`, and at most ONE clean `j` has `d j = false`!**
  have hd_hi : ∀ j : Fin (r - 1), p.val < (cgate p q hpq j).val →
      polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uR p q hpq j))) = true := by
    intro j hjp
    refine Classical.byContradiction fun hne => ?_
    have hd0 : polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uR p q hpq j))) = false := by
      cases h : polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uR p q hpq j)))
      · rfl
      · exact False.elim (hne h)
    -- Choose nonzero `(cL, cR)` with `cL && dp2 (uL j) ^^ cR && dp2 (uR j) = false`!
    let cL' : Bool := if dp2 (uL p q hpq j) then dp2 (uR p q hpq j) else true
    let cR' : Bool := if dp2 (uL p q hpq j) then true else false
    let v : Vec (2 * r) := vxor (vscale cL' (vbasis (uL p q hpq j))) (vscale cR' (vbasis (uR p q hpq j)))
    have hv_nz : v ≠ vzero := by
      intro hv0
      have hLR := uL_ne_uR_any hpq j j
      have h1 := congrFun hv0 (uL p q hpq j)
      have h2 := congrFun hv0 (uR p q hpq j)
      dsimp only [v, cL', cR'] at h1 h2
      cases hdL : dp2 (uL p q hpq j) <;> cases hdR : dp2 (uR p q hpq j) <;>
        simp [hdL, hdR, vxor, vscale, vbasis, vzero, hLR, hLR.symm] at h1 h2
    have hAv0 : pf.A v = vzero := hpol_A_zero (pf.A v) fun m => by
      dsimp only [v]; rw [pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0,
        hq0.polar_linear_left, polar_vscale_left, polar_vscale_left]
      rcases coord_decomp hpq m with rfl | rfl | ⟨i, rfl | rfl⟩
      · rw [polar_symm, (hpol_up_hi j hjp).1, polar_symm, (hpol_up_hi j hjp).2]; simp
      · rw [hpol_uq_all (uL p q hpq j) (uL_ne_uq hpq j), hpol_uq_all (uR p q hpq j) (uR_ne_uq hpq j)]
        dsimp only [cL', cR']
        cases dp2 (uL p q hpq j) <;> cases dp2 (uR p q hpq j) <;> rfl
      · by_cases hij : i = j
        · subst hij; rw [polar_diag, polar_symm, hd0]; simp
        · rw [(hdeg2_E0 j i (Ne.symm hij)).1, (hdeg2_E0 j i (Ne.symm hij)).2.2.1]; simp
      · by_cases hij : i = j
        · subst hij; rw [hd0, polar_diag]; simp
        · rw [(hdeg2_E0 j i (Ne.symm hij)).2.1, (hdeg2_E0 j i (Ne.symm hij)).2.2.2]; simp
    have : v = vzero := by have := congrArg pf.M hAv0; rwa [pf.hMA, hM0] at this
    exact hv_nz this
  have hd_at_most_one : ∀ j1 j2 : Fin (r - 1), j1 ≠ j2 →
      polar h0 (pf.A (vbasis (uL p q hpq j1))) (pf.A (vbasis (uR p q hpq j1))) = false →
      polar h0 (pf.A (vbasis (uL p q hpq j2))) (pf.A (vbasis (uR p q hpq j2))) = false → False := by
    intro j1 j2 hne hd1 hd2
    -- 4-dim subspace `V = coordZeroSub fix` where only `{uL j1, uR j1, uL j2, uR j2}` are free!
    let fix : Fin (2 * r) → Bool := fun u =>
      !(decide (u = uL p q hpq j1) || decide (u = uR p q hpq j1) ||
        decide (u = uL p q hpq j2) || decide (u = uR p q hpq j2))
    let V := coordZeroSub fix
    have hV_len : 16 ≤ V.vecs.length := by
      rw [coordZeroSub_length, countFalse_eq_sumFin, sumFin_split_coords (by omega) hpq]
      have hfix_up : fix up = true := by
        simp [fix, (huL_up j1).symm, (huR_up j1).symm, (huL_up j2).symm, (huR_up j2).symm]
      have hfix_uq : fix uq = true := by
        simp [fix, (huL_uq j1).symm, (huR_uq j1).symm, (huL_uq j2).symm, (huR_uq j2).symm]
      have hsum_ge : 4 ≤ sumFin (r - 1) (fun j => (if fix (uL p q hpq j) then 0 else 1) + (if fix (uR p q hpq j) then 0 else 1)) := by
        have hsp : ∀ (n : Nat) (g : Fin n → Nat) (a b : Fin n), a ≠ b → g a + g b ≤ sumFin n g := by
          intro n; cases n with
          | zero => intro _ a; exact a.elim0
          | succ n =>
            intro g a b hab
            rw [sumFin_split_idx a g]
            have h1 : ∀ (k : Nat) (h : Fin k → Nat) (c : Fin k), h c ≤ sumFin k h := by
              intro k; cases k with
              | zero => intro _ c; exact c.elim0
              | succ k => intro h c; rw [sumFin_split_idx c h]; omega
            let b' : Fin n := compressIdx a b hab.symm
            have hb' := h1 n (fun j => g (removeIdx a j)) b'
            rw [removeIdx_compressIdx a b hab.symm] at hb'
            omega
        have h4 := hsp (r - 1) (fun j => (if fix (uL p q hpq j) then 0 else 1) + (if fix (uR p q hpq j) then 0 else 1)) j1 j2 hne
        have hL1 : fix (uL p q hpq j1) = false := by simp [fix]
        have hR1 : fix (uR p q hpq j1) = false := by simp [fix]
        have hL2 : fix (uL p q hpq j2) = false := by simp [fix]
        have hR2 : fix (uR p q hpq j2) = false := by simp [fix]
        rw [hL1, hR1, hL2, hR2] at h4; simp at h4; omega
      rw [hfix_up, hfix_uq]; simp only [↓reduceIte, Nat.add_zero, Nat.zero_add]
      exact Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hsum_ge)
    let f1 : Vec (2 * r) → Bool := fun v => polar h0 (pf.A v) (pf.A (vbasis up))
    let f2 : Vec (2 * r) → Bool := fun v => polar h0 (pf.A v) (pf.A (vbasis uq))
    have hf1 : ∀ x y, f1 (vxor x y) = xor (f1 x) (f1 y) := fun x y => by
      dsimp only [f1]; rw [pf.hA_lin, hq0.polar_linear_left]
    have hf2 : ∀ x y, f2 (vxor x y) = xor (f2 x) (f2 y) := fun x y => by
      dsimp only [f2]; rw [pf.hA_lin, hq0.polar_linear_left]
    let V1 := V.filterLinear f1 hf1
    let V2 := V1.filterLinear f2 hf2
    have hV2_len : 4 ≤ V2.vecs.length := by
      have h1 := V.filterLinear_length_ge f1 hf1
      have h2 := V1.filterLinear_length_ge f2 hf2
      dsimp only [V1, V2] at h1 h2 ⊢; omega
    have hex_nz : ∃ v ∈ V2.vecs, v ≠ vzero := by
      refine Classical.byContradiction fun hno => ?_
      have hle1 : V2.vecs.length ≤ 1 := by
        have := nodup_length_le V2.nodup (l2 := [vzero]) (fun v hv => by
          have hv0 : v = vzero := Classical.byContradiction fun hne => hno ⟨v, hv, hne⟩
          subst hv0; exact .head _)
        simpa using this
      omega
    obtain ⟨v, hv2, hv_nz⟩ := hex_nz
    have hv2' := List.mem_filter.mp hv2
    have hv1' := List.mem_filter.mp hv2'.1
    have hf1_0 : polar h0 (pf.A v) (pf.A (vbasis up)) = false := by simpa [f1] using hv1'.2
    have hf2_0 : polar h0 (pf.A v) (pf.A (vbasis uq)) = false := by simpa [f2] using hv2'.2
    have hvV := (mem_coordZeroSub_iff fix v).mp hv1'.1
    have hAv0 : pf.A v = vzero := hpol_A_zero (pf.A v) fun m => by
      rcases coord_decomp hpq m with rfl | rfl | ⟨i, rfl | rfl⟩
      · exact hf1_0
      · exact hf2_0
      · rw [vec_eq_vxorFin_vbasis v, lin_vxorFin pf.A pf.hA_lin hA0, polar_vxorFin_left hq0]
        rw [xorFin_congr (g := fun _ => false) fun u => by
          rw [lin_vscale pf.A hA0, polar_vscale_left]
          by_cases hu : fix u = true
          · rw [hvV u hu]; rfl
          · have hor : u = uL p q hpq j1 ∨ u = uR p q hpq j1 ∨ u = uL p q hpq j2 ∨ u = uR p q hpq j2 := by
              dsimp only [fix] at hu
              cases h1 : decide (u = uL p q hpq j1) <;> cases h2 : decide (u = uR p q hpq j1) <;>
                cases h3 : decide (u = uL p q hpq j2) <;> cases h4 : decide (u = uR p q hpq j2) <;>
                simp [h1, h2, h3, h4] at hu
              · exact Or.inr (Or.inr (Or.inr (of_decide_eq_true h4)))
              · exact Or.inr (Or.inr (Or.inl (of_decide_eq_true h3)))
              · exact Or.inr (Or.inr (Or.inl (of_decide_eq_true h3)))
              · exact Or.inr (Or.inl (of_decide_eq_true h2))
              · exact Or.inr (Or.inl (of_decide_eq_true h2))
              · exact Or.inr (Or.inl (of_decide_eq_true h2))
              · exact Or.inr (Or.inl (of_decide_eq_true h2))
              · exact Or.inl (of_decide_eq_true h1)
              · exact Or.inl (of_decide_eq_true h1)
              · exact Or.inl (of_decide_eq_true h1)
              · exact Or.inl (of_decide_eq_true h1)
              · exact Or.inl (of_decide_eq_true h1)
              · exact Or.inl (of_decide_eq_true h1)
              · exact Or.inl (of_decide_eq_true h1)
              · exact Or.inl (of_decide_eq_true h1)
            rcases hor with rfl | rfl | rfl | rfl
            · by_cases hi : i = j1
              · subst hi; rw [polar_diag, Bool.and_false]
              · rw [(hdeg2_E0 j1 i (Ne.symm hi)).1, Bool.and_false]
            · by_cases hi : i = j1
              · subst hi; rw [polar_symm, hd1, Bool.and_false]
              · rw [(hdeg2_E0 j1 i (Ne.symm hi)).2.2.1, Bool.and_false]
            · by_cases hi : i = j2
              · subst hi; rw [polar_diag, Bool.and_false]
              · rw [(hdeg2_E0 j2 i (Ne.symm hi)).1, Bool.and_false]
            · by_cases hi : i = j2
              · subst hi; rw [polar_symm, hd2, Bool.and_false]
              · rw [(hdeg2_E0 j2 i (Ne.symm hi)).2.2.1, Bool.and_false]]
        exact xorFin_zero (2 * r)
      · rw [vec_eq_vxorFin_vbasis v, lin_vxorFin pf.A pf.hA_lin hA0, polar_vxorFin_left hq0]
        rw [xorFin_congr (g := fun _ => false) fun u => by
          rw [lin_vscale pf.A hA0, polar_vscale_left]
          by_cases hu : fix u = true
          · rw [hvV u hu]; rfl
          · have hor : u = uL p q hpq j1 ∨ u = uR p q hpq j1 ∨ u = uL p q hpq j2 ∨ u = uR p q hpq j2 := by
              dsimp only [fix] at hu
              cases h1 : decide (u = uL p q hpq j1) <;> cases h2 : decide (u = uR p q hpq j1) <;>
                cases h3 : decide (u = uL p q hpq j2) <;> cases h4 : decide (u = uR p q hpq j2) <;>
                simp [h1, h2, h3, h4] at hu
              · exact Or.inr (Or.inr (Or.inr (of_decide_eq_true h4)))
              · exact Or.inr (Or.inr (Or.inl (of_decide_eq_true h3)))
              · exact Or.inr (Or.inr (Or.inl (of_decide_eq_true h3)))
              · exact Or.inr (Or.inl (of_decide_eq_true h2))
              · exact Or.inr (Or.inl (of_decide_eq_true h2))
              · exact Or.inr (Or.inl (of_decide_eq_true h2))
              · exact Or.inr (Or.inl (of_decide_eq_true h2))
              · exact Or.inl (of_decide_eq_true h1)
              · exact Or.inl (of_decide_eq_true h1)
              · exact Or.inl (of_decide_eq_true h1)
              · exact Or.inl (of_decide_eq_true h1)
              · exact Or.inl (of_decide_eq_true h1)
              · exact Or.inl (of_decide_eq_true h1)
              · exact Or.inl (of_decide_eq_true h1)
              · exact Or.inl (of_decide_eq_true h1)
            rcases hor with rfl | rfl | rfl | rfl
            · by_cases hi : i = j1
              · subst hi; rw [hd1, Bool.and_false]
              · rw [(hdeg2_E0 j1 i (Ne.symm hi)).2.1, Bool.and_false]
            · by_cases hi : i = j1
              · subst hi; rw [polar_diag, Bool.and_false]
              · rw [(hdeg2_E0 j1 i (Ne.symm hi)).2.2.2, Bool.and_false]
            · by_cases hi : i = j2
              · subst hi; rw [hd2, Bool.and_false]
              · rw [(hdeg2_E0 j2 i (Ne.symm hi)).2.1, Bool.and_false]
            · by_cases hi : i = j2
              · subst hi; rw [polar_diag, Bool.and_false]
              · rw [(hdeg2_E0 j2 i (Ne.symm hi)).2.2.2, Bool.and_false]]
        exact xorFin_zero (2 * r)
    have : v = vzero := by have := congrArg pf.M hAv0; rwa [pf.hMA, hM0] at this
    exact hv_nz this
  exact ⟨hNq_zero, hγq, hpol_uq_all, hpol_Nc_uq, hpol_up_hi, hpol_Np_lo, hd_hi, hd_at_most_one⟩

/-- Clean-block quadratic form for Case 2 (`p < q`). -/
private def blkQ_lt {r : Nat} (p q : Fin (r + 1)) (hpq : p.val < q.val)
    (mask : Fin (r - 1) → Bool) (t : Vec (2 * r)) : Bool :=
  xorFin (r - 1) (fun j => mask j && (t (uL p q hpq j) && t (uR p q hpq j)))

private theorem blkQ_lt_quad {r : Nat} (p q : Fin (r + 1)) (hpq : p.val < q.val)
    (mask : Fin (r - 1) → Bool) : IsQuadratic (blkQ_lt p q hpq mask) := by
  refine quad_xorFin _ fun j => ?_
  cases mask j
  · have h := quad_affine (m := 2 * r) false vzero
    have hz : (fun t : Vec (2 * r) => xor false (vdot vzero t)) =
        (fun t => false && (t (uL p q hpq j) && t (uR p q hpq j))) :=
      funext fun t => by simp [vdot_zero_left]
    rwa [hz] at h
  · have h := quad_mul_affine (m := 2 * r) false false (vbasis (uL p q hpq j)) (vbasis (uR p q hpq j))
    have heq : (fun t : Vec (2 * r) => (xor false (vdot (vbasis (uL p q hpq j)) t)) &&
        (xor false (vdot (vbasis (uR p q hpq j)) t))) =
        (fun t => true && (t (uL p q hpq j) && t (uR p q hpq j))) :=
      funext fun t => by simp [vdot_vbasis_left]
    rwa [heq] at h

private theorem charSum_congr_mem {m : Nat} {l : List (Vec m)} {f g : Vec m → Bool}
    (h : ∀ x ∈ l, f x = g x) : charSum l f = charSum l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [charSum, List.map_cons, List.sum_cons]
    have ht := ih (fun x hx => h x (.tail _ hx))
    dsimp only [charSum] at ht
    rw [h a (.head _), ht]

private theorem blkQ_lt_pol {r : Nat} (p q : Fin (r + 1)) (hpq : p.val < q.val)
    (mask : Fin (r - 1) → Bool) (x y : Vec (2 * r)) :
    polar (blkQ_lt p q hpq mask) x y =
    xorFin (r - 1) (fun j => mask j && xor (x (uL p q hpq j) && y (uR p q hpq j))
                                           (y (uL p q hpq j) && x (uR p q hpq j))) := by
  unfold blkQ_lt; rw [polar_xorFin]
  exact xorFin_congr fun j => by
    cases mask j
    · simp [polar]
    · have heq : (fun t : Vec (2 * r) => true && (t (uL p q hpq j) && t (uR p q hpq j))) =
          (fun t => (xor false (vdot (vbasis (uL p q hpq j)) t)) &&
                    (xor false (vdot (vbasis (uR p q hpq j)) t))) :=
        funext fun t => by simp [vdot_vbasis_left]
      rw [heq, polar_mul_affine]; simp [vdot_vbasis_left]

/-- Maximum index satisfying a Boolean predicate on `Fin n`. -/
private theorem exists_max_fin_gen {n : Nat} (P : Fin n → Bool) (hex : ∃ j : Fin n, P j = true) :
    ∃ k : Fin n, P k = true ∧ ∀ j : Fin n, k.val < j.val → P j = false := by
  have hgen : ∀ (m : Nat), m ≤ n → (∃ j : Fin n, j.val < m ∧ P j = true) →
      ∃ k : Fin n, k.val < m ∧ P k = true ∧ ∀ j : Fin n, k.val < j.val → j.val < m → P j = false := by
    intro m; induction m with
    | zero => intro _ ⟨_, hj, _⟩; omega
    | succ m ih =>
      intro hm ⟨j0, hj0, hPj0⟩
      cases hPm : P ⟨m, by omega⟩
      · have hj0_lt : j0.val < m := by
          by_cases he : j0.val = m
          · have : j0 = ⟨m, by omega⟩ := Fin.ext he; rw [this, hPm] at hPj0; cases hPj0
          · omega
        obtain ⟨k, hkm, hPk, hmax⟩ := ih (by omega) ⟨j0, hj0_lt, hPj0⟩
        refine ⟨k, by omega, hPk, fun j hkj hjm => ?_⟩
        by_cases hje : j.val = m
        · have : j = ⟨m, by omega⟩ := Fin.ext hje; rw [this]; exact hPm
        · exact hmax j hkj (by omega)
      · exact ⟨⟨m, by omega⟩, by dsimp only; omega, hPm, fun j hkj hjm => by dsimp only at hkj; omega⟩
  obtain ⟨j0, hPj0⟩ := hex
  obtain ⟨k, _, hPk, hmax⟩ := hgen n (Nat.le_refl n) ⟨j0, j0.isLt, hPj0⟩
  exact ⟨k, hPk, fun j hkj => hmax j hkj j.isLt⟩

/-- **Sub-lemma 6.4a (`surplus1_case_lt_2A_rank2`):**
    In Subcase 2A (`∀ j, d j = true`), all clean feedback vectors `pf.N (cgate j)` lie in
    a subspace of dimension `≤ 2` via the symplectic complement `(vpStar, vqStar)`. -/
private theorem surplus1_case_lt_2A_rank2 {r : Nat} (hr : 1 ≤ r)
    {gs : Fin (r + 1) → Signal (Vec (2 * r))}
    {α β : Fin (r + 1) → Fin (r + 1) → Bool}
    {h0 : Vec (2 * r) → Bool} (hq0 : IsQuadratic h0) (hnd0 : Nondegenerate h0)
    {c0 : Bool} {a0 : Vec (2 * r)} {γ : Fin (r + 1) → Bool}
    (hh0_eq : h0 = fun x => xor c0 (xor (vdot a0 x) (xorFin (r + 1) (fun i => γ i && gs i x))))
    (pf : SurplusOnePortForm r gs α β)
    (hpq : pf.d1.val / 2 < pf.d2.val / 2)
    (hd_all : ∀ j : Fin (r - 1),
      polar h0 (pf.A (vbasis (uL ⟨pf.d1.val / 2, by omega⟩ ⟨pf.d2.val / 2, by omega⟩ hpq j)))
               (pf.A (vbasis (uR ⟨pf.d1.val / 2, by omega⟩ ⟨pf.d2.val / 2, by omega⟩ hpq j))) = true) :
    let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
    let q : Fin (r + 1) := ⟨pf.d2.val / 2, by omega⟩
    ∃ (u1 u2 : Vec (2 * r)) (c1 c2 : Fin (r - 1) → Bool),
      ∀ j : Fin (r - 1), pf.N (cgate p q hpq j) = vxor (vscale (c1 j) u1) (vscale (c2 j) u2) := by
  let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
  let q : Fin (r + 1) := ⟨pf.d2.val / 2, by omega⟩
  have hpq : p.val < q.val := hpq
  let up := upIdx p q hpq
  let uq := uqIdx p q hpq
  have hup_lt_uq : up.val < uq.val := up_lt_uq hpq
  have hup_ne_uq : up ≠ uq := fun e => by rw [e] at hup_lt_uq; omega
  have huL_up : ∀ j, uL p q hpq j ≠ up := uL_ne_up hpq
  have huR_up : ∀ j, uR p q hpq j ≠ up := uR_ne_up hpq
  have huL_uq : ∀ j, uL p q hpq j ≠ uq := uL_ne_uq hpq
  have huR_uq : ∀ j, uR p q hpq j ≠ uq := uR_ne_uq hpq
  change ∀ j : Fin (r - 1), polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uR p q hpq j))) = true at hd_all
  obtain ⟨_, hB_up, hB_uq, hB_clean, _, _, _, _, _⟩ := surplus1_case_lt_basis hr pf hpq
  change ∀ j : Fin (r - 1), (pf.basisRow (uL p q hpq j)).val = 2 * (cgate p q hpq j).val ∧
    (pf.basisRow (uR p q hpq j)).val = 2 * (cgate p q hpq j).val + 1 at hB_clean
  obtain ⟨hdeg2_E0, hdeg3_E0⟩ := surplus1_case_lt_E0 hr hq0 hh0_eq pf hpq
  have hdeg4_E0 := surplus1_case_lt_deg4 hr hq0 hh0_eq pf hpq
  change ∀ (j k : Fin (r - 1)), j ≠ k →
    polar h0 (pf.N (cgate p q hpq j)) (pf.N (cgate p q hpq k)) = false at hdeg4_E0
  have hA0 : pf.A vzero = vzero := by
    have h := pf.hA_lin vzero vzero; rw [vxor_self] at h
    funext i; have hi := congrFun h i; simp only [vxor] at hi
    cases hm : pf.A vzero i
    · rfl
    · simp [hm] at hi
  have hM0 : pf.M vzero = vzero := by
    have h := pf.hM_lin vzero vzero; rw [vxor_self] at h
    funext i; have hi := congrFun h i; simp only [vxor] at hi
    cases hm : pf.M vzero i
    · rfl
    · simp [hm] at hi
  have hpol_A_zero : ∀ u : Vec (2 * r), (∀ m : Fin (2 * r), polar h0 u (pf.A (vbasis m)) = false) → u = vzero := by
    intro u hu
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨w, hw⟩ := hnd0 u hne
    have hMw : w = pf.A (pf.M w) := (pf.hAM w).symm
    rw [hMw, vec_eq_vxorFin_vbasis (pf.M w), lin_vxorFin pf.A pf.hA_lin hA0, polar_vxorFin_left hq0] at hw
    have h0' : xorFin (2 * r) (fun m => polar h0 (pf.A (vscale (pf.M w m) (vbasis m))) u) = false := by
      rw [xorFin_congr (g := fun _ => false) fun m => by
        rw [lin_vscale pf.A hA0, polar_vscale_left, polar_symm, hu m, Bool.and_false]]
      exact xorFin_zero (2 * r)
    rw [h0'] at hw; cases hw
  let Bp : Fin (2 * r) → Bool := fun m => polar h0 (pf.A (vbasis up)) (pf.A (vbasis m))
  let Bq : Fin (2 * r) → Bool := fun m => polar h0 (pf.A (vbasis uq)) (pf.A (vbasis m))
  let vpStar : Vec (2 * r) := vxor (vbasis up)
    (vxorFin (r - 1) (fun k => vxor (vscale (Bp (uR p q hpq k)) (vbasis (uL p q hpq k)))
                                    (vscale (Bp (uL p q hpq k)) (vbasis (uR p q hpq k)))))
  let vqStar : Vec (2 * r) := vxor (vbasis uq)
    (vxorFin (r - 1) (fun k => vxor (vscale (Bq (uR p q hpq k)) (vbasis (uL p q hpq k)))
                                    (vscale (Bq (uL p q hpq k)) (vbasis (uR p q hpq k)))))
  -- Coordinate evaluation of `vpStar` and `vqStar`:
  have hvp_up : vpStar up = true := by
    dsimp only [vpStar]; simp only [vxor, vxorFin, vbasis, decide_true]
    rw [xorFin_congr (g := fun _ => false) fun k => by
      simp only [vscale, vbasis, decide_eq_false (huL_up k), decide_eq_false (huR_up k), Bool.and_false, Bool.xor_false]]
    rw [xorFin_zero (r - 1)]; rfl
  have hvp_uq : vpStar uq = false := by
    dsimp only [vpStar]; simp only [vxor, vxorFin, vbasis, hup_ne_uq]
    rw [xorFin_congr (g := fun _ => false) fun k => by
      simp only [vscale, vbasis, decide_eq_false (huL_uq k), decide_eq_false (huR_uq k), Bool.and_false, Bool.xor_false]]
    rw [xorFin_zero (r - 1)]; rfl
  have hvp_clean : ∀ k : Fin (r - 1), vpStar (uL p q hpq k) = Bp (uR p q hpq k) ∧ vpStar (uR p q hpq k) = Bp (uL p q hpq k) := by
    intro k; constructor
    · dsimp only [vpStar]; simp only [vxor, vxorFin, vbasis, (huL_up k).symm, decide_false, Bool.false_xor]
      rw [xorFin_single k _ (fun i hi => by
        have h1 : uL p q hpq i ≠ uL p q hpq k := fun e => hi (uL_inj hpq e)
        have h2 : uR p q hpq i ≠ uL p q hpq k := (uL_ne_uR_any hpq k i).symm
        simp only [vscale, vbasis, decide_eq_false h1, decide_eq_false h2, Bool.and_false, Bool.xor_false])]
      have hLR := (uL_ne_uR_any hpq k k).symm
      simp only [vscale, vbasis, decide_true, decide_eq_false hLR, Bool.and_true, Bool.and_false, Bool.xor_false]
    · dsimp only [vpStar]; simp only [vxor, vxorFin, vbasis, (huR_up k).symm, decide_false, Bool.false_xor]
      rw [xorFin_single k _ (fun i hi => by
        have h1 : uL p q hpq i ≠ uR p q hpq k := uL_ne_uR_any hpq i k
        have h2 : uR p q hpq i ≠ uR p q hpq k := fun e => hi (uR_inj hpq e)
        simp only [vscale, vbasis, decide_eq_false h1, decide_eq_false h2, Bool.and_false, Bool.xor_false])]
      have hLR := uL_ne_uR_any hpq k k
      simp only [vscale, vbasis, decide_true, decide_eq_false hLR, Bool.and_true, Bool.and_false, Bool.false_xor]
  have hvq_up : vqStar up = false := by
    dsimp only [vqStar]; simp only [vxor, vxorFin, vbasis, hup_ne_uq.symm]
    rw [xorFin_congr (g := fun _ => false) fun k => by
      simp only [vscale, vbasis, decide_eq_false (huL_up k), decide_eq_false (huR_up k), Bool.and_false, Bool.xor_false]]
    rw [xorFin_zero (r - 1)]; rfl
  have hvq_uq : vqStar uq = true := by
    dsimp only [vqStar]; simp only [vxor, vxorFin, vbasis, decide_true]
    rw [xorFin_congr (g := fun _ => false) fun k => by
      simp only [vscale, vbasis, decide_eq_false (huL_uq k), decide_eq_false (huR_uq k), Bool.and_false, Bool.xor_false]]
    rw [xorFin_zero (r - 1)]; rfl
  have hvq_clean : ∀ k : Fin (r - 1), vqStar (uL p q hpq k) = Bq (uR p q hpq k) ∧ vqStar (uR p q hpq k) = Bq (uL p q hpq k) := by
    intro k; constructor
    · dsimp only [vqStar]; simp only [vxor, vxorFin, vbasis, (huL_uq k).symm, decide_false, Bool.false_xor]
      rw [xorFin_single k _ (fun i hi => by
        have h1 : uL p q hpq i ≠ uL p q hpq k := fun e => hi (uL_inj hpq e)
        have h2 : uR p q hpq i ≠ uL p q hpq k := (uL_ne_uR_any hpq k i).symm
        simp only [vscale, vbasis, decide_eq_false h1, decide_eq_false h2, Bool.and_false, Bool.xor_false])]
      have hLR := (uL_ne_uR_any hpq k k).symm
      simp only [vscale, vbasis, decide_true, decide_eq_false hLR, Bool.and_true, Bool.and_false, Bool.xor_false]
    · dsimp only [vqStar]; simp only [vxor, vxorFin, vbasis, (huR_uq k).symm, decide_false, Bool.false_xor]
      rw [xorFin_single k _ (fun i hi => by
        have h1 : uL p q hpq i ≠ uR p q hpq k := uL_ne_uR_any hpq i k
        have h2 : uR p q hpq i ≠ uR p q hpq k := fun e => hi (uR_inj hpq e)
        simp only [vscale, vbasis, decide_eq_false h1, decide_eq_false h2, Bool.and_false, Bool.xor_false])]
      have hLR := uL_ne_uR_any hpq k k
      simp only [vscale, vbasis, decide_true, decide_eq_false hLR, Bool.and_true, Bool.and_false, Bool.false_xor]
  -- Both `A vpStar` and `A vqStar` are `h0`-orthogonal to EVERY clean basis vector!
  have hvp_orth : ∀ k : Fin (r - 1),
      polar h0 (pf.A vpStar) (pf.A (vbasis (uL p q hpq k))) = false ∧
      polar h0 (pf.A vpStar) (pf.A (vbasis (uR p q hpq k))) = false := by
    intro k; constructor
    · dsimp only [vpStar]; rw [pf.hA_lin, hq0.polar_linear_left, lin_vxorFin pf.A pf.hA_lin hA0, polar_vxorFin_left hq0]
      rw [xorFin_single k _ (fun i hi => by
        rw [pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0, hq0.polar_linear_left, polar_vscale_left, polar_vscale_left,
            (hdeg2_E0 i k hi).1, (hdeg2_E0 i k hi).2.2.1]; simp)]
      rw [pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0, hq0.polar_linear_left, polar_vscale_left, polar_vscale_left,
          polar_diag, polar_symm h0 (pf.A (vbasis (uR p q hpq k))), hd_all k]
      simp only [Bp, Bool.and_false, Bool.and_true, Bool.false_xor]
      cases polar h0 (pf.A (vbasis up)) (pf.A (vbasis (uL p q hpq k))) <;> rfl
    · dsimp only [vpStar]; rw [pf.hA_lin, hq0.polar_linear_left, lin_vxorFin pf.A pf.hA_lin hA0, polar_vxorFin_left hq0]
      rw [xorFin_single k _ (fun i hi => by
        rw [pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0, hq0.polar_linear_left, polar_vscale_left, polar_vscale_left,
            (hdeg2_E0 i k hi).2.1, (hdeg2_E0 i k hi).2.2.2]; simp)]
      rw [pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0, hq0.polar_linear_left, polar_vscale_left, polar_vscale_left,
          hd_all k, polar_diag]
      simp only [Bp, Bool.and_false, Bool.and_true, Bool.xor_false]
      cases polar h0 (pf.A (vbasis up)) (pf.A (vbasis (uR p q hpq k))) <;> rfl
  have hvq_orth : ∀ k : Fin (r - 1),
      polar h0 (pf.A vqStar) (pf.A (vbasis (uL p q hpq k))) = false ∧
      polar h0 (pf.A vqStar) (pf.A (vbasis (uR p q hpq k))) = false := by
    intro k; constructor
    · dsimp only [vqStar]; rw [pf.hA_lin, hq0.polar_linear_left, lin_vxorFin pf.A pf.hA_lin hA0, polar_vxorFin_left hq0]
      rw [xorFin_single k _ (fun i hi => by
        rw [pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0, hq0.polar_linear_left, polar_vscale_left, polar_vscale_left,
            (hdeg2_E0 i k hi).1, (hdeg2_E0 i k hi).2.2.1]; simp)]
      rw [pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0, hq0.polar_linear_left, polar_vscale_left, polar_vscale_left,
          polar_diag, polar_symm h0 (pf.A (vbasis (uR p q hpq k))), hd_all k]
      simp only [Bq, Bool.and_false, Bool.and_true, Bool.false_xor]
      cases polar h0 (pf.A (vbasis uq)) (pf.A (vbasis (uL p q hpq k))) <;> rfl
    · dsimp only [vqStar]; rw [pf.hA_lin, hq0.polar_linear_left, lin_vxorFin pf.A pf.hA_lin hA0, polar_vxorFin_left hq0]
      rw [xorFin_single k _ (fun i hi => by
        rw [pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0, hq0.polar_linear_left, polar_vscale_left, polar_vscale_left,
            (hdeg2_E0 i k hi).2.1, (hdeg2_E0 i k hi).2.2.2]; simp)]
      rw [pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0, hq0.polar_linear_left, polar_vscale_left, polar_vscale_left,
          hd_all k, polar_diag]
      simp only [Bq, Bool.and_false, Bool.and_true, Bool.xor_false]
      cases polar h0 (pf.A (vbasis uq)) (pf.A (vbasis (uR p q hpq k))) <;> rfl
  -- Hence `polar h0 (A vpStar) (A vqStar) = true`!
  have hvp_vq : polar h0 (pf.A vpStar) (pf.A vqStar) = true := by
    cases h : polar h0 (pf.A vpStar) (pf.A vqStar)
    · exfalso
      have horth_all : ∀ m : Fin (2 * r), polar h0 (pf.A vpStar) (pf.A (vbasis m)) = false := by
        intro m
        rcases coord_decomp hpq m with rfl | rfl | ⟨k, rfl | rfl⟩
        · have heq : vbasis up = vxor vpStar (vxorFin (r - 1) (fun k => vxor (vscale (Bp (uR p q hpq k)) (vbasis (uL p q hpq k)))
              (vscale (Bp (uL p q hpq k)) (vbasis (uR p q hpq k))))) := by
            dsimp only [vpStar]; funext s; simp only [vxor]; cases vbasis up s <;> cases vxorFin (r - 1) _ s <;> rfl
          change polar h0 (pf.A vpStar) (pf.A (vbasis up)) = false
          rw [heq, pf.hA_lin vpStar _, polar_linear_right hq0, polar_diag, Bool.false_xor, lin_vxorFin pf.A pf.hA_lin hA0,
              polar_symm, polar_vxorFin_left hq0]
          rw [xorFin_congr (g := fun _ => false) fun k => by
            rw [pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0, hq0.polar_linear_left, polar_vscale_left, polar_vscale_left,
                polar_symm h0 (pf.A (vbasis (uL p q hpq k))), polar_symm h0 (pf.A (vbasis (uR p q hpq k))),
                (hvp_orth k).1, (hvp_orth k).2]; simp]
          exact xorFin_zero (r - 1)
        · have heq : vbasis uq = vxor vqStar (vxorFin (r - 1) (fun k => vxor (vscale (Bq (uR p q hpq k)) (vbasis (uL p q hpq k)))
              (vscale (Bq (uL p q hpq k)) (vbasis (uR p q hpq k))))) := by
            dsimp only [vqStar]; funext s; simp only [vxor]; cases vbasis uq s <;> cases vxorFin (r - 1) _ s <;> rfl
          change polar h0 (pf.A vpStar) (pf.A (vbasis uq)) = false
          rw [heq, pf.hA_lin vqStar _, polar_linear_right hq0, h, Bool.false_xor, lin_vxorFin pf.A pf.hA_lin hA0,
              polar_symm, polar_vxorFin_left hq0]
          rw [xorFin_congr (g := fun _ => false) fun k => by
            rw [pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0, hq0.polar_linear_left, polar_vscale_left, polar_vscale_left,
                polar_symm h0 (pf.A (vbasis (uL p q hpq k))), polar_symm h0 (pf.A (vbasis (uR p q hpq k))),
                (hvp_orth k).1, (hvp_orth k).2]; simp]
          exact xorFin_zero (r - 1)
        · exact (hvp_orth k).1
        · exact (hvp_orth k).2
      have hAvp0 : pf.A vpStar = vzero := hpol_A_zero (pf.A vpStar) horth_all
      have hvp0 : vpStar = vzero := by have := congrArg pf.M hAvp0; rwa [pf.hMA, hM0] at this
      have := congrFun hvp0 up; rw [hvp_up] at this; cases this
    · rfl
  -- Exact decomposition of every `pf.fb (cgate j)`:
  let μ : Fin (r - 1) → Bool := fun j => pf.fb (cgate p q hpq j) up
  let ν : Fin (r - 1) → Bool := fun j => pf.fb (cgate p q hpq j) uq
  let Δ : Fin (r - 1) → Vec (2 * r) := fun j =>
    vxor (vscale (xor (μ j && Bp (uR p q hpq j)) (ν j && Bq (uR p q hpq j))) (vbasis (uL p q hpq j)))
         (vscale (xor (μ j && Bp (uL p q hpq j)) (ν j && Bq (uL p q hpq j))) (vbasis (uR p q hpq j)))
  -- Key helper: `polar h0 (Nc j) (A e_m)` for `m` in block `k ≠ j`:
  have hpol_Nc_clean : ∀ (j k : Fin (r - 1)), j ≠ k →
      (xor (μ j && Bp (uL p q hpq k)) (ν j && Bq (uL p q hpq k)) = pf.fb (cgate p q hpq j) (uR p q hpq k)) ∧
      (xor (μ j && Bp (uR p q hpq k)) (ν j && Bq (uR p q hpq k)) = pf.fb (cgate p q hpq j) (uL p q hpq k)) := by
    intro j k hjk
    have hNc_eq : pf.N (cgate p q hpq j) = vxorFin (2 * r) (fun u => pf.A (vscale (pf.fb (cgate p q hpq j) u) (vbasis u))) := by
      rw [pf.hN_def (cgate p q hpq j), ← lin_vxorFin pf.A pf.hA_lin hA0, ← vec_eq_vxorFin_vbasis (pf.fb (cgate p q hpq j))]
    constructor
    · have hd3 := (hdeg3_E0 j k hjk).1
      rw [hNc_eq, polar_vxorFin_left hq0, xorFin_split_coords hr hpq] at hd3
      rw [lin_vscale pf.A hA0, polar_vscale_left, lin_vscale pf.A hA0, polar_vscale_left] at hd3
      rw [xorFin_single k _ (fun i hi => by
        rw [lin_vscale pf.A hA0, lin_vscale pf.A hA0, polar_vscale_left, polar_vscale_left,
            (hdeg2_E0 i k hi).1, (hdeg2_E0 i k hi).2.2.1]; simp)] at hd3
      rw [lin_vscale pf.A hA0, lin_vscale pf.A hA0, polar_vscale_left, polar_vscale_left,
          polar_diag, polar_symm h0 (pf.A (vbasis (uR p q hpq k))), hd_all k] at hd3
      simp only [Bool.and_false, Bool.false_xor, Bool.and_true] at hd3
      change xor (μ j && Bp (uL p q hpq k)) (xor (ν j && Bq (uL p q hpq k)) (pf.fb (cgate p q hpq j) (uR p q hpq k))) = false at hd3
      generalize (μ j && Bp (uL p q hpq k)) = a at hd3 ⊢; generalize (ν j && Bq (uL p q hpq k)) = b at hd3 ⊢
      generalize pf.fb (cgate p q hpq j) (uR p q hpq k) = c at hd3 ⊢
      cases a <;> cases b <;> cases c <;> simp at hd3 ⊢
    · have h0 := (hdeg3_E0 j k hjk).2
      rw [hNc_eq, polar_vxorFin_left hq0, xorFin_split_coords hr hpq] at h0
      rw [lin_vscale pf.A hA0, polar_vscale_left, lin_vscale pf.A hA0, polar_vscale_left] at h0
      rw [xorFin_single k _ (fun i hi => by
        rw [lin_vscale pf.A hA0, lin_vscale pf.A hA0, polar_vscale_left, polar_vscale_left,
            (hdeg2_E0 i k hi).2.1, (hdeg2_E0 i k hi).2.2.2]; simp)] at h0
      rw [lin_vscale pf.A hA0, lin_vscale pf.A hA0, polar_vscale_left, polar_vscale_left,
          hd_all k, polar_diag] at h0
      simp only [Bool.and_false, Bool.xor_false, Bool.and_true] at h0
      change xor (μ j && Bp (uR p q hpq k)) (xor (ν j && Bq (uR p q hpq k)) (pf.fb (cgate p q hpq j) (uL p q hpq k))) = false at h0
      generalize (μ j && Bp (uR p q hpq k)) = a at h0 ⊢; generalize (ν j && Bq (uR p q hpq k)) = b at h0 ⊢
      generalize pf.fb (cgate p q hpq j) (uL p q hpq k) = c at h0 ⊢
      cases a <;> cases b <;> cases c <;> simp at h0 ⊢
  have hfb_decomp : ∀ j : Fin (r - 1),
      pf.fb (cgate p q hpq j) = vxor (vxor (vscale (μ j) vpStar) (vscale (ν j) vqStar)) (Δ j) := by
    intro j; funext u
    rcases coord_decomp hpq u with rfl | rfl | ⟨k, rfl | rfl⟩
    · change pf.fb (cgate p q hpq j) up = vxor (vxor (vscale (μ j) vpStar) (vscale (ν j) vqStar)) (Δ j) up
      simp only [vxor, vscale, hvp_up, hvq_up, Δ, vbasis, decide_eq_false (huL_up j), decide_eq_false (huR_up j),
        μ, Bool.and_true, Bool.and_false, Bool.xor_false]
    · change pf.fb (cgate p q hpq j) uq = vxor (vxor (vscale (μ j) vpStar) (vscale (ν j) vqStar)) (Δ j) uq
      simp only [vxor, vscale, hvp_uq, hvq_uq, Δ, vbasis, decide_eq_false (huL_uq j), decide_eq_false (huR_uq j),
        ν, Bool.and_true, Bool.and_false, Bool.false_xor, Bool.xor_false]
    · by_cases hjk : j = k
      · subst hjk
        have htri0 : pf.fb (cgate p q hpq j) (uL p q hpq j) = false := pf.hfb_tri _ _ (by have hB := (hB_clean j).1; omega)
        have hLR := (uL_ne_uR_any hpq j j).symm
        simp only [htri0, vxor, vscale, (hvp_clean j).1, (hvq_clean j).1, Δ, vbasis, decide_true, hLR, decide_false,
          Bool.and_true, Bool.and_false, Bool.xor_false]
        cases (μ j && Bp (uR p q hpq j)) <;> cases (ν j && Bq (uR p q hpq j)) <;> rfl
      · have h1 : uL p q hpq j ≠ uL p q hpq k := fun e => hjk (uL_inj hpq e)
        have h2 : uR p q hpq j ≠ uL p q hpq k := (uL_ne_uR_any hpq k j).symm
        simp only [vxor, vscale, (hvp_clean k).1, (hvq_clean k).1, Δ, vbasis, h1, h2, decide_false,
          Bool.and_false, Bool.xor_false]
        exact (hpol_Nc_clean j k hjk).2.symm
    · by_cases hjk : j = k
      · subst hjk
        have htri0 : pf.fb (cgate p q hpq j) (uR p q hpq j) = false := pf.hfb_tri _ _ (by have hB := (hB_clean j).2; omega)
        have hLR := uL_ne_uR_any hpq j j
        simp only [htri0, vxor, vscale, (hvp_clean j).2, (hvq_clean j).2, Δ, vbasis, decide_true, hLR, decide_false,
          Bool.and_true, Bool.and_false, Bool.false_xor]
        cases (μ j && Bp (uL p q hpq j)) <;> cases (ν j && Bq (uL p q hpq j)) <;> rfl
      · have h1 : uL p q hpq j ≠ uR p q hpq k := uL_ne_uR_any hpq j k
        have h2 : uR p q hpq j ≠ uR p q hpq k := fun e => hjk (uR_inj hpq e)
        simp only [vxor, vscale, (hvp_clean k).2, (hvq_clean k).2, Δ, vbasis, h1, h2, decide_false,
          Bool.and_false, Bool.xor_false]
        exact (hpol_Nc_clean j k hjk).1.symm
  have hNc_decomp : ∀ j : Fin (r - 1),
      pf.N (cgate p q hpq j) =
        vxor (vxor (vscale (μ j) (pf.A vpStar)) (vscale (ν j) (pf.A vqStar))) (pf.A (Δ j)) := fun j => by
    rw [pf.hN_def, hfb_decomp j, pf.hA_lin, pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0]
  -- Collinearity from `hdeg4_E0` + `hvp_vq = true`!
  have hcollin : ∀ j k : Fin (r - 1), xor (μ j && ν k) (ν j && μ k) = false := by
    intro j k
    by_cases hjk : j = k
    · subst hjk; cases μ j <;> cases ν j <;> rfl
    · have h4 := hdeg4_E0 j k hjk
      rw [hNc_decomp j, hNc_decomp k] at h4
      have hAΔ : ∀ i, pf.A (Δ i) =
          vxor (vscale (xor (μ i && Bp (uR p q hpq i)) (ν i && Bq (uR p q hpq i))) (pf.A (vbasis (uL p q hpq i))))
               (vscale (xor (μ i && Bp (uL p q hpq i)) (ν i && Bq (uL p q hpq i))) (pf.A (vbasis (uR p q hpq i)))) := fun i => by
        dsimp only [Δ]; rw [pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0]
      have horth_p_Δ : ∀ i, polar h0 (pf.A vpStar) (pf.A (Δ i)) = false := fun i => by
        rw [hAΔ i, polar_linear_right hq0, polar_symm h0 _ (vscale _ _), polar_vscale_left, polar_symm h0 (pf.A (vbasis _)),
            polar_symm h0 _ (vscale _ _), polar_vscale_left, polar_symm h0 (pf.A (vbasis _)),
            (hvp_orth i).1, (hvp_orth i).2]; simp
      have horth_q_Δ : ∀ i, polar h0 (pf.A vqStar) (pf.A (Δ i)) = false := fun i => by
        rw [hAΔ i, polar_linear_right hq0, polar_symm h0 _ (vscale _ _), polar_vscale_left, polar_symm h0 (pf.A (vbasis _)),
            polar_symm h0 _ (vscale _ _), polar_vscale_left, polar_symm h0 (pf.A (vbasis _)),
            (hvq_orth i).1, (hvq_orth i).2]; simp
      have horth_ΔΔ : polar h0 (pf.A (Δ j)) (pf.A (Δ k)) = false := by
        rw [hAΔ j, hAΔ k, hq0.polar_linear_left, polar_linear_right hq0, polar_linear_right hq0]
        rw [polar_vscale_left, polar_vscale_left, polar_vscale_left, polar_vscale_left]
        rw [polar_symm h0 _ (vscale _ _), polar_vscale_left, polar_symm h0 (pf.A (vbasis (uL p q hpq k))),
            polar_symm h0 _ (vscale _ _), polar_vscale_left, polar_symm h0 (pf.A (vbasis (uR p q hpq k))),
            polar_symm h0 _ (vscale _ _), polar_vscale_left, polar_symm h0 (pf.A (vbasis (uL p q hpq k))),
            polar_symm h0 _ (vscale _ _), polar_vscale_left, polar_symm h0 (pf.A (vbasis (uR p q hpq k)))]
        rw [(hdeg2_E0 j k hjk).1, (hdeg2_E0 j k hjk).2.1, (hdeg2_E0 j k hjk).2.2.1, (hdeg2_E0 j k hjk).2.2.2]
        simp
      rw [hq0.polar_linear_left, hq0.polar_linear_left, polar_linear_right hq0, polar_linear_right hq0,
          polar_linear_right hq0, polar_linear_right hq0, polar_linear_right hq0, polar_linear_right hq0] at h4
      have hpol_sv : ∀ (a b : Bool) (u v : Vec (2 * r)), polar h0 (vscale a u) (vscale b v) = (a && b && polar h0 u v) := by
        intro a b u v; cases a <;> cases b <;> simp [vscale_false, vscale_true, polar_zero_left, polar_zero_right]
      have hpol_s1 : ∀ (a : Bool) (u v : Vec (2 * r)), polar h0 (vscale a u) v = (a && polar h0 u v) := polar_vscale_left h0
      have hpol_s2 : ∀ (b : Bool) (u v : Vec (2 * r)), polar h0 u (vscale b v) = (b && polar h0 u v) := fun b u v => by
        rw [polar_symm, polar_vscale_left, polar_symm]
      rw [hpol_sv, hpol_sv, hpol_sv, hpol_sv, hpol_s1, hpol_s1, hpol_s2, hpol_s2,
          polar_diag, polar_diag, hvp_vq, polar_symm h0 (pf.A vqStar) (pf.A vpStar), hvp_vq,
          horth_p_Δ k, horth_q_Δ k, polar_symm h0 (pf.A (Δ j)) (pf.A vpStar), horth_p_Δ j,
          polar_symm h0 (pf.A (Δ j)) (pf.A vqStar), horth_q_Δ j, horth_ΔΔ] at h4
      simpa [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor] using h4
  -- Finish rank-2 span!
  by_cases hall0 : ∀ j : Fin (r - 1), μ j = false ∧ ν j = false
  · refine ⟨vzero, vzero, fun _ => false, fun _ => false, fun j => ?_⟩
    rw [hNc_decomp j, (hall0 j).1, (hall0 j).2, vscale_false, vscale_false, vxor_zero_left, vxor_zero_left]
    have hΔ0 : Δ j = vzero := by dsimp only [Δ]; rw [(hall0 j).1, (hall0 j).2]; simp [vscale_false, vxor_zero_left]
    rw [hΔ0, hA0]; simp [vscale_false, vxor_zero_left]
  · have hex : ∃ j : Fin (r - 1), (μ j || ν j) = true := by
      refine Classical.byContradiction fun hno => hall0 fun j => ?_
      cases h1 : μ j <;> cases h2 : ν j
      · exact ⟨rfl, rfl⟩
      · exact False.elim (hno ⟨j, by simp [h1, h2]⟩)
      · exact False.elim (hno ⟨j, by simp [h1, h2]⟩)
      · exact False.elim (hno ⟨j, by simp [h1, h2]⟩)
    obtain ⟨k2, hk2_nz, hk2_max⟩ := exists_max_fin_gen (fun j => μ j || ν j) hex
    let u1 : Vec (2 * r) := vxor (vscale (μ k2) (pf.A vpStar)) (vscale (ν k2) (pf.A vqStar))
    let u2 : Vec (2 * r) := pf.N (cgate p q hpq k2)
    let c1 : Fin (r - 1) → Bool := fun j => if j = k2 then false else (μ j || ν j)
    let c2 : Fin (r - 1) → Bool := fun j => decide (j = k2)
    refine ⟨u1, u2, c1, c2, fun j => ?_⟩
    by_cases hjk : j = k2
    · subst hjk; dsimp only [c1, c2, u2]; simp [vscale_false, vscale_true, vxor_zero_left]; rfl
    · simp only [c1, c2, hjk, ↓reduceIte, decide_eq_false hjk, vscale_false, vxor_zero_right]
      by_cases hgt : k2.val < j.val
      · have h0 := hk2_max j hgt
        have hμ0 : μ j = false := by cases h : μ j <;> simp [h] at h0 ⊢
        have hν0 : ν j = false := by cases h : ν j <;> simp [h] at h0 ⊢
        rw [hNc_decomp j, hμ0, hν0, vscale_false, vscale_false, vxor_zero_left, vxor_zero_left]
        have hΔ0 : Δ j = vzero := by dsimp only [Δ]; rw [hμ0, hν0]; simp [vscale_false, vxor_zero_left]
        rw [hΔ0, hA0]; simp [vscale_false]
      · have hlt : j.val < k2.val := by have : j.val ≠ k2.val := fun e => hjk (Fin.ext e); omega
        cases hnz : (μ j || ν j)
        · have hμ0 : μ j = false := by cases h : μ j <;> simp [h] at hnz ⊢
          have hν0 : ν j = false := by cases h : ν j <;> simp [h] at hnz ⊢
          rw [hNc_decomp j, hμ0, hν0, vscale_false, vscale_false, vxor_zero_left, vxor_zero_left]
          have hΔ0 : Δ j = vzero := by dsimp only [Δ]; rw [hμ0, hν0]; simp [vscale_false, vxor_zero_left]
          rw [hΔ0, hA0]; simp [vscale_false]
        · have hcol := hcollin j k2
          have heq_μν : μ j = μ k2 ∧ ν j = ν k2 := by
            generalize μ j = a at hnz hcol ⊢; generalize ν j = b at hnz hcol ⊢
            generalize μ k2 = c at hk2_nz hcol ⊢; generalize ν k2 = d at hk2_nz hcol ⊢
            cases a <;> cases b <;> cases c <;> cases d <;> simp at hnz hk2_nz hcol ⊢
          -- Since `j < k2`, `pf.fb (cgate k2) (uL j) = false` and `pf.fb (cgate k2) (uR j) = false` -> `Δ j = vzero`!
          have hcg_lt : (cgate p q hpq j).val < (cgate p q hpq k2).val := (cgate_lt_iff hpq j k2).mpr hlt
          have hfbL0 : pf.fb (cgate p q hpq k2) (uL p q hpq j) = false := pf.hfb_tri _ _ (by have hB := (hB_clean j).1; omega)
          have hfbR0 : pf.fb (cgate p q hpq k2) (uR p q hpq j) = false := pf.hfb_tri _ _ (by have hB := (hB_clean j).2; omega)
          have hpolL := (hpol_Nc_clean k2 j (Ne.symm hjk)).1
          have hpolR := (hpol_Nc_clean k2 j (Ne.symm hjk)).2
          rw [hfbR0] at hpolL; rw [hfbL0] at hpolR
          have hΔ0 : Δ j = vzero := by
            dsimp only [Δ]; rw [heq_μν.1, heq_μν.2, hpolL, hpolR]; simp [vscale_false, vxor_zero_left]
          rw [hNc_decomp j, hΔ0, hA0, vxor_zero_right, heq_μν.1, heq_μν.2, vscale_true]

/-- **Sub-lemma 6.4b (`surplus1_case_lt_2A`):**
    Case 2A (`p < q`, `∀ j, d j = true`) is impossible for all `9 ≤ r`! -/
private theorem surplus1_case_lt_2A {r : Nat} (hr : 9 ≤ r)
    (gs : Fin (r + 1) → Signal (Vec (2 * r)))
    (cL cR : Fin (r + 1) → Bool) (aL aR : Fin (r + 1) → Vec (2 * r))
    (α β : Fin (r + 1) → Fin (r + 1) → Bool)
    (htri : ∀ i j : Fin (r + 1), i.val ≤ j.val → α i j = false ∧ β i j = false)
    (hgi : ∀ i : Fin (r + 1),
      gs i = mul
        (fun x => xor (cL i) (xor (vdot (aL i) x) (xorFin (r + 1) (fun j => α i j && gs j x))))
        (fun x => xor (cR i) (xor (vdot (aR i) x) (xorFin (r + 1) (fun j => β i j && gs j x)))))
    {h0 h1 : Vec (2 * r) → Bool}
    (hq0 : IsQuadratic h0) (hq1 : IsQuadratic h1)
    (hnd0 : Nondegenerate h0) (hnd1 : Nondegenerate h1) (hnd01 : Nondegenerate (plus h0 h1))
    {c0 : Bool} {a0 : Vec (2 * r)} {γ : Fin (r + 1) → Bool}
    (hh0_eq : h0 = fun x => xor c0 (xor (vdot a0 x) (xorFin (r + 1) (fun i => γ i && gs i x))))
    {Lu Rv : Signal (Vec (2 * r))}
    (hLu : Aff (addWires (vecInputs (2 * r)) gs) Lu)
    (hRv : Aff (addWires (vecInputs (2 * r)) gs) Rv)
    (hh1_1 : Aff (addWire (addWires (vecInputs (2 * r)) gs) (mul Lu Rv)) h1)
    (pf : SurplusOnePortForm r gs α β)
    (hpq : pf.d1.val / 2 < pf.d2.val / 2)
    (hd_all : ∀ j : Fin (r - 1),
      polar h0 (pf.A (vbasis (uL ⟨pf.d1.val / 2, by omega⟩ ⟨pf.d2.val / 2, by omega⟩ hpq j)))
               (pf.A (vbasis (uR ⟨pf.d1.val / 2, by omega⟩ ⟨pf.d2.val / 2, by omega⟩ hpq j))) = true) :
    False := by
  let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
  let q : Fin (r + 1) := ⟨pf.d2.val / 2, by omega⟩
  have hpq : p.val < q.val := hpq
  let up := upIdx p q hpq
  let uq := uqIdx p q hpq
  have hup_lt_uq : up.val < uq.val := up_lt_uq hpq
  have hup_ne_uq : up ≠ uq := fun e => by rw [e] at hup_lt_uq; omega
  have huL_up : ∀ j, uL p q hpq j ≠ up := uL_ne_up hpq
  have huR_up : ∀ j, uR p q hpq j ≠ up := uR_ne_up hpq
  have huL_uq : ∀ j, uL p q hpq j ≠ uq := uL_ne_uq hpq
  have huR_uq : ∀ j, uR p q hpq j ≠ uq := uR_ne_uq hpq
  let dp1 : Vec (2 * r) := fun u => if u = up then false else pf.dep1 u
  let dp2 : Vec (2 * r) := fun u => if u = uq then false else pf.dep2 u
  let c1' : Bool := xor pf.const1 (pf.dep1 up)
  let D1 : Vec (2 * r) → Bool := fun t =>
    xor c1' (xor (vdot dp1 t) (blkQ_lt p q hpq (fun j => pf.fbD1 (cgate p q hpq j)) t))
  change ∀ j : Fin (r - 1), polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uR p q hpq j))) = true at hd_all
  obtain ⟨_, _, _, _, hgStar_clean, hgStar_p, _, hdp1_hi, _⟩ := surplus1_case_lt_basis (by omega) pf hpq
  change ∀ j : Fin (r - 1), ∀ t, pf.gStar t (cgate p q hpq j) = (t (uL p q hpq j) && t (uR p q hpq j)) at hgStar_clean
  change ∀ t, pf.gStar t p = (t up && D1 t) at hgStar_p
  change ∀ u : Fin (2 * r), up.val ≤ u.val → dp1 u = false at hdp1_hi
  obtain ⟨hdeg2_E0, _⟩ := surplus1_case_lt_E0 (by omega) hq0 hh0_eq pf hpq
  obtain ⟨hNq_zero, hγq, hpol_uq_all, _, _, _, _, _⟩ :=
    surplus1_case_lt_structure (by omega) gs cL cR aL aR α β htri hgi hq0 hq1 hnd0 hnd1 hnd01 hh0_eq hLu hRv hh1_1 pf hpq
  change pf.N q = vzero at hNq_zero
  change γ q = true at hγq
  change ∀ u : Fin (2 * r), u ≠ uq → polar h0 (pf.A (vbasis u)) (pf.A (vbasis uq)) = dp2 u at hpol_uq_all
  obtain ⟨u1, u2, c1, c2, hNc_span⟩ := surplus1_case_lt_2A_rank2 (by omega) hq0 hnd0 hh0_eq pf hpq hd_all
  change ∀ j : Fin (r - 1), pf.N (cgate p q hpq j) = vxor (vscale (c1 j) u1) (vscale (c2 j) u2) at hNc_span
  have hA0 : pf.A vzero = vzero := by
    have h := pf.hA_lin vzero vzero; rw [vxor_self] at h
    funext i; have hi := congrFun h i; simp only [vxor] at hi
    cases hm : pf.A vzero i
    · rfl
    · simp [hm] at hi
  have hM0 : pf.M vzero = vzero := by
    have h := pf.hM_lin vzero vzero; rw [vxor_self] at h
    funext i; have hi := congrFun h i; simp only [vxor] at hi
    cases hm : pf.M vzero i
    · rfl
    · simp [hm] at hi
  have hvscale_zero : ∀ b : Bool, vscale b (vzero : Vec (2 * r)) = vzero := fun b => funext fun _ => by simp [vscale, vzero]
  have hΨ_clean : ∀ t, pf.Ψ t =
      vxor (vxor pf.x0 (pf.A t))
        (vxor (vscale (pf.gStar t p) (pf.N p))
          (vxorFin (r - 1) (fun j => vscale (t (uL p q hpq j) && t (uR p q hpq j)) (pf.N (cgate p q hpq j))))) := by
    intro t; rw [pf.hΨ_def t, ← vxor_assoc]; congr 1
    funext i; simp only [vxor, vxorFin]
    rw [xorFin_split_pq (by omega) hpq (fun j => vscale (pf.gStar t j) (pf.N j) i), hNq_zero, hvscale_zero]
    simp only [vzero, Bool.false_xor]
    congr 1; exact xorFin_congr fun j => by rw [hgStar_clean j t]
  -- Subspace `H0 := {t | t up = false}` (`|H0| = 2^(2*r - 1)`):
  let H0 : LinSub (2 * r) := coordZeroSub (fun u => decide (u = up))
  have hH0_len : H0.vecs.length = 2 ^ (2 * r - 1) := by
    rw [coordZeroSub_length, countFalse_eq_sumFin, sumFin_split_coords (by omega) hpq]
    have h1 : (if decide (up = up) then 0 else 1) = 0 := by simp
    have h2 : (if decide (uq = up) then 0 else 1) = 1 := by simp [hup_ne_uq.symm]
    have h3 : sumFin (r - 1) (fun j => (if decide (uL p q hpq j = up) then 0 else 1) +
        (if decide (uR p q hpq j = up) then 0 else 1)) = 2 * (r - 1) := by
      have hc : sumFin (r - 1) (fun j => (if decide (uL p q hpq j = up) then 0 else 1) +
          (if decide (uR p q hpq j = up) then 0 else 1)) = sumFin (r - 1) (fun _ => 2) :=
        sumFin_congr fun j => by simp [huL_up j, huR_up j]
      rw [hc, sumFin_const]; omega
    rw [h1, h2, h3]; congr 1; omega
  have hH0_eq_filter : H0.vecs = ((LinSub.all (2 * r)).filterLinear (fun v => v up) (fun _ _ => rfl)).vecs := by
    refine List.filter_congr fun v _ => ?_
    change coordMask (fun u => decide (u = up)) v = !v up
    cases hv : v up
    · refine allFin_true_iff.mpr fun u => ?_
      by_cases hu : u = up
      · subst hu; simp [hv]
      · simp [hu]
    · refine Bool.eq_false_iff.mpr fun hall => ?_
      have := allFin_true_iff.mp hall up; simp [hv] at this
  -- `B0` formula on `H0`: `B0 x y = polar (blkQ_lt true) x y ^^ (x uq && vdot dp2 y ^^ y uq && vdot dp2 x)`!
  let B0 : Vec (2 * r) → Vec (2 * r) → Bool := fun x y => polar h0 (pf.A x) (pf.A y)
  have hB0_H0 : ∀ x y : Vec (2 * r), x up = false → y up = false →
      B0 x y = xor (polar (blkQ_lt p q hpq (fun _ => true)) x y)
                   (xor (x uq && vdot dp2 y) (y uq && vdot dp2 x)) := by
    intro x y hx hy
    have hB0_ab : IsAltBilin B0 := ⟨fun u1 u2 v => by dsimp only [B0]; rw [pf.hA_lin, hq0.polar_linear_left],
      fun u v => polar_symm h0 _ _, fun u => polar_diag h0 _⟩
    rw [hB0_ab.expand x y]
    have hRHS_exp : xor (polar (blkQ_lt p q hpq (fun _ => true)) x y)
        (xor (x uq && vdot dp2 y) (y uq && vdot dp2 x)) =
        xorFin (2 * r) (fun a => xorFin (2 * r) (fun b => (x a && y b) &&
          xor (polar (blkQ_lt p q hpq (fun _ => true)) (vbasis a) (vbasis b))
              (xor (decide (a = uq) && dp2 b) (decide (b = uq) && dp2 a)))) := by
      have h1 := (polar_isAltBilin (blkQ_lt_quad p q hpq (fun _ => true))).expand x y
      have h2 : (x uq && vdot dp2 y) = xorFin (2 * r) (fun a => xorFin (2 * r) (fun b => (x a && y b) && (decide (a = uq) && dp2 b))) := by
        rw [xorFin_single uq _ (fun a ha => by
          rw [xorFin_congr (g := fun _ => false) fun b => by simp [ha]]
          exact xorFin_zero (2 * r))]
        dsimp only [vdot]; rw [← xorFin_and_left]
        exact xorFin_congr fun b => by simp only [decide_true, Bool.true_and]; cases x uq <;> cases y b <;> cases dp2 b <;> rfl
      have h3 : (y uq && vdot dp2 x) = xorFin (2 * r) (fun a => xorFin (2 * r) (fun b => (x a && y b) && (decide (b = uq) && dp2 a))) := by
        rw [xorFin_comm, xorFin_single uq _ (fun b hb => by
          rw [xorFin_congr (g := fun _ => false) fun a => by simp [hb]]
          exact xorFin_zero (2 * r))]
        dsimp only [vdot]; rw [← xorFin_and_left]
        exact xorFin_congr fun a => by simp only [decide_true, Bool.true_and]; cases y uq <;> cases x a <;> cases dp2 a <;> rfl
      rw [h1, h2, h3, ← xorFin_xor, ← xorFin_xor]
      exact xorFin_congr fun a => by
        rw [← xorFin_xor, ← xorFin_xor]
        exact xorFin_congr fun b => by
          cases (x a && y b) <;> cases polar (blkQ_lt p q hpq (fun _ => true)) (vbasis a) (vbasis b) <;>
            cases (decide (a = uq) && dp2 b) <;> cases (decide (b = uq) && dp2 a) <;> rfl
    rw [hRHS_exp]
    refine xorFin_congr fun a => xorFin_congr fun b => ?_
    by_cases ha : a = up
    · subst ha; simp [hx]
    · by_cases hb : b = up
      · subst hb; simp [hy]
      · congr 1
        have huq_def : uqIdx p q hpq = uq := rfl
        rcases coord_decomp hpq a with rfl | rfl | ⟨j, rfl | rfl⟩
        · exact absurd rfl ha
        · rw [huq_def]
          rcases coord_decomp hpq b with rfl | rfl | ⟨k, rfl | rfl⟩
          · exact absurd rfl hb
          · rw [huq_def]; dsimp only [B0]; rw [polar_diag, blkQ_lt_pol]
            rw [xorFin_congr (g := fun _ => false) fun i => by simp [vbasis, (huL_uq i).symm]]
            rw [xorFin_zero (r - 1)]; simp only [decide_true, Bool.true_and, Bool.false_xor]
            cases dp2 uq <;> rfl
          · dsimp only [B0]; rw [polar_symm, hpol_uq_all _ (huL_uq k), blkQ_lt_pol]
            rw [xorFin_congr (g := fun _ => false) fun i => by simp [vbasis, (huL_uq i).symm, (huR_uq i).symm]]
            rw [xorFin_zero (r - 1)]; simp [huL_uq k]
          · dsimp only [B0]; rw [polar_symm, hpol_uq_all _ (huR_uq k), blkQ_lt_pol]
            rw [xorFin_congr (g := fun _ => false) fun i => by simp [vbasis, (huL_uq i).symm, (huR_uq i).symm]]
            rw [xorFin_zero (r - 1)]; simp [huR_uq k]
        · rcases coord_decomp hpq b with rfl | rfl | ⟨k, rfl | rfl⟩
          · exact absurd rfl hb
          · rw [huq_def]; dsimp only [B0]; rw [hpol_uq_all _ (huL_uq j), blkQ_lt_pol]
            rw [xorFin_congr (g := fun _ => false) fun i => by simp [vbasis, (huL_uq i).symm, (huR_uq i).symm]]
            rw [xorFin_zero (r - 1)]; simp [huL_uq j]
          · dsimp only [B0]; rw [blkQ_lt_pol]
            rw [xorFin_congr (g := fun _ => false) fun i => by simp [vbasis, uL_ne_uR_any hpq j i, uL_ne_uR_any hpq k i]]
            rw [xorFin_zero (r - 1)]; simp only [huL_uq j, huL_uq k, decide_false, Bool.false_and, Bool.xor_false]
            by_cases hjk : j = k
            · subst hjk; exact polar_diag h0 _
            · exact (hdeg2_E0 j k hjk).1
          · dsimp only [B0]; rw [blkQ_lt_pol]
            simp only [huL_uq j, huR_uq k, decide_false, Bool.false_and, Bool.xor_false]
            by_cases hjk : j = k
            · subst hjk; rw [hd_all j, xorFin_single j _ (fun i hi => by
                have h1 : uL p q hpq j ≠ uL p q hpq i := fun e => hi (uL_inj hpq e).symm
                simp [vbasis, h1, uL_ne_uR_any hpq j i])]
              simp [vbasis, uL_ne_uR_any hpq j j]
            · rw [(hdeg2_E0 j k hjk).2.1]
              rw [xorFin_congr (g := fun _ => false) fun i => by
                by_cases hij : i = j
                · subst hij; have h2 : uR p q hpq k ≠ uR p q hpq i := fun e => hjk (uR_inj hpq e).symm
                  simp [vbasis, h2, uL_ne_uR_any hpq i i]
                · have h1 : uL p q hpq j ≠ uL p q hpq i := fun e => hij (uL_inj hpq e).symm
                  simp [vbasis, h1, uL_ne_uR_any hpq j i]]
              exact (xorFin_zero (r - 1)).symm
        · rcases coord_decomp hpq b with rfl | rfl | ⟨k, rfl | rfl⟩
          · exact absurd rfl hb
          · rw [huq_def]; dsimp only [B0]; rw [hpol_uq_all _ (huR_uq j), blkQ_lt_pol]
            rw [xorFin_congr (g := fun _ => false) fun i => by simp [vbasis, (huL_uq i).symm, (huR_uq i).symm]]
            rw [xorFin_zero (r - 1)]; simp [huR_uq j]
          · dsimp only [B0]; rw [blkQ_lt_pol]
            simp only [huR_uq j, huL_uq k, decide_false, Bool.false_and, Bool.xor_false]
            by_cases hjk : j = k
            · subst hjk; rw [polar_symm, hd_all j, xorFin_single j _ (fun i hi => by
                have h1 : uR p q hpq j ≠ uR p q hpq i := fun e => hi (uR_inj hpq e).symm
                simp [vbasis, h1, (uL_ne_uR_any hpq i j).symm])]
              simp [vbasis, (uL_ne_uR_any hpq j j).symm]
            · rw [(hdeg2_E0 j k hjk).2.2.1]
              rw [xorFin_congr (g := fun _ => false) fun i => by
                by_cases hij : i = j
                · subst hij; have h2 : uL p q hpq k ≠ uL p q hpq i := fun e => hjk (uL_inj hpq e).symm
                  simp [vbasis, h2, (uL_ne_uR_any hpq i i).symm]
                · have h1 : uR p q hpq j ≠ uR p q hpq i := fun e => hij (uR_inj hpq e).symm
                  simp [vbasis, h1, (uL_ne_uR_any hpq i j).symm]]
              exact (xorFin_zero (r - 1)).symm
          · dsimp only [B0]; rw [blkQ_lt_pol]
            rw [xorFin_congr (g := fun _ => false) fun i => by simp [vbasis, (uL_ne_uR_any hpq i j).symm, (uL_ne_uR_any hpq i k).symm]]
            rw [xorFin_zero (r - 1)]; simp only [huR_uq j, huR_uq k, decide_false, Bool.false_and, Bool.xor_false]
            by_cases hjk : j = k
            · subst hjk; exact polar_diag h0 _
            · exact (hdeg2_E0 j k hjk).2.2.2
  -- **CORE CONTRADICTION ENGINE for any `(h1', a')` with `Sa' q = false`!**
  have hfinal_contra : ∀ (h1' : Vec (2 * r) → Bool),
      IsQuadratic h1' → Nondegenerate h1' → Nondegenerate (plus h0 h1') →
      ∀ (ca : Bool) (aa : Vec (2 * r)) (Sp : Bool) (Sc : Fin (r - 1) → Bool),
      let a' : Vec (2 * r) → Bool := fun x =>
        xor ca (xor (vdot aa x) (xor (Sp && gs p x) (xorFin (r - 1) (fun j => Sc j && gs (cgate p q hpq j) x))))
      ((2 ^ (2 * (2 * r) - 2) : Nat) : Int) ≤
        correlation (allVec (2 * r)) h1' a' * correlation (allVec (2 * r)) h1' a' →
      False := by
    intro h1' hq1' hnd1' hnd01' ca aa Sp Sc a' hlb
    -- Reusable `H0` Gauss-sum bound for any quadratic `R` with `polar R = B1 ^^ polar (blkQ_lt S)`:
    let B1 : Vec (2 * r) → Vec (2 * r) → Bool := fun x y => polar h1' (pf.A x) (pf.A y)
    let B01 : Vec (2 * r) → Vec (2 * r) → Bool := fun x y => polar (plus h0 h1') (pf.A x) (pf.A y)
    have hB1 : IsAltBilin B1 := ⟨fun u1 u2 v => by dsimp only [B1]; rw [pf.hA_lin, hq1'.polar_linear_left],
      fun u v => polar_symm h1' _ _, fun u => polar_diag h1' _⟩
    have hB01 : IsAltBilin B01 := ⟨fun u1 u2 v => by dsimp only [B01]; rw [pf.hA_lin, (quad_plus hq0 hq1').polar_linear_left],
      fun u v => polar_symm (plus h0 h1') _ _, fun u => polar_diag (plus h0 h1') _⟩
    let W0 := LinSub.all (2 * r)
    have hker_W0_le1 : ∀ (f : Vec (2 * r) → Bool) (hnd : Nondegenerate f)
        (hBf : IsAltBilin (fun x y => polar f (pf.A x) (pf.A y))),
        (W0.ker (fun x y => polar f (pf.A x) (pf.A y)) hBf).vecs.length ≤ 1 := by
      intro f hnd hBf
      have := nodup_length_le (W0.ker _ hBf).nodup (l2 := [vzero]) (fun y hy => by
        have hy' := (W0.mem_ker_iff _ hBf y).mp hy
        have hy0 : y = vzero := Classical.byContradiction fun hne => by
          have hAy_nz : pf.A y ≠ vzero := fun e => hne (by have := congrArg pf.M e; rwa [pf.hMA, hM0] at this)
          obtain ⟨w, hw⟩ := hnd (pf.A y) hAy_nz
          have h0 := hy'.2 (pf.M w) (mem_allVec _ _)
          rw [pf.hAM w] at h0; rw [h0] at hw; cases hw
        subst hy0; exact .head _)
      simpa using this
    have hker_H0_nd : ∀ (f : Vec (2 * r) → Bool) (hnd : Nondegenerate f)
        (hBf : IsAltBilin (fun x y => polar f (pf.A x) (pf.A y))),
        (H0.ker (fun x y => polar f (pf.A x) (pf.A y)) hBf).vecs.length ≤ 2 := by
      intro f hnd hBf
      let Hf := W0.filterLinear (fun v => v up) (fun _ _ => rfl)
      have hlen_eq : (H0.ker _ hBf).vecs.length = (Hf.ker _ hBf).vecs.length := by
        have hsub1 : (H0.ker _ hBf).vecs.length ≤ (Hf.ker _ hBf).vecs.length :=
          nodup_length_le (H0.ker _ hBf).nodup fun y hy => by
            have hy' := (H0.mem_ker_iff _ hBf y).mp hy
            refine (Hf.mem_ker_iff _ hBf y).mpr ⟨by rw [← hH0_eq_filter]; exact hy'.1, fun x hx =>
              hy'.2 x (by rw [hH0_eq_filter]; exact hx)⟩
        have hsub2 : (Hf.ker _ hBf).vecs.length ≤ (H0.ker _ hBf).vecs.length :=
          nodup_length_le (Hf.ker _ hBf).nodup fun y hy => by
            have hy' := (Hf.mem_ker_iff _ hBf y).mp hy
            refine (H0.mem_ker_iff _ hBf y).mpr ⟨by rw [hH0_eq_filter]; exact hy'.1, fun x hx =>
              hy'.2 x (by rw [← hH0_eq_filter]; exact hx)⟩
        omega
      rw [hlen_eq]
      have hf := W0.ker_filter_le (fun v => v up) (fun _ _ => rfl) _ hBf
      have hw := hker_W0_le1 f hnd hBf
      dsimp only [Hf]; omega
    -- Define `Kcap`: `2^9` when `r = 9`, `2^(r + 1)` when `10 ≤ r`!
    let Kcap : Nat := if r = 9 then 2 ^ 9 else 2 ^ (r + 1)
    have hker_R_le : ∀ (R : Vec (2 * r) → Bool) (hqR : IsQuadratic R) (S : Fin (r - 1) → Bool),
        (∀ x y, polar R x y = xor (B1 x y) (polar (blkQ_lt p q hpq S) x y)) →
        (H0.ker (polar R) (polar_isAltBilin hqR)).vecs.length ≤ Kcap := by
      intro R hqR S hpol_R
      let Ba : Vec (2 * r) → Vec (2 * r) → Bool := polar (blkQ_lt p q hpq S)
      let B0a : Vec (2 * r) → Vec (2 * r) → Bool := fun x y => xor (B0 x y) (Ba x y)
      have hBa : IsAltBilin Ba := polar_isAltBilin (blkQ_lt_quad p q hpq S)
      have hB0a : IsAltBilin B0a := ⟨fun u1 u2 v => by
          dsimp only [B0a, B0]; rw [pf.hA_lin, hq0.polar_linear_left, hBa.linear_left]
          cases polar h0 (pf.A u1) (pf.A v) <;> cases polar h0 (pf.A u2) (pf.A v) <;>
            cases Ba u1 v <;> cases Ba u2 v <;> rfl,
        fun u v => by dsimp only [B0a, B0]; rw [polar_symm, hBa.symm],
        fun u => by dsimp only [B0a, B0]; rw [polar_diag, hBa.diag]; rfl⟩
      -- Lower bound `|H0.ker Ba| ≥ 2 * 4^(countFalse (r - 1) S)`:
      have hker_Ba : 2 * 4 ^ countFalse (r - 1) S ≤ (H0.ker Ba hBa).vecs.length := by
        let fix1 : Fin (2 * r) → Bool := fun u =>
          if u = up then true
          else if u = uq then false
          else !allFin (r - 1) (fun j => !((decide (u = uL p q hpq j) || decide (u = uR p q hpq j)) && S j))
        let U1 := coordZeroSub fix1
        have hfix1_up : fix1 up = true := by simp [fix1]
        have hfix1_uq : fix1 uq = false := by simp [fix1, hup_ne_uq.symm]
        have hfix1_clean : ∀ j : Fin (r - 1), fix1 (uL p q hpq j) = S j ∧ fix1 (uR p q hpq j) = S j := by
          intro j; constructor
          · dsimp only [fix1]; simp only [huL_up j, huL_uq j, ↓reduceIte]
            cases hSj : S j
            · have hall : allFin (r - 1) (fun i => !((decide (uL p q hpq j = uL p q hpq i) || decide (uL p q hpq j = uR p q hpq i)) && S i)) = true :=
                allFin_true_iff.mpr fun i => by
                  by_cases hij : i = j
                  · subst hij; simp [hSj]
                  · have h1 : uL p q hpq j ≠ uL p q hpq i := fun e => hij (uL_inj hpq e).symm
                    simp [h1, uL_ne_uR_any hpq j i]
              rw [hall]; rfl
            · have hno : allFin (r - 1) (fun i => !((decide (uL p q hpq j = uL p q hpq i) || decide (uL p q hpq j = uR p q hpq i)) && S i)) = false :=
                Bool.eq_false_iff.mpr fun hall => by have := allFin_true_iff.mp hall j; simp [hSj] at this
              rw [hno]; rfl
          · dsimp only [fix1]; simp only [huR_up j, huR_uq j, ↓reduceIte]
            cases hSj : S j
            · have hall : allFin (r - 1) (fun i => !((decide (uR p q hpq j = uL p q hpq i) || decide (uR p q hpq j = uR p q hpq i)) && S i)) = true :=
                allFin_true_iff.mpr fun i => by
                  by_cases hij : i = j
                  · subst hij; simp [hSj]
                  · have h2 : uR p q hpq j ≠ uR p q hpq i := fun e => hij (uR_inj hpq e).symm
                    simp [h2, (uL_ne_uR_any hpq i j).symm]
              rw [hall]; rfl
            · have hno : allFin (r - 1) (fun i => !((decide (uR p q hpq j = uL p q hpq i) || decide (uR p q hpq j = uR p q hpq i)) && S i)) = false :=
                Bool.eq_false_iff.mpr fun hall => by have := allFin_true_iff.mp hall j; simp [hSj] at this
              rw [hno]; rfl
        have hU1_len : U1.vecs.length = 2 * 4 ^ countFalse (r - 1) S := by
          rw [coordZeroSub_length, countFalse_eq_sumFin, sumFin_split_coords (by omega) hpq, hfix1_up, hfix1_uq]
          simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add]
          have hsum : sumFin (r - 1) (fun j => (if fix1 (uL p q hpq j) then 0 else 1) + (if fix1 (uR p q hpq j) then 0 else 1)) =
              2 * countFalse (r - 1) S := by
            rw [countFalse_eq_sumFin]
            have hc : sumFin (r - 1) (fun j => (if fix1 (uL p q hpq j) then 0 else 1) + (if fix1 (uR p q hpq j) then 0 else 1)) =
                sumFin (r - 1) (fun j => (if S j then 0 else 1) + (if S j then 0 else 1)) :=
              sumFin_congr fun j => by rw [(hfix1_clean j).1, (hfix1_clean j).2]
            rw [hc, sumFin_add]; omega
          rw [hsum, Nat.pow_add, Nat.pow_one, Nat.pow_mul]
        rw [← hU1_len]
        refine nodup_length_le U1.nodup fun y hy => ?_
        have hy' := (mem_coordZeroSub_iff fix1 y).mp hy
        refine (H0.mem_ker_iff Ba hBa y).mpr ⟨(mem_coordZeroSub_iff _ y).mpr fun u hu => by
          have : u = up := of_decide_eq_true hu; subst this; exact hy' up hfix1_up, fun x _ => ?_⟩
        dsimp only [Ba]; rw [blkQ_lt_pol]
        rw [xorFin_congr (g := fun _ => false) fun j => by
          cases hSj : S j
          · rfl
          · have hL0 := hy' (uL p q hpq j) (by rw [(hfix1_clean j).1, hSj])
            have hR0 := hy' (uR p q hpq j) (by rw [(hfix1_clean j).2, hSj])
            rw [hL0, hR0]; simp]
        exact xorFin_zero (r - 1)
      -- Lower bound `4^(countFalse (r - 1) (!S)) ≤ 2 * |H0.ker B0a|`:
      have hker_B0a : 4 ^ countFalse (r - 1) (fun j => !S j) ≤ 2 * (H0.ker B0a hB0a).vecs.length := by
        let fix2 : Fin (2 * r) → Bool := fun u =>
          if u = up then true
          else if u = uq then true
          else !allFin (r - 1) (fun j => !((decide (u = uL p q hpq j) || decide (u = uR p q hpq j)) && !S j))
        let U2 := coordZeroSub fix2
        have hfix2_up : fix2 up = true := by simp [fix2]
        have hfix2_uq : fix2 uq = true := by simp [fix2, hup_ne_uq.symm]
        have hfix2_clean : ∀ j : Fin (r - 1), fix2 (uL p q hpq j) = !S j ∧ fix2 (uR p q hpq j) = !S j := by
          intro j; constructor
          · dsimp only [fix2]; simp only [huL_up j, huL_uq j, ↓reduceIte]
            cases hSj : S j
            · have hno : allFin (r - 1) (fun i => !((decide (uL p q hpq j = uL p q hpq i) || decide (uL p q hpq j = uR p q hpq i)) && !S i)) = false :=
                Bool.eq_false_iff.mpr fun hall => by have := allFin_true_iff.mp hall j; simp [hSj] at this
              rw [hno]
            · have hall : allFin (r - 1) (fun i => !((decide (uL p q hpq j = uL p q hpq i) || decide (uL p q hpq j = uR p q hpq i)) && !S i)) = true :=
                allFin_true_iff.mpr fun i => by
                  by_cases hij : i = j
                  · subst hij; simp [hSj]
                  · have h1 : uL p q hpq j ≠ uL p q hpq i := fun e => hij (uL_inj hpq e).symm
                    simp [h1, uL_ne_uR_any hpq j i]
              rw [hall]
          · dsimp only [fix2]; simp only [huR_up j, huR_uq j, ↓reduceIte]
            cases hSj : S j
            · have hno : allFin (r - 1) (fun i => !((decide (uR p q hpq j = uL p q hpq i) || decide (uR p q hpq j = uR p q hpq i)) && !S i)) = false :=
                Bool.eq_false_iff.mpr fun hall => by have := allFin_true_iff.mp hall j; simp [hSj] at this
              rw [hno]
            · have hall : allFin (r - 1) (fun i => !((decide (uR p q hpq j = uL p q hpq i) || decide (uR p q hpq j = uR p q hpq i)) && !S i)) = true :=
                allFin_true_iff.mpr fun i => by
                  by_cases hij : i = j
                  · subst hij; simp [hSj]
                  · have h2 : uR p q hpq j ≠ uR p q hpq i := fun e => hij (uR_inj hpq e).symm
                    simp [h2, (uL_ne_uR_any hpq i j).symm]
              rw [hall]
        have hU2_len : U2.vecs.length = 4 ^ countFalse (r - 1) (fun j => !S j) := by
          rw [coordZeroSub_length, countFalse_eq_sumFin, sumFin_split_coords (by omega) hpq, hfix2_up, hfix2_uq]
          simp only [↓reduceIte, Nat.zero_add]
          have hsum : sumFin (r - 1) (fun j => (if fix2 (uL p q hpq j) then 0 else 1) + (if fix2 (uR p q hpq j) then 0 else 1)) =
              2 * countFalse (r - 1) (fun j => !S j) := by
            rw [countFalse_eq_sumFin]
            have hc : sumFin (r - 1) (fun j => (if fix2 (uL p q hpq j) then 0 else 1) + (if fix2 (uR p q hpq j) then 0 else 1)) =
                sumFin (r - 1) (fun j => (if !S j then 0 else 1) + (if !S j then 0 else 1)) :=
              sumFin_congr fun j => by rw [(hfix2_clean j).1, (hfix2_clean j).2]
            rw [hc, sumFin_add]; omega
          rw [hsum, Nat.pow_mul]
        let U2' := U2.filterLinear (vdot dp2) (vdot_xor_right dp2)
        have hU2'_ge := U2.filterLinear_length_ge (vdot dp2) (vdot_xor_right dp2)
        have hU2'_sub : U2'.vecs.length ≤ (H0.ker B0a hB0a).vecs.length := by
          refine nodup_length_le U2'.nodup fun y hy => ?_
          have hyf := List.mem_filter.mp hy
          have hy' := (mem_coordZeroSub_iff fix2 y).mp hyf.1
          have hdp2_0 : vdot dp2 y = false := by simpa using hyf.2
          have hy_up : y up = false := hy' up hfix2_up
          have hy_uq : y uq = false := hy' uq hfix2_uq
          refine (H0.mem_ker_iff B0a hB0a y).mpr ⟨(mem_coordZeroSub_iff _ y).mpr fun u hu => by
            have : u = up := of_decide_eq_true hu; subst this; exact hy_up, fun x hx => ?_⟩
          have hx_up : x up = false := (mem_coordZeroSub_iff _ x).mp hx up (decide_eq_true rfl)
          dsimp only [B0a, Ba]
          rw [hB0_H0 x y hx_up hy_up, hy_uq, hdp2_0, Bool.and_false, Bool.false_and, Bool.xor_false, Bool.xor_false,
              blkQ_lt_pol, blkQ_lt_pol, ← xorFin_xor]
          rw [xorFin_congr (g := fun _ => false) fun j => by
            cases hSj : S j
            · have hL0 := hy' (uL p q hpq j) (by rw [(hfix2_clean j).1, hSj]; rfl)
              have hR0 := hy' (uR p q hpq j) (by rw [(hfix2_clean j).2, hSj]; rfl)
              rw [hL0, hR0]; simp
            · simp]
          exact xorFin_zero (r - 1)
        dsimp only [U2'] at hU2'_ge hU2'_sub; omega
      -- Combine via `H0.ker_subadd` + `H0.ker_even_codim`!
      have hsub1 : (H0.ker (polar R) (polar_isAltBilin hqR)).vecs.length * (H0.ker Ba hBa).vecs.length ≤
          H0.vecs.length * (H0.ker B1 hB1).vecs.length :=
        H0.ker_subadd B1 (polar R) Ba hB1 (polar_isAltBilin hqR) hBa (fun x _ y _ => by
          rw [hpol_R x y]; dsimp only [B1, Ba]
          cases polar h1' (pf.A x) (pf.A y) <;> cases polar (blkQ_lt p q hpq S) x y <;> rfl)
      have hsub2 : (H0.ker (polar R) (polar_isAltBilin hqR)).vecs.length * (H0.ker B0a hB0a).vecs.length ≤
          H0.vecs.length * (H0.ker B01 hB01).vecs.length :=
        H0.ker_subadd B01 (polar R) B0a hB01 (polar_isAltBilin hqR) hB0a (fun x _ y _ => by
          rw [hpol_R x y]; dsimp only [B01, B0a, B0, Ba, B1]; rw [polar_plus]
          cases polar h0 (pf.A x) (pf.A y) <;> cases polar h1' (pf.A x) (pf.A y) <;> cases polar (blkQ_lt p q hpq S) x y <;> rfl)
      let K := (H0.ker (polar R) (polar_isAltBilin hqR)).vecs.length
      have hB1_le : (H0.ker B1 hB1).vecs.length ≤ 2 := hker_H0_nd h1' hnd1' hB1
      have hB01_le : (H0.ker B01 hB01).vecs.length ≤ 2 := hker_H0_nd (plus h0 h1') hnd01' hB01
      have hK1 : K * (2 * 4 ^ countFalse (r - 1) S) ≤ 2 ^ (2 * r - 1) * 2 :=
        Nat.le_trans (Nat.mul_le_mul_left K hker_Ba) (by rw [hH0_len] at hsub1; exact Nat.le_trans hsub1 (Nat.mul_le_mul_left _ hB1_le))
      have hK1' : K * 4 ^ countFalse (r - 1) S ≤ 2 ^ (2 * r - 1) := by
        have hre : K * (2 * 4 ^ countFalse (r - 1) S) = K * 4 ^ countFalse (r - 1) S * 2 := by ac_rfl
        rw [hre] at hK1; exact Nat.le_of_mul_le_mul_right hK1 (by omega)
      have hK2 : K * 4 ^ countFalse (r - 1) (fun j => !S j) ≤ 2 * (2 ^ (2 * r - 1) * 2) := by
        have hm := Nat.mul_le_mul_left K hker_B0a
        have hre : K * (2 * (H0.ker B0a hB0a).vecs.length) = 2 * (K * (H0.ker B0a hB0a).vecs.length) := by ac_rfl
        rw [hre] at hm
        rw [hH0_len] at hsub2
        exact Nat.le_trans hm (Nat.mul_le_mul_left 2 (Nat.le_trans hsub2 (Nat.mul_le_mul_left _ hB01_le)))
      have hK_le_rp1 : K ≤ 2 ^ (r + 1) := by
        have hmul := Nat.mul_le_mul hK1' hK2
        have hpow : 4 ^ countFalse (r - 1) S * 4 ^ countFalse (r - 1) (fun j => !S j) = 2 ^ (2 * (r - 1)) := by
          rw [← Nat.pow_add, countFalse_compl]; have h4 : (4 : Nat) = 2 ^ 2 := rfl; rw [h4, ← Nat.pow_mul]
        have hre1 : K * 4 ^ countFalse (r - 1) S * (K * 4 ^ countFalse (r - 1) (fun j => !S j)) =
            K * K * 2 ^ (2 * (r - 1)) := by rw [← hpow]; ac_rfl
        have hre2 : 2 ^ (2 * r - 1) * (2 * (2 ^ (2 * r - 1) * 2)) = (2 ^ (r + 1)) * (2 ^ (r + 1)) * 2 ^ (2 * (r - 1)) := by
          have hl : 2 ^ (2 * r - 1) * (2 * (2 ^ (2 * r - 1) * 2)) = 2 ^ 2 * (2 ^ (2 * r - 1) * 2 ^ (2 * r - 1)) := by
            rw [Nat.mul_comm (2 ^ (2 * r - 1)) 2, ← Nat.mul_assoc 2 2, Nat.mul_left_comm (2 ^ (2 * r - 1)) (2 * 2),
                ← Nat.mul_assoc]
          rw [hl, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
          congr 1; omega
        rw [hre1, hre2] at hmul
        have hsq : K * K ≤ 2 ^ (r + 1) * 2 ^ (r + 1) :=
          Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
        refine Classical.byContradiction fun hgt => ?_
        have hlt : 2 ^ (r + 1) < K := by omega
        have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
      by_cases hr9 : r = 9
      · subst hr9; simp only [Kcap, ↓reduceIte]
        obtain ⟨k, hk⟩ := H0.ker_even_codim (polar R) (polar_isAltBilin hqR)
        rw [hH0_len] at hk
        -- `2^17 = 4^k * K` and `K ≤ 2^10`: check `k ≥ 4` (since `k ≤ 3 → 4^k ≤ 64 → 4^k * K ≤ 64 * 1024 = 2^16 < 2^17`)!
        have hk4 : 4 ≤ k := by
          refine Classical.byContradiction fun hlt => ?_
          have hle3 : k ≤ 3 := by omega
          have h4k : 4 ^ k ≤ 4 ^ 3 := Nat.pow_le_pow_right (by omega) hle3
          have hmul := Nat.mul_le_mul h4k hK_le_rp1
          change 4 ^ k * K ≤ 4 ^ 3 * 2 ^ 10 at hmul
          rw [← hk] at hmul
          have h1 : 2 ^ (2 * 9 - 1) = 131072 := by decide
          have h2 : 4 ^ 3 * 2 ^ 10 = 65536 := by decide
          omega
        have h44 : 2 ^ 8 ≤ 4 ^ k := Nat.le_trans (by decide : 2 ^ 8 ≤ 4 ^ 4) (Nat.pow_le_pow_right (by omega) hk4)
        have hmul : 2 ^ 8 * K ≤ 2 ^ 17 := by rw [hk]; exact Nat.mul_le_mul_right K h44
        have h217 : 2 ^ 17 = 2 ^ 8 * 2 ^ 9 := by decide
        rw [h217] at hmul
        exact Nat.le_of_mul_le_mul_left hmul (by decide)
      · simp only [Kcap, hr9, ↓reduceIte]; exact hK_le_rp1
    -- Split `correlation (allVec (2 * r)) h1' a'` via `charSum_split_coord up`!
    have hcorr_Ψ : correlation (allVec (2 * r)) h1' a' =
        charSum (allVec (2 * r)) (fun t => xor (h1' (pf.Ψ t)) (a' (pf.Ψ t))) := by
      change charSum (allVec (2 * r)) (fun x => xor (h1' x) (a' x)) = _
      exact (charSum_bij (allVec_nodup _) (allVec_nodup _)
        (fun t1 _ t2 _ h => by have := congrArg pf.Φ h; rwa [pf.hΦΨ, pf.hΦΨ] at this)
        (fun _ _ => mem_allVec _ _) rfl (fun x => xor (h1' x) (a' x))).symm
    rw [hcorr_Ψ, charSum_split_coord up] at hlb
    let S0 : Int := charSum H0.vecs (fun s => xor (h1' (pf.Ψ s)) (a' (pf.Ψ s)))
    let S1 : Int := charSum H0.vecs (fun s => xor (h1' (pf.Ψ (vxor (vbasis up) s))) (a' (pf.Ψ (vxor (vbasis up) s))))
    change ((2 ^ (2 * (2 * r) - 2) : Nat) : Int) ≤ (S0 + S1) * (S0 + S1) at hlb
    let M : Int := ((2 ^ (2 * r - 1) : Nat) : Int) * ((Kcap : Nat) : Int)
    -- Helper: rewrite `vxorFin (r - 1) (fun j => vscale (t (uL j) && t (uR j)) (pf.N (cgate j)))` using `u1, u2`!
    have hclean_shift : ∀ (t : Vec (2 * r)),
        vxorFin (r - 1) (fun j => vscale (t (uL p q hpq j) && t (uR p q hpq j)) (pf.N (cgate p q hpq j))) =
        vxor (vscale (blkQ_lt p q hpq c1 t) u1) (vscale (blkQ_lt p q hpq c2 t) u2) := by
      intro t; funext i; simp only [vxorFin, vxor, vscale, blkQ_lt]
      have h1 : (xorFin (r - 1) (fun j => c1 j && (t (uL p q hpq j) && t (uR p q hpq j))) && u1 i) =
          xorFin (r - 1) (fun j => (t (uL p q hpq j) && t (uR p q hpq j)) && (c1 j && u1 i)) := by
        rw [Bool.and_comm, ← xorFin_and_left]
        exact xorFin_congr fun j => by cases c1 j <;> cases t (uL p q hpq j) <;> cases t (uR p q hpq j) <;> cases u1 i <;> rfl
      have h2 : (xorFin (r - 1) (fun j => c2 j && (t (uL p q hpq j) && t (uR p q hpq j))) && u2 i) =
          xorFin (r - 1) (fun j => (t (uL p q hpq j) && t (uR p q hpq j)) && (c2 j && u2 i)) := by
        rw [Bool.and_comm, ← xorFin_and_left]
        exact xorFin_congr fun j => by cases c2 j <;> cases t (uL p q hpq j) <;> cases t (uR p q hpq j) <;> cases u2 i <;> rfl
      rw [h1, h2, ← xorFin_xor]
      exact xorFin_congr fun j => by
        rw [hNc_span j]; simp only [vxor, vscale]
        cases (t (uL p q hpq j) && t (uR p q hpq j)) <;> cases (c1 j && u1 i) <;> cases (c2 j && u2 i) <;> rfl
    -- Helper: `vdot aa (pf.A s)` + linear polar term = affine + `blkQ_lt`!
    have hpeel_bound : ∀ (d : Nat) (xBase : Vec (2 * r)) (uV : Fin d → Vec (2 * r))
        (qS : Fin d → Vec (2 * r) → Bool) (maskS : Fin d → Fin (r - 1) → Bool)
        (cS : Fin d → Bool) (aS : Fin d → Vec (2 * r)) (cA : Bool) (aA : Vec (2 * r)) (maskA : Fin (r - 1) → Bool),
        (∀ k s, qS k s = xor (cS k) (xor (vdot (aS k) s) (blkQ_lt p q hpq (maskS k) s))) →
        let F := fun s => xor (h1' (vxor (vxor xBase (pf.A s)) (vxorFin d (fun k => vscale (qS k s) (uV k)))))
                              (xor cA (xor (vdot aA s) (blkQ_lt p q hpq maskA s)))
        charSum H0.vecs F * charSum H0.vecs F ≤ ((4 ^ d : Nat) : Int) * M := by
      intro d xBase uV qS maskS cS aS cA aA maskA hqS F
      obtain ⟨cP, αP, βP, hpeel⟩ := peel_quad_shift H0.vecs hq1' (fun s => vxor xBase (pf.A s)) d uV qS
        (fun s => xor cA (xor (vdot aA s) (blkQ_lt p q hpq maskA s)))
      dsimp only at hpeel
      let R : Vec (2 * r) → Bool := fun s =>
        xor (h1' (vxor xBase (pf.A s)))
            (xor (xor cA (xor (vdot aA s) (blkQ_lt p q hpq maskA s)))
                 (xor cP (xor (xorFin d (fun k => αP k && qS k s))
                              (xorFin d (fun k => βP k && polar h1' (vxor xBase (pf.A s)) (uV k))))))
      let S_tot : Fin (r - 1) → Bool := fun j => xor (maskA j) (xorFin d (fun k => αP k && maskS k j))
      have hR_split : ∃ (cL' : Bool) (aL' : Vec (2 * r)),
          R = plus (fun s => h1' (vxor xBase (pf.A s))) (plus (fun s => xor cL' (vdot aL' s)) (blkQ_lt p q hpq S_tot)) := by
        let cL' : Bool := xor cA (xor cP (xor (xorFin d (fun k => αP k && cS k)) (xorFin d (fun k => βP k && polar h1' xBase (uV k)))))
        let aL' : Vec (2 * r) := fun i =>
          xor (aA i) (xor (xorFin d (fun k => αP k && aS k i)) (xorFin d (fun k => βP k && polar h1' (pf.A (vbasis i)) (uV k))))
        refine ⟨cL', aL', funext fun s => ?_⟩
        dsimp only [R, plus, cL', aL', S_tot]
        have hα_s : xorFin d (fun k => αP k && qS k s) =
            xor (xorFin d (fun k => αP k && cS k))
              (xor (xorFin d (fun k => αP k && vdot (aS k) s))
                   (xorFin d (fun k => αP k && blkQ_lt p q hpq (maskS k) s))) := by
          rw [← xorFin_xor, ← xorFin_xor]
          exact xorFin_congr fun k => by
            rw [hqS k s]; cases αP k <;> cases cS k <;> cases vdot (aS k) s <;> cases blkQ_lt p q hpq (maskS k) s <;> rfl
        have hα_blk : xorFin d (fun k => αP k && blkQ_lt p q hpq (maskS k) s) =
            blkQ_lt p q hpq (fun j => xorFin d (fun k => αP k && maskS k j)) s := by
          dsimp only [blkQ_lt]
          have h1 : xorFin d (fun k => αP k && xorFin (r - 1) (fun j => maskS k j && (s (uL p q hpq j) && s (uR p q hpq j)))) =
              xorFin d (fun k => xorFin (r - 1) (fun j => (αP k && maskS k j) && (s (uL p q hpq j) && s (uR p q hpq j)))) :=
            xorFin_congr fun k => by
              rw [← xorFin_and_left]
              exact xorFin_congr fun j => by cases αP k <;> cases maskS k j <;> cases (s (uL p q hpq j) && s (uR p q hpq j)) <;> rfl
          rw [h1, xorFin_comm]
          exact xorFin_congr fun j => by
            rw [Bool.and_comm (xorFin d _), ← xorFin_and_left]
            exact xorFin_congr fun k => Bool.and_comm _ _
        have hβ_s : xorFin d (fun k => βP k && polar h1' (vxor xBase (pf.A s)) (uV k)) =
            xor (xorFin d (fun k => βP k && polar h1' xBase (uV k)))
                (xorFin d (fun k => βP k && polar h1' (pf.A s) (uV k))) := by
          rw [← xorFin_xor]
          exact xorFin_congr fun k => by
            rw [hq1'.polar_linear_left]
            cases βP k <;> cases polar h1' xBase (uV k) <;> cases polar h1' (pf.A s) (uV k) <;> rfl
        have hlin_s : vdot (fun i => xor (aA i) (xor (xorFin d (fun k => αP k && aS k i))
              (xorFin d (fun k => βP k && polar h1' (pf.A (vbasis i)) (uV k))))) s =
            xor (vdot aA s) (xor (xorFin d (fun k => αP k && vdot (aS k) s))
                                 (xorFin d (fun k => βP k && polar h1' (pf.A s) (uV k)))) := by
          have hv1 : xorFin d (fun k => αP k && vdot (aS k) s) =
              vdot (fun i => xorFin d (fun k => αP k && aS k i)) s := by
            dsimp only [vdot]
            have h1 : xorFin d (fun k => αP k && xorFin (2 * r) (fun i => aS k i && s i)) =
                xorFin d (fun k => xorFin (2 * r) (fun i => (αP k && aS k i) && s i)) :=
              xorFin_congr fun k => by
                rw [← xorFin_and_left]
                exact xorFin_congr fun i => by cases αP k <;> cases aS k i <;> cases s i <;> rfl
            rw [h1, xorFin_comm]
            exact xorFin_congr fun i => by
              rw [Bool.and_comm, ← xorFin_and_left]
              exact xorFin_congr fun k => Bool.and_comm _ _
          have hv2 : xorFin d (fun k => βP k && polar h1' (pf.A s) (uV k)) =
              vdot (fun i => xorFin d (fun k => βP k && polar h1' (pf.A (vbasis i)) (uV k))) s := by
            have hs_eq : pf.A s = vxorFin (2 * r) (fun i => pf.A (vscale (s i) (vbasis i))) := by
              rw [← lin_vxorFin pf.A pf.hA_lin hA0, ← vec_eq_vxorFin_vbasis s]
            rw [hs_eq]
            have h1 : xorFin d (fun k => βP k && polar h1' (vxorFin (2 * r) (fun i => pf.A (vscale (s i) (vbasis i)))) (uV k)) =
                xorFin d (fun k => xorFin (2 * r) (fun i => (βP k && polar h1' (pf.A (vbasis i)) (uV k)) && s i)) :=
              xorFin_congr fun k => by
                rw [polar_vxorFin_left hq1', ← xorFin_and_left]
                exact xorFin_congr fun i => by
                  rw [lin_vscale pf.A hA0, polar_vscale_left]
                  cases βP k <;> cases s i <;> cases polar h1' (pf.A (vbasis i)) (uV k) <;> rfl
            rw [h1, xorFin_comm]; dsimp only [vdot]
            exact xorFin_congr fun i => by
              rw [Bool.and_comm, ← xorFin_and_left]
              exact xorFin_congr fun k => Bool.and_comm _ _
          rw [hv1, hv2, ← vdot_xor_left, ← vdot_xor_left]; rfl
        have hblk_comb : xor (blkQ_lt p q hpq maskA s) (blkQ_lt p q hpq (fun j => xorFin d (fun k => αP k && maskS k j)) s) =
            blkQ_lt p q hpq (fun j => xor (maskA j) (xorFin d (fun k => αP k && maskS k j))) s := by
          dsimp only [blkQ_lt]; rw [← xorFin_xor]
          exact xorFin_congr fun j => by
            cases maskA j <;> cases xorFin d (fun k => αP k && maskS k j) <;> cases (s (uL p q hpq j) && s (uR p q hpq j)) <;> rfl
        rw [hα_s, hα_blk, hβ_s, hlin_s, ← hblk_comb]
        congr 1
        generalize cA = v1; generalize cP = v2; generalize xorFin d (fun k => αP k && cS k) = v3
        generalize xorFin d (fun k => βP k && polar h1' xBase (uV k)) = v4
        generalize vdot aA s = v5; generalize xorFin d (fun k => αP k && vdot (aS k) s) = v6
        generalize xorFin d (fun k => βP k && polar h1' (pf.A s) (uV k)) = v7
        generalize blkQ_lt p q hpq maskA s = v8; generalize blkQ_lt p q hpq (fun j => xorFin d (fun k => αP k && maskS k j)) s = v9
        have h2 : xor (xor v3 (xor v6 v9)) (xor v4 v7) = xor (xor v3 v4) (xor (xor v6 v7) v9) := by
          cases v3 <;> cases v4 <;> cases v6 <;> cases v7 <;> cases v9 <;> rfl
        rw [h2]
        generalize xor v3 v4 = w1; generalize xor v6 v7 = w2
        cases v1 <;> cases v2 <;> cases v5 <;> cases v8 <;> cases v9 <;> cases w1 <;> cases w2 <;> rfl
      obtain ⟨cL', aL', hR_eq⟩ := hR_split
      have hq_h1A : IsQuadratic (fun s => h1' (vxor xBase (pf.A s))) := ⟨fun x1 x2 y => by
        have hp : ∀ x y, polar (fun s => h1' (vxor xBase (pf.A s))) x y = B1 x y := fun x y => by
          have h := quad_2deriv hq1' xBase (pf.A x) (pf.A y)
          simpa only [polar, B1, pf.hA_lin, hA0, vxor_zero_right] using h
        rw [hp, hp, hp, hB1.linear_left]⟩
      have hqR : IsQuadratic R := by rw [hR_eq]; exact quad_plus hq_h1A (quad_plus (quad_affine cL' aL') (blkQ_lt_quad p q hpq S_tot))
      have hpol_R : ∀ x y, polar R x y = xor (B1 x y) (polar (blkQ_lt p q hpq S_tot) x y) := fun x y => by
        have hp1 : polar (fun s => h1' (vxor xBase (pf.A s))) x y = B1 x y := by
          have h := quad_2deriv hq1' xBase (pf.A x) (pf.A y)
          simpa only [polar, B1, pf.hA_lin, hA0, vxor_zero_right] using h
        rw [hR_eq, polar_plus, polar_plus, polar_affine, Bool.false_xor, hp1]
      have hgs := H0.gauss_sum_sq_le vzero hqR
      have hR0 : charSum H0.vecs (fun x => R (vxor vzero x)) = charSum H0.vecs R :=
        charSum_congr _ fun x => by rw [vxor_zero_left]
      rw [hR0, hH0_len] at hgs
      have hK_le := hker_R_le R hqR S_tot hpol_R
      have hR_le : charSum H0.vecs R * charSum H0.vecs R ≤ M := by
        have hm := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hK_le) (Int.natCast_nonneg (2 ^ (2 * r - 1)))
        dsimp only [M]; omega
      have hm := Int.mul_le_mul_of_nonneg_left hR_le (Int.natCast_nonneg (4 ^ d))
      change charSum H0.vecs F * charSum H0.vecs F ≤ ((4 ^ d : Nat) : Int) * (charSum H0.vecs R * charSum H0.vecs R) at hpeel
      omega
    -- **Bound `S0² ≤ 16 M` (`t_up = false`, `d = 2`):**
    have hS0_le : S0 * S0 ≤ 16 * M := by
      let uV : Fin 2 → Vec (2 * r) := fun k => if k.val = 0 then u1 else u2
      let maskS : Fin 2 → Fin (r - 1) → Bool := fun k => if k.val = 0 then c1 else c2
      let qS : Fin 2 → Vec (2 * r) → Bool := fun k s => blkQ_lt p q hpq (maskS k) s
      let cA : Bool := xor ca (vdot aa pf.x0)
      let aA : Vec (2 * r) := fun i => vdot aa (pf.A (vbasis i))
      let maskA : Fin (r - 1) → Bool := fun j => xor (Sc j) (vdot aa (pf.N (cgate p q hpq j)))
      have hS0_eq : S0 = charSum H0.vecs (fun s =>
          xor (h1' (vxor (vxor pf.x0 (pf.A s)) (vxorFin 2 (fun k => vscale (qS k s) (uV k)))))
              (xor cA (xor (vdot aA s) (blkQ_lt p q hpq maskA s)))) := by
        dsimp only [S0]
        refine charSum_congr_mem fun s hs => ?_
        have hs_up : s up = false := (mem_coordZeroSub_iff _ s).mp hs up (decide_eq_true rfl)
        have hgp0 : pf.gStar s p = false := by rw [hgStar_p, hs_up]; rfl
        have hΨ_s : pf.Ψ s = vxor (vxor pf.x0 (pf.A s)) (vxorFin 2 (fun k => vscale (qS k s) (uV k))) := by
          rw [hΨ_clean s, hgp0, vscale_false, vxor_zero_left, hclean_shift s]; congr 1
          funext i; simp only [vxor, vxorFin, vscale, uV, qS, maskS]
          rw [xorFin_last 1, xorFin_last 0, xorFin, Bool.false_xor]
          simp
        have ha_s : a' (pf.Ψ s) = xor cA (xor (vdot aA s) (blkQ_lt p q hpq maskA s)) := by
          dsimp only [a', cA, aA, maskA]
          rw [pf.hgs_star s p, hgp0, Bool.and_false, Bool.false_xor]
          have hgs_c : xorFin (r - 1) (fun j => Sc j && gs (cgate p q hpq j) (pf.Ψ s)) = blkQ_lt p q hpq Sc s :=
            xorFin_congr fun j => by rw [pf.hgs_star s (cgate p q hpq j), hgStar_clean j s]
          rw [hgs_c, hΨ_clean s, hgp0, vscale_false, vxor_zero_left, vdot_xor_right, vdot_xor_right]
          have hlin : vdot aa (pf.A s) = vdot (fun i => vdot aa (pf.A (vbasis i))) s := by
            have hs_eq : pf.A s = vxorFin (2 * r) (fun i => pf.A (vscale (s i) (vbasis i))) := by
              rw [← lin_vxorFin pf.A pf.hA_lin hA0, ← vec_eq_vxorFin_vbasis s]
            rw [hs_eq]; simp only [vdot, vxorFin]
            have h1 : xorFin (2 * r) (fun u => aa u && xorFin (2 * r) (fun i => pf.A (vscale (s i) (vbasis i)) u)) =
                xorFin (2 * r) (fun u => xorFin (2 * r) (fun i => s i && (aa u && pf.A (vbasis i) u))) :=
              xorFin_congr fun u => by
                rw [← xorFin_and_left]
                exact xorFin_congr fun i => by
                  rw [lin_vscale pf.A hA0]; simp only [vscale]
                  cases aa u <;> cases s i <;> cases pf.A (vbasis i) u <;> rfl
            rw [h1, xorFin_comm]
            exact xorFin_congr fun i => by rw [xorFin_and_left]; exact Bool.and_comm _ _
          have hvxf : vdot aa (vxorFin (r - 1) (fun j => vscale (s (uL p q hpq j) && s (uR p q hpq j)) (pf.N (cgate p q hpq j)))) =
              blkQ_lt p q hpq (fun j => vdot aa (pf.N (cgate p q hpq j))) s := by
            simp only [vdot, vxorFin, vscale, blkQ_lt]
            have h1 : xorFin (2 * r) (fun u => aa u && xorFin (r - 1) (fun j => (s (uL p q hpq j) && s (uR p q hpq j)) && pf.N (cgate p q hpq j) u)) =
                xorFin (2 * r) (fun u => xorFin (r - 1) (fun j => (s (uL p q hpq j) && s (uR p q hpq j)) && (aa u && pf.N (cgate p q hpq j) u))) :=
              xorFin_congr fun u => by
                rw [← xorFin_and_left]
                exact xorFin_congr fun j => by cases aa u <;> cases (s (uL p q hpq j) && s (uR p q hpq j)) <;> cases pf.N (cgate p q hpq j) u <;> rfl
            rw [h1, xorFin_comm]
            exact xorFin_congr fun j => by rw [xorFin_and_left]; exact Bool.and_comm _ _
          rw [hlin, hvxf]
          have hcomb : xor (blkQ_lt p q hpq (fun j => vdot aa (pf.N (cgate p q hpq j))) s) (blkQ_lt p q hpq Sc s) =
              blkQ_lt p q hpq (fun j => xor (Sc j) (vdot aa (pf.N (cgate p q hpq j)))) s := by
            dsimp only [blkQ_lt]; rw [← xorFin_xor]
            exact xorFin_congr fun j => by
              cases Sc j <;> cases vdot aa (pf.N (cgate p q hpq j)) <;> cases (s (uL p q hpq j) && s (uR p q hpq j)) <;> rfl
          rw [← hcomb]
          generalize ca = v1; generalize vdot aa pf.x0 = v2; generalize vdot (fun i => vdot aa (pf.A (vbasis i))) s = v3
          generalize blkQ_lt p q hpq (fun j => vdot aa (pf.N (cgate p q hpq j))) s = v4; generalize blkQ_lt p q hpq Sc s = v5
          cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> rfl
        rw [ha_s, hΨ_s]
      rw [hS0_eq]
      exact hpeel_bound 2 pf.x0 uV qS maskS (fun _ => false) (fun _ => vzero) cA aA maskA (fun k s => by
        simp [qS, vdot_zero_left])
    -- **Bound `S1² ≤ 64 M` (`t_up = true`, `d = 3`):**
    have hS1_le : S1 * S1 ≤ 64 * M := by
      let xBase := vxor pf.x0 (pf.A (vbasis up))
      let uV : Fin 3 → Vec (2 * r) := fun k => if k.val = 0 then u1 else if k.val = 1 then u2 else pf.N p
      let maskS : Fin 3 → Fin (r - 1) → Bool := fun k =>
        if k.val = 0 then c1 else if k.val = 1 then c2 else (fun j => pf.fbD1 (cgate p q hpq j))
      let cS : Fin 3 → Bool := fun k => if k.val = 2 then c1' else false
      let aS : Fin 3 → Vec (2 * r) := fun k => if k.val = 2 then dp1 else vzero
      let qS : Fin 3 → Vec (2 * r) → Bool := fun k s => xor (cS k) (xor (vdot (aS k) s) (blkQ_lt p q hpq (maskS k) s))
      let cA : Bool := xor ca (xor (vdot aa xBase) (xor (vdot aa (pf.N p) && c1') (Sp && c1')))
      let aA : Vec (2 * r) := fun i =>
        xor (vdot aa (pf.A (vbasis i))) (xor (vdot aa (pf.N p) && dp1 i) (Sp && dp1 i))
      let maskA : Fin (r - 1) → Bool := fun j =>
        xor (xor (Sc j) (vdot aa (pf.N (cgate p q hpq j))))
            (xor (vdot aa (pf.N p) && pf.fbD1 (cgate p q hpq j)) (Sp && pf.fbD1 (cgate p q hpq j)))
      have hS1_eq : S1 = charSum H0.vecs (fun s =>
          xor (h1' (vxor (vxor xBase (pf.A s)) (vxorFin 3 (fun k => vscale (qS k s) (uV k)))))
              (xor cA (xor (vdot aA s) (blkQ_lt p q hpq maskA s)))) := by
        dsimp only [S1]
        refine charSum_congr_mem fun s hs => ?_
        have hs_up : s up = false := (mem_coordZeroSub_iff _ s).mp hs up (decide_eq_true rfl)
        have hcg_eq : ∀ j : Fin (r - 1),
            (vxor (vbasis up) s (uL p q hpq j) && vxor (vbasis up) s (uR p q hpq j)) =
            (s (uL p q hpq j) && s (uR p q hpq j)) := fun j => by
          simp [vxor, vbasis, (huL_up j).symm, (huR_up j).symm]
        have hD1_eq : D1 (vxor (vbasis up) s) = D1 s := by
          dsimp only [D1, blkQ_lt]; congr 2
          · rw [vdot_xor_right, vdot_vbasis_right, hdp1_hi up (Nat.le_refl _), Bool.false_xor]
          · exact xorFin_congr fun j => by rw [hcg_eq j]
        have hgp1 : pf.gStar (vxor (vbasis up) s) p = D1 s := by
          rw [hgStar_p, hD1_eq]; simp [vxor, vbasis, hs_up]
        have hΨ_s : pf.Ψ (vxor (vbasis up) s) = vxor (vxor xBase (pf.A s)) (vxorFin 3 (fun k => vscale (qS k s) (uV k))) := by
          rw [hΨ_clean (vxor (vbasis up) s), hgp1, pf.hA_lin, ← vxor_assoc pf.x0]
          have hxf_eq : vxorFin (r - 1) (fun j => vscale (vxor (vbasis up) s (uL p q hpq j) && vxor (vbasis up) s (uR p q hpq j)) (pf.N (cgate p q hpq j))) =
              vxor (vscale (blkQ_lt p q hpq c1 s) u1) (vscale (blkQ_lt p q hpq c2 s) u2) := by
            rw [← hclean_shift s]; funext i; simp only [vxorFin]
            exact xorFin_congr fun j => by rw [hcg_eq j]
          rw [hxf_eq]; congr 1
          funext i; simp only [vxor, vxorFin, vscale, uV, qS, maskS, cS, aS, D1]
          rw [xorFin_last 2, xorFin_last 1, xorFin_last 0, xorFin, Bool.false_xor]
          simp only [Fin.castSucc_mk, ↓reduceIte, Nat.one_ne_zero]
          have hne20 : ¬((2 : Nat) = 0) := by omega
          have hne21 : ¬((2 : Nat) = 1) := by omega
          have hne02 : ¬((0 : Nat) = 2) := by omega
          have hne12 : ¬((1 : Nat) = 2) := by omega
          simp only [hne20, hne21, hne02, hne12, ↓reduceIte, vdot_zero_left, Bool.false_xor]
          cases (blkQ_lt p q hpq c1 s && u1 i) <;> cases (blkQ_lt p q hpq c2 s && u2 i) <;>
            cases ((c1' ^^ (vdot dp1 s ^^ blkQ_lt p q hpq (fun j => pf.fbD1 (cgate p q hpq j)) s)) && pf.N p i) <;> rfl
        have ha_s : a' (pf.Ψ (vxor (vbasis up) s)) = xor cA (xor (vdot aA s) (blkQ_lt p q hpq maskA s)) := by
          dsimp only [a', cA, aA, maskA]
          rw [pf.hgs_star _ p, hgp1]
          have hgs_c : xorFin (r - 1) (fun j => Sc j && gs (cgate p q hpq j) (pf.Ψ (vxor (vbasis up) s))) = blkQ_lt p q hpq Sc s :=
            xorFin_congr fun j => by rw [pf.hgs_star _ (cgate p q hpq j), hgStar_clean j, hcg_eq j]
          rw [hgs_c, hΨ_clean (vxor (vbasis up) s), hgp1, pf.hA_lin, ← vxor_assoc pf.x0]
          have hxf_eq : vxorFin (r - 1) (fun j => vscale (vxor (vbasis up) s (uL p q hpq j) && vxor (vbasis up) s (uR p q hpq j)) (pf.N (cgate p q hpq j))) =
              vxorFin (r - 1) (fun j => vscale (s (uL p q hpq j) && s (uR p q hpq j)) (pf.N (cgate p q hpq j))) :=
            funext fun i => by simp only [vxorFin]; exact xorFin_congr fun j => by rw [hcg_eq j]
          rw [hxf_eq, vdot_xor_right, vdot_xor_right, vdot_xor_right, vdot_xor_right]
          have hdot_vs : vdot aa (vscale (D1 s) (pf.N p)) = (vdot aa (pf.N p) && D1 s) := by
            cases D1 s <;> simp [vscale_false, vscale_true, vdot_zero_right]
          have hlin : vdot aa (pf.A s) = vdot (fun i => vdot aa (pf.A (vbasis i))) s := by
            have hs_eq : pf.A s = vxorFin (2 * r) (fun i => pf.A (vscale (s i) (vbasis i))) := by
              rw [← lin_vxorFin pf.A pf.hA_lin hA0, ← vec_eq_vxorFin_vbasis s]
            rw [hs_eq]; simp only [vdot, vxorFin]
            have h1 : xorFin (2 * r) (fun u => aa u && xorFin (2 * r) (fun i => pf.A (vscale (s i) (vbasis i)) u)) =
                xorFin (2 * r) (fun u => xorFin (2 * r) (fun i => s i && (aa u && pf.A (vbasis i) u))) :=
              xorFin_congr fun u => by
                rw [← xorFin_and_left]
                exact xorFin_congr fun i => by
                  rw [lin_vscale pf.A hA0]; simp only [vscale]
                  cases aa u <;> cases s i <;> cases pf.A (vbasis i) u <;> rfl
            rw [h1, xorFin_comm]
            exact xorFin_congr fun i => by rw [xorFin_and_left]; exact Bool.and_comm _ _
          have hvxf : vdot aa (vxorFin (r - 1) (fun j => vscale (s (uL p q hpq j) && s (uR p q hpq j)) (pf.N (cgate p q hpq j)))) =
              blkQ_lt p q hpq (fun j => vdot aa (pf.N (cgate p q hpq j))) s := by
            simp only [vdot, vxorFin, vscale, blkQ_lt]
            have h1 : xorFin (2 * r) (fun u => aa u && xorFin (r - 1) (fun j => (s (uL p q hpq j) && s (uR p q hpq j)) && pf.N (cgate p q hpq j) u)) =
                xorFin (2 * r) (fun u => xorFin (r - 1) (fun j => (s (uL p q hpq j) && s (uR p q hpq j)) && (aa u && pf.N (cgate p q hpq j) u))) :=
              xorFin_congr fun u => by
                rw [← xorFin_and_left]
                exact xorFin_congr fun j => by cases aa u <;> cases (s (uL p q hpq j) && s (uR p q hpq j)) <;> cases pf.N (cgate p q hpq j) u <;> rfl
            rw [h1, xorFin_comm]
            exact xorFin_congr fun j => by rw [xorFin_and_left]; exact Bool.and_comm _ _
          have hlinA : vdot (fun i => xor (vdot aa (pf.A (vbasis i))) (xor (vdot aa (pf.N p) && dp1 i) (Sp && dp1 i))) s =
              xor (vdot (fun i => vdot aa (pf.A (vbasis i))) s)
                  (xor (vdot aa (pf.N p) && vdot dp1 s) (Sp && vdot dp1 s)) := by
            have hsc : ∀ b : Bool, vdot (fun i => b && dp1 i) s = (b && vdot dp1 s) := fun b => by
              cases b <;> simp [vdot, xorFin_zero]
            rw [← hsc (vdot aa (pf.N p)), ← hsc Sp, ← vdot_xor_left, ← vdot_xor_left]; rfl
          have hblkA : blkQ_lt p q hpq (fun j => xor (xor (Sc j) (vdot aa (pf.N (cgate p q hpq j))))
                (xor (vdot aa (pf.N p) && pf.fbD1 (cgate p q hpq j)) (Sp && pf.fbD1 (cgate p q hpq j)))) s =
              xor (xor (blkQ_lt p q hpq Sc s) (blkQ_lt p q hpq (fun j => vdot aa (pf.N (cgate p q hpq j))) s))
                  (xor (vdot aa (pf.N p) && blkQ_lt p q hpq (fun j => pf.fbD1 (cgate p q hpq j)) s)
                       (Sp && blkQ_lt p q hpq (fun j => pf.fbD1 (cgate p q hpq j)) s)) := by
            dsimp only [blkQ_lt]
            rw [← xorFin_and_left, ← xorFin_and_left, ← xorFin_xor, ← xorFin_xor, ← xorFin_xor]
            exact xorFin_congr fun j => by
              cases Sc j <;> cases vdot aa (pf.N (cgate p q hpq j)) <;> cases vdot aa (pf.N p) <;>
                cases Sp <;> cases pf.fbD1 (cgate p q hpq j) <;> cases (s (uL p q hpq j) && s (uR p q hpq j)) <;> rfl
          rw [hdot_vs, hlin, hvxf, hlinA, hblkA]
          have hD1_exp : ∀ b : Bool, (b && D1 s) =
              xor (b && c1') (xor (b && vdot dp1 s) (b && blkQ_lt p q hpq (fun j => pf.fbD1 (cgate p q hpq j)) s)) := fun b => by
            dsimp only [D1]; cases b <;> cases c1' <;> cases vdot dp1 s <;> cases blkQ_lt p q hpq (fun j => pf.fbD1 (cgate p q hpq j)) s <;> rfl
          rw [hD1_exp (vdot aa (pf.N p)), hD1_exp Sp]
          generalize ca = v0; generalize xor (vdot aa pf.x0) (vdot aa (pf.A (vbasis up))) = v1; generalize vdot (fun i => vdot aa (pf.A (vbasis i))) s = v2
          generalize (vdot aa (pf.N p) && c1') = a1; generalize (Sp && c1') = a2
          generalize (vdot aa (pf.N p) && vdot dp1 s) = b1; generalize (Sp && vdot dp1 s) = b2
          generalize (vdot aa (pf.N p) && blkQ_lt p q hpq (fun j => pf.fbD1 (cgate p q hpq j)) s) = d1
          generalize (Sp && blkQ_lt p q hpq (fun j => pf.fbD1 (cgate p q hpq j)) s) = d2
          generalize blkQ_lt p q hpq Sc s = e1; generalize blkQ_lt p q hpq (fun j => vdot aa (pf.N (cgate p q hpq j))) s = e2
          have hgrp : ∀ x1 x2 y1 y2 z1 z2 : Bool,
              xor (xor x1 (xor y1 z1)) (xor x2 (xor y2 z2)) = xor (xor x1 x2) (xor (xor y1 y2) (xor z1 z2)) := by
            intro x1 x2 y1 y2 z1 z2; cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl
          have hstep : xor (xor (xor a1 (xor b1 d1)) e2) (xor (xor a2 (xor b2 d2)) e1) =
              xor (xor a1 a2) (xor (xor b1 b2) (xor (xor e1 e2) (xor d1 d2))) := by
            have ha := hgrp a1 a2 b1 b2 d1 d2
            generalize xor a1 (xor b1 d1) = u1' at ha ⊢; generalize xor a2 (xor b2 d2) = u2' at ha ⊢
            have hsw : xor (xor u1' e2) (xor u2' e1) = xor (xor u1' u2') (xor e1 e2) := by
              cases u1' <;> cases u2' <;> cases e1 <;> cases e2 <;> rfl
            rw [hsw, ha]
            generalize xor a1 a2 = wa; generalize xor b1 b2 = wb; generalize xor d1 d2 = wd; generalize xor e1 e2 = we
            cases wa <;> cases wb <;> cases wd <;> cases we <;> rfl
          change xor v0 (xor (xor (xor v1 v2) (xor (xor a1 (xor b1 d1)) e2)) (xor (xor a2 (xor b2 d2)) e1)) =
              xor (xor v0 (xor v1 (xor a1 a2))) (xor (xor v2 (xor b1 b2)) (xor (xor e1 e2) (xor d1 d2)))
          have hre : xor v0 (xor (xor (xor v1 v2) (xor (xor a1 (xor b1 d1)) e2)) (xor (xor a2 (xor b2 d2)) e1)) =
              xor v0 (xor (xor v1 v2) (xor (xor (xor a1 (xor b1 d1)) e2) (xor (xor a2 (xor b2 d2)) e1))) := by
            generalize xor (xor a1 (xor b1 d1)) e2 = p1; generalize xor (xor a2 (xor b2 d2)) e1 = p2
            cases v0 <;> cases v1 <;> cases v2 <;> cases p1 <;> cases p2 <;> rfl
          rw [hre, hstep]
          generalize xor a1 a2 = wa; generalize xor b1 b2 = wb; generalize xor (xor e1 e2) (xor d1 d2) = wc
          cases v0 <;> cases v1 <;> cases v2 <;> cases wa <;> cases wb <;> cases wc <;> rfl
        rw [ha_s, hΨ_s]
      rw [hS1_eq]
      exact hpeel_bound 3 xBase uV qS maskS cS aS cA aA maskA (fun _ _ => rfl)
    -- Combine via `int_sq_add_16_64` and contradict `9 ≤ r`!
    have hcomb := int_sq_add_16_64 hS0_le hS1_le
    have h144 : ((2 ^ (2 * (2 * r) - 2) : Nat) : Int) ≤ ((144 * (2 ^ (2 * r - 1) * Kcap) : Nat) : Int) := by
      dsimp only [M] at hcomb
      have hcast : ((144 * (2 ^ (2 * r - 1) * Kcap) : Nat) : Int) = 144 * (((2 ^ (2 * r - 1) : Nat) : Int) * ((Kcap : Nat) : Int)) := by
        rw [Int.natCast_mul, Int.natCast_mul]; rfl
      omega
    have hlt_nat : 144 * (2 ^ (2 * r - 1) * Kcap) < 2 ^ (2 * (2 * r) - 2) := by
      by_cases hr9 : r = 9
      · subst hr9; dsimp only [Kcap]; simp only [↓reduceIte]; decide
      · have hr10 : 10 ≤ r := by omega
        dsimp only [Kcap]; simp only [hr9, ↓reduceIte]
        have h1 : 144 * (2 ^ (2 * r - 1) * 2 ^ (r + 1)) < 256 * (2 ^ (2 * r - 1) * 2 ^ (r + 1)) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
        have h2 : 256 * (2 ^ (2 * r - 1) * 2 ^ (r + 1)) = 2 ^ (3 * r + 8) := by
          have h256 : (256 : Nat) = 2 ^ 8 := rfl
          rw [h256, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        have h3 : 2 ^ (3 * r + 8) ≤ 2 ^ (2 * (2 * r) - 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    have hlt_int := Int.ofNat_lt.mpr hlt_nat
    omega
  -- Dispatch on `Sa_r q` using `hγq : γ q = true`!
  obtain ⟨a_raw, ha_raw, hcorr_lb⟩ := one_gate_tail_corr (by omega) hLu hRv hh1_1
  obtain ⟨ca_r, aa_r, Sa_r, ha_r_eq⟩ := aff_addWires_decomp ha_raw
  cases hSaq : Sa_r q
  · refine hfinal_contra h1 hq1 hnd1 hnd01 ca_r aa_r (Sa_r p) (fun j => Sa_r (cgate p q hpq j)) ?_
    have ha_eq : a_raw = fun x => xor ca_r (xor (vdot aa_r x)
        (xor (Sa_r p && gs p x) (xorFin (r - 1) (fun j => Sa_r (cgate p q hpq j) && gs (cgate p q hpq j) x)))) := by
      rw [ha_r_eq]; funext x; congr 2
      rw [xorFin_split_pq (by omega) hpq (fun i => Sa_r i && gs i x), hSaq, Bool.false_and, Bool.false_xor]
    rw [← ha_eq]; exact hcorr_lb
  · have hnd001 : Nondegenerate (plus h0 (plus h0 h1)) := by
      have heq : plus h0 (plus h0 h1) = h1 := funext fun x => by simp only [plus]; cases h0 x <;> cases h1 x <;> rfl
      rw [heq]; exact hnd1
    refine hfinal_contra (plus h0 h1) (quad_plus hq0 hq1) hnd01 hnd001
      (xor c0 ca_r) (vxor a0 aa_r) (xor (γ p) (Sa_r p)) (fun j => xor (γ (cgate p q hpq j)) (Sa_r (cgate p q hpq j))) ?_
    have ha_eq : plus h0 a_raw = fun x => xor (xor c0 ca_r) (xor (vdot (vxor a0 aa_r) x)
        (xor (xor (γ p) (Sa_r p) && gs p x)
          (xorFin (r - 1) (fun j => xor (γ (cgate p q hpq j)) (Sa_r (cgate p q hpq j)) && gs (cgate p q hpq j) x)))) := by
      funext x; simp only [plus]; rw [hh0_eq, ha_r_eq, vdot_xor_left]; dsimp only
      have hcomb : xor (xorFin (r + 1) (fun i => γ i && gs i x)) (xorFin (r + 1) (fun i => Sa_r i && gs i x)) =
          xor (xor (γ p) (Sa_r p) && gs p x)
            (xorFin (r - 1) (fun j => xor (γ (cgate p q hpq j)) (Sa_r (cgate p q hpq j)) && gs (cgate p q hpq j) x)) := by
        rw [← xorFin_xor]
        have h1 : xorFin (r + 1) (fun i => xor (γ i && gs i x) (Sa_r i && gs i x)) =
            xorFin (r + 1) (fun i => xor (γ i) (Sa_r i) && gs i x) :=
          xorFin_congr fun i => by cases γ i <;> cases Sa_r i <;> cases gs i x <;> rfl
        rw [h1, xorFin_split_pq (by omega) hpq (fun i => xor (γ i) (Sa_r i) && gs i x), hγq, hSaq]
        simp
      rw [← hcomb]
      generalize c0 = v1; generalize ca_r = v2; generalize vdot a0 x = v3; generalize vdot aa_r x = v4
      generalize xorFin (r + 1) (fun i => γ i && gs i x) = v5; generalize xorFin (r + 1) (fun i => Sa_r i && gs i x) = v6
      cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> cases v6 <;> rfl
    have hcorr_eq : correlation (allVec (2 * r)) (plus h0 h1) (plus h0 a_raw) =
        correlation (allVec (2 * r)) h1 a_raw :=
      charSum_congr _ fun x => by simp only [plus]; cases h0 x <;> cases h1 x <;> cases a_raw x <;> rfl
    rw [← ha_eq, hcorr_eq]; exact hcorr_lb

/-! ### 6.5. Subcase 2B (`∃ i0, d i0 = false`) & Main Theorem `nonsingular_pair_lower_r_plus_3` -/

private theorem vdot_vscale_right {m : Nat} (a : Vec m) (b : Bool) (x : Vec m) :
    vdot a (vscale b x) = (b && vdot a x) := by
  cases b <;> simp [vscale_false, vscale_true, vdot_zero_right]

private theorem vdot_vscale_left {m : Nat} (b : Bool) (a x : Vec m) :
    vdot (vscale b a) x = (b && vdot a x) := by
  cases b <;> simp [vscale_false, vscale_true, vdot_zero_left]

private theorem xorFin_split_elem {n : Nat} (idx : Fin n) (f : Fin n → Bool) :
    xorFin n f = xor (f idx) (xorFin n (fun j => if j = idx then false else f j)) := by
  have h1 : xorFin n (fun j => if j = idx then f idx else false) = f idx := by
    rw [xorFin_single idx _ (fun j h => by simp [h])]; simp
  rw [← h1, ← xorFin_xor]
  exact xorFin_congr fun j => by by_cases h : j = idx <;> simp [h]

/-- Splitting a `charSum` over `coordZeroSub fix` on a single free coordinate `idx` (`fix idx = false`). -/
private theorem charSum_split_coord_sub {n : Nat} (fix : Fin n → Bool) (idx : Fin n)
    (hfree : fix idx = false) (F : Vec n → Bool) :
    let fix' : Fin n → Bool := fun i => fix i || decide (i = idx)
    charSum (coordZeroSub fix).vecs F =
      charSum (coordZeroSub fix').vecs F +
      charSum (coordZeroSub fix').vecs (fun s => F (vxor (vbasis idx) s)) := by
  let fix' : Fin n → Bool := fun i => fix i || decide (i = idx)
  let H := coordZeroSub fix
  let H' := coordZeroSub fix'
  have hpart : ∀ (l : List (Vec n)),
      charSum l F = charSum (l.filter (fun v => !v idx)) F + charSum (l.filter (fun v => v idx)) F := by
    intro l; induction l with
    | nil => simp [charSum]
    | cons x xs ih =>
      dsimp only [charSum] at ih ⊢
      cases hx : x idx <;> simp [hx, ih] <;> omega
  rw [hpart H.vecs]
  have hcnt : countFalse n fix = countFalse n fix' + 1 := by
    rw [countFalse_eq_sumFin, countFalse_eq_sumFin]
    cases n with
    | zero => exact idx.elim0
    | succ m =>
      rw [sumFin_split_idx idx, sumFin_split_idx idx]
      have h1 : (if fix idx then 0 else 1) = 1 := by rw [hfree]; rfl
      have h2 : (if fix' idx then 0 else 1) = 0 := by simp [fix']
      have hrest : sumFin m (fun j => if fix (removeIdx idx j) then 0 else 1) =
          sumFin m (fun j => if fix' (removeIdx idx j) then 0 else 1) :=
        sumFin_congr fun j => by
          have hne : removeIdx idx j ≠ idx := by
            intro e; have hv := congrArg Fin.val e; dsimp only [removeIdx] at hv
            by_cases hj : j.val < idx.val <;> simp [hj] at hv <;> omega
          simp [fix', hne]
      rw [h1, h2, hrest]; omega
  have hlen_H : H.vecs.length = 2 * H'.vecs.length := by
    dsimp only [H, H']
    rw [coordZeroSub_length, coordZeroSub_length, hcnt, Nat.pow_succ, Nat.mul_comm]
  have hmem0_iff : ∀ v : Vec n, v ∈ H.vecs.filter (fun v => !v idx) ↔ v ∈ H'.vecs := by
    intro v; constructor
    · intro hv
      have hvf := List.mem_filter.mp hv
      have hvH := (mem_coordZeroSub_iff fix v).mp hvf.1
      have hvidx : v idx = false := by simpa using hvf.2
      refine (mem_coordZeroSub_iff fix' v).mpr fun i hi => ?_
      dsimp only [fix'] at hi
      by_cases hie : i = idx
      · subst hie; exact hvidx
      · simp only [hie, decide_false, Bool.or_false] at hi
        exact hvH i hi
    · intro hv
      have hvH' := (mem_coordZeroSub_iff fix' v).mp hv
      refine List.mem_filter.mpr ⟨(mem_coordZeroSub_iff fix v).mpr fun i hi =>
        hvH' i (by simp [fix', hi]), ?_⟩
      have := hvH' idx (by simp [fix'])
      simp [this]
  have hlen0 : (H.vecs.filter (fun v => !v idx)).length = H'.vecs.length := by
    have h1 := nodup_length_le (nodup_filter _ H.nodup) (l2 := H'.vecs) (fun v hv => (hmem0_iff v).mp hv)
    have h2 := nodup_length_le H'.nodup (l2 := H.vecs.filter (fun v => !v idx)) (fun v hv => (hmem0_iff v).mpr hv)
    omega
  have h0 : charSum (H.vecs.filter (fun v => !v idx)) F = charSum H'.vecs F := by
    have hbij := charSum_bij (l2 := H.vecs.filter (fun v => !v idx)) (g := id)
      H'.nodup (nodup_filter _ H.nodup)
      (fun a _ b _ e => e)
      (fun s hs => (hmem0_iff s).mpr hs)
      hlen0.symm F
    exact hbij.symm
  have hlen1 : (H.vecs.filter (fun v => v idx)).length = H'.vecs.length := by
    have hsum : (H.vecs.filter (fun v => !v idx)).length + (H.vecs.filter (fun v => v idx)).length = H.vecs.length := by
      have aux : ∀ l : List (Vec n), (l.filter (fun v => !v idx)).length + (l.filter (fun v => v idx)).length = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih => cases hx : x idx <;> simp [hx] <;> omega
      exact aux H.vecs
    omega
  have h1 : charSum (H.vecs.filter (fun v => v idx)) F =
      charSum H'.vecs (fun s => F (vxor (vbasis idx) s)) := by
    have hbij := charSum_bij (l2 := H.vecs.filter (fun v => v idx)) (g := fun s => vxor (vbasis idx) s)
      H'.nodup (nodup_filter _ H.nodup)
      (fun a _ b _ e => by
        have := congrArg (vxor (vbasis idx)) e
        rwa [← vxor_assoc, ← vxor_assoc, vxor_self, vxor_zero_left, vxor_zero_left] at this)
      (fun s hs => by
        have hsH' := (mem_coordZeroSub_iff fix' s).mp hs
        have hs0 : s idx = false := hsH' idx (by simp [fix'])
        refine List.mem_filter.mpr ⟨(mem_coordZeroSub_iff fix _).mpr fun i hi => ?_, by simp [vxor, vbasis, hs0]⟩
        have hne : idx ≠ i := fun e => by rw [← e, hfree] at hi; cases hi
        have hsi : s i = false := hsH' i (by simp [fix', hi])
        simp [vxor, vbasis, hne, hsi])
      hlen1.symm F
    exact hbij.symm
  rw [h0, h1]

/-- Pure 6-variable `F_2` algebraic contradiction for Subcase 2B when `N(cgate i0) = 0` and `fbD1(cgate i0) = true`. -/
private theorem sub2B_det_contra (c1' lL lR fb α β K pL pR : Bool)
    (h10 : (c1' && K) = xor (xor ((xor c1' lL) && K) pL) ((xor c1' lL) && fb && α))
    (h01 : (c1' && K) = xor (xor ((xor c1' lR) && K) pR) ((xor c1' lR) && fb && β))
    (h11 : (c1' && K) = xor (xor (xor ((xor c1' (xor lL (xor lR true))) && K) pL) pR)
                             ((xor c1' (xor lL (xor lR true))) && fb && xor α β))
    (hdet : xor (pL && β) (pR && α) = true) : False := by
  have hpL : pL = xor (lL && K) ((xor c1' lL) && fb && α) := by
    generalize ((xor c1' lL) && fb && α) = t at h10 ⊢
    cases c1' <;> cases lL <;> cases K <;> cases pL <;> cases t <;> simp at h10 ⊢
  have hpR : pR = xor (lR && K) ((xor c1' lR) && fb && β) := by
    generalize ((xor c1' lR) && fb && β) = t at h01 ⊢
    cases c1' <;> cases lR <;> cases K <;> cases pR <;> cases t <;> simp at h01 ⊢
  rw [hpL, hpR] at h11 hdet
  have hK : K = (fb && xor (xor ((xor c1' lL) && α) ((xor c1' lR) && β))
                           ((xor c1' (xor lL (xor lR true))) && xor α β)) := by
    have haux : ∀ (a b c d x y z : Bool),
        (a && d) = xor (xor (xor ((xor a (xor b (xor c true))) && d) (xor (b && d) x)) (xor (c && d) y)) z →
        d = xor (xor x y) z := by
      intro a b c d x y z h
      have h1 : xor (xor (xor ((xor a (xor b (xor c true))) && d) (xor (b && d) x)) (xor (c && d) y)) z =
          xor (xor ((xor a true) && d) (xor x y)) z := by
        cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;> cases z <;> rfl
      rw [h1] at h
      generalize xor x y = w at h ⊢
      cases a <;> cases d <;> cases w <;> cases z <;> simp at h ⊢
    have hK' := haux c1' lL lR K ((xor c1' lL) && fb && α) ((xor c1' lR) && fb && β)
      ((xor c1' (xor lL (xor lR true))) && fb && xor α β) h11
    rw [hK']
    cases c1' <;> cases lL <;> cases lR <;> cases fb <;> cases α <;> cases β <;> rfl
  rw [hK] at hdet
  cases c1' <;> cases lL <;> cases lR <;> cases fb <;> cases α <;> cases β <;> simp at hdet

/-- **Sub-lemma 6.5a (`surplus1_case_lt_2B_rank1`):**
    In Subcase 2B (`∃ i0, d i0 = false`), gate `cgate i0` precedes `p`, every `j ≠ i0` has
    `d j = true`, `pf.N (cgate i0) ≠ vzero`, and ALL other clean feedback vectors `pf.N (cgate j)`
    (`j ≠ i0`) lie in a **1-dimensional** subspace `span{u1}`! -/
private theorem surplus1_case_lt_2B_rank1 {r : Nat} (hr : 5 ≤ r)
    (gs : Fin (r + 1) → Signal (Vec (2 * r)))
    (cL cR : Fin (r + 1) → Bool) (aL aR : Fin (r + 1) → Vec (2 * r))
    (α β : Fin (r + 1) → Fin (r + 1) → Bool)
    (htri : ∀ i j : Fin (r + 1), i.val ≤ j.val → α i j = false ∧ β i j = false)
    (hgi : ∀ i : Fin (r + 1),
      gs i = mul
        (fun x => xor (cL i) (xor (vdot (aL i) x) (xorFin (r + 1) (fun j => α i j && gs j x))))
        (fun x => xor (cR i) (xor (vdot (aR i) x) (xorFin (r + 1) (fun j => β i j && gs j x)))))
    {h0 h1 : Vec (2 * r) → Bool}
    (hq0 : IsQuadratic h0) (hq1 : IsQuadratic h1)
    (hnd0 : Nondegenerate h0) (hnd1 : Nondegenerate h1) (hnd01 : Nondegenerate (plus h0 h1))
    {c0 : Bool} {a0 : Vec (2 * r)} {γ : Fin (r + 1) → Bool}
    (hh0_eq : h0 = fun x => xor c0 (xor (vdot a0 x) (xorFin (r + 1) (fun i => γ i && gs i x))))
    {Lu Rv : Signal (Vec (2 * r))}
    (hLu : Aff (addWires (vecInputs (2 * r)) gs) Lu)
    (hRv : Aff (addWires (vecInputs (2 * r)) gs) Rv)
    (hh1_1 : Aff (addWire (addWires (vecInputs (2 * r)) gs) (mul Lu Rv)) h1)
    (pf : SurplusOnePortForm r gs α β)
    (hpq : pf.d1.val / 2 < pf.d2.val / 2)
    (i0 : Fin (r - 1))
    (hd0 : polar h0 (pf.A (vbasis (uL ⟨pf.d1.val / 2, by omega⟩ ⟨pf.d2.val / 2, by omega⟩ hpq i0)))
                    (pf.A (vbasis (uR ⟨pf.d1.val / 2, by omega⟩ ⟨pf.d2.val / 2, by omega⟩ hpq i0))) = false) :
    let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
    let q : Fin (r + 1) := ⟨pf.d2.val / 2, by omega⟩
    (cgate p q hpq i0).val < p.val ∧
    (∀ j : Fin (r - 1), j ≠ i0 →
      polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uR p q hpq j))) = true) ∧
    ∃ (u1 : Vec (2 * r)) (c1 : Fin (r - 1) → Bool),
      c1 i0 = false ∧
      ∀ j : Fin (r - 1), j ≠ i0 → pf.N (cgate p q hpq j) = vscale (c1 j) u1 := by
  let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
  let q : Fin (r + 1) := ⟨pf.d2.val / 2, by omega⟩
  have hpq : p.val < q.val := hpq
  let up := upIdx p q hpq
  let uq := uqIdx p q hpq
  have hup_lt_uq : up.val < uq.val := up_lt_uq hpq
  have hup_ne_uq : up ≠ uq := fun e => by rw [e] at hup_lt_uq; omega
  have huL_up : ∀ j, uL p q hpq j ≠ up := uL_ne_up hpq
  have huR_up : ∀ j, uR p q hpq j ≠ up := uR_ne_up hpq
  have huL_uq : ∀ j, uL p q hpq j ≠ uq := uL_ne_uq hpq
  have huR_uq : ∀ j, uR p q hpq j ≠ uq := uR_ne_uq hpq
  let dp1 : Vec (2 * r) := fun u => if u = up then false else pf.dep1 u
  let dp2 : Vec (2 * r) := fun u => if u = uq then false else pf.dep2 u
  let c1' : Bool := xor pf.const1 (pf.dep1 up)
  let D1 : Vec (2 * r) → Bool := fun t =>
    xor c1' (xor (vdot dp1 t) (xorFin (r - 1) (fun j => pf.fbD1 (cgate p q hpq j) && (t (uL p q hpq j) && t (uR p q hpq j)))))
  change polar h0 (pf.A (vbasis (uL p q hpq i0))) (pf.A (vbasis (uR p q hpq i0))) = false at hd0
  obtain ⟨_, _, _, hB_clean, hgStar_clean, hgStar_p, hgStar_q, hdp1_hi, _⟩ := surplus1_case_lt_basis (by omega) pf hpq
  change ∀ j : Fin (r - 1), (pf.basisRow (uL p q hpq j)).val = 2 * (cgate p q hpq j).val ∧
    (pf.basisRow (uR p q hpq j)).val = 2 * (cgate p q hpq j).val + 1 at hB_clean
  change ∀ j : Fin (r - 1), ∀ t, pf.gStar t (cgate p q hpq j) = (t (uL p q hpq j) && t (uR p q hpq j)) at hgStar_clean
  change ∀ t, pf.gStar t p = (t up && D1 t) at hgStar_p
  change ∀ u : Fin (2 * r), up.val ≤ u.val → dp1 u = false at hdp1_hi
  obtain ⟨hdeg2_E0, hdeg3_E0⟩ := surplus1_case_lt_E0 (by omega) hq0 hh0_eq pf hpq
  have hdeg4_E0 := surplus1_case_lt_deg4 (by omega) hq0 hh0_eq pf hpq
  change ∀ (j k : Fin (r - 1)), j ≠ k →
    polar h0 (pf.N (cgate p q hpq j)) (pf.N (cgate p q hpq k)) = false at hdeg4_E0
  obtain ⟨hNq_zero, _, hpol_uq_all, hpol_Nc_uq, _, hpol_Np_lo, hd_gt_p, hd_unique⟩ :=
    surplus1_case_lt_structure hr gs cL cR aL aR α β htri hgi hq0 hq1 hnd0 hnd1 hnd01 hh0_eq hLu hRv hh1_1 pf hpq
  change pf.N q = vzero at hNq_zero
  change ∀ u : Fin (2 * r), u ≠ uq → polar h0 (pf.A (vbasis u)) (pf.A (vbasis uq)) = dp2 u at hpol_uq_all
  change ∀ j : Fin (r - 1), polar h0 (pf.N (cgate p q hpq j)) (pf.A (vbasis uq)) = pf.fbD2 (cgate p q hpq j) at hpol_Nc_uq
  change ∀ j : Fin (r - 1), (cgate p q hpq j).val < p.val →
    polar h0 (pf.N p) (pf.A (vbasis (uL p q hpq j))) = (pf.fb p uq && dp2 (uL p q hpq j)) ∧
    polar h0 (pf.N p) (pf.A (vbasis (uR p q hpq j))) = (pf.fb p uq && dp2 (uR p q hpq j)) at hpol_Np_lo
  change ∀ j : Fin (r - 1), p.val < (cgate p q hpq j).val →
    polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uR p q hpq j))) = true at hd_gt_p
  change ∀ j1 j2 : Fin (r - 1), j1 ≠ j2 →
    polar h0 (pf.A (vbasis (uL p q hpq j1))) (pf.A (vbasis (uR p q hpq j1))) = false →
    polar h0 (pf.A (vbasis (uL p q hpq j2))) (pf.A (vbasis (uR p q hpq j2))) = false → False at hd_unique
  have hA0 : pf.A vzero = vzero := by
    have h := pf.hA_lin vzero vzero; rw [vxor_self] at h
    funext i; have hi := congrFun h i; simp only [vxor] at hi
    cases hm : pf.A vzero i
    · rfl
    · simp [hm] at hi
  have hM0 : pf.M vzero = vzero := by
    have h := pf.hM_lin vzero vzero; rw [vxor_self] at h
    funext i; have hi := congrFun h i; simp only [vxor] at hi
    cases hm : pf.M vzero i
    · rfl
    · simp [hm] at hi
  have hvscale_zero : ∀ b : Bool, vscale b (vzero : Vec (2 * r)) = vzero := fun b => funext fun _ => by simp [vscale, vzero]
  have hpol_A_zero : ∀ u : Vec (2 * r), (∀ m : Fin (2 * r), polar h0 u (pf.A (vbasis m)) = false) → u = vzero := by
    intro u hu
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨w, hw⟩ := hnd0 u hne
    have hMw : w = pf.A (pf.M w) := (pf.hAM w).symm
    rw [hMw, vec_eq_vxorFin_vbasis (pf.M w), lin_vxorFin pf.A pf.hA_lin hA0, polar_vxorFin_left hq0] at hw
    have h0' : xorFin (2 * r) (fun m => polar h0 (pf.A (vscale (pf.M w m) (vbasis m))) u) = false := by
      rw [xorFin_congr (g := fun _ => false) fun m => by
        rw [lin_vscale pf.A hA0, polar_vscale_left, polar_symm, hu m, Bool.and_false]]
      exact xorFin_zero (2 * r)
    rw [h0'] at hw; cases hw
  have hi0_lt_p : (cgate p q hpq i0).val < p.val := by
    have hne : (cgate p q hpq i0).val ≠ p.val := fun e => cgate_ne_p hpq i0 (Fin.ext e)
    by_cases hlt : (cgate p q hpq i0).val < p.val
    · exact hlt
    · exfalso; have hgt := hd_gt_p i0 (by omega); rw [hd0] at hgt; cases hgt
  have hd_other : ∀ j : Fin (r - 1), j ≠ i0 →
      polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uR p q hpq j))) = true := by
    intro j hji0
    cases h : polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uR p q hpq j)))
    · exact False.elim (hd_unique j i0 hji0 h hd0)
    · rfl
  -- Step 1: `det P = true` for the `2 × 2` pairing matrix `[[Bp(uL i0), Bq(uL i0)], [Bp(uR i0), Bq(uR i0)]]`!
  let Bp : Fin (2 * r) → Bool := fun m => polar h0 (pf.A (vbasis up)) (pf.A (vbasis m))
  let Bq : Fin (2 * r) → Bool := fun m => polar h0 (pf.A (vbasis uq)) (pf.A (vbasis m))
  have hdetP : xor (Bp (uL p q hpq i0) && Bq (uR p q hpq i0)) (Bp (uR p q hpq i0) && Bq (uL p q hpq i0)) = true := by
    refine Classical.byContradiction fun hne => ?_
    have hdet0 : xor (Bp (uL p q hpq i0) && Bq (uR p q hpq i0)) (Bp (uR p q hpq i0) && Bq (uL p q hpq i0)) = false := by
      cases h : xor (Bp (uL p q hpq i0) && Bq (uR p q hpq i0)) (Bp (uR p q hpq i0) && Bq (uL p q hpq i0))
      · rfl
      · exact False.elim (hne h)
    have hkill : ∀ (a b : Bool), (a || b) = true →
        xor (a && Bp (uL p q hpq i0)) (b && Bp (uR p q hpq i0)) = false →
        xor (a && Bq (uL p q hpq i0)) (b && Bq (uR p q hpq i0)) = false → False := by
      intro a b hab hp_0 hq_0
      let w : Vec (2 * r) := vxor (vscale a (vbasis (uL p q hpq i0))) (vscale b (vbasis (uR p q hpq i0)))
      have horth : ∀ m : Fin (2 * r), polar h0 (pf.A w) (pf.A (vbasis m)) = false := by
        intro m; dsimp only [w]
        rw [pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0, hq0.polar_linear_left, polar_vscale_left, polar_vscale_left]
        rcases coord_decomp hpq m with rfl | rfl | ⟨k, rfl | rfl⟩
        · rw [polar_symm h0 (pf.A (vbasis (uL p q hpq i0))), polar_symm h0 (pf.A (vbasis (uR p q hpq i0)))]; exact hp_0
        · rw [polar_symm h0 (pf.A (vbasis (uL p q hpq i0))), polar_symm h0 (pf.A (vbasis (uR p q hpq i0)))]; exact hq_0
        · by_cases hki : k = i0
          · subst hki; rw [polar_diag, polar_symm, hd0]; simp
          · rw [(hdeg2_E0 i0 k (Ne.symm hki)).1, (hdeg2_E0 i0 k (Ne.symm hki)).2.2.1]; simp
        · by_cases hki : k = i0
          · subst hki; rw [hd0, polar_diag]; simp
          · rw [(hdeg2_E0 i0 k (Ne.symm hki)).2.1, (hdeg2_E0 i0 k (Ne.symm hki)).2.2.2]; simp
      have hAw0 : pf.A w = vzero := hpol_A_zero (pf.A w) horth
      have hw0 : w = vzero := by have := congrArg pf.M hAw0; rwa [pf.hMA, hM0] at this
      have hL0 := congrFun hw0 (uL p q hpq i0)
      have hR0 := congrFun hw0 (uR p q hpq i0)
      have hLR := uL_ne_uR_any hpq i0 i0
      simp only [w, vxor, vscale, vbasis, decide_true, decide_eq_false hLR, decide_eq_false hLR.symm,
        vzero, Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_xor] at hL0 hR0
      rw [hL0, hR0] at hab; cases hab
    cases h1 : Bp (uL p q hpq i0) <;> cases h2 : Bq (uL p q hpq i0) <;>
      cases h3 : Bp (uR p q hpq i0) <;> cases h4 : Bq (uR p q hpq i0)
    · exact hkill true false rfl (by simp [h1]) (by simp [h2])
    · exact hkill true false rfl (by simp [h1]) (by simp [h2])
    · exact hkill true false rfl (by simp [h1]) (by simp [h2])
    · exact hkill true false rfl (by simp [h1]) (by simp [h2])
    · exact hkill false true rfl (by simp [h3]) (by simp [h4])
    · exact hkill true true rfl (by simp [h1, h3]) (by simp [h2, h4])
    · simp [h1, h2, h3, h4] at hdet0
    · simp [h1, h2, h3, h4] at hdet0
    · exact hkill false true rfl (by simp [h3]) (by simp [h4])
    · simp [h1, h2, h3, h4] at hdet0
    · exact hkill true true rfl (by simp [h1, h3]) (by simp [h2, h4])
    · simp [h1, h2, h3, h4] at hdet0
    · exact hkill false true rfl (by simp [h3]) (by simp [h4])
    · simp [h1, h2, h3, h4] at hdet0
    · simp [h1, h2, h3, h4] at hdet0
    · exact hkill true true rfl (by simp [h1, h3]) (by simp [h2, h4])
  -- Step 2: `pf.N (cgate i0) ≠ vzero`!
  have hNc_i0_nz : pf.N (cgate p q hpq i0) ≠ vzero := by
    intro hNc0
    have hfb0 : pf.fb (cgate p q hpq i0) = vzero := by
      have h := congrArg pf.M hNc0
      rw [pf.hN_def, pf.hMA, hM0] at h; exact h
    have hfbD2_0 : pf.fbD2 (cgate p q hpq i0) = false := by
      have h := hpol_Nc_uq i0; rw [hNc0, polar_zero_left] at h; exact h.symm
    have hΨ_clean : ∀ t, pf.Ψ t =
        vxor (vxor pf.x0 (pf.A t))
          (vxor (vscale (pf.gStar t p) (pf.N p))
            (vxorFin (r - 1) (fun j => vscale (t (uL p q hpq j) && t (uR p q hpq j)) (pf.N (cgate p q hpq j))))) := by
      intro t; rw [pf.hΨ_def t, ← vxor_assoc]; congr 1
      funext i; simp only [vxor, vxorFin]
      rw [xorFin_split_pq (by omega) hpq (fun j => vscale (pf.gStar t j) (pf.N j) i), hNq_zero, hvscale_zero]
      simp only [vzero, Bool.false_xor]
      congr 1; exact xorFin_congr fun j => by rw [hgStar_clean j t]
    -- Evaluate `Ψ` on `t(a, b, c) := a e_up ⊕ b e_{uL i0} ⊕ c e_{uR i0}`!
    let tVec : Bool → Bool → Bool → Vec (2 * r) := fun a b c =>
      vxor (vscale a (vbasis up)) (vxor (vscale b (vbasis (uL p q hpq i0))) (vscale c (vbasis (uR p q hpq i0))))
    have hLR_i0 : uL p q hpq i0 ≠ uR p q hpq i0 := uL_ne_uR_any hpq i0 i0
    have ht_up : ∀ a b c, tVec a b c up = a := fun a b c => by
      simp [tVec, vxor, vscale, vbasis, huL_up i0, huR_up i0]
    have ht_uq : ∀ a b c, tVec a b c uq = false := fun a b c => by
      simp [tVec, vxor, vscale, vbasis, hup_ne_uq, huL_uq i0, huR_uq i0]
    have ht_L0 : ∀ a b c, tVec a b c (uL p q hpq i0) = b := fun a b c => by
      simp [tVec, vxor, vscale, vbasis, (huL_up i0).symm, hLR_i0.symm]
    have ht_R0 : ∀ a b c, tVec a b c (uR p q hpq i0) = c := fun a b c => by
      simp [tVec, vxor, vscale, vbasis, (huR_up i0).symm, hLR_i0]
    have ht_other : ∀ a b c (j : Fin (r - 1)), j ≠ i0 →
        tVec a b c (uL p q hpq j) = false ∧ tVec a b c (uR p q hpq j) = false := fun a b c j hji0 => by
      have h1 : uL p q hpq i0 ≠ uL p q hpq j := fun e => hji0 (uL_inj hpq e).symm
      have h2 : uR p q hpq i0 ≠ uL p q hpq j := (uL_ne_uR_any hpq j i0).symm
      have h3 : uL p q hpq i0 ≠ uR p q hpq j := uL_ne_uR_any hpq i0 j
      have h4 : uR p q hpq i0 ≠ uR p q hpq j := fun e => hji0 (uR_inj hpq e).symm
      exact ⟨by simp [tVec, vxor, vscale, vbasis, (huL_up j).symm, h1, h2],
             by simp [tVec, vxor, vscale, vbasis, (huR_up j).symm, h3, h4]⟩
    have hD1_t : ∀ a b c, D1 (tVec a b c) =
        xor c1' (xor (xor (b && dp1 (uL p q hpq i0)) (c && dp1 (uR p q hpq i0))) (pf.fbD1 (cgate p q hpq i0) && (b && c))) := by
      intro a b c; dsimp only [D1]
      have hvdot : vdot dp1 (tVec a b c) = xor (b && dp1 (uL p q hpq i0)) (c && dp1 (uR p q hpq i0)) := by
        dsimp only [tVec]
        rw [vdot_xor_right, vdot_xor_right, vdot_vscale_right, vdot_vscale_right, vdot_vscale_right,
            vdot_vbasis_right, vdot_vbasis_right, vdot_vbasis_right, hdp1_hi up (Nat.le_refl _), Bool.and_false, Bool.false_xor]
      have hxf : xorFin (r - 1) (fun j => pf.fbD1 (cgate p q hpq j) && (tVec a b c (uL p q hpq j) && tVec a b c (uR p q hpq j))) =
          (pf.fbD1 (cgate p q hpq i0) && (b && c)) := by
        rw [xorFin_single i0 _ (fun j hji0 => by rw [(ht_other a b c j hji0).1]; simp), ht_L0, ht_R0]
      rw [hvdot, hxf]
    have hΨ_t : ∀ a b c, pf.Ψ (tVec a b c) =
        vxor (vxor pf.x0 (pf.A (tVec a b c))) (vscale (a && D1 (tVec a b c)) (pf.N p)) := by
      intro a b c; rw [hΨ_clean (tVec a b c), hgStar_p, ht_up]
      have hxf0 : vxorFin (r - 1) (fun j => vscale (tVec a b c (uL p q hpq j) && tVec a b c (uR p q hpq j)) (pf.N (cgate p q hpq j))) = vzero :=
        funext fun s => by
          simp only [vxorFin, vzero]
          rw [xorFin_congr (g := fun _ => false) fun j => by
            by_cases hji0 : j = i0
            · subst j; rw [hNc0, hvscale_zero]; rfl
            · rw [(ht_other a b c j hji0).1]; simp [vscale_false, vzero]]
          exact xorFin_zero (r - 1)
      rw [hxf0, vxor_zero_right]
    have hh0_t : ∀ a b c, h0 (pf.Ψ (tVec a b c)) =
        xor c0 (xor (vdot a0 (pf.Ψ (tVec a b c)))
          (xor (γ p && (a && D1 (tVec a b c))) (γ (cgate p q hpq i0) && (b && c)))) := by
      intro a b c; rw [hh0_eq]; dsimp only; congr 2
      rw [xorFin_split_pq (by omega) hpq (fun i => γ i && gs i (pf.Ψ (tVec a b c))),
          pf.hgs_star _ p, pf.hgs_star _ q, hgStar_p, hgStar_q, ht_up, ht_uq, Bool.false_and, Bool.and_false, Bool.false_xor]
      congr 1
      rw [xorFin_single i0 _ (fun j hji0 => by rw [pf.hgs_star _ (cgate p q hpq j), hgStar_clean, (ht_other a b c j hji0).1]; simp)]
      rw [pf.hgs_star _ (cgate p q hpq i0), hgStar_clean, ht_L0, ht_R0]
    -- Deduce `γ (cgate i0) = false` by taking 2nd derivative on `a = false`!
    have hγ0 : γ (cgate p q hpq i0) = false := by
      have h0_eq : ∀ b c, pf.Ψ (tVec false b c) = vxor pf.x0 (vxor (vscale b (pf.A (vbasis (uL p q hpq i0)))) (vscale c (pf.A (vbasis (uR p q hpq i0))))) := by
        intro b c; rw [hΨ_t, Bool.false_and, vscale_false, vxor_zero_right]
        dsimp only [tVec]; rw [vscale_false, vxor_zero_left, pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0]
      have h2d := quad_2deriv hq0 pf.x0 (pf.A (vbasis (uL p q hpq i0))) (pf.A (vbasis (uR p q hpq i0)))
      rw [hd0] at h2d
      have h00 : pf.Ψ (tVec false false false) = pf.x0 := by rw [h0_eq]; simp [vscale_false, vxor_zero_right]
      have h10 : pf.Ψ (tVec false true false) = vxor pf.x0 (pf.A (vbasis (uL p q hpq i0))) := by
        rw [h0_eq]; simp [vscale_true, vscale_false, vxor_zero_right]
      have h01 : pf.Ψ (tVec false false true) = vxor pf.x0 (pf.A (vbasis (uR p q hpq i0))) := by
        rw [h0_eq]; simp [vscale_true, vscale_false, vxor_zero_left]
      have h11 : pf.Ψ (tVec false true true) = vxor pf.x0 (vxor (pf.A (vbasis (uL p q hpq i0))) (pf.A (vbasis (uR p q hpq i0)))) := by
        rw [h0_eq]; simp [vscale_true]
      rw [← h11, ← h10, ← h01, ← h00, hh0_t, hh0_t, hh0_t, hh0_t, h00, h10, h01, h11] at h2d
      simp only [Bool.false_and, Bool.and_false, Bool.false_xor, Bool.xor_false, Bool.and_true, vdot_xor_right] at h2d
      generalize c0 = v0 at h2d; generalize vdot a0 pf.x0 = v1 at h2d
      generalize vdot a0 (pf.A (vbasis (uL p q hpq i0))) = v2 at h2d
      generalize vdot a0 (pf.A (vbasis (uR p q hpq i0))) = v3 at h2d
      generalize γ (cgate p q hpq i0) = g0 at h2d ⊢
      cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases g0 <;> simp at h2d ⊢
    -- Split on `pf.fbD1 (cgate i0)`:
    cases hfbD1 : pf.fbD1 (cgate p q hpq i0)
    · -- `fbD1 = false`: ALL raw feedback `α, β` from `cgate i0` vanish → `unused_zerofb_gate_contra`!
      have hfb_all0 : ∀ i : Fin (r + 1), α i (cgate p q hpq i0) = false ∧ β i (cgate p q hpq i0) = false := by
        have hrow0 : ∀ s : Fin (2 * r + 2),
            (if s.val % 2 == 0 then α ⟨s.val / 2, by omega⟩ (cgate p q hpq i0)
             else β ⟨s.val / 2, by omega⟩ (cgate p q hpq i0)) = false := by
          intro s
          rcases pf.hB_cov s with rfl | rfl | ⟨u, hu⟩
          · have h1 := pf.hraw_fbD1 (cgate p q hpq i0)
            rw [hfbD1] at h1
            have hxf0 : xorFin (2 * r) (fun u => pf.dep1 u && pf.fb (cgate p q hpq i0) u) = false := by
              rw [hfb0, xorFin_congr (g := fun _ => false) fun _ => by simp [vzero]]
              exact xorFin_zero (2 * r)
            rw [hxf0, Bool.xor_false] at h1; exact h1.symm
          · have h2 := pf.hraw_fbD2 (cgate p q hpq i0)
            rw [hfbD2_0] at h2
            have hxf0 : xorFin (2 * r) (fun u => pf.dep2 u && pf.fb (cgate p q hpq i0) u) = false := by
              rw [hfb0, xorFin_congr (g := fun _ => false) fun _ => by simp [vzero]]
              exact xorFin_zero (2 * r)
            rw [hxf0, Bool.xor_false] at h2; exact h2.symm
          · subst hu
            have h3 := pf.hfb_spec (cgate p q hpq i0) u
            rw [hfb0] at h3; exact h3.symm
        intro i; constructor
        · have h := hrow0 ⟨2 * i.val, by omega⟩
          have hmod : (2 * i.val) % 2 = 0 := by omega
          have hdiv : (⟨(2 * i.val) / 2, by omega⟩ : Fin (r + 1)) = i := Fin.ext (by dsimp only; omega)
          simpa [hmod, hdiv] using h
        · have h := hrow0 ⟨2 * i.val + 1, by omega⟩
          have hmod : (2 * i.val + 1) % 2 = 1 := by omega
          have hdiv : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin (r + 1)) = i := Fin.ext (by dsimp only; omega)
          simpa [hmod, hdiv] using h
      have hh0_no : Aff (addWires (vecInputs (2 * r)) (fun k : Fin r => gs (removeIdx (cgate p q hpq i0) k))) h0 := by
        have heq_h0 : h0 = fun x => xor c0 (xor (vdot a0 x)
            (xorFin r (fun k => γ (removeIdx (cgate p q hpq i0) k) && gs (removeIdx (cgate p q hpq i0) k) x))) := by
          rw [hh0_eq]; funext x; congr 2
          rw [xorFin_split_idx (cgate p q hpq i0) (fun i => γ i && gs i x), hγ0, Bool.false_and, Bool.false_xor]
        rw [heq_h0]
        exact aff_of_decomp c0 a0 (fun k => γ (removeIdx (cgate p q hpq i0) k))
      exact unused_zerofb_gate_contra hr gs cL cR aL aR α β htri hgi hq0 hq1 hnd0 hnd1 hnd01 hLu hRv hh1_1
        (cgate p q hpq i0) hfb_all0 hh0_no
    · -- `fbD1 = true`: apply `sub2B_det_contra` on `G(1, b, c) ⊕ G(0, b, c)`!
      let Gdiff : Bool → Bool → Bool := fun b c => xor (h0 (pf.Ψ (tVec true b c))) (h0 (pf.Ψ (tVec false b c)))
      -- Way 1: from `hh0_t` + `hγ0`:
      have hW1 : ∀ b c, Gdiff b c = xor (vdot a0 (pf.A (vbasis up)))
          (D1 (tVec true b c) && xor (vdot a0 (pf.N p)) (γ p)) := by
        intro b c; dsimp only [Gdiff]
        rw [hh0_t true b c, hh0_t false b c, hγ0]
        have hΨdiff : vdot a0 (pf.Ψ (tVec true b c)) =
            xor (vdot a0 (pf.Ψ (tVec false b c)))
                (xor (vdot a0 (pf.A (vbasis up))) (D1 (tVec true b c) && vdot a0 (pf.N p))) := by
          rw [hΨ_t true b c, hΨ_t false b c, Bool.true_and, Bool.false_and, vscale_false, vxor_zero_right]
          generalize D1 (tVec true b c) = d
          dsimp only [tVec]; rw [vscale_true, vscale_false, vxor_zero_left, pf.hA_lin]
          simp only [vdot_xor_right, vdot_vscale_right]
          generalize vdot a0 pf.x0 = x1; generalize vdot a0 (pf.A (vbasis up)) = x2
          generalize vdot a0 (pf.A (vxor (vscale b (vbasis (uL p q hpq i0))) (vscale c (vbasis (uR p q hpq i0))))) = x3
          generalize (d && vdot a0 (pf.N p)) = x4
          cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> rfl
        rw [hΨdiff]
        simp only [Bool.true_and, Bool.false_and, Bool.and_false, Bool.xor_false]
        generalize c0 = v0; generalize vdot a0 (pf.Ψ (tVec false b c)) = v1
        generalize vdot a0 (pf.A (vbasis up)) = v2; generalize D1 (tVec true b c) = v3
        generalize vdot a0 (pf.N p) = v4; generalize γ p = v5
        cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> rfl
      -- Way 2: from `quad_eval_xor hq0` + `hpol_Np_lo`!
      let C_a : Bool := xor (xor (h0 (pf.A (vbasis up))) (h0 vzero)) (polar h0 pf.x0 (pf.A (vbasis up)))
      let C_N : Bool := xor (xor (xor (h0 (pf.N p)) (h0 vzero)) (polar h0 (pf.A (vbasis up)) (pf.N p))) (polar h0 pf.x0 (pf.N p))
      have hW2 : ∀ b c, Gdiff b c =
          xor C_a (xor (D1 (tVec true b c) && C_N)
            (xor (xor (b && Bp (uL p q hpq i0)) (c && Bp (uR p q hpq i0)))
                 (xor (D1 (tVec true b c) && (b && (pf.fb p uq && dp2 (uL p q hpq i0))))
                      (D1 (tVec true b c) && (c && (pf.fb p uq && dp2 (uR p q hpq i0))))))) := by
        intro b c; dsimp only [Gdiff]
        let vb : Vec (2 * r) := vxor (vscale b (pf.A (vbasis (uL p q hpq i0)))) (vscale c (pf.A (vbasis (uR p q hpq i0))))
        let u : Bool := D1 (tVec true b c)
        let w : Vec (2 * r) := vxor (pf.A (vbasis up)) (vscale u (pf.N p))
        have hΨ0 : pf.Ψ (tVec false b c) = vxor pf.x0 vb := by
          rw [hΨ_t false b c, Bool.false_and, vscale_false, vxor_zero_right]
          dsimp only [tVec, vb]; rw [vscale_false, vxor_zero_left, pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0]
        have hΨ1 : pf.Ψ (tVec true b c) = vxor (vxor pf.x0 vb) w := by
          rw [hΨ_t true b c, Bool.true_and]
          change vxor (vxor pf.x0 (pf.A (tVec true b c))) (vscale u (pf.N p)) = vxor (vxor pf.x0 vb) w
          dsimp only [tVec, vb, w]; rw [vscale_true, pf.hA_lin, pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0]
          funext s; simp only [vxor]
          cases pf.x0 s <;> cases pf.A (vbasis up) s <;> cases (vscale b (pf.A (vbasis (uL p q hpq i0))) s) <;>
            cases (vscale c (pf.A (vbasis (uR p q hpq i0))) s) <;> cases (vscale u (pf.N p) s) <;> rfl
        rw [hΨ1, hΨ0]
        have hqx := quad_eval_xor h0 (vxor pf.x0 vb) w
        have hqw : xor (h0 w) (h0 vzero) =
            xor (xor (h0 (pf.A (vbasis up))) (h0 vzero))
                (u && xor (xor (h0 (pf.N p)) (h0 vzero)) (polar h0 (pf.A (vbasis up)) (pf.N p))) := by
          dsimp only [w]
          cases u
          · simp [vscale_false, vxor_zero_right]
          · rw [vscale_true, quad_eval_xor h0]
            simp only [Bool.true_and]
            generalize h0 (pf.A (vbasis up)) = x1; generalize h0 (pf.N p) = x2
            generalize h0 vzero = x3; generalize polar h0 (pf.A (vbasis up)) (pf.N p) = x4
            cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> rfl
        have hpx : polar h0 pf.x0 w = xor (polar h0 pf.x0 (pf.A (vbasis up))) (u && polar h0 pf.x0 (pf.N p)) := by
          dsimp only [w]; rw [polar_linear_right hq0, polar_symm h0 pf.x0 (vscale u (pf.N p)), polar_vscale_left, polar_symm h0 (pf.N p) pf.x0]
        have hpv : polar h0 vb w =
            xor (xor (b && Bp (uL p q hpq i0)) (c && Bp (uR p q hpq i0)))
                (xor (u && (b && (pf.fb p uq && dp2 (uL p q hpq i0))))
                     (u && (c && (pf.fb p uq && dp2 (uR p q hpq i0))))) := by
          dsimp only [vb, w]
          rw [hq0.polar_linear_left, polar_linear_right hq0, polar_linear_right hq0,
              polar_vscale_left, polar_vscale_left, polar_vscale_left, polar_vscale_left,
              polar_symm h0 _ (vscale u _), polar_vscale_left, polar_symm h0 (pf.N p),
              polar_symm h0 _ (vscale u _), polar_vscale_left, polar_symm h0 (pf.N p),
              polar_symm h0 (pf.A (vbasis (uL p q hpq i0))) (pf.A (vbasis up)),
              polar_symm h0 (pf.A (vbasis (uR p q hpq i0))) (pf.A (vbasis up)),
              polar_symm h0 (pf.A (vbasis (uL p q hpq i0))) (pf.N p),
              polar_symm h0 (pf.A (vbasis (uR p q hpq i0))) (pf.N p),
              (hpol_Np_lo i0 hi0_lt_p).1, (hpol_Np_lo i0 hi0_lt_p).2]
          dsimp only [Bp]
          have h1 : (b && (u && (pf.fb p uq && dp2 (uL p q hpq i0)))) =
              (u && (b && (pf.fb p uq && dp2 (uL p q hpq i0)))) := by
            cases u <;> cases b <;> cases (pf.fb p uq && dp2 (uL p q hpq i0)) <;> rfl
          have h2 : (c && (u && (pf.fb p uq && dp2 (uR p q hpq i0)))) =
              (u && (c && (pf.fb p uq && dp2 (uR p q hpq i0)))) := by
            cases u <;> cases c <;> cases (pf.fb p uq && dp2 (uR p q hpq i0)) <;> rfl
          rw [h1, h2]
          generalize (b && polar h0 (pf.A (vbasis up)) (pf.A (vbasis (uL p q hpq i0)))) = x1
          generalize (c && polar h0 (pf.A (vbasis up)) (pf.A (vbasis (uR p q hpq i0)))) = x2
          generalize (u && (b && (pf.fb p uq && dp2 (uL p q hpq i0)))) = x3
          generalize (u && (c && (pf.fb p uq && dp2 (uR p q hpq i0)))) = x4
          cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> rfl
        rw [hqx, hq0.polar_linear_left, hpx, hpv]
        have hstep : xor (xor (xor (h0 (vxor pf.x0 vb)) (h0 w)) (h0 vzero))
            (xor (xor (polar h0 pf.x0 (pf.A (vbasis up))) (u && polar h0 pf.x0 (pf.N p)))
                 (xor (xor (b && Bp (uL p q hpq i0)) (c && Bp (uR p q hpq i0)))
                      (xor (u && (b && (pf.fb p uq && dp2 (uL p q hpq i0))))
                           (u && (c && (pf.fb p uq && dp2 (uR p q hpq i0))))))) =
            xor (xor (h0 w) (h0 vzero))
              (xor (xor (polar h0 pf.x0 (pf.A (vbasis up))) (u && polar h0 pf.x0 (pf.N p)))
                   (xor (xor (b && Bp (uL p q hpq i0)) (c && Bp (uR p q hpq i0)))
                        (xor (u && (b && (pf.fb p uq && dp2 (uL p q hpq i0))))
                             (u && (c && (pf.fb p uq && dp2 (uR p q hpq i0))))))) →
            True := fun _ => trivial
        clear hstep
        have hcancel : ∀ a1 a2 a3 a4 : Bool, xor (xor (xor a1 a2) (xor a3 a4)) a1 = xor (xor a2 a3) a4 := by
          intro a1 a2 a3 a4; cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> rfl
        rw [hcancel, hqw]
        dsimp only [C_a, C_N, u]
        generalize xor (h0 (pf.A (vbasis up))) (h0 vzero) = g1
        generalize polar h0 pf.x0 (pf.A (vbasis up)) = g2
        generalize D1 (tVec true b c) = gu
        generalize xor (xor (h0 (pf.N p)) (h0 vzero)) (polar h0 (pf.A (vbasis up)) (pf.N p)) = g3
        generalize polar h0 pf.x0 (pf.N p) = g4
        generalize xor (xor (b && Bp (uL p q hpq i0)) (c && Bp (uR p q hpq i0)))
          (xor (gu && (b && (pf.fb p uq && dp2 (uL p q hpq i0))))
               (gu && (c && (pf.fb p uq && dp2 (uR p q hpq i0))))) = g5
        cases g1 <;> cases g2 <;> cases gu <;> cases g3 <;> cases g4 <;> cases g5 <;> rfl
      -- Equate Way 1 and Way 2 at `(0,0), (1,0), (0,1), (1,1)` and feed to `sub2B_det_contra`!
      let K : Bool := xor (xor (vdot a0 (pf.N p)) (γ p)) C_N
      have hPhi : ∀ b c,
          xor (D1 (tVec true b c) && K)
              (xor (xor (b && Bp (uL p q hpq i0)) (c && Bp (uR p q hpq i0)))
                   (xor (D1 (tVec true b c) && (b && (pf.fb p uq && dp2 (uL p q hpq i0))))
                        (D1 (tVec true b c) && (c && (pf.fb p uq && dp2 (uR p q hpq i0)))))) =
          xor (vdot a0 (pf.A (vbasis up))) C_a := by
        intro b c
        have h := (hW1 b c).symm.trans (hW2 b c)
        dsimp only [K]
        generalize vdot a0 (pf.A (vbasis up)) = x1 at h ⊢; generalize C_a = x2 at h ⊢
        generalize D1 (tVec true b c) = xd at h ⊢
        generalize xor (vdot a0 (pf.N p)) (γ p) = x3 at h ⊢; generalize C_N = x4 at h ⊢
        generalize xor (xor (b && Bp (uL p q hpq i0)) (c && Bp (uR p q hpq i0)))
          (xor (xd && (b && (pf.fb p uq && dp2 (uL p q hpq i0))))
               (xd && (c && (pf.fb p uq && dp2 (uR p q hpq i0))))) = x5 at h ⊢
        cases x1 <;> cases x2 <;> cases xd <;> cases x3 <;> cases x4 <;> cases x5 <;> simp at h ⊢
      have h00 := hPhi false false; have h10 := hPhi true false
      have h01 := hPhi false true; have h11 := hPhi true true
      have hD00 : D1 (tVec true false false) = c1' := by rw [hD1_t]; simp
      have hD10 : D1 (tVec true true false) = xor c1' (dp1 (uL p q hpq i0)) := by rw [hD1_t]; simp
      have hD01 : D1 (tVec true false true) = xor c1' (dp1 (uR p q hpq i0)) := by rw [hD1_t]; simp
      have hD11 : D1 (tVec true true true) = xor c1' (xor (dp1 (uL p q hpq i0)) (xor (dp1 (uR p q hpq i0)) true)) := by
        rw [hD1_t, hfbD1]; simp only [Bool.true_and]
        cases c1' <;> cases dp1 (uL p q hpq i0) <;> cases dp1 (uR p q hpq i0) <;> rfl
      have hdet' : xor (Bp (uL p q hpq i0) && dp2 (uR p q hpq i0)) (Bp (uR p q hpq i0) && dp2 (uL p q hpq i0)) = true := by
        have hBqL : Bq (uL p q hpq i0) = dp2 (uL p q hpq i0) := by
          dsimp only [Bq]; rw [polar_symm]; exact hpol_uq_all _ (huL_uq i0)
        have hBqR : Bq (uR p q hpq i0) = dp2 (uR p q hpq i0) := by
          dsimp only [Bq]; rw [polar_symm]; exact hpol_uq_all _ (huR_uq i0)
        rwa [hBqL, hBqR] at hdetP
      have he10 : (c1' && K) = xor (xor ((xor c1' (dp1 (uL p q hpq i0))) && K) (Bp (uL p q hpq i0)))
          ((xor c1' (dp1 (uL p q hpq i0))) && pf.fb p uq && dp2 (uL p q hpq i0)) := by
        have h := h00.trans h10.symm
        rw [hD00, hD10] at h
        simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.xor_false] at h
        rw [h]; cases ((xor c1' (dp1 (uL p q hpq i0))) && K) <;> cases Bp (uL p q hpq i0) <;>
          cases (xor c1' (dp1 (uL p q hpq i0))) <;> cases pf.fb p uq <;> cases dp2 (uL p q hpq i0) <;> rfl
      have he01 : (c1' && K) = xor (xor ((xor c1' (dp1 (uR p q hpq i0))) && K) (Bp (uR p q hpq i0)))
          ((xor c1' (dp1 (uR p q hpq i0))) && pf.fb p uq && dp2 (uR p q hpq i0)) := by
        have h := h00.trans h01.symm
        rw [hD00, hD01] at h
        simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.xor_false] at h
        rw [h]; cases ((xor c1' (dp1 (uR p q hpq i0))) && K) <;> cases Bp (uR p q hpq i0) <;>
          cases (xor c1' (dp1 (uR p q hpq i0))) <;> cases pf.fb p uq <;> cases dp2 (uR p q hpq i0) <;> rfl
      have he11 : (c1' && K) = xor (xor (xor ((xor c1' (xor (dp1 (uL p q hpq i0)) (xor (dp1 (uR p q hpq i0)) true))) && K)
            (Bp (uL p q hpq i0))) (Bp (uR p q hpq i0)))
          ((xor c1' (xor (dp1 (uL p q hpq i0)) (xor (dp1 (uR p q hpq i0)) true))) && pf.fb p uq &&
            xor (dp2 (uL p q hpq i0)) (dp2 (uR p q hpq i0))) := by
        have h := h00.trans h11.symm
        rw [hD00, hD11] at h
        simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.xor_false] at h
        rw [h]
        generalize (xor c1' (xor (dp1 (uL p q hpq i0)) (xor (dp1 (uR p q hpq i0)) true))) = d
        cases d <;> cases K <;> cases Bp (uL p q hpq i0) <;> cases Bp (uR p q hpq i0) <;>
          cases pf.fb p uq <;> cases dp2 (uL p q hpq i0) <;> cases dp2 (uR p q hpq i0) <;> rfl
      exact sub2B_det_contra c1' (dp1 (uL p q hpq i0)) (dp1 (uR p q hpq i0)) (pf.fb p uq)
        (dp2 (uL p q hpq i0)) (dp2 (uR p q hpq i0)) K (Bp (uL p q hpq i0)) (Bp (uR p q hpq i0))
        he10 he01 he11 hdet'
  -- Step 3: For EVERY `j ≠ i0`, `pf.fb (cgate j)` is supported ONLY on `{uL i0, uR i0}`!
  have hpol_Nc_expand : ∀ (j : Fin (r - 1)),
      polar h0 (pf.N (cgate p q hpq j)) (pf.A (vbasis (uL p q hpq i0))) =
        xor (pf.fb (cgate p q hpq j) up && Bp (uL p q hpq i0)) (pf.fb (cgate p q hpq j) uq && Bq (uL p q hpq i0)) ∧
      polar h0 (pf.N (cgate p q hpq j)) (pf.A (vbasis (uR p q hpq i0))) =
        xor (pf.fb (cgate p q hpq j) up && Bp (uR p q hpq i0)) (pf.fb (cgate p q hpq j) uq && Bq (uR p q hpq i0)) := by
    intro j
    have hNc_eq : pf.N (cgate p q hpq j) = vxorFin (2 * r) (fun u => pf.A (vscale (pf.fb (cgate p q hpq j) u) (vbasis u))) := by
      rw [pf.hN_def (cgate p q hpq j), ← lin_vxorFin pf.A pf.hA_lin hA0, ← vec_eq_vxorFin_vbasis (pf.fb (cgate p q hpq j))]
    constructor
    · rw [hNc_eq, polar_vxorFin_left hq0, xorFin_split_coords (by omega) hpq]
      rw [lin_vscale pf.A hA0, polar_vscale_left, lin_vscale pf.A hA0, polar_vscale_left]
      rw [xorFin_congr (g := fun _ => false) fun k => by
        rw [lin_vscale pf.A hA0, lin_vscale pf.A hA0, polar_vscale_left, polar_vscale_left]
        by_cases hki : k = i0
        · subst k; rw [polar_diag, polar_symm, hd0]; simp
        · rw [(hdeg2_E0 k i0 hki).1, (hdeg2_E0 k i0 hki).2.2.1]; simp]
      rw [xorFin_zero (r - 1), Bool.xor_false]
    · rw [hNc_eq, polar_vxorFin_left hq0, xorFin_split_coords (by omega) hpq]
      rw [lin_vscale pf.A hA0, polar_vscale_left, lin_vscale pf.A hA0, polar_vscale_left]
      rw [xorFin_congr (g := fun _ => false) fun k => by
        rw [lin_vscale pf.A hA0, lin_vscale pf.A hA0, polar_vscale_left, polar_vscale_left]
        by_cases hki : k = i0
        · subst k; rw [hd0, polar_diag]; simp
        · rw [(hdeg2_E0 k i0 hki).2.1, (hdeg2_E0 k i0 hki).2.2.2]; simp]
      rw [xorFin_zero (r - 1), Bool.xor_false]
  have hfb_up_uq_zero : ∀ j : Fin (r - 1),
      polar h0 (pf.N (cgate p q hpq j)) (pf.A (vbasis (uL p q hpq i0))) = false →
      polar h0 (pf.N (cgate p q hpq j)) (pf.A (vbasis (uR p q hpq i0))) = false →
      pf.fb (cgate p q hpq j) up = false ∧ pf.fb (cgate p q hpq j) uq = false := by
    intro j hL hR
    rw [(hpol_Nc_expand j).1] at hL; rw [(hpol_Nc_expand j).2] at hR
    generalize pf.fb (cgate p q hpq j) up = x at hL hR ⊢
    generalize pf.fb (cgate p q hpq j) uq = y at hL hR ⊢
    generalize Bp (uL p q hpq i0) = a1 at hL hdetP; generalize Bq (uL p q hpq i0) = a2 at hL hdetP
    generalize Bp (uR p q hpq i0) = b1 at hR hdetP; generalize Bq (uR p q hpq i0) = b2 at hR hdetP
    cases x <;> cases y <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp at hL hR hdetP ⊢
  have hfb_clean_zero : ∀ (j k : Fin (r - 1)), j ≠ k → k ≠ i0 →
      pf.fb (cgate p q hpq j) up = false → pf.fb (cgate p q hpq j) uq = false →
      pf.fb (cgate p q hpq j) (uL p q hpq k) = false ∧ pf.fb (cgate p q hpq j) (uR p q hpq k) = false := by
    intro j k hjk hki hup0 huq0
    have hNc_eq : pf.N (cgate p q hpq j) = vxorFin (2 * r) (fun u => pf.A (vscale (pf.fb (cgate p q hpq j) u) (vbasis u))) := by
      rw [pf.hN_def (cgate p q hpq j), ← lin_vxorFin pf.A pf.hA_lin hA0, ← vec_eq_vxorFin_vbasis (pf.fb (cgate p q hpq j))]
    constructor
    · have hd3 := (hdeg3_E0 j k hjk).2
      rw [hNc_eq, polar_vxorFin_left hq0, xorFin_split_coords (by omega) hpq, hup0, huq0,
          vscale_false, vscale_false, hA0, polar_zero_left, Bool.false_xor, Bool.false_xor] at hd3
      rw [xorFin_single k _ (fun i hi => by
        rw [lin_vscale pf.A hA0, lin_vscale pf.A hA0, polar_vscale_left, polar_vscale_left,
            (hdeg2_E0 i k hi).2.1, (hdeg2_E0 i k hi).2.2.2]; simp)] at hd3
      rw [lin_vscale pf.A hA0, lin_vscale pf.A hA0, polar_vscale_left, polar_vscale_left,
          hd_other k hki, polar_diag] at hd3
      simpa using hd3
    · have hd3 := (hdeg3_E0 j k hjk).1
      rw [hNc_eq, polar_vxorFin_left hq0, xorFin_split_coords (by omega) hpq, hup0, huq0,
          vscale_false, vscale_false, hA0, polar_zero_left, Bool.false_xor, Bool.false_xor] at hd3
      rw [xorFin_single k _ (fun i hi => by
        rw [lin_vscale pf.A hA0, lin_vscale pf.A hA0, polar_vscale_left, polar_vscale_left,
            (hdeg2_E0 i k hi).1, (hdeg2_E0 i k hi).2.2.1]; simp)] at hd3
      rw [lin_vscale pf.A hA0, lin_vscale pf.A hA0, polar_vscale_left, polar_vscale_left,
          polar_diag, polar_symm h0 (pf.A (vbasis (uR p q hpq k))), hd_other k hki] at hd3
      simpa using hd3
  have hNc_other_span2 : ∀ j : Fin (r - 1), j ≠ i0 →
      pf.N (cgate p q hpq j) =
        vxor (vscale (pf.fb (cgate p q hpq j) (uL p q hpq i0)) (pf.A (vbasis (uL p q hpq i0))))
             (vscale (pf.fb (cgate p q hpq j) (uR p q hpq i0)) (pf.A (vbasis (uR p q hpq i0)))) := by
    intro j hji0
    have ⟨hup0, huq0⟩ := hfb_up_uq_zero j (hdeg3_E0 j i0 hji0).1 (hdeg3_E0 j i0 hji0).2
    have hfb_eq : pf.fb (cgate p q hpq j) =
        vxor (vscale (pf.fb (cgate p q hpq j) (uL p q hpq i0)) (vbasis (uL p q hpq i0)))
             (vscale (pf.fb (cgate p q hpq j) (uR p q hpq i0)) (vbasis (uR p q hpq i0))) := by
      funext u
      rcases coord_decomp hpq u with rfl | rfl | ⟨k, rfl | rfl⟩
      · change pf.fb (cgate p q hpq j) up = vxor (vscale (pf.fb (cgate p q hpq j) (uL p q hpq i0)) (vbasis (uL p q hpq i0)))
            (vscale (pf.fb (cgate p q hpq j) (uR p q hpq i0)) (vbasis (uR p q hpq i0))) up
        rw [hup0]; simp only [vxor, vscale, vbasis, decide_eq_false (huL_up i0), decide_eq_false (huR_up i0), Bool.and_false, Bool.xor_false]
      · change pf.fb (cgate p q hpq j) uq = vxor (vscale (pf.fb (cgate p q hpq j) (uL p q hpq i0)) (vbasis (uL p q hpq i0)))
            (vscale (pf.fb (cgate p q hpq j) (uR p q hpq i0)) (vbasis (uR p q hpq i0))) uq
        rw [huq0]; simp only [vxor, vscale, vbasis, decide_eq_false (huL_uq i0), decide_eq_false (huR_uq i0), Bool.and_false, Bool.xor_false]
      · by_cases hki : k = i0
        · subst k; have hLR := (uL_ne_uR_any hpq i0 i0).symm
          simp [vxor, vscale, vbasis, hLR]
        · have h1 : uL p q hpq i0 ≠ uL p q hpq k := fun e => hki (uL_inj hpq e).symm
          have h2 : uR p q hpq i0 ≠ uL p q hpq k := (uL_ne_uR_any hpq k i0).symm
          simp only [vxor, vscale, vbasis, decide_eq_false h1, decide_eq_false h2, Bool.and_false, Bool.xor_false]
          by_cases hjk : j = k
          · subst hjk; exact pf.hfb_tri _ _ (by have hB := (hB_clean j).1; omega)
          · exact (hfb_clean_zero j k hjk hki hup0 huq0).1
      · by_cases hki : k = i0
        · subst k; have hLR := uL_ne_uR_any hpq i0 i0
          simp [vxor, vscale, vbasis, hLR]
        · have h1 : uL p q hpq i0 ≠ uR p q hpq k := uL_ne_uR_any hpq i0 k
          have h2 : uR p q hpq i0 ≠ uR p q hpq k := fun e => hki (uR_inj hpq e).symm
          simp only [vxor, vscale, vbasis, decide_eq_false h1, decide_eq_false h2, Bool.and_false, Bool.xor_false]
          by_cases hjk : j = k
          · subst hjk; exact pf.hfb_tri _ _ (by have hB := (hB_clean j).2; omega)
          · exact (hfb_clean_zero j k hjk hki hup0 huq0).2
    calc pf.N (cgate p q hpq j)
        = pf.A (pf.fb (cgate p q hpq j)) := pf.hN_def _
      _ = pf.A (vxor (vscale (pf.fb (cgate p q hpq j) (uL p q hpq i0)) (vbasis (uL p q hpq i0)))
                     (vscale (pf.fb (cgate p q hpq j) (uR p q hpq i0)) (vbasis (uR p q hpq i0)))) := congrArg pf.A hfb_eq
      _ = _ := by rw [pf.hA_lin, lin_vscale pf.A hA0, lin_vscale pf.A hA0]
  -- Step 4: `(lL, lR) := (polar h0 (Nc i0) (A e_{uL i0}), polar h0 (Nc i0) (A e_{uR i0})) ≠ (0, 0)` → rank-1 collapse!
  let lL : Bool := polar h0 (pf.N (cgate p q hpq i0)) (pf.A (vbasis (uL p q hpq i0)))
  let lR : Bool := polar h0 (pf.N (cgate p q hpq i0)) (pf.A (vbasis (uR p q hpq i0)))
  have hl_nz : (lL || lR) = true := by
    refine Classical.byContradiction fun hne => ?_
    have hlL0 : lL = false := by cases h : lL <;> simp [h] at hne ⊢
    have hlR0 : lR = false := by cases h : lR <;> simp [h] at hne ⊢
    have ⟨hup0, huq0⟩ := hfb_up_uq_zero i0 hlL0 hlR0
    have hfb0 : pf.fb (cgate p q hpq i0) = vzero := by
      funext u
      rcases coord_decomp hpq u with rfl | rfl | ⟨k, rfl | rfl⟩
      · exact hup0
      · exact huq0
      · by_cases hki : k = i0
        · subst k; exact pf.hfb_tri _ _ (by have hB := (hB_clean i0).1; omega)
        · exact (hfb_clean_zero i0 k (Ne.symm hki) hki hup0 huq0).1
      · by_cases hki : k = i0
        · subst k; exact pf.hfb_tri _ _ (by have hB := (hB_clean i0).2; omega)
        · exact (hfb_clean_zero i0 k (Ne.symm hki) hki hup0 huq0).2
    exact hNc_i0_nz (by rw [pf.hN_def, hfb0, hA0])
  let u1 : Vec (2 * r) := vxor (vscale lR (pf.A (vbasis (uL p q hpq i0)))) (vscale lL (pf.A (vbasis (uR p q hpq i0))))
  let c1 : Fin (r - 1) → Bool := fun j =>
    if j = i0 then false else (pf.fb (cgate p q hpq j) (uL p q hpq i0) || pf.fb (cgate p q hpq j) (uR p q hpq i0))
  refine ⟨hi0_lt_p, hd_other, u1, c1, by simp [c1], fun j hji0 => ?_⟩
  have h4 := hdeg4_E0 j i0 hji0
  rw [hNc_other_span2 j hji0, hq0.polar_linear_left, polar_vscale_left, polar_vscale_left,
      polar_symm h0 (pf.A (vbasis (uL p q hpq i0))), polar_symm h0 (pf.A (vbasis (uR p q hpq i0)))] at h4
  change xor (pf.fb (cgate p q hpq j) (uL p q hpq i0) && lL) (pf.fb (cgate p q hpq j) (uR p q hpq i0) && lR) = false at h4
  rw [hNc_other_span2 j hji0]; dsimp only [u1, c1]; simp only [hji0, ↓reduceIte]
  funext s; simp only [vxor, vscale]
  generalize pf.fb (cgate p q hpq j) (uL p q hpq i0) = a at h4 ⊢
  generalize pf.fb (cgate p q hpq j) (uR p q hpq i0) = b at h4 ⊢
  generalize lL = vl at h4 hl_nz ⊢; generalize lR = vr at h4 hl_nz ⊢
  generalize pf.A (vbasis (uL p q hpq i0)) s = xL; generalize pf.A (vbasis (uR p q hpq i0)) s = xR
  cases a <;> cases b <;> cases vl <;> cases vr <;> cases xL <;> cases xR <;> simp at h4 hl_nz ⊢

/-- **Subcase 2B (`surplus1_case_lt_2B`):**
    If `9 ≤ r`, `p < q`, and `∃ i0, d i0 = false`, then splitting into 4 cosets over
    `H0' = {s | s up = false ∧ s (uL i0) = false}` with the linear involution
    `L_b2(s) = s ⊕ (b2 && s (uR i0)) · pf.fb (cgate i0)`, peeling `d = 1` on `b1 = false`
    and `d = 2` on `b1 = true`, gives `Corr² ≤ 144 · 2^(3r - 1) < 2^(4r - 2)`, contradiction! -/
private theorem surplus1_case_lt_2B {r : Nat} (hr : 9 ≤ r)
    (gs : Fin (r + 1) → Signal (Vec (2 * r)))
    (cL cR : Fin (r + 1) → Bool) (aL aR : Fin (r + 1) → Vec (2 * r))
    (α β : Fin (r + 1) → Fin (r + 1) → Bool)
    (htri : ∀ i j : Fin (r + 1), i.val ≤ j.val → α i j = false ∧ β i j = false)
    (hgi : ∀ i : Fin (r + 1),
      gs i = mul
        (fun x => xor (cL i) (xor (vdot (aL i) x) (xorFin (r + 1) (fun j => α i j && gs j x))))
        (fun x => xor (cR i) (xor (vdot (aR i) x) (xorFin (r + 1) (fun j => β i j && gs j x)))))
    {h0 h1 : Vec (2 * r) → Bool}
    (hq0 : IsQuadratic h0) (hq1 : IsQuadratic h1)
    (hnd0 : Nondegenerate h0) (hnd1 : Nondegenerate h1) (hnd01 : Nondegenerate (plus h0 h1))
    {c0 : Bool} {a0 : Vec (2 * r)} {γ : Fin (r + 1) → Bool}
    (hh0_eq : h0 = fun x => xor c0 (xor (vdot a0 x) (xorFin (r + 1) (fun i => γ i && gs i x))))
    {Lu Rv : Signal (Vec (2 * r))}
    (hLu : Aff (addWires (vecInputs (2 * r)) gs) Lu)
    (hRv : Aff (addWires (vecInputs (2 * r)) gs) Rv)
    (hh1_1 : Aff (addWire (addWires (vecInputs (2 * r)) gs) (mul Lu Rv)) h1)
    (pf : SurplusOnePortForm r gs α β)
    (hpq : pf.d1.val / 2 < pf.d2.val / 2)
    (i0 : Fin (r - 1))
    (hd0 : polar h0 (pf.A (vbasis (uL ⟨pf.d1.val / 2, by omega⟩ ⟨pf.d2.val / 2, by omega⟩ hpq i0)))
                    (pf.A (vbasis (uR ⟨pf.d1.val / 2, by omega⟩ ⟨pf.d2.val / 2, by omega⟩ hpq i0))) = false) :
    False := by
  let p : Fin (r + 1) := ⟨pf.d1.val / 2, by omega⟩
  let q : Fin (r + 1) := ⟨pf.d2.val / 2, by omega⟩
  have hpq : p.val < q.val := hpq
  let up := upIdx p q hpq
  let uq := uqIdx p q hpq
  have hup_lt_uq : up.val < uq.val := up_lt_uq hpq
  have hup_ne_uq : up ≠ uq := fun e => by rw [e] at hup_lt_uq; omega
  have huL_up : ∀ j, uL p q hpq j ≠ up := uL_ne_up hpq
  have huR_up : ∀ j, uR p q hpq j ≠ up := uR_ne_up hpq
  have huL_uq : ∀ j, uL p q hpq j ≠ uq := uL_ne_uq hpq
  have huR_uq : ∀ j, uR p q hpq j ≠ uq := uR_ne_uq hpq
  have hLR_i0 : uL p q hpq i0 ≠ uR p q hpq i0 := uL_ne_uR_any hpq i0 i0
  let dp1 : Vec (2 * r) := fun u => if u = up then false else pf.dep1 u
  let dp2 : Vec (2 * r) := fun u => if u = uq then false else pf.dep2 u
  let c1' : Bool := xor pf.const1 (pf.dep1 up)
  let D1 : Vec (2 * r) → Bool := fun t =>
    xor c1' (xor (vdot dp1 t) (blkQ_lt p q hpq (fun j => pf.fbD1 (cgate p q hpq j)) t))
  change polar h0 (pf.A (vbasis (uL p q hpq i0))) (pf.A (vbasis (uR p q hpq i0))) = false at hd0
  obtain ⟨_, _, _, hB_clean, hgStar_clean, hgStar_p, _, hdp1_hi, _⟩ := surplus1_case_lt_basis (by omega) pf hpq
  change ∀ j : Fin (r - 1), (pf.basisRow (uL p q hpq j)).val = 2 * (cgate p q hpq j).val ∧
    (pf.basisRow (uR p q hpq j)).val = 2 * (cgate p q hpq j).val + 1 at hB_clean
  change ∀ j : Fin (r - 1), ∀ t, pf.gStar t (cgate p q hpq j) = (t (uL p q hpq j) && t (uR p q hpq j)) at hgStar_clean
  change ∀ t, pf.gStar t p = (t up && D1 t) at hgStar_p
  change ∀ u : Fin (2 * r), up.val ≤ u.val → dp1 u = false at hdp1_hi
  obtain ⟨hdeg2_E0, hdeg3_E0⟩ := surplus1_case_lt_E0 (by omega) hq0 hh0_eq pf hpq
  obtain ⟨hNq_zero, hγq, hpol_uq_all, _, _, _, _, _⟩ :=
    surplus1_case_lt_structure (by omega) gs cL cR aL aR α β htri hgi hq0 hq1 hnd0 hnd1 hnd01 hh0_eq hLu hRv hh1_1 pf hpq
  change pf.N q = vzero at hNq_zero
  change γ q = true at hγq
  change ∀ u : Fin (2 * r), u ≠ uq → polar h0 (pf.A (vbasis u)) (pf.A (vbasis uq)) = dp2 u at hpol_uq_all
  obtain ⟨_, hd_other, u1, c1, hc1_i0, hNc_span⟩ :=
    surplus1_case_lt_2B_rank1 (by omega) gs cL cR aL aR α β htri hgi hq0 hq1 hnd0 hnd1 hnd01 hh0_eq hLu hRv hh1_1 pf hpq i0 hd0
  change ∀ j : Fin (r - 1), j ≠ i0 → polar h0 (pf.A (vbasis (uL p q hpq j))) (pf.A (vbasis (uR p q hpq j))) = true at hd_other
  change ∀ j : Fin (r - 1), j ≠ i0 → pf.N (cgate p q hpq j) = vscale (c1 j) u1 at hNc_span
  have hA0 : pf.A vzero = vzero := by
    have h := pf.hA_lin vzero vzero; rw [vxor_self] at h
    funext i; have hi := congrFun h i; simp only [vxor] at hi
    cases hm : pf.A vzero i
    · rfl
    · simp [hm] at hi
  have hM0 : pf.M vzero = vzero := by
    have h := pf.hM_lin vzero vzero; rw [vxor_self] at h
    funext i; have hi := congrFun h i; simp only [vxor] at hi
    cases hm : pf.M vzero i
    · rfl
    · simp [hm] at hi
  have hvscale_zero : ∀ b : Bool, vscale b (vzero : Vec (2 * r)) = vzero := fun b => funext fun _ => by simp [vscale, vzero]
  have hΨ_clean : ∀ t, pf.Ψ t =
      vxor (vxor pf.x0 (pf.A t))
        (vxor (vscale (pf.gStar t p) (pf.N p))
          (vxorFin (r - 1) (fun j => vscale (t (uL p q hpq j) && t (uR p q hpq j)) (pf.N (cgate p q hpq j))))) := by
    intro t; rw [pf.hΨ_def t, ← vxor_assoc]; congr 1
    funext i; simp only [vxor, vxorFin]
    rw [xorFin_split_pq (by omega) hpq (fun j => vscale (pf.gStar t j) (pf.N j) i), hNq_zero, hvscale_zero]
    simp only [vzero, Bool.false_xor]
    congr 1; exact xorFin_congr fun j => by rw [hgStar_clean j t]
  -- Codimension-2 subspace `H0' := {s | s up = false ∧ s (uL i0) = false}` (`|H0'| = 2^(2*r - 2)`):
  let fixH0 : Fin (2 * r) → Bool := fun u => decide (u = up)
  let fixH0' : Fin (2 * r) → Bool := fun u => fixH0 u || decide (u = uL p q hpq i0)
  let H0 : LinSub (2 * r) := coordZeroSub fixH0
  let H0' : LinSub (2 * r) := coordZeroSub fixH0'
  have hsum_skip : ∀ (n : Nat) (k0 : Fin n), sumFin n (fun j => if j = k0 then 0 else 1) = n - 1 := by
    intro n k0; cases n with
    | zero => exact k0.elim0
    | succ m =>
      rw [sumFin_split_idx k0]; simp only [↓reduceIte, Nat.zero_add]
      have hc : sumFin m (fun j => if removeIdx k0 j = k0 then 0 else 1) = sumFin m (fun _ => 1) :=
        sumFin_congr fun j => by
          have hne : removeIdx k0 j ≠ k0 := by
            intro e; have hv := congrArg Fin.val e; dsimp only [removeIdx] at hv
            by_cases hj : j.val < k0.val <;> simp [hj] at hv <;> omega
          simp [hne]
      rw [hc, sumFin_const]; omega
  have hH0'_len : H0'.vecs.length = 2 ^ (2 * r - 2) := by
    rw [coordZeroSub_length, countFalse_eq_sumFin, sumFin_split_coords (by omega) hpq]
    have h1 : (if fixH0' up then 0 else 1) = 0 := by simp [fixH0', fixH0]
    have h2 : (if fixH0' uq then 0 else 1) = 1 := by simp [fixH0', fixH0, hup_ne_uq.symm, (huL_uq i0).symm]
    have h3 : sumFin (r - 1) (fun j => (if fixH0' (uL p q hpq j) then 0 else 1) +
        (if fixH0' (uR p q hpq j) then 0 else 1)) = (r - 2) + (r - 1) := by
      rw [sumFin_add]
      have hL : sumFin (r - 1) (fun j => if fixH0' (uL p q hpq j) then 0 else 1) = r - 2 := by
        have hc : sumFin (r - 1) (fun j => if fixH0' (uL p q hpq j) then 0 else 1) =
            sumFin (r - 1) (fun j => if j = i0 then 0 else 1) :=
          sumFin_congr fun j => by
            by_cases hji0 : j = i0
            · subst j; simp [fixH0', fixH0, huL_up i0]
            · have hne : uL p q hpq j ≠ uL p q hpq i0 := fun e => hji0 (uL_inj hpq e)
              simp [fixH0', fixH0, huL_up j, hne, hji0]
        rw [hc, hsum_skip]; omega
      have hR : sumFin (r - 1) (fun j => if fixH0' (uR p q hpq j) then 0 else 1) = r - 1 := by
        have hc : sumFin (r - 1) (fun j => if fixH0' (uR p q hpq j) then 0 else 1) = sumFin (r - 1) (fun _ => 1) :=
          sumFin_congr fun j => by simp [fixH0', fixH0, huR_up j, (uL_ne_uR_any hpq i0 j).symm]
        rw [hc, sumFin_const]; omega
      rw [hL, hR]
    rw [h1, h2, h3]; congr 1; omega
  -- Linear involution `L b2` and linear bijection `A' b2 := pf.A ∘ L b2`!
  have hfb_i0_R : pf.fb (cgate p q hpq i0) (uR p q hpq i0) = false :=
    pf.hfb_tri _ _ (by have hB := (hB_clean i0).2; omega)
  let L : Bool → Vec (2 * r) → Vec (2 * r) := fun b2 s =>
    vxor s (vscale (b2 && s (uR p q hpq i0)) (pf.fb (cgate p q hpq i0)))
  have hL_lin : ∀ b2 x y, L b2 (vxor x y) = vxor (L b2 x) (L b2 y) := fun b2 x y => funext fun i => by
    simp only [L, vxor, vscale]
    cases b2 <;> cases x i <;> cases y i <;> cases x (uR p q hpq i0) <;> cases y (uR p q hpq i0) <;>
      cases pf.fb (cgate p q hpq i0) i <;> rfl
  have hL_inv : ∀ b2 s, L b2 (L b2 s) = s := fun b2 s => funext fun i => by
    simp only [L, vxor, vscale, hfb_i0_R, Bool.and_false, Bool.xor_false]
    cases s i <;> cases (b2 && s (uR p q hpq i0) && pf.fb (cgate p q hpq i0) i) <;> rfl
  let A' : Bool → Vec (2 * r) → Vec (2 * r) := fun b2 s => pf.A (L b2 s)
  have hA'_eq : ∀ b2 s, A' b2 s = vxor (pf.A s) (vscale (b2 && s (uR p q hpq i0)) (pf.N (cgate p q hpq i0))) := fun b2 s => by
    dsimp only [A', L]; rw [pf.hA_lin, lin_vscale pf.A hA0, pf.hN_def]
  have hA'_lin : ∀ b2 x y, A' b2 (vxor x y) = vxor (A' b2 x) (A' b2 y) := fun b2 x y => by
    dsimp only [A']; rw [hL_lin, pf.hA_lin]
  have hA'_zero : ∀ b2, A' b2 vzero = vzero := fun b2 => by
    rw [hA'_eq, hA0]; simp [vzero, vscale_false, vxor_zero_left]
  have hA'_bij : ∀ b2, (∀ x, A' b2 (L b2 (pf.M x)) = x) ∧ (∀ s, L b2 (pf.M (A' b2 s)) = s) := fun b2 =>
    ⟨fun x => by dsimp only [A']; rw [hL_inv, pf.hAM], fun s => by dsimp only [A']; rw [pf.hMA, hL_inv]⟩
  -- Key `B0'` cancellation lemma on `U2'`!
  have hB0'_on_U2 : ∀ (b2 : Bool) (S : Fin (r - 1) → Bool), S i0 = false →
      ∀ (x y : Vec (2 * r)),
        x up = false → x (uL p q hpq i0) = false →
        y up = false → y uq = false → y (uL p q hpq i0) = false → y (uR p q hpq i0) = false →
        vdot dp2 y = false →
        (∀ j : Fin (r - 1), j ≠ i0 → S j = false → y (uL p q hpq j) = false ∧ y (uR p q hpq j) = false) →
        xor (polar h0 (A' b2 x) (A' b2 y)) (polar (blkQ_lt p q hpq S) x y) = false := by
    intro b2 S hSi0 x y hx_up hx_Li0 hy_up hy_uq hy_Li0 hy_Ri0 hy_dp2 hy_S0
    -- First show `polar h0 (Nc i0) (pf.A y) = false`:
    have hy_vec : pf.A y = vxorFin (2 * r) (fun u => pf.A (vscale (y u) (vbasis u))) := by
      rw [← lin_vxorFin pf.A pf.hA_lin hA0, ← vec_eq_vxorFin_vbasis y]
    have hNc_y0 : polar h0 (pf.N (cgate p q hpq i0)) (pf.A y) = false := by
      rw [hy_vec, polar_symm, polar_vxorFin_left hq0, xorFin_split_coords (by omega) hpq,
          hy_up, hy_uq, vscale_false, vscale_false, hA0, polar_zero_left, Bool.false_xor, Bool.false_xor]
      rw [xorFin_congr (g := fun _ => false) fun j => by
        by_cases hji0 : j = i0
        · subst hji0; rw [hy_Li0, hy_Ri0, vscale_false, vscale_false, hA0, polar_zero_left]; rfl
        · rw [lin_vscale pf.A hA0, lin_vscale pf.A hA0, polar_vscale_left, polar_vscale_left,
              polar_symm h0 _ (pf.N _), polar_symm h0 _ (pf.N _),
              (hdeg3_E0 i0 j (Ne.symm hji0)).1, (hdeg3_E0 i0 j (Ne.symm hji0)).2]; simp]
      exact xorFin_zero (r - 1)
    -- Hence `polar h0 (A' b2 x) (A' b2 y) = polar h0 (pf.A x) (pf.A y)`!
    have hA'_eq_pol : polar h0 (A' b2 x) (A' b2 y) = polar h0 (pf.A x) (pf.A y) := by
      rw [hA'_eq, hA'_eq, hy_Ri0, Bool.and_false, vscale_false, vxor_zero_right,
          hq0.polar_linear_left, polar_vscale_left, hNc_y0, Bool.and_false, Bool.xor_false]
    rw [hA'_eq_pol]
    -- Expand `polar h0 (pf.A x) (pf.A y)` using `hy_vec` and `hx_vec`:
    have hx_vec : pf.A x = vxorFin (2 * r) (fun u => pf.A (vscale (x u) (vbasis u))) := by
      rw [← lin_vxorFin pf.A pf.hA_lin hA0, ← vec_eq_vxorFin_vbasis x]
    have hpol_xy : polar h0 (pf.A x) (pf.A y) =
        xorFin (r - 1) (fun j => if j = i0 then false else
          xor (x (uL p q hpq j) && y (uR p q hpq j)) (y (uL p q hpq j) && x (uR p q hpq j))) := by
      rw [hx_vec, polar_vxorFin_left hq0, xorFin_split_coords (by omega) hpq, hx_up, vscale_false, hA0, polar_zero_left, Bool.false_xor]
      -- The `uq` term equals `x uq && vdot dp2 y = false`!
      have huq_term : polar h0 (pf.A (vscale (x uq) (vbasis uq))) (pf.A y) = false := by
        rw [lin_vscale pf.A hA0, polar_vscale_left, hy_vec, polar_symm, polar_vxorFin_left hq0]
        have hsum_dp2 : xorFin (2 * r) (fun u => polar h0 (pf.A (vscale (y u) (vbasis u))) (pf.A (vbasis uq))) = vdot dp2 y := by
          dsimp only [vdot]
          exact xorFin_congr fun u => by
            by_cases huq : u = uq
            · subst huq; rw [hy_uq, vscale_false, hA0, polar_zero_left, Bool.and_false]
            · rw [lin_vscale pf.A hA0, polar_vscale_left, hpol_uq_all u huq, Bool.and_comm]
        rw [hsum_dp2, hy_dp2, Bool.and_false]
      rw [huq_term, Bool.false_xor]
      refine xorFin_congr fun j => ?_
      by_cases hji0 : j = i0
      · subst j; simp only [↓reduceIte, hx_Li0, vscale_false, hA0, polar_zero_left, Bool.false_xor]
        rw [lin_vscale pf.A hA0, polar_vscale_left, hy_vec, polar_symm, polar_vxorFin_left hq0, xorFin_split_coords (by omega) hpq,
            hy_up, hy_uq, vscale_false, vscale_false, hA0, polar_zero_left, Bool.false_xor, Bool.false_xor]
        rw [xorFin_congr (g := fun _ => false) fun k => by
          by_cases hki0 : k = i0
          · subst k; rw [hy_Li0, hy_Ri0, vscale_false, vscale_false, hA0, polar_zero_left]; rfl
          · rw [lin_vscale pf.A hA0, lin_vscale pf.A hA0, polar_vscale_left, polar_vscale_left,
                (hdeg2_E0 k i0 hki0).2.1, (hdeg2_E0 k i0 hki0).2.2.2]; simp]
        rw [xorFin_zero (r - 1), Bool.and_false]
      · simp only [hji0, ↓reduceIte]
        have hL_term : polar h0 (pf.A (vscale (x (uL p q hpq j)) (vbasis (uL p q hpq j)))) (pf.A y) =
            (x (uL p q hpq j) && y (uR p q hpq j)) := by
          rw [lin_vscale pf.A hA0, polar_vscale_left, hy_vec, polar_symm, polar_vxorFin_left hq0, xorFin_split_coords (by omega) hpq,
              hy_up, hy_uq, vscale_false, vscale_false, hA0, polar_zero_left, Bool.false_xor, Bool.false_xor]
          rw [xorFin_single j _ (fun k hkj => by
            rw [lin_vscale pf.A hA0, lin_vscale pf.A hA0, polar_vscale_left, polar_vscale_left,
                (hdeg2_E0 k j hkj).1, (hdeg2_E0 k j hkj).2.2.1]; simp)]
          rw [lin_vscale pf.A hA0, lin_vscale pf.A hA0, polar_vscale_left, polar_vscale_left,
              polar_diag, polar_symm h0 (pf.A (vbasis (uR p q hpq j))), hd_other j hji0]
          simp
        have hR_term : polar h0 (pf.A (vscale (x (uR p q hpq j)) (vbasis (uR p q hpq j)))) (pf.A y) =
            (y (uL p q hpq j) && x (uR p q hpq j)) := by
          rw [lin_vscale pf.A hA0, polar_vscale_left, hy_vec, polar_symm, polar_vxorFin_left hq0, xorFin_split_coords (by omega) hpq,
              hy_up, hy_uq, vscale_false, vscale_false, hA0, polar_zero_left, Bool.false_xor, Bool.false_xor]
          rw [xorFin_single j _ (fun k hkj => by
            rw [lin_vscale pf.A hA0, lin_vscale pf.A hA0, polar_vscale_left, polar_vscale_left,
                (hdeg2_E0 k j hkj).2.1, (hdeg2_E0 k j hkj).2.2.2]; simp)]
          rw [lin_vscale pf.A hA0, lin_vscale pf.A hA0, polar_vscale_left, polar_vscale_left,
              hd_other j hji0, polar_diag]
          simp [Bool.and_comm]
        rw [hL_term, hR_term]
    rw [hpol_xy, blkQ_lt_pol, ← xorFin_xor]
    rw [xorFin_congr (g := fun _ => false) fun j => by
      by_cases hji0 : j = i0
      · subst hji0; simp [hSi0]
      · simp only [hji0, ↓reduceIte]
        cases hSj : S j
        · have hy0 := hy_S0 j hji0 hSj
          rw [hy0.1, hy0.2]; simp
        · simp]
    exact xorFin_zero (r - 1)
  -- **CORE CONTRADICTION ENGINE for any `(h1', a')` with `Sa' q = false`!**
  have hfinal_contra : ∀ (h1' : Vec (2 * r) → Bool),
      IsQuadratic h1' → Nondegenerate h1' → Nondegenerate (plus h0 h1') →
      ∀ (ca : Bool) (aa : Vec (2 * r)) (Sp : Bool) (Sc : Fin (r - 1) → Bool),
      let a' : Vec (2 * r) → Bool := fun x =>
        xor ca (xor (vdot aa x) (xor (Sp && gs p x) (xorFin (r - 1) (fun j => Sc j && gs (cgate p q hpq j) x))))
      ((2 ^ (2 * (2 * r) - 2) : Nat) : Int) ≤
        correlation (allVec (2 * r)) h1' a' * correlation (allVec (2 * r)) h1' a' →
      False := by
    intro h1' hq1' hnd1' hnd01' ca aa Sp Sc a' hlb
    -- Reusable `H0'` kernel bound for ANY `b2 : Bool` and ANY `S` with `S i0 = false`!
    let M : Int := ((2 ^ (2 * r - 2) : Nat) : Int) * ((2 ^ (r + 1) : Nat) : Int)
    have hpeel_b2 : ∀ (b2 : Bool) (d : Nat) (xBase : Vec (2 * r)) (uV : Fin d → Vec (2 * r))
        (qS : Fin d → Vec (2 * r) → Bool) (maskS : Fin d → Fin (r - 1) → Bool)
        (cS : Fin d → Bool) (aS : Fin d → Vec (2 * r)) (cA : Bool) (aA : Vec (2 * r)) (maskA : Fin (r - 1) → Bool),
        (∀ k, maskS k i0 = false) → maskA i0 = false →
        (∀ k s, qS k s = xor (cS k) (xor (vdot (aS k) s) (blkQ_lt p q hpq (maskS k) s))) →
        let F := fun s => xor (h1' (vxor (vxor xBase (A' b2 s)) (vxorFin d (fun k => vscale (qS k s) (uV k)))))
                              (xor cA (xor (vdot aA s) (blkQ_lt p q hpq maskA s)))
        charSum H0'.vecs F * charSum H0'.vecs F ≤ ((4 ^ d : Nat) : Int) * M := by
      intro b2 d xBase uV qS maskS cS aS cA aA maskA hmaskS_i0 hmaskA_i0 hqS F
      let B1' : Vec (2 * r) → Vec (2 * r) → Bool := fun x y => polar h1' (A' b2 x) (A' b2 y)
      let B01' : Vec (2 * r) → Vec (2 * r) → Bool := fun x y => polar (plus h0 h1') (A' b2 x) (A' b2 y)
      have hB1' : IsAltBilin B1' := ⟨fun u1 u2 v => by dsimp only [B1']; rw [hA'_lin, hq1'.polar_linear_left],
        fun u v => polar_symm h1' _ _, fun u => polar_diag h1' _⟩
      have hB01' : IsAltBilin B01' := ⟨fun u1 u2 v => by dsimp only [B01']; rw [hA'_lin, (quad_plus hq0 hq1').polar_linear_left],
        fun u v => polar_symm (plus h0 h1') _ _, fun u => polar_diag (plus h0 h1') _⟩
      -- `|H0'.ker B1'| ≤ 4` and `|H0'.ker B01'| ≤ 4` via 2 calls to `ker_filter_le`!
      have hker_H0'_nd : ∀ (f : Vec (2 * r) → Bool) (hnd : Nondegenerate f)
          (hBf : IsAltBilin (fun x y => polar f (A' b2 x) (A' b2 y))),
          (H0'.ker (fun x y => polar f (A' b2 x) (A' b2 y)) hBf).vecs.length ≤ 4 := by
        intro f hnd hBf
        let W0 := LinSub.all (2 * r)
        let W1 := W0.filterLinear (fun v => v up) (fun _ _ => rfl)
        let W2 := W1.filterLinear (fun v => v (uL p q hpq i0)) (fun _ _ => rfl)
        have hW0_le1 : (W0.ker _ hBf).vecs.length ≤ 1 := by
          have := nodup_length_le (W0.ker _ hBf).nodup (l2 := [vzero]) (fun y hy => by
            have hy' := (W0.mem_ker_iff _ hBf y).mp hy
            have hy0 : y = vzero := Classical.byContradiction fun hne => by
              have hAy_nz : A' b2 y ≠ vzero := fun e => hne (by
                have h := congrArg (fun x => L b2 (pf.M x)) e
                rw [(hA'_bij b2).2 y, hM0] at h; simpa [L, vzero, vscale_false, vxor_zero_left] using h)
              obtain ⟨w, hw⟩ := hnd (A' b2 y) hAy_nz
              have h0 := hy'.2 (L b2 (pf.M w)) (mem_allVec _ _)
              rw [(hA'_bij b2).1 w] at h0; rw [h0] at hw; cases hw
            subst hy0; exact .head _)
          simpa using this
        have hW1_le2 : (W1.ker _ hBf).vecs.length ≤ 2 := by
          have hf := W0.ker_filter_le (fun v => v up) (fun _ _ => rfl) _ hBf
          dsimp only [W1]; omega
        have hW2_le4 : (W2.ker _ hBf).vecs.length ≤ 4 := by
          have hf := W1.ker_filter_le (fun v => v (uL p q hpq i0)) (fun _ _ => rfl) _ hBf
          dsimp only [W2]; omega
        have hmem_eq : ∀ v : Vec (2 * r), v ∈ H0'.vecs ↔ v ∈ W2.vecs := by
          intro v; constructor
          · intro hv
            have hv' := (mem_coordZeroSub_iff fixH0' v).mp hv
            have h1 : v up = false := hv' up (by simp [fixH0', fixH0])
            have h2 : v (uL p q hpq i0) = false := hv' (uL p q hpq i0) (by simp [fixH0'])
            exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_allVec _ v, by simp [h1]⟩, by simp [h2]⟩
          · intro hv
            have h2 := List.mem_filter.mp hv
            have h1 := List.mem_filter.mp h2.1
            have hv_up : v up = false := by simpa using h1.2
            have hv_Li0 : v (uL p q hpq i0) = false := by simpa using h2.2
            refine (mem_coordZeroSub_iff fixH0' v).mpr fun u hu => ?_
            simp only [fixH0', fixH0, Bool.or_eq_true, decide_eq_true_eq] at hu
            rcases hu with rfl | rfl
            · exact hv_up
            · exact hv_Li0
        have hlen_le : (H0'.ker _ hBf).vecs.length ≤ (W2.ker _ hBf).vecs.length :=
          nodup_length_le (H0'.ker _ hBf).nodup fun y hy => by
            have hy' := (H0'.mem_ker_iff _ hBf y).mp hy
            exact (W2.mem_ker_iff _ hBf y).mpr ⟨(hmem_eq y).mp hy'.1, fun x hx => hy'.2 x ((hmem_eq x).mpr hx)⟩
        omega
      -- Peel `d` shift vectors on `H0'`:
      obtain ⟨cP, αP, βP, hpeel⟩ := peel_quad_shift H0'.vecs hq1' (fun s => vxor xBase (A' b2 s)) d uV qS
        (fun s => xor cA (xor (vdot aA s) (blkQ_lt p q hpq maskA s)))
      dsimp only at hpeel
      let R : Vec (2 * r) → Bool := fun s =>
        xor (h1' (vxor xBase (A' b2 s)))
            (xor (xor cA (xor (vdot aA s) (blkQ_lt p q hpq maskA s)))
                 (xor cP (xor (xorFin d (fun k => αP k && qS k s))
                              (xorFin d (fun k => βP k && polar h1' (vxor xBase (A' b2 s)) (uV k))))))
      let S_tot : Fin (r - 1) → Bool := fun j => xor (maskA j) (xorFin d (fun k => αP k && maskS k j))
      have hStot_i0 : S_tot i0 = false := by
        dsimp only [S_tot]; rw [hmaskA_i0, Bool.false_xor]
        rw [xorFin_congr (g := fun _ => false) fun k => by rw [hmaskS_i0 k, Bool.and_false]]
        exact xorFin_zero d
      have hR_split : ∃ (cL' : Bool) (aL' : Vec (2 * r)),
          R = plus (fun s => h1' (vxor xBase (A' b2 s))) (plus (fun s => xor cL' (vdot aL' s)) (blkQ_lt p q hpq S_tot)) := by
        let cL' : Bool := xor cA (xor cP (xor (xorFin d (fun k => αP k && cS k)) (xorFin d (fun k => βP k && polar h1' xBase (uV k)))))
        let aL' : Vec (2 * r) := fun i =>
          xor (aA i) (xor (xorFin d (fun k => αP k && aS k i)) (xorFin d (fun k => βP k && polar h1' (A' b2 (vbasis i)) (uV k))))
        refine ⟨cL', aL', funext fun s => ?_⟩
        dsimp only [R, plus, cL', aL', S_tot]
        have hα_s : xorFin d (fun k => αP k && qS k s) =
            xor (xorFin d (fun k => αP k && cS k))
              (xor (xorFin d (fun k => αP k && vdot (aS k) s))
                   (xorFin d (fun k => αP k && blkQ_lt p q hpq (maskS k) s))) := by
          rw [← xorFin_xor, ← xorFin_xor]
          exact xorFin_congr fun k => by
            rw [hqS k s]; cases αP k <;> cases cS k <;> cases vdot (aS k) s <;> cases blkQ_lt p q hpq (maskS k) s <;> rfl
        have hα_blk : xorFin d (fun k => αP k && blkQ_lt p q hpq (maskS k) s) =
            blkQ_lt p q hpq (fun j => xorFin d (fun k => αP k && maskS k j)) s := by
          dsimp only [blkQ_lt]
          have h1 : xorFin d (fun k => αP k && xorFin (r - 1) (fun j => maskS k j && (s (uL p q hpq j) && s (uR p q hpq j)))) =
              xorFin d (fun k => xorFin (r - 1) (fun j => (αP k && maskS k j) && (s (uL p q hpq j) && s (uR p q hpq j)))) :=
            xorFin_congr fun k => by
              rw [← xorFin_and_left]
              exact xorFin_congr fun j => by cases αP k <;> cases maskS k j <;> cases (s (uL p q hpq j) && s (uR p q hpq j)) <;> rfl
          rw [h1, xorFin_comm]
          exact xorFin_congr fun j => by
            rw [Bool.and_comm (xorFin d _), ← xorFin_and_left]
            exact xorFin_congr fun k => Bool.and_comm _ _
        have hβ_s : xorFin d (fun k => βP k && polar h1' (vxor xBase (A' b2 s)) (uV k)) =
            xor (xorFin d (fun k => βP k && polar h1' xBase (uV k)))
                (xorFin d (fun k => βP k && polar h1' (A' b2 s) (uV k))) := by
          rw [← xorFin_xor]
          exact xorFin_congr fun k => by
            rw [hq1'.polar_linear_left]
            cases βP k <;> cases polar h1' xBase (uV k) <;> cases polar h1' (A' b2 s) (uV k) <;> rfl
        have hlin_s : vdot (fun i => xor (aA i) (xor (xorFin d (fun k => αP k && aS k i))
              (xorFin d (fun k => βP k && polar h1' (A' b2 (vbasis i)) (uV k))))) s =
            xor (vdot aA s) (xor (xorFin d (fun k => αP k && vdot (aS k) s))
                                 (xorFin d (fun k => βP k && polar h1' (A' b2 s) (uV k)))) := by
          have hv1 : xorFin d (fun k => αP k && vdot (aS k) s) =
              vdot (fun i => xorFin d (fun k => αP k && aS k i)) s := by
            dsimp only [vdot]
            have h1 : xorFin d (fun k => αP k && xorFin (2 * r) (fun i => aS k i && s i)) =
                xorFin d (fun k => xorFin (2 * r) (fun i => (αP k && aS k i) && s i)) :=
              xorFin_congr fun k => by
                rw [← xorFin_and_left]
                exact xorFin_congr fun i => by cases αP k <;> cases aS k i <;> cases s i <;> rfl
            rw [h1, xorFin_comm]
            exact xorFin_congr fun i => by
              rw [Bool.and_comm (xorFin d _), ← xorFin_and_left]
              exact xorFin_congr fun k => Bool.and_comm _ _
          have hv2 : xorFin d (fun k => βP k && polar h1' (A' b2 s) (uV k)) =
              vdot (fun i => xorFin d (fun k => βP k && polar h1' (A' b2 (vbasis i)) (uV k))) s := by
            have hs_eq : A' b2 s = vxorFin (2 * r) (fun i => A' b2 (vscale (s i) (vbasis i))) := by
              rw [← lin_vxorFin (A' b2) (hA'_lin b2) (hA'_zero b2), ← vec_eq_vxorFin_vbasis s]
            rw [hs_eq]
            have h1 : xorFin d (fun k => βP k && polar h1' (vxorFin (2 * r) (fun i => A' b2 (vscale (s i) (vbasis i)))) (uV k)) =
                xorFin d (fun k => xorFin (2 * r) (fun i => (βP k && polar h1' (A' b2 (vbasis i)) (uV k)) && s i)) :=
              xorFin_congr fun k => by
                rw [polar_vxorFin_left hq1', ← xorFin_and_left]
                exact xorFin_congr fun i => by
                  rw [lin_vscale (A' b2) (hA'_zero b2), polar_vscale_left]
                  cases βP k <;> cases s i <;> cases polar h1' (A' b2 (vbasis i)) (uV k) <;> rfl
            rw [h1, xorFin_comm]; dsimp only [vdot]
            exact xorFin_congr fun i => by
              rw [Bool.and_comm (xorFin d _), ← xorFin_and_left]
              exact xorFin_congr fun k => Bool.and_comm _ _
          rw [hv1, hv2, ← vdot_xor_left, ← vdot_xor_left]; rfl
        have hblk_comb : xor (blkQ_lt p q hpq maskA s) (blkQ_lt p q hpq (fun j => xorFin d (fun k => αP k && maskS k j)) s) =
            blkQ_lt p q hpq (fun j => xor (maskA j) (xorFin d (fun k => αP k && maskS k j))) s := by
          dsimp only [blkQ_lt]; rw [← xorFin_xor]
          exact xorFin_congr fun j => by
            cases maskA j <;> cases xorFin d (fun k => αP k && maskS k j) <;> cases (s (uL p q hpq j) && s (uR p q hpq j)) <;> rfl
        rw [hα_s, hα_blk, hβ_s, hlin_s, ← hblk_comb]
        congr 1
        generalize cA = v1; generalize cP = v2; generalize xorFin d (fun k => αP k && cS k) = v3
        generalize xorFin d (fun k => βP k && polar h1' xBase (uV k)) = v4
        generalize vdot aA s = v5; generalize xorFin d (fun k => αP k && vdot (aS k) s) = v6
        generalize xorFin d (fun k => βP k && polar h1' (A' b2 s) (uV k)) = v7
        generalize blkQ_lt p q hpq maskA s = v8; generalize blkQ_lt p q hpq (fun j => xorFin d (fun k => αP k && maskS k j)) s = v9
        have h2 : xor (xor v3 (xor v6 v9)) (xor v4 v7) = xor (xor v3 v4) (xor (xor v6 v7) v9) := by
          cases v3 <;> cases v4 <;> cases v6 <;> cases v7 <;> cases v9 <;> rfl
        rw [h2]
        generalize xor v3 v4 = w1; generalize xor v6 v7 = w2
        cases v1 <;> cases v2 <;> cases v5 <;> cases v8 <;> cases v9 <;> cases w1 <;> cases w2 <;> rfl
      obtain ⟨cL', aL', hR_eq⟩ := hR_split
      have hq_h1A : IsQuadratic (fun s => h1' (vxor xBase (A' b2 s))) := ⟨fun x1 x2 y => by
        have hp : ∀ x y, polar (fun s => h1' (vxor xBase (A' b2 s))) x y = B1' x y := fun x y => by
          have h := quad_2deriv hq1' xBase (A' b2 x) (A' b2 y)
          simpa only [polar, B1', hA'_lin b2, hA'_zero b2, vxor_zero_right] using h
        rw [hp, hp, hp, hB1'.linear_left]⟩
      have hqR : IsQuadratic R := by rw [hR_eq]; exact quad_plus hq_h1A (quad_plus (quad_affine cL' aL') (blkQ_lt_quad p q hpq S_tot))
      have hpol_R : ∀ x y, polar R x y = xor (B1' x y) (polar (blkQ_lt p q hpq S_tot) x y) := fun x y => by
        have hp1 : polar (fun s => h1' (vxor xBase (A' b2 s))) x y = B1' x y := by
          have h := quad_2deriv hq1' xBase (A' b2 x) (A' b2 y)
          simpa only [polar, B1', hA'_lin b2, hA'_zero b2, vxor_zero_right] using h
        rw [hR_eq, polar_plus, polar_plus, polar_affine, Bool.false_xor, hp1]
      -- Bound `K := |H0'.ker (polar R)| ≤ 2^(r + 1)` via `H0'.ker_subadd` + `H0'.ker_even_codim`!
      let Ba : Vec (2 * r) → Vec (2 * r) → Bool := polar (blkQ_lt p q hpq S_tot)
      let B0a' : Vec (2 * r) → Vec (2 * r) → Bool := fun x y => xor (polar h0 (A' b2 x) (A' b2 y)) (Ba x y)
      have hBa : IsAltBilin Ba := polar_isAltBilin (blkQ_lt_quad p q hpq S_tot)
      have hB0a' : IsAltBilin B0a' := ⟨fun u1 u2 v => by
          dsimp only [B0a']; rw [hA'_lin, hq0.polar_linear_left, hBa.linear_left]
          cases polar h0 (A' b2 u1) (A' b2 v) <;> cases polar h0 (A' b2 u2) (A' b2 v) <;>
            cases Ba u1 v <;> cases Ba u2 v <;> rfl,
        fun u v => by dsimp only [B0a']; rw [polar_symm, hBa.symm],
        fun u => by dsimp only [B0a']; rw [polar_diag, hBa.diag]; rfl⟩
      let S0_mask : Fin (r - 1) → Bool := fun j => if j = i0 then true else S_tot j
      let S1_mask : Fin (r - 1) → Bool := fun j => if j = i0 then true else !S_tot j
      have hc01_sum : countFalse (r - 1) S0_mask + countFalse (r - 1) S1_mask = r - 2 := by
        rw [countFalse_eq_sumFin, countFalse_eq_sumFin, ← sumFin_add]
        have hc : sumFin (r - 1) (fun j => (if S0_mask j then 0 else 1) + (if S1_mask j then 0 else 1)) =
            sumFin (r - 1) (fun j => if j = i0 then 0 else 1) :=
          sumFin_congr fun j => by
            dsimp only [S0_mask, S1_mask]
            by_cases hji0 : j = i0
            · simp [hji0]
            · simp only [hji0, ↓reduceIte]; cases S_tot j <;> rfl
        rw [hc, hsum_skip]; omega
      -- `U1 ⊆ H0'.ker Ba` with `|U1| = 4 * 4^(countFalse (r - 1) S0_mask)`:
      have hker_Ba : 4 * 4 ^ countFalse (r - 1) S0_mask ≤ (H0'.ker Ba hBa).vecs.length := by
        let fix1 : Fin (2 * r) → Bool := fun u =>
          if u = up then true
          else if u = uq then false
          else if u = uL p q hpq i0 then true
          else if u = uR p q hpq i0 then false
          else !allFin (r - 1) (fun j => !((decide (u = uL p q hpq j) || decide (u = uR p q hpq j)) && S0_mask j))
        let U1 := coordZeroSub fix1
        have hfix1_up : fix1 up = true := by simp [fix1]
        have hfix1_uq : fix1 uq = false := by simp [fix1, hup_ne_uq.symm]
        have hfix1_Li0 : fix1 (uL p q hpq i0) = true := by simp [fix1, huL_up i0, huL_uq i0]
        have hfix1_Ri0 : fix1 (uR p q hpq i0) = false := by simp [fix1, huR_up i0, huR_uq i0, hLR_i0.symm]
        have hfix1_other : ∀ j : Fin (r - 1), j ≠ i0 → fix1 (uL p q hpq j) = S0_mask j ∧ fix1 (uR p q hpq j) = S0_mask j := by
          intro j hji0
          have h1 : uL p q hpq j ≠ uL p q hpq i0 := fun e => hji0 (uL_inj hpq e)
          have h2 : uR p q hpq j ≠ uR p q hpq i0 := fun e => hji0 (uR_inj hpq e)
          constructor
          · dsimp only [fix1]; simp only [huL_up j, huL_uq j, h1, uL_ne_uR_any hpq j i0, ↓reduceIte]
            cases hSj : S0_mask j
            · have hall : allFin (r - 1) (fun i => !((decide (uL p q hpq j = uL p q hpq i) || decide (uL p q hpq j = uR p q hpq i)) && S0_mask i)) = true :=
                allFin_true_iff.mpr fun i => by
                  by_cases hij : i = j
                  · subst hij; simp [hSj]
                  · have hn1 : uL p q hpq j ≠ uL p q hpq i := fun e => hij (uL_inj hpq e).symm
                    simp [hn1, uL_ne_uR_any hpq j i]
              rw [hall]; rfl
            · have hno : allFin (r - 1) (fun i => !((decide (uL p q hpq j = uL p q hpq i) || decide (uL p q hpq j = uR p q hpq i)) && S0_mask i)) = false :=
                Bool.eq_false_iff.mpr fun hall => by have := allFin_true_iff.mp hall j; simp [hSj] at this
              rw [hno]; rfl
          · dsimp only [fix1]; simp only [huR_up j, huR_uq j, (uL_ne_uR_any hpq i0 j).symm, h2, ↓reduceIte]
            cases hSj : S0_mask j
            · have hall : allFin (r - 1) (fun i => !((decide (uR p q hpq j = uL p q hpq i) || decide (uR p q hpq j = uR p q hpq i)) && S0_mask i)) = true :=
                allFin_true_iff.mpr fun i => by
                  by_cases hij : i = j
                  · subst hij; simp [hSj]
                  · have hn2 : uR p q hpq j ≠ uR p q hpq i := fun e => hij (uR_inj hpq e).symm
                    simp [hn2, (uL_ne_uR_any hpq i j).symm]
              rw [hall]; rfl
            · have hno : allFin (r - 1) (fun i => !((decide (uR p q hpq j = uL p q hpq i) || decide (uR p q hpq j = uR p q hpq i)) && S0_mask i)) = false :=
                Bool.eq_false_iff.mpr fun hall => by have := allFin_true_iff.mp hall j; simp [hSj] at this
              rw [hno]; rfl
        have hU1_len : U1.vecs.length = 4 * 4 ^ countFalse (r - 1) S0_mask := by
          rw [coordZeroSub_length, countFalse_eq_sumFin, sumFin_split_coords (by omega) hpq, hfix1_up, hfix1_uq]
          simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add]
          have hsum : sumFin (r - 1) (fun j => (if fix1 (uL p q hpq j) then 0 else 1) + (if fix1 (uR p q hpq j) then 0 else 1)) =
              1 + 2 * countFalse (r - 1) S0_mask := by
            rw [countFalse_eq_sumFin]
            have hadd : sumFin (r - 1) (fun j => (if fix1 (uL p q hpq j) then 0 else 1) + (if fix1 (uR p q hpq j) then 0 else 1)) =
                sumFin (r - 1) (fun j => (if j = i0 then 1 else 0) + ((if S0_mask j then 0 else 1) + (if S0_mask j then 0 else 1))) :=
              sumFin_congr fun j => by
                by_cases hji0 : j = i0
                · subst hji0; rw [hfix1_Li0, hfix1_Ri0]; simp [S0_mask]
                · rw [(hfix1_other j hji0).1, (hfix1_other j hji0).2]; simp [hji0]
            have h1 : sumFin (r - 1) (fun j => if j = i0 then 1 else 0) = 1 := by
              have hc : sumFin (r - 1) (fun j => (if j = i0 then 1 else 0) + (if j = i0 then 0 else 1)) = sumFin (r - 1) (fun _ => 1) :=
                sumFin_congr fun j => by by_cases h : j = i0 <;> simp [h]
              rw [sumFin_add, hsum_skip, sumFin_const] at hc; omega
            rw [hadd, sumFin_add, sumFin_add, h1]; omega
          rw [hsum]
          have hexp : 1 + (1 + 2 * countFalse (r - 1) S0_mask) = 2 + 2 * countFalse (r - 1) S0_mask := by omega
          rw [hexp, Nat.pow_add, Nat.pow_mul]
        rw [← hU1_len]
        refine nodup_length_le U1.nodup fun y hy => ?_
        have hy' := (mem_coordZeroSub_iff fix1 y).mp hy
        refine (H0'.mem_ker_iff Ba hBa y).mpr ⟨(mem_coordZeroSub_iff fixH0' y).mpr fun u hu => by
          simp only [fixH0', fixH0, Bool.or_eq_true, decide_eq_true_eq] at hu
          rcases hu with rfl | rfl
          · exact hy' up hfix1_up
          · exact hy' (uL p q hpq i0) hfix1_Li0, fun x _ => ?_⟩
        dsimp only [Ba]; rw [blkQ_lt_pol]
        rw [xorFin_congr (g := fun _ => false) fun j => by
          by_cases hji0 : j = i0
          · subst hji0; simp [hStot_i0]
          · cases hSj : S_tot j
            · rfl
            · have hS0t : S0_mask j = true := by simp [S0_mask, hji0, hSj]
              have hL0 := hy' (uL p q hpq j) (by rw [(hfix1_other j hji0).1, hS0t])
              have hR0 := hy' (uR p q hpq j) (by rw [(hfix1_other j hji0).2, hS0t])
              rw [hL0, hR0]; simp]
        exact xorFin_zero (r - 1)
      -- `4^(countFalse (r - 1) S1_mask) ≤ 2 * |H0'.ker B0a'|`:
      have hker_B0a' : 4 ^ countFalse (r - 1) S1_mask ≤ 2 * (H0'.ker B0a' hB0a').vecs.length := by
        let fix2 : Fin (2 * r) → Bool := fun u =>
          if u = up then true
          else if u = uq then true
          else if u = uL p q hpq i0 then true
          else if u = uR p q hpq i0 then true
          else !allFin (r - 1) (fun j => !((decide (u = uL p q hpq j) || decide (u = uR p q hpq j)) && S1_mask j))
        let U2 := coordZeroSub fix2
        have hfix2_up : fix2 up = true := by simp [fix2]
        have hfix2_uq : fix2 uq = true := by simp [fix2, hup_ne_uq.symm]
        have hfix2_Li0 : fix2 (uL p q hpq i0) = true := by simp [fix2, huL_up i0, huL_uq i0]
        have hfix2_Ri0 : fix2 (uR p q hpq i0) = true := by simp [fix2, huR_up i0, huR_uq i0, hLR_i0.symm]
        have hfix2_other : ∀ j : Fin (r - 1), j ≠ i0 → fix2 (uL p q hpq j) = S1_mask j ∧ fix2 (uR p q hpq j) = S1_mask j := by
          intro j hji0
          have h1 : uL p q hpq j ≠ uL p q hpq i0 := fun e => hji0 (uL_inj hpq e)
          have h2 : uR p q hpq j ≠ uR p q hpq i0 := fun e => hji0 (uR_inj hpq e)
          constructor
          · dsimp only [fix2]; simp only [huL_up j, huL_uq j, h1, uL_ne_uR_any hpq j i0, ↓reduceIte]
            cases hSj : S1_mask j
            · have hall : allFin (r - 1) (fun i => !((decide (uL p q hpq j = uL p q hpq i) || decide (uL p q hpq j = uR p q hpq i)) && S1_mask i)) = true :=
                allFin_true_iff.mpr fun i => by
                  by_cases hij : i = j
                  · subst hij; simp [hSj]
                  · have hn1 : uL p q hpq j ≠ uL p q hpq i := fun e => hij (uL_inj hpq e).symm
                    simp [hn1, uL_ne_uR_any hpq j i]
              rw [hall]; rfl
            · have hno : allFin (r - 1) (fun i => !((decide (uL p q hpq j = uL p q hpq i) || decide (uL p q hpq j = uR p q hpq i)) && S1_mask i)) = false :=
                Bool.eq_false_iff.mpr fun hall => by have := allFin_true_iff.mp hall j; simp [hSj] at this
              rw [hno]; rfl
          · dsimp only [fix2]; simp only [huR_up j, huR_uq j, (uL_ne_uR_any hpq i0 j).symm, h2, ↓reduceIte]
            cases hSj : S1_mask j
            · have hall : allFin (r - 1) (fun i => !((decide (uR p q hpq j = uL p q hpq i) || decide (uR p q hpq j = uR p q hpq i)) && S1_mask i)) = true :=
                allFin_true_iff.mpr fun i => by
                  by_cases hij : i = j
                  · subst hij; simp [hSj]
                  · have hn2 : uR p q hpq j ≠ uR p q hpq i := fun e => hij (uR_inj hpq e).symm
                    simp [hn2, (uL_ne_uR_any hpq i j).symm]
              rw [hall]; rfl
            · have hno : allFin (r - 1) (fun i => !((decide (uR p q hpq j = uL p q hpq i) || decide (uR p q hpq j = uR p q hpq i)) && S1_mask i)) = false :=
                Bool.eq_false_iff.mpr fun hall => by have := allFin_true_iff.mp hall j; simp [hSj] at this
              rw [hno]; rfl
        have hU2_len : U2.vecs.length = 4 ^ countFalse (r - 1) S1_mask := by
          rw [coordZeroSub_length, countFalse_eq_sumFin, sumFin_split_coords (by omega) hpq, hfix2_up, hfix2_uq]
          simp only [↓reduceIte, Nat.zero_add]
          have hsum : sumFin (r - 1) (fun j => (if fix2 (uL p q hpq j) then 0 else 1) + (if fix2 (uR p q hpq j) then 0 else 1)) =
              2 * countFalse (r - 1) S1_mask := by
            rw [countFalse_eq_sumFin]
            have hc : sumFin (r - 1) (fun j => (if fix2 (uL p q hpq j) then 0 else 1) + (if fix2 (uR p q hpq j) then 0 else 1)) =
                sumFin (r - 1) (fun j => (if S1_mask j then 0 else 1) + (if S1_mask j then 0 else 1)) :=
              sumFin_congr fun j => by
                by_cases hji0 : j = i0
                · subst hji0; rw [hfix2_Li0, hfix2_Ri0]; simp [S1_mask]
                · rw [(hfix2_other j hji0).1, (hfix2_other j hji0).2]
            rw [hc, sumFin_add]; omega
          rw [hsum, Nat.pow_mul]
        let U2' := U2.filterLinear (vdot dp2) (vdot_xor_right dp2)
        have hU2'_ge := U2.filterLinear_length_ge (vdot dp2) (vdot_xor_right dp2)
        have hU2'_sub : U2'.vecs.length ≤ (H0'.ker B0a' hB0a').vecs.length := by
          refine nodup_length_le U2'.nodup fun y hy => ?_
          have hyf := List.mem_filter.mp hy
          have hy' := (mem_coordZeroSub_iff fix2 y).mp hyf.1
          have hdp2_0 : vdot dp2 y = false := by simpa using hyf.2
          have hy_up : y up = false := hy' up hfix2_up
          have hy_uq : y uq = false := hy' uq hfix2_uq
          have hy_Li0 : y (uL p q hpq i0) = false := hy' (uL p q hpq i0) hfix2_Li0
          have hy_Ri0 : y (uR p q hpq i0) = false := hy' (uR p q hpq i0) hfix2_Ri0
          refine (H0'.mem_ker_iff B0a' hB0a' y).mpr ⟨(mem_coordZeroSub_iff fixH0' y).mpr fun u hu => by
            simp only [fixH0', fixH0, Bool.or_eq_true, decide_eq_true_eq] at hu
            rcases hu with rfl | rfl
            · exact hy_up
            · exact hy_Li0, fun x hx => ?_⟩
          have hx' := (mem_coordZeroSub_iff fixH0' x).mp hx
          have hx_up : x up = false := hx' up (by simp [fixH0', fixH0])
          have hx_Li0 : x (uL p q hpq i0) = false := hx' (uL p q hpq i0) (by simp [fixH0'])
          exact hB0'_on_U2 b2 S_tot hStot_i0 x y hx_up hx_Li0 hy_up hy_uq hy_Li0 hy_Ri0 hdp2_0 fun j hji0 hSj =>
            ⟨hy' (uL p q hpq j) (by rw [(hfix2_other j hji0).1]; simp [S1_mask, hji0, hSj]),
             hy' (uR p q hpq j) (by rw [(hfix2_other j hji0).2]; simp [S1_mask, hji0, hSj])⟩
        dsimp only [U2'] at hU2'_ge hU2'_sub; omega
      -- Combine via `H0'.ker_subadd` + `H0'.ker_even_codim` → `K ≤ 2^(r + 1)`!
      let K := (H0'.ker (polar R) (polar_isAltBilin hqR)).vecs.length
      have hsub1 : K * (H0'.ker Ba hBa).vecs.length ≤ H0'.vecs.length * (H0'.ker B1' hB1').vecs.length :=
        H0'.ker_subadd B1' (polar R) Ba hB1' (polar_isAltBilin hqR) hBa (fun x _ y _ => by
          rw [hpol_R x y]; dsimp only [B1', Ba]
          cases polar h1' (A' b2 x) (A' b2 y) <;> cases polar (blkQ_lt p q hpq S_tot) x y <;> rfl)
      have hsub2 : K * (H0'.ker B0a' hB0a').vecs.length ≤ H0'.vecs.length * (H0'.ker B01' hB01').vecs.length :=
        H0'.ker_subadd B01' (polar R) B0a' hB01' (polar_isAltBilin hqR) hB0a' (fun x _ y _ => by
          rw [hpol_R x y]; dsimp only [B01', B0a', B1', Ba]; rw [polar_plus]
          cases polar h0 (A' b2 x) (A' b2 y) <;> cases polar h1' (A' b2 x) (A' b2 y) <;> cases polar (blkQ_lt p q hpq S_tot) x y <;> rfl)
      have hB1_le : (H0'.ker B1' hB1').vecs.length ≤ 4 := hker_H0'_nd h1' hnd1' hB1'
      have hB01_le : (H0'.ker B01' hB01').vecs.length ≤ 4 := hker_H0'_nd (plus h0 h1') hnd01' hB01'
      have hK1 : K * (4 * 4 ^ countFalse (r - 1) S0_mask) ≤ 2 ^ (2 * r - 2) * 4 :=
        Nat.le_trans (Nat.mul_le_mul_left K hker_Ba) (by rw [hH0'_len] at hsub1; exact Nat.le_trans hsub1 (Nat.mul_le_mul_left _ hB1_le))
      have hK1' : K * 4 ^ countFalse (r - 1) S0_mask ≤ 2 ^ (2 * r - 2) := by
        have hre : K * (4 * 4 ^ countFalse (r - 1) S0_mask) = K * 4 ^ countFalse (r - 1) S0_mask * 4 := by ac_rfl
        rw [hre] at hK1; exact Nat.le_of_mul_le_mul_right hK1 (by omega)
      have hK2 : K * 4 ^ countFalse (r - 1) S1_mask ≤ 2 * (2 ^ (2 * r - 2) * 4) := by
        have hm := Nat.mul_le_mul_left K hker_B0a'
        have hre : K * (2 * (H0'.ker B0a' hB0a').vecs.length) = 2 * (K * (H0'.ker B0a' hB0a').vecs.length) := by ac_rfl
        rw [hre] at hm; rw [hH0'_len] at hsub2
        exact Nat.le_trans hm (Nat.mul_le_mul_left 2 (Nat.le_trans hsub2 (Nat.mul_le_mul_left _ hB01_le)))
      have hK_sq : K * K ≤ 2 ^ (2 * r + 3) := by
        have hmul := Nat.mul_le_mul hK1' hK2
        have hpow : 4 ^ countFalse (r - 1) S0_mask * 4 ^ countFalse (r - 1) S1_mask = 2 ^ (2 * (r - 2)) := by
          rw [← Nat.pow_add, hc01_sum]; have h4 : (4 : Nat) = 2 ^ 2 := rfl; rw [h4, ← Nat.pow_mul]
        have hre1 : K * 4 ^ countFalse (r - 1) S0_mask * (K * 4 ^ countFalse (r - 1) S1_mask) =
            K * K * 2 ^ (2 * (r - 2)) := by rw [← hpow]; ac_rfl
        have hre2 : 2 ^ (2 * r - 2) * (2 * (2 ^ (2 * r - 2) * 4)) = 2 ^ (2 * r + 3) * 2 ^ (2 * (r - 2)) := by
          have hl : 2 ^ (2 * r - 2) * (2 * (2 ^ (2 * r - 2) * 4)) = 2 ^ 3 * (2 ^ (2 * r - 2) * 2 ^ (2 * r - 2)) := by
            have h8 : (2 ^ 3 : Nat) = 2 * 4 := rfl
            rw [h8]; ac_rfl
          rw [hl, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        rw [hre1, hre2] at hmul
        exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
      have hK_le : K ≤ 2 ^ (r + 1) := by
        obtain ⟨k, hk⟩ := H0'.ker_even_codim (polar R) (polar_isAltBilin hqR)
        rw [hH0'_len] at hk
        have h4k : 4 ^ k = 2 ^ (2 * k) := by have h4 : (4 : Nat) = 2 ^ 2 := rfl; rw [h4, ← Nat.pow_mul]
        rw [h4k] at hk
        by_cases hge : r - 3 ≤ 2 * k
        · have hle1 : 2 ^ (r - 3) * K ≤ 2 ^ (2 * r - 2) := by
            rw [hk]; exact Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by omega) hge)
          have hfac : 2 ^ (2 * r - 2) = 2 ^ (r - 3) * 2 ^ (r + 1) := by rw [← Nat.pow_add]; congr 1; omega
          rw [hfac] at hle1; exact Nat.le_of_mul_le_mul_left hle1 (Nat.pow_pos (by omega))
        · exfalso
          have hle2 : 2 * k ≤ r - 4 := by omega
          have hge1 : 2 ^ (2 * r - 2) ≤ 2 ^ (r - 4) * K := by
            rw [hk]; exact Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by omega) hle2)
          have hfac : 2 ^ (2 * r - 2) = 2 ^ (r - 4) * 2 ^ (r + 2) := by rw [← Nat.pow_add]; congr 1; omega
          rw [hfac] at hge1
          have hK_ge : 2 ^ (r + 2) ≤ K := Nat.le_of_mul_le_mul_left hge1 (Nat.pow_pos (by omega))
          have hK2_ge : 2 ^ (2 * r + 4) ≤ K * K := by
            have h1 := Nat.mul_le_mul hK_ge hK_ge
            have h2 : 2 ^ (r + 2) * 2 ^ (r + 2) = 2 ^ (2 * r + 4) := by rw [← Nat.pow_add]; congr 1; omega
            omega
          have hlt : 2 ^ (2 * r + 3) < 2 ^ (2 * r + 4) := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
      have hgs := H0'.gauss_sum_sq_le vzero hqR
      have hR0 : charSum H0'.vecs (fun x => R (vxor vzero x)) = charSum H0'.vecs R :=
        charSum_congr _ fun x => by rw [vxor_zero_left]
      rw [hR0, hH0'_len] at hgs
      have hR_le : charSum H0'.vecs R * charSum H0'.vecs R ≤ M := by
        have hm := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hK_le) (Int.natCast_nonneg (2 ^ (2 * r - 2)))
        dsimp only [K] at hm
        dsimp only [M]; omega
      have hm := Int.mul_le_mul_of_nonneg_left hR_le (Int.natCast_nonneg (4 ^ d))
      change charSum H0'.vecs F * charSum H0'.vecs F ≤ ((4 ^ d : Nat) : Int) * (charSum H0'.vecs R * charSum H0'.vecs R) at hpeel
      omega
    -- Split `correlation (allVec (2 * r)) h1' a'` into 4 cosets `(b1, b2)` over `H0'`!
    have hcorr_Ψ : correlation (allVec (2 * r)) h1' a' =
        charSum (allVec (2 * r)) (fun t => xor (h1' (pf.Ψ t)) (a' (pf.Ψ t))) := by
      change charSum (allVec (2 * r)) (fun x => xor (h1' x) (a' x)) = _
      exact (charSum_bij (allVec_nodup _) (allVec_nodup _)
        (fun t1 _ t2 _ h => by have := congrArg pf.Φ h; rwa [pf.hΦΨ, pf.hΦΨ] at this)
        (fun _ _ => mem_allVec _ _) rfl (fun x => xor (h1' x) (a' x))).symm
    have hfree_Li0 : fixH0 (uL p q hpq i0) = false := by simp [fixH0, huL_up i0]
    let tShift (b1 b2 : Bool) (s : Vec (2 * r)) : Vec (2 * r) :=
      vxor (vscale b1 (vbasis up)) (vxor (vscale b2 (vbasis (uL p q hpq i0))) s)
    let S_cos (b1 b2 : Bool) : Int :=
      charSum H0'.vecs (fun s => xor (h1' (pf.Ψ (tShift b1 b2 s))) (a' (pf.Ψ (tShift b1 b2 s))))
    have h4split : correlation (allVec (2 * r)) h1' a' =
        (S_cos false false + S_cos false true) + (S_cos true false + S_cos true true) := by
      rw [hcorr_Ψ, charSum_split_coord up]
      change charSum (coordZeroSub fixH0).vecs (fun t => xor (h1' (pf.Ψ t)) (a' (pf.Ψ t))) +
             charSum (coordZeroSub fixH0).vecs (fun s => xor (h1' (pf.Ψ (vxor (vbasis up) s))) (a' (pf.Ψ (vxor (vbasis up) s)))) = _
      rw [charSum_split_coord_sub fixH0 (uL p q hpq i0) hfree_Li0,
          charSum_split_coord_sub fixH0 (uL p q hpq i0) hfree_Li0]
      have h00 : charSum H0'.vecs (fun t => xor (h1' (pf.Ψ t)) (a' (pf.Ψ t))) = S_cos false false :=
        charSum_congr _ fun s => by simp [tShift, vscale_false, vxor_zero_left]
      have h01 : charSum H0'.vecs (fun s => xor (h1' (pf.Ψ (vxor (vbasis (uL p q hpq i0)) s))) (a' (pf.Ψ (vxor (vbasis (uL p q hpq i0)) s)))) = S_cos false true :=
        charSum_congr _ fun s => by simp [tShift, vscale_false, vscale_true, vxor_zero_left]
      have h10 : charSum H0'.vecs (fun s => xor (h1' (pf.Ψ (vxor (vbasis up) s))) (a' (pf.Ψ (vxor (vbasis up) s)))) = S_cos true false :=
        charSum_congr _ fun s => by simp [tShift, vscale_false, vscale_true, vxor_zero_left]
      have h11 : charSum H0'.vecs (fun s => xor (h1' (pf.Ψ (vxor (vbasis up) (vxor (vbasis (uL p q hpq i0)) s))))
            (a' (pf.Ψ (vxor (vbasis up) (vxor (vbasis (uL p q hpq i0)) s))))) = S_cos true true :=
        charSum_congr _ fun s => by simp [tShift, vscale_true]
      rw [h00, h01, h10, h11]
    rw [h4split] at hlb
    -- Clean helper: on `s ∈ H0'`, rewrite `tShift b1 b2 s` coordinates and clean feedback sum!
    have ht_coords : ∀ (b1 b2 : Bool) (s : Vec (2 * r)), s ∈ H0'.vecs →
        tShift b1 b2 s up = b1 ∧
        tShift b1 b2 s (uL p q hpq i0) = b2 ∧
        tShift b1 b2 s (uR p q hpq i0) = s (uR p q hpq i0) ∧
        (∀ j : Fin (r - 1), j ≠ i0 →
          tShift b1 b2 s (uL p q hpq j) = s (uL p q hpq j) ∧
          tShift b1 b2 s (uR p q hpq j) = s (uR p q hpq j)) := by
      intro b1 b2 s hs
      have hs' := (mem_coordZeroSub_iff fixH0' s).mp hs
      have hs_up : s up = false := hs' up (by simp [fixH0', fixH0])
      have hs_Li0 : s (uL p q hpq i0) = false := hs' (uL p q hpq i0) (by simp [fixH0'])
      refine ⟨by simp [tShift, vxor, vscale, vbasis, huL_up i0, hs_up],
              by simp [tShift, vxor, vscale, vbasis, (huL_up i0).symm, hs_Li0],
              by simp [tShift, vxor, vscale, vbasis, (huR_up i0).symm, hLR_i0],
              fun j hji0 => ?_⟩
      have hneL : uL p q hpq i0 ≠ uL p q hpq j := fun e => hji0 (uL_inj hpq e).symm
      exact ⟨by simp [tShift, vxor, vscale, vbasis, (huL_up j).symm, hneL],
             by simp [tShift, vxor, vscale, vbasis, (huR_up j).symm, uL_ne_uR_any hpq i0 j]⟩
    have hvdot_A' : ∀ (b2 : Bool) (s : Vec (2 * r)), vdot aa (A' b2 s) = vdot (fun i => vdot aa (A' b2 (vbasis i))) s := by
      intro b2 s
      have hs_eq : A' b2 s = vxorFin (2 * r) (fun i => A' b2 (vscale (s i) (vbasis i))) := by
        rw [← lin_vxorFin (A' b2) (hA'_lin b2) (hA'_zero b2), ← vec_eq_vxorFin_vbasis s]
      rw [hs_eq]; simp only [vdot, vxorFin]
      have h1 : xorFin (2 * r) (fun u => aa u && xorFin (2 * r) (fun i => A' b2 (vscale (s i) (vbasis i)) u)) =
          xorFin (2 * r) (fun u => xorFin (2 * r) (fun i => s i && (aa u && A' b2 (vbasis i) u))) :=
        xorFin_congr fun u => by
          rw [← xorFin_and_left]
          exact xorFin_congr fun i => by
            rw [lin_vscale (A' b2) (hA'_zero b2)]; simp only [vscale]
            cases aa u <;> cases s i <;> cases A' b2 (vbasis i) u <;> rfl
      rw [h1, xorFin_comm]
      exact xorFin_congr fun i => by rw [xorFin_and_left]; exact Bool.and_comm _ _
    have hclean_split : ∀ (b1 b2 : Bool) (s : Vec (2 * r)), s ∈ H0'.vecs →
        vxorFin (r - 1) (fun j => vscale (tShift b1 b2 s (uL p q hpq j) && tShift b1 b2 s (uR p q hpq j)) (pf.N (cgate p q hpq j))) =
        vxor (vscale (b2 && s (uR p q hpq i0)) (pf.N (cgate p q hpq i0)))
             (vscale (blkQ_lt p q hpq c1 s) u1) := by
      intro b1 b2 s hs
      have ⟨_, htL0, htR0, htO⟩ := ht_coords b1 b2 s hs
      funext i; simp only [vxorFin, vxor, vscale, blkQ_lt]
      rw [xorFin_split_elem i0]
      have h0 : ((tShift b1 b2 s (uL p q hpq i0) && tShift b1 b2 s (uR p q hpq i0)) && pf.N (cgate p q hpq i0) i) =
          ((b2 && s (uR p q hpq i0)) && pf.N (cgate p q hpq i0) i) := by rw [htL0, htR0]
      rw [h0]; congr 1
      rw [Bool.and_comm (xorFin (r - 1) _), ← xorFin_and_left]
      exact xorFin_congr fun j => by
        by_cases hji0 : j = i0
        · subst j; simp [hc1_i0]
        · simp only [hji0, ↓reduceIte]
          rw [(htO j hji0).1, (htO j hji0).2, hNc_span j hji0]; simp only [vscale]
          cases c1 j <;> cases (s (uL p q hpq j) && s (uR p q hpq j)) <;> cases u1 i <;> rfl
    -- **Bound `S_cos false b2 ^ 2 ≤ 4 M` (`d = 1`):**
    have hS0_b2 : ∀ b2 : Bool, S_cos false b2 * S_cos false b2 ≤ 4 * M := by
      intro b2
      let xBase : Vec (2 * r) := vxor pf.x0 (vscale b2 (pf.A (vbasis (uL p q hpq i0))))
      let uV : Fin 1 → Vec (2 * r) := fun _ => u1
      let maskS : Fin 1 → Fin (r - 1) → Bool := fun _ => c1
      let qS : Fin 1 → Vec (2 * r) → Bool := fun _ s => blkQ_lt p q hpq c1 s
      let cA : Bool := xor ca (vdot aa xBase)
      let aA : Vec (2 * r) := fun i => xor (vdot aa (A' b2 (vbasis i))) (if i = uR p q hpq i0 then Sc i0 && b2 else false)
      let maskA : Fin (r - 1) → Bool := fun j => if j = i0 then false else xor (Sc j) (c1 j && vdot aa u1)
      have hEq : S_cos false b2 = charSum H0'.vecs (fun s =>
          xor (h1' (vxor (vxor xBase (A' b2 s)) (vxorFin 1 (fun k => vscale (qS k s) (uV k)))))
              (xor cA (xor (vdot aA s) (blkQ_lt p q hpq maskA s)))) := by
        dsimp only [S_cos]
        refine charSum_congr_mem fun s hs => ?_
        have ⟨ht_up, htL0, htR0, htO⟩ := ht_coords false b2 s hs
        have hgp0 : pf.gStar (tShift false b2 s) p = false := by rw [hgStar_p, ht_up]; rfl
        have hΨ_s : pf.Ψ (tShift false b2 s) = vxor (vxor xBase (A' b2 s)) (vxorFin 1 (fun k => vscale (qS k s) (uV k))) := by
          rw [hΨ_clean, hgp0, vscale_false, vxor_zero_left, hclean_split false b2 s hs]
          dsimp only [tShift, xBase]; rw [vscale_false, vxor_zero_left, pf.hA_lin, lin_vscale pf.A hA0, hA'_eq]
          funext i; simp only [vxor, vxorFin, vscale, uV, qS]
          rw [xorFin_last 0, xorFin, Bool.false_xor]
          generalize pf.x0 i = v1; generalize (b2 && pf.A (vbasis (uL p q hpq i0)) i) = v2
          generalize pf.A s i = v3; generalize ((b2 && s (uR p q hpq i0)) && pf.N (cgate p q hpq i0) i) = v4
          generalize (blkQ_lt p q hpq c1 s && u1 i) = v5
          cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> rfl
        have ha_s : a' (pf.Ψ (tShift false b2 s)) = xor cA (xor (vdot aA s) (blkQ_lt p q hpq maskA s)) := by
          dsimp only [a', cA, aA, maskA]
          have hgs_c : xorFin (r - 1) (fun j => Sc j && gs (cgate p q hpq j) (pf.Ψ (tShift false b2 s))) =
              xor (Sc i0 && (b2 && s (uR p q hpq i0)))
                  (blkQ_lt p q hpq (fun j => if j = i0 then false else Sc j) s) := by
            rw [xorFin_split_elem i0, pf.hgs_star _ (cgate p q hpq i0), hgStar_clean, htL0, htR0]
            congr 1; dsimp only [blkQ_lt]
            exact xorFin_congr fun j => by
              by_cases hji0 : j = i0
              · subst j; simp
              · simp only [hji0, ↓reduceIte]
                rw [pf.hgs_star _ (cgate p q hpq j), hgStar_clean, (htO j hji0).1, (htO j hji0).2]
          rw [pf.hgs_star _ p, hgp0, Bool.and_false, Bool.false_xor, hgs_c, hΨ_s, vdot_xor_right, vdot_xor_right, hvdot_A' b2 s]
          have hvxf1 : vdot aa (vxorFin 1 (fun k => vscale (qS k s) (uV k))) = (blkQ_lt p q hpq c1 s && vdot aa u1) := by
            have h1 : vxorFin 1 (fun k => vscale (qS k s) (uV k)) = vscale (blkQ_lt p q hpq c1 s) u1 :=
              funext fun i => by simp only [vxorFin, qS, uV]; rw [xorFin_last 0, xorFin, Bool.false_xor]
            rw [h1, vdot_vscale_right]
          have hvdot_i0 : vdot (fun i => xor (vdot aa (A' b2 (vbasis i))) (if i = uR p q hpq i0 then Sc i0 && b2 else false)) s =
              xor (vdot (fun i => vdot aa (A' b2 (vbasis i))) s) (Sc i0 && (b2 && s (uR p q hpq i0))) := by
            change vdot (vxor (fun i => vdot aa (A' b2 (vbasis i))) (fun i => if i = uR p q hpq i0 then Sc i0 && b2 else false)) s = _
            rw [vdot_xor_left]; congr 1; dsimp only [vdot]
            rw [xorFin_single (uR p q hpq i0) _ (fun i hi => by simp [hi])]
            simp only [↓reduceIte]; cases Sc i0 <;> cases b2 <;> cases s (uR p q hpq i0) <;> rfl
          have hblk_comb : xor (blkQ_lt p q hpq c1 s && vdot aa u1)
              (blkQ_lt p q hpq (fun j => if j = i0 then false else Sc j) s) =
              blkQ_lt p q hpq (fun j => if j = i0 then false else xor (Sc j) (c1 j && vdot aa u1)) s := by
            dsimp only [blkQ_lt]
            rw [Bool.and_comm (xorFin (r - 1) _), ← xorFin_and_left, ← xorFin_xor]
            exact xorFin_congr fun j => by
              by_cases hji0 : j = i0
              · subst j; simp [hc1_i0]
              · simp only [hji0, ↓reduceIte]
                cases Sc j <;> cases c1 j <;> cases vdot aa u1 <;> cases (s (uL p q hpq j) && s (uR p q hpq j)) <;> rfl
          rw [hvxf1, hvdot_i0, ← hblk_comb]
          generalize ca = v1; generalize vdot aa xBase = v2; generalize vdot (fun i => vdot aa (A' b2 (vbasis i))) s = v3
          generalize (blkQ_lt p q hpq c1 s && vdot aa u1) = v4
          generalize (Sc i0 && (b2 && s (uR p q hpq i0))) = v5
          generalize blkQ_lt p q hpq (fun j => if j = i0 then false else Sc j) s = v6
          cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> cases v6 <;> rfl
        rw [ha_s, hΨ_s]
      rw [hEq]
      exact hpeel_b2 b2 1 xBase uV qS maskS (fun _ => false) (fun _ => vzero) cA aA maskA
        (fun _ => hc1_i0) (by simp [maskA]) (fun _ s => by dsimp only [qS, maskS]; simp [vdot_zero_left])
    -- **Bound `S_cos true b2 ^ 2 ≤ 16 M` (`d = 2`):**
    have hS1_b2 : ∀ b2 : Bool, S_cos true b2 * S_cos true b2 ≤ 16 * M := by
      intro b2
      let xBase : Vec (2 * r) := vxor pf.x0 (vxor (pf.A (vbasis up)) (vscale b2 (pf.A (vbasis (uL p q hpq i0)))))
      let cD1_b : Bool := xor c1' (b2 && dp1 (uL p q hpq i0))
      let aD1_b : Vec (2 * r) := fun i => xor (dp1 i) (if i = uR p q hpq i0 then pf.fbD1 (cgate p q hpq i0) && b2 else false)
      let maskD1 : Fin (r - 1) → Bool := fun j => if j = i0 then false else pf.fbD1 (cgate p q hpq j)
      let uV : Fin 2 → Vec (2 * r) := fun k => if k.val = 0 then u1 else pf.N p
      let maskS : Fin 2 → Fin (r - 1) → Bool := fun k => if k.val = 0 then c1 else maskD1
      let cS : Fin 2 → Bool := fun k => if k.val = 0 then false else cD1_b
      let aS : Fin 2 → Vec (2 * r) := fun k => if k.val = 0 then vzero else aD1_b
      let qS : Fin 2 → Vec (2 * r) → Bool := fun k s => xor (cS k) (xor (vdot (aS k) s) (blkQ_lt p q hpq (maskS k) s))
      let wP : Bool := xor (vdot aa (pf.N p)) Sp
      let cA : Bool := xor ca (xor (vdot aa xBase) (wP && cD1_b))
      let aA : Vec (2 * r) := fun i =>
        xor (vdot aa (A' b2 (vbasis i)))
          (xor (wP && aD1_b i) (if i = uR p q hpq i0 then Sc i0 && b2 else false))
      let maskA : Fin (r - 1) → Bool := fun j =>
        if j = i0 then false else xor (Sc j) (xor (c1 j && vdot aa u1) (wP && maskD1 j))
      have hEq : S_cos true b2 = charSum H0'.vecs (fun s =>
          xor (h1' (vxor (vxor xBase (A' b2 s)) (vxorFin 2 (fun k => vscale (qS k s) (uV k)))))
              (xor cA (xor (vdot aA s) (blkQ_lt p q hpq maskA s)))) := by
        dsimp only [S_cos]
        refine charSum_congr_mem fun s hs => ?_
        have ⟨ht_up, htL0, htR0, htO⟩ := ht_coords true b2 s hs
        have hD1_eq : D1 (tShift true b2 s) = xor cD1_b (xor (vdot aD1_b s) (blkQ_lt p q hpq maskD1 s)) := by
          dsimp only [D1, cD1_b, aD1_b, maskD1]
          have hv1 : vdot dp1 (tShift true b2 s) = xor (b2 && dp1 (uL p q hpq i0)) (vdot dp1 s) := by
            dsimp only [tShift]
            rw [vdot_xor_right, vdot_xor_right, vscale_true, vdot_vbasis_right, hdp1_hi up (Nat.le_refl _),
                Bool.false_xor, vdot_vscale_right, vdot_vbasis_right]
          have hblk1 : blkQ_lt p q hpq (fun j => pf.fbD1 (cgate p q hpq j)) (tShift true b2 s) =
              xor (pf.fbD1 (cgate p q hpq i0) && (b2 && s (uR p q hpq i0)))
                  (blkQ_lt p q hpq (fun j => if j = i0 then false else pf.fbD1 (cgate p q hpq j)) s) := by
            dsimp only [blkQ_lt]
            rw [xorFin_split_elem i0, htL0, htR0]
            congr 1
            exact xorFin_congr fun j => by
              by_cases hji0 : j = i0
              · subst j; simp
              · simp only [hji0, ↓reduceIte]; rw [(htO j hji0).1, (htO j hji0).2]
          have hv2 : vdot (fun i => xor (dp1 i) (if i = uR p q hpq i0 then pf.fbD1 (cgate p q hpq i0) && b2 else false)) s =
              xor (vdot dp1 s) (pf.fbD1 (cgate p q hpq i0) && (b2 && s (uR p q hpq i0))) := by
            change vdot (vxor dp1 (fun i => if i = uR p q hpq i0 then pf.fbD1 (cgate p q hpq i0) && b2 else false)) s = _
            rw [vdot_xor_left]; congr 1; dsimp only [vdot]
            rw [xorFin_single (uR p q hpq i0) _ (fun i hi => by simp [hi])]
            simp only [↓reduceIte]; cases pf.fbD1 (cgate p q hpq i0) <;> cases b2 <;> cases s (uR p q hpq i0) <;> rfl
          rw [hv1, hblk1, hv2]
          generalize c1' = v1; generalize (b2 && dp1 (uL p q hpq i0)) = v2; generalize vdot dp1 s = v3
          generalize (pf.fbD1 (cgate p q hpq i0) && (b2 && s (uR p q hpq i0))) = v4
          generalize blkQ_lt p q hpq (fun j => if j = i0 then false else pf.fbD1 (cgate p q hpq j)) s = v5
          cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> rfl
        have hgp1 : pf.gStar (tShift true b2 s) p = xor cD1_b (xor (vdot aD1_b s) (blkQ_lt p q hpq maskD1 s)) := by
          rw [hgStar_p, ht_up, Bool.true_and, hD1_eq]
        have hΨ_s : pf.Ψ (tShift true b2 s) = vxor (vxor xBase (A' b2 s)) (vxorFin 2 (fun k => vscale (qS k s) (uV k))) := by
          rw [hΨ_clean, hgp1, hclean_split true b2 s hs]
          dsimp only [tShift, xBase]; rw [vscale_true, pf.hA_lin, pf.hA_lin, lin_vscale pf.A hA0, hA'_eq]
          funext i; simp only [vxor, vxorFin, vscale, uV, qS, maskS, cS, aS]
          rw [xorFin_last 1, xorFin_last 0, xorFin, Bool.false_xor]
          simp only [Fin.castSucc_mk, ↓reduceIte, Nat.one_ne_zero, vdot_zero_left, Bool.false_xor]
          generalize pf.x0 i = v1; generalize pf.A (vbasis up) i = v2
          generalize (b2 && pf.A (vbasis (uL p q hpq i0)) i) = v3; generalize pf.A s i = v4
          generalize ((b2 && s (uR p q hpq i0)) && pf.N (cgate p q hpq i0) i) = v5
          generalize ((cD1_b ^^ (vdot aD1_b s ^^ blkQ_lt p q hpq maskD1 s)) && pf.N p i) = v6
          generalize (blkQ_lt p q hpq c1 s && u1 i) = v7
          have ha1 : xor (xor v1 (xor v2 (xor v3 v4))) (xor v6 (xor v5 v7)) =
              xor (xor (xor v1 (xor v2 v3)) (xor v4 v5)) (xor v7 v6) := by
            have hsw : xor (xor v1 (xor v2 (xor v3 v4))) (xor v6 (xor v5 v7)) =
                xor (xor v1 (xor v2 v3)) (xor v4 (xor v5 (xor v7 v6))) := by
              have hre : xor v1 (xor v2 (xor v3 v4)) = xor (xor v1 (xor v2 v3)) v4 := by
                cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> rfl
              rw [hre]; generalize xor v1 (xor v2 v3) = w2
              cases w2 <;> cases v4 <;> cases v5 <;> cases v6 <;> cases v7 <;> rfl
            rw [hsw]; generalize xor v1 (xor v2 v3) = w
            cases w <;> cases v4 <;> cases v5 <;> cases (xor v7 v6) <;> rfl
          exact ha1
        have ha_s : a' (pf.Ψ (tShift true b2 s)) = xor cA (xor (vdot aA s) (blkQ_lt p q hpq maskA s)) := by
          dsimp only [a', cA, aA, maskA]
          have hgs_c : xorFin (r - 1) (fun j => Sc j && gs (cgate p q hpq j) (pf.Ψ (tShift true b2 s))) =
              xor (Sc i0 && (b2 && s (uR p q hpq i0)))
                  (blkQ_lt p q hpq (fun j => if j = i0 then false else Sc j) s) := by
            rw [xorFin_split_elem i0, pf.hgs_star _ (cgate p q hpq i0), hgStar_clean, htL0, htR0]
            congr 1; dsimp only [blkQ_lt]
            exact xorFin_congr fun j => by
              by_cases hji0 : j = i0
              · subst j; simp
              · simp only [hji0, ↓reduceIte]
                rw [pf.hgs_star _ (cgate p q hpq j), hgStar_clean, (htO j hji0).1, (htO j hji0).2]
          rw [pf.hgs_star _ p, hgp1, hgs_c, hΨ_s, vdot_xor_right, vdot_xor_right, hvdot_A' b2 s]
          have hvxf2 : vdot aa (vxorFin 2 (fun k => vscale (qS k s) (uV k))) =
              xor (blkQ_lt p q hpq c1 s && vdot aa u1)
                  ((xor cD1_b (xor (vdot aD1_b s) (blkQ_lt p q hpq maskD1 s))) && vdot aa (pf.N p)) := by
            have h1 : vxorFin 2 (fun k => vscale (qS k s) (uV k)) =
                vxor (vscale (blkQ_lt p q hpq c1 s) u1)
                     (vscale (xor cD1_b (xor (vdot aD1_b s) (blkQ_lt p q hpq maskD1 s))) (pf.N p)) :=
              funext fun i => by
                simp only [vxorFin, vxor, vscale, qS, uV, maskS, cS, aS]
                rw [xorFin_last 1, xorFin_last 0, xorFin, Bool.false_xor]
                simp [vdot_zero_left]
            rw [h1, vdot_xor_right, vdot_vscale_right, vdot_vscale_right]
          have hvdot_aA : vdot (fun i => xor (vdot aa (A' b2 (vbasis i)))
                (xor (wP && aD1_b i) (if i = uR p q hpq i0 then Sc i0 && b2 else false))) s =
              xor (vdot (fun i => vdot aa (A' b2 (vbasis i))) s)
                (xor (wP && vdot aD1_b s) (Sc i0 && (b2 && s (uR p q hpq i0)))) := by
            change vdot (vxor (fun i => vdot aa (A' b2 (vbasis i)))
              (vxor (vscale wP aD1_b) (fun i => if i = uR p q hpq i0 then Sc i0 && b2 else false))) s = _
            rw [vdot_xor_left, vdot_xor_left, vdot_vscale_left]; congr 1; congr 1
            dsimp only [vdot]
            rw [xorFin_single (uR p q hpq i0) _ (fun i hi => by simp [hi])]
            simp only [↓reduceIte]; cases Sc i0 <;> cases b2 <;> cases s (uR p q hpq i0) <;> rfl
          have hblk_comb : xor (blkQ_lt p q hpq (fun j => if j = i0 then false else Sc j) s)
              (xor (blkQ_lt p q hpq c1 s && vdot aa u1) (wP && blkQ_lt p q hpq maskD1 s)) =
              blkQ_lt p q hpq (fun j => if j = i0 then false else xor (Sc j) (xor (c1 j && vdot aa u1) (wP && maskD1 j))) s := by
            dsimp only [blkQ_lt]
            rw [Bool.and_comm (xorFin (r - 1) _), ← xorFin_and_left, ← xorFin_and_left, ← xorFin_xor, ← xorFin_xor]
            exact xorFin_congr fun j => by
              by_cases hji0 : j = i0
              · subst j; simp [hc1_i0, maskD1]
              · simp only [hji0, ↓reduceIte]
                cases Sc j <;> cases c1 j <;> cases vdot aa u1 <;> cases wP <;> cases maskD1 j <;>
                  cases (s (uL p q hpq j) && s (uR p q hpq j)) <;> rfl
          rw [hvxf2, hvdot_aA, ← hblk_comb]
          dsimp only [wP]
          have hw_comb : xor ((xor cD1_b (xor (vdot aD1_b s) (blkQ_lt p q hpq maskD1 s))) && vdot aa (pf.N p))
              (Sp && (xor cD1_b (xor (vdot aD1_b s) (blkQ_lt p q hpq maskD1 s)))) =
              xor (xor (vdot aa (pf.N p)) Sp && cD1_b)
                  (xor (xor (vdot aa (pf.N p)) Sp && vdot aD1_b s)
                       (xor (vdot aa (pf.N p)) Sp && blkQ_lt p q hpq maskD1 s)) := by
            cases cD1_b <;> cases vdot aD1_b s <;> cases blkQ_lt p q hpq maskD1 s <;>
              cases vdot aa (pf.N p) <;> cases Sp <;> rfl
          have hsw1 : ∀ a1 a2 a3 a4 a5 a6 a7 : Bool,
              xor a1 (xor (xor (xor a2 a3) (xor a4 a5)) (xor a6 a7)) =
              xor (xor a1 a2) (xor (xor a3 (xor a4 a7)) (xor a5 a6)) := by
            intro a1 a2 a3 a4 a5 a6 a7
            have h1 : xor (xor (xor a2 a3) (xor a4 a5)) (xor a6 a7) = xor a2 (xor (xor a3 (xor a4 a7)) (xor a5 a6)) := by
              have he : xor (xor a2 a3) (xor a4 a5) = xor a2 (xor (xor a3 a4) a5) := by
                cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> rfl
              have he2 : xor a3 (xor a4 a7) = xor (xor a3 a4) a7 := by cases a3 <;> cases a4 <;> cases a7 <;> rfl
              rw [he, he2]; generalize xor a3 a4 = w
              cases a2 <;> cases w <;> cases a5 <;> cases a6 <;> cases a7 <;> rfl
            rw [h1]; generalize xor (xor a3 (xor a4 a7)) (xor a5 a6) = w
            cases a1 <;> cases a2 <;> cases w <;> rfl
          rw [hsw1, hw_comb]
          generalize ca = x0; generalize vdot aa xBase = x1
          generalize vdot (fun i => vdot aa (A' b2 (vbasis i))) s = x2
          generalize (blkQ_lt p q hpq c1 s && vdot aa u1) = x3
          generalize (Sc i0 && (b2 && s (uR p q hpq i0))) = x4
          generalize blkQ_lt p q hpq (fun j => if j = i0 then false else Sc j) s = x5
          generalize (xor (vdot aa (pf.N p)) Sp && cD1_b) = y1
          generalize (xor (vdot aa (pf.N p)) Sp && vdot aD1_b s) = y2
          generalize (xor (vdot aa (pf.N p)) Sp && blkQ_lt p q hpq maskD1 s) = y3
          have hgrp : xor (xor x2 (xor x3 (xor x4 x5))) (xor y1 (xor y2 y3)) =
              xor y1 (xor (xor x2 (xor y2 x4)) (xor x5 (xor x3 y3))) := by
            have h1 : xor x2 (xor x3 (xor x4 x5)) = xor (xor x2 x4) (xor x5 x3) := by
              cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> rfl
            have h2 : xor (xor x2 (xor y2 x4)) (xor x5 (xor x3 y3)) = xor (xor (xor x2 x4) y2) (xor (xor x5 x3) y3) := by
              have ha : xor x2 (xor y2 x4) = xor (xor x2 x4) y2 := by cases x2 <;> cases y2 <;> cases x4 <;> rfl
              have hb : xor x5 (xor x3 y3) = xor (xor x5 x3) y3 := by cases x5 <;> cases x3 <;> cases y3 <;> rfl
              rw [ha, hb]
            rw [h1, h2]; generalize xor x2 x4 = q1; generalize xor x5 x3 = q2
            cases q1 <;> cases q2 <;> cases y1 <;> cases y2 <;> cases y3 <;> rfl
          rw [hgrp]
          generalize xor (xor x2 (xor y2 x4)) (xor x5 (xor x3 y3)) = z
          cases x0 <;> cases x1 <;> cases y1 <;> cases z <;> rfl
        rw [ha_s, hΨ_s]
      rw [hEq]
      have hmaskS_0 : ∀ k : Fin 2, maskS k i0 = false := fun k => by
        dsimp only [maskS, maskD1]; by_cases h : k.val = 0 <;> simp [h, hc1_i0]
      exact hpeel_b2 b2 2 xBase uV qS maskS cS aS cA aA maskA hmaskS_0 (by simp [maskA]) (fun _ _ => rfl)
    -- Combine all 4 cosets: `S0² ≤ 16 M`, `S1² ≤ 64 M` → `(S0 + S1)² ≤ 144 M < 2^(4r - 2)`!
    have hS0 : (S_cos false false + S_cos false true) * (S_cos false false + S_cos false true) ≤ 16 * M :=
      int_sq_add_4_4 (hS0_b2 false) (hS0_b2 true)
    have hS1 : (S_cos true false + S_cos true true) * (S_cos true false + S_cos true true) ≤ 64 * M := by
      have h := int_sq_add_4_4 (A := S_cos true false) (B := S_cos true true) (M := 4 * M)
        (by have := hS1_b2 false; omega) (by have := hS1_b2 true; omega)
      omega
    have hcomb := int_sq_add_16_64 hS0 hS1
    have h144 : ((2 ^ (2 * (2 * r) - 2) : Nat) : Int) ≤ ((144 * (2 ^ (2 * r - 2) * 2 ^ (r + 1)) : Nat) : Int) := by
      dsimp only [M] at hcomb
      have hcast : ((144 * (2 ^ (2 * r - 2) * 2 ^ (r + 1)) : Nat) : Int) =
          144 * (((2 ^ (2 * r - 2) : Nat) : Int) * ((2 ^ (r + 1) : Nat) : Int)) := by
        rw [Int.natCast_mul, Int.natCast_mul]; rfl
      omega
    have hlt_nat : 144 * (2 ^ (2 * r - 2) * 2 ^ (r + 1)) < 2 ^ (2 * (2 * r) - 2) := by
      have h1 : 144 * (2 ^ (2 * r - 2) * 2 ^ (r + 1)) < 256 * (2 ^ (2 * r - 2) * 2 ^ (r + 1)) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
      have h2 : 256 * (2 ^ (2 * r - 2) * 2 ^ (r + 1)) = 2 ^ (3 * r + 7) := by
        have h256 : (256 : Nat) = 2 ^ 8 := rfl
        rw [h256, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have h3 : 2 ^ (3 * r + 7) ≤ 2 ^ (2 * (2 * r) - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hlt_int := Int.ofNat_lt.mpr hlt_nat
    omega
  -- Dispatch on `Sa_r q` using `hγq : γ q = true`!
  obtain ⟨a_raw, ha_raw, hcorr_lb⟩ := one_gate_tail_corr (by omega) hLu hRv hh1_1
  obtain ⟨ca_r, aa_r, Sa_r, ha_r_eq⟩ := aff_addWires_decomp ha_raw
  cases hSaq : Sa_r q
  · refine hfinal_contra h1 hq1 hnd1 hnd01 ca_r aa_r (Sa_r p) (fun j => Sa_r (cgate p q hpq j)) ?_
    have ha_eq : a_raw = fun x => xor ca_r (xor (vdot aa_r x)
        (xor (Sa_r p && gs p x) (xorFin (r - 1) (fun j => Sa_r (cgate p q hpq j) && gs (cgate p q hpq j) x)))) := by
      rw [ha_r_eq]; funext x; congr 2
      rw [xorFin_split_pq (by omega) hpq (fun i => Sa_r i && gs i x), hSaq, Bool.false_and, Bool.false_xor]
    rw [← ha_eq]; exact hcorr_lb
  · have hnd001 : Nondegenerate (plus h0 (plus h0 h1)) := by
      have heq : plus h0 (plus h0 h1) = h1 := funext fun x => by simp only [plus]; cases h0 x <;> cases h1 x <;> rfl
      rw [heq]; exact hnd1
    refine hfinal_contra (plus h0 h1) (quad_plus hq0 hq1) hnd01 hnd001
      (xor c0 ca_r) (vxor a0 aa_r) (xor (γ p) (Sa_r p)) (fun j => xor (γ (cgate p q hpq j)) (Sa_r (cgate p q hpq j))) ?_
    have ha_eq : plus h0 a_raw = fun x => xor (xor c0 ca_r) (xor (vdot (vxor a0 aa_r) x)
        (xor (xor (γ p) (Sa_r p) && gs p x)
          (xorFin (r - 1) (fun j => xor (γ (cgate p q hpq j)) (Sa_r (cgate p q hpq j)) && gs (cgate p q hpq j) x)))) := by
      funext x; simp only [plus]; rw [hh0_eq, ha_r_eq, vdot_xor_left]; dsimp only
      have hcomb : xor (xorFin (r + 1) (fun i => γ i && gs i x)) (xorFin (r + 1) (fun i => Sa_r i && gs i x)) =
          xor (xor (γ p) (Sa_r p) && gs p x)
            (xorFin (r - 1) (fun j => xor (γ (cgate p q hpq j)) (Sa_r (cgate p q hpq j)) && gs (cgate p q hpq j) x)) := by
        rw [← xorFin_xor]
        have h1 : xorFin (r + 1) (fun i => xor (γ i && gs i x) (Sa_r i && gs i x)) =
            xorFin (r + 1) (fun i => xor (γ i) (Sa_r i) && gs i x) :=
          xorFin_congr fun i => by cases γ i <;> cases Sa_r i <;> cases gs i x <;> rfl
        rw [h1, xorFin_split_pq (by omega) hpq (fun i => xor (γ i) (Sa_r i) && gs i x), hγq, hSaq]
        simp
      rw [← hcomb]
      generalize c0 = v1; generalize ca_r = v2; generalize vdot a0 x = v3; generalize vdot aa_r x = v4
      generalize xorFin (r + 1) (fun i => γ i && gs i x) = v5; generalize xorFin (r + 1) (fun i => Sa_r i && gs i x) = v6
      cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> cases v6 <;> rfl
    have hcorr_eq : correlation (allVec (2 * r)) (plus h0 h1) (plus h0 a_raw) =
        correlation (allVec (2 * r)) h1 a_raw :=
      charSum_congr _ fun x => by simp only [plus]; cases h0 x <;> cases h1 x <;> cases a_raw x <;> rfl
    rw [← ha_eq, hcorr_eq]; exact hcorr_lb

/-- **SURPLUS-1 RIGIDITY THEOREM (`nonsingular_pair_lower_r_plus_3`):**
    For EVERY `r ≥ 9` and ANY two quadratic functions `f, g : Vec (2 * r) → Bool` such that
    `f`, `g`, and `f ⊕ g` are ALL nondegenerate, every unrestricted Boolean XOR–AND circuit
    computing `(f, g)` requires at least **`r + 3` AND gates**! -/
theorem nonsingular_pair_lower_r_plus_3 {r k : Nat} (hr : 9 ≤ r)
    {f g : Vec (2 * r) → Bool}
    (hfq : IsQuadratic f) (hgq : IsQuadratic g)
    (hfnd : Nondegenerate f) (hgnd : Nondegenerate g) (hfgnd : Nondegenerate (plus f g))
    (p : Program k (vecInputs (2 * r)) (fun h => h = f ∨ h = g)) :
    r + 3 ≤ k := by
  by_cases hge : r + 3 ≤ k
  · exact hge
  · exfalso
    have hpad : ∀ {d : Nat} {B T : Family (Vec (2 * r))},
        Program k B T → Program (k + d) B T := by
      intro d
      induction d with
      | zero => intro B T pr; exact pr
      | succ d ih =>
        intro B T pr
        exact .gate (.konst false) (.konst false)
          (decode (programPull (ih pr) id (C := addWire B (mul (fun _ => false) (fun _ => false)))
            (fun h hh => .base h (Or.inl hh))) (fun h hh => .base h ⟨h, hh, rfl⟩))
    have p2 : Program (r + 2) (vecInputs (2 * r)) (fun h => h = f ∨ h = g) := by
      have heq : k + (r + 2 - k) = r + 2 := by omega
      rw [← heq]; exact hpad p
    obtain ⟨gs, cL, cR, aL, aR, α, β, htri, hgi, tail⟩ := extract_prefix (r := r + 1) p2
    cases tail with
    | @gate _ _ _ Llast Rlast hLlast hRlast tail0 =>
      cases tail0 with
      | done hdec =>
        let B := addWires (vecInputs (2 * r)) gs
        have hf_last := hdec f (Or.inl rfl)
        have hg_last := hdec g (Or.inr rfl)
        obtain ⟨cf, bf, hbf, hef⟩ := lastCoefficient hf_last
        obtain ⟨cg, bg, hbg, heg⟩ := lastCoefficient hg_last
        have hsplit : ∃ (h0 h1 : Vec (2 * r) → Bool),
            IsQuadratic h0 ∧ IsQuadratic h1 ∧
            Nondegenerate h0 ∧ Nondegenerate h1 ∧ Nondegenerate (plus h0 h1) ∧
            Aff B h0 ∧ Aff (addWire B (mul Llast Rlast)) h1 := by
          cases cf <;> cases cg
          · refine ⟨f, g, hfq, hgq, hfnd, hgnd, hfgnd, ?_, hg_last⟩
            have : f = bf := by rw [hef]; funext x; simp [plus, scale]
            rw [this]; exact hbf
          · refine ⟨f, g, hfq, hgq, hfnd, hgnd, hfgnd, ?_, hg_last⟩
            have : f = bf := by rw [hef]; funext x; simp [plus, scale]
            rw [this]; exact hbf
          · refine ⟨g, f, hgq, hfq, hgnd, hfnd, ?_, ?_, hf_last⟩
            · have : plus g f = plus f g := funext fun x => Bool.xor_comm _ _
              rw [this]; exact hfgnd
            · have : g = bg := by rw [heg]; funext x; simp [plus, scale]
              rw [this]; exact hbg
          · refine ⟨plus f g, f, quad_plus hfq hgq, hfq, hfgnd, hfnd, ?_, ?_, hf_last⟩
            · have : plus (plus f g) f = g := funext fun x => by
                simp only [plus]; cases f x <;> cases g x <;> rfl
              rw [this]; exact hgnd
            · have : plus f g = plus bf bg := by
                rw [hef, heg]; funext x; simp only [plus, scale, Bool.true_and]
                generalize bf x = a; generalize bg x = b; generalize mul Llast Rlast x = w
                cases a <;> cases b <;> cases w <;> rfl
              rw [this]; exact .add hbf hbg
        obtain ⟨h0, h1, hq0, hq1, hnd0, hnd1, hnd01, hh0_aff, hh1_aff⟩ := hsplit
        obtain ⟨pf⟩ := exists_port_form gs cL cR aL aR α β htri hgi hnd0 hh0_aff
        by_cases heq : pf.d1.val / 2 = pf.d2.val / 2
        · exact surplus1_case_eq hr gs cL cR aL aR α β htri hgi hq0 hq1 hnd0 hnd1 hnd01
            hh0_aff hLlast hRlast hh1_aff pf heq
        · have hlt : pf.d1.val / 2 < pf.d2.val / 2 := by have := pf.hd12; omega
          obtain ⟨c0, a0, γ, hh0_eq⟩ := aff_addWires_decomp hh0_aff
          by_cases hall : ∀ j : Fin (r - 1),
              polar h0 (pf.A (vbasis (uL ⟨pf.d1.val / 2, by omega⟩ ⟨pf.d2.val / 2, by omega⟩ hlt j)))
                       (pf.A (vbasis (uR ⟨pf.d1.val / 2, by omega⟩ ⟨pf.d2.val / 2, by omega⟩ hlt j))) = true
          · exact surplus1_case_lt_2A hr gs cL cR aL aR α β htri hgi hq0 hq1 hnd0 hnd1 hnd01
              hh0_eq hLlast hRlast hh1_aff pf hlt hall
          · have hex : ∃ i0 : Fin (r - 1),
                polar h0 (pf.A (vbasis (uL ⟨pf.d1.val / 2, by omega⟩ ⟨pf.d2.val / 2, by omega⟩ hlt i0)))
                         (pf.A (vbasis (uR ⟨pf.d1.val / 2, by omega⟩ ⟨pf.d2.val / 2, by omega⟩ hlt i0))) = false :=
              Classical.byContradiction fun hno => hall fun j => by
                cases h : polar h0 (pf.A (vbasis (uL ⟨pf.d1.val / 2, by omega⟩ ⟨pf.d2.val / 2, by omega⟩ hlt j)))
                                   (pf.A (vbasis (uR ⟨pf.d1.val / 2, by omega⟩ ⟨pf.d2.val / 2, by omega⟩ hlt j)))
                · exact False.elim (hno ⟨j, h⟩)
                · rfl
            obtain ⟨i0, hi0⟩ := hex
            exact surplus1_case_lt_2B hr gs cL cR aL aR α β htri hgi hq0 hq1 hnd0 hnd1 hnd01
              hh0_eq hLlast hRlast hh1_aff pf hlt i0 hi0

/-! ### 7. Concrete Unconditional 3×3 Orbit Lifts & Sharpness Witnesses -/

section ConcreteLifts
open ThreeByThreeLower ThreeByThreeLowerCore

/-- **UNCONDITIONAL PAIR LOWER BOUND (`pair_123_174_lower12`, Orbit 191):**
    Every unrestricted Boolean XOR–AND circuit computing `(q 123, q 174)` on `BitVec 18`
    requires at least **12 AND gates** (lifting `11 → 12` via `nonsingular_pair_lower_r_plus_3` at `r = 9`). -/
theorem pair_123_174_lower12 {k : Nat}
    (p : Program k inputs (outputs [123, 174])) : 12 ≤ k := by
  have hpull : Program k (vecInputs 18) (fun h => h = qVec 123 ∨ h = qVec 174) := by
    have hp := programPull p ofVec18 (C := vecInputs 18) (by
      rintro f ⟨i, hi, rfl⟩
      exact .base _ ⟨⟨i, hi⟩, funext fun v => by simp [pull, input, ofVec18_getLsbD _ _ hi]⟩)
    refine decode hp ?_
    rintro h (rfl | rfl)
    · exact .base _ ⟨q 123, by simp [outputs, ThreeByThreeLowerCore.Out], rfl⟩
    · exact .base _ ⟨q 174, by simp [outputs, ThreeByThreeLowerCore.Out], rfl⟩
  have hfg : plus (qVec 123) (qVec 174) = qVec 213 := funext fun v => by
    have h := congrFun (q_xor 123 174) (ofVec18 v)
    have hmask : ((123 : Mask) ^^^ (174 : Mask)) = (213 : Mask) := by decide
    rw [hmask] at h
    exact h.symm
  have hnd12 : Nondegenerate (plus (qVec 123) (qVec 174)) := by
    rw [hfg]; exact qVec213_nondegenerate
  exact nonsingular_pair_lower_r_plus_3 (r := 9) (by omega)
    (qVec_isQuadratic 123) (qVec_isQuadratic 174)
    qVec123_nondegenerate qVec174_nondegenerate hnd12 hpull

/-- Short-chunk symmetry transport helper (avoids deep definitional reduction without `set_option`). -/
private theorem program_word_chunk {k : Nat} {src dst : List Mask} (w : List Nat)
    (hvalid : ∀ g ∈ w, g < 5) (hmap : src.map (moveWord w) = dst)
    (p : Program k inputs (outputs src)) : Program k inputs (outputs dst) := by
  rw [← hmap]; exact program_word w hvalid p

/-- **UNCONDITIONAL CANONICAL ORBIT-191 LOWER BOUND (`orbit191_94_266_lower12`):**
    Every unrestricted Boolean XOR–AND circuit computing the canonical orbit-191 representative
    `(q 94, q 266)` requires at least **12 AND gates**. -/
theorem orbit191_94_266_lower12 {k : Nat}
    (p : Program k inputs (outputs [94, 266])) : 12 ≤ k := by
  have p1 := program_word_chunk (dst := [478, 394]) [0, 1, 0, 0] (by decide) (by decide) p
  have p2 := program_word_chunk (dst := [370, 185]) [1, 0, 0, 3] (by decide) (by decide) p1
  have p3 := program_word_chunk (dst := [114, 157]) [2, 3, 2, 2] (by decide) (by decide) p2
  have p4 := program_word_chunk (dst := [123, 213]) [3] (by decide) (by decide) p3
  exact pair_123_174_lower12 (program_decode_checked [1, 3] (by decide) p4)

/-- **UNCONDITIONAL `GF(8)` TRIPLE LOWER BOUND (`gf8_triple_95_161_267_lower13`, Orbit 419):**
    Every unrestricted Boolean XOR–AND circuit computing the 3-dimensional nonsingular
    `GF(8)` subspace `[95, 161, 267]` requires at least **13 AND gates** (via last-gate
    cutting + 7 witnessed `GL_3(F_2) × GL_3(F_2)` symmetries to `[123, 174]`). -/
theorem gf8_triple_95_161_267_lower13 {k : Nat}
    (p : Program k inputs (outputs [95, 161, 267])) : 13 ≤ k := by
  refine cut (([95, 161, 267] : List Mask).map q) 12 (by omega) (by decide) ?_ p
  intro m hm1 hm8 k' pm
  have ph := program_hp [95, 161, 267] m pm
  have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by
    simp only [List.length_map, List.length_cons, List.length_nil] at hm8; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Program k' inputs (outputs [161, 267]) at ph
    have p1 := program_word_chunk (dst := [342, 165]) [1, 0, 0, 1] (by decide) (by decide) ph
    have p2 := program_word_chunk (dst := [241, 394]) [0, 0, 2, 2] (by decide) (by decide) p1
    have p3 := program_word_chunk (dst := [110, 375]) [3, 2, 3, 2] (by decide) (by decide) p2
    have p4 := program_word_chunk (dst := [213, 174]) [2, 3] (by decide) (by decide) p3
    exact pair_123_174_lower12 (program_decode_checked [3, 2] (by decide) p4)
  · change Program k' inputs (outputs [95, 267]) at ph
    have p1 := program_word_chunk (dst := [501, 254]) [0, 1, 0, 1] (by decide) (by decide) ph
    have p2 := program_word_chunk (dst := [340, 426]) [0, 1, 0, 1] (by decide) (by decide) p1
    have p3 := program_word_chunk (dst := [470, 314]) [2, 2, 3, 2] (by decide) (by decide) p2
    have p4 := program_word_chunk (dst := [174, 213]) [3, 2, 2, 3] (by decide) (by decide) p3
    exact pair_123_174_lower12 (program_decode_checked [3, 1] (by decide) p4)
  · change Program k' inputs (outputs [254, 267]) at ph
    have p1 := program_word_chunk (dst := [236, 395]) [2, 2, 3, 2] (by decide) (by decide) ph
    have p2 := program_word_chunk (dst := [419, 190]) [2, 3, 2, 3] (by decide) (by decide) p1
    have p3 := program_word_chunk (dst := [213, 123]) [2, 2] (by decide) (by decide) p2
    exact pair_123_174_lower12 (program_decode_checked [2, 3] (by decide) p3)
  · change Program k' inputs (outputs [95, 161]) at ph
    have p1 := program_word_chunk (dst := [379, 165]) [0, 1, 2, 2] (by decide) (by decide) ph
    have p2 := program_word_chunk (dst := [465, 351]) [3, 2, 2, 3] (by decide) (by decide) p1
    have p3 := program_word_chunk (dst := [213, 123]) [2, 3, 2, 2] (by decide) (by decide) p2
    exact pair_123_174_lower12 (program_decode_checked [2, 3] (by decide) p3)
  · change Program k' inputs (outputs [161, 340]) at ph
    have p1 := program_word_chunk (dst := [225, 348]) [1, 0, 0, 2] (by decide) (by decide) ph
    have p2 := program_word_chunk (dst := [415, 307]) [2, 3, 2, 3] (by decide) (by decide) p1
    have p3 := program_word_chunk (dst := [174, 213]) [2, 2, 3] (by decide) (by decide) p2
    exact pair_123_174_lower12 (program_decode_checked [3, 1] (by decide) p3)
  · change Program k' inputs (outputs [95, 426]) at ph
    have p1 := program_word_chunk (dst := [86, 491]) [1, 0, 0, 2] (by decide) (by decide) ph
    have p2 := program_word_chunk (dst := [342, 207]) [2, 3, 2, 2] (by decide) (by decide) p1
    have p3 := program_word_chunk (dst := [317, 115]) [3, 2, 3, 2] (by decide) (by decide) p2
    have p4 := program_word_chunk (dst := [123, 174]) [2] (by decide) (by decide) p3
    exact pair_123_174_lower12 (program_decode_checked [1, 2] (by decide) p4)
  · change Program k' inputs (outputs [254, 340]) at ph
    have p1 := program_word_chunk (dst := [236, 470]) [2, 2, 3, 2] (by decide) (by decide) ph
    have p2 := program_word_chunk (dst := [123, 174]) [3, 2, 2, 3] (by decide) (by decide) p1
    exact pair_123_174_lower12 (program_decode_checked [1, 2] (by decide) p2)

/-! #### Orbit 19 (`[176, 272]`, Active-Variable `r + 2` at `r = 6`): `8 ≤ MC ≤ 9` -/

/-- Embedding of the 12 active coordinates of orbit 19 (`[176, 272]`) into `Vec 18`. -/
private def embed12 (v : Vec 12) : Vec 18 := fun i =>
  match i.val with
  | 3 => v ⟨0, by omega⟩
  | 4 => v ⟨1, by omega⟩
  | 5 => v ⟨2, by omega⟩
  | 6 => v ⟨3, by omega⟩
  | 7 => v ⟨4, by omega⟩
  | 8 => v ⟨5, by omega⟩
  | 10 => v ⟨6, by omega⟩
  | 11 => v ⟨7, by omega⟩
  | 13 => v ⟨8, by omega⟩
  | 14 => v ⟨9, by omega⟩
  | 16 => v ⟨10, by omega⟩
  | 17 => v ⟨11, by omega⟩
  | _ => false

/-- Generic 3-copy `2 × 2` block-bilinear quadratic form on `Vec 12`. -/
private def block3_2x2 (m00 m01 m10 m11 : Bool) (v : Vec 12) : Bool :=
  xorFin 3 fun k =>
    xor (xor (m00 && (v ⟨k.val, by omega⟩ && v ⟨6 + 2 * k.val, by omega⟩))
             (m01 && (v ⟨k.val, by omega⟩ && v ⟨6 + 2 * k.val + 1, by omega⟩)))
        (xor (m10 && (v ⟨3 + k.val, by omega⟩ && v ⟨6 + 2 * k.val, by omega⟩))
             (m11 && (v ⟨3 + k.val, by omega⟩ && v ⟨6 + 2 * k.val + 1, by omega⟩)))

private theorem block3_2x2_quad (m00 m01 m10 m11 : Bool) :
    IsQuadratic (block3_2x2 m00 m01 m10 m11) := by
  have hterm : ∀ (c : Bool) (a b : Fin 12), IsQuadratic (fun v : Vec 12 => c && (v a && v b)) := by
    intro c a b; cases c
    · have h := quad_affine (m := 12) false vzero
      have hz : (fun x : Vec 12 => xor false (vdot vzero x)) = (fun v : Vec 12 => false && (v a && v b)) :=
        funext fun x => by simp [vdot_zero_left]
      rwa [hz] at h
    · have heq : (fun v : Vec 12 => true && (v a && v b)) =
          fun v => xor false (vdot (vbasis a) v) && xor false (vdot (vbasis b) v) :=
        funext fun v => by simp [vdot_vbasis_left]
      rw [heq]; exact quad_mul_affine false false (vbasis a) (vbasis b)
  exact quad_xorFin _ fun k =>
    quad_plus (quad_plus (hterm m00 _ _) (hterm m01 _ _))
              (quad_plus (hterm m10 _ _) (hterm m11 _ _))

private theorem polar_block3_2x2 (m00 m01 m10 m11 : Bool) (u v : Vec 12) :
    polar (block3_2x2 m00 m01 m10 m11) u v =
      xorFin 3 fun k =>
        xor (xor (m00 && xor (u ⟨k.val, by omega⟩ && v ⟨6 + 2 * k.val, by omega⟩)
                             (v ⟨k.val, by omega⟩ && u ⟨6 + 2 * k.val, by omega⟩))
                 (m01 && xor (u ⟨k.val, by omega⟩ && v ⟨6 + 2 * k.val + 1, by omega⟩)
                             (v ⟨k.val, by omega⟩ && u ⟨6 + 2 * k.val + 1, by omega⟩)))
            (xor (m10 && xor (u ⟨3 + k.val, by omega⟩ && v ⟨6 + 2 * k.val, by omega⟩)
                             (v ⟨3 + k.val, by omega⟩ && u ⟨6 + 2 * k.val, by omega⟩))
                 (m11 && xor (u ⟨3 + k.val, by omega⟩ && v ⟨6 + 2 * k.val + 1, by omega⟩)
                             (v ⟨3 + k.val, by omega⟩ && u ⟨6 + 2 * k.val + 1, by omega⟩))) := by
  have hpt : ∀ (c : Bool) (a b : Fin 12),
      polar (fun x : Vec 12 => c && (x a && x b)) u v =
      (c && xor (u a && v b) (v a && u b)) := by
    intro c a b; simp only [polar, vzero, vxor]
    cases c <;> cases u a <;> cases v a <;> cases u b <;> cases v b <;> rfl
  unfold block3_2x2; rw [polar_xorFin]
  refine xorFin_congr fun k => ?_
  change polar (plus (plus (fun x => m00 && (x _ && x _)) (fun x => m01 && (x _ && x _)))
                     (plus (fun x => m10 && (x _ && x _)) (fun x => m11 && (x _ && x _)))) u v = _
  rw [polar_plus, polar_plus, polar_plus, hpt, hpt, hpt, hpt]

private theorem block3_2x2_nondeg (m00 m01 m10 m11 : Bool)
    (hdet : xor (m00 && m11) (m01 && m10) = true) :
    Nondegenerate (block3_2x2 m00 m01 m10 m11) := by
  intro v hv
  have hex : ∃ idx : Fin 12, v idx = true := by
    refine Classical.byContradiction fun hno => hv (funext fun i => ?_)
    cases hi : v i
    · rfl
    · exact False.elim (hno ⟨i, hi⟩)
  obtain ⟨idx, hidx⟩ := hex
  have hlin2 : ∀ (x0 x1 : Bool), (x0 || x1) = true →
      (xor (m00 && x0) (m10 && x1) = true ∨ xor (m01 && x0) (m11 && x1) = true) ∧
      (xor (m00 && x0) (m01 && x1) = true ∨ xor (m10 && x0) (m11 && x1) = true) := by
    intro x0 x1 hx
    cases m00 <;> cases m01 <;> cases m10 <;> cases m11 <;> cases x0 <;> cases x1 <;> simp at hdet hx ⊢
  by_cases hlt : idx.val < 6
  · let k0 : Fin 3 := ⟨idx.val % 3, by omega⟩
    have hor : (v ⟨k0.val, by omega⟩ || v ⟨3 + k0.val, by omega⟩) = true := by
      by_cases h3 : idx.val < 3
      · have he : (⟨k0.val, by omega⟩ : Fin 12) = idx := Fin.ext (by dsimp only [k0]; omega)
        rw [he, hidx]; rfl
      · have he : (⟨3 + k0.val, by omega⟩ : Fin 12) = idx := Fin.ext (by dsimp only [k0]; omega)
        rw [he, hidx]; simp
    have hpol_B : ∀ (j : Fin 2),
        polar (block3_2x2 m00 m01 m10 m11) (vbasis ⟨6 + 2 * k0.val + j.val, by omega⟩) v =
        xor ((if j.val = 0 then m00 else m01) && v ⟨k0.val, by omega⟩)
            ((if j.val = 0 then m10 else m11) && v ⟨3 + k0.val, by omega⟩) := by
      intro j; rw [polar_block3_2x2]
      rw [xorFin_single k0 _ (fun k hkk => by
        have h1 : (⟨6 + 2 * k0.val + j.val, by omega⟩ : Fin 12) ≠ ⟨k.val, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
        have h2 : (⟨6 + 2 * k0.val + j.val, by omega⟩ : Fin 12) ≠ ⟨3 + k.val, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
        have h3 : (⟨6 + 2 * k0.val + j.val, by omega⟩ : Fin 12) ≠ ⟨6 + 2 * k.val, by omega⟩ := fun e => hkk (Fin.ext (by have := congrArg Fin.val e; dsimp only at this; omega))
        have h4 : (⟨6 + 2 * k0.val + j.val, by omega⟩ : Fin 12) ≠ ⟨6 + 2 * k.val + 1, by omega⟩ := fun e => hkk (Fin.ext (by have := congrArg Fin.val e; dsimp only at this; omega))
        simp [vbasis, h1, h2, h3, h4])]
      have hv_ne : ∀ (a b : Fin 12), a.val ≠ b.val → vbasis a b = false := fun a b h => by
        simp only [vbasis]; exact decide_eq_false (fun e => h (congrArg Fin.val e))
      have hv_eq : ∀ (a b : Fin 12), a.val = b.val → vbasis a b = true := fun a b h => by
        simp only [vbasis]; exact decide_eq_true (Fin.ext h)
      rcases j with ⟨j, hj⟩
      match j, hj with
      | 0, _ =>
        rw [hv_ne ⟨6 + 2 * k0.val + 0, by omega⟩ ⟨k0.val, by omega⟩ (by dsimp only; omega),
            hv_ne ⟨6 + 2 * k0.val + 0, by omega⟩ ⟨3 + k0.val, by omega⟩ (by dsimp only; omega),
            hv_eq ⟨6 + 2 * k0.val + 0, by omega⟩ ⟨6 + 2 * k0.val, by omega⟩ (by dsimp only; omega),
            hv_ne ⟨6 + 2 * k0.val + 0, by omega⟩ ⟨6 + 2 * k0.val + 1, by omega⟩ (by dsimp only; omega)]
        simp
      | 1, _ =>
        rw [hv_ne ⟨6 + 2 * k0.val + 1, by omega⟩ ⟨k0.val, by omega⟩ (by dsimp only; omega),
            hv_ne ⟨6 + 2 * k0.val + 1, by omega⟩ ⟨3 + k0.val, by omega⟩ (by dsimp only; omega),
            hv_ne ⟨6 + 2 * k0.val + 1, by omega⟩ ⟨6 + 2 * k0.val, by omega⟩ (by dsimp only; omega),
            hv_eq ⟨6 + 2 * k0.val + 1, by omega⟩ ⟨6 + 2 * k0.val + 1, by omega⟩ rfl]
        simp
    rcases (hlin2 _ _ hor).1 with h0 | h1
    · exact ⟨vbasis ⟨6 + 2 * k0.val, by omega⟩, by simpa using (hpol_B ⟨0, by omega⟩).trans h0⟩
    · exact ⟨vbasis ⟨6 + 2 * k0.val + 1, by omega⟩, by simpa using (hpol_B ⟨1, by omega⟩).trans h1⟩
  · let k0 : Fin 3 := ⟨(idx.val - 6) / 2, by omega⟩
    have hor : (v ⟨6 + 2 * k0.val, by omega⟩ || v ⟨6 + 2 * k0.val + 1, by omega⟩) = true := by
      by_cases hev : (idx.val - 6) % 2 = 0
      · have he : (⟨6 + 2 * k0.val, by omega⟩ : Fin 12) = idx := Fin.ext (by dsimp only [k0]; omega)
        rw [he, hidx]; rfl
      · have he : (⟨6 + 2 * k0.val + 1, by omega⟩ : Fin 12) = idx := Fin.ext (by dsimp only [k0]; omega)
        rw [he, hidx]; simp
    have hpol_A : ∀ (j : Fin 2),
        polar (block3_2x2 m00 m01 m10 m11) (vbasis ⟨3 * j.val + k0.val, by omega⟩) v =
        xor ((if j.val = 0 then m00 else m10) && v ⟨6 + 2 * k0.val, by omega⟩)
            ((if j.val = 0 then m01 else m11) && v ⟨6 + 2 * k0.val + 1, by omega⟩) := by
      intro j; rw [polar_block3_2x2]
      rw [xorFin_single k0 _ (fun k hkk => by
        have h1 : (⟨3 * j.val + k0.val, by omega⟩ : Fin 12) ≠ ⟨k.val, by omega⟩ := fun e => hkk (Fin.ext (by have := congrArg Fin.val e; dsimp only at this; omega))
        have h2 : (⟨3 * j.val + k0.val, by omega⟩ : Fin 12) ≠ ⟨3 + k.val, by omega⟩ := fun e => hkk (Fin.ext (by have := congrArg Fin.val e; dsimp only at this; omega))
        have h3 : (⟨3 * j.val + k0.val, by omega⟩ : Fin 12) ≠ ⟨6 + 2 * k.val, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
        have h4 : (⟨3 * j.val + k0.val, by omega⟩ : Fin 12) ≠ ⟨6 + 2 * k.val + 1, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
        simp [vbasis, h1, h2, h3, h4])]
      have hv_ne : ∀ (a b : Fin 12), a.val ≠ b.val → vbasis a b = false := fun a b h => by
        simp only [vbasis]; exact decide_eq_false (fun e => h (congrArg Fin.val e))
      have hv_eq : ∀ (a b : Fin 12), a.val = b.val → vbasis a b = true := fun a b h => by
        simp only [vbasis]; exact decide_eq_true (Fin.ext h)
      rcases j with ⟨j, hj⟩
      match j, hj with
      | 0, _ =>
        rw [hv_eq ⟨3 * 0 + k0.val, by omega⟩ ⟨k0.val, by omega⟩ (by dsimp only; omega),
            hv_ne ⟨3 * 0 + k0.val, by omega⟩ ⟨3 + k0.val, by omega⟩ (by dsimp only; omega),
            hv_ne ⟨3 * 0 + k0.val, by omega⟩ ⟨6 + 2 * k0.val, by omega⟩ (by dsimp only; omega),
            hv_ne ⟨3 * 0 + k0.val, by omega⟩ ⟨6 + 2 * k0.val + 1, by omega⟩ (by dsimp only; omega)]
        simp
      | 1, _ =>
        rw [hv_ne ⟨3 * 1 + k0.val, by omega⟩ ⟨k0.val, by omega⟩ (by dsimp only; omega),
            hv_eq ⟨3 * 1 + k0.val, by omega⟩ ⟨3 + k0.val, by omega⟩ rfl,
            hv_ne ⟨3 * 1 + k0.val, by omega⟩ ⟨6 + 2 * k0.val, by omega⟩ (by dsimp only; omega),
            hv_ne ⟨3 * 1 + k0.val, by omega⟩ ⟨6 + 2 * k0.val + 1, by omega⟩ (by dsimp only; omega)]
        simp
    rcases (hlin2 _ _ hor).2 with h0 | h1
    · exact ⟨vbasis ⟨k0.val, by omega⟩, by simpa using (hpol_A ⟨0, by omega⟩).trans h0⟩
    · exact ⟨vbasis ⟨3 + k0.val, by omega⟩, by simpa using (hpol_A ⟨1, by omega⟩).trans h1⟩

private theorem q176_embed12 (v : Vec 12) :
    q 176 (ofVec18 (embed12 v)) = block3_2x2 true true true false v := by
  have h1 : q 176 (ofVec18 (embed12 v)) = qVec 176 (embed12 v) := rfl
  rw [h1, qVec_eq_xorFin]
  unfold block3_2x2
  refine xorFin_congr fun k => ?_
  simp only [xorFin, mat3Entry, embed12, Bool.xor_false, Bool.false_and, Bool.true_and]
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ =>
    simp only [Nat.reduceMul, Nat.reduceAdd]
    generalize v ⟨0, by omega⟩ = a0; generalize v ⟨3, by omega⟩ = a1
    generalize v ⟨6, by omega⟩ = b0; generalize v ⟨7, by omega⟩ = b1
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl
  | 1, _ =>
    simp only [Nat.reduceMul, Nat.reduceAdd]
    generalize v ⟨1, by omega⟩ = a0; generalize v ⟨4, by omega⟩ = a1
    generalize v ⟨8, by omega⟩ = b0; generalize v ⟨9, by omega⟩ = b1
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl
  | 2, _ =>
    simp only [Nat.reduceMul, Nat.reduceAdd]
    generalize v ⟨2, by omega⟩ = a0; generalize v ⟨5, by omega⟩ = a1
    generalize v ⟨10, by omega⟩ = b0; generalize v ⟨11, by omega⟩ = b1
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl

private theorem q272_embed12 (v : Vec 12) :
    q 272 (ofVec18 (embed12 v)) = block3_2x2 true false false true v := by
  have h1 : q 272 (ofVec18 (embed12 v)) = qVec 272 (embed12 v) := rfl
  rw [h1, qVec_eq_xorFin]
  unfold block3_2x2
  refine xorFin_congr fun k => ?_
  simp only [xorFin, mat3Entry, embed12, Bool.xor_false, Bool.false_and, Bool.true_and]
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ =>
    simp only [Nat.reduceMul, Nat.reduceAdd]
    generalize v ⟨0, by omega⟩ = a0; generalize v ⟨3, by omega⟩ = a1
    generalize v ⟨6, by omega⟩ = b0; generalize v ⟨7, by omega⟩ = b1
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl
  | 1, _ =>
    simp only [Nat.reduceMul, Nat.reduceAdd]
    generalize v ⟨1, by omega⟩ = a0; generalize v ⟨4, by omega⟩ = a1
    generalize v ⟨8, by omega⟩ = b0; generalize v ⟨9, by omega⟩ = b1
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl
  | 2, _ =>
    simp only [Nat.reduceMul, Nat.reduceAdd]
    generalize v ⟨2, by omega⟩ = a0; generalize v ⟨5, by omega⟩ = a1
    generalize v ⟨10, by omega⟩ = b0; generalize v ⟨11, by omega⟩ = b1
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl

/-- **UNCONDITIONAL ORBIT-19 LOWER BOUND (`pair_176_272_lower8`):**
    By projecting out the 6 inactive variables of `[176, 272]` and applying
    `nonsingular_pair_lower_r_plus_2` at `r = 6`, every unrestricted Boolean XOR–AND
    circuit computing `(q 176, q 272)` requires at least **8 AND gates** (lifting `7 → 8`). -/
theorem pair_176_272_lower8 {k : Nat}
    (p : Program k inputs (outputs [176, 272])) : 8 ≤ k := by
  let f := block3_2x2 true true true false
  let g := block3_2x2 true false false true
  have hpull : Program k (vecInputs 12) (fun h => h = f ∨ h = g) := by
    have hp := programPull p (fun v => ofVec18 (embed12 v)) (C := vecInputs 12) (by
      rintro h ⟨i, hi, rfl⟩
      have hpull_eq : pull (fun v => ofVec18 (embed12 v)) (input i) = fun v => embed12 v ⟨i, hi⟩ :=
        funext fun v => by simp [pull, input, ofVec18_getLsbD _ _ hi]
      rw [hpull_eq]
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
          i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact .konst false
      · exact .konst false
      · exact .konst false
      · exact .base _ ⟨⟨0, by omega⟩, rfl⟩
      · exact .base _ ⟨⟨1, by omega⟩, rfl⟩
      · exact .base _ ⟨⟨2, by omega⟩, rfl⟩
      · exact .base _ ⟨⟨3, by omega⟩, rfl⟩
      · exact .base _ ⟨⟨4, by omega⟩, rfl⟩
      · exact .base _ ⟨⟨5, by omega⟩, rfl⟩
      · exact .konst false
      · exact .base _ ⟨⟨6, by omega⟩, rfl⟩
      · exact .base _ ⟨⟨7, by omega⟩, rfl⟩
      · exact .konst false
      · exact .base _ ⟨⟨8, by omega⟩, rfl⟩
      · exact .base _ ⟨⟨9, by omega⟩, rfl⟩
      · exact .konst false
      · exact .base _ ⟨⟨10, by omega⟩, rfl⟩
      · exact .base _ ⟨⟨11, by omega⟩, rfl⟩)
    refine decode hp ?_
    rintro h (rfl | rfl)
    · exact .base _ ⟨q 176, by simp [outputs, Out], funext fun v => (q176_embed12 v).symm⟩
    · exact .base _ ⟨q 272, by simp [outputs, Out], funext fun v => (q272_embed12 v).symm⟩
  have hfg : plus f g = block3_2x2 false true true true := funext fun v => by
    simp only [plus, f, g, block3_2x2]; rw [← xorFin_xor]
    exact xorFin_congr fun k => by
      cases v ⟨k.val, by omega⟩ <;> cases v ⟨3 + k.val, by omega⟩ <;>
        cases v ⟨6 + 2 * k.val, by omega⟩ <;> cases v ⟨6 + 2 * k.val + 1, by omega⟩ <;> rfl
  have hnd12 : Nondegenerate (plus f g) := by
    rw [hfg]; exact block3_2x2_nondeg false true true true rfl
  exact nonsingular_pair_lower_r_plus_2 (r := 6) (by omega)
    (block3_2x2_quad true true true false) (block3_2x2_quad true false false true)
    (block3_2x2_nondeg true true true false rfl) (block3_2x2_nondeg true false false true rfl)
    hnd12 hpull

private theorem aff_mono {X : Type} {B C : Family X} (hsub : ∀ f, B f → C f)
    {f : Signal X} (hf : Aff B f) : Aff C f := by
  induction hf with
  | konst b => exact .konst b
  | base g hg => exact .base g (hsub g hg)
  | add _ _ ih1 ih2 => exact .add ih1 ih2

/-- **EXPLICIT 9-GATE UPPER BOUND FOR ORBIT 19 (`pair_176_272_upper9`):**
    Three parallel 3-AND Karatsuba blocks compute `(q 176, q 272)` in 9 AND gates,
    trapping Orbit 19 in `[8, 9]`. -/
theorem pair_176_272_upper9 : Nonempty (Program 9 inputs (outputs [176, 272])) := by
  let inF (i : Nat) (hi : i < 18) : Aff inputs (input i) := .base _ ⟨i, hi, rfl⟩
  let g0 := mul (input 3) (input 10)
  let g1 := mul (input 6) (input 11)
  let g2 := mul (plus (input 3) (input 6)) (plus (input 10) (input 11))
  let g3 := mul (input 4) (input 13)
  let g4 := mul (input 7) (input 14)
  let g5 := mul (plus (input 4) (input 7)) (plus (input 13) (input 14))
  let g6 := mul (input 5) (input 16)
  let g7 := mul (input 8) (input 17)
  let g8 := mul (plus (input 5) (input 8)) (plus (input 16) (input 17))
  let B0 := inputs
  let B1 := addWire B0 g0; let B2 := addWire B1 g1; let B3 := addWire B2 g2
  let B4 := addWire B3 g3; let B5 := addWire B4 g4; let B6 := addWire B5 g5
  let B7 := addWire B6 g6; let B8 := addWire B7 g7; let B9 := addWire B8 g8
  have w1 : ∀ {f}, Aff B0 f → Aff B1 f := fun h => aff_mono (fun _ => Or.inl) h
  have w2 : ∀ {f}, Aff B1 f → Aff B2 f := fun h => aff_mono (fun _ => Or.inl) h
  have w3 : ∀ {f}, Aff B2 f → Aff B3 f := fun h => aff_mono (fun _ => Or.inl) h
  have w4 : ∀ {f}, Aff B3 f → Aff B4 f := fun h => aff_mono (fun _ => Or.inl) h
  have w5 : ∀ {f}, Aff B4 f → Aff B5 f := fun h => aff_mono (fun _ => Or.inl) h
  have w6 : ∀ {f}, Aff B5 f → Aff B6 f := fun h => aff_mono (fun _ => Or.inl) h
  have w7 : ∀ {f}, Aff B6 f → Aff B7 f := fun h => aff_mono (fun _ => Or.inl) h
  have w8 : ∀ {f}, Aff B7 f → Aff B8 f := fun h => aff_mono (fun _ => Or.inl) h
  have w9 : ∀ {f}, Aff B8 f → Aff B9 f := fun h => aff_mono (fun _ => Or.inl) h
  have hkar : ∀ a1 a2 b1 b2 : Bool,
      xor (a2 && b2) (xor a1 a2 && xor b1 b2) = xor (xor (a1 && b1) (a1 && b2)) (a2 && b1) := by
    intro a1 a2 b1 b2; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  refine ⟨.gate (inF 3 (by omega)) (inF 10 (by omega))
    (.gate (w1 (inF 6 (by omega))) (w1 (inF 11 (by omega)))
      (.gate (w2 (w1 (.add (inF 3 (by omega)) (inF 6 (by omega)))))
             (w2 (w1 (.add (inF 10 (by omega)) (inF 11 (by omega)))))
        (.gate (w3 (w2 (w1 (inF 4 (by omega))))) (w3 (w2 (w1 (inF 13 (by omega)))))
          (.gate (w4 (w3 (w2 (w1 (inF 7 (by omega)))))) (w4 (w3 (w2 (w1 (inF 14 (by omega))))))
            (.gate (w5 (w4 (w3 (w2 (w1 (.add (inF 4 (by omega)) (inF 7 (by omega))))))))
                   (w5 (w4 (w3 (w2 (w1 (.add (inF 13 (by omega)) (inF 14 (by omega))))))))
              (.gate (w6 (w5 (w4 (w3 (w2 (w1 (inF 5 (by omega))))))))
                     (w6 (w5 (w4 (w3 (w2 (w1 (inF 16 (by omega))))))))
                (.gate (w7 (w6 (w5 (w4 (w3 (w2 (w1 (inF 8 (by omega)))))))))
                       (w7 (w6 (w5 (w4 (w3 (w2 (w1 (inF 17 (by omega)))))))))
                  (.gate (w8 (w7 (w6 (w5 (w4 (w3 (w2 (w1 (.add (inF 5 (by omega)) (inF 8 (by omega)))))))))))
                         (w8 (w7 (w6 (w5 (w4 (w3 (w2 (w1 (.add (inF 16 (by omega)) (inF 17 (by omega)))))))))))
                    (.done ?_)))))))))⟩
  have hg0 : Aff B9 g0 := w9 (w8 (w7 (w6 (w5 (w4 (w3 (w2 (.base _ (Or.inr rfl)))))))))
  have hg1 : Aff B9 g1 := w9 (w8 (w7 (w6 (w5 (w4 (w3 (.base _ (Or.inr rfl))))))))
  have hg2 : Aff B9 g2 := w9 (w8 (w7 (w6 (w5 (w4 (.base _ (Or.inr rfl)))))))
  have hg3 : Aff B9 g3 := w9 (w8 (w7 (w6 (w5 (.base _ (Or.inr rfl))))))
  have hg4 : Aff B9 g4 := w9 (w8 (w7 (w6 (.base _ (Or.inr rfl)))))
  have hg5 : Aff B9 g5 := w9 (w8 (w7 (.base _ (Or.inr rfl))))
  have hg6 : Aff B9 g6 := w9 (w8 (.base _ (Or.inr rfl)))
  have hg7 : Aff B9 g7 := w9 (.base _ (Or.inr rfl))
  have hg8 : Aff B9 g8 := .base _ (Or.inr rfl)
  intro f hf
  simp only [outputs, Out, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl
  · have hq176 : q 176 = plus (plus g1 g2) (plus (plus g4 g5) (plus g7 g8)) := funext fun x => by
      have h176 : q 176 x = xor (port 2 1 x) (xor (port 1 2 x) (port 1 1 x)) := by simp [q, qAux]
      rw [h176]; simp only [port, plus, mul, g1, g2, g4, g5, g7, g8, input]
      rw [hkar (x.getLsbD 3) (x.getLsbD 6) (x.getLsbD 10) (x.getLsbD 11),
          hkar (x.getLsbD 4) (x.getLsbD 7) (x.getLsbD 13) (x.getLsbD 14),
          hkar (x.getLsbD 5) (x.getLsbD 8) (x.getLsbD 16) (x.getLsbD 17)]
      generalize (x.getLsbD 3 && x.getLsbD 10) = a1; generalize (x.getLsbD 3 && x.getLsbD 11) = a2; generalize (x.getLsbD 6 && x.getLsbD 10) = a3
      generalize (x.getLsbD 4 && x.getLsbD 13) = b1; generalize (x.getLsbD 4 && x.getLsbD 14) = b2; generalize (x.getLsbD 7 && x.getLsbD 13) = b3
      generalize (x.getLsbD 5 && x.getLsbD 16) = c1; generalize (x.getLsbD 5 && x.getLsbD 17) = c2; generalize (x.getLsbD 8 && x.getLsbD 16) = c3
      have g : ∀ x1 x2 y1 y2 z1 z2 : Bool,
          xor (xor x1 (xor y1 z1)) (xor x2 (xor y2 z2)) = xor (xor x1 x2) (xor (xor y1 y2) (xor z1 z2)) := by
        intro x1 x2 y1 y2 z1 z2; cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl
      rw [g a2 a1 b2 b1 c2 c1, g a3 (xor a2 a1) b3 (xor b2 b1) c3 (xor c2 c1)]
      have h3 : ∀ u v w : Bool, xor w (xor v u) = xor (xor u v) w := by
        intro u v w; cases u <;> cases v <;> cases w <;> rfl
      rw [h3 a1 a2 a3, h3 b1 b2 b3, h3 c1 c2 c3]
    rw [hq176]; exact .add (.add hg1 hg2) (.add (.add hg4 hg5) (.add hg7 hg8))
  · have hq272 : q 272 = plus (plus g0 g1) (plus (plus g3 g4) (plus g6 g7)) := funext fun x => by
      have h272 : q 272 x = xor (port 2 2 x) (port 1 1 x) := by simp [q, qAux]
      rw [h272]; simp only [port, plus, mul, g0, g1, g3, g4, g6, g7, input]
      generalize (x.getLsbD 3 && x.getLsbD 10) = a0; generalize (x.getLsbD 4 && x.getLsbD 13) = a1
      generalize (x.getLsbD 5 && x.getLsbD 16) = a2; generalize (x.getLsbD 6 && x.getLsbD 11) = b0
      generalize (x.getLsbD 7 && x.getLsbD 14) = b1; generalize (x.getLsbD 8 && x.getLsbD 17) = b2
      cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> rfl
    rw [hq272]; exact .add (.add hg0 hg1) (.add (.add hg3 hg4) (.add hg6 hg7))

/-! #### Orbit 100 (`[92, 140]`): Semisingular `10 ≤ MC` via `semisingular_pair_lower_r_plus_1` -/

/-- Prove `Nondegenerate (qVec m)` from an explicit `3 × 3` inverse matrix `inv` over `F_2`. -/
private theorem qVec_nondeg_of_inv (m : Mask) (inv : Fin 3 → Fin 3 → Bool)
    (hL : ∀ i j : Fin 3, xorFin 3 (fun t => inv i t && mat3Entry m t j) = decide (i = j))
    (hR : ∀ i j : Fin 3, xorFin 3 (fun t => mat3Entry m i t && inv t j) = decide (i = j)) :
    Nondegenerate (qVec m) := by
  intro v hv
  have hex : ∃ idx : Fin 18, v idx = true := by
    refine Classical.byContradiction fun hno => hv (funext fun i => ?_)
    cases hi : v i
    · rfl
    · exact False.elim (hno ⟨i, hi⟩)
  obtain ⟨idx, hidx⟩ := hex
  by_cases hlt : idx.val < 9
  · let k0 : Fin 3 := ⟨idx.val % 3, by omega⟩
    let i0 : Fin 3 := ⟨idx.val / 3, by omega⟩
    let w : Fin 3 → Bool := fun i => v ⟨3 * i.val + k0.val, by omega⟩
    have hwi0 : w i0 = true := by
      dsimp only [w, i0, k0]
      have he : (⟨3 * (idx.val / 3) + idx.val % 3, by omega⟩ : Fin 18) = idx := Fin.ext (by dsimp only; omega)
      rw [he]; exact hidx
    have hexj : ∃ j0 : Fin 3, xorFin 3 (fun i => mat3Entry m i j0 && w i) = true := by
      refine Classical.byContradiction fun hno => ?_
      have hall0 : ∀ j : Fin 3, xorFin 3 (fun i => mat3Entry m i j && w i) = false := fun j => by
        cases hj : xorFin 3 (fun i => mat3Entry m i j && w i)
        · rfl
        · exact False.elim (hno ⟨j, hj⟩)
      have h1 : xorFin 3 (fun j => inv j i0 && xorFin 3 (fun i => mat3Entry m i j && w i)) = false := by
        rw [xorFin_congr (g := fun _ => false) fun j => by rw [hall0 j, Bool.and_false]]
        exact xorFin_zero 3
      have h2 : xorFin 3 (fun j => inv j i0 && xorFin 3 (fun i => mat3Entry m i j && w i)) = w i0 := by
        have ha : xorFin 3 (fun j => inv j i0 && xorFin 3 (fun i => mat3Entry m i j && w i)) =
            xorFin 3 (fun j => xorFin 3 (fun i => (mat3Entry m i j && inv j i0) && w i)) :=
          xorFin_congr fun j => by
            rw [← xorFin_and_left]
            exact xorFin_congr fun i => by cases inv j i0 <;> cases mat3Entry m i j <;> cases w i <;> rfl
        rw [ha, xorFin_comm]
        rw [xorFin_single i0 _ (fun i hii => by
          have hb : xorFin 3 (fun j => (mat3Entry m i j && inv j i0) && w i) =
              (xorFin 3 (fun j => mat3Entry m i j && inv j i0) && w i) := by
            rw [Bool.and_comm, ← xorFin_and_left]; exact xorFin_congr fun j => Bool.and_comm _ _
          rw [hb, hR i i0, decide_eq_false hii, Bool.false_and])]
        have hb : xorFin 3 (fun j => (mat3Entry m i0 j && inv j i0) && w i0) =
            (xorFin 3 (fun j => mat3Entry m i0 j && inv j i0) && w i0) := by
          rw [Bool.and_comm, ← xorFin_and_left]; exact xorFin_congr fun j => Bool.and_comm _ _
        rw [hb, hR i0 i0, decide_eq_true rfl, Bool.true_and]
      rw [h2, hwi0] at h1; cases h1
    obtain ⟨j0, hj0⟩ := hexj
    refine ⟨vbasis ⟨9 + 3 * k0.val + j0.val, by omega⟩, ?_⟩
    rw [polar_qVec]; dsimp only [block3Polar]
    rw [xorFin_single k0 _ (fun k hkk => by
      rw [xorFin_congr fun i => xorFin_congr fun j => ?_]
      · rw [xorFin_congr fun _ => xorFin_zero 3, xorFin_zero 3]
      · have h1 : (⟨9 + 3 * k0.val + j0.val, by omega⟩ : Fin 18) ≠ ⟨3 * i.val + k.val, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
        have h2 : (⟨9 + 3 * k0.val + j0.val, by omega⟩ : Fin 18) ≠ ⟨9 + 3 * k.val + j.val, by omega⟩ := fun e => hkk (Fin.ext (by have := congrArg Fin.val e; dsimp only at this; omega))
        simp [vbasis, h1, h2])]
    rw [← hj0]; refine xorFin_congr fun i => ?_
    rw [xorFin_single j0 _ (fun j hjj => by
      have h1 : (⟨9 + 3 * k0.val + j0.val, by omega⟩ : Fin 18) ≠ ⟨3 * i.val + k0.val, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
      have h2 : (⟨9 + 3 * k0.val + j0.val, by omega⟩ : Fin 18) ≠ ⟨9 + 3 * k0.val + j.val, by omega⟩ := fun e => hjj (Fin.ext (by have := congrArg Fin.val e; dsimp only at this; omega))
      simp [vbasis, h1, h2])]
    have h1 : (⟨9 + 3 * k0.val + j0.val, by omega⟩ : Fin 18) ≠ ⟨3 * i.val + k0.val, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
    simp [vbasis, h1, w, Bool.and_comm]
  · let k0 : Fin 3 := ⟨(idx.val - 9) / 3, by omega⟩
    let j0 : Fin 3 := ⟨(idx.val - 9) % 3, by omega⟩
    let w : Fin 3 → Bool := fun j => v ⟨9 + 3 * k0.val + j.val, by omega⟩
    have hwj0 : w j0 = true := by
      dsimp only [w, j0, k0]
      have he : (⟨9 + 3 * ((idx.val - 9) / 3) + (idx.val - 9) % 3, by omega⟩ : Fin 18) = idx := Fin.ext (by dsimp only; omega)
      rw [he]; exact hidx
    have hexi : ∃ i0 : Fin 3, xorFin 3 (fun j => mat3Entry m i0 j && w j) = true := by
      refine Classical.byContradiction fun hno => ?_
      have hall0 : ∀ i : Fin 3, xorFin 3 (fun j => mat3Entry m i j && w j) = false := fun i => by
        cases hi : xorFin 3 (fun j => mat3Entry m i j && w j)
        · rfl
        · exact False.elim (hno ⟨i, hi⟩)
      have h1 : xorFin 3 (fun i => inv j0 i && xorFin 3 (fun j => mat3Entry m i j && w j)) = false := by
        rw [xorFin_congr (g := fun _ => false) fun i => by rw [hall0 i, Bool.and_false]]
        exact xorFin_zero 3
      have h2 : xorFin 3 (fun i => inv j0 i && xorFin 3 (fun j => mat3Entry m i j && w j)) = w j0 := by
        have ha : xorFin 3 (fun i => inv j0 i && xorFin 3 (fun j => mat3Entry m i j && w j)) =
            xorFin 3 (fun i => xorFin 3 (fun j => (inv j0 i && mat3Entry m i j) && w j)) :=
          xorFin_congr fun i => by
            rw [← xorFin_and_left]
            exact xorFin_congr fun j => by cases inv j0 i <;> cases mat3Entry m i j <;> cases w j <;> rfl
        rw [ha, xorFin_comm]
        rw [xorFin_single j0 _ (fun j hjj => by
          have hb : xorFin 3 (fun i => (inv j0 i && mat3Entry m i j) && w j) =
              (xorFin 3 (fun i => inv j0 i && mat3Entry m i j) && w j) := by
            rw [Bool.and_comm, ← xorFin_and_left]; exact xorFin_congr fun i => Bool.and_comm _ _
          rw [hb, hL j0 j, decide_eq_false (Ne.symm hjj), Bool.false_and])]
        have hb : xorFin 3 (fun i => (inv j0 i && mat3Entry m i j0) && w j0) =
            (xorFin 3 (fun i => inv j0 i && mat3Entry m i j0) && w j0) := by
          rw [Bool.and_comm, ← xorFin_and_left]; exact xorFin_congr fun i => Bool.and_comm _ _
        rw [hb, hL j0 j0, decide_eq_true rfl, Bool.true_and]
      rw [h2, hwj0] at h1; cases h1
    obtain ⟨i0, hi0⟩ := hexi
    refine ⟨vbasis ⟨3 * i0.val + k0.val, by omega⟩, ?_⟩
    rw [polar_qVec]; dsimp only [block3Polar]
    rw [xorFin_single k0 _ (fun k hkk => by
      rw [xorFin_congr fun i => xorFin_congr fun j => ?_]
      · rw [xorFin_congr fun _ => xorFin_zero 3, xorFin_zero 3]
      · have h1 : (⟨3 * i0.val + k0.val, by omega⟩ : Fin 18) ≠ ⟨3 * i.val + k.val, by omega⟩ := fun e => hkk (Fin.ext (by have := congrArg Fin.val e; dsimp only at this; omega))
        have h2 : (⟨3 * i0.val + k0.val, by omega⟩ : Fin 18) ≠ ⟨9 + 3 * k.val + j.val, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
        simp [vbasis, h1, h2])]
    rw [xorFin_single i0 _ (fun i hii => by
      rw [xorFin_congr fun j => ?_]
      · exact xorFin_zero 3
      · have h1 : (⟨3 * i0.val + k0.val, by omega⟩ : Fin 18) ≠ ⟨3 * i.val + k0.val, by omega⟩ := fun e => hii (Fin.ext (by have := congrArg Fin.val e; dsimp only at this; omega))
        have h2 : (⟨3 * i0.val + k0.val, by omega⟩ : Fin 18) ≠ ⟨9 + 3 * k0.val + j.val, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
        simp [vbasis, h1, h2])]
    rw [← hi0]; refine xorFin_congr fun j => ?_
    have h1 : (⟨3 * i0.val + k0.val, by omega⟩ : Fin 18) ≠ ⟨9 + 3 * k0.val + j.val, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
    simp [vbasis, h1, w]

/-- **UNCONDITIONAL ORBIT-100 LOWER BOUND (`pair_92_140_lower10`):**
    `(q 92, q 140)` has nondegenerate `q 92`, `q 140` and non-affine `q 92 ⊕ q 140 = q 208`
    (polar rank 12). By `semisingular_pair_lower_r_plus_1` at `r = 9`, every unrestricted
    Boolean XOR–AND circuit computing `(q 92, q 140)` requires at least **10 AND gates** (lifting `9 → 10`). -/
theorem pair_92_140_lower10 {k : Nat}
    (p : Program k inputs (outputs [92, 140])) : 10 ≤ k := by
  have hpull : Program k (vecInputs 18) (fun h => h = qVec 92 ∨ h = qVec 140) := by
    have hp := programPull p ofVec18 (C := vecInputs 18) (by
      rintro f ⟨i, hi, rfl⟩
      exact .base _ ⟨⟨i, hi⟩, funext fun v => by simp [pull, input, ofVec18_getLsbD _ _ hi]⟩)
    refine decode hp ?_
    rintro h (rfl | rfl)
    · exact .base _ ⟨q 92, by simp [outputs, Out], rfl⟩
    · exact .base _ ⟨q 140, by simp [outputs, Out], rfl⟩
  let inv92 : Fin 3 → Fin 3 → Bool := fun i j =>
    match i.val, j.val with
    | 0, 2 => true | 1, 1 => true | 1, 2 => true | 2, 0 => true | _, _ => false
  let inv140 : Fin 3 → Fin 3 → Bool := fun i j =>
    match i.val, j.val with
    | 0, 1 => true | 1, 2 => true | 2, 0 => true | _, _ => false
  have hnd92 : Nondegenerate (qVec 92) := qVec_nondeg_of_inv 92 inv92 (by decide) (by decide)
  have hnd140 : Nondegenerate (qVec 140) := qVec_nondeg_of_inv 140 inv140 (by decide) (by decide)
  have hfg : plus (qVec 92) (qVec 140) = qVec 208 := funext fun v => by
    have h := congrFun (q_xor 92 140) (ofVec18 v)
    have hmask : ((92 : Mask) ^^^ (140 : Mask)) = (208 : Mask) := by decide
    rw [hmask] at h; exact h.symm
  have hpol_nz : ∃ u v : Vec 18, polar (plus (qVec 92) (qVec 140)) u v = true := by
    refine ⟨vbasis ⟨3, by omega⟩, vbasis ⟨10, by omega⟩, ?_⟩
    rw [hfg, polar_qVec]; decide
  exact semisingular_pair_lower_r_plus_1 (r := 9)
    (qVec_isQuadratic 92) (qVec_isQuadratic 140) hnd92 hnd140 hpol_nz hpull

/-! #### Dim-3 Elimination Lifts From Orbit 19: Orbit 28 (`10 → 11`) & Orbit 76 (`13 → 14`) -/

/-- **UNCONDITIONAL ORBIT-28 LOWER BOUND (`orbit28_lower11`):**
    Eliminating private variables `(x_9, x_{12}, x_{15})` of `q 64` reduces `[64, 176, 272]`
    by 3 gates to Orbit 19 (`[176, 272]`, `≥ 8`), giving **11 ≤ k** (lifting `10 → 11`). -/
theorem orbit28_lower11 {k : Nat}
    (p : Program k inputs (outputs [64, 176, 272])) : 11 ≤ k := by
  let sh : X × PrivateVariables.Bits 3 → X := fun z =>
    z.1 ^^^ (if z.2.1 then 512 else 0) ^^^ (if z.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.1 then 32768 else 0)
  let coeff : X → PrivateVariables.Bits 3 := fun x => (x.getLsbD 6, x.getLsbD 7, x.getLsbD 8, ())
  have hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
    rintro f ⟨i, hi, rfl⟩
    apply PrivateVariables.Aff.signal
    refine ⟨input i, (decide (i = 9), decide (i = 12), decide (i = 15), ()), .signal ⟨i, hi, rfl⟩, ?_⟩
    funext ⟨x, b0, b1, b2, ⟨⟩⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
        i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      cases b0 <;> cases b1 <;> cases b2 <;> simp [pull, sh, PrivateVariables.mix, PrivateVariables.dot, input]
  have hsurj : ∀ t : PrivateVariables.Bits 3, ∃ x : X, coeff x = t := by
    rintro ⟨b0, b1, b2, ⟨⟩⟩
    refine ⟨(if b0 then 64 else 0) ^^^ (if b1 then 128 else 0) ^^^ (if b2 then 256 else 0), ?_⟩
    cases b0 <;> cases b1 <;> cases b2 <;> rfl
  have heq : ∀ x t, q 64 (sh (x, t)) = PrivateVariables.target 3 (q 64) coeff x t := by
    intro x ⟨b0, b1, b2, ⟨⟩⟩
    cases b0 <;> cases b1 <;> cases b2 <;>
      simp [q, qAux, port, sh, PrivateVariables.target, PrivateVariables.dot, coeff]
    all_goals
      generalize x[6] = a0; generalize x[7] = a1; generalize x[8] = a2
      generalize x[9] = c0; generalize x[12] = c1; generalize x[15] = c2
      clear x; revert a0 a1 a2 c0 c1 c2; decide
  have hinv : ∀ f ∈ ([176, 272] : List Mask).map q, ∀ x t, f (sh (x, t)) = f x := by
    intro f hf x ⟨b0, b1, b2, ⟨⟩⟩
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl <;>
      cases b0 <;> cases b1 <;> cases b2 <;> simp [q, qAux, port, sh]
  obtain ⟨r, hr, pr⟩ := eliminate (q 64) (([176, 272] : List Mask).map q) sh coeff hin hsurj heq hinv
    (T := outputs [64, 176, 272]) (Aff.base _ (by simp [outputs, Out]))
    (by
      intro f hf; obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
      apply Aff.base; apply List.mem_map.mpr; refine ⟨m, ?_, rfl⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with rfl | rfl <;> simp) p
  have h8 := pair_176_272_lower8 pr
  omega

/-- **UNCONDITIONAL ORBIT-76 LOWER BOUND (`orbit76_lower14`):**
    Eliminating the 6 private variables `(x_0, x_1, x_2, x_9, x_{12}, x_{15})` of `q 68`
    reduces `[68, 176, 272]` by 6 gates to Orbit 19 (`[176, 272]`, `≥ 8`), giving
    **14 ≤ k** (lifting `13 → 14`). -/
theorem orbit76_lower14 {k : Nat}
    (p : Program k inputs (outputs [68, 176, 272])) : 14 ≤ k := by
  let sh : X × PrivateVariables.Bits 6 → X := fun z =>
    z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^
            (if z.2.2.2.2.1 then 512 else 0) ^^^ (if z.2.2.2.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 32768 else 0)
  let coeff : X → PrivateVariables.Bits 6 := fun x =>
    (x.getLsbD 11, x.getLsbD 14, x.getLsbD 17, x.getLsbD 6, x.getLsbD 7, x.getLsbD 8, ())
  have hsh_bit : ∀ (x : X) (b0 b1 b2 b3 b4 b5 : Bool) (i : Nat), i < 18 →
      (sh (x, (b0, b1, b2, b3, b4, b5, ()))).getLsbD i =
      xor (x.getLsbD i) (if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2
        else if i = 9 then b3 else if i = 12 then b4 else if i = 15 then b5 else false) := by
    intro x b0 b1 b2 b3 b4 b5 i hi
    dsimp only [sh]
    simp only [BitVec.getLsbD_xor]
    have hbit : ∀ (b : Bool) (n pos : Nat), n = 2 ^ pos →
        (if b then (BitVec.ofNat 18 n) else (0 : X)).getLsbD i = (b && decide (i = pos)) := by
      intro b n pos hn; subst hn; cases b
      · simp
      · simp only [↓reduceIte, Bool.true_and, BitVec.getLsbD_ofNat, decide_eq_true hi, Nat.testBit_two_pow]
        by_cases he : i = pos
        · subst he; simp
        · simp [he, Ne.symm he]
    have h0 : (if b0 then (1 : X) else 0).getLsbD i = (b0 && decide (i = 0)) := hbit b0 1 0 rfl
    have h1 : (if b1 then (2 : X) else 0).getLsbD i = (b1 && decide (i = 1)) := hbit b1 2 1 rfl
    have h2 : (if b2 then (4 : X) else 0).getLsbD i = (b2 && decide (i = 2)) := hbit b2 4 2 rfl
    have h3 : (if b3 then (512 : X) else 0).getLsbD i = (b3 && decide (i = 9)) := hbit b3 512 9 rfl
    have h4 : (if b4 then (4096 : X) else 0).getLsbD i = (b4 && decide (i = 12)) := hbit b4 4096 12 rfl
    have h5 : (if b5 then (32768 : X) else 0).getLsbD i = (b5 && decide (i = 15)) := hbit b5 32768 15 rfl
    rw [h0, h1, h2, h3, h4, h5]
    by_cases e0 : i = 0
    · subst e0; simp
    · by_cases e1 : i = 1
      · subst e1; simp
      · by_cases e2 : i = 2
        · subst e2; simp
        · by_cases e9 : i = 9
          · subst e9; simp
          · by_cases e12 : i = 12
            · subst e12; simp
            · by_cases e15 : i = 15
              · subst e15; simp
              · simp [e0, e1, e2, e9, e12, e15]
  have hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
    rintro f ⟨i, hi, rfl⟩
    apply PrivateVariables.Aff.signal
    refine ⟨input i, (decide (i = 0), decide (i = 1), decide (i = 2), decide (i = 9), decide (i = 12), decide (i = 15), ()),
      .signal ⟨i, hi, rfl⟩, ?_⟩
    funext ⟨x, b0, b1, b2, b3, b4, b5, ⟨⟩⟩
    simp only [pull, input, PrivateVariables.mix, PrivateVariables.dot]
    rw [hsh_bit x b0 b1 b2 b3 b4 b5 i hi]
    by_cases e0 : i = 0
    · subst e0; simp
    · by_cases e1 : i = 1
      · subst e1; simp
      · by_cases e2 : i = 2
        · subst e2; simp
        · by_cases e9 : i = 9
          · subst e9; simp
          · by_cases e12 : i = 12
            · subst e12; simp
            · by_cases e15 : i = 15
              · subst e15; simp
              · simp [e0, e1, e2, e9, e12, e15]
  have hsurj : ∀ t : PrivateVariables.Bits 6, ∃ x : X, coeff x = t := by
    rintro ⟨b0, b1, b2, b3, b4, b5, ⟨⟩⟩
    refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^
            (if b3 then 64 else 0) ^^^ (if b4 then 128 else 0) ^^^ (if b5 then 256 else 0), ?_⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
  have heq : ∀ x t, q 68 (sh (x, t)) = PrivateVariables.target 6 (q 68) coeff x t := by
    intro x ⟨b0, b1, b2, b3, b4, b5, ⟨⟩⟩
    have h68 : q 68 = plus (q 4) (q 64) := by
      have h := q_xor 4 64; have hm : ((4 : Mask) ^^^ (64 : Mask)) = (68 : Mask) := by decide
      rw [hm] at h; exact h
    have hq4 : q 4 (sh (x, (b0, b1, b2, b3, b4, b5, ()))) =
        xor (q 4 x) (xor (xor (b0 && x.getLsbD 11) (b1 && x.getLsbD 14)) (b2 && x.getLsbD 17)) := by
      simp only [q, qAux, port, Bool.xor_false]
      rw [hsh_bit _ _ _ _ _ _ _ 0 (by omega), hsh_bit _ _ _ _ _ _ _ 1 (by omega), hsh_bit _ _ _ _ _ _ _ 2 (by omega),
          hsh_bit _ _ _ _ _ _ _ 11 (by omega), hsh_bit _ _ _ _ _ _ _ 14 (by omega), hsh_bit _ _ _ _ _ _ _ 17 (by omega)]
      simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.xor_false]
      generalize x.getLsbD 0 = a0; generalize x.getLsbD 1 = a1; generalize x.getLsbD 2 = a2
      generalize x.getLsbD 11 = c0; generalize x.getLsbD 14 = c1; generalize x.getLsbD 17 = c2
      have h1 : ∀ u v w : Bool, (xor u v && w) = xor (u && w) (v && w) := by
        intro u v w; cases u <;> cases v <;> cases w <;> rfl
      rw [h1 a0 b0 c0, h1 a1 b1 c1, h1 a2 b2 c2]
      generalize (a0 && c0) = p0; generalize (b0 && c0) = q0
      generalize (a1 && c1) = p1; generalize (b1 && c1) = q1
      generalize (a2 && c2) = p2; generalize (b2 && c2) = q2
      cases p0 <;> cases q0 <;> cases p1 <;> cases q1 <;> cases p2 <;> cases q2 <;> rfl
    have hq64 : q 64 (sh (x, (b0, b1, b2, b3, b4, b5, ()))) =
        xor (q 64 x) (xor (xor (b3 && x.getLsbD 6) (b4 && x.getLsbD 7)) (b5 && x.getLsbD 8)) := by
      simp only [q, qAux, port, Bool.xor_false]
      rw [hsh_bit _ _ _ _ _ _ _ 6 (by omega), hsh_bit _ _ _ _ _ _ _ 7 (by omega), hsh_bit _ _ _ _ _ _ _ 8 (by omega),
          hsh_bit _ _ _ _ _ _ _ 9 (by omega), hsh_bit _ _ _ _ _ _ _ 12 (by omega), hsh_bit _ _ _ _ _ _ _ 15 (by omega)]
      simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.xor_false]
      generalize x.getLsbD 6 = c0; generalize x.getLsbD 7 = c1; generalize x.getLsbD 8 = c2
      generalize x.getLsbD 9 = a0; generalize x.getLsbD 12 = a1; generalize x.getLsbD 15 = a2
      have h1 : ∀ u v w : Bool, (w && xor u v) = xor (w && u) (w && v) := by
        intro u v w; cases u <;> cases v <;> cases w <;> rfl
      rw [h1 a0 b3 c0, h1 a1 b4 c1, h1 a2 b5 c2]
      rw [Bool.and_comm c0 b3, Bool.and_comm c1 b4, Bool.and_comm c2 b5]
      generalize (c0 && a0) = p0; generalize (b3 && c0) = q0
      generalize (c1 && a1) = p1; generalize (b4 && c1) = q1
      generalize (c2 && a2) = p2; generalize (b5 && c2) = q2
      cases p0 <;> cases q0 <;> cases p1 <;> cases q1 <;> cases p2 <;> cases q2 <;> rfl
    rw [h68]; simp only [plus, PrivateVariables.target, PrivateVariables.dot, coeff]
    rw [hq4, hq64]
    rw [Bool.and_comm (x.getLsbD 11) b0, Bool.and_comm (x.getLsbD 14) b1, Bool.and_comm (x.getLsbD 17) b2,
        Bool.and_comm (x.getLsbD 6) b3, Bool.and_comm (x.getLsbD 7) b4, Bool.and_comm (x.getLsbD 8) b5]
    generalize q 4 x = v4; generalize q 64 x = v64
    generalize (b0 && x.getLsbD 11) = d0; generalize (b1 && x.getLsbD 14) = d1; generalize (b2 && x.getLsbD 17) = d2
    generalize (b3 && x.getLsbD 6) = d3; generalize (b4 && x.getLsbD 7) = d4; generalize (b5 && x.getLsbD 8) = d5
    have hdot_eq : xor d0 (xor d1 (xor d2 (xor d3 (xor d4 (xor d5 false))))) =
        xor (xor (xor d0 d1) d2) (xor (xor d3 d4) d5) := by
      cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;> cases d4 <;> cases d5 <;> rfl
    rw [hdot_eq]
    generalize xor (xor d0 d1) d2 = w1; generalize xor (xor d3 d4) d5 = w2
    cases v4 <;> cases v64 <;> cases w1 <;> cases w2 <;> rfl
  have hinv : ∀ f ∈ ([176, 272] : List Mask).map q, ∀ x t, f (sh (x, t)) = f x := by
    intro f hf x ⟨b0, b1, b2, b3, b4, b5, ⟨⟩⟩
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl <;>
    · simp only [q, qAux, port, Bool.xor_false]
      rw [hsh_bit _ _ _ _ _ _ _ 3 (by omega), hsh_bit _ _ _ _ _ _ _ 4 (by omega), hsh_bit _ _ _ _ _ _ _ 5 (by omega),
          hsh_bit _ _ _ _ _ _ _ 6 (by omega), hsh_bit _ _ _ _ _ _ _ 7 (by omega), hsh_bit _ _ _ _ _ _ _ 8 (by omega),
          hsh_bit _ _ _ _ _ _ _ 10 (by omega), hsh_bit _ _ _ _ _ _ _ 11 (by omega), hsh_bit _ _ _ _ _ _ _ 13 (by omega),
          hsh_bit _ _ _ _ _ _ _ 14 (by omega), hsh_bit _ _ _ _ _ _ _ 16 (by omega), hsh_bit _ _ _ _ _ _ _ 17 (by omega)]
      simp
  obtain ⟨r, hr, pr⟩ := eliminate (q 68) (([176, 272] : List Mask).map q) sh coeff hin hsurj heq hinv
    (T := outputs [68, 176, 272]) (Aff.base _ (by simp [outputs, Out]))
    (by
      intro f hf; obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
      apply Aff.base; apply List.mem_map.mpr; refine ⟨m, ?_, rfl⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with rfl | rfl <;> simp) p
  have h8 := pair_176_272_lower8 pr
  omega

/-! #### Sharpness Control at `r = 4`: Nondegenerate Pair Computed in `6 = r + 2` Gates -/

def f4Sharp (v : Vec 8) : Bool :=
  xor (xor (v ⟨0, by omega⟩ && v ⟨1, by omega⟩) (v ⟨2, by omega⟩ && v ⟨3, by omega⟩))
      (xor (v ⟨4, by omega⟩ && v ⟨5, by omega⟩) (v ⟨6, by omega⟩ && v ⟨7, by omega⟩))

def g4Sharp (v : Vec 8) : Bool :=
  xor (xor (xor (v ⟨0, by omega⟩ && v ⟨1, by omega⟩) (v ⟨0, by omega⟩ && v ⟨3, by omega⟩))
           (v ⟨2, by omega⟩ && v ⟨1, by omega⟩))
      (xor (xor (v ⟨4, by omega⟩ && v ⟨5, by omega⟩) (v ⟨4, by omega⟩ && v ⟨7, by omega⟩))
           (v ⟨6, by omega⟩ && v ⟨5, by omega⟩))

private def blk2 (m00 m01 m10 m11 a0 b0 a1 b1 : Bool) : Bool :=
  xor (xor (m00 && (a0 && b0)) (m01 && (a0 && b1))) (xor (m10 && (a1 && b0)) (m11 && (a1 && b1)))

private def block2_2x2 (m00 m01 m10 m11 : Bool) (v : Vec 8) : Bool :=
  xor (blk2 m00 m01 m10 m11 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) (v ⟨3, by omega⟩))
      (blk2 m00 m01 m10 m11 (v ⟨4, by omega⟩) (v ⟨5, by omega⟩) (v ⟨6, by omega⟩) (v ⟨7, by omega⟩))

private theorem block2_2x2_nondeg (m00 m01 m10 m11 : Bool)
    (hdet : xor (m00 && m11) (m01 && m10) = true) :
    Nondegenerate (block2_2x2 m00 m01 m10 m11) := by
  intro v hv
  let blk := blk2 m00 m01 m10 m11
  have hpol_blk : ∀ u0 v0 u1 v1 a0 b0 a1 b1 : Bool,
      xor (xor (blk (xor u0 a0) (xor v0 b0) (xor u1 a1) (xor v1 b1)) (blk u0 v0 u1 v1))
          (xor (blk a0 b0 a1 b1) (blk false false false false)) =
      xor (xor (m00 && xor (u0 && b0) (a0 && v0)) (m01 && xor (u0 && b1) (a0 && v1)))
          (xor (m10 && xor (u1 && b0) (a1 && v0)) (m11 && xor (u1 && b1) (a1 && v1))) := by
    intro u0 v0 u1 v1 a0 b0 a1 b1
    have hmon : ∀ (c u v a b : Bool),
        xor (xor (c && (xor u a && xor v b)) (c && (u && v))) (xor (c && (a && b)) (c && (false && false))) =
        (c && xor (u && b) (a && v)) := by
      intro c u v a b; cases c <;> cases u <;> cases v <;> cases a <;> cases b <;> rfl
    have h4x : ∀ p0 q0 r0 s0 p1 q1 r1 s1 p2 q2 r2 s2 p3 q3 r3 s3 : Bool,
        xor (xor (xor (xor p0 q0) (xor r0 s0)) (xor (xor p1 q1) (xor r1 s1)))
            (xor (xor (xor p2 q2) (xor r2 s2)) (xor (xor p3 q3) (xor r3 s3))) =
        xor (xor (xor (xor p0 p1) (xor p2 p3)) (xor (xor q0 q1) (xor q2 q3)))
            (xor (xor (xor r0 r1) (xor r2 r3)) (xor (xor s0 s1) (xor s2 s3))) := by
      intro p0 q0 r0 s0 p1 q1 r1 s1 p2 q2 r2 s2 p3 q3 r3 s3
      have h2x : ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
        intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
      rw [h2x (xor p0 q0) (xor r0 s0) (xor p1 q1) (xor r1 s1),
          h2x (xor p2 q2) (xor r2 s2) (xor p3 q3) (xor r3 s3),
          h2x (xor (xor p0 q0) (xor p1 q1)) (xor (xor r0 s0) (xor r1 s1))
              (xor (xor p2 q2) (xor p3 q3)) (xor (xor r2 s2) (xor r3 s3)),
          h2x p0 q0 p1 q1, h2x p2 q2 p3 q3, h2x (xor p0 p1) (xor q0 q1) (xor p2 p3) (xor q2 q3),
          h2x r0 s0 r1 s1, h2x r2 s2 r3 s3, h2x (xor r0 r1) (xor s0 s1) (xor r2 r3) (xor s2 s3)]
    dsimp only [blk, blk2]; rw [h4x, hmon, hmon, hmon, hmon]
  have h4 : ∀ (a0 b0 a1 b1 : Bool), (a0 || b0 || a1 || b1) = true →
      ∃ (u0 v0 u1 v1 : Bool),
        xor (xor (blk (xor u0 a0) (xor v0 b0) (xor u1 a1) (xor v1 b1)) (blk u0 v0 u1 v1))
            (xor (blk a0 b0 a1 b1) (blk false false false false)) = true := by
    intro a0 b0 a1 b1 hnz
    by_cases ha : (a0 || a1) = true
    · have hpair : xor (m00 && a0) (m10 && a1) = true ∨ xor (m01 && a0) (m11 && a1) = true := by
        cases m00 <;> cases m01 <;> cases m10 <;> cases m11 <;> cases a0 <;> cases a1 <;> simp at hdet ha ⊢
      rcases hpair with hp | hp
      · exact ⟨false, true, false, false, by rw [hpol_blk]; simpa using hp⟩
      · exact ⟨false, false, false, true, by rw [hpol_blk]; simpa using hp⟩
    · have hb : (b0 || b1) = true := by cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> simp at ha hnz ⊢
      have hpair : xor (m00 && b0) (m01 && b1) = true ∨ xor (m10 && b0) (m11 && b1) = true := by
        cases m00 <;> cases m01 <;> cases m10 <;> cases m11 <;> cases b0 <;> cases b1 <;> simp at hdet hb ⊢
      rcases hpair with hp | hp
      · exact ⟨true, false, false, false, by rw [hpol_blk]; simpa using hp⟩
      · exact ⟨false, false, true, false, by rw [hpol_blk]; simpa using hp⟩
  by_cases hlo : (v ⟨0, by omega⟩ || v ⟨1, by omega⟩ || v ⟨2, by omega⟩ || v ⟨3, by omega⟩) = true
  · obtain ⟨u0, v0, u1, v1, hw⟩ := h4 _ _ _ _ hlo
    let u : Vec 8 := fun i => match i.val with | 0 => u0 | 1 => v0 | 2 => u1 | 3 => v1 | _ => false
    refine ⟨u, ?_⟩
    simp only [polar, block2_2x2, vxor, vzero, u, Bool.false_xor]
    dsimp only [blk] at hw
    generalize blk2 m00 m01 m10 m11 (xor u0 (v ⟨0, by omega⟩)) (xor v0 (v ⟨1, by omega⟩)) (xor u1 (v ⟨2, by omega⟩)) (xor v1 (v ⟨3, by omega⟩)) = p1 at hw ⊢
    generalize blk2 m00 m01 m10 m11 u0 v0 u1 v1 = p2 at hw ⊢
    generalize blk2 m00 m01 m10 m11 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) (v ⟨3, by omega⟩) = p3 at hw ⊢
    generalize blk2 m00 m01 m10 m11 false false false false = p4 at hw ⊢
    generalize blk2 m00 m01 m10 m11 (v ⟨4, by omega⟩) (v ⟨5, by omega⟩) (v ⟨6, by omega⟩) (v ⟨7, by omega⟩) = q1
    cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> cases q1 <;> simp at hw ⊢
  · have hhi : (v ⟨4, by omega⟩ || v ⟨5, by omega⟩ || v ⟨6, by omega⟩ || v ⟨7, by omega⟩) = true := by
      refine Classical.byContradiction fun hno => hv (funext fun i => ?_)
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hlo hno
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => exact hlo.1.1.1
      | 1, _ => exact hlo.1.1.2
      | 2, _ => exact hlo.1.2
      | 3, _ => exact hlo.2
      | 4, _ => exact hno.1.1.1
      | 5, _ => exact hno.1.1.2
      | 6, _ => exact hno.1.2
      | 7, _ => exact hno.2
    obtain ⟨u0, v0, u1, v1, hw⟩ := h4 _ _ _ _ hhi
    let u : Vec 8 := fun i => match i.val with | 4 => u0 | 5 => v0 | 6 => u1 | 7 => v1 | _ => false
    refine ⟨u, ?_⟩
    simp only [polar, block2_2x2, vxor, vzero, u, Bool.false_xor]
    dsimp only [blk] at hw
    generalize blk2 m00 m01 m10 m11 (xor u0 (v ⟨4, by omega⟩)) (xor v0 (v ⟨5, by omega⟩)) (xor u1 (v ⟨6, by omega⟩)) (xor v1 (v ⟨7, by omega⟩)) = p1 at hw ⊢
    generalize blk2 m00 m01 m10 m11 u0 v0 u1 v1 = p2 at hw ⊢
    generalize blk2 m00 m01 m10 m11 (v ⟨4, by omega⟩) (v ⟨5, by omega⟩) (v ⟨6, by omega⟩) (v ⟨7, by omega⟩) = p3 at hw ⊢
    generalize blk2 m00 m01 m10 m11 false false false false = p4 at hw ⊢
    generalize blk2 m00 m01 m10 m11 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) (v ⟨3, by omega⟩) = q1
    cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> cases q1 <;> simp at hw ⊢

/-- **SHARPNESS CONTROL AT `r = 4` (`r4_nonsingular_pair_upper6`):**
    On `Vec 8` (`r = 4`), `(f4Sharp, g4Sharp)` is a nondegenerate quadratic pair
    (`f4Sharp`, `g4Sharp`, and `f4Sharp ⊕ g4Sharp` are ALL nondegenerate), yet it is
    computed by an explicit **6-gate** (`r + 2`) Boolean XOR–AND circuit. Thus `r + 3`
    fails at `r = 4`, showing that the threshold in `nonsingular_pair_lower_r_plus_3` is real. -/
theorem r4_nonsingular_pair_upper6 :
    IsQuadratic f4Sharp ∧ IsQuadratic g4Sharp ∧
    Nondegenerate f4Sharp ∧ Nondegenerate g4Sharp ∧ Nondegenerate (plus f4Sharp g4Sharp) ∧
    Nonempty (Program 6 (vecInputs 8) (fun h => h = f4Sharp ∨ h = g4Sharp)) := by
  have hmul_q : ∀ (a b : Fin 8), IsQuadratic (fun v : Vec 8 => v a && v b) := fun a b => by
    have heq : (fun v : Vec 8 => v a && v b) =
        fun v => xor false (vdot (vbasis a) v) && xor false (vdot (vbasis b) v) :=
      funext fun v => by simp [vdot_vbasis_left]
    rw [heq]; exact quad_mul_affine false false (vbasis a) (vbasis b)
  have hqf : IsQuadratic f4Sharp :=
    quad_plus (quad_plus (hmul_q _ _) (hmul_q _ _)) (quad_plus (hmul_q _ _) (hmul_q _ _))
  have hqg : IsQuadratic g4Sharp :=
    quad_plus (quad_plus (quad_plus (hmul_q _ _) (hmul_q _ _)) (hmul_q _ _))
              (quad_plus (quad_plus (hmul_q _ _) (hmul_q _ _)) (hmul_q _ _))
  have hndf : Nondegenerate f4Sharp := by
    have heq : f4Sharp = block2_2x2 true false false true := funext fun v => by simp [f4Sharp, block2_2x2, blk2]
    rw [heq]; exact block2_2x2_nondeg true false false true rfl
  have hndg : Nondegenerate g4Sharp := by
    have heq : g4Sharp = block2_2x2 true true true false := funext fun v => by simp [g4Sharp, block2_2x2, blk2]
    rw [heq]; exact block2_2x2_nondeg true true true false rfl
  have hndfg : Nondegenerate (plus f4Sharp g4Sharp) := by
    have heq : plus f4Sharp g4Sharp = block2_2x2 false true true true := funext fun v => by
      simp only [plus, f4Sharp, g4Sharp, block2_2x2, blk2, Bool.false_and, Bool.true_and, Bool.false_xor]
      have hblk : ∀ a b c d : Bool,
          xor (xor a d) (xor (xor a b) c) = xor b (xor c d) := by
        intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
      have h1 := hblk (v ⟨0, by omega⟩ && v ⟨1, by omega⟩) (v ⟨0, by omega⟩ && v ⟨3, by omega⟩)
        (v ⟨2, by omega⟩ && v ⟨1, by omega⟩) (v ⟨2, by omega⟩ && v ⟨3, by omega⟩)
      have h2 := hblk (v ⟨4, by omega⟩ && v ⟨5, by omega⟩) (v ⟨4, by omega⟩ && v ⟨7, by omega⟩)
        (v ⟨6, by omega⟩ && v ⟨5, by omega⟩) (v ⟨6, by omega⟩ && v ⟨7, by omega⟩)
      generalize xor (v ⟨0, by omega⟩ && v ⟨1, by omega⟩) (v ⟨2, by omega⟩ && v ⟨3, by omega⟩) = u1 at h1 ⊢
      generalize xor (xor (v ⟨0, by omega⟩ && v ⟨1, by omega⟩) (v ⟨0, by omega⟩ && v ⟨3, by omega⟩)) (v ⟨2, by omega⟩ && v ⟨1, by omega⟩) = u2 at h1 ⊢
      generalize xor (v ⟨4, by omega⟩ && v ⟨5, by omega⟩) (v ⟨6, by omega⟩ && v ⟨7, by omega⟩) = w1 at h2 ⊢
      generalize xor (xor (v ⟨4, by omega⟩ && v ⟨5, by omega⟩) (v ⟨4, by omega⟩ && v ⟨7, by omega⟩)) (v ⟨6, by omega⟩ && v ⟨5, by omega⟩) = w2 at h2 ⊢
      rw [← h1, ← h2]; cases u1 <;> cases u2 <;> cases w1 <;> cases w2 <;> rfl
    rw [heq]; exact block2_2x2_nondeg false true true true rfl
  -- Explicit 6-gate circuit (2 copies of 3-AND Karatsuba):
  let xF (i : Fin 8) : Signal (Vec 8) := fun v => v i
  let inF (i : Fin 8) : Aff (vecInputs 8) (xF i) := .base _ ⟨i, rfl⟩
  let g0 := mul (xF ⟨0, by omega⟩) (xF ⟨1, by omega⟩)
  let g1 := mul (xF ⟨2, by omega⟩) (xF ⟨3, by omega⟩)
  let g2 := mul (plus (xF ⟨0, by omega⟩) (xF ⟨2, by omega⟩)) (plus (xF ⟨1, by omega⟩) (xF ⟨3, by omega⟩))
  let g3 := mul (xF ⟨4, by omega⟩) (xF ⟨5, by omega⟩)
  let g4 := mul (xF ⟨6, by omega⟩) (xF ⟨7, by omega⟩)
  let g5 := mul (plus (xF ⟨4, by omega⟩) (xF ⟨6, by omega⟩)) (plus (xF ⟨5, by omega⟩) (xF ⟨7, by omega⟩))
  let B0 := vecInputs 8
  let B1 := addWire B0 g0; let B2 := addWire B1 g1; let B3 := addWire B2 g2
  let B4 := addWire B3 g3; let B5 := addWire B4 g4; let B6 := addWire B5 g5
  have w1 : ∀ {f}, Aff B0 f → Aff B1 f := fun h => aff_mono (fun _ => Or.inl) h
  have w2 : ∀ {f}, Aff B1 f → Aff B2 f := fun h => aff_mono (fun _ => Or.inl) h
  have w3 : ∀ {f}, Aff B2 f → Aff B3 f := fun h => aff_mono (fun _ => Or.inl) h
  have w4 : ∀ {f}, Aff B3 f → Aff B4 f := fun h => aff_mono (fun _ => Or.inl) h
  have w5 : ∀ {f}, Aff B4 f → Aff B5 f := fun h => aff_mono (fun _ => Or.inl) h
  have w6 : ∀ {f}, Aff B5 f → Aff B6 f := fun h => aff_mono (fun _ => Or.inl) h
  have hprog : Program 6 (vecInputs 8) (fun h => h = f4Sharp ∨ h = g4Sharp) :=
    .gate (inF ⟨0, by omega⟩) (inF ⟨1, by omega⟩)
      (.gate (w1 (inF ⟨2, by omega⟩)) (w1 (inF ⟨3, by omega⟩))
        (.gate (w2 (w1 (.add (inF ⟨0, by omega⟩) (inF ⟨2, by omega⟩))))
               (w2 (w1 (.add (inF ⟨1, by omega⟩) (inF ⟨3, by omega⟩))))
          (.gate (w3 (w2 (w1 (inF ⟨4, by omega⟩)))) (w3 (w2 (w1 (inF ⟨5, by omega⟩))))
            (.gate (w4 (w3 (w2 (w1 (inF ⟨6, by omega⟩))))) (w4 (w3 (w2 (w1 (inF ⟨7, by omega⟩)))))
              (.gate (w5 (w4 (w3 (w2 (w1 (.add (inF ⟨4, by omega⟩) (inF ⟨6, by omega⟩)))))))
                     (w5 (w4 (w3 (w2 (w1 (.add (inF ⟨5, by omega⟩) (inF ⟨7, by omega⟩)))))))
                (.done (by
                  have hg0 : Aff B6 g0 := w6 (w5 (w4 (w3 (w2 (.base _ (Or.inr rfl))))))
                  have hg1 : Aff B6 g1 := w6 (w5 (w4 (w3 (.base _ (Or.inr rfl)))))
                  have hg2 : Aff B6 g2 := w6 (w5 (w4 (.base _ (Or.inr rfl))))
                  have hg3 : Aff B6 g3 := w6 (w5 (.base _ (Or.inr rfl)))
                  have hg4 : Aff B6 g4 := w6 (.base _ (Or.inr rfl))
                  have hg5 : Aff B6 g5 := .base _ (Or.inr rfl)
                  rintro h (rfl | rfl)
                  · exact .add (.add hg0 hg1) (.add hg3 hg4)
                  · have hgeq : g4Sharp = plus (plus g1 g2) (plus g4 g5) := funext fun v => by
                      simp only [g4Sharp, plus, mul, g1, g2, g4, g5, xF]
                      have hk : ∀ a0 b0 a1 b1 : Bool,
                          xor (xor (a0 && b0) (a0 && b1)) (a1 && b0) = xor (a1 && b1) (xor a0 a1 && xor b0 b1) := by
                        intro a0 b0 a1 b1; cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> rfl
                      rw [hk (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) (v ⟨3, by omega⟩),
                          hk (v ⟨4, by omega⟩) (v ⟨5, by omega⟩) (v ⟨6, by omega⟩) (v ⟨7, by omega⟩)]
                    rw [hgeq]; exact .add (.add hg1 hg2) (.add hg4 hg5))))))))
  exact ⟨hqf, hqg, hndf, hndg, hndfg, ⟨hprog⟩⟩

end ConcreteLifts

#print axioms semisingular_pair_lower_r_plus_1
#print axioms nonsingular_pair_lower_r_plus_3
#print axioms pair_123_174_lower12
#print axioms orbit191_94_266_lower12
#print axioms gf8_triple_95_161_267_lower13
#print axioms pair_176_272_lower8
#print axioms pair_176_272_upper9
#print axioms pair_92_140_lower10
#print axioms orbit28_lower11
#print axioms orbit76_lower14
#print axioms r4_nonsingular_pair_upper6

end BeyondStrassen.SurplusOneRigidity
