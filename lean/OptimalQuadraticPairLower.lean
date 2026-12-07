import Restriction
import CompatibleGlobalDualNorm
import ThreeByThreeLowerModel

/-! # Pure-Algebra Lower Bound `MC(f, g) ≥ r + 2` for Nonsingular Quadratic Pairs (`r ≥ 3`)
    and Unconditional `11 ≤ MC(q 123, q 174)`

    100% pure-algebra, zero-search proof in Lean 4's kernel (zero `sorry`, zero `native_decide`,
    standard axioms `[propext, Classical.choice, Quot.sound]` only):

    1. **Optimal Scalar Saturation (`optimal_scalar_saturation`):**
       Any unrestricted `r`-gate XOR–AND circuit on `2r` variables computing a nonsingular
       quadratic form `h₀` (polar rank `2r`) has ZERO nonlinear feedback — every gate is a
       raw-affine product `ℓ_{2i} · ℓ_{2i+1}` of `2r` linearly independent raw affine forms,
       and `h₀` equals the XOR of all `r` products modulo raw affine terms.
    2. **Quadratic Gauss-Sum & Disjoint-Subspace Kernel Bound (`gauss_sum_sq_le`,
       `ker_card_le_pow`):**
       For any prefix decoder `a = ∑_{i ∈ S} g_i ⊕ aff`, `R = h₁ ⊕ a` satisfies
       `|ker(B_R)| · 4^(r - |S|) ≤ 4^r` (via `h₁`) and `|ker(B_R)| · 4^|S| ≤ 4^r`
       (via `h₀ ⊕ h₁`), hence `|ker(B_R)| ≤ 2^r` and `(Corr(h₁, a))^2 ≤ 2^(3r)`.
    3. **General Nonsingular Pair Theorem (`nonsingular_pair_lower_r_plus_2`):**
       For every `r ≥ 3` and ANY two quadratic forms `f, g : Vec (2*r) → Bool` such that
       `f`, `g`, and `f ⊕ g` are all nondegenerate, every unrestricted circuit computing
       `(f, g)` requires at least `r + 2` AND gates (since one remaining gate gives
       `2^(4r) ≤ 4 · 2^(3r) = 2^(3r + 2)`, contradicting `r ≥ 3`).
    4. **Concrete `3 × 3` Target (`pair_123_174_lower11`):**
       Specializing to `r = 9` on `ThreeByThreeLower.q 123` and `q 174` gives
       unconditional `11 ≤ k` for every `Program k inputs (outputs [123, 174])`. -/
namespace BeyondStrassen.OptimalQuadraticPairLower

open Restriction
open CompatibleGlobalDualNorm

/-! ### 1. Finite Vector Space `Vec m = Fin m → Bool` and `xorFin` -/

abbrev Vec (m : Nat) := Fin m → Bool

def vzero {m : Nat} : Vec m := fun _ => false

def vxor {m : Nat} (u v : Vec m) : Vec m := fun i => xor (u i) (v i)

def vscale {m : Nat} (b : Bool) (v : Vec m) : Vec m := fun i => b && v i

def vbasis {m : Nat} (i : Fin m) : Vec m := fun j => decide (i = j)

def xorFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (f ⟨0, Nat.zero_lt_succ n⟩) (xorFin n (fun i => f i.succ))

def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ && allFin n (fun i => f i.succ)

def vdot {m : Nat} (u v : Vec m) : Bool := xorFin m (fun i => u i && v i)

def vxorFin {m : Nat} (n : Nat) (F : Fin n → Vec m) : Vec m :=
  fun k => xorFin n (fun i => F i k)

theorem vxor_comm {m : Nat} (u v : Vec m) : vxor u v = vxor v u :=
  funext fun i => Bool.xor_comm (u i) (v i)

theorem vxor_assoc {m : Nat} (u v w : Vec m) : vxor (vxor u v) w = vxor u (vxor v w) :=
  funext fun i => Bool.xor_assoc (u i) (v i) (w i)

theorem vxor_zero_left {m : Nat} (u : Vec m) : vxor vzero u = u :=
  funext fun i => Bool.false_xor (u i)

theorem vxor_zero_right {m : Nat} (u : Vec m) : vxor u vzero = u :=
  funext fun i => Bool.xor_false (u i)

theorem vxor_self {m : Nat} (u : Vec m) : vxor u u = vzero :=
  funext fun i => Bool.xor_self (u i)

theorem vxor_eq_zero_iff {m : Nat} (u v : Vec m) : vxor u v = vzero ↔ u = v := by
  constructor
  · intro h; funext i
    have hi := congrFun h i
    simp only [vxor, vzero] at hi
    cases h1 : u i <;> cases h2 : v i <;> simp [h1, h2] at hi ⊢
  · rintro rfl; exact vxor_self u

theorem vscale_false {m : Nat} (v : Vec m) : vscale false v = vzero :=
  funext fun _ => rfl

theorem vscale_true {m : Nat} (v : Vec m) : vscale true v = v :=
  funext fun i => Bool.true_and (v i)

theorem xorFin_zero (n : Nat) : xorFin n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [xorFin, ih]

theorem xorFin_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    xorFin n f = xorFin n g := by
  have : f = g := funext h
  rw [this]

theorem xorFin_xor (n : Nat) (f g : Fin n → Bool) :
    xorFin n (fun i => xor (f i) (g i)) = xor (xorFin n f) (xorFin n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorFin, ih]
    generalize f ⟨0, Nat.zero_lt_succ n⟩ = a
    generalize g ⟨0, Nat.zero_lt_succ n⟩ = b
    generalize xorFin n (fun i => f i.succ) = c
    generalize xorFin n (fun i => g i.succ) = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xorFin_and_left (n : Nat) (b : Bool) (f : Fin n → Bool) :
    xorFin n (fun i => b && f i) = (b && xorFin n f) := by
  cases b
  · simpa using xorFin_zero n
  · simp only [Bool.true_and]

theorem xorFin_last (n : Nat) (F : Fin (n + 1) → Bool) :
    xorFin (n + 1) F = xor (xorFin n (fun i => F i.castSucc)) (F ⟨n, Nat.lt_succ_self n⟩) := by
  induction n with
  | zero => simp [xorFin]
  | succ n ih =>
    change xor (F ⟨0, Nat.zero_lt_succ (n + 1)⟩) (xorFin (n + 1) (fun i => F i.succ)) =
      xor (xor (F ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).castSucc)) (xorFin n (fun i => F i.succ.castSucc)))
          (F ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
    rw [ih (fun i => F i.succ), Bool.xor_assoc]
    rfl

theorem xorFin_single {n : Nat} (i0 : Fin n) (f : Fin n → Bool)
    (h0 : ∀ i : Fin n, i ≠ i0 → f i = false) :
    xorFin n f = f i0 := by
  induction n with
  | zero => exact i0.elim0
  | succ n ih =>
    revert h0
    refine Fin.cases ?_ ?_ i0
    · intro h0
      simp only [xorFin]
      have hrest : xorFin n (fun i => f i.succ) = false := by
        rw [xorFin_congr (fun i => h0 i.succ (Fin.succ_ne_zero i))]
        exact xorFin_zero n
      rw [hrest, Bool.xor_false]
      rfl
    · intro j h0
      simp only [xorFin]
      have hhead : f ⟨0, Nat.zero_lt_succ n⟩ = false := h0 0 (Fin.succ_ne_zero j).symm
      rw [hhead, Bool.false_xor]
      exact ih j (fun i => f i.succ) (fun i hi => h0 i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

theorem xorFin_comm (n m : Nat) (f : Fin n → Fin m → Bool) :
    xorFin n (fun i => xorFin m (fun j => f i j)) =
    xorFin m (fun j => xorFin n (fun i => f i j)) := by
  induction n with
  | zero => simp [xorFin, xorFin_zero]
  | succ n ih =>
    simp only [xorFin, ih]
    rw [← xorFin_xor]

theorem allFin_true_iff {n : Nat} {f : Fin n → Bool} :
    allFin n f = true ↔ ∀ i : Fin n, f i = true := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | succ n ih =>
    simp only [allFin, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hs⟩ i
      refine Fin.cases h0 hs i
    · intro h
      exact ⟨h ⟨0, Nat.zero_lt_succ n⟩, fun i => h i.succ⟩

theorem vdot_zero_left {m : Nat} (v : Vec m) : vdot vzero v = false := by
  simp only [vdot, vzero, Bool.false_and]; exact xorFin_zero m

theorem vdot_zero_right {m : Nat} (u : Vec m) : vdot u vzero = false := by
  simp only [vdot, vzero, Bool.and_false]; exact xorFin_zero m

theorem vdot_xor_left {m : Nat} (u1 u2 v : Vec m) :
    vdot (vxor u1 u2) v = xor (vdot u1 v) (vdot u2 v) := by
  simp only [vdot, vxor]
  rw [← xorFin_xor]
  exact xorFin_congr fun i => by cases u1 i <;> cases u2 i <;> cases v i <;> rfl

theorem vdot_xor_right {m : Nat} (u v1 v2 : Vec m) :
    vdot u (vxor v1 v2) = xor (vdot u v1) (vdot u v2) := by
  simp only [vdot, vxor]
  rw [← xorFin_xor]
  exact xorFin_congr fun i => by cases u i <;> cases v1 i <;> cases v2 i <;> rfl

theorem vdot_vbasis_right {m : Nat} (u : Vec m) (j : Fin m) :
    vdot u (vbasis j) = u j := by
  simp only [vdot, vbasis]
  rw [xorFin_single j]
  · simp
  · intro i hi
    have hne : ¬ (j = i) := fun h => hi h.symm
    simp [hne]

theorem vdot_vbasis_left {m : Nat} (i : Fin m) (v : Vec m) :
    vdot (vbasis i) v = v i := by
  simp only [vdot, vbasis]
  rw [xorFin_single i]
  · simp
  · intro j hj
    have hne : ¬ (i = j) := fun h => hj h.symm
    simp [hne]

theorem vec_eq_vxorFin_vbasis {m : Nat} (v : Vec m) :
    v = vxorFin m (fun i => vscale (v i) (vbasis i)) := by
  funext j
  simp only [vxorFin, vscale, vbasis]
  rw [xorFin_single j]
  · simp
  · intro i hi
    have hne : ¬ (i = j) := hi
    simp [hne]

theorem vxorFin_zero {m : Nat} (n : Nat) :
    vxorFin (m := m) n (fun _ => vzero) = vzero :=
  funext fun _ => xorFin_zero n

theorem vxorFin_congr {m n : Nat} {F G : Fin n → Vec m} (h : ∀ i, F i = G i) :
    vxorFin n F = vxorFin n G :=
  funext fun k => xorFin_congr fun i => congrFun (h i) k

theorem vxorFin_single {m n : Nat} (i0 : Fin n) (F : Fin n → Vec m)
    (h0 : ∀ i : Fin n, i ≠ i0 → F i = vzero) :
    vxorFin n F = F i0 :=
  funext fun k => xorFin_single i0 (fun i => F i k) (fun i hi => congrFun (h0 i hi) k)

def vec_decEq {m : Nat} (u v : Vec m) : Decidable (u = v) :=
  if h : allFin m (fun i => decide (u i = v i)) = true then
    isTrue (funext fun i => of_decide_eq_true (allFin_true_iff.mp h i))
  else
    isFalse (fun heq => h (allFin_true_iff.mpr fun i => decide_eq_true (congrFun heq i)))

local instance {m : Nat} : DecidableEq (Vec m) := vec_decEq

/-! ### 2. `NoDup`, Complete Cube `allVec m`, and Linear Bijection Inverse -/

inductive NoDup {α : Type} : List α → Prop
  | nil : NoDup []
  | cons {a : α} {l : List α} : a ∉ l → NoDup l → NoDup (a :: l)

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : NoDup l) :
    NoDup (l.filter p) := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih =>
    simp only [List.filter_cons]
    cases p _
    · exact ih
    · exact .cons (fun hmem => ha (List.mem_filter.mp hmem).1) ih

theorem nodup_append {α : Type} {l1 l2 : List α}
    (h1 : NoDup l1) (h2 : NoDup l2) (hdisj : ∀ a, a ∈ l1 → a ∉ l2) :
    NoDup (l1 ++ l2) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih =>
    refine .cons (fun hmem => ?_) (ih (fun x hx => hdisj x (.tail _ hx)))
    rcases List.mem_append.mp hmem with h | h
    · exact ha h
    · exact hdisj _ (.head _) h

theorem nodup_map {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (h : NoDup l) : NoDup (l.map f) := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih =>
    refine .cons (fun hmem => ?_) ih
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem
    have := hinj x _ heq
    subst this
    exact ha hx

private theorem mem_erase_of_ne [DecidableEq α] {a b : α} {l : List α}
    (hmem : b ∈ l) (hne : b ≠ a) : b ∈ l.erase a := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.erase_cons]
    by_cases hxa : x = a
    · subst hxa
      simp only [beq_self_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact absurd rfl hne
      · exact htl
    · have hb : (x == a) = false := beq_false_of_ne hxa
      simp only [hb]
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact .head _
      · exact .tail _ (ih htl)

private theorem length_erase_of_mem [DecidableEq α] {a : α} {l : List α}
    (hmem : a ∈ l) : (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.erase_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · have hb : (x == a) = false := beq_false_of_ne hxa
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact absurd rfl hxa
      · have := ih htl; omega

theorem nodup_length_le [DecidableEq α] {l1 l2 : List α}
    (h1 : NoDup l1) (hsub : ∀ a ∈ l1, a ∈ l2) : l1.length ≤ l2.length := by
  induction h1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | @cons a l1 ha _ ih =>
    have hamem : a ∈ l2 := hsub a (.head _)
    have hsub' : ∀ b ∈ l1, b ∈ l2.erase a := fun b hb =>
      mem_erase_of_ne (hsub b (.tail _ hb)) (fun heq => ha (heq ▸ hb))
    have hle := ih hsub'
    have her := length_erase_of_mem hamem
    simp only [List.length_cons]
    omega

theorem nodup_eq_length_mem [DecidableEq α] {l1 l2 : List α}
    (h1 : NoDup l1) (hsub : ∀ a ∈ l1, a ∈ l2) (hlen : l1.length = l2.length) :
    ∀ b ∈ l2, b ∈ l1 := by
  intro b hb
  by_cases h : b ∈ l1
  · exact h
  · exfalso
    have hle := nodup_length_le (.cons h h1) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hb
      · exact hsub x htl)
    simp only [List.length_cons] at hle
    omega

def vcons {m : Nat} (b : Bool) (v : Vec m) : Vec (m + 1) :=
  fun i => Fin.cases b v i

def allVec : (m : Nat) → List (Vec m)
  | 0 => [fun i => i.elim0]
  | m + 1 => (allVec m).map (vcons false) ++ (allVec m).map (vcons true)

theorem allVec_length (m : Nat) : (allVec m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [allVec, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem vcons_inj {m : Nat} (b : Bool) (u v : Vec m) (h : vcons b u = vcons b v) : u = v :=
  funext fun i => by
    have := congrFun h i.succ
    simpa [vcons] using this

theorem allVec_nodup (m : Nat) : NoDup (allVec m) := by
  induction m with
  | zero => exact .cons (by simp) .nil
  | succ m ih =>
    refine nodup_append (nodup_map (vcons_inj false) ih) (nodup_map (vcons_inj true) ih) ?_
    intro a ha1 ha2
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha1
    obtain ⟨v, _, heq⟩ := List.mem_map.mp ha2
    have h0 := congrFun heq ⟨0, Nat.zero_lt_succ m⟩
    simp [vcons] at h0

theorem mem_allVec (m : Nat) (v : Vec m) : v ∈ allVec m := by
  induction m with
  | zero =>
    have heq : v = fun i => i.elim0 := funext fun i => i.elim0
    rw [heq]; simp [allVec]
  | succ m ih =>
    have htail : (fun i : Fin m => v i.succ) ∈ allVec m := ih _
    have hEq : v = vcons (v ⟨0, Nat.zero_lt_succ m⟩) (fun i => v i.succ) := by
      funext i
      refine Fin.cases rfl (fun _ => rfl) i
    rw [hEq]
    cases v ⟨0, Nat.zero_lt_succ m⟩
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_, htail, rfl⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, htail, rfl⟩))

/-- Every linear map `M : Vec m → Vec m` with trivial kernel has a two-sided linear inverse `A`. -/
theorem lin_inv_of_ker_trivial {m : Nat} (M : Vec m → Vec m)
    (hlin : ∀ x y, M (vxor x y) = vxor (M x) (M y))
    (hker : ∀ v, M v = vzero → v = vzero) :
    ∃ A : Vec m → Vec m,
      (∀ t, M (A t) = t) ∧
      (∀ x, A (M x) = x) ∧
      (∀ t1 t2, A (vxor t1 t2) = vxor (A t1) (A t2)) ∧
      A vzero = vzero := by
  have hzero : M vzero = vzero := by
    have h := hlin vzero vzero
    rw [vxor_self, vxor_self] at h
    exact h
  have hinj : ∀ x y, M x = M y → x = y := fun x y hxy => by
    have h0 : M (vxor x y) = vzero := by rw [hlin, hxy, vxor_self]
    exact (vxor_eq_zero_iff x y).mp (hker _ h0)
  have hsurj : ∀ t : Vec m, ∃ x : Vec m, M x = t := fun t => by
    have hmem : t ∈ (allVec m).map M :=
      nodup_eq_length_mem
        (nodup_map hinj (allVec_nodup m))
        (fun _ _ => mem_allVec m _)
        (by simp [allVec_length])
        t (mem_allVec m t)
    exact List.mem_map.mp hmem |> fun ⟨x, _, hx⟩ => ⟨x, hx⟩
  let A : Vec m → Vec m := fun t => Classical.choose (hsurj t)
  have hMA : ∀ t, M (A t) = t := fun t => Classical.choose_spec (hsurj t)
  have hAM : ∀ x, A (M x) = x := fun x => hinj _ _ (hMA (M x))
  refine ⟨A, hMA, hAM, ?_, ?_⟩
  · intro t1 t2
    exact hinj _ _ (by rw [hMA, hlin, hMA, hMA])
  · exact hinj _ _ (by rw [hMA, hzero])

theorem lin_vxorFin {m n : Nat} (A : Vec m → Vec m)
    (hlin : ∀ u v, A (vxor u v) = vxor (A u) (A v)) (hz : A vzero = vzero)
    (F : Fin n → Vec m) :
    A (vxorFin n F) = vxorFin n (fun i => A (F i)) := by
  induction n with
  | zero =>
    have h1 : vxorFin (m := m) 0 F = vzero := funext fun _ => rfl
    have h2 : vxorFin (m := m) 0 (fun i => A (F i)) = vzero := funext fun _ => rfl
    rw [h1, h2, hz]
  | succ n ih =>
    have h1 : vxorFin (n + 1) F = vxor (F ⟨0, Nat.zero_lt_succ n⟩) (vxorFin n (fun i => F i.succ)) :=
      funext fun _ => rfl
    have h2 : vxorFin (n + 1) (fun i => A (F i)) =
        vxor (A (F ⟨0, Nat.zero_lt_succ n⟩)) (vxorFin n (fun i => A (F i.succ))) :=
      funext fun _ => rfl
    rw [h1, h2, hlin, ih]

theorem lin_vscale {m : Nat} (A : Vec m → Vec m) (hz : A vzero = vzero) (b : Bool) (v : Vec m) :
    A (vscale b v) = vscale b (A v) := by
  cases b
  · rw [vscale_false, vscale_false, hz]
  · rw [vscale_true, vscale_true]

/-! ### 3. Quadratic Forms, Polar Form, and 8-Point Cubic Derivative -/

def polar {m : Nat} (f : Vec m → Bool) (u v : Vec m) : Bool :=
  xor (xor (f vzero) (f u)) (xor (f v) (f (vxor u v)))

structure IsQuadratic {m : Nat} (f : Vec m → Bool) : Prop where
  polar_linear_left : ∀ u1 u2 v, polar f (vxor u1 u2) v = xor (polar f u1 v) (polar f u2 v)

def Nondegenerate {m : Nat} (f : Vec m → Bool) : Prop :=
  ∀ v : Vec m, v ≠ vzero → ∃ u : Vec m, polar f u v = true

theorem polar_symm {m : Nat} (f : Vec m → Bool) (u v : Vec m) :
    polar f u v = polar f v u := by
  simp only [polar, vxor_comm u v]
  generalize f vzero = a; generalize f u = b; generalize f v = c; generalize f (vxor v u) = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem polar_diag {m : Nat} (f : Vec m → Bool) (u : Vec m) :
    polar f u u = false := by
  simp only [polar, vxor_self]
  generalize f vzero = a; generalize f u = b
  cases a <;> cases b <;> rfl

theorem polar_zero_left {m : Nat} (f : Vec m → Bool) (v : Vec m) :
    polar f vzero v = false := by
  simp only [polar, vxor_zero_left]
  generalize f vzero = a; generalize f v = b
  cases a <;> cases b <;> rfl

theorem polar_zero_right {m : Nat} (f : Vec m → Bool) (u : Vec m) :
    polar f u vzero = false := by
  rw [polar_symm]; exact polar_zero_left f u

theorem polar_linear_right {m : Nat} {f : Vec m → Bool} (hf : IsQuadratic f) (u v1 v2 : Vec m) :
    polar f u (vxor v1 v2) = xor (polar f u v1) (polar f u v2) := by
  rw [polar_symm, hf.polar_linear_left, polar_symm f v1 u, polar_symm f v2 u]

theorem polar_vscale_left {m : Nat} (f : Vec m → Bool) (b : Bool) (u v : Vec m) :
    polar f (vscale b u) v = (b && polar f u v) := by
  cases b
  · rw [vscale_false, polar_zero_left]; rfl
  · rw [vscale_true]; simp

theorem polar_vxorFin_left {m n : Nat} {f : Vec m → Bool} (hf : IsQuadratic f)
    (F : Fin n → Vec m) (v : Vec m) :
    polar f (vxorFin n F) v = xorFin n (fun i => polar f (F i) v) := by
  induction n with
  | zero =>
    have h1 : vxorFin (m := m) 0 F = vzero := funext fun _ => rfl
    rw [h1, polar_zero_left]; rfl
  | succ n ih =>
    have h1 : vxorFin (n + 1) F = vxor (F ⟨0, Nat.zero_lt_succ n⟩) (vxorFin n (fun i => F i.succ)) :=
      funext fun _ => rfl
    rw [h1, hf.polar_linear_left, ih]; rfl

theorem quad_eval_xor {m : Nat} (f : Vec m → Bool) (u v : Vec m) :
    f (vxor u v) = xor (xor (f u) (f v)) (xor (f vzero) (polar f u v)) := by
  simp only [polar]
  generalize f vzero = a; generalize f u = b; generalize f v = c; generalize f (vxor u v) = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem quad_plus {m : Nat} {f g : Vec m → Bool} (hf : IsQuadratic f) (hg : IsQuadratic g) :
    IsQuadratic (plus f g) := by
  refine ⟨fun u1 u2 v => ?_⟩
  have hp : ∀ a b, polar (plus f g) a b = xor (polar f a b) (polar g a b) := fun a b => by
    simp only [polar, plus]
    generalize f vzero = a1; generalize g vzero = a2
    generalize f a = b1; generalize g a = b2
    generalize f b = c1; generalize g b = c2
    generalize f (vxor a b) = d1; generalize g (vxor a b) = d2
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;> rfl
  rw [hp, hp, hp, hf.polar_linear_left, hg.polar_linear_left]
  generalize polar f u1 v = x1; generalize polar f u2 v = x2
  generalize polar g u1 v = y1; generalize polar g u2 v = y2
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl

theorem polar_plus {m : Nat} (f g : Vec m → Bool) (u v : Vec m) :
    polar (plus f g) u v = xor (polar f u v) (polar g u v) := by
  simp only [polar, plus]
  generalize f vzero = a1; generalize g vzero = a2
  generalize f u = b1; generalize g u = b2
  generalize f v = c1; generalize g v = c2
  generalize f (vxor u v) = d1; generalize g (vxor u v) = d2
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
  cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;> rfl

theorem polar_affine {m : Nat} (c : Bool) (a : Vec m) (u v : Vec m) :
    polar (fun x => xor c (vdot a x)) u v = false := by
  simp only [polar, vdot_zero_right, vdot_xor_right]
  generalize vdot a u = x; generalize vdot a v = y
  cases c <;> cases x <;> cases y <;> rfl

theorem quad_affine {m : Nat} (c : Bool) (a : Vec m) :
    IsQuadratic (fun x => xor c (vdot a x)) :=
  ⟨fun u1 u2 v => by simp [polar_affine]⟩

theorem polar_mul_affine {m : Nat} (c1 c2 : Bool) (a1 a2 : Vec m) (u v : Vec m) :
    polar (fun x => xor c1 (vdot a1 x) && xor c2 (vdot a2 x)) u v =
      xor (vdot a1 u && vdot a2 v) (vdot a1 v && vdot a2 u) := by
  simp only [polar, vdot_zero_right, vdot_xor_right]
  generalize vdot a1 u = u1; generalize vdot a1 v = v1
  generalize vdot a2 u = u2; generalize vdot a2 v = v2
  cases c1 <;> cases c2 <;> cases u1 <;> cases v1 <;> cases u2 <;> cases v2 <;> rfl

theorem quad_mul_affine {m : Nat} (c1 c2 : Bool) (a1 a2 : Vec m) :
    IsQuadratic (fun x => xor c1 (vdot a1 x) && xor c2 (vdot a2 x)) := by
  refine ⟨fun u1 u2 v => ?_⟩
  simp only [polar_mul_affine, vdot_xor_right]
  generalize vdot a1 u1 = x1; generalize vdot a1 u2 = x2; generalize vdot a1 v = xv
  generalize vdot a2 u1 = y1; generalize vdot a2 u2 = y2; generalize vdot a2 v = yv
  cases x1 <;> cases x2 <;> cases xv <;> cases y1 <;> cases y2 <;> cases yv <;> rfl

theorem quad_xorFin {m n : Nat} (F : Fin n → Vec m → Bool)
    (hF : ∀ i, IsQuadratic (F i)) :
    IsQuadratic (fun x => xorFin n (fun i => F i x)) := by
  induction n with
  | zero =>
    have h := quad_affine (m := m) false vzero
    have heq : (fun x : Vec m => xor false (vdot vzero x)) = (fun _ => false) :=
      funext fun x => by simp [vdot_zero_left]
    rw [heq] at h
    exact h
  | succ n ih =>
    exact quad_plus (hF ⟨0, Nat.zero_lt_succ n⟩) (ih (fun i => F i.succ) (fun i => hF i.succ))

theorem polar_xorFin {m n : Nat} (F : Fin n → Vec m → Bool) (u v : Vec m) :
    polar (fun x => xorFin n (fun i => F i x)) u v =
      xorFin n (fun i => polar (F i) u v) := by
  induction n with
  | zero => simp [polar, xorFin]
  | succ n ih =>
    change polar (plus (F ⟨0, Nat.zero_lt_succ n⟩) (fun x => xorFin n (fun i => F i.succ x))) u v = _
    rw [polar_plus, ih]; rfl

/-- 4-point 2nd derivative of a quadratic form around a shifted origin `x0`. -/
theorem quad_2deriv {m : Nat} {f : Vec m → Bool} (hf : IsQuadratic f) (x0 a b : Vec m) :
    xor (xor (f x0) (f (vxor x0 a)))
        (xor (f (vxor x0 b)) (f (vxor x0 (vxor a b)))) = polar f a b := by
  have h1 : f (vxor x0 a) = xor (xor (f x0) (f a)) (xor (f vzero) (polar f x0 a)) := quad_eval_xor f x0 a
  have h2 : f (vxor x0 b) = xor (xor (f x0) (f b)) (xor (f vzero) (polar f x0 b)) := quad_eval_xor f x0 b
  have h3 : f (vxor x0 (vxor a b)) =
      xor (xor (f x0) (f (vxor a b))) (xor (f vzero) (polar f x0 (vxor a b))) := quad_eval_xor f x0 (vxor a b)
  have h4 : f (vxor a b) = xor (xor (f a) (f b)) (xor (f vzero) (polar f a b)) := quad_eval_xor f a b
  rw [h1, h2, h3, h4, polar_linear_right hf x0 a b]
  generalize f vzero = z; generalize f x0 = x; generalize f a = fa; generalize f b = fb
  generalize polar f x0 a = pa; generalize polar f x0 b = pb; generalize polar f a b = pab
  cases z <;> cases x <;> cases fa <;> cases fb <;> cases pa <;> cases pb <;> cases pab <;> rfl

/-- 8-point 3rd derivative of `f(x0 ⊕ u·a ⊕ v·b ⊕ w·c ⊕ (u && v)·N)` equals `polar f N c`! -/
theorem quad_3deriv {m : Nat} {f : Vec m → Bool} (hf : IsQuadratic f) (x0 a b c N : Vec m) :
    let F := fun (u v w : Bool) =>
      f (vxor x0 (vxor (vscale u a) (vxor (vscale v b) (vxor (vscale w c) (vscale (u && v) N)))))
    xor (xor (xor (F false false false) (F false false true))
             (xor (F true  false false) (F true  false true)))
        (xor (xor (F false true  false) (F false true  true))
             (xor (F true  true  false) (F true  true  true))) = polar f N c := by
  intro F
  have hdiff : ∀ u v : Bool,
      xor (F u v false) (F u v true) =
      xor (xor (f c) (f vzero))
          (polar f (vxor x0 (vxor (vscale u a) (vxor (vscale v b) (vscale (u && v) N)))) c) := fun u v => by
    dsimp only [F]
    let B := vxor x0 (vxor (vscale u a) (vxor (vscale v b) (vscale (u && v) N)))
    have h0 : vxor x0 (vxor (vscale u a) (vxor (vscale v b) (vxor (vscale false c) (vscale (u && v) N)))) = B := by
      simp only [B, vscale_false, vxor_zero_left]
    have h1 : vxor x0 (vxor (vscale u a) (vxor (vscale v b) (vxor (vscale true c) (vscale (u && v) N)))) = vxor B c := by
      funext i; simp only [B, vxor, vscale_true]
      cases x0 i <;> cases (vscale u a i) <;> cases (vscale v b i) <;> cases c i <;> cases (vscale (u && v) N i) <;> rfl
    rw [h0, h1, quad_eval_xor f B c]
    generalize f B = b0; generalize f c = fc; generalize f vzero = f0; generalize polar f B c = p
    cases b0 <;> cases fc <;> cases f0 <;> cases p <;> rfl
  rw [hdiff false false, hdiff true false, hdiff false true, hdiff true true]
  simp only [hf.polar_linear_left, polar_vscale_left, Bool.false_and, Bool.true_and, Bool.and_false]
  generalize xor (f c) (f vzero) = K
  generalize polar f x0 c = p0; generalize polar f a c = pa
  generalize polar f b c = pb; generalize polar f N c = pN
  cases K <;> cases p0 <;> cases pa <;> cases pb <;> cases pN <;> rfl

/-! ### 4. Circuit Prefix Extraction & Optimal Scalar Saturation -/

def vecInputs (m : Nat) : Family (Vec m) := fun f => ∃ i : Fin m, f = fun x => x i

def addWires {X : Type} (B : Family X) : {k : Nat} → (Fin k → Signal X) → Family X
  | 0, _ => B
  | k + 1, gs => addWire (addWires B (fun i => gs i.castSucc)) (gs ⟨k, Nat.lt_succ_self k⟩)

theorem aff_vecInputs_decomp {m : Nat} {f : Signal (Vec m)} (hf : Aff (vecInputs m) f) :
    ∃ (c : Bool) (a : Vec m), f = fun x => xor c (vdot a x) := by
  induction hf with
  | konst b => exact ⟨b, vzero, funext fun x => by simp [vdot_zero_left]⟩
  | base g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact ⟨false, vbasis i, funext fun x => by simp [vdot_vbasis_left]⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨c1, a1, rfl⟩ := ih1
    obtain ⟨c2, a2, rfl⟩ := ih2
    refine ⟨xor c1 c2, vxor a1 a2, funext fun x => ?_⟩
    simp only [plus, vdot_xor_left]
    cases c1 <;> cases c2 <;> cases vdot a1 x <;> cases vdot a2 x <;> rfl

theorem aff_addWires_decomp {m k : Nat} {gs : Fin k → Signal (Vec m)} {f : Signal (Vec m)}
    (hf : Aff (addWires (vecInputs m) gs) f) :
    ∃ (c : Bool) (a : Vec m) (γ : Fin k → Bool),
      f = fun x => xor c (xor (vdot a x) (xorFin k (fun i => γ i && gs i x))) := by
  induction k generalizing f with
  | zero =>
    obtain ⟨c, a, rfl⟩ := aff_vecInputs_decomp hf
    exact ⟨c, a, fun i => i.elim0, funext fun x => by simp [xorFin]⟩
  | succ k ih =>
    obtain ⟨b, rest, hrest, heq⟩ := lastCoefficient hf
    obtain ⟨c, a, γ, rfl⟩ := ih hrest
    let γ' : Fin (k + 1) → Bool := fun i =>
      if h : i.val < k then γ ⟨i.val, h⟩ else b
    refine ⟨c, a, γ', funext fun x => ?_⟩
    rw [heq]; simp only [plus, scale]
    have hsplit : xorFin (k + 1) (fun i => γ' i && gs i x) =
        xor (xorFin k (fun i => γ i && gs i.castSucc x)) (b && gs ⟨k, Nat.lt_succ_self k⟩ x) := by
      rw [xorFin_last k]
      congr 1
      · exact xorFin_congr fun i => by simp [γ', i.isLt]
      · simp [γ']
    rw [hsplit]
    generalize vdot a x = d; generalize xorFin k (fun i => γ i && gs i.castSucc x) = s
    generalize (b && gs ⟨k, Nat.lt_succ_self k⟩ x) = l
    cases c <;> cases d <;> cases s <;> cases l <;> rfl

/-- Extract the first `r` gates of a `Program (r + 1)` into explicit raw-affine + triangular-feedback form. -/
theorem extract_prefix {m r : Nat} {T : Family (Vec m)}
    (p : Program (r + 1) (vecInputs m) T) :
    ∃ (gs : Fin r → Signal (Vec m))
      (cL cR : Fin r → Bool)
      (aL aR : Fin r → Vec m)
      (α β : Fin r → Fin r → Bool),
      (∀ i j : Fin r, i.val ≤ j.val → α i j = false ∧ β i j = false) ∧
      (∀ i : Fin r,
        gs i = mul
          (fun x => xor (cL i) (xor (vdot (aL i) x) (xorFin r (fun j => α i j && gs j x))))
          (fun x => xor (cR i) (xor (vdot (aR i) x) (xorFin r (fun j => β i j && gs j x))))) ∧
      Program 1 (addWires (vecInputs m) gs) T := by
  -- Prove by induction on `k` that `Program (k + 1) (addWires (vecInputs m) gs0) T` extends `gs0`!
  have hgen : ∀ (k d n : Nat) (_hn : d + k = n) (gs0 : Fin d → Signal (Vec m))
      (cL0 cR0 : Fin d → Bool) (aL0 aR0 : Fin d → Vec m) (α0 β0 : Fin d → Fin d → Bool),
      (∀ i j : Fin d, i.val ≤ j.val → α0 i j = false ∧ β0 i j = false) →
      (∀ i : Fin d,
        gs0 i = mul
          (fun x => xor (cL0 i) (xor (vdot (aL0 i) x) (xorFin d (fun j => α0 i j && gs0 j x))))
          (fun x => xor (cR0 i) (xor (vdot (aR0 i) x) (xorFin d (fun j => β0 i j && gs0 j x))))) →
      Program (k + 1) (addWires (vecInputs m) gs0) T →
      ∃ (gs : Fin n → Signal (Vec m))
        (cL cR : Fin n → Bool) (aL aR : Fin n → Vec m) (α β : Fin n → Fin n → Bool),
        (∀ i j : Fin n, i.val ≤ j.val → α i j = false ∧ β i j = false) ∧
        (∀ i : Fin n,
          gs i = mul
            (fun x => xor (cL i) (xor (vdot (aL i) x) (xorFin n (fun j => α i j && gs j x))))
            (fun x => xor (cR i) (xor (vdot (aR i) x) (xorFin n (fun j => β i j && gs j x))))) ∧
        Program 1 (addWires (vecInputs m) gs) T := by
    intro k
    induction k with
    | zero =>
      intro d n hn gs0 cL0 cR0 aL0 aR0 α0 β0 htri0 hg0 prog
      have hdn : d = n := by omega
      subst hdn
      exact ⟨gs0, cL0, cR0, aL0, aR0, α0, β0, htri0, hg0, prog⟩
    | succ k ih =>
      intro d n hn gs0 cL0 cR0 aL0 aR0 α0 β0 htri0 hg0 prog
      cases prog with
      | @gate _ _ _ L R hL hR tail =>
        obtain ⟨cl, al, γl, rfl⟩ := aff_addWires_decomp hL
        obtain ⟨cr, ar, γr, rfl⟩ := aff_addWires_decomp hR
        let gNew : Signal (Vec m) := mul
          (fun x => xor cl (xor (vdot al x) (xorFin d (fun j => γl j && gs0 j x))))
          (fun x => xor cr (xor (vdot ar x) (xorFin d (fun j => γr j && gs0 j x))))
        let gs1 : Fin (d + 1) → Signal (Vec m) := fun i =>
          if h : i.val < d then gs0 ⟨i.val, h⟩ else gNew
        let cL1 : Fin (d + 1) → Bool := fun i => if h : i.val < d then cL0 ⟨i.val, h⟩ else cl
        let cR1 : Fin (d + 1) → Bool := fun i => if h : i.val < d then cR0 ⟨i.val, h⟩ else cr
        let aL1 : Fin (d + 1) → Vec m := fun i => if h : i.val < d then aL0 ⟨i.val, h⟩ else al
        let aR1 : Fin (d + 1) → Vec m := fun i => if h : i.val < d then aR0 ⟨i.val, h⟩ else ar
        let α1 : Fin (d + 1) → Fin (d + 1) → Bool := fun i j =>
          if hj : j.val < d then
            if hi : i.val < d then α0 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else γl ⟨j.val, hj⟩
          else false
        let β1 : Fin (d + 1) → Fin (d + 1) → Bool := fun i j =>
          if hj : j.val < d then
            if hi : i.val < d then β0 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else γr ⟨j.val, hj⟩
          else false
        have htri1 : ∀ i j : Fin (d + 1), i.val ≤ j.val → α1 i j = false ∧ β1 i j = false := by
          intro i j hij
          by_cases hj : j.val < d
          · have hi : i.val < d := Nat.lt_of_le_of_lt hij hj
            simpa [α1, β1, hj, hi] using htri0 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
          · simp [α1, β1, hj]
        have hxor_ext : ∀ (f : Fin (d + 1) → Bool), f ⟨d, Nat.lt_succ_self d⟩ = false →
            xorFin (d + 1) f = xorFin d (fun j => f j.castSucc) := by
          intro f hf
          rw [xorFin_last d f, hf, Bool.xor_false]
        have hg1 : ∀ i : Fin (d + 1),
            gs1 i = mul
              (fun x => xor (cL1 i) (xor (vdot (aL1 i) x) (xorFin (d + 1) (fun j => α1 i j && gs1 j x))))
              (fun x => xor (cR1 i) (xor (vdot (aR1 i) x) (xorFin (d + 1) (fun j => β1 i j && gs1 j x)))) := by
          intro i
          by_cases hi : i.val < d
          · have h1 := hg0 ⟨i.val, hi⟩
            simp only [gs1, cL1, cR1, aL1, aR1, hi, ↓reduceDIte]
            rw [h1]; congr 1 <;> funext x
            · congr 2; rw [hxor_ext _ (by simp [α1])]
              exact (xorFin_congr fun j => by simp [α1, hi]).symm
            · congr 2; rw [hxor_ext _ (by simp [β1])]
              exact (xorFin_congr fun j => by simp [β1, hi]).symm
          · simp only [gs1, cL1, cR1, aL1, aR1, hi, ↓reduceDIte, gNew]
            congr 1 <;> funext x
            · congr 2; rw [hxor_ext _ (by simp [α1])]
              exact (xorFin_congr fun j => by simp [α1, hi]).symm
            · congr 2; rw [hxor_ext _ (by simp [β1])]
              exact (xorFin_congr fun j => by simp [β1, hi]).symm
        have hfam : addWires (vecInputs m) gs1 = addWire (addWires (vecInputs m) gs0) gNew := by
          have hcast : (fun i : Fin d => gs1 i.castSucc) = gs0 := funext fun i => by simp [gs1, i.isLt]
          have hlast : gs1 ⟨d, Nat.lt_succ_self d⟩ = gNew := by simp [gs1]
          change addWire (addWires (vecInputs m) (fun i : Fin d => gs1 i.castSucc))
            (gs1 ⟨d, Nat.lt_succ_self d⟩) = _
          rw [hcast, hlast]
        rw [← hfam] at tail
        exact ih (d + 1) n (by omega) gs1 cL1 cR1 aL1 aR1 α1 β1 htri1 hg1 tail
  exact hgen r 0 r (by omega) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) p

/-- **Optimal Scalar Saturation (`optimal_scalar_saturation`):**
    If `r` gates `gs` on `2r` variables compute a nondegenerate quadratic form `h0`, then:
    1. The `2r` raw linear forms `M` form a bijection with inverse `A`;
    2. ALL feedback coefficients vanish (`α = β = 0`), so every `gs i` is a raw-affine product
       `(cL i ⊕ ⟨aL i, x⟩) && (cR i ⊕ ⟨aR i, x⟩)`;
    3. Every gate has coefficient `γ i = true` in `h0`! -/
theorem optimal_scalar_saturation {r : Nat}
    (gs : Fin r → Signal (Vec (2 * r)))
    (cL cR : Fin r → Bool) (aL aR : Fin r → Vec (2 * r))
    (α β : Fin r → Fin r → Bool)
    (htri : ∀ i j : Fin r, i.val ≤ j.val → α i j = false ∧ β i j = false)
    (hgi : ∀ i : Fin r,
      gs i = mul
        (fun x => xor (cL i) (xor (vdot (aL i) x) (xorFin r (fun j => α i j && gs j x))))
        (fun x => xor (cR i) (xor (vdot (aR i) x) (xorFin r (fun j => β i j && gs j x)))))
    {h0 : Vec (2 * r) → Bool} (hq0 : IsQuadratic h0) (hnd0 : Nondegenerate h0)
    (h0_aff : Aff (addWires (vecInputs (2 * r)) gs) h0) :
    ∃ (M : Vec (2 * r) → Vec (2 * r)) (A : Vec (2 * r) → Vec (2 * r))
      (c0 : Bool) (a0 : Vec (2 * r)),
      (∀ x i, M x ⟨2 * i.val, by omega⟩ = vdot (aL i) x ∧ M x ⟨2 * i.val + 1, by omega⟩ = vdot (aR i) x) ∧
      (∀ t, M (A t) = t) ∧ (∀ x, A (M x) = x) ∧
      (∀ x y, M (vxor x y) = vxor (M x) (M y)) ∧
      (∀ i : Fin r, gs i = fun x => xor (cL i) (vdot (aL i) x) && xor (cR i) (vdot (aR i) x)) ∧
      (h0 = fun x => xor c0 (xor (vdot a0 x) (xorFin r (fun i => gs i x)))) := by
  obtain ⟨c0, a0, γ, hh0⟩ := aff_addWires_decomp h0_aff
  let blk : Fin (2 * r) → Fin r := fun k => ⟨k.val / 2, by omega⟩
  let isR : Fin (2 * r) → Bool := fun k => decide (k.val % 2 = 1)
  let rowM : Fin (2 * r) → Vec (2 * r) := fun k => if isR k then aR (blk k) else aL (blk k)
  let cVec : Vec (2 * r) := fun k => if isR k then cR (blk k) else cL (blk k)
  let fb : Fin r → Vec (2 * r) := fun j k => if isR k then β (blk k) j else α (blk k) j
  let idxL : Fin r → Fin (2 * r) := fun i => ⟨2 * i.val, by omega⟩
  let idxR : Fin r → Fin (2 * r) := fun i => ⟨2 * i.val + 1, by omega⟩
  let M : Vec (2 * r) → Vec (2 * r) := fun x k => vdot (rowM k) x
  have hM_lin : ∀ x y, M (vxor x y) = vxor (M x) (M y) := fun x y =>
    funext fun k => vdot_xor_right (rowM k) x y
  have hrowL : ∀ i : Fin r, rowM (idxL i) = aL i := fun i => by
    have h1 : (2 * i.val) % 2 = 0 := by omega
    have h2 : (2 * i.val) / 2 = i.val := by omega
    simp [rowM, isR, blk, idxL, h1, h2]
  have hrowR : ∀ i : Fin r, rowM (idxR i) = aR i := fun i => by
    have h1 : (2 * i.val + 1) % 2 = 1 := by omega
    have h2 : (2 * i.val + 1) / 2 = i.val := by omega
    simp [rowM, isR, blk, idxR, h1, h2]
  have hcL_eq : ∀ i : Fin r, cVec (idxL i) = cL i := fun i => by
    have h1 : (2 * i.val) % 2 = 0 := by omega
    have h2 : (2 * i.val) / 2 = i.val := by omega
    simp [cVec, isR, blk, idxL, h1, h2]
  have hcR_eq : ∀ i : Fin r, cVec (idxR i) = cR i := fun i => by
    have h1 : (2 * i.val + 1) % 2 = 1 := by omega
    have h2 : (2 * i.val + 1) / 2 = i.val := by omega
    simp [cVec, isR, blk, idxR, h1, h2]
  have hfbL : ∀ j i : Fin r, fb j (idxL i) = α i j := fun j i => by
    have h1 : (2 * i.val) % 2 = 0 := by omega
    have h2 : (2 * i.val) / 2 = i.val := by omega
    simp [fb, isR, blk, idxL, h1, h2]
  have hfbR : ∀ j i : Fin r, fb j (idxR i) = β i j := fun j i => by
    have h1 : (2 * i.val + 1) % 2 = 1 := by omega
    have h2 : (2 * i.val + 1) / 2 = i.val := by omega
    simp [fb, isR, blk, idxR, h1, h2]
  -- Step 1: `M` has trivial kernel (otherwise `h0` would be degenerate!)
  have hker : ∀ v, M v = vzero → v = vzero := by
    intro v hMv
    by_cases hv : v = vzero
    · exact hv
    · exfalso
      have hdotL : ∀ i, vdot (aL i) v = false := fun i => by
        have := congrFun hMv (idxL i); simpa [M, vzero, hrowL] using this
      have hdotR : ∀ i, vdot (aR i) v = false := fun i => by
        have := congrFun hMv (idxR i); simpa [M, vzero, hrowR] using this
      have hginv : ∀ n (i : Fin r), i.val < n → ∀ x, gs i (vxor x v) = gs i x := by
        intro n
        induction n with
        | zero => intro i hi; omega
        | succ n ih =>
          intro i hi x
          rw [hgi i]; simp only [mul, vdot_xor_right, hdotL, hdotR, Bool.xor_false]
          have hsum : ∀ (w : Fin r → Bool),
              (∀ j, i.val ≤ j.val → w j = false) →
              xorFin r (fun j => w j && gs j (vxor x v)) = xorFin r (fun j => w j && gs j x) := by
            intro w hw
            exact xorFin_congr fun j => by
              by_cases hji : j.val < i.val
              · rw [ih j (by omega) x]
              · rw [hw j (by omega)]; simp
          rw [hsum (α i) (fun j hj => (htri i j hj).1),
              hsum (β i) (fun j hj => (htri i j hj).2)]
      obtain ⟨u, hu⟩ := hnd0 v hv
      have hpol0 : polar h0 u v = false := by
        rw [hh0]; simp only [polar, vdot_zero_right, vdot_xor_right]
        have hgs0 : xorFin r (fun i => γ i && gs i v) = xorFin r (fun i => γ i && gs i vzero) :=
          xorFin_congr fun i => by
            have := hginv r i i.isLt vzero
            rw [vxor_zero_left] at this; rw [this]
        have hgsu : xorFin r (fun i => γ i && gs i (vxor u v)) = xorFin r (fun i => γ i && gs i u) :=
          xorFin_congr fun i => by rw [hginv r i i.isLt u]
        rw [hgs0, hgsu]
        generalize vdot a0 u = du; generalize vdot a0 v = dv
        generalize xorFin r (fun i => γ i && gs i vzero) = s0
        generalize xorFin r (fun i => γ i && gs i u) = su
        cases c0 <;> cases du <;> cases dv <;> cases s0 <;> cases su <;> rfl
      rw [hpol0] at hu; cases hu
  obtain ⟨A, hMA, hAM, hA_lin, hA_zero⟩ := lin_inv_of_ker_trivial M hM_lin hker
  -- Step 2: Triangular port bijection `Ψ(t) = A (cVec ⊕ t ⊕ ∑_j (t_{2j} && t_{2j+1}) · fb j)`
  let Ψ : Vec (2 * r) → Vec (2 * r) := fun t =>
    A (vxor cVec (vxor t (vxorFin r (fun j => vscale (t (idxL j) && t (idxR j)) (fb j)))))
  have hgs_Ψ : ∀ n (i : Fin r), i.val < n → ∀ t, gs i (Ψ t) = (t (idxL i) && t (idxR i)) := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi t
      rw [hgi i]; simp only [mul]
      have hMΨ : M (Ψ t) = vxor cVec (vxor t (vxorFin r (fun j => vscale (t (idxL j) && t (idxR j)) (fb j)))) :=
        hMA _
      have hL_eval : vdot (aL i) (Ψ t) =
          xor (cL i) (xor (t (idxL i)) (xorFin r (fun j => α i j && gs j (Ψ t)))) := by
        have h := congrFun hMΨ (idxL i)
        simp only [M, hrowL, vxor, hcL_eq, vxorFin, vscale, hfbL] at h
        rw [h]; congr 2
        exact xorFin_congr fun j => by
          by_cases hji : j.val < i.val
          · rw [ih j (by omega) t, Bool.and_comm]
          · rw [(htri i j (by omega)).1]; simp
      have hR_eval : vdot (aR i) (Ψ t) =
          xor (cR i) (xor (t (idxR i)) (xorFin r (fun j => β i j && gs j (Ψ t)))) := by
        have h := congrFun hMΨ (idxR i)
        simp only [M, hrowR, vxor, hcR_eq, vxorFin, vscale, hfbR] at h
        rw [h]; congr 2
        exact xorFin_congr fun j => by
          by_cases hji : j.val < i.val
          · rw [ih j (by omega) t, Bool.and_comm]
          · rw [(htri i j (by omega)).2]; simp
      rw [hL_eval, hR_eval]
      have hcancel : ∀ x y z : Bool, xor x (xor (xor x (xor y z)) z) = y := by decide
      rw [hcancel, hcancel]
  -- Expand `h0 (Ψ t)` into linear + block-diagonal `t_{2j} t_{2j+1}` terms!
  let x0 : Vec (2 * r) := A cVec
  let N : Fin r → Vec (2 * r) := fun j => A (fb j)
  have hΨ_expand : ∀ t, Ψ t = vxor x0 (vxor (A t) (vxorFin r (fun j => vscale (t (idxL j) && t (idxR j)) (N j)))) := fun t => by
    simp only [Ψ, x0, N, hA_lin]
    congr 2
    rw [lin_vxorFin A hA_lin hA_zero]
    exact vxorFin_congr fun j => lin_vscale A hA_zero _ _
  have hh0_Ψ : ∀ t, h0 (Ψ t) =
      xor (xor c0 (vdot a0 x0))
          (xor (vdot a0 (A t))
               (xorFin r (fun j => xor (γ j) (vdot a0 (N j)) && (t (idxL j) && t (idxR j))))) := fun t => by
    rw [hh0, hΨ_expand t]
    dsimp only
    simp only [vdot_xor_right]
    have hdotN : vdot a0 (vxorFin r (fun j => vscale (t (idxL j) && t (idxR j)) (N j))) =
        xorFin r (fun j => vdot a0 (N j) && (t (idxL j) && t (idxR j))) := by
      simp only [vdot, vxorFin, vscale]
      refine Eq.trans (xorFin_congr fun k => (xorFin_and_left r (a0 k) _).symm) ?_
      rw [xorFin_comm]
      exact xorFin_congr fun j => by
        rw [xorFin_congr fun k => show (a0 k && ((t (idxL j) && t (idxR j)) && N j k)) =
            ((t (idxL j) && t (idxR j)) && (a0 k && N j k)) by
              cases a0 k <;> cases (t (idxL j) && t (idxR j)) <;> cases N j k <;> rfl]
        rw [xorFin_and_left, Bool.and_comm]
    rw [hdotN]
    have hgs' : xorFin r (fun i => γ i && gs i (vxor x0 (vxor (A t) (vxorFin r (fun j => vscale (t (idxL j) && t (idxR j)) (N j)))))) =
        xorFin r (fun j => γ j && (t (idxL j) && t (idxR j))) := by
      rw [← hΨ_expand t]
      exact xorFin_congr fun j => by rw [hgs_Ψ r j j.isLt t]
    rw [hgs']
    have hcomb : xor (xorFin r (fun j => vdot a0 (N j) && (t (idxL j) && t (idxR j))))
                     (xorFin r (fun j => γ j && (t (idxL j) && t (idxR j)))) =
                 xorFin r (fun j => xor (γ j) (vdot a0 (N j)) && (t (idxL j) && t (idxR j))) := by
      rw [← xorFin_xor]
      exact xorFin_congr fun j => by
        cases γ j <;> cases vdot a0 (N j) <;> cases (t (idxL j) && t (idxR j)) <;> rfl
    generalize vdot a0 x0 = dx; generalize vdot a0 (A t) = dt
    generalize xorFin r (fun j => vdot a0 (N j) && (t (idxL j) && t (idxR j))) = sN at hcomb ⊢
    generalize xorFin r (fun j => γ j && (t (idxL j) && t (idxR j))) = sγ at hcomb ⊢
    rw [← hcomb]
    cases c0 <;> cases dx <;> cases dt <;> cases sN <;> cases sγ <;> rfl
  -- Step 3: Off-block polar orthogonality `polar h0 (A (vbasis p)) (A (vbasis q)) = false` for `blk p ≠ blk q`!
  have hoff_block : ∀ p q : Fin (2 * r), blk p ≠ blk q →
      polar h0 (A (vbasis p)) (A (vbasis q)) = false := by
    intro p q hblk
    have hpair0 : ∀ (u v : Bool) (j : Fin r),
        ((vxor (vscale u (vbasis p)) (vscale v (vbasis q))) (idxL j) &&
         (vxor (vscale u (vbasis p)) (vscale v (vbasis q))) (idxR j)) = false := by
      intro u v j
      have hpne : ¬ (p = idxL j ∧ p = idxR j) := fun ⟨h1, h2⟩ => by
        have := congrArg Fin.val (h1.symm.trans h2); simp [idxL, idxR] at this
      have hqne : ¬ (q = idxL j ∧ q = idxR j) := fun ⟨h1, h2⟩ => by
        have := congrArg Fin.val (h1.symm.trans h2); simp [idxL, idxR] at this
      have hpq : ¬ (p = idxL j ∧ q = idxR j) := fun ⟨h1, h2⟩ => hblk (by
        ext; rw [h1, h2]; simp [blk, idxL, idxR]; omega)
      have hqp : ¬ (q = idxL j ∧ p = idxR j) := fun ⟨h1, h2⟩ => hblk (by
        ext; rw [h1, h2]; simp [blk, idxL, idxR]; omega)
      by_cases hpl : p = idxL j
      · have hpr : p ≠ idxR j := fun h => hpne ⟨hpl, h⟩
        have hqr : q ≠ idxR j := fun h => hpq ⟨hpl, h⟩
        simp [vxor, vscale, vbasis, hpr, hqr]
      · by_cases hql : q = idxL j
        · have hpr : p ≠ idxR j := fun h => hqp ⟨hql, h⟩
          have hqr : q ≠ idxR j := fun h => hqne ⟨hql, h⟩
          simp [vxor, vscale, vbasis, hpr, hqr]
        · simp [vxor, vscale, vbasis, hpl, hql]
    have hΨ_lin : ∀ u v : Bool,
        Ψ (vxor (vscale u (vbasis p)) (vscale v (vbasis q))) =
        vxor x0 (vxor (vscale u (A (vbasis p))) (vscale v (A (vbasis q)))) := fun u v => by
      rw [hΨ_expand]
      have hz : vxorFin r (fun j => vscale ((vxor (vscale u (vbasis p)) (vscale v (vbasis q))) (idxL j) &&
          (vxor (vscale u (vbasis p)) (vscale v (vbasis q))) (idxR j)) (N j)) = vzero := by
        rw [vxorFin_congr fun j => by rw [hpair0 u v j, vscale_false]]
        exact vxorFin_zero r
      rw [hz, vxor_zero_right, hA_lin, lin_vscale A hA_zero, lin_vscale A hA_zero]
    have hlhs : xor (xor (h0 x0) (h0 (vxor x0 (A (vbasis p)))))
                    (xor (h0 (vxor x0 (A (vbasis q)))) (h0 (vxor x0 (vxor (A (vbasis p)) (A (vbasis q)))))) =
                polar h0 (A (vbasis p)) (A (vbasis q)) := quad_2deriv hq0 x0 (A (vbasis p)) (A (vbasis q))
    rw [← hlhs]
    have e00 : h0 x0 = h0 (Ψ (vxor (vscale false (vbasis p)) (vscale false (vbasis q)))) := by
      rw [hΨ_lin false false, vscale_false, vscale_false, vxor_zero_left, vxor_zero_right]
    have e10 : h0 (vxor x0 (A (vbasis p))) = h0 (Ψ (vxor (vscale true (vbasis p)) (vscale false (vbasis q)))) := by
      rw [hΨ_lin true false, vscale_true, vscale_false, vxor_zero_right]
    have e01 : h0 (vxor x0 (A (vbasis q))) = h0 (Ψ (vxor (vscale false (vbasis p)) (vscale true (vbasis q)))) := by
      rw [hΨ_lin false true, vscale_false, vscale_true, vxor_zero_left]
    have e11 : h0 (vxor x0 (vxor (A (vbasis p)) (A (vbasis q)))) =
        h0 (Ψ (vxor (vscale true (vbasis p)) (vscale true (vbasis q)))) := by
      rw [hΨ_lin true true, vscale_true, vscale_true]
    rw [e00, e10, e01, e11]
    simp only [hh0_Ψ, hpair0, Bool.and_false, xorFin_zero, Bool.xor_false]
    simp only [hA_lin, hA_zero, vscale_false, vscale_true, vxor_zero_left, vxor_zero_right, vdot_zero_right, vdot_xor_right]
    generalize xor c0 (vdot a0 x0) = K
    generalize vdot a0 (A (vbasis p)) = dp; generalize vdot a0 (A (vbasis q)) = dq
    cases K <;> cases dp <;> cases dq <;> rfl
  -- Step 4: Every in-block pair has `polar h0 (A (vbasis (idxL i))) (A (vbasis (idxR i))) = true`!
  have hin_block : ∀ i : Fin r, polar h0 (A (vbasis (idxL i))) (A (vbasis (idxR i))) = true := by
    intro i
    cases h : polar h0 (A (vbasis (idxL i))) (A (vbasis (idxR i)))
    · exfalso
      have hnz : A (vbasis (idxL i)) ≠ vzero := fun hz => by
        have := hMA (vbasis (idxL i))
        rw [hz] at this
        have hm0 : M vzero = vzero := funext fun k => vdot_zero_right _
        rw [hm0] at this
        have hi := congrFun this (idxL i)
        simp [vzero, vbasis] at hi
      obtain ⟨u, hu⟩ := hnd0 (A (vbasis (idxL i))) hnz
      have hu_exp : u = vxorFin (2 * r) (fun k => vscale (M u k) (A (vbasis k))) := by
        conv => lhs; rw [← hAM u, vec_eq_vxorFin_vbasis (M u)]
        rw [lin_vxorFin A hA_lin hA_zero]
        exact vxorFin_congr fun k => lin_vscale A hA_zero _ _
      rw [hu_exp, polar_vxorFin_left hq0] at hu
      have hall0 : xorFin (2 * r) (fun k => polar h0 (vscale (M u k) (A (vbasis k))) (A (vbasis (idxL i)))) = false := by
        rw [xorFin_congr fun k => ?_]
        · exact xorFin_zero (2 * r)
        · rw [polar_vscale_left]
          by_cases hbk : blk k = i
          · have hk_cases : k = idxL i ∨ k = idxR i := by
              have hval : k.val / 2 = i.val := congrArg Fin.val hbk
              by_cases hodd : k.val % 2 = 0
              · left; ext; simp [idxL]; omega
              · right; ext; simp [idxR]; omega
            rcases hk_cases with rfl | rfl
            · rw [polar_diag]; simp
            · rw [polar_symm, h]; simp
          · have hneq : blk k ≠ blk (idxL i) := by
              intro heq; apply hbk; rw [heq]; ext; simp [blk, idxL]
            rw [hoff_block k (idxL i) hneq]; simp
      rw [hall0] at hu; cases hu
    · rfl
  -- Step 5: 8-point cubic derivative kills `polar h0 (N j) (A (vbasis m))` for all `blk m ≠ j`!
  have hcubic : ∀ (j : Fin r) (m : Fin (2 * r)), blk m ≠ j →
      polar h0 (N j) (A (vbasis m)) = false := by
    intro j m hmj
    let t_fn : Bool → Bool → Bool → Vec (2 * r) := fun u v w =>
      vxor (vscale u (vbasis (idxL j))) (vxor (vscale v (vbasis (idxR j))) (vscale w (vbasis m)))
    have hprod : ∀ u v w (i : Fin r),
        (t_fn u v w (idxL i) && t_fn u v w (idxR i)) = (decide (i = j) && (u && v)) := by
      intro u v w i
      have hml : m ≠ idxL i ∨ m ≠ idxR i := by
        by_cases h1 : m = idxL i
        · right; intro h2; have := congrArg Fin.val (h1.symm.trans h2); simp [idxL, idxR] at this
        · left; exact h1
      by_cases hij : i = j
      · subst hij
        have hm1 : m ≠ idxL i := fun heq => hmj (by rw [heq]; ext; simp [blk, idxL])
        have hm2 : m ≠ idxR i := fun heq => hmj (by rw [heq]; ext; simp [blk, idxR]; omega)
        have hlr : idxL i ≠ idxR i := fun heq => by have := congrArg Fin.val heq; simp [idxL, idxR] at this
        simp [t_fn, vxor, vscale, vbasis, hm1, hm2, hlr, hlr.symm]
      · have h1 : idxL j ≠ idxL i := fun heq => hij (by ext; have := congrArg Fin.val heq; simp [idxL] at this; omega)
        have h2 : idxL j ≠ idxR i := fun heq => by have := congrArg Fin.val heq; simp [idxL, idxR] at this; omega
        have h3 : idxR j ≠ idxL i := fun heq => by have := congrArg Fin.val heq; simp [idxL, idxR] at this; omega
        have h4 : idxR j ≠ idxR i := fun heq => hij (by ext; have := congrArg Fin.val heq; simp [idxR] at this; omega)
        simp only [t_fn, vxor, vscale, vbasis, h1, h2, h3, h4, hij, decide_false, Bool.false_and,
          Bool.and_false, Bool.false_xor]
        rcases hml with hm1 | hm2
        · simp [hm1]
        · simp [hm2]
    have hΨ_3 : ∀ u v w : Bool,
        Ψ (t_fn u v w) =
        vxor x0 (vxor (vscale u (A (vbasis (idxL j))))
          (vxor (vscale v (A (vbasis (idxR j))))
            (vxor (vscale w (A (vbasis m))) (vscale (u && v) (N j))))) := fun u v w => by
      rw [hΨ_expand]
      have hN : vxorFin r (fun i => vscale (t_fn u v w (idxL i) && t_fn u v w (idxR i)) (N i)) =
          vscale (u && v) (N j) := by
        rw [vxorFin_congr fun i => by rw [hprod u v w i]]
        rw [vxorFin_single j]
        · simp
        · intro i hij; simp [hij, vscale_false]
      rw [hN]; dsimp only [t_fn]
      simp only [hA_lin, lin_vscale A hA_zero, vxor_assoc]
    have h3 := quad_3deriv hq0 x0 (A (vbasis (idxL j))) (A (vbasis (idxR j))) (A (vbasis m)) (N j)
    dsimp only at h3
    rw [← h3]
    simp only [← hΨ_3, hh0_Ψ]
    have hsum_t : ∀ u v w : Bool,
        xorFin r (fun i => xor (γ i) (vdot a0 (N i)) && (t_fn u v w (idxL i) && t_fn u v w (idxR i))) =
        (xor (γ j) (vdot a0 (N j)) && (u && v)) := fun u v w => by
      rw [xorFin_congr fun i => by rw [hprod u v w i]]
      rw [xorFin_single j]
      · simp
      · intro i hij; simp [hij]
    simp only [hsum_t]
    have hdot_t : ∀ u v w : Bool,
        vdot a0 (A (t_fn u v w)) =
        xor (u && vdot a0 (A (vbasis (idxL j))))
            (xor (v && vdot a0 (A (vbasis (idxR j)))) (w && vdot a0 (A (vbasis m)))) := fun u v w => by
      dsimp only [t_fn]
      simp only [hA_lin, lin_vscale A hA_zero, vdot_xor_right]
      have hsc : ∀ b (z : Vec (2 * r)), vdot a0 (vscale b z) = (b && vdot a0 z) := fun b z => by
        cases b <;> simp [vscale_false, vscale_true, vdot_zero_right]
      rw [hsc, hsc, hsc]
    simp only [hdot_t]
    generalize xor c0 (vdot a0 x0) = K
    generalize vdot a0 (A (vbasis (idxL j))) = dL
    generalize vdot a0 (A (vbasis (idxR j))) = dR
    generalize vdot a0 (A (vbasis m)) = dm
    generalize xor (γ j) (vdot a0 (N j)) = gN
    cases K <;> cases dL <;> cases dR <;> cases dm <;> cases gN <;> rfl
  -- Step 6: Deduce `fb j k = false` for ALL `j, k`!
  have hfb_zero : ∀ (j : Fin r) (k : Fin (2 * r)), fb j k = false := by
    intro j k
    by_cases hle : (blk k).val ≤ j.val
    · cases hR : isR k
      · simp only [fb, hR, Bool.false_eq_true, ↓reduceIte]; exact (htri (blk k) j hle).1
      · simp only [fb, hR, ↓reduceIte]; exact (htri (blk k) j hle).2
    · -- `blk k > j`, so let `k'` be the partner of `k` in block `blk k` (also `≠ j`!)
      let i := blk k
      let k' : Fin (2 * r) := if isR k then idxL i else idxR i
      have hbk' : blk k' ≠ j := by
        intro heq; apply hle
        have : (blk k').val = i.val := by
          dsimp only [k']; cases isR k <;> simp [blk, idxL, idxR] <;> omega
        rw [heq] at this; omega
      have hpol0 := hcubic j k' hbk'
      have hN_exp : N j = vxorFin (2 * r) (fun s => vscale (fb j s) (A (vbasis s))) := by
        dsimp only [N]
        conv => lhs; rw [vec_eq_vxorFin_vbasis (fb j)]
        rw [lin_vxorFin A hA_lin hA_zero]
        exact vxorFin_congr fun s => lin_vscale A hA_zero _ _
      rw [hN_exp, polar_vxorFin_left hq0] at hpol0
      rw [xorFin_single k] at hpol0
      · rw [polar_vscale_left] at hpol0
        have hp : polar h0 (A (vbasis k)) (A (vbasis k')) = true := by
          cases hR : isR k
          · have hk_eq : k = idxL i := by
              ext; simp only [idxL, i, blk]; simp only [isR, decide_eq_false_iff_not] at hR; omega
            have hk'_eq : k' = idxR i := by simp [k', hR]
            rw [hk_eq, hk'_eq]; exact hin_block i
          · have hk_eq : k = idxR i := by
              ext; simp only [idxR, i, blk]; simp only [isR, decide_eq_true_eq] at hR; omega
            have hk'_eq : k' = idxL i := by simp [k', hR]
            rw [hk_eq, hk'_eq, polar_symm]; exact hin_block i
        rw [hp, Bool.and_true] at hpol0
        exact hpol0
      · intro s hsk
        rw [polar_vscale_left]
        by_cases hbs : blk s = i
        · have hsk' : s = k' := by
            have hsv : s.val / 2 = i.val := congrArg Fin.val hbs
            have hkv : k.val / 2 = i.val := rfl
            cases hR : isR k
            · have hk_even : k.val % 2 = 0 := by simp only [isR, decide_eq_false_iff_not] at hR; omega
              have hs_ne : s.val ≠ k.val := fun h => hsk (Fin.ext h)
              ext; simp only [k', hR, Bool.false_eq_true, ↓reduceIte, idxR]; omega
            · have hk_odd : k.val % 2 = 1 := by simp only [isR, decide_eq_true_eq] at hR; omega
              have hs_ne : s.val ≠ k.val := fun h => hsk (Fin.ext h)
              ext; simp only [k', hR, ↓reduceIte, idxL]; omega
          rw [hsk', polar_diag]; simp
        · have hne : blk s ≠ blk k' := by
            intro heq; apply hbs; rw [heq]
            ext; dsimp only [k']; cases isR k <;> simp [blk, idxL, idxR] <;> omega
          rw [hoff_block s k' hne]; simp
  -- Step 7: All feedback vanishes => `gs i` is a raw-affine product, and `γ i = true` for all `i`!
  have hgs_raw : ∀ i : Fin r, gs i = fun x => xor (cL i) (vdot (aL i) x) && xor (cR i) (vdot (aR i) x) := fun i => by
    rw [hgi i]; funext x; simp only [mul]
    have hα0 : xorFin r (fun j => α i j && gs j x) = false := by
      rw [xorFin_congr (g := fun _ => false) fun j => by rw [← hfbL j i, hfb_zero j (idxL i)]; rfl]
      exact xorFin_zero r
    have hβ0 : xorFin r (fun j => β i j && gs j x) = false := by
      rw [xorFin_congr (g := fun _ => false) fun j => by rw [← hfbR j i, hfb_zero j (idxR i)]; rfl]
      exact xorFin_zero r
    rw [hα0, hβ0, Bool.xor_false, Bool.xor_false]
  have hγ_true : ∀ i : Fin r, γ i = true := by
    intro i
    have hpol := hin_block i
    have hh0_plus : h0 = plus (fun x => xor c0 (vdot a0 x)) (fun x => xorFin r (fun j => γ j && gs j x)) := by
      rw [hh0]; funext x; simp [plus]
    rw [hh0_plus, polar_plus] at hpol
    have h1 : polar (fun x => xor c0 (vdot a0 x)) (A (vbasis (idxL i))) (A (vbasis (idxR i))) = false :=
      polar_affine c0 a0 _ _
    rw [h1, Bool.false_xor] at hpol
    have h2 : polar (fun x => xorFin r (fun j => γ j && gs j x)) (A (vbasis (idxL i))) (A (vbasis (idxR i))) = γ i := by
      rw [polar_xorFin, xorFin_single i]
      · cases hγ : γ i
        · simp [polar]
        · simp only [Bool.true_and, hgs_raw i, polar_mul_affine]
          have hL1 : vdot (aL i) (A (vbasis (idxL i))) = true := by
            have := congrFun (hMA (vbasis (idxL i))) (idxL i); simpa [M, hrowL, vbasis] using this
          have hR2 : vdot (aR i) (A (vbasis (idxR i))) = true := by
            have := congrFun (hMA (vbasis (idxR i))) (idxR i); simpa [M, hrowR, vbasis] using this
          have hL2 : vdot (aL i) (A (vbasis (idxR i))) = false := by
            have := congrFun (hMA (vbasis (idxR i))) (idxL i)
            have hne : idxR i ≠ idxL i := fun h => by have := congrArg Fin.val h; simp [idxL, idxR] at this
            simpa [M, hrowL, vbasis, hne] using this
          have hR1 : vdot (aR i) (A (vbasis (idxL i))) = false := by
            have := congrFun (hMA (vbasis (idxL i))) (idxR i)
            have hne : idxL i ≠ idxR i := fun h => by have := congrArg Fin.val h; simp [idxL, idxR] at this
            simpa [M, hrowR, vbasis, hne] using this
          rw [hL1, hR2, hL2, hR1]; rfl
      · intro j hji
        cases γ j
        · simp [polar]
        · simp only [Bool.true_and, hgs_raw j, polar_mul_affine]
          have hne1 : idxL i ≠ idxL j := fun h => hji (Eq.symm (by ext; have := congrArg Fin.val h; simp [idxL] at this; omega))
          have hne2 : idxR i ≠ idxR j := fun h => hji (Eq.symm (by ext; have := congrArg Fin.val h; simp [idxR] at this; omega))
          have hne3 : idxR i ≠ idxL j := fun h => by have := congrArg Fin.val h; simp [idxL, idxR] at this; omega
          have hne4 : idxL i ≠ idxR j := fun h => by have := congrArg Fin.val h; simp [idxL, idxR] at this; omega
          have e1 : vdot (aL j) (A (vbasis (idxL i))) = false := by
            have := congrFun (hMA (vbasis (idxL i))) (idxL j); simpa [M, hrowL, vbasis, hne1] using this
          have e2 : vdot (aR j) (A (vbasis (idxR i))) = false := by
            have := congrFun (hMA (vbasis (idxR i))) (idxR j); simpa [M, hrowR, vbasis, hne2] using this
          have e3 : vdot (aL j) (A (vbasis (idxR i))) = false := by
            have := congrFun (hMA (vbasis (idxR i))) (idxL j); simpa [M, hrowL, vbasis, hne3] using this
          have e4 : vdot (aR j) (A (vbasis (idxL i))) = false := by
            have := congrFun (hMA (vbasis (idxL i))) (idxR j); simpa [M, hrowR, vbasis, hne4] using this
          rw [e1, e2, e3, e4]; rfl
    rw [← h2]; exact hpol
  refine ⟨M, A, c0, a0, ?_, hMA, hAM, hM_lin, hgs_raw, ?_⟩
  · intro x i
    exact ⟨by change M x (idxL i) = _; simp [M, hrowL], by change M x (idxR i) = _; simp [M, hrowR]⟩
  · rw [hh0]; funext x; congr 2; exact xorFin_congr fun i => by rw [hγ_true i]; simp

/-! ### 5. Quadratic Gauss-Sum Bound & Disjoint-Subspace Kernel Inequality -/

def charSum {m : Nat} (xs : List (Vec m)) (f : Vec m → Bool) : Int :=
  (xs.map (fun x => character (f x))).sum

theorem charSum_append {m : Nat} (l1 l2 : List (Vec m)) (f : Vec m → Bool) :
    charSum (l1 ++ l2) f = charSum l1 f + charSum l2 f := by
  simp [charSum, List.map_append, List.sum_append]

theorem charSum_map {m1 m2 : Nat} (xs : List (Vec m1)) (g : Vec m1 → Vec m2) (f : Vec m2 → Bool) :
    charSum (xs.map g) f = charSum xs (fun x => f (g x)) := by
  simp [charSum, List.map_map, Function.comp_def]

theorem charSum_congr {m : Nat} (xs : List (Vec m)) {f g : Vec m → Bool} (h : ∀ x, f x = g x) :
    charSum xs f = charSum xs g := by
  have : f = g := funext h; rw [this]

theorem charSum_translate (m : Nat) (y : Vec m) (f : Vec m → Bool) :
    charSum (allVec m) (fun x => f (vxor x y)) = charSum (allVec m) f := by
  induction m with
  | zero =>
    simp only [allVec, charSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have h0 : vxor (fun i : Fin 0 => i.elim0) y = (fun i => i.elim0) := funext fun i => i.elim0
    rw [h0]
  | succ m ih =>
    simp only [allVec, charSum_append, charSum_map]
    let yTail : Vec m := fun i => y i.succ
    have hcons : ∀ (b : Bool) (u : Vec m),
        vxor (vcons b u) y = vcons (xor b (y ⟨0, Nat.zero_lt_succ m⟩)) (vxor u yTail) := fun b u =>
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    cases hy0 : y ⟨0, Nat.zero_lt_succ m⟩
    · have h1 : charSum (allVec m) (fun u => f (vxor (vcons false u) y)) =
          charSum (allVec m) (fun u => f (vcons false u)) := by
        rw [charSum_congr _ (g := fun u => f (vcons false (vxor u yTail))) (fun u => by rw [hcons, hy0]; rfl)]
        exact ih yTail (fun u => f (vcons false u))
      have h2 : charSum (allVec m) (fun u => f (vxor (vcons true u) y)) =
          charSum (allVec m) (fun u => f (vcons true u)) := by
        rw [charSum_congr _ (g := fun u => f (vcons true (vxor u yTail))) (fun u => by rw [hcons, hy0]; rfl)]
        exact ih yTail (fun u => f (vcons true u))
      rw [h1, h2]
    · have h1 : charSum (allVec m) (fun u => f (vxor (vcons false u) y)) =
          charSum (allVec m) (fun u => f (vcons true u)) := by
        rw [charSum_congr _ (g := fun u => f (vcons true (vxor u yTail))) (fun u => by rw [hcons, hy0]; rfl)]
        exact ih yTail (fun u => f (vcons true u))
      have h2 : charSum (allVec m) (fun u => f (vxor (vcons true u) y)) =
          charSum (allVec m) (fun u => f (vcons false u)) := by
        rw [charSum_congr _ (g := fun u => f (vcons false (vxor u yTail))) (fun u => by rw [hcons, hy0]; rfl)]
        exact ih yTail (fun u => f (vcons false u))
      rw [h1, h2, Int.add_comm]

theorem charSum_const_false {m : Nat} (xs : List (Vec m)) :
    charSum xs (fun _ => false) = (xs.length : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [charSum, List.map_cons, List.sum_cons, character, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, Int.natCast_add, Int.natCast_one] at ih ⊢
    omega

theorem charSum_neg {m : Nat} (xs : List (Vec m)) (f : Vec m → Bool) :
    charSum xs (fun x => !f x) = -charSum xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [charSum, List.map_cons, List.sum_cons] at ih ⊢
    have hx : character (!f x) = -character (f x) := by cases f x <;> rfl
    rw [hx, ih]; omega

theorem charSum_linear {m : Nat} (L : Vec m → Bool)
    (_hlin : ∀ u v, L (vxor u v) = xor (L u) (L v)) :
    (∀ x, L x = false) → charSum (allVec m) L = ((2 ^ m : Nat) : Int) := fun h0 => by
  rw [charSum_congr _ h0, charSum_const_false, allVec_length]

theorem charSum_linear_nonzero {m : Nat} (L : Vec m → Bool)
    (hlin : ∀ u v, L (vxor u v) = xor (L u) (L v))
    (hnz : ∃ x0, L x0 = true) :
    charSum (allVec m) L = 0 := by
  obtain ⟨x0, hx0⟩ := hnz
  have h1 := charSum_translate m x0 L
  have h2 : charSum (allVec m) (fun x => L (vxor x x0)) = -charSum (allVec m) L := by
    rw [charSum_congr _ (g := fun x => !L x) (fun x => by rw [hlin, hx0]; cases L x <;> rfl)]
    exact charSum_neg (allVec m) L
  omega

private theorem list_sum_mul_left (c : Int) (l : List Int) :
    (l.map (fun a => c * a)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem list_sum_swap {α β : Type} (la : List α) (lb : List β) (F : α → β → Int) :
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
    | cons b bs ihb =>
      simp only [List.map_cons, List.sum_cons] at ihb ⊢
      omega

theorem character_xor (a b : Bool) : character (xor a b) = character a * character b := by
  cases a <;> cases b <;> rfl

def kerPred {m : Nat} (f : Vec m → Bool) (y : Vec m) : Bool :=
  allFin m (fun i => !polar f (vbasis i) y)

def kerList {m : Nat} (f : Vec m → Bool) : List (Vec m) :=
  (allVec m).filter (kerPred f)

theorem kerPred_true_iff {m : Nat} {f : Vec m → Bool} (hf : IsQuadratic f) (y : Vec m) :
    kerPred f y = true ↔ ∀ x : Vec m, polar f x y = false := by
  simp only [kerPred, allFin_true_iff, Bool.not_eq_true']
  constructor
  · intro h x
    rw [vec_eq_vxorFin_vbasis x, polar_vxorFin_left hf]
    rw [xorFin_congr (g := fun _ => false) fun i => by rw [polar_vscale_left, h i]; simp]
    exact xorFin_zero m
  · intro h i; exact h (vbasis i)

/-- **Quadratic Gauss-Sum Bound (`gauss_sum_sq_le`):**
    For any quadratic `R : Vec m → Bool`, `(∑_x (-1)^(R x))^2 ≤ 2^m · |ker(B_R)|`! -/
theorem gauss_sum_sq_le {m : Nat} {R : Vec m → Bool} (hR : IsQuadratic R) :
    charSum (allVec m) R * charSum (allVec m) R ≤
      ((2 ^ m : Nat) : Int) * ((kerList R).length : Int) := by
  -- Express `S * S = ∑_y χ(R y ⊕ R 0) * ∑_x χ(polar R x y)`
  have hsq : charSum (allVec m) R * charSum (allVec m) R =
      ((allVec m).map (fun y =>
        character (xor (R y) (R vzero)) * charSum (allVec m) (fun x => polar R x y))).sum := by
    have h1 : charSum (allVec m) R * charSum (allVec m) R =
        ((allVec m).map (fun x => character (R x) * charSum (allVec m) R)).sum := by
      have hmul_r : ∀ (l : List (Vec m)) (c : Int),
          (l.map (fun x => character (R x))).sum * c =
          (l.map (fun x => character (R x) * c)).sum := by
        intro l c
        induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.add_mul, ih]
      exact hmul_r (allVec m) (charSum (allVec m) R)
    rw [h1]
    have h2 : ((allVec m).map (fun x => character (R x) * charSum (allVec m) R)).sum =
        ((allVec m).map (fun x => ((allVec m).map (fun y => character (R x) * character (R (vxor x y)))).sum)).sum := by
      congr 1; apply List.map_congr_left; intro x _
      rw [← charSum_translate m x R]
      have hcomm : charSum (allVec m) (fun y => R (vxor y x)) = charSum (allVec m) (fun y => R (vxor x y)) :=
        charSum_congr _ fun y => by rw [vxor_comm]
      rw [hcomm, charSum, ← list_sum_mul_left, List.map_map]; rfl
    rw [h2, list_sum_swap]
    congr 1; apply List.map_congr_left; intro y _
    have hterm : ∀ x, character (R x) * character (R (vxor x y)) =
        character (xor (R y) (R vzero)) * character (polar R x y) := fun x => by
      rw [← character_xor, ← character_xor, quad_eval_xor R x y]
      generalize R x = a; generalize R y = b; generalize R vzero = c; generalize polar R x y = p
      cases a <;> cases b <;> cases c <;> cases p <;> rfl
    simp only [charSum, ← list_sum_mul_left, List.map_map]
    congr 1; apply List.map_congr_left; intro x _; exact hterm x
  rw [hsq]
  -- Bound each term by `if kerPred R y then 2^m else 0`
  have hle : ∀ (l : List (Vec m)),
      (l.map (fun y => character (xor (R y) (R vzero)) * charSum (allVec m) (fun x => polar R x y))).sum ≤
      ((2 ^ m : Nat) : Int) * ((l.filter (kerPred R)).length : Int) := by
    intro l
    induction l with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases hk : kerPred R y
      · have hnz : ∃ x0, polar R x0 y = true := by
          by_cases h : ∀ x, polar R x y = false
          · have := (kerPred_true_iff hR y).mpr h; rw [hk] at this; cases this
          · by_cases hall : allFin m (fun i => !polar R (vbasis i) y) = true
            · simp [kerPred, hall] at hk
            · -- Find a basis vector `i` with `polar R (vbasis i) y = true`
              have hex : ∀ (k : Nat) (P : Fin k → Bool), allFin k (fun i => !P i) = false → ∃ i, P i = true := by
                intro k
                induction k with
                | zero => intro P h; simp [allFin] at h
                | succ k ihk =>
                  intro P h; simp only [allFin] at h
                  cases h0 : P ⟨0, Nat.zero_lt_succ k⟩
                  · simp only [h0, Bool.not_false, Bool.true_and] at h
                    obtain ⟨j, hj⟩ := ihk (fun i => P i.succ) h
                    exact ⟨j.succ, hj⟩
                  · exact ⟨⟨0, Nat.zero_lt_succ k⟩, h0⟩
              obtain ⟨i, hi⟩ := hex m (fun i => polar R (vbasis i) y) (by simpa [kerPred] using hk)
              exact ⟨vbasis i, hi⟩
        have hzero := charSum_linear_nonzero (fun x => polar R x y) (fun u1 u2 => hR.polar_linear_left u1 u2 y) hnz
        rw [hzero]; simp only [Int.mul_zero, Int.zero_add]; exact ih
      · have hall0 := (kerPred_true_iff hR y).mp hk
        have hfull := charSum_linear (fun x => polar R x y) (fun u1 u2 => hR.polar_linear_left u1 u2 y) hall0
        rw [hfull]
        have hchar : character (xor (R y) (R vzero)) * ((2 ^ m : Nat) : Int) ≤ ((2 ^ m : Nat) : Int) := by
          have hnn : (0 : Int) ≤ ((2 ^ m : Nat) : Int) := Int.natCast_nonneg _
          cases xor (R y) (R vzero) <;> simp only [character, Bool.false_eq_true, ↓reduceIte] <;> omega
        simp only [↓reduceIte, List.length_cons, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
        omega
  exact hle (allVec m)

theorem nodup_flatMap_vxor {m : Nat} {K1 K2 : List (Vec m)}
    (h1 : NoDup K1) (h2 : NoDup K2)
    (hcl1 : ∀ u1 ∈ K1, ∀ u2 ∈ K1, vxor u1 u2 ∈ K1)
    (hcl2 : ∀ v1 ∈ K2, ∀ v2 ∈ K2, vxor v1 v2 ∈ K2)
    (hdisj : ∀ u ∈ K1, ∀ v ∈ K2, u = v → u = vzero) :
    K1.length * K2.length ≤ 2 ^ m := by
  have hinj : ∀ u1 ∈ K1, ∀ v1 ∈ K2, ∀ u2 ∈ K1, ∀ v2 ∈ K2,
      vxor u1 v1 = vxor u2 v2 → u1 = u2 ∧ v1 = v2 := by
    intro u1 hu1 v1 hv1 u2 hu2 v2 hv2 heq
    have hdiff : vxor u1 u2 = vxor v1 v2 := by
      funext i; have hi := congrFun heq i; simp only [vxor] at hi ⊢
      cases hu1i : u1 i <;> cases hv1i : v1 i <;> cases hu2i : u2 i <;> cases hv2i : v2 i <;>
        simp [hu1i, hv1i, hu2i, hv2i] at hi ⊢
    have hz := hdisj _ (hcl1 u1 hu1 u2 hu2) _ (hcl2 v1 hv1 v2 hv2) hdiff
    exact ⟨(vxor_eq_zero_iff u1 u2).mp hz, (vxor_eq_zero_iff v1 v2).mp (hdiff.symm.trans hz)⟩
  have hflat : ∀ (L : List (Vec m)), NoDup L → (∀ u ∈ L, u ∈ K1) →
      NoDup (L.flatMap (fun u => K2.map (fun v => vxor u v))) ∧
      (L.flatMap (fun u => K2.map (fun v => vxor u v))).length = L.length * K2.length := by
    intro L hL hLsub
    induction hL with
    | nil => exact ⟨.nil, by simp⟩
    | @cons u L hu _ ih =>
      obtain ⟨hnd, hlen⟩ := ih (fun x hx => hLsub x (.tail _ hx))
      simp only [List.flatMap_cons, List.length_append, List.length_map, hlen, List.length_cons]
      refine ⟨nodup_append (nodup_map (fun v1 v2 heq => by
          have : vxor v1 v2 = vzero := by
            funext i; have hi := congrFun heq i; simp only [vxor, vzero] at hi ⊢
            cases hui : u i <;> cases hv1i : v1 i <;> cases hv2i : v2 i <;>
              simp [hui, hv1i, hv2i] at hi ⊢
          exact (vxor_eq_zero_iff v1 v2).mp this) h2) hnd ?_, by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]⟩
      intro w hw1 hw2
      obtain ⟨v1, hv1, rfl⟩ := List.mem_map.mp hw1
      obtain ⟨u2, hu2, hmem⟩ := List.mem_flatMap.mp hw2
      obtain ⟨v2, hv2, heq⟩ := List.mem_map.mp hmem
      have ⟨hu_eq, _⟩ := hinj u (hLsub u (.head _)) v1 hv1 u2 (hLsub u2 (.tail _ hu2)) v2 hv2 heq.symm
      exact hu (hu_eq ▸ hu2)
  obtain ⟨hnd, hlen⟩ := hflat K1 h1 (fun _ h => h)
  have hle := nodup_length_le hnd (fun _ _ => mem_allVec m _)
  rw [hlen, allVec_length] at hle
  exact hle

/-! ### 6. Exact Block-Zero Subspace Size and `|ker R| ≤ 2^r` -/

def blockZero {r : Nat} (mask : Fin r → Bool) (t : Vec (2 * r)) : Bool :=
  allFin r (fun i => !mask i || (!t ⟨2 * i.val, by omega⟩ && !t ⟨2 * i.val + 1, by omega⟩))

def countFalse : (r : Nat) → (Fin r → Bool) → Nat
  | 0, _ => 0
  | r + 1, mask => (if mask ⟨0, Nat.zero_lt_succ r⟩ then 0 else 1) + countFalse r (fun i => mask i.succ)

theorem countFalse_compl (r : Nat) (mask : Fin r → Bool) :
    countFalse r mask + countFalse r (fun i => !mask i) = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [countFalse]
    have h := ih (fun i => mask i.succ)
    have h0 : mask 0 = true ∨ mask 0 = false := Bool.eq_false_or_eq_true _
    rcases h0 with hm | hm <;> simp [hm] <;> omega

theorem blockZero_filter_length (r : Nat) (mask : Fin r → Bool) :
    ((allVec (2 * r)).filter (blockZero mask)).length = 4 ^ countFalse r mask := by
  induction r with
  | zero => rfl
  | succ r ih =>
    -- Helper: length of `(allVec (m + 2)).filter P` in terms of the 4 heads `(b0, b1)`!
    have hsplit2 : ∀ (m : Nat) (P : Vec (m + 2) → Bool),
        ((allVec (m + 2)).filter P).length =
        ((allVec m).filter (fun u => P (vcons false (vcons false u)))).length +
        ((allVec m).filter (fun u => P (vcons false (vcons true  u)))).length +
        ((allVec m).filter (fun u => P (vcons true  (vcons false u)))).length +
        ((allVec m).filter (fun u => P (vcons true  (vcons true  u)))).length := by
      intro m P
      simp only [allVec, List.filter_append, List.length_append, List.map_append,
        List.filter_map, List.length_map]
      simp only [Function.comp_def]
      omega
    have hsub : ∀ (b0 b1 : Bool) (u : Vec (2 * r)),
        blockZero mask (vcons b0 (vcons b1 u)) =
        ((!mask ⟨0, Nat.zero_lt_succ r⟩ || (!b0 && !b1)) && blockZero (fun i => mask i.succ) u) := by
      intro b0 b1 u
      simp only [blockZero, allFin]
      refine congrArg _ (congrArg (allFin r) (funext fun i => ?_))
      have hL : vcons b0 (vcons b1 u) ⟨2 * i.succ.val, by omega⟩ = u ⟨2 * i.val, by omega⟩ := by
        have : (⟨2 * i.succ.val, by omega⟩ : Fin (2 * (r + 1))) =
            Fin.succ (Fin.succ (⟨2 * i.val, by omega⟩ : Fin (2 * r))) := by ext; simp [Fin.succ]; omega
        rw [this]; rfl
      have hR : vcons b0 (vcons b1 u) ⟨2 * i.succ.val + 1, by omega⟩ = u ⟨2 * i.val + 1, by omega⟩ := by
        have : (⟨2 * i.succ.val + 1, by omega⟩ : Fin (2 * (r + 1))) =
            Fin.succ (Fin.succ (⟨2 * i.val + 1, by omega⟩ : Fin (2 * r))) := by ext; simp [Fin.succ]; omega
        rw [this]; rfl
      rw [hL, hR]
    have hff : ∀ l : List (Vec (2 * r)), (l.filter (fun _ => false)).length = 0 := fun l => by
      induction l with
      | nil => rfl
      | cons _ _ ihf => simp [ihf]
    change ((allVec (2 * r + 2)).filter (blockZero mask)).length = _
    rw [hsplit2 (2 * r) (blockZero mask)]
    simp only [hsub, countFalse]
    cases hm0 : mask ⟨0, Nat.zero_lt_succ r⟩
    · simp only [Bool.not_false, Bool.true_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        ih (fun i => mask i.succ)]
      have : 4 ^ (1 + countFalse r (fun i => mask i.succ)) = 4 * 4 ^ countFalse r (fun i => mask i.succ) := by
        rw [Nat.pow_add, Nat.pow_one]
      omega
    · simp only [Bool.not_true, Bool.not_false, Bool.false_or, Bool.and_false, Bool.false_and,
        Bool.true_and, ↓reduceIte, hff, Nat.add_zero, Nat.zero_add, ih (fun i => mask i.succ)]

theorem filter_bijection_length {m : Nat} (M A : Vec m → Vec m)
    (hMA : ∀ t, M (A t) = t) (hAM : ∀ x, A (M x) = x) (P : Vec m → Bool) :
    ((allVec m).filter (fun x => P (M x))).length = ((allVec m).filter P).length := by
  have h1 := nodup_length_le
    (nodup_map (f := M) (fun x y hxy => by rw [← hAM x, ← hAM y, hxy]) (nodup_filter (fun x => P (M x)) (allVec_nodup m)))
    (l2 := (allVec m).filter P) (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact List.mem_filter.mpr ⟨mem_allVec m _, (List.mem_filter.mp hx).2⟩)
  have h2 := nodup_length_le
    (nodup_map (f := A) (fun t1 t2 ht => by rw [← hMA t1, ← hMA t2, ht]) (nodup_filter P (allVec_nodup m)))
    (l2 := (allVec m).filter (fun x => P (M x))) (fun x hx => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact List.mem_filter.mpr ⟨mem_allVec m _, by rw [hMA]; exact (List.mem_filter.mp ht).2⟩)
  simp only [List.length_map] at h1 h2
  omega

/-- **General Nonsingular Quadratic Pair Theorem (`nonsingular_pair_lower_r_plus_2`):**
    For EVERY `r ≥ 3` and ANY two quadratic functions `f, g : Vec (2*r) → Bool` such that
    `f`, `g`, and `f ⊕ g` are ALL nondegenerate, every unrestricted circuit computing `(f, g)`
    requires at least `r + 2` AND gates! -/
theorem nonsingular_pair_lower_r_plus_2 {r k : Nat} (hr : 3 ≤ r)
    {f g : Vec (2 * r) → Bool}
    (hfq : IsQuadratic f) (hgq : IsQuadratic g)
    (hfnd : Nondegenerate f) (hgnd : Nondegenerate g) (hfgnd : Nondegenerate (plus f g))
    (p : Program k (vecInputs (2 * r)) (fun h => h = f ∨ h = g)) :
    r + 2 ≤ k := by
  by_cases hge : r + 2 ≤ k
  · exact hge
  · exfalso
    -- Pad `p` to `Program (r + 1)`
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
    have p1 : Program (r + 1) (vecInputs (2 * r)) (fun h => h = f ∨ h = g) := by
      have heq : k + (r + 1 - k) = r + 1 := by omega
      rw [← heq]; exact hpad p
    -- Extract the first `r` gates and the 1-gate tail!
    obtain ⟨gs, cL, cR, aL, aR, α, β, htri, hgi, tail⟩ := extract_prefix p1
    cases tail with
    | @gate _ _ _ Llast Rlast hLlast hRlast tail0 =>
      cases tail0 with
      | done hdec =>
        let B_r := addWires (vecInputs (2 * r)) gs
        have hf_last := hdec f (Or.inl rfl)
        have hg_last := hdec g (Or.inr rfl)
        obtain ⟨cf, bf, hbf, hef⟩ := lastCoefficient hf_last
        obtain ⟨cg, bg, hbg, heg⟩ := lastCoefficient hg_last
        -- Pick `(h0, h1)` from `{f, g, f ⊕ g}` with `h0 ∈ Aff B_r` and `h1 ∈ Aff (addWire B_r (mul Llast Rlast))`!
        have hsplit : ∃ (h0 h1 : Vec (2 * r) → Bool),
            IsQuadratic h0 ∧ IsQuadratic h1 ∧
            Nondegenerate h0 ∧ Nondegenerate h1 ∧ Nondegenerate (plus h0 h1) ∧
            Aff B_r h0 ∧ Aff (addWire B_r (mul Llast Rlast)) h1 := by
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
        -- Apply Optimal Scalar Saturation to `h0`!
        obtain ⟨M, A, c0, a0, hM_spec, hMA, hAM, hM_lin, hgs_raw, hh0_eq⟩ :=
          optimal_scalar_saturation gs cL cR aL aR α β htri hgi hq0 hnd0 hh0_aff
        -- Every decoder `a ∈ Aff B_r` has `(correlation (allVec (2*r)) h1 a)^2 ≤ 2^(3*r)`!
        have hdec_corr : ∀ a : Signal (Vec (2 * r)), Aff B_r a →
            correlation (allVec (2 * r)) h1 a * correlation (allVec (2 * r)) h1 a ≤ ((2 ^ (3 * r) : Nat) : Int) := by
          intro a ha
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
          -- Compute `polar R u v` in terms of `polar h1` and `S` (and also `polar (plus h0 h1)` and `!S`)!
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
          -- Helper: `kerList R` is closed under `vxor` and disjoint from `K_mask` whenever `polar R = polar target` on `K_mask`!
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
          -- Bound 1: `|kerList R| * 4^(countFalse S) ≤ 2^(2*r)` (via `hnd1`)
          have hB1 : (kerList R).length * 4 ^ countFalse r S ≤ 2 ^ (2 * r) := by
            let KS := (allVec (2 * r)).filter (fun v => blockZero S (M v))
            have hlenS : KS.length = 4 ^ countFalse r S := by
              rw [filter_bijection_length M A hMA hAM (blockZero S), blockZero_filter_length]
            rw [← hlenS]
            refine nodup_flatMap_vxor (nodup_filter _ (allVec_nodup _)) (nodup_filter _ (allVec_nodup _))
              hker_cl (hK_cl S) ?_
            intro u hu v hv heq
            subst heq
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
              simp only [R, polar_plus, hw, ha0] at hR0
              cases hR0
          -- Bound 2: `|kerList R| * 4^(countFalse (!S)) ≤ 2^(2*r)` (via `hnd01`)
          have hB2 : (kerList R).length * 4 ^ countFalse r (fun i => !S i) ≤ 2 ^ (2 * r) := by
            let KSc := (allVec (2 * r)).filter (fun v => blockZero (fun i => !S i) (M v))
            have hlenSc : KSc.length = 4 ^ countFalse r (fun i => !S i) := by
              rw [filter_bijection_length M A hMA hAM (blockZero (fun i => !S i)), blockZero_filter_length]
            rw [← hlenSc]
            refine nodup_flatMap_vxor (nodup_filter _ (allVec_nodup _)) (nodup_filter _ (allVec_nodup _))
              hker_cl (hK_cl (fun i => !S i)) ?_
            intro u hu v hv heq
            subst heq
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
          -- Multiply `hB1` and `hB2` -> `|kerList R|^2 ≤ 2^(2*r)` -> `|kerList R| ≤ 2^r`!
          have hker_le : (kerList R).length ≤ 2 ^ r := by
            have hmul := Nat.mul_le_mul hB1 hB2
            have hpow : 4 ^ countFalse r S * 4 ^ countFalse r (fun i => !S i) = 2 ^ (2 * r) := by
              rw [← Nat.pow_add, countFalse_compl]
              have h4 : (4 : Nat) = 2 ^ 2 := rfl
              rw [h4, ← Nat.pow_mul]
            have hrearr : (kerList R).length * 4 ^ countFalse r S *
                ((kerList R).length * 4 ^ countFalse r (fun i => !S i)) =
                (kerList R).length * (kerList R).length * 2 ^ (2 * r) := by
              rw [← hpow]; ac_rfl
            rw [hrearr] at hmul
            have hpos : 0 < 2 ^ (2 * r) := Nat.pow_pos (by omega)
            have hsq_le : (kerList R).length * (kerList R).length ≤ 2 ^ (2 * r) :=
              Nat.le_of_mul_le_mul_right hmul hpos
            have h2r : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [← Nat.pow_add, Nat.two_mul]
            rw [h2r] at hsq_le
            by_cases hgt : (kerList R).length ≤ 2 ^ r
            · exact hgt
            · exfalso
              have hlt : 2 ^ r < (kerList R).length := by omega
              have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
              omega
          -- Apply Quadratic Gauss-Sum bound!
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
        -- Finally, the ONE remaining gate `g_r = mul Llast Rlast` gives `2^(4*r) ≤ 4 * 2^(3*r) = 2^(3*r + 2)`, contradicting `r ≥ 3`!
        obtain ⟨c1, b1, hb1, he1⟩ := lastCoefficient hh1_aff
        have hself : correlation (allVec (2 * r)) h1 h1 = ((2 ^ (2 * r) : Nat) : Int) := by
          rw [correlation_self, allVec_length]
        have hex_big : ∃ a : Signal (Vec (2 * r)), Aff B_r a ∧
            (((2 ^ (2 * r) : Nat) : Int) ≤ 2 * correlation (allVec (2 * r)) h1 a ∨
             ((2 ^ (2 * r) : Nat) : Int) ≤ - (2 * correlation (allVec (2 * r)) h1 a)) := by
          cases c1
          · have hEq : h1 = b1 := by rw [he1]; funext x; simp [plus, scale]
            refine ⟨b1, hb1, Or.inl ?_⟩
            rw [← hEq, hself]
            have : (0 : Int) ≤ ((2 ^ (2 * r) : Nat) : Int) := Int.natCast_nonneg _
            omega
          · have hEq : h1 = plus b1 (mul Llast Rlast) := by rw [he1]; funext x; simp [plus, scale]
            have hid := correlation_gate (allVec (2 * r)) h1 b1 Llast Rlast
            rw [← hEq, hself] at hid
            -- At least one of the 4 terms has `2 * |term| ≥ 2^(2*r)`!
            by_cases h0' : ((2 ^ (2 * r) : Nat) : Int) ≤ 2 * correlation (allVec (2 * r)) h1 b1 ∨
                ((2 ^ (2 * r) : Nat) : Int) ≤ -(2 * correlation (allVec (2 * r)) h1 b1)
            · exact ⟨b1, hb1, h0'⟩
            by_cases h1' : ((2 ^ (2 * r) : Nat) : Int) ≤ 2 * correlation (allVec (2 * r)) h1 (plus b1 Llast) ∨
                ((2 ^ (2 * r) : Nat) : Int) ≤ -(2 * correlation (allVec (2 * r)) h1 (plus b1 Llast))
            · exact ⟨plus b1 Llast, .add hb1 hLlast, h1'⟩
            by_cases h2' : ((2 ^ (2 * r) : Nat) : Int) ≤ 2 * correlation (allVec (2 * r)) h1 (plus b1 Rlast) ∨
                ((2 ^ (2 * r) : Nat) : Int) ≤ -(2 * correlation (allVec (2 * r)) h1 (plus b1 Rlast))
            · exact ⟨plus b1 Rlast, .add hb1 hRlast, h2'⟩
            · refine ⟨plus b1 (plus Llast Rlast), .add hb1 (.add hLlast hRlast), ?_⟩
              omega
        obtain ⟨a, ha, hbig⟩ := hex_big
        have hsq_ub := hdec_corr a ha
        have hsq_lb : ((2 ^ (4 * r) : Nat) : Int) ≤ 4 * (correlation (allVec (2 * r)) h1 a * correlation (allVec (2 * r)) h1 a) := by
          have hpow4 : ((2 ^ (4 * r) : Nat) : Int) = ((2 ^ (2 * r) : Nat) : Int) * ((2 ^ (2 * r) : Nat) : Int) := by
            have : 2 ^ (4 * r) = 2 ^ (2 * r) * 2 ^ (2 * r) := by rw [← Nat.pow_add]; congr 1; omega
            rw [← Int.natCast_mul, this]
          rw [hpow4]
          rcases hbig with hpos | hneg
          · have hnn : (0 : Int) ≤ ((2 ^ (2 * r) : Nat) : Int) := Int.natCast_nonneg _
            have hm := Int.mul_le_mul hpos hpos hnn (by omega)
            have h4 : (2 * correlation (allVec (2 * r)) h1 a) * (2 * correlation (allVec (2 * r)) h1 a) =
                4 * (correlation (allVec (2 * r)) h1 a * correlation (allVec (2 * r)) h1 a) := by
              generalize correlation (allVec (2 * r)) h1 a = z
              rw [Int.mul_assoc, Int.mul_left_comm z 2 z, ← Int.mul_assoc 2 2]; rfl
            omega
          · have hnn : (0 : Int) ≤ ((2 ^ (2 * r) : Nat) : Int) := Int.natCast_nonneg _
            have hm := Int.mul_le_mul hneg hneg hnn (by omega)
            have h4 : -(2 * correlation (allVec (2 * r)) h1 a) * -(2 * correlation (allVec (2 * r)) h1 a) =
                4 * (correlation (allVec (2 * r)) h1 a * correlation (allVec (2 * r)) h1 a) := by
              generalize correlation (allVec (2 * r)) h1 a = z
              rw [Int.neg_mul_neg, Int.mul_assoc, Int.mul_left_comm z 2 z, ← Int.mul_assoc 2 2]; rfl
            omega
        have hcontra : ((2 ^ (4 * r) : Nat) : Int) ≤ ((2 ^ (3 * r + 2) : Nat) : Int) := by
          have h4p : 4 * ((2 ^ (3 * r) : Nat) : Int) = ((2 ^ (3 * r + 2) : Nat) : Int) := by
            have : 4 * 2 ^ (3 * r) = 2 ^ (3 * r + 2) := by
              rw [Nat.pow_add]; simp [Nat.mul_comm]
            have h4c : (4 : Int) = ((4 : Nat) : Int) := rfl
            rw [h4c, ← Int.natCast_mul, this]
          omega
        have hnat : 2 ^ (4 * r) ≤ 2 ^ (3 * r + 2) := Int.ofNat_le.mp hcontra
        have hexp : 4 * r ≤ 3 * r + 2 := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hnat
        omega

/-! ### 7. Concrete Specialization: Unconditional `11 ≤ MC(q 123, q 174)` on `BitVec 18` -/

open ThreeByThreeLower

def ofVecAux : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, v => (if v ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + 2 * ofVecAux n (fun i => v i.succ)

theorem ofVecAux_testBit (n : Nat) (v : Fin n → Bool) (i : Nat) (hi : i < n) :
    (ofVecAux n v).testBit i = v ⟨i, hi⟩ := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [ofVecAux]
    cases i with
    | zero =>
      cases h0 : v ⟨0, Nat.zero_lt_succ n⟩ <;> simp [Nat.testBit_zero, Nat.add_mod]
    | succ i =>
      have hdiv : ((if v ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + 2 * ofVecAux n (fun j => v j.succ)) / 2 =
          ofVecAux n (fun j => v j.succ) := by
        cases v ⟨0, Nat.zero_lt_succ n⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      rw [Nat.testBit_succ, hdiv]
      exact ih (fun j => v j.succ) i (by omega)

def ofVec18 (v : Vec 18) : BitVec 18 :=
  BitVec.ofNat 18 (ofVecAux 18 v)

def toVec18 (x : BitVec 18) : Vec 18 :=
  fun i => x.getLsbD i.val

theorem ofVec18_getLsbD (v : Vec 18) (i : Nat) (hi : i < 18) :
    (ofVec18 v).getLsbD i = v ⟨i, hi⟩ := by
  rw [ofVec18, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
  exact ofVecAux_testBit 18 v i hi

def qVec (m : Mask) (v : Vec 18) : Bool := q m (ofVec18 v)

/-- Explicit bilinear polar matrix of `qVec m` (`3` identical copies of the `3 × 3` matrix `m`). -/
def mat3Entry (m : Mask) (i j : Fin 3) : Bool := m.getLsbD (3 * i.val + j.val)

def block3Polar (m : Mask) (u v : Vec 18) : Bool :=
  xorFin 3 fun k =>
    xorFin 3 fun i =>
      xorFin 3 fun j =>
        mat3Entry m i j &&
        xor (u ⟨3 * i.val + k.val, by omega⟩ && v ⟨9 + 3 * k.val + j.val, by omega⟩)
            (v ⟨3 * i.val + k.val, by omega⟩ && u ⟨9 + 3 * k.val + j.val, by omega⟩)

theorem port_ofVec18 (i j : Fin 3) (v : Vec 18) :
    port i.val j.val (ofVec18 v) =
      xorFin 3 (fun k => v ⟨3 * i.val + k.val, by omega⟩ && v ⟨9 + 3 * k.val + j.val, by omega⟩) := by
  simp only [port, xorFin, ofVec18_getLsbD _ _ (by omega : 3 * i.val < 18),
    ofVec18_getLsbD _ _ (by omega : 9 + j.val < 18),
    ofVec18_getLsbD _ _ (by omega : 3 * i.val + 1 < 18),
    ofVec18_getLsbD _ _ (by omega : 12 + j.val < 18),
    ofVec18_getLsbD _ _ (by omega : 3 * i.val + 2 < 18),
    ofVec18_getLsbD _ _ (by omega : 15 + j.val < 18), Bool.xor_false]
  rfl

theorem qVec_eq_xorFin (m : Mask) (v : Vec 18) :
    qVec m v =
      xorFin 3 (fun k =>
        xorFin 3 (fun i =>
          xorFin 3 (fun j =>
            mat3Entry m i j && (v ⟨3 * i.val + k.val, by omega⟩ && v ⟨9 + 3 * k.val + j.val, by omega⟩)))) := by
  have hq : qVec m v =
      xorFin 3 (fun i =>
        xorFin 3 (fun j =>
          mat3Entry m i j && port i.val j.val (ofVec18 v))) := by
    simp only [qVec, q, qAux, xorFin, mat3Entry, Bool.xor_false, Fin.val_succ]
    generalize (m.getLsbD 0 && port 0 0 (ofVec18 v)) = x0
    generalize (m.getLsbD 1 && port 0 1 (ofVec18 v)) = x1
    generalize (m.getLsbD 2 && port 0 2 (ofVec18 v)) = x2
    generalize (m.getLsbD 3 && port 1 0 (ofVec18 v)) = x3
    generalize (m.getLsbD 4 && port 1 1 (ofVec18 v)) = x4
    generalize (m.getLsbD 5 && port 1 2 (ofVec18 v)) = x5
    generalize (m.getLsbD 6 && port 2 0 (ofVec18 v)) = x6
    generalize (m.getLsbD 7 && port 2 1 (ofVec18 v)) = x7
    generalize (m.getLsbD 8 && port 2 2 (ofVec18 v)) = x8
    have hcomm : ∀ a b : Bool, xor a b = xor b a := Bool.xor_comm
    have hassoc : ∀ a b c : Bool, xor (xor a b) c = xor a (xor b c) := Bool.xor_assoc
    simp only [hassoc]
    -- Reorder `x8 ⊕ x7 ⊕ x6 ⊕ x5 ⊕ x4 ⊕ x3 ⊕ x2 ⊕ x1 ⊕ x0` to `x0 ⊕ ... ⊕ x8`
    have hrev : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bool,
        xor a8 (xor a7 (xor a6 (xor a5 (xor a4 (xor a3 (xor a2 (xor a1 a0))))))) =
        xor a0 (xor a1 (xor a2 (xor a3 (xor a4 (xor a5 (xor a6 (xor a7 a8))))))) := by
      intro a0 a1 a2 a3 a4 a5 a6 a7 a8
      have s1 : ∀ x y : Bool, xor x y = xor y x := Bool.xor_comm
      have s2 : ∀ x y z : Bool, xor (xor x y) z = xor x (xor y z) := Bool.xor_assoc
      have s3 : ∀ x y z : Bool, xor x (xor y z) = xor y (xor x z) := fun x y z => by
        rw [← s2, s1 x y, s2]
      calc xor a8 (xor a7 (xor a6 (xor a5 (xor a4 (xor a3 (xor a2 (xor a1 a0)))))))
        _ = xor a8 (xor a7 (xor a6 (xor a5 (xor a4 (xor a3 (xor a2 (xor a0 a1))))))) := by rw [s1 a1 a0]
        _ = xor a0 (xor a8 (xor a7 (xor a6 (xor a5 (xor a4 (xor a3 (xor a2 a1))))))) := by
              rw [s3 a2 a0, s3 a3 a0, s3 a4 a0, s3 a5 a0, s3 a6 a0, s3 a7 a0, s3 a8 a0]
        _ = xor a0 (xor a8 (xor a7 (xor a6 (xor a5 (xor a4 (xor a3 (xor a1 a2))))))) := by rw [s1 a2 a1]
        _ = xor a0 (xor a1 (xor a8 (xor a7 (xor a6 (xor a5 (xor a4 (xor a3 a2))))))) := by
              rw [s3 a3 a1, s3 a4 a1, s3 a5 a1, s3 a6 a1, s3 a7 a1, s3 a8 a1]
        _ = xor a0 (xor a1 (xor a8 (xor a7 (xor a6 (xor a5 (xor a4 (xor a2 a3))))))) := by rw [s1 a3 a2]
        _ = xor a0 (xor a1 (xor a2 (xor a8 (xor a7 (xor a6 (xor a5 (xor a4 a3))))))) := by
              rw [s3 a4 a2, s3 a5 a2, s3 a6 a2, s3 a7 a2, s3 a8 a2]
        _ = xor a0 (xor a1 (xor a2 (xor a8 (xor a7 (xor a6 (xor a5 (xor a3 a4))))))) := by rw [s1 a4 a3]
        _ = xor a0 (xor a1 (xor a2 (xor a3 (xor a8 (xor a7 (xor a6 (xor a5 a4))))))) := by
              rw [s3 a5 a3, s3 a6 a3, s3 a7 a3, s3 a8 a3]
        _ = xor a0 (xor a1 (xor a2 (xor a3 (xor a8 (xor a7 (xor a6 (xor a4 a5))))))) := by rw [s1 a5 a4]
        _ = xor a0 (xor a1 (xor a2 (xor a3 (xor a4 (xor a8 (xor a7 (xor a6 a5))))))) := by
              rw [s3 a6 a4, s3 a7 a4, s3 a8 a4]
        _ = xor a0 (xor a1 (xor a2 (xor a3 (xor a4 (xor a8 (xor a7 (xor a5 a6))))))) := by rw [s1 a6 a5]
        _ = xor a0 (xor a1 (xor a2 (xor a3 (xor a4 (xor a5 (xor a8 (xor a7 a6))))))) := by
              rw [s3 a7 a5, s3 a8 a5]
        _ = xor a0 (xor a1 (xor a2 (xor a3 (xor a4 (xor a5 (xor a8 (xor a6 a7))))))) := by rw [s1 a7 a6]
        _ = xor a0 (xor a1 (xor a2 (xor a3 (xor a4 (xor a5 (xor a6 (xor a8 a7))))))) := by rw [s3 a8 a6]
        _ = xor a0 (xor a1 (xor a2 (xor a3 (xor a4 (xor a5 (xor a6 (xor a7 a8))))))) := by rw [s1 a8 a7]
    exact hrev x0 x1 x2 x3 x4 x5 x6 x7 x8
  rw [hq]
  rw [xorFin_congr fun i => xorFin_congr fun j => by
    rw [port_ofVec18 i j v, ← xorFin_and_left]]
  rw [xorFin_congr fun i => xorFin_comm 3 3 _]
  rw [xorFin_comm 3 3 _]

theorem qVec_isQuadratic (m : Mask) : IsQuadratic (qVec m) := by
  have heq : qVec m = fun v =>
      xorFin 3 (fun k =>
        xorFin 3 (fun i =>
          xorFin 3 (fun j =>
            mat3Entry m i j && (v ⟨3 * i.val + k.val, by omega⟩ && v ⟨9 + 3 * k.val + j.val, by omega⟩)))) :=
    funext (qVec_eq_xorFin m)
  rw [heq]
  refine quad_xorFin _ fun k => quad_xorFin _ fun i => quad_xorFin _ fun j => ?_
  cases mat3Entry m i j
  · have h := quad_affine (m := 18) false vzero
    have hz : (fun x : Vec 18 => xor false (vdot vzero x)) =
        (fun v => false && (v ⟨3 * i.val + k.val, by omega⟩ && v ⟨9 + 3 * k.val + j.val, by omega⟩)) :=
      funext fun x => by simp [vdot_zero_left]
    rwa [hz] at h
  · have hmul : (fun v : Vec 18 => true && (v ⟨3 * i.val + k.val, by omega⟩ && v ⟨9 + 3 * k.val + j.val, by omega⟩)) =
        fun v => xor false (vdot (vbasis ⟨3 * i.val + k.val, by omega⟩) v) &&
                 xor false (vdot (vbasis ⟨9 + 3 * k.val + j.val, by omega⟩) v) := by
      funext v; simp [vdot_vbasis_left]
    rw [hmul]; exact quad_mul_affine false false _ _

theorem polar_qVec (m : Mask) (u v : Vec 18) : polar (qVec m) u v = block3Polar m u v := by
  have heq : qVec m = fun x =>
      xorFin 3 (fun k =>
        xorFin 3 (fun i =>
          xorFin 3 (fun j =>
            mat3Entry m i j && (x ⟨3 * i.val + k.val, by omega⟩ && x ⟨9 + 3 * k.val + j.val, by omega⟩)))) :=
    funext (qVec_eq_xorFin m)
  rw [heq]
  simp only [block3Polar, polar_xorFin]
  refine xorFin_congr fun k => xorFin_congr fun i => xorFin_congr fun j => ?_
  cases mat3Entry m i j
  · simp [polar]
  · simp only [Bool.true_and, polar, vzero, vxor, Bool.and_false, Bool.false_xor]
    generalize u ⟨3 * i.val + k.val, by omega⟩ = a1
    generalize v ⟨3 * i.val + k.val, by omega⟩ = b1
    generalize u ⟨9 + 3 * k.val + j.val, by omega⟩ = a2
    generalize v ⟨9 + 3 * k.val + j.val, by omega⟩ = b2
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> rfl

/-- Helper: Any `3 × 3` invertible mask `m` gives a nondegenerate `qVec m` on `Vec 18`! -/
private def mat3NondegBool (m : Mask) : Bool :=
  -- Check all 7 nonzero 3-bit vectors `a` have `M^T a ≠ 0` and `M a ≠ 0`!
  allFin 3 (fun _ => true) &&
  ((List.range 8).filter (fun x => x != 0)).all fun x =>
    let v : Fin 3 → Bool := fun i => (x >>> i.val) &&& 1 == 1
    (List.finRange 3).any (fun j => xorFin 3 (fun i => mat3Entry m i j && v i)) &&
    (List.finRange 3).any (fun i => xorFin 3 (fun j => mat3Entry m i j && v j))

private theorem qVec_nondegenerate_of_mat3 (m : Mask) (h : mat3NondegBool m = true) :
    Nondegenerate (qVec m) := by
  intro v hv
  -- Find a coordinate `idx : Fin 18` where `v idx = true`
  have hex : ∃ idx : Fin 18, v idx = true := by
    by_cases hall : allFin 18 (fun i => !v i) = true
    · exfalso; apply hv; funext i
      have := allFin_true_iff.mp hall i
      simpa [vzero] using this
    · have hf : ∀ (n : Nat) (P : Fin n → Bool), allFin n (fun i => !P i) = false → ∃ i, P i = true := by
        intro n
        induction n with
        | zero => intro P hp; simp [allFin] at hp
        | succ n ihn =>
          intro P hp; simp only [allFin] at hp
          cases h0 : P ⟨0, Nat.zero_lt_succ n⟩
          · simp only [h0, Bool.not_false, Bool.true_and] at hp
            obtain ⟨j, hj⟩ := ihn (fun i => P i.succ) hp
            exact ⟨j.succ, hj⟩
          · exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
      exact hf 18 v (Bool.eq_false_iff.mpr hall)
  obtain ⟨idx, hidx⟩ := hex
  have hfin3 : ∀ k : Fin 3, k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ ∨ k = ⟨2, by decide⟩ := by
    intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => left; rfl
    | 1, _ => right; left; rfl
    | 2, _ => right; right; rfl
  have hcheck : ∀ (w : Fin 3 → Bool), (∃ i, w i = true) →
      (∃ j : Fin 3, xorFin 3 (fun i => mat3Entry m i j && w i) = true) ∧
      (∃ i : Fin 3, xorFin 3 (fun j => mat3Entry m i j && w j) = true) := by
    intro w ⟨i0, hi0⟩
    let x : Nat := (if w ⟨0, by decide⟩ then 1 else 0) + (if w ⟨1, by decide⟩ then 2 else 0) + (if w ⟨2, by decide⟩ then 4 else 0)
    have hx_lt : x < 8 := by
      dsimp only [x]
      generalize w ⟨0, by decide⟩ = b0; generalize w ⟨1, by decide⟩ = b1; generalize w ⟨2, by decide⟩ = b2
      cases b0 <;> cases b1 <;> cases b2 <;> decide
    have hx_nz : x ≠ 0 := by
      dsimp only [x]
      rcases hfin3 i0 with rfl | rfl | rfl <;>
        (revert hi0; generalize w ⟨0, by decide⟩ = b0; generalize w ⟨1, by decide⟩ = b1; generalize w ⟨2, by decide⟩ = b2;
         cases b0 <;> cases b1 <;> cases b2 <;> decide)
    have hw_app : ∀ i : Fin 3, ((x >>> i.val) &&& 1 == 1) = w i := by
      intro i
      dsimp only [x]
      rcases hfin3 i with rfl | rfl | rfl <;>
        (generalize w ⟨0, by decide⟩ = b0; generalize w ⟨1, by decide⟩ = b1; generalize w ⟨2, by decide⟩ = b2;
         cases b0 <;> cases b1 <;> cases b2 <;> rfl)
    have hmem : x ∈ (List.range 8).filter (fun z => z != 0) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hx_lt, bne_iff_ne.mpr hx_nz⟩
    simp only [mat3NondegBool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
    obtain ⟨⟨j, _, hj⟩, ⟨i, _, hi⟩⟩ := h.2 x hmem
    simp only [hw_app] at hj hi
    exact ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
  by_cases hlt : idx.val < 9
  · -- Nonzero in `A`-block `k0 = idx.val % 3`: pair with `B`-basis vector `vbasis (9 + 3*k0 + j0)`!
    let k0 : Fin 3 := ⟨idx.val % 3, by omega⟩
    let w : Fin 3 → Bool := fun i => v ⟨3 * i.val + k0.val, by omega⟩
    have hw_nz : ∃ i, w i = true := ⟨⟨idx.val / 3, by omega⟩, by
      dsimp only [w, k0]
      have : (⟨3 * (idx.val / 3) + idx.val % 3, by omega⟩ : Fin 18) = idx := by ext; dsimp only; omega
      rw [this]; exact hidx⟩
    obtain ⟨⟨j0, hj0⟩, _⟩ := hcheck w hw_nz
    refine ⟨vbasis ⟨9 + 3 * k0.val + j0.val, by omega⟩, ?_⟩
    rw [polar_qVec]; dsimp only [block3Polar]
    rw [xorFin_single k0]
    · rw [← hj0]
      refine xorFin_congr fun i => ?_
      rw [xorFin_single j0]
      · simp only [vbasis]
        have hne : (⟨9 + 3 * k0.val + j0.val, by omega⟩ : Fin 18) ≠ ⟨3 * i.val + k0.val, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        simp [hne, w, Bool.and_comm]
      · intro j hjj
        simp only [vbasis]
        have h1 : (⟨9 + 3 * k0.val + j0.val, by omega⟩ : Fin 18) ≠ ⟨3 * i.val + k0.val, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        have h2 : (⟨9 + 3 * k0.val + j0.val, by omega⟩ : Fin 18) ≠ ⟨9 + 3 * k0.val + j.val, by omega⟩ := by
          intro heq; apply hjj; ext; have := congrArg Fin.val heq; dsimp only at this; omega
        simp [h1, h2]
    · intro k hkk
      rw [xorFin_congr fun i => xorFin_congr fun j => ?_]
      · rw [xorFin_congr fun _ => xorFin_zero 3, xorFin_zero 3]
      · simp only [vbasis]
        have h1 : (⟨9 + 3 * k0.val + j0.val, by omega⟩ : Fin 18) ≠ ⟨3 * i.val + k.val, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        have h2 : (⟨9 + 3 * k0.val + j0.val, by omega⟩ : Fin 18) ≠ ⟨9 + 3 * k.val + j.val, by omega⟩ := by
          intro heq; apply hkk; ext; have := congrArg Fin.val heq; dsimp only at this; omega
        simp [h1, h2]
  · -- Nonzero in `B`-block `k0 = (idx.val - 9) / 3`: pair with `A`-basis vector `vbasis (3*i0 + k0)`!
    let k0 : Fin 3 := ⟨(idx.val - 9) / 3, by omega⟩
    let w : Fin 3 → Bool := fun j => v ⟨9 + 3 * k0.val + j.val, by omega⟩
    have hw_nz : ∃ j, w j = true := ⟨⟨(idx.val - 9) % 3, by omega⟩, by
      dsimp only [w, k0]
      have : (⟨9 + 3 * ((idx.val - 9) / 3) + (idx.val - 9) % 3, by omega⟩ : Fin 18) = idx := by ext; dsimp only; omega
      rw [this]; exact hidx⟩
    obtain ⟨_, ⟨i0, hi0⟩⟩ := hcheck w hw_nz
    refine ⟨vbasis ⟨3 * i0.val + k0.val, by omega⟩, ?_⟩
    rw [polar_qVec]; dsimp only [block3Polar]
    rw [xorFin_single k0]
    · rw [xorFin_single i0]
      · rw [← hi0]
        refine xorFin_congr fun j => ?_
        simp only [vbasis]
        have hne : (⟨3 * i0.val + k0.val, by omega⟩ : Fin 18) ≠ ⟨9 + 3 * k0.val + j.val, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        simp [hne, w]
      · intro i hii
        rw [xorFin_congr fun j => ?_]
        · exact xorFin_zero 3
        · simp only [vbasis]
          have h1 : (⟨3 * i0.val + k0.val, by omega⟩ : Fin 18) ≠ ⟨3 * i.val + k0.val, by omega⟩ := by
            intro heq; apply hii; ext; have := congrArg Fin.val heq; dsimp only at this; omega
          have h2 : (⟨3 * i0.val + k0.val, by omega⟩ : Fin 18) ≠ ⟨9 + 3 * k0.val + j.val, by omega⟩ := by
            intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
          simp [h1, h2]
    · intro k hkk
      rw [xorFin_congr fun i => xorFin_congr fun j => ?_]
      · rw [xorFin_congr fun _ => xorFin_zero 3, xorFin_zero 3]
      · simp only [vbasis]
        have h1 : (⟨3 * i0.val + k0.val, by omega⟩ : Fin 18) ≠ ⟨3 * i.val + k.val, by omega⟩ := by
          intro heq; apply hkk; ext; have := congrArg Fin.val heq; dsimp only at this; omega
        have h2 : (⟨3 * i0.val + k0.val, by omega⟩ : Fin 18) ≠ ⟨9 + 3 * k.val + j.val, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        simp [h1, h2]

theorem qVec123_nondegenerate : Nondegenerate (qVec 123) :=
  qVec_nondegenerate_of_mat3 123 (by decide)

theorem qVec174_nondegenerate : Nondegenerate (qVec 174) :=
  qVec_nondegenerate_of_mat3 174 (by decide)

theorem qVec213_nondegenerate : Nondegenerate (qVec 213) :=
  qVec_nondegenerate_of_mat3 213 (by decide)

/-- **UNCONDITIONAL PAIR LOWER BOUND (`pair_123_174_lower11`):**
    Every unrestricted Boolean XOR–AND circuit computing `(q 123, q 174)` on `BitVec 18`
    requires at least **11 AND gates**! (Zero Mirwald–Schnorr, zero search, pure algebra.) -/
theorem pair_123_174_lower11 {k : Nat}
    (p : Program k inputs (outputs [123, 174])) : 11 ≤ k := by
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
  exact nonsingular_pair_lower_r_plus_2 (r := 9) (by omega)
    (qVec_isQuadratic 123) (qVec_isQuadratic 174)
    qVec123_nondegenerate qVec174_nondegenerate hnd12 hpull

#print axioms optimal_scalar_saturation
#print axioms gauss_sum_sq_le
#print axioms nonsingular_pair_lower_r_plus_2
#print axioms pair_123_174_lower11

end BeyondStrassen.OptimalQuadraticPairLower
