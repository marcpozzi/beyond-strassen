import MultiElim
import ShareUpperAll

/-! Self-contained pure-kernel Lean 4 proof of the exact unrestricted Boolean
    multiplicative complexity of 2×2 by 2×c binary matrix multiplication:
      MC(⟨2, 2, c⟩) = 3c + 1   for all c ≥ 1.

    This formalizes Obuchi's Theorem G (3 Dec 2026) directly over `Restriction.Program`
    using multi-output private-variable elimination (`MultiElim.eliminate_multi`),
    last-gate cutting (`Restriction.lastCut`), and a self-contained F_2 linear
    algebra library (Steinitz exchange, Gaussian kernel bases, exact rank-nullity,
    double orthogonal complement, and dual basis inversion).

    Immediate self-contained corollaries in this module:
      1. `two_by_two_batch_lower` & `two_by_two_batch_upper`: MC(⟨2, 2, c⟩) = 3c + 1.
      2. `diag_product_batch_lower`: MC ≥ 6s + 1 for all s ≥ 1 diagonal-product batches,
         matching `ShareUpper.batch_equal_products` (exact 6s + 1 for all s ≥ 1).
      3. `all_67_spaces_lower`: MC ≥ 13 for EVERY linear difference space L ⊆ M_2(F_2),
         matching `ShareUpperAll.all_34_spaces_upper` (exact 13 for all 34 spaces). -/
namespace BeyondStrassen.TwoByTwoBatchLower
open BeyondStrassen.Restriction
open BeyondStrassen.Matrix
open PrivateVariables

/-! ### 1. Self-contained F_2 linear algebra over `Vec m := Fin m → Bool` -/

abbrev Vec (m : Nat) := Fin m → Bool

def vzero (m : Nat) : Vec m := fun _ => false
def vadd {m : Nat} (u v : Vec m) : Vec m := fun i => xor (u i) (v i)
def eVec (m : Nat) (i : Fin m) : Vec m := fun j => j == i

def vdot : {m : Nat} → Vec m → Vec m → Bool
  | 0, _, _ => false
  | m + 1, u, v =>
    xor (vdot (m := m) (fun i => u i.castSucc) (fun i => v i.castSucc))
        (u (Fin.last m) && v (Fin.last m))

private theorem castSucc_ne_last {n : Nat} (j : Fin n) : j.castSucc ≠ Fin.last n := by
  intro h
  have hv : j.val = n := by simpa using congrArg Fin.val h
  exact Nat.ne_of_lt j.isLt hv

private theorem castSucc_val_eq {n : Nat} {j : Fin n} {idx : Fin (n + 1)} (h : j.castSucc = idx) :
    j.val = idx.val := by
  simpa using congrArg Fin.val h

private theorem vadd_comm {m : Nat} (u v : Vec m) : vadd u v = vadd v u :=
  funext (fun _ => Bool.xor_comm _ _)

private theorem vadd_assoc {m : Nat} (u v w : Vec m) : vadd (vadd u v) w = vadd u (vadd v w) :=
  funext (fun _ => Bool.xor_assoc _ _ _)

private theorem vadd_self {m : Nat} (u : Vec m) : vadd u u = vzero m :=
  funext (fun _ => Bool.xor_self _)

private theorem vadd_zero_left {m : Nat} (u : Vec m) : vadd (vzero m) u = u :=
  funext (fun _ => Bool.false_xor _)

private theorem vadd_zero_right {m : Nat} (u : Vec m) : vadd u (vzero m) = u :=
  funext (fun _ => Bool.xor_false _)

private theorem vdot_comm : ∀ {m : Nat} (u v : Vec m), vdot u v = vdot v u := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro u v
    simp only [vdot, ih, Bool.and_comm]

theorem vdot_zero_left : ∀ {m : Nat} (v : Vec m), vdot (vzero m) v = false := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro v
    change xor (vdot (vzero m) (fun i => v i.castSucc)) (false && v (Fin.last m)) = false
    rw [ih]; rfl

private theorem vdot_zero_right : ∀ {m : Nat} (u : Vec m), vdot u (vzero m) = false := by
  intro m u; rw [vdot_comm]; exact vdot_zero_left u

private theorem vdot_add_left : ∀ {m : Nat} (u v w : Vec m),
    vdot (vadd u v) w = xor (vdot u w) (vdot v w) := by
  intro m
  induction m with
  | zero => intro _ _ _; rfl
  | succ m ih =>
    intro u v w
    change xor (vdot (vadd (fun i => u i.castSucc) (fun i => v i.castSucc)) (fun i => w i.castSucc))
               (xor (u (Fin.last m)) (v (Fin.last m)) && w (Fin.last m)) =
      xor (xor (vdot (fun i => u i.castSucc) (fun i => w i.castSucc)) (u (Fin.last m) && w (Fin.last m)))
          (xor (vdot (fun i => v i.castSucc) (fun i => w i.castSucc)) (v (Fin.last m) && w (Fin.last m)))
    rw [ih]
    generalize vdot (fun i => u i.castSucc) (fun i => w i.castSucc) = a
    generalize vdot (fun i => v i.castSucc) (fun i => w i.castSucc) = b
    generalize u (Fin.last m) = c; generalize v (Fin.last m) = d; generalize w (Fin.last m) = e
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private theorem vdot_add_right {m : Nat} (u v w : Vec m) :
    vdot u (vadd v w) = xor (vdot u v) (vdot u w) := by
  rw [vdot_comm, vdot_add_left, vdot_comm v u, vdot_comm w u]

theorem vdot_eVec : ∀ {m : Nat} (i : Fin m) (v : Vec m), vdot (eVec m i) v = v i := by
  intro m
  induction m with
  | zero => intro i; exact i.elim0
  | succ m ih =>
    intro i v
    simp only [vdot, eVec]
    by_cases hlast : i = Fin.last m
    · subst hlast
      have h0 : (fun j : Fin m => j.castSucc == Fin.last m) = vzero m :=
        funext (fun j => beq_false_of_ne (castSucc_ne_last j))
      rw [h0, vdot_zero_left]
      simp
    · have hlt : i.val < m := by
        have := i.isLt; have : i.val ≠ m := fun h => hlast (Fin.ext h); omega
      let i' : Fin m := ⟨i.val, hlt⟩
      have hcast : i'.castSucc = i := Fin.ext rfl
      have hne : (Fin.last m == i) = false := beq_false_of_ne (Ne.symm hlast)
      simp only [hne, Bool.false_and, Bool.xor_false]
      have heq : (fun j : Fin m => j.castSucc == i) = eVec m i' :=
        funext (fun j => by
          unfold eVec
          by_cases hj : j = i'
          · subst hj; simp [hcast]
          · have h1 : (j == i') = false := beq_false_of_ne hj
            have h2 : (j.castSucc == i) = false :=
              beq_false_of_ne (fun h => hj (Fin.ext (castSucc_val_eq h)))
            simp [h1, h2])
      rw [heq, ih i' (fun j => v j.castSucc), hcast]

private theorem vdot_eVec_right {m : Nat} (u : Vec m) (i : Fin m) : vdot u (eVec m i) = u i := by
  rw [vdot_comm, vdot_eVec]

def inSpan {m : Nat} : List (Vec m) → Vec m → Prop
  | [], x => x = vzero m
  | v :: vs, x => inSpan vs x ∨ inSpan vs (vadd x v)

def LinIndep {m : Nat} : List (Vec m) → Prop
  | [] => True
  | v :: vs => ¬ inSpan vs v ∧ LinIndep vs

private theorem inSpan_zero {m : Nat} : ∀ (L : List (Vec m)), inSpan L (vzero m) := by
  intro L; induction L with
  | nil => rfl
  | cons _ _ ih => exact Or.inl ih

private theorem inSpan_add {m : Nat} :
    ∀ (L : List (Vec m)) {x y : Vec m}, inSpan L x → inSpan L y → inSpan L (vadd x y) := by
  intro L
  induction L with
  | nil => intro x y hx hy; subst hx; subst hy; exact vadd_zero_left _
  | cons v vs ih =>
    intro x y hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (ih hx hy)
    · right
      have e : vadd (vadd x y) v = vadd x (vadd y v) := vadd_assoc x y v
      rw [e]; exact ih hx hy
    · right
      have e : vadd (vadd x y) v = vadd (vadd x v) y := by
        funext i; simp only [vadd]; cases x i <;> cases y i <;> cases v i <;> rfl
      rw [e]; exact ih hx hy
    · left
      have e : vadd x y = vadd (vadd x v) (vadd y v) := by
        funext i; simp only [vadd]; cases x i <;> cases y i <;> cases v i <;> rfl
      rw [e]; exact ih hx hy

private theorem inSpan_mem {m : Nat} :
    ∀ {L : List (Vec m)} {v : Vec m}, v ∈ L → inSpan L v := by
  intro L v hv
  induction L with
  | nil => cases hv
  | cons w ws ih =>
    cases hv with
    | head => right; rw [vadd_self]; exact inSpan_zero ws
    | tail _ hm => exact Or.inl (ih hm)

private theorem inSpan_mono {m : Nat} :
    ∀ {L1 L2 : List (Vec m)}, (∀ v ∈ L1, inSpan L2 v) → ∀ {x}, inSpan L1 x → inSpan L2 x := by
  intro L1 L2 hsub
  induction L1 with
  | nil => intro x hx; subst hx; exact inSpan_zero L2
  | cons v vs ih =>
    intro x hx
    rcases hx with hx | hx
    · exact ih (fun w hw => hsub w (.tail _ hw)) hx
    · have h1 := ih (fun w hw => hsub w (.tail _ hw)) hx
      have h2 := hsub v (.head _)
      have e : x = vadd (vadd x v) v := by
        rw [vadd_assoc, vadd_self, vadd_zero_right]
      rw [e]; exact inSpan_add L2 h1 h2

private theorem vdot_inSpan_zero {m : Nat} :
    ∀ {L : List (Vec m)} {y : Vec m}, (∀ v ∈ L, vdot v y = false) →
      ∀ {x}, inSpan L x → vdot x y = false := by
  intro L y hL
  induction L with
  | nil => intro x hx; subst hx; exact vdot_zero_left y
  | cons v vs ih =>
    intro x hx
    rcases hx with hx | hx
    · exact ih (fun w hw => hL w (.tail _ hw)) hx
    · have h1 := ih (fun w hw => hL w (.tail _ hw)) hx
      rw [vdot_add_left, hL v (.head _), Bool.xor_false] at h1
      exact h1

-- Steinitz exchange lemma over F_2.
private theorem exchange {m : Nat} :
    ∀ (B : List (Vec m)) (v : Vec m), inSpan B v → v ≠ vzero m →
      ∃ B' : List (Vec m), B'.length + 1 = B.length ∧ ∀ x, inSpan B x → inSpan (v :: B') x := by
  intro B
  induction B with
  | nil => intro v hv hne; exact False.elim (hne hv)
  | cons b bs ih =>
    intro v hv hne
    by_cases hbs : inSpan bs v
    · obtain ⟨bs', hlen, hsp⟩ := ih v hbs hne
      refine ⟨b :: bs', by simp [hlen], ?_⟩
      intro x hx
      apply inSpan_mono (L1 := b :: bs) _ hx
      intro w hw
      cases hw with
      | head => exact Or.inl (inSpan_mem (.head _))
      | tail _ hm =>
        rcases hsp w (inSpan_mem hm) with hw1 | hw2
        · exact Or.inl (Or.inl hw1)
        · exact Or.inr (Or.inl hw2)
    · rcases hv with h1 | h2
      · exact False.elim (hbs h1)
      · refine ⟨bs, rfl, ?_⟩
        intro x hx
        apply inSpan_mono (L1 := b :: bs) _ hx
        intro w hw
        cases hw with
        | head =>
          right
          have e : vadd b v = vadd v b := vadd_comm b v
          rw [e]; exact h2
        | tail _ hm => exact Or.inl (inSpan_mem hm)

private theorem steinitz {m : Nat} :
    ∀ (L B : List (Vec m)), LinIndep L → (∀ x ∈ L, inSpan B x) → L.length ≤ B.length := by
  have aux : ∀ (n : Nat) (L B : List (Vec m)), L.length = n → LinIndep L →
      (∀ x ∈ L, inSpan B x) → L.length ≤ B.length := by
    intro n
    induction n with
    | zero => intro L _ hlen _ _; rw [hlen]; exact Nat.zero_le _
    | succ n ih =>
      intro L B hlen hInd hsub
      cases L with
      | nil => simp at hlen
      | cons v vs =>
        obtain ⟨hvnot, hvs⟩ := hInd
        have hvne : v ≠ vzero m := fun h => hvnot (h ▸ inSpan_zero vs)
        obtain ⟨B', hBlen, hBsp⟩ := exchange B v (hsub v (.head _)) hvne
        have proj : ∀ (ls : List (Vec m)),
            (∀ x ∈ ls, inSpan (v :: B') x) →
            LinIndep ls → (∀ x, inSpan ls x → ¬ (x = v)) →
            ∃ ls' : List (Vec m), ls'.length = ls.length ∧ LinIndep ls' ∧
              (∀ x ∈ ls', inSpan B' x) ∧ (∀ x, inSpan ls' x → inSpan (v :: ls) x) := by
          intro ls
          induction ls with
          | nil => intro _ _ _; exact ⟨[], rfl, trivial, fun _ h => (by cases h), fun x hx => Or.inl hx⟩
          | cons u us ihls =>
            intro hus ⟨hunot, husInd⟩ hvnot_ls
            obtain ⟨us', hulen, hus'Ind, hus'B, hus'sp⟩ := ihls
              (fun x hx => hus x (.tail _ hx)) husInd
              (fun x hx => hvnot_ls x (Or.inl hx))
            have hu := hus u (.head _)
            rcases hu with huB | huvB
            · refine ⟨u :: us', by simp [hulen], ⟨?_, hus'Ind⟩, ?_, ?_⟩
              · intro hin
                have h1 := hus'sp u hin
                rcases h1 with h2 | h2
                · exact hunot h2
                · exact hvnot_ls (vadd u (vadd u v))
                    (Or.inr (by
                      have e : vadd (vadd u (vadd u v)) u = vadd u v := by
                        funext i; simp only [vadd]; cases u i <;> cases v i <;> rfl
                      rw [e]; exact h2))
                    (by rw [← vadd_assoc, vadd_self, vadd_zero_left])
              · intro x hx; cases hx with
                | head => exact huB
                | tail _ hm => exact hus'B x hm
              · intro x hx
                rcases hx with hx | hx
                · rcases hus'sp x hx with h1 | h1
                  · exact Or.inl (Or.inl h1)
                  · exact Or.inr (Or.inl h1)
                · rcases hus'sp (vadd x u) hx with h1 | h1
                  · exact Or.inl (Or.inr h1)
                  · right; right
                    have e : vadd (vadd x v) u = vadd (vadd x u) v := by
                      funext i; simp only [vadd]; cases x i <;> cases u i <;> cases v i <;> rfl
                    rw [e]; exact h1
            · refine ⟨vadd u v :: us', by simp [hulen], ⟨?_, hus'Ind⟩, ?_, ?_⟩
              · intro hin
                have h1 := hus'sp (vadd u v) hin
                rcases h1 with h2 | h2
                · exact hvnot_ls (vadd u (vadd u v))
                    (Or.inr (by
                      have e : vadd (vadd u (vadd u v)) u = vadd u v := by
                        funext i; simp only [vadd]; cases u i <;> cases v i <;> rfl
                      rw [e]; exact h2))
                    (by rw [← vadd_assoc, vadd_self, vadd_zero_left])
                · rw [vadd_assoc, vadd_self, vadd_zero_right] at h2
                  exact hunot h2
              · intro x hx; cases hx with
                | head => exact huvB
                | tail _ hm => exact hus'B x hm
              · intro x hx
                rcases hx with hx | hx
                · rcases hus'sp x hx with h1 | h1
                  · exact Or.inl (Or.inl h1)
                  · exact Or.inr (Or.inl h1)
                · rcases hus'sp (vadd x (vadd u v)) hx with h1 | h1
                  · right; right
                    have e : vadd (vadd x v) u = vadd x (vadd u v) := by
                      funext i; simp only [vadd]; cases x i <;> cases u i <;> cases v i <;> rfl
                    rw [e]; exact h1
                  · left; right
                    have e : vadd x u = vadd (vadd x (vadd u v)) v := by
                      funext i; simp only [vadd]; cases x i <;> cases u i <;> cases v i <;> rfl
                    rw [e]; exact h1
        obtain ⟨vs', hvslen, hvs'Ind, hvs'B, _⟩ := proj vs
          (fun x hx => hBsp x (hsub x (.tail _ hx))) hvs (fun x hx heq => hvnot (heq ▸ hx))
        have hrec := ih vs' B' (by simp at hlen; omega) hvs'Ind hvs'B
        simp only [List.length_cons]
        omega
  intro L B hInd hsub
  exact aux L.length L B rfl hInd hsub

-- Standard basis of `Vec m`.
private def stdBasisAux : (m n : Nat) → n ≤ m → List (Vec m)
  | _, 0, _ => []
  | m, n + 1, h => eVec m ⟨n, h⟩ :: stdBasisAux m n (by omega)

private def stdBasis (m : Nat) : List (Vec m) := stdBasisAux m m (Nat.le_refl m)

private theorem stdBasisAux_length (m : Nat) : ∀ n (h : n ≤ m), (stdBasisAux m n h).length = n := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih => intro h; simp [stdBasisAux, ih (by omega)]

private theorem stdBasisAux_zero_above (m : Nat) :
    ∀ n (h : n ≤ m) (x : Vec m), inSpan (stdBasisAux m n h) x →
      ∀ i : Fin m, n ≤ i.val → x i = false := by
  intro n; induction n with
  | zero => intro _ x hx i _; subst hx; rfl
  | succ n ih =>
    intro h x hx i hi
    rcases hx with hx | hx
    · exact ih (by omega) x hx i (by omega)
    · have h1 := ih (by omega) (vadd x (eVec m ⟨n, h⟩)) hx i (by omega)
      have hne : (i == ⟨n, h⟩) = false := beq_false_of_ne (fun heq => by
        have := congrArg Fin.val heq; simp at this; omega)
      simpa [vadd, eVec, hne] using h1

private theorem stdBasisAux_indep (m : Nat) :
    ∀ n (h : n ≤ m), LinIndep (stdBasisAux m n h) := by
  intro n; induction n with
  | zero => intro _; trivial
  | succ n ih =>
    intro h
    refine ⟨?_, ih (by omega)⟩
    intro hin
    have h1 := stdBasisAux_zero_above m n (by omega) (eVec m ⟨n, h⟩) hin ⟨n, h⟩ (Nat.le_refl n)
    simp [eVec] at h1

private theorem stdBasisAux_span (m : Nat) :
    ∀ n (h : n ≤ m) (x : Vec m), (∀ i : Fin m, n ≤ i.val → x i = false) →
      inSpan (stdBasisAux m n h) x := by
  intro n; induction n with
  | zero =>
    intro _ x hx
    exact funext (fun i => hx i (Nat.zero_le _))
  | succ n ih =>
    intro h x hx
    cases hb : x ⟨n, h⟩
    · left
      apply ih (by omega) x
      intro i hi
      by_cases heq : i.val = n
      · have hi' : i = ⟨n, h⟩ := Fin.ext heq; rw [hi', hb]
      · exact hx i (by omega)
    · right
      apply ih (by omega) (vadd x (eVec m ⟨n, h⟩))
      intro i hi
      by_cases heq : i.val = n
      · have hi' : i = ⟨n, h⟩ := Fin.ext heq; rw [hi']; simp [vadd, eVec, hb]
      · have hne : (i == ⟨n, h⟩) = false := beq_false_of_ne (fun h' => heq (congrArg Fin.val h'))
        simp [vadd, eVec, hne, hx i (by omega)]

private theorem stdBasis_spec (m : Nat) :
    (stdBasis m).length = m ∧ LinIndep (stdBasis m) ∧ ∀ x : Vec m, inSpan (stdBasis m) x :=
  ⟨stdBasisAux_length m m (Nat.le_refl m),
   stdBasisAux_indep m m (Nat.le_refl m),
   fun x => stdBasisAux_span m m (Nat.le_refl m) x (fun i hi => by omega)⟩

-- Gaussian kernel basis step over F_2.
private def kerStep {m : Nat} (eq : Vec m) (B : List (Vec m)) : List (Vec m) :=
  let b0 := B.filter (fun b => !(vdot eq b))
  let b1 := B.filter (fun b => vdot eq b)
  match b1 with
  | [] => B
  | p :: rest => b0 ++ rest.map (vadd p)

private theorem inSpan_append {m : Nat} :
    ∀ (L1 L2 : List (Vec m)) (x : Vec m),
      inSpan (L1 ++ L2) x ↔ ∃ y, inSpan L1 y ∧ inSpan L2 (vadd x y) := by
  intro L1
  induction L1 with
  | nil =>
    intro L2 x
    constructor
    · intro hx; exact ⟨vzero m, rfl, by rw [vadd_zero_right]; exact hx⟩
    · rintro ⟨y, hy, h2⟩; subst hy; rw [vadd_zero_right] at h2; exact h2
  | cons v vs ih =>
    intro L2 x
    simp only [List.cons_append, inSpan, ih]
    constructor
    · rintro (⟨y, hy, h2⟩ | ⟨y, hy, h2⟩)
      · exact ⟨y, Or.inl hy, h2⟩
      · refine ⟨vadd y v, Or.inr (by rw [vadd_assoc, vadd_self, vadd_zero_right]; exact hy), ?_⟩
        have e : vadd x (vadd y v) = vadd (vadd x v) y := by
          funext i; simp only [vadd]; cases x i <;> cases y i <;> cases v i <;> rfl
        rw [e]; exact h2
    · rintro ⟨y, hy | hy, h2⟩
      · exact Or.inl ⟨y, hy, h2⟩
      · right
        refine ⟨vadd y v, hy, ?_⟩
        have e : vadd (vadd x v) (vadd y v) = vadd x y := by
          funext i; simp only [vadd]; cases x i <;> cases y i <;> cases v i <;> rfl
        rw [e]; exact h2

private theorem inSpan_perm_split {m : Nat} (eq : Vec m) :
    ∀ (B : List (Vec m)) (x : Vec m),
      inSpan B x ↔ inSpan (B.filter (fun b => !(vdot eq b)) ++ B.filter (fun b => vdot eq b)) x := by
  intro B
  have h1 : ∀ (L : List (Vec m)) (v : Vec m), v ∈ L →
      v ∈ L.filter (fun b => !(vdot eq b)) ++ L.filter (fun b => vdot eq b) := by
    intro L v hv
    simp only [List.mem_append, List.mem_filter]
    cases hd : vdot eq v
    · left; exact ⟨hv, by simp⟩
    · right; exact ⟨hv, rfl⟩
  have h2 : ∀ (L : List (Vec m)) (v : Vec m),
      v ∈ L.filter (fun b => !(vdot eq b)) ++ L.filter (fun b => vdot eq b) → v ∈ L := by
    intro L v hv
    simp only [List.mem_append, List.mem_filter] at hv
    rcases hv with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  intro x
  exact ⟨inSpan_mono (fun v hv => inSpan_mem (h1 B v hv)),
         inSpan_mono (fun v hv => inSpan_mem (h2 B v hv))⟩

private theorem filter_split_length {α : Type} (p : α → Bool) :
    ∀ (L : List α), (L.filter (fun a => !(p a))).length + (L.filter p).length = L.length := by
  intro L
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x <;> simp [List.filter, hx] <;> omega

private theorem kerStep_span {m : Nat} (eq : Vec m) (B : List (Vec m)) (x : Vec m) :
    inSpan (kerStep eq B) x ↔ inSpan B x ∧ vdot eq x = false := by
  unfold kerStep
  cases hb1 : B.filter (fun b => vdot eq b) with
  | nil =>
    have hall : ∀ b ∈ B, vdot eq b = false := by
      intro b hb
      cases hd : vdot eq b
      · rfl
      · have hmem : b ∈ B.filter (fun b => vdot eq b) := List.mem_filter.mpr ⟨hb, hd⟩
        rw [hb1] at hmem; cases hmem
    constructor
    · intro hx; exact ⟨hx, by rw [vdot_comm]; exact vdot_inSpan_zero (fun v hv => by rw [vdot_comm]; exact hall v hv) hx⟩
    · intro h; exact h.1
  | cons p rest =>
    have hp_mem : p ∈ B := (List.mem_filter.mp (hb1 ▸ List.Mem.head _)).1
    have hp_dot : vdot eq p = true := (List.mem_filter.mp (hb1 ▸ List.Mem.head _)).2
    have hrest_mem : ∀ r ∈ rest, r ∈ B ∧ vdot eq r = true := fun r hr =>
      List.mem_filter.mp (hb1 ▸ List.Mem.tail _ hr)
    have h0_dot : ∀ b ∈ B.filter (fun b => !(vdot eq b)), vdot eq b = false := by
      intro b hb; have := (List.mem_filter.mp hb).2; simpa using this
    constructor
    · intro hx
      have hB : inSpan B x := by
        apply inSpan_mono _ hx
        intro w hw
        simp only [List.mem_append, List.mem_filter, List.mem_map] at hw
        rcases hw with ⟨hwB, _⟩ | ⟨r, hr, rfl⟩
        · exact inSpan_mem hwB
        · exact inSpan_add B (inSpan_mem hp_mem) (inSpan_mem (hrest_mem r hr).1)
      have hdot : vdot eq x = false := by
        rw [vdot_comm]
        apply vdot_inSpan_zero _ hx
        intro w hw
        rw [vdot_comm]
        simp only [List.mem_append, List.mem_filter, List.mem_map] at hw
        rcases hw with ⟨_, hnd⟩ | ⟨r, hr, rfl⟩
        · simpa using hnd
        · rw [vdot_add_right, hp_dot, (hrest_mem r hr).2]; rfl
      exact ⟨hB, hdot⟩
    · rintro ⟨hx, hdot⟩
      rw [inSpan_perm_split eq B, hb1, inSpan_append] at hx
      obtain ⟨y, hy0, hy1⟩ := hx
      have hy0_dot : vdot eq y = false := by
        rw [vdot_comm]
        exact vdot_inSpan_zero (fun w hw => by rw [vdot_comm]; exact h0_dot w hw) hy0
      have hxy_dot : vdot eq (vadd x y) = false := by
        rw [vdot_add_right, hdot, hy0_dot]; rfl
      -- Now `vadd x y ∈ inSpan (p :: rest)` and `vdot eq (vadd x y) = false`, so `vadd x y ∈ inSpan (rest.map (vadd p))`!
      have hmap : ∀ (ls : List (Vec m)) (z : Vec m),
          (∀ r ∈ ls, vdot eq r = true) →
          inSpan (p :: ls) z → vdot eq z = false →
          inSpan (ls.map (vadd p)) z := by
        intro ls
        induction ls with
        | nil =>
          intro z _ hz hzd
          rcases hz with rfl | h2
          · exact inSpan_zero []
          · have : z = p := by rw [← vadd_zero_right z, ← vadd_self p, ← vadd_assoc, h2, vadd_zero_left]
            rw [this, hp_dot] at hzd; cases hzd
        | cons r rs ihrs =>
          intro z hrs hz hzd
          have hr_dot := hrs r (.head _)
          have hshift : inSpan (p :: rs) z ∨ inSpan (p :: rs) (vadd z r) := by
            rcases hz with (h1 | h1) | (h1 | h1)
            · exact Or.inl (Or.inl h1)
            · exact Or.inr (Or.inl h1)
            · exact Or.inl (Or.inr h1)
            · right; right
              have e : vadd (vadd z r) p = vadd (vadd z p) r := by
                funext i; simp only [vadd]; cases z i <;> cases r i <;> cases p i <;> rfl
              rw [e]; exact h1
          rcases hshift with h1 | h1
          · exact Or.inl (ihrs z (fun w hw => hrs w (.tail _ hw)) h1 hzd)
          · right
            have hzd' : vdot eq (vadd z (vadd p r)) = false := by
              rw [vdot_add_right, vdot_add_right, hzd, hp_dot, hr_dot]; rfl
            have h1' : inSpan (p :: rs) (vadd z (vadd p r)) := by
              rcases h1 with h2 | h2
              · right
                have e : vadd (vadd z (vadd p r)) p = vadd z r := by
                  funext i; simp only [vadd]; cases z i <;> cases r i <;> cases p i <;> rfl
                rw [e]; exact h2
              · left
                have e : vadd z (vadd p r) = vadd (vadd z r) p := by
                  funext i; simp only [vadd]; cases z i <;> cases r i <;> cases p i <;> rfl
                rw [e]; exact h2
            exact ihrs (vadd z (vadd p r)) (fun w hw => hrs w (.tail _ hw)) h1' hzd'
      rw [inSpan_append]
      exact ⟨y, hy0, hmap rest (vadd x y) (fun r hr => (hrest_mem r hr).2) hy1 hxy_dot⟩

private theorem kerStep_indep_len {m : Nat} (eq : Vec m) (B : List (Vec m)) (hB : LinIndep B) :
    LinIndep (kerStep eq B) ∧
    ((∀ b ∈ B, vdot eq b = false) → (kerStep eq B).length = B.length) ∧
    ((∃ b ∈ B, vdot eq b = true) → (kerStep eq B).length + 1 = B.length) := by
  have hsplit := filter_split_length (fun b => vdot eq b) B
  unfold kerStep
  cases hb1 : B.filter (fun b => vdot eq b) with
  | nil =>
    refine ⟨hB, fun _ => rfl, ?_⟩
    rintro ⟨b, hb, hbd⟩
    have hmem : b ∈ B.filter (fun b => vdot eq b) := List.mem_filter.mpr ⟨hb, hbd⟩
    rw [hb1] at hmem; cases hmem
  | cons p rest =>
    have hp_mem : p ∈ B := (List.mem_filter.mp (hb1 ▸ List.Mem.head _)).1
    have hp_dot : vdot eq p = true := (List.mem_filter.mp (hb1 ▸ List.Mem.head _)).2
    have hlen : (B.filter (fun b => !(vdot eq b)) ++ rest.map (vadd p)).length + 1 = B.length := by
      simp only [List.length_append, List.length_map]
      rw [hb1] at hsplit; simp at hsplit; omega
    -- Prove `LinIndep (b0 ++ rest.map (vadd p))` via Steinitz on `p :: (b0 ++ rest.map (vadd p))`!
    -- Even simpler: every element of `B` is in `inSpan (p :: kerStep)` so `B.length ≤ 1 + (kerStep).length`,
    -- wait — if `kerStep` were linearly dependent, removing one dependent element would span `B` in `< B.length` vectors,
    -- contradicting `steinitz B`!!
    have hkerIndep : LinIndep (B.filter (fun b => !(vdot eq b)) ++ rest.map (vadd p)) := by
      -- General 10-line lemma: if `∀ x ∈ B, inSpan L x`, `LinIndep B`, and `L.length = B.length`, then `LinIndep L`!
      have span_full_indep : ∀ (L : List (Vec m)), (∀ x ∈ B, inSpan L x) → L.length ≤ B.length → LinIndep L := by
        intro L
        -- Proof: if `¬ LinIndep L`, drop a redundant vector to get `L'` with `L'.length < L.length ≤ B.length` and `span L' = span L`, contradicting `steinitz B L'`!
        have drop_dep : ∀ (xs : List (Vec m)), ¬ LinIndep xs →
            ∃ xs' : List (Vec m), xs'.length < xs.length ∧ ∀ y, inSpan xs y → inSpan xs' y := by
          intro xs
          induction xs with
          | nil => intro h; exact False.elim (h trivial)
          | cons u us ih =>
            intro h
            by_cases hu : inSpan us u
            · refine ⟨us, by simp, ?_⟩
              intro y hy
              rcases hy with hy | hy
              · exact hy
              · have e : y = vadd (vadd y u) u := by rw [vadd_assoc, vadd_self, vadd_zero_right]
                rw [e]; exact inSpan_add us hy hu
            · have hnotus : ¬ LinIndep us := fun hus => h ⟨hu, hus⟩
              obtain ⟨us', hlen', hsp'⟩ := ih hnotus
              refine ⟨u :: us', by simp; omega, ?_⟩
              intro y hy
              rcases hy with hy | hy
              · exact Or.inl (hsp' y hy)
              · exact Or.inr (hsp' (vadd y u) hy)
        intro hsp hle
        apply Classical.byContradiction
        intro hnot
        obtain ⟨L', hlt, hsp'⟩ := drop_dep L hnot
        have hst := steinitz B L' hB (fun x hx => hsp' x (hsp x hx))
        omega
      have hfull := span_full_indep (p :: (B.filter (fun b => !(vdot eq b)) ++ rest.map (vadd p))) ?_ (by
        simp only [List.length_cons, List.length_append, List.length_map] at hlen ⊢; omega)
      · exact hfull.2
      · intro x hx
        have hmem := (inSpan_perm_split eq B x).mp (inSpan_mem hx)
        rw [hb1] at hmem
        apply inSpan_mono _ hmem
        intro w hw
        simp only [List.mem_append, List.mem_cons] at hw
        rcases hw with hw0 | rfl | hwr
        · exact Or.inl (inSpan_mem (List.mem_append.mpr (Or.inl hw0)))
        · exact inSpan_mem (.head _)
        · right
          have e : vadd w p = vadd p w := vadd_comm w p
          rw [e]
          exact inSpan_mem (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨w, hwr, rfl⟩)))
    refine ⟨hkerIndep, ?_, fun _ => hlen⟩
    intro hall
    have := hall p hp_mem
    rw [hp_dot] at this; cases this

def kerBasis (m : Nat) (eqs : List (Vec m)) : List (Vec m) :=
  eqs.foldr kerStep (stdBasis m)

private theorem kerBasis_basic (m : Nat) :
    ∀ (eqs : List (Vec m)),
      LinIndep (kerBasis m eqs) ∧
      (∀ x : Vec m, inSpan (kerBasis m eqs) x ↔ ∀ eq ∈ eqs, vdot eq x = false) ∧
      m ≤ (kerBasis m eqs).length + eqs.length := by
  intro eqs
  induction eqs with
  | nil =>
    have hs := stdBasis_spec m
    refine ⟨hs.2.1, fun x => ⟨fun _ _ h => (by cases h), fun _ => hs.2.2 x⟩, by simp [kerBasis, hs.1]⟩
  | cons eq eqs ih =>
    obtain ⟨hind, hsp, hlen⟩ := ih
    have hstep := kerStep_indep_len eq (kerBasis m eqs) hind
    refine ⟨hstep.1, ?_, ?_⟩
    · intro x
      change inSpan (kerStep eq (kerBasis m eqs)) x ↔ _
      rw [kerStep_span, hsp]
      constructor
      · rintro ⟨h1, h2⟩ e he
        cases he with
        | head => exact h2
        | tail _ hm => exact h1 e hm
      · intro hall
        exact ⟨fun e he => hall e (.tail _ he), hall eq (.head _)⟩
    · change m ≤ (kerStep eq (kerBasis m eqs)).length + (eqs.length + 1)
      by_cases hex : ∃ b ∈ kerBasis m eqs, vdot eq b = true
      · have hdrop := hstep.2.2 hex; omega
      · have hall : ∀ b ∈ kerBasis m eqs, vdot eq b = false := fun b hb => by
          cases hd : vdot eq b
          · rfl
          · exact False.elim (hex ⟨b, hb, hd⟩)
        have hkeep := hstep.2.1 hall; omega

/-- Exact rank-nullity AND double orthogonal complement `(W^⊥)^⊥ = W` over F_2. -/
private theorem kerBasis_exact (m : Nat) :
    ∀ (eqs : List (Vec m)), LinIndep eqs →
      (kerBasis m eqs).length + eqs.length = m ∧
      (∀ x : Vec m, inSpan eqs x ↔ ∀ b ∈ kerBasis m eqs, vdot x b = false) := by
  intro eqs
  induction eqs with
  | nil =>
    intro _
    have hs := stdBasis_spec m
    refine ⟨by simp [kerBasis, hs.1], fun x => ?_⟩
    constructor
    · intro hx b _; subst hx; exact vdot_zero_left b
    · intro hall
      funext i
      have hdot := vdot_inSpan_zero (L := stdBasis m) (y := x)
        (fun b hb => by rw [vdot_comm]; exact hall b hb) (hs.2.2 (eVec m i))
      rw [vdot_eVec] at hdot
      exact hdot
  | cons eq eqs ih =>
    rintro ⟨hnot, hind⟩
    obtain ⟨hlen, hperp⟩ := ih hind
    have hbas := kerBasis_basic m eqs
    have hex : ∃ p ∈ kerBasis m eqs, vdot eq p = true := by
      apply Classical.byContradiction
      intro hno
      apply hnot
      rw [hperp]
      intro b hb
      cases hd : vdot eq b
      · rfl
      · exact False.elim (hno ⟨b, hb, hd⟩)
    obtain ⟨p, hp_mem, hp_dot⟩ := hex
    have hstep := kerStep_indep_len eq (kerBasis m eqs) hbas.1
    have hdrop := hstep.2.2 ⟨p, hp_mem, hp_dot⟩
    refine ⟨by change (kerStep eq (kerBasis m eqs)).length + (eqs.length + 1) = m; omega, fun x => ?_⟩
    constructor
    · intro hx b hb
      have hb_in : inSpan (kerBasis m (eq :: eqs)) b := inSpan_mem hb
      have hb_orth := (kerBasis_basic m (eq :: eqs)).2.1 b |>.mp hb_in
      exact vdot_inSpan_zero (fun v hv => hb_orth v hv) hx
    · intro hall
      let x' : Vec m := if vdot x p then vadd x eq else x
      have hx' : ∀ b ∈ kerBasis m eqs, vdot x' b = false := by
        intro b hb
        cases hdb : vdot eq b
        · have hb_in : inSpan (kerBasis m (eq :: eqs)) b :=
            (kerBasis_basic m (eq :: eqs)).2.1 b |>.mpr (fun e he => by
              cases he with
              | head => exact hdb
              | tail _ hm => exact (hbas.2.1 b).mp (inSpan_mem hb) e hm)
          have hxb : vdot x b = false := by
            rw [vdot_comm]
            exact vdot_inSpan_zero (fun w hw => by rw [vdot_comm]; exact hall w hw) hb_in
          cases hxp : vdot x p <;> simp [x', hxp, vdot_add_left, hxb, hdb]
        · have hpb_in : inSpan (kerBasis m (eq :: eqs)) (vadd p b) :=
            (kerBasis_basic m (eq :: eqs)).2.1 (vadd p b) |>.mpr (fun e he => by
              cases he with
              | head => rw [vdot_add_right, hp_dot, hdb]; rfl
              | tail _ hm =>
                have h1 := (hbas.2.1 p).mp (inSpan_mem hp_mem) e hm
                have h2 := (hbas.2.1 b).mp (inSpan_mem hb) e hm
                rw [vdot_add_right, h1, h2]; rfl)
          have hxpb : vdot x (vadd p b) = false := by
            rw [vdot_comm]
            exact vdot_inSpan_zero (fun w hw => by rw [vdot_comm]; exact hall w hw) hpb_in
          rw [vdot_add_right] at hxpb
          cases hxp : vdot x p <;> cases hxb : vdot x b <;> simp_all [x', vdot_add_left]
      have hin : inSpan eqs x' := (hperp x').mpr hx'
      cases hxp : vdot x p
      · left; simpa [x', hxp] using hin
      · right; simpa [x', hxp] using hin

-- Basis extension and dual basis construction over `Vec m`.
private theorem extend_basis {m : Nat} (L : List (Vec m)) (hL : LinIndep L) :
    ∃ ext : List (Vec m), (ext ++ L).length = m ∧ LinIndep (ext ++ L) ∧
      ∀ x : Vec m, inSpan (ext ++ L) x := by
  have step : ∀ (cands cur : List (Vec m)), LinIndep cur →
      ∃ ext : List (Vec m), LinIndep (ext ++ cur) ∧
        ∀ x ∈ cands, inSpan (ext ++ cur) x := by
    intro cands
    induction cands with
    | nil => intro cur hcur; exact ⟨[], hcur, fun _ h => by cases h⟩
    | cons v vs ih =>
      intro cur hcur
      obtain ⟨ext, hind, hsp⟩ := ih cur hcur
      by_cases hv : inSpan (ext ++ cur) v
      · refine ⟨ext, hind, fun x hx => ?_⟩
        cases hx with
        | head => exact hv
        | tail _ hm => exact hsp x hm
      · refine ⟨v :: ext, ⟨hv, hind⟩, fun x hx => ?_⟩
        cases hx with
        | head => exact inSpan_mem (.head _)
        | tail _ hm => exact Or.inl (hsp x hm)
  obtain ⟨ext, hind, hsp⟩ := step (stdBasis m) L hL
  have hspan_all : ∀ x : Vec m, inSpan (ext ++ L) x := fun x =>
    inSpan_mono hsp ((stdBasis_spec m).2.2 x)
  have hle1 : (ext ++ L).length ≤ m := by
    have := steinitz (ext ++ L) (stdBasis m) hind (fun x _ => (stdBasis_spec m).2.2 x)
    rw [(stdBasis_spec m).1] at this; exact this
  have hle2 : m ≤ (ext ++ L).length := by
    have := steinitz (stdBasis m) (ext ++ L) (stdBasis_spec m).2.1 (fun x _ => hspan_all x)
    rw [(stdBasis_spec m).1] at this; exact this
  exact ⟨ext, by omega, hind, hspan_all⟩

private def removeIdx {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | n + 1, x :: xs => x :: removeIdx n xs

private theorem removeIdx_length {α : Type} :
    ∀ (n : Nat) (L : List α), n < L.length → (removeIdx n L).length + 1 = L.length := by
  intro n
  induction n with
  | zero => intro L h; cases L with | nil => simp at h | cons _ _ => simp [removeIdx]
  | succ n ih => intro L h; cases L with | nil => simp at h | cons _ xs => simp [removeIdx]; have := ih xs (by simp at h; omega); omega

private theorem removeIdx_mem {α : Type} :
    ∀ (n : Nat) (L : List α) (x : α), x ∈ removeIdx n L → x ∈ L := by
  intro n
  induction n with
  | zero => intro L x hx; cases L with | nil => cases hx | cons _ _ => exact .tail _ hx
  | succ n ih =>
    intro L x hx
    cases L with
    | nil => cases hx
    | cons y ys =>
      cases hx with
      | head => exact .head _
      | tail _ hm => exact .tail _ (ih ys x hm)

private theorem removeIdx_get {α : Type} :
    ∀ (n j : Nat) (L : List α) (hj : j < L.length), j ≠ n → L[j] ∈ removeIdx n L := by
  intro n
  induction n with
  | zero =>
    intro j L hj hne
    cases L with
    | nil => simp at hj
    | cons _ xs =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ j => exact List.getElem_mem _
  | succ n ih =>
    intro j L hj hne
    cases L with
    | nil => simp at hj
    | cons _ xs =>
      cases j with
      | zero => exact .head _
      | succ j => exact .tail _ (ih j xs (by simp at hj; omega) (by omega))

private theorem removeIdx_indep {m : Nat} :
    ∀ (n : Nat) (L : List (Vec m)), LinIndep L → LinIndep (removeIdx n L) := by
  intro n
  induction n with
  | zero => intro L hL; cases L with | nil => trivial | cons _ _ => exact hL.2
  | succ n ih =>
    intro L hL
    cases L with
    | nil => trivial
    | cons v vs =>
      refine ⟨?_, ih vs hL.2⟩
      intro hin
      exact hL.1 (inSpan_mono (fun w hw => inSpan_mem (removeIdx_mem n vs w hw)) hin)

private theorem dual_basis_of_list {m : Nat} (Blist : List (Vec m))
    (hlen : Blist.length = m) (hind : LinIndep Blist) :
    ∃ (B Bdual : Fin m → Vec m),
      (∀ i : Fin m, B i = Blist[i.val]'(by omega)) ∧
      (∀ i j : Fin m, vdot (B i) (Bdual j) = (i == j)) := by
  let B : Fin m → Vec m := fun i => Blist[i.val]'(by omega)
  have hex : ∀ j : Fin m, ∃ dj : Vec m, ∀ i : Fin m, vdot (B i) dj = (i == j) := by
    intro j
    let sub := removeIdx j.val Blist
    have hsub_len : sub.length + 1 = m := by
      have h1 := removeIdx_length j.val Blist (by omega)
      change (removeIdx j.val Blist).length + 1 = m
      omega
    have hsub_ind : LinIndep sub := removeIdx_indep j.val Blist hind
    have hker := kerBasis_exact m sub hsub_ind
    have hkb := kerBasis_basic m sub
    have hklen : (kerBasis m sub).length = 1 := by omega
    cases hkl : kerBasis m sub with
    | nil => simp [hkl] at hklen
    | cons dj rest =>
      refine ⟨dj, fun i => ?_⟩
      by_cases hij : i = j
      · subst hij
        simp only [beq_self_eq_true]
        cases hd : vdot (B i) dj
        · -- If `vdot (B i) dj = false`, then `dj ∈ kerBasis m Blist`, which has length 0!
          have hd_all : ∀ v ∈ Blist, vdot v dj = false := by
            intro v hv
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
            by_cases hki : k = i.val
            · subst hki; exact hd
            · have hmem : Blist[k] ∈ sub := removeIdx_get i.val k Blist hk hki
              exact (hkb.2.1 dj).mp (inSpan_mem (hkl ▸ .head _)) _ hmem
          have hdj_in : inSpan (kerBasis m Blist) dj :=
            (kerBasis_basic m Blist).2.1 dj |>.mpr hd_all
          have hkb0 : (kerBasis m Blist).length = 0 := by
            have := (kerBasis_exact m Blist hind).1; omega
          have hkb_nil : kerBasis m Blist = [] := List.eq_nil_of_length_eq_zero hkb0
          rw [hkb_nil] at hdj_in
          have hdj_ne : dj ≠ vzero m := by
            have h1 : LinIndep (dj :: rest) := hkl ▸ hkb.1
            intro hz; exact h1.1 (hz ▸ inSpan_zero rest)
          exact False.elim (hdj_ne hdj_in)
        · rfl
      · have hne : (i == j) = false := beq_false_of_ne hij
        rw [hne]
        have hmem : B i ∈ sub := removeIdx_get j.val i.val Blist (by omega) (fun h => hij (Fin.ext h))
        exact (hkb.2.1 dj).mp (inSpan_mem (hkl ▸ .head _)) _ hmem
  exact ⟨B, fun j => Classical.choose (hex j), fun _ => rfl, fun i j => Classical.choose_spec (hex j) i⟩

def applyMat {m : Nat} (M : Fin m → Vec m) (x : Vec m) : Vec m :=
  fun i => vdot (M i) x

def transpMat {m : Nat} (M : Fin m → Vec m) : Fin m → Vec m :=
  fun k i => M i k

private theorem vdot_applyMat {m : Nat} (M : Fin m → Vec m) (u v : Vec m) :
    vdot u (applyMat M v) = vdot (applyMat (transpMat M) u) v := by
  have aux : ∀ (a b : Nat) (A : Fin a → Vec b) (x : Vec a) (y : Vec b),
      vdot x (fun i => vdot (A i) y) = vdot (fun k => vdot (fun i => A i k) x) y := by
    intro a
    induction a with
    | zero =>
      intro b _ _ y
      simp only [vdot]
      exact (vdot_zero_left y).symm
    | succ a ih =>
      intro b A x y
      simp only [vdot]
      rw [ih b (fun i => A i.castSucc) (fun i => x i.castSucc) y]
      have hsplit : (fun k : Fin b =>
          xor (vdot (fun i : Fin a => A i.castSucc k) (fun i => x i.castSucc))
              (A (Fin.last a) k && x (Fin.last a))) =
          vadd (fun k => vdot (fun i : Fin a => A i.castSucc k) (fun i => x i.castSucc))
               (fun k => if x (Fin.last a) then A (Fin.last a) k else false) :=
        funext (fun k => by cases x (Fin.last a) <;> simp [vadd])
      rw [hsplit, vdot_add_left]
      cases hx : x (Fin.last a)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_false]
        have h0 : (fun _ : Fin b => false) = vzero b := rfl
        rw [h0, vdot_zero_left, Bool.xor_false]
      · simp
  exact aux m m M u v

private theorem dual_right_inv {m : Nat} (B Bdual : Fin m → Vec m)
    (hdual : ∀ i j : Fin m, vdot (B i) (Bdual j) = (i == j)) (x : Vec m) :
    applyMat B (applyMat (transpMat Bdual) x) = x := by
  funext i
  simp only [applyMat]
  rw [vdot_applyMat]
  have heq : applyMat (transpMat (transpMat Bdual)) (B i) = eVec m i := by
    funext j
    change vdot (Bdual j) (B i) = (j == i)
    rw [vdot_comm, hdual i j]
    by_cases h : i = j
    · subst h; simp
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  rw [heq, vdot_eVec]

private theorem dual_left_inv {m : Nat} (B Bdual : Fin m → Vec m)
    (hdual : ∀ i j : Fin m, vdot (B i) (Bdual j) = (i == j)) (x : Vec m) :
    applyMat (transpMat Bdual) (applyMat B x) = x := by
  -- Both `B` and `Bdual` have `vdot (B i) (Bdual j) = δ_ij`, so `applyMat B` is injective!
  have hinj : ∀ y : Vec m, applyMat B y = vzero m → y = vzero m := by
    intro y hy
    -- First show `B` spans `Vec m` via `Blist` or directly: for every `k`, `eVec m k` is in `span(B)`?
    -- Actually `applyMat B` is surjective (`dual_right_inv`), and on `Vec m`, show `B` is `LinIndep` of length `m`!
    let Blist : List (Vec m) := (List.finRange m).map B
    have hlen : Blist.length = m := by simp [Blist]
    have hind : LinIndep Blist := by
      -- Prove any sublist `L` of distinct `B i` is `LinIndep` using `Bdual`!
      have aux : ∀ (ks : List (Fin m)), ks.Nodup → LinIndep (ks.map B) := by
        intro ks
        induction ks with
        | nil => intro _; trivial
        | cons k ks ih =>
          intro hnd
          obtain ⟨hknot, hksnd⟩ := List.nodup_cons.mp hnd
          refine ⟨?_, ih hksnd⟩
          intro hin
          have h0 : vdot (B k) (Bdual k) = false :=
            vdot_inSpan_zero (fun v hv => by
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
              have hne : j ≠ k := fun h => hknot (h ▸ hj)
              rw [hdual j k, beq_false_of_ne hne]) hin
          rw [hdual k k, beq_self_eq_true] at h0
          cases h0
      exact aux (List.finRange m) (List.nodup_finRange m)
    have hker0 : (kerBasis m Blist).length = 0 := by
      have := (kerBasis_exact m Blist hind).1; omega
    have hnil : kerBasis m Blist = [] := List.eq_nil_of_length_eq_zero hker0
    have hy_in : inSpan (kerBasis m Blist) y :=
      (kerBasis_basic m Blist).2.1 y |>.mpr (fun v hv => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
        exact congrFun hy i)
    rw [hnil] at hy_in
    exact hy_in
  have hdiff : applyMat B (vadd (applyMat (transpMat Bdual) (applyMat B x)) x) = vzero m := by
    funext i
    simp only [applyMat, vdot_add_right, vzero]
    have hr := congrFun (dual_right_inv B Bdual hdual (applyMat B x)) i
    simp only [applyMat] at hr
    rw [hr, Bool.xor_self]
  have h0 := hinj _ hdiff
  funext i
  have hi := congrFun h0 i
  simp only [vadd, vzero] at hi
  cases a : applyMat (transpMat Bdual) (applyMat B x) i <;> cases b : x i <;> simp_all

/-! ### 2. Vector splitting, `Vec ↔ Bits`, column basis change, and `Step M` -/

def vappend {a b : Nat} (u : Vec a) (v : Vec b) : Vec (a + b) :=
  fun i => if h : i.val < a then u ⟨i.val, h⟩ else v ⟨i.val - a, by omega⟩

def vfst {a b : Nat} (w : Vec (a + b)) : Vec a := fun i => w ⟨i.val, by omega⟩
def vsnd {a b : Nat} (w : Vec (a + b)) : Vec b := fun i => w ⟨a + i.val, by omega⟩

theorem vfst_vappend {a b : Nat} (u : Vec a) (v : Vec b) :
    vfst (vappend u v) = u := by
  funext i
  simp [vfst, vappend, i.isLt]

theorem vsnd_vappend {a b : Nat} (u : Vec a) (v : Vec b) :
    vsnd (vappend u v) = v := by
  funext i
  simp only [vsnd, vappend]
  have hnot : ¬ (a + i.val < a) := by omega
  simp only [hnot, ↓reduceDIte]
  congr 1; apply Fin.ext; simp

private theorem vappend_vfst_vsnd {a b : Nat} (w : Vec (a + b)) :
    vappend (vfst w) (vsnd w) = w := by
  funext i
  simp only [vappend, vfst, vsnd]
  split
  · rfl
  · congr 1; apply Fin.ext; dsimp only; omega

private theorem vappend_zero (a b : Nat) :
    vappend (vzero a) (vzero b) = vzero (a + b) := by
  funext i; simp [vappend, vzero]

private theorem vappend_add {a b : Nat} (u1 u2 : Vec a) (v1 v2 : Vec b) :
    vappend (vadd u1 u2) (vadd v1 v2) = vadd (vappend u1 v1) (vappend u2 v2) := by
  funext i
  simp only [vappend, vadd]
  split <;> rfl

private theorem vfst_zero (a b : Nat) : vfst (vzero (a + b)) = vzero a := rfl
private theorem vsnd_zero (a b : Nat) : vsnd (vzero (a + b)) = vzero b := rfl
private theorem vfst_add {a b : Nat} (u v : Vec (a + b)) :
    vfst (vadd u v) = vadd (vfst u) (vfst v) := rfl
private theorem vsnd_add {a b : Nat} (u v : Vec (a + b)) :
    vsnd (vadd u v) = vadd (vsnd u) (vsnd v) := rfl

private theorem vdot_vappend {a b : Nat} (u1 u2 : Vec a) (v1 v2 : Vec b) :
    vdot (vappend u1 v1) (vappend u2 v2) = xor (vdot u1 u2) (vdot v1 v2) := by
  induction b with
  | zero =>
    have h1 : vappend u1 v1 = u1 := by
      funext i; simp [vappend]
    have h2 : vappend u2 v2 = u2 := by
      funext i; simp [vappend]
    rw [h1, h2]
    simp [vdot]
  | succ b ih =>
    change xor (vdot (fun i : Fin (a + b) => vappend u1 v1 i.castSucc)
                     (fun i : Fin (a + b) => vappend u2 v2 i.castSucc))
               (vappend u1 v1 (Fin.last (a + b)) && vappend u2 v2 (Fin.last (a + b))) =
           xor (vdot u1 u2)
               (xor (vdot (fun i : Fin b => v1 i.castSucc) (fun i : Fin b => v2 i.castSucc))
                    (v1 (Fin.last b) && v2 (Fin.last b)))
    have h1 : (fun i : Fin (a + b) => vappend u1 v1 i.castSucc) =
              vappend u1 (fun i : Fin b => v1 i.castSucc) := by
      funext i; simp only [vappend, Fin.val_castSucc]; split <;> rfl
    have h2 : (fun i : Fin (a + b) => vappend u2 v2 i.castSucc) =
              vappend u2 (fun i : Fin b => v2 i.castSucc) := by
      funext i; simp only [vappend, Fin.val_castSucc]; split <;> rfl
    have hl1 : vappend u1 v1 (Fin.last (a + b)) = v1 (Fin.last b) := by
      simp only [vappend, Fin.val_last]
      have hn : ¬ (a + b < a) := by omega
      simp only [hn, ↓reduceDIte]
      congr 1; apply Fin.ext; simp
    have hl2 : vappend u2 v2 (Fin.last (a + b)) = v2 (Fin.last b) := by
      simp only [vappend, Fin.val_last]
      have hn : ¬ (a + b < a) := by omega
      simp only [hn, ↓reduceDIte]
      congr 1; apply Fin.ext; simp
    rw [h1, h2, hl1, hl2, ih, Bool.xor_assoc]

private theorem vdot_split {a b : Nat} (w1 w2 : Vec (a + b)) :
    vdot w1 w2 = xor (vdot (vfst w1) (vfst w2)) (vdot (vsnd w1) (vsnd w2)) := by
  have h := vdot_vappend (vfst w1) (vfst w2) (vsnd w1) (vsnd w2)
  rwa [vappend_vfst_vsnd, vappend_vfst_vsnd] at h

theorem vappend_ne_zero_left {a b : Nat} {u : Vec a} (hu : u ≠ vzero a) (v : Vec b) :
    vappend u v ≠ vzero (a + b) := by
  intro h
  apply hu
  have h1 := congrArg vfst h
  rwa [vfst_vappend, vfst_zero] at h1

private theorem vappend_ne_zero_right {a b : Nat} (u : Vec a) {v : Vec b} (hv : v ≠ vzero b) :
    vappend u v ≠ vzero (a + b) := by
  intro h
  apply hv
  have h1 := congrArg vsnd h
  rwa [vsnd_vappend, vsnd_zero] at h1

private theorem ne_zero_split {a b : Nat} {w : Vec (a + b)} (hw : w ≠ vzero (a + b)) :
    vfst w ≠ vzero a ∨ vsnd w ≠ vzero b := by
  apply Classical.byContradiction
  intro h
  have h1 : vfst w = vzero a := Classical.byContradiction (fun hn => h (Or.inl hn))
  have h2 : vsnd w = vzero b := Classical.byContradiction (fun hn => h (Or.inr hn))
  apply hw
  rw [← vappend_vfst_vsnd w, h1, h2, vappend_zero]

/-! #### Conversion between `Vec n` and `PrivateVariables.Bits n` -/

def vecToBits : {n : Nat} → Vec n → Bits n
  | 0, _ => ()
  | n + 1, v => (v (Fin.last n), vecToBits (fun i => v i.castSucc))

def bitsToVec : {n : Nat} → Bits n → Vec n
  | 0, _ => vzero 0
  | n + 1, (b, bs) => fun i =>
      if h : i.val < n then bitsToVec bs ⟨i.val, h⟩ else b

private theorem vecToBits_zero (n : Nat) : vecToBits (vzero n) = zero n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Prod.mk false) ih

private theorem dot_vecToBits : ∀ {n : Nat} (u v : Vec n),
    PrivateVariables.dot n (vecToBits u) (vecToBits v) = vdot u v
  | 0, _, _ => rfl
  | n + 1, u, v => by
    simp only [vecToBits, PrivateVariables.dot, vdot, dot_vecToBits]
    exact Bool.xor_comm _ _

private theorem vecToBits_bitsToVec : ∀ {n : Nat} (bs : Bits n),
    vecToBits (bitsToVec bs) = bs
  | 0, () => rfl
  | n + 1, (b, bs) => by
    simp only [vecToBits, bitsToVec, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
    congr 1
    have hsub : (fun i : Fin n => if h : i.castSucc.val < n then bitsToVec bs ⟨i.castSucc.val, h⟩ else b) =
                bitsToVec bs := by
      funext i
      simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
    rw [hsub]
    exact vecToBits_bitsToVec bs

private theorem bitsToVec_vecToBits : ∀ {n : Nat} (v : Vec n),
    bitsToVec (vecToBits v) = v
  | 0, v => funext (fun i => nomatch i)
  | n + 1, v => by
    funext i
    simp only [vecToBits, bitsToVec]
    split
    · next h =>
      rw [bitsToVec_vecToBits (fun j => v j.castSucc)]
      rfl
    · next h =>
      have hi : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
      rw [hi]

private theorem dot_vecToBits_bitsToVec {n : Nat} (u : Vec n) (bs : Bits n) :
    PrivateVariables.dot n (vecToBits u) bs = vdot u (bitsToVec bs) := by
  have h := dot_vecToBits u (bitsToVec bs)
  rwa [vecToBits_bitsToVec] at h

private theorem bitsToVec_ne_zero {n : Nat} {bs : Bits n} (hbs : bs ≠ zero n) :
    bitsToVec bs ≠ vzero n := by
  intro hz
  apply hbs
  rw [← vecToBits_bitsToVec bs, hz, vecToBits_zero]

/-! #### Extra F_2 linear-algebra utilities -/

private theorem inSpan_linMap {m n : Nat} (f : Vec m → Vec n)
    (hf0 : f (vzero m) = vzero n) (hfadd : ∀ u v, f (vadd u v) = vadd (f u) (f v))
    {L : List (Vec m)} {x : Vec m} (hx : inSpan L x) :
    inSpan (L.map f) (f x) := by
  induction L generalizing x with
  | nil =>
    rw [show x = vzero m from hx, hf0]; rfl
  | cons v vs ih =>
    rcases hx with h | h
    · exact Or.inl (ih h)
    · refine Or.inr ?_
      have h1 := ih h
      rwa [hfadd] at h1

private theorem linIndep_map_of_ker_zero {m n : Nat} (f : Vec m → Vec n)
    (hf0 : f (vzero m) = vzero n) (hfadd : ∀ u v, f (vadd u v) = vadd (f u) (f v))
    {L : List (Vec m)} (hL : LinIndep L)
    (hker : ∀ x : Vec m, inSpan L x → f x = vzero n → x = vzero m) :
    LinIndep (L.map f) := by
  induction L with
  | nil => trivial
  | cons v vs ih =>
    have hker_vs : ∀ x : Vec m, inSpan vs x → f x = vzero n → x = vzero m :=
      fun x hx hfx => hker x (Or.inl hx) hfx
    refine ⟨?_, ih hL.2 hker_vs⟩
    intro hin
    -- `f v ∈ inSpan (vs.map f)` gives `y ∈ inSpan vs` with `f y = f v`!
    have hex : ∀ (xs : List (Vec m)) (z : Vec n), inSpan (xs.map f) z →
        ∃ y : Vec m, inSpan xs y ∧ f y = z := by
      intro xs
      induction xs with
      | nil => intro z hz; exact ⟨vzero m, rfl, hf0.trans (Eq.symm hz)⟩
      | cons a as iha =>
        intro z hz
        rcases hz with h | h
        · obtain ⟨y, hy, hfy⟩ := iha z h
          exact ⟨y, Or.inl hy, hfy⟩
        · obtain ⟨y, hy, hfy⟩ := iha (vadd z (f a)) h
          refine ⟨vadd y a, ?_, ?_⟩
          · exact Or.inr (by rwa [vadd_assoc, vadd_self, vadd_zero_right])
          · rw [hfadd, hfy, vadd_assoc, vadd_self, vadd_zero_right]
    obtain ⟨y, hy, hfy⟩ := hex vs (f v) hin
    have hdiff_in : inSpan (v :: vs) (vadd y v) :=
      Or.inr (by rwa [vadd_assoc, vadd_self, vadd_zero_right])
    have hdiff_0 : f (vadd y v) = vzero n := by rw [hfadd, hfy, vadd_self]
    have hvy : vadd y v = vzero m := hker (vadd y v) hdiff_in hdiff_0
    have heq : v = y := by
      funext i
      have hi := congrFun hvy i
      simp only [vadd, vzero] at hi
      cases a : y i <;> cases b : v i <;> simp_all
    exact hL.1 (heq ▸ hy)

private theorem inSpan_append_comm {m : Nat} (A B : List (Vec m)) (x : Vec m) :
    inSpan (A ++ B) x ↔ inSpan (B ++ A) x := by
  constructor <;> intro hx
  · exact inSpan_mono (fun v hv => by
      rcases List.mem_append.mp hv with h | h
      · exact inSpan_mem (List.mem_append_right B h)
      · exact inSpan_mem (List.mem_append_left A h)) hx
  · exact inSpan_mono (fun v hv => by
      rcases List.mem_append.mp hv with h | h
      · exact inSpan_mem (List.mem_append_right A h)
      · exact inSpan_mem (List.mem_append_left B h)) hx

private theorem linIndep_append_comm {m : Nat} (A B : List (Vec m)) :
    LinIndep (A ++ B) → LinIndep (B ++ A) := by
  intro hAB
  induction B generalizing A with
  | nil => simpa using hAB
  | cons b bs ih =>
    have h1 : LinIndep ((A ++ [b]) ++ bs) := by
      simpa [List.append_assoc] using hAB
    -- First show `b ∉ inSpan (bs ++ A)` and `LinIndep (bs ++ A)`
    have hA_bs : LinIndep (A ++ bs) := by
      have aux : ∀ (L1 L2 : List (Vec m)), LinIndep (L1 ++ b :: L2) → LinIndep (L1 ++ L2) := by
        intro L1
        induction L1 with
        | nil => intro L2 h; exact h.2
        | cons x xs ih1 =>
          intro L2 h
          refine ⟨fun hin => h.1 (inSpan_mono (fun v hv => by
            rcases List.mem_append.mp hv with hm | hm
            · exact inSpan_mem (List.mem_append_left _ hm)
            · exact inSpan_mem (List.mem_append_right _ (List.Mem.tail b hm))) hin), ih1 L2 h.2⟩
      exact aux A bs hAB
    have hbsA : LinIndep (bs ++ A) := ih A hA_bs
    refine ⟨?_, hbsA⟩
    intro hin
    have hin2 : inSpan (A ++ bs) b := (inSpan_append_comm A bs b).mpr hin
    -- Contradict `LinIndep (A ++ b :: bs)`!
    have aux2 : ∀ (L1 L2 : List (Vec m)), LinIndep (L1 ++ b :: L2) → ¬ inSpan (L1 ++ L2) b := by
      intro L1
      induction L1 with
      | nil => intro L2 h; exact h.1
      | cons x xs ih2 =>
        intro L2 h hbx
        rcases hbx with hno | hyes
        · exact ih2 L2 h.2 hno
        · have hx_in : inSpan (xs ++ b :: L2) x := by
            -- `vadd x b ∈ inSpan (xs ++ L2)`, and `b ∈ xs ++ b :: L2`
            have hxb : inSpan (xs ++ b :: L2) (vadd b x) :=
              inSpan_mono (fun v hv => by
                rcases List.mem_append.mp hv with hm | hm
                · exact inSpan_mem (List.mem_append_left _ hm)
                · exact inSpan_mem (List.mem_append_right _ (List.Mem.tail b hm))) hyes
            have hb_mem : inSpan (xs ++ b :: L2) b :=
              inSpan_mem (List.mem_append_right _ (.head _))
            have hadd := inSpan_add _ hb_mem hxb
            rwa [← vadd_assoc, vadd_self, vadd_zero_left] at hadd
          exact h.1 hx_in
    exact aux2 A bs hAB hin2

private theorem applyMat_zero {m : Nat} (M : Fin m → Vec m) :
    applyMat M (vzero m) = vzero m :=
  funext (fun _ => vdot_zero_right _)

private theorem applyMat_add {m : Nat} (M : Fin m → Vec m) (u v : Vec m) :
    applyMat M (vadd u v) = vadd (applyMat M u) (applyMat M v) :=
  funext (fun _ => vdot_add_right _ _ _)

private theorem dual_symm {m : Nat} {B Bdual : Fin m → Vec m}
    (hdual : ∀ i j : Fin m, vdot (B i) (Bdual j) = (i == j)) :
    ∀ i j : Fin m, vdot (Bdual i) (B j) = (i == j) := by
  intro i j
  rw [vdot_comm, hdual j i]
  by_cases h : i = j
  · subst h; simp
  · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

private theorem applyMat_B_Bdual {m : Nat} {B Bdual : Fin m → Vec m}
    (hdual : ∀ i j : Fin m, vdot (B i) (Bdual j) = (i == j)) (j : Fin m) :
    applyMat B (Bdual j) = eVec m j :=
  funext (fun i => hdual i j)

private theorem applyMat_Bdual_B {m : Nat} {B Bdual : Fin m → Vec m}
    (hdual : ∀ i j : Fin m, vdot (B i) (Bdual j) = (i == j)) (i : Fin m) :
    applyMat Bdual (B i) = eVec m i :=
  funext (fun j => dual_symm hdual j i)

private theorem vdot_applyMat_dual {m : Nat} {B Bdual : Fin m → Vec m}
    (hdual : ∀ i j : Fin m, vdot (B i) (Bdual j) = (i == j)) (u v : Vec m) :
    vdot (applyMat B u) (applyMat Bdual v) = vdot u v := by
  rw [vdot_applyMat, dual_left_inv B Bdual hdual]

private theorem applyMat_dual_inj {m : Nat} {B Bdual : Fin m → Vec m}
    (hdual : ∀ i j : Fin m, vdot (B i) (Bdual j) = (i == j)) {u : Vec m}
    (hu : applyMat Bdual u = vzero m) : u = vzero m := by
  have h1 := dual_left_inv Bdual B (dual_symm hdual) u
  rw [hu, applyMat_zero] at h1
  exact h1.symm

private theorem applyMat_B_inj {m : Nat} {B Bdual : Fin m → Vec m}
    (hdual : ∀ i j : Fin m, vdot (B i) (Bdual j) = (i == j)) {u : Vec m}
    (hu : applyMat B u = vzero m) : u = vzero m := by
  have h1 := dual_left_inv B Bdual hdual u
  rw [hu, applyMat_zero] at h1
  exact h1.symm

/-! #### Bridge between `Restriction.Program` and `PrivateVariables.Program` -/

private theorem toPV_aff {D : Type} {B C : (D → Bool) → Prop}
    (base : ∀ f, B f → PrivateVariables.Aff C f) {f : D → Bool}
    (hf : Restriction.Aff B f) : PrivateVariables.Aff C f := by
  induction hf with
  | base f hf => exact base f hf
  | konst b => exact .const b
  | add _ _ ih jh => exact .add ih jh

theorem toPV_program {D : Type} {B T : (D → Bool) → Prop} {k : Nat}
    {C : (D → Bool) → Prop} (p : Restriction.Program k B T)
    (base : ∀ f, B f → PrivateVariables.Aff C f)
    (outs : List (D → Bool)) (houts : ∀ f ∈ outs, T f) :
    PrivateVariables.Program k C outs := by
  induction p generalizing C with
  | done dec => exact .done (fun f hf => toPV_aff base (dec f (houts f hf)))
  | gate ha hb _ ih =>
    apply PrivateVariables.Program.gate (toPV_aff base ha) (toPV_aff base hb)
    apply ih (houts := houts)
    rintro f (hf | hf)
    · exact (base f hf).weaken (fun _ i => Or.inl i)
    · exact .signal (Or.inr hf)

private theorem fromPV_aff {D : Type} {B C : (D → Bool) → Prop}
    (base : ∀ f, B f → Restriction.Aff C f) {f : D → Bool}
    (hf : PrivateVariables.Aff B f) : Restriction.Aff C f := by
  induction hf with
  | const b => exact .konst b
  | signal hf => exact base _ hf
  | add _ _ ih jh => exact .add ih jh

private theorem fromPV_program {D : Type} {B : (D → Bool) → Prop} {k : Nat}
    {outs : List (D → Bool)} (p : PrivateVariables.Program k B outs) :
    Restriction.Program k B (fun f => f ∈ outs) := by
  induction p with
  | done dec => exact .done (fun f hf => fromPV_aff (fun g hg => .base g hg) (dec f hf))
  | gate ha hb _ ih =>
    exact .gate (fromPV_aff (fun g hg => .base g hg) ha)
                (fromPV_aff (fun g hg => .base g hg) hb) ih

/-! #### Rectangular 2×2 by 2×c domain, linear targets, column basis change, and `Step M` -/

abbrev Mat2 (c : Nat) := Vec c × Vec c
abbrev RectDom (c : Nat) := M × Mat2 c

def rectInputs (c : Nat) : Family (RectDom c) := fun f =>
  f = (fun z => z.1.a) ∨ f = (fun z => z.1.b) ∨
  f = (fun z => z.1.c) ∨ f = (fun z => z.1.d) ∨
  (∃ j : Fin c, f = (fun z => z.2.1 j)) ∨
  (∃ j : Fin c, f = (fun z => z.2.2 j))

/-- Left-matrix promise predicate containing the zero matrix and the four standard
    elementary basis matrices `E_{11}, E_{12}, E_{21}, E_{22}`. -/
structure BasisPoints (P : M → Prop) : Prop where
  p00 : P ⟨false, false, false, false⟩
  p10 : P ⟨true, false, false, false⟩
  p01 : P ⟨false, true, false, false⟩
  p20 : P ⟨false, false, true, false⟩
  p21 : P ⟨false, false, false, true⟩

abbrev PRectDom (P : M → Prop) (c : Nat) := {X : M // P X} × Mat2 c

/-- Generalized input family for 2×2 by 2×c multiplication on a promised left-matrix
    domain `P : M → Prop` with an arbitrary left-matrix oracle `K_A : Family {X : M // P X}`
    plus the `2c` raw entries of `Y`. -/
def prectInputsWith {P : M → Prop} (K_A : Family {X : M // P X}) (c : Nat) :
    Family (PRectDom P c) := fun f =>
  (∃ g, K_A g ∧ f = fun z => g z.1) ∨
  (∃ j : Fin c, f = fun z => z.2.1 j) ∨
  (∃ j : Fin c, f = fun z => z.2.2 j)

/-- Ordinary left-matrix inputs `{a, b, c, d}` on `{X : M // P X}`. -/
def rawAPInputs (P : M → Prop) : Family {X : M // P X} := fun g =>
  g = (fun x => x.val.a) ∨ g = (fun x => x.val.b) ∨
  g = (fun x => x.val.c) ∨ g = (fun x => x.val.d)

def rectOutputs (c : Nat) : Family (RectDom c) := fun f =>
  (∃ j : Fin c, f = (fun z => xor (z.1.a && z.2.1 j) (z.1.b && z.2.2 j))) ∨
  (∃ j : Fin c, f = (fun z => xor (z.1.c && z.2.1 j) (z.1.d && z.2.2 j)))

def prectOutputs (P : M → Prop) (c : Nat) : Family (PRectDom P c) := fun f =>
  (∃ j : Fin c, f = (fun z => xor (z.1.val.a && z.2.1 j) (z.1.val.b && z.2.2 j))) ∨
  (∃ j : Fin c, f = (fun z => xor (z.1.val.c && z.2.1 j) (z.1.val.d && z.2.2 j)))

def rectLin {c : Nat} (C : Vec (c + c)) (z : RectDom c) : Bool :=
  xor (xor (z.1.a && vdot (vfst C) z.2.1) (z.1.b && vdot (vfst C) z.2.2))
      (xor (z.1.c && vdot (vsnd C) z.2.1) (z.1.d && vdot (vsnd C) z.2.2))

def prectLin {P : M → Prop} {c : Nat} (C : Vec (c + c)) (z : PRectDom P c) : Bool :=
  rectLin C (z.1.val, z.2)

def rectOrth (c : Nat) (W : List (Vec (c + c))) : Family (RectDom c) :=
  fun f => ∃ C : Vec (c + c), (∀ D ∈ W, vdot C D = false) ∧ f = rectLin C

def prectOrth (P : M → Prop) (c : Nat) (W : List (Vec (c + c))) : Family (PRectDom P c) :=
  fun f => ∃ C : Vec (c + c), (∀ D ∈ W, vdot C D = false) ∧ f = prectLin C

def Clean (c : Nat) (W : List (Vec (c + c))) : Prop :=
  ∀ ψ : Vec c, ψ ≠ vzero c →
    ¬ (inSpan W (vappend ψ (vzero c)) ∧ inSpan W (vappend (vzero c) ψ))

def HasRankOne (c : Nat) (W : List (Vec (c + c))) : Prop :=
  ∃ ψ : Vec c, ψ ≠ vzero c ∧
    (inSpan W (vappend ψ (vzero c)) ∨
     inSpan W (vappend (vzero c) ψ) ∨
     inSpan W (vappend ψ ψ))

private theorem prectLin_zero (P : M → Prop) (c : Nat) :
    prectLin (P := P) (vzero (c + c)) = fun _ => false := by
  funext z
  simp [prectLin, rectLin, vfst_zero, vsnd_zero, vdot_zero_left]

private theorem prectLin_add {P : M → Prop} {c : Nat} (C1 C2 : Vec (c + c)) :
    prectLin (P := P) (vadd C1 C2) = plus (prectLin C1) (prectLin C2) := by
  funext z
  simp only [prectLin, rectLin, plus, vfst_add, vsnd_add, vdot_add_left]
  generalize z.1.val.a = a; generalize z.1.val.b = b
  generalize z.1.val.c = cx; generalize z.1.val.d = d
  generalize vdot (vfst C1) z.2.1 = p1; generalize vdot (vfst C2) z.2.1 = p2
  generalize vdot (vfst C1) z.2.2 = q1; generalize vdot (vfst C2) z.2.2 = q2
  generalize vdot (vsnd C1) z.2.1 = r1; generalize vdot (vsnd C2) z.2.1 = r2
  generalize vdot (vsnd C1) z.2.2 = s1; generalize vdot (vsnd C2) z.2.2 = s2
  cases a <;> cases b <;> cases cx <;> cases d <;>
    cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    cases r1 <;> cases r2 <;> cases s1 <;> cases s2 <;> rfl

private theorem prectLin_inSpan {P : M → Prop} {c : Nat} {B : Family (PRectDom P c)}
    {L : List (Vec (c + c))} (hL : ∀ C ∈ L, Restriction.Aff B (prectLin C))
    {C : Vec (c + c)} (hC : inSpan L C) : Restriction.Aff B (prectLin C) := by
  induction L generalizing C with
  | nil =>
    rw [show C = vzero (c + c) from hC, prectLin_zero]
    exact .konst false
  | cons v vs ih =>
    have hvs : ∀ x ∈ vs, Restriction.Aff B (prectLin x) := fun x hx => hL x (.tail _ hx)
    rcases hC with h | h
    · exact ih hvs h
    · have h1 := ih hvs h
      have hv := hL v (.head _)
      have heq : C = vadd v (vadd C v) := by
        rw [vadd_comm C v, ← vadd_assoc, vadd_self, vadd_zero_left]
      rw [heq, prectLin_add]
      exact .add hv h1

private theorem aff_vdot {D : Type} {B : Family D} :
    ∀ {m : Nat} (v : Vec m) (x : D → Vec m),
      (∀ i : Fin m, Restriction.Aff B (fun z => x z i)) →
      Restriction.Aff B (fun z => vdot v (x z))
  | 0, _, _, _ => .konst false
  | m + 1, v, x, hx => by
    have h1 := aff_vdot (fun i : Fin m => v i.castSucc) (fun z i => x z i.castSucc)
      (fun i => hx i.castSucc)
    have h2 : Restriction.Aff B (fun z => v (Fin.last m) && x z (Fin.last m)) := by
      cases v (Fin.last m)
      · exact .konst false
      · simpa using hx (Fin.last m)
    exact .add h1 h2

def map2 {c : Nat} (M : Fin c → Vec c) (D : Vec (c + c)) : Vec (c + c) :=
  vappend (applyMat M (vfst D)) (applyMat M (vsnd D))

private theorem map2_zero {c : Nat} (M : Fin c → Vec c) :
    map2 M (vzero (c + c)) = vzero (c + c) := by
  simp [map2, vfst_zero, vsnd_zero, applyMat_zero, vappend_zero]

private theorem map2_add {c : Nat} (M : Fin c → Vec c) (u v : Vec (c + c)) :
    map2 M (vadd u v) = vadd (map2 M u) (map2 M v) := by
  simp [map2, vfst_add, vsnd_add, applyMat_add, vappend_add]

private theorem vdot_map2_dual {c : Nat} {B Bdual : Fin c → Vec c}
    (hdual : ∀ i j : Fin c, vdot (B i) (Bdual j) = (i == j))
    (u v : Vec (c + c)) :
    vdot (map2 B u) (map2 Bdual v) = vdot u v := by
  simp only [map2, vdot_vappend, vdot_applyMat_dual hdual]
  exact (vdot_split u v).symm

private theorem colChange {P : M → Prop} {K_A : Family {X : M // P X}} {c k : Nat} (B Bdual : Fin c → Vec c)
    (hdual : ∀ i j : Fin c, vdot (B i) (Bdual j) = (i == j))
    (W : List (Vec (c + c)))
    (p : Restriction.Program k (prectInputsWith K_A c) (prectOrth P c W)) :
    Restriction.Program k (prectInputsWith K_A c) (prectOrth P c (W.map (map2 Bdual))) := by
  let pullMap : PRectDom P c → PRectDom P c :=
    fun z => (z.1, applyMat (transpMat B) z.2.1, applyMat (transpMat B) z.2.2)
  have hprog := Restriction.programPull p pullMap (C := prectInputsWith K_A c) (by
    rintro f (⟨g, hg, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact .base _ (Or.inl ⟨g, hg, rfl⟩)
    · exact aff_vdot (transpMat B j) (fun z : PRectDom P c => z.2.1)
        (fun i => .base _ (Or.inr (Or.inl ⟨i, rfl⟩)))
    · exact aff_vdot (transpMat B j) (fun z : PRectDom P c => z.2.2)
        (fun i => .base _ (Or.inr (Or.inr ⟨i, rfl⟩))))
  apply Restriction.decode hprog
  rintro _ ⟨C', hC'orth, rfl⟩
  let C : Vec (c + c) := map2 (transpMat Bdual) C'
  have hC_orth : ∀ D ∈ W, vdot C D = false := by
    intro D hD
    have h1 := hC'orth (map2 Bdual D) (List.mem_map.mpr ⟨D, hD, rfl⟩)
    have h2 : map2 B C = C' := by
      simp only [C, map2, vfst_vappend, vsnd_vappend, dual_right_inv B Bdual hdual]
      exact vappend_vfst_vsnd C'
    rw [← vdot_map2_dual hdual C D, h2]
    exact h1
  have hpull : Restriction.pull pullMap (prectLin C) = prectLin C' := by
    funext z
    simp only [Restriction.pull, pullMap, prectLin, rectLin, C, map2, vfst_vappend, vsnd_vappend]
    have ht1 : vdot (applyMat (transpMat Bdual) (vfst C')) (applyMat (transpMat B) z.2.1) =
               vdot (vfst C') z.2.1 := by
      rw [vdot_applyMat]
      have htr : transpMat (transpMat B) = B := rfl
      rw [htr, dual_right_inv B Bdual hdual]
    have ht2 : vdot (applyMat (transpMat Bdual) (vfst C')) (applyMat (transpMat B) z.2.2) =
               vdot (vfst C') z.2.2 := by
      rw [vdot_applyMat]
      have htr : transpMat (transpMat B) = B := rfl
      rw [htr, dual_right_inv B Bdual hdual]
    have ht3 : vdot (applyMat (transpMat Bdual) (vsnd C')) (applyMat (transpMat B) z.2.1) =
               vdot (vsnd C') z.2.1 := by
      rw [vdot_applyMat]
      have htr : transpMat (transpMat B) = B := rfl
      rw [htr, dual_right_inv B Bdual hdual]
    have ht4 : vdot (applyMat (transpMat Bdual) (vsnd C')) (applyMat (transpMat B) z.2.2) =
               vdot (vsnd C') z.2.2 := by
      rw [vdot_applyMat]
      have htr : transpMat (transpMat B) = B := rfl
      rw [htr, dual_right_inv B Bdual hdual]
    rw [ht1, ht2, ht3, ht4]
  exact .base _ ⟨prectLin C, ⟨C, hC_orth, rfl⟩, hpull.symm⟩

private theorem colChange_linIndep {c : Nat} {B Bdual : Fin c → Vec c}
    (hdual : ∀ i j : Fin c, vdot (B i) (Bdual j) = (i == j))
    {W : List (Vec (c + c))} (hW : LinIndep W) :
    LinIndep (W.map (map2 Bdual)) :=
  linIndep_map_of_ker_zero (map2 Bdual) (map2_zero Bdual) (map2_add Bdual) hW (fun x _ hx => by
    have h1 := congrArg vfst hx; simp only [map2, vfst_vappend, vfst_zero] at h1
    have h2 := congrArg vsnd hx; simp only [map2, vsnd_vappend, vsnd_zero] at h2
    rw [← vappend_vfst_vsnd x, applyMat_dual_inj hdual h1, applyMat_dual_inj hdual h2, vappend_zero])

private theorem colChange_clean {c : Nat} {B Bdual : Fin c → Vec c}
    (hdual : ∀ i j : Fin c, vdot (B i) (Bdual j) = (i == j))
    {W : List (Vec (c + c))} (hclean : Clean c W) :
    Clean c (W.map (map2 Bdual)) := by
  intro ψ hψ ⟨h1, h2⟩
  let ψ0 : Vec c := applyMat (transpMat B) ψ
  have hψ0 : ψ0 ≠ vzero c := by
    intro hz
    apply hψ
    have hinv := dual_right_inv Bdual B (dual_symm hdual) ψ
    change applyMat Bdual ψ0 = ψ at hinv
    rw [hz, applyMat_zero] at hinv
    exact hinv.symm
  have hmap_inv : ∀ x : Vec (c + c), inSpan (W.map (map2 Bdual)) x →
      inSpan W (map2 (transpMat B) x) := by
    intro x hx
    have h := inSpan_linMap (map2 (transpMat B)) (map2_zero _) (map2_add _) hx
    have hlist : (W.map (map2 Bdual)).map (map2 (transpMat B)) = W := by
      rw [List.map_map]
      have hid : (map2 (transpMat B) ∘ map2 Bdual) = id := by
        funext y
        simp only [Function.comp, id, map2, vfst_vappend, vsnd_vappend,
                   dual_left_inv Bdual B (dual_symm hdual)]
        exact vappend_vfst_vsnd y
      rw [hid, List.map_id]
    rwa [hlist] at h
  have hi1 := hmap_inv _ h1
  have hi2 := hmap_inv _ h2
  simp only [map2, vfst_vappend, vsnd_vappend, applyMat_zero] at hi1 hi2
  exact hclean ψ0 hψ0 ⟨hi1, hi2⟩

/-! #### `Step M`: Multi-output elimination of the last `e` columns (saving `2 * e` gates) -/

def trunc2 {c' e : Nat} (C : Vec ((c' + e) + (c' + e))) : Vec (c' + c') :=
  vappend (vfst (vfst C)) (vfst (vsnd C))

private def prectTarget {P : M → Prop} {c' e : Nat} (C : Vec ((c' + e) + (c' + e))) :
    (PRectDom P c' → Bool) × (PRectDom P c' → Bits (e + e)) :=
  (fun u =>
     xor (xor (u.1.val.a && vdot (vfst (vfst C)) u.2.1) (u.1.val.b && vdot (vfst (vfst C)) u.2.2))
         (xor (u.1.val.c && vdot (vfst (vsnd C)) u.2.1) (u.1.val.d && vdot (vfst (vsnd C)) u.2.2)),
   fun u =>
     let c0s := vsnd (vfst C)
     let c1s := vsnd (vsnd C)
     vecToBits (vappend
       (fun j => xor (u.1.val.a && c0s j) (u.1.val.c && c1s j))
       (fun j => xor (u.1.val.b && c0s j) (u.1.val.d && c1s j))))

private def splitPDom {P : M → Prop} {c' e : Nat} (p : PRectDom P c' × Bits (e + e)) : PRectDom P (c' + e) :=
  let w := bitsToVec p.2
  (p.1.1, vappend p.1.2.1 (vfst w), vappend p.1.2.2 (vsnd w))

private theorem prectLin_splitPDom {P : M → Prop} {c' e : Nat} (C : Vec ((c' + e) + (c' + e)))
    (p : PRectDom P c' × Bits (e + e)) :
    prectLin C (splitPDom p) =
      PrivateVariables.target (e + e) (prectTarget C).1 (prectTarget C).2 p.1 p.2 := by
  rcases p with ⟨⟨⟨X, hX⟩, Y0p, Y1p⟩, bs⟩
  simp only [prectLin, rectLin, splitPDom, PrivateVariables.target, prectTarget]
  have hdot : PrivateVariables.dot (e + e)
      (vecToBits (vappend (fun j => xor (X.a && vsnd (vfst C) j) (X.c && vsnd (vsnd C) j))
                          (fun j => xor (X.b && vsnd (vfst C) j) (X.d && vsnd (vsnd C) j)))) bs =
      xor (xor (X.a && vdot (vsnd (vfst C)) (vfst (bitsToVec bs)))
               (X.c && vdot (vsnd (vsnd C)) (vfst (bitsToVec bs))))
          (xor (X.b && vdot (vsnd (vfst C)) (vsnd (bitsToVec bs)))
               (X.d && vdot (vsnd (vsnd C)) (vsnd (bitsToVec bs)))) := by
    rw [dot_vecToBits_bitsToVec, vdot_split, vfst_vappend, vsnd_vappend]
    have hscale : ∀ (s : Bool) (u v : Vec e),
        vdot (fun j => s && u j) v = (s && vdot u v) := by
      intro s u v; cases s
      · change vdot (vzero e) v = false; exact vdot_zero_left v
      · simp
    have h1 : vdot (fun j => xor (X.a && vsnd (vfst C) j) (X.c && vsnd (vsnd C) j))
                   (vfst (bitsToVec bs)) =
              xor (X.a && vdot (vsnd (vfst C)) (vfst (bitsToVec bs)))
                  (X.c && vdot (vsnd (vsnd C)) (vfst (bitsToVec bs))) := by
      change vdot (vadd (fun j => X.a && vsnd (vfst C) j) (fun j => X.c && vsnd (vsnd C) j)) _ = _
      rw [vdot_add_left, hscale, hscale]
    have h2 : vdot (fun j => xor (X.b && vsnd (vfst C) j) (X.d && vsnd (vsnd C) j))
                   (vsnd (bitsToVec bs)) =
              xor (X.b && vdot (vsnd (vfst C)) (vsnd (bitsToVec bs)))
                  (X.d && vdot (vsnd (vsnd C)) (vsnd (bitsToVec bs))) := by
      change vdot (vadd (fun j => X.b && vsnd (vfst C) j) (fun j => X.d && vsnd (vsnd C) j)) _ = _
      rw [vdot_add_left, hscale, hscale]
    rw [h1, h2]
  rw [hdot, vdot_split (vfst C), vdot_split (vfst C), vdot_split (vsnd C), vdot_split (vsnd C)]
  simp only [vfst_vappend, vsnd_vappend]
  generalize X.a = a; generalize X.b = b; generalize X.c = cx; generalize X.d = d
  generalize vdot (vfst (vfst C)) Y0p = p1; generalize vdot (vsnd (vfst C)) (vfst (bitsToVec bs)) = p2
  generalize vdot (vfst (vfst C)) Y1p = q1; generalize vdot (vsnd (vfst C)) (vsnd (bitsToVec bs)) = q2
  generalize vdot (vfst (vsnd C)) Y0p = r1; generalize vdot (vsnd (vsnd C)) (vfst (bitsToVec bs)) = r2
  generalize vdot (vfst (vsnd C)) Y1p = s1; generalize vdot (vsnd (vsnd C)) (vsnd (bitsToVec bs)) = s2
  cases a <;> cases b <;> cases cx <;> cases d <;>
    cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    cases r1 <;> cases r2 <;> cases s1 <;> cases s2 <;> rfl

private theorem splitPDom_inputs {P : M → Prop} {K_A : Family {X : M // P X}} {c' e : Nat}
    (f : Signal (PRectDom P (c' + e))) (hf : prectInputsWith K_A (c' + e) f) :
    PrivateVariables.Aff (Mixed (e + e) (prectInputsWith K_A c')) (Restriction.pull splitPDom f) := by
  have pub : ∀ g, prectInputsWith K_A c' g →
      PrivateVariables.Aff (Mixed (e + e) (prectInputsWith K_A c')) (fun p : PRectDom P c' × Bits (e + e) => g p.1) :=
    fun g hg => .signal ⟨g, zero (e + e), .signal hg, funext (fun _ => by simp [mix, dot_zero])⟩
  have priv : ∀ j : Fin (e + e),
      PrivateVariables.Aff (Mixed (e + e) (prectInputsWith K_A c'))
        (fun p : PRectDom P c' × Bits (e + e) => bitsToVec p.2 j) := by
    intro j
    refine .signal ⟨fun _ => false, vecToBits (eVec (e + e) j), .const false, ?_⟩
    funext ⟨u, bs⟩
    simp only [mix, Bool.false_xor]
    rw [dot_vecToBits_bitsToVec, vdot_eVec]
  rcases hf with ⟨g, hg, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact pub _ (Or.inl ⟨g, hg, rfl⟩)
  · change PrivateVariables.Aff _ (fun p : PRectDom P c' × Bits (e + e) => vappend p.1.2.1 (vfst (bitsToVec p.2)) j)
    simp only [vappend]
    split
    · next h => exact pub _ (Or.inr (Or.inl ⟨⟨j.val, h⟩, rfl⟩))
    · next h => exact priv ⟨j.val - c', by omega⟩
  · change PrivateVariables.Aff _ (fun p : PRectDom P c' × Bits (e + e) => vappend p.1.2.2 (vsnd (bitsToVec p.2)) j)
    simp only [vappend]
    split
    · next h => exact pub _ (Or.inr (Or.inr ⟨⟨j.val, h⟩, rfl⟩))
    · next h => exact priv ⟨e + (j.val - c'), by omega⟩

private theorem stepM {P : M → Prop} (hP : BasisPoints P) {K_A : Family {X : M // P X}}
    {c' e k : Nat} (W : List (Vec ((c' + e) + (c' + e))))
    (hW : LinIndep W) (hclean : Clean (c' + e) W)
    (keep : List (Vec ((c' + e) + (c' + e))))
    (hkeep_orth : ∀ C ∈ keep, ∀ D ∈ W, vdot C D = false)
    (hkeep_zero : ∀ C ∈ keep, vsnd (vfst C) = vzero e ∧ vsnd (vsnd C) = vzero e)
    (p : Restriction.Program k (prectInputsWith K_A (c' + e)) (prectOrth P (c' + e) W)) :
    ∃ r : Nat, k = 2 * e + r ∧
      Restriction.Program r (prectInputsWith K_A c') (fun f => f ∈ keep.map (fun C => prectLin (trunc2 C))) := by
  let K := kerBasis ((c' + e) + (c' + e)) W
  have hK_basic := kerBasis_basic ((c' + e) + (c' + e)) W
  have hK_exact := kerBasis_exact ((c' + e) + (c' + e)) W hW
  let outs : List (PRectDom P c' × Bits (e + e) → Bool) :=
    (K.map (fun C => Restriction.pull splitPDom (prectLin C))) ++
    (keep.map (fun C => Restriction.pull splitPDom (prectLin C)))
  have hp_pull : Restriction.Program k (Mixed (e + e) (prectInputsWith K_A c'))
      (Restriction.image splitPDom (prectOrth P (c' + e) W)) := by
    have h1 := Restriction.programPull p splitPDom (C := Mixed (e + e) (prectInputsWith K_A c')) (fun f hf =>
      fromPV_aff (fun g hg => .base g hg) (splitPDom_inputs f hf))
    exact h1
  have hp_pv : PrivateVariables.Program k (Mixed (e + e) (prectInputsWith K_A c')) outs := by
    apply toPV_program hp_pull (fun f hf => .signal hf) outs
    intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp h1
      exact ⟨prectLin C, ⟨C, fun D hD => by rw [vdot_comm]; exact (hK_basic.2.1 C).mp (inSpan_mem hC) D hD, rfl⟩, rfl⟩
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp h2
      exact ⟨prectLin C, ⟨C, hkeep_orth C hC, rfl⟩, rfl⟩
  let ts := K.map (prectTarget (P := P) (c' := c') (e := e))
  have hsub : ∀ tc ∈ ts,
      (fun p : PRectDom P c' × Bits (e + e) => PrivateVariables.target (e + e) tc.1 tc.2 p.1 p.2) ∈ outs := by
    intro tc htc
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp htc
    apply List.mem_append_left
    apply List.mem_map.mpr
    exact ⟨C, hC, funext (prectLin_splitPDom C)⟩
  have hindep : MultiIndep (e + e) ts := by
    intro bs hbs
    let w := bitsToVec bs
    have hw : w ≠ vzero (e + e) := bitsToVec_ne_zero hbs
    let u0 : PRectDom P c' := (⟨⟨false, false, false, false⟩, hP.p00⟩, vzero c', vzero c')
    have hdot_u0 : ∀ C : Vec ((c' + e) + (c' + e)),
        PrivateVariables.dot (e + e) ((prectTarget C).2 u0) bs = false := by
      intro C
      simp only [prectTarget, u0, Bool.false_and, Bool.xor_false, dot_vecToBits_bitsToVec]
      have h0 : (vappend (fun _ : Fin e => false) (fun _ : Fin e => false)) = vzero (e + e) :=
        vappend_zero e e
      rw [h0, vdot_zero_left]
    have findC : ∀ ψ0 : Vec e, ψ0 ≠ vzero e →
        ∃ C ∈ K, vdot (vsnd (vfst C)) ψ0 = true ∨ vdot (vsnd (vsnd C)) ψ0 = true := by
      intro ψ0 hψ0
      let ψ : Vec (c' + e) := vappend (vzero c') ψ0
      have hψ : ψ ≠ vzero (c' + e) := vappend_ne_zero_right (vzero c') hψ0
      have hnot := hclean ψ hψ
      apply Classical.byContradiction
      intro hno
      apply hnot
      constructor
      · exact (hK_exact.2 (vappend ψ (vzero (c' + e)))).mpr (fun C hC => by
          rw [vdot_comm, vdot_split, vfst_vappend, vsnd_vappend, vdot_zero_right, Bool.xor_false,
              vdot_split (vfst C) ψ, vfst_vappend, vsnd_vappend, vdot_zero_right, Bool.false_xor]
          cases hd : vdot (vsnd (vfst C)) ψ0
          · rfl
          · exact False.elim (hno ⟨C, hC, Or.inl hd⟩))
      · exact (hK_exact.2 (vappend (vzero (c' + e)) ψ)).mpr (fun C hC => by
          rw [vdot_comm, vdot_split, vfst_vappend, vsnd_vappend, vdot_zero_right, Bool.false_xor,
              vdot_split (vsnd C) ψ, vfst_vappend, vsnd_vappend, vdot_zero_right, Bool.false_xor]
          cases hd : vdot (vsnd (vsnd C)) ψ0
          · rfl
          · exact False.elim (hno ⟨C, hC, Or.inr hd⟩))
    rcases ne_zero_split hw with hw0 | hw1
    · obtain ⟨C, hC, hrow | hrow⟩ := findC (vfst w) hw0
      · refine ⟨prectTarget C, List.mem_map.mpr ⟨C, hC, rfl⟩,
                u0, (⟨⟨true, false, false, false⟩, hP.p10⟩, vzero c', vzero c'), ?_⟩
        rw [hdot_u0]
        simp only [prectTarget, dot_vecToBits_bitsToVec]
        rw [← vappend_vfst_vsnd (bitsToVec bs), vdot_vappend]
        have h1 : (fun j => xor (true && vsnd (vfst C) j) (false && vsnd (vsnd C) j)) = vsnd (vfst C) := by
          funext j; simp
        have h2 : (fun j => xor (false && vsnd (vfst C) j) (false && vsnd (vsnd C) j)) = vzero e := by
          funext j; simp [vzero]
        rw [h1, h2, vdot_zero_left, Bool.xor_false]
        change false ≠ vdot (vsnd (vfst C)) (vfst w)
        rw [hrow]; decide
      · refine ⟨prectTarget C, List.mem_map.mpr ⟨C, hC, rfl⟩,
                u0, (⟨⟨false, false, true, false⟩, hP.p20⟩, vzero c', vzero c'), ?_⟩
        rw [hdot_u0]
        simp only [prectTarget, dot_vecToBits_bitsToVec]
        rw [← vappend_vfst_vsnd (bitsToVec bs), vdot_vappend]
        have h1 : (fun j => xor (false && vsnd (vfst C) j) (true && vsnd (vsnd C) j)) = vsnd (vsnd C) := by
          funext j; simp
        have h2 : (fun j => xor (false && vsnd (vfst C) j) (false && vsnd (vsnd C) j)) = vzero e := by
          funext j; simp [vzero]
        rw [h1, h2, vdot_zero_left, Bool.xor_false]
        change false ≠ vdot (vsnd (vsnd C)) (vfst w)
        rw [hrow]; decide
    · obtain ⟨C, hC, hrow | hrow⟩ := findC (vsnd w) hw1
      · refine ⟨prectTarget C, List.mem_map.mpr ⟨C, hC, rfl⟩,
                u0, (⟨⟨false, true, false, false⟩, hP.p01⟩, vzero c', vzero c'), ?_⟩
        rw [hdot_u0]
        simp only [prectTarget, dot_vecToBits_bitsToVec]
        rw [← vappend_vfst_vsnd (bitsToVec bs), vdot_vappend]
        have h1 : (fun j => xor (false && vsnd (vfst C) j) (false && vsnd (vsnd C) j)) = vzero e := by
          funext j; simp [vzero]
        have h2 : (fun j => xor (true && vsnd (vfst C) j) (false && vsnd (vsnd C) j)) = vsnd (vfst C) := by
          funext j; simp
        rw [h1, h2, vdot_zero_left, Bool.false_xor]
        change false ≠ vdot (vsnd (vfst C)) (vsnd w)
        rw [hrow]; decide
      · refine ⟨prectTarget C, List.mem_map.mpr ⟨C, hC, rfl⟩,
                u0, (⟨⟨false, false, false, true⟩, hP.p21⟩, vzero c', vzero c'), ?_⟩
        rw [hdot_u0]
        simp only [prectTarget, dot_vecToBits_bitsToVec]
        rw [← vappend_vfst_vsnd (bitsToVec bs), vdot_vappend]
        have h1 : (fun j => xor (false && vsnd (vfst C) j) (false && vsnd (vsnd C) j)) = vzero e := by
          funext j; simp [vzero]
        have h2 : (fun j => xor (false && vsnd (vfst C) j) (true && vsnd (vsnd C) j)) = vsnd (vsnd C) := by
          funext j; simp
        rw [h1, h2, vdot_zero_left, Bool.false_xor]
        change false ≠ vdot (vsnd (vsnd C)) (vsnd w)
        rw [hrow]; decide
  obtain ⟨r, sec, hkr, pr⟩ := eliminate_multi k (e + e) (prectInputsWith K_A c') ts hindep outs hsub hp_pv
  refine ⟨r, by omega, ?_⟩
  apply Restriction.decode (fromPV_program pr)
  intro f hf
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hf
  have hmem : PrivateVariables.pull (liftSection sec) (Restriction.pull splitPDom (prectLin C)) ∈
      outs.map (PrivateVariables.pull (liftSection sec)) := by
    apply List.mem_map.mpr
    refine ⟨Restriction.pull splitPDom (prectLin C), ?_, rfl⟩
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨C, hC, rfl⟩
  have heq : PrivateVariables.pull (liftSection sec) (Restriction.pull splitPDom (prectLin C)) =
      prectLin (trunc2 C) := by
    funext u
    have hz := hkeep_zero C hC
    change prectLin C (splitPDom (u, sec u)) = prectLin (trunc2 C) u
    rw [prectLin_splitPDom]
    simp only [PrivateVariables.target, prectTarget, hz.1, hz.2, vzero, Bool.and_false,
               Bool.xor_false, prectLin, rectLin, trunc2, vfst_vappend, vsnd_vappend,
               dot_vecToBits_bitsToVec]
    have h0 : (vappend (fun _ : Fin e => false) (fun _ : Fin e => false)) = vzero (e + e) :=
      vappend_zero e e
    rw [h0, vdot_zero_left, Bool.xor_false]
  rw [← heq]
  exact .base _ hmem

/-! ### 3. Base cases, Cases (a)/(b)/(c), and Obuchi's Theorem G -/

private theorem stepM_eq {P : M → Prop} (hP : BasisPoints P) {K_A : Family {X : M // P X}}
    {c c' e k : Nat} (heq : c' + e = c)
    (W : List (Vec (c + c))) (hW : LinIndep W) (hclean : Clean c W)
    (keep : List (Vec (c + c)))
    (hkeep_orth : ∀ C ∈ keep, ∀ D ∈ W, vdot C D = false)
    (hkeep_zero : ∀ C ∈ keep, ∀ j : Fin c, c' ≤ j.val → vfst C j = false ∧ vsnd C j = false)
    (p : Restriction.Program k (prectInputsWith K_A c) (prectOrth P c W)) :
    ∃ r : Nat, k = 2 * e + r ∧
      Restriction.Program r (prectInputsWith K_A c')
        (fun f => f ∈ keep.map (fun C =>
          prectLin (vappend (fun i : Fin c' => vfst C ⟨i.val, by omega⟩)
                            (fun i : Fin c' => vsnd C ⟨i.val, by omega⟩)))) := by
  subst heq
  apply stepM hP W hW hclean keep hkeep_orth
  · intro C hC
    constructor <;> funext j
    · exact (hkeep_zero C hC ⟨c' + j.val, by omega⟩ (by simp)).1
    · exact (hkeep_zero C hC ⟨c' + j.val, by omega⟩ (by simp)).2
  · exact p

private theorem clean_pos {P : M → Prop} (hP : BasisPoints P) {K_A : Family {X : M // P X}}
    {c k : Nat} (hc : 1 ≤ c) (W : List (Vec (c + c)))
    (hW : LinIndep W) (hclean : Clean c W)
    (p : Restriction.Program k (prectInputsWith K_A c) (prectOrth P c W)) : 1 ≤ k := by
  obtain ⟨r, hkr, _⟩ := stepM_eq hP (c' := 0) (e := c) (by omega) W hW hclean []
    (by simp) (by simp) p
  omega

/-! #### Base cases: `c = 1` (≥ 4) and Case (c) Subcase 2 (`c = 2`, ≥ 6) -/

private abbrev BaseU := (Bool × Bool) × (Bool × Bool)

private def baseUInputs : (BaseU → Bool) → Prop := fun f =>
  f = (fun u => u.1.1) ∨ f = (fun u => u.1.2) ∨
  f = (fun u => u.2.1) ∨ f = (fun u => u.2.2)

private theorem two_var_bilinear_lower {r : Nat}
    (p : PrivateVariables.Program r baseUInputs
      [fun u : BaseU => xor (u.1.1 && u.2.1) (u.1.2 && u.2.2)]) : 2 ≤ r := by
  let pubInputs : ((Bool × Bool) → Bool) → Prop := fun f =>
    f = (fun u => u.1) ∨ f = (fun u => u.2)
  let phi : (Bool × Bool) × Bits 2 → BaseU := fun q => ((q.2.1, q.2.2.1), q.1)
  have hp : PrivateVariables.Program r (Mixed 2 pubInputs)
      [PrivateVariables.pull phi (fun u : BaseU => xor (u.1.1 && u.2.1) (u.1.2 && u.2.2))] := by
    apply p.transport
    rintro f (rfl | rfl | rfl | rfl)
    · exact .signal ⟨fun _ => false, (true, false, ()), .const false,
        funext (fun ⟨_, (a, b, ())⟩ => by simp [PrivateVariables.pull, phi, mix, PrivateVariables.dot])⟩
    · exact .signal ⟨fun _ => false, (false, true, ()), .const false,
        funext (fun ⟨_, (a, b, ())⟩ => by simp [PrivateVariables.pull, phi, mix, PrivateVariables.dot])⟩
    · exact .signal ⟨fun u => u.1, zero 2, .signal (Or.inl rfl),
        funext (fun ⟨_, _⟩ => by simp [PrivateVariables.pull, phi, mix, dot_zero])⟩
    · exact .signal ⟨fun u => u.2, zero 2, .signal (Or.inr rfl),
        funext (fun ⟨_, _⟩ => by simp [PrivateVariables.pull, phi, mix, dot_zero])⟩
  have heq_f : (fun q : (Bool × Bool) × Bits 2 =>
      PrivateVariables.target 2 (fun _ => false) (fun u => (u.1, u.2, ())) q.1 q.2) =
      PrivateVariables.pull phi (fun u : BaseU => xor (u.1.1 && u.2.1) (u.1.2 && u.2.2)) := by
    funext ⟨⟨y0, y1⟩, ⟨a, b, ()⟩⟩
    simp only [PrivateVariables.target, PrivateVariables.pull, phi, PrivateVariables.dot,
               Bool.false_xor, Bool.xor_false]
    cases a <;> cases b <;> cases y0 <;> cases y1 <;> rfl
  have hmem' : (fun q : (Bool × Bool) × Bits 2 =>
      PrivateVariables.target 2 (fun _ => false) (fun u => (u.1, u.2, ())) q.1 q.2) ∈
      [PrivateVariables.pull phi (fun u : BaseU => xor (u.1.1 && u.2.1) (u.1.2 && u.2.2))] := by
    rw [heq_f]; exact List.Mem.head _
  obtain ⟨r', _, hrr', _⟩ := eliminate_section r 2 pubInputs (fun _ => false)
    (fun u => (u.1, u.2, ())) (fun ⟨b0, b1, ()⟩ => ⟨(b0, b1), rfl⟩) _ hmem' hp
  omega

private theorem base_c1 {k : Nat}
    (p : Restriction.Program k (rectInputs 1)
      (fun f => f = rectLin (vappend (eVec 1 ⟨0, by omega⟩) (vzero 1)) ∨
                f = rectLin (vappend (vzero 1) (eVec 1 ⟨0, by omega⟩)))) : 4 ≤ k := by
  let o1 := rectLin (vappend (eVec 1 ⟨0, by omega⟩) (vzero 1))
  let o2 := rectLin (vappend (vzero 1) (eVec 1 ⟨0, by omega⟩))
  let phi : BaseU × Bits 2 → RectDom 1 := fun q =>
    (⟨q.1.1.1, q.1.1.2, q.2.1, q.2.2.1⟩, fun _ => q.1.2.1, fun _ => q.1.2.2)
  have hp_pull : Restriction.Program k (Mixed 2 baseUInputs)
      (Restriction.image phi (fun f => f = o1 ∨ f = o2)) := by
    apply Restriction.programPull p phi
    rintro f (rfl | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact .base _ ⟨fun u => u.1.1, zero 2, .signal (Or.inl rfl),
        funext (fun _ => by simp [Restriction.pull, phi, mix, dot_zero])⟩
    · exact .base _ ⟨fun u => u.1.2, zero 2, .signal (Or.inr (Or.inl rfl)),
        funext (fun _ => by simp [Restriction.pull, phi, mix, dot_zero])⟩
    · exact .base _ ⟨fun _ => false, (true, false, ()), .const false,
        funext (fun ⟨_, (cx, d, ())⟩ => by simp [Restriction.pull, phi, mix, PrivateVariables.dot])⟩
    · exact .base _ ⟨fun _ => false, (false, true, ()), .const false,
        funext (fun ⟨_, (cx, d, ())⟩ => by simp [Restriction.pull, phi, mix, PrivateVariables.dot])⟩
    · exact .base _ ⟨fun u => u.2.1, zero 2, .signal (Or.inr (Or.inr (Or.inl rfl))),
        funext (fun _ => by simp [Restriction.pull, phi, mix, dot_zero])⟩
    · exact .base _ ⟨fun u => u.2.2, zero 2, .signal (Or.inr (Or.inr (Or.inr rfl))),
        funext (fun _ => by simp [Restriction.pull, phi, mix, dot_zero])⟩
  have hp_pv : PrivateVariables.Program k (Mixed 2 baseUInputs)
      [Restriction.pull phi o2, Restriction.pull phi o1] := by
    apply toPV_program hp_pull (fun f hf => .signal hf)
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨o2, Or.inr rfl, rfl⟩
    · exact ⟨o1, Or.inl rfl, rfl⟩
  have ho2 : Restriction.pull phi o2 = fun q : BaseU × Bits 2 =>
      PrivateVariables.target 2 (fun _ => false) (fun u => (u.2.1, u.2.2, ())) q.1 q.2 := by
    funext ⟨⟨⟨a, b⟩, ⟨y0, y1⟩⟩, ⟨cx, d, ()⟩⟩
    simp only [Restriction.pull, phi, o2, rectLin, vfst_vappend, vsnd_vappend, vdot_zero_left,
               vdot_eVec, Bool.and_false, Bool.xor_false, Bool.false_xor,
               PrivateVariables.target, PrivateVariables.dot]
    cases cx <;> cases d <;> cases y0 <;> cases y1 <;> rfl
  have ho1 : Restriction.pull phi o1 = fun q : BaseU × Bits 2 =>
      xor (q.1.1.1 && q.1.2.1) (q.1.1.2 && q.1.2.2) := by
    funext ⟨⟨⟨a, b⟩, ⟨y0, y1⟩⟩, ⟨cx, d, ()⟩⟩
    simp only [Restriction.pull, phi, o1, rectLin, vfst_vappend, vsnd_vappend, vdot_zero_left,
               vdot_eVec, Bool.and_false, Bool.xor_false]
  rw [ho2, ho1] at hp_pv
  obtain ⟨r1, sec, hkr1, pr1⟩ := eliminate_section k 2 baseUInputs (fun _ => false)
    (fun u => (u.2.1, u.2.2, ())) (fun ⟨b0, b1, ()⟩ => ⟨((false, false), (b0, b1)), rfl⟩)
    _ (List.Mem.head _) hp_pv
  have pr1' : PrivateVariables.Program r1 baseUInputs
      [fun u : BaseU => xor (u.1.1 && u.2.1) (u.1.2 && u.2.2)] := by
    apply pr1.outputs
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rw [hf]
    exact List.Mem.tail _ (List.Mem.head _)
  have h2 := two_var_bilinear_lower pr1'
  omega

private theorem base_subcase2 {k : Nat}
    (p : Restriction.Program k (rectInputs 2)
      (fun f => f = rectLin (vappend (eVec 2 ⟨0, by omega⟩) (vzero 2)) ∨
                f = rectLin (vappend (eVec 2 ⟨1, by omega⟩) (eVec 2 ⟨0, by omega⟩)))) : 6 ≤ k := by
  let o2 := rectLin (vappend (eVec 2 ⟨0, by omega⟩) (vzero 2))
  let o1 := rectLin (vappend (eVec 2 ⟨1, by omega⟩) (eVec 2 ⟨0, by omega⟩))
  let phi : BaseU × Bits 4 → RectDom 2 := fun q =>
    (⟨q.1.1.1, q.1.1.2, q.2.2.2.1, q.2.2.2.2.1⟩,
     fun i => if i.val == 0 then q.1.2.1 else q.2.1,
     fun i => if i.val == 0 then q.1.2.2 else q.2.2.1)
  have hp_pull : Restriction.Program k (Mixed 4 baseUInputs)
      (Restriction.image phi (fun f => f = o2 ∨ f = o1)) := by
    apply Restriction.programPull p phi
    rintro f (rfl | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact .base _ ⟨fun u => u.1.1, zero 4, .signal (Or.inl rfl),
        funext (fun _ => by simp [Restriction.pull, phi, mix, dot_zero])⟩
    · exact .base _ ⟨fun u => u.1.2, zero 4, .signal (Or.inr (Or.inl rfl)),
        funext (fun _ => by simp [Restriction.pull, phi, mix, dot_zero])⟩
    · exact .base _ ⟨fun _ => false, (false, false, true, false, ()), .const false,
        funext (fun ⟨_, (y01, y11, cx, d, ())⟩ => by simp [Restriction.pull, phi, mix, PrivateVariables.dot])⟩
    · exact .base _ ⟨fun _ => false, (false, false, false, true, ()), .const false,
        funext (fun ⟨_, (y01, y11, cx, d, ())⟩ => by simp [Restriction.pull, phi, mix, PrivateVariables.dot])⟩
    · match j with
      | ⟨0, _⟩ =>
        exact .base _ ⟨fun u => u.2.1, zero 4, .signal (Or.inr (Or.inr (Or.inl rfl))),
          funext (fun _ => by simp [Restriction.pull, phi, mix, dot_zero])⟩
      | ⟨1, _⟩ =>
        exact .base _ ⟨fun _ => false, (true, false, false, false, ()), .const false,
          funext (fun ⟨_, (y01, y11, cx, d, ())⟩ => by simp [Restriction.pull, phi, mix, PrivateVariables.dot])⟩
    · match j with
      | ⟨0, _⟩ =>
        exact .base _ ⟨fun u => u.2.2, zero 4, .signal (Or.inr (Or.inr (Or.inr rfl))),
          funext (fun _ => by simp [Restriction.pull, phi, mix, dot_zero])⟩
      | ⟨1, _⟩ =>
        exact .base _ ⟨fun _ => false, (false, true, false, false, ()), .const false,
          funext (fun ⟨_, (y01, y11, cx, d, ())⟩ => by simp [Restriction.pull, phi, mix, PrivateVariables.dot])⟩
  have hp_pv : PrivateVariables.Program k (Mixed 4 baseUInputs)
      [Restriction.pull phi o1, Restriction.pull phi o2] := by
    apply toPV_program hp_pull (fun f hf => .signal hf)
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨o1, Or.inr rfl, rfl⟩
    · exact ⟨o2, Or.inl rfl, rfl⟩
  have ho1 : Restriction.pull phi o1 = fun q : BaseU × Bits 4 =>
      PrivateVariables.target 4 (fun _ => false) (fun u => (u.1.1, u.1.2, u.2.1, u.2.2, ())) q.1 q.2 := by
    funext ⟨⟨⟨a, b⟩, ⟨y00, y10⟩⟩, ⟨y01, y11, cx, d, ()⟩⟩
    simp only [Restriction.pull, phi, o1, rectLin, vfst_vappend, vsnd_vappend, vdot_eVec,
               PrivateVariables.target, PrivateVariables.dot, Bool.false_xor, Bool.xor_false]
    change xor (xor (a && y01) (b && y11)) (xor (cx && y00) (d && y10)) =
           xor (a && y01) (xor (b && y11) (xor (y00 && cx) (y10 && d)))
    cases a <;> cases b <;> cases cx <;> cases d <;> cases y00 <;> cases y10 <;> cases y01 <;> cases y11 <;> rfl
  have ho2 : Restriction.pull phi o2 = fun q : BaseU × Bits 4 =>
      xor (q.1.1.1 && q.1.2.1) (q.1.1.2 && q.1.2.2) := by
    funext ⟨⟨⟨a, b⟩, ⟨y00, y10⟩⟩, ⟨y01, y11, cx, d, ()⟩⟩
    simp only [Restriction.pull, phi, o2, rectLin, vfst_vappend, vsnd_vappend, vdot_zero_left,
               vdot_eVec, Bool.and_false, Bool.xor_false]
    rfl
  rw [ho1, ho2] at hp_pv
  obtain ⟨r1, sec, hkr1, pr1⟩ := eliminate_section k 4 baseUInputs (fun _ => false)
    (fun u => (u.1.1, u.1.2, u.2.1, u.2.2, ()))
    (fun ⟨a, b, y00, y10, ()⟩ => ⟨((a, b), (y00, y10)), rfl⟩)
    _ (List.Mem.head _) hp_pv
  have pr1' : PrivateVariables.Program r1 baseUInputs
      [fun u : BaseU => xor (u.1.1 && u.2.1) (u.1.2 && u.2.2)] := by
    apply pr1.outputs
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rw [hf]
    exact List.Mem.tail _ (List.Mem.head _)
  have h2 := two_var_bilinear_lower pr1'
  omega

/-! #### Case (a): `inSpan W` contains a rank-1 matrix `u ⊗ ψ` -/

private theorem linIndep_double_list {c : Nat} :
    ∀ (Ψ : List (Vec c)), LinIndep Ψ →
      LinIndep (Ψ.flatMap (fun p => [vappend p (vzero c), vappend (vzero c) p])) := by
  intro Ψ
  induction Ψ with
  | nil => intro _; trivial
  | cons p ps ih =>
    intro h
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    have hproj : ∀ (xs : List (Vec c)) (x : Vec (c + c)),
        inSpan (xs.flatMap (fun q => [vappend q (vzero c), vappend (vzero c) q])) x →
        inSpan xs (vfst x) ∧ inSpan xs (vsnd x) := by
      intro xs
      induction xs with
      | nil =>
        intro x hx
        rw [show x = vzero (c + c) from hx]
        exact ⟨rfl, rfl⟩
      | cons q qs ihq =>
        intro x hx
        simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hx
        rcases hx with h1 | h1
        · rcases h1 with h2 | h2
          · obtain ⟨ha, hb⟩ := ihq x h2
            exact ⟨Or.inl ha, Or.inl hb⟩
          · obtain ⟨ha, hb⟩ := ihq (vadd x (vappend (vzero c) q)) h2
            rw [vfst_add, vfst_vappend, vadd_zero_right] at ha
            rw [vsnd_add, vsnd_vappend] at hb
            exact ⟨Or.inl ha, Or.inr hb⟩
        · rcases h1 with h2 | h2
          · obtain ⟨ha, hb⟩ := ihq (vadd x (vappend q (vzero c))) h2
            rw [vfst_add, vfst_vappend] at ha
            rw [vsnd_add, vsnd_vappend, vadd_zero_right] at hb
            exact ⟨Or.inr ha, Or.inl hb⟩
          · obtain ⟨ha, hb⟩ := ihq (vadd (vadd x (vappend q (vzero c))) (vappend (vzero c) q)) h2
            rw [vfst_add, vfst_add, vfst_vappend, vfst_vappend, vadd_zero_right] at ha
            rw [vsnd_add, vsnd_add, vsnd_vappend, vsnd_vappend, vadd_zero_right] at hb
            exact ⟨Or.inr ha, Or.inr hb⟩
    refine ⟨?_, ?_, ih h.2⟩
    · intro hin
      rcases hin with hno | hyes
      · have h1 := (hproj ps (vappend p (vzero c)) hno).1
        rw [vfst_vappend] at h1
        exact h.1 h1
      · have h1 := (hproj ps (vadd (vappend p (vzero c)) (vappend (vzero c) p)) hyes).1
        rw [vfst_add, vfst_vappend, vfst_vappend, vadd_zero_right] at h1
        exact h.1 h1
    · intro hin
      have h1 := (hproj ps (vappend (vzero c) p) hin).2
      rw [vsnd_vappend] at h1
      exact h.1 h1

theorem flatMap_pair_length {α β : Type} (f : α → β) (g : α → β) (L : List α) :
    (L.flatMap (fun x => [f x, g x])).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons _ xs ih => simp [List.flatMap_cons, ih]; omega

private theorem theorem_G_case_a {P : M → Prop} (hP : BasisPoints P) {K_A : Family {X : M // P X}}
    {off c k : Nat} (hc : 2 ≤ c)
    (W : List (Vec (c + c))) (hW : LinIndep W) (ht : W.length ≤ c - 1)
    (hclean : Clean c W) (hr1 : HasRankOne c W)
    (p : Restriction.Program k (prectInputsWith K_A c) (prectOrth P c W))
    (ih : ∀ (c' : Nat), c' < c → 1 ≤ c' → ∀ (W' : List (Vec (c' + c'))),
      LinIndep W' → W'.length ≤ c' - 1 → Clean c' W' →
      ∀ {r : Nat}, Restriction.Program r (prectInputsWith K_A c') (prectOrth P c' W') →
        3 * c' + off - W'.length ≤ r) :
    3 * c + off - W.length ≤ k := by
  obtain ⟨ψ, hψ_ne, hψ_in⟩ := hr1
  -- Pick `w_add ∉ inSpan W` so `W⁺ := w_add :: W` contains both `(ψ, 0)` and `(0, ψ)`
  have hex_add : ∃ w_add : Vec (c + c), ¬ inSpan W w_add ∧
      inSpan (w_add :: W) (vappend ψ (vzero c)) ∧ inSpan (w_add :: W) (vappend (vzero c) ψ) := by
    rcases hψ_in with h1 | h2 | h3
    · refine ⟨vappend (vzero c) ψ, fun h2 => hclean ψ hψ_ne ⟨h1, h2⟩, Or.inl h1, ?_⟩
      exact Or.inr (by rw [vadd_self]; exact inSpan_zero W)
    · refine ⟨vappend ψ (vzero c), fun h1 => hclean ψ hψ_ne ⟨h1, h2⟩, ?_, Or.inl h2⟩
      exact Or.inr (by rw [vadd_self]; exact inSpan_zero W)
    · refine ⟨vappend ψ (vzero c), fun h1 => ?_, ?_, ?_⟩
      · have h2 := inSpan_add W h1 h3
        rw [← vappend_add, vadd_self, vadd_zero_left] at h2
        exact hclean ψ hψ_ne ⟨h1, h2⟩
      · exact Or.inr (by rw [vadd_self]; exact inSpan_zero W)
      · refine Or.inr ?_
        rw [← vappend_add, vadd_zero_left, vadd_zero_right]
        exact h3
  obtain ⟨w_add, hw_notin, hψ1_Wp, hψ2_Wp⟩ := hex_add
  let Wp : List (Vec (c + c)) := w_add :: W
  have hWp_ind : LinIndep Wp := ⟨hw_notin, hW⟩
  let Kp := kerBasis (c + c) Wp
  have hKp_basic := kerBasis_basic (c + c) Wp
  have hKp_exact := kerBasis_exact (c + c) Wp hWp_ind
  let Kp_rows : List (Vec c) := Kp.flatMap (fun C => [vfst C, vsnd C])
  let Ψ := kerBasis c Kp_rows
  have hΨ_basic := kerBasis_basic c Kp_rows
  -- `inSpan Ψ φ ↔ (φ, 0) ∈ span(Wp) ∧ (0, φ) ∈ span(Wp)`
  have hΨ_char : ∀ φ : Vec c,
      inSpan Ψ φ ↔ (inSpan Wp (vappend φ (vzero c)) ∧ inSpan Wp (vappend (vzero c) φ)) := by
    intro φ
    rw [hΨ_basic.2.1 φ, hKp_exact.2 (vappend φ (vzero c)), hKp_exact.2 (vappend (vzero c) φ)]
    constructor
    · intro h
      constructor <;> intro C hC
      · rw [vdot_split, vfst_vappend, vsnd_vappend, vdot_zero_left, Bool.xor_false, vdot_comm]
        exact h (vfst C) (List.mem_flatMap.mpr ⟨C, hC, List.Mem.head _⟩)
      · rw [vdot_split, vfst_vappend, vsnd_vappend, vdot_zero_left, Bool.false_xor, vdot_comm]
        exact h (vsnd C) (List.mem_flatMap.mpr ⟨C, hC, List.Mem.tail _ (List.Mem.head _)⟩)
    · rintro ⟨h1, h2⟩ r hr
      obtain ⟨C, hC, hrc⟩ := List.mem_flatMap.mp hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrc
      rcases hrc with rfl | rfl
      · have := h1 C hC
        rwa [vdot_split, vfst_vappend, vsnd_vappend, vdot_zero_left, Bool.xor_false, vdot_comm] at this
      · have := h2 C hC
        rwa [vdot_split, vfst_vappend, vsnd_vappend, vdot_zero_left, Bool.false_xor, vdot_comm] at this
  let e := Ψ.length
  have he_pos : 1 ≤ e := by
    have hin : inSpan Ψ ψ := (hΨ_char ψ).mpr ⟨hψ1_Wp, hψ2_Wp⟩
    cases hΨeq : Ψ with
    | nil => rw [hΨeq] at hin; exact False.elim (hψ_ne hin)
    | cons _ _ => simp [e, hΨeq]
  let Ψ2 := Ψ.flatMap (fun q => [vappend q (vzero c), vappend (vzero c) q])
  have hΨ2_len : Ψ2.length = 2 * e := flatMap_pair_length _ _ Ψ
  have hΨ2_ind : LinIndep Ψ2 := linIndep_double_list Ψ hΨ_basic.1
  have hΨ2_sub : ∀ v ∈ Ψ2, inSpan Wp v := by
    intro v hv
    obtain ⟨q, hq, hvq⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvq
    rcases hvq with rfl | rfl
    · exact ((hΨ_char q).mp (inSpan_mem hq)).1
    · exact ((hΨ_char q).mp (inSpan_mem hq)).2
  have h2e_le : 2 * e ≤ Wp.length := by
    have := steinitz Ψ2 Wp hΨ2_ind hΨ2_sub
    omega
  have hWp_len : Wp.length = W.length + 1 := rfl
  let c' := c - e
  have hc'_pos : 1 ≤ c' := by omega
  have hc'_lt : c' < c := by omega
  have hce : c' + e = c := by omega
  -- Extend `Ψ` to a basis `ext ++ Ψ` of `Vec c`
  obtain ⟨ext, hB_len, hB_ind, _⟩ := extend_basis Ψ hΨ_basic.1
  have hext_len : ext.length = c' := by
    rw [List.length_append] at hB_len; omega
  obtain ⟨B, Bdual, hB_eq, hdual⟩ := dual_basis_of_list (ext ++ Ψ) hB_len hB_ind
  -- Apply `colChange` with `(B, Bdual)`
  let W' := W.map (map2 Bdual)
  have hW'_ind : LinIndep W' := colChange_linIndep hdual hW
  have hW'_clean : Clean c W' := colChange_clean hdual hclean
  have hp' : Restriction.Program k (prectInputsWith K_A c) (prectOrth P c W') :=
    colChange B Bdual hdual W p
  -- Transform `Kp` via `map2 B` → every element is orthogonal to `W'` and vanishes on cols `≥ c'`
  let keep := Kp.map (map2 B)
  have hkeep_orth : ∀ C' ∈ keep, ∀ D' ∈ W', vdot C' D' = false := by
    intro C' hC' D' hD'
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hD'
    rw [vdot_map2_dual hdual, vdot_comm]
    exact (hKp_basic.2.1 C).mp (inSpan_mem hC) D (List.Mem.tail w_add hD)
  have hkeep_zero : ∀ C' ∈ keep, ∀ j : Fin c, c' ≤ j.val → vfst C' j = false ∧ vsnd C' j = false := by
    intro C' hC' j hj
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
    have hBj_mem : B j ∈ Ψ := by
      rw [hB_eq j]
      have hidx : (ext ++ Ψ)[j.val]'(by omega) = Ψ[j.val - ext.length]'(by omega) :=
        List.getElem_append_right (by omega)
      rw [hidx]
      exact List.getElem_mem _
    have hBj_orth := (hΨ_basic.2.1 (B j)).mp (inSpan_mem hBj_mem)
    constructor
    · simp only [map2, vfst_vappend, applyMat]
      rw [vdot_comm]
      exact hBj_orth (vfst C) (List.mem_flatMap.mpr ⟨C, hC, List.Mem.head _⟩)
    · simp only [map2, vsnd_vappend, applyMat]
      rw [vdot_comm]
      exact hBj_orth (vsnd C) (List.mem_flatMap.mpr ⟨C, hC, List.Mem.tail _ (List.Mem.head _)⟩)
  -- Apply `stepM_eq` to eliminate the last `e` columns (saving `2 * e` gates!)
  obtain ⟨r, hkr, pr⟩ := stepM_eq hP hce W' hW'_ind hW'_clean keep hkeep_orth hkeep_zero hp'
  let truncMap : Vec (c + c) → Vec (c' + c') := fun C =>
    vappend (fun i : Fin c' => vfst C ⟨i.val, by omega⟩)
            (fun i : Fin c' => vsnd C ⟨i.val, by omega⟩)
  let K_res : List (Vec (c' + c')) := keep.map truncMap
  have hkeep_ind : LinIndep keep :=
    linIndep_map_of_ker_zero (map2 B) (map2_zero B) (map2_add B) hKp_basic.1 (fun x _ hx => by
      have h1 := congrArg vfst hx; simp only [map2, vfst_vappend, vfst_zero] at h1
      have h2 := congrArg vsnd hx; simp only [map2, vsnd_vappend, vsnd_zero] at h2
      rw [← vappend_vfst_vsnd x, applyMat_B_inj hdual h1, applyMat_B_inj hdual h2, vappend_zero])
  have hkeep_span_zero : ∀ x : Vec (c + c), inSpan keep x →
      ∀ j : Fin c, c' ≤ j.val → vfst x j = false ∧ vsnd x j = false := by
    intro x hx j hj
    have h1 : vdot x (vappend (eVec c j) (vzero c)) = false :=
      vdot_inSpan_zero (fun C' hC' => by
        rw [vdot_split, vfst_vappend, vsnd_vappend, vdot_zero_right, Bool.xor_false,
            vdot_eVec_right]
        exact (hkeep_zero C' hC' j hj).1) hx
    have h2 : vdot x (vappend (vzero c) (eVec c j)) = false :=
      vdot_inSpan_zero (fun C' hC' => by
        rw [vdot_split, vfst_vappend, vsnd_vappend, vdot_zero_right, Bool.false_xor,
            vdot_eVec_right]
        exact (hkeep_zero C' hC' j hj).2) hx
    rw [vdot_split, vfst_vappend, vsnd_vappend, vdot_zero_right, Bool.xor_false, vdot_eVec_right] at h1
    rw [vdot_split, vfst_vappend, vsnd_vappend, vdot_zero_right, Bool.false_xor, vdot_eVec_right] at h2
    exact ⟨h1, h2⟩
  have hKres_ind : LinIndep K_res := by
    apply linIndep_map_of_ker_zero truncMap
      (by funext i; simp [truncMap, vappend, vfst_zero, vsnd_zero, vzero])
      (fun u v => by funext i; simp only [truncMap, vappend, vfst_add, vsnd_add, vadd]; split <;> rfl)
      hkeep_ind
    intro x hx htx
    have hz1 := congrArg vfst htx; rw [vfst_vappend, vfst_zero] at hz1
    have hz2 := congrArg vsnd htx; rw [vsnd_vappend, vsnd_zero] at hz2
    have hfst0 : vfst x = vzero c := by
      funext j
      by_cases hj : j.val < c'
      · exact congrFun hz1 ⟨j.val, hj⟩
      · exact (hkeep_span_zero x hx j (by omega)).1
    have hsnd0 : vsnd x = vzero c := by
      funext j
      by_cases hj : j.val < c'
      · exact congrFun hz2 ⟨j.val, hj⟩
      · exact (hkeep_span_zero x hx j (by omega)).2
    rw [← vappend_vfst_vsnd x, hfst0, hsnd0, vappend_zero]
  have hKres_len : K_res.length = Kp.length := by simp [K_res, keep]
  -- Define `W_new := kerBasis (c' + c') K_res`
  let W_new := kerBasis (c' + c') K_res
  have hWnew_basic := kerBasis_basic (c' + c') K_res
  have hWnew_exact := kerBasis_exact (c' + c') K_res hKres_ind
  have hWnew_len : W_new.length = W.length + 1 - 2 * e := by
    have h1 : Kp.length + Wp.length = c + c := hKp_exact.1
    have h2 : W_new.length + K_res.length = c' + c' := hWnew_exact.1
    omega
  have hWnew_le : W_new.length ≤ c' - 1 := by omega
  -- `pr` decodes all of `prectOrth P c' W_new`
  have pr_orth : Restriction.Program r (prectInputsWith K_A c') (prectOrth P c' W_new) := by
    apply Restriction.decode pr
    rintro _ ⟨C_res, hC_orth, rfl⟩
    have hin : inSpan K_res C_res := (hWnew_exact.2 C_res).mpr hC_orth
    apply prectLin_inSpan (L := K_res) _ hin
    intro Cr hCr
    exact .base _ (List.mem_map.mpr (by
      obtain ⟨C', hC', rfl⟩ := List.mem_map.mp hCr
      exact ⟨C', hC', rfl⟩))
  -- Prove `Clean c' W_new` using maximality of `Ψ`!
  have hWnew_clean : Clean c' W_new := by
    intro φ' hφ' ⟨h1, h2⟩
    let φ : Vec c := fun j => if h : j.val < c' then φ' ⟨j.val, h⟩ else false
    let φ0 : Vec c := applyMat (transpMat B) φ
    have hφ0_in_Ψ : inSpan Ψ φ0 := by
      apply (hΨ_basic.2.1 φ0).mpr
      intro row hrow
      obtain ⟨C, hC, hrc⟩ := List.mem_flatMap.mp hrow
      have hC'_mem : map2 B C ∈ keep := List.mem_map.mpr ⟨C, hC, rfl⟩
      have hCr_mem : truncMap (map2 B C) ∈ K_res := List.mem_map.mpr ⟨map2 B C, hC'_mem, rfl⟩
      have hpad_dot : ∀ (u : Vec c), (∀ j : Fin c, c' ≤ j.val → u j = false) →
          vdot u φ = vdot (fun i : Fin c' => u ⟨i.val, by omega⟩) φ' := by
        intro u hu
        -- Express both as `vdot` after splitting `c = c' + e` via induction on `e` or `vdot_split`
        have aux : ∀ (n m : Nat) (hmn : m ≤ n) (a b : Vec n),
            (∀ j : Fin n, m ≤ j.val → b j = false) →
            vdot a b = vdot (fun i : Fin m => a ⟨i.val, by omega⟩) (fun i : Fin m => b ⟨i.val, by omega⟩) := by
          intro n
          induction n with
          | zero => intro m hmn _ _ _; cases Nat.eq_zero_of_le_zero hmn; rfl
          | succ n ihn =>
            intro m hmn a b hb
            by_cases hlt : m ≤ n
            · change xor (vdot (fun i : Fin n => a i.castSucc) (fun i : Fin n => b i.castSucc))
                         (a (Fin.last n) && b (Fin.last n)) = _
              rw [hb (Fin.last n) (by simp; omega), Bool.and_false, Bool.xor_false]
              exact ihn m hlt (fun i => a i.castSucc) (fun i => b i.castSucc)
                (fun j hj => hb j.castSucc (by simpa using hj))
            · have heq : m = n + 1 := by omega
              subst heq; rfl
        have h1 := aux c c' (by omega) u φ (fun j hj => by simp [φ, show ¬ (j.val < c') by omega])
        have h2 : (fun i : Fin c' => φ ⟨i.val, by omega⟩) = φ' := by
          funext i; simp [φ, i.isLt]
        rwa [h2] at h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrc
      rcases hrc with rfl | rfl
      · change vdot (vfst C) (applyMat (transpMat B) φ) = false
        rw [vdot_applyMat]
        have htr : transpMat (transpMat B) = B := rfl
        rw [htr]
        have h0 := (hWnew_basic.2.1 (vappend φ' (vzero c'))).mp h1 (truncMap (map2 B C)) hCr_mem
        simp only [truncMap, vdot_split, vfst_vappend, vsnd_vappend, vdot_zero_right, Bool.xor_false] at h0
        have hm : applyMat B (vfst C) = vfst (map2 B C) := (vfst_vappend _ _).symm
        rw [hm, hpad_dot (vfst (map2 B C)) (fun j hj => (hkeep_zero _ hC'_mem j hj).1)]
        exact h0
      · change vdot (vsnd C) (applyMat (transpMat B) φ) = false
        rw [vdot_applyMat]
        have htr : transpMat (transpMat B) = B := rfl
        rw [htr]
        have h0 := (hWnew_basic.2.1 (vappend (vzero c') φ')).mp h2 (truncMap (map2 B C)) hCr_mem
        simp only [truncMap, vdot_split, vfst_vappend, vsnd_vappend, vdot_zero_right, Bool.false_xor] at h0
        have hm : applyMat B (vsnd C) = vsnd (map2 B C) := (vsnd_vappend _ _).symm
        rw [hm, hpad_dot (vsnd (map2 B C)) (fun j hj => (hkeep_zero _ hC'_mem j hj).2)]
        exact h0
    -- Now `applyMat Bdual φ0 = φ`, yet `φ0 ∈ inSpan Ψ` implies `(applyMat Bdual φ0) i = false` for all `i < c'`!
    have hφ_eq : applyMat Bdual φ0 = φ := dual_right_inv Bdual B (dual_symm hdual) φ
    apply hφ'
    funext i
    have hi : φ ⟨i.val, by omega⟩ = φ' i := by simp [φ, i.isLt]
    rw [← hi, ← hφ_eq]
    change vdot (Bdual ⟨i.val, by omega⟩) φ0 = false
    rw [vdot_comm]
    refine vdot_inSpan_zero (fun q hq => ?_) hφ0_in_Ψ
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hq
    have hq_eq : Ψ[idx] = B ⟨ext.length + idx, by omega⟩ := by
      rw [hB_eq ⟨ext.length + idx, by omega⟩]
      have h1 := List.getElem_append_right (as := ext) (bs := Ψ) (i := ext.length + idx)
        (h₂ := by rw [List.length_append]; omega) (by omega)
      simp only [Nat.add_sub_cancel_left] at h1
      exact h1.symm
    rw [hq_eq, hdual]
    have hne : (⟨ext.length + idx, by omega⟩ : Fin c) ≠ ⟨i.val, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    exact beq_false_of_ne hne
  have hr_lb := ih c' hc'_lt hc'_pos W_new hWnew_basic.1 hWnew_le hWnew_clean pr_orth
  omega

/-! #### Case (b): no rank-1 in `inSpan W`, and `W.length ≤ c - 2` (cut last gate!) -/

private theorem lastCut_span_cancel {P : M → Prop} {c : Nat} {C_pre : Family (PRectDom P c)}
    {w : Signal (PRectDom P c)} (D : Vec (c + c)) :
    ∀ (L : List (Vec (c + c))),
      (∀ E ∈ L, ∃ b : Signal (PRectDom P c), Restriction.Aff C_pre b ∧
        prectLin E = plus b (scale (vdot E D) w)) →
      ∀ (C : Vec (c + c)), inSpan L C →
        ∃ b : Signal (PRectDom P c), Restriction.Aff C_pre b ∧
          prectLin C = plus b (scale (vdot C D) w) := by
  intro L
  induction L with
  | nil =>
    intro _ C hC
    rw [show C = vzero (c + c) from hC, prectLin_zero, vdot_zero_left]
    exact ⟨fun _ => false, .konst false, funext (fun _ => by simp [plus, scale])⟩
  | cons E Es ih =>
    intro hL C hC
    have hEs : ∀ x ∈ Es, ∃ b, Restriction.Aff C_pre b ∧ prectLin x = plus b (scale (vdot x D) w) :=
      fun x hx => hL x (.tail _ hx)
    rcases hC with h | h
    · exact ih hEs C h
    · obtain ⟨b1, hb1, heq1⟩ := hL E (.head _)
      obtain ⟨b2, hb2, heq2⟩ := ih hEs (vadd C E) h
      refine ⟨plus b1 b2, .add hb1 hb2, ?_⟩
      have hCeq : C = vadd E (vadd C E) := by
        rw [vadd_comm C E, ← vadd_assoc, vadd_self, vadd_zero_left]
      have hdv : vdot (vadd E (vadd C E)) D = xor (vdot E D) (vdot (vadd C E) D) :=
        vdot_add_left _ _ _
      rw [hCeq, prectLin_add, heq1, heq2, hdv]
      funext z
      simp only [plus, scale]
      generalize b1 z = x1; generalize b2 z = x2
      generalize vdot E D = d1; generalize vdot (vadd C E) D = d2; generalize w z = wz
      cases x1 <;> cases x2 <;> cases d1 <;> cases d2 <;> cases wz <;> rfl

private theorem theorem_G_case_b {P : M → Prop} (hP : BasisPoints P) {K_A : Family {X : M // P X}}
    {off c k : Nat} (hc : 2 ≤ c)
    (W : List (Vec (c + c))) (hW : LinIndep W) (ht : W.length ≤ c - 2)
    (hclean : Clean c W) (hnoR1 : ¬ HasRankOne c W)
    (p : Restriction.Program k (prectInputsWith K_A c) (prectOrth P c W))
    (ih_step : ∀ (W' : List (Vec (c + c))), LinIndep W' → W'.length = W.length + 1 →
      Clean c W' → ∀ {k' : Nat}, Restriction.Program k' (prectInputsWith K_A c) (prectOrth P c W') →
        3 * c + off - W'.length ≤ k') :
    3 * c + off - W.length ≤ k := by
  have hk_pos : 1 ≤ k := clean_pos hP (by omega) W hW hclean p
  cases k with
  | zero => omega
  | succ k' =>
    obtain ⟨C_pre, w, p_pre, hdec⟩ := Restriction.lastCut p
    let K := kerBasis (c + c) W
    have hK_basic := kerBasis_basic (c + c) W
    -- For each `E ∈ K`, extract `(bit, b)` from `hdec`
    have hK_dec : ∀ E : Vec (c + c), E ∈ K →
        ∃ (bit : Bool) (b : Signal (PRectDom P c)), Restriction.Aff C_pre b ∧
          prectLin E = plus b (scale bit w) := fun E hE =>
      hdec (prectLin E) ⟨E, fun D hD => by rw [vdot_comm]; exact (hK_basic.2.1 E).mp (inSpan_mem hE) D hD, rfl⟩
    let bitOf : (E : Vec (c + c)) → E ∈ K → Bool := fun E hE => Classical.choose (hK_dec E hE)
    -- Extend `K` to a basis `extK ++ K` of `Vec (c + c)` and construct `D` matching `bitOf` on `K`
    obtain ⟨extK, hBK_len, hBK_ind, _⟩ := extend_basis K hK_basic.1
    obtain ⟨BK, BKdual, hBK_eq, hBK_dual⟩ := dual_basis_of_list (extK ++ K) hBK_len hBK_ind
    let rhs : Vec (c + c) := fun i =>
      if h : i.val < extK.length then false
      else bitOf (K[i.val - extK.length]'(by rw [List.length_append] at hBK_len; omega)) (List.getElem_mem _)
    let D : Vec (c + c) := applyMat (transpMat BKdual) rhs
    have hD_match : ∀ E ∈ K, ∃ b : Signal (PRectDom P c), Restriction.Aff C_pre b ∧
        prectLin E = plus b (scale (vdot E D) w) := by
      intro E hE
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hE
      have hE_BK : K[idx] = BK ⟨extK.length + idx, by rw [List.length_append] at hBK_len; omega⟩ := by
        rw [hBK_eq ⟨extK.length + idx, by rw [List.length_append] at hBK_len; omega⟩]
        have h1 := List.getElem_append_right (as := extK) (bs := K) (i := extK.length + idx)
          (h₂ := by rw [List.length_append]; omega) (by omega)
        simp only [Nat.add_sub_cancel_left] at h1
        exact h1.symm
      have hvdot_eq : vdot (K[idx]) D = bitOf (K[idx]) (List.getElem_mem _) := by
        have hr := congrFun (dual_right_inv BK BKdual hBK_dual rhs)
          ⟨extK.length + idx, by rw [List.length_append] at hBK_len; omega⟩
        change vdot (BK ⟨extK.length + idx, _⟩) D = rhs ⟨extK.length + idx, _⟩ at hr
        rw [← hE_BK] at hr
        rw [hr]
        simp only [rhs, show ¬ (extK.length + idx < extK.length) by omega, ↓reduceDIte,
                   Nat.add_sub_cancel_left]
      rw [hvdot_eq]
      exact Classical.choose_spec (hK_dec (K[idx]) (List.getElem_mem _))
    -- Pick `D_new ∉ inSpan W` such that `p_pre` decodes `prectOrth P c (D_new :: W)`
    have hex_Dnew : ∃ D_new : Vec (c + c), ¬ inSpan W D_new ∧
        Restriction.Program k' (prectInputsWith K_A c) (prectOrth P c (D_new :: W)) := by
      by_cases hDin : inSpan W D
      · -- `D ∈ inSpan W`, so `vdot C D = false` for EVERY `C ∈ W^⊥` → `p_pre` already decodes `prectOrth P c W`!
        have hex_out : ∃ D' : Vec (c + c), ¬ inSpan W D' := by
          apply Classical.byContradiction
          intro hall
          have hsub : ∀ v ∈ stdBasis (c + c), inSpan W v := fun v _ =>
            Classical.byContradiction (fun hn => hall ⟨v, hn⟩)
          have hle := steinitz (stdBasis (c + c)) W (stdBasis_spec (c + c)).2.1 hsub
          rw [(stdBasis_spec (c + c)).1] at hle
          omega
        obtain ⟨D', hD'⟩ := hex_out
        refine ⟨D', hD', Restriction.decode p_pre ?_⟩
        rintro _ ⟨C, hC_orth, rfl⟩
        have hC_in_K : inSpan K C := (hK_basic.2.1 C).mpr (fun E hE => by
          rw [vdot_comm]; exact hC_orth E (List.Mem.tail D' hE))
        have hCD : vdot C D = false := by
          rw [vdot_comm]
          exact vdot_inSpan_zero (fun E hE => by rw [vdot_comm]; exact hC_orth E (List.Mem.tail D' hE)) hDin
        obtain ⟨b, hb, heq⟩ := lastCut_span_cancel D K hD_match C hC_in_K
        rw [hCD] at heq
        have heq' : prectLin C = b := by
          funext z; have := congrFun heq z; simpa [plus, scale] using this
        rwa [heq']
      · refine ⟨D, hDin, Restriction.decode p_pre ?_⟩
        rintro _ ⟨C, hC_orth, rfl⟩
        have hC_in_K : inSpan K C := (hK_basic.2.1 C).mpr (fun E hE => by
          rw [vdot_comm]; exact hC_orth E (List.Mem.tail D hE))
        have hCD : vdot C D = false := hC_orth D (List.Mem.head _)
        obtain ⟨b, hb, heq⟩ := lastCut_span_cancel D K hD_match C hC_in_K
        rw [hCD] at heq
        have heq' : prectLin C = b := by
          funext z; have := congrFun heq z; simpa [plus, scale] using this
        rwa [heq']
    obtain ⟨D_new, hDnew_notin, p_next⟩ := hex_Dnew
    -- `D_new :: W` is still `Clean` because `¬ HasRankOne c W`!
    have hclean_next : Clean c (D_new :: W) := by
      intro ψ hψ ⟨h1, h2⟩
      rcases h1 with h1W | h1D
      · exact hnoR1 ⟨ψ, hψ, Or.inl h1W⟩
      · rcases h2 with h2W | h2D
        · exact hnoR1 ⟨ψ, hψ, Or.inr (Or.inl h2W)⟩
        · have hsum := inSpan_add W h1D h2D
          have hcancel : vadd (vadd (vappend ψ (vzero c)) D_new) (vadd (vappend (vzero c) ψ) D_new) =
              vappend ψ ψ := by
            funext i
            simp only [vadd, vappend, vzero]
            split <;> cases D_new i <;> simp
          rw [hcancel] at hsum
          exact hnoR1 ⟨ψ, hψ, Or.inr (Or.inr hsum)⟩
    have hlb := ih_step (D_new :: W) ⟨hDnew_notin, hW⟩ rfl hclean_next p_next
    simp only [List.length_cons] at hlb
    omega

/-! #### Case (c): no rank-1 in `inSpan W`, and `W.length = c - 1` -/

private theorem singleton_ker_unique {m : Nat} {L : List (Vec m)} {a : Vec m}
    (hker : kerBasis m L = [a]) {x : Vec m} (hx : x ≠ vzero m)
    (horth : ∀ D ∈ L, vdot D x = false) : x = a := by
  have hin : inSpan (kerBasis m L) x := (kerBasis_basic m L).2.1 x |>.mpr horth
  rw [hker] at hin
  rcases hin with h0 | ha
  · exact False.elim (hx h0)
  · funext i
    have hi := congrFun ha i
    simp only [vadd, vzero] at hi
    cases u : x i <;> cases v : a i <;> simp_all

private theorem theorem_G_case_c {P : M → Prop} (hP : BasisPoints P) {K_A : Family {X : M // P X}}
    {off c k : Nat} (hc : 2 ≤ c)
    (W : List (Vec (c + c))) (hW : LinIndep W) (ht : W.length = c - 1)
    (hclean : Clean c W) (hnoR1 : ¬ HasRankOne c W)
    (hbase1 : ∀ {r : Nat}, Restriction.Program r (prectInputsWith K_A 1)
      (fun f => f = prectLin (vappend (eVec 1 ⟨0, by omega⟩) (vzero 1)) ∨
                f = prectLin (vappend (vzero 1) (eVec 1 ⟨0, by omega⟩))) → 3 + off ≤ r)
    (hbase2 : ∀ {r : Nat}, Restriction.Program r (prectInputsWith K_A 2)
      (fun f => f = prectLin (vappend (eVec 2 ⟨0, by omega⟩) (vzero 2)) ∨
                f = prectLin (vappend (eVec 2 ⟨1, by omega⟩) (eVec 2 ⟨0, by omega⟩))) → 5 + off ≤ r)
    (p : Restriction.Program k (prectInputsWith K_A c) (prectOrth P c W)) :
    3 * c + off - W.length ≤ k := by
  let W0 := W.map vfst
  let W1 := W.map vsnd
  have hW0_ind : LinIndep W0 :=
    linIndep_map_of_ker_zero vfst (vfst_zero c c) vfst_add hW (fun D hD h0 => by
      apply Classical.byContradiction; intro hDne
      have hsnd_ne : vsnd D ≠ vzero c := by
        intro hz; apply hDne; rw [← vappend_vfst_vsnd D, h0, hz, vappend_zero]
      have hDeq : D = vappend (vzero c) (vsnd D) := by rw [← h0, vappend_vfst_vsnd]
      exact hnoR1 ⟨vsnd D, hsnd_ne, Or.inr (Or.inl (hDeq ▸ hD))⟩)
  have hW1_ind : LinIndep W1 :=
    linIndep_map_of_ker_zero vsnd (vsnd_zero c c) vsnd_add hW (fun D hD h0 => by
      apply Classical.byContradiction; intro hDne
      have hfst_ne : vfst D ≠ vzero c := by
        intro hz; apply hDne; rw [← vappend_vfst_vsnd D, hz, h0, vappend_zero]
      have hDeq : D = vappend (vfst D) (vzero c) := by rw [← h0, vappend_vfst_vsnd]
      exact hnoR1 ⟨vfst D, hfst_ne, Or.inl (hDeq ▸ hD)⟩)
  have hk0_len : (kerBasis c W0).length = 1 := by
    have := (kerBasis_exact c W0 hW0_ind).1
    have hlen : W0.length = c - 1 := by simp [W0, ht]
    omega
  have hk1_len : (kerBasis c W1).length = 1 := by
    have := (kerBasis_exact c W1 hW1_ind).1
    have hlen : W1.length = c - 1 := by simp [W1, ht]
    omega
  cases hk0 : kerBasis c W0 with
  | nil => simp [hk0] at hk0_len
  | cons a1 rest0 =>
    have hrest0 : rest0 = [] := List.eq_nil_of_length_eq_zero (by simpa [hk0] using hk0_len)
    subst hrest0
    cases hk1 : kerBasis c W1 with
    | nil => simp [hk1] at hk1_len
    | cons a2 rest1 =>
      have hrest1 : rest1 = [] := List.eq_nil_of_length_eq_zero (by simpa [hk1] using hk1_len)
      subst hrest1
      have ha1_ne : a1 ≠ vzero c := by
        have hind : LinIndep [a1] := hk0 ▸ (kerBasis_basic c W0).1
        intro hz; exact hind.1 (hz ▸ inSpan_zero [])
      have ha1_orth : ∀ D ∈ W, vdot (vfst D) a1 = false := fun D hD =>
        (kerBasis_basic c W0).2.1 a1 |>.mp (inSpan_mem (hk0 ▸ List.Mem.head _))
          (vfst D) (List.mem_map.mpr ⟨D, hD, rfl⟩)
      have ha2_orth : ∀ D ∈ W, vdot (vsnd D) a2 = false := fun D hD =>
        (kerBasis_basic c W1).2.1 a2 |>.mp (inSpan_mem (hk1 ▸ List.Mem.head _))
          (vsnd D) (List.mem_map.mpr ⟨D, hD, rfl⟩)
      by_cases heq12 : a1 = a2
      · -- Subcase 1: `a1 = a2`, so `(a1, 0), (0, a1) ∈ W^⊥`
        have ha1_ind : LinIndep [a1] := ⟨fun hz => ha1_ne hz, trivial⟩
        obtain ⟨ext, hlen, hind, _⟩ := extend_basis [a1] ha1_ind
        have hperm_ind : LinIndep (a1 :: ext) := linIndep_append_comm ext [a1] hind
        have hperm_len : (a1 :: ext).length = c := by
          simp only [List.length_cons]; rw [List.length_append] at hlen; simp at hlen; omega
        obtain ⟨Bdual, B, hBd_eq, hdual_sw⟩ := dual_basis_of_list (a1 :: ext) hperm_len hperm_ind
        have hdual : ∀ i j : Fin c, vdot (B i) (Bdual j) = (i == j) := dual_symm hdual_sw
        let W' := W.map (map2 Bdual)
        have hW'_ind : LinIndep W' := colChange_linIndep hdual hW
        have hW'_clean : Clean c W' := colChange_clean hdual hclean
        have hp' := colChange B Bdual hdual W p
        let e0 : Vec c := eVec c ⟨0, by omega⟩
        let keep : List (Vec (c + c)) := [vappend e0 (vzero c), vappend (vzero c) e0]
        have hBa1 : applyMat B a1 = e0 := by
          have h0 : Bdual ⟨0, by omega⟩ = a1 := hBd_eq ⟨0, by omega⟩
          rw [← h0]; exact applyMat_B_Bdual hdual ⟨0, by omega⟩
        have hkeep_orth : ∀ C' ∈ keep, ∀ D' ∈ W', vdot C' D' = false := by
          intro C' hC' D' hD'
          obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hD'
          simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hC'
          rcases hC' with rfl | rfl
          · have hCeq : vappend e0 (vzero c) = map2 B (vappend a1 (vzero c)) := by
              simp [map2, vfst_vappend, vsnd_vappend, hBa1, applyMat_zero]
            rw [hCeq, vdot_map2_dual hdual, vdot_split, vfst_vappend, vsnd_vappend,
                vdot_zero_left, Bool.xor_false, vdot_comm]
            exact ha1_orth D hD
          · have hCeq : vappend (vzero c) e0 = map2 B (vappend (vzero c) a1) := by
              simp [map2, vfst_vappend, vsnd_vappend, hBa1, applyMat_zero]
            rw [hCeq, vdot_map2_dual hdual, vdot_split, vfst_vappend, vsnd_vappend,
                vdot_zero_left, Bool.false_xor, vdot_comm]
            rw [heq12]; exact ha2_orth D hD
        have hkeep_zero : ∀ C' ∈ keep, ∀ j : Fin c, 1 ≤ j.val → vfst C' j = false ∧ vsnd C' j = false := by
          intro C' hC' j hj
          have hne : j ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hC'
          rcases hC' with rfl | rfl
          · exact ⟨by simp [vfst_vappend, e0, eVec, beq_false_of_ne hne], by simp [vsnd_vappend, vzero]⟩
          · exact ⟨by simp [vfst_vappend, vzero], by simp [vsnd_vappend, e0, eVec, beq_false_of_ne hne]⟩
        obtain ⟨r, hkr, pr⟩ := stepM_eq hP (c' := 1) (e := c - 1) (by omega)
          W' hW'_ind hW'_clean keep hkeep_orth hkeep_zero hp'
        have pr1 : Restriction.Program r (prectInputsWith K_A 1)
            (fun f => f = prectLin (vappend (eVec 1 ⟨0, by omega⟩) (vzero 1)) ∨
                      f = prectLin (vappend (vzero 1) (eVec 1 ⟨0, by omega⟩))) := by
          apply Restriction.decode pr
          rintro f (rfl | rfl)
          · apply Restriction.Aff.base
            apply List.mem_map.mpr
            refine ⟨vappend e0 (vzero c), List.Mem.head _, ?_⟩
            congr 1; funext i
            match i with
            | ⟨0, _⟩ => simp [vappend, vfst_vappend, e0, eVec]
            | ⟨1, _⟩ => simp [vappend, vsnd_vappend, vzero]
          · apply Restriction.Aff.base
            apply List.mem_map.mpr
            refine ⟨vappend (vzero c) e0, List.Mem.tail _ (List.Mem.head _), ?_⟩
            congr 1; funext i
            match i with
            | ⟨0, _⟩ => simp [vappend, vfst_vappend, vzero]
            | ⟨1, _⟩ => simp [vappend, vsnd_vappend, e0, eVec]
        have h4 := hbase1 pr1
        omega
      · -- Subcase 2: `a1 ≠ a2`. Construct `v` with `(v, a1) ∈ W^⊥`, then `LinIndep [a1, v]`!
        obtain ⟨ext0, hE_len, hE_ind, _⟩ := extend_basis W0 hW0_ind
        have hext0_len : ext0.length = 1 := by
          rw [List.length_append] at hE_len; simp [W0, ht] at hE_len; omega
        obtain ⟨E, Edual, hE_eq, hE_dual⟩ := dual_basis_of_list (ext0 ++ W0) hE_len hE_ind
        let rhs : Vec c := fun i =>
          if h : i.val = 0 then false
          else vdot (vsnd (W[i.val - 1]'(by omega))) a1
        let v : Vec c := applyMat (transpMat Edual) rhs
        have hv_orth : ∀ D ∈ W, vdot (vfst D) v = vdot (vsnd D) a1 := by
          intro D hD
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hD
          have hE_idx : E ⟨1 + idx, by omega⟩ = vfst (W[idx]) := by
            rw [hE_eq ⟨1 + idx, by omega⟩]
            have h1 := List.getElem_append_right (as := ext0) (bs := W0) (i := 1 + idx)
              (h₂ := by rw [List.length_append]; simp [W0, hext0_len]; omega) (by omega)
            rw [h1]
            simp [W0, hext0_len]
          have hr := congrFun (dual_right_inv E Edual hE_dual rhs) ⟨1 + idx, by omega⟩
          change vdot (E ⟨1 + idx, by omega⟩) v = rhs ⟨1 + idx, by omega⟩ at hr
          rw [hE_idx] at hr
          rw [hr]
          simp [rhs]
        have hv_ne0 : v ≠ vzero c := by
          intro hv0
          apply heq12
          apply singleton_ker_unique hk1 ha1_ne
          intro D1 hD1
          obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hD1
          have h := hv_orth D hD
          rw [hv0, vdot_zero_right] at h
          exact h.symm
        have hv_nea1 : v ≠ a1 := by
          intro hva
          -- Then `∀ D ∈ W, vdot (vsnd D) a1 = vdot (vfst D) a1 = false`, so `a1 = a2`!
          apply heq12
          apply singleton_ker_unique hk1 ha1_ne
          intro D1 hD1
          obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hD1
          have h := hv_orth D hD
          rw [hva, ha1_orth D hD] at h
          exact h.symm
        have ha1v_ind : LinIndep [a1, v] := by
          refine ⟨?_, fun hz => hv_ne0 hz, trivial⟩
          intro hin
          rcases hin with h0 | hv
          · exact ha1_ne h0
          · apply hv_nea1
            funext i
            have hi := congrFun hv i
            simp only [vadd, vzero] at hi
            cases x : a1 i <;> cases y : v i <;> simp_all
        obtain ⟨ext, hlen, hind, _⟩ := extend_basis [a1, v] ha1v_ind
        have hperm_ind : LinIndep (a1 :: v :: ext) := linIndep_append_comm ext [a1, v] hind
        have hperm_len : (a1 :: v :: ext).length = c := by
          simp only [List.length_cons]; rw [List.length_append] at hlen; simp at hlen; omega
        obtain ⟨Bdual, B, hBd_eq, hdual_sw⟩ := dual_basis_of_list (a1 :: v :: ext) hperm_len hperm_ind
        have hdual : ∀ i j : Fin c, vdot (B i) (Bdual j) = (i == j) := dual_symm hdual_sw
        let W' := W.map (map2 Bdual)
        have hW'_ind : LinIndep W' := colChange_linIndep hdual hW
        have hW'_clean : Clean c W' := colChange_clean hdual hclean
        have hp' := colChange B Bdual hdual W p
        let e0 : Vec c := eVec c ⟨0, by omega⟩
        let e1 : Vec c := eVec c ⟨1, by omega⟩
        let keep : List (Vec (c + c)) := [vappend e0 (vzero c), vappend e1 e0]
        have hBa1 : applyMat B a1 = e0 := by
          have h0 : Bdual ⟨0, by omega⟩ = a1 := hBd_eq ⟨0, by omega⟩
          rw [← h0]; exact applyMat_B_Bdual hdual ⟨0, by omega⟩
        have hBv : applyMat B v = e1 := by
          have h1 : Bdual ⟨1, by omega⟩ = v := hBd_eq ⟨1, by omega⟩
          rw [← h1]; exact applyMat_B_Bdual hdual ⟨1, by omega⟩
        have hkeep_orth : ∀ C' ∈ keep, ∀ D' ∈ W', vdot C' D' = false := by
          intro C' hC' D' hD'
          obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hD'
          simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hC'
          rcases hC' with rfl | rfl
          · have hCeq : vappend e0 (vzero c) = map2 B (vappend a1 (vzero c)) := by
              simp [map2, vfst_vappend, vsnd_vappend, hBa1, applyMat_zero]
            rw [hCeq, vdot_map2_dual hdual, vdot_split, vfst_vappend, vsnd_vappend,
                vdot_zero_left, Bool.xor_false, vdot_comm]
            exact ha1_orth D hD
          · have hCeq : vappend e1 e0 = map2 B (vappend v a1) := by
              simp [map2, vfst_vappend, vsnd_vappend, hBa1, hBv]
            rw [hCeq, vdot_map2_dual hdual, vdot_split, vfst_vappend, vsnd_vappend,
                vdot_comm v (vfst D), vdot_comm a1 (vsnd D), hv_orth D hD, Bool.xor_self]
        have hkeep_zero : ∀ C' ∈ keep, ∀ j : Fin c, 2 ≤ j.val → vfst C' j = false ∧ vsnd C' j = false := by
          intro C' hC' j hj
          have hne0 : j ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          have hne1 : j ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hC'
          rcases hC' with rfl | rfl
          · exact ⟨by simp [vfst_vappend, e0, eVec, beq_false_of_ne hne0], by simp [vsnd_vappend, vzero]⟩
          · exact ⟨by simp [vfst_vappend, e1, eVec, beq_false_of_ne hne1],
                   by simp [vsnd_vappend, e0, eVec, beq_false_of_ne hne0]⟩
        obtain ⟨r, hkr, pr⟩ := stepM_eq hP (c' := 2) (e := c - 2) (by omega)
          W' hW'_ind hW'_clean keep hkeep_orth hkeep_zero hp'
        have pr2 : Restriction.Program r (prectInputsWith K_A 2)
            (fun f => f = prectLin (vappend (eVec 2 ⟨0, by omega⟩) (vzero 2)) ∨
                      f = prectLin (vappend (eVec 2 ⟨1, by omega⟩) (eVec 2 ⟨0, by omega⟩))) := by
          apply Restriction.decode pr
          rintro f (rfl | rfl)
          · apply Restriction.Aff.base
            apply List.mem_map.mpr
            refine ⟨vappend e0 (vzero c), List.Mem.head _, ?_⟩
            congr 1; funext i
            match i with
            | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
              simp [vappend, vfst_vappend, vsnd_vappend, e0, eVec, vzero]
          · apply Restriction.Aff.base
            apply List.mem_map.mpr
            refine ⟨vappend e1 e0, List.Mem.tail _ (List.Mem.head _), ?_⟩
            congr 1; funext i
            match i with
            | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
              simp [vappend, vfst_vappend, vsnd_vappend, e0, e1, eVec]
        have h6 := hbase2 pr2
        omega

/-! #### Main Inductive Proof of Obuchi's Theorem G (parameterized by promise `P` and oracle `K_A`) -/

private theorem theorem_G_aux {P : M → Prop} (hP : BasisPoints P)
    (K_A : Family {X : M // P X}) (off : Nat)
    (hbase1 : ∀ {r : Nat}, Restriction.Program r (prectInputsWith K_A 1)
      (fun f => f = prectLin (vappend (eVec 1 ⟨0, by omega⟩) (vzero 1)) ∨
                f = prectLin (vappend (vzero 1) (eVec 1 ⟨0, by omega⟩))) → 3 + off ≤ r)
    (hbase2 : ∀ {r : Nat}, Restriction.Program r (prectInputsWith K_A 2)
      (fun f => f = prectLin (vappend (eVec 2 ⟨0, by omega⟩) (vzero 2)) ∨
                f = prectLin (vappend (eVec 2 ⟨1, by omega⟩) (eVec 2 ⟨0, by omega⟩))) → 5 + off ≤ r) :
    ∀ (lim c : Nat), c < lim → 1 ≤ c →
      ∀ (gap : Nat) (W : List (Vec (c + c))),
        LinIndep W → W.length + gap = c - 1 → Clean c W →
        ∀ {k : Nat}, Restriction.Program k (prectInputsWith K_A c) (prectOrth P c W) →
          3 * c + off - W.length ≤ k := by
  intro lim
  induction lim with
  | zero => intro c hlt; omega
  | succ lim ih_lim =>
    intro c hc_lt hc_pos gap
    induction gap with
    | zero =>
      intro W hW hgap hclean k p
      by_cases hc1 : c = 1
      · subst hc1
        have hW0 : W = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hW0
        have p1 : Restriction.Program k (prectInputsWith K_A 1)
            (fun f => f = prectLin (vappend (eVec 1 ⟨0, by omega⟩) (vzero 1)) ∨
                      f = prectLin (vappend (vzero 1) (eVec 1 ⟨0, by omega⟩))) := by
          apply Restriction.decode p
          rintro f (rfl | rfl)
          · exact .base _ ⟨vappend (eVec 1 ⟨0, by omega⟩) (vzero 1), by simp, rfl⟩
          · exact .base _ ⟨vappend (vzero 1) (eVec 1 ⟨0, by omega⟩), by simp, rfl⟩
        have h4 := hbase1 p1
        simp; omega
      · by_cases hr1 : HasRankOne c W
        · exact theorem_G_case_a hP (by omega) W hW (by omega) hclean hr1 p
            (fun c' hc' hc'1 W' hW' ht' hcl' {r} pr' =>
              ih_lim c' (by omega) hc'1 ((c' - 1) - W'.length) W' hW' (by omega) hcl' pr')
        · exact theorem_G_case_c hP (by omega) W hW (by omega) hclean hr1 hbase1 hbase2 p
    | succ gap ih_gap =>
      intro W hW hgap hclean k p
      have hc2 : 2 ≤ c := by omega
      by_cases hr1 : HasRankOne c W
      · exact theorem_G_case_a hP hc2 W hW (by omega) hclean hr1 p
          (fun c' hc' hc'1 W' hW' ht' hcl' {r} pr' =>
            ih_lim c' (by omega) hc'1 ((c' - 1) - W'.length) W' hW' (by omega) hcl' pr')
      · exact theorem_G_case_b hP hc2 W hW (by omega) hclean hr1 p
          (fun W' hW' hlen' hcl' {k'} p' => ih_gap W' hW' (by omega) hcl' p')

/-- **Generalized Theorem G with an arbitrary promised left-matrix domain `P` (containing
    `0` and the 4 elementary matrices) and arbitrary left-matrix oracle `K_A`:**
    Given base bounds `3 + off` for `c = 1` and `5 + off` for the `c = 2` staircase pair,
    every clean subspace `W` of dimension `t ≤ c - 1` requires `3c + off - t` AND gates. -/
theorem theorem_G_with {P : M → Prop} (hP : BasisPoints P)
    (K_A : Family {X : M // P X}) (off : Nat)
    (hbase1 : ∀ {r : Nat}, Restriction.Program r (prectInputsWith K_A 1)
      (fun f => f = prectLin (vappend (eVec 1 ⟨0, by omega⟩) (vzero 1)) ∨
                f = prectLin (vappend (vzero 1) (eVec 1 ⟨0, by omega⟩))) → 3 + off ≤ r)
    (hbase2 : ∀ {r : Nat}, Restriction.Program r (prectInputsWith K_A 2)
      (fun f => f = prectLin (vappend (eVec 2 ⟨0, by omega⟩) (vzero 2)) ∨
                f = prectLin (vappend (eVec 2 ⟨1, by omega⟩) (eVec 2 ⟨0, by omega⟩))) → 5 + off ≤ r)
    {c k : Nat} (hc : 1 ≤ c)
    (W : List (Vec (c + c))) (hW : LinIndep W) (ht : W.length ≤ c - 1) (hclean : Clean c W)
    (p : Restriction.Program k (prectInputsWith K_A c) (prectOrth P c W)) :
    3 * c + off - W.length ≤ k :=
  theorem_G_aux hP K_A off hbase1 hbase2 (c + 1) c (Nat.lt_succ_self c) hc ((c - 1) - W.length)
    W hW (by omega) hclean p

private theorem rectInputs_to_true {c k : Nat} {W : List (Vec (c + c))}
    (p : Restriction.Program k (rectInputs c) (rectOrth c W)) :
    Restriction.Program k (prectInputsWith (rawAPInputs (fun _ => True)) c) (prectOrth (fun _ => True) c W) := by
  let proj : PRectDom (fun _ => True) c → RectDom c := fun z => (z.1.val, z.2)
  have h1 := Restriction.programPull p proj (C := prectInputsWith (rawAPInputs (fun _ => True)) c) (by
    rintro f (rfl | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact .base _ (Or.inl ⟨fun x => x.val.a, Or.inl rfl, rfl⟩)
    · exact .base _ (Or.inl ⟨fun x => x.val.b, Or.inr (Or.inl rfl), rfl⟩)
    · exact .base _ (Or.inl ⟨fun x => x.val.c, Or.inr (Or.inr (Or.inl rfl)), rfl⟩)
    · exact .base _ (Or.inl ⟨fun x => x.val.d, Or.inr (Or.inr (Or.inr rfl)), rfl⟩)
    · exact .base _ (Or.inr (Or.inl ⟨j, rfl⟩))
    · exact .base _ (Or.inr (Or.inr ⟨j, rfl⟩)))
  exact Restriction.decode h1 (by rintro _ ⟨C, hC, rfl⟩; exact .base _ ⟨rectLin C, ⟨C, hC, rfl⟩, rfl⟩)

private theorem true_to_rectInputs {c k : Nat} {L : List (Vec (c + c))}
    (p : Restriction.Program k (prectInputsWith (rawAPInputs (fun _ => True)) c)
      (fun f => f ∈ L.map (prectLin (P := fun _ => True)))) :
    Restriction.Program k (rectInputs c) (fun f => f ∈ L.map rectLin) := by
  let lift : RectDom c → PRectDom (fun _ => True) c := fun z => (⟨z.1, trivial⟩, z.2)
  have h1 := Restriction.programPull p lift (C := rectInputs c) (by
    rintro f (⟨g, hg, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩)
    · rcases hg with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inl rfl)
      · exact .base _ (Or.inr (Or.inl rfl))
      · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))))
    · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))))))
  exact Restriction.decode h1 (by
    intro f hf
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hf
    exact .base _ ⟨prectLin C, List.mem_map.mpr ⟨C, hC, rfl⟩, rfl⟩)

/-- **Theorem G (Obuchi, 3 Dec 2026) — Pure-Kernel Lean 4 Formalization:**
    For every `c ≥ 1` and every clean subspace `W ⊆ F_2^(2×c)` of dimension `t ≤ c - 1`,
    computing all linear combinations of `X · Y` orthogonal to `W` requires at least
    `3c + 1 - t` unrestricted Boolean AND gates. -/
theorem theorem_G {c k : Nat} (hc : 1 ≤ c)
    (W : List (Vec (c + c))) (hW : LinIndep W) (ht : W.length ≤ c - 1) (hclean : Clean c W)
    (p : Restriction.Program k (rectInputs c) (rectOrth c W)) :
    3 * c + 1 - W.length ≤ k :=
  theorem_G_with (P := fun _ => True) ⟨trivial, trivial, trivial, trivial, trivial⟩
    (rawAPInputs (fun _ => True)) 1
    (fun {r} pr => by
      have p1 : Restriction.Program r (prectInputsWith (rawAPInputs (fun _ => True)) 1)
          (fun f => f ∈ [vappend (eVec 1 ⟨0, by omega⟩) (vzero 1),
                         vappend (vzero 1) (eVec 1 ⟨0, by omega⟩)].map (prectLin (P := fun _ => True))) := by
        apply Restriction.decode pr
        intro f hf
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
        exact .base _ hf
      have p2 := true_to_rectInputs p1
      exact base_c1 (Restriction.decode p2 (by rintro f (rfl | rfl) <;> exact .base _ (by simp))))
    (fun {r} pr => by
      have p1 : Restriction.Program r (prectInputsWith (rawAPInputs (fun _ => True)) 2)
          (fun f => f ∈ [vappend (eVec 2 ⟨0, by omega⟩) (vzero 2),
                         vappend (eVec 2 ⟨1, by omega⟩) (eVec 2 ⟨0, by omega⟩)].map (prectLin (P := fun _ => True))) := by
        apply Restriction.decode pr
        intro f hf
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
        exact .base _ hf
      have p2 := true_to_rectInputs p1
      exact base_subcase2 (Restriction.decode p2 (by rintro f (rfl | rfl) <;> exact .base _ (by simp))))
    hc W hW ht hclean (rectInputs_to_true p)

/-! ### 4. Exact Complexities and Self-Contained Corollaries -/

theorem prectLin_aff_outputs {P : M → Prop} {c : Nat} (C : Vec (c + c)) :
    Restriction.Aff (prectOutputs P c) (prectLin (P := P) C) := by
  have row_aff : ∀ {m : Nat} (a b : Signal (PRectDom P c)) (y0 y1 : PRectDom P c → Vec m)
      (u : Vec m)
      (hcol : ∀ j : Fin m, Restriction.Aff (prectOutputs P c)
        (fun z => xor (a z && y0 z j) (b z && y1 z j))),
      Restriction.Aff (prectOutputs P c)
        (fun z => xor (a z && vdot u (y0 z)) (b z && vdot u (y1 z))) := by
    intro m
    induction m with
    | zero =>
      intro a b y0 y1 u _
      have heq : (fun z => xor (a z && vdot u (y0 z)) (b z && vdot u (y1 z))) = fun _ => false := by
        funext z; simp [vdot]
      rw [heq]; exact .konst false
    | succ m ih =>
      intro a b y0 y1 u hcol
      have h1 := ih a b (fun z i => y0 z i.castSucc) (fun z i => y1 z i.castSucc)
        (fun i => u i.castSucc) (fun i => hcol i.castSucc)
      have h2 : Restriction.Aff (prectOutputs P c)
          (fun z => xor (a z && (u (Fin.last m) && y0 z (Fin.last m)))
                        (b z && (u (Fin.last m) && y1 z (Fin.last m)))) := by
        cases u (Fin.last m)
        · have heq : (fun z => xor (a z && (false && y0 z (Fin.last m)))
                                   (b z && (false && y1 z (Fin.last m)))) = fun _ => false := by
            funext z; simp
          rw [heq]; exact .konst false
        · simpa using hcol (Fin.last m)
      have heq : (fun z => xor (a z && vdot u (y0 z)) (b z && vdot u (y1 z))) =
          plus (fun z => xor (a z && vdot (fun i : Fin m => u i.castSucc) (fun i => y0 z i.castSucc))
                             (b z && vdot (fun i : Fin m => u i.castSucc) (fun i => y1 z i.castSucc)))
               (fun z => xor (a z && (u (Fin.last m) && y0 z (Fin.last m)))
                             (b z && (u (Fin.last m) && y1 z (Fin.last m)))) := by
        funext z
        simp only [plus, vdot]
        generalize a z = az; generalize b z = bz
        generalize vdot (fun i : Fin m => u i.castSucc) (fun i => y0 z i.castSucc) = p1
        generalize (u (Fin.last m) && y0 z (Fin.last m)) = p2
        generalize vdot (fun i : Fin m => u i.castSucc) (fun i => y1 z i.castSucc) = q1
        generalize (u (Fin.last m) && y1 z (Fin.last m)) = q2
        cases az <;> cases bz <;> cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> rfl
      rw [heq]
      exact .add h1 h2
  have hr0 := row_aff (fun z => z.1.val.a) (fun z => z.1.val.b) (fun z => z.2.1) (fun z => z.2.2)
    (vfst C) (fun j => .base _ (Or.inl ⟨j, rfl⟩))
  have hr1 := row_aff (fun z => z.1.val.c) (fun z => z.1.val.d) (fun z => z.2.1) (fun z => z.2.2)
    (vsnd C) (fun j => .base _ (Or.inr ⟨j, rfl⟩))
  exact .add hr0 hr1

theorem rectLin_aff_outputs {c : Nat} (C : Vec (c + c)) :
    Restriction.Aff (rectOutputs c) (rectLin C) := by
  have row_aff : ∀ {m : Nat} (a b : Signal (RectDom c)) (y0 y1 : RectDom c → Vec m)
      (u : Vec m)
      (hcol : ∀ j : Fin m, Restriction.Aff (rectOutputs c)
        (fun z => xor (a z && y0 z j) (b z && y1 z j))),
      Restriction.Aff (rectOutputs c)
        (fun z => xor (a z && vdot u (y0 z)) (b z && vdot u (y1 z))) := by
    intro m
    induction m with
    | zero =>
      intro a b y0 y1 u _
      have heq : (fun z => xor (a z && vdot u (y0 z)) (b z && vdot u (y1 z))) = fun _ => false := by
        funext z; simp [vdot]
      rw [heq]; exact .konst false
    | succ m ih =>
      intro a b y0 y1 u hcol
      have h1 := ih a b (fun z i => y0 z i.castSucc) (fun z i => y1 z i.castSucc)
        (fun i => u i.castSucc) (fun i => hcol i.castSucc)
      have h2 : Restriction.Aff (rectOutputs c)
          (fun z => xor (a z && (u (Fin.last m) && y0 z (Fin.last m)))
                        (b z && (u (Fin.last m) && y1 z (Fin.last m)))) := by
        cases u (Fin.last m)
        · have heq : (fun z => xor (a z && (false && y0 z (Fin.last m)))
                                   (b z && (false && y1 z (Fin.last m)))) = fun _ => false := by
            funext z; simp
          rw [heq]; exact .konst false
        · simpa using hcol (Fin.last m)
      have heq : (fun z => xor (a z && vdot u (y0 z)) (b z && vdot u (y1 z))) =
          plus (fun z => xor (a z && vdot (fun i : Fin m => u i.castSucc) (fun i => y0 z i.castSucc))
                             (b z && vdot (fun i : Fin m => u i.castSucc) (fun i => y1 z i.castSucc)))
               (fun z => xor (a z && (u (Fin.last m) && y0 z (Fin.last m)))
                             (b z && (u (Fin.last m) && y1 z (Fin.last m)))) := by
        funext z
        simp only [plus, vdot]
        generalize a z = az; generalize b z = bz
        generalize vdot (fun i : Fin m => u i.castSucc) (fun i => y0 z i.castSucc) = p1
        generalize (u (Fin.last m) && y0 z (Fin.last m)) = p2
        generalize vdot (fun i : Fin m => u i.castSucc) (fun i => y1 z i.castSucc) = q1
        generalize (u (Fin.last m) && y1 z (Fin.last m)) = q2
        cases az <;> cases bz <;> cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> rfl
      rw [heq]
      exact .add h1 h2
  have hr0 := row_aff (fun z => z.1.a) (fun z => z.1.b) (fun z => z.2.1) (fun z => z.2.2)
    (vfst C) (fun j => .base _ (Or.inl ⟨j, rfl⟩))
  have hr1 := row_aff (fun z => z.1.c) (fun z => z.1.d) (fun z => z.2.1) (fun z => z.2.2)
    (vsnd C) (fun j => .base _ (Or.inr ⟨j, rfl⟩))
  exact .add hr0 hr1

/-- **Lower bound for 2×2 by 2×c binary matrix multiplication:**
    For every `c ≥ 1`, any unrestricted XOR–AND circuit computing all `2c` entries
    of `X · Y` (`X : 2×2`, `Y : 2×c`) over `F_2` uses at least `3c + 1` AND gates. -/
theorem two_by_two_batch_lower {c k : Nat} (hc : 1 ≤ c)
    (p : Restriction.Program k (rectInputs c) (rectOutputs c)) : 3 * c + 1 ≤ k := by
  have p_orth : Restriction.Program k (rectInputs c) (rectOrth c []) := by
    apply Restriction.decode p
    rintro _ ⟨C, _, rfl⟩
    exact rectLin_aff_outputs C
  have hclean : Clean c [] := by
    intro ψ hψ ⟨h1, _⟩
    have hz : vappend ψ (vzero c) = vzero (c + c) := h1
    exact vappend_ne_zero_left hψ (vzero c) hz
  have hlb := theorem_G hc [] trivial (by simp) hclean p_orth
  simpa using hlb

/-- **Matching upper bound for 2×2 by 2×c binary matrix multiplication:**
    For every `c`, `3c + 1` AND gates suffice to compute all `2c` entries of `X · Y`. -/
theorem two_by_two_batch_upper (c : Nat) :
    Restriction.Program (3 * c + 1) (rectInputs c) (rectOutputs c) := by
  let cols : List (ShareUpper.Column (RectDom c)) :=
    (List.finRange c).map (fun j =>
      ⟨fun z => z.1.b, fun z => z.1.c, fun z => z.2.1 j, fun z => z.2.2 j⟩)
  have hlen : cols.length = c := by simp [cols]
  have hp := ShareUpper.batch (K := rectInputs c)
    (a := fun z : RectDom c => z.1.a) (d := fun z : RectDom c => z.1.d)
    (.base _ (Or.inl rfl))
    (.base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    cols
    (fun w hw => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
      exact ⟨.base _ (Or.inr (Or.inl rfl)),
             .base _ (Or.inr (Or.inr (Or.inl rfl))),
             .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))))),
             .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩)))))⟩)
  rw [hlen] at hp
  apply Restriction.decode hp
  rintro f (⟨j, rfl⟩ | ⟨j, rfl⟩)
  · exact .base _ ⟨(⟨fun z => z.1.b, fun z => z.1.c, fun z => z.2.1 j, fun z => z.2.2 j⟩ :
        ShareUpper.Column (RectDom c)),
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, Or.inl rfl⟩
  · exact .base _ ⟨(⟨fun z => z.1.b, fun z => z.1.c, fun z => z.2.1 j, fun z => z.2.2 j⟩ :
        ShareUpper.Column (RectDom c)),
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, Or.inr rfl⟩

/-! #### Exact `6s + 1` complexity for diagonal-product-sharing batches (all `s ≥ 1`) -/

/-- Promised domain of `s ≥ 1` binary 2×2 matrix products `(A_0 B_0, ..., A_{s-1} B_{s-1})`
    where all left matrices share the single bit `(A_i)_{11} ∧ (A_i)_{22}`, while their
    entries may otherwise differ arbitrarily. -/
structure DiagProdBatchDom (s : Nat) (hs : 1 ≤ s) where
  A : Fin s → M
  B : Fin s → M
  shared : ∀ i : Fin s, ((A i).a && (A i).d) = ((A ⟨0, hs⟩).a && (A ⟨0, hs⟩).d)

def diagProdBatchInputs (s : Nat) (hs : 1 ≤ s) : Family (DiagProdBatchDom s hs) := fun f =>
  (∃ i : Fin s, MatrixLower.ports (fun z => z.A i) f) ∨
  (∃ i : Fin s, MatrixLower.ports (fun z => z.B i) f)

def diagProdBatchOutputs (s : Nat) (hs : 1 ≤ s) : Family (DiagProdBatchDom s hs) := fun f =>
  ∃ i : Fin s, MatrixLower.ports (fun z => multiply (z.A i) (z.B i)) f

/-- **Exact lower bound `6s + 1` for diagonal-product-sharing batches (all `s ≥ 1`):**
    Specializing all `A_i = X` embeds `2×2` by `2×(2s)` multiplication into the promised
    domain, yielding `6s + 1 ≤ k` self-contained inside Lean's kernel. -/
theorem diag_product_batch_lower {s k : Nat} (hs : 1 ≤ s)
    (p : Restriction.Program k (diagProdBatchInputs s hs) (diagProdBatchOutputs s hs)) :
    6 * s + 1 ≤ k := by
  let embed : RectDom (2 * s) → DiagProdBatchDom s hs := fun z =>
    { A := fun _ => z.1
      B := fun i => ⟨z.2.1 ⟨2 * i.val, by omega⟩, z.2.1 ⟨2 * i.val + 1, by omega⟩,
                     z.2.2 ⟨2 * i.val, by omega⟩, z.2.2 ⟨2 * i.val + 1, by omega⟩⟩
      shared := fun _ => rfl }
  have hp_pull : Restriction.Program k (rectInputs (2 * s))
      (Restriction.image embed (diagProdBatchOutputs s hs)) := by
    apply Restriction.programPull p embed
    rintro f (⟨i, hf⟩ | ⟨i, hf⟩)
    · rcases hf with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inl rfl)
      · exact .base _ (Or.inr (Or.inl rfl))
      · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rcases hf with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨2 * i.val, by omega⟩, rfl⟩)))))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨2 * i.val + 1, by omega⟩, rfl⟩)))))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨2 * i.val, by omega⟩, rfl⟩)))))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨2 * i.val + 1, by omega⟩, rfl⟩)))))
  have hp_rect : Restriction.Program k (rectInputs (2 * s)) (rectOutputs (2 * s)) := by
    apply Restriction.decode hp_pull
    rintro f (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · let idx : Fin s := ⟨j.val / 2, by omega⟩
      by_cases heven : j.val % 2 = 0
      · have hj : (⟨2 * idx.val, by omega⟩ : Fin (2 * s)) = j := Fin.ext (by simp [idx]; omega)
        refine .base _ ⟨fun z => (multiply (z.A idx) (z.B idx)).a, ⟨idx, Or.inl rfl⟩, ?_⟩
        funext z; simp [Restriction.pull, embed, multiply, Matrix.dot, hj]
      · have hj : (⟨2 * idx.val + 1, by omega⟩ : Fin (2 * s)) = j := Fin.ext (by simp [idx]; omega)
        refine .base _ ⟨fun z => (multiply (z.A idx) (z.B idx)).b, ⟨idx, Or.inr (Or.inl rfl)⟩, ?_⟩
        funext z; simp [Restriction.pull, embed, multiply, Matrix.dot, hj]
    · let idx : Fin s := ⟨j.val / 2, by omega⟩
      by_cases heven : j.val % 2 = 0
      · have hj : (⟨2 * idx.val, by omega⟩ : Fin (2 * s)) = j := Fin.ext (by simp [idx]; omega)
        refine .base _ ⟨fun z => (multiply (z.A idx) (z.B idx)).c, ⟨idx, Or.inr (Or.inr (Or.inl rfl))⟩, ?_⟩
        funext z; simp [Restriction.pull, embed, multiply, Matrix.dot, hj]
      · have hj : (⟨2 * idx.val + 1, by omega⟩ : Fin (2 * s)) = j := Fin.ext (by simp [idx]; omega)
        refine .base _ ⟨fun z => (multiply (z.A idx) (z.B idx)).d, ⟨idx, Or.inr (Or.inr (Or.inr rfl))⟩, ?_⟩
        funext z; simp [Restriction.pull, embed, multiply, Matrix.dot, hj]
  have hlb := two_by_two_batch_lower (c := 2 * s) (by omega) hp_rect
  omega

/-- **Matching upper bound `6s + 1` for diagonal-product-sharing batches (all `s ≥ 1`):**
    Directly instantiating `ShareUpper.batch_equal_products` on `DiagProdBatchDom s hs`
    gives an exact `6s + 1`-gate circuit matching `diag_product_batch_lower`. -/
theorem diag_product_batch_upper (s : Nat) (hs : 1 ≤ s) :
    Restriction.Program (6 * s + 1) (diagProdBatchInputs s hs) (diagProdBatchOutputs s hs) := by
  let col0 (i : Fin s) : ShareUpper.VariableColumn (DiagProdBatchDom s hs) :=
    { b := fun z => (z.A i).b, c := fun z => (z.A i).c,
      u := fun z => (z.B i).a, v := fun z => (z.B i).c,
      a := fun z => (z.A i).a, d := fun z => (z.A i).d }
  let col1 (i : Fin s) : ShareUpper.VariableColumn (DiagProdBatchDom s hs) :=
    { b := fun z => (z.A i).b, c := fun z => (z.A i).c,
      u := fun z => (z.B i).b, v := fun z => (z.B i).d,
      a := fun z => (z.A i).a, d := fun z => (z.A i).d }
  let cols : List (ShareUpper.VariableColumn (DiagProdBatchDom s hs)) :=
    (List.finRange s).flatMap (fun i => [col0 i, col1 i])
  have hlen : cols.length = 2 * s := by
    have h1 := flatMap_pair_length col0 col1 (List.finRange s)
    simpa [cols] using h1
  have hp := ShareUpper.batch_equal_products
    (K := diagProdBatchInputs s hs)
    (refA := fun z => (z.A ⟨0, hs⟩).a)
    (refD := fun z => (z.A ⟨0, hs⟩).d)
    (.base _ (Or.inl ⟨⟨0, hs⟩, Or.inl rfl⟩))
    (.base _ (Or.inl ⟨⟨0, hs⟩, Or.inr (Or.inr (Or.inr rfl))⟩))
    cols
    (fun w hw => by
      obtain ⟨i, _, hwi⟩ := List.mem_flatMap.mp hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwi
      rcases hwi with rfl | rfl
      · exact ⟨.base _ (Or.inl ⟨i, Or.inl rfl⟩),
               .base _ (Or.inl ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩),
               .base _ (Or.inl ⟨i, Or.inr (Or.inl rfl)⟩),
               .base _ (Or.inl ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩),
               .base _ (Or.inr ⟨i, Or.inl rfl⟩),
               .base _ (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)⟩
      · exact ⟨.base _ (Or.inl ⟨i, Or.inl rfl⟩),
               .base _ (Or.inl ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩),
               .base _ (Or.inl ⟨i, Or.inr (Or.inl rfl)⟩),
               .base _ (Or.inl ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩),
               .base _ (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩),
               .base _ (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩)⟩)
    (fun w hw z => by
      obtain ⟨i, _, hwi⟩ := List.mem_flatMap.mp hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwi
      rcases hwi with rfl | rfl <;> exact z.shared i)
  have hmul : 3 * cols.length + 1 = 6 * s + 1 := by omega
  rw [hmul] at hp
  apply Restriction.decode hp
  rintro f ⟨i, hf⟩
  rcases hf with rfl | rfl | rfl | rfl
  · exact .base _ ⟨col0 i, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.Mem.head _⟩, Or.inl rfl⟩
  · exact .base _ ⟨col1 i, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.Mem.tail _ (List.Mem.head _)⟩, Or.inl rfl⟩
  · exact .base _ ⟨col0 i, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.Mem.head _⟩, Or.inr rfl⟩
  · exact .base _ ⟨col1 i, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.Mem.tail _ (List.Mem.head _)⟩, Or.inr rfl⟩

/-! #### Universal lower bound `13` for ALL 67 linear difference spaces -/

private theorem linComb_zero_bits (gens : List M) :
    ShareUpperAll.linComb gens (fun _ => false) = Matrix.zero := by
  induction gens with
  | nil => rfl
  | cons g gs ih =>
    simp only [ShareUpperAll.linComb, ShareUpperAll.scaleM, Bool.false_and]
    rw [ih]
    rfl

private theorem linearSum_zero_right (x : M) :
    MatrixLower.linearSum x Matrix.zero = x := by
  rcases x with ⟨a, b, c, d⟩
  simp [MatrixLower.linearSum, Matrix.zero]

/-- **Universal lower bound `13` for ALL 67 linear difference spaces `L ⊆ M_2(F_2)`:**
    For EVERY generator list `gens : List M`, any unrestricted XOR–AND circuit computing
    `(AB, A'C)` with `A' = A ⊕ ∑_i t_i · gens_i` requires at least `13` AND gates.
    Together with `ShareUpperAll.all_34_spaces_upper`, this settles the exact unrestricted
    complexity `13` for all 34 off-diagonal-conjugate subspaces inside Lean's kernel. -/
theorem all_67_spaces_lower (gens : List M) {k : Nat}
    (p : Restriction.Program k (ShareUpperAll.diffInputs gens) (ShareUpperAll.diffOutputs gens)) :
    13 ≤ k := by
  let embed : RectDom 4 → ShareUpperAll.DiffInstance gens := fun z =>
    { a := z.1
      b := ⟨z.2.1 ⟨0, by omega⟩, z.2.1 ⟨1, by omega⟩, z.2.2 ⟨0, by omega⟩, z.2.2 ⟨1, by omega⟩⟩
      c := ⟨z.2.1 ⟨2, by omega⟩, z.2.1 ⟨3, by omega⟩, z.2.2 ⟨2, by omega⟩, z.2.2 ⟨3, by omega⟩⟩
      t := fun _ => false }
  have hp_pull : Restriction.Program k (rectInputs 4)
      (Restriction.image embed (ShareUpperAll.diffOutputs gens)) := by
    apply Restriction.programPull p embed
    rintro f (hf | hf | hf | ⟨i, rfl⟩)
    · rcases hf with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inl rfl)
      · exact .base _ (Or.inr (Or.inl rfl))
      · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rcases hf with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨0, by omega⟩, rfl⟩)))))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨1, by omega⟩, rfl⟩)))))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨0, by omega⟩, rfl⟩)))))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨1, by omega⟩, rfl⟩)))))
    · rcases hf with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨2, by omega⟩, rfl⟩)))))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨3, by omega⟩, rfl⟩)))))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨2, by omega⟩, rfl⟩)))))
      · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨3, by omega⟩, rfl⟩)))))
    · exact .konst false
  have hp_rect : Restriction.Program k (rectInputs 4) (rectOutputs 4) := by
    apply Restriction.decode hp_pull
    have hpert : ∀ z : RectDom 4, ShareUpperAll.perturbed (embed z) = z.1 := by
      intro z
      simp only [ShareUpperAll.perturbed, embed, linComb_zero_bits, linearSum_zero_right]
    rintro f (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · match j with
      | ⟨0, _⟩ => exact .base _ ⟨_, Or.inl (Or.inl rfl), rfl⟩
      | ⟨1, _⟩ => exact .base _ ⟨_, Or.inl (Or.inr (Or.inl rfl)), rfl⟩
      | ⟨2, _⟩ =>
        refine .base _ ⟨_, Or.inr (Or.inl rfl), ?_⟩
        funext z; simp only [Restriction.pull, hpert]; simp [embed, multiply, Matrix.dot]
      | ⟨3, _⟩ =>
        refine .base _ ⟨_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        funext z; simp only [Restriction.pull, hpert]; simp [embed, multiply, Matrix.dot]
    · match j with
      | ⟨0, _⟩ => exact .base _ ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
      | ⟨1, _⟩ => exact .base _ ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
      | ⟨2, _⟩ =>
        refine .base _ ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
        funext z; simp only [Restriction.pull, hpert]; simp [embed, multiply, Matrix.dot]
      | ⟨3, _⟩ =>
        refine .base _ ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
        funext z; simp only [Restriction.pull, hpert]; simp [embed, multiply, Matrix.dot]
  exact two_by_two_batch_lower (c := 4) (by omega) hp_rect

#print axioms theorem_G
#print axioms two_by_two_batch_lower
#print axioms two_by_two_batch_upper
#print axioms diag_product_batch_lower
#print axioms diag_product_batch_upper
#print axioms all_67_spaces_lower

end BeyondStrassen.TwoByTwoBatchLower
