import TwoByTwoBatchLower

/-! Pure-kernel Lean 4 formalization of the Exact Full-Oracle Rectangular Theorem
    and Nonlinear Zero-Diagonal Promise Theorems:

    1. `zero_diag_oracle_rect_lower`: Even restricted to the 12-matrix nonlinear promise
       domain `a ∧ d = false` AND given an arbitrary Boolean oracle of ALL entries of `A`,
       computing `A · Y` (2×2 by 2×c) requires at least `3c` unrestricted AND gates for all `c ≥ 1`.
    2. `full_oracle_batch_lower` & `full_oracle_batch_upper`: Exact unrestricted complexity
         `MC(⟨2, 2, c⟩ | oracle(A)) = 3c`   for all `c ≥ 1`.
    3. `full_oracle_single_exact`: Exact unrestricted complexity
         `MC(AB | oracle(A)) = 6`
       (even an arbitrary 65,536-function oracle of `A` saves at most one AND gate).
    4. `zero_diag_batch_lower` & `zero_diag_batch_upper`: Exact unrestricted complexity
         `MC(A₁ B₁, …, Aₛ Bₛ | (Aᵢ)₁₁ (Aᵢ)₂₂ = 0) = 6s`   for all `s ≥ 1`
       on the nonlinear promise domain of cardinality `12^s`.
    5. `promise_192_upper`, `promise_192_lower_12`, `count_12_zero_diag`, `count_192_pairs`:
       13 AND gates suffice on the 192/256 (75%) pair promise domain `{(A, A') : a d = 0}`
       (contrast with the full-marginal 160/256 domain `{(A, A') : a d = a' d'}`).

    Zero search, zero `sorry`, zero `native_decide`: pure algebra over `Restriction.Program`. -/
namespace BeyondStrassen.FullOracleBatchLower
open BeyondStrassen.Restriction
open BeyondStrassen.Matrix
open BeyondStrassen.TwoByTwoBatchLower

/-! ### 1. Generic small-circuit helpers -/

private theorem padGate {X : Type} {k : Nat} {B T : Family X} (p : Program k B T) :
    Program (k + 1) B T :=
  Program.gate (.konst false) (.konst false)
    (decode (programPull p id (fun f hf => .base f (Or.inl hf)))
      (fun f hf => .base f ⟨f, hf, rfl⟩))

private theorem padTo {X : Type} {k m : Nat} (h : k ≤ m) {B T : Family X} (p : Program k B T) :
    Program m B T := by
  induction m with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero h
    subst hk; exact p
  | succ m ih =>
    by_cases hkm : k ≤ m
    · exact padGate (ih hkm)
    · have hk : k = m + 1 := by omega
      subst hk; exact p

private theorem decodeWithInputs {X : Type} {k : Nat} {B C T : Family X}
    (h : Program k B C) (d : ∀ f, T f → Aff (fun g => B g ∨ C g) f) : Program k B T := by
  induction h with
  | done dec =>
    refine .done (fun f hf => affPull (i := id) ?_ (d f hf))
    intro g hg
    rcases hg with hg | hg
    · exact .base g hg
    · exact dec g hg
  | gate hu hv _ ih =>
    apply Program.gate hu hv
    apply ih
    intro f hf
    refine affPull (i := id) ?_ (d f hf)
    intro g hg
    rcases hg with hg | hg
    · exact .base g (Or.inl (Or.inl hg))
    · exact .base g (Or.inr hg)

private theorem aff_addWire_swap {X : Type} {B : Family X} {w g : Signal X}
    (hg : Aff (addWire B w) g) (hnot : ¬ Aff B g) :
    ∀ f, Aff (addWire B w) f → Aff (addWire B g) f := by
  obtain ⟨c, b, hb, heq⟩ := lastCoefficient hg
  cases c with
  | false =>
    have hgb : g = b := by funext x; simpa [plus, scale] using congrFun heq x
    exact False.elim (hnot (hgb ▸ hb))
  | true =>
    have hw : w = plus b g := by
      funext x
      have hx := congrFun heq x
      simp only [plus, scale, Bool.true_and] at hx ⊢
      rw [hx]
      cases b x <;> cases w x <;> rfl
    intro f hf
    apply affPull (i := id) (C := addWire B g) _ hf
    rintro u (hu | rfl)
    · exact .base u (Or.inl hu)
    · rw [hw]
      exact .add (weaken hb) (.base g (Or.inr rfl))

private theorem zero_kill_two_gate_lower {X Y : Type} {C0 : Family X} {C0' : Family Y}
    {o2 o1 : Signal X} (ρ : Y → X)
    (hC0 : ∀ f, C0 f → Aff C0' (pull ρ f))
    (ho2_not : ¬ Aff C0 o2)
    (ho2_zero : pull ρ o2 = fun _ => false)
    (ho1_hard : ¬ Program 1 C0' (fun f => f = pull ρ o1))
    (p : Program 2 C0 (fun f => f = o2 ∨ f = o1)) : False := by
  cases p with
  | @gate _ _ _ u1 v1 hu1 hv1 tail1 =>
    cases tail1 with
    | @gate _ _ _ u2 v2 hu2 hv2 tail0 =>
      cases tail0 with
      | done dec =>
        obtain ⟨c2, b2, hb2, heq2⟩ := lastCoefficient (dec o2 (Or.inl rfl))
        obtain ⟨c1, b1, hb1, heq1⟩ := lastCoefficient (dec o1 (Or.inr rfl))
        cases c1 with
        | false =>
          have ho1 : o1 = b1 := by funext x; simpa [plus, scale] using congrFun heq1 x
          have p1 : Program 1 C0 (fun f => f = o1) :=
            Program.gate hu1 hv1 (Program.done (fun f hf => hf ▸ ho1 ▸ hb1))
          apply ho1_hard
          exact decode (programPull p1 ρ hC0) (fun f hf => hf ▸ .base _ ⟨o1, rfl, rfl⟩)
        | true =>
          cases c2 with
          | true =>
            have hsum : plus o1 o2 = plus b1 b2 := by
              funext x
              have h1 := congrFun heq1 x
              have h2 := congrFun heq2 x
              simp only [plus, scale, Bool.true_and] at h1 h2 ⊢
              rw [h1, h2]
              cases b1 x <;> cases b2 x <;> cases mul u2 v2 x <;> rfl
            have p1 : Program 1 C0 (fun f => f = plus o1 o2) :=
              Program.gate hu1 hv1 (Program.done (fun f hf => hf ▸ hsum ▸ .add hb1 hb2))
            have hpull_sum : pull ρ (plus o1 o2) = pull ρ o1 := by
              funext y
              change xor (o1 (ρ y)) (o2 (ρ y)) = o1 (ρ y)
              have hz := congrFun ho2_zero y
              change o2 (ρ y) = false at hz
              rw [hz, Bool.xor_false]
            apply ho1_hard
            exact decode (programPull p1 ρ hC0)
              (fun f hf => hf ▸ hpull_sum ▸ .base _ ⟨plus o1 o2, rfl, rfl⟩)
          | false =>
            have ho2 : o2 = b2 := by funext x; simpa [plus, scale] using congrFun heq2 x
            have hswap := aff_addWire_swap (ho2 ▸ hb2) ho2_not
            have mapSwap : ∀ f, addWire C0 o2 f → Aff C0' (pull ρ f) := by
              rintro f (hf | rfl)
              · exact hC0 f hf
              · rw [ho2_zero]; exact .konst false
            have hu2' : Aff C0' (pull ρ u2) := affPull mapSwap (hswap u2 hu2)
            have hv2' : Aff C0' (pull ρ v2) := affPull mapSwap (hswap v2 hv2)
            have hb1' : Aff C0' (pull ρ b1) := affPull mapSwap (hswap b1 hb1)
            apply ho1_hard
            apply Program.gate hu2' hv2'
            apply Program.done
            rintro f rfl
            have ho1' : pull ρ o1 = plus (pull ρ b1) (mul (pull ρ u2) (pull ρ v2)) := by
              funext y
              have h1 := congrFun heq1 (ρ y)
              simpa [pull, plus, scale, mul] using h1
            rw [ho1']
            exact .add (weaken hb1') (.base _ (Or.inr rfl))

/-! ### 2. Single-AND obstruction over an arbitrary public oracle -/

private def oracle2Inputs (U : Type) : Family (U × Bool × Bool) := fun f =>
  (∃ φ : U → Bool, f = fun z => φ z.1) ∨
  f = (fun z => z.2.1) ∨
  f = (fun z => z.2.2)

private theorem oracle2_aff_form {U : Type} {f : Signal (U × Bool × Bool)}
    (hf : Aff (oracle2Inputs U) f) :
    ∃ (φ : U → Bool) (α β : Bool), f = fun z => xor (φ z.1) (xor (α && z.2.1) (β && z.2.2)) := by
  induction hf with
  | base g hg =>
    rcases hg with ⟨φ, rfl⟩ | rfl | rfl
    · exact ⟨φ, false, false, funext (fun _ => by simp)⟩
    · exact ⟨fun _ => false, true, false, funext (fun _ => by simp)⟩
    · exact ⟨fun _ => false, false, true, funext (fun _ => by simp)⟩
  | konst c =>
    exact ⟨fun _ => c, false, false, funext (fun _ => by simp)⟩
  | add _ _ ih jh =>
    obtain ⟨φ1, α1, β1, rfl⟩ := ih
    obtain ⟨φ2, α2, β2, rfl⟩ := jh
    refine ⟨fun u => xor (φ1 u) (φ2 u), xor α1 α2, xor β1 β2, funext (fun ⟨u, x, y⟩ => ?_)⟩
    simp only [plus]
    cases φ1 u <;> cases φ2 u <;> cases α1 <;> cases α2 <;> cases β1 <;> cases β2 <;>
      cases x <;> cases y <;> rfl

/-- Over an arbitrary public oracle `U`, `p(u) x ⊕ q(u) y` cannot be computed with 1 AND gate
    whenever `(p, q)` attains `(false, false)`, `(true, false)`, and `(false, true)`. -/
private theorem two_var_oracle_not_one {U : Type} (p q : U → Bool)
    (u0 u1 u2 : U)
    (h0 : p u0 = false ∧ q u0 = false)
    (h1 : p u1 = true ∧ q u1 = false)
    (h2 : p u2 = false ∧ q u2 = true)
    (prog : Program 1 (oracle2Inputs U)
      (fun f => f = fun z : U × Bool × Bool => xor (p z.1 && z.2.1) (q z.1 && z.2.2))) : False := by
  cases prog with
  | @gate _ _ _ f1 f2 hf1 hf2 tail =>
    cases tail with
    | done dec =>
      obtain ⟨c, L, hL, heq⟩ := lastCoefficient (dec _ rfl)
      obtain ⟨φ1, α1, β1, rfl⟩ := oracle2_aff_form hf1
      obtain ⟨φ2, α2, β2, rfl⟩ := oracle2_aff_form hf2
      obtain ⟨ψ, γ1, γ2, rfl⟩ := oracle2_aff_form hL
      have ev (u : U) (x y : Bool) := congrFun heq (u, x, y)
      simp only [plus, scale, mul] at ev
      -- Mixed x*y derivative at u0:
      have hxy : xor (c && (α1 && β2)) (c && (α2 && β1)) = false := by
        have e00 := ev u0 false false
        have e10 := ev u0 true false
        have e01 := ev u0 false true
        have e11 := ev u0 true true
        have h := congrArg (fun b => b) (show xor (xor (xor (p u0 && false) (q u0 && false))
                                                       (xor (p u0 && true) (q u0 && false)))
                                                  (xor (xor (p u0 && false) (q u0 && true))
                                                       (xor (p u0 && true) (q u0 && true))) = false by
          cases p u0 <;> cases q u0 <;> rfl)
        rw [e00, e10, e01, e11] at h
        generalize ψ u0 = s at h
        generalize φ1 u0 = a1 at h
        generalize φ2 u0 = a2 at h
        cases c <;> cases α1 <;> cases α2 <;> cases β1 <;> cases β2 <;>
          cases γ1 <;> cases γ2 <;> cases s <;> cases a1 <;> cases a2 <;>
          first | exact h | cases h
      -- x-coefficient identity for any u:
      have hx_coeff : ∀ u, p u = xor γ1 (c && xor (xor (α1 && φ2 u) (α2 && φ1 u)) (α1 && α2)) := by
        intro u
        have e00 := ev u false false
        have e10 := ev u true false
        have h : p u = xor (xor (p u && false) (q u && false)) (xor (p u && true) (q u && false)) := by
          cases p u <;> cases q u <;> rfl
        rw [h, e00, e10]
        generalize ψ u = s; generalize φ1 u = a1; generalize φ2 u = a2
        cases c <;> cases α1 <;> cases α2 <;> cases β1 <;> cases β2 <;>
          cases γ1 <;> cases γ2 <;> cases s <;> cases a1 <;> cases a2 <;> rfl
      -- y-coefficient identity for any u:
      have hy_coeff : ∀ u, q u = xor γ2 (c && xor (xor (β1 && φ2 u) (β2 && φ1 u)) (β1 && β2)) := by
        intro u
        have e00 := ev u false false
        have e01 := ev u false true
        have h : q u = xor (xor (p u && false) (q u && false)) (xor (p u && false) (q u && true)) := by
          cases p u <;> cases q u <;> rfl
        rw [h, e00, e01]
        generalize ψ u = s; generalize φ1 u = a1; generalize φ2 u = a2
        cases c <;> cases α1 <;> cases α2 <;> cases β1 <;> cases β2 <;>
          cases γ1 <;> cases γ2 <;> cases s <;> cases a1 <;> cases a2 <;> rfl
      have hp0 := hx_coeff u0; rw [h0.1] at hp0
      have hp1 := hx_coeff u1; rw [h1.1] at hp1
      have hq0 := hy_coeff u0; rw [h0.2] at hq0
      have hq1 := hy_coeff u1; rw [h1.2] at hq1
      have hq2 := hy_coeff u2; rw [h2.2] at hq2
      generalize φ1 u0 = a0 at hp0 hq0
      generalize φ2 u0 = b0 at hp0 hq0
      generalize φ1 u1 = a1 at hp1 hq1
      generalize φ2 u1 = b1 at hp1 hq1
      generalize φ1 u2 = a2 at hq2
      generalize φ2 u2 = b2 at hq2
      cases c with
      | false =>
        simp only [Bool.false_and, Bool.xor_false] at hp0 hp1
        rw [← hp0] at hp1; cases hp1
      | true =>
        simp only [Bool.true_and] at hxy hp0 hp1 hq0 hq1 hq2
        cases α1 <;> cases α2 <;> cases β1 <;> cases β2
        all_goals simp only [Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_false] at hxy hp0 hp1 hq0 hq1 hq2
        all_goals first
          | (exact Bool.noConfusion hxy)
          | (rw [← hp0] at hp1; exact Bool.noConfusion hp1)
          | (rw [← hq0] at hq2; exact Bool.noConfusion hq2)
          | (revert hp0 hp1 hq0 hq1; clear hxy hq2 hx_coeff hy_coeff ev dec heq hf1 hf2 hL h0 h1 h2;
             generalize γ1 = g1; generalize γ2 = g2;
             cases g1 <;> cases g2 <;> cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> decide)

/-- Over a public oracle `U` with `b(u)` nonconstant, `b(u) && x` is not affine in `oracle2Inputs U`. -/
private theorem single_mul_not_aff {U : Type} (b : U → Bool) (u0 u1 : U)
    (h0 : b u0 = false) (h1 : b u1 = true) :
    ¬ Aff (oracle2Inputs U) (fun z : U × Bool × Bool => b z.1 && z.2.1) := by
  intro hf
  obtain ⟨φ, α, β, heq⟩ := oracle2_aff_form hf
  have e00 := congrFun heq (u0, false, false)
  have e01 := congrFun heq (u0, true, false)
  have e10 := congrFun heq (u1, false, false)
  have e11 := congrFun heq (u1, true, false)
  simp only [h0, h1, Bool.false_and, Bool.true_and, Bool.and_false, Bool.xor_false] at e00 e01 e10 e11
  revert e00 e01 e10 e11
  generalize φ u0 = s0; generalize φ u1 = s1
  cases s0 <;> cases s1 <;> cases α <;> decide

/-! ### 3. Base Case 1: `c = 1` with `ad = 0` and full oracle requires `≥ 3` AND gates -/

def zeroDiagPred (X : M) : Prop := (X.a && X.d) = false

abbrev ZeroDiagM := {X : M // zeroDiagPred X}

theorem zeroDiag_basisPoints : BasisPoints zeroDiagPred :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def fullPOracle (P : M → Prop) : Family {X : M // P X} := fun _ => True

private theorem base_c1_zeroDiag_oracle {k : Nat}
    (p : Program k (prectInputsWith (fullPOracle zeroDiagPred) 1)
      (fun f => f = prectLin (vappend (eVec 1 ⟨0, by omega⟩) (vzero 1)) ∨
                f = prectLin (vappend (vzero 1) (eVec 1 ⟨0, by omega⟩)))) : 3 ≤ k := by
  apply Classical.byContradiction
  intro hlt
  have p2 : Program 2 (prectInputsWith (fullPOracle zeroDiagPred) 1)
      (fun f => f = prectLin (vappend (eVec 1 ⟨0, by omega⟩) (vzero 1)) ∨
                f = prectLin (vappend (vzero 1) (eVec 1 ⟨0, by omega⟩))) :=
    padTo (by omega) p
  let o1 := prectLin (P := zeroDiagPred) (vappend (eVec 1 ⟨0, by omega⟩) (vzero 1))
  let o2 := prectLin (P := zeroDiagPred) (vappend (vzero 1) (eVec 1 ⟨0, by omega⟩))
  obtain ⟨C_pre, w, p_pre, hdec⟩ := lastCut p2
  obtain ⟨c1, b1, hb1, heq1⟩ := hdec o1 (Or.inl rfl)
  obtain ⟨c2, b2, hb2, heq2⟩ := hdec o2 (Or.inr rfl)
  let chart : ZeroDiagM × Bool × Bool → PRectDom zeroDiagPred 1 :=
    fun z => (z.1, fun _ => z.2.1, fun _ => z.2.2)
  have hchart : ∀ f, prectInputsWith (fullPOracle zeroDiagPred) 1 f →
      Aff (oracle2Inputs ZeroDiagM) (pull chart f) := by
    rintro f (⟨g, _, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact .base _ (Or.inl ⟨g, rfl⟩)
    · exact .base _ (Or.inr (Or.inl rfl))
    · exact .base _ (Or.inr (Or.inr rfl))
  have ho1 : ∀ z, o1 (chart z) = xor (z.1.val.a && z.2.1) (z.1.val.b && z.2.2) := fun z => by
    simp [o1, prectLin, rectLin, chart, vfst_vappend, vsnd_vappend, vdot_eVec, vdot_zero_left]
  have ho2 : ∀ z, o2 (chart z) = xor (z.1.val.c && z.2.1) (z.1.val.d && z.2.2) := fun z => by
    simp [o2, prectLin, rectLin, chart, vfst_vappend, vsnd_vappend, vdot_eVec, vdot_zero_left]
  cases c1 with
  | false =>
    have h1 : o1 = b1 := by funext x; simpa [plus, scale] using congrFun heq1 x
    have prog1 : Program 1 (oracle2Inputs ZeroDiagM)
        (fun f => f = fun z : ZeroDiagM × Bool × Bool => xor (z.1.val.a && z.2.1) (z.1.val.b && z.2.2)) :=
      decode (programPull (decode p_pre (fun f (hf : f = o1) => hf ▸ h1 ▸ hb1)) chart hchart)
        (fun f hf => hf ▸ .base _ ⟨o1, rfl, funext (fun z => (ho1 z).symm)⟩)
    exact two_var_oracle_not_one (fun u : ZeroDiagM => u.val.a) (fun u : ZeroDiagM => u.val.b)
      ⟨⟨false, false, false, false⟩, rfl⟩ ⟨⟨true, false, false, false⟩, rfl⟩
      ⟨⟨false, true, false, false⟩, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ prog1
  | true =>
    cases c2 with
    | false =>
      have h2 : o2 = b2 := by funext x; simpa [plus, scale] using congrFun heq2 x
      have prog1 : Program 1 (oracle2Inputs ZeroDiagM)
          (fun f => f = fun z : ZeroDiagM × Bool × Bool => xor (z.1.val.c && z.2.1) (z.1.val.d && z.2.2)) :=
        decode (programPull (decode p_pre (fun f (hf : f = o2) => hf ▸ h2 ▸ hb2)) chart hchart)
          (fun f hf => hf ▸ .base _ ⟨o2, rfl, funext (fun z => (ho2 z).symm)⟩)
      exact two_var_oracle_not_one (fun u : ZeroDiagM => u.val.c) (fun u : ZeroDiagM => u.val.d)
        ⟨⟨false, false, false, false⟩, rfl⟩ ⟨⟨false, false, true, false⟩, rfl⟩
        ⟨⟨false, false, false, true⟩, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ prog1
    | true =>
      have h12 : plus o1 o2 = plus b1 b2 := by
        funext x
        have e1 := congrFun heq1 x; have e2 := congrFun heq2 x
        simp only [plus, scale, Bool.true_and] at e1 e2 ⊢
        rw [e1, e2]; cases b1 x <;> cases b2 x <;> cases w x <;> rfl
      have ho12 : ∀ z, plus o1 o2 (chart z) =
          xor (xor z.1.val.a z.1.val.c && z.2.1) (xor z.1.val.b z.1.val.d && z.2.2) := by
        intro z
        simp only [plus, ho1, ho2]
        cases z.1.val.a <;> cases z.1.val.b <;> cases z.1.val.c <;> cases z.1.val.d <;>
          cases z.2.1 <;> cases z.2.2 <;> rfl
      have prog1 : Program 1 (oracle2Inputs ZeroDiagM)
          (fun f => f = fun z : ZeroDiagM × Bool × Bool =>
            xor (xor z.1.val.a z.1.val.c && z.2.1) (xor z.1.val.b z.1.val.d && z.2.2)) :=
        decode (programPull (decode p_pre (fun f (hf : f = plus o1 o2) => hf ▸ h12 ▸ .add hb1 hb2)) chart hchart)
          (fun f hf => hf ▸ .base _ ⟨plus o1 o2, rfl, funext (fun z => (ho12 z).symm)⟩)
      exact two_var_oracle_not_one (fun u : ZeroDiagM => xor u.val.a u.val.c) (fun u : ZeroDiagM => xor u.val.b u.val.d)
        ⟨⟨false, false, false, false⟩, rfl⟩ ⟨⟨true, false, false, false⟩, rfl⟩
        ⟨⟨false, true, false, false⟩, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ prog1

/-! ### 4. Lemma 1: `{b v0, d v0 ⊕ b v1}` with `oracle(b, d)` requires `≥ 3` AND gates -/

private abbrev BD := Bool × Bool

private theorem aff_addWire_bv0_form {f : Signal (BD × Bool × Bool)}
    (hf : Aff (addWire (oracle2Inputs BD) (fun z => z.1.1 && z.2.1)) f) :
    ∃ (φ : BD → Bool) (α0 αb α1 : Bool),
      f = fun z => xor (φ z.1) (xor (xor α0 (αb && z.1.1) && z.2.1) (α1 && z.2.2)) := by
  induction hf with
  | base g hg =>
    rcases hg with hg0 | rfl
    · rcases hg0 with ⟨φ, rfl⟩ | rfl | rfl
      · exact ⟨φ, false, false, false, funext (fun _ => by simp)⟩
      · exact ⟨fun _ => false, true, false, false, funext (fun _ => by simp)⟩
      · exact ⟨fun _ => false, false, false, true, funext (fun _ => by simp)⟩
    · exact ⟨fun _ => false, false, true, false, funext (fun _ => by simp)⟩
  | konst c =>
    exact ⟨fun _ => c, false, false, false, funext (fun _ => by simp)⟩
  | add _ _ ih jh =>
    obtain ⟨φ1, α01, αb1, α11, rfl⟩ := ih
    obtain ⟨φ2, α02, αb2, α12, rfl⟩ := jh
    refine ⟨fun u => xor (φ1 u) (φ2 u), xor α01 α02, xor αb1 αb2, xor α11 α12,
      funext (fun ⟨⟨b, d⟩, v0, v1⟩ => ?_)⟩
    simp only [plus]
    cases φ1 (b, d) <;> cases φ2 (b, d) <;> cases α01 <;> cases α02 <;>
      cases αb1 <;> cases αb2 <;> cases α11 <;> cases α12 <;>
      cases b <;> cases v0 <;> cases v1 <;> rfl

private theorem two_gate_oracle_lower
    (p : Program 2 (oracle2Inputs BD)
      (fun f => f = (fun z : BD × Bool × Bool => z.1.1 && z.2.1) ∨
                f = (fun z : BD × Bool × Bool => xor (z.1.2 && z.2.1) (z.1.1 && z.2.2)))) :
    False := by
  let o2 : Signal (BD × Bool × Bool) := fun z => z.1.1 && z.2.1
  let o1 : Signal (BD × Bool × Bool) := fun z => xor (z.1.2 && z.2.1) (z.1.1 && z.2.2)
  cases p with
  | @gate _ _ _ u1 v1 hu1 hv1 tail1 =>
    cases tail1 with
    | @gate _ _ _ u2 v2 hu2 hv2 tail0 =>
      cases tail0 with
      | done dec =>
        obtain ⟨c2, b2, hb2, heq2⟩ := lastCoefficient (dec o2 (Or.inl rfl))
        obtain ⟨c1, b1, hb1, heq1⟩ := lastCoefficient (dec o1 (Or.inr rfl))
        cases c1 with
        | false =>
          have ho1 : o1 = b1 := by funext x; simpa [plus, scale] using congrFun heq1 x
          have p1 : Program 1 (oracle2Inputs BD) (fun f => f = o1) :=
            Program.gate hu1 hv1 (Program.done (fun f hf => hf ▸ ho1 ▸ hb1))
          exact two_var_oracle_not_one (fun u : BD => u.2) (fun u : BD => u.1)
            (false, false) (false, true) (true, false) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ p1
        | true =>
          cases c2 with
          | true =>
            have hsum : plus o1 o2 = plus b1 b2 := by
              funext x
              have e1 := congrFun heq1 x; have e2 := congrFun heq2 x
              simp only [plus, scale, Bool.true_and] at e1 e2 ⊢
              rw [e1, e2]; cases b1 x <;> cases b2 x <;> cases mul u2 v2 x <;> rfl
            have hsum_eq : plus o1 o2 =
                fun z : BD × Bool × Bool => xor (xor z.1.2 z.1.1 && z.2.1) (z.1.1 && z.2.2) := by
              funext ⟨⟨b, d⟩, v0, v1⟩
              simp only [plus, o1, o2]
              cases b <;> cases d <;> cases v0 <;> cases v1 <;> rfl
            have p1 : Program 1 (oracle2Inputs BD)
                (fun f => f = fun z : BD × Bool × Bool =>
                  xor (xor z.1.2 z.1.1 && z.2.1) (z.1.1 && z.2.2)) :=
              Program.gate hu1 hv1 (Program.done (fun f hf => hf ▸ hsum_eq ▸ hsum ▸ .add hb1 hb2))
            exact two_var_oracle_not_one (fun u : BD => xor u.2 u.1) (fun u : BD => u.1)
              (false, false) (false, true) (true, true) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ p1
          | false =>
            have ho2 : o2 = b2 := by funext x; simpa [plus, scale] using congrFun heq2 x
            have hnot : ¬ Aff (oracle2Inputs BD) o2 :=
              single_mul_not_aff (fun u : BD => u.1) (false, false) (true, false) rfl rfl
            have hswap := aff_addWire_swap (ho2 ▸ hb2) hnot
            obtain ⟨f1, α0, αb, α1, rfl⟩ := aff_addWire_bv0_form (hswap u2 hu2)
            obtain ⟨f2, β0, βb, β1, rfl⟩ := aff_addWire_bv0_form (hswap v2 hv2)
            obtain ⟨ψ, γ0, γb, γ1, rfl⟩ := aff_addWire_bv0_form (hswap b1 hb1)
            have ev (b d v0 v1 : Bool) := congrFun heq1 ((b, d), v0, v1)
            simp only [o1, plus, scale, mul, Bool.true_and] at ev
            -- (Eq 1) v1-coefficient at (b, d):
            have eq1 : ∀ b d, b = xor γ1 (xor (xor (α1 && f2 (b, d)) (β1 && f1 (b, d))) (α1 && β1)) := by
              intro b d
              have e0 := ev b d false false
              have e1 := ev b d false true
              have h : b = xor (xor (d && false) (b && false)) (xor (d && false) (b && true)) := by
                cases b <;> cases d <;> rfl
              rw [e0, e1] at h
              refine Eq.trans h ?_
              simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
              generalize ψ (b, d) = s; generalize f1 (b, d) = x1; generalize f2 (b, d) = x2
              cases γ1 <;> cases α1 <;> cases β1 <;> cases s <;> cases x1 <;> cases x2 <;> rfl
            -- (Eq 2) mixed v0*v1 derivative at (b, false):
            have eq2 : ∀ b,
                xor (xor α0 (αb && b) && β1) (xor β0 (βb && b) && α1) = false := by
              intro b
              have e00 := ev b false false false
              have e10 := ev b false true false
              have e01 := ev b false false true
              have e11 := ev b false true true
              have h : xor (xor (xor (false && false) (b && false)) (xor (false && true) (b && false)))
                           (xor (xor (false && false) (b && true)) (xor (false && true) (b && true))) = false := by
                cases b <;> rfl
              rw [e00, e10, e01, e11] at h
              simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor] at h
              generalize ψ (b, false) = s at h
              generalize f1 (b, false) = x1 at h
              generalize f2 (b, false) = x2 at h
              generalize xor α0 (αb && b) = m1 at h ⊢
              generalize xor β0 (βb && b) = m2 at h ⊢
              generalize xor γ0 (γb && b) = m3 at h
              cases m1 <;> cases m2 <;> cases m3 <;> cases α1 <;> cases β1 <;>
                cases γ1 <;> cases s <;> cases x1 <;> cases x2 <;> first | exact h | exact Bool.noConfusion h
            -- (Eq 3) v0-coefficient at (false, d):
            have eq3 : ∀ d, d = xor γ0 (xor (xor (α0 && f2 (false, d)) (β0 && f1 (false, d))) (α0 && β0)) := by
              intro d
              have e0 := ev false d false false
              have e1 := ev false d true false
              have h : d = xor (xor (d && false) (false && false)) (xor (d && true) (false && false)) := by
                cases d <;> rfl
              rw [e0, e1] at h
              refine Eq.trans h ?_
              simp only [Bool.and_false, Bool.and_true, Bool.xor_false]
              generalize ψ (false, d) = s; generalize f1 (false, d) = x1; generalize f2 (false, d) = x2
              cases γ0 <;> cases α0 <;> cases β0 <;> cases s <;> cases x1 <;> cases x2 <;> rfl
            have h1_00 := eq1 false false
            have h1_01 := eq1 false true
            have h1_10 := eq1 true false
            have h2_0 := eq2 false
            have h3_0 := eq3 false
            have h3_1 := eq3 true
            generalize f1 (false, false) = x00 at h1_00 h3_0
            generalize f2 (false, false) = y00 at h1_00 h3_0
            generalize f1 (false, true) = x01 at h1_01 h3_1
            generalize f2 (false, true) = y01 at h1_01 h3_1
            generalize f1 (true, false) = x10 at h1_10
            generalize f2 (true, false) = y10 at h1_10
            clear eq1 eq2 eq3 ev dec heq1 heq2 hu1 hv1 hu2 hv2 hb1 hb2 hswap hnot ho2
            simp only [Bool.and_false, Bool.xor_false] at h2_0
            cases α1 <;> cases β1
            · simp only [Bool.false_and, Bool.xor_false] at h1_00 h1_10
              rw [← h1_00] at h1_10; cases h1_10
            · revert h1_00 h1_01 h2_0 h3_0 h3_1
              cases α0 <;> cases β0 <;> cases γ0 <;> cases γ1 <;>
                cases x00 <;> cases y00 <;> cases x01 <;> cases y01 <;> decide
            · revert h1_00 h1_01 h2_0 h3_0 h3_1
              cases α0 <;> cases β0 <;> cases γ0 <;> cases γ1 <;>
                cases x00 <;> cases y00 <;> cases x01 <;> cases y01 <;> decide
            · revert h1_00 h1_01 h2_0 h3_0 h3_1
              cases α0 <;> cases β0 <;> cases γ0 <;> cases γ1 <;>
                cases x00 <;> cases y00 <;> cases x01 <;> cases y01 <;> decide

/-! ### 5. Lemma 2: `{b v0, d v0 ⊕ a u1 ⊕ b v1}` on any 5-point domain `Q(a, b, d)` requires `≥ 4` AND gates -/

private abbrev ABD := Bool × Bool × Bool

private structure FivePts (Q : ABD → Prop) : Prop where
  a0 : ∀ b d, Q (false, b, d)
  a100 : Q (true, false, false)

private abbrev Dom3 (Q : ABD → Prop) := {t : ABD // Q t} × Bool × Bool × Bool

private def oracle3Inputs (Q : ABD → Prop) : Family (Dom3 Q) := fun f =>
  (∃ φ : {t : ABD // Q t} → Bool, f = fun z => φ z.1) ∨
  f = (fun z => z.2.1) ∨
  f = (fun z => z.2.2.1) ∨
  f = (fun z => z.2.2.2)

private theorem oracle3_aff_form {Q : ABD → Prop} {f : Signal (Dom3 Q)}
    (hf : Aff (oracle3Inputs Q) f) :
    ∃ (φ : {t : ABD // Q t} → Bool) (c0 c1 c2 : Bool),
      f = fun z => xor (φ z.1) (xor (c0 && z.2.1) (xor (c1 && z.2.2.1) (c2 && z.2.2.2))) := by
  induction hf with
  | base g hg =>
    rcases hg with ⟨φ, rfl⟩ | rfl | rfl | rfl
    · exact ⟨φ, false, false, false, funext (fun _ => by simp)⟩
    · exact ⟨fun _ => false, true, false, false, funext (fun _ => by simp)⟩
    · exact ⟨fun _ => false, false, true, false, funext (fun _ => by simp)⟩
    · exact ⟨fun _ => false, false, false, true, funext (fun _ => by simp)⟩
  | konst c =>
    exact ⟨fun _ => c, false, false, false, funext (fun _ => by simp)⟩
  | add _ _ ih jh =>
    obtain ⟨φ1, a0, a1, a2, rfl⟩ := ih
    obtain ⟨φ2, b0, b1, b2, rfl⟩ := jh
    refine ⟨fun u => xor (φ1 u) (φ2 u), xor a0 b0, xor a1 b1, xor a2 b2,
      funext (fun ⟨u, v0, u1, v1⟩ => ?_)⟩
    simp only [plus]
    cases φ1 u <;> cases φ2 u <;> cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;>
      cases a2 <;> cases b2 <;> cases v0 <;> cases u1 <;> cases v1 <;> rfl

/-- When a wire `w1` does not depend on `(u1, v1)`, every signal in `Aff (addWire (oracle3Inputs Q) w1)`
    splits cleanly as `r(t, v0) ⊕ e1 u1 ⊕ e2 v1` where `r` depends only on `(t, v0)` and lies in
    `Aff (addWire (oracle3Inputs Q) w1)` without using `u1` or `v1`. -/
private def oracle3NoU1V1 (Q : ABD → Prop) : Family (Dom3 Q) := fun f =>
  (∃ φ : {t : ABD // Q t} → Bool, f = fun z => φ z.1) ∨
  f = (fun z => z.2.1)

private theorem aff_noU1V1_split {Q : ABD → Prop} {w1 : Signal (Dom3 Q)}
    (hw1 : ∀ t v0 u1 v1 u1' v1', w1 (t, v0, u1, v1) = w1 (t, v0, u1', v1'))
    {f : Signal (Dom3 Q)} (hf : Aff (addWire (oracle3Inputs Q) w1) f) :
    ∃ (r : Signal (Dom3 Q)) (e1 e2 : Bool),
      Aff (addWire (oracle3NoU1V1 Q) w1) r ∧
      (∀ t v0 u1 v1 u1' v1', r (t, v0, u1, v1) = r (t, v0, u1', v1')) ∧
      f = fun z => xor (r z) (xor (e1 && z.2.2.1) (e2 && z.2.2.2)) := by
  induction hf with
  | base g hg =>
    rcases hg with hg0 | rfl
    · rcases hg0 with ⟨φ, rfl⟩ | rfl | rfl | rfl
      · exact ⟨fun z => φ z.1, false, false, .base _ (Or.inl (Or.inl ⟨φ, rfl⟩)),
          fun _ _ _ _ _ _ => rfl, funext (fun _ => by simp)⟩
      · exact ⟨fun z => z.2.1, false, false, .base _ (Or.inl (Or.inr rfl)),
          fun _ _ _ _ _ _ => rfl, funext (fun _ => by simp)⟩
      · exact ⟨fun _ => false, true, false, .konst false,
          fun _ _ _ _ _ _ => rfl, funext (fun _ => by simp)⟩
      · exact ⟨fun _ => false, false, true, .konst false,
          fun _ _ _ _ _ _ => rfl, funext (fun _ => by simp)⟩
    · exact ⟨g, false, false, .base _ (Or.inr rfl), hw1, funext (fun _ => by simp)⟩
  | konst c =>
    exact ⟨fun _ => c, false, false, .konst c, fun _ _ _ _ _ _ => rfl, funext (fun _ => by simp)⟩
  | add _ _ ih jh =>
    obtain ⟨r1, e1, e2, hr1, hind1, rfl⟩ := ih
    obtain ⟨r2, f1, f2, hr2, hind2, rfl⟩ := jh
    refine ⟨plus r1 r2, xor e1 f1, xor e2 f2, .add hr1 hr2, ?_, funext (fun ⟨u, v0, u1, v1⟩ => ?_)⟩
    · intro t v0 u1 v1 u1' v1'
      simp only [plus, hind1 t v0 u1 v1 u1' v1', hind2 t v0 u1 v1 u1' v1']
    · simp only [plus]
      cases r1 (u, v0, u1, v1) <;> cases r2 (u, v0, u1, v1) <;>
        cases e1 <;> cases f1 <;> cases e2 <;> cases f2 <;> cases u1 <;> cases v1 <;> rfl

private theorem three_gate_oracle_lower {Q : ABD → Prop} (hQ : FivePts Q)
    (p : Program 3 (oracle3Inputs Q)
      (fun f => f = (fun z : Dom3 Q => z.1.val.2.1 && z.2.1) ∨
                f = (fun z : Dom3 Q =>
                  xor (z.1.val.2.2 && z.2.1) (xor (z.1.val.1 && z.2.2.1) (z.1.val.2.1 && z.2.2.2))))) :
    False := by
  let o2 : Signal (Dom3 Q) := fun z => z.1.val.2.1 && z.2.1
  let o1 : Signal (Dom3 Q) :=
    fun z => xor (z.1.val.2.2 && z.2.1) (xor (z.1.val.1 && z.2.2.1) (z.1.val.2.1 && z.2.2.2))
  -- Branch 2A helper: if a factor of gate 1 has `c1 = true` (uses `u1`), kill gate 1 and set `a := false`
  have kill_g1_u1 : ∀ {u v : Signal (Dom3 Q)} (φ : {t : ABD // Q t} → Bool) (c0 c2 : Bool),
      (∀ z, u z = xor (φ z.1) (xor (c0 && z.2.1) (xor z.2.2.1 (c2 && z.2.2.2)))) →
      Program 2 (addWire (oracle3Inputs Q) (mul u v)) (fun f => f = o2 ∨ f = o1) → False := by
    intro u v φ c0 c2 hu tail
    let sec : BD × Bool × Bool → Dom3 Q := fun z =>
      let t : {t : ABD // Q t} := ⟨(false, z.1.1, z.1.2), hQ.a0 z.1.1 z.1.2⟩
      (t, z.2.1, xor (φ t) (xor (c0 && z.2.1) (c2 && z.2.2)), z.2.2)
    have hsec : ∀ f, oracle3Inputs Q f → Aff (oracle2Inputs BD) (pull sec f) := by
      rintro f (⟨ψ, rfl⟩ | rfl | rfl | rfl)
      · exact .base _ (Or.inl ⟨fun bd => ψ ⟨(false, bd.1, bd.2), hQ.a0 bd.1 bd.2⟩, rfl⟩)
      · exact .base _ (Or.inr (Or.inl rfl))
      · have hφ : Aff (oracle2Inputs BD) (fun z : BD × Bool × Bool => φ ⟨(false, z.1.1, z.1.2), hQ.a0 z.1.1 z.1.2⟩) :=
          .base _ (Or.inl ⟨fun bd => φ ⟨(false, bd.1, bd.2), hQ.a0 bd.1 bd.2⟩, rfl⟩)
        have hv0 : Aff (oracle2Inputs BD) (fun z : BD × Bool × Bool => c0 && z.2.1) := by
          cases c0
          · exact .konst false
          · simpa using (.base _ (Or.inr (Or.inl rfl)) : Aff (oracle2Inputs BD) (fun z => z.2.1))
        have hv1 : Aff (oracle2Inputs BD) (fun z : BD × Bool × Bool => c2 && z.2.2) := by
          cases c2
          · exact .konst false
          · simpa using (.base _ (Or.inr (Or.inr rfl)) : Aff (oracle2Inputs BD) (fun z => z.2.2))
        exact .add hφ (.add hv0 hv1)
      · exact .base _ (Or.inr (Or.inr rfl))
    have hkill : Aff (oracle2Inputs BD) (pull sec (mul u v)) := by
      have hz : pull sec (mul u v) = fun _ => false := by
        funext ⟨⟨b, d⟩, v0, v1⟩
        change (u (sec ((b, d), v0, v1)) && v (sec ((b, d), v0, v1))) = false
        rw [hu]
        simp only [sec]
        generalize φ ⟨(false, b, d), hQ.a0 b d⟩ = p0
        cases p0 <;> cases c0 <;> cases c2 <;> cases v0 <;> cases v1 <;> simp
      rw [hz]; exact .konst false
    have p2 := discard tail sec hsec hkill
    apply two_gate_oracle_lower
    apply decode p2
    rintro f (rfl | rfl)
    · exact .base _ ⟨o2, Or.inl rfl, rfl⟩
    · exact .base _ ⟨o1, Or.inr rfl, funext (fun ⟨⟨b, d⟩, v0, v1⟩ => by simp [pull, o1, sec])⟩
  -- Branch 2B helper: if a factor of gate 1 has `c1 = false, c2 = true` (uses `v1` only), kill gate 1 and apply `zero_kill_two_gate_lower` at `b := false`
  have kill_g1_v1 : ∀ {u v : Signal (Dom3 Q)} (φ : {t : ABD // Q t} → Bool) (c0 : Bool),
      (∀ z, u z = xor (φ z.1) (xor (c0 && z.2.1) z.2.2.2)) →
      Program 2 (addWire (oracle3Inputs Q) (mul u v)) (fun f => f = o2 ∨ f = o1) → False := by
    intro u v φ c0 hu tail
    let sec : {t : ABD // Q t} × Bool × Bool → Dom3 Q := fun z =>
      (z.1, z.2.1, z.2.2, xor (φ z.1) (c0 && z.2.1))
    have hsec : ∀ f, oracle3Inputs Q f → Aff (oracle2Inputs {t : ABD // Q t}) (pull sec f) := by
      rintro f (⟨ψ, rfl⟩ | rfl | rfl | rfl)
      · exact .base _ (Or.inl ⟨ψ, rfl⟩)
      · exact .base _ (Or.inr (Or.inl rfl))
      · exact .base _ (Or.inr (Or.inr rfl))
      · have hφ : Aff (oracle2Inputs {t : ABD // Q t}) (fun z => φ z.1) := .base _ (Or.inl ⟨φ, rfl⟩)
        have hv0 : Aff (oracle2Inputs {t : ABD // Q t}) (fun z => c0 && z.2.1) := by
          cases c0
          · exact .konst false
          · simpa using (.base _ (Or.inr (Or.inl rfl)) : Aff (oracle2Inputs {t : ABD // Q t}) (fun z => z.2.1))
        exact .add hφ hv0
    have hkill : Aff (oracle2Inputs {t : ABD // Q t}) (pull sec (mul u v)) := by
      have hz : pull sec (mul u v) = fun _ => false := by
        funext ⟨t, v0, u1⟩
        change (u (sec (t, v0, u1)) && v (sec (t, v0, u1))) = false
        rw [hu]
        simp only [sec]
        generalize φ t = p0
        cases p0 <;> cases c0 <;> cases v0 <;> simp
      rw [hz]; exact .konst false
    have p2 : Program 2 (oracle2Inputs {t : ABD // Q t})
        (fun f => f = pull sec o2 ∨ f = pull sec o1) :=
      decode (discard tail sec hsec hkill) (by rintro f (rfl | rfl) <;> exact .base _ ⟨_, by simp, rfl⟩)
    let U_b0 := {t : ABD // Q t ∧ t.2.1 = false}
    let ρ : U_b0 × Bool × Bool → {t : ABD // Q t} × Bool × Bool :=
      fun z => (⟨z.1.val, z.1.property.1⟩, z.2.1, z.2.2)
    apply zero_kill_two_gate_lower (C0' := oracle2Inputs U_b0) ρ _ _ _ _ p2
    · rintro f (⟨ψ, rfl⟩ | rfl | rfl)
      · exact .base _ (Or.inl ⟨fun u => ψ ⟨u.val, u.property.1⟩, rfl⟩)
      · exact .base _ (Or.inr (Or.inl rfl))
      · exact .base _ (Or.inr (Or.inr rfl))
    · exact single_mul_not_aff (fun t : {t : ABD // Q t} => t.val.2.1)
        ⟨(false, false, false), hQ.a0 false false⟩
        ⟨(false, true, false), hQ.a0 true false⟩ rfl rfl
    · funext z; simp [pull, sec, o2, ρ, z.1.property.2]
    · intro p1
      have hp1_eq : pull ρ (pull sec o1) =
          fun z : U_b0 × Bool × Bool => xor (z.1.val.2.2 && z.2.1) (z.1.val.1 && z.2.2) := by
        funext z
        simp [pull, sec, o1, ρ, z.1.property.2]
      rw [hp1_eq] at p1
      exact two_var_oracle_not_one (fun u : U_b0 => u.val.2.2) (fun u : U_b0 => u.val.1)
        ⟨(false, false, false), hQ.a0 false false, rfl⟩
        ⟨(false, false, true), hQ.a0 false true, rfl⟩
        ⟨(true, false, false), hQ.a100, rfl⟩
        ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ p1
  cases p with
  | @gate _ _ _ u1 v1 hu1 hv1 tail2 =>
    obtain ⟨φ1, a0, a1, a2, hu1_eq⟩ := oracle3_aff_form hu1
    obtain ⟨φ2, b0, b1, b2, hv1_eq⟩ := oracle3_aff_form hv1
    cases a1 with
    | true =>
      exact kill_g1_u1 φ1 a0 a2 (fun z => by rw [hu1_eq]; simp) tail2
    | false =>
      cases b1 with
      | true =>
        have tail2' : Program 2 (addWire (oracle3Inputs Q) (mul v1 u1)) (fun f => f = o2 ∨ f = o1) := by
          have hm : mul v1 u1 = mul u1 v1 := funext (fun x => Bool.and_comm _ _)
          rwa [hm]
        exact kill_g1_u1 φ2 b0 b2 (fun z => by rw [hv1_eq]; simp) tail2'
      | false =>
        cases a2 with
        | true =>
          exact kill_g1_v1 φ1 a0 (fun z => by rw [hu1_eq]; simp) tail2
        | false =>
          cases b2 with
          | true =>
            have tail2' : Program 2 (addWire (oracle3Inputs Q) (mul v1 u1)) (fun f => f = o2 ∨ f = o1) := by
              have hm : mul v1 u1 = mul u1 v1 := funext (fun x => Bool.and_comm _ _)
              rwa [hm]
            exact kill_g1_v1 φ2 b0 (fun z => by rw [hv1_eq]; simp) tail2'
          | false =>
            -- Branch 2C: NEITHER factor of `g1` uses `u1` or `v1`!
            have hw1_indep : ∀ t v0 u1' v1' u1'' v1'',
                mul u1 v1 (t, v0, u1', v1') = mul u1 v1 (t, v0, u1'', v1'') := by
              intro t v0 u1' v1' u1'' v1''
              simp [mul, hu1_eq, hv1_eq]
            have hu1_no : Aff (oracle3NoU1V1 Q) u1 := by
              rw [hu1_eq]
              have hφ : Aff (oracle3NoU1V1 Q) (fun z => φ1 z.1) := .base _ (Or.inl ⟨φ1, rfl⟩)
              have hv0 : Aff (oracle3NoU1V1 Q) (fun z => a0 && z.2.1) := by
                cases a0
                · exact .konst false
                · simpa using (.base _ (Or.inr rfl) : Aff (oracle3NoU1V1 Q) (fun z => z.2.1))
              have heq : (fun z : Dom3 Q => xor (φ1 z.1) (xor (a0 && z.2.1) (xor (false && z.2.2.1) (false && z.2.2.2)))) =
                  plus (fun z => φ1 z.1) (fun z => a0 && z.2.1) := by funext z; simp [plus]
              rw [heq]; exact .add hφ hv0
            have hv1_no : Aff (oracle3NoU1V1 Q) v1 := by
              rw [hv1_eq]
              have hφ : Aff (oracle3NoU1V1 Q) (fun z => φ2 z.1) := .base _ (Or.inl ⟨φ2, rfl⟩)
              have hv0 : Aff (oracle3NoU1V1 Q) (fun z => b0 && z.2.1) := by
                cases b0
                · exact .konst false
                · simpa using (.base _ (Or.inr rfl) : Aff (oracle3NoU1V1 Q) (fun z => z.2.1))
              have heq : (fun z : Dom3 Q => xor (φ2 z.1) (xor (b0 && z.2.1) (xor (false && z.2.2.1) (false && z.2.2.2)))) =
                  plus (fun z => φ2 z.1) (fun z => b0 && z.2.1) := by funext z; simp [plus]
              rw [heq]; exact .add hφ hv0
            cases tail2 with
            | @gate _ _ _ u2 v2 hu2 hv2 tail1 =>
              obtain ⟨r1, e1, e2, hr1, hr1_indep, hu2_eq⟩ := aff_noU1V1_split hw1_indep hu2
              obtain ⟨r2, f1, f2, hr2, hr2_indep, hv2_eq⟩ := aff_noU1V1_split hw1_indep hv2
              -- Subcase 2C-ii helper: `g2` uses `u1` → keep `g1`, kill `g2`, set `a := false` → Lemma 1
              have kill_g2_u1 : ∀ {p2 q2 r : Signal (Dom3 Q)} (e : Bool),
                  Aff (addWire (oracle3NoU1V1 Q) (mul u1 v1)) r →
                  (∀ t v0 u1' v1' u1'' v1'', r (t, v0, u1', v1') = r (t, v0, u1'', v1'')) →
                  (∀ z, p2 z = xor (r z) (xor z.2.2.1 (e && z.2.2.2))) →
                  Program 1 (addWire (addWire (oracle3Inputs Q) (mul u1 v1)) (mul p2 q2))
                    (fun f => f = o2 ∨ f = o1) → False := by
                intro p2 q2 r e hr hr_indep hp2 tail1'
                let sec : BD × Bool × Bool → Dom3 Q := fun z =>
                  let t : {t : ABD // Q t} := ⟨(false, z.1.1, z.1.2), hQ.a0 z.1.1 z.1.2⟩
                  (t, z.2.1, xor (r (t, z.2.1, false, false)) (e && z.2.2), z.2.2)
                have hno_map : ∀ f, oracle3NoU1V1 Q f → Aff (oracle2Inputs BD) (pull sec f) := by
                  rintro f (⟨ψ, rfl⟩ | rfl)
                  · exact .base _ (Or.inl ⟨fun bd => ψ ⟨(false, bd.1, bd.2), hQ.a0 bd.1 bd.2⟩, rfl⟩)
                  · exact .base _ (Or.inr (Or.inl rfl))
                have hu1_sec : Aff (oracle2Inputs BD) (pull sec u1) := affPull hno_map hu1_no
                have hv1_sec : Aff (oracle2Inputs BD) (pull sec v1) := affPull hno_map hv1_no
                have hr_sec : Aff (addWire (oracle2Inputs BD) (mul (pull sec u1) (pull sec v1))) (pull sec r) := by
                  apply affPull (C := addWire (oracle2Inputs BD) (mul (pull sec u1) (pull sec v1))) _ hr
                  rintro f (hf | rfl)
                  · exact weaken (hno_map f hf)
                  · exact .base _ (Or.inr rfl)
                have hsec_B1 : ∀ f, addWire (oracle3Inputs Q) (mul u1 v1) f →
                    Aff (addWire (oracle2Inputs BD) (mul (pull sec u1) (pull sec v1))) (pull sec f) := by
                  rintro f (hf | rfl)
                  · rcases hf with ⟨ψ, rfl⟩ | rfl | rfl | rfl
                    · exact weaken (.base _ (Or.inl ⟨fun bd => ψ ⟨(false, bd.1, bd.2), hQ.a0 bd.1 bd.2⟩, rfl⟩))
                    · exact weaken (.base _ (Or.inr (Or.inl rfl)))
                    · have hr_eq : (fun z : BD × Bool × Bool => r (⟨(false, z.1.1, z.1.2), hQ.a0 z.1.1 z.1.2⟩, z.2.1, false, false)) =
                          pull sec r := funext (fun ⟨⟨b, d⟩, v0, v1⟩ =>
                        hr_indep ⟨(false, b, d), hQ.a0 b d⟩ v0 false false _ _)
                      have hev : Aff (addWire (oracle2Inputs BD) (mul (pull sec u1) (pull sec v1)))
                          (fun z : BD × Bool × Bool => e && z.2.2) := by
                        cases e
                        · exact .konst false
                        · simpa using weaken (.base _ (Or.inr (Or.inr rfl)) : Aff (oracle2Inputs BD) (fun z => z.2.2))
                      change Aff _ (plus (fun z : BD × Bool × Bool => r (⟨(false, z.1.1, z.1.2), hQ.a0 z.1.1 z.1.2⟩, z.2.1, false, false))
                                         (fun z => e && z.2.2))
                      rw [hr_eq]; exact .add hr_sec hev
                    · exact weaken (.base _ (Or.inr (Or.inr rfl)))
                  · exact .base _ (Or.inr rfl)
                have hkill2 : Aff (addWire (oracle2Inputs BD) (mul (pull sec u1) (pull sec v1)))
                    (pull sec (mul p2 q2)) := by
                  have hz : pull sec (mul p2 q2) = fun _ => false := by
                    funext ⟨⟨b, d⟩, v0, v1⟩
                    change (p2 (sec ((b, d), v0, v1)) && q2 (sec ((b, d), v0, v1))) = false
                    rw [hp2]
                    simp only [sec]
                    rw [hr_indep ⟨(false, b, d), hQ.a0 b d⟩ v0 _ v1 false false]
                    generalize r (⟨(false, b, d), hQ.a0 b d⟩, v0, false, false) = rv
                    cases rv <;> cases e <;> cases v1 <;> simp
                  rw [hz]; exact .konst false
                have p1_tail := discard tail1' sec hsec_B1 hkill2
                have p2_bd : Program 2 (oracle2Inputs BD)
                    (fun f => f = (fun z : BD × Bool × Bool => z.1.1 && z.2.1) ∨
                              f = (fun z : BD × Bool × Bool => xor (z.1.2 && z.2.1) (z.1.1 && z.2.2))) :=
                  Program.gate hu1_sec hv1_sec (decode p1_tail (by
                    rintro f (rfl | rfl)
                    · exact .base _ ⟨o2, Or.inl rfl, rfl⟩
                    · exact .base _ ⟨o1, Or.inr rfl, funext (fun ⟨⟨b, d⟩, v0, v1⟩ => by simp [pull, o1, sec])⟩))
                exact two_gate_oracle_lower p2_bd
              -- Subcase 2C-iii helper: `g2` uses `v1` (no `u1`) → keep `g1`, kill `g2`, apply `zero_kill_two_gate_lower` at `b := false`
              have kill_g2_v1 : ∀ {p2 q2 r : Signal (Dom3 Q)},
                  Aff (addWire (oracle3NoU1V1 Q) (mul u1 v1)) r →
                  (∀ t v0 u1' v1' u1'' v1'', r (t, v0, u1', v1') = r (t, v0, u1'', v1'')) →
                  (∀ z, p2 z = xor (r z) z.2.2.2) →
                  Program 1 (addWire (addWire (oracle3Inputs Q) (mul u1 v1)) (mul p2 q2))
                    (fun f => f = o2 ∨ f = o1) → False := by
                intro p2 q2 r hr hr_indep hp2 tail1'
                let sec : {t : ABD // Q t} × Bool × Bool → Dom3 Q := fun z =>
                  (z.1, z.2.1, z.2.2, r (z.1, z.2.1, false, false))
                have hno_map : ∀ f, oracle3NoU1V1 Q f → Aff (oracle2Inputs {t : ABD // Q t}) (pull sec f) := by
                  rintro f (⟨ψ, rfl⟩ | rfl)
                  · exact .base _ (Or.inl ⟨ψ, rfl⟩)
                  · exact .base _ (Or.inr (Or.inl rfl))
                have hu1_sec : Aff (oracle2Inputs {t : ABD // Q t}) (pull sec u1) := affPull hno_map hu1_no
                have hv1_sec : Aff (oracle2Inputs {t : ABD // Q t}) (pull sec v1) := affPull hno_map hv1_no
                have hr_sec : Aff (addWire (oracle2Inputs {t : ABD // Q t}) (mul (pull sec u1) (pull sec v1)))
                    (pull sec r) := by
                  apply affPull (C := addWire (oracle2Inputs {t : ABD // Q t}) (mul (pull sec u1) (pull sec v1))) _ hr
                  rintro f (hf | rfl)
                  · exact weaken (hno_map f hf)
                  · exact .base _ (Or.inr rfl)
                have hsec_B1 : ∀ f, addWire (oracle3Inputs Q) (mul u1 v1) f →
                    Aff (addWire (oracle2Inputs {t : ABD // Q t}) (mul (pull sec u1) (pull sec v1))) (pull sec f) := by
                  rintro f (hf | rfl)
                  · rcases hf with ⟨ψ, rfl⟩ | rfl | rfl | rfl
                    · exact weaken (.base _ (Or.inl ⟨ψ, rfl⟩))
                    · exact weaken (.base _ (Or.inr (Or.inl rfl)))
                    · exact weaken (.base _ (Or.inr (Or.inr rfl)))
                    · have hr_eq : (fun z : {t : ABD // Q t} × Bool × Bool => r (z.1, z.2.1, false, false)) =
                          pull sec r := funext (fun ⟨t, v0, u1⟩ => hr_indep t v0 false false _ _)
                      change Aff _ (fun z : {t : ABD // Q t} × Bool × Bool => r (z.1, z.2.1, false, false))
                      rw [hr_eq]; exact hr_sec
                  · exact .base _ (Or.inr rfl)
                have hkill2 : Aff (addWire (oracle2Inputs {t : ABD // Q t}) (mul (pull sec u1) (pull sec v1)))
                    (pull sec (mul p2 q2)) := by
                  have hz : pull sec (mul p2 q2) = fun _ => false := by
                    funext ⟨t, v0, u1⟩
                    change (p2 (sec (t, v0, u1)) && q2 (sec (t, v0, u1))) = false
                    rw [hp2]
                    simp only [sec]
                    rw [hr_indep t v0 u1 _ false false]
                    simp
                  rw [hz]; exact .konst false
                have p1_tail := discard tail1' sec hsec_B1 hkill2
                have p2_q : Program 2 (oracle2Inputs {t : ABD // Q t})
                    (fun f => f = pull sec o2 ∨ f = pull sec o1) :=
                  Program.gate hu1_sec hv1_sec (decode p1_tail (by
                    rintro f (rfl | rfl) <;> exact .base _ ⟨_, by simp, rfl⟩))
                let U_b0 := {t : ABD // Q t ∧ t.2.1 = false}
                let ρ : U_b0 × Bool × Bool → {t : ABD // Q t} × Bool × Bool :=
                  fun z => (⟨z.1.val, z.1.property.1⟩, z.2.1, z.2.2)
                apply zero_kill_two_gate_lower (C0' := oracle2Inputs U_b0) ρ _ _ _ _ p2_q
                · rintro f (⟨ψ, rfl⟩ | rfl | rfl)
                  · exact .base _ (Or.inl ⟨fun u => ψ ⟨u.val, u.property.1⟩, rfl⟩)
                  · exact .base _ (Or.inr (Or.inl rfl))
                  · exact .base _ (Or.inr (Or.inr rfl))
                · exact single_mul_not_aff (fun t : {t : ABD // Q t} => t.val.2.1)
                    ⟨(false, false, false), hQ.a0 false false⟩
                    ⟨(false, true, false), hQ.a0 true false⟩ rfl rfl
                · funext z; simp [pull, sec, o2, ρ, z.1.property.2]
                · intro p1
                  have hp1_eq : pull ρ (pull sec o1) =
                      fun z : U_b0 × Bool × Bool => xor (z.1.val.2.2 && z.2.1) (z.1.val.1 && z.2.2) := by
                    funext z
                    simp [pull, sec, o1, ρ, z.1.property.2]
                  rw [hp1_eq] at p1
                  exact two_var_oracle_not_one (fun u : U_b0 => u.val.2.2) (fun u : U_b0 => u.val.1)
                    ⟨(false, false, false), hQ.a0 false false, rfl⟩
                    ⟨(false, false, true), hQ.a0 false true, rfl⟩
                    ⟨(true, false, false), hQ.a100, rfl⟩
                    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ p1
              cases e1 with
              | true =>
                exact kill_g2_u1 e2 hr1 hr1_indep (fun z => by rw [hu2_eq]; simp) tail1
              | false =>
                cases f1 with
                | true =>
                  have tail1' : Program 1 (addWire (addWire (oracle3Inputs Q) (mul u1 v1)) (mul v2 u2))
                      (fun f => f = o2 ∨ f = o1) := by
                    have hm : mul v2 u2 = mul u2 v2 := funext (fun x => Bool.and_comm _ _)
                    rwa [hm]
                  exact kill_g2_u1 f2 hr2 hr2_indep (fun z => by rw [hv2_eq]; simp) tail1'
                | false =>
                  cases e2 with
                  | true =>
                    exact kill_g2_v1 hr1 hr1_indep (fun z => by rw [hu2_eq]; simp) tail1
                  | false =>
                    cases f2 with
                    | true =>
                      have tail1' : Program 1 (addWire (addWire (oracle3Inputs Q) (mul u1 v1)) (mul v2 u2))
                          (fun f => f = o2 ∨ f = o1) := by
                        have hm : mul v2 u2 = mul u2 v2 := funext (fun x => Bool.and_comm _ _)
                        rwa [hm]
                      exact kill_g2_v1 hr2 hr2_indep (fun z => by rw [hv2_eq]; simp) tail1'
                    | false =>
                      -- Subcase 2C-i: NEITHER `g1` nor `g2` uses `u1` or `v1`! Set `v0 := false`!
                      let ρ : {t : ABD // Q t} × Bool × Bool → Dom3 Q := fun z => (z.1, false, z.2.1, z.2.2)
                      have hpull1 : Program 1 (oracle2Inputs {t : ABD // Q t})
                          (fun f => f = fun z : {t : ABD // Q t} × Bool × Bool =>
                            xor (z.1.val.1 && z.2.1) (z.1.val.2.1 && z.2.2)) := by
                        apply decode (programPull tail1 ρ (C := oracle2Inputs {t : ABD // Q t}) (by
                          rintro f ((hf | rfl) | rfl)
                          · rcases hf with ⟨ψ, rfl⟩ | rfl | rfl | rfl
                            · exact .base _ (Or.inl ⟨ψ, rfl⟩)
                            · exact .konst false
                            · exact .base _ (Or.inr (Or.inl rfl))
                            · exact .base _ (Or.inr (Or.inr rfl))
                          · exact .base _ (Or.inl ⟨fun t => mul u1 v1 (t, false, false, false),
                              funext (fun ⟨t, x, y⟩ => hw1_indep t false x y false false)⟩)
                          · exact .base _ (Or.inl ⟨fun t => mul u2 v2 (t, false, false, false),
                              funext (fun ⟨t, x, y⟩ => by
                                simp only [pull, ρ, mul, hu2_eq, hv2_eq, Bool.false_and, Bool.xor_false]
                                rw [hr1_indep t false x y false false, hr2_indep t false x y false false])⟩)))
                        rintro f rfl
                        exact .base _ ⟨o1, Or.inr rfl, funext (fun ⟨t, x, y⟩ => by simp [pull, ρ, o1])⟩
                      exact two_var_oracle_not_one (fun u : {t : ABD // Q t} => u.val.1)
                        (fun u : {t : ABD // Q t} => u.val.2.1)
                        ⟨(false, false, false), hQ.a0 false false⟩
                        ⟨(true, false, false), hQ.a100⟩
                        ⟨(false, true, false), hQ.a0 true false⟩
                        ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hpull1

/-! ### 6. Base Case 2: `c = 2` staircase pair on `ad = 0` with full oracle requires `≥ 5` AND gates -/

private abbrev Dom4 := ZeroDiagM × Bool × Bool × Bool × Bool

private def oracle4Inputs : Family Dom4 := fun f =>
  (∃ φ : ZeroDiagM → Bool, f = fun z => φ z.1) ∨
  f = (fun z => z.2.1) ∨
  f = (fun z => z.2.2.1) ∨
  f = (fun z => z.2.2.2.1) ∨
  f = (fun z => z.2.2.2.2)

private theorem oracle4_aff_form {f : Signal Dom4} (hf : Aff oracle4Inputs f) :
    ∃ (φ : ZeroDiagM → Bool) (c0 c1 c2 c3 : Bool),
      f = fun z => xor (φ z.1)
        (xor (c0 && z.2.1) (xor (c1 && z.2.2.1) (xor (c2 && z.2.2.2.1) (c3 && z.2.2.2.2)))) := by
  induction hf with
  | base g hg =>
    rcases hg with ⟨φ, rfl⟩ | rfl | rfl | rfl | rfl
    · exact ⟨φ, false, false, false, false, funext (fun _ => by simp)⟩
    · exact ⟨fun _ => false, true, false, false, false, funext (fun _ => by simp)⟩
    · exact ⟨fun _ => false, false, true, false, false, funext (fun _ => by simp)⟩
    · exact ⟨fun _ => false, false, false, true, false, funext (fun _ => by simp)⟩
    · exact ⟨fun _ => false, false, false, false, true, funext (fun _ => by simp)⟩
  | konst c =>
    exact ⟨fun _ => c, false, false, false, false, funext (fun _ => by simp)⟩
  | add _ _ ih jh =>
    obtain ⟨φ1, a0, a1, a2, a3, rfl⟩ := ih
    obtain ⟨φ2, b0, b1, b2, b3, rfl⟩ := jh
    have x4 : ∀ p1 q1 p2 q2 : Bool, xor (xor p1 q1) (xor p2 q2) = xor (xor p1 p2) (xor q1 q2) := by
      decide
    have xand : ∀ a b x : Bool, xor (a && x) (b && x) = (xor a b && x) := by decide
    refine ⟨fun u => xor (φ1 u) (φ2 u), xor a0 b0, xor a1 b1, xor a2 b2, xor a3 b3,
      funext (fun ⟨u, x0, x1, x2, x3⟩ => ?_)⟩
    simp only [plus]
    rw [x4 (φ1 u), x4 (a0 && x0), x4 (a1 && x1), x4 (a2 && x2), xand, xand, xand, xand]

private theorem base_subcase2_zeroDiag_oracle {k : Nat}
    (p : Program k (prectInputsWith (fullPOracle zeroDiagPred) 2)
      (fun f => f = prectLin (vappend (eVec 2 ⟨0, by omega⟩) (vzero 2)) ∨
                f = prectLin (vappend (eVec 2 ⟨1, by omega⟩) (eVec 2 ⟨0, by omega⟩)))) : 5 ≤ k := by
  apply Classical.byContradiction
  intro hlt
  have p4_raw := padTo (m := 4) (by omega) p
  let o2 : Signal Dom4 := fun z => xor (z.1.val.a && z.2.1) (z.1.val.b && z.2.2.1)
  let o1 : Signal Dom4 := fun z =>
    xor (xor (z.1.val.c && z.2.1) (z.1.val.d && z.2.2.1))
        (xor (z.1.val.a && z.2.2.2.1) (z.1.val.b && z.2.2.2.2))
  let chart : Dom4 → PRectDom zeroDiagPred 2 := fun z =>
    (z.1,
     fun i => if i.val == 0 then z.2.1 else z.2.2.2.1,
     fun i => if i.val == 0 then z.2.2.1 else z.2.2.2.2)
  have p4 : Program 4 oracle4Inputs (fun f => f = o2 ∨ f = o1) := by
    have hp := programPull p4_raw chart (C := oracle4Inputs) (by
      rintro f (⟨g, _, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact .base _ (Or.inl ⟨g, rfl⟩)
      · match j with
        | ⟨0, _⟩ => exact .base _ (Or.inr (Or.inl rfl))
        | ⟨1, _⟩ => exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · match j with
        | ⟨0, _⟩ => exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
        | ⟨1, _⟩ => exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    apply decode hp
    rintro f (rfl | rfl)
    · refine .base _ ⟨prectLin (vappend (eVec 2 ⟨0, by omega⟩) (vzero 2)), Or.inl rfl, ?_⟩
      funext ⟨X, u0, v0, u1, v1⟩
      simp [pull, chart, o2, prectLin, rectLin, vfst_vappend, vsnd_vappend, vdot_eVec, vdot_zero_left]
    · refine .base _ ⟨prectLin (vappend (eVec 2 ⟨1, by omega⟩) (eVec 2 ⟨0, by omega⟩)), Or.inr rfl, ?_⟩
      funext ⟨X, u0, v0, u1, v1⟩
      simp only [pull, chart, o1, prectLin, rectLin, vfst_vappend, vsnd_vappend, vdot_eVec]
      cases X.val.a <;> cases X.val.b <;> cases X.val.c <;> cases X.val.d <;>
        cases u0 <;> cases v0 <;> cases u1 <;> cases v1 <;> rfl
  -- Helper: given a factor `u` of gate 1 with at least one nonzero `(c0, c1, c2, c3)`, refute `tail3`!
  have refute_factor : ∀ {u v : Signal Dom4} (φ : ZeroDiagM → Bool) (c0 c1 c2 c3 : Bool),
      (c0 = true ∨ c1 = true ∨ c2 = true ∨ c3 = true) →
      (∀ z, u z = xor (φ z.1)
        (xor (c0 && z.2.1) (xor (c1 && z.2.2.1) (xor (c2 && z.2.2.2.1) (c3 && z.2.2.2.2))))) →
      Program 3 (addWire oracle4Inputs (mul u v)) (fun f => f = o2 ∨ f = o1) → False := by
    intro u v φ c0 c1 c2 c3 hne hu tail3
    cases c2 with
    | true =>
      -- Case 3A: `u` uses `u1` → kill gate 1 and set `a := false` → Lemma 2 with `Q = True`!
      let Q : ABD → Prop := fun _ => True
      let hQ : FivePts Q := ⟨fun _ _ => trivial, trivial⟩
      let sec : Dom3 Q → Dom4 := fun z =>
        let X : ZeroDiagM := ⟨⟨false, z.1.val.2.1, z.1.val.1, z.1.val.2.2⟩, rfl⟩
        (X, z.2.2.1, z.2.1, xor (φ X) (xor (c0 && z.2.2.1) (xor (c1 && z.2.1) (c3 && z.2.2.2))), z.2.2.2)
      have hsec : ∀ f, oracle4Inputs f → Aff (oracle3Inputs Q) (pull sec f) := by
        rintro f (⟨ψ, rfl⟩ | rfl | rfl | rfl | rfl)
        · exact .base _ (Or.inl ⟨fun t => ψ ⟨⟨false, t.val.2.1, t.val.1, t.val.2.2⟩, rfl⟩, rfl⟩)
        · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
        · exact .base _ (Or.inr (Or.inl rfl))
        · have hφ : Aff (oracle3Inputs Q) (fun z : Dom3 Q => φ ⟨⟨false, z.1.val.2.1, z.1.val.1, z.1.val.2.2⟩, rfl⟩) :=
            .base _ (Or.inl ⟨fun t => φ ⟨⟨false, t.val.2.1, t.val.1, t.val.2.2⟩, rfl⟩, rfl⟩)
          have ha : Aff (oracle3Inputs Q) (fun z : Dom3 Q => c0 && z.2.2.1) := by
            cases c0
            · exact .konst false
            · simpa using (.base _ (Or.inr (Or.inr (Or.inl rfl))) : Aff (oracle3Inputs Q) (fun z => z.2.2.1))
          have hb : Aff (oracle3Inputs Q) (fun z : Dom3 Q => c1 && z.2.1) := by
            cases c1
            · exact .konst false
            · simpa using (.base _ (Or.inr (Or.inl rfl)) : Aff (oracle3Inputs Q) (fun z => z.2.1))
          have hc : Aff (oracle3Inputs Q) (fun z : Dom3 Q => c3 && z.2.2.2) := by
            cases c3
            · exact .konst false
            · simpa using (.base _ (Or.inr (Or.inr (Or.inr rfl))) : Aff (oracle3Inputs Q) (fun z => z.2.2.2))
          exact .add hφ (.add ha (.add hb hc))
        · exact .base _ (Or.inr (Or.inr (Or.inr rfl)))
      have hkill : Aff (oracle3Inputs Q) (pull sec (mul u v)) := by
        have hz : pull sec (mul u v) = fun _ => false := by
          funext ⟨t, v0, u1, v1⟩
          change (u (sec (t, v0, u1, v1)) && v (sec (t, v0, u1, v1))) = false
          rw [hu]; simp only [sec]
          generalize φ ⟨⟨false, t.val.2.1, t.val.1, t.val.2.2⟩, rfl⟩ = p0
          cases p0 <;> cases c0 <;> cases c1 <;> cases c3 <;> cases v0 <;> cases u1 <;> cases v1 <;> simp
        rw [hz]; exact .konst false
      apply three_gate_oracle_lower hQ
      apply decode (discard tail3 sec hsec hkill)
      rintro f (rfl | rfl)
      · exact .base _ ⟨o2, Or.inl rfl, funext (fun ⟨t, v0, u1, v1⟩ => by simp [pull, sec, o2])⟩
      · exact .base _ ⟨o1, Or.inr rfl, funext (fun ⟨t, v0, u1, v1⟩ => by
          simp only [pull, sec, o1, Bool.false_and, Bool.false_xor]
          cases t.val.1 <;> cases t.val.2.1 <;> cases t.val.2.2 <;> cases v0 <;> cases u1 <;> cases v1 <;> rfl)⟩
    | false =>
      cases c3 with
      | true =>
        -- Case 3B: `u` uses `v1` → kill gate 1 and set `b := false` → Lemma 2 with `Q(a',b',d') := (b' && a' = false)`!
        let Q : ABD → Prop := fun t => (t.2.1 && t.1) = false
        have hQ : FivePts Q := ⟨fun b _ => by simp [Q], rfl⟩
        let sec : Dom3 Q → Dom4 := fun z =>
          let X : ZeroDiagM := ⟨⟨z.1.val.2.1, false, z.1.val.2.2, z.1.val.1⟩, z.1.property⟩
          (X, z.2.1, z.2.2.1, z.2.2.2,
           xor (φ X) (xor (c0 && z.2.1) (c1 && z.2.2.1)))
        have hsec : ∀ f, oracle4Inputs f → Aff (oracle3Inputs Q) (pull sec f) := by
          rintro f (⟨ψ, rfl⟩ | rfl | rfl | rfl | rfl)
          · exact .base _ (Or.inl ⟨fun t => ψ ⟨⟨t.val.2.1, false, t.val.2.2, t.val.1⟩, t.property⟩, rfl⟩)
          · exact .base _ (Or.inr (Or.inl rfl))
          · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
          · exact .base _ (Or.inr (Or.inr (Or.inr rfl)))
          · have hφ : Aff (oracle3Inputs Q) (fun z : Dom3 Q => φ ⟨⟨z.1.val.2.1, false, z.1.val.2.2, z.1.val.1⟩, z.1.property⟩) :=
              .base _ (Or.inl ⟨fun t => φ ⟨⟨t.val.2.1, false, t.val.2.2, t.val.1⟩, t.property⟩, rfl⟩)
            have ha : Aff (oracle3Inputs Q) (fun z : Dom3 Q => c0 && z.2.1) := by
              cases c0
              · exact .konst false
              · simpa using (.base _ (Or.inr (Or.inl rfl)) : Aff (oracle3Inputs Q) (fun z => z.2.1))
            have hb : Aff (oracle3Inputs Q) (fun z : Dom3 Q => c1 && z.2.2.1) := by
              cases c1
              · exact .konst false
              · simpa using (.base _ (Or.inr (Or.inr (Or.inl rfl))) : Aff (oracle3Inputs Q) (fun z => z.2.2.1))
            exact .add hφ (.add ha hb)
        have hkill : Aff (oracle3Inputs Q) (pull sec (mul u v)) := by
          have hz : pull sec (mul u v) = fun _ => false := by
            funext ⟨t, v0, u1, v1⟩
            change (u (sec (t, v0, u1, v1)) && v (sec (t, v0, u1, v1))) = false
            rw [hu]; simp only [sec]
            generalize φ ⟨⟨t.val.2.1, false, t.val.2.2, t.val.1⟩, t.property⟩ = p0
            cases p0 <;> cases c0 <;> cases c1 <;> cases v0 <;> cases u1 <;> cases v1 <;> simp
          rw [hz]; exact .konst false
        apply three_gate_oracle_lower hQ
        apply decode (discard tail3 sec hsec hkill)
        rintro f (rfl | rfl)
        · exact .base _ ⟨o2, Or.inl rfl, funext (fun ⟨t, v0, u1, v1⟩ => by simp [pull, sec, o2])⟩
        · exact .base _ ⟨o1, Or.inr rfl, funext (fun ⟨t, v0, u1, v1⟩ => by
            simp only [pull, sec, o1, Bool.false_and, Bool.xor_false]
            cases t.val.1 <;> cases t.val.2.1 <;> cases t.val.2.2 <;> cases v0 <;> cases u1 <;> cases v1 <;> rfl)⟩
      | false =>
        cases c0 with
        | true =>
          -- Case 3C: `u = φ(X) ⊕ u0 ⊕ c1 v0` → kill gate 1, set `c := false`, shear `(b, u1)` → Lemma 2 with `Q(a,b,d) := (a && d = false)`!
          let Q : ABD → Prop := fun t => (t.1 && t.2.2) = false
          have hQ : FivePts Q := ⟨fun _ _ => rfl, rfl⟩
          let mkX : {t : ABD // Q t} → ZeroDiagM := fun t =>
            ⟨⟨t.val.1, xor t.val.2.1 (c1 && t.val.1), false, t.val.2.2⟩, t.property⟩
          let sec : Dom3 Q → Dom4 := fun z =>
            let X := mkX z.1
            (X, xor (φ X) (c1 && z.2.1), z.2.1, xor z.2.2.1 (c1 && z.2.2.2), z.2.2.2)
          have hsec : ∀ f, oracle4Inputs f → Aff (oracle3Inputs Q) (pull sec f) := by
            rintro f (⟨ψ, rfl⟩ | rfl | rfl | rfl | rfl)
            · exact .base _ (Or.inl ⟨fun t => ψ (mkX t), rfl⟩)
            · have hφ : Aff (oracle3Inputs Q) (fun z : Dom3 Q => φ (mkX z.1)) :=
                .base _ (Or.inl ⟨fun t => φ (mkX t), rfl⟩)
              have hv0 : Aff (oracle3Inputs Q) (fun z : Dom3 Q => c1 && z.2.1) := by
                cases c1
                · exact .konst false
                · simpa using (.base _ (Or.inr (Or.inl rfl)) : Aff (oracle3Inputs Q) (fun z => z.2.1))
              exact .add hφ hv0
            · exact .base _ (Or.inr (Or.inl rfl))
            · have hu1 : Aff (oracle3Inputs Q) (fun z : Dom3 Q => z.2.2.1) := .base _ (Or.inr (Or.inr (Or.inl rfl)))
              have hv1 : Aff (oracle3Inputs Q) (fun z : Dom3 Q => c1 && z.2.2.2) := by
                cases c1
                · exact .konst false
                · simpa using (.base _ (Or.inr (Or.inr (Or.inr rfl))) : Aff (oracle3Inputs Q) (fun z => z.2.2.2))
              exact .add hu1 hv1
            · exact .base _ (Or.inr (Or.inr (Or.inr rfl)))
          have hkill : Aff (oracle3Inputs Q) (pull sec (mul u v)) := by
            have hz : pull sec (mul u v) = fun _ => false := by
              funext ⟨t, v0, u1, v1⟩
              change (u (sec (t, v0, u1, v1)) && v (sec (t, v0, u1, v1))) = false
              rw [hu]; simp only [sec]
              generalize φ (mkX t) = p0
              cases p0 <;> cases c1 <;> cases v0 <;> simp
            rw [hz]; exact .konst false
          apply three_gate_oracle_lower hQ
          apply decodeWithInputs (discard tail3 sec hsec hkill)
          rintro f (rfl | rfl)
          · have heq : (fun z : Dom3 Q => z.1.val.2.1 && z.2.1) =
                plus (pull sec o2) (fun z : Dom3 Q => z.1.val.1 && φ (mkX z.1)) := by
              funext ⟨t, v0, u1, v1⟩
              simp only [plus, pull, sec, o2, mkX]
              generalize φ ⟨⟨t.val.1, xor t.val.2.1 (c1 && t.val.1), false, t.val.2.2⟩, t.property⟩ = p0
              cases t.val.1 <;> cases t.val.2.1 <;> cases c1 <;> cases v0 <;> cases p0 <;> rfl
            rw [heq]
            exact .add (.base _ (Or.inr ⟨o2, Or.inl rfl, rfl⟩))
              (.base _ (Or.inl (Or.inl ⟨fun t => t.val.1 && φ (mkX t), rfl⟩)))
          · have heq : (fun z : Dom3 Q =>
                xor (z.1.val.2.2 && z.2.1) (xor (z.1.val.1 && z.2.2.1) (z.1.val.2.1 && z.2.2.2))) =
                pull sec o1 := by
              funext ⟨t, v0, u1, v1⟩
              simp only [pull, sec, o1, mkX, Bool.false_and, Bool.false_xor]
              cases t.val.1 <;> cases t.val.2.1 <;> cases t.val.2.2 <;>
                cases c1 <;> cases v0 <;> cases u1 <;> cases v1 <;> rfl
            rw [heq]
            exact .base _ (Or.inr ⟨o1, Or.inr rfl, rfl⟩)
        | false =>
          -- Case 3D: `u = φ(X) ⊕ v0` → kill gate 1 and set `d := false` → Lemma 2 with `Q = True`!
          cases c1 with
          | false =>
            rcases hne with h | h | h | h <;> exact Bool.noConfusion h
          | true =>
            let Q : ABD → Prop := fun _ => True
            let hQ : FivePts Q := ⟨fun _ _ => trivial, trivial⟩
            let mkX : {t : ABD // Q t} → ZeroDiagM := fun t =>
              ⟨⟨t.val.2.1, t.val.1, t.val.2.2, false⟩, by simp [zeroDiagPred]⟩
            let sec : Dom3 Q → Dom4 := fun z =>
              let X := mkX z.1
              (X, z.2.1, φ X, z.2.2.2, z.2.2.1)
            have hsec : ∀ f, oracle4Inputs f → Aff (oracle3Inputs Q) (pull sec f) := by
              rintro f (⟨ψ, rfl⟩ | rfl | rfl | rfl | rfl)
              · exact .base _ (Or.inl ⟨fun t => ψ (mkX t), rfl⟩)
              · exact .base _ (Or.inr (Or.inl rfl))
              · exact .base _ (Or.inl ⟨fun t => φ (mkX t), rfl⟩)
              · exact .base _ (Or.inr (Or.inr (Or.inr rfl)))
              · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
            have hkill : Aff (oracle3Inputs Q) (pull sec (mul u v)) := by
              have hz : pull sec (mul u v) = fun _ => false := by
                funext ⟨t, v0, u1, v1⟩
                change (u (sec (t, v0, u1, v1)) && v (sec (t, v0, u1, v1))) = false
                rw [hu]; simp only [sec]
                generalize φ (mkX t) = p0
                cases p0 <;> simp
              rw [hz]; exact .konst false
            apply three_gate_oracle_lower hQ
            apply decodeWithInputs (discard tail3 sec hsec hkill)
            rintro f (rfl | rfl)
            · have heq : (fun z : Dom3 Q => z.1.val.2.1 && z.2.1) =
                  plus (pull sec o2) (fun z : Dom3 Q => z.1.val.1 && φ (mkX z.1)) := by
                funext ⟨t, v0, u1, v1⟩
                simp only [plus, pull, sec, o2, mkX]
                generalize φ (mkX t) = p0
                cases t.val.1 <;> cases t.val.2.1 <;> cases v0 <;> cases p0 <;> rfl
              rw [heq]
              exact .add (.base _ (Or.inr ⟨o2, Or.inl rfl, rfl⟩))
                (.base _ (Or.inl (Or.inl ⟨fun t => t.val.1 && φ (mkX t), rfl⟩)))
            · have heq : (fun z : Dom3 Q =>
                  xor (z.1.val.2.2 && z.2.1) (xor (z.1.val.1 && z.2.2.1) (z.1.val.2.1 && z.2.2.2))) =
                  pull sec o1 := by
                funext ⟨t, v0, u1, v1⟩
                simp only [pull, sec, o1, mkX, Bool.false_and, Bool.xor_false]
                cases t.val.1 <;> cases t.val.2.1 <;> cases t.val.2.2 <;>
                  cases v0 <;> cases u1 <;> cases v1 <;> rfl
              rw [heq]
              exact .base _ (Or.inr ⟨o1, Or.inr rfl, rfl⟩)
  cases p4 with
  | @gate _ _ _ u1 v1 hu1 hv1 tail3 =>
    obtain ⟨φ1, a0, a1, a2, a3, hu1_eq⟩ := oracle4_aff_form hu1
    obtain ⟨φ2, b0, b1, b2, b3, hv1_eq⟩ := oracle4_aff_form hv1
    by_cases ha : a0 = true ∨ a1 = true ∨ a2 = true ∨ a3 = true
    · exact refute_factor φ1 a0 a1 a2 a3 ha (fun z => by rw [hu1_eq]) tail3
    · by_cases hb : b0 = true ∨ b1 = true ∨ b2 = true ∨ b3 = true
      · have tail3' : Program 3 (addWire oracle4Inputs (mul v1 u1)) (fun f => f = o2 ∨ f = o1) := by
          have hm : mul v1 u1 = mul u1 v1 := funext (fun x => Bool.and_comm _ _)
          rwa [hm]
        exact refute_factor φ2 b0 b1 b2 b3 hb (fun z => by rw [hv1_eq]) tail3'
      · -- Both factors depend only on `X : ZeroDiagM` → `mul u1 v1 ∈ oracle4Inputs`! Drop gate 1 and set `u0 := false`!
        have ha0 : a0 = false := by cases a0 with | false => rfl | true => exact False.elim (ha (Or.inl rfl))
        have ha1 : a1 = false := by cases a1 with | false => rfl | true => exact False.elim (ha (Or.inr (Or.inl rfl)))
        have ha2 : a2 = false := by cases a2 with | false => rfl | true => exact False.elim (ha (Or.inr (Or.inr (Or.inl rfl))))
        have ha3 : a3 = false := by cases a3 with | false => rfl | true => exact False.elim (ha (Or.inr (Or.inr (Or.inr rfl))))
        have hb0 : b0 = false := by cases b0 with | false => rfl | true => exact False.elim (hb (Or.inl rfl))
        have hb1 : b1 = false := by cases b1 with | false => rfl | true => exact False.elim (hb (Or.inr (Or.inl rfl)))
        have hb2 : b2 = false := by cases b2 with | false => rfl | true => exact False.elim (hb (Or.inr (Or.inr (Or.inl rfl))))
        have hb3 : b3 = false := by cases b3 with | false => rfl | true => exact False.elim (hb (Or.inr (Or.inr (Or.inr rfl))))
        subst ha0; subst ha1; subst ha2; subst ha3; subst hb0; subst hb1; subst hb2; subst hb3
        let Q : ABD → Prop := fun t => (t.1 && t.2.2) = false
        have hQ : FivePts Q := ⟨fun _ _ => rfl, rfl⟩
        let sec : Dom3 Q → Dom4 := fun z =>
          (⟨⟨z.1.val.1, z.1.val.2.1, false, z.1.val.2.2⟩, z.1.property⟩, false, z.2.1, z.2.2.1, z.2.2.2)
        have hsec : ∀ f, oracle4Inputs f → Aff (oracle3Inputs Q) (pull sec f) := by
          rintro f (⟨ψ, rfl⟩ | rfl | rfl | rfl | rfl)
          · exact .base _ (Or.inl ⟨fun t => ψ ⟨⟨t.val.1, t.val.2.1, false, t.val.2.2⟩, t.property⟩, rfl⟩)
          · exact .konst false
          · exact .base _ (Or.inr (Or.inl rfl))
          · exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
          · exact .base _ (Or.inr (Or.inr (Or.inr rfl)))
        have hkill : Aff (oracle3Inputs Q) (pull sec (mul u1 v1)) :=
          .base _ (Or.inl ⟨fun t => φ1 ⟨⟨t.val.1, t.val.2.1, false, t.val.2.2⟩, t.property⟩ &&
                                    φ2 ⟨⟨t.val.1, t.val.2.1, false, t.val.2.2⟩, t.property⟩,
            funext (fun ⟨t, v0, u1', v1'⟩ => by simp [pull, sec, mul, hu1_eq, hv1_eq])⟩)
        apply three_gate_oracle_lower hQ
        apply decode (discard tail3 sec hsec hkill)
        rintro f (rfl | rfl)
        · exact .base _ ⟨o2, Or.inl rfl, funext (fun ⟨t, v0, u1', v1'⟩ => by simp [pull, sec, o2])⟩
        · exact .base _ ⟨o1, Or.inr rfl, funext (fun ⟨t, v0, u1', v1'⟩ => by simp [pull, sec, o1])⟩

/-! ### 7. Main Theorems: Exact Full-Oracle Rectangular & Zero-Diagonal Batch Complexities -/

/-- **Full-Oracle Generalized Theorem G on the 12-matrix nonlinear promise `a d = 0`:**
    Even restricted to `a ∧ d = false` and given an arbitrary Boolean oracle of all entries of `A`,
    every clean subspace `W ⊆ F_2^(2×c)` of dimension `t ≤ c - 1` requires `3c - t` AND gates. -/
theorem zero_diag_oracle_theorem_G {c k : Nat} (hc : 1 ≤ c)
    (W : List (Vec (c + c))) (hW : LinIndep W) (ht : W.length ≤ c - 1) (hclean : Clean c W)
    (p : Program k (prectInputsWith (fullPOracle zeroDiagPred) c) (prectOrth zeroDiagPred c W)) :
    3 * c - W.length ≤ k := by
  have h := theorem_G_with zeroDiag_basisPoints (fullPOracle zeroDiagPred) 0
    (fun pr => by simpa using base_c1_zeroDiag_oracle pr)
    (fun pr => by simpa using base_subcase2_zeroDiag_oracle pr)
    hc W hW ht hclean p
  simpa using h

/-- **Exact lower bound `3c` for 2×2 by 2×c multiplication on `a d = 0` with full `oracle(A)`:** -/
theorem zero_diag_oracle_rect_lower {c k : Nat} (hc : 1 ≤ c)
    (p : Program k (prectInputsWith (fullPOracle zeroDiagPred) c) (prectOutputs zeroDiagPred c)) :
    3 * c ≤ k := by
  have p_orth : Program k (prectInputsWith (fullPOracle zeroDiagPred) c)
      (prectOrth zeroDiagPred c []) := by
    apply decode p
    rintro _ ⟨C, _, rfl⟩
    exact prectLin_aff_outputs C
  have hclean : Clean c [] := by
    intro ψ hψ ⟨h1, _⟩
    exact vappend_ne_zero_left hψ (vzero c) h1
  have hlb := zero_diag_oracle_theorem_G hc [] trivial (by simp) hclean p_orth
  simpa using hlb

/-- Input family for unrestricted 2×2 by 2×c multiplication with an arbitrary Boolean oracle
    of all four entries of the left matrix `X : M` (all 65,536 functions `M → Bool` free). -/
def fullOracleRectInputs (c : Nat) : Family (RectDom c) := fun f =>
  (∃ φ : M → Bool, f = fun z => φ z.1) ∨
  (∃ j : Fin c, f = fun z => z.2.1 j) ∨
  (∃ j : Fin c, f = fun z => z.2.2 j)

/-- **Exact lower bound `MC(⟨2, 2, c⟩ | oracle(A)) ≥ 3c` for all `c ≥ 1`:**
    Even with all 65,536 Boolean functions of the left 2×2 matrix `A` provided at zero cost,
    computing `A · Y` (`Y : 2×c`) requires at least `3c` unrestricted AND gates. -/
theorem full_oracle_batch_lower {c k : Nat} (hc : 1 ≤ c)
    (p : Program k (fullOracleRectInputs c) (rectOutputs c)) : 3 * c ≤ k := by
  let emb : PRectDom zeroDiagPred c → RectDom c := fun z => (z.1.val, z.2)
  have hp_pull := programPull p emb (C := prectInputsWith (fullPOracle zeroDiagPred) c) (by
    rintro f (⟨φ, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact .base _ (Or.inl ⟨fun x => φ x.val, trivial, rfl⟩)
    · exact .base _ (Or.inr (Or.inl ⟨j, rfl⟩))
    · exact .base _ (Or.inr (Or.inr ⟨j, rfl⟩)))
  have hp_out : Program k (prectInputsWith (fullPOracle zeroDiagPred) c)
      (prectOutputs zeroDiagPred c) := by
    apply decode hp_pull
    rintro f (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact .base _ ⟨_, Or.inl ⟨j, rfl⟩, rfl⟩
    · exact .base _ ⟨_, Or.inr ⟨j, rfl⟩, rfl⟩
  exact zero_diag_oracle_rect_lower hc hp_out

/-- **Matching upper bound `MC(⟨2, 2, c⟩ | oracle(A)) ≤ 3c` for all `c`:** -/
theorem full_oracle_batch_upper (c : Nat) :
    Program (3 * c) (fullOracleRectInputs c) (rectOutputs c) := by
  let cols : List (ShareUpper.Column (RectDom c)) :=
    (List.finRange c).map (fun j =>
      ⟨fun z => z.1.b, fun z => z.1.c, fun z => z.2.1 j, fun z => z.2.2 j⟩)
  have hlen : cols.length = c := by simp [cols]
  have hp := ShareUpper.with_shared_product
    (K := fullOracleRectInputs c)
    (a := fun z : RectDom c => z.1.a) (d := fun z : RectDom c => z.1.d)
    (.base _ (Or.inl ⟨fun X => X.a, rfl⟩))
    (.base _ (Or.inl ⟨fun X => X.d, rfl⟩))
    (.base _ (Or.inl ⟨fun X => X.a && X.d, rfl⟩))
    cols
    (fun w hw => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
      exact ⟨.base _ (Or.inl ⟨fun X => X.b, rfl⟩),
             .base _ (Or.inl ⟨fun X => X.c, rfl⟩),
             .base _ (Or.inr (Or.inl ⟨j, rfl⟩)),
             .base _ (Or.inr (Or.inr ⟨j, rfl⟩))⟩)
  rw [hlen] at hp
  apply decode hp
  rintro f (⟨j, rfl⟩ | ⟨j, rfl⟩)
  · exact .base _ ⟨⟨fun z => z.1.b, fun z => z.1.c, fun z => z.2.1 j, fun z => z.2.2 j⟩,
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, Or.inl rfl⟩
  · exact .base _ ⟨⟨fun z => z.1.b, fun z => z.1.c, fun z => z.2.1 j, fun z => z.2.2 j⟩,
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, Or.inr rfl⟩

/-- Input family for a single 2×2 binary matrix product `AB` with an arbitrary oracle of `A`. -/
def fullOracleSingleInputs : Family MatrixLower.Domain := fun f =>
  (∃ φ : M → Bool, f = fun z => φ z.1) ∨ MatrixLower.ports Prod.snd f

/-- **Exact Single-Product Full-Oracle Theorem: `MC(AB | oracle(A)) = 6`:**
    Even with an arbitrary Boolean oracle of all four entries of `A` free, computing `AB`
    requires at least 6 AND gates, and 6 AND gates suffice. -/
theorem full_oracle_single_exact :
    Program 6 fullOracleSingleInputs MatrixLower.outputs ∧
    ∀ k, Program k fullOracleSingleInputs MatrixLower.outputs → 6 ≤ k := by
  constructor
  · let toRect : MatrixLower.Domain → RectDom 2 := fun z =>
      (z.1,
       fun i => if i.val == 0 then z.2.a else z.2.b,
       fun i => if i.val == 0 then z.2.c else z.2.d)
    have hp := programPull (full_oracle_batch_upper 2) toRect (C := fullOracleSingleInputs) (by
      rintro f (⟨φ, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact .base _ (Or.inl ⟨φ, rfl⟩)
      · match j with
        | ⟨0, _⟩ => exact .base _ (Or.inr (Or.inl rfl))
        | ⟨1, _⟩ => exact .base _ (Or.inr (Or.inr (Or.inl rfl)))
      · match j with
        | ⟨0, _⟩ => exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | ⟨1, _⟩ => exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    apply decode hp
    rintro f (rfl | rfl | rfl | rfl)
    · exact .base _ ⟨_, Or.inl ⟨⟨0, by omega⟩, rfl⟩, rfl⟩
    · exact .base _ ⟨_, Or.inl ⟨⟨1, by omega⟩, rfl⟩, rfl⟩
    · exact .base _ ⟨_, Or.inr ⟨⟨0, by omega⟩, rfl⟩, rfl⟩
    · exact .base _ ⟨_, Or.inr ⟨⟨1, by omega⟩, rfl⟩, rfl⟩
  · intro k p
    let fromRect : RectDom 2 → MatrixLower.Domain := fun z =>
      (z.1, ⟨z.2.1 ⟨0, by omega⟩, z.2.1 ⟨1, by omega⟩, z.2.2 ⟨0, by omega⟩, z.2.2 ⟨1, by omega⟩⟩)
    have hp := programPull p fromRect (C := fullOracleRectInputs 2) (by
      rintro f (⟨φ, rfl⟩ | hB)
      · exact .base _ (Or.inl ⟨φ, rfl⟩)
      · rcases hB with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inr (Or.inl ⟨⟨0, by omega⟩, rfl⟩))
        · exact .base _ (Or.inr (Or.inl ⟨⟨1, by omega⟩, rfl⟩))
        · exact .base _ (Or.inr (Or.inr ⟨⟨0, by omega⟩, rfl⟩))
        · exact .base _ (Or.inr (Or.inr ⟨⟨1, by omega⟩, rfl⟩)))
    have hp_out : Program k (fullOracleRectInputs 2) (rectOutputs 2) := by
      apply decode hp
      rintro f (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · match j with
        | ⟨0, _⟩ => exact .base _ ⟨_, Or.inl rfl, rfl⟩
        | ⟨1, _⟩ => exact .base _ ⟨_, Or.inr (Or.inl rfl), rfl⟩
      · match j with
        | ⟨0, _⟩ => exact .base _ ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        | ⟨1, _⟩ => exact .base _ ⟨_, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    exact full_oracle_batch_lower (c := 2) (by omega) hp_out

/-! #### Exact `6s` complexity on the `12^s` nonlinear zero-diagonal batch promise -/

/-- Promised domain of `s` binary 2×2 matrix products `(A₀ B₀, …, A_{s-1} B_{s-1})`
    where every left matrix satisfies the nonlinear promise `(Aᵢ)₁₁ ∧ (Aᵢ)₂₂ = false`
    (cardinality `12^s` left-matrix tuples). -/
structure ZeroDiagBatchDom (s : Nat) where
  A : Fin s → M
  B : Fin s → M
  zeroDiag : ∀ i : Fin s, ((A i).a && (A i).d) = false

def zeroDiagBatchInputs (s : Nat) : Family (ZeroDiagBatchDom s) := fun f =>
  (∃ i : Fin s, MatrixLower.ports (fun z => z.A i) f) ∨
  (∃ i : Fin s, MatrixLower.ports (fun z => z.B i) f)

def zeroDiagBatchOutputs (s : Nat) : Family (ZeroDiagBatchDom s) := fun f =>
  ∃ i : Fin s, MatrixLower.ports (fun z => multiply (z.A i) (z.B i)) f

/-- **Exact lower bound `6s` on the `12^s` zero-diagonal batch promise (all `s ≥ 1`):** -/
theorem zero_diag_batch_lower {s k : Nat} (hs : 1 ≤ s)
    (p : Program k (zeroDiagBatchInputs s) (zeroDiagBatchOutputs s)) : 6 * s ≤ k := by
  let embed : PRectDom zeroDiagPred (2 * s) → ZeroDiagBatchDom s := fun z =>
    { A := fun _ => z.1.val
      B := fun i => ⟨z.2.1 ⟨2 * i.val, by omega⟩, z.2.1 ⟨2 * i.val + 1, by omega⟩,
                     z.2.2 ⟨2 * i.val, by omega⟩, z.2.2 ⟨2 * i.val + 1, by omega⟩⟩
      zeroDiag := fun _ => z.1.property }
  have hp_pull := programPull p embed (C := prectInputsWith (fullPOracle zeroDiagPred) (2 * s)) (by
    rintro f (⟨i, hf⟩ | ⟨i, hf⟩)
    · rcases hf with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inl ⟨fun x => x.val.a, trivial, rfl⟩)
      · exact .base _ (Or.inl ⟨fun x => x.val.b, trivial, rfl⟩)
      · exact .base _ (Or.inl ⟨fun x => x.val.c, trivial, rfl⟩)
      · exact .base _ (Or.inl ⟨fun x => x.val.d, trivial, rfl⟩)
    · rcases hf with rfl | rfl | rfl | rfl
      · exact .base _ (Or.inr (Or.inl ⟨⟨2 * i.val, by omega⟩, rfl⟩))
      · exact .base _ (Or.inr (Or.inl ⟨⟨2 * i.val + 1, by omega⟩, rfl⟩))
      · exact .base _ (Or.inr (Or.inr ⟨⟨2 * i.val, by omega⟩, rfl⟩))
      · exact .base _ (Or.inr (Or.inr ⟨⟨2 * i.val + 1, by omega⟩, rfl⟩)))
  have hp_out : Program k (prectInputsWith (fullPOracle zeroDiagPred) (2 * s))
      (prectOutputs zeroDiagPred (2 * s)) := by
    apply decode hp_pull
    rintro f (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · let idx : Fin s := ⟨j.val / 2, by omega⟩
      by_cases heven : j.val % 2 = 0
      · have hj : (⟨2 * idx.val, by omega⟩ : Fin (2 * s)) = j := Fin.ext (by simp [idx]; omega)
        refine .base _ ⟨fun z => (multiply (z.A idx) (z.B idx)).a, ⟨idx, Or.inl rfl⟩, ?_⟩
        funext z; simp [pull, embed, multiply, Matrix.dot, hj]
      · have hj : (⟨2 * idx.val + 1, by omega⟩ : Fin (2 * s)) = j := Fin.ext (by simp [idx]; omega)
        refine .base _ ⟨fun z => (multiply (z.A idx) (z.B idx)).b, ⟨idx, Or.inr (Or.inl rfl)⟩, ?_⟩
        funext z; simp [pull, embed, multiply, Matrix.dot, hj]
    · let idx : Fin s := ⟨j.val / 2, by omega⟩
      by_cases heven : j.val % 2 = 0
      · have hj : (⟨2 * idx.val, by omega⟩ : Fin (2 * s)) = j := Fin.ext (by simp [idx]; omega)
        refine .base _ ⟨fun z => (multiply (z.A idx) (z.B idx)).c, ⟨idx, Or.inr (Or.inr (Or.inl rfl))⟩, ?_⟩
        funext z; simp [pull, embed, multiply, Matrix.dot, hj]
      · have hj : (⟨2 * idx.val + 1, by omega⟩ : Fin (2 * s)) = j := Fin.ext (by simp [idx]; omega)
        refine .base _ ⟨fun z => (multiply (z.A idx) (z.B idx)).d, ⟨idx, Or.inr (Or.inr (Or.inr rfl))⟩, ?_⟩
        funext z; simp [pull, embed, multiply, Matrix.dot, hj]
  have hlb := zero_diag_oracle_rect_lower (c := 2 * s) (by omega) hp_out
  omega

/-- **Matching upper bound `6s` on the `12^s` zero-diagonal batch promise (all `s`):** -/
theorem zero_diag_batch_upper (s : Nat) :
    Program (6 * s) (zeroDiagBatchInputs s) (zeroDiagBatchOutputs s) := by
  let col0 (i : Fin s) : ShareUpper.VariableColumn (ZeroDiagBatchDom s) :=
    { b := fun z => (z.A i).b, c := fun z => (z.A i).c,
      u := fun z => (z.B i).a, v := fun z => (z.B i).c,
      a := fun z => (z.A i).a, d := fun z => (z.A i).d }
  let col1 (i : Fin s) : ShareUpper.VariableColumn (ZeroDiagBatchDom s) :=
    { b := fun z => (z.A i).b, c := fun z => (z.A i).c,
      u := fun z => (z.B i).b, v := fun z => (z.B i).d,
      a := fun z => (z.A i).a, d := fun z => (z.A i).d }
  let cols : List (ShareUpper.VariableColumn (ZeroDiagBatchDom s)) :=
    (List.finRange s).flatMap (fun i => [col0 i, col1 i])
  have hlen : cols.length = 2 * s := by
    have h1 := flatMap_pair_length col0 col1 (List.finRange s)
    simpa [cols] using h1
  have hp := ShareUpper.batch_with_available_products (K := zeroDiagBatchInputs s) cols
    (fun w hw => by
      obtain ⟨i, _, hwi⟩ := List.mem_flatMap.mp hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwi
      have hzero : mul (fun z : ZeroDiagBatchDom s => (z.A i).a) (fun z => (z.A i).d) =
          fun _ => false := funext (fun z => z.zeroDiag i)
      rcases hwi with rfl | rfl
      · exact ⟨.base _ (Or.inl ⟨i, Or.inl rfl⟩),
               .base _ (Or.inl ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩),
               hzero ▸ .konst false,
               .base _ (Or.inl ⟨i, Or.inr (Or.inl rfl)⟩),
               .base _ (Or.inl ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩),
               .base _ (Or.inr ⟨i, Or.inl rfl⟩),
               .base _ (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)⟩
      · exact ⟨.base _ (Or.inl ⟨i, Or.inl rfl⟩),
               .base _ (Or.inl ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩),
               hzero ▸ .konst false,
               .base _ (Or.inl ⟨i, Or.inr (Or.inl rfl)⟩),
               .base _ (Or.inl ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩),
               .base _ (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩),
               .base _ (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩)⟩)
  have hmul : 3 * cols.length = 6 * s := by omega
  rw [hmul] at hp
  apply decode hp
  rintro f ⟨i, hf⟩
  rcases hf with rfl | rfl | rfl | rfl
  · exact .base _ ⟨col0 i, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.Mem.head _⟩, Or.inl rfl⟩
  · exact .base _ ⟨col1 i, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.Mem.tail _ (List.Mem.head _)⟩, Or.inl rfl⟩
  · exact .base _ ⟨col0 i, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.Mem.head _⟩, Or.inr rfl⟩
  · exact .base _ ⟨col1 i, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.Mem.tail _ (List.Mem.head _)⟩, Or.inr rfl⟩

/-! #### The 192/256 (75%) nonlinear pair promise `S₁₉₂ = {(A, A') : a d = 0}` -/

structure Promise192Dom where
  A : M
  A' : M
  B : M
  C : M
  zeroLeft : (A.a && A.d) = false

def promise192Inputs : Family Promise192Dom := fun f =>
  MatrixLower.ports (fun z => z.A) f ∨
  MatrixLower.ports (fun z => z.A') f ∨
  MatrixLower.ports (fun z => z.B) f ∨
  MatrixLower.ports (fun z => z.C) f

def promise192Outputs : Family Promise192Dom := fun f =>
  MatrixLower.ports (fun z => multiply z.A z.B) f ∨
  MatrixLower.ports (fun z => multiply z.A' z.C) f

/-- **13-AND circuit on 192/256 (75%) of all `(A, A')` pairs (`a d = 0`):**
    6 gates for `AB` (via `zero_diag_batch_upper 1`) + 7 gates for `A'C` (via Strassen). -/
theorem promise_192_upper : Program 13 promise192Inputs promise192Outputs := by
  let proj1 : Promise192Dom → ZeroDiagBatchDom 1 := fun z =>
    { A := fun _ => z.A, B := fun _ => z.B, zeroDiag := fun _ => z.zeroLeft }
  have p6 : Program 6 promise192Inputs (fun f => MatrixLower.ports (fun z => multiply z.A z.B) f) := by
    have hp := programPull (zero_diag_batch_upper 1) proj1 (C := promise192Inputs) (by
      rintro f (⟨_, hf⟩ | ⟨_, hf⟩)
      · rcases hf with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inl (Or.inl rfl))
        · exact .base _ (Or.inl (Or.inr (Or.inl rfl)))
        · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
        · exact .base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      · rcases hf with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inr (Or.inr (Or.inl (Or.inl rfl))))
        · exact .base _ (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl rfl)))))
        · exact .base _ (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))
        · exact .base _ (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))))
    apply decode hp
    rintro f (rfl | rfl | rfl | rfl)
    · exact .base _ ⟨_, ⟨⟨0, by omega⟩, Or.inl rfl⟩, rfl⟩
    · exact .base _ ⟨_, ⟨⟨0, by omega⟩, Or.inr (Or.inl rfl)⟩, rfl⟩
    · exact .base _ ⟨_, ⟨⟨0, by omega⟩, Or.inr (Or.inr (Or.inl rfl))⟩, rfl⟩
    · exact .base _ ⟨_, ⟨⟨0, by omega⟩, Or.inr (Or.inr (Or.inr rfl))⟩, rfl⟩
  let proj2 : Promise192Dom → MatrixLower.Domain := fun z => (z.A', z.C)
  have p7 : Program 7 promise192Inputs (fun f => MatrixLower.ports (fun z => multiply z.A' z.C) f) := by
    have hp := programPull MatrixExact.seven_gate_circuit proj2 (C := promise192Inputs) (by
      rintro f (hf | hf)
      · rcases hf with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inr (Or.inl (Or.inl rfl)))
        · exact .base _ (Or.inr (Or.inl (Or.inr (Or.inl rfl))))
        · exact .base _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
        · exact .base _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
      · rcases hf with rfl | rfl | rfl | rfl
        · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    apply decode hp
    rintro f (rfl | rfl | rfl | rfl)
    · exact .base _ ⟨_, Or.inl rfl, rfl⟩
    · exact .base _ ⟨_, Or.inr (Or.inl rfl), rfl⟩
    · exact .base _ ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact .base _ ⟨_, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  exact decode (CopyUpper.join p6 p7) (fun f hf => .base f hf)

/-- Exact cardinalities: 12 matrices satisfy `a d = 0`, giving `192 = 12 × 16` pairs out of 256. -/
theorem count_12_zero_diag :
    ((List.finRange 16).filter (fun n =>
      let a := (n.val / 8) % 2 == 1
      let d := n.val % 2 == 1
      !(a && d))).length = 12 := by decide

theorem count_192_pairs :
    ((List.finRange 16).foldl (fun acc (i : Fin 16) =>
      let a := (i.val / 8) % 2 == 1
      let d := i.val % 2 == 1
      acc + if !(a && d) then 16 else 0) 0) = 192 := by decide

#print axioms zero_diag_oracle_theorem_G
#print axioms zero_diag_oracle_rect_lower
#print axioms full_oracle_batch_lower
#print axioms full_oracle_batch_upper
#print axioms full_oracle_single_exact
#print axioms zero_diag_batch_lower
#print axioms zero_diag_batch_upper
#print axioms promise_192_upper
#print axioms count_12_zero_diag
#print axioms count_192_pairs

end BeyondStrassen.FullOracleBatchLower
