import PrivateVariables

/-! Private-variable elimination only needs full affine span of the public
coefficient image. Surjectivity is sufficient but is not necessary.

This module does not assert the missing 13-gate promise lower bound. -/
namespace PrivateVariables

/-- No nonzero linear functional is constant on the coefficient image. -/
def FullAffineSpan {U : Type} (n : Nat) (c : U → Bits n) : Prop :=
  ∀ (v : Bits n) (b : Bool), (∀ u, dot n (c u) v = b) → v = zero n

theorem dot_right_nondegenerate (n : Nat) (v : Bits n)
    (h : ∀ t, dot n t v = false) : v = zero n := by
  induction n with
  | zero => cases v; rfl
  | succ n ih =>
    rcases v with ⟨b, vs⟩
    have hb := h (true, zero n)
    simp only [dot, Bool.true_and, dot_zero, Bool.xor_false] at hb
    have hv : vs = zero n := ih vs (by
      intro t
      simpa only [dot, Bool.false_and, Bool.false_xor] using h (false, t))
    subst b
    subst vs
    rfl

theorem fullAffineSpan_of_surjective {U : Type} {n : Nat} (c : U → Bits n)
    (surj : ∀ t, ∃ u, c u = t) : FullAffineSpan n c := by
  intro v b h
  obtain ⟨u, hu⟩ := surj (zero n)
  have hb : b = false := by
    have hh := h u
    rw [hu, dot_zero] at hh
    exact hh.symm
  apply dot_right_nondegenerate n v
  intro t
  obtain ⟨u, hu⟩ := surj t
  simpa only [hu, hb] using h u

theorem dot_left_injective (n : Nat) (a b : Bits n)
    (h : ∀ v, dot n a v = dot n b v) : a = b := by
  induction n with
  | zero => cases a; cases b; rfl
  | succ n ih =>
    rcases a with ⟨a, as⟩
    rcases b with ⟨b, bs⟩
    have hab := h (true, zero n)
    simp only [dot, Bool.and_true, dot_zero_right, Bool.xor_false] at hab
    have ht : as = bs := ih as bs (by
      intro v
      simpa only [dot, Bool.and_false, Bool.false_xor] using h (false, v))
    cases hab
    cases ht
    rfl

theorem dot_commutes (n : Nat) (a b : Bits n) : dot n a b = dot n b a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases a with ⟨a, as⟩
    rcases b with ⟨b, bs⟩
    simp only [dot, ih, Bool.and_comm]

/-- The union of two distinct linear hyperplanes affinely spans the entire
Boolean input space. Either normal is allowed to be zero. -/
theorem fullAffineSpan_union_hyperplanes (n : Nat) (s t : Bits n) (hst : s ≠ t) :
    FullAffineSpan n
      (fun x : {x : Bits n // dot n s x = false ∨ dot n t x = false} => x.val) := by
  intro v b h
  have hb := h ⟨zero n, Or.inl (dot_zero_right n s)⟩
  simp only [dot_zero] at hb
  have hb' : b = false := hb.symm
  subst b
  have hh (x : Bits n) (hx : dot n s x = false ∨ dot n t x = false) :
      dot n x v = false := h ⟨x, hx⟩
  by_cases hv : v = zero n
  · exact hv
  · have hex : ∃ z, dot n z v = true := by
      classical
      by_cases he : ∃ z, dot n z v = true
      · exact he
      · exfalso
        apply hv
        apply dot_right_nondegenerate n v
        intro z
        cases hz : dot n z v with
        | false => rfl
        | true => exact False.elim (he ⟨z, hz⟩)
    obtain ⟨z, hz⟩ := hex
    have hs : dot n s z = true := by
      cases hsz : dot n s z with
      | false =>
        have bad := hh z (Or.inl hsz)
        rw [hz] at bad
        cases bad
      | true => rfl
    have ht : dot n t z = true := by
      cases htz : dot n t z with
      | false =>
        have bad := hh z (Or.inr htz)
        rw [hz] at bad
        cases bad
      | true => rfl
    exfalso
    apply hst
    apply dot_left_injective n s t
    intro x
    have add_right (a b c : Bits n) :
        dot n a (addMask n b c) = xor (dot n a b) (dot n a c) := by
      rw [dot_commutes, dot_add, dot_commutes n b a, dot_commutes n c a]
    cases sx : dot n s x <;> cases tx : dot n t x
    · rfl
    · have hx := hh x (Or.inl sx)
      have htx : dot n t (addMask n x z) = false := by
        rw [add_right, tx, ht]
        rfl
      have bad := hh (addMask n x z) (Or.inr htx)
      rw [dot_add, hx, hz] at bad
      cases bad
    · have hx := hh x (Or.inr tx)
      have hsx : dot n s (addMask n x z) = false := by
        rw [add_right, sx, hs]
        rfl
      have bad := hh (addMask n x z) (Or.inl hsx)
      rw [dot_add, hx, hz] at bad
      cases bad
    · rfl

/-- The variable change adjoint to an onto coefficient change has trivial
kernel; no linearity assumption beyond the adjoint identity is needed. -/
theorem Pivot.vars_zero_imp {n : Nat} {m : Bits (n+1)} (piv : Pivot n m)
    (v : Bits (n+1)) (hv : piv.vars v = zero (n+1)) : v = zero (n+1) := by
  apply dot_right_nondegenerate (n+1) v
  intro t
  obtain ⟨z, hz⟩ := piv.onto t
  have hh := piv.adj z v
  rw [hv, dot_zero_right, hz] at hh
  exact hh.symm

theorem pivot_fullAffineSpan {U : Type} {n : Nat} {m : Bits (n+1)}
    (piv : Pivot n m) (c : U → Bits (n+1)) (span : FullAffineSpan (n+1) c) :
    FullAffineSpan (n+1) (fun u => piv.coeffs (c u)) := by
  intro v b h
  apply piv.vars_zero_imp v
  apply span (piv.vars v) b
  intro u
  rw [piv.adj]
  exact h u

theorem reduced_fullAffineSpan {U : Type} (n : Nat) (c : U → Bits (n+1))
    (m : Bits n) (span : FullAffineSpan (n+1) c) :
    FullAffineSpan n (fun u => update n (c u).1 m (c u).2) := by
  intro v b h
  have hh : (dot n m v, v) = zero (n+1) := by
    apply span (dot n m v, v) b
    intro u
    have hu := h u
    rw [dot_update] at hu
    change xor ((c u).1 && dot n m v) (dot n (c u).2 v) = b
    rw [Bool.xor_comm]
    exact hu
  exact congrArg Prod.snd hh

theorem chart_fullAffineSpan {U : Type} {n : Nat} {m : Bits (n+1)}
    (piv : Pivot n m) (c : U → Bits (n+1)) (span : FullAffineSpan (n+1) c) :
    FullAffineSpan n (fun u => update n (piv.coeffs (c u)).1
      (piv.coeffs m).2 (piv.coeffs (c u)).2) :=
  reduced_fullAffineSpan n _ _ (pivot_fullAffineSpan piv c span)

theorem target_not_affine_of_fullAffineSpan {U : Type} {n C}
    (b : U → Bool) (c : U → Bits (n+1)) (span : FullAffineSpan (n+1) c) :
    ¬ Aff (Mixed (n+1) C) (fun p => target (n+1) b c p.1 p.2) := by
  intro hf
  obtain ⟨e, m, _, he⟩ := hf.split (n+1)
  rcases m with ⟨t, ts⟩
  have hc : ∀ u, dot (n+1) (c u) (true, zero n) = t := by
    intro u
    have h0 := congrFun he (u, (false, zero n))
    have h1 := congrFun he (u, (true, zero n))
    simp only [target, mix, dot, dot_zero_right, Bool.and_false,
      Bool.and_true, Bool.xor_false] at h0 h1 ⊢
    cases hb : b u <;> cases he' : e u <;> cases hc' : (c u).1 <;> cases t <;>
      simp [hb, he', hc'] at h0 h1 ⊢
  have hh := span (true, zero n) t hc
  have ht : true = false := congrArg Prod.fst hh
  cases ht

theorem cut_private_of_fullAffineSpan {U : Type} {n : Nat} {m : Bits (n+1)}
    (piv : Pivot n m) {C : (U → Bool) → Prop}
    (a b h : U → Bool) (c : U → Bits (n+1))
    (ha : Aff C a) (span : FullAffineSpan (n+1) c) {k w}
    (kill : ∀ d, mix (n+1) a m d = false → w d = false)
    (tail : Program k (fun j => Mixed (n+1) C j ∨ j = w) (pair (n+1) b c h)) :
    ∃ b' c', FullAffineSpan n c' ∧ Program k (Mixed n C) (pair n b' c' h) := by
  refine ⟨fun u => xor (b u) ((piv.coeffs (c u)).1 && a u), _,
    chart_fullAffineSpan piv c span, ?_⟩
  have q : Program k (Mixed n C) ((pair (n+1) b c h).map (pull (chart piv a))) := by
    apply tail.transport
    rintro j (hj | hw)
    · exact chart_mix piv ha j hj
    · rw [hw]
      have he : pull (chart piv a) w = fun _ => false :=
        funext (fun z => kill _ (chart_kill piv a z))
      rw [he]
      exact .const false
  have he := funext (chart_target piv a b c)
  change (fun z : U × Bits n => target (n+1) b c z.1 (chart piv a z).2) = _ at he
  change Program k (Mixed n C)
    [fun z => target (n+1) b c z.1 (chart piv a z).2, fun z => h z.1] at q
  rw [he] at q
  exact q

/-- Every private variable costs one gate, assuming only full affine span of
the public coefficients. Nonlinear public offsets and intermediate reuse are
allowed, exactly as in `eliminate_private`. -/
theorem eliminate_private_of_fullAffineSpan {U : Type} (k n : Nat)
    (C : (U → Bool) → Prop) (b h : U → Bool) (c : U → Bits n)
    (span : FullAffineSpan n c) (p : Program k (Mixed n C) (pair n b c h)) :
    ∃ r, k = n + r ∧ Program r C [h] := by
  induction k generalizing n C b c with
  | zero =>
    cases n with
    | zero => exact ⟨0, rfl, at_zero p⟩
    | succ n =>
      cases p with
      | done hd =>
        exact False.elim (target_not_affine_of_fullAffineSpan b c span (hd _ (.head _)))
  | succ k ih =>
    cases n with
    | zero => exact ⟨_, by omega, at_zero p⟩
    | succ n =>
      cases p with
      | @gate _ _ _ f g hf hg tail =>
        obtain ⟨a, m, ha, ef⟩ := hf.split _
        obtain ⟨e, s, he, eg⟩ := hg.split _
        subst f
        subst g
        rcases find_pivot n m with hm | hp
        · rcases find_pivot n s with hs | hp
          · rw [hm, hs] at tail
            have pp := public_gate _ tail
            obtain ⟨r, hr, pr⟩ := ih _ _ b c span pp
            exact ⟨r+1, by omega, Program.gate ha he pr⟩
          · obtain ⟨piv⟩ := hp
            obtain ⟨b', c', sc, pp⟩ := cut_private_of_fullAffineSpan piv e b h c he span
              (fun d hd => by change (_ && mix _ e s d) = false; rw [hd]; simp) tail
            obtain ⟨r, hr, pr⟩ := ih _ _ b' c' sc pp
            exact ⟨r, by omega, pr⟩
        · obtain ⟨piv⟩ := hp
          obtain ⟨b', c', sc, pp⟩ := cut_private_of_fullAffineSpan piv a b h c ha span
            (fun d hd => by change (mix _ a m d && _) = false; rw [hd]; simp) tail
          obtain ⟨r, hr, pr⟩ := ih _ _ b' c' sc pp
          exact ⟨r, by omega, pr⟩

#print axioms fullAffineSpan_of_surjective
#print axioms chart_fullAffineSpan
#print axioms fullAffineSpan_union_hyperplanes
#print axioms eliminate_private_of_fullAffineSpan
end PrivateVariables
