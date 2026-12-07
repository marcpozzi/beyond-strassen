import GuardedErasure

/-! Multi-output private-variable elimination (generalizing `eliminate_section` to
    arbitrary lists of outputs whose combined coefficient vectors on the private
    variables are linearly independent modulo constants). -/
namespace PrivateVariables

def MultiIndep {U : Type} (n : Nat) (ts : List ((U → Bool) × (U → Bits n))) : Prop :=
  ∀ v : Bits n, v ≠ zero n → ∃ tc ∈ ts, ∃ u₁ u₂ : U, dot n (tc.2 u₁) v ≠ dot n (tc.2 u₂) v

private theorem dot_eq_false_all {n : Nat} {v : Bits n} (h : ∀ t : Bits n, dot n t v = false) :
    v = zero n := by
  induction n with
  | zero => cases v; rfl
  | succ n ih =>
    rcases v with ⟨b, bs⟩
    have hb : b = false := by
      have h0 := h (true, zero n)
      simpa [dot, dot_zero] using h0
    have hbs : bs = zero n := by
      apply ih
      intro t
      have h1 := h (false, t)
      simpa [dot] using h1
    simp [zero, hb, hbs]

private theorem pivot_vars_ne_zero {n : Nat} {m : Bits (n + 1)} (piv : Pivot n m)
    {v : Bits (n + 1)} (hv : v ≠ zero (n + 1)) : piv.vars v ≠ zero (n + 1) := by
  intro heq
  apply hv
  apply dot_eq_false_all
  intro t
  obtain ⟨z, hz⟩ := piv.onto t
  have h1 := piv.adj z v
  rw [heq, dot_zero_right, hz] at h1
  exact h1.symm

private theorem multi_not_all_affine {U : Type} {n : Nat} {C : (U → Bool) → Prop}
    (ts : List ((U → Bool) × (U → Bits (n + 1)))) (indep : MultiIndep (n + 1) ts)
    (allAff : ∀ tc ∈ ts, Aff (Mixed (n + 1) C) (fun p => target (n + 1) tc.1 tc.2 p.1 p.2)) :
    False := by
  let v : Bits (n + 1) := (true, zero n)
  have hv : v ≠ zero (n + 1) := by
    intro h
    exact Bool.noConfusion (congrArg Prod.fst h)
  obtain ⟨tc, htc, u₁, u₂, hne⟩ := indep v hv
  obtain ⟨e, w, _, he⟩ := (allAff tc htc).split (n + 1)
  have at_u : ∀ u : U, dot (n + 1) (tc.2 u) v = dot (n + 1) w v := by
    intro u
    have h0 := congrFun he (u, zero (n + 1))
    have h1 := congrFun he (u, v)
    simp only [target, mix, dot_zero_right, Bool.xor_false] at h0 h1
    rw [h0] at h1
    generalize e u = eu at h1
    generalize dot (n + 1) (tc.2 u) v = x at h1 ⊢
    generalize dot (n + 1) w v = y at h1 ⊢
    cases eu <;> cases x <;> cases y <;> simp_all
  exact hne ((at_u u₁).trans (at_u u₂).symm)

private def stepTargets {U : Type} {n : Nat} {m : Bits (n + 1)} (piv : Pivot n m) (a : U → Bool)
    (ts : List ((U → Bool) × (U → Bits (n + 1)))) : List ((U → Bool) × (U → Bits n)) :=
  ts.map (fun tc =>
    (fun u => xor (tc.1 u) ((piv.coeffs (tc.2 u)).1 && a u),
     fun u => update n (piv.coeffs (tc.2 u)).1 (piv.coeffs m).2 (piv.coeffs (tc.2 u)).2))

private theorem chart_multi_indep {U : Type} {n : Nat} {m : Bits (n + 1)} (piv : Pivot n m)
    (a : U → Bool) (ts : List ((U → Bool) × (U → Bits (n + 1))))
    (indep : MultiIndep (n + 1) ts) :
    MultiIndep n (stepTargets piv a ts) := by
  intro w hw
  let v0 : Bits (n + 1) := (dot n (piv.coeffs m).2 w, w)
  have hv0 : v0 ≠ zero (n + 1) := by
    intro heq
    apply hw
    exact congrArg Prod.snd heq
  have hv : piv.vars v0 ≠ zero (n + 1) := pivot_vars_ne_zero piv hv0
  obtain ⟨tc, htc, u₁, u₂, hne⟩ := indep (piv.vars v0) hv
  refine ⟨(fun u => xor (tc.1 u) ((piv.coeffs (tc.2 u)).1 && a u),
           fun u => update n (piv.coeffs (tc.2 u)).1 (piv.coeffs m).2 (piv.coeffs (tc.2 u)).2),
          List.mem_map.mpr ⟨tc, htc, rfl⟩, u₁, u₂, ?_⟩
  have calc_dot : ∀ u : U,
      dot n (update n (piv.coeffs (tc.2 u)).1 (piv.coeffs m).2 (piv.coeffs (tc.2 u)).2) w =
      dot (n + 1) (tc.2 u) (piv.vars v0) := by
    intro u
    rw [piv.adj, dot_update]
    change xor (dot n (piv.coeffs (tc.2 u)).2 w) ((piv.coeffs (tc.2 u)).1 && dot n (piv.coeffs m).2 w) =
      xor ((piv.coeffs (tc.2 u)).1 && dot n (piv.coeffs m).2 w) (dot n (piv.coeffs (tc.2 u)).2 w)
    exact Bool.xor_comm _ _
  rw [calc_dot u₁, calc_dot u₂]
  exact hne

private theorem cut_multi_section {U : Type} {n : Nat} {m : Bits (n + 1)} (piv : Pivot n m)
    {C : (U → Bool) → Prop} {a : U → Bool}
    (ts : List ((U → Bool) × (U → Bits (n + 1))))
    (ha : Aff C a) (indep : MultiIndep (n + 1) ts) {k w outs}
    (kill : ∀ d, mix (n + 1) a m d = false → w d = false)
    (tail : Program k (fun j => Mixed (n + 1) C j ∨ j = w) outs)
    (sub : ∀ tc ∈ ts, (fun p : U × Bits (n + 1) => target (n + 1) tc.1 tc.2 p.1 p.2) ∈ outs) :
    MultiIndep n (stepTargets piv a ts) ∧
    (∀ tc ∈ stepTargets piv a ts,
      (fun z : U × Bits n => target n tc.1 tc.2 z.1 z.2) ∈ outs.map (pull (chart piv a))) ∧
    Program k (Mixed n C) (outs.map (pull (chart piv a))) := by
  refine ⟨chart_multi_indep piv a ts indep, ?_, ?_⟩
  · intro tc' htc'
    obtain ⟨tc, htc, rfl⟩ := List.mem_map.mp htc'
    apply List.mem_map.mpr
    exact ⟨_, sub tc htc, funext (chart_target piv a tc.1 tc.2)⟩
  · apply tail.transport
    rintro j (hj | hw)
    · exact chart_mix piv ha j hj
    · rw [hw]
      have he : pull (chart piv a) w = fun _ => false :=
        funext (fun z => kill _ (chart_kill piv a z))
      rw [he]
      exact .const false

/-- Multi-output private-variable elimination (unrestricted XOR-AND model):
    if `ts` contains targets whose `n` private coordinates have jointly linearly
    independent public coefficients modulo constants, then eliminating those `n`
    private coordinates saves at least `n` AND gates while preserving a section
    for the entire remaining output list `outs`. -/
theorem eliminate_multi {U : Type} (k n : Nat) (C : (U → Bool) → Prop)
    (ts : List ((U → Bool) × (U → Bits n)))
    (indep : MultiIndep n ts)
    (outs : List (U × Bits n → Bool))
    (sub : ∀ tc ∈ ts, (fun p : U × Bits n => target n tc.1 tc.2 p.1 p.2) ∈ outs)
    (p : Program k (Mixed n C) outs) :
    ∃ (r : Nat) (v : U → Bits n), k = n + r ∧ Program r C (outs.map (pull (liftSection v))) := by
  induction k generalizing n C ts outs with
  | zero =>
    cases n with
    | zero => exact ⟨0, _, rfl, at_zero_section p⟩
    | succ n =>
      cases p with
      | done hd =>
        exact False.elim (multi_not_all_affine ts indep (fun tc htc => hd _ (sub tc htc)))
  | succ k ih =>
    cases n with
    | zero => exact ⟨_, _, by omega, at_zero_section p⟩
    | succ n =>
      cases p with
      | @gate _ _ _ f g hf hg tail =>
        obtain ⟨a, m, ha, ef⟩ := hf.split _
        obtain ⟨e, s, he, eg⟩ := hg.split _
        subst f; subst g
        rcases find_pivot n m with hm | hp
        · rcases find_pivot n s with hs | hp
          · rw [hm, hs] at tail
            have pp := public_gate _ tail
            obtain ⟨r, v, hr, pr⟩ := ih _ _ ts indep outs sub pp
            exact ⟨r + 1, v, by omega, Program.gate ha he pr⟩
          · obtain ⟨piv⟩ := hp
            obtain ⟨ind', sub', pp⟩ := cut_multi_section piv ts he indep
              (fun d hd => by change (_ && mix _ e s d) = false; rw [hd]; simp) tail sub
            obtain ⟨r, v, hr, pr⟩ := ih _ _ _ ind' _ sub' pp
            rw [compose_section] at pr
            exact ⟨r, _, by omega, pr⟩
        · obtain ⟨piv⟩ := hp
          obtain ⟨ind', sub', pp⟩ := cut_multi_section piv ts ha indep
            (fun d hd => by change (mix _ a m d && _) = false; rw [hd]; simp) tail sub
          obtain ⟨r, v, hr, pr⟩ := ih _ _ _ ind' _ sub' pp
          rw [compose_section] at pr
          exact ⟨r, _, by omega, pr⟩

#print axioms eliminate_multi
end PrivateVariables
