import PrivateVariables

namespace PrivateVariables

/-- Set all private inputs to functions of the public assignment. -/
def liftSection {U : Type} {n : Nat} (v : U → Bits n) (u : U) : U × Bits n := (u, v u)

theorem at_zero_section {U : Type} {k C outs} (p : Program k (Mixed 0 C) outs) :
    Program k C (outs.map (pull (liftSection (fun _ : U => zero 0)))) := by
  apply p.transport
  rintro f ⟨a,m,ha,rfl⟩
  have e : pull (liftSection (fun _ : U => zero 0)) (mix 0 a m) = a := by
    funext u; simp [pull,liftSection,mix,dot]
  rw [e]; exact ha

/-- Project one private pivot and remember how *all* readouts are transformed. -/
theorem cut_section {U : Type} {n : Nat} {m : Bits (n+1)} (piv : Pivot n m)
    {C : (U → Bool) → Prop} {a b : U → Bool} {c : U → Bits (n+1)}
    (ha : Aff C a) (surj : ∀ t, ∃ u, c u = t) {k w outs}
    (kill : ∀ d, mix (n+1) a m d = false → w d = false)
    (tail : Program k (fun j => Mixed (n+1) C j ∨ j = w) outs)
    (mem : (fun p : U × Bits (n+1) => target (n+1) b c p.1 p.2) ∈ outs) :
    ∃ b' c', (∀ t, ∃ u, c' u = t) ∧
      (fun z : U × Bits n => target n b' c' z.1 z.2) ∈ outs.map (pull (chart piv a)) ∧
      Program k (Mixed n C) (outs.map (pull (chart piv a))) := by
  refine ⟨fun u => xor (b u) ((piv.coeffs (c u)).1 && a u),_,chart_surjective piv c surj,?_,?_⟩
  · apply List.mem_map.mpr
    exact ⟨_,mem,funext (chart_target piv a b c)⟩
  · apply tail.transport
    rintro j (hj|hw)
    · exact chart_mix piv ha j hj
    · rw [hw]
      have he : pull (chart piv a) w = fun _ => false :=
        funext (fun z => kill _ (chart_kill piv a z))
      rw [he]
      exact .const false

theorem compose_section {U : Type} {n : Nat} {m : Bits (n+1)} (piv : Pivot n m)
    (a : U → Bool) (v : U → Bits n) (outs : List (U × Bits (n+1) → Bool)) :
    (outs.map (pull (chart piv a))).map (pull (liftSection v)) =
      outs.map (pull (liftSection (fun u => (chart piv a (liftSection v u)).2))) := by
  rw [List.map_map]
  rfl

/-- Elimination preserves a private section for the complete output list.
    Nonlinear and mixed readouts are allowed on that list. No complexity cost
    for the section is needed: the returned circuit realizes its pullback. -/
theorem eliminate_section {U : Type} (k n : Nat) (C : (U → Bool) → Prop)
    (b : U → Bool) (c : U → Bits n) (surj : ∀ t, ∃ u, c u = t)
    (outs : List (U × Bits n → Bool))
    (mem : (fun p : U × Bits n => target n b c p.1 p.2) ∈ outs)
    (p : Program k (Mixed n C) outs) :
    ∃ (r : Nat) (v : U → Bits n), k = n + r ∧ Program r C (outs.map (pull (liftSection v))) := by
  induction k generalizing n C b c outs with
  | zero =>
    cases n with
    | zero => exact ⟨0,_,rfl,at_zero_section p⟩
    | succ n =>
      cases p with
      | done hd => exact False.elim (target_not_affine b c surj (hd _ mem))
  | succ k ih =>
    cases n with
    | zero => exact ⟨_,_,by omega,at_zero_section p⟩
    | succ n =>
      cases p with
      | @gate _ _ _ f g hf hg tail =>
        obtain ⟨a,m,ha,ef⟩ := hf.split _
        obtain ⟨e,s,he,eg⟩ := hg.split _
        subst f; subst g
        rcases find_pivot n m with hm | hp
        · rcases find_pivot n s with hs | hp
          · rw [hm,hs] at tail
            have pp := public_gate _ tail
            obtain ⟨r,v,hr,pr⟩ := ih _ _ b c surj outs mem pp
            exact ⟨r+1,v,by omega,Program.gate ha he pr⟩
          · obtain ⟨piv⟩ := hp
            obtain ⟨b',c',sc,mem',pp⟩ := cut_section piv he surj
              (fun d hd => by change (_ && mix _ e s d) = false; rw [hd]; simp) tail mem
            obtain ⟨r,v,hr,pr⟩ := ih _ _ b' c' sc _ mem' pp
            rw [compose_section] at pr
            exact ⟨r,_,by omega,pr⟩
        · obtain ⟨piv⟩ := hp
          obtain ⟨b',c',sc,mem',pp⟩ := cut_section piv ha surj
            (fun d hd => by change (mix _ a m d && _) = false; rw [hd]; simp) tail mem
          obtain ⟨r,v,hr,pr⟩ := ih _ _ b' c' sc _ mem' pp
          rw [compose_section] at pr
          exact ⟨r,_,by omega,pr⟩

#print axioms eliminate_section
end PrivateVariables

namespace PrivateVariables

abbrev GuardPub (Z : Type) := (Z × Bits 2) × Bits 2
abbrev GuardDomain (Z : Type) := GuardPub Z × Bits 4

def masked {Z : Type} (j : Bool × (Z → Bool)) (u : GuardPub Z) : Bool :=
  xor (j.2 u.1.1) (j.1 && dot 2 u.1.2 u.2)

def guardedOuts {Z : Type} (b : GuardPub Z → Bool) (c : GuardPub Z → Bits 4)
    (offset : Z → Bool) (items : List (Bool × (Z → Bool))) :
    List (GuardDomain Z → Bool) :=
  (fun z => target 4 b c z.1 z.2) :: (fun z => masked (true,offset) z.1) ::
    items.map (fun j z => masked j z.1)

/-- After deleting the four private coordinates at the first scalar, delete
    the remaining two at the masked scalar. Restricting x to zero recovers
    every protected output, even when the nonlinear sections depend on Z. -/
theorem peel_six {Z : Type} [Nonempty Z] {k : Nat} (C : (Z → Bool) → Prop)
    (b : GuardPub Z → Bool) (c : GuardPub Z → Bits 4)
    (offset : Z → Bool) (items : List (Bool × (Z → Bool))) (surj : ∀ t, ∃ u, c u = t)
    (p : Program k (Mixed 4 (Mixed 2 (Mixed 2 C))) (guardedOuts b c offset items)) :
    ∃ r, k = 6 + r ∧ Program r C (items.map Prod.snd) := by
  obtain ⟨t,v,ht,p₁⟩ := eliminate_section k 4 _ b c surj _ (List.Mem.head _) p
  let mids := masked (true,offset) :: items.map masked
  have pmid : Program t (Mixed 2 (Mixed 2 C)) mids := by
    apply p₁.outputs
    intro f hf
    change f ∈ masked (true,offset) :: items.map masked at hf
    apply List.Mem.tail
    simp only [List.map_cons,List.map_map]
    exact hf
  have surj₂ (y : Bits 2) : ∃ z : Z × Bits 2, z.2 = y := by
    obtain ⟨o⟩ := ‹Nonempty Z›
    exact ⟨(o,y),rfl⟩
  have mem : (fun z : GuardPub Z => target 2 (fun u => offset u.1)
      Prod.snd z.1 z.2) ∈ mids := by
    change _ ∈ masked (true,offset) :: _
    have h : (fun z : GuardPub Z => target 2 (fun u => offset u.1)
        Prod.snd z.1 z.2) = masked (true,offset) := by
      funext z
      simp [target,masked]
    rw [h]; exact .head _
  obtain ⟨r,w,hr,p₂⟩ := eliminate_section t 2 (Mixed 2 C) _ _ surj₂ mids mem pmid
  let atGuard : Z → Z × Bits 2 := fun z => (z,zero 2)
  have move (j) (hj : Mixed 2 C j) : Aff C (pull atGuard j) := by
    rcases hj with ⟨a,m,ha,rfl⟩
    have e : pull atGuard (mix 2 a m) = a := by
      funext z; simp [pull,atGuard,mix,dot_zero_right]
    rw [e]; exact ha
  have p₃ := p₂.transport move
  refine ⟨r,by omega,?_⟩
  apply p₃.outputs
  intro f hf
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
  apply List.mem_map.mpr
  refine ⟨_,List.mem_map.mpr ⟨masked j,List.Mem.tail _ (List.mem_map.mpr ⟨j,hj,rfl⟩),rfl⟩,?_⟩
  funext z
  simp [pull,liftSection,atGuard,masked,dot_zero]

#print axioms peel_six
end PrivateVariables
