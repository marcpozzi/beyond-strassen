import MatrixLower
import GuardedErasure

/-! Unconditional lower bound for a 2x2 binary matrix product AB when an arbitrary
    Boolean oracle of the entire bottom row (c, d) of A is provided at zero cost.
    In particular, no shared-row preprocessing (of any degree or gate count) followed
    by separate coupled-column circuits can compute AB in fewer than 7 AND gates. -/
namespace BeyondStrassen.RowOracleLower
open Restriction Matrix PrivateVariables

abbrev Dom := MatrixLower.Domain

/-- Free initial signals: every Boolean function of the bottom row (c, d) of A,
    together with the remaining six raw input bits (a, b of A and all four bits of B). -/
def rowOracleInputs (f : Signal Dom) : Prop :=
  (∃ φ : Bool × Bool → Bool, f = fun x => φ (x.1.c, x.1.d)) ∨
  f = (fun x => x.1.a) ∨ f = (fun x => x.1.b) ∨
  MatrixLower.ports Prod.snd f

private def rowSym (flipRow : Bool) : M :=
  if flipRow then ⟨true, true, false, true⟩ else ⟨true, false, false, true⟩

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

private def twistRow (fl : Bool) (q : M) (x : Dom) : Dom :=
  (multiply (adj (rowSym fl)) x.1, multiply x.2 (adj q))

private theorem twistRow_bot (fl : Bool) (q : M) (x : Dom) :
    ((twistRow fl q x).1.c, (twistRow fl q x).1.d) = (x.1.c, x.1.d) := by
  rcases x with ⟨⟨a, b, c, d⟩, B⟩
  cases fl <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem twistRow_inputs (fl : Bool) (q : M) (f : Signal Dom) (hf : rowOracleInputs f) :
    Restriction.Aff rowOracleInputs (Restriction.pull (twistRow fl q) f) := by
  have hA : MatrixLower.Ready rowOracleInputs (fun x : Dom => x.1) :=
    ⟨.base _ (Or.inr (Or.inl rfl)),
     .base _ (Or.inr (Or.inr (Or.inl rfl))),
     .base _ (Or.inl ⟨Prod.fst, rfl⟩),
     .base _ (Or.inl ⟨Prod.snd, rfl⟩)⟩
  have hB : MatrixLower.Ready rowOracleInputs (fun x : Dom => x.2) :=
    ⟨.base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
     .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
     .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
     .base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))⟩
  rcases hf with ⟨φ, rfl⟩ | rfl | rfl | hBport
  · apply Restriction.Aff.base
    left
    refine ⟨φ, funext (fun x => ?_)⟩
    change φ ((twistRow fl q x).1.c, (twistRow fl q x).1.d) = φ (x.1.c, x.1.d)
    rw [twistRow_bot]
  · exact (hA.left (adj (rowSym fl))).a
  · exact (hA.left (adj (rowSym fl))).b
  · rcases hBport with rfl | rfl | rfl | rfl
    · exact (hB.right (adj q)).a
    · exact (hB.right (adj q)).b
    · exact (hB.right (adj q)).c
    · exact (hB.right (adj q)).d

/-! ### Helper elimination chains over an arbitrary oracle of (c, d) -/

private abbrev BotPair := Bool × Bool
private def botOracle (_ : BotPair → Bool) : Prop := True

/-- Eliminate two private variables (f, h) from c*f ⊕ d*h over any oracle of (c, d). -/
private theorem elim_bot_right {k : Nat}
    (p : PrivateVariables.Program k (Mixed 2 botOracle)
      [fun z : BotPair × Bits 2 => xor (z.1.1 && z.2.1) (z.1.2 && z.2.2.1)]) :
    2 ≤ k := by
  have surj : ∀ t : Bits 2, ∃ u : BotPair, (u.1, u.2, ()) = t := by
    rintro ⟨t1, t2, ⟨⟩⟩; exact ⟨(t1, t2), rfl⟩
  have mem : (fun z : BotPair × Bits 2 => target 2 (fun _ => false)
      (fun u => (u.1, u.2, ())) z.1 z.2) ∈
      [fun z : BotPair × Bits 2 => xor (z.1.1 && z.2.1) (z.1.2 && z.2.2.1)] := by
    have h : (fun z : BotPair × Bits 2 => target 2 (fun _ => false)
        (fun u => (u.1, u.2, ())) z.1 z.2) =
        (fun z : BotPair × Bits 2 => xor (z.1.1 && z.2.1) (z.1.2 && z.2.2.1)) := by
      funext ⟨⟨c, d⟩, ⟨f, h, ⟨⟩⟩⟩
      simp [target, PrivateVariables.dot]
    rw [h]; exact .head _
  obtain ⟨r, hr, _⟩ := eliminate_section k 2 botOracle _ _ surj _ mem p
  omega

private abbrev U2 := BotPair × Bits 2

private theorem lift_mixed {U : Type} {n : Nat} {C : (U → Bool) → Prop}
    {f : U → Bool} (hf : C f) : Mixed n C (fun z => f z.1) :=
  ⟨f, zero n, .signal hf, funext (fun _ => by simp [mix, dot_zero])⟩

private theorem priv_mixed {U : Type} (n : Nat) (C : (U → Bool) → Prop) (m : Bits n) :
    Mixed n C (fun z => PrivateVariables.dot n m z.2) :=
  ⟨fun _ => false, m, .const false, funext (fun _ => by simp [mix])⟩

/-- Case 1 & Case 2: from (AB.b = af+bh, AB.d = cf+dh) and either AB.c = ce+dg or AB.a = ae+bg,
    eliminate (e, g) [+2], then (a, b) [+2], then (f, h) [+2] for 6 gates total. -/
private theorem lower_step_two (useTop : Bool) {k : Nat}
    (p : Restriction.Program k rowOracleInputs
      (fun g => g = (fun x : Dom => (MatrixLower.product x).b) ∨
                g = (fun x : Dom => (MatrixLower.product x).d) ∨
                g = (fun x : Dom => if useTop then (MatrixLower.product x).a
                                    else (MatrixLower.product x).c))) :
    6 ≤ k := by
  let U4 := U2 × Bits 2
  let chart : U4 × Bits 2 → Dom := fun z =>
    (⟨z.1.2.1, z.1.2.2.1, z.1.1.1.1, z.1.1.1.2⟩,
     ⟨z.2.1, z.1.1.2.1, z.2.2.1, z.1.1.2.2.1⟩)
  let M6 := Mixed 2 (Mixed 2 (Mixed 2 botOracle))
  have mapIn (f : Signal Dom) (hf : rowOracleInputs f) : PrivateVariables.Aff M6 (Restriction.pull chart f) := by
    have p1 := PrivateVariables.Aff.signal (priv_mixed 2 (Mixed 2 (Mixed 2 botOracle)) (true, false, ()))
    have p2 := PrivateVariables.Aff.signal (priv_mixed 2 (Mixed 2 (Mixed 2 botOracle)) (false, true, ()))
    have q1 := PrivateVariables.Aff.signal (lift_mixed (n := 2) (priv_mixed 2 (Mixed 2 botOracle) (true, false, ())))
    have q2 := PrivateVariables.Aff.signal (lift_mixed (n := 2) (priv_mixed 2 (Mixed 2 botOracle) (false, true, ())))
    have r1 := PrivateVariables.Aff.signal (lift_mixed (n := 2) (lift_mixed (n := 2) (priv_mixed 2 botOracle (true, false, ()))))
    have r2 := PrivateVariables.Aff.signal (lift_mixed (n := 2) (lift_mixed (n := 2) (priv_mixed 2 botOracle (false, true, ()))))
    simp [PrivateVariables.dot] at p1 p2 q1 q2 r1 r2
    rcases hf with ⟨φ, rfl⟩ | rfl | rfl | hB
    · exact .signal (lift_mixed (lift_mixed (lift_mixed (C := botOracle) (f := φ) trivial)))
    · exact q1
    · exact q2
    · rcases hB with rfl | rfl | rfl | rfl
      · exact p1
      · exact r1
      · exact p2
      · exact r2
  let o1 : U4 × Bits 2 → Bool := fun z =>
    if useTop then xor (z.1.2.1 && z.2.1) (z.1.2.2.1 && z.2.2.1)
    else xor (z.1.1.1.1 && z.2.1) (z.1.1.1.2 && z.2.2.1)
  let o2 : U4 × Bits 2 → Bool := fun z => xor (z.1.2.1 && z.1.1.2.1) (z.1.2.2.1 && z.1.1.2.2.1)
  let o3 : U4 × Bits 2 → Bool := fun z => xor (z.1.1.1.1 && z.1.1.2.1) (z.1.1.1.2 && z.1.1.2.2.1)
  have p1 : PrivateVariables.Program k M6 [o1, o2, o3] := by
    have pp := programPull p chart (C := image chart rowOracleInputs) (fun f hf => .base _ ⟨f, hf, rfl⟩)
    apply HardPair.program_bridge pp (by rintro _ ⟨f, hf, rfl⟩; exact mapIn f hf)
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨_, Or.inr (Or.inr rfl), funext (fun z => ?_)⟩
      cases useTop <;> rfl
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
  let c1 : U4 → Bits 2 := fun u =>
    if useTop then (u.2.1, u.2.2.1, ()) else (u.1.1.1, u.1.1.2, ())
  have surj1 : ∀ t : Bits 2, ∃ u : U4, c1 u = t := by
    rintro ⟨t1, t2, ⟨⟩⟩
    cases useTop
    · exact ⟨(((t1, t2), (false, false, ())), (false, false, ())), rfl⟩
    · exact ⟨(((false, false), (false, false, ())), (t1, t2, ())), rfl⟩
  have eq1 : (fun z : U4 × Bits 2 => target 2 (fun _ => false) c1 z.1 z.2) = o1 := by
    funext ⟨⟨⟨⟨c, d⟩, f, h, ⟨⟩⟩, a, b, ⟨⟩⟩, e, g, ⟨⟩⟩
    cases useTop <;> simp [target, c1, o1, PrivateVariables.dot]
  obtain ⟨r1, v1, hr1, p2⟩ := eliminate_section k 2 (Mixed 2 (Mixed 2 botOracle))
    (fun _ => false) c1 surj1 [o1, o2, o3] (eq1 ▸ .head _) p1
  let o2' : U4 → Bool := fun u => xor (u.2.1 && u.1.2.1) (u.2.2.1 && u.1.2.2.1)
  let o3' : U4 → Bool := fun u => xor (u.1.1.1 && u.1.2.1) (u.1.1.2 && u.1.2.2.1)
  have p2' : PrivateVariables.Program r1 (Mixed 2 (Mixed 2 botOracle)) [o2', o3'] := by
    apply p2.outputs
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))
  let c2 : U2 → Bits 2 := fun u => (u.2.1, u.2.2.1, ())
  have surj2 : ∀ t : Bits 2, ∃ u : U2, c2 u = t := by
    rintro ⟨t1, t2, ⟨⟩⟩; exact ⟨((false, false), (t1, t2, ())), rfl⟩
  have eq2 : (fun z : U2 × Bits 2 => target 2 (fun _ => false) c2 z.1 z.2) = o2' := by
    funext ⟨⟨⟨c, d⟩, f, h, ⟨⟩⟩, a, b, ⟨⟩⟩
    simp [target, c2, o2', PrivateVariables.dot, Bool.and_comm]
  obtain ⟨r2, v2, hr2, p3⟩ := eliminate_section r1 2 (Mixed 2 botOracle)
    (fun _ => false) c2 surj2 [o2', o3'] (eq2 ▸ .head _) p2'
  have p3' : PrivateVariables.Program r2 (Mixed 2 botOracle)
      [fun z : BotPair × Bits 2 => xor (z.1.1 && z.2.1) (z.1.2 && z.2.2.1)] := by
    apply p3.outputs
    intro f hf
    simp only [List.mem_singleton] at hf
    subst f
    exact .tail _ (.head _)
  have h2 := elim_bot_right p3'
  omega

/-- Case 3 (D' = E12 + E21): from (AB.b ⊕ AB.c = af+bh+ce+dg, AB.d = cf+dh),
    eliminate (a, b, e, g) [+4], then (f, h) [+2] for 6 gates total. -/
private theorem lower_step_rk2 {k : Nat}
    (p : Restriction.Program k rowOracleInputs
      (fun g => g = Restriction.plus (fun x : Dom => (MatrixLower.product x).b)
                                     (fun x : Dom => (MatrixLower.product x).c) ∨
                g = (fun x : Dom => (MatrixLower.product x).d))) :
    6 ≤ k := by
  let chart : U2 × Bits 4 → Dom := fun z =>
    (⟨z.2.1, z.2.2.1, z.1.1.1, z.1.1.2⟩,
     ⟨z.2.2.2.1, z.1.2.1, z.2.2.2.2.1, z.1.2.2.1⟩)
  let M6 := Mixed 4 (Mixed 2 botOracle)
  have mapIn (f : Signal Dom) (hf : rowOracleInputs f) : PrivateVariables.Aff M6 (Restriction.pull chart f) := by
    have v1 := PrivateVariables.Aff.signal (priv_mixed 4 (Mixed 2 botOracle) (true, false, false, false, ()))
    have v2 := PrivateVariables.Aff.signal (priv_mixed 4 (Mixed 2 botOracle) (false, true, false, false, ()))
    have v3 := PrivateVariables.Aff.signal (priv_mixed 4 (Mixed 2 botOracle) (false, false, true, false, ()))
    have v4 := PrivateVariables.Aff.signal (priv_mixed 4 (Mixed 2 botOracle) (false, false, false, true, ()))
    have r1 := PrivateVariables.Aff.signal (lift_mixed (n := 4) (priv_mixed 2 botOracle (true, false, ())))
    have r2 := PrivateVariables.Aff.signal (lift_mixed (n := 4) (priv_mixed 2 botOracle (false, true, ())))
    simp [PrivateVariables.dot] at v1 v2 v3 v4 r1 r2
    rcases hf with ⟨φ, rfl⟩ | rfl | rfl | hB
    · exact .signal (lift_mixed (lift_mixed (C := botOracle) (f := φ) trivial))
    · exact v1
    · exact v2
    · rcases hB with rfl | rfl | rfl | rfl
      · exact v3
      · exact r1
      · exact v4
      · exact r2
  let o1 : U2 × Bits 4 → Bool := fun z =>
    xor (xor (z.2.1 && z.1.2.1) (z.2.2.1 && z.1.2.2.1))
        (xor (z.1.1.1 && z.2.2.2.1) (z.1.1.2 && z.2.2.2.2.1))
  let o2 : U2 × Bits 4 → Bool := fun z => xor (z.1.1.1 && z.1.2.1) (z.1.1.2 && z.1.2.2.1)
  have p1 : PrivateVariables.Program k M6 [o1, o2] := by
    have pp := programPull p chart (C := image chart rowOracleInputs) (fun f hf => .base _ ⟨f, hf, rfl⟩)
    apply HardPair.program_bridge pp (by rintro _ ⟨f, hf, rfl⟩; exact mapIn f hf)
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩
  let c1 : U2 → Bits 4 := fun u => (u.2.1, u.2.2.1, u.1.1, u.1.2, ())
  have surj1 : ∀ t : Bits 4, ∃ u : U2, c1 u = t := by
    rintro ⟨t1, t2, t3, t4, ⟨⟩⟩; exact ⟨((t3, t4), (t1, t2, ())), rfl⟩
  have eq1 : (fun z : U2 × Bits 4 => target 4 (fun _ => false) c1 z.1 z.2) = o1 := by
    funext ⟨⟨⟨c, d⟩, ⟨f, h, ⟨⟩⟩⟩, ⟨a, b, e, g, ⟨⟩⟩⟩
    cases c <;> cases d <;> cases f <;> cases h <;>
      cases a <;> cases b <;> cases e <;> cases g <;> rfl
  obtain ⟨r1, v1, hr1, p2⟩ := eliminate_section k 4 (Mixed 2 botOracle)
    (fun _ => false) c1 surj1 [o1, o2] (eq1 ▸ .head _) p1
  have p2' : PrivateVariables.Program r1 (Mixed 2 botOracle)
      [fun z : BotPair × Bits 2 => xor (z.1.1 && z.2.1) (z.1.2 && z.2.2.1)] := by
    apply p2.outputs
    intro f hf
    simp only [List.mem_singleton] at hf
    subst f
    exact .tail _ (.head _)
  have h2 := elim_bot_right p2'
  omega

/-- Every unrestricted XOR-AND circuit computing 2x2 binary matrix multiplication AB,
    even with an arbitrary free Boolean oracle of the entire bottom row (c, d) of A,
    requires at least 7 AND gates. -/
theorem row_oracle_lower : ∀ {k : Nat}, Restriction.Program k rowOracleInputs MatrixLower.outputs → 7 ≤ k := by
  intro k
  induction k with
  | zero =>
    intro p
    have h6 : 6 ≤ 0 := lower_step_rk2 (decode p (by
      rintro g (rfl | rfl)
      · exact .add (.base _ (Or.inr (Or.inl rfl))) (.base _ (Or.inr (Or.inr (Or.inl rfl))))
      · exact .base _ (Or.inr (Or.inr (Or.inr rfl)))))
    omega
  | succ k ih =>
    intro p
    obtain ⟨C, w, pre, dec⟩ := lastCut p
    obtain ⟨da, fa, ha, ea⟩ := dec _ (Or.inl rfl)
    obtain ⟨db, fb, hb, eb⟩ := dec _ (Or.inr (Or.inl rfl))
    obtain ⟨dc, fc, hc, ec⟩ := dec _ (Or.inr (Or.inr (Or.inl rfl)))
    obtain ⟨dd, fd, hd, ed⟩ := dec _ (Or.inr (Or.inr (Or.inr rfl)))
    let r : M := ⟨da, db, dc, dd⟩
    let base : Dom → M := fun x => ⟨fa x, fb x, fc x, fd x⟩
    by_cases hr : r = Matrix.zero
    · have hda : da = false := congrArg M.a hr
      have hdb : db = false := congrArg M.b hr
      have hdc : dc = false := congrArg M.c hr
      have hdd : dd = false := congrArg M.d hr
      have preOut : Restriction.Program k rowOracleInputs MatrixLower.outputs := by
        apply decode pre
        rintro f (rfl | rfl | rfl | rfl)
        · have e : (fun x => (MatrixLower.product x).a) = fa := by
            funext x; simpa [Restriction.plus, Restriction.scale, hda] using congrFun ea x
          exact e ▸ ha
        · have e : (fun x => (MatrixLower.product x).b) = fb := by
            funext x; simpa [Restriction.plus, Restriction.scale, hdb] using congrFun eb x
          exact e ▸ hb
        · have e : (fun x => (MatrixLower.product x).c) = fc := by
            funext x; simpa [Restriction.plus, Restriction.scale, hdc] using congrFun ec x
          exact e ▸ hc
        · have e : (fun x => (MatrixLower.product x).d) = fd := by
            funext x; simpa [Restriction.plus, Restriction.scale, hdd] using congrFun ed x
          exact e ▸ hd
      have := ih preOut
      omega
    · let fl := (normRowOracle r).1
      let q := (normRowOracle r).2
      let pm := rowSym fl
      have hn := normRowOracle_spec r hr
      change det pm = true ∧ det q = true ∧
        (MatrixLower.rotate pm q r = ⟨true, false, false, false⟩ ∨
         MatrixLower.rotate pm q r = ⟨false, false, true, false⟩ ∨
         MatrixLower.rotate pm q r = ⟨false, true, true, false⟩) at hn
      have rep (x : Dom) : MatrixLower.product x = (if w x then MatrixLower.linearSum (base x) r else base x) := by
        have xa := congrFun ea x; have xb := congrFun eb x
        have xc := congrFun ec x; have xd := congrFun ed x
        change (MatrixLower.product x).a = xor (fa x) (da && w x) at xa
        change (MatrixLower.product x).b = xor (fb x) (db && w x) at xb
        change (MatrixLower.product x).c = xor (fc x) (dc && w x) at xc
        change (MatrixLower.product x).d = xor (fd x) (dd && w x) at xd
        rw [show MatrixLower.product x = ⟨(MatrixLower.product x).a, (MatrixLower.product x).b,
          (MatrixLower.product x).c, (MatrixLower.product x).d⟩ from rfl]
        cases hx : w x <;> simp [hx] at xa xb xc xd <;>
          simp [base, r, MatrixLower.linearSum, xa, xb, xc, xd]
      have rotReady : MatrixLower.Ready C (fun x => MatrixLower.rotate pm q (base x)) :=
        (MatrixLower.Ready.right q ⟨ha, hb, hc, hd⟩).left pm
      let tr := twistRow fl q
      have inv (x : Dom) : MatrixLower.rotate pm q (MatrixLower.product (tr x)) = MatrixLower.product x :=
        transport_product x.1 x.2 pm q hn.1 hn.2.1
      have prePull := programPull pre tr (twistRow_inputs fl q)
      have move : ∀ (g : Signal Dom), C g → Restriction.Aff (image tr C) (Restriction.pull tr g) :=
        fun g hg => .base _ ⟨g, hg, rfl⟩
      have h6 : 6 ≤ k := by
        rcases hn.2.2 with hE11 | hE21 | hRk2
        · apply lower_step_two false (decode prePull ?_)
          rintro g (rfl | rfl | rfl)
          · have eq : (fun x => (MatrixLower.product x).b) =
                Restriction.pull tr (fun x => (MatrixLower.rotate pm q (base x)).b) := by
              funext x
              rw [← inv x, rep (tr x)]
              cases w (tr x)
              · rfl
              · simp only [ite_true]; rw [MatrixLower.rotate_add, hE11]; simp [MatrixLower.linearSum, Restriction.pull]
            rw [eq]; exact affPull move rotReady.b
          · have eq : (fun x => (MatrixLower.product x).d) =
                Restriction.pull tr (fun x => (MatrixLower.rotate pm q (base x)).d) := by
              funext x
              rw [← inv x, rep (tr x)]
              cases w (tr x)
              · rfl
              · simp only [ite_true]; rw [MatrixLower.rotate_add, hE11]; simp [MatrixLower.linearSum, Restriction.pull]
            rw [eq]; exact affPull move rotReady.d
          · have eq : (fun x => (MatrixLower.product x).c) =
                Restriction.pull tr (fun x => (MatrixLower.rotate pm q (base x)).c) := by
              funext x
              rw [← inv x, rep (tr x)]
              cases w (tr x)
              · rfl
              · simp only [ite_true]; rw [MatrixLower.rotate_add, hE11]; simp [MatrixLower.linearSum, Restriction.pull]
            simp only [Bool.false_eq_true, ite_false]; rw [eq]; exact affPull move rotReady.c
        · apply lower_step_two true (decode prePull ?_)
          rintro g (rfl | rfl | rfl)
          · have eq : (fun x => (MatrixLower.product x).b) =
                Restriction.pull tr (fun x => (MatrixLower.rotate pm q (base x)).b) := by
              funext x
              rw [← inv x, rep (tr x)]
              cases w (tr x)
              · rfl
              · simp only [ite_true]; rw [MatrixLower.rotate_add, hE21]; simp [MatrixLower.linearSum, Restriction.pull]
            rw [eq]; exact affPull move rotReady.b
          · have eq : (fun x => (MatrixLower.product x).d) =
                Restriction.pull tr (fun x => (MatrixLower.rotate pm q (base x)).d) := by
              funext x
              rw [← inv x, rep (tr x)]
              cases w (tr x)
              · rfl
              · simp only [ite_true]; rw [MatrixLower.rotate_add, hE21]; simp [MatrixLower.linearSum, Restriction.pull]
            rw [eq]; exact affPull move rotReady.d
          · have eq : (fun x => (MatrixLower.product x).a) =
                Restriction.pull tr (fun x => (MatrixLower.rotate pm q (base x)).a) := by
              funext x
              rw [← inv x, rep (tr x)]
              cases w (tr x)
              · rfl
              · simp only [ite_true]; rw [MatrixLower.rotate_add, hE21]; simp [MatrixLower.linearSum, Restriction.pull]
            simp only [ite_true]; rw [eq]; exact affPull move rotReady.a
        · apply lower_step_rk2 (decode prePull ?_)
          rintro g (rfl | rfl)
          · have eq : Restriction.plus (fun x => (MatrixLower.product x).b)
                                       (fun x => (MatrixLower.product x).c) =
                Restriction.pull tr (Restriction.plus
                  (fun x => (MatrixLower.rotate pm q (base x)).b)
                  (fun x => (MatrixLower.rotate pm q (base x)).c)) := by
              funext x
              change xor (MatrixLower.product x).b (MatrixLower.product x).c =
                xor (MatrixLower.rotate pm q (base (tr x))).b (MatrixLower.rotate pm q (base (tr x))).c
              rw [← inv x, rep (tr x)]
              cases w (tr x)
              · rfl
              · simp only [ite_true]; rw [MatrixLower.rotate_add, hRk2]
                simp only [MatrixLower.linearSum]
                cases (MatrixLower.rotate pm q (base (tr x))).b <;>
                  cases (MatrixLower.rotate pm q (base (tr x))).c <;> rfl
            rw [eq]; exact affPull move (.add rotReady.b rotReady.c)
          · have eq : (fun x => (MatrixLower.product x).d) =
                Restriction.pull tr (fun x => (MatrixLower.rotate pm q (base x)).d) := by
              funext x
              rw [← inv x, rep (tr x)]
              cases w (tr x)
              · rfl
              · simp only [ite_true]; rw [MatrixLower.rotate_add, hRk2]; simp [MatrixLower.linearSum, Restriction.pull]
            rw [eq]; exact affPull move rotReady.d
      omega

#print axioms row_oracle_lower
end BeyondStrassen.RowOracleLower
