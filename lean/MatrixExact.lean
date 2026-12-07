import MatrixLower

namespace BeyondStrassen.MatrixExact
open Restriction Matrix MatrixLower

/-- The same seven paid instructions, instantiated as an unrestricted Program. -/
theorem seven_gate_circuit : Program 7 inputs outputs := by
  let a : Signal Domain := fun x => x.1.a
  let b : Signal Domain := fun x => x.1.b
  let c : Signal Domain := fun x => x.1.c
  let d : Signal Domain := fun x => x.1.d
  let e : Signal Domain := fun x => x.2.a
  let f : Signal Domain := fun x => x.2.b
  let g : Signal Domain := fun x => x.2.c
  let h : Signal Domain := fun x => x.2.d
  have ha : Aff inputs a := .base _ (Or.inl (Or.inl rfl))
  have hb : Aff inputs b := .base _ (Or.inl (Or.inr (Or.inl rfl)))
  have hc : Aff inputs c := .base _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  have hd : Aff inputs d := .base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
  have he : Aff inputs e := .base _ (Or.inr (Or.inl rfl))
  have hf : Aff inputs f := .base _ (Or.inr (Or.inr (Or.inl rfl)))
  have hg : Aff inputs g := .base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hh : Aff inputs h := .base _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  let p1 := mul (plus a d) (plus e h)
  let B1 := addWire inputs p1
  let p2 := mul (plus c d) e
  let B2 := addWire B1 p2
  let p3 := mul a (plus f h)
  let B3 := addWire B2 p3
  let p4 := mul d (plus g e)
  let B4 := addWire B3 p4
  let p5 := mul (plus a b) h
  let B5 := addWire B4 p5
  let p6 := mul (plus c a) (plus e f)
  let B6 := addWire B5 p6
  let p7 := mul (plus b d) (plus g h)
  let B7 := addWire B6 p7
  refine Program.gate (Aff.add ha hd) (Aff.add he hh) ?_
  change Program 6 B1 outputs
  have left2 : Aff B1 (plus c d) := by
    iterate 1 apply weaken
    exact (Aff.add hc hd)
  have right2 : Aff B1 e := by
    iterate 1 apply weaken
    exact he
  refine Program.gate left2 right2 ?_
  change Program 5 B2 outputs
  have left3 : Aff B2 a := by
    iterate 2 apply weaken
    exact ha
  have right3 : Aff B2 (plus f h) := by
    iterate 2 apply weaken
    exact (Aff.add hf hh)
  refine Program.gate left3 right3 ?_
  change Program 4 B3 outputs
  have left4 : Aff B3 d := by
    iterate 3 apply weaken
    exact hd
  have right4 : Aff B3 (plus g e) := by
    iterate 3 apply weaken
    exact (Aff.add hg he)
  refine Program.gate left4 right4 ?_
  change Program 3 B4 outputs
  have left5 : Aff B4 (plus a b) := by
    iterate 4 apply weaken
    exact (Aff.add ha hb)
  have right5 : Aff B4 h := by
    iterate 4 apply weaken
    exact hh
  refine Program.gate left5 right5 ?_
  change Program 2 B5 outputs
  have left6 : Aff B5 (plus c a) := by
    iterate 5 apply weaken
    exact (Aff.add hc ha)
  have right6 : Aff B5 (plus e f) := by
    iterate 5 apply weaken
    exact (Aff.add he hf)
  refine Program.gate left6 right6 ?_
  change Program 1 B6 outputs
  have left7 : Aff B6 (plus b d) := by
    iterate 6 apply weaken
    exact (Aff.add hb hd)
  have right7 : Aff B6 (plus g h) := by
    iterate 6 apply weaken
    exact (Aff.add hg hh)
  refine Program.gate left7 right7 ?_
  change Program 0 B7 outputs
  have z1 : Aff B7 p1 := by
    iterate 6 apply weaken
    exact .base _ (Or.inr rfl)
  have z2 : Aff B7 p2 := by
    iterate 5 apply weaken
    exact .base _ (Or.inr rfl)
  have z3 : Aff B7 p3 := by
    iterate 4 apply weaken
    exact .base _ (Or.inr rfl)
  have z4 : Aff B7 p4 := by
    iterate 3 apply weaken
    exact .base _ (Or.inr rfl)
  have z5 : Aff B7 p5 := by
    iterate 2 apply weaken
    exact .base _ (Or.inr rfl)
  have z6 : Aff B7 p6 := by
    iterate 1 apply weaken
    exact .base _ (Or.inr rfl)
  have z7 : Aff B7 p7 := by
    exact .base _ (Or.inr rfl)
  apply Program.done
  rintro out (rfl|rfl|rfl|rfl)
  · have correct : (fun x => (product x).a) = (plus (plus p1 p4) (plus p5 p7)) := by
      funext x
      exact (congrArg (fun v : M × Nat => v.1.a) (strassen_correct x.1 x.2)).symm
    rw [correct]
    exact (.add (.add z1 z4) (.add z5 z7))
  · have correct : (fun x => (product x).b) = (plus p3 p5) := by
      funext x
      exact (congrArg (fun v : M × Nat => v.1.b) (strassen_correct x.1 x.2)).symm
    rw [correct]
    exact (.add z3 z5)
  · have correct : (fun x => (product x).c) = (plus p2 p4) := by
      funext x
      exact (congrArg (fun v : M × Nat => v.1.c) (strassen_correct x.1 x.2)).symm
    rw [correct]
    exact (.add z2 z4)
  · have correct : (fun x => (product x).d) = (plus (plus p1 p2) (plus p3 p6)) := by
      funext x
      exact (congrArg (fun v : M × Nat => v.1.d) (strassen_correct x.1 x.2)).symm
    rw [correct]
    exact (.add (.add z1 z2) (.add z3 z6))

/-- Seven is attained and is a lower bound for every unrestricted circuit. -/
theorem exact_multiplicative_complexity :
    Program 7 inputs outputs ∧ ∀ k, Program k inputs outputs → 7 ≤ k :=
  ⟨seven_gate_circuit, fun _ => unrestricted_lower⟩

#print axioms exact_multiplicative_complexity
end BeyondStrassen.MatrixExact
