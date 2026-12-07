import Std

/- Unrestricted Boolean circuits as a chain of paid two-input AND gates.
The free signals after each gate are the affine closure of the previous
generators and the actual Boolean product. Inputs may be arbitrary functions,
so the transfer applies after restrictions and after intermediate gates. -/
namespace BeyondStrassen.Restriction

abbrev Signal (X : Type) := X → Bool
abbrev Family (X : Type) := Signal X → Prop

def mul {X : Type} (u v : Signal X) : Signal X := fun x => u x && v x
def plus {X : Type} (u v : Signal X) : Signal X := fun x => xor (u x) (v x)

inductive Aff {X : Type} (B : Family X) : Family X
  | base (f : Signal X) (h : B f) : Aff B f
  | konst (c : Bool) : Aff B (fun _ => c)
  | add {u v : Signal X} (hu : Aff B u) (hv : Aff B v) : Aff B (plus u v)

def addWire {X : Type} (B : Family X) (w : Signal X) : Family X :=
  fun f => B f ∨ f = w

-- Program k B T means there is a circuit with exactly k paid gates. Zero gates
-- means every target already has a free decoder. The first AND can have ANY
-- affine operands, including every preceding wire already in B.
inductive Program {X : Type} : Nat → Family X → Family X → Prop
  | done {B T : Family X} (decode : ∀ f, T f → Aff B f) : Program 0 B T
  | gate {k : Nat} {B T : Family X} {u v : Signal X} (hu : Aff B u) (hv : Aff B v)
      (rest : Program k (addWire B (mul u v)) T) : Program (k+1) B T

def pull {X Y : Type} (i : Y → X) (f : Signal X) : Signal Y := fun y => f (i y)
def image {X Y : Type} (i : Y → X) (T : Family X) : Family Y :=
  fun g => ∃ f, T f ∧ g = pull i f

theorem affPull {X Y : Type} {B : Family X} {C : Family Y} {i : Y → X}
    (mapB : ∀ f, B f → Aff C (pull i f)) {f : Signal X} (hf : Aff B f) :
    Aff C (pull i f) := by
  induction hf with
  | base f h => exact mapB f h
  | konst c => exact .konst c
  | add _ _ ih jh => exact .add ih jh

theorem weaken {X : Type} {B : Family X} {w f : Signal X} (hf : Aff B f) :
    Aff (addWire B w) f :=
  affPull (i := id) (fun g hg => .base g (Or.inl hg)) hf

theorem programPull {X Y : Type} {k : Nat} {B T : Family X} (proof : Program k B T)
    (i : Y → X) {C : Family Y} (mapB : ∀ f, B f → Aff C (pull i f)) :
    Program k C (image i T) := by
  induction proof generalizing C with
  | done dec =>
    apply Program.done
    rintro _ ⟨f,h,rfl⟩
    exact affPull mapB (dec f h)
  | @gate k B T u v hu hv old ih =>
    apply Program.gate (affPull mapB hu) (affPull mapB hv)
    apply ih
    rintro f (hf | rfl)
    · exact weaken (mapB f hf)
    · exact .base _ (Or.inr rfl)

-- Drop a gate on *any* pullback where its product has a free expression.
theorem discard {X Y : Type} {k : Nat} {B T : Family X} {u v : Signal X}
    (tail : Program k (addWire B (mul u v)) T)
    (i : Y → X) {C : Family Y} (hB : ∀ f, B f → Aff C (pull i f))
    (h : Aff C (pull i (mul u v))) : Program k C (image i T) := by
  apply programPull tail i
  rintro f (hf|rfl)
  · exact hB f hf
  · exact h

-- Existential first operand together with a verified one-gate saving on its
-- zero slice. The gate inputs are explicitly available and their restricted
-- decoder uses no arbitrary oracle. Choosing an independent nonconstant first
-- gate makes this slice a codimension-one affine space for ordinary inputs.
theorem firstGateRestriction {X : Type} {k : Nat} {B T : Family X}
    (h : Program (k+1) B T) :
    ∃ u : Signal X, Aff B u ∧
      let i : {x : X // u x = false} → X := Subtype.val
      Program k (image i B) (image i T) := by
  cases h with
  | @gate _ _ _ u v hu hv tail =>
    refine ⟨u, hu, ?_⟩
    let i : {x : X // u x = false} → X := Subtype.val
    apply discard tail i (fun f hf => .base _ ⟨f,hf,rfl⟩)
    have eq : pull i (mul u v) = fun _ => false := by
      funext x
      change (u x.val && v x.val) = false
      simp [x.property]
    rw [eq]
    exact .konst _


def scale {X : Type} (c : Bool) (f : Signal X) : Signal X := fun x => c && f x

-- Retain the coefficient on one distinguished paid signal in the free decoder.
theorem lastCoefficient {X : Type} {C : Family X} {w f : Signal X}
    (h : Aff (addWire C w) f) :
    ∃ (c : Bool) (b : Signal X), Aff C b ∧ f = plus b (scale c w) := by
  induction h with
  | base g hg =>
    rcases hg with old | rfl
    · exact ⟨false,g,.base g old,by funext x; simp [plus,scale]⟩
    · exact ⟨true,(fun _ => false),.konst _,by funext x; simp [plus,scale]⟩
  | konst c =>
    exact ⟨false,(fun _ => c),.konst _,by funext x; simp [plus,scale]⟩
  | add hu hv ih jh =>
    rcases ih with ⟨cu,bu,hbu,rfl⟩
    rcases jh with ⟨cv,bv,hbv,rfl⟩
    refine ⟨xor cu cv, plus bu bv, .add hbu hbv, ?_⟩
    funext x
    simp only [plus,scale]
    cases cu <;> cases cv <;> cases w x <;> cases bu x <;> cases bv x <;> rfl

-- Peel the last gate, regardless of nonlinear feedback everywhere else.
-- All outputs have decoders over one common prefix and one common last wire.
theorem lastCut {X : Type} {k : Nat} {B T : Family X} (h : Program (k+1) B T) :
    ∃ (C : Family X) (w : Signal X), Program k B C ∧
      ∀ f, T f → ∃ (c : Bool) (b : Signal X), Aff C b ∧ f = plus b (scale c w) := by
  induction k generalizing B with
  | zero =>
    cases h with
    | @gate _ B T u v hu hv tail =>
      refine ⟨B,mul u v,.done (fun f hf => .base f hf),?_⟩
      cases tail with
      | done dec => exact fun f hf => lastCoefficient (dec f hf)
  | succ k ih =>
    cases h with
    | @gate _ B T u v hu hv tail =>
      obtain ⟨C,w,hp,dec⟩ := ih tail
      exact ⟨C,w,.gate hu hv hp,dec⟩

-- After the last wire cancels, an affine combination of prefix signals is a
-- valid decoder for the same prefix circuit, with zero extra AND cost.
theorem decode {X : Type} {k : Nat} {B C T : Family X} (h : Program k B C)
    (d : ∀ f, T f → Aff C f) : Program k B T := by
  induction h with
  | done dec => exact .done (fun f hf => affPull (i := id) dec (d f hf))
  | gate hu hv _ ih => exact .gate hu hv (ih d)

#print axioms firstGateRestriction
#print axioms lastCut
#print axioms decode
end BeyondStrassen.Restriction
