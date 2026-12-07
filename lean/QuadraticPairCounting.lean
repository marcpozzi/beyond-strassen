import Restriction

/-! A depth-one pair uses a common list of affine products and two free
Boolean linear readouts. Each product contributes to zero or two of the three
readouts f, g, f+g. Scalar lower bounds therefore imply a pair lower bound.

This file does NOT assert that an unrestricted circuit can be put in this
normal form. That is a separate mathematical theorem. -/

namespace BeyondStrassen.QuadraticPairCounting
open Restriction

structure SharedGate (X : Type) where
  left : Signal X
  right : Signal X
  first : Bool
  second : Bool

def readout {X : Type} (c : SharedGate X → Bool) :
    List (SharedGate X) → Signal X → Signal X
  | [], b => b
  | a :: as, b => readout c as (if c a then plus b (mul a.left a.right) else b)

def weight {X : Type} (c : SharedGate X → Bool) : List (SharedGate X) → Nat
  | [] => 0
  | a :: as => weight c as + if c a then 1 else 0

def DepthOne {X : Type} (k : Nat) (B : Family X) (f g : Signal X) : Prop :=
  ∃ (gs : List (SharedGate X)) (b d : Signal X),
    gs.length = k ∧ Aff B b ∧ Aff B d ∧
    (∀ a ∈ gs, Aff B a.left ∧ Aff B a.right) ∧
    f = readout SharedGate.first gs b ∧ g = readout SharedGate.second gs d

theorem compile_readout {X : Type} (gs : List (SharedGate X))
    (c : SharedGate X → Bool) {B : Family X} {b : Signal X}
    (hb : Aff B b) (hg : ∀ a ∈ gs, Aff B a.left ∧ Aff B a.right) :
    Program (weight c gs) B (fun f => f = readout c gs b) := by
  induction gs generalizing B b with
  | nil =>
    exact .done (fun _ h => h ▸ hb)
  | cons a as ih =>
    have ha := hg a (List.mem_cons_self)
    have ht : ∀ a' ∈ as, Aff B a'.left ∧ Aff B a'.right :=
      fun a' h => hg a' (List.mem_cons_of_mem a h)
    cases hc : c a with
    | false =>
      simp only [weight, readout, hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih hb ht
    | true =>
      simp only [weight, readout, hc, ↓reduceIte]
      apply Program.gate ha.1 ha.2
      apply ih
      · exact .add (weaken hb) (.base _ (Or.inr rfl))
      · intro a' h
        exact ⟨weaken (ht a' h).1, weaken (ht a' h).2⟩

private theorem offset_add {X : Type} (a b : Signal X) (w : Signal X)
    (c d : Bool) :
    (if xor c d then plus (plus a b) w else plus a b) =
      plus (if c then plus a w else a) (if d then plus b w else b) := by
  funext x
  cases c <;> cases d <;> simp only [Bool.false_xor, Bool.true_xor,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, plus] <;>
    cases a x <;> cases b x <;> cases w x <;> rfl

theorem readout_add {X : Type} (gs : List (SharedGate X))
    (c d : SharedGate X → Bool) (a b : Signal X) :
    readout (fun gate => xor (c gate) (d gate)) gs (plus a b) =
      plus (readout c gs a) (readout d gs b) := by
  induction gs generalizing a b with
  | nil => rfl
  | cons gate gs ih =>
    simp only [readout]
    rw [offset_add, ih]

theorem weight_pair_bound {X : Type} (gs : List (SharedGate X))
    (c d : SharedGate X → Bool) :
    weight c gs + weight d gs + weight (fun a => xor (c a) (d a)) gs ≤
      2 * gs.length := by
  induction gs with
  | nil => simp [weight]
  | cons a as ih =>
    simp only [weight, List.length_cons]
    rcases Bool.eq_false_or_eq_true (c a) with hc | hc <;>
      rcases Bool.eq_false_or_eq_true (d a) with hd | hd <;>
      simp only [hc, hd, Bool.false_xor, Bool.true_xor,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The three scalar lower bounds may differ. No rank or polynomial hypothesis
is needed here: the statement is solely about a depth-one pair representation. -/
theorem depthOne_pair_bound {X : Type} {B : Family X} {f g : Signal X}
    {k rf rg rs : Nat} (h : DepthOne k B f g)
    (hf : ∀ n, Program n B (fun a => a = f) → rf ≤ n)
    (hg : ∀ n, Program n B (fun a => a = g) → rg ≤ n)
    (hs : ∀ n, Program n B (fun a => a = plus f g) → rs ≤ n) :
    rf + rg + rs ≤ 2 * k := by
  obtain ⟨gs, b, d, hlen, hb, hd, hgs, rfl, rfl⟩ := h
  have pf := compile_readout gs SharedGate.first hb hgs
  have pg := compile_readout gs SharedGate.second hd hgs
  have ps := compile_readout gs (fun a => xor a.first a.second) (Aff.add hb hd) hgs
  rw [readout_add] at ps
  have hf' := hf _ pf
  have hg' := hg _ pg
  have hs' := hs _ ps
  have hw := weight_pair_bound gs SharedGate.first SharedGate.second
  omega

theorem depthOne_pair_uniform_bound {X : Type} {B : Family X} {f g : Signal X}
    {k r : Nat} (h : DepthOne k B f g)
    (hf : ∀ n, Program n B (fun a => a = f) → r ≤ n)
    (hg : ∀ n, Program n B (fun a => a = g) → r ≤ n)
    (hs : ∀ n, Program n B (fun a => a = plus f g) → r ≤ n) :
    3 * r ≤ 2 * k := by
  have := depthOne_pair_bound h hf hg hs
  omega

#print axioms compile_readout
#print axioms depthOne_pair_bound
#print axioms depthOne_pair_uniform_bound
end BeyondStrassen.QuadraticPairCounting
