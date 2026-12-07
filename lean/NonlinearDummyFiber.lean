import CompatibleGlobalDualNorm
import BooleanPolynomialNormalize

/-! Exact nonlinear-fiber tools. These check a gate deletion, target
translation and two-fiber correlation transfer. The geometric/rank and
nine-gate decoder estimates used in the written application are separate.
-/
namespace BeyondStrassen.NonlinearDummyFiber
open Restriction CompatibleGlobalDualNorm BooleanPolynomialNormalize

def lift {Z : Type} (u : Signal Z) : Signal (Z × Bool) := fun x => u x.1
def fresh {Z : Type} : Signal (Z × Bool) := fun x => x.2
def fiber {Z : Type} (u : Signal Z) (delta : Bool) : Z → Z × Bool :=
  fun z => (z, xor (u z) delta)
def cube {Z : Type} (xs : List Z) : List (Z × Bool) :=
  xs.flatMap (fun z => [(z,false),(z,true)])
def target {Z : Type} (q ell : Signal Z) : Signal (Z × Bool) :=
  plus (lift q) (mul fresh (lift ell))
def translated {Z : Type} (u ell : Signal Z) (delta : Bool)
    (a : Signal (Z × Bool)) : Signal Z :=
  plus (pull (fiber u delta) a) (plus (mul u ell) (scale delta ell))

theorem gate_on_fiber {Z : Type} (u v : Signal Z) (delta : Bool) :
    pull (fiber u delta) (mul (plus fresh (lift u)) (lift v)) = scale delta v := by
  funext z
  simp only [pull, fiber, mul, plus, fresh, lift, scale]
  bool_polynomial

private theorem affine_scale {Z : Type} {B : Family Z} {f : Signal Z}
    (hf : Aff B f) (c : Bool) : Aff B (scale c f) := by
  cases c
  · exact .konst false
  · exact hf

/-- Delete the actual paid gate on either nonlinear graph. The existing
`mapB` premise explicitly accounts for all earlier available signals. -/
theorem discard_dummy_gate {Z : Type} {B T : Family (Z × Bool)}
    {C : Family Z} {k : Nat} (u v : Signal Z) (delta : Bool)
    (tail : Program k (addWire B (mul (plus fresh (lift u)) (lift v))) T)
    (mapB : ∀ f, B f → Aff C (pull (fiber u delta) f))
    (hv : Aff C v) : Program k C (image (fiber u delta) T) := by
  apply discard tail (fiber u delta) mapB
  rw [gate_on_fiber]
  exact affine_scale hv delta

theorem target_on_fiber {Z : Type} (q ell u : Signal Z) (delta : Bool) :
    pull (fiber u delta) (target q ell) =
      plus q (plus (mul u ell) (scale delta ell)) := by
  funext z
  simp only [pull, fiber, target, plus, mul, lift, fresh, scale]
  bool_polynomial

private theorem sum_fibers {Z : Type} (xs : List Z) (u : Signal Z)
    (F : Z × Bool → Int) :
    ((cube xs).map F).sum =
      (xs.map (fun z => F (fiber u false z))).sum +
      (xs.map (fun z => F (fiber u true z))).sum := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    simp only [cube, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ih ⊢
    cases hu : u z <;> simp only [fiber, hu, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true] at * <;> omega

theorem correlation_two_fibers {Z : Type} (xs : List Z) (q ell u : Signal Z)
    (a : Signal (Z × Bool)) :
    correlation (cube xs) (target q ell) a =
      correlation xs q (translated u ell false a) +
      correlation xs q (translated u ell true a) := by
  rw [correlation, sum_fibers xs u]
  have he (delta : Bool) :
      (fun z => character (xor (target q ell (fiber u delta z))
        (a (fiber u delta z)))) =
      (fun z => character (xor (q z) (translated u ell delta a z))) := by
    funext z
    congr 1
    simp only [target, translated, fiber, lift, fresh, plus, mul, pull, scale]
    bool_polynomial
  rw [he false, he true]
  rfl

/-- Bounds for two potentially different rewritten prefix families transfer
to the original cube with factor four. Each graph pays factor two for the
single helper product `u*ell`; adding the graphs gives the other factor. -/
theorem correlation_transfer {Z : Type} (xs : List Z) (q ell u : Signal Z)
    (a : Signal (Z × Bool)) (C : Bool → Family Z) (M : Nat)
    (hu : ∀ delta, Aff (C delta) u)
    (hl : ∀ delta, Aff (C delta) ell)
    (ha : ∀ delta, Aff (C delta) (pull (fiber u delta) a))
    (hb : ∀ delta f, Aff (C delta) f →
      -(M : Int) ≤ correlation xs q f ∧ correlation xs q f ≤ (M : Int)) :
    -((4*M : Nat) : Int) ≤ correlation (cube xs) (target q ell) a ∧
      correlation (cube xs) (target q ell) a ≤ ((4*M : Nat) : Int) := by
  have h (delta : Bool) :
      -((2*M : Nat) : Int) ≤ correlation xs q (translated u ell delta a) ∧
      correlation xs q (translated u ell delta a) ≤ ((2*M : Nat) : Int) := by
    apply add_wire_bound (correlation_gate xs q) (hu delta) (hl delta) M (hb delta)
    exact .add (weaken (ha delta))
      (.add (.base _ (Or.inr rfl)) (weaken (affine_scale (hl delta) delta)))
  rw [correlation_two_fibers xs q ell u a]
  have h0 := h false
  have h1 := h true
  omega

#print axioms gate_on_fiber
#print axioms discard_dummy_gate
#print axioms target_on_fiber
#print axioms correlation_two_fibers
#print axioms correlation_transfer
end BeyondStrassen.NonlinearDummyFiber
