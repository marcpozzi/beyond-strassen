import Restriction

/-! A last gate introducing two independent missing input directions has
affine old-coordinate operands whenever its three promised fiber differences
are affine. Earlier wire functions and the old decoder may be arbitrary.

This is the algebraic fresh-direction lemma, not a gate-eleven exclusion.
The target-specific raw-span and quadratic-rank reductions remain separate.
-/
namespace BeyondStrassen.FirstTargetElevenFresh
open Restriction

def fiberValue (a b c d u v r s t : Bool) : Bool :=
  xor r ((xor (a && s) (xor (b && t) u)) &&
         (xor (c && s) (xor (d && t) v)))

private theorem recover_values (a b c d u v r : Bool)
    (hdet : xor (a && d) (b && c) = true) :
    let ds := xor (fiberValue a b c d u v r true false)
      (fiberValue a b c d u v r false false)
    let dt := xor (fiberValue a b c d u v r false true)
      (fiberValue a b c d u v r false false)
    u = xor (b && xor ds (a && c)) (a && xor dt (b && d)) ∧
    v = xor (d && xor ds (a && c)) (c && xor dt (b && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases u <;> cases v <;> cases r <;> first | exact ⟨rfl, rfl⟩ | cases hdet

def fiber {Z : Type} (a b c d : Bool) (u v r : Signal Z)
    (s t : Bool) : Signal Z := fun z => fiberValue a b c d (u z) (v z) (r z) s t

private theorem aff_scale {Z : Type} {C : Family Z} {f : Signal Z}
    (hf : Aff C f) (c : Bool) : Aff C (scale c f) := by
  cases c with
  | false =>
    have he : scale false f = (fun _ => false) := by funext z; simp [scale]
    rw [he]
    exact .konst false
  | true =>
    have he : scale true f = f := by funext z; simp [scale]
    rw [he]
    exact hf

/-- The two independent fiber differences recover both old-coordinate
operands up to affine combinations and constants. No degree assumption is
placed on the old decoder r or on any earlier circuit wire. -/
theorem affine_operands_of_affine_fiber_differences {Z : Type} {C : Family Z}
    (a b c d : Bool) (u v r : Signal Z)
    (hdet : xor (a && d) (b && c) = true)
    (hs : Aff C (plus (fiber a b c d u v r true false)
      (fiber a b c d u v r false false)))
    (ht : Aff C (plus (fiber a b c d u v r false true)
      (fiber a b c d u v r false false))) : Aff C u ∧ Aff C v := by
  let ds := plus (fiber a b c d u v r true false) (fiber a b c d u v r false false)
  let dt := plus (fiber a b c d u v r false true) (fiber a b c d u v r false false)
  have hs' : Aff C (plus ds (fun _ => a && c)) := .add hs (.konst _)
  have ht' : Aff C (plus dt (fun _ => b && d)) := .add ht (.konst _)
  have hu : u = plus (scale b (plus ds (fun _ => a && c)))
      (scale a (plus dt (fun _ => b && d))) := by
    funext z
    exact (recover_values a b c d (u z) (v z) (r z) hdet).1
  have hv : v = plus (scale d (plus ds (fun _ => a && c)))
      (scale c (plus dt (fun _ => b && d))) := by
    funext z
    exact (recover_values a b c d (u z) (v z) (r z) hdet).2
  constructor
  · rw [hu]
    exact .add (aff_scale hs' b) (aff_scale ht' a)
  · rw [hv]
    exact .add (aff_scale hs' d) (aff_scale ht' c)

/-- It suffices that the three promised fibers match a target whose two
fiber differences are affine. Every quadratic target has this property
when the two missing coordinates are independent of the old ones. -/
theorem affine_operands_of_matched_fibers {Z : Type} {C : Family Z}
    (a b c d : Bool) (u v r q00 q10 q01 : Signal Z)
    (hdet : xor (a && d) (b && c) = true)
    (h00 : fiber a b c d u v r false false = q00)
    (h10 : fiber a b c d u v r true false = q10)
    (h01 : fiber a b c d u v r false true = q01)
    (hs : Aff C (plus q10 q00)) (ht : Aff C (plus q01 q00)) :
    Aff C u ∧ Aff C v := by
  apply affine_operands_of_affine_fiber_differences a b c d u v r hdet
  · simpa only [h00, h10] using hs
  · simpa only [h00, h01] using ht

#print axioms affine_operands_of_affine_fiber_differences
#print axioms affine_operands_of_matched_fibers
end BeyondStrassen.FirstTargetElevenFresh
