import Restriction
/-! Exact affine rebasing of a first product. These identities preserve the
whole zero set, not just the span of the two homogeneous input normals.
They do not assert a promised-circuit lower bound. -/
namespace BeyondStrassen.PairPromise13RestrictionRebase
open Restriction

def third {X : Type} (u v : Signal X) : Signal X :=
  plus (plus u v) (fun _ => true)

theorem swap_product {X : Type} (u v : Signal X) : mul v u = mul u v := by
  funext x
  cases hu : u x <;> cases hv : v x <;> simp [mul,hu,hv]

theorem shear_product {X : Type} (u v : Signal X) :
    mul (third u v) v = mul u v := by
  funext x
  cases hu : u x <;> cases hv : v x <;> simp [mul,third,plus,hu,hv]

theorem all_six_product_presentations {X : Type} (u v : Signal X) :
    mul v u = mul u v ∧
    mul (third u v) v = mul u v ∧
    mul v (third u v) = mul u v ∧
    mul u (third u v) = mul u v ∧
    mul (third u v) u = mul u v := by
  constructor
  · exact swap_product u v
  constructor
  · exact shear_product u v
  constructor
  · rw [swap_product (third u v) v, shear_product]
  constructor
  · funext x
    cases hu : u x <;> cases hv : v x <;> simp [mul,third,plus,hu,hv]
  · funext x
    cases hu : u x <;> cases hv : v x <;> simp [mul,third,plus,hu,hv]

#print axioms all_six_product_presentations
end BeyondStrassen.PairPromise13RestrictionRebase
