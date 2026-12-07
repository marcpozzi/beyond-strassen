import Restriction
import BooleanPolynomialNormalize

/-! An exact factorization for a quadratic in three affine directions.
This checks the algebra used on a three-dimensional affine core. It does
not claim that arbitrary circuit restrictions have only three directions,
nor formalize the rank/correlation bridge to a lower bound.
-/
namespace BeyondStrassen.SmallQuadraticProduct
open Restriction BooleanPolynomialNormalize

def quadratic {X : Type} (p q r : Bool) (a b c : Signal X) : Signal X :=
  plus (scale p (mul a b)) (plus (scale q (mul a c)) (scale r (mul b c)))

def leftFactor {X : Type} (p q r : Bool) (a b c : Signal X) : Signal X :=
  if p then plus a (scale r c)
  else if q then plus a (scale r b) else scale r b

def rightFactor {X : Type} (p q : Bool) (b c : Signal X) : Signal X :=
  if p then plus b (scale q c) else c

def correction {X : Type} (p q r : Bool) (c : Signal X) : Signal X :=
  scale (p && q && r) c

theorem factorization {X : Type} (p q r : Bool) (a b c : Signal X) :
    quadratic p q r a b c =
      plus (mul (leftFactor p q r a b c) (rightFactor p q b c))
        (correction p q r c) := by
  funext x
  cases p <;> cases q <;>
    simp only [quadratic, leftFactor, rightFactor, correction,
      Bool.false_eq_true, ↓reduceIte, plus, mul, scale] <;>
    bool_polynomial

private theorem affine_scale {X : Type} {B : Family X} {f : Signal X}
    (hf : Aff B f) (c : Bool) : Aff B (scale c f) := by
  cases c
  · exact .konst false
  · exact hf

/-- Any quadratic expression in three affine directions, with an arbitrary
affine offset, is one product of affine functions plus another affine
function. The three directions need not be independent. -/
theorem one_product_mod_affine {X : Type} {B : Family X}
    (p q r : Bool) (a b c k : Signal X)
    (ha : Aff B a) (hb : Aff B b) (hc : Aff B c) (hk : Aff B k) :
    ∃ u v l, Aff B u ∧ Aff B v ∧ Aff B l ∧
      plus (quadratic p q r a b c) k = plus (mul u v) l := by
  refine ⟨leftFactor p q r a b c, rightFactor p q b c,
    plus (correction p q r c) k, ?_, ?_, ?_, ?_⟩
  · cases p <;> cases q <;>
      simp only [leftFactor, Bool.false_eq_true, ↓reduceIte]
    · exact affine_scale hb r
    · exact .add ha (affine_scale hb r)
    · exact .add ha (affine_scale hc r)
    · exact .add ha (affine_scale hc r)
  · cases p
    · exact hc
    · exact .add hb (affine_scale hc q)
  · exact .add (affine_scale hc (p && q && r)) hk
  · rw [factorization]
    funext x
    simp only [plus]
    exact Bool.xor_assoc _ _ _

#print axioms factorization
#print axioms one_product_mod_affine
end BeyondStrassen.SmallQuadraticProduct
