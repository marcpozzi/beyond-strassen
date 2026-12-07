import Restriction
import BooleanPolynomialNormalize

/-! Exact algebra for raw quadratic feedback sources.

The decoder theorem includes arbitrary affine combinations of an arbitrary
number of two-source leaves. The fiber theorem covers all three nonzero
normals in a source operand plane. These are algebraic components of the
written source-class exclusions, not the exterior-algebra/rank argument
and not an unrestricted twelve-gate or eighteen-gate lower bound.
-/
namespace BeyondStrassen.LateTargetsTwoSources
open Restriction BooleanPolynomialNormalize

def leaf {X : Type} (x y u v : Signal X) (a b c d : Bool) : Signal X :=
  mul (plus x (plus (scale a u) (scale b v)))
    (plus y (plus (scale c u) (scale d v)))

def expanded {X : Type} (q u l v m : Signal X) (e : Bool) : Signal X :=
  plus q (plus (mul u l) (plus (mul v m) (scale e (mul u v))))

theorem leaf_expansion {X : Type} (x y u v : Signal X) (a b c d : Bool) :
    leaf x y u v a b c d = expanded (mul x y) u
      (plus (scale a y) (plus (scale c x) (fun _ => a && c))) v
      (plus (scale b y) (plus (scale d x) (fun _ => b && d)))
      (xor (a && d) (b && c)) := by
  funext z
  simp only [leaf, expanded, mul, plus, scale]
  bool_polynomial

def quadraticFamily {X : Type} (B : Family X) : Family X := fun f =>
  Aff B f ∨ ∃ x y, Aff B x ∧ Aff B y ∧ f = mul x y

def HasExpansion {X : Type} (B : Family X) (u v f : Signal X) : Prop :=
  ∃ q l m e, Aff (quadraticFamily B) q ∧ Aff B l ∧ Aff B m ∧
    f = expanded q u l v m e

private theorem affine_scale {X : Type} {B : Family X} {f : Signal X}
    (hf : Aff B f) (c : Bool) : Aff B (scale c f) := by
  cases c
  · exact .konst false
  · exact hf

private theorem expansion_affine {X : Type} {B : Family X} (u v : Signal X)
    {f : Signal X} (hf : Aff B f) : HasExpansion B u v f := by
  refine ⟨f, (fun _ => false), (fun _ => false), false,
    .base _ (Or.inl hf), .konst false, .konst false, ?_⟩
  funext z
  simp [expanded, plus, mul, scale]

private theorem expansion_left {X : Type} (B : Family X) (u v : Signal X) :
    HasExpansion B u v u := by
  refine ⟨(fun _ => false), (fun _ => true), (fun _ => false), false,
    .konst false, .konst true, .konst false, ?_⟩
  funext z
  simp [expanded, plus, mul, scale]

private theorem expansion_right {X : Type} (B : Family X) (u v : Signal X) :
    HasExpansion B u v v := by
  refine ⟨(fun _ => false), (fun _ => false), (fun _ => true), false,
    .konst false, .konst false, .konst true, ?_⟩
  funext z
  simp [expanded, plus, mul, scale]

private theorem expansion_leaf {X : Type} {B : Family X} (u v x y : Signal X)
    (a b c d : Bool) (hx : Aff B x) (hy : Aff B y) :
    HasExpansion B u v (leaf x y u v a b c d) := by
  refine ⟨mul x y,
    plus (scale a y) (plus (scale c x) (fun _ => a && c)),
    plus (scale b y) (plus (scale d x) (fun _ => b && d)),
    xor (a && d) (b && c), ?_, ?_, ?_, leaf_expansion _ _ _ _ _ _ _ _⟩
  · exact .base _ (Or.inr ⟨x, y, hx, hy, rfl⟩)
  · exact .add (affine_scale hy a) (.add (affine_scale hx c) (.konst _))
  · exact .add (affine_scale hy b) (.add (affine_scale hx d) (.konst _))

private theorem expansion_add {X : Type} {B : Family X} {u v f g : Signal X}
    (hf : HasExpansion B u v f) (hg : HasExpansion B u v g) :
    HasExpansion B u v (plus f g) := by
  obtain ⟨q, l, m, e, hq, hl, hm, rfl⟩ := hf
  obtain ⟨r, n, o, h, hr, hn, ho, rfl⟩ := hg
  refine ⟨plus q r, plus l n, plus m o, xor e h,
    .add hq hr, .add hl hn, .add hm ho, ?_⟩
  funext z
  simp only [expanded, plus, mul, scale]
  bool_polynomial

def sourceLeaves {X : Type} (B : Family X) (u v : Signal X) : Family X := fun f =>
  Aff B f ∨ f = u ∨ f = v ∨
    ∃ x y a b c d, Aff B x ∧ Aff B y ∧ f = leaf x y u v a b c d

/-- Every decoder in the two-source leaf span has a quadratic part, two
affine source multipliers, and one Boolean source-product coefficient.
No assumption that the sources themselves are quadratic is used here. -/
theorem every_decoder_expands {X : Type} {B : Family X} {u v f : Signal X}
    (hf : Aff (sourceLeaves B u v) f) : HasExpansion B u v f := by
  induction hf with
  | base f hf =>
    rcases hf with hf | rfl | rfl | ⟨x, y, a, b, c, d, hx, hy, rfl⟩
    · exact expansion_affine u v hf
    · exact expansion_left B _ _
    · exact expansion_right B _ _
    · exact expansion_leaf u v x y a b c d hx hy
  | konst c => exact expansion_affine u v (.konst c)
  | add _ _ ih jh => exact expansion_add ih jh

def normalFiberValue (ca cb level a b : Bool) : Bool :=
  if ca then (if cb then (!level && a) else (level && b)) else (level && a)

private theorem product_on_normal_fiber (ca cb level a b : Bool)
    (hn : (ca || cb) = true) (hf : xor (ca && a) (cb && b) = level) :
    (a && b) = normalFiberValue ca cb level a b := by
  cases ca <;> cases cb <;> cases level <;> cases a <;> cases b <;>
    simp_all [normalFiberValue]

/-- On any nonzero affine-normal fiber of an operand plane, its source
product is an affine function of the operands. Includes XOR fibers and
both levels; `i` may be an arbitrary restriction map. -/
theorem source_affine_on_normal_fiber {X Y : Type} {B : Family Y}
    (i : Y → X) (a b : Signal X) (ca cb level : Bool)
    (hn : (ca || cb) = true)
    (hf : ∀ y, xor (ca && a (i y)) (cb && b (i y)) = level)
    (ha : Aff B (pull i a)) (hb : Aff B (pull i b)) :
    Aff B (pull i (mul a b)) := by
  have he : pull i (mul a b) =
      (fun y => normalFiberValue ca cb level (a (i y)) (b (i y))) := by
    funext y
    exact product_on_normal_fiber ca cb level (a (i y)) (b (i y)) hn (hf y)
  rw [he]
  cases ca <;> cases cb <;> cases level <;>
    simp only [normalFiberValue, Bool.false_eq_true,
      ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and] <;>
    first | exact .konst false | exact ha | exact hb

#print axioms leaf_expansion
#print axioms every_decoder_expands
#print axioms source_affine_on_normal_fiber
end BeyondStrassen.LateTargetsTwoSources
