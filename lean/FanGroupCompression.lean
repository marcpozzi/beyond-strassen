import Restriction
import BooleanPolynomialNormalize

/-! Exact full-XOR compression of selected and complementary fan groups.
Each nonempty group with fixed partner sum saves one product. The entire
reference sum and the selected decoder are both preserved modulo affine
functions. Geometric independence and the circuit classification are not
assumed or proved by this algebraic lemma. -/
namespace BeyondStrassen.FanGroupCompression
open Restriction BooleanPolynomialNormalize

structure Pair (X : Type) where
  left : Signal X
  right : Signal X

def sum {X : Type} : List (Signal X) → Signal X
  | [] => fun _ => false
  | f::fs => plus f (sum fs)
def products {X : Type} (ps : List (Pair X)) : List (Signal X) :=
  ps.map (fun p => mul p.left p.right)
def partners {X : Type} (ps : List (Pair X)) : Signal X := sum (ps.map Pair.left)
def shifted {X : Type} (m : Signal X) (ps : List (Pair X)) : List (Pair X) :=
  ps.map (fun p => ⟨p.left,plus p.right m⟩)
def affinePair {X : Type} (B : Family X) (p : Pair X) : Prop :=
  Aff B p.left ∧ Aff B p.right

private theorem shifted_sum {X : Type} (ps : List (Pair X)) (m : Signal X) :
    sum (products (shifted m ps)) =
      plus (sum (products ps)) (mul (partners ps) m) := by
  induction ps with
  | nil => funext x; simp [products,shifted,partners,sum,plus,mul]
  | cons p ps ih =>
    change plus (mul p.left (plus p.right m)) (sum (products (shifted m ps))) = _
    rw [ih]
    funext x
    simp only [products,partners,List.map_cons,sum,plus,mul]
    bool_polynomial

/-- The pivot product is removed, not merely replaced by another oracle. -/
theorem compress_group {X : Type} (p : Pair X) (ps : List (Pair X))
    (delta : Bool) (h : partners (p::ps) = fun _ => delta) :
    sum (products (p::ps)) =
      plus (sum (products (shifted p.right ps))) (scale delta p.right) := by
  rw [shifted_sum]
  funext x
  have hx := congrFun h x
  change xor (p.left x) (partners ps x) = delta at hx
  change xor (p.left x && p.right x) (sum (products ps) x) =
    xor (xor (sum (products ps) x) (partners ps x && p.right x))
      (delta && p.right x)
  rw [← hx]
  bool_polynomial

theorem shifted_affine {X : Type} {B : Family X} (m : Signal X)
    (hm : Aff B m) (ps : List (Pair X))
    (hp : ∀ p ∈ ps, affinePair B p) :
    ∀ p ∈ shifted m ps, affinePair B p := by
  intro p h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  exact ⟨(hp q hq).1,.add (hp q hq).2 hm⟩

private theorem sum_append {X : Type} (as bs : List (Signal X)) :
    sum (as ++ bs) = plus (sum as) (sum bs) := by
  induction as with
  | nil => funext x; simp [sum,plus]
  | cons a as ih =>
    change plus a (sum (as ++ bs)) = _
    rw [ih]
    funext x
    exact (Bool.xor_assoc _ _ _).symm

private theorem affine_scale {X : Type} {B : Family X} {f : Signal X}
    (hf : Aff B f) (c : Bool) : Aff B (scale c f) := by
  cases c
  · exact .konst false
  · exact hf

/-- Two fixed partner sums save exactly two products. The first identity
preserves the full target XOR; the second preserves the selected group. -/
theorem compress_both_groups {X : Type} {B : Family X}
    (p q : Pair X) (ps qs : List (Pair X)) (delta epsilon : Bool)
    (hp : affinePair B p) (hq : affinePair B q)
    (hps : ∀ r ∈ ps, affinePair B r) (hqs : ∀ r ∈ qs, affinePair B r)
    (hleft : partners (p::ps) = fun _ => delta)
    (hright : partners (q::qs) = fun _ => epsilon) :
    ∃ left right : List (Pair X), ∃ offset selectedOffset : Signal X,
      left.length + right.length + 2 = (p::ps).length + (q::qs).length ∧
      (∀ r ∈ left ++ right, affinePair B r) ∧
      Aff B offset ∧ Aff B selectedOffset ∧
      plus (sum (products (p::ps))) (sum (products (q::qs))) =
        plus (sum (products (left ++ right))) offset ∧
      sum (products (p::ps)) = plus (sum (products left)) selectedOffset := by
  refine ⟨shifted p.right ps,shifted q.right qs,
    plus (scale delta p.right) (scale epsilon q.right),scale delta p.right,
    ?_,?_,.add (affine_scale hp.2 delta) (affine_scale hq.2 epsilon),
    affine_scale hp.2 delta,?_,compress_group p ps delta hleft⟩
  · simp only [shifted,List.length_map,List.length_cons]
    omega
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact shifted_affine p.right hp.2 ps hps r hr
    · exact shifted_affine q.right hq.2 qs hqs r hr
  · rw [compress_group p ps delta hleft,compress_group q qs epsilon hright]
    simp only [products,List.map_append,sum_append]
    funext x
    simp only [plus]
    bool_polynomial

#print axioms compress_group
#print axioms compress_both_groups
end BeyondStrassen.FanGroupCompression
