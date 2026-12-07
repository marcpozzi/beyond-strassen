import Restriction
import BooleanPolynomialNormalize

/-! Exact signal-preserving identities for a nonadjacent one-direction
prefix. These identities do not assert a rank bound or a classification.
In particular the extra switched term in `original_gate` is retained. -/
namespace BeyondStrassen.NonadjacentPeel
open Restriction BooleanPolynomialNormalize

def original_gate {X : Type} (x u y v : Signal X) : Signal X :=
  mul (plus x u) (plus y v)
def terminal_gate {X : Type} (x t a : Signal X) : Signal X :=
  mul x (plus t a)
def reduced_gate {X : Type} (u y v : Signal X) : Signal X :=
  mul u (plus y v)
def raw_partner {X : Type} (t y a v : Signal X) : Signal X :=
  plus (plus t y) (plus a v)

/-- The scalar splits as a reduced last gate and a new product. The second
factor is raw affine whenever `a+v`, `t`, and `y` are raw affine. -/
theorem scalar_split {X : Type} (x u y v t a : Signal X) :
    plus (original_gate x u y v) (terminal_gate x t a) =
    plus (reduced_gate u y v) (mul x (raw_partner t y a v)) := by
  funext z
  simp only [original_gate,terminal_gate,reduced_gate,raw_partner,plus,mul]
  bool_polynomial

/-- The old intermediate is not just the reduced gate: its switched
term is necessary for preserving arbitrary second-output decoders. -/
theorem retained_intermediate {X : Type} (x u y v : Signal X) :
    original_gate x u y v =
    plus (reduced_gate u y v) (mul x (plus y v)) := by
  funext z
  simp only [original_gate,reduced_gate,plus,mul]
  bool_polynomial

theorem partner_affine {X : Type} {B : Family X} {t y a v : Signal X}
    (ht : Aff B t) (hy : Aff B y) (hav : Aff B (plus a v)) :
    Aff B (raw_partner t y a v) := .add (.add ht hy) hav

private theorem affine_scale {X : Type} {B : Family X} {f : Signal X}
    (hf : Aff B f) (c : Bool) : Aff B (scale c f) := by
  cases c
  · exact .konst false
  · exact hf

/-- On either level of the shared raw factor, every original decoder is
available in the restricted reduced prefix; the assertion covers all
old signals and both old gates simultaneously. -/
theorem branch_preserves_every_decoder {X Y : Type} {B : Family X}
    (x u y v t a : Signal X) (hy : Aff B y) (hv : Aff B v)
    (ht : Aff B t) (ha : Aff B a) (i : Y → X) (delta : Bool)
    (hcut : ∀ z, x (i z) = delta) {f : Signal X}
    (hf : Aff (addWire (addWire B (original_gate x u y v))
      (terminal_gate x t a)) f) :
    Aff (image i (addWire B (reduced_gate u y v))) (pull i f) := by
  let C := image i (addWire B (reduced_gate u y v))
  have old {g : Signal X} (hg : Aff B g) : Aff C (pull i g) :=
    affPull (fun g hg => .base _ ⟨g,Or.inl hg,rfl⟩) hg
  have red : Aff C (pull i (reduced_gate u y v)) :=
    .base _ ⟨_,Or.inr rfl,rfl⟩
  apply affPull (B := addWire (addWire B (original_gate x u y v))
    (terminal_gate x t a)) (C := C) (i := i) ?_ hf
  intro g hg
  rcases hg with (hg | rfl) | rfl
  · exact old (.base _ hg)
  · have he : pull i (original_gate x u y v) =
        plus (pull i (reduced_gate u y v)) (scale delta (pull i (plus y v))) := by
      rw [retained_intermediate]
      funext z
      simp only [pull,plus,mul,scale,hcut]
    rw [he]
    exact .add red (affine_scale (old (.add hy hv)) delta)
  · have he : pull i (terminal_gate x t a) = scale delta (pull i (plus t a)) := by
      funext z
      simp only [pull,terminal_gate,mul,scale,hcut]
    rw [he]
    exact affine_scale (old (.add ht ha)) delta

/-- Any number of leaves using one old signal in either or both operands. -/
def Fan {X : Type} (B : Family X) (h : Signal X) : Family X := fun f =>
  B f ∨ ∃ a b alpha beta, Aff B a ∧ Aff B b ∧
    f = mul (plus a (scale alpha h)) (plus b (scale beta h))

/-- Helpers differing by a raw affine signal define exactly the same
common-helper leaf family. This permits repeated peeling without
introducing a new independent nonlinear helper at each step. -/
theorem fan_rebase {X : Type} {B : Family X} {h v : Signal X}
    (hhv : Aff B (plus h v)) : ∀ f, Fan B h f ↔ Fan B v f := by
  have step {h v : Signal X} (hd : Aff B (plus h v)) :
      ∀ f, Fan B h f → Fan B v f := by
    intro f hf
    rcases hf with hf | ⟨a,b,alpha,beta,ha,hb,rfl⟩
    · exact Or.inl hf
    · right
      refine ⟨plus a (scale alpha (plus h v)),
        plus b (scale beta (plus h v)),alpha,beta,
        .add ha (affine_scale hd alpha),.add hb (affine_scale hd beta),?_⟩
      funext z
      simp only [plus,mul,scale]
      bool_polynomial
  intro f
  constructor
  · exact step hhv f
  · have he : plus v h = plus h v := by funext z; exact Bool.xor_comm _ _
    exact step (he ▸ hhv) f

#print axioms scalar_split
#print axioms retained_intermediate
#print axioms branch_preserves_every_decoder
#print axioms fan_rebase
end BeyondStrassen.NonadjacentPeel
