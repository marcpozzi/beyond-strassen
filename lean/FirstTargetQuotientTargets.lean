import FirstTargetQuotient
import ThreeByThreeLowerModel

/-! The quadratic-section bridge applies to the repository's actual scalar
matrix targets, not just an abstract quadratic predicate. The affine
coordinate maps and promise section remain explicit hypotheses. -/

namespace BeyondStrassen.FirstTargetQuotientTargets
open Restriction FirstTargetQuotient ThreeByThreeLower

private theorem input_affine (i : Nat) (hi : i < 18) : Aff inputs (input i) :=
  .base _ ⟨i,hi,rfl⟩

theorem port_quadratic (i j : Nat) (hi : i < 3) (hj : j < 3) :
    Quad inputs (port i j) := by
  exact .add
    (.product (input_affine (3*i) (by omega)) (input_affine (9+j) (by omega)))
    (.add
      (.product (input_affine (3*i+1) (by omega)) (input_affine (12+j) (by omega)))
      (.product (input_affine (3*i+2) (by omega)) (input_affine (15+j) (by omega))))

private theorem qAux_quadratic (m : Mask) (n : Nat) (hn : n ≤ 9) :
    Quad inputs (qAux n m) := by
  induction n with
  | zero => exact .affine (.konst false)
  | succ n ih =>
    have hp := port_quadratic (n/3) (n%3) (by omega) (by omega)
    have ht := ih (by omega)
    have hc : Quad inputs (fun x => m.getLsbD n && port (n/3) (n%3) x) := by
      cases he : m.getLsbD n with
      | false => simp only [Bool.false_and]; exact .affine (.konst false)
      | true => simp only [Bool.true_and]; exact hp
    exact .add hc ht

/-- All scalar matrix-output combinations are quadratic over their actual
eighteen original input bits. -/
theorem target_quadratic (m : Mask) : Quad inputs (q m) :=
  qAux_quadratic m 9 (by decide)

/-- With explicit affine coordinates and a promised section, the original
selected decoder is exactly q_m or q_m+st on the full cube. This theorem
does not normalize any other prefix wire or prove a gate lower bound. -/
theorem target_constant_completion_of_section {Z Y : Type}
    {B : Family Z} {C : Family Y}
    (m : Mask) (coordinates : FiberSpace Z → X)
    (hcoordinates : ∀ f, inputs f → Aff (fiberInputs B) (pull coordinates f))
    (π : FiberSpace Z → Y) (σ : Y → FiberSpace Z)
    (hsection : ∀ y, π (σ y) = y)
    (hσ : ∀ f, fiberInputs B f → Aff C (pull σ f))
    (hπ : ∀ f, C f → Aff (fiberInputs B) (pull π f))
    (a : Signal (FiberSpace Z)) (H : Signal Y)
    (ha : Aff (fiberInputs B) a)
    (hpromise : ∀ y, ((σ y).2.1 && (σ y).2.2) = false)
    (hagrees : ∀ x, (x.2.1 && x.2.2) = false →
      xor (a x) (H (π x)) = q m (coordinates x)) :
    ∃ d : Bool, plus a (pull π H) =
      plus (pull coordinates (q m)) (scale d (mul sCoord tCoord)) :=
  constant_completion_of_section π σ hsection hσ hπ
    (pull coordinates (q m)) a H (quadPull hcoordinates (target_quadratic m))
    ha hpromise hagrees

#print axioms target_quadratic
#print axioms target_constant_completion_of_section
end BeyondStrassen.FirstTargetQuotientTargets
