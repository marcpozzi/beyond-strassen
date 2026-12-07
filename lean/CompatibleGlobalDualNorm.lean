import Restriction

/-! A scalar dual bound valid for arbitrary nonlinear reuse. No degree
assumption is made about any intermediate wire. The only analytic premise
is a bound on an integer-valued functional over the initial free signals.

The finite-correlation instance needs no Fourier formalization: one AND
doubles the bound by an exact four-term character identity. -/
namespace BeyondStrassen.CompatibleGlobalDualNorm
open Restriction

def GateFunctional {X : Type} (phi : Signal X → Int) : Prop :=
  ∀ b u v, 2 * phi (plus b (mul u v)) =
    phi b + phi (plus b u) + phi (plus b v) - phi (plus b (plus u v))

theorem add_wire_bound {X : Type} {B : Family X} {u v : Signal X}
    {phi : Signal X → Int} (hphi : GateFunctional phi)
    (hu : Aff B u) (hv : Aff B v) (M : Nat)
    (hbound : ∀ f, Aff B f → -(M : Int) ≤ phi f ∧ phi f ≤ (M : Int)) :
    ∀ f, Aff (addWire B (mul u v)) f →
      -((2*M : Nat) : Int) ≤ phi f ∧ phi f ≤ ((2*M : Nat) : Int) := by
  intro f hf
  obtain ⟨c,b,hb,he⟩ := lastCoefficient hf
  have h0 := hbound b hb
  cases c with
  | false =>
    have eq : f = b := by
      rw [he]
      funext x
      simp [plus,scale]
    rw [eq]
    omega
  | true =>
    have eq : f = plus b (mul u v) := by
      rw [he]
      funext x
      simp [plus,scale]
    rw [eq]
    have h1 := hbound (plus b u) (.add hb hu)
    have h2 := hbound (plus b v) (.add hb hv)
    have h3 := hbound (plus b (plus u v)) (.add hb (.add hu hv))
    have identity := hphi b u v
    omega

theorem program_bound {X : Type} {B T : Family X} {k : Nat}
    {phi : Signal X → Int} (hphi : GateFunctional phi)
    (p : Program k B T) (M : Nat)
    (hbound : ∀ f, Aff B f → -(M : Int) ≤ phi f ∧ phi f ≤ (M : Int)) :
    ∀ f, T f →
      -((2^k*M : Nat) : Int) ≤ phi f ∧ phi f ≤ ((2^k*M : Nat) : Int) := by
  induction p generalizing M with
  | done dec =>
    intro f hf
    simpa using hbound f (dec f hf)
  | @gate k B T u v hu hv rest ih =>
    have hb := add_wire_bound hphi hu hv M hbound
    have h := ih (2*M) hb
    intro f hf
    simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h f hf

def character (b : Bool) : Int := if b then -1 else 1

private theorem character_gate (q b u v : Bool) :
    2 * character (xor q (xor b (u && v))) =
      character (xor q b) + character (xor q (xor b u)) +
      character (xor q (xor b v)) - character (xor q (xor b (xor u v))) := by
  cases q <;> cases b <;> cases u <;> cases v <;> rfl

def correlation {X : Type} (xs : List X) (q f : Signal X) : Int :=
  (xs.map (fun x => character (xor (q x) (f x)))).sum

theorem correlation_gate {X : Type} (xs : List X) (q : Signal X) :
    GateFunctional (correlation xs q) := by
  intro b u v
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := character_gate (q x) (b x) (u x) (v x)
    simp only [correlation, List.map_cons, List.sum_cons, plus, mul] at ih ⊢
    omega

theorem correlation_self {X : Type} (xs : List X) (q : Signal X) :
    correlation xs q q = (xs.length : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [correlation, List.map_cons, List.sum_cons] at ih ⊢
    have hx : character (xor (q x) (q x)) = 1 := by cases q x <;> rfl
    rw [hx, ih]
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one]
    omega

/-- Every k-gate circuit needs an initial free decoder having enough
correlation with its target. The statement includes arbitrary promise lists
and fully unrestricted nonlinear gates. -/
theorem correlation_lower_bound {X : Type} {B T : Family X} {k : Nat}
    (xs : List X) (q : Signal X) (p : Program k B T) (hq : T q)
    (M : Nat)
    (hbound : ∀ f, Aff B f →
      -(M : Int) ≤ correlation xs q f ∧ correlation xs q f ≤ (M : Int)) :
    xs.length ≤ 2^k*M := by
  have h := (program_bound (correlation_gate xs q) p M hbound) q hq
  rw [correlation_self] at h
  exact_mod_cast h.2

#print axioms add_wire_bound
#print axioms program_bound
#print axioms correlation_gate
#print axioms correlation_lower_bound
end BeyondStrassen.CompatibleGlobalDualNorm
