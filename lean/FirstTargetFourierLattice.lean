import CompatibleGlobalDualNorm

/-! Divisibility of Fourier correlations through unrestricted AND circuits.
This proves the circuit part of the nine-gate Fourier-lattice argument.
It does not assert a two-output lower bound. -/
namespace BeyondStrassen.FirstTargetFourierLattice
open Restriction CompatibleGlobalDualNorm

theorem add_wire_divisibility {X : Type} {B : Family X}
    {u v : Signal X} {phi : Signal X → Int}
    (hphi : GateFunctional phi) (hu : Aff B u) (hv : Aff B v)
    (d : Int) (hdiv : ∀ f, Aff B f → (2*d) ∣ phi f) :
    ∀ f, Aff (addWire B (mul u v)) f → d ∣ phi f := by
  intro f hf
  obtain ⟨c,b,hb,he⟩ := lastCoefficient hf
  cases c with
  | false =>
    have eq : f = b := by
      rw [he]
      funext x
      simp [plus,scale]
    rw [eq]
    exact Int.dvd_trans (Int.dvd_mul_left 2 d) (hdiv b hb)
  | true =>
    have eq : f = plus b (mul u v) := by
      rw [he]
      funext x
      simp [plus,scale]
    rw [eq]
    apply (Int.mul_dvd_mul_iff_left (a := 2) (by decide)).mp
    rw [hphi b u v]
    exact Int.dvd_sub
      (Int.dvd_add (Int.dvd_add (hdiv b hb) (hdiv _ (.add hb hu)))
        (hdiv _ (.add hb hv)))
      (hdiv _ (.add hb (.add hu hv)))

/-- Each arbitrary AND can remove at most one factor of two from a common
divisor of all initially free character correlations. -/
theorem program_divisibility {X : Type} {B T : Family X} {k : Nat}
    {phi : Signal X → Int} (hphi : GateFunctional phi)
    (p : Program k B T) (d : Int)
    (hdiv : ∀ f, Aff B f → (2^k*d : Int) ∣ phi f) :
    ∀ f, T f → d ∣ phi f := by
  induction p with
  | done dec =>
    intro f hf
    simpa using hdiv f (dec f hf)
  | @gate k B T u v hu hv rest ih =>
    apply ih
    apply add_wire_divisibility hphi hu hv (2^k*d)
    intro f hf
    simpa [Int.pow_succ, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hdiv f hf

theorem correlation_divisibility {X : Type} {B T : Family X} {k : Nat}
    (xs : List X) (q : Signal X) (p : Program k B T) (d : Int)
    (hdiv : ∀ f, Aff B f → (2^k*d : Int) ∣ correlation xs q f) :
    ∀ f, T f → d ∣ correlation xs q f :=
  program_divisibility (correlation_gate xs q) p d hdiv

theorem nine_gate_lattice {X : Type} {B T : Family X}
    (xs : List X) (frequency : Signal X) (p : Program 9 B T)
    (hdiv : ∀ f, Aff B f → 262144 ∣ correlation xs frequency f) :
    ∀ f, T f → 512 ∣ correlation xs frequency f := by
  apply correlation_divisibility xs frequency p 512
  exact hdiv

#print axioms add_wire_divisibility
#print axioms program_divisibility
#print axioms correlation_divisibility
#print axioms nine_gate_lattice
end BeyondStrassen.FirstTargetFourierLattice
