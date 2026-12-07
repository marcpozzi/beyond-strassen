import NonlinearDummyFiber

/-! The nonlinear-fiber deletion with an actual paid prefix. The helper u
is computed before the deleted gate; it is never added to the initial
input family as a free oracle. Every original output decoder and every
previously available signal is retained. No rank lower bound is asserted. -/
namespace BeyondStrassen.NonlinearDummyPrefix
open Restriction NonlinearDummyFiber CompatibleGlobalDualNorm

/-- The already computed old family, together with the fresh raw input. -/
def withFresh {Z : Type} (C : Family Z) : Family (Z × Bool) :=
  addWire (image Prod.fst C) fresh

/-- Outputs on the graph plus all signals that were free at the cut. -/
def branchFamily {Z : Type} (C : Family Z) (T : Family (Z × Bool))
    (u : Signal Z) (delta : Bool) : Family Z :=
  fun f => image (fiber u delta) T f ∨ Aff C f

private theorem chain {Z : Type} {l k : Nat} {B C T : Family Z}
    (p : Program l B C) (q : Program k C T) : Program (l+k) B T := by
  induction p generalizing k T with
  | done dec =>
    rw [Nat.zero_add]
    exact decode (programPull q id (C := _) dec)
      (fun f hf => .base _ ⟨f,hf,rfl⟩)
  | @gate l B C a b ha hb tail ih =>
    rw [Nat.succ_add]
    exact .gate ha hb (ih q)

/-- A program retains every signal that was already available at its input. -/
private theorem retain_available {Z : Type} {k : Nat} {B T : Family Z}
    (p : Program k B T) (D : Family Z) (free : ∀ f, D f → Aff B f) :
    Program k B (fun f => T f ∨ D f) := by
  induction p generalizing D with
  | done dec =>
    apply Program.done
    intro f hf
    rcases hf with hf | hf
    · exact dec f hf
    · exact free f hf
  | gate ha hb tail ih =>
    exact .gate ha hb (ih D (fun f hf => weaken (free f hf)))

private theorem lift_affine {Z : Type} {C : Family Z} {f : Signal Z}
    (hf : Aff C f) : Aff (withFresh C) (lift f) :=
  affPull (i := Prod.fst) (fun g hg => .base _ (Or.inl ⟨g,hg,rfl⟩)) hf

/-- A prefix which ignores the fresh input is still an actual same-cost
prefix when that raw input is present. -/
theorem lift_prefix {Z : Type} {l : Nat} {B C : Family Z}
    (p : Program l B C) : Program l (withFresh B) (withFresh C) := by
  have lifted : Program l (withFresh B) (image Prod.fst C) :=
    programPull p Prod.fst (fun f hf => .base _ (Or.inl ⟨f,hf,rfl⟩))
  exact retain_available lifted (fun f => f = fresh)
    (fun f hf => .base _ (Or.inr hf))

/-- The unreduced program really pays for the old prefix before using u,v. -/
theorem original_prefix_and_tail {Z : Type} {l k : Nat} {B C : Family Z}
    {T : Family (Z × Bool)} (p : Program l B C) (u v : Signal Z)
    (hu : Aff C u) (hv : Aff C v)
    (tail : Program k
      (addWire (withFresh C) (mul (plus fresh (lift u)) (lift v))) T) :
    Program (l+(k+1)) (withFresh B) T := by
  apply chain (lift_prefix p)
  exact .gate (.add (.base _ (Or.inr rfl)) (lift_affine hu))
    (lift_affine hv) tail

private theorem map_before {Z : Type} {C : Family Z} {u : Signal Z}
    (hu : Aff C u) (delta : Bool) :
    ∀ f, withFresh C f → Aff C (pull (fiber u delta) f) := by
  intro f hf
  rcases hf with ⟨g,hg,rfl⟩ | rfl
  · exact .base _ hg
  · exact .add hu (.konst delta)

/-- Delete the first fresh-input gate on either nonlinear fiber, retaining
all original output decoders and the old helper u. The actual prefix p is
composed back in, so u is not granted at the original input. -/
theorem actual_prefix_fiber_transfer {Z : Type} {l k : Nat} {B C : Family Z}
    {T : Family (Z × Bool)} (p : Program l B C) (u v : Signal Z)
    (hu : Aff C u) (hv : Aff C v) (delta : Bool)
    (tail : Program k
      (addWire (withFresh C) (mul (plus fresh (lift u)) (lift v))) T) :
    Program (l+k) B (branchFamily C T u delta) := by
  have reduced : Program k C (image (fiber u delta) T) :=
    discard_dummy_gate u v delta tail (map_before hu delta) hv
  exact chain p (retain_available reduced (Aff C) (fun _ hf => hf))

/-- Every decoder of the entire original output family survives the graph. -/
theorem original_decoder_retained {Z : Type} {C : Family Z}
    {T : Family (Z × Bool)} (u : Signal Z) (delta : Bool)
    {a : Signal (Z × Bool)} (ha : Aff T a) :
    Aff (branchFamily C T u delta) (pull (fiber u delta) a) :=
  affPull (fun f hf => .base _ (Or.inl ⟨f,hf,rfl⟩)) ha

/-- The graph helper and every old free signal remain available as outputs
of the reduced paid program, even if omitted from the original readout. -/
theorem old_decoder_retained {Z : Type} {C : Family Z}
    {T : Family (Z × Bool)} (u : Signal Z) (delta : Bool)
    {a : Signal Z} (ha : Aff C a) :
    Aff (branchFamily C T u delta) a := .base _ (Or.inr ha)

/-- In particular, a fresh-input-independent target remains literally the
same target on both graph programs. -/
theorem independent_target_retained {Z : Type} {C : Family Z}
    {T : Family (Z × Bool)} (u q : Signal Z) (delta : Bool)
    (hq : Aff T (lift q)) : Aff (branchFamily C T u delta) q :=
  original_decoder_retained u delta hq

/-- A scalar-program decoder bound can be applied to the actual two branch
programs. The scalar bound itself remains an explicit hypothesis; this
bridge does not assert the missing geometric or classification theorem. -/
theorem actual_prefix_correlation_transfer {Z : Type} {l k : Nat}
    {B C : Family Z} {T : Family (Z × Bool)} (p : Program l B C)
    (u v q ell f : Signal Z) (a : Signal (Z × Bool))
    (hu : Aff C u) (hv : Aff C v) (hell : Aff C ell)
    (tail : Program k
      (addWire (withFresh C) (mul (plus fresh (lift u)) (lift v))) T)
    (hf : Aff T (lift f)) (ha : Aff T a) (xs : List Z) (M : Nat)
    (bound : ∀ D : Family Z, Program (l+k) B D → Aff D f →
      ∀ b, Aff D b →
        -(M : Int) ≤ correlation xs q b ∧ correlation xs q b ≤ (M : Int)) :
    -((4*M : Nat) : Int) ≤ correlation (cube xs) (target q ell) a ∧
      correlation (cube xs) (target q ell) a ≤ ((4*M : Nat) : Int) := by
  apply correlation_transfer xs q ell u a (fun delta => branchFamily C T u delta) M
  · intro delta
    exact old_decoder_retained u delta hu
  · intro delta
    exact old_decoder_retained u delta hell
  · intro delta
    exact original_decoder_retained u delta ha
  · intro delta b hb
    exact bound (branchFamily C T u delta)
      (actual_prefix_fiber_transfer p u v hu hv delta tail)
      (independent_target_retained u f delta hf) b hb

#print axioms lift_prefix
#print axioms original_prefix_and_tail
#print axioms actual_prefix_fiber_transfer
#print axioms original_decoder_retained
#print axioms old_decoder_retained
#print axioms independent_target_retained
#print axioms actual_prefix_correlation_transfer
end BeyondStrassen.NonlinearDummyPrefix
