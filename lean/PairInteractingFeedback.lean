import Restriction

/-!
An exact normal form for a two-gate suffix, with unrestricted feedback.

The free family may already contain arbitrary nonlinear functions, and the
domain may be a promise set. This does not assert a quadratic rank bound.
The algebraic reduction is Lemma 12 of Alhodali--Morse,
https://arxiv.org/html/2611.15992v2, expressed in the existing circuit model.
-/
namespace BeyondStrassen.Restriction

private theorem aff_scale {X : Type} {B : Family X} {f : Signal X}
    (hf : Aff B f) (c : Bool) : Aff B (scale c f) := by
  cases c with
  | false =>
    have eq : scale false f = (fun _ => false) := by funext x; simp [scale]
    rw [eq]
    exact .konst false
  | true =>
    have eq : scale true f = f := by funext x; simp [scale]
    rw [eq]
    exact hf

private theorem feedback_one_bool (f h w t v c : Bool)
    (he : xor (f && xor h w) t = xor v (c && w)) :
    xor (xor f c && xor w h) t = xor v (c && h) := by
  cases f <;> cases h <;> cases w <;> cases t <;> cases v <;> cases c <;>
    first | rfl | cases he

private theorem feedback_two_bool (f h w t v c : Bool)
    (he : xor (xor f w && xor h w) t = xor v (c && w)) :
    xor (xor (xor (xor f h) true) c && xor w f) t = xor v (c && f) := by
  cases f <;> cases h <;> cases w <;> cases t <;> cases v <;> cases c <;>
    first | rfl | cases he

/-- Any product using one extra wire reduces either to a product of old
signals, with the extra wire still allowed in its decoder, or to a single
feedback factor, with its decoder using only old signals. -/
theorem feedback_normalization {X : Type} {B : Family X}
    {w F H T : Signal X}
    (hF : Aff (addWire B w) F) (hH : Aff (addWire B w) H)
    (hT : Aff (addWire B w) (plus (mul F H) T)) :
    (∃ f h, Aff B f ∧ Aff B h ∧ Aff (addWire B w) (plus (mul f h) T)) ∨
    (∃ k C, Aff B k ∧ Aff B C ∧ Aff B (plus (mul k (plus w C)) T)) := by
  obtain ⟨s, f, hf, rfl⟩ := lastCoefficient hF
  obtain ⟨t, h, hh, rfl⟩ := lastCoefficient hH
  obtain ⟨c, v, hv, he⟩ := lastCoefficient hT
  cases s <;> cases t
  · left
    refine ⟨f, h, hf, hh, ?_⟩
    have eq : plus (mul (plus f (scale false w)) (plus h (scale false w))) T =
        plus (mul f h) T := by funext x; simp [plus, scale, mul]
    rw [eq] at hT
    exact hT
  · right
    refine ⟨plus f (fun _ => c), h, .add hf (.konst c), hh, ?_⟩
    have eq : plus (mul (plus f (fun _ => c)) (plus w h)) T =
        plus v (scale c h) := by
      funext x
      apply feedback_one_bool
      simpa [plus, mul, scale] using congrFun he x
    rw [eq]
    exact .add hv (aff_scale hh c)
  · right
    refine ⟨plus h (fun _ => c), f, .add hh (.konst c), hf, ?_⟩
    have eq : plus (mul (plus h (fun _ => c)) (plus w f)) T =
        plus v (scale c f) := by
      funext x
      apply feedback_one_bool
      simpa [plus, mul, scale, Bool.and_comm] using congrFun he x
    rw [eq]
    exact .add hv (aff_scale hf c)
  · right
    refine ⟨plus (plus (plus f h) (fun _ => true)) (fun _ => c), f,
      .add (.add (.add hf hh) (.konst true)) (.konst c), hf, ?_⟩
    have eq : plus
        (mul (plus (plus (plus f h) (fun _ => true)) (fun _ => c)) (plus w f)) T =
        plus v (scale c f) := by
      funext x
      apply feedback_two_bool
      simpa [plus, mul, scale] using congrFun he x
    rw [eq]
    exact .add hv (aff_scale hf c)

private theorem one_gate_readout {X : Type} {B : Family X} {T : Signal X}
    (p : Program 1 B (fun f => f = T)) :
    ∃ F H, Aff B F ∧ Aff B H ∧ Aff B (plus (mul F H) T) := by
  cases p with
  | @gate _ _ _ F H hF hH rest =>
    cases rest with
    | done dec =>
      obtain ⟨c, b, hb, he⟩ := lastCoefficient (dec T rfl)
      cases c with
      | false =>
        refine ⟨(fun _ => false), (fun _ => false), .konst false, .konst false, ?_⟩
        have eq : plus (mul (fun _ => false) (fun _ => false)) T = b := by
          rw [he]
          funext x
          simp [plus, mul, scale]
        rw [eq]
        exact hb
      | true =>
        refine ⟨_, _, hF, hH, ?_⟩
        have eq : plus (mul F H) T = b := by
          rw [he]
          funext x
          simp only [plus, mul, scale, Bool.true_and]
          generalize b x = a
          generalize (_ && _) = d
          cases a <;> cases d <;> rfl
        rw [eq]
        exact hb

/-- A complete two-gate suffix has only these two algebraic cases. Both retain
all free nonlinear signals from the preceding circuit; no depth restriction
has been imposed. -/
theorem two_gate_readout_normal_form {X : Type} {B : Family X} {T : Signal X}
    (p : Program 2 B (fun f => f = T)) :
    ∃ u v, Aff B u ∧ Aff B v ∧
      ((∃ f h, Aff B f ∧ Aff B h ∧
          Aff (addWire B (mul u v)) (plus (mul f h) T)) ∨
       (∃ k C, Aff B k ∧ Aff B C ∧
          Aff B (plus (mul k (plus (mul u v) C)) T))) := by
  cases p with
  | gate hu hv rest =>
    obtain ⟨F, H, hF, hH, hT⟩ := one_gate_readout rest
    exact ⟨_, _, hu, hv, feedback_normalization hF hH hT⟩

/-- Split off the last two paid gates while retaining their common prefix. -/
theorem last_two_cut {X : Type} {k : Nat} {B T : Family X}
    (p : Program (k + 2) B T) :
    ∃ C, Program k B C ∧ Program 2 C T := by
  induction k generalizing B with
  | zero =>
    exact ⟨B, .done (fun f hf => .base f hf), p⟩
  | succ k ih =>
    cases p with
    | gate hu hv rest =>
      obtain ⟨C, hpre, suffix⟩ := ih rest
      exact ⟨C, .gate hu hv hpre, suffix⟩

/-- The first wire of the two-gate suffix is shared by every output. The case
choice and the free decoders may depend on the output. -/
theorem interacting_tail_normal_form {X : Type} {k : Nat} {B T : Family X}
    (p : Program (k + 2) B T) :
    ∃ C u v, Program k B C ∧ Aff C u ∧ Aff C v ∧
      ∀ r, T r →
        ((∃ f h, Aff C f ∧ Aff C h ∧
            Aff (addWire C (mul u v)) (plus (mul f h) r)) ∨
         (∃ a b, Aff C a ∧ Aff C b ∧
            Aff C (plus (mul a (plus (mul u v) b)) r))) := by
  obtain ⟨C, hpre, suffix⟩ := last_two_cut p
  cases suffix with
  | gate hu hv rest =>
    refine ⟨C, _, _, hpre, hu, hv, ?_⟩
    intro r hr
    have singleton : Program 1 _ (fun f => f = r) :=
      decode rest (by intro f hf; subst f; exact .base r hr)
    obtain ⟨F, H, hF, hH, hT⟩ := one_gate_readout singleton
    exact feedback_normalization hF hH hT

#print axioms feedback_normalization
#print axioms two_gate_readout_normal_form
#print axioms last_two_cut
#print axioms interacting_tail_normal_form
end BeyondStrassen.Restriction
