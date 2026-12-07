/-! Exact one-fresh-direction last-gate reduction.

The theorem is a Boolean fiber identity. It permits arbitrary old functions
and proves neither their affineness nor an unrestricted gate lower bound.
-/
namespace BeyondStrassen.FirstTargetElevenOneFresh

def lastValue (r u v t : Bool) : Bool := Bool.xor r ((Bool.xor t u) && v)
def targetValue (q l t : Bool) : Bool := Bool.xor q (t && l)

private theorem zero_fiber (r u v q l : Bool)
    (he : lastValue r u v false = targetValue q l false) :
    Bool.xor r (u && v) = q := by
  simpa [lastValue, targetValue] using he

private theorem recover_operand (r u v q l : Bool)
    (h0 : lastValue r u v false = targetValue q l false)
    (h1 : lastValue r u v true = targetValue q l true) : v = l := by
  cases r <;> cases u <;> cases v <;> cases q <;> cases l <;>
    simp_all [lastValue, targetValue]

/-- Agreement on `t*h=0` says exactly that the zero fiber is correct and
that the old last-gate operand differs from the target derivative by a
multiple of `h`. The multiplier is an arbitrary Boolean function. -/
theorem promise_agreement_iff {Z : Type} (r u v q l h : Z → Bool) :
    (∀ z t, (t && h z) = false →
      lastValue (r z) (u z) (v z) t = targetValue (q z) (l z) t) ↔
    (∀ z, Bool.xor (r z) (u z && v z) = q z) ∧
      ∃ w : Z → Bool, ∀ z, v z = Bool.xor (l z) (h z && w z) := by
  constructor
  · intro he
    constructor
    · intro z
      exact zero_fiber _ _ _ _ _ (he z false (by simp))
    · refine ⟨fun z => Bool.xor (v z) (l z), ?_⟩
      intro z
      change v z = Bool.xor (l z) (h z && Bool.xor (v z) (l z))
      cases hh : h z with
      | false =>
        have hv : v z = l z := recover_operand _ _ _ _ _
          (he z false (by simp)) (he z true (by simp [hh]))
        simp [hv]
      | true =>
        cases v z <;> cases l z <;> rfl
  · rintro ⟨h0, w, hv⟩ z t ht
    have hz := h0 z
    have hzv := hv z
    cases hr : r z <;> cases hu : u z <;> cases hv' : v z <;>
      cases hq : q z <;> cases hl : l z <;> cases hh : h z <;>
      cases hw : w z <;> cases t <;>
      simp_all [lastValue, targetValue]

/-- Both original operands may contain the fresh direction. This identity
normalizes that case without a gate or a new function. -/
theorem normalize_two_fresh_coefficients (t u v : Bool) :
    ((Bool.xor t u) && (Bool.xor t v)) = ((Bool.xor t u) && (Bool.xor (Bool.xor u v) true)) := by
  cases t <;> cases u <;> cases v <;> rfl

/-- No affine conclusion about the recovered multiplier follows from the
fiber condition: every Boolean multiplier is realizable at this level. -/
theorem arbitrary_multiplier_agrees {Z : Type} (q l h u w : Z → Bool) :
    let v := fun z => Bool.xor (l z) (h z && w z)
    let r := fun z => Bool.xor (q z) (u z && v z)
    ∀ z t, (t && h z) = false →
      lastValue (r z) (u z) (v z) t = targetValue (q z) (l z) t := by
  dsimp
  apply (promise_agreement_iff _ _ _ _ _ _).mpr
  constructor
  · intro z
    cases q z <;> cases u z <;> cases l z <;> cases h z <;> cases w z <;> rfl
  · exact ⟨w, fun _ => rfl⟩

#print axioms promise_agreement_iff
#print axioms normalize_two_fresh_coefficients
#print axioms arbitrary_multiplier_agrees
end BeyondStrassen.FirstTargetElevenOneFresh
