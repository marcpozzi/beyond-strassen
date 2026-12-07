import FirstTargetDependentExtras
import FirstTargetFixedPrefixSharp
import CompatibleFixedPrefixBridge

/-! A new unrestricted suffix exclusion for the concrete eighteen-input
pair promise. Enlarge the fixed eight-product oracle by w=u*v and
h=a*(b+w), with arbitrary free affine operands. Even with both nonlinear
signals supplied, three further arbitrary ANDs cannot compute q174.

This covers the surplus-one three-gate replacement
w=bd, h=c(a+w), l=(b+c)(a+d+w+1) of two quadratic products ab,cd:
l=ab+cd+h+b+c. It is a family exclusion, not a classification of every
nine-gate prefix and not the unrestricted matrix lower bound eighteen. -/
namespace BeyondStrassen.FirstTargetFixedNonlinear
open Restriction CompatibleGlobalDualNorm CompatibleFixedPrefixLower
open CompatibleFixedPrefixBridge FirstTargetDependentExtras
open FirstTargetFixedPrefixSharp

/-- A successful five-gate suffix saturates the sharp bound. It admits a
realization with no dependencies among its five new paid wires, retaining
every original decoder. Dependence on the supplied oracle is still free. -/
theorem optimal_five_suffix_no_feedback {T : Family X}
    (prog : Program 5 Free T) {f : Signal X} (hf : T f)
    (hagrees : ∀ x, promise x = false → f x = target x) :
    ∃ (s : FirstTargetGlobalReverseMass.Shape 5)
      (r : FirstTargetReverseSemantics.Realization Free s),
      FirstTargetGlobalReverseMass.NoFeedback s ∧
      FirstTargetReverseSemantics.Represents r T := by
  apply FirstTargetReverseSemantics.program_saturation_preserves_decoders
    prog weighted_gate 12288 (by decide) free_weighted_bound_sharp f hf
  exact weighted_agreement f hagrees

theorem suffix_lower_four {u v a b : Signal X}
    (hu : Aff Free u) (hv : Aff Free v) (ha : Aff Free a) (hb : Aff Free b)
    {k : Nat} {T : Family X} (prog : Program k (Extra Free u v a b) T)
    {f : Signal X} (hf : T f)
    (hagrees : ∀ x, promise x = false → f x = target x) : 4 ≤ k := by
  by_cases hk : 4 ≤ k
  · exact hk
  · have h := dependent_extra_suffix_bound hu hv ha hb weighted_gate 12288
      free_weighted_bound_sharp prog f hf
    have he := weighted_agreement f hagrees
    have hp : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    have hbnd : (2^k*(3*12288) : Nat) ≤ 294912 := by
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    have hbnd' : ((2^k*(3*12288) : Nat) : Int) ≤ 294912 := by omega
    omega

/-- Multiple nonlinear signals sharing a common supplied quadratic (or
other free signal) are all covered together. -/
theorem switched_suffix_lower_four {h : Signal X} (hh : Aff Free h)
    {k : Nat} {T : Family X} (prog : Program k (Switched Free h) T)
    {f : Signal X} (hf : T f)
    (hagrees : ∀ x, promise x = false → f x = target x) : 4 ≤ k := by
  by_cases hk : 4 ≤ k
  · exact hk
  · have h := program_bound weighted_gate prog (2*12288)
      (switched_decoder_bound hh weighted_gate 12288 free_weighted_bound_sharp) f hf
    have he := weighted_agreement f hagrees
    have hp : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    have hbnd : (2^k*(2*12288) : Nat) ≤ 196608 := by
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    have hbnd' : ((2^k*(2*12288) : Nat) : Int) ≤ 196608 := by omega
    omega

private theorem original_extra_pull {u v a b : Signal Original}
    (f : Signal Original) (hf : Extra OriginalFree u v a b f) :
    Aff (Extra Free (pull join u) (pull join v) (pull join a) (pull join b))
      (pull join f) := by
  rcases hf with (hf | rfl) | rfl
  · exact weaken (weaken (original_free_pull f hf))
  · exact .base _ (Or.inl (Or.inr rfl))
  · exact .base _ (Or.inr rfl)

/-- Endpoint on the existing original input and zero-product interfaces.
Every suffix gate is unrestricted; all supplied signals are retained. -/
theorem original_dependent_suffix_lower_four {u v a b : Signal Original}
    (hu : Aff OriginalFree u) (hv : Aff OriginalFree v)
    (ha : Aff OriginalFree a) (hb : Aff OriginalFree b)
    {k : Nat}
    (prog : Program k
      (image (Subtype.val : OriginalPromise → Original) (Extra OriginalFree u v a b))
      (image (Subtype.val : OriginalPromise → Original)
        (fun f => f = ThreeByThreeLower.q 174))) : 4 ≤ k := by
  obtain ⟨D,pD,dec⟩ := programLift prog (B := Extra OriginalFree u v a b)
    (i := (Subtype.val : OriginalPromise → Original)) (by
      rintro _ ⟨f,hf,rfl⟩
      exact ⟨f,.base _ hf,rfl⟩)
  obtain ⟨f,hf,ef⟩ := dec
    (pull (Subtype.val : OriginalPromise → Original) (ThreeByThreeLower.q 174))
    ⟨ThreeByThreeLower.q 174,rfl,rfl⟩
  have pf : Program k (Extra OriginalFree u v a b) (fun h => h=f) := by
    apply decode pD
    rintro _ rfl
    exact hf
  have pp := programPull pf join original_extra_pull
  apply suffix_lower_four (affPull original_free_pull hu)
    (affPull original_free_pull hv) (affPull original_free_pull ha)
    (affPull original_free_pull hb) pp (f := pull join f) ⟨f,rfl,rfl⟩
  intro x hx
  have hp : originalProduct 278 98304 (join x) = false := by
    rw [← promise_model]
    exact hx
  have hh := congrFun ef (⟨join x,hp⟩ : OriginalPromise)
  change f (join x) = ThreeByThreeLower.q 174 (join x) at hh
  exact hh.trans (target_model x).symm

/-- The switched-family exclusion on the original q174 promise interface. -/
theorem original_switched_suffix_lower_four {h : Signal Original}
    (hh : Aff OriginalFree h) {k : Nat}
    (prog : Program k
      (image (Subtype.val : OriginalPromise → Original) (Switched OriginalFree h))
      (image (Subtype.val : OriginalPromise → Original)
        (fun f => f = ThreeByThreeLower.q 174))) : 4 ≤ k := by
  obtain ⟨D,pD,dec⟩ := programLift prog (B := Switched OriginalFree h)
    (i := (Subtype.val : OriginalPromise → Original)) (by
      rintro _ ⟨f,hf,rfl⟩
      exact ⟨f,.base _ hf,rfl⟩)
  obtain ⟨f,hf,ef⟩ := dec
    (pull (Subtype.val : OriginalPromise → Original) (ThreeByThreeLower.q 174))
    ⟨ThreeByThreeLower.q 174,rfl,rfl⟩
  have pf : Program k (Switched OriginalFree h) (fun a => a=f) := by
    apply decode pD
    rintro _ rfl
    exact hf
  have pp := programPull pf join (C := Switched Free (pull join h))
    (fun a ha => Aff.base _ (switched_pull join original_free_pull ha))
  apply switched_suffix_lower_four (affPull original_free_pull hh) pp
    (f := pull join f) ⟨f,rfl,rfl⟩
  intro x hx
  have hp : originalProduct 278 98304 (join x) = false := by
    rw [← promise_model]
    exact hx
  have he := congrFun ef (⟨join x,hp⟩ : OriginalPromise)
  change f (join x) = ThreeByThreeLower.q 174 (join x) at he
  exact he.trans (target_model x).symm

theorem three_gate_replacement_identity (a b c d : Bool) :
    xor (a && b) (c && d) =
      xor (c && xor a (b && d))
        (xor (xor b c && xor a (xor d (xor (b && d) true))) (xor b c)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

#print axioms suffix_lower_four
#print axioms optimal_five_suffix_no_feedback
#print axioms original_dependent_suffix_lower_four
#print axioms original_switched_suffix_lower_four
#print axioms three_gate_replacement_identity
end BeyondStrassen.FirstTargetFixedNonlinear
