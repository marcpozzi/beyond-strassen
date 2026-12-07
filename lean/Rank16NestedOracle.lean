import FirstTargetFixedNonlinear

/-! A shared nonlinear center need not itself be free. It may be the product
of two free decoders, and arbitrarily many multiples of that center may be
supplied together. Their common affine-decoder bound is three times the
initial bound. This applies to cubic and quartic active scalar prefixes.
The final theorem is on the actual q174 zero-product promise, for the
specified eight-product oracle. It is not a universal gate-nine theorem. -/
namespace BeyondStrassen.Rank16NestedOracle
open Restriction CompatibleGlobalDualNorm FirstTargetDependentExtras
open CompatibleFixedPrefixLower CompatibleFixedPrefixBridge
open FirstTargetFixedPrefixSharp

theorem nested_decoder_bound {Y : Type} {B : Family Y} {u v : Signal Y}
    (hu : Aff B u) (hv : Aff B v)
    {phi : Signal Y → Int} (hphi : GateFunctional phi) (M : Nat)
    (hbound : ∀ f, Aff B f → -(M : Int) ≤ phi f ∧ phi f ≤ M)
    (f : Signal Y) (hf : Aff (Switched B (mul u v)) f) :
    -((3*M : Nat) : Int) ≤ phi f ∧ phi f ≤ (3*M : Nat) := by
  obtain ⟨a,l,ha,hl,rfl⟩ := switched_aff_closed hf
  have hh : Aff (Extra B u v l (fun _ => false))
      (plus a (mul (mul u v) l)) := by
    have he : mul (mul u v) l = mul l (plus (fun _ => false) (mul u v)) := by
      funext x
      simp [mul,plus,Bool.and_comm]
    rw [he]
    exact .add (weaken (weaken ha)) (.base _ (Or.inr rfl))
  simpa using dependent_extra_bound hu hv hl (.konst false)
    hphi (M : Int) (by omega) hbound _ hh

theorem nested_suffix_lower_four {u v : Signal X}
    (hu : Aff Free u) (hv : Aff Free v)
    {k : Nat} {T : Family X} (prog : Program k (Switched Free (mul u v)) T)
    {f : Signal X} (hf : T f)
    (hagrees : ∀ x, promise x = false → f x = target x) : 4 ≤ k := by
  by_cases hk : 4 ≤ k
  · exact hk
  · have h := program_bound weighted_gate prog (3*12288)
      (nested_decoder_bound hu hv weighted_gate 12288 free_weighted_bound_sharp) f hf
    have he := weighted_agreement f hagrees
    have hp : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    have hbnd : (2^k*(3*12288) : Nat) ≤ 294912 := by
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    have hbnd' : ((2^k*(3*12288) : Nat) : Int) ≤ 294912 := by omega
    omega

/-- Every arbitrary suffix still needs four gates even when all free-affine
multiples of one additional nonlinear product are supplied at once. -/
theorem original_nested_suffix_lower_four {u v : Signal Original}
    (hu : Aff OriginalFree u) (hv : Aff OriginalFree v) {k : Nat}
    (prog : Program k
      (image (Subtype.val : OriginalPromise → Original)
        (Switched OriginalFree (mul u v)))
      (image (Subtype.val : OriginalPromise → Original)
        (fun f => f = ThreeByThreeLower.q 174))) : 4 ≤ k := by
  obtain ⟨D,pD,dec⟩ := programLift prog (B := Switched OriginalFree (mul u v))
    (i := (Subtype.val : OriginalPromise → Original)) (by
      rintro _ ⟨f,hf,rfl⟩
      exact ⟨f,.base _ hf,rfl⟩)
  obtain ⟨f,hf,ef⟩ := dec
    (pull (Subtype.val : OriginalPromise → Original) (ThreeByThreeLower.q 174))
    ⟨ThreeByThreeLower.q 174,rfl,rfl⟩
  have pf : Program k (Switched OriginalFree (mul u v)) (fun a => a=f) := by
    apply decode pD
    rintro _ rfl
    exact hf
  have pp := programPull pf join
    (C := Switched Free (mul (pull join u) (pull join v)))
    (fun a ha => Aff.base _ (switched_pull join original_free_pull ha))
  apply nested_suffix_lower_four (affPull original_free_pull hu)
    (affPull original_free_pull hv) pp (f := pull join f) ⟨f,rfl,rfl⟩
  intro x hx
  have hp : originalProduct 278 98304 (join x) = false := by
    rw [← promise_model]
    exact hx
  have he := congrFun ef (⟨join x,hp⟩ : OriginalPromise)
  change f (join x) = ThreeByThreeLower.q 174 (join x) at he
  exact he.trans (target_model x).symm

#print axioms nested_decoder_bound
#print axioms original_nested_suffix_lower_four
end BeyondStrassen.Rank16NestedOracle
