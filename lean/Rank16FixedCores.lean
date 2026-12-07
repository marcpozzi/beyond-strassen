import Rank16NestedOracle
import Rank16ActiveTrees
import BooleanPolynomialNormalize
namespace BeyondStrassen.Rank16FixedCores
open Restriction FirstTargetDependentExtras Rank16NestedOracle Rank16ActiveTrees
open CompatibleFixedPrefixBridge BooleanPolynomialNormalize
theorem core1_family {X : Type} {B : Family X} (a b c d e f : Signal X)
    (hw : Aff B (mul a b)) (hu : Aff B (mul d e))
    (hv : Aff B (mul (plus (plus a c) d) f))
    (hd : Aff B d) (hk : Aff B (plus (plus a c) d)) :
    ∀ g, family B (core1 a b c d e f) g → Switched B (mul c (mul a b)) g := by
  intro g hg
  rcases hg with (((hg | rfl) | rfl) | rfl) | rfl
  · refine ⟨g,fun _ => false,.base _ hg,.konst false,?_⟩
    funext x; simp [plus,mul]
  · refine ⟨mul a b,fun _ => false,hw,.konst false,?_⟩
    funext x; simp [core1,plus,mul]
  · refine ⟨fun _ => false,fun _ => true,.konst false,.konst true,?_⟩
    funext x; simp [core1,plus,mul]
  · refine ⟨mul d e,d,hu,hd,?_⟩
    funext x; simp only [core1,plus,mul]
    cases a x <;> cases b x <;> cases c x <;> cases d x <;> cases e x <;> cases f x <;> rfl
  · refine ⟨mul (plus (plus a c) d) f,plus (plus a c) d,hv,hk,?_⟩
    funext x; simp only [core1,plus,mul]
    cases a x <;> cases b x <;> cases c x <;> cases d x <;> cases e x <;> cases f x <;> rfl
theorem core2_family {X : Type} {B : Family X} (a b c d e f : Signal X)
    (hd : Aff B d) (he : Aff B e) (hf : Aff B f)
    (ht : Aff B (plus (plus (plus (plus (plus a b) c) d) e) f))
    (hw : Aff B (mul a b)) (hu : Aff B (mul d e))
    (hv : Aff B (mul f (plus (plus (plus (plus (plus a b) c) d) e) f))) :
    ∀ g, family B (core2 a b c d e f) g →
      Switched B (mul c (plus a (mul a b))) g := by
  intro g hg
  rcases hg with (((hg | rfl) | rfl) | rfl) | rfl
  · refine ⟨g,fun _ => false,.base _ hg,.konst false,?_⟩
    funext x; simp [plus,mul]
  · refine ⟨mul a b,fun _ => false,hw,.konst false,?_⟩
    funext x; simp [core2,plus,mul]
  · refine ⟨fun _ => false,fun _ => true,.konst false,.konst true,?_⟩
    funext x; simp only [core2,plus,mul]
    cases a x <;> cases b x <;> cases c x <;> cases d x <;> cases e x <;> cases f x <;> rfl
  · refine ⟨mul d e,plus (plus d e) (fun _ => true),hu,.add (.add hd he) (.konst true),?_⟩
    funext x; simp only [core2,plus,mul]
    cases a x <;> cases b x <;> cases c x <;> cases d x <;> cases e x <;> cases f x <;> rfl
  · refine ⟨mul f (plus (plus (plus (plus (plus a b) c) d) e) f),
      plus (plus f (plus (plus (plus (plus (plus a b) c) d) e) f)) (fun _ => true),
      hv,.add (.add hf ht) (.konst true),?_⟩
    funext x; simp only [core2,plus,mul]
    cases a x <;> cases b x <;> cases c x <;> cases d x <;> cases e x <;> cases f x <;> rfl


/- The two active cores instantiated in the actual eight-product prefix.
All eight old quadratic products are allowed as extra free information in
this exclusion, so it applies in particular to the four core wires plus
five unchanged padding products. -/
def a : Signal Original := ThreeByThreeLower.linear 16
def b : Signal Original := ThreeByThreeLower.linear 16384
def d : Signal Original := ThreeByThreeLower.linear 32
def e : Signal Original := ThreeByThreeLower.linear 143360
def k : Signal Original := ThreeByThreeLower.linear 64
def t : Signal Original := ThreeByThreeLower.linear 512
def c1 : Signal Original := plus (plus a d) k
def c2 : Signal Original := plus (plus (plus (plus (plus a b) d) e) k) t
def fixedCore1 : Four Original := core1 a b c1 d e t
def fixedCore2 : Four Original := core2 a b c2 d e k

private theorem linear_free (m : Original) :
    Aff OriginalFree (ThreeByThreeLower.linear m) :=
  affPull (i := id) (fun f hf => .base f (Or.inl hf))
    (ThreeByThreeLower.aff_linear m)
private theorem aw : Aff OriginalFree (mul a b) := by
  apply Aff.base
  right
  refine ⟨2,?_⟩
  funext x
  simp [a,b,originalOracle,originalProduct]
private theorem du : Aff OriginalFree (mul d e) := by
  apply Aff.base
  right
  refine ⟨4,?_⟩
  funext x
  simp [d,e,originalOracle,originalProduct]
private theorem kt : Aff OriginalFree (mul k t) := by
  apply Aff.base
  right
  refine ⟨8,?_⟩
  funext x
  simp [k,t,originalOracle,originalProduct]
private theorem c1k : plus (plus a c1) d = k := by
  funext x
  simp only [c1,plus]
  bool_polynomial
private theorem c2t : plus (plus (plus (plus (plus a b) c2) d) e) k = t := by
  funext x
  simp only [c2,plus]
  bool_polynomial

theorem fixedCore1_output : output fixedCore1 =
    plus (mul a b) (plus (mul d e) (mul k t)) := by
  unfold fixedCore1
  rw [core1_output_identity,c1k]

theorem fixedCore2_output : output fixedCore2 =
    plus (mul a b) (plus (mul d e) (mul k t)) := by
  unfold fixedCore2
  rw [core2_output_identity,c2t]

theorem fixedCore1_with_padding :
    plus (output fixedCore1) (originalOracle 496) = originalOracle 510 := by
  rw [fixedCore1_output]
  funext x
  simp [originalOracle,originalProduct,a,b,d,e,k,t,plus,mul]

theorem fixedCore2_with_padding :
    plus (output fixedCore2) (originalOracle 496) = originalOracle 510 := by
  rw [fixedCore2_output,← fixedCore1_output]
  exact fixedCore1_with_padding
private theorem c1free : Aff OriginalFree c1 :=
  .add (.add (linear_free 16) (linear_free 32)) (linear_free 64)
private theorem c2free : Aff OriginalFree c2 :=
  .add (.add (.add (.add (.add (linear_free 16) (linear_free 16384))
    (linear_free 32)) (linear_free 143360)) (linear_free 64)) (linear_free 512)

theorem fixedCore1_contained :
    ∀ f, family OriginalFree fixedCore1 f →
      Switched OriginalFree (mul c1 (mul a b)) f := by
  apply core1_family a b c1 d e t aw du
  · rw [c1k]; exact kt
  · exact linear_free 32
  · rw [c1k]; exact linear_free 64

theorem fixedCore2_contained :
    ∀ f, family OriginalFree fixedCore2 f →
      Switched OriginalFree (mul c2 (plus a (mul a b))) f := by
  apply core2_family a b c2 d e k (linear_free 32) (linear_free 143360)
    (linear_free 64)
  · rw [c2t]; exact linear_free 512
  · exact aw
  · exact du
  · rw [c2t]; exact kt

private theorem transfer {B C T : Family OriginalPromise} {n : Nat}
    (prog : Program n B T) (h : ∀ f, B f → Aff C f) : Program n C T := by
  have pp := programPull prog id h
  apply decode pp
  intro f hf
  exact .base f ⟨f,hf,rfl⟩

/-- The actual cubic active core, with all five padding products retained,
cannot be followed by a three-gate unrestricted q174 suffix. -/
theorem original_core1_suffix_lower_four {n : Nat}
    (prog : Program n
      (image (Subtype.val : OriginalPromise → Original)
        (family OriginalFree fixedCore1))
      (image (Subtype.val : OriginalPromise → Original)
        (fun f => f = ThreeByThreeLower.q 174))) : 4 ≤ n := by
  apply original_nested_suffix_lower_four c1free aw
  apply transfer prog
  rintro _ ⟨f,hf,rfl⟩
  exact .base _ ⟨f,fixedCore1_contained f hf,rfl⟩

/-- The actual quartic active core also requires four additional gates.
There is no unproved correlation or rank hypothesis in this endpoint. -/
theorem original_core2_suffix_lower_four {n : Nat}
    (prog : Program n
      (image (Subtype.val : OriginalPromise → Original)
        (family OriginalFree fixedCore2))
      (image (Subtype.val : OriginalPromise → Original)
        (fun f => f = ThreeByThreeLower.q 174))) : 4 ≤ n := by
  apply original_nested_suffix_lower_four c2free (.add (linear_free 16) aw)
  apply transfer prog
  rintro _ ⟨f,hf,rfl⟩
  exact .base _ ⟨f,fixedCore2_contained f hf,rfl⟩

#print axioms core1_family
#print axioms core2_family
#print axioms fixedCore1_with_padding
#print axioms fixedCore2_with_padding
#print axioms original_core1_suffix_lower_four
#print axioms original_core2_suffix_lower_four
end BeyondStrassen.Rank16FixedCores
