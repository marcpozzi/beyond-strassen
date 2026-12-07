import FirstTargetQuotient

/-! A common private product costs one unrestricted AND gate. Public inputs
may be arbitrary functions. Both the public domain and the target family
are explicitly nonempty. Every target is preserved simultaneously. -/
namespace BeyondStrassen.CommonPrivateProduct
open Restriction FirstTargetQuotient

def shared {Z : Type} (f : Signal Z) : Signal (FiberSpace Z) :=
  plus (zLift f) (mul sCoord tCoord)

def sharedTargets {Z : Type} (T : Family Z) : Family (FiberSpace Z) :=
  fun f => ∃ g, T g ∧ f = shared g

/-- Set one private input to an old free function and the other to zero. -/
def zeroGraph {Z : Type} (a : Signal Z) (first : Bool) : Z → FiberSpace Z :=
  fun z => if first then (z,a z,false) else (z,false,a z)

private theorem graph_base {Z : Type} {B : Family Z} {a : Signal Z}
    (ha : Aff B a) (first : Bool) :
    ∀ f, fiberInputs B f → Aff B (pull (zeroGraph a first) f) := by
  intro f hf
  rcases hf with ⟨g,hg,rfl⟩ | rfl | rfl
  · cases first <;> exact .base _ hg
  · cases first
    · exact .konst false
    · exact ha
  · cases first
    · exact ha
    · exact .konst false

private theorem graph_kills {Z : Type} (a : Signal Z) (s t : Bool)
    (h : s = true ∨ t = true) :
    pull (zeroGraph a s) (affineFiber a s t) = fun _ => false := by
  funext z
  cases s <;> cases t <;> simp_all [pull,zeroGraph,affineFiber]

private theorem graph_target {Z : Type} (a f : Signal Z) (first : Bool) :
    pull (zeroGraph a first) (shared f) = f := by
  funext z
  cases first <;> simp [pull,zeroGraph,shared,plus,mul,zLift,sCoord,tCoord]

private theorem left_private {Z : Type} {B T : Family Z} {k : Nat}
    (a : Signal Z) (s t : Bool) (v : Signal (FiberSpace Z))
    (ha : Aff B a) (h : s = true ∨ t = true)
    (tail : Program k
      (addWire (fiberInputs B) (mul (affineFiber a s t) v)) (sharedTargets T)) :
    Program k B T := by
  have reduced : Program k B (image (zeroGraph a s) (sharedTargets T)) := by
    apply discard tail (zeroGraph a s) (graph_base ha s)
    have he : pull (zeroGraph a s) (mul (affineFiber a s t) v) =
        fun _ => false := by
      funext z
      have hz := congrFun (graph_kills a s t h) z
      change affineFiber a s t (zeroGraph a s z) = false at hz
      change (affineFiber a s t (zeroGraph a s z) && v (zeroGraph a s z)) = false
      rw [hz]
      rfl
    rw [he]
    exact .konst false
  apply decode reduced
  intro f hf
  exact .base _ ⟨shared f,⟨f,hf,rfl⟩,(graph_target a f s).symm⟩

private theorem right_private {Z : Type} {B T : Family Z} {k : Nat}
    (a : Signal Z) (s t : Bool) (u : Signal (FiberSpace Z))
    (ha : Aff B a) (h : s = true ∨ t = true)
    (tail : Program k
      (addWire (fiberInputs B) (mul u (affineFiber a s t))) (sharedTargets T)) :
    Program k B T := by
  have he : mul u (affineFiber a s t) = mul (affineFiber a s t) u := by
    funext x
    exact Bool.and_comm _ _
  rw [he] at tail
  exact left_private a s t u ha h tail

private theorem rebase {X : Type} {k : Nat} {B C T : Family X}
    (p : Program k B T) (mapB : ∀ f, B f → Aff C f) : Program k C T :=
  decode (programPull p id mapB) (fun f hf => .base _ ⟨f,hf,rfl⟩)

private theorem public_tail {Z : Type} {B T : Family Z} {k : Nat}
    (a b : Signal Z)
    (tail : Program k
      (addWire (fiberInputs B)
        (mul (affineFiber a false false) (affineFiber b false false)))
      (sharedTargets T)) :
    Program k (fiberInputs (addWire B (mul a b))) (sharedTargets T) := by
  apply rebase tail
  intro f hf
  rcases hf with hf | rfl
  · rcases hf with ⟨g,hg,rfl⟩ | rfl | rfl
    · exact .base _ (Or.inl ⟨g,Or.inl hg,rfl⟩)
    · exact .base _ (Or.inr (Or.inl rfl))
    · exact .base _ (Or.inr (Or.inr rfl))
  · apply Aff.base
    apply Or.inl
    refine ⟨mul a b,Or.inr rfl,?_⟩
    funext x
    simp [mul,affineFiber,zLift]

/-- The mixed second difference in the two private inputs is one. -/
theorem shared_not_affine {Z : Type} [Nonempty Z] {B : Family Z}
    (f : Signal Z) : ¬ Aff (fiberInputs B) (shared f) := by
  intro hf
  obtain ⟨a,s,t,_,he⟩ := affine_fiber_form hf
  obtain ⟨z⟩ := ‹Nonempty Z›
  have h00 := congrFun he (z,false,false)
  have h10 := congrFun he (z,true,false)
  have h01 := congrFun he (z,false,true)
  have h11 := congrFun he (z,true,true)
  simp only [shared,plus,mul,zLift,sCoord,tCoord,affineFiber] at h00 h10 h01 h11
  cases hfz : f z <;> cases haz : a z <;> cases s <;> cases t <;> simp_all

/-- Remove one paid gate from an arbitrary program computing a nonempty
family with the same private product added to every output. -/
theorem remove_common_private_product {Z : Type} [Nonempty Z]
    {k : Nat} {B T : Family Z} (hT : ∃ f, T f)
    (p : Program k (fiberInputs B) (sharedTargets T)) :
    ∃ r, k = r+1 ∧ Program r B T := by
  induction k generalizing B with
  | zero =>
    cases p with
    | done dec =>
      obtain ⟨f,hf⟩ := hT
      exact False.elim (shared_not_affine f (dec (shared f) ⟨f,hf,rfl⟩))
  | succ k ih =>
    cases p with
    | @gate _ _ _ u v hu hv tail =>
      obtain ⟨a,s,t,ha,rfl⟩ := affine_fiber_form hu
      by_cases hp : s = true ∨ t = true
      · exact ⟨k,rfl,left_private a s t v ha hp tail⟩
      · have hs : s = false := by cases s <;> simp_all
        have ht : t = false := by cases t <;> simp_all
        subst s
        subst t
        obtain ⟨b,s,t,hb,rfl⟩ := affine_fiber_form hv
        by_cases hp : s = true ∨ t = true
        · exact ⟨k,rfl,right_private b s t (affineFiber a false false) hb hp tail⟩
        · have hs : s = false := by cases s <;> simp_all
          have ht : t = false := by cases t <;> simp_all
          subst s
          subst t
          obtain ⟨r,hr,pr⟩ := ih (public_tail a b tail)
          refine ⟨r+1,?_,Program.gate ha hb pr⟩
          omega

theorem common_private_product_positive {Z : Type} [Nonempty Z]
    {k : Nat} {B T : Family Z} (hT : ∃ f, T f)
    (p : Program k (fiberInputs B) (sharedTargets T)) : 1 ≤ k := by
  obtain ⟨r,hr,_⟩ := remove_common_private_product hT p
  omega

/-- Any public-family lower bound increases by one after adding the same
private product to every target. -/
theorem common_private_product_lower_bound {Z : Type} [Nonempty Z]
    {k lower : Nat} {B T : Family Z} (hT : ∃ f, T f)
    (bound : ∀ r, Program r B T → lower ≤ r)
    (p : Program k (fiberInputs B) (sharedTargets T)) : lower+1 ≤ k := by
  obtain ⟨r,hr,pr⟩ := remove_common_private_product hT p
  have hb := bound r pr
  omega

#print axioms shared_not_affine
#print axioms remove_common_private_product
#print axioms common_private_product_positive
#print axioms common_private_product_lower_bound
end BeyondStrassen.CommonPrivateProduct
