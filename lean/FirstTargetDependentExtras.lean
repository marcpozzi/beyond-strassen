import FirstTargetReverseSemantics

/-! Two extra dependent products increase every affine-decoder correlation
by at most three, rather than the generic four. The base family may already
contain arbitrary nonlinear functions. This preserves the whole signal
family and can therefore be followed by an unrestricted suffix. -/
namespace BeyondStrassen.FirstTargetDependentExtras
open Restriction CompatibleGlobalDualNorm FirstTargetGlobalReverseMass
open FirstTargetReverseSemantics

def Extra {X : Type} (B : Family X) (u v a b : Signal X) : Family X :=
  addWire (addWire B (mul u v)) (mul a (plus b (mul u v)))

private def shape : Shape 2 :=
  .snoc (.snoc .nil () ()) (false, ()) (true, ())

private def realization {X : Type} {B : Family X} {u v a b : Signal X}
    (hu : Aff B u) (hv : Aff B v) (ha : Aff B a) (hb : Aff B b) :
    Realization B shape :=
  Realization.snoc (n := 1) (false, ()) (true, ())
    (Realization.snoc (n := 0) () () .nil u v hu hv) a b ha hb

private theorem realization_represents {X : Type} {B : Family X}
    {u v a b : Signal X}
    (hu : Aff B u) (hv : Aff B v) (ha : Aff B a) (hb : Aff B b) :
    Represents (realization hu hv ha hb) (Extra B u v a b) := by
  intro f hf
  rcases hf with (hf | rfl) | rfl
  · refine ⟨f,(false,false,()),.base _ hf,?_⟩
    funext x
    simp [realization,eval,plus,scale,mul]
  · refine ⟨fun _ => false,(false,true,()),.konst false,?_⟩
    funext x
    simp [realization,eval,plus,scale,mul]
  · refine ⟨fun _ => false,(true,false,()),.konst false,?_⟩
    funext x
    simp [realization,eval,plus,scale,mul]

private theorem shape_mass (m : Mask 2) : mass shape m ≤ 12 := by
  rcases m with ⟨c,d,e⟩
  cases e
  cases c <;> cases d <;> decide

/-- The coefficient three applies to every decoder, with its original
nonlinear intermediate values retained. -/
theorem dependent_extra_bound {X : Type} {B : Family X}
    {u v a b : Signal X}
    (hu : Aff B u) (hv : Aff B v) (ha : Aff B a) (hb : Aff B b)
    {phi : Signal X → Int} (hphi : GateFunctional phi)
    (M : Int) (hM : 0 ≤ M)
    (hbound : ∀ f, Aff B f → -M ≤ phi f ∧ phi f ≤ M)
    (f : Signal X) (hf : Aff (Extra B u v a b) f) :
    -(3*M) ≤ phi f ∧ phi f ≤ 3*M := by
  obtain ⟨base,m,hbase,he⟩ := represents_aff (realization hu hv ha hb)
    (realization_represents hu hv ha hb) hf
  have hr := realization_bound (realization hu hv ha hb) hphi M hbound base hbase m
  have hm : (mass shape m : Int) ≤ 12 := by exact_mod_cast shape_mass m
  have hp := Int.mul_le_mul_of_nonneg_right hm hM
  rw [← he] at hr
  change -(↑(mass shape m) * M) ≤ 4 * phi f ∧
    4 * phi f ≤ ↑(mass shape m) * M at hr
  omega

theorem dependent_extra_suffix_bound {X : Type} {B T : Family X}
    {u v a b : Signal X} {k : Nat}
    (hu : Aff B u) (hv : Aff B v) (ha : Aff B a) (hb : Aff B b)
    {phi : Signal X → Int} (hphi : GateFunctional phi)
    (M : Nat)
    (hbound : ∀ f, Aff B f → -(M : Int) ≤ phi f ∧ phi f ≤ M)
    (prog : Program k (Extra B u v a b) T) (f : Signal X) (hf : T f) :
    -((2^k*(3*M) : Nat) : Int) ≤ phi f ∧ phi f ≤ (2^k*(3*M) : Nat) := by
  exact program_bound hphi prog (3*M)
    (by simpa using
      dependent_extra_bound hu hv ha hb hphi (M : Int) (by omega) hbound) f hf

/-- Arbitrarily many products of one supplied signal with free affine
decoders. The switching decoder may differ for every member of the family. -/
def Switched {X : Type} (B : Family X) (h : Signal X) : Family X :=
  fun f => ∃ a l, Aff B a ∧ Aff B l ∧ f = plus a (mul h l)

theorem switched_aff_closed {X : Type} {B : Family X} {h f : Signal X}
    (hf : Aff (Switched B h) f) : Switched B h f := by
  induction hf with
  | base _ hf => exact hf
  | konst c =>
    refine ⟨fun _ => c,fun _ => false,.konst c,.konst false,?_⟩
    funext x
    simp [plus,mul]
  | @add u v _ _ ih jh =>
    obtain ⟨a,l,ha,hl,rfl⟩ := ih
    obtain ⟨b,m,hb,hm,rfl⟩ := jh
    refine ⟨plus a b,plus l m,.add ha hb,.add hl hm,?_⟩
    funext x
    simp only [plus,mul]
    cases a x <;> cases b x <;> cases h x <;> cases l x <;> cases m x <;> rfl

/-- One common bound controls the entire switched family, even though
jointly producing its many members could take many AND gates. -/
theorem switched_decoder_bound {X : Type} {B : Family X} {h : Signal X}
    (hh : Aff B h) {phi : Signal X → Int} (hphi : GateFunctional phi)
    (M : Nat)
    (hbound : ∀ f, Aff B f → -(M : Int) ≤ phi f ∧ phi f ≤ M)
    (f : Signal X) (hf : Aff (Switched B h) f) :
    -((2*M : Nat) : Int) ≤ phi f ∧ phi f ≤ (2*M : Nat) := by
  obtain ⟨a,l,ha,hl,rfl⟩ := switched_aff_closed hf
  exact add_wire_bound hphi hh hl M hbound _
    (.add (weaken ha) (.base _ (Or.inr rfl)))

theorem switched_pull {X Y : Type} {B : Family X} {C : Family Y}
    (i : Y → X) (hi : ∀ f, B f → Aff C (pull i f))
    {h f : Signal X} (hf : Switched B h f) :
    Switched C (pull i h) (pull i f) := by
  obtain ⟨a,l,ha,hl,rfl⟩ := hf
  exact ⟨pull i a,pull i l,affPull hi ha,affPull hi hl,rfl⟩

#print axioms dependent_extra_bound
#print axioms dependent_extra_suffix_bound
#print axioms switched_decoder_bound
end BeyondStrassen.FirstTargetDependentExtras
