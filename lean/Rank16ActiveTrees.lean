import Restriction

/- Exact decoder-preserving affine trees for two four-gate nonlinear cores.
The base family is arbitrary; in particular it may contain five padding
products. This file does not assert that every rank-16 prefix has either form. -/
namespace BeyondStrassen.Rank16ActiveTrees
open Restriction

structure Four (X : Type) where
  w : Signal X
  h : Signal X
  u : Signal X
  v : Signal X

def family {X : Type} (B : Family X) (z : Four X) : Family X :=
  addWire (addWire (addWire (addWire B z.w) z.h) z.u) z.v

def output {X : Type} (z : Four X) : Signal X := plus z.w (plus z.u z.v)

def core1 {X : Type} (a b c d e f : Signal X) : Four X :=
  let w := mul a b
  let h := mul c w
  ⟨w,h,mul d (plus e h),mul (plus (plus a c) d) (plus f h)⟩

def core2 {X : Type} (a b c d e f : Signal X) : Four X :=
  let w := mul a b
  let h := mul (plus a w) (plus c w)
  ⟨w,h,mul (plus d h) (plus e h),
    mul (plus f h) (plus (plus (plus (plus (plus (plus a b) c) d) e) f) h)⟩

def refs {X : Type} (B : Family X) (ps : List (Signal X)) : Family X :=
  fun f => B f ∨ f ∈ ps

private theorem old_pull {X Y : Type} {B : Family X} (i : Y → X)
    (ps : List (Signal Y)) {f : Signal X} (hf : Aff B f) :
    Aff (refs (image i B) ps) (pull i f) :=
  affPull (fun g hg => .base _ (Or.inl ⟨g,hg,rfl⟩)) hf

private theorem ref_mem {X : Type} {B : Family X} {ps : List (Signal X)}
    {f : Signal X} (hf : f ∈ ps) : Aff (refs B ps) f := .base _ (Or.inr hf)

private theorem aff_scale {X : Type} {B : Family X} {f : Signal X}
    (hf : Aff B f) (c : Bool) : Aff B (scale c f) := by
  cases c
  · exact .konst false
  · exact hf

private theorem decoder_pull {X Y : Type} {B : Family X} {C : Family Y}
    (z : Four X) (i : Y → X)
    (hB : ∀ f, B f → Aff C (pull i f))
    (hw : Aff C (pull i z.w)) (hh : Aff C (pull i z.h))
    (hu : Aff C (pull i z.u)) (hv : Aff C (pull i z.v))
    {g : Signal X} (hg : Aff (family B z) g) : Aff C (pull i g) := by
  apply affPull (B := family B z) (i := i) ?_ hg
  intro f hf
  rcases hf with (((hf | rfl) | rfl) | rfl) | rfl
  · exact hB f hf
  · exact hw
  · exact hh
  · exact hu
  · exact hv

-- These are actual unrestricted four-AND programs, not merely formal products.
theorem core1_program {X : Type} {B : Family X} (a b c d e f : Signal X)
    (ha : Aff B a) (hb : Aff B b) (hc : Aff B c) (hd : Aff B d)
    (he : Aff B e) (hf : Aff B f) : Program 4 B (family B (core1 a b c d e f)) := by
  apply Program.gate ha hb
  apply Program.gate (weaken hc) (.base _ (Or.inr rfl))
  apply Program.gate (weaken (weaken hd))
    (.add (weaken (weaken he)) (.base _ (Or.inr rfl)))
  apply Program.gate (.add (.add (weaken (weaken (weaken ha)))
    (weaken (weaken (weaken hc)))) (weaken (weaken (weaken hd))))
    (.add (weaken (weaken (weaken hf))) (weaken (.base _ (Or.inr rfl))))
  exact .done (fun g hg => .base g hg)

theorem core2_program {X : Type} {B : Family X} (a b c d e f : Signal X)
    (ha : Aff B a) (hb : Aff B b) (hc : Aff B c) (hd : Aff B d)
    (he : Aff B e) (hf : Aff B f) : Program 4 B (family B (core2 a b c d e f)) := by
  apply Program.gate ha hb
  apply Program.gate (.add (weaken ha) (.base _ (Or.inr rfl)))
    (.add (weaken hc) (.base _ (Or.inr rfl)))
  apply Program.gate (.add (weaken (weaken hd)) (.base _ (Or.inr rfl)))
    (.add (weaken (weaken he)) (.base _ (Or.inr rfl)))
  apply Program.gate
    (.add (weaken (weaken (weaken hf))) (weaken (.base _ (Or.inr rfl))))
    (.add (.add (.add (.add (.add (.add
      (weaken (weaken (weaken ha))) (weaken (weaken (weaken hb))))
      (weaken (weaken (weaken hc)))) (weaken (weaken (weaken hd))))
      (weaken (weaken (weaken he)))) (weaken (weaken (weaken hf))))
      (weaken (.base _ (Or.inr rfl))))
  exact .done (fun g hg => .base g hg)

private theorem c1_true (a b c d e f : Bool) (h : xor a c = true) :
    (c && (a && b)) = false ∧
    (d && xor e (c && (a && b))) = (d && e) ∧
    (xor (xor a c) d && xor f (c && (a && b))) = (xor (xor a c) d && f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp_all

private theorem c1_false (a b c d e f δ : Bool) (h : xor a c = false)
    (hd : d = δ) :
    (c && (a && b)) = (a && b) ∧
    (d && xor e (c && (a && b))) = (δ && xor e (a && b)) ∧
    (xor (xor a c) d && xor f (c && (a && b))) = (δ && xor f (a && b)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases δ <;> simp_all

private theorem c2_true (a b c d e f : Bool) (h : xor (xor a b) c = true) :
    let w := a && b
    let z := xor a w && xor c w
    z = false ∧
    (xor d z && xor e z) = (d && e) ∧
    (xor f z && xor (xor (xor (xor (xor (xor a b) c) d) e) f) z) =
      (f && xor (xor (xor (xor (xor a b) c) d) e) f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp_all

private theorem c2_false (a b c d e f κ : Bool) (h : xor (xor a b) c = false)
    (hk : xor (xor d e) true = κ) :
    let w := a && b
    let z := xor a w && xor c w
    z = xor a w ∧
    (xor d z && xor e z) = (κ && xor d (xor a w)) ∧
    (xor f z && xor (xor (xor (xor (xor (xor a b) c) d) e) f) z) =
      (κ && xor f (xor a w)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases κ <;> simp_all

-- First core: query a+c; its one branch needs three core references.
theorem core1_shallow_preserves_decoders {X Y : Type} {B : Family X}
    (a b c d e f : Signal X) (i : Y → X)
    (hcut : ∀ y, xor (a (i y)) (c (i y)) = true)
    {g : Signal X} (hg : Aff (family B (core1 a b c d e f)) g) :
    Aff (refs (image i B) [pull i (mul a b), pull i (mul d e),
      pull i (mul (plus (plus a c) d) f)]) (pull i g) := by
  apply decoder_pull (core1 a b c d e f) i
    (fun k hk => old_pull i _ (.base k hk)) ?_ ?_ ?_ ?_ hg
  · exact ref_mem (by simp [core1])
  · have eq : pull i (core1 a b c d e f).h = fun _ => false := by
      funext y
      exact (c1_true (a (i y)) (b (i y)) (c (i y)) (d (i y)) (e (i y)) (f (i y)) (hcut y)).1
    rw [eq]
    exact .konst false
  · have eq : pull i (core1 a b c d e f).u = pull i (mul d e) := by
      funext y
      exact (c1_true (a (i y)) (b (i y)) (c (i y)) (d (i y)) (e (i y)) (f (i y)) (hcut y)).2.1
    rw [eq]
    exact ref_mem (by simp)
  · have eq : pull i (core1 a b c d e f).v =
        pull i (mul (plus (plus a c) d) f) := by
      funext y
      exact (c1_true (a (i y)) (b (i y)) (c (i y)) (d (i y)) (e (i y)) (f (i y)) (hcut y)).2.2
    rw [eq]
    exact ref_mem (by simp)

-- On a+c=0, query d. Both children need only the reference ab.
theorem core1_deep_preserves_decoders {X Y : Type} {B : Family X}
    (a b c d e f : Signal X) (he : Aff B e) (hf : Aff B f)
    (i : Y → X) (δ : Bool)
    (hcut : ∀ y, xor (a (i y)) (c (i y)) = false)
    (hsecond : ∀ y, d (i y) = δ)
    {g : Signal X} (hg : Aff (family B (core1 a b c d e f)) g) :
    Aff (refs (image i B) [pull i (mul a b)]) (pull i g) := by
  have hw : Aff (refs (image i B) [pull i (mul a b)]) (pull i (mul a b)) :=
    ref_mem (by simp)
  apply decoder_pull (core1 a b c d e f) i
    (fun k hk => old_pull i _ (.base k hk)) hw ?_ ?_ ?_ hg
  · have eq : pull i (core1 a b c d e f).h = pull i (mul a b) := by
      funext y
      exact (c1_false (a (i y)) (b (i y)) (c (i y)) (d (i y)) (e (i y)) (f (i y)) δ (hcut y) (hsecond y)).1
    rw [eq]
    exact hw
  · have eq : pull i (core1 a b c d e f).u =
        scale δ (plus (pull i e) (pull i (mul a b))) := by
      funext y
      exact (c1_false (a (i y)) (b (i y)) (c (i y)) (d (i y)) (e (i y)) (f (i y)) δ (hcut y) (hsecond y)).2.1
    rw [eq]
    exact aff_scale (.add (old_pull i _ he) hw) δ
  · have eq : pull i (core1 a b c d e f).v =
        scale δ (plus (pull i f) (pull i (mul a b))) := by
      funext y
      exact (c1_false (a (i y)) (b (i y)) (c (i y)) (d (i y)) (e (i y)) (f (i y)) δ (hcut y) (hsecond y)).2.2
    rw [eq]
    exact aff_scale (.add (old_pull i _ hf) hw) δ

-- Second core: query a+b+c; its one branch uses three core references.
theorem core2_shallow_preserves_decoders {X Y : Type} {B : Family X}
    (a b c d e f : Signal X) (i : Y → X)
    (hcut : ∀ y, xor (xor (a (i y)) (b (i y))) (c (i y)) = true)
    {g : Signal X} (hg : Aff (family B (core2 a b c d e f)) g) :
    Aff (refs (image i B) [pull i (mul a b), pull i (mul d e),
      pull i (mul f (plus (plus (plus (plus (plus a b) c) d) e) f))])
      (pull i g) := by
  apply decoder_pull (core2 a b c d e f) i
    (fun k hk => old_pull i _ (.base k hk)) ?_ ?_ ?_ ?_ hg
  · exact ref_mem (by simp [core2])
  · have eq : pull i (core2 a b c d e f).h = fun _ => false := by
      funext y
      exact (c2_true (a (i y)) (b (i y)) (c (i y)) (d (i y)) (e (i y)) (f (i y)) (hcut y)).1
    rw [eq]
    exact .konst false
  · have eq : pull i (core2 a b c d e f).u = pull i (mul d e) := by
      funext y
      exact (c2_true (a (i y)) (b (i y)) (c (i y)) (d (i y)) (e (i y)) (f (i y)) (hcut y)).2.1
    rw [eq]
    exact ref_mem (by simp)
  · have eq : pull i (core2 a b c d e f).v =
        pull i (mul f (plus (plus (plus (plus (plus a b) c) d) e) f)) := by
      funext y
      exact (c2_true (a (i y)) (b (i y)) (c (i y)) (d (i y)) (e (i y)) (f (i y)) (hcut y)).2.2
    rw [eq]
    exact ref_mem (by simp)

-- On a+b+c=0, query d+e+1. Both children need only ab.
theorem core2_deep_preserves_decoders {X Y : Type} {B : Family X}
    (a b c d e f : Signal X) (ha : Aff B a) (hd : Aff B d) (hf : Aff B f)
    (i : Y → X) (κ : Bool)
    (hcut : ∀ y, xor (xor (a (i y)) (b (i y))) (c (i y)) = false)
    (hsecond : ∀ y, xor (xor (d (i y)) (e (i y))) true = κ)
    {g : Signal X} (hg : Aff (family B (core2 a b c d e f)) g) :
    Aff (refs (image i B) [pull i (mul a b)]) (pull i g) := by
  have hw : Aff (refs (image i B) [pull i (mul a b)]) (pull i (mul a b)) :=
    ref_mem (by simp)
  have hh := Aff.add (old_pull i [pull i (mul a b)] ha) hw
  apply decoder_pull (core2 a b c d e f) i
    (fun k hk => old_pull i _ (.base k hk)) hw ?_ ?_ ?_ hg
  · have eq : pull i (core2 a b c d e f).h =
        plus (pull i a) (pull i (mul a b)) := by
      funext y
      exact (c2_false (a (i y)) (b (i y)) (c (i y)) (d (i y)) (e (i y)) (f (i y)) κ (hcut y) (hsecond y)).1
    rw [eq]
    exact hh
  · have eq : pull i (core2 a b c d e f).u =
        scale κ (plus (pull i d) (plus (pull i a) (pull i (mul a b)))) := by
      funext y
      exact (c2_false (a (i y)) (b (i y)) (c (i y)) (d (i y)) (e (i y)) (f (i y)) κ (hcut y) (hsecond y)).2.1
    rw [eq]
    exact aff_scale (.add (old_pull i _ hd) hh) κ
  · have eq : pull i (core2 a b c d e f).v =
        scale κ (plus (pull i f) (plus (pull i a) (pull i (mul a b)))) := by
      funext y
      exact (c2_false (a (i y)) (b (i y)) (c (i y)) (d (i y)) (e (i y)) (f (i y)) κ (hcut y) (hsecond y)).2.2
    rw [eq]
    exact aff_scale (.add (old_pull i _ hf) hh) κ

theorem core1_output_identity {X : Type} (a b c d e f : Signal X) :
    output (core1 a b c d e f) =
      plus (mul a b) (plus (mul d e) (mul (plus (plus a c) d) f)) := by
  funext x
  simp only [output, core1, mul, plus]
  cases a x <;> cases b x <;> cases c x <;> cases d x <;>
    cases e x <;> cases f x <;> rfl

theorem core2_output_identity {X : Type} (a b c d e f : Signal X) :
    output (core2 a b c d e f) =
      plus (mul a b) (plus (mul d e)
        (mul f (plus (plus (plus (plus (plus a b) c) d) e) f))) := by
  funext x
  simp only [output, core2, mul, plus]
  cases a x <;> cases b x <;> cases c x <;> cases d x <;>
    cases e x <;> cases f x <;> rfl

-- The one-reference branches retain the full-sum completion, modulo only
-- an explicitly displayed affine term. This is stronger than span membership.
theorem core1_deep_output_identity {X Y : Type} (a b c d e f : Signal X)
    (i : Y → X) (δ : Bool)
    (hcut : ∀ y, xor (a (i y)) (c (i y)) = false)
    (hsecond : ∀ y, d (i y) = δ) :
    pull i (output (core1 a b c d e f)) =
      plus (pull i (mul a b)) (scale δ (plus (pull i e) (pull i f))) := by
  funext y
  have H := c1_false (a (i y)) (b (i y)) (c (i y)) (d (i y))
    (e (i y)) (f (i y)) δ (hcut y) (hsecond y)
  simp only [pull, output, core1, mul, plus, scale]
  rw [H.2.1, H.2.2]
  cases δ <;> cases a (i y) <;> cases b (i y) <;>
    cases e (i y) <;> cases f (i y) <;> rfl

theorem core2_deep_output_identity {X Y : Type} (a b c d e f : Signal X)
    (i : Y → X) (κ : Bool)
    (hcut : ∀ y, xor (xor (a (i y)) (b (i y))) (c (i y)) = false)
    (hsecond : ∀ y, xor (xor (d (i y)) (e (i y))) true = κ) :
    pull i (output (core2 a b c d e f)) =
      plus (pull i (mul a b)) (scale κ (plus (pull i d) (pull i f))) := by
  funext y
  have H := c2_false (a (i y)) (b (i y)) (c (i y)) (d (i y))
    (e (i y)) (f (i y)) κ (hcut y) (hsecond y)
  simp only [pull, output, core2, mul, plus, scale]
  rw [H.2.1, H.2.2]
  cases κ <;> cases a (i y) <;> cases b (i y) <;>
    cases d (i y) <;> cases f (i y) <;> rfl

#print axioms core1_program
#print axioms core2_program
#print axioms core1_shallow_preserves_decoders
#print axioms core1_deep_preserves_decoders
#print axioms core2_shallow_preserves_decoders
#print axioms core2_deep_preserves_decoders
#print axioms core1_output_identity
#print axioms core2_output_identity
#print axioms core1_deep_output_identity
#print axioms core2_deep_output_identity
end BeyondStrassen.Rank16ActiveTrees
