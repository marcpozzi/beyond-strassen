import Restriction
import Strassen
import HardPair

namespace BeyondStrassen.MatrixLower
open Restriction Matrix
abbrev Domain := M × M
abbrev X := HardPair.X

def ports {D : Type} (s : D → M) (f : Signal D) :=
  f = (fun x => (s x).a) ∨ f = (fun x => (s x).b) ∨
  f = (fun x => (s x).c) ∨ f = (fun x => (s x).d)

def inputs (f : Signal Domain) := ports Prod.fst f ∨ ports Prod.snd f
def product (x : Domain) := multiply x.1 x.2
def outputs := ports product

abbrev raw := HardPair.raw

structure Ready {D : Type} (B : Family D) (s : D → M) : Prop where
  a : Aff B (fun x => (s x).a)
  b : Aff B (fun x => (s x).b)
  c : Aff B (fun x => (s x).c)
  d : Aff B (fun x => (s x).d)

theorem scL {D : Type} {B : Family D} (c : Bool) {s : Signal D} (h : Aff B s) :
    Aff B (fun z => c && s z) := by
  cases c <;> simp
  · exact .konst false
  · exact h

theorem scR {D : Type} {B : Family D} (c : Bool) {s : Signal D} (h : Aff B s) :
    Aff B (fun z => s z && c) := by
  simpa only [Bool.and_comm] using scL c h

theorem Ready.left {D : Type} {B : Family D} (p : M) {s : D → M} (h : Ready B s) :
    Ready B (fun z => multiply p (s z)) :=
  ⟨.add (scL _ h.a) (scL _ h.c), .add (scL _ h.b) (scL _ h.d),
   .add (scL _ h.a) (scL _ h.c), .add (scL _ h.b) (scL _ h.d)⟩

theorem Ready.right {D : Type} {B : Family D} (q : M) {s : D → M} (h : Ready B s) :
    Ready B (fun z => multiply (s z) q) :=
  ⟨.add (scR _ h.a) (scR _ h.b), .add (scR _ h.a) (scR _ h.b),
   .add (scR _ h.c) (scR _ h.d), .add (scR _ h.c) (scR _ h.d)⟩

theorem Ready.get {D : Type} {B : Family D} {s : D → M} (h : Ready B s)
    (f : Signal D) (hf : ports s f) : Aff B f := by
  rcases hf with rfl|rfl|rfl|rfl
  · exact h.a
  · exact h.b
  · exact h.c
  · exact h.d

def linearSum (x y : M) : M := ⟨xor x.a y.a,xor x.b y.b,xor x.c y.c,xor x.d y.d⟩
def rotate (p q x : M) := multiply p (multiply x q)

private theorem dot_left (a b c d e f : Bool) :
    dot (xor a b) (xor c d) e f = xor (dot a c e f) (dot b d e f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
private theorem dot_right (a b c d e f : Bool) :
    dot a b (xor c d) (xor e f) = xor (dot a b c e) (dot a b d f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem rotate_add (p q a b : M) :
    rotate p q (linearSum a b) = linearSum (rotate p q a) (rotate p q b) := by
  simp only [rotate, multiply, linearSum, dot_left, dot_right]

theorem trace_add (a b : M) : trace (linearSum a b) = xor (trace a) (trace b) := by
  simp only [trace,linearSum]
  cases a.a <;> cases a.d <;> cases b.a <;> cases b.d <;> rfl

def Aof (z : X) : M := ⟨z.1.1,z.1.2.2.1,z.2.2.1,z.2.2.2.2.1⟩
def Bof (z : X) : M := ⟨z.2.1,z.1.2.1,z.2.2.2.1,z.1.2.2.2.1⟩
def chart (p q : M) (z : X) : Domain := (multiply (adj p) (Aof z),multiply (Bof z) (adj q))

private def mask1 : HardPair.Four := (true,false,false,false,())
private def mask2 : HardPair.Four := (false,true,false,false,())
private def mask3 : HardPair.Four := (false,false,true,false,())
private def mask4 : HardPair.Four := (false,false,false,true,())

theorem raw_coords : Ready raw Aof ∧ Ready raw Bof := by
  constructor
  · constructor
    · exact .base _ (Or.inl ⟨mask1,by funext z; simp [Aof,mask1,PrivateVariables.dot]⟩)
    · exact .base _ (Or.inl ⟨mask3,by funext z; simp [Aof,mask3,PrivateVariables.dot]⟩)
    · exact .base _ (Or.inr ⟨mask2,by funext z; simp [Aof,mask2,PrivateVariables.dot]⟩)
    · exact .base _ (Or.inr ⟨mask4,by funext z; simp [Aof,mask4,PrivateVariables.dot]⟩)
  · constructor
    · exact .base _ (Or.inr ⟨mask1,by funext z; simp [Bof,mask1,PrivateVariables.dot]⟩)
    · exact .base _ (Or.inl ⟨mask2,by funext z; simp [Bof,mask2,PrivateVariables.dot]⟩)
    · exact .base _ (Or.inr ⟨mask3,by funext z; simp [Bof,mask3,PrivateVariables.dot]⟩)
    · exact .base _ (Or.inl ⟨mask4,by funext z; simp [Bof,mask4,PrivateVariables.dot]⟩)

theorem chart_inputs (p q : M) (f) (hf : inputs f) : Aff raw (pull (chart p q) f) := by
  rcases hf with hf|hf
  · rcases hf with rfl|rfl|rfl|rfl
    · exact (raw_coords.1.left (adj p)).a
    · exact (raw_coords.1.left (adj p)).b
    · exact (raw_coords.1.left (adj p)).c
    · exact (raw_coords.1.left (adj p)).d
  · rcases hf with rfl|rfl|rfl|rfl
    · exact (raw_coords.2.right (adj q)).a
    · exact (raw_coords.2.right (adj q)).b
    · exact (raw_coords.2.right (adj q)).c
    · exact (raw_coords.2.right (adj q)).d

theorem pair_ident : ∀ z : X, trace (multiply (Aof z) (Bof z)) = HardPair.ip z ∧
    (multiply (Aof z) (Bof z)).b = HardPair.sq z := by
  rintro ⟨⟨a,b,c,d,⟨⟩⟩,⟨e,f,g,h,⟨⟩⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;> decide

def two (f : Signal X) := f = HardPair.ip ∨ f = HardPair.sq

theorem cut_to_pair {k : Nat} (circuit : Program (k+1) inputs outputs) :
    Program k raw two := by
  obtain ⟨C,w,preCircuit,dec⟩ := lastCut circuit
  obtain ⟨a,fa,ha,ea⟩ := dec _ (show outputs (fun x => (product x).a) from Or.inl rfl)
  obtain ⟨b,fb,hb,eb⟩ := dec _ (show outputs (fun x => (product x).b) from Or.inr (Or.inl rfl))
  obtain ⟨c,fc,hc,ec⟩ := dec _ (show outputs (fun x => (product x).c) from Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨d,fd,hd,ed⟩ := dec _ (show outputs (fun x => (product x).d) from Or.inr (Or.inr (Or.inr rfl)))
  let r : M := ⟨a,b,c,d⟩
  let base : Domain → M := fun x => ⟨fa x, fb x, fc x, fd x⟩
  let p := (normalize r).1
  let q := (normalize r).2
  have hn := normalize_spec r
  change det p = true ∧ det q = true ∧ _ ∧ _ ∧ _ at hn
  have ht : trace (rotate p q r) = false := by
    simpa only [rotate,multiply_assoc] using hn.2.2.2.1
  have hu : (rotate p q r).b = false := by
    simpa only [rotate,multiply_assoc] using hn.2.2.2.2
  have rep (x : Domain) : product x = (if w x then linearSum (base x) r else base x) := by
    have xa := congrFun ea x; have xb := congrFun eb x; have xc := congrFun ec x; have xd := congrFun ed x
    change (product x).a = xor (fa x) (a && w x) at xa
    change (product x).b = xor (fb x) (b && w x) at xb
    change (product x).c = xor (fc x) (c && w x) at xc
    change (product x).d = xor (fd x) (d && w x) at xd
    rw [show product x = ⟨(product x).a,(product x).b,(product x).c,(product x).d⟩ from rfl]
    cases hx : w x <;> simp [hx] at xa xb xc xd <;> simp [base,r,linearSum,xa,xb,xc,xd]
  have cancel (x : Domain) : trace (rotate p q (product x)) = trace (rotate p q (base x)) ∧
      (rotate p q (product x)).b = (rotate p q (base x)).b := by
    rw [rep x]
    cases w x
    · exact ⟨rfl,rfl⟩
    · change trace (rotate p q (linearSum (base x) r)) = _ ∧ (rotate p q (linearSum (base x) r)).b = _
      rw [rotate_add, trace_add, ht, Bool.xor_false]
      exact ⟨rfl, by change xor _ (rotate p q r).b = _; rw [hu,Bool.xor_false]⟩
  have hav : Ready C base := ⟨ha,hb,hc,hd⟩
  have rot : Ready C (fun x => rotate p q (base x)) := (hav.right q).left p
  have invert (z : X) : rotate p q (product (chart p q z)) = multiply (Aof z) (Bof z) :=
    transport_product _ _ _ _ hn.1 hn.2.1
  apply decode (programPull preCircuit (chart p q) (chart_inputs p q))
  intro f hf
  have move (g : Signal Domain) (hg : C g) :
      Aff (image (chart p q) C) (pull (chart p q) g) := .base _ ⟨g,hg,rfl⟩
  rcases hf with rfl|rfl
  · have eq : HardPair.ip = pull (chart p q) (fun x => trace (rotate p q (base x))) := by
      funext z; exact (pair_ident z).1.symm.trans ((congrArg trace (invert z).symm).trans (cancel _).1)
    rw [eq]
    exact affPull move (.add rot.a rot.d)
  · have eq : HardPair.sq = pull (chart p q) (fun x => (rotate p q (base x)).b) := by
      funext z; exact (pair_ident z).2.symm.trans ((congrArg M.b (invert z).symm).trans (cancel _).2)
    rw [eq]
    exact affPull move rot.b

theorem succ_lower {k : Nat} (p : Program (k+1) inputs outputs) : 7 ≤ k+1 := by
  have h := HardPair.lower (cut_to_pair p) HardPair.raw_mixed (Or.inl rfl) (Or.inr rfl)
  omega

/-- Every unrestricted Boolean XOR–AND circuit for all four outputs of the
    matrix product on the eight raw coordinates uses at least seven ANDs. -/
theorem unrestricted_lower {k : Nat} (p : Program k inputs outputs) : 7 ≤ k := by
  cases k with
  | succ k => exact succ_lower p
  | zero =>
    cases p with
    | done dec =>
      have q : Program 1 inputs outputs :=
        .gate (Aff.konst false) (Aff.konst false) (.done (fun f hf => weaken (dec f hf)))
      have := succ_lower q
      omega

#print axioms unrestricted_lower
end BeyondStrassen.MatrixLower
