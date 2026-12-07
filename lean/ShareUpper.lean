import CopyUpper

/-! Explicit unrestricted XOR--AND upper bounds with shared diagonal bits.
    Every AND is introduced by a Restriction.Program gate. -/
namespace BeyondStrassen.ShareUpper
open Restriction

structure Column (X : Type) where
  b : Signal X
  c : Signal X
  u : Signal X
  v : Signal X

def ready {X} (K : Family X) (w : Column X) :=
  Aff K w.b ∧ Aff K w.c ∧ Aff K w.u ∧ Aff K w.v

def top {X} (a : Signal X) (w : Column X) := plus (mul a w.u) (mul w.b w.v)
def bot {X} (d : Signal X) (w : Column X) := plus (mul w.c w.u) (mul d w.v)

theorem identities (a b c d u v : Bool) :
    let s := xor (a && d) ((xor a v) && (xor d u))
    xor s ((xor (xor b d) u) && v) = xor (a && u) (b && v) ∧
    xor s ((xor (xor a c) v) && u) = xor (c && u) (d && v) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases u <;> cases v <;> decide

def observables {X} (a d : Signal X) (cols : List (Column X)) (f : Signal X) :=
  ∃ w ∈ cols, f = top a w ∨ f = bot d w

theorem column3 {X} {K : Family X} {a d : Signal X} (w : Column X)
    (ha : Aff K a) (hd : Aff K d) (hh : Aff K (mul a d)) (hw : ready K w) :
    Program 3 K (fun f => f = top a w ∨ f = bot d w) := by
  obtain ⟨hb,hc,hu,hv⟩ := hw
  let g := mul (plus a w.v) (plus d w.u)
  let l := mul (plus (plus w.b d) w.u) w.v
  let r := mul (plus (plus a w.c) w.v) w.u
  apply Program.gate (.add ha hv) (.add hd hu)
  apply Program.gate (weaken (.add (.add hb hd) hu)) (weaken hv)
  apply Program.gate (weaken (weaken (.add (.add ha hc) hv))) (weaken (weaken hu))
  let B := addWire (addWire (addWire K g) l) r
  have hs : Aff B (plus (mul a d) g) :=
    .add (weaken (weaken (weaken hh))) (.base _ (Or.inl (Or.inl (Or.inr rfl))))
  apply Program.done
  rintro f (rfl|rfl)
  · have e : top a w = plus (plus (mul a d) g) l := by
      funext z; exact (identities (a z) (w.b z) (w.c z) (d z) (w.u z) (w.v z)).1.symm
    rw [e]; exact .add hs (.base _ (Or.inl (Or.inr rfl)))
  · have e : bot d w = plus (plus (mul a d) g) r := by
      funext z; exact (identities (a z) (w.b z) (w.c z) (d z) (w.u z) (w.v z)).2.symm
    rw [e]; exact .add hs (.base _ (Or.inr rfl))

theorem with_shared_product {X} {K : Family X} {a d : Signal X}
    (ha : Aff K a) (hd : Aff K d) (hh : Aff K (mul a d))
    (cols : List (Column X)) (ok : ∀ w ∈ cols, ready K w) :
    Program (3*cols.length) K (observables a d cols) := by
  induction cols with
  | nil =>
    apply Program.done
    rintro _ ⟨_,h,_⟩; cases h
  | cons w ws ih =>
    have first := column3 w ha hd hh (ok _ (.head _))
    have tail := ih (fun t ht => ok t (.tail _ ht))
    rw [List.length_cons,Nat.mul_succ]
    apply decode (CopyUpper.join tail first)
    rintro f ⟨v,hv,rep⟩
    rcases List.mem_cons.mp hv with eq|ht
    · subst v; exact .base _ (Or.inr rep)
    · exact .base _ (Or.inl ⟨_,ht,rep⟩)

/-- An arbitrary number of columns, each permitting its own independent
    off-diagonal coefficients as well as its own vector. -/
theorem batch {X} {K : Family X} {a d : Signal X} (ha : Aff K a) (hd : Aff K d)
    (cols : List (Column X)) (ok : ∀ w ∈ cols, ready K w) :
    Program (3*cols.length+1) K (observables a d cols) := by
  apply Program.gate ha hd
  apply with_shared_product (weaken ha) (weaken hd) (.base _ (Or.inr rfl))
  intro w hw
  obtain ⟨hb,hc,hu,hv⟩ := ok w hw
  exact ⟨weaken hb,weaken hc,weaken hu,weaken hv⟩

#print axioms batch

/-- A matrix-vector column with its own two diagonal signals. The inherited
    fields are its off-diagonal signals and the input vector. -/
structure VariableColumn (X : Type) extends Column X where
  a : Signal X
  d : Signal X

def variableOutputs {X} (cols : List (VariableColumn X)) : Family X := fun f =>
  ∃ w ∈ cols, f = top w.a w.toColumn ∨ f = bot w.d w.toColumn

/-- Every local diagonal product can already be decoded in the initial
    circuit state. Three additional gates suffice per column. -/
theorem batch_with_available_products {X} {K : Family X} (cols : List (VariableColumn X))
    (ok : ∀ w ∈ cols, Aff K w.a ∧ Aff K w.d ∧ Aff K (mul w.a w.d) ∧ ready K w.toColumn) :
    Program (3*cols.length) K (variableOutputs cols) := by
  induction cols with
  | nil =>
    apply Program.done
    rintro _ ⟨_,h,_⟩; cases h
  | cons w ws ih =>
    obtain ⟨ha,hd,hh,hw⟩ := ok w (.head _)
    have first := column3 w.toColumn ha hd hh hw
    have tail := ih (fun t ht => ok t (.tail _ ht))
    rw [List.length_cons,Nat.mul_succ]
    apply decode (CopyUpper.join tail first)
    rintro f ⟨v,hv,rep⟩
    rcases List.mem_cons.mp hv with eq|ht
    · subst v; exact .base _ (Or.inr rep)
    · exact .base _ (Or.inl ⟨_,ht,rep⟩)

/-- On any promised domain X, the diagonal operands may differ at every
    column. Pointwise equality of each product with the reference product
    lets one paid gate serve all columns. -/
theorem batch_equal_products {X} {K : Family X} {refA refD : Signal X}
    (hrefA : Aff K refA) (hrefD : Aff K refD) (cols : List (VariableColumn X))
    (ok : ∀ w ∈ cols, Aff K w.a ∧ Aff K w.d ∧ ready K w.toColumn)
    (shared : ∀ w ∈ cols, ∀ x, (w.a x && w.d x) = (refA x && refD x)) :
    Program (3*cols.length+1) K (variableOutputs cols) := by
  apply Program.gate hrefA hrefD
  apply batch_with_available_products
  intro w hw
  obtain ⟨ha,hd,hb,hc,hu,hv⟩ := ok w hw
  exact ⟨weaken ha, weaken hd, .base _ (Or.inr (funext (shared w hw))),
    weaken hb, weaken hc, weaken hu, weaken hv⟩

#print axioms batch_equal_products
end BeyondStrassen.ShareUpper

namespace BeyondStrassen.ShareUpper
open Restriction Matrix

structure Instance where
  a : M
  b : M
  c : M
  t : Bool

def inputs : Family Instance := fun f => f ∈
  [fun x => x.a.a, fun x => x.a.b, fun x => x.a.c, fun x => x.a.d,
   fun x => x.b.a, fun x => x.b.b, fun x => x.b.c, fun x => x.b.d,
   fun x => x.c.a, fun x => x.c.b, fun x => x.c.c, fun x => x.c.d,
   fun x => x.t]

/-- false perturbs only (1,1); true toggles the diagonal. -/
def perturbed (both : Bool) (x : Instance) : M :=
  ⟨xor x.a.a x.t, x.a.b, x.a.c, if both then xor x.a.d x.t else x.a.d⟩

def outputs (both : Bool) : Family Instance := fun f =>
  MatrixLower.ports (fun x => multiply x.a x.b) f ∨
  MatrixLower.ports (fun x => multiply (perturbed both x) x.c) f

def cols (both : Bool) : List (Column Instance) :=
  [⟨fun x => x.a.a,fun x => x.a.d,fun x => x.b.c,fun x => x.b.a⟩,
   ⟨fun x => x.a.a,fun x => x.a.d,fun x => x.b.d,fun x => x.b.b⟩,
   ⟨fun x => (perturbed both x).a,fun x => (perturbed both x).d,fun x => x.c.c,fun x => x.c.a⟩,
   ⟨fun x => (perturbed both x).a,fun x => (perturbed both x).d,fun x => x.c.d,fun x => x.c.b⟩]

private theorem rotatedTop (a b u v : Bool) :
  xor (a && u) (b && v) = xor (b && v) (a && u) := Bool.xor_comm ..

/-- Actual program with thirteen paid gates on thirteen raw primary bits.
    The two targets are direct ordinary matrix products. -/
theorem one_bit_upper (both : Bool) : Program 13 inputs (outputs both) := by
  have basic {f : Signal Instance} (h : inputs f) : Aff inputs f := .base _ h
  have atog : Aff inputs (fun x => xor x.a.a x.t) := .add (basic (by simp [inputs])) (basic (by simp [inputs]))
  have dtog : Aff inputs (fun x => xor x.a.d x.t) := .add (basic (by simp [inputs])) (basic (by simp [inputs]))
  have ok : ∀ w ∈ cols both, ready inputs w := by
    intro w hw
    simp only [cols,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> cases both <;>
      simp only [ready,perturbed,Bool.false_eq_true,ite_false,ite_true] <;>
      refine ⟨?_,?_,?_,?_⟩ <;> first | exact atog | exact dtog | (apply basic; simp [inputs])
  have p := batch (a := fun x : Instance => x.a.b) (d := fun x : Instance => x.a.c)
    (basic (by simp [inputs])) (basic (by simp [inputs])) (cols both) ok
  apply decode (show Program 13 inputs _ from p)
  have take (j : Fin 4) (f : Signal Instance)
      (h : let w := (cols both)[j.val]'(show j.val < 4 from j.isLt)
           f = top (fun x => x.a.b) w ∨ f = bot (fun x => x.a.c) w) :
      Aff (observables (fun x => x.a.b) (fun x => x.a.c) (cols both)) f :=
    .base _ ⟨_,List.getElem_mem _,h⟩
  rintro f (h|h) <;> rcases h with rfl|rfl|rfl|rfl
  · apply take 0; left; funext x; exact rotatedTop ..
  · apply take 1; left; funext x; exact rotatedTop ..
  · apply take 0; right; funext x; exact rotatedTop ..
  · apply take 1; right; funext x; exact rotatedTop ..
  · apply take 2; left; funext x; exact rotatedTop ..
  · apply take 3; left; funext x; exact rotatedTop ..
  · apply take 2; right; funext x; exact rotatedTop ..
  · apply take 3; right; funext x; exact rotatedTop ..

#print axioms one_bit_upper
end BeyondStrassen.ShareUpper
