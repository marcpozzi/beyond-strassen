import CopySplit

namespace BeyondStrassen.CopyIndex
open Restriction Matrix CopyTerminal CopySplit

def swap {n : Nat} (i j : Fin (n+1)) : Fin (n+1) :=
  if j = 0 then i else if j = i then 0 else j

@[simp] theorem swap_zero {n} (i : Fin (n+1)) : swap i 0 = i := by simp [swap]
@[simp] theorem swap_self {n} (i : Fin (n+1)) : swap i i = 0 := by
  by_cases h : i = 0 <;> simp [swap,h]
@[simp] theorem swap_twice {n} (i j : Fin (n+1)) : swap i (swap i j) = j := by
  by_cases h : j = 0
  · subst j; simp
  by_cases h' : j = i
  · subst j; simp
  simp [swap,h,h']

def insert {n : Nat} (i : Fin (n+1)) (z : X n × Dom) (j : Fin (n+1)) : Dom :=
  Fin.cases z.2 z.1 (swap i j)

@[simp] theorem at_pivot {n} (i : Fin (n+1)) (z : X n × Dom) :
    insert i z i = z.2 := by simp [insert]
@[simp] theorem at_other {n} (i : Fin (n+1)) (z : X n × Dom) (j : Fin n) :
    insert i z (swap i j.succ) = z.1 j := by simp [insert]

theorem injectInputs {n} (i : Fin (n+1)) (f : Signal (X (n+1))) (hf : inputs (n+1) f) :
    Aff (jointInputs (inputs n)) (pull (insert i) f) := by
  obtain ⟨j,v,hv,rfl⟩ := hf
  generalize h : swap i j = idx
  revert h
  refine Fin.cases ?_ (fun l => ?_) idx
  · intro h
    apply Aff.base
    refine Or.inr ⟨v,hv,?_⟩
    funext z
    simp [pull,insert,h]
  · intro h
    apply Aff.base
    refine Or.inl ⟨fun z => v (z l),⟨l,v,hv,rfl⟩,?_⟩
    funext z
    simp [pull,insert,h]

def indices (n : Nat) : List ((Fin n × Bool) × Bool) :=
  ((List.finRange n).flatMap fun j => ([false,true] : List Bool).map fun a => (j,a)).flatMap
    fun ja => ([false,true] : List Bool).map fun b => (ja,b)

@[simp] theorem memIndices {n} (j : Fin n) (a b : Bool) :
    ((j,a),b) ∈ indices n := by
  simp [indices,List.mem_flatMap]
  cases a <;> cases b <;> simp

def item {n} (i : Fin (n+1)) (d : Coeff (n+1))
    (index : (Fin n × Bool) × Bool) : Bool × Signal (X n) :=
  (d (swap i index.1.1.succ) index.1.2 index.2, coord index.1.1 index.1.2 index.2)

def others {n} (i : Fin (n+1)) (d : Coeff (n+1)) :=
  (indices n).map (item i d)

theorem focus {n k} {d : Coeff (n+1)} {i : Fin (n+1)} {r c : Bool}
    {C : Family (X (n+1))} (pre : Program k (inputs (n+1)) C)
    (avail : ∀ j a b, Aff C (masked d i r c j a b)) :
    Program k (jointInputs (inputs n)) (obs (d i) r c (others i d)) := by
  apply decode (programPull pre (insert i) (injectInputs i))
  have mv (f : Signal (X (n+1))) (hf : C f) :
      Aff (image (insert i) C) (pull (insert i) f) := .base _ ⟨f,hf,rfl⟩
  intro f hf
  rcases hf with ⟨a,b,rfl⟩ | ⟨o,ho,rfl⟩
  · have eq : pull (insert i) (masked d i r c i a b) =
        plus (port a b) (scale (d i a b) (port r c)) := by
      funext z; simp [pull,masked,plus,port,coord,scale]
    rw [←eq]
    exact affPull mv (avail i a b)
  · obtain ⟨⟨⟨j,a⟩,b⟩,_,rfl⟩ := List.mem_map.mp ho
    have eq : pull (insert i) (masked d i r c (swap i j.succ) a b) =
        plus (fun z => (item i d ((j,a),b)).2 z.1)
          (scale (item i d ((j,a),b)).1 (port r c)) := by
      funext z; simp [pull,masked,plus,port,coord,scale,item]
    rw [←eq]
    exact affPull mv (avail (swap i j.succ) a b)

theorem liftAff {Z : Type} {B : Family Z} {f} (h : PrivateVariables.Aff B f) :
    Aff B f := by
  induction h with
  | const c => exact .konst c
  | signal hf => exact .base _ hf
  | add _ _ a b => exact .add a b

theorem liftProgram {Z : Type} {B : Family Z} {fs : List (Signal Z)} {k : Nat}
    (p : PrivateVariables.Program k B fs) : Program k B (fun f => f ∈ fs) := by
  induction p with
  | done dec => exact .done (fun f hf => liftAff (dec f hf))
  | gate a b _ ih => exact .gate (liftAff a) (liftAff b) ih

theorem recover {n k} {d : Coeff (n+1)} {i} (p : PrivateVariables.Program k
    (inputs n) ((others i d).map Prod.snd)) : Program k (inputs n) (outputs n) := by
  apply decode (liftProgram p)
  rintro f ⟨j,a,b,rfl⟩
  apply Aff.base
  exact List.mem_map.mpr ⟨item i d ((j,a),b),
    List.mem_map.mpr ⟨((j,a),b),memIndices j a b,rfl⟩,rfl⟩

end BeyondStrassen.CopyIndex
