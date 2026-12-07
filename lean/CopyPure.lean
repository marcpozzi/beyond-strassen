import CopyPeel

namespace BeyondStrassen.CopyPure
open Restriction Matrix MatrixLower CopySplit

def pureTarget {Z : Type} (items : List (Bool × Signal Z)) (g : Signal (Z × Dom)) :=
  g = port true true ∨ g = plus (port false true) (port true false) ∨
  ∃ o ∈ items, g = fun z => o.2 z.1

def twist {Z : Type} (p q : M) (z : Z × Dom) : Z × Dom :=
  (z.1,multiply (adj p) z.2.1, multiply z.2.2 (adj q))

theorem twist_free {Z} (K : Family Z) (p q : M) :
    ∀ f, jointInputs K f → Aff (jointInputs K) (pull (twist p q) f) := by
  have first : Ready (jointInputs K) (fun z : Z × Dom => z.2.1) := by
    constructor
    · exact .base _ (Or.inr ⟨_,Or.inl (Or.inl rfl),rfl⟩)
    · exact .base _ (Or.inr ⟨_,Or.inl (Or.inr (Or.inl rfl)),rfl⟩)
    · exact .base _ (Or.inr ⟨_,Or.inl (Or.inr (Or.inr (Or.inl rfl))),rfl⟩)
    · exact .base _ (Or.inr ⟨_,Or.inl (Or.inr (Or.inr (Or.inr rfl))),rfl⟩)
  have second : Ready (jointInputs K) (fun z : Z × Dom => z.2.2) := by
    constructor
    · exact .base _ (Or.inr ⟨_,Or.inr (Or.inl rfl),rfl⟩)
    · exact .base _ (Or.inr ⟨_,Or.inr (Or.inr (Or.inl rfl)),rfl⟩)
    · exact .base _ (Or.inr ⟨_,Or.inr (Or.inr (Or.inr (Or.inl rfl))),rfl⟩)
    · exact .base _ (Or.inr ⟨_,Or.inr (Or.inr (Or.inr (Or.inr rfl))),rfl⟩)
  rintro f (⟨h,hh,rfl⟩ | ⟨h,hh,rfl⟩)
  · exact .base _ (Or.inl ⟨h,hh,rfl⟩)
  · rcases hh with h | h
    · rcases h with rfl|rfl|rfl|rfl
      · exact (first.left (adj p)).a
      · exact (first.left (adj p)).b
      · exact (first.left (adj p)).c
      · exact (first.left (adj p)).d
    · rcases h with rfl|rfl|rfl|rfl
      · exact (second.right (adj q)).a
      · exact (second.right (adj q)).b
      · exact (second.right (adj q)).c
      · exact (second.right (adj q)).d

theorem normalize_prefix {Z : Type} {k : Nat} (K : Family Z) (D : Bool → Bool → Bool)
    (r c : Bool) (items : List (Bool × Signal Z)) (off : ∀ o ∈ items, o.1 = false)
    (pr : Program k (jointInputs K) (obs D r c items)) :
    Program k (jointInputs K) (pureTarget items) := by
  let C := obs D r c items
  let s := fun z : Z × Dom => product z.2
  have read (a b : Bool) : Aff C (CopyTerminal.corrected s (port r c) D a b) :=
    .base _ (Or.inl ⟨a,b,rfl⟩)
  obtain ⟨p,q,hp,hq,high,sum⟩ := CopyTerminal.pureRotate (port r c) D read
  let i := twist (Z:=Z) p q
  have transport (z : Z × Dom) : rotate p q (s (i z)) = product z.2 :=
    transport_product z.2.1 z.2.2 p q hp hq
  have move (g : Signal (Z × Dom)) (hg : C g) : Aff (image i C) (pull i g) :=
    .base _ ⟨g,hg,rfl⟩
  apply decode (programPull pr i (twist_free K p q))
  rintro g (rfl | rfl | ⟨o,ho,rfl⟩)
  · have eq : (port true true : Signal (Z × Dom)) = pull i (fun x => (rotate p q (s x)).d) := by
      funext z; exact (congrArg M.d (transport z)).symm
    rw [eq]
    exact affPull move high
  · have eq : (plus (port false true) (port true false) : Signal (Z × Dom)) =
        pull i (fun x => xor (rotate p q (s x)).b (rotate p q (s x)).c) := by
      funext z; exact (congrArg (fun m => xor m.b m.c) (transport z)).symm
    rw [eq]
    exact affPull move sum
  · have h : C (plus (fun z => o.2 z.1) (scale o.1 (port r c))) := Or.inr ⟨o,ho,rfl⟩
    have ei : (fun z : Z × Dom => o.2 z.1) =
        pull i (plus (fun z => o.2 z.1) (scale o.1 (port r c))) := by
      funext u; simp [pull,plus,scale,off o ho,i,twist]
    rw [ei]
    exact move _ h
#print axioms normalize_prefix
end BeyondStrassen.CopyPure

namespace BeyondStrassen.CopyPure
open Restriction Matrix MatrixLower CopySplit

theorem peelPure {Z : Type} [Nonempty Z] {k : Nat} (K : Family Z) (D : Bool → Bool → Bool)
    (r c : Bool) (items : List (Bool × Signal Z)) (off : ∀ o ∈ items, o.1 = false)
    (pr : Program k (jointInputs K) (obs D r c items)) :
    ∃ l, k = 6+l ∧ PrivateVariables.Program l K (items.map Prod.snd) := by
  have norm := normalize_prefix K D r c items off pr
  let i := fun (z : CopyPeel.Dom Z) => (z.1.1.1, CopyPeel.matrixAt true true z)
  have base : ∀ f, jointInputs K f → Aff (CopyPeel.raw K) (pull i f) := by
    rintro f (⟨f,hf,rfl⟩|⟨f,hf,rfl⟩)
    · exact CopyPeel.chart_public hf
    · exact CopyPeel.chart_free K true true f hf
  have prog := programPull norm i base
  have fromPort (g : Signal (Z × Dom)) (hg : pureTarget items g) :
      Aff (image i (pureTarget items)) (pull i g) := .base _ ⟨g,hg,rfl⟩
  apply CopyPeel.peel_ready K prog (fun _ => false) (fun _ => false) items
  · have eq : (fun z : CopyPeel.Dom Z =>
          PrivateVariables.target 4 (fun _ => false) CopyPeel.coeff z.1 z.2) =
        pull i (plus (port false true) (port true false)) := by
      funext z
      simpa only [PrivateVariables.target,Bool.false_xor,pull,i,plus,port,Bool.not_true] using (CopyPeel.cross true true z).symm
    rw [eq]
    exact fromPort _ (Or.inr (Or.inl rfl))
  · have eq : (fun z : CopyPeel.Dom Z =>
          PrivateVariables.masked (true,fun _ => false) z.1) = pull i (port true true) := by
      funext z
      simpa only [PrivateVariables.masked,Bool.true_and,Bool.false_xor,pull,i,port,CopyPeel.q] using (CopyPeel.anchor true true z).symm
    rw [eq]
    exact fromPort _ (Or.inl rfl)
  · intro j hj
    have eq : (fun z : CopyPeel.Dom Z => PrivateVariables.masked j z.1) =
        pull i (fun z : Z × Dom => j.2 z.1) := by
      funext x; simp [PrivateVariables.masked,off j hj,pull,i]
    rw [eq]
    exact fromPort _ (Or.inr (Or.inr ⟨j,hj,rfl⟩))
#print axioms peelPure
end BeyondStrassen.CopyPure
