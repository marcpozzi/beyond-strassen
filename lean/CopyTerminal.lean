import MatrixLower

namespace BeyondStrassen.CopyTerminal
open Restriction Matrix
abbrev X (n : Nat) := Fin n → MatrixLower.Domain

def entry (m : M) : Bool → Bool → Bool
  | false,false => m.a
  | false,true => m.b
  | true,false => m.c
  | true,true => m.d

def coord {n} (i : Fin n) (row col : Bool) : Signal (X n) :=
  fun z => entry (MatrixLower.product (z i)) row col

def inputs (n : Nat) (g : Signal (X n)) :=
  ∃ (i : Fin n) (f : Signal MatrixLower.Domain), MatrixLower.inputs f ∧ g = fun z => f (z i)

def outputs (n : Nat) (g : Signal (X n)) :=
  ∃ (i : Fin n) (r c : Bool), g = coord i r c

abbrev Coeff (n : Nat) := Fin n → Bool → Bool → Bool

def masked {n} (D : Coeff n) (i : Fin n) (r c : Bool) (j : Fin n) (a b : Bool) :=
  plus (coord j a b) (scale (D j a b) (coord i r c))

private theorem cancel_forms {X} {C : Family X} {w f h f' h' : Signal X} (d : Bool)
    (hf : Aff C f') (hh : Aff C h')
    (ef : f = plus f' (scale d w)) (eh : h = plus h' (scale true w)) :
    Aff C (plus f (scale d h)) := by
  have eq : plus f (scale d h) = plus f' (scale d h') := by
    funext x
    rw [ef,eh]
    simp only [plus,scale]
    cases d <;> cases f' x <;> cases h' x <;> cases w x <;> rfl
  rw [eq]
  exact .add hf (MatrixLower.scL d hh)

/-- Either drop a wholly unused terminal gate or select one active matrix
entry. Every output masked by its own last-gate coefficient times this entry
has an affine decoder over the very same prefix. -/
theorem terminal {n k} (p : Program (k+1) (inputs n) (outputs n)) :
    Program k (inputs n) (outputs n) ∨
    ∃ (D : Coeff n) (i : Fin n) (r c : Bool) (C : Family (X n)),
      D i r c = true ∧ Program k (inputs n) C ∧
      ∀ j a b, Aff C (masked D i r c j a b) := by
  classical
  obtain ⟨C,w,pre,dec⟩ := lastCut p
  have rep (i : Fin n) (a b : Bool) := dec (coord i a b) ⟨i,a,b,rfl⟩
  let D : Coeff n := fun i a b => (rep i a b).choose
  let base (i : Fin n) (a b : Bool) := (rep i a b).choose_spec.choose
  have avail (i : Fin n) (a b : Bool) : Aff C (base i a b) :=
    (rep i a b).choose_spec.choose_spec.1
  have eq (i : Fin n) (a b : Bool) : coord i a b = plus (base i a b) (scale (D i a b) w) :=
    (rep i a b).choose_spec.choose_spec.2
  by_cases active : ∃ i r c, D i r c = true
  · obtain ⟨i,r,c,hi⟩ := active
    refine Or.inr ⟨D,i,r,c,C,hi,pre,?_⟩
    intro j a b
    exact cancel_forms (D j a b) (avail j a b) (avail i r c) (eq j a b) (hi ▸ eq i r c)
  · left
    apply decode pre
    rintro f ⟨i,r,c,rfl⟩
    have off : D i r c = false := by
      cases e : D i r c with
      | false => rfl
      | true => exact False.elim (active ⟨i,r,c,e⟩)
    have e := eq i r c
    rw [off] at e
    have e' : coord i r c = base i r c := by
      funext x
      simpa [plus,scale] using congrFun e x
    rw [e']
    exact avail i r c
#print axioms terminal
end BeyondStrassen.CopyTerminal

namespace BeyondStrassen.CopyTerminal
open Restriction Matrix MatrixLower

def coeffMat (D : Bool → Bool → Bool) : M := ⟨D false false,D false true,D true false,D true true⟩

def pureNorm (d : M) : M × M :=
  let p := normalize d
  (multiply ⟨false,true,true,false⟩ p.1,p.2)

theorem pureNorm_spec (d : M) : let (p,q) := pureNorm d
    det p = true ∧ det q = true ∧ (rotate p q d).d = false ∧
      (rotate p q d).b = (rotate p q d).c := by
  obtain ⟨a,b,c,d⟩ := d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def corrected {Y} (s : Y → M) (anchor : Signal Y) (D : Bool → Bool → Bool) (a b : Bool) :=
  plus (fun x => entry (s x) a b) (scale (D a b) anchor)

theorem pureRotate {Y : Type} {C : Family Y} {s : Y → M} (anchor : Signal Y)
    (D : Bool → Bool → Bool)
    (h : ∀ a b, Aff C (corrected s anchor D a b)) :
    ∃ p q : M, det p = true ∧ det q = true ∧
      Aff C (fun x => (rotate p q (s x)).d) ∧
      Aff C (fun x => xor (rotate p q (s x)).b (rotate p q (s x)).c) := by
  let A := coeffMat D
  let p := (pureNorm A).1
  let q := (pureNorm A).2
  have hn := pureNorm_spec A
  change det p = true ∧ det q = true ∧ (rotate p q A).d = false ∧
    (rotate p q A).b = (rotate p q A).c at hn
  let s' : Y → M := fun x => ⟨corrected s anchor D false false x,
    corrected s anchor D false true x,corrected s anchor D true false x,corrected s anchor D true true x⟩
  have avail : Ready C s' := ⟨h false false,h false true,h true false,h true true⟩
  have ra : Ready C (fun x => rotate p q (s' x)) := (avail.right q).left p
  have form (x : Y) : s' x = if anchor x then linearSum (s x) A else s x := by
    cases e : anchor x <;> simp [s',corrected,plus,scale,e,linearSum,A,coeffMat,entry]
  have high (x : Y) : (rotate p q (s' x)).d = (rotate p q (s x)).d := by
    rw [form]
    cases anchor x
    · rfl
    · change (rotate p q (linearSum (s x) A)).d = _
      rw [rotate_add]
      change xor _ (rotate p q A).d = _
      rw [hn.2.2.1,Bool.xor_false]
  have off (x : Y) :
      xor (rotate p q (s' x)).b (rotate p q (s' x)).c =
      xor (rotate p q (s x)).b (rotate p q (s x)).c := by
    rw [form]
    cases anchor x
    · rfl
    · change xor (rotate p q (linearSum (s x) A)).b (rotate p q (linearSum (s x) A)).c = _
      rw [rotate_add]
      change xor (xor _ (rotate p q A).b) (xor _ (rotate p q A).c) = _
      rw [hn.2.2.2]
      cases (rotate p q (s x)).b <;> cases (rotate p q (s x)).c <;> cases (rotate p q A).c <;> rfl
  refine ⟨p,q,hn.1,hn.2.1,?_,?_⟩
  · rw [←funext high]; exact ra.d
  · rw [←funext off]; exact .add ra.b ra.c
#print axioms pureRotate
end BeyondStrassen.CopyTerminal
