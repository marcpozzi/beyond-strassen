import GuardedErasure
import CopySplit

namespace BeyondStrassen.CopyPeel
open Restriction Matrix CopySplit
abbrev PVBits := PrivateVariables.Bits
abbrev Pub := PrivateVariables.GuardPub
abbrev Dom := PrivateVariables.GuardDomain
abbrev raw {Z : Type} (K : Family Z) := PrivateVariables.Mixed 4 (PrivateVariables.Mixed 2 (PrivateVariables.Mixed 2 K))

def coeff {Z : Type} (u : Pub Z) : PVBits 4 :=
  (u.2.1,u.2.2.1,u.1.2.1,u.1.2.2.1,())
def q {Z : Type} (u : Pub Z) := PrivateVariables.dot 2 u.1.2 u.2

def matrixAt {Z : Type} (r c : Bool) (z : Dom Z) : MatrixLower.Domain :=
  let x := z.1.1.2
  let y := z.1.2
  let v := z.2
  (if r then ⟨v.1,v.2.1,x.1,x.2.1⟩ else ⟨x.1,x.2.1,v.1,v.2.1⟩,
   if c then ⟨v.2.2.1,y.1,v.2.2.2.1,y.2.1⟩ else ⟨y.1,v.2.2.1,y.2.1,v.2.2.2.1⟩)

theorem anchor {Z : Type} (r c : Bool) (z : Dom Z) :
    CopyTerminal.entry (MatrixLower.product (matrixAt r c z)) r c = q z.1 := by
  obtain ⟨⟨⟨o,⟨a,b,⟨⟩⟩⟩,⟨e,f,⟨⟩⟩⟩,v⟩ := z
  cases r <;> cases c <;> simp [matrixAt,MatrixLower.product,CopyTerminal.entry,
    Matrix.multiply,Matrix.dot,q,PrivateVariables.dot]

theorem cross {Z : Type} (r c : Bool) (z : Dom Z) :
    xor (CopyTerminal.entry (MatrixLower.product (matrixAt r c z)) (!r) c)
        (CopyTerminal.entry (MatrixLower.product (matrixAt r c z)) r (!c))
      = PrivateVariables.dot 4 (coeff z.1) z.2 := by
  obtain ⟨⟨⟨o,⟨a,b,⟨⟩⟩⟩,⟨e,f,⟨⟩⟩⟩,⟨g,h,i,j,⟨⟩⟩⟩ := z
  cases r <;> cases c <;> simp [matrixAt,MatrixLower.product,CopyTerminal.entry,
    Matrix.multiply,Matrix.dot,coeff,PrivateVariables.dot,Bool.and_comm]

theorem coeff_surj {Z : Type} [Nonempty Z] (t : PVBits 4) : ∃ u : Pub Z, coeff u = t := by
  obtain ⟨o⟩ := ‹Nonempty Z›
  obtain ⟨a,b,c,d,⟨⟩⟩ := t
  exact ⟨((o,(c,d,())),(a,b,())),rfl⟩

private theorem outer {Z : Type} {K : Family Z} {f : Signal Z} (hf : K f) (n : Nat) :
    PrivateVariables.Mixed n K (fun z => f z.1) := by
  refine ⟨f,PrivateVariables.zero n,.signal hf,?_⟩
  funext z; simp [PrivateVariables.mix,PrivateVariables.dot_zero]

private theorem inner {Z : Type} (K : Family Z) (n : Nat) (m : PVBits n) :
    PrivateVariables.Mixed n K (fun z => PrivateVariables.dot n m z.2) := by
  exact ⟨fun _ => false,m,.const false,by funext z; simp [PrivateVariables.mix]⟩

theorem chart_public {Z : Type} {K : Family Z} {f : Signal Z} (hf : K f) :
    Aff (raw K) (fun z => f z.1.1.1) :=
  .base _ (outer (outer (outer hf 2) 2) 4)

theorem chart_free {Z : Type} (K : Family Z) (r c : Bool) (f : Signal MatrixLower.Domain)
    (hf : MatrixLower.inputs f) : Aff (raw K) (pull (matrixAt r c) f) := by
  have priv (m : PVBits 4) : Aff (raw K) (fun z => PrivateVariables.dot 4 m z.2) :=
    .base _ (inner _ _ m)
  have y (m : PVBits 2) : Aff (raw K) (fun z => PrivateVariables.dot 2 m z.1.2) :=
    .base _ (outer (inner _ _ m) 4)
  have x (m : PVBits 2) : Aff (raw K) (fun z => PrivateVariables.dot 2 m z.1.1.2) :=
    .base _ (outer (outer (inner _ _ m) 2) 4)
  have v₁ := priv (true,false,false,false,())
  have v₂ := priv (false,true,false,false,())
  have v₃ := priv (false,false,true,false,())
  have v₄ := priv (false,false,false,true,())
  have x₁ := x (true,false,())
  have x₂ := x (false,true,())
  have y₁ := y (true,false,())
  have y₂ := y (false,true,())
  simp [PrivateVariables.dot] at v₁ v₂ v₃ v₄ x₁ x₂ y₁ y₂
  rcases hf with hf|hf <;> rcases hf with rfl|rfl|rfl|rfl <;>
    cases r <;> cases c <;> first | exact v₁ | exact v₂ | exact v₃ | exact v₄ | exact x₁ | exact x₂ | exact y₁ | exact y₂

/-- Unified endpoint for pure and shared last-output masks. -/
theorem peel_ready {Z : Type} [Nonempty Z] {k} (K : Family Z) {T : Family (Dom Z)}
    (p : Program k (raw K) T) (b : Pub Z → Bool) (offset : Z → Bool)
    (items : List (Bool × Signal Z))
    (focus : Aff T (fun z => PrivateVariables.target 4 b coeff z.1 z.2))
    (guard : Aff T (fun z => PrivateVariables.masked (true,offset) z.1))
    (allItems : ∀ j ∈ items, Aff T (fun z => PrivateVariables.masked j z.1)) :
    ∃ l, k = 6+l ∧ PrivateVariables.Program l K (items.map Prod.snd) := by
  apply PrivateVariables.peel_six K b coeff offset items coeff_surj
  let os := PrivateVariables.guardedOuts b coeff offset items
  have main : Program k (raw K) (fun f => f ∈ os) := by
    apply decode p
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact focus
    rcases List.mem_cons.mp hf with rfl|hf
    · exact guard
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    exact allItems j hj
  exact HardPair.program_bridge main (fun _ h => .signal h) os (fun _ h => h)

def chartBoth {Z : Type} (r c : Bool) (z : Dom Z) : Z × MatrixLower.Domain :=
  (z.1.1.1,matrixAt r c z)

theorem chartBoth_inputs {Z : Type} (K : Family Z) (r c : Bool) (f) (h : jointInputs K f) :
    Aff (raw K) (pull (chartBoth r c) f) := by
  rcases h with ⟨g,hg,rfl⟩ | ⟨g,hg,rfl⟩
  · exact chart_public hg
  · exact chart_free K r c g hg

theorem pulled {Z : Type} {T : Family (Z × MatrixLower.Domain)} {r c : Bool} {f} (h : T f) :
    Aff (image (chartBoth r c) T) (pull (chartBoth r c) f) :=
  .base _ ⟨f,h,rfl⟩

theorem peelMixed {Z : Type} [Nonempty Z] {k} (K : Family Z)
    (D : Bool → Bool → Bool) (r c : Bool) (items : List (Bool × Signal Z))
    (ext : ∃ o, (true,o) ∈ items)
    (p : Program k (jointInputs K) (obs D r c items)) :
    ∃ l, k = 6+l ∧ PrivateVariables.Program l K (items.map Prod.snd) := by
  obtain ⟨o,ho⟩ := ext
  let s := chartBoth (Z := Z) r c
  let T := image s (obs D r c items)
  have prog : Program k (raw K) T := programPull p s (chartBoth_inputs K r c)
  have act (a b : Bool) :
      Aff T (pull s (plus (port a b) (scale (D a b) (port r c)))) :=
    pulled (T := obs D r c items) (Or.inl ⟨a,b,rfl⟩)
  have out (j) (hj : j ∈ items) :
      Aff T (fun z => PrivateVariables.masked j z.1) := by
    have hi : Aff T (pull s (plus (fun z => j.2 z.1) (scale j.1 (port r c)))) :=
      pulled (T := obs D r c items) (Or.inr ⟨j,hj,rfl⟩)
    have he : pull s (plus (fun z => j.2 z.1) (scale j.1 (port r c))) =
        fun z => PrivateVariables.masked j z.1 := by
      funext z
      change xor (j.2 z.1.1.1) (j.1 && CopyTerminal.entry (MatrixLower.product (matrixAt r c z)) r c) = _
      rw [anchor]
      rfl
    exact he ▸ hi
  let b : Pub Z → Bool := fun u => (xor (D (!r) c) (D r (!c))) && q u
  apply peel_ready K prog b o items _ (out (true,o) ho) out
  have hi := Aff.add (act (!r) c) (act r (!c))
  have he : plus (pull s (plus (port (!r) c) (scale (D (!r) c) (port r c))))
                 (pull s (plus (port r (!c)) (scale (D r (!c)) (port r c)))) =
              fun z => PrivateVariables.target 4 b coeff z.1 z.2 := by
    funext z
    let C := MatrixLower.product (matrixAt r c z)
    change xor (xor (CopyTerminal.entry C (!r) c) (D (!r) c && CopyTerminal.entry C r c))
               (xor (CopyTerminal.entry C r (!c)) (D r (!c) && CopyTerminal.entry C r c)) =
           xor ((xor (D (!r) c) (D r (!c))) && q z.1) (PrivateVariables.dot 4 (coeff z.1) z.2)
    change xor (xor _ (_ && CopyTerminal.entry (MatrixLower.product (matrixAt r c z)) r c))
               (xor _ (_ && CopyTerminal.entry (MatrixLower.product (matrixAt r c z)) r c)) = _
    rw [anchor, ← cross r c z]
    cases D (!r) c <;> cases D r (!c) <;> cases q z.1 <;>
      simp [C]
  exact he ▸ hi

#print axioms peelMixed
end BeyondStrassen.CopyPeel
