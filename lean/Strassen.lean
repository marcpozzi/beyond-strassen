import Std

/-! Kernel-checked eight-input Strassen truth table and last-gate normal forms.
There is no external solver and no use of native_decide. -/
namespace BeyondStrassen.Matrix

structure M where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq, Repr

def dot (a b e g : Bool) : Bool := xor (a && e) (b && g)

def multiply (x y : M) : M :=
  ⟨dot x.a x.b y.a y.c, dot x.a x.b y.b y.d,
   dot x.c x.d y.a y.c, dot x.c x.d y.b y.d⟩

def zero : M := ⟨false,false,false,false⟩
def identity : M := ⟨true,false,false,true⟩
def e21 : M := ⟨false,false,true,false⟩

def trace (x : M) : Bool := xor x.a x.d
def det (x : M) : Bool := xor (x.a && x.d) (x.b && x.c)
def adj (x : M) : M := ⟨x.d, x.b, x.c, x.a⟩

-- Each call increments the counter and returns the paid Boolean product.
def paid (x y : Bool) : StateM Nat Bool := do
  modify (· + 1)
  return x && y

def strassen (x y : M) : StateM Nat M := do
  let p₁ ← paid (xor x.a x.d) (xor y.a y.d)
  let p₂ ← paid (xor x.c x.d) y.a
  let p₃ ← paid x.a (xor y.b y.d)
  let p₄ ← paid x.d (xor y.c y.a)
  let p₅ ← paid (xor x.a x.b) y.d
  let p₆ ← paid (xor x.c x.a) (xor y.a y.b)
  let p₇ ← paid (xor x.b x.d) (xor y.c y.d)
  return ⟨xor (xor p₁ p₄) (xor p₅ p₇), xor p₃ p₅,
          xor p₂ p₄, xor (xor p₁ p₂) (xor p₃ p₆)⟩

theorem strassen_correct (x y : M) : (strassen x y).run 0 = (multiply x y, 7) := by
  obtain ⟨a,b,c,d⟩ := x
  obtain ⟨e,f,g,h⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;> rfl

-- The six possible ordered independent rows. The theorem below checks this
-- search always finds a working pair, so completeness of this list is unneeded.
def units : List M :=
  [identity, ⟨false,true,true,false⟩, ⟨true,true,false,true⟩,
   ⟨true,false,true,true⟩, ⟨false,true,true,true⟩, ⟨true,true,true,false⟩]

def canonical (r : M) : M := if r = zero then zero else if det r then identity else e21

def normalize (r : M) : M × M :=
  let candidates := units.flatMap fun p => units.map fun q => (p,q)
  (candidates.find? fun v => decide (multiply (multiply v.1 r) v.2 = canonical r)).getD
    (identity,identity)

theorem two_sided_inverse (x : M) (hx : det x = true) :
    multiply x (adj x) = identity ∧ multiply (adj x) x = identity := by
  obtain ⟨a,b,c,d⟩ := x
  cases a <;> cases b <;> cases c <;> cases d <;> first | contradiction | decide

theorem normalize_spec (r : M) :
    let v := normalize r
    let z := multiply (multiply v.1 r) v.2
    det v.1 = true ∧ det v.2 = true ∧ z = canonical r ∧ trace z = false ∧ z.b = false := by
  obtain ⟨a,b,c,d⟩ := r
  cases a <;> cases b <;> cases c <;> cases d <;> decide

-- A single output coordinate of (AB)C=A(BC) uses eight Boolean parameters.
private theorem dot_assoc (a b c d e f g h : Bool) :
    dot (dot a b c e) (dot a b d f) g h =
    dot a b (dot c d g h) (dot e f g h) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;> rfl

theorem multiply_assoc (x y z : M) :
    multiply (multiply x y) z = multiply x (multiply y z) := by
  cases x; cases y; cases z
  simp only [multiply, dot_assoc]

theorem multiply_identity (x : M) : multiply x identity = x ∧ multiply identity x = x := by
  obtain ⟨a,b,c,d⟩ := x
  cases a <;> cases b <;> cases c <;> cases d <;> decide

-- This states exactly how to apply the free input changes so the normalized
-- circuit still computes the original target C=AB.
theorem transport_product (x y p q : M) (hp : det p = true) (hq : det q = true) :
    multiply p (multiply (multiply (multiply (adj p) x) (multiply y (adj q))) q)
      = multiply x y := by
  rw [← multiply_assoc p, ← multiply_assoc p, ← multiply_assoc p, (two_sided_inverse p hp).1,
      (multiply_identity x).2, multiply_assoc, multiply_assoc y, (two_sided_inverse q hq).2,
      (multiply_identity y).1]

#print axioms strassen_correct
#print axioms normalize_spec
#print axioms transport_product
end BeyondStrassen.Matrix
