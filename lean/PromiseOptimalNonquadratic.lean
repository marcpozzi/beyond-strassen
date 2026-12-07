import PrivateVariablesAffineSpan
import QuadraticPairPromise

/-! An optimal scalar prefix can have genuinely nonquadratic intermediate
wires on an A-only promise. The checked obstruction uses an eight-point
subcube lying entirely in the promise, so it excludes every quadratic
completion, not just a selected class of multiples of the promise.

This refutes the all-intermediate-wires-quadratic rigidity assertion on
promises. It does not refute simultaneous flattening of the space of
quadratic readouts, and proves no two-output lower bound. -/

namespace BeyondStrassen.PromiseOptimalNonquadratic
abbrev X := BitVec 6
abbrev Signal := X → Bool
def bit (i : Fin 6) : Signal := fun x => x.getLsbD i.val
def add (f g : Signal) : Signal := fun x => xor (f x) (g x)
def prod (f g : Signal) : Signal := fun x => f x && g x

-- Coordinates are A0,A1,A2,B0,B1,B2.
def promise : Signal := prod (bit 0) (bit 1)
def w : Signal := prod (bit 0) (bit 3)
def h : Signal := prod (add (add w (bit 4)) (bit 5)) (bit 2)
def h' : Signal := prod (add w (bit 4)) (add (bit 1) (bit 2))
def q : Signal := add (add w (prod (bit 1) (bit 4))) (prod (bit 2) (bit 5))
def readout : Signal := add (add w h) h'

theorem cancellation : ∀ x : X,
    readout x = xor (q x) (promise x && bit 3 x) := by decide

theorem correct_on_promise (x : X) (hx : promise x = false) :
    readout x = q x := by rw [cancellation, hx]; simp

def inputs6 : Restriction.Family X := fun f => ∃ i : Fin 6, f = bit i
abbrev D := Restriction.ZeroProduct (bit 0) (bit 1)
def restrictedInputs : Restriction.Family D := Restriction.image Subtype.val inputs6
def onPromise (f : Signal) : D → Bool := Restriction.pull Subtype.val f

/-- The displayed interacting construction is an actual three-gate
unrestricted program on the whole first-product zero set. -/
theorem circuit_three : Restriction.Program 3 restrictedInputs
    (fun f => f = onPromise q) := by
  have hb (i : Fin 6) : Restriction.Aff restrictedInputs (onPromise (bit i)) :=
    .base _ ⟨bit i,⟨i,rfl⟩,rfl⟩
  apply Restriction.Program.gate (hb 0) (hb 3)
  have hw : Restriction.Aff
      (Restriction.addWire restrictedInputs (onPromise w)) (onPromise w) :=
    .base _ (Or.inr rfl)
  apply Restriction.Program.gate
    (.add (.add hw (Restriction.weaken (hb 4))) (Restriction.weaken (hb 5)))
    (Restriction.weaken (hb 2))
  apply Restriction.Program.gate
    (Restriction.weaken (.add hw (Restriction.weaken (hb 4))))
    (Restriction.weaken (Restriction.weaken (.add (hb 1) (hb 2))))
  apply Restriction.Program.done
  rintro f rfl
  have he : onPromise q = Restriction.plus
      (Restriction.plus (onPromise w) (onPromise h)) (onPromise h') := by
    funext x
    exact (correct_on_promise x.val x.property).symm
  rw [he]
  exact .add
    (.add (.base _ (Or.inl (Or.inl (Or.inr rfl))))
      (.base _ (Or.inl (Or.inr rfl))))
    (.base _ (Or.inr rfl))

theorem full_rank_polar : ∀ x : X,
    (∀ y : X, xor (xor (q (x ^^^ y)) (q x)) (q y) = false) → x = 0 := by
  decide

/-- The usual Boolean polynomials of degree at most two: constants,
coordinates, coordinate products, and arbitrary finite XOR sums. -/
inductive Quadratic : Signal → Prop where
  | const (b : Bool) : Quadratic (fun _ => b)
  | linear (i : Fin 6) : Quadratic (bit i)
  | monomial (i j : Fin 6) : Quadratic (prod (bit i) (bit j))
  | sum {f g} : Quadratic f → Quadratic g → Quadratic (add f g)

-- This is the subcube A1=B1=B2=0, with A0,A2,B0 unrestricted.
def cube : List X := [0,1,4,5,8,9,12,13]
def parity (f : Signal) : Bool :=
  xor (xor (xor (f 0) (f 1)) (xor (f 4) (f 5)))
    (xor (xor (f 8) (f 9)) (xor (f 12) (f 13)))

private theorem bx_comm (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> rfl
local instance : Std.Associative (fun a b : Bool => a != b) := ⟨Bool.bne_assoc⟩
local instance : Std.Commutative (fun a b : Bool => a != b) := ⟨bx_comm⟩

theorem parity_add (f g : Signal) : parity (add f g) = xor (parity f) (parity g) := by
  simp only [parity, add, Bool.xor]
  ac_rfl

theorem quadratic_parity {f : Signal} (hf : Quadratic f) : parity f = false := by
  induction hf with
  | const b => cases b <;> rfl
  | linear i => exact (by decide : ∀ i : Fin 6, parity (bit i) = false) i
  | monomial i j =>
    exact (by decide : ∀ i j : Fin 6, parity (prod (bit i) (bit j)) = false) i j
  | sum _ _ ihf ihg => rw [parity_add, ihf, ihg]; rfl

theorem cube_in_promise : ∀ x ∈ cube, promise x = false := by decide
theorem h_parity : parity h = true := by decide
theorem h'_parity : parity h' = true := by decide

theorem parity_congr_on_promise {f g : Signal}
    (eqn : ∀ x, promise x = false → f x = g x) : parity f = parity g := by
  unfold parity
  have he (x : X) (hx : x ∈ cube) : f x = g x := eqn x (cube_in_promise x hx)
  rw [he 0 (by decide), he 1 (by decide), he 4 (by decide), he 5 (by decide),
    he 8 (by decide), he 9 (by decide), he 12 (by decide), he 13 (by decide)]

theorem h_has_no_quadratic_completion :
    ¬ ∃ f : Signal, Quadratic f ∧ ∀ x, promise x = false → f x = h x := by
  rintro ⟨f,hf,he⟩
  have hp := parity_congr_on_promise he
  rw [quadratic_parity hf, h_parity] at hp
  cases hp

theorem h'_has_no_quadratic_completion :
    ¬ ∃ f : Signal, Quadratic f ∧ ∀ x, promise x = false → f x = h' x := by
  rintro ⟨f,hf,he⟩
  have hp := parity_congr_on_promise he
  rw [quadratic_parity hf, h'_parity] at hp
  cases hp

-- Nevertheless the quadratic readout h+h' has a depth-one completion.
theorem weak_readout_flattening : ∀ x : X, promise x = false →
    xor (h x) (h' x) = xor (bit 1 x && bit 4 x) (bit 2 x && bit 5 x) := by
  decide

open PrivateVariables
def normal0 (n : Nat) : Bits (n+2) := (true,false,zero n)
def normal1 (n : Nat) : Bits (n+2) := (false,true,zero n)
def Public (n : Nat) :=
  {a : Bits (n+2) // dot (n+2) (normal0 n) a = false ∨
    dot (n+2) (normal1 n) a = false}
def coefficient (n : Nat) (a : Public n) : Bits (n+2) := a.val
def allPublic {n : Nat} : (Public n → Bool) → Prop := fun _ => True

theorem full_coefficient_span (n : Nat) : FullAffineSpan (n+2) (coefficient n) := by
  apply fullAffineSpan_union_hyperplanes
  simp [normal0, normal1]

/-- Scalar dot products still need every private-variable gate on this
promise, even if arbitrary functions of all public variables are free. -/
theorem scalar_lower_bound (n k : Nat)
    (p : Program k (Mixed (n+2) (allPublic (n:=n)))
      (pair (n+2) (fun _ : Public n => false) (coefficient n) (fun _ => false))) :
    n+2 ≤ k := by
  obtain ⟨r,hr,_⟩ := eliminate_private_of_fullAffineSpan k (n+2)
    allPublic (fun _ : Public n => false) (fun _ => false) (coefficient n)
    (full_coefficient_span n) p
  omega

#print axioms correct_on_promise
#print axioms circuit_three
#print axioms full_rank_polar
#print axioms h_has_no_quadratic_completion
#print axioms h'_has_no_quadratic_completion
#print axioms scalar_lower_bound
end BeyondStrassen.PromiseOptimalNonquadratic
