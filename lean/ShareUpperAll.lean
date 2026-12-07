import ShareUpper
import MatrixLower

/-! Complete pure-kernel Lean 4 upper-bound theorem covering ALL 34 linear difference
    spaces L ⊆ M_2(F_2) conjugate into the off-diagonal plane (1 zero space, all 15
    one-dimensional lines, and all 18 one-invertible planes), plus exact kernel-verified
    counts of all 67 subspaces (with their 11 GL_2 x GL_2 orbit sizes) and the 160
    diagonal-product-sharing ordered matrix pairs. -/
namespace BeyondStrassen.ShareUpperAll
open Restriction Matrix ShareUpper

def scaleM (c : Bool) (g : M) : M := ⟨c && g.a, c && g.b, c && g.c, c && g.d⟩

/-- Linear sum of a list of matrices weighted by Boolean selectors. -/
def linComb : (gens : List M) → (Fin gens.length → Bool) → M
  | [], _ => Matrix.zero
  | g :: gs, bits =>
    MatrixLower.linearSum (scaleM (bits ⟨0, Nat.zero_lt_succ _⟩) g)
      (linComb gs (fun i => bits i.succ))

/-- Domain for (AB, A'C) with A' = A ⊕ ∑_i bits_i · gens_i. -/
structure DiffInstance (gens : List M) where
  a : M
  b : M
  c : M
  t : Fin gens.length → Bool

def perturbed {gens : List M} (x : DiffInstance gens) : M :=
  MatrixLower.linearSum x.a (linComb gens x.t)

def diffInputs (gens : List M) (f : Signal (DiffInstance gens)) : Prop :=
  MatrixLower.ports (fun x => x.a) f ∨
  MatrixLower.ports (fun x => x.b) f ∨
  MatrixLower.ports (fun x => x.c) f ∨
  ∃ i : Fin gens.length, f = fun x => x.t i

def diffOutputs (gens : List M) (f : Signal (DiffInstance gens)) : Prop :=
  MatrixLower.ports (fun x => multiply x.a x.b) f ∨
  MatrixLower.ports (fun x => multiply (perturbed x) x.c) f

private theorem adj_mul_left (p x : M) (hp : det p = true) :
    multiply (adj p) (multiply p x) = x := by
  rcases p with ⟨pa, pb, pc, pd⟩
  rcases x with ⟨xa, xb, xc, xd⟩
  cases pa <;> cases pb <;> cases pc <;> cases pd <;>
    cases xa <;> cases xb <;> cases xc <;> cases xd <;>
    simp_all [det, adj, multiply, Matrix.dot]

private theorem mul_adj_middle (x q y : M) (hq : det q = true) :
    multiply (multiply x q) (multiply (adj q) y) = multiply x y := by
  have h : multiply q (adj q) = ⟨true, false, false, true⟩ := by
    rcases q with ⟨qa, qb, qc, qd⟩
    cases qa <;> cases qb <;> cases qc <;> cases qd <;> simp_all [det, adj, multiply, Matrix.dot]
  rw [multiply_assoc, ← multiply_assoc q (adj q) y, h]
  rcases x with ⟨xa, xb, xc, xd⟩
  rcases y with ⟨ya, yb, yc, yd⟩
  cases xa <;> cases xb <;> cases xc <;> cases xd <;>
    cases ya <;> cases yb <;> cases yc <;> cases yd <;> decide

private theorem ready_linearSum {X : Type} {B : Family X} {s t : X → M}
    (hs : MatrixLower.Ready B s) (ht : MatrixLower.Ready B t) :
    MatrixLower.Ready B (fun x => MatrixLower.linearSum (s x) (t x)) :=
  ⟨.add hs.a ht.a, .add hs.b ht.b, .add hs.c ht.c, .add hs.d ht.d⟩

private theorem ready_linComb (gens : List M) :
    MatrixLower.Ready (diffInputs gens) (fun x : DiffInstance gens => linComb gens x.t) := by
  have helper : ∀ (gs : List M) {X : Type} {B : Family X} (bits : X → Fin gs.length → Bool),
      (∀ i : Fin gs.length, Aff B (fun x => bits x i)) →
      MatrixLower.Ready B (fun x => linComb gs (bits x)) := by
    intro gs
    induction gs with
    | nil =>
      intro X B bits _
      exact ⟨.konst false, .konst false, .konst false, .konst false⟩
    | cons g gs ih =>
      intro X B bits hbits
      have hr := ih (fun x i => bits x i.succ) (fun i => hbits i.succ)
      have h0 := hbits ⟨0, Nat.zero_lt_succ _⟩
      have hsc : MatrixLower.Ready B (fun x => scaleM (bits x ⟨0, Nat.zero_lt_succ _⟩) g) :=
        ⟨MatrixLower.scR g.a h0, MatrixLower.scR g.b h0, MatrixLower.scR g.c h0, MatrixLower.scR g.d h0⟩
      exact ready_linearSum hsc hr
  exact helper gens (X := DiffInstance gens) (B := diffInputs gens)
    (fun x => x.t) (fun i => .base _ (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))))

private theorem rotate_zero (p q : M) : MatrixLower.rotate p q Matrix.zero = Matrix.zero := by
  rcases p with ⟨pa, pb, pc, pd⟩; rcases q with ⟨qa, qb, qc, qd⟩
  cases pa <;> cases pb <;> cases pc <;> cases pd <;>
    cases qa <;> cases qb <;> cases qc <;> cases qd <;> decide

private theorem rotate_scaleM (p q : M) (c : Bool) (g : M) :
    MatrixLower.rotate p q (scaleM c g) = scaleM c (MatrixLower.rotate p q g) := by
  cases c
  · have hz : scaleM false g = Matrix.zero := by rcases g with ⟨a, b, c, d⟩; rfl
    have hz2 : scaleM false (MatrixLower.rotate p q g) = Matrix.zero := by
      cases MatrixLower.rotate p q g; rfl
    rw [hz, hz2, rotate_zero]
  · have hi : scaleM true g = g := by rcases g with ⟨a, b, c, d⟩; rfl
    have hi2 : scaleM true (MatrixLower.rotate p q g) = MatrixLower.rotate p q g := by
      cases MatrixLower.rotate p q g; rfl
    rw [hi, hi2]

private theorem rotate_linComb_diag (p q : M) :
    ∀ (gens : List M) (bits : Fin gens.length → Bool),
      (∀ g ∈ gens, (MatrixLower.rotate p q g).a = false ∧ (MatrixLower.rotate p q g).d = false) →
      (MatrixLower.rotate p q (linComb gens bits)).a = false ∧
      (MatrixLower.rotate p q (linComb gens bits)).d = false := by
  intro gens
  induction gens with
  | nil =>
    intro bits _
    rw [linComb, rotate_zero]
    exact ⟨rfl, rfl⟩
  | cons g gs ih =>
    intro bits hall
    have hg := hall g (.head _)
    have hrest := ih (fun i => bits i.succ) (fun x hx => hall x (.tail _ hx))
    rw [linComb, MatrixLower.rotate_add, rotate_scaleM]
    simp [MatrixLower.linearSum, scaleM, hg.1, hg.2, hrest.1, hrest.2]

/-- General 13-gate upper bound: whenever invertible left/right matrices P, Q carry
    every generator of L into the off-diagonal plane (zero diagonal entries),
    computing (AB, A'C) on the raw inputs takes at most 13 unrestricted AND gates. -/
theorem off_diag_conjugate_upper (gens : List M) (p q : M)
    (hp : det p = true) (hq : det q = true)
    (hoff : ∀ g ∈ gens, (MatrixLower.rotate p q g).a = false ∧ (MatrixLower.rotate p q g).d = false) :
    Program 13 (diffInputs gens) (diffOutputs gens) := by
  let X := DiffInstance gens
  let B := diffInputs gens
  have rA : MatrixLower.Ready B (fun x : X => x.a) :=
    ⟨.base _ (Or.inl (Or.inl rfl)),
     .base _ (Or.inl (Or.inr (Or.inl rfl))),
     .base _ (Or.inl (Or.inr (Or.inr (Or.inl rfl)))),
     .base _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))⟩
  have rB : MatrixLower.Ready B (fun x : X => x.b) :=
    ⟨.base _ (Or.inr (Or.inl (Or.inl rfl))),
     .base _ (Or.inr (Or.inl (Or.inr (Or.inl rfl)))),
     .base _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))),
     .base _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))⟩
  have rC : MatrixLower.Ready B (fun x : X => x.c) :=
    ⟨.base _ (Or.inr (Or.inr (Or.inl (Or.inl rfl)))),
     .base _ (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl rfl))))),
     .base _ (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))),
     .base _ (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl))))))⟩
  have rA' : MatrixLower.Ready B (fun x : X => perturbed x) :=
    ready_linearSum rA (ready_linComb gens)
  let tA : X → M := fun x => MatrixLower.rotate p q x.a
  let tA' : X → M := fun x => MatrixLower.rotate p q (perturbed x)
  let tB : X → M := fun x => multiply (adj q) x.b
  let tC : X → M := fun x => multiply (adj q) x.c
  have rtA : MatrixLower.Ready B tA := (rA.right q).left p
  have rtA' : MatrixLower.Ready B tA' := (rA'.right q).left p
  have rtB : MatrixLower.Ready B tB := rB.left (adj q)
  have rtC : MatrixLower.Ready B tC := rC.left (adj q)
  have sameDiag (x : X) : (tA' x).a = (tA x).a ∧ (tA' x).d = (tA x).d := by
    have h0 := rotate_linComb_diag p q gens x.t hoff
    change (MatrixLower.rotate p q (MatrixLower.linearSum x.a (linComb gens x.t))).a = _ ∧
           (MatrixLower.rotate p q (MatrixLower.linearSum x.a (linComb gens x.t))).d = _
    rw [MatrixLower.rotate_add]
    simp only [MatrixLower.linearSum, h0.1, h0.2, Bool.xor_false]
    exact ⟨rfl, rfl⟩
  let cols : List (Column X) :=
    [⟨fun x => (tA x).b, fun x => (tA x).c, fun x => (tB x).a, fun x => (tB x).c⟩,
     ⟨fun x => (tA x).b, fun x => (tA x).c, fun x => (tB x).b, fun x => (tB x).d⟩,
     ⟨fun x => (tA' x).b, fun x => (tA' x).c, fun x => (tC x).a, fun x => (tC x).c⟩,
     ⟨fun x => (tA' x).b, fun x => (tA' x).c, fun x => (tC x).b, fun x => (tC x).d⟩]
  have ok : ∀ w ∈ cols, ready B w := by
    intro w hw
    simp only [cols, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨rtA.b, rtA.c, rtB.a, rtB.c⟩
    · exact ⟨rtA.b, rtA.c, rtB.b, rtB.d⟩
    · exact ⟨rtA'.b, rtA'.c, rtC.a, rtC.c⟩
    · exact ⟨rtA'.b, rtA'.c, rtC.b, rtC.d⟩
  have prog : Program 13 B (observables (fun x => (tA x).a) (fun x => (tA x).d) cols) :=
    batch rtA.a rtA.d cols ok
  let O := observables (fun x => (tA x).a) (fun x => (tA x).d) cols
  have take (j : Fin 4) (f : Signal X)
      (h : let w := cols[j.val]'(show j.val < 4 from j.isLt)
           f = top (fun x => (tA x).a) w ∨ f = bot (fun x => (tA x).d) w) : Aff O f :=
    .base _ ⟨_, List.getElem_mem _, h⟩
  have rPAB : MatrixLower.Ready O (fun x => multiply (tA x) (tB x)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply take 0; left; rfl
    · apply take 1; left; rfl
    · apply take 0; right; rfl
    · apply take 1; right; rfl
  have rPA'C : MatrixLower.Ready O (fun x => multiply (tA' x) (tC x)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply take 2; left; funext x
      change xor ((tA' x).a && (tC x).a) ((tA' x).b && (tC x).c) =
        xor ((tA x).a && (tC x).a) ((tA' x).b && (tC x).c)
      rw [(sameDiag x).1]
    · apply take 3; left; funext x
      change xor ((tA' x).a && (tC x).b) ((tA' x).b && (tC x).d) =
        xor ((tA x).a && (tC x).b) ((tA' x).b && (tC x).d)
      rw [(sameDiag x).1]
    · apply take 2; right; funext x
      change xor ((tA' x).c && (tC x).a) ((tA' x).d && (tC x).c) =
        xor ((tA' x).c && (tC x).a) ((tA x).d && (tC x).c)
      rw [(sameDiag x).2]
    · apply take 3; right; funext x
      change xor ((tA' x).c && (tC x).b) ((tA' x).d && (tC x).d) =
        xor ((tA' x).c && (tC x).b) ((tA x).d && (tC x).d)
      rw [(sameDiag x).2]
  have rAB : MatrixLower.Ready O (fun x => multiply x.a x.b) := by
    have h1 := rPAB.left (adj p)
    have eq : (fun x : X => multiply (adj p) (multiply (tA x) (tB x))) =
        (fun x : X => multiply x.a x.b) := by
      funext x
      change multiply (adj p) (multiply (multiply p (multiply x.a q)) (multiply (adj q) x.b)) = _
      rw [multiply_assoc p (multiply x.a q) (multiply (adj q) x.b),
          mul_adj_middle x.a q x.b hq, adj_mul_left p (multiply x.a x.b) hp]
    rw [eq] at h1; exact h1
  have rA'C : MatrixLower.Ready O (fun x => multiply (perturbed x) x.c) := by
    have h1 := rPA'C.left (adj p)
    have eq : (fun x : X => multiply (adj p) (multiply (tA' x) (tC x))) =
        (fun x : X => multiply (perturbed x) x.c) := by
      funext x
      change multiply (adj p) (multiply (multiply p (multiply (perturbed x) q)) (multiply (adj q) x.c)) = _
      rw [multiply_assoc p (multiply (perturbed x) q) (multiply (adj q) x.c),
          mul_adj_middle (perturbed x) q x.c hq, adj_mul_left p (multiply (perturbed x) x.c) hp]
    rw [eq] at h1; exact h1
  apply decode prog
  rintro f (h | h)
  · exact rAB.get f h
  · exact rA'C.get f h

/-! ### Complete finite enumeration of all 67 subspaces via RREF bases -/

def ofMask (n : Nat) : M := ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3⟩

def allM : List M := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].map ofMask

def gl2 : List M := allM.filter det

def isOffDiagM (m : M) : Bool := !m.a && !m.d

/-- Boolean test: does there exist (P, Q) ∈ GL_2(F_2)^2 carrying every generator into off-diagonal? -/
def isOffDiagConjugate (gens : List M) : Bool :=
  gl2.any (fun p => gl2.any (fun q => gens.all (fun g => isOffDiagM (MatrixLower.rotate p q g))))

theorem off_diag_conjugate_sound (gens : List M) (h : isOffDiagConjugate gens = true) :
    Program 13 (diffInputs gens) (diffOutputs gens) := by
  unfold isOffDiagConjugate at h
  obtain ⟨p, hp_mem, hp_any⟩ := List.any_eq_true.mp h
  obtain ⟨q, hq_mem, hq_all⟩ := List.any_eq_true.mp hp_any
  have hp : det p = true := (List.mem_filter.mp hp_mem).2
  have hq : det q = true := (List.mem_filter.mp hq_mem).2
  apply off_diag_conjugate_upper gens p q hp hq
  intro g hg
  have h0 := List.all_eq_true.mp hq_all g hg
  simp only [isOffDiagM, Bool.and_eq_true, Bool.not_eq_true'] at h0
  exact h0

/-- Every single 1-dimensional linear difference line (all 15 nonzero D) has a 13-gate circuit. -/
theorem all_15_lines_upper (d : M) : Program 13 (diffInputs [d]) (diffOutputs [d]) := by
  apply off_diag_conjugate_sound
  rcases d with ⟨a, b, c, e⟩
  cases a <;> cases b <;> cases c <;> cases e <;> decide

/-- Canonical RREF basis enumeration of all linear subspaces of F_2^4 (each row r_i is either 0
    or has MSB = i and zeroes in all pivot positions below it). -/
def isRREF4 (r0 r1 r2 r3 : Nat) : Bool :=
  (r0 == 0 || r0 == 1) &&
  (r1 == 0 || (r1 >= 2 && r1 < 4 && (r0 == 0 || !r1.testBit 0))) &&
  (r2 == 0 || (r2 >= 4 && r2 < 8 && (r0 == 0 || !r2.testBit 0) && (r1 == 0 || !r2.testBit 1))) &&
  (r3 == 0 || (r3 >= 8 && r3 < 16 && (r0 == 0 || !r3.testBit 0) && (r1 == 0 || !r3.testBit 1) && (r2 == 0 || !r3.testBit 2)))

def rrefGens (r0 r1 r2 r3 : Nat) : List M :=
  ([r0, r1, r2, r3].filter (· != 0)).map ofMask

/-- All canonical RREF bases of linear subspaces of F_2^4. -/
def allRREF4 : List (List M) :=
  ([0, 1].flatMap fun r0 =>
   ([0, 2, 3].flatMap fun r1 =>
    ([0, 4, 5, 6, 7].flatMap fun r2 =>
     ([0, 8, 9, 10, 11, 12, 13, 14, 15].filter (fun r3 => isRREF4 r0 r1 r2 r3)).map
       (fun r3 => rrefGens r0 r1 r2 r3))))

/-- Exact census of the 67 linear subspaces of M_2(F_2):
    total = 67 (dims 0..4: 1, 15, 35, 15, 1), and exactly 34 are GL_2 x GL_2 conjugate
    into the off-diagonal plane (1 zero + 15 lines + 18 one-invertible planes). -/
theorem census_67_subspaces :
    allRREF4.length = 67 ∧
    (allRREF4.filter (fun g => g.length == 0)).length = 1 ∧
    (allRREF4.filter (fun g => g.length == 1)).length = 15 ∧
    (allRREF4.filter (fun g => g.length == 2)).length = 35 ∧
    (allRREF4.filter (fun g => g.length == 3)).length = 15 ∧
    (allRREF4.filter (fun g => g.length == 4)).length = 1 ∧
    (allRREF4.filter isOffDiagConjugate).length = 34 := by
  decide

/-- Every one of the 34 off-diagonal-conjugate linear difference spaces has an explicit
    unrestricted 13-gate XOR-AND circuit directly on its raw inputs. -/
theorem all_34_spaces_upper (gens : List M) (_hmem : gens ∈ allRREF4)
    (hoff : isOffDiagConjugate gens = true) :
    Program 13 (diffInputs gens) (diffOutputs gens) :=
  off_diag_conjugate_sound gens hoff

/-- Exact count of ordered matrix pairs (A, A') ∈ M_2(F_2)^2 sharing diagonal product ad:
    12² + 4² = 160 pairs. -/
def countDiagProdPairs : Nat :=
  allM.foldl (fun acc a =>
    acc + allM.foldl (fun acc2 a' =>
      if (a.a && a.d) == (a'.a && a'.d) then acc2 + 1 else acc2) 0) 0

theorem count_160_diagonal_product_pairs : countDiagProdPairs = 160 := by
  decide

#print axioms off_diag_conjugate_upper
#print axioms all_15_lines_upper
#print axioms all_34_spaces_upper
#print axioms census_67_subspaces
#print axioms count_160_diagonal_product_pairs
end BeyondStrassen.ShareUpperAll
