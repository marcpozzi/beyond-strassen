import O07ColCheck
import SingleColOracleLower
import SharedRowColBatchLower

/-! Pure-kernel Lean 4 lower bound for the `O07` (`𝔽₄`) linear difference space
    `L = span(I, C)` (`C = [[0, 1], [1, 1]]`), proving exact unrestricted multiplicative
    complexity `8` for `(A x, A' y)` across both spaces in the `O07` orbit.

    Zero `sorry`, zero `native_decide`, standard axioms only. -/
namespace BeyondStrassen.O07ColLower

open BeyondStrassen.SharedTraceColCert
open BeyondStrassen.SharedTraceColCheck
open BeyondStrassen.PolarOracleEngine
open BeyondStrassen.O07ColCert
open BeyondStrassen.O07ColCheck
open BeyondStrassen.SingleColOracleLower
open BeyondStrassen.SharedRowColBatchLower
open BeyondStrassen.Restriction
open BeyondStrassen
open PrivateVariables

/-! ### 1. Target Function `o07F` and Polar Form Verification -/

/-- The 4 outputs of `(A x, A' y)` for `O07` (`A' = A ⊕ α I ⊕ β C`),
    on 10 bits `(a, b, c, d, α, β, x0, x1, y0, y1)`. -/
def o07F : Fin 4 → Signal (Vec 10)
  | ⟨0, _⟩ => fun z => xor (z 0 && z 6) (z 1 && z 7)
  | ⟨1, _⟩ => fun z => xor (z 2 && z 6) (z 3 && z 7)
  | ⟨2, _⟩ => fun z => xor (xor (z 0) (z 4) && z 8) (xor (z 1) (z 5) && z 9)
  | ⟨3, _⟩ => fun z => xor (xor (z 2) (z 5) && z 8) (xor (xor (z 3) (z 4)) (z 5) && z 9)

theorem o07Pol_wf : Pol4WF 10 o07Pol :=
  checkPol4WF_sound 10 o07Pol rfl

private theorem o07_bilin_2 (a1 b1 a2 b2 c1 d1 c2 d2 : Bool) :
    xor (xor (xor (xor a1 a2 && xor b1 b2) (xor c1 c2 && xor d1 d2))
             (xor (a1 && b1) (c1 && d1)))
        (xor (a2 && b2) (c2 && d2)) =
    xor (xor (a1 && b2) (b1 && a2)) (xor (c1 && d2) (d1 && c2)) := by
  have h : ∀ p1 q1 p2 q2 r1 s1 r2 s2 : Bool,
      xor (xor (xor (xor p1 p2 && xor q1 q2) (xor r1 r2 && xor s1 s2))
               (xor (p1 && q1) (r1 && s1)))
          (xor (p2 && q2) (r2 && s2)) =
      xor (xor (p1 && q2) (q1 && p2)) (xor (r1 && s2) (s1 && r2)) := by decide
  exact h a1 b1 a2 b2 c1 d1 c2 d2

theorem o07F_hasPolar4 : HasPolar4 10 o07Pol o07F := by
  intro b x y
  rcases b with ⟨bv, hbv⟩
  have hfin : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
  have hd : ∀ (r : Nat) (z : Vec 10),
      dotVec 10 r z =
      xor (b0 r && z 0) (xor (b1 r && z 1) (xor (b2 r && z 2) (xor (b3 r && z 3)
        (xor (b4 r && z 4) (xor (b5 r && z 5) (xor (b6 r && z 6) (xor (b7 r && z 7)
          (xor (b8 r && z 8) (b9 r && z 9))))))))) := fun r z => by
    unfold dotVec; rw [hfin]
    simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]
    rfl
  match bv with
  | 0 =>
    change xor (xor (o07F 0 (xorVec x y)) (o07F 0 x)) (xor (o07F 0 y) (o07F 0 (zeroVec 10))) =
      polEval 10 o07Pol 1 x y
    simp only [o07F, xorVec, zeroVec, Bool.false_and, Bool.xor_false,
      polEval, o07Pol, b0, b1, b2, b3, Bool.true_and, Bool.false_xor,
      matEval, matEvalAux, hd, b4, b5, b6, b7, b8, b9,
      Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte, Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true,
      Nat.reduceBEq, Bool.and_false]
    change xor (xor (xor (xor (x 0) (y 0) && xor (x 6) (y 6)) (xor (x 1) (y 1) && xor (x 7) (y 7)))
                    (xor (x 0 && x 6) (x 1 && x 7)))
               (xor (y 0 && y 6) (y 1 && y 7)) =
      xor (xor (xor (x 0 && y 6) (x 1 && y 7)) (x 6 && y 0)) (x 7 && y 1)
    rw [o07_bilin_2 (x 0) (x 6) (y 0) (y 6) (x 1) (x 7) (y 1) (y 7)]
    have h4 : ∀ p q r s : Bool, xor (xor p q) (xor r s) = xor (xor (xor p r) q) s := by decide
    exact h4 _ _ _ _
  | 1 =>
    change xor (xor (o07F 1 (xorVec x y)) (o07F 1 x)) (xor (o07F 1 y) (o07F 1 (zeroVec 10))) =
      polEval 10 o07Pol 2 x y
    simp only [o07F, xorVec, zeroVec, Bool.false_and, Bool.xor_false,
      polEval, o07Pol, b0, b1, b2, b3, Bool.true_and, Bool.false_xor,
      matEval, matEvalAux, hd, b4, b5, b6, b7, b8, b9,
      Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte, Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true,
      Nat.reduceBEq, Bool.and_false]
    change xor (xor (xor (xor (x 2) (y 2) && xor (x 6) (y 6)) (xor (x 3) (y 3) && xor (x 7) (y 7)))
                    (xor (x 2 && x 6) (x 3 && x 7)))
               (xor (y 2 && y 6) (y 3 && y 7)) =
      xor (xor (xor (x 2 && y 6) (x 3 && y 7)) (x 6 && y 2)) (x 7 && y 3)
    rw [o07_bilin_2 (x 2) (x 6) (y 2) (y 6) (x 3) (x 7) (y 3) (y 7)]
    have h4 : ∀ p q r s : Bool, xor (xor p q) (xor r s) = xor (xor (xor p r) q) s := by decide
    exact h4 _ _ _ _
  | 2 =>
    change xor (xor (o07F 2 (xorVec x y)) (o07F 2 x)) (xor (o07F 2 y) (o07F 2 (zeroVec 10))) =
      polEval 10 o07Pol 4 x y
    simp only [o07F, xorVec, zeroVec, Bool.false_and, Bool.xor_false,
      polEval, o07Pol, b0, b1, b2, b3, Bool.true_and, Bool.false_xor,
      matEval, matEvalAux, hd, b4, b5, b6, b7, b8, b9,
      Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte, Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true,
      Nat.reduceBEq, Bool.and_false]
    change xor (xor (xor (xor (xor (x 0) (y 0)) (xor (x 4) (y 4)) && xor (x 8) (y 8))
                         (xor (xor (x 1) (y 1)) (xor (x 5) (y 5)) && xor (x 9) (y 9)))
                    (xor (xor (x 0) (x 4) && x 8) (xor (x 1) (x 5) && x 9)))
               (xor (xor (y 0) (y 4) && y 8) (xor (y 1) (y 5) && y 9)) =
      xor (xor (xor (xor (xor (x 0 && y 8) (x 1 && y 9)) (x 4 && y 8)) (x 5 && y 9))
               (x 8 && xor (y 0) (y 4))) (x 9 && xor (y 1) (y 5))
    have hxa : xor (xor (x 0) (y 0)) (xor (x 4) (y 4)) = xor (xor (x 0) (x 4)) (xor (y 0) (y 4)) := by
      cases x 0 <;> cases y 0 <;> cases x 4 <;> cases y 4 <;> rfl
    have hxb : xor (xor (x 1) (y 1)) (xor (x 5) (y 5)) = xor (xor (x 1) (x 5)) (xor (y 1) (y 5)) := by
      cases x 1 <;> cases y 1 <;> cases x 5 <;> cases y 5 <;> rfl
    rw [hxa, hxb, o07_bilin_2 (xor (x 0) (x 4)) (x 8) (xor (y 0) (y 4)) (y 8)
                              (xor (x 1) (x 5)) (x 9) (xor (y 1) (y 5)) (y 9)]
    have hmain : ∀ x0 x1 x4 x5 x8 x9 y0 y1 y4 y5 y8 y9 : Bool,
        xor (xor (xor x0 x4 && y8) (x8 && xor y0 y4)) (xor (xor x1 x5 && y9) (x9 && xor y1 y5)) =
        xor (xor (xor (xor (xor (x0 && y8) (x1 && y9)) (x4 && y8)) (x5 && y9))
                 (x8 && xor y0 y4)) (x9 && xor y1 y5) := by
      have h1 : ∀ a b u : Bool, (xor a b && u) = xor (a && u) (b && u) := by decide
      have h6 : ∀ p1 p2 p3 p4 p5 p6 : Bool,
          xor (xor (xor p1 p3) p5) (xor (xor p2 p4) p6) =
          xor (xor (xor (xor (xor p1 p2) p3) p4) p5) p6 := by decide
      intro x0 x1 x4 x5 x8 x9 y0 y1 y4 y5 y8 y9
      rw [h1 x0 x4 y8, h1 x1 x5 y9]
      exact h6 _ _ _ _ _ _
    exact hmain (x 0) (x 1) (x 4) (x 5) (x 8) (x 9) (y 0) (y 1) (y 4) (y 5) (y 8) (y 9)
  | 3 =>
    change xor (xor (o07F 3 (xorVec x y)) (o07F 3 x)) (xor (o07F 3 y) (o07F 3 (zeroVec 10))) =
      polEval 10 o07Pol 8 x y
    simp only [o07F, xorVec, zeroVec, Bool.false_and, Bool.xor_false,
      polEval, o07Pol, b0, b1, b2, b3, Bool.true_and, Bool.false_xor,
      matEval, matEvalAux, hd, b4, b5, b6, b7, b8, b9,
      Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte, Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true,
      Nat.reduceBEq, Bool.and_false]
    change xor (xor (xor (xor (xor (x 2) (y 2)) (xor (x 5) (y 5)) && xor (x 8) (y 8))
                         (xor (xor (xor (x 3) (y 3)) (xor (x 4) (y 4))) (xor (x 5) (y 5)) && xor (x 9) (y 9)))
                    (xor (xor (x 2) (x 5) && x 8) (xor (xor (x 3) (x 4)) (x 5) && x 9)))
               (xor (xor (y 2) (y 5) && y 8) (xor (xor (y 3) (y 4)) (y 5) && y 9)) =
      xor (xor (xor (xor (xor (x 2 && y 8) (x 3 && y 9)) (x 4 && y 9))
               (x 5 && xor (y 8) (y 9))) (x 8 && xor (y 2) (y 5))) (x 9 && xor (y 3) (xor (y 4) (y 5)))
    have hxc : xor (xor (x 2) (y 2)) (xor (x 5) (y 5)) = xor (xor (x 2) (x 5)) (xor (y 2) (y 5)) := by
      cases x 2 <;> cases y 2 <;> cases x 5 <;> cases y 5 <;> rfl
    have hxd : xor (xor (xor (x 3) (y 3)) (xor (x 4) (y 4))) (xor (x 5) (y 5)) =
        xor (xor (xor (x 3) (x 4)) (x 5)) (xor (xor (y 3) (y 4)) (y 5)) := by
      have h : ∀ a1 a2 b1 b2 c1 c2 : Bool,
          xor (xor (xor a1 a2) (xor b1 b2)) (xor c1 c2) =
          xor (xor (xor a1 b1) c1) (xor (xor a2 b2) c2) := by decide
      exact h (x 3) (y 3) (x 4) (y 4) (x 5) (y 5)
    rw [hxc, hxd, o07_bilin_2 (xor (x 2) (x 5)) (x 8) (xor (y 2) (y 5)) (y 8)
                              (xor (xor (x 3) (x 4)) (x 5)) (x 9) (xor (xor (y 3) (y 4)) (y 5)) (y 9)]
    have hmain : ∀ x2 x3 x4 x5 x8 x9 y2 y3 y4 y5 y8 y9 : Bool,
        xor (xor (xor x2 x5 && y8) (x8 && xor y2 y5))
            (xor (xor (xor x3 x4) x5 && y9) (x9 && xor (xor y3 y4) y5)) =
        xor (xor (xor (xor (xor (x2 && y8) (x3 && y9)) (x4 && y9))
                 (x5 && xor y8 y9)) (x8 && xor y2 y5)) (x9 && xor y3 (xor y4 y5)) := by
      have h1 : ∀ a b u : Bool, (xor a b && u) = xor (a && u) (b && u) := by decide
      have h2 : ∀ a u v : Bool, (a && xor u v) = xor (a && u) (a && v) := by decide
      have h3 : ∀ a b c : Bool, xor (xor a b) c = xor a (xor b c) := by decide
      have h7 : ∀ p1 p2 p3 p4 p5 p6 p7 : Bool,
          xor (xor (xor p1 p4) p6) (xor (xor (xor p2 p3) p5) p7) =
          xor (xor (xor (xor (xor p1 p2) p3) (xor p4 p5)) p6) p7 := by decide
      intro x2 x3 x4 x5 x8 x9 y2 y3 y4 y5 y8 y9
      rw [h1 x2 x5 y8, h1 (xor x3 x4) x5 y9, h1 x3 x4 y9, h2 x5 y8 y9, h3 y3 y4 y5]
      exact h7 _ _ _ _ _ _ _
    exact hmain (x 2) (x 3) (x 4) (x 5) (x 8) (x 9) (y 2) (y 3) (y 4) (y 5) (y 8) (y 9)
  | _ + 4 => omega

/-! ### 2. Zero-Polar Affine Lemma, `dropCoord`, and `liftForm` -/

theorem zero_polar_aff (n : Nat) (h : Signal (Vec n))
    (hz : ∀ x y : Vec n, xor (xor (h (xorVec x y)) (h x)) (xor (h y) (h (zeroVec n))) = false) :
    Restriction.Aff (rawInputs n) h := by
  have hstep : ∀ x y : Vec n,
      h (xorVec x y) = xor (xor (h x) (h y)) (h (zeroVec n)) := fun x y => by
    have h0 := hz x y
    revert h0
    generalize h (xorVec x y) = a; generalize h x = b; generalize h y = c; generalize h (zeroVec n) = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have hfold : ∀ (x : Vec n) (L : List (Fin n)),
      h (L.foldr (fun j acc => if x j then xorVec (basisVec n j) acc else acc) (zeroVec n)) =
      xor (h (zeroVec n))
        (L.foldr (fun j acc => xor (x j && xor (h (basisVec n j)) (h (zeroVec n))) acc) false) := by
    intro x L; induction L with
    | nil => simp
    | cons a as ih =>
      rw [List.foldr_cons, List.foldr_cons]
      cases hxa : x a with
      | false => simpa using ih
      | true =>
        simp only [↓reduceIte, Bool.true_and]
        rw [hstep, ih]
        generalize h (basisVec n a) = hb; generalize h (zeroVec n) = h0
        generalize as.foldr (fun j acc => xor (x j && xor (h (basisVec n j)) h0) acc) false = r
        cases hb <;> cases h0 <;> cases r <;> decide
  have heq : h = fun x => xor (h (zeroVec n))
      ((List.finRange n).foldr (fun j acc => xor (x j && xor (h (basisVec n j)) (h (zeroVec n))) acc) false) := by
    funext x
    have hx := vec_eq_fold_basis n x
    have hf := hfold x (List.finRange n)
    rw [← hx] at hf
    exact hf
  rw [heq]
  have hlin : ∀ (L : List (Fin n)),
      Restriction.Aff (rawInputs n)
        (fun x => L.foldr (fun j acc => xor (x j && xor (h (basisVec n j)) (h (zeroVec n))) acc) false) := by
    intro L; induction L with
    | nil => exact .konst false
    | cons a as ih =>
      cases hc : xor (h (basisVec n a)) (h (zeroVec n)) with
      | false =>
        have hstep' : (fun x : Vec n => (a :: as).foldr
            (fun j acc => xor (x j && xor (h (basisVec n j)) (h (zeroVec n))) acc) false) =
            (fun x : Vec n => as.foldr
            (fun j acc => xor (x j && xor (h (basisVec n j)) (h (zeroVec n))) acc) false) :=
          funext (fun x => by simp [List.foldr_cons, hc])
        rw [hstep']; exact ih
      | true =>
        have hstep' : (fun x : Vec n => (a :: as).foldr
            (fun j acc => xor (x j && xor (h (basisVec n j)) (h (zeroVec n))) acc) false) =
            plus (fun x => x a) (fun x : Vec n => as.foldr
            (fun j acc => xor (x j && xor (h (basisVec n j)) (h (zeroVec n))) acc) false) :=
          funext (fun x => by simp [List.foldr_cons, hc, plus])
        rw [hstep']; exact .add (.base _ ⟨a, rfl⟩) ih
  exact .add (.konst (h (zeroVec n))) (hlin (List.finRange n))

private theorem aff_o07F_of_same_polar {n : Nat} {P : Pol4Data} {F G : Fin 4 → Signal (Vec n)}
    (hF : HasPolar4 n P F) (hG : HasPolar4 n P G) (o : Fin 4) :
    Restriction.Aff (rawInputs n) (plus (F o) (G o)) := by
  apply zero_polar_aff
  intro x y
  have h1 := hF o x y
  have h2 := hG o x y
  simp only [plus]
  have hcomm : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Bool,
      xor (xor (xor a1 b1) (xor a2 b2)) (xor (xor a3 b3) (xor a4 b4)) =
      xor (xor (xor a1 a2) (xor a3 a4)) (xor (xor b1 b2) (xor b3 b4)) := by decide
  rw [hcomm, h1, h2, Bool.xor_self]

/-- Drop coordinate `piv` from `x : Vec n`. -/
def dropCoord (n piv : Nat) (x : Vec n) : Vec (n - 1) :=
  fun i => x ⟨if i.val < piv then i.val else i.val + 1, by have := i.isLt; split <;> omega⟩

theorem dropCoord_aff (n piv : Nat) (i : Fin (n - 1)) :
    Restriction.Aff (rawInputs n) (fun x => dropCoord n piv x i) :=
  .base _ ⟨⟨if i.val < piv then i.val else i.val + 1, by have := i.isLt; split <;> omega⟩, rfl⟩

theorem dropCoord_xor (n piv : Nat) (x y : Vec n) :
    dropCoord n piv (xorVec x y) = xorVec (dropCoord n piv x) (dropCoord n piv y) := by
  funext i; rfl

theorem restrictVecEmb_dropCoord (n w : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n)
    (c : Bool) (x : Vec n) (hdot : dotVec n w x = c) :
    restrictVecEmb n w c (dropCoord n (ctz11 w) x) = x := by
  have ⟨hp_lt, hp_bit⟩ := bit11_ctz11 n w hn h0 hw
  let p := ctz11 w
  have hfold_eq : (List.finRange (n - 1)).foldr
      (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && dropCoord n p x j) acc) false =
      xor (x ⟨p, hp_lt⟩) (dotVec n w x) := by
    have hsplit : ∀ (m : Nat) (hm : m ≤ n),
        (List.range m).foldr (fun i acc =>
          if hlt : i < n then xor (bit11 w i && x ⟨i, hlt⟩) acc else acc) false =
        xor (if p < m then x ⟨p, hp_lt⟩ else false)
            ((List.range m).foldr (fun i acc =>
              if i == p then acc
              else if hlt : i < n then xor (bit11 w i && x ⟨i, hlt⟩) acc else acc) false) := by
      intro m hm; induction m with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.foldr_append, List.foldr_append]
        simp only [List.foldr_cons, List.foldr_nil]
        have hk : k < n := by omega
        have hfold_acc : ∀ (L : List Nat) (f : Nat → Bool) (init : Bool),
            L.foldr (fun i acc => xor (f i) acc) init = xor (L.foldr (fun i acc => xor (f i) acc) false) init := by
          intro L f init; induction L with
          | nil => simp
          | cons a as iha =>
            simp only [List.foldr_cons, iha]
            cases f a <;> cases as.foldr (fun i acc => xor (f i) acc) false <;> cases init <;> rfl
        have h1 : (List.range k).foldr (fun i acc => if hlt : i < n then xor (bit11 w i && x ⟨i, hlt⟩) acc else acc)
              (if hlt : k < n then xor (bit11 w k && x ⟨k, hlt⟩) false else false) =
            xor ((List.range k).foldr (fun i acc => if hlt : i < n then xor (bit11 w i && x ⟨i, hlt⟩) acc else acc) false)
                (bit11 w k && x ⟨k, hk⟩) := by
          have heq1 : ∀ (L : List Nat) (init : Bool),
              L.foldr (fun i acc => if hlt : i < n then xor (bit11 w i && x ⟨i, hlt⟩) acc else acc) init =
              L.foldr (fun i acc => xor (if hlt : i < n then bit11 w i && x ⟨i, hlt⟩ else false) acc) init := by
            intro L init; induction L with
            | nil => rfl
            | cons a as iha => simp only [List.foldr_cons, iha]; split <;> simp
          rw [heq1, hfold_acc, ← heq1]; simp [hk]
        have h2 : (List.range k).foldr (fun i acc => if i == p then acc else if hlt : i < n then xor (bit11 w i && x ⟨i, hlt⟩) acc else acc)
              (if k == p then false else if hlt : k < n then xor (bit11 w k && x ⟨k, hlt⟩) false else false) =
            xor ((List.range k).foldr (fun i acc => if i == p then acc else if hlt : i < n then xor (bit11 w i && x ⟨i, hlt⟩) acc else acc) false)
                (if k == p then false else bit11 w k && x ⟨k, hk⟩) := by
          have heq2 : ∀ (L : List Nat) (init : Bool),
              L.foldr (fun i acc => if i == p then acc else if hlt : i < n then xor (bit11 w i && x ⟨i, hlt⟩) acc else acc) init =
              L.foldr (fun i acc => xor (if i == p then false else if hlt : i < n then bit11 w i && x ⟨i, hlt⟩ else false) acc) init := by
            intro L init; induction L with
            | nil => rfl
            | cons a as iha =>
              simp only [List.foldr_cons, iha]
              by_cases hap : a = p
              · simp [hap]
              · have hne : (a == p) = false := beq_false_of_ne hap
                simp only [hne, Bool.false_eq_true, ↓reduceIte]; split <;> simp
          rw [heq2, hfold_acc, ← heq2]
          by_cases hkp : k = p
          · simp [hkp]
          · have hne : (k == p) = false := beq_false_of_ne hkp
            simp [hne, hk]
        rw [h1, h2, ih (by omega)]
        by_cases hkp : k = p
        · subst hkp
          have hnot : ¬ (p < p) := by omega
          have hlt' : p < p + 1 := by omega
          have hp_bit' : bit11 w p = true := hp_bit
          simp only [hnot, hlt', ↓reduceIte, beq_self_eq_true, hp_bit', Bool.true_and, Bool.false_xor, Bool.xor_false]
          exact Bool.xor_comm _ _
        · have hne : (k == p) = false := beq_false_of_ne hkp
          have hiff : (p < k + 1) ↔ (p < k) := by omega
          simp only [hne, Bool.false_eq_true, ↓reduceIte, hiff]
          cases (if p < k then x ⟨p, hp_lt⟩ else false) <;>
          cases (List.range k).foldr (fun i acc => if i == p then acc else if hlt : i < n then xor (bit11 w i && x ⟨i, hlt⟩) acc else acc) false <;>
          cases (bit11 w k && x ⟨k, hk⟩) <;> rfl
    have hmap : ∀ k, (List.finRange k).map Fin.val = List.range k := by
      have hr : ∀ m, List.range (m + 1) = 0 :: (List.range m).map Nat.succ := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
          calc List.range (m + 1 + 1) = List.range (m + 1) ++ [m + 1] := List.range_succ
            _ = (0 :: (List.range m).map Nat.succ) ++ [m + 1] := by rw [ihm]
            _ = 0 :: (List.range m ++ [m]).map Nat.succ := by simp [List.map_append]
            _ = 0 :: (List.range (m + 1)).map Nat.succ := by rw [← List.range_succ]
      intro k; induction k with
      | zero => rfl
      | succ k ihk =>
        rw [List.finRange_succ, List.map_cons, List.map_map]
        have hcomp : (Fin.val ∘ Fin.succ : Fin k → Nat) = (Nat.succ ∘ Fin.val) := rfl
        rw [hcomp, ← List.map_map, ihk, hr]; rfl
    have hdot_range : dotVec n w x =
        (List.range n).foldr (fun i acc => if hlt : i < n then xor (bit11 w i && x ⟨i, hlt⟩) acc else acc) false := by
      unfold dotVec
      rw [← hmap n, List.foldr_map]
      congr 1; funext i acc; simp [i.isLt]
    have hdrop_range : (List.finRange (n - 1)).foldr
          (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && dropCoord n p x j) acc) false =
        (List.range n).foldr (fun i acc => if i == p then acc else if hlt : i < n then xor (bit11 w i && x ⟨i, hlt⟩) acc else acc) false := by
      have hL : (List.finRange (n - 1)).foldr
          (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && dropCoord n p x j) acc) false =
        (List.range (n - 1)).foldr (fun j acc =>
          let i := if j < p then j else j + 1
          if hlt : i < n then xor (bit11 w i && x ⟨i, hlt⟩) acc else acc) false := by
        rw [← hmap (n - 1), List.foldr_map]
        congr 1; funext j acc
        have hj : (if j.val < p then j.val else j.val + 1) < n := by have := j.isLt; split <;> omega
        simp [dropCoord, hj]
      rw [hL]
      have hsn : List.range n = List.range p ++ [p] ++ (List.range (n - 1 - p)).map (fun k => p + 1 + k) := by
        have h1 : List.range n = List.range (p + 1) ++ (List.range (n - (p + 1))).map (fun k => (p + 1) + k) := by
          have := @List.range_add (p + 1) (n - (p + 1))
          rwa [Nat.add_sub_cancel' (by omega : p + 1 ≤ n)] at this
        rw [h1, List.range_succ]
        have hsub : n - (p + 1) = n - 1 - p := by omega
        rw [hsub]
      have hsn1 : List.range (n - 1) = List.range p ++ (List.range (n - 1 - p)).map (fun k => p + k) := by
        have := @List.range_add p (n - 1 - p)
        rwa [Nat.add_sub_cancel' (by omega : p ≤ n - 1)] at this
      rw [hsn, hsn1, List.foldr_append, List.foldr_append, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil, beq_self_eq_true, ↓reduceIte]
      have htail : ((List.range (n - 1 - p)).map (fun k => p + k)).foldr
            (fun j acc => let i := if j < p then j else j + 1; if hlt : i < n then xor (bit11 w i && x ⟨i, hlt⟩) acc else acc) false =
          ((List.range (n - 1 - p)).map (fun k => p + 1 + k)).foldr
            (fun i acc => if i == p then acc else if hlt : i < n then xor (bit11 w i && x ⟨i, hlt⟩) acc else acc) false := by
        rw [List.foldr_map, List.foldr_map]
        congr 1; funext k acc
        have hnot1 : ¬ (p + k < p) := by omega
        have hne1 : (p + 1 + k == p) = false := beq_false_of_ne (by omega)
        have heq1 : p + k + 1 = p + 1 + k := by omega
        simp only [hnot1, ↓reduceIte, hne1, Bool.false_eq_true, heq1]
      rw [htail]
      have hhead : ∀ (L : List Nat) (init : Bool), (∀ a ∈ L, a < p) →
          L.foldr (fun j acc => let i := if j < p then j else j + 1; if hlt : i < n then xor (bit11 w i && x ⟨i, hlt⟩) acc else acc) init =
          L.foldr (fun i acc => if i == p then acc else if hlt : i < n then xor (bit11 w i && x ⟨i, hlt⟩) acc else acc) init := by
        intro L init hL'; induction L with
        | nil => rfl
        | cons a as iha =>
          have ha : a < p := hL' a (.head _)
          have hne : (a == p) = false := beq_false_of_ne (by omega)
          simp only [List.foldr_cons, ha, ↓reduceIte, hne, Bool.false_eq_true, iha (fun b hb => hL' b (.tail _ hb))]
      exact hhead (List.range p) _ (fun a ha => List.mem_range.mp ha)
    rw [hdrop_range]
    have hsp := hsplit n (Nat.le_refl n)
    rw [← hdot_range] at hsp
    have hp_lt' : p < n := hp_lt
    simp only [hp_lt', ↓reduceIte] at hsp
    rw [hsp]
    generalize x ⟨p, hp_lt⟩ = xp
    generalize (List.range n).foldr (fun i acc => if i == p then acc else if hlt : i < n then xor (bit11 w i && x ⟨i, hlt⟩) acc else acc) false = rest
    cases xp <;> cases rest <;> rfl
  have hp_eq : ctz11 w = p := rfl
  funext i
  simp only [restrictVecEmb, hp_eq]
  by_cases hip : i.val = p
  · have hi_eq : i = ⟨p, hp_lt⟩ := Fin.ext hip
    subst hi_eq
    simp only [beq_self_eq_true, ↓reduceIte]
    change xor c ((List.finRange (n - 1)).foldr
      (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && dropCoord n p x j) acc) false) = x ⟨p, hp_lt⟩
    rw [hfold_eq, hdot]
    cases c <;> cases x ⟨p, hp_lt⟩ <;> rfl
  · have hne : (i.val == p) = false := beq_false_of_ne hip
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hi_lt : i.val < n := i.isLt
    by_cases hlt : i.val < p
    · have hi' : i.val < n - 1 := by omega
      simp only [hlt, ↓reduceIte, hi', ↓reduceDIte, dropCoord]
    · have hi' : i.val - 1 < n - 1 := by omega
      have hnot' : ¬ (i.val - 1 < p) := by omega
      simp only [hlt, ↓reduceIte, hi', ↓reduceDIte, dropCoord, hnot']
      congr 1; apply Fin.ext; dsimp only; omega

theorem liftFormAux_spec (piv f : Nat) :
    ∀ (rem i ci acc : Nat), i + rem ≤ 11 → acc < pow2 i →
      liftFormAux piv f rem i ci acc < pow2 (i + rem) ∧
      ∀ k < 11, bit11 (liftFormAux piv f rem i ci acc) k =
        if k < i then bit11 acc k
        else if k < i + rem then
          if k = piv then false
          else bit11 f (if i ≤ piv ∧ piv < k then ci + (k - i) - 1 else ci + (k - i))
        else false := by
  intro rem; induction rem with
  | zero =>
    intro i ci acc hi hacc
    refine ⟨by simpa [liftFormAux] using hacc, fun k hk => ?_⟩
    simp only [liftFormAux, Nat.add_zero]
    by_cases hki : k < i
    · simp [hki]
    · simp only [hki, ↓reduceIte]
      exact bit11_eq_false_of_lt_pow2 i acc k (by omega) hacc (by omega)
  | succ r ih =>
    intro i ci acc hi hacc
    have hi1 : i + 1 + r = i + (r + 1) := by omega
    simp only [liftFormAux]
    by_cases hip : i = piv
    · subst hip
      simp only [beq_self_eq_true, ↓reduceIte]
      have hacc1 : acc < pow2 (i + 1) := Nat.lt_of_lt_of_le hacc (by rw [PolarOracleEngine.pow2_eq, PolarOracleEngine.pow2_eq]; exact Nat.pow_le_pow_right (by omega) (by omega))
      obtain ⟨hlt, hbit⟩ := ih (i + 1) ci acc (by omega) hacc1
      refine ⟨by rwa [← hi1], fun k hk => ?_⟩
      rw [hbit k hk, hi1]
      by_cases hki : k < i
      · have hki1 : k < i + 1 := by omega
        simp [hki, hki1]
      · by_cases hkeq : k = i
        · subst hkeq
          have h1 : k < k + 1 := by omega
          have h2 : ¬ (k < k) := by omega
          have h3 : k < k + (r + 1) := by omega
          simp only [h1, h2, h3, ↓reduceIte]
          exact bit11_eq_false_of_lt_pow2 k acc k (by omega) hacc (Nat.le_refl k)
        · have hnot1 : ¬ (k < i + 1) := by omega
          have hgt : i < k := by omega
          have hne : k ≠ i := hkeq
          simp only [hki, hnot1, ↓reduceIte, hne]
          by_cases hkr : k < i + (r + 1)
          · have hnot2 : ¬ (i + 1 ≤ i) := by omega
            simp only [hkr, ↓reduceIte, Nat.le_refl, hgt, hnot2, true_and, false_and]
            congr 1; omega
          · simp [hkr]
    · have hne : (i == piv) = false := beq_false_of_ne hip
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      let acc' := if bit11 f ci then acc + pow2 i else acc
      have hacc' : acc' < pow2 (i + 1) := by
        dsimp only [acc']
        have hp : pow2 (i + 1) = pow2 i + pow2 i := by
          rw [PolarOracleEngine.pow2_eq, PolarOracleEngine.pow2_eq, Nat.pow_succ]; omega
        rw [hp]; cases bit11 f ci <;> simp <;> omega
      have hbit_acc' : ∀ k < i + 1, bit11 acc' k = if k < i then bit11 acc k else bit11 f ci := by
        intro k hk
        have hpow_add : ∀ a b : Nat, a < pow2 i → k < i + 1 →
            bit11 (if b = 1 then a + pow2 i else a) k = if k < i then bit11 a k else (b == 1) := by
          intro a b ha hk'
          by_cases hb1 : b = 1
          · subst hb1; simp only [↓reduceIte, beq_self_eq_true]
            have hdiv : ∀ j < 11, bit11 (a + pow2 i) j = xor (bit11 a j) (bit11 (pow2 i) j) := by
              intro j hj
              have hbit_eq : ∀ x m, m < 11 → bit11 x m = ((x / 2 ^ m) % 2 == 1) := by
                intro x m hm; match m with
                | 0 => simp [bit11, b0]
                | 1|2|3|4|5|6|7|8|9|10 => rfl
                | _ + 11 => omega
              rw [hbit_eq _ j hj, hbit_eq a j hj, bit11_pow2 i j (by omega) hj, PolarOracleEngine.pow2_eq]
              rw [PolarOracleEngine.pow2_eq] at ha
              by_cases hji : j < i
              · have hne' : ¬ (i = j) := by omega
                have hpow_split : 2 ^ i = 2 ^ (i - j) * 2 ^ j := by
                  rw [← Nat.pow_add]; congr 1; omega
                have heven : (2 ^ (i - j)) % 2 = 0 := by
                  have h2 : 2 ^ (i - j) = 2 * 2 ^ (i - j - 1) := by
                    rw [← Nat.pow_succ']; congr 1; omega
                  omega
                have hadd : (a + 2 ^ i) / 2 ^ j = a / 2 ^ j + 2 ^ (i - j) := by
                  rw [hpow_split, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
                rw [hadd, decide_eq_false_iff_not.mpr hne', Bool.xor_false]
                have hmod : (a / 2 ^ j + 2 ^ (i - j)) % 2 = (a / 2 ^ j) % 2 := by omega
                rw [hmod]
              · by_cases heq' : i = j
                · subst heq'
                  have hq : a / 2 ^ i = 0 := Nat.div_eq_of_lt ha
                  have hadd : (a + 2 ^ i) / 2 ^ i = 1 := by
                    have h1 : a + 2 ^ i = a + 1 * 2 ^ i := by omega
                    rw [h1, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), hq]
                  simp [hadd, hq]
                · have hltj : a + 2 ^ i < 2 ^ j := by
                    have h2 : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
                    have h3 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
                    omega
                  have hq1 : (a + 2 ^ i) / 2 ^ j = 0 := Nat.div_eq_of_lt hltj
                  have hq2 : a / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
                  simp [hq1, hq2, heq']
            rw [hdiv k (by omega), bit11_pow2 i k (by omega) (by omega)]
            by_cases hki : k < i
            · have hne' : i ≠ k := by omega
              simp [hki, hne']
            · have heq' : i = k := by omega
              subst heq'
              have hf0 := bit11_eq_false_of_lt_pow2 i a i (by omega) ha (Nat.le_refl i)
              simp [hf0]
          · have hbf : (b == 1) = false := beq_false_of_ne hb1
            simp only [hb1, ↓reduceIte, hbf]
            by_cases hki : k < i
            · simp [hki]
            · simp only [hki, ↓reduceIte]
              exact bit11_eq_false_of_lt_pow2 i a k (by omega) ha (by omega)
        have h := hpow_add acc (if bit11 f ci then 1 else 0) hacc hk
        cases hbf : bit11 f ci <;> simpa [acc', hbf] using h
      obtain ⟨hlt, hbit⟩ := ih (i + 1) (ci + 1) acc' (by omega) hacc'
      refine ⟨by rwa [← hi1], fun k hk => ?_⟩
      rw [hbit k hk, hi1]
      by_cases hki : k < i
      · have hki1 : k < i + 1 := by omega
        simp only [hki, hki1, ↓reduceIte, hbit_acc' k hki1]
      · by_cases hkeq : k = i
        · subst hkeq
          have h1 : k < k + 1 := by omega
          have h2 : ¬ (k < k) := by omega
          have h3 : k < k + (r + 1) := by omega
          have hnotp : ¬ (k ≤ piv ∧ piv < k) := by omega
          simp only [h1, h2, h3, ↓reduceIte, hbit_acc' k h1, hip, hnotp, Nat.sub_self, Nat.add_zero]
        · have hnot1 : ¬ (k < i + 1) := by omega
          simp only [hki, hnot1, ↓reduceIte]
          by_cases hkr : k < i + (r + 1)
          · simp only [hkr, ↓reduceIte]
            by_cases hkp : k = piv
            · simp [hkp]
            · simp only [hkp, ↓reduceIte]
              split
              · split
                · congr 1; omega
                · omega
              · split
                · omega
                · congr 1; omega
          · simp only [hkr, ↓reduceIte]

theorem liftForm_lt (n w f : Nat) (hn : n ≤ 11) : liftForm n w f < pow2 n := by
  have h := (liftFormAux_spec (ctz11 w) f n 0 0 0 (by omega) (by decide)).1
  simpa [liftForm] using h

theorem dotVec_liftForm (n w f : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n) (x : Vec n) :
    dotVec n (liftForm n w f) x = dotVec (n - 1) f (dropCoord n (ctz11 w) x) := by
  have ⟨hp_lt, _⟩ := bit11_ctz11 n w hn h0 hw
  let p := ctz11 w
  have hspec := (liftFormAux_spec p f n 0 0 0 (by omega) (by decide)).2
  have hbit : ∀ i < n, bit11 (liftForm n w f) i =
      if i = p then false else bit11 f (if i < p then i else i - 1) := fun i hi => by
    have hs := hspec i (by omega)
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, hi, Nat.zero_le, true_and, Nat.sub_zero] at hs
    unfold liftForm; rw [hs]
    by_cases hip : i = p
    · simp [hip]
    · simp only [hip, ↓reduceIte]
      by_cases hlt : i < p
      · have hnot : ¬ (p < i) := by omega
        simp [hlt, hnot]
      · have hgt : p < i := by omega
        simp [hlt, hgt]
  have hmap : ∀ k, (List.finRange k).map Fin.val = List.range k := by
    have hr : ∀ m, List.range (m + 1) = 0 :: (List.range m).map Nat.succ := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm =>
        calc List.range (m + 1 + 1) = List.range (m + 1) ++ [m + 1] := List.range_succ
          _ = (0 :: (List.range m).map Nat.succ) ++ [m + 1] := by rw [ihm]
          _ = 0 :: (List.range m ++ [m]).map Nat.succ := by simp [List.map_append]
          _ = 0 :: (List.range (m + 1)).map Nat.succ := by rw [← List.range_succ]
    intro k; induction k with
    | zero => rfl
    | succ k ihk =>
      rw [List.finRange_succ, List.map_cons, List.map_map]
      have hcomp : (Fin.val ∘ Fin.succ : Fin k → Nat) = (Nat.succ ∘ Fin.val) := rfl
      rw [hcomp, ← List.map_map, ihk, hr]; rfl
  unfold dotVec
  have hL : (List.finRange n).foldr (fun i acc => xor (bit11 (liftForm n w f) i.val && x i) acc) false =
      (List.range n).foldr (fun i acc =>
        if hlt : i < n then xor (bit11 (liftForm n w f) i && x ⟨i, hlt⟩) acc else acc) false := by
    rw [← hmap n, List.foldr_map]; congr 1; funext i acc; simp [i.isLt]
  have hR : (List.finRange (n - 1)).foldr (fun j acc => xor (bit11 f j.val && dropCoord n p x j) acc) false =
      (List.range (n - 1)).foldr (fun j acc =>
        let i := if j < p then j else j + 1
        if hlt : i < n then xor (bit11 f j && x ⟨i, hlt⟩) acc else acc) false := by
    rw [← hmap (n - 1), List.foldr_map]; congr 1; funext j acc
    have hj : (if j.val < p then j.val else j.val + 1) < n := by have := j.isLt; split <;> omega
    simp [dropCoord, hj]
  rw [hL, hR]
  have hsn : List.range n = List.range p ++ [p] ++ (List.range (n - 1 - p)).map (fun k => p + 1 + k) := by
    have h1 : List.range n = List.range (p + 1) ++ (List.range (n - (p + 1))).map (fun k => (p + 1) + k) := by
      have := @List.range_add (p + 1) (n - (p + 1))
      rwa [Nat.add_sub_cancel' (by omega : p + 1 ≤ n)] at this
    rw [h1, List.range_succ]
    have hsub : n - (p + 1) = n - 1 - p := by omega
    rw [hsub]
  have hsn1 : List.range (n - 1) = List.range p ++ (List.range (n - 1 - p)).map (fun k => p + k) := by
    have := @List.range_add p (n - 1 - p)
    rwa [Nat.add_sub_cancel' (by omega : p ≤ n - 1)] at this
  have hp_lt' : p < n := hp_lt
  rw [hsn, hsn1, List.foldr_append, List.foldr_append, List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil, hp_lt', ↓reduceDIte, hbit p hp_lt', ↓reduceIte, Bool.false_and, Bool.false_xor]
  have htail : ((List.range (n - 1 - p)).map (fun k => p + 1 + k)).foldr
        (fun i acc => if hlt : i < n then xor (bit11 (liftForm n w f) i && x ⟨i, hlt⟩) acc else acc) false =
      ((List.range (n - 1 - p)).map (fun k => p + k)).foldr
        (fun j acc => let i := if j < p then j else j + 1; if hlt : i < n then xor (bit11 f j && x ⟨i, hlt⟩) acc else acc) false := by
    rw [List.foldr_map, List.foldr_map]
    congr 1; funext k acc
    have hnot1 : ¬ (p + k < p) := by omega
    have heq1 : p + k + 1 = p + 1 + k := by omega
    simp only [hnot1, ↓reduceIte, heq1]
    by_cases hlt : p + 1 + k < n
    · have hne : p + 1 + k ≠ p := by omega
      have hnot2 : ¬ (p + 1 + k < p) := by omega
      have hsub : p + 1 + k - 1 = p + k := by omega
      simp only [hlt, ↓reduceDIte, hbit (p + 1 + k) hlt, hne, ↓reduceIte, hnot2, hsub]
    · simp [hlt]
  rw [htail]
  have hhead : ∀ (L : List Nat) (init : Bool), (∀ a ∈ L, a < p) →
      L.foldr (fun i acc => if hlt : i < n then xor (bit11 (liftForm n w f) i && x ⟨i, hlt⟩) acc else acc) init =
      L.foldr (fun j acc => let i := if j < p then j else j + 1; if hlt : i < n then xor (bit11 f j && x ⟨i, hlt⟩) acc else acc) init := by
    intro L init hL'; induction L with
    | nil => rfl
    | cons a as iha =>
      have ha : a < p := hL' a (.head _)
      have hlt : a < n := by omega
      have hne : a ≠ p := by omega
      simp only [List.foldr_cons, ha, hlt, ↓reduceDIte, ↓reduceIte, hbit a hlt, hne,
                 iha (fun b hb => hL' b (.tail _ hb))]
  exact hhead (List.range p) _ (fun a ha => List.mem_range.mp ha)

/-! ### 3. BFS Symmetry Group Soundness (`sym_sound`) -/

private theorem dotVec_zero (n : Nat) (x : Vec n) : dotVec n 0 x = false := by
  unfold dotVec
  have h0 : ∀ i, bit11 0 i = false := fun i => by
    match i with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _ + 11 => rfl
  have hfold : ∀ (L : List (Fin n)), L.foldr (fun i acc => xor (bit11 0 i.val && x i) acc) false = false := by
    intro L; induction L with
    | nil => rfl
    | cons a as ih => rw [List.foldr_cons, h0 a.val, ih]; rfl
  exact hfold (List.finRange n)

private theorem matApplyVec_idRows10 (x : Vec 10) : matApplyVec 10 idRows10 x = x := by
  funext i
  have hfin : List.finRange 10 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
       ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩] := rfl
  have hdot : ∀ (w : Nat), dotVec 10 w x =
      xor (b0 w && x 0) (xor (b1 w && x 1) (xor (b2 w && x 2) (xor (b3 w && x 3)
        (xor (b4 w && x 4) (xor (b5 w && x 5) (xor (b6 w && x 6) (xor (b7 w && x 7)
          (xor (b8 w && x 8) (b9 w && x 9))))))))) := fun w => by
    unfold dotVec; rw [hfin]
    simp only [List.foldr_cons, List.foldr_nil, bit11, Bool.xor_false]
    rfl
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0|1|2|3|4|5|6|7|8|9 =>
    change dotVec 10 (getRow _ idRows10) x = x _
    rw [hdot]
    have hrow : getRow 0 idRows10 = 1 ∧ getRow 1 idRows10 = 2 ∧ getRow 2 idRows10 = 4 ∧
        getRow 3 idRows10 = 8 ∧ getRow 4 idRows10 = 16 ∧ getRow 5 idRows10 = 32 ∧
        getRow 6 idRows10 = 64 ∧ getRow 7 idRows10 = 128 ∧ getRow 8 idRows10 = 256 ∧
        getRow 9 idRows10 = 512 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [hrow.1, hrow.2.1, hrow.2.2.1, hrow.2.2.2.1, hrow.2.2.2.2.1,
               hrow.2.2.2.2.2.1, hrow.2.2.2.2.2.2.1, hrow.2.2.2.2.2.2.2.1,
               hrow.2.2.2.2.2.2.2.2.1, hrow.2.2.2.2.2.2.2.2.2,
               b0, b1, b2, b3, b4, b5, b6, b7, b8, b9,
               Nat.reduceMod, Nat.reduceDiv, Nat.reduceBEq, beq_self_eq_true,
               Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_false]
    rfl
  | _ + 10 => omega

private theorem actMat_lt_pow2_10 (B : List Nat) (hB : ∀ r ∈ B, r < pow2 10) (w : Nat) :
    actMat B w < pow2 10 := by
  have haux : ∀ i rs x0 x1 x2 x3 x4 x5 x6 x7 x8 x9,
      (∀ r ∈ rs, r < pow2 10) →
      actMatAux w i rs x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 false < pow2 10 := by
    intro i rs; induction rs generalizing i with
    | nil =>
      intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 _
      simp only [actMatAux, pack11, pow2]
      have h1 : ∀ (b : Bool) (c : Nat), (if b then c else 0) ≤ c := fun b c => by cases b <;> simp
      have := h1 x0 1; have := h1 x1 2; have := h1 x2 4; have := h1 x3 8
      have := h1 x4 16; have := h1 x5 32; have := h1 x6 64; have := h1 x7 128
      have := h1 x8 256; have := h1 x9 512
      simp; omega
    | cons r rs ih =>
      intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 hbd
      have hr : r < pow2 10 := hbd r (.head _)
      have hb10 : b10 r = false := bit11_eq_false_of_lt_pow2 10 r 10 (by omega) hr (Nat.le_refl 10)
      simp only [actMatAux]
      split
      · simp only [hb10, Bool.xor_false]
        exact ih (i + 1) _ _ _ _ _ _ _ _ _ _ (fun r' hr' => hbd r' (.tail _ hr'))
      · exact ih (i + 1) _ _ _ _ _ _ _ _ _ _ (fun r' hr' => hbd r' (.tail _ hr'))
  exact haux 0 B false false false false false false false false false false hB

private theorem getRow_map_actMat (A B : List Nat) (i : Nat) (hi : i < A.length) :
    getRow i (A.map (actMat B)) = actMat B (getRow i A) := by
  induction A generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (by simpa using hi)

private theorem matApplyVec_compose (A B : List Nat) (hAlen : A.length = 10)
    (hBlen : B.length = 10) (hBbd : ∀ r ∈ B, r < pow2 10) (x : Vec 10) :
    matApplyVec 10 (A.map (actMat B)) x = matApplyVec 10 A (matApplyVec 10 B x) := by
  funext i
  simp only [matApplyVec]
  rw [getRow_map_actMat A B i.val (by omega)]
  exact (dotVec_matApplyVec 10 (by omega) B (getRow i.val A) x hBlen hBbd).symm

private theorem actMat_compose (A B : List Nat) (hAlen : A.length = 10) (hAbd : ∀ r ∈ A, r < pow2 10)
    (hBlen : B.length = 10) (hBbd : ∀ r ∈ B, r < pow2 10) (w : Nat) :
    actMat (A.map (actMat B)) w = actMat B (actMat A w) := by
  have hlt1 : actMat (A.map (actMat B)) w < 2048 :=
    Nat.lt_of_lt_of_le (actMat_lt_pow2_10 (A.map (actMat B)) (fun r hr => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr; exact actMat_lt_pow2_10 B hBbd a) w) (by decide)
  have hlt2 : actMat B (actMat A w) < 2048 :=
    Nat.lt_of_lt_of_le (actMat_lt_pow2_10 B hBbd (actMat A w)) (by decide)
  apply eq_of_bit11_eq _ _ hlt1 hlt2
  intro j hj
  by_cases hj10 : j < 10
  · have h1 := dotVec_matApplyVec 10 (by omega) (A.map (actMat B)) w (basisVec 10 ⟨j, hj10⟩)
      (by simp [hAlen]) (fun r hr => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr; exact actMat_lt_pow2_10 B hBbd a)
    have h2 := dotVec_matApplyVec 10 (by omega) A w (matApplyVec 10 B (basisVec 10 ⟨j, hj10⟩)) hAlen hAbd
    have h3 := dotVec_matApplyVec 10 (by omega) B (actMat A w) (basisVec 10 ⟨j, hj10⟩) hBlen hBbd
    rw [matApplyVec_compose A B hAlen hBlen hBbd, h2, h3] at h1
    simpa only [dotVec_basisVec] using h1.symm
  · have h10 : j = 10 := by omega
    subst h10
    have ha := bit11_eq_false_of_lt_pow2 10 (actMat (A.map (actMat B)) w) 10 (by omega)
      (actMat_lt_pow2_10 _ (fun r hr => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr; exact actMat_lt_pow2_10 B hBbd a) w) (Nat.le_refl 10)
    have hb := bit11_eq_false_of_lt_pow2 10 (actMat B (actMat A w)) 10 (by omega)
      (actMat_lt_pow2_10 B hBbd (actMat A w)) (Nat.le_refl 10)
    rw [ha, hb]

private theorem actMat_xor11 (B : List Nat) (hBlen : B.length = 10) (hBbd : ∀ r ∈ B, r < pow2 10) (u v : Nat) :
    actMat B (xor11 u v) = xor11 (actMat B u) (actMat B v) := by
  have h1 : actMat B (xor11 u v) < pow2 10 := actMat_lt_pow2_10 B hBbd _
  have h2 : xor11 (actMat B u) (actMat B v) < pow2 10 :=
    xor11_lt_pow2 10 _ _ (by omega) (actMat_lt_pow2_10 B hBbd u) (actMat_lt_pow2_10 B hBbd v)
  apply eq_of_bit11_eq _ _ (Nat.lt_of_lt_of_le h1 (by decide)) (Nat.lt_of_lt_of_le h2 (by decide))
  intro j hj
  by_cases hj10 : j < 10
  · have hu := dotVec_matApplyVec 10 (by omega) B u (basisVec 10 ⟨j, hj10⟩) hBlen hBbd
    have hv := dotVec_matApplyVec 10 (by omega) B v (basisVec 10 ⟨j, hj10⟩) hBlen hBbd
    have huv := dotVec_matApplyVec 10 (by omega) B (xor11 u v) (basisVec 10 ⟨j, hj10⟩) hBlen hBbd
    rw [dotVec_xor11_left 10 (by omega) u v] at huv
    rw [hu, hv] at huv
    rw [bit11_xor11 _ _ j hj]
    simpa only [dotVec_basisVec] using huv.symm
  · have h10 : j = 10 := by omega
    subst h10
    rw [bit11_eq_false_of_lt_pow2 10 _ 10 (by omega) h1 (Nat.le_refl 10),
        bit11_eq_false_of_lt_pow2 10 _ 10 (by omega) h2 (Nat.le_refl 10)]

private theorem inSpan2_mem {a b x : Nat} (h : inSpan2 a b x = true) :
    x = a ∨ x = b ∨ x = xor11 a b := by
  simp only [inSpan2, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h1 | h2) | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

private theorem inSpan3_mem {a b c x : Nat} (h : inSpan3 a b c x = true) :
    x = a ∨ x = b ∨ x = xor11 a b ∨ x = c ∨ x = xor11 a c ∨ x = xor11 b c ∨ x = xor11 (xor11 a b) c := by
  simp only [inSpan3, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))

private theorem aff_comb4_outFam {X : Type} (F : Fin 4 → Signal X) (m : Nat) :
    Restriction.Aff (outFam F [1, 2, 4, 8]) (comb4 F m) := by
  have hF : ∀ o : Fin 4, Restriction.Aff (outFam F [1, 2, 4, 8]) (F o) := fun o => by
    rcases o with ⟨ov, hov⟩
    match ov with
    | 0 => refine .base _ ⟨1, by simp, funext (fun x => by simp [comb4, b0, b1, b2, b3])⟩
    | 1 => refine .base _ ⟨2, by simp, funext (fun x => by simp [comb4, b0, b1, b2, b3])⟩
    | 2 => refine .base _ ⟨4, by simp, funext (fun x => by simp [comb4, b0, b1, b2, b3])⟩
    | 3 => refine .base _ ⟨8, by simp, funext (fun x => by simp [comb4, b0, b1, b2, b3])⟩
    | _ + 4 => omega
  have hsc : ∀ (b : Bool) (s : Signal X), Restriction.Aff (outFam F [1, 2, 4, 8]) s →
      Restriction.Aff (outFam F [1, 2, 4, 8]) (fun x => b && s x) := fun b s hs => by
    cases b
    · simpa using (Restriction.Aff.konst false (B := outFam F [1, 2, 4, 8]))
    · simpa using hs
  exact .add (.add (hsc (b0 m) (F 0) (hF 0)) (hsc (b1 m) (F 1) (hF 1)))
             (.add (hsc (b2 m) (F 2) (hF 2)) (hsc (b3 m) (F 3) (hF 3)))

private theorem gen_sound (g : Nat) (hg : g < 5) :
    let s := getGen g
    s.rows.length = 10 ∧ (∀ r ∈ s.rows, r < pow2 10) ∧
    checkPolSym 10 o07Pol s.rows s.m0 s.m1 s.m2 s.m3 = true ∧
    (∀ w, inSpan2 6 11 w = true → inSpan2 6 11 (actMat s.rows w) = true) := by
  have hchk := allGens_ok g hg
  simp only [checkGenSPlane, Bool.and_eq_true, bne_iff_ne] at hchk
  rcases hchk with ⟨hpol, ⟨ha, hb⟩, hab⟩
  have hpol' := hpol
  simp only [checkPolSym, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hpol'
  have hlen : (getGen g).rows.length = 10 := hpol'.1.1.1.1.1
  have hbd : ∀ r ∈ (getGen g).rows, r < pow2 10 := hpol'.1.1.1.1.2
  refine ⟨hlen, hbd, hpol, fun w hw => ?_⟩
  rcases inSpan2_mem hw with rfl | rfl | rfl
  · exact ha
  · exact hb
  · rw [actMat_xor11 (getGen g).rows hlen hbd 6 11]
    rcases inSpan2_mem ha with ha' | ha' | ha' <;>
    rcases inSpan2_mem hb with hb' | hb' | hb' <;>
    simp [ha', hb'] at hab ⊢ <;> decide

theorem sym_sound (sid : Nat) (hsid : sid < numUsedSyms) :
    let M := (getSym sid).rows
    M.length = 10 ∧ (∀ r ∈ M, r < pow2 10) ∧
    (∀ o : Fin 4, Restriction.Aff (fun h => rawInputs 10 h ∨ image (matApplyVec 10 M) (outFam o07F [1, 2, 4, 8]) h) (o07F o)) ∧
    (∀ w, inSpan2 6 11 w = true → inSpan2 6 11 (actMat M w) = true) := by
  have hstrong : ∀ N, ∀ sid < N, sid < numUsedSyms →
      let M := (getSym sid).rows
      M.length = 10 ∧ (∀ r ∈ M, r < pow2 10) ∧
      (∃ G : Fin 4 → Signal (Vec 10), HasPolar4 10 o07Pol G ∧
        ∀ o : Fin 4, Restriction.Aff (image (matApplyVec 10 M) (outFam o07F [1, 2, 4, 8])) (G o)) ∧
      (∀ w, inSpan2 6 11 w = true → inSpan2 6 11 (actMat M w) = true) := by
    intro N; induction N with
    | zero => intro _ h; omega
    | succ N ih =>
      intro i hi hlt
      have hnode := allSyms_ok i hlt
      simp only [checkSymNode] at hnode
      by_cases hi0 : i = 0
      · subst hi0
        simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hnode
        rw [hnode]
        refine ⟨rfl, by decide, ⟨o07F, o07F_hasPolar4, fun o => ?_⟩, fun w hw => ?_⟩
        · have hcomb : o07F o = Restriction.pull (matApplyVec 10 idRows10) (comb4 o07F (pow2 o.val)) := by
            funext x; simp only [Restriction.pull, matApplyVec_idRows10]
            rcases o with ⟨ov, hov⟩; match ov with | 0|1|2|3 => simp [comb4, pow2, b0, b1, b2, b3] | _ + 4 => omega
          have hmem : pow2 o.val ∈ ([1, 2, 4, 8] : List Nat) := by
            rcases o with ⟨ov, hov⟩; match ov with | 0|1|2|3 => simp [pow2] | _ + 4 => omega
          exact .base _ ⟨comb4 o07F (pow2 o.val), ⟨pow2 o.val, hmem, rfl⟩, hcomb⟩
        · rcases inSpan2_mem hw with rfl | rfl | rfl <;> decide
      · have hne : (i == 0) = false := beq_false_of_ne hi0
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnode
        obtain ⟨⟨hp_lt, hg_lt⟩, hrows⟩ := hnode
        obtain ⟨hPlen, hPbd, ⟨Gp, hGp_pol, hGp_aff⟩, hPspan⟩ :=
          ih (getSym i).parent (by omega) (by omega)
        obtain ⟨hGlen, hGbd, hGpol, hGspan⟩ := gen_sound (getSym i).genIdx hg_lt
        let A := (getSym (getSym i).parent).rows
        let B := (getGen (getSym i).genIdx).rows
        have hMlen : (getSym i).rows.length = 10 := by rw [hrows, List.length_map, hPlen]
        have hMbd : ∀ r ∈ (getSym i).rows, r < pow2 10 := by
          rw [hrows]; intro r hr; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr; exact actMat_lt_pow2_10 B hGbd a
        let G : Fin 4 → Signal (Vec 10) := fun o x =>
          let g := getGen (getSym i).genIdx
          let m := match o.val with | 0 => g.m0 | 1 => g.m1 | 2 => g.m2 | _ => g.m3
          comb4 Gp m (matApplyVec 10 B x)
        have hG_pol : HasPolar4 10 o07Pol G :=
          checkPolSym_sound 10 (by omega) o07Pol o07Pol_wf B _ _ _ _ hGpol Gp hGp_pol
        have hG_aff : ∀ o : Fin 4, Restriction.Aff (image (matApplyVec 10 (getSym i).rows) (outFam o07F [1, 2, 4, 8])) (G o) := by
          intro o
          let g := getGen (getSym i).genIdx
          let m := match o.val with | 0 => g.m0 | 1 => g.m1 | 2 => g.m2 | _ => g.m3
          have h1 : Restriction.Aff (outFam Gp [1, 2, 4, 8]) (comb4 Gp m) := aff_comb4_outFam Gp m
          have h2 : Restriction.Aff (image (matApplyVec 10 B) (outFam Gp [1, 2, 4, 8])) (G o) :=
            affPull (i := matApplyVec 10 B) (fun f hf => .base _ ⟨f, hf, rfl⟩) h1
          have hstep : ∀ f, image (matApplyVec 10 B) (outFam Gp [1, 2, 4, 8]) f →
              Restriction.Aff (image (matApplyVec 10 (getSym i).rows) (outFam o07F [1, 2, 4, 8])) f := by
            rintro _ ⟨_, ⟨m', hm', rfl⟩, rfl⟩
            have h3 : Restriction.Aff (image (matApplyVec 10 A) (outFam o07F [1, 2, 4, 8])) (comb4 Gp m') :=
              affPull (i := id) (by
                rintro _ ⟨m'', hm'', rfl⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm''
                rcases hm'' with rfl | rfl | rfl | rfl
                · have h0 : Restriction.pull id (comb4 Gp 1) = Gp 0 := funext (fun x => by simp [Restriction.pull, comb4, b0, b1, b2, b3])
                  rw [h0]; exact hGp_aff 0
                · have h1 : Restriction.pull id (comb4 Gp 2) = Gp 1 := funext (fun x => by simp [Restriction.pull, comb4, b0, b1, b2, b3])
                  rw [h1]; exact hGp_aff 1
                · have h2 : Restriction.pull id (comb4 Gp 4) = Gp 2 := funext (fun x => by simp [Restriction.pull, comb4, b0, b1, b2, b3])
                  rw [h2]; exact hGp_aff 2
                · have h3' : Restriction.pull id (comb4 Gp 8) = Gp 3 := funext (fun x => by simp [Restriction.pull, comb4, b0, b1, b2, b3])
                  rw [h3']; exact hGp_aff 3) (aff_comb4_outFam Gp m')
            exact affPull (i := matApplyVec 10 B) (by
              rintro _ ⟨t, ht, rfl⟩
              refine .base _ ⟨t, ht, ?_⟩
              funext x; simp only [Restriction.pull, hrows]
              rw [matApplyVec_compose A B hPlen hGlen hGbd x]) h3
          exact affPull (i := id) hstep h2
        refine ⟨hMlen, hMbd, ⟨G, hG_pol, hG_aff⟩, fun w hw => ?_⟩
        rw [hrows, actMat_compose A B hPlen hPbd hGlen hGbd w]
        exact hGspan _ (hPspan w hw)
  obtain ⟨hlen, hbd, ⟨G, hG_pol, hG_aff⟩, hspan⟩ := hstrong (sid + 1) sid (Nat.lt_succ_self sid) hsid
  refine ⟨hlen, hbd, fun o => ?_, hspan⟩
  have hdiff := aff_o07F_of_same_polar o07F_hasPolar4 hG_pol o
  have heq : o07F o = plus (plus (o07F o) (G o)) (G o) := by
    funext x; simp only [plus]; cases o07F o x <;> cases G o x <;> rfl
  rw [heq]
  exact .add (affPull (i := id) (fun f hf => .base f (Or.inl hf)) hdiff)
             (affPull (i := id) (fun f hf => .base f (Or.inr hf)) (hG_aff o))

private theorem decode_sym_emb {m k : Nat} {C : Family (Vec m)}
    (sid : Nat) (hsid : sid < numUsedSyms)
    (emb : Vec m → Vec 10)
    (hemb : ∀ i : Fin 10, Restriction.Aff C (fun y => emb y i))
    (prog : Restriction.Program k C (image (fun y => matApplyVec 10 (getSym sid).rows (emb y)) (outFam o07F [1, 2, 4, 8]))) :
    Restriction.Program k C (outFam (fun o => Restriction.pull emb (o07F o)) [1, 2, 4, 8]) := by
  have hsym := (sym_sound sid hsid).2.2.1
  apply decodeWithInputs prog
  rintro _ ⟨g, hg, rfl⟩
  have hcomb : ∀ o : Fin 4, Restriction.Aff
      (fun f => C f ∨ image (fun y => matApplyVec 10 (getSym sid).rows (emb y)) (outFam o07F [1, 2, 4, 8]) f)
      (Restriction.pull emb (o07F o)) := fun o =>
    affPull (i := emb) (by
      rintro f (⟨i, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact affPull (i := id) (fun u hu => .base u (Or.inl hu)) (hemb i)
      · exact .base _ (Or.inr ⟨t, ht, rfl⟩)) (hsym o)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · have h0 : comb4 (fun o => Restriction.pull emb (o07F o)) 1 = Restriction.pull emb (o07F 0) :=
      funext (fun x => by simp [comb4, b0, b1, b2, b3])
    rw [h0]; exact hcomb 0
  · have h1 : comb4 (fun o => Restriction.pull emb (o07F o)) 2 = Restriction.pull emb (o07F 1) :=
      funext (fun x => by simp [comb4, b0, b1, b2, b3])
    rw [h1]; exact hcomb 1
  · have h2 : comb4 (fun o => Restriction.pull emb (o07F o)) 4 = Restriction.pull emb (o07F 2) :=
      funext (fun x => by simp [comb4, b0, b1, b2, b3])
    rw [h2]; exact hcomb 2
  · have h3 : comb4 (fun o => Restriction.pull emb (o07F o)) 8 = Restriction.pull emb (o07F 3) :=
      funext (fun x => by simp [comb4, b0, b1, b2, b3])
    rw [h3]; exact hcomb 3

/-! ### 4. Affine Subspace Transport (`d = 1, 2, 3`) -/

private theorem dotVec_restrictVecEmb_linear (n w : Nat) (c : Bool) (y d : Vec (n - 1)) :
    restrictVecEmb n w c (xorVec y d) =
    xorVec (restrictVecEmb n w c y) (restrictVecEmb n w false d) := by
  let p := ctz11 w
  have hp_eq : ctz11 w = p := rfl
  funext i; simp only [restrictVecEmb, xorVec, hp_eq]
  by_cases hip : i.val = p
  · simp only [hip, beq_self_eq_true, ↓reduceIte, Bool.false_xor]
    have hfold : ∀ (L : List (Fin (n - 1))),
        L.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && xor (y j) (d j)) acc) false =
        xor (L.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && y j) acc) false)
            (L.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && d j) acc) false) := by
      intro L; induction L with
      | nil => rfl
      | cons j js ih =>
        simp only [List.foldr_cons, ih]
        generalize bit11 w (if j.val < p then j.val else j.val + 1) = bw
        generalize js.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && y j) acc) false = sy
        generalize js.foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && d j) acc) false = sd
        cases bw <;> cases y j <;> cases d j <;> cases sy <;> cases sd <;> rfl
    rw [hfold (List.finRange (n - 1))]
    generalize (List.finRange (n - 1)).foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && y j) acc) false = sy
    generalize (List.finRange (n - 1)).foldr (fun j acc => xor (bit11 w (if j.val < p then j.val else j.val + 1) && d j) acc) false = sd
    cases c <;> cases sy <;> cases sd <;> rfl
  · have hne : (i.val == p) = false := beq_false_of_ne hip
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    split <;> split <;> rfl

private theorem transport_d1_oracle {k : Nat} (w rep sid : Nat) (c : Bool)
    (hw0 : 0 < w) (hw : w < 1024) (hr0 : 0 < rep) (hr : rep < 1024)
    (hsid : sid < numUsedSyms) (hact : actMat (getSym sid).rows w = rep)
    (prog : Restriction.Program k
      (oracleInputs 9 [restrictForm 10 w 6, restrictForm 10 w 11])
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 w c) (o07F o)) [1, 2, 4, 8])) :
    Restriction.Program k
      (oracleInputs 9 [restrictForm 10 rep 6, restrictForm 10 rep 11])
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 rep c) (o07F o)) [1, 2, 4, 8]) := by
  obtain ⟨hMlen, hMbd, _, hMspan⟩ := sym_sound sid hsid
  let M := (getSym sid).rows
  let φ : Vec 9 → Vec 9 := fun y => dropCoord 10 (ctz11 w) (matApplyVec 10 M (restrictVecEmb 10 rep c y))
  have hφ_emb : ∀ y : Vec 9, restrictVecEmb 10 w c (φ y) = matApplyVec 10 M (restrictVecEmb 10 rep c y) := fun y => by
    apply restrictVecEmb_dropCoord 10 w (by omega) hw0 hw c
    rw [dotVec_matApplyVec 10 (by omega) M w _ hMlen hMbd, hact]
    exact dotVec_restrictVecEmb 10 rep (by omega) hr0 hr c y
  have hφ_aff : ∀ i : Fin 9, Restriction.Aff (oracleInputs 9 [restrictForm 10 rep 6, restrictForm 10 rep 11]) (fun y => φ y i) := fun i =>
    affPull (B := rawInputs 9) (i := id) (fun f hf => .base f (Or.inl hf))
      (affPull (B := rawInputs 10) (i := restrictVecEmb 10 rep c)
        (fun f hf => by obtain ⟨j, rfl⟩ := hf; exact restrictVecEmb_aff 10 rep c j)
        (affPull (B := rawInputs 10) (i := matApplyVec 10 M)
          (fun f hf => by obtain ⟨j, rfl⟩ := hf; exact matApplyVec_aff 10 M j)
          (dropCoord_aff 10 (ctz11 w) i)))
  have hp := programPull prog φ (C := oracleInputs 9 [restrictForm 10 rep 6, restrictForm 10 rep 11]) (by
    rintro f (⟨i, rfl⟩ | hinv)
    · exact hφ_aff i
    · refine .base _ (Or.inr fun y d hd => ?_)
      have hd6 := hd (restrictForm 10 rep 6) (.head _)
      have hd11 := hd (restrictForm 10 rep 11) (.tail _ (.head _))
      let z0 := restrictVecEmb 10 rep false d
      let d' := dropCoord 10 (ctz11 w) (matApplyVec 10 M z0)
      have hφ_xor : φ (xorVec y d) = xorVec (φ y) d' := by
        dsimp only [φ, d', z0]
        rw [dotVec_restrictVecEmb_linear 10 rep c y d, matApplyVec_add, dropCoord_xor]
      have hd'_emb : restrictVecEmb 10 w false d' = matApplyVec 10 M z0 := by
        apply restrictVecEmb_dropCoord 10 w (by omega) hw0 hw false
        rw [dotVec_matApplyVec 10 (by omega) M w z0 hMlen hMbd, hact]
        exact dotVec_restrictVecEmb 10 rep (by omega) hr0 hr false d
      have hz0_6 : dotVec 10 6 z0 = false := by
        have h := dotVec_pull_restrictVecEmb 10 rep 6 (by omega) hr0 hr false d
        simpa [z0, hd6] using h
      have hz0_11 : dotVec 10 11 z0 = false := by
        have h := dotVec_pull_restrictVecEmb 10 rep 11 (by omega) hr0 hr false d
        simpa [z0, hd11] using h
      have hcheck_span : ∀ s, inSpan2 6 11 s = true → dotVec 10 s z0 = false := fun s hs => by
        rcases inSpan2_mem hs with rfl | rfl | rfl
        · exact hz0_6
        · exact hz0_11
        · rw [dotVec_xor11_left 10 (by omega) 6 11, hz0_6, hz0_11]; rfl
      have hd'_orth : ∀ wf ∈ ([restrictForm 10 w 6, restrictForm 10 w 11] : List Nat), dotVec 9 wf d' = false := by
        intro wf hwf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
        rcases hwf with rfl | rfl
        · have h := dotVec_pull_restrictVecEmb 10 w 6 (by omega) hw0 hw false d'
          simp only [Bool.and_false, Bool.false_xor] at h
          rw [← h, hd'_emb, dotVec_matApplyVec 10 (by omega) M 6 z0 hMlen hMbd]
          exact hcheck_span _ (hMspan 6 (by decide))
        · have h := dotVec_pull_restrictVecEmb 10 w 11 (by omega) hw0 hw false d'
          simp only [Bool.and_false, Bool.false_xor] at h
          rw [← h, hd'_emb, dotVec_matApplyVec 10 (by omega) M 11 z0 hMlen hMbd]
          exact hcheck_span _ (hMspan 11 (by decide))
      change f (φ (xorVec y d)) = f (φ y)
      rw [hφ_xor]
      exact hinv (φ y) d' hd'_orth)
  apply decode_sym_emb sid hsid (restrictVecEmb 10 rep c) (fun i =>
    affPull (i := id) (fun f hf => .base f (Or.inl hf)) (restrictVecEmb_aff 10 rep c i))
  apply decode hp
  rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
  refine .base _ ⟨_, ⟨m, hm, rfl⟩, ?_⟩
  funext y; simp only [Restriction.pull, comb4, hφ_emb y]; rfl

private theorem transport_d1_raw {k : Nat} (w rep sid : Nat) (c : Bool)
    (hw0 : 0 < w) (hw : w < 1024) (hr0 : 0 < rep) (hr : rep < 1024)
    (hsid : sid < numUsedSyms) (hact : actMat (getSym sid).rows w = rep)
    (prog : Restriction.Program k (rawInputs 9)
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 w c) (o07F o)) [1, 2, 4, 8])) :
    Restriction.Program k (rawInputs 9)
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 rep c) (o07F o)) [1, 2, 4, 8]) := by
  obtain ⟨hMlen, hMbd, _, _⟩ := sym_sound sid hsid
  let M := (getSym sid).rows
  let φ : Vec 9 → Vec 9 := fun y => dropCoord 10 (ctz11 w) (matApplyVec 10 M (restrictVecEmb 10 rep c y))
  have hφ_emb : ∀ y : Vec 9, restrictVecEmb 10 w c (φ y) = matApplyVec 10 M (restrictVecEmb 10 rep c y) := fun y => by
    apply restrictVecEmb_dropCoord 10 w (by omega) hw0 hw c
    rw [dotVec_matApplyVec 10 (by omega) M w _ hMlen hMbd, hact]
    exact dotVec_restrictVecEmb 10 rep (by omega) hr0 hr c y
  have hp := programPull prog φ (C := rawInputs 9) (by
    rintro _ ⟨i, rfl⟩
    exact affPull (B := rawInputs 10) (i := restrictVecEmb 10 rep c)
      (fun f hf => by obtain ⟨j, rfl⟩ := hf; exact restrictVecEmb_aff 10 rep c j)
      (affPull (B := rawInputs 10) (i := matApplyVec 10 M)
        (fun f hf => by obtain ⟨j, rfl⟩ := hf; exact matApplyVec_aff 10 M j)
        (dropCoord_aff 10 (ctz11 w) i)))
  apply decode_sym_emb sid hsid (restrictVecEmb 10 rep c) (restrictVecEmb_aff 10 rep c)
  apply decode hp
  rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
  refine .base _ ⟨_, ⟨m, hm, rfl⟩, ?_⟩
  funext y; simp only [Restriction.pull, comb4, hφ_emb y]; rfl

private theorem transport_d2 {k : Nat} (w1 w2_9 a b b9 sid : Nat) (c1 c2 : Bool)
    (hw1_0 : 0 < w1) (hw1 : w1 < 1024) (hw2_0 : 0 < w2_9) (hw2 : w2_9 < 512)
    (ha0 : 0 < a) (ha : a < 1024) (_hb0 : 0 < b) (_hb : b < 1024)
    (hb9_eq : b9 = restrictForm 10 a b) (hb9_0 : 0 < b9) (hb9 : b9 < 512)
    (hsid : sid < numUsedSyms)
    (hm1 : inSpan2 a b (actMat (getSym sid).rows w1) = true)
    (hm2 : inSpan2 a b (actMat (getSym sid).rows (liftForm 10 w1 w2_9)) = true)
    (hne : actMat (getSym sid).rows w1 ≠ actMat (getSym sid).rows (liftForm 10 w1 w2_9))
    (prog : Restriction.Program k (rawInputs 8)
      (outFam (fun o => Restriction.pull (fun y => restrictVecEmb 10 w1 c1 (restrictVecEmb 9 w2_9 c2 y)) (o07F o)) [1, 2, 4, 8])) :
    ∃ ca cb : Bool,
      Restriction.Program k (rawInputs 8)
        (outFam (fun o => Restriction.pull (fun y => restrictVecEmb 10 a ca (restrictVecEmb 9 b9 cb y)) (o07F o)) [1, 2, 4, 8]) := by
  obtain ⟨hMlen, hMbd, _, _⟩ := sym_sound sid hsid
  let M := (getSym sid).rows
  have h2x2 : ∃ ca cb_full : Bool,
      (∀ z : Vec 10, dotVec 10 a z = ca → dotVec 10 b z = cb_full →
        dotVec 10 (actMat M w1) z = c1 ∧ dotVec 10 (actMat M (liftForm 10 w1 w2_9)) z = c2) := by
    rcases inSpan2_mem hm1 with h1 | h1 | h1 <;>
    rcases inSpan2_mem hm2 with h2 | h2 | h2
    · exact False.elim (hne (h1.trans h2.symm))
    · exact ⟨c1, c2, fun z ha' hb' => ⟨by rw [h1]; exact ha', by rw [h2]; exact hb'⟩⟩
    · exact ⟨c1, xor c1 c2, fun z ha' hb' => ⟨by rw [h1]; exact ha', by rw [h2, dotVec_xor11_left 10 (by omega), ha', hb']; cases c1 <;> cases c2 <;> rfl⟩⟩
    · exact ⟨c2, c1, fun z ha' hb' => ⟨by rw [h1]; exact hb', by rw [h2]; exact ha'⟩⟩
    · exact False.elim (hne (h1.trans h2.symm))
    · exact ⟨xor c1 c2, c1, fun z ha' hb' => ⟨by rw [h1]; exact hb', by rw [h2, dotVec_xor11_left 10 (by omega), ha', hb']; cases c1 <;> cases c2 <;> rfl⟩⟩
    · exact ⟨c2, xor c1 c2, fun z ha' hb' => ⟨by rw [h1, dotVec_xor11_left 10 (by omega), ha', hb']; cases c1 <;> cases c2 <;> rfl, by rw [h2]; exact ha'⟩⟩
    · exact ⟨xor c1 c2, c2, fun z ha' hb' => ⟨by rw [h1, dotVec_xor11_left 10 (by omega), ha', hb']; cases c1 <;> cases c2 <;> rfl, by rw [h2]; exact hb'⟩⟩
    · exact False.elim (hne (h1.trans h2.symm))
  obtain ⟨ca, cb_full, hsolve⟩ := h2x2
  let cb : Bool := xor cb_full (bit11 b (ctz11 a) && ca)
  refine ⟨ca, cb, ?_⟩
  let embT : Vec 8 → Vec 10 := fun y => restrictVecEmb 10 a ca (restrictVecEmb 9 b9 cb y)
  let φ : Vec 8 → Vec 8 := fun y => dropCoord 9 (ctz11 w2_9) (dropCoord 10 (ctz11 w1) (matApplyVec 10 M (embT y)))
  have hφ_emb : ∀ y : Vec 8,
      restrictVecEmb 10 w1 c1 (restrictVecEmb 9 w2_9 c2 (φ y)) = matApplyVec 10 M (embT y) := fun y => by
    have ha' : dotVec 10 a (embT y) = ca := dotVec_restrictVecEmb 10 a (by omega) ha0 ha ca _
    have hb' : dotVec 10 b (embT y) = cb_full := by
      dsimp only [embT]
      rw [dotVec_pull_restrictVecEmb 10 a b (by omega) ha0 ha ca _, ← hb9_eq,
          dotVec_restrictVecEmb 9 b9 (by omega) hb9_0 hb9 cb y]
      dsimp only [cb]; cases bit11 b (ctz11 a) <;> cases ca <;> cases cb_full <;> rfl
    obtain ⟨hw1_eq, hw2_eq⟩ := hsolve (embT y) ha' hb'
    have hdot1 : dotVec 10 w1 (matApplyVec 10 M (embT y)) = c1 := by
      rw [dotVec_matApplyVec 10 (by omega) M w1 _ hMlen hMbd]; exact hw1_eq
    have hdot2 : dotVec 9 w2_9 (dropCoord 10 (ctz11 w1) (matApplyVec 10 M (embT y))) = c2 := by
      rw [← dotVec_liftForm 10 w1 w2_9 (by omega) hw1_0 hw1,
          dotVec_matApplyVec 10 (by omega) M (liftForm 10 w1 w2_9) _ hMlen hMbd]
      exact hw2_eq
    dsimp only [φ]
    rw [restrictVecEmb_dropCoord 9 w2_9 (by omega) hw2_0 hw2 c2 _ hdot2,
        restrictVecEmb_dropCoord 10 w1 (by omega) hw1_0 hw1 c1 _ hdot1]
  have hembT_aff : ∀ i : Fin 10, Restriction.Aff (rawInputs 8) (fun y => embT y i) := fun i =>
    affPull (B := rawInputs 9) (i := restrictVecEmb 9 b9 cb)
      (fun f hf => by obtain ⟨j, rfl⟩ := hf; exact restrictVecEmb_aff 9 b9 cb j)
      (restrictVecEmb_aff 10 a ca i)
  have hp := programPull prog φ (C := rawInputs 8) (by
    rintro _ ⟨i, rfl⟩
    exact affPull (B := rawInputs 10) (i := embT)
      (fun f hf => by obtain ⟨j, rfl⟩ := hf; exact hembT_aff j)
      (affPull (B := rawInputs 10) (i := matApplyVec 10 M)
        (fun f hf => by obtain ⟨j, rfl⟩ := hf; exact matApplyVec_aff 10 M j)
        (affPull (B := rawInputs 9) (i := dropCoord 10 (ctz11 w1))
          (fun f hf => by obtain ⟨j, rfl⟩ := hf; exact dropCoord_aff 10 (ctz11 w1) j)
          (dropCoord_aff 9 (ctz11 w2_9) i))))
  apply decode_sym_emb sid hsid embT hembT_aff
  apply decode hp
  rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
  refine .base _ ⟨_, ⟨m, hm, rfl⟩, ?_⟩
  funext y; simp only [Restriction.pull, comb4, hφ_emb y]; rfl

private def dot3 (v : Nat) (x y z : Bool) : Bool :=
  xor (b0 v && x) (xor (b1 v && y) (b2 v && z))

private def solve3x3 (v1 v2 v3 : Nat) (c1 c2 c3 : Bool) : Bool × Bool × Bool :=
  if dot3 v1 false false false == c1 && dot3 v2 false false false == c2 && dot3 v3 false false false == c3 then (false, false, false)
  else if dot3 v1 false false true == c1 && dot3 v2 false false true == c2 && dot3 v3 false false true == c3 then (false, false, true)
  else if dot3 v1 false true false == c1 && dot3 v2 false true false == c2 && dot3 v3 false true false == c3 then (false, true, false)
  else if dot3 v1 false true true == c1 && dot3 v2 false true true == c2 && dot3 v3 false true true == c3 then (false, true, true)
  else if dot3 v1 true false false == c1 && dot3 v2 true false false == c2 && dot3 v3 true false false == c3 then (true, false, false)
  else if dot3 v1 true false true == c1 && dot3 v2 true false true == c2 && dot3 v3 true false true == c3 then (true, false, true)
  else if dot3 v1 true true false == c1 && dot3 v2 true true false == c2 && dot3 v3 true true false == c3 then (true, true, false)
  else (true, true, true)

private theorem solve3x3_ok : ∀ (v1 v2 v3 : Fin 8) (c1 c2 c3 : Bool),
    v1.val ≠ 0 → v2.val ≠ 0 → v3.val ≠ 0 →
    v1.val ≠ v2.val → v3.val ≠ v1.val → v3.val ≠ v2.val → v3.val ≠ xor4 v1.val v2.val →
    let s := solve3x3 v1.val v2.val v3.val c1 c2 c3
    dot3 v1.val s.1 s.2.1 s.2.2 = c1 ∧ dot3 v2.val s.1 s.2.1 s.2.2 = c2 ∧ dot3 v3.val s.1 s.2.1 s.2.2 = c3 := by
  decide

private theorem solve_3x3_f2 (v1 v2 v3 : Fin 8) (c1 c2 c3 : Bool)
    (h1 : v1.val ≠ 0) (h2 : v2.val ≠ 0) (h3 : v3.val ≠ 0)
    (h12 : v1.val ≠ v2.val) (h31 : v3.val ≠ v1.val) (h32 : v3.val ≠ v2.val) (h312 : v3.val ≠ xor4 v1.val v2.val) :
    ∃ x y z : Bool, dot3 v1.val x y z = c1 ∧ dot3 v2.val x y z = c2 ∧ dot3 v3.val x y z = c3 :=
  let s := solve3x3 v1.val v2.val v3.val c1 c2 c3
  ⟨s.1, s.2.1, s.2.2, solve3x3_ok v1 v2 v3 c1 c2 c3 h1 h2 h3 h12 h31 h32 h312⟩

private def span3Val (a b c : Nat) (v : Nat) : Nat :=
  match v with
  | 1 => a
  | 2 => b
  | 3 => xor11 a b
  | 4 => c
  | 5 => xor11 a c
  | 6 => xor11 b c
  | _ => xor11 (xor11 a b) c

private theorem inSpan3_to_fin8 (a b c m : Nat) (h : inSpan3 a b c m = true) :
    ∃ v : Fin 8, v.val ≠ 0 ∧ m = span3Val a b c v.val := by
  rcases inSpan3_mem h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨1, by omega⟩, by decide, rfl⟩
  · exact ⟨⟨2, by omega⟩, by decide, rfl⟩
  · exact ⟨⟨3, by omega⟩, by decide, rfl⟩
  · exact ⟨⟨4, by omega⟩, by decide, rfl⟩
  · exact ⟨⟨5, by omega⟩, by decide, rfl⟩
  · exact ⟨⟨6, by omega⟩, by decide, rfl⟩
  · exact ⟨⟨7, by omega⟩, by decide, rfl⟩

private theorem dotVec_span3Val (a b c : Nat) (v : Fin 8) (hv : v.val ≠ 0) (z : Vec 10) :
    dotVec 10 (span3Val a b c v.val) z = dot3 v.val (dotVec 10 a z) (dotVec 10 b z) (dotVec 10 c z) := by
  rcases v with ⟨vv, hvv⟩
  match vv with
  | 0 => exact False.elim (hv rfl)
  | 1 => simp [span3Val, dot3, b0, b1, b2]
  | 2 => simp [span3Val, dot3, b0, b1, b2]
  | 3 => simp [span3Val, dot3, b0, b1, b2, dotVec_xor11_left 10 (by omega)]
  | 4 => simp [span3Val, dot3, b0, b1, b2]
  | 5 => simp [span3Val, dot3, b0, b1, b2, dotVec_xor11_left 10 (by omega)]
  | 6 => simp [span3Val, dot3, b0, b1, b2, dotVec_xor11_left 10 (by omega)]
  | 7 =>
    simp only [span3Val, dot3, b0, b1, b2, dotVec_xor11_left 10 (by omega),
               Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Bool.true_and]
    cases dotVec 10 a z <;> cases dotVec 10 b z <;> cases dotVec 10 c z <;> rfl
  | _ + 8 => omega

private theorem span3Val_xor4 (a b c : Nat) (ha : a < 1024) (hb : b < 1024) (hc : c < 1024)
    (v1 v2 : Fin 8) (h1 : v1.val ≠ 0) (h2 : v2.val ≠ 0) (hne : v1.val ≠ v2.val) :
    span3Val a b c (xor4 v1.val v2.val) = xor11 (span3Val a b c v1.val) (span3Val a b c v2.val) := by
  have hlt_s : ∀ v : Fin 8, v.val ≠ 0 → span3Val a b c v.val < 1024 := fun ⟨vv, hvv⟩ hnz => by
    match vv with
    | 0 => exact False.elim (hnz rfl)
    | 1 => exact ha
    | 2 => exact hb
    | 3 => exact xor11_lt_pow2 10 a b (by omega) ha hb
    | 4 => exact hc
    | 5 => exact xor11_lt_pow2 10 a c (by omega) ha hc
    | 6 => exact xor11_lt_pow2 10 b c (by omega) hb hc
    | 7 => exact xor11_lt_pow2 10 _ c (by omega) (xor11_lt_pow2 10 a b (by omega) ha hb) hc
    | _ + 8 => omega
  have h3_lt : xor4 v1.val v2.val < 8 := by
    have hchk : ∀ x y : Fin 8, xor4 x.val y.val < 8 := by decide
    exact hchk v1 v2
  have h3_nz : xor4 v1.val v2.val ≠ 0 := by
    have hchk : ∀ x y : Fin 8, x.val ≠ y.val → xor4 x.val y.val ≠ 0 := by decide
    exact hchk v1 v2 hne
  have hltL : span3Val a b c (xor4 v1.val v2.val) < 2048 :=
    Nat.lt_of_lt_of_le (hlt_s ⟨xor4 v1.val v2.val, h3_lt⟩ h3_nz) (by omega)
  have hltR : xor11 (span3Val a b c v1.val) (span3Val a b c v2.val) < 2048 :=
    Nat.lt_of_lt_of_le (xor11_lt_pow2 10 _ _ (by omega) (hlt_s v1 h1) (hlt_s v2 h2)) (by change 1024 ≤ 2048; omega)
  apply eq_of_bit11_eq _ _ hltL hltR
  intro j hj
  by_cases hj10 : j < 10
  · have hL := dotVec_span3Val a b c ⟨xor4 v1.val v2.val, h3_lt⟩ h3_nz (basisVec 10 ⟨j, hj10⟩)
    have hR1 := dotVec_span3Val a b c v1 h1 (basisVec 10 ⟨j, hj10⟩)
    have hR2 := dotVec_span3Val a b c v2 h2 (basisVec 10 ⟨j, hj10⟩)
    rw [dotVec_basisVec] at hL hR1 hR2
    rw [bit11_xor11 _ _ j hj, hL, hR1, hR2]
    have hdot_xor : ∀ (x y : Fin 8) (p q r : Bool),
        dot3 (xor4 x.val y.val) p q r = xor (dot3 x.val p q r) (dot3 y.val p q r) := by decide
    exact hdot_xor v1 v2 _ _ _
  · have h10 : j = 10 := by omega
    subst h10
    rw [bit11_eq_false_of_lt_pow2 10 _ 10 (by omega) (hlt_s ⟨xor4 v1.val v2.val, h3_lt⟩ h3_nz) (Nat.le_refl 10),
        bit11_eq_false_of_lt_pow2 10 _ 10 (by omega) (xor11_lt_pow2 10 _ _ (by omega) (hlt_s v1 h1) (hlt_s v2 h2)) (Nat.le_refl 10)]

private theorem transport_d3 {k : Nat} (w1 w2 w2_9 w3_8 a b c b9 c8 sid : Nat) (c1 c2 c3 : Bool)
    (hw1_0 : 0 < w1) (hw1 : w1 < 1024) (hw2_9_0 : 0 < w2_9) (hw2_9 : w2_9 < 512)
    (hw2_9_eq : w2_9 = restrictForm 10 w1 w2)
    (hw3_8_0 : 0 < w3_8) (hw3_8 : w3_8 < 256)
    (ha0 : 0 < a) (ha : a < 1024) (_hb0 : 0 < b) (hb : b < 1024) (_hc0 : 0 < c) (hc : c < 1024)
    (hb9_eq : b9 = restrictForm 10 a b) (hb9_0 : 0 < b9) (hb9 : b9 < 512)
    (hc8_eq : c8 = restrictForm 9 b9 (restrictForm 10 a c)) (hc8_0 : 0 < c8) (hc8 : c8 < 256)
    (hsid : sid < numUsedSyms)
    (hm1 : inSpan3 a b c (actMat (getSym sid).rows w1) = true)
    (hm2 : inSpan3 a b c (actMat (getSym sid).rows w2) = true)
    (hm3 : inSpan3 a b c (actMat (getSym sid).rows (liftForm 10 w1 (liftForm 9 w2_9 w3_8))) = true)
    (hne12 : actMat (getSym sid).rows w1 ≠ actMat (getSym sid).rows w2)
    (hne31 : actMat (getSym sid).rows (liftForm 10 w1 (liftForm 9 w2_9 w3_8)) ≠ actMat (getSym sid).rows w1)
    (hne32 : actMat (getSym sid).rows (liftForm 10 w1 (liftForm 9 w2_9 w3_8)) ≠ actMat (getSym sid).rows w2)
    (hne312 : actMat (getSym sid).rows (liftForm 10 w1 (liftForm 9 w2_9 w3_8)) ≠
              xor11 (actMat (getSym sid).rows w1) (actMat (getSym sid).rows w2))
    (prog : Restriction.Program k (rawInputs 7)
      (outFam (fun o => Restriction.pull
        (fun y => restrictVecEmb 10 w1 c1 (restrictVecEmb 9 w2_9 c2 (restrictVecEmb 8 w3_8 c3 y))) (o07F o)) [1, 2, 4, 8])) :
    ∃ ca cb cc : Bool,
      Restriction.Program k (rawInputs 7)
        (outFam (fun o => Restriction.pull
          (fun y => restrictVecEmb 10 a ca (restrictVecEmb 9 b9 cb (restrictVecEmb 8 c8 cc y))) (o07F o)) [1, 2, 4, 8]) := by
  obtain ⟨hMlen, hMbd, _, _⟩ := sym_sound sid hsid
  let M := (getSym sid).rows
  let w3_10 := liftForm 10 w1 (liftForm 9 w2_9 w3_8)
  obtain ⟨v1, hv1_nz, hv1_eq⟩ := inSpan3_to_fin8 a b c _ hm1
  obtain ⟨v2, hv2_nz, hv2_eq⟩ := inSpan3_to_fin8 a b c _ hm2
  obtain ⟨v3, hv3_nz, hv3_eq⟩ := inSpan3_to_fin8 a b c _ hm3
  have h12 : v1.val ≠ v2.val := fun h => hne12 (by rw [hv1_eq, hv2_eq, h])
  have h31 : v3.val ≠ v1.val := fun h => hne31 (by rw [hv3_eq, hv1_eq, h])
  have h32 : v3.val ≠ v2.val := fun h => hne32 (by rw [hv3_eq, hv2_eq, h])
  have h312 : v3.val ≠ xor4 v1.val v2.val := fun h => hne312 (by
    rw [hv3_eq, hv1_eq, hv2_eq, h]; exact span3Val_xor4 a b c ha hb hc v1 v2 hv1_nz hv2_nz h12)
  let c2_full : Bool := xor (bit11 w2 (ctz11 w1) && c1) c2
  obtain ⟨ca, cb_full, cc_full, hs1, hs2, hs3⟩ :=
    solve_3x3_f2 v1 v2 v3 c1 c2_full c3 hv1_nz hv2_nz hv3_nz h12 h31 h32 h312
  let cb : Bool := xor cb_full (bit11 b (ctz11 a) && ca)
  let cc_mid : Bool := xor cc_full (bit11 c (ctz11 a) && ca)
  let cc : Bool := xor cc_mid (bit11 (restrictForm 10 a c) (ctz11 b9) && cb)
  refine ⟨ca, cb, cc, ?_⟩
  let embT : Vec 7 → Vec 10 := fun y => restrictVecEmb 10 a ca (restrictVecEmb 9 b9 cb (restrictVecEmb 8 c8 cc y))
  let φ : Vec 7 → Vec 7 := fun y =>
    dropCoord 8 (ctz11 w3_8) (dropCoord 9 (ctz11 w2_9) (dropCoord 10 (ctz11 w1) (matApplyVec 10 M (embT y))))
  have hφ_emb : ∀ y : Vec 7,
      restrictVecEmb 10 w1 c1 (restrictVecEmb 9 w2_9 c2 (restrictVecEmb 8 w3_8 c3 (φ y))) =
      matApplyVec 10 M (embT y) := fun y => by
    have ha' : dotVec 10 a (embT y) = ca := dotVec_restrictVecEmb 10 a (by omega) ha0 ha ca _
    have hb' : dotVec 10 b (embT y) = cb_full := by
      dsimp only [embT]
      rw [dotVec_pull_restrictVecEmb 10 a b (by omega) ha0 ha ca _, ← hb9_eq,
          dotVec_restrictVecEmb 9 b9 (by omega) hb9_0 hb9 cb _]
      dsimp only [cb]; cases bit11 b (ctz11 a) <;> cases ca <;> cases cb_full <;> rfl
    have hc' : dotVec 10 c (embT y) = cc_full := by
      dsimp only [embT]
      rw [dotVec_pull_restrictVecEmb 10 a c (by omega) ha0 ha ca _,
          dotVec_pull_restrictVecEmb 9 b9 (restrictForm 10 a c) (by omega) hb9_0 hb9 cb _, ← hc8_eq,
          dotVec_restrictVecEmb 8 c8 (by omega) hc8_0 hc8 cc y]
      dsimp only [cc, cc_mid]
      cases bit11 c (ctz11 a) <;> cases ca <;> cases bit11 (restrictForm 10 a c) (ctz11 b9) <;> cases cb <;> cases cc_full <;> rfl
    have hdot1 : dotVec 10 w1 (matApplyVec 10 M (embT y)) = c1 := by
      rw [dotVec_matApplyVec 10 (by omega) M w1 _ hMlen hMbd, hv1_eq, dotVec_span3Val a b c v1 hv1_nz, ha', hb', hc']
      exact hs1
    have hdot2_full : dotVec 10 w2 (matApplyVec 10 M (embT y)) = c2_full := by
      rw [dotVec_matApplyVec 10 (by omega) M w2 _ hMlen hMbd, hv2_eq, dotVec_span3Val a b c v2 hv2_nz, ha', hb', hc']
      exact hs2
    have hdot2 : dotVec 9 w2_9 (dropCoord 10 (ctz11 w1) (matApplyVec 10 M (embT y))) = c2 := by
      have hpull := dotVec_pull_restrictVecEmb 10 w1 w2 (by omega) hw1_0 hw1 c1 (dropCoord 10 (ctz11 w1) (matApplyVec 10 M (embT y)))
      rw [restrictVecEmb_dropCoord 10 w1 (by omega) hw1_0 hw1 c1 _ hdot1, hdot2_full, ← hw2_9_eq] at hpull
      dsimp only [c2_full] at hpull
      revert hpull
      generalize bit11 w2 (ctz11 w1) = bw; generalize dotVec 9 w2_9 (dropCoord 10 (ctz11 w1) (matApplyVec 10 M (embT y))) = r
      cases bw <;> cases c1 <;> cases c2 <;> cases r <;> decide
    have hdot3 : dotVec 8 w3_8 (dropCoord 9 (ctz11 w2_9) (dropCoord 10 (ctz11 w1) (matApplyVec 10 M (embT y)))) = c3 := by
      rw [← dotVec_liftForm 9 w2_9 w3_8 (by omega) hw2_9_0 hw2_9,
          ← dotVec_liftForm 10 w1 (liftForm 9 w2_9 w3_8) (by omega) hw1_0 hw1,
          dotVec_matApplyVec 10 (by omega) M w3_10 _ hMlen hMbd, hv3_eq,
          dotVec_span3Val a b c v3 hv3_nz, ha', hb', hc']
      exact hs3
    dsimp only [φ]
    rw [restrictVecEmb_dropCoord 8 w3_8 (by omega) hw3_8_0 hw3_8 c3 _ hdot3,
        restrictVecEmb_dropCoord 9 w2_9 (by omega) hw2_9_0 hw2_9 c2 _ hdot2,
        restrictVecEmb_dropCoord 10 w1 (by omega) hw1_0 hw1 c1 _ hdot1]
  have hembT_aff : ∀ i : Fin 10, Restriction.Aff (rawInputs 7) (fun y => embT y i) := fun i =>
    affPull (B := rawInputs 8) (i := restrictVecEmb 8 c8 cc)
      (fun f hf => by obtain ⟨j, rfl⟩ := hf; exact restrictVecEmb_aff 8 c8 cc j)
      (affPull (B := rawInputs 9) (i := restrictVecEmb 9 b9 cb)
        (fun f hf => by obtain ⟨j, rfl⟩ := hf; exact restrictVecEmb_aff 9 b9 cb j)
        (restrictVecEmb_aff 10 a ca i))
  have hp := programPull prog φ (C := rawInputs 7) (by
    rintro _ ⟨i, rfl⟩
    exact affPull (B := rawInputs 10) (i := embT)
      (fun f hf => by obtain ⟨j, rfl⟩ := hf; exact hembT_aff j)
      (affPull (B := rawInputs 10) (i := matApplyVec 10 M)
        (fun f hf => by obtain ⟨j, rfl⟩ := hf; exact matApplyVec_aff 10 M j)
        (affPull (B := rawInputs 9) (i := dropCoord 10 (ctz11 w1))
          (fun f hf => by obtain ⟨j, rfl⟩ := hf; exact dropCoord_aff 10 (ctz11 w1) j)
          (affPull (B := rawInputs 8) (i := dropCoord 9 (ctz11 w2_9))
            (fun f hf => by obtain ⟨j, rfl⟩ := hf; exact dropCoord_aff 9 (ctz11 w2_9) j)
            (dropCoord_aff 8 (ctz11 w3_8) i)))))
  apply decode_sym_emb sid hsid embT hembT_aff
  apply decode hp
  rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
  refine .base _ ⟨_, ⟨m, hm, rfl⟩, ?_⟩
  funext y; simp only [Restriction.pull, comb4, hφ_emb y]; rfl

/-! ### 5. Plane Normalization, Oracle Helpers, and `x0 = c` Private-Variable Reduction -/

private theorem xor11_pos_of_ne (u v : Nat) (hu : u < 2048) (hv : v < 2048) (hne : u ≠ v) :
    0 < xor11 u v := by
  by_cases h0 : xor11 u v = 0
  · exfalso; apply hne
    apply eq_of_bit11_eq u v hu hv
    intro i hi
    have hb := congrArg (fun x => bit11 x i) h0
    change bit11 (xor11 u v) i = bit11 0 i at hb
    rw [bit11_xor11 u v i hi] at hb
    have hz : bit11 0 i = false := by match i with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _ + 11 => omega
    rw [hz] at hb
    cases hu' : bit11 u i <;> cases hv' : bit11 v i <;> simp_all
  · omega

private theorem xor11_comm (a b : Nat) : xor11 a b = xor11 b a := by
  have hlt1 : xor11 a b < 2048 := by
    have h1 : ∀ (x : Bool) (c : Nat), (if x then c else 0) ≤ c := fun x c => by cases x <;> simp
    unfold xor11 pack11
    have := h1 (xor (b0 a) (b0 b)) 1; have := h1 (xor (b1 a) (b1 b)) 2; have := h1 (xor (b2 a) (b2 b)) 4
    have := h1 (xor (b3 a) (b3 b)) 8; have := h1 (xor (b4 a) (b4 b)) 16; have := h1 (xor (b5 a) (b5 b)) 32
    have := h1 (xor (b6 a) (b6 b)) 64; have := h1 (xor (b7 a) (b7 b)) 128; have := h1 (xor (b8 a) (b8 b)) 256
    have := h1 (xor (b9 a) (b9 b)) 512; have := h1 (xor (b10 a) (b10 b)) 1024; omega
  have hlt2 : xor11 b a < 2048 := by
    have h1 : ∀ (x : Bool) (c : Nat), (if x then c else 0) ≤ c := fun x c => by cases x <;> simp
    unfold xor11 pack11
    have := h1 (xor (b0 b) (b0 a)) 1; have := h1 (xor (b1 b) (b1 a)) 2; have := h1 (xor (b2 b) (b2 a)) 4
    have := h1 (xor (b3 b) (b3 a)) 8; have := h1 (xor (b4 b) (b4 a)) 16; have := h1 (xor (b5 b) (b5 a)) 32
    have := h1 (xor (b6 b) (b6 a)) 64; have := h1 (xor (b7 b) (b7 a)) 128; have := h1 (xor (b8 b) (b8 a)) 256
    have := h1 (xor (b9 b) (b9 a)) 512; have := h1 (xor (b10 b) (b10 a)) 1024; omega
  apply eq_of_bit11_eq _ _ hlt1 hlt2
  intro i hi; rw [bit11_xor11 a b i hi, bit11_xor11 b a i hi, Bool.xor_comm]

private theorem xor11_cancel_left (a b : Nat) (ha : a < 2048) (hb : b < 2048) :
    xor11 a (xor11 a b) = b := by
  have hlt : xor11 a (xor11 a b) < 2048 :=
    xor11_lt_pow2 11 a (xor11 a b) (Nat.le_refl 11) ha (xor11_lt_pow2 11 a b (Nat.le_refl 11) ha hb)
  apply eq_of_bit11_eq _ _ hlt hb
  intro i hi; rw [bit11_xor11 _ _ i hi, bit11_xor11 _ _ i hi]
  cases bit11 a i <;> cases bit11 b i <;> rfl

private theorem normalize_plane_pair (u v : Nat) (hu0 : 0 < u) (hu : u < 1024)
    (hv0 : 0 < v) (hv : v < 1024) (hne : u ≠ v) :
    ∃ a b : Nat, 0 < a ∧ a < b ∧ b < xor11 a b ∧
      (a = u ∨ a = v ∨ a = xor11 u v) ∧
      (b = u ∨ b = v ∨ b = xor11 u v) ∧
      inSpan2 a b u = true ∧ inSpan2 a b v = true := by
  let uv := xor11 u v
  have huv0 : 0 < uv := xor11_pos_of_ne u v (by omega) (by omega) hne
  have huv_lt : uv < 1024 := xor11_lt_pow2 10 u v (by omega) hu hv
  have huv_ne_u : uv ≠ u := fun h => by
    have h0 := xor11_cancel_left u v (by omega) (by omega)
    rw [show xor11 u v = uv from rfl, h] at h0
    have hself : xor11 u u = 0 := by
      apply eq_of_bit11_eq _ 0 (xor11_lt_pow2 11 u u (Nat.le_refl 11) (by change u < 2048; omega) (by change u < 2048; omega)) (by omega)
      intro i hi; rw [bit11_xor11 u u i hi, Bool.xor_self]
      match i with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _ + 11 => omega
    omega
  have huv_ne_v : uv ≠ v := fun h => by
    have h0 := xor11_cancel_left v u (by omega) (by omega)
    rw [xor11_comm v u, show xor11 u v = uv from rfl, h] at h0
    have hself : xor11 v v = 0 := by
      apply eq_of_bit11_eq _ 0 (xor11_lt_pow2 11 v v (Nat.le_refl 11) (by change v < 2048; omega) (by change v < 2048; omega)) (by omega)
      intro i hi; rw [bit11_xor11 v v i hi, Bool.xor_self]
      match i with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _ + 11 => omega
    omega
  have hx1 : xor11 u uv = v := xor11_cancel_left u v (by omega) (by omega)
  have hx2 : xor11 v uv = u := by rw [show uv = xor11 v u from xor11_comm u v]; exact xor11_cancel_left v u (by omega) (by omega)
  have hx3 : xor11 uv u = v := by rw [xor11_comm]; exact hx1
  have hx4 : xor11 uv v = u := by rw [xor11_comm]; exact hx2
  by_cases h1 : u < v
  · by_cases h2 : v < uv
    · exact ⟨u, v, hu0, h1, h2, Or.inl rfl, Or.inr (Or.inl rfl), by simp [inSpan2], by simp [inSpan2]⟩
    · by_cases h3 : u < uv
      · exact ⟨u, uv, hu0, h3, by rw [hx1]; omega, Or.inl rfl, Or.inr (Or.inr rfl), by simp [inSpan2], by simp [inSpan2, hx1]⟩
      · exact ⟨uv, u, huv0, by omega, by rw [hx3]; omega, Or.inr (Or.inr rfl), Or.inl rfl, by simp [inSpan2], by simp [inSpan2, hx3]⟩
  · by_cases h2 : u < uv
    · exact ⟨v, u, hv0, by omega, by rw [xor11_comm v u]; exact h2, Or.inr (Or.inl rfl), Or.inl rfl, by simp [inSpan2], by simp [inSpan2]⟩
    · by_cases h3 : v < uv
      · exact ⟨v, uv, hv0, h3, by rw [hx2]; omega, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by simp [inSpan2, hx2], by simp [inSpan2]⟩
      · exact ⟨uv, v, huv0, by omega, by rw [hx4]; omega, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by simp [inSpan2, hx4], by simp [inSpan2]⟩

private theorem oracleInputs_span2_le (n : Nat) (hn : n ≤ 11) (u1 u2 v1 v2 : Nat)
    (h1 : inSpan2 v1 v2 u1 = true) (h2 : inSpan2 v1 v2 u2 = true) :
    ∀ f, oracleInputs n [u1, u2] f → Restriction.Aff (oracleInputs n [v1, v2]) f := by
  rintro f (hf | hinv)
  · exact .base f (Or.inl hf)
  · refine .base f (Or.inr fun x d hd => hinv x d fun wf hwf => ?_)
    have hd1 := hd v1 (.head _)
    have hd2 := hd v2 (.tail _ (.head _))
    have hsp : ∀ w, inSpan2 v1 v2 w = true → dotVec n w d = false := fun w hw => by
      rcases inSpan2_mem hw with rfl | rfl | rfl
      · exact hd1
      · exact hd2
      · rw [dotVec_xor11_left n hn v1 v2, hd1, hd2]; rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
    rcases hwf with rfl | rfl
    · exact hsp wf h1
    · exact hsp wf h2

private theorem checkPeelRestrict_elim {n b k : Nat} (hn : n ≤ 11) (P Q : Pol4Data)
    (F : Fin 4 → Signal (Vec n)) (hpol : HasPolar4 n P F) (hwf : Pol4WF n P)
    (u v d w cm : Nat) (hu : u < pow2 n) (hv : v < pow2 n)
    (hw0 : 0 < w) (hw : w < pow2 n) (hw_in : inSpan2 u v w = true)
    (hcm0 : 0 < cm) (hcm : cm < 16)
    (hpr : checkPeelRestrict n P u v d w cm = true)
    (hres : checkRestrictPol n P Q w = true)
    (c : Cert4O) (hbnd : certOBound c = b) (hcert : checkCert4O (n - 1) Q [] 4 [1, 2, 4, 8] c = true)
    (prog : Restriction.Program k (oracleInputs n [u, v]) (outFam F [1, 2, 4, 8])) :
    b + 1 ≤ k := by
  simp only [checkPeelRestrict, Bool.and_eq_true, Bool.not_eq_true'] at hpr
  rcases hpr with ⟨⟨⟨⟨⟨hdu, hdv⟩, hr0⟩, hr1⟩, hr2⟩, hr3⟩
  have hany : b0 cm = true ∨ b1 cm = true ∨ b2 cm = true ∨ b3 cm = true := by
    have hchk : ∀ x : Fin 16, 0 < x.val → b0 x.val = true ∨ b1 x.val = true ∨ b2 x.val = true ∨ b3 x.val = true := by decide
    exact hchk ⟨cm, hcm⟩ hcm0
  obtain ⟨r, hkr, pr⟩ := peel_restrict_oracle_sound n hn P F hpol hwf u v w d hu hv hw0 hw
    (inSpan2_mem hw_in) hdu hdv (b0 cm) (b1 cm) (b2 cm) (b3 cm) hr0 hr1 hr2 hr3 hany prog
  obtain ⟨hQpol, hQwf⟩ := checkRestrictPol_sound n hn P Q w hw0 hw hwf hres F hpol false
  have pr' : Restriction.Program r (oracleInputs (n - 1) [])
      (outFam (fun o => Restriction.pull (restrictVecEmb n w false) (F o)) [1, 2, 4, 8]) :=
    decode (programPull pr id (C := oracleInputs (n - 1) []) (fun f hf => .base f (Or.inl hf)))
      (fun f hf => .base f ⟨f, hf, rfl⟩)
  have hlb := checkCert4O_sound (n - 1) (by omega) Q [] (fun _ h => by cases h) _ hQpol hQwf 4 [1, 2, 4, 8] c hcert pr'
  omega

private theorem program_raw_to_oracle0 {n k : Nat} {T : Family (Vec n)}
    (p : Restriction.Program k (rawInputs n) T) :
    Restriction.Program k (oracleInputs n []) T :=
  decode (programPull p id (C := oracleInputs n []) (fun f hf => .base f (Or.inl hf)))
    (fun f hf => .base f ⟨f, hf, rfl⟩)

private theorem program_oracle_rank1_to_raw {n k : Nat} (hn : n ≤ 11) (r1 r2 : Nat) {T : Family (Vec n)}
    (hr1 : r1 < pow2 n) (hr2 : r2 < pow2 n)
    (hdeg : r1 = 0 ∨ r2 = 0 ∨ r1 = r2)
    (p : Restriction.Program k (oracleInputs n [r1, r2]) T) :
    Restriction.Program k (rawInputs n) T := by
  have hle : ∃ r0 < pow2 n, ∀ wf ∈ ([r1, r2] : List Nat), wf = 0 ∨ wf = r0 := by
    rcases hdeg with rfl | rfl | rfl
    · exact ⟨r2, hr2, fun wf h => by simp at h; rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl⟩
    · exact ⟨r1, hr1, fun wf h => by simp at h; rcases h with rfl | rfl; exact Or.inr rfl; exact Or.inl rfl⟩
    · exact ⟨r1, hr1, fun wf h => by simp at h; rcases h with rfl | rfl <;> exact Or.inr rfl⟩
  obtain ⟨r0, hr0, hP⟩ := hle
  exact decode (programPull p id (C := rawInputs n) (oracleInputs_rank1_aff n hn r0 [r1, r2] hr0 hP))
    (fun f hf => .base f ⟨f, hf, rfl⟩)

/-- **Private-Variable + Single-Column Oracle Lower Bound at `x0 = c` (`w = 64`):**
    Even with the combined oracle `[restrictForm 10 64 6, restrictForm 10 64 11, restrictForm 10 64 128]`
    (both `s`-plane AND `x1`), `O07|_{x0 = c}` requires at least `6` AND gates:
    peel private `b` (+1) and private `d` (+1), then invoke `SingleColOracleLower.o07_single_col_lower` (+4)! -/
theorem o07_claim3B_x0_lower (c : Bool) {k : Nat}
    (prog : Restriction.Program k
      (oracleInputs 9 [restrictForm 10 64 6, restrictForm 10 64 11, restrictForm 10 64 128])
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 64 c) (o07F o)) [1, 2, 4, 8])) :
    6 ≤ k := by
  -- Note: restrictForm 10 64 6 = 6, restrictForm 10 64 11 = 11, restrictForm 10 64 128 = 64!
  have hrf6 : restrictForm 10 64 6 = 6 := rfl
  have hrf11 : restrictForm 10 64 11 = 11 := rfl
  have hrf128 : restrictForm 10 64 128 = 64 := rfl
  rw [hrf6, hrf11, hrf128] at prog
  -- Step 1: Strip the affine term `c && a` from `o0` and `c && c_mat` from `o1` via `decodeWithInputs`
  let F9 : Fin 4 → Signal (Vec 9) := fun o => Restriction.pull (restrictVecEmb 10 64 c) (o07F o)
  have hR64 : ∀ (y : Vec 9),
      restrictVecEmb 10 64 c y 0 = y 0 ∧ restrictVecEmb 10 64 c y 1 = y 1 ∧
      restrictVecEmb 10 64 c y 2 = y 2 ∧ restrictVecEmb 10 64 c y 3 = y 3 ∧
      restrictVecEmb 10 64 c y 4 = y 4 ∧ restrictVecEmb 10 64 c y 5 = y 5 ∧
      restrictVecEmb 10 64 c y 6 = c ∧ restrictVecEmb 10 64 c y 7 = y 6 ∧
      restrictVecEmb 10 64 c y 8 = y 7 ∧ restrictVecEmb 10 64 c y 9 = y 8 := fun y => by
    have hctz : ctz11 64 = 6 := rfl
    have hfin9 : List.finRange 9 =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
         ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩] := rfl
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
    change xor c ((List.finRange 9).foldr
      (fun j acc => xor (bit11 64 (if j.val < 6 then j.val else j.val + 1) && y j) acc) false) = c
    rw [hfin9]
    simp only [List.foldr_cons, List.foldr_nil, Nat.reduceLT, ↓reduceIte, Nat.reduceAdd,
               bit11, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9,
               Nat.reduceMod, Nat.reduceDiv, Nat.reduceBEq, Bool.false_and, Bool.xor_false]
  -- Embed `((u : Vec 6, x1 : Bool), (b, d)) ↦ Vec 9` where:
  --   u = (a', b', c', d', y0, y1), be = b ^^ b', al = d ^^ d' ^^ be, a = a' ^^ al, c_mat = c' ^^ be!
  let U := Vec 6 × Bool
  let K : Family U := fun f =>
    (∃ g, oracleInputs 6 [6, 11] g ∧ f = fun ux => g ux.1) ∨
    f = (fun ux => ux.2) ∨
    (∃ φ : Bool × Bool × Bool → Bool,
      f = fun ux => φ (xor (ux.1 1) (ux.1 2), xor (ux.1 0) (xor (ux.1 1) (ux.1 3)), ux.2))
  let emb1 : (U × Bool) × Bits 1 → Vec 9 := fun ⟨⟨⟨u, x1⟩, d⟩, (b, _)⟩ i =>
    match i.val with
    | 0 => xor (xor (u 0) (u 3)) (xor (u 1) (xor b d)) -- a = a' ^^ d' ^^ b' ^^ b ^^ d
    | 1 => b                                           -- b
    | 2 => xor (u 2) (xor (u 1) b)                     -- c = c' ^^ b' ^^ b
    | 3 => d                                           -- d
    | 4 => xor (u 3) (xor (u 1) (xor b d))             -- al = d' ^^ b' ^^ b ^^ d
    | 5 => xor (u 1) b                                 -- be = b' ^^ b
    | 6 => x1                                          -- x1
    | 7 => u 4                                         -- y0
    | _ => u 5                                         -- y1
  let K1 : Family (U × Bool) := fun f => (∃ g, K g ∧ f = fun w => g w.1) ∨ f = (fun w => w.2)
  have hdot9 : ∀ (w : Nat) (y : Vec 9),
      dotVec 9 w y =
      xor (b0 w && y 0) (xor (b1 w && y 1) (xor (b2 w && y 2) (xor (b3 w && y 3)
        (xor (b4 w && y 4) (xor (b5 w && y 5) (xor (b6 w && y 6) (xor (b7 w && y 7) (b8 w && y 8)))))))) := fun w y => by
    have hfin9 : List.finRange 9 =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
         ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩] := rfl
    unfold dotVec; rw [hfin9]
    simp only [List.foldr_cons, List.foldr_nil, bit11, Bool.xor_false]
    rfl
  have hinv_emb1 : ∀ (f : Signal (Vec 9)),
      (∀ x v : Vec 9, (∀ w ∈ ([6, 11, 64] : List Nat), dotVec 9 w v = false) → f (xorVec x v) = f x) →
      ∃ φ : Bool × Bool × Bool → Bool,
        Restriction.pull emb1 f = fun q =>
          φ (xor (q.1.1.1 1) (q.1.1.1 2), xor (q.1.1.1 0) (xor (q.1.1.1 1) (q.1.1.1 3)), q.1.1.2) := by
    intro f hinv
    refine ⟨fun ⟨s1, s2, sx⟩ => f (fun i => match i.val with | 0 => s2 | 2 => s1 | 6 => sx | _ => false), ?_⟩
    funext ⟨⟨⟨u, x1⟩, d⟩, (b, _)⟩
    let z := emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩
    let z0 : Vec 9 := fun i => match i.val with
      | 0 => xor (u 0) (xor (u 1) (u 3))
      | 2 => xor (u 1) (u 2)
      | 6 => x1
      | _ => false
    have hdiff : z = xorVec z0 (xorVec z0 z) := by
      funext i; simp only [xorVec]; cases z0 i <;> cases z i <;> rfl
    have horth : ∀ w ∈ ([6, 11, 64] : List Nat), dotVec 9 w (xorVec z0 z) = false := by
      intro w hw
      rw [dotVec_xor_right]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · rw [hdot9, hdot9]
        simp only [z0, z, emb1, b0, b1, b2, b3, b4, b5, b6, b7, b8,
                   Nat.reduceMod, Nat.reduceDiv, Nat.reduceBEq, beq_self_eq_true,
                   Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_false]
        cases u 1 <;> cases u 2 <;> cases b <;> rfl
      · rw [hdot9, hdot9]
        simp only [z0, z, emb1, b0, b1, b2, b3, b4, b5, b6, b7, b8,
                   Nat.reduceMod, Nat.reduceDiv, Nat.reduceBEq, beq_self_eq_true,
                   Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_false]
        cases u 0 <;> cases u 1 <;> cases u 3 <;> cases b <;> cases d <;> rfl
      · rw [hdot9, hdot9]
        simp only [z0, z, emb1, b0, b1, b2, b3, b4, b5, b6, b7, b8,
                   Nat.reduceMod, Nat.reduceDiv, Nat.reduceBEq, beq_self_eq_true,
                   Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_false]
        cases x1 <;> rfl
    change f z = f z0
    rw [hdiff]
    exact hinv z0 (xorVec z0 z) horth
  -- Pull `prog` along `emb1` into `Mixed 1 K1`
  have hK1_u : ∀ j : Fin 6, Restriction.Aff (Mixed 1 K1) (fun q : (U × Bool) × Bits 1 => q.1.1.1 j) := fun j =>
    .base _ ⟨fun w => w.1.1 j, zero 1, .signal (Or.inl ⟨_, Or.inl ⟨fun u => u j, Or.inl ⟨j, rfl⟩, rfl⟩, rfl⟩),
      funext (fun ⟨_, _⟩ => by simp [mix, dot_zero])⟩
  have hK1_x1 : Restriction.Aff (Mixed 1 K1) (fun q : (U × Bool) × Bits 1 => q.1.1.2) :=
    .base _ ⟨fun w => w.1.2, zero 1, .signal (Or.inl ⟨_, Or.inr (Or.inl rfl), rfl⟩),
      funext (fun ⟨_, _⟩ => by simp [mix, dot_zero])⟩
  have hK1_d : Restriction.Aff (Mixed 1 K1) (fun q : (U × Bool) × Bits 1 => q.1.2) :=
    .base _ ⟨fun w => w.2, zero 1, .signal (Or.inr rfl),
      funext (fun ⟨_, _⟩ => by simp [mix, dot_zero])⟩
  have hK1_b : Restriction.Aff (Mixed 1 K1) (fun q : (U × Bool) × Bits 1 => q.2.1) :=
    .base _ ⟨fun _ => false, (true, ()), .const false,
      funext (fun ⟨_, (b, _)⟩ => by simp [mix, dot])⟩
  have hp1_pull := programPull prog emb1 (C := Mixed 1 K1) (by
    rintro f (⟨i, rfl⟩ | hinv)
    · rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 => exact .add (.add (hK1_u 0) (hK1_u 3)) (.add (hK1_u 1) (.add hK1_b hK1_d))
      | 1 => exact hK1_b
      | 2 => exact .add (hK1_u 2) (.add (hK1_u 1) hK1_b)
      | 3 => exact hK1_d
      | 4 => exact .add (hK1_u 3) (.add (hK1_u 1) (.add hK1_b hK1_d))
      | 5 => exact .add (hK1_u 1) hK1_b
      | 6 => exact hK1_x1
      | 7 => exact hK1_u 4
      | 8 => exact hK1_u 5
      | _ + 9 => omega
    · obtain ⟨φ, hφ⟩ := hinv_emb1 f hinv
      rw [hφ]
      exact .base _ ⟨fun w => φ (xor (w.1.1 1) (w.1.1 2), xor (w.1.1 0) (xor (w.1.1 1) (w.1.1 3)), w.1.2),
        zero 1, .signal (Or.inl ⟨_, Or.inr (Or.inr ⟨φ, rfl⟩), rfl⟩),
        funext (fun ⟨_, _⟩ => by simp [mix, dot_zero])⟩)
  -- Decode the 4 cleaned outputs: `b && x1`, `d && x1`, `ayF 0 u`, `ayF 1 u`!
  let t0 : (U × Bool) × Bits 1 → Bool := fun q => target 1 (fun _ => false) (fun w => (w.1.2, ())) q.1 q.2
  let t1 : (U × Bool) × Bits 1 → Bool := fun q => q.1.2 && q.1.1.2
  let t2 : (U × Bool) × Bits 1 → Bool := fun q => ayF 0 q.1.1.1
  let t3 : (U × Bool) × Bits 1 → Bool := fun q => ayF 1 q.1.1.1
  let outs1 : List ((U × Bool) × Bits 1 → Bool) := [t0, t1, t2, t3]
  have hp1_dec : Restriction.Program k (Mixed 1 K1) (fun f => f ∈ outs1) := by
    apply decodeWithInputs hp1_pull
    intro f hf
    have hF_pull : ∀ o : Fin 4, Restriction.Aff
        (fun g => Mixed 1 K1 g ∨ image emb1 (outFam F9 [1, 2, 4, 8]) g)
        (Restriction.pull emb1 (F9 o)) := fun o => by
      have hcomb : F9 o = comb4 F9 (pow2 o.val) := funext (fun y => by
        rcases o with ⟨ov, hov⟩; match ov with | 0|1|2|3 => simp [comb4, pow2, b0, b1, b2, b3] | _ + 4 => omega)
      have hmem : pow2 o.val ∈ ([1, 2, 4, 8] : List Nat) := by
        rcases o with ⟨ov, hov⟩; match ov with | 0|1|2|3 => simp [pow2] | _ + 4 => omega
      exact .base _ (Or.inr ⟨F9 o, ⟨pow2 o.val, hmem, hcomb⟩, rfl⟩)
    have hM1 : ∀ s, Restriction.Aff (Mixed 1 K1) s →
        Restriction.Aff (fun g => Mixed 1 K1 g ∨ image emb1 (outFam F9 [1, 2, 4, 8]) g) s := fun s hs =>
      affPull (i := id) (fun g hg => .base g (Or.inl hg)) hs
    simp only [outs1, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · have heq : t0 = plus (Restriction.pull emb1 (F9 0))
          (fun q => c && (emb1 q 0)) := funext (fun ⟨⟨⟨u, x1⟩, d⟩, (b, _)⟩ => by
        have hr := hR64 (emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩)
        simp only [t0, target, dot, plus, Restriction.pull, F9, o07F, hr.1, hr.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1]
        have he0 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 0 = xor (xor (u 0) (u 3)) (xor (u 1) (xor b d)) := rfl
        have he1 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 1 = b := rfl
        have he6 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 6 = x1 := rfl
        rw [he0, he1, he6]
        cases c <;> cases xor (xor (u 0) (u 3)) (xor (u 1) (xor b d)) <;> cases b <;> cases x1 <;> rfl)
      rw [heq]; refine .add (hF_pull 0) ?_
      cases c
      · simpa using (Restriction.Aff.konst false)
      · have h0 : (fun q => true && emb1 q 0) =
            plus (plus (fun q => q.1.1.1 0) (fun q => q.1.1.1 3))
                 (plus (fun q => q.1.1.1 1) (plus (fun q => q.2.1) (fun q => q.1.2))) :=
          funext (fun ⟨⟨⟨u, x1⟩, d⟩, (b, _)⟩ => by
            have he0 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 0 = xor (xor (u 0) (u 3)) (xor (u 1) (xor b d)) := rfl
            simp [he0, plus])
        rw [h0]; exact hM1 _ (.add (.add (hK1_u 0) (hK1_u 3)) (.add (hK1_u 1) (.add hK1_b hK1_d)))
    · have heq : t1 = plus (Restriction.pull emb1 (F9 1))
          (fun q => c && (emb1 q 2)) := funext (fun ⟨⟨⟨u, x1⟩, d⟩, (b, _)⟩ => by
        have hr := hR64 (emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩)
        simp only [t1, plus, Restriction.pull, F9, o07F, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1]
        have he2 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 2 = xor (u 2) (xor (u 1) b) := rfl
        have he3 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 3 = d := rfl
        have he6 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 6 = x1 := rfl
        rw [he2, he3, he6]
        cases c <;> cases xor (u 2) (xor (u 1) b) <;> cases d <;> cases x1 <;> rfl)
      rw [heq]; refine .add (hF_pull 1) ?_
      cases c
      · simpa using (Restriction.Aff.konst false)
      · have h2 : (fun q => true && emb1 q 2) =
            plus (fun q => q.1.1.1 2) (plus (fun q => q.1.1.1 1) (fun q => q.2.1)) :=
          funext (fun ⟨⟨⟨u, x1⟩, d⟩, (b, _)⟩ => by
            have he2 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 2 = xor (u 2) (xor (u 1) b) := rfl
            simp [he2, plus])
        rw [h2]; exact hM1 _ (.add (hK1_u 2) (.add (hK1_u 1) hK1_b))
    · have heq : t2 = Restriction.pull emb1 (F9 2) := funext (fun ⟨⟨⟨u, x1⟩, d⟩, (b, _)⟩ => by
        have hr := hR64 (emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩)
        change xor (u 0 && u 4) (u 1 && u 5) =
          xor (xor (restrictVecEmb 10 64 c (emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩) 0) (restrictVecEmb 10 64 c (emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩) 4) &&
               restrictVecEmb 10 64 c (emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩) 8)
              (xor (restrictVecEmb 10 64 c (emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩) 1) (restrictVecEmb 10 64 c (emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩) 5) &&
               restrictVecEmb 10 64 c (emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩) 9)
        rw [hr.1, hr.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2]
        have he0 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 0 = xor (xor (u 0) (u 3)) (xor (u 1) (xor b d)) := rfl
        have he1 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 1 = b := rfl
        have he4 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 4 = xor (u 3) (xor (u 1) (xor b d)) := rfl
        have he5 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 5 = xor (u 1) b := rfl
        have he7 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 7 = u 4 := rfl
        have he8 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 8 = u 5 := rfl
        rw [he0, he1, he4, he5, he7, he8]
        have h1 : xor (xor (xor (u 0) (u 3)) (xor (u 1) (xor b d))) (xor (u 3) (xor (u 1) (xor b d))) = u 0 := by
          cases u 0 <;> cases u 1 <;> cases u 3 <;> cases b <;> cases d <;> rfl
        have h2 : xor b (xor (u 1) b) = u 1 := by cases u 1 <;> cases b <;> rfl
        rw [h1, h2])
      rw [heq]; exact hF_pull 2
    · have heq : t3 = Restriction.pull emb1 (F9 3) := funext (fun ⟨⟨⟨u, x1⟩, d⟩, (b, _)⟩ => by
        have hr := hR64 (emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩)
        change xor (u 2 && u 4) (u 3 && u 5) =
          xor (xor (restrictVecEmb 10 64 c (emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩) 2) (restrictVecEmb 10 64 c (emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩) 5) &&
               restrictVecEmb 10 64 c (emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩) 8)
              (xor (xor (restrictVecEmb 10 64 c (emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩) 3) (restrictVecEmb 10 64 c (emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩) 4))
                   (restrictVecEmb 10 64 c (emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩) 5) &&
               restrictVecEmb 10 64 c (emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩) 9)
        rw [hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2]
        have he2 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 2 = xor (u 2) (xor (u 1) b) := rfl
        have he3 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 3 = d := rfl
        have he4 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 4 = xor (u 3) (xor (u 1) (xor b d)) := rfl
        have he5 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 5 = xor (u 1) b := rfl
        have he7 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 7 = u 4 := rfl
        have he8 : emb1 ⟨⟨⟨u, x1⟩, d⟩, (b, ())⟩ 8 = u 5 := rfl
        rw [he2, he3, he4, he5, he7, he8]
        have h1 : xor (xor (u 2) (xor (u 1) b)) (xor (u 1) b) = u 2 := by cases u 2 <;> cases u 1 <;> cases b <;> rfl
        have h2 : xor (xor d (xor (u 3) (xor (u 1) (xor b d)))) (xor (u 1) b) = u 3 := by
          cases d <;> cases u 3 <;> cases u 1 <;> cases b <;> rfl
        rw [h1, h2])
      rw [heq]; exact hF_pull 3
  -- Eliminate private `b` (+1 gate!)
  have hsurj1 : ∀ t : Bits 1, ∃ w : U × Bool, (w.1.2, ()) = t := fun ⟨bv, _⟩ =>
    ⟨((zeroVec 6, bv), false), rfl⟩
  obtain ⟨r1, sec1, hkr1, pr1⟩ := eliminate_section k 1 K1 (fun _ => false) (fun w => (w.1.2, ()))
    hsurj1 outs1 (.head _) (program_to_pv hp1_dec)
  -- Step 2: Eliminate private `d` (+1 gate!)
  let emb2 : U × Bits 1 → U × Bool := fun ⟨ux, (d, _)⟩ => (ux, d)
  let s1 : U × Bits 1 → Bool := fun q => target 1 (fun _ => false) (fun ux => (ux.2, ())) q.1 q.2
  let s2 : U × Bits 1 → Bool := fun q => ayF 0 q.1.1
  let s3 : U × Bits 1 → Bool := fun q => ayF 1 q.1.1
  let outs2 : List (U × Bits 1 → Bool) := [s1, s2, s3]
  have hp2_pull := programPull (pv_to_program pr1) emb2 (C := Mixed 1 K) (by
    rintro f (⟨g, hg, rfl⟩ | rfl)
    · exact .base _ ⟨g, zero 1, .signal hg, funext (fun ⟨_, _⟩ => by simp [Restriction.pull, emb2, mix, dot_zero])⟩
    · exact .base _ ⟨fun _ => false, (true, ()), .const false,
        funext (fun ⟨_, (d, _)⟩ => by simp [Restriction.pull, emb2, mix, dot])⟩)
  have hp2_dec : Restriction.Program r1 (Mixed 1 K) (fun f => f ∈ outs2) := by
    apply decode hp2_pull
    intro f hf
    simp only [outs2, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine .base _ ⟨_, List.mem_map.mpr ⟨t1, by simp [outs1], rfl⟩, funext (fun ⟨⟨u, x1⟩, (d, _)⟩ => ?_)⟩
      simp [s1, t1, target, dot, Restriction.pull, PrivateVariables.pull, liftSection, emb2, Bool.and_comm]
    · refine .base _ ⟨_, List.mem_map.mpr ⟨t2, by simp [outs1], rfl⟩, rfl⟩
    · refine .base _ ⟨_, List.mem_map.mpr ⟨t3, by simp [outs1], rfl⟩, rfl⟩
  have hsurj2 : ∀ t : Bits 1, ∃ ux : U, (ux.2, ()) = t := fun ⟨bv, _⟩ => ⟨(zeroVec 6, bv), rfl⟩
  obtain ⟨r2, sec2, hkr2, pr2⟩ := eliminate_section r1 1 K (fun _ => false) (fun ux => (ux.2, ()))
    hsurj2 outs2 (.head _) (program_to_pv hp2_dec)
  -- Step 3: Set `x1 := false` and invoke `o07_single_col_lower` (+4 gates!)
  let emb3 : Vec 6 → U := fun u => (u, false)
  have hp3 := programPull (pv_to_program pr2) emb3 (C := oracleInputs 6 [6, 11]) (by
    rintro f (⟨g, hg, rfl⟩ | rfl | ⟨φ, rfl⟩)
    · exact .base g hg
    · exact .konst false
    · refine .base _ (Or.inr fun u d hd => ?_)
      have hd6 := hd 6 (.head _)
      have hd11 := hd 11 (.tail _ (.head _))
      have hfin6 : List.finRange 6 =
          [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := rfl
      simp only [dotVec, hfin6, List.foldr_cons, List.foldr_nil, bit11, b0, b1, b2, b3, b4, b5,
                 Nat.reduceMod, Nat.reduceDiv, Nat.reduceBEq, beq_self_eq_true,
                 Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_false] at hd6 hd11
      change φ (xor (xor (u 1) (d 1)) (xor (u 2) (d 2)),
                xor (xor (u 0) (d 0)) (xor (xor (u 1) (d 1)) (xor (u 3) (d 3))), false) =
             φ (xor (u 1) (u 2), xor (u 0) (xor (u 1) (u 3)), false)
      have hxor2 : ∀ a1 a2 b1 b2 : Bool, xor b1 b2 = false → xor (xor a1 b1) (xor a2 b2) = xor a1 a2 := by decide
      have hxor3 : ∀ a1 a2 a3 b1 b2 b3 : Bool, xor b1 (xor b2 b3) = false →
          xor (xor a1 b1) (xor (xor a2 b2) (xor a3 b3)) = xor a1 (xor a2 a3) := by decide
      rw [hxor2 (u 1) (u 2) (d 1) (d 2) hd6, hxor3 (u 0) (u 1) (u 3) (d 0) (d 1) (d 3) hd11])
  have hp_scol : Restriction.Program r2 (oracleInputs 6 [6, 11]) (outFam ayF [1, 2]) := by
    apply decode hp3
    rintro _ ⟨m, hm, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · refine .base _ ⟨_, List.mem_map.mpr ⟨s2, by simp [outs2], rfl⟩, funext (fun u => ?_)⟩
      simp [comb4, s2, b0, b1, b2, b3, Restriction.pull, PrivateVariables.pull, liftSection, emb3]
    · refine .base _ ⟨_, List.mem_map.mpr ⟨s3, by simp [outs2], rfl⟩, funext (fun u => ?_)⟩
      simp [comb4, s3, b0, b1, b2, b3, Restriction.pull, PrivateVariables.pull, liftSection, emb3]
  have h4 := o07_single_col_lower hp_scol
  omega

/-! ### 6. Level-3, Level-2, Claim 3B, and Claim 1 Lower Bounds -/

theorem o07_d3_lower (id3 : Nat) (hid3 : id3 < numD3Orbs) (ca cb cc : Bool) {k : Nat}
    (prog : Restriction.Program k (rawInputs 7)
      (outFam (fun o => Restriction.pull
        (fun y => restrictVecEmb 10 (getD3 id3).a ca (restrictVecEmb 9 (getD3 id3).b9 cb (restrictVecEmb 8 (getD3 id3).c8 cc y)))
        (o07F o)) [1, 2, 4, 8])) : 5 ≤ k := by
  have hchk := allD3_ok id3 hid3
  let e := getD3 id3
  simp only [checkD3Entry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha⟩, hb0⟩, hb⟩, hc0⟩, hc⟩, hb9eq⟩, hb90⟩, hb9⟩, hc8eq⟩, hc80⟩, hc8⟩, hq1⟩, hq2⟩, hq3⟩, hbd⟩, hcert⟩
  obtain ⟨hp1, hwf1⟩ := checkRestrictPol_sound 10 (by omega) o07Pol e.q1 e.a ha0 ha o07Pol_wf hq1 o07F o07F_hasPolar4 ca
  obtain ⟨hp2, hwf2⟩ := checkRestrictPol_sound 9 (by omega) e.q1 e.q2 e.b9 hb90 hb9 hwf1 hq2 _ hp1 cb
  obtain ⟨hp3, hwf3⟩ := checkRestrictPol_sound 8 (by omega) e.q2 e.q3 e.c8 hc80 hc8 hwf2 hq3 _ hp2 cc
  have hlb := checkCert4O_sound 7 (by omega) e.q3 [] (fun _ h => by cases h) _ hp3 hwf3 4 [1, 2, 4, 8] e.cert hcert
    (program_raw_to_oracle0 prog)
  rw [hbd] at hlb; omega

theorem o07_d2_lower (id2 : Nat) (hid2 : id2 < numD2Orbs) (ca cb : Bool) :
    ∀ {k : Nat},
      Restriction.Program k (rawInputs 8)
        (outFam (fun o => Restriction.pull
          (fun y => restrictVecEmb 10 (getD2 id2).a ca (restrictVecEmb 9 (getD2 id2).b9 cb y))
          (o07F o)) [1, 2, 4, 8]) → 6 ≤ k := by
  have hchk := allD2_ok id2 hid2
  let e := getD2 id2
  simp only [O07ColCheck.checkD2Entry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha⟩, hb0⟩, hb⟩, hb9eq⟩, hb90⟩, hb9⟩, hq1⟩, hq2⟩, hrest⟩
  obtain ⟨hp1, hwf1⟩ := checkRestrictPol_sound 10 (by omega) o07Pol e.q1 e.a ha0 ha o07Pol_wf hq1 o07F o07F_hasPolar4 ca
  obtain ⟨hp2, hwf2⟩ := checkRestrictPol_sound 9 (by omega) e.q1 e.q2 e.b9 hb90 hb9 hwf1 hq2 _ hp1 cb
  cases hd0 : (getD2 id2).isD0 with
  | true =>
    simp only [hd0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hrest
    intro k prog
    have hlb := checkCert4O_sound 8 (by omega) e.q2 [] (fun _ h => by cases h) _ hp2 hwf2 4 [1, 2, 4, 8] e.cert hrest.2
      (program_raw_to_oracle0 prog)
    rw [hrest.1] at hlb; omega
  | false =>
    simp only [hd0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrest
    rcases hrest with ⟨⟨hnorms, hprows⟩, hallp⟩
    let F8 : Fin 4 → Signal (Vec 8) := fun o =>
      Restriction.pull (fun y => restrictVecEmb 10 e.a ca (restrictVecEmb 9 e.b9 cb y)) (o07F o)
    have hkill_w : ∀ {m : Nat} (w : Nat) (cw : Bool), 0 < w → w < 256 → treeLookup e.route2 8 w ≠ 0 →
        Restriction.Program m (rawInputs 7) (image (restrictVecEmb 8 w cw) (outFam F8 [1, 2, 4, 8])) → 5 ≤ m := by
      intro m w cw hw0 hw hnz pm
      have hnorm := checkRangeBin_sound (checkRoute2Norm e.a e.b e.b9 e.route2) 8 1 256 w (by decide) hnorms hw0 hw
      have hnz' : (treeLookup e.route2 8 w == 0) = false := beq_false_of_ne hnz
      simp only [checkRoute2Norm, hnz', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hnorm
      rcases hnorm with ⟨⟨⟨⟨⟨⟨⟨⟨hid3, hsid⟩, hma⟩, hmb⟩, hmw⟩, hmab⟩, hmwa⟩, hmwb⟩, hmwab⟩
      let id3 := treeLookup e.route2 8 w / 2048 - 1
      let sid := treeLookup e.route2 8 w % 2048
      have hd3chk := allD3_ok id3 hid3
      simp only [checkD3Entry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd3chk
      rcases hd3chk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hda0, hda⟩, hdb0⟩, hdb⟩, hdc0⟩, hdc⟩, hdb9eq⟩, hdb90⟩, hdb9⟩, hdc8eq⟩, hdc80⟩, hdc8⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      have pm' : Restriction.Program m (rawInputs 7)
          (outFam (fun o => Restriction.pull
            (fun y => restrictVecEmb 10 e.a ca (restrictVecEmb 9 e.b9 cb (restrictVecEmb 8 w cw y))) (o07F o)) [1, 2, 4, 8]) :=
        decode pm (by rintro _ ⟨g, hg, rfl⟩; exact .base _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩)
      obtain ⟨ca', cb', cc', pm''⟩ := transport_d3 e.a e.b e.b9 w (getD3 id3).a (getD3 id3).b (getD3 id3).c
        (getD3 id3).b9 (getD3 id3).c8 sid ca cb cw ha0 ha hb90 hb9 hb9eq hw0 hw
        hda0 hda hdb0 hdb hdc0 hdc hdb9eq hdb90 hdb9 hdc8eq hdc80 hdc8 hsid
        hma hmb hmw hmab hmwa hmwb hmwab pm'
      exact o07_d3_lower id3 hid3 ca' cb' cc' pm''
    have hkill_plane : ∀ {m : Nat} (w1 w2 : Nat), 0 < w1 → w1 < 256 → 0 < w2 → w2 < 256 → w1 ≠ w2 →
        treeLookup e.route2 8 w1 = 0 → treeLookup e.route2 8 w2 = 0 → treeLookup e.route2 8 (xor11 w1 w2) = 0 →
        Restriction.Program m (oracleInputs 8 [w1, w2]) (outFam F8 [1, 2, 4, 8]) → 5 ≤ m := by
      intro m w1 w2 hw10 hw1 hw20 hw2 hne hz1 hz2 hz3 pm
      obtain ⟨a, b, ha0', hab, hbab, ha_in, hb_in, hu_sp, hv_sp⟩ :=
        normalize_plane_pair w1 w2 hw10 (by omega) hw20 (by omega) hne
      have ha_lt : a < 256 := by rcases ha_in with rfl | rfl | rfl; exact hw1; exact hw2; exact xor11_lt_pow2 8 w1 w2 (by omega) hw1 hw2
      have hb_lt : b < 256 := by rcases hb_in with rfl | rfl | rfl; exact hw1; exact hw2; exact xor11_lt_pow2 8 w1 w2 (by omega) hw1 hw2
      have hza : treeLookup e.route2 8 a = 0 := by rcases ha_in with rfl | rfl | rfl; exact hz1; exact hz2; exact hz3
      have hzb : treeLookup e.route2 8 b = 0 := by rcases hb_in with rfl | rfl | rfl; exact hz1; exact hz2; exact hz3
      have hzab : treeLookup e.route2 8 (xor11 a b) = 0 := by
        have hab_in : xor11 a b = w1 ∨ xor11 a b = w2 ∨ xor11 a b = xor11 w1 w2 := by
          rcases ha_in with ha_eq | ha_eq | ha_eq <;> rcases hb_in with hb_eq | hb_eq | hb_eq <;> rw [ha_eq, hb_eq]
          · omega
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl (xor11_cancel_left w1 w2 (by omega) (by omega)))
          · exact Or.inr (Or.inr (xor11_comm w2 w1))
          · omega
          · rw [xor11_comm w1 w2]; exact Or.inl (xor11_cancel_left w2 w1 (by omega) (by omega))
          · rw [xor11_comm]; exact Or.inr (Or.inl (xor11_cancel_left w1 w2 (by omega) (by omega)))
          · rw [xor11_comm, xor11_comm w1 w2]; exact Or.inl (xor11_cancel_left w2 w1 (by omega) (by omega))
          · omega
        rcases hab_in with h | h | h <;> rw [h]
        · exact hz1
        · exact hz2
        · exact hz3
      have hrow := checkRangeBin_sound (checkRoute2PlaneRow e.route2 e.planes2) 8 1 256 a (by decide) hprows ha0' ha_lt
      simp only [checkRoute2PlaneRow, hza, beq_self_eq_true, ↓reduceIte] at hrow
      have hcell := checkRangeBin_sound _ 8 (a + 1) 256 b (by change 256 - (a + 1) ≤ 256; omega) hrow (by omega) hb_lt
      simp only [hbab, hzb, hzab, beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte, hasPlane2, List.any_eq_true,
                 Bool.and_eq_true, beq_iff_eq] at hcell
      obtain ⟨p, hp_mem, hpu, hpv⟩ := hcell
      have hp_ok := List.all_eq_true.mp hallp p hp_mem
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hp_ok
      rcases hp_ok with ⟨⟨⟨⟨⟨hpu0, hpu_lt⟩, hpv0⟩, hpv_lt⟩, hpne⟩, hpr_chk⟩
      have pm' : Restriction.Program m (oracleInputs 8 [p.u, p.v]) (outFam F8 [1, 2, 4, 8]) :=
        decode (programPull pm id (C := oracleInputs 8 [p.u, p.v])
          (oracleInputs_span2_le 8 (by omega) w1 w2 p.u p.v (by simpa [hpu, hpv] using hu_sp) (by simpa [hpu, hpv] using hv_sp)))
          (fun f hf => .base f ⟨f, hf, rfl⟩)
      cases hpr : p.isPR with
      | true =>
        simp only [hpr, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpr_chk
        rcases hpr_chk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hprW0, hprW⟩, hprWin⟩, hprD0⟩, hprD⟩, hprCm0⟩, hprCm⟩, hchkPR⟩, hchkRes⟩, hbd⟩, hcert⟩
        exact checkPeelRestrict_elim (n := 8) (b := 4) (by omega) e.q2 p.prQ F8 hp2 hwf2 p.u p.v p.prD p.prW p.prCm
          hpu_lt hpv_lt hprW0 hprW hprWin hprCm0 hprCm hchkPR hchkRes p.cert hbd hcert pm'
      | false =>
        simp only [hpr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hpr_chk
        have hlb := checkCert4O_sound 8 (by omega) e.q2 [p.u, p.v]
          (fun wf hwf => by simp at hwf; rcases hwf with rfl | rfl; exact hpu_lt; exact hpv_lt)
          F8 hp2 hwf2 4 [1, 2, 4, 8] p.cert hpr_chk.2 pm'
        rw [hpr_chk.1] at hlb; omega
    intro k; induction k with
    | zero =>
      intro p0
      by_cases h1 : treeLookup e.route2 8 1 ≠ 0
      · have h5 := hkill_w 1 false (by decide) (by decide) h1
          (programPull p0 (restrictVecEmb 8 1 false) (C := rawInputs 7)
            (fun _ hf => by obtain ⟨i, rfl⟩ := hf; exact restrictVecEmb_aff 8 1 false i))
        omega
      · by_cases h2 : treeLookup e.route2 8 2 ≠ 0
        · have h5 := hkill_w 2 false (by decide) (by decide) h2
            (programPull p0 (restrictVecEmb 8 2 false) (C := rawInputs 7)
              (fun _ hf => by obtain ⟨i, rfl⟩ := hf; exact restrictVecEmb_aff 8 2 false i))
          omega
        · by_cases h3 : treeLookup e.route2 8 3 ≠ 0
          · have h5 := hkill_w 3 false (by decide) (by decide) h3
              (programPull p0 (restrictVecEmb 8 3 false) (C := rawInputs 7)
                (fun _ hf => by obtain ⟨i, rfl⟩ := hf; exact restrictVecEmb_aff 8 3 false i))
            omega
          · have hz1 : treeLookup e.route2 8 1 = 0 := Classical.byContradiction h1
            have hz2 : treeLookup e.route2 8 2 = 0 := Classical.byContradiction h2
            have hz3 : treeLookup e.route2 8 (xor11 1 2) = 0 := Classical.byContradiction h3
            have h5 := hkill_plane 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) hz1 hz2 hz3
              (decode (programPull p0 id (C := oracleInputs 8 [1, 2]) (fun f hf => .base f (Or.inl hf)))
                (fun f hf => .base f ⟨f, hf, rfl⟩))
            omega
    | succ m ih =>
      intro pm
      rcases peel_first_gate_raw 8 (by omega) pm with hprev | ⟨w1, w2, c1, c2, hw10, hw1, hw20, hw2, hne, hor, hp1', hp2', hp3'⟩
      · have := ih hprev; omega
      · by_cases hk1 : treeLookup e.route2 8 w1 ≠ 0
        · have := hkill_w w1 c1 hw10 hw1 hk1 hp1'; omega
        · by_cases hk2 : treeLookup e.route2 8 w2 ≠ 0
          · have := hkill_w w2 c2 hw20 hw2 hk2 hp2'; omega
          · by_cases hk3 : treeLookup e.route2 8 (xor11 w1 w2) ≠ 0
            · have hw30 := xor11_pos_of_ne w1 w2 (by change w1 < 256 at hw1; omega) (by change w2 < 256 at hw2; omega) hne
              have hw3 := xor11_lt_pow2 8 w1 w2 (by omega) hw1 hw2
              have := hkill_w (xor11 w1 w2) _ hw30 hw3 hk3 hp3'; omega
            · have h5 := hkill_plane w1 w2 hw10 hw1 hw20 hw2 hne
                (Classical.byContradiction hk1) (Classical.byContradiction hk2) (Classical.byContradiction hk3) hor
              omega

private theorem claim3B_covers_rids : ∀ r : Fin 11, ∃ e ∈ claim3BList, e.rid = r.val := by decide

theorem o07_claim3B_rep (e : Claim3BEntry) (hmem : e ∈ claim3BList) (c : Bool) {k : Nat}
    (prog : Restriction.Program k
      (oracleInputs 9 [restrictForm 10 e.rep 6, restrictForm 10 e.rep 11])
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 e.rep c) (o07F o)) [1, 2, 4, 8])) :
    6 ≤ k := by
  have hchk := List.all_eq_true.mp allClaim3B_ok e hmem
  simp only [checkClaim3BEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hrid, hrepeq⟩, hrep0⟩, hrep⟩, hq1⟩, hrest⟩
  obtain ⟨hp1, hwf1⟩ := checkRestrictPol_sound 10 (by omega) o07Pol e.q1 e.rep hrep0 hrep o07Pol_wf hq1 o07F o07F_hasPolar4 c
  let r1 := restrictForm 10 e.rep 6
  let r2 := restrictForm 10 e.rep 11
  have hr1_lt : r1 < 512 := restrictForm_lt 10 e.rep 6 (by omega) hrep0 hrep
  have hr2_lt : r2 < 512 := restrictForm_lt 10 e.rep 11 (by omega) hrep0 hrep
  by_cases hk0 : e.kind = 0
  · simp only [hk0, ↓reduceIte] at hrest
    by_cases hnd : r1 ≠ 0 ∧ r2 ≠ 0 ∧ r1 ≠ r2
    · have hcond : ((restrictForm 10 e.rep 6 != 0) = true ∧ (restrictForm 10 e.rep 11 != 0) = true) ∧
          (restrictForm 10 e.rep 6 != restrictForm 10 e.rep 11) = true := by
        simp only [bne_iff_ne]; exact ⟨⟨hnd.1, hnd.2.1⟩, hnd.2.2⟩
      simp only [hcond, Bool.and_eq_true, beq_iff_eq] at hrest
      have hlb := checkCert4O_sound 9 (by omega) e.q1 [r1, r2]
        (fun wf hwf => by simp at hwf; rcases hwf with rfl | rfl; exact hr1_lt; exact hr2_lt)
        _ hp1 hwf1 4 [1, 2, 4, 8] e.cert hrest.2 prog
      rw [hrest.1] at hlb; omega
    · have hdeg : r1 = 0 ∨ r2 = 0 ∨ r1 = r2 := by
        by_cases h1 : r1 = 0; · exact Or.inl h1
        by_cases h2 : r2 = 0; · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr (Classical.byContradiction fun h3 => hnd ⟨h1, h2, h3⟩))
      have hcond : ¬ (((restrictForm 10 e.rep 6 != 0) = true ∧ (restrictForm 10 e.rep 11 != 0) = true) ∧
          (restrictForm 10 e.rep 6 != restrictForm 10 e.rep 11) = true) := by
        simp only [bne_iff_ne]; intro ⟨⟨h1, h2⟩, h3⟩; exact hnd ⟨h1, h2, h3⟩
      simp only [hcond, Bool.and_eq_true, beq_iff_eq] at hrest
      have praw := program_oracle_rank1_to_raw (n := 9) (by omega) r1 r2 hr1_lt hr2_lt hdeg prog
      have hlb := checkCert4O_sound 9 (by omega) e.q1 [] (fun _ h => by cases h) _ hp1 hwf1 4 [1, 2, 4, 8] e.cert hrest.2
        (program_raw_to_oracle0 praw)
      rw [hrest.1] at hlb; omega
  · simp only [hk0, ↓reduceIte] at hrest
    by_cases hk1 : e.kind = 1
    · simp only [hk1, ↓reduceIte, beq_iff_eq] at hrest
      have prog' : Restriction.Program k
          (oracleInputs 9 [restrictForm 10 64 6, restrictForm 10 64 11, restrictForm 10 64 128])
          (outFam (fun o => Restriction.pull (restrictVecEmb 10 64 c) (o07F o)) [1, 2, 4, 8]) := by
        rw [hrest] at prog
        refine decode (programPull prog id (C := oracleInputs 9 [restrictForm 10 64 6, restrictForm 10 64 11, restrictForm 10 64 128]) ?_)
          (fun f hf => .base f ⟨f, hf, rfl⟩)
        rintro f (hf | hinv)
        · exact .base f (Or.inl hf)
        · exact .base f (Or.inr fun x d hd => hinv x d fun wf hwf => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
            rcases hwf with rfl | rfl
            · exact hd _ (.head _)
            · exact hd _ (.tail _ (.head _)))
      exact o07_claim3B_x0_lower c prog'
    · simp only [hk1, ↓reduceIte] at hrest
      by_cases hk2 : e.kind = 2
      · simp only [hk2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
        rcases hrest with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hprW0, hprW⟩, hprWin⟩, hprD0⟩, hprD⟩, hprCm0⟩, hprCm⟩, hchkPR⟩, hchkRes⟩, hbd⟩, hcert⟩
        exact checkPeelRestrict_elim (n := 9) (b := 5) (by omega) e.q1 e.prQ _ hp1 hwf1 r1 r2 e.prD e.prW e.prCm
          hr1_lt hr2_lt hprW0 hprW hprWin hprCm0 hprCm hchkPR hchkRes e.cert hbd hcert prog
      · simp only [hk2, ↓reduceIte] at hrest
        by_cases hk3 : e.kind = 3
        · simp only [hk3, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hrest
          rcases hrest with ⟨⟨⟨⟨⟨⟨⟨hw20, hw2⟩, hw2in⟩, hd2id⟩, hsid⟩, hmr⟩, hmw⟩, hne⟩
          -- Restrict by e.colW2 (in span(r1, r2)) → collapses oracle to rank ≤ 1!
          have hp8_or := programPull prog (restrictVecEmb 9 e.colW2 false)
            (C := oracleInputs 8 ([r1, r2].map (restrictForm 9 e.colW2)))
            (pull_oracleInputs_restrict 9 e.colW2 (by omega) hw20 hw2 false [r1, r2])
          have hdeg : restrictForm 9 e.colW2 r1 = 0 ∨ restrictForm 9 e.colW2 r2 = 0 ∨
              restrictForm 9 e.colW2 r1 = restrictForm 9 e.colW2 r2 := by
            have hrf_self : restrictForm 9 e.colW2 e.colW2 = 0 := by
              have hlt := restrictForm_lt 9 e.colW2 e.colW2 (by omega) hw20 hw2
              apply eq_of_bit11_eq _ 0 (by change _ < 256 at hlt; omega) (by omega)
              intro i hi
              by_cases hin : i < 8
              · rw [restrictForm_bit 9 e.colW2 e.colW2 (by omega) hw20 hw2 ⟨i, hin⟩]
                have ⟨_, hpb⟩ := bit11_ctz11 9 e.colW2 (by omega) hw20 hw2
                dsimp only; rw [hpb, Bool.true_and, Bool.xor_self]
                match i with | 0|1|2|3|4|5|6|7 => rfl | _ + 8 => omega
              · rw [bit11_eq_false_of_lt_pow2 8 _ i (by omega) hlt (by omega)]
                match i with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _ + 11 => omega
            rcases inSpan2_mem hw2in with h | h | h
            · left; change restrictForm 9 e.colW2 (restrictForm 10 e.rep 6) = 0; rw [← h]; exact hrf_self
            · right; left; change restrictForm 9 e.colW2 (restrictForm 10 e.rep 11) = 0; rw [← h]; exact hrf_self
            · right; right
              have hl1 := restrictForm_lt 9 e.colW2 r1 (by omega) hw20 hw2
              have hl2 := restrictForm_lt 9 e.colW2 r2 (by omega) hw20 hw2
              apply eq_of_bit11_eq _ _ (by change _ < 256 at hl1; omega) (by change _ < 256 at hl2; omega)
              intro i hi
              by_cases hin : i < 8
              · rw [restrictForm_bit 9 e.colW2 r1 (by omega) hw20 hw2 ⟨i, hin⟩,
                    restrictForm_bit 9 e.colW2 r2 (by omega) hw20 hw2 ⟨i, hin⟩]
                dsimp only
                have ⟨hp_lt', hp_bit'⟩ := bit11_ctz11 9 e.colW2 (by omega) hw20 hw2
                have horig : (if i < ctz11 e.colW2 then i else i + 1) < 11 := by split <;> omega
                have hbitw : bit11 e.colW2 (if i < ctz11 e.colW2 then i else i + 1) =
                    xor (bit11 r1 (if i < ctz11 e.colW2 then i else i + 1)) (bit11 r2 (if i < ctz11 e.colW2 then i else i + 1)) := by
                  have hb := bit11_xor11 r1 r2 (if i < ctz11 e.colW2 then i else i + 1) horig
                  rw [← h] at hb; exact hb
                have hpc : bit11 e.colW2 (ctz11 e.colW2) = xor (bit11 r1 (ctz11 e.colW2)) (bit11 r2 (ctz11 e.colW2)) := by
                  have hltp : ctz11 e.colW2 < 11 := by omega
                  have hb := bit11_xor11 r1 r2 (ctz11 e.colW2) hltp
                  rw [← h] at hb; exact hb
                rw [hbitw]
                rw [hpc] at hp_bit'
                revert hp_bit'
                generalize bit11 r1 (ctz11 e.colW2) = u1; generalize bit11 r2 (ctz11 e.colW2) = u2
                generalize bit11 r1 (if i < ctz11 e.colW2 then i else i + 1) = v1
                generalize bit11 r2 (if i < ctz11 e.colW2 then i else i + 1) = v2
                cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> decide
              · rw [bit11_eq_false_of_lt_pow2 8 _ i (by omega) hl1 (by omega),
                    bit11_eq_false_of_lt_pow2 8 _ i (by omega) hl2 (by omega)]
          have hp8_raw : Restriction.Program k (rawInputs 8)
              (outFam (fun o => Restriction.pull (fun y => restrictVecEmb 10 e.rep c (restrictVecEmb 9 e.colW2 false y)) (o07F o)) [1, 2, 4, 8]) :=
            decode (program_oracle_rank1_to_raw (n := 8) (by omega) _ _
              (restrictForm_lt 9 e.colW2 r1 (by omega) hw20 hw2) (restrictForm_lt 9 e.colW2 r2 (by omega) hw20 hw2)
              hdeg hp8_or)
              (by rintro _ ⟨m, hm, rfl⟩; exact .base _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩)
          have hd2chk := allD2_ok e.colD2Id hd2id
          simp only [O07ColCheck.checkD2Entry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd2chk
          rcases hd2chk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hda0, hda⟩, hdb0⟩, hdb⟩, hdb9eq⟩, hdb90⟩, hdb9⟩, _⟩, _⟩, _⟩
          obtain ⟨ca', cb', hp8_t⟩ := transport_d2 e.rep e.colW2 (getD2 e.colD2Id).a (getD2 e.colD2Id).b
            (getD2 e.colD2Id).b9 e.colSym c false hrep0 hrep hw20 hw2 hda0 hda hdb0 hdb hdb9eq hdb90 hdb9 hsid
            hmr hmw hne hp8_raw
          exact o07_d2_lower e.colD2Id hd2id ca' cb' hp8_t
        · simp only [hk3, ↓reduceIte] at hrest; exact False.elim (Bool.false_ne_true hrest)

theorem o07_claim3B_lower (w : Nat) (hw0 : 0 < w) (hw : w < 1024) (c : Bool) {k : Nat}
    (prog : Restriction.Program k
      (oracleInputs 9 [restrictForm 10 w 6, restrictForm 10 w 11])
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 w c) (o07F o)) [1, 2, 4, 8])) :
    6 ≤ k := by
  have horb := allOrb1_ok w hw0 hw
  simp only [checkOrb1Entry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at horb
  rcases horb with ⟨⟨hrid, hsid⟩, hact⟩
  let rid := treeLookup orb1Tree 10 w / 2048
  let sid := treeLookup orb1Tree 10 w % 2048
  obtain ⟨e, he_mem, he_rid⟩ := claim3B_covers_rids ⟨rid, hrid⟩
  have hchk := List.all_eq_true.mp allClaim3B_ok e he_mem
  simp only [checkClaim3BEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨_, hrep_eq⟩, hrep0⟩, hrep⟩, _⟩, _⟩
  rw [he_rid] at hrep_eq
  rw [hrep_eq] at hact
  have prog' := transport_d1_oracle w e.rep sid c hw0 hw hrep0 hrep hsid hact prog
  exact o07_claim3B_rep e he_mem c prog'

private theorem claim1_covers_rids : ∀ r : Fin 11,
    reps1.getD r.val 0 ≠ 6 → reps1.getD r.val 0 ≠ 64 → ∃ e ∈ claim1List, e.rid = r.val := by decide

theorem o07_claim1_rep (e : Claim1Entry) (hmem : e ∈ claim1List) (c : Bool) :
    ∀ {k : Nat},
      Restriction.Program k (rawInputs 9)
        (outFam (fun o => Restriction.pull (restrictVecEmb 10 e.rep c) (o07F o)) [1, 2, 4, 8]) →
      7 ≤ k := by
  have hchk := List.all_eq_true.mp allClaim1_ok e hmem
  simp only [checkClaim1Entry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hrid, hrepeq⟩, hrep0⟩, hrep⟩, hq1⟩, hrest⟩
  obtain ⟨hp1, hwf1⟩ := checkRestrictPol_sound 10 (by omega) o07Pol e.q1 e.rep hrep0 hrep o07Pol_wf hq1 o07F o07F_hasPolar4 c
  cases hd0 : e.isD0 with
  | true =>
    simp only [hd0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hrest
    intro k prog
    have hlb := checkCert4O_sound 9 (by omega) e.q1 [] (fun _ h => by cases h) _ hp1 hwf1 4 [1, 2, 4, 8] e.cert hrest.2
      (program_raw_to_oracle0 prog)
    omega
  | false =>
    simp only [hd0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrest
    rcases hrest with ⟨⟨hnorms, hprows⟩, hallp⟩
    let F9 : Fin 4 → Signal (Vec 9) := fun o => Restriction.pull (restrictVecEmb 10 e.rep c) (o07F o)
    have hkill_w : ∀ {m : Nat} (w : Nat) (cw : Bool), 0 < w → w < 512 → treeLookup e.route1 9 w ≠ 0 →
        Restriction.Program m (rawInputs 8) (image (restrictVecEmb 9 w cw) (outFam F9 [1, 2, 4, 8])) → 6 ≤ m := by
      intro m w cw hw0 hw hnz pm
      have hnorm := checkRangeBin_sound (checkRoute1Norm e.rep e.route1) 9 1 512 w (by decide) hnorms hw0 hw
      have hnz' : (treeLookup e.route1 9 w == 0) = false := beq_false_of_ne hnz
      simp only [checkRoute1Norm, hnz', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hnorm
      rcases hnorm with ⟨⟨⟨⟨hid2, hsid⟩, hmr⟩, hmw⟩, hne⟩
      let id2 := treeLookup e.route1 9 w / 2048 - 1
      let sid := treeLookup e.route1 9 w % 2048
      have hd2chk := allD2_ok id2 hid2
      simp only [O07ColCheck.checkD2Entry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd2chk
      rcases hd2chk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hda0, hda⟩, hdb0⟩, hdb⟩, hdb9eq⟩, hdb90⟩, hdb9⟩, _⟩, _⟩, _⟩
      have pm' : Restriction.Program m (rawInputs 8)
          (outFam (fun o => Restriction.pull (fun y => restrictVecEmb 10 e.rep c (restrictVecEmb 9 w cw y)) (o07F o)) [1, 2, 4, 8]) :=
        decode pm (by rintro _ ⟨g, hg, rfl⟩; exact .base _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩)
      obtain ⟨ca', cb', pm''⟩ := transport_d2 e.rep w (getD2 id2).a (getD2 id2).b (getD2 id2).b9 sid c cw
        hrep0 hrep hw0 hw hda0 hda hdb0 hdb hdb9eq hdb90 hdb9 hsid hmr hmw hne pm'
      exact o07_d2_lower id2 hid2 ca' cb' pm''
    have hkill_plane : ∀ {m : Nat} (w1 w2 : Nat), 0 < w1 → w1 < 512 → 0 < w2 → w2 < 512 → w1 ≠ w2 →
        treeLookup e.route1 9 w1 = 0 → treeLookup e.route1 9 w2 = 0 → treeLookup e.route1 9 (xor11 w1 w2) = 0 →
        Restriction.Program m (oracleInputs 9 [w1, w2]) (outFam F9 [1, 2, 4, 8]) → 6 ≤ m := by
      intro m w1 w2 hw10 hw1 hw20 hw2 hne hz1 hz2 hz3 pm
      obtain ⟨a, b, ha0', hab, hbab, ha_in, hb_in, hu_sp, hv_sp⟩ :=
        normalize_plane_pair w1 w2 hw10 (by omega) hw20 (by omega) hne
      have ha_lt : a < 512 := by rcases ha_in with rfl | rfl | rfl; exact hw1; exact hw2; exact xor11_lt_pow2 9 w1 w2 (by omega) hw1 hw2
      have hb_lt : b < 512 := by rcases hb_in with rfl | rfl | rfl; exact hw1; exact hw2; exact xor11_lt_pow2 9 w1 w2 (by omega) hw1 hw2
      have hza : treeLookup e.route1 9 a = 0 := by rcases ha_in with rfl | rfl | rfl; exact hz1; exact hz2; exact hz3
      have hzb : treeLookup e.route1 9 b = 0 := by rcases hb_in with rfl | rfl | rfl; exact hz1; exact hz2; exact hz3
      have hzab : treeLookup e.route1 9 (xor11 a b) = 0 := by
        have hab_in : xor11 a b = w1 ∨ xor11 a b = w2 ∨ xor11 a b = xor11 w1 w2 := by
          rcases ha_in with ha_eq | ha_eq | ha_eq <;> rcases hb_in with hb_eq | hb_eq | hb_eq <;> rw [ha_eq, hb_eq]
          · omega
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl (xor11_cancel_left w1 w2 (by omega) (by omega)))
          · exact Or.inr (Or.inr (xor11_comm w2 w1))
          · omega
          · rw [xor11_comm w1 w2]; exact Or.inl (xor11_cancel_left w2 w1 (by omega) (by omega))
          · rw [xor11_comm]; exact Or.inr (Or.inl (xor11_cancel_left w1 w2 (by omega) (by omega)))
          · rw [xor11_comm, xor11_comm w1 w2]; exact Or.inl (xor11_cancel_left w2 w1 (by omega) (by omega))
          · omega
        rcases hab_in with h | h | h <;> rw [h]
        · exact hz1
        · exact hz2
        · exact hz3
      have hrow := checkRangeBin_sound (checkRoute1PlaneRow e.route1 e.planes) 9 1 512 a (by decide) hprows ha0' ha_lt
      simp only [checkRoute1PlaneRow, hza, beq_self_eq_true, ↓reduceIte] at hrow
      have hcell := checkRangeBin_sound _ 9 (a + 1) 512 b (by change 512 - (a + 1) ≤ 512; omega) hrow (by omega) hb_lt
      simp only [hbab, hzb, hzab, beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte, hasPlane, List.any_eq_true,
                 Bool.and_eq_true, beq_iff_eq] at hcell
      obtain ⟨⟨pu, pv, isS, pc⟩, hp_mem, hpu, hpv⟩ := hcell
      dsimp only at hpu hpv
      have hp_ok := List.all_eq_true.mp hallp (pu, pv, isS, pc) hp_mem
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hp_ok
      rcases hp_ok with ⟨⟨⟨⟨⟨hpu0, hpu_lt⟩, hpv0⟩, hpv_lt⟩, hpne⟩, hpc_chk⟩
      have pm' : Restriction.Program m (oracleInputs 9 [pu, pv]) (outFam F9 [1, 2, 4, 8]) :=
        decode (programPull pm id (C := oracleInputs 9 [pu, pv])
          (oracleInputs_span2_le 9 (by omega) w1 w2 pu pv (by rw [hpu, hpv]; exact hu_sp) (by rw [hpu, hpv]; exact hv_sp)))
          (fun f hf => .base f ⟨f, hf, rfl⟩)
      cases isS with
      | true =>
        simp only [↓reduceIte, Bool.and_eq_true] at hpc_chk
        have pmS : Restriction.Program m (oracleInputs 9 [restrictForm 10 e.rep 6, restrictForm 10 e.rep 11])
            (outFam F9 [1, 2, 4, 8]) :=
          decode (programPull pm' id (C := oracleInputs 9 [restrictForm 10 e.rep 6, restrictForm 10 e.rep 11])
            (oracleInputs_span2_le 9 (by omega) pu pv (restrictForm 10 e.rep 6) (restrictForm 10 e.rep 11) hpc_chk.1 hpc_chk.2))
            (fun f hf => .base f ⟨f, hf, rfl⟩)
        exact o07_claim3B_lower e.rep hrep0 hrep c pmS
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hpc_chk
        have hlb := checkCert4O_sound 9 (by omega) e.q1 [pu, pv]
          (fun wf hwf => by simp at hwf; rcases hwf with rfl | rfl; exact hpu_lt; exact hpv_lt)
          F9 hp1 hwf1 4 [1, 2, 4, 8] pc hpc_chk.2 pm'
        omega
    intro k; induction k with
    | zero =>
      intro p0
      by_cases h1 : treeLookup e.route1 9 1 ≠ 0
      · have h6 := hkill_w 1 false (by decide) (by decide) h1
          (programPull p0 (restrictVecEmb 9 1 false) (C := rawInputs 8)
            (fun _ hf => by obtain ⟨i, rfl⟩ := hf; exact restrictVecEmb_aff 9 1 false i))
        omega
      · by_cases h2 : treeLookup e.route1 9 2 ≠ 0
        · have h6 := hkill_w 2 false (by decide) (by decide) h2
            (programPull p0 (restrictVecEmb 9 2 false) (C := rawInputs 8)
              (fun _ hf => by obtain ⟨i, rfl⟩ := hf; exact restrictVecEmb_aff 9 2 false i))
          omega
        · by_cases h3 : treeLookup e.route1 9 3 ≠ 0
          · have h6 := hkill_w 3 false (by decide) (by decide) h3
              (programPull p0 (restrictVecEmb 9 3 false) (C := rawInputs 8)
                (fun _ hf => by obtain ⟨i, rfl⟩ := hf; exact restrictVecEmb_aff 9 3 false i))
            omega
          · have hz1 : treeLookup e.route1 9 1 = 0 := Classical.byContradiction h1
            have hz2 : treeLookup e.route1 9 2 = 0 := Classical.byContradiction h2
            have hz3 : treeLookup e.route1 9 (xor11 1 2) = 0 := Classical.byContradiction h3
            have h6 := hkill_plane 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) hz1 hz2 hz3
              (decode (programPull p0 id (C := oracleInputs 9 [1, 2]) (fun f hf => .base f (Or.inl hf)))
                (fun f hf => .base f ⟨f, hf, rfl⟩))
            omega
    | succ m ih =>
      intro pm
      rcases peel_first_gate_raw 9 (by omega) pm with hprev | ⟨w1, w2, c1, c2, hw10, hw1, hw20, hw2, hne, hor, hp1', hp2', hp3'⟩
      · have := ih hprev; omega
      · by_cases hk1 : treeLookup e.route1 9 w1 ≠ 0
        · have := hkill_w w1 c1 hw10 hw1 hk1 hp1'; omega
        · by_cases hk2 : treeLookup e.route1 9 w2 ≠ 0
          · have := hkill_w w2 c2 hw20 hw2 hk2 hp2'; omega
          · by_cases hk3 : treeLookup e.route1 9 (xor11 w1 w2) ≠ 0
            · have hw30 := xor11_pos_of_ne w1 w2 (by change w1 < 512 at hw1; omega) (by change w2 < 512 at hw2; omega) hne
              have hw3 := xor11_lt_pow2 9 w1 w2 (by omega) hw1 hw2
              have := hkill_w (xor11 w1 w2) _ hw30 hw3 hk3 hp3'; omega
            · have h6 := hkill_plane w1 w2 hw10 hw1 hw20 hw2 hne
                (Classical.byContradiction hk1) (Classical.byContradiction hk2) (Classical.byContradiction hk3) hor
              omega

private def checkOrb1Special (x : Nat) : Bool :=
  let r := treeLookup orb1Tree 10 x / 2048
  let rep := reps1.getD r 0
  if rep == 6 || rep == 64 then
    [6, 11, 13, 64, 128, 192, 256, 512, 768].contains x
  else true

private theorem orb1Special_ok : checkRangeBin checkOrb1Special 1 1024 10 = true := rfl

theorem o07_claim1_lower (w : Nat) (hw0 : 0 < w) (hw : w < 1024)
    (hns : w ∉ ([6, 11, 13, 64, 128, 192, 256, 512, 768] : List Nat)) (c : Bool) {k : Nat}
    (prog : Restriction.Program k (rawInputs 9)
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 w c) (o07F o)) [1, 2, 4, 8])) :
    7 ≤ k := by
  have horb := allOrb1_ok w hw0 hw
  simp only [checkOrb1Entry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at horb
  rcases horb with ⟨⟨hrid, hsid⟩, hact⟩
  let rid := treeLookup orb1Tree 10 w / 2048
  let sid := treeLookup orb1Tree 10 w % 2048
  have hsp_chk := checkRangeBin_sound checkOrb1Special 10 1 1024 w (by decide) orb1Special_ok hw0 hw
  have hspec : reps1.getD rid 0 = 6 ∨ reps1.getD rid 0 = 64 →
      w ∈ ([6, 11, 13, 64, 128, 192, 256, 512, 768] : List Nat) := fun hr => by
    change (if (reps1.getD rid 0 == 6 || reps1.getD rid 0 == 64) = true then
      [6, 11, 13, 64, 128, 192, 256, 512, 768].contains w else true) = true at hsp_chk
    have hor : (reps1.getD rid 0 == 6 || reps1.getD rid 0 == 64) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq]; exact hr
    simp only [hor, ↓reduceIte, List.contains_iff_mem] at hsp_chk
    exact hsp_chk
  have hne6 : reps1.getD rid 0 ≠ 6 := fun h => hns (hspec (Or.inl h))
  have hne64 : reps1.getD rid 0 ≠ 64 := fun h => hns (hspec (Or.inr h))
  obtain ⟨e, he_mem, he_rid⟩ := claim1_covers_rids ⟨rid, hrid⟩ hne6 hne64
  have hchk := List.all_eq_true.mp allClaim1_ok e he_mem
  simp only [checkClaim1Entry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨_, hrep_eq⟩, hrep0⟩, hrep⟩, _⟩, _⟩
  rw [he_rid] at hrep_eq
  rw [hrep_eq] at hact
  exact o07_claim1_rep e he_mem c (transport_d1_raw w e.rep sid c hw0 hw hrep0 hrep hsid hact prog)

/-! ### 7. Master `O07` Lower Bound (`8 ≤ k`), Matching Upper Bound, and All-2-Spaces Transport -/

private theorem o07_special_planes :
    ∀ a ∈ ([6, 11, 13, 64, 128, 192, 256, 512, 768] : List Nat),
    ∀ b ∈ ([6, 11, 13, 64, 128, 192, 256, 512, 768] : List Nat),
    a ≠ b →
    xor11 a b ∈ ([6, 11, 13, 64, 128, 192, 256, 512, 768] : List Nat) →
    (inSpan2 6 11 a = true ∧ inSpan2 6 11 b = true) ∨
    (inSpan2 64 128 a = true ∧ inSpan2 64 128 b = true) ∨
    (inSpan2 256 512 a = true ∧ inSpan2 256 512 b = true) := by
  decide

/-- Swap `Ax ↔ A'y` via `gen3`: pulls back an oracle on `[64, 128]` (or `[6, 11, 64, 128]`)
    from `[256, 512]` (or `[6, 11, 256, 512]`). -/
private theorem swap_y_to_x_oracle2 {k : Nat}
    (prog : Restriction.Program k (oracleInputs 10 [256, 512]) (outFam o07F [1, 2, 4, 8])) :
    Restriction.Program k (oracleInputs 10 [64, 128]) (outFam o07F [1, 2, 4, 8]) := by
  obtain ⟨hGlen, hGbd, hGpol, _⟩ := gen_sound 3 (by decide)
  let B := (getGen 3).rows
  have h256 : actMat B 256 = 64 := rfl
  have h512 : actMat B 512 = 128 := rfl
  have hp := programPull prog (matApplyVec 10 B) (C := oracleInputs 10 [64, 128]) (by
    rintro f (⟨i, rfl⟩ | hinv)
    · exact affPull (i := id) (fun g hg => .base g (Or.inl hg)) (matApplyVec_aff 10 B i)
    · refine .base _ (Or.inr fun x d hd => ?_)
      have hd64 := hd 64 (.head _)
      have hd128 := hd 128 (.tail _ (.head _))
      change f (matApplyVec 10 B (xorVec x d)) = f (matApplyVec 10 B x)
      rw [matApplyVec_add]
      apply hinv (matApplyVec 10 B x) (matApplyVec 10 B d)
      intro wf hwf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
      rcases hwf with rfl | rfl
      · rw [dotVec_matApplyVec 10 (by omega) B 256 d hGlen hGbd, h256]; exact hd64
      · rw [dotVec_matApplyVec 10 (by omega) B 512 d hGlen hGbd, h512]; exact hd128)
  -- Decode `o07F` from `image (matApplyVec 10 B) (outFam o07F)` via `checkPolSym_sound` + `aff_o07F_of_same_polar`!
  let G : Fin 4 → Signal (Vec 10) := fun o x =>
    let g := getGen 3
    let m := match o.val with | 0 => g.m0 | 1 => g.m1 | 2 => g.m2 | _ => g.m3
    comb4 o07F m (matApplyVec 10 B x)
  have hGpol' : HasPolar4 10 o07Pol G :=
    checkPolSym_sound 10 (by omega) o07Pol o07Pol_wf B _ _ _ _ hGpol o07F o07F_hasPolar4
  apply decodeWithInputs hp
  rintro _ ⟨m, hm, rfl⟩
  have hcomb : ∀ o : Fin 4, Restriction.Aff
      (fun f => oracleInputs 10 [64, 128] f ∨ image (matApplyVec 10 B) (outFam o07F [1, 2, 4, 8]) f)
      (o07F o) := fun o => by
    have hdiff := aff_o07F_of_same_polar o07F_hasPolar4 hGpol' o
    have hGo : Restriction.Aff (image (matApplyVec 10 B) (outFam o07F [1, 2, 4, 8])) (G o) :=
      affPull (i := matApplyVec 10 B) (fun f hf => .base _ ⟨f, hf, rfl⟩) (aff_comb4_outFam o07F _)
    have heq : o07F o = plus (plus (o07F o) (G o)) (G o) := funext (fun x => by
      simp only [plus]; cases o07F o x <;> cases G o x <;> rfl)
    rw [heq]
    exact .add (affPull (i := id) (fun f hf => .base f (Or.inl (Or.inl hf))) hdiff)
               (affPull (i := id) (fun f hf => .base f (Or.inr hf)) hGo)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · have h0 : comb4 o07F 1 = o07F 0 := funext (fun x => by simp [comb4, b0, b1, b2, b3])
    rw [h0]; exact hcomb 0
  · have h1 : comb4 o07F 2 = o07F 1 := funext (fun x => by simp [comb4, b0, b1, b2, b3])
    rw [h1]; exact hcomb 1
  · have h2 : comb4 o07F 4 = o07F 2 := funext (fun x => by simp [comb4, b0, b1, b2, b3])
    rw [h2]; exact hcomb 2
  · have h3 : comb4 o07F 8 = o07F 3 := funext (fun x => by simp [comb4, b0, b1, b2, b3])
    rw [h3]; exact hcomb 3

private theorem swap_y_to_x_oracle4 {k : Nat}
    (prog : Restriction.Program k (oracleInputs 10 [6, 11, 256, 512]) (outFam o07F [1, 2, 4, 8])) :
    Restriction.Program k (oracleInputs 10 [6, 11, 64, 128]) (outFam o07F [1, 2, 4, 8]) := by
  obtain ⟨hGlen, hGbd, hGpol, hGspan⟩ := gen_sound 3 (by decide)
  let B := (getGen 3).rows
  have h256 : actMat B 256 = 64 := rfl
  have h512 : actMat B 512 = 128 := rfl
  have hp := programPull prog (matApplyVec 10 B) (C := oracleInputs 10 [6, 11, 64, 128]) (by
    rintro f (⟨i, rfl⟩ | hinv)
    · exact affPull (i := id) (fun g hg => .base g (Or.inl hg)) (matApplyVec_aff 10 B i)
    · refine .base _ (Or.inr fun x d hd => ?_)
      have hd6 := hd 6 (.head _)
      have hd11 := hd 11 (.tail _ (.head _))
      have hd64 := hd 64 (.tail _ (.tail _ (.head _)))
      have hd128 := hd 128 (.tail _ (.tail _ (.tail _ (.head _))))
      have hsp : ∀ s, inSpan2 6 11 s = true → dotVec 10 s d = false := fun s hs => by
        rcases inSpan2_mem hs with rfl | rfl | rfl
        · exact hd6
        · exact hd11
        · rw [dotVec_xor11_left 10 (by omega) 6 11, hd6, hd11]; rfl
      change f (matApplyVec 10 B (xorVec x d)) = f (matApplyVec 10 B x)
      rw [matApplyVec_add]
      apply hinv (matApplyVec 10 B x) (matApplyVec 10 B d)
      intro wf hwf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
      rcases hwf with rfl | rfl | rfl | rfl
      · rw [dotVec_matApplyVec 10 (by omega) B 6 d hGlen hGbd]; exact hsp _ (hGspan 6 (by decide))
      · rw [dotVec_matApplyVec 10 (by omega) B 11 d hGlen hGbd]; exact hsp _ (hGspan 11 (by decide))
      · rw [dotVec_matApplyVec 10 (by omega) B 256 d hGlen hGbd, h256]; exact hd64
      · rw [dotVec_matApplyVec 10 (by omega) B 512 d hGlen hGbd, h512]; exact hd128)
  let G : Fin 4 → Signal (Vec 10) := fun o x =>
    let g := getGen 3
    let m := match o.val with | 0 => g.m0 | 1 => g.m1 | 2 => g.m2 | _ => g.m3
    comb4 o07F m (matApplyVec 10 B x)
  have hGpol' : HasPolar4 10 o07Pol G :=
    checkPolSym_sound 10 (by omega) o07Pol o07Pol_wf B _ _ _ _ hGpol o07F o07F_hasPolar4
  apply decodeWithInputs hp
  rintro _ ⟨m, hm, rfl⟩
  have hcomb : ∀ o : Fin 4, Restriction.Aff
      (fun f => oracleInputs 10 [6, 11, 64, 128] f ∨ image (matApplyVec 10 B) (outFam o07F [1, 2, 4, 8]) f)
      (o07F o) := fun o => by
    have hdiff := aff_o07F_of_same_polar o07F_hasPolar4 hGpol' o
    have hGo : Restriction.Aff (image (matApplyVec 10 B) (outFam o07F [1, 2, 4, 8])) (G o) :=
      affPull (i := matApplyVec 10 B) (fun f hf => .base _ ⟨f, hf, rfl⟩) (aff_comb4_outFam o07F _)
    have heq : o07F o = plus (plus (o07F o) (G o)) (G o) := funext (fun x => by
      simp only [plus]; cases o07F o x <;> cases G o x <;> rfl)
    rw [heq]
    exact .add (affPull (i := id) (fun f hf => .base f (Or.inl (Or.inl hf))) hdiff)
               (affPull (i := id) (fun f hf => .base f (Or.inr hf)) hGo)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · have h0 : comb4 o07F 1 = o07F 0 := funext (fun x => by simp [comb4, b0, b1, b2, b3])
    rw [h0]; exact hcomb 0
  · have h1 : comb4 o07F 2 = o07F 1 := funext (fun x => by simp [comb4, b0, b1, b2, b3])
    rw [h1]; exact hcomb 1
  · have h2 : comb4 o07F 4 = o07F 2 := funext (fun x => by simp [comb4, b0, b1, b2, b3])
    rw [h2]; exact hcomb 2
  · have h3 : comb4 o07F 8 = o07F 3 := funext (fun x => by simp [comb4, b0, b1, b2, b3])
    rw [h3]; exact hcomb 3

private theorem o07_sx_oracle_lower {k : Nat}
    (prog : Restriction.Program k (oracleInputs 10 [6, 11, 64, 128]) (outFam o07F [1, 2, 4, 8])) :
    6 ≤ k := by
  have hp9 := programPull prog (restrictVecEmb 10 64 false)
    (C := oracleInputs 9 ([6, 11, 64, 128].map (restrictForm 10 64)))
    (pull_oracleInputs_restrict 10 64 (by omega) (by decide) (by decide) false [6, 11, 64, 128])
  have hp9' : Restriction.Program k
      (oracleInputs 9 [restrictForm 10 64 6, restrictForm 10 64 11, restrictForm 10 64 128])
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 64 false) (o07F o)) [1, 2, 4, 8]) := by
    refine decode (programPull hp9 id (C := oracleInputs 9 [restrictForm 10 64 6, restrictForm 10 64 11, restrictForm 10 64 128]) ?_)
      (by rintro _ ⟨m, hm, rfl⟩
          refine .base _ ⟨_, ⟨_, ⟨m, hm, rfl⟩, rfl⟩, ?_⟩
          funext y; simp [Restriction.pull, comb4])
    rintro f (hf | hinv)
    · exact .base f (Or.inl hf)
    · refine .base f (Or.inr fun x d hd => hinv x d fun wf hwf => ?_)
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hwf
      rcases hwf with rfl | rfl | rfl | rfl
      · exact hd _ (.head _)
      · exact hd _ (.tail _ (.head _))
      · have h0 : restrictForm 10 64 64 = 0 := rfl
        rw [h0]; exact dotVec_zero 9 d
      · exact hd _ (.tail _ (.tail _ (.head _)))
  exact o07_claim3B_x0_lower false hp9'

/-- **Master `O07` Lower Bound:**
    Computing `(A x, A' y)` for `A' - A ∈ span(I, C)` (`O07`) requires at least `8`
    unrestricted XOR–AND gates. -/
theorem o07_col_lower {k : Nat}
    (prog : Restriction.Program k (rawInputs 10) (outFam o07F [1, 2, 4, 8])) : 8 ≤ k := by
  suffices hnot7 : ¬ Restriction.Program 7 (rawInputs 10) (outFam o07F [1, 2, 4, 8]) by
    by_cases hk : 8 ≤ k
    · exact hk
    · exfalso
      have hpad : ∀ d, Restriction.Program k (rawInputs 10) (outFam o07F [1, 2, 4, 8]) →
          Restriction.Program (k + d) (rawInputs 10) (outFam o07F [1, 2, 4, 8]) := by
        intro d; induction d with
        | zero => intro p; exact p
        | succ m ih =>
          intro p
          have h1 := ih p
          exact .gate (.konst false) (.konst false)
            (decode (programPull h1 id (C := addWire (rawInputs 10) (mul (fun _ => false) (fun _ => false)))
              (fun f hf => .base f (Or.inl hf))) (fun f hf => .base f ⟨f, hf, rfl⟩))
      have heq : k + (7 - k) = 7 := by omega
      exact hnot7 (heq ▸ hpad (7 - k) prog)
  intro p7
  have hbase6 : ¬ Restriction.Program 6 (rawInputs 10) (outFam o07F [1, 2, 4, 8]) := fun p6 => by
    have h7 := checkCert4O_sound 10 (by omega) o07Pol [] (fun _ h => by cases h) o07F o07F_hasPolar4 o07Pol_wf
      4 [1, 2, 4, 8] O07ColCert.certO07Base o07Base_ok.2 (program_raw_to_oracle0 p6)
    rw [o07Base_ok.1] at h7; omega
  have hxplane6 : ¬ Restriction.Program 6 (oracleInputs 10 [64, 128]) (outFam o07F [1, 2, 4, 8]) := fun p6 => by
    have h7 := checkCert4O_sound 10 (by omega) o07Pol [64, 128]
      (fun wf hwf => by simp at hwf; rcases hwf with rfl | rfl <;> decide)
      o07F o07F_hasPolar4 o07Pol_wf 4 [1, 2, 4, 8] certO07XPlane o07XPlane_ok.2 p6
    rw [o07XPlane_ok.1] at h7; omega
  cases p7 with
  | @gate _ _ _ u v hu hv tail =>
    obtain ⟨w1, c1, hw1, hu_eq⟩ := aff_rawInputs_form 10 (by omega) hu
    obtain ⟨w2, c2, hw2, hv_eq⟩ := aff_rawInputs_form 10 (by omega) hv
    have htriv : Restriction.Aff (rawInputs 10) (mul u v) → False := fun haff =>
      hbase6 (decode (Restriction.discard tail id (fun f hf => .base f hf) haff)
        (fun f hf => .base f ⟨f, hf, rfl⟩))
    have hdot0 : ∀ x : Vec 10, dotVec 10 0 x = false := dotVec_zero 10
    by_cases hw10 : w1 = 0
    · apply htriv
      have heq : mul u v = fun x => c1 && v x := funext (fun x => by simp [mul, hu_eq, hw10, hdot0])
      rw [heq]; cases c1
      · simpa using (Restriction.Aff.konst false (B := rawInputs 10))
      · simpa using hv
    · by_cases hw20 : w2 = 0
      · apply htriv
        have heq : mul u v = fun x => u x && c2 := funext (fun x => by simp [mul, hv_eq, hw20, hdot0])
        rw [heq]; cases c2
        · simpa using (Restriction.Aff.konst false (B := rawInputs 10))
        · simpa using hu
      · by_cases hne : w1 = w2
        · apply htriv
          cases hc : xor c1 c2
          · have heq : mul u v = plus (fun _ => c1 && c2) (dotVec 10 w1) := funext (fun x => by
              simp only [mul, plus, hu_eq, hv_eq, hne]
              revert hc; cases c1 <;> cases c2 <;> cases dotVec 10 w2 x <;> decide)
            rw [heq]; exact .add (.konst (c1 && c2)) (dotVec_aff 10 w1)
          · have heq : mul u v = fun _ => c1 && c2 := funext (fun x => by
              simp only [mul, hu_eq, hv_eq, hne]
              revert hc; cases c1 <;> cases c2 <;> cases dotVec 10 w2 x <;> decide)
            rw [heq]; exact .konst (c1 && c2)
        · have hw1_lt : w1 < 1024 := hw1
          have hw2_lt : w2 < 1024 := hw2
          have hw1_pos : 0 < w1 := by omega
          have hw2_pos : 0 < w2 := by omega
          have hw3_pos : 0 < xor11 w1 w2 := xor11_pos_of_ne w1 w2 (by omega) (by omega) hne
          have hw3_lt : xor11 w1 w2 < 1024 := xor11_lt_pow2 10 w1 w2 (by omega) hw1 hw2
          -- Build 6-gate hyperplane programs for w1, w2, xor11 w1 w2
          have hkill_plane_w : ∀ (w : Nat) (cw : Bool), 0 < w → w < 1024 →
              (∀ y, Restriction.pull (restrictVecEmb 10 w cw) (mul u v) y = false) →
              w ∈ ([6, 11, 13, 64, 128, 192, 256, 512, 768] : List Nat) := fun w cw hwp hwl hzero =>
            Classical.byContradiction fun hns => by
              have hp6 := Restriction.discard tail (restrictVecEmb 10 w cw)
                (fun _ hf => by obtain ⟨i, rfl⟩ := hf; exact restrictVecEmb_aff 10 w cw i)
                (by rw [show Restriction.pull (restrictVecEmb 10 w cw) (mul u v) = fun _ => false from funext hzero]; exact .konst false)
              have hp6' : Restriction.Program 6 (rawInputs 9)
                  (outFam (fun o => Restriction.pull (restrictVecEmb 10 w cw) (o07F o)) [1, 2, 4, 8]) :=
                decode hp6 (by rintro _ ⟨m, hm, rfl⟩; exact .base _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩)
              have h7 := o07_claim1_lower w hwp hwl hns cw hp6'
              omega
          have hmem1 : w1 ∈ ([6, 11, 13, 64, 128, 192, 256, 512, 768] : List Nat) :=
            hkill_plane_w w1 c1 hw1_pos hw1 fun y => by
              simp only [Restriction.pull, mul, hu_eq, dotVec_restrictVecEmb 10 w1 (by omega) hw1_pos hw1 c1 y]
              cases c1 <;> rfl
          have hmem2 : w2 ∈ ([6, 11, 13, 64, 128, 192, 256, 512, 768] : List Nat) :=
            hkill_plane_w w2 c2 hw2_pos hw2 fun y => by
              simp only [Restriction.pull, mul, hv_eq, dotVec_restrictVecEmb 10 w2 (by omega) hw2_pos hw2 c2 y]
              cases c2 <;> simp
          have hmem3 : xor11 w1 w2 ∈ ([6, 11, 13, 64, 128, 192, 256, 512, 768] : List Nat) :=
            hkill_plane_w (xor11 w1 w2) (xor c1 (xor c2 true)) hw3_pos hw3_lt fun y => by
              have hd := dotVec_restrictVecEmb 10 (xor11 w1 w2) (by omega) hw3_pos hw3_lt (xor c1 (xor c2 true)) y
              rw [dotVec_xor11_left 10 (by omega) w1 w2] at hd
              simp only [Restriction.pull, mul, hu_eq, hv_eq]
              revert hd
              generalize dotVec 10 w1 (restrictVecEmb 10 (xor11 w1 w2) (xor c1 (xor c2 true)) y) = d1
              generalize dotVec 10 w2 (restrictVecEmb 10 (xor11 w1 w2) (xor c1 (xor c2 true)) y) = d2
              cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;> decide
          have hor6 : Restriction.Program 6 (oracleInputs 10 [w1, w2]) (outFam o07F [1, 2, 4, 8]) :=
            decode (programPull tail id (C := oracleInputs 10 [w1, w2]) (by
              rintro f (hf | rfl)
              · exact .base f (Or.inl hf)
              · refine .base _ (Or.inr fun x d hd => ?_)
                have hd1 := hd w1 (.head _); have hd2 := hd w2 (.tail _ (.head _))
                simp only [Restriction.pull, id, mul, hu_eq, hv_eq, dotVec_xor_right, hd1, hd2, Bool.xor_false]))
              (fun f hf => .base f ⟨f, hf, rfl⟩)
          rcases o07_special_planes w1 hmem1 w2 hmem2 hne hmem3 with ⟨hs1, hs2⟩ | ⟨hx1, hx2⟩ | ⟨hy1, hy2⟩
          · -- s-plane `{6, 11, 13}`! Apply `swap_or_collapse` to `tail`!
            have tail' : Restriction.Program 6
                (addWire (rawInputs 10) (mul (fun x => xor c1 (dotVec 10 w1 x)) (fun x => xor c2 (dotVec 10 w2 x))))
                (outFam o07F [1, 2, 4, 8]) := by
              rw [hu_eq, hv_eq] at tail; exact tail
            rcases swap_or_collapse 10 (by omega) w1 w2 c1 c2 hw1 hw2 tail' with h6raw | ⟨u1, u2, _, _, hu10, hu1, hu20, hu2, hune, hrest_u, hor5⟩ | ⟨wc, cwc, hwc0, hwc, hcol5⟩
            · exact hbase6 h6raw
            · have hmem_u : ∀ w, 0 < w → w < 1024 → (w = u1 ∨ w = u2 ∨ w = xor11 u1 u2) →
                  w ∈ ([6, 11, 13, 64, 128, 192, 256, 512, 768] : List Nat) := fun w hwp hwl hwhich =>
                Classical.byContradiction fun hns => by
                  obtain ⟨cb, pcb⟩ := hrest_u w hwhich
                  have pcb' : Restriction.Program 6 (rawInputs 9)
                      (outFam (fun o => Restriction.pull (restrictVecEmb 10 w cb) (o07F o)) [1, 2, 4, 8]) :=
                    decode pcb (by rintro _ ⟨m, hm, rfl⟩; exact .base _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩)
                  have h7 := o07_claim1_lower w hwp hwl hns cb pcb'
                  omega
              have hu30 := xor11_pos_of_ne u1 u2 (by change u1 < 1024 at hu1; omega) (by change u2 < 1024 at hu2; omega) hune
              have hu3 := xor11_lt_pow2 10 u1 u2 (by omega) hu1 hu2
              have hmu1 := hmem_u u1 hu10 hu1 (Or.inl rfl)
              have hmu2 := hmem_u u2 hu20 hu2 (Or.inr (Or.inl rfl))
              have hmu3 := hmem_u (xor11 u1 u2) hu30 hu3 (Or.inr (Or.inr rfl))
              rcases o07_special_planes u1 hmu1 u2 hmu2 hune hmu3 with ⟨hus1, hus2⟩ | ⟨hux1, hux2⟩ | ⟨huy1, huy2⟩
              · -- Both G1 and G2 on s-plane: restrict w = 6 → Claim 3B gives 6 ≤ 5!
                have h5s : Restriction.Program 5 (oracleInputs 10 [6, 11]) (outFam o07F [1, 2, 4, 8]) :=
                  decode (programPull hor5 id (C := oracleInputs 10 [6, 11]) (by
                    rintro f (hf | hinv)
                    · exact .base f (Or.inl hf)
                    · refine .base f (Or.inr fun x d hd => hinv x d fun wf hwf => ?_)
                      have hd6 := hd 6 (.head _); have hd11 := hd 11 (.tail _ (.head _))
                      have hsp : ∀ s, inSpan2 6 11 s = true → dotVec 10 s d = false := fun s hs => by
                        rcases inSpan2_mem hs with rfl | rfl | rfl
                        · exact hd6
                        · exact hd11
                        · rw [dotVec_xor11_left 10 (by omega) 6 11, hd6, hd11]; rfl
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
                      rcases hwf with rfl | rfl | rfl | rfl
                      · exact hsp wf hs1
                      · exact hsp wf hs2
                      · exact hsp wf hus1
                      · exact hsp wf hus2))
                    (fun f hf => .base f ⟨f, hf, rfl⟩)
                have h5r : Restriction.Program 5 (oracleInputs 9 [restrictForm 10 6 6, restrictForm 10 6 11])
                    (outFam (fun o => Restriction.pull (restrictVecEmb 10 6 false) (o07F o)) [1, 2, 4, 8]) :=
                  decode (programPull h5s (restrictVecEmb 10 6 false)
                    (C := oracleInputs 9 [restrictForm 10 6 6, restrictForm 10 6 11])
                    (pull_oracleInputs_restrict 10 6 (by omega) (by decide) (by decide) false [6, 11]))
                    (by rintro _ ⟨m, hm, rfl⟩; exact .base _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩)
                have h6 := o07_claim3B_lower 6 (by decide) (by decide) false h5r
                omega
              · -- s-plane + x-plane → o07_sx_oracle_lower gives 6 ≤ 5!
                have h5sx : Restriction.Program 5 (oracleInputs 10 [6, 11, 64, 128]) (outFam o07F [1, 2, 4, 8]) :=
                  decode (programPull hor5 id (C := oracleInputs 10 [6, 11, 64, 128]) (by
                    rintro f (hf | hinv)
                    · exact .base f (Or.inl hf)
                    · refine .base f (Or.inr fun x d hd => hinv x d fun wf hwf => ?_)
                      have hd6 := hd 6 (.head _); have hd11 := hd 11 (.tail _ (.head _))
                      have hd64 := hd 64 (.tail _ (.tail _ (.head _)))
                      have hd128 := hd 128 (.tail _ (.tail _ (.tail _ (.head _))))
                      have hspS : ∀ s, inSpan2 6 11 s = true → dotVec 10 s d = false := fun s hs => by
                        rcases inSpan2_mem hs with rfl | rfl | rfl
                        · exact hd6
                        · exact hd11
                        · rw [dotVec_xor11_left 10 (by omega) 6 11, hd6, hd11]; rfl
                      have hspX : ∀ s, inSpan2 64 128 s = true → dotVec 10 s d = false := fun s hs => by
                        rcases inSpan2_mem hs with rfl | rfl | rfl
                        · exact hd64
                        · exact hd128
                        · rw [dotVec_xor11_left 10 (by omega) 64 128, hd64, hd128]; rfl
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
                      rcases hwf with rfl | rfl | rfl | rfl
                      · exact hspS wf hs1
                      · exact hspS wf hs2
                      · exact hspX wf hux1
                      · exact hspX wf hux2))
                    (fun f hf => .base f ⟨f, hf, rfl⟩)
                have h6 := o07_sx_oracle_lower h5sx
                omega
              · -- s-plane + y-plane → swap_y_to_x_oracle4 + o07_sx_oracle_lower gives 6 ≤ 5!
                have h5sy : Restriction.Program 5 (oracleInputs 10 [6, 11, 256, 512]) (outFam o07F [1, 2, 4, 8]) :=
                  decode (programPull hor5 id (C := oracleInputs 10 [6, 11, 256, 512]) (by
                    rintro f (hf | hinv)
                    · exact .base f (Or.inl hf)
                    · refine .base f (Or.inr fun x d hd => hinv x d fun wf hwf => ?_)
                      have hd6 := hd 6 (.head _); have hd11 := hd 11 (.tail _ (.head _))
                      have hd256 := hd 256 (.tail _ (.tail _ (.head _)))
                      have hd512 := hd 512 (.tail _ (.tail _ (.tail _ (.head _))))
                      have hspS : ∀ s, inSpan2 6 11 s = true → dotVec 10 s d = false := fun s hs => by
                        rcases inSpan2_mem hs with rfl | rfl | rfl
                        · exact hd6
                        · exact hd11
                        · rw [dotVec_xor11_left 10 (by omega) 6 11, hd6, hd11]; rfl
                      have hspY : ∀ s, inSpan2 256 512 s = true → dotVec 10 s d = false := fun s hs => by
                        rcases inSpan2_mem hs with rfl | rfl | rfl
                        · exact hd256
                        · exact hd512
                        · rw [dotVec_xor11_left 10 (by omega) 256 512, hd256, hd512]; rfl
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
                      rcases hwf with rfl | rfl | rfl | rfl
                      · exact hspS wf hs1
                      · exact hspS wf hs2
                      · exact hspY wf huy1
                      · exact hspY wf huy2))
                    (fun f hf => .base f ⟨f, hf, rfl⟩)
                have h6 := o07_sx_oracle_lower (swap_y_to_x_oracle4 h5sy)
                omega
            · -- Collapse on hyperplane wc → Claim 3B gives 6 ≤ 5!
              have hrf_sp : ∀ s, inSpan2 6 11 s = true →
                  inSpan2 (restrictForm 10 wc 6) (restrictForm 10 wc 11) (restrictForm 10 wc s) = true ∨
                  restrictForm 10 wc s = 0 := fun s hs => by
                rcases inSpan2_mem hs with rfl | rfl | rfl
                · left; simp [inSpan2]
                · left; simp [inSpan2]
                · left
                  have heq : restrictForm 10 wc (xor11 6 11) = xor11 (restrictForm 10 wc 6) (restrictForm 10 wc 11) := by
                    have hlt1 := restrictForm_lt 10 wc (xor11 6 11) (by omega) hwc0 hwc
                    have hlt2 := xor11_lt_pow2 9 (restrictForm 10 wc 6) (restrictForm 10 wc 11) (by omega)
                      (restrictForm_lt 10 wc 6 (by omega) hwc0 hwc) (restrictForm_lt 10 wc 11 (by omega) hwc0 hwc)
                    apply eq_of_bit11_eq _ _ (by change _ < 512 at hlt1; omega) (by change _ < 512 at hlt2; omega)
                    intro i hi
                    by_cases hi9 : i < 9
                    · rw [bit11_xor11 _ _ i hi,
                          restrictForm_bit 10 wc (xor11 6 11) (by omega) hwc0 hwc ⟨i, hi9⟩,
                          restrictForm_bit 10 wc 6 (by omega) hwc0 hwc ⟨i, hi9⟩,
                          restrictForm_bit 10 wc 11 (by omega) hwc0 hwc ⟨i, hi9⟩]
                      dsimp only
                      have ⟨hp_lt', _⟩ := bit11_ctz11 10 wc (by omega) hwc0 hwc
                      have horig : (if i < ctz11 wc then i else i + 1) < 11 := by split <;> omega
                      rw [bit11_xor11 6 11 _ horig, bit11_xor11 6 11 (ctz11 wc) (by omega)]
                      generalize bit11 6 (if i < ctz11 wc then i else i + 1) = a1
                      generalize bit11 11 (if i < ctz11 wc then i else i + 1) = a2
                      generalize bit11 6 (ctz11 wc) = b1; generalize bit11 11 (ctz11 wc) = b2
                      generalize bit11 wc (if i < ctz11 wc then i else i + 1) = wv
                      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases wv <;> decide
                    · rw [bit11_eq_false_of_lt_pow2 9 _ i (by omega) hlt1 (by omega),
                          bit11_eq_false_of_lt_pow2 9 _ i (by omega) hlt2 (by omega)]
                  rw [heq]; simp [inSpan2]
              have hcol5' : Restriction.Program 5
                  (oracleInputs 9 [restrictForm 10 wc 6, restrictForm 10 wc 11])
                  (outFam (fun o => Restriction.pull (restrictVecEmb 10 wc cwc) (o07F o)) [1, 2, 4, 8]) := by
                refine decode (programPull hcol5 id (C := oracleInputs 9 [restrictForm 10 wc 6, restrictForm 10 wc 11]) ?_)
                  (by rintro _ ⟨m, hm, rfl⟩
                      refine .base _ ⟨_, ⟨_, ⟨m, hm, rfl⟩, rfl⟩, funext (fun y => by simp [Restriction.pull, comb4])⟩)
                rintro f (hf | hinv)
                · exact .base f (Or.inl hf)
                · refine .base f (Or.inr fun x d hd => hinv x d fun wf hwf => ?_)
                  have hd1 := hd (restrictForm 10 wc 6) (.head _)
                  have hd2 := hd (restrictForm 10 wc 11) (.tail _ (.head _))
                  have hsp : ∀ r, inSpan2 (restrictForm 10 wc 6) (restrictForm 10 wc 11) r = true ∨ r = 0 →
                      dotVec 9 r d = false := fun r hr => by
                    rcases hr with hr | rfl
                    · rcases inSpan2_mem hr with rfl | rfl | rfl
                      · exact hd1
                      · exact hd2
                      · rw [dotVec_xor11_left 9 (by omega), hd1, hd2]; rfl
                    · exact dotVec_zero 9 d
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
                  rcases hwf with rfl | rfl
                  · exact hsp _ (hrf_sp w1 hs1)
                  · exact hsp _ (hrf_sp w2 hs2)
              have h6 := o07_claim3B_lower wc hwc0 hwc cwc hcol5'
              omega
          · -- x-plane `{64, 128, 192}` → o07XPlane_ok gives 7 ≤ 6!
            exact hxplane6 (decode (programPull hor6 id (C := oracleInputs 10 [64, 128])
              (oracleInputs_span2_le 10 (by omega) w1 w2 64 128 hx1 hx2))
              (fun f hf => .base f ⟨f, hf, rfl⟩))
          · -- y-plane `{256, 512, 768}` → swap_y_to_x_oracle2 + o07XPlane_ok gives 7 ≤ 6!
            have hor6y : Restriction.Program 6 (oracleInputs 10 [256, 512]) (outFam o07F [1, 2, 4, 8]) :=
              decode (programPull hor6 id (C := oracleInputs 10 [256, 512])
                (oracleInputs_span2_le 10 (by omega) w1 w2 256 512 hy1 hy2))
                (fun f hf => .base f ⟨f, hf, rfl⟩)
            exact hxplane6 (swap_y_to_x_oracle2 hor6y)

/-- Matching `8`-gate upper bound for `(A x, A' y)` on `O07` (naive two `4`-gate products). -/
theorem o07_col_upper :
    Restriction.Program 8 (rawInputs 10) (outFam o07F [1, 2, 4, 8]) := by
  have r : ∀ i : Fin 10, Restriction.Aff (rawInputs 10) (fun z : Vec 10 => z i) :=
    fun i => .base _ ⟨i, rfl⟩
  let g1 : Signal (Vec 10) := mul (fun z => z 0) (fun z => z 6)
  let g2 : Signal (Vec 10) := mul (fun z => z 1) (fun z => z 7)
  let g3 : Signal (Vec 10) := mul (fun z => z 2) (fun z => z 6)
  let g4 : Signal (Vec 10) := mul (fun z => z 3) (fun z => z 7)
  let g5 : Signal (Vec 10) := mul (fun z => xor (z 0) (z 4)) (fun z => z 8)
  let g6 : Signal (Vec 10) := mul (fun z => xor (z 1) (z 5)) (fun z => z 9)
  let g7 : Signal (Vec 10) := mul (fun z => xor (z 2) (z 5)) (fun z => z 8)
  let g8 : Signal (Vec 10) := mul (fun z => xor (xor (z 3) (z 4)) (z 5)) (fun z => z 9)
  refine .gate (r 0) (r 6)
    (.gate (weaken (r 1)) (weaken (r 7))
      (.gate (weaken (weaken (r 2))) (weaken (weaken (r 6)))
        (.gate (weaken (weaken (weaken (r 3)))) (weaken (weaken (weaken (r 7))))
          (.gate (weaken (weaken (weaken (weaken (.add (r 0) (r 4))))))
                 (weaken (weaken (weaken (weaken (r 8)))))
            (.gate (weaken (weaken (weaken (weaken (weaken (.add (r 1) (r 5)))))))
                   (weaken (weaken (weaken (weaken (weaken (r 9))))))
              (.gate (weaken (weaken (weaken (weaken (weaken (weaken (.add (r 2) (r 5))))))))
                     (weaken (weaken (weaken (weaken (weaken (weaken (r 8)))))))
                (.gate (weaken (weaken (weaken (weaken (weaken (weaken (weaken (.add (.add (r 3) (r 4)) (r 5)))))))))
                       (weaken (weaken (weaken (weaken (weaken (weaken (weaken (r 9))))))))
                  (.done ?_))))))))
  rintro f ⟨m, hm, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · have : comb4 o07F 1 = plus g1 g2 := funext (fun z => by simp [comb4, o07F, b0, b1, b2, b3, plus, mul, g1, g2])
    rw [this]; exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))))))
                          (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))))
  · have : comb4 o07F 2 = plus g3 g4 := funext (fun z => by simp [comb4, o07F, b0, b1, b2, b3, plus, mul, g3, g4])
    rw [this]; exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))))
                          (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
  · have : comb4 o07F 4 = plus g5 g6 := funext (fun z => by simp [comb4, o07F, b0, b1, b2, b3, plus, mul, g5, g6])
    rw [this]; exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
                          (.base _ (Or.inl (Or.inl (Or.inr rfl))))
  · have : comb4 o07F 8 = plus g7 g8 := funext (fun z => by simp [comb4, o07F, b0, b1, b2, b3, plus, mul, g7, g8])
    rw [this]; exact .add (.base _ (Or.inl (Or.inr rfl)))
                          (.base _ (Or.inr rfl))

/-- **Exact Unrestricted Multiplicative Complexity 8** for `O07` (`𝔽₄`) `(A x, A' y)`. -/
theorem o07_col_exact :
    (∀ {k : Nat}, Restriction.Program k (rawInputs 10) (outFam o07F [1, 2, 4, 8]) → 8 ≤ k) ∧
    Restriction.Program 8 (rawInputs 10) (outFam o07F [1, 2, 4, 8]) :=
  ⟨o07_col_lower, o07_col_upper⟩

/-- Canonical `O07` (`𝔽₄`) 2D difference plane `L_F4 = span(I, C) = {Δ : b = c ∧ a ⊕ b ⊕ d = 0}`. -/
def f4Plane (Δ : Matrix.M) : Prop :=
  Δ.b = Δ.c ∧ xor Δ.a (xor Δ.b Δ.d) = false

/-- **All-2-Spaces `O07` Transport Theorem:**
    Any linear difference space `L` containing a `GL₂ × GL₂`-conjugate of `f4Plane`
    (covering both spaces of `O07` and every superspace) has exact unrestricted
    multiplicative complexity `≥ 8` for `(A x, A' y)`. -/
theorem all_2_O07_spaces_col_lower (L : Matrix.M → Prop)
    (hconj : ∃ P Q : Matrix.M, Matrix.det P = true ∧ Matrix.det Q = true ∧
      ∀ Δ, f4Plane Δ → L (Matrix.multiply (Matrix.multiply P Δ) Q))
    {k : Nat} (p : Restriction.Program k (vecSpaceInputs L) (vecSpaceOutputs L)) : 8 ≤ k := by
  obtain ⟨P, Q, hP, hQ, hsub⟩ := hconj
  have p0 := vec_space_conjugate_lower P Q hP hQ hsub p
  let emb : Vec 10 → VecSpaceDom f4Plane := fun z =>
    { A := ⟨z 0, z 1, z 2, z 3⟩,
      Δ := ⟨z 4, z 5, z 5, xor (z 4) (z 5)⟩,
      inL := ⟨rfl, by cases z 4 <;> cases z 5 <;> rfl⟩,
      x0 := z 6, x1 := z 7, y0 := z 8, y1 := z 9 }
  have hp := programPull p0 emb (C := rawInputs 10) (by
    rintro f (hA | hAp | rfl | rfl | rfl | rfl)
    · rcases hA with rfl | rfl | rfl | rfl
      · exact .base _ ⟨0, rfl⟩
      · exact .base _ ⟨1, rfl⟩
      · exact .base _ ⟨2, rfl⟩
      · exact .base _ ⟨3, rfl⟩
    · rcases hAp with rfl | rfl | rfl | rfl
      · exact .add (.base _ ⟨0, rfl⟩) (.base _ ⟨4, rfl⟩)
      · exact .add (.base _ ⟨1, rfl⟩) (.base _ ⟨5, rfl⟩)
      · exact .add (.base _ ⟨2, rfl⟩) (.base _ ⟨5, rfl⟩)
      · exact .add (.base _ ⟨3, rfl⟩) (.add (.base _ ⟨4, rfl⟩) (.base _ ⟨5, rfl⟩))
    · exact .base _ ⟨6, rfl⟩
    · exact .base _ ⟨7, rfl⟩
    · exact .base _ ⟨8, rfl⟩
    · exact .base _ ⟨9, rfl⟩)
  apply o07_col_lower
  apply decode hp
  rintro f ⟨m, hm, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · refine .base _ ⟨_, Or.inl rfl, funext (fun z => by simp [Restriction.pull, comb4, o07F, emb, b0, b1, b2, b3])⟩
  · refine .base _ ⟨_, Or.inr (Or.inl rfl), funext (fun z => by simp [Restriction.pull, comb4, o07F, emb, b0, b1, b2, b3])⟩
  · refine .base _ ⟨_, Or.inr (Or.inr (Or.inl rfl)), funext (fun z => by simp [Restriction.pull, comb4, o07F, emb, addM, b0, b1, b2, b3])⟩
  · refine .base _ ⟨_, Or.inr (Or.inr (Or.inr rfl)), funext (fun z => by
      simp only [Restriction.pull, comb4, o07F, emb, addM, b0, b1, b2, b3]
      cases z 2 <;> cases z 3 <;> cases z 4 <;> cases z 5 <;> cases z 8 <;> cases z 9 <;> rfl)⟩

#print axioms o07_d3_lower
#print axioms o07_d2_lower
#print axioms o07_claim3B_x0_lower
#print axioms o07_claim3B_lower
#print axioms o07_claim1_lower
#print axioms o07_col_lower
#print axioms o07_col_upper
#print axioms o07_col_exact
#print axioms all_2_O07_spaces_col_lower

end BeyondStrassen.O07ColLower
