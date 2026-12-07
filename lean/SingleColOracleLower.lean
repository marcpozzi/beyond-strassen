import PolarOracleEngine

/-! Pure-kernel Lean 4 proofs of the exact single-column oracle lower bounds:

    1. `o07_single_col_lower`:
       `MC(A y | oracle(b ⊕ c, a ⊕ b ⊕ d)) ≥ 4`  (canonical `O07` oracle).
    2. `o05_single_col_lower`:
       `MC(A y | oracle(c, a ⊕ d)) ≥ 4`          (canonical `O05` oracle).

    Both proofs are 100% pure-kernel (zero `sorry`, zero `native_decide`, zero truth-table
    brute force): 60/63 normals (`O07`) and 52/63 normals (`O05`) are closed by verified
    5-variable `Cert4O` trees, and all surviving cases are closed by short, universal
    pure-algebra derivative/restriction arguments. -/
namespace BeyondStrassen.SingleColOracleLower
open BeyondStrassen
open BeyondStrassen.Restriction
open PrivateVariables
open BeyondStrassen.SharedTraceColCert
open BeyondStrassen.SharedTraceColCheck
open BeyondStrassen.PolarOracleEngine

/-! ### 1. Canonical 6-variable single-column target `ayF` -/

/-- Coordinates on `Vec 6`: `0:a, 1:b, 2:c, 3:d, 4:y0, 5:y1`.
    Outputs: `ayF 0 = a y0 ⊕ b y1`, `ayF 1 = c y0 ⊕ d y1`, `ayF 2 = ayF 3 = 0`. -/
def ayF : Fin 4 → Signal (Vec 6)
  | ⟨0, _⟩ => fun z => xor (z ⟨0, by omega⟩ && z ⟨4, by omega⟩) (z ⟨1, by omega⟩ && z ⟨5, by omega⟩)
  | ⟨1, _⟩ => fun z => xor (z ⟨2, by omega⟩ && z ⟨4, by omega⟩) (z ⟨3, by omega⟩ && z ⟨5, by omega⟩)
  | ⟨2, _⟩ => fun _ => false
  | ⟨3, _⟩ => fun _ => false

def ayPol : Pol4Data := { p0 := [16,32,0,0,1,2], p1 := [0,0,16,32,4,8], p2 := [0,0,0,0,0,0], p3 := [0,0,0,0,0,0] }

theorem ayPol_wf : Pol4WF 6 ayPol := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (intro r hr; simp only [ayPol, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

private theorem finRange6 :
    List.finRange 6 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] := rfl

private theorem xor_add_bit (c1 c2 x r1 r2 : Bool) :
    xor (xor (c1 && x) r1) (xor (c2 && x) r2) = xor (xor c1 c2 && x) (xor r1 r2) := by
  cases c1 <;> cases c2 <;> cases x <;> cases r1 <;> cases r2 <;> rfl

private theorem xor_add_const (c1 c2 r1 r2 : Bool) :
    xor (xor c1 r1) (xor c2 r2) = xor (xor c1 c2) (xor r1 r2) := by
  cases c1 <;> cases c2 <;> cases r1 <;> cases r2 <;> rfl

private theorem xor_deriv_mul (a0 da u0 du v0 dv : Bool) :
    xor (xor a0 (u0 && v0)) (xor (xor a0 da) ((xor u0 du) && (xor v0 dv))) =
    xor da (xor (du && v0) (xor (dv && u0) (du && dv))) := by
  cases a0 <;> cases da <;> cases u0 <;> cases du <;> cases v0 <;> cases dv <;> rfl

private theorem xor_cancel_left (x y : Bool) : xor x (xor x y) = y := by
  cases x <;> cases y <;> rfl

private theorem xor_mul_deriv (u0 du v0 dv : Bool) :
    xor (u0 && v0) ((xor u0 du) && (xor v0 dv)) = xor (du && v0) (xor (dv && u0) (du && dv)) := by
  cases u0 <;> cases du <;> cases v0 <;> cases dv <;> rfl

private theorem xor_pull3 (x0 x1 x2 t xg : Bool) :
    xor (xor x0 (xor x1 (xor x2 t))) xg = xor (xor (xor x0 (xor x1 x2)) xg) t := by
  have h : xor x0 (xor x1 (xor x2 t)) = xor (xor x0 (xor x1 x2)) t := by simp only [Bool.xor_assoc]
  rw [h]; generalize xor x0 (xor x1 x2) = s; cases s <;> cases t <;> cases xg <;> rfl

private theorem xor_pull4 (x0 x1 x2 x3 t xg : Bool) :
    xor (xor x0 (xor x1 (xor x2 (xor x3 t)))) xg = xor (xor (xor x0 (xor x1 (xor x2 x3))) xg) t := by
  have h : xor x0 (xor x1 (xor x2 (xor x3 t))) = xor (xor x0 (xor x1 (xor x2 x3))) t := by simp only [Bool.xor_assoc]
  rw [h]; generalize xor x0 (xor x1 (xor x2 x3)) = s; cases s <;> cases t <;> cases xg <;> rfl

private theorem xor_pull5 (x0 x1 x2 x3 x4 t xg : Bool) :
    xor (xor x0 (xor x1 (xor x2 (xor x3 (xor x4 t))))) xg = xor (xor (xor x0 (xor x1 (xor x2 (xor x3 x4)))) xg) t := by
  have h : xor x0 (xor x1 (xor x2 (xor x3 (xor x4 t)))) = xor (xor x0 (xor x1 (xor x2 (xor x3 x4)))) t := by simp only [Bool.xor_assoc]
  rw [h]; generalize xor x0 (xor x1 (xor x2 (xor x3 x4))) = s; cases s <;> cases t <;> cases xg <;> rfl

private theorem xor_eq_of_eq {a b c d : Bool} (h1 : a = b) (h2 : c = d) : xor a c = xor b d := by
  rw [h1, h2]

private theorem xor_swap4 (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem xor_split4 (p1 q1 p2 q2 p3 q3 p4 q4 : Bool) :
    xor (xor (xor p1 q1) (xor p2 q2)) (xor (xor p3 q3) (xor p4 q4)) =
    xor (xor (xor p1 p2) (xor p3 p4)) (xor (xor q1 q2) (xor q3 q4)) := by
  rw [xor_swap4 p1 q1 p2 q2, xor_swap4 p3 q3 p4 q4, xor_swap4 (xor p1 p2) (xor q1 q2) (xor p3 p4) (xor q3 q4)]

private theorem xor_lin4 (b1 b2 b3 b4 c1 c2 c3 c4 k : Bool) :
    xor (xor (xor b1 (xor c1 k)) (xor b2 (xor c2 k))) (xor (xor b3 (xor c3 k)) (xor b4 (xor c4 k))) =
    xor (xor (xor b1 b2) (xor b3 b4)) (xor (xor c1 c2) (xor c3 c4)) := by
  rw [xor_split4 b1 (xor c1 k) b2 (xor c2 k) b3 (xor c3 k) b4 (xor c4 k)]
  have h1 : xor (xor (xor c1 k) (xor c2 k)) (xor (xor c3 k) (xor c4 k)) = xor (xor c1 c2) (xor c3 c4) := by
    cases k <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl
  rw [h1]

private theorem xor_split8 (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : Bool) :
    xor (xor (xor (xor x0 y0) (xor x1 y1)) (xor (xor x2 y2) (xor x3 y3)))
        (xor (xor (xor x4 y4) (xor x5 y5)) (xor (xor x6 y6) (xor x7 y7))) =
    xor (xor (xor (xor x0 x1) (xor x2 x3)) (xor (xor x4 x5) (xor x6 x7)))
        (xor (xor (xor y0 y1) (xor y2 y3)) (xor (xor y4 y5) (xor y6 y7))) := by
  rw [xor_split4 x0 y0 x1 y1 x2 y2 x3 y3, xor_split4 x4 y4 x5 y5 x6 y6 x7 y7,
      xor_swap4 (xor (xor x0 x1) (xor x2 x3)) (xor (xor y0 y1) (xor y2 y3))
                (xor (xor x4 x5) (xor x6 x7)) (xor (xor y4 y5) (xor y6 y7))]

theorem ayF_hasPolar4 : HasPolar4 6 ayPol ayF := by
  have hd0 : ∀ y : Vec 6, dotVec 6 0 y = false := fun y => by
    change xor (false && y ⟨0, by omega⟩) (xor (false && y ⟨1, by omega⟩) (xor (false && y ⟨2, by omega⟩)
      (xor (false && y ⟨3, by omega⟩) (xor (false && y ⟨4, by omega⟩) (xor (false && y ⟨5, by omega⟩) false))))) = false
    simp
  have hd1 : ∀ y : Vec 6, dotVec 6 1 y = y ⟨0, by omega⟩ := fun y => by
    change xor (true && y ⟨0, by omega⟩) (xor (false && y ⟨1, by omega⟩) (xor (false && y ⟨2, by omega⟩)
      (xor (false && y ⟨3, by omega⟩) (xor (false && y ⟨4, by omega⟩) (xor (false && y ⟨5, by omega⟩) false))))) = y ⟨0, by omega⟩
    simp
  have hd2 : ∀ y : Vec 6, dotVec 6 2 y = y ⟨1, by omega⟩ := fun y => by
    change xor (false && y ⟨0, by omega⟩) (xor (true && y ⟨1, by omega⟩) (xor (false && y ⟨2, by omega⟩)
      (xor (false && y ⟨3, by omega⟩) (xor (false && y ⟨4, by omega⟩) (xor (false && y ⟨5, by omega⟩) false))))) = y ⟨1, by omega⟩
    simp
  have hd4 : ∀ y : Vec 6, dotVec 6 4 y = y ⟨2, by omega⟩ := fun y => by
    change xor (false && y ⟨0, by omega⟩) (xor (false && y ⟨1, by omega⟩) (xor (true && y ⟨2, by omega⟩)
      (xor (false && y ⟨3, by omega⟩) (xor (false && y ⟨4, by omega⟩) (xor (false && y ⟨5, by omega⟩) false))))) = y ⟨2, by omega⟩
    simp
  have hd8 : ∀ y : Vec 6, dotVec 6 8 y = y ⟨3, by omega⟩ := fun y => by
    change xor (false && y ⟨0, by omega⟩) (xor (false && y ⟨1, by omega⟩) (xor (false && y ⟨2, by omega⟩)
      (xor (true && y ⟨3, by omega⟩) (xor (false && y ⟨4, by omega⟩) (xor (false && y ⟨5, by omega⟩) false))))) = y ⟨3, by omega⟩
    simp
  have hd16 : ∀ y : Vec 6, dotVec 6 16 y = y ⟨4, by omega⟩ := fun y => by
    change xor (false && y ⟨0, by omega⟩) (xor (false && y ⟨1, by omega⟩) (xor (false && y ⟨2, by omega⟩)
      (xor (false && y ⟨3, by omega⟩) (xor (true && y ⟨4, by omega⟩) (xor (false && y ⟨5, by omega⟩) false))))) = y ⟨4, by omega⟩
    simp
  have hd32 : ∀ y : Vec 6, dotVec 6 32 y = y ⟨5, by omega⟩ := fun y => by
    change xor (false && y ⟨0, by omega⟩) (xor (false && y ⟨1, by omega⟩) (xor (false && y ⟨2, by omega⟩)
      (xor (false && y ⟨3, by omega⟩) (xor (false && y ⟨4, by omega⟩) (xor (true && y ⟨5, by omega⟩) false))))) = y ⟨5, by omega⟩
    simp
  intro b x y
  rcases b with ⟨bv, hbv⟩
  match bv with
  | 0 =>
    change xor (xor (ayF 0 (xorVec x y)) (ayF 0 x)) (xor (ayF 0 y) (ayF 0 (zeroVec 6))) = polEval 6 ayPol 1 x y
    simp only [ayF, polEval, ayPol, b0, b1, b2, b3, matEval, matEvalAux, hd0, hd1, hd2, hd4, hd8, hd16, hd32,
      xorVec, zeroVec, Bool.and_false, Bool.xor_false, Bool.false_xor]
    simp only [Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte]
    cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;> cases x ⟨4, by omega⟩ <;> cases x ⟨5, by omega⟩ <;>
    cases y ⟨0, by omega⟩ <;> cases y ⟨1, by omega⟩ <;> cases y ⟨4, by omega⟩ <;> cases y ⟨5, by omega⟩ <;> rfl
  | 1 =>
    change xor (xor (ayF 1 (xorVec x y)) (ayF 1 x)) (xor (ayF 1 y) (ayF 1 (zeroVec 6))) = polEval 6 ayPol 2 x y
    simp only [ayF, polEval, ayPol, b0, b1, b2, b3, matEval, matEvalAux, hd0, hd1, hd2, hd4, hd8, hd16, hd32,
      xorVec, zeroVec, Bool.and_false, Bool.xor_false, Bool.false_xor]
    simp only [Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte]
    cases x ⟨2, by omega⟩ <;> cases x ⟨3, by omega⟩ <;> cases x ⟨4, by omega⟩ <;> cases x ⟨5, by omega⟩ <;>
    cases y ⟨2, by omega⟩ <;> cases y ⟨3, by omega⟩ <;> cases y ⟨4, by omega⟩ <;> cases y ⟨5, by omega⟩ <;> rfl
  | 2 =>
    change xor (xor (ayF 2 (xorVec x y)) (ayF 2 x)) (xor (ayF 2 y) (ayF 2 (zeroVec 6))) = polEval 6 ayPol 4 x y
    simp [ayF, polEval, ayPol, b0, b1, b2, b3, matEval, matEvalAux, hd0]
  | 3 =>
    change xor (xor (ayF 3 (xorVec x y)) (ayF 3 x)) (xor (ayF 3 y) (ayF 3 (zeroVec 6))) = polEval 6 ayPol 8 x y
    simp [ayF, polEval, ayPol, b0, b1, b2, b3, matEval, matEvalAux, hd0]
  | _ + 4 => omega

/-! ### 2. `oracleInputs_pair_eq_addWire` and `peel_first_gate_addWire` -/

/-- Any function invariant under `ker(s1, s2)` lies in `Aff (addWire (rawInputs 6) (s1 && s2))`
    whenever `(s1, s2)` admits dual vectors `e1, e2`. -/
theorem oracleInputs_pair_eq_addWire (s1 s2 : Nat) (e1 e2 : Vec 6)
    (h11 : dotVec 6 s1 e1 = true) (h12 : dotVec 6 s1 e2 = false)
    (h21 : dotVec 6 s2 e1 = false) (h22 : dotVec 6 s2 e2 = true) :
    ∀ f, oracleInputs 6 [s1, s2] f →
      Restriction.Aff (addWire (rawInputs 6) (mul (dotVec 6 s1) (dotVec 6 s2))) f := by
  rintro f (hf | hinv)
  · exact .base f (Or.inl hf)
  · let z0 := zeroVec 6
    let e12 := xorVec e1 e2
    let c0 := f z0
    let c1 := xor (f e1) c0
    let c2 := xor (f e2) c0
    let c3 := xor (xor (f e12) (f e1)) (xor (f e2) c0)
    have hEq : f = fun x =>
        xor c0 (xor (c1 && dotVec 6 s1 x) (xor (c2 && dotVec 6 s2 x) (c3 && (dotVec 6 s1 x && dotVec 6 s2 x)))) := by
      funext x
      cases h1 : dotVec 6 s1 x <;> cases h2 : dotVec 6 s2 x
      · have hd : ∀ wf ∈ ([s1, s2] : List Nat), dotVec 6 wf x = false := by
          intro wf hwf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
          rcases hwf with rfl | rfl <;> assumption
        have h := hinv z0 x hd
        have hx : xorVec z0 x = x := funext (fun i => by simp [xorVec, z0, zeroVec])
        rw [hx] at h; rw [h]; simp [c0]
      · have hd : ∀ wf ∈ ([s1, s2] : List Nat), dotVec 6 wf (xorVec e2 x) = false := by
          intro wf hwf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
          rcases hwf with rfl | rfl <;> simp [dotVec_xor_right, h12, h22, h1, h2]
        have h := hinv e2 (xorVec e2 x) hd
        have hx : xorVec e2 (xorVec e2 x) = x := funext (fun i => by simp only [xorVec]; cases e2 i <;> cases x i <;> rfl)
        rw [hx] at h; rw [h]; dsimp only [c0, c2]; simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
        cases f e2 <;> cases f z0 <;> rfl
      · have hd : ∀ wf ∈ ([s1, s2] : List Nat), dotVec 6 wf (xorVec e1 x) = false := by
          intro wf hwf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
          rcases hwf with rfl | rfl <;> simp [dotVec_xor_right, h11, h21, h1, h2]
        have h := hinv e1 (xorVec e1 x) hd
        have hx : xorVec e1 (xorVec e1 x) = x := funext (fun i => by simp only [xorVec]; cases e1 i <;> cases x i <;> rfl)
        rw [hx] at h; rw [h]; dsimp only [c0, c1]; simp only [Bool.and_false, Bool.and_true, Bool.xor_false]
        cases f e1 <;> cases f z0 <;> rfl
      · have hd : ∀ wf ∈ ([s1, s2] : List Nat), dotVec 6 wf (xorVec e12 x) = false := by
          intro wf hwf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
          rcases hwf with rfl | rfl <;> simp [e12, dotVec_xor_right, h11, h12, h21, h22, h1, h2]
        have h := hinv e12 (xorVec e12 x) hd
        have hx : xorVec e12 (xorVec e12 x) = x := funext (fun i => by simp only [xorVec]; cases e12 i <;> cases x i <;> rfl)
        rw [hx] at h; rw [h]; dsimp only [c0, c1, c2, c3]
        cases f e12 <;> cases f e1 <;> cases f e2 <;> cases f z0 <;> rfl
    rw [hEq]
    have hAffS1 : Restriction.Aff (addWire (rawInputs 6) (mul (dotVec 6 s1) (dotVec 6 s2))) (fun x => c1 && dotVec 6 s1 x) := by
      cases c1 with
      | false => exact .konst false
      | true => simpa using weaken (dotVec_aff 6 s1)
    have hAffS2 : Restriction.Aff (addWire (rawInputs 6) (mul (dotVec 6 s1) (dotVec 6 s2))) (fun x => c2 && dotVec 6 s2 x) := by
      cases c2 with
      | false => exact .konst false
      | true => simpa using weaken (dotVec_aff 6 s2)
    have hAffG : Restriction.Aff (addWire (rawInputs 6) (mul (dotVec 6 s1) (dotVec 6 s2)))
        (fun x => c3 && (dotVec 6 s1 x && dotVec 6 s2 x)) := by
      cases c3 with
      | false => exact .konst false
      | true => simpa [mul] using Restriction.Aff.base _ (Or.inr rfl)
    exact .add (.konst c0) (.add hAffS1 (.add hAffS2 hAffG))

private theorem program_image_id' {X : Type} {k : Nat} {B T : Family X}
    (p : Restriction.Program k B (image id T)) : Restriction.Program k B T :=
  decode p (fun f hf => .base f ⟨f, hf, rfl⟩)

private theorem dotVec6_zero (x : Vec 6) : dotVec 6 0 x = false := by
  change xor (false && x ⟨0, by omega⟩) (xor (false && x ⟨1, by omega⟩) (xor (false && x ⟨2, by omega⟩)
    (xor (false && x ⟨3, by omega⟩) (xor (false && x ⟨4, by omega⟩) (xor (false && x ⟨5, by omega⟩) false))))) = false
  simp

/-- Peel the first AND gate of a `(k + 1)`-gate program over `addWire (rawInputs 6) g`,
    where `g = mul (dotVec 6 s1) (dotVec 6 s2)`. -/
theorem peel_first_gate_addWire (s1 s2 : Nat) {k : Nat} {T : Family (Vec 6)}
    (p : Restriction.Program (k + 1) (addWire (rawInputs 6) (mul (dotVec 6 s1) (dotVec 6 s2))) T) :
    (Restriction.Program k (oracleInputs 6 [s1, s2]) T) ∨
    (∃ (w1 w2 : Nat) (c1 c2 : Bool),
      0 < w1 ∧ w1 < 64 ∧ 0 < w2 ∧ w2 < 64 ∧ w1 ≠ w2 ∧
      Restriction.Program k (oracleInputs 6 [s1, s2, w1, w2]) T ∧
      Restriction.Program k (addWire (addWire (rawInputs 6) (mul (dotVec 6 s1) (dotVec 6 s2)))
        (mul (fun x => xor c1 (dotVec 6 w1 x)) (fun x => xor c2 (dotVec 6 w2 x)))) T ∧
      (∀ w, w = w1 ∨ w = w2 ∨ w = xor11 w1 w2 →
        ∃ cw : Bool, Restriction.Program k (oracleInputs 5 [restrictForm 6 w s1, restrictForm 6 w s2])
          (image (restrictVecEmb 6 w cw) T))) ∨
    (∃ (w wL : Nat) (cw cL : Bool),
      0 < w ∧ w < 64 ∧ wL < 64 ∧
      Restriction.Program k (oracleInputs 5 [restrictForm 6 w s1, restrictForm 6 w s2])
        (image (restrictVecEmb 6 w cw) T) ∧
      Restriction.Program k (addWire (addWire (rawInputs 6) (mul (dotVec 6 s1) (dotVec 6 s2)))
        (mul (fun x => xor cL (xor (dotVec 6 wL x) (mul (dotVec 6 s1) (dotVec 6 s2) x)))
             (fun x => xor cw (dotVec 6 w x)))) T) := by
  let g : Signal (Vec 6) := mul (dotVec 6 s1) (dotVec 6 s2)
  have hgInv : oracleInputs 6 [s1, s2] g := Or.inr fun x d hd => by
    have h1 := hd s1 (.head _); have h2 := hd s2 (.tail _ (.head _))
    simp only [g, mul, dotVec_xor_right, h1, h2, Bool.xor_false]
  cases p with
  | @gate _ _ _ f1 f2 hf1 hf2 tail =>
    obtain ⟨a1, b1, hb1, hfe1⟩ := lastCoefficient hf1
    obtain ⟨a2, b2, hb2, hfe2⟩ := lastCoefficient hf2
    obtain ⟨w1, c1, hw1, hb1_eq⟩ := aff_rawInputs_form 6 (by omega) hb1
    obtain ⟨w2, c2, hw2, hb2_eq⟩ := aff_rawInputs_form 6 (by omega) hb2
    have hRed : Restriction.Aff (addWire (rawInputs 6) g) (mul f1 f2) →
        Restriction.Program k (oracleInputs 6 [s1, s2]) T := fun haff => by
      have hp := Restriction.discard tail id (fun f hf => .base f hf)
        (show Restriction.Aff (addWire (rawInputs 6) g) (Restriction.pull id (mul f1 f2)) from haff)
      exact program_image_id' (programPull (program_image_id' hp) id (C := oracleInputs 6 [s1, s2]) (by
        rintro f (hf | rfl); exact .base f (Or.inl hf); exact .base g hgInv))
    have hne_xor : ∀ u v : Nat, u < 64 → v < 64 → u ≠ v → 0 < xor11 u v := fun u v hu hv hne => by
      apply Nat.pos_of_ne_zero; intro h0; apply hne
      apply eq_of_bit11_eq u v (by omega) (by omega)
      intro i hi; have hb := bit11_xor11 u v i hi; rw [h0] at hb
      have hz : bit11 0 i = false := by match i with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => omega
      rw [hz] at hb; cases hbi1 : bit11 u i <;> cases hbi2 : bit11 v i <;> simp [hbi1, hbi2] at hb ⊢
    cases a1 <;> cases a2
    · -- (false, false): G1 does NOT use g
      have hf1_eq : f1 = fun x => xor c1 (dotVec 6 w1 x) := by rw [hfe1, hb1_eq]; funext x; simp [plus, scale]
      have hf2_eq : f2 = fun x => xor c2 (dotVec 6 w2 x) := by rw [hfe2, hb2_eq]; funext x; simp [plus, scale]
      by_cases h10 : w1 = 0
      · left; apply hRed
        have heq : mul f1 f2 = if c1 then f2 else fun _ => false := by
          funext x; simp only [mul]; rw [hf1_eq, h10]; dsimp only; rw [dotVec6_zero]; cases c1 <;> simp
        rw [heq]; cases c1; exact .konst false; exact hf2
      · by_cases h20 : w2 = 0
        · left; apply hRed
          have heq : mul f1 f2 = if c2 then f1 else fun _ => false := by
            funext x; simp only [mul]; rw [hf2_eq, h20]; dsimp only; rw [dotVec6_zero]; cases c2 <;> simp
          rw [heq]; cases c2; exact .konst false; exact hf1
        · by_cases heq12 : w1 = w2
          · left; apply hRed
            have heq : mul f1 f2 = if c1 == c2 then f1 else fun _ => false := by
              funext x; rw [hf1_eq, hf2_eq, heq12]
              cases c1 <;> cases c2 <;> simp [mul] <;> cases dotVec 6 w2 x <;> rfl
            rw [heq]; cases (c1 == c2); exact .konst false; exact hf1
          · right; left
            have hw1p : 0 < w1 := Nat.pos_of_ne_zero h10
            have hw2p : 0 < w2 := Nat.pos_of_ne_zero h20
            have hw3lt : xor11 w1 w2 < 64 := xor11_lt_pow2 6 w1 w2 (by omega) hw1 hw2
            have hw3p : 0 < xor11 w1 w2 := hne_xor w1 w2 hw1 hw2 heq12
            refine ⟨w1, w2, c1, c2, hw1p, hw1, hw2p, hw2, heq12, ?_, ?_, ?_⟩
            · exact program_image_id' (programPull tail id (C := oracleInputs 6 [s1, s2, w1, w2]) (by
                rintro f ((hf | rfl) | rfl)
                · exact .base f (Or.inl hf)
                · exact .base g (Or.inr fun x d hd => by
                    have h1 := hd s1 (.head _); have h2 := hd s2 (.tail _ (.head _))
                    simp only [g, mul, dotVec_xor_right, h1, h2, Bool.xor_false])
                · exact .base _ (Or.inr fun x d hd => by
                    have h1 := hd w1 (.tail _ (.tail _ (.head _)))
                    have h2 := hd w2 (.tail _ (.tail _ (.tail _ (.head _))))
                    simp only [Restriction.pull, id, mul, hf1_eq, hf2_eq, dotVec_xor_right, h1, h2, Bool.xor_false])))
            · rwa [hf1_eq, hf2_eq] at tail
            · rintro w (rfl | rfl | rfl)
              · refine ⟨c1, Restriction.discard tail (restrictVecEmb 6 w c1) (by
                    rintro f (hf | rfl)
                    · exact pull_oracleInputs_restrict 6 w (by omega) hw1p hw1 c1 [s1, s2] f (Or.inl hf)
                    · exact pull_oracleInputs_restrict 6 w (by omega) hw1p hw1 c1 [s1, s2] g hgInv) ?_⟩
                have hz : Restriction.pull (restrictVecEmb 6 w c1) (mul f1 f2) = fun _ => false := by
                  funext y; simp only [Restriction.pull, mul, hf1_eq, dotVec_restrictVecEmb 6 w (by omega) hw1p hw1 c1 y]
                  cases c1 <;> simp
                rw [hz]; exact .konst false
              · refine ⟨c2, Restriction.discard tail (restrictVecEmb 6 w c2) (by
                    rintro f (hf | rfl)
                    · exact pull_oracleInputs_restrict 6 w (by omega) hw2p hw2 c2 [s1, s2] f (Or.inl hf)
                    · exact pull_oracleInputs_restrict 6 w (by omega) hw2p hw2 c2 [s1, s2] g hgInv) ?_⟩
                have hz : Restriction.pull (restrictVecEmb 6 w c2) (mul f1 f2) = fun _ => false := by
                  funext y; simp only [Restriction.pull, mul, hf2_eq, dotVec_restrictVecEmb 6 w (by omega) hw2p hw2 c2 y]
                  cases c2 <;> simp
                rw [hz]; exact .konst false
              · let w3 := xor11 w1 w2; let c3 := xor c1 (xor c2 true)
                refine ⟨c3, Restriction.discard tail (restrictVecEmb 6 w3 c3) (by
                    rintro f (hf | rfl)
                    · exact pull_oracleInputs_restrict 6 w3 (by omega) hw3p hw3lt c3 [s1, s2] f (Or.inl hf)
                    · exact pull_oracleInputs_restrict 6 w3 (by omega) hw3p hw3lt c3 [s1, s2] g hgInv) ?_⟩
                have hz : Restriction.pull (restrictVecEmb 6 w3 c3) (mul f1 f2) = fun _ => false := by
                  funext y; simp only [Restriction.pull, mul, hf1_eq, hf2_eq]
                  have hd := dotVec_restrictVecEmb 6 w3 (by omega) hw3p hw3lt c3 y
                  rw [dotVec_xor11_left 6 (by omega) w1 w2] at hd
                  dsimp only [c3] at hd; revert hd
                  generalize dotVec 6 w1 (restrictVecEmb 6 w3 c3 y) = x1
                  generalize dotVec 6 w2 (restrictVecEmb 6 w3 c3 y) = x2
                  cases c1 <;> cases c2 <;> cases x1 <;> cases x2 <;> decide
                rw [hz]; exact .konst false
    · -- (false, true): G1 = (c1 ^^ dot w1) && (c2 ^^ dot w2 ^^ g)
      by_cases h10 : w1 = 0
      · left; apply hRed
        have heq : mul f1 f2 = if c1 then f2 else fun _ => false := by
          funext x; rw [hfe1, hb1_eq, h10]; simp only [mul, plus, scale, Bool.false_and, Bool.xor_false, dotVec6_zero]
          cases c1 <;> simp
        rw [heq]; cases c1; exact .konst false; exact hf2
      · right; right
        have hw1p : 0 < w1 := Nat.pos_of_ne_zero h10
        refine ⟨w1, w2, c1, c2, hw1p, hw1, hw2, ?_, ?_⟩
        · apply Restriction.discard tail (restrictVecEmb 6 w1 c1) (by
            rintro f (hf | rfl)
            · exact pull_oracleInputs_restrict 6 w1 (by omega) hw1p hw1 c1 [s1, s2] f (Or.inl hf)
            · exact pull_oracleInputs_restrict 6 w1 (by omega) hw1p hw1 c1 [s1, s2] g hgInv)
          have hz : Restriction.pull (restrictVecEmb 6 w1 c1) (mul f1 f2) = fun _ => false := by
            funext y; simp only [Restriction.pull, mul, hfe1, hb1_eq, plus, scale, Bool.false_and, Bool.xor_false,
              dotVec_restrictVecEmb 6 w1 (by omega) hw1p hw1 c1 y]
            cases c1 <;> simp
          rw [hz]; exact .konst false
        · have heq : mul f1 f2 = mul (fun x => xor c2 (xor (dotVec 6 w2 x) (g x))) (fun x => xor c1 (dotVec 6 w1 x)) := by
            funext x; rw [hfe1, hfe2, hb1_eq, hb2_eq]; simp only [mul, plus, scale, Bool.false_and, Bool.true_and, Bool.xor_false]
            dsimp only [g, mul]
            cases c1 <;> cases c2 <;> cases dotVec 6 w1 x <;> cases dotVec 6 w2 x <;> cases (dotVec 6 s1 x && dotVec 6 s2 x) <;> rfl
          rwa [heq] at tail
    · -- (true, false): G1 = (c1 ^^ dot w1 ^^ g) && (c2 ^^ dot w2)
      by_cases h20 : w2 = 0
      · left; apply hRed
        have heq : mul f1 f2 = if c2 then f1 else fun _ => false := by
          funext x; rw [hfe2, hb2_eq, h20]; simp only [mul, plus, scale, Bool.false_and, Bool.xor_false, dotVec6_zero]
          cases c2 <;> simp
        rw [heq]; cases c2; exact .konst false; exact hf1
      · right; right
        have hw2p : 0 < w2 := Nat.pos_of_ne_zero h20
        refine ⟨w2, w1, c2, c1, hw2p, hw2, hw1, ?_, ?_⟩
        · apply Restriction.discard tail (restrictVecEmb 6 w2 c2) (by
            rintro f (hf | rfl)
            · exact pull_oracleInputs_restrict 6 w2 (by omega) hw2p hw2 c2 [s1, s2] f (Or.inl hf)
            · exact pull_oracleInputs_restrict 6 w2 (by omega) hw2p hw2 c2 [s1, s2] g hgInv)
          have hz : Restriction.pull (restrictVecEmb 6 w2 c2) (mul f1 f2) = fun _ => false := by
            funext y; simp only [Restriction.pull, mul, hfe2, hb2_eq, plus, scale, Bool.false_and, Bool.xor_false,
              dotVec_restrictVecEmb 6 w2 (by omega) hw2p hw2 c2 y]
            cases c2 <;> simp
          rw [hz]; exact .konst false
        · have heq : mul f1 f2 = mul (fun x => xor c1 (xor (dotVec 6 w1 x) (g x))) (fun x => xor c2 (dotVec 6 w2 x)) := by
            funext x; rw [hfe1, hfe2, hb1_eq, hb2_eq]; simp only [mul, plus, scale, Bool.false_and, Bool.true_and, Bool.xor_false]
            dsimp only [g, mul]
            cases c1 <;> cases c2 <;> cases dotVec 6 w1 x <;> cases dotVec 6 w2 x <;> cases (dotVec 6 s1 x && dotVec 6 s2 x) <;> rfl
          rwa [heq] at tail
    · -- (true, true): G1 = (c1 ^^ dot w1 ^^ g) && (c2 ^^ dot w2 ^^ g) = (c1 ^^ dot w1 ^^ g) && (c1 ^^ c2 ^^ 1 ^^ dot (w1 ^^ w2))!
      by_cases heq12 : w1 = w2
      · left; apply hRed
        subst heq12
        have heq : mul f1 f2 = if c1 == c2 then f1 else fun _ => false := by
          funext x; rw [hfe1, hfe2, hb1_eq, hb2_eq]
          cases c1 <;> cases c2 <;> simp [mul, plus, scale] <;> cases dotVec 6 w1 x <;> cases g x <;> rfl
        rw [heq]; cases (c1 == c2); exact .konst false; exact hf1
      · right; right
        let w3 := xor11 w1 w2; let c3 := xor c1 (xor c2 true)
        have hw3lt : w3 < 64 := xor11_lt_pow2 6 w1 w2 (by omega) hw1 hw2
        have hw3p : 0 < w3 := hne_xor w1 w2 hw1 hw2 heq12
        have heq : mul f1 f2 = mul (fun x => xor c1 (xor (dotVec 6 w1 x) (g x))) (fun x => xor c3 (dotVec 6 w3 x)) := by
          funext x; rw [hfe1, hfe2, hb1_eq, hb2_eq]
          simp only [mul, plus, scale, Bool.true_and, w3, c3, dotVec_xor11_left 6 (by omega) w1 w2]
          dsimp only [g, mul]
          cases c1 <;> cases c2 <;> cases dotVec 6 w1 x <;> cases dotVec 6 w2 x <;> cases (dotVec 6 s1 x && dotVec 6 s2 x) <;> rfl
        refine ⟨w3, w1, c3, c1, hw3p, hw3lt, hw1, ?_, ?_⟩
        · apply Restriction.discard tail (restrictVecEmb 6 w3 c3) (by
            rintro f (hf | rfl)
            · exact pull_oracleInputs_restrict 6 w3 (by omega) hw3p hw3lt c3 [s1, s2] f (Or.inl hf)
            · exact pull_oracleInputs_restrict 6 w3 (by omega) hw3p hw3lt c3 [s1, s2] g hgInv)
          have hz : Restriction.pull (restrictVecEmb 6 w3 c3) (mul f1 f2) = fun _ => false := by
            funext y; rw [show Restriction.pull (restrictVecEmb 6 w3 c3) (mul f1 f2) y = mul f1 f2 (restrictVecEmb 6 w3 c3 y) from rfl, heq]
            simp only [mul, dotVec_restrictVecEmb 6 w3 (by omega) hw3p hw3lt c3 y]
            cases c3 <;> simp
          rw [hz]; exact .konst false
        · rwa [heq] at tail

/-! ### 3. Verified `Cert4O` tables killing 60/63 (`O07`) and 52/63 (`O05`) normals -/

def certO07Base : Cert4O := (.cut 3 9 [(.elim 2 1 [] [9,14] [48,16] .zero),(.elim 2 1 [] [9,14] [16,32] .zero),(.elim 2 1 [] [9,14] [32,48] .zero)])
def certO07YPlane : Cert4O := (.cut 3 9 [(.elim 2 1 [] [9,14] [48,16] .zero),(.elim 2 1 [] [9,14] [16,32] .zero),(.elim 2 1 [] [9,14] [32,48] .zero)])
def certO05Base : Cert4O := (.elim 3 1 [2] [2] [32] (.elim 2 1 [] [9,16] [32,4] .zero))

def checkSingleKillEntry (s1 s2 : Nat) (e : Nat × Pol4Data × Nat × Pol4Data × Cert4O) : Bool :=
  let (w, q1, w2, q2, c) := e
  let r1 := restrictForm 6 w s1
  let r2 := restrictForm 6 w s2
  (0 < w) && (w < 64) && checkRestrictPol 6 ayPol q1 w && (certOBound c == 3) &&
  if w2 == 0 then
    let pf := if (r1 != 0) && (r2 != 0) && (r1 != r2) then [r1, r2] else []
    checkCert4O 5 q1 pf 4 [1, 2] c
  else
    (0 < w2) && (w2 < 32) &&
    ((w2 == r1) || (w2 == r2) || (w2 == xor11 r1 r2)) &&
    checkRestrictPol 5 q1 q2 w2 &&
    checkCert4O 4 q2 [] 4 [1, 2] c

private theorem restrictForm_self_zero (n w : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n) :
    restrictForm n w w = 0 := by
  have hlt := restrictForm_lt n w w hn h0 hw
  apply eq_of_bit11_eq _ 0
    (Nat.lt_of_lt_of_le hlt (by rw [PolarOracleEngine.pow2_eq]; exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : n - 1 ≤ 11)))
    (by omega)
  intro i hi
  by_cases hin : i < n - 1
  · rw [restrictForm_bit n w w hn h0 hw ⟨i, hin⟩]
    have ⟨_, hpb⟩ := bit11_ctz11 n w hn h0 hw
    simp [hpb]
    match i with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => omega
  · rw [bit11_eq_false_of_lt_pow2 (n - 1) _ i (by omega) hlt (by omega)]
    match i with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => omega

private theorem restrictForm_xor_eq (n u v : Nat) (hn : n ≤ 11)
    (h0 : 0 < xor11 u v) (hw : xor11 u v < pow2 n) :
    restrictForm n (xor11 u v) u = restrictForm n (xor11 u v) v := by
  have hlu := restrictForm_lt n (xor11 u v) u hn h0 hw
  have hlv := restrictForm_lt n (xor11 u v) v hn h0 hw
  apply eq_of_bit11_eq _ _
    (Nat.lt_of_lt_of_le hlu (by rw [PolarOracleEngine.pow2_eq]; exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : n - 1 ≤ 11)))
    (Nat.lt_of_lt_of_le hlv (by rw [PolarOracleEngine.pow2_eq]; exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : n - 1 ≤ 11)))
  intro i hi
  by_cases hin : i < n - 1
  · rw [restrictForm_bit n (xor11 u v) u hn h0 hw ⟨i, hin⟩,
        restrictForm_bit n (xor11 u v) v hn h0 hw ⟨i, hin⟩]
    dsimp only
    have ⟨hp_lt', hp_bit'⟩ := bit11_ctz11 n (xor11 u v) hn h0 hw
    rw [bit11_xor11 u v (ctz11 (xor11 u v)) (by omega)] at hp_bit'
    have horig_lt : (if i < ctz11 (xor11 u v) then i else i + 1) < 11 := by split <;> omega
    rw [bit11_xor11 u v _ horig_lt]
    revert hp_bit'
    generalize bit11 u (ctz11 (xor11 u v)) = up; generalize bit11 v (ctz11 (xor11 u v)) = vp
    generalize bit11 u (if i < ctz11 (xor11 u v) then i else i + 1) = uo
    generalize bit11 v (if i < ctz11 (xor11 u v) then i else i + 1) = vo
    cases up <;> cases vp <;> cases uo <;> cases vo <;> decide
  · rw [bit11_eq_false_of_lt_pow2 (n - 1) _ i (by omega) hlu (by omega),
        bit11_eq_false_of_lt_pow2 (n - 1) _ i (by omega) hlv (by omega)]

private theorem outFam_image_pull {X Y : Type} (emb : Y → X) (F : Fin 4 → Signal X) (gs : List Nat) :
    image emb (outFam F gs) = outFam (fun b => Restriction.pull emb (F b)) gs := by
  funext f; apply propext; constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨g, hg, funext (fun y => ?_)⟩
    simp [Restriction.pull, comb4]
  · rintro ⟨g, hg, rfl⟩
    refine ⟨comb4 F g, ⟨g, hg, rfl⟩, funext (fun y => ?_)⟩
    simp [Restriction.pull, comb4]

theorem checkSingleKillEntry_sound (s1 s2 : Nat) (e : Nat × Pol4Data × Nat × Pol4Data × Cert4O)
    (hchk : checkSingleKillEntry s1 s2 e = true) (cw : Bool) {k : Nat}
    (prog : Restriction.Program k (oracleInputs 5 [restrictForm 6 e.1 s1, restrictForm 6 e.1 s2])
      (image (restrictVecEmb 6 e.1 cw) (outFam ayF [1, 2]))) : 3 ≤ k := by
  rcases e with ⟨w, q1, w2, q2, c⟩
  simp only [checkSingleKillEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hw0, hwlt⟩, hres1⟩, hbnd⟩, hrest⟩
  have ⟨hpol1, hwf1⟩ := checkRestrictPol_sound 6 (by omega) ayPol q1 w hw0 hwlt ayPol_wf hres1 ayF ayF_hasPolar4 cw
  let F1 : Fin 4 → Signal (Vec 5) := fun b => Restriction.pull (restrictVecEmb 6 w cw) (ayF b)
  rw [outFam_image_pull] at prog
  have hr1 : restrictForm 6 w s1 < 32 := restrictForm_lt 6 w s1 (by omega) hw0 hwlt
  have hr2 : restrictForm 6 w s2 < 32 := restrictForm_lt 6 w s2 (by omega) hw0 hwlt
  by_cases hw20 : w2 = 0
  · simp only [hw20, ↓reduceIte] at hrest
    split at hrest
    · rename_i hind
      have h := checkCert4O_sound 5 (by omega) q1 [restrictForm 6 w s1, restrictForm 6 w s2]
        (by intro wf hwf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf; rcases hwf with rfl | rfl <;> assumption)
        F1 hpol1 hwf1 4 [1, 2] c hrest prog
      omega
    · rename_i hind
      have hrank1 : ∃ r0 < 32, ∀ wf ∈ ([restrictForm 6 w s1, restrictForm 6 w s2] : List Nat), wf = 0 ∨ wf = r0 := by
        simp only [bne_iff_ne] at hind
        by_cases h1 : restrictForm 6 w s1 = 0
        · refine ⟨restrictForm 6 w s2, hr2, fun wf hwf => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf; rcases hwf with rfl | rfl; exact Or.inl h1; exact Or.inr rfl
        · by_cases h2 : restrictForm 6 w s2 = 0
          · refine ⟨restrictForm 6 w s1, hr1, fun wf hwf => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf; rcases hwf with rfl | rfl; exact Or.inr rfl; exact Or.inl h2
          · have heq : restrictForm 6 w s1 = restrictForm 6 w s2 :=
              Classical.byContradiction (fun hne => hind ⟨⟨h1, h2⟩, hne⟩)
            refine ⟨restrictForm 6 w s1, hr1, fun wf hwf => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf; rcases hwf with rfl | rfl; exact Or.inr rfl; exact Or.inr heq.symm
      obtain ⟨r0, hr0, hP⟩ := hrank1
      have prog0 : Restriction.Program k (oracleInputs 5 []) (outFam F1 [1, 2]) :=
        program_image_id' (programPull prog id (C := oracleInputs 5 []) (fun f hf =>
          affPull (i := id) (fun g hg => .base g (Or.inl hg)) (oracleInputs_rank1_aff 5 (by omega) r0 _ hr0 hP f hf)))
      have h := checkCert4O_sound 5 (by omega) q1 [] (fun _ h => by cases h) F1 hpol1 hwf1 4 [1, 2] c hrest prog0
      omega
  · simp only [hw20, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
    rcases hrest with ⟨⟨⟨⟨hw2p, hw2lt⟩, hw2in⟩, hres2⟩, hcert2⟩
    have ⟨hpol2, hwf2⟩ := checkRestrictPol_sound 5 (by omega) q1 q2 w2 hw2p hw2lt hwf1 hres2 F1 hpol1 false
    let F2 : Fin 4 → Signal (Vec 4) := fun b => Restriction.pull (restrictVecEmb 5 w2 false) (F1 b)
    have hrank1 : ∃ r0 < 16, ∀ wf ∈ ([restrictForm 6 w s1, restrictForm 6 w s2].map (restrictForm 5 w2)), wf = 0 ∨ wf = r0 := by
      rcases hw2in with (hw2e | hw2e) | hw2e
      · refine ⟨restrictForm 5 w2 (restrictForm 6 w s2), restrictForm_lt 5 w2 _ (by omega) hw2p hw2lt, fun wf hwf => ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hwf
        rcases hwf with rfl | rfl
        · rw [← hw2e]; exact Or.inl (restrictForm_self_zero 5 w2 (by omega) hw2p hw2lt)
        · exact Or.inr rfl
      · refine ⟨restrictForm 5 w2 (restrictForm 6 w s1), restrictForm_lt 5 w2 _ (by omega) hw2p hw2lt, fun wf hwf => ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hwf
        rcases hwf with rfl | rfl
        · exact Or.inr rfl
        · rw [← hw2e]; exact Or.inl (restrictForm_self_zero 5 w2 (by omega) hw2p hw2lt)
      · refine ⟨restrictForm 5 w2 (restrictForm 6 w s1), restrictForm_lt 5 w2 _ (by omega) hw2p hw2lt, fun wf hwf => ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hwf
        rcases hwf with rfl | rfl
        · exact Or.inr rfl
        · rw [hw2e]; exact Or.inr (restrictForm_xor_eq 5 (restrictForm 6 w s1) (restrictForm 6 w s2) (by omega) (by rw [← hw2e]; exact hw2p) (by rw [← hw2e]; exact hw2lt)).symm
    obtain ⟨r0, hr0, hP⟩ := hrank1
    have prog2 : Restriction.Program k (oracleInputs 4 []) (outFam F2 [1, 2]) := by
      rw [← outFam_image_pull]
      exact programPull prog (restrictVecEmb 5 w2 false) (C := oracleInputs 4 []) (fun f hf =>
        affPull (i := id) (fun g hg => .base g (Or.inl hg))
          (affPull (i := id) (oracleInputs_rank1_aff 4 (by omega) r0 _ hr0 hP)
            (pull_oracleInputs_restrict 5 w2 (by omega) hw2p hw2lt false _ f hf)))
    have h := checkCert4O_sound 4 (by omega) q2 [] (fun _ h => by cases h) F2 hpol2 hwf2 4 [1, 2] c hcert2 prog2
    omega

def o07SingleKills : List (Nat × Pol4Data × Nat × Pol4Data × Cert4O) := [
  (1, { p0 := [16,0,0,0,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 3, { p0 := [8,0,0,1], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [2,4] [8,1] (.elim 1 1 [] [1] [8] .zero))),
  (2, { p0 := [8,0,0,1,0], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 5, { p0 := [0,4,2,0], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [1,8] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (3, { p0 := [24,0,0,1,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 7, { p0 := [12,12,3,3], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [3,12] [4,1] (.elim 1 1 [] [1] [4] .zero))),
  (4, { p0 := [8,16,0,1,2], p1 := [0,0,16,0,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 5, { p0 := [8,4,2,1], p1 := [0,8,0,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,4] [8,2] (.elim 1 1 [] [2] [8] .zero))),
  (5, { p0 := [16,8,0,2,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 7, { p0 := [12,8,1,3], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [2,4] [8,1] (.elim 1 1 [] [1] [8] .zero))),
  (6, { p0 := [8,16,0,1,2], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [8,16,0,1,2], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.elim 3 2 [1] [4] [16] (.elim 2 1 [] [1,2] [8,16] .zero))),
  (7, { p0 := [24,8,0,3,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [24,8,0,3,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 7 [(.elim 2 1 [] [7,24] [8,2] .zero),(.elim 2 1 [] [7,8] [16,1] .zero),(.elim 2 1 [] [7,16] [8,1] .zero)])),
  (8, { p0 := [8,16,0,1,2], p1 := [0,0,8,4,0], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 6, { p0 := [4,8,1,2], p1 := [0,4,2,0], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,8] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (9, { p0 := [16,0,8,4,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [16,0,8,4,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 4 [(.elim 2 1 [] [4,8] [16,2] .zero),(.elim 2 1 [] [4,16] [8,1] .zero),(.elim 2 1 [] [4,24] [8,1] .zero)])),
  (10, { p0 := [8,0,16,1,4], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 7, { p0 := [4,12,3,2], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [1,8] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (11, { p0 := [24,0,8,5,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [24,0,8,5,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.elim 3 2 [1] [2] [8] (.elim 2 1 [] [1,4] [16,24] .zero))),
  (12, { p0 := [8,16,0,1,2], p1 := [0,0,24,4,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 7, { p0 := [12,4,3,1], p1 := [0,12,2,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,12] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (13, { p0 := [16,8,8,6,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [16,8,8,6,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.elim 3 2 [1] [6] [8] (.elim 2 1 [] [1,2] [16,8] .zero))),
  (14, { p0 := [8,16,16,1,6], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [8,16,16,1,6], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 3 [(.elim 2 1 [] [3,16] [8,4] .zero),(.elim 2 1 [] [3,24] [8,1] .zero),(.elim 2 1 [] [3,8] [16,1] .zero)])),
  (15, { p0 := [24,8,8,7,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 3, { p0 := [8,4,2,1], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [3,12] [4,1] (.elim 1 1 [] [1] [4] .zero))),
  (17, { p0 := [16,0,0,0,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 3, { p0 := [8,0,0,1], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [2,4] [8,1] (.elim 1 1 [] [1] [8] .zero))),
  (18, { p0 := [8,0,0,17,8], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 13, { p0 := [0,4,10,4], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [1,10] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (19, { p0 := [24,0,0,1,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 15, { p0 := [12,12,11,7], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [13,14] [4,5] (.elim 1 1 [] [1] [4] .zero))),
  (20, { p0 := [8,16,0,1,2], p1 := [0,0,16,0,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 13, { p0 := [8,4,2,1], p1 := [0,8,0,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,4] [8,2] (.elim 1 1 [] [2] [8] .zero))),
  (21, { p0 := [16,8,0,2,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 15, { p0 := [12,8,9,7], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [5,2] [1,8] (.elim 1 1 [] [1] [8] .zero))),
  (22, { p0 := [8,16,0,17,10], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [8,16,0,17,10], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 5 [(.elim 2 1 [] [5,6] [24,8] .zero),(.elim 2 1 [] [5,6] [8,16] .zero),(.elim 2 1 [] [5,6] [16,24] .zero)])),
  (23, { p0 := [24,8,0,3,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [24,8,0,3,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 11 [(.elim 2 1 [] [11,16] [2,4] .zero),(.elim 2 1 [] [11,12] [16,17] .zero),(.elim 2 1 [] [11,28] [1,4] .zero)])),
  (24, { p0 := [8,16,0,1,2], p1 := [0,0,8,20,8], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 6, { p0 := [4,8,1,2], p1 := [0,4,10,4], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,10] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (25, { p0 := [16,0,8,4,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [16,0,8,4,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 11 [(.elim 2 1 [] [11,4] [2,16] .zero),(.elim 2 1 [] [11,20] [4,1] .zero),(.elim 2 1 [] [11,20] [2,1] .zero)])),
  (26, { p0 := [8,0,16,17,12], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 7, { p0 := [4,12,11,6], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [1,10] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (27, { p0 := [24,0,8,5,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [24,0,8,5,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 3 [(.elim 2 1 [] [3,4] [8,16] .zero),(.elim 2 1 [] [3,4] [16,24] .zero),(.elim 2 1 [] [3,4] [24,8] .zero)])),
  (28, { p0 := [8,16,0,1,2], p1 := [0,0,24,4,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 7, { p0 := [12,4,3,1], p1 := [0,12,2,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,12] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (29, { p0 := [16,8,8,6,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [16,8,8,6,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 3 [(.elim 2 1 [] [3,4] [8,16] .zero),(.elim 2 1 [] [3,4] [16,24] .zero),(.elim 2 1 [] [3,4] [24,8] .zero)])),
  (30, { p0 := [8,16,16,17,14], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [8,16,16,17,14], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 13 [(.elim 2 1 [] [13,30] [6,4] .zero),(.elim 2 1 [] [13,16] [1,2] .zero),(.elim 2 1 [] [13,14] [16,17] .zero)])),
  (31, { p0 := [24,8,8,7,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 3, { p0 := [8,4,2,1], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [3,12] [4,1] (.elim 1 1 [] [1] [4] .zero))),
  (33, { p0 := [16,0,0,16,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 3, { p0 := [8,0,8,5], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [5,2] [1,8] (.elim 1 1 [] [1] [8] .zero))),
  (34, { p0 := [8,0,0,1,0], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 21, { p0 := [0,4,10,4], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [1,10] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (35, { p0 := [24,0,0,17,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 23, { p0 := [12,12,3,3], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [3,12] [4,1] (.elim 1 1 [] [1] [4] .zero))),
  (36, { p0 := [8,16,0,1,2], p1 := [0,0,16,16,12], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 21, { p0 := [8,4,10,5], p1 := [0,8,8,6], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,6] [10,2] (.elim 1 1 [] [2] [8] .zero))),
  (37, { p0 := [16,8,0,18,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 23, { p0 := [12,8,9,7], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [5,2] [1,8] (.elim 1 1 [] [1] [8] .zero))),
  (38, { p0 := [8,16,0,1,2], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [8,16,0,1,2], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 5 [(.elim 2 1 [] [5,6] [24,8] .zero),(.elim 2 1 [] [5,6] [8,16] .zero),(.elim 2 1 [] [5,6] [16,24] .zero)])),
  (39, { p0 := [24,8,0,19,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [24,8,0,19,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 19 [(.elim 2 1 [] [19,28] [6,2] .zero),(.elim 2 1 [] [19,28] [1,2] .zero),(.elim 2 1 [] [19,20] [9,8] .zero)])),
  (40, { p0 := [8,16,0,1,2], p1 := [0,0,8,4,0], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 6, { p0 := [4,8,1,2], p1 := [0,4,2,0], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,8] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (41, { p0 := [16,0,8,20,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [16,0,8,20,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 19 [(.elim 2 1 [] [19,12] [4,2] .zero),(.elim 2 1 [] [19,4] [1,9] .zero),(.elim 2 1 [] [19,8] [1,2] .zero)])),
  (42, { p0 := [8,0,16,1,4], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 7, { p0 := [4,12,3,2], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [1,8] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (43, { p0 := [24,0,8,21,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [24,0,8,21,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 3 [(.elim 2 1 [] [3,4] [8,16] .zero),(.elim 2 1 [] [3,4] [16,24] .zero),(.elim 2 1 [] [3,4] [24,8] .zero)])),
  (44, { p0 := [8,16,0,1,2], p1 := [0,0,24,20,12], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 7, { p0 := [12,4,3,1], p1 := [0,12,10,6], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,14] [6,2] (.elim 1 1 [] [2] [4] .zero))),
  (45, { p0 := [16,8,8,22,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [16,8,8,22,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 3 [(.elim 2 1 [] [3,4] [8,16] .zero),(.elim 2 1 [] [3,4] [16,24] .zero),(.elim 2 1 [] [3,4] [24,8] .zero)])),
  (46, { p0 := [8,16,16,1,6], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [8,16,16,1,6], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 21 [(.elim 2 1 [] [21,22] [12,8] .zero),(.elim 2 1 [] [21,30] [3,1] .zero),(.elim 2 1 [] [21,30] [2,1] .zero)])),
  (47, { p0 := [24,8,8,23,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 3, { p0 := [8,4,10,5], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [13,14] [4,5] (.elim 1 1 [] [1] [4] .zero))),
  (49, { p0 := [16,0,0,16,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 3, { p0 := [8,0,8,5], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [5,2] [1,8] (.elim 1 1 [] [1] [8] .zero))),
  (50, { p0 := [8,0,0,17,8], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 29, { p0 := [0,4,2,0], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [1,8] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (51, { p0 := [24,0,0,17,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 31, { p0 := [12,12,11,7], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [13,14] [4,5] (.elim 1 1 [] [1] [4] .zero))),
  (52, { p0 := [8,16,0,1,2], p1 := [0,0,16,16,12], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 29, { p0 := [8,4,10,5], p1 := [0,8,8,6], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,6] [10,2] (.elim 1 1 [] [2] [8] .zero))),
  (53, { p0 := [16,8,0,18,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 31, { p0 := [12,8,1,3], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [2,4] [8,1] (.elim 1 1 [] [1] [8] .zero))),
  (54, { p0 := [8,16,0,17,10], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [8,16,0,17,10], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 5 [(.elim 2 1 [] [5,6] [24,8] .zero),(.elim 2 1 [] [5,6] [8,16] .zero),(.elim 2 1 [] [5,6] [16,24] .zero)])),
  (55, { p0 := [24,8,0,19,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [24,8,0,19,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 19 [(.elim 2 1 [] [19,12] [4,2] .zero),(.elim 2 1 [] [19,24] [1,2] .zero),(.elim 2 1 [] [19,20] [9,8] .zero)])),
  (56, { p0 := [8,16,0,1,2], p1 := [0,0,8,20,8], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 6, { p0 := [4,8,1,2], p1 := [0,4,10,4], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,10] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (57, { p0 := [16,0,8,20,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [16,0,8,20,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 19 [(.elim 2 1 [] [19,28] [6,2] .zero),(.elim 2 1 [] [19,4] [1,9] .zero),(.elim 2 1 [] [19,28] [3,2] .zero)])),
  (58, { p0 := [8,0,16,17,12], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 7, { p0 := [4,12,11,6], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [1,10] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (59, { p0 := [24,0,8,21,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [24,0,8,21,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 3 [(.elim 2 1 [] [3,4] [8,16] .zero),(.elim 2 1 [] [3,4] [16,24] .zero),(.elim 2 1 [] [3,4] [24,8] .zero)])),
  (60, { p0 := [8,16,0,1,2], p1 := [0,0,24,20,12], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 7, { p0 := [12,4,3,1], p1 := [0,12,10,6], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,14] [6,2] (.elim 1 1 [] [2] [4] .zero))),
  (61, { p0 := [16,8,8,22,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [16,8,8,22,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 3 [(.elim 2 1 [] [3,4] [8,16] .zero),(.elim 2 1 [] [3,4] [16,24] .zero),(.elim 2 1 [] [3,4] [24,8] .zero)])),
  (62, { p0 := [8,16,16,17,14], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [8,16,16,17,14], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 21 [(.elim 2 1 [] [21,22] [12,8] .zero),(.elim 2 1 [] [21,14] [2,1] .zero),(.elim 2 1 [] [21,24] [2,1] .zero)])),
  (63, { p0 := [24,8,8,23,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 3, { p0 := [8,4,10,5], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [13,14] [4,5] (.elim 1 1 [] [1] [4] .zero)))
]

def o05SingleKills : List (Nat × Pol4Data × Nat × Pol4Data × Cert4O) := [
  (1, { p0 := [16,0,0,0,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [16,0,0,0,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.elim 3 1 [2] [1] [16] (.elim 2 1 [] [8,16] [2,4] .zero))),
  (2, { p0 := [8,0,0,1,0], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 5, { p0 := [0,4,2,0], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [1,8] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (3, { p0 := [24,0,0,1,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 7, { p0 := [12,12,3,3], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [3,12] [4,1] (.elim 1 1 [] [1] [4] .zero))),
  (4, { p0 := [8,16,0,1,2], p1 := [0,0,16,0,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [8,16,0,1,2], p1 := [0,0,16,0,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.elim 3 2 [1] [4] [16] (.elim 2 1 [] [1,2] [8,16] .zero))),
  (5, { p0 := [16,8,0,2,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [16,8,0,2,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.elim 3 1 [2] [1] [16] (.elim 2 1 [] [8,16] [2,4] .zero))),
  (6, { p0 := [8,16,0,1,2], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [8,16,0,1,2], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 5 [(.elim 2 1 [] [5,8] [16,2] .zero),(.elim 2 1 [] [5,16] [8,2] .zero),(.elim 2 1 [] [5,24] [8,1] .zero)])),
  (7, { p0 := [24,8,0,3,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [24,8,0,3,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 5 [(.elim 2 1 [] [5,8] [16,2] .zero),(.elim 2 1 [] [5,24] [8,2] .zero),(.elim 2 1 [] [5,16] [8,1] .zero)])),
  (9, { p0 := [16,0,8,4,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [16,0,8,4,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.elim 3 2 [1] [2] [8] (.elim 2 1 [] [1,4] [16,8] .zero))),
  (10, { p0 := [8,0,16,1,4], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 7, { p0 := [4,12,3,2], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [1,8] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (11, { p0 := [24,0,8,5,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [24,0,8,5,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 4 [(.elim 2 1 [] [4,8] [16,2] .zero),(.elim 2 1 [] [4,16] [8,1] .zero),(.elim 2 1 [] [4,24] [8,2] .zero)])),
  (13, { p0 := [16,8,8,6,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [16,8,8,6,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.elim 3 2 [1] [6] [8] (.elim 2 1 [] [1,2] [16,8] .zero))),
  (14, { p0 := [8,16,16,1,6], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [8,16,16,1,6], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 5 [(.elim 2 1 [] [5,8] [16,2] .zero),(.elim 2 1 [] [5,24] [8,1] .zero),(.elim 2 1 [] [5,16] [8,2] .zero)])),
  (15, { p0 := [24,8,8,7,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 3, { p0 := [8,4,2,1], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [3,12] [4,1] (.elim 1 1 [] [1] [4] .zero))),
  (18, { p0 := [8,0,0,17,8], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 5, { p0 := [0,4,10,4], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [1,10] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (19, { p0 := [24,0,0,1,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 15, { p0 := [12,12,11,7], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [13,14] [4,5] (.elim 1 1 [] [1] [4] .zero))),
  (20, { p0 := [8,16,0,1,2], p1 := [0,0,16,0,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 5, { p0 := [8,4,2,1], p1 := [0,8,0,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,4] [8,2] (.elim 1 1 [] [2] [8] .zero))),
  (22, { p0 := [8,16,0,17,10], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [8,16,0,17,10], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 5 [(.elim 2 1 [] [5,8] [16,2] .zero),(.elim 2 1 [] [5,16] [10,2] .zero),(.elim 2 1 [] [5,24] [9,1] .zero)])),
  (23, { p0 := [24,8,0,3,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [24,8,0,3,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 9 [(.elim 2 1 [] [9,12] [18,16] .zero),(.elim 2 1 [] [9,28] [1,3] .zero),(.elim 2 1 [] [9,28] [1,4] .zero)])),
  (24, { p0 := [8,16,0,1,2], p1 := [0,0,8,20,8], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 4, { p0 := [4,8,1,2], p1 := [0,0,8,4], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,2] [4,8] (.elim 1 1 [] [4] [8] .zero))),
  (25, { p0 := [16,0,8,4,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 2, { p0 := [8,4,2,1], p1 := [0,8,0,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,4] [8,2] (.elim 1 1 [] [2] [8] .zero))),
  (26, { p0 := [8,0,16,17,12], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 7, { p0 := [4,12,11,6], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [1,10] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (27, { p0 := [24,0,8,5,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [24,0,8,5,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 9 [(.elim 2 1 [] [9,4] [2,16] .zero),(.elim 2 1 [] [9,20] [4,5] .zero),(.elim 2 1 [] [9,20] [2,3] .zero)])),
  (28, { p0 := [8,16,0,1,2], p1 := [0,0,24,4,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 12, { p0 := [4,8,1,2], p1 := [0,0,8,4], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,2] [4,8] (.elim 1 1 [] [4] [8] .zero))),
  (29, { p0 := [16,8,8,6,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 2, { p0 := [8,4,2,1], p1 := [0,8,0,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,4] [8,2] (.elim 1 1 [] [2] [8] .zero))),
  (30, { p0 := [8,16,16,17,14], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [8,16,16,17,14], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 5 [(.elim 2 1 [] [5,8] [16,2] .zero),(.elim 2 1 [] [5,24] [9,1] .zero),(.elim 2 1 [] [5,16] [10,2] .zero)])),
  (31, { p0 := [24,8,8,7,1], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 11, { p0 := [8,4,10,5], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [13,14] [4,5] (.elim 1 1 [] [1] [4] .zero))),
  (33, { p0 := [16,0,0,16,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [16,0,0,16,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.elim 3 1 [2] [1] [16] (.elim 2 1 [] [20,8] [4,2] .zero))),
  (34, { p0 := [8,0,0,1,0], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 5, { p0 := [0,4,2,0], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [1,8] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (35, { p0 := [24,0,0,17,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 23, { p0 := [12,12,3,3], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [3,12] [4,1] (.elim 1 1 [] [1] [4] .zero))),
  (36, { p0 := [8,16,0,1,2], p1 := [0,0,16,16,12], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [8,16,0,1,2], p1 := [0,0,16,16,12], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.elim 3 1 [2] [13,2] [1,16] (.elim 1 1 [] [5] [16] .zero))),
  (37, { p0 := [16,8,0,18,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [16,8,0,18,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.elim 3 1 [2] [1] [16] (.elim 2 1 [] [20,8] [4,2] .zero))),
  (38, { p0 := [8,16,0,1,2], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [8,16,0,1,2], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 5 [(.elim 2 1 [] [5,8] [16,2] .zero),(.elim 2 1 [] [5,16] [8,2] .zero),(.elim 2 1 [] [5,24] [8,1] .zero)])),
  (39, { p0 := [24,8,0,19,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [24,8,0,19,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 17 [(.elim 2 1 [] [17,8] [4,2] .zero),(.elim 2 1 [] [17,8] [3,2] .zero),(.elim 2 1 [] [17,20] [9,8] .zero)])),
  (41, { p0 := [16,0,8,20,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [16,0,8,20,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.elim 3 1 [2] [1] [16] (.elim 2 1 [] [4,8] [16,2] .zero))),
  (42, { p0 := [8,0,16,1,4], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 7, { p0 := [4,12,3,2], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [1,8] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (43, { p0 := [24,0,8,21,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [24,0,8,21,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 17 [(.elim 2 1 [] [17,8] [4,2] .zero),(.elim 2 1 [] [17,4] [1,8] .zero),(.elim 2 1 [] [17,8] [3,2] .zero)])),
  (45, { p0 := [16,8,8,22,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [16,8,8,22,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.elim 3 1 [2] [1] [16] (.elim 2 1 [] [4,8] [16,2] .zero))),
  (46, { p0 := [8,16,16,1,6], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [8,16,16,1,6], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 5 [(.elim 2 1 [] [5,8] [16,2] .zero),(.elim 2 1 [] [5,24] [8,1] .zero),(.elim 2 1 [] [5,16] [8,2] .zero)])),
  (47, { p0 := [24,8,8,23,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 19, { p0 := [8,4,2,1], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [3,12] [4,1] (.elim 1 1 [] [1] [4] .zero))),
  (50, { p0 := [8,0,0,17,8], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 5, { p0 := [0,4,10,4], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [1,10] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (51, { p0 := [24,0,0,17,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 31, { p0 := [12,12,11,7], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 2 [1] [13,14] [4,5] (.elim 1 1 [] [1] [4] .zero))),
  (52, { p0 := [8,16,0,1,2], p1 := [0,0,16,16,12], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 5, { p0 := [8,4,2,1], p1 := [0,8,8,6], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,6] [8,2] (.elim 1 1 [] [2] [8] .zero))),
  (54, { p0 := [8,16,0,17,10], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [8,16,0,17,10], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 5 [(.elim 2 1 [] [5,8] [16,2] .zero),(.elim 2 1 [] [5,16] [10,2] .zero),(.elim 2 1 [] [5,24] [9,1] .zero)])),
  (55, { p0 := [24,8,0,19,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [24,8,0,19,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 17 [(.elim 2 1 [] [17,24] [6,2] .zero),(.elim 2 1 [] [17,12] [3,2] .zero),(.elim 2 1 [] [17,20] [9,8] .zero)])),
  (56, { p0 := [8,16,0,1,2], p1 := [0,0,8,20,8], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 4, { p0 := [4,8,1,2], p1 := [0,0,8,4], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,2] [4,8] (.elim 1 1 [] [4] [8] .zero))),
  (57, { p0 := [16,0,8,20,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 2, { p0 := [8,4,10,5], p1 := [0,8,0,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,4] [10,2] (.elim 1 1 [] [2] [8] .zero))),
  (58, { p0 := [8,0,16,17,12], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 7, { p0 := [4,12,11,6], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [1,10] [4,2] (.elim 1 1 [] [2] [4] .zero))),
  (59, { p0 := [24,0,8,21,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [24,0,8,21,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 17 [(.elim 2 1 [] [17,24] [6,2] .zero),(.elim 2 1 [] [17,4] [1,8] .zero),(.elim 2 1 [] [17,28] [1,2] .zero)])),
  (60, { p0 := [8,16,0,1,2], p1 := [0,0,24,20,12], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 28, { p0 := [4,8,1,2], p1 := [0,0,8,4], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,2] [4,8] (.elim 1 1 [] [4] [8] .zero))),
  (61, { p0 := [16,8,8,22,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 2, { p0 := [8,4,10,5], p1 := [0,8,0,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [2] [1,4] [10,2] (.elim 1 1 [] [2] [8] .zero))),
  (62, { p0 := [8,16,16,17,14], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 0, { p0 := [8,16,16,17,14], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, (.cut 3 5 [(.elim 2 1 [] [5,8] [16,2] .zero),(.elim 2 1 [] [5,24] [9,1] .zero),(.elim 2 1 [] [5,16] [10,2] .zero)])),
  (63, { p0 := [24,8,8,23,9], p1 := [0,8,16,2,4], p2 := [0,0,0,0,0], p3 := [0,0,0,0,0] }, 27, { p0 := [8,4,10,5], p1 := [4,8,1,2], p2 := [0,0,0,0], p3 := [0,0,0,0] }, (.elim 3 1 [3] [13,14] [4,5] (.elim 1 1 [] [1] [4] .zero)))
]

theorem certO07Base_ok : checkCert4O 6 ayPol [6, 11] 4 [1, 2] certO07Base = true := rfl
theorem certO07YPlane_ok : checkCert4O 6 ayPol [6, 11, 16, 32] 4 [1, 2] certO07YPlane = true := rfl
theorem certO05Base_ok : checkCert4O 6 ayPol [4, 9] 4 [1, 2] certO05Base = true := rfl
theorem o07SingleKills_ok : o07SingleKills.all (checkSingleKillEntry 6 11) = true := rfl
theorem o05SingleKills_ok : o05SingleKills.all (checkSingleKillEntry 4 9) = true := rfl

theorem o07SingleKills_cover :
    (List.range 63).all (fun i =>
      let w := i + 1
      (w == 16) || (w == 32) || (w == 48) || o07SingleKills.any (fun e => e.1 == w)) = true := rfl

theorem o05SingleKills_cover :
    (List.range 63).all (fun i =>
      let w := i + 1
      (w == 8) || (w == 12) || (w == 16) || (w == 17) || (w == 21) ||
      (w == 32) || (w == 40) || (w == 44) || (w == 48) || (w == 49) || (w == 53) ||
      o05SingleKills.any (fun e => e.1 == w)) = true := rfl

private theorem o07_normal_killed (w : Nat) (hw0 : 0 < w) (hw : w < 64)
    (hne1 : w ≠ 16) (hne2 : w ≠ 32) (hne3 : w ≠ 48) (cw : Bool)
    (p : Restriction.Program 2 (oracleInputs 5 [restrictForm 6 w 6, restrictForm 6 w 11])
      (image (restrictVecEmb 6 w cw) (outFam ayF [1, 2]))) : False := by
  have hmem := (List.all_eq_true.mp o07SingleKills_cover) (w - 1) (List.mem_range.mpr (by omega))
  have hw_eq : w - 1 + 1 = w := by omega
  simp only [hw_eq, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hmem
  rcases hmem with ((rfl | rfl) | rfl) | ⟨e, he_mem, he_w⟩
  · exact hne1 rfl
  · exact hne2 rfl
  · exact hne3 rfl
  · have hchk := (List.all_eq_true.mp o07SingleKills_ok) e he_mem
    rw [← he_w] at p
    have h3 := checkSingleKillEntry_sound 6 11 e hchk cw p
    omega

private theorem o05_normal_killed (w : Nat) (hw0 : 0 < w) (hw : w < 64)
    (hnot : w ≠ 8 ∧ w ≠ 12 ∧ w ≠ 16 ∧ w ≠ 17 ∧ w ≠ 21 ∧ w ≠ 32 ∧ w ≠ 40 ∧ w ≠ 44 ∧ w ≠ 48 ∧ w ≠ 49 ∧ w ≠ 53)
    (cw : Bool)
    (p : Restriction.Program 2 (oracleInputs 5 [restrictForm 6 w 4, restrictForm 6 w 9])
      (image (restrictVecEmb 6 w cw) (outFam ayF [1, 2]))) : False := by
  have hmem := (List.all_eq_true.mp o05SingleKills_cover) (w - 1) (List.mem_range.mpr (by omega))
  have hw_eq : w - 1 + 1 = w := by omega
  simp only [hw_eq, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hmem
  rcases hmem with ((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | ⟨e, he_mem, he_w⟩
  · exact hnot.1 rfl
  · exact hnot.2.1 rfl
  · exact hnot.2.2.1 rfl
  · exact hnot.2.2.2.1 rfl
  · exact hnot.2.2.2.2.1 rfl
  · exact hnot.2.2.2.2.2.1 rfl
  · exact hnot.2.2.2.2.2.2.1 rfl
  · exact hnot.2.2.2.2.2.2.2.1 rfl
  · exact hnot.2.2.2.2.2.2.2.2.1 rfl
  · exact hnot.2.2.2.2.2.2.2.2.2.1 rfl
  · exact hnot.2.2.2.2.2.2.2.2.2.2 rfl
  · have hchk := (List.all_eq_true.mp o05SingleKills_ok) e he_mem
    rw [← he_w] at p
    have h3 := checkSingleKillEntry_sound 4 9 e hchk cw p
    omega

/-! ### 4. Pure-algebra helpers on 6-bit vectors `(a, b, c, d, y0, y1)` -/

def mkV6 (a b c d y0 y1 : Bool) : Vec 6
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => y0
  | ⟨5, _⟩ => y1

/-- Any `f ∈ Aff (rawInputs 6)` has the explicit affine form `c0 ⊕ ca a ⊕ cb b ⊕ cc c ⊕ cd d ⊕ cy0 y0 ⊕ cy1 y1`. -/
theorem aff_raw6_explicit {f : Signal (Vec 6)} (hf : Restriction.Aff (rawInputs 6) f) :
    ∃ (c0 ca cb cc cd cy0 cy1 : Bool),
      ∀ a b c d y0 y1, f (mkV6 a b c d y0 y1) =
        xor c0 (xor (ca && a) (xor (cb && b) (xor (cc && c) (xor (cd && d) (xor (cy0 && y0) (cy1 && y1)))))) := by
  induction hf with
  | konst k => exact ⟨k, false, false, false, false, false, false, fun _ _ _ _ _ _ => by simp⟩
  | base g hg =>
    obtain ⟨⟨i, hi⟩, rfl⟩ := hg
    match i with
    | 0 => exact ⟨false, true, false, false, false, false, false, fun _ _ _ _ _ _ => by simp [mkV6]⟩
    | 1 => exact ⟨false, false, true, false, false, false, false, fun _ _ _ _ _ _ => by simp [mkV6]⟩
    | 2 => exact ⟨false, false, false, true, false, false, false, fun _ _ _ _ _ _ => by simp [mkV6]⟩
    | 3 => exact ⟨false, false, false, false, true, false, false, fun _ _ _ _ _ _ => by simp [mkV6]⟩
    | 4 => exact ⟨false, false, false, false, false, true, false, fun _ _ _ _ _ _ => by simp [mkV6]⟩
    | 5 => exact ⟨false, false, false, false, false, false, true, fun _ _ _ _ _ _ => by simp [mkV6]⟩
    | _ + 6 => omega
  | add _ _ ih1 ih2 =>
    obtain ⟨c0, ca, cb, cc, cd, cy0, cy1, h1⟩ := ih1
    obtain ⟨d0, da, db, dc, dd, dy0, dy1, h2⟩ := ih2
    refine ⟨xor c0 d0, xor ca da, xor cb db, xor cc dc, xor cd dd, xor cy0 dy0, xor cy1 dy1,
      fun a b c d y0 y1 => ?_⟩
    simp only [plus, h1, h2]
    rw [xor_add_const, xor_add_bit, xor_add_bit, xor_add_bit, xor_add_bit, xor_add_bit]
    cases cy1 <;> cases dy1 <;> cases y1 <;> rfl

/-- Extract the 1-gate equation from a 2-gate program computing `{f0, f1}`:
    some nonzero linear combination `t ∈ {f0, f1, f0 ⊕ f1}` satisfies `t = A ⊕ (U && V)`
    with `A, U, V ∈ Aff B`. -/
theorem two_gate_one_combo_eq {X : Type} {B : Family X} {f0 f1 : Signal X}
    (p : Restriction.Program 2 B (fun f => f = f0 ∨ f = f1)) :
    ∃ (m0 m1 : Bool), (m0 = true ∨ m1 = true) ∧
      ∃ (A U V : Signal X), Restriction.Aff B A ∧ Restriction.Aff B U ∧ Restriction.Aff B V ∧
        ∀ x, xor (m0 && f0 x) (m1 && f1 x) = xor (A x) (U x && V x) := by
  cases p with
  | @gate _ _ _ u v hu hv tail =>
    cases tail with
    | @gate _ _ _ u2 v2 hu2 hv2 tail2 =>
      cases tail2 with
      | done dec =>
        obtain ⟨c0, b0, hb0, heq0⟩ := lastCoefficient (dec f0 (Or.inl rfl))
        obtain ⟨c1, b1, hb1, heq1⟩ := lastCoefficient (dec f1 (Or.inr rfl))
        have hdone : ∀ (m0 m1 : Bool), (m0 = true ∨ m1 = true) →
            Restriction.Aff (addWire B (mul u v)) (fun x => xor (m0 && f0 x) (m1 && f1 x)) →
            ∃ (m0 m1 : Bool), (m0 = true ∨ m1 = true) ∧
              ∃ (A U V : Signal X), Restriction.Aff B A ∧ Restriction.Aff B U ∧ Restriction.Aff B V ∧
                ∀ x, xor (m0 && f0 x) (m1 && f1 x) = xor (A x) (U x && V x) := fun m0 m1 hm haff => by
          obtain ⟨cg, bg, hbg, hgeq⟩ := lastCoefficient haff
          cases cg with
          | false =>
            exact ⟨m0, m1, hm, bg, fun _ => false, fun _ => false, hbg, .konst false, .konst false, fun x => by
              have := congrFun hgeq x; simpa [plus, scale] using this⟩
          | true =>
            exact ⟨m0, m1, hm, bg, u, v, hbg, hu, hv, fun x => by
              have := congrFun hgeq x; simpa [plus, scale, mul] using this⟩
        cases c0 with
        | false =>
          apply hdone true false (Or.inl rfl)
          have heq : (fun x => xor (true && f0 x) (false && f1 x)) = b0 := funext (fun x => by
            have := congrFun heq0 x; simpa [plus, scale] using this)
          rw [heq]; exact hb0
        | true =>
          cases c1 with
          | false =>
            apply hdone false true (Or.inr rfl)
            have heq : (fun x => xor (false && f0 x) (true && f1 x)) = b1 := funext (fun x => by
              have := congrFun heq1 x; simpa [plus, scale] using this)
            rw [heq]; exact hb1
          | true =>
            apply hdone true true (Or.inl rfl)
            have heq : (fun x => xor (true && f0 x) (true && f1 x)) = plus b0 b1 := funext (fun x => by
              have h0 := congrFun heq0 x; have h1 := congrFun heq1 x
              simp only [plus, scale, Bool.true_and] at h0 h1 ⊢
              rw [h0, h1]; cases b0 x <;> cases b1 x <;> cases mul u2 v2 x <;> rfl)
            rw [heq]; exact .add hb0 hb1

/-- Helper: extract explicit `(raw, g, G1)` decomposition of any `f ∈ Aff (addWire (addWire (rawInputs 6) g) G1)`. -/
theorem aff_raw6_two_wires {g G1 : Signal (Vec 6)} {f : Signal (Vec 6)}
    (hf : Restriction.Aff (addWire (addWire (rawInputs 6) g) G1) f) :
    ∃ (c0 ca cb cc cd cy0 cy1 cg cG : Bool),
      ∀ a b c d y0 y1, f (mkV6 a b c d y0 y1) =
        xor (xor c0 (xor (ca && a) (xor (cb && b) (xor (cc && c) (xor (cd && d) (xor (cy0 && y0) (cy1 && y1)))))))
            (xor (cg && g (mkV6 a b c d y0 y1)) (cG && G1 (mkV6 a b c d y0 y1))) := by
  obtain ⟨cG, f1, hf1, heq1⟩ := lastCoefficient hf
  obtain ⟨cg, f0, hf0, heq0⟩ := lastCoefficient hf1
  obtain ⟨c0, ca, cb, cc, cd, cy0, cy1, h0⟩ := aff_raw6_explicit hf0
  refine ⟨c0, ca, cb, cc, cd, cy0, cy1, cg, cG, fun a b c d y0 y1 => ?_⟩
  have h1 := congrFun heq1 (mkV6 a b c d y0 y1)
  have h2 := congrFun heq0 (mkV6 a b c d y0 y1)
  simp only [plus, scale] at h1 h2
  rw [h1, h2, h0]
  generalize (c0 ^^ (ca && a ^^ (cb && b ^^ (cc && c ^^ (cd && d ^^ (cy0 && y0 ^^ cy1 && y1)))))) = l
  generalize (cg && g (mkV6 a b c d y0 y1)) = xg
  generalize (cG && G1 (mkV6 a b c d y0 y1)) = xG
  cases l <;> cases xg <;> cases xG <;> rfl

/-! ### 5. Pure-algebra proof of `o07_single_col_lower` (`MC(Ay | oracle(O07)) ≥ 4`) -/

private def gO07 : Signal (Vec 6) := mul (dotVec 6 6) (dotVec 6 11)

private theorem gO07_mkV6 (a b c d y0 y1 : Bool) :
    gO07 (mkV6 a b c d y0 y1) = (xor b c && xor a (xor b d)) := by
  simp only [gO07, mul, dotVec, finRange6, List.foldr_cons, List.foldr_nil,
    bit11, b0, b1, b2, b3, b4, b5, mkV6, Bool.xor_false]
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- **Pure-Algebra Core for `O07`:** No 2-gate circuit over `raw ∪ {gO07, (L0 ⊕ gO07)(y0 ⊕ cy)}`
    can compute `{a y0 ⊕ b y1, c y0 ⊕ d y1}` (universally for ALL affine `L0` and `cy`!). -/
private theorem o07_no_2gates_with_y0_gate (L0 : Signal (Vec 6)) (hL0 : Restriction.Aff (rawInputs 6) L0) (cy : Bool)
    (p : Restriction.Program 2
      (addWire (addWire (rawInputs 6) gO07)
        (mul (fun x => xor (L0 x) (gO07 x)) (fun x => xor cy (x ⟨4, by omega⟩))))
      (fun f => f = ayF 0 ∨ f = ayF 1)) : False := by
  let G1 : Signal (Vec 6) := mul (fun x => xor (L0 x) (gO07 x)) (fun x => xor cy (x ⟨4, by omega⟩))
  obtain ⟨m0, m1, hm, A, U, V, hA, hU, hV, heq⟩ := two_gate_one_combo_eq p
  obtain ⟨a0, aa, ab, ac, ad, ay0, ay1, ag, aG, hAf⟩ := aff_raw6_two_wires hA
  obtain ⟨u0, ua, ub, uc, ud, uy0, uy1, ug, uG, hUf⟩ := aff_raw6_two_wires hU
  obtain ⟨v0, va, vb, vc, vd, vy0, vy1, vg, vG, hVf⟩ := aff_raw6_two_wires hV
  obtain ⟨l0, la, lb, lc, ld, ly0, ly1, hL0f⟩ := aff_raw6_explicit hL0
  -- Evaluate `heq` at `mkV6 a b c d y0 y1`
  have hpt : ∀ a b c d y0 y1,
      xor (m0 && xor (a && y0) (b && y1)) (m1 && xor (c && y0) (d && y1)) =
      xor (xor (xor a0 (xor (aa && a) (xor (ab && b) (xor (ac && c) (xor (ad && d) (xor (ay0 && y0) (ay1 && y1)))))))
               (xor (ag && (xor b c && xor a (xor b d)))
                    (aG && (xor (xor l0 (xor (la && a) (xor (lb && b) (xor (lc && c) (xor (ld && d) (xor (ly0 && y0) (ly1 && y1)))))))
                                (xor b c && xor a (xor b d)) && xor cy y0))))
          ((xor (xor u0 (xor (ua && a) (xor (ub && b) (xor (uc && c) (xor (ud && d) (xor (uy0 && y0) (uy1 && y1)))))))
                (xor (ug && (xor b c && xor a (xor b d)))
                     (uG && (xor (xor l0 (xor (la && a) (xor (lb && b) (xor (lc && c) (xor (ld && d) (xor (ly0 && y0) (ly1 && y1)))))))
                                 (xor b c && xor a (xor b d)) && xor cy y0)))) &&
           (xor (xor v0 (xor (va && a) (xor (vb && b) (xor (vc && c) (xor (vd && d) (xor (vy0 && y0) (vy1 && y1)))))))
                (xor (vg && (xor b c && xor a (xor b d)))
                     (vG && (xor (xor l0 (xor (la && a) (xor (lb && b) (xor (lc && c) (xor (ld && d) (xor (ly0 && y0) (ly1 && y1)))))))
                                 (xor b c && xor a (xor b d)) && xor cy y0))))) := fun a b c d y0 y1 => by
    have h := heq (mkV6 a b c d y0 y1)
    rw [hAf, hUf, hVf] at h
    simpa [ayF, G1, mul, mkV6, gO07_mkV6, hL0f] using h
  -- Step 1: On `y0 = cy`, `G1 = 0`! Extract `∂_{y1}` equation:
  -- `xor (m0 && b) (m1 && d) = xor ay1 (xor (uy1 && V0) (xor (vy1 && U0) (uy1 && vy1)))`
  have hy1_deriv : ∀ a b c d,
      xor (m0 && b) (m1 && d) =
      xor ay1
        (xor (uy1 && xor (xor v0 (xor (va && a) (xor (vb && b) (xor (vc && c) (xor (vd && d) (vy0 && cy))))))
                         (vg && (xor b c && xor a (xor b d))))
          (xor (vy1 && xor (xor u0 (xor (ua && a) (xor (ub && b) (xor (uc && c) (xor (ud && d) (uy0 && cy))))))
                           (ug && (xor b c && xor a (xor b d))))
               (uy1 && vy1))) := by
    intro a b c d
    have h0 := hpt a b c d cy false
    have h1 := hpt a b c d cy true
    have hcy : xor cy cy = false := by cases cy <;> rfl
    simp only [hcy, Bool.and_false, Bool.xor_false, Bool.and_true] at h0 h1
    have hx := xor_eq_of_eq h0 h1
    have hlhs : xor (xor (m0 && (a && cy)) (m1 && (c && cy)))
                    (xor (m0 && xor (a && cy) b) (m1 && xor (c && cy) d)) = xor (m0 && b) (m1 && d) := by
      generalize (a && cy) = x1; generalize (c && cy) = x2
      cases m0 <;> cases m1 <;> cases b <;> cases d <;> cases x1 <;> cases x2 <;> rfl
    rw [hlhs] at hx; rw [hx]
    have hshift : ∀ (x0 x1 x2 x3 x4 x5 x6 xg : Bool),
        xor (xor x0 (xor x1 (xor x2 (xor x3 (xor x4 (xor x5 x6)))))) xg =
        xor (xor (xor x0 (xor x1 (xor x2 (xor x3 (xor x4 x5))))) xg) x6 := by
      intro x0 x1 x2 x3 x4 x5 x6 xg
      have hre : xor x0 (xor x1 (xor x2 (xor x3 (xor x4 (xor x5 x6))))) =
                 xor (xor x0 (xor x1 (xor x2 (xor x3 (xor x4 x5))))) x6 := by
        simp only [Bool.xor_assoc]
      rw [hre]
      generalize (xor x0 (xor x1 (xor x2 (xor x3 (xor x4 x5))))) = s
      cases s <;> cases x6 <;> cases xg <;> rfl
    simp only [hshift]
    exact xor_deriv_mul _ _ _ _ _ _
  -- Take `∂_a ∂_c` of `hy1_deriv` at `(b = false, d = false)`: forces `uy1 && vg = vy1 && ug`!
  -- And check `hy1_deriv` at `(a,b,c,d) ∈ {(0,0,0,0), (1,0,0,0), (0,0,1,0), (1,0,1,0), (0,1,0,0), (0,0,0,1)}`!
  have h1 := hy1_deriv false false false false
  have h2 := hy1_deriv true false false false
  have h3 := hy1_deriv false false true false
  have h4 := hy1_deriv true false true false
  have h5 := hy1_deriv false true false false
  have h6 := hy1_deriv false false false true
  -- Step 2: Check `∂_a ∂_c` on `y0 = cy, y1 = false` and `y0 = cy, y1 = true` at `(b=0, d=0)` and `(b=1, d=0)` and `(b=0, d=1)`!
  -- Wait: on `y0 = cy`, `U_0` and `V_0` MUST have `ug = vg = ag = false` and `ua=uc=va=vc=false`, `ub=m0, ud=m1` (or vice versa)!
  -- Let's prove directly that on `y0 = !cy`, restricting to `(β = 0, y1 = 0)` gives a contradiction!
  -- Specifically, pick `(b0, d0)` as a function of `(m0, m1)` so `β(b0, d0) = false`:
  --   m0=T, m1=F → β = b → pick b=0, d=0, y1=0, varying (a, c)
  --   m0=F, m1=T → β = d → pick b=0, d=0, y1=0, varying (a, c)
  --   m0=T, m1=T → β = b^d → pick b=0, d=0, y1=0, varying (a, c)
  -- WAIT A SECOND!! `(b = false, d = false, y1 = false)` ALREADY HAS `β = false` FOR ALL THREE `(m0, m1)`!!
  -- CHECK THAT!! When `b = false, d = false`:
  --   - `m0=T, m1=F`: `β = b = false`, `α = a`, `g = c && a`!
  --   - `m0=F, m1=T`: `β = d = false`, `α = c`, `g = c && a`!
  --   - `m0=T, m1=T`: `β = b^d = false`, `α = a^c`, `g = c && a`!
  -- ALL THREE CASES USE THE EXACT SAME SLICE `b = false, d = false, y1 = false`!!
  -- First prove from `y0 = cy` that `ua = false, uc = false, ug = false, va = false, vc = false, vg = false`!
  have hcoeffs : ua = false ∧ uc = false ∧ ug = false ∧ va = false ∧ vc = false ∧ vg = false := by
    -- We have `hpt` at `y0 = cy`, ALL 32 inputs `(a, b, c, d, y1)` — only depends on `(m0, m1, a0..ag, u0..ug, v0..vg)`!
    -- Wait: let's deduce it in 10 lines by checking `(a,c)`-polar at `y0 = cy`!
    -- First: from `h1..h6`, `uy1` and `vy1` cannot both be `false` (else `h1, h5, h6` contradict `hm`).
    have huv_y1 : uy1 = true ∨ vy1 = true := by
      cases huy1 : uy1 <;> cases hvy1 : vy1
      · simp [huy1, hvy1] at h1 h5 h6
        rcases hm with rfl | rfl <;> simp_all
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    -- From `h1, h2, h3, h4` (`b=0, d=0`): `xor (uy1 && va) (vy1 && ua) = false`, `xor (uy1 && vc) (vy1 && uc) = false`,
    -- `xor (uy1 && vg) (vy1 && ug) = false`, AND from `h1, h5, h6`:
    -- `xor (uy1 && vb) (vy1 && ub) = m0`, `xor (uy1 && vd) (vy1 && ud) = m1`!
    have hlin : (xor (uy1 && va) (vy1 && ua) = false) ∧ (xor (uy1 && vc) (vy1 && uc) = false) ∧
                (xor (uy1 && vg) (vy1 && ug) = false) ∧
                (xor (uy1 && vb) (vy1 && ub) = m0) ∧ (xor (uy1 && vd) (vy1 && ud) = m1) := by
      have ha_eq := xor_eq_of_eq h1 h2
      have hc_eq := xor_eq_of_eq h1 h3
      have hac_eq := xor_eq_of_eq (xor_eq_of_eq h1 h2) (xor_eq_of_eq h3 h4)
      have hb_eq := xor_eq_of_eq h1 h5
      have hd_eq := xor_eq_of_eq h1 h6
      simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor] at ha_eq hc_eq hac_eq hb_eq hd_eq
      have hre : ∀ x y z : Bool, xor x (xor y z) = xor (xor x z) y :=
        fun x y z => by cases x <;> cases y <;> cases z <;> rfl
      have hlg : xor (uy1 && vg) (vy1 && ug) = false := by
        have hre2 : ∀ x y1 y2 z : Bool, xor x (xor y1 (xor y2 z)) = xor (xor x z) (xor y1 y2) :=
          fun x y1 y2 z => by cases x <;> cases y1 <;> cases y2 <;> cases z <;> rfl
        rw [hre v0 va (vy0 && cy), hre u0 ua (uy0 && cy),
            hre v0 vc (vy0 && cy), hre u0 uc (uy0 && cy),
            hre2 v0 va vc (vy0 && cy), hre2 u0 ua uc (uy0 && cy)] at hac_eq
        have hpair : ∀ (x y z w : Bool), xor (xor (xor ay1 x) (xor ay1 y)) (xor (xor ay1 z) (xor ay1 w)) = xor (xor x y) (xor z w) :=
          fun x y z w => by cases ay1 <;> cases x <;> cases y <;> cases z <;> cases w <;> rfl
        rw [hpair, xor_lin4] at hac_eq
        generalize xor v0 (vy0 && cy) = V0 at hac_eq; generalize xor u0 (uy0 && cy) = U0 at hac_eq
        have hu : xor (xor (uy1 && V0) (uy1 && xor V0 va)) (xor (uy1 && xor V0 vc) (uy1 && xor (xor V0 (xor va vc)) vg)) = (uy1 && vg) := by
          cases uy1 <;> cases V0 <;> cases va <;> cases vc <;> cases vg <;> rfl
        have hv : xor (xor (vy1 && U0) (vy1 && xor U0 ua)) (xor (vy1 && xor U0 uc) (vy1 && xor (xor U0 (xor ua uc)) ug)) = (vy1 && ug) := by
          cases vy1 <;> cases U0 <;> cases ua <;> cases uc <;> cases ug <;> rfl
        rw [hu, hv] at hac_eq; exact hac_eq.symm
      refine ⟨?_, ?_, hlg, ?_, ?_⟩
      · rw [hre v0 va (vy0 && cy), hre u0 ua (uy0 && cy)] at ha_eq
        revert ha_eq; generalize xor v0 (vy0 && cy) = V0; generalize xor u0 (uy0 && cy) = U0
        cases ay1 <;> cases uy1 <;> cases vy1 <;> cases U0 <;> cases V0 <;> cases ua <;> cases va <;> decide
      · rw [hre v0 vc (vy0 && cy), hre u0 uc (uy0 && cy)] at hc_eq
        revert hc_eq; generalize xor v0 (vy0 && cy) = V0; generalize xor u0 (uy0 && cy) = U0
        cases ay1 <;> cases uy1 <;> cases vy1 <;> cases U0 <;> cases V0 <;> cases uc <;> cases vc <;> decide
      · rw [hre v0 vb (vy0 && cy), hre u0 ub (uy0 && cy)] at hb_eq
        have hbg : xor (uy1 && xor vb vg) (vy1 && xor ub ug) = m0 := by
          revert hb_eq; generalize xor v0 (vy0 && cy) = V0; generalize xor u0 (uy0 && cy) = U0
          cases m0 <;> cases ay1 <;> cases uy1 <;> cases vy1 <;> cases U0 <;> cases V0 <;> cases ub <;> cases vb <;> cases ug <;> cases vg <;> decide
        revert hbg hlg
        cases m0 <;> cases uy1 <;> cases vy1 <;> cases ub <;> cases vb <;> cases ug <;> cases vg <;> decide
      · rw [hre v0 vd (vy0 && cy), hre u0 ud (uy0 && cy)] at hd_eq
        revert hd_eq; generalize xor v0 (vy0 && cy) = V0; generalize xor u0 (uy0 && cy) = U0
        cases m1 <;> cases ay1 <;> cases uy1 <;> cases vy1 <;> cases U0 <;> cases V0 <;> cases ud <;> cases vd <;> decide
    -- Now restrict `y0 = cy, y1 = false` and take the 4-point `(a, c)`-polar at `(b, d)` with `β(b, d) = false` AND `β(b, d) = true`!
    -- Let `b_t, d_t` be `(m0, !m0)` so `xor (m0 && b_t) (m1 && d_t) = true`!
    let bt : Bool := m0
    let dt : Bool := !m0
    have hbd_t : xor (m0 && bt) (m1 && dt) = true := by
      rcases hm with rfl | rfl
      · cases m1 <;> rfl
      · cases m0 <;> rfl
    have hE : ∀ (a0' dA aa' ac' ag' U0 dU V0 dV : Bool),
        (∀ a c, xor (m0 && (a && cy)) (m1 && (c && cy)) =
          xor (xor (xor a0' (xor (aa' && a) (ac' && c))) (ag' && (c && a)))
              ((xor (xor U0 (xor (ua && a) (uc && c))) (ug && (c && a))) &&
               (xor (xor V0 (xor (va && a) (vc && c))) (vg && (c && a))))) →
        (∀ a c, xor (m0 && (a && cy)) (m1 && (c && cy)) =
          xor (xor (xor (xor a0' dA) (xor (aa' && a) (ac' && c))) (ag' && (xor bt c && xor a (xor bt dt))))
              ((xor (xor (xor U0 dU) (xor (ua && a) (uc && c))) (ug && (xor bt c && xor a (xor bt dt)))) &&
               (xor (xor (xor V0 dV) (xor (va && a) (vc && c))) (vg && (xor bt c && xor a (xor bt dt)))))) →
        xor (uy1 && dV) (vy1 && dU) = true →
        ua = false ∧ uc = false ∧ ug = false ∧ va = false ∧ vc = false ∧ vg = false := by
      intro a0' dA aa' ac' ag' U0 dU V0 dV hA0 hA1 hlin_d
      have c00 := hA0 false false; have c10 := hA0 true false; have c01 := hA0 false true; have c11 := hA0 true true
      have d00 := hA1 false false; have d10 := hA1 true false; have d01 := hA1 false true; have d11 := hA1 true true
      have hre4 : ∀ x0 x1 x2 x3 : Bool, xor (xor x0 x1) (xor x2 x3) = xor x0 (xor x1 (xor x2 x3)) :=
        fun x0 x1 x2 x3 => by cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl
      have pac0 : false = xor ag'
          (xor (U0 && V0)
           (xor ((xor U0 ua) && (xor V0 va))
            (xor ((xor U0 uc) && (xor V0 vc))
                 ((xor (xor U0 (xor ua uc)) ug) && (xor (xor V0 (xor va vc)) vg))))) := by
        have hxor : xor (xor (xor (m0 && (false && cy)) (m1 && (false && cy)))
                             (xor (m0 && (true && cy)) (m1 && (false && cy))))
                        (xor (xor (m0 && (false && cy)) (m1 && (true && cy)))
                             (xor (m0 && (true && cy)) (m1 && (true && cy)))) = false := by
          cases m0 <;> cases m1 <;> cases cy <;> rfl
        rw [← hxor, c00, c10, c01, c11, xor_split4]
        simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
        have hA : xor (xor a0' (xor a0' aa')) (xor (xor a0' ac') (xor (xor a0' (xor aa' ac')) ag')) = ag' := by
          cases a0' <;> cases aa' <;> cases ac' <;> cases ag' <;> rfl
        rw [hA, hre4]
      have pac1 : false = xor ag'
          (xor ((xor (xor U0 dU) (ug && (bt && xor bt dt))) && (xor (xor V0 dV) (vg && (bt && xor bt dt))))
           (xor ((xor (xor (xor U0 dU) ua) (ug && (bt && xor true (xor bt dt)))) && (xor (xor (xor V0 dV) va) (vg && (bt && xor true (xor bt dt)))))
            (xor ((xor (xor (xor U0 dU) uc) (ug && (xor bt true && xor bt dt))) && (xor (xor (xor V0 dV) vc) (vg && (xor bt true && xor bt dt))))
                 ((xor (xor (xor U0 dU) (xor ua uc)) (ug && (xor bt true && xor true (xor bt dt)))) && (xor (xor (xor V0 dV) (xor va vc)) (vg && (xor bt true && xor true (xor bt dt)))))))) := by
        have hxor : xor (xor (xor (m0 && (false && cy)) (m1 && (false && cy)))
                             (xor (m0 && (true && cy)) (m1 && (false && cy))))
                        (xor (xor (m0 && (false && cy)) (m1 && (true && cy)))
                             (xor (m0 && (true && cy)) (m1 && (true && cy)))) = false := by
          cases m0 <;> cases m1 <;> cases cy <;> rfl
        rw [← hxor, d00, d10, d01, d11, xor_split4]
        simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
        have hA : xor (xor (xor (xor a0' dA) (ag' && (bt && xor bt dt)))
                           (xor (xor (xor a0' dA) aa') (ag' && (bt && xor true (xor bt dt)))))
                      (xor (xor (xor (xor a0' dA) ac') (ag' && (xor bt true && xor bt dt)))
                           (xor (xor (xor a0' dA) (xor aa' ac')) (ag' && (xor bt true && xor true (xor bt dt))))) = ag' := by
          generalize xor a0' dA = A0'
          cases A0' <;> cases aa' <;> cases ac' <;> cases ag' <;> cases bt <;> cases dt <;> rfl
        rw [hA, hre4]
      have pab : false = xor (ag' && bt)
          (xor (xor (U0 && V0) ((xor U0 ua) && (xor V0 va)))
               (xor ((xor (xor U0 dU) (ug && (bt && xor bt dt))) && (xor (xor V0 dV) (vg && (bt && xor bt dt))))
                    ((xor (xor (xor U0 dU) ua) (ug && (bt && xor true (xor bt dt)))) && (xor (xor (xor V0 dV) va) (vg && (bt && xor true (xor bt dt))))))) := by
        have hx := xor_eq_of_eq (xor_eq_of_eq c00 c10) (xor_eq_of_eq d00 d10)
        have hxor : xor (xor (xor (m0 && (false && cy)) (m1 && (false && cy)))
                             (xor (m0 && (true && cy)) (m1 && (false && cy))))
                        (xor (xor (m0 && (false && cy)) (m1 && (false && cy)))
                             (xor (m0 && (true && cy)) (m1 && (false && cy)))) = false := by
          cases m0 <;> cases m1 <;> cases cy <;> rfl
        rw [hxor, xor_split4] at hx
        simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor] at hx
        have hA : xor (xor a0' (xor a0' aa'))
                      (xor (xor (xor a0' dA) (ag' && (bt && xor bt dt)))
                           (xor (xor (xor a0' dA) aa') (ag' && (bt && xor true (xor bt dt))))) = (ag' && bt) := by
          cases a0' <;> cases dA <;> cases aa' <;> cases ag' <;> cases bt <;> cases dt <;> rfl
        rw [hA] at hx; exact hx
      have pcb : false = xor (ag' && xor bt dt)
          (xor (xor (U0 && V0) ((xor U0 uc) && (xor V0 vc)))
               (xor ((xor (xor U0 dU) (ug && (bt && xor bt dt))) && (xor (xor V0 dV) (vg && (bt && xor bt dt))))
                    ((xor (xor (xor U0 dU) uc) (ug && (xor bt true && xor bt dt))) && (xor (xor (xor V0 dV) vc) (vg && (xor bt true && xor bt dt)))))) := by
        have hx := xor_eq_of_eq (xor_eq_of_eq c00 c01) (xor_eq_of_eq d00 d01)
        have hxor : xor (xor (xor (m0 && (false && cy)) (m1 && (false && cy)))
                             (xor (m0 && (false && cy)) (m1 && (true && cy))))
                        (xor (xor (m0 && (false && cy)) (m1 && (false && cy)))
                             (xor (m0 && (false && cy)) (m1 && (true && cy)))) = false := by
          cases m0 <;> cases m1 <;> cases cy <;> rfl
        rw [hxor, xor_split4] at hx
        simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor] at hx
        have hA : xor (xor a0' (xor a0' ac'))
                      (xor (xor (xor a0' dA) (ag' && (bt && xor bt dt)))
                           (xor (xor (xor a0' dA) ac') (ag' && (xor bt true && xor bt dt)))) = (ag' && xor bt dt) := by
          cases a0' <;> cases dA <;> cases ac' <;> cases ag' <;> cases bt <;> cases dt <;> rfl
        rw [hA] at hx; exact hx
      have hbdt : xor bt dt = true := by cases m0 <;> rfl
      have ⟨hl1, hl2, hl3, _, _⟩ := hlin
      rw [hbdt] at pac1 pab pcb
      cases uy1 <;> cases vy1
      · simp at hlin_d
      · simp only [Bool.false_and, Bool.true_and, Bool.false_xor] at hlin_d hl1 hl2 hl3
        subst hl1; subst hl2; subst hl3; subst hlin_d
        simp only [Bool.xor_false, Bool.false_and] at pac0 pac1 pab pcb
        have hchk : ∀ (bt ag' dV U0 V0 va vc vg : Bool),
            (false = xor ag' (xor (U0 && V0) (xor (U0 && xor V0 va) (xor (U0 && xor V0 vc) (U0 && xor (xor V0 (xor va vc)) vg))))) →
            (false = xor ag'
              (xor (xor U0 true && xor (xor V0 dV) (vg && (bt && true)))
               (xor (xor U0 true && xor (xor (xor V0 dV) va) (vg && (bt && xor true true)))
                (xor (xor U0 true && xor (xor (xor V0 dV) vc) (vg && (xor bt true && true)))
                     (xor U0 true && xor (xor (xor V0 dV) (xor va vc)) (vg && (xor bt true && xor true true))))))) →
            (false = xor (ag' && bt)
              (xor (xor (U0 && V0) (U0 && xor V0 va))
                   (xor (xor U0 true && xor (xor V0 dV) (vg && (bt && true)))
                        (xor U0 true && xor (xor (xor V0 dV) va) (vg && (bt && xor true true)))))) →
            (false = xor (ag' && true)
              (xor (xor (U0 && V0) (U0 && xor V0 vc))
                   (xor (xor U0 true && xor (xor V0 dV) (vg && (bt && true)))
                        (xor U0 true && xor (xor (xor V0 dV) vc) (vg && (xor bt true && true)))))) →
            va = false ∧ vc = false ∧ vg = false := by decide
        have ⟨h1, h2, h3⟩ := hchk bt ag' dV U0 V0 va vc vg pac0 pac1 pab pcb
        exact ⟨rfl, rfl, rfl, h1, h2, h3⟩
      · simp only [Bool.false_and, Bool.true_and, Bool.xor_false] at hlin_d hl1 hl2 hl3
        subst hl1; subst hl2; subst hl3; subst hlin_d
        simp only [Bool.xor_false, Bool.false_and] at pac0 pac1 pab pcb
        have hchk : ∀ (bt ag' dU U0 V0 ua uc ug : Bool),
            (false = xor ag' (xor (U0 && V0) (xor (xor U0 ua && V0) (xor (xor U0 uc && V0) (xor (xor U0 (xor ua uc)) ug && V0))))) →
            (false = xor ag'
              (xor (xor (xor U0 dU) (ug && (bt && true)) && xor V0 true)
               (xor (xor (xor (xor U0 dU) ua) (ug && (bt && xor true true)) && xor V0 true)
                (xor (xor (xor (xor U0 dU) uc) (ug && (xor bt true && true)) && xor V0 true)
                     (xor (xor (xor U0 dU) (xor ua uc)) (ug && (xor bt true && xor true true)) && xor V0 true))))) →
            (false = xor (ag' && bt)
              (xor (xor (U0 && V0) (xor U0 ua && V0))
                   (xor (xor (xor U0 dU) (ug && (bt && true)) && xor V0 true)
                        (xor (xor (xor U0 dU) ua) (ug && (bt && xor true true)) && xor V0 true)))) →
            (false = xor (ag' && true)
              (xor (xor (U0 && V0) (xor U0 uc && V0))
                   (xor (xor (xor U0 dU) (ug && (bt && true)) && xor V0 true)
                        (xor (xor (xor U0 dU) uc) (ug && (xor bt true && true)) && xor V0 true)))) →
            ua = false ∧ uc = false ∧ ug = false := by decide
        have ⟨h1, h2, h3⟩ := hchk bt ag' dU U0 V0 ua uc ug pac0 pac1 pab pcb
        exact ⟨h1, h2, h3, rfl, rfl, rfl⟩
      · simp only [Bool.true_and] at hlin_d hl1 hl2 hl3
        have hva : va = ua := by revert hl1; cases va <;> cases ua <;> decide
        have hvc : vc = uc := by revert hl2; cases vc <;> cases uc <;> decide
        have hvg : vg = ug := by revert hl3; cases vg <;> cases ug <;> decide
        have hdv : dV = !dU := by revert hlin_d; cases dV <;> cases dU <;> decide
        simp only [hva, hvc, hvg, hdv] at pac0 pac1 pab pcb
        have hchk : ∀ (bt ag' dU U0 V0 ua uc ug : Bool),
            (false = xor ag' (xor (U0 && V0) (xor (xor U0 ua && xor V0 ua) (xor (xor U0 uc && xor V0 uc) (xor (xor U0 (xor ua uc)) ug && xor (xor V0 (xor ua uc)) ug))))) →
            (false = xor ag'
              (xor (xor (xor U0 dU) (ug && (bt && true)) && xor (xor V0 !dU) (ug && (bt && true)))
               (xor (xor (xor (xor U0 dU) ua) (ug && (bt && xor true true)) && xor (xor (xor V0 !dU) ua) (ug && (bt && xor true true)))
                (xor (xor (xor (xor U0 dU) uc) (ug && (xor bt true && true)) && xor (xor (xor V0 !dU) uc) (ug && (xor bt true && true)))
                     (xor (xor (xor U0 dU) (xor ua uc)) (ug && (xor bt true && xor true true)) && xor (xor (xor V0 !dU) (xor ua uc)) (ug && (xor bt true && xor true true))))))) →
            (false = xor (ag' && bt)
              (xor (xor (U0 && V0) (xor U0 ua && xor V0 ua))
                   (xor (xor (xor U0 dU) (ug && (bt && true)) && xor (xor V0 !dU) (ug && (bt && true)))
                        (xor (xor (xor U0 dU) ua) (ug && (bt && xor true true)) && xor (xor (xor V0 !dU) ua) (ug && (bt && xor true true)))))) →
            (false = xor (ag' && true)
              (xor (xor (U0 && V0) (xor U0 uc && xor V0 uc))
                   (xor (xor (xor U0 dU) (ug && (bt && true)) && xor (xor V0 !dU) (ug && (bt && true)))
                        (xor (xor (xor U0 dU) uc) (ug && (xor bt true && true)) && xor (xor (xor V0 !dU) uc) (ug && (xor bt true && true)))))) →
            ua = false ∧ uc = false ∧ ug = false := by decide
        have ⟨h1, h2, h3⟩ := hchk bt ag' dU U0 V0 ua uc ug pac0 pac1 pab pcb
        exact ⟨h1, h2, h3, hva.trans h1, hvc.trans h2, hvg.trans h3⟩
    -- Apply `hE`!
    apply hE (xor a0 (ay0 && cy)) (xor (ab && bt) (ad && dt)) aa ac ag
             (xor u0 (uy0 && cy)) (xor (ub && bt) (ud && dt))
             (xor v0 (vy0 && cy)) (xor (vb && bt) (vd && dt))
    · intro a c
      have h := hpt a false c false cy false
      simp only [Bool.and_false, Bool.xor_false, Bool.false_xor, Bool.xor_self] at h ⊢
      have hre : ∀ (x0 x1 x2 x3 : Bool), xor x0 (xor x1 (xor x2 x3)) = xor (xor x0 x3) (xor x1 x2) :=
        fun x0 x1 x2 x3 => by cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl
      rw [hre a0, hre u0, hre v0] at h; exact h
    · intro a c
      have h := hpt a bt c dt cy false
      simp only [Bool.and_false, Bool.xor_false, Bool.xor_self] at h ⊢
      have hreorder : ∀ (x0 x1 x2 x3 x4 x5 : Bool),
          xor x0 (xor x1 (xor x2 (xor x3 (xor x4 x5)))) = xor (xor (xor x0 x5) (xor x2 x4)) (xor x1 x3) := by
        intro x0 x1 x2 x3 x4 x5; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> rfl
      rw [hreorder a0, hreorder u0, hreorder v0] at h; exact h
    · have ⟨_, _, _, hlb, hld⟩ := hlin
      have hdist : xor (uy1 && xor (vb && bt) (vd && dt)) (vy1 && xor (ub && bt) (ud && dt)) =
          xor (bt && xor (uy1 && vb) (vy1 && ub)) (dt && xor (uy1 && vd) (vy1 && ud)) := by
        cases bt <;> cases dt <;> cases uy1 <;> cases vy1 <;> cases ub <;> cases ud <;> cases vb <;> cases vd <;> rfl
      rw [hdist, hlb, hld]
      have hcomm : xor (bt && m0) (dt && m1) = xor (m0 && bt) (m1 && dt) := by
        cases bt <;> cases dt <;> cases m0 <;> cases m1 <;> rfl
      rw [hcomm]; exact hbd_t
  -- Step 3: Now plug `y0 = !cy, b = false, d = false, y1 = false`!
  -- Because `ua = uc = ug = va = vc = vg = false`, on `y0 = !cy, b = 0, d = 0, y1 = 0`:
  --   `U = U1 ^ uG * (L0 ^ g)`, `V = V1 ^ vG * (L0 ^ g)`, `A = A1 ^ aa a ^ ac c ^ ag g ^ aG * (L0 ^ g)`,
  --   where `g = a && c`!
  -- Take `(a, c) ∈ {0,1}^2`!
  -- `U && V` lies in `Aff(1, L0 ^ a c)`, so `A ^ U V` has `∂_a ∂_c = ag ^ (aG ^ (uG V1 ^ vG U1 ^ uG vG))`!
  -- Wait: EVEN SIMPLER! Since `L0` is affine in `(a, c)`, `L0 ^ (a && c)` has `∂_a ∂_c = true`,
  -- AND `t = (m0 && a && !cy) ^ (m1 && c && !cy)` — wait, what if `cy = true` so `!cy = false`?!
  -- Aha! At `y0 = !cy`: `t|_{y0=!cy, b=0, d=0, y1=0} = (m0 && a && !cy) ^ (m1 && c && !cy)` — if `cy = true`, `t|_{y0=!cy} = 0`!!
  -- WAIT A SECOND!! GOOD CATCH!!
  -- When `cy = true`, `y0 = !cy = false` makes `y0 = 0`, whereas `y0 = cy = true` had `t = a` (or `c` or `a^c`), NOT `0`!
  -- So instead of ONLY `y0 = !cy`, compare `y0 = false` AND `y0 = true` (i.e. take `∂_{y0}` at `b = 0, d = 0, y1 = 0`)!!
  -- Let's check `∂_{y0}` at `b = 0, d = 0, y1 = 0`:
  --   - On LHS: `t(y0=true) ^ t(y0=false) = (m0 && a) ^ (m1 && c)` (INDEPENDENT OF `cy`!!)!
  --   - On RHS at `y0 = cy`: `G1 = 0`, and since `ua = uc = ug = va = vc = vg = false`, `U` and `V` are CONSTANTS `U0, V0`!
  --     So `A(y0=cy) ^ U(y0=cy) V(y0=cy) = const ^ aa a ^ ac c ^ ag (a && c)`!
  --   - On RHS at `y0 = !cy`: `G1 = L0(!cy) ^ (a && c)`, `U = U1 ^ uG * G1`, `V = V1 ^ vG * G1`,
  --     so `U && V = (U1 && V1) ^ ((uG && V1) ^ (vG && U1) ^ (uG && vG)) * G1`!
  --     And `A(y0=!cy) ^ U(y0=!cy) V(y0=!cy) = const' ^ aa a ^ ac c ^ ag (a && c) ^ kG * (L0(!cy) ^ (a && c))`!
  --   - THEREFORE, XORing `y0 = cy` and `y0 = !cy` CANCELS `aa a`, `ac c`, AND `ag (a && c)`!!
  --     Leaving: `(m0 && a) ^ (m1 && c) = const'' ^ kG * (L0(!cy) ^ (a && c))`!!
  --   - Take `∂_a ∂_c` of BOTH sides: `false = kG`!! So `kG = false`!
  --   - Then `(m0 && a) ^ (m1 && c) = const''` — IMPOSSIBLE since `m0 = true ∨ m1 = true`!!
  -- OH!! WHAT AN ABSOLUTE GEM!! Works identically for BOTH `cy = false` AND `cy = true`!!
  rcases hcoeffs with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  let U0 := xor u0 (uy0 && cy)
  let V0 := xor v0 (vy0 && cy)
  let U1 := xor u0 (uy0 && !cy)
  let V1 := xor v0 (vy0 && !cy)
  let k0 := xor ay0 (xor (U0 && V0) (U1 && V1))
  let kG := xor aG (xor (uG && V1) (xor (vG && U1) (uG && vG)))
  have hdiff : ∀ a c : Bool,
      xor (m0 && a) (m1 && c) =
      xor k0 (kG && xor (xor l0 (xor (la && a) (xor (lc && c) (ly0 && !cy)))) (c && a)) := by
    intro a c
    have h0 := hpt a false c false cy false
    have h1 := hpt a false c false (!cy) false
    have hxor_lhs : xor (xor (m0 && xor (a && cy) (false && false)) (m1 && xor (c && cy) (false && false)))
                        (xor (m0 && xor (a && !cy) (false && false)) (m1 && xor (c && !cy) (false && false))) =
                    xor (m0 && a) (m1 && c) := by
      cases m0 <;> cases m1 <;> cases a <;> cases c <;> cases cy <;> rfl
    rw [← hxor_lhs, h0, h1]
    have hcy_self : xor cy cy = false := by cases cy <;> rfl
    have hcy_not : xor cy (!cy) = true := by cases cy <;> rfl
    simp only [Bool.false_and, Bool.and_false, Bool.xor_false, Bool.false_xor, hcy_self, hcy_not, Bool.and_true]
    have hlinG : ∀ (X : Bool), xor (aG && X) ((xor U1 (uG && X)) && (xor V1 (vG && X))) = xor (U1 && V1) (kG && X) := by
      intro X; dsimp only [kG]; cases aG <;> cases uG <;> cases vG <;> cases U1 <;> cases V1 <;> cases X <;> rfl
    have hre2 : ∀ (A B C D : Bool), xor (xor A (xor B C)) D = xor (xor A B) (xor C D) :=
      fun A B C D => by cases A <;> cases B <;> cases C <;> cases D <;> rfl
    have hB : xor a0 (xor (aa && a) (xor (ac && c) (ay0 && cy))) = xor (xor a0 (xor (aa && a) (ac && c))) (ay0 && cy) := by
      cases a0 <;> cases (aa && a) <;> cases (ac && c) <;> cases (ay0 && cy) <;> rfl
    have hB' : xor a0 (xor (aa && a) (xor (ac && c) (ay0 && !cy))) = xor (xor a0 (xor (aa && a) (ac && c))) (ay0 && !cy) := by
      cases a0 <;> cases (aa && a) <;> cases (ac && c) <;> cases (ay0 && !cy) <;> rfl
    have hcancel : ∀ (B x1 y1 x2 z1 z2 : Bool),
        xor (xor (xor (xor B x1) y1) (U0 && V0)) (xor (xor (xor B x2) y1) (xor z1 z2)) =
        xor (xor (xor x1 x2) (xor (U0 && V0) z1)) z2 := by
      intro B x1 y1 x2 z1 z2
      cases B <;> cases x1 <;> cases y1 <;> cases x2 <;> cases z1 <;> cases z2 <;> cases (U0 && V0) <;> rfl
    have hay : xor (ay0 && cy) (ay0 && !cy) = ay0 := by cases ay0 <;> cases cy <;> rfl
    rw [hB, hB', hre2 (xor (xor a0 (xor (aa && a) (ac && c))) (ay0 && !cy)) (ag && (c && a)), hlinG, hcancel, hay]
  have d00 := hdiff false false
  have d10 := hdiff true false
  have d01 := hdiff false true
  have d11 := hdiff true true
  have hchk : ∀ (m0 m1 k0 kG l0 la lc ly0 cy : Bool), (m0 = true ∨ m1 = true) →
      (xor (m0 && false) (m1 && false) = xor k0 (kG && xor (xor l0 (xor (la && false) (xor (lc && false) (ly0 && !cy)))) (false && false))) →
      (xor (m0 && true)  (m1 && false) = xor k0 (kG && xor (xor l0 (xor (la && true)  (xor (lc && false) (ly0 && !cy)))) (false && true))) →
      (xor (m0 && false) (m1 && true)  = xor k0 (kG && xor (xor l0 (xor (la && false) (xor (lc && true)  (ly0 && !cy)))) (true && false))) →
      (xor (m0 && true)  (m1 && true)  = xor k0 (kG && xor (xor l0 (xor (la && true)  (xor (lc && true)  (ly0 && !cy)))) (true && true))) →
      False := by decide
  exact hchk m0 m1 k0 kG l0 la lc ly0 cy hm d00 d10 d01 d11

/-- `F₄^*` symmetry on `Vec 6` preserving `gO07` and cycling `y0 ↦ y1 ↦ y0 ⊕ y1`. -/
private def symF4_1 (z : Vec 6) : Vec 6 :=
  -- A ↦ C A C, y ↦ C⁻¹ y where C = [[0,1],[1,1]], C⁻¹ = [[1,1],[1,0]]:
  -- C A C = [[d, c^d], [b^d, a^b^c^d]],  C⁻¹ (y0, y1) = (y0^y1, y0)
  -- (C A C)(C⁻¹ y) = C (A y) = (o1, o0^o1)!
  -- And b'^c' = (c^d)^(b^d) = b^c, a'^b'^d' = d^(c^d)^(a^b^c^d) = a^b^d! (gO07 is IDENTICALLY preserved!)
  let a := z ⟨0, by omega⟩; let b := z ⟨1, by omega⟩; let c := z ⟨2, by omega⟩; let d := z ⟨3, by omega⟩
  let y0 := z ⟨4, by omega⟩; let y1 := z ⟨5, by omega⟩
  mkV6 d (xor c d) (xor b d) (xor a (xor b (xor c d))) (xor y0 y1) y0

private def symF4_2 (z : Vec 6) : Vec 6 := symF4_1 (symF4_1 z)

private theorem symF4_1_aff (i : Fin 6) : Restriction.Aff (rawInputs 6) (fun z => symF4_1 z i) := by
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => exact .base _ ⟨⟨3, by omega⟩, rfl⟩
  | 1 => exact .add (.base _ ⟨⟨2, by omega⟩, rfl⟩) (.base _ ⟨⟨3, by omega⟩, rfl⟩)
  | 2 => exact .add (.base _ ⟨⟨1, by omega⟩, rfl⟩) (.base _ ⟨⟨3, by omega⟩, rfl⟩)
  | 3 => exact .add (.base _ ⟨⟨0, by omega⟩, rfl⟩)
          (.add (.base _ ⟨⟨1, by omega⟩, rfl⟩) (.add (.base _ ⟨⟨2, by omega⟩, rfl⟩) (.base _ ⟨⟨3, by omega⟩, rfl⟩)))
  | 4 => exact .add (.base _ ⟨⟨4, by omega⟩, rfl⟩) (.base _ ⟨⟨5, by omega⟩, rfl⟩)
  | 5 => exact .base _ ⟨⟨4, by omega⟩, rfl⟩
  | _ + 6 => omega

private theorem symF4_1_gO07 : Restriction.pull symF4_1 gO07 = gO07 := by
  funext z
  have hz : z = mkV6 (z ⟨0, by omega⟩) (z ⟨1, by omega⟩) (z ⟨2, by omega⟩) (z ⟨3, by omega⟩)
                     (z ⟨4, by omega⟩) (z ⟨5, by omega⟩) := by
    funext ⟨i, hi⟩; match i with | 0|1|2|3|4|5 => rfl | _+6 => omega
  have hmk : ∀ a b c d y0 y1, Restriction.pull symF4_1 gO07 (mkV6 a b c d y0 y1) = gO07 (mkV6 a b c d y0 y1) := by
    intro a b c d y0 y1
    simp only [Restriction.pull, symF4_1, mkV6, gO07_mkV6]
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  rw [hz]; exact hmk _ _ _ _ _ _

private theorem symF4_1_ayF0 : Restriction.pull symF4_1 (ayF 0) = ayF 1 := by
  funext z; simp only [Restriction.pull, symF4_1, ayF, mkV6]
  cases z ⟨0, by omega⟩ <;> cases z ⟨1, by omega⟩ <;> cases z ⟨2, by omega⟩ <;> cases z ⟨3, by omega⟩ <;>
  cases z ⟨4, by omega⟩ <;> cases z ⟨5, by omega⟩ <;> rfl

private theorem symF4_1_ayF1 : Restriction.pull symF4_1 (ayF 1) = plus (ayF 0) (ayF 1) := by
  funext z; simp only [Restriction.pull, symF4_1, ayF, mkV6, plus]
  cases z ⟨0, by omega⟩ <;> cases z ⟨1, by omega⟩ <;> cases z ⟨2, by omega⟩ <;> cases z ⟨3, by omega⟩ <;>
  cases z ⟨4, by omega⟩ <;> cases z ⟨5, by omega⟩ <;> rfl

/-- **Theorem 1 (`o07_single_col_lower`):**
    Computing `A y = (a y0 ⊕ b y1, c y0 ⊕ d y1)` given arbitrary free oracle access to the
    `O07` shared invariants `(b ⊕ c, a ⊕ b ⊕ d)` requires at least **4** AND gates! -/
theorem o07_single_col_lower {k : Nat}
    (prog : Restriction.Program k (oracleInputs 6 [6, 11]) (outFam ayF [1, 2])) : 4 ≤ k := by
  -- Reduce to `k = 3` (if `k ≤ 3`, pad/impossible)
  suffices hnot : ¬ Restriction.Program 3 (oracleInputs 6 [6, 11]) (outFam ayF [1, 2]) by
    by_cases hk : 4 ≤ k
    · exact hk
    · exfalso
      have hle : k ≤ 3 := by omega
      -- Pad with dummy gates up to 3
      have hpad : ∀ m (p : Restriction.Program m (oracleInputs 6 [6, 11]) (outFam ayF [1, 2])),
          m ≤ 3 → Restriction.Program 3 (oracleInputs 6 [6, 11]) (outFam ayF [1, 2]) := by
        intro m p hm
        have hstep : ∀ r, Restriction.Program r (oracleInputs 6 [6, 11]) (outFam ayF [1, 2]) →
            Restriction.Program (r + 1) (oracleInputs 6 [6, 11]) (outFam ayF [1, 2]) := fun r pr =>
          .gate (.konst false) (.konst false) (program_image_id' (programPull pr id (fun f hf => .base f (Or.inl hf))))
        match m with
        | 0 => exact hstep 2 (hstep 1 (hstep 0 p))
        | 1 => exact hstep 2 (hstep 1 p)
        | 2 => exact hstep 2 p
        | 3 => exact p
        | _ + 4 => omega
      exact hnot (hpad k prog hle)
  intro p3
  -- Convert `oracleInputs 6 [6, 11]` to `addWire (rawInputs 6) gO07`!
  have h11 : dotVec 6 6 (basisVec 6 ⟨2, by omega⟩) = true := by decide
  have h12 : dotVec 6 6 (basisVec 6 ⟨0, by omega⟩) = false := by decide
  have h21 : dotVec 6 11 (basisVec 6 ⟨2, by omega⟩) = false := by decide
  have h22 : dotVec 6 11 (basisVec 6 ⟨0, by omega⟩) = true := by decide
  have p3w : Restriction.Program 3 (addWire (rawInputs 6) gO07) (outFam ayF [1, 2]) :=
    program_image_id' (programPull p3 id
      (oracleInputs_pair_eq_addWire 6 11 (basisVec 6 ⟨2, by omega⟩) (basisVec 6 ⟨0, by omega⟩) h11 h12 h21 h22))
  rcases peel_first_gate_addWire 6 11 p3w with hdeg | hnoG | huseG
  · have h3 := checkCert4O_sound 6 (by omega) ayPol [6, 11] (by intro wf hwf; simp at hwf; rcases hwf with rfl | rfl <;> decide)
      ayF ayF_hasPolar4 ayPol_wf 4 [1, 2] certO07Base certO07Base_ok hdeg
    change 3 ≤ 2 at h3; omega
  · -- Gate 1 does NOT use `gO07`: all 3 normals `w1, w2, xor11 w1 w2` must survive, so `{w1, w2} ⊆ {16, 32, 48}`!
    obtain ⟨w1, w2, _, _, hw1p, hw1lt, hw2p, hw2lt, hne, htailO, _, hkill⟩ := hnoG
    have hw1_in : w1 = 16 ∨ w1 = 32 ∨ w1 = 48 := by
      by_cases h1 : w1 = 16; exact Or.inl h1
      by_cases h2 : w1 = 32; exact Or.inr (Or.inl h2)
      by_cases h3 : w1 = 48; exact Or.inr (Or.inr h3)
      obtain ⟨cw, pc⟩ := hkill w1 (Or.inl rfl)
      exact False.elim (o07_normal_killed w1 hw1p hw1lt h1 h2 h3 cw pc)
    have hw2_in : w2 = 16 ∨ w2 = 32 ∨ w2 = 48 := by
      by_cases h1 : w2 = 16; exact Or.inl h1
      by_cases h2 : w2 = 32; exact Or.inr (Or.inl h2)
      by_cases h3 : w2 = 48; exact Or.inr (Or.inr h3)
      obtain ⟨cw, pc⟩ := hkill w2 (Or.inr (Or.inl rfl))
      exact False.elim (o07_normal_killed w2 hw2p hw2lt h1 h2 h3 cw pc)
    -- Every `oracleInputs 6 [6, 11, w1, w2]` is contained in `oracleInputs 6 [6, 11, 16, 32]`!
    have hsub : ∀ f, oracleInputs 6 [6, 11, w1, w2] f → Restriction.Aff (oracleInputs 6 [6, 11, 16, 32]) f := by
      rintro f (hf | hinv)
      · exact .base f (Or.inl hf)
      · refine .base f (Or.inr fun x d hd => hinv x d fun wf hwf => ?_)
        have h6 := hd 6 (.head _); have h11' := hd 11 (.tail _ (.head _))
        have h16 := hd 16 (.tail _ (.tail _ (.head _))); have h32 := hd 32 (.tail _ (.tail _ (.tail _ (.head _))))
        have h48 : dotVec 6 48 d = false := by
          have := dotVec_xor11_left 6 (by omega) 16 32 d
          rw [show xor11 16 32 = 48 from rfl] at this; rw [this, h16, h32]; rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
        rcases hwf with rfl | rfl | rfl | rfl
        · exact h6
        · exact h11'
        · rcases hw1_in with h | h | h <;> rw [h]
          · exact h16
          · exact h32
          · exact h48
        · rcases hw2_in with h | h | h <;> rw [h]
          · exact h16
          · exact h32
          · exact h48
    have htailY : Restriction.Program 2 (oracleInputs 6 [6, 11, 16, 32]) (outFam ayF [1, 2]) :=
      program_image_id' (programPull htailO id hsub)
    have h3 := checkCert4O_sound 6 (by omega) ayPol [6, 11, 16, 32]
      (by intro wf hwf; simp at hwf; rcases hwf with rfl | rfl | rfl | rfl <;> decide)
      ayF ayF_hasPolar4 ayPol_wf 4 [1, 2] certO07YPlane certO07YPlane_ok htailY
    change 3 ≤ 2 at h3; omega
  · -- Gate 1 USES `gO07`: `w ∈ {16, 32, 48}`!
    obtain ⟨w, wL, cw, cL, hwp, hwlt, _, hkill, htail⟩ := huseG
    have hw_in : w = 16 ∨ w = 32 ∨ w = 48 := by
      by_cases h1 : w = 16; exact Or.inl h1
      by_cases h2 : w = 32; exact Or.inr (Or.inl h2)
      by_cases h3 : w = 48; exact Or.inr (Or.inr h3)
      exact False.elim (o07_normal_killed w hwp hwlt h1 h2 h3 cw hkill)
    let L0 : Signal (Vec 6) := fun x => xor cL (dotVec 6 wL x)
    have hL0 : Restriction.Aff (rawInputs 6) L0 := .add (.konst cL) (dotVec_aff 6 wL)
    have htail2 : Restriction.Program 2
        (addWire (addWire (rawInputs 6) gO07) (mul (fun x => xor (L0 x) (gO07 x)) (fun x => xor cw (dotVec 6 w x))))
        (fun f => f = ayF 0 ∨ f = ayF 1) := by
      have hgate_eq : mul (fun x => xor cL (xor (dotVec 6 wL x) (gO07 x))) (fun x => xor cw (dotVec 6 w x)) =
          mul (fun x => xor (L0 x) (gO07 x)) (fun x => xor cw (dotVec 6 w x)) := by
        funext x; simp only [L0, mul, Bool.xor_assoc]
      have htail' : Restriction.Program 2
          (addWire (addWire (rawInputs 6) gO07) (mul (fun x => xor (L0 x) (gO07 x)) (fun x => xor cw (dotVec 6 w x))))
          (outFam ayF [1, 2]) := by
        rw [← hgate_eq]; exact htail
      apply decode htail'
      rintro f (rfl | rfl)
      · exact .base _ ⟨1, .head _, funext (fun x => by simp [comb4, b0, b1, b2, b3])⟩
      · exact .base _ ⟨2, .tail _ (.head _), funext (fun x => by simp [comb4, b0, b1, b2, b3])⟩
    have hdot16 : dotVec 6 16 = fun x : Vec 6 => x ⟨4, by omega⟩ := funext (fun x => by
      change xor (false && x ⟨0, by omega⟩) (xor (false && x ⟨1, by omega⟩) (xor (false && x ⟨2, by omega⟩)
        (xor (false && x ⟨3, by omega⟩) (xor (true && x ⟨4, by omega⟩) (xor (false && x ⟨5, by omega⟩) false))))) = x ⟨4, by omega⟩
      simp)
    have hdot32 : dotVec 6 32 = fun x : Vec 6 => x ⟨5, by omega⟩ := funext (fun x => by
      change xor (false && x ⟨0, by omega⟩) (xor (false && x ⟨1, by omega⟩) (xor (false && x ⟨2, by omega⟩)
        (xor (false && x ⟨3, by omega⟩) (xor (false && x ⟨4, by omega⟩) (xor (true && x ⟨5, by omega⟩) false))))) = x ⟨5, by omega⟩
      simp)
    have hdot48 : dotVec 6 48 = fun x : Vec 6 => xor (x ⟨4, by omega⟩) (x ⟨5, by omega⟩) := funext (fun x => by
      change xor (false && x ⟨0, by omega⟩) (xor (false && x ⟨1, by omega⟩) (xor (false && x ⟨2, by omega⟩)
        (xor (false && x ⟨3, by omega⟩) (xor (true && x ⟨4, by omega⟩) (xor (true && x ⟨5, by omega⟩) false))))) =
        xor (x ⟨4, by omega⟩) (x ⟨5, by omega⟩)
      simp)
    -- Helper: pull a program back along `symF4_1` (maps `y1 ↦ y0`, `y0^y1 ↦ y1`, preserves `gO07` and `span(ayF 0, ayF 1)`)!
    have hpullF4 : ∀ (L : Signal (Vec 6)) (hL : Restriction.Aff (rawInputs 6) L) (f : Signal (Vec 6)),
        Restriction.Program 2
          (addWire (addWire (rawInputs 6) gO07) (mul (fun x => xor (L x) (gO07 x)) f))
          (fun h => h = ayF 0 ∨ h = ayF 1) →
        Restriction.Program 2
          (addWire (addWire (rawInputs 6) gO07) (mul (fun x => xor (Restriction.pull symF4_1 L x) (gO07 x)) (Restriction.pull symF4_1 f)))
          (fun h => h = ayF 0 ∨ h = ayF 1) := fun L _ f pr => by
      have hp := programPull pr symF4_1
        (C := addWire (addWire (rawInputs 6) gO07) (mul (fun x => xor (Restriction.pull symF4_1 L x) (gO07 x)) (Restriction.pull symF4_1 f)))
        (by
          rintro h ((⟨i, rfl⟩ | rfl) | rfl)
          · exact weaken (weaken (symF4_1_aff i))
          · rw [symF4_1_gO07]; exact .base gO07 (Or.inl (Or.inr rfl))
          · have heq : Restriction.pull symF4_1 (mul (fun x => xor (L x) (gO07 x)) f) =
                mul (fun x => xor (Restriction.pull symF4_1 L x) (gO07 x)) (Restriction.pull symF4_1 f) := by
              funext x; simp only [Restriction.pull, mul]; rw [← congrFun symF4_1_gO07 x]; rfl
            rw [heq]; exact .base _ (Or.inr rfl))
      apply decode hp
      rintro h (rfl | rfl)
      · have h0 : ayF 0 = plus (Restriction.pull symF4_1 (ayF 0)) (Restriction.pull symF4_1 (ayF 1)) := by
          rw [symF4_1_ayF0, symF4_1_ayF1]; funext x; simp only [plus]; cases ayF 0 x <;> cases ayF 1 x <;> rfl
        have haff : Restriction.Aff (image symF4_1 (fun h => h = ayF 0 ∨ h = ayF 1))
            (plus (Restriction.pull symF4_1 (ayF 0)) (Restriction.pull symF4_1 (ayF 1))) :=
          .add (.base (Restriction.pull symF4_1 (ayF 0)) ⟨ayF 0, Or.inl rfl, rfl⟩)
               (.base (Restriction.pull symF4_1 (ayF 1)) ⟨ayF 1, Or.inr rfl, rfl⟩)
        exact Eq.mpr (congrArg (Restriction.Aff (image symF4_1 (fun h => h = ayF 0 ∨ h = ayF 1))) h0) haff
      · exact .base (ayF 1) ⟨ayF 0, Or.inl rfl, symF4_1_ayF0.symm⟩
    have hAffSymF4 : ∀ {L : Signal (Vec 6)}, Restriction.Aff (rawInputs 6) L →
        Restriction.Aff (rawInputs 6) (Restriction.pull symF4_1 L) := fun hL =>
      affPull (fun _ ⟨i, hi⟩ => by subst hi; exact symF4_1_aff i) hL
    rcases hw_in with rfl | rfl | rfl
    · rw [hdot16] at htail2
      exact o07_no_2gates_with_y0_gate L0 hL0 cw htail2
    · rw [hdot32] at htail2
      have h1 := hpullF4 L0 hL0 (fun x => xor cw (x ⟨5, by omega⟩)) htail2
      have hf : Restriction.pull symF4_1 (fun x => xor cw (x ⟨5, by omega⟩)) = fun x => xor cw (x ⟨4, by omega⟩) :=
        funext (fun _ => rfl)
      rw [hf] at h1
      exact o07_no_2gates_with_y0_gate _ (hAffSymF4 hL0) cw h1
    · rw [hdot48] at htail2
      have h1 := hpullF4 L0 hL0 (fun x => xor cw (xor (x ⟨4, by omega⟩) (x ⟨5, by omega⟩))) htail2
      have h2 := hpullF4 _ (hAffSymF4 hL0) _ h1
      have hf : Restriction.pull symF4_1 (Restriction.pull symF4_1 (fun x => xor cw (xor (x ⟨4, by omega⟩) (x ⟨5, by omega⟩)))) =
          fun x => xor cw (x ⟨4, by omega⟩) := funext (fun x => by
        simp only [Restriction.pull, symF4_1, mkV6]
        cases cw <;> cases x ⟨4, by omega⟩ <;> cases x ⟨5, by omega⟩ <;> rfl)
      rw [hf] at h2
      exact o07_no_2gates_with_y0_gate _ (hAffSymF4 (hAffSymF4 hL0)) cw h2

/-! ### 6. Pure-algebra proof of `o05_single_col_lower` (`MC(Ay | oracle(O05)) ≥ 4`) -/

private def gO05 : Signal (Vec 6) := mul (dotVec 6 4) (dotVec 6 9)

private theorem gO05_mkV6 (a b c d y0 y1 : Bool) :
    gO05 (mkV6 a b c d y0 y1) = (c && xor a d) := by
  simp only [gO05, mul, dotVec, finRange6, List.foldr_cons, List.foldr_nil,
    bit11, b0, b1, b2, b3, b4, b5, mkV6, Bool.xor_false]
  cases a <;> cases c <;> cases d <;> rfl

private theorem vec6_eta (x : Vec 6) :
    x = mkV6 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨4, by omega⟩) (x ⟨5, by omega⟩) := by
  funext ⟨i, hi⟩; match i with | 0|1|2|3|4|5 => rfl | _+6 => omega

private theorem gO05_eval (x : Vec 6) :
    gO05 x = (x ⟨2, by omega⟩ && xor (x ⟨0, by omega⟩) (x ⟨3, by omega⟩)) := by
  have hx := vec6_eta x
  have h : gO05 (mkV6 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨4, by omega⟩) (x ⟨5, by omega⟩)) =
      (x ⟨2, by omega⟩ && xor (x ⟨0, by omega⟩) (x ⟨3, by omega⟩)) := gO05_mkV6 _ _ _ _ _ _
  exact (congrArg gO05 hx).trans h

/-- **Pure-Algebra Lemma 1 for `O05` (kills ALL 5 Case-1 planes AND all 5 `{d, c^d, y1, d^y1, c^d^y1}` Subcase-2B normals!):**
    If `G1` does NOT depend on `b`, `ayF 1 ∉ Aff(raw, gO05, G1)`, and on `{c = false, d = false}`
    `G1` is affine in `(a, y0)` for both `y1 = false` and `y1 = true`, then NO 2-gate circuit over
    `raw ∪ {gO05, G1}` can compute `{a y0 ⊕ b y1, c y0 ⊕ d y1}`! -/
private theorem no_o05_when_w1_affine_on_y1' (G1 : Signal (Vec 6))
    (hG_no_b : ∀ a b c d y0 y1, G1 (mkV6 a b c d y0 y1) = G1 (mkV6 a false c d y0 y1))
    (hG_aff_y1 : ∀ y1 : Bool,
      xor (xor (G1 (mkV6 false false false false false y1)) (G1 (mkV6 true false false false false y1)))
          (xor (G1 (mkV6 false false false false true y1)) (G1 (mkV6 true false false false true y1))) = false)
    (hNotAy1 : ¬ Restriction.Aff (addWire (addWire (rawInputs 6) gO05) G1) (ayF 1))
    (p : Restriction.Program 2 (addWire (addWire (rawInputs 6) gO05) G1)
      (fun f => f = ayF 0 ∨ f = ayF 1)) : False := by
  let B := addWire (addWire (rawInputs 6) gO05) G1
  let embW1 : Vec 4 → Vec 6 := fun v => mkV6 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) false false (v ⟨2, by omega⟩) (v ⟨3, by omega⟩)
  let G1W : Signal (Vec 4) := Restriction.pull embW1 G1
  let CW : Family (Vec 4) := addWire (rawInputs 4) G1W
  have hB_pull : ∀ f, B f → Restriction.Aff CW (Restriction.pull embW1 f) := by
    rintro f ((⟨⟨i, hi⟩, rfl⟩ | rfl) | rfl)
    · match i with
      | 0 => exact .base _ (Or.inl ⟨⟨0, by omega⟩, rfl⟩)
      | 1 => exact .base _ (Or.inl ⟨⟨1, by omega⟩, rfl⟩)
      | 2 => exact .konst false
      | 3 => exact .konst false
      | 4 => exact .base _ (Or.inl ⟨⟨2, by omega⟩, rfl⟩)
      | 5 => exact .base _ (Or.inl ⟨⟨3, by omega⟩, rfl⟩)
      | _ + 6 => omega
    · have hz : Restriction.pull embW1 gO05 = fun _ => false := funext (fun v => by
        simp only [Restriction.pull, embW1, gO05_mkV6]; rfl)
      rw [hz]; exact .konst false
    · exact .base G1W (Or.inr rfl)
  have hH_aff : ∀ h ∈ ([ayF 1] : List (Signal (Vec 6))), Restriction.Aff CW (Restriction.pull embW1 h) := by
    intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh
    have hz : Restriction.pull embW1 (ayF 1) = fun _ => false := funext (fun v => by
      simp only [Restriction.pull, embW1, ayF, mkV6]; rfl)
    rw [hz]; exact .konst false
  have hIndep : ∀ a : Bits ([ayF 0, ayF 1] : List (Signal (Vec 6))).length,
      a ≠ zero ([ayF 0, ayF 1] : List (Signal (Vec 6))).length →
      ¬ Restriction.Aff B (linCombSig [ayF 0, ayF 1] a) := by
    rintro ⟨b0, b1, ⟨⟩⟩ hnz haff
    cases b0 with
    | false =>
      cases b1 with
      | false => exact hnz rfl
      | true =>
        have heq : linCombSig [ayF 0, ayF 1] (false, true, ()) = ayF 1 := by
          funext x; simp [linCombSig, plus]
        rw [heq] at haff; exact hNotAy1 haff
    | true =>
      obtain ⟨c0, ca, cb, cc, cd, cy0, cy1, cg, cG, hAf⟩ := aff_raw6_two_wires haff
      have h00 := congrFun (show linCombSig [ayF 0, ayF 1] (true, b1, ()) = _ from rfl) (mkV6 false false false false false false)
      -- Take `∂_a ∂_{y0}` on `W1` at `b = false, y1 = false`!
      have hpt : ∀ a y0, (a && y0) = xor (xor c0 (xor (ca && a) (cy0 && y0))) (cG && G1 (mkV6 a false false false y0 false)) := by
        intro a y0
        have h := hAf a false false false y0 false
        have hl : linCombSig [ayF 0, ayF 1] (true, b1, ()) (mkV6 a false false false y0 false) = (a && y0) := by
          cases b1 <;> simp [linCombSig, plus, ayF, mkV6]
        rw [hl, gO05_mkV6] at h
        simpa using h
      have p00 := hpt false false; have p10 := hpt true false; have p01 := hpt false true; have p11 := hpt true true
      have hg0 := hG_aff_y1 false
      revert p00 p10 p01 p11 hg0
      generalize G1 (mkV6 false false false false false false) = g00
      generalize G1 (mkV6 true  false false false false false) = g10
      generalize G1 (mkV6 false false false false true  false) = g01
      generalize G1 (mkV6 true  false false false true  false) = g11
      cases c0 <;> cases ca <;> cases cy0 <;> cases cG <;> cases g00 <;> cases g10 <;> cases g01 <;> cases g11 <;> decide
  have hEhard : ¬ Restriction.Program 1 CW (fun g => g = Restriction.pull embW1 (ayF 0)) := by
    intro p1
    cases p1 with
    | @gate _ _ _ u v hu hv tail =>
      cases tail with
      | done dec =>
        obtain ⟨cg, bg, hbg, hgeq⟩ := lastCoefficient (dec _ rfl)
        -- Extract explicit `(rawInputs 4, G1W)` form of `bg, u, v`
        have hAff4 : ∀ {f : Signal (Vec 4)}, Restriction.Aff CW f →
            ∃ (k0 ka kb ky0 ky1 kG : Bool),
              ∀ a b y0 y1, f (fun i => match i.val with | 0 => a | 1 => b | 2 => y0 | _ => y1) =
                xor (xor k0 (xor (ka && a) (xor (kb && b) (xor (ky0 && y0) (ky1 && y1)))))
                    (kG && G1 (mkV6 a false false false y0 y1)) := by
          intro f hf
          obtain ⟨kG, f0, hf0, heq0⟩ := lastCoefficient hf
          have hraw : ∃ (k0 ka kb ky0 ky1 : Bool),
              ∀ a b y0 y1, f0 (fun i => match i.val with | 0 => a | 1 => b | 2 => y0 | _ => y1) =
                xor k0 (xor (ka && a) (xor (kb && b) (xor (ky0 && y0) (ky1 && y1)))) := by
            clear heq0
            induction hf0 with
            | konst c => exact ⟨c, false, false, false, false, fun _ _ _ _ => by simp⟩
            | base g hg =>
              obtain ⟨⟨i, hi⟩, rfl⟩ := hg
              match i with
              | 0 => exact ⟨false, true, false, false, false, fun _ _ _ _ => by simp⟩
              | 1 => exact ⟨false, false, true, false, false, fun _ _ _ _ => by simp⟩
              | 2 => exact ⟨false, false, false, true, false, fun _ _ _ _ => by simp⟩
              | 3 => exact ⟨false, false, false, false, true, fun _ _ _ _ => by simp⟩
              | _ + 4 => omega
            | add _ _ ih1 ih2 =>
              obtain ⟨a0, aa, ab, ay0, ay1, h1⟩ := ih1
              obtain ⟨b0, ba, bb, by0, by1, h2⟩ := ih2
              refine ⟨xor a0 b0, xor aa ba, xor ab bb, xor ay0 by0, xor ay1 by1, fun a b y0 y1 => ?_⟩
              simp only [plus, h1, h2]
              rw [xor_add_const, xor_add_bit, xor_add_bit, xor_add_bit]
              cases ay1 <;> cases by1 <;> cases y1 <;> rfl
          obtain ⟨k0, ka, kb, ky0, ky1, hr⟩ := hraw
          refine ⟨k0, ka, kb, ky0, ky1, kG, fun a b y0 y1 => ?_⟩
          have h := congrFun heq0 (fun i => match i.val with | 0 => a | 1 => b | 2 => y0 | _ => y1)
          simp only [plus, scale, hr] at h
          have hg_eq : G1W (fun i => match i.val with | 0 => a | 1 => b | 2 => y0 | _ => y1) = G1 (mkV6 a false false false y0 y1) := by
            simp only [G1W, Restriction.pull, embW1]; exact hG_no_b a b false false y0 y1
          rw [h, hg_eq]
        obtain ⟨a0, aa, ab, ay0, ay1, aG, hAf⟩ := hAff4 hbg
        obtain ⟨u0, ua, ub, uy0, uy1, uG, hUf⟩ := hAff4 hu
        obtain ⟨v0, va, vb, vy0, vy1, vG, hVf⟩ := hAff4 hv
        have hpt : ∀ a b y0 y1,
            xor (a && y0) (b && y1) =
            xor (xor (xor a0 (xor (aa && a) (xor (ab && b) (xor (ay0 && y0) (ay1 && y1))))) (aG && G1 (mkV6 a false false false y0 y1)))
                (cg && ((xor (xor u0 (xor (ua && a) (xor (ub && b) (xor (uy0 && y0) (uy1 && y1))))) (uG && G1 (mkV6 a false false false y0 y1))) &&
                        (xor (xor v0 (xor (va && a) (xor (vb && b) (xor (vy0 && y0) (vy1 && y1))))) (vG && G1 (mkV6 a false false false y0 y1))))) := by
          intro a b y0 y1
          have h := congrFun hgeq (fun i => match i.val with | 0 => a | 1 => b | 2 => y0 | _ => y1)
          simp only [Restriction.pull, embW1, ayF, mkV6, plus, scale, mul] at h
          rw [hAf, hUf, hVf] at h; exact h
        have hb_deriv : ∀ a y0 y1,
            y1 = xor ab (cg && xor (ub && xor (xor v0 (xor (va && a) (xor (vy0 && y0) (vy1 && y1)))) (vG && G1 (mkV6 a false false false y0 y1)))
                          (xor (vb && xor (xor u0 (xor (ua && a) (xor (uy0 && y0) (uy1 && y1)))) (uG && G1 (mkV6 a false false false y0 y1)))
                               (ub && vb))) := by
          intro a y0 y1
          have h0 := hpt a false y0 y1; have h1 := hpt a true y0 y1
          have hx := xor_eq_of_eq h0 h1
          have hl : xor (xor (a && y0) (false && y1)) (xor (a && y0) (true && y1)) = y1 := by
            cases a <;> cases y0 <;> cases y1 <;> rfl
          rw [hl] at hx
          have hshift : ∀ (x0 x1 x2 x3 x4 xg : Bool),
              xor (xor x0 (xor x1 (xor x2 (xor x3 x4)))) xg =
              xor (xor (xor x0 (xor x1 (xor x3 x4))) xg) x2 := by
            intro x0 x1 x2 x3 x4 xg
            generalize xor x3 x4 = s
            cases x0 <;> cases x1 <;> cases x2 <;> cases s <;> cases xg <;> rfl
          simp only [Bool.and_false, Bool.false_xor, Bool.and_true] at hx
          cases cg
          · simp only [Bool.false_and, Bool.xor_false] at hx ⊢
            rw [hshift] at hx
            rw [hx]
            generalize (xor (xor a0 (xor (aa && a) (xor (ay0 && y0) (ay1 && y1)))) (aG && G1 (mkV6 a false false false y0 y1))) = A0
            cases A0 <;> cases ab <;> rfl
          · simp only [Bool.true_and] at hx ⊢
            rw [hshift a0, hshift u0, hshift v0, xor_deriv_mul] at hx
            exact hx
        have hkillUV : ∀ a y0,
            (a && y0) =
            xor (xor a0 (xor (aa && a) (xor (ay0 && y0) (ay1 && ab)))) (aG && G1 (mkV6 a false false false y0 ab)) := by
          intro a y0
          have h0 := hpt a false y0 ab
          have hd0 := hb_deriv a y0 false
          have hd1 := hb_deriv a y0 true
          have hda := hb_deriv a y0 ab
          simp only [Bool.and_false, Bool.false_and, Bool.false_xor, Bool.xor_false] at h0
          rw [h0]
          generalize xor (xor v0 (xor (va && a) (xor (vy0 && y0) (vy1 && ab)))) (vG && G1 (mkV6 a false false false y0 ab)) = Va at h0 hda ⊢
          generalize xor (xor u0 (xor (ua && a) (xor (uy0 && y0) (uy1 && ab)))) (uG && G1 (mkV6 a false false false y0 ab)) = Ua at h0 hda ⊢
          cases cg
          · cases ab <;> simp at hd0 hd1
          · cases ub <;> cases vb
            · cases ab <;> simp at hd0 hd1
            · simp only [Bool.true_and, Bool.false_and, Bool.false_xor, Bool.xor_false] at hda ⊢
              have hUa : Ua = false := by revert hda; cases ab <;> cases Ua <;> decide
              simp [hUa]
            · simp only [Bool.true_and, Bool.false_and, Bool.xor_false] at hda ⊢
              have hVa : Va = false := by revert hda; cases ab <;> cases Va <;> decide
              simp [hVa]
            · simp only [Bool.true_and] at hda ⊢
              have hUV : (Ua && Va) = false := by revert hda; cases ab <;> cases Ua <;> cases Va <;> decide
              simp [hUV]
        have p00 := hkillUV false false; have p10 := hkillUV true false
        have p01 := hkillUV false true; have p11 := hkillUV true true
        have hg0 := hG_aff_y1 ab
        revert p00 p10 p01 p11 hg0
        generalize G1 (mkV6 false false false false false ab) = g00
        generalize G1 (mkV6 true  false false false false ab) = g10
        generalize G1 (mkV6 false false false false true  ab) = g01
        generalize G1 (mkV6 true  false false false true  ab) = g11
        cases a0 <;> cases aa <;> cases ay0 <;> cases ay1 <;> cases ab <;> cases aG <;>
        cases g00 <;> cases g10 <;> cases g01 <;> cases g11 <;> decide
  have p' : Restriction.Program 2 B (fun f => f ∈ [ayF 0, ayF 1]) :=
    decode p (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      exact .base f hf)
  exact exact_dim_rank_obstruction embW1 2 B (ayF 0) [ayF 1] rfl hB_pull hIndep hH_aff hEhard p'

/-- **Pure-Algebra Lemma 2 for `O05` (Subcase 2A: `L0` contains `b`):**
    After substituting `b := L0' ⊕ gO05` (killing `G1 = 0`), NO 2-gate circuit over
    `raw ∪ {gO05}` on `(a, c, d, y0, y1)` can compute `(a y0 ⊕ (L0' ⊕ gO05) y1, c y0 ⊕ d y1)`! -/
private theorem o05_subcase2A_no_2gates (L0' : Signal (Vec 6)) (hL0' : Restriction.Aff (rawInputs 6) L0')
    (_hL0'_no_b : ∀ a b c d y0 y1, L0' (mkV6 a b c d y0 y1) = L0' (mkV6 a false c d y0 y1))
    (p : Restriction.Program 2 (addWire (rawInputs 6) gO05)
      (fun f => f = (fun x => xor (x ⟨0, by omega⟩ && x ⟨4, by omega⟩) (xor (L0' x) (gO05 x) && x ⟨5, by omega⟩)) ∨
                f = ayF 1)) : False := by
  obtain ⟨m0, m1, hm, A, U, V, hA, hU, hV, heq⟩ := two_gate_one_combo_eq p
  have hAff1 : ∀ {f : Signal (Vec 6)}, Restriction.Aff (addWire (rawInputs 6) gO05) f →
      ∃ (c0 ca cc cd cy0 cy1 cg : Bool),
        ∀ a c d y0 y1, f (mkV6 a false c d y0 y1) =
          xor (xor c0 (xor (ca && a) (xor (cc && c) (xor (cd && d) (xor (cy0 && y0) (cy1 && y1))))))
              (cg && (c && xor a d)) := by
    intro f hf
    obtain ⟨cg, f0, hf0, heq0⟩ := lastCoefficient hf
    obtain ⟨c0, ca, _, cc, cd, cy0, cy1, h0⟩ := aff_raw6_explicit hf0
    refine ⟨c0, ca, cc, cd, cy0, cy1, cg, fun a c d y0 y1 => ?_⟩
    have h := congrFun heq0 (mkV6 a false c d y0 y1)
    simp only [plus, scale, h0, gO05_mkV6, Bool.and_false, Bool.false_xor] at h; exact h
  obtain ⟨a0, aa, ac, ad, ay0, ay1, ag, hAf⟩ := hAff1 hA
  obtain ⟨u0, ua, uc, ud, uy0, uy1, ug, hUf⟩ := hAff1 hU
  obtain ⟨v0, va, vc, vd, vy0, vy1, vg, hVf⟩ := hAff1 hV
  obtain ⟨l0, la, _, lc, ld, ly0, ly1, hLf⟩ := aff_raw6_explicit hL0'
  have hpt : ∀ a c d y0 y1,
      xor (m0 && xor (a && y0) (xor (xor l0 (xor (la && a) (xor (lc && c) (xor (ld && d) (xor (ly0 && y0) (ly1 && y1)))))) (c && xor a d) && y1))
          (m1 && xor (c && y0) (d && y1)) =
      xor (xor (xor a0 (xor (aa && a) (xor (ac && c) (xor (ad && d) (xor (ay0 && y0) (ay1 && y1)))))) (ag && (c && xor a d)))
          ((xor (xor u0 (xor (ua && a) (xor (uc && c) (xor (ud && d) (xor (uy0 && y0) (uy1 && y1)))))) (ug && (c && xor a d))) &&
           (xor (xor v0 (xor (va && a) (xor (vc && c) (xor (vd && d) (xor (vy0 && y0) (vy1 && y1)))))) (vg && (c && xor a d)))) := by
    intro a c d y0 y1
    have h := heq (mkV6 a false c d y0 y1)
    rw [hAf, hUf, hVf] at h
    simpa [ayF, mkV6, hLf, gO05_mkV6, Bool.and_false, Bool.false_xor] using h
  -- Case `m0 = false, m1 = true` (`o1 = c y0 ⊕ d y1`):
  -- Take `∂_{y0}` (at `y1 = false`), `∂_{y1}` (at `y0 = false`), and `∂_{y0} ∂_{y1}` (at `a=c=d=0`)!
  -- `∂_{y0} ∂_{y1} = 0` forces `uy0 && vy1 = uy1 && vy0`, so `∂_{y0}` and `∂_{y1}` are dependent — impossible since `c, d` are independent!
  cases m0 with
  | false =>
    have hm1 : m1 = true := by rcases hm with h | h; cases h; exact h
    subst hm1
    have h00 := hpt false false false false false
    have h10 := hpt false false false true false
    have h01 := hpt false false false false true
    have h11 := hpt false false false true true
    have hy0 : ∀ c d, c = xor ay0 (xor (uy0 && xor (xor v0 (xor (vc && c) (vd && d))) (vg && (c && d)))
        (xor (vy0 && xor (xor u0 (xor (uc && c) (ud && d))) (ug && (c && d))) (uy0 && vy0))) := by
      intro c d
      have p0 := hpt false c d false false; have p1 := hpt false c d true false
      have hx := xor_eq_of_eq p0 p1
      simp only [Bool.and_false, Bool.xor_false, Bool.false_xor, Bool.and_true, Bool.true_and] at hx
      rw [xor_pull3 a0, xor_pull3 u0, xor_pull3 v0, xor_deriv_mul] at hx
      exact hx
    have hy1 : ∀ c d, d = xor ay1 (xor (uy1 && xor (xor v0 (xor (vc && c) (vd && d))) (vg && (c && d)))
        (xor (vy1 && xor (xor u0 (xor (uc && c) (ud && d))) (ug && (c && d))) (uy1 && vy1))) := by
      intro c d
      have p0 := hpt false c d false false; have p1 := hpt false c d false true
      have hx := xor_eq_of_eq p0 p1
      simp only [Bool.and_false, Bool.false_and, Bool.xor_false, Bool.false_xor, Bool.and_true, Bool.true_and] at hx
      rw [xor_pull3 a0, xor_pull3 u0, xor_pull3 v0, xor_deriv_mul] at hx
      exact hx
    have hdep : (uy0 && vy1) = (uy1 && vy0) := by
      have hx := xor_eq_of_eq (xor_eq_of_eq h00 h10) (xor_eq_of_eq h01 h11)
      simp only [Bool.and_false, Bool.false_and, Bool.xor_false, Bool.false_xor, Bool.and_true] at hx
      revert hx
      cases a0 <;> cases ay0 <;> cases ay1 <;> cases u0 <;> cases uy0 <;> cases uy1 <;>
      cases v0 <;> cases vy0 <;> cases vy1 <;> decide
    have a00 := hy0 false false; have a10 := hy0 true false; have a01 := hy0 false true
    have b00 := hy1 false false; have b10 := hy1 true false; have b01 := hy1 false true
    have ac_eq := xor_eq_of_eq a00 a10; have ad_eq := xor_eq_of_eq a00 a01
    have bc_eq := xor_eq_of_eq b00 b10; have bd_eq := xor_eq_of_eq b00 b01
    simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor] at ac_eq ad_eq bc_eq bd_eq
    have hc1 : xor (uy0 && vc) (vy0 && uc) = true := by
      revert ac_eq; cases ay0 <;> cases uy0 <;> cases vy0 <;> cases u0 <;> cases v0 <;> cases uc <;> cases vc <;> decide
    have hd1 : xor (uy0 && vd) (vy0 && ud) = false := by
      revert ad_eq; cases ay0 <;> cases uy0 <;> cases vy0 <;> cases u0 <;> cases v0 <;> cases ud <;> cases vd <;> decide
    have hc2 : xor (uy1 && vc) (vy1 && uc) = false := by
      revert bc_eq; cases ay1 <;> cases uy1 <;> cases vy1 <;> cases u0 <;> cases v0 <;> cases uc <;> cases vc <;> decide
    have hd2 : xor (uy1 && vd) (vy1 && ud) = true := by
      revert bd_eq; cases ay1 <;> cases uy1 <;> cases vy1 <;> cases u0 <;> cases v0 <;> cases ud <;> cases vd <;> decide
    revert hdep hc1 hd1 hc2 hd2
    cases uy0 <;> cases vy0 <;> cases uy1 <;> cases vy1 <;> cases uc <;> cases ud <;> cases vc <;> cases vd <;> decide
  | true =>
    -- Case `m0 = true` (`o0' ⊕ m1 o1`):
    -- Step 1: Take `∂_{y0}` (at `y1 = false`):
    --   `xor a (m1 && c) = ay0 ^ (uy0 && V0) ^ (vy0 && U0) ^ (uy0 && vy0)`!
    --   Taking `∂_a, ∂_c, ∂_d, ∂_a∂_c` gives:
    --   `uy0 && va ^ vy0 && ua = true`, `uy0 && vc ^ vy0 && uc = m1`, `uy0 && vd ^ vy0 && ud = false`, `uy0 && vg ^ vy0 && ug = false`!
    -- Step 2: Take `∂_{y1}` (at `y0 = false`):
    --   `L0'(0,0) ^ g ^ (m1 && d) = ay1 ^ (uy1 && V0) ^ (vy1 && U0) ^ (uy1 && vy1)`!
    --   Taking `∂_a∂_c` gives: `uy1 && vg ^ vy1 && ug = true`!
    -- Step 3: Take `∂_a ∂_c ∂_d` of `hpt` at `y0 = false, y1 = false`!
    --   On LHS: `false`! On RHS: `∂_a ∂_c ∂_d (U_0 && V_0)`!
    --   Since `U_0 = L_U ^ ug * c(a^d)` and `V_0 = L_V ^ vg * c(a^d)`:
    --   `∂_a ∂_c ∂_d (U_0 && V_0) = ∂_a ∂_c ∂_d (ug * L_V * c(a^d) ^ vg * L_U * c(a^d))`
    --   `= xor (ug && xor va vd) (vg && xor ua ud)`!
    --   Wait: check `∂_a ∂_c ∂_d (x * c(a^d))` for `x ∈ {a, c, d}`:
    --     - `a * c(a^d) = a c (1^d) = a c ^ a c d` → `∂_a ∂_c ∂_d = true`!
    --     - `c * c(a^d) = c a ^ c d` → `∂_a ∂_c ∂_d = false`!
    --     - `d * c(a^d) = c d (a^1) = c d ^ a c d` → `∂_a ∂_c ∂_d = true`!
    --   WAIT A SECOND!! Look at `xor (ug && xor va vd) (vg && xor ua ud)` combined with:
    --     `uy0 && va ^ vy0 && ua = true`, `uy0 && vd ^ vy0 && ud = false`, `uy0 && vg ^ vy0 && ug = false`, `uy1 && vg ^ vy1 && ug = true`!
    --   From `uy0 && vg ^ vy0 && ug = false` and `(ug, vg) ≠ (0, 0)` (since `uy1 && vg ^ vy1 && ug = true`):
    --     - If `ug = T, vg = F`: `vy0 = F`, so `uy0 = T`, `va = T, vd = F` → `xor va vd = T` → `∂_a ∂_c ∂_d = true`!!
    --     - If `ug = F, vg = T`: `uy0 = F`, so `vy0 = T`, `ua = T, ud = F` → `xor ua ud = T` → `∂_a ∂_c ∂_d = true`!!
    --     - If `ug = T, vg = T`: `uy0 = vy0 = T`, `va ^ ua = T, vd ^ ud = F` → `(va^vd)^(ua^ud) = T` → `∂_a ∂_c ∂_d = true`!!
    --   **IN ALL THREE CASES `∂_a ∂_c ∂_d (U_0 && V_0) = true ≠ false`!!** CONTRADICTION!!
    have h1 : (xor (uy0 && va) (vy0 && ua) = true) ∧ (xor (uy0 && vd) (vy0 && ud) = false) ∧
              (xor (uy0 && vg) (vy0 && ug) = false) := by
      have hy0 : ∀ a c d, xor a (m1 && c) =
          xor ay0 (xor (uy0 && xor (xor v0 (xor (va && a) (xor (vc && c) (vd && d)))) (vg && (c && xor a d)))
                   (xor (vy0 && xor (xor u0 (xor (ua && a) (xor (uc && c) (ud && d)))) (ug && (c && xor a d))) (uy0 && vy0))) := by
        intro a c d
        have p0 := hpt a c d false false; have p1 := hpt a c d true false
        simp only [Bool.and_false, Bool.xor_false, Bool.and_true, Bool.true_and] at p0 p1
        have hcomb := xor_eq_of_eq p0 p1
        simp only [Bool.false_xor] at hcomb
        rw [xor_pull4 a0, xor_pull4 u0, xor_pull4 v0] at hcomb
        rw [xor_deriv_mul] at hcomb
        exact hcomb
      have e000 := hy0 false false false; have e100 := hy0 true false false
      have e010 := hy0 false true false;  have e110 := hy0 true true false
      have e001 := hy0 false false true
      simp only [Bool.and_false, Bool.xor_false, Bool.false_xor, Bool.and_true] at e000 e100 e010 e110 e001
      have ha : xor (uy0 && va) (vy0 && ua) = true := by
        have h := xor_eq_of_eq e000 e100
        revert h; cases ay0 <;> cases u0 <;> cases v0 <;> cases uy0 <;> cases vy0 <;> cases ua <;> cases va <;> decide
      have hd : xor (uy0 && vd) (vy0 && ud) = false := by
        have h := xor_eq_of_eq e000 e001
        revert h; cases ay0 <;> cases u0 <;> cases v0 <;> cases uy0 <;> cases vy0 <;> cases ud <;> cases vd <;> decide
      have hg : xor (uy0 && vg) (vy0 && ug) = false := by
        have h := xor_eq_of_eq (xor_eq_of_eq e000 e100) (xor_eq_of_eq e010 e110)
        have hl : xor (xor false true) (xor m1 (xor true m1)) = false := by cases m1 <;> rfl
        rw [hl] at h
        have h01 : ∀ (a0 u0 v0 ua va uc vc ug vg uy vy : Bool),
            xor (xor (xor a0 (xor (uy && v0) (xor (vy && u0) (uy && vy))))
                     (xor a0 (xor (uy && xor v0 va) (xor (vy && xor u0 ua) (uy && vy)))))
                (xor (xor a0 (xor (uy && xor v0 vc) (xor (vy && xor u0 uc) (uy && vy))))
                     (xor a0 (xor (uy && xor (xor v0 (xor va vc)) vg) (xor (vy && xor (xor u0 (xor ua uc)) ug) (uy && vy)))))
            = xor (uy && vg) (vy && ug) := by
          intro a0 u0 v0 ua va uc vc ug vg uy vy
          have hpair : ∀ (x y z w : Bool), xor (xor (xor a0 x) (xor a0 y)) (xor (xor a0 z) (xor a0 w)) = xor (xor x y) (xor z w) :=
            fun x y z w => by cases a0 <;> cases x <;> cases y <;> cases z <;> cases w <;> rfl
          rw [hpair, xor_lin4]
          have hu : xor (xor (uy && v0) (uy && xor v0 va)) (xor (uy && xor v0 vc) (uy && xor (xor v0 (xor va vc)) vg)) = (uy && vg) := by
            cases uy <;> cases v0 <;> cases va <;> cases vc <;> cases vg <;> rfl
          have hv : xor (xor (vy && u0) (vy && xor u0 ua)) (xor (vy && xor u0 uc) (vy && xor (xor u0 (xor ua uc)) ug)) = (vy && ug) := by
            cases vy <;> cases u0 <;> cases ua <;> cases uc <;> cases ug <;> rfl
          rw [hu, hv]
        rw [h01] at h; exact h.symm
      exact ⟨ha, hd, hg⟩
    have h2 : xor (uy1 && vg) (vy1 && ug) = true := by
      have hy1 : ∀ a c,
          xor (xor l0 (xor (la && a) (xor (lc && c) ly1))) (c && a) =
          xor ay1 (xor (uy1 && xor (xor v0 (xor (va && a) (vc && c))) (vg && (c && a)))
                   (xor (vy1 && xor (xor u0 (xor (ua && a) (uc && c))) (ug && (c && a))) (uy1 && vy1))) := by
        intro a c
        have p0 := hpt a c false false false; have p1 := hpt a c false false true
        simp only [Bool.and_false, Bool.xor_false, Bool.false_xor, Bool.and_true, Bool.true_and] at p0 p1
        have hcomb := xor_eq_of_eq p0 p1
        simp only [Bool.false_xor] at hcomb
        rw [xor_pull3 a0, xor_pull3 u0, xor_pull3 v0] at hcomb
        rw [xor_deriv_mul] at hcomb
        exact hcomb
      have e00 := hy1 false false; have e10 := hy1 true false
      have e01 := hy1 false true;  have e11 := hy1 true true
      simp only [Bool.and_false, Bool.xor_false, Bool.false_xor, Bool.and_true] at e00 e10 e01 e11
      have h := xor_eq_of_eq (xor_eq_of_eq e00 e10) (xor_eq_of_eq e01 e11)
      have hl : xor (xor (xor l0 ly1) (xor l0 (xor la ly1)))
                    (xor (xor l0 (xor lc ly1)) (xor (xor l0 (xor la (xor lc ly1))) true)) = true := by
        cases l0 <;> cases la <;> cases lc <;> cases ly1 <;> rfl
      rw [hl] at h
      have hr : xor (xor (xor ay1 (xor (uy1 && v0) (xor (vy1 && u0) (uy1 && vy1))))
                         (xor ay1 (xor (uy1 && xor v0 va) (xor (vy1 && xor u0 ua) (uy1 && vy1)))))
                    (xor (xor ay1 (xor (uy1 && xor v0 vc) (xor (vy1 && xor u0 uc) (uy1 && vy1))))
                         (xor ay1 (xor (uy1 && xor (xor v0 (xor va vc)) vg) (xor (vy1 && xor (xor u0 (xor ua uc)) ug) (uy1 && vy1)))))
          = xor (uy1 && vg) (vy1 && ug) := by
        have hpair : ∀ (x y z w : Bool), xor (xor (xor ay1 x) (xor ay1 y)) (xor (xor ay1 z) (xor ay1 w)) = xor (xor x y) (xor z w) :=
          fun x y z w => by cases ay1 <;> cases x <;> cases y <;> cases z <;> cases w <;> rfl
        rw [hpair, xor_lin4]
        have hu : xor (xor (uy1 && v0) (uy1 && xor v0 va)) (xor (uy1 && xor v0 vc) (uy1 && xor (xor v0 (xor va vc)) vg)) = (uy1 && vg) := by
          cases uy1 <;> cases v0 <;> cases va <;> cases vc <;> cases vg <;> rfl
        have hv : xor (xor (vy1 && u0) (vy1 && xor u0 ua)) (xor (vy1 && xor u0 uc) (vy1 && xor (xor u0 (xor ua uc)) ug)) = (vy1 && ug) := by
          cases vy1 <;> cases u0 <;> cases ua <;> cases uc <;> cases ug <;> rfl
        rw [hu, hv]
      rw [hr] at h; exact h.symm
    have h3 : xor (ug && xor va vd) (vg && xor ua ud) = false := by
      have f000 := hpt false false false false false; have f100 := hpt true false false false false
      have f010 := hpt false true  false false false; have f110 := hpt true true  false false false
      have f001 := hpt false false true  false false; have f101 := hpt true false true  false false
      have f011 := hpt false true  true  false false; have f111 := hpt true true  true  false false
      simp only [Bool.and_false, Bool.xor_false, Bool.false_xor, Bool.and_true, Bool.xor_self] at f000 f100 f010 f110 f001 f101 f011 f111
      have hcomb := xor_eq_of_eq
        (xor_eq_of_eq (xor_eq_of_eq f000 f100) (xor_eq_of_eq f010 f110))
        (xor_eq_of_eq (xor_eq_of_eq f001 f101) (xor_eq_of_eq f011 f111))
      simp only [Bool.xor_false] at hcomb
      rw [xor_split8] at hcomb
      have hdeg2 : xor (xor (xor a0 (xor a0 aa)) (xor (xor a0 ac) (xor (xor a0 (xor aa ac)) ag)))
                       (xor (xor (xor a0 ad) (xor a0 (xor aa ad))) (xor (xor (xor a0 (xor ac ad)) ag) (xor a0 (xor aa (xor ac ad))))) = false := by
        cases a0 <;> cases aa <;> cases ac <;> cases ad <;> cases ag <;> rfl
      rw [hdeg2, Bool.false_xor] at hcomb
      -- Decompose `(U_l ^ ug g)(V_l ^ vg g) = (U_l V_l) ^ (ug V_l g ^ vg U_l g ^ ug vg g)`:
      -- `∂_a∂_c∂_d(U_l V_l) = 0`, `∂_a∂_c∂_d(g) = 0`, `∂_a∂_c∂_d(L * g) = la ^ ld`!
      have hmul_g : ∀ (U V ug' vg' : Bool),
          ((xor U ug') && (xor V vg')) = xor (U && V) (xor (ug' && V) (xor (vg' && U) (ug' && vg'))) :=
        fun U V ug' vg' => by cases U <;> cases V <;> cases ug' <;> cases vg' <;> rfl
      have hdeg2_prod : ∀ (u0' ua' uc' ud' v0' va' vc' vd' : Bool),
          xor (xor (xor (u0' && v0') ((xor u0' ua') && (xor v0' va')))
                   (xor ((xor u0' uc') && (xor v0' vc')) ((xor u0' (xor ua' uc')) && (xor v0' (xor va' vc')))))
              (xor (xor ((xor u0' ud') && (xor v0' vd')) ((xor u0' (xor ua' ud')) && (xor v0' (xor va' vd'))))
                   (xor ((xor u0' (xor uc' ud')) && (xor v0' (xor vc' vd'))) ((xor u0' (xor ua' (xor uc' ud'))) && (xor v0' (xor va' (xor vc' vd')))))) = false := by
        intro u0' ua' uc' ud' v0' va' vc' vd'
        cases u0' <;> cases ua' <;> cases uc' <;> cases ud' <;> cases v0' <;> cases va' <;> cases vc' <;> cases vd' <;> rfl
      rw [hmul_g (xor u0 (xor ua uc)) (xor v0 (xor va vc)) ug vg,
          hmul_g (xor u0 (xor uc ud)) (xor v0 (xor vc vd)) ug vg] at hcomb
      have hpull : ∀ (p0 p1 p2 p3 p4 p5 p6 p7 q3 q6 : Bool),
          xor (xor (xor p0 p1) (xor p2 (xor p3 q3))) (xor (xor p4 p5) (xor (xor p6 q6) p7)) =
          xor (xor (xor (xor p0 p1) (xor p2 p3)) (xor (xor p4 p5) (xor p6 p7))) (xor q3 q6) := by
        intro p0 p1 p2 p3 p4 p5 p6 p7 q3 q6
        have hs : ∀ a b c : Bool, xor a (xor b c) = xor (xor a b) c := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
        have hc : ∀ a b : Bool, xor a b = xor b a := fun a b => by cases a <;> cases b <;> rfl
        have h1 : xor p2 (xor p3 q3) = xor (xor p2 p3) q3 := hs p2 p3 q3
        rw [h1]
        have h2 : ∀ a b c d e f : Bool, xor (xor a (xor b c)) (xor d (xor (xor e f) p7)) = xor (xor (xor a b) (xor d (xor e p7))) (xor c f) :=
          fun a b c d e f => by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases p7 <;> rfl
        exact h2 _ _ _ _ _ _
      rw [hpull, hdeg2_prod, Bool.false_xor] at hcomb
      have hq : xor (xor (ug && xor v0 (xor va vc)) (xor (vg && xor u0 (xor ua uc)) (ug && vg)))
                    (xor (ug && xor v0 (xor vc vd)) (xor (vg && xor u0 (xor uc ud)) (ug && vg))) =
                xor (ug && xor va vd) (vg && xor ua ud) := by
        have h1 : ∀ a b c d e : Bool, xor (xor a (xor b e)) (xor c (xor d e)) = xor (xor a c) (xor b d) :=
          fun a b c d e => by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
        rw [h1]
        have hv : xor (ug && xor v0 (xor va vc)) (ug && xor v0 (xor vc vd)) = (ug && xor va vd) := by
          cases ug <;> cases v0 <;> cases va <;> cases vc <;> cases vd <;> rfl
        have hu : xor (vg && xor u0 (xor ua uc)) (vg && xor u0 (xor uc ud)) = (vg && xor ua ud) := by
          cases vg <;> cases u0 <;> cases ua <;> cases uc <;> cases ud <;> rfl
        rw [hv, hu]
      rw [hq] at hcomb; exact hcomb.symm
    rcases h1 with ⟨h1a, h1d, h1g⟩
    revert h1a h1d h1g h2 h3
    cases ug <;> cases vg <;> cases uy0 <;> cases vy0 <;> cases uy1 <;> cases vy1 <;>
    cases ua <;> cases ud <;> cases va <;> cases vd <;> decide

/-- **Pure-Algebra Lemma 3 for `O05` (Subcase 2B, `w = y0` or `w = a ⊕ y0`):**
    After peeling `b` from `o0 = a y0 ⊕ b y1`, NO 1-gate circuit over
    `raw ∪ {gO05, (L0 ⊕ gO05)(w ⊕ cw)}` (with `w ∈ {y0, a ⊕ y0}`, `L0` independent of `b`)
    can compute `o1 = c y0 ⊕ d y1`! -/
private theorem o05_subcase2B_no_1gate_y0_or_ay0 (useA : Bool) (cw : Bool)
    (L0 : Signal (Vec 6)) (hL0 : Restriction.Aff (rawInputs 6) L0)
    (_hL0_no_b : ∀ a b c d y0 y1, L0 (mkV6 a b c d y0 y1) = L0 (mkV6 a false c d y0 y1))
    (p : Restriction.Program 1
      (addWire (addWire (rawInputs 6) gO05)
        (mul (fun x => xor (L0 x) (gO05 x))
             (fun x => xor cw (xor (useA && x ⟨0, by omega⟩) (x ⟨4, by omega⟩)))))
      (fun f => f = ayF 1)) : False := by
  let G1 : Signal (Vec 6) :=
    mul (fun x => xor (L0 x) (gO05 x)) (fun x => xor cw (xor (useA && x ⟨0, by omega⟩) (x ⟨4, by omega⟩)))
  cases p with
  | @gate _ _ _ U V hU hV tail =>
    cases tail with
    | done dec =>
      obtain ⟨cuv, A, hA, heq⟩ := lastCoefficient (dec (ayF 1) rfl)
      obtain ⟨a0, aa, _, ac, ad, ay0, ay1, ag, aG, hAf⟩ := aff_raw6_two_wires hA
      obtain ⟨u0, ua, _, uc, ud, uy0, uy1, ug, uG, hUf⟩ := aff_raw6_two_wires hU
      obtain ⟨v0, va, _, vc, vd, vy0, vy1, vg, vG, hVf⟩ := aff_raw6_two_wires hV
      obtain ⟨l0, la, _, lc, ld, ly0, ly1, hLf⟩ := aff_raw6_explicit hL0
      have hpt : ∀ a c d y0 y1,
          xor (c && y0) (d && y1) =
          xor (xor (xor a0 (xor (aa && a) (xor (ac && c) (xor (ad && d) (xor (ay0 && y0) (ay1 && y1))))))
                   (xor (ag && (c && xor a d))
                        (aG && (xor (xor l0 (xor (la && a) (xor (lc && c) (xor (ld && d) (xor (ly0 && y0) (ly1 && y1))))))
                                    (c && xor a d) && xor cw (xor (useA && a) y0)))))
              (cuv && ((xor (xor u0 (xor (ua && a) (xor (uc && c) (xor (ud && d) (xor (uy0 && y0) (uy1 && y1))))))
                            (xor (ug && (c && xor a d))
                                 (uG && (xor (xor l0 (xor (la && a) (xor (lc && c) (xor (ld && d) (xor (ly0 && y0) (ly1 && y1))))))
                                             (c && xor a d) && xor cw (xor (useA && a) y0))))) &&
                       (xor (xor v0 (xor (va && a) (xor (vc && c) (xor (vd && d) (xor (vy0 && y0) (vy1 && y1))))))
                            (xor (vg && (c && xor a d))
                                 (vG && (xor (xor l0 (xor (la && a) (xor (lc && c) (xor (ld && d) (xor (ly0 && y0) (ly1 && y1))))))
                                             (c && xor a d) && xor cw (xor (useA && a) y0))))))) := by
        intro a c d y0 y1
        have h := congrFun heq (mkV6 a false c d y0 y1)
        simp only [ayF, mkV6, plus, scale, mul] at h
        rw [hAf, hUf, hVf] at h
        simpa [G1, mul, mkV6, gO05_mkV6, hLf, Bool.and_false, Bool.false_xor] using h
      -- Case split on `useA`:
      cases useA with
      | false =>
        -- `w = y0`: on `y0 = cw`, `G1 = 0`, `o1 = c cw ⊕ d y1`, `g = c(a⊕d)`!
        -- Exact same proof as `O07`: `∂_{y1}` on `y0 = cw` forces `ua = uc = ug = va = vc = vg = false`,
        -- and then `∂_{y0}` at `d = 0, y1 = 0` gives `c = k0 ^ kG * (L0 ^ c a)` → IMPOSSIBLE!
        have hy1 : ∀ a c d,
            d = xor ay1 (cuv && xor (uy1 && xor (xor v0 (xor (va && a) (xor (vc && c) (xor (vd && d) (vy0 && cw))))) (vg && (c && xor a d)))
                          (xor (vy1 && xor (xor u0 (xor (ua && a) (xor (uc && c) (xor (ud && d) (uy0 && cw))))) (ug && (c && xor a d))) (uy1 && vy1))) := by
          intro a c d
          have p0 := hpt a c d cw false; have p1 := hpt a c d cw true
          simp only [Bool.false_and, Bool.false_xor, Bool.xor_self, Bool.and_false, Bool.xor_false, Bool.and_true] at p0 p1
          have hcomb := xor_eq_of_eq p0 p1
          have hl : xor (c && cw) (xor (c && cw) d) = d := by cases c <;> cases cw <;> cases d <;> rfl
          rw [hl] at hcomb
          rw [xor_pull5 a0, xor_pull5 u0, xor_pull5 v0] at hcomb
          have hr : ∀ x1 x2 y1 y2 : Bool, xor (xor x1 (cuv && y1)) (xor x2 (cuv && y2)) = xor (xor x1 x2) (cuv && xor y1 y2) :=
            fun x1 x2 y1 y2 => by cases cuv <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
          rw [hr, xor_cancel_left, xor_mul_deriv] at hcomb
          exact hcomb
        have hlin : cuv = true ∧ (xor (uy1 && va) (vy1 && ua) = false) ∧ (xor (uy1 && vc) (vy1 && uc) = false) ∧
                    (xor (uy1 && vg) (vy1 && ug) = false) ∧ (xor (uy1 && vd) (vy1 && ud) = true) := by
          have e000 := hy1 false false false; have e100 := hy1 true false false
          have e010 := hy1 false true false;  have e110 := hy1 true true false
          have e001 := hy1 false false true
          simp only [Bool.and_false, Bool.xor_false, Bool.false_xor, Bool.and_true] at e000 e100 e010 e110 e001
          have hre : ∀ x y z : Bool, xor x (xor y z) = xor (xor x z) y :=
            fun x y z => by cases x <;> cases y <;> cases z <;> rfl
          have hcuv_d : cuv = true ∧ xor (uy1 && vd) (vy1 && ud) = true := by
            have h := xor_eq_of_eq e000 e001
            rw [hre v0 vd (vy0 && cw), hre u0 ud (uy0 && cw)] at h
            revert h
            generalize xor v0 (vy0 && cw) = V0; generalize xor u0 (uy0 && cw) = U0
            cases ay1 <;> cases cuv <;> cases uy1 <;> cases vy1 <;> cases U0 <;> cases V0 <;> cases ud <;> cases vd <;> decide
          rcases hcuv_d with ⟨rfl, hld⟩
          simp only [Bool.true_and] at e000 e100 e010 e110
          have hla : xor (uy1 && va) (vy1 && ua) = false := by
            have h := xor_eq_of_eq e000 e100
            rw [hre v0 va (vy0 && cw), hre u0 ua (uy0 && cw)] at h
            revert h; generalize xor v0 (vy0 && cw) = V0; generalize xor u0 (uy0 && cw) = U0
            cases ay1 <;> cases uy1 <;> cases vy1 <;> cases U0 <;> cases V0 <;> cases ua <;> cases va <;> decide
          have hlc : xor (uy1 && vc) (vy1 && uc) = false := by
            have h := xor_eq_of_eq e000 e010
            rw [hre v0 vc (vy0 && cw), hre u0 uc (uy0 && cw)] at h
            revert h; generalize xor v0 (vy0 && cw) = V0; generalize xor u0 (uy0 && cw) = U0
            cases ay1 <;> cases uy1 <;> cases vy1 <;> cases U0 <;> cases V0 <;> cases uc <;> cases vc <;> decide
          have hlg : xor (uy1 && vg) (vy1 && ug) = false := by
            have h := xor_eq_of_eq (xor_eq_of_eq e000 e100) (xor_eq_of_eq e010 e110)
            have hre2 : ∀ x y1 y2 z : Bool, xor x (xor y1 (xor y2 z)) = xor (xor x z) (xor y1 y2) :=
              fun x y1 y2 z => by cases x <;> cases y1 <;> cases y2 <;> cases z <;> rfl
            rw [hre v0 va (vy0 && cw), hre u0 ua (uy0 && cw),
                hre v0 vc (vy0 && cw), hre u0 uc (uy0 && cw),
                hre2 v0 va vc (vy0 && cw), hre2 u0 ua uc (uy0 && cw)] at h
            have hpair : ∀ (x y z w : Bool), xor (xor (xor ay1 x) (xor ay1 y)) (xor (xor ay1 z) (xor ay1 w)) = xor (xor x y) (xor z w) :=
              fun x y z w => by cases ay1 <;> cases x <;> cases y <;> cases z <;> cases w <;> rfl
            rw [hpair, xor_lin4] at h
            generalize xor v0 (vy0 && cw) = V0 at h; generalize xor u0 (uy0 && cw) = U0 at h
            have hu : xor (xor (uy1 && V0) (uy1 && xor V0 va)) (xor (uy1 && xor V0 vc) (uy1 && xor (xor V0 (xor va vc)) vg)) = (uy1 && vg) := by
              cases uy1 <;> cases V0 <;> cases va <;> cases vc <;> cases vg <;> rfl
            have hv : xor (xor (vy1 && U0) (vy1 && xor U0 ua)) (xor (vy1 && xor U0 uc) (vy1 && xor (xor U0 (xor ua uc)) ug)) = (vy1 && ug) := by
              cases vy1 <;> cases U0 <;> cases ua <;> cases uc <;> cases ug <;> rfl
            rw [hu, hv] at h; exact h.symm
          exact ⟨rfl, hla, hlc, hlg, hld⟩
        rcases hlin with ⟨rfl, hla, hlc, hlg, hld⟩
        have hcoeffs : ua = false ∧ uc = false ∧ ug = false ∧ va = false ∧ vc = false ∧ vg = false := by
          have hslice : ∀ (d : Bool) (a c : Bool),
              (c && cw) =
              xor (xor (xor (xor a0 (xor (ay0 && cw) (ad && d))) (xor (aa && a) (ac && c))) (ag && (c && xor a d)))
                  ((xor (xor (xor u0 (xor (uy0 && cw) (ud && d))) (xor (ua && a) (uc && c))) (ug && (c && xor a d))) &&
                   (xor (xor (xor v0 (xor (vy0 && cw) (vd && d))) (xor (va && a) (vc && c))) (vg && (c && xor a d)))) := by
            intro d a c
            have h := hpt a c d cw false
            simp only [Bool.false_and, Bool.false_xor, Bool.xor_self, Bool.and_false, Bool.xor_false, Bool.true_and] at h
            have hre : ∀ (x0 x1 x2 x3 x4 : Bool),
                xor x0 (xor x1 (xor x2 (xor x3 x4))) = xor (xor x0 (xor x4 x3)) (xor x1 x2) := by
              intro x0 x1 x2 x3 x4; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> rfl
            simpa only [hre] using h
          let U0 := xor u0 (uy0 && cw); let V0 := xor v0 (vy0 && cw)
          have c00 := hslice false false false; have c10 := hslice false true false
          have c01 := hslice false false true;  have c11 := hslice false true true
          have d00 := hslice true  false false; have d10 := hslice true  true false
          have d01 := hslice true  false true;  have d11 := hslice true  true true
          -- Eliminate `a0, ay0, ad, aa, ac` via the 4 polar combinations:
          have hre4 : ∀ x0 x1 x2 x3 : Bool, xor (xor x0 x1) (xor x2 x3) = xor x0 (xor x1 (xor x2 x3)) :=
            fun x0 x1 x2 x3 => by cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl
          have pac0 : false = xor ag (xor (U0 && V0) (xor ((xor U0 ua) && (xor V0 va))
              (xor ((xor U0 uc) && (xor V0 vc)) ((xor (xor U0 (xor ua uc)) ug) && (xor (xor V0 (xor va vc)) vg))))) := by
            have hx := xor_eq_of_eq (xor_eq_of_eq c00 c10) (xor_eq_of_eq c01 c11)
            have hz : xor (xor (false && cw) (false && cw)) (xor (true && cw) (true && cw)) = false := by cases cw <;> rfl
            rw [hz, xor_split4] at hx
            simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor] at hx
            have hA : xor (xor (xor a0 (ay0 && cw)) (xor (xor a0 (ay0 && cw)) aa))
                          (xor (xor (xor a0 (ay0 && cw)) ac) (xor (xor (xor a0 (ay0 && cw)) (xor aa ac)) ag)) = ag := by
              generalize xor a0 (ay0 && cw) = A0; cases A0 <;> cases aa <;> cases ac <;> cases ag <;> rfl
            rw [hA, hre4] at hx; exact hx
          have pac1 : false = xor ag (xor ((xor U0 ud) && (xor V0 vd)) (xor ((xor (xor U0 ud) ua) && (xor (xor V0 vd) va))
              (xor ((xor (xor (xor U0 ud) uc) ug) && (xor (xor (xor V0 vd) vc) vg))
                   ((xor (xor U0 ud) (xor ua uc)) && (xor (xor V0 vd) (xor va vc)))))) := by
            have hx := xor_eq_of_eq (xor_eq_of_eq d00 d10) (xor_eq_of_eq d01 d11)
            have hz : xor (xor (false && cw) (false && cw)) (xor (true && cw) (true && cw)) = false := by cases cw <;> rfl
            rw [hz, xor_split4] at hx
            simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor, Bool.xor_self] at hx
            have hA : xor (xor (xor a0 (xor (ay0 && cw) ad)) (xor (xor a0 (xor (ay0 && cw) ad)) aa))
                          (xor (xor (xor (xor a0 (xor (ay0 && cw) ad)) ac) ag) (xor (xor a0 (xor (ay0 && cw) ad)) (xor aa ac))) = ag := by
              generalize xor a0 (xor (ay0 && cw) ad) = A0; cases A0 <;> cases aa <;> cases ac <;> cases ag <;> rfl
            have hre2 : ∀ x y z : Bool, xor x (xor y z) = xor (xor x y) z := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
            rw [hA, hre4] at hx; dsimp only [U0, V0]; simp only [← hre2] at hx ⊢; exact hx
          have pad : false = xor (xor (U0 && V0) ((xor U0 ua) && (xor V0 va)))
              (xor ((xor U0 ud) && (xor V0 vd)) ((xor (xor U0 ud) ua) && (xor (xor V0 vd) va))) := by
            have hx := xor_eq_of_eq (xor_eq_of_eq c00 c10) (xor_eq_of_eq d00 d10)
            have hz : xor (xor (false && cw) (false && cw)) (xor (false && cw) (false && cw)) = false := rfl
            rw [hz, xor_split4] at hx
            simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.xor_false, Bool.false_xor] at hx
            have hre2 : ∀ x y z : Bool, xor x (xor y z) = xor (xor x y) z := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
            have hA : xor (xor (xor a0 (ay0 && cw)) (xor (xor a0 (ay0 && cw)) aa))
                          (xor (xor a0 (xor (ay0 && cw) ad)) (xor (xor a0 (xor (ay0 && cw) ad)) aa)) = false := by
              rw [hre2 a0 (ay0 && cw) ad]; generalize xor a0 (ay0 && cw) = A0; cases A0 <;> cases ad <;> cases aa <;> rfl
            rw [hA, Bool.false_xor] at hx; dsimp only [U0, V0]; simp only [← hre2] at hx ⊢; exact hx
          have pcd : false = xor ag (xor (xor (U0 && V0) ((xor U0 uc) && (xor V0 vc)))
              (xor ((xor U0 ud) && (xor V0 vd)) ((xor (xor (xor U0 ud) uc) ug) && (xor (xor (xor V0 vd) vc) vg)))) := by
            have hx := xor_eq_of_eq (xor_eq_of_eq c00 c01) (xor_eq_of_eq d00 d01)
            have hz : xor (xor (false && cw) (true && cw)) (xor (false && cw) (true && cw)) = false := by cases cw <;> rfl
            rw [hz, xor_split4] at hx
            simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor] at hx
            have hre2 : ∀ x y z : Bool, xor x (xor y z) = xor (xor x y) z := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
            have hA : xor (xor (xor a0 (ay0 && cw)) (xor (xor a0 (ay0 && cw)) ac))
                          (xor (xor a0 (xor (ay0 && cw) ad)) (xor (xor (xor a0 (xor (ay0 && cw) ad)) ac) ag)) = ag := by
              rw [hre2 a0 (ay0 && cw) ad]; generalize xor a0 (ay0 && cw) = A0; cases A0 <;> cases ad <;> cases ac <;> cases ag <;> rfl
            rw [hA] at hx; dsimp only [U0, V0]; simp only [← hre2] at hx ⊢; exact hx
          cases uy1 <;> cases vy1
          · simp at hld
          · simp only [Bool.false_and, Bool.true_and, Bool.false_xor] at hla hlc hlg hld
            subst hla hlc hlg hld
            revert pac0 pac1 pad pcd
            cases ag <;> cases U0 <;> cases V0 <;> cases va <;> cases vc <;> cases vd <;> cases vg <;> decide
          · simp only [Bool.false_and, Bool.true_and, Bool.xor_false] at hla hlc hlg hld
            subst hla hlc hlg hld
            revert pac0 pac1 pad pcd
            cases ag <;> cases U0 <;> cases V0 <;> cases ua <;> cases uc <;> cases ud <;> cases ug <;> decide
          · simp only [Bool.true_and] at hla hlc hlg hld
            have hva : va = ua := by revert hla; cases va <;> cases ua <;> decide
            have hvc : vc = uc := by revert hlc; cases vc <;> cases uc <;> decide
            have hvg : vg = ug := by revert hlg; cases vg <;> cases ug <;> decide
            have hvd : vd = !ud := by revert hld; cases vd <;> cases ud <;> decide
            simp only [hva, hvc, hvg, hvd] at pac0 pac1 pad pcd ⊢
            revert pac0 pac1 pad pcd
            cases ag <;> cases U0 <;> cases V0 <;> cases ua <;> cases uc <;> cases ud <;> cases ug <;> decide
        rcases hcoeffs with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        -- Take `∂_{y0}` at `d = false, y1 = false`: `c = k0 ^ kG * (L0(!cw) ^ (c && a))` → IMPOSSIBLE!
        let U0 := xor u0 (uy0 && cw); let V0 := xor v0 (vy0 && cw)
        let U1 := xor u0 (uy0 && !cw); let V1 := xor v0 (vy0 && !cw)
        let k0 := xor ay0 (xor (U0 && V0) (U1 && V1))
        let kG := xor aG (xor (uG && V1) (xor (vG && U1) (uG && vG)))
        have hdiff : ∀ a c, c = xor k0 (kG && xor (xor l0 (xor (la && a) (xor (lc && c) (ly0 && !cw)))) (c && a)) := by
          intro a c
          have h0 := hpt a c false cw false; have h1 := hpt a c false (!cw) false
          have hx := xor_eq_of_eq h0 h1
          have hl : xor (xor (c && cw) (false && false)) (xor (c && !cw) (false && false)) = c := by cases c <;> cases cw <;> rfl
          rw [hl] at hx
          have hcs : xor cw cw = false := by cases cw <;> rfl
          have hcn : xor cw (!cw) = true := by cases cw <;> rfl
          simp only [Bool.false_and, Bool.and_false, Bool.xor_false, Bool.false_xor, Bool.true_and, hcs, hcn, Bool.and_true] at hx
          have hlinG : ∀ (X : Bool), xor (aG && X) ((xor U1 (uG && X)) && (xor V1 (vG && X))) = xor (U1 && V1) (kG && X) := by
            intro X; dsimp only [kG]; cases aG <;> cases uG <;> cases vG <;> cases U1 <;> cases V1 <;> cases X <;> rfl
          have hre2 : ∀ (A B C D : Bool), xor (xor A (xor B C)) D = xor (xor A B) (xor C D) :=
            fun A B C D => by cases A <;> cases B <;> cases C <;> cases D <;> rfl
          have hay : xor (ay0 && cw) (ay0 && !cw) = ay0 := by cases ay0 <;> cases cw <;> rfl
          have hcancel : ∀ (B x1 y1 x2 z1 z2 : Bool),
              xor (xor (xor (xor B x1) y1) (U0 && V0)) (xor (xor (xor B x2) y1) (xor z1 z2)) =
              xor (xor (xor x1 x2) (xor (U0 && V0) z1)) z2 := by
            intro B x1 y1 x2 z1 z2
            cases B <;> cases x1 <;> cases y1 <;> cases x2 <;> cases z1 <;> cases z2 <;> cases (U0 && V0) <;> rfl
          have hB : xor a0 (xor (aa && a) (xor (ac && c) (ay0 && cw))) = xor (xor a0 (xor (aa && a) (ac && c))) (ay0 && cw) := by
            cases a0 <;> cases (aa && a) <;> cases (ac && c) <;> cases (ay0 && cw) <;> rfl
          have hB' : xor a0 (xor (aa && a) (xor (ac && c) (ay0 && !cw))) = xor (xor a0 (xor (aa && a) (ac && c))) (ay0 && !cw) := by
            cases a0 <;> cases (aa && a) <;> cases (ac && c) <;> cases (ay0 && !cw) <;> rfl
          rw [hB, hB', hre2 (xor (xor a0 (xor (aa && a) (ac && c))) (ay0 && !cw)) (ag && (c && a)), hlinG, hcancel, hay] at hx
          exact hx
        have d00 := hdiff false false; have d10 := hdiff true false
        have d01 := hdiff false true;  have d11 := hdiff true true
        revert d00 d10 d01 d11
        cases k0 <;> cases kG <;> cases l0 <;> cases la <;> cases lc <;> cases ly0 <;> cases cw <;> decide
      | true =>
        -- `w = a ⊕ y0`: on `a = y0 ⊕ cw`, `G1 = 0`, `g = c(y0 ⊕ cw ⊕ d)`!
        -- Step 1: On `a = y0 ⊕ cw` (`G1 = 0`), `∂_{y1}` gives `d = ay1 ^ cuv * (uy1 V_0 ^ vy1 U_0 ^ uy1 vy1)`!
        have hy1 : ∀ c d y0,
            d = xor ay1 (cuv && xor (uy1 && xor (xor v0 (xor (va && xor y0 cw) (xor (vc && c) (xor (vd && d) (vy0 && y0))))) (vg && (c && xor (xor y0 cw) d)))
                          (xor (vy1 && xor (xor u0 (xor (ua && xor y0 cw) (xor (uc && c) (xor (ud && d) (uy0 && y0))))) (ug && (c && xor (xor y0 cw) d))) (uy1 && vy1))) := by
          intro c d y0
          have p0 := hpt (xor y0 cw) c d y0 false; have p1 := hpt (xor y0 cw) c d y0 true
          have hkill : xor cw (xor (true && xor y0 cw) y0) = false := by cases y0 <;> cases cw <;> rfl
          simp only [hkill, Bool.and_false, Bool.xor_false, Bool.and_true] at p0 p1
          have hcomb := xor_eq_of_eq p0 p1
          have hl : xor (c && y0) (xor (c && y0) d) = d := by cases c <;> cases y0 <;> cases d <;> rfl
          rw [hl] at hcomb
          rw [xor_pull5 a0, xor_pull5 u0, xor_pull5 v0] at hcomb
          have hr : ∀ x1 x2 y1 y2 : Bool, xor (xor x1 (cuv && y1)) (xor x2 (cuv && y2)) = xor (xor x1 x2) (cuv && xor y1 y2) :=
            fun x1 x2 y1 y2 => by cases cuv <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
          rw [hr, xor_cancel_left, xor_mul_deriv] at hcomb
          exact hcomb
        have hlin : cuv = true ∧ (xor (uy1 && xor va vy0) (vy1 && xor ua uy0) = false) ∧
                    (xor (uy1 && vc) (vy1 && uc) = false) ∧ (xor (uy1 && vg) (vy1 && ug) = false) ∧
                    (xor (uy1 && vd) (vy1 && ud) = true) := by
          have e000 := hy1 false false false; have e001 := hy1 false false true
          have e100 := hy1 true false false;  have e101 := hy1 true false true
          have e010 := hy1 false true false
          simp only [Bool.and_false, Bool.false_and, Bool.xor_false, Bool.false_xor, Bool.and_true, Bool.true_and] at e000 e001 e100 e101 e010
          have hcuv_d : cuv = true ∧ xor (uy1 && vd) (vy1 && ud) = true := by
            have h := xor_eq_of_eq e000 e010
            have hrv : xor v0 (xor (va && cw) vd) = xor (xor v0 (va && cw)) vd := by cases v0 <;> cases (va && cw) <;> cases vd <;> rfl
            have hru : xor u0 (xor (ua && cw) ud) = xor (xor u0 (ua && cw)) ud := by cases u0 <;> cases (ua && cw) <;> cases ud <;> rfl
            rw [hrv, hru] at h
            revert h; generalize xor v0 (va && cw) = V0; generalize xor u0 (ua && cw) = U0
            cases ay1 <;> cases cuv <;> cases uy1 <;> cases vy1 <;> cases U0 <;> cases V0 <;> cases ud <;> cases vd <;> decide
          rcases hcuv_d with ⟨rfl, hld⟩
          simp only [Bool.true_and] at e000 e001 e100 e101
          have hly : xor (uy1 && xor va vy0) (vy1 && xor ua uy0) = false := by
            have h := xor_eq_of_eq e000 e001
            have hrv : xor v0 (xor (va && xor true cw) vy0) = xor (xor v0 (va && cw)) (xor va vy0) := by
              cases v0 <;> cases va <;> cases cw <;> cases vy0 <;> rfl
            have hru : xor u0 (xor (ua && xor true cw) uy0) = xor (xor u0 (ua && cw)) (xor ua uy0) := by
              cases u0 <;> cases ua <;> cases cw <;> cases uy0 <;> rfl
            rw [hrv, hru] at h
            revert h; generalize xor v0 (va && cw) = V0; generalize xor u0 (ua && cw) = U0
            generalize xor va vy0 = vY; generalize xor ua uy0 = uY
            cases ay1 <;> cases uy1 <;> cases vy1 <;> cases U0 <;> cases V0 <;> cases uY <;> cases vY <;> decide
          have hlg : xor (uy1 && vg) (vy1 && ug) = false := by
            have h := xor_eq_of_eq (xor_eq_of_eq e000 e001) (xor_eq_of_eq e100 e101)
            have hrv1 : xor v0 (xor (va && xor true cw) vy0) = xor (xor v0 (va && cw)) (xor va vy0) := by
              cases v0 <;> cases va <;> cases cw <;> cases vy0 <;> rfl
            have hru1 : xor u0 (xor (ua && xor true cw) uy0) = xor (xor u0 (ua && cw)) (xor ua uy0) := by
              cases u0 <;> cases ua <;> cases cw <;> cases uy0 <;> rfl
            have hrv2 : xor v0 (xor (va && cw) vc) = xor (xor v0 (va && cw)) vc := by cases v0 <;> cases (va && cw) <;> cases vc <;> rfl
            have hru2 : xor u0 (xor (ua && cw) uc) = xor (xor u0 (ua && cw)) uc := by cases u0 <;> cases (ua && cw) <;> cases uc <;> rfl
            have hrv3 : xor v0 (xor (va && xor true cw) (xor vc vy0)) = xor (xor v0 (va && cw)) (xor vc (xor va vy0)) := by
              cases v0 <;> cases va <;> cases cw <;> cases vc <;> cases vy0 <;> rfl
            have hru3 : xor u0 (xor (ua && xor true cw) (xor uc uy0)) = xor (xor u0 (ua && cw)) (xor uc (xor ua uy0)) := by
              cases u0 <;> cases ua <;> cases cw <;> cases uc <;> cases uy0 <;> rfl
            rw [hrv1, hru1, hrv2, hru2, hrv3, hru3] at h
            have hpair : ∀ (x y z w : Bool), xor (xor (xor ay1 x) (xor ay1 y)) (xor (xor ay1 z) (xor ay1 w)) = xor (xor x y) (xor z w) :=
              fun x y z w => by cases ay1 <;> cases x <;> cases y <;> cases z <;> cases w <;> rfl
            rw [hpair, xor_lin4] at h
            generalize xor v0 (va && cw) = V0 at h; generalize xor u0 (ua && cw) = U0 at h
            generalize xor va vy0 = vY at h; generalize xor ua uy0 = uY at h
            have hu : xor (xor (uy1 && V0) (uy1 && xor V0 vY))
                          (xor (uy1 && xor (xor V0 vc) (vg && cw)) (uy1 && xor (xor V0 (xor vc vY)) (vg && xor true cw))) = (uy1 && vg) := by
              cases uy1 <;> cases V0 <;> cases vY <;> cases vc <;> cases vg <;> cases cw <;> rfl
            have hv : xor (xor (vy1 && U0) (vy1 && xor U0 uY))
                          (xor (vy1 && xor (xor U0 uc) (ug && cw)) (vy1 && xor (xor U0 (xor uc uY)) (ug && xor true cw))) = (vy1 && ug) := by
              cases vy1 <;> cases U0 <;> cases uY <;> cases uc <;> cases ug <;> cases cw <;> rfl
            rw [hu, hv] at h; exact h.symm
          have hlc : xor (uy1 && vc) (vy1 && uc) = false := by
            have h := xor_eq_of_eq e000 e100
            have hrv : xor v0 (xor (va && cw) vc) = xor (xor v0 (va && cw)) vc := by cases v0 <;> cases (va && cw) <;> cases vc <;> rfl
            have hru : xor u0 (xor (ua && cw) uc) = xor (xor u0 (ua && cw)) uc := by cases u0 <;> cases (ua && cw) <;> cases uc <;> rfl
            rw [hrv, hru] at h
            have hgcw : xor (uy1 && (vg && cw)) (vy1 && (ug && cw)) = false := by
              have hc : xor (uy1 && (vg && cw)) (vy1 && (ug && cw)) = (cw && xor (uy1 && vg) (vy1 && ug)) := by
                cases cw <;> cases uy1 <;> cases vy1 <;> cases ug <;> cases vg <;> rfl
              rw [hc, hlg, Bool.and_false]
            revert h hgcw; generalize xor v0 (va && cw) = V0; generalize xor u0 (ua && cw) = U0
            generalize (vg && cw) = vgc; generalize (ug && cw) = ugc
            cases ay1 <;> cases uy1 <;> cases vy1 <;> cases U0 <;> cases V0 <;> cases uc <;> cases vc <;> cases ugc <;> cases vgc <;> decide
          exact ⟨rfl, hly, hlc, hlg, hld⟩
        rcases hlin with ⟨rfl, hly, hlc, hlg, hld⟩
        -- Step 2: On `a = y0 ⊕ cw, y1 = false`, check `(c, y0) ∈ {0,1}^2` at `d = false` and `d = true`!
        have hslice0 : ∀ (d c y0 : Bool),
            (c && y0) =
            xor (xor (xor (xor a0 (xor (aa && cw) (ad && d))) (xor (ac && c) (xor aa ay0 && y0))) (ag && (c && xor (xor y0 cw) d)))
                ((xor (xor (xor u0 (xor (ua && cw) (ud && d))) (xor (uc && c) (xor ua uy0 && y0))) (ug && (c && xor (xor y0 cw) d))) &&
                 (xor (xor (xor v0 (xor (va && cw) (vd && d))) (xor (vc && c) (xor va vy0 && y0))) (vg && (c && xor (xor y0 cw) d)))) := by
          intro d c y0
          have h := hpt (xor y0 cw) c d y0 false
          have hkill : xor cw (xor (xor y0 cw) y0) = false := by cases y0 <;> cases cw <;> rfl
          simp only [Bool.true_and, hkill, Bool.and_false, Bool.xor_false] at h
          have hre : ∀ (x0 xa xc xd xy : Bool),
              xor x0 (xor (xa && xor y0 cw) (xor (xc && c) (xor (xd && d) (xy && y0)))) =
              xor (xor x0 (xor (xa && cw) (xd && d))) (xor (xc && c) (xor xa xy && y0)) := by
            intro x0 xa xc xd xy
            have h1 : xor (xa && xor y0 cw) (xy && y0) = xor (xa && cw) (xor xa xy && y0) := by
              cases xa <;> cases xy <;> cases y0 <;> cases cw <;> rfl
            have h2 : ∀ a b c' d' e : Bool, xor a (xor b (xor c' (xor d' e))) = xor (xor a (xor b e)) (xor c' d') :=
              fun a b c' d' e => by cases a <;> cases b <;> cases c' <;> cases d' <;> cases e <;> rfl
            rw [h2, h1]
            cases x0 <;> cases (xa && cw) <;> cases (xor xa xy && y0) <;> cases (xc && c) <;> cases (xd && d) <;> rfl
          rw [hre a0, hre u0, hre v0] at h; exact h
        let U0 := xor u0 (ua && cw); let V0 := xor v0 (va && cw)
        let uY := xor ua uy0; let vY := xor va vy0
        -- Take the 4 corners `(c, y0) ∈ {0,1}^2` at `d = 0` and `d = 1`, plus `∂_c ∂_d` and `∂_{y0} ∂_d`!
        have hstep2 : ag = true ∧ uY = false ∧ vY = false ∧ ug = false ∧ vg = false ∧
            ((uc = true ∧ vc = false ∧ vd = true ∧ uy1 = true ∧ vy1 = false) ∨
             (uc = false ∧ vc = true ∧ ud = true ∧ uy1 = false ∧ vy1 = true) ∨
             (uc = true ∧ vc = true ∧ vd = !ud ∧ uy1 = true ∧ vy1 = true)) := by
          have c00 := hslice0 false false false; have c10 := hslice0 false true false
          have c01 := hslice0 false false true;  have c11 := hslice0 false true true
          have d00 := hslice0 true  false false; have d10 := hslice0 true  true false
          have d01 := hslice0 true  false true;  have d11 := hslice0 true  true true
          have hre4 : ∀ x0 x1 x2 x3 : Bool, xor (xor x0 x1) (xor x2 x3) = xor x0 (xor x1 (xor x2 x3)) :=
            fun x0 x1 x2 x3 => by cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl
          have hre2 : ∀ x y z : Bool, xor x (xor y z) = xor (xor x y) z := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
          have hnot : xor true cw = !cw := by cases cw <;> rfl
          have hnot1 : xor cw true = !cw := by cases cw <;> rfl
          have hnot2 : xor (xor true cw) true = cw := by cases cw <;> rfl
          have pcy0 : true = xor ag (xor (U0 && V0) (xor ((xor U0 uY) && (xor V0 vY))
              (xor ((xor (xor U0 uc) (ug && cw)) && (xor (xor V0 vc) (vg && cw)))
                   ((xor (xor U0 (xor uc uY)) (ug && !cw)) && (xor (xor V0 (xor vc vY)) (vg && !cw)))))) := by
            have hx := xor_eq_of_eq (xor_eq_of_eq c00 c01) (xor_eq_of_eq c10 c11)
            have h1 : xor (xor (false && false) (false && true)) (xor (true && false) (true && true)) = true := rfl
            rw [h1, xor_split4] at hx
            simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.xor_false, Bool.false_xor, hnot] at hx
            have hA : xor (xor (xor a0 (aa && cw)) (xor (xor a0 (aa && cw)) (xor aa ay0)))
                          (xor (xor (xor (xor a0 (aa && cw)) ac) (ag && cw))
                               (xor (xor (xor a0 (aa && cw)) (xor ac (xor aa ay0))) (ag && !cw))) = ag := by
              generalize xor a0 (aa && cw) = A0; generalize xor aa ay0 = aY
              cases A0 <;> cases ac <;> cases aY <;> cases ag <;> cases cw <;> rfl
            rw [hA, hre4] at hx; exact hx
          have pcy1 : true = xor ag (xor ((xor U0 ud) && (xor V0 vd)) (xor ((xor (xor U0 ud) uY) && (xor (xor V0 vd) vY))
              (xor ((xor (xor (xor U0 ud) uc) (ug && !cw)) && (xor (xor (xor V0 vd) vc) (vg && !cw)))
                   ((xor (xor (xor U0 ud) (xor uc uY)) (ug && cw)) && (xor (xor (xor V0 vd) (xor vc vY)) (vg && cw)))))) := by
            have hx := xor_eq_of_eq (xor_eq_of_eq d00 d01) (xor_eq_of_eq d10 d11)
            have h1 : xor (xor (false && false) (false && true)) (xor (true && false) (true && true)) = true := rfl
            rw [h1, xor_split4] at hx
            simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.xor_false, Bool.false_xor, hnot1, hnot2] at hx
            have hA : xor (xor (xor a0 (xor (aa && cw) ad)) (xor (xor a0 (xor (aa && cw) ad)) (xor aa ay0)))
                          (xor (xor (xor (xor a0 (xor (aa && cw) ad)) ac) (ag && !cw))
                               (xor (xor (xor a0 (xor (aa && cw) ad)) (xor ac (xor aa ay0))) (ag && cw))) = ag := by
              generalize xor a0 (xor (aa && cw) ad) = A0; generalize xor aa ay0 = aY
              cases A0 <;> cases ac <;> cases aY <;> cases ag <;> cases cw <;> rfl
            rw [hA, hre4] at hx; dsimp only [U0, V0, uY, vY]; simp only [← hre2] at hx ⊢; exact hx
          have pcd : false = xor ag (xor (xor (U0 && V0) ((xor (xor U0 uc) (ug && cw)) && (xor (xor V0 vc) (vg && cw))))
              (xor ((xor U0 ud) && (xor V0 vd)) ((xor (xor (xor U0 ud) uc) (ug && !cw)) && (xor (xor (xor V0 vd) vc) (vg && !cw))))) := by
            have hx := xor_eq_of_eq (xor_eq_of_eq c00 c10) (xor_eq_of_eq d00 d10)
            have h0 : xor (xor (false && false) (true && false)) (xor (false && false) (true && false)) = false := rfl
            rw [h0, xor_split4] at hx
            simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.xor_false, Bool.false_xor, hnot1] at hx
            have hA : xor (xor (xor a0 (aa && cw)) (xor (xor (xor a0 (aa && cw)) ac) (ag && cw)))
                          (xor (xor a0 (xor (aa && cw) ad)) (xor (xor (xor a0 (xor (aa && cw) ad)) ac) (ag && !cw))) = ag := by
              rw [hre2 a0 (aa && cw) ad]; generalize xor a0 (aa && cw) = A0
              cases A0 <;> cases ad <;> cases ac <;> cases ag <;> cases cw <;> rfl
            rw [hA] at hx; dsimp only [U0, V0]; simp only [← hre2] at hx ⊢; exact hx
          have pyd : false = xor (xor (U0 && V0) ((xor U0 uY) && (xor V0 vY)))
              (xor ((xor U0 ud) && (xor V0 vd)) ((xor (xor U0 ud) uY) && (xor (xor V0 vd) vY))) := by
            have hx := xor_eq_of_eq (xor_eq_of_eq c00 c01) (xor_eq_of_eq d00 d01)
            have h0 : xor (xor (false && false) (false && true)) (xor (false && false) (false && true)) = false := rfl
            rw [h0, xor_split4] at hx
            simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.xor_false, Bool.false_xor] at hx
            have hA : xor (xor (xor a0 (aa && cw)) (xor (xor a0 (aa && cw)) (xor aa ay0)))
                          (xor (xor a0 (xor (aa && cw) ad)) (xor (xor a0 (xor (aa && cw) ad)) (xor aa ay0))) = false := by
              rw [hre2 a0 (aa && cw) ad]; generalize xor a0 (aa && cw) = A0; generalize xor aa ay0 = aY
              cases A0 <;> cases ad <;> cases aY <;> rfl
            rw [hA, Bool.false_xor] at hx; dsimp only [U0, V0, uY, vY]; simp only [← hre2] at hx ⊢; exact hx
          cases uy1 <;> cases vy1
          · simp at hld
          · simp only [Bool.false_and, Bool.true_and, Bool.false_xor] at hly hlc hlg hld
            have huY : uY = false := hly
            simp only [huY, hlc, hlg, hld] at pcy0 pcy1 pcd pyd
            have hchk : ∀ (cw ag U0 V0 vY vc vd vg : Bool),
                (true = xor ag (xor (U0 && V0) (xor ((xor U0 false) && (xor V0 vY))
                  (xor ((xor (xor U0 false) (false && cw)) && (xor (xor V0 vc) (vg && cw)))
                       ((xor (xor U0 (xor false false)) (false && !cw)) && (xor (xor V0 (xor vc vY)) (vg && !cw))))))) →
                (true = xor ag (xor ((xor U0 true) && (xor V0 vd)) (xor ((xor (xor U0 true) false) && (xor (xor V0 vd) vY))
                  (xor ((xor (xor (xor U0 true) false) (false && !cw)) && (xor (xor (xor V0 vd) vc) (vg && !cw)))
                       ((xor (xor (xor U0 true) (xor false false)) (false && cw)) && (xor (xor (xor V0 vd) (xor vc vY)) (vg && cw))))))) →
                (false = xor ag (xor (xor (U0 && V0) ((xor (xor U0 false) (false && cw)) && (xor (xor V0 vc) (vg && cw))))
                  (xor ((xor U0 true) && (xor V0 vd)) ((xor (xor (xor U0 true) false) (false && !cw)) && (xor (xor (xor V0 vd) vc) (vg && !cw)))))) →
                (false = xor (xor (U0 && V0) ((xor U0 false) && (xor V0 vY)))
                  (xor ((xor U0 true) && (xor V0 vd)) ((xor (xor U0 true) false) && (xor (xor V0 vd) vY)))) →
                ag = true ∧ vY = false ∧ vg = false ∧ vc = true := by decide
            have ⟨h1, h2, h3, h4⟩ := hchk cw ag U0 V0 vY vc vd vg pcy0 pcy1 pcd pyd
            exact ⟨h1, huY, h2, hlg, h3, Or.inr (Or.inl ⟨hlc, h4, hld, rfl, rfl⟩)⟩
          · simp only [Bool.false_and, Bool.true_and, Bool.xor_false] at hly hlc hlg hld
            have hvY : vY = false := hly
            simp only [hvY, hlc, hlg, hld] at pcy0 pcy1 pcd pyd
            have hchk : ∀ (cw ag U0 V0 uY uc ud ug : Bool),
                (true = xor ag (xor (U0 && V0) (xor ((xor U0 uY) && (xor V0 false))
                  (xor ((xor (xor U0 uc) (ug && cw)) && (xor (xor V0 false) (false && cw)))
                       ((xor (xor U0 (xor uc uY)) (ug && !cw)) && (xor (xor V0 (xor false false)) (false && !cw))))))) →
                (true = xor ag (xor ((xor U0 ud) && (xor V0 true)) (xor ((xor (xor U0 ud) uY) && (xor (xor V0 true) false))
                  (xor ((xor (xor (xor U0 ud) uc) (ug && !cw)) && (xor (xor (xor V0 true) false) (false && !cw)))
                       ((xor (xor (xor U0 ud) (xor uc uY)) (ug && cw)) && (xor (xor (xor V0 true) (xor false false)) (false && cw))))))) →
                (false = xor ag (xor (xor (U0 && V0) ((xor (xor U0 uc) (ug && cw)) && (xor (xor V0 false) (false && cw))))
                  (xor ((xor U0 ud) && (xor V0 true)) ((xor (xor (xor U0 ud) uc) (ug && !cw)) && (xor (xor (xor V0 true) false) (false && !cw)))))) →
                (false = xor (xor (U0 && V0) ((xor U0 uY) && (xor V0 false)))
                  (xor ((xor U0 ud) && (xor V0 true)) ((xor (xor U0 ud) uY) && (xor (xor V0 true) false)))) →
                ag = true ∧ uY = false ∧ ug = false ∧ uc = true := by decide
            have ⟨h1, h2, h3, h4⟩ := hchk cw ag U0 V0 uY uc ud ug pcy0 pcy1 pcd pyd
            exact ⟨h1, h2, hvY, h3, hlg, Or.inl ⟨h4, hlc, hld, rfl, rfl⟩⟩
          · simp only [Bool.true_and] at hly hlc hlg hld
            have hvY : vY = uY := by revert hly; dsimp only [uY, vY]; cases (xor ua uy0) <;> cases (xor va vy0) <;> decide
            have hvc : vc = uc := by revert hlc; cases vc <;> cases uc <;> decide
            have hvg : vg = ug := by revert hlg; cases vg <;> cases ug <;> decide
            have hvd : vd = !ud := by revert hld; cases vd <;> cases ud <;> decide
            simp only [hvY, hvc, hvg, hvd] at pcy0 pcy1 pcd pyd
            have hchk : ∀ (cw ag U0 V0 uY uc ud ug : Bool),
                (true = xor ag (xor (U0 && V0) (xor ((xor U0 uY) && (xor V0 uY))
                  (xor ((xor (xor U0 uc) (ug && cw)) && (xor (xor V0 uc) (ug && cw)))
                       ((xor (xor U0 (xor uc uY)) (ug && !cw)) && (xor (xor V0 (xor uc uY)) (ug && !cw))))))) →
                (true = xor ag (xor ((xor U0 ud) && (xor V0 !ud)) (xor ((xor (xor U0 ud) uY) && (xor (xor V0 !ud) uY))
                  (xor ((xor (xor (xor U0 ud) uc) (ug && !cw)) && (xor (xor (xor V0 !ud) uc) (ug && !cw)))
                       ((xor (xor (xor U0 ud) (xor uc uY)) (ug && cw)) && (xor (xor (xor V0 !ud) (xor uc uY)) (ug && cw))))))) →
                (false = xor ag (xor (xor (U0 && V0) ((xor (xor U0 uc) (ug && cw)) && (xor (xor V0 uc) (ug && cw))))
                  (xor ((xor U0 ud) && (xor V0 !ud)) ((xor (xor (xor U0 ud) uc) (ug && !cw)) && (xor (xor (xor V0 !ud) uc) (ug && !cw)))))) →
                (false = xor (xor (U0 && V0) ((xor U0 uY) && (xor V0 uY)))
                  (xor ((xor U0 ud) && (xor V0 !ud)) ((xor (xor U0 ud) uY) && (xor (xor V0 !ud) uY)))) →
                ag = true ∧ uY = false ∧ ug = false ∧ uc = true := by decide
            have ⟨h1, h2, h3, h4⟩ := hchk cw ag U0 V0 uY uc ud ug pcy0 pcy1 pcd pyd
            exact ⟨h1, h2, hvY.trans h2, h3, hvg.trans h3, Or.inr (Or.inr ⟨h4, hvc.trans h4, hvd, rfl, rfl⟩)⟩
        rcases hstep2 with ⟨rfl, huY, hvY, rfl, rfl, hcases⟩
        have hua_eq : uy0 = ua := by revert huY; dsimp only [uY]; cases ua <;> cases uy0 <;> decide
        have hva_eq : vy0 = va := by revert hvY; dsimp only [vY]; cases va <;> cases vy0 <;> decide
        -- Step 3A: Compute `∂_c ∂_{y0}` on `a = y0 ⊕ !cw` for arbitrary `(d, y1)`!
        have hpcy_not : ∀ d y1 : Bool,
            let U_b := xor u0 (xor (ua && !cw) (xor (ud && d) (uy1 && y1)))
            let V_b := xor v0 (xor (va && !cw) (xor (vd && d) (vy1 && y1)))
            let lY := xor la ly0
            let p0 := xor aG (xor (uG && V_b) (xor (vG && U_b) (uG && vG)))
            let p1 := xor aG (xor (uG && xor V_b vc) (xor (vG && xor U_b uc) (uG && vG)))
            xor (p0 && lY) (p1 && (!lY)) = false := by
          intro d y1
          have e00 := hpt (xor false (!cw)) false d false y1
          have e01 := hpt (xor true  (!cw)) false d true  y1
          have e10 := hpt (xor false (!cw)) true  d false y1
          have e11 := hpt (xor true  (!cw)) true  d true  y1
          rw [hua_eq, hva_eq] at e00 e01 e10 e11
          have hkill1 : ∀ y0, xor cw (xor (true && xor y0 (!cw)) y0) = true := fun y0 => by cases y0 <;> cases cw <;> rfl
          have hlin1 : ∀ (x0 xa xc xd xy1 y0 c : Bool),
              xor x0 (xor (xa && xor y0 (!cw)) (xor (xc && c) (xor (xd && d) (xor (xa && y0) (xy1 && y1))))) =
              xor (xor x0 (xor (xa && !cw) (xor (xd && d) (xy1 && y1)))) (xc && c) := by
            intro x0 xa xc xd xy1 y0 c
            have hx : xor (xa && xor y0 (!cw)) (xa && y0) = (xa && !cw) := by cases xa <;> cases y0 <;> cases cw <;> rfl
            have hre : ∀ a b c' d' e f : Bool, xor a (xor b (xor c' (xor d' (xor e f)))) = xor (xor a (xor (xor b e) (xor d' f))) c' :=
              fun a b c' d' e f => by cases a <;> cases b <;> cases c' <;> cases d' <;> cases e <;> cases f <;> rfl
            rw [hre, hx]
          have hL1 : ∀ y0 c : Bool,
              xor l0 (xor (la && xor y0 (!cw)) (xor (lc && c) (xor (ld && d) (xor (ly0 && y0) (ly1 && y1))))) =
              xor (xor (xor l0 (xor (la && !cw) (xor (ld && d) (ly1 && y1)))) (lc && c)) (xor la ly0 && y0) := by
            intro y0 c
            have hx : xor (la && xor y0 (!cw)) (ly0 && y0) = xor (la && !cw) (xor la ly0 && y0) := by
              cases la <;> cases ly0 <;> cases y0 <;> cases cw <;> rfl
            have hre : ∀ a b c' d' e f : Bool, xor a (xor b (xor c' (xor d' (xor e f)))) = xor (xor a (xor (xor b e) (xor d' f))) c' :=
              fun a b c' d' e f => by cases a <;> cases b <;> cases c' <;> cases d' <;> cases e <;> cases f <;> rfl
            rw [hre, hx]
            cases l0 <;> cases (la && !cw) <;> cases (xor la ly0 && y0) <;> cases (xor (ld && d) (ly1 && y1)) <;> cases (lc && c) <;> rfl
          have hA1 : ∀ y0 c : Bool,
              xor (xor a0 (xor (aa && xor y0 (!cw)) (xor (ac && c) (xor (ad && d) (xor (ay0 && y0) (ay1 && y1))))))
                  (true && (c && xor (xor y0 (!cw)) d)) =
              xor (xor (xor a0 (xor (aa && !cw) (xor (ad && d) (ay1 && y1)))) (xor (ac && c) (xor aa ay0 && y0)))
                  (c && xor (xor y0 (!cw)) d) := by
            intro y0 c
            have hx : xor (aa && xor y0 (!cw)) (ay0 && y0) = xor (aa && !cw) (xor aa ay0 && y0) := by
              cases aa <;> cases ay0 <;> cases y0 <;> cases cw <;> rfl
            have hre : ∀ a b c' d' e f : Bool, xor a (xor b (xor c' (xor d' (xor e f)))) = xor (xor a (xor (xor b e) (xor d' f))) c' :=
              fun a b c' d' e f => by cases a <;> cases b <;> cases c' <;> cases d' <;> cases e <;> cases f <;> rfl
            rw [hre, hx, Bool.true_and]
            congr 1
            cases a0 <;> cases (aa && !cw) <;> cases (xor aa ay0 && y0) <;> cases (xor (ad && d) (ay1 && y1)) <;> cases (ac && c) <;> rfl
          have hreA : ∀ (x y z w : Bool), xor (xor x (xor y z)) w = xor (xor x y) (xor z w) :=
            fun x y z w => by cases x <;> cases y <;> cases z <;> cases w <;> rfl
          rw [hreA] at e00 e01 e10 e11
          simp only [hkill1, hlin1, hL1, hA1] at e00 e01 e10 e11
          have hnot_d : xor (xor true (!cw)) d = xor (!cw) (!d) := by cases cw <;> cases d <;> rfl
          have hnot_d0 : xor (xor false (!cw)) d = xor (!cw) d := by cases cw <;> cases d <;> rfl
          simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.xor_false, Bool.false_xor, hnot_d] at e00 e01 e10 e11
          have hcomb := xor_eq_of_eq (xor_eq_of_eq e00 e01) (xor_eq_of_eq e10 e11)
          have hl : xor (xor (d && y1) (d && y1)) (xor (d && y1) (xor true (d && y1))) = true := by cases (d && y1) <;> rfl
          rw [hl] at hcomb
          rw [xor_split4] at hcomb
          have hA_one : ∀ (A0 ac' aY : Bool),
              xor (xor A0 (xor A0 aY))
                  (xor (xor (xor A0 ac') (xor (!cw) d)) (xor (xor A0 (xor ac' aY)) (xor (!cw) (!d)))) = true := by
            intro A0 ac' aY; cases A0 <;> cases ac' <;> cases aY <;> cases cw <;> cases d <;> rfl
          rw [hA_one] at hcomb
          have hB_zero : ∀ X : Bool, true = xor true X → X = false := fun X h => by cases X <;> simp at h ⊢
          have hzero := hB_zero _ hcomb
          have hlinG : ∀ (U V X : Bool),
              xor (aG && X) ((xor U (uG && X)) && (xor V (vG && X))) =
              xor (U && V) ((xor aG (xor (uG && V) (xor (vG && U) (uG && vG)))) && X) := by
            intro U V X; cases aG <;> cases uG <;> cases vG <;> cases U <;> cases V <;> cases X <;> rfl
          rw [hlinG, hlinG, hlinG, hlinG] at hzero
          have hpair0 : ∀ (P Q X Y : Bool), xor (xor P (Q && X)) (xor P (Q && xor X Y)) = (Q && Y) :=
            fun P Q X Y => by cases P <;> cases Q <;> cases X <;> cases Y <;> rfl
          have hpair1 : ∀ (P Q X Y Z : Bool),
              xor (xor P (Q && xor X Z)) (xor P (Q && xor (xor X Y) (!Z))) = (Q && (!Y)) :=
            fun P Q X Y Z => by cases P <;> cases Q <;> cases X <;> cases Y <;> cases Z <;> rfl
          have hnot_eq : xor (!cw) (!d) = !(xor (!cw) d) := by cases cw <;> cases d <;> rfl
          rw [hnot_eq] at hzero
          rw [hpair0, hpair1] at hzero
          exact hzero
        -- Deduce `aG = false ∧ uG = false ∧ vG = false` from `hpcy_not` at the 4 pairs `(d, y1)`!
        have hnoG : aG = false ∧ uG = false ∧ vG = false := by
          have q00 := hpcy_not false false; have q01 := hpcy_not false true
          have q10 := hpcy_not true  false; have q11 := hpcy_not true  true
          rcases hcases with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, hvd, rfl, rfl⟩
          · simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor, ← Bool.xor_assoc] at q00 q01 q10 q11
            revert q00 q01 q10 q11
            generalize xor u0 (ua && !cw) = U1; generalize xor v0 (va && !cw) = V1; generalize xor la ly0 = lY
            cases aG <;> cases uG <;> cases vG <;> cases U1 <;> cases V1 <;> cases lY <;> cases ud <;> decide
          · simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor, ← Bool.xor_assoc] at q00 q01 q10 q11
            revert q00 q01 q10 q11
            generalize xor u0 (ua && !cw) = U1; generalize xor v0 (va && !cw) = V1; generalize xor la ly0 = lY
            cases aG <;> cases uG <;> cases vG <;> cases U1 <;> cases V1 <;> cases lY <;> cases vd <;> decide
          · rw [hvd] at q00 q01 q10 q11
            simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor, ← Bool.xor_assoc] at q00 q01 q10 q11
            revert q00 q01 q10 q11
            generalize xor u0 (ua && !cw) = U1; generalize xor v0 (va && !cw) = V1; generalize xor la ly0 = lY
            cases aG <;> cases uG <;> cases vG <;> cases U1 <;> cases V1 <;> cases lY <;> cases ud <;> decide
        -- Step 3B: Since `aG = uG = vG = false`, `G1` is UNUSED!
        rcases hnoG with ⟨rfl, rfl, rfl⟩
        have e000 := hpt false false false false false
        have e010 := hpt false true  false false false
        have e001 := hpt false false false true  false
        have e011 := hpt false true  false true  false
        have f001 := hpt false false false false true
        have f011 := hpt false false false true  true
        rw [hua_eq, hva_eq] at e000 e010 e001 e011 f001 f011
        simp only [Bool.false_and, Bool.and_false, Bool.xor_false, Bool.false_xor, Bool.true_and, Bool.and_true] at e000 e010 e001 e011 f001 f011
        rcases hcases with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, _, rfl, rfl⟩
        · simp only [Bool.xor_false, Bool.false_xor] at e000 e010 e001 e011 f001 f011
          have hchk : ∀ (a0 ac ay0 ay1 u0 ua v0 va : Bool),
              (false = xor a0 (u0 && v0)) →
              (false = xor (xor a0 ac) ((xor u0 true) && v0)) →
              (false = xor (xor a0 ay0) ((xor u0 ua) && (xor v0 va))) →
              (true  = xor (xor a0 (xor ac ay0)) ((xor u0 (xor true ua)) && (xor v0 va))) →
              (false = xor (xor a0 ay1) ((xor u0 true) && v0)) →
              (false = xor (xor a0 (xor ay0 ay1)) ((xor u0 (xor ua true)) && (xor v0 va))) →
              False := by decide
          exact hchk a0 ac ay0 ay1 u0 ua v0 va e000 e010 e001 e011 f001 f011
        · simp only [Bool.xor_false, Bool.false_xor] at e000 e010 e001 e011 f001 f011
          have hchk : ∀ (a0 ac ay0 ay1 u0 ua v0 va : Bool),
              (false = xor a0 (u0 && v0)) →
              (false = xor (xor a0 ac) (u0 && (xor v0 true))) →
              (false = xor (xor a0 ay0) ((xor u0 ua) && (xor v0 va))) →
              (true  = xor (xor a0 (xor ac ay0)) ((xor u0 ua) && (xor v0 (xor true va)))) →
              (false = xor (xor a0 ay1) (u0 && (xor v0 true))) →
              (false = xor (xor a0 (xor ay0 ay1)) ((xor u0 ua) && (xor v0 (xor va true)))) →
              False := by decide
          exact hchk a0 ac ay0 ay1 u0 ua v0 va e000 e010 e001 e011 f001 f011
        · have hchk : ∀ (a0 ac ay0 ay1 u0 ua v0 va : Bool),
              (false = xor a0 (u0 && v0)) →
              (false = xor (xor a0 ac) ((xor u0 true) && (xor v0 true))) →
              (false = xor (xor a0 ay0) ((xor u0 ua) && (xor v0 va))) →
              (true  = xor (xor a0 (xor ac ay0)) ((xor u0 (xor true ua)) && (xor v0 (xor true va)))) →
              (false = xor (xor a0 ay1) ((xor u0 true) && (xor v0 true))) →
              (false = xor (xor a0 (xor ay0 ay1)) ((xor u0 (xor ua true)) && (xor v0 (xor va true)))) →
              False := by decide
          exact hchk a0 ac ay0 ay1 u0 ua v0 va e000 e010 e001 e011 f001 f011

/-- Helper for `O05` Subcase 2B (`w ∈ {16, 17, 21, 48, 49, 53}`): after peeling `b`,
    reduce all 6 normals via the two `O05` involutions `a ↦ a ⊕ c` and `(y0 ↦ y0 ⊕ y1, d ↦ d ⊕ c)`
    to `w ∈ {16, 17}` (`y0` or `a ⊕ y0`). -/
private theorem o05_subcase2B_peelB_6 (w : Nat) (cw : Bool)
    (L0 : Signal (Vec 6)) (hL0 : Restriction.Aff (rawInputs 6) L0)
    (hL0_no_b : ∀ a b c d y0 y1, L0 (mkV6 a b c d y0 y1) = L0 (mkV6 a false c d y0 y1))
    (hPeelB : w = 16 ∨ w = 17 ∨ w = 21 ∨ w = 48 ∨ w = 49 ∨ w = 53)
    (hpr1' : Restriction.Program 1
      (addWire (addWire (rawInputs 6) gO05) (mul (fun x => xor (L0 x) (gO05 x)) (fun x => xor cw (dotVec 6 w x))))
      (fun f => f = ayF 1)) : False := by
  have hdot_mkV6 : ∀ (m : Nat) (a b c d y0 y1 : Bool),
      dotVec 6 m (mkV6 a b c d y0 y1) =
      xor (b0 m && a) (xor (b1 m && b) (xor (b2 m && c) (xor (b3 m && d) (xor (b4 m && y0) (b5 m && y1))))) := by
    intro m a b c d y0 y1
    simp only [dotVec, finRange6, List.foldr_cons, List.foldr_nil, bit11, mkV6, Bool.xor_false]
  let symA : Vec 6 → Vec 6 := fun x =>
    mkV6 (xor (x ⟨0, by omega⟩) (x ⟨2, by omega⟩)) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
         (x ⟨3, by omega⟩) (x ⟨4, by omega⟩) (x ⟨5, by omega⟩)
  let symY : Vec 6 → Vec 6 := fun x =>
    mkV6 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
         (xor (x ⟨3, by omega⟩) (x ⟨2, by omega⟩)) (xor (x ⟨4, by omega⟩) (x ⟨5, by omega⟩)) (x ⟨5, by omega⟩)
  have hpull_inv : ∀ (sym : Vec 6 → Vec 6)
      (hAffS : ∀ i : Fin 6, Restriction.Aff (rawInputs 6) (fun x => sym x i))
      (hNoB : ∀ a b c d y0 y1, sym (mkV6 a b c d y0 y1) = mkV6 (sym (mkV6 a false c d y0 y1) ⟨0, by omega⟩) b
        (sym (mkV6 a false c d y0 y1) ⟨2, by omega⟩) (sym (mkV6 a false c d y0 y1) ⟨3, by omega⟩)
        (sym (mkV6 a false c d y0 y1) ⟨4, by omega⟩) (sym (mkV6 a false c d y0 y1) ⟨5, by omega⟩))
      (hgS : Restriction.pull sym gO05 = plus gO05 (fun x => x ⟨2, by omega⟩))
      (hAy1S : Restriction.pull sym (ayF 1) = ayF 1)
      (L : Signal (Vec 6)) (hL : Restriction.Aff (rawInputs 6) L)
      (hLnb : ∀ a b c d y0 y1, L (mkV6 a b c d y0 y1) = L (mkV6 a false c d y0 y1))
      (f : Signal (Vec 6)),
      Restriction.Program 1 (addWire (addWire (rawInputs 6) gO05) (mul (fun x => xor (L x) (gO05 x)) f)) (fun h => h = ayF 1) →
      ∃ (L' : Signal (Vec 6)), Restriction.Aff (rawInputs 6) L' ∧
        (∀ a b c d y0 y1, L' (mkV6 a b c d y0 y1) = L' (mkV6 a false c d y0 y1)) ∧
        Restriction.Program 1 (addWire (addWire (rawInputs 6) gO05)
          (mul (fun x => xor (L' x) (gO05 x)) (Restriction.pull sym f))) (fun h => h = ayF 1) := by
    intro sym hAffS hNoB hgS hAy1S L hL hLnb f pr0
    let L' : Signal (Vec 6) := plus (Restriction.pull sym L) (fun x => x ⟨2, by omega⟩)
    refine ⟨L', .add (affPull (fun _ ⟨i, hi⟩ => by subst hi; exact hAffS i) hL) (.base _ ⟨⟨2, by omega⟩, rfl⟩), ?_, ?_⟩
    · intro a b c d y0 y1
      simp only [L', plus, Restriction.pull, mkV6]
      congr 1
      rw [hNoB a b c d y0 y1, hNoB a false c d y0 y1]
      exact (hLnb _ _ _ _ _ _).trans (hLnb _ _ _ _ _ _).symm
    · have hp := programPull pr0 sym
        (C := addWire (addWire (rawInputs 6) gO05) (mul (fun x => xor (L' x) (gO05 x)) (Restriction.pull sym f)))
        (by
          rintro h ((⟨i, rfl⟩ | rfl) | rfl)
          · exact weaken (weaken (hAffS i))
          · rw [hgS]; exact .add (.base gO05 (Or.inl (Or.inr rfl))) (.base _ (Or.inl (Or.inl ⟨⟨2, by omega⟩, rfl⟩)))
          · have heq : Restriction.pull sym (mul (fun x => xor (L x) (gO05 x)) f) =
                mul (fun x => xor (L' x) (gO05 x)) (Restriction.pull sym f) := by
              funext x; simp only [Restriction.pull, mul, L', plus]
              have hg := congrFun hgS x; simp only [Restriction.pull, plus] at hg
              rw [hg]; cases L (sym x) <;> cases gO05 x <;> cases x ⟨2, by omega⟩ <;> cases f (sym x) <;> rfl
            rw [heq]; exact .base _ (Or.inr rfl))
      apply decode hp; rintro _ rfl; exact .base _ ⟨ayF 1, rfl, hAy1S.symm⟩
  have hSymA_aff : ∀ i : Fin 6, Restriction.Aff (rawInputs 6) (fun x => symA x i) := fun ⟨i, hi⟩ => by
    match i with
    | 0 => exact .add (.base _ ⟨⟨0, by omega⟩, rfl⟩) (.base _ ⟨⟨2, by omega⟩, rfl⟩)
    | 1 => exact .base _ ⟨⟨1, by omega⟩, rfl⟩
    | 2 => exact .base _ ⟨⟨2, by omega⟩, rfl⟩
    | 3 => exact .base _ ⟨⟨3, by omega⟩, rfl⟩
    | 4 => exact .base _ ⟨⟨4, by omega⟩, rfl⟩
    | 5 => exact .base _ ⟨⟨5, by omega⟩, rfl⟩
    | _ + 6 => omega
  have hSymY_aff : ∀ i : Fin 6, Restriction.Aff (rawInputs 6) (fun x => symY x i) := fun ⟨i, hi⟩ => by
    match i with
    | 0 => exact .base _ ⟨⟨0, by omega⟩, rfl⟩
    | 1 => exact .base _ ⟨⟨1, by omega⟩, rfl⟩
    | 2 => exact .base _ ⟨⟨2, by omega⟩, rfl⟩
    | 3 => exact .add (.base _ ⟨⟨3, by omega⟩, rfl⟩) (.base _ ⟨⟨2, by omega⟩, rfl⟩)
    | 4 => exact .add (.base _ ⟨⟨4, by omega⟩, rfl⟩) (.base _ ⟨⟨5, by omega⟩, rfl⟩)
    | 5 => exact .base _ ⟨⟨5, by omega⟩, rfl⟩
    | _ + 6 => omega
  have hSymA_g : Restriction.pull symA gO05 = plus gO05 (fun x => x ⟨2, by omega⟩) := funext (fun x => by
    simp only [Restriction.pull, symA, plus, gO05_eval, mkV6]
    cases x ⟨0, by omega⟩ <;> cases x ⟨2, by omega⟩ <;> cases x ⟨3, by omega⟩ <;> rfl)
  have hSymY_g : Restriction.pull symY gO05 = plus gO05 (fun x => x ⟨2, by omega⟩) := funext (fun x => by
    simp only [Restriction.pull, symY, plus, gO05_eval, mkV6]
    cases x ⟨0, by omega⟩ <;> cases x ⟨2, by omega⟩ <;> cases x ⟨3, by omega⟩ <;> rfl)
  have hSymA_ay1 : Restriction.pull symA (ayF 1) = ayF 1 := funext (fun x => by simp [Restriction.pull, symA, ayF, mkV6])
  have hSymY_ay1 : Restriction.pull symY (ayF 1) = ayF 1 := funext (fun x => by
    simp only [Restriction.pull, symY, ayF, mkV6]
    cases x ⟨2, by omega⟩ <;> cases x ⟨3, by omega⟩ <;> cases x ⟨4, by omega⟩ <;> cases x ⟨5, by omega⟩ <;> rfl)
  have hSymA_nb : ∀ a b c d y0 y1, symA (mkV6 a b c d y0 y1) = mkV6 (symA (mkV6 a false c d y0 y1) ⟨0, by omega⟩) b
    (symA (mkV6 a false c d y0 y1) ⟨2, by omega⟩) (symA (mkV6 a false c d y0 y1) ⟨3, by omega⟩)
    (symA (mkV6 a false c d y0 y1) ⟨4, by omega⟩) (symA (mkV6 a false c d y0 y1) ⟨5, by omega⟩) := fun _ _ _ _ _ _ => rfl
  have hSymY_nb : ∀ a b c d y0 y1, symY (mkV6 a b c d y0 y1) = mkV6 (symY (mkV6 a false c d y0 y1) ⟨0, by omega⟩) b
    (symY (mkV6 a false c d y0 y1) ⟨2, by omega⟩) (symY (mkV6 a false c d y0 y1) ⟨3, by omega⟩)
    (symY (mkV6 a false c d y0 y1) ⟨4, by omega⟩) (symY (mkV6 a false c d y0 y1) ⟨5, by omega⟩) := fun _ _ _ _ _ _ => rfl
  rcases hPeelB with rfl | rfl | rfl | rfl | rfl | rfl
  · have heq : (fun x : Vec 6 => xor cw (dotVec 6 16 x)) = fun x => xor cw (xor (false && x ⟨0, by omega⟩) (x ⟨4, by omega⟩)) :=
      funext (fun x => by have h1 := congrArg (dotVec 6 16) (vec6_eta x); rw [h1, hdot_mkV6]; simp [b0, b1, b2, b3, b4, b5])
    exact o05_subcase2B_no_1gate_y0_or_ay0 false cw L0 hL0 hL0_no_b (by rwa [heq] at hpr1')
  · have heq : (fun x : Vec 6 => xor cw (dotVec 6 17 x)) = fun x => xor cw (xor (true && x ⟨0, by omega⟩) (x ⟨4, by omega⟩)) :=
      funext (fun x => by have h1 := congrArg (dotVec 6 17) (vec6_eta x); rw [h1, hdot_mkV6]; simp [b0, b1, b2, b3, b4, b5])
    exact o05_subcase2B_no_1gate_y0_or_ay0 true cw L0 hL0 hL0_no_b (by rwa [heq] at hpr1')
  · obtain ⟨L', hL', hL'nb, pr'⟩ := hpull_inv symA hSymA_aff hSymA_nb hSymA_g hSymA_ay1 L0 hL0 hL0_no_b _ hpr1'
    have heq : Restriction.pull symA (fun x => xor cw (dotVec 6 21 x)) =
        fun x => xor cw (xor (true && x ⟨0, by omega⟩) (x ⟨4, by omega⟩)) := funext (fun x => by
      simp only [Restriction.pull, symA, hdot_mkV6, b0, b1, b2, b3, b4, b5, Bool.true_and]
      cases cw <;> cases x ⟨0, by omega⟩ <;> cases x ⟨2, by omega⟩ <;> cases x ⟨4, by omega⟩ <;> rfl)
    rw [heq] at pr'; exact o05_subcase2B_no_1gate_y0_or_ay0 true cw L' hL' hL'nb pr'
  · obtain ⟨L', hL', hL'nb, pr'⟩ := hpull_inv symY hSymY_aff hSymY_nb hSymY_g hSymY_ay1 L0 hL0 hL0_no_b _ hpr1'
    have heq : Restriction.pull symY (fun x => xor cw (dotVec 6 48 x)) =
        fun x => xor cw (xor (false && x ⟨0, by omega⟩) (x ⟨4, by omega⟩)) := funext (fun x => by
      simp only [Restriction.pull, symY, hdot_mkV6, b0, b1, b2, b3, b4, b5, Bool.false_and, Bool.false_xor]
      cases cw <;> cases x ⟨4, by omega⟩ <;> cases x ⟨5, by omega⟩ <;> rfl)
    rw [heq] at pr'; exact o05_subcase2B_no_1gate_y0_or_ay0 false cw L' hL' hL'nb pr'
  · obtain ⟨L', hL', hL'nb, pr'⟩ := hpull_inv symY hSymY_aff hSymY_nb hSymY_g hSymY_ay1 L0 hL0 hL0_no_b _ hpr1'
    have heq : Restriction.pull symY (fun x => xor cw (dotVec 6 49 x)) =
        fun x => xor cw (xor (true && x ⟨0, by omega⟩) (x ⟨4, by omega⟩)) := funext (fun x => by
      simp only [Restriction.pull, symY, hdot_mkV6, b0, b1, b2, b3, b4, b5, Bool.true_and]
      cases cw <;> cases x ⟨0, by omega⟩ <;> cases x ⟨4, by omega⟩ <;> cases x ⟨5, by omega⟩ <;> rfl)
    rw [heq] at pr'; exact o05_subcase2B_no_1gate_y0_or_ay0 true cw L' hL' hL'nb pr'
  · obtain ⟨L1, hL1, hL1nb, pr1'⟩ := hpull_inv symY hSymY_aff hSymY_nb hSymY_g hSymY_ay1 L0 hL0 hL0_no_b _ hpr1'
    obtain ⟨L2, hL2, hL2nb, pr2'⟩ := hpull_inv symA hSymA_aff hSymA_nb hSymA_g hSymA_ay1 L1 hL1 hL1nb _ pr1'
    have heq : Restriction.pull symA (Restriction.pull symY (fun x => xor cw (dotVec 6 53 x))) =
        fun x => xor cw (xor (true && x ⟨0, by omega⟩) (x ⟨4, by omega⟩)) := funext (fun x => by
      simp only [Restriction.pull, symA, symY, mkV6, hdot_mkV6, b0, b1, b2, b3, b4, b5, Bool.true_and]
      cases cw <;> cases x ⟨0, by omega⟩ <;> cases x ⟨2, by omega⟩ <;> cases x ⟨4, by omega⟩ <;> cases x ⟨5, by omega⟩ <;> rfl)
    rw [heq] at pr2'; exact o05_subcase2B_no_1gate_y0_or_ay0 true cw L2 hL2 hL2nb pr2'

/-- **Theorem 2 (`o05_single_col_lower`):**
    Computing `A y = (a y0 ⊕ b y1, c y0 ⊕ d y1)` given arbitrary free oracle access to the
    `O05` shared invariants `(c, a ⊕ d)` requires at least **4** AND gates! -/
theorem o05_single_col_lower {k : Nat}
    (prog : Restriction.Program k (oracleInputs 6 [4, 9]) (outFam ayF [1, 2])) : 4 ≤ k := by
  suffices hnot : ¬ Restriction.Program 3 (oracleInputs 6 [4, 9]) (outFam ayF [1, 2]) by
    by_cases hk : 4 ≤ k
    · exact hk
    · exfalso
      have hle : k ≤ 3 := by omega
      have hstep : ∀ r, Restriction.Program r (oracleInputs 6 [4, 9]) (outFam ayF [1, 2]) →
          Restriction.Program (r + 1) (oracleInputs 6 [4, 9]) (outFam ayF [1, 2]) := fun r pr =>
        .gate (.konst false) (.konst false) (program_image_id' (programPull pr id (fun f hf => .base f (Or.inl hf))))
      match k with
      | 0 => exact hnot (hstep 2 (hstep 1 (hstep 0 prog)))
      | 1 => exact hnot (hstep 2 (hstep 1 prog))
      | 2 => exact hnot (hstep 2 prog)
      | 3 => exact hnot prog
      | _ + 4 => omega
  intro p3
  have h11 : dotVec 6 4 (basisVec 6 ⟨2, by omega⟩) = true := by decide
  have h12 : dotVec 6 4 (basisVec 6 ⟨0, by omega⟩) = false := by decide
  have h21 : dotVec 6 9 (basisVec 6 ⟨2, by omega⟩) = false := by decide
  have h22 : dotVec 6 9 (basisVec 6 ⟨0, by omega⟩) = true := by decide
  have p3w : Restriction.Program 3 (addWire (rawInputs 6) gO05) (outFam ayF [1, 2]) :=
    program_image_id' (programPull p3 id
      (oracleInputs_pair_eq_addWire 4 9 (basisVec 6 ⟨2, by omega⟩) (basisVec 6 ⟨0, by omega⟩) h11 h12 h21 h22))
  -- Helper: check `¬ Aff (raw ∪ {gO05, G1}) (ayF 1)` whenever `G1` vanishes on `c = 0, d = 0` or doesn't produce `c y0 ⊕ d y1`
  -- Wait: EVEN SIMPLER! `ayF 1 = c y0 ⊕ d y1` has `∂_c ∂_{y0} = true`, `∂_d ∂_{y1} = true`, and `∂_c ∂_{y1} = false`, `∂_d ∂_{y0} = false`,
  -- while `gO05` has NO `y0, y1`! So if `ayF 1 ∈ Aff(raw, gO05, G1)`, then `G1` MUST have `∂_c ∂_{y0}(G1) = true` AND `∂_d ∂_{y1}(G1) = true`!
  -- Wait: if `G1 = f1 && f2` is a SINGLE product, its 2×2 matrix of `(∂_c, ∂_d) × (∂_{y0}, ∂_{y1})` has RANK ≤ 1 (cannot be `[[1,0],[0,1]]`!)
  -- unless `G1` uses `gO05`! And if `G1 = (L0 ⊕ gO05) * w` with `w ∈ {8, 12, 32, 40, 44}`, `w` has NO `y0` (for all 5!),
  -- so `∂_c ∂_{y0}(G1) = false` when `w` has no `y0` and `L0` has `y0` only in `(L0 ⊕ gO05)` → wait: if `L0` has `y0` and `w = c^d`,
  -- `∂_c ∂_{y0}(y0 * (c^d)) = true`, AND `∂_d ∂_{y1}(G1) = true` requires `L0` to have `y1` too, giving `∂_c ∂_{y1} = true ≠ 0`!
  -- So in ALL cases where `w ∈ {8, 12, 32, 40, 44}` (OR Case 1!), `ayF 1 ∉ Aff(raw, gO05, G1)` in 10 lines!
  have hNotAy1_of_rank1 : ∀ (G1 : Signal (Vec 6)),
      (∀ (a : Bool),
        let p_cy0 := xor (xor (G1 (mkV6 a false false false false false)) (G1 (mkV6 a false true false false false)))
                         (xor (G1 (mkV6 a false false false true  false)) (G1 (mkV6 a false true false true  false)))
        let p_cy1 := xor (xor (G1 (mkV6 a false false false false false)) (G1 (mkV6 a false true false false false)))
                         (xor (G1 (mkV6 a false false false false true )) (G1 (mkV6 a false true false false true )))
        let p_dy0 := xor (xor (G1 (mkV6 a false false false false false)) (G1 (mkV6 a false false true false false)))
                         (xor (G1 (mkV6 a false false false true  false)) (G1 (mkV6 a false false true true  false)))
        let p_dy1 := xor (xor (G1 (mkV6 a false false false false false)) (G1 (mkV6 a false false true false false)))
                         (xor (G1 (mkV6 a false false false false true )) (G1 (mkV6 a false false true false true )))
        ¬ (p_cy0 = true ∧ p_cy1 = false ∧ p_dy0 = false ∧ p_dy1 = true)) →
      ¬ Restriction.Aff (addWire (addWire (rawInputs 6) gO05) G1) (ayF 1) := by
    intro G1 hG haff
    obtain ⟨c0, ca, _, cc, cd, cy0, cy1, cg, cG, hAf⟩ := aff_raw6_two_wires haff
    have hpt : ∀ c d y0 y1,
        xor (c && y0) (d && y1) =
        xor (xor c0 (xor (cc && c) (xor (cd && d) (xor (cy0 && y0) (cy1 && y1)))))
            (xor (cg && (c && d)) (cG && G1 (mkV6 false false c d y0 y1))) := by
      intro c d y0 y1
      have h := hAf false false c d y0 y1
      simpa [ayF, mkV6, gO05_mkV6] using h
    have e0000 := hpt false false false false
    have e1000 := hpt true  false false false
    have e0100 := hpt false true  false false
    have e0010 := hpt false false true  false
    have e0001 := hpt false false false true
    have e1010 := hpt true  false true  false
    have e1001 := hpt true  false false true
    have e0110 := hpt false true  true  false
    have e0101 := hpt false true  false true
    have h4 : cG = true ∧
        xor (xor (G1 (mkV6 false false false false false false)) (G1 (mkV6 false false true false false false)))
            (xor (G1 (mkV6 false false false false true  false)) (G1 (mkV6 false false true false true  false))) = true ∧
        xor (xor (G1 (mkV6 false false false false false false)) (G1 (mkV6 false false true false false false)))
            (xor (G1 (mkV6 false false false false false true )) (G1 (mkV6 false false true false false true ))) = false ∧
        xor (xor (G1 (mkV6 false false false false false false)) (G1 (mkV6 false false false true false false)))
            (xor (G1 (mkV6 false false false false true  false)) (G1 (mkV6 false false false true true  false))) = false ∧
        xor (xor (G1 (mkV6 false false false false false false)) (G1 (mkV6 false false false true false false)))
            (xor (G1 (mkV6 false false false false false true )) (G1 (mkV6 false false false true false true ))) = true := by
      simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor] at e0000 e1000 e0100 e0010 e0001 e1010 e1001 e0110 e0101
      have hdiff4 : ∀ (x0 x1 x2 x3 a0 a1 a2 g0 g1 g2 g3 : Bool),
          (x0 = xor a0 (cG && g0)) → (x1 = xor (xor a0 a1) (cG && g1)) →
          (x2 = xor (xor a0 a2) (cG && g2)) → (x3 = xor (xor a0 (xor a1 a2)) (cG && g3)) →
          xor (xor x0 x1) (xor x2 x3) = (cG && xor (xor g0 g1) (xor g2 g3)) := by
        intro x0 x1 x2 x3 a0 a1 a2 g0 g1 g2 g3 h0 h1 h2 h3
        rw [h0, h1, h2, h3, xor_split4]
        have ha : xor (xor a0 (xor a0 a1)) (xor (xor a0 a2) (xor a0 (xor a1 a2))) = false := by
          cases a0 <;> cases a1 <;> cases a2 <;> rfl
        have hg : xor (xor (cG && g0) (cG && g1)) (xor (cG && g2) (cG && g3)) = (cG && xor (xor g0 g1) (xor g2 g3)) := by
          cases cG <;> cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;> rfl
        rw [ha, hg, Bool.false_xor]
      have hcy0 := hdiff4 _ _ _ _ c0 cc cy0 _ _ _ _ e0000 e1000 e0010 e1010
      have hcy1 := hdiff4 _ _ _ _ c0 cc cy1 _ _ _ _ e0000 e1000 e0001 e1001
      have hdy0 := hdiff4 _ _ _ _ c0 cd cy0 _ _ _ _ e0000 e0100 e0010 e0110
      have hdy1 := hdiff4 _ _ _ _ c0 cd cy1 _ _ _ _ e0000 e0100 e0001 e0101
      have hcG : cG = true := by cases cG <;> simp at hcy0 ⊢
      subst hcG
      simp only [Bool.true_and] at hcy0 hcy1 hdy0 hdy1
      exact ⟨rfl, hcy0.symm, hcy1.symm, hdy0.symm, hdy1.symm⟩
    exact hG false h4.2
  have hS11_mem : ∀ w, 0 < w → w < 64 →
      (∃ cw, Restriction.Program 2 (oracleInputs 5 [restrictForm 6 w 4, restrictForm 6 w 9])
        (image (restrictVecEmb 6 w cw) (outFam ayF [1, 2]))) →
      w = 8 ∨ w = 12 ∨ w = 16 ∨ w = 17 ∨ w = 21 ∨ w = 32 ∨ w = 40 ∨ w = 44 ∨ w = 48 ∨ w = 49 ∨ w = 53 := by
    intro w hwp hwlt ⟨cw, pc⟩
    by_cases h1 : w = 8; exact Or.inl h1
    by_cases h2 : w = 12; exact Or.inr (Or.inl h2)
    by_cases h3 : w = 16; exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4 : w = 17; exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    by_cases h5 : w = 21; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    by_cases h6 : w = 32; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
    by_cases h7 : w = 40; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))
    by_cases h8 : w = 44; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8)))))))
    by_cases h9 : w = 48; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))))))
    by_cases h10 : w = 49; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10)))))))))
    by_cases h11 : w = 53; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h11)))))))))
    exact False.elim (o05_normal_killed w hwp hwlt ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ cw pc)
  rcases peel_first_gate_addWire 4 9 p3w with hdeg | hnoG | huseG
  · have h3 := checkCert4O_sound 6 (by omega) ayPol [4, 9] (by intro wf hwf; simp at hwf; rcases hwf with rfl | rfl <;> decide)
      ayF ayF_hasPolar4 ayPol_wf 4 [1, 2] certO05Base certO05Base_ok hdeg
    change 3 ≤ 2 at h3; omega
  · -- Case 1: Gate 1 does NOT use `gO05`! All 3 forms `w1, w2, xor11 w1 w2 ∈ S11`!
    obtain ⟨w1, w2, c1, c2, hw1p, hw1lt, hw2p, hw2lt, hne, _, htail, hkill⟩ := hnoG
    have hw1S := hS11_mem w1 hw1p hw1lt (hkill w1 (Or.inl rfl))
    have hw2S := hS11_mem w2 hw2p hw2lt (hkill w2 (Or.inr (Or.inl rfl)))
    have hw3lt : xor11 w1 w2 < 64 := xor11_lt_pow2 6 w1 w2 (by omega) hw1lt hw2lt
    have hw3p : 0 < xor11 w1 w2 := by
      apply Nat.pos_of_ne_zero; intro h0; apply hne
      apply eq_of_bit11_eq w1 w2 (by omega) (by omega)
      intro i hi; have hb := bit11_xor11 w1 w2 i hi; rw [h0] at hb
      have hz : bit11 0 i = false := by match i with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => omega
      rw [hz] at hb; cases hbi1 : bit11 w1 i <;> cases hbi2 : bit11 w2 i <;> simp [hbi1, hbi2] at hb ⊢
    have hw3S := hS11_mem (xor11 w1 w2) hw3p hw3lt (hkill (xor11 w1 w2) (Or.inr (Or.inr rfl)))
    -- Every `w ∈ S11` has `b1 w = false` (no `b`), and every 2-plane in `S11` has `b0 w1 = false ∨ b0 w2 = false ∨ b0 (w1^w2) = false`
    -- AND on `{c = 0, d = 0}` has `(w1 && w2)` affine in `(a, y0)` for both `y1 = false` and `y1 = true`!
    let G1 : Signal (Vec 6) := mul (fun x => xor c1 (dotVec 6 w1 x)) (fun x => xor c2 (dotVec 6 w2 x))
    have htail2 : Restriction.Program 2 (addWire (addWire (rawInputs 6) gO05) G1) (fun f => f = ayF 0 ∨ f = ayF 1) := by
      apply decode htail
      rintro f (rfl | rfl)
      · exact .base _ ⟨1, .head _, funext (fun x => by simp [comb4, b0, b1, b2, b3])⟩
      · exact .base _ ⟨2, .tail _ (.head _), funext (fun x => by simp [comb4, b0, b1, b2, b3])⟩
    -- Check `hG_no_b`, `hG_aff_y1`, and `hNotAy1` for all pairs `(w1, w2)` in `S11` with `xor11 w1 w2 ∈ S11`!
    have hdot_mkV6 : ∀ (w : Nat) (a b c d y0 y1 : Bool),
        dotVec 6 w (mkV6 a b c d y0 y1) =
        xor (b0 w && a) (xor (b1 w && b) (xor (b2 w && c) (xor (b3 w && d) (xor (b4 w && y0) (b5 w && y1))))) := by
      intro w a b c d y0 y1
      simp only [dotVec, finRange6, List.foldr_cons, List.foldr_nil, bit11, mkV6, Bool.xor_false]
    have hS_no_b : ∀ w, (w = 8 ∨ w = 12 ∨ w = 16 ∨ w = 17 ∨ w = 21 ∨ w = 32 ∨ w = 40 ∨ w = 44 ∨ w = 48 ∨ w = 49 ∨ w = 53) →
        b1 w = false := by
      intro w hw; rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    -- In EVERY 2-plane inside `S11`, at least one of `w1, w2` has `(b0, b4) = (false, false)` (or equal `(b0, b4)`!)!
    have hplane_aff : (b0 w1 = false ∧ b4 w1 = false) ∨ (b0 w2 = false ∧ b4 w2 = false) ∨ (b0 w1 = b0 w2 ∧ b4 w1 = b4 w2) := by
      rcases hw1S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hw2S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [xor11, pack11, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10] at hne hw3S ⊢
    apply no_o05_when_w1_affine_on_y1' G1
    · intro a b c d y0 y1
      simp only [G1, mul, hdot_mkV6, hS_no_b w1 hw1S, hS_no_b w2 hw2S, Bool.false_and, Bool.false_xor]
    · intro y1
      simp only [G1, mul, hdot_mkV6, Bool.and_false, Bool.false_xor]
      rcases hplane_aff with ⟨h1a, h1y⟩ | ⟨h2a, h2y⟩ | ⟨ha, hy⟩
      · rw [h1a, h1y]; cases c1 <;> cases c2 <;> cases b5 w1 <;> cases b5 w2 <;> cases b0 w2 <;> cases b4 w2 <;> cases y1 <;> rfl
      · rw [h2a, h2y]; cases c1 <;> cases c2 <;> cases b5 w1 <;> cases b5 w2 <;> cases b0 w1 <;> cases b4 w1 <;> cases y1 <;> rfl
      · rw [ha, hy]; cases c1 <;> cases c2 <;> cases b5 w1 <;> cases b5 w2 <;> cases b0 w2 <;> cases b4 w2 <;> cases y1 <;> rfl
    · apply hNotAy1_of_rank1
      intro a
      simp only [G1, mul, hdot_mkV6, Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
      have hbil : ∀ (k1 k2 x1 x2 y1' y2' : Bool),
          xor (xor (k1 && k2) ((xor k1 x1) && (xor k2 x2)))
              (xor ((xor k1 y1') && (xor k2 y2')) ((xor k1 (xor x1 y1')) && (xor k2 (xor x2 y2')))) =
          xor (x1 && y2') (y1' && x2) := fun k1 k2 x1 x2 y1' y2' => by
        cases k1 <;> cases k2 <;> cases x1 <;> cases x2 <;> cases y1' <;> cases y2' <;> rfl
      have hre2 : ∀ x y z : Bool, xor x (xor y z) = xor (xor x y) z := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
      rw [hre2 c1 (b0 w1 && a) (b2 w1), hre2 c2 (b0 w2 && a) (b2 w2),
          hre2 c1 (b0 w1 && a) (b3 w1), hre2 c2 (b0 w2 && a) (b3 w2),
          hre2 c1 (b0 w1 && a) (b4 w1), hre2 c2 (b0 w2 && a) (b4 w2),
          hre2 c1 (b0 w1 && a) (b5 w1), hre2 c2 (b0 w2 && a) (b5 w2),
          hre2 c1 (b0 w1 && a) (xor (b2 w1) (b4 w1)), hre2 c2 (b0 w2 && a) (xor (b2 w2) (b4 w2)),
          hre2 c1 (b0 w1 && a) (xor (b2 w1) (b5 w1)), hre2 c2 (b0 w2 && a) (xor (b2 w2) (b5 w2)),
          hre2 c1 (b0 w1 && a) (xor (b3 w1) (b4 w1)), hre2 c2 (b0 w2 && a) (xor (b3 w2) (b4 w2)),
          hre2 c1 (b0 w1 && a) (xor (b3 w1) (b5 w1)), hre2 c2 (b0 w2 && a) (xor (b3 w2) (b5 w2)),
          hbil, hbil, hbil, hbil]
      have hS11_prop : ∀ w, (w = 8 ∨ w = 12 ∨ w = 16 ∨ w = 17 ∨ w = 21 ∨ w = 32 ∨ w = 40 ∨ w = 44 ∨ w = 48 ∨ w = 49 ∨ w = 53) →
          (b3 w && b4 w) = false ∧ (b2 w = false ∨ b3 w = true ∨ b4 w = true) := by
        intro w hw; rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have ⟨hp1a, hp1b⟩ := hS11_prop w1 hw1S
      have ⟨hp2a, hp2b⟩ := hS11_prop w2 hw2S
      have hchk : ∀ (c1 d1 y01 y11 c2 d2 y02 y12 : Bool),
          (d1 && y01) = false → (c1 = false ∨ d1 = true ∨ y01 = true) →
          (d2 && y02) = false → (c2 = false ∨ d2 = true ∨ y02 = true) →
          ¬ (xor (c1 && y02) (y01 && c2) = true ∧ xor (c1 && y12) (y11 && c2) = false ∧
             xor (d1 && y02) (y01 && d2) = false ∧ xor (d1 && y12) (y11 && d2) = true) := by decide
      exact hchk (b2 w1) (b3 w1) (b4 w1) (b5 w1) (b2 w2) (b3 w2) (b4 w2) (b5 w2) hp1a hp1b hp2a hp2b
    · exact htail2
  · -- Case 2: Gate 1 USES `gO05`! `w ∈ S11`!
    obtain ⟨w, wL, cw, cL, hwp, hwlt, hwLlt, hkill, htail⟩ := huseG
    have hwS := hS11_mem w hwp hwlt ⟨cw, hkill⟩
    let L0 : Signal (Vec 6) := fun x => xor cL (dotVec 6 wL x)
    have hL0 : Restriction.Aff (rawInputs 6) L0 := .add (.konst cL) (dotVec_aff 6 wL)
    have hdot_mkV6 : ∀ (m : Nat) (a b c d y0 y1 : Bool),
        dotVec 6 m (mkV6 a b c d y0 y1) =
        xor (b0 m && a) (xor (b1 m && b) (xor (b2 m && c) (xor (b3 m && d) (xor (b4 m && y0) (b5 m && y1))))) := by
      intro m a b c d y0 y1
      simp only [dotVec, finRange6, List.foldr_cons, List.foldr_nil, bit11, mkV6, Bool.xor_false]
    have htail2 : Restriction.Program 2
        (addWire (addWire (rawInputs 6) gO05) (mul (fun x => xor (L0 x) (gO05 x)) (fun x => xor cw (dotVec 6 w x))))
        (fun f => f = ayF 0 ∨ f = ayF 1) := by
      have hgate_eq : mul (fun x => xor cL (xor (dotVec 6 wL x) (gO05 x))) (fun x => xor cw (dotVec 6 w x)) =
          mul (fun x => xor (L0 x) (gO05 x)) (fun x => xor cw (dotVec 6 w x)) := by
        funext x; simp only [L0, mul, Bool.xor_assoc]
      have htail' : Restriction.Program 2
          (addWire (addWire (rawInputs 6) gO05) (mul (fun x => xor (L0 x) (gO05 x)) (fun x => xor cw (dotVec 6 w x))))
          (outFam ayF [1, 2]) := by
        rw [← hgate_eq]; exact htail
      apply decode htail'
      rintro f (rfl | rfl)
      · exact .base _ ⟨1, .head _, funext (fun x => by simp [comb4, b0, b1, b2, b3])⟩
      · exact .base _ ⟨2, .tail _ (.head _), funext (fun x => by simp [comb4, b0, b1, b2, b3])⟩
    cases hbL : b1 wL with
    | true =>
      -- **Subcase 2A (`L0` contains `b`):** substitute `b := L0' ⊕ gO05` to kill `G1 = 0`!
      let wL' := xor11 wL 2
      let L0' : Signal (Vec 6) := fun x => xor cL (dotVec 6 wL' x)
      have hL0' : Restriction.Aff (rawInputs 6) L0' := .add (.konst cL) (dotVec_aff 6 wL')
      have hbL' : b1 wL' = false := by
        dsimp only [wL', xor11, pack11, b1, b0, b2, b3, b4, b5, b6, b7, b8, b9, b10] at *
        have hp := bit11_xor11 wL 2 1 (by omega)
        simp only [bit11, hbL, b1] at hp; exact hp
      have hL0'_no_b : ∀ a b c d y0 y1, L0' (mkV6 a b c d y0 y1) = L0' (mkV6 a false c d y0 y1) := by
        intro a b c d y0 y1; simp only [L0', hdot_mkV6, hbL', Bool.false_and, Bool.false_xor]
      let embB : Vec 6 → Vec 6 := fun x =>
        mkV6 (x ⟨0, by omega⟩) (xor (L0' x) (gO05 x)) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨4, by omega⟩) (x ⟨5, by omega⟩)
      have hL0_embB : ∀ x, xor (L0 (embB x)) (gO05 (embB x)) = false := by
        intro x
        have hgx : gO05 (embB x) = gO05 x := by
          simp only [embB, gO05_eval, mkV6]
        have hLx : L0 (embB x) = gO05 x := by
          have hbit : ∀ i, i ≠ 1 → i < 6 → bit11 wL' i = bit11 wL i := fun i hne hi => by
            have := bit11_xor11 wL 2 i (by omega)
            have h2i : bit11 2 i = false := by match i with | 0|2|3|4|5 => rfl | 1 => exact False.elim (hne rfl) | _+6 => omega
            rw [h2i, Bool.xor_false] at this; exact this
          have hL0'x : L0' x = xor cL (xor (b0 wL' && x ⟨0, by omega⟩) (xor (b2 wL' && x ⟨2, by omega⟩)
              (xor (b3 wL' && x ⟨3, by omega⟩) (xor (b4 wL' && x ⟨4, by omega⟩) (b5 wL' && x ⟨5, by omega⟩))))) := by
            have h1 := congrArg L0' (vec6_eta x)
            rw [h1]; simp only [L0', hdot_mkV6, hbL', Bool.false_and, Bool.false_xor]
          simp only [L0, embB, hdot_mkV6, hbL, Bool.true_and, hL0'x]
          have h0 := hbit 0 (by omega) (by omega); have h2 := hbit 2 (by omega) (by omega)
          have h3 := hbit 3 (by omega) (by omega); have h4 := hbit 4 (by omega) (by omega); have h5 := hbit 5 (by omega) (by omega)
          simp only [bit11] at h0 h2 h3 h4 h5
          rw [h0, h2, h3, h4, h5]
          generalize (b0 wL && x ⟨0, by omega⟩) = t0; generalize (b2 wL && x ⟨2, by omega⟩) = t2
          generalize (b3 wL && x ⟨3, by omega⟩) = t3; generalize (b4 wL && x ⟨4, by omega⟩) = t4
          generalize (b5 wL && x ⟨5, by omega⟩) = t5; generalize gO05 x = gx
          cases cL <;> cases t0 <;> cases t2 <;> cases t3 <;> cases t4 <;> cases t5 <;> cases gx <;> rfl
        rw [hLx, hgx, Bool.xor_self]
      have hpB := programPull htail2 embB (C := addWire (rawInputs 6) gO05) (by
        rintro f ((⟨⟨i, hi⟩, rfl⟩ | rfl) | rfl)
        · match i with
          | 0 => exact .base _ (Or.inl ⟨⟨0, by omega⟩, rfl⟩)
          | 1 => exact .add (weaken hL0') (.base gO05 (Or.inr rfl))
          | 2 => exact .base _ (Or.inl ⟨⟨2, by omega⟩, rfl⟩)
          | 3 => exact .base _ (Or.inl ⟨⟨3, by omega⟩, rfl⟩)
          | 4 => exact .base _ (Or.inl ⟨⟨4, by omega⟩, rfl⟩)
          | 5 => exact .base _ (Or.inl ⟨⟨5, by omega⟩, rfl⟩)
          | _ + 6 => omega
        · have heq : Restriction.pull embB gO05 = gO05 := funext (fun x => by
            simp only [Restriction.pull, embB, gO05_eval, mkV6])
          rw [heq]; exact .base gO05 (Or.inr rfl)
        · have hz : Restriction.pull embB (mul (fun x => xor (L0 x) (gO05 x)) (fun x => xor cw (dotVec 6 w x))) = fun _ => false :=
            funext (fun x => by simp only [Restriction.pull, mul, hL0_embB x, Bool.false_and])
          rw [hz]; exact .konst false)
      apply o05_subcase2A_no_2gates L0' hL0' hL0'_no_b
      apply decode hpB
      rintro f (rfl | rfl)
      · exact .base _ ⟨ayF 0, Or.inl rfl, funext (fun x => by simp [Restriction.pull, embB, ayF, mkV6])⟩
      · exact .base _ ⟨ayF 1, Or.inr rfl, funext (fun x => by simp [Restriction.pull, embB, ayF, mkV6])⟩
    | false =>
      -- **Subcase 2B (`L0` has NO `b`):**
      have hL0_no_b : ∀ a b c d y0 y1, L0 (mkV6 a b c d y0 y1) = L0 (mkV6 a false c d y0 y1) := by
        intro a b c d y0 y1; simp only [L0, hdot_mkV6, hbL, Bool.false_and, Bool.false_xor]
      -- Split `w ∈ S11` into `{8, 12, 32, 40, 44}` (killed by `no_o05_when_w1_affine_on_y1'`)
      -- vs `{16, 17, 21, 48, 49, 53}` (peel `b` → 1-gate `o1 = c y0 ⊕ d y1`, killed by `o05_subcase2B_no_1gate_y0_or_ay0`)!
      have hSplit : (w = 8 ∨ w = 12 ∨ w = 32 ∨ w = 40 ∨ w = 44) ∨
                    (w = 16 ∨ w = 17 ∨ w = 21 ∨ w = 48 ∨ w = 49 ∨ w = 53) := by
        rcases hwS with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
      rcases hSplit with hW1 | hPeelB
      · let G1 : Signal (Vec 6) := mul (fun x => xor (L0 x) (gO05 x)) (fun x => xor cw (dotVec 6 w x))
        apply no_o05_when_w1_affine_on_y1' G1
        · intro a b c d y0 y1
          simp only [G1, mul, hL0_no_b a b c d y0 y1, gO05_mkV6, hdot_mkV6]
          rcases hW1 with rfl|rfl|rfl|rfl|rfl <;> rfl
        · intro y1
          simp only [G1, mul, L0, gO05_mkV6, hdot_mkV6, Bool.and_false, Bool.false_and, Bool.false_xor, Bool.xor_false]
          generalize b0 wL = u0; generalize b4 wL = u4; generalize b5 wL = u5
          rcases hW1 with rfl|rfl|rfl|rfl|rfl <;> (
            simp only [show b0 8 = false from rfl, show b4 8 = false from rfl, show b5 8 = false from rfl,
                       show b0 12 = false from rfl, show b4 12 = false from rfl, show b5 12 = false from rfl,
                       show b0 32 = false from rfl, show b4 32 = false from rfl, show b5 32 = true from rfl,
                       show b0 40 = false from rfl, show b4 40 = false from rfl, show b5 40 = true from rfl,
                       show b0 44 = false from rfl, show b4 44 = false from rfl, show b5 44 = true from rfl,
                       Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_false]
            cases cL <;> cases u0 <;> cases u4 <;> cases u5 <;> cases cw <;> cases y1 <;> rfl)
        · apply hNotAy1_of_rank1
          intro a
          simp only [G1, mul, L0, gO05_mkV6, hdot_mkV6, Bool.and_false, Bool.false_and, Bool.false_xor, Bool.xor_false, Bool.and_true, Bool.true_and]
          generalize b0 wL = u0; generalize b2 wL = u2; generalize b3 wL = u3; generalize b4 wL = u4; generalize b5 wL = u5
          rcases hW1 with rfl|rfl|rfl|rfl|rfl <;> (
            simp only [show b0 8 = false from rfl, show b2 8 = false from rfl, show b3 8 = true from rfl, show b4 8 = false from rfl, show b5 8 = false from rfl,
                       show b0 12 = false from rfl, show b2 12 = true from rfl, show b3 12 = true from rfl, show b4 12 = false from rfl, show b5 12 = false from rfl,
                       show b0 32 = false from rfl, show b2 32 = false from rfl, show b3 32 = false from rfl, show b4 32 = false from rfl, show b5 32 = true from rfl,
                       show b0 40 = false from rfl, show b2 40 = false from rfl, show b3 40 = true from rfl, show b4 40 = false from rfl, show b5 40 = true from rfl,
                       show b0 44 = false from rfl, show b2 44 = true from rfl, show b3 44 = true from rfl, show b4 44 = false from rfl, show b5 44 = true from rfl,
                       Bool.false_and, Bool.false_xor, Bool.xor_false]
            have hre : ∀ x y : Bool, xor cL (xor (u0 && a) x) = xor (xor cL (u0 && a)) x := fun x _ => by cases cL <;> cases (u0 && a) <;> cases x <;> rfl
            simp only [← Bool.xor_assoc]
            generalize xor cL (u0 && a) = kL
            cases a <;> cases cw <;> cases kL <;> cases u2 <;> cases u3 <;> cases u4 <;> cases u5 <;> decide)
        · exact htail2
      · -- Peel `b` from `ayF 0 = a y0 ⊕ b y1` using `eliminate_section`!
        let G1 : Signal (Vec 6) := mul (fun x => xor (L0 x) (gO05 x)) (fun x => xor cw (dotVec 6 w x))
        have hG1_no_b : ∀ a b c d y0 y1, G1 (mkV6 a b c d y0 y1) = G1 (mkV6 a false c d y0 y1) := by
          intro a b c d y0 y1
          simp only [G1, mul, hL0_no_b a b c d y0 y1, gO05_mkV6, hdot_mkV6]
          rcases hPeelB with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
        let Emb : Vec 6 × Bits 1 → Vec 6 := fun ⟨x, (bb, _)⟩ =>
          mkV6 (x ⟨0, by omega⟩) (xor (x ⟨1, by omega⟩) bb) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨4, by omega⟩) (x ⟨5, by omega⟩)
        let B1 := addWire (addWire (rawInputs 6) gO05) G1
        have hp1 : Restriction.Program 2 (Mixed 1 B1) (image Emb (fun f => f = ayF 0 ∨ f = ayF 1)) :=
          programPull htail2 Emb (C := Mixed 1 B1) (by
            rintro f ((⟨⟨i, hi⟩, rfl⟩ | rfl) | rfl)
            · match i with
              | 0 => exact .base _ ⟨fun x => x ⟨0, by omega⟩, (false, ()), .signal (Or.inl (Or.inl ⟨⟨0, by omega⟩, rfl⟩)), funext (fun ⟨_, (_, _)⟩ => by simp [Restriction.pull, Emb, mkV6, mix, dot])⟩
              | 1 => exact .base _ ⟨fun x => x ⟨1, by omega⟩, (true, ()), .signal (Or.inl (Or.inl ⟨⟨1, by omega⟩, rfl⟩)), funext (fun ⟨_, (bb, _)⟩ => by simp [Restriction.pull, Emb, mkV6, mix, dot])⟩
              | 2 => exact .base _ ⟨fun x => x ⟨2, by omega⟩, (false, ()), .signal (Or.inl (Or.inl ⟨⟨2, by omega⟩, rfl⟩)), funext (fun ⟨_, (_, _)⟩ => by simp [Restriction.pull, Emb, mkV6, mix, dot])⟩
              | 3 => exact .base _ ⟨fun x => x ⟨3, by omega⟩, (false, ()), .signal (Or.inl (Or.inl ⟨⟨3, by omega⟩, rfl⟩)), funext (fun ⟨_, (_, _)⟩ => by simp [Restriction.pull, Emb, mkV6, mix, dot])⟩
              | 4 => exact .base _ ⟨fun x => x ⟨4, by omega⟩, (false, ()), .signal (Or.inl (Or.inl ⟨⟨4, by omega⟩, rfl⟩)), funext (fun ⟨_, (_, _)⟩ => by simp [Restriction.pull, Emb, mkV6, mix, dot])⟩
              | 5 => exact .base _ ⟨fun x => x ⟨5, by omega⟩, (false, ()), .signal (Or.inl (Or.inl ⟨⟨5, by omega⟩, rfl⟩)), funext (fun ⟨_, (_, _)⟩ => by simp [Restriction.pull, Emb, mkV6, mix, dot])⟩
              | _ + 6 => omega
            · exact .base _ ⟨gO05, zero 1, .signal (Or.inl (Or.inr rfl)), funext (fun ⟨x, (_, _)⟩ => by
                simp only [Restriction.pull, Emb, mix, dot_zero, Bool.xor_false, gO05_eval, mkV6])⟩
            · exact .base _ ⟨G1, zero 1, .signal (Or.inr rfl), funext (fun ⟨x, (_, _)⟩ => by
                simp only [Restriction.pull, Emb, mix, dot_zero, Bool.xor_false]
                have h1 := congrArg G1 (vec6_eta x)
                exact (hG1_no_b _ _ _ _ _ _).trans ((hG1_no_b _ _ _ _ _ _).symm.trans h1.symm))⟩)
        let outs : List (Vec 6 × Bits 1 → Bool) :=
          [(fun q => target 1 (ayF 0) (fun x => (x ⟨5, by omega⟩, ())) q.1 q.2),
           (fun q => ayF 1 q.1)]
        have hp2 : Restriction.Program 2 (Mixed 1 B1) (fun f => f ∈ outs) := by
          apply decode hp1
          intro f hf; simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · refine .base _ ⟨ayF 0, Or.inl rfl, funext (fun ⟨x, (bb, _)⟩ => ?_)⟩
            simp only [Restriction.pull, Emb, ayF, mkV6, target, dot, Bool.xor_false]
            cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;> cases x ⟨4, by omega⟩ <;> cases x ⟨5, by omega⟩ <;> cases bb <;> rfl
          · exact .base _ ⟨ayF 1, Or.inr rfl, funext (fun ⟨x, (_, _)⟩ => by simp [Restriction.pull, Emb, ayF, mkV6])⟩
        have hsurj : ∀ t : Bits 1, ∃ x : Vec 6, (x ⟨5, by omega⟩, ()) = t := fun ⟨y1, ()⟩ =>
          ⟨mkV6 false false false false false y1, rfl⟩
        obtain ⟨r, sec, h2r, pr⟩ := eliminate_section 2 1 B1 (ayF 0) (fun x => (x ⟨5, by omega⟩, ()))
          hsurj outs (.head _) (program_to_pv hp2)
        have hr1 : r = 1 := by omega
        subst hr1
        have pr1 : Restriction.Program 1 B1 (fun f => f = ayF 1) := by
          apply decode (pv_to_program pr)
          rintro _ rfl
          exact .base _ (List.mem_map.mpr ⟨fun q => ayF 1 q.1, .tail _ (.head _), rfl⟩)
        exact o05_subcase2B_peelB_6 w cw L0 hL0 hL0_no_b hPeelB pr1

#print axioms o07_single_col_lower
#print axioms o05_single_col_lower

end BeyondStrassen.SingleColOracleLower
