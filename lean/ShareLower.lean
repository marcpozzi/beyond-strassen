import ShareLowerCert
import MatrixLower
import GuardedErasure
import HardPair

/-! Pure-kernel Lean 4 lower bound for single-entry sharing (A_22 = A'_22 = d),
    even when an arbitrary Boolean oracle of the shared entry d is free.

    We verify the 288-symmetry-compressed 319-node certificate in ShareLowerCert
    directly inside Lean's kernel (`rfl`, zero `native_decide`, zero `sorry`) and
    prove full mathematical soundness against the unrestricted XOR–AND circuit model
    `Restriction.Program`, yielding:
      1. `single_entry_lower`: MC(AB, A'C | A_22 = A'_22 = d, oracle(d)) ≥ 14.
      2. `single_entry_hyperplane_lower`: every one of the 255 nonzero output
         hyperplanes of (AB, A'C) requires ≥ 13 AND gates even with oracle(d)
         (used as the base case for the infinite s ≥ 2 batch separation 6s + 2). -/
namespace BeyondStrassen.ShareLower
open BeyondStrassen.ShareLowerCert
open BeyondStrassen.Restriction
open PrivateVariables

/-! ### 1. Bit-level primitives and fast pure-kernel certificate checker -/

def b0 (m : Nat) : Bool := m % 2 == 1
def b1 (m : Nat) : Bool := (m / 2) % 2 == 1
def b2 (m : Nat) : Bool := (m / 4) % 2 == 1
def b3 (m : Nat) : Bool := (m / 8) % 2 == 1
def b4 (m : Nat) : Bool := (m / 16) % 2 == 1
def b5 (m : Nat) : Bool := (m / 32) % 2 == 1
def b6 (m : Nat) : Bool := (m / 64) % 2 == 1
def b7 (m : Nat) : Bool := (m / 128) % 2 == 1

def pack4 (x0 x1 x2 x3 : Bool) : Nat :=
  (if x0 then 1 else 0) + (if x1 then 2 else 0) + (if x2 then 4 else 0) + (if x3 then 8 else 0)

def pack7 (x0 x1 x2 x3 x4 x5 x6 : Bool) : Nat :=
  (if x0 then 1 else 0) + (if x1 then 2 else 0) + (if x2 then 4 else 0) + (if x3 then 8 else 0) +
  (if x4 then 16 else 0) + (if x5 then 32 else 0) + (if x6 then 64 else 0)

def pack8 (x0 x1 x2 x3 x4 x5 x6 x7 : Bool) : Nat :=
  (if x0 then 1 else 0) + (if x1 then 2 else 0) + (if x2 then 4 else 0) + (if x3 then 8 else 0) +
  (if x4 then 16 else 0) + (if x5 then 32 else 0) + (if x6 then 64 else 0) + (if x7 then 128 else 0)

def xor8 (a b : Nat) : Nat :=
  pack8 (xor (b0 a) (b0 b)) (xor (b1 a) (b1 b)) (xor (b2 a) (b2 b)) (xor (b3 a) (b3 b))
        (xor (b4 a) (b4 b)) (xor (b5 a) (b5 b)) (xor (b6 a) (b6 b)) (xor (b7 a) (b7 b))

def dot7 (a b : Nat) : Bool :=
  xor (b0 a && b0 b) (xor (b1 a && b1 b) (xor (b2 a && b2 b)
  (xor (b3 a && b3 b) (xor (b4 a && b4 b) (xor (b5 a && b5 b) (b6 a && b6 b))))))

def dot8 (a b : Nat) : Bool :=
  xor (b0 a && b0 b) (xor (b1 a && b1 b) (xor (b2 a && b2 b) (xor (b3 a && b3 b)
  (xor (b4 a && b4 b) (xor (b5 a && b5 b) (xor (b6 a && b6 b) (b7 a && b7 b)))))))

def conj4 (pIdx qIdx x : Nat) : Nat :=
  let x0 := b0 x; let x1 := b1 x; let x2 := b2 x; let x3 := b3 x
  let y2 := if pIdx == 0 then x2 else xor x0 x2
  let y3 := if pIdx == 0 then x3 else xor x1 x3
  match qIdx with
  | 0 => pack4 x0 x1 y2 y3
  | 1 => pack4 x1 x0 y3 y2
  | 2 => pack4 (xor x0 x1) x1 (xor y2 y3) y3
  | 3 => pack4 x0 (xor x0 x1) y2 (xor y2 y3)
  | 4 => pack4 (xor x0 x1) x0 (xor y2 y3) y2
  | _ => pack4 x1 (xor x0 x1) y3 (xor y2 y3)

def applySym (s m : Nat) : Nat :=
  let sw := s % 2
  let s1 := s / 2
  let q2 := s1 % 6
  let s2 := s1 / 6
  let q1 := s2 % 6
  let s3 := s2 / 6
  let p2 := s3 % 2
  let p1 := s3 / 2
  let lo := m % 16
  let hi := (m / 16) % 16
  if sw == 0 then conj4 p1 q1 lo + 16 * conj4 p2 q2 hi
  else conj4 p1 q1 hi + 16 * conj4 p2 q2 lo

def actLeft (m vL : Nat) : Nat :=
  let x0 := b0 vL; let x1 := b1 vL; let x2 := b2 vL
  let x3 := b3 vL; let x4 := b4 vL; let x5 := b5 vL; let x6 := b6 vL
  pack8 (xor (b0 m && x0) (b2 m && x2))
        (xor (b1 m && x0) (b3 m && x2))
        (xor (b0 m && x1) (b2 m && x6))
        (xor (b1 m && x1) (b3 m && x6))
        (xor (b4 m && x3) (b6 m && x5))
        (xor (b5 m && x3) (b7 m && x5))
        (xor (b4 m && x4) (b6 m && x6))
        (xor (b5 m && x4) (b7 m && x6))

def actRight (m vR : Nat) : Nat :=
  let e1 := b0 vR; let f1 := b1 vR; let g1 := b2 vR; let h1 := b3 vR
  let e2 := b4 vR; let f2 := b5 vR; let g2 := b6 vR; let h2 := b7 vR
  pack7 (xor (b0 m && e1) (b1 m && f1))
        (xor (b0 m && g1) (b1 m && h1))
        (xor (b2 m && e1) (b3 m && f1))
        (xor (b4 m && e2) (b5 m && f2))
        (xor (b4 m && g2) (b5 m && h2))
        (xor (b6 m && e2) (b7 m && f2))
        (xor (b2 m && g1) (xor (b3 m && h1) (xor (b6 m && g2) (b7 m && h2))))

def xorMask : List Nat → Nat → Nat
  | [], _ => 0
  | g :: gs, mask =>
    let rest := xorMask gs (mask / 2)
    if mask % 2 == 1 then xor8 g rest else rest

def checkSubspace (gens : List Nat) (sym : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | c :: cs, m :: ms =>
    (xorMask gens m == applySym sym c) && checkSubspace gens sym cs ms
  | _, _ => false

def checkBiorthCol (dotFn : Nat → Nat → Bool) (i : Nat) (v : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | j, u :: ur => (dotFn v u == (i == j)) && checkBiorthCol dotFn i v (j + 1) ur

def checkBiorthRow (dotFn : Nat → Nat → Bool) (us : List Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, v :: vr => checkBiorthCol dotFn i v 0 us && checkBiorthRow dotFn us (i + 1) vr

def checkBiorth (dotFn : Nat → Nat → Bool) (vs us : List Nat) : Bool :=
  (vs.length == us.length) && checkBiorthRow dotFn us 0 vs

def hpGensAux (pivVal : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | g :: gs, m =>
    let row := if m % 2 == 1 then xor8 g pivVal else g
    row :: hpGensAux pivVal gs (m / 2)

def hpGens : List Nat → Nat → List Nat
  | [], _ => []
  | g :: gs, norm =>
    if norm % 2 == 1 then hpGensAux g gs (norm / 2)
    else g :: hpGens gs (norm / 2)

def checkOneBranch (i bound : Nat) (gens : List Nat) (norm : Nat) (br : CutBranch) : Bool :=
  let ch := getNode br.child
  (br.child < i) &&
  (br.sym < 288) &&
  (bound <= ch.bound + 1) &&
  checkSubspace (hpGens gens norm) br.sym ch.gens br.masks

def checkCutBranches (i bound expected : Nat) (gens : List Nat) : Nat → List CutBranch → Bool
  | norm, [] => norm == expected
  | norm, [x0] => checkOneBranch i bound gens norm x0 && (norm + 1 == expected)
  | norm, [x0, x1] =>
    checkOneBranch i bound gens norm x0 && checkOneBranch i bound gens (norm + 1) x1 &&
    (norm + 2 == expected)
  | norm, [x0, x1, x2] =>
    checkOneBranch i bound gens norm x0 && checkOneBranch i bound gens (norm + 1) x1 &&
    checkOneBranch i bound gens (norm + 2) x2 && (norm + 3 == expected)
  | norm, x0 :: x1 :: x2 :: x3 :: rest =>
    checkOneBranch i bound gens norm x0 && checkOneBranch i bound gens (norm + 1) x1 &&
    checkOneBranch i bound gens (norm + 2) x2 && checkOneBranch i bound gens (norm + 3) x3 &&
    checkCutBranches i bound expected gens (norm + 4) rest

def checkNode (i : Nat) : Bool :=
  let n := getNode i
  match n.rule with
  | .zero => n.bound == 0
  | .elim child sym extra extraMask childMasks vL uR vR uL =>
    let ch := getNode child
    let hTrans := ch.gens.map (applySym sym)
    (child < i) &&
    (sym < 288) &&
    (n.bound <= ch.bound + vL.length + vR.length) &&
    (xorMask n.gens extraMask == extra) &&
    checkSubspace n.gens sym ch.gens childMasks &&
    vL.all (fun v => v < 64) &&
    vR.all (fun w => w < 256) &&
    uR.all (fun u => u < 256) &&
    uL.all (fun u => u < 128) &&
    hTrans.all (fun h => vL.all (fun v => actLeft h v == 0) && vR.all (fun w => actRight h w == 0)) &&
    vL.all (fun v => vR.all (fun w => !(dot8 (actLeft extra v) w))) &&
    checkBiorth dot8 (vL.map (actLeft extra)) uR &&
    checkBiorth dot7 (vR.map (actRight extra)) uL
  | .cut branches =>
    (2 <= n.bound) &&
    (!n.gens.isEmpty) &&
    checkCutBranches i n.bound (2 ^ n.gens.length) n.gens 1 branches

def checkRange : Nat → Nat → Nat → Bool
  | 0, lo, len => if len == 0 then true else checkNode lo
  | fuel + 1, lo, len =>
    if len <= 1 then (if len == 0 then true else checkNode lo)
    else
      let half := len / 2
      checkRange fuel lo half && checkRange fuel (lo + half) (len - half)

def checkAll : Bool := checkRange 9 0 numNodes

private theorem checkRange_sound :
    ∀ fuel lo len, checkRange fuel lo len = true → len ≤ 2 ^ fuel →
    ∀ i, lo ≤ i → i < lo + len → checkNode i = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len hchk hlen i hlo hhi
    have h1 : len = 1 := by omega
    subst h1
    have hi : i = lo := by omega
    subst hi
    simpa [checkRange] using hchk
  | succ fuel ih =>
    intro lo len hchk hlen i hlo hhi
    simp only [checkRange] at hchk
    split at hchk
    · rename_i hle
      have h1 : len = 1 := by omega
      subst h1
      have hi : i = lo := by omega
      subst hi
      simpa using hchk
    · rename_i hgt
      simp only [Bool.and_eq_true] at hchk
      have hhalf1 : len / 2 ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
        omega
      have hhalf2 : len - len / 2 ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
        omega
      by_cases hlt : i < lo + len / 2
      · exact ih lo (len / 2) hchk.1 hhalf1 i hlo hlt
      · exact ih (lo + len / 2) (len - len / 2) hchk.2 hhalf2 i (by omega) (by omega)

/-! ### 2. Domain, oracle inputs, outputs, and bilinear identities -/

abbrev LVec := Fin 7 → Bool
abbrev RVec := Fin 8 → Bool
abbrev SEDom := LVec × RVec

/-- Free initial signals: every Boolean function of the shared entry d = L 6,
    together with the 6 private left entries and all 8 right entries. -/
def seOracleInputs (f : Signal SEDom) : Prop :=
  (∃ φ : Bool → Bool, f = fun x => φ (x.1 6)) ∨
  (∃ i : Fin 6, f = fun x => x.1 ⟨i.val, by omega⟩) ∨
  (∃ j : Fin 8, f = fun x => x.2 j)

def outBit (idx : Nat) (x : SEDom) : Bool :=
  match idx with
  | 0 => xor (x.1 0 && x.2 0) (x.1 1 && x.2 2)
  | 1 => xor (x.1 0 && x.2 1) (x.1 1 && x.2 3)
  | 2 => xor (x.1 2 && x.2 0) (x.1 6 && x.2 2)
  | 3 => xor (x.1 2 && x.2 1) (x.1 6 && x.2 3)
  | 4 => xor (x.1 3 && x.2 4) (x.1 4 && x.2 6)
  | 5 => xor (x.1 3 && x.2 5) (x.1 4 && x.2 7)
  | 6 => xor (x.1 5 && x.2 4) (x.1 6 && x.2 6)
  | _ => xor (x.1 5 && x.2 5) (x.1 6 && x.2 7)

def outMask (m : Nat) (x : SEDom) : Bool :=
  xor (b0 m && outBit 0 x) (xor (b1 m && outBit 1 x) (xor (b2 m && outBit 2 x)
  (xor (b3 m && outBit 3 x) (xor (b4 m && outBit 4 x) (xor (b5 m && outBit 5 x)
  (xor (b6 m && outBit 6 x) (b7 m && outBit 7 x)))))))

def outSpace (gens : List Nat) : Family SEDom :=
  fun f => ∃ g ∈ gens, f = outMask g

def seOutputs : Family SEDom :=
  outSpace [1, 2, 4, 8, 16, 32, 64, 128]

def vec7 (v : Nat) : LVec := fun i =>
  match i.val with
  | 0 => b0 v | 1 => b1 v | 2 => b2 v | 3 => b3 v
  | 4 => b4 v | 5 => b5 v | _ => b6 v

def vec8 (w : Nat) : RVec := fun j =>
  match j.val with
  | 0 => b0 w | 1 => b1 w | 2 => b2 w | 3 => b3 w
  | 4 => b4 w | 5 => b5 w | 6 => b6 w | _ => b7 w

def addL (L1 L2 : LVec) : LVec := fun i => xor (L1 i) (L2 i)
def addR (R1 R2 : RVec) : RVec := fun j => xor (R1 j) (R2 j)

def dot7Vec (m : Nat) (L : LVec) : Bool :=
  xor (b0 m && L 0) (xor (b1 m && L 1) (xor (b2 m && L 2)
  (xor (b3 m && L 3) (xor (b4 m && L 4) (xor (b5 m && L 5) (b6 m && L 6))))))

def dot8Vec (m : Nat) (R : RVec) : Bool :=
  xor (b0 m && R 0) (xor (b1 m && R 1) (xor (b2 m && R 2) (xor (b3 m && R 3)
  (xor (b4 m && R 4) (xor (b5 m && R 5) (xor (b6 m && R 6) (b7 m && R 7)))))))

private theorem b_pack8 (c0 c1 c2 c3 c4 c5 c6 c7 : Bool) :
    b0 (pack8 c0 c1 c2 c3 c4 c5 c6 c7) = c0 ∧
    b1 (pack8 c0 c1 c2 c3 c4 c5 c6 c7) = c1 ∧
    b2 (pack8 c0 c1 c2 c3 c4 c5 c6 c7) = c2 ∧
    b3 (pack8 c0 c1 c2 c3 c4 c5 c6 c7) = c3 ∧
    b4 (pack8 c0 c1 c2 c3 c4 c5 c6 c7) = c4 ∧
    b5 (pack8 c0 c1 c2 c3 c4 c5 c6 c7) = c5 ∧
    b6 (pack8 c0 c1 c2 c3 c4 c5 c6 c7) = c6 ∧
    b7 (pack8 c0 c1 c2 c3 c4 c5 c6 c7) = c7 := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;>
  cases c4 <;> cases c5 <;> cases c6 <;> cases c7 <;> decide

private theorem b_pack7 (c0 c1 c2 c3 c4 c5 c6 : Bool) :
    b0 (pack7 c0 c1 c2 c3 c4 c5 c6) = c0 ∧
    b1 (pack7 c0 c1 c2 c3 c4 c5 c6) = c1 ∧
    b2 (pack7 c0 c1 c2 c3 c4 c5 c6) = c2 ∧
    b3 (pack7 c0 c1 c2 c3 c4 c5 c6) = c3 ∧
    b4 (pack7 c0 c1 c2 c3 c4 c5 c6) = c4 ∧
    b5 (pack7 c0 c1 c2 c3 c4 c5 c6) = c5 ∧
    b6 (pack7 c0 c1 c2 c3 c4 c5 c6) = c6 := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;>
  cases c4 <;> cases c5 <;> cases c6 <;> decide

private theorem b_pack4_hi (a0 a1 a2 a3 c0 c1 c2 c3 : Bool) :
    let n := pack4 a0 a1 a2 a3 + 16 * pack4 c0 c1 c2 c3
    b0 n = a0 ∧ b1 n = a1 ∧ b2 n = a2 ∧ b3 n = a3 ∧
    b4 n = c0 ∧ b5 n = c1 ∧ b6 n = c2 ∧ b7 n = c3 := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> decide

private theorem b_mod16 (m : Nat) :
    b0 (m % 16) = b0 m ∧ b1 (m % 16) = b1 m ∧ b2 (m % 16) = b2 m ∧ b3 (m % 16) = b3 m := by
  have h0 : (m % 16) % 2 = m % 2 := by omega
  have h1 : ((m % 16) / 2) % 2 = (m / 2) % 2 := by omega
  have h2 : ((m % 16) / 4) % 2 = (m / 4) % 2 := by omega
  have h3 : ((m % 16) / 8) % 2 = (m / 8) % 2 := by omega
  simp only [b0, b1, b2, b3, h0, h1, h2, h3, and_self]

private theorem b_div16 (m : Nat) :
    b0 ((m / 16) % 16) = b4 m ∧ b1 ((m / 16) % 16) = b5 m ∧
    b2 ((m / 16) % 16) = b6 m ∧ b3 ((m / 16) % 16) = b7 m := by
  have h0 : ((m / 16) % 16) % 2 = (m / 16) % 2 := by omega
  have h1 : (((m / 16) % 16) / 2) % 2 = (m / 32) % 2 := by omega
  have h2 : (((m / 16) % 16) / 4) % 2 = (m / 64) % 2 := by omega
  have h3 : (((m / 16) % 16) / 8) % 2 = (m / 128) % 2 := by omega
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, and_self]

private theorem xor_interchange (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem xor7_interchange (a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : Bool) :
    xor (xor a0 b0) (xor (xor a1 b1) (xor (xor a2 b2)
    (xor (xor a3 b3) (xor (xor a4 b4) (xor (xor a5 b5) (xor a6 b6)))))) =
    xor (xor a0 (xor a1 (xor a2 (xor a3 (xor a4 (xor a5 a6))))))
        (xor b0 (xor b1 (xor b2 (xor b3 (xor b4 (xor b5 b6)))))) := by
  rw [xor_interchange a5 b5 a6 b6, xor_interchange a4 b4, xor_interchange a3 b3,
      xor_interchange a2 b2, xor_interchange a1 b1, xor_interchange a0 b0]

private theorem xor8_interchange (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    xor (xor a0 b0) (xor (xor a1 b1) (xor (xor a2 b2) (xor (xor a3 b3)
    (xor (xor a4 b4) (xor (xor a5 b5) (xor (xor a6 b6) (xor a7 b7))))))) =
    xor (xor a0 (xor a1 (xor a2 (xor a3 (xor a4 (xor a5 (xor a6 a7)))))))
        (xor b0 (xor b1 (xor b2 (xor b3 (xor b4 (xor b5 (xor b6 b7))))))) := by
  rw [xor_interchange a6 b6 a7 b7, xor_interchange a5 b5, xor_interchange a4 b4,
      xor_interchange a3 b3, xor_interchange a2 b2, xor_interchange a1 b1, xor_interchange a0 b0]

private theorem and_xor_left (a b c : Bool) :
    (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem and_xor_right (a b c : Bool) :
    (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem outMask_xor8 (a b : Nat) (x : SEDom) :
    outMask (xor8 a b) x = xor (outMask a x) (outMask b x) := by
  unfold outMask xor8
  have h := b_pack8 (xor (b0 a) (b0 b)) (xor (b1 a) (b1 b)) (xor (b2 a) (b2 b)) (xor (b3 a) (b3 b))
                    (xor (b4 a) (b4 b)) (xor (b5 a) (b5 b)) (xor (b6 a) (b6 b)) (xor (b7 a) (b7 b))
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]
  simp only [and_xor_right]
  exact xor8_interchange _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem outMask_zero (x : SEDom) : outMask 0 x = false := by
  simp [outMask, b0, b1, b2, b3, b4, b5, b6, b7]

private theorem outMask_xorMask {C : Family SEDom} (gens : List Nat) (mask : Nat)
    (h : ∀ g ∈ gens, Restriction.Aff C (outMask g)) :
    Restriction.Aff C (outMask (xorMask gens mask)) := by
  induction gens generalizing mask with
  | nil =>
    have e : outMask 0 = fun _ => false := funext outMask_zero
    simpa [xorMask, e] using Restriction.Aff.konst false
  | cons g gs ih =>
    simp only [xorMask]
    have hrest := ih (mask / 2) (fun x hx => h x (.tail _ hx))
    split
    · have e : outMask (xor8 g (xorMask gs (mask / 2))) =
          Restriction.plus (outMask g) (outMask (xorMask gs (mask / 2))) :=
        funext (fun x => outMask_xor8 g _ x)
      rw [e]
      exact Restriction.Aff.add (h g (.head _)) hrest
    · exact hrest

private theorem outBit_addL (idx : Nat) (L1 L2 : LVec) (R : RVec) :
    outBit idx (addL L1 L2, R) = xor (outBit idx (L1, R)) (outBit idx (L2, R)) := by
  match idx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 =>
    simp only [outBit, addL, and_xor_right]
    exact xor_interchange _ _ _ _

private theorem outBit_addR (idx : Nat) (L : LVec) (R1 R2 : RVec) :
    outBit idx (L, addR R1 R2) = xor (outBit idx (L, R1)) (outBit idx (L, R2)) := by
  match idx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 =>
    simp only [outBit, addR, and_xor_left]
    exact xor_interchange _ _ _ _

private theorem outMask_addL (m : Nat) (L1 L2 : LVec) (R : RVec) :
    outMask m (addL L1 L2, R) = xor (outMask m (L1, R)) (outMask m (L2, R)) := by
  unfold outMask
  simp only [outBit_addL, and_xor_left]
  exact xor8_interchange _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem outMask_addR (m : Nat) (L : LVec) (R1 R2 : RVec) :
    outMask m (L, addR R1 R2) = xor (outMask m (L, R1)) (outMask m (L, R2)) := by
  unfold outMask
  simp only [outBit_addR, and_xor_left]
  exact xor8_interchange _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem outMask_zeroL (m : Nat) (R : RVec) : outMask m (fun _ => false, R) = false := by
  simp [outMask, outBit]

private theorem outMask_zeroR (m : Nat) (L : LVec) : outMask m (L, fun _ => false) = false := by
  simp [outMask, outBit]

private theorem block4_actLeft (m0 m1 m2 m3 a b c d e f g h : Bool) :
    xor (m0 && xor (a && e) (b && g))
    (xor (m1 && xor (a && f) (b && h))
    (xor (m2 && xor (c && e) (d && g))
         (m3 && xor (c && f) (d && h)))) =
    xor (xor (m0 && a) (m2 && c) && e)
    (xor (xor (m1 && a) (m3 && c) && f)
    (xor (xor (m0 && b) (m2 && d) && g)
         (xor (m1 && b) (m3 && d) && h))) := by
  simp only [and_xor_left, and_xor_right, Bool.and_assoc]
  generalize (m0 && (a && e)) = t0; generalize (m0 && (b && g)) = t1
  generalize (m1 && (a && f)) = t2; generalize (m1 && (b && h)) = t3
  generalize (m2 && (c && e)) = t4; generalize (m2 && (d && g)) = t5
  generalize (m3 && (c && f)) = t6; generalize (m3 && (d && h)) = t7
  cases t0 <;> cases t1 <;> cases t2 <;> cases t3 <;>
  cases t4 <;> cases t5 <;> cases t6 <;> cases t7 <;> rfl

private theorem vec7_vals (v : Nat) :
    vec7 v 0 = b0 v ∧ vec7 v 1 = b1 v ∧ vec7 v 2 = b2 v ∧ vec7 v 3 = b3 v ∧
    vec7 v 4 = b4 v ∧ vec7 v 5 = b5 v ∧ vec7 v 6 = b6 v :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem vec8_vals (w : Nat) :
    vec8 w 0 = b0 w ∧ vec8 w 1 = b1 w ∧ vec8 w 2 = b2 w ∧ vec8 w 3 = b3 w ∧
    vec8 w 4 = b4 w ∧ vec8 w 5 = b5 w ∧ vec8 w 6 = b6 w ∧ vec8 w 7 = b7 w :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem outMask_vec7 (m v : Nat) (R : RVec) :
    outMask m (vec7 v, R) = dot8Vec (actLeft m v) R := by
  unfold outMask dot8Vec actLeft
  have hb := b_pack8
    (xor (b0 m && b0 v) (b2 m && b2 v)) (xor (b1 m && b0 v) (b3 m && b2 v))
    (xor (b0 m && b1 v) (b2 m && b6 v)) (xor (b1 m && b1 v) (b3 m && b6 v))
    (xor (b4 m && b3 v) (b6 m && b5 v)) (xor (b5 m && b3 v) (b7 m && b5 v))
    (xor (b4 m && b4 v) (b6 m && b6 v)) (xor (b5 m && b4 v) (b7 m && b6 v))
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2]
  have hv := vec7_vals v
  simp only [outBit, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2]
  have h1 := block4_actLeft (b0 m) (b1 m) (b2 m) (b3 m) (b0 v) (b1 v) (b2 v) (b6 v) (R 0) (R 1) (R 2) (R 3)
  have h2 := block4_actLeft (b4 m) (b5 m) (b6 m) (b7 m) (b3 v) (b4 v) (b5 v) (b6 v) (R 4) (R 5) (R 6) (R 7)
  have r1 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Bool,
      xor a0 (xor a1 (xor a2 (xor a3 (xor a4 (xor a5 (xor a6 a7)))))) =
      xor (xor a0 (xor a1 (xor a2 a3))) (xor a4 (xor a5 (xor a6 a7))) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7; simp only [Bool.xor_assoc]
  rw [r1, r1, h1, h2]

private theorem block4_actRight (m0 m1 m2 m3 a b c d e f g h : Bool) :
    xor (m0 && xor (a && e) (b && g))
    (xor (m1 && xor (a && f) (b && h))
    (xor (m2 && xor (c && e) (d && g))
         (m3 && xor (c && f) (d && h)))) =
    xor (xor (m0 && e) (m1 && f) && a)
    (xor (xor (m0 && g) (m1 && h) && b)
    (xor (xor (m2 && e) (m3 && f) && c)
         (xor (m2 && g) (m3 && h) && d))) := by
  simp only [and_xor_left, and_xor_right]
  have e0 : (m0 && (a && e)) = (m0 && e && a) := by cases m0 <;> cases a <;> cases e <;> rfl
  have e1 : (m0 && (b && g)) = (m0 && g && b) := by cases m0 <;> cases b <;> cases g <;> rfl
  have e2 : (m1 && (a && f)) = (m1 && f && a) := by cases m1 <;> cases a <;> cases f <;> rfl
  have e3 : (m1 && (b && h)) = (m1 && h && b) := by cases m1 <;> cases b <;> cases h <;> rfl
  have e4 : (m2 && (c && e)) = (m2 && e && c) := by cases m2 <;> cases c <;> cases e <;> rfl
  have e5 : (m2 && (d && g)) = (m2 && g && d) := by cases m2 <;> cases d <;> cases g <;> rfl
  have e6 : (m3 && (c && f)) = (m3 && f && c) := by cases m3 <;> cases c <;> cases f <;> rfl
  have e7 : (m3 && (d && h)) = (m3 && h && d) := by cases m3 <;> cases d <;> cases h <;> rfl
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  generalize (m0 && e && a) = t0; generalize (m0 && g && b) = t1
  generalize (m1 && f && a) = t2; generalize (m1 && h && b) = t3
  generalize (m2 && e && c) = t4; generalize (m2 && g && d) = t5
  generalize (m3 && f && c) = t6; generalize (m3 && h && d) = t7
  cases t0 <;> cases t1 <;> cases t2 <;> cases t3 <;>
  cases t4 <;> cases t5 <;> cases t6 <;> cases t7 <;> rfl

private theorem outMask_vec8 (m w : Nat) (L : LVec) :
    outMask m (L, vec8 w) = dot7Vec (actRight m w) L := by
  unfold outMask dot7Vec actRight
  have hb := b_pack7
    (xor (b0 m && b0 w) (b1 m && b1 w)) (xor (b0 m && b2 w) (b1 m && b3 w))
    (xor (b2 m && b0 w) (b3 m && b1 w)) (xor (b4 m && b4 w) (b5 m && b5 w))
    (xor (b4 m && b6 w) (b5 m && b7 w)) (xor (b6 m && b4 w) (b7 m && b5 w))
    (xor (b2 m && b2 w) (xor (b3 m && b3 w) (xor (b6 m && b6 w) (b7 m && b7 w))))
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2]
  have hw := vec8_vals w
  simp only [outBit, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
             hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2]
  have h1 := block4_actRight (b0 m) (b1 m) (b2 m) (b3 m) (L 0) (L 1) (L 2) (L 6) (b0 w) (b1 w) (b2 w) (b3 w)
  have h2 := block4_actRight (b4 m) (b5 m) (b6 m) (b7 m) (L 3) (L 4) (L 5) (L 6) (b4 w) (b5 w) (b6 w) (b7 w)
  have hd : (xor (b2 m && b2 w) (xor (b3 m && b3 w) (xor (b6 m && b6 w) (b7 m && b7 w))) && L 6) =
      xor (xor (b2 m && b2 w) (b3 m && b3 w) && L 6) (xor (b6 m && b6 w) (b7 m && b7 w) && L 6) := by
    simp only [and_xor_right, Bool.xor_assoc]
  rw [hd]
  have r1 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Bool,
      xor a0 (xor a1 (xor a2 (xor a3 (xor a4 (xor a5 (xor a6 a7)))))) =
      xor (xor a0 (xor a1 (xor a2 a3))) (xor a4 (xor a5 (xor a6 a7))) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7; simp only [Bool.xor_assoc]
  rw [r1, h1, h2]
  generalize (xor (b0 m && b0 w) (b1 m && b1 w) && L 0) = u0
  generalize (xor (b0 m && b2 w) (b1 m && b3 w) && L 1) = u1
  generalize (xor (b2 m && b0 w) (b3 m && b1 w) && L 2) = u2
  generalize (xor (b2 m && b2 w) (b3 m && b3 w) && L 6) = u3
  generalize (xor (b4 m && b4 w) (b5 m && b5 w) && L 3) = u4
  generalize (xor (b4 m && b6 w) (b5 m && b7 w) && L 4) = u5
  generalize (xor (b6 m && b4 w) (b7 m && b5 w) && L 5) = u6
  generalize (xor (b6 m && b6 w) (b7 m && b7 w) && L 6) = u7
  cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;>
  cases u4 <;> cases u5 <;> cases u6 <;> cases u7 <;> rfl

private theorem dot8Vec_vec8 (a b : Nat) : dot8Vec a (vec8 b) = dot8 a b := rfl
private theorem dot7Vec_vec7 (a b : Nat) : dot7Vec a (vec7 b) = dot7 a b := rfl

private theorem dot8Vec_zero (R : RVec) : dot8Vec 0 R = false := by
  simp [dot8Vec, b0, b1, b2, b3, b4, b5, b6, b7]

private theorem dot7Vec_zero (L : LVec) : dot7Vec 0 L = false := by
  simp [dot7Vec, b0, b1, b2, b3, b4, b5, b6]

private theorem dot8Vec_addR (m : Nat) (R1 R2 : RVec) :
    dot8Vec m (addR R1 R2) = xor (dot8Vec m R1) (dot8Vec m R2) := by
  unfold dot8Vec addR
  simp only [and_xor_left]
  exact xor8_interchange _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem dot7Vec_addL (m : Nat) (L1 L2 : LVec) :
    dot7Vec m (addL L1 L2) = xor (dot7Vec m L1) (dot7Vec m L2) := by
  unfold dot7Vec addL
  simp only [and_xor_left]
  exact xor7_interchange _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem dot8Vec_zeroR (m : Nat) : dot8Vec m (fun _ => false) = false := by
  simp [dot8Vec]

private theorem dot7Vec_zeroL (m : Nat) : dot7Vec m (fun _ => false) = false := by
  simp [dot7Vec]

/-! ### 3. Soundness of the 288-element symmetry group (fixing d) -/

private def mulP (pIdx : Nat) (a b c d : Bool) : Bool × Bool × Bool :=
  (if pIdx == 0 then a else xor a c, if pIdx == 0 then b else xor b d, c)

private def mulQ (qIdx : Nat) (e f g h : Bool) : Bool × Bool × Bool × Bool :=
  match qIdx with
  | 0 => (e, f, g, h)
  | 1 => (f, e, h, g)
  | 2 => (e, xor e f, g, xor g h)
  | 3 => (xor e f, f, xor g h, h)
  | 4 => (xor e f, e, xor g h, g)
  | _ => (f, xor e f, h, xor g h)

private def invQ : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | _ => 4

private theorem mulP_invol (pIdx : Nat) (a b c d : Bool) :
    let (a1, b1, c1) := mulP pIdx a b c d
    mulP pIdx a1 b1 c1 d = (a, b, c) := by
  simp only [mulP]
  split
  · rfl
  · cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem mulQ_inv (qIdx : Nat) (hq : qIdx < 6) (e f g h : Bool) :
    let (e1, f1, g1, h1) := mulQ (invQ qIdx) e f g h
    mulQ qIdx e1 f1 g1 h1 = (e, f, g, h) := by
  match qIdx, hq with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => cases e <;> cases f <;> cases g <;> cases h <;> rfl
  | 3, _ => cases e <;> cases f <;> cases g <;> cases h <;> rfl
  | 4, _ => cases e <;> cases f <;> cases g <;> cases h <;> rfl
  | 5, _ => cases e <;> cases f <;> cases g <;> cases h <;> rfl

private def mkSEDom (a1 b1 c1 a2 b2 c2 d e1 f1 g1 h1 e2 f2 g2 h2 : Bool) : SEDom :=
  (fun i => match i.val with
    | 0 => a1 | 1 => b1 | 2 => c1 | 3 => a2 | 4 => b2 | 5 => c2 | _ => d,
   fun j => match j.val with
    | 0 => e1 | 1 => f1 | 2 => g1 | 3 => h1 | 4 => e2 | 5 => f2 | 6 => g2 | _ => h2)

private def pullSym (s : Nat) (x : SEDom) : SEDom :=
  let sw := s % 2
  let s1 := s / 2
  let q2 := s1 % 6
  let s2 := s1 / 6
  let q1 := s2 % 6
  let s3 := s2 / 6
  let p2 := s3 % 2
  let p1 := s3 / 2
  let (a1, b1, c1) := mulP p1 (x.1 0) (x.1 1) (x.1 2) (x.1 6)
  let (a2, b2, c2) := mulP p2 (x.1 3) (x.1 4) (x.1 5) (x.1 6)
  let (e1, f1, g1, h1) := mulQ q1 (x.2 0) (x.2 1) (x.2 2) (x.2 3)
  let (e2, f2, g2, h2) := mulQ q2 (x.2 4) (x.2 5) (x.2 6) (x.2 7)
  if sw == 0 then mkSEDom a1 b1 c1 a2 b2 c2 (x.1 6) e1 f1 g1 h1 e2 f2 g2 h2
  else mkSEDom a2 b2 c2 a1 b1 c1 (x.1 6) e2 f2 g2 h2 e1 f1 g1 h1

private def pullSymInv (s : Nat) (x : SEDom) : SEDom :=
  let sw := s % 2
  let s1 := s / 2
  let q2 := invQ (s1 % 6)
  let s2 := s1 / 6
  let q1 := invQ (s2 % 6)
  let s3 := s2 / 6
  let p2 := s3 % 2
  let p1 := s3 / 2
  if sw == 0 then
    let (a1, b1, c1) := mulP p1 (x.1 0) (x.1 1) (x.1 2) (x.1 6)
    let (a2, b2, c2) := mulP p2 (x.1 3) (x.1 4) (x.1 5) (x.1 6)
    let (e1, f1, g1, h1) := mulQ q1 (x.2 0) (x.2 1) (x.2 2) (x.2 3)
    let (e2, f2, g2, h2) := mulQ q2 (x.2 4) (x.2 5) (x.2 6) (x.2 7)
    mkSEDom a1 b1 c1 a2 b2 c2 (x.1 6) e1 f1 g1 h1 e2 f2 g2 h2
  else
    let (a1, b1, c1) := mulP p1 (x.1 3) (x.1 4) (x.1 5) (x.1 6)
    let (a2, b2, c2) := mulP p2 (x.1 0) (x.1 1) (x.1 2) (x.1 6)
    let (e1, f1, g1, h1) := mulQ q1 (x.2 4) (x.2 5) (x.2 6) (x.2 7)
    let (e2, f2, g2, h2) := mulQ q2 (x.2 0) (x.2 1) (x.2 2) (x.2 3)
    mkSEDom a1 b1 c1 a2 b2 c2 (x.1 6) e1 f1 g1 h1 e2 f2 g2 h2

private theorem mkSEDom_L (a1 b1 c1 a2 b2 c2 d e1 f1 g1 h1 e2 f2 g2 h2 : Bool) :
    let m := mkSEDom a1 b1 c1 a2 b2 c2 d e1 f1 g1 h1 e2 f2 g2 h2
    m.1 0 = a1 ∧ m.1 1 = b1 ∧ m.1 2 = c1 ∧ m.1 3 = a2 ∧ m.1 4 = b2 ∧ m.1 5 = c2 ∧ m.1 6 = d :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mkSEDom_R (a1 b1 c1 a2 b2 c2 d e1 f1 g1 h1 e2 f2 g2 h2 : Bool) :
    let m := mkSEDom a1 b1 c1 a2 b2 c2 d e1 f1 g1 h1 e2 f2 g2 h2
    m.2 0 = e1 ∧ m.2 1 = f1 ∧ m.2 2 = g1 ∧ m.2 3 = h1 ∧ m.2 4 = e2 ∧ m.2 5 = f2 ∧ m.2 6 = g2 ∧ m.2 7 = h2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem pullSym_right_inv (s : Nat) (x : SEDom) :
    pullSym s (pullSymInv s x) = x := by
  unfold pullSym pullSymInv
  dsimp only
  have hq1 : (s / 2 / 6) % 6 < 6 := Nat.mod_lt _ (by omega)
  have hq2 : (s / 2) % 6 < 6 := Nat.mod_lt _ (by omega)
  have hp1_0 := mulP_invol ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)
  have hp2_0 := mulP_invol ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)
  have hp1_1 := mulP_invol ((s / 2 / 6 / 6) / 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)
  have hp2_1 := mulP_invol ((s / 2 / 6 / 6) % 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)
  have hq1_0 := mulQ_inv ((s / 2 / 6) % 6) hq1 (x.2 0) (x.2 1) (x.2 2) (x.2 3)
  have hq2_0 := mulQ_inv ((s / 2) % 6) hq2 (x.2 4) (x.2 5) (x.2 6) (x.2 7)
  have hq1_1 := mulQ_inv ((s / 2 / 6) % 6) hq1 (x.2 4) (x.2 5) (x.2 6) (x.2 7)
  have hq2_1 := mulQ_inv ((s / 2) % 6) hq2 (x.2 0) (x.2 1) (x.2 2) (x.2 3)
  split
  · have hL := mkSEDom_L (mulP ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).1
      (mulP ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).2.1
      (mulP ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).2.2
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).1
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).2.1
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).2.2 (x.1 6)
      (mulQ (invQ ((s / 2 / 6) % 6)) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).1
      (mulQ (invQ ((s / 2 / 6) % 6)) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.1
      (mulQ (invQ ((s / 2 / 6) % 6)) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.2.1
      (mulQ (invQ ((s / 2 / 6) % 6)) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.2.2
      (mulQ (invQ ((s / 2) % 6)) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).1
      (mulQ (invQ ((s / 2) % 6)) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.1
      (mulQ (invQ ((s / 2) % 6)) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.2.1
      (mulQ (invQ ((s / 2) % 6)) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.2.2
    have hR := mkSEDom_R (mulP ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).1
      (mulP ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).2.1
      (mulP ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).2.2
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).1
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).2.1
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).2.2 (x.1 6)
      (mulQ (invQ ((s / 2 / 6) % 6)) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).1
      (mulQ (invQ ((s / 2 / 6) % 6)) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.1
      (mulQ (invQ ((s / 2 / 6) % 6)) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.2.1
      (mulQ (invQ ((s / 2 / 6) % 6)) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.2.2
      (mulQ (invQ ((s / 2) % 6)) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).1
      (mulQ (invQ ((s / 2) % 6)) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.1
      (mulQ (invQ ((s / 2) % 6)) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.2.1
      (mulQ (invQ ((s / 2) % 6)) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.2.2
    rw [hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2,
        hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2]
    dsimp only at hp1_0 hp2_0 hq1_0 hq2_0 ⊢
    rw [hp1_0, hp2_0, hq1_0, hq2_0]
    apply Prod.ext
    · funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
    · funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  · have hL := mkSEDom_L (mulP ((s / 2 / 6 / 6) / 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).1
      (mulP ((s / 2 / 6 / 6) / 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).2.1
      (mulP ((s / 2 / 6 / 6) / 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).2.2
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).1
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).2.1
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).2.2 (x.1 6)
      (mulQ (invQ ((s / 2 / 6) % 6)) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).1
      (mulQ (invQ ((s / 2 / 6) % 6)) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.1
      (mulQ (invQ ((s / 2 / 6) % 6)) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.2.1
      (mulQ (invQ ((s / 2 / 6) % 6)) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.2.2
      (mulQ (invQ ((s / 2) % 6)) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).1
      (mulQ (invQ ((s / 2) % 6)) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.1
      (mulQ (invQ ((s / 2) % 6)) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.2.1
      (mulQ (invQ ((s / 2) % 6)) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.2.2
    have hR := mkSEDom_R (mulP ((s / 2 / 6 / 6) / 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).1
      (mulP ((s / 2 / 6 / 6) / 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).2.1
      (mulP ((s / 2 / 6 / 6) / 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).2.2
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).1
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).2.1
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).2.2 (x.1 6)
      (mulQ (invQ ((s / 2 / 6) % 6)) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).1
      (mulQ (invQ ((s / 2 / 6) % 6)) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.1
      (mulQ (invQ ((s / 2 / 6) % 6)) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.2.1
      (mulQ (invQ ((s / 2 / 6) % 6)) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.2.2
      (mulQ (invQ ((s / 2) % 6)) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).1
      (mulQ (invQ ((s / 2) % 6)) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.1
      (mulQ (invQ ((s / 2) % 6)) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.2.1
      (mulQ (invQ ((s / 2) % 6)) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.2.2
    rw [hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2,
        hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2]
    dsimp only at hp1_1 hp2_1 hq1_1 hq2_1 ⊢
    rw [hp1_1, hp2_1, hq1_1, hq2_1]
    apply Prod.ext
    · funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
    · funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem aff_L (i : Fin 7) : Restriction.Aff seOracleInputs (fun x : SEDom => x.1 i) := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact .base _ (Or.inr (Or.inl ⟨0, rfl⟩))
  | 1, _ => exact .base _ (Or.inr (Or.inl ⟨1, rfl⟩))
  | 2, _ => exact .base _ (Or.inr (Or.inl ⟨2, rfl⟩))
  | 3, _ => exact .base _ (Or.inr (Or.inl ⟨3, rfl⟩))
  | 4, _ => exact .base _ (Or.inr (Or.inl ⟨4, rfl⟩))
  | 5, _ => exact .base _ (Or.inr (Or.inl ⟨5, rfl⟩))
  | 6, _ => exact .base _ (Or.inl ⟨id, rfl⟩)

private theorem aff_R (j : Fin 8) : Restriction.Aff seOracleInputs (fun x : SEDom => x.2 j) :=
  .base _ (Or.inr (Or.inr ⟨j, rfl⟩))

private theorem aff_mulP_1 (pIdx : Nat) (ia ic : Fin 7) :
    Restriction.Aff seOracleInputs (fun x : SEDom => if pIdx == 0 then x.1 ia else xor (x.1 ia) (x.1 ic)) := by
  by_cases h : (pIdx == 0) = true
  · simp only [h, ↓reduceIte]; exact aff_L ia
  · simp only [Bool.not_eq_true] at h; simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact .add (aff_L ia) (aff_L ic)

private theorem aff_mulQ_all (qIdx : Nat) (i0 i1 i2 i3 : Fin 8) :
    Restriction.Aff seOracleInputs (fun x : SEDom => (mulQ qIdx (x.2 i0) (x.2 i1) (x.2 i2) (x.2 i3)).1) ∧
    Restriction.Aff seOracleInputs (fun x : SEDom => (mulQ qIdx (x.2 i0) (x.2 i1) (x.2 i2) (x.2 i3)).2.1) ∧
    Restriction.Aff seOracleInputs (fun x : SEDom => (mulQ qIdx (x.2 i0) (x.2 i1) (x.2 i2) (x.2 i3)).2.2.1) ∧
    Restriction.Aff seOracleInputs (fun x : SEDom => (mulQ qIdx (x.2 i0) (x.2 i1) (x.2 i2) (x.2 i3)).2.2.2) := by
  match qIdx with
  | 0 => exact ⟨aff_R i0, aff_R i1, aff_R i2, aff_R i3⟩
  | 1 => exact ⟨aff_R i1, aff_R i0, aff_R i3, aff_R i2⟩
  | 2 => exact ⟨aff_R i0, .add (aff_R i0) (aff_R i1), aff_R i2, .add (aff_R i2) (aff_R i3)⟩
  | 3 => exact ⟨.add (aff_R i0) (aff_R i1), aff_R i1, .add (aff_R i2) (aff_R i3), aff_R i3⟩
  | 4 => exact ⟨.add (aff_R i0) (aff_R i1), aff_R i0, .add (aff_R i2) (aff_R i3), aff_R i2⟩
  | _ + 5 => exact ⟨aff_R i1, .add (aff_R i0) (aff_R i1), aff_R i3, .add (aff_R i2) (aff_R i3)⟩

private theorem pullSymInv_inputs (s : Nat) (f : Signal SEDom) (hf : seOracleInputs f) :
    Restriction.Aff seOracleInputs (Restriction.pull (pullSymInv s) f) := by
  rcases hf with ⟨φ, rfl⟩ | ⟨⟨iv, hiv⟩, rfl⟩ | ⟨⟨jv, hjv⟩, rfl⟩
  · apply Restriction.Aff.base; left
    refine ⟨φ, funext (fun x => ?_)⟩
    change φ ((pullSymInv s x).1 6) = φ (x.1 6)
    unfold pullSymInv; dsimp only; split <;> rfl
  · unfold pullSymInv; dsimp only
    by_cases hsw : (s % 2 == 0) = true
    · simp only [hsw, ↓reduceIte]
      dsimp only [mkSEDom, mulP]
      match iv, hiv with
      | 0, _ => exact aff_mulP_1 ((s / 2 / 6 / 6) / 2) 0 2
      | 1, _ => exact aff_mulP_1 ((s / 2 / 6 / 6) / 2) 1 6
      | 2, _ => exact aff_L 2
      | 3, _ => exact aff_mulP_1 ((s / 2 / 6 / 6) % 2) 3 5
      | 4, _ => exact aff_mulP_1 ((s / 2 / 6 / 6) % 2) 4 6
      | 5, _ => exact aff_L 5
    · simp only [Bool.not_eq_true] at hsw
      simp only [hsw, Bool.false_eq_true, ↓reduceIte]
      dsimp only [mkSEDom, mulP]
      match iv, hiv with
      | 0, _ => exact aff_mulP_1 ((s / 2 / 6 / 6) / 2) 3 5
      | 1, _ => exact aff_mulP_1 ((s / 2 / 6 / 6) / 2) 4 6
      | 2, _ => exact aff_L 5
      | 3, _ => exact aff_mulP_1 ((s / 2 / 6 / 6) % 2) 0 2
      | 4, _ => exact aff_mulP_1 ((s / 2 / 6 / 6) % 2) 1 6
      | 5, _ => exact aff_L 2
  · unfold pullSymInv; dsimp only
    by_cases hsw : (s % 2 == 0) = true
    · simp only [hsw, ↓reduceIte]
      dsimp only [mkSEDom]
      have h1 := aff_mulQ_all (invQ ((s / 2 / 6) % 6)) 0 1 2 3
      have h2 := aff_mulQ_all (invQ ((s / 2) % 6)) 4 5 6 7
      match jv, hjv with
      | 0, _ => exact h1.1
      | 1, _ => exact h1.2.1
      | 2, _ => exact h1.2.2.1
      | 3, _ => exact h1.2.2.2
      | 4, _ => exact h2.1
      | 5, _ => exact h2.2.1
      | 6, _ => exact h2.2.2.1
      | 7, _ => exact h2.2.2.2
    · simp only [Bool.not_eq_true] at hsw
      simp only [hsw, Bool.false_eq_true, ↓reduceIte]
      dsimp only [mkSEDom]
      have h1 := aff_mulQ_all (invQ ((s / 2 / 6) % 6)) 4 5 6 7
      have h2 := aff_mulQ_all (invQ ((s / 2) % 6)) 0 1 2 3
      match jv, hjv with
      | 0, _ => exact h1.1
      | 1, _ => exact h1.2.1
      | 2, _ => exact h1.2.2.1
      | 3, _ => exact h1.2.2.2
      | 4, _ => exact h2.1
      | 5, _ => exact h2.2.1
      | 6, _ => exact h2.2.2.1
      | 7, _ => exact h2.2.2.2

private def blockVal (x0 x1 x2 x3 a b c d e f g h : Bool) : Bool :=
  xor (x0 && xor (a && e) (b && g))
  (xor (x1 && xor (a && f) (b && h))
  (xor (x2 && xor (c && e) (d && g))
       (x3 && xor (c && f) (d && h))))

private theorem block_mulP (pFlag : Bool) (x0 x1 x2 x3 a b c d e f g h : Bool) :
    let a' := if pFlag then a else xor a c
    let b' := if pFlag then b else xor b d
    let y2 := if pFlag then x2 else xor x0 x2
    let y3 := if pFlag then x3 else xor x1 x3
    blockVal x0 x1 x2 x3 a' b' c d e f g h =
      blockVal x0 x1 y2 y3 a b c d e f g h := by
  cases pFlag
  · simp only [blockVal, Bool.false_eq_true, ↓reduceIte, and_xor_right, and_xor_left]
    generalize (x0 && (a && e)) = u0; generalize (x0 && (c && e)) = u1
    generalize (x0 && (b && g)) = u2; generalize (x0 && (d && g)) = u3
    generalize (x1 && (a && f)) = u4; generalize (x1 && (c && f)) = u5
    generalize (x1 && (b && h)) = u6; generalize (x1 && (d && h)) = u7
    generalize (x2 && (c && e)) = v0; generalize (x2 && (d && g)) = v1
    generalize (x3 && (c && f)) = v2; generalize (x3 && (d && h)) = v3
    cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;>
    cases u4 <;> cases u5 <;> cases u6 <;> cases u7 <;>
    cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> rfl
  · rfl

private theorem row_mulQ (qIdx : Nat) (x0 x1 a b e f g h : Bool) :
    let (e', f', g', h') := mulQ qIdx e f g h
    let (y0, y1) := match qIdx with
      | 0 => (x0, x1) | 1 => (x1, x0) | 2 => (xor x0 x1, x1)
      | 3 => (x0, xor x0 x1) | 4 => (xor x0 x1, x0) | _ => (x1, xor x0 x1)
    xor (x0 && xor (a && e') (b && g')) (x1 && xor (a && f') (b && h')) =
      xor (y0 && xor (a && e) (b && g)) (y1 && xor (a && f) (b && h)) := by
  match qIdx with
  | 0 => rfl
  | 1 | 2 | 3 | 4 | _ + 5 =>
    simp only [mulQ]
    cases x0 <;> cases x1 <;> cases a <;> cases b <;> cases e <;> cases f <;> cases g <;> cases h <;> rfl

private theorem b0_pack4 (z0 z1 z2 z3 : Bool) : b0 (pack4 z0 z1 z2 z3) = z0 := by
  cases z0 <;> cases z1 <;> cases z2 <;> cases z3 <;> decide
private theorem b1_pack4 (z0 z1 z2 z3 : Bool) : b1 (pack4 z0 z1 z2 z3) = z1 := by
  cases z0 <;> cases z1 <;> cases z2 <;> cases z3 <;> decide
private theorem b2_pack4 (z0 z1 z2 z3 : Bool) : b2 (pack4 z0 z1 z2 z3) = z2 := by
  cases z0 <;> cases z1 <;> cases z2 <;> cases z3 <;> decide
private theorem b3_pack4 (z0 z1 z2 z3 : Bool) : b3 (pack4 z0 z1 z2 z3) = z3 := by
  cases z0 <;> cases z1 <;> cases z2 <;> cases z3 <;> decide

private theorem block_conj4 (pIdx qIdx m4 : Nat) (a b c d e f g h : Bool) :
    let (a', b', c') := mulP pIdx a b c d
    let (e', f', g', h') := mulQ qIdx e f g h
    let r := conj4 pIdx qIdx m4
    blockVal (b0 m4) (b1 m4) (b2 m4) (b3 m4) a' b' c' d e' f' g' h' =
      blockVal (b0 r) (b1 r) (b2 r) (b3 r) a b c d e f g h := by
  have hp := block_mulP (pIdx == 0) (b0 m4) (b1 m4) (b2 m4) (b3 m4) a b c d
    (mulQ qIdx e f g h).1 (mulQ qIdx e f g h).2.1 (mulQ qIdx e f g h).2.2.1 (mulQ qIdx e f g h).2.2.2
  have hr1 := row_mulQ qIdx (b0 m4) (b1 m4) a b e f g h
  have hr2 := row_mulQ qIdx (if (pIdx == 0) = true then b2 m4 else xor (b0 m4) (b2 m4))
    (if (pIdx == 0) = true then b3 m4 else xor (b1 m4) (b3 m4)) c d e f g h
  match qIdx with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 =>
    dsimp only [mulP] at hp hr1 hr2 ⊢
    rw [hp]
    simp only [conj4, blockVal, b0_pack4, b1_pack4, b2_pack4, b3_pack4] at hr1 hr2 ⊢
    rw [← Bool.xor_assoc, ← Bool.xor_assoc]
    rw [hr1]
    rw [Bool.xor_assoc, Bool.xor_assoc]
    rw [hr2]

private theorem outMask_split (m : Nat) (x : SEDom) :
    outMask m x =
      xor (blockVal (b0 m) (b1 m) (b2 m) (b3 m) (x.1 0) (x.1 1) (x.1 2) (x.1 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3))
          (blockVal (b4 m) (b5 m) (b6 m) (b7 m) (x.1 3) (x.1 4) (x.1 5) (x.1 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)) := by
  simp only [outMask, outBit, blockVal, Bool.xor_assoc]

private theorem conj4_lt16 (pIdx qIdx x : Nat) : conj4 pIdx qIdx x < 16 := by
  have hpack : ∀ z0 z1 z2 z3 : Bool, pack4 z0 z1 z2 z3 < 16 := by
    intro z0 z1 z2 z3; cases z0 <;> cases z1 <;> cases z2 <;> cases z3 <;> decide
  unfold conj4
  match qIdx with | 0 | 1 | 2 | 3 | 4 | _ + 5 => exact hpack _ _ _ _

private theorem b_add16 (u v : Nat) (hu : u < 16) :
    b0 (u + 16 * v) = b0 u ∧ b1 (u + 16 * v) = b1 u ∧ b2 (u + 16 * v) = b2 u ∧ b3 (u + 16 * v) = b3 u ∧
    b4 (u + 16 * v) = b0 v ∧ b5 (u + 16 * v) = b1 v ∧ b6 (u + 16 * v) = b2 v ∧ b7 (u + 16 * v) = b3 v := by
  have h0 : (u + 16 * v) % 2 = u % 2 := by omega
  have h1 : ((u + 16 * v) / 2) % 2 = (u / 2) % 2 := by omega
  have h2 : ((u + 16 * v) / 4) % 2 = (u / 4) % 2 := by omega
  have h3 : ((u + 16 * v) / 8) % 2 = (u / 8) % 2 := by omega
  have h4 : ((u + 16 * v) / 16) % 2 = v % 2 := by omega
  have h5 : ((u + 16 * v) / 32) % 2 = (v / 2) % 2 := by omega
  have h6 : ((u + 16 * v) / 64) % 2 = (v / 4) % 2 := by omega
  have h7 : ((u + 16 * v) / 128) % 2 = (v / 8) % 2 := by omega
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, and_self]

private theorem pullSym_outMask (s m : Nat) (x : SEDom) :
    outMask m (pullSym s x) = outMask (applySym s m) x := by
  rw [outMask_split, outMask_split]
  unfold pullSym applySym
  dsimp only
  have hm_lo := b_mod16 m
  have hm_hi := b_div16 m
  have h1 := block_conj4 ((s / 2 / 6 / 6) / 2) ((s / 2 / 6) % 6) (m % 16)
    (x.1 0) (x.1 1) (x.1 2) (x.1 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3)
  have h2 := block_conj4 ((s / 2 / 6 / 6) % 2) ((s / 2) % 6) ((m / 16) % 16)
    (x.1 3) (x.1 4) (x.1 5) (x.1 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)
  have h1' := block_conj4 ((s / 2 / 6 / 6) / 2) ((s / 2 / 6) % 6) ((m / 16) % 16)
    (x.1 0) (x.1 1) (x.1 2) (x.1 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3)
  have h2' := block_conj4 ((s / 2 / 6 / 6) % 2) ((s / 2) % 6) (m % 16)
    (x.1 3) (x.1 4) (x.1 5) (x.1 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)
  split
  · have hb := b_add16 (conj4 ((s / 2 / 6 / 6) / 2) ((s / 2 / 6) % 6) (m % 16))
                       (conj4 ((s / 2 / 6 / 6) % 2) ((s / 2) % 6) ((m / 16) % 16))
                       (conj4_lt16 _ _ _)
    rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2]
    have hL := mkSEDom_L (mulP ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).1
      (mulP ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).2.1
      (mulP ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).2.2
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).1
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).2.1
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).2.2 (x.1 6)
      (mulQ ((s / 2 / 6) % 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).1
      (mulQ ((s / 2 / 6) % 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.1
      (mulQ ((s / 2 / 6) % 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.2.1
      (mulQ ((s / 2 / 6) % 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.2.2
      (mulQ ((s / 2) % 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).1
      (mulQ ((s / 2) % 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.1
      (mulQ ((s / 2) % 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.2.1
      (mulQ ((s / 2) % 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.2.2
    have hR := mkSEDom_R (mulP ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).1
      (mulP ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).2.1
      (mulP ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).2.2
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).1
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).2.1
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).2.2 (x.1 6)
      (mulQ ((s / 2 / 6) % 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).1
      (mulQ ((s / 2 / 6) % 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.1
      (mulQ ((s / 2 / 6) % 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.2.1
      (mulQ ((s / 2 / 6) % 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.2.2
      (mulQ ((s / 2) % 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).1
      (mulQ ((s / 2) % 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.1
      (mulQ ((s / 2) % 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.2.1
      (mulQ ((s / 2) % 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.2.2
    rw [hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2,
        hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2]
    dsimp only at h1 h2
    rw [hm_lo.1, hm_lo.2.1, hm_lo.2.2.1, hm_lo.2.2.2] at h1
    rw [hm_hi.1, hm_hi.2.1, hm_hi.2.2.1, hm_hi.2.2.2] at h2
    rw [h1, h2]
  · have hb := b_add16 (conj4 ((s / 2 / 6 / 6) / 2) ((s / 2 / 6) % 6) ((m / 16) % 16))
                       (conj4 ((s / 2 / 6 / 6) % 2) ((s / 2) % 6) (m % 16))
                       (conj4_lt16 _ _ _)
    rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2]
    have hL := mkSEDom_L (mulP ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).1
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).2.1
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).2.2
      (mulP ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).1
      (mulP ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).2.1
      (mulP ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).2.2 (x.1 6)
      (mulQ ((s / 2) % 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).1
      (mulQ ((s / 2) % 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.1
      (mulQ ((s / 2) % 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.2.1
      (mulQ ((s / 2) % 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.2.2
      (mulQ ((s / 2 / 6) % 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).1
      (mulQ ((s / 2 / 6) % 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.1
      (mulQ ((s / 2 / 6) % 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.2.1
      (mulQ ((s / 2 / 6) % 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.2.2
    have hR := mkSEDom_R (mulP ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).1
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).2.1
      (mulP ((s / 2 / 6 / 6) % 2) (x.1 3) (x.1 4) (x.1 5) (x.1 6)).2.2
      (mulP ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).1
      (mulP ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).2.1
      (mulP ((s / 2 / 6 / 6) / 2) (x.1 0) (x.1 1) (x.1 2) (x.1 6)).2.2 (x.1 6)
      (mulQ ((s / 2) % 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).1
      (mulQ ((s / 2) % 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.1
      (mulQ ((s / 2) % 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.2.1
      (mulQ ((s / 2) % 6) (x.2 4) (x.2 5) (x.2 6) (x.2 7)).2.2.2
      (mulQ ((s / 2 / 6) % 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).1
      (mulQ ((s / 2 / 6) % 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.1
      (mulQ ((s / 2 / 6) % 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.2.1
      (mulQ ((s / 2 / 6) % 6) (x.2 0) (x.2 1) (x.2 2) (x.2 3)).2.2.2
    rw [hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2,
        hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2]
    dsimp only at h1' h2'
    rw [hm_hi.1, hm_hi.2.1, hm_hi.2.2.1, hm_hi.2.2.2] at h1'
    rw [hm_lo.1, hm_lo.2.1, hm_lo.2.2.1, hm_lo.2.2.2] at h2'
    rw [h2', h1', Bool.xor_comm]

private theorem checkSubspace_mem (gens : List Nat) (sym : Nat) :
    ∀ cs ms, checkSubspace gens sym cs ms = true →
    ∀ c ∈ cs, ∃ m, xorMask gens m = applySym sym c := by
  intro cs ms hchk
  induction cs generalizing ms with
  | nil => intro c hc; cases hc
  | cons c cs ih =>
    cases ms with
    | nil => simp [checkSubspace] at hchk
    | cons m ms =>
      simp only [checkSubspace, Bool.and_eq_true, beq_iff_eq] at hchk
      intro x hx
      cases hx with
      | head => exact ⟨m, hchk.1⟩
      | tail _ hmem => exact ih ms hchk.2 x hmem

private theorem transport_subspace {k : Nat} (gens chGens : List Nat) (sym : Nat) (masks : List Nat)
    (hsub : checkSubspace gens sym chGens masks = true)
    (p : Restriction.Program k seOracleInputs (outSpace gens)) :
    Restriction.Program k seOracleInputs (outSpace chGens) := by
  have p1 : Restriction.Program k seOracleInputs (outSpace (chGens.map (applySym sym))) := by
    apply Restriction.decode p
    rintro f ⟨h, hh, rfl⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hh
    obtain ⟨m, hm⟩ := checkSubspace_mem gens sym chGens masks hsub c hc
    rw [← hm]
    exact outMask_xorMask gens m (fun g hg => .base _ ⟨g, hg, rfl⟩)
  have p2 := Restriction.programPull p1 (pullSymInv sym) (pullSymInv_inputs sym)
  apply Restriction.decode p2
  rintro f ⟨c, hc, rfl⟩
  apply Restriction.Aff.base
  refine ⟨outMask (applySym sym c), ⟨applySym sym c, List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩, ?_⟩
  funext x
  change outMask c x = outMask (applySym sym c) (pullSymInv sym x)
  rw [← pullSym_outMask, pullSym_right_inv]

/-! ### 4. Reverse bridge and soundness of biorthogonal elimination -/

private theorem aff_unbridge {D : Type} {B : (D → Bool) → Prop} {f : D → Bool}
    (h : PrivateVariables.Aff B f) : Restriction.Aff B f := by
  induction h with
  | const c => exact .konst c
  | signal hf => exact .base _ hf
  | add _ _ ih jh => exact .add ih jh

private theorem program_unbridge {D : Type} {k : Nat} {B : (D → Bool) → Prop} {outs : List (D → Bool)}
    (p : PrivateVariables.Program k B outs) :
    Restriction.Program k B (fun f => f ∈ outs) := by
  induction p with
  | done h => exact .done (fun f hf => aff_unbridge (h f hf))
  | gate hf hg _ ih => exact .gate (aff_unbridge hf) (aff_unbridge hg) ih

private def concatBits : {a b : Nat} → Bits a → Bits b → Bits (b + a)
  | 0, _, (), tR => tR
  | _ + 1, _, (x, xs), tR => (x, concatBits xs tR)

private def splitBits : (a b : Nat) → Bits (b + a) → Bits a × Bits b
  | 0, _, t => ((), t)
  | a + 1, b, (x, rest) =>
    let (tL, tR) := splitBits a b rest
    ((x, tL), tR)

private theorem dot_concat (a b : Nat) (cL vL : Bits a) (cR vR : Bits b) :
    PrivateVariables.dot (b + a) (concatBits cL cR) (concatBits vL vR) =
      xor (PrivateVariables.dot a cL vL) (PrivateVariables.dot b cR vR) := by
  induction a with
  | zero => cases cL; cases vL; simp [PrivateVariables.dot, concatBits]
  | succ a ih =>
    rcases cL with ⟨c, cs⟩; rcases vL with ⟨v, vs⟩
    change xor (c && v) (PrivateVariables.dot (b + a) (concatBits cs cR) (concatBits vs vR)) =
      xor (xor (c && v) (PrivateVariables.dot a cs vs)) (PrivateVariables.dot b cR vR)
    rw [ih cs vs, Bool.xor_assoc]

private theorem concat_split (a b : Nat) (t : Bits (b + a)) :
    concatBits (splitBits a b t).1 (splitBits a b t).2 = t := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rcases t with ⟨x, rest⟩
    exact Prod.ext rfl (ih rest)

private def linComb7 : (vs : List Nat) → Bits vs.length → LVec
  | [], () => fun _ => false
  | v :: vs, (t, ts) => if t then addL (vec7 v) (linComb7 vs ts) else linComb7 vs ts

private def linComb8 : (ws : List Nat) → Bits ws.length → RVec
  | [], () => fun _ => false
  | w :: ws, (t, ts) => if t then addR (vec8 w) (linComb8 ws ts) else linComb8 ws ts

private def listBit7 (i : Fin 7) : (vs : List Nat) → Bits vs.length
  | [] => ()
  | v :: vs => (vec7 v i, listBit7 i vs)

private def listBit8 (j : Fin 8) : (ws : List Nat) → Bits ws.length
  | [] => ()
  | w :: ws => (vec8 w j, listBit8 j ws)

private theorem linComb7_eq_dot (i : Fin 7) :
    ∀ (vs : List Nat) (t : Bits vs.length),
      linComb7 vs t i = PrivateVariables.dot vs.length (listBit7 i vs) t := by
  intro vs
  induction vs with
  | nil => intro t; cases t; rfl
  | cons v vs ih =>
    rintro ⟨b, bs⟩
    cases b <;> simp [linComb7, listBit7, PrivateVariables.dot, addL, ih bs]

private theorem linComb8_eq_dot (j : Fin 8) :
    ∀ (ws : List Nat) (t : Bits ws.length),
      linComb8 ws t j = PrivateVariables.dot ws.length (listBit8 j ws) t := by
  intro ws
  induction ws with
  | nil => intro t; cases t; rfl
  | cons w ws ih =>
    rintro ⟨b, bs⟩
    cases b <;> simp [linComb8, listBit8, PrivateVariables.dot, addR, ih bs]

private theorem linComb7_bit6 :
    ∀ (vs : List Nat), vs.all (fun v => v < 64) = true → ∀ (t : Bits vs.length),
      linComb7 vs t 6 = false := by
  intro vs
  induction vs with
  | nil => intro _ t; cases t; rfl
  | cons v vs ih =>
    intro h64 ⟨b, bs⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h64
    have hb6 : b6 v = false := by
      unfold b6
      have : v / 64 = 0 := Nat.div_eq_of_lt h64.1
      simp [this]
    cases b
    · simpa [linComb7] using ih h64.2 bs
    · simp [linComb7, addL, vec7, hb6, ih h64.2 bs]

private def listDot8F (f : Nat → Nat) (R : RVec) : (vs : List Nat) → Bits vs.length
  | [] => ()
  | v :: vs => (dot8Vec (f v) R, listDot8F f R vs)

private def listDot7F (f : Nat → Nat) (L : LVec) : (ws : List Nat) → Bits ws.length
  | [] => ()
  | w :: ws => (dot7Vec (f w) L, listDot7F f L ws)

private theorem outMask_linComb7 (m : Nat) :
    ∀ (vs : List Nat) (t : Bits vs.length) (R : RVec),
      outMask m (linComb7 vs t, R) =
        PrivateVariables.dot vs.length (listDot8F (actLeft m) R vs) t := by
  intro vs
  induction vs with
  | nil => intro t R; cases t; simp [linComb7, outMask_zeroL, PrivateVariables.dot]
  | cons v vs ih =>
    rintro ⟨b, bs⟩ R
    cases b
    · simp only [linComb7, Bool.false_eq_true, ↓reduceIte, listDot8F, List.length_cons,
                 PrivateVariables.dot, Bool.and_false, Bool.false_xor]
      exact ih bs R
    · simp only [linComb7, ↓reduceIte, outMask_addL, outMask_vec7, listDot8F, List.length_cons,
                 PrivateVariables.dot, Bool.and_true]
      exact congrArg (xor (dot8Vec (actLeft m v) R)) (ih bs R)

private theorem outMask_linComb8 (m : Nat) :
    ∀ (ws : List Nat) (t : Bits ws.length) (L : LVec),
      outMask m (L, linComb8 ws t) =
        PrivateVariables.dot ws.length (listDot7F (actRight m) L ws) t := by
  intro ws
  induction ws with
  | nil => intro t L; cases t; simp [linComb8, outMask_zeroR, PrivateVariables.dot]
  | cons w ws ih =>
    rintro ⟨b, bs⟩ L
    cases b
    · simp only [linComb8, Bool.false_eq_true, ↓reduceIte, listDot7F, List.length_cons,
                 PrivateVariables.dot, Bool.and_false, Bool.false_xor]
      exact ih bs L
    · simp only [linComb8, ↓reduceIte, outMask_addR, outMask_vec8, listDot7F, List.length_cons,
                 PrivateVariables.dot, Bool.and_true]
      exact congrArg (xor (dot7Vec (actRight m w) L)) (ih bs L)

private theorem outMask_linComb7_zero (m : Nat) :
    ∀ (vs : List Nat), vs.all (fun v => actLeft m v == 0) = true →
      ∀ (t : Bits vs.length) (R : RVec),
        outMask m (linComb7 vs t, R) = false := by
  intro vs
  induction vs with
  | nil => intro _ t R; cases t; exact outMask_zeroL m R
  | cons v vs ih =>
    intro hz ⟨b, bs⟩ R
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hz
    cases b
    · simpa [linComb7] using ih hz.2 bs R
    · simp [linComb7, outMask_addL, outMask_vec7, hz.1, dot8Vec_zero, ih hz.2 bs R]

private theorem outMask_linComb8_zero (m : Nat) :
    ∀ (ws : List Nat), ws.all (fun w => actRight m w == 0) = true →
      ∀ (t : Bits ws.length) (L : LVec),
        outMask m (L, linComb8 ws t) = false := by
  intro ws
  induction ws with
  | nil => intro _ t L; cases t; exact outMask_zeroR m L
  | cons w ws ih =>
    intro hz ⟨b, bs⟩ L
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hz
    cases b
    · simpa [linComb8] using ih hz.2 bs L
    · simp [linComb8, outMask_addR, outMask_vec8, hz.1, dot7Vec_zero, ih hz.2 bs L]

private theorem outMask_iso_zero (extra : Nat) :
    ∀ (vs ws : List Nat),
      vs.all (fun v => ws.all (fun w => !(dot8 (actLeft extra v) w))) = true →
      ∀ (tL : Bits vs.length) (tR : Bits ws.length),
        outMask extra (linComb7 vs tL, linComb8 ws tR) = false := by
  intro vs
  induction vs with
  | nil => intro ws _ tL tR; cases tL; exact outMask_zeroL extra _
  | cons v vs ih =>
    intro ws hiso ⟨b, bs⟩ tR
    simp only [List.all_cons, Bool.and_eq_true] at hiso
    cases b
    · simpa [linComb7] using ih ws hiso.2 bs tR
    · simp only [linComb7, ↓reduceIte, outMask_addL, ih ws hiso.2 bs tR, Bool.xor_false, outMask_vec7]
      have hw := hiso.1
      clear ih hiso
      induction ws with
      | nil => cases tR; exact dot8Vec_zeroR _
      | cons w ws ihw =>
        rcases tR with ⟨c, cs⟩
        simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hw
        cases c
        · simpa [linComb8] using ihw cs hw.2
        · simp [linComb8, dot8Vec_addR, dot8Vec_vec8, hw.1, ihw cs hw.2]

private def pickBit (i : Nat) : (j : Nat) → (ls : List Nat) → Bits ls.length → Bool
  | _, [], () => false
  | j, _ :: ls, (x, xs) => if i == j then x else pickBit i (j + 1) ls xs

private def sufBitsGen (j0 i : Nat) (us : List Nat) (tU : Bits us.length) : (n : Nat) → Bits n
  | 0 => ()
  | n + 1 => (pickBit i j0 us tU, sufBitsGen j0 (i + 1) us tU n)

private theorem sufBitsGen_cons (j0 : Nat) (u : Nat) (us : List Nat) (x : Bool) (xs : Bits us.length) :
    ∀ (n k : Nat), j0 < k →
      sufBitsGen j0 k (u :: us) (x, xs) n = sufBitsGen (j0 + 1) k us xs n := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro k hk
    have hne : (k == j0) = false := beq_false_of_ne (by omega)
    simp only [sufBitsGen, pickBit, hne, Bool.false_eq_true, ↓reduceIte]
    exact Prod.ext rfl (ih (k + 1) (by omega))

private theorem sufBitsGen_eq :
    ∀ (us : List Nat) (j0 : Nat) (tU : Bits us.length),
      sufBitsGen j0 j0 us tU us.length = tU := by
  intro us
  induction us with
  | nil => intro _ tU; cases tU; rfl
  | cons u us ih =>
    intro j0 ⟨x, xs⟩
    simp only [List.length_cons, sufBitsGen, pickBit, beq_self_eq_true, ↓reduceIte]
    rw [sufBitsGen_cons j0 u us x xs us.length (j0 + 1) (by omega)]
    exact Prod.ext rfl (ih (j0 + 1) xs)

private theorem dot8Vec_linComb8 (m i : Nat) :
    ∀ (us : List Nat) (j : Nat), checkBiorthCol dot8 i m j us = true → ∀ (t : Bits us.length),
      dot8Vec m (linComb8 us t) = (if i < j then false else pickBit i j us t) := by
  intro us
  induction us with
  | nil => intro j _ t; cases t; simp [linComb8, dot8Vec_zeroR, pickBit]
  | cons u us ih =>
    intro j hcol ⟨x, xs⟩
    simp only [checkBiorthCol, Bool.and_eq_true, beq_iff_eq] at hcol
    have ih' := ih (j + 1) hcol.2 xs
    cases x
    · simp only [linComb8, Bool.false_eq_true, ↓reduceIte, ih', pickBit]
      by_cases hlt : i < j
      · have hlt' : i < j + 1 := by omega
        simp [hlt, hlt']
      · by_cases heq : i = j
        · subst heq; simp
        · have hne : (i == j) = false := beq_false_of_ne heq
          have hlt' : ¬ (i < j + 1) := by omega
          simp [hlt, hlt', hne]
    · simp only [linComb8, ↓reduceIte, dot8Vec_addR, dot8Vec_vec8, hcol.1, ih', pickBit]
      by_cases hlt : i < j
      · have hne : (i == j) = false := beq_false_of_ne (by omega)
        have hlt' : i < j + 1 := by omega
        simp [hlt, hlt', hne]
      · by_cases heq : i = j
        · subst heq; simp
        · have hne : (i == j) = false := beq_false_of_ne heq
          have hlt' : ¬ (i < j + 1) := by omega
          simp [hlt, hlt', hne]

private theorem dot7Vec_linComb7 (m i : Nat) :
    ∀ (us : List Nat) (j : Nat), checkBiorthCol dot7 i m j us = true → ∀ (t : Bits us.length),
      dot7Vec m (linComb7 us t) = (if i < j then false else pickBit i j us t) := by
  intro us
  induction us with
  | nil => intro j _ t; cases t; simp [linComb7, dot7Vec_zeroL, pickBit]
  | cons u us ih =>
    intro j hcol ⟨x, xs⟩
    simp only [checkBiorthCol, Bool.and_eq_true, beq_iff_eq] at hcol
    have ih' := ih (j + 1) hcol.2 xs
    cases x
    · simp only [linComb7, Bool.false_eq_true, ↓reduceIte, ih', pickBit]
      by_cases hlt : i < j
      · have hlt' : i < j + 1 := by omega
        simp [hlt, hlt']
      · by_cases heq : i = j
        · subst heq; simp
        · have hne : (i == j) = false := beq_false_of_ne heq
          have hlt' : ¬ (i < j + 1) := by omega
          simp [hlt, hlt', hne]
    · simp only [linComb7, ↓reduceIte, dot7Vec_addL, dot7Vec_vec7, hcol.1, ih', pickBit]
      by_cases hlt : i < j
      · have hne : (i == j) = false := beq_false_of_ne (by omega)
        have hlt' : i < j + 1 := by omega
        simp [hlt, hlt', hne]
      · by_cases heq : i = j
        · subst heq; simp
        · have hne : (i == j) = false := beq_false_of_ne heq
          have hlt' : ¬ (i < j + 1) := by omega
          simp [hlt, hlt', hne]

private theorem biorth8_surj (f : Nat → Nat) (vs us : List Nat)
    (hb : checkBiorth dot8 (vs.map f) us = true) (t : Bits vs.length) :
    ∃ R : RVec, listDot8F f R vs = t := by
  simp only [checkBiorth, Bool.and_eq_true, beq_iff_eq, List.length_map] at hb
  obtain ⟨hlen, hrow⟩ := hb
  let tU : Bits us.length := hlen ▸ t
  refine ⟨linComb8 us tU, ?_⟩
  have aux : ∀ (ls : List Nat) (i : Nat), checkBiorthRow dot8 us i (ls.map f) = true →
      listDot8F f (linComb8 us tU) ls = sufBitsGen 0 i us tU ls.length := by
    intro ls
    induction ls with
    | nil => intro _ _; rfl
    | cons v ls ih =>
      intro i hrow'
      simp only [List.map_cons, checkBiorthRow, Bool.and_eq_true] at hrow'
      have hhead := dot8Vec_linComb8 (f v) i us 0 hrow'.1 tU
      have h0 : ¬ (i < 0) := by omega
      simp only [h0, ↓reduceIte] at hhead
      exact Prod.ext hhead (ih (i + 1) hrow'.2)
  rw [aux vs 0 hrow]
  clear aux hrow
  have hcast : ∀ (a : Nat) (h : a = us.length) (x : Bits a), sufBitsGen 0 0 us (h ▸ x) a = x := by
    intro a h
    cases h
    intro x
    exact sufBitsGen_eq us 0 x
  exact hcast vs.length hlen t

private theorem biorth7_surj (f : Nat → Nat) (ws us : List Nat)
    (hb : checkBiorth dot7 (ws.map f) us = true) (t : Bits ws.length) :
    ∃ L : LVec, listDot7F f L ws = t := by
  simp only [checkBiorth, Bool.and_eq_true, beq_iff_eq, List.length_map] at hb
  obtain ⟨hlen, hrow⟩ := hb
  let tU : Bits us.length := hlen ▸ t
  refine ⟨linComb7 us tU, ?_⟩
  have aux : ∀ (ls : List Nat) (i : Nat), checkBiorthRow dot7 us i (ls.map f) = true →
      listDot7F f (linComb7 us tU) ls = sufBitsGen 0 i us tU ls.length := by
    intro ls
    induction ls with
    | nil => intro _ _; rfl
    | cons w ls ih =>
      intro i hrow'
      simp only [List.map_cons, checkBiorthRow, Bool.and_eq_true] at hrow'
      have hhead := dot7Vec_linComb7 (f w) i us 0 hrow'.1 tU
      have h0 : ¬ (i < 0) := by omega
      simp only [h0, ↓reduceIte] at hhead
      exact Prod.ext hhead (ih (i + 1) hrow'.2)
  rw [aux ws 0 hrow]
  clear aux hrow
  have hcast : ∀ (a : Nat) (h : a = us.length) (x : Bits a), sufBitsGen 0 0 us (h ▸ x) a = x := by
    intro a h
    cases h
    intro x
    exact sufBitsGen_eq us 0 x
  exact hcast ws.length hlen t

private theorem elim_step {k : Nat} (gens chGens : List Nat) (sym extra extraMask : Nat)
    (childMasks vL uR vR uL : List Nat)
    (hextra : xorMask gens extraMask = extra)
    (hsub : checkSubspace gens sym chGens childMasks = true)
    (hvL64 : vL.all (fun v => v < 64) = true)
    (hHinv : (chGens.map (applySym sym)).all (fun h =>
      vL.all (fun v => actLeft h v == 0) && vR.all (fun w => actRight h w == 0)) = true)
    (hiso : vL.all (fun v => vR.all (fun w => !(dot8 (actLeft extra v) w))) = true)
    (hbL : checkBiorth dot8 (vL.map (actLeft extra)) uR = true)
    (hbR : checkBiorth dot7 (vR.map (actRight extra)) uL = true)
    (p : Restriction.Program k seOracleInputs (outSpace gens)) :
    ∃ r, k = vL.length + vR.length + r ∧
      Restriction.Program r seOracleInputs (outSpace chGens) := by
  let kL := vL.length
  let kR := vR.length
  let H := chGens.map (applySym sym)
  -- First decode `extra` and every `h ∈ H` from `outSpace gens`.
  have pH : Restriction.Program k seOracleInputs (outSpace (extra :: H)) := by
    apply Restriction.decode p
    rintro f ⟨m, hm, rfl⟩
    cases hm with
    | head =>
      rw [← hextra]
      exact outMask_xorMask gens extraMask (fun g hg => .base _ ⟨g, hg, rfl⟩)
    | tail _ hmem =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨cm, hcm⟩ := checkSubspace_mem gens sym chGens childMasks hsub c hc
      rw [← hcm]
      exact outMask_xorMask gens cm (fun g hg => .base _ ⟨g, hg, rfl⟩)
  -- Define the private shift chart `SEDom × Bits (kR + kL) → SEDom`.
  let sh : SEDom × Bits (kR + kL) → SEDom := fun z =>
    let (tL, tR) := splitBits kL kR z.2
    (addL z.1.1 (linComb7 vL tL), addR z.1.2 (linComb8 vR tR))
  -- Every signal in `seOracleInputs` pulls back to `Mixed (kR + kL) seOracleInputs`.
  have mapIn : ∀ f, seOracleInputs f →
      PrivateVariables.Aff (Mixed (kR + kL) seOracleInputs) (Restriction.pull sh f) := by
    rintro f (⟨φ, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩)
    · apply PrivateVariables.Aff.signal
      refine ⟨fun x => φ (x.1 6), PrivateVariables.zero (kR + kL),
              .signal (Or.inl ⟨φ, rfl⟩), ?_⟩
      funext ⟨x, t⟩
      simp only [Restriction.pull, sh, mix, PrivateVariables.dot_zero, Bool.xor_false, addL]
      rw [linComb7_bit6 vL hvL64 (splitBits kL kR t).1, Bool.xor_false]
    · apply PrivateVariables.Aff.signal
      let mask : Bits (kR + kL) := concatBits (listBit7 ⟨i.val, by omega⟩ vL) (PrivateVariables.zero kR)
      refine ⟨fun x => x.1 ⟨i.val, by omega⟩, mask, .signal (Or.inr (Or.inl ⟨i, rfl⟩)), ?_⟩
      funext ⟨x, t⟩
      simp only [Restriction.pull, sh, mix, addL, linComb7_eq_dot, mask]
      have hdot := dot_concat kL kR (listBit7 ⟨i.val, by omega⟩ vL) (splitBits kL kR t).1
                                    (PrivateVariables.zero kR) (splitBits kL kR t).2
      rw [concat_split kL kR t, PrivateVariables.dot_zero, Bool.xor_false] at hdot
      rw [hdot]
    · apply PrivateVariables.Aff.signal
      let mask : Bits (kR + kL) := concatBits (PrivateVariables.zero kL) (listBit8 j vR)
      refine ⟨fun x => x.2 j, mask, .signal (Or.inr (Or.inr ⟨j, rfl⟩)), ?_⟩
      funext ⟨x, t⟩
      simp only [Restriction.pull, sh, mix, addR, linComb8_eq_dot, mask]
      have hdot := dot_concat kL kR (PrivateVariables.zero kL) (splitBits kL kR t).1
                                    (listBit8 j vR) (splitBits kL kR t).2
      rw [concat_split kL kR t, PrivateVariables.dot_zero, Bool.false_xor] at hdot
      rw [hdot]
  -- Define `coeff : SEDom → Bits (kR + kL)` for `extra`.
  let coeff : SEDom → Bits (kR + kL) := fun x =>
    concatBits (listDot8F (actLeft extra) x.2 vL) (listDot7F (actRight extra) x.1 vR)
  -- Prove `outMask extra (sh z) = target (kR + kL) (outMask extra) coeff z.1 z.2`.
  have hextra_target : Restriction.pull sh (outMask extra) =
      fun z => PrivateVariables.target (kR + kL) (outMask extra) coeff z.1 z.2 := by
    funext ⟨⟨L, R⟩, t⟩
    simp only [Restriction.pull, sh, PrivateVariables.target, coeff]
    have hdot := dot_concat kL kR (listDot8F (actLeft extra) R vL) (splitBits kL kR t).1
                                  (listDot7F (actRight extra) L vR) (splitBits kL kR t).2
    rw [concat_split kL kR t] at hdot
    rw [hdot, outMask_addL, outMask_addR, outMask_addR]
    rw [outMask_iso_zero extra vL vR hiso, Bool.xor_false]
    rw [outMask_linComb7, outMask_linComb8]
    generalize outMask extra (L, R) = a
    generalize PrivateVariables.dot kL (listDot8F (actLeft extra) R vL) (splitBits kL kR t).1 = b
    generalize PrivateVariables.dot kR (listDot7F (actRight extra) L vR) (splitBits kL kR t).2 = c
    cases a <;> cases b <;> cases c <;> rfl
  -- Surjectivity of `coeff` from biorthogonality!
  have hsurj : ∀ t : Bits (kR + kL), ∃ x : SEDom, coeff x = t := by
    intro t
    obtain ⟨R, hR⟩ := biorth8_surj (actLeft extra) vL uR hbL (splitBits kL kR t).1
    obtain ⟨L, hL⟩ := biorth7_surj (actRight extra) vR uL hbR (splitBits kL kR t).2
    refine ⟨(L, R), ?_⟩
    simp only [coeff, hR, hL]
    exact concat_split kL kR t
  -- Bridge `pH` to `PrivateVariables.Program`, eliminate `kR + kL` variables, unbridge back!
  let outs : List (SEDom × Bits (kR + kL) → Bool) :=
    (extra :: H).map (fun m => Restriction.pull sh (outMask m))
  have pp : PrivateVariables.Program k (Mixed (kR + kL) seOracleInputs) outs := by
    have p1 := Restriction.programPull pH sh (C := image sh seOracleInputs) (fun f hf => .base _ ⟨f, hf, rfl⟩)
    apply HardPair.program_bridge p1 (by rintro _ ⟨f, hf, rfl⟩; exact mapIn f hf)
    intro f hf
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
    exact ⟨outMask m, ⟨m, hm, rfl⟩, rfl⟩
  have hmem : (fun z : SEDom × Bits (kR + kL) =>
      PrivateVariables.target (kR + kL) (outMask extra) coeff z.1 z.2) ∈ outs := by
    rw [← hextra_target]
    exact List.mem_map.mpr ⟨extra, .head _, rfl⟩
  obtain ⟨r, sec, hr, p2⟩ := PrivateVariables.eliminate_section k (kR + kL) seOracleInputs
    (outMask extra) coeff hsurj outs hmem pp
  -- Every `h ∈ H` is invariant under `sh`, hence unchanged by `liftSection sec`!
  have p3 : Restriction.Program r seOracleInputs (outSpace H) := by
    have pu := program_unbridge p2
    apply Restriction.decode pu
    rintro f ⟨h, hh, rfl⟩
    apply Restriction.Aff.base
    apply List.mem_map.mpr
    refine ⟨Restriction.pull sh (outMask h), List.mem_map.mpr ⟨h, .tail _ hh, rfl⟩, ?_⟩
    funext x
    have hinv := List.all_eq_true.mp hHinv h hh
    simp only [Bool.and_eq_true] at hinv
    simp only [PrivateVariables.pull, liftSection, Restriction.pull, sh]
    rw [outMask_addL, outMask_addR, outMask_addR]
    rw [outMask_linComb7_zero h vL hinv.1, outMask_linComb8_zero h vR hinv.2,
        outMask_linComb7_zero h vL hinv.1]
    simp
  -- Transport from `H = chGens.map (applySym sym)` to `chGens`!
  have p4 : Restriction.Program r seOracleInputs (outSpace chGens) := by
    have pPull := Restriction.programPull p3 (pullSymInv sym) (pullSymInv_inputs sym)
    apply Restriction.decode pPull
    rintro f ⟨c, hc, rfl⟩
    apply Restriction.Aff.base
    refine ⟨outMask (applySym sym c), ⟨applySym sym c, List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩, ?_⟩
    funext x
    change outMask c x = outMask (applySym sym c) (pullSymInv sym x)
    rw [← pullSym_outMask, pullSym_right_inv]
  exact ⟨r, by omega, p4⟩

/-! ### 5. Soundness of the last-gate cut rule -/

private theorem hpGensAux_decode {C : Family SEDom} (piv : Nat) (gs : List Nat) (m : Nat)
    (hpiv : Restriction.Aff C (outMask piv)) (hgs : ∀ g ∈ gs, Restriction.Aff C (outMask g)) :
    ∀ h ∈ hpGensAux piv gs m, Restriction.Aff C (outMask h) := by
  induction gs generalizing m with
  | nil => intro h hh; cases hh
  | cons g gs ih =>
    intro h hh
    simp only [hpGensAux, List.mem_cons] at hh
    rcases hh with rfl | hmem
    · split
      · have e : outMask (xor8 g piv) = Restriction.plus (outMask g) (outMask piv) :=
          funext (fun x => outMask_xor8 g piv x)
        rw [e]; exact .add (hgs g (.head _)) hpiv
      · exact hgs g (.head _)
    · exact ih (m / 2) (fun x hx => hgs x (.tail _ hx)) h hmem

private theorem hpGens_decode {C : Family SEDom} (gens : List Nat) (norm : Nat)
    (hgs : ∀ g ∈ gens, Restriction.Aff C (outMask g)) :
    ∀ h ∈ hpGens gens norm, Restriction.Aff C (outMask h) := by
  induction gens generalizing norm with
  | nil => intro h hh; cases hh
  | cons g gs ih =>
    intro h hh
    simp only [hpGens] at hh
    split at hh
    · exact hpGensAux_decode g gs (norm / 2) (hgs g (.head _))
        (fun x hx => hgs x (.tail _ hx)) h hh
    · simp only [List.mem_cons] at hh
      rcases hh with rfl | hmem
      · exact hgs _ (.head _)
      · exact ih (norm / 2) (fun x hx => hgs x (.tail _ hx)) h hmem

private theorem lastCut_aux {C : Family SEDom} {w : Signal SEDom} (piv : Nat) (bp : Signal SEDom)
    (hbp : Restriction.Aff C bp) (ep : outMask piv = Restriction.plus bp (Restriction.scale true w))
    (gs : List Nat)
    (dec : ∀ g ∈ gs, ∃ c b, Restriction.Aff C b ∧ outMask g = Restriction.plus b (Restriction.scale c w)) :
    ∃ m, m < 2 ^ gs.length ∧ ∀ h ∈ hpGensAux piv gs m, Restriction.Aff C (outMask h) := by
  induction gs with
  | nil => exact ⟨0, by decide, fun h hh => by cases hh⟩
  | cons g gs ih =>
    obtain ⟨c, b, hb, eg⟩ := dec g (.head _)
    obtain ⟨m, hm, hAff⟩ := ih (fun x hx => dec x (.tail _ hx))
    refine ⟨2 * m + (if c then 1 else 0), ?_, ?_⟩
    · simp only [List.length_cons, Nat.pow_succ]; cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · intro h hh
      simp only [hpGensAux, List.mem_cons] at hh
      have hdiv : (2 * m + (if c then 1 else 0)) / 2 = m := by
        cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      rcases hh with rfl | hmem
      · cases c
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have hmod : ((2 * m) % 2 == 1) = false := by
            have : (2 * m) % 2 = 0 := by omega
            rw [this]; rfl
          simp only [hmod, Bool.false_eq_true, ↓reduceIte]
          have e : outMask g = b := by
            rw [eg]; funext x; simp [Restriction.plus, Restriction.scale]
          rw [e]; exact hb
        · simp only [↓reduceIte]
          have hmod : ((2 * m + 1) % 2 == 1) = true := by
            have : (2 * m + 1) % 2 = 1 := by omega
            rw [this]; rfl
          simp only [hmod, ↓reduceIte]
          have e : outMask (xor8 g piv) = Restriction.plus b bp := by
            funext x
            rw [outMask_xor8, eg, ep]
            simp only [Restriction.plus, Restriction.scale, Bool.true_and]
            cases b x <;> cases bp x <;> cases w x <;> rfl
          rw [e]; exact .add hb hbp
      · rw [hdiv] at hmem
        exact hAff h hmem

private theorem lastCut_list {C : Family SEDom} {w : Signal SEDom} (gens : List Nat)
    (dec : ∀ g ∈ gens, ∃ c b, Restriction.Aff C b ∧ outMask g = Restriction.plus b (Restriction.scale c w)) :
    (∀ g ∈ gens, Restriction.Aff C (outMask g)) ∨
    ∃ norm, 1 ≤ norm ∧ norm < 2 ^ gens.length ∧
      ∀ h ∈ hpGens gens norm, Restriction.Aff C (outMask h) := by
  induction gens with
  | nil => exact Or.inl (fun g hg => by cases hg)
  | cons g gs ih =>
    obtain ⟨c, b, hb, eg⟩ := dec g (.head _)
    cases c
    · have hg : Restriction.Aff C (outMask g) := by
        have e : outMask g = b := by rw [eg]; funext x; simp [Restriction.plus, Restriction.scale]
        rw [e]; exact hb
      rcases ih (fun x hx => dec x (.tail _ hx)) with hall | ⟨norm, h1, h2, hAff⟩
      · left
        intro x hx; cases hx with
        | head => exact hg
        | tail _ hm => exact hall x hm
      · right
        refine ⟨2 * norm, by omega, ?_, ?_⟩
        · simp only [List.length_cons, Nat.pow_succ]; omega
        · intro h hh
          have hmod : ((2 * norm) % 2 == 1) = false := by
            have : (2 * norm) % 2 = 0 := by omega
            rw [this]; rfl
          have hdiv : (2 * norm) / 2 = norm := by omega
          simp only [hpGens, hmod, Bool.false_eq_true, ↓reduceIte, hdiv, List.mem_cons] at hh
          rcases hh with rfl | hmem
          · exact hg
          · exact hAff h hmem
    · right
      obtain ⟨m, hm, hAff⟩ := lastCut_aux g b hb eg gs (fun x hx => dec x (.tail _ hx))
      refine ⟨2 * m + 1, by omega, ?_, ?_⟩
      · simp only [List.length_cons, Nat.pow_succ]; omega
      · intro h hh
        have hmod : ((2 * m + 1) % 2 == 1) = true := by
          have : (2 * m + 1) % 2 = 1 := by omega
          rw [this]; rfl
        have hdiv : (2 * m + 1) / 2 = m := by omega
        simp only [hpGens, hmod, ↓reduceIte, hdiv] at hh
        exact hAff h hh

/-! ### 6. Main certificate soundness theorem and corollaries -/

private theorem checkCutBranches_mem (i bound expected : Nat) (gens : List Nat) :
    ∀ (fuel : Nat) (branches : List CutBranch) (start norm : Nat),
      branches.length ≤ fuel →
      checkCutBranches i bound expected gens start branches = true →
      start ≤ norm → norm < expected →
      ∃ br, checkOneBranch i bound gens norm br = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro branches start norm hlen hchk hlo hhi
    cases branches with
    | nil => simp only [checkCutBranches, beq_iff_eq] at hchk; omega
    | cons _ _ => simp at hlen
  | succ fuel ih =>
    intro branches start norm hlen hchk hlo hhi
    match branches with
    | [] => simp only [checkCutBranches, beq_iff_eq] at hchk; omega
    | [b0] =>
      simp only [checkCutBranches, Bool.and_eq_true, beq_iff_eq] at hchk
      have hn : norm = start := by omega
      subst hn; exact ⟨b0, hchk.1⟩
    | [b0, b1] =>
      simp only [checkCutBranches, Bool.and_eq_true, beq_iff_eq] at hchk
      by_cases h0 : norm = start
      · subst h0; exact ⟨b0, hchk.1.1⟩
      · have h1 : norm = start + 1 := by omega
        subst h1; exact ⟨b1, hchk.1.2⟩
    | [b0, b1, b2] =>
      simp only [checkCutBranches, Bool.and_eq_true, beq_iff_eq] at hchk
      by_cases h0 : norm = start
      · subst h0; exact ⟨b0, hchk.1.1.1⟩
      · by_cases h1 : norm = start + 1
        · subst h1; exact ⟨b1, hchk.1.1.2⟩
        · have h2 : norm = start + 2 := by omega
          subst h2; exact ⟨b2, hchk.1.2⟩
    | b0 :: b1 :: b2 :: b3 :: tail =>
      simp only [checkCutBranches, Bool.and_eq_true] at hchk
      by_cases h0 : norm = start
      · subst h0; exact ⟨b0, hchk.1.1.1.1⟩
      · by_cases h1 : norm = start + 1
        · subst h1; exact ⟨b1, hchk.1.1.1.2⟩
        · by_cases h2 : norm = start + 2
          · subst h2; exact ⟨b2, hchk.1.1.2⟩
          · by_cases h3 : norm = start + 3
            · subst h3; exact ⟨b3, hchk.1.2⟩
            · exact ih tail (start + 4) norm (by simp at hlen; omega) hchk.2 (by omega) hhi

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
theorem cert_ok : checkAll = true := rfl

theorem checkNode_ok (i : Nat) (hi : i < numNodes) : checkNode i = true :=
  checkRange_sound 9 0 numNodes cert_ok (by decide) i (Nat.zero_le i) (by simpa using hi)

private theorem node_lower_aux (lim : Nat) :
    ∀ (i : Nat), i < lim → i < numNodes →
    ∀ {k : Nat}, Restriction.Program k seOracleInputs (outSpace (getNode i).gens) →
      (getNode i).bound ≤ k := by
  induction lim with
  | zero => intro i h; omega
  | succ lim ih =>
    intro i hlim hi k p
    have hchk := checkNode_ok i hi
    unfold checkNode at hchk
    dsimp only at hchk
    generalize hnode : getNode i = nd at hchk p ⊢
    cases hrule : nd.rule with
    | zero =>
      rw [hrule] at hchk
      simp only [beq_iff_eq] at hchk
      omega
    | elim child sym extra extraMask childMasks vL uR vR uL =>
      rw [hrule] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hchild, _⟩, hbd⟩, hextra⟩, hsub⟩, hvL64⟩, _⟩, _⟩, _⟩, hHinv⟩, hiso⟩, hbL⟩, hbR⟩ := hchk
      obtain ⟨r, hr, pch⟩ := elim_step nd.gens (getNode child).gens sym extra extraMask
        childMasks vL uR vR uL hextra hsub hvL64 hHinv hiso hbL hbR p
      have hrec := ih child (by omega) (by omega) pch
      omega
    | cut branches =>
      rw [hrule] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
      obtain ⟨⟨hbd2, hnonempty⟩, hbrs⟩ := hchk
      have hlen1 : 1 ≤ nd.gens.length := by
        cases hgs : nd.gens with
        | nil => simp [hgs] at hnonempty
        | cons _ _ => simp
      have hpow2 : 1 < 2 ^ nd.gens.length := by
        have : 2 ^ 1 ≤ 2 ^ nd.gens.length := Nat.pow_le_pow_right (by omega) hlen1
        omega
      cases k with
      | zero =>
        obtain ⟨br, hbr⟩ := checkCutBranches_mem i nd.bound (2 ^ nd.gens.length) nd.gens
          branches.length branches 1 1 (Nat.le_refl _) hbrs (Nat.le_refl _) hpow2
        simp only [checkOneBranch, Bool.and_eq_true, decide_eq_true_eq] at hbr
        obtain ⟨⟨⟨hchild, _⟩, hbd⟩, hsub⟩ := hbr
        have php : Restriction.Program 0 seOracleInputs (outSpace (hpGens nd.gens 1)) := by
          apply Restriction.decode p
          rintro f ⟨h, hh, rfl⟩
          exact hpGens_decode nd.gens 1 (fun g hg => .base _ ⟨g, hg, rfl⟩) h hh
        have pch := transport_subspace (hpGens nd.gens 1) (getNode br.child).gens br.sym br.masks hsub php
        have hrec := ih br.child (by omega) (by omega) pch
        omega
      | succ k' =>
        obtain ⟨C, w, pref, dec⟩ := Restriction.lastCut p
        have hdec : ∀ g ∈ nd.gens, ∃ c b, Restriction.Aff C b ∧
            outMask g = Restriction.plus b (Restriction.scale c w) :=
          fun g hg => dec (outMask g) ⟨g, hg, rfl⟩
        rcases lastCut_list nd.gens hdec with hall | ⟨norm, h1, h2, hAff⟩
        · obtain ⟨br, hbr⟩ := checkCutBranches_mem i nd.bound (2 ^ nd.gens.length) nd.gens
            branches.length branches 1 1 (Nat.le_refl _) hbrs (Nat.le_refl _) hpow2
          simp only [checkOneBranch, Bool.and_eq_true, decide_eq_true_eq] at hbr
          obtain ⟨⟨⟨hchild, _⟩, hbd⟩, hsub⟩ := hbr
          have php : Restriction.Program k' seOracleInputs (outSpace (hpGens nd.gens 1)) := by
            apply Restriction.decode pref
            rintro f ⟨h, hh, rfl⟩
            exact hpGens_decode nd.gens 1 hall h hh
          have pch := transport_subspace (hpGens nd.gens 1) (getNode br.child).gens br.sym br.masks hsub php
          have hrec := ih br.child (by omega) (by omega) pch
          omega
        · obtain ⟨br, hbr⟩ := checkCutBranches_mem i nd.bound (2 ^ nd.gens.length) nd.gens
            branches.length branches 1 norm (Nat.le_refl _) hbrs h1 h2
          simp only [checkOneBranch, Bool.and_eq_true, decide_eq_true_eq] at hbr
          obtain ⟨⟨⟨hchild, _⟩, hbd⟩, hsub⟩ := hbr
          have php : Restriction.Program k' seOracleInputs (outSpace (hpGens nd.gens norm)) := by
            apply Restriction.decode pref
            rintro f ⟨h, hh, rfl⟩
            exact hAff h hh
          have pch := transport_subspace (hpGens nd.gens norm) (getNode br.child).gens br.sym br.masks hsub php
          have hrec := ih br.child (by omega) (by omega) pch
          omega

/-- Every node `i < numNodes` in the 319-node certificate proves its stated
    unrestricted Boolean multiplicative complexity lower bound, even with an
    arbitrary Boolean oracle of the shared entry `d`. -/
theorem node_lower (i : Nat) (hi : i < numNodes) :
    ∀ {k : Nat}, Restriction.Program k seOracleInputs (outSpace (getNode i).gens) →
      (getNode i).bound ≤ k :=
  node_lower_aux (i + 1) i (Nat.lt_succ_self i) hi

/-- Main Theorem: Computing all eight entries of `(AB, A'C)` when `A_22 = A'_22 = d`
    requires at least 14 unrestricted Boolean AND gates, even if an arbitrary
    Boolean oracle of the shared entry `d` is provided at zero cost. -/
theorem single_entry_lower {k : Nat}
    (p : Restriction.Program k seOracleInputs seOutputs) : 14 ≤ k := by
  have hroot := @node_lower rootIdx (by decide) k
  have hgens : (getNode rootIdx).gens = [1, 2, 4, 8, 16, 32, 64, 128] := by decide
  have hbd : (getNode rootIdx).bound = 14 := by decide
  rw [hgens, hbd] at hroot
  exact hroot p

/-- Hyperplane Theorem: Every one of the 255 nonzero output hyperplanes of
    `(AB, A'C)` requires at least 13 unrestricted Boolean AND gates, even with
    an arbitrary Boolean oracle of the shared entry `d`. -/
theorem single_entry_hyperplane_lower (norm : Nat) (h1 : 1 ≤ norm) (h2 : norm < 256)
    {k : Nat}
    (p : Restriction.Program k seOracleInputs (outSpace (hpGens [1, 2, 4, 8, 16, 32, 64, 128] norm))) :
    13 ≤ k := by
  have hchk := checkNode_ok rootIdx (by decide)
  have hgens : (getNode rootIdx).gens = [1, 2, 4, 8, 16, 32, 64, 128] := by decide
  have hbd : (getNode rootIdx).bound = 14 := by decide
  unfold checkNode at hchk
  dsimp only at hchk
  generalize hnd : getNode rootIdx = nd at hchk hgens hbd
  cases hrule : nd.rule with
  | zero =>
    have : (match nd.rule with | .zero => true | _ => false) = false := by
      rw [← hnd]; decide
    rw [hrule] at this; cases this
  | elim _ _ _ _ _ _ _ _ _ =>
    have : (match nd.rule with | .elim _ _ _ _ _ _ _ _ _ => true | _ => false) = false := by
      rw [← hnd]; decide
    rw [hrule] at this; cases this
  | cut branches =>
    rw [hrule, hgens, hbd] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨br, hbr⟩ := checkCutBranches_mem rootIdx 14 256 [1, 2, 4, 8, 16, 32, 64, 128]
      branches.length branches 1 norm (Nat.le_refl _) hchk.2 h1 h2
    simp only [checkOneBranch, Bool.and_eq_true, decide_eq_true_eq] at hbr
    obtain ⟨⟨⟨hchild, _⟩, hbdbr⟩, hsub⟩ := hbr
    have pch := transport_subspace (hpGens [1, 2, 4, 8, 16, 32, 64, 128] norm)
      (getNode br.child).gens br.sym br.masks hsub p
    have hrec := node_lower br.child (by
      have hrootlt : rootIdx < numNodes := by decide
      omega) pch
    omega

#print axioms single_entry_lower
#print axioms single_entry_hyperplane_lower
end BeyondStrassen.ShareLower
