import SharedTraceColCert
import Strassen

/-! Pure-kernel `rfl` verification of all 419 polar proof trees, 419 hyperplane
    restrictions, 72 symmetry matrices, and 4,096 orbit-lookup entries for the
    shared-trace `O09` matrix-vector pair `(A x, A' y)`.

    Separated from `SharedTraceColLower.lean` so `rfl` replay runs in parallel
    with the algebraic soundness proofs (zero `sorry`, zero `native_decide`). -/
namespace BeyondStrassen.SharedTraceColCheck
open BeyondStrassen.SharedTraceColCert
open BeyondStrassen

/-! ### 1. Fast 11-bit primitives and certificate checkers -/

def b0 (m : Nat) : Bool := m % 2 == 1
def b1 (m : Nat) : Bool := (m / 2) % 2 == 1
def b2 (m : Nat) : Bool := (m / 4) % 2 == 1
def b3 (m : Nat) : Bool := (m / 8) % 2 == 1
def b4 (m : Nat) : Bool := (m / 16) % 2 == 1
def b5 (m : Nat) : Bool := (m / 32) % 2 == 1
def b6 (m : Nat) : Bool := (m / 64) % 2 == 1
def b7 (m : Nat) : Bool := (m / 128) % 2 == 1
def b8 (m : Nat) : Bool := (m / 256) % 2 == 1
def b9 (m : Nat) : Bool := (m / 512) % 2 == 1
def b10 (m : Nat) : Bool := (m / 1024) % 2 == 1

def bit11 (m : Nat) : Nat → Bool
  | 0 => b0 m
  | 1 => b1 m
  | 2 => b2 m
  | 3 => b3 m
  | 4 => b4 m
  | 5 => b5 m
  | 6 => b6 m
  | 7 => b7 m
  | 8 => b8 m
  | 9 => b9 m
  | 10 => b10 m
  | _ => false

def pack4 (x0 x1 x2 x3 : Bool) : Nat :=
  (if x0 then 1 else 0) + (if x1 then 2 else 0) + (if x2 then 4 else 0) + (if x3 then 8 else 0)

def pack11 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Bool) : Nat :=
  (if x0 then 1 else 0) + (if x1 then 2 else 0) + (if x2 then 4 else 0) + (if x3 then 8 else 0) +
  (if x4 then 16 else 0) + (if x5 then 32 else 0) + (if x6 then 64 else 0) + (if x7 then 128 else 0) +
  (if x8 then 256 else 0) + (if x9 then 512 else 0) + (if x10 then 1024 else 0)

def xor4 (a b : Nat) : Nat :=
  pack4 (xor (b0 a) (b0 b)) (xor (b1 a) (b1 b)) (xor (b2 a) (b2 b)) (xor (b3 a) (b3 b))

def xor11 (a b : Nat) : Nat :=
  pack11 (xor (b0 a) (b0 b)) (xor (b1 a) (b1 b)) (xor (b2 a) (b2 b)) (xor (b3 a) (b3 b))
         (xor (b4 a) (b4 b)) (xor (b5 a) (b5 b)) (xor (b6 a) (b6 b)) (xor (b7 a) (b7 b))
         (xor (b8 a) (b8 b)) (xor (b9 a) (b9 b)) (xor (b10 a) (b10 b))

def dot11 (a b : Nat) : Bool :=
  xor (b0 a && b0 b) (xor (b1 a && b1 b) (xor (b2 a && b2 b) (xor (b3 a && b3 b)
  (xor (b4 a && b4 b) (xor (b5 a && b5 b) (xor (b6 a && b6 b) (xor (b7 a && b7 b)
  (xor (b8 a && b8 b) (xor (b9 a && b9 b) (b10 a && b10 b))))))))))

def pow2 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | 9 => 512
  | 10 => 1024
  | 11 => 2048
  | k => 2 ^ k

def ctz11 (w : Nat) : Nat :=
  if b0 w then 0
  else if b1 w then 1
  else if b2 w then 2
  else if b3 w then 3
  else if b4 w then 4
  else if b5 w then 5
  else if b6 w then 6
  else if b7 w then 7
  else if b8 w then 8
  else if b9 w then 9
  else 10

def actMatAux (v : Nat) : Nat → List Nat →
    Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Nat
  | _, [], x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10 =>
    pack11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  | i, r :: rs, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10 =>
    if bit11 v i then
      actMatAux v (i + 1) rs
        (xor x0 (b0 r)) (xor x1 (b1 r)) (xor x2 (b2 r)) (xor x3 (b3 r))
        (xor x4 (b4 r)) (xor x5 (b5 r)) (xor x6 (b6 r)) (xor x7 (b7 r))
        (xor x8 (b8 r)) (xor x9 (b9 r)) (xor x10 (b10 r))
    else
      actMatAux v (i + 1) rs x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10

def actMat (rows : List Nat) (v : Nat) : Nat :=
  actMatAux v 0 rows false false false false false false false false false false false

-- Fixed 6-element enumeration of GL₂(F₂): {I, S, U, L, C, C²}
def gl2Mat (idx : Nat) : Matrix.M :=
  match idx with
  | 0 => ⟨true, false, false, true⟩
  | 1 => ⟨false, true, true, false⟩
  | 2 => ⟨true, true, false, true⟩
  | 3 => ⟨true, false, true, true⟩
  | 4 => ⟨false, true, true, true⟩
  | _ => ⟨true, true, true, false⟩

def gl2Inv (idx : Nat) : Matrix.M :=
  match idx with
  | 0 => ⟨true, false, false, true⟩
  | 1 => ⟨false, true, true, false⟩
  | 2 => ⟨true, true, false, true⟩
  | 3 => ⟨true, false, true, true⟩
  | 4 => ⟨true, true, true, false⟩
  | _ => ⟨false, true, true, true⟩

def applySymPt (s z : Nat) : Nat :=
  let sw := s % 2
  let s1 := s / 2
  let i2 := s1 % 6
  let i1 := s1 / 6
  let P1 := gl2Mat i1; let P1i := gl2Inv i1
  let P2 := gl2Mat i2; let P2i := gl2Inv i2
  let A : Matrix.M := ⟨b0 z, b1 z, b2 z, b3 z⟩
  let al := b4 z; let be := b5 z; let ga := b6 z
  let Ap : Matrix.M := ⟨xor A.a al, xor A.b be, xor A.c ga, xor A.d al⟩
  let x0 := b7 z; let x1 := b8 z
  let y0 := b9 z; let y1 := b10 z
  let A1 := Matrix.multiply (Matrix.multiply P1 A) P1i
  let A2 := Matrix.multiply (Matrix.multiply P2 Ap) P2i
  let nx0 := xor (P1.a && x0) (P1.b && x1)
  let nx1 := xor (P1.c && x0) (P1.d && x1)
  let ny0 := xor (P2.a && y0) (P2.b && y1)
  let ny1 := xor (P2.c && y0) (P2.d && y1)
  let (B1, B2, rx0, rx1, ry0, ry1) :=
    if sw == 0 then (A1, A2, nx0, nx1, ny0, ny1)
    else (A2, A1, ny0, ny1, nx0, nx1)
  pack11 B1.a B1.b B1.c B1.d
         (xor B1.a B2.a) (xor B1.b B2.b) (xor B1.c B2.c)
         rx0 rx1 ry0 ry1

def symColsSpec (s : Nat) : List Nat :=
  [applySymPt s 1, applySymPt s 2, applySymPt s 4, applySymPt s 8,
   applySymPt s 16, applySymPt s 32, applySymPt s 64, applySymPt s 128,
   applySymPt s 256, applySymPt s 512, applySymPt s 1024]

def symRowsSpec (s : Nat) : List Nat :=
  let cols := symColsSpec s
  (List.range 11).map (fun r =>
    let rec go : Nat → List Nat → Nat
      | _, [] => 0
      | c, col :: rest => (if bit11 col r then pow2 c else 0) + go (c + 1) rest
    go 0 cols)

def dualApplyFast (s w : Nat) : Nat := actMat (getSymRows s) w

def basePol : Pol4Data :=
  { p0 := [128, 256, 0, 0, 0, 0, 0, 1, 2, 0, 0],
    p1 := [0, 0, 128, 256, 0, 0, 0, 4, 8, 0, 0],
    p2 := [512, 1024, 0, 0, 512, 1024, 0, 0, 0, 17, 34],
    p3 := [0, 0, 512, 1024, 1024, 0, 512, 0, 0, 68, 24] }

def eqNatList : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y) && eqNatList xs ys
  | _, _ => false

def getRow : Nat → List Nat → Nat
  | _, [] => 0
  | 0, r :: _ => r
  | i + 1, _ :: rs => getRow i rs

def checkRowEqAux (w p r rowP exp : Nat) (useP rp : Bool) : Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | i, b, rem + 1 =>
    if i == p then checkRowEqAux w p r rowP exp useP rp (i + 1) b rem
    else
      let rawBit := if useP then xor (bit11 r i) (bit11 rowP i) else bit11 r i
      let bit := xor rawBit (bit11 w i && rp)
      (bit11 exp b == bit) && checkRowEqAux w p r rowP exp useP rp (i + 1) (b + 1) rem

def checkRowsEq (n w p rowP : Nat) : Nat → List Nat → List Nat → Bool
  | _, [], [] => true
  | i, r :: rs, exps =>
    if i == p then checkRowsEq n w p rowP (i + 1) rs exps
    else
      match exps with
      | [] => false
      | exp :: exps' =>
        let useP := bit11 w i
        let rp := if useP then xor (bit11 r p) (bit11 rowP p) else bit11 r p
        (exp < pow2 (n - 1)) &&
        checkRowEqAux w p r rowP exp useP rp 0 0 n &&
        checkRowsEq n w p rowP (i + 1) rs exps'
  | _, _, _ => false

def checkRestrictPol (n : Nat) (P Q : Pol4Data) (w : Nat) : Bool :=
  let p := ctz11 w
  checkRowsEq n w p (getRow p P.p0) 0 P.p0 Q.p0 &&
  checkRowsEq n w p (getRow p P.p1) 0 P.p1 Q.p1 &&
  checkRowsEq n w p (getRow p P.p2) 0 P.p2 Q.p2 &&
  checkRowsEq n w p (getRow p P.p3) 0 P.p3 Q.p3

def dotMatAux (v w : Nat) : Nat → List Nat → Bool → Bool
  | _, [], acc => acc
  | i, r :: rs, acc =>
    if r != 0 && bit11 v i then dotMatAux v w (i + 1) rs (xor acc (dot11 r w))
    else dotMatAux v w (i + 1) rs acc

def dotPol4 (P : Pol4Data) (m v w : Nat) : Bool :=
  let d0 := if b0 m then dotMatAux v w 0 P.p0 false else false
  let d1 := if b1 m then xor d0 (dotMatAux v w 0 P.p1 false) else d0
  let d2 := if b2 m then xor d1 (dotMatAux v w 0 P.p2 false) else d1
  if b3 m then xor d2 (dotMatAux v w 0 P.p3 false) else d2

def colActAux (v j : Nat) : Nat → List Nat → Bool → Bool
  | _, [], acc => acc
  | i, r :: rs, acc =>
    if r != 0 && bit11 v i then colActAux v j (i + 1) rs (xor acc (bit11 r j))
    else colActAux v j (i + 1) rs acc

def colPol4 (P : Pol4Data) (m v j : Nat) : Bool :=
  let d0 := if b0 m then colActAux v j 0 P.p0 false else false
  let d1 := if b1 m then xor d0 (colActAux v j 0 P.p1 false) else d0
  let d2 := if b2 m then xor d1 (colActAux v j 0 P.p2 false) else d1
  if b3 m then xor d2 (colActAux v j 0 P.p3 false) else d2

def isZeroPol4Aux (P : Pol4Data) (m v : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => !colPol4 P m v j && isZeroPol4Aux P m v j

def polNonzero4 (n : Nat) (P : Pol4Data) (m : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | i + 1 => !isZeroPol4Aux P m (pow2 i) n || go i
  go n

def certBound : Cert4 → Nat
  | .zero => 0
  | .elim b _ _ _ _ _ => b
  | .cut b _ => b

def xorMask4 : List Nat → Nat → Nat
  | [], _ => 0
  | g :: gs, mask =>
    let rest := xorMask4 gs (mask / 2)
    if mask % 2 == 1 then xor4 g rest else rest

def hpGens4Aux (pivVal : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | g :: gs, m =>
    let row := if m % 2 == 1 then xor4 g pivVal else g
    row :: hpGens4Aux pivVal gs (m / 2)

def hpGens4 : List Nat → Nat → List Nat
  | [], _ => []
  | g :: gs, norm =>
    if norm % 2 == 1 then hpGens4Aux g gs (norm / 2)
    else g :: hpGens4 gs (norm / 2)

def checkBiorthCol (P : Pol4Data) (m i v : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | j, u :: ur => (dotPol4 P m v u == (i == j)) && checkBiorthCol P m i v (j + 1) ur

def checkBiorthRow (P : Pol4Data) (m : Nat) (us : List Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, v :: vr => checkBiorthCol P m i v 0 us && checkBiorthRow P m us (i + 1) vr

def checkCutBranchesAux (chk : List Nat → Cert4 → Bool) (bound expected : Nat) (gens : List Nat) :
    Nat → List Cert4 → Bool
  | norm, [] => norm == expected
  | norm, br :: rest =>
    (bound <= certBound br + 1) &&
    chk (hpGens4 gens norm) br &&
    checkCutBranchesAux chk bound expected gens (norm + 1) rest

def checkCert4 (n : Nat) (P : Pol4Data) : Nat → List Nat → Cert4 → Bool
  | _, _, .zero => true
  | 0, _, _ => false
  | fuel + 1, gens, .elim bound extraMask childMasks vs us child =>
    let extra := xorMask4 gens extraMask
    let hGens := childMasks.map (xorMask4 gens)
    let lim := pow2 n
    (bound <= certBound child + vs.length) &&
    (vs.length == us.length) &&
    vs.all (fun v => v < lim) &&
    us.all (fun u => u < lim) &&
    hGens.all (fun h => vs.all (fun v => isZeroPol4Aux P h v n)) &&
    vs.all (fun v => vs.all (fun w => !dotPol4 P extra v w)) &&
    checkBiorthRow P extra us 0 vs &&
    checkCert4 n P fuel hGens child
  | fuel + 1, gens, .cut bound branches =>
    (2 <= bound) &&
    (!gens.isEmpty) &&
    gens.any (fun g => polNonzero4 n P g) &&
    checkCutBranchesAux (checkCert4 n P fuel) bound (pow2 gens.length) gens 1 branches

def checkRange (f : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, lo, len => if len == 0 then true else f lo
  | fuel + 1, lo, len =>
    if len <= 1 then (if len == 0 then true else f lo)
    else
      let half := len / 2
      checkRange f fuel lo half && checkRange f fuel (lo + half) (len - half)

def natTreeCheckAll (f : Nat → Nat → Bool) : Nat → Nat → NatTree → Bool
  | 0, lo, .leaf v => f lo v
  | d + 1, lo, .node l r =>
    natTreeCheckAll f d lo l && natTreeCheckAll f d (lo + pow2 d) r
  | _, _, _ => false

def natTreeGet : Nat → Nat → NatTree → Nat
  | 0, _, .leaf v => v
  | d + 1, i, .node l r =>
    if i < pow2 d then natTreeGet d i l else natTreeGet d (i - pow2 d) r
  | _, _, _ => 0

/-! ### 2. Pure-kernel `rfl` verification theorems -/

def checkOneSymCols (s : Nat) : Bool :=
  eqNatList (getSymCols s) (symColsSpec s) && eqNatList (getSymRows s) (symRowsSpec s)

def checkOneD1Restr (i : Nat) : Bool :=
  let e := getD1Orb i
  (0 < e.rep) && (e.rep < 2048) && (7 <= certBound e.cert) &&
  checkRestrictPol 11 basePol e.pol e.rep

def checkOneD1Cert (i : Nat) : Bool :=
  let e := getD1Orb i
  checkCert4 10 e.pol 8 [1, 2, 4, 8] e.cert

def checkOneD2Restr7 (i : Nat) : Bool :=
  let e := getD2Orb7 i
  (0 < e.rep) && (e.rep < 1024) && (6 <= certBound e.cert) &&
  checkRestrictPol 10 pol7Data e.pol e.rep

def checkOneD2Cert7 (i : Nat) : Bool :=
  let e := getD2Orb7 i
  checkCert4 9 e.pol 8 [1, 2, 4, 8] e.cert

def checkOneD2Restr87 (i : Nat) : Bool :=
  let e := getD2Orb87 i
  (0 < e.rep) && (e.rep < 1024) && (6 <= certBound e.cert) &&
  checkRestrictPol 10 pol87Data e.pol e.rep

def checkOneD2Cert87 (i : Nat) : Bool :=
  let e := getD2Orb87 i
  checkCert4 9 e.pol 8 [1, 2, 4, 8] e.cert

def checkD1Entry (w val : Nat) : Bool :=
  if w == 0 then true
  else
    let code := val / 100
    let sym := val % 100
    if code < numD1Orbs then
      (sym < 72) && (dualApplyFast sym w == (getD1Orb code).rep)
    else if code == 101 then w == 9
    else if code == 102 then w == 128 || w == 256 || w == 384
    else if code == 103 then w == 512 || w == 1024 || w == 1536
    else if code == 104 then (sym < 72) && (dualApplyFast sym w == 7)
    else if code == 105 then (sym < 72) && (dualApplyFast sym w == 135)
    else false

def checkD2Entry (w1 numOrbs : Nat) (getOrb : Nat → OrbEntry) (m val : Nat) : Bool :=
  if m == 0 || m == 256 || m == 512 || m == 768 then true
  else
    let oid := val / 100
    let sym := val % 100
    let rep := (getOrb oid).rep
    let nw := dualApplyFast sym (2 * m)
    let nwRed := if b0 nw then xor11 nw w1 else nw
    (oid < numOrbs) && (sym < 72) && (dualApplyFast sym w1 == w1) && (nwRed == 2 * rep)

private theorem hCheckSymCols : checkRange checkOneSymCols 7 0 72 = true := rfl
theorem hCheckPol7 : checkRestrictPol 11 basePol pol7Data 7 = true := rfl
theorem hCheckPol87 : checkRestrictPol 11 basePol pol87Data 135 = true := rfl
private theorem hCheckD1Restr : checkRange checkOneD1Restr 7 0 numD1Orbs = true := rfl
private theorem hCheckD1Cert : checkRange checkOneD1Cert 7 0 numD1Orbs = true := rfl
private theorem hCheckD2Restr7 : checkRange checkOneD2Restr7 7 0 numD2Orbs7 = true := rfl
private theorem hCheckD2Cert7 : checkRange checkOneD2Cert7 7 0 numD2Orbs7 = true := rfl
private theorem hCheckD2Restr87_0 : checkRange checkOneD2Restr87 7 0 85 = true := rfl
private theorem hCheckD2Restr87_1 : checkRange checkOneD2Restr87 7 85 85 = true := rfl
private theorem hCheckD2Restr87_2 : checkRange checkOneD2Restr87 7 170 84 = true := rfl
private theorem hCheckD2Cert87_0 : checkRange checkOneD2Cert87 7 0 85 = true := rfl
private theorem hCheckD2Cert87_1 : checkRange checkOneD2Cert87 7 85 85 = true := rfl
private theorem hCheckD2Cert87_2 : checkRange checkOneD2Cert87 7 170 84 = true := rfl
private theorem hCheckD1Map : natTreeCheckAll checkD1Entry 11 0 d1MapTree = true := rfl
private theorem hCheckD2Map7 : natTreeCheckAll (checkD2Entry 7 numD2Orbs7 getD2Orb7) 10 0 d2Map7Tree = true := rfl
private theorem hCheckD2Map87 : natTreeCheckAll (checkD2Entry 135 numD2Orbs87 getD2Orb87) 10 0 d2Map87Tree = true := rfl

/-! ### 3. Soundness extractors for `checkRange` and `natTreeCheckAll` -/

theorem pow2_eq (k : Nat) : pow2 k = 2 ^ k := by
  match k with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
  | k + 12 => rfl

theorem checkRange_sound (f : Nat → Bool) :
    ∀ fuel lo len, checkRange f fuel lo len = true → len ≤ 2 ^ fuel →
    ∀ i, lo ≤ i → i < lo + len → f i = true := by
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
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
      by_cases hlt : i < lo + len / 2
      · exact ih lo (len / 2) hchk.1 (by omega) i hlo hlt
      · exact ih (lo + len / 2) (len - len / 2) hchk.2 (by omega) i (by omega) (by omega)

theorem natTreeCheckAll_sound (f : Nat → Nat → Bool) :
    ∀ d lo t, natTreeCheckAll f d lo t = true →
    ∀ i, i < 2 ^ d → f (lo + i) (natTreeGet d i t) = true := by
  intro d
  induction d with
  | zero =>
    intro lo t hchk i hi
    cases t with
    | leaf v =>
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [natTreeCheckAll, natTreeGet] using hchk
    | node _ _ => cases hchk
  | succ d ih =>
    intro lo t hchk i hi
    cases t with
    | leaf _ => cases hchk
    | node l r =>
      simp only [natTreeCheckAll, Bool.and_eq_true, pow2_eq] at hchk
      simp only [natTreeGet, pow2_eq]
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      split
      · rename_i hlt
        exact ih lo l hchk.1 i hlt
      · rename_i hge
        have h := ih (lo + 2 ^ d) r hchk.2 (i - 2 ^ d) (by omega)
        have heq : lo + 2 ^ d + (i - 2 ^ d) = lo + i := by omega
        rwa [heq] at h

theorem symCols_ok : ∀ s, s < 72 → checkOneSymCols s = true := fun s hs =>
  checkRange_sound checkOneSymCols 7 0 72 hCheckSymCols (by decide) s (Nat.zero_le _) hs

theorem d1Orb_ok : ∀ i, i < numD1Orbs → checkOneD1Restr i = true ∧ checkOneD1Cert i = true := fun i hi =>
  ⟨checkRange_sound checkOneD1Restr 7 0 numD1Orbs hCheckD1Restr (by decide) i (Nat.zero_le _) hi,
   checkRange_sound checkOneD1Cert 7 0 numD1Orbs hCheckD1Cert (by decide) i (Nat.zero_le _) hi⟩

theorem d2Orb7_ok : ∀ i, i < numD2Orbs7 → checkOneD2Restr7 i = true ∧ checkOneD2Cert7 i = true := fun i hi =>
  ⟨checkRange_sound checkOneD2Restr7 7 0 numD2Orbs7 hCheckD2Restr7 (by decide) i (Nat.zero_le _) hi,
   checkRange_sound checkOneD2Cert7 7 0 numD2Orbs7 hCheckD2Cert7 (by decide) i (Nat.zero_le _) hi⟩

theorem d2Orb87_ok : ∀ i, i < numD2Orbs87 → checkOneD2Restr87 i = true ∧ checkOneD2Cert87 i = true := by
  intro i hi
  by_cases h1 : i < 85
  · exact ⟨checkRange_sound checkOneD2Restr87 7 0 85 hCheckD2Restr87_0 (by decide) i (Nat.zero_le _) h1,
           checkRange_sound checkOneD2Cert87 7 0 85 hCheckD2Cert87_0 (by decide) i (Nat.zero_le _) h1⟩
  · by_cases h2 : i < 170
    · exact ⟨checkRange_sound checkOneD2Restr87 7 85 85 hCheckD2Restr87_1 (by decide) i (by omega) h2,
             checkRange_sound checkOneD2Cert87 7 85 85 hCheckD2Cert87_1 (by decide) i (by omega) h2⟩
    · exact ⟨checkRange_sound checkOneD2Restr87 7 170 84 hCheckD2Restr87_2 (by decide) i (by omega) (by change i < 254 at hi; omega),
             checkRange_sound checkOneD2Cert87 7 170 84 hCheckD2Cert87_2 (by decide) i (by omega) (by change i < 254 at hi; omega)⟩

theorem d1Map_ok : ∀ w, w < 2048 → checkD1Entry w (natTreeGet 11 w d1MapTree) = true := fun w hw => by
  simpa using natTreeCheckAll_sound checkD1Entry 11 0 d1MapTree hCheckD1Map w hw

theorem d2Map7_ok : ∀ m, m < 1024 → checkD2Entry 7 numD2Orbs7 getD2Orb7 m (natTreeGet 10 m d2Map7Tree) = true := fun m hm => by
  simpa using natTreeCheckAll_sound (checkD2Entry 7 numD2Orbs7 getD2Orb7) 10 0 d2Map7Tree hCheckD2Map7 m hm

theorem d2Map87_ok : ∀ m, m < 1024 → checkD2Entry 135 numD2Orbs87 getD2Orb87 m (natTreeGet 10 m d2Map87Tree) = true := fun m hm => by
  simpa using natTreeCheckAll_sound (checkD2Entry 135 numD2Orbs87 getD2Orb87) 10 0 d2Map87Tree hCheckD2Map87 m hm

#print axioms symCols_ok
#print axioms d1Orb_ok
#print axioms d2Orb7_ok
#print axioms d2Orb87_ok
#print axioms d1Map_ok
#print axioms d2Map7_ok
#print axioms d2Map87_ok

end BeyondStrassen.SharedTraceColCheck
