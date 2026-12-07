import ThreeByThreeUpper20
import OptimalQuadraticPairLower

/-! # Binary `4 × 4` Anchored-Winograd 46-AND Circuit & Unconditional Block-Strassen Pregate Obstruction

    Pure-kernel Lean 4 formalization (zero `sorry`, zero `native_decide`, zero `set_option`,
    standard axioms `[propext, Classical.choice, Quot.sound]` only) of two results on binary
    `4 × 4` matrix multiplication over `F_2`:

    1. **New Inner-Split 46-AND `4 × 4` Circuit (`four_by_four_upper_46_anchored`):**
       By instantiating `ThreeByThreeUpper20.anchored_winograd_n_2r_p` at `(n, r, p) = (4, 2, 4)`,
       binary `4 × 4` matrix multiplication splits along the inner dimension into two independent
       `⟨4, 2, 4⟩` Anchored-Winograd slices of `23` AND gates each (`2 × 23 = 46`), giving a
       second structurally distinct `Program 46 (rectInputsN 4 4) (rectOutputsN 4 4)` (using
       `6` anchored `B`-column pregates and `40` mixed gates, rather than `GeneralSharingUpper`'s
       `6` transpose-pair `A`-pregates + `4 × 10` column gates), together with its shared-batch
       upper bound `40 * s + 6` (`four_by_four_batch_upper_anchored`).

    2. **Unconditional Arbitrary-Depth Obstruction for Block-Strassen + Shared Pregates
       (`blockStrassen42_residual`, `strassen_pregate_error_lower_6`,
       `strassen_pregate_error_lower_on_mat4`, `strassen_pregate_error_bounds`):**
       Evaluating Strassen's `7` products of `2 × 2` blocks with `GeneralSharingUpper`'s `6`-gate
       per-block symmetric-pair circuit (total `7 × 6 = 42` AND gates) leaves on each `2 × 2`
       output block `(br, bc)` an additive scalar residual `strassenErr (2*br + bc)` depending on
       the `8` off-diagonal entries of the four `2 × 2` blocks of `A` (`blockStrassen42_residual`).
       The `4`-dimensional error space `span(E_0, E_1, E_2, E_3)` contains the nonsingular triple
       `f = E_1 ⊕ E_2` (mask `6`), `g = E_0 ⊕ E_1 ⊕ E_3` (mask `11`), and
       `f ⊕ g = E_0 ⊕ E_2 ⊕ E_3` (mask `13`) of full polar rank `8 = 2 · 4`. Applying
       `OptimalQuadraticPairLower.nonsingular_pair_lower_r_plus_2` at `r = 4` proves unconditionally
       that **every** unrestricted arbitrary-depth XOR–AND circuit computing `{E_0, E_1, E_2, E_3}`
       — even with full access to all `32` entries of `(A, B)` — requires at least `6` AND gates
       (`6 ≤ MC_∧(E) ≤ 7`), so the Block-Strassen + shared-pregate hybrid cannot beat `46`
       (`42 + k ≥ 48 > 46`, `strassen_hybrid_cost_ge_48`). -/
namespace BeyondStrassen.FourByFourUpper45
open BeyondStrassen.Restriction
open BeyondStrassen.GeneralSharingUpper
open BeyondStrassen.ThreeByThreeUpper20
open BeyondStrassen.OptimalQuadraticPairLower

/-! ### 1. Inner-Split Anchored-Winograd `4 × 4` Circuit (`46` ANDs) & Batch Bound (`40s + 6`) -/

/-- **Anchored-Winograd `4 × 4` Circuit (`46` ANDs = `2 × ⟨4, 2, 4⟩_23`):**
    A second structurally distinct 46-AND unrestricted circuit for binary `4 × 4` matrix
    multiplication, splitting along the inner dimension into two `23`-gate `⟨4, 2, 4⟩` slices. -/
theorem four_by_four_upper_46_anchored :
    Program 46 (rectInputsN 4 4) (rectOutputsN 4 4) := by
  rw [← genRectInputs_eq_rectInputsN 4 4, ← genRectOutputs_eq_rectOutputsN 4 4]
  exact anchored_winograd_n_2r_p 4 2 4 (by decide)

/-- **Anchored-Winograd `4 × 4` Shared-Batch Upper Bound (`40s + 6`):**
    `s ≥ 1` binary `4 × 4` matrix products sharing only the `6` anchored `B`-column bits
    `(B_{2q,j} ⊕ B_{2q,0}) ∧ B_{2q+1,j}` (`q ∈ {0,1}`, `j ∈ {1,2,3}`) take at most `40 * s + 6`
    AND gates. -/
theorem four_by_four_batch_upper_anchored (s : Nat) (hs : 1 ≤ s) :
    Program (40 * s + 6)
      (sharedAnchoredInputs 4 2 4 s (by decide) hs)
      (sharedAnchoredOutputs 4 2 4 s (by decide) hs) := by
  have h := anchored_winograd_shared_batch 4 2 4 s (by decide) hs
  have hcount : 2 * (4 - 1) + s * (2 * 4 * (4 + 1)) = 40 * s + 6 := by omega
  exact hcount ▸ h

/-! ### 2. Block-Strassen `4 × 4` Symmetric-Pair Residual Error Space (`E_0, E_1, E_2, E_3`) -/

/-- The `7` Strassen left-operand block combinations (matching `BeyondStrassen.Matrix.strassen`):
    `A_0 + A_3`, `A_2 + A_3`, `A_0`, `A_3`, `A_0 + A_1`, `A_0 + A_2`, `A_1 + A_3`. -/
def strassenLMask : Fin 7 → Fin 4 → Bool
  | ⟨0, _⟩ => fun b => decide (b.val = 0 ∨ b.val = 3)
  | ⟨1, _⟩ => fun b => decide (b.val = 2 ∨ b.val = 3)
  | ⟨2, _⟩ => fun b => decide (b.val = 0)
  | ⟨3, _⟩ => fun b => decide (b.val = 3)
  | ⟨4, _⟩ => fun b => decide (b.val = 0 ∨ b.val = 1)
  | ⟨5, _⟩ => fun b => decide (b.val = 0 ∨ b.val = 2)
  | ⟨6, _⟩ => fun b => decide (b.val = 1 ∨ b.val = 3)

/-- The `4` Strassen output block combinations (`C_00, C_01, C_10, C_11`):
    `p0+p3+p4+p6`, `p2+p4`, `p1+p3`, `p0+p1+p2+p5`. -/
def strassenCMask : Fin 4 → Fin 7 → Bool
  | ⟨0, _⟩ => fun t => decide (t.val = 0 ∨ t.val = 3 ∨ t.val = 4 ∨ t.val = 6)
  | ⟨1, _⟩ => fun t => decide (t.val = 2 ∨ t.val = 4)
  | ⟨2, _⟩ => fun t => decide (t.val = 1 ∨ t.val = 3)
  | ⟨3, _⟩ => fun t => decide (t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 5)

/-- The `t`-th Strassen block symmetric-pair pregate `(L_t(A))_{01} ∧ (L_t(A))_{10}`
    on `v : Vec 8`, where `v 0..3` are the `(0,1)` entries and `v 4..7` are the `(1,0)` entries
    of the four `2 × 2` blocks of `A`. -/
def strassenPregate (t : Fin 7) (v : Vec 8) : Bool :=
  (xorFin 4 (fun i => strassenLMask t i && v ⟨i.val, by omega⟩)) &&
  (xorFin 4 (fun j => strassenLMask t j && v ⟨4 + j.val, by omega⟩))

/-- The `s`-th Block-Strassen pregate residual error form `E_s : Vec 8 → Bool` (`s ∈ Fin 4`). -/
def strassenErr (s : Fin 4) (v : Vec 8) : Bool :=
  xorFin 7 (fun t => strassenCMask s t && strassenPregate t v)

/-- Output family consisting of the `4` Block-Strassen residual error forms on `Vec 8`. -/
def strassenErrOutputs : Family (Vec 8) := fun h =>
  ∃ s : Fin 4, h = strassenErr s

/-- Extracts the `8` off-diagonal block entries `((A_{b})_{01}, (A_{b})_{10})_{b=0..3}`
    from a `4 × 4` Boolean matrix `A`. -/
def offDiagVec4 (A : Mat 4 4) : Vec 8 := fun k =>
  if h : k.val < 4 then
    let b := k.val
    A ⟨2 * (b / 2), by omega⟩ ⟨2 * (b % 2) + 1, by omega⟩
  else
    let b := k.val - 4
    A ⟨2 * (b / 2) + 1, by omega⟩ ⟨2 * (b % 2), by omega⟩

/-- The `4` Block-Strassen residual error forms viewed on the full `32`-variable `4 × 4` domain. -/
def strassenErrOutputsMat4 : Family (RectDomN 4 4) := fun h =>
  ∃ s : Fin 4, h = fun z => strassenErr s (offDiagVec4 z.1)

/-! ### 3. Exact Bridge to `4 × 4` Block-Strassen + `6`-Gate Symmetric-Pair `2 × 2` Multiplication -/

/-- Standard `2 × 2` Boolean matrix product. -/
private def mul2 (X Y : Mat 2 2) : Mat 2 2 := fun i j =>
  xor (X i ⟨0, by decide⟩ && Y ⟨0, by decide⟩ j)
      (X i ⟨1, by decide⟩ && Y ⟨1, by decide⟩ j)

/-- `6`-gate symmetric-pair `2 × 2` product without its pregate `X 0 1 ∧ X 1 0`
    (`GeneralSharingUpper.column_with_pregates` on `n = 2`, `2` columns × `3` gates). -/
def symPair2x2NoPregate (X Y : Mat 2 2) : Mat 2 2 := fun i j =>
  let g := xor (X ⟨0, by decide⟩ ⟨1, by decide⟩) (Y ⟨0, by decide⟩ j) &&
           xor (X ⟨1, by decide⟩ ⟨0, by decide⟩) (Y ⟨1, by decide⟩ j)
  if i.val = 0 then
    xor (xor (xor (X ⟨0, by decide⟩ ⟨0, by decide⟩) (X ⟨1, by decide⟩ ⟨0, by decide⟩))
             (Y ⟨1, by decide⟩ j) && Y ⟨0, by decide⟩ j) g
  else
    xor (xor (xor (X ⟨1, by decide⟩ ⟨1, by decide⟩) (X ⟨0, by decide⟩ ⟨1, by decide⟩))
             (Y ⟨0, by decide⟩ j) && Y ⟨1, by decide⟩ j) g

private theorem symPair2x2NoPregate_spec (X Y : Mat 2 2) (i j : Fin 2) :
    symPair2x2NoPregate X Y i j =
      xor (mul2 X Y i j) (X ⟨0, by decide⟩ ⟨1, by decide⟩ && X ⟨1, by decide⟩ ⟨0, by decide⟩) := by
  rcases i with ⟨iv, hiv⟩
  match iv, hiv with
  | 0, _ =>
    simp only [symPair2x2NoPregate, mul2, ↓reduceIte]
    generalize X ⟨0, by decide⟩ ⟨0, by decide⟩ = a
    generalize X ⟨0, by decide⟩ ⟨1, by decide⟩ = b
    generalize X ⟨1, by decide⟩ ⟨0, by decide⟩ = c
    generalize Y ⟨0, by decide⟩ j = y0
    generalize Y ⟨1, by decide⟩ j = y1
    cases a <;> cases b <;> cases c <;> cases y0 <;> cases y1 <;> rfl
  | 1, _ =>
    simp only [symPair2x2NoPregate, mul2, show ¬ (1 = 0) by decide, ↓reduceIte]
    generalize X ⟨0, by decide⟩ ⟨1, by decide⟩ = b
    generalize X ⟨1, by decide⟩ ⟨0, by decide⟩ = c
    generalize X ⟨1, by decide⟩ ⟨1, by decide⟩ = d
    generalize Y ⟨0, by decide⟩ j = y0
    generalize Y ⟨1, by decide⟩ j = y1
    cases b <;> cases c <;> cases d <;> cases y0 <;> cases y1 <;> rfl

/-- Extract the `b`-th `2 × 2` block of a `4 × 4` matrix (`b = 2 * br + bc`). -/
private def block2 (M : Mat 4 4) (b : Fin 4) : Mat 2 2 := fun i j =>
  M ⟨2 * (b.val / 2) + i.val, by omega⟩ ⟨2 * (b.val % 2) + j.val, by omega⟩

private def strassenRMask : Fin 7 → Fin 4 → Bool
  | ⟨0, _⟩ => fun b => decide (b.val = 0 ∨ b.val = 3)
  | ⟨1, _⟩ => fun b => decide (b.val = 0)
  | ⟨2, _⟩ => fun b => decide (b.val = 1 ∨ b.val = 3)
  | ⟨3, _⟩ => fun b => decide (b.val = 0 ∨ b.val = 2)
  | ⟨4, _⟩ => fun b => decide (b.val = 3)
  | ⟨5, _⟩ => fun b => decide (b.val = 0 ∨ b.val = 1)
  | ⟨6, _⟩ => fun b => decide (b.val = 2 ∨ b.val = 3)

/-- The `42`-gate Block-Strassen + symmetric-pair (no-pregate) `4 × 4` matrix multiplication output:
    evaluates Strassen's `7` block products using `symPair2x2NoPregate` (`6` ANDs each = `42` ANDs)
    and recombines via Strassen's `4` output equations. -/
def blockStrassen42 (A B : Mat 4 4) (br bc ir ic : Fin 2) : Bool :=
  let s : Fin 4 := ⟨2 * br.val + bc.val, by omega⟩
  xorFin 7 (fun t =>
    strassenCMask s t &&
      symPair2x2NoPregate
        (fun i j => xorFin 4 (fun b => strassenLMask t b && block2 A b i j))
        (fun i j => xorFin 4 (fun b => strassenRMask t b && block2 B b i j))
        ir ic)

private theorem xorFin_4 (F : Fin 4 → Bool) :
    xorFin 4 F =
      xor (F ⟨0, by decide⟩) (xor (F ⟨1, by decide⟩) (xor (F ⟨2, by decide⟩) (F ⟨3, by decide⟩))) := by
  simp only [xorFin, Bool.xor_false]
  rfl

private theorem xorFin_7 (F : Fin 7 → Bool) :
    xorFin 7 F =
      xor (F ⟨0, by decide⟩) (xor (F ⟨1, by decide⟩) (xor (F ⟨2, by decide⟩)
        (xor (F ⟨3, by decide⟩) (xor (F ⟨4, by decide⟩) (xor (F ⟨5, by decide⟩) (F ⟨6, by decide⟩)))))) := by
  simp only [xorFin, Bool.xor_false]
  rfl

private theorem blockStrassen_exact_block (A B : Mat 4 4) (br bc ir ic : Fin 2) :
    xorFin 7 (fun t =>
      strassenCMask ⟨2 * br.val + bc.val, by omega⟩ t &&
        mul2
          (fun i j => xorFin 4 (fun b => strassenLMask t b && block2 A b i j))
          (fun i j => xorFin 4 (fun b => strassenRMask t b && block2 B b i j))
          ir ic) =
    matVecEntry (fun r k (z : RectDomN 4 4) => z.1 r k)
      (fun k (z : RectDomN 4 4) => z.2 k ⟨2 * bc.val + ic.val, by omega⟩)
      ⟨2 * br.val + ir.val, by omega⟩ (A, B) := by
  have h1 : ∀ (x0 x1 x2 x3 y0 y1 y2 y3 : Bool),
      let a0 := x0; let a1 := x1; let a2 := x2; let a3 := x3
      let b0 := y0; let b1 := y1; let b2 := y2; let b3 := y3
      let p0 := xor a0 a3 && xor b0 b3
      let p1 := xor a2 a3 && b0
      let p2 := a0 && xor b1 b3
      let p3 := a3 && xor b0 b2
      let p4 := xor a0 a1 && b3
      let p5 := xor a0 a2 && xor b0 b1
      let p6 := xor a1 a3 && xor b2 b3
      (xor (xor p0 p3) (xor p4 p6) = xor (a0 && b0) (a1 && b2)) ∧
      (xor p2 p4 = xor (a0 && b1) (a1 && b3)) ∧
      (xor p1 p3 = xor (a2 && b0) (a3 && b2)) ∧
      (xor (xor p0 p1) (xor p2 p5) = xor (a2 && b1) (a3 && b3)) := by
    intro x0 x1 x2 x3 y0 y1 y2 y3
    cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;>
      cases y0 <;> cases y1 <;> cases y2 <;> cases y3 <;> decide
  -- Expand both sides by cases on `br, bc` and `k ∈ {0,1}`!
  have hmul_split : ∀ (X0 X1 X2 X3 Y0 Y1 Y2 Y3 : Fin 2 → Bool),
      let dot2 (u v : Fin 2 → Bool) := xor (u ⟨0, by decide⟩ && v ⟨0, by decide⟩) (u ⟨1, by decide⟩ && v ⟨1, by decide⟩)
      let p0 := dot2 (fun k => xor (X0 k) (X3 k)) (fun k => xor (Y0 k) (Y3 k))
      let p1 := dot2 (fun k => xor (X2 k) (X3 k)) Y0
      let p2 := dot2 X0 (fun k => xor (Y1 k) (Y3 k))
      let p3 := dot2 X3 (fun k => xor (Y0 k) (Y2 k))
      let p4 := dot2 (fun k => xor (X0 k) (X1 k)) Y3
      let p5 := dot2 (fun k => xor (X0 k) (X2 k)) (fun k => xor (Y0 k) (Y1 k))
      let p6 := dot2 (fun k => xor (X1 k) (X3 k)) (fun k => xor (Y2 k) (Y3 k))
      (xor (xor p0 p3) (xor p4 p6) = xor (dot2 X0 Y0) (dot2 X1 Y2)) ∧
      (xor p2 p4 = xor (dot2 X0 Y1) (dot2 X1 Y3)) ∧
      (xor p1 p3 = xor (dot2 X2 Y0) (dot2 X3 Y2)) ∧
      (xor (xor p0 p1) (xor p2 p5) = xor (dot2 X2 Y1) (dot2 X3 Y3)) := by
    intro X0 X1 X2 X3 Y0 Y1 Y2 Y3
    have hd0 := h1 (X0 ⟨0, by decide⟩) (X1 ⟨0, by decide⟩) (X2 ⟨0, by decide⟩) (X3 ⟨0, by decide⟩)
                   (Y0 ⟨0, by decide⟩) (Y1 ⟨0, by decide⟩) (Y2 ⟨0, by decide⟩) (Y3 ⟨0, by decide⟩)
    have hd1 := h1 (X0 ⟨1, by decide⟩) (X1 ⟨1, by decide⟩) (X2 ⟨1, by decide⟩) (X3 ⟨1, by decide⟩)
                   (Y0 ⟨1, by decide⟩) (Y1 ⟨1, by decide⟩) (Y2 ⟨1, by decide⟩) (Y3 ⟨1, by decide⟩)
    have hx4 : ∀ a b c d e f g h : Bool,
        xor (xor (xor a b) (xor c d)) (xor (xor e f) (xor g h)) =
        xor (xor (xor a c) (xor e g)) (xor (xor b d) (xor f h)) := by
      intro a b c d e f g h
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> rfl
    have hx2 : ∀ a b c d : Bool,
        xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
      intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [hx4, hd0.1, hd1.1, hx2]
    · dsimp only
      rw [hx2, hd0.2.1, hd1.2.1, hx2]
    · dsimp only
      rw [hx2, hd0.2.2.1, hd1.2.2.1, hx2]
    · dsimp only
      rw [hx4, hd0.2.2.2, hd1.2.2.2, hx2]
  have hs_spec := hmul_split
    (fun k => block2 A ⟨0, by decide⟩ ir k) (fun k => block2 A ⟨1, by decide⟩ ir k)
    (fun k => block2 A ⟨2, by decide⟩ ir k) (fun k => block2 A ⟨3, by decide⟩ ir k)
    (fun k => block2 B ⟨0, by decide⟩ k ic) (fun k => block2 B ⟨1, by decide⟩ k ic)
    (fun k => block2 B ⟨2, by decide⟩ k ic) (fun k => block2 B ⟨3, by decide⟩ k ic)
  rcases br with ⟨brv, hbr⟩
  rcases bc with ⟨bcv, hbc⟩
  match brv, hbr, bcv, hbc with
  | 0, _, 0, _ =>
    have hlhs :
        xorFin 7 (fun t =>
          strassenCMask ⟨2 * 0 + 0, by omega⟩ t &&
            mul2
              (fun i j => xorFin 4 (fun b => strassenLMask t b && block2 A b i j))
              (fun i j => xorFin 4 (fun b => strassenRMask t b && block2 B b i j))
              ir ic) =
        xor (xor (mul2 (fun i j => xor (block2 A ⟨0, by decide⟩ i j) (block2 A ⟨3, by decide⟩ i j))
                       (fun i j => xor (block2 B ⟨0, by decide⟩ i j) (block2 B ⟨3, by decide⟩ i j)) ir ic)
                 (mul2 (block2 A ⟨3, by decide⟩)
                       (fun i j => xor (block2 B ⟨0, by decide⟩ i j) (block2 B ⟨2, by decide⟩ i j)) ir ic))
            (xor (mul2 (fun i j => xor (block2 A ⟨0, by decide⟩ i j) (block2 A ⟨1, by decide⟩ i j))
                       (block2 B ⟨3, by decide⟩) ir ic)
                 (mul2 (fun i j => xor (block2 A ⟨1, by decide⟩ i j) (block2 A ⟨3, by decide⟩ i j))
                       (fun i j => xor (block2 B ⟨2, by decide⟩ i j) (block2 B ⟨3, by decide⟩ i j)) ir ic)) := by
      rw [xorFin_7]
      simp [xorFin_4, strassenCMask, strassenLMask, strassenRMask, mul2]
    rw [hlhs]
    have hstep := hs_spec.1
    dsimp only at hstep
    rw [show xor (xor (mul2 (fun i j => xor (block2 A ⟨0, by decide⟩ i j) (block2 A ⟨3, by decide⟩ i j))
                            (fun i j => xor (block2 B ⟨0, by decide⟩ i j) (block2 B ⟨3, by decide⟩ i j)) ir ic)
                      (mul2 (block2 A ⟨3, by decide⟩)
                            (fun i j => xor (block2 B ⟨0, by decide⟩ i j) (block2 B ⟨2, by decide⟩ i j)) ir ic))
                 (xor (mul2 (fun i j => xor (block2 A ⟨0, by decide⟩ i j) (block2 A ⟨1, by decide⟩ i j))
                            (block2 B ⟨3, by decide⟩) ir ic)
                      (mul2 (fun i j => xor (block2 A ⟨1, by decide⟩ i j) (block2 A ⟨3, by decide⟩ i j))
                            (fun i j => xor (block2 B ⟨2, by decide⟩ i j) (block2 B ⟨3, by decide⟩ i j)) ir ic)) =
             xor (mul2 (block2 A ⟨0, by decide⟩) (block2 B ⟨0, by decide⟩) ir ic)
                 (mul2 (block2 A ⟨1, by decide⟩) (block2 B ⟨2, by decide⟩) ir ic) from hstep]
    simp only [matVecEntry, xorList, plus, mul, mul2, List.finRange_succ, List.finRange_zero,
               List.map_cons, List.map_nil, block2, Bool.xor_false]
    exact Bool.xor_assoc _ _ _
  | 0, _, 1, _ =>
    have hlhs :
        xorFin 7 (fun t =>
          strassenCMask ⟨2 * 0 + 1, by omega⟩ t &&
            mul2
              (fun i j => xorFin 4 (fun b => strassenLMask t b && block2 A b i j))
              (fun i j => xorFin 4 (fun b => strassenRMask t b && block2 B b i j))
              ir ic) =
        xor (mul2 (block2 A ⟨0, by decide⟩)
                  (fun i j => xor (block2 B ⟨1, by decide⟩ i j) (block2 B ⟨3, by decide⟩ i j)) ir ic)
            (mul2 (fun i j => xor (block2 A ⟨0, by decide⟩ i j) (block2 A ⟨1, by decide⟩ i j))
                  (block2 B ⟨3, by decide⟩) ir ic) := by
      rw [xorFin_7]
      simp [xorFin_4, strassenCMask, strassenLMask, strassenRMask, mul2]
    rw [hlhs]
    have hstep := hs_spec.2.1
    dsimp only at hstep
    rw [show xor (mul2 (block2 A ⟨0, by decide⟩)
                       (fun i j => xor (block2 B ⟨1, by decide⟩ i j) (block2 B ⟨3, by decide⟩ i j)) ir ic)
                 (mul2 (fun i j => xor (block2 A ⟨0, by decide⟩ i j) (block2 A ⟨1, by decide⟩ i j))
                       (block2 B ⟨3, by decide⟩) ir ic) =
             xor (mul2 (block2 A ⟨0, by decide⟩) (block2 B ⟨1, by decide⟩) ir ic)
                 (mul2 (block2 A ⟨1, by decide⟩) (block2 B ⟨3, by decide⟩) ir ic) from hstep]
    simp only [matVecEntry, xorList, plus, mul, mul2, List.finRange_succ, List.finRange_zero,
               List.map_cons, List.map_nil, block2, Bool.xor_false]
    exact Bool.xor_assoc _ _ _
  | 1, _, 0, _ =>
    have hlhs :
        xorFin 7 (fun t =>
          strassenCMask ⟨2 * 1 + 0, by omega⟩ t &&
            mul2
              (fun i j => xorFin 4 (fun b => strassenLMask t b && block2 A b i j))
              (fun i j => xorFin 4 (fun b => strassenRMask t b && block2 B b i j))
              ir ic) =
        xor (mul2 (fun i j => xor (block2 A ⟨2, by decide⟩ i j) (block2 A ⟨3, by decide⟩ i j))
                  (block2 B ⟨0, by decide⟩) ir ic)
            (mul2 (block2 A ⟨3, by decide⟩)
                  (fun i j => xor (block2 B ⟨0, by decide⟩ i j) (block2 B ⟨2, by decide⟩ i j)) ir ic) := by
      rw [xorFin_7]
      simp [xorFin_4, strassenCMask, strassenLMask, strassenRMask, mul2]
    rw [hlhs]
    have hstep := hs_spec.2.2.1
    dsimp only at hstep
    rw [show xor (mul2 (fun i j => xor (block2 A ⟨2, by decide⟩ i j) (block2 A ⟨3, by decide⟩ i j))
                       (block2 B ⟨0, by decide⟩) ir ic)
                 (mul2 (block2 A ⟨3, by decide⟩)
                       (fun i j => xor (block2 B ⟨0, by decide⟩ i j) (block2 B ⟨2, by decide⟩ i j)) ir ic) =
             xor (mul2 (block2 A ⟨2, by decide⟩) (block2 B ⟨0, by decide⟩) ir ic)
                 (mul2 (block2 A ⟨3, by decide⟩) (block2 B ⟨2, by decide⟩) ir ic) from hstep]
    simp only [matVecEntry, xorList, plus, mul, mul2, List.finRange_succ, List.finRange_zero,
               List.map_cons, List.map_nil, block2, Bool.xor_false]
    exact Bool.xor_assoc _ _ _
  | 1, _, 1, _ =>
    have hlhs :
        xorFin 7 (fun t =>
          strassenCMask ⟨2 * 1 + 1, by omega⟩ t &&
            mul2
              (fun i j => xorFin 4 (fun b => strassenLMask t b && block2 A b i j))
              (fun i j => xorFin 4 (fun b => strassenRMask t b && block2 B b i j))
              ir ic) =
        xor (xor (mul2 (fun i j => xor (block2 A ⟨0, by decide⟩ i j) (block2 A ⟨3, by decide⟩ i j))
                       (fun i j => xor (block2 B ⟨0, by decide⟩ i j) (block2 B ⟨3, by decide⟩ i j)) ir ic)
                 (mul2 (fun i j => xor (block2 A ⟨2, by decide⟩ i j) (block2 A ⟨3, by decide⟩ i j))
                       (block2 B ⟨0, by decide⟩) ir ic))
            (xor (mul2 (block2 A ⟨0, by decide⟩)
                       (fun i j => xor (block2 B ⟨1, by decide⟩ i j) (block2 B ⟨3, by decide⟩ i j)) ir ic)
                 (mul2 (fun i j => xor (block2 A ⟨0, by decide⟩ i j) (block2 A ⟨2, by decide⟩ i j))
                       (fun i j => xor (block2 B ⟨0, by decide⟩ i j) (block2 B ⟨1, by decide⟩ i j)) ir ic)) := by
      rw [xorFin_7]
      simp [xorFin_4, strassenCMask, strassenLMask, strassenRMask, mul2]
    rw [hlhs]
    have hstep := hs_spec.2.2.2
    dsimp only at hstep
    rw [show xor (xor (mul2 (fun i j => xor (block2 A ⟨0, by decide⟩ i j) (block2 A ⟨3, by decide⟩ i j))
                            (fun i j => xor (block2 B ⟨0, by decide⟩ i j) (block2 B ⟨3, by decide⟩ i j)) ir ic)
                      (mul2 (fun i j => xor (block2 A ⟨2, by decide⟩ i j) (block2 A ⟨3, by decide⟩ i j))
                            (block2 B ⟨0, by decide⟩) ir ic))
                 (xor (mul2 (block2 A ⟨0, by decide⟩)
                            (fun i j => xor (block2 B ⟨1, by decide⟩ i j) (block2 B ⟨3, by decide⟩ i j)) ir ic)
                      (mul2 (fun i j => xor (block2 A ⟨0, by decide⟩ i j) (block2 A ⟨2, by decide⟩ i j))
                            (fun i j => xor (block2 B ⟨0, by decide⟩ i j) (block2 B ⟨1, by decide⟩ i j)) ir ic)) =
             xor (mul2 (block2 A ⟨2, by decide⟩) (block2 B ⟨1, by decide⟩) ir ic)
                 (mul2 (block2 A ⟨3, by decide⟩) (block2 B ⟨3, by decide⟩) ir ic) from hstep]
    simp only [matVecEntry, xorList, plus, mul, mul2, List.finRange_succ, List.finRange_zero,
               List.map_cons, List.map_nil, block2, Bool.xor_false]
    exact Bool.xor_assoc _ _ _

/-- **Exact Block-Strassen Residual Bridge Theorem (`blockStrassen42_residual`):**
    On EVERY entry `(2*br + ir, 2*bc + ic)` of a binary `4 × 4` product `A · B`, the XOR
    difference between the `42`-gate Block-Strassen + symmetric-pair (no-pregate) output and
    the true product `(A · B)_{2*br+ir, 2*bc+ic}` is **exactly**
    `strassenErr ⟨2*br + bc⟩ (offDiagVec4 A)`. -/
theorem blockStrassen42_residual (A B : Mat 4 4) (br bc ir ic : Fin 2) :
    xor (blockStrassen42 A B br bc ir ic)
        (matVecEntry (fun r k (z : RectDomN 4 4) => z.1 r k)
          (fun k (z : RectDomN 4 4) => z.2 k ⟨2 * bc.val + ic.val, by omega⟩)
          ⟨2 * br.val + ir.val, by omega⟩ (A, B)) =
      strassenErr ⟨2 * br.val + bc.val, by omega⟩ (offDiagVec4 A) := by
  let s : Fin 4 := ⟨2 * br.val + bc.val, by omega⟩
  rw [← blockStrassen_exact_block A B br bc ir ic]
  unfold blockStrassen42 strassenErr
  have h1 :
      xorFin 7 (fun t =>
        strassenCMask s t &&
          symPair2x2NoPregate
            (fun i j => xorFin 4 (fun b => strassenLMask t b && block2 A b i j))
            (fun i j => xorFin 4 (fun b => strassenRMask t b && block2 B b i j))
            ir ic) =
      xor
        (xorFin 7 (fun t =>
          strassenCMask s t &&
            mul2
              (fun i j => xorFin 4 (fun b => strassenLMask t b && block2 A b i j))
              (fun i j => xorFin 4 (fun b => strassenRMask t b && block2 B b i j))
              ir ic))
        (xorFin 7 (fun t => strassenCMask s t && strassenPregate t (offDiagVec4 A))) := by
    rw [← xorFin_xor]
    refine xorFin_congr fun t => ?_
    rw [symPair2x2NoPregate_spec]
    have hpre :
        (xorFin 4 (fun b => strassenLMask t b && block2 A b ⟨0, by decide⟩ ⟨1, by decide⟩) &&
         xorFin 4 (fun b => strassenLMask t b && block2 A b ⟨1, by decide⟩ ⟨0, by decide⟩)) =
        strassenPregate t (offDiagVec4 A) := by
      unfold strassenPregate
      have hL : xorFin 4 (fun b => strassenLMask t b && block2 A b ⟨0, by decide⟩ ⟨1, by decide⟩) =
                xorFin 4 (fun i => strassenLMask t i && offDiagVec4 A ⟨i.val, by omega⟩) := by
        refine xorFin_congr fun b => ?_
        have hlt : b.val < 4 := b.isLt
        simp [block2, offDiagVec4, hlt]
      have hR : xorFin 4 (fun b => strassenLMask t b && block2 A b ⟨1, by decide⟩ ⟨0, by decide⟩) =
                xorFin 4 (fun j => strassenLMask t j && offDiagVec4 A ⟨4 + j.val, by omega⟩) := by
        refine xorFin_congr fun b => ?_
        have hge : ¬ (4 + b.val < 4) := by omega
        simp [block2, offDiagVec4, hge]
      rw [hL, hR]
    rw [hpre]
    generalize strassenCMask s t = c
    generalize mul2 _ _ ir ic = m
    generalize strassenPregate t (offDiagVec4 A) = p
    cases c <;> cases m <;> cases p <;> rfl
  rw [h1]
  generalize xorFin 7 (fun t => strassenCMask s t && mul2 _ _ ir ic) = X
  generalize xorFin 7 (fun t => strassenCMask s t && strassenPregate t (offDiagVec4 A)) = E
  cases X <;> cases E <;> rfl

/-! ### 4. Trivial `7`-AND Upper Bound (`MC_∧(E) ≤ 7`) -/

private theorem aff_xorFin {X : Type} {B : Family X} :
    ∀ (n : Nat) (F : Fin n → Signal X),
      (∀ i, Aff B (F i)) → Aff B (fun z => xorFin n (fun i => F i z))
  | 0, _, _ => .konst false
  | n + 1, F, h =>
    .add (h ⟨0, Nat.zero_lt_succ n⟩)
      (aff_xorFin n (fun i => F i.succ) (fun i => h i.succ))

/-- **7-AND Upper Bound for the Strassen Block-Pregate Error Space:**
    Computing the `7` Strassen block pregates directly yields `Program 7 (vecInputs 8) strassenErrOutputs`. -/
theorem strassen_pregate_error_upper_7 :
    Program 7 (vecInputs 8) strassenErrOutputs := by
  let Lsig (t : Fin 7) : Signal (Vec 8) := fun v =>
    xorFin 4 (fun i => strassenLMask t i && v ⟨i.val, by omega⟩)
  let Rsig (t : Fin 7) : Signal (Vec 8) := fun v =>
    xorFin 4 (fun j => strassenLMask t j && v ⟨4 + j.val, by omega⟩)
  have hLaff : ∀ t : Fin 7, Aff (vecInputs 8) (Lsig t) := fun t =>
    aff_xorFin 4 (fun i (v : Vec 8) => strassenLMask t i && v ⟨i.val, by omega⟩) (fun i => by
      cases strassenLMask t i
      · exact .konst false
      · simpa using (Aff.base _ ⟨⟨i.val, by omega⟩, rfl⟩ : Aff (vecInputs 8) (fun v => v ⟨i.val, by omega⟩)))
  have hRaff : ∀ t : Fin 7, Aff (vecInputs 8) (Rsig t) := fun t =>
    aff_xorFin 4 (fun j (v : Vec 8) => strassenLMask t j && v ⟨4 + j.val, by omega⟩) (fun j => by
      cases strassenLMask t j
      · exact .konst false
      · simpa using (Aff.base _ ⟨⟨4 + j.val, by omega⟩, rfl⟩ : Aff (vecInputs 8) (fun v => v ⟨4 + j.val, by omega⟩)))
  let B0 := vecInputs 8
  let B1 := addWire B0 (mul (Lsig ⟨0, by decide⟩) (Rsig ⟨0, by decide⟩))
  let B2 := addWire B1 (mul (Lsig ⟨1, by decide⟩) (Rsig ⟨1, by decide⟩))
  let B3 := addWire B2 (mul (Lsig ⟨2, by decide⟩) (Rsig ⟨2, by decide⟩))
  let B4 := addWire B3 (mul (Lsig ⟨3, by decide⟩) (Rsig ⟨3, by decide⟩))
  let B5 := addWire B4 (mul (Lsig ⟨4, by decide⟩) (Rsig ⟨4, by decide⟩))
  let B6 := addWire B5 (mul (Lsig ⟨5, by decide⟩) (Rsig ⟨5, by decide⟩))
  let B7 := addWire B6 (mul (Lsig ⟨6, by decide⟩) (Rsig ⟨6, by decide⟩))
  have w1 : ∀ {f}, Aff B0 f → Aff B1 f := fun h => weaken h
  have w2 : ∀ {f}, Aff B0 f → Aff B2 f := fun h => weaken (w1 h)
  have w3 : ∀ {f}, Aff B0 f → Aff B3 f := fun h => weaken (w2 h)
  have w4 : ∀ {f}, Aff B0 f → Aff B4 f := fun h => weaken (w3 h)
  have w5 : ∀ {f}, Aff B0 f → Aff B5 f := fun h => weaken (w4 h)
  have w6 : ∀ {f}, Aff B0 f → Aff B6 f := fun h => weaken (w5 h)
  refine .gate (hLaff ⟨0, by decide⟩) (hRaff ⟨0, by decide⟩) ?_
  refine .gate (w1 (hLaff ⟨1, by decide⟩)) (w1 (hRaff ⟨1, by decide⟩)) ?_
  refine .gate (w2 (hLaff ⟨2, by decide⟩)) (w2 (hRaff ⟨2, by decide⟩)) ?_
  refine .gate (w3 (hLaff ⟨3, by decide⟩)) (w3 (hRaff ⟨3, by decide⟩)) ?_
  refine .gate (w4 (hLaff ⟨4, by decide⟩)) (w4 (hRaff ⟨4, by decide⟩)) ?_
  refine .gate (w5 (hLaff ⟨5, by decide⟩)) (w5 (hRaff ⟨5, by decide⟩)) ?_
  refine .gate (w6 (hLaff ⟨6, by decide⟩)) (w6 (hRaff ⟨6, by decide⟩)) ?_
  refine .done ?_
  have hpreAff : ∀ t : Fin 7, Aff B7 (strassenPregate t) := by
    intro ⟨tv, htv⟩
    match tv, htv with
    | 0, _ => exact weaken (weaken (weaken (weaken (weaken (weaken (.base _ (Or.inr rfl)))))))
    | 1, _ => exact weaken (weaken (weaken (weaken (weaken (.base _ (Or.inr rfl))))))
    | 2, _ => exact weaken (weaken (weaken (weaken (.base _ (Or.inr rfl)))))
    | 3, _ => exact weaken (weaken (weaken (.base _ (Or.inr rfl))))
    | 4, _ => exact weaken (weaken (.base _ (Or.inr rfl)))
    | 5, _ => exact weaken (.base _ (Or.inr rfl))
    | 6, _ => exact .base _ (Or.inr rfl)
  rintro _ ⟨s, rfl⟩
  exact aff_xorFin 7 (fun t v => strassenCMask s t && strassenPregate t v) (fun t => by
    cases strassenCMask s t
    · exact .konst false
    · have hEq : (fun v => true && strassenPregate t v) = strassenPregate t :=
        funext fun _ => Bool.true_and _
      rw [hEq]
      exact hpreAff t)

/-! ### 5. Unconditional Lower Bound `6 ≤ MC_∧(E)` via Nonsingular Pair `(mask 6, mask 11, mask 13)` -/

/-- The `4 × 4` symmetric matrix `M_s` such that `strassenErr s v = u^T M_s w`
    where `u_i = v_i` and `w_j = v_{4 + j}`. -/
def strassenErrMat (s : Fin 4) (i j : Fin 4) : Bool :=
  xorFin 7 (fun t => strassenCMask s t && (strassenLMask t i && strassenLMask t j))

/-- General bilinear quadratic form `v ↦ ∑_{i,j < 4} M i j · v_i · v_{4+j}` on `Vec 8`. -/
def bilin4 (M : Fin 4 → Fin 4 → Bool) (v : Vec 8) : Bool :=
  xorFin 4 (fun i => xorFin 4 (fun j => M i j && (v ⟨i.val, by omega⟩ && v ⟨4 + j.val, by omega⟩)))

private theorem bilin4_polar (M : Fin 4 → Fin 4 → Bool) (x y : Vec 8) :
    polar (bilin4 M) x y =
      xorFin 4 (fun i => xorFin 4 (fun j =>
        M i j && xor (x ⟨i.val, by omega⟩ && y ⟨4 + j.val, by omega⟩)
                     (y ⟨i.val, by omega⟩ && x ⟨4 + j.val, by omega⟩))) := by
  unfold polar bilin4
  have hzero : xorFin 4 (fun i => xorFin 4 (fun j =>
      M i j && (vzero (m := 8) ⟨i.val, by omega⟩ && vzero (m := 8) ⟨4 + j.val, by omega⟩))) = false := by
    simp [vzero, xorFin_zero]
  rw [hzero, Bool.false_xor]
  rw [← xorFin_xor, ← xorFin_xor]
  refine xorFin_congr fun i => ?_
  rw [← xorFin_xor, ← xorFin_xor]
  refine xorFin_congr fun j => ?_
  simp only [vxor]
  generalize M i j = m
  generalize x ⟨i.val, by omega⟩ = x1
  generalize y ⟨i.val, by omega⟩ = y1
  generalize x ⟨4 + j.val, by omega⟩ = x2
  generalize y ⟨4 + j.val, by omega⟩ = y2
  cases m <;> cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;> rfl

private theorem bilin4_isQuadratic (M : Fin 4 → Fin 4 → Bool) :
    IsQuadratic (bilin4 M) := by
  refine ⟨fun u1 u2 v => ?_⟩
  rw [bilin4_polar, bilin4_polar, bilin4_polar, ← xorFin_xor]
  refine xorFin_congr fun i => ?_
  rw [← xorFin_xor]
  refine xorFin_congr fun j => ?_
  simp only [vxor]
  generalize M i j = m
  generalize u1 ⟨i.val, by omega⟩ = a1
  generalize u2 ⟨i.val, by omega⟩ = a2
  generalize v ⟨i.val, by omega⟩ = av
  generalize u1 ⟨4 + j.val, by omega⟩ = b1
  generalize u2 ⟨4 + j.val, by omega⟩ = b2
  generalize v ⟨4 + j.val, by omega⟩ = bv
  cases m <;> cases a1 <;> cases a2 <;> cases av <;> cases b1 <;> cases b2 <;> cases bv <;> rfl

/-- Decidable check that a `4 × 4` symmetric Boolean matrix `M` is nonsingular over `F_2`. -/
def mat4SymNondegBool (M : Fin 4 → Fin 4 → Bool) : Bool :=
  (List.finRange 4).all (fun i => (List.finRange 4).all (fun j => M i j == M j i)) &&
  ((List.range 16).filter (fun z => z != 0)).all (fun z =>
    (List.finRange 4).any (fun j =>
      xorFin 4 (fun i => M i j && (((z >>> i.val) &&& 1) == 1))))

private theorem bilin4_nondegenerate_of_mat4 (M : Fin 4 → Fin 4 → Bool)
    (h : mat4SymNondegBool M = true) : Nondegenerate (bilin4 M) := by
  intro v hv
  have hsym : ∀ i j : Fin 4, M i j = M j i := by
    intro i j
    simp only [mat4SymNondegBool, Bool.and_eq_true, List.all_eq_true] at h
    exact beq_iff_eq.mp (h.1 i (List.mem_finRange i) j (List.mem_finRange j))
  have hex : ∃ idx : Fin 8, v idx = true := by
    by_cases hall : allFin 8 (fun i => !v i) = true
    · exfalso; apply hv; funext i
      have hi := allFin_true_iff.mp hall i
      cases hvi : v i <;> simp [hvi] at hi ⊢
      rfl
    · have hf : ∀ (m : Nat) (P : Fin m → Bool), allFin m (fun i => !P i) = false → ∃ i, P i = true := by
        intro m
        induction m with
        | zero => intro P hp; simp [allFin] at hp
        | succ m ihm =>
          intro P hp; simp only [allFin] at hp
          cases h0 : P ⟨0, Nat.zero_lt_succ m⟩
          · simp only [h0, Bool.not_false, Bool.true_and] at hp
            obtain ⟨j, hj⟩ := ihm (fun i => P i.succ) hp
            exact ⟨j.succ, hj⟩
          · exact ⟨⟨0, Nat.zero_lt_succ m⟩, h0⟩
      exact hf 8 v (Bool.eq_false_iff.mpr hall)
  obtain ⟨idx, hidx⟩ := hex
  have hfin4 : ∀ k : Fin 4,
      k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ ∨ k = ⟨2, by decide⟩ ∨ k = ⟨3, by decide⟩ := by
    intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => left; rfl
    | 1, _ => right; left; rfl
    | 2, _ => right; right; left; rfl
    | 3, _ => right; right; right; rfl
  have hcheck : ∀ (w : Fin 4 → Bool), (∃ i, w i = true) →
      ∃ j : Fin 4, xorFin 4 (fun i => M i j && w i) = true := by
    intro w ⟨i0, hi0⟩
    let x : Nat :=
      (if w ⟨0, by decide⟩ then 1 else 0) + (if w ⟨1, by decide⟩ then 2 else 0) +
      (if w ⟨2, by decide⟩ then 4 else 0) + (if w ⟨3, by decide⟩ then 8 else 0)
    have hx_lt : x < 16 := by
      dsimp only [x]
      generalize w ⟨0, by decide⟩ = b0; generalize w ⟨1, by decide⟩ = b1
      generalize w ⟨2, by decide⟩ = b2; generalize w ⟨3, by decide⟩ = b3
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have hx_nz : x ≠ 0 := by
      dsimp only [x]
      rcases hfin4 i0 with rfl | rfl | rfl | rfl <;>
        (revert hi0; generalize w ⟨0, by decide⟩ = b0; generalize w ⟨1, by decide⟩ = b1;
         generalize w ⟨2, by decide⟩ = b2; generalize w ⟨3, by decide⟩ = b3;
         cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide)
    have hw_app : ∀ i : Fin 4, (((x >>> i.val) &&& 1) == 1) = w i := by
      intro i
      dsimp only [x]
      rcases hfin4 i with rfl | rfl | rfl | rfl <;>
        (generalize w ⟨0, by decide⟩ = b0; generalize w ⟨1, by decide⟩ = b1;
         generalize w ⟨2, by decide⟩ = b2; generalize w ⟨3, by decide⟩ = b3;
         cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl)
    have hmem : x ∈ (List.range 16).filter (fun z => z != 0) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hx_lt, bne_iff_ne.mpr hx_nz⟩
    simp only [mat4SymNondegBool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
    obtain ⟨j, _, hj⟩ := h.2 x hmem
    simp only [hw_app] at hj
    exact ⟨j, hj⟩
  by_cases hlt : idx.val < 4
  · let w : Fin 4 → Bool := fun i => v ⟨i.val, by omega⟩
    have hw_nz : ∃ i, w i = true := ⟨⟨idx.val, hlt⟩, by simpa [w] using hidx⟩
    obtain ⟨j0, hj0⟩ := hcheck w hw_nz
    refine ⟨vbasis ⟨4 + j0.val, by omega⟩, ?_⟩
    rw [bilin4_polar]
    rw [← hj0]
    refine xorFin_congr fun i => ?_
    rw [xorFin_single j0]
    · simp only [vbasis]
      have hne : (⟨4 + j0.val, by omega⟩ : Fin 8) ≠ ⟨i.val, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      simp [hne, w]
    · intro j hjj
      simp only [vbasis]
      have h1 : (⟨4 + j0.val, by omega⟩ : Fin 8) ≠ ⟨i.val, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      have h2 : (⟨4 + j0.val, by omega⟩ : Fin 8) ≠ ⟨4 + j.val, by omega⟩ := by
        intro heq; apply hjj; ext; have := congrArg Fin.val heq; dsimp only at this; omega
      simp [h1, h2]
  · let w : Fin 4 → Bool := fun j => v ⟨4 + j.val, by omega⟩
    have hw_nz : ∃ j, w j = true := ⟨⟨idx.val - 4, by omega⟩, by
      dsimp only [w]
      have : (⟨4 + (idx.val - 4), by omega⟩ : Fin 8) = idx := by ext; dsimp only; omega
      rw [this]; exact hidx⟩
    obtain ⟨i0, hi0⟩ := hcheck w hw_nz
    refine ⟨vbasis ⟨i0.val, by omega⟩, ?_⟩
    rw [bilin4_polar]
    rw [xorFin_single i0]
    · rw [← hi0]
      refine xorFin_congr fun j => ?_
      simp only [vbasis]
      have hne : (⟨i0.val, by omega⟩ : Fin 8) ≠ ⟨4 + j.val, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      simp [hne, w, hsym i0 j]
    · intro i hii
      rw [xorFin_congr fun j => ?_]
      · exact xorFin_zero 4
      · simp only [vbasis]
        have h1 : (⟨i0.val, by omega⟩ : Fin 8) ≠ ⟨i.val, by omega⟩ := by
          intro heq; apply hii; ext; have := congrArg Fin.val heq; dsimp only at this; omega
        have h2 : (⟨i0.val, by omega⟩ : Fin 8) ≠ ⟨4 + j.val, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        simp [h1, h2]

private theorem strassenPregate_eq_bilin4 (t : Fin 7) (v : Vec 8) :
    strassenPregate t v =
      bilin4 (fun i j => strassenLMask t i && strassenLMask t j) v := by
  unfold strassenPregate bilin4
  have hdist : ∀ (A B : Fin 4 → Bool),
      (xorFin 4 A && xorFin 4 B) = xorFin 4 (fun i => xorFin 4 (fun j => A i && B j)) := by
    intro A B
    have hright : ∀ (n : Nat) (F : Fin n → Bool) (x : Bool),
        (xorFin n F && x) = xorFin n (fun i => F i && x) := by
      intro n F x; induction n with
      | zero => simp [xorFin]
      | succ n ih =>
        simp only [xorFin, ← ih]
        generalize F ⟨0, Nat.zero_lt_succ n⟩ = a
        generalize xorFin n (fun i => F i.succ) = b
        cases a <;> cases b <;> cases x <;> rfl
    rw [hright 4 A (xorFin 4 B)]
    refine xorFin_congr fun i => ?_
    rw [← xorFin_and_left]
  rw [hdist]
  refine xorFin_congr fun i => xorFin_congr fun j => ?_
  dsimp only
  generalize strassenLMask t i = li
  generalize strassenLMask t j = lj
  generalize v ⟨i.val, by omega⟩ = ui
  generalize v ⟨4 + j.val, by omega⟩ = wj
  cases li <;> cases lj <;> cases ui <;> cases wj <;> rfl

private theorem strassenErr_eq_bilin4 (s : Fin 4) :
    strassenErr s = bilin4 (strassenErrMat s) := by
  funext v
  unfold strassenErr bilin4 strassenErrMat
  have hterm : ∀ t : Fin 7,
      (strassenCMask s t && strassenPregate t v) =
      xorFin 4 (fun i => xorFin 4 (fun j =>
        (strassenCMask s t && (strassenLMask t i && strassenLMask t j)) &&
          (v ⟨i.val, by omega⟩ && v ⟨4 + j.val, by omega⟩))) := by
    intro t
    rw [strassenPregate_eq_bilin4, bilin4, ← xorFin_and_left]
    refine xorFin_congr fun i => ?_
    rw [← xorFin_and_left]
    refine xorFin_congr fun j => ?_
    cases strassenCMask s t <;> cases strassenLMask t i <;> cases strassenLMask t j <;> rfl
  rw [xorFin_congr hterm, xorFin_comm]
  refine xorFin_congr fun i => ?_
  rw [xorFin_comm]
  refine xorFin_congr fun j => ?_
  have hright : ∀ (n : Nat) (F : Fin n → Bool) (x : Bool),
      xorFin n (fun k => F k && x) = (xorFin n F && x) := by
    intro n F x; induction n with
    | zero => simp [xorFin]
    | succ n ih =>
      simp only [xorFin, ih]
      generalize F ⟨0, Nat.zero_lt_succ n⟩ = a
      generalize xorFin n (fun k => F k.succ) = b
      cases a <;> cases b <;> cases x <;> rfl
  exact hright 7 _ _

/-- Linear combination of `strassenErrMat` indexed by a 4-bit mask `m : Nat`. -/
def strassenMaskMat (m : Nat) (i j : Fin 4) : Bool :=
  xorFin 4 (fun s => m.testBit s.val && strassenErrMat s i j)

/-- Nonsingular pair member `f = E_1 ⊕ E_2` (mask `6`). -/
def strassenErrF : Vec 8 → Bool :=
  plus (strassenErr ⟨1, by decide⟩) (strassenErr ⟨2, by decide⟩)

/-- Nonsingular pair member `g = E_0 ⊕ E_1 ⊕ E_3` (mask `11`). -/
def strassenErrG : Vec 8 → Bool :=
  plus (strassenErr ⟨0, by decide⟩) (plus (strassenErr ⟨1, by decide⟩) (strassenErr ⟨3, by decide⟩))

private theorem strassenErrF_eq : strassenErrF = bilin4 (strassenMaskMat 6) := by
  funext v
  simp only [strassenErrF, plus, strassenErr_eq_bilin4, bilin4, strassenMaskMat]
  rw [← xorFin_xor]
  refine xorFin_congr fun i => ?_
  rw [← xorFin_xor]
  refine xorFin_congr fun j => ?_
  rw [xorFin_4]
  simp only [show Nat.testBit 6 0 = false by decide, show Nat.testBit 6 1 = true by decide,
             show Nat.testBit 6 2 = true by decide, show Nat.testBit 6 3 = false by decide,
             Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_false]
  generalize strassenErrMat ⟨1, by decide⟩ i j = m1
  generalize strassenErrMat ⟨2, by decide⟩ i j = m2
  generalize (v ⟨i.val, by omega⟩ && v ⟨4 + j.val, by omega⟩) = x
  cases m1 <;> cases m2 <;> cases x <;> rfl

private theorem strassenErrG_eq : strassenErrG = bilin4 (strassenMaskMat 11) := by
  funext v
  simp only [strassenErrG, plus, strassenErr_eq_bilin4, bilin4, strassenMaskMat]
  rw [← xorFin_xor, ← xorFin_xor]
  refine xorFin_congr fun i => ?_
  rw [← xorFin_xor, ← xorFin_xor]
  refine xorFin_congr fun j => ?_
  rw [xorFin_4]
  simp only [show Nat.testBit 11 0 = true by decide, show Nat.testBit 11 1 = true by decide,
             show Nat.testBit 11 2 = false by decide, show Nat.testBit 11 3 = true by decide,
             Bool.false_and, Bool.true_and, Bool.false_xor]
  generalize strassenErrMat ⟨0, by decide⟩ i j = m0
  generalize strassenErrMat ⟨1, by decide⟩ i j = m1
  generalize strassenErrMat ⟨3, by decide⟩ i j = m3
  generalize (v ⟨i.val, by omega⟩ && v ⟨4 + j.val, by omega⟩) = x
  cases m0 <;> cases m1 <;> cases m3 <;> cases x <;> rfl

private theorem strassenErrFG_eq : plus strassenErrF strassenErrG = bilin4 (strassenMaskMat 13) := by
  funext v
  rw [plus, strassenErrF_eq, strassenErrG_eq]
  simp only [bilin4, strassenMaskMat]
  rw [← xorFin_xor]
  refine xorFin_congr fun i => ?_
  rw [← xorFin_xor]
  refine xorFin_congr fun j => ?_
  rw [xorFin_4, xorFin_4, xorFin_4]
  simp only [show Nat.testBit 6 0 = false by decide, show Nat.testBit 6 1 = true by decide,
             show Nat.testBit 6 2 = true by decide, show Nat.testBit 6 3 = false by decide,
             show Nat.testBit 11 0 = true by decide, show Nat.testBit 11 1 = true by decide,
             show Nat.testBit 11 2 = false by decide, show Nat.testBit 11 3 = true by decide,
             show Nat.testBit 13 0 = true by decide, show Nat.testBit 13 1 = false by decide,
             show Nat.testBit 13 2 = true by decide, show Nat.testBit 13 3 = true by decide,
             Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_false]
  generalize strassenErrMat ⟨0, by decide⟩ i j = m0
  generalize strassenErrMat ⟨1, by decide⟩ i j = m1
  generalize strassenErrMat ⟨2, by decide⟩ i j = m2
  generalize strassenErrMat ⟨3, by decide⟩ i j = m3
  generalize (v ⟨i.val, by omega⟩ && v ⟨4 + j.val, by omega⟩) = x
  cases m0 <;> cases m1 <;> cases m2 <;> cases m3 <;> cases x <;> rfl

theorem strassenMask6_nondeg : Nondegenerate strassenErrF := by
  rw [strassenErrF_eq]
  exact bilin4_nondegenerate_of_mat4 (strassenMaskMat 6) (by decide)

theorem strassenMask11_nondeg : Nondegenerate strassenErrG := by
  rw [strassenErrG_eq]
  exact bilin4_nondegenerate_of_mat4 (strassenMaskMat 11) (by decide)

theorem strassenMask13_nondeg : Nondegenerate (plus strassenErrF strassenErrG) := by
  rw [strassenErrFG_eq]
  exact bilin4_nondegenerate_of_mat4 (strassenMaskMat 13) (by decide)

/-- **UNCONDITIONAL ARBITRARY-DEPTH BLOCK-STRASSEN PREGATE OBSTRUCTION (`6 ≤ MC_∧(E)`):**
    Every unrestricted Boolean XOR–AND circuit (of arbitrary depth, with arbitrary nonlinear
    feedback) computing the `4` Block-Strassen symmetric-pair residual forms `{E_0, E_1, E_2, E_3}`
    on `Vec 8` requires at least **`6` AND gates**. -/
theorem strassen_pregate_error_lower_6 {k : Nat}
    (p : Program k (vecInputs 8) strassenErrOutputs) : 6 ≤ k := by
  have pPair : Program k (vecInputs 8) (fun h => h = strassenErrF ∨ h = strassenErrG) := by
    refine decode p ?_
    rintro h (rfl | rfl)
    · exact .add (.base _ ⟨⟨1, by decide⟩, rfl⟩) (.base _ ⟨⟨2, by decide⟩, rfl⟩)
    · exact .add (.base _ ⟨⟨0, by decide⟩, rfl⟩)
        (.add (.base _ ⟨⟨1, by decide⟩, rfl⟩) (.base _ ⟨⟨3, by decide⟩, rfl⟩))
  have hfq : IsQuadratic strassenErrF := strassenErrF_eq ▸ bilin4_isQuadratic _
  have hgq : IsQuadratic strassenErrG := strassenErrG_eq ▸ bilin4_isQuadratic _
  exact nonsingular_pair_lower_r_plus_2 (r := 4) (by omega)
    hfq hgq strassenMask6_nondeg strassenMask11_nondeg strassenMask13_nondeg pPair

/-- Embed `v : Vec 8` into the `8` off-diagonal block entries of `A : Mat 4 4` (with all other
    entries of `A` and all of `B` set to `false`). -/
def embedOffDiag4 (v : Vec 8) : RectDomN 4 4 :=
  (fun i j =>
    if i.val % 2 = 0 ∧ j.val % 2 = 1 then
      v ⟨2 * (i.val / 2) + j.val / 2, by omega⟩
    else if i.val % 2 = 1 ∧ j.val % 2 = 0 then
      v ⟨4 + 2 * (i.val / 2) + j.val / 2, by omega⟩
    else false,
   fun _ _ => false)

private theorem offDiagVec4_embed (v : Vec 8) :
    offDiagVec4 (embedOffDiag4 v).1 = v := by
  funext ⟨k, hk⟩
  match k, hk with
  | 0, _ => simp [offDiagVec4, embedOffDiag4]
  | 1, _ => simp [offDiagVec4, embedOffDiag4]; rfl
  | 2, _ => simp [offDiagVec4, embedOffDiag4]
  | 3, _ => simp [offDiagVec4, embedOffDiag4]; rfl
  | 4, _ => simp [offDiagVec4, embedOffDiag4]
  | 5, _ => simp [offDiagVec4, embedOffDiag4]
  | 6, _ => simp [offDiagVec4, embedOffDiag4]; rfl
  | 7, _ => simp [offDiagVec4, embedOffDiag4]; rfl

/-- **Full `32`-Variable `4 × 4` Obstruction (`strassen_pregate_error_lower_on_mat4`):**
    Even with unrestricted access to all `32` entries of `(A, B) : RectDomN 4 4`, every
    arbitrary-depth XOR–AND circuit computing the `4` Block-Strassen residual bits
    `strassenErr s (offDiagVec4 A)` requires at least `6` AND gates. -/
theorem strassen_pregate_error_lower_on_mat4 {k : Nat}
    (p : Program k (rectInputsN 4 4) strassenErrOutputsMat4) : 6 ≤ k := by
  have hp : Program k (vecInputs 8) strassenErrOutputs := by
    have hpull := programPull p embedOffDiag4 (C := vecInputs 8) (by
      rintro _ (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩)
      · change Aff (vecInputs 8) (fun v => (embedOffDiag4 v).1 i j)
        dsimp only [embedOffDiag4]
        by_cases h1 : i.val % 2 = 0 ∧ j.val % 2 = 1
        · have heq : (fun (v : Vec 8) =>
              if i.val % 2 = 0 ∧ j.val % 2 = 1 then v ⟨2 * (i.val / 2) + j.val / 2, by omega⟩
              else if i.val % 2 = 1 ∧ j.val % 2 = 0 then v ⟨4 + 2 * (i.val / 2) + j.val / 2, by omega⟩
              else false) = fun (v : Vec 8) => v ⟨2 * (i.val / 2) + j.val / 2, by omega⟩ :=
            funext fun _ => by simp [h1]
          rw [heq]
          exact .base _ ⟨⟨2 * (i.val / 2) + j.val / 2, by omega⟩, rfl⟩
        · by_cases h2 : i.val % 2 = 1 ∧ j.val % 2 = 0
          · have heq : (fun (v : Vec 8) =>
                if i.val % 2 = 0 ∧ j.val % 2 = 1 then v ⟨2 * (i.val / 2) + j.val / 2, by omega⟩
                else if i.val % 2 = 1 ∧ j.val % 2 = 0 then v ⟨4 + 2 * (i.val / 2) + j.val / 2, by omega⟩
                else false) = fun (v : Vec 8) => v ⟨4 + 2 * (i.val / 2) + j.val / 2, by omega⟩ :=
              funext fun _ => by simp [h2]
            rw [heq]
            exact .base _ ⟨⟨4 + 2 * (i.val / 2) + j.val / 2, by omega⟩, rfl⟩
          · have heq : (fun (v : Vec 8) =>
                if i.val % 2 = 0 ∧ j.val % 2 = 1 then v ⟨2 * (i.val / 2) + j.val / 2, by omega⟩
                else if i.val % 2 = 1 ∧ j.val % 2 = 0 then v ⟨4 + 2 * (i.val / 2) + j.val / 2, by omega⟩
                else false) = fun (_ : Vec 8) => false :=
              funext fun _ => by simp [h1, h2]
            rw [heq]
            exact .konst false
      · exact .konst false)
    refine decode hpull ?_
    rintro _ ⟨s, rfl⟩
    refine .base _ ⟨fun z => strassenErr s (offDiagVec4 z.1), ⟨s, rfl⟩, ?_⟩
    funext v
    simp [pull, offDiagVec4_embed]
  exact strassen_pregate_error_lower_6 hp

/-- **Tight Bounds for the Strassen Block-Pregate Error Space:** `6 ≤ MC_∧(E) ≤ 7`. -/
theorem strassen_pregate_error_bounds :
    Program 7 (vecInputs 8) strassenErrOutputs ∧
    ∀ k, Program k (vecInputs 8) strassenErrOutputs → 6 ≤ k :=
  ⟨strassen_pregate_error_upper_7, fun _ p => strassen_pregate_error_lower_6 p⟩

/-- **Block-Strassen + Shared-Pregate Hybrid Cannot Beat `46`:**
    Combining the `42` per-block symmetric-pair gates with ANY unrestricted circuit computing the
    `4` residual bits yields total gate count `42 + k ≥ 48 > 46`. -/
theorem strassen_hybrid_cost_ge_48 {k : Nat}
    (p : Program k (rectInputsN 4 4) strassenErrOutputsMat4) : 48 ≤ 42 + k := by
  have hk := strassen_pregate_error_lower_on_mat4 p
  omega

#print axioms four_by_four_upper_46_anchored
#print axioms four_by_four_batch_upper_anchored
#print axioms blockStrassen42_residual
#print axioms strassen_pregate_error_upper_7
#print axioms strassenMask6_nondeg
#print axioms strassenMask11_nondeg
#print axioms strassenMask13_nondeg
#print axioms strassen_pregate_error_lower_6
#print axioms strassen_pregate_error_lower_on_mat4
#print axioms strassen_pregate_error_bounds
#print axioms strassen_hybrid_cost_ge_48

end BeyondStrassen.FourByFourUpper45
