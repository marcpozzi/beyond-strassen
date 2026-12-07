import CompatibleLinearCertificates
import ThreeByThreeLowerModel

/-! Exact inverse-polar matrix certificate for the actual q123,q174 pencil.
Cross-coefficient matrices are defined by evaluation of the existing targets
on A/B coordinate pairs. Seven checked inverses prove independence of the
three inverse images of every nonzero eighteen-dimensional normal. Relating
these coefficient maps to hyperplane radicals is the separate geometric step.
-/
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000
namespace BeyondStrassen.PairInversePencil
open CompatibleBilinearCorrelation CompatibleLinearCertificates

abbrev X := V × V
private def masks : Array ThreeByThreeLower.Mask := #[123,174,213]

def crossRows (i : Fin 3) : List V :=
  (List.finRange 9).map fun a =>
    ((List.finRange 9).map fun b =>
      if ThreeByThreeLower.q masks[i.val]!
          ((1#18 <<< a.val) ^^^ (1#18 <<< (9+b.val)))
      then (1#9 <<< b.val) else 0).foldl (· ^^^ ·) 0

def transposeRows (i : Fin 3) : List V :=
  (List.finRange 9).map fun b =>
    ((List.finRange 9).map fun a =>
      if ThreeByThreeLower.q masks[i.val]!
          ((1#18 <<< a.val) ^^^ (1#18 <<< (9+b.val)))
      then (1#9 <<< a.val) else 0).foldl (· ^^^ ·) 0

def inverses : Array (List V) := #[
  [64,65,9,128,130,18,256,260,36],
  [73,64,65,146,128,130,292,256,260],
  [72,8,73,144,16,146,288,32,292]]
def inverseTransposes : Array (List V) := #[
  [6,48,384,4,32,256,3,24,192],
  [5,40,320,1,8,64,7,56,448],
  [4,32,256,7,56,448,5,40,320]]

private theorem actual_inverses_checked : ∀ i : Fin 3,
    (crossRows i).map (matApply inverses[i.val]!) = unitRows ∧
    (transposeRows i).map (matApply inverseTransposes[i.val]!) = unitRows := by
  decide

private theorem apply_inverse (rows back : List V)
    (h : rows.map (matApply back) = unitRows) (a : V) :
    matApply back (matApply rows a) = a := by
  rw [← matApply_map, h, matApply_units]

def polarMap (i : Fin 3) (x : X) : X :=
  (matApply (transposeRows i) x.2, matApply (crossRows i) x.1)
def inversePolar (i : Fin 3) (x : X) : X :=
  (matApply inverses[i.val]! x.2, matApply inverseTransposes[i.val]! x.1)

/-- These are inverses of the actual target cross-coefficient polar maps. -/
theorem inversePolar_left_inverse (i : Fin 3) (x : X) :
    inversePolar i (polarMap i x) = x := by
  apply Prod.ext
  · exact apply_inverse _ _ (actual_inverses_checked i).1 x.1
  · exact apply_inverse _ _ (actual_inverses_checked i).2 x.2

def combine (c : BitVec 3) (a b d : V) : V :=
  (if c[0] then a else 0) ^^^ (if c[1] then b else 0) ^^^
    (if c[2] then d else 0)
def combinationRows (c : BitVec 3) : List V :=
  (List.finRange 9).map fun i =>
    combine c inverses[0]![i.val]! inverses[1]![i.val]! inverses[2]![i.val]!
def combinationTransposes (c : BitVec 3) : List V :=
  (List.finRange 9).map fun i => combine c inverseTransposes[0]![i.val]!
    inverseTransposes[1]![i.val]! inverseTransposes[2]![i.val]!

private def witnesses : Array (List V) := #[
  [0,0,0,0,0,0,0,0,0],
  [3,24,192,7,56,448,1,8,64],
  [6,48,384,5,40,320,2,16,128],
  [2,16,128,3,24,192,7,56,448],
  [5,40,320,2,16,128,3,24,192],
  [7,56,448,1,8,64,4,32,256],
  [1,8,64,4,32,256,6,48,384],
  [4,32,256,6,48,384,5,40,320]]
private def transposeWitnesses : Array (List V) := #[
  [0,0,0,0,0,0,0,0,0],
  [73,9,8,146,18,16,292,36,32],
  [8,65,9,16,130,18,32,260,36],
  [72,73,64,144,146,128,288,292,256],
  [65,72,1,130,144,2,260,288,4],
  [9,1,65,18,2,130,36,4,260],
  [1,64,72,2,128,144,4,256,288],
  [64,8,73,128,16,146,256,32,292]]

private theorem combinations_checked : ∀ c : BitVec 3, c ≠ 0 →
    (combinationRows c).map (matApply witnesses[c.toNat]!) = unitRows ∧
    (combinationTransposes c).map (matApply transposeWitnesses[c.toNat]!) = unitRows := by
  decide

private theorem combination_apply_checked : ∀ c : BitVec 3, ∀ a : V,
    matApply (combinationRows c) a =
      combine c (matApply inverses[0]! a) (matApply inverses[1]! a)
        (matApply inverses[2]! a) ∧
    matApply (combinationTransposes c) a =
      combine c (matApply inverseTransposes[0]! a) (matApply inverseTransposes[1]! a)
        (matApply inverseTransposes[2]! a) := by
  decide

theorem inverse_combination_kernel (c : BitVec 3) (hc : c ≠ 0) (a : V) :
    (matApply (combinationRows c) a = 0 → a = 0) ∧
    (matApply (combinationTransposes c) a = 0 → a = 0) := by
  have h := combinations_checked c hc
  constructor
  · intro ha
    have hi := apply_inverse _ _ h.1 a
    rw [ha] at hi
    exact hi.symm.trans (matApply_zero _)
  · intro ha
    have hi := apply_inverse _ _ h.2 a
    rw [ha] at hi
    exact hi.symm.trans (matApply_zero _)

def combineInverseImages (c : BitVec 3) (a : X) : X :=
  (combine c (inversePolar 0 a).1 (inversePolar 1 a).1 (inversePolar 2 a).1,
   combine c (inversePolar 0 a).2 (inversePolar 1 a).2 (inversePolar 2 a).2)

/-- Every nonzero normal has three independent inverse-polar images.
Only 7 small inverse certificates are needed, not enumeration of normals. -/
theorem inverse_images_independent (a : X) (ha : a ≠ (0,0))
    (c : BitVec 3) (hc : combineInverseImages c a = (0,0)) : c = 0 := by
  by_cases hn : c = 0
  · exact hn
  have h1 : matApply (combinationRows c) a.2 = 0 := by
    rw [(combination_apply_checked c a.2).1]
    exact congrArg Prod.fst hc
  have h2 : matApply (combinationTransposes c) a.1 = 0 := by
    rw [(combination_apply_checked c a.1).2]
    exact congrArg Prod.snd hc
  exact False.elim (ha (Prod.ext ((inverse_combination_kernel c hn a.1).2 h2)
    ((inverse_combination_kernel c hn a.2).1 h1)))

#print axioms inversePolar_left_inverse
#print axioms inverse_combination_kernel
#print axioms inverse_images_independent
end BeyondStrassen.PairInversePencil
