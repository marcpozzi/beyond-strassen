import ThreeByThreeLowerReduction
import GeneralSharingUpper

/-! The 18-bit model is a pullback of the existing matrix-product interface. -/
namespace BeyondStrassen.ThreeByThreeLower
open Restriction GeneralSharingUpper

def toMatrices (x : X) : RectDomN 3 3 :=
  (fun i j => x.getLsbD (3*i.val+j.val),
   fun i j => x.getLsbD (9+3*i.val+j.val))

private theorem matrix_inputs (f : Signal (RectDomN 3 3)) (hf : rectInputsN 3 3 f) :
    Aff inputs (pull toMatrices f) := by
  rcases hf with ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩
  · exact .base _ ⟨3*i.val+j.val, by omega, rfl⟩
  · exact .base _ ⟨9+3*i.val+j.val, by omega, rfl⟩

private theorem port_pull (i j : Fin 3) :
    pull toMatrices (matVecEntry (fun r k (z : RectDomN 3 3) => z.1 r k)
      (fun k z => z.2 k j) i) = port i.val j.val := by
  funext x
  simp [pull, toMatrices, matVecEntry, xorList, List.finRange_succ,
    List.finRange_zero, port, plus, mul]

theorem rectangular_to_bits {k : Nat}
    (p : Program k (rectInputsN 3 3) (rectOutputsN 3 3)) :
    Program k inputs (outputs allMasks) := by
  apply decode (programPull p toMatrices matrix_inputs)
  intro f hf
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
  simp only [allMasks,List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    apply Aff.base
  · exact ⟨_,⟨0,0,rfl⟩,by rw [port_pull]; funext x; simp [q,qAux]⟩
  · exact ⟨_,⟨0,1,rfl⟩,by rw [port_pull]; funext x; simp [q,qAux]⟩
  · exact ⟨_,⟨0,2,rfl⟩,by rw [port_pull]; funext x; simp [q,qAux]⟩
  · exact ⟨_,⟨1,0,rfl⟩,by rw [port_pull]; funext x; simp [q,qAux]⟩
  · exact ⟨_,⟨1,1,rfl⟩,by rw [port_pull]; funext x; simp [q,qAux]⟩
  · exact ⟨_,⟨1,2,rfl⟩,by rw [port_pull]; funext x; simp [q,qAux]⟩
  · exact ⟨_,⟨2,0,rfl⟩,by rw [port_pull]; funext x; simp [q,qAux]⟩
  · exact ⟨_,⟨2,1,rfl⟩,by rw [port_pull]; funext x; simp [q,qAux]⟩
  · exact ⟨_,⟨2,2,rfl⟩,by rw [port_pull]; funext x; simp [q,qAux]⟩

#print axioms rectangular_to_bits
end BeyondStrassen.ThreeByThreeLower
