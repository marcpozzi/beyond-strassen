import ThreeByThreeLowerSymmetry
import BooleanPolynomialNormalize

/-! Unrestricted scalar lower bounds needed by the two-output counting argument.
No quadraticization theorem is assumed in this module. -/
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
namespace BeyondStrassen.ThreeByThreeLower
open Restriction ThreeByThreeLowerCore
open PrivateVariables (Bits)
open BooleanPolynomialNormalize

private theorem bx_comm (a b : Bool) : (a != b) = (b != a) := by cases a <;> cases b <;> rfl
local instance : Std.Commutative (fun (a b : Bool) => a != b) := ⟨bx_comm⟩

namespace TraceScalar
private theorem bit_if18 (b : Bool) (v : BitVec 18) (i : Nat) :
    (if b then v else 0).getLsbD i = (b && v.getLsbD i) := by cases b <;> simp

def shift (z : X × Bits 9) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 8 else 0) ^^^ (if z.2.2.2.2.2.1 then 16 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 32 else 0) ^^^ (if z.2.2.2.2.2.2.2.1 then 64 else 0) ^^^ (if z.2.2.2.2.2.2.2.2.1 then 128 else 0) ^^^ (if z.2.2.2.2.2.2.2.2.2.1 then 256 else 0)
def coeff (x : X) : Bits 9 :=
  (x.getLsbD 9,x.getLsbD 12,x.getLsbD 15,x.getLsbD 10,x.getLsbD 13,
   x.getLsbD 16,x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())

theorem hin : ∀ f, inputs f →
    PrivateVariables.Aff (PrivateVariables.Mixed 9 inputs) (pull shift f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i,
    (decide (i=0),decide (i=1),decide (i=2),decide (i=3),decide (i=4),
     decide (i=5),decide (i=6),decide (i=7),decide (i=8),()),
    .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,b6,b7,b8,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨
      i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,shift,PrivateVariables.mix,PrivateVariables.dot,input,
      BitVec.getLsbD_xor,bit_if18] <;> simp

theorem surj : ∀ t : Bits 9, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,⟨⟩⟩
  refine ⟨(if b0 then 512 else 0) ^^^ (if b1 then 4096 else 0) ^^^ (if b2 then 32768 else 0) ^^^ (if b3 then 1024 else 0) ^^^ (if b4 then 8192 else 0) ^^^ (if b5 then 65536 else 0) ^^^ (if b6 then 2048 else 0) ^^^ (if b7 then 16384 else 0) ^^^ (if b8 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  simp

theorem heq (x : X) (t : Bits 9) :
    q 273 (shift (x,t)) = PrivateVariables.target 9 (q 273) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,⟨⟩⟩
  simp [PrivateVariables.target,q,qAux]
  simp only [port,shift,PrivateVariables.dot,coeff,
    BitVec.getLsbD_xor,bit_if18]
  simp
  simp only [Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
  ac_rfl
end TraceScalar

theorem trace_scalar_lower9 {k : Nat} (p : Program k inputs (outputs [273])) : 9 ≤ k := by
  obtain ⟨r,hr,_⟩ := eliminate (q 273) [] TraceScalar.shift TraceScalar.coeff
    TraceScalar.hin TraceScalar.surj TraceScalar.heq
    (by intro f hf; simp at hf)
    (T := outputs [273]) (Aff.base _ (by simp [outputs,Out]))
    (by intro f hf; simp at hf) p
  omega

#print axioms trace_scalar_lower9

theorem scalar123_lower9 {k : Nat} (p : Program k inputs (outputs [123])) : 9 ≤ k := by
  have pp := program_word [3,2,2,3] (by simp) p
  change Program k inputs (outputs [273]) at pp
  exact trace_scalar_lower9 pp
#print axioms scalar123_lower9

theorem scalar174_lower9 {k : Nat} (p : Program k inputs (outputs [174])) : 9 ≤ k := by
  have pp := program_word [0,2,3,2,3] (by simp) p
  change Program k inputs (outputs [273]) at pp
  exact trace_scalar_lower9 pp
#print axioms scalar174_lower9

theorem scalar213_lower9 {k : Nat} (p : Program k inputs (outputs [213])) : 9 ≤ k := by
  have pp := program_word [0,0,1,0,1,3,2] (by simp) p
  change Program k inputs (outputs [273]) at pp
  exact trace_scalar_lower9 pp
#print axioms scalar213_lower9

end BeyondStrassen.ThreeByThreeLower
