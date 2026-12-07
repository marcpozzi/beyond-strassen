import PrivateVariablesAffineSpan
import QuadraticPairPromise

/-! Unrestricted lower10 for the two A-only first-gate promise representatives.
This is a partial bound, not the missing lower13. -/
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
namespace BeyondStrassen.PairPromisePublicLower10
open Restriction ThreeByThreeLowerCore ThreeByThreeLower
open PrivateVariables (Bits)
abbrev D (j : Nat) := ZeroProduct (input 0) (input j)
def B (j : Nat) : Family (D j) := image Subtype.val inputs
def qD (j : Nat) (m : Mask) : Signal (D j) := pull Subtype.val (q m)
def allPublic {j : Nat} : Family (D j) := fun _ => True
private theorem bit_if18 (b : Bool) (v : X) (i : Nat) :
    (if b then v else 0).getLsbD i = (b && v.getLsbD i) := by cases b <;> simp
def shiftRaw (x : X) (z : Unit × Bits 9) : X := x ^^^ (if z.2.1 then 512 else 0) ^^^ (if z.2.2.1 then 1024 else 0) ^^^ (if z.2.2.2.1 then 2048 else 0) ^^^ (if z.2.2.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.2.2.1 then 8192 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 16384 else 0) ^^^ (if z.2.2.2.2.2.2.2.1 then 32768 else 0) ^^^ (if z.2.2.2.2.2.2.2.2.1 then 65536 else 0) ^^^ (if z.2.2.2.2.2.2.2.2.2.1 then 131072 else 0)
theorem shift_low (x : X) (z : Unit × Bits 9) (i : Nat) (hi : i < 9) :
    (shiftRaw x z).getLsbD i = x.getLsbD i := by
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [shiftRaw, BitVec.getLsbD_xor, bit_if18] <;> simp

def shift (j : Nat) (hj : j < 9) (z : D j × Bits 9) : D j :=
  ⟨shiftRaw z.1.val ((),z.2), by
    change ((shiftRaw z.1.val ((),z.2)).getLsbD 0 &&
      (shiftRaw z.1.val ((),z.2)).getLsbD j) = false
    rw [shift_low _ _ 0 (by decide), shift_low _ _ j hj]
    exact z.1.property⟩
def coeff (m : Mask) (x : X) : Bits 9 :=
  (xor (m.getLsbD 0 && x.getLsbD 0) (xor (m.getLsbD 3 && x.getLsbD 3) (m.getLsbD 6 && x.getLsbD 6)),
   xor (m.getLsbD 1 && x.getLsbD 0) (xor (m.getLsbD 4 && x.getLsbD 3) (m.getLsbD 7 && x.getLsbD 6)),
   xor (m.getLsbD 2 && x.getLsbD 0) (xor (m.getLsbD 5 && x.getLsbD 3) (m.getLsbD 8 && x.getLsbD 6)),
   xor (m.getLsbD 0 && x.getLsbD 1) (xor (m.getLsbD 3 && x.getLsbD 4) (m.getLsbD 6 && x.getLsbD 7)),
   xor (m.getLsbD 1 && x.getLsbD 1) (xor (m.getLsbD 4 && x.getLsbD 4) (m.getLsbD 7 && x.getLsbD 7)),
   xor (m.getLsbD 2 && x.getLsbD 1) (xor (m.getLsbD 5 && x.getLsbD 4) (m.getLsbD 8 && x.getLsbD 7)),
   xor (m.getLsbD 0 && x.getLsbD 2) (xor (m.getLsbD 3 && x.getLsbD 5) (m.getLsbD 6 && x.getLsbD 8)),
   xor (m.getLsbD 1 && x.getLsbD 2) (xor (m.getLsbD 4 && x.getLsbD 5) (m.getLsbD 7 && x.getLsbD 8)),
   xor (m.getLsbD 2 && x.getLsbD 2) (xor (m.getLsbD 5 && x.getLsbD 5) (m.getLsbD 8 && x.getLsbD 8)),())
private def unit9 (i : Fin 9) : X := BitVec.ofNat 18 (2^i.val)
private theorem unit_in_promise : ∀ j ∈ [1,3], ∀ i : Fin 9,
    mul (input 0) (input j) (unit9 i) = false := by decide
private def bits9 (v : BitVec 9) : Bits 9 :=
  (v.getLsbD 0,v.getLsbD 1,v.getLsbD 2,v.getLsbD 3,v.getLsbD 4,
   v.getLsbD 5,v.getLsbD 6,v.getLsbD 7,v.getLsbD 8,())
private theorem bit_if9 (b : Bool) (v : BitVec 9) (i : Nat) :
    (if b then v else 0).getLsbD i = (b && v.getLsbD i) := by cases b <;> simp
private theorem bits9_surj (v : Bits 9) : ∃ w, bits9 w = v := by
  rcases v with ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,⟨⟩⟩
  refine ⟨(if b0 then 1 else 0) ^^^ (if b1 then 2 else 0) ^^^ (if b2 then 4 else 0) ^^^ (if b3 then 8 else 0) ^^^ (if b4 then 16 else 0) ^^^ (if b5 then 32 else 0) ^^^ (if b6 then 64 else 0) ^^^ (if b7 then 128 else 0) ^^^ (if b8 then 256 else 0),?_⟩
  simp only [bits9,BitVec.getLsbD_xor,bit_if9]
  simp
private theorem coeff_basis_finite : ∀ m ∈ ([123,174,213] : List Mask), ∀ w : BitVec 9,
    (∀ i : Fin 9, PrivateVariables.dot 9 (coeff m (unit9 i)) (bits9 w) = false) →
      w = 0 := by decide
private theorem coeff_basis (m : Mask) (hm : m ∈ [123,174,213]) (v : Bits 9)
    (h : ∀ i : Fin 9, PrivateVariables.dot 9 (coeff m (unit9 i)) v = false) :
      v = PrivateVariables.zero 9 := by
  obtain ⟨w,rfl⟩ := bits9_surj v
  rw [coeff_basis_finite m hm w h]
  rfl

theorem coefficient_span (j : Nat) (hj : j ∈ [1,3]) (m : Mask)
    (hm : m ∈ [123,174,213]) :
    PrivateVariables.FullAffineSpan 9 (fun x : D j => coeff m x.val) := by
  intro v b h
  have hz : mul (input 0) (input j) (0 : X) = false := by simp [mul,input]
  have hb := h ⟨0,hz⟩
  simp [coeff, PrivateVariables.dot] at hb
  subst b
  apply coeff_basis m hm v
  intro i
  exact h ⟨unit9 i,unit_in_promise j hj i⟩

private theorem bx_comm (a b : Bool) : (a != b) = (b != a) := by cases a <;> cases b <;> rfl
local instance : Std.Associative (fun a b : Bool => a != b) := ⟨Bool.bne_assoc⟩
local instance : Std.Commutative (fun a b : Bool => a != b) := ⟨bx_comm⟩

theorem shifted_target (j : Nat) (hj : j < 9) (m : Mask) (x : D j) (t : Bits 9) :
    qD j m (shift j hj (x,t)) =
      PrivateVariables.target 9 (qD j m) (fun x : D j => coeff m x.val) x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,⟨⟩⟩
  simp only [qD,pull,q,qAux,port,shift,shiftRaw,coeff,PrivateVariables.target,
    PrivateVariables.dot,BitVec.getLsbD_xor,bit_if18]
  simp
  simp only [Bool.and_xor_distrib_left,Bool.and_comm,Bool.xor]
  ac_rfl

theorem input_shift (j : Nat) (hj : j < 9) : ∀ f, B j f →
    PrivateVariables.Aff (PrivateVariables.Mixed 9 (allPublic (j:=j)))
      (pull (shift j hj) f) := by
  rintro f ⟨_,⟨i,hi,rfl⟩,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨(fun x : D j => input i x.val),
    (decide (i=9),decide (i=10),decide (i=11),decide (i=12),decide (i=13),
     decide (i=14),decide (i=15),decide (i=16),decide (i=17),()),
    .signal trivial, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,b6,b7,b8,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨
    i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,shift,shiftRaw,input,PrivateVariables.mix,PrivateVariables.dot,
      BitVec.getLsbD_xor,bit_if18] <;> simp

theorem scalar_lower9 (j : Nat) (hj : j ∈ [1,3]) (m : Mask)
    (hm : m ∈ [123,174,213]) {k : Nat}
    (p : Program k (B j) (Out [qD j m])) : 9 ≤ k := by
  have hj9 : j < 9 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hj; omega
  have p0 : Program k (B j) (Out [qD j m,fun _ => false]) := by
    apply decode p
    rintro f hf
    simp only [Out,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · exact .base _ (List.mem_cons_self)
    · exact .konst false
  have p1 := programPull p0 (shift j hj9)
    (C := image (shift j hj9) (B j)) (fun f hf => Aff.base _ ⟨f,hf,rfl⟩)
  have pp : PrivateVariables.Program k (PrivateVariables.Mixed 9 (allPublic (j:=j)))
      (PrivateVariables.pair 9 (qD j m) (fun x : D j => coeff m x.val) (fun _ => false)) := by
    apply HardPair.program_bridge p1 (by
      rintro _ ⟨f,hf,rfl⟩
      exact input_shift j hj9 f hf)
    intro f hf
    simp only [PrivateVariables.pair,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨qD j m,List.mem_cons_self,?_⟩
      funext z
      exact (shifted_target j hj9 m z.1 z.2).symm
    · exact ⟨fun _ => false,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩
  obtain ⟨r,hr,_⟩ := PrivateVariables.eliminate_private_of_fullAffineSpan k 9
    (allPublic (j:=j)) (qD j m) (fun _ => false) _ (coefficient_span j hj m hm) pp
  omega

theorem pair_lower10 (j : Nat) (hj : j ∈ [1,3]) {k : Nat}
    (p : Program k (B j) (Out [qD j 123,qD j 174])) : 10 ≤ k := by
  apply cut [qD j 123,qD j 174] 9 (by decide) (by simp) ?_ p
  intro m h1 h2 n pp
  have hm : m = 1 ∨ m = 2 ∨ m = 3 := by
    change m < 4 at h2
    omega
  rcases hm with rfl | rfl | rfl
  · change Program n (B j) (Out [qD j 174]) at pp
    exact scalar_lower9 j hj 174 (by decide) pp
  · change Program n (B j) (Out [qD j 123]) at pp
    exact scalar_lower9 j hj 123 (by decide) pp
  · change Program n (B j) (Out [plus (qD j 174) (qD j 123)]) at pp
    have he : qD j 213 = plus (qD j 174) (qD j 123) := by
      funext x
      exact congrFun (q_xor 174 123) x.val
    rw [← he] at pp
    exact scalar_lower9 j hj 213 (by decide) pp

/-- The exact first-gate promise interface used by the main development.
This certifies lower10 on the representatives A00*A01 and A00*A10 only. -/
theorem pair_promise_lower10 (j : Nat) (hj : j ∈ [1,3]) {k : Nat}
    (p : Program k (image (Subtype.val : D j → X) inputs)
      (image (Subtype.val : D j → X) (outputs [123,174]))) : 10 ≤ k := by
  apply pair_lower10 j hj
  apply decode p
  intro f hf
  change f ∈ [qD j 123,qD j 174] at hf
  rcases List.mem_cons.mp hf with hf | ht
  · rw [hf]
    exact .base _ ⟨q 123, by simp [outputs,Out], rfl⟩
  · have hf := List.mem_singleton.mp ht
    rw [hf]
    exact .base _ ⟨q 174, by simp [outputs,Out], rfl⟩

#print axioms coefficient_span
#print axioms shifted_target
#print axioms scalar_lower9
#print axioms pair_promise_lower10
end BeyondStrassen.PairPromisePublicLower10
