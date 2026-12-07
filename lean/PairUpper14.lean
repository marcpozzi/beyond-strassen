import Restriction
import ThreeByThreeLowerModel
import QuadraticPairLower14
/-! Explicit 14-gate upper bound for the full pair q123,q174.
This makes no claim about the full unrestricted pair lower bound. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace BeyondStrassen.PairUpper14
open Restriction
abbrev X := BitVec 18
def input (i : Nat) (x : X) : Bool := x.getLsbD i
def inputs : Family X := fun f => ∃ i, i < 18 ∧ f = input i
def g0 : Signal X := mul (plus (input 1) (plus (input 2) (plus (input 4) (input 8)))) (plus (input 15) (input 16))
def g1 : Signal X := mul (input 4) (input 14)
def g2 : Signal X := mul (input 5) (plus (input 12) (plus (input 13) (input 17)))
def g3 : Signal X := mul (input 6) (input 9)
def g4 : Signal X := mul (plus (input 1) (input 4)) (plus (input 12) (plus (input 14) (plus (input 15) (input 16))))
def g5 : Signal X := mul (plus (input 2) (input 5)) (plus (input 16) (input 17))
def g6 : Signal X := mul (plus (input 3) (input 6)) (input 10)
def g7 : Signal X := mul (plus (input 4) (plus (input 5) (input 7))) (plus (input 12) (input 13))
def g8 : Signal X := mul (plus (input 1) (plus (input 4) (plus (input 5) (input 8)))) (plus (input 12) (plus (input 13) (plus (input 15) (input 16))))
def g9 : Signal X := mul (input 3) (plus (input 9) (plus (input 10) (input 11)))
def g10 : Signal X := mul (input 7) (input 12)
def g11 : Signal X := mul (input 8) (plus (input 12) (plus (input 13) (input 15)))
def g12 : Signal X := mul (input 0) (plus (input 9) (input 10))
def g13 : Signal X := mul (input 0) (plus (input 10) (input 11))
def target0 : Signal X := (plus (mul (input 0) (input 9)) (plus (mul (input 1) (input 12)) (plus (mul (input 2) (input 15)) (plus (mul (input 0) (input 10)) (plus (mul (input 1) (input 13)) (plus (mul (input 2) (input 16)) (plus (mul (input 3) (input 9)) (plus (mul (input 4) (input 12)) (plus (mul (input 5) (input 15)) (plus (mul (input 3) (input 10)) (plus (mul (input 4) (input 13)) (plus (mul (input 5) (input 16)) (plus (mul (input 3) (input 11)) (plus (mul (input 4) (input 14)) (plus (mul (input 5) (input 17)) (plus (mul (input 6) (input 9)) (plus (mul (input 7) (input 12)) (mul (input 8) (input 15)))))))))))))))))))
private theorem bx_comm (a b : Bool) : (a != b) = (b != a) := by cases a <;> cases b <;> rfl
private theorem bx_left_comm (a b c : Bool) : (a != (b != c)) = (b != (a != c)) := by cases a <;> cases b <;> cases c <;> rfl
local instance : Std.Associative (fun a b : Bool => a != b) := ⟨Bool.bne_assoc⟩
local instance : Std.Commutative (fun a b : Bool => a != b) := ⟨bx_comm⟩
theorem identity0 : target0 = (plus g0 (plus g1 (plus g2 (plus g3 (plus g8 (plus g9 (plus g10 (plus g11 g12)))))))) := by
  have h : (plus g0 (plus g1 (plus g2 (plus g3 (plus g8 (plus g9 (plus g10 (plus g11 g12)))))))) = (plus target0 (plus (plus (mul (input 1) (input 15)) (mul (input 1) (input 15))) (plus (plus (mul (input 1) (input 16)) (mul (input 1) (input 16))) (plus (plus (mul (input 4) (input 15)) (mul (input 4) (input 15))) (plus (plus (mul (input 4) (input 16)) (mul (input 4) (input 16))) (plus (plus (mul (input 8) (input 15)) (mul (input 8) (input 15))) (plus (plus (mul (input 8) (input 16)) (mul (input 8) (input 16))) (plus (plus (mul (input 5) (input 12)) (mul (input 5) (input 12))) (plus (plus (mul (input 5) (input 13)) (mul (input 5) (input 13))) (plus (plus (mul (input 8) (input 12)) (mul (input 8) (input 12))) (plus (mul (input 8) (input 13)) (mul (input 8) (input 13))))))))))))) := by
    funext x
    simp only [target0,g0,g1,g2,g3,g8,g9,g10,g11,g12,mul,plus,
      Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.xor]
    ac_rfl
  rw [h]
  funext x
  simp only [plus, Bool.xor_self, Bool.false_xor, Bool.xor_false]
def target1 : Signal X := (plus (mul (input 0) (input 10)) (plus (mul (input 1) (input 13)) (plus (mul (input 2) (input 16)) (plus (mul (input 0) (input 11)) (plus (mul (input 1) (input 14)) (plus (mul (input 2) (input 17)) (plus (mul (input 3) (input 9)) (plus (mul (input 4) (input 12)) (plus (mul (input 5) (input 15)) (plus (mul (input 3) (input 11)) (plus (mul (input 4) (input 14)) (plus (mul (input 5) (input 17)) (plus (mul (input 6) (input 10)) (plus (mul (input 7) (input 13)) (mul (input 8) (input 16))))))))))))))))
theorem identity1 : target1 = (plus g4 (plus g5 (plus g6 (plus g7 (plus g8 (plus g9 (plus g10 (plus g11 g13)))))))) := by
  have h : (plus g4 (plus g5 (plus g6 (plus g7 (plus g8 (plus g9 (plus g10 (plus g11 g13)))))))) = (plus target1 (plus (plus (mul (input 1) (input 12)) (mul (input 1) (input 12))) (plus (plus (mul (input 1) (input 15)) (mul (input 1) (input 15))) (plus (plus (mul (input 1) (input 16)) (mul (input 1) (input 16))) (plus (plus (mul (input 4) (input 12)) (mul (input 4) (input 12))) (plus (plus (mul (input 4) (input 15)) (mul (input 4) (input 15))) (plus (plus (mul (input 4) (input 16)) (mul (input 4) (input 16))) (plus (plus (mul (input 5) (input 16)) (mul (input 5) (input 16))) (plus (plus (mul (input 3) (input 10)) (mul (input 3) (input 10))) (plus (plus (mul (input 4) (input 13)) (mul (input 4) (input 13))) (plus (plus (mul (input 5) (input 12)) (mul (input 5) (input 12))) (plus (plus (mul (input 5) (input 13)) (mul (input 5) (input 13))) (plus (plus (mul (input 7) (input 12)) (mul (input 7) (input 12))) (plus (plus (mul (input 8) (input 12)) (mul (input 8) (input 12))) (plus (plus (mul (input 8) (input 13)) (mul (input 8) (input 13))) (plus (mul (input 8) (input 15)) (mul (input 8) (input 15)))))))))))))))))) := by
    funext x
    simp only [target1,g4,g5,g6,g7,g8,g9,g10,g11,g13,mul,plus,
      Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.xor]
    ac_rfl
  rw [h]
  funext x
  simp only [plus, Bool.xor_self, Bool.false_xor, Bool.xor_false]


private theorem aff_input (i : Nat) (hi : i < 18) : Aff inputs (input i) :=
  .base _ ⟨i,hi,rfl⟩
private theorem addGates {Y : Type} {B : Family Y} (gs : List (Signal Y × Signal Y))
    (hok : ∀ g ∈ gs, Aff B g.1 ∧ Aff B g.2) :
    Program gs.length B (fun f => B f ∨ ∃ g ∈ gs, f = mul g.1 g.2) := by
  induction gs generalizing B with
  | nil => exact .done (by rintro f (hf | ⟨g,hg,_⟩); exact .base _ hf; cases hg)
  | cons g gs ih =>
    obtain ⟨hu,hv⟩ := hok g (.head _)
    apply Program.gate hu hv
    have pr := ih (B := addWire B (mul g.1 g.2))
      (fun t ht => ⟨weaken (hok t (.tail _ ht)).1, weaken (hok t (.tail _ ht)).2⟩)
    apply decode pr
    rintro f (hf | ⟨t,ht,rfl⟩)
    · exact .base _ (Or.inl (Or.inl hf))
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact .base _ (Or.inl (Or.inr rfl))
      · exact .base _ (Or.inr ⟨t,ht,rfl⟩)
def gates : List (Signal X × Signal X) := [((plus (input 1) (plus (input 2) (plus (input 4) (input 8)))),(plus (input 15) (input 16))),((input 4),(input 14)),((input 5),(plus (input 12) (plus (input 13) (input 17)))),((input 6),(input 9)),((plus (input 1) (input 4)),(plus (input 12) (plus (input 14) (plus (input 15) (input 16))))),((plus (input 2) (input 5)),(plus (input 16) (input 17))),((plus (input 3) (input 6)),(input 10)),((plus (input 4) (plus (input 5) (input 7))),(plus (input 12) (input 13))),((plus (input 1) (plus (input 4) (plus (input 5) (input 8)))),(plus (input 12) (plus (input 13) (plus (input 15) (input 16))))),((input 3),(plus (input 9) (plus (input 10) (input 11)))),((input 7),(input 12)),((input 8),(plus (input 12) (plus (input 13) (input 15)))),((input 0),(plus (input 9) (input 10))),((input 0),(plus (input 10) (input 11)))]
theorem upper14 : Program 14 inputs (fun f => f = target0 ∨ f = target1) := by
  have p : Program 14 inputs (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) := by
    apply addGates gates
    intro g hg
    simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(.add (aff_input 1 (by decide)) (.add (aff_input 2 (by decide)) (.add (aff_input 4 (by decide)) (aff_input 8 (by decide))))),(.add (aff_input 15 (by decide)) (aff_input 16 (by decide)))⟩
    · exact ⟨(aff_input 4 (by decide)),(aff_input 14 (by decide))⟩
    · exact ⟨(aff_input 5 (by decide)),(.add (aff_input 12 (by decide)) (.add (aff_input 13 (by decide)) (aff_input 17 (by decide))))⟩
    · exact ⟨(aff_input 6 (by decide)),(aff_input 9 (by decide))⟩
    · exact ⟨(.add (aff_input 1 (by decide)) (aff_input 4 (by decide))),(.add (aff_input 12 (by decide)) (.add (aff_input 14 (by decide)) (.add (aff_input 15 (by decide)) (aff_input 16 (by decide)))))⟩
    · exact ⟨(.add (aff_input 2 (by decide)) (aff_input 5 (by decide))),(.add (aff_input 16 (by decide)) (aff_input 17 (by decide)))⟩
    · exact ⟨(.add (aff_input 3 (by decide)) (aff_input 6 (by decide))),(aff_input 10 (by decide))⟩
    · exact ⟨(.add (aff_input 4 (by decide)) (.add (aff_input 5 (by decide)) (aff_input 7 (by decide)))),(.add (aff_input 12 (by decide)) (aff_input 13 (by decide)))⟩
    · exact ⟨(.add (aff_input 1 (by decide)) (.add (aff_input 4 (by decide)) (.add (aff_input 5 (by decide)) (aff_input 8 (by decide))))),(.add (aff_input 12 (by decide)) (.add (aff_input 13 (by decide)) (.add (aff_input 15 (by decide)) (aff_input 16 (by decide)))))⟩
    · exact ⟨(aff_input 3 (by decide)),(.add (aff_input 9 (by decide)) (.add (aff_input 10 (by decide)) (aff_input 11 (by decide))))⟩
    · exact ⟨(aff_input 7 (by decide)),(aff_input 12 (by decide))⟩
    · exact ⟨(aff_input 8 (by decide)),(.add (aff_input 12 (by decide)) (.add (aff_input 13 (by decide)) (aff_input 15 (by decide))))⟩
    · exact ⟨(aff_input 0 (by decide)),(.add (aff_input 9 (by decide)) (aff_input 10 (by decide)))⟩
    · exact ⟨(aff_input 0 (by decide)),(.add (aff_input 10 (by decide)) (aff_input 11 (by decide)))⟩
  apply decode p
  have h0 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g0 := .base _ (Or.inr ⟨((plus (input 1) (plus (input 2) (plus (input 4) (input 8)))),(plus (input 15) (input 16))),by simp [gates],rfl⟩)
  have h1 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g1 := .base _ (Or.inr ⟨((input 4),(input 14)),by simp [gates],rfl⟩)
  have h2 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g2 := .base _ (Or.inr ⟨((input 5),(plus (input 12) (plus (input 13) (input 17)))),by simp [gates],rfl⟩)
  have h3 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g3 := .base _ (Or.inr ⟨((input 6),(input 9)),by simp [gates],rfl⟩)
  have h4 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g4 := .base _ (Or.inr ⟨((plus (input 1) (input 4)),(plus (input 12) (plus (input 14) (plus (input 15) (input 16))))),by simp [gates],rfl⟩)
  have h5 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g5 := .base _ (Or.inr ⟨((plus (input 2) (input 5)),(plus (input 16) (input 17))),by simp [gates],rfl⟩)
  have h6 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g6 := .base _ (Or.inr ⟨((plus (input 3) (input 6)),(input 10)),by simp [gates],rfl⟩)
  have h7 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g7 := .base _ (Or.inr ⟨((plus (input 4) (plus (input 5) (input 7))),(plus (input 12) (input 13))),by simp [gates],rfl⟩)
  have h8 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g8 := .base _ (Or.inr ⟨((plus (input 1) (plus (input 4) (plus (input 5) (input 8)))),(plus (input 12) (plus (input 13) (plus (input 15) (input 16))))),by simp [gates],rfl⟩)
  have h9 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g9 := .base _ (Or.inr ⟨((input 3),(plus (input 9) (plus (input 10) (input 11)))),by simp [gates],rfl⟩)
  have h10 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g10 := .base _ (Or.inr ⟨((input 7),(input 12)),by simp [gates],rfl⟩)
  have h11 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g11 := .base _ (Or.inr ⟨((input 8),(plus (input 12) (plus (input 13) (input 15)))),by simp [gates],rfl⟩)
  have h12 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g12 := .base _ (Or.inr ⟨((input 0),(plus (input 9) (input 10))),by simp [gates],rfl⟩)
  have h13 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g13 := .base _ (Or.inr ⟨((input 0),(plus (input 10) (input 11))),by simp [gates],rfl⟩)
  rintro f (rfl | rfl)
  · rw [identity0]
    exact (.add h0 (.add h1 (.add h2 (.add h3 (.add h8 (.add h9 (.add h10 (.add h11 h12))))))))
  · rw [identity1]
    exact (.add h4 (.add h5 (.add h6 (.add h7 (.add h8 (.add h9 (.add h10 (.add h11 h13))))))))

theorem target0_model : target0 = ThreeByThreeLower.q 123 := by
  funext x
  simp only [target0,ThreeByThreeLower.q,ThreeByThreeLower.qAux,ThreeByThreeLower.port,mul,plus,input,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,(show (123 : BitVec 9).getLsbD 0 = true from by decide),(show (123 : BitVec 9).getLsbD 1 = true from by decide),(show (123 : BitVec 9).getLsbD 2 = false from by decide),(show (123 : BitVec 9).getLsbD 3 = true from by decide),(show (123 : BitVec 9).getLsbD 4 = true from by decide),(show (123 : BitVec 9).getLsbD 5 = true from by decide),(show (123 : BitVec 9).getLsbD 6 = true from by decide),(show (123 : BitVec 9).getLsbD 7 = false from by decide),(show (123 : BitVec 9).getLsbD 8 = false from by decide),Bool.false_and,Bool.true_and,Bool.false_xor,Bool.xor_false]
  generalize x.getLsbD 0 = b0
  generalize x.getLsbD 1 = b1
  generalize x.getLsbD 2 = b2
  generalize x.getLsbD 3 = b3
  generalize x.getLsbD 4 = b4
  generalize x.getLsbD 5 = b5
  generalize x.getLsbD 6 = b6
  generalize x.getLsbD 7 = b7
  generalize x.getLsbD 8 = b8
  generalize x.getLsbD 9 = b9
  generalize x.getLsbD 10 = b10
  generalize x.getLsbD 11 = b11
  generalize x.getLsbD 12 = b12
  generalize x.getLsbD 13 = b13
  generalize x.getLsbD 14 = b14
  generalize x.getLsbD 15 = b15
  generalize x.getLsbD 16 = b16
  generalize x.getLsbD 17 = b17
  simp only [Bool.xor, Bool.bne_assoc, bx_comm, bx_left_comm]
theorem target1_model : target1 = ThreeByThreeLower.q 174 := by
  funext x
  simp only [target1,ThreeByThreeLower.q,ThreeByThreeLower.qAux,ThreeByThreeLower.port,mul,plus,input,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,(show (174 : BitVec 9).getLsbD 0 = false from by decide),(show (174 : BitVec 9).getLsbD 1 = true from by decide),(show (174 : BitVec 9).getLsbD 2 = true from by decide),(show (174 : BitVec 9).getLsbD 3 = true from by decide),(show (174 : BitVec 9).getLsbD 4 = false from by decide),(show (174 : BitVec 9).getLsbD 5 = true from by decide),(show (174 : BitVec 9).getLsbD 6 = false from by decide),(show (174 : BitVec 9).getLsbD 7 = true from by decide),(show (174 : BitVec 9).getLsbD 8 = false from by decide),Bool.false_and,Bool.true_and,Bool.false_xor,Bool.xor_false]
  generalize x.getLsbD 0 = b0
  generalize x.getLsbD 1 = b1
  generalize x.getLsbD 2 = b2
  generalize x.getLsbD 3 = b3
  generalize x.getLsbD 4 = b4
  generalize x.getLsbD 5 = b5
  generalize x.getLsbD 6 = b6
  generalize x.getLsbD 7 = b7
  generalize x.getLsbD 8 = b8
  generalize x.getLsbD 9 = b9
  generalize x.getLsbD 10 = b10
  generalize x.getLsbD 11 = b11
  generalize x.getLsbD 12 = b12
  generalize x.getLsbD 13 = b13
  generalize x.getLsbD 14 = b14
  generalize x.getLsbD 15 = b15
  generalize x.getLsbD 16 = b16
  generalize x.getLsbD 17 = b17
  simp only [Bool.xor, Bool.bne_assoc, bx_comm, bx_left_comm]
theorem model_upper14 : Program 14 ThreeByThreeLower.inputs
    (ThreeByThreeLower.outputs [123,174]) := by
  have p := upper14
  change Program 14 ThreeByThreeLower.inputs (fun f => f = target0 ∨ f = target1) at p
  apply decode p
  intro f hf
  change f ∈ [ThreeByThreeLower.q 123,ThreeByThreeLower.q 174] at hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · rw [← target0_model]; exact .base _ (Or.inl rfl)
  · rw [← target1_model]; exact .base _ (Or.inr rfl)

open QuadraticPairCounting
def sharedGates : List (SharedGate X) := [
  ⟨(plus (input 1) (plus (input 2) (plus (input 4) (input 8)))),(plus (input 15) (input 16)),true,false⟩,
  ⟨(input 4),(input 14),true,false⟩,
  ⟨(input 5),(plus (input 12) (plus (input 13) (input 17))),true,false⟩,
  ⟨(input 6),(input 9),true,false⟩,
  ⟨(plus (input 1) (input 4)),(plus (input 12) (plus (input 14) (plus (input 15) (input 16)))),false,true⟩,
  ⟨(plus (input 2) (input 5)),(plus (input 16) (input 17)),false,true⟩,
  ⟨(plus (input 3) (input 6)),(input 10),false,true⟩,
  ⟨(plus (input 4) (plus (input 5) (input 7))),(plus (input 12) (input 13)),false,true⟩,
  ⟨(plus (input 1) (plus (input 4) (plus (input 5) (input 8)))),(plus (input 12) (plus (input 13) (plus (input 15) (input 16)))),true,true⟩,
  ⟨(input 3),(plus (input 9) (plus (input 10) (input 11))),true,true⟩,
  ⟨(input 7),(input 12),true,true⟩,
  ⟨(input 8),(plus (input 12) (plus (input 13) (input 15))),true,true⟩,
  ⟨(input 0),(plus (input 9) (input 10)),true,false⟩,
  ⟨(input 0),(plus (input 10) (input 11)),false,true⟩]

theorem depthOne14 : DepthOne 14 inputs target0 target1 := by
  refine ⟨sharedGates,(fun _ => false),(fun _ => false),rfl,.konst false,.konst false,?_,?_,?_⟩
  · intro a ha
    simp only [sharedGates,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(.add (aff_input 1 (by decide)) (.add (aff_input 2 (by decide)) (.add (aff_input 4 (by decide)) (aff_input 8 (by decide))))),(.add (aff_input 15 (by decide)) (aff_input 16 (by decide)))⟩
    · exact ⟨(aff_input 4 (by decide)),(aff_input 14 (by decide))⟩
    · exact ⟨(aff_input 5 (by decide)),(.add (aff_input 12 (by decide)) (.add (aff_input 13 (by decide)) (aff_input 17 (by decide))))⟩
    · exact ⟨(aff_input 6 (by decide)),(aff_input 9 (by decide))⟩
    · exact ⟨(.add (aff_input 1 (by decide)) (aff_input 4 (by decide))),(.add (aff_input 12 (by decide)) (.add (aff_input 14 (by decide)) (.add (aff_input 15 (by decide)) (aff_input 16 (by decide)))))⟩
    · exact ⟨(.add (aff_input 2 (by decide)) (aff_input 5 (by decide))),(.add (aff_input 16 (by decide)) (aff_input 17 (by decide)))⟩
    · exact ⟨(.add (aff_input 3 (by decide)) (aff_input 6 (by decide))),(aff_input 10 (by decide))⟩
    · exact ⟨(.add (aff_input 4 (by decide)) (.add (aff_input 5 (by decide)) (aff_input 7 (by decide)))),(.add (aff_input 12 (by decide)) (aff_input 13 (by decide)))⟩
    · exact ⟨(.add (aff_input 1 (by decide)) (.add (aff_input 4 (by decide)) (.add (aff_input 5 (by decide)) (aff_input 8 (by decide))))),(.add (aff_input 12 (by decide)) (.add (aff_input 13 (by decide)) (.add (aff_input 15 (by decide)) (aff_input 16 (by decide)))))⟩
    · exact ⟨(aff_input 3 (by decide)),(.add (aff_input 9 (by decide)) (.add (aff_input 10 (by decide)) (aff_input 11 (by decide))))⟩
    · exact ⟨(aff_input 7 (by decide)),(aff_input 12 (by decide))⟩
    · exact ⟨(aff_input 8 (by decide)),(.add (aff_input 12 (by decide)) (.add (aff_input 13 (by decide)) (aff_input 15 (by decide))))⟩
    · exact ⟨(aff_input 0 (by decide)),(.add (aff_input 9 (by decide)) (aff_input 10 (by decide)))⟩
    · exact ⟨(aff_input 0 (by decide)),(.add (aff_input 10 (by decide)) (aff_input 11 (by decide)))⟩

  · rw [identity0]
    funext x
    simp only [sharedGates,readout,Bool.false_eq_true,↓reduceIte,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,plus,mul,Bool.false_xor,Bool.xor]
    ac_rfl
  · rw [identity1]
    funext x
    simp only [sharedGates,readout,Bool.false_eq_true,↓reduceIte,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,plus,mul,Bool.false_xor,Bool.xor]
    ac_rfl

theorem model_depthOne14 : DepthOne 14 ThreeByThreeLower.inputs
    (ThreeByThreeLower.q 123) (ThreeByThreeLower.q 174) := by
  rw [← target0_model, ← target1_model]
  exact depthOne14

theorem depthOne_exact14 : DepthOne 14 ThreeByThreeLower.inputs
    (ThreeByThreeLower.q 123) (ThreeByThreeLower.q 174) ∧
    ∀ k, DepthOne k ThreeByThreeLower.inputs
      (ThreeByThreeLower.q 123) (ThreeByThreeLower.q 174) → 14 ≤ k :=
  ⟨model_depthOne14, fun _ h => ThreeByThreeLower.pair_depthOne_lower14 h⟩
#print axioms model_depthOne14
#print axioms depthOne_exact14

#print axioms model_upper14
#print axioms upper14
end BeyondStrassen.PairUpper14
