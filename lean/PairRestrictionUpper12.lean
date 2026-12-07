import Restriction
/-! Explicit upper bound on the restriction A00=0 of q123,q174.
This makes no claim about the full unrestricted pair lower bound. -/
set_option maxHeartbeats 1000000
namespace BeyondStrassen.PairRestrictionUpper12
open Restriction
abbrev X := BitVec 17
def input (i : Nat) (x : X) : Bool := x.getLsbD i
def inputs : Family X := fun f => ∃ i, i < 17 ∧ f = input i
def g0 : Signal X := mul (plus (input 0) (plus (input 1) (plus (input 3) (input 7)))) (plus (input 14) (input 15))
def g1 : Signal X := mul (input 3) (input 13)
def g2 : Signal X := mul (input 4) (plus (input 11) (plus (input 12) (input 16)))
def g3 : Signal X := mul (input 5) (input 8)
def g4 : Signal X := mul (plus (input 0) (input 3)) (plus (input 11) (plus (input 13) (plus (input 14) (input 15))))
def g5 : Signal X := mul (plus (input 1) (input 4)) (plus (input 15) (input 16))
def g6 : Signal X := mul (plus (input 2) (input 5)) (input 9)
def g7 : Signal X := mul (plus (input 3) (plus (input 4) (input 6))) (plus (input 11) (input 12))
def g8 : Signal X := mul (plus (input 0) (plus (input 3) (plus (input 4) (input 7)))) (plus (input 11) (plus (input 12) (plus (input 14) (input 15))))
def g9 : Signal X := mul (input 2) (plus (input 8) (plus (input 9) (input 10)))
def g10 : Signal X := mul (input 6) (input 11)
def g11 : Signal X := mul (input 7) (plus (input 11) (plus (input 12) (input 14)))
def target0 : Signal X := (plus (mul (input 0) (input 11)) (plus (mul (input 1) (input 14)) (plus (mul (input 0) (input 12)) (plus (mul (input 1) (input 15)) (plus (mul (input 2) (input 8)) (plus (mul (input 3) (input 11)) (plus (mul (input 4) (input 14)) (plus (mul (input 2) (input 9)) (plus (mul (input 3) (input 12)) (plus (mul (input 4) (input 15)) (plus (mul (input 2) (input 10)) (plus (mul (input 3) (input 13)) (plus (mul (input 4) (input 16)) (plus (mul (input 5) (input 8)) (plus (mul (input 6) (input 11)) (mul (input 7) (input 14)))))))))))))))))
private theorem bx_comm (a b : Bool) : (a != b) = (b != a) := by cases a <;> cases b <;> rfl
private theorem bx_left_comm (a b c : Bool) : (a != (b != c)) = (b != (a != c)) := by cases a <;> cases b <;> cases c <;> rfl
theorem identity0 : target0 = (plus g0 (plus g1 (plus g2 (plus g3 (plus g8 (plus g9 (plus g10 g11))))))) := by
  funext x
  simp only [target0,g0,g1,g2,g3,g8,g9,g10,g11,mul,plus]
  generalize input 0 x = b0
  generalize input 1 x = b1
  generalize input 2 x = b2
  generalize input 3 x = b3
  generalize input 4 x = b4
  generalize input 5 x = b5
  generalize input 6 x = b6
  generalize input 7 x = b7
  generalize input 8 x = b8
  generalize input 9 x = b9
  generalize input 10 x = b10
  generalize input 11 x = b11
  generalize input 12 x = b12
  generalize input 13 x = b13
  generalize input 14 x = b14
  generalize input 15 x = b15
  generalize input 16 x = b16
  simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  simp only [Bool.xor]
  simp only [Bool.bne_assoc, bx_comm, bx_left_comm, Bool.bne_self_left, Bool.false_bne, bne_self_eq_false]
def target1 : Signal X := (plus (mul (input 0) (input 12)) (plus (mul (input 1) (input 15)) (plus (mul (input 0) (input 13)) (plus (mul (input 1) (input 16)) (plus (mul (input 2) (input 8)) (plus (mul (input 3) (input 11)) (plus (mul (input 4) (input 14)) (plus (mul (input 2) (input 10)) (plus (mul (input 3) (input 13)) (plus (mul (input 4) (input 16)) (plus (mul (input 5) (input 9)) (plus (mul (input 6) (input 12)) (mul (input 7) (input 15))))))))))))))
theorem identity1 : target1 = (plus g4 (plus g5 (plus g6 (plus g7 (plus g8 (plus g9 (plus g10 g11))))))) := by
  funext x
  simp only [target1,g4,g5,g6,g7,g8,g9,g10,g11,mul,plus]
  generalize input 0 x = b0
  generalize input 1 x = b1
  generalize input 2 x = b2
  generalize input 3 x = b3
  generalize input 4 x = b4
  generalize input 5 x = b5
  generalize input 6 x = b6
  generalize input 7 x = b7
  generalize input 8 x = b8
  generalize input 9 x = b9
  generalize input 10 x = b10
  generalize input 11 x = b11
  generalize input 12 x = b12
  generalize input 13 x = b13
  generalize input 14 x = b14
  generalize input 15 x = b15
  generalize input 16 x = b16
  simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  simp only [Bool.xor]
  simp only [Bool.bne_assoc, bx_comm, bx_left_comm, Bool.bne_self_left]


private theorem aff_input (i : Nat) (hi : i < 17) : Aff inputs (input i) :=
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
def gates : List (Signal X × Signal X) := [((plus (input 0) (plus (input 1) (plus (input 3) (input 7)))),(plus (input 14) (input 15))),((input 3),(input 13)),((input 4),(plus (input 11) (plus (input 12) (input 16)))),((input 5),(input 8)),((plus (input 0) (input 3)),(plus (input 11) (plus (input 13) (plus (input 14) (input 15))))),((plus (input 1) (input 4)),(plus (input 15) (input 16))),((plus (input 2) (input 5)),(input 9)),((plus (input 3) (plus (input 4) (input 6))),(plus (input 11) (input 12))),((plus (input 0) (plus (input 3) (plus (input 4) (input 7)))),(plus (input 11) (plus (input 12) (plus (input 14) (input 15))))),((input 2),(plus (input 8) (plus (input 9) (input 10)))),((input 6),(input 11)),((input 7),(plus (input 11) (plus (input 12) (input 14))))]
theorem upper12 : Program 12 inputs (fun f => f = target0 ∨ f = target1) := by
  have p : Program 12 inputs (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) := by
    apply addGates gates
    intro g hg
    simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(.add (aff_input 0 (by decide)) (.add (aff_input 1 (by decide)) (.add (aff_input 3 (by decide)) (aff_input 7 (by decide))))),(.add (aff_input 14 (by decide)) (aff_input 15 (by decide)))⟩
    · exact ⟨(aff_input 3 (by decide)),(aff_input 13 (by decide))⟩
    · exact ⟨(aff_input 4 (by decide)),(.add (aff_input 11 (by decide)) (.add (aff_input 12 (by decide)) (aff_input 16 (by decide))))⟩
    · exact ⟨(aff_input 5 (by decide)),(aff_input 8 (by decide))⟩
    · exact ⟨(.add (aff_input 0 (by decide)) (aff_input 3 (by decide))),(.add (aff_input 11 (by decide)) (.add (aff_input 13 (by decide)) (.add (aff_input 14 (by decide)) (aff_input 15 (by decide)))))⟩
    · exact ⟨(.add (aff_input 1 (by decide)) (aff_input 4 (by decide))),(.add (aff_input 15 (by decide)) (aff_input 16 (by decide)))⟩
    · exact ⟨(.add (aff_input 2 (by decide)) (aff_input 5 (by decide))),(aff_input 9 (by decide))⟩
    · exact ⟨(.add (aff_input 3 (by decide)) (.add (aff_input 4 (by decide)) (aff_input 6 (by decide)))),(.add (aff_input 11 (by decide)) (aff_input 12 (by decide)))⟩
    · exact ⟨(.add (aff_input 0 (by decide)) (.add (aff_input 3 (by decide)) (.add (aff_input 4 (by decide)) (aff_input 7 (by decide))))),(.add (aff_input 11 (by decide)) (.add (aff_input 12 (by decide)) (.add (aff_input 14 (by decide)) (aff_input 15 (by decide)))))⟩
    · exact ⟨(aff_input 2 (by decide)),(.add (aff_input 8 (by decide)) (.add (aff_input 9 (by decide)) (aff_input 10 (by decide))))⟩
    · exact ⟨(aff_input 6 (by decide)),(aff_input 11 (by decide))⟩
    · exact ⟨(aff_input 7 (by decide)),(.add (aff_input 11 (by decide)) (.add (aff_input 12 (by decide)) (aff_input 14 (by decide))))⟩
  apply decode p
  have h0 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g0 := .base _ (Or.inr ⟨((plus (input 0) (plus (input 1) (plus (input 3) (input 7)))),(plus (input 14) (input 15))),by simp [gates],rfl⟩)
  have h1 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g1 := .base _ (Or.inr ⟨((input 3),(input 13)),by simp [gates],rfl⟩)
  have h2 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g2 := .base _ (Or.inr ⟨((input 4),(plus (input 11) (plus (input 12) (input 16)))),by simp [gates],rfl⟩)
  have h3 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g3 := .base _ (Or.inr ⟨((input 5),(input 8)),by simp [gates],rfl⟩)
  have h4 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g4 := .base _ (Or.inr ⟨((plus (input 0) (input 3)),(plus (input 11) (plus (input 13) (plus (input 14) (input 15))))),by simp [gates],rfl⟩)
  have h5 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g5 := .base _ (Or.inr ⟨((plus (input 1) (input 4)),(plus (input 15) (input 16))),by simp [gates],rfl⟩)
  have h6 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g6 := .base _ (Or.inr ⟨((plus (input 2) (input 5)),(input 9)),by simp [gates],rfl⟩)
  have h7 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g7 := .base _ (Or.inr ⟨((plus (input 3) (plus (input 4) (input 6))),(plus (input 11) (input 12))),by simp [gates],rfl⟩)
  have h8 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g8 := .base _ (Or.inr ⟨((plus (input 0) (plus (input 3) (plus (input 4) (input 7)))),(plus (input 11) (plus (input 12) (plus (input 14) (input 15))))),by simp [gates],rfl⟩)
  have h9 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g9 := .base _ (Or.inr ⟨((input 2),(plus (input 8) (plus (input 9) (input 10)))),by simp [gates],rfl⟩)
  have h10 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g10 := .base _ (Or.inr ⟨((input 6),(input 11)),by simp [gates],rfl⟩)
  have h11 : Aff (fun f => inputs f ∨ ∃ g ∈ gates, f = mul g.1 g.2) g11 := .base _ (Or.inr ⟨((input 7),(plus (input 11) (plus (input 12) (input 14)))),by simp [gates],rfl⟩)
  rintro f (rfl | rfl)
  · rw [identity0]
    exact (.add h0 (.add h1 (.add h2 (.add h3 (.add h8 (.add h9 (.add h10 h11)))))))
  · rw [identity1]
    exact (.add h4 (.add h5 (.add h6 (.add h7 (.add h8 (.add h9 (.add h10 h11)))))))

#print axioms upper12
end BeyondStrassen.PairRestrictionUpper12
