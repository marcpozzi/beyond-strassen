import PrivateVariables
import Restriction

namespace BeyondStrassen.HardPair

open PrivateVariables

abbrev Four := Bits 4
abbrev X := Four × Four

def publicInput (f : Four → Bool) := ∃ m : Four, f = dot 4 m

def square (u : Four) : Bool := xor (u.1 && u.2.1) (u.2.2.1 && u.2.2.2.1)

def ip (z : X) := dot 4 z.1 z.2

def sq (z : X) := square z.1

def raw (f : X → Bool) := (∃ m : Four, f = fun z => dot 4 m z.1) ∨
  ∃ m : Four, f = fun z => dot 4 m z.2

theorem raw_mixed (f : X → Bool) (hf : raw f) : Mixed 4 publicInput f := by
  rcases hf with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · exact ⟨dot 4 m,zero 4,Aff.signal ⟨m,rfl⟩,by funext z; simp [mix,dot_zero]⟩
  · exact ⟨fun _ => false,m,.const false,by funext z; simp [mix]⟩

def lin (a : Bool) (m : Four) (x : Four) := xor a (dot 4 m x)

theorem aff_lin {f} (h : Aff publicInput f) : ∃ a m, f = lin a m := by
  induction h with
  | const c => exact ⟨c,zero 4,by funext z; simp [lin,dot_zero]⟩
  | signal hp =>
    obtain ⟨m,rfl⟩ := hp
    exact ⟨false,m,by funext z; simp [lin]⟩
  | add _ _ ih jh =>
    obtain ⟨a,m,rfl⟩ := ih; obtain ⟨b,t,rfl⟩ := jh
    refine ⟨xor a b,addMask 4 m t,?_⟩
    funext z
    simp only [lin,dot_add]
    generalize dot 4 m z = x; generalize dot 4 t z = y
    cases a <;> cases b <;> cases x <;> cases y <;> rfl

theorem one_coefficient {D : Type} {B : (D → Bool) → Prop} (w) {f}
    (h : Aff (fun g => B g ∨ g = w) f) :
    ∃ c p, Aff B p ∧ f = fun z => xor (p z) (c && w z) := by
  induction h with
  | const a => exact ⟨false,fun _ => a,.const a,by funext z; simp⟩
  | signal hw =>
    rcases hw with h | rfl
    · exact ⟨false,_,.signal h,by funext z; simp⟩
    · exact ⟨true,fun _ => false,.const false,by funext z; simp⟩
  | add _ _ ih jh =>
    obtain ⟨a,p,hp,rfl⟩ := ih; obtain ⟨b,q,hq,rfl⟩ := jh
    refine ⟨xor a b,fun z => xor (p z) (q z),.add hp hq,?_⟩
    funext z
    dsimp only
    cases a <;> cases b <;> cases p z <;> cases q z <;> cases w z <;> rfl

def add4 := addMask 4

theorem dot_add_right (n : Nat) (a b c : Bits n) :
    dot n a (addMask n b c) = xor (dot n a b) (dot n a c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases a with ⟨a,as⟩; rcases b with ⟨b,bs⟩; rcases c with ⟨c,cs⟩
    simp only [dot,addMask,ih]
    generalize dot n as bs = u; generalize dot n as cs = v
    cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> rfl

-- Every two masks have a common direction along which the derivative of
-- square takes two different values. This finite check covers 256 mask pairs.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem direction : ∀ m t : Four, ∃ d : Four, dot 4 m d = false ∧ dot 4 t d = false ∧
    ∃ z : Four, xor (square (add4 d z)) (square z) ≠ square d := by
  intro m t
  let vals : List Four := (List.range 16).map (fun v =>
    (v.testBit 0,v.testBit 1,v.testBit 2,v.testBit 3,()))
  have cover : ∀ p : Four, p ∈ vals := by
    rintro ⟨a,b,c,d,⟨⟩⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have check : vals.all (fun u => vals.all (fun v => vals.any (fun d =>
      !dot 4 u d && !dot 4 v d && vals.any (fun z =>
      (xor (square (add4 d z)) (square z)) != square d)))) = true := by decide
  have row := List.all_eq_true.mp (List.all_eq_true.mp check m (cover m)) t (cover t)
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp row
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at hd
  obtain ⟨⟨mu,tv⟩,hz⟩ := hd
  obtain ⟨z,_,hz⟩ := List.any_eq_true.mp hz
  refine ⟨d,mu,tv,z,?_⟩
  change ((xor (square (add4 d z)) (square z)) != square d) = true at hz
  generalize square (add4 d z) = b at hz ⊢
  generalize square z = e at hz ⊢
  generalize square d = f at hz ⊢
  revert hz
  revert b e f
  decide

theorem no_product (a b e flag : Bool) (m t s : Four) :
    square ≠ fun x => xor (lin e s x) (flag && (lin a m x && lin b t x)) := by
  intro eq
  obtain ⟨d,hm,ht,z,hz⟩ := direction m t
  have e0 := congrFun eq (zero 4)
  have ed := congrFun eq d
  have ez := congrFun eq z
  have edz := congrFun eq (add4 d z)
  change false = _ at e0
  simp only [lin,dot_zero_right,Bool.xor_false] at e0
  simp only [lin,hm,ht,Bool.xor_false] at ed
  simp only [lin] at ez
  simp only [lin,add4,dot_add_right,hm,ht,Bool.false_xor] at edz
  apply hz
  unfold add4
  rw [edz,ez,ed]
  generalize dot 4 s d = x
  generalize dot 4 s z = y
  generalize dot 4 m z = u
  generalize dot 4 t z = v
  clear eq hm ht hz ez ed edz
  revert e0
  revert a b e flag x y u v
  decide

theorem public_lower {r} (p : Program r publicInput [square]) : 2 ≤ r := by
  cases r with
  | zero =>
    cases p with
    | done dec =>
      obtain ⟨e,s,he⟩ := aff_lin (dec square (.head _))
      apply False.elim
      apply no_product false false e false (zero 4) (zero 4) s
      simpa using he
  | succ r =>
    cases r with
    | zero =>
      cases p with
      | gate ha hb p =>
        cases p with
        | done d =>
          obtain ⟨a,m,ea⟩ := aff_lin ha
          obtain ⟨b,t,eb⟩ := aff_lin hb
          obtain ⟨flag,f,hf,ef⟩ := one_coefficient _ (d square (.head _))
          obtain ⟨e,s,es⟩ := aff_lin hf
          rw [ea,eb,es] at ef
          exact False.elim (no_product a b e flag m t s ef)
    | succ q => omega

theorem aff_bridge {D : Type} {B C : (D → Bool) → Prop}
    (base : ∀ f, B f → Aff C f) {f} (hf : Restriction.Aff B f) : Aff C f := by
  induction hf with
  | base f hf => exact base f hf
  | konst b => exact .const b
  | add _ _ ih jh => exact .add ih jh

theorem program_bridge {D : Type} {B T : (D → Bool) → Prop} {k C}
    (p : Restriction.Program k B T) (base : ∀ f, B f → Aff C f)
    (outs : List (D → Bool)) (houts : ∀ f ∈ outs, T f) : Program k C outs := by
  induction p generalizing C with
  | done dec => exact .done (fun f hf => aff_bridge base (dec f (houts _ hf)))
  | gate ha hb _ ih =>
    apply Program.gate (aff_bridge base ha) (aff_bridge base hb)
    apply ih (houts := houts)
    rintro f (hf|hf)
    · exact (base f hf).weaken (fun _ i => Or.inl i)
    · exact .signal (Or.inr hf)

theorem lower {k : Nat} {B T : (X → Bool) → Prop} (p : Restriction.Program k B T)
    (inputs : ∀ f, B f → Mixed 4 publicInput f) (t1 : T ip) (t2 : T sq) : 6 ≤ k := by
  have pr : Program k (Mixed 4 publicInput) [ip,sq] := by
    apply program_bridge p (fun f hf => Aff.signal (inputs f hf))
    intro f hf
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hf
    rcases hf with rfl | rfl
    · exact t1
    · exact t2
  have eq : pair 4 (fun _ => false) (fun u : Four => u) square = [ip,sq] := by
    simp [pair,target]
    exact ⟨rfl,rfl⟩
  rw [← eq] at pr
  obtain ⟨r,hr,ph⟩ := eliminate_private k 4 publicInput _ square _ (fun t => ⟨t,rfl⟩) pr
  have hh := public_lower ph
  omega

#print axioms lower
end BeyondStrassen.HardPair
