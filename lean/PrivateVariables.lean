import Std

/-! Private-variable elimination for a Boolean circuit.

`Bits n` represents the surviving private variables. A pivot is distinguished
by putting it first. The pivot substitution kills any AND reading this operand,
even when the public offset is an arbitrary nonlinear function. The target
after substitution retains a surjective family of private coefficient vectors.

The main theorem eliminate_private inducts on the unrestricted program. Each
gate with public operands is retained. A gate reading a private variable is
removed after pivoting its operand; the surviving private coefficients remain
surjective. At termination all private variables have been eliminated.
-/
namespace PrivateVariables

@[reducible] def Bits : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Bits n

def dot : (n : Nat) → Bits n → Bits n → Bool
  | 0, _, _ => false
  | n + 1, (c, cs), (v, vs) => xor (c && v) (dot n cs vs)

def update : (n : Nat) → Bool → Bits n → Bits n → Bits n
  | 0, _, _, _ => ()
  | n + 1, p, (m, ms), (c, cs) => (xor c (p && m), update n p ms cs)

theorem dot_update (n : Nat) (p : Bool) (m c v : Bits n) :
    dot n (update n p m c) v = xor (dot n c v) (p && dot n m v) := by
  induction n with
  | zero => simp [dot, Bool.and_false]
  | succ n ih =>
    rcases m with ⟨m, ms⟩
    rcases c with ⟨c, cs⟩
    rcases v with ⟨v, vs⟩
    simp only [update, dot, ih]
    generalize dot n cs vs = t
    generalize dot n ms vs = s
    cases p <;> cases m <;> cases c <;> cases v <;> cases t <;> cases s <;> decide

theorem update_false (n : Nat) (m c : Bits n) : update n false m c = c := by
  induction n with
  | zero => cases c; rfl
  | succ n ih =>
    rcases m with ⟨m, ms⟩
    rcases c with ⟨c, cs⟩
    simp [update, ih] <;> rfl

def target {U : Type} (n : Nat) (offset : U → Bool) (coeff : U → Bits n)
    (u : U) (v : Bits n) := xor (offset u) (dot n (coeff u) v)

def sectionAt {U : Type} (n : Nat) (offset : U → Bool) (mask : Bits n)
    (p : U × Bits n) : U × Bits (n+1) :=
  (p.1, (xor (offset p.1) (dot n mask p.2), p.2))

def pivotOperand {U : Type} (n : Nat) (offset : U → Bool) (mask : Bits n)
    (p : U × Bits (n+1)) : Bool :=
  xor p.2.1 (xor (offset p.1) (dot n mask p.2.2))

theorem gate_vanishes {U : Type} (n : Nat) (offset : U → Bool) (m : Bits n)
    (right : U × Bits (n+1) → Bool) (p : U × Bits n) :
    (pivotOperand n offset m (sectionAt n offset m p) &&
      right (sectionAt n offset m p)) = false := by
  simp [pivotOperand, sectionAt]

theorem preserve_public {U : Type} (n : Nat) (offset : U → Bool) (m : Bits n)
    (h : U → Bool) (p : U × Bits n) :
    h (sectionAt n offset m p).1 = h p.1 := rfl

theorem reduced_target {U : Type} (n : Nat) (offset b : U → Bool)
    (c : U → Bits (n+1)) (m : Bits n) (p : U × Bits n) :
    target (n+1) b c p.1 (sectionAt n offset m p).2 =
      target n (fun u => xor (b u) ((c u).1 && offset u))
        (fun u => update n (c u).1 m (c u).2) p.1 p.2 := by
  simp only [target, sectionAt, dot_update]
  rw [show dot (n+1) (c p.1) (xor (offset p.1) (dot n m p.2), p.2) =
    xor ((c p.1).1 && xor (offset p.1) (dot n m p.2)) (dot n (c p.1).2 p.2) by
      cases c p.1; rfl]
  generalize b p.1 = a
  generalize (c p.1).1 = t
  generalize offset p.1 = s
  generalize dot n m p.2 = x
  generalize dot n (c p.1).2 p.2 = y
  cases a <;> cases t <;> cases s <;> cases x <;> cases y <;> decide

theorem reduced_surjective {U : Type} (n : Nat) (c : U → Bits (n+1)) (m : Bits n)
    (surj : ∀ t, ∃ u, c u = t) :
    ∀ t : Bits n, ∃ u, update n (c u).1 m (c u).2 = t := by
  intro t
  obtain ⟨u, hu⟩ := surj (false, t)
  exact ⟨u, by rw [hu]; exact update_false n m t⟩

/-- Affine combinations of the currently available Boolean signals. -/
inductive Aff {D : Type} (B : (D → Bool) → Prop) : (D → Bool) → Prop where
  | const (c : Bool) : Aff B (fun _ => c)
  | signal {f} : B f → Aff B f
  | add {f g} : Aff B f → Aff B g → Aff B (fun d => xor (f d) (g d))

/-- A suffix computing each requested output over a given signal set. -/
inductive Program {D : Type} : Nat → ((D → Bool) → Prop) → List (D → Bool) → Prop where
  | done {B outs} : (∀ f ∈ outs, Aff B f) → Program 0 B outs
  | gate {k B outs f g} : Aff B f → Aff B g →
      Program k (fun h => B h ∨ h = fun d => f d && g d) outs →
      Program (k+1) B outs

def pull {D E : Type} (s : E → D) (f : D → Bool) : E → Bool := fun e => f (s e)

theorem Aff.transport {D E : Type} {s : E → D} {B : (D → Bool) → Prop}
    {C : (E → Bool) → Prop} (move : ∀ f, B f → Aff C (pull s f))
    {f} (h : Aff B f) : Aff C (pull s f) := by
  induction h with
  | const c => exact Aff.const c
  | signal hf => exact move _ hf
  | add _ _ hf hg => exact Aff.add hf hg

theorem Aff.weaken {D : Type} {B C : (D → Bool) → Prop}
    (inc : ∀ f, B f → C f) {f} (h : Aff B f) : Aff C f := by
  induction h with
  | const c => exact .const c
  | signal hf => exact .signal (inc _ hf)
  | add _ _ hf hg => exact .add hf hg

theorem Program.transport {D E : Type} {s : E → D} {B : (D → Bool) → Prop}
    {k outs} (h : Program k B outs) {C : (E → Bool) → Prop}
    (move : ∀ f, B f → Aff C (pull s f)) :
    Program k C (outs.map (pull s)) := by
  induction h generalizing C with
  | done h =>
    apply Program.done
    intro g hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    exact (h f hf).transport move
  | gate hf hg _ ih =>
    apply Program.gate (hf.transport move) (hg.transport move)
    apply ih
    intro j hj
    rcases hj with hj | rfl
    · exact (move j hj).weaken (fun _ e => Or.inl e)
    · exact Aff.signal (Or.inr rfl)

theorem delete_pivot_gate {U : Type} (n : Nat) (offset : U → Bool) (m : Bits n)
    (r : U × Bits (n+1) → Bool) (k : Nat) (outs : List (U × Bits (n+1) → Bool))
    (B : (U × Bits (n+1) → Bool) → Prop) (C : (U × Bits n → Bool) → Prop)
    (move : ∀ f, B f → Aff C (pull (sectionAt n offset m) f))
    (suffix : Program k (fun h => B h ∨ h = fun p => pivotOperand n offset m p && r p)
                       outs) :
    Program k C (outs.map (pull (sectionAt n offset m))) := by
  apply suffix.transport
  intro f hf
  rcases hf with hf | rfl
  · exact move f hf
  · have heq : pull (sectionAt n offset m) (fun p => pivotOperand n offset m p && r p)
          = fun _ => false := funext (gate_vanishes n offset m r)
    rw [heq]
    exact Aff.const false

def zero : (n : Nat) → Bits n
  | 0 => ()
  | n+1 => (false,zero n)

theorem dot_zero (n : Nat) (v : Bits n) : dot n (zero n) v = false := by
  induction n with
  | zero => rfl
  | succ n ih => cases v; simp [dot,zero,ih]

theorem dot_zero_right (n : Nat) (v : Bits n) : dot n v (zero n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => cases v; simp [dot,zero,ih]

def addMask : (n : Nat) → Bits n → Bits n → Bits n
  | 0,_,_ => ()
  | n+1,(a,x),(b,y) => (xor a b,addMask n x y)

theorem dot_add (n : Nat) (a b v : Bits n) :
    dot n (addMask n a b) v = xor (dot n a v) (dot n b v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases a with ⟨a,as⟩; rcases b with ⟨b,bs⟩; rcases v with ⟨v,vs⟩
    simp only [addMask,dot,ih]
    generalize dot n as vs = i; generalize dot n bs vs = j
    cases a <;> cases b <;> cases v <;> cases i <;> cases j <;> rfl

structure Pivot (n : Nat) (m : Bits (n+1)) where
  vars : Bits (n+1) → Bits (n+1)
  coeffs : Bits (n+1) → Bits (n+1)
  onto : ∀ t, ∃ z, coeffs z = t
  adj : ∀ z v, dot (n+1) z (vars v) = dot (n+1) (coeffs z) v
  head : (coeffs m).1 = true

theorem find_pivot (n : Nat) (m : Bits (n+1)) :
    m = zero (n+1) ∨ Nonempty (Pivot n m) := by
  induction n with
  | zero =>
    rcases m with ⟨b,⟨⟩⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨id,id,fun t => ⟨t,rfl⟩,fun _ _ => rfl,rfl⟩⟩
  | succ n ih =>
    rcases m with ⟨b,ms⟩
    cases b
    · rcases ih ms with rfl | hn
      · exact Or.inl rfl
      · obtain ⟨h⟩ := hn
        let cs : Bits (n+2) → Bits (n+2) := fun (b,m) => ((h.coeffs m).1, (b,(h.coeffs m).2))
        let vs : Bits (n+2) → Bits (n+2) := fun (b,t,m) => (t, h.vars (b,m))
        apply Or.inr
        refine ⟨⟨vs,cs,?_,?_,h.head⟩⟩
        · rintro ⟨b,t,m⟩
          obtain ⟨z,hz⟩ := h.onto (b,m)
          exact ⟨(t,z),by simp [cs,hz] <;> rfl⟩
        · rintro ⟨b,z⟩ ⟨v,t,w⟩
          change xor (b && t) (dot (n+1) z (h.vars (v,w))) = _
          rw [h.adj]
          change xor (b && t) (dot (n+1) (h.coeffs z) (v,w)) =
            xor ((h.coeffs z).1 && v) (xor (b && t) (dot n (h.coeffs z).2 w))
          generalize h.coeffs z = q
          rcases q with ⟨q,r⟩
          simp only [dot]
          generalize dot n r w = i
          cases b <;> cases t <;> cases q <;> cases v <;> cases i <;> rfl
    · exact Or.inr ⟨⟨id,id,fun t => ⟨t,rfl⟩,fun _ _ => rfl,rfl⟩⟩

def mix {U : Type} (n : Nat) (b : U → Bool) (m : Bits n) (d : U × Bits n) :=
  xor (b d.1) (dot n m d.2)

def Mixed {U : Type} (n : Nat) (C : (U → Bool) → Prop) (f : U × Bits n → Bool) :=
  ∃ b m, Aff C b ∧ f = mix n b m

theorem Aff.split {U : Type} (n : Nat) {C : (U → Bool) → Prop} {f}
    (hf : Aff (Mixed n C) f) : Mixed n C f := by
  induction hf with
  | signal h => exact h
  | const c =>
    exact ⟨fun _ => c,zero n,.const c,by funext p; simp [mix,dot_zero]⟩
  | add _ _ hs ht =>
    rcases hs with ⟨b,m,hb,rfl⟩; rcases ht with ⟨e,p,he,rfl⟩
    refine ⟨fun u => xor (b u) (e u),addMask n m p,.add hb he,?_⟩
    funext z
    simp only [mix,dot_add]
    generalize b z.1 = s; generalize e z.1 = t
    generalize dot n m z.2 = i; generalize dot n p z.2 = j
    cases s <;> cases t <;> cases i <;> cases j <;> rfl

def chart {U : Type} {n : Nat} {m : Bits (n+1)} (piv : Pivot n m)
    (a : U → Bool) (z : U × Bits n) : U × Bits (n+1) :=
  (z.1, piv.vars (sectionAt n a (piv.coeffs m).2 z).2)

theorem chart_target {U : Type} {n m} (piv : Pivot n m) (a b : U → Bool)
    (c : U → Bits (n+1)) (z : U × Bits n) :
    target (n+1) b c z.1 (chart piv a z).2 =
    target n (fun u => xor (b u) ((piv.coeffs (c u)).1 && a u))
       (fun u => update n (piv.coeffs (c u)).1 (piv.coeffs m).2 (piv.coeffs (c u)).2) z.1 z.2 := by
  unfold chart target
  rw [piv.adj]
  exact reduced_target n a b (fun u => piv.coeffs (c u)) (piv.coeffs m).2 z

theorem chart_kill {U : Type} {n m} (piv : Pivot n m) (a : U → Bool) (z : U × Bits n) :
    mix (n+1) a m (chart piv a z) = false := by
  change target (n+1) a (fun _ => m) z.1 (chart piv a z).2 = _
  rw [chart_target]
  simp only [piv.head, target, Bool.true_and, Bool.xor_self, dot_update]

theorem chart_mix {U : Type} {n m} (piv : Pivot n m) {a : U → Bool}
    {C : (U → Bool) → Prop} (ha : Aff C a) (f) (hf : Mixed (n+1) C f) :
    Aff (Mixed n C) (pull (chart piv a) f) := by
  obtain ⟨b,t,hb,rfl⟩ := hf
  apply Aff.signal
  refine ⟨fun u => xor (b u) ((piv.coeffs t).1 && a u),
          update n (piv.coeffs t).1 (piv.coeffs m).2 (piv.coeffs t).2,?_,?_⟩
  · cases (piv.coeffs t).1
    · simpa using hb
    · simpa using Aff.add hb ha
  · funext z
    exact chart_target piv a b (fun _ => t) z

theorem chart_surjective {U : Type} {n m} (piv : Pivot n m) (c : U → Bits (n+1))
    (surj : ∀ t, ∃ u, c u = t) :
    ∀ t, ∃ u, update n (piv.coeffs (c u)).1 (piv.coeffs m).2 (piv.coeffs (c u)).2 = t := by
  apply reduced_surjective n (fun u => piv.coeffs (c u))
  intro t
  obtain ⟨x,hx⟩ := piv.onto t
  obtain ⟨u,hu⟩ := surj x
  exact ⟨u,by simpa [hu] using hx⟩

def pair {U : Type} (n : Nat) (b : U → Bool) (c : U → Bits n) (h : U → Bool) :
    List (U × Bits n → Bool) :=
  [fun z => target n b c z.1 z.2, fun z => h z.1]

theorem Program.outputs {D : Type} {k B} {a b : List (D → Bool)}
    (p : Program k B a) (sub : ∀ f ∈ b, f ∈ a) : Program k B b := by
  induction p with
  | done h => exact .done (fun f hf => h f (sub f hf))
  | gate hf hg _ ih => exact .gate hf hg (ih sub)

theorem at_zero {U : Type} {k C b c} {h : U → Bool} (p : Program k (Mixed 0 C) (pair 0 b c h)) :
    Program k C [h] := by
  let s : U → U × Bits 0 := fun u => (u,())
  have q : Program k C ((pair 0 b c h).map (pull s)) := by
    apply p.transport
    rintro f ⟨a,m,ha,rfl⟩
    have e : pull s (mix 0 a m) = a := by funext u; simp [pull,s,mix,dot]
    rw [e]; exact ha
  apply q.outputs
  rintro f hf
  simp only [List.mem_singleton] at hf
  subst f
  exact List.Mem.tail _ (.head _)

theorem target_not_affine {U : Type} {n C} (b : U → Bool) (c : U → Bits (n+1))
    (surj : ∀ t, ∃ u, c u = t) :
    ¬ Aff (Mixed (n+1) C) (fun p => target (n+1) b c p.1 p.2) := by
  intro hf
  obtain ⟨e,m,_,he⟩ := hf.split (n+1)
  rcases m with ⟨t,ts⟩
  obtain ⟨u,hu⟩ := surj (!t,zero n)
  have h0 := congrFun he (u,(false,zero n))
  have h1 := congrFun he (u,(true,zero n))
  simp only [target,mix,hu,dot,dot_zero_right] at h0 h1
  cases t <;> cases b u <;> cases e u <;> simp_all

theorem cut_private {U : Type} {n : Nat} {m : Bits (n+1)} (piv : Pivot n m)
    {C : (U → Bool) → Prop} (a b h : U → Bool) (c : U → Bits (n+1))
    (ha : Aff C a) (surj : ∀ t, ∃ u, c u = t) {k w}
    (kill : ∀ d, mix (n+1) a m d = false → w d = false)
    (tail : Program k (fun j => Mixed (n+1) C j ∨ j = w) (pair (n+1) b c h)) :
    ∃ b' c', (∀ t, ∃ u, c' u = t) ∧ Program k (Mixed n C) (pair n b' c' h) := by
  refine ⟨fun u => xor (b u) ((piv.coeffs (c u)).1 && a u),_,chart_surjective piv c surj,?_⟩
  have q : Program k (Mixed n C) ((pair (n+1) b c h).map (pull (chart piv a))) := by
    apply tail.transport
    rintro j (hj|hw)
    · exact chart_mix piv ha j hj
    · rw [hw]
      have he : pull (chart piv a) w = fun _ => false :=
        funext (fun z => kill _ (chart_kill piv a z))
      rw [he]
      exact .const false
  have he := funext (chart_target piv a b c)
  change (fun z : U × Bits n => target (n+1) b c z.1 (chart piv a z).2) = _ at he
  change Program k (Mixed n C) [fun z => target (n+1) b c z.1 (chart piv a z).2,fun z => h z.1] at q
  rw [he] at q
  exact q

theorem public_gate {U : Type} (n : Nat) {C : (U → Bool) → Prop}
    {a e : U → Bool} {k outs}
    (tail : Program k (fun j => Mixed n C j ∨
      j = fun d => mix n a (zero n) d && mix n e (zero n) d) outs) :
    Program k (Mixed n (fun j => C j ∨ j = fun u => a u && e u)) outs := by
  have q : Program k (Mixed n (fun j => C j ∨ j = fun u => a u && e u))
      (outs.map (pull id)) := by
    apply tail.transport
    rintro j (hj|hj)
    · rcases hj with ⟨t,m,ht,hj⟩
      apply Aff.signal
      exact ⟨t,m,ht.weaken (fun _ z => Or.inl z),hj⟩
    · rw [hj]
      apply Aff.signal
      refine ⟨fun u => a u && e u,zero n,Aff.signal (Or.inr rfl),?_⟩
      funext z
      simp [pull,mix,dot_zero]
  have eq : outs.map (pull id) = outs := by
    clear q tail
    induction outs with
    | nil => rfl
    | cons f fs ih => simp only [List.map_cons]; rw [ih]; rfl
  rw [eq] at q
  exact q

/-- An unrestricted circuit computing an inner product with surjective public
coefficients, together with a public output, pays for each private variable.
The remaining gates suffice for the public output over its original inputs. -/
theorem eliminate_private {U : Type} (k n : Nat) (C : (U → Bool) → Prop)
    (b h : U → Bool) (c : U → Bits n) (surj : ∀ t, ∃ u, c u = t)
    (p : Program k (Mixed n C) (pair n b c h)) :
    ∃ r, k = n + r ∧ Program r C [h] := by
  induction k generalizing n C b c with
  | zero =>
    cases n with
    | zero => exact ⟨0,rfl,at_zero p⟩
    | succ n =>
      cases p with
      | done hd =>
        exact False.elim (target_not_affine b c surj (hd _ (.head _)))
  | succ k ih =>
    cases n with
    | zero => exact ⟨_,by omega,at_zero p⟩
    | succ n =>
      cases p with
      | @gate _ _ _ f g hf hg tail =>
        obtain ⟨a,m,ha,ef⟩ := hf.split _
        obtain ⟨e,s,he,eg⟩ := hg.split _
        subst f; subst g
        rcases find_pivot n m with hm | hp
        · rcases find_pivot n s with hs | hp
          · rw [hm,hs] at tail
            have pp := public_gate _ tail
            obtain ⟨r,hr,pr⟩ := ih _ _ b c surj pp
            exact ⟨r+1,by omega,Program.gate ha he pr⟩
          · obtain ⟨v⟩ := hp
            obtain ⟨b',c',sc,pp⟩ := cut_private v e b h c he surj
              (fun d hd => by change (_ && mix _ e s d) = false; rw [hd]; simp) tail
            obtain ⟨r,hr,pr⟩ := ih _ _ b' c' sc pp
            exact ⟨r,by omega,pr⟩
        · obtain ⟨v⟩ := hp
          obtain ⟨b',c',sc,pp⟩ := cut_private v a b h c ha surj
            (fun d hd => by change (mix _ a m d && _) = false; rw [hd]; simp) tail
          obtain ⟨r,hr,pr⟩ := ih _ _ b' c' sc pp
          exact ⟨r,by omega,pr⟩

#print axioms eliminate_private
end PrivateVariables
