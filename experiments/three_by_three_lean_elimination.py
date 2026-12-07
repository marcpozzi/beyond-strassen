"""Generate concrete coordinate private-direction certificates for Lean."""
import itertools
import json
from pathlib import Path
from three_by_three_certificate import canonical, polar, elimination_gain, elements

ROOT = Path(__file__).resolve().parents[1]
records = json.loads((ROOT/'certificates/three-by-three-lower-compact.json').read_text())['records']


def tup(items):
    return '('+','.join(items)+',())'


def field(i):
    return '.2'*i+'.1'


def generate():
    out = ['import ThreeByThreeLowerModel',
           'set_option maxHeartbeats 10000000',
           'set_option maxRecDepth 100000',
           'namespace BeyondStrassen.ThreeByThreeLower',
           'open Restriction ThreeByThreeLowerCore',
           'open PrivateVariables (Bits)',
           'private theorem and_neg_id (a b : Bool) : (a && !b) = xor a (a && b) := by cases a <;> cases b <;> rfl',
           'private theorem neg_and_id (a b : Bool) : (!a && b) = xor b (a && b) := by cases a <;> cases b <;> rfl',
           'private theorem bx_comm (a b : Bool) : (a != b) = (b != a) := by cases a <;> cases b <;> rfl',
           'local instance : Std.Commutative (fun (a b : Bool) => a != b) := ⟨bx_comm⟩', '']
    for i in [1,2,3,4,5,7,8,11,15]:
        r = records[i]
        h = tuple(r['branches'][0]['basis'])
        extra = next(x for x in r['basis'] if x not in elements(h))
        n = elimination_gain(tuple(r['basis']), h)
        candidates = [j for j in range(18) if all(polar(m)[j] == 0 for m in h)]
        ws = next(ws for ws in itertools.combinations(candidates, n)
                  if len(canonical([polar(extra)[j] for j in ws])) == n
                  and not any(polar(extra)[j] >> k & 1 for j in ws for k in ws))
        coeffs = [polar(extra)[j].bit_length()-1 for j in ws]
        assert all(polar(extra)[j] == 1 << c for j,c in zip(ws,coeffs))
        bs = [f'b{j}' for j in range(n)]
        pat = '⟨'+','.join(bs)+',⟨⟩⟩'
        cases = ' <;> '.join('cases '+b for b in bs)
        parent = str(r['basis'])
        child = str(list(h))
        out += [f'namespace Elim{i}',
                f'def sh (z : X × Bits {n}) : X := z.1 ^^^ '+ ' ^^^ '.join(f'(if z.2{field(j)} then {1<<w} else 0)' for j,w in enumerate(ws)),
                f'def coeff (x : X) : Bits {n} := '+tup([f'x.getLsbD {c}' for c in coeffs]),
                f'private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed {n} inputs) (pull sh f) := by',
                '  rintro f ⟨i,hi,rfl⟩',
                '  apply PrivateVariables.Aff.signal',
                f'  refine ⟨input i, {tup([f"decide (i={w})" for w in ws])}, .signal ⟨i,hi,rfl⟩, ?_⟩',
                f'  funext ⟨x,{",".join(bs)},⟨⟩⟩',
                '  have hc : '+' ∨ '.join(f'i={j}' for j in range(18))+' := by omega',
                '  rcases hc with '+'|'.join(['rfl']*18)+' <;>',
                f'    {cases} <;> simp [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input]',
                f'private theorem surj : ∀ t : Bits {n}, ∃ x : X, coeff x = t := by',
                f'  rintro {pat}',
                '  refine ⟨'+' ^^^ '.join(f'(if {b} then {1<<c} else 0)' for b,c in zip(bs,coeffs))+', ?_⟩',
                f'  {cases} <;> rfl',
                f'private theorem heq (x : X) (t : Bits {n}) : q {extra} (sh (x,t)) = PrivateVariables.target {n} (q {extra}) coeff x t := by',
                f'  rcases t with {pat}',
                f'  {cases} <;>',
                '    simp [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff]',
                '  all_goals']
        out += ['    simp only [and_neg_id, neg_and_id, Bool.xor]',
                '    ac_rfl',
                f'private theorem inv : ∀ f ∈ ({child} : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by',
                '  intro f hf x t']
        if not h:
            out += ['  simp at hf']
        else:
            out += ['  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf',
                    '  rcases hf with '+'|'.join(['rfl']*len(h))+' <;>',
                    f'    rcases t with {pat} <;>',
                    f'    {cases} <;> simp [q,qAux,port,sh]']
        out += [f'end Elim{i}',
                f'theorem step{i}',
                f'    (child : ∀ k, Program k inputs (outputs {child}) → {r["bound"]-n} ≤ k)',
                f'    {{k : Nat}} (p : Program k inputs (outputs {parent})) : {r["bound"]} ≤ k := by',
                f'  have h := eliminate (q {extra}) (({child} : List Mask).map q) Elim{i}.sh Elim{i}.coeff',
                f'    Elim{i}.hin Elim{i}.surj Elim{i}.heq Elim{i}.inv',
                f'    (T := outputs {parent})',
                '    (Aff.base _ (by simp [outputs,Out]))',
                '    (by',
                '      intro f hf',
                '      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf',
                '      apply Aff.base',
                '      apply List.mem_map.mpr',
                '      refine ⟨m,?_,rfl⟩']
        if not h:
            out += ['      simp at hm) p']
        else:
            out += ['      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm',
                    '      rcases hm with '+'|'.join(['rfl']*len(h))+' <;> simp) p']
        out += ['  obtain ⟨r,hr,pr⟩ := h', '  have hb := child r pr', '  omega', f'#print axioms step{i}', '']
    out += ['end BeyondStrassen.ThreeByThreeLower']
    (ROOT/'lean/ThreeByThreeLowerElimination.lean').write_text('\n'.join(out)+'\n')


if __name__ == '__main__':
    generate()
