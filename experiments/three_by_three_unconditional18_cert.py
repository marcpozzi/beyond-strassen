"""Generate a pure-kernel Lean 4 certificate lifting `11 ≤ MC(q 123, q 174)` to `18 ≤ MC(⟨3,3,3⟩)`.

Key mathematical discovery:
  The 496-orbit rigidity DAG (`certificates/three-by-three-lower.json`) does NOT require
  Mirwald–Schnorr's 14-gate claim for the nonsingular pair `(q 123, q 174)`.
  Bumping that single pair orbit by JUST ONE GATE from 10 to 11 (`pair11`) already propagates
  through exhaustive last-gate cutting and private-variable elimination all the way to 18:
    dim 2 (`[94, 266]` ~ `[123, 174]`): 11
    dim 3 (`[95, 161, 267]`):           12
    dim 4 (`[11, 96, 148, 277]`):       13
    dim 5 (`[10, 21, 97, 129, 261]`):   14
    dim 6 (`[11, 20, 33, 71, 129, 259]`): 15
    dim 7 -> 16, dim 8 -> 17, dim 9 (full 3x3 product) -> 18.

Combined with the unconditional algebraic theorem `pair_123_174_lower11` in
`lean/OptimalQuadraticPairLower.lean`, this yields an unconditional pure-kernel proof of
`18 ≤ MC(⟨3,3,3⟩)` in `lean/ThreeByThreeUnconditional18.lean`.
"""
import itertools
import json
from collections import deque
from functools import lru_cache
from pathlib import Path
import sys

from three_by_three_certificate import (
    canonical, elements, elimination_gain, hyperplanes, paths_to, polar, MOVES,
)
from three_by_three_lean_certificate import ls, inverse, moved, decoders, hp

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / 'certificates/three-by-three-unconditional18-cert.json'
ELIM_LEAN = ROOT / 'lean/ThreeByThreeUnconditional18Elimination.lean'
CERT_LEAN = ROOT / 'lean/ThreeByThreeUnconditional18Cert.lean'


@lru_cache(maxsize=1)
def shortest_actions():
    """Shortest words for all linear actions, compared on the nine basis masks."""
    identity = tuple(1 << i for i in range(9))
    words, queue = {identity: ()}, deque([identity])
    while queue:
        source = queue.popleft()
        for g, table in enumerate(MOVES):
            target = tuple(table[m] for m in source)
            if target not in words:
                words[target] = (*words[source], g)
                queue.append(target)
    assert len(words) == 2 * 168 * 168
    return words


def short_inverse(word):
    original = inverse(word)
    action = tuple(moved(1 << i, original) for i in range(9))
    result = list(shortest_actions()[action])

    def table_action(m, w):
        for g in w:
            m = MOVES[g][m]
        return m

    assert all(table_action(m, original) == table_action(m, result) for m in range(512))
    return result


def extract():
    source = json.loads((ROOT / 'certificates/three-by-three-lower.json').read_text())['records']
    old17 = json.loads((ROOT / 'certificates/three-by-three-lower-compact.json').read_text())['records'][:18]
    known = {tuple(r['basis']): (i, r['bound']) for i, r in enumerate(old17)}
    rank = lambda m: len(canonical((m >> (3 * i)) & 7 for i in range(3)))
    seeds = [
        i for i, r in enumerate(source)
        if len(r['basis']) == 2 and all(rank(m) == 3 for m in elements(r['basis'])[1:])
    ]
    assert len(seeds) == 1
    seed, = seeds
    bounds, choices = {}, {}
    for i in sorted(range(len(source)), key=lambda j: len(source[j]['basis'])):
        r = source[i]
        if i == seed:
            bounds[i], choices[i] = 11, -2
        elif not r['children']:
            bounds[i], choices[i] = 0, 0
        else:
            options = [(min(bounds[j] for j in r['children']) + 1, -1)]
            if r['choice'] > 0:
                child = r['children'][r['choice'] - 1]
                options.append((bounds[child] + r['bound'] - source[child]['bound'], r['choice']))
            bounds[i], choices[i] = max(options)
    assert bounds[0] == 18, f'Expected root bound 18 from pair11, got {bounds[0]}'
    needed, branches, rules = set(), {}, {}

    def visit(i):
        if i in needed:
            return
        needed.add(i)
        r, c = source[i], choices[i]
        if tuple(r['basis']) in known and known[tuple(r['basis'])][1] >= bounds[i]:
            rules[i], branches[i] = 'existing17', []
        elif i == seed:
            rules[i], branches[i] = 'pair11', []
        else:
            hs = list(hyperplanes(r['basis']))
            selected = range(len(hs)) if c == -1 else [c - 1] if c > 0 else []
            rules[i] = 'cut' if c == -1 else 'eliminate' if c > 0 else 'zero'
            branches[i] = [(r['children'][j], hs[j]) for j in selected]
            for j, _ in branches[i]:
                visit(j)

    visit(0)
    requested = {}
    for bs in branches.values():
        for j, h in bs:
            requested.setdefault(j, set()).add(h)
    words = {j: paths_to(tuple(source[j]['basis']), hs) for j, hs in requested.items()}
    order = sorted(needed, key=lambda i: (len(source[i]['basis']), i))
    ids = {old: new for new, old in enumerate(order)}
    rows = []
    for old in order:
        r = dict(
            source_record=old,
            basis=source[old]['basis'],
            bound=bounds[old],
            rule=rules[old],
            branches=[dict(child=ids[j], basis=list(h), word=words[j][h]) for j, h in branches[old]],
        )
        if rules[old] == 'existing17':
            r['lean17_node'] = known[tuple(r['basis'])][0]
        if rules[old] == 'pair11':
            r['word'] = paths_to(canonical([123, 174]), {tuple(r['basis'])})[tuple(r['basis'])]
        rows.append(r)
    result = dict(root=ids[0], pair_premise=[123, 174], pair_lower=11, records=rows)
    CERT.write_text(json.dumps(result, indent=2) + '\n')
    return result


def field(i):
    return '.2' * i + '.1'


def tup(items):
    return '(' + ','.join(items) + ',())'


def elimination(rows):
    out = [
        'import ThreeByThreeLowerDecode',
        'set_option maxHeartbeats 100000000',
        'set_option maxRecDepth 100000',
        'set_option linter.unusedSimpArgs false',
        'namespace BeyondStrassen.ThreeByThreeUnconditional18',
        'open Restriction ThreeByThreeLowerCore ThreeByThreeLower',
        'open PrivateVariables (Bits)',
        'private theorem bne_comm_u18 (a b : Bool) : (a != b) = (b != a) := by cases a <;> cases b <;> rfl',
        'local instance : Std.Commutative (fun (a b : Bool) => a != b) := ⟨bne_comm_u18⟩',
        'private theorem bit_if_u18 (b : Bool) (v : BitVec 18) (i : Nat) :',
        '    (if b then v else 0).getLsbD i = (b && v.getLsbD i) := by cases b <;> simp',
        '',
    ]
    for i, r in enumerate(rows):
        if r['rule'] != 'eliminate':
            continue
        h = tuple(r['branches'][0]['basis'])
        n = elimination_gain(tuple(r['basis']), h)
        if n == 0:
            continue
        extra = next(x for x in r['basis'] if x not in elements(h))
        candidates = [j for j in range(18) if all(polar(m)[j] == 0 for m in h)]
        ws = next(
            ws for ws in itertools.combinations(candidates, n)
            if len(canonical([polar(extra)[j] for j in ws])) == n
            and not any(polar(extra)[j] >> k & 1 for j in ws for k in ws)
        )
        coeffs = [polar(extra)[j].bit_length() - 1 for j in ws]
        assert all(polar(extra)[j] == 1 << c for j, c in zip(ws, coeffs))
        bs = [f'b{j}' for j in range(n)]
        pat = '⟨' + ','.join(bs) + ',⟨⟩⟩'
        child, parent, decoded = ls(h), ls(r['basis']), ls([extra, *h])
        out += [
            f'namespace ElimU18_{i}',
            f'def sh (z : X × Bits {n}) : X := z.1 ^^^ '
            + ' ^^^ '.join(f'(if z.2{field(j)} then {1 << w} else 0)' for j, w in enumerate(ws)),
            f'def coeff (x : X) : Bits {n} := ' + tup([f'x.getLsbD {c}' for c in coeffs]),
            f'private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed {n} inputs) (pull sh f) := by',
            '  rintro f ⟨i,hi,rfl⟩',
            '  apply PrivateVariables.Aff.signal',
            f'  refine ⟨input i, {tup([f"decide (i={w})" for w in ws])}, .signal ⟨i,hi,rfl⟩, ?_⟩',
            f'  funext ⟨x,{",".join(bs)},⟨⟩⟩',
            '  have hc : ' + ' ∨ '.join(f'i={j}' for j in range(18)) + ' := by omega',
            '  rcases hc with ' + '|'.join(['rfl'] * 18) + ' <;>',
            '    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp',
            f'private theorem surj : ∀ t : Bits {n}, ∃ x : X, coeff x = t := by',
            f'  rintro {pat}',
            '  refine ⟨' + ' ^^^ '.join(f'(if {b} then {1 << c} else 0)' for b, c in zip(bs, coeffs)) + ', ?_⟩',
            '  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]',
            '  all_goals simp',
            f'private theorem heq (x : X) (t : Bits {n}) : q {extra} (sh (x,t)) = PrivateVariables.target {n} (q {extra}) coeff x t := by',
            f'  rcases t with {pat}',
            '  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]',
            '  all_goals simp',
            '  all_goals',
            '    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]',
            '    ac_rfl',
            f'private theorem inv : ∀ f ∈ ({child} : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by',
            '  intro f hf x t',
        ]
        if not h:
            out += ['  simp at hf']
        else:
            out += [
                '  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf',
                '  rcases hf with ' + '|'.join(['rfl'] * len(h)) + ' <;>',
                f'    rcases t with {pat} <;>',
                '    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp',
            ]
        out += [
            f'end ElimU18_{i}',
            f'theorem stepU18_{i}',
            f'    (child : ∀ k, Program k inputs (outputs {child}) → {r["bound"] - n} ≤ k)',
            f'    {{k : Nat}} (p : Program k inputs (outputs {parent})) : {r["bound"]} ≤ k := by',
            f'  have pp := program_decode_checked (dst := {decoded}) {ls(decoders(r["basis"], [extra, *h]))} (by decide) p',
            f'  have h := eliminate (q {extra}) (({child} : List Mask).map q) ElimU18_{i}.sh ElimU18_{i}.coeff',
            f'    ElimU18_{i}.hin ElimU18_{i}.surj ElimU18_{i}.heq ElimU18_{i}.inv',
            f'    (T := outputs {decoded})',
            '    (Aff.base _ (by simp [outputs,Out]))',
            '    (by',
            '      intro f hf',
            '      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf',
            '      apply Aff.base',
            '      apply List.mem_map.mpr',
            '      refine ⟨m,?_,rfl⟩',
            '      exact List.mem_cons_of_mem _ hm) pp',
            '  obtain ⟨r,hr,pr⟩ := h',
            '  have hb := child r pr',
            '  omega',
            '',
        ]
    out += ['end BeyondStrassen.ThreeByThreeUnconditional18', '']
    ELIM_LEAN.write_text('\n'.join(out))


def assembly(data):
    rows = data['records']
    pair_type = '(pair11 : ∀ k, Program k inputs (outputs [123,174]) → 11 ≤ k)'
    out = [
        'import ThreeByThreeLowerCertificate',
        'import ThreeByThreeUnconditional18Elimination',
        'set_option maxHeartbeats 100000000',
        'set_option maxRecDepth 100000',
        'namespace BeyondStrassen.ThreeByThreeUnconditional18',
        'open Restriction ThreeByThreeLowerCore ThreeByThreeLower',
        '',
    ]
    for i, r in enumerate(rows):
        out += [f'def masksU18_{i} : List Mask := {ls(r["basis"])}', '']
        for ei, edge in enumerate(r['branches']):
            j = edge['child']
            inv = short_inverse(edge['word'])
            transformed = [moved(m, inv) for m in edge['basis']]
            out += [
                f'private theorem edgeU18_{i}_{ei} {pair_type} (k : Nat)',
                f'    (p : Program k inputs (outputs {ls(edge["basis"])})) : {rows[j]["bound"]} ≤ k := by',
                f'  have pp := program_word {ls(inv)} (by simp) p',
                f'  change Program k inputs (outputs {ls(transformed)}) at pp',
                f'  apply lowerU18_{j} pair11 k',
                f'  exact program_decode_checked {ls(decoders(transformed, rows[j]["basis"]))} (by decide) pp',
                '',
            ]
        if r['rule'] == 'cut':
            maximum = (1 << len(r['basis'])) - 1
            out += [
                f'private theorem casesU18_{i} {pair_type} :',
                f'    ∀ m ∈ ({ls(range(1, maximum + 1))} : List Nat), ∀ k,',
                f'      Program k inputs (outputs (maskHp masksU18_{i} m)) → {r["bound"] - 1} ≤ k := by',
            ]
            for m, edge in enumerate(r['branches'], 1):
                raw = hp(r['basis'], m)
                assert canonical(raw) == tuple(edge['basis'])
                out += [
                    '  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩',
                    '  · intro k pp',
                    f'    change Program k inputs (outputs {ls(raw)}) at pp',
                    f'    have hh := edgeU18_{i}_{m - 1} pair11 k (program_decode_checked {ls(decoders(raw, edge["basis"]))} (by decide) pp)',
                    '    omega',
                ]
            out += ['  simp', '']
        binder = pair_type if r['rule'] != 'existing17' else pair_type.replace('pair11', '_pair11')
        out += [
            f'theorem lowerU18_{i} {binder} (k : Nat)',
            f'    (p : Program k inputs (outputs masksU18_{i})) : {r["bound"]} ≤ k := by',
        ]
        if r['rule'] == 'existing17':
            out += [f'  exact cert_lower{r["lean17_node"]} k p']
        elif r['rule'] == 'pair11':
            inv = short_inverse(r['word'])
            transformed = [moved(m, inv) for m in r['basis']]
            out += [
                f'  have pp := program_word {ls(inv)} (by simp) p',
                f'  change Program k inputs (outputs {ls(transformed)}) at pp',
                '  apply pair11 k',
                f'  exact program_decode_checked {ls(decoders(transformed, [123, 174]))} (by decide) pp',
            ]
        elif r['rule'] == 'eliminate':
            edge = r['branches'][0]
            gain = elimination_gain(tuple(r['basis']), tuple(edge['basis']))
            if gain:
                out += [
                    f'  apply stepU18_{i} (fun k pp => ?_) p',
                    f'  have hh := edgeU18_{i}_0 pair11 k pp',
                    '  omega',
                ]
            else:
                out += [
                    f'  have hh := edgeU18_{i}_0 pair11 k (program_decode_checked {ls(decoders(r["basis"], edge["basis"]))} (by decide) p)',
                    '  omega',
                ]
        elif r['rule'] == 'cut':
            maximum = (1 << len(r['basis'])) - 1
            out += [
                f'  apply cut (masksU18_{i}.map q) {r["bound"] - 1} (by decide) (by decide) ?_ p',
                '  intro m h1 h2 k pp',
                f'  have hm : m ∈ ({ls(range(1, maximum + 1))} : List Nat) := by',
                f'    change m < {maximum + 1} at h2',
                f'    have hmem : m ∈ List.range\' 1 {maximum} := List.mem_range\'_1.mpr ⟨h1, by omega⟩',
                f'    have hlist : List.range\' 1 {maximum} = {ls(range(1, maximum + 1))} := by decide',
                '    rw [hlist] at hmem',
                '    exact hmem',
                f'  exact casesU18_{i} pair11 m hm k (program_hp masksU18_{i} m pp)',
            ]
        else:
            raise ValueError(r['rule'])
        out += ['']
    out += [
        '/-- Pure-kernel certificate lifting `11 ≤ MC(q 123, q 174)` to `18 ≤ MC(⟨3,3,3⟩)`. -/',
        f'theorem three_by_three_lower18_of_pair11 {pair_type}',
        '    {k : Nat} (p : Program k inputs (outputs allMasks)) : 18 ≤ k :=',
        f'  lowerU18_{data["root"]} pair11 k p',
        '#print axioms three_by_three_lower18_of_pair11',
        'end BeyondStrassen.ThreeByThreeUnconditional18',
        '',
    ]
    CERT_LEAN.write_text('\n'.join(out))


def main():
    data = extract() if '--refresh' in sys.argv or not CERT.exists() else json.loads(CERT.read_text())
    elimination(data['records'])
    assembly(data)
    print(
        'Generated unconditional-18 bridge:',
        len(data['records']),
        'nodes,',
        sum(len(r['branches']) for r in data['records']),
        'edges.',
    )


if __name__ == '__main__':
    main()
