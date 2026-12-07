"""Finite audit of a necessary nine-gate prefix constraint.

This checks the general no-relation-port combinatorial lemma in small
sizes, not the missing twelve-gate exclusion. All arithmetic is exact.
"""
from functools import lru_cache
from itertools import product
from pathlib import Path
import hashlib
import json
import random

ROOT = Path(__file__).resolve().parents[1]


def rank(rows):
    basis = {}
    for v in rows:
        while v:
            p = v.bit_length() - 1
            if p in basis:
                v ^= basis[p]
            else:
                basis[p] = v
                break
    return len(basis)


def minimum_gauss_weight(rows, gamma):
    """Min wt(gamma+aN) over nonzero port Gauss terms, by exact DP."""
    k = len(rows) // 2
    assert all(r < 1 << (i // 2) for i, r in enumerate(rows))

    @lru_cache(None)
    def visit(i, low):
        if i < 0:
            return 0
        bit = 1 << i
        if not low & bit:
            return visit(i - 1, low)
        low ^= bit
        p, q = rows[2 * i:2 * i + 2]
        return 1 + min(visit(i - 1, low ^ v) for v in (0, p, q, p ^ q))

    return visit(k - 1, gamma)


def star_shape(rows):
    """Each gate has at most one feedback source; all edges share a vertex."""
    edges = []
    for i in range(len(rows) // 2):
        p, q = rows[2*i:2*i+2]
        nz = {r for r in (p, q) if r}
        if len(nz) > 1 or any(r.bit_count() != 1 for r in nz):
            return False
        if nz:
            j = next(iter(nz)).bit_length() - 1
            edges.append({i, j})
    return not edges or bool(set.intersection(*edges))


def omission_constraints(rows, w):
    """Necessary constraints proved in first_target9_fourier.txt."""
    k = len(rows)//2
    assert all(r == 0 for r in rows[:2*w])
    parents = set()
    targets = {}
    for i in range(w + 1, k):
        p, q = rows[2*i:2*i+2]
        nz = {r for r in (p, q) if r}
        assert len(nz) <= 1
        if not nz:
            continue
        v = next(iter(nz))
        assert v & (1 << w) and v.bit_count() <= 2
        extra = v ^ (1 << w)
        j = extra.bit_length() - 1  # -1 denotes no second parent
        parents.add(j)
        targets.setdefault(j, set()).add(i)
    assert len(parents) <= 2
    if len(parents) == 2:
        p, q = sorted(parents)
        assert targets[p] == {q} and q > w
        assert rows[2*w] == rows[2*w+1] == 0
    elif len(parents) == 1:
        j = next(iter(parents))
        if j > w:
            assert rows[2*w] == rows[2*w+1] == 0
        else:
            assert rank(rows[2*w:2*w+2]) <= 1
    assert rank(rows) <= 2


def check_integer_fiber():
    """Local Parseval inequality for the 3:1 dual-sign pattern."""
    count = 0
    for signs in product((-1, 1), repeat=4):
        if sum(signs) not in (-2, 2):
            continue
        for s in range(-128, 129):
            energy = sum((t+s)**2 for t in signs)
            assert energy >= 4
            if energy == 4:
                vals = [abs(t+s) for t in signs]
                assert vals == [1]*4 or sorted(vals) == [0,0,0,2]
            count += 1
    return count


def exhaustive_k4():
    k = 4
    good = {"all_outputs": 0, "one_omitted": 0}
    rank_hist = {"0": 0, "1": 0, "2": 0}
    configs = 0
    for raw in product(*(range(1 << i) for i in range(k) for _ in range(2))):
        configs += 1
        gamma = (1 << k)-1
        near = minimum_gauss_weight(raw, gamma) >= k-1
        assert near == star_shape(raw)
        if near:
            assert rank(raw) <= 2
            good["all_outputs"] += 1
            rank_hist[str(rank(raw))] += 1
        for w in range(k):
            gamma = ((1 << k)-1) ^ (1 << w)
            if minimum_gauss_weight(raw, gamma) >= k-1:
                omission_constraints(raw, w)
                good["one_omitted"] += 1
                rank_hist[str(rank(raw))] += 1
    assert configs == 4096
    return {"matrices": configs, "decoder_masks_per_matrix": 5,
            "near_flat_cases": good, "near_flat_feedback_rank_histogram": rank_hist}


def random_larger():
    rng = random.Random(20261205)
    checked = 0
    good = 0
    for k in (5, 6, 9):
        for _ in range(2000):
            rows = []
            for i in range(k):
                if rng.randrange(2):
                    rows.extend([rng.randrange(1 << i), rng.randrange(1 << i)])
                else:
                    j = rng.randrange(i) if i else 0
                    v = (1 << j) if i else 0
                    rows.extend([v if rng.randrange(2) else 0,
                                 v if rng.randrange(2) else 0])
            masks = [(1 << k)-1] + [((1 << k)-1) ^ (1 << w) for w in range(k)]
            for gamma in masks:
                checked += 1
                near = minimum_gauss_weight(rows, gamma) >= k-1
                if gamma == (1 << k)-1:
                    assert near == star_shape(rows)
                if near:
                    good += 1
                    assert rank(rows) <= 2
                    if gamma != (1 << k)-1:
                        w = (((1 << k)-1) ^ gamma).bit_length()-1
                        omission_constraints(rows, w)
    return {"checked_decoder_cases": checked, "near_flat_cases": good}


def main():
    receipt = {
        "statement": "A full-raw-rank k-gate port circuit with maximum Walsh magnitude at most 2^(-(k-1)) has feedback matrix rank at most two",
        "proof_status": "Written proof; finite audits below are not the general proof and no new Lean theorem is claimed",
        "integer_fiber_checks": check_integer_fiber(),
        "exhaustive_four_gate_check": exhaustive_k4(),
        "larger_random_check": random_larger(),
        "scope": "Applies to raw-rank18 nine-gate prefixes on rank-drop promises; does not exclude their three-gate suffixes or establish lower18",
        "matrix_lower18_proved": False,
    }
    path = ROOT / "experiments/first_target9_fourier.py"
    receipt["source_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    (ROOT / "certificates/first-target9-fourier.json").write_text(json.dumps(receipt, indent=2)+"\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
