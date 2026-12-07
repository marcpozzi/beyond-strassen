"""Reject a proposed pointwise gate-count invariant for quadratic outputs.

This does NOT refute the requested two-output inequality. It refutes the
shortcut that a quadratic output's half polar rank is bounded by the number
of individual gate faults affecting that output at one input assignment.
"""
import hashlib
import json
from pathlib import Path

N = 5
GATES = [(24, 5), (37, 28), (2, 14), (190, 85), (442, 477)]
READOUT = 28


def evaluate(x, fault=None):
    values = x
    for i, (u, v) in enumerate(GATES):
        z = ((u & values).bit_count() & 1) & ((v & values).bit_count() & 1)
        if i == fault:
            z ^= 1
        values |= z << (N + i)
    return ((values >> N) & READOUT).bit_count() & 1


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot in basis:
                row ^= basis[pivot]
            else:
                basis[pivot] = row
                break
    return len(basis)


def main():
    for i, (u, v) in enumerate(GATES):
        assert 0 < u < 1 << (N + i) and 0 < v < 1 << (N + i)
    truth = [evaluate(x) for x in range(1 << N)]
    anf = truth.copy()
    for i in range(N):
        for mask in range(1 << N):
            if mask & (1 << i):
                anf[mask] ^= anf[mask ^ (1 << i)]
    monomials = [mask for mask, c in enumerate(anf) if c]
    assert monomials == [2, 6, 8, 9, 12, 16, 17, 20]
    assert max(mask.bit_count() for mask in monomials) == 2
    # Reconstruct the polar matrix directly from four evaluations, not ANF.
    polar = [sum((truth[(1 << i) ^ (1 << j)] ^ truth[1 << i]
                  ^ truth[1 << j] ^ truth[0]) << j for j in range(N))
             for i in range(N)]
    polar_rank = rank(polar)
    affected = [i for i in range(len(GATES)) if evaluate(0, i) != evaluate(0)]
    assert polar_rank == 4 and affected == [4]
    assert polar_rank // 2 > len(affected)
    result = dict(
        claim_tested="half polar rank <= count of output-sensitive gate faults at input zero",
        status="counterexample to this candidate invariant only",
        target_pair_inequality_refuted=False, lean_proof=False,
        input_count=N, gate_operand_masks=GATES, output_gate_mask=READOUT,
        truth_rows_checked=len(truth), anf_monomial_masks=monomials,
        polar_rows=polar, polar_rank=polar_rank, sensitive_gate_indices=affected,
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    out = Path(__file__).resolve().parents[1] / "certificates/pair-inequality-fault-audit.json"
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    main()
