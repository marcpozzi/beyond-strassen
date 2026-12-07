"""Freshly compile and independently replay the interacting-gate lemmas.

The manifest explicitly keeps the missing promise13 premise unresolved.
Previously replayed dependencies are reused only after checking their
pinned source hashes. This does not promote finite searches to Lean proofs.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
CACHE = Path("/private/tmp/bs17-build")
TOOLCHAIN = Path("/Users/marcospozzi/.elan/toolchains/leanprover--lean4---v4.36.0/bin")
MODULES = ["PairInteractingFeedback", "pair_interacting_suffix_normalization",
           "PromiseOptimalNonquadratic"]
ARTIFACTS = [
    "experiments/pair_interacting_findings.md",
    "experiments/pair_interacting_suffix_findings.md",
    "experiments/pair_interacting_suffix_search.py",
    "experiments/pair_interacting_suffix_algebra.py",
    "certificates/pair-interacting-suffix-normalized.json",
    "certificates/pair-interacting-suffix-normalized-positive.json",
    "certificates/pair-interacting-suffix-algebra.json",
    "experiments/pair_interacting_structure_check.py",
    "experiments/pair_interacting_structure_full_three_gate.cpp",
    "experiments/pair_interacting_structure_results.json",
    "experiments/pair_interacting_structure_reduction.txt",
    "experiments/pair_interacting_structure_coherent_check.py",
    "experiments/pair_interacting_structure_coherent_three_gate.cpp",
    "experiments/pair_interacting_structure_coherent_results.json",
    "experiments/pair_interacting_structure_coherent_reduction.txt",
    "experiments/promise_optimal_nonlinear_prefix.py",
    "certificates/promise-optimal-nonlinear-prefix.json",
    "experiments/pair_promise13_private_oracle.cpp",
    "experiments/pair_promise13_private_oracle_check.py",
    "certificates/pair-promise13-private-oracle.json",
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    previous = {}
    for name in ["three-by-three-lean18-conditional-manifest.json",
                 "pair-inequality-progress-manifest.json",
                 "pair-promise13-progress-manifest.json"]:
        data = json.loads((ROOT / "certificates" / name).read_text())
        for rel, expected in data["files"].items():
            if rel.endswith(".lean"):
                if rel in previous and previous[rel] != expected:
                    raise RuntimeError(f"Inconsistent pinned source: {rel}")
                previous[rel] = expected
    if len(previous) != 37:
        raise RuntimeError(f"Expected 37 previously checked modules, got {len(previous)}")
    for rel, expected in previous.items():
        if digest(ROOT / rel) != expected:
            raise RuntimeError(f"Previously checked source changed: {rel}")
    current = {f"lean/{m}.lean": digest(LEAN / f"{m}.lean") for m in MODULES}
    for rel in current:
        source = (ROOT / rel).read_text()
        if re.search(r"\b(sorry|admit|native_decide|bv_decide)\b", source):
            raise RuntimeError(f"Disallowed proof escape in {rel}")
        if re.search(r"(?m)^\s*(?:private\s+)?axiom\b", source):
            raise RuntimeError(f"New axiom in {rel}")
    for rel in ARTIFACTS:
        current[rel] = digest(ROOT / rel)
    fresh = Path(tempfile.mkdtemp(prefix="pair-interacting-replay-", dir="/private/tmp"))
    env = dict(os.environ, LEAN_PATH=f"{fresh}:{CACHE}")
    log = ["Verified pinned sources for all 37 previously replayed Lean modules.\n"]
    for module in MODULES:
        build = subprocess.run([str(TOOLCHAIN / "lean"), "-o",
                                str(fresh / f"{module}.olean"), f"{module}.lean"],
                               cwd=LEAN, env=env, capture_output=True, text=True)
        log.extend([f"Compiled {module}\n", build.stdout, build.stderr])
        if build.returncode:
            raise RuntimeError(build.stdout + build.stderr)
        for listing in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", build.stdout):
            axioms = {a.strip() for a in listing.split(",") if a.strip()}
            if not axioms <= {"propext", "Quot.sound", "Classical.choice"}:
                raise RuntimeError(f"Unexpected axioms: {axioms}")
        replay = subprocess.run([str(TOOLCHAIN / "leanchecker"), "-v", module],
                                cwd=LEAN, env=env, capture_output=True, text=True, check=True)
        log.extend([replay.stdout, replay.stderr])
        print(f"Compiled and kernel-replayed {module}", flush=True)
    for rel, expected in {**previous, **current}.items():
        if digest(ROOT / rel) != expected:
            raise RuntimeError(f"Source changed during checks: {rel}")
    log.append("The three-gate coherent-completion enumeration is NOT a Lean proof.\n")
    log.append("The fixed-prefix four-gate suffix search remains UNKNOWN.\n")
    log.append("UNPROVED: universal promise13, unrestricted pair14, matrix lower18.\n")
    receipt = ROOT / "certificates/pair-interacting-lean-replay.txt"
    receipt.write_text("".join(log))
    current[str(receipt.relative_to(ROOT))] = digest(receipt)
    current[str(Path(__file__).resolve().relative_to(ROOT))] = digest(Path(__file__))
    manifest = dict(
        date="2026-12-05", new_modules=MODULES,
        new_modules_clean_compiled_and_kernel_replayed=True,
        previous_module_sources_unchanged=len(previous),
        arbitrary_feedback_two_gate_tail_reduction_lean_checked=True,
        simultaneous_replacement_circuit_claimed=False,
        coherent_completion_inequality_finite_checked_up_to_gates=3,
        coherent_completion_inequality_lean_formalized=False,
        fixed_prefix_four_gate_suffix_search_status="UNKNOWN",
        universal_unrestricted_promise13_proved=False,
        unrestricted_pair_lower14_proved=False,
        unconditional_matrix_lower18_proved=False,
        full_matrix_bounds=[17, 21],
        remaining_premise="BeyondStrassen.ThreeByThreeLower.PairZeroProductLower13",
        files=current)
    (ROOT / "certificates/pair-interacting-progress-manifest.json").write_text(
        json.dumps(manifest, indent=2) + "\n")


if __name__ == "__main__":
    main()
