"""Freshly compile and kernel-replay the compatible-completion progress.

This proves the specific fixed-prefix suffix bound. It does not promote
the written general oracle formula, finite searches, or a proposed global
inequality to Lean theorems. Previously checked dependencies are reused
after their pinned source hashes have been verified.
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
MODULES = [
    "CompatibleGlobalDualNorm", "CompatibleBilinearCorrelation",
    "CompatibleLinearCertificates", "CompatibleFixedPrefixMatrices",
    "CompatibleFixedPrefixLower", "CompatibleFixedPrefixBridge",
    "compatible_specific_translation", "CompatibleQuadraticExtraction",
]
ARTIFACTS = [
    "experiments/compatible_completion_progress.md",
    "experiments/compatible_global_oracle_extraction.txt",
    "experiments/compatible_specific_scalar_suffix.txt",
    "experiments/compatible_specific_scalar_suffix.py",
    "experiments/compatible_fixed_prefix_lean_certificate.py",
    "certificates/compatible-specific-scalar-suffix.json",
    "certificates/compatible-fixed-prefix-corruption-check.txt",
    "experiments/compatible_specific_ports.txt",
    "experiments/compatible_specific_ports.py",
    "certificates/compatible-specific-ports.json",
    "experiments/compatible_stress_six_findings.txt",
    "experiments/compatible_stress_six_check.py",
    "experiments/compatible_stress_oracle_six_check.py",
    "certificates/compatible-stress-six-complete.json",
    "certificates/compatible-stress-oracle-six.json",
    "experiments/compatible_stress_quad_extraction_proof.txt",
    "experiments/compatible_global_joint_correlation.txt",
    "experiments/compatible_global_joint_correlation_results.json",
    "experiments/compatible_global_joint_correlation_check.py",
    "experiments/compatible_global_joint_correlation.cpp",
    "experiments/compatible_global_joint_correlation_prefix.cpp",
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    previous = {}
    for name in ["three-by-three-lean18-conditional-manifest.json",
                 "pair-inequality-progress-manifest.json",
                 "pair-promise13-progress-manifest.json",
                 "pair-interacting-progress-manifest.json"]:
        data = json.loads((ROOT / "certificates" / name).read_text())
        for rel, expected in data["files"].items():
            if rel.endswith(".lean"):
                if rel in previous and previous[rel] != expected:
                    raise RuntimeError(f"Inconsistent pinned source: {rel}")
                previous[rel] = expected
    if len(previous) != 40:
        raise RuntimeError(f"Expected 40 previously checked modules, got {len(previous)}")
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
    fresh = Path(tempfile.mkdtemp(prefix="compatible-completion-replay-", dir="/private/tmp"))
    env = dict(os.environ, LEAN_PATH=f"{fresh}:{CACHE}")
    receipt = ROOT / "certificates/compatible-completion-lean-replay.txt"
    log = ["Verified pinned sources for all 40 previously replayed Lean modules.\n",
           f"Fresh output directory: {fresh}\n"]
    for module in MODULES:
        print(f"Compiling {module}", flush=True)
        build = subprocess.run([str(TOOLCHAIN / "lean"), "-o",
                                str(fresh / f"{module}.olean"), f"{module}.lean"],
                               cwd=LEAN, env=env, capture_output=True, text=True,
                               timeout=1800)
        log.extend([f"Compiled {module}; exit {build.returncode}\n",
                    build.stdout, build.stderr])
        receipt.write_text("".join(log))
        if build.returncode:
            raise RuntimeError(build.stdout + build.stderr)
        listings = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", build.stdout)
        if not listings:
            raise RuntimeError(f"No printed axiom audit for {module}")
        for listing in listings:
            axioms = {a.strip() for a in listing.split(",") if a.strip()}
            if not axioms <= {"propext", "Quot.sound", "Classical.choice"}:
                raise RuntimeError(f"Unexpected axioms: {axioms}")
        replay = subprocess.run([str(TOOLCHAIN / "leanchecker"), "-v", module],
                                cwd=LEAN, env=env, capture_output=True, text=True,
                                timeout=1800)
        log.extend([f"Kernel replay {module}; exit {replay.returncode}\n",
                    replay.stdout, replay.stderr])
        receipt.write_text("".join(log))
        if replay.returncode:
            raise RuntimeError(replay.stdout + replay.stderr)
        print(f"Compiled and kernel-replayed {module}", flush=True)
    for rel, expected in {**previous, **current}.items():
        if digest(ROOT / rel) != expected:
            raise RuntimeError(f"Source changed during checks: {rel}")
    log.extend([
        "PROVED IN LEAN: at least five unrestricted suffix gates after the recorded prefix.\n",
        "Intermediate gates and off-promise output behavior are unrestricted.\n",
        "The free family even grants arbitrary A-only Boolean functions.\n",
        "The general scalar quadratic-oracle rank equality is a written proof.\n",
        "The first-target-at-eight exclusion is a written proof, not a Lean endpoint.\n",
        "LowWeightProducts is an explicit premise only in the separate extraction module.\n",
        "UNPROVED: universal promise13, unrestricted pair14, matrix lower18.\n",
    ])
    receipt.write_text("".join(log))
    for rel in ARTIFACTS:
        current[rel] = digest(ROOT / rel)
    current[str(receipt.relative_to(ROOT))] = digest(receipt)
    current[str(Path(__file__).resolve().relative_to(ROOT))] = digest(Path(__file__))
    manifest = dict(
        date="2026-12-05", new_modules=MODULES,
        new_modules_clean_compiled_and_kernel_replayed=True,
        previous_module_sources_unchanged=len(previous),
        unrestricted_program_correlation_growth_lean_checked=True,
        actual_fixed_prefix_completion_matrices_checked=512,
        fixed_prefix_unrestricted_suffix_lower_bound=5,
        fixed_prefix_unrestricted_suffix_bound_lean_checked=True,
        fixed_prefix_four_gate_suffix_excluded=True,
        corrupted_inverse_witness_rejected=True,
        general_scalar_oracle_equality_written_proof=True,
        general_scalar_oracle_equality_fully_lean_formalized=False,
        all_first_target_at_eight_prefixes_excluded_written_proof=True,
        all_first_target_at_eight_prefixes_excluded_in_lean=False,
        quadratic_extraction_weight_premise_discharged_in_lean=False,
        global_three_correlation_inequality_proved=False,
        universal_unrestricted_promise13_proved=False,
        unrestricted_pair_lower14_proved=False,
        unconditional_matrix_lower18_proved=False,
        full_matrix_bounds=[17, 21],
        remaining_premise="BeyondStrassen.ThreeByThreeLower.PairZeroProductLower13",
        files=current)
    (ROOT / "certificates/compatible-completion-progress-manifest.json").write_text(
        json.dumps(manifest, indent=2) + "\n")
    print("All eight new modules compiled and kernel-replayed; matrix lower18 remains unproved.",
          flush=True)


if __name__ == "__main__":
    main()
