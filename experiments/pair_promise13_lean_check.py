"""Freshly compile and replay the new zero-set proof work.

The output deliberately records the missing universal promise13 premise.
Previously replayed dependencies are reused after their source hashes match
both existing manifests; the five new modules use a fresh output directory.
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
MODULES = ["PrivateVariablesAffineSpan", "ZeroProductCompletion",
           "pair_promise13_restriction_rebase", "PairPromiseSingleHiddenIdentity",
           "PairPromisePublicLower10"]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    previous = {}
    for name in ["three-by-three-lean18-conditional-manifest.json",
                 "pair-inequality-progress-manifest.json"]:
        data = json.loads((ROOT / "certificates" / name).read_text())
        previous.update({p: h for p, h in data["files"].items() if p.endswith(".lean")})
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
    fresh = Path(tempfile.mkdtemp(prefix="pair-promise13-replay-", dir="/private/tmp"))
    env = dict(os.environ, LEAN_PATH=f"{fresh}:{CACHE}")
    log = [f"Verified pinned sources for {len(previous)} previously replayed Lean modules.\n"]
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
    log.append("Verified: unrestricted pair lower10 for the two A-only representatives.\n")
    log.append("UNPROVED: universal unrestricted promise13, full pair lower14, matrix lower18.\n")
    receipt = ROOT / "certificates/pair-promise13-lean-replay.txt"
    receipt.write_text("".join(log))
    current[str(receipt.relative_to(ROOT))] = digest(receipt)
    current[str(Path(__file__).resolve().relative_to(ROOT))] = digest(Path(__file__))
    for rel in ["experiments/pair_promise13_restriction_findings.md",
                "experiments/pair_promise13_countermodel_normalform.txt",
                "certificates/pair-promise13-restriction-orbits.json",
                "certificates/pair-promise13-restriction-suffix.json",
                "experiments/pair_promise13_structure_small_results.json",
                "experiments/pair_promise13_structure_ideal_sat_results.json"]:
        current[rel] = digest(ROOT / rel)
    manifest = dict(
        date="2026-12-05", new_modules=MODULES,
        new_modules_clean_compiled_and_kernel_replayed=True,
        previous_module_sources_unchanged=len(previous),
        unrestricted_A_only_representative_pair_lower=10,
        unrestricted_A_only_representative_scalar_lower=9,
        exact_promise_extension_semantics_lean_checked=True,
        affine_operand_rebasing_lean_checked=True,
        single_hidden_gate_identities_lean_checked=True,
        single_hidden_normal_form_fully_lean_formalized=False,
        nine_orbit_classification_fully_lean_formalized=False,
        universal_unrestricted_promise13_proved=False,
        unrestricted_pair_lower14_proved=False,
        unconditional_matrix_lower18_proved=False,
        full_matrix_bounds=[17, 21],
        remaining_premise="BeyondStrassen.ThreeByThreeLower.PairZeroProductLower13",
        files=current)
    (ROOT / "certificates/pair-promise13-progress-manifest.json").write_text(
        json.dumps(manifest, indent=2) + "\n")


if __name__ == "__main__":
    main()
