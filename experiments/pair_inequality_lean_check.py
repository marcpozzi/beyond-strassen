"""Replay the new pair investigation without asserting the missing lower bound.

Requires the previously checked dependency cache in /private/tmp/bs17-build.
All 27 pinned source hashes are checked before reuse. New modules are compiled
into a fresh temporary directory and independently replayed by leanchecker.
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
OLD_CACHE = Path("/private/tmp/bs17-build")
TOOLCHAIN = Path("/Users/marcospozzi/.elan/toolchains/leanprover--lean4---v4.36.0/bin")
MODULES = ["QuadraticPairUnrestricted", "QuadraticPairPromise",
           "QuadraticScalarSurplusIdentity", "PairRestrictionUpper12", "PairUpper14"]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    old = json.loads((ROOT / "certificates/three-by-three-lean18-conditional-manifest.json").read_text())
    for module in old["proof_modules"]:
        rel = f"lean/{module}.lean"
        if digest(ROOT / rel) != old["files"][rel]:
            raise RuntimeError(f"Pinned dependency changed: {rel}")
    if not OLD_CACHE.is_dir():
        raise RuntimeError("Run experiments/three_by_three_lean18_build.sh first")
    files = {f"lean/{m}.lean": digest(LEAN / f"{m}.lean") for m in MODULES}
    for rel in files:
        source = (ROOT / rel).read_text()
        if re.search(r"\b(sorry|admit|native_decide|bv_decide)\b", source):
            raise RuntimeError(f"Disallowed proof escape in {rel}")
        if re.search(r"(?m)^\s*(?:private\s+)?axiom\b", source):
            raise RuntimeError(f"New axiom in {rel}")
    outdir = Path(tempfile.mkdtemp(prefix="pair-inequality-replay-", dir="/private/tmp"))
    env = dict(os.environ, LEAN_PATH=f"{outdir}:{OLD_CACHE}")
    log = ["Verified unchanged source hashes for all 27 previously replayed dependencies.\n"]
    for module in MODULES:
        command = [str(TOOLCHAIN / "lean"), "-o", str(outdir / f"{module}.olean"), f"{module}.lean"]
        result = subprocess.run(command, cwd=LEAN, env=env, capture_output=True, text=True, check=True)
        log.extend([f"Compiled {module}\n", result.stdout, result.stderr])
        for listing in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", result.stdout):
            axioms = {x.strip() for x in listing.split(",") if x.strip()}
            if not axioms <= {"propext", "Quot.sound", "Classical.choice"}:
                raise RuntimeError(f"Unexpected axioms in {module}: {axioms}")
        replay = subprocess.run([str(TOOLCHAIN / "leanchecker"), "-v", module],
                                cwd=LEAN, env=env, capture_output=True, text=True, check=True)
        log.extend([replay.stdout, replay.stderr])
        print(f"Compiled and kernel-replayed {module}", flush=True)
    for rel, expected in files.items():
        if digest(ROOT / rel) != expected:
            raise RuntimeError(f"Source changed during replay: {rel}")
    for module in old["proof_modules"]:
        rel = f"lean/{module}.lean"
        if digest(ROOT / rel) != old["files"][rel]:
            raise RuntimeError(f"Dependency changed during replay: {rel}")
    log.append("UNPROVED: the unrestricted pair inequality, pair lower14, and unconditional matrix lower18.\n")
    receipt = ROOT / "certificates/pair-inequality-lean-replay.txt"
    receipt.write_text("".join(log))
    files[str(Path(__file__).resolve().relative_to(ROOT))] = digest(Path(__file__))
    files[str(receipt.relative_to(ROOT))] = digest(receipt)
    result = dict(
        date="2026-12-05", new_modules=MODULES,
        new_modules_clean_compiled_and_kernel_replayed=True,
        preserved_previously_replayed_module_count=27,
        specific_pair_unrestricted_lower=10, specific_pair_unrestricted_upper=14,
        specific_pair_depth_one_exact=14,
        full_matrix_unrestricted_lower=17, full_matrix_upper=21,
        unrestricted_pair_inequality_proved=False,
        unrestricted_pair_lower14_proved=False,
        unconditional_matrix_lower18_proved=False,
        remaining_promise_premise="BeyondStrassen.ThreeByThreeLower.PairZeroProductLower13",
        scope="The implication from this promise premise to matrix lower18 is checked; the premise is not proved.",
        files=files)
    (ROOT / "certificates/pair-inequality-progress-manifest.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
