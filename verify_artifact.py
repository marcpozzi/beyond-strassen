"""Replay the matrix paper from the source and certificates in the unpacked artifact."""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(argv, *, cwd=ROOT, env=None):
    result = subprocess.run(argv, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise RuntimeError(f"{argv[0]} failed ({result.returncode})\n{result.stdout}")
    return result.stdout


def integrity():
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        expected, name = line.split("  ", 1)
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Checksum mismatch: {name}")


def lean_code(source):
    """Remove nested Lean comments, strings and line comments for the declaration audit."""
    tokens = re.compile(r'/\-|\-/|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
    out, pos, depth = [], 0, 0
    while pos < len(source):
        # Inside block comments strings and line comments have no special meaning.
        m = (re.search(r'/\-|\-/', source[pos:]) if depth else tokens.search(source, pos))
        if m is None:
            if depth:
                raise ValueError("Unterminated Lean comment")
            out.append(source[pos:])
            break
        start, end = m.span()
        if depth:
            start += pos
            end += pos
        token = source[start:end]
        if not depth:
            out.extend([source[pos:start], " "])
        if token == "/-":
            depth += 1
        elif token == "-/":
            depth -= 1
        pos = end
    return "".join(out)


def replay_lean(build, jobs):
    version = (LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    actual = run(["lean", "--version"], cwd=LEAN).strip()
    if f"version {version}," not in actual:
        raise RuntimeError(f"Expected Lean {version}, found {actual}")
    print(actual, flush=True)
    checker = Path(run(["lean", "--print-prefix"], cwd=LEAN).strip()) / "bin/leanchecker"
    env = dict(os.environ, LEAN_PATH=str(build))
    sources = {p.stem: lean_code(p.read_text()) for p in sorted(LEAN.glob("*.lean"))}
    forbidden = re.compile(r"\b(?:sorry|admit|native_decide|ofReduceBool|axiom|unsafe|extern|implemented_by)\b")
    deps = {}
    for name, code in sources.items():
        if forbidden.search(code):
            raise ValueError(f"Forbidden construct in {name}")
        deps[name] = [m for imp in re.findall(r"^import\s+([^\n]+)", code, re.M)
                      for m in imp.split() if m in sources]
    order = TopologicalSorter(deps)
    order.prepare()

    def check(name):
        output = run(["lean", "-o", str(build / f"{name}.olean"), f"{name}.lean"], cwd=LEAN, env=env)
        reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
        count = len(reports) + output.count("does not depend on any axioms")
        expected = len(re.findall(r"^\s*#print\s+axioms\s", sources[name], re.M))
        if count != expected or "uses 'sorry'" in output:
            raise ValueError(f"Incomplete declaration audit for {name}: {count} / {expected}")
        for report in reports:
            unknown = {a.strip() for a in report.split(",") if a.strip()} - ALLOWED
            if unknown:
                raise ValueError(f"Unexpected axioms in {name}: {unknown}")
        run([str(checker), "-v", name], cwd=LEAN, env=env)
        return count

    finished = reports = 0
    pending = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            for name in order.get_ready():
                pending[pool.submit(check, name)] = name
            done, _ = wait(pending, return_when=FIRST_COMPLETED)
            for future in done:
                name = pending.pop(future)
                reports += future.result()
                order.done(name)
                finished += 1
                print(f"[{finished}/{len(sources)}] compiled and replayed {name}", flush=True)
    print(f"Lean: {finished} modules, {reports} axiom reports.", flush=True)


def replay_computations(tmp, jobs):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    env.pop("PYTHONOPTIMIZE", None)
    py = sys.executable
    if not shutil.which("cadical"):
        raise RuntimeError("The complete test suite uses CaDiCaL. Install cadical or use --proofs-only.")
    tests = run([py, "-m", "unittest", "discover", "-s", "tests", "-p", "test_*.py", "-v"], env=env)
    if not re.search(r"Ran [1-9]\d* tests?", tests) or not tests.rstrip().endswith("OK"):
        raise RuntimeError(tests)
    print(tests.split("----------------------------------------------------------------------")[-1].strip(), flush=True)

    # Generators use paths relative to their own files. Regenerate in an isolated
    # copy so original bytes stay available for a direct comparison.
    for directory in ("experiments", "certificates", "lean"):
        shutil.copytree(ROOT / directory, tmp / directory)
    for script, flags in [("three_by_three_unconditional18_cert.py", ["--refresh"]),
                          ("three_by_three_lower19_sensitivity.py", ["--write"])]:
        run([py, str(tmp / "experiments" / script), *flags], cwd=tmp, env=env)
    for path in ("certificates/three-by-three-unconditional18-cert.json",
                 "lean/ThreeByThreeUnconditional18Elimination.lean", "lean/ThreeByThreeUnconditional18Cert.lean",
                 "certificates/three-by-three-lower19-sensitivity.json"):
        if (ROOT / path).read_bytes() != (tmp / path).read_bytes():
            raise ValueError(f"Regeneration mismatch: {path}")
    screen = run([py, "experiments/three_by_three_projected_ceiling.py"], env=env)
    if json.loads(screen) != json.loads((ROOT / "certificates/three-by-three-triple-screen.json").read_text()):
        raise ValueError("Three-output circuit screen mismatch")
    print("3x3 certificate, generated Lean, recurrence and seven circuit witnesses reproduced.", flush=True)

    witnesses = run([py, "experiments/independent_witness_verify.py"], env=env)
    if witnesses != (ROOT / "certificates/upper-all-510.txt").read_text():
        raise ValueError("Affine-hyperplane upper witness mismatch")
    results = tmp / "hyperplanes.json"
    run([py, "experiments/independent_all.py", "--jobs", str(jobs), "--output", str(results)], env=env)
    got = json.loads(results.read_text())
    expected = json.loads((ROOT / "certificates/independent-all.json").read_text())
    if (len(got["normals"]) != 255 or got["control"] != expected["control"]
            or got["normals"] != expected["normals"]):
        raise ValueError("Affine-hyperplane lower census mismatch")
    print("2x2 input restrictions: 510 upper witnesses and 255 normal-vector exclusions reproduced.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3, help="parallel workers (default: 3)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--proofs-only", action="store_true")
    mode.add_argument("--computations-only", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    integrity()
    print("Artifact checksums verified.", flush=True)
    with tempfile.TemporaryDirectory(prefix="matrix-replay-") as path:
        tmp = Path(path)
        if not args.computations_only:
            replay_lean(tmp, args.jobs)
        if not args.proofs_only:
            replay_computations(tmp, args.jobs)
    print("Verification passed.", flush=True)


if __name__ == "__main__":
    main()
