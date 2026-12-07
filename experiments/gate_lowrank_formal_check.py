"""Freshly compile and independently replay the quadratic quotient bridges."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BIN = Path('/Users/marcospozzi/.elan/toolchains/leanprover--lean4---v4.36.0/bin')
MODULES = ['FirstTargetQuotient', 'FirstTargetQuotientTargets']


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    hashes = {f'lean/{m}.lean': sha(ROOT / 'lean' / f'{m}.lean') for m in MODULES}
    for rel in hashes:
        source = (ROOT / rel).read_text()
        assert not re.search(r'\b(sorry|admit|native_decide|bv_decide)\b', source), rel
        assert not re.search(r'(?m)^\s*(?:private\s+)?axiom\b', source), rel
    fresh = Path(tempfile.mkdtemp(prefix='first-target-quotient-', dir='/private/tmp'))
    env = dict(os.environ, LEAN_PATH=f'{fresh}:/private/tmp/bs17-build')
    receipt = ROOT / 'experiments/gate_lowrank_formal_lean.txt'
    log = [f'Fresh output: {fresh}\n']
    for module in MODULES:
        build = subprocess.run([str(BIN / 'lean'), '-o', str(fresh / f'{module}.olean'),
                                f'{module}.lean'], cwd=ROOT / 'lean', env=env,
                               capture_output=True, text=True, timeout=600)
        log.extend([f'Compile {module}: {build.returncode}\n', build.stdout, build.stderr])
        receipt.write_text(''.join(log))
        assert build.returncode == 0, build.stdout + build.stderr
        audits = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', build.stdout)
        assert audits
        for audit in audits:
            assert {s.strip() for s in audit.split(',')} <= {'propext', 'Quot.sound', 'Classical.choice'}
        replay = subprocess.run([str(BIN / 'leanchecker'), '-v', module],
                                cwd=ROOT / 'lean', env=env,
                                capture_output=True, text=True, timeout=600)
        log.extend([f'Kernel replay {module}: {replay.returncode}\n', replay.stdout, replay.stderr])
        receipt.write_text(''.join(log))
        assert replay.returncode == 0, replay.stdout + replay.stderr
        print(f'Compiled and kernel-replayed {module}', flush=True)
    for rel, digest in hashes.items():
        assert sha(ROOT / rel) == digest, f'Source changed during check: {rel}'
    log.append('The affine section and coordinate hypotheses remain explicit.\n')
    log.append('No gate-nine/ten/eleven exclusion or matrix lower18 is proved by these modules.\n')
    receipt.write_text(''.join(log))
    hashes['experiments/gate_lowrank_formal_lean.txt'] = sha(receipt)
    hashes['experiments/gate_lowrank_formal_check.py'] = sha(Path(__file__))
    manifest = dict(new_modules=MODULES, freshly_compiled_and_kernel_replayed=True,
                    actual_target_quadratic_bridge=True,
                    affine_section_and_constant_completion=True,
                    raw_rank_geometric_section_existence_formalized=False,
                    first_target_case_exclusion_proved=False,
                    unconditional_matrix_lower18_proved=False, files=hashes)
    (ROOT / 'experiments/gate_lowrank_formal_manifest.json').write_text(
        json.dumps(manifest, indent=2) + '\n')


if __name__ == '__main__':
    main()
