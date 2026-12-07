"""Fresh independent replay of the two exact active-core decision trees."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BIN = Path('/Users/marcospozzi/.elan/toolchains/leanprover--lean4---v4.36.0/bin')
MODULES = ['Restriction', 'Rank16ActiveTrees']


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    fresh = Path(tempfile.mkdtemp(prefix='rank16-active-trees-', dir='/private/tmp'))
    env = dict(os.environ, LEAN_PATH=str(fresh), PATH=f'{BIN}:{os.environ.get("PATH", "")}')
    sources = {f'lean/{m}.lean': sha(ROOT / 'lean' / f'{m}.lean') for m in MODULES}
    log = [f'Fresh build directory: {fresh}\n']
    for module in MODULES:
        source = (ROOT / 'lean' / f'{module}.lean').read_text()
        assert not re.search(r'\b(sorry|admit|native_decide|bv_decide)\b', source)
        assert not re.search(r'(?m)^\s*(?:private\s+)?axiom\b', source)
        build = subprocess.run([str(BIN / 'lean'), '-o', str(fresh / f'{module}.olean'),
                                f'{module}.lean'], cwd=ROOT / 'lean', env=env,
                               capture_output=True, text=True, timeout=60)
        assert build.returncode == 0, build.stdout + build.stderr
        log += [f'Compile {module}: {build.returncode}\n', build.stdout, build.stderr]
        for audit in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', build.stdout):
            assert {a.strip() for a in audit.split(',')} <= {'propext', 'Quot.sound'}
        replay = subprocess.run([str(BIN / 'leanchecker'), '-v', module],
                                cwd=ROOT / 'lean', env=env, capture_output=True,
                                text=True, timeout=60)
        assert replay.returncode == 0, replay.stdout + replay.stderr
        log += [f'Independent kernel replay {module}: {replay.returncode}\n',
                replay.stdout, replay.stderr]
    receipt = ROOT / 'experiments/rank16_decoders_lean_replay.txt'
    receipt.write_text(''.join(log))
    for name, expected in sources.items():
        assert sha(ROOT / name) == expected, f'Source changed during verification: {name}'
    sources[str(receipt.relative_to(ROOT))] = sha(receipt)
    sources[str(Path(__file__).relative_to(ROOT))] = sha(Path(__file__))
    result = dict(exact_core_programs_lean_checked=True,
                  all_decoder_preservation_lean_checked=True,
                  scalar_full_sum_identities_lean_checked=True,
                  independent_kernel_replay=True,
                  full_family_correlation_endpoint_lean_checked=False,
                  complete_raw_rank16_exclusion=False,
                  matrix_lower18_proved=False, files=sources)
    (ROOT / 'experiments/rank16_decoders_lean_manifest.json').write_text(
        json.dumps(result, indent=2) + '\n')
    print('Both active-core trees and full-sum identities independently kernel checked.')


if __name__ == '__main__':
    main()
