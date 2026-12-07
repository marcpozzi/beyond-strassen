"""Freshly compile and independently replay the first-target proof modules.

The written gate-nine exclusion is not silently treated as a Lean theorem.
The previously checked 48 Lean sources remain pinned and unchanged.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
CACHE = Path('/private/tmp/bs17-build')
TOOLCHAIN = Path('/Users/marcospozzi/.elan/toolchains/leanprover--lean4---v4.36.0/bin')
MODULES = [
    'FirstTargetFourierLattice', 'FirstTargetFullCubeLattice',
    'FirstTargetNineSpectrum', 'FirstTargetElevenFresh',
    'FirstTargetGlobalReverseMass', 'FirstTargetReverseSemantics',
    'FirstTargetEightSaturation',
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    previous = {}
    for name in ['three-by-three-lean18-conditional-manifest.json',
                 'pair-inequality-progress-manifest.json',
                 'pair-promise13-progress-manifest.json',
                 'pair-interacting-progress-manifest.json',
                 'compatible-completion-progress-manifest.json']:
        data = json.loads((ROOT / 'certificates' / name).read_text())
        for rel, expected in data['files'].items():
            if rel.endswith('.lean'):
                if rel in previous and previous[rel] != expected:
                    raise RuntimeError(f'Inconsistent prior source hash: {rel}')
                previous[rel] = expected
    if len(previous) != 48:
        raise RuntimeError(f'Expected 48 prior modules, got {len(previous)}')
    for rel, expected in previous.items():
        if digest(ROOT / rel) != expected:
            raise RuntimeError(f'Previously checked source changed: {rel}')
    current = {f'lean/{m}.lean': digest(LEAN / f'{m}.lean') for m in MODULES}
    for rel in current:
        source = (ROOT / rel).read_text()
        if re.search(r'\b(sorry|admit|native_decide|bv_decide)\b', source):
            raise RuntimeError(f'Disallowed proof escape in {rel}')
        if re.search(r'(?m)^\s*(?:private\s+)?axiom\b', source):
            raise RuntimeError(f'New axiom in {rel}')
    fresh = Path(tempfile.mkdtemp(prefix='first-target-replay-', dir='/private/tmp'))
    env = dict(os.environ, LEAN_PATH=f'{fresh}:{CACHE}')
    receipt = ROOT / 'certificates/first-target-lean-replay.txt'
    log = ['All 48 previously pinned Lean sources are unchanged.\n',
           f'Fresh output directory: {fresh}\n']
    for module in MODULES:
        print(f'Compiling {module}', flush=True)
        build = subprocess.run([str(TOOLCHAIN / 'lean'), '-o',
                                str(fresh / f'{module}.olean'), f'{module}.lean'],
                               cwd=LEAN, env=env, capture_output=True, text=True,
                               timeout=1800)
        log.extend([f'Compile {module}; exit {build.returncode}\n', build.stdout, build.stderr])
        receipt.write_text(''.join(log))
        if build.returncode:
            raise RuntimeError(build.stdout + build.stderr)
        listings = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', build.stdout)
        if not listings:
            raise RuntimeError(f'Missing printed axiom audit: {module}')
        for listing in listings:
            axioms = {a.strip() for a in listing.split(',') if a.strip()}
            if not axioms <= {'propext', 'Classical.choice', 'Quot.sound'}:
                raise RuntimeError(f'Unexpected axioms: {axioms}')
        replay = subprocess.run([str(TOOLCHAIN / 'leanchecker'), '-v', module],
                                cwd=LEAN, env=env, capture_output=True, text=True,
                                timeout=1800)
        log.extend([f'Kernel replay {module}; exit {replay.returncode}\n',
                    replay.stdout, replay.stderr])
        receipt.write_text(''.join(log))
        if replay.returncode:
            raise RuntimeError(replay.stdout + replay.stderr)
        print(f'Compiled and kernel-replayed {module}', flush=True)
    for rel, expected in {**previous, **current}.items():
        if digest(ROOT / rel) != expected:
            raise RuntimeError(f'Source changed during verification: {rel}')
    log.extend([
        'The complete first-nine raw-rank18 exclusion is a WRITTEN proof, not a Lean endpoint.\n',
        'The three-quarter fan classification remains a written proof.\n',
        'First-nine raw ranks16/17 and first-ten/eleven exclusions remain unresolved.\n',
        'UNPROVED: universal promise13, unrestricted pair14, matrix lower18.\n',
    ])
    receipt.write_text(''.join(log))
    artifacts = sorted((ROOT / 'experiments').glob('first_target*'))
    artifacts += sorted((ROOT / 'certificates').glob('first-target*'))
    manifest_path = ROOT / 'certificates/first-target-progress-manifest.json'
    for path in artifacts:
        if path.is_file() and path != manifest_path:
            current[str(path.relative_to(ROOT))] = digest(path)
    manifest = dict(
        date='2026-12-05', new_modules=MODULES,
        new_modules_clean_compiled_and_kernel_replayed=True,
        previous_lean_sources_unchanged=48,
        actual_program_reverse_mass_bound_lean_checked=True,
        saturation_preserves_every_original_decoder_lean_checked=True,
        eighteen_input_nine_gate_fourier_lattice_lean_checked=True,
        integer_parseval_rigidity_lean_checked=True,
        fresh_two_direction_last_gate_rigidity_lean_checked=True,
        first_target_nine_rank_preserving_excluded_written_proof=True,
        first_target_nine_raw_rank18_rank_drop_excluded_written_proof=True,
        complete_first_target_nine_exclusion_lean_checked=False,
        first_target_nine_raw_ranks16_17_excluded=False,
        first_target_ten_excluded=False,
        first_target_eleven_excluded=False,
        local_coherent_correlation_update_refuted=True,
        global_three_correlation_inequality_proved=False,
        universal_unrestricted_promise13_proved=False,
        unrestricted_pair_lower14_proved=False,
        unconditional_matrix_lower18_proved=False,
        full_matrix_bounds=[17, 21],
        remaining_premise='BeyondStrassen.ThreeByThreeLower.PairZeroProductLower13',
        files=current)
    manifest_path.write_text(json.dumps(manifest, indent=2) + '\n')
    print('All new modules independently replayed. Matrix lower18 remains unproved.', flush=True)


if __name__ == '__main__':
    main()
