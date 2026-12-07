"""Fresh compilation and independent replay for the low-raw-rank follow-up.

Prior source hashes are checked, not silently replaced. No full gate-nine,
ten, eleven, or eighteen-gate exclusion is asserted by this verification.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BIN = Path('/Users/marcospozzi/.elan/toolchains/leanprover--lean4---v4.36.0/bin')
NEW = ['FirstTargetQuotient', 'FirstTargetQuotientTargets',
       'FirstTargetElevenOneFresh', 'FirstTargetFixedPrefixSharp',
       'FirstTargetDependentExtras', 'FirstTargetFixedNonlinear']
MODULES = ['FirstTargetGlobalReverseMass', 'FirstTargetReverseSemantics'] + NEW


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    previous = {}
    for name in ['three-by-three-lean18-conditional-manifest.json',
                 'pair-inequality-progress-manifest.json',
                 'pair-promise13-progress-manifest.json',
                 'pair-interacting-progress-manifest.json',
                 'compatible-completion-progress-manifest.json',
                 'first-target-progress-manifest.json']:
        data = json.loads((ROOT / 'certificates' / name).read_text())
        for rel, expected in data['files'].items():
            if rel.endswith('.lean'):
                if rel in previous and previous[rel] != expected:
                    raise RuntimeError(f'Conflicting prior hashes: {rel}')
                previous[rel] = expected
    assert len(previous) == 55, len(previous)
    for rel, expected in previous.items():
        assert sha(ROOT / rel) == expected, f'Prior source changed: {rel}'
    current = {f'lean/{m}.lean': sha(ROOT / 'lean' / f'{m}.lean') for m in MODULES}
    for rel in current:
        source = (ROOT / rel).read_text()
        assert not re.search(r'\b(sorry|admit|native_decide|bv_decide)\b', source), rel
        assert not re.search(r'(?m)^\s*(?:private\s+)?axiom\b', source), rel
    fresh = Path(tempfile.mkdtemp(prefix='lowrank-gate-replay-', dir='/private/tmp'))
    env = dict(os.environ, LEAN_PATH=f'{fresh}:/private/tmp/bs17-build')
    receipt = ROOT / 'certificates/lowrank-gate-lean-replay.txt'
    log = ['All 55 prior pinned Lean sources are unchanged.\n',
           f'Fresh compilation directory: {fresh}\n']
    for module in MODULES:
        print(f'Compiling {module}', flush=True)
        build = subprocess.run([str(BIN / 'lean'), '-o', str(fresh / f'{module}.olean'),
                                f'{module}.lean'], cwd=ROOT / 'lean', env=env,
                               capture_output=True, text=True, timeout=1800)
        log += [f'Compile {module}: {build.returncode}\n', build.stdout, build.stderr]
        receipt.write_text(''.join(log))
        assert build.returncode == 0, build.stdout + build.stderr
        audits = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', build.stdout)
        assert audits, module
        for audit in audits:
            assert {a.strip() for a in audit.split(',')} <= {
                'propext', 'Classical.choice', 'Quot.sound'}, audit
        replay = subprocess.run([str(BIN / 'leanchecker'), '-v', module],
                                cwd=ROOT / 'lean', env=env, capture_output=True,
                                text=True, timeout=1800)
        log += [f'Kernel replay {module}: {replay.returncode}\n', replay.stdout, replay.stderr]
        receipt.write_text(''.join(log))
        assert replay.returncode == 0, replay.stdout + replay.stderr
        print(f'Compiled and kernel-replayed {module}', flush=True)
    for rel, expected in {**previous, **current}.items():
        assert sha(ROOT / rel) == expected, f'Source changed during verification: {rel}'
    log += ['The actual fixed-prefix nonlinear-family suffix exclusions are checked.\n',
            'The full low-raw-rank classification and gates ten/eleven remain open.\n',
            'UNPROVED: universal promise13, unrestricted pair14, matrix lower18.\n']
    receipt.write_text(''.join(log))
    current['certificates/lowrank-gate-lean-replay.txt'] = sha(receipt)
    for pattern in ['lowrank_gate*', 'gate9_lowrank*', 'gate_lowrank_formal*', 'gates10_11*']:
        for path in sorted((ROOT / 'experiments').glob(pattern)):
            if path.is_file():
                current[str(path.relative_to(ROOT))] = sha(path)
    for path in sorted((ROOT / 'certificates').glob('gate9-lowrank-*.json')):
        current[str(path.relative_to(ROOT))] = sha(path)
    manifest = dict(
        date='2026-12-05', new_modules=NEW,
        newly_compiled_dependency_modules=MODULES[:2],
        fresh_compilation_and_independent_kernel_replay=True,
        prior_pinned_lean_sources_unchanged=55,
        original_pair_fixed_prefix_dependent_extra_exclusion_lean_checked=True,
        original_pair_fixed_prefix_switched_family_exclusion_lean_checked=True,
        sharp_weighted_free_correlation_bound=12288,
        five_gate_fixed_prefix_suffix_saturation_lean_checked=True,
        first_nine_lowrank_forward_fans_excluded_written_proof=True,
        first_nine_raw_rank17_excluded_written_proof=True,
        first_nine_raw_rank17_exclusion_lean_checked=False,
        first_nine_decoderwise_affine_switch_class_excluded_written_proof=True,
        entire_twelve_gate_single_source_fans_excluded_written_proof=True,
        complete_first_nine_lowrank_exclusion=False,
        first_nine_raw_rank16_excluded=False,
        first_target_ten_excluded=False, first_target_eleven_excluded=False,
        universal_promise13_proved=False, unrestricted_pair14_proved=False,
        unconditional_matrix_lower18_proved=False, full_matrix_bounds=[17, 21],
        files=current)
    (ROOT / 'certificates/lowrank-gate-progress-manifest.json').write_text(
        json.dumps(manifest, indent=2) + '\n')
    print('New family exclusions replayed; unrestricted matrix lower18 remains unproved.', flush=True)


if __name__ == '__main__':
    main()
