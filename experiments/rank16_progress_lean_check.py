"""Fresh compile/replay of the new rank-sixteen partial results.

Previously checked source hashes remain fixed. The remaining imports come
from the existing checked dependency cache, as in the previous verifier.
No complete gate-nine, ten, eleven, or matrix-eighteen theorem is asserted.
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
NEW = ['Rank16ActiveTrees', 'Rank16NestedOracle', 'Rank16FixedCores',
       'LateTargetsTwoSources', 'SmallQuadraticProduct']
DEPENDENCIES = ['Restriction', 'BooleanPolynomialNormalize',
                'FirstTargetGlobalReverseMass', 'CompatibleGlobalDualNorm',
                'FirstTargetReverseSemantics', 'FirstTargetDependentExtras',
                'FirstTargetFixedPrefixSharp', 'FirstTargetFixedNonlinear']
MODULES = DEPENDENCIES + NEW


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    previous = {}
    for name in ['three-by-three-lean18-conditional-manifest.json',
                 'pair-inequality-progress-manifest.json',
                 'pair-promise13-progress-manifest.json',
                 'pair-interacting-progress-manifest.json',
                 'compatible-completion-progress-manifest.json',
                 'first-target-progress-manifest.json',
                 'lowrank-gate-progress-manifest.json']:
        data = json.loads((ROOT / 'certificates' / name).read_text())
        for rel, expected in data['files'].items():
            if rel.endswith('.lean'):
                assert rel not in previous or previous[rel] == expected, rel
                previous[rel] = expected
    assert len(previous) == 61, len(previous)
    for rel, expected in previous.items():
        assert sha(ROOT / rel) == expected, f'Prior source changed: {rel}'
    current = {f'lean/{m}.lean': sha(ROOT / 'lean' / f'{m}.lean') for m in MODULES}
    for rel in current:
        source = (ROOT / rel).read_text()
        assert not re.search(r'\b(sorry|admit|native_decide|bv_decide)\b', source), rel
        assert not re.search(r'(?m)^\s*(?:private\s+)?axiom\b', source), rel
    fresh = Path(tempfile.mkdtemp(prefix='rank16-progress-replay-', dir='/private/tmp'))
    env = dict(os.environ, LEAN_PATH=f'{fresh}:/private/tmp/bs17-build')
    receipt = ROOT / 'certificates/rank16-progress-lean-replay.txt'
    log = ['All 61 prior pinned Lean sources are unchanged.\n',
           f'Fresh compilation directory: {fresh}\n',
           'Unchanged other dependencies: existing checked /private/tmp/bs17-build cache.\n']
    for module in MODULES:
        print(f'Compiling {module}', flush=True)
        build = subprocess.run([str(BIN / 'lean'), '-o', str(fresh / f'{module}.olean'),
                                f'{module}.lean'], cwd=ROOT / 'lean', env=env,
                               capture_output=True, text=True, timeout=1800)
        log += [f'Compile {module}: {build.returncode}\n', build.stdout, build.stderr]
        receipt.write_text(''.join(log))
        assert build.returncode == 0, build.stdout + build.stderr
        audits = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', build.stdout)
        assert audits or 'does not depend on any axioms' in build.stdout, module
        for audit in audits:
            assert {a.strip() for a in audit.split(',')} <= {
                'propext', 'Classical.choice', 'Quot.sound'}, audit
        replay = subprocess.run([str(BIN / 'leanchecker'), '-v', module],
                                cwd=ROOT / 'lean', env=env, capture_output=True,
                                text=True, timeout=1800)
        log += [f'Independent kernel replay {module}: {replay.returncode}\n',
                replay.stdout, replay.stderr]
        receipt.write_text(''.join(log))
        assert replay.returncode == 0, replay.stdout + replay.stderr
        print(f'Compiled and independently replayed {module}', flush=True)
    for rel, expected in {**previous, **current}.items():
        assert sha(ROOT / rel) == expected, f'Source changed during verification: {rel}'
    log += ['Actual fixed-core q174 suffix lower bounds are kernel checked.\n',
            'General one-zero classification and independent-source exclusion are written proofs.\n',
            'OPEN: general two-one pattern, gates ten/eleven, matrix lower eighteen.\n']
    receipt.write_text(''.join(log))
    current['certificates/rank16-progress-lean-replay.txt'] = sha(receipt)
    for pattern in ['rank16_*', 'late_targets_*']:
        for path in sorted((ROOT / 'experiments').glob(pattern)):
            if path.is_file() and path.suffix in {'.txt', '.py', '.cpp', '.json'}:
                current[str(path.relative_to(ROOT))] = sha(path)
    manifest = dict(
        date='2026-12-05', new_modules=NEW,
        freshly_compiled_dependency_modules=DEPENDENCIES,
        fresh_compilation_and_independent_kernel_replay=True,
        prior_pinned_lean_sources_unchanged=61,
        original_pair_two_fixed_active_cores_suffix_lower_four_lean_checked=True,
        nested_product_switched_family_bound_lean_checked=True,
        active_core_decoder_preserving_trees_lean_checked=True,
        two_source_decoder_algebra_lean_checked=True,
        three_variable_quadratic_one_product_lean_checked=True,
        first_nine_raw_rank16_one_zero_pattern_excluded_written_proof=True,
        first_nine_raw_rank16_one_zero_exclusion_lean_checked=False,
        first_nine_raw_rank16_adjacent_two_one_excluded_written_proof=True,
        first_nine_raw_rank16_adjacent_two_one_exclusion_lean_checked=False,
        first_nine_raw_rank16_nonadjacent_two_one_excluded=False,
        padded_three_gate_core_excluded_written_proof=True,
        entire_twelve_gate_independent_source_depth_two_excluded_written_proof=True,
        entire_twelve_gate_two_source_intersecting_planes_excluded_written_proof=True,
        general_two_one_raw_increment_pattern_excluded=False,
        complete_first_nine_raw_rank16_exclusion=False,
        first_target_ten_excluded=False, first_target_eleven_excluded=False,
        universal_promise13_proved=False, unrestricted_pair14_proved=False,
        unconditional_matrix_lower18_proved=False, full_matrix_bounds=[17, 21],
        files=current)
    (ROOT / 'certificates/rank16-progress-manifest.json').write_text(
        json.dumps(manifest, indent=2) + '\n')
    print('New restricted exclusions replayed; unrestricted lower eighteen remains unproved.', flush=True)


if __name__ == '__main__':
    main()
