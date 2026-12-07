"""Fresh compile and independent kernel replay for the nonadjacent follow-up.

The general classification and rank/correlation bridges remain written
proofs. This checker does not certify an unconditional matrix lower18.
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
NEW = ['NonadjacentPeel', 'FanGroupCompression', 'NonlinearDummyFiber',
       'NonlinearDummyPrefix', 'PairInversePencil', 'CommonPrivateProduct',
       'AuxiliaryPairErasure']
DEPENDENCIES = ['Restriction', 'BooleanPolynomialNormalize', 'FirstTargetQuotient',
                'PrivateVariables', 'GuardedErasure',
                'CompatibleGlobalDualNorm', 'CompatibleBilinearCorrelation',
                'CompatibleLinearCertificates', 'ThreeByThreeLowerCore',
                'ThreeByThreeLowerModel']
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
                 'lowrank-gate-progress-manifest.json',
                 'rank16-progress-manifest.json']:
        data = json.loads((ROOT / 'certificates' / name).read_text())
        for rel, expected in data['files'].items():
            if rel.endswith('.lean'):
                assert rel not in previous or previous[rel] == expected, rel
                previous[rel] = expected
    assert len(previous) == 66, len(previous)
    for rel, expected in previous.items():
        assert sha(ROOT / rel) == expected, f'Prior source changed: {rel}'
    current = {f'lean/{m}.lean': sha(ROOT / 'lean' / f'{m}.lean') for m in MODULES}
    for rel in current:
        source = (ROOT / rel).read_text()
        assert not re.search(r'\b(sorry|admit|native_decide|bv_decide)\b', source), rel
        assert not re.search(r'(?m)^\s*(?:private\s+)?axiom\b', source), rel
    fresh = Path(tempfile.mkdtemp(prefix='nonadjacent-replay-', dir='/private/tmp'))
    env = dict(os.environ, LEAN_PATH=f'{fresh}:/private/tmp/bs17-build')
    receipt = ROOT / 'certificates/nonadjacent-progress-lean-replay.txt'
    log = ['All 66 prior pinned Lean sources are unchanged.\n',
           f'Fresh compilation directory: {fresh}\n',
           'Other unchanged imports: existing checked /private/tmp/bs17-build cache.\n']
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
    log += ['Common-private-product elimination is an unconditional checked circuit theorem.\n',
            'The actual inverse-polar images have checked independence for all nonzero normals.\n',
            'Gate-nine classification and later branch exclusions remain written mathematics.\n',
            'OPEN: unrestricted gates ten/eleven and full Lean matrix lower eighteen.\n']
    receipt.write_text(''.join(log))
    current['certificates/nonadjacent-progress-lean-replay.txt'] = sha(receipt)
    for path in sorted((ROOT / 'experiments').glob('nonadjacent_*')):
        if path.is_file() and path.suffix in {'.txt', '.py', '.cpp', '.json'}:
            current[str(path.relative_to(ROOT))] = sha(path)
    manifest = dict(
        date='2026-12-05', new_modules=NEW,
        freshly_compiled_dependency_modules=DEPENDENCIES,
        fresh_compilation_and_independent_kernel_replay=True,
        prior_pinned_lean_sources_unchanged=66,
        exact_signal_preserving_peel_lean_checked=True,
        two_group_full_xor_compression_lean_checked=True,
        nonlinear_fiber_actual_paid_prefix_transfer_lean_checked=True,
        actual_pair_inverse_images_independent_for_all_nonzero_normals_lean_checked=True,
        common_private_product_all_targets_elimination_lean_checked=True,
        private_section_zero_guard_pair_transport_lean_checked=True,
        first_nine_raw_rank16_nonadjacent_excluded_written_proof=True,
        complete_first_nine_raw_rank16_exclusion_written_proof=True,
        complete_first_nine_exclusion_written_proof=True,
        complete_first_nine_exclusion_lean_checked=False,
        first_ten_nonsingular_global_quadratic_readout_excluded_written_proof=True,
        full_cube_eleven_first_ten_raw17_excluded_written_proof=True,
        full_cube_eleven_first_ten_raw16_last_increment2_excluded_written_proof=True,
        full_cube_eleven_first_ten_raw16_excluded_written_proof=True,
        actual_hyperplane_pair_lower12_written_proof=True,
        actual_hyperplane_pair_lower12_lean_checked=False,
        regular_rank12_pair_lower9_written_proof=True,
        full_cube_eleven_first_ten_raw16_last_increment0_excluded_written_proof=True,
        full_cube_eleven_first_ten_raw16_last_increment1_excluded_written_proof=True,
        first_target_ten_excluded=False, first_target_eleven_excluded=False,
        universal_promise13_proved=False, unrestricted_pair14_proved=False,
        unconditional_matrix_lower18_proved=False, full_matrix_bounds=[17,21],
        files=current)
    (ROOT / 'certificates/nonadjacent-progress-manifest.json').write_text(
        json.dumps(manifest, indent=2) + '\n')
    print('Seven new modules checked; the unrestricted eighteen-gate endpoint remains open.', flush=True)


if __name__ == '__main__':
    main()
