"""Replay the finite pencil reduction and bind the independent oracle receipt."""
import hashlib
import json
from pathlib import Path
import subprocess

ROOT=Path(__file__).resolve().parents[1]

def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    source=ROOT/'experiments/compatible_stress_six_pencil.cpp'
    binary='/private/tmp/compatible-stress-six-pencil'
    subprocess.run(['c++','-O3','-std=c++17',str(source),'-o',binary],check=True)
    result=json.loads(subprocess.check_output([binary],text=True))
    assert result=={'alternating_second_matrices':32768,'nonsingular_pencils':5760,
        'irreducible_cubic_counts':[2880,2880],'normal_planes_per_pencil':651,
        'zero_drop_planes_per_pencil':63,'zero_drop_planes':362880,
        'checked_bilinear_transports':362880}
    oracle_path=ROOT/'certificates/compatible-stress-oracle-six.json'
    oracle=json.loads(oracle_path.read_text())
    for name,expected in oracle['source_sha256'].items():assert digest(ROOT/name)==expected
    assert oracle['public_states']==6 and oracle['public_subsets_checked']==28
    assert oracle['required_oracle_gates']==5
    assert oracle['totals']['final_candidates']==736848
    names=['experiments/compatible_stress_six_pencil.cpp',
        'experiments/compatible_stress_six_check.py',
        'experiments/compatible_stress_six_findings.txt']
    receipt={'scope':'Compatible-completion rank inequality for k<=4 on at most6 inputs',
        'inequality':'min_e_d (rank(f+e*p)+rank(g+d*p)+rank(f+g+(e xor d)*p)) <= 4*k',
        'finite_pencil_reduction':result,'oracle_receipt_sha256':digest(oracle_path),
        'lean_formalized':False,'arbitrary_input_four_gate_bound_proved':False,
        'twelve_gate_bound_proved':False,
        'source_sha256':{name:digest(ROOT/name) for name in names}}
    (ROOT/'certificates/compatible-stress-six-complete.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt,indent=2))

if __name__=='__main__':main()
