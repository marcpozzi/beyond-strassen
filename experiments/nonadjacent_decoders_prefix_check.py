"""Fresh kernel replay for the actual-prefix nonlinear-fiber transfer."""
from pathlib import Path
import os,re,json,hashlib,tempfile,subprocess
ROOT=Path(__file__).resolve().parents[1]
BIN=Path('/Users/marcospozzi/.elan/toolchains/leanprover--lean4---v4.36.0/bin')
MODULES=['Restriction','CompatibleGlobalDualNorm','BooleanPolynomialNormalize','NonlinearDummyFiber','NonlinearDummyPrefix']
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
 fresh=Path(tempfile.mkdtemp(prefix='nonlinear-prefix-',dir='/private/tmp'))
 env=dict(os.environ,LEAN_PATH=str(fresh),PATH=f'{BIN}:{os.environ.get("PATH", "")}')
 files={f'lean/{m}.lean':sha(ROOT/'lean'/f'{m}.lean') for m in MODULES}
 log=[f'Fresh replay directory: {fresh}\n']
 for m in MODULES:
  source=(ROOT/'lean'/f'{m}.lean').read_text()
  assert not re.search(r'\b(sorry|admit|native_decide|bv_decide)\b',source)
  assert not re.search(r'(?m)^\s*(?:private\s+)?axiom\b',source)
  build=subprocess.run([str(BIN/'lean'),'-o',str(fresh/f'{m}.olean'),f'{m}.lean'],cwd=ROOT/'lean',env=env,capture_output=True,text=True,timeout=60)
  assert build.returncode==0,build.stdout+build.stderr
  for audit in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',build.stdout):
   assert {x.strip() for x in audit.split(',')}<={'propext','Quot.sound','Classical.choice'}
  replay=subprocess.run([str(BIN/'leanchecker'),'-v',m],cwd=ROOT/'lean',env=env,capture_output=True,text=True,timeout=60)
  assert replay.returncode==0,replay.stdout+replay.stderr
  log += [f'Compile {m}: {build.returncode}\n',build.stdout,build.stderr,f'Independent kernel replay {m}: {replay.returncode}\n',replay.stdout,replay.stderr]
 for name,expected in files.items():assert sha(ROOT/name)==expected
 receipt=ROOT/'experiments/nonadjacent_decoders_prefix_replay.txt';receipt.write_text(''.join(log))
 files[str(receipt.relative_to(ROOT))]=sha(receipt);files[str(Path(__file__).relative_to(ROOT))]=sha(Path(__file__))
 result=dict(actual_prefix_pays_for_helper=True,one_gate_saved_on_each_nonlinear_fiber=True,all_original_decoders_retained=True,all_precritical_decoders_retained=True,fresh_independent_kernel_replay=True,radical_rank_geometry_formalized=False,nine_gate_classification_formalized=False,full_eighteen_gate_bound_proved=False,files=files)
 (ROOT/'experiments/nonadjacent_decoders_prefix_manifest.json').write_text(json.dumps(result,indent=2)+'\n')
 print('Actual-prefix nonlinear-fiber transfer freshly compiled and kernel replayed.')
if __name__=='__main__':main()
