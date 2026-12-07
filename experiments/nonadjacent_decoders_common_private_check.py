"""Fresh kernel replay of unconditional common-private-product elimination."""
from pathlib import Path
import os,re,json,hashlib,tempfile,subprocess
ROOT=Path(__file__).resolve().parents[1]
BIN=Path('/Users/marcospozzi/.elan/toolchains/leanprover--lean4---v4.36.0/bin')
MODULES=['Restriction','FirstTargetQuotient','CommonPrivateProduct']
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 fresh=Path(tempfile.mkdtemp(prefix='common-private-product-',dir='/private/tmp'))
 env=dict(os.environ,LEAN_PATH=str(fresh),PATH=f'{BIN}:{os.environ.get("PATH", "")}')
 files={f'lean/{m}.lean':sha(ROOT/'lean'/f'{m}.lean') for m in MODULES}
 log=[f'Fresh replay directory: {fresh}\n']
 for m in MODULES:
  source=(ROOT/'lean'/f'{m}.lean').read_text()
  assert not re.search(r'\b(sorry|admit|native_decide|bv_decide)\b',source)
  assert not re.search(r'(?m)^\s*(?:private\s+)?axiom\b',source)
  build=subprocess.run([str(BIN/'lean'),'-o',str(fresh/f'{m}.olean'),f'{m}.lean'],cwd=ROOT/'lean',env=env,capture_output=True,text=True,timeout=120)
  assert build.returncode==0,build.stdout+build.stderr
  for audit in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',build.stdout):
   assert {x.strip() for x in audit.split(',')}<={'propext','Quot.sound','Classical.choice'}
  replay=subprocess.run([str(BIN/'leanchecker'),'-v',m],cwd=ROOT/'lean',env=env,capture_output=True,text=True,timeout=120)
  assert replay.returncode==0,replay.stdout+replay.stderr
  log += [f'Compile {m}: {build.returncode}\n',build.stdout,build.stderr,f'Independent kernel replay {m}: {replay.returncode}\n',replay.stdout,replay.stderr]
 for name,expected in files.items():assert sha(ROOT/name)==expected
 receipt=ROOT/'experiments/nonadjacent_decoders_common_private_replay.txt';receipt.write_text(''.join(log))
 files[str(receipt.relative_to(ROOT))]=sha(receipt);files[str(Path(__file__).relative_to(ROOT))]=sha(Path(__file__))
 result=dict(unconditional_one_gate_elimination=True,arbitrary_public_base_functions=True,nonempty_public_domain_required=True,nonempty_target_family_required=True,all_targets_preserved_simultaneously=True,numerical_lower_bound_transfer=True,fresh_independent_kernel_replay=True,full_eighteen_gate_bound_proved=False,files=files)
 (ROOT/'experiments/nonadjacent_decoders_common_private_manifest.json').write_text(json.dumps(result,indent=2)+'\n')
 print('Unconditional common private product elimination independently kernel checked.')
if __name__=='__main__':main()
