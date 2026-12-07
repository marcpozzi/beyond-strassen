"""Generate six-dimensional kernel certificates for paired completions.
The generated row identities are checked by Lean's kernel, not trusted here.
"""
from pathlib import Path
import json
from compatible_fixed_prefix_lean_certificate import combine,inverse
ROOT=Path(__file__).resolve().parents[1]
data=json.loads((ROOT/'certificates/compatible-specific-scalar-suffix.json').read_text())
certs=[]
for t,entry in enumerate(data['entries']):
 flip=entry['minor6'] is None
 e=data['entries'][t^1] if flip else entry
 assert e['minor6'] is not None
 M=e['bilinear_rows']; selected=e['minor6']['B_indices']
 free=[i for i in range(9) if i not in e['minor6']['A_indices']]
 P=[sum((j==i)*(1<<k) for k,j in enumerate(selected)) for i in range(9)]
 K=[combine(M[i],P)^sum((j==i)*(1<<(6+k)) for k,j in enumerate(free)) for i in range(9)]
 D=inverse(K)
 assert [r&63 for r in K]==[combine(r,P) for r in M]
 certs.append('('+str(flip).lower()+','+','.join('['+','.join(map(str,r))+']' for r in [K,D,P])+')')
source=(ROOT/'experiments/gates10_11_sharp_template.txt').read_text().replace('@@WITNESSES@@',',\n  '.join(certs))
(ROOT/'lean/FirstTargetFixedPrefixSharp.lean').write_text(source)
print('Generated 512 paired six-dimensional kernel witnesses.')
