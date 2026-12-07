"""Compile and replay every normal. Serial by default; pass --jobs 2 for two cores."""
import argparse
import concurrent.futures
import json
import os
from pathlib import Path
import platform
import resource
import subprocess
import tempfile
import time

parser = argparse.ArgumentParser()
parser.add_argument("--jobs", type=int, default=1)
parser.add_argument("--output", type=Path, default=Path("certificates/independent-all.json"))
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
start = time.perf_counter()
cc = os.environ.get("CXX", "c++")
flags = ["-std=c++17", "-O3"]
with tempfile.TemporaryDirectory() as tmp:
    binary = Path(tmp)/"verify"
    subprocess.run([cc, *flags, root/"experiments/independent_envelopes.cpp","-o",binary], check=True)
    def solve(normal):
        proc = subprocess.run([binary,str(normal)],capture_output=True,text=True,check=True)
        return proc.stdout.strip()
    control = solve("control")
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        rows = list(pool.map(solve,range(1,256)))
record = dict(compiler=subprocess.check_output([cc,"--version"],text=True).splitlines()[0],
              flags=flags,os=platform.platform(),jobs=args.jobs,control=control,
              seconds=time.perf_counter()-start,children_peak_rss_native_units=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
              normals=rows)
args.output.write_text(json.dumps(record,indent=2)+"\n")
