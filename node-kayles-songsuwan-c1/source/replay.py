"""Replay the computational checks without writing to the supplied files."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import shutil
import subprocess
import sys

base = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--graphs', action='store_true', help='also solve the 14 full graphs and replay every first move')
parser.add_argument('--numpy', action='store_true', help='also reconstruct detached moves and check every equation using NumPy')
args = parser.parse_args()

def run(command, cwd=base, capture=False):
    print('Running', ' '.join(command[1:]), flush=True)
    result = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE if capture else None, check=True)
    if capture:
        print(result.stdout, end='', flush=True)
        return result.stdout

py = [sys.executable, '-B']
run(py + ['integrity.py'])
node = shutil.which('node')
if node is None:
    raise SystemExit('Node.js 18 or newer is required for this replay.')
run([node, '--version'])
with TemporaryDirectory(prefix='c1-replay-') as work:
    shutil.copyfile(base/'certificate.js', Path(work)/'certificate.js')
    run([node, 'certificate.js', '--write-table'], cwd=work)
    if (Path(work)/'table.bin').read_bytes() != (base/'table.bin').read_bytes():
        raise SystemExit('Regenerated table differs from the supplied bytes.')
    print('Rebuilt the full table byte for byte.',flush=True)

for file in ['independent/induction.js','independent/literal.js','verify119.js']:
    run([node,file])
if args.numpy:
    run(py + ['independent/graph_sweep.py','table.bin'])
if args.graphs:
    for handle,want in [(110,[7,4,7,4,3,4,7]),(119,[1,17,1,17,1,10,1])]:
        prefix=[node,'--max-old-space-size=320']
        log=run(prefix+['graphs/witness.cjs',str(handle)],capture=True)
        rows=[s.split() for s in log.splitlines() if s and s[0].isdigit()]
        if len(rows)!=len(want):
            raise SystemExit('Unexpected graph output length.')
        for pos,(row,value) in enumerate(zip(rows,want),10):
            n,vertices,g = map(int,row[:3])
            counts=list(map(int,row[3].split(',')))
            if (n,vertices,g)!=(pos,1+handle+6*pos,value) or sum(counts)!=vertices or (counts+[0]).index(0)!=g:
                raise SystemExit('Unexpected graph or option counts at '+str((handle,pos)))
        run(prefix+['graphs/test.cjs',str(handle)])
print('Requested computational checks passed. Use verify.py separately for Lean.')
