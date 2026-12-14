"""Check integrity and replay the eleven finite calculations. Standard library only."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CHECKS = ('sharp','borders','adaptive','runnerup','ambient','affine32','direct32','rings','independent','torus','torus_direct')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--integrity-only', action='store_true')
    args = p.parse_args()
    expected = {}
    for row in (ROOT / 'SHA256SUMS').read_text('utf-8').splitlines():
        h, name = row.split('  ', 1)
        path = (ROOT / name).resolve()
        if not path.is_relative_to(ROOT) or name in expected:
            raise ValueError(name)
        expected[name] = h
        if sha256(path.read_bytes()).hexdigest() != h:
            raise ValueError(f'Changed file: {name}')
    actual = {f.relative_to(ROOT).as_posix() for f in ROOT.rglob('*') if f.is_file()}
    if actual != set(expected) | {'SHA256SUMS'}:
        raise ValueError('Unexpected or missing files in extraction')
    print(f'Integrity passed for {len(expected)} files.', flush=True)
    if args.integrity_only:
        return
    for name in CHECKS:
        run = subprocess.run([sys.executable,'-I','-B',str(ROOT/'checks'/(name+'.py'))],
                             cwd=ROOT, stdout=subprocess.PIPE, check=True, text=True)
        if run.stdout.splitlines() != (ROOT/'logs'/(name+'.txt')).read_text('utf-8').splitlines():
            raise RuntimeError(f'{name}: output differs from the recorded run')
        print(f'{name}: passed and matched its log',flush=True)
    print('Python checks complete. Build Lean separately as described in formal/README.md.')


if __name__ == '__main__':
    main()
