"""Rebuild the planar proof with the pinned Lean 4.19.0 and Mathlib v4.19.0.

Supply an existing Mathlib checkout with the listed dependencies already built.
No network requests, installers or modifications to that checkout.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = 'Basic Bags Extreme Balance Split Align Rigid Planar Complete Ten Spherical'.split()
AUDIT = ('parity_rigid rooted two_rounds two_rounds_iff parity_rooted_iff '
         'parity_rounds_iff one_round_collision spherical_corner').split()


def merge():
    # Each source's imports are at the top. A section boundary replicates
    # file-local settings. The final proof can also be built module by module.
    imports, bodies = [], []
    for name in MODULES:
        code = (HERE / (name + '.lean')).read_text(encoding='utf-8')
        if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by)\b', code):
            raise RuntimeError('unexpected proof shortcut in ' + name)
        lines = []
        for line in code.splitlines():
            if line.startswith('import '):
                if line.startswith('import Mathlib.'):
                    imports.append(line)
                elif line[7:] not in MODULES[:MODULES.index(name)]:
                    raise RuntimeError('unexpected import ' + line)
            else:
                lines.append(line)
        if 'noncomputable section' not in lines:
            lines.insert(0, 'section')
        bodies.append('-- ' + name + '.lean\n' + '\n'.join(lines) + '\nend\n')
    return '\n'.join(imports + [''] + bodies)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mathlib', type=Path, help='Mathlib checkout')
    ap.add_argument('--lean', default='lean')
    ap.add_argument('--modules', action='store_true', help='build separate imports')
    args = ap.parse_args()
    m = args.mathlib.resolve()
    if not (m / 'Mathlib').is_dir():
        ap.error('expected a Mathlib source checkout')
    libs = [p / '.lake/build/lib/lean' for p in [m, *sorted((m / '.lake/packages').iterdir())]]
    src = merge()
    version = subprocess.check_output([args.lean, '--version']).decode('utf-8').strip()
    print(version, flush=True)
    if 'version 4.19.0,' not in version and 'version 4.19.0 ' not in version:
        raise SystemExit('Expected Lean 4.19.0')
    with tempfile.TemporaryDirectory() as tmp:
        path = os.pathsep.join([tmp] + [str(p) for p in libs if p.is_dir()])
        env = dict(os.environ, LEAN_PATH=path)
        def run(*params, cwd=HERE):
            result = subprocess.run([args.lean, '-j', '2', *params], cwd=cwd, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            out = result.stdout.decode('utf-8')
            print(out, end='', flush=True)
            if result.returncode or 'sorryAx' in out or 'error:' in out or 'warning:' in out:
                raise SystemExit(1)
            return out
        if args.modules:
            output = ''
            for name in MODULES:
                output += run('-o', str(Path(tmp) / (name+'.olean')), name+'.lean')
        else:
            (Path(tmp) / 'Combined.lean').write_text(src, encoding='utf-8')
            output = run('Combined.lean', cwd=tmp)
        for theorem in AUDIT:
            if f"'Planar.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in output:
                raise SystemExit('Check dependencies for ' + theorem)
        print('Planar proof passed.')


if __name__ == '__main__':
    main()
