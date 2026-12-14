"""Optional regression test for the link between local branch data and Core.opts."""
from pathlib import Path
import argparse
import os
import shutil
import subprocess
import tempfile

source = Path(__file__).resolve().parents[1] / 'lean'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--lean', default='lean', help='path to Lean 4.19.0')
binary = shutil.which(parser.parse_args().lean)
if not binary:
    parser.error('Pass --lean with the path to Lean 4.19.0')
lean = os.path.abspath(binary)
edits = [
    ('fork detached XOR', 'f a b c (d-1) h ^^^ 2', 'f a b c (d-1) h ^^^ 3'),
    ('retained arm length', 'f a (b+1) c (d-1) h', 'f (a+1) b c (d-1) h'),
    ('first-vertex XOR', 'off ^^^ 3 ^^^ path h', 'off ^^^ 2 ^^^ path h'),
    ('hub coefficient', '3*(d%2)', '2*(d%2)'),
]
with tempfile.TemporaryDirectory(prefix='fork-controls-') as tmp:
    work = Path(tmp)
    env = dict(os.environ, LEAN_PATH='.')
    version = subprocess.check_output([lean, '--version'], cwd=work, env=env, text=True)
    if 'version 4.19.0,' not in version:
        raise SystemExit('Use Lean 4.19.0')
    print(version.strip(), flush=True)
    def compile_module(name, expect_failure=False):
        cmd = [lean, '-j1', '-o', name+'.olean', name+'.lean']
        r = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, encoding='utf-8')
        if expect_failure:
            # A failure in a dependency or an unrelated theorem is not a pass.
            if r.returncode == 0 or 'unsolved goals' not in r.stdout or not any(
                    line.startswith('Components.lean:') and ': error: unsolved goals' in line
                    and start <= int(line.split(':')[1]) < stop
                    for line in r.stdout.splitlines()):
                raise SystemExit('Expected a failed proof of opts_eq_local.\n' + r.stdout)
        elif r.returncode:
            raise SystemExit(r.stdout)
    for name in ('Low', 'Paths', 'Bounds', 'Components'):
        shutil.copyfile(source/(name+'.lean'), work/(name+'.lean'))
        if name != 'Components':
            compile_module(name)
    lines = (work/'Components.lean').read_text(encoding='utf-8').splitlines()
    start = next(i for i, x in enumerate(lines, 1) if x.startswith('theorem opts_eq_local '))
    stop = next(i for i, x in enumerate(lines, 1) if i > start and x.startswith('#print'))
    original = (source/'Core.lean').read_text(encoding='utf-8')
    def check(core_text, negative=False):
        (work/'Core.lean').write_text(core_text, encoding='utf-8')
        compile_module('Core')
        compile_module('Components', negative)
    check(original)
    print('Unmodified proof passed.', flush=True)
    for label, old, new in edits:
        if original.count(old) != 1:
            raise SystemExit('Check the edit location for ' + label)
        check(original.replace(old, new), True)
        print('Rejected by opts_eq_local:', label, flush=True)
    check(original)
    print('Restored proof passed. All four controls behaved as expected.')
