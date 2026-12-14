"""Clean build with Lean 4.19.0 and its standard library. Use the installed toolchain."""
import argparse, os, shutil, subprocess, sys, tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--lean', default='lean', help='Lean 4.19.0 executable')
p.add_argument('--fast', action='store_true', help='compile checker modules with the matching leanc (Linux or Windows)')
mode = p.add_mutually_exclusive_group()
mode.add_argument('--structural', action='store_true', help='check the reduction and conditional induction only, skipping the large certificate')
mode.add_argument('--through-check', action='store_true', help='include the large sweep but omit the final formula and addendum')
mode.add_argument('--main-only', action='store_true', help='check the main recurrence, omitting the optional exact 119 extension')
args = p.parse_args()
binary = shutil.which(args.lean)
if not binary:
    sys.exit('Pass --lean with the path to Lean 4.19.0')
# Keep a possible proxy name intact, and handle paths relative to the caller.
lean = os.path.abspath(binary)
env = dict(os.environ, LEAN_PATH='.')
compiled = ['Low','Paths','Bounds','Core']
modules = compiled + ['Components','Transfer','Induction']
if not args.structural:
    modules += ['Data','Verify']
    if not args.through_check:
        modules += ['Result','Audit']
        if not args.main_only:
            modules += ['High','Exact119']
fast = args.fast and not args.structural
with tempfile.TemporaryDirectory(prefix='fork-lean-') as d:
    version = subprocess.check_output([lean,'--version'],text=True,cwd=d,env=env).strip()
    print(version,flush=True)
    if 'version 4.19.0,' not in version:
        sys.exit('Use Lean 4.19.0 to reproduce the recorded check')
    if fast:
        if sys.platform == 'win32':
            compiler, plugin, flags = 'leanc.exe', 'Core.dll', []
        elif sys.platform == 'linux':
            compiler, plugin, flags = 'leanc', 'Core.so', ['-fPIC','-fvisibility=default']
        else:
            sys.exit('On this platform use the default build without --fast')
        # Ask Lean for its own toolchain even when "lean" is a version-manager proxy.
        prefix = subprocess.check_output([lean,'--print-prefix'],text=True,cwd=d,env=env).strip()
        leanc = Path(prefix)/'bin'/compiler
        if not leanc.is_absolute() or not leanc.is_file() or not os.access(leanc,os.X_OK):
            sys.exit(f'Cannot run {leanc}. Pass --lean with a complete Lean 4.19.0 toolchain or omit --fast.')
    def run(cmd):
        subprocess.run(cmd,check=True,cwd=d,env=env)
    for m in modules:
        src = m+'.lean'
        shutil.copyfile(here/'lean'/src,Path(d)/src)
        cmd = [lean,'-j1','-o',m+'.olean']
        if fast and m in compiled:
            cmd += ['-c',m+'.c']
        if m=='Verify' and fast:
            run([str(leanc),'-O3','-shared',*flags,'-o',plugin]+[x+'.c' for x in compiled])
            cmd += ['--plugin=./'+plugin]
        print('Checking',src,flush=True)
        run(cmd+[src])
    if args.structural:
        print('PARTIAL. Reduction and conditional induction passed. The large sweep and final theorems were skipped.')
    elif args.through_check:
        print('PARTIAL. Certificate and transfer passed. Final theorems were skipped.')
    elif args.main_only:
        print('Main recurrence proof passed. The optional exact 119 refinement was skipped.')
    else:
        print('Full Lean build passed, including the exact 119 refinement.')
