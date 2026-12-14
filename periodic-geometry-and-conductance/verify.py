"""Rebuild the crystal transport proofs with Lean 4.19.0 and Python 3.10+.

Run "python verify.py --core" for Std only. The default full run requires a
built Mathlib v4.19.0 checkout. Use --mathlib PATH or set MATHLIB_DIR.
CRYSTAL_OLEAN may point to an alternate built library tree for Mathlib
itself. Package dependencies still come from the specified checkout.
No downloads, package installs or in-place project builds are performed.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
VERSION = "4.19.0"
STANDARD = frozenset({"propext", "Classical.choice", "Quot.sound"})
CHECKS = ("planar.py", "generate_ohm.py", "paths.py", "check_shapes.py", "check_predecessors.py",
          "geometry_seven.py", "verify_seven.py")
CORE = ("Shells", "Profiles", "Transport", "Ohm", "Planar", "Bridge", "ShapeDefs", "Five", "Six",
        "Seven", "Oblique", "Eight", "ObliqueCert", "Indexed")
EXTRA = ("Network", "Bounds", "Tail", "Orbit", "Result", "Pool", "Joint", "Coverage", "Example",
         "SevenPool", "Sharp", "ObliquePower", "ObliqueTail", "Contrast")
NEGATIVES = {
    "WrongOccupancy": "S 1 = T 1",
    "ShortenedBridgeA": "Bond S 48 (7,0) (14,0)",
    "ShortenedBridgeB": "Bond T 49 (30,8) (36,4)",
}
PRINT = re.compile(r"(?m)^[ \t]*#print[ \t]+axioms[ \t]+([^\s]+)")
REPORT = re.compile(
    r"(?m)^'([^'\n]+)'\s+(?:does not depend on any axioms|"
    r"depends on axioms:\s*\[([^\]]*)\])"
)
FORBIDDEN = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|axioms|native_decide)\b")


def run(args, cwd, env, label, *, reject=None):
    proc = subprocess.run(
        args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        encoding="utf-8", errors="replace", check=False,
    )
    text = proc.stdout.strip()
    if reject is not None:
        # A typo, missing import or process crash must never count as a rejection.
        reason = "error: tactic 'decide' proved that the proposition " + reject + " is false"
        if (proc.returncode == 1 and text.count("error:") == 1
                and "".join(reason.split()) in "".join(text.split())):
            return
        raise RuntimeError(f"{label} did not fail for the expected reason\n{text}")
    if proc.returncode:
        raise RuntimeError(f"{label} failed (exit {proc.returncode})\n{text}")
    return text


def mathlib_paths(path):
    base = path.expanduser().resolve()
    toolchain = base / "lean-toolchain"
    override = os.environ.get("CRYSTAL_OLEAN")
    lib = Path(override).expanduser().resolve() if override else base / ".lake/build/lib/lean"
    if not (lib / "Mathlib").is_dir() or not toolchain.is_file():
        raise RuntimeError("Need a built Mathlib checkout. Use --mathlib PATH or --core.")
    if toolchain.read_text(encoding="utf-8").strip() != f"leanprover/lean4:v{VERSION}":
        raise RuntimeError(f"Mathlib must target Lean {VERSION}.")
    # A standalone checkout normally has nested packages. A Lake project
    # with Mathlib as a dependency normally has them alongside Mathlib.
    packages = [base / ".lake/packages"]
    if base.parent.name == "packages":
        packages.append(base.parent)
    paths = [lib]
    for directory in packages:
        for dep in sorted(directory.glob("*/.lake/build/lib/lean")):
            if dep.is_dir() and dep not in paths:
                paths.append(dep)
    return paths


def source_checks(path):
    text = path.read_text(encoding="utf-8-sig")
    # Conservative lexical guard in addition to checking Lean's dependency
    # reports. The distributed sources avoid these tokens even in comments.
    token = FORBIDDEN.search(PRINT.sub("", text))
    if token:
        raise RuntimeError(f"{path.name} contains forbidden token {token.group()!r}")
    names = PRINT.findall(text)
    if not names:
        raise RuntimeError(f"{path.name} has no #print axioms checks")
    return names


def audit(module, expected, text):
    reports = REPORT.findall(text)
    short = lambda name: name.rsplit(".", 1)[-1]
    if Counter(short(n) for n in expected) != Counter(short(n) for n, _ in reports):
        raise RuntimeError(f"{module} has missing or unexpected axiom reports\n{text}")
    used = set()
    for name, body in reports:
        deps = {s.strip() for s in body.split(",") if s.strip()}
        if deps - STANDARD:
            raise RuntimeError(f"{name} uses unapproved axioms {sorted(deps - STANDARD)}")
        used.update(deps)
    if re.search(r"\b(?:sorry|sorryAx)\b", text):
        raise RuntimeError(f"{module} had an incomplete proof")
    warnings = text.count("warning:")
    axioms = ", ".join(sorted(used)) or "none"
    status = f"{module}.lean passed ({len(reports)} axiom reports, union [{axioms}])"
    if warnings:
        status += f" ({warnings} Lean warnings)"
    return status


def verify(opts, temp):
    if sys.version_info < (3, 10) or not __debug__:
        raise RuntimeError("Run Python 3.10+ with assertions enabled.")
    lean = shutil.which(opts.lean)
    if not lean:
        raise RuntimeError(f"Specify Lean {VERSION} with --lean PATH.")
    lean = os.path.abspath(lean)  # Preserve the name of a possible elan shim.
    build, tests = temp / "lean", temp / "checks"
    build.mkdir()
    tests.mkdir()
    env = dict(os.environ, LEAN_PATH=str(build), NO_COLOR="1")
    env.pop("LEAN_SRC_PATH", None)
    version = run([lean, "--version"], build, env, "Lean version check")
    if not re.search(r"Lean \(version " + re.escape(VERSION) + r"[,)]", version):
        raise RuntimeError(f"Require Lean {VERSION}. Detected {version}")
    print(f"Python {sys.version.split()[0]}, Lean {VERSION}, "
          + ("Std core" if opts.core else "full with Mathlib"), flush=True)
    extras = [] if opts.core else mathlib_paths(opts.mathlib)
    if extras and os.environ.get("CRYSTAL_OLEAN"):
        print("Mathlib objects supplied by CRYSTAL_OLEAN.", flush=True)
    modules = CORE if opts.core else CORE + EXTRA
    expected = {}
    for module in modules:
        path = build / (module + ".lean")
        shutil.copyfile(ROOT / "lean" / path.name, path)
        expected[module] = source_checks(path)
    for name in CHECKS:
        shutil.copyfile(ROOT / "checks" / name, tests / name)
        result = run([sys.executable, "-I", "-B", "checks/" + name], temp, env, name)
        print(result, flush=True)
        print(f"checks/{name} passed", flush=True)

    def compile_module(module):
        local = env.copy()
        if module in EXTRA:
            local["LEAN_PATH"] = os.pathsep.join(map(str, [build, *extras]))
        output = module + ".olean"
        text = run([lean, "-j1", "-DwarningAsError=true", "-o", output, module + ".lean"], build, local, module)
        if not (build / output).is_file():
            raise RuntimeError(f"{module} produced no compiled object")
        return audit(module, expected[module], text)

    def negative(item):
        name, claim = item
        path = build / (name + ".lean")
        path.write_text("import Bridge\nopen CrystalPDD CrystalPDD.Bridge\n"
                        + f"example : {claim} := by decide +kernel\n", encoding="utf-8")
        run([lean, "-j1", path.name], build, env, name, reject=claim)
        return f"Negative control {name} passed (Lean refuted {claim})"

    def mutation(item):
        tag, condition, diagnostic = item
        local = env.copy()
        local["LEAN_PATH"] = os.pathsep.join(map(str, [build, *extras]))
        if tag == "NoVertical":
            text = (build / "ObliqueTail.lean").read_text(encoding="utf-8")
            target = "if shellGuard rev n p d k then"
            assert text.count(target) == 1
            bad = text.replace(target, "if 0 < d ∧ shellGuard rev n p d k then")
            (build / "NoVertical.lean").write_text(bad, encoding="utf-8")
            proc = subprocess.run([lean, "-j1", "NoVertical.lean"], cwd=build, env=local,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
            msg = proc.stdout
            if not (proc.returncode == 1 and msg.count("error:") == 1 and
                    "error: unsolved goals" in msg and diagnostic in msg and
                    re.search(r"shellPower_spec' depends on axioms:.*sorryAx", msg)):
                raise RuntimeError(f"Unexpected diagnostic for {tag}\n{msg}")
            return "Negative control NoVertical passed (omitting vertical bonds breaks shellPower_spec)"
        tail = (build / "Tail.lean").read_text(encoding="utf-8")
        spec = (build / "Coverage.lean").read_text(encoding="utf-8")
        target = "if shellGuard U n x d k then"
        if tail.count(target) != 1 or spec.count("import Tail\n") != 1:
            raise RuntimeError("Update the mutation hooks.")
        bad = tail.replace(target, f"if {condition} ∧ shellGuard U n x d k then")
        (build / f"Tail{tag}.lean").write_text(bad, encoding="utf-8")
        (build / f"Coverage{tag}.lean").write_text(
            spec.replace("import Tail\n", f"import Tail{tag}\n"), encoding="utf-8")
        run([lean, "-j1", "-o", f"Tail{tag}.olean", f"Tail{tag}.lean"],
            build, local, f"Tail{tag}")
        proc = subprocess.run([lean, "-j1", f"Coverage{tag}.lean"], cwd=build, env=local,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
        msg = proc.stdout
        if not (proc.returncode == 1 and msg.count("error:") == 1
                and "error: unsolved goals" in msg and diagnostic in msg
                and re.search(r"shellPower_geometry' depends on axioms:.*sorryAx", msg)):
            raise RuntimeError(f"Unexpected diagnostic for {tag}\n{msg}")
        return f"Negative control {tag} passed (altered Tail builds, shellPower_geometry fails)"

    print(compile_module("Shells"), flush=True)
    # A group starts only after all earlier groups have finished. Restrict
    # parallel work to two single-threaded Lean invocations at a time.
    groups = [("Profiles", "Transport", "Ohm", "Five", "ShapeDefs"),
              ("ObliqueCert", "Seven", "Six", "Bridge", "Planar"), ("Oblique",), ("Eight","Indexed")]
    if not opts.core:
        groups += [("Network", "Pool"), ("Bounds", "Tail", "Orbit", "SevenPool"),
                   ("Result", "Coverage", "ObliquePower", "ObliqueTail", "Sharp"),
                   ("Joint", "Example", "Contrast")]
    mutations = [] if opts.core else [
        ("Empty", "False", "if False ∧ Canonical U n x d"),
        ("Up", "(0 : ℤ) ≤ (k : ℤ) - n", "if 0 ≤ ↑k - ↑n ∧ Canonical U n x d"),
        ("NoVertical", "", "0 < d ∧ ShellRep rev n p d")]
    assert {"Shells", *(m for g in groups for m in g)} == set(modules)
    with ThreadPoolExecutor(max_workers=2) as pool:
        for group in groups:
            for message in pool.map(compile_module, group):
                print(message, flush=True)
        for message in pool.map(negative, NEGATIVES.items()):
            print(message, flush=True)
        for message in pool.map(mutation, mutations):
            print(message, flush=True)
    print(f"PASS. {len(CHECKS)} Python checks, {len(modules)} clean Lean builds, "
          f"{sum(map(len, expected.values()))} axiom reports, "
          f"{len(NEGATIVES)+len(mutations)} expected rejections.")
    if opts.core:
        print("Core only. Mathlib modules omitted:", ", ".join(EXTRA))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.19.0 executable (default: PATH)")
    parser.add_argument("--core", action="store_true", help="omit modules requiring Mathlib")
    parser.add_argument("--mathlib", type=Path, default=os.environ.get("MATHLIB_DIR")
                        or os.environ.get("MATHLIB") or ROOT / ".lake/packages/mathlib",
                        help="built Mathlib directory (default: MATHLIB_DIR or .lake/packages/mathlib)")
    opts = parser.parse_args()
    with TemporaryDirectory(prefix="crystal-lean-") as directory:
        try:
            verify(opts, Path(directory))
        except (OSError, RuntimeError) as exc:
            msg = str(exc)
            for path, tag in ((directory, "<build>"), (str(ROOT), "<project>"),
                              (str(opts.mathlib.absolute()), "<mathlib>"), (str(Path.home()), "<home>")):
                msg = msg.replace(path, tag).replace(path.replace("\\", "/"), tag)
            print("FAIL. " + msg, file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

