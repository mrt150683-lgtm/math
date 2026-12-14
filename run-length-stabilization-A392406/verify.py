"""Clean rebuild of the exact A392406 theorem, pinned to Lean 4.19.0.
Use python -B verify.py --lean PATH if lean is not on PATH. Python 3.9+.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
MODULES = "Base Moves Edges Prefix Binary Trajectory Cover Weight Pairs Reject Certificates ExtraPairs Tight Refined Witness Small Chain Spec Cases Bridge Engine EngineProof MinWeight Finite Coverage ProfileProof Long12 Split Table Exact Controls".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NO_AXIOMS = {"tight_obstructions", "tight_covered", "tight_checked", "refined_checked"}
REQUIRED = NO_AXIOMS | {
    "A392406_stopping", "A392406_linear_tail", "tight_limits", "tight_bound", "refined_bound", "short_table", "R_step",
    "universal_upper", "attainment", "exact_maximum", "A392406_formula",
    "fits_sound", "covered_short", "checkH_sound", "long_cases12", "from_upper",
    "one_less_fails", "million",
}


# This lexical screen is deliberately conservative, even in comments.
# It is a review aid. Kernel checking and fresh axiom queries are separate.
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axiom|sorryAx|native_decide|unsafe|extern|partial|"
    r"implemented_by|opaque|instance|attribute|macro|macro_rules|elab|"
    r"elab_rules|syntax|initialize|builtin_initialize|run_tac|run_cmd)\b"
    r"|#(?:eval|compile|extern)\b"
)
ALLOWED_OPTION = re.compile(r"set_option[ \t]+(?:maxHeartbeats|maxRecDepth)"
                            r"[ \t]+[1-9][0-9]*(?:[ \t]+in)?[ \t]*")


def inspect_source(body):
    match = FORBIDDEN.search(body)
    if match:
        return "restricted token " + match.group()
    for line in body.splitlines():
        if re.search(r"\bset_option\b", line) and not ALLOWED_OPTION.fullmatch(line.strip()):
            return "unexpected option " + line.strip()
    return None


def check_screen():
    bad = ["implemented_by", "opaque", "instance", "attribute", "macro", "elab",
           "syntax", "sorry", "admit", "axiom", "native_decide", "unsafe",
           "extern", "partial", "sorryAx", "set_option debug true",
           "set_option\tdebug.foo true in", "set_option maxRecDepth 10 in sorry",
           "set_option maxHeartbeats 12 in set_option debug true"]
    for snippet in bad:
        if not inspect_source(snippet):
            raise SystemExit(f"Source screen missed {snippet!r}")
    for option in ["set_option maxHeartbeats 1", "set_option maxRecDepth 8192 in"]:
        if inspect_source(option):
            raise SystemExit(f"Source screen rejected {option!r}")
    print("Source screen passed", len(bad), "rejection and 2 acceptance tests.", flush=True)


def controls(run):
    """Broken propositions must be refuted, not merely fail to compile."""
    for label, claim in [
        ("missing unit of budget", "fits 22 [2] 1 3 2 = true"),
        ("missing unit of slope", "fits 22 [1,3,2] 3 6 1 = true"),
        ("understated tree weight", "boundsOK 24 16 tightTree [] = true"),
        ("understated tree length", "boundsOK 25 15 tightTree [] = true"),
        ("invalid leaf", "covers tightForbidden (.leaf 0 999) [] = true"),
        ("one extension too early", "(iterateSeed (smallSeed 6) 12).getLast? = "
         "(iterateSeed (smallSeed 6) 13).getLast?"),
    ]:
        doc = f"import Exact\nopen Runs\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\nexample : {claim} := by decide +kernel\n"
        result = run("--stdin", source=doc, reject=True)
        if not ("tactic 'decide' proved" in result and "is false" in result
                and result.count("error:") == 1):
            raise SystemExit(f"Unexpected result for {label}\n{result}")
        print("Kernel correctly rejected", label, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=2,
                        help="Lean threads per file. Use 1 to reduce peak memory.")
    args = parser.parse_args()
    exe = shutil.which(args.lean)
    if not exe:
        raise SystemExit("Supply the Lean 4.19.0 executable using --lean.")
    exe = os.path.abspath(exe)
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="a392406-r3-") as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=str(work))

        def run(*opts, source=None, reject=False):
            res = subprocess.run([exe, *opts], input=source, cwd=work, env=env,
                                 text=True, encoding="utf-8", stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT)
            if reject:
                if res.returncode == 0:
                    raise SystemExit(f"Lean unexpectedly accepted\n{source}")
            else:
                if res.stdout:
                    print(res.stdout.strip(), flush=True)
                if res.returncode or re.search(r"warning:|error:", res.stdout):
                    raise SystemExit("Unexpected Lean diagnostic or nonzero exit.")
            return res.stdout

        shutil.copyfile(ROOT/"lean"/"lean-toolchain", work/"lean-toolchain")
        if "version 4.19.0," not in run("--version"):
            raise SystemExit("This proof is pinned to Lean 4.19.0.")
        check_screen()
        if (work/"lean-toolchain").read_text(encoding="utf-8").strip() != "leanprover/lean4:v4.19.0":
            raise SystemExit("Unexpected toolchain pin.")
        if {p.stem for p in (ROOT/"lean").glob("*.lean")} != set(MODULES):
            raise SystemExit("Lean sources do not match the module list.")
        for mod in MODULES:
            src = mod + ".lean"
            shutil.copyfile(ROOT/"lean"/src, work/src)
            body = (work/src).read_text(encoding="utf-8")
            problem = inspect_source(body)
            if problem:
                raise SystemExit(f"Review {src} for {problem}.")
        if list(work.glob("*.olean")):
            raise SystemExit("Build directory was not clean.")
        for mod in MODULES:
            print("Checking", mod, flush=True)
            run(f"-j{args.jobs}", "-o", mod+".olean", mod+".lean")
        # Query the imported declarations in a new process. Build messages
        # are never used to satisfy a required dependency report.
        print("Querying the compiled declarations from Controls", flush=True)
        query = "import Controls\n" + "".join(
            f"#print axioms Runs.{name}\n" for name in sorted(REQUIRED))
        log = run("--stdin", source=query)
        for name in sorted(REQUIRED):
            m = re.search(r"^'Runs\."+name+r"' (?:does not depend on any axioms|"
                          r"depends on axioms: \[([^\]]*)\])$", log, re.M)
            if not m:
                raise SystemExit(f"Missing axiom report for {name}.")
            used = set(m[1].split(", ")) if m[1] else set()
            if used - ALLOWED or (name in NO_AXIOMS and used):
                raise SystemExit(f"Unexpected dependencies of {name}: {used}")
        controls(run)
        print("Clean build passed.", len(MODULES), "modules.", len(REQUIRED),
              "dependency reports checked.")
    print("Elapsed seconds", round(time.monotonic() - start, 1))


if __name__ == "__main__":
    main()
