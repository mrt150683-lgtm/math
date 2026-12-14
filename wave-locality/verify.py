"""Run from the directory containing this file. No dependency downloads."""
import argparse, hashlib, shutil, subprocess, sys, tempfile, re
from pathlib import Path

def main():
    if not __debug__: raise RuntimeError("Run without -O")
    p=argparse.ArgumentParser()
    p.add_argument("--numpy",action="store_true",help="Also run the matrix and two-material tests")
    p.add_argument("--lean",help="Lean 4.19.0 executable path or name")
    args=p.parse_args()
    root=Path(__file__).resolve().parent
    def invoke(argv,ok=True):
        q=subprocess.run(argv,cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                         text=True,encoding="utf-8",errors="replace")
        if (q.returncode==0)!=ok: raise RuntimeError(q.stdout)
        return q.stdout
    for manifest in ("SHA256SUMS","TEXTSUMS"):
        if (root/manifest).is_file():
            checks=(root/manifest).read_text(encoding="utf-8").splitlines()
            for row in checks:
                h,name=row.split("  ",1)
                path=(root/name).resolve()
                assert root in path.parents and path.is_file(),name
                assert hashlib.sha256(path.read_bytes()).hexdigest()==h,name
            print("Digests agree:",manifest,len(checks))
            break
    else:
        raise RuntimeError("No supplied manifest")
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        for script in ["markers","optics"]+(["joins","binary","scale","quota"] if args.numpy else []):
            name=script+".py"
            shutil.copyfile(root/"checks"/name,work/name)
            out=invoke([sys.executable,"-B",name])
            print(name,"passed")
            print(out.strip())
        if args.lean:
            lean=shutil.which(args.lean)
            if not lean: raise RuntimeError("Missing Lean executable")
            lean=str(Path(lean).resolve())
            version=invoke([lean,"--version"])
            assert "version 4.19.0," in version
            print(version.strip())
            src=(root/"checks"/"Marker.lean").read_text(encoding="utf-8")
            assert not re.search(r"\b(?:sorry|axiom|admit|native_decide)\b",src)
            lp=work/"Marker.lean"
            lp.write_text(src,encoding="utf-8")
            cmd=[lean,"-DwarningAsError=true","Marker.lean"]
            out=invoke(cmd)
            reports=[x for x in out.splitlines() if "depends on axioms" in x]
            assert len(reports)==8 and "Marker.same_law" in reports[-1]
            for line in reports:
                assert set(line.split("[")[-1].strip("]").split(", ")) <= {"propext","Classical.choice","Quot.sound"}
            print("Marker.lean passed with eight dependency checks.")
            good="window hm σ n = window hm τ (f n)"
            assert src.count(good)==1
            bad=src.replace(good,good.replace(" = "," ≠ "))
            lp.write_text(bad,encoding="utf-8")
            neg=invoke(cmd,False)
            line=src[:src.index("theorem same_law")].count(chr(10))+1
            assert any(int(n)>=line for n in re.findall(r"Marker.lean:(\d+):\d+: error",neg)),neg
            print("The altered window equality was rejected.")
        print("Checks complete. Analytical statements require independent mathematical review.")
if __name__=="__main__": main()
