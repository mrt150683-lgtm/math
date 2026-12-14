"""Regenerate just the antisymmetric differences at lengths 84 and 85."""
from hashlib import sha256
import io
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from zipfile import ZipFile


def main():
    here = Path(__file__).resolve().parent
    data = (here.parent / "downloads" / "deck-9-extend-20261213T205227903419Z.zip").read_bytes()
    if sha256(data).hexdigest() != "016f6cf9c0e59115bedb44d05efdbf462870d637893335c93d5d3b7f75d2aad7":
        raise ValueError("Unexpected archive hash")
    with ZipFile(io.BytesIO(data)) as z:
        rows = z.read("primitive.txt").decode("ascii").splitlines()
    flip = str.maketrans("+-", "-+")
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / ("reflected.exe" if os.name == "nt" else "reflected")
        src = here / "reflected.cpp"
        if os.name == "nt" and shutil.which("cl.exe"):
            cmd = ["cl.exe", "/nologo", "/utf-8", "/std:c++17", "/O2", "/EHsc", src, "/Fe:" + exe.name]
        else:
            cmd = ["g++", "-std=c++17", "-O3", src, "-o", exe]
        subprocess.run(cmd, cwd=tmp, check=True)
        for n in (84, 85):
            archived = sorted(s for s in rows if len(s) == n and s == s[::-1].translate(flip))
            result = subprocess.check_output([exe, str(n)], cwd=tmp, stdin=subprocess.DEVNULL)
            fresh = result.decode("ascii").splitlines()
            if len(set(fresh)) != len(fresh) or sorted(fresh) != archived:
                raise ValueError(f"Antisymmetric rows differ at length {n}")
            print(f"{n} bits: all {len(fresh):,} antisymmetric rows agree.")
    print("Subset only. Other differences and shared-bit fillings are outside this check.")


if __name__ == "__main__":
    main()
