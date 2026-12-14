"""Verify the versioned delivery and table encoding with the standard library."""
from hashlib import sha256
from pathlib import Path, PurePosixPath
base = Path(__file__).resolve().parent
manifest = base/'SHA256SUMS'
seen = set()
for line in manifest.read_text(encoding='utf8').splitlines():
    digest, rel = line.split('  ', 1)
    name = PurePosixPath(rel)
    if (not name.parts or name.is_absolute() or '..' in name.parts
        or str(name) != rel or '\\' in rel or ':' in rel or rel.casefold() in seen):
        raise SystemExit('Invalid or repeated manifest path '+rel)
    f = (base/rel).resolve()
    if base not in f.parents or not f.is_file() or sha256(f.read_bytes()).hexdigest()!=digest:
        raise SystemExit('Mismatch in '+rel)
    seen.add(rel.casefold())
files = [p.relative_to(base).as_posix().casefold() for p in base.rglob('*')
         if p.is_file() and p != manifest]
if len(files)!=len(seen) or set(files)!=seen:
    raise SystemExit('Additional or missing files. Check using a fresh extraction.')
raw = (base/'table.bin').read_bytes()
if len(raw)!=2851200 or max(raw)>16 or sha256(raw).hexdigest()!='80b165e28e44111db2c6f8f2a4f9917bd4bc7d3e0a56d3a24c826535163a092c':
    raise SystemExit('Unexpected raw table')
lean = b'import Std\nnamespace Fork\n\ndef digits : ByteArray := "' + bytes(48+x for x in raw) + b'".toUTF8\n\nend Fork\n'
if lean != (base/'lean'/'Data.lean').read_bytes():
    raise SystemExit('Unexpected Data.lean module or table encoding')
print(f'PASS. Verified {len(files)} files and all {len(raw):,} table entries.')
