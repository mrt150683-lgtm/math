from pathlib import Path
from hashlib import sha256
import sys

here = Path(__file__).resolve().parent
src = Path(sys.argv[1]) if len(sys.argv)>1 else here.parent / 'table.bin'
b = src.read_bytes()
if len(b) != 2851200 or max(b) != 16:
    raise SystemExit('Invalid table shape or range')
if sha256(b).hexdigest() != '80b165e28e44111db2c6f8f2a4f9917bd4bc7d3e0a56d3a24c826535163a092c':
    raise SystemExit('Unexpected table digest')
text = b'import Std\nnamespace Fork\n\ndef digits : ByteArray := "' + bytes(48+x for x in b) + b'".toUTF8\n\nend Fork\n'
(here / 'Data.lean').write_bytes(text)
print('Data.lean', sha256(text).hexdigest())

