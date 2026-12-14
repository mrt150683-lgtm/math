"""Reconstruct the unordered sets of clauses from the mathematical rules.
The order-sensitive hash check and forward proof checker are in check24.py.
"""
from ranks import Encoding
from audit_model import check_model
from pathlib import Path
import sys
def check(profile):
    f=Encoding(profile,10,'saxbtd')
    count=check_model(f.ids,f.c,profile,k=10)
    print('-'.join(map(str,profile)),len(f.ids),len(f.c),count,'distinct nonconstant clauses match',flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    if len(sys.argv)>1:
        for p in sys.argv[1:]:check(tuple(map(int,p.split('-'))))
    else:
        import json
        cases=json.loads((Path(__file__).resolve().parent/'proofs24.json').read_text())
        for p in sorted(set(tuple(t['profile']) for t in cases)):check(p)
