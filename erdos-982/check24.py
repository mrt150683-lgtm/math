"""Standalone replay of the seven profiles needed for the eleven-distance bound."""
from itertools import combinations_with_replacement
from pathlib import Path
from hashlib import sha256
import json,subprocess,sys,tempfile
from ranks import Encoding

root=Path(__file__).resolve().parent
def digest(path):
    h=sha256()
    with path.open('rb') as fp:
        for b in iter(lambda:fp.read(1<<20),b''):h.update(b)
    return h.hexdigest()

def replay(exe):
    profiles={tuple(reversed(row)) for row in combinations_with_replacement(range(1,11),3) if sum(row)==24}
    records=json.loads((root/'proofs24.json').read_text(encoding='utf-8'))
    assert len(profiles)==len(records)==7
    assert {tuple(r['profile']) for r in records}==profiles
    total=0
    with tempfile.TemporaryDirectory() as d:
        cnf=Path(d)/'rebuilt.cnf'
        for row in records:
            p=tuple(row['profile'])
            f=Encoding(p,k=10,options='saxbtd')
            if p==(8,8,8):
                assert row['claim']=='order'
                # With A=0, B=8, C=16 require AB >= BC >= CA.
                f.c.append((-f.ids['l',8,0,16],))
                f.c.append((-f.ids['l',16,8,0],))
            else:
                assert row['claim']=='full'
            assert (len(f.ids),len(f.c))==(row['variables'],row['clauses'])
            with cnf.open('w',newline='\n',encoding='ascii') as out:
                out.write('p cnf %d %d\n'%(len(f.ids),len(f.c)))
                for clause in f.c:out.write(' '.join(map(str,clause))+' 0\n')
            proof=root/row['proof']
            assert digest(cnf)==row['cnf_sha256'] and digest(proof)==row['proof_sha256']
            result=subprocess.run([str(exe),str(cnf),str(proof)],capture_output=True,text=True,check=True)
            required='VERIFIED {clauses} CNF clauses, {steps} LRAT additions, {hints} hints,'.format(**row)
            assert result.stdout.startswith(required)
            print(p,result.stdout.strip(),flush=True)
            total+=row['steps']
            del f
    print('All seven 24-vertex formulas checked.',total,'LRAT additions.',flush=True)
if __name__=='__main__':
    if not __debug__ or len(sys.argv)!=2:raise SystemExit('python -B check24.py ./forward')
    replay(Path(sys.argv[1]).resolve(strict=True))
