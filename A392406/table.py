"""Generate Lean lemmas splitting the short-profile check into small subtrees.
The generator has no role in verifying completeness. Lean reconstructs every
branch from check_split and all_split, including the coverage of each range.
"""
from pathlib import Path

PROLOGUE = """import Split
namespace Runs

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

"""
def source():
    pieces = []
    joins = []
    def emit(k, free, h):
        key = '_'.join(map(str,h)) or 'root'
        name = 'branch_' + key
        prop = f'treeH {k} {free} {h} = true'
        if free == 0 or (free == 1 and len(h)%2 == 1):
            pieces.append(f'private theorem {name} : {prop} := by decide +kernel\n')
            return name
        pieces.append(f'private theorem base_{key} : checkH {h} = true := by decide +kernel\n')
        size = free - len(h)%2
        names = [emit(k-1, size-x, [x]+h) for x in range(1,size+1)]
        end = 'theorem short_table' if not h else f'private theorem {name}'
        join = [f'{end} : {prop} := by', '  apply check_split', f'  · exact base_{key}']
        for i in range(size-1,-1,-1):
            join.append(f'  apply all_split (n := {i})')
            join.append(f'  case b => exact {names[i]}')
        join.append('  rfl\n')
        joins.append('\n'.join(join))
        return name
    emit(12,11,[])
    return PROLOGUE + '\n'.join(pieces+joins) + '\n#print axioms Runs.short_table\nend Runs\n'

if __name__ == '__main__':
    dest=Path(__file__).resolve().parent/'lean'/'Table.lean'
    dest.write_bytes(source().encode('utf8'))
