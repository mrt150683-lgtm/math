"""Recover the voltage witnesses in lean/Ohm.lean from the two motifs.

Default: compare the recomputed witness block to the checked-in text.
--print: emit the block on stdout. No files are written. Python 3.9+.
"""
from fractions import Fraction
from math import lcm
from pathlib import Path
import sys


def witness(sign):
    xs = [x for x in range(84)
          if x % 12 in (0, 2, 6) or sign*x % 14 in (1, 3, 7)]
    # Each oriented edge records tail, head modulo 84, cell jump and
    # conductance multiplied by 15000.
    edges = [(x, (x+d) % 84, (x+d)//84, 1 if d == 6 else 15000)
             for x in xs for d in (1, 2, 3, 4, 6, 7) if (x+d) % 84 in xs]
    assert xs[0] == 0 and len(xs) == 39 and len(edges) == 100
    # Ground x=0. The final column is the RHS for one unit of voltage rise.
    index = {x: i for i, x in enumerate(xs[1:])}
    n = len(index)
    a = [[Fraction(0) for _ in range(n+1)] for _ in range(n)]
    for x, y, q, g in edges:
        for p, r, h in ((x, y, q), (y, x, -q)):
            if p:
                row = a[index[p]]
                row[index[p]] += g
                if r:
                    row[index[r]] -= g
                row[-1] += g*h
    for i in range(n):
        assert a[i][i] > 0
        for row in a[i+1:]:
            if row[i]:
                factor = row[i]/a[i][i]
                for j in range(i, n+1):
                    row[j] -= factor*a[i][j]
    volt = [Fraction(0)]*84
    for i in reversed(range(n)):
        tail = sum(a[i][j]*volt[xs[j+1]] for j in range(i+1, n))
        volt[xs[i+1]] = (a[i][-1]-tail)/a[i][i]
    rise = lcm(*(v.denominator for v in volt))
    values = [int(v*rise) for v in volt]
    net = [0]*84
    flux = 0
    for x, y, q, g in edges:
        current = g*(values[y]+q*rise-values[x])
        net[x] -= current
        net[y] += current
        flux += q*current
    assert not any(net) and flux > 0
    return rise, flux, values


def block():
    lines = ["-- BEGIN generated witnesses"]
    for name, sign in (("A", 1), ("B", -1)):
        rise, flux, values = witness(sign)
        lines.extend([f"def {name} : Data where", f"  rise := {rise}",
                      f"  flux := {flux}", "  volts := ["])
        for i, v in enumerate(values):
            lines.append(f"    {v}{',' if i < 83 else ']'} -- x = {i}")
        lines.append("")
    lines.append("-- END generated witnesses")
    return "\n".join(lines)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    if sys.argv[1:] == ["--print"]:
        print(block())
    elif len(sys.argv) == 1:
        source = Path(__file__).resolve().parents[1]/"lean"/"Ohm.lean"
        if source.read_text(encoding="utf-8").count(block()) != 1:
            raise ValueError("Ohm.lean does not contain the recovered witness block")
        print("Both exact voltage tables and cut currents match Ohm.lean.")
    else:
        raise SystemExit("Usage: python -B generate_ohm.py [--print]")
