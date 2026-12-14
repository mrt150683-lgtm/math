"""Regenerate lean/Tight.lean. Lean verifies the data without running Python."""
from pathlib import Path

from certificate_search import L, possible, minimal


def trials(t):
    """A following move of length two permits looking one entry ahead."""
    return ((), (1,)) if t[:1] == (2,) else ((),)


def extended_pairs(w):
    # Match the order of the two nested loops in ExtraPairs.lean.
    return [(L(w[:i] + x), L(w[:i+1] + y))
            for i in range(1, len(w))
            for y in trials(w[i+1:])
            for x in trials(w[i:])]


def search():
    states = [(1,), (2,)]
    obs, leaves = {}, {}
    sizes, largest = [2], 2
    for _ in range(16):
        nxt = []
        for w in states:
            for b in (1, 2):
                t = w + (b,)
                for i in range(1, len(t)):
                    if t[i-1] != t[i] and t[i:] in obs:
                        leaves[t] = i, obs[t[i:]][0]
                        break
                else:
                    ps = extended_pairs(t)
                    if possible(ps, 2):
                        nxt.append(t)
                        largest = max(largest, sum(t))
                    else:
                        j = len(obs)
                        obs[t] = j, *minimal(ps)
                        leaves[t] = 0, j
        states = nxt
        sizes.append(len(states))
    assert sizes == [2, 4, 8, 10, 14, 16, 14, 14, 13, 12, 11, 10, 9, 7, 4, 1, 0]
    assert len(obs) == 20 and len(leaves) == 151 and largest == 25
    return obs, leaves


def generate():
    obs, leaves = search()

    def tree(w):
        if w in leaves:
            i, j = leaves[w]
            return f"(.leaf {i} {j})"
        assert len(w) <= 16
        sep = "\n  " if len(w) < 8 else " "
        return "(.fork " + tree(w + (1,)) + sep + tree(w + (2,)) + ")"

    entries = ",\n".join(f"  ⟨{list(w)}, {use}, {depth}⟩"
                           for w, (_, use, depth) in obs.items())
    source = f"""import ExtraPairs
import Weight

namespace Runs

-- Regenerate with tight.py. Each obstruction cites a subset of extendedPairs.
def tightAtlas : List Obstruction := [
{entries}
  ]

def tightTree : Tree :=
  {tree(())}

def tightForbidden := tightAtlas.map Obstruction.word

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem tight_obstructions : tightAtlas.all validateExtended = true := by decide +kernel

theorem tight_covered : covers tightForbidden tightTree [] = true := by decide +kernel

theorem tight_checked : boundsOK 25 16 tightTree [] = true := by decide +kernel

/-- Sum counts original entries. Length counts completed runs. -/
theorem tight_limits (w : List Nat) (hr : RealBlock w) (hb : ∀ a ∈ w, a = 1 ∨ a = 2) :
    w.sum ≤ 25 ∧ w.length ≤ 16 :=
  bounds_bound 25 16 tightForbidden tightTree tight_covered
    (exclude_extended tightAtlas tight_obstructions) tight_checked w hr hb

theorem tight_bound (w : List Nat) (hr : RealBlock w) (hb : ∀ a ∈ w, a = 1 ∨ a = 2) :
    w.sum ≤ 25 := (tight_limits w hr hb).1

#print axioms Runs.tight_obstructions
#print axioms Runs.tight_covered
#print axioms Runs.tight_checked
#print axioms Runs.tight_limits
#print axioms Runs.tight_bound

end Runs
"""
    path = Path(__file__).resolve().parent / "lean" / "Tight.lean"
    with path.open("w", encoding="utf-8", newline="\n") as f:
        f.write(source)
    print(len(obs), "obstructions,", len(leaves), "leaves.")


if __name__ == "__main__":
    generate()
