"""Free translation classes at 32 sites via affine hulls. No parity enumeration needed to group the orbits."""
from collections import defaultdict,Counter
from itertools import combinations
from functools import lru_cache

def types(size, ceiling=5):
    if size == 0:
        yield ()
    for a in range(min(ceiling, size),0,-1):
        for tail in types(size-a,a):
            yield (a,)+tail


def free_orbits(parts, chosen):
    # Put the chosen factor last, so toggling bit 4 adds the involution.
    powers = list(parts)
    powers.remove(chosen)
    powers.append(chosen)
    def add(i,j):
        a = s = 0
        for b in powers:
            a |= (((i>>s)+(j>>s)) & ((1<<b)-1)) << s
            s += b
        return a
    perm = [[add(i,j) for i in range(16)] for j in range(16)]
    seen = set()
    for x in range(1<<16):
        if x in seen:
            continue
        word = x | ((65535 ^ x)<<16)
        R = {sum(((word>>i)&1)<<j for j,i in enumerate(p)) for p in perm}
        R |= {65535 ^ t for t in R}
        assert not R.intersection(seen)
        seen.update(R)
        if len(R)==32:
            yield frozenset(R)
    assert len(seen)==65536


def fibres(orbits):
    # By the affine equality criterion (Lemma 2), tied orbits lie in
    # one six-flat. A five-flat ties with precisely its parallel copies.
    # An orbit spanning a six-flat can tie only with its complement there.
    directions = defaultdict(list)
    done = set()
    for orbit in orbits:
        if orbit in done:
            continue
        x = min(orbit)
        L = {0}
        for v in orbit:
            if x^v not in L:
                L.update([u^x^v for u in L])
                if len(L)>64:
                    break
        done.add(orbit)
        if len(L)==32:
            directions[frozenset(L)].append(orbit)
            continue
        if len(L)==64:
            complement = frozenset({x^v for v in L}-orbit)
            if complement in orbits:
                assert complement not in done
                done.add(complement)
                yield [orbit,complement]
                continue
        yield [orbit]
    yield from directions.values()
    assert done == orbits


def cuts(fibre):
    # Keep only comparisons of answers. Changing an offset by h toggles
    # the parity by a lower-order count fixed in this fibre. Opposite pairs
    # within a probe contribute nothing. Translate one site to the origin.
    cols = [[sum(((x>>j)&1)<<i for i,x in enumerate(sorted(O))) for j in range(16)] for O in fibre]
    full=(1<<len(cols))-1
    masks=set()
    for a,b,c,d,e in combinations(range(1,16),5):
        ans=sum(((v[0]&v[a]&v[b]&v[c]&v[d]&v[e]).bit_count()%2)<<i for i,v in enumerate(cols))
        if ans & 1: ans ^= full
        if ans: masks.add(ans)
    return sorted(masks)


def costs(f):
    m=len(f)
    if m==1: return (0,0)
    if m==2: return (1,1)  # independent columns of a six-flat
    qs=cuts(f)
    full=(1<<m)-1
    # Check all permitted columns have a distinguishing subset of
    # each reported size. The size-28 case uses a difference-set lower bound.
    width=(m-1).bit_length()
    @lru_cache(None)
    def solve(states,k,adaptive):
        if any(s.bit_count()>2**k for s in states):return False
        if not states:return True
        for q in qs:
            blocks=tuple(sorted(v for s in states for v in (s&q,s&~q) if v.bit_count()>1))
            if blocks==states:continue
            if adaptive:
                if all(solve((s,),k-1,True) for s in blocks):return True
            elif solve(blocks,k-1,False):return True
        return False
    if m==28:
        # In binary column space the full rows have rank six and fill
        # all 64 differences. A deck of five tests cannot be injective.
        rows=[sum(((q>>i)&1)<<j for j,q in enumerate(qs)) for i in range(m)]
        diff={a^b for a in rows for b in rows}
        assert len(diff)==64 and all(u^v in diff for u in diff for v in diff)
        assert len(set(rows))==28
        fixed=6
    else:
        fixed=next(k for k in range(width,m) if solve((full,),k,False))
    adaptive=next(k for k in range(width,fixed+1) if solve((full,),k,True))
    return fixed,adaptive


def main():
    for parts in types(5):
        for chosen in sorted(set(parts),reverse=True):
            orbits=set(free_orbits(parts,chosen))
            groups=list(fibres(orbits))
            assert sum(map(len,groups))==len(orbits)
            hist=dict(sorted(Counter(map(len,groups)).items()))
            budgets=Counter((len(f),*costs(f)) for f in groups)
            print('x'.join(str(2**p) for p in parts),2**chosen,len(orbits),hist,sorted(budgets),flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    main()
