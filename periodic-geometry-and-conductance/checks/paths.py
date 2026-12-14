"""Check the printed current paths and the Gaussian numerical example exactly.
Independent of the Lean and network solvers. Uses only the standard library.
"""
from collections import Counter
from fractions import Fraction
from math import isqrt

common = (3,7,14,18,21,24,26,30,31,35,38,42,45,49,50,54,57,60,63,66,73,77)
routes = {"A": [(0,*common,84), (1,*common,78,85)],
          "B": [(0,7,11,18,25,27,30,36,39,42,49,53,60,67,74,77,84)]}


def check(name):
    m = {"A":49, "B":52}[name]
    sign = {"A":1, "B":-1}[name]
    occupied = {x for x in range(84) if x%12 in (0,2,6) or sign*x%14 in (1,3,7)}
    # Vertical displacement is congruent to 4d. Directly enumerate every
    # integer point within the radius, without rounding a square root.
    radius = isqrt(60)
    n = {}
    for d in range(1,radius+1):
        for t in range(-radius,radius+1):
            if (t-4*d)%14 or t*t+d*d>60:
                continue
            assert d not in n
            n[d] = d*d+t*t
    assert n == {1:17,2:40,3:13,4:20,6:52,7:49}
    assert max(i for i in n.values() if i < 49)==40
    assert not any(52 < i <=60 for i in n.values())
    current = Counter()
    divergence = Counter()
    for route in routes[name]:
        assert route[-1]-route[0] == 84
        for x,y in zip(route,route[1:]):
            assert x%84 in occupied and y%84 in occupied and x<y and n[y-x] <= m
            current[x%84,y-x] += 1
            divergence[y%84] += 1
            divergence[x%84] -= 1
    assert not any(divergence.values())
    winding = sum(j*((x+d)//84) for (x,d),j in current.items())
    critical = sum(j*j for (x,d),j in current.items() if n[d]==m)
    shorter = sum(j*j for (x,d),j in current.items() if n[d]<m)
    assert (winding,critical,shorter)==({"A":(2,10,79),"B":(1,1,15)}[name])
    print(name,"horizontal current, critical and shorter squared currents",winding,critical,shorter)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check("A")
    check("B")
    q=Fraction(1,32)
    alpha=Fraction(2,5)-Fraction(79,25)*q**9
    beta=1+336*62**4*q**9
    bound=alpha/(beta*q**3)
    assert bound > 13105
    print("For q=1/32 the exact lower bound on K_A/K_B is",bound)
    print("Above 13105. This is a lower bound, not the exact conductance ratio.")
