"""Independent checks for the lower construction. Python 3.10+, standard library."""
from collections import Counter
from math import cosh, sinh, acosh, log, sqrt, cos, pi
from cmath import exp, sqrt as csqrt
from math import gcd

def word(L,m,j):
    return tuple((j*k)%m if a==0 else -1 for k in range(m) for a in range(L))

def hist(w,L):
    v=w+w
    return Counter(v[t:t+L] for t in range(len(w)))

def mul(P,Q):
    a,b,c,d=P
    e,f,g,h=Q
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)

def letter(k,m,s,t):
    z=exp(1j*t)
    if k<0: return z,0,0,1
    b=exp(2j*pi*k/m)*sinh(s)
    return cosh(s)*z,b,b.conjugate()*z,cosh(s)

def direct(w,m,s,t):
    P=(1,0,0,1)
    for k in w:
        P=mul(P,letter(k,m,s,t))
    # Determinant comes from the individual letters. Numerical ad-bc can cancel.
    a,b,c,d=P
    h=(a+d)/2
    u=csqrt(h*h-exp(1j*len(w)*t))
    return log(max(abs(h+u),abs(h-u)))/len(w)

def closed(L,m,j,s,t):
    return acosh(max(1.,cosh(s)*abs(cos((L*t+2*pi*j/m)/2))))/L

def explicit_checks():
    n=0
    worst=0.
    for L in [1,2,4,7]:
        for m in [3,4,5,7,11]:
            base=hist(word(L,m,1),L)
            assert len(base)==m*L and set(base.values())=={1}
            for j in range(1,m):
                if gcd(m,j)!=1:
                    continue
                w=word(L,m,j)
                assert hist(w,L)==base
                for i in range(47):
                    t=(i+.2718)*2*pi/47
                    s=0.78
                    a=direct(w,m,s,t)
                    b=closed(L,m,j,s,t)
                    worst=max(worst,abs(a-b))
                    assert abs(a-b)<3e-9
                    n+=1
            # A repeated phase doesn't generate the common law.
            assert hist(word(L,m,0),L)!=base
            assert hist(word(L,m,1),L+1)!=hist(word(L,m,m-1),L+1)
            if m==4:
                P=(1,0,0,1)
                for k in word(L,m,1):
                    P=mul(P,letter(k,m,.78,pi/(2*L)))
                assert max(abs(x-y) for x,y in zip(P,(1,0,0,1)))<1e-11
                assert abs(L*direct(word(L,m,3),m,.78,pi/(2*L))-.78)<1e-11
    print("Full-period eigenvalue comparisons",n,"maximum discrepancy",format(worst,".3g"))

def phase_grid():
    # The table illustrates convergence only. It is not used as a proof.
    print("m   s      scaled predictor RMS    scaled Bayes RMS    scaled pair RMS")
    for m,s in [(5,2),(7,4),(17,6),(31,8),(67,9)]:
        samples=32768
        sq=bayes=pair=0.
        logC=log(cosh(s))
        for k in range(samples):
            t=2*pi*(k+.381966)/samples
            v=[closed(1,m,j,s,t)-logC for j in range(1,m)]
            ave=sum(v)/(m-1)
            sq+=v[0]*v[0]
            bayes+=sum((x-ave)**2 for x in v)/(m-1)
            pair+=(closed(1,4,1,s,t)-closed(1,4,3,s,t))**2
        a,b,c=(sqrt(x/samples) for x in (sq,bayes,pair))
        print(f"{m:2d}  {s:2d}          {a:.6f}                {b:.6f}           {c:.6f}")
        assert b<=a+.002 and a<pi/sqrt(12)+.002 and c<pi/2+.002
    assert b>.89 and c>1.54
    print("Limits",pi/sqrt(12),pi/2)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    explicit_checks()
    phase_grid()
