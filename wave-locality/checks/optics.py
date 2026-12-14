"""Finite linear windows, interface factors and the two-dielectric rate example."""
from collections import Counter
from fractions import Fraction
from cmath import exp
from math import pi,cos,sin,log

def pair(L,p,K):
    q=L+((2-L)%4)
    V="0"*q+"100"*p
    U="00"
    return V*K+U*K+"0"*q,(U+V)*K+"0"*q

def windows(w,L):
    return Counter(w[i:i+L] for i in range(len(w)-L+1))

def centre(w):
    # Exact power via the layers. Scale each 0 by sqrt(2), each 1 by 2.
    a,b,c,d=1,0,0,1
    for x in w:
        if x=="0": a,b,c,d=a-b,a+b,c-d,c+d
        else: a,b,c,d=-4*b,a,-4*d,c
    det=1<<(len(w)+w.count("1"))
    assert a*d-b*c==det
    return Fraction(4*det,2*det+a*a+b*b+c*c+d*d)

def factors(w):
    n=[1]+[1+int(x) for x in w]+[1]
    return list(zip(n,n[1:]))

def loss(letters,h):
    # Flux-normalised interfaces with delays.
    c,d=0j,1+0j
    for n,m in letters:
        r=(m/n)**.5
        a,b=(r+1/r)/2,(r-1/r)/2
        c,d=(c*a+d*b)*exp(2j*m*h),c*b+d*a
    return log(abs(d))

def physical(w,h):
    a,b,c,d=1.,0.,0.,1.
    for bit in w:
        n=1+int(bit)
        r,s=cos(n*h),sin(n*h)
        a,b,c,d=a*r-b*s*n,a*s/n+b*r,c*r-d*s*n,c*s/n+d*r
    return .5*log((a*a+b*b+c*c+d*d+2)/4)

def partitions(letters,L,h):
    # Each cut pays exactly one log defect over all residues.
    n=len(letters)
    total=0.
    for r in range(L):
        edges=[0]+[j for j in range(1,n) if j%L==r]+[n]
        total+=sum(loss(letters[i:j],h) for i,j in zip(edges,edges[1:]))
    rhs=sum(loss(letters[:i],h)+loss(letters[i:min(i+L,n)],h)-
            loss(letters[:min(i+L,n)],h) for i in range(1,n))
    assert abs(total-L*loss(letters,h)-rhs)<1e-9
    return total

def main():
    assert __debug__
    for L,p,K in [(4,2,4),(7,4,6),(17,5,4)]:
        a,b=pair(L,p,K)
        assert len(a)==len(b)
        assert all(windows(a,k)==windows(b,k) for k in range(1,L+1))
        assert centre(a)==1
        assert centre(b)==Fraction(4*(4**(p*K)),(1+4**(p*K))**2)
        print("L,p,K",L,p,K,"slices",len(a),"centre transmissions",1,float(centre(b)))
        for i in range(17):
            h=pi*(i+.37)/17
            for w in a,b:
                assert abs(loss(factors(w),h)-physical(w,h))<1e-9
        h=pi*.2391
        assert abs(partitions(factors(a),L-1,h)-partitions(factors(b),L-1,h))<1e-9
    print("Linear windows, exact central powers, interface and shifted partition checks passed.")

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    main()
