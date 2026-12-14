"""Numerical tests for a coupled U(3,2) system. Requires NumPy only."""
from math import pi
from itertools import product
import numpy as np

def ex(t):
    return np.exp(1j*t)

def givens(n,i,j,theta,phi):
    M=np.eye(n,dtype=complex)
    M[i,i]=M[j,j]=np.cos(theta)
    M[i,j]=ex(phi)*np.sin(theta)
    M[j,i]=-np.conj(M[i,j])
    return M

def boost(i,j,s):
    M=np.eye(5,dtype=complex)
    M[i,i]=M[j,j]=np.cosh(s)
    M[i,j]=M[j,i]=np.sinh(s)
    return M

J=np.diag([1,1,1,-1,-1])
X=[givens(5,0,2,.4,.2)@boost(0,3,.61)@boost(1,4,.35)@givens(5,3,4,.8,-.7),
   givens(5,1,2,.8,-.2)@boost(2,4,.51)@boost(1,3,-.86)@givens(5,0,1,.4,-.5)]
delay=np.array([[1,2,1,0,0],[2,3,1,0,0]])
for a in X:
    assert np.max(abs(a.conj().T@J@a-J))<1e-13
assert np.linalg.norm(X[0]@X[1]-X[1]@X[0])>.1

def mat(w,z):
    P=np.tile(np.eye(5,dtype=complex),(len(z),1,1))
    for k in w:
        P=(P@X[k])*(z[:,None]**delay[k])[...,None,:]
    return P

def f(P):
    return np.linalg.slogdet(P[:,3:,3:])[1]/2

def join(P,Q):
    A=np.linalg.solve(P[:,3:,3:],P[:,3:,:3])
    B=Q[:,:3,3:]@np.linalg.inv(Q[:,3:,3:])
    return A@B

def call_test(y,ref):
    # Numerical diagnostic of positive-part inequalities at selected thresholds.
    assert abs(np.mean(y))<1e-9
    for t in np.linspace(-4,3,57):
        a=np.mean(np.maximum(y-t,0))
        b=np.mean(np.maximum(ref-t,0))
        assert a<b+.002

def main():
    theta=2*pi*(np.arange(4096)+.5)/4096
    z=ex(theta)
    U=np.log(abs(1+z))
    ref=np.log(abs((1+z)/(1-z)))
    P=mat([0,1,0,1],z)
    Q=mat([1,1,0],z)
    W=join(P,Q)
    corr=np.linalg.slogdet(np.eye(2)+W)[1]/2
    err=np.max(abs(f(P@Q)-f(P)-f(Q)-corr))
    assert err<1e-11
    assert np.max(abs(join(mat([0,1],np.array([0.])),Q[:1])))<1e-14
    assert np.max(np.linalg.svd(W,compute_uv=False))<1
    sv=np.linalg.svd(P,compute_uv=False)
    assert np.max(abs(f(P)-np.log((sv[:,:2]+1/sv[:,:2])/2).mean(axis=1)))<1e-10
    call_test(corr,U)
    print("Join residual below 1e-11. Contraction, vanishing, Cartan and hinge samples passed.")
    # Equal multisets of all length-3 cyclic blocks. Different order.
    w1=[0,0,0,1,0,1,1,1]
    w2=[0,0,0,1,1,1,0,1]
    def finite(w):
        ww=w+w
        blocks=sorted(tuple(ww[i:i+3]) for i in range(len(w)))
        assert blocks==list(product((0,1),repeat=3))
        b=sum(f(mat(word,z)) for word in blocks)/24
        eig=np.linalg.eigvals(mat(w,z))
        g=np.log(np.sort(abs(eig),axis=1)[:,-2:]).sum(axis=1)/16
        assert abs(np.mean(3*(g-b)))<.002
        for t in np.linspace(-3,1,41):
            assert np.mean(np.maximum(3*(g-b)-t,0))<=np.mean(np.maximum(U-t,0))+.003
        return g
    diff=3*(finite(w1)-finite(w2))
    rms=np.sqrt(np.mean(diff**2))
    assert .001<rms<pi/2
    assert abs(np.mean(diff))<.003
    for t in np.linspace(-4,4,41):
        assert np.mean(np.maximum(diff-t,0))<=np.mean(np.maximum(ref-t,0))+.003
    print("Two periodic laws with identical triples. Sampled scaled RMS",round(float(rms),5))
    print("These numerical tests check examples only.")

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    main()
