from fractions import Fraction as Q
from itertools import combinations
from math import isqrt

def mul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]+=a*b
    return r
def cube(p): return mul(mul(p,p),p)

f=[(48,-24,-8),(6,24,-64),(27,42,-60),(45,-42,-36)]
cc=list(map(cube,f))
assert all(cc[0][i]+cc[1][i]==cc[2][i]+cc[3][i]
           for i in range(7))
assert all(4*(f[0][i]+f[1][i])==3*(f[2][i]+f[3][i])
           for i in range(3))
assert [p[0]*q[1]-p[1]*q[0] for p,q in combinations(f,2)]==[
    1296,2664,-936,-396,-1332,-3024]

def complete(u):
    assert len(u)==3 and len(set(u))==3
    assert all(type(x) is int and x>0 for x in u)
    j=min(range(3),key=u.__getitem__)
    other=[i for i in range(3) if i!=j]
    a,b=(u[i] for i in other)
    h=u[j]
    B,C=a*b,a**3+b**3
    if h**3*C>=B**3: return None
    lo,hi=1,isqrt(B-1)
    while lo<=hi:
        w=(lo+hi)//2
        F=h**3*(C+3*B*w-w**3)-(B-w*w)**3
        if F<0: lo=w+1
        elif F>0: hi=w-1
        else:
            if w==h: return None
            x=Q(h*(a*a+b*w),B-w*w)
            y=Q(h*(b*b+a*w),B-w*w)
            assert x.denominator==y.denominator==1
            v=[0,0,0]
            v[other[0]],v[other[1]],v[j]=int(x),int(y),w
            ds=[r**3-s**3 for r,s in zip(u,v)]
            assert len(set(ds))==1 and ds[0]!=0
            return tuple(v)
    return None

assert complete((34,16,15))==(33,9,2)
assert complete((33,9,2))==(34,16,15)
assert complete((168,140,207))==(126,14,183)
assert complete((6,3,2)) is None
assert complete((3,4,5)) is None
print("Exact certificates passed; Enigma 3 is not solved.")
