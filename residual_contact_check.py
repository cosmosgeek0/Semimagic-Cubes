"""Fixed residual-contact certificate, extracted from the original 67-member
checkpoint: residual_contacts.py (trace_cosets/local_uniqueness) and
trace_quotients.py (add/elliptic_trace). Standard library only.
Contacts: admin@cosmosgeek.org; b321014@iiit-bh.ac.in.
AI-assisted reconstruction and verification; no human peer review claimed.
Run without -O. This is NOT a complete rational-point enumeration.
"""
from itertools import product
from math import gcd,isqrt
assert __debug__

def isprime(p):
    return p>=2 and all(p%k for k in range(2,isqrt(p)+1))

def primerange(a,b):
    return (p for p in range(a,b) if isprime(p))

P=(5364767,16010892,130603896)
Q=(20760030,23451145,130775497)
def add(p,P,R,a2,a4):
    if P is None:return R
    if R is None:return P
    x,y=P
    u,v=R
    if x==u and (y+v)%p==0:return None
    if x==u:
        slope=(3*x*x+2*a2*x+a4)*pow(2*y,-1,p)%p
    else:
        slope=(v-y)*pow(u-x,-1,p)%p
    X=(slope*slope-a2-x-u)%p
    return X,(slope*(x-X)-y)%p


def elliptic_trace(A,B,p):
    assert isprime(p) and p>3 and A*B*(B-A)%p
    d=4*(B-A)*pow(A,-1,p)%p
    result=0
    for x in range(p):
        chi=pow((x**3+(3*x-d)**2)%p,(p-1)//2,p)
        result+=1 if chi==p-1 else -chi
    return result


def trace_cosets(level=36,prime_limit=200,bound=None,initial=None):
    """Unbounded necessary coefficient-coset test for arbitrary full axis fibres.

    For each of the three genus-two maps H with u=xy/z, v=2x^3+A-u^3,
    the divisor class of an entire closed axis fibre minus 3*I+ is
    zero. Rotating its omitted root by zeta rotates u by zeta or zeta^-1
    and fixes v. Its orbit is a genus-zero quotient pullback, linearly
    equivalent to 3*I+. Infinities also map to I+. Thus the three H
    images of a residual have a common pair of signed coefficients, even
    after allowing unrestricted full projected elliptic fibres. Apply
    all degree-one reductions of f+ from trace_quotients and compare
    simultaneous images of actual points C(Fp), retaining all branches.
    Multiply by #E / gcd(level,#E) to discard dependence on the lifts.
    If bound is supplied use exact signed word reductions instead.
    """
    plus=add
    from math import gcd
    coeff=(set(product(range(level),repeat=2)) if bound is None else
           set(product(range(-bound,bound+1),repeat=2)))
    if initial is not None:coeff &= set(initial)
    expected={(0,0),(1,0),(0,1)} & coeff
    outcome=[]
    for p in primerange(5,prime_limit+1):
        data=[tuple(P[i] for i in perm) for perm in [(0,1,2),(0,2,1),(1,2,0)]]
        a,b,c=data[0];A=b**3-a**3;B=c**3-a**3
        if A*B*(A-B)%p==0:continue
        cubes={}
        for n in range(p):cubes.setdefault(n**3%p,[]).append(n)
        pts=[(1,1,1,0)] # all nine infinities have the same image on every H
        pts.extend((x,y,z,1) for x in range(p) for y in cubes.get((x**3+A)%p,[])
                   for z in cubes.get((x**3+B)%p,[]))
        vectors=[[] for _ in pts]
        tables=[]
        for perm in [(0,1,2),(0,2,1),(1,2,0)]:
            a,b,c=[P[i] for i in perm];A=b**3-a**3;B=c**3-a**3
            roots=cubes.get(A%p,[])
            if not roots:continue
            d=4*(B-A)*pow(A,-1,p)%p
            order=p+1-elliptic_trace(A,B,p)
            mult=order//gcd(level,order) if bound is None else 1
            def add0(s,t):return plus(p,s,t,9,-6*d)
            def mul(s,n):
                t=None
                while n:
                    if n&1:t=add0(t,s)
                    s=add0(s,s);n//=2
                return t
            for root in roots:
                def push(row):
                    x,y,z=[row[i]%p for i in perm];w=row[3];S=(x*y+root*z*w)%p
                    if not S: v=None
                    else:
                        i=pow(S,-1,p)
                        xx=d*root*z*w*x*y*i*i%p
                        yy=d*((2*x**3+A*w**3)*z**3-(x*y)**3)*i**3%p
                        assert (yy*yy-xx**3-(3*xx-d)**2)%p==0
                        v=(xx,yy)
                    return mul(add0(v,(0,-d%p)),mult)
                a0,b0=push(P+(1,)),push(Q+(1,))
                if a0 is None and b0 is None:continue
                for row,vector in zip(pts,vectors):vector.append(push(row))
                def multiples(t):
                    n=bound if bound is not None else level-1
                    w={0:None}
                    for i in range(1,n+1):w[i]=add0(w[i-1],t)
                    if bound is not None:
                        for i in range(1,n+1):w[-i]=None if w[i] is None else (w[i][0],-w[i][1]%p)
                    return w
                ta,tb=multiples(a0),multiples(b0)
                # Capture curve constant by value for later addition.
                tables.append((ta,tb,d))
        images={tuple(v) for v in vectors}
        stay=set()
        for a,b in coeff:
            v=tuple(plus(p,A[a],B[b],9,-6*d) for A,B,d in tables)
            if v in images:stay.add((a,b))
        if stay!=coeff:outcome.append((p,len(stay)))
        coeff=stay
        assert expected<=coeff
        if coeff==expected:break
    return outcome,coeff

def local_uniqueness(p=31,L=36,classes=((0,0),(0,1))):
    """Certify a simple exact local solution in every allowed residue disc.

    Points in the reduction kernel modulo p² are encoded by ('K',t), where
    t=-x/y, t in pZ/p². There formal addition is t+s. On integral points
    translation by t adds (2yt,f'(x)t) on the Weierstrass equation y²=f(x).
    These identities follow from the invariant differential dx/(2y)=dt+O(t)dt.
    """
    from itertools import combinations
    mod=p*p
    O=('K',0)
    roots=[n for n in range(1,mod) if n**3%mod==1]
    def neg(T):return ('K',-T[1]%mod) if T[0]=='K' else (T[0],-T[1]%mod)
    def plus(T,U,d):
        if T[0]=='K' and U[0]=='K':return 'K',(T[1]+U[1])%mod
        if U[0]=='K':T,U=U,T
        if T[0]=='K':
            s=T[1];x,y=U
            return (x+2*y*s)%mod,(y+(3*x*x+18*x-6*d)*s)%mod
        x,y=T;xx,yy=U
        if (x-xx)%p:
            slope=(yy-y)*pow(xx-x,-1,mod)%mod
        elif (y+yy)%p:
            slope=(x*x+x*xx+xx*xx+9*(x+xx)-6*d)*pow(y+yy,-1,mod)%mod
        else:
            if y%p:t=(xx-x)*pow(-2*y,-1,mod)%mod
            else:t=(yy+y)*pow(3*x*x+18*x-6*d,-1,mod)%mod
            assert t%p==0
            return 'K',t
        xr=(slope*slope-9-x-xx)%mod
        return xr,(slope*(x-xr)-y)%mod
    def mul(T,n,d):
        ans=O
        while n:
            if n&1:ans=plus(ans,T,d)
            T=plus(T,T,d);n//=2
        return ans
    charts=[]
    for perm in [(0,1,2),(0,2,1),(1,2,0)]:
        x,y,z=[P[i] for i in perm]
        A=y**3-x**3;B=z**3-x**3
        for eps in [1,-1]:
            d=(4*B*pow(A,-1,mod)-2-2*eps)%mod
            for root in range(1,mod):
                if (root**3-A)%mod==0:charts.append((perm,A,eps*d%mod,root,eps))
    assert len(charts)>=3
    def image(row,ch):
        perm,A,c,root,eps=ch;d=eps*c%mod;x,y,z=[row[i]%mod for i in perm];w=row[3]%mod
        s=(x*y+eps*root*z*w)%mod;n=((2*x**3+A*w**3)*z**3-(x*y)**3)%mod
        if s%p==0:
            v='K',(-root*z*w*x*y*s*pow(n,-1,mod))%mod
        else:
            h=pow(s,-1,mod)
            v=d*root*z*w*x*y*h*h%mod,d*n*h**3%mod
            assert (v[1]**2-v[0]**3-(3*v[0]-c)**2)%mod==0
        return plus(v,(0,-d%mod),c)
    def red(T):return None if T[0]=='K' else (T[0]%p,T[1]%p)
    def log(T):
        assert T[0]=='K' and T[1]%p==0
        return T[1]//p
    P1=P+(1,);Q1=Q+(1,)
    dirs=[(log(mul(image(P1,ch),L,ch[2])),log(mul(image(Q1,ch),L,ch[2]))) for ch in charts]
    A=P[1]**3-P[0]**3;B=P[2]**3-P[0]**3
    cp=[(x,y,z,1) for x in range(p) for y in range(p) for z in range(p) if
        (y**3-x**3-A)%p==0 and (z**3-x**3-B)%p==0]
    cp.extend((1,xi%p,eta%p,0) for xi,eta in product(roots,repeat=2))
    def lift(r):
        if not r[3]:
            return (1,*(next(k for k in roots if k%p==j) for j in r[1:3]),0)
        i=next((j for j in range(3) if r[j]%p==0),0)
        offsets=(0,A,B)
        lifted=list(r)
        for j in range(3):
            if j!=i:
                err=r[j]**3-r[i]**3-offsets[j]+offsets[i]
                lifted[j]=(r[j]-err*pow(3*r[j]**2,-1,mod))%mod
        return tuple(lifted)
    answer=[]
    for a,b in classes:
        target=[O if a==b==0 else image(P1 if a else Q1,ch) for ch in charts]
        cells={r for r in cp if all(red(image(lift(r),ch))==red(t) for t,ch in zip(target,charts))}
        if a==b==0:
            refs=[(1,xi,eta,0) for xi,eta in product(roots,repeat=2)]
        else:
            S=P if a else Q
            refs=[]
            for phase in product(roots,repeat=3):
                if all((phase[i]*phase[j]-phase[k])%mod==0 for (i,j,k),_,_,_,_ in charts):
                    refs.append(tuple((n*w)%mod for n,w in zip(S,phase))+(1,))
        refdict={tuple(n%p for n in r):r for r in refs}
        assert cells==set(refdict), (p,a,b,cells-set(refdict))
        witness=[]
        for r in sorted(cells):
            s=refdict[r]
            assert all(image(s,ch)==t for t,ch in zip(target,charts))
            if not s[3]:
                moved=s[:3]+(p,)
            else:
                i=next((j for j in range(3) if s[j]%p==0),0)
                tangent=[1 if j==i else s[i]**2*pow(s[j]**2,-1,p)%p for j in range(3)]
                moved=tuple((s[j]+p*tangent[j])%mod for j in range(3))+(1,)
            assert (moved[1]**3-moved[0]**3-A*moved[3]**3)%mod==0
            assert (moved[2]**3-moved[0]**3-B*moved[3]**3)%mod==0
            vectors=[(dp,dq,log(plus(image(moved,ch),neg(image(s,ch)),ch[2]))) for (dp,dq),ch in zip(dirs,charts)]
            for idx in combinations(range(len(charts)),3):
                (x,y,z),(h,i,j),(k,l,m)=[vectors[n] for n in idx]
                det=(x*(i*m-j*l)-y*(h*m-j*k)+z*(h*l-i*k))%p
                if det:break
            else:raise AssertionError(('rank below three',p,r,vectors))
            witness.append((r,idx,det))
        answer.append((a,b,witness))
    return dirs,answer


if __name__=='__main__':
    A=P[1]**3-P[0]**3; B=P[2]**3-P[0]**3
    assert Q[1]**3-Q[0]**3==A and Q[2]**3-Q[0]**3==B
    first,classes=trace_cosets(36,101)
    assert first==[(11,120),(17,72),(19,30),(29,12),(31,6),(41,4),(101,3)]
    assert classes=={(0,0),(1,0),(0,1)}
    print(first,sorted(classes))
    initial={(a,b) for a in range(1,180,36) for b in range(0,180,36)}
    second,classes=trace_cosets(180,59,initial=initial)
    assert second==[(11,5),(59,1)] and classes=={(1,0)}
    print(second,sorted(classes))
    for p,L,classes in [(31,36,[(0,0),(0,1)]),(11,180,[(1,0)])]:
        dirs,witness=local_uniqueness(p,L,classes)
        counts=[len(w) for _,_,w in witness]
        assert counts==([9,3] if p==31 else [1])
        print(p,dirs,witness)
    print('PASS: residual-contact finite certificates; proof in companion.')
