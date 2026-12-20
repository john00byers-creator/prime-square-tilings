"""Symbolic boundary-layer check. Python 3.10+, standard library only."""
from itertools import product
from math import gcd, isqrt
from typing import NamedTuple

class Form(NamedTuple):
    """The linear expression (a*p+b*n)/12."""
    a: int
    b: int
    def __add__(self,x):
        if x==0:return self
        return Form(self.a+x.a, self.b+x.b)
    __radd__=__add__
    def __neg__(self):return Form(-self.a,-self.b)
    def __sub__(self,x):return self+(-x)
    def __rsub__(self,x):return -self+x
    def __mul__(self,k):
        assert type(k)==int
        return Form(self.a*k,self.b*k)
    __rmul__=__mul__
    def __bool__(self):return bool(self.a or self.b)
p,n=Form(12,0),Form(0,12)
m=p-n
pairs=[(x,y) for x in range(4) for y in range(4-x)]
def coeff(x):return x if x else (0,0)
def div(x,i):
    a,b=coeff(x)
    assert a%i==b%i==0
    return Form(a//i,b//i)
def equal(x,it=None):
    # An accidental equality at an untested prime must stop the run.
    if not x:return True
    a,b=coeff(x)
    if b and (3*a+b)*(2*a+b)<0:
        if it and (a*it[0][1]+b*it[0][0])*(a*it[1][1]+b*it[1][0])>0:return False
        den=abs(b)//gcd(a,b)
        assert den<=LIMIT or any(den%i==0 for i in range(2,isqrt(den)+1)),(den,a,b)
    return False
def trim(interval,*xs):
    lo,hi=interval
    for x in xs:
        a,b=coeff(x)
        if not b:
            if a<0:return
        elif b>0:
            if a*lo[1]+b*lo[0]<0:lo=(-a,b)
        elif a*hi[1]+b*hi[0]<0:hi=(a,-b)
    # Check a collapsed interval for exceptional primes.
    if lo[0]*hi[1]<hi[0]*lo[1]:return lo,hi
    if lo[0]*hi[1]==hi[0]*lo[1]:equal(lo[1]*n-lo[0]*p)
def val(j,u,v):
    return (j%2)*u+(j//2)*v
def weight(j):return j%2+j//2
def check(case,t,depth):
    # I = long ends 1,1 and short ends n,m-n. III = 2,1 and 3c+d=p.
    I=case=="I"
    c,d=(n,m-n) if I else (3*n-p,4*p-9*n)
    W=[0,c,d,c+d]
    root=(1,1,3,3) if I else (0,1,1,3)
    nodes=[0]*(depth+1)
    def step(S,Y,X,T,rem,interval,AC):
        i=len(S)
        nodes[i-1]+=1
        if i>depth:
            print('survivor',case,t,S,Y,X,T,interval,AC)
            raise RuntimeError('increase depth')
        base=[sum(val(S[j][q],*Y[i-j]) for j in range(1,i)) for q in range(4)]
        # Compute the coefficient of T from TY, matching its reflected partner.
        def extend(x,y,u,v,F,A,C,it):
            if i*2>=t and i<=t:
                G=S[t-i] if i*2>t else F
                if not I:
                    if any(weight(F[q])+weight(G[5-q])>2 for q in (2,3)):return
                if i*2==t:
                    it=trim(it,n-sum(val(q,d,c) for q in F[:2]),m-sum(val(q,d,c) for q in F[2:]))
                    if not it:return
            if not I and i>=t:
                # One extra long-end cell. Its distance from one end is <=t.
                masks=S+[F]; short=Y+[(u,v)]
                def possible(e):
                    k=abs(e)
                    if not short[k][int(e<0)]:return False
                    for j in range(i+1):
                        for q in (2,3):
                            total=weight(masks[j][q])
                            if j>=k:total+=val(masks[j-k][q],int(e>0),int(e<0))
                            if not 1<=total<=2:return False
                    return True
                if not any(possible(e) for k in range(1,t+1) for e in (k,-k)):return
            if A is None:
                if 2*i>=t:return
                z=0
            else:
                j,k,l,r=F
                D=A*(r//2-l//2)+C*(j//2-k//2)-T[0]*u-sum(T[q]*Y[i-q][0] for q in range(1,i))
                aa,bb=coeff(c);a,b=coeff(D)
                z,rest=divmod(b,bb)
                if rest or a!=z*aa:
                    # Test possible integers by a conservative size bound instead.
                    # On the retained interval, c >= p/5.
                    M=1+5*(abs(a)+abs(b))//12
                    for h in range(-M,M+1):equal(D-h*c,it)
                    return
                if i*2==t and z%2==0:return
                if i*2>t and z!=(T[t-i] if i<=t else 0):return
            step(S+[F],Y+[(u,v)],X+[(x,y)],T+[z],rem-u-v,it,(A,C))
        for x,y in pairs:
            A,C=AC
            if A is None and x!=y:
                if x<y:continue
                # Both scans can be oriented to give A,C positive.
                for j,k,l,r in product(range(4),repeat=4):
                    if j==k or l==r:continue
                    A=div(W[k]-W[j],x-y)
                    C=div(W[r]-W[l],x-y)
                    u=p-div(m*(x+y)+A*(x-y),2)-base[0]-W[j]
                    v=p-div(n*(x+y)+C*(x-y),2)-base[2]-W[l]-u
                    it=trim(interval,A,C,m-A,n-C,u,v,rem-u-v)
                    if it:extend(x,y,u,v,(j,k,l,r),A,C,it)
                continue
            a=A or 0
            f=C or 0
            B=[p-div(M*(x+y)+s*(x-y),2)-base[q] for q,(M,s) in enumerate(((m,a),(m,-a),(n,f),(n,-f)))]
            if I:
                for j in range(4):
                    u=B[0]-W[j]
                    it=trim(interval,u,rem-u)
                    if not it:continue
                    for k in range(4):
                        if not equal(B[1]-u-W[k],it):continue
                        for l in range(4):
                            v=B[2]-W[l]-u
                            it2=trim(it,v,rem-u-v)
                            if it2:
                                for r in range(4):
                                    if equal(B[3]-u-v-W[r],it2):extend(x,y,u,v,(j,k,l,r),A,C,it2)
            else:
                for j in range(4):
                    if not equal(B[0]-W[j],interval):continue
                    for k in range(4):
                        u=B[1]-W[k]
                        for l in range(4):
                            if not equal(B[2]-u-W[l],interval):continue
                            for r in range(4):
                                v=B[3]-u-W[r]
                                it=trim(interval,u,v,rem-u-v)
                                if it:extend(x,y,u,v,(j,k,l,r),A,C,it)
    step([root],[(c,d)],[(1,1) if I else (2,1)],[0 if I else 1],p-c-d,
         ((1,3),(1,2)) if I else ((2,5),(4,9)),(None,None) if I else (c,d))
    print(case,t,depth,nodes,flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run with assertions enabled")
    LIMIT=67
    for t in (2,4,6,8,10):
        for case in ('I','III'):check(case,t,12)
