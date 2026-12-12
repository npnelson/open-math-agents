"""Exact certificate for a minimum three-ququart GUPB. Python 3, no packages."""
from itertools import combinations
from collections import Counter

A = [
 (1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),
 (0,78,-30,-97),(78,0,-97,30),(30,-97,0,-78),(97,30,78,0),
 (8,27,12,18),(27,-8,18,-12),(12,-18,-8,27),(18,12,-27,-8),
 (0,0,3,-2),(0,0,2,3),(3,2,0,0),(2,-3,0,0),
 (6,-9,-4,-6),(9,6,6,-4),(4,-6,6,9),(6,4,-9,6),
 (0,4,-9,0),(4,0,0,9),(9,0,0,-4),(0,9,4,0)]
# Digit e means zeta^e, zeta = exp(pi*i/3). Digit 9 means zero.
bob = "0999 0009 9099 0390 0933 9909 9030 9990 9032 9034 0953 0913 0590 0190 0449 0229 9050 0931 0935 9010 0209 0592 0194 0409".split()
C = ([(6,-3,-2,0),(8,-4,-2,0),(4,-4,-1,0),(3,-3,-1,0)]*2
   + [(1,1,0,5),(1,1,0,6),(1,2,0,5),(1,2,0,6)]*2
   + [(6,0,24,-1),(5,0,15,-1),(6,0,18,-1),(5,0,20,-1)]*2)
roots=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def dot(x,y):return sum(u*v for u,v in zip(x,y))
def zero_B(i,j):
    terms=[roots[(int(v)-int(u))%6] for u,v in zip(bob[i],bob[j]) if u!='9' and v!='9']
    return all(sum(a)==0 for a in zip(*terms))

def checkorth(A,C):
    edges=[0]*3
    for i,j in combinations(range(24),2):
        o=(dot(A[i],A[j])==0,zero_B(i,j),dot(C[i],C[j])==0)
        assert any(o),(i,j,o)
        for h,t in enumerate(o):edges[h]+=t
    print('orthogonal pairs by party',edges)

def rank(M,p):
    pivots={}
    for v in M:
        v=list(v)
        for i,w in pivots.items():
            if v[i]:v=[(a-v[i]*b)%p for a,b in zip(v,w)]
        i=next((j for j,x in enumerate(v) if x%p),None)
        if i is not None:
            u=pow(v[i],-1,p)
            pivots[i]=[(a*u)%p for a in v]
    return len(pivots)

def det3(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def normal(rows,p):
    return [(-1)**i*det3(*(v[:i]+v[i+1:] for v in rows))%p for i in range(4)]

def verify(p=103,w=47):
    # The map Z[zeta] -> F_p exists since zeta^2-zeta+1 is minimal.
    assert p>2 and all(p%k for k in range(2,p) if k*k<=p)
    assert (w*w-w+1)%p==0
    B=[tuple(0 if v=='9' else pow(w,int(v),p) for v in s) for s in bob]
    for party,X,Y,Z in (('A',A,B,C),('B',B,C,A),('C',C,A,B)):
        assert len(X)==24 and all(len(x)==4 and any(x) for x in X)
        assert rank(X,p)==4
        W=[tuple(y*z%p for y in r for z in s) for r,s in zip(Y,Z)]
        seen=set()
        indep=0
        for I in combinations(range(24),3):
            n=normal([X[i] for i in I],p)
            if not any(n):continue
            indep+=1
            T=tuple(i for i,x in enumerate(X) if dot(n,x)%p)
            assert all(i not in T for i in I)
            if T in seen:continue
            seen.add(T)
            assert len(T)>=16 and rank([W[i] for i in T],p)==16,(party,I,T)
        print(p,party,'independent triples',indep,'sets',len(seen),
              'by survivors',sorted(Counter(map(len,seen)).items()))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    assert len(bob)==24 and all(len(s)==4 and set(s)<=set('0123459') for s in bob)
    checkorth(A,C)
    verify()
    verify(1000003,next(x for x in range(2,1000003) if (x*x-x+1)%1000003==0))
    print('PASS')
