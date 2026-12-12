"""Second check directly over Z[sqrt(-3)], without any modular reduction.
Each Bob row is multiplied by 2. Integer pairs represent a+b*sqrt(-3).
Uses exact fraction-free elimination with pivoting, including rectangular inputs.
"""
from itertools import combinations
from collections import Counter
from verify import A, bob, C

zero=(0,0)
one=(1,0)
def mul(x,y):
    a,b=x
    c,d=y
    return a*c-3*b*d,a*d+b*c
def sub(x,y):return x[0]-y[0],x[1]-y[1]
def conj(x):return x[0],-x[1]
def divide(x,y):
    if y==one:return x
    a,b=mul(x,conj(y))
    d=y[0]**2+3*y[1]**2
    assert d>0 and a%d==b%d==0
    return a//d,b//d
def lift(X):return [[(x,0) for x in v] for v in X]
def overlap(x,y):
    terms=[mul(conj(a),b) for a,b in zip(x,y)]
    return tuple(map(sum,zip(*terms)))
def rank(rows):
    # Select pivots from the active submatrix and take fraction-free Schur
    # complements. No normalization of vectors or rounding takes place.
    r=0
    prev=one
    while rows and rows[0]:
        pivot=next(((i,j) for i,row in enumerate(rows)
                    for j,x in enumerate(row) if x!=zero),None)
        if pivot is None:break
        i,j=pivot
        v=rows[i]
        a=v[j]
        J=[h for h in range(len(v)) if h!=j]
        rows=[[divide(sub(mul(a,row[h]),mul(row[j],v[h])),prev) for h in J]
              for k,row in enumerate(rows) if k!=i]
        prev=a
        r+=1
    return r

def verify_direct():
    table=dict(zip('0123459',[(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1),zero]))
    parties=lift(A),[[table[i] for i in s] for s in bob],lift(C)
    assert all(len(X)==24 and all(len(x)==4 and overlap(x,x)[0]>0 for x in X)
               for X in parties)
    pairs=Counter()
    for i,j in combinations(range(24),2):
        colors=tuple(k for k,X in enumerate(parties) if overlap(X[i],X[j])==zero)
        assert colors
        pairs[len(colors)]+=1
    print('pairs by multiplicity',dict(pairs))
    for i,X in enumerate(parties):
        Y,Z=parties[i-1],parties[i-2]
        # Reverse tensor order relative to verify.py, which preserves rank.
        W=[[mul(y,z) for z in zs for y in ys] for ys,zs in zip(Y,Z)]
        assert rank(X)==4
        # Count every possible flat via exact ranks of 3- and 4-row subsets.
        bases={I for I in combinations(range(24),4) if rank([X[j] for j in I])==4}
        ext={}
        for I in bases:
            for j in I:
                J=tuple(h for h in I if h!=j)
                ext.setdefault(J,set()).add(j)
        masks={tuple(sorted(v)) for v in ext.values()}
        histogram=Counter()
        for S in masks:
            assert rank([W[j] for j in S])==16,(i,S)
            histogram[len(S)]+=1
        print('ABC'[i],len(bases),'bases',len(ext),'independent triples',
              len(masks),'sets',sorted(histogram.items()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    verify_direct()
    print('PASS')
