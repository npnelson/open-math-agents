# A uniform four-thirds lower bound for the cyclic minimum modulus

The later exchange argument improves the unconditional coefficient to $43/32$ and proves the half-loss bound whenever $(A-A)\cap2(A-A)$ contains a nonzero element. The sharpness examples below still describe the maximum loss at a prescribed high-order step. [Exchange argument](ExchangeClosure.md)

**Theorem.** If $A\subset\mathbb Z/N\mathbb Z$ is valid in Fonollosa’s sense, $N>0$, and $n=|A|\ge3$, then

$$
                     3N\ \ge\ 4\cdot 2^{n-1}.
$$

Some admissible pair of labels has normalized short-return loss at most **$2/3$**. The previous unconditional coefficient was $21/16$ in this project. Its proof bounded the loss at an admissible pair by $3/4$. The proposed half-loss bound would give $11/8$ and holds through eight labels. The proof below applies to pattern-free sets at every size, as well as sets containing a doubling path. The coefficient $4/3$ follows from a written proof with a finite incidence check. [Original problem](https://arxiv.org/abs/2607.08366) · [Earlier return proof](README.md#proof) · [Eight-label theorem](EightLabels.md)

## Choose a step that survives repeated doubling

Anchor at any $a\in A$. Sums of subsets of the $n-1$ other labels, translated by $-a$, are all distinct. Put $m=n-2$ and $K=2^{\lfloor m/2\rfloor+2}$. For $n\ge5$, $K<2^{n-1}$. If $K(b-a)=0$ for every $b\in A$, all those distinct subset sums would lie in the kernel of multiplication by $K$, of size at most $K$ in a cyclic group. Choose $b$ with $K(b-a)\ne0$ and write $g=b-a$. In particular $4g\ne0$. Sizes three and four already have a pair with loss at most one half. [Small cases](BetterPairs.md)

Use the reduced faces of the short returns at $a,b$. A face $(U,V)$ consists of masks containing every coordinate of $U$ and omitting every coordinate of $V$; its density is $2^{-|U|-|V|}$. The supports are disjoint. For distinct faces $(U,V),(W,Z)$ both $U\cap Z$ and $W\cap V$ are nonempty. Consequently their source masks are disjoint. A heavy face has $|U|=|V|$, displacement $\sum V-\sum U=D=2g$, and weight two. A light face has sizes differing by one and weight one. The loss is the sum of the weighted densities. The argument below uses only these properties, so it still applies after fixing or deleting coordinates. [Reduction from returns to faces](README.md#proof)

## A singleton exchange leaves one quarter of the cube

Suppose a heavy face exchanges $x$ for $y$, so $y-x=D$. It contributes $2/4=1/2$. Every other face must require $y$ present and $x$ absent by crossing. Delete those two common bits from all the other faces. They still cross in both directions: neither common bit could have witnessed a crossing. Support-size differences and weights are unchanged. The displacement of every remaining heavy face is now $D+(y-x)=2D$.

Thus, if $L'$ is the weighted density in the residual cube, the original weighted density is

$$
                        \frac12+\frac14 L'.
$$

At depth $j$, the heavy displacement is $2^{j+1}g$. The choice of $g$ ensures that both this value and its double are nonzero for every $0\le j\le\lfloor m/2\rfloor$. In particular, a heavy face cannot be empty, and a heavy face and its exact reverse cannot both occur. Each deletion removes two coordinates. Once a family with no singleton exchange has density at most $2/3$, induction gives the same bound at all previous depths, since $1/2+(2/3)/4=2/3$. This extends Soto’s opposite-quarter argument to the *weighted* residual family. [Soto’s set-pairs and quarter argument](https://github.com/JaviSoto/open-math-agents/blob/140fb3765725b20a8bb4975bc781e65557beb347/CyclicPairs.lean)

## Families without a singleton exchange

Bollobás’s set-pairs inequality gives each face with support sizes $u,v$ a permutation weight $1/\binom{u+v}{u}$; their sum is at most one. This follows by taking a random permutation and requiring all of $U$ to precede all of $V$. Distinct crossing faces have disjoint permutation events. For a light face the ratio of density to permutation weight is at most $1/2$. For a heavy face with sizes $(r,r)$ the ratio of **weighted** density to permutation weight is $2\binom{2r}{r}/4^r$. This is $3/4$ at $r=2$, and at most $5/8$ for $r\ge3$, by the ratio of successive central binomial probabilities.

If there are at most two two-for-two heavy faces, they use at most $2/6=1/3$ of the permutation weight. The total weighted density is therefore at most

$$
                 \tfrac13\cdot\tfrac34+\tfrac23\cdot\tfrac58=\tfrac23.
$$

Otherwise fix three distinct two-for-two faces $(U_i,V_i)$. They contribute $3/8$. Let $C$ be the union of their supports. Each face after the first crosses it in both directions and adds at most two new coordinates, hence $|C|\le8$. Any mask $B$ belonging to an additional face must satisfy

$$
             B\cap V_i\ne\varnothing,\qquad U_i\not\subseteq B
             \quad(i=1,2,3).
$$

Write $W$ for the number of assignments to $C$ satisfying these tests. The complete finite check has the following output.

| Core size | Possible $W$ |
|---:|---|
| 4 | 4 |
| 5 | 4, 5 |
| 6 | 2, 5, 7, 8 |

To reproduce it, put $U_1=\{0,1\},V_1=\{2,3\}$ on eight named coordinates. Try every disjoint pair of two-sets for the second and third faces. Retain triples that cross in both directions and exclude exact reversals, since $2D\ne0$. Enumerate the assignments to the union. This checks 676 labelled choices with the last two faces unordered. A second enumeration introduces new coordinates only when a face needs them and identifies coordinates with identical prior memberships. Its 50 triples give the same seven rows of numerical data. The Lean kernel independently checks the upper bounds $1/4,5/32,1/8$ for the three core-size cases. The reduction of the arbitrary-size theorem to this finite check is a written proof. [Both enumerations](uniform_pairs.py) · [Lean certificate](UniformIncidence.lean)

For a fixed assignment to $C$, consider just the additional faces that are compatible with it. Their required and omitted bits on $C$ agree with the same assignment, so all cross-intersections between them occur *outside* $C$. If every such face still fixes an outside bit, their unweighted conditional density is at most $1/2$: the density-to-permutation-weight ratio is at most $1/2$ for every nonempty support. Their weighted conditional density is at most one. A fully internal face is alone on the assignments it covers, and has conditional charge one or two. It follows that each of the $W$ allowed assignments can contribute at most one, with one additional unit available only for assignments covered by a fully internal heavy face.

* If $|C|=4$, the three selected faces use all three unordered partitions into two pairs. Their reverses cannot occur. There is no further internal heavy face, so the total is at most $3/8+4/16=5/8$.
* If $|C|=5$, any further internal heavy face must fix four bits and cover exactly two core assignments. Distinct faces cover disjoint assignments. At most four of the at most five allowed assignments can therefore earn the additional unit. The total is at most $3/8+(5+4)/32=21/32$.
* If $|C|=6$, even giving two units to every allowed assignment gives at most $3/8+2\cdot8/64=5/8$.

All three bounds are below $2/3$. This proves the induction base with arbitrarily many exterior labels.

## Recover the modulus

For $s=2^{n-2}$ masks, the first returns satisfy $\sum(\ell+h)\le2N$. Removing the short deficits from six per mask gives $\sum(\ell+h)\ge(6-L)s$, where $L$ is the normalized weighted loss. Substitution gives $2N\ge(16/3)2^{n-2}$, as claimed. A qualifying pair with loss at most one half in every size remains open.

## The two-thirds constant for one chosen step is sharp even without a doubling triple

For $t\ge1$, take $B=2^{2t+5}$, $N=B^{t+1}$ and

$$
 A_t=\{0,1\}\ \cup\ \bigcup_{j=1}^{t}\{B^j,B^j+2^j\}\pmod N.
$$

This set is valid. The sum of any $2t+2$ labels has no carry from the units digit or the higher base-$B$ digits, and lies below $N$. Matching the all-ones sum forces exactly two terms from each displayed pair, including $\{0,1\}$. The remaining units-digit equation is $\sum_{j=0}^t e_j 2^j=0$ with $e_j\in\{-1,0,1\}$. The largest nonzero term would exceed the sum of all smaller powers, so all multiplicities are one.

There is no three-label path. In an identity $2a+c=3b$, compare the higher base-$B$ digits without carries. Each digit indicates membership in a displayed pair. Equality forces $a,b,c$ to belong to the same pair, which has only two labels.

At $(0,1)$ the residual family has, successively, the singleton exchanges $B^j\to B^j+2^j$ for $j=1,\ldots,t$. These are actual faces: take all earlier upper endpoints present and lower endpoints absent, reverse their choices in the target, and make the indicated exchange at $j$. The net displacement is $2^j-\sum_{i=1}^{j-1}2^i=2$, with unchanged size. Crossing forces every remaining face into the opposite quarter at each step. Once all exterior bits are used there is no remaining short face, since the residual displacement is nonzero. Thus the loss at this pair is exactly

$$
                  \frac12\sum_{j=0}^{t-1}4^{-j}
                  =\frac23(1-4^{-t}).
$$

For an odd size $2t+3$, append the low label $z=2^{t+1}+1$. To check validity, the higher digits still force two terms from each high pair. Their total low-digit change lies between $-(2^{t+1}-2)$ and $2^{t+1}-2$. Omitting $z$ allows at most two extra copies of 1, which cannot make up $z$. An extra copy of $z$ cannot be cancelled even by omitting the original 1. With exactly one $z$, the preceding balanced-powers argument applies. A triple would have to lie in one high pair or in $\{0,1,z\}$, which has no such triple for $t\ge1$. At the end of the $t$ exchanges the residual coordinate now gives a light return: replacing all the earlier upper endpoints by the lower ones and adding $z$ changes the sum by $z-\sum_{i=1}^t2^i=3$ and increases the size by one. Its residual density is $1/2$.

In both parities the total integer loss numerator is exactly $\lfloor2\cdot2^{n-2}/3\rfloor$, the largest integer allowed by the theorem for this high-order pair. Yet the pair $(0,B^t)$ loses **zero**. Only one exterior label has a nonzero top digit, so no exterior subset-sum difference can realize two or three steps of size $B^t$. Lower digits cannot supply a whole top unit, and the top digit cannot wrap. Thus even at each fixed size $n\ge4$ the high-order condition by itself gives the optimal local bound. Improving the uniform result requires additional information about which pair to choose. The checker recomputes both scores and validity through twelve labels. [Exact examples](uniform_pairs.py)

Two controls distinguish the argument from induction on the optimal pair of a smaller set. The seven powers of two modulo 127 have best loss $1/2$, while all seven one-label deletions have best loss zero. Also the pair $(0,9)$ in $\{0,1,3,9,19,39\}$ modulo 72 has loss $3/4$; its step has order eight and fails the higher-order condition. The induction above retains the original masks and the displacement equations on the residual coordinates. [Controls](uniform_pairs.py)

Soto’s board notes supply the first-return framework and separate results for long affine paths. Upstream PR 51229 concerns the stronger odd-modulus inequality $2^n\le N+1$ through eight labels and a reduction for larger sizes. The four-thirds estimate here is unconditional for even and odd moduli. [Soto’s all-pairs relations](https://github.com/JaviSoto/open-math-agents/blob/140fb3765725b20a8bb4975bc781e65557beb347/all-pairs-modular-relations.md) · [Upstream odd-modulus PR](https://github.com/lefttosolve2/open-math-agents/pull/51229)
