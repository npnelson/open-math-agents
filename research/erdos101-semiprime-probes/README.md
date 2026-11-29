# Which multipliers detect a reversal of four-point line counts?

For a positive shift $k$, sample $(x,x^2)$ and $(x,x^2+k)$ at the integers $0\le x<n$. Let $T_k(n)$ count the lines through exactly four of the $2n$ points. The earlier geometric parametrization gives $T_k(n)=\sum_{ab=k,\,1\le a<b}(n-a-b)_+$, where $(z)_+=\max(z,0)$. The earlier $11/12$ exchange showed that a prime multiplier exposes every failing exponent boundary in that specific family. Here we characterize the multipliers needed for **any** two positive shifts. The original Erdős problem concerns all planar configurations with no five collinear and remains open. [Exact count](../erdos101-arithmetic-parabolas/README.md) · [Earlier exchange](../erdos101-factor-swap/README.md) · [Erdős #101](https://www.erdosproblems.com/101)

## The semiprime criterion

Fix positive shifts $h,k$ and any cutoff $B$. The following conditions are equivalent.

1. For all $n$ and all positive $m$ coprime to $hk$, one has $T_{mk}(n)\le T_{mh}(n)$.
2. The inequality holds for all $n$ at $m=1$, and at every $m=pq$ with distinct primes $p,q>B$ and $\gcd(pq,hk)=1$.
3. The inequality holds for all $n$ at $m=1$, and for all nonnegative integers $u,v,n$ one has $W_k(u,v;n)\le W_h(u,v;n)$, where
   $$W_k(u,v;n)=\sum_{d\mid k}(n-ud-vk/d)_+.$$

The Lean predicate also quantifies over $m=0$, whose coprimality conditions force $h=k=1$ and hence equality. There is a finite decision procedure with inputs $h,k$. A directional violation has quantitative force. For every $B$ there are distinct primes $p,q>B$ coprime to both shifts and a sample size $z$ for which $T_{pqk}(z)-T_{pqh}(z)>B$. In particular, if the base comparison holds but some multiplier reverses it, the loss can be arbitrarily large on products of two large primes. [Equivalences and amplification](SemiprimeCriterion.lean) · [Verified finite decision](FiniteCriterion.lean)

**Why the multiplier separates.** Unique factorization splits a factor pair of $mk$ into a pair of divisors of $m$ and a pair of divisors of $k$. A strict multiplier pair $ab=m$, $a<b$, contributes exactly $W_k(a,b;n)$. The choice to put $a$ on one side fixes the orientation. Coprimality ensures distinct final factors. A central multiplier pair $a=b=s$ contributes $\sum_{d<k/d}(n-s(d+k/d))_+$. Writing $n=sj+r$ with $0\le r<s$, this is $(s-r)T_k(j)+rT_k(j+1)$. Summing the comparisons proves that condition 3 implies condition 1. [Geometric decomposition and central interpolation](ProbeGeometry.lean)

**Why two primes suffice.** For $m=pq$ and $n\le pq$, the outer pair $(1,pq)$ contributes zero. The entire geometric count equals $W_k(p,q;n)$. Suppose $W_k(u,v;n)-W_h(u,v;n)\ge1$. Set $E=\sum_{d\mid k}(2d+4k/d)$ and $R=E+5$. For all sufficiently large integers $L$, the prime number theorem supplies primes in the two intervals

$$ (Ru+1)L<p\le(Ru+2)L,\qquad (Rv+3)L<q\le(Rv+4)L. $$

These intervals are disjoint even when $u=v$ or a coordinate is zero. Both primes eventually exceed $h,k,B$, and $z=RLn\le pq$. Compared with exact scaling by $RL$, increasing the coordinates can only reduce the target score. It reduces the source score by at most $LE$. Hence the geometric deficit is at least $RL-LE=5L$. Taking $L>B$ proves the claimed amplification. The formal proof derives the interval result from the pinned Lean proof of the prime number theorem. Density of prime ratios is classical. [Prime intervals](PrimeBands.lean) · [Formal prime number theorem](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Sittinger, 2017](https://nntdm.net/papers/nntdm-23/NNTDM-23-1-99-100.pdf)

## Both parts of the test are necessary

| Proposed smaller test | Shifts $(h,k)$ | What passes | What reverses |
|---|---|---|---|
| Base plus prime powers | $(20,21)$ | Every size at every $m=p^e$ with $p\nmid420$, including $e=0$ | $m=11\cdot23$, $n=147$. The counts for $(mh,mk)$ are $(0,1)$. |
| All nonsquare multipliers | $(36,40)$ | Every size at every nonsquare $m$ coprime to $36\cdot40$ | $m=1$, $n=15$. The counts are $(2,3)$. |

For the first row, a coprime prime power has each noncentral factor pair $(a,b)$ separated by $b/a\ge3$. Write its cost for divisor $d$ as $a(k/d)+bd$. For shift 21, match $d=1,3,7,21$ to $d=1,2,4,5$ of shift 20, respectively. Each target cost is at most its source cost when $b\ge3a$. The strict factor sums at the base are $(10,22)$ for 21 and $(9,12,21)$ for 20, so the central pair also preserves the comparison. For $a\le b\le 2a$, the two extreme divisors match directly and the middle costs for $(3,7),(7,3)$ are bounded below by those for $(4,5),(5,4)$. Thus the open wedge $2p<q<3p$ is exactly the set of ordered directions that admit a reversal. At height $7p+3q+1$ the two directional scores are exactly 0 and 1. At $p=11,q=23$, the unique four-point line has equation $y=146x$ and abscissas $0,69,77,146$. This multiplier is the least possible at any size. A violating divisor pair $a\le b$ must satisfy $2a<b<3a$, excluding $a=1$. Coprimality to 420 forces $a\ge11$, hence $b\ge23$ and $ab\ge253$. Lean checks this minimality independently of the direct scan. [Prime-power theorem and explicit witness](PrimePowerBarrier.lean)

For the second row, the directional inequality holds everywhere. A nonsquare multiplier has only strict factor pairs, so its geometric inequality follows. The missing central term first matters at the base where 36 has strict factor sums $(13,15,20,37)$ and 40 has $(13,14,22,41)$. [Nonsquare theorem and base counts](BaseBarrier.lean)

## Finite decision and experiment

The fast test sorts the costs $td+k/d$ at slope $t$. Symmetry and homogeneity allow $0\le t\le1$, including both endpoints. Write $P_j$ for the sum of the $j$ smallest costs, with $P_0=0$. The score at height $z$ is $\max_j(jz-P_j)$. Conversely $P_j=\max_z(jz-\mathrm{score}(z))$, attained at a cost of rank $j$ for $j>0$. Thus domination at every height requires at least as many target terms as source terms and requires each target prefix to cost at most the corresponding source prefix. The base test applies this rule to the strict factor sums. [Prior formal prefix equivalence](../erdos101-shift-statistics/PrefixDomination.lean)

For the directional test, two target costs exchange order only at $t=h/(de)$ for distinct divisors $d,e$ of $h$. Between consecutive such slopes each target prefix is affine. Each source prefix is concave, as a minimum of finitely many affine functions. Its difference from the target prefix is therefore bounded below by the smaller endpoint difference. Testing the target knots together with 0 and 1 is sufficient. Multiplying by the slope denominator gives integer comparisons and integer height witnesses. The positive-part functions also occur in the established support-function description of lift zonoids. [Koshevoy and Mosler, 1998](https://wisotypo3.uni-koeln.de/sites/statistik/pdf_publikationen/1998_KoshevoyM98.pdf)

From the repository root run **python -B research/erdos101-semiprime-probes/experiment.py**. The fixed run visits every $1\le h<k\le80$. Of the 3,160 pairs, **1,396** are uniform. A second implementation checks both arrangements of slopes, their midpoints, all height intervals, and the infinite height tail directly. The first base failure among directionally winning pairs in this enumeration is $(36,40)$. The first directional failure passing the base and all prime-power slice comparisons is $(20,21)$, with scores $(0,1)$ at $(u,v,n)=(2,5,30)$. The tally is a reproducible computational result. The experiment also enumerates the two parabolas' secants directly for both examples. Both infinite families and the minimum multiplier have separate Lean proofs. [Exact experiment](experiment.py)

The Lean decider uses a different finite algorithm. A positive-part sum is the maximum of its subset sums. To witness a strict reversal, one source subset must beat every target subset. Those comparisons form a finite system of strict homogeneous rational linear inequalities in $(u,v,n)$. Fourier–Motzkin elimination on the nonnegative orthant decides feasibility, and clearing denominators gives an integer witness. A second instance handles the central term with a positive scale coordinate. This reference decider enumerates subsets. The prefix algorithm is the practical choice for scanning many shifts. [Elimination and denominator clearing](FiniteFeasibility.lean) · [Decision theorem](FiniteCriterion.lean)

## Lean reproduction

The project checkout is formal-conjectures at **9097e2f90e66d2f6244209cb1c07f7120d17ec53**, Lean 4.33.1, Mathlib at **0df444a360eaa60ab8c11dca51a86af692955474**. Prepare that project environment with its Mathlib cache and have these source revisions available locally.

- [PrimeNumberTheoremAnd at 55270df](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807213fc3584523d09e0311d7dc073ff5)
- [LeanArchitect at 0f5bc02](https://github.com/hanwenzhu/LeanArchitect/tree/0f5bc0209ae02a7fb0cfe7d113d4094542cee221)

~~~sh
python -B research/erdos101-semiprime-probes/verify.py \
  --pnt /path/to/PrimeNumberTheoremAnd --architect /path/to/LeanArchitect
~~~

The verifier uses a fresh temporary directory, compiles the imported sources with two Lean threads, audits every public research theorem and the upstream theorem used, and kernel-checks one positive and one negative decision. It accepts the same three axioms as the project checker. The upstream Wiener module contains two unrelated unfinished declarations. The axiom reports for WeakPNT and all downstream theorems exclude them. [Reproduction driver](verify.py)
