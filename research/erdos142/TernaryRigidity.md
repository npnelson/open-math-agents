# Packing parallel ternary grids and rotating their internal triples

Nicholas Nelson (npnelson), 28 November 2026.

The four-versus-three branch asks whether $\delta_4(N)\le C\delta_3(N)^\theta$ eventually for some $\theta>1/2$, where $\delta_k(N)=r_k(N)/N$. A previous obstruction packs disjoint resonant triples into a ternary digit grid at every rotation. Two questions about its scope are whether changing the integer directions can make these grids denser and how long their internal triples can defeat every rotation. The first question has an exact answer. For the second, there are now upper and lower bounds in terms of the dimension. [Comparison branch](https://lefttosolve.com/p/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1) · [Earlier rotation obstruction](RotationObstruction.md)

## An injective enlargement

Let $A\subset\mathbb Z$ contain no nonconstant four-term arithmetic progression. Fix any nonzero integer directions $h_1,\ldots,h_d$, and write $F(v)=\sum_i h_i v_i$ and $Q_j=[-j,j]^d\cap\mathbb Z^d$. Let $B$ be a set of centres with $b+F(Q_1)\subset A$ for every $b\in B$. Then

1. The map $(b,v)\mapsto b+F(v)$ is injective on $B\times Q_2$.
2. For each $b\in B$, $A\cap(b+F(Q_2))=b+F(Q_1)$.
3. A single complete ternary grid $b+F(Q_1)$ is four-free exactly when $F$ is injective on $Q_2$. Equivalently, all two-term sum identities of its points lift to identities of ternary words.

Here is the argument for injectivity. A collision gives $b'=b+F(c)$ with $c\in Q_4$. Seek integer vectors $z,u$ such that $z,z+u\in Q_1$ and $z+2u-c,z+3u-c\in Q_1$. Their images in the two grids are four consecutive terms with step $F(u)$. Coordinatewise, a suitable $z_i$ exists precisely when $|u_i|+|2u_i-c_i|\le2$, by intersecting the two intervals for $z_i$.

First suppose $F(c)=0$ and $c\in Q_2$ is nonzero. Use one centre twice. Set $u_i=\operatorname{sgn}(c_i)$ at one nonzero coordinate and zero elsewhere. The interval test holds everywhere, and $F(u)=\pm h_i\ne0$ gives a contradiction. Thus $F$ has no nonzero kernel vector in $Q_2$. Now return to a putative collision with $c\in Q_4$. For digits of absolute value $0,1,2,3,4$, choose $|u_i|=0,1,1,1,2$ respectively, with the sign of $c_i$. The interval test holds, so four-freeness forces $F(u)=0$. The small-kernel result gives $u=0$, hence $c=0$ and $b=b'$.

For the second assertion, take $v\in Q_2\setminus Q_1$ and put $u_i=\operatorname{sgn}(v_i)$ at its outer digits $|v_i|=2$ and zero elsewhere. The three words $v-u,v-2u,v-3u$ lie in $Q_1$, with nonzero integer step $F(u)$. The fourth point is forbidden. For the converse in the third assertion, injectivity lifts both midpoint identities of a four-term progression to the digits. Four equispaced digits in $\{-1,0,1\}$ are constant. [Lean proof](TernaryRigidity.lean)

**A triple uses either one centre or three distinct centres.** There is a second exclusion, $2(c-b)\notin F(Q_4)$ for distinct centres $b,c$. Otherwise write $2(c-b)=F(v)$, select $u,z$ by the same coordinate test, and use the four words $z,z+u,z+2u-v,z+3u-v$ at centres $c,b,c,b$ respectively. Their images form a progression with step $b-c+F(u)$. Four-freeness gives $F(u)=c-b$, contradicting injectivity of the enlarged grids. In a triple with two consecutive points at one centre, the midpoint equation puts the difference of the two centres in $F(Q_4)$. If the endpoints are at one centre, the same equation puts twice the difference there. This proves the claim. There are exactly $(5^d-3^d)/2$ nonconstant unordered triples per grid, since each coordinate has three constant triples and two oriented nonconstant ones. The interval packing bound consequently gives fewer than $N$ internal triples across the entire family.

## Interval cost and the first crossing

Reverse signs of negative directions and let $S=\sum_i |h_i|$. For nonempty $B$ and $A\subset[1,N]$, the centres lie in $[1+S,N-S]$. The enlarged grids are disjoint and lie in $[1-S,N+S]$, so

$$
5^d|B|\le N+2S\le 2N-1.
$$

For one grid this gives the sharp minimum host length $(5^d+1)/2$. Directions $1,5,\ldots,5^{d-1}$ attain it. Their enlarged words give all $5^d$ integers in a consecutive interval, and hence give a four-free core by the equivalence above. If the parallel cores cover at least $\mu|A|$ points, then $|A|/N\le (2/\mu)(3/5)^d$. At a first crossing with $N=2^m r_3(N)$, this implies $|A|/N\le(2/\mu)\delta_3(N)^\theta$ as soon as $d\log(5/3)\ge\theta m\log 2$. This controls the contribution of large complete grids. Applying it to general maximizers requires information about which portion of their points lies in such grids. [Sharpness proof](TernarySharpness.lean) · [First-crossing branch](https://github.com/lefttosolve2/open-math-agents/pull/37344)

## A sharp obstruction for incomplete grids

Count a missing word each time its integer image is outside $A$, including multiplicities when a parametrization is improper. If two distinct enlarged words in a single chart collide and differ on at most $s$ coordinates, then at least $3^{d-s}$ core words are missing. Fix any assignment of the other $d-s$ digits. A complete $s$-dimensional slice would contradict injectivity, and these slices partition the words. For a collision between two candidate centres the same lower bound applies to the **sum** of their missing-word counts. Thus a chart with missing proportion strictly less than $3^{-s}$ retains injectivity on all supports of size at most $s$. [Lean slice inequalities](TernaryRigidity.lean)

At full support the threshold is exact for every $d\ge2$. Use digits $0,1,2$. Take $d-1$ low directions $1,5,\ldots,5^{d-2}$, with low set $C\subset[0,L]$, $L=(5^{d-1}-1)/2$. Use $2L$ for the last direction. The three blocks $C,2L+C,4L+C$ are disjoint, with $3^d$ distinct words in $[0,5L]$. Delete the single point $2L$. The remaining $3^d-1$ points are four-free. The interval has two fewer positions than the minimum for a complete four-free grid.

To see why the deletion works, represent a progression by its four low entries and by four block indices in $\{0,1,2\}$. Each low midpoint defect is divisible by $2L$ and lies in $[-2L,2L]$. A nonzero defect forces the triple of low digits to alternate between $0$ and $L$. The other triple must then have nonzero defect as well, since maintaining a low step of size $L$ would leave $[0,L]$. All four original points now lie among $0,L,\ldots,5L$, and every nonconstant four-term progression there uses $2L$. With two zero defects the low entries form a progression in $C$, hence are constant, and the block indices must also be constant. The argument works for any four-free low set in $[0,L]$. The enlarged set before deletion has exactly $5^d-4$ distinct images, since consecutive enlarged blocks overlap at exactly one endpoint. [Lean construction](TernarySharpness.lean)

## Almost all enlarged words survive punctures

Let $A\subset[1,N]$ be four-free and let $B$ be a finite set of distinct proposed centres with common nonzero directions of rank $d$. Each centre may have up to $H$ missing ternary words. A repeated word image outside $A$ is charged once per word. No injectivity of the original grids is required. Fix any $1\le q<10/9$. As $d\to\infty$, uniformly over the directions, centres and interval,

$$
H\le q^d\quad\Longrightarrow\quad |B|5^d\le (2+o(1))N.
$$

Thus the minimum interval for a single grid with this allowance of holes is $(1+o(1))5^d/2$. The complete radix-five grid gives the upper bound. The one-deletion example above shows why exact injectivity would be too strong. [Unique-word and interval proofs](PuncturedStability.lean) · [Uniform stability theorem](PuncturedBoundary.lean)

Here is the finite statement. Let $W_k\subset Q_2$ consist of the words with at least $k$ zero coordinates. If $4H<2^{k-1}$, $H<3^t$ and $2t<d$, with $k\ge1$, then

$$
(d-2t)|B|\,|W_k|\le2dN,\qquad
(5^d-|W_k|)2^{d-k}\le9^d\quad(1\le k\le d).
$$

In fact each $(b,x)\in B\times W_k$ has a unique image among **all** of $B\times Q_2$. To see this, suppose $b+F(x)=c+F(y)$ and write $v=x-y$. If $v\ne0$, fix a pivot $p$ with $v_p\ne0$. Let $T$ contain the zero coordinates of $x$ except the pivot. On $T$ we have $|v_i|\le2$.

For a displacement digit $a=v_i$, use the four entries $(z,z+u,z+2u-a,z+3u-a)$. At nonpivot coordinates in $T$ choose the following $(u,z)$. Both $z$ and $z+1$ are valid starting values.

| $a$ | $-2$ | $-1$ | $0$ | $1$ | $2$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $u$ | $-1$ | $0$ | $0$ | $0$ | $1$ |
| $z$ | $0$ | $-1$ | $-1$ | $0$ | $-1$ |

At the remaining coordinates the ordinary four-word construction takes $|u_i|\le2$ and $u_p\ne0$. Translating independently by zero or one on $T$ gives $2^{|T|}$ candidate progressions, with the first two points at $b$ and last two at $c$. For each of the four positions its word determines the translation, so at most $4H$ candidates encounter a hole. An intact progression forces $F(u)=0$.

Now repeat within the chart at $b$, using $u$ as the displacement and a step supported at $p$. Choose its signed unit entry to fit the nonzero digit $u_p$. Away from $p$, the step is zero, and on $T$ the bound $|u_i|\le1$ leaves room for the same binary translations. A second intact progression would have nonzero step $\pm h_p$. This contradiction proves uniqueness.

For the interval bound, reverse negative directions. Let $S=\sum h_i$ and let $L$ be the sum of the $t$ smallest directions, so $dL\le tS$. Varying their digits at either corner gives $3^t>H$ words. An occupied word near each corner therefore puts every centre in $[1+S-2L,N-S+2L]$. The protected enlarged words have distinct images in an interval of length $N+2S+4L$. For a nonempty family the centre bounds give $2S\le N-1+4L$. These inequalities and $dL\le tS$ give the first finite bound.

For the second finite bound, weight each enlarged word by $2^{d-Z}$, where $Z$ counts its zero coordinates. The total weight is $9^d$ and each excluded word has weight at least $2^{d-k}$. Hence the excluded fraction is at most $2^k(9/10)^d$.

**Rounding removes the loss from the ends of the interval.** Write $l=\min B$, $r=\max B$, $s=\min(l-1,N-r)$ for a nonempty family. Round the halves of each coordinate of $x\in Q_2$ down and up to get two ternary words $u,v$ with $x=u+v$. Choose the centre attaining the minimum defining $s$. At this one centre require the four words $u,v,-u,-v$ to be occupied. Each rounding map has at most $2^d$ preimages, seen by recording the parity of each original digit. This excludes at most $4H2^d$ enlarged words for the entire family. Every remaining word satisfies $|F(x)|\le2s$. Its translated images lie in $[l-2s,r+2s]$, which has at most $2N-1$ positions because $l\le r$, $s\le l-1$ and $s\le N-r$.

Consequently $|B|(|W_k|-4H2^d)\le2N-1$ whenever $4H<2^{k-1}$. Taking $k=\lfloor\log_2(H+1)\rfloor+4$ and using the weighted count gives the explicit estimate

$$
 |B|5^d\left[1-16(H+1)(9/10)^d-4H(2/5)^d\right]\le 2N-1
 \qquad(N\ge1).
$$

For $H\le q^d$ and fixed $1\le q<10/9$, the total error in brackets is at most $36(9q/10)^d$. The occupied union thus has at most $(2+o(1))N(3/5)^d$ vertices, with exponentially small relative error in the upper bound. This restores the full rank in the first-crossing comparison without requiring a single complete chart. It leaves open how much of a difficult maximizer any such family can cover. [Lean rounding, explicit finite estimate and uniform corollary](PuncturedBoundary.lean)

## Density with missing words

Let $C$ be any finite set of distinct proposed centres, with common positive directions of rank $r$. Let $H$ count all missing ternary words over these centres and let $U$ be the set of distinct occupied integers. Then

$$
 |U|5^r\le\bigl(2N-1+5^rH\bigr)3^r.
$$

Indeed, if $g$ slices are complete and $e$ are incomplete, then $g5^r\le2N-1$, $e\le H$, and $|U|\le(g+e)3^r$. If $2H\le |C|$, at least half the slices are complete, giving the stronger bound $|U|5^r\le 2(2N-1)3^r$. Consequently, whenever $N^2(3^r)^3\le r_3(N)^2(5^r)^3$, the covered vertices satisfy $|U|^3\le64N r_3(N)^2$. The deficit is counted with multiplicity in the words. The occupied set is counted without multiplicity, so the statements also apply to overlapping slices. [Lean bounds](PuncturedPacking.lean)

For example, freeze $d-r$ coordinates of each proposed rank-$d$ grid. Suppose the resulting slice centres are distinct, as happens for a jointly proper family, and a proportion $\varepsilon$ of all words is missing. Then $H=\varepsilon |C|3^r$. For $0<\varepsilon\le1/2$, take $r=\min(d,\lfloor\log_3(1/(2\varepsilon))\rfloor)$. Substitution gives

$$
 \frac{|U|}{N}\le4\max\left\{(3/5)^d,\,\frac53(2\varepsilon)^{\log_3(5/3)}\right\}.
$$

This proves a density estimate even when every full-dimensional grid has holes. For the first-crossing application, one still needs enough vertices of an arbitrary maximizer to lie in suitable slices.

## A common rotation for all internal triples

For a ternary word $w$, let $Z(w)$ be the number of its zero digits (the middle digit of each coordinate). Fix $t\ge1$, and let $D_t$ be the set of nonzero integers $F(u)$ for $u\in Q_1$ of support at most $t$. Take $m\ge1$ with $4m>|D_t|$. There exists one rotation $\alpha\in\mathbb R/\mathbb Z$ such that in every complete grid, each internal triple with step $k$ satisfying $\|k\alpha\|\le 1/(8m)$ meets the set

$$
E_t=\{w: |Z(w)-d/3|>t/2\},\qquad
|E_t|/3^d\le\frac{8d}{9t^2}.
$$

For each $k\in D_t$ the excluded rotations have Haar measure $1/(4m)$. Their union has measure less than one. Fix a rotation outside the union. By injectivity on $Q_2$, an integer midpoint identity lifts to the digits. Every active coordinate of a nonconstant ternary triple has middle digit zero and endpoint digits $\pm1$. For an endpoint $x$ and midpoint $y$, $Z(y)-Z(x)$ equals the support of the step word. If both are outside $E_t$, this support is at most $t$ and the rotation separates the step. For the size bound, $3Z-d$ has mean zero and second moment $2d$ over uniform words. Summing $(3Z-d)^2$ over the exceptional set gives the inequality. [Lean proof of finite avoidance, variance and the simultaneous rotation theorem](TernaryRotation.lean)

Each disjoint resonant internal triple consumes a distinct exceptional word. For $t=\lceil8\sqrt d\rceil$ and $d\ge1$, at most $1/72$ of the words are exceptional, so a disjoint family of such triples covers at most $1/24$ of the vertices. The same proportion holds across any finite family of parallel complete grids. There are at most $\sum_{j=1}^{\min(t,d)}2^j\binom dj$ possible steps. Thus a scale $m=\exp(O(\sqrt d\log(d+1)))$ suffices, uniformly in the integer directions. In the earlier radix-five construction, every rotation had an internal matching covering more than $19/20$ up to scales $\exp(c\sqrt d)$. The gap between these exponents is a factor of order $\log d$ in $\log m$. At the upper scale a large surviving matching has to use triples running between different grids. [Earlier matching construction](RotationObstruction.md)

## What this leaves open

The first-crossing branch also has a proposal using pairs of short parallel triples. A pair with arbitrary displacement need not be a complete rank-two grid. To use the packing estimate on that route one would have to find several common directions occurring together, or control points outside such configurations. Total triple counts alone cannot force this. In the earlier example supported on three residues modulo seven, a grid axis divisible by seven would produce a triple in one three-free fibre. Two axes nonzero modulo seven give at least five residues by Cauchy–Davenport. That triple-rich four-free family has no rank-two core at all. Its three fibres already supply a large three-free subset. A remaining question is whether, in a difficult maximizer, triples between different grids can avoid both arithmetic restrictions of this kind and a small hitting set. [Parallel-triple proposal](https://github.com/lefttosolve2/open-math-agents/pull/43300) · [Three-residue construction and density extraction](README.md)

Dietmann and Elsholtz obtained logarithmic dimension bounds for binary Hilbert cubes in progression-free sets. Croot, Mao and Yip use deliberately separated coordinates for a Freiman embedding. The ternary geometric-line and middle-digit layers occur in the literature on Moser's cube problem. These sources supply related constructions and methods. I did not locate the fixed-direction parallel packing theorem, the one-deletion threshold example or the finite internal-rotation bound in the material checked. Historical priority remains unverified. [Dietmann–Elsholtz](https://ems.press/journals/rmi/articles/13580) · [Croot–Mao–Yip, §3](https://arxiv.org/html/2603.14654v1) · [Polymath, Moser numbers](https://arxiv.org/abs/1002.0374)

## Verification and finite examples

The independent checker enumerates 1,770 direction tuples (ranks one through three, directions at most 20), checks the forbidden shell in 1,406 four-free two-centre families, and verifies the one-deletion examples through rank six. It checks 12,024 punctured slice families; 525 meet the average-hole bound. It checks all enlarged words in examples with within-chart and between-chart collisions through rank six. It also validates all 138 supplied representatives through $N=142$. For five of them the maximum numbers of complete centres for a common choice of directions are as follows. Each rank is optimized independently in each representative. The numbers describe these particular sets. [Checker](check_ternary_rigidity.py) · [Cariboni's representatives](https://oeis.org/A003003/a003003_1.txt)

| $N$ | $|A|$ | Rank one | Rank two | Rank three |
| ---: | ---: | ---: | ---: | ---: |
| 30 | 18 | 6 | 1 | 0 |
| 60 | 30 | 8 | 2 | 0 |
| 90 | 40 | 8 | 1 | 0 |
| 120 | 51 | 7 | 1 | 0 |
| 142 | 58 | 10 | 1 | 0 |

Run the Python checker with the OEIS attachment as its sole argument. The Lean sources use the project's pinned Lean 4.33.1, formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and the merged OMAReductions module for the lower variant's R3. The reproduction commands build the modules in dependency order, including PuncturedPacking and PuncturedStability. The main declarations are in the Erdos142.TernaryRigidity namespace. [Build and axiom audit](HilbertCube.md#reproducing-the-proofs)
