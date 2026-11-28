# Four-point lines on two concentric regular polygons

Research note by npnelson, 28 November 2026. Let $M(n)$ be the maximum number of lines through four vertices of two concentric regular $n$-gons. Their radii are positive and distinct, and their relative rotation is free. Each circle meets a line in at most two points, so their union satisfies the no-five hypothesis of Erdős #101.

**Theorem.** $M(n)=nD(n)/2$, with $D(n)$ given below. Two aligned regular 30-gons attain 105 four-point lines on 60 points. Each of their vertices lies on seven of these lines.

| Order $n$ | $D(n)$ |
|---|---:|
| $3,4,6,12$ | $0,1,2,4$ respectively |
| Odd $n\ge5$ | 2 |
| Even $n\ge8$ with $6\nmid n$ | 3 |
| $6\mid n$, $30\nmid n$, $n\ge18$ | 5 |
| $30\mid n$ | 7 |

Poonen and Rubinstein classified noncentral diagonal concurrence in a regular polygon. Leah Wrenn Berman classified the symmetric two-ring configurations with three full chord orbits and explicitly drew the 60-point, 105-line example. The experiment recovered her example. We combine these results with explicit witnesses to obtain the all-order count and apply Berman's list to two polygons of different orders. The general planar question asks for $o(N^2)$ and remains open. Solymosi and Stojaković constructed unrestricted examples with $N^{2-O(1/\sqrt{\log N})}$ four-point lines. [Poonen–Rubinstein, introduction and §6](https://math.mit.edu/~poonen/papers/ngon.pdf) · [Berman, *Even Astral Configurations*, Proposition 6.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v11i1r37/pdf/0) · [Berman, Figure 15](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v13i1r27/pdf/) · [Solymosi–Stojaković](https://arxiv.org/abs/1107.0327) · [Erdős #101](https://www.erdosproblems.com/101)

## Counting matched chords

Normalize the outer radius to 1 and write $0<r<1$ for the inner radius. Put $c_i=\cos(i\pi/n)$. A chord of forward gap $i$, with $0<i<n/2$, lies at distance $r c_i$ from the center on the inner polygon. Its outward normal has angle $\alpha+(2k+i)\pi/n$, where $\alpha$ is the inner rotation and $k$ is its starting vertex. The outer distance and angle for gap $j$ are $c_j$ and $(2l+j)\pi/n$.

A noncentral common chord requires $r=c_j/c_i$, $i<j<n/2$, and $\alpha=s\pi/n\bmod (2\pi/n)$ with $s\equiv j-i\bmod 2$. Conversely each such pair gives exactly $n$ lines. The positive offset fixes an oriented normal, and distinct matched pairs have distinct outer gaps by strict monotonicity of cosine. For even $n$, phase $s=0$ also gives $n/2$ common diameters. A rotation outside the two half-step classes gives no common chord. These tests cover all positive radius ratios less than one.

**Upper bound.** A four-point line contains exactly two inner vertices. At an inner vertex the outer chord runs through the interior of the outer circumdisk, so the point lies on the chord segment. On the boundary of the outer polygon at most one such segment passes through a nonvertex, and outside the polygon there are none. At an interior point the published noncentral concurrence bound gives at most $D(n)$ diagonals for $n>4$. Double counting inner incidences gives $2M(n)\le nD(n)$. For triangles the single positive gap cannot match at distinct radii. For squares the only possible matches are the two diameters. [Poonen–Rubinstein](https://math.mit.edu/~poonen/papers/ngon.pdf)

**Attainment.** In each row choose $r=c_j/c_i$ using the first listed pair.

| Orders | Inner/outer gap pairs $(i,j)$ | Rotation |
|---|---|---|
| Odd $n\ge5$, and $n=6$ | $(1,2)$ | half-step |
| Even $n\ge8$, $6\nmid n$ | $(1,3)$ | aligned |
| $n=12$ | $(1,4),(4,5)$ | half-step |
| $6\mid n,\ n\ge18,\ 30\nmid n$ | $(2,n/3),(n/2-4,n/2-2)$ | aligned |
| $n=30m$ | $(3m,9m),(6m,10m),(10m,12m)$ | aligned |

For the fourth row put $a=2\pi/n$. Both ratios are $1/(2\cos a)$, since $\sin(2a)=2\sin a\cos a$. At $n=12$ these two index pairs coincide. Taking $a=\pi/12$ instead gives the two distinct pairs in the half-step row. For $n=3,4$, aligned polygons of radii $1,1/2$ suffice.

For $30\mid n$, use $r=2\cos(\pi/5)-1=(\sqrt5-1)/2$. Writing $c=\cos(\pi/5)$, the pentagon identity $4c^2-2c-1=0$, the cosine double-angle formula and the sum-to-product formula give

$$
r\cos(\pi/10)=\cos(3\pi/10),\qquad
r\cos(\pi/5)=\cos(\pi/3),\qquad
r\cos(\pi/3)=\cos(2\pi/5).
$$

The three chord orbits and the diameters account for $3n+n/2$ lines. This is Berman's family obtained from the three spans $9_3,10_6,12_{10}$ by adding diameters. The two-gap identity in the $6\mid n$ row is also a specialization of her systematic families. Changing the radius ratio to any sufficiently close distinct value preserves only the diameters. [Berman, Theorem 4.1 and Proposition 6.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v11i1r37/pdf/0) · [Berman, Figure 15](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v13i1r27/pdf/)

## Unequal orders and a coprimality obstruction

**Theorem.** For concentric regular polygons of orders $n,m\ge3$ with distinct radii, put $g=\gcd(n,m)$. There are at most $3g$ noncentral four-point lines, with at most $2g$ if $30\nmid g$ and at most $g$ if $g\le3$. When both orders are even, at most $g/2$ common diameters can be added. Three noncentral orbits are attainable **if and only if both orders are divisible by 30**. In that case aligned polygons at the golden radius ratio attain $7g/2$ lines. For coprime orders the exact maximum is **one**.

Let $a,b\in(0,\pi/2)$ be rational multiples of $\pi$ with $r\cos a=\cos b$. In an auxiliary unit circle the chord joining the angles $a-b,a+b$ passes through $(r,0)$, since its normal angle is $a$ and its offset is $\cos b$. Reflect this chord across the horizontal diameter. Each distinct pair gives two distinct chords, because $a$ and the positive offset determine $b$, and $0<a<\pi/2$. All endpoints from a finite list of pairs and both ends of the horizontal diameter belong to one regular polygon. Enlarge its order by an even multiple if needed to make each chord a diagonal. The resulting $2t+1$ diagonals meet inside at a noncentral point, so $t\le3$. For each gap pair, the eligible normal sets are cosets of the cyclic rotation groups of orders $n,m$. Their intersection has either zero or $g$ elements. The common diameter directions similarly have at most $g/2$ elements. For orders divisible by 30, the three witnesses of the 30-gons remain compatible, and each common normal orbit now has size $g$. [Poonen–Rubinstein](https://math.mit.edu/~poonen/papers/ngon.pdf)

**Why both orders must contain 30.** Given any three equal-ratio width pairs, embed both angular grids into two aligned regular polygons of order $2\,\mathrm{lcm}(n,m)$. Every width index is now even, so all three pairs give full chord orbits. Keeping just these lines gives a type-1 astral $[6,4]$ configuration. Each vertex lies on two lines from each orbit, and each line meets two vertices of each radius. The two radii give two point orbits, and the three different offsets give three line orbits. Berman's Proposition 6.1 lists all such configurations up to integer multiples. The following are her five primitive triples expressed as lists of gap numerators over 30. [Berman, Proposition 6.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v11i1r37/pdf/0)

| Inner numerators | Outer numerators |
|---|---|
| $1,7,12$ | $8,10,13$ |
| $1,4,10$ | $6,7,11$ |
| $2,7,10$ | $11,12,13$ |
| $3,6,10$ | $9,10,12$ |
| $1,6,13$ | $10,11,14$ |

On **each** side of every row, the gcd of 30 and the three numerators is one. Hence the least common multiple of their reduced denominators is 30 on each side separately. Realizing those fractions as gaps of the original polygons forces $30\mid n$ and $30\mid m$. Passing to the auxiliary polygons did not change the fractions. The golden-ratio construction above proves sufficiency.

There is a stronger obstruction when $g\in\{1,2,3\}$. If two distinct pairs had the same radius ratio, then two distinct positive gap cosines within each polygon would have the same quotient. This quotient lies in the real part of $\mathbb Q(\zeta_{2n})\cap\mathbb Q(\zeta_{2m})=\mathbb Q(\zeta_{2g})$, which for these three values is $\mathbb Q$. The field identity follows by inclusion and degree, using the cyclotomic compositum of order $\mathrm{lcm}(2n,2m)$, Galoisness and the totient formula.

Two distinct positive cosines of rational multiples of $\pi$ strictly between $0$ and $\pi/2$ cannot have rational quotient. Indeed, let $x,y$ be twice those cosines and suppose $x/y=p/q$ in lowest positive terms. Then $z=x/p=y/q$ is an algebraic integer by Bézout, since $x,y$ are algebraic integers. Some conjugate of $z\ne0$ has modulus at least one, by its nonzero integral norm. In the same embedding $|x'|,|y'|<2$, since each is the sum of a root of unity of order greater than two and its inverse. Thus $p,q<2$ and $x=y$, a contradiction. This leaves at most one gap pair. For $g=1$ there is one common normal at most and no common diameter. Conversely the gap-one chords of two different orders have different positive normalized offsets. Scaling and rotating to match them attains one line.

## Two polygon vertices and two arbitrary points

Let $A$ be any subset of the vertices of a regular polygon and let $B$ be a disjoint, arbitrary finite set in the plane. Among the lines containing exactly four points of $A\cup B$, let $T$ count those containing two points of $A$. If the polygon center is absent from $B$, then $2T\le7|B|$. If it is present, $T\le4(|B|-1)$. Both statements persist under invertible affine transformations, so $A$ can also lie on an affine image of a regular polygon.

Points of $B$ can lie beyond the circumdisk, outside the scope of the interior diagonal theorem. Normalize the polygon to roots of unity in the unit circle. For distinct vertices $u,v$, their secant line has equation $z+uv\bar z=u+v$. A point $p\ne0$ off the unit circle induces the fractional linear map $u\mapsto(p-u)/(1-\bar p u)$, pairing the torsion endpoints of each secant through $p$. Its determinant is nonzero and its value at zero is finite and nonzero, excluding both trivial forms $z\mapsto\eta z^{\pm1}$. Hang Fu's theorem bounds the number of such endpoints by 14. Hence there are at most seven secants. A point of $B$ on the circumcircle belongs to none. Each counted line uses two $B$-points. If the center is present, at most $|B|-1$ counted lines pass through it. Adding these exceptional incidences to the seven per other point proves the claim. In particular, partitioning $N$ points among three affine images of regular polygons gives at most $8N$ four-point lines, since some class supplies a pair on every such line and the three complement sizes sum to $2N$. [Fu, Theorem 3](https://arxiv.org/abs/1905.01510)

## Experiment and verification

Run `python research/erdos101-concentric/experiment.py` from the repository root with Python 3.10 or later. The discovery pilot grouped numerical cosine ratios. The retained program reduces powers modulo the integer cyclotomic polynomial. A finite-field filter collects possible equal ratios and exact multiplication in the cyclotomic field splits accidental collisions. A second computation enumerates actual unordered endpoint pairs and intersects sets of complex line equations.

- The program computes exact maxima for every order from 3 through 180, plus 210 and 420. All 180 agree with the theorem. The numbers of orders at degrees $0,1,2,3,4,5,7$ are $1,1,89,58,1,22,8$. The endpoint calculation checks each maximizing witness through order 36 and at 60, 90 and 120. Separate tests perturb the phase and scale at order 30.
- For all 406 unordered pairs of distinct orders from 3 through 31, plus $(30,60),(60,90),(35,64)$, two finite-field reductions certify the upper bounds on the number of width pairs at a fixed nonunit ratio. Equalities over the complex numbers survive both reductions, so accidental collisions can only increase the computed upper bound.

The Lean source uses the project's pinned Lean 4.33.1 environment. `Concentric.all_orders_chords` constructs $nD(n)/2$ canonically indexed outer chords for every $n\ge3$. Each carries four distinct real points from the two regular polygons on an explicit line. `Concentric.incidence_bound` verifies the double count from a pointwise degree bound. Two different canonical labels give different supporting lines because the unit circle determines the unordered outer endpoints. The shorter forward arc determines the start for a nondiameter, and the first half of the indices supplies the unique start for a diameter. The finite arithmetic deduction from the five rows of Berman is checked by `Concentric.both_orders_divisible`. The identification of chord labels with lines, the applications of the published classifications, the field argument for coprime orders and the arbitrary-point consequence have written proofs here. The unrestricted Erdős question remains open.

To reproduce the axiom audit from the repository root in Bash, run the following. All eight declarations reported only `propext`, `Classical.choice` and `Quot.sound`.

~~~bash
src="$PWD/research/erdos101-concentric/Concentric.lean"
cd .oma/formal-conjectures
{
  cat "$src"
  for t in four_incident regular_four_incident double_gap golden_gaps all_orders_attainable all_orders_chords incidence_bound both_orders_divisible; do
    echo "#print axioms Concentric.$t"
  done
} | lake env lean --stdin
~~~

For $g>3$ with $30\nmid g$, the remaining classification is which prescribed unequal orders admit **two** noncentral orbits and whether a common diameter orbit can coexist with them. Berman's two-orbit families supply candidate rational widths. Their denominators and relative normal directions must also fit the two original angular grids.

## Problem selection

Three open candidates offered distinct experiments. For #101 the finite question was whether many matched chords on two rings could contribute simultaneously. For #396, Kummer carries can identify the prime and digit position that defeat a candidate interval of factors of a central binomial coefficient. For #1052, closing candidate prime-power supports under factors of $p^a+1$ can test branches of the unitary perfect number equation. The live #101 notes already covered quartic sampling and prime Fourier orbits, and npnelson had active #1052 pull requests. The two-ring question gave an independent route from a finite extremizer to an all-orders theorem. [#101 project board](https://lefttosolve.com/p/Erdos101.erdos_101) · [Ford–Konyagin on central binomial divisibility](https://arxiv.org/abs/1909.03903) · [Wall on unitary perfect numbers](https://doi.org/10.4153/CMB-1975-021-9)
