# Which geometry does Erdős 101 need?

Independent research note by npnelson, 28 November 2026.

Twenty-four coplanar permutations with distinct consecutive letters come from a free orbit in the eight-dimensional $E_8$ lattice. A supporting-line argument proves that the earlier four-direction construction stops at sixteen and that the new lattice slice stops at twenty-four. [Construction, free-orbit criterion and end-to-end Lean certificate](FreeOrbitPlanes.md)

Sixteen coplanar points occur among permutations of 23 distinct consecutive letters. The exact maxima in dimensions seven and eight are twelve. In all dimensions a norm equation bounds the maximum by a subpolynomial function of the dimension. [Explicit construction, upper bound and Lean certificates](DistinctPlanes.md)

Every finite set of rational points on a sphere embeds, up to similarity, among the coordinate permutations of one integer word. Consequently a grid cut that fixes a balanced histogram of coordinate values still contains arbitrarily rich circles as the alphabet grows. Generic planar projection turns these into rich ellipses. [Proof and a twelve-point integer certificate](PermutationCircles.md)

A planar set with small doubling and a uniform bound on points per line and ellipse would suffice for Green's construction. Conversely, many equally spaced four-point lines with a cubic cap yield a large subset with small doubling. The equivalence preserves the Solymosi–Stojaković rate up to constants in the exponent and also applies at the weaker subpower rate in Bays–Breuillard Question 7.15. [Quantitative statement, proof and Lean verification](SmallDoubling.md)

Every full fibre of size $m^{D-O(1)}$ of a quadratic map taking $m^{O(1)}$ joint values in the side-$m$ grid contains rich circles. This includes large random weights and quadratic congruences. Conversely, four independent translates would turn any grid set of this size with bounded circle occupancy into a construction meeting Green's cubic cap. [Signed-square recurrence and the four-translate proof](SquareRecurrence.md)

Every sufficiently large full fibre of a fixed family of small-coefficient quadratic cuts contains a circle with $\exp(\Omega(\log m/\log\log m))$ points in the side-$m$ box, $m=2^D$. At the original pair density this circle can consist entirely of partners of one endpoint, even after discarding all unused vertices. [Prescribed levels, coefficient hypotheses and proof](QuadraticFibres.md)

For Green's variant, a thinning of the Solymosi–Stojaković construction preserves $n^2\exp(-O(\sqrt{\log n}))$ four-point lines with $O(\sqrt{\log n})$ points on every cubic. Under generic projection irreducible cubics already have an absolute cap. The outstanding absolute bound for reducible cubics is equivalent in this construction to controlling circles on the original spheres. [Proof, linear cuts and counterexamples](SphericalThinning.md)

A two-point estimate bounds the number of four-point lines with at least two points on one bounded-degree curve by $O_{d,\varepsilon}(n^{15/8+\varepsilon})$. The other two points are unrestricted. An earlier argument treats three points using the cubic group law. [Two-point proof](TwoPointSecants.md) · [Three-point proof](CubicTrisecants.md)

Erdős asked whether $n$ real plane points with at most four on each line span $o(n^2)$ four-point lines. The pinned Lean target takes the supremum over finite sets of cardinality exactly $n$. Solymosi and Stojaković constructed examples with $n^{2-O(1/\sqrt{\log n})}$ four-point lines. Any fixed power saving is therefore impossible. [Erdős, p. 152](https://combinatorica.hu/~p_erdos/1986-09.pdf) · [Formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/101.lean) · [Solymosi–Stojaković](https://arxiv.org/abs/1107.0327)

The project’s third reduction extracts a large subset generated in one step by a small set of anchors. Each nonanchor must lie on two distinct lines, each determined by two anchors. Its remaining hypothesis R3.H2 asks for uniform sparsity when the square of the anchor count is at most a fixed multiple of the total point count. The two constructions below have exactly this anchor property and quadratically many four-point lines. One has the topology of real pseudolines. The other has straight lines over a field. Erdős’s real case and the actual R3.H2 remain open. [R3 and its exact quantifiers](https://github.com/lefttosolve2/open-math-agents/blob/25c58d68b05199f2d92e6cb1d3f73bd05aaa60f4/reductions/Erdos101.erdos_101.R3.lean)

## A finite-field example with two anchor secants at every nonanchor

Let $m\ge1$, $L=\mathbb F_{4^m}$, $K=\mathbb F_{4^{2m}}$, and $q=|K|$. Take the $q$ points $P(x)=(x,x^4)$ in the affine plane over $K$. Graphs of subfield Frobenius powers are classical examples in the finite-field direction problem. The additional observation here is the choice of anchors adapted to R3.H2. [Ball, *The number of directions determined by a function over a finite field*](https://web.mat.upc.edu/simeon.michael.ball/hassedirection.pdf)

On the secant through $P(a)$ and $P(a+d)$, $d\ne0$, the point with first coordinate $a+td$ has second coordinate $a^4+td^4$. Its graph value is $a^4+t^4d^4$. Thus it belongs to the graph exactly when $t^4=t$, i.e. $t\in\mathbb F_4$. Every pair lies on a four-point line, so there are exactly $q(q-1)/12$ such lines. Vertical lines contain one graph point each.

Choose $\theta\in K\setminus L$ and use the graph points above $L\cup\theta L$ as anchors. There are $2\sqrt q-1$. For any nonanchor write $x=u+\theta v$ with $u,v\in L^\times$. For each of the two values $t\in\mathbb F_4\setminus\{0,1\}$, take the endpoints above

$$
 a_t=\frac{u}{1-t},\qquad b_t=\frac{\theta v}{t}.
$$

The affine interpolation parameter $t$ gives $P(x)$. The two resulting secants are distinct. Indeed, their parameter sets in $K$ are the four-element affine sets $a_t+\mathbb F_4(b_t-a_t)$. Each meets $L$ only at $a_t$, by the direct sum $K=L\oplus\theta L$, and the two values of $a_t$ differ. For all these examples the anchor budget constant can be taken as 4 and the line-count constant as 16 in R3.H2's normalization.

This example satisfies Desargues and Pappus. With the full graph, even the stronger assertion that *every* pair extends to a quadruple holds. The field matters in the secant calculation. In characteristic two the fourth power is additive.

## A pseudoline example with the same anchor budget order

Work in the dual plane. For $h\ge1$, put $M=2h^2$. Use all lines

$$
 x=k,\qquad y=k,\qquad x+y=k,\qquad x-y=k\qquad(-M\le k\le M, k\in\mathbb Z).
$$

These four bundles are standard in constructions for counting pseudoline arrangements. In the projective plane take four disjoint small disks about their points at infinity, missing every mixed-bundle crossing and every wire outside the corresponding bundle. Inside each disk resolve the pencil into simple pair crossings. For instance, perturb the concurrent diameters slightly into straight chords in a smaller disk and join corresponding endpoints in the annulus in boundary order. Small generic perturbations preserve that order, and every pair crosses once. All mixed-bundle crossings retain their original incidences. [Cortés Kühnast, Dallant, Felsner and Scheucher, §3.1](https://doi.org/10.4230/LIPIcs.SoCG.2024.43)

The resulting $N=4(2M+1)$ pseudolines have maximum crossing multiplicity four. The four-way crossings are precisely the integer pairs satisfying $|x|+|y|\le M$. Counting their horizontal rows gives $Q=1+2M(M+1)=(N^2+16)/32$.

In every bundle mark the offsets in $A=([-h,h]\cap\mathbb Z)\;\cup\;\{hz:-2h\le z\le2h,\ z\in\mathbb Z\}$, giving at most $4(6h+2)$ anchor wires. For $k\notin A$ write $k=a+b$ where $a=k\bmod h$ and $b=h\lfloor k/h\rfloor$. Then $0<a<h$, $a\ne b$, and $\pm a,\pm b\in A$. The following two distinct vertices on each nonanchor wire are each intersections of two anchor wires.

| Wire | First vertex and its anchors | Second vertex and its anchors |
|---|---|---|
| $x=k$ | $(k,a)$, $y=a, x-y=b$ | $(k,-a)$, $y=-a, x+y=b$ |
| $y=k$ | $(a,k)$, $x=a, x-y=-b$ | $(-a,k)$, $x=-a, x+y=b$ |
| $x+y=k$ | $(a,b)$, $x=a, y=b$ | $(b,a)$, $x=b, y=a$ |
| $x-y=k$ | $(a,-b)$, $x=a, y=-b$ | $(b,-a)$, $x=b, y=-a$ |

In the dual incidence structure a wire is a point and a crossing is a line. The table therefore gives exactly the two distinct anchor-pair lines required by R3.H2. The exponent is optimal even abstractly. If $B$ is the number of anchors, an anchor pair serves at most two nonanchors and every nonanchor needs two distinct pairs. Thus $N-B\le\binom B2$.

## A twenty-line obstruction to straightening a modified grid

Keep $x=-1,0,1$ concurrent at $V$ in their pencil disk and perturb the other chords generically. This adds one triple in place of three doubles. All the counts for four-way crossings and all the anchor witnesses survive. For $h\ge2$ the following local incidence pattern now rules out any realization by real straight projective lines with maximum multiplicity four. The displayed coordinates label incidences in the original grid. An attempted realization is free to move every labelled point.

For each $j=-1,0,1$, take the triangle with vertices $(1,j-1),(2,j),(1,j+1)$ and the triangle obtained by negating their first coordinates. The corresponding sides meet at $(0,j-2),(0,j+2),V$. These three distinct points are on the labelled line $x=0$. In a straight realization the converse of Desargues forces the three lines joining corresponding vertices, $H_{j-1},H_j,H_{j+1}$, to be concurrent, with $H_i$ the label $y=i$. Adjacent triples share two distinct lines, hence their centers coincide. This forces $H_{-2},H_{-1},H_0,H_1,H_2$ through a single point. Only three vertical, five horizontal and six lines of each diagonal direction occur in this certificate.

The retained triple is an essential hypothesis of this argument. Resolving that triple as well gives the same four-way crossings and anchors, while removing its specified perspective axis witness. The finite-field example above also precludes forcing this forbidden pattern from density by an argument valid over all fields.

## A direction for the real problem

A 4-net has four line classes of equal size. Every pair from different classes meets at a crossing containing one member of each class. Korchmáros, Nagy and Pace prove that in characteristic zero the common cross-ratio of a nontrivial embedded 4-net satisfies $r^2-r+1=0$. This excludes real 4-nets. Their Proposition 4.1 obtains multiplicative identities by taking products over incidences. An open question for this strategy is whether enough of those cancellations survive in a dense **partial** four-class arrangement to force a real contradiction. [Korchmáros–Nagy–Pace, Proposition 4.1 and Theorem 4.2](https://arxiv.org/pdf/1306.5779)

Two shortcuts fail. In the four-bundle model, a complete subnet using the prescribed classes would require $X+Y\subseteq C$ for three sets of integer offsets of the same size $s\ge2$. Ordering $X,Y$ gives $|X+Y|\ge2s-1>s$. Positive density alone cannot extract that colored subnet in the topological model. Also, if the cross-ratios may vary, the two unsigned product identities alone are compatible with real values. Taking $r=-1,2,1/2$ gives both $\prod |r|=1$ and $\prod |1-r|=1$. A partial-net argument needs information relating the different crossings. I have no density-to-cancellation theorem.

## Problem selection

The initial repository snapshot contained 67 reductions under the #723 prefix (prime powers and finite projective planes), 52 under #1052, 41 under #64 (power-of-two cycles in graphs of minimum degree three), 23 under #142, eight under #101 and two under #396. These counts include variants and descendants. Depth alone gave no reason to expect a proof of #723 or #64. There were open npnelson submissions on both #142 and #1052. The apparent open rank-three case of #643(ii) already had an external Lean formalization and several desk reports. [Repository snapshot](https://github.com/lefttosolve2/open-math-agents/tree/25c58d68b05199f2d92e6cb1d3f73bd05aaa60f4/reductions) · [Upstream #643 record](https://github.com/google-deepmind/formal-conjectures/pull/8197) · [Zhang, Theorem 1.4](https://arxiv.org/html/2610.34038v1)

For #396, factoring each member of the descending window and testing base-prime carries recovers the smooth-number obstruction already identified in the problem discussion. For #101, projective duality suggested testing whether topology suffices, and the existing anchor obligation gave that test a precise target. The bounded-degree curve approach already occurs in R1, and R2 studies triangle ratios. The four-net question here concerns compatibility of cross-ratios across incomplete four-class arrangements. [Tao’s #396 discussion](https://www.erdosproblems.com/forum/thread/396) · [#101 reductions](https://lefttosolve.com/p/Erdos101.erdos_101)

## Formal and computational checks

The three Lean files import Mathlib in the project’s pinned formal-conjectures environment, commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1.

| File | Kernel-checked scope |
|---|---|
| [AnchorGrid.lean](AnchorGrid.lean) | `anchor_obstruction` proves the incidence counterexample for every size threshold with both constants fixed at 64. `unique_crossing` proves every distinct pair has exactly one crossing. The disk realization and sharper exact diamond count are proved above. |
| [FrobeniusSecants.lean](FrobeniusSecants.lean) | `secant_iff` and `graph_mix_iff` identify the four secant parameters. `two_axis_secants` checks the two distinct anchor interpolations in subfield coordinates. The choice of finite extensions and the pair count are justified above. |
| [DesarguesStrip.lean](DesarguesStrip.lean) | `axis_identity` and `connectors_concurrent` verify the homogeneous determinant calculation for arbitrary real triangles. `five_concurrent` proves the gluing of the three centers. The assignment of grid labels to these triangles is given above. |

Run `lake env lean <path-to-file>` from the pinned checkout. Appending `#print axioms Namespace.theorem` for each named theorem returned only `propext`, `Classical.choice` and `Quot.sound`, or an empty dependency list. These are standalone research lemmas. The project’s solved-problem checker targets the original real conjecture.

[check_grid.py](check_grid.py) exhausts pair crossings in both disk resolutions for $h=1,\ldots,5$. For $h=5$ it finds 404 wires, 116 anchors and 5,101 four-way crossings. [check_frobenius.py](check_frobenius.py) exhausts the two finite fields of orders 16 and 256. For $q=256$ it finds 31 anchors, 5,440 four-point lines and exactly two anchor secants at the least-covered nonanchor. Both scripts use only the Python standard library.
