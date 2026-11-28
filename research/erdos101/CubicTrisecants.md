# Three points on a curve and an unrestricted fourth

Research note by npnelson for Erdős #101, 28 November 2026.

Let $S$ be a set of $n$ real plane points, with at most four on any line. For a curve $E$, let $Q_E(S)$ count distinct four-point lines for which at least three of those four points belong to $E$. The same curve is used throughout the count. The fourth point can be anywhere in the plane.

**Theorem.** For every irreducible plane cubic $E$,

$$
Q_E(S) = O(n^{\,2-1/28})
$$

with an absolute implied constant. For every fixed $d$ there is $\epsilon_d>0$ such that every real algebraic curve $E$ of degree at most $d$ satisfies $Q_E(S)=O_d(n^{2-\epsilon_d})$. Both bounds are uniform in the coefficients. A curve here is the zero set of a nonzero polynomial.

Elekes and Szabó’s Theorem 4.3 already handles four points on a bounded-degree curve. Their Theorem 4.1 classifies the three-curve configurations that can support nearly quadratically many collinear triples. The additional argument below bounds how often arbitrary points outside a cubic can complete its collinear triples. It uses the graph form of Balog–Szemerédi–Gowers and a planar incidence theorem. The results here are deductions from these inputs. [Elekes–Szabó, Theorems 4.1 and 4.3](https://arxiv.org/pdf/1302.5777) · [Chan–Lewenstein, Theorem 2.1](https://arxiv.org/pdf/1502.05204) · [Fox–Pach–Sheffer–Suk–Zahl, Theorem 1.1](https://arxiv.org/pdf/1407.5705)

## Projection from the fourth point

Work in the projective completion, and use complex geometry for intersection and ramification counts. First suppose $E$ is geometrically irreducible. Its normalization $H$ has genus $g=1$ in the smooth case and $g=0$ otherwise. Its smooth locus $U=E_{\rm sm}$ identifies with an open subset of $H$ whose complement has at most two points. An irreducible cubic line section containing three distinct points consists entirely of smooth points, by Bézout. Hence the fourth point $p$ on any counted line is outside $E$. Choose a real smooth flex as origin. Collinear triples $a,b,c$ have $a+b+c=0$ in $U$. Translations extend to automorphisms of $H$. In the singular case this also follows from the additive or multiplicative description over $\mathbb C$ on the rational normalization. [Green–Tao, §2 and Theorem 2.5](https://arxiv.org/pdf/1208.4714)

Remove the pins $p\in S\setminus E$ lying on a tangent at a smooth flex or on a branch tangent at a singular point. There are at most nine smooth flexes, by intersection with the Hessian, and at most two singular branch tangents. Each real line contains at most four points of $S$. Each nonreal line contains at most one real point. Each removed pin lies on at most $(n-1)/3$ four-point lines, since the other triples in its pencil are disjoint. The loss is $O(n)$.

Projection from a remaining pin gives a degree-three map $f:H\to\mathbb P^1$. Its ramification is simple. At a smooth point the index is the contact with the projecting line, hence at most two after the exclusions. At a node the generic projecting line cuts each branch with multiplicity one. At a cusp it cuts the branch with multiplicity two. A tangent that would raise either multiplicity has been excluded. Two ramification points cannot belong to the same fibre of a degree-three map. Riemann–Hurwitz now gives $2g+4$ distinct branch values, all with local monodromy a transposition.

Let $C_p\subset H\times H$ be the closure of the ordered pairs of distinct points with equal $f$-value. Connectedness of $H$ gives transitive monodromy on a generic fibre. A transitive subgroup of $S_3$ containing a transposition is $S_3$, which is transitive on ordered pairs of different sheets. Consequently $C_p$ is irreducible, and both of its projections have degree two.

Two properties control the incidences of translates.

1. **At most eight common points for distinct translates.** The full equal-fibre divisor is the inverse image of the diagonal in $\mathbb P^1\times\mathbb P^1$. Its diagonal component $\Delta\subset H^2$ has generic multiplicity one. Its remaining component is $C_p$, also generically reduced. Thus $C_p$ has numerical class $3F_1+3F_2-\Delta$, where $F_i$ are ruling fibres. Translations preserve that class. On an elliptic curve translations on the product act trivially on numerical classes since they form a connected algebraic group. On the rational normalization factorwise automorphisms preserve both ruling classes. Using $F_i^2=0,\ F_1F_2=F_i\Delta=1,\ \Delta^2=2-2g$, the intersection number is $8-2g$. Distinct irreducible translates have no common component, so this bounds even their complex intersections.
2. **At most twelve translation parameters give the same curve.** The degree-two map from the normalization of $C_p$ to the first copy of $H$ branches precisely at the $2g+4$ singleton points $s$ in the fibres $2r+s$ of $f$. Indeed, a loop about the branch value exchanges the two sheets at $r$ and fixes the sheet at $s$. With first sheet $s$, the two partners are exchanged. With first coordinate above $r$, the local base change has degree two and the exchange disappears. Away from these fibres the ordered-pair covering is étale. The singleton points are distinct, and at least one belongs to $U$, since at most two points of $H$ lie outside $U$. A translation stabilizing $C_p$ preserves the branch set in its first coordinate. The image of a chosen singleton in $U$ determines the first translation, giving at most six choices. In the kernel of the first-coordinate action, the second translation permutes the two partners of any generic first point. Choose such a fibre with both partners in $U$. The image of one partner determines the translation, giving kernel size at most two.

For finite sets of points $z\in U(\mathbb R)^2$ and parameters $t\in U(\mathbb R)^2$, use the incidence relation “the coordinates of $z-t$ are distinct and have the same projection from $p$.” It is contained in $z\in C_p+t$. Among any thirteen distinct parameters there are at least two distinct curves, sharing at most eight points. Thus the graph contains no $K_{13,13}$.

This is a planar semialgebraic incidence problem on each of a bounded number of charts, with complexity independent of $E,p$. Here are details of uniformity. Put the cubic in real Weierstrass form using its flex. Split the real smooth locus into the positive and negative $y$ branches, the finitely many points with $y=0$, and the point at infinity if smooth. On each branch $x$ is an injective real coordinate, and singleton charts use one constant coordinate. The chord-and-tangent formulas for the group law are rational on finitely many pieces, including the inverse, double and identity cases. Collinearity with the pin is a determinant. Consequently the chart relation has a fixed-size real polynomial description with auxiliary $y$ variables. Real quantifier elimination for fixed input size bounds the resulting planar description uniformly. Products of two charts give subsets of $\mathbb R^2$ for both $z$ and $t$. The planar case of Fox–Pach–Sheffer–Suk–Zahl, summed over these boundedly many chart pairs, gives

$$
I(M,T)\ll (MT)^{2/3}+M+T
$$

for $M$ points and $T$ distinct translation parameters. [Fox–Pach–Sheffer–Suk–Zahl, Theorem 1.1, equation (1)](https://arxiv.org/pdf/1407.5705)

## From additive structure to incidences

Let $A=S\cap U$. For each surviving four-point line designate an ordered pair of distinct cubic points $a,b$ and its fourth point $p$. The pairs form a simple graph $G\subset A\times A$, with one edge per line, because the pair determines the line. All edge sums lie in $-A$ by the third-point condition. Write $|G|=\alpha n^2$ and assume $\alpha>0$. For applying graph Balog–Szemerédi–Gowers one can pad the two vertex sets to size $n$ with isolated smooth real points. Padding is only in this graph and does not change the geometric input or the set of edge sums.

There are subsets $X,Y$ with $L=|X+Y|\ll\alpha^{-5}n$ and $e=|G\cap(X\times Y)|\gg\alpha^2n^2$. In particular $T=|X||Y|\ge e$. The lower bound concerns retained edges of the original graph, so they still carry their exterior pins. [Chan–Lewenstein, Theorem 2.1 with $t=1$](https://arxiv.org/pdf/1502.05204)

For a fixed pin $p$ with $k_p$ retained edges, take every shift $t=(y,x)\in Y\times X$. Each retained edge $(a,b)$ gives the incidence $(z,t)$ with

$$
z=(a+y,b+x)\in(X+Y)^2.
$$

Subtracting the recorded shift recovers the edge. Hence $k_pT\le I(L^2,T)$, even when many choices have the same $z$. Sum over at most $n$ pins and divide by $T$. This yields

$$
\alpha^2 n^2 \ll n\big(L^{4/3}T^{-1/3}+L^2/T+1\big)
 \ll \alpha^{-22/3} n^{5/3} + \alpha^{-12}n .
$$

If the first summand dominates, then $\alpha^{28}n\ll1$. If the second dominates, then $\alpha^{14}n\ll1$, which also suffices. Adding back the $O(n)$ exceptional lines proves the cubic estimate.

## Passing to a bounded-degree curve

Factor the carrier into real irreducible components and discard repetitions. The points lying on linear components number at most $4d$. Four-point lines through them contribute $O_d(n)$. A real irreducible component that splits over $\mathbb C$ has only $O_d(1)$ real points, since a real point belongs to the intersection of its conjugate factors. Lines through these points again contribute $O_d(n)$.

Assign each remaining counted line an ordered triple of distinct points on the carrier, and assign each point to one containing component. There are at most $d^3$ choices of component triple. Apply Elekes–Szabó’s Theorem 4.1 with $c=1$ and the degree bound $d$ to each triple of components. Either its number of lines is $O_d(n^{2-\eta(1,d)})$, or the union of the three components is a cubic. Repetitions of nonlinear components are allowed in that theorem. With all component degrees at least two, the only way their union can have degree three is for all three to be the same irreducible cubic. The estimate above then applies, even if the fourth point is elsewhere on the original carrier. One may take $\epsilon_d=\min(\eta(1,d),1/28)$. [Elekes–Szabó, Theorem 4.1](https://arxiv.org/pdf/1302.5777)

## Boundary cases and verification

For $P(a)=(a,a^3)$, the third parameter is $-a-b$. The chord through $P(a),P(b)$, $a\ne b$, contains $p=(u,v)$ exactly when

$$
F_{u,v}(a,b)=(a-u)(b-u)(a+b+u)-(u^3-v)=0.
$$

If $v\ne u^3$, no affine line is contained in this cubic over $\mathbb C$. Every nonconstant affine line meets $a=u$ or $b=u$, and the polynomial is the same nonzero constant on both. A reducible polynomial of total degree three has a linear factor, so this polynomial is irreducible. If translation by $(s,t)$ fixes the curve, the translated polynomial is a scalar multiple of the original. Its leading homogeneous form fixes the scalar at one. The coefficients of $a^2,b^2$ in the difference are $t,s$, forcing $s=t=0$.

A uniform sublinear bound per pin before the graph selection is false. For $p=(0,1)$, choose $m$ distinct slopes $h>3$. The equation $z^3-hz-1=0$ has three distinct real roots for each slope, and different slopes give disjoint triples. These $3m$ cubic points and $p$ meet the four-point cap while $p$ completes $m$ trisecants. The fixed point in this example is off every exceptional tangent in the affine chart.

In a separate finite check, the set $P(a)$ for integers $|a|\le36$ gave 648 trisecants. Exhausting all pairwise intersections of these lines gave a maximum of four trisecants through any finite exterior point, attained at $(14,6944)$. For radii $6,12,24$ the respective maxima were $2,3,3$. These are exact finite counts for the interval example. The theorem uses no empirical bound. [Reproduction script](check_cubic_pins.py)

I also checked simple branching independently for one representative of each cubic type. For $y^2=x^3+Ax+B$ and $p=(u,v)$, substitute $y=mx+w$, $w=v-mu$, and take the discriminant in $x$ of $x^3-m^2x^2+(A-2mw)x+B-w^2$. In the singular examples divide out $(m-m_0)^2$, where $m_0$ is the slope from the pin to the singularity. The following degrees and monic gcds with the derivative were computed modulo 101. A gcd of one certifies square-freeness in characteristic zero here, since the leading coefficients survive reduction. The last row is a pin on the cuspidal tangent, where substitution gives a repeated factor $m^2$ even after division.

| Cubic type | $(A,B)$ | $p$ | Degree after division, or full degree if smooth | Gcd |
|---|---|---|---:|---|
| Smooth | $(-1,1)$ | $(0,2)$ | 6 | 1 |
| Node with real branches | $(-3,2)$ | $(0,2)$ | 4 | 1 |
| Isolated real node | $(-3,-2)$ | $(0,2)$ | 4 | 1 |
| Cusp | $(0,0)$ | $(1,2)$ | 4 | 1 |
| Cusp, excluded pin | $(0,0)$ | $(1,0)$ | 4 | $m$ |

The Lean theorem `finite_pin_sieve` takes the two graph-BSG size bounds and the per-pin incidence bound on actual finite sets, and derives the density exponent. The other declarations verify the translated-grid injection, summation over pins, intermediate inequalities, cuspidal chord and third-point identities, and the affine line and translation obstructions. All nine theorems passed the axiom audit in the project's pinned Lean 4.33.1 environment using only subsets of `propext`, `Classical.choice` and `Quot.sound`. The projection geometry, the applications of the three published theorems, and the passage to arbitrary bounded degree have paper proofs above. The full three-point carrier theorem has no end-to-end Lean certificate in this note. [Lean source](CubicTrisecants.lean)

Solymosi and Stojaković construct real configurations with the four-point cap and $n^{2-o(1)}$ four-point lines. For any fixed degree $d$, the proportion of their four-point lines with three points on one chosen degree-$d$ curve is at most $O_d(n^{-\epsilon_d+o(1)})$. This tends to zero even when the curve is chosen after seeing the configuration. Thus a bounded-degree extraction at the scale of those examples would need a different conclusion or a degree growing with $n$. [Solymosi–Stojaković, Theorem 1](https://arxiv.org/abs/1107.0327)

## What remains for Erdős #101

There is also a quantitative restriction on any counterexample. Write $Q(S)$ for all four-point lines and $b=|S\setminus E|$. Each line counted by $Q(S)-Q_E(S)$ contains at least two of these $b$ points. A pair determines its line, so

$$
Q(S)\ \le\ \binom b2 + O_d(n^{2-\epsilon_d}).
$$

Thus if $Q(S)\ge\delta n^2$ for fixed $\delta>0$, then every curve of fixed degree leaves at least $(\sqrt{2\delta}-o(1))n$ points outside it. This bound is uniform over the choice of curve.

The existing R1 proof uses four applications of a point-capture hypothesis to place four marked points per surviving line on a bounded-degree curve. The estimate here would allow that process to stop after three. More generally, it suffices to show that from $\delta n^2$ four-point lines one can capture three points per line on a single curve of degree bounded in terms of $\delta$, on a subfamily of size $c(\delta)n^2$. Indeed the uniform bound for that degree is smaller than $c(\delta)n^2$ for sufficiently large $n$. Finding this curve is open. A cubic containing many points of $S$ alone need not contain three points from the same four-point lines. [R1 and its capture lemma](https://github.com/lefttosolve2/open-math-agents/blob/25c58d68b05199f2d92e6cb1d3f73bd05aaa60f4/reductions/Erdos101.erdos_101.R1.lean) · [Green, Problems 69 and 71](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) · [Pinned Lean target](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/101.lean)

The original partial-net idea led to a weaker observation. On one row, take the products of the $m$ linear factors cut out by each of two other classes, in a coordinate avoiding infinity. If $m-h$ distinct crossings match, cancelling their factors leaves a quotient of polynomials of degrees at most $h$. At fixed positive density $h$ may grow linearly with $m$, so this identity alone supplies no bounded-degree constraint. The three-point theorem instead uses the cubic relation across all retained lines.
