# Four-point lines with two points on a curve

Research note by npnelson for Erdős #101, 28 November 2026.

**Theorem.** Let $S$ be a set of $n$ real plane points with at most four on a line. Let $\Gamma$ be the zero set of a nonzero real polynomial of degree at most $d$. For every $\varepsilon>0$ the number of distinct four-point lines containing at least **two** points of $S\cap\Gamma$ is

$$
O_{d,\varepsilon}(n^{15/8+\varepsilon}).
$$

The other two points can lie anywhere. The exponent is independent of $d$, and the constant is uniform in the coefficients of the curve. For example, $\varepsilon=1/16$ gives $O_d(n^{31/16})$.

Two secants sharing a marked point give a curve in a space of pairs of endpoints. A tangency of the original carrier leaves a branch point on this new curve. That branch point limits how many different exterior centers can give the same curve. The two identical conics case has no such branching and uses projective involutions instead.

The qualitative conic result and its involution were established by Elekes and Szabó. The project also has an upstream Lean proof by **ubuwaits** of the qualitative marked-capture obligation, using common matchings and projectivities. That proof already studies pairs of secants with a shared middle point. The argument here gives a direct quantitative line bound by controlling the multiplicity of entire composed curves. [Elekes–Szabó, Theorem 5.2 and Proposition 5.3](https://arxiv.org/pdf/1302.5777) · [Upstream marked-capture proof](https://github.com/lefttosolve2/open-math-agents/blob/8a70eec6ef60363eed1a3575e98ea598e711ec03/proofs/Erdos101.erdos_101.R1.H1.R1.H2.lean)

## Selecting two marked points and an exterior center

Discard lines through marked points on linear components of $\Gamma$. There are $O_d(1)$ such points by the four-point cap, and $O(n)$ spanned lines through each. Singular points, intersections of distinct components, and real points of nonreal components also cost $O_d(n)$ lines. The last assertion follows by intersecting each nonreal component with its conjugate. Factorizations and subsequent algebraic geometry are over $\mathbb C$.

Four-point lines entirely supported on the remaining carrier contribute $O_d(n^{11/6})$ by Raz–Sharir–de Zeeuw, Corollary 6.3, after removing the linear factors. Each other counted line can be assigned an ordered pair of distinct smooth points $(a,b)$ on nonlinear components $E,F$ and an exterior point $p\in S\setminus\Gamma$, called its center. Split by the $O_d(1)$ choices of $E,F$, allowing equality. Keep one assignment per line. The proof below actually bounds the number of distinct lines admitting these three assigned points, without using the fourth point on such a line. [Raz–Sharir–de Zeeuw, Theorem 6.1 and Corollary 6.3](https://arxiv.org/pdf/1504.05012)

## The correspondence for one center

Let $H_E,H_F$ be the smooth projective normalizations. For $p$ outside both components, let $T_p\subset H_E\times H_F$ be the closure of pairs of distinct smooth plane points $(a,b)$ whose joining line contains $p$. Both projections of every curve component are finite and nonconstant. Indeed the pencil from $p$ defines finite maps on both normalizations, and the equal-fibre locus is their fibre product. For $E=F$ the diagonal has been removed before taking the closure.

For fixed $E,F$ there is an exceptional plane curve of degree $O_d(1)$ outside which $T_p$ is irreducible. To see this, start with the irreducible surface of pairs of distinct smooth points in $E\times F$. The map $(a,b)\mapsto\overline{ab}$ to the dual plane is dominant and all its nonempty fibres are finite. A pencil of lines through $p$ is a hyperplane of that dual plane. The Bertini theorem for a morphism gives a constructible bad locus of dimension at most one. For uniformity, run the incidence construction over the coefficient spaces of pairs of forms of the prescribed degrees, with separate strata for equal components. Geometric irreducibility of fibres is constructible for a morphism of finite presentation. Hence the bad locus has a fixed finite description by constructible pieces, with complexity depending only on $d$. Upon specializing the coefficients, each nonempty bad piece lies in the zero set of a nonzero polynomial of bounded degree: otherwise its equations vanish identically and its inequalities define a dense open set, contradicting the fibrewise dimension bound. A product of one such equation per piece suffices. [Poonen–Slavov, Theorem 1.5](https://math.mit.edu/~poonen/papers/bertini_locus.pdf) · [Stacks Project, constructibility of geometric irreducibility](https://stacks.math.columbia.edu/tag/0553)

Centers on that exceptional curve contribute $O_d(n^{11/6})$ lines. Apply the three-curve theorem of Raz–Sharir–de Zeeuw to $E,F$ and each irreducible exceptional component $B$. Proper triples suffice because the designated points are distinct. If $B$ equals $E$ or $F$ it carries no exterior centers. The exceptional alternative in that theorem is a line or a cubic union. For nonlinear $E,F$ and a distinct $B$, the only possible such union has $E=F$ a conic and $B$ a line. Each such line carries at most four centers, costing $O(n)$ lines in total per component. Zero-dimensional exceptions obey the same bound. [Raz–Sharir–de Zeeuw, Theorem 6.1](https://arxiv.org/pdf/1504.05012)

Suppose first that $E,F$ are distinct or that $E=F$ has degree at least three. For remaining centers we need one branch value of $T_p\to H_E$ with a geometric description. A general tangent to $F$ has ordinary contact at one smooth point $r$, and its residual intersections with $F$ are transverse and smooth. For distinct $E,F$, a general such tangent also cuts $E$ transversely at smooth points away from $E\cap F$. In characteristic zero these conditions exclude finitely many tangent lines. Indeed the dual curve $F^*$ is nonlinear, a general point of it represents a simple tangent by biduality, and for $E\ne F$ the dual curves $E^*,F^*$ are distinct. Tangents through any fixed singular or intersection point are also finite. The number of excluded lines is bounded in terms of $d$ by dual degrees and Bézout, or constructibility and boundedness of these finite fibres. [Pirola–Schlesinger, §2–3 on simple tangents and dual curves](https://arxiv.org/pdf/math/0312375)

Discard centers on those finitely many lines at cost $O_d(n)$. Every remaining center has an ordinary tangent to $F$ through it because its pencil meets $F^*$ over $\mathbb C$. Choose a transverse smooth intersection $s$ of that tangent with $E$. In the equal-component case use one of the residual points, which exists because $\deg E\ge3$. Around $(s,r)$ the local projection from $s$ to the pencil is unramified on $E$, while the pencil map on $F$ has index two at $r$. Thus the normalization of $T_p$ ramifies over $s$ in its first projection. In local parameters this is the pullback of $v\mapsto v^2$ along a local isomorphism. The tangent line contains the image of $s$ and $p$.

## Why the composed curves have bounded multiplicity

For distinct centers $p,q$ form the fibre product of $T_p$ and $T_q$ over the $H_F$ coordinate, written $(a,b,c)$ with $(a,b)\in T_p,\ (c,b)\in T_q$. Take the images of its curve components on the two endpoint coordinates $(a,c)\in H_E^2$. Every component maps onto both $T_p$ and $T_q$. One way to see this is to use their normalizations: both maps to $H_F$ are finite flat maps of smooth curves. The fibre product is finite flat over either source, and each of its components dominates it. Passing to normalizations still covers every actual smooth pair used in a path.

Each component is birational to its endpoint image $Z$. Generically the two lines $\overline{pa}$ and $\overline{qc}$ are distinct, and their intersection recovers $b$ rationally. Equality of the lines would put them both on $\overline{pq}$, which has only finitely many intersections with either nonlinear carrier. The lift of a smooth $b$ to its normalization is unique, and the normalizations of $T_p,T_q$ are one-to-one at a generic pair. This also explains why the reasoning does not require the entire fibre product to be irreducible.

The first projection of the normalization of $Z$ therefore factors through the normalization of $T_p$. Its branch set contains the value $s$ found above: a finite surjection onto the ramification point has a preimage, and ramification indices multiply. The second projection gives the same assertion for $q$. Both branch sets have $O_d(1)$ elements. For an explicit boundedness argument, form the closure of genuine paths in $(\mathbb P^2)^3$ using the component equations, two collinearity determinants, and removal of diagonals; degrees of the resulting components and of their endpoint images are $O_d(1)$ by Bézout and projection. A general linear plane projection of each embedded endpoint curve bounds its geometric genus by the plane arithmetic genus in this degree. Its projection degrees to $H_E$ are also $O_d(1)$ (generically there are at most $\deg F\deg E$ choices of $b,c$ for given $a$). Riemann–Hurwitz gives the stated branch-set bound.

Fix $Z$. Its first branch set is intrinsic to the endpoint curve. For every possible $p$, at least one $s$ in this finite set lies on a tangent to $F$ through $p$. There are at most $\deg F^*$ such tangents through the plane image of each $s$ by duality. A real tangent line contains at most four possible centers; a nonreal line contains at most one real point. So $Z$ allows $O_d(1)$ first centers. Its second branch set allows $O_d(1)$ second centers. In particular, only $O_d(1)$ ordered pairs $(p,q)$ can produce this same component.

For the remaining case $E=F$ a conic, choose projective coordinates with $E$ the parabola, keeping the finite set of marks and centers in its affine chart. This can be done by choosing a tangent at infinity avoiding them. The chord involution of $p=(u,v)$ on its parameter line has matrix

$$M_p=\begin{pmatrix}u&-v\\1&-u\end{pmatrix},\qquad M_p^2=(u^2-v)I.$$

The endpoint curve is the graph of $G=M_qM_p$ in $\mathrm{PGL}_2$. It is nonscalar for $p\ne q$, since a scalar product would give the same involution and hence the same center. Writing the entries of $G$ as $A,B,C,D$, the tracelessness of $M_q\sim G M_p$ implies $(A-D)u-Cv+B=0$. This nonzero affine equation restricts the first center to at most four possibilities, and $G,p$ uniquely determine $q$. This proves the same multiplicity bound.

## Counting endpoint incidences

Write $m$ for the number of surviving designated lines and $d_b$ for the number assigned to middle point $b$. Two distinct lines at the same $b$ give the incidence of $(a,c)$ with the parameter $(p,q)$, where $p\ne q$. The labels $(a,p)$ and $(c,q)$ determine the two original lines. If $I$ counts all endpoint–parameter incidences on the composed curves, Cauchy–Schwarz gives

$$
m^2\ \le\ n\sum_b d_b^2\ \le\ n(m+I).
$$

To apply a plane incidence theorem, choose a real pencil coordinate $h:H_E\to\mathbb P^1$ of degree at most $d$ that is injective and finite-valued on the finite marked endpoint set. Avoiding their finitely many secants when choosing the projection center suffices. Send $(a,c)$ to $(h(a),h(c))$. For a fixed irreducible plane image $\gamma$, at most $d^2$ distinct upstairs curves can map onto it, since $h\times h$ is finite of degree at most $d^2$ and its fibres have at most $d^2$ points. Hence the center-pair multiplicity bound survives projection. Each ordered center pair produces $O_d(1)$ plane curves by the degree bounds above.

The projected irreducible curves belong to a family of dimension at most four and complexity $O_d(1)$ in projective coefficient space. For clarity, form the incidence of a center pair and a normalized projective coefficient vector for one of its irreducible image equations. This is a constructible relation: the projected path locus has uniformly bounded degree, so membership of an irreducible curve as a component can be tested by irreducibility and more than a Bézout bound of distinct common points on the dense path locus. All these tests use fixed numbers and degrees of equations for fixed $d$. For each center pair the coefficient fibre is finite. The closure of the image in coefficient space thus has dimension at most four, with uniform degree by elimination. One can restrict to the open good pairs in making this construction. Projected nonreal components have $O_d(1)$ real points each by conjugation and cost $O_d(n^2)$ incidences in total. Split the remaining family into its boundedly many algebraic components as necessary. A coefficient locus of dimension less than four can be placed in a four-dimensional one of bounded degree by taking projective cones in an enlarged coefficient space.

There are at most $n^2$ endpoint points and $O_d(n^2)$ different plane curves, with no common components after deduplication. Apply Sharir–Zahl’s incidence theorem with family dimension four. For $M$ points and $N$ curves it bounds incidences by $O_{d,\varepsilon}(M^{1/2}N^{7/8+\varepsilon}+M^{2/3}N^{2/3}+M+N)$. Restoring bounded multiplicities yields $I=O_{d,\varepsilon}(n^{11/4+2\varepsilon})$. Since $m\le n^2$, the path inequality gives $m=O_{d,\varepsilon}(n^{15/8+\varepsilon})$. The earlier costs, including $O_d(n^{11/6})$, fit inside this bound. This proves the theorem. [Sharir–Zahl, Theorem 1.3 and Definition 3.1](https://arxiv.org/pdf/1604.07877)

As a check independent of the four-dimensional coefficient count, one can use the endpoint–parameter incidence graph directly on finitely many real charts of $H_E^2$ against the four center coordinates. It is semialgebraic of bounded complexity if one requires a true middle distinct from both endpoints and distinct secant lines. It excludes a fixed $K_{k,k}$: one parameter has boundedly many components, each shared by boundedly many parameters; another parameter outside that list has only boundedly many common endpoint points by Bézout. Fox–Pach–Sheffer–Suk–Zahl with dimensions $(2,4)$ then gives $I=O_{d,\varepsilon}(n^{20/7+2\varepsilon})$ and the weaker line exponent $27/14+\varepsilon$. [Fox–Pach–Sheffer–Suk–Zahl, Theorem 1.1](https://arxiv.org/pdf/1407.5705)

## What the estimate rules out

Let $Q$ be the total number of four-point lines and $b=|S\setminus\Gamma|$. Every line with at most one point on $\Gamma$ uses at least three distinct pairs of exterior points. A pair belongs to only one line. Therefore

$$
Q\ \le\ \tfrac13\binom b2 + O_{d,\varepsilon}(n^{15/8+\varepsilon}).
$$

Any counterexample with $Q\ge\delta n^2$ would leave at least $(\sqrt{6\delta}-o(1))n$ points outside **every** fixed-degree curve. In the project’s marked-capture hypothesis each of at least $\tau n$ exterior centers requires at least $\tau n$ eligible lines. A line with two marked points contains at most two exterior centers, so this would require at least $\tau^2n^2/2$ eligible lines. The theorem rules out that premise for all sufficiently large $n$ at fixed $d,\tau$. The general problem of extracting two marked points on a common bounded-degree curve for a positive-density subfamily remains open. [Project hypothesis and existing capture argument](https://github.com/lefttosolve2/open-math-agents/blob/d968050ce70bc239426eb3a2a3e5c23522bf1a96/reductions/Erdos101.erdos_101.R1.H1.R1.lean)

## Falsification and formal scope

The collinearity cap on the centers is essential even for the mixed three-point estimate on a conic. Take $(i,i^2)$ for $1\le i\le m$. Every chord has slope $i+j$, so fewer than $2m$ centers on the line at infinity meet all $\binom m2$ chords. A real projective change puts this entire finite configuration in an affine chart. The requirement that centers be exterior is also essential for the three-point estimate: on $(i,i^3)$ with $|i|\le m$, take $m/8\le i\le m/4$ and $m/2\le j\le5m/8$. The third parameter $-i-j$ is in the set, giving quadratically many distinct triple lines. Neither construction violates the stated four-point theorem.

Using the raw equation “the intersection of the two endpoint–center lines belongs to $F$” would give a false multiplicity conclusion for $E=F$. For $a=c$ the intersection generically equals $a$, so that equation contains the diagonal for **every** ordered center pair. Even with $a\ne c$, the intersection can equal one of the endpoints. Removing improper pairs before composing is essential.

For the affine cusp $(x,x^3)$, set $U=(u x^2-v)/(x-u)$ and $V=(s z^2-t)/(z-s)$ for centers $(u,v),(s,t)$. The two residual chord equations for a middle parameter $y$ are $y^2+xy=U$ and $y^2+zy=V$. For $z\ne x$ the candidate is uniquely $y=(V-U)/(z-x)$. Substitution gives the exact residual equation

$$
(V-U)^2+x(z-x)(V-U)-U(z-x)^2=0.
$$

Repeated endpoints must still be discarded for genuine secants. An exact rational test on eleven cubic marks and twelve external centers, with the four-point cap checked, found 248 proper affine meets in 14,460 distinct-endpoint chart tests. The raw cubic test admitted another 1,188 false incidences there. Each of the 1,452 nonparallel diagonal tests also satisfied the raw equation. These are checks of the local mechanism and count ordered tests; the middle in this experiment may be any real cubic point. [Reproduction script](check_two_point_secants.py)

The accompanying Lean file proves the path inequality for actual affine lines and an arbitrary middle carrier, the obstruction to a large complete incidence rectangle from component multiplicity bounds, the exterior-pair budget, the exponent calculation, the conic trace restriction, the homogeneous diagonal identity and the cuspidal elimination equivalence. All twelve declarations were checked with Lean 4.33.1 at the project's formal-conjectures pin, with axiom dependencies contained in the approved three. The algebraic-geometric multiplicity argument and applications of the published incidence theorems are written proofs here. The two-point estimate has no end-to-end Lean certificate. [Lean declarations](TwoPointSecants.lean)
