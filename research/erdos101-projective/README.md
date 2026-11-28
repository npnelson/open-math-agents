# Lines on independently projected regular polygons

Research note by npnelson for Erdős #101, 28 November 2026.

**Four polygons.** Let $S$ consist of $N$ distinct points in the real projective plane, each a vertex of one of four independently projectively transformed regular polygons. Arbitrary vertex subsets and different polygon orders are allowed. If $T_4$ counts lines containing exactly four points of $S$, then

$$4T_4\le141N.$$

The linear order is sharp even with no five collinear. Four generic translates of a regular $n$-gon give at least $n$ such lines on $4n$ points. [Construction and preceding affine result](../erdos101-pinned-secants/README.md#counting-four-point-lines)

**Ordinary lines and growing covers.** For a cover by $k\ge1$ such polygons, the number $U$ of ordered collinear triples of pairwise distinct selected points satisfies

$$U\le (92k^2+4k)N.$$

Each four-point line contributes 24 triples. More generally, at most $U/2$ unordered pairs span a line with three or more points. Thus for fixed $k$, all but $O_k(N)$ pairs give ordinary lines. Even $k=o(\sqrt N)$ forces $T_4=o(N^2)$. These statements allow arbitrary line occupancies. The unrestricted Erdős problem remains open. [Erdős #101](https://www.erdosproblems.com/101)

## An obstruction from parallel chords

For the regular $n$-gon indexed by $\mathbb Z/n$, a chord from $j$ to $k$ has direction $(-\sin(\pi(j+k)/n),\cos(\pi(j+k)/n))$. For odd $n$ each direction occurs on exactly $(n-1)/2$ distinct chords. The involution $j\mapsto s-j$ has exactly one fixed vertex. The other $n-1$ vertices pair up, and no three vertices share a line. A projectivity can send all $n$ direction points at infinity into the affine plane. For example $[X:Y:Z]\mapsto[X:Y:Y+2Z]$ sends them to the line $y=1$. All are finite because $\cos(\pi s/n)\ne0$ for odd $n$. The projected polygon vertices are finite as well. The underlying regular-polygon and direction-point configuration is classical and occurs in the Böröczky examples. [Green–Tao, *On sets defining few ordinary lines*, §2](https://arxiv.org/abs/1208.4714)

Taking both endpoint patches to be this polygon shows that any uniform bound on the number of exceptional pins alone fails for projective images. For $n=193$ there are 193 finite pins each carrying 96 chords. The distinction that survives projection is whether the two polygon frames have the same image of the line at infinity.

## The two marked points of a polygon frame

For each polygon choose a real projectivity $H$ carrying the unit regular polygon to its given position. A *patch* is any selected subset of its vertices. Write

$$Q_H(z)=H[1+z^2:i(1-z^2):2z].$$

The parameters on the unit circle give real projective points, and the polygon vertices correspond to roots of unity. The image of the unit circle is a nonsingular conic. Two additional points in its complexification will control the exceptional pins. Put $a=Q_H(0)$ and $\bar a=Q_H(\infty)$. These distinct, nonreal, conjugate points span the real line $h_H=H(\{Z=0\})$. We call this line the frame's *horizon*. Its own polygon vertices are all off it. On any projective line there are at most two vertices of each patch.

Fix endpoint patches $A,B$ with marks $\{a,\bar a\},\{b,\bar b\}$. For a real projective pin $p$ count the ordered pairs $(x,y)\in A\times B$ such that $p,x,y$ are pairwise distinct and collinear.

| Frames of $A,B$ | Cap on ordered pairs at ordinary pins | Candidate exceptional pins |
|---|---:|---|
| Different horizons | 88 | Two projected polygon centers and the two real intersections of conjugate joins described below |
| One horizon, different marked pairs | 88 | Two projected centers and the common horizon |
| Identical unordered marked pairs | 66 | At most eight points off the common horizon, and that horizon |

**Proof of the table.** The incidence polynomial $F(z,w)=\det(p,Q_A(z),Q_B(w))$, using the displayed homogeneous representatives, has bidegree at most $(2,2)$. It is nonzero since the second conic cannot lie on the line through $p$ and a fixed first endpoint different from $p$. Remove all monomials and all factors corresponding on the algebraic torus to $z^i w^j=\omega$ for a root of unity $\omega$ and a primitive integer pair $(i,j)$. Remove their full multiplicities. The residual polynomial has at most $22V$ torsion points by Beukers–Smyth, where $V$ is its Newton polygon area. The Newton polygon of a product is the Minkowski sum of those of its factors. Indeed, the highest-weight forms multiply without vanishing for each linear weight, so their support functions add. Thus a translate of the residual polygon lies in the original one and $V\le4$. If the residual is constant it has no zeros. [Beukers–Smyth, *Cyclotomic Points on Curves*, §4.1](https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf)

If the marked pairs agree, reverse the second parameter if necessary to align them. The coefficients of $1$ and $z^2w^2$ are then zero because the two columns at each corresponding corner are proportional. The convex hull of the other seven exponent pairs has area three. This proves the improved residual bound $22\cdot3=66$.

Each removed binomial has a parametrization $(z,w)=(\alpha t^u,\beta t^v)$ with roots of unity $\alpha,\beta$, coprime $|u|,|v|$, and both absolute values at most two by the bidegree. The determinant vanishes as an identity on this component.

1. A constant endpoint must equal $p$, since otherwise its line through $p$ would contain a conic. There are no genuine pairs on this component.
2. If the absolute exponents are 1 and 2, the changes $t\mapsto -t$ pair opposite first vertices with the same second point on the parametrized conics. The opposite first endpoints and the projected first center lie on the image of a diameter. Except when the second point is $p$, this diameter also passes through $p$. There are at least two such distinct diameters, forcing $p$ to be the projected first center. The reversed exponents give the other center. This argument on the unit parameter circle allows the pin and the projected center to be ideal points.
3. If both absolute exponents are 1, then $w=\eta z$ or $w=\eta/z$. In the first case $p$ lies on the joins $ab$ and $\bar a\bar b$ whenever those joins are defined. In the second case the joins are $a\bar b$ and $\bar a b$. This follows by evaluating the identically zero homogeneous determinant at parameter zero and infinity. For the reversed parametrization multiply the second column by $z^2$ first. For **different horizons**, the marked pairs are disjoint since the two real horizons meet at one real point. In each matching the two joins are different. Otherwise they would form one real line containing all four marks and both horizons would coincide. Two distinct conjugate lines have a unique real projective intersection. This gives one candidate pin for each matching. For **one horizon with different marked pairs**, the pairs are disjoint by conjugacy and each join is precisely that horizon.

When the marked pairs agree, choose a single real projective change of coordinates sending the common horizon to infinity. Both frames become affine transformations, since each now preserves the line at infinity. Outside that line, the binomial classification for affine polygons leaves at most eight candidate pins. In the coordinates of the earlier proof these are the two ellipse centers, at most four common points of distinct ellipses and at most two homothety centers. For coincident ellipses only the common center is needed. This invokes the classification of the removed factors, so the improved residual cap of 66 still applies. These cases exhaust the coprime exponent pairs. [Affine classification and proof](../erdos101-pinned-secants/README.md#a-bound-for-two-polygons-viewed-from-a-point)

## Four colors

Assign each point of $S$ to one polygon containing it. An exactly-four-point line is *rainbow* when it contains one point of each color. Choose a smallest color of size $s\le N/4$ as the pins and fix two of the other colors as endpoints. A pin outside the exceptional set contributes at most the ordinary pair cap in the table. At an exceptional pin, different rainbow lines require disjoint groups of three points outside the pin class. Its contribution is at most $(N-s)/3$. The pin class meets any horizon in at most two points.

In either of the first two rows there are at most four exceptional pins in that class. For the third row there are at most ten, and the smaller cap of 66 applies. Thus the number $R$ of rainbow lines is bounded by one of

$$88s+4(N-s)/3\le23N,\qquad 66s+10(N-s)/3\le19N.$$

For a repeated color $i$ let $A_i$ be its class, $B_i=S\setminus A_i$, and $L_i$ the number of exactly-four-point lines that use two points of $A_i$. Each such line uses two points of $B_i$. Away from the horizon and projected center of frame $i$, a point of $B_i$ sees at most seven chords of $A_i$. Indeed, applying $H_i^{-1}$ gives an ordinary finite pin on or off the unit circle. On the circle it sees no genuine chord. Off the circle and away from zero, the secant involution $z\mapsto(p-z)/(1-\bar pz)$ is a nontrivial fractional linear map in Fu's classification. It matches at most 14 roots of unity and hence at most seven chords. The horizon of $i$ meets each other color class in at most two points. This leaves at most seven exceptional pins in $B_i$ including the center. At any such pin, distinct chords use disjoint pairs of $A_i$, giving at most $|A_i|/2$ chords. Double counting the two $B_i$ incidences gives the following inequality. [Fu, *Projective Equivalence for the Roots of Unity*, Theorem 3](https://arxiv.org/abs/1905.01510)

$$4 L_i\le 14|B_i|+7|A_i|.$$

Since $\sum_i|B_i|=3N$, the repeated-color lines contribute at most $49N/4$. Adding the rainbow estimate gives $T_4\le141N/4$.

## All ordered triples

Let $D$ be the maximum number of selected points on a line. For $N\ge2$ we have $2\le D\le 2k$. Fix ordered endpoint colors $i,j$, allow all of $S$ as pins, and put $m=\min(|A_i|,|A_j|)$. At any pin the number of genuine endpoint pairs is at most $2m$. Fixing one endpoint other than the pin leaves at most two intersections with the other conic.

In the first two rows of the table at most $D+2$ pins of $S$ are exceptional. This bounds the contribution by $88N+2(D+2)m$. The third row gives $66N+2(D+8)m$, which is also at most $88N+2(D+2)m$ since $12m\le22N$. Summing over the $k^2$ ordered choices and using $m\le|A_i|$ proves

$$U\le \big(88k^2+(2D+4)k\big)N.$$

The claimed bound follows from $D\le2k$, and $N<2$ is immediate. With no five collinear, one can instead use $U\le(88k^2+12k)N$. If a line contains $r\ge3$ points, its $r(r-1)$ ordered pairs are bounded by its $r(r-1)(r-2)$ ordered triples. Each ordered pair determines a unique line. Summing proves the ordinary-line consequence.

## Experiments and formal verification

Run `python research/erdos101-projective/experiment.py` from the repository root with Python 3.10 or later. The code uses homogeneous coordinates throughout. A finite-field evaluation rejects nonincidences, and every surviving determinant is checked exactly in the cyclotomic field. Equality of projective points is checked by their cross product, including points at infinity.

* **Different horizons.** Take a regular 97-gon and its image by $T[X:Y:Z]=[X+Y:3Y:Z+Y]$. Each of the two pins $[1:2:1]$ and $[1:4:1]$ gives exactly 96 ordered pairs. The first matches $j$ to $j$ and the second matches $j$ to $-j$. Both identities follow by applying $T$ to a point or its reflection across $Y=0$. The common point on the fixed axis is excluded. Moving either pin one unit in $x$ gives zero. An independent simultaneous change of coordinates preserved both entire lists of ordered pairs.
* **One horizon, different marked pairs.** A shear of the 97-gon produced 96 pairs through a direction point which a common coordinate change sent to a finite point. With identical marks, a scaling example produced 97 pairs at its center and zero after displacement.
* **One polygon.** All 18,528 unordered chords of the projected 193-gon fell into 193 direction classes of 96. A separate cyclotomic determinant computation verified all endpoints for one class. For two projected squares, 44 finite or ideal pins agreed with independent integer-coordinate counts.

`ProjectivePolygons.lean` proves the quadratic endpoint-join restriction, the nonzero intersection representative for distinct horizons, the seven-monomial expansion for identical marks, the isotropic-coordinate chord equation, the all-odd-orders direction count, and the two explicit projective incidence identities. In particular, `projected_odd_chords` counts the actual determinant-zero ordered pairs at each of the finite direction pins for every primitive root of odd order. The file also verifies that the polygon vertices are finite, no three are collinear, and distinct direction indices give different projective pins. It also checks fiber summation, the bounds from the incidence caps and the estimate for nonordinary pairs. The external torsion results, removal of their binomial components, and the full passage from projective polygon incidence to the counting hypotheses are given in the written proof. They remain obligations for an end-to-end Lean formalization.

The project uses Lean 4.33.1. The following Bash commands reproduce the compilation and axiom audit from the repository root.

~~~bash
src="$PWD/research/erdos101-projective/ProjectivePolygons.lean"
cd .oma/formal-conjectures
{
  cat "$src"
  sed -n 's/^theorem \([A-Za-z0-9_]*\).*/#print axioms ProjectivePolygons.\1/p' "$src"
} | lake env lean --stdin
~~~

All 18 public theorems compiled. Each axiom report contained a subset of `propext`, `Classical.choice`, and `Quot.sound`.
