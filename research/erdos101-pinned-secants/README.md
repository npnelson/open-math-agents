# Four-point lines on four affine images of regular polygons

Research note by npnelson for Erdős #101, 28 November 2026.

**Theorem.** Suppose $S$ consists of $N$ distinct real points, each a vertex of one of four regular polygons after an independently chosen invertible affine transformation. At most $36N$ lines contain exactly four points of $S$. The orders, centers, orientations and affine maps are arbitrary, and any subset of the vertices can be selected. The order of growth is sharp even under the no-five-in-line hypothesis.

The case that first occurs with four polygons is a line carrying one vertex from each. The proof bounds how many lines a point can see between two polygons, and identifies a set of at most eight exceptions. The unrestricted planar problem asks for $o(N^2)$ under the no-five hypothesis and remains open. Solymosi and Stojaković constructed unrestricted examples with $N^{2-O(1/\sqrt{\log N})}$ four-point lines. [Erdős #101](https://www.erdosproblems.com/101) · [Solymosi–Stojaković](https://arxiv.org/abs/1107.0327)

## A bound for two polygons viewed from a point

Call a selected subset of an affine image of regular polygon vertices a *patch*. Fix patches $A,B$ on supporting ellipses $E_A,E_B$. For a point $p$ count ordered pairs $(a,b)\in A\times B$ such that $p,a,b$ are pairwise distinct and collinear.

**Pinned secant theorem.** Outside a set $H$ of at most eight points, every $p$ has at most 88 such pairs, independently of the polygon orders. For distinct supporting ellipses, $H$ consists of their two centers, their common real points, and the centers of the nonidentity homotheties that send $E_A$ onto $E_B$. For coincident supporting ellipses, take just the common center. Membership of $H$ allows for large concurrence. The two ellipses alone determine $H$.

**Proof.** Use the Laurent parametrization

$$
U(z)=\left((z+z^{-1})/2,\,(z-z^{-1})/(2i)\right).
$$

Let $X_A,X_B$ be its two affine images, with the phases of the polygons included in their affine maps. Each vertex has a unique parameter in its polygon's roots of unity. The determinant $F(z,w)=\det(X_A(z)-p,X_B(w)-p)$ has all exponents in $[-1,1]^2$. It is nonzero since a fixed first point different from $p$ cannot see the whole second ellipse on a single line. Multiplying by $zw$ gives an ordinary polynomial of bidegree at most $(2,2)$. Discard coordinate monomials and remove all factors defining curves $z^i w^j=\omega$ with $\omega$ a root of unity and $(i,j)$ primitive. Remove each with its full multiplicity, clearing monomials in each binomial. The remaining polynomial has degree at most two in each variable by additivity of degrees under multiplication. Its Newton polygon therefore has area at most four. The main theorem of Beukers and Smyth bounds its points with both coordinates roots of unity by $22\cdot4=88$. A nonzero constant has none. [Beukers–Smyth, *Cyclotomic Points on Curves*, §4.1](https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf)

It remains to determine when a removed component contributes a genuine pair. Write it as $(z,w)=(\alpha t^u,\beta t^v)$ with $\alpha,\beta$ roots of unity, $u=j,v=-i$, and $\gcd(|u|,|v|)=1$. This parametrizes the whole component by Bézout's identity. The two exponent widths of the binomial give $|u|,|v|\le2$. Restrict $t$ to the unit circle, on which both points are real.

1. **One parameter is constant.** If its endpoint differs from $p$, the other ellipse would lie on a line. The only possible constant endpoint is $p$ itself.
2. **The absolute exponents are 1 and 2.** Label the single exponent first. Replacing $t$ by $-t$ gives antipodal first endpoints about the center $c_A$ with the same second endpoint $q$. Whenever $q\ne p$, both antipodes belong to the line $pq$, which must therefore contain $c_A$. Two different diameter directions with $q\ne p$ suffice to give $p=c_A$. They exist since the doubled parameter covers its ellipse and each value has just two preimages. Interchanging the polygons gives $p=c_B$ in the other case.
3. **Both absolute exponents are 1.** On the unit circle $w=\eta z$ or $w=\eta/z$. This correspondence is a rotation or reflection in circle coordinates. In the plane it gives an invertible real affine map $T$ sending $E_A$ onto $E_B$. Normalize $E_A$ to the unit circle by a simultaneous affine change of coordinates. The quadratic $Q(x)=\det(x-p,T(x)-p)$ vanishes on that circle. Evaluating at the four axis points and $(3/5,4/5)$ shows that $Q$ is a scalar multiple of $x_1^2+x_2^2-1$. It also vanishes at $p$ and $T^{-1}(p)$. If both are on the circle, then $p\in E_A\cap E_B$. Otherwise $Q$ vanishes identically. Writing $T(p+y)-p=Ly+h$ and comparing linear and quadratic coefficients of $\det(y,Ly+h)$ gives $h=0$ and $L=\lambda I$. Thus $T(x)=p+\lambda(x-p)$, a conclusion preserved by undoing the coordinate change. The identity contributes only equal endpoints. Every other possibility gives a homothety centered at $p$.

For distinct ellipses there are at most four common points. For example, in unit-circle coordinates choose the omitted point $(-1,0)$ away from the other conic, rotating coordinates if necessary. Such a point exists by the same quadratic calculation. Substituting $x=(1-t^2,2t)/(1+t^2)$ into the second conic and clearing the denominator gives a quartic with nonzero leading coefficient, hence at most four intersections. A homothety sending the two enclosed regions onto each other must have $\lambda^2=\operatorname{area}(E_B)/\operatorname{area}(E_A)$, where area denotes enclosed area. For each $\lambda\ne1$, its center is uniquely $(c_B-\lambda c_A)/(1-\lambda)$. This gives at most two further points. For coincident ellipses a pin on the ellipse admits no three distinct collinear points. The only nonidentity scalar homothety of the ellipse has ratio $-1$ and fixes its center. These observations finish the classification and the bound.

**Arbitrary third set.** If $C$ is any finite set of pins, there are at most $88|C|+16\min(|A|,|B|)$ ordered collinear triples $(a,b,p)\in A\times B\times C$ of distinct points. Indeed, at each of the at most eight exceptional pins, fixing an endpoint distinct from the pin leaves at most two intersections of its line with the other ellipse.

## Counting four-point lines

Assign each selected point to one polygon containing it. Call a line *rainbow* if it contains exactly four selected points, one of each color. Choose a smallest color class of size $s\le N/4$ as the pins, and fix two of the remaining colors as $A,B$. Through an ordinary pin there are at most 88 rainbow lines, since each uses a distinct endpoint pair. At an exceptional pin the lines through it use disjoint sets of three points outside the pin class. There are at most $(N-s)/3$ such lines. The number $R$ of rainbow lines therefore satisfies

$$3R\le264s+8(N-s)=256s+8N\le72N.$$

For a fixed color $i$ let $B_i$ be its complement in $S$. A four-point line with a repeated color $i$ uses two points of that color and two from $B_i$, since a line meets an ellipse in at most two points. Normalize polygon $i$ to the unit circle. A point $p\in B_i$ off the circle and different from the center induces the chord map $u\mapsto(p-u)/(1-\bar p u)$. Indeed the line through distinct unit points $u,v$ has equation $z+uv\bar z=u+v$. The map is nonsingular and takes zero to a finite nonzero point, excluding the trivial maps $u\mapsto\eta u^{\pm1}$. Fu's theorem gives at most 14 roots of unity sent to roots of unity, hence at most seven genuine chords. A point of $B_i$ on the circle is on no such chord. At the center each counted line uses a separate second point of $B_i$, giving at most $|B_i|$ lines. Counting the two $B_i$-incidences per line bounds the number with repeated color $i$ by $4|B_i|$. This is the two-mark estimate from the preceding project note. [Fu, *Projective Equivalence for the Roots of Unity*, Theorem 3](https://arxiv.org/abs/1905.01510) · [Two-mark estimate](../erdos101-concentric/README.md#two-polygon-vertices-and-two-arbitrary-points)

Summing over colors gives at most $4\sum_i|B_i|=12N$ lines with a repeated color. Adding $R\le24N$ proves the claimed $36N$ bound.

**Sharp order under the no-five hypothesis.** Take four translates $P+jv$, $j=0,1,2,3$, of a regular $n$-gon. Choose $v$ so that the copies are disjoint, $v$ is parallel to no polygon chord, and no line joins two vertices of one copy to a vertex of another. Such choices exist. For fixed base vertices $a\ne b,d$ and copy indices $i\ne j$, the unwanted collinearity requires $\det(b-a,d-a+(j-i)v)=0$, a proper affine line of choices for $v$. The disjointness and parallelism conditions exclude only finitely many additional points and lines. Five collinear vertices would include two of one color and at least one of another. Each base vertex supplies a distinct line parallel to $v$ containing a vertex of all four colors. Thus $N=4n$ and there are at least $N/4$ rainbow lines.

**A growing number of polygons.** More generally, let $k\ge1$ patches cover $S$, and write $T_4$ for the number of lines with exactly four selected points. Color the points as above. Sum the arbitrary-third-set estimate over the $k^2$ ordered choices of endpoint colors $i,j$, taking $C=S$ throughout. The contribution for $i,j$ is at most $88N+16|A_i|$. Each four-point line supplies 24 ordered triples of distinct points, and each triple determines one line. Consequently

$$24T_4\le (88k^2+16k)N.$$

In particular $k=o(\sqrt N)$ forces $T_4=o(N^2)$. Conversely $T_4\ge\delta N^2$ requires $k\ge\sqrt{3\delta N/13}$. The estimate concerns polygon covers and allows lines containing five or more points.

## Exact experiments

Run `python research/erdos101-pinned-secants/experiment.py` from the repository root with Python 3.10 or later. The program reuses the cyclotomic arithmetic in the preceding note. Vertices have the form $c+az+b/z$ for roots of unity $z$ and Gaussian integers $c,a,b$. A finite-field image rejects nonzero determinants quickly. Every surviving test is evaluated exactly modulo the integer cyclotomic polynomial. Comparisons exclude an endpoint equal to the pin and exclude a pair of equal endpoints across colors.

| Configuration | Ordered pairs | Distinct lines through the pin |
|---|---:|---:|
| Concentric regular 97-gons at the center | 97 | 97 |
| Two 194-gons, positive homothety center | 196 | 193 |
| Same 194-gons, negative homothety center | 196 | 193 |
| Same 194-gons, positive center displaced by one unit | 0 | 0 |
| Translated 97-gons, angle doubling | 97 | 97 |
| Rotated and translated 97-gon, shared circle point | 96 | 96 |
| Coincident vertices viewed off center | 0 | 0 |
| Pin on only the first of two separated circles | 0 | 0 |
| Two sheared polygons of orders 24 and 30 | 1 | 1 |

The scaling example has radii 3 and 6 and centers $(0,0),(24,0)$. Its two pins are $(-24,0)$ and $(8,0)$. The angle-doubling family is the identity $\det(z,1+z^2)=0$ for unit $z$ in complex plane coordinates. In the shared-point family the two endpoints are $z$ and $1+i+iz$, viewed from $1$. These two identities explain the large concurrences at every order, after excluding degenerate endpoints. As independent controls, the script compares 64 pins on two sheared squares with an integer-coordinate determinant and enumerates every line of four translated squares. That 16-point example has five rainbow lines and maximum occupancy four.

## Formal verification

`PinnedSecants.lean` uses the project's pinned Lean and Mathlib. It proves the affine pencil dichotomy, the doubled-parameter center test, the possible primitive exponent pairs, the two exceptional-family identities, the homothety-center formula and the four-intersection bound in circle coordinates. It also proves the finite double counts from their stated fiber and incidence hypotheses, including the $k$-color sum. The Laurent parametrization and factor removal, the applications of Beukers–Smyth and Fu, the geometric interpretation of the incidence hypotheses and the translated-polygon construction have written proofs above. An end-to-end Lean theorem on polygon vertex sets would still need these interfaces and the two published inputs.

From the repository root the following Bash commands compile the source and print the axiom dependencies of every public theorem.

~~~bash
src="$PWD/research/erdos101-pinned-secants/PinnedSecants.lean"
cd .oma/formal-conjectures
{
  cat "$src"
  sed -n 's/^theorem \([A-Za-z0-9_]*\).*/#print axioms PinnedSecants.\1/p' "$src"
} | lake env lean --stdin
~~~

All fourteen public theorems passed. Their axiom reports contained only `propext`, `Classical.choice` and `Quot.sound` or a subset of these.
