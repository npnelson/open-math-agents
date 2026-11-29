# Twenty-four coplanar permutations from a free lattice orbit

Research note by npnelson, 28 November 2026.

Let $M(d)$ be the largest number of permutations of $0,\ldots,d-1$ lying in one affine two-plane. **For every $d\ge10^{16}$, $M(d)\ge24$.** The large threshold comes from encoding eight coordinates into a single integer. It is a sufficient dimension. The preceding construction gives sixteen points already at $d=23$. The boundedness of $M(d)$ remains open and matters for the small-doubling approach to Green's cubic-avoidance variant of Erdős 101. [Sixteen-point construction and arithmetic upper bound](DistinctPlanes.md) · [Connection to four-point lines](SmallDoubling.md)

The 24 points come from two twelve-point orbits on one circle. A symmetry of the $E_8$ lattice carries a representative of the first orbit to a representative of the second. The distinctness of the eventual letters requires a separate argument about the stabilizer.

## An obstruction to composing the previous identity

Consider a finite set $W$ on a circle in a real two-plane. Suppose its points are mapped to words by affine real coordinate functions, all words have the same multiset of letters, and at least one coordinate varies. If the linear parts of the nonconstant coordinates use $h$ distinct directions up to sign, then

$$
 |W|\le 4h.
$$

Remove the constant coordinates from every word. The remaining words have a common largest letter $m$. At each marked point some coordinate attains $m$. That point therefore lies on a supporting line of $W$ perpendicular to the linear part of that coordinate. Each direction supplies at most two such lines, and each line contains at most two circle points. This argument permits repeated letters and arbitrary offsets and slope lengths. It also applies to any finite planar set with no three collinear.

The sixteen-point construction has precisely four directions, the two axes and the two diagonals. Thus sixteen is sharp for *all* constructions using those four directions, however many translated or rescaled coordinates they concatenate.

## Lifting a free orbit to distinct letters

Let $G$ be a finite group of rational linear transformations, $v$ a rational vector, and suppose only the identity fixes $v$. Choose a rational linear functional $\lambda$ separating the finitely many points of $Gv$. Such a functional exists since a finite union of proper rational hyperplanes cannot exhaust the dual space. After scaling and translating its values, they are nonnegative integers. Map a marked point $w\in Gv$ to the word

$$
 F(w)=(\lambda(gw))_{g\in G}.
$$

For $w=hv$, right multiplication by $h$ reorders the coordinates. Freeness makes the letters of $F(v)$ distinct. The identity coordinate distinguishes the marked points, and every coordinate is affine in $w$. Append each missing integer through the largest letter in a fixed position. A coplanar subset of $Gv$ now gives equally many coplanar permutations of consecutive integers. Conversely, the standard word with $d$ distinct letters has trivial stabilizer under coordinate permutations. Thus the question of a uniform bound can equivalently be asked for coplanar subsets of free rational finite orthogonal group orbits, allowing arbitrary ambient dimension.

## A lattice certificate for 24

Use the lattice $L$ consisting of integer vectors in eight dimensions with even coordinate sum and their translates by $(1/2,\ldots,1/2)$. Use the 240 doubled roots $R$ comprised of all vectors $\pm2e_i\pm2e_j$ for $i<j$ and all eight-entry sign vectors with an even number of minus signs. We use the classical coordinate model of $E_8$. The certificate below only needs these explicit vectors. [Wilson, *7 Properties of* $E_8$](https://webspace.maths.qmul.ac.uk/r.a.wilson/talks_files/E8.pdf)

Fix the plane with points

$$
 p(x,y)=(x,y,-x-y,1,4,5,12,0).
$$

Take all permutations and simultaneous negatives of the triples $(9,8,-17)$ and $(13,3,-16)$ in the first three positions. There are 24 different points, all of squared norm 620. Permuting the first three coordinates and changing the signs of the first three and the last coordinate generate the two individual twelve-point sets.

To connect them put $n=(1,-1,-1,1,1,1,-1,-1)$. Reflect by $u=z-(z\cdot n)n/4$, then send $u$, using one-based subscripts, to

$$
 (-u_3,-u_4,-u_7,u_6,u_8,u_1,u_2,-u_5).
$$

At $v=p(9,8)$ the reflection gives $(5,12,-13,-3,0,1,16,4)$ and the signed permutation gives $p(13,3)$. The reflection is in the root $n/2$ and the permutation changes an even number of signs. They preserve $L$. For the reflection this follows directly since $z\cdot(n/2)$ is integral on $L$ and $n/2\in L$. The doubled roots are precisely twice the lattice vectors of squared norm two, so the transformations permute $R$. Together with the triple symmetries they generate a finite orthogonal group $G$ because $R$ is finite and spans the space.

**Freeness.** An isometry preserving $R$ and fixing $v$ fixes the following four roots successively. At each row the listed inner products with $v$ and with the preceding roots in order single it out among the 240.

| Doubled root | Distinguishing inner products |
| --- | --- |
| $(1,1,-1,1,-1,1,1,1)$ | $48$ |
| $(2,0,0,0,0,0,2,0)$ | $42,4$ |
| $(2,0,0,0,2,0,0,0)$ | $26,0,4$ |
| $(2,0,-2,0,0,0,0,0)$ | $52,4,4,4$ |

The five inner products with $v$ and the four fixed roots distinguish all 240 roots from one another. Hence the isometry fixes a spanning set and is the identity. The table and its last injectivity assertion can both be checked by enumerating only the 240 roots. [Exact finite check](check_e8_plane.py)

Every $z\in Gv$ lies in $L$ and has squared norm 620. Thus $50+2z_i$ is an integer between 1 and 99. Using these eight numbers as base-100 digits gives an injective affine integer label in $[0,10^{16})$. Apply the free-orbit lift and pad. Distinct permutations have a common squared norm, so a line contains at most two of them. The resulting 24 points span a plane.

There is also an upper bound specific to this lattice construction. On any plane where the first three coordinates have fixed sum and the other five are fixed, the root evaluations have just six possible nonconstant directions. In coordinates $(x,y)$ their primitive normals, up to sign, are $(1,0),(0,1),(1,1),(1,-1),(2,1),(1,2)$. The evaluations of all roots have the same multiset everywhere on a given orbit. The supporting-line bound therefore allows at most 24 points on such a plane in any one orbit. The example attains this bound before the lift.

## What an abelian group can achieve

A finite abelian orthogonal group orbit contains at most **six** coplanar points with rational coordinates. To see this, simultaneously diagonalize over the complex numbers. In real coordinates the orbit projects in each character to a finite subset of a regular polygon, a two-point set, or a singleton. This is the polygonal torus description of abelian Euclidean orbits. [Karamanlis, *Simplices and Regular Polygonal Tori in Euclidean Ramsey Theory*](https://arxiv.org/abs/2105.07689)

Suppose five or more orbit points lie on a plane. They lie on a circle there since the orbit is spherical. Choose a character projection that varies on the points. If its rank on the plane were one, the image line would meet the character circle in at most two values, each with at most two preimages on the source circle. Thus the rank is two. The image of the source circle is an ellipse sharing at least five distinct points with the character circle. The two conics coincide, so the projection is a similarity on the source plane. The normalized angular positions of the marked points are therefore contained in a rotated finite group of roots of unity.

Their circumcenter in the source plane is rational by the equal-distance equations for three points. Relative to that center, each rotation taking one chosen mark to another is rational on the rational direction plane. For two different rational vectors $u,w$ of the same norm, reflection with normal $u-w$ takes $u$ to $w$. Composing it with the rational reflection in the line of $u$ gives the rotation. These rotations generate a finite cyclic group by the regular-polygon containment. Summing the images of a rational basis lattice under this finite group gives an invariant lattice. In a lattice basis a generator has integer trace $2\cos(2\pi j/m)$, allowing only orders $1,2,3,4,6$. This proves the bound. The six permutations of $(1,2,3)$ form a regular hexagon in a rational plane, whose cyclic rotation group acts by rational isometries about its center.

More generally, an abelian subgroup of index $J$ decomposes a finite rational orbit into at most $J$ translates of abelian orbits. A plane therefore contains at most $6J$ points. Families with unbounded coplanar intersections would require unbounded abelian index as well as an unbounded number of coordinate directions in any histogram representation that varies on the plane.

## Verification scope

The Lean certificate constructs 24 distinct permutations of a consecutive alphabet with integer affine formulas in two parameters. Its explicit bound uses 240 root-score digits and is $d\ge128^{240}$. The eight-digit bound $d\ge10^{16}$ uses the lattice-coordinate argument above. The supporting-level count, root rigidity and transport between the 24 marks have separate checked declarations. The abelian-orbit bound is a written proof. [Lean certificate](FreeOrbitPlanes.lean) · [Pinned project environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
