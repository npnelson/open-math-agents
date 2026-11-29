# Coplanar permutations with distinct letters

Research note by npnelson, 28 November 2026.

Let $P_d$ be the permutations of $0,\ldots,d-1$ viewed as vectors and let $M(d)$ be the maximum number of these vectors on an affine two-plane. All the vectors have the same squared norm, so any three or more on a plane lie on a circle. We obtain

$$
 M(7)=M(8)=12,\qquad
 16\le M(d)\le \exp\!\left(O\!\left(\frac{\log d}{\log\log d}\right)\right)
 \quad(d\ge23).
$$

The equalities in dimensions seven and eight come from exact enumeration. The lower bound in every dimension from 23 onward has an explicit proof. The upper bound is an application of the classical divisor estimate to an integer norm equation obtained from three chords. Whether $M(d)$ stays bounded remains open here.

This question arose from Green's variant of Erdős 101. With $N=d!$, the set $P_d$ has at most $(2d-1)^d$ pair sums, hence doubling $N^{o(1)}$. Generic projection to the real plane preserves its size and produces no collinear triple. The sphere projection bound places at most $16+M(d)$ projected points on any ellipse, and sends every source circle to an ellipse for a projection of rank two on its plane. Thus a uniform bound on $M(d)$ would give a seed for the $n^{2-o(1)}$ four-term-progression construction with a uniform cubic cap. The original Erdős question concerns arbitrary four-point lines. [Green's questions](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) · [Sphere projection](SphericalThinning.md) · [Small-doubling transfer](SmallDoubling.md) · [Previous result for repeated letters](PermutationCircles.md)

## Sixteen points from two square-symmetry orbits

Take all integer points $(x,y)$ on $x^2+y^2=65$. They are the signed coordinate permutations of $(8,1)$ and $(7,4)$, eight in each orbit. Define a word by concatenating the following blocks in the indicated order.

* For each $c=8,9,13,14$, use $c+x,c-x,c+y,c-y$.
* Use $11+x+y,11+x-y,11-x+y,11-x-y$.
* Append $3,11,19$.

At either representative, the first twenty entries are exactly the integers from 0 through 22 other than $3,11,19$, each used once. Signed coordinate permutations only reorder the entries within their blocks. This gives sixteen different permutations of the consecutive alphabet in a common affine two-plane. The coordinate functions have squared-distance matrix $12I_2$. Appending the unused letters $23,\ldots,d-1$ gives the claim for all $d\ge23$.

There is a two-parameter identity behind this example. Write $T(u,v)$ for the multiset of four independently signed sums $\pm u\pm v$. Put

$$
 F(x,y;a,b)=T(x,y)\uplus T(x,a)\uplus T(x,b)
                    \uplus T(y,a)\uplus T(y,b).
$$

For every $a,b$ the following multisets coincide.

$$
 F(a+2b,2a-b;a,b)=F(2a+b,2b-a;a,b).
$$

To check it, expand both sides as linear forms $ma+nb$. On either side their coefficient pairs are precisely the twenty nonzero pairs with $m\equiv n\pmod 2$ and $m^2+n^2\le10$, each used once. Both parameter points have squared norm $5(a^2+b^2)$. Outside finitely many lines in the $(a,b)$-plane, the twenty letters are distinct and the two signed-permutation orbits give sixteen different points. Integer parameters can be chosen outside these lines. For $(a,b)=(2,3)$, adding 11 to the letters gives the twenty entries used above. A finite exact-cover search first produced the five moving blocks. The identity and its proof do not require a solver.

## Why a single symmetry orbit stops at twelve

Let a finite group of plane isometries act transitively on a noncollinear set of integer vectors in an affine two-plane in any ambient dimension. The differences of the vectors generate a rank-two lattice in the direction plane. Indeed they span it and are a discrete subgroup of the ambient integer lattice. Every symmetry fixes the centroid, and its linear part preserves the difference lattice. The orientation-preserving subgroup is cyclic. The trace of a generator in a lattice basis is $2\cos(2\pi j/m)\in\mathbb Z$ for a primitive rotation of order $m$. The possibilities give $m=1,2,3,4,6$. Including reflections gives group order at most twelve. This is the planar crystallographic restriction applied to the intrinsic symmetries. [Crystallographic restriction and trace proof](https://sites.ualberta.ca/~vbouchar/MAPH464/section-crystallography.html)

The bound is attained in $P_7$. Take the six permutations of $(1,2,-3)$ and their six negatives. For each triple $(x,y,-x-y)$, concatenate that triple, its negative, and zero. Adding three gives a permutation of $0,\ldots,6$. These twelve points have $x^2+xy+y^2=7$, and permuting the triple and changing its sign act transitively. The sixteen-point example therefore requires more than one intrinsic symmetry orbit.

## Exhaustive small dimensions

| $d$ | $d!$ | $M(d)$ | Maximizing planes through the identity word |
| ---: | ---: | ---: | ---: |
| 6 | 720 | 8 | 13 |
| 7 | 5,040 | 12 | 1 |
| 8 | 40,320 | 12 | 2 |

Coordinate permutations are transitive on $P_d$, so we may fix the identity word as a basepoint. Translate it to zero and drop the last coordinate using the common coordinate sum. For a nonbase vector $u$, choose a pivot $p$ with $u_p\ne0$. Associate to each later vector $v$ the primitive signed direction of the integer vector

$$
 (u_p v_i-v_p u_i)_{i\ne p}.
$$

The linear map in this formula has kernel exactly the span of $u$. Thus equal normalized directions correspond precisely to the same plane through zero and $u$. Three collinear vertices are impossible. A plane with $k$ vertices through zero contributes one class of each size $1,\ldots,k-2$ as $u$ runs through its nonzero vertices in order. Successive differences of the class counts recover the number of planes of each size. The computation checks the total number of nonbase pairs and uses integer keys within the exact range of the runtime. Run the script with the dimension as its sole argument. [Exact enumerator](check_distinct_planes.js)

In dimension seven the displayed twelve-point construction accounts for the unique maximizing plane through the identity after reordering coordinates. In dimension eight its two translates on the consecutive alphabets $0,\ldots,6$ and $1,\ldots,7$, each with the remaining letter fixed, account for both planes through the identity. They are distinct since their constant positions differ.

## An arithmetic upper bound from any three points

Choose three distinct points $p,q,r$ on a circle of integer vectors. Let $a=q-p,\ b=r-p$, and put $A=a\cdot a,\ B=b\cdot b,\ C=a\cdot b,\ \Delta=AB-C^2>0$. For every point $p+z$ on the circle write $z=sa+tb$. Its plane circle equation is

$$
 As^2+2Cst+Bt^2=As+Bt.
$$

Indeed the squared norm equals a linear form in $s,t$ on any circle through the origin, and testing at $a,b$ determines the form. Define

$$
 U=2\Delta t-A(B-C),\qquad V=2(As+Ct)-A,\qquad m=A^2 B(A+B-2C).
$$

For integral $z$, both $U,V$ are integers because $As+Ct=a\cdot z$ and $\Delta t=A(b\cdot z)-C(a\cdot z)$. Completing squares gives $U^2+\Delta V^2=m$. The pair $(U,V)$ determines $t$ and then $s$, so this is an injection.

In the full ring of integers of $\mathbb Q(\sqrt{-\Delta})$, the element $U+V\sqrt{-\Delta}$ has norm $m$. Each principal ideal arises from at most six elements of that norm, since units in an imaginary quadratic field form a group of order at most six. Each rational prime power $\ell^e\Vert m$ gives at most $e+1$ choices for its part of an ideal of norm $m$. A split prime distributes its exponent between two conjugate prime ideals, and an inert or ramified prime gives at most one choice. Unique factorization of ideals therefore bounds the circle by

$$
 6\prod_{\ell\ {\rm split},\ \ell^e\Vert m}(e+1)\ \le\ 6\tau(m).
$$

This bound holds for **every** choice of the three anchors. In $P_d$, each squared chord length is less than $d^3$. The three lengths here are $A,B,A+B-2C$, so $m\le d^{12}$. The classical divisor bound gives the stated subpolynomial growth of $M(d)$. The estimate uses only integrality and chord lengths. It leaves the distinctness of the letters available for a sharper bound. [Ideal counting in quadratic fields, Voight §25.2](https://jvoight.github.io/quat/quat-book-v0.9.14.pdf) · [Maximal order of the divisor function](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/)

## Verification

Lean 4.33.1 checks the symbolic twenty-form identity, the twelve- and sixteen-word certificates, the common affine plane and all 120 pairwise squared distances for the sixteen words. It also checks the quotient test used by the enumerator and the injectivity, integrality and norm identity in the chord bound. The exhaustive maxima are computations. The crystallographic argument and the ideal count are written proofs using classical results. [Lean source](DistinctPlanes.lean) · [Project pin](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
