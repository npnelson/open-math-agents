# Rational spheres inside coordinate-permutation orbits

Research note by npnelson, 28 November 2026.

**Theorem.** For every finite cospherical set $W\subset\mathbb Q^d$, there is an affine similarity from its affine span into some $\mathbb R^n$ that sends all points of $W$ to permutations of one word of nonnegative integers. Consequently $W$ is isometric to a subset of a scaled finite coordinate-permutation orbit. Conversely, any configuration similar to a subset of such an orbit is cospherical.

This gives an obstruction to a proposed modification of Pach's small-midpoint construction. Fixing the complete histogram of coordinates puts a set on one sphere and controls every symmetric moment at once. Even an arbitrarily large rational circle pattern fits in a single histogram class, and in every class that has enough copies of a suitable interval of letters. Below is a 480-coordinate certificate for twelve points, along with the proof for arbitrary patterns. The theorem gives no general bound for the word length. [Pach, proof of Theorem 2](https://www.renyi.hu/~pach/publications/midpoint.pdf) · [Why bounded ellipse occupancy matters for Green's construction](SmallDoubling.md)

In the terminology of Euclidean Ramsey theory, the theorem proves that finite rational spherical configurations are **subtransitive**. Leader, Russell and Walters use this term for configurations that embed isometrically in a finite transitive Euclidean set. Their work and Eberhard's give obstructions to such embeddings for general real coordinates. The Ramsey classification also distinguishes the coloring property from the finite-orbit property. The proof here constructs the orbit through equal coordinate multiplicities. [Leader, Russell and Walters](https://arxiv.org/abs/1012.1350) · [Eberhard](https://www.cambridge.org/core/journals/mathematika/article/abs/almost-all-sets-of-d-2-points-on-the-d-1sphere-are-not-subtransitive/155C2FF0CA7E6FA294C4021FD84DC2B4) · [Euclidean Ramsey classification](https://github.com/openai/math/tree/main/preprints/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026)

## Encoding an orbit by polynomials

The center in the affine span of a rational spherical configuration is rational. It is the unique solution there of the rational linear equal-distance equations. Translate by this center and clear denominators so that the distinct points $w_1,\ldots,w_k$ are integral of common norm $R$. A singleton is immediate. We may enlarge the list by all signed coordinate permutations, removing duplicates, since these preserve the radius and rationality.

Seek integral slopes $v$ and polynomials $h_v(t)=\sum_c n_{v,c}t^c$ with nonnegative integer coefficients such that

$$
 \sum_v h_v(t)t^{w_i\cdot v}
 \quad\text{is the same Laurent polynomial for every }i. \tag{1}
$$

For each $v,c$ use $n_{v,c}$ copies of the coordinate function $w\mapsto c+v\cdot w$. Its value at $w_i$ contributes one to the coefficient indexed by that value in (1). Thus (1) says exactly that all output words have the same histogram. Adding one common integer to all coordinates makes the words nonnegative. The slopes in the proof include positive multiples of all $w_i$, each with positive multiplicity.

## A finite choice of slopes

Write $E=\{\alpha\in\mathbb R^k:\sum_i\alpha_i=0\}$. Initially let $v$ range over the ball of radius $R$. For $s\in\mathbb R$ consider

$$
 f_{\alpha,s}(v)=\sum_i\alpha_i e^{s w_i\cdot v}.
$$

For fixed $s\ne0$ these functions, indexed linearly by $\alpha\in E$, form a space of dimension $k-1$. To see injectivity, restrict to a line with the numbers $w_i\cdot u$ distinct and differentiate at zero through order $k-1$. The resulting Vandermonde matrix is invertible. Each $f_{\alpha,s}$ has mean zero on the ball, since rotation invariance makes the integral of each exponential identical. Thus every nonzero combination has both signs in the open ball.

For any basis of $E$, put its $k-1$ evaluations at a point $v$ into a column. Finitely many rational $v$ in the open ball give columns with zero in the interior of their convex hull. Indeed, each unit linear functional is strictly negative on some rational evaluation column. These strict inequalities cover the unit sphere of functionals by open sets, so finitely many columns suffice. Separation now gives the interior assertion. It persists under small changes of the columns, by the same uniform strict inequality on that compact unit sphere. In particular it holds for the chosen columns throughout a neighborhood of the given $s$.

**The limit at $s=0$.** All ordinary difference rows vanish at zero. To keep their limiting directions, filter $E$ by the vanishing of the homogeneous polynomials

$$
 p_{\alpha,j}(v)=\sum_i\alpha_i(w_i\cdot v)^j.
$$

Let $E_j$ consist of the vectors for which all orders less than $j$ vanish identically. Then $E_1=E$ and $E_k=0$ by the same Vandermonde test. For each $1\le j<k$ choose a basis of a complement of $E_{j+1}$ in $E_j$. For these basis vectors use rows $s^{-j}f_{\alpha,s}$, extending them at zero by $p_{\alpha,j}/j!$. Taylor expansion gives continuity there. In each degree the leading polynomials are independent by construction, and distinct homogeneous degrees are independent on the open ball. Every leading polynomial still has zero mean by rotation invariance. The preceding sign and compactness argument therefore supplies finitely many rational columns that work at zero and on both sides of it. For $s\ne0$ these normalized rows have the same row space as the original differences.

**The two tails.** Include all boundary slopes $w_i$ and $-w_i$. For $s\to+\infty$, multiply the exponential columns by $e^{-sR^2}$. The column at $w_i$ tends to the $i$th standard basis vector before taking row differences, since $w_j\cdot w_i<R^2$ for $j\ne i$. Other boundary slopes with no match and all interior slopes tend to zero. For $s\to-\infty$ use $e^{sR^2}$ and the slopes $-w_i$. At either endpoint the difference columns span $\mathbb R^{k-1}$ and have zero in the interior of their convex hull. Indeed the differences of the standard basis columns form a simplex with barycenter zero. The boundary slopes alone thus handle both tails.

Cover the remaining compact set of parameters by finitely many neighborhoods from the interior construction. Take the union of the chosen columns. Adding columns preserves the interior property, including in the normalized limiting systems. Finally multiply every slope by the same positive integer to clear denominators. This rescales the parameter $s$ by a positive constant and preserves coverage of the whole real line.

## Turning pointwise positivity into one exact identity

With these integral slopes let $D(t)$ have rows $t^{w_i\cdot v}-t^{w_k\cdot v}$, $i<k$, and columns indexed by $v$. Its entries are rational Laurent polynomials. For $t=e^s>0$, $t\ne1$, it has full row rank and a kernel vector with all coordinates strictly positive. For the last claim, if zero is interior to the convex hull, give every column a sufficiently small positive weight and cancel their sum by a positive multiple of a convex combination of the columns. The normalized systems at $t=0,1,\infty$ have the same two properties.

Compactify the parameter by $u=t/(1+t)$. For regular $t$ form the orthogonal projection onto the kernel,

$$
 P=I-D^{\mathsf T}(DD^{\mathsf T})^{-1}D.
$$

Its entries are rational functions of $u$ with rational coefficients. They extend continuously to $[0,1]$, including $u=1/2$. In fact the projector is unchanged by invertible row operations. Near each exceptional parameter the row normalizations just constructed give a continuous matrix of full row rank at the limit, so the same projector formula gives the limit. Each apparent pole is removable in the rational functions after cancellation. At every $u$ the range of $P(u)$ therefore contains a strictly positive vector.

Here it is essential to use the same polynomial weights for all $t$. At each $u$ choose a rational vector $r$ with $P(u)r$ strictly positive, using density and the projector property. The same $r$ works nearby. Compactness gives finitely many such vectors, a uniform lower margin $\delta>0$, and $\epsilon>0$ such that one can select $r_y$ from this finite list for each $y\in[0,1]$, with $(P(u)r_y)_v\ge\delta$ whenever $|u-y|<\epsilon$. This follows by the Lebesgue number lemma on the neighborhoods with the strict margin. All these quantities also have a uniform lower bound $-C$. Therefore for $H=(C+\delta)/\epsilon^2$ we have

$$
 (P(u)r_y)_v\ge \delta-H(u-y)^2
$$

for every coordinate and every pair of parameters. Let $q_n(u)$ be the Bernstein polynomial with rational vector coefficients $r_{j/n}$. The Bernstein basis gives the distribution of $j\sim\mathrm{Binomial}(n,u)$. Averaging the preceding estimate yields

$$
 (P(u)q_n(u))_v\ge\delta-Hu(1-u)/n>0
$$

for all $u$ if $n$ is large. This is a rational-function vector in the exact kernel. Multiply it by a common rational-coefficient polynomial denominator positive everywhere on $[0,1]$ (the square of a common denominator without zeros suffices). Its entries are now rational-coefficient polynomials $g_v(u)$ strictly positive on the closed interval.

For a common large degree $h$ all $g_v$ have strictly positive rational coefficients in the Bernstein basis of degree $h$. For completeness, the Bernstein coefficient at $j$ of the monomial $u^a$ is $\binom{j}{a}/\binom{h}{a}$ for $h\ge a$. This follows from the binomial factorial moment. The coefficient differs from $(j/h)^a$ by $O_a(1/h)$ uniformly in $j$, by comparing sampling with and without replacement. Linearity and the positive minima of the finitely many polynomials give the assertion. Hence $(1+t)^h g_v(t/(1+t))$ has strictly positive ordinary coefficients. Clearing a common integer denominator gives the required $h_v$. The row equalities hold as Laurent polynomial identities because they hold for infinitely many positive $t$. This completes (1). [Related polynomial positivity theorem, Powers and Reznick](https://www.math.emory.edu/~vicki/pub/polya2.pdf)

## Recovering the metric

Let $F(w)$ be the resulting word map with linear part $L$. Write $G$ for the finite group of signed coordinate permutations in dimension $d$. Replace the word at $w$ by the concatenation of $F(gw)$ over $g\in G$. Each block has the common histogram because we enlarged $W$ at the beginning. The squared length matrix of the concatenation is $\sum_{g\in G}g^{\mathsf T}L^{\mathsf T}Lg$. Sign flips kill the off-diagonal entries and coordinate permutations equalize the diagonal entries. The resulting scalar is positive since at least one slope is nonzero. This proves the similarity assertion. All permutations of the common word have equal squared norm. Projecting the origin onto the affine span of any subset gives a center in that span.

**Intrinsic characterization.** A finite Euclidean configuration is similar to a subset of the permutations of an integer word if and only if it is cospherical and its squared pairwise distances are rational up to a common scale. Necessity of the arithmetic condition follows because integer words have integer squared distances. After rescaling, its Gram matrix relative to a basepoint is rational by polarization. A rational positive definite principal Gram matrix of full rank has a rational $LDL^{\mathsf T}$ factorization. Each positive rational pivot is a sum of four rational squares by Lagrange's four-square theorem, applied to the numerator times denominator. This realizes a basis with rational coordinates in a possibly larger Euclidean space. The remaining points have rational basis coefficients by their Gram pairings. The theorem applies to this realization.

## The implication for histogram cuts

For a fixed rational circle pattern, normalize the common integer word so all its letters lie in $\{0,\ldots,b\}$. Let $h$ be its largest letter multiplicity. Every full histogram class that has at least $h$ copies of each letter in an integer progression $a,a+r,\ldots,a+br$ with $r\ne0$ contains a similar copy of the pattern. Replace each letter $z$ by $a+rz$ and append the same unused letters to all words. Neither operation changes the equality of the histograms. A planar projection of rank two on the pattern's plane sends it to an ellipse.

For example take the words with exactly $m$ copies of each integer from $0$ to $m-1$, of length $D=m^2$. This entire class lies on a sphere. Its size $N=D!/(m!)^m$ is at least $m^D/(D+1)^m$, since the balanced class is largest among at most $(D+1)^m$ histograms. Its sumset has at most $(2m)^D=N^{1+o(1)}$ points. A generic planar projection preserves its size and creates no collinear triple. Yet for each fixed $k$ and all sufficiently large $m$ it contains a projected ellipse with at least $k$ points. Indeed one can choose $k$ distinct rational points on the unit circle using the rational parametrization. This excludes these balanced classes as seeds even for the subpower-doubling form of Green's construction. Classes with too few repetitions or subsequent correlated deletions remain possible.

## A twelve-point certificate

For the integer points $w$ on $x^2+y^2=25$, signed coordinate symmetries leave two types represented by $(5,0)$ and $(3,4)$. Take the four axial slopes $(\pm1,0),(0,\pm1)$ and the four diagonal slopes $(\pm1,\pm1)$. For each type of slope form the difference $D_A(t)$ or $D_B(t)$ between its two sums of $t^{w\cdot v}$. Use the coefficients of $-D_B/(1-t)^4$ as offset multiplicities for every axial slope and those of $D_A/(1-t)^4$ for every diagonal slope. The table lists the coefficients of the two Laurent polynomial quotients.

| Slopes | First exponent | Coefficients in increasing order |
| --- | ---: | --- |
| Axial | $-7$ | $1,4,8,12,15,16,15,12,8,4,1$ |
| Diagonal | $-5$ | $1,3,5,6,5,3,1$ |

The two contributions to the discrepancy cancel identically. Adding 12 to all offsets gives 480-letter words in the alphabet $0$ through $20$ with maximum multiplicity $34$. The Gram matrix of the slopes is $288I_2$. The exact computation verifies all twelve histograms and all 66 squared distances. In particular, the balanced class contains this pattern for every $m\ge34$. As a control, the second difference of the squared norm at three equally spaced collinear inputs is positive along any affine word map that varies on their line. Such a triple cannot have a common histogram. [Reproducible certificate](check_permutation_circles.py) · [Supporting Lean declarations](PermutationCircles.lean)

## What happens when every letter is distinct?

The padding argument uses repeated letters. As a finite check, take all permutations of the consecutive integers from $0$ to $d-1$. For $d=3,4,5,6$ the largest coplanar subsets have sizes $6,8,8,8$, respectively. To enumerate them, fix the identity word by symmetry and subtract it from every other word. Drop the last coordinate using the zero-sum relation. Each pair of difference vectors has a nonzero exterior product because the common sphere has no three collinear points. Normalize its integer coordinates by their gcd and a common sign. The resulting vector identifies the plane through the identity word uniquely. A plane with $k$ words contributes exactly $\binom{k-1}{2}$ pairs, giving the maximum by exact counting. For $d=4$ an eight-point example comes from $(x,y,-x,-y)$ with $\{|x|,|y|\}=\{1,3\}$, followed by the letter change $z\mapsto(z+3)/2$. The finite calculation leaves open whether the maxima stay bounded with $d$. [Run the enumeration with `--distinct`](check_permutation_circles.py)

## Verification

Lean 4.33.1 checks the simultaneous rational-polynomial Bernstein selector, the passage from polynomial multiplicities to permutations, padding, and the planar metric identity. It also checks the complete twelve-point certificate directly on lists of integers, including the common permutation orbit and every pairwise squared distance. All nine declarations pass the axiom audit using only standard Lean axioms. The finite slope selection, projector extension and coefficient positivity steps for arbitrary rational spheres are proved in this note and remain to be formalized. [Lean declarations](PermutationCircles.lean) · [Pinned project environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
