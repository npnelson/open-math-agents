# Keeping the missing correlations by a cubic lift

The [whole-row test](RowPencil.md) suffices if one can use only the first four coefficient directions to resolve their identity, and the orthogonal directions separately. This restriction can fail. We give an exact alternative for an individual state, including all ranks relevant to the $3\otimes4$ PPT problem.

**Result.** At ordinary rank six, for a suitable fixed row and a generic assigned four-vector in that row, every Schmidt-rank-at-most-two lift in the range is obtained by solving **one homogeneous cubic or a lower-degree equation** followed by linear solves. There are one, two or three solutions counting roots with multiplicity. After taking the closure, this parametrizes all required rays. At rank $r>6$ the same holds with $r-6$ additional free complex coordinates. Section 3 gives the exact inequality for a Schmidt-number bound. The [new cost bounds](ScalarCost.md) prove the singular extension of (4) and reduce ordinary rank six to a scalar cost with variable row. The full PPT implication is open.

## 1. Choosing a row and two coefficients

Let $R=FF^*\succeq0$ have rank $r\ge6$, with $F$ injective and no product in $\ker R$. All nonzero row combinations of $F$ are surjections to $\mathbb C^4$, since a nonzero left annihilator of one would give a product in $\ker R$. Here a row combination acts on the three block rows, each of size $4\times r$. For a PPT input with a product in the kernel, the [product-kernel argument](TenPlanes.md) already gives the desired Schmidt-number bound.

There are two row directions for which the stacked map has rank at least six. To see this, choose any first row and restrict the other two to its kernel of dimension $r-4$. These restrictions together are injective. If every combination had rank at most one, their two image lines must coincide. Indeed both maps must be nonzero and their defining linear functionals independent by injectivity on a space of dimension at least two. Independent image lines would give a combination of rank two. Thus $r=6$, and inside $U=\operatorname{ran}F$ the matrices annihilated by the first row functional $a$ form exactly $(\ker a)\otimes b_a$ for some column line $b_a$.

If no two rows worked, this description would hold for every $a$. The spaces for independent $a,a'$ would intersect nontrivially, by stacked rank at most five. Hence $b_a=b_{a'}$ as lines. Now $U$ contains $\mathbb C^3\otimes b$ for one fixed column line. On the three-dimensional quotient by this space, every nonzero row combination would map onto $\mathbb C^4/\mathbb C b$, thus be invertible. This is impossible since the determinant of a pencil of two such maps is a binary cubic with a projective zero.

Choose the first row accordingly. Change column coordinates by its whitening filter and change coefficient coordinates unitarily. The first block row becomes $[I_4\ 0]$. Pick two orthonormal directions in its kernel whose images are independent under some combination of the other rows. Complete to an orthonormal coefficient basis. In these coordinates the three rows of the vector with coefficients $(v,h,u)$ are four-vectors
$$
 v,\qquad Bv+Ph+Lu,\qquad Cv+Qh+Mu, \tag{1}
$$
where $h\in\mathbb C^2$, $u\in\mathbb C^{r-6}$. At $r=6$ omit $u$. The local filters preserve Schmidt ranks and the coefficient identity remains the target covariance. The choice ensures $Z(s,t)=sP+tQ$ has rank two somewhere.

## 2. Exact solution over generic data

For fixed $v,u$ write
$$
 b(s,t)=(sB+tC)v+(sL+tM)u,\qquad
 D(s,t)=\det[\,v,\ Z_1(s,t),\ Z_2(s,t),\ b(s,t)\,],
$$
where $Z_1,Z_2$ are the two columns of $Z$. If $v\ne0$, (1) is rank at most two exactly when
$$
 \lambda v+Z(s,t)h=-b(s,t) \tag{2}
$$
for some $[s:t]\in\mathbb{CP}^1$ and some $\lambda$. Use the same representative of $[s:t]$ on both sides.

Take the homogeneous greatest common divisor $g$ of the nonzero two-by-two minors of $Z$. Its degree is zero, one or two. It divides the cubic $D$ by expansion. Use
$$
 p_{v,u}=D/g,\qquad d=3-\deg g.
$$

**Coverage.** Outside a proper algebraic exceptional set of the free data $(v,u)$, the polynomial is nonzero and homogeneous of degree $d$. Every projective root makes $[v,Z_1,Z_2]$ have rank three. Thus (2) has a unique solution per root, computable by any nonsingular three-row minor. Repeated roots require only one solve at that projective point. Different roots may be counted without assuming the resulting coefficient rays distinct.

Here are the details ensuring that division by $g$ loses no generic lifts.

1. The bivector $W=(Z_1\wedge Z_2)/g$ is nonzero everywhere on the projective line by the common-factor removal. It determines a two-plane $E_{s,t}$ even at zeros of $g$, by continuity of the Grassmannian in its exterior coordinates. Away from the zeros this is the image of $Z$. At a zero it still contains the image of $Z$ since $Z_i\wedge W=0$ identically. The union of these planes has affine dimension at most three, being parametrized by the line and two coefficients in a plane. It lies in a proper closed algebraic subset of $\mathbb C^4$. Exclude that subset for $v$.
2. At any fixed projective direction, the value of $p_{v,u}$ is the coefficient of the four-form $v\wedge W\wedge b(s,t)$ in the chosen volume coordinates. It cannot vanish identically in $v,u$. Otherwise, writing $\pi$ for the projection to the two-dimensional quotient by $E_{s,t}$, one has $\pi v\wedge\pi b(s,t)=0$ identically. Varying $u$ gives $\pi(sL+tM)=0$. Varying $v$ by vectors in $E_{s,t}$ shows that $sB+tC$ induces a map of the quotient, and this map preserves every line, hence is a scalar $\mu$. The nonzero row combination with coefficients $(-\mu,s,t)$ in (1) would then take values in $E_{s,t}$, contradicting surjectivity.
3. Apply step 2 at the finitely many zeros of $g$ and at one more fixed point. Excluding the corresponding proper algebraic zero sets gives $p_{v,u}\not\equiv0$ with no roots at zeros of $g$. At such a zero of $g$, equation (2) itself would imply $b(s,t)\in\operatorname{span}(v,E_{s,t})$, already excluded. At all other points the determinant is precisely the consistency test by step 1. The fundamental theorem of algebra gives $d$ projective roots with multiplicity.

**Exceptional data do not require an extra sign test.** The incidence of a projective row relation and a nonzero projective coefficient vector it annihilates is a projective bundle over $\mathbb{CP}^2$ with fibers $\mathbb{CP}^{r-5}$, by constant row rank four. It is a connected complex manifold, and its image consists of all the rank-at-most-two coefficient rays. The preimage of the good data above is nonempty by coverage. It is dense since the excluded homogeneous polynomial conditions are proper and cannot vanish on an open set of this connected manifold. Hence the computed lifts are dense among the required rays. This justifies testing continuous **nonstrict** inequalities by their values on the generic data. It does not replace exact decompositions by finite samples of directions.

## 3. A scalar cost test with at most sixteen terms at a time

Put $w=(h,u)\in\mathbb C^{r-4}$. For any positive definite $(r-4)$-square matrix $A$ and any $(r-4)\times4$ matrix $T$, define
$$
 c_{A,T}(v,u)=\min_{\text{roots of }p_{v,u}}
             (w-Tv)^*A(w-Tv), \tag{3}
$$
where $h$ is the solution of (2). At rank six this is a minimum of at most three numbers for a generic four-vector $v$.

**Exact criterion.** The Schmidt number of $R$ is at most two if and only if for every $A,T$ as above
$$
 \inf_{\substack{1\le n\le16,\ (v_j,u_j)\ \mathrm{generic}\\
             \sum_j v_jv_j^*=I_4}}
      \ \sum_{j=1}^n c_{A,T}(v_j,u_j)
 \ \le\ \operatorname{tr} A+\operatorname{tr}(T^*AT). \tag{4}
$$
Here generic means satisfying the explicit exclusions in Section 2. Different tests may use different frames. The bound of sixteen controls each scalar optimization and need not bound the size of an ensemble for $R$.

**Necessity.** A decomposition of $R$ lifts to coefficient vectors $(v_j,w_j)$ resolving $I_r$ because the factor is injective and all terms lie in its range. Consequently
$$
 \sum_j (w_j-Tv_j)^*A(w_j-Tv_j)
 =\operatorname{tr} A+\operatorname{tr}(T^*AT)
$$
by the two diagonal blocks and the vanishing cross block. Remove terms with $v_j=0$ if desired since costs are nonnegative. Two details are needed to justify the infimum.

* Generic lifts suffice. Approximate the finite ensemble by generic lifts by Section 2, choosing scales and phases to approximate actual coefficient vectors. For $0<\delta<1$, start by scaling the ensemble by $\sqrt{1-\delta}$ and make the approximation error $o(\delta)$. The deficit in the four-dimensional covariance is then $\delta(I_4+o(1))$. To fill it, fix finitely many generic lifts whose first projectors span the Hermitian space and give the identity with positive weights. Such a set exists by perturbing the coordinate vectors and their pairwise sums and differences with phases $1,i$. The unperturbed list spans, and equal positive weights after common rescaling give the identity by cancellation. A linear right inverse preserves positivity of the weights for small perturbations of this list and the target. Generic data are dense and have lifts. The fixed list now fills the deficit at cost $O(\delta)$ by scaling. The excluded conditions are homogeneous, so nonzero scaling preserves admissibility. Taking the least cost per root can only help.
* If more than sixteen terms remain, use a nontrivial real linear dependence among $v_jv_j^*$. Vary their weights in a direction of nonincreasing cost until one vanishes. A finite endpoint exists since the traces are positive and the dependence has both signs. Repeat. Squared scales multiply both projectors and costs by the same weight. Letting $\delta$ tend to zero proves (4).

**Sufficiency.** If there is no decomposition, the identity lies outside the closed convex cone generated by the admissible coefficient projectors. Closedness follows from compactness on unit coefficient vectors. Strict separation and addition of a sufficiently small positive multiple of $I_r$ give a Hermitian form strictly positive on all nonzero admissible coefficients with strictly negative trace. Its block on $v=0$ is positive definite because all such vectors are supported on two rows after applying the factor. Complete the square to write it as
$$
 (w-Tv)^*A(w-Tv)-v^*Hv,\qquad A\succ0,\quad H=H^* .
$$
Negative trace says $\operatorname{tr} H>\operatorname{tr} A+\operatorname{tr}(T^*AT)$. Every lift therefore has cost at least $v^*Hv$. Summing over any frame in (4) gives at least $\operatorname{tr}H$, a contradiction.

The displacement $T$ is important. It tests the cross terms between the four pivot coefficients and their complement. Bounding just the minimum average size of $w$ at $T=0$ would discard these terms.

## 4. Degree checks and the remaining problem

All three reduced degrees occur under PPT at ordinary rank six. Start with the factor space $F_0=32N$ for $(Na)_{ij}=a_{i+j}$ with indices starting at zero. For $F_1$ add one at matrix entry $(4,4)$. For $F_2$ further add one at $(5,5)$ and $(6,0)$ and two at $(7,1)$. Take
$$
 R_i=F_i\operatorname{diag}(10,2,1,1,2,10)F_i^*.
$$
These factors have rank six, already seen from the outside rows. The [exact checker](verify_boundary.py) verifies positive definite partial transpose, hence also the product-free kernel condition. Take the first row as pivot. To check the degree one can use the displayed unweighted factors before whitening. The positive diagonal weights rescale coefficient coordinates and a common column filter just multiplies the four-column determinant by a nonzero constant. An invertible column filter preserves the common factor of the minors up to scale by the invertibility of its exterior square.

For the first four input coefficients $(1,3,-1,2)$, the common factors are respectively proportional to $t^2,t,1$. The reduced polynomials have one, two and three distinct projective roots respectively, all in the chart $t=1$. For each example a single invertible minor solves all lifts in that chart, as certified by a gcd and reduction of the remaining equation modulo the polynomial. Run `python -B verify_boundary.py` with SymPy and python-flint.

The parameterization is algebraic and the criterion is convex duality. Neither uses PPT beyond selecting the ranks and the kernel hypothesis. The unresolved task is to use positivity of the partial transpose to bound (4) for all $A,T$, or to produce a PPT input violating it. The degree examples and the finite size of each individual frame do not settle that inequality. These are written arguments with exact example checks, without independent review or Lean verification.
