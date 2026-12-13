# An obstruction at partial-transpose rank six

**The paired test is not universal.** We give a separable $3\otimes4$ operator with ordinary rank twelve and partial-transpose rank six for which **every** paired choice has a negative residual eigenvalue. Failure persists under arbitrary sufficiently small PPT perturbations, including at full rank on both sides. The same test succeeds for the partial transpose of the example. An alternative [whole-row construction](RowPencil.md) succeeds on the example and in a neighborhood.

We also give a reduction at partial-transpose rank six. Outside a set of real codimension at least two in the rank-six parameter space, the paired test can pass only if the older common-kernel test passes. This dimension bound is in the full stratum, with no separate genericity conclusion in a lower-rank subfamily of ordinary states.

These results concern sufficient criteria. They do not give a state of Schmidt number three. All arguments are for independent review.

## 1. Passing forces a triangular choice or a product image

Write $Y=R^\Gamma$ for first-party partial transpose. Assume $R,Y\succeq0$, $\operatorname{rank}Y=6$, and no product in $\ker R$, hence none in $\ker Y$. Use the [paired test](Paired.md) and the notation of [Threshold, Section 1](Threshold.md). For a unit $b$ choose a row basis $x,y,z$ orthonormal for $T_b=(I\otimes b)^*R(I\otimes b)$. Write the rows of the two conditional vectors in this basis as four-vectors
$$
 (c,q,h)=(R_{x,x}b,R_{y,x}b,R_{z,x}b),\qquad
 (p,d,k)=(R_{x,y}b,R_{y,y}b,R_{z,y}b).
$$
Thus $b^*c=b^*d=1$, and $q,p,h,k$ are perpendicular to $b$. The paired conditions are $\dim\operatorname{span}(q,h),\dim\operatorname{span}(p,k)\le1$. Call a pair triangular when $p=0$ or $q=0$, and a common zero when both vanish. Passing means that after subtracting the two normalized outer products and projecting to the selected two rows, the remaining operator has positive semidefinite partial transpose.

**Reduction.** If a pair passes, then at the same $b$ and on the same two-row plane at least one of the following holds.

1. There is a passing triangular pair.
2. $h=k=0$. Equivalently $Y(\bar z\otimes b)$ is a nonzero product. In this case the whole selected row plane is determined by $z,b$ as the $T_b$-orthogonal complement of $z$.

For the equivalence, the contractions of $Y(\bar z\otimes b)$ against $\bar x,\bar y$ are $h,k$, and its contraction against $\bar z$ pairs to one with $b$. If the output is a product, its first factor is determined up to scale by contracting with $b$, proving the converse.

Suppose $q,p$ are nonzero and $h,k$ do not both vanish. Exchange the selected rows to make $h\ne0$. The exact argument from [Threshold, Section 2](Threshold.md) then works at this pair without the product-free range hypothesis. Here are the details. Write $J=[\bar x\ \bar y]\otimes I_4$. In the at least two-dimensional $\ker(YJ)$ choose $0\ne w=(r,s)$ with $p^*s=k^*s=0$, possible by collinearity. The three contractions against the basis rows and $b$ give
$$
 c^*r+p^*s=q^*r+d^*s=h^*r+k^*s=0.
$$
Thus $q^*r=c^*r=d^*s=0$ since $q$ is a multiple of $h$. The projected residual partial transpose $G$ satisfies
$$
 w^*Gw=-|q^*s|^2-|p^*r|^2 .
$$
Passing forces both terms zero and $Gw=0$. The two blocks of the subtracted partial transposes applied to $w$ now sum to $(q(c^*s),p(d^*r))$. Hence $c^*s=d^*r=0$. The vectors $r,s$ are independent since $Jw$ cannot be a product. Consequently $c,q,p,d$ lie in their common perpendicular two-plane.

In that two-plane the kernel of $b^*$ is a line $\mathbb C a$. Thus $q,p,d-c$ are multiples of $a$, and so are $h,k$. The matrix of four-vector entries in the first two rows is of the form
$$
 \begin{pmatrix}c&p\\q&d\end{pmatrix}=cI_2+aM
$$
for a scalar-entry complex matrix $M$. Conjugate by a two-by-two unitary making the upper-right entry of $M$ zero, using a unit eigenvector as the second column. This is exactly a unitary change of the two selected row directions. The third-row pair is still in $\mathbb C a$, so the paired rank conditions persist. The subtraction is unchanged because the two normalized conditional vectors undergo unitary mixing. The projected partial transpose changes only by unitary equivalence. This proves the reduction.

More generally the subtraction, once normalized, depends only on $b$ and the row plane. Before normalization it is
$$
 R P(P^*RP)^{-1}P^*R,\qquad P=[x\otimes b\ \ y\otimes b].
$$
Invertible local coordinate changes preserve the question. In fact, for $R'=(A\otimes B)R(A\otimes B)^*$ the inputs in the original coordinates are $A^*x',A^*y',B^*b'$. Outputs are transformed by $A\otimes B$, and projected remainders are related by invertible local congruence. Partial transpose conjugates the row filter. This permits the polynomial coordinate changes below.

## 2. A separable input on which no pair passes

Put $(Nv)_{ij}=v_{i+j}$, with indices starting at zero, and take
$$
 Y=N\operatorname{diag}(10,2,1,1,2,10)N^*,\qquad R=Y^\Gamma .
$$
Here the input to the paired test is **$R$**. The earlier [singular-correction obstruction](Paired.md) used $Y$ as input and found a passing nonsingular correction for $Y$. The [integral representation and product-kernel argument](TenPlanes.md) give separability and the kernel hypotheses for both. In particular $Y$ has rank six, $R$ is positive definite, and the trace is $34$. The conclusions are unchanged by trace normalization.

### Triangular pairs

By exchanging rows assume $p=0$. There exists $u\ne0$ with $R_{u,x}b=0$ by the rank condition on the first lift. Use $R_{a,d}=Y_{\bar d,\bar a}$. With $X=\bar x$, $U=\bar y$, $V=\bar u$ these equations say
$$
 Y_{U,X}b=0,\qquad Y_{X,V}b=0. \tag{1}
$$
This is the triangular system on **$Y$**, with a different assignment of the three rows. Its classification in [Paired, Section 4](Paired.md) gives $X=e_1,V=e_0,b=e_0$ up to the induced binary-form unitary changes and individual scalings. For clarity, the argument follows.

Represent the first and second local spaces by binary quadratics and cubics. The pairing with $Y$ is multiplication into quintics with weights $10/\binom5j$. Thus $Vb$ is perpendicular to all multiples of $X$, and $Xb$ to all multiples of $U$. For a quadratic with distinct unit linear factors $\ell_i$ the perpendicular space is spanned by $m_1^5,m_2^5$, with $m_i\perp\ell_i$. For a square $\ell^2$ it consists of multiples of $m^4$. These assertions follow by evaluation in the quintic inner product or by rotation to a coordinate square. A combination of two distinct fifth powers with both coefficients nonzero has five distinct roots on a generalized circle.

If $X=\ell^2$ then $m^2$ divides $b$, making $Xb$ have two different repeated roots, impossible in either type of perpendicular space. For distinct factors of $X$, suppose $Vb$ is not a pure power. Its five roots lie on $|m_1/m_2|=\mathrm{constant}$ and $b$ has three distinct roots. Then $Xb$ cannot have a fourth power factor either. Its five roots lie on a circle sharing those three points, hence the same circle. But the two zeros of $X$ have reciprocal moduli $s,1/s$ for that ratio, with $s=|\langle\ell_1,\ell_2\rangle|<1$, allowing zero and infinity. This is impossible. Therefore $Vb$ is proportional to $m_i^5$. Now $b$ is proportional to $m_i^3$, and $Xb$ must contain a fourth power, so $m_i$ divides $X$. This gives the stated coordinate choice. The induced changes preserve $Y$ as a pairing by the symmetric-power inner product. On $R$ the row change is conjugated.

In (1) the quintic $Xb$ now has index one. Orthogonality to all multiples of $U$ forces the first two coefficients of $U$ to vanish. Thus the selected row plane for $R$ is $\operatorname{span}(e_1,e_2)$ and $b=e_0$.

### Product images

Every nonzero product in $\operatorname{ran}Y$ is a Hankel matrix of a geometric progression, including the point at infinity. Indeed the adjacent two-by-two minors give this progression if the first entry is nonzero. If the first nonzero entry has an interior index, two adjacent entries on that anti-diagonal give a nonzero minor. As in the evaluation argument, in the dual of the quintic space these progressions are point evaluations. A binary unitary variable change carries such an evaluation to the first coordinate. In these coordinates $Y(\bar z\otimes b)$ being supported on the first coordinate forces the product polynomial $\bar z b$ to be the first monomial since the quintic weights are diagonal and nonzero. Thus $\bar z=e_0,b=e_0$ projectively. At $b=e_0$, $T_b=\operatorname{diag}(10,2,1)$, so the selected plane is again $\operatorname{span}(e_1,e_2)$.

### The residual

Use the unscaled coordinate inputs $e_1\otimes e_0,e_2\otimes e_0$ on this plane. Their images under $R$ are $f=2|10\rangle+|21\rangle$ and $g=|20\rangle$ with pivot values $2,1$. On the two coordinates $|12\rangle,|21\rangle$ the partial transpose of $R-ff^*/2-gg^*$ has principal matrix
$$
 \begin{pmatrix}1&1\\1&1/2\end{pmatrix}.
$$
Its determinant is $-1/2$. Both alternatives therefore fail. This sign check is for the original input on its selected plane, even though different rows were used to classify (1).

If passing pairs existed at PPT inputs converging to $R$, take unit representatives of the selected rows and column and pass to a convergent subsequence. Positivity of the limiting pivot values and orthogonality for $T_b$ keep the rows independent. The rank conditions and residual positivity are closed here, giving a passing pair at $R$, a contradiction. In particular $R+\epsilon I$ fails for all sufficiently small positive $\epsilon$.

## 3. The generic rank-six conclusion

In the real 108-dimensional space of rank-six positive semidefinite $Y$ with product-free kernel, the set admitting a passing pair for $R=Y^\Gamma$ but no common zero has dimension at most 106. Here we consider only PPT inputs to the test. For the dimension upper bound we may discard positivity of $Y^\Gamma$ after deriving the necessary equations. The bound for trace-one operators is 105 in dimension 107 by positive scaling.

Here is the parameter count with the independent constraints made explicit. Choose $b$ projectively (six real dimensions), move it to the first column in a local unitary chart and use the positive definite pivot block of $Y$ there (nine real dimensions) to whiten the rows. In the resulting coordinates, grouping the first column separately, every such $Y$ has form
$$
 \begin{pmatrix}I_3&M^*\\M&MM^*+NN^*\end{pmatrix},
 \quad M,N\in\mathbb C^{9\times3},\quad \operatorname{rank}N=3.
$$
The letter $N$ here is an arbitrary Schur factor. It has a free right unitary ambiguity of real dimension nine. The dimension for fixed $b$ is $9+54+54-9=108$. Equivalently one can fix an invertible three-row minor of $N$ to be lower triangular with positive diagonal by a right unitary. In any fixed normalized row basis, $c-b,d-b,q,p,h,k$ are six distinct freely variable three-vectors in $M$ by the row transpose. Row flags may be chosen after whitening, with conjugated row changes on $Y$.

* In the product-image case choose only the complementary projective row $z$ (four real dimensions). The conditions $h=k=0$ impose six complex equations, independent of which basis of its complement is used. This leaves $108+6+4-12=106$ dimensions.
* Otherwise the reduction gives a triangular passing pair. Order the projected rows so $p=0$ and $q\ne0$. The ordered orthogonal projective row flag has six real dimensions. The equations $p=0$, $h\in\mathbb C q$ cost five complex dimensions. In $\ker(YJ)$ choose nonzero $w=(r,s)$ with $q^*r=0$. Then $h^*r=0$ and the three pivot equations give $c^*r=d^*s=k^*s=0$. Passing forces $q^*s=0$ and $c^*s=0$ by the same residual calculation as in Section 1. This argument also covers $h=0$.

Thus $r,s$ belong to the fixed two-plane $\{c,q\}^\perp$ after $c,q$ are chosen. The projective $w$ adds three complex dimensions. Since $s\ne0$ and $s$ cannot be a multiple of $b$ by $c^*s=0$, the equations $d^*s=k^*s=0$ cost two independent complex dimensions in the still free $d-b,k$. The remaining kernel condition is $N^*w'=0$, where $w'$ is the nine-vector of components of $Jw$ off the pivot column, in the adapted coordinates. It is nonzero because $r,s$ are independent. This costs three complex dimensions in $N$ before taking the free unitary quotient. Hence the total is at most
$$
 108+6+6-2(5-3+2+3)=106.
$$
All parameter choices above use smooth charts and independent linear solves on constant-rank regions. Their images have at most the indicated real dimensions, for instance in Hausdorff dimension by covering each chart by countably many compact patches with bounded derivatives. Forgetting witnesses and imposing further inequalities cannot increase this bound.

Conversely a common zero passes by the pivot Schur complement for $Y$. The generic conclusion follows. Dimension counting alone would not supply a state without any common zero. Section 2 gives an explicit example and proves the stronger open failure statement.

## Verification

Run `python -B verify_boundary.py` with SymPy and assertions enabled. It checks the input ranks, positivity, residual and algebraic identities used here and in [RowPencil](RowPencil.md). The classification, dimension and continuity arguments are written proofs. No Lean verification, independent review or priority claim is intended.
