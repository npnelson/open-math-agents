# How a certificate could require three or four vectors

This is a reduction for **arbitrary** subspaces of the dimensions in the $(6,10)$ kernel test. No symmetry, reality or PPT hypothesis enters the component obstruction. It gives a way to look for failures of the two-vector claim. It does not by itself show that the required disconnected sets are impossible for PPT supports.

## Statement

Take a six-plane $U$ in $\mathbb C^3\otimes\mathbb C^4$ and a frame $J$ of a two-plane in the same space. Let $Y$ be the set of rays of nonzero vectors $v\in U$ of Schmidt rank at most two. Write $V$ for the reshaping of $v$. Transpose the first party and use
$$
 B(v)=J^*(vv^*)^\Gamma J,\qquad H_T=(JTJ^*)^\Gamma,\qquad
 h_T(v)=\operatorname{tr}(TB(v))=v^*H_T v .
$$
Write $h_t$ for $h_{tt^*}$ when $t$ is a column. Use unit representatives of the rays.

Let $m$ be the smallest number of tests $B(v_i)$ with a positive weighted sum that is negative semidefinite. Set $m=\infty$ if none exists. The [kernel witness reduction](KernelWitness.md) gives $m\in\{1,2,3,4,\infty\}$. The value $\infty$ means that some $T\succ0$ satisfies $h_T>0$ on all of $Y$. At a PPT state $R$ of ranks $(6,10)$ the intended choices are $U=\operatorname{ran}R$, $\operatorname{ran}J=\ker R^\Gamma$. Finite $m$ excludes a strict kernel witness there. It does not specify an ensemble for $R$.

For $x\in\mathbb{CP}^2$ let $U_x$ consist of the vectors in $U$ satisfying $x^TV=0$. Define two subsets of the **row directions** $\mathbb{CP}^2$.
$$
\begin{aligned}
 C_3(t,s;\epsilon)&=\{x:\exists\, v\in U_x,\ \|v\|=1,\ h_t(v)\le\epsilon,\ h_s(v)\le\epsilon\},\\
 C_4(T;\epsilon)&=\{x:\exists\, v\in U_x,\ \|v\|=1,\ h_T(v)\le\epsilon\}.
\end{aligned}
$$
The two inequalities defining $C_3$ must hold on the **same** vector.

**Component obstruction.**

- If $m=3$, there is a basis $(t,s)$ of $\mathbb C^2$ for which $C_3(t,s;0)$ has at least three connected components.
- If $m=4$, there is a $T\succ0$ for which $C_4(T;0)$ has at least four connected components. The restriction of $H_T$ to $U$ has at most **three** nonpositive eigenvalues, counting zero.
- In both statements the indicated component lower bound persists for all sufficiently small $\epsilon>0$. The row directions of the chosen contacts of a minimal certificate lie in different components. We also obtain specific triangle and tetrahedron conditions on that certificate below.

Thus, assuming an exclusion exists, to prove two vectors sufficient it would suffice to bound these component counts by two and three respectively, for every indicated choice of parameters. The case $m=\infty$ must be addressed separately. Proving either bound for only a finite sample of parameters would leave a gap.

## 1. Move to a boundary certificate

We use the following elementary connectedness fact several times. A continuous surjection from a compact space to a connected Hausdorff space with connected fibers has connected domain. A disconnection would give two disjoint nonempty compact images covering the target. The same reasoning applies over each closed connected subset of the target.

The incidence of $x$ and rays in $U_x$ is compact. Over each $x$ the fiber is a nonempty projective space since there are only four row equations on a six-plane. The incidence is connected, so its image $Y$ is connected.

Suppose $m=3$ or $4$. Fix the last $m-1$ rays of a minimal certificate. The set of first rays in $Y$ for which a certificate is possible is nonempty and closed by compactness of the probability simplex of coefficients. It is proper because repeating the second ray would contradict minimality. Choose a relative boundary point. At that point all coefficients of a certificate are positive, and no choice of coefficients gives a negative **definite** sum, since strictness would persist on a neighborhood.

Write $B_i=B(v_i)$ for these boundary tests and $C=\sum_i p_i B_i\preceq0$ with $p_i>0$ summing to one. Separating their convex hull from the open negative definite cone gives a nonzero $T\succeq0$ with $\operatorname{tr}(T B_i)\ge0$. Indeed boundedness above on the negative definite cone forces the separating functional to be positive semidefinite and the supremum there is zero. Since $\operatorname{tr}(TC)\le0$, all these pairings vanish.

If $T$ has rank one we use Section 2. If $T$ is positive definite then $C=0$. In this latter case with $m=3$ the $B_i$ span at most two real dimensions. Their orthogonal complement in the Hermitian two-by-two matrices contains $T$ and a nonzero traceless direction. Move from $T$ along that direction to the first singularity. The trace stays positive, giving a rank-one annihilator. This step includes the zero-sum case.

## 2. Three contacts and a complex triangle

Let $T=tt^*$ be a rank-one annihilator. Complete $t$ to a basis with $s$. In this basis the tests by congruence have the form
$$
 \begin{pmatrix}0&b_i\\\bar b_i&d_i\end{pmatrix},\qquad
 b_i=t^* B_i s,\qquad d_i=s^* B_i s.
$$
The weights satisfy $\sum p_i b_i=0$ and $\sum p_i d_i\le0$. If the real columns $(1,\operatorname{Re} b_i,\operatorname{Im} b_i)$ are dependent, move the weights along a dependence in the sign that does not increase the last sum, stopping at the first zero weight. This preserves nonpositivity, contrary to minimality. Thus $m=3$, and the $b_i$ are vertices of a nondegenerate triangle enclosing zero in its interior.

We can arrange **each** $d_i\le0$. Write $d_i=d_0+L(b_i)$ by real affine interpolation on this triangle. Necessarily $d_0=\sum p_i d_i\le0$. Replacing $s$ by $s+\alpha t$ preserves the $b_i$ and adds $2\operatorname{Re}(\bar\alpha b_i)$ to each $d_i$. Choose $\alpha$ to cancel $L$. From here on $s$ denotes the adjusted vector.

Consider the closed subset of $Y$ where both $h_t$ and $h_s$ are nonpositive. The continuous map $v\mapsto b(v)=t^*B(v)s$ misses zero there. Two values cannot point in opposite directions, because a positive combination would cancel the off-diagonal and leave both diagonals nonpositive. Both assertions use $m>2$.

The three contacts lie in different connected components. For example, retain $b_2,b_3$ and let $b_1$ vary on its component. Initially it lies inside the cone generated by $-b_2,-b_3$. It cannot reach the boundary rays or zero by the preceding paragraph. So it cannot reach $b_2$ or $b_3$. Apply this to each contact.

## 3. Four contacts and a real tetrahedron

If $m=4$, Section 2 rules out rank one. We have $T\succ0$, $C=0$. Set $A(v)=T^{1/2}B(v)T^{1/2}$ and
$$
 a(v)=A(v)-\tfrac12\operatorname{tr}(A(v))I_2 .
$$
The traceless Hermitian matrices form a real three-space. The $A(v_i)=a(v_i)$ are affinely independent there. Otherwise move the weights along an affine dependence to remove a point while preserving zero. They form a tetrahedron with zero in its interior. Every triple is linearly independent because the unique linear dependence up to scaling has all four coefficients positive.

On the subset of $Y$ with $h_T\le0$ there cannot be any positive combination of at most three values of $a$ equal to zero. The corresponding sum of $A$ would be a scalar matrix with nonpositive trace. Hold the last three contacts fixed. The first value is in the interior of the cone generated by the negatives of the last three. It cannot reach the boundary, since this would give such a combination with at most three terms. It cannot reach another contact either. Permuting indices proves that all four are in different connected components.

## 4. Passing to row directions and controlling perturbations

First thicken either subset of $Y$ by replacing zero with $\epsilon$ in its defining inequalities. For all sufficiently small $\epsilon>0$ the same forbidden positive combinations of $b$ or $a$ remain impossible. Otherwise take $\epsilon\downarrow0$, normalize weights to sum to one and pass to limits of the rays and weights. Dropping zero weights gives exactly the contradiction used in Section 2 or 3. Thus the fixed contacts still lie in different components by the same cone argument.

We need connected fibers when passing to the row directions. For one or two Hermitian inequalities on rays of a complex vector space, any two feasible rays can be joined within their projective line. To see this, identify the unit rank-one projectors on that line with the two-sphere by
$$
 \tfrac12\begin{pmatrix}1+z&u-iv\\u+iv&1-z\end{pmatrix},
 \qquad u^2+v^2+z^2=1 .
$$
Each test is affine in $(u,v,z)$. Project onto a plane containing both normals. The feasible set in the unit disk is the intersection of the disk with at most two half-planes. If nonempty it meets the circle, since there is a common nonzero direction of recession for the two half-planes. Lift a segment from either projected point to the same feasible point on the circle, on the respective closed hemispheres. The two lifts meet there.

Over each connected component of $C_3$ or $C_4$, the compact incidence of feasible rays therefore has connected fibers and is connected. Its image in $Y$ cannot contain contacts from different components of the thickened subset. Taking any row direction of each contact now gives the claimed row component bounds.

The same proof allows the parameters $t,s$ or $T$ to vary slightly after choosing a sufficiently small **positive** threshold. The original contact rays remain feasible, and compactness still forbids the relevant shorter combinations. This is a local persistence statement, with no uniform radius asserted.

## 5. A restriction on the inertia in the four-vector case

Here is a useful independent fact. If a Hermitian form on $U$ has a four-dimensional subspace on which it is nonpositive, then the nonpositive subset of $Y$ is connected.

For any complex four-plane $E$ in the ambient tensor space, the rank-at-most-two rays in $E$ form a connected set. Indeed, the four row equations restricted to $E$ give a square matrix linear in $x$. Its determinant is identically zero or defines a projective plane quartic. The zero set in $\mathbb{CP}^2$ is connected. In the quartic case each irreducible complex projective curve is connected in the ordinary topology and every two components meet by the [projective dimension theorem](https://stacks.math.columbia.edu/tag/0B2R). The incidence over this zero set has projective-space fibers, and its image gives the assertion.

Also, every complex three-plane contains a nonzero matrix of rank at most two by the same dimension theorem. The rank-at-most-two variety has codimension two in $\mathbb{CP}^{11}$, since a rank-two matrix is specified by its column plane (two dimensions) and the full-rank two-by-four array in that plane (eight dimensions before projectivization).

Now choose a nonpositive four-plane $E\subset U$. For any other nonpositive ray $v\in Y$ outside $E$, take a three-plane $E_0\subset E$ orthogonal to $v$ **for the given Hermitian form**. Then $E_0+\mathbb C v$ is another nonpositive four-plane. Its connected set of rank-at-most-two rays meets the corresponding set for $E$ at a ray in $E_0$. This joins every such $v$ to the same connected subset, proving the fact. Section 3 therefore forces at most three nonpositive eigenvalues for the contact form. In the PPT application $\operatorname{tr}(H_T R)=0$ forces at least one strictly negative eigenvalue on $U$ as well, since a positive semidefinite restriction would have to vanish there.

## 6. Explicit row tests without choosing moving bases

Assume now $U^\perp$ contains no product. Use any full-column-rank $12\times6$ matrix $F$ spanning $U$ and put $M=(x^T\otimes I_4)F$. Then $M$ has rank four at every row direction, since a left null vector would give a product in $U^\perp$.

For any test $H$ define the polynomial
$$
 P_H(x,z)=\det\begin{pmatrix}
 F^*(H-\epsilon I_{12})F+zI_6 & M^*\\
 M&0_{4\times4}
 \end{pmatrix}
 =c_2z^2+c_1z+c_0 .
$$
Here $z$ is a formal scalar. If $K$ has orthonormal columns spanning $\ker M$, then
$$
 P_H(x,z)=\det(MM^*)\det\big(K^*F^*(H-\epsilon I_{12})FK+z I_2\big).
$$
Complete $K$ by an orthonormal frame of the row space of $M$ and expand on the four bottom rows and the four rightmost columns. This gives the factorization, with sign $(-1)^4$. In particular $c_2>0$, and the test is strictly positive on the fiber after shifting by $\epsilon$ exactly when $c_1>0$ and $c_0>0$. Each coefficient is bihomogeneous of degree $(4,4)$ in $x,\bar x$ by the four bottom rows and rightmost columns.

- For $C_4$ take $H=H_T$. Membership means $c_1\le0$ or $c_0\le0$.
- For $C_3$ take $H=\lambda H_{tt^*}+(1-\lambda)H_{ss^*}$. Membership means there is **no** $\lambda\in[0,1]$ with both $c_1>0$ and $c_0>0$. $c_1$ is affine and $c_0$ at most quadratic in $\lambda$.

For the second rule, the two expectation values on unit vectors in $U_x$ form a compact convex set. Indeed the same sphere projection used in Section 4 gives an affine image of a disk. If this set misses $(-\infty,\epsilon]^2$, strict separation gives a nonzero nonnegative normal, normalized to $(\lambda,1-\lambda)$. Conversely any such strict test precludes a common feasible vector. This is why checking just the two endpoints separately would be insufficient.

**Why testing both endpoints can give a false positive.** Use the actual $(6,10)$ PPT example of [TwoVectors.md](TwoVectors.md) with its displayed integer kernel frame. For $x=(1,1,1)^T$, the Hankel coefficients are $(a,b,-a-b,a,b,-a-b)^T$. At $\epsilon=0$ the two coordinate tests on $(a,b)$ are
$$
 \begin{pmatrix}343&882\\882&1023\end{pmatrix},
 \qquad
 \begin{pmatrix}343&-539\\-539&-398\end{pmatrix}.
$$
Each has a negative eigenvalue, but their sum is positive definite. Thus this row direction fails the common-vector test. For $F=N$ in that note the bordered determinant is exactly
$$
 12z^2+1936z-427035+2019241\lambda(1-\lambda).
$$
Its constant coefficient is negative at the endpoints and positive at the midpoint.

## 7. Scope and reproduction

The connectedness arguments are written proofs for review. The small exact [checker](verify_components.py) tests the algebra of the two contact configurations, the determinant formulas and the need for a common vector. Its triangle and tetrahedron are abstract Hermitian test matrices used to check the reductions. The endpoint example uses a PPT state. The triangle and tetrahedron calculations only illustrate the linear algebra. Run `python -B verify_components.py` with SymPy and assertions enabled.

The [previous two-vector theorem](TwoRelations.md) handles a particular symmetric family directly. The component obstruction here applies without that symmetry. We have no proof that the necessary configurations are absent for every PPT support pair. Even if both are excluded, the possibility of a strict witness still has to be settled. No Lean verification or priority claim is made.
