# Two vectors can be necessary at ranks (6,10)

**The proposed universal sign claim is false.** This note answers the question left in [Incidence.md](Incidence.md). There are extreme PPT states of ranks $(6,10)$ for which **every** singular compression has a strictly positive eigenvalue. There is no one-vector exclusion of the strict [kernel witness](KernelWitness.md). Two vectors suffice, and their sum is strictly negative definite. The phenomenon persists on a relatively open set, including asymmetric examples with no products in the range.

This is a counterexample to a shortcut in the dual test. The constructed states have Schmidt number **two**. The unrestricted existence of a $3\otimes4$ PPT state of Schmidt number three remains open.

## 1. Definitions and state

Use row-major reshaping and transpose the first factor for $\Gamma$. Given a PPT state $R$, set $U=\operatorname{ran}R$ and take any basis matrix $J$ of $L=\ker R^\Gamma$. A certificate of size $m$ here means a positive combination of $m$ matrices
$$
 B(v)=J^*(vv^*)^\Gamma J,\qquad 0\ne v\in U,\quad \operatorname{SR}(v)\le2,
$$
that is negative semidefinite. Scaling each vector just changes its weight. Such a certificate excludes $R$ as the optimizer in the kernel witness reduction. Its size is unrelated to the number of terms in a decomposition of $R$.

Define $Nh$ by the three-by-four Hankel matrix $V_{ij}=h_{i+j}$, starting with index zero. Use
$$
 K=\begin{pmatrix}
 85/7&0&0&1/2&0&0\\
 0&3&0&0&0&0\\
 0&0&1&0&0&1/2\\
 1/2&0&0&1&0&0\\
 0&0&0&0&3&0\\
 0&0&1/2&0&0&85/7
 \end{pmatrix},\qquad R=NKN^* .
$$
Its trace is $296/7$. Divide by this for a state. The columns of $J$ are the vectorizations of
$$
 D_0=\begin{pmatrix}7&0&0&-8\\0&-30&0&0\\0&0&9&0\end{pmatrix},
 \qquad
 D_1=\begin{pmatrix}0&9&0&0\\0&0&-30&0\\-8&0&0&7\end{pmatrix}.
$$
The [exact checker](verify_two_vectors.py) verifies $K\succ0$, $R^\Gamma J=0$ and positive definiteness of the principal submatrix of $R^\Gamma$ after removing coordinates 0 and 1. This suffices for positivity and rank ten since the two independent null vectors account for both remaining eigenvalues. There is no product in $\ker R$ because $N^*$ acts on products by polynomial multiplication.

For extremality, write $Y(H)=(NHN^*)^\Gamma$. On six-by-six complex matrices the map $H\mapsto(Y(H)J,J^*Y(H))$ has rank 35 by exact elimination. Its kernel is spanned by $K$. A PPT splitting of $R$ must have both summands supported on $U$ with partial transposes annihilating $J$, so each is a multiple of $R$. This proves extremality in the full PPT cone. Both support restrictions are used in the complex-linear rank test. Extremality and rank greater than one imply entanglement.

## 2. Why no single vector can work

### The singular case reduces to an annihilation

Suppose $v$ has Schmidt rank two. The Hermitian form $A=(vv^*)^\Gamma$ has three positive and one negative eigenvalue, apart from zeros. This follows immediately in Schmidt coordinates. If its restriction to $L$ is nonpositive, the image of $L$ modulo $\ker A$ has dimension at most one. Indeed projection onto the single negative coordinate must be injective on that image. Therefore there is a nonzero $t\in L$ with $At=0$.

We will exclude this annihilation for **every** rank-two $v\in U$. Products need a separate argument since their partial transpose is positive of rank one.

### Products

The only product rays in the Hankel space are $h=(1,z,z^2,z^3,z^4,z^5)^T$ and the last basis vector. If the first nonzero entry of $h$ occurs at an interior index, two adjacent entries on that anti-diagonal give a nonzero two-by-two minor. If $h_0\ne0$, rank one forces the geometric progression by proportionality of the rows.

For the finite product, $B(v)$ is positive semidefinite and can be nonpositive only if both partial-conjugate overlaps vanish. Put $r=|z|^2$, $f=7-30r+9r^2$, and $g=9-30r+7r^2$. Using $D_0,D_1$ these equations can be written
$$
 f-8\bar z^3=0,\qquad \bar z g-8z^2=0 .
$$
Multiply the second by $z$ and use the conjugate of the first. The polynomials $f-rg$ and $f^2-64r^3$ would have a common root, but their gcd over the rationals is one. The last basis vector is excluded by the bottom-right entry 7 of $D_1$.

### Rank two

Take a nonzero left relation $x^T V=0$ for a rank-two Hankel matrix $V$. In the identification of a four-vector with the coefficients of a polynomial of degree at most three, the right kernel of $V$ is spanned by the coefficient vectors of
$$
 p_x(z)=x_0+x_1z+x_2z^2,\qquad zp_x(z).
$$
Both vectors are in the kernel by the Hankel relations, and they are independent. Also $\operatorname{im}\bar V=\ker\bar x^T$.

Let $t=\operatorname{vec}D$ with $D$ in the pencil spanned by $D_0,D_1$. The annihilation $At=0$ is equivalent to $VD^*\bar V=0$ by expanding entries and conjugating. Thus $D^*$ must send $\ker\bar x^T$ into $\ker V$. Equivalently, for every $b$ with $x^Tb=0$ the coefficients of $b^TD(1,z,z^2,z^3)^T$ belong to the span of $p_{\bar x},zp_{\bar x}$. This last statement is the complex conjugate of the kernel condition.

For $x_2\ne0$, normalize $x=(u,v,1)^T$ and write $(U',V')=(\bar u,\bar v)$. Set $(A_0,A_1,A_2)^T=D(1,z,z^2,z^3)^T$. The four scalar equations are the two coefficients of each remainder
$$
 A_0-uA_2,\qquad A_1-vA_2
 \pmod{z^2+V'z+U'}.
$$
Take $D=D_0+tD_1$ in this display, using $t$ now for a scalar pencil coordinate. Adjoin the conjugate equations by interchanging $(u,v)$ and $(U',V')$ and replacing $t$ by $T$. Even treating these six variables as **independent complex variables**, the eight polynomials have Gröbner basis $[1]$ over $\mathbb Q$. The same unit-ideal test succeeds for $D=D_1$ alone. The checker computes both bases in graded reverse lexicographic order. In particular no assumption of distinct roots or of reality is needed.

For $x_2=0,x_0\ne0$, reverse both rows and columns. This reverses $h,x$ and interchanges $D_0,D_1$, so the previous argument applies. For $x=(0,1,0)^T$ the two allowed polynomials are $z,z^2$. The constant coefficients of the top and bottom rows of any pencil member must vanish. They are seven times the first pencil coefficient and minus eight times the second, a contradiction.

Thus no single vector works. For this state the forced singularities in the earlier topological argument come from products. At every singularity the nonzero eigenvalue is positive.

## 3. Two vectors work strictly

Let $\omega=(-1+i\sqrt3)/2$, $h=(1,2,1,-1,-2,-1)^T$, and $h'_j=\omega^j h_j$. Both Hankel matrices have rank two, the first by its row relation and the second by local diagonal unitaries. Direct evaluation gives
$$
 B(Nh)=\begin{pmatrix}-2421&-3546\\-3546&-2421\end{pmatrix}.
$$
In $B(Nh')$ the diagonals agree with those of $B(Nh)$ and the off-diagonal entries acquire conjugate primitive cube-root phases. The sum has eigenvalues $-4842\pm3546$, both strictly negative. These numerical values use the displayed frame and unnormalized vectors. Definiteness is invariant under change of frame.

## 4. Independent proof of Schmidt number two

For real $h$, let $C(h)$ denote the sum of the projectors of $h$ and its reversal, averaged under $h_j\mapsto\omega^{kj}h_j$ for $k=0,1,2$. This retains precisely the entries with indices congruent modulo three. Reversal and modulation preserve the Schmidt rank of the Hankel image. The following identity is exact, with $e_j$ the coordinate vectors indexed from zero.
$$
 K=\tfrac34 K_0+\tfrac{95}{28}C(e_0)+C(e_1)+\tfrac18 C((1,0,1,1,2,3)^T),
 \quad K_0=\operatorname{diag}(10,2,1,1,2,10).
$$
Each listed orbit uses Schmidt ranks at most two. As in [the ten-plane proof](TenPlanes.md), $K_0$ is the integral of the projectors of the geometric progressions with measure $60(1+|z|^2)^{-7}d^2z/\pi$. Thus $NK_0N^*$ is separable. This proves the upper bound, and extremality proved entanglement.

In fact $K_0$ is interior in the six-dimensional factor's covariance cone generated by those geometric projectors, taking the cone to be closed. A supporting functional vanishing there would give a nonnegative polynomial in $z,\bar z$ with zero integral against a strictly positive density. It would vanish identically, forcing every matrix coefficient to vanish. The orbit identity therefore puts $K$ in the interior of the covariance cone generated by rank-at-most-two Hankel images. By [the stability criterion](Stability.md), every sufficiently nearby positive semidefinite matrix has Schmidt number at most two. Entanglement persists as well.

## 5. Why the example persists without symmetry or products

**Certificate size.** Failure of the one-vector test persists by compactness. Otherwise a converging subsequence of unit vectors of rank at most two in ranges tending to $U$ would give a one-vector certificate at the center, using continuous local frames for $L$. To continue the two explicit vectors, keep their left annihilators $x$ fixed. For a nearby full-column-rank factor $N'$, project each original coefficient vector orthogonally onto the kernel of $(x^T\otimes I_4)N'$. This map is onto at $N$ since the kernel of $R$ contains no product. The projections vary continuously and the sum remains strictly negative definite. This proves that two is the minimum throughout a neighborhood of the subspace pair.

**Freedom of the range.** Near $N,K$, write the partial transpose of $N'K'N'^*$ in the fixed orthogonal splitting $L^\perp\oplus L$. The ten-by-ten first block stays strictly positive. Set the two-by-two Schur complement to zero. Its derivative in the covariance at the center is the restriction of $Y(H)$ to $L$, since both off-diagonal blocks vanish there. The checker verifies complex rank four of $H\mapsto J^*Y(H)J$. This map preserves adjoints, so surjectivity holds also for the Hermitian real spaces by averaging a preimage with its adjoint. The implicit function theorem now supplies $K'$ near $K$ for **every** sufficiently close $N'$. Positive definiteness of $K'$ persists and the Schur condition gives exactly the ranks $(6,10)$ and PPT. Extremality persists because the 35 independent constraints persist in continuous kernel frames, and the nonzero covariance is always a solution.

**Generic nearby ranges.** In the complex Grassmannian of six-planes in $\mathbb C^{12}$, of dimension 36, the planes containing a product lie in an incidence image of dimension at most $5+5(11-5)=35$. There are five dimensions for the product ray and then a choice of five-plane in the quotient. Thus an arbitrarily small change of range can eliminate all products.

It can also remove all nontrivial diagonalizable product symmetries. Here are details to account for continuous families of possible eigenvalues. Let the eigenspace multiplicities of diagonalizable $A,B$ be $(m_i),(n_j)$ and put $a=\sum m_i^2$, $b=\sum n_j^2$. Choosing the ordered local decompositions costs $9-a+16-b$ complex dimensions. For fixed decompositions there are only finitely many equality patterns among the products of the eigenvalues. Each such pattern fixes the eigenspaces of $A\otimes B$, so the actual eigenvalues need no further parameters for the invariant plane problem.

Write $d_\ell$ for the dimensions of these product eigenspaces. A six-plane invariant under $A\otimes B$ is a sum of subspaces of dimensions $r_\ell$ inside them, so costs at most $\sum r_\ell(d_\ell-r_\ell)\le\sum d_\ell^2/4$ dimensions. For invertible $A,B$,
$$\sum d_\ell^2\le\min(16a,9b).$$
Indeed the vector of product multiplicities is the sum, over second-party eigenvalues, of copies of the first multiplicity vector placed on the product labels and multiplied by $n_j$. Each copy has Euclidean norm $n_j\sqrt a$, giving $4\sqrt a$ for the norm bound by the triangle inequality. Interchange the parties for the other bound. For $a\in\{3,5,9\}$ and $b\in\{4,6,8,10,16\}$ except the scalar pair $(9,16)$, the total bound $25-a-b+\min(16a,9b)/4$ is strictly below 36. These finite algebraic incidence families have closures of smaller dimension.

Finally, at a state whose kernel contains no product, each invertible product symmetry is diagonalizable on both parties by the compactness argument in [Symmetries.md](Symmetries.md). The absence of kernel products persists by compactness. Choosing generic nearby ranges therefore gives asymmetric extreme examples with no product in their range or kernel. The simultaneous conclusions hold on a nonempty relatively open set. In particular the singular compressions persist there even though their generating vectors now have rank exactly two.

## 6. Reproduction and scope

Run `python -B verify_two_vectors.py` with SymPy and assertions enabled. It uses only integer, rational and exact algebraic operations. The two Gröbner bases are calculated afresh. The example was found by enforcing cyclic and reversal symmetry in the Hankel covariance and tuning the two singular partial-transpose blocks together. The proof of persistence uses continuity, the implicit function theorem and the dimension counts above.

For context, [Augusiak et al.](https://arxiv.org/abs/1206.3088) study symmetric multiqubit states and multiple partial transposes. The Schmidt number here refers only to the specified bipartite three-by-four split. The kernel test and certificate size are defined in Section 1. This is a written and computer-assisted argument for independent review, without Lean verification or a priority claim.

The general convex argument gives an upper bound of four vectors whenever the exclusion is possible at $(6,10)$. This example proves that one cannot replace four by one. Whether every candidate at these ranks admits a two-vector certificate, or even a certificate of size at most four, is unsettled here.
