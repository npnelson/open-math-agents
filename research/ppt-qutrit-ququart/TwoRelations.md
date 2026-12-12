# Two row relations and a sharp two-vector theorem

A [kernel exclusion certificate](KernelWitness.md) is a positive combination of the matrices
$$B(v)=J^*(vv^*)^\Gamma J,\qquad v\in U\setminus\{0\},\quad \operatorname{SR}(v)\le2,$$
whose sum is negative semidefinite. Here $U$ is a six-plane in $\mathbb C^3\otimes\mathbb C^4$, $J$ is a frame of a two-plane $L$, and $\Gamma$ transposes the first party. The application is $U=\operatorname{ran} R$, $L=\ker R^\Gamma$ for a PPT state of ranks $(6,10)$. The number of vectors in this certificate differs from the length of a decomposition of $R$.

**Results for review.**

- For arbitrary such subspaces, at most two vectors suffice exactly when two row relations impose incompatible strict tests on a single two-by-two positive witness. This is a convex test once the two relations are chosen.
- Two vectors always give a **negative definite** sum for the entire complex Hankel family in Section 3 with cyclic and reversal symmetry at ranks $(6,10)$. The proof constructs the vectors and weights from the parameters. It applies to a larger class of kernel pencils without assuming PPT.
- The bound is sharp even among extreme PPT states by [the earlier example](TwoVectors.md). For that example, no number of test vectors sharing a single row relation can work. The sharp two-vector conclusion also holds for nearby asymmetric examples with no products in their ranges, as shown in that note.

This does not prove two-vector sufficiency for every PPT state of ranks $(6,10)$, nor does it decide the unrestricted Schmidt-number question.

## 1. A reduction for arbitrary subspaces

For a nonzero $x\in\mathbb C^3$ let $U_x=\{v\in U:x^TV=0\}$, where $V$ is the three-by-four reshaping of $v$. Every admissible vector belongs to some $U_x$, and every vector there has Schmidt rank at most two. Define
$$
 \mathcal D_x=\{T\succ0:\operatorname{tr}T=1,\quad
 v^*(JTJ^*)^\Gamma v>0\ \text{for every nonzero }v\in U_x\}.
$$
These are convex open sets in a real affine space of dimension three. If $Q_x$ has orthonormal columns spanning $U_x$, the second strict test is simply $Q_x^*(JTJ^*)^\Gamma Q_x\succ0$. The compression is two-by-two when $U^\perp$ has no product, by surjectivity of the four row equations.

**Two-vector criterion.** A certificate with at most two vectors exists if and only if there are $x,y$, possibly the same, with $\mathcal D_x\cap\mathcal D_y=\varnothing$.

The forward implication follows from $\operatorname{tr}(TB(v))=v^*(JTJ^*)^\Gamma v$ and strict positivity. Conversely, fix two incompatible tests. The convex hull of the $B(v)$ for unit vectors in these two subspaces intersects the negative semidefinite cone. Otherwise compact strict separation would give a positive semidefinite $T$ with strictly positive minimum pairing. A small mixture with the normalized identity preserves strict positivity, contradicting incompatibility.

Write $\mathcal A(X,Y)=J^*(X+Y)^\Gamma J$, with $X,Y$ positive semidefinite supported on $U_x,U_y$ respectively. We now have a nonzero pair with $\mathcal A(X,Y)=C\preceq0$. The following argument reduces the sum of the two ranks to at most two while allowing a change of target.

For $C\ne0$, let the ranks be $i,j$. If $i^2+j^2>4$ there is a nonzero Hermitian direction on the two current supports in the kernel of $\mathcal A$, by real dimension. Move along one sign up to the first singularity on those supports. A finite endpoint exists because a nonzero Hermitian direction has a nonzero quadratic value, and either sign is available near zero. The ranks decrease in sum and the pair cannot vanish since the target is nonzero. Iterate until $i^2+j^2\le4$, which for two blocks implies $i+j\le2$.

For $C=0$, first fix $\operatorname{tr}(X+Y)=1$. The same reduction with one more scalar constraint gives $i^2+j^2\le5$. The only remaining case with $i+j>2$ is $(2,1)$ or $(1,2)$. If the five constraints are dependent on those supports, reduce once more. Otherwise the map to the four output coordinates and total trace is bijective there. Perturb the target to $-\epsilon I_2$ at unchanged trace for small $\epsilon>0$. Positivity on both supports persists. Use the nonzero-target argument to finish. Spectral decompositions supply the claimed vectors.

This handles a zero sum as well as strict exclusion. It also shows that a search over **two row relations** with unrestricted positive covariances on each is exact for the two-vector question. Merely running such a search on finitely many pairs is not a universal test.

## 2. Why one row relation can fail even with unlimited terms

Use the Hankel space $U=\{Nh\}$ with $(Nh)_{ij}=h_{i+j}$ in row-major reshaping. Each $U_x$ has dimension two. For two distinct finite roots of $x_0+x_1 z+x_2z^2$, the geometric progressions $h(z)=(1,z,\ldots,z^5)^T$ at those roots give a basis. These are product vectors after applying $N$. At a double root use the progression and its derivative. At infinity use the reversed progression in the reciprocal coordinate. These descriptions follow directly from the row recurrence, including at a repeated root by differentiation.

In local two-dimensional bases on both parties these spaces therefore have one of the forms
$$
 \operatorname{span}(|00\rangle,|11\rangle),\qquad
 \operatorname{span}(|00\rangle,|01\rangle+|10\rangle).
$$
The local basis changes need only be invertible. They act by congruences after partial transpose. In either case a positive covariance $X$ on this plane is a sum of product terms or has partial transpose of inertia $(3,1)$ on the associated four-dimensional tensor block and zero elsewhere. For the first plane the four eigenvalues in the indicated coordinates are $a,b,\pm|c|$ for the covariance with diagonal $a,b$ and off-diagonal $c$. For the second plane the partial transpose has determinant $-b^4$ and a positive principal two-by-two block $bI$ when $b>0$. If $b=0$ positivity leaves just a product.

If a sum of product terms compresses to a nonpositive matrix, each term already compresses to zero. In the inertia $(3,1)$ case a nonpositive compression to $L$ forces a nonzero element of $L$ to lie in $\ker X^\Gamma$ by projection onto the single negative coordinate modulo the kernel. This kernel is also the kernel of $(vv^*)^\Gamma$ for any Schmidt-rank-two $v$ in the same plane, because both partial transposes are invertible on the same tensor block and zero on its orthogonal complement.

For the explicit [two-vector example](TwoVectors.md#2-why-no-single-vector-can-work) both possibilities were excluded by the gcd and the unit-ideal tests. Hence each $\mathcal D_x$ is nonempty, even though two of them are disjoint. The impossibility for a single relation persists nearby by taking limits of unit row directions and trace-one positive covariances. Their support and nonpositivity conditions are closed.


## 3. An entire family at ranks (6,10)

Let $R=NKN^*$ with the Hankel factor above. Assume $K$ is Hermitian positive definite, invariant under reversal of the six coordinates and under $h_j\mapsto\omega^j h_j$ for a primitive cube root $\omega$. After multiplication by a positive scalar this is exactly
$$
 K=\begin{pmatrix}
 a&0&0&p&0&0\\
 0&b&0&0&q&0\\
 0&0&1&0&0&\bar p\\
 \bar p&0&0&1&0&0\\
 0&q&0&0&b&0\\
 0&0&p&0&0&a
 \end{pmatrix}.
$$
Here $a,b,q$ are real and $p$ can be complex. Suppose $R^\Gamma\succeq0$ has rank ten. No extremality assumption is made. We prove a strict two-vector certificate for all these parameters. The issue here is the minimum size of the kernel test. The bound on Schmidt number itself for this symmetric class also follows from the involution argument in [Symmetries.md](Symmetries.md).

### Obtaining the kernel

Order cells by $j-i$ modulo three and in row-major order within each class. The three blocks of $R^\Gamma$ are $P$, its reversal, and $Z$, with
$$
 P=\begin{pmatrix}
 a&p&b&1\\ \bar p&1&q&p\\ b&q&1&1\\ 1&\bar p&1&b
 \end{pmatrix},\qquad
 Z=\begin{pmatrix}
 1&\bar p&1&q\\p&b&q&1\\1&q&b&p\\q&1&\bar p&1
 \end{pmatrix}.
$$
Put
$$
 B=b-1,\quad g=\bar p-q,\quad M=B-|p|^2+q^2,\quad W=2\operatorname{Re}p-(b+1)q,\quad \Delta=M+qW.
$$
The two reversal blocks of $Z$ have upper-left entries $1\pm q$ and determinants $M\mp W$. Since $K\succ0$, initially one knows $b>|q|$. Positivity of $P$ gives $|q|\le1$.

Counting ranks gives either $\operatorname{rank}P=4,\operatorname{rank}Z=2$ or $\operatorname{rank}P=3,\operatorname{rank}Z=4$. In the former case $P\succ0$ implies $|q|<1$, so each reversal block has rank one and $M=W=0$. This contradicts the positive determinant $\Delta$ of the trailing three-by-three block of $P$. Thus $Z\succ0$, $M>|W|$, $|q|<1$, and $\Delta>0$. In particular the trailing block of $P$ is positive definite, so $B>0$. The identities
$$ M\mp W=(B\mp2\operatorname{Re}g)(1\pm q)-|g|^2 $$
imply $2|\operatorname{Re}g|<B$. If needed modulate $h_j$ by $(-1)^j$ to negate $p,q$ together, which changes the sign of $W$. This is a local unitary on the Hankel images and preserves the test up to a change of kernel frame. Hence take $W\ge0$.

Normalize the first entry of the null vector of $P$ to one. Solving the last three equations gives $(1,-r,-e-iz,d+iz)^T$ for real $r,d,e,z$ with
$$
 r=BW/\Delta,\qquad d+iz=1+gW/\Delta,\qquad e=1+d+BM/\Delta.
$$
Consequently the two columns of $J$ may be taken as the vectorizations of
$$
 D=\begin{pmatrix}1&0&0&-r\\0&-e-iz&0&0\\0&0&d+iz&0\end{pmatrix}
 \quad\text{and its simultaneous row and column reversal}.
$$
We only need the following conditions, which may also be imposed directly on a kernel pencil of this form without assuming PPT.
$$
 r\ge0,\qquad d=1+yr,\qquad |y|\le1/2,\qquad e>1+d+r,\qquad z^2\le r(1-2y).
$$
Take $y=\operatorname{Re}g/B$. The first four conditions follow directly since $M>W$. To see the last one, $\Delta>(1+q)W$ implies $r(1+q)<B$, and $M-W>0$ implies $|g|^2<B(1-2y)(1+q)$. Hence
$$
 z^2=\frac{r^2}{B^2}(\operatorname{Im}g)^2
 \le \frac{r^2}{B}(1-2y)(1+q)\le r(1-2y).
$$
This also covers $r=0$.

## 4. Explicit two-vector construction for every such pencil

For $\ell>2$ put $m=\ell^2-\ell-1$ and
$$
 h(\ell)=(m,\ell,1,-1,-\ell,-m)^T,\qquad
 h(\ell;\zeta)_j=\zeta^j h(\ell)_j .
$$
The first Hankel matrix has left relation $(1,1-\ell,1)^T$ and a minor $-1-\ell$. Its rank is exactly two, as is that of every unit-phase modulation. Define real $f,k$ by
$$
 B(Nh(\ell))=\begin{pmatrix}f&k\\k&f\end{pmatrix}.
$$
For fixed $\ell,e,d,z$ regard $f,k$ as polynomials in $r$. Direct multiplication gives
$$
 f-k=\big(\ell^2-1-(1+d)\ell-e+r\big)^2+(rm-e+1+d)^2+z^2(\ell+1)^2.
$$
Modulation by $\omega$ preserves the diagonals and multiplies the top-right entry by $\omega^2$. Modulation by $-1$ gives diagonals $f(-r)$ and off-diagonals $-k(-r)$, **keeping $d,e,z$ unchanged**. The symbolic checker derives these identities from the partial transpose.

### First case — a cube-root phase

Choose the unique $\ell>2$ satisfying
$$ e=2+r(m+y)+\tfrac23(m-1). $$
The right side increases from $1+d+r$ to infinity. Use this case whenever $\ell<5$ **or** $r\ge1/4$. Substituting this expression for $e$ gives
$$
 2f-k=\tfrac23(\ell+1)^2\big[(\ell-5)(\ell-2)-rA\big]
       +2(\ell+1)r^2(y-1)(\ell^2+\ell y-3)+2\ell(\ell+1)z^2,
$$
where $A=4\ell^2+\ell y-14\ell-5y+15$. By the bound on $z^2$, the expression is at most
$$
 \tfrac23(\ell+1)^2\big[(\ell-5)(\ell-2)-rA_{\ast}\big]
 +2(\ell+1)r^2(y-1)(\ell^2+\ell y-3),\qquad
 A_{\ast}=A-\frac{3\ell(1-2y)}{\ell+1}.
$$
The last term outside the brackets is nonpositive since $\ell>2$, $|y|\le1/2$. With $w=\ell-2$,
$$
 (\ell+1)A_{\ast}=4w^3+(14+y)w^2+6(1+y)w+3(1+y)>0.
$$
For $2<\ell<5$ the bracket is strictly negative. For $\ell\ge5$ and $r\ge1/4$ use
$$
 4(\ell-5)(\ell-2)-A_{\ast}
 =-14\ell+25-(\ell-5)y+\frac{3\ell(1-2y)}{\ell+1}
 \le -14\ell+25+(\ell-5)/2+6<0.
$$

Thus $2f-k<0$ throughout this case. Since $f-k\ge0$, strict negativity of $2f-k$ gives $k\le f<0$. The sum for $Nh(\ell)$ and $Nh(\ell;\omega)$ has larger eigenvalue $2f+|k|=2f-k<0$.

### Second case — cancellation by alternating signs

When $0\le r<1/4$ and the first choice of $\ell$ is at least five, we have $e\ge14$. Choose a fresh $\ell$ by $m=e$, so now $\ell\ge4$. Set
$$
 f_0=f(r),\quad k_0=k(r),\quad f_1=f(-r),\quad k_1=k(-r)
$$
at this new $\ell$, again keeping $d,e,z$ fixed. Three strict inequalities suffice.
$$
 -k_0>0,\qquad -k_1>0,\qquad (f_0k_1+f_1k_0)/2>0.
$$
Indeed take the two vectors $Nh(\ell)$ and $Nh(\ell;-1)$ with respective weights $-k_1$ and $-k_0$. Their weighted compressions sum to $-(f_0k_1+f_1k_0)I_2$.

Here is an exact polynomial bound for the three inequalities. Substitute $e=\ell^2-\ell-1$ and $d=1+yr$ **after** evaluating at $r$ and $-r$. Expand each target polynomial in powers of $\ell-4$. Only even powers of $z$ occur, and $z^2\le r(1-2y)\le1/2$. For every coefficient $\sum a_{ijk}r^i y^j z^{2k}$ use the rational lower bound
$$a_{000}-\sum_{i+j+k>0}|a_{ijk}|4^{-i}2^{-j-k}.$$
For either of the first two polynomials, the five bounds in ascending order are
$$
 11035/64,\quad3181/16,\quad1321/16,\quad117/8,\quad15/16 .
$$
For the last polynomial there are eight bounds with minimum $15/8$. Every coefficient is therefore positive on the whole stated box. This proves the desired strict inequalities, including $r=0$ with the first choice $\ell=5$, where the cube-root construction alone would give equality.

## 5. Verification and limitations

Run `python -B verify_two_relations.py` and `python -B verify_two_vectors.py` with SymPy and assertions enabled. [The first checker](verify_two_relations.py) verifies the block and pencil formulas, both modulations, the square identity, the factored polynomial and the rational bounds. [The second checker](verify_two_vectors.py) verifies the sharp example, including the two polynomial eliminations used in Section 2. The dimension argument, sign deductions and coverage of cases are written proofs. No Lean verification or priority claim is intended.

Strict negativity extends to nearby subspaces by projecting each vector into the kernel of the same row relation for a nearby factor, as in [TwoVectors.md](TwoVectors.md). This argument is pointwise and gives no uniform perturbation radius. The parameterization does not cover Hankel states without the stated symmetries or all possible range and kernel pairs. For a general PPT state of ranks $(6,10)$ the remaining task is to decide whether two of the strict-test sets in Section 1 must be disjoint.
