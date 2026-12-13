# Equal row covariances give stability at every rank

**Theorem for review.** Let $R$ be PPT on $\mathbb C^3\otimes\mathbb C^4$ with no nonzero product in its kernel. Suppose two independent first-party row contractions have proportional diagonal covariances. Then **every positive semidefinite operator sufficiently close to $R$ has Schmidt number at most two**. The neighbors can have higher rank and need not be PPT.

In particular this applies whenever the nine four-by-four row blocks span a space of dimension at most seven, or have a nonzero singular Hermitian relation. The [equal-diagonal argument](TenPlanes.md) already gives the bound at the input itself without PPT. The point here is to rule out even a boundary of failure through that input. The proof uses [the all-ranks quotient theorem](AllQuotients.md) and [the stability criterion](Stability.md) from these notes. It imposes no genericity condition on the third row.

## 1. What a supporting form would have to look like

Choose a first-party basis and scale the two rows to have equal covariances. Such invertible changes preserve the conclusion. Write $R=FF^*$ with $r$ independent columns, and write $L_1,L_2,N$ for its three row maps on $\mathbb C^r$. Thus
$$
               L_1 L_1^*=L_2 L_2^* .
$$
Every nonzero row combination is onto by the kernel assumption. In particular $r\ge6$ by the product-free dimension bound. Call $h$ admissible when the three rows at $h$ are dependent.

Every positive semidefinite $X$ satisfying $L_1 X L_1^*=L_2 X L_2^*$ is a sum of admissible projectors. Indeed $L_1 X^{1/2}$ and $L_2 X^{1/2}$ differ by a right unitary by equality of their row Gram matrices. Apply $X^{1/2}$ to an orthonormal eigenbasis of this unitary. Each resulting term satisfies $L_1h=z L_2 h$ for some $|z|=1$.

If the conclusion fails, the [stability criterion](Stability.md) gives a nonzero Hermitian $H$ nonnegative on all admissible vectors with $\operatorname{tr}H=0$. The identity belongs to the admissible cone by the preceding paragraph, so failure of interior gives a supporting form. The same paragraph applied to $I\pm tY$ for small $t$ shows that $H$ is orthogonal to every Hermitian $Y$ satisfying the linear equality. Taking the adjoint of that linear constraint gives
$$
                H=L_1^* D L_1-L_2^* D L_2,\qquad D=D^* .
$$
By [AllQuotients, (2)](AllQuotients.md) such an $H$ cannot kill any nonzero admissible vector. This use of the quotient result is where the PPT hypothesis enters. In particular the joint kernel of $L_1,L_2$ is zero.

## 2. Perturbing both row relations

Fix $|z|=1$. Write $M=L_1-z L_2$, $E=\ker M$ and $W=L_2 E$. Since $M$ is onto and the joint kernel is zero,
$$
              \dim W=\dim E=r-4\ge2 .
$$
At $h\in E$ with $w=L_2 h$ we have
$$
                 h^*Hh=0,\qquad Hh=M^*(z D w).
$$
Consequently $D$ is injective on $W$ by the exclusion of admissible kernel vectors.

For either $T=L_2$ or $T=N$, perturb the relation to $(M+sT)h(s)=0$ for small complex $s$ with $h(0)=h$. If $A$ is a right inverse of $M$, take $h(s)=(I+s A T)^{-1}h$. Nonnegativity on admissible terms and the zero at $s=0$ force the linear term
$$
             -2\operatorname{Re}\big(s(z D w)^* T h\big)
$$
to vanish for every complex phase. Polarizing in $h\in E$ gives
$$
                   DW\perp W,\qquad DW\perp N E .
$$
Injectivity forces $\dim W\le2$. This already excludes $r>6$. At $r=6$ equality gives $DW=W^\perp$, so $NE\subset W$.

It follows that $N(L_2|_E)^{-1}$ is an endomorphism of the complex two-plane $W$. An eigenvector gives $h\ne0$ for which **all three rows are proportional**. This is a product contact.

## 3. A product contact is impossible

For completeness, let $h$ be any product contact with $h^*Hh=0$. There is a pencil of row combinations $A+tB$ killing $h$, with $A,B$ obtained from independent row directions. All its kernels consist of admissible terms, so the restriction of $H$ to each kernel is positive semidefinite and kills $h$ as a restricted form. Thus the row $\ell=h^*H$ annihilates each kernel.

Write $\ell=d(t)(A+tB)$. The row $d(t)$ exists uniquely by surjectivity and is holomorphic locally by solving at an invertible minor. It is entire by uniqueness and is $O(1/|t|)$ at infinity by an invertible minor of $B$. Hence it vanishes identically. This gives $Hh=0$, contrary to the quotient result. The proof is complete.

## 4. Consequences and limits

A singular nonzero Hermitian relation among the row blocks must be indefinite since every row covariance is definite. Its spectral representation gives the required equality after rescaling. When the block span has dimension at most seven, the real kernel on Hermitian three-by-three matrices contains a two-plane. The determinant is odd on the unit circle of this plane, so it vanishes somewhere.

Thus any PPT input with product-free kernel approached by positive states of Schmidt number three must have row-block span nine, or span eight with a **nonsingular** Hermitian relation. This does not exclude either remaining class. For balanced rows $(a,b),(b,c)$, equality says exactly that their three-by-three block coefficient covariance is block Toeplitz. The proof above does not require balanced coordinates. In this balanced case the interior conclusion also gives the uniform one-correction result of [LineBoundary, Section 5](LineBoundary.md). Indeed a nonzero supporting form for the line data cannot be nonnegative on all admissible terms, and finitely many negative rays suffice by compactness.

[The nonsingular relation](InvertibleRelation.md) alone allows Schmidt number three, even at rank six with product-free kernel and row-block span eight. The example has indefinite partial transpose. Run `python -B verify_invertible_relation.py` for the exact obstruction.

## 5. An exact example at ranks $(6,6)$

Take coefficient covariance $I_6$, with blocks $a,b,c\in\mathbb C^2$. Use rows
$$
     (a,b),\qquad(b,c),\qquad (Xc,Za),\qquad
 X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad
 Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$
The first two row covariances agree. Both $R$ and $R^\Gamma$ have trace 12 and square to twice themselves. Thus both are positive of rank six.

For a row combination $(\alpha,\beta,\gamma)$ a left annihilator $(q,s)$ would satisfy
$$
       \alpha q+\gamma s Z=0,\qquad \beta q+\alpha s=0,\qquad
       \gamma q X+\beta s=0.
$$
If any coefficient vanishes, the other equations force $q=s=0$ for a nonzero combination. Otherwise a nontrivial solution would require a common left eigenvector of $X,Z$, ruled out by their invertible commutator. The kernel is therefore product-free.

The range contains no product either. A product with a zero tested row would have just one nonzero outer block and necessarily two independent output rows. Otherwise the first two rows force $h=(z^2 f,z f,f)$ with $z\ne0$. Proportionality of the third row would require a common eigenvector of $X,Z$. Thus the Schmidt number is exactly two. The theorem gives stability for arbitrary positive perturbations small enough, with no explicit radius.

The [exact checker](verify_two_corrections.py) verifies the matrix identities and commutator. The general arguments are written proofs for review.
