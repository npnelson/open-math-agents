# A cut formula for every word moment

This is a written proof of the signs in [WordCriterion.md](WordCriterion.md). The quotient pencil and the positive planar density are due to [Dinh, Le and Vuong, Theorem 3.1](https://arxiv.org/html/2610.31851v1#S3). Here the spectral parameter runs through the **second** coordinate. We work at one fixed cut of the first spectrum. A Laurent coefficient at infinity gives each moment directly, without passing a singular integral through a spectral line. A finite recurrence below evaluates the coefficients using rational arithmetic on rational inputs.

**Verification boundary.** [MarkedPencil.lean](MarkedPencil.lean) verifies the marked coefficient formula and reconstruction from specified pole data. [CutBeta.lean](CutBeta.lean) and [CutReconstruction.lean](CutReconstruction.lean) handle the integration and endpoint term. The contour and residue arguments below are written mathematics. [AlgebraicProof.md](AlgebraicProof.md) describes the alternate derivation via formal series and an algebraic minimum principle used in the unrestricted [Lean proof](RefinedBMV.lean).

## 1. A polynomial on each gap

Let $A=\mathrm{diag}(a_i)>0$ and $B>0$ be Hermitian. Repeated $a_i$ are allowed, with no choice of basis required within a repeated level. Fix $t\notin\mathrm{spec}(A)$. For $m=k+2$ put
$$
 R_m(x)=\mathrm{Tr}\left(\big((xI-A)^{-1}B\big)^m\right),
 \qquad
 q_k(t)=\frac1m\sum_{\alpha>t}
 \mathrm{Res}_{x=\alpha}\left[(x-t)^k R_m(x)\right],
 \tag{1}
$$
where $\alpha$ runs over distinct levels of $A$. Each $q_k$ is real and polynomial of degree at most $k$ between successive levels. Indeed $R_m(x)$ is real on the real axis off the poles by adjunction and cyclicity. For $t$ below all levels the sum of residues is zero by the $O(x^{-2})$ decay, and above all levels the sum is empty.

**Claim.** For each cut, the sequence $q_k(t)$ consists of moments of a positive measure supported in the spectral interval of $B$.

Put $D=A-tI$. For $\Im z>0$ let $g(z)$ be the sum, with multiplicity, of the eigenvalues in the upper half-plane of
$$
 M(z)=D^{-1}(zI-B).
$$
No real eigenvalue $\lambda$ is possible, since then $z$ would be an eigenvalue of the Hermitian $B+\lambda D$. The selected sum is holomorphic. Locally, take fixed circles enclosing the upper roots and excluding the lower ones. Integrate $\lambda\,\partial_\lambda\log\det(\lambda I-M(z))$ around them with factor $1/(2\pi i)$. The logarithmic derivative is a rational function with no poles on these contours. This also treats collisions within either half-plane.

At infinity put $w=1/z$. The roots of $wM(1/w)$ cluster at the nonzero eigenvalues of $D^{-1}$. The positive clusters give $wg(1/w)$ for small $w$ in the lower half-plane. This holds first for $z$ on the positive imaginary axis of large modulus and then everywhere in that connected half-annulus by the absence of real eigenvalues of $M(z)$. The cluster sum extends holomorphically across $w=0$ and is real for small real $w$, since $I-wB$ is positive definite there.

Taking reciprocals of the scaled roots gives the roots in $x$ of
$$
 H_w(x)=\det\big((x-t)(I-wB)-D\big)
       =\det(xI-A-w(x-t)B)
$$
after adding $t$. Use fixed circles about the levels $\alpha>t$, excluding $t$ and the other levels. Then
$$
 wg(1/w)=\frac1{2\pi i}\oint \frac{\partial_x H_w(x)}{(x-t)H_w(x)}\,dx .
$$
The coefficient of $w^m$ in $\log(H_w/H_0)$ on those circles is $-(x-t)^mR_m(x)/m$. This follows by differentiating in $w$, expanding the inverse by a uniformly convergent geometric series and integrating back from $0$. Integrating by parts in $x$ around the circles now gives
$$
 g(z)=c_1 z+c_0-\sum_{k\ge0} q_k(t)z^{-k-1}.
 \tag{2}
$$
In particular the sign in (1) comes from the minus sign in the log series and the derivative of $(x-t)^{-1}$.

For a large fixed radius $T$, integrate $z^k g(z)$ along the diameter and the upper semicircle of radius $T$, both shifted up by $i\varepsilon$. Traverse the diameter from left to right. The integral vanishes. Let $\varepsilon\downarrow0$. Along the diameter $g$ is uniformly bounded by a dimension factor times the norm of $M$. Its imaginary part tends to the sum of positive imaginary parts of the eigenvalues at the boundary by continuity of the unordered roots. This is half the sum of absolute imaginary parts since $\mathrm{Tr}\,M(b)$ is real for real $b$. The real part of $g$ need not have a boundary value for this argument, as $\Im(b+i\varepsilon)^k$ tends uniformly to zero.

On the arc use (2) at a radius larger than its convergence radius. Every integer power except $z^{-1}$ integrates to a real number between the two real endpoints of the limiting arc. The remaining imaginary part is $-\pi q_k(t)$. For $b$ outside the spectral interval of $B$, $bI-B$ is definite, so the product defining $M(b)$ has real spectrum by similarity to a Hermitian matrix up to sign. Taking $T$ large enough proves
$$
 q_k(t)=\frac{1}{2\pi}\int b^k\sum_h |\Im\lambda_h(M(b))|\,db .
 \tag{3}
$$
This proves the claim using a bounded contour for each fixed cut. In particular, for every polynomial $G(b)=\sum_k G_k b^k$ nonnegative on the interval, $\sum_k G_k q_k(t)\ge0$.

## 2. The endpoint correction and the marked pencil

Let $P_\alpha$ project onto the $\alpha$ eigenspace and let $B_\alpha$ be the compression to that space. Write $c_{\alpha,r}$ for the coefficient of $(x-\alpha)^{-r-1}$ in $R_m$. The order is at most $m$, with
$$
 c_{\alpha,m-1}=\mathrm{Tr}(B_\alpha^m)
$$
because the leading term comes from choosing $P_\alpha/(x-\alpha)$ in every resolvent. Write $N=j+k+1$. From (1), the contribution of level $\alpha$ to $m\int_0^\infty t^j q_k(t)\,dt$ is
$$
 \sum_{r=0}^k c_{\alpha,r}\binom{k}{r}
       \int_0^\alpha t^j(\alpha-t)^{k-r}\,dt
 =
 \frac{\sum_{r=0}^{k+1} c_{\alpha,r}\binom Nr\alpha^{N-r}}
      {(k+1)\binom N{k+1}}
 -\frac{\alpha^j c_{\alpha,k+1}}{k+1}.
 \tag{4}
$$
For $r\le k$ this follows from the integer beta integral. The subtraction on the right removes the missing highest pole. In Lean one can assign each distinct level's coefficients to one index and zeros to its other indices, or split them with the same total.

The numerator summed over $\alpha$ equals the coefficient of $x^{-N-1}$ in $R_m(x)$ by partial fractions at infinity. To compute it use
$$
 \mathrm{Tr}\big((xI-A-sB)^{-1}B\big)
 =\sum_{m\ge1}s^{m-1}R_m(x)
 =\sum_{N\ge0} x^{-N-1}\mathrm{Tr}((A+sB)^N B).
$$
Both expansions converge near $(1/x,s)=(0,0)$ by the geometric series. The coefficient of $s^{k+1}$ in the last trace is
$\binom N{k+1}\mathcal A_{j,k+2}(A,B)$. Indeed, differentiate $\mathrm{Tr}((A+sB)^{N+1})$ in $s$ and divide by $N+1$. Cyclicity moves each marked $B$ to the last position. The normalization is $(k+2)\binom{N+1}{k+2}/(N+1)=\binom N{k+1}$. The trace is real for real $s$ by cyclicity.

Combining the expressions proves
$$
 M_{jk}=\int_0^\infty t^j q_k(t)\,dt+
 \sum_\alpha \alpha^j
 \frac{\mathrm{Tr}(B_\alpha^{k+2})-\sum_{i:a_i=\alpha} B_{ii}^{k+2}}
      {(k+1)(k+2)} .
 \tag{5}
$$
This is the array defined using the actual diagonal of $B$ in [WordMoments.lean](WordMoments.lean). In particular there is no need to assume simple spectrum. The correction vanishes if the basis diagonalizes each compression.

## 3. All four indices

Take $f(t)=(t-l)^\alpha(R-t)^\beta$ and $G(b)=(b-l)^\gamma(R-b)^\delta$ for a positive box containing both spectra. For the integral portion of (5), linearity gives the integral of $f(t)\sum_k G_k q_k(t)$. This is nonnegative by (3), since the sum vanishes outside the first spectral interval. The integrals exist by piecewise polynomiality. Values at the finitely many cuts on a level can be ignored.

For the correction, take the polynomial $J(b)=\sum_k G_k b^{k+2}/((k+1)(k+2))$. Then $J''=G$ and $J$ is convex on the box interval. Each block contributes
$$
 f(\alpha)\left(\mathrm{Tr}\,J(B_\alpha)-\sum_{i:a_i=\alpha}J(B_{ii})\right)\ge0
$$
by scalar Jensen with the squared entries of a diagonalizing unitary. The compression spectra lie in the same interval by the Rayleigh quotient. This proves every sign in (1) of [WordCriterion.md](WordCriterion.md), including the residual mixed degrees in [MixedReduction.lean](MixedReduction.lean). Together with the verified deductions this gives another written route to both BMV bounds. It makes no claim of independent review or an unconditional Lean proof.

## 4. Rational recurrence without eigenvalue computations

Order the indices above a fixed cut first and put
$$
 A-tI=\begin{pmatrix}P&0\\0&-Q\end{pmatrix},\qquad
 B=\begin{pmatrix}H&V\\V^*&K\end{pmatrix},
$$
with $P,Q$ positive diagonal. For large $z$ the upper spectral subspace of $M(z)$ is the graph of $Y(z)=X(z)P$ over the first block. Indeed the cluster projection for $wM(1/w)$ tends to the coordinate projection at $w=0$ by the resolvent contour formula. Projecting its first columns onto the first block gives an invertible matrix near zero, so the graph depends analytically on $1/z$ and tends to zero. Applying $M(z)$ to the graph and equating the lower block to $Y$ times the upper block gives
$$
 z(QX+XP)=V^*+KXP+QXH+QXVXP.
$$
The restriction on the upper coordinates is $P^{-1}(zI-H-VXP)$ so its trace is $z\mathrm{Tr}(P^{-1})-\mathrm{Tr}(P^{-1}H)-\mathrm{Tr}(VX)$. Therefore, with $X=\sum_{k\ge0} X_k z^{-k-1}$ and $\mathcal S(X)=QX+XP$,
$$
 \mathcal S(X_0)=V^*,\qquad
 \mathcal S(X_k)=KX_{k-1}P+QX_{k-1}H+
    \sum_{r+s=k-2}QX_rVX_sP,\qquad
 q_k(t)=\mathrm{Tr}(VX_k).
$$
The sum is empty at $k=1$. Each entry is divided by a fixed positive gap $a_i-a_j$ between opposite sides. This gives a second proof of degree at most $k$ on a gap. It also gives a concrete remaining algebraic question for formalization. Can one prove positivity of the scalar moments produced by this recurrence directly from $lI\le B\le RI$?

Run `python -I check_cut_moments.py` for the exact reconstruction audit. It checks 567 moments with $0\le j,k\le8$ across seven inputs, including a constant first spectrum, repeated levels with nondiagonal compressions and the real block representations of two complex Hermitian examples. The recurrence is interpolated on eleven open intervals and cross-checked at extra points. Three inputs need a nonzero correction. The 891 Bernstein signs in the second coordinate are sampled checks. These computations do not verify the complex analytic argument.

For a separate numerical test, run `python -B probe_cut.py` with NumPy. At the eleven gap midpoints the script computes the eigenvalues on the right of (3) and compares the 99 integrated moments to the recurrence. With NumPy 2.3.5 the largest absolute error divided by $\max(1,|q_k|)$ fell from $7.44\cdot10^{-6}$ at 8,192 cells to $4.80\cdot10^{-7}$ at 65,536 cells. At $z=600i$ the largest discrepancy between the selected eigenvalue sum and (2) through $k=8$, divided by $\max(1,|g(z)|)$, was $7.46\cdot10^{-16}$ or less. These are empirical errors without certified bounds.
