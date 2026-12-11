# Eventual refined BMV for every fixed matrix pair

**Theorem (written argument).** Let $A=e^H$, $B=e^K$ be any fixed finite positive definite matrices. There is a finite $N(A,B)$ such that for **all** positive $n,m$ with $n+m\ge N(A,B)$,
$$
\mathcal A_{n,m}(A,B)\ \ge\ \operatorname{Tr}\exp(nH+mK).
$$
The inequality is strict if $A,B$ do not commute. No spectral width, eigenvalue simplicity, or restriction on the proportion of letters is required. The threshold depends on the pair. This leaves the conjecture for arbitrary finite counts open.

The proof uses the positive measure of [Dinh, Le and Vuong, Theorem 3.1 and Proposition 4.1](https://arxiv.org/html/2610.31851v1), together with an inverse function in the complex upper half-plane. It supersedes the crossing hypothesis in [LongWords.md](LongWords.md) and [Crossings.md](Crossings.md). It does not need a generic perturbation of the pencil.

## 1. A compact set controlling the exponential rate

Remove a maximal orthogonal family of common eigenvectors, which contribute equally on both sides. In the noncommuting case a nonempty remaining block has no common eigenvectors. Work entirely on that block. Let $D=\sum_\alpha P_\alpha B P_\alpha$ where $P_\alpha$ project onto the eigenspaces of $A$. Form the compact set $S$ consisting of

* all pairs $(\alpha,\beta)$ where $\beta$ is an eigenvalue of $P_\alpha B P_\alpha$ on the corresponding eigenspace,
* the closed support of the positive planar measure $\zeta$ with density, for $a\notin\operatorname{spec}A$,
$$
 k(a,b)=\frac1{2\pi}\sum_j |\operatorname{Im}\lambda_j((B-bI)(A-aI)^{-1})|.
$$

This lies in the product of the two positive spectral intervals. The cited formula gives, for $m\ge2$,
$$
\mathcal A_{n,m}=\operatorname{Tr}(A^nD^m)+m(m-1)\int a^n b^{m-2}\,d\zeta(a,b).
$$
Consequently if $L=n+m\to\infty$ and $n/L\to p\in(0,1)$, its $L$th root tends to
$$M=\max_{(a,b)\in S} a^p b^q,\qquad q=1-p.$$
Indeed the factors $b^{-2}$ are bounded above and below, and any neighborhood of a maximizing point carries positive mass for the sum of $\zeta$ and the counting measure of the listed pairs. Uniform continuity of the weighted products gives the limit. We can interchange the two letters to ensure $p\le q$, using the set constructed in that order.

For $z$ in the upper half-plane $\mathbb H$, write each eigenvalue of $B+zA$ uniquely as $b+za$ with $a,b$ real. A normalized right eigenvector gives $a,b$ as expectations of $A,B$. In fact **$(a,b)\in S$**. For $a\notin\operatorname{spec} A$ this follows from the nonreal eigenvalue $-z$ of $(B-bI)(A-aI)^{-1}$ and continuity of the density there. If $a$ is an eigenvalue of $A$, take limits of nearby such points. The only extra case needed is a locally analytic branch $\lambda(z)$ on which $a$ is constant and equal to $\alpha\in\operatorname{spec}A$. Then $\lambda(z)-\alpha z$ is real and holomorphic, hence constant $\beta$. The determinant polynomial shows this affine eigenvalue persists identically. Taking normalized eigenvectors of $A+\epsilon B$ with eigenvalue $\alpha+\epsilon\beta$ as real $\epsilon\to0$, a convergent subsequence limits to an $\alpha$ eigenvector. Projection of the eigenvalue equation gives the compressed $B$ eigenvalue $\beta$. This exhausts the cases since after removing repeated factors the algebraic branches are locally analytic outside finitely many exceptional parameters, and all roots at an exceptional parameter are limits.

## 2. Scalar inversion

Fix $c>M$ and write $r=p/q\in(0,1]$, $f(t)=c^{1/q}t^{-r}$ with principal powers. For $z\in\mathbb H$, $a,b>0$, $b<f(a)$, the equation
$$
 zt+f(t)=za+b
$$
has exactly one solution $t\in\mathbb H$, counted with multiplicity. It is simple and depends holomorphically on $z$ and $w=za+b$ considered as the two complex parameters in $zt+f(t)=w$.

For the count, no positive real boundary root is possible since imaginary parts would give $t=a$ and then $f(a)=b$. On the negative ray approached from above the left side has negative imaginary part, unlike the right side. Zero and infinity are excluded locally uniformly in $z$ by the pole in magnitude at zero and the nonzero linear term at infinity. Thus the number of roots in $\mathbb H$ is constant as $z$ varies there, by the argument principle on truncated half-annuli with the upper boundary values of the power.

For clarity, all such upper roots stay uniformly away from zero and infinity even as $z$ varies throughout $\mathbb H$, provided $a,b$ range in fixed compact positive intervals. Indeed for $t=\rho e^{i\theta}$ with $0<\theta<\pi$, the sign of $\operatorname{Im} z$ in $z=(b-f(t))/(t-a)$ is the sign of
$$
 c^{1/q}\rho^{-r}\left(\rho\sin((r+1)\theta)-a\sin(r\theta)\right)-b\rho\sin\theta .
$$
When $\sin((r+1)\theta)\le0$ this is negative. Otherwise $\theta<\pi/(1+r)$, where both $\sin((r+1)\theta)/\sin(r\theta)$ and $\sin((r+1)\theta)/\sin\theta$ are bounded. Thus sufficiently small and sufficiently large $\rho$ are excluded. In particular as $z=iR$ tends to imaginary infinity all roots must approach $a$. The inverse function theorem applied to $t+z^{-1} f(t)=a+z^{-1}b$ gives exactly one nearby root,
$$t=a+(b-f(a))/z+O(|z|^{-2}),$$
in the upper half-plane for large $R$. This proves the count. Holomorphic dependence follows by simplicity on the open region specified by the inequalities for $a,b$.

## 3. A matrix inequality from the inverse

Let $g(z,w)$ be this inverse. By section 1 every eigenvalue $w$ of $B+zA$ is in its domain. Use the holomorphic functional calculus in $w$ to define
$$ X(z)=g(z,B+zA),\qquad z\in\mathbb H.$$
It is holomorphic, including at defective matrices. Locally one may integrate the resolvent against $g$ on fixed contours around the distinct eigenvalues. We claim that
$$ \operatorname{Im}X(z)=\frac{X(z)-X(z)^*}{2i}\ \ge0.$$

Here positive imaginary parts of eigenvalues alone would be insufficient. Instead use the real boundary. Near any real $s$, the finite-dimensional Rellich theorem for $B+sA$ provides a real-analytic unitary diagonalization. Its analytic continuation gives a holomorphic similarity $V(z)$, unitary at $s$, on a complex neighborhood, by the identity theorem. For nearby $z$ above the real axis, $X(z)$ is similar via that same $V(z)$ to a diagonal matrix of the scalar upper roots. These roots are uniformly bounded by section 2. Thus $X$ is bounded there and every limit matrix at $s$ has positive semidefinite imaginary part, since the limiting similarity is unitary. This applies even at $s=0$ and at multiple eigenvalues.

Near infinity use $u=1/z$ and the diagonalization of $A+uB$ at zero. On each analytic branch $\lambda(u)$ the upper root solves $t+u f(t)=\lambda(u)$. By the uniform bounds it approaches $\lambda(0)>0$, so it coincides with the unique local analytic solution. This extends $X$ across infinity with $X(\infty)=A$. In particular the scalar harmonic function $\operatorname{Im}\langle v,X(z)v\rangle$ has nonnegative boundary lower limits everywhere, including infinity. The minimum principle proves the claim for each $v$.

The functional equation $X+z^{-1}f(X)=A+z^{-1}B$ now gives
$$
 X(z)=A+z^{-1}(B-f(A))+O(|z|^{-2}).
$$
Taking $z=iR$ and passing to the limit in $R\,\operatorname{Im}X(iR)$ proves $B\le f(A)$. Finally let $c\downarrow M$. We have proved
$$
 \boxed{B\ \le\ M^{1/q}A^{-p/q}.}
$$

## 4. From the norm comparison to the trace bound

Let $C=M^{1/q}A^{-p/q}$. As in the last step of [Crossings.md](Crossings.md), $\log C-\log B$ is positive definite. Indeed the positive semidefinite integrands $(tI+B)^{-1}-(tI+C)^{-1}$ would all kill any vector in the kernel. Then $(C-B)(tI+B)^{-1}v=0$ for all $t>0$, and taking residues forces every nonzero $B$ spectral component of $v$ to be a common eigenvector. Hence
$$
 \exp\lambda_{\max}(pH+qK)<M.
$$

If a sequence of failing lengths tended to infinity, take a convergent subsequence of proportions. At an interior limit the $L$th root of the exponential trace tends to the left side, contradicting section 1. At a limit of zero or one use the [rare-letter estimate](LongWords.md#rare-letters), which has no simplicity hypothesis. This proves the theorem.

The result is pointwise in the fixed matrix pair. Allowing matrices to change with length could destroy the strict rate gap. The proof gives no license to pass from long words to short ones by subdivision.
