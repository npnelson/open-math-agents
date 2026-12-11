# Long words through a repeated top eigenvalue

The [inverse-function proof](AllLongWords.md) now handles all crossings. The argument here is an independent way to treat a single crossing.

Here $A,B>0$ are Hermitian, $H=\log A$, $K=\log B$. Remove an orthogonal maximal family of common eigenvectors throughout. On those one-dimensional summands the conjecture is an equality. Assume a nonempty remainder.

**Theorem.** The [eventual lower bound](LongWords.md) holds if the pencil $sA+B$ has at most one parameter $s>0$ with a repeated eigenvalue. In particular it holds for **every pair in dimension three**, with no simplicity or width assumption. The same conclusion holds blockwise on common reducing subspaces. The threshold on $n+m$ is pair dependent and uniform over positive $n,m$.

The one-crossing assumption can be weakened. The proof only needs the two tests in section 2 when the maximum of a weighted product occurs inside a nontrivial exposed segment. Repetitions away from the relevant eigenvalue branches are harmless.

## 1. Eigenvalue branches in the support

Use [Heinävaara's Theorem 1.4](https://arxiv.org/pdf/2310.03227) and the notation of [LongWords.md](LongWords.md). The following support observation includes eigenvalues other than the largest.

For a real analytic eigenvalue branch $\lambda(s)$ of $sA+B$ at $s>0$, the point
$$ (\lambda'(s),\lambda(s)-s\lambda'(s)) $$
belongs to the closed support of $\mu$. These are expectations of $A,B$ by differentiating in a normalized analytic eigenvector. At a multiple eigenvalue the possible analytic slopes, with multiplicities, are the eigenvalues of the compression of $A$ to its eigenspace, by projecting the differentiated equation onto that space. Here we use the finite-dimensional Rellich theorem for Hermitian analytic pencils.

Here are details of the support assertion. It suffices by continuity to take a small open interval on which the branch is separated from any distinct branches, allowing identical copies. Put $l=sx+y$. For real $\rho>0$ the projection formula gives
$$
\int l^2 e^{i\rho l}\,d\mu
=\sum_j\int_0^{\lambda_j(s)} u(1-u/\lambda_j(s))e^{i\rho u}\,du
=\sum_j \frac{1+e^{i\rho\lambda_j(s)}}{(i\rho)^2}+O(\rho^{-3}).
$$
The error is uniform on compact subintervals by integration by parts. Multiply by $(i\rho)^2 e^{-i\rho\lambda(s)}$ and integrate against nonnegative smooth compactly supported weights of integral one in $s$ and in $v\in(1,2)$, with $\rho=Rv$. The result tends to the positive multiplicity of the chosen branch as $R\to\infty$ by integration in $v$.

If the point at the parameter in question were outside the support, shrink the interval around that parameter. For every support point the phase $v(sx+y-\lambda(s))$ would have gradient in $(s,v)$ bounded away from zero on the chosen compact region. Indeed a stationary point requires both $x=\lambda'(s)$ and $sx+y=\lambda(s)$. The support is bounded. Repeated integration by parts in the gradient direction gives $O(R^{-3})$ before the factor $R^2$, uniformly after factoring out $(x+y)^2$, since $l/(x+y)$ and its $s$ derivatives are bounded for $x,y\ge0$. The factored weight is integrable by the quadratic moment formula. Thus the integral would tend to zero, a contradiction. Taking limits at isolated branch coincidences proves the claim.

## 2. Two tangent tests suffice

Fix $0<p<1$, $q=1-p$. Interchange the letters and invert the pencil parameter if necessary so $r=p/q\le1$. Let
$$
M=\max_{\operatorname{supp}\mu} x^p y^q,\qquad c>M,\qquad f(x)=c^{1/q}x^{-r}.
$$
The tangent lines to $f$ have the form $h(s)-s x$ where
$$
h(s)=c(s/p)^p q^{-q},\qquad f'(z_s)=-s,\qquad z_s=h'(s).
$$
Indeed $h(s)=\min_{x>0}(sx+f(x))$. Set $F_s=h(s)I-sA-B$. We will prove $B\le f(A)$.

If $F_s\ge0$ for some $s$, this follows by scalar convexity in functional calculus. Otherwise the largest eigenvalue divided by $h(s)$ has a minimum greater than one, attained in the interior since the ratio tends to infinity at both ends. On **every** analytic branch a stationary ratio $\lambda(s)/h(s)$ implies
$$
\lambda'(s)=p\lambda(s)/s,\qquad
(\lambda'(s))^p(\lambda(s)-s\lambda'(s))^q=c\lambda(s)/h(s).
$$
By section 1 its value is then at most $M/c<1$. Thus the top minimum must be a crossing, at $s_0$ say, with top eigenvalue $\lambda_0$ and eigenspace $P$. We use $P$ also for the projection. Write $Q=I-P$ and $D=PAP|_P$. In the decomposition $P\oplus Q$,
$$
A=\begin{pmatrix}D&J\\ J^*&A_Q\end{pmatrix},\qquad
B=\begin{pmatrix}\lambda_0 I-s_0D&-s_0J\\-s_0J^*&B_Q\end{pmatrix}.
$$

The two tests are parameters $s_1>s_0>s_2>0$ with the following properties. Put
$$
b_i=s_0-s_i,\qquad a_i=(\lambda_0-h(s_i))/b_i,\qquad
\ell_i(x)=b_i(x-a_i),\qquad z_i=z_{s_i}.
$$
Thus $z_1<z_2$. The required properties are

1. $a_1<a_2$ and the spectrum of $D$ lies strictly outside $[a_1,a_2]$.
2. The Schur complements of $P F_{s_i}P=\ell_i(D)$ in $F_{s_i}$ are positive semidefinite, or equivalently
$$
F_{s_i,QQ}\ \ge\ b_i J^*(D-a_i I)^{-1}J.
$$

To see why they exist for a single crossing, split the top branches by the signs of their ratio derivatives at $s_0$, with counts $k_+, k_-$, both positive. On the right the $k_+$ positive slopes of the ratio lie above the others. Their lines of expectation $s d+\lambda_0-s_0d$ stay strictly above $h(s)$ there by concavity of $h$ and $d>p\lambda_0/s_0>h'(s_0)$. On the left the $k_-$ negative slopes likewise stay above $h$ by applying the same argument to the reversed pencil with parameter $1/s$.

On the right, the branch of descending order $k_++1$ starts above one with decreasing ratio. It must pass below one before infinity, since it has no further crossing and cannot have a stationary ratio at or above one. Choose $s_1$ in that open region. Then $F_{s_1}$ has exactly $k_+$ negative eigenvalues. Its compression to $P$ already has $k_+$ negative eigenvalues and can be taken nonsingular by avoiding the finitely many intersections of strictly concave $h$ with fixed lines. Inertia additivity under Schur complementation proves test 2. The reversed pencil supplies $s_2$ with $k_-$ negative eigenvalues. Since $F_{s_i,PP}=\ell_i(D)$, each separates the two sets of slopes. Finally $\ell_i(x)\le\phi(x):=f(x)+s_0x-\lambda_0$, and $\phi(z_{s_0})<0$, so $a_1<z_{s_0}<a_2$. This proves test 1.

For dimension three, two distinct positive pencil parameters with repeated eigenvalues would give two matrices each a scalar plus a Hermitian matrix of rank at most one. Their rank-one parts have a nonzero common kernel, producing a common eigenvector of $A,B$. This is excluded on the remaining pair. Dimension two is immediate by the same reasoning for one repeated eigenvalue.

## 3. Cancelling the two Schur errors

For $0<r<1$ use the elementary Stieltjes representation
$$
 f(x)=\int_0^\infty\frac{d\nu(t)}{x+t},\quad
 d\nu(t)=c^{1/q}\frac{\sin\pi r}{\pi}t^{-r}dt .
$$
For $r=1$ use mass $c^{1/q}$ at zero. Define
$$
 U_i(x)=\int\frac{d\nu(t)}{(x+t)(z_i+t)^2}.
$$
The exact tangent remainder identity is $\phi(x)-\ell_i(x)=(x-z_i)^2 U_i(x)$. For each $t$, $(A+tI)^{-1}\ge P(D+tI_P)^{-1}P$ by completing a square in the variational formula for the inverse. Therefore $U_i(A)\ge P U_i(D) P$.

Let $w=x\oplus y$, with $x$ in $P$ and $y$ in $Q$. In a basis diagonalizing $D$, for an individual eigenvalue $d$ write $X=x_d$, $Y=(Jy)_d$. Using test 2 and then the remainder identity gives a lower bound on $\langle w,(f(A)-B)w\rangle$ by the sum over these coordinates of
$$
\ell_i(d)\left|X+\frac{Y}{d-a_i}\right|^2
+ U_i(d)\left|(d-z_i)X+Y\right|^2 .
$$
The coefficient of $|X|^2$ is $\phi(d)>0$ since at least one $\ell_j(d)>0$. Minimizing this real quadratic form over the complex variable $X$ leaves
$$
\frac{b_i(a_i-z_i)^2 U_i(d)}{(d-a_i)\phi(d)} |Y|^2 .
$$
Indeed the determinant is $\ell_i(d)U_i(d)$ times the squared determinant of the two linear forms. Neither lower bound by itself needs to be positive.

Put $c_i=|b_i|(a_i-z_i)^2$. If either vanishes its bound suffices. Otherwise $U_1(d)/U_2(d)$ is nonincreasing for $d>0$. It is the expectation of the decreasing function $((z_2+t)/(z_1+t))^2$ for the probability measure proportional to $d\nu(t)/((d+t)(z_2+t)^2)$. Increasing $d$ tilts it by an increasing function of $t$. The covariance of two oppositely monotone functions is nonpositive, as seen by taking two independent copies and multiplying their differences.

Choose $0<\theta<1$ so
$$
\theta c_1 U_1(z_{s_0})=(1-\theta)c_2 U_2(z_{s_0}).
$$
In the weighted average of the two bounds the numerator after factoring out $|Y|^2/\phi(d)$ is
$$
 -\frac{\theta c_1 U_1(d)}{d-a_1}
 +\frac{(1-\theta)c_2 U_2(d)}{d-a_2}.
$$
For $d>a_2$ the positive term has both the larger numerator and the smaller positive denominator. For $d<a_1$ the first term is positive and dominates in the same way. This proves $B\le f(A)$.

## 4. Strictness and conclusion

Letting $c\downarrow M$ gives $B\le C=M^{1/q}A^{-r}$. In fact $\log C-\log B$ is positive definite after removing common eigenvectors. Its integral representation has positive semidefinite integrands $(B+tI)^{-1}-(C+tI)^{-1}$. A vector in the kernel would give $(C-B)(B+tI)^{-1}v=0$ for all $t>0$. Taking the separate residues at the distinct negatives of the eigenvalues of $B$ yields $(C-B)P_jv=0$ for every spectral projection $P_j$ of $B$. Any nonzero $P_jv$ would be a common eigenvector of $B,C$ and thus of $A,B$.

Consequently $M>\exp\lambda_{\max}(pH+qK)$ at every interior proportion. The compactness and rare-letter arguments of [LongWords.md](LongWords.md) prove the theorem. The argument does not require placing the whole exposed segment in the support. Its use of the subleading branches is what permits a strict gap even if that segment has an unsupported interior.

The remaining geometric question for this proof is what to do if the branch of order $k_++1$ or $k_-+1$ switches again above the test level, so that no pair of the required inertia tests is available. The finite-length question is separate.
