# All planar thresholds for a sufficiently small ratio

**Written theorem.** Fix arbitrary finite positive definite matrices $A,B$. There is $r_*>0$, depending on the pair, such that
$$
 \Delta_r(u)=\mathcal W_{A,B}((x^r y-u)_+^2)
       -\operatorname{Tr}(A^{r/2}BA^{r/2}-uI)_+^2\ \ge0
 \quad(0<r<r_*,\ u\ge0).
$$
This proves the [planar comparison](FiniteMoments.md#4-a-planar-inequality-that-would-suffice) itself at this end, with no assumptions on multiplicities, gaps between different joint points, or proximity to commuting pairs. For the word inequality put the rarer letter first. The [previous rare-letter estimate](LongWords.md#rare-letters) concerned the exponential comparator directly.

We use the [pinching formula of Dinh, Le and Vuong](https://arxiv.org/html/2610.31851v1#S3), now pinching **at $B$**. In this note write
$$
 \mathcal W(g)=\sum_j g(d_j,\beta_j)+\int g_{xx}(x,y)\,d\mu(x,y),
$$
where $\beta_j$ are eigenvalues of $B$, the corresponding $d_j$ are eigenvalues of the compression of $A$ to each eigenspace, and $\mu$ is $\zeta_{B,A}$ in the coordinate order $(x,y)$ of $A,B$. It has a density and is supported in the product of their spectral intervals. This agrees with the other order on smooth functions by the trace identity on polynomials and approximation with two derivatives. For instance convolve a compactly supported smooth extension with a narrow Gaussian then use its Taylor polynomials on the rectangle. For the squared positive part in the theorem smooth the scalar function before passing to the limit in both orders. The second derivatives are bounded and converge off a graph of measure zero.

We can remove common eigenvectors one at a time since the gap is additive over orthogonal sums and vanishes in dimension one. If nothing remains there is equality. Work on the block without common eigenvectors, and let $\beta=\max\operatorname{spec}B$ on this block.

## 1. A strict logarithmic comparison

For $0\le u<\beta$ put $S=B-uI$, $h(y)=y(y-u)_+$. Then
$$
 \mathcal W(\log x\,h(y))>\operatorname{Tr}[(\log A)h(B)]. \tag{1}
$$
Only $x$ derivatives occur in our definition.

For $s\ge0$ write $R_s=(A+sI)^{-1}$. For $j=1,2$,
$$
 \mathcal W\left(\frac{(y-u)_+^j}{(x+s)^j}\right)
 =\operatorname{Tr}\left(R_s^{1/2} S R_s^{1/2}\right)_+^j. \tag{2}
$$
Here is a way to justify this identity even for the nonsmooth first power. For any polynomial $P$, the identity with $P((y-u)/(x+s))$ and $\operatorname{Tr}P(R_s^{1/2} S R_s^{1/2})$ follows by expanding the inverse in a geometric series, as in [FiniteMoments.md, section 3](FiniteMoments.md#3-a-different-obstruction-at-a-fixed-height). Concretely, expand around $l>\|A+sI\|$. For power $k\ge1$ the term of total order $a$ in the trace of $(R_s S)^k$ is $l^{-k}\binom{a+k-1}{a}$ times the word mean of $I-(A+sI)/l,S$ at counts $a,k$, by marking a copy of $S$. This is the scalar expansion inside $\mathcal W$, converging with two $x$ derivatives. Thus the identity holds for $C^2$ functions on the compact range, by polynomial approximation with derivatives.

Next approximate $t_+^j$ by smooth functions $P_\epsilon(t)$ equal to it outside $|t|\le\epsilon$, using a smooth cutoff multiplying $t^j$ from zero to one there. Then $P_\epsilon$, $t P_\epsilon'$ and $t^2 P_\epsilon''$ converge uniformly to their respective continuous extensions for the limiting function, with errors $O(\epsilon^j)$. These are exactly the combinations needed for the two $x$ derivatives by the chain rule. This proves (2).

Now
$$
 \operatorname{Tr}(R_s^{1/2} S R_s^{1/2})_+\le\operatorname{Tr} R_s S_+,
$$
by $S\le S_+$ and eigenvalue monotonicity. For the square,
$$
 \operatorname{Tr}(R_t^{1/2} S R_t^{1/2})_+^2
 \le\operatorname{Tr} R_t S_+ R_t S_+
 =\operatorname{Tr} R_t^2 S_+^2-\tfrac12\|[R_t,S_+]\|_{\rm HS}^2 .
$$
Integrate the second inequality from $t=s$ to infinity and use (2). The integrals converge with two $x$ derivatives, and the scalar weight becomes $(x+s)^{-1}$. Add $u$ times the first inequality. Since $h(y)=(y-u)_+^2+u(y-u)_+$, we have
$$
 \operatorname{Tr} R_s h(B)-\mathcal W\left(\frac{h(y)}{x+s}\right)
 \ge \frac12\int_s^\infty\|[R_t,S_+]\|_{\rm HS}^2\,dt>0.
$$
Indeed if $A$ commuted with $S_+$ it would preserve the top eigenspace of $B$ and there would be a common eigenvector. Integrate in $s$ using $\log x=\int_0^\infty((1+s)^{-1}-(x+s)^{-1})\,ds$ and $\mathcal W(h(y))=\operatorname{Tr}h(B)$. The subtracted integrals converge uniformly with two $x$ derivatives. This proves (1).

## 2. Thresholds away from the upper edge

For any sequence $r\downarrow0$, $u\to u_0\in[0,\beta)$, we claim
$$
 \lim\frac{\Delta_r(u)}{2r}
 =\mathcal W(\log x\,y(y-u_0)_+)
   -\operatorname{Tr}\left[(\log A)B(B-u_0 I)_+\right] > 0.
$$
For $g=(x^r y-u)_+^2$ the ordinary scalar difference quotient at the atoms has the asserted limit, even if $u_0$ is an eigenvalue. In the integral use
$$
 g_{xx}=2r^2 x^{2r-2}y^2\mathbf1_{x^r y>u}
  +2r(r-1)x^{r-2}y(x^r y-u)_+ . \tag{3}
$$
After division by $2r$ the limit is $-x^{-2}y(y-u_0)_+$ with a common bound. For the trace, use $C_r=B^{1/2} A^r B^{1/2}$, isospectral to the product comparator. The derivative of the trace is $2\operatorname{Tr}[(C_r-uI)_+ C_r']$, jointly continuous in $r,u$ by continuous functional calculus. This derivative formula follows by approximating the first derivative by polynomials and integrating. At $r=0$ both zeroth-order terms agree. This proves the claim by (1).

## 3. Thresholds approaching the upper edge

It remains to exclude a sequence with $u\to\beta$ and $\Delta_r(u)<0$. Such a sequence must have $u<\lambda_{\max}(C_r)$ by positivity of $\mathcal W(g)$ in the original order (differentiate twice in $y$). Write $P$ for the spectral projection of $B$ at $\beta$, $D=PAP$, $T=P(\log A)P$ on its range, and let $d_i,t_i$ be their respective eigenvalues in decreasing order. On every unit vector in this subspace scalar Jensen gives
$$
 \langle v,Tv\rangle<\log\langle v,Dv\rangle.
$$
Equality would give a common eigenvector. By compactness and the min-max principle, $t_i\le\log d_i-\gamma$ for some $\gamma>0$ and every $i$.

The top cluster of eigenvalues of $C_r$ is $\lambda_i=\beta+\beta r t_i+O(r^2)$. This follows from $C'_0=B^{1/2}(\log A)B^{1/2}$ by first-order perturbation on the isolated cluster, including repeated $t_i$. For example, conjugate by a unitary $e^{rK}$ with $K$ skew-Hermitian chosen to cancel the off-block derivative by dividing its entries by the nonzero gaps from $\beta$. The remaining error is $O(r^2)$ in norm. In particular $\beta d_i^r\ge\lambda_i+c r$ for a common $c>0$ eventually. Lower clusters give no trace contribution.

Put $D_r=(\beta-u)_++r$. The atomic sum in $\mathcal W(g)$ therefore exceeds the trace by at least $c' r D_r$ for a fixed $c'>0$. Indeed all top differences are nonnegative, and the leading one contributes at least $2cr(\lambda_1-u)+c^2 r^2$ since $u<\lambda_1$ and $(\beta-u)_+\le\lambda_1-u+O(r)$.

By (3) the negative part of $g_{xx}$ is bounded by a constant times $rD_r$, and is supported where $y\ge\beta-O(D_r)$ since $x^r=1+O(r)$ uniformly. This strip has $\mu$ mass tending to zero by absolute continuity. Consequently the integral can lose at most $o(rD_r)$, a contradiction. This controls the entire moving edge, including thresholds at distance $O(r)$ or less from the largest eigenvalue.

If the theorem failed, a sequence of negative gaps with $r\downarrow0$ would have bounded $u$ by $u<\lambda_{\max}(C_r)$ and hence a subsequential limit in $[0,\beta]$. Sections 2 and 3 exclude every such limit. The proof gives no lower bound on $r_*$ uniform over varying matrices and does not reach arbitrary intermediate ratios.
