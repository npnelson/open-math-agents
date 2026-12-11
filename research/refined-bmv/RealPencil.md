# An exact real integral test for all finite counts

This reformulation has only a one-dimensional integral of traces of functions of Hermitian matrices. It uses no density evaluations at poles, no derivative of an eigenvector and no simplicity hypothesis. I have not proved the sign of the resulting integral for arbitrary inputs.

Use the notation of [FiniteMoments.md](FiniteMoments.md), with $0<r\le 1$ (choose the smaller count first for the desired bound). For a scalar test function $h$, abbreviate
$$
 \mathcal W(h)=\sum_i h(a_i,b_i)+\int h_{bb}(a,b) k(a,b)\,da\,db.
$$
This gives the word mean on monomials. For $h=(a^r b-u)_+^2$ this is precisely the quantity to compare with $\operatorname{Tr}(C-uI)_+^2$ for $C=A^{r/2}BA^{r/2}$. Write $S_s=sA+B$. By the [pinching measure formula of Dinh, Le and Vuong](https://arxiv.org/html/2610.31851v1#S3),
$\mathcal W(h(sa+b))=\operatorname{Tr}h(S_s)$ for smooth one-variable tests. As usual $v_+=\max(v,0)$.

## 1. A scalar inverse and a real kernel

For $s,c,w>0$ let
$$ h_c(s)=\min_{x>0}(s x+c x^{-r}),\qquad x_*=(r c/s)^{1/(1+r)}. $$
If $0<w<h_c(s)$ let $t$ be the upper half-plane solution of
$$
 s t+c t^{-r}=w
$$
on the principal branch. Put
$$
 K_c(s,w)=\operatorname{Im}(t^{1+r})/[\pi(1+r)],
$$
and put $K_c=0$ for $w\ge h_c(s)$.

This root is unique. For $t=\rho e^{i\theta}$ the imaginary equation gives $\rho^{1+r}=c\sin(r\theta)/(s\sin\theta)$. The real equation then gives $w=s\rho\sin((1+r)\theta)/\sin(r\theta)$, so $0<\theta<\pi/(1+r)$. As $\theta$ increases, $w$ decreases from $h_c(s)$ to zero. In fact its derivative cannot vanish, since $dt/d\theta\ne0$ and $s-rc t^{-1-r}$ is nonzero there. This proves the claim, and $K_c\ge0$.

For every $a,b>0$ we have the scalar identity
$$
 (c-a^r b)_+=\int_0^\infty K_c(s,sa+b)\,ds.
$$
When $c\le a^r b$ the line $sa+b$ lies above $h_c(s)$ everywhere. Otherwise apply the [scalar inverse in AllLongWords.md](AllLongWords.md#2-scalar-inversion) with $f(t)=c t^{-r}$ to $zt+f(t)=za+b$. The function $G(z)=t(z)^{1+r}/(1+r)$ is holomorphic above the real axis and bounded there. Its expansion at infinity is
$$
 G(z)=a^{1+r}/(1+r)+(a^r b-c)/z+O(z^{-2}).
$$
The boundary imaginary part is zero for $s<0$ since both terms $s t$ and $c t^{-r}$ would have negative imaginary part at an upper root. The uniform angular bound from the scalar inverse excludes the negative real ray. At $s>0$ the boundary imaginary part is $\pi K_c(s,sa+b)$ by uniqueness when $sa+b<h_c(s)$ and absence of any upper root otherwise. These boundary limits follow by compactness of the roots. Integrate $G(z)-G(\infty)$ around an upper semicircle, first with the diameter just above the real axis and then taking limits by boundedness. Taking imaginary parts proves the identity.

For direct evaluation, set $P_u(s,w)=2\int_0^u K_c(s,w)\,dc$. When $w<h_u(s)$ let $t$ be the upper root at $c=u$. The substitution $c=t^r(w-st)$ gives
$$
 P_u(s,w)=\frac{2}{\pi(1+r)}
 \operatorname{Im}\left(\frac{rw\,t^{2r+1}}{2r+1}
              -\frac{s\,t^{2r+2}}{2}\right).
$$
The lower endpoint at which the roots first cease to be real has zero imaginary part. Put $P_u=0$ if $w\ge h_u(s)$.

## 2. The matrix identity

The preceding scalar formula gives $(u-a^r b)_+^2=\int_0^\infty P_u(s,sa+b)\,ds$. To apply $\mathcal W$, first convolve both sides in $b$ with a smooth approximate identity of sufficiently small support. On the compact positive spectral rectangle, slightly enlarged, the contributing $s$ lie in a fixed compact subset of $(0,\infty)$ since $h_u(s)$ is a constant times $s^{r/(1+r)}$. Use the smooth pinching formula, then pass to the limit. On the density side the second derivatives are bounded by $2a^{2r}$ and converge off the graph $b=u a^{-r}$, a null set. On the trace side use continuity of $P_u$ and bounded convergence. Thus
$$
 \mathcal W((u-a^r b)_+^2)=\int_0^\infty\operatorname{Tr}P_u(s,S_s)\,ds.
$$

Let $\Delta_r(u)=\mathcal W((a^r b-u)_+^2)-\operatorname{Tr}(C-uI)_+^2$. The constant and linear moments match, since $\mathcal W(a^r b)=\operatorname{Tr}(A^r B)$. Hence
$$
\boxed{\displaystyle
 \Delta_r(u)=\Delta_r(0)+\operatorname{Tr}(uI-C)_+^2-
 \int_0^\infty\operatorname{Tr}P_u(s,S_s)\,ds .}
$$
In an $A$ eigenbasis with eigenvalues $\alpha_i$,
$$
 \Delta_r(0)=\sum_{i,j}|B_{ij}|^2\left[
 \int_0^1 ((1-t)\alpha_i+t\alpha_j)^{2r}\,dt-(\alpha_i\alpha_j)^r\right]\ge0 .
$$
For integer exponents on $a$ the formula follows by counting the gap between two copies of $B$, then use polynomial approximation for $a^{2r}$ in $\mathcal W(a^{2r}b^2)$. Jensen for the exponential and concavity of the logarithm give the sign.

For $r=1$ this reduces, by $s=e^{2v}$, to
$$
 \Delta_1(u)=\frac{\|[A,B]\|_{\rm HS}^2}{3}+\operatorname{Tr}(uI-C)_+^2
 -\frac{1}{6\pi}\int_{\mathbb R}\operatorname{Tr}
 L_v(4uI-L_v^2)_+^{3/2}\,dv,\qquad L_v=e^v A+e^{-v}B.
$$

## 3. Exact scope

Nonnegativity of $\Delta_r(u)$ for all $u\ge0$ would prove the planar comparison. More precisely, for $n=rm$ and integer $m>2$,
$$
 \mathcal A_{n,m}-\operatorname{Tr}C^m
 =\frac{m(m-1)(m-2)}{2}\int_0^\infty u^{m-3}\Delta_r(u)\,du.
$$
The sign of each moment suffices. For $m=2$ use $\Delta_r(0)$ directly. The original exponential target allows the additional nonnegative difference $\operatorname{Tr}C^m-\operatorname{Tr}\exp(n\log A+m\log B)$. Equivalently one can replace $C$ throughout the definition of the threshold gap and its trace terms by $E=\exp(r\log A+\log B)$, using the additional linear term $-2u\operatorname{Tr}(C-E)$ in the formula because the linear moments then need not agree.

## 4. An exact obstruction to one monotonicity argument

A tempting approach would deform the pair while fixing $C$ and ending at a commuting limit. Put
$$
 A_t=A(I+tA)^{-1},\qquad B_t=(I+tA)^{r/2}B(I+tA)^{r/2}.
$$
Then $A_t^{r/2}B_t A_t^{r/2}=C$. The mean tends to $\operatorname{Tr}C^m$ as $t\to\infty$ since one can rescale the two letters by $t,t^{-r}$ without changing the mean. However, the mean can initially increase.

Let $W_{i,j}$ be the unnormalized sum of words and $S_{i,j}=W_{i,j}/\binom{i+j}{i}$. Differentiation at zero and cyclicity give
$$
 n(\operatorname{Tr}AB S_{n,m-1}-\operatorname{Tr}A^2 S_{n-1,m}).
$$
Here the two terms coming from $(AB+BA)/2$ agree in trace against $S_{n,m-1}$ since $AB-BA=[A,B]$ and $S_{n,m-1}$ is proportional to a coefficient of $(zA+B)^{n+m-1}$, whose trace against $[A,zA+B]$ vanishes. By the first-letter recurrence the derivative is nonpositive exactly when
$$
 (n+m)\operatorname{Tr}A^2 W_{n-1,m}-n\operatorname{Tr}A W_{n,m}\ge0 .
$$
For $n=7,m=15$ and
$$
 A=\operatorname{diag}(1000,18,127),\quad
 B=\begin{pmatrix}177&15&52\\15&934&-241\\52&-241&117\end{pmatrix},
$$
the left side is
$$ -23133680502569601298707032955415313383423587880356822335497697822 .$$
The leading principal minors of $B$ are $177,165093,6134048$. Run `python -B check_deformation.py` for exact integer verification. The failed sign concerns this particular path. Neither the tail comparison nor the moment inequality follows or fails from this calculation.

## 5. Numerical diagnostics

Run `python -B probe_tail.py` in this directory with NumPy. The direct two-by-two test integrates the conditional semicircle density at fixed $x$ analytically in $y$, then uses quadrature in $x$. It compares this with the fractional-power formula in section 2, bisecting the upper-root angle and integrating in $\log s$. On a complex Hermitian example with four ratios and six thresholds the maximum absolute difference was $2.57\cdot10^{-8}$ or less.

For the equal-count search the code divides the real $v$ axis at positive real roots $z=e^v$ of $\det(z^2 A-2\sqrt u\,zI+B)=0$. Between successive roots it uses a cosine change of variables followed by Gauss–Legendre quadrature. With NumPy 2.3.5 and seed 2764, among 10,800 real symmetric examples in dimensions three through five, 91 passed the negative flag cutoff at order 18, seven survived at order 52, and zero met the final two tolerances at order 160. The last test includes a lower-tail-relative tolerance in addition to the commutator-relative cutoff. These checks do not provide rigorous error bounds or exclude a negative gap.
