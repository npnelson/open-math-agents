# A determinant proof of the positive planar projection

This note gives a separate derivation of the planar projection used in [General.md](General.md), §2. The statement and density are from [Dinh, Le and Vuong, Theorem 3.1](https://arxiv.org/html/2610.31851v1#S3). For related logarithmic determinant methods see [Heinävaara](https://arxiv.org/abs/2310.03227). The proof below uses a Cauchy weight before interchanging two ordinary real integrals. It does not assume the refined BMV inequality.

## 1. Two scalar identities

For a complex matrix $Z$ write $I(Z)=\sum_j|\operatorname{Im}\lambda_j(Z)|$, including algebraic multiplicities. For complex numbers $v,w$,
$$
 \lim_{T\to\infty}\int_{-T}^T \log\left|\frac{t+v}{t+w}\right|dt
 =\pi\left(|\operatorname{Im}v|-|\operatorname{Im}w|\right). \tag{1}
$$
Translating the real part of either root to zero changes the symmetric integral of its logarithm by $o(1)$, by cancellation of two intervals of fixed length at opposite ends. For the imaginary part use
$\frac12\int_{\mathbb R}\log(1+c^2/t^2)\,dt=\pi|c|$, by integrating $s/(t^2+s^2)$ for $0<s<|c|$ and using Tonelli.

For real $x$ and $R>0$ put $q_R(a)=R^2/(R^2+a^2)$. Then
$$
 \int_{\mathbb R}q_R(a)\log|a-x|\,da=\pi R\log|iR-x| . \tag{2}
$$
In $a=R\tan\theta$, the logarithm splits into $\log|iR-x|$, a translated $\log|\sin\theta|$ and $-\log|\cos\theta|$. The last two integrals over a period cancel.

## 2. A weighted identity

Let $A,S$ be arbitrary finite Hermitian matrices and let $D=\sum_\alpha P_\alpha S P_\alpha$ be the pinching of $S$ in the eigenspaces of $A$. Define, almost everywhere,
$$
 f(a,t)=\log|\det(S+t(A-aI))|-\log|\det(D+t(A-aI))| .
$$
At null exceptional sets assign any finite value. We justify absolute integrability of $q_R f$ on the real plane in §3. Consequently the two integration orders agree.

First fix $a\notin\operatorname{spec} A$. Factor both determinants as polynomials in $t$. Their leading coefficients cancel. The roots for $D$ are real, by simultaneous diagonalization. Formula (1) gives
$$
 \int_{\mathbb R} f(a,t)\,dt=\pi I\big(S(A-aI)^{-1}\big).
$$
After summing over roots the integral is absolutely convergent for almost every $a$ by §3. The leading $1/t$ terms also cancel directly since $\operatorname{Tr}((S-D)(A-aI)^{-1})=0$.

Now fix $t\ne0$. The two matrices $A+S/t$ and $A+D/t$ have real eigenvalues. Apply (2) to each, cancel the identical factors of $|t|$, and integrate in $t$ by (1), once more cancelling the common leading coefficient. Fubini gives the exact identity
$$
 \int_{\mathbb R}q_R(a)\,I\big(S(A-aI)^{-1}\big)\,da
 =\pi R\left[I\big(S(A-iRI)^{-1}\big)-I\big(D(A-iRI)^{-1}\big)\right]. \tag{3}
$$
On the left take $R\uparrow\infty$ by monotone convergence. On the right $R(A-iRI)^{-1}\to iI$. Eigenvalue multisets depend continuously on the matrix, including at repeated eigenvalues. Thus the right side tends to $\pi(\operatorname{Tr}|S|-\operatorname{Tr}|D|)$. As the two traces without absolute values agree, this proves
$$
 \int_{\mathbb R}\frac{1}{2\pi} I\big(S(A-aI)^{-1}\big)\,da
 =\operatorname{Tr}S_+ - \operatorname{Tr}D_+. \tag{4}
$$

## 3. Why Fubini applies

All constants below may depend on the fixed matrices and $R$. For $0<|t|\le1$, write $f$ as a difference of sums of logarithms of distances from the eigenvalues of $A+S/t$ and $A+D/t$. The common term $d\log|t|$ cancels. The negative parts are bounded in weighted $L^1$ by integrating $-\log|a-x|$ over $|a-x|<1$ for each root $x$. The positive parts are bounded by $\log(1+|a|)+\log(1+|x|)$, and $|x|=O(1+1/|t|)$. This gives $O(1+|\log|t||)$, integrable at zero. The same argument bounds every compact range away from zero.

For large $|t|$ order the two lists of roots in $a$. Corresponding roots differ by $O(t^{-2})$. To see this in the presence of repeated eigenvalues, use the skew-Hermitian matrix $K$ with off-block entries $K_{\alpha\beta}=P_\alpha S P_\beta/(\beta-\alpha)$ for distinct eigenvalues and zero diagonal blocks. Then $[K,A]=S-D$. For real $\epsilon$,
$$
 e^{\epsilon K}(A+\epsilon D)e^{-\epsilon K}
       =A+\epsilon S+O(\epsilon^2)
$$
in operator norm. Apply the Hermitian min-max eigenvalue bound with $\epsilon=1/t$.

For bounded $x,y$ with $0<\delta=|x-y|\le1/2$,
$$
 \int q_R(a)\left|\log|a-x|-\log|a-y|\right|\,da
       =O\big(\delta(1+|\log\delta|)\big).
$$
Indeed on $|a-x|\le2\delta$ substitute $a=x+\delta v$ and integrate the absolute log ratio over $|v|\le2$. Elsewhere the difference is bounded by $2\delta/|a-x|$. Integrate to radius one and use the integrability of $q_R$ beyond that radius. The case $x=y$ is zero. Summing this estimate over the paired roots gives $O((1+\log |t|)/t^2)$, proving the asserted absolute integrability. Dropping the Cauchy weight before the interchange would invalidate this argument.

## 4. Recovering the projection

For Hermitian $A,B$ set $D_B=\sum_\alpha P_\alpha B P_\alpha$ and
$$
 k(a,b)=\frac1{2\pi}I((B-bI)(A-aI)^{-1})
$$
off the vertical eigenvalue lines and zero there. This is measurable by continuity away from those lines. It vanishes outside the two spectral intervals since a product of a definite Hermitian matrix and a Hermitian matrix has real spectrum. For $S=B-bI$ formula (4) gives its $a$ marginal at every $b$, which is bounded and compactly supported. Thus $k$ is nonnegative and integrable.

For any real $s$, replacing $B$ by $B+sA$ and $b$ by $b+sa$ adds $sI$ to the quotient, preserving $I$. Hence the pushforward of $k(a,b)\,da\,db$ under $v=sa+b$ has density
$$
 \operatorname{Tr}(B+sA-vI)_+ - \operatorname{Tr}(D_B+sA-vI)_+ .
$$
The latter vanishes outside the spectral interval of $B+sA$ by pinching and trace preservation. Integrating a twice continuously differentiable scalar function's second derivative against this density and using Taylor's formula with integral remainder gives
$$
 \operatorname{Tr}h(sA+B)=\operatorname{Tr}h(sA+D_B)+
       \int h''(sa+b) k(a,b)\,da\,db .
$$
Scaling handles either sign of the coefficient of $B$, with its square multiplying the integral. The coefficient zero case is immediate. This gives the positive planar projection, including the support needed by the smoothing argument. It does not compare the measures at two different inputs.

This derivation is written mathematics. Its full formalization in Lean remains open.
