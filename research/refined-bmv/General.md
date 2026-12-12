# The lower bound for refined BMV by a shifted power in the real integral

**Status.** Candidate general proof for mathematical review, revised 12 December 2026. An AI referee reviewed the earlier draft and proposed the improved estimate in (11). The new real-variable and determinant arguments have not received independent review. The [full lower bound](RefinedBMV.lean) is now proved locally in Lean. Independent mathematical review remains pending. The core argument is also recorded on the [Left to Solve desk](https://lefttosolve.com/api/desk/board?problem=refined-bmv-general-lower-bound&since=2398706) in notes #2398931, #2398946 and #2398961, with the quantitative corollary in #2399624 and its improvement in #2400274.

**Lean route.** [PowerProof.md](PowerProof.md) gives the version of §§2–4 checked in Lean from the ordinary power identity (P). It derives the line measures and handles possible mass at the cutoff. [PowerClosure.lean](power-review/PowerClosure.lean) now proves (P) from the algebraic cut signs. [Quantitative.md](Quantitative.md) adds a strictly increasing family of finite corrections for noncommuting generators.

**Short reading route.** Read §§1–2, [the real-variable proof of (3) by beta integrals](BetaHinge.md), then §§4–7. This route avoids the sector equation. [LogProjection.md](LogProjection.md) gives a separate determinant derivation of the planar theorem cited in §2. The two alternatives may be checked independently.

## 1. Statement and the change of weight

Let $A,B$ be positive definite complex matrices of any common finite size. For positive integers $n,m$ write $\mathcal A_{n,m}$ for the mean real trace over the $\binom{n+m}{n}$ words with exactly $n$ copies of $A$ and $m$ copies of $B$. We prove, **with the smaller count first**,
$$
 \boxed{\displaystyle
 \mathcal A_{n,m}(A,B)\ \ge\
 \operatorname{Tr}\big((A^{n/(2m)} B A^{n/(2m)})^m\big)
 \ \ge\ \operatorname{Tr}\exp(n\log A+m\log B),\qquad 1\le n\le m.} \tag{1}
$$
Interchanging the letters proves the required exponential inequality for all counts. The first inequality extends by continuity to positive semidefinite inputs. The product estimate here is asserted only in the order $n\le m$.

The new step is to use the real integral for a different test. For $m\ge2$ put
$$
 r=\frac n{m-1},\qquad T=A^{-r},\qquad C=A^{r/2} B A^{r/2}.
$$
Instead of using $(a^{n/m}b-u)_+^2$, use $a^{-r}(a^r b-u)_+^2$. Its moment still gives $a^n b^m$. The extra factor makes the **lower** squared tail decreasing in the Loewner order of $B$. Truncating $C$ at $u$ then bounds the upper tail by a quadratic form. Its off-diagonal terms have a favorable sign for $n<m$. For $n=m$ the sign reverses, and a quantitative use of Araki–Lieb–Thirring absorbs the error.

## 2. The word functional

Use [Dinh, Le and Vuong, Theorem 3.1 and Proposition 4.1](https://arxiv.org/html/2610.31851v1#S3). In a common eigenbasis of $A$ and the pinching of $B$ at $A$, denote their eigenvalue pairs by $(a_i,b_i)$, counting multiplicity. There is a finite positive measure $\zeta_{A,B}$ with a density on the product of the two spectral intervals such that
$$
 \mathcal W_{A,B}(g)=\sum_i g(a_i,b_i)+\int \partial_b^2g(a,b)\,d\zeta_{A,B}(a,b)
$$
satisfies
$$
 \mathcal W_{A,B}(h(sa+b))=\operatorname{Tr}h(sA+B),\qquad
 \mathcal W_{A,B}(a^j b^k)=\mathcal A_{j,k}(A,B).
$$
The first identity holds for $C^2$ tests. The second follows by coefficient comparison for powers. The aggregate word trace is real by reversal of the words. We abbreviate the functional by $\mathcal W$ when the pair is understood. We also use it on tests that are continuously differentiable in $b$ with bounded piecewise continuous second derivatives. Use right second derivatives at jumps. This gives a linear rule on the span of our tests, nonnegative for nonnegative tests convex in $b$. Section 4 verifies the needed extension of the projection calculation.

For any continuous $h$ of the first coordinate, in an $A$ eigenbasis,
$$
 \mathcal W(h(a)b^2)=\sum_{i,j}|B_{ij}|^2\int_0^1 h((1-t)a_i+t a_j)\,dt . \tag{2}
$$
Indeed for $h(a)=a^k$ mark one of the two $B$ positions in a word and rotate to it. The gap to the other $B$ is uniform on $0,\ldots,k$ because each gap has the same number $k+2$ of linearizations with the marked position. Thus the coefficient of $|B_{ij}|^2$ is $\sum_{l=0}^k a_i^l a_j^{k-l}/(k+1)$, equal to the integral. Uniform polynomial approximation gives (2). Also $\mathcal W(b)=\operatorname{Tr}B$ and $\mathcal W(h(a))=\operatorname{Tr}h(A)$ directly.

## 3. A positive real integral for a scalar hinge

The proof here and the one in [BetaHinge.md](BetaHinge.md) give independent choices of a nonnegative kernel. Either choice suffices. Only use a single choice throughout §4.

Fix $u,r>0$. This step includes $r>1$. We prove for every $a,b>0$
$$
 (u-a^r b)_+=\int_0^\infty K_u(s,sa+b)\,ds,\qquad K_u\ge0. \tag{3}
$$
For $s>0$ let $h_u(s)=\min_{x>0}(sx+u x^{-r})$. The minimizer is $x_*=(ru/s)^{1/(1+r)}$, so $h_u(s)$ is a positive constant times $s^{r/(1+r)}$. For $w\ge h_u(s)$ put $K_u(s,w)=0$. For $0<w<h_u(s)$ let $t$ solve
$$
 st+u t^{-r}=w,\qquad 0<\arg t<\frac{\pi}{1+r}.
$$
Use principal powers and set $K_u(s,w)=\operatorname{Im}(t^{1+r})/(\pi(1+r))$. This is positive. The root in the stated sector is unique. With $t=\rho e^{i\theta}$,
$$
 \rho^{1+r}=\frac{u\sin(r\theta)}{s\sin\theta},\qquad
 w=s\rho\frac{\sin((1+r)\theta)}{\sin(r\theta)} .
$$
As $\theta$ increases, $w$ goes from $h_u(s)$ to zero. Its derivative cannot vanish in the open interval because $dt/d\theta\ne0$ and $s-ru t^{-1-r}\ne0$. This proves existence and uniqueness there, and continuity of $K_u$ for $s,w>0$, including the cutoff.

If $b\ge u a^{-r}$, then $sa+b\ge h_u(s)$ and (3) is immediate. Otherwise, for $\operatorname{Im}z>0$ consider
$$
 zt+u t^{-r}=za+b \tag{4}
$$
in the **same sector**. For any root the sign of $\operatorname{Im}z$ is the sign of
$$
 u\rho^{-r}\big(\rho\sin((1+r)\theta)-a\sin(r\theta)\big)-b\rho\sin\theta ,
$$
by solving (4) for $z$. This excludes the upper boundary ray. For an interior root the expression must be positive. Dropping one negative term at a time and using the decrease of $\sin x/x$ on $(0,\pi)$ gives
$$
 \frac{ar}{1+r}\ <\ a\frac{\sin(r\theta)}{\sin((1+r)\theta)}
 <\rho,\qquad
 \rho^r<\frac{u\sin((1+r)\theta)}{b\sin\theta}<\frac{(1+r)u}{b}.
$$
Thus a single truncated sector, with radii strictly outside these bounds, suffices for all $z$ in the upper half-plane. There is no root on the positive real boundary since imaginary parts would force $t=a$, then $b=u a^{-r}$. Thus the number of roots counted with multiplicity is constant by the argument principle on a truncated sector. By (4) every root satisfies $t-a=(b-u t^{-r})/z=O(1/|z|)$ uniformly. The implicit function theorem in $1/z$ gives exactly one nearby root
$$
 t=a+(b-u a^{-r})/z+O(z^{-2})
$$
which lies in the sector for large $R$. There is therefore one simple root everywhere, holomorphic in $z$. The same bounds and uniqueness near $a$ give the expansion uniformly near infinity in the upper half-plane.

Now $G(z)=t(z)^{1+r}/(1+r)$ is bounded and holomorphic, with
$$
 G(z)=\frac{a^{1+r}}{1+r}+\frac{a^r b-u}{z}+O(z^{-2}).
$$
At real $s<0$ both $st$ and $u t^{-r}$ have negative imaginary part for an interior root, so the boundary imaginary part of $G$ is zero. At $s>0$ the boundary imaginary part is $\pi K_u(s,sa+b)$. Indeed all subsequential limits solve the limiting equation on the closed sector by compactness. The upper ray cannot occur for finite $s$ by the strict sign computed above. A positive real root is impossible below the cutoff, and an interior root is impossible at or above it. Even when there are two real roots, both give imaginary part zero.

Integrate $G-G(\infty)$ along the diameter from $-R+i\varepsilon$ to $R+i\varepsilon$, then along $i\varepsilon+R e^{i\theta}$ for $0\le\theta\le\pi$. The arc integral is $i\pi(a^r b-u)+O(R^{-1})$ uniformly for $0<\varepsilon\le1$ by the expansion. Take imaginary parts first. At fixed $R$ let $\varepsilon\downarrow0$ by bounded convergence on the diameter, then let $R\to\infty$. The contribution of the diameter tends to $\pi\int_0^\infty K_u(s,sa+b)\,ds$, proving (3). No limit of the real part is needed. The single boundary point $s=0$ is immaterial.

### A direct proof on the active interval

There is also a shorter way to establish (3), using only the real-slope roots already constructed. Suppose $b<u a^{-r}$. The function $h_u(s)-sa-b$ is strictly concave, is negative at zero and for large $s$, and has positive maximum $u a^{-r}-b$ at $s_0=ru a^{-1-r}$. Thus the active interval is $(l,h)$ with $0<l<s_0<h$. In its interior the simple sector root $t(s)$ is differentiable by the implicit function theorem. The two angular formulas above show that $t$ extends continuously to $[l,h]$. Indeed any limit of the angles at a cutoff must be zero by the strict decrease of the formula for $w$ at fixed $s$. Then $t(l)=x_*(l)>a$ and $0<t(h)=x_*(h)<a$.

Put $P(t)=t^{1+r}/(1+r)$, $c=u-ba^r$. The function $(t^r-a^r)/(t-a)$ has a removable singularity at $a$ and a holomorphic primitive $G$ on the slit plane, with real differences on the positive axis. Consider
$$
 H(s)=sP(t(s))+c\log(-i(t(s)-a))-bG(t(s)).
$$
The logarithm is principal. Its argument lies in the right half-plane in the interior, with nonzero purely imaginary endpoints, so $H$ is continuous on the closed interval. The coefficient of $t'(s)$ in the derivative is
$$
 s t^r+\frac{c-b(t^r-a^r)}{t-a}
 =s t^r+\frac{u-bt^r}{t-a}=0
$$
by the root equation. Hence $H'(s)=P(t(s))$ on the open interval, with continuous extension of this derivative to both ends. The logarithm's imaginary part changes from $-\pi/2$ to $\pi/2$. All other endpoint differences are real. The fundamental theorem of calculus gives
$$
 \int_l^h K_u(s,sa+b)\,ds=\frac{\operatorname{Im}(H(h)-H(l))}{\pi}=u-ba^r .
$$
This argument requires no derivative of $t$ at either endpoint. The [Lean proof of the interval identity](HingeInverse.lean) assumes a continuous lifted branch solving the equation with the indicated signs and endpoint ordering. It derives interior differentiability. It constructs a primitive after lifting by $w=\sqrt t$. A compact arc with $\operatorname{Re} w>0$ fits in a disk $|w-C|<C$ with sufficiently large real $C$, since $|w|^2/(2\operatorname{Re} w)$ is bounded. This also covers sector angles larger than $\pi/2$.

## 4. Loewner monotonicity and clipping

Define, with $A,r,u$ fixed,
$$
 F_\pm(B)=\mathcal W_{A,B}\big(a^{-r}(\pm(a^r b-u))_+^2\big).
$$
Each is nonnegative. The key claim is
$$
 0<B_0\le B\quad\Longrightarrow\quad F_-(B)\le F_-(B_0). \tag{5}
$$
Integrating (3) in the second variable from $b$ to infinity gives
$$
 a^{-r}(u-a^r b)_+^2=\int_0^\infty J_u(s,sa+b)\,ds,\qquad
 J_u(s,w)=2\int_w^\infty K_u(s,l)\,dl .
$$
The scalar function $J_u(s,\cdot)$ is nonincreasing. Applying the projection formula gives
$$
 F_-(B)=\int_0^\infty\operatorname{Tr}J_u(s,sA+B)\,ds .
$$
Here are details justifying the projection even at the cutoff. For $\delta>0$ let $P_\delta f(w)=\delta^{-1}\int_0^\delta f(w+v)\,dv$. Apply $P_\delta$ twice in $b$ to the scalar identity above. On the right this acts on $J_u(s,\cdot)$ in $w$. For any continuous $f$ on the positive half-line,
$$
 (P_\delta^2 f)''(w)=\frac{f(w+2\delta)-2f(w+\delta)+f(w)}{\delta^2}.
$$
Thus $P_\delta^2J_u(s,\cdot)$ is $C^2$. Only slopes satisfying $s\lambda_{\min}(A)+\lambda_{\min}(B)<h_u(s)$ can contribute on either side, because the averages translate to the right. They lie in a fixed compact subinterval of $(0,\infty)$ since $h_u(s)$ is proportional to $s^{r/(1+r)}$. For the beta kernel the cutoff is the same, namely $h_u(s)=(uDs^r)^{1/(1+r)}$ in the notation of [BetaHinge.md](BetaHinge.md). For fixed $\delta$ the averages and both derivatives are bounded on the required compact sets. Fubini and the smooth projection rule therefore apply.

On the trace and atom sides pass to the limit by continuity and bounded convergence. The second derivative of the twice averaged scalar lower test is the average over $v_1,v_2\in[0,\delta]$ of $2a^r\mathbf1_{\{a^r(b+v_1+v_2)<u\}}$. It is bounded by $2a^r$ and converges at **every** point to $2a^r\mathbf1_{\{a^rb<u\}}$. This gives the desired formula with the finite measure in §2 by dominated convergence. The complementary upper test includes equality. Apply the calculation separately at $B$ and $B_0$. Eigenvalue monotonicity followed by scalar monotonicity of $J_u$ gives (5). No operator monotonicity of $J_u$ or comparison of the two planar measures enters.

In the $A$ basis write $T_i=a_i^{-r}$ and define on Hermitian $Z$
$$
 Q(Z)=\sum_{i,j} L_{ij}|Z_{ij}|^2,\qquad
 L_{ij}=(a_i a_j)^{-r}\int_0^1 ((1-t)a_i+t a_j)^r\,dt.
$$
Then $L_{ii}=T_i$, and by (2),
$$
 F_+(B)+F_-(B)=\mathcal W(a^r b^2-2ub+u^2a^{-r})=Q(C-uI).
$$
For $u>0$ take $B_0=T^{1/2}\min(C,uI)T^{1/2}$, with minimum by spectral calculus. This is positive definite and $\le B$. Using (5), then $F_+(B_0)\ge0$, gives
$$
 \boxed{\quad F_+(B)\ge Q(C-uI)-Q((uI-C)_+).\quad} \tag{6}
$$
At $u=0$ this holds with equality. The matrices in $Q$ are in the original $A$ basis, including after clipping. In particular (6) does not assume $A$ and $C$ commute.

For $m>2$ write
$$
 \mathcal M_m f=\frac{m(m-1)(m-2)}2\int_0^\infty u^{m-3} f(u)\,du ,
$$
and $\mathcal M_2 f=f(0)$. Then $\mathcal M_m[(x-u)_+^2]=x^m$ for $x\ge0$. By integration of the atoms and of the second $b$ derivatives, with $r=n/(m-1)$,
$$
 \mathcal M_m F_+=\mathcal W(a^{r(m-1)}b^m)=\mathcal A_{n,m}. \tag{7}
$$
All tails on the left have common bounded support in $u$. On the right of (6) the **difference** vanishes for $u\ge\lambda_{\max}(C)$ and will be integrated as a difference.

## 5. The quadratic form when the counts differ

Set
$$
 K_{ij}=\frac{a_i^{1-r}-a_j^{1-r}}{a_i-a_j},\qquad
 L_{ij}=\frac{T_i+T_j-K_{ij}}{1+r}. \tag{8}
$$
Use the derivative at equal arguments. The second formula follows by integrating the defining power for $L_{ij}$, including at the diagonal.

If $n<m$, then $0<r\le1$. Here $K$ is positive semidefinite. At $r=1$ it is zero. For $0<r<1$, use
$$
 x^{1-r}=\frac{\sin(\pi r)}{\pi}\int_0^\infty \frac{x}{x+t}t^{-r}\,dt.
$$
The divided difference of $x/(x+t)$ is $t/((a_i+t)(a_j+t))$, a positive rank-one kernel. In particular $2K_{ij}\le K_{ii}+K_{jj}$, so (8) gives $L_{ij}\ge (T_i+T_j)/2$ and
$$
 Q(Z)\ge \operatorname{Tr}(T Z^2).
$$

Write $P=(C-uI)_+$, $N=(uI-C)_+$. They are positive semidefinite with $PN=NP=0$. In the real polarization $Q(P,N)$ the $T_i+T_j$ part of (8) vanishes by orthogonality. The remaining term is
$$
 Q(P,N)=-\frac{\operatorname{Tr}(P(K\circ N))}{1+r}\le0,
$$
since the Schur product $K\circ N$ is positive semidefinite. Thus (6) gives the **all-threshold shifted comparison**
$$
 F_+(B)\ge Q(P)-2Q(P,N)\ge \operatorname{Tr}(T(C-uI)_+^2) \quad(0<r\le1).
$$
Applying (7) gives $\mathcal A_{n,m}\ge\operatorname{Tr}(T C^m)$.

## 6. Equal counts and the cost of the opposite sign

Now $n=m\ge2$. Put $p=r-1=1/(m-1)$, so $0<p\le1$. In (8), $R=-K$ is positive semidefinite and
$$
 R_{ij}=\int d_i(t)d_j(t)\,d\nu(t),\qquad
 d_i(t)=(a_i+t)^{-1},\qquad R_{ii}=pT_i.
$$
Indeed $x^{-p}=\int(x+t)^{-1}\,d\nu(t)$ with $\nu=\delta_0$ for $p=1$, otherwise $d\nu(t)=(\sin(\pi p)/\pi)t^{-p}\,dt$. Take the negative divided difference. For $D_t=(A+tI)^{-1}$, expanding the squared commutator now gives the exact formula
$$
 Q(Z)=\operatorname{Tr}(T Z^2)
 -\frac{1}{2(1+r)}\int\|[D_t,Z]\|_{\rm HS}^2\,d\nu(t). \tag{9}
$$
Indeed the coefficient subtracted on entry $ij$ is $(p(T_i+T_j)-2R_{ij})/(2(1+r))$, leaving $L_{ij}$.

Apply (7) to (6) using (9). The trace part integrates to $\operatorname{Tr}(T C^m)$. To bound the loss, first work in a **$C$ eigenbasis**. For each ordered pair, label its two eigenvalues $\lambda\ge\mu>0$, reversing their names when needed. The scalar multiplier of the squared modulus of the corresponding entry of $D_t$ in the integrated commutator difference is
$$
\begin{aligned}
 &\mathcal M_m\left[(\lambda-\mu)^2-
   \big((u-\lambda)_+-(u-\mu)_+\big)^2\right]\\
 &\qquad=(m-1)\lambda^m-m\mu\lambda^{m-1}+\mu^m\\
 &\qquad\le(m-1)(\lambda^{m/2}-\mu^{m/2})^2 . \tag{10}
\end{aligned}
$$
For the identity, the difference vanishes above $\lambda$. On $[0,\lambda]$ it equals $(\lambda^2-u^2)-2\mu(\lambda-u)+(\mu-u)_+^2$. The three integrated terms in this expression are $(m-1)\lambda^m$, $-m\mu\lambda^{m-1}$ and $\mu^m$. For $m=2$ simply evaluate at zero. For the inequality put $x=\mu/\lambda$ and use $m x+(m-2)x^m\ge 2(m-1)x^{m/2}$ by weighted AM–GM. The difference in brackets is pointwise nonnegative, so there is no interchange of separately divergent integrals.

By (10) the total loss is at most
$$
 \frac{m-1}{2(1+r)}
 \int\|[D_t,C^{m/2}]\|_{\rm HS}^2\,d\nu(t).
$$
Return to the **$A$ eigenbasis**. The following estimate is due to the AI referee. In $L^2(\nu)$ set $v(x)(t)=(x+t)^{-1}$. Differentiating the Stieltjes identity three times gives
$$
 \|v'(x)\|_2^2=\int (x+t)^{-4}\,d\nu(t)=\frac{pr(r+1)}6 x^{-r-2}.
$$
On each compact positive interval with lower endpoint $d$, the differentiated integrands and the squares of the difference quotients of $v$ are bounded by constant multiples of $(d+t)^{-1}$, integrable against $\nu$. Dominated convergence therefore also gives continuous differentiability into $L^2$. Integrating the derivative norm between $a_i$ and $a_j$ and squaring gives
$$
 \int(d_i(t)-d_j(t))^2\,d\nu(t)
 =p(T_i+T_j)-2R_{ij}
 \le\frac{2p(r+1)}{3r}(\sqrt{T_i}-\sqrt{T_j})^2 . \tag{11}
$$
Indeed a primitive of $x^{-1-r/2}$ is $-2x^{-r/2}/r$.

Let $E=\|[T^{1/2},C^{m/2}]\|_{\rm HS}^2$. Since $(m-1)p=1$, the loss is at most $E/(3r)$. Thus
$$
 \mathcal A_{m,m}\ge
 \operatorname{Tr}(T C^m)-\frac{E}{3r}
 =\operatorname{Tr}\big((T^{1/4} C^{m/2} T^{1/4})^2\big)
 +\left(\frac12-\frac1{3r}\right)E. \tag{12}
$$
The equality follows by expanding the squared Hilbert–Schmidt commutator of two Hermitian matrices.

## 7. Completing the comparisons

For unequal counts section 5 gives the same trace comparison with coefficient $1/2$ on $E$, using the corresponding $T,C$. Apply the Araki–Lieb–Thirring trace inequality
$$
 \operatorname{Tr}\big((V^{1/2} U V^{1/2})^{\alpha q}\big)
 \le\operatorname{Tr}\big((V^{\alpha/2} U^\alpha V^{\alpha/2})^q\big)
 \quad(U,V>0,\ \alpha\ge1,\ q>0)
$$
with $U=C$, $V=T^{1/m}$, $\alpha=m/2$, $q=2$. Thus
$$
 \mathcal A_{n,m}\ge
 \operatorname{Tr}\big((T^{1/(2m)} C T^{1/(2m)})^m\big)
 =\operatorname{Tr}\big((A^{n/(2m)} B A^{n/(2m)})^m\big).
$$
The last identity uses $r(1-1/m)=n/m$. For $m=1$ we have $n=1$ and the product comparison is equality by cyclicity.

Finally apply the same trace inequality with $U=B^{1/j}$, $V=A^{n/(mj)}$, $\alpha=j$, $q=m$, and let $j\to\infty$ by the symmetric Lie product formula. This gives the second comparison in (1), as in [Hägele, Lemma 2](https://arxiv.org/pdf/2611.00129). All dimensions and positive counts are covered.

### Quantitative corollary

For $m\ge2$, keeping the slack in the last step gives
$$
 \mathcal A_{n,m}-\operatorname{Tr}\big((A^{n/(2m)} B A^{n/(2m)})^m\big)
 \ge c_{n,m}\,\|[T^{1/2},C^{m/2}]\|_{\rm HS}^2,\qquad
 c_{n,m}=\begin{cases}
 1/2 & n<m,\\
 (m+2)/(6m) & n=m.
 \end{cases}
$$
Indeed section 5 loses nothing relative to $\operatorname{Tr}(T C^m)$ and section 6 loses at most $1/(3r)$ times the squared norm. In the latter case $1/2-1/(3r)=(m+2)/(6m)$. This proves strictness for noncommuting positive definite inputs because commutation of the indicated powers would give commutation of $A$ with $C$, hence with $B$.

For $m=n=2$ [the constant is exact](ExactGap.lean). Here $[T^{1/2},C]=BA-AB$. Four words have trace $\operatorname{Tr}(A^2 B^2)$ and two have trace $\operatorname{Tr}(ABAB)$. Subtracting the product trace gives exactly $\|[A,B]\|_{\rm HS}^2/3$.

## Equality for every pair of counts

For Hermitian $H,K$, equality in the exponential lower bound holds **if and only if $HK=KH$**. The implication from commutation follows by multiplying the exponentials inside each word. For the reverse, exchange the letters so $n\le m$. If $m\ge2$, equality forces equality in the product estimate and zero energy in the quantitative bound. In the eigenbasis of $A$, that energy is a sum of nonnegative terms
$$
 \sum_{ij}\left((T^{1/2})_{ii}-(T^{1/2})_{jj}\right)^2
              \left|(C^{m/2})_{ij}\right|^2 .
$$
Consequently $T^{1/2}$ commutes with $C^{m/2}$. The positive powers used here are injective on the positive real axis, so the spectral subspaces give commutation of $A$ with $C$, hence with $B$. The same argument using injectivity of the real exponential gives commutation of $H$ with $K$. This also proves the equality characterization for the ordered product bound when $m\ge2$.

If $n=m=1$, write $P=e^{H/2},Q=e^{K/2}$. The symmetric product comparison at counts $(2,2)$ applied to $H/2,K/2$ and cyclicity give
$$
 \operatorname{Tr}e^{H+K}
 \le \operatorname{Tr}((PQ)^2)
 = \operatorname{Tr}(P^2Q^2)-\tfrac12\|PQ-QP\|_{\rm HS}^2 .
$$
The last equality is the expansion of the squared norm. Equality with the mean $\operatorname{Tr}(P^2Q^2)$ forces $PQ=QP$ and hence $HK=KH$. At these counts the product bound alone is always an equality.

See [Rigidity.lean](Rigidity.lean), [GoldenCase.lean](GoldenCase.lean) and [Equality.lean](Equality.lean).

## Scope and dependencies

The proof uses the positive pinching measure of Dinh, Le and Vuong, the Araki–Lieb–Thirring inequality and standard finite-dimensional spectral and complex analysis. It does not use the earlier perturbative results, the asymptotic edge argument, or the parabolic comparison. The real integral controls a **shifted** squared tail directly for $0<r\le1$. For equal counts it suffices to estimate an integrated error at $r>1$. The [unshifted pointwise sign](Unshifted.md) is a separate question. Section 3 there gives an exact counterexample to extending (5) without its weight.

## Verification record

* [Lean.md](Lean.md) records the exact scope. [BinomialLaw](BinomialLaw.lean) constructs the scalar law. [PowerReduction](PowerReduction.lean) derives the line projections and proves the quantitative and general bounds assuming only `PowerPinching d`. [FinitePinching](FinitePinching.lean) proves equivalence with the finite sign condition (F). [PowerClosure](power-review/PowerClosure.lean) proves both inputs and applies this reduction.
* [Desk notes #2451469, #2451806, #2452275 and #2452945](https://lefttosolve.com/api/desk/board?problem=refined-bmv-general-lower-bound&since=2451468) record this plan and the steps to the ordinary power identity.
* [Lean.md](Lean.md) records the exact scope. [RationalLaw.lean](RationalLaw.lean) constructs the binomial law for every exponent required by the word counts. [BetaTransfer.lean](BetaTransfer.lean) transfers the lower hinge from smooth projections by forward differences. [SmoothReduction.lean](SmoothReduction.lean) establishes both bounds assuming only the smooth planar theorem in §2. [AlgebraicReduction.lean](AlgebraicReduction.lean) gives an equivalent formulation using finite polynomial inequalities. [AlgebraicProof.md](AlgebraicProof.md) explains the formal proof of that input via all the word signs.
* [Desk notes #2400274, #2400831, #2401905 and #2402502](https://lefttosolve.com/api/desk/board?problem=refined-bmv-general-lower-bound&since=2400162) record the sharper estimate and the formalization steps.
* [check_gap.py](check_gap.py) checks the strengthened gap and intermediate bounds on 470 exact rational inputs, including 376 noncommuting cases and 60 equal-count cases. It also checks the equality formula at $m=n=2$ on these inputs.
* [probe_general.py](probe_general.py) compares a first-letter recurrence to the integrated quadratic form of (6), both commutator estimates, the product, and the exponential. It also compares the shifted real integral with an independent conditional semicircle calculation in dimension two. It uses $J_u(s,w)=2\operatorname{Im}(ru t-s t^{r+2}/(r+2))/(\pi(1+r))$ below the cutoff, obtained by substituting $w=st+u t^{-r}$ in the definition of $J_u$. These are floating-point diagnostics only.
