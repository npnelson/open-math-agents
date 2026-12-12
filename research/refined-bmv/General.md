# The lower bound for refined BMV by a shifted power in the real integral

**Status.** Candidate general proof for mathematical review, 11 December 2026. This is a written argument. No kernel check of the full theorem, independent review, or official settlement is claimed. The core argument is also recorded on the [Left to Solve desk](https://lefttosolve.com/api/desk/board?problem=refined-bmv-general-lower-bound&since=2398706) in notes #2398931, #2398946 and #2398961, with the quantitative corollary in #2399624.

## 1. Statement and the change of weight

Let $A,B$ be positive definite complex matrices of any common finite size. For positive integers $n,m$ write $\mathcal A_{n,m}$ for the mean real trace over the $\binom{n+m}{n}$ words with exactly $n$ copies of $A$ and $m$ copies of $B$. We prove, **with the smaller count first**,
$$
 \boxed{\displaystyle
 \mathcal A_{n,m}(A,B)\ \ge\
 \operatorname{Tr}(A^{n/(2m)} B A^{n/(2m)})^m
 \ \ge\ \operatorname{Tr}\exp(n\log A+m\log B),\qquad 1\le n\le m.} \tag{1}
$$
Here $\operatorname{Tr}(Z)^m$ throughout means $\operatorname{Tr}(Z^m)$. Interchanging the letters proves the required exponential inequality for all counts. The first inequality extends by continuity to positive semidefinite inputs. The product estimate here is asserted only in the order $n\le m$.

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
The first identity holds for $C^2$ tests. The second follows by coefficient comparison for powers. The aggregate word trace is real by reversal of the words. We abbreviate the functional by $\mathcal W$ when the pair is understood. It is nonnegative for nonnegative tests convex in $b$. For the squared hinges below the second derivatives in $b$ are bounded on the rectangle away from a single graph of measure zero. Equivalently one can smooth in $b$ and pass to the limit.

For any continuous $h$ of the first coordinate, in an $A$ eigenbasis,
$$
 \mathcal W(h(a)b^2)=\sum_{i,j}|B_{ij}|^2\int_0^1 h((1-t)a_i+t a_j)\,dt . \tag{2}
$$
Indeed for $h(a)=a^k$ mark one of the two $B$ positions in a word and rotate to it. The gap to the other $B$ is uniform on $0,\ldots,k$ because each gap has the same number $k+2$ of linearizations with the marked position. Thus the coefficient of $|B_{ij}|^2$ is $\sum_{l=0}^k a_i^l a_j^{k-l}/(k+1)$, equal to the integral. Uniform polynomial approximation gives (2). Also $\mathcal W(b)=\operatorname{Tr}B$ and $\mathcal W(h(a))=\operatorname{Tr}h(A)$ directly.

## 3. A positive real integral for a scalar hinge

Fix $u,r>0$. This step includes $r>1$. We prove for every $a,b>0$
$$
 (u-a^r b)_+=\int_0^\infty K_u(s,sa+b)\,ds,\qquad K_u\ge0. \tag{3}
$$
For $s>0$ let $h_u(s)=\min_{x>0}(sx+u x^{-r})$. It is a positive constant times $s^{r/(1+r)}$. For $w\ge h_u(s)$ put $K_u(s,w)=0$. For $0<w<h_u(s)$ let $t$ solve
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
by solving (4) for $z$. This excludes the upper boundary ray. It also bounds $\rho$ away from zero and infinity independently of $z$, because $\sin((1+r)\theta)/\sin(r\theta)$ and $\sin((1+r)\theta)/\sin\theta$ are bounded above on the sector. There is no root on the positive real boundary since imaginary parts would force $t=a$, then $b=u a^{-r}$. Thus the number of roots counted with multiplicity is constant by the argument principle on a truncated sector. Along $z=iR$ at infinity every root tends to $a$. The implicit function theorem in $1/z$ gives exactly one nearby root
$$
 t=a+(b-u a^{-r})/z+O(z^{-2})
$$
which lies in the sector for large $R$. There is therefore one simple root everywhere, holomorphic in $z$. The same bounds and uniqueness near $a$ give the expansion uniformly near infinity in the upper half-plane.

Now $G(z)=t(z)^{1+r}/(1+r)$ is bounded and holomorphic, with
$$
 G(z)=\frac{a^{1+r}}{1+r}+\frac{a^r b-u}{z}+O(z^{-2}).
$$
At real $s<0$ both $st$ and $u t^{-r}$ have negative imaginary part for an interior root, so the boundary imaginary part of $G$ is zero. At $s>0$ the boundary imaginary part is $\pi K_u(s,sa+b)$. Indeed all subsequential limits solve the limiting equation on the closed sector by compactness. The upper ray cannot occur for finite $s$ by the strict sign computed above. A positive real root is impossible below the cutoff, and an interior root is impossible at or above it. Integrate $G-G(\infty)$ on an upper semicircle with the diameter first just above the real axis. Bounded convergence on finite intervals and the expansion on the large arc give (3) on taking imaginary parts. The single boundary point $s=0$ is immaterial.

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
To justify this application, convolve the scalar identity in $b$ with a smooth approximate identity of small compact support. On the slightly enlarged positive rectangle all active $s$ lie in a fixed compact subset of $(0,\infty)$ since $sa+b<h_u(s)$ is necessary. This remains true on the spectra of $sA+B$ with the same enlargement. For each smoothing the formula follows by the smooth projection identity and ordinary interchange of finite integrals. On removing the smoothing use continuity of $J_u$ on the trace side. On the functional side the second derivatives are bounded by $2a^r$ and converge off the null graph. This proves the formula. Eigenvalue monotonicity, followed by scalar monotonicity of $J_u$, gives (5) without requiring operator monotonicity of $J_u$.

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
Return to the **$A$ eigenbasis**. For every pair,
$$
 \int(d_i(t)-d_j(t))^2\,d\nu(t)
 =p(T_i+T_j)-2R_{ij}
 \le 2p(\sqrt{T_i}-\sqrt{T_j})^2 . \tag{11}
$$
To see this, $R_{ij}/p$ is the average of $x^{-r}$ over the segment between $a_i,a_j$, so it is at least $((a_i+a_j)/2)^{-r}$ by Jensen. Convexity of $x^r$ for $r\ge1$ then gives
$$
 \frac{R_{ij}}p\ \ge\ \left(\frac{a_i+a_j}{2}\right)^{-r}
 \ \ge\ \frac{2}{a_i^r+a_j^r}
 =\frac{2T_i T_j}{T_i+T_j}
 \ \ge\ 2\sqrt{T_i T_j}-\frac{T_i+T_j}{2}.
$$
After multiplication by $2(T_i+T_j)$, the last inequality reduces to $(\sqrt{T_i}-\sqrt{T_j})^4\ge0$. Substitution proves (11).

Since $(m-1)p=1$, the loss is at most $\|[T^{1/2},C^{m/2}]\|_{\rm HS}^2/(1+r)$, hence at most half that squared norm. Thus
$$
 \mathcal A_{m,m}\ge
 \operatorname{Tr}(T C^m)-\tfrac12\|[T^{1/2},C^{m/2}]\|_{\rm HS}^2
 =\operatorname{Tr}\big((T^{1/4} C^{m/2} T^{1/4})^2\big). \tag{12}
$$
The equality is the expansion of the squared Hilbert–Schmidt commutator for two Hermitian matrices.

## 7. Completing the comparisons

For unequal counts the bound of section 5 implies the right side of (12) as well, with the corresponding $T,C$, by nonnegativity of the squared norm. Apply the Araki–Lieb–Thirring trace inequality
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
 1/(4m-2) & n=m.
 \end{cases}
$$
Indeed section 5 loses nothing relative to $\operatorname{Tr}(T C^m)$ and section 6 loses at most $1/(1+r)$ times the squared norm. In the latter case $1/2-1/(1+r)=1/(4m-2)$. This proves strictness for noncommuting positive definite inputs because commutation of the indicated powers would give commutation of $A$ with $C$, hence with $B$.

## Scope and dependencies

The proof uses the positive pinching measure of Dinh, Le and Vuong, the Araki–Lieb–Thirring inequality and standard finite-dimensional spectral and complex analysis. It does not use the earlier perturbative results, the asymptotic edge argument, or the parabolic comparison. The real integral controls a **shifted** squared tail directly for $0<r\le1$. For equal counts it suffices to estimate an integrated error at $r>1$. The [unshifted pointwise sign](Unshifted.md) is a separate question. Section 3 there gives an exact counterexample to extending (5) without its weight.

## Verification record

* [GeneralChecks.lean](GeneralChecks.lean) checks the scalar algebra of (8), the clipping implication given the sign and quadratic hypotheses, the inequality in (10) for positive eigenvalues written as exponentials, the last algebraic estimate in (11) given the harmonic mean bound, and the absorption constant in (12). All five audit outputs on Lean 4.33.1 list only `propext`, `Classical.choice`, and `Quot.sound`. The matrix reductions, pinching measure, scalar integral representation and passage to all word counts are written arguments.
* [probe_general.py](probe_general.py) compares a first-letter recurrence to the integrated quadratic form of (6), both commutator estimates, the product, and the exponential. It also compares the shifted real integral with an independent conditional semicircle calculation in dimension two. It uses $J_u(s,w)=2\operatorname{Im}(ru t-s t^{r+2}/(r+2))/(\pi(1+r))$ below the cutoff, obtained by substituting $w=st+u t^{-r}$ in the definition of $J_u$. These are floating-point diagnostics only.
