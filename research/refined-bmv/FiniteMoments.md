# What the integral must do at finite length

The [fixed-pair theorem](AllLongWords.md) proves a strict advantage at the top of the support after common eigenvectors are removed. It leaves a mass comparison for finite lengths. Here are two exact reductions, two failed pointwise inequalities, and a positive second-order test. Neither obstruction is a counterexample to refined BMV.

## 1. Thresholds for the original exponential target

For $m\ge2$, set $r=n/m$, $E=\exp(r\log A+\log B)$ and use $k$ and the pinched pairs $(a_i,b_i)$ from [AllLongWords.md](AllLongWords.md), counting multiplicities. Define
$$
 T(c)=\sum_i(a_i^r b_i-c)_+ + \int_0^\infty a^r k(a,c/a^r)\,da,\qquad
 J(c)=\operatorname{Tr}(E-cI)_+ .
$$
Here the positive part is taken by spectral calculus. By [Dinh, Le and Vuong, Proposition 4.1](https://arxiv.org/html/2610.31851v1#S4), substitution $c=a^r b$ and the scalar layer integral,
$$
 \mathcal A_{n,m}-\operatorname{Tr}E^m
 =m(m-1)\int_0^\infty c^{m-2}(T(c)-J(c))\,dc .
$$
In particular nonnegative **upper tail integrals** $\int_u^\infty(T-J)\,dc$ for every $u\ge0$ would suffice, by a second layer integration. This stronger condition is unproved.

### Strict failure at one threshold

Take $A=\operatorname{diag}(1,2)$ and $B=\begin{pmatrix}1&\epsilon\\\epsilon&2\end{pmatrix}$, with $r=1$, $c=121/100$. For $1<a<2$ write $d=(a-1)(2-a)$. Directly taking the two eigenvalues in the density gives
$$
 k(a,b)=\frac{\sqrt{(4\epsilon^2d-(a-b)^2)_+}}{2\pi d}.
$$
It is zero off that interval up to null sets. With $a_0=\sqrt c=11/10$, the integral in $T$ is supported on $|a-c/a|\le|\epsilon|$. Take $\epsilon>0$ and set $a=a_0+\epsilon v$. Then $(a-c/a)/\epsilon\to 2v$. The rescaled support stays bounded and $d$ stays bounded away from zero there. Dominated convergence, with $d_0=(a_0-1)(2-a_0)$, yields
$$
 \lim_{\epsilon\downarrow0}\frac{T(c)-(4-c)}{\epsilon^2}
 =\frac{a_0}{\pi d_0}\int_{-\sqrt{d_0}}^{\sqrt{d_0}}\sqrt{d_0-v^2}\,dv
 =\frac{11}{20}.
$$

Put $l=\log 2$. The eigenvalues of $B$ are $1-\epsilon^2+O(\epsilon^4)$ and $2+\epsilon^2+O(\epsilon^4)$ and the squared overlap of its upper eigenvector with the first coordinate is $\epsilon^2+O(\epsilon^4)$. Thus $(\log B)_{22}=l+(1/2-l)\epsilon^2+O(\epsilon^4)$ and $(\log B)_{12}=l\epsilon+O(\epsilon^3)$. The upper eigenvalue of $\log A+\log B$ starts at $2l$ and has second-order coefficient $1/2-l+l^2/(2l)$. Only its exponential contributes to $J(c)$, giving
$$
 \lim_{\epsilon\downarrow0}\frac{J(c)-(4-c)}{\epsilon^2}
 =2-2\log 2>\frac{11}{20}.
$$
The strict bound follows from $\log 2<7/10$ using four terms of the exponential series. Hence $T(c)<J(c)$ for small positive $\epsilon$. The argument works on an open interval of thresholds. The signed integral must recover its advantage elsewhere.

## 2. Positive second variation in every degree

For any fixed positive definite diagonal $A,B_0$, perturb $B=B_0+\epsilon V$ with $V$ Hermitian. The coefficient of $\epsilon^2$ in the **stronger** gap
$$
\mathcal A_{n,m}(A,B)-\operatorname{Tr}(A^{r/2}BA^{r/2})^m
$$
is nonnegative for every $n>0$, $m\ge2$, strictly positive when $[A,V]\ne0$.

Only pairs of opposite entries contribute by closure of the index path. Diagonal perturbations give zero gap. For a pair $i<j$, put $a=A_{ii}$, $b=A_{jj}$, $d=(B_0)_{ii}$, $e=(B_0)_{jj}$, and write $x(t)=(1-t)a+tb$, $y(t)=(1-t)d+te$. After dividing out $m(m-1)|V_{ij}|^2$ the word coefficient is
$$ \int_0^1 x(t)^n y(t)^{m-2}\,dt.$$
Indeed in the trace of $(sA+B_0+\epsilon V)^{n+m}$ the second-order contribution of this pair is $(n+m)|V_{ij}|^2$ times the sum of $(sa+d)^k(sb+e)^{n+m-2-k}$ over $k=0,\ldots,n+m-2$, by marking one of the insertions. This sum is $(n+m-1)$ times the integral of $(s x(t)+y(t))^{n+m-2}$. Extract $s^n$ and divide by $\binom{n+m}{n}$. The product coefficient by the same count is
$$ a^r b^r\int_0^1 ((1-u)a^r d+u b^r e)^{m-2}\,du.$$
Let $w(t)=((1-t)a^{-r}+t b^{-r})^{-1}$, $u=t w(t)b^{-r}$. Then $du/dt=w(t)^2/(a^r b^r)$, $1-u=(1-t)w(t)a^{-r}$, so the latter coefficient equals
$$\int_0^1 w(t)^m y(t)^{m-2}\,dt.$$
Convexity of $x\mapsto x^{-r}$ gives $x(t)^r\ge w(t)$, strictly in the interior for $a\ne b$. This proves the claim. No uniform control of all higher variations follows from it.

For the example above at $(2,2)$ the exact word coefficient is $2\int_1^2 x^2\,dx=14/3$, exceeding the product coefficient $4$. Thus the negative pointwise threshold does coexist with the correct integrated sign.

### The upper tails also have the right second-order sign

Fix any $r>0$ and threshold $u\ge0$ different from the finitely many diagonal products $A_{ii}^r (B_0)_{ii}$. This time compare with the stronger matrix $C=A^{r/2}BA^{r/2}$. Write $C_D$ for its pinching at $A$. Then
$$
2\int_u^\infty \left[T(c)-\operatorname{Tr}(C-cI)_+\right]\,dc
=\operatorname{Tr}(C_D-uI)_+^2-\operatorname{Tr}(C-uI)_+^2
+2\int x^{2r}\mathbf 1_{x^r y>u}\,d\zeta(x,y).
$$
The integral is over the whole positive quadrant. The coefficient of $\epsilon^2$ on the right is **nonnegative for every such threshold**. Here a coefficient means the limit after division by $\epsilon^2$. Although the stronger comparator suffices, the original comparator is ordered as well. Indeed Araki–Lieb–Thirring followed by Lie–Trotter on each exterior power gives log-majorization of the eigenvalues of $E$ by those of $C$. Apply convexity of $s\mapsto (e^s-u)_+^2$.

To see this, let $\zeta_\epsilon$ be the planar measure for $A,B_0+\epsilon V$. As $\epsilon\to0$, the measures $\epsilon^{-2}\zeta_\epsilon$ converge weakly to the sum over $i<j$ with $a\ne b$ of $|V_{ij}|^2$ times the uniform parameter measure on the segment $(x(t),y(t))$ above. For any monomial $x^j y^k$ use Proposition 4.1 with counts $j,k+2$, subtracting the pinched pair. The two-insertion calculation in section 2 gives exactly the asserted limit, also for $j=0$. Pairs with equal $A$ eigenvalues cancel under pinching. The constant monomial bounds total mass and all supports lie in one compact rectangle, so polynomial approximation proves weak convergence. Each listed segment meets the threshold in a null set of parameters since $x$ is nonconstant and $y=u x^{-r}$ cannot hold on an interval. This justifies using the indicator.

For the trace difference, expansion of $\operatorname{Tr}g(C)$ for $g(v)=(v-u)_+^2$ gives the usual off-diagonal coefficient $|C'_{ij}|^2\int_0^1 g''((1-s)a^r d+s b^r e)\,ds$. This follows from the polynomial two-insertion formula by matching the values and first two derivatives of $g$ with a polynomial at the finitely many initial eigenvalues. The trace error is $o(\epsilon^2)$ by eigenvalue perturbation, and the integral of the second derivative uses just the endpoint derivatives, or the single second derivative at a coincident pair. Again all within-block terms cancel.

Using the same substitution $s=t w(t)b^{-r}$ gives the coefficient of the displayed right side as
$$
2\sum_{i<j,\ a\ne b}|V_{ij}|^2\int_0^1
\left[x(t)^{2r}\mathbf1_{x(t)^r y(t)>u}-w(t)^2\mathbf1_{w(t)y(t)>u}\right]dt\ \ge0 .
$$
This proves a local test for the proposed tail inequality. No control of the higher terms or of finite perturbations follows when the coefficient vanishes.

## 3. A different obstruction at a fixed height

Let $\nu_{S,X}$ be the positive one-dimensional measure from [Dinh, Le and Vuong, Lemma 3.2](https://arxiv.org/html/2610.31851v1#S3), for Hermitian $S$ and positive definite $X$. Its atoms are the positive traces of the compressions of $S$ to each eigenspace of $X$, and its density is the nonreal-eigenvalue density used above with $S$ in place of $B-bI$. Write
$$I_j(S,X)=\int t^j\,d\nu_{S,X}(t).$$
For $m\ge2$, integrating the positive parts at the atoms and adding the continuous part gives
$$
 \mathcal A_{n,m}=m(m-1)\int_0^\infty b^{m-2} I_n(B-bI,A)\,db.
$$
The product comparator has the same formula with $I_{-m}(B-bI,A^{-r})$. To verify this, set $X=A^{-r}$, take $h>\|X\|$ and expand
$$
 X^{-1}=h^{-1}\sum_{j\ge0}(I-X/h)^j.
$$
In the trace of $(X^{-1}B)^m$, terms of total order $k$ sum to $h^{-m}\binom{m+k-1}{k}\mathcal A_{k,m}(I-X/h,B)$ by the [marked-word count](Occupancy.md). The measure for $I-X/h$ is the pushforward of that for $X$ under $t\mapsto1-t/h$, by the density and atom formulas. Summing the scalar binomial series proves the assertion. Equivalently $I_{-m}(S,X)=I_{m-1}(X^{-1/2}SX^{-1/2},X^{-1})$ by transforming the Cauchy transform below.

The comparison of the integrands fails even at $(4,4)$. Let
$$
 A=\operatorname{diag}(1,4,9),\qquad S=\begin{pmatrix}0&3&0\\3&0&1\\0&1&0\end{pmatrix},\quad B=4I+S>0.
$$
Take $b=4$. By the Cauchy transform in the cited lemma, the positive eigenvalue sum of $(I-tX)^{-1/2}S(I-tX)^{-1/2}$ for small real $t$ is $\int(1-tu)^{-1}\,d\nu_{S,X}(u)$. Likewise the positive eigenvalue sum for $(X-tI)^{-1/2}S(X-tI)^{-1/2}$ is $\int(u-t)^{-1}\,d\nu_{S,X}(u)$. Both follow by taking the real limits of the signed spectral branches of $S(zI-X)^{-1}$ outside the spectral interval. Each of our scaled matrices has eigenvalues zero and a pair of opposite signs. Hence
$$
\begin{aligned}
 I_4(S,A)&=[t^4]\sqrt{\frac{9/(1-t)+1/(1-9t)}{1-4t}}
 =\frac{7507543\sqrt{10}}{16000},\\
 I_{-4}(S,A^{-1})&=[t^3]\sqrt{\frac{4(9/(1-t)+9/(1-9t))}{1-4t}}
 =\frac{10023\sqrt{2}}{8}.
\end{aligned}
$$
The first is strictly smaller. These finite coefficients can be verified by squaring the truncated series, as in [check_integrals.py](check_integrals.py). Continuity in $b$ follows by extracting fixed Taylor coefficients on small resolvent circles away from the real spectrum, or by continuity of the positive eigenvalue sums on real resolvent intervals and compact moment determinacy. This excludes a proof by pointwise comparison in the height variable. It leaves open the weighted integral over heights.

[IntegralChecks.lean](IntegralChecks.lean) addresses the scalar inverse estimate and the final arithmetic inequalities only.

## 4. A planar inequality that would suffice

There is a useful exact form of the tail problem, including at arbitrary perturbation size. Let $f(a)=a^{-r}$, $X=f(A)$, and use subscripts on the planar measures to distinguish the two pencils. For $C=X^{-1/2}BX^{-1/2}$ let $C_D$ be its pinching at $A$. For any continuous function $h$ on a sufficiently large compact positive interval,
$$
 \int h(v)\,d\zeta_{A,C}(s,v)
 = \int x^{-2}h(b/x)\,d\zeta_{X,B}(x,b).
$$
Indeed, test $h(v)=v^j$ and apply section 3 with $m=j+2$ to the product comparator, keeping $X$ fixed. This uses the geometric series identity for any $X>0$, independently of integer word counts. Subtraction of the atoms cancels $\operatorname{Tr}C_D^{j+2}$ since $A$ and $X$ have the same spectral projections. Division by $(j+2)(j+1)$ gives the displayed moments, hence equality of finite measures by polynomial approximation.

Consequently the full tail inequality against the product comparator is exactly
$$
 \boxed{\int_{b>u f(a)} f(a)^{-2}\,d\zeta_{A,B}(a,b)
 \ \ge\ \int_{b>u x} x^{-2}\,d\zeta_{f(A),B}(x,b)}
$$
for each $u\ge0$. The marginal identity above also applies to the indicator of $(u,\infty)$. Integration of the positive-part formula in section 1 for the pair $A,C$, or continuous approximation of the second derivative of $(v-u)_+^2$, gives the trace term in section 2. There is no boundary term since the planar measures have densities. To recover the $m$th moment for $m>2$, integrate the planar comparison with weight $u^{m-3}du$ and use
$$
\int_0^\infty u^{m-3}x^{-2}\mathbf1_{b>ux}\,du
=\frac{b^{m-2}}{(m-2)x^m}.
$$
For $m=2$ use $u=0$ directly.

**A global case.** For two distinct eigenvalues of $A$, let $l$ be the line through the two corresponding points of $f$. Then $f(A)=l(A)$, and $\zeta_{l(A),B}$ is exactly the pushforward by $(a,b)\mapsto(l(a),b)$ by the density formula and the absolute Jacobian. On the entire spectral interval $0<f\le l$ by convexity. Thus the left integrand dominates the pulled-back right integrand, proving the tail inequality for every $u$ and every $r>0$ in this case. For scalar $A$ both measures vanish. This strengthens the two-level moment comparison to an integrated comparison at arbitrary thresholds.

For three or more levels there need not be a single line realizing $f(A)$. An attempted comparison conditional on each $b$ would imply the failed height test of section 3 after integration over $u$. The remaining question for this route is the **unconditional** planar inequality, or just its power-weighted integrals. The original exponential target is weaker.
