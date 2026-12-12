# From polynomial pinching to the refined BMV lower bound

This is the route checked by [PowerReduction.lean](PowerReduction.lean). It replaces the complex contour and smoothing arguments in §§3–4 of [General.md](General.md). The ordinary power identity and its equivalent finite formulation are proved in [PowerClosure.lean](power-review/PowerClosure.lean). This deduction shares the [cut signs](AlgebraicProof.md) with the rational-law deduction.

## The power identity

Let $A=\operatorname{diag}(e^{x_i})$ and let $B$ be positive definite. We need $d$ points $(a_i,b_i)$, a finite positive measure $\zeta$ and a compact square $[l,R]^2$ with $l>0$ containing those points and supporting the measure. Require $e^{x_i}\in[l,R]$ as well. For $s,t\in\mathbb R$ and every integer $k\ge0$ require
$$
 \operatorname{Re}\operatorname{Tr}\big((sA+tB)^k\big)
 =\sum_i(sa_i+tb_i)^k+
 t^2 k(k-1)\int (sa+tb)^{k-2}\,d\zeta(a,b). \tag{P}
$$
The integral term is defined as zero for $k<2$. Here and below the power in a trace acts on the matrix. See [PowerSheet](ProjectionPowers.lean) for the exact data.

These are the power tests of [Dinh, Le and Vuong, Theorem 3.1, equation (8)](https://arxiv.org/html/2610.31851v1#S3). In that theorem take the common eigenvalue pairs of $A$ and the pinching of $B$ at $A$. A compression preserves the scalar lower and upper bounds on $B$, so a common positive square exists. The [determinant proof](LogProjection.md) gives a second written route to (P). Its analysis has not been formalized. [CircleProof.md](CircleProof.md) gives a third route with a partially checked determinant argument and a checked limiting step.

## Proof of the power identity

Take $a_i=e^{x_i}$ and $b_i=\operatorname{Re} B_{ii}$ in the given basis. The [algebraic construction](AlgebraicProof.md) gives `all_word_signs` on a compact square containing these atoms. Applying `wordSigns_iff`, `positive_of_signs` and `boxPositive_iff` gives a single positive measure supported on that square with the required moment identities for every direction $(s,1)$. The diagonal entries of $B$ stay fixed even within repeated eigenspaces of $A$.

For $t\ne 0$, apply this identity at $s/t$ and multiply by $t^k$. For $k\ge2$ the curvature term has degree $k-2$ and therefore acquires the required $t^2$ factor. Degrees zero and one follow from dimension and trace. At $t=0$ the diagonal power gives the result directly. This proves `diagonal_power_sheet`, hence `power_pinching` and `finite_pinching`. Applying the reduction below gives `lower_via_powers`.

## The scalar law at every real exponent

Fix $r>0$ and set $D=(1+r)^{1+r}/r^r$. We give a direct construction of a random variable $0<X\le D$ with
$$
 \mathbb E X^q=\frac{\Gamma(1+(1+r)q)}
 {\Gamma(1+rq)\Gamma(1+q)}\qquad(q>0).
$$
Only integer moments are used in the beta integral. The proof for all positive real $q$ also excludes mass at zero.

Write $E_i(x)=\prod_{k=1}^i(1+x/k)$. For $r,s>0$ and $i,j\ge0$ the function
$$
 q\longmapsto E_i(rq)E_j(sq)/E_{i+j}((r+s)q)
$$
is the moment function of a probability on $[0,1]$. Induct on $i+j$. At zero take the constant one. Otherwise exchange the two pairs if necessary so that $i/r\ge j/s$. This implies $i>0$ and $\alpha=r/i\le\beta=(r+s)/(i+j)$. The ratio of this product to the one with $i$ reduced by one is
$$
 \frac{1+\alpha q}{1+\beta q}=
 \frac\alpha\beta+\left(1-\frac\alpha\beta\right)\frac1{1+\beta q}.
$$
This is the moment of a mixture of the point 1 and $U^\beta$ for $U$ uniform on $[0,1]$. Multiply independent variables to restore the omitted factors. [UnitMoments](UnitMoments.lean) and [EulerPair](EulerPair.lean) prove the construction.

Take $s=1$, $j=n$, $i=\lfloor rn\rfloor$. Euler's gamma limit gives $n^x/E_n(x)\to\Gamma(1+x)$ for $x>0$. The remaining powers contribute
$$
 \frac{(i/n)^{rq}}{(1+i/n)^{(1+r)q}}\ \longrightarrow\ D^{-q}.
$$
By compactness of probabilities on $[0,1]$, any cluster point has the required moments divided by $D^q$, since each power is continuous. They tend to 1 as $q\downarrow0$. On $[0,1]$ each such power is bounded by the indicator of the positive half line, so the limit has no atom at zero. Scale by $D$. Weighted AM–GM with weights $r/(1+r),1/(1+r)$ applied to $(1+r)t/r$ and $(1+r)(1-t)$ gives $Dt^r(1-t)\le1$. See [EulerLimit](EulerLimit.lean) and [BinomialLaw](BinomialLaw.lean).

The [beta integral](BetaHinge.md) checked in [BetaRay](BetaRay.lean) and [BetaSquare](BetaSquare.lean) now supplies a nonnegative $K_u$ satisfying, for $a,b,u>0$,
$$
 \int_0^\infty K_u(s,sa+b)\,ds=(u-a^r b)_+,
 \qquad
 \int_0^\infty 2\int_{sa+b}^\infty K_u(s,w)\,dw\,ds
 =a^{-r}(u-a^r b)_+^2. \tag{H}
$$

## Recover the projection from powers

For fixed $s>0$ write $\lambda_i$ for the eigenvalues of $sA+B$, $y_i=sa_i+b_i$, and $\eta$ for the pushforward of $\zeta$ by $(a,b)\mapsto sa+b$. All supports and all the listed numbers lie in $[0,M]$ for some $M$. For any such list $v$, put $T_v(w)=\sum_i(v_i-w)_+$ on $[0,M]$, zero outside. Direct integration gives
$$
 (k+1)(k+2)\int w^kT_v(w)\,dw=\sum_i v_i^{k+2}.
$$
Thus by (P) the two positive measures $\eta+T_y(w)\,dw$ and $T_\lambda(w)\,dw$ have identical moments. Compact moment uniqueness gives equality. Also $\sum_i y_i=\sum_i\lambda_i$ by (P) at degree one. Subtracting the two densities therefore gives the global density of $\eta$ as
$$
 \rho_s(w)=\sum_i\big((w-\lambda_i)_+-(w-y_i)_+\big).
$$
[TriangleMeasure](TriangleMeasure.lean), [MarginalMoments](MarginalMoments.lean) and [power_marginal](PowerReduction.lean) check these steps. Only the projected measures need densities.

## One difference suffices

For $h>0$ use the test $(K_u(s,w)-K_u(s,w+h))/h$ against this marginal. Translation puts the difference on the density. With
$$
 R_h(v)=\frac{v_+-(v-h)_+}{h},
$$
the resulting line integral is
$$
 \int_{\mathbb R} K_u(s,w)\sum_i\big(R_h(w-\lambda_i)-R_h(w-y_i)\big)\,dw.
$$
Here $0\le R_h(v)\le\mathbf1_{\{v>0\}}$ and equality holds eventually as $h\downarrow0$ at each fixed $v$. Each $\lambda_i(s)$ and $y_i(s)$ is bounded below by a positive affine function of $s$. Hence the double integral of the dominating tail is finite by (H). [SlopeDensity](SlopeDensity.lean) and [SlopeLimit](SlopeLimit.lean) justify translation and both limits.

On the plane side each of the two nonnegative integrals before subtraction is bounded by $u\,\zeta(\mathbb R^2)$ by (H). Fubini gives the test
$$
 \frac{(u-a^rb)_+-(u-a^r(b+h))_+}{h}
 \longrightarrow a^r\mathbf1_{\{a^r b<u\}}.
$$
It lies between zero and $a^r$, bounded on the square. At equality the difference vanishes for every $h>0$. Multiplying the identity by two and restoring the atoms via (H) gives
$$
 \sum_i a_i^{-r}(u-a_i^r b_i)_+^2+
 2\int_{\{a^r b<u\}}a^r\,d\zeta
 =2\int_0^\infty\sum_i\int_{\lambda_i(s)}^\infty K_u(s,w)\,dw\,ds.
$$
At $u=0$ both sides are zero. [PlaneLimit](PlaneLimit.lean) and [LowerMarginal](LowerMarginal.lean) check the equality. This proves monotonicity in $B$ by ordering the eigenvalues separately at every slope.

## Return to words

The upper tail is $\sum_i a_i^{-r}(a_i^rb_i-u)_+^2+2\int_{\{a^rb\ge u\}} a^r\,d\zeta$. The two choices of strictness are complementary, even if a graph carries mass. Adding the two tails evaluates the full square. For powers the rule (P) permits coefficient extraction. [JetExtension](JetExtension.lean) constructs a linear functional using algebraic extensions of differentiation and integration. Its values are used only where the original operations apply. [ProjectionPowers](ProjectionPowers.lean) computes it on all powers and on continuous coefficients times $b^k$.

[UpperLayer](UpperLayer.lean) recovers the word coefficient from the upper tail at $r=n/(m-1)$, including $m=2$. [PinchingReduction](PinchingReduction.lean) uses (P) separately at the original and clipped second matrices. The finite comparison and trace argument of [General.md](General.md) finish the proof, including the stronger commutator estimate.

## A finite formulation of the power identity

Keep $A,B$, the points and the square fixed. For each finite family of real coefficients and natural exponents set
$$
 P(a,b)=\sum_j c_j(s_j a+t_j b)^{k_j}.
$$
The condition to prove is that whenever $\partial_b^2 P\ge0$ on the square,
$$
 \sum_j c_j\left[
 \operatorname{Re}\operatorname{Tr}\big((s_jA+t_jB)^{k_j}\big)
 -\sum_i(s_j a_i+t_j b_i)^{k_j}\right]\ge0. \tag{F}
$$
The points and square must work for **all** finite families. The tests may have mixed signs and unbounded degree. Proving the inequality term by term for convex summands would leave out the essential case.

(P) implies (F) by integration. Conversely, (F) defines a positive linear functional on the span of the curvatures. Indeed if two combinations have the same curvature, their difference and its negative both have zero curvature, so their assigned values agree. The span contains 1 by taking $b^2/2$. Thus the M. Riesz extension theorem gives a positive functional on all continuous functions on the square. Riesz–Markov–Kakutani yields the required finite positive measure, and testing a single power gives (P). [PositiveMoments](PositiveMoments.lean) and [FinitePinching](FinitePinching.lean) prove both directions in Lean.

This equivalence concerns the two planar properties. The refined BMV inequality is a consequence. No converse from refined BMV to (P) or (F) is asserted.
