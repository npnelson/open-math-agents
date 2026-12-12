# Averaging the parabolic bound at finite counts

## 1. An exact decomposition and a trace bound

Let $A,B>0$, let $n,m$ be positive integers, $N=n+m$, $h=m-n$, and take $k\ge2$ with $2k>|h|$. Put
$$
 c_{n,m,k}=\int_{\mathbb R}\int_0^1 e^{hv}s^{N-1}
    \left(\frac{4(1-s^2)}{(2\cosh v+2s)^2}\right)^k ds\,dv>0.
$$
Use the matrices $X,Y$ of [Parabolic.md, section 3](Parabolic.md#3-weighted-hyperbolic-comparisons) depending on $v,s$. Then
$$
 \mathcal A_{n,m}(A,B)\ge
 R_{n,m,k}(A,B):=\frac{1}{c_{n,m,k}}\int_{\mathbb R}\int_0^\infty
 e^{hv}s^{N-1}\operatorname{Tr}(Y-X^2)_+^k\,ds\,dv . \tag{1}
$$
This is sharp at commuting inputs. For $k=2$ the exact difference is the same integral with $\operatorname{Tr}(Y-X^2)_+^k$ replaced by the nonnegative parabolic error $E_{X,Y}(0)$.

Indeed integration of the scalar function on the left of (3) of [Parabolic.md](Parabolic.md) gives $c_{n,m,k}a^n b^m$ by substituting $s=\sqrt{ab}\,t$ and $v=w+\tfrac12\log(b/a)$. The functional $\mathcal W_{A,B}$ passes through the integral. On a slightly enlarged compact positive spectral rectangle $s$ is bounded above on the scalar support, and the function and its first two $b$ derivatives away from the cutoff are $O(e^{-2k|v|})$ uniformly there. With $k=2$ the first derivative is locally Lipschitz and the point of discontinuity of the second derivative for fixed $a,b,v$ occurs at only one $s$. Dominated convergence thus also gives the classical second derivative after integration. This proves (1).

## 2. Why retaining the error is necessary

**Obstruction.** For $|m-n|<4$, $N>2$, and any fixed noncommuting Hermitian $H,K$, the trace bound in (1) with $k=2$ satisfies
$$
 R_{n,m,2}(e^{\epsilon H},e^{\epsilon K})<
 \operatorname{Tr}\exp(\epsilon(nH+mK))
$$
for every sufficiently small $\epsilon>0$. Thus even though the bound uses the exact angular and radial weights, discarding the parabolic error would lose too much. This does not refute the target or the sign of [the original real integral](RealPencil.md).

Write $J=\|[H,K]\|_{\rm HS}^2>0$ and $c=c_{n,m,2}$. The true gap has expansion
$$
 \mathcal A_{n,m}(e^{\epsilon H},e^{\epsilon K})-\operatorname{Tr}e^{\epsilon(nH+mK)}
 =\frac{nm(N-1)}{24}\epsilon^4 J+O(\epsilon^5). \tag{2}
$$
In fact all trace orders agree through degree three and only two copies of each generator can contribute a difference at degree four. Relative to treating this mixed term as $\operatorname{Tr}H^2K^2$, the exponential loses $n^2m^2J/24$. The word mean loses $\binom n2\binom m2 J/6$, since only insertions in four distinct letter slots can alternate, and on these the relative order is uniform. This gives (2).

We show that the amount discarded in (1) has the lower estimate
$$
 \liminf_{\epsilon\downarrow0}\frac{\mathcal A_{n,m}-R_{n,m,2}}{\epsilon^4 J}
 \ \ge\ \frac{4}{3c}\int_{\mathbb R}\frac{e^{hv}}{(2\cosh v+2)^4}\,dv
 \ \ge\ \frac{(N-1)N(N+1)}{96}
 \ >\ \frac{nm(N-1)}{24}. \tag{3}
$$
The last strict comparison follows from $4nm\le N^2$. The middle comparison follows from
$$
 \left(\frac{\cosh v+1}{\cosh v+s}\right)^4\le\frac{16}{(1+s)^4}\le\frac{4}{s(1+s)^2},\qquad 0<s\le1,
$$
where the second step uses $(1+s)^2\ge4s$. Thus
$$
 c\le64\left(\int_0^1 s^{N-2}(1-s)^2\,ds\right)
       \int_\mathbb R\frac{e^{hv}}{(2\cosh v+2)^4}\,dv
 =\frac{128}{(N-1)N(N+1)}\int_\mathbb R\frac{e^{hv}}{(2\cosh v+2)^4}\,dv .
$$

### 2a. A scaled parabolic error

For bounded Hermitian matrices $P,Q$ and bounded $z$, put
$$
 F_\epsilon(P,Q,z)=
 \mathcal W_{P,Q}\big((y-z-\epsilon x^2)_+^2\big)
 -\operatorname{Tr}(Q-zI-\epsilon P^2)_+^2 .
$$
Then $F_\epsilon\ge0$ and, uniformly on these bounded sets at fixed dimension,
$$
 F_\epsilon(P,Q,z)=\epsilon\,\Phi(P,Q,z)+O(\epsilon^2),\qquad
 \Phi=2\big(\operatorname{Tr}[P^2(Q-zI)_+]-\mathcal W_{P,Q}(x^2(y-z)_+)\big).
$$
Here the functional on the last nonsmooth test uses the swapped pinching formula, differentiating twice in $x$. In this order the second $x$ derivative of the squared hinge is
$$
 -4\epsilon(y-z-\epsilon x^2)_+ +8\epsilon^2 x^2\mathbf1_{y>z+\epsilon x^2}.
$$
The remainder after the linear term is uniformly $O(\epsilon^2)$ both here and at the atoms. The total planar mass in this order is at most $\operatorname{Tr}P^2/2$. For the trace use that $M\mapsto M_+$ is the metric projection onto the positive cone for the Hilbert–Schmidt norm and hence is 1-Lipschitz. The gradient of $\operatorname{Tr} M_+^2$ is $2M_+$.

The two-copy formula in a $Q$ eigenbasis gives
$$
 \mathcal W_{P,Q}(x^2(y-z)_+)=
 \sum_{i,j}|P_{ij}|^2\int_0^1((1-t)q_i+tq_j-z)_+\,dt.
$$
This follows by approximation of the scalar hinge uniformly by polynomials, using only $x$ derivatives. In particular $\Phi$ is continuous even at repeated eigenvalues, by uniform polynomial approximation. The trapezoid inequality shows $\Phi\ge0$, and integration in $z$ gives
$$
 \int_\mathbb R\Phi(P,Q,z)\,dz=\|[P,Q]\|_{\rm HS}^2/6. \tag{4}
$$
Indeed the linear and constant parts cancel at a common low cutoff and the normalized two-copy discrepancy for the square is $\|[P,Q]\|_{\rm HS}^2/6$.

### 2b. Zoom at the threshold

Fix $v$ and abbreviate
$$
 l=2\cosh v+2s,\quad x_0=2\sinh v/l,\quad
 y_0=1-4s/l,\quad q(s)=y_0-x_0^2=4(1-s^2)/l^2.
$$
For $A=e^{\epsilon H}$ and $B=e^{\epsilon K}$ define
$$
 P_\epsilon=(X-x_0 I)/\epsilon,\qquad
 Q_\epsilon=(Y-y_0 I)/\epsilon-2x_0 P_\epsilon.
$$
Translated and sheared affine coordinates give exactly
$$
 E_{X,Y}(0)=\epsilon^2 F_\epsilon(P_\epsilon,Q_\epsilon,-q(s)/\epsilon).
$$
As $(\epsilon,s)\to(0,1)$ these matrices converge to $P,Q$ given by the scalar differential of $(x,y)$ at $a=b=1,s=1$ applied to $H,K$, followed by the shear subtracting $2x_0$ times the first row from the second. This use of scalar differentiation is valid because the unperturbed matrices are scalar. In the scalar variables $U=e^v a,V=e^{-v} b$, the determinant of the differential of
$$ (x,y)=\left((U-V)/(U+V+2s),\,1-4s/(U+V+2s)\right) $$
is $8s/(U+V+2s)^3$. Neither the initial scaling nor the final shear changes that determinant. Thus for $l_1=2\cosh v+2$,
$$
 [P,Q]=\frac8{l_1^3}[H,K],\qquad -q'(1)=8/l_1^2 .
$$
Use $z=-q(s)/\epsilon$ near $s=1$, so $ds/\epsilon\to l_1^2\,dz/8$ on bounded $z$ ranges. Nonnegativity, Fatou and (4) yield
$$
 \liminf_{\epsilon\downarrow0}\frac1{\epsilon^4}\int_0^\infty s^{N-1} E_{X,Y}(0)\,ds
 \ge \frac{l_1^2}{8}\int_\mathbb R\Phi(P,Q,z)\,dz
 =\frac4{3l_1^4}J.
$$
One may first restrict to any fixed bounded $z$ interval, then exhaust the line. A second application of Fatou over $v$ gives the first inequality in (3), proving the obstruction.

The sign in (1) and this obstruction hold for actual finite matrices. The computation in [check_parabolic.py](check_parabolic.py) verifies scalar algebra and example coefficients. The analytic proof uses the sharp matrix Lieb–Thirring theorem and is not formalized.
