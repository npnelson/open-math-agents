# Two circle averages for the planar power identity

This is a proposed self-contained route to (P) in [PowerProof.md](PowerProof.md), the power specialization of [Dinh, Le and Vuong, Theorem 3.1](https://arxiv.org/html/2610.31851v1#S3). It uses an intermediate elliptic operator and permits the points to move. The [earlier determinant argument](LogProjection.md) uses a real pencil and pinching directly. No novelty claim is intended.

**Verification boundary.** The transformation to the two factored circle averages in §§1–2 and the deduction of the moment identity in §3 are written mathematics awaiting review. Lean proves the sign and measurability of the density, the limit in §2 given the weighted identity and spectral lists, the limit in §4 and the implication from [CircleIdentity](CircleReduction.lean) to the quantitative and general bounds via [powers_of_circle](CircleReduction.lean). The [algebraic proof of the power identity](power-review/PowerClosure.lean) bypasses these remaining steps.

## 1. The density and a line through it

Let $Z$ be any complex $d$ by $d$ matrix. Write $Z=X+iY$ with $X,Y$ Hermitian. Write $\langle\cdot\rangle_z$ for the probability average on the complex unit circle. For invertible $M$ set

$$
 J(M)=\left\langle\log|\det(M+zM^*)|\right\rangle_z-\log|\det M|.
$$

Assign zero at singular matrices. Jensen's formula gives $J\ge0$ since the determinant is a polynomial with nonzero constant term. [JensenLoss.lean](JensenLoss.lean) proves the sign and measurability under continuous parametrization by a real plane. Multiplying $M$ by a unit complex scalar preserves $J$ by rotation of the circle variable.

We claim, counting all eigenvalues with algebraic multiplicity,

$$
 \frac{1}{\pi}\int_{\mathbb R} J(Z-iyI)\,dy
 =\operatorname{Tr}|X|-\sum_j|\operatorname{Re}\lambda_j(Z)|. \tag{1}
$$

The singular exceptions in $y$ form a finite set. We will first compute a weighted integral for large $R>0$. If $w$ is uniform on the unit circle, $iy=R(w-1)/(w+1)$ sends its law to $R\,dy/(\pi(R^2+y^2))$ in the real coordinate $y$. The point $w=-1$ can be discarded. Define

$$
 P(z,w)=\det\!\left((1+w)(Z+zZ^*)+R(1-w)(1-z)I\right).
$$

The factors $(1+w)^d$ cancel inside the difference of logarithms. Thus

$$
 \frac1\pi\int_{\mathbb R}\frac{R^2}{R^2+y^2}J(Z-iyI)\,dy
 = R\left(\left\langle\left\langle\log |P(z,w)|\right\rangle_w\right\rangle_z
           -\left\langle\log |P(0,w)|\right\rangle_w\right). \tag{2}
$$

Here is a justification of the order exchange and an evaluation of both terms. Use the scalar formula
$\langle\log|c+wd|\rangle_w=\log\max(|c|,|d|)$ for $(c,d)\ne(0,0)$, including equal moduli. It follows from Jensen's formula, or by integration on the circle.

For $|z|=1$, $z\ne1$, the matrix $H_z=(Z+zZ^*)/(1-z)$ is skew-Hermitian. Consequently

$$
 P(z,w)=(1-z)^d\det\big(H_z+RI+w(H_z-RI)\big).
$$

Each scalar factor from the eigenvalues of $H_z$ has coefficients of equal nonzero modulus. Averaging in $w$ therefore gives $\log|P(z,0)|$. The polynomial $P(z,0)$ has nonzero constant term $\det(Z+RI)$ when $R>\|Z\|$. Its log modulus is integrable on the circle. On the torus $\log|P|$ is bounded above, so Tonelli applied to an upper bound minus this logarithm proves absolute integrability. Zeros of $P$ have measure zero by the same argument. The single-variable term at $z=0$ is integrable as well. This proves (2) without a uniform bound on a singular logarithm.

## 2. Taking the line limit

Set $L_R=(RI+Z)^{-1}(RI-Z^*)$. Factoring $P(z,0)$ and applying the scalar circle formula gives

$$
 \left\langle\log |P(z,0)|\right\rangle_z
 =\log|\det(RI+Z)|+\sum_j\log^+|\lambda_j(L_R)|.
$$

Here $\log^+ t=\log\max(1,t)$. The other term is

$$
 \left\langle\log |P(0,w)|\right\rangle_w
 =\sum_j\log\max(|R+\lambda_j(Z)|,|R-\lambda_j(Z)|).
$$

Subtract $d\log R$ from each average before multiplying by $R$. The determinant part of the first expression tends after scaling to $\operatorname{Tr}X$, by applying $R\log|1+c/R|\to\operatorname{Re}c$ to the eigenvalues. The second average gives $\sum_j|\operatorname{Re}\lambda_j(Z)|$. For the remaining term use

$$
 R(I-L_R)=(I+Z/R)^{-1}2X \longrightarrow 2X.
$$

The eigenvalue multiset converges with multiplicity by continuity of the roots of monic polynomials. Since $R\log^+|1-c/R|\to(-\operatorname{Re}c)_+$ uniformly for bounded $c$, the contribution is $\sum_j(-2\lambda_j(X))_+$. Adding $\operatorname{Tr}X$ gives $\operatorname{Tr}|X|$. The left side of (2) converges by monotone convergence since $J\ge0$. This proves (1), including when $X$ has repeated or zero eigenvalues.

The formal version [unweighted_line](CircleWeight.lean) takes $h=1/R$ tending to zero. It uses [circleExpression_limit](CircleLimit.lean) for the scalar logarithms and [circle_subseq](SpectralLimit.lean) to extract a convergent subsequence of the bounded eigenvalue lists of $(I+hZ)^{-1}(Z+Z^*)$. Continuity of the determinant and uniqueness of the multiset of roots identify the limit with multiplicity. Fatou's lemma gives integrability of the unweighted function from the finite limit of the weighted integrals. Dominated convergence then gives (1). [line_of_pair_means](CircleAverages.lean) goes one step further and evaluates both factored circle averages. It uses the scalar log formula even at equal moduli. If $e_j$ are the eigenvalues of $Z$ and $r_j$ those of $(I+hZ)^{-1}(Z+Z^*)$, the normalized factors in the two averages are
$$
 (1+he_j)\big(1-z(1-hr_j)\big),\qquad (1+he_j)-w(1-he_j).
$$
The products of these factors are $P(z,0)/R^d$ and $P(0,w)/R^d$. For sufficiently large $R$, all the displayed affine factors have nonzero constant and leading coefficients. The formal inputs still include the weighted integrability and equality of the weighted integral to the difference of these two means divided by $h$, and the spectral data. This lemma is a step toward the open identity in [CircleReduction](CircleReduction.lean).

## 3. Rotations and moments

Apply (1) to $e^{-i\theta}Z-vI$, with $v$ real. Let $h_j$ be the real eigenvalues of $X\cos\theta+Y\sin\theta$ and let $p_j=\operatorname{Re}(e^{-i\theta}\lambda_j(Z))$. Their sums agree by the trace identity. Thus the projection of

$$
 d\mu_Z(a,c)=\frac1{2\pi}J(Z-(a+ic)I)\,da\,dc
$$

onto $a\cos\theta+c\sin\theta$ has density
$\sum_j[(h_j-v)_+-(p_j-v)_+]$. Indeed the fibers have unit speed, (1) gives half the difference of absolute distances, and the affine terms cancel. Tonelli applies to the nonnegative density. Each $p_j$ lies between the extreme $h_j$ by taking a unit eigenvector of $Z$. This proves finiteness and, using the two coordinate directions, support in the product of the spectral intervals of $X,Y$.

For any polynomial $f$, integration against $f''$ gives $\sum_j(f(h_j)-f(p_j))$. To see this, integrate the two sets of triangular functions starting at a common point below both lists. Taylor's formula with integral remainder gives the claim because the constant and linear terms cancel.

Now take $Z=A+iuB$, $u>0$, and write $\lambda_j(Z)=a_j+iu b_j$. Fix a positive square $[l,R_0]^2$ containing the spectra of the positive definite matrices $A,B$. The points $(a_j,b_j)$ lie in this square. Define

$$
 g_u(a,b)=\frac{J(A-aI+iu(B-bI))}{2\pi u}.
$$

Under $c=ub$, the pullback of $\mu_Z$ has density $u^2 g_u$. For $(s,t)\ne(0,0)$ set $L=\sqrt{s^2+t^2/u^2}$ and choose $(\cos\theta,\sin\theta)=(s,t/u)/L$. Using $f(v)=(Lv)^k$ yields

$$
 \operatorname{Re}\operatorname{Tr}((sA+tB)^k)-\sum_j(sa_j+tb_j)^k
 = (u^2s^2+t^2) k(k-1)
   \int_{[l,R_0]^2}(sa+tb)^{k-2}g_u(a,b)\,da\,db. \tag{3}
$$

At $k<2$ the right side is zero. The zero direction follows directly. This is precisely the integrability and moment requirement of [CircleIdentity](CircleReduction.lean). In particular, the density in (3) has a divisor $u$, even though the change of coordinate contributes a factor $u$ in $\mu_Z$.

## 4. The degenerate limit

Let $P$ be any finite real combination of powers of linear forms. If $P_{bb}+u^2P_{aa}\ge0$ on the square, then (3) gives a nonnegative trace defect by linearity and positivity. [elliptic_of_circle](CircleReduction.lean) proves this implication.

Along $u=1/(n+1)$ choose a single subsequence on which the entire list of points converges in the compact square. For a fixed test with $P_{bb}\ge0$, take $C\ge\sup|P_{aa}|$ on the square. The test $P+u^2Cb^2/2$ satisfies the elliptic inequality. The correction tends to zero in the defect, and evaluations at all the points converge. This proves (F) in [PowerProof.md](PowerProof.md) for the limiting list. The list is independent of the test. [finite_of_elliptic](EllipticLimit.lean) formalizes the argument. The finite moment theorem recovers (P) without identifying the limiting eigenvalues or differentiating their branches.

## Diagnostics

Run `python -B probe_circle.py` with NumPy. On a local run with NumPy 2.3.5 the largest absolute difference in 144 line integrals was $1.97\cdot10^{-4}$. The 384 moment checks had a largest scaled difference of $6.37\cdot10^{-15}$. The first test integrates the pointwise determinant loss using the scalar circle formula, then compares with (1). The second starts with the projected triangular densities and checks the scaling and moment extraction in (3). The latter does not integrate the planar determinant directly. Both tests include repeated eigenvalues and are numerical only.
