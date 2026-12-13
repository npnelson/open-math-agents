# A rank threshold for the paired test in three by four

The [paired test](Paired.md) subtracts two conditional projectors. Positivity of a six-by-six partial transpose on the remainder suffices for Schmidt number at most two. Here we study how much positivity the test can achieve. All statements concern complex matrices. We transpose the first party and write eigenvalues in decreasing order.

**Results for review.** Put $\tau=\lambda_7(R^\Gamma)$.

1. Suppose $R_*$ is PPT, $\ker R_*$ has no nonzero product, and $R_*^\Gamma$ has rank six with no nonzero product in its range. For every PPT $R$ near $R_*$ and **every** paired choice, the least residual eigenvalue is at most $C\tau$. For **every passing choice**, the absolute contraction determinant $|\Delta|$ defined below is also at most $C\tau$. In particular when the partial transpose has rank six every passing correction is singular, and every passing residual has a zero eigenvalue. These statements require no upper bound on the rank of $R$.
2. At the asymmetric extreme example of [Biranks](Biranks.md) these orders are sharp. For **every** nearby PPT $R$, a single choice attains both a least eigenvalue $\ge c\tau$ and $|\Delta|\ge c\tau$ for some uniform $c>0$. A passing choice exists even at $\tau=0$. The assertions hold on interchanging the two sides, using $\lambda_7(R)$ for the test on $R^\Gamma$.
3. At each of six certified common zeros, the passing choice is locally isolated among paired directions when the partial transpose has rank six. When the rank rises we can move off at least one of the common zeros and pass strictly, even if the new positive eigenvalues have very different scales.

The constants depend on the center and normalization. The positive lower bounds in item 2 when $\tau>0$ hold for one and the same pair, which need not be optimal. [Biranks](Biranks.md) provides all 49 ordered rank pairs from six through twelve arbitrarily close to this center. These states already have Schmidt-number bounds. The new question here is how the paired test behaves, including exactly at the rank change. The [subsequent obstruction](Boundary.md) shows the test can fail for every pair on some inputs.

## 1. Coordinates and the quadratic form

Write $R_{x,y}=(x^*\otimes I)R(y\otimes I)$ and $T_b=(I\otimes b)^*R(I\otimes b)$, with $b$ a unit column in $\mathbb C^4$. The product-free kernel hypothesis gives $T_b\succ0$ uniformly near the center. Normalize the paired directions $x,y$ to be orthonormal for $T_b$, and complete by $z$ to a $T_b$-orthonormal basis. In particular $b^*R_{x,y}b=0$. In these row coordinates set
$$
 \begin{array}{lll}
 c=R_{x,x}b,& q=R_{y,x}b,& h=R_{z,x}b,\\
 p=R_{x,y}b,& d=R_{y,y}b,& k=R_{z,y}b .
 \end{array}
$$
Here $p,q$ denote four-vectors. The two full conditional vectors have rows $(c,q,h)$ and $(p,d,k)$, written as columns in the second space. Since $b^*c=b^*d=1$ and $b^*q=b^*p=b^*h=b^*k=0$, the rank-at-most-two conditions in [Paired, Section 1](Paired.md) are exactly
$$
 \dim\operatorname{span}(q,h)\le1,\qquad
 \dim\operatorname{span}(p,k)\le1. \tag{1}
$$
The determinant $\Delta=\det[c,q,p,d]$ detects singularity of the commutator correction as in [Paired, Section 3](Paired.md). We bound this four-by-four determinant throughout.

Let $A$ have rows $x^*,y^*$, $J=A^T\otimes I_4$, and $Y=R^\Gamma$. The partial transpose of the two-row compression is $J^*YJ$. Subtract the two projected conditional projectors and take the partial transpose to obtain
$$
 G=J^*YJ-\big((c,q)(c,q)^*+(p,d)(p,d)^*\big)^\Gamma ,
$$
where $(c,q)$ stacks the two columns. This eight-by-eight matrix kills $E_b=\mathbb C^2\otimes b$ by the pivot identities, or directly from the blocks. The margin is $m=\lambda_{\min}(G|_{E_b^\perp})$. This is the orthonormal-column convention for the residual test. Passing means $m\ge0$.

For $w=(r,s)$ with $r,s\in\mathbb C^4$,
$$
\begin{aligned}
 w^*Gw={}&(Jw)^*Y(Jw)
 -|c^*r|^2-|q^*s|^2-|p^*r|^2-|d^*s|^2\\
 &-2\operatorname{Re}\big(\overline{q^*r}\,c^*s+\overline{p^*s}\,d^*r\big). \tag{2}
\end{aligned}
$$
Testing $YJw$ against $\bar x\otimes b,\bar y\otimes b,\bar z\otimes b$, respectively, gives
$$
 c^*r+p^*s,\qquad q^*r+d^*s,\qquad h^*r+k^*s. \tag{3}
$$
The last equation uses the third row, which is absent from the residual. Indeed $(\bar a^*\otimes b^*)Y(\bar x\otimes r)=(R_{a,x}b)^*r$.

A **common zero** means $q=p=0$, as in [Lee's criterion](https://arxiv.org/abs/2612.11228). Then $G$ is the positive Schur remainder of $J^*YJ$ at $E_b$ since the two projected pivots are products in different rows. The pivot block is the identity. In particular, writing $W=\ker(YJ)$, the kernel of $G$ is $E_b\oplus W$. This follows by completing the square, since $W=\ker(J^*YJ)$ and $E_b$ has a positive pivot block. The corresponding statement about the margin needs no choice of a basis in $E_b^\perp$.

## 2. A uniform upper bound from the third row

Keep the hypotheses of item 1. Split $Y=Y_6+L$ into its top six eigenvalues and the rest. The spectral gap at the center makes this continuous in a neighborhood and $\|L\|=\tau$. Constants in this section are uniform in normalized directions, which run over a compact family after restricting to a sufficiently small closed neighborhood.

At the center $h,k$ cannot both be zero. Otherwise $Y(\bar z\otimes b)$ has vanishing contractions against $\bar x,\bar y$ on the first party, and is nonzero since its inner product with $\bar z\otimes b$ is one. This gives a product in the range of $Y$. By compactness $\max(\|h\|,\|k\|)$ stays bounded below. Exchange $x,y$ if needed so that $\|h\|$ is bounded below. Then $q$ is a bounded multiple of $h$.

Choose a unit $w=(r,s)$ in $\ker(Y_6J)$ with $k^*s=p^*s=0$. This kernel has complex dimension at least two, and (1) makes the extra requirement at most one linear equation. Now $YJw=O(\tau)$, so (3) gives
$$
 h^*r=O(\tau),\quad q^*r=O(\tau),\quad c^*r=O(\tau),\quad d^*s=O(\tau). \tag{4}
$$
The vectors $r,s$ stay uniformly independent. Otherwise a limiting unit $w$ at the center would give a nonzero product $Jw$ in $\ker Y$. This kernel has no nonzero product, because partial conjugation preserves product expectations under partial transpose and the original kernel has none. In particular $\operatorname{dist}(w,E_b)$ stays bounded below.

Equation (2) gives
$$
 m\,\operatorname{dist}(w,E_b)^2\ \le\ w^*Gw\
 \le C_1\tau-|q^*s|^2-|p^*r|^2 . \tag{5}
$$
This proves the margin bound. When the pair passes we have $q^*s,p^*r=O(\sqrt\tau)$ and $\|Gw\|=O(\sqrt\tau)$ by $G\succeq0$ and bounded norm. Apply the two subtracted matrices to $w$. The first gives $(c(c^*r)+q(c^*s),\, c(q^*r)+q(q^*s))$ and the second gives $(p(p^*r)+d(p^*s),\,p(d^*r)+d(d^*s))$. With (4) this yields
$$
 \|q\|\,|c^*s|=O(\sqrt\tau),\qquad
 \|p\|\,|d^*r|=O(\sqrt\tau). \tag{6}
$$
Compute $\Delta$ using first two testing rows $r^*,s^*$, completed by an orthonormal basis of their orthogonal complement. This row change has determinant bounded away from zero. A determinant term using $r^*$ on $c,q$ or $s^*$ on $p,d$ is $O(\tau)$ by (4) and $p^*s=0$. In every other term the $r^*$ entry and the remaining entry from the pair $p,d$ together give $O(\sqrt\tau)$ by (5)–(6). The $s^*$ entry and the remaining entry from $c,q$ give the other $O(\sqrt\tau)$. This proves $|\Delta|=O(\tau)$.

At $\tau=0$ the equations are exact. In particular if both $q,p$ are nonzero in a passing choice, all four columns $c,q,p,d$ lie in the same two-plane perpendicular to $r,s$. The result restricts passing choices, without assuming one exists.

## 3. A sufficient condition for sharpness

Now assume we have a common zero at the center. We use the following tests in a suitable chart.

* **Transversality.** In projective coordinates for $x,y,b$ there are seven complex variables. Set $q=0$ and set all but one coordinate of $p$ to zero, omitting an index where $b$ is nonzero. The real derivative of these fourteen real equations is invertible. The omitted equation follows from $b^*p=\overline{b^*q}$.
* **Independence.** The columns $c,d,h,k$ are independent. The matrix $YJ$ has rank six. On the complex two-plane $W=\ker(YJ)$ use the functionals
$$
 H(w)=h^*r,\qquad C(w)=c^*s,\qquad D(w)=d^*r.
$$
Require $C,D$ independent and $H$ nonzero, with both $C,D$ nonzero on the line $\ker H$ except at zero.

These tests single out the line $J(\ker H|_W)$ in $\ker Y$. Suppose **six** such common zeros at the center give lines spanning $\ker Y$. We prove item 2 under this condition.

### Moving the pair

In a projective chart normalize $b,x,y$ smoothly, the latter two individually for $T_b$, and choose $z$ by projecting a fixed complementary row off their span in this metric and normalizing. The implicit function theorem gives smooth paired choices near the zero, for every nearby Hermitian input and every small $\xi=(\alpha,\beta)\in\mathbb C^2$, satisfying
$$
 b^*q=0,\qquad q=\alpha h,\qquad p=\beta k . \tag{7}
$$
Indeed take the first equation and omit the same coordinate from each of the two vector equations. Normalization multiplies the zero equations by nonzero smooth factors. At $\xi=0$ replacing the omitted coordinate of $q$ by $b^*q$ is an invertible real equation change. The missing coordinates follow since $b^*h=b^*k=0$. In particular $\xi=0$ continues a common zero. Every nearby paired choice in the chart is represented this way since $h,k$ remain nonzero. Also
$$
 |\Delta|=|\alpha\beta|\,|\det[c,h,k,d]|, \tag{8}
$$
with the last factor bounded above and below by positive constants.

At a nearby rank-six partial transpose, a passing pair in this chart must be the common zero. Indeed $W=\ker(YJ)$ is still a two-plane, and all functional tests persist by continuity, now evaluated at the moving pair. Choose $0\ne w\in W$ with $h^*r=0$. Then $k^*s=0$ by (3). Thus (7) gives $q^*r=p^*s=0$, so (3) also gives $c^*r=d^*s=0$. Equations (5)–(6) at zero give $q=p=0$ since $C(w),D(w)$ are both nonzero. This proves local isolation in projective directions, including the annihilators in [Paired](Paired.md) because both full conditional matrices have rank two here.

### The two small eigenvalues

For a nearby state evaluate $J,c,d,h,k$ at its continued common zero $\xi=0$. Take
$$
 W_R=\ker(Y_6J).
$$
This is a smoothly varying two-plane, since $Y_6J$ still has rank six. In what follows $H,C,D$ denote the same functionals on $W_R$. They satisfy all the same independence conditions. Use orthonormal frames for $W_R$ and a complementary four-plane $N_R$ orthogonal to $E_b+W_R$, with $b$ taken at $\xi=0$. For small $\xi$, the six columns of these frames still form a complement to the moving $E_{b(\xi)}$. They can be used to test $G(\xi)$ since it kills this latter space. Projection of the frames onto $E_{b(\xi)}^\perp$ is an isomorphism with uniformly bounded norm and inverse.

At the center and $\xi=0$, $G$ has precisely $E_b+W_R$ as its kernel, so the block on $N_R$ stays uniformly positive. Take its Schur complement on $W_R$ and call the resulting Hermitian form $S_R(\xi)$. For $w=(r,s)$ a unit vector in $W_R$, uniformly as $R$ approaches the center and $\xi\to0$,
$$
\begin{aligned}
 S_R(\xi)[w]&=(Jw)^*L(Jw)+\mathcal L_R(\xi)[w]+O((\tau+\|\xi\|)^2),\\
 \mathcal L_R(\xi)[w]&=-2\operatorname{Re}\big(\overline{H(w)}(\alpha C(w)-\beta D(w))\big). \tag{9}
\end{aligned}
$$
To see this, keep $w$ fixed while varying $\xi$. Initially $YJw=LJw=O(\tau)$, so $c^*r,d^*s,h^*r+k^*s=O(\tau)$ by (3). In (2) the change in the first term is $O(\tau\|\xi\|+\|\xi\|^2)$, and the four squares are $O((\tau+\|\xi\|)^2)$. Use (7) and $k^*s=-H(w)+O(\tau)$ in the cross terms. This gives precisely the displayed linear term and error. The off-diagonal block to $N_R$ is $O(\tau+\|\xi\|)$, since $G(0)w=O(\tau)$ directly from the blocks. Its contribution to the Schur complement fits in the same error. Smoothness of the finitely many charts gives uniform bounds on the needed derivatives.

The image of the real-linear map $\mathcal L_R$ is exactly the three-dimensional space of Hermitian forms on $W_R$ vanishing on $\ker H$. Indeed, $\alpha C-\beta D$ ranges over all complex-linear functionals, and in coordinates with $H(w)=w_1$ one obtains an arbitrary real first diagonal and arbitrary complex off-diagonal entry. A generator $\eta_R$ of the real kernel is given by $\alpha C-\beta D=iH$. **Both coordinates of $\eta_R$ stay bounded away from zero** because neither $C$ nor $D$ vanishes on the line. The image map has a uniformly bounded right inverse on its image, by constant rank and continuity.

### Activating a line

For each chart take a unit vector $w_i$ along $\ker H$ in its $W_R$ and write $v_i=J_i w_i$. These six vectors lie in $\ker Y_6$ and still form a basis there, with a uniform lower bound on the smallest singular value. The phases are immaterial. If $\tau>0$, a unit eigenvector of $L$ for $\tau$ lies in that space. Its inner product with at least one $v_i$ has modulus bounded below. Select this chart. For $B[w]=(Jw)^*L(Jw)$ put $\rho=B[w_i]$. Thus
$$
 c_0\tau\le\rho\le C_0\tau,\qquad \|B\|\le C_0\tau.
$$
Now $\rho I-B$ vanishes on the chosen line, so take $\xi_0$ with $\mathcal L_R(\xi_0)=\rho I-B$ and $\|\xi_0\|=O(\tau)$. To obtain the determinant bound simultaneously, take
$$
 \xi=\xi_0+\varepsilon\sqrt\tau\,\eta_R .
$$
The added term has no linear cost in (9). The error in (9) is bounded by $C_2(\tau^2+\varepsilon^2\tau)$ for small parameters, with $C_2$ independent of the chosen chart and $0<\varepsilon\le1$. Fix $\varepsilon$ sufficiently small, then shrink the neighborhood. This gives $S_R(\xi)\succeq(c_0/2)\tau I$. Uniformly bounded Schur elimination and the frame isomorphism give $m\ge c_1\tau$ on the actual residual. Each coordinate of $\xi$ has modulus at least $c_2\sqrt\tau$, proving $|\Delta|\ge c_3\tau$ by (8). For $\tau=0$ take the common zero itself. This proves the lower bounds with no assumption on the ratios of the new eigenvalues.

## 4. Checking the hypotheses on both sides

Run the following in this directory with Python, NumPy, SymPy, python-flint and assertions enabled.

~~~text
python -B verify_birank.py
python -B verify_threshold.py
~~~

The first verifies the underlying example, including the product exclusions on both sides. The second calls the same interval construction of its exact factors and verifies the six charts and two bases. It uses no optimizer. The integer seeds in [verify_threshold.py](verify_threshold.py) came from a numerical search. They specify starting points for the certified solves.

In each chart, fix one entry of each of $x,y,b$ to one. Take the other entries in that order, real parts followed by imaginary parts, with starting denominator $10^{14}$. Use all four entries of $q$ and omit from $p$ the coordinate fixed in $b$. Let $f$ be these fourteen real equations. At a dyadic center $t$ and with a fixed approximate inverse $Z$, the checker proves by ball arithmetic
$$
 \|Zf(t)\|_\infty<4\cdot10^{-11},\qquad
 \|I-Zf'(u)\|_\infty<0.4 \quad(\|u-t\|_\infty\le10^{-10}).
$$
The step-one central differences give exact derivative identities since each individual real variable occurs at most linearly. Thus $u\mapsto u-Zf(u)$ contracts the box into itself and the Jacobian is invertible at its fixed point. These bounds enclose the exact starting state certified by [Biranks, Section 6](Biranks.md).

The checker forms $J^*YJ$ and verifies a nonsingular principal six-by-six block. Since $Y$ has rank six, solving those six rows with the other two coordinates free gives a basis of $W$. The two columns are stacked in a matrix with upper and lower blocks $r,s$. The two-by-two matrix with rows $c^*s,d^*r$ must be nonsingular. With $H=h^*r$ the code multiplies it by $(-H_2,H_1)^T$ and checks both entries are nonzero. This also verifies $H\ne0$. The same vector of coefficients gives the distinguished line via $JW$ in matrix notation. Finally an approximate left inverse with interval error norm below $1/2$ verifies independence of the six resulting twelve-vectors. In particular the six charts detect distinct zeros. Even exchanging $x,y$ gives the same line by (3).

These are homogeneous tests. Scaling $b$ and normalizing $x,y$ change the coordinates of $W$ by diagonal rescaling and the functionals by nonzero factors under that identification. One can use a coordinate vector for $z$ as long as the three rows are independent, which the code checks. At a common zero, adding multiples of $x,y$ to $z$ only adds multiples of $c,d$ to $h,k$, respectively. This does not affect the line since $c^*r=d^*s=0$ on $W$. Hence the unnormalized interval tests suffice.

For $R^\Gamma$ take the conjugated row directions and the same $b$. This exchanges $q,p$. The real derivative remains invertible because switching the omitted coordinate between the two vector equations is an invertible equation change at a zero by $b^*p=\overline{b^*q}$. The remaining tests, including the spanning property, are performed separately on that side.

**Scope.** The analytic arguments above are for independent review. No explicit neighborhood radius, independent verification, Lean proof or priority claim is intended. The [separable Hankel example](Paired.md) already rules out requiring a singular correction on every input. The rank-six result here rules out requiring a nonsingular one everywhere. The [partial transpose of the Hankel example](Boundary.md) rules out the paired test as a universal strategy even allowing both possibilities.
