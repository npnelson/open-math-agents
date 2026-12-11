# A finite-length result uniform over all counts

[Neighborhood.md](Neighborhood.md) removes the fixed-direction condition. The shorter proof here covers the dense perturbation case independently.

Let $A=\operatorname{diag}(a_i)$ and $B_0=\operatorname{diag}(b_i)$ be fixed positive definite matrices in dimension at least two. Assume both have simple spectra, no three points $(a_i,b_i)$ are collinear, and $V$ is a fixed Hermitian matrix with zero diagonal and **every** off-diagonal entry nonzero. Set $B=B_0+\epsilon V$.

**Theorem (written proof).** There exists $\epsilon_0>0$ such that for $0<|\epsilon|<\epsilon_0$ the refined lower bound holds strictly for **every** pair of positive integer counts $n,m$. The allowed perturbation size is independent of the counts.

More precisely, on each compact interval of ratios $r\in(0,\infty)$ the [planar tail comparison](FiniteMoments.md#4-a-planar-inequality-that-would-suffice) holds simultaneously at every threshold $u\ge0$ for sufficiently small perturbations. For the counts with $n/m$ close to zero or infinity we use spectral pinching instead. There is no quantitative perturbation radius here.

## Notation and plan

Write $p_i=a_i^r b_i$, $C=A^{r/2}BA^{r/2}$, $p_*=\max_i p_i$. Since $A$ is simple the pinching of $C$ is $\operatorname{diag}(p_i)$. With $g_u(t)=(t-u)_+^2$ define
$$
 Z=2\int_{x^r y>u} x^{2r}\,d\zeta_{A,B}(x,y),\qquad
 R=\operatorname{Tr}g_u(C)-\sum_i g_u(p_i).
$$
The desired planar inequality is $Z\ge R$, by section 4 of [FiniteMoments.md](FiniteMoments.md). We use the density and projection formulas of [Dinh–Le–Vuong, Theorem 3.1](https://arxiv.org/html/2610.31851v1#S3). In particular, for any real $s,h$,
$$
2\zeta_{A,B}\{y+sx>h\}
=\operatorname{Tr}(B+sA-hI)_+^2-\sum_i(b_i+sa_i-h)_+^2. \tag{1}
$$
This follows by smoothing $g_h$ in the projection formula. A line has zero planar mass. In particular $y+sx\le\lambda_{\max}(B+sA)$ throughout the support.

Suppose there is a sequence of failures with $\epsilon\to0$, $r$ in a fixed compact subinterval of $(0,\infty)$. Pass to subsequences so $r\to r_0>0$, and take $\epsilon>0$ by replacing $V$ with $-V$ if needed. Since failure implies $R>0$, we must have $u<\lambda_{\max}(C)$. We may assume $u\to u_0\in[0,M]$, where $M=\max_i a_i^{r_0} b_i$.

## 1. Segment test away from a unique maximizing vertex

For each $i<j$, put $x(t)=(1-t)a_i+ta_j$, $y(t)=(1-t)b_i+t b_j$, $w(t)=((1-t)a_i^{-r_0}+t a_j^{-r_0})^{-1}$. The measure $\epsilon^{-2}\zeta_{A,B}$ converges weakly to the sum over pairs of the uniform parameter measures on these segments weighted by $|V_{ij}|^2$. This follows by the monomial calculation in [FiniteMoments.md, section 2](FiniteMoments.md#2-positive-second-variation-in-every-degree). The threshold graphs have zero limiting mass since $x$ is nonconstant on each segment and $u_0 x^{-r_0}$ cannot agree with $y$ on an interval. Uniform convergence of the threshold functions on the spectral rectangle thus gives
$$
 \lim Z/\epsilon^2=2\sum_{i<j}|V_{ij}|^2\int_0^1 x(t)^{2r_0}\mathbf1_{x(t)^{r_0}y(t)>u_0}\,dt.
$$
We have the corresponding upper bound
$$
 \limsup R/\epsilon^2\le 2\sum_{i<j}|V_{ij}|^2\int_0^1 w(t)^2\mathbf1_{w(t)y(t)\ge u_0}\,dt.
$$
For rigor even at coincident thresholds, majorize $g_u''$ almost everywhere for all large sequence indices by a fixed smooth function equal to zero below $u_0-2\eta$ and two above $u_0-\eta$, between zero and two elsewhere. A double primitive minus $g_u$ is convex, so its trace gap under pinching is nonnegative by scalar Jensen in an eigenbasis. For the smooth primitive the usual trace Taylor expansion at the diagonal applies uniformly as $r\to r_0$. Its coefficient per pair is $|V_{ij}|^2(a_i a_j)^{r_0}$ times the integral of the chosen second derivative along the segment between the limiting $p_i,p_j$. One can obtain the formula first for polynomials by two marked insertions and then approximate the second derivative uniformly by polynomials. The error in the trace gap is bounded by the approximation error times $\operatorname{Tr}(C-\operatorname{diag}(p_i))^2/2$ by convex comparison with quadratics. Substitute the parameter $t w(t)a_j^{-r_0}$ and send $\eta\downarrow0$ to get the displayed upper bound.

Since $x^{r_0}>w$ on each open segment, the lower bound on $(Z-R)/\epsilon^2$ is strictly positive if $x^{r_0}y>u_0$ anywhere in an open segment. This handles $u_0<M$, a tie at the maximum (use the segment joining the maximizers), and any segment exceeding $M$. At $u_0=0$ the strict margin also holds.

We are left with $u_0=M$ reached at just one vertex, denoted $(a,b)$ with index $i$. Put $s_0=r_0 b/a$. The derivative along each outgoing segment gives
$$
 b_j+s_0a_j\le b+s_0a.
$$
There is at most one equality with $j\ne i$ by the hypothesis on collinearity.

## 2. Size of the comparison term near that vertex

Set $\delta=b-u/a^r$, which tends to zero. The isolated largest eigenvalue of $C$ is
$$
 a^r\left(b+\epsilon^2(J+o(1))\right),\qquad
 J=\sum_{j\ne i}\frac{|V_{ij}|^2}{b(a/a_j)^{r_0}-b_j}>0 .
$$
This is simple-eigenvalue perturbation, uniform near $r_0$ by the positive gap. Only this eigenvalue and the corresponding diagonal entry can contribute. Thus
$$
 R=a^{2r}\big[(\delta+\epsilon^2(J+o(1)))_+^2-\delta_+^2\big].\tag{2}
$$
In particular $\delta\ge-(J+o(1))\epsilon^2$ on a failing sequence. Put $D=\delta_++\epsilon^2$ so that $|\delta|=O(D)$ and $R=O(D\epsilon^2)$.

## 3. Strict supporting line

Suppose every inequality $b_j+s_0a_j<b+s_0a$ is strict. Let $s=r u a^{-r-1}\to s_0$ and $h=u a^{-r}+sa$. The top of $B+sA$ is
$$
 b+sa+\epsilon^2(G+o(1)),\qquad
 G=\sum_{j\ne i}\frac{|V_{ij}|^2}{b+s_0(a-a_j)-b_j}>J .
$$
The last comparison follows from the strict tangent inequality for $x\mapsto b(a/x)^{r_0}$ at $a$.

On the support with $y+sx>h$ we have $|x-a|=O(D)$. Indeed the same vertex remains uniquely dominant for $s\pm\eta$ with fixed small $\eta>0$. By (1) and simple perturbation at these slopes, $y+(s\pm\eta)x\le b+(s\pm\eta)a+O(\epsilon^2)$, giving both bounds. Taylor expansion of $u x^{-r}$ now shows that, on the support, $y+sx>h+K D^2$ implies $x^r y>u$ for some fixed $K>0$. Since $x^{2r}/a^{2r}=1+O(D)$ there, (1) gives
$$
 Z/a^{2r}\ge(1-O(D))\big[(\delta-K D^2+\epsilon^2(G+o(1)))_+^2-(\delta-K D^2)_+^2\big].
$$
If $\delta/\epsilon^2\to+\infty$ this divided by $\delta\epsilon^2$ has lower limit at least $2G>2J$. Otherwise pass to a further subsequence with $\delta/\epsilon^2\to v\ge-J$. After division by $\epsilon^4$ the two bounds compare as $(v+G)_+^2>(v+J)_+^2$, with the same $v_+^2$ subtraction. Both contradict failure.

## 4. Tangency to one other vertex

Let $j$ be the unique other index with $b_j+s_0 a_j=b+s_0a$ and put $d=a_j-a\ne0$. Take $h=L D$ where $L\to\infty$ slowly enough that $L^2 D\to0$ and $L|r-r_0|\to0$. Put $\eta=\epsilon/\sqrt h$, so $\eta\to0$. Consider the shrinking region
$$
 x=a+h d \tau,\qquad y=b-s_0 h d\tau+\epsilon\sqrt h\,z,
 \qquad 1\le\tau\le 2,\qquad |V_{ij}|/2\le z\le |V_{ij}|.
$$
It lies above the threshold for all sufficiently large sequence indices. In fact
$$
 y-u x^{-r}=\delta+\epsilon\sqrt h\,z+
 O((|r-r_0|+|\delta|)h+h^2)=\delta+\epsilon\sqrt h\,z+o(D).
$$
If $\delta\ge\epsilon^2$ it dominates the error. Otherwise $D\le2\epsilon^2$, $\delta\ge-O(\epsilon^2)$ and $\epsilon\sqrt h/D\to\infty$.

On this region $k(x,y)\ge c_0\eta$ for a fixed $c_0>0$. To see it, look for a nonreal zero of
$$
 \det(B-yI+(s_0+\eta w)(A-xI)).
$$
The block excluding $i,j$ has a uniformly bounded inverse for bounded complex $w$, since all other diagonal gaps at $s_0$ are nonzero. Eliminate it, with correction $O(\epsilon^2)$ in every entry of the remaining two-by-two matrix. Divide the first row and column by $\sqrt{h\eta}$ and the second by $\sqrt\eta$. Their product of divisors is $\epsilon$. The scaled matrix converges uniformly on compact $w$ sets to
$$
 \begin{pmatrix}
 -z-d\tau w & V_{ij}\\
 \overline{V_{ij}} & d w
 \end{pmatrix}.
$$
Indeed the correction divided by $h\eta$ is $O(\eta)$ and that divided by $\eta$ is $O(h\eta)$. The second diagonal also has the vanishing term $-h(z+d\tau w)$. The determinant equation in the limit is
$$ d^2\tau w^2 + d z w+|V_{ij}|^2=0.$$
Its discriminant is uniformly negative on the parameter rectangle. Thus a nonreal root with imaginary part bounded away from zero persists, by continuity of polynomial roots or Rouché on small disks and compactness. Since $x$ avoids $\operatorname{spec}A$ in this region, $-(s_0+\eta w)$ is an eigenvalue of $(B-yI)(A-xI)^{-1}$. This proves the density estimate using [the formula for $k$](AllLongWords.md#1-a-compact-set-controlling-the-exponential-rate).

The region has area a fixed positive multiple of $h\epsilon\sqrt h$. Therefore $Z$ is at least a fixed positive multiple of $h\epsilon^2=L D\epsilon^2$, contradicting (2). This exhausts the compact-ratio proof.

## 5. Ratios near the two ends

Here we compare directly to the original exponential target. Write $H=\log A$, $K_\epsilon=\log B$, and first consider $r=n/m$ near zero. Let $\beta_i(\epsilon)$ and $v_i(\epsilon)$ denote analytic eigenvalues and normalized eigenvectors of $B$, labeled at the diagonal. Write $\lambda_i(r,\epsilon)$ for the eigenvalues of $K_\epsilon+rH$ continuing $\log b_i$ near $(0,0)$. They are jointly analytic by simplicity. Define
$$
 F_i(r,\epsilon)=\log\beta_i(\epsilon)+r\log\langle v_i,A v_i\rangle-\lambda_i(r,\epsilon).
$$
It vanishes at $r=0$ and at $\epsilon=0$. Its derivative in $\epsilon$ at zero vanishes identically for small $r$, by the zero diagonal of $V$ and first-order eigenvalue perturbation. Thus $F_i=r\epsilon^2 G_i$ with analytic $G_i$. Differentiating in $r$ at zero yields the scalar Jensen difference $\log\langle v_i,A v_i\rangle-\langle v_i,H v_i\rangle$. Consequently
$$
 G_i(0,0)=\sum_{j\ne i}\frac{|V_{ij}|^2}{(b_i-b_j)^2}
 \left(\frac{a_j}{a_i}-1-\log\frac{a_j}{a_i}\right)>0 .
$$
This uses the first-order eigenvector expansion, with the squared overlaps off the $i$th site of order $\epsilon^2$. The inequalities hold on one common rectangle since there are finitely many indices. Pinching $A$ in the $B$ basis bounds the word mean below by $\sum_i\beta_i^m\langle v_i,A v_i\rangle^n$, which is strictly greater than $\operatorname{Tr}\exp(nH+mK_\epsilon)$ by these inequalities.

For $s=m/n$ near zero, use $\log a_i+s\log b_i$ minus the corresponding eigenvalue of $H+sK_\epsilon$. Again the difference has the factor $s\epsilon^2$. The limiting coefficient comes from $\log b_i-\langle e_i,K_\epsilon e_i\rangle$ and equals
$$
 \sum_{j\ne i}\frac{|V_{ij}|^2}{(b_i-b_j)^2}
 \left(\frac{b_j}{b_i}-1-\log\frac{b_j}{b_i}\right)>0.
$$
Indeed $b_i=\langle e_i,B e_i\rangle$ and one uses the same squared overlaps. Pinch $B$ in the $A$ basis. This step uses [Dinh–Le–Vuong, Theorem 4.2](https://arxiv.org/html/2610.31851v1#S4).

On the remaining compact interval of ratios, the tail comparison gives the product moment inequality for $m\ge2$. Strictness follows from the strictly positive tail gap near $u=0$ in section 1, using the layer formula in [RealPencil.md](RealPencil.md#3-exact-scope). The product dominates the exponential by Araki–Lieb–Thirring and Lie–Trotter. When $m=1$ in this interval there are only finitely many $n$ to check, and strict Golden–Thompson applies. This proves the theorem.

All arguments here are on paper. The matrix simplicity, collinearity and coupling assumptions in this note are sufficient conditions for the uniform small-perturbation result. They are not needed for [the earlier pair-dependent eventual theorem](AllLongWords.md).
