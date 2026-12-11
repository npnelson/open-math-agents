# A uniform neighborhood of a commuting pair

**Written theorem.** Let $A_0,B_0$ be commuting positive definite matrices, each with simple spectrum. Suppose no three joint eigenvalue points in the plane are collinear. There is an open neighborhood of $(A_0,B_0)$ on which the refined BMV lower inequality holds for **every pair of positive integer counts at once**. It is strict for noncommuting pairs there.

For each fixed compact interval in $0<r\le1$, the stronger [planar inequality](FiniteMoments.md#4-a-planar-inequality-that-would-suffice) holds in a neighborhood simultaneously for all ratios in the interval and all thresholds $u\ge0$. This removes the restriction to a fixed perturbation direction in [UniformPerturbation.md](UniformPerturbation.md). It does not give a global radius. The proof uses the positive planar density from [Dinh, Le and Vuong](https://arxiv.org/html/2610.31851v1#S3).

## 1. Reduction and notation

Assume a sequence of failures approaching the given pair. Diagonalize $A$ near the original basis. Write
$$ A=\operatorname{diag}(a_i),\quad B=\operatorname{diag}(b_i)+V,\quad V_{ii}=0,\quad V\to0 . $$
The coordinates $a_i,b_i$ may vary. We use a superscript $0$ for their limits, or explicitly say when a calculation is at the limit. All little-oh estimates refer to this sequence after taking subsequences. All spaces have fixed finite dimension. Define
$$
 p_i=a_i^r b_i,\quad C=A^{r/2}BA^{r/2},\quad g_u(t)=(t-u)_+^2,\quad
 R=\operatorname{Tr}g_u(C)-\sum_i g_u(p_i),\qquad
 Z=2\int_{x^r y>u} x^{2r}\,d\zeta_{A,B}(x,y).
$$
We must exclude $Z<R$. Since then $u<\lambda_{\max}(C)$ we can assume $u\to u_0\ge0$ and $r\to r_0\in(0,1]$. Partition the indices into $H,T,L$ as $p_i^0=(a_i^0)^{r_0}b_i^0$ is above, equal to, or below $u_0$. If $T$ is nonempty then $u_0>0$.

Two facts about trace variations will be useful. For a diagonal matrix with entries $p_i$ and a small off-diagonal Hermitian perturbation $W$, the second-order contribution of a pair $i<j$ to a smooth trace function $g$ is
$$
 |W_{ij}|^2\int_0^1 g''((1-t)p_i+t p_j)\,dt .
$$
This follows first for polynomials by marking two insertions. For smooth functions it follows by uniform approximation of the second derivative and convex comparison with quadratics as in [the fixed-direction proof](UniformPerturbation.md). The trace gap upon discarding an off-block perturbation is nonnegative for convex functions by scalar Jensen, since pinching is averaging unitary conjugations. These observations apply to a subset of entries only when the discarded entries correspond to such a pinching.

## 2. The trace cost of each type of coupling

Use the scale $h=\max |V_{ij}|$ over off-diagonal pairs meeting $H$, zero for an empty set. First pinch all $H$ sites separately, leaving the whole $T,L$ block. The contribution to $R$ is at most
$$
 \sum_{i<j:\,\{i,j\}\cap H\ne\varnothing}
 |V_{ij}|^2\,Q_{ij}+o(h^2),\qquad
 Q_{ij}=2(a_i^0 a_j^0)^{r_0}\int_0^1\mathbf1_{(1-t)p_i^0+t p_j^0\ge u_0}\,dt. \tag{1}
$$
Indeed use smooth majorants of $g_u''$ tending to $2\mathbf1_{[u_0,\infty)}$ as described in the fixed-direction proof. Taylor expand at the pinched matrix, whose limit is diagonal. The linear term vanishes, including for the smooth majorant. The bound follows by first taking a limsup after division by $h^2$, then narrowing the majorant. When $h=0$ the cost is zero. All similar error estimates below are taken as zero when their scale is zero.

For $i\in T$ set $\rho_i=\|V_{iL}\|_2$. By extraction, each row is either zero throughout or has a limiting unit direction $v_{ik}=\lim V_{ik}/\rho_i$, $k\in L$. For $i\ne j$ in $T$ let $\ell_{ij}(x)$ be the line through their **limiting** spectral points. Put
$$
 d_{ij,k}=\ell_{ij}(a_k^0)-b_k^0,\qquad
 U_{ij}=V_{ij}+\sum_{k\in L}\frac{V_{ik}V_{kj}}{d_{ij,k}},\qquad
 w=\max_{i<j\in T}|U_{ij}|.
$$
These denominators are nonzero by noncollinearity. Take $w=0$ if the set is empty. On the diagonal let $\ell_{ii}$ be the tangent at $a_i^0$ to $f(x)=u_0 x^{-r_0}$ and use the same formula for $d_{ii,k}$ (which may vanish). Call a nonzero row regular if $d_{ii,k}>0$ for all $k$ with $v_{ik}\ne0$. For a regular row set
$$ G_i=\sum_{k:\,v_{ik}\ne0}|v_{ik}|^2/d_{ii,k}.$$

In this section we may replace each off-diagonal $U_{ij}$ by $U_{ij}+o(\rho_i\rho_j)$ without altering the proof below. Such an error is required to vanish if either row is zero. The specific choice used later is made before normalization in section 3.

We claim there are fixed positive numbers $J_i$, with $J_i<G_i$ on regular rows, such that the remaining contribution to $R$ is at most
$$
 \sum_{i\in T} a_i^{2r}
 \left[(\delta_i+J_i\rho_i^2)_+^2-(\delta_i)_+^2\right]
 +2\sum_{i<j\in T}(a_i a_j)^r|U_{ij}|^2,\qquad \delta_i=b_i-u/a_i^r. \tag{2}
$$

To prove this, $C_{LL}-uI$ is uniformly negative definite. Completing the square in this block gives an upper bound on $C_{T\cup L,T\cup L}-uI$ by the direct sum of its Schur complement and zero. Ordered eigenvalue monotonicity applies to the squared positive part. After removing the outer congruence by $\operatorname{diag}(a_i^{r/2})$ on $T$, the Schur complement is
$$
 \operatorname{diag}(\delta_i)+V_{TT}
 +V_{TL}\left[u A_L^{-r}-B_{LL}\right]^{-1}V_{LT}.
$$
Subtract the diagonal $\delta_i$ and the off-diagonal $U_{ij}$. Divide row and column $i$ of the remainder by $\rho_i$ (zero rows omitted). The limit is the Hermitian matrix $N$ with
$$
 F_k=f(a_k^0)-b_k^0>0,\qquad
 N_{ii}=\sum_k |v_{ik}|^2/F_k,\qquad
 N_{ij}=\sum_k v_{ik}\overline{v_{jk}}\left(1/F_k-1/d_{ij,k}\right)\quad(i\ne j).
$$

On regular rows $\operatorname{diag}(G_i)-N$ is positive **definite**. For each $k$ restrict to regular indices with $v_{ik}\ne0$. On this set the matrix
$$
 Z_{ij}^{(k)}=\frac{f(a_k^0)-\ell_{ij}(a_k^0)}{F_k}
$$
is a Gram matrix. Indeed $f(x)=\int (x+t)^{-1}\,d\nu(t)$ with a positive Stieltjes measure (a point mass at zero for $r_0=1$, otherwise density $u_0\sin(\pi r_0)t^{-r_0}/\pi$). The error of linear interpolation of a reciprocal at $x$ is
$$
 \frac{(x-a_i^0)(x-a_j^0)}{(x+t)(a_i^0+t)(a_j^0+t)} .
$$
This includes the tangent when $i=j$. The Gram vectors are nonzero and distinct, since $a_k^0$ differs from all the nodes and $(a_k^0-a)/(a+t)$ is strictly decreasing in $a$. The diagonal of $Z^{(k)}$ is below one by regularity, so every entry has absolute value less than one. Hence the matrix
$$
 \left(\frac1{d_{ij,k}}-\frac1{F_k}\right)_{ij}
 =\frac1{F_k}\sum_{\ell\ge1} (Z^{(k)})^{\circ\ell}
$$
is positive definite. For strictness, a linear functional on the span of the Gram vectors can be chosen with distinct nonzero values on them by avoiding finitely many hyperplanes. Evaluating the first several tensor powers with this functional gives an invertible Vandermonde matrix. Thus no nonzero coefficients annihilate all tensor powers. Now multiply the rows and columns by $v_{ik}$ and their conjugates and sum over $k$. Every regular row is covered.

It follows that on regular rows one can decrease the $G_i$ slightly to positive $J_i$ retaining strict domination of $N$. Choose the remaining $J_i$ sufficiently large to extend strict domination to all nonzero rows by a Schur complement. The same inequality holds eventually along the sequence. Restoring the factors gives the desired diagonal upper bound plus the off-diagonal $U$. The trace cost of that off-diagonal is at most its squared Hilbert–Schmidt norm by convex pinching applied to $t^2-(t_+)^2$. This proves (2).

## 3. A common normalization and the mass along chords

First make the following adjustment to $U$. For each pair $i,j$ in $T$ take the real crossing and eliminated inverse described below (their definition only uses $A,B$). The Schur correction to $V_{ij}$ there is minus the product of its two incident rows with this inverse between them. In forming the correction, temporarily omit sites in $H$ from both incident rows and keep all their entries on $L$. On other $T$ sites $k$, keep $V_{ik}$ only when $|V_{ik}|\le K\rho_i\rho_k$, and use the same rule on the other row. Here $K$ is a fixed constant exceeding $2+2\max_{i,j,k}|1/d_{ij,k}|$ over **distinct** $i,j\in T$, $k\in L$ (use zero for an empty maximum). Keep the full inverse unchanged. Define the adjusted $U_{ij}$ to be $V_{ij}$ plus this truncated correction, with conjugate entries on reversal.

The kept parts outside $L$ are $o(\rho_i)$ and $o(\rho_j)$, and the inverse tends to the diagonal with entries $-1/d_{ij,k}$ on $L$. Thus the adjustment to the old $U$ is $o(\rho_i\rho_j)$ as allowed above. Let $w$ now denote the maximum modulus of the adjusted entries. Every omitted entry between $T$ sites has modulus at most $2w$ eventually, by the choice of $K$ and the expansion of the adjusted $U$ for that pair. There is no dependence of the truncation rule on $w$.

On another subsequence let $T_+$ denote the nonzero rows with $\delta_i+J_i\rho_i^2>0$ throughout. Use
$$
 D_i=(\delta_i)_++\rho_i^2,\qquad
 \sigma^2=h^2+w^2+\sum_{i\in T_+}\rho_i^2D_i .
$$
This is positive by (1)–(2) and the assumption of failure. All the displayed contributions divided by $\sigma^2$ are bounded. Take subsequences for the ratios and normalized coefficients used below. A row is called significant when $i\in T_+$ and $\rho_i^2D_i/\sigma^2$ has positive limit. On such a row $\sigma=o(\rho_i)$, since $D_i\to0$. All couplings from $i$ to $H$ or other $T$ sites are then $o(\rho_i)$, since $V_{ij}=U_{ij}+O(\rho_i\rho_j)$ on $T$.

We first estimate $Z$ along the open segments meeting $H$ or joining two $T$ sites. Let $e_{ij}=V_{ij}$ for pairs meeting $H$ and $e_{ij}=U_{ij}$ for the latter pairs. If $\gamma=\lim e_{ij}/\sigma\ne0$, the contribution to $\liminf Z/\sigma^2$ close to this segment is at least
$$
 2|\gamma|^2\int_0^1 x(t)^{2r_0}\mathbf1_{x(t)^{r_0}y(t)>u_0}\,dt, \tag{3}
$$
where $(x(t),y(t))$ parametrizes its limiting endpoints in order. This exceeds the corresponding cost in (1) or (2), by the change of parameter and strict convexity in [UniformPerturbation.md, section 1](UniformPerturbation.md#1-segment-test-away-from-a-unique-maximizing-vertex). In particular if both endpoints are on the threshold, the open segment lies strictly above the graph. Compact subsegments avoiding all other segment intersections, vertex abscissae and threshold contacts suffice by exhaustion. No two distinct segments overlap in positive length.

Here are details that allow $\sigma$ to be much smaller than the largest matrix perturbation. Near the parameter $s_*$ where $b_i^0+s_*a_i^0=b_j^0+s_*a_j^0=\lambda_*$, eliminate all other sites from $B+sA-\lambda I$. Their block has uniformly bounded inverse in a complex neighborhood. The two diagonal entries of the resulting two-by-two Schur complement have a common real zero $(s',\lambda')\to(s_*,\lambda_*)$, by the implicit function theorem since $a_i^0\ne a_j^0$. Their derivatives in $(s,\lambda)$ converge to $(a_i^0,-1),(a_j^0,-1)$. The derivatives of the off-diagonal tend to zero. Its value $e'_{ij}$ at the common zero satisfies
$$
 e'_{ij}=e_{ij}+o(\sigma)\quad\text{for pairs meeting }H,
 \qquad e'_{ij}=U_{ij}+o(\sigma)\quad\text{for }i,j\in T. \tag{4}
$$
For the first estimate one incident row has norm $O(h)$ and the other tends to zero. For the second, every omitted entry in the adjusted formula is $O(h+w)$, whereas the opposite incident row tends to zero. This proves (4).

To prove (3), use $x=x(t)$, $y=\lambda'-s'x+\sigma z$, $s=s'+\sigma q$ and $\lambda=y+s x$. Dividing the Schur complement by $\sigma$, its limiting diagonal is $q(a_i^0-x)-z,q(a_j^0-x)-z$ and off-diagonal pair $\gamma,\overline\gamma$. Write $d=a_j^0-a_i^0$. Where $z^2<4|\gamma|^2 t(1-t)$ the limiting determinant has a nonreal conjugate pair. By convergence of analytic functions on compact sets, a nonreal root persists. Since $-s$ is then an eigenvalue of $(B-yI)(A-xI)^{-1}$, the density formula gives
$$
 \liminf k(x,y)/\sigma\ \ge\
 \frac{\sqrt{4|\gamma|^2 t(1-t)-z^2}}{2\pi |d|t(1-t)}.
$$
Integrate in $z$ using the semicircle area, $dx=|d|\,dt$ in absolute value, $dy=\sigma\,dz$ at fixed $x$, and Fatou. This proves (3).

## 4. Contributions in shrinking neighborhoods of significant vertices

All limits in this section concern a significant row $i$. Suppress its subscript, write $a=a_i$, $b=b_i$, $\rho=\rho_i$, $D=D_i$, $\delta=\delta_i$. The full off-diagonal row divided by $\rho$ has limit $v$ on $L$ and zero elsewhere. Denote $s_0=r_0 b^0/a^0$. We will obtain a strict excess on scale $\rho^2 D$ over its diagonal cost in (2). These neighborhoods are disjoint from one another and from every fixed truncated strip in section 3 since no three vertices are collinear.

### 4a. The cost is negligible compared to the available mass on an irregular row

Take $j\in L$ with $v_j\ne0$ and $d_{ii,j}\le0$. Put $d=a_j^0-a^0$, $s_*=(b^0-b_j^0)/d$, so $d(s_0-s_*)=-d_{ii,j}\ge0$. Let $s'$ solve
$$
 b+s'a=\lambda_j(B_{\widehat i}+s' A_{\widehat i})
$$
near $s_*$, where the subscript deletes site $i$ and the eigenvalue is the simple branch from $j$. Existence follows from the distinct slopes and noncollinearity. This moving center accounts for any larger perturbation on the other sites.

Take $h'=K' D$ with $K'\to\infty$ sufficiently slowly that $(K')^2D\to0$ and $K'(|s'-s_*|+|r u a^{-r-1}-s_0|)\to0$. Put $\eta=\rho/\sqrt{h'}$. Consider
$$ x=a+h'd t,\qquad y=b-s'h'd t+\rho\sqrt{h'}\,z,\qquad 1\le t\le2,\quad |v_j|/2\le z\le |v_j|.$$
The threshold difference is $\delta+h'dt(s_0-s_*)+\rho\sqrt{h'}z+o(D)$, strictly positive since $\delta>-J_i\rho^2$ and either $\delta\ge\rho^2$ or $D\le2\rho^2$.

At $s=s'+\eta q$ take the determinant of $B+sA-(y+sx)I$. Use an analytic diagonalization on the deleted block near $s'$ for the branch from $j$ or just its analytic rank-one spectral projection and the complementary subspace. It can be chosen unitary on the real axis with uniformly bounded analytic extensions on a common small disk, by the uniform spectral separation there (normalize the projected coordinate vector on the real axis and analytically continue). All but the two distinguished sites can then be eliminated with correction $O(\rho^2)$ to the first diagonal. Divide the respective rows and columns by $\sqrt{h'\eta}$ and $\sqrt{\eta}$. The limit has diagonal $-z-dtq,dq$ and off-diagonals $v_j,\overline{v_j}$. Thus
$$ d^2 t q^2+d z q+|v_j|^2=0 $$
has roots with imaginary parts bounded away from zero. The density is bounded below by a fixed positive multiple of $\eta$ on this rectangle, by root persistence as in section 3. Its area is proportional to $h'\rho\sqrt{h'}$. Consequently $Z/(\rho^2 D)$ tends to infinity on this contribution, whereas the diagonal cost divided by $\rho^2D$ stays bounded.

### 4b. Regular row with $\delta/\rho^2\to+\infty$

Use the same coordinates as in 4a for each $j$ with $v_j\ne0$, but now $h'=\delta$. The threshold difference divided by $\delta$ tends to $1-d_{ii,j} t$ on compact subsets. Use $0<t<1/d_{ii,j}$, exhausting by compact subintervals. The limiting density divided by $\eta$ is bounded below by the contribution of the two roots, namely
$$\frac{\sqrt{(4t|v_j|^2-z^2)_+}}{2\pi |d|t}.$$
This follows from the same scaled determinant since $\eta\to0$. The strips for distinct $j$ separate on compact subintervals away from $t=0$ because their limiting slopes are distinct and their widths are $o(h')$. Integrating in $z,t$ gives a lower bound $2(a^0)^{2r_0}G_i$ after division by $\rho^2\delta$. The diagonal cost has limit $2(a^0)^{2r_0}J_i$, strictly smaller.

### 4c. Regular row with $\delta/\rho^2\to v_*\ge-J_i$

Here use the coordinates
$$ x=a+\rho^2 X,\qquad y=b+\rho^2(Y-s_0 X).$$
The threshold holds in the limit for $Y>-v_*$. For complex $s=s_0+w$ off the real axis, eliminate the entire block except $i$ in $B+sA-(y+sx)I$. Dividing its scalar Schur complement by $\rho^2$ gives the limiting root equation
$$
 Y+wX=\sum_{j:v_j\ne0}\frac{|v_j|^2}{d_{ii,j}-w(a_j^0-a^0)}.
$$
All nonreal roots persist, with multiplicity. Put $g_j=|v_j|^2/d_{ii,j}>0$, $t_j=d_{ii,j}/(a_j^0-a^0)$, and $G=\sum g_j=G_i$. The $t_j$ are distinct, real and nonzero. Equivalently,
$$
 X=F(w):=\frac{G-Y}{w}-\sum_j\frac{g_j}{w-t_j}.
$$
For each fixed $Y<G$, $Y\ne0$, the integral over real $X$ of the sum of absolute imaginary parts of these roots divided by $2\pi$ equals
$$
 G-Y-(-Y)_+ . \tag{5}
$$
A proof follows below. Thus by Fatou in the rescaled coordinates, the contribution divided by $(a^0)^{2r_0}\rho^4$ has lower limit at least
$$
 2\int_{-v_*}^G (G-Y-(-Y)_+)\,dY
 =(v_*+G)^2-(v_*)_+^2.
$$
This strictly exceeds $(v_*+J_i)_+^2-(v_*)_+^2$. In applying Fatou one may first take bounded $X,Y$ and then exhaust the plane. The single line $X=0$ is irrelevant.

**Proof of (5).** For $\operatorname{Im}X>0$ the rational equation has exactly one lower half-plane root $w(X)$, counted with multiplicity. This follows near $X=i\infty$ by the residues, only one of which is positive, and then by continuation since no real root or root at infinity is possible there. This root is simple and analytic. At infinity $w(X)=(G-Y)/X+O(X^{-2})$. The only possible unboundedness at a finite real boundary point is at zero. Since $F(w)=-Y/w+O(w^{-2})$ at infinity, the unique escaping branch near zero has expansion $-Y/X+O(1)$ and is selected in the lower half-plane just when $Y<0$. Subtract $(-Y)_+/X$ from $w(X)$. The result is bounded at zero and at every other finite boundary point. Away from finitely many real critical values and zero, any nonreal roots on the boundary must be a single conjugate pair, the lower member being the limit of $w(X)$. The imaginary part vanishes outside a compact interval by the simple real poles of $F$. Integration on an upper semicircle, with diameter approached from above, now shows that the integral of minus the boundary imaginary part divided by $\pi$ equals its coefficient of $1/X$ at infinity. This gives (5).

## 5. Conclusion

All lower bounds just used are on disjoint portions of the planar measure after compact truncations. Thus they can be added before exhaustion. On division by $\sigma^2$, terms for nonsignificant rows in (2) tend to zero, as do terms in (1) and the off-diagonal part of (2) with zero normalized coupling. Every nonzero normalized coupling gives a strict gain by (3). Every significant row gives a strict gain by section 4. At least one such gain occurs by the definition of $\sigma$. This contradicts $Z<R$ and proves the uniform planar statement.

For ratios approaching zero, use the endpoint proof of [UniformPerturbation.md](UniformPerturbation.md#5-ratios-near-the-two-ends) with the following uniformity detail. Let $\gamma_i=(\sum_{j\ne i}|V_{ij}|^2)^{1/2}$. Write $V$ as the deleted block perturbation plus $\gamma_i$ times the normalized incident row and its adjoint. If $\gamma_i=0$ the coordinate contributes equality. Otherwise pass to a convergent subsequence of unit row directions. The endpoint difference
$$
 \log\beta_i+r\log\langle v_i,A v_i\rangle
 -\lambda_i(\log B+r\log A)
$$
uses the eigenpair $(\beta_i,v_i)$ of $B$ near the $i$th site and the corresponding eigenvalue branch of the logarithmic sum. It vanishes at $r=0$, and is even in the incident row parameter by conjugating by the sign change at site $i$. It vanishes when that parameter is zero. Simplicity gives smooth analytic dependence on the parameters near the limit, also with the deleted block as a parameter. Thus division by $r\gamma_i^2$ extends continuously. At the limit its value is
$$
 \sum_{j\ne i}\frac{|v_{ij}^{\rm row}|^2}{(b_i^0-b_j^0)^2}
 \left(a_j^0/a_i^0-1-\log(a_j^0/a_i^0)\right)>0
$$
for the limiting unit direction $v^{\rm row}$ by elementary eigenvector perturbation. Hence for small ratios the pinched trace at $B$ suffices for all nearby pairs. The same reasoning applies with the two matrices interchanged.

Finally take the smaller count first, since the hypotheses on the limiting pair are symmetric. The small ratios have just been covered. The remaining ratios form a compact subset of $(0,1]$, where the upper tails imply the moment inequality by [layer integration](RealPencil.md#3-exact-scope). Strictness for noncommuting pairs follows from $\Delta_r(0)>0$ in the two-letter integral formula there and continuity of $\Delta_r$ at zero when the larger count exceeds two. For larger count equal to two use $\Delta_r(0)$ itself, and for $(1,1)$ use strict Golden–Thompson. Commuting pairs give equality directly.

The conclusion is local and the analytic proof is on paper. All sequence choices were made after assuming a failure in every neighborhood of a fixed simple commuting pair in general position. The proof supplies no uniform neighborhood as spectra collide or three of the limiting points become collinear.
