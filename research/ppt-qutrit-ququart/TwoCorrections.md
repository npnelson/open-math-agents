# What two and three corrections can recover

Fix one balanced pair in the rank-six $3\otimes4$ problem. As in [OneCorrection](OneCorrection.md), write its two rows as $(a,b),(b,c)$ with two coordinates per block. A term is admissible if its full three-by-four matrix has rank at most two. It is a line term if the tested rows are dependent, and a correction otherwise. Use
$$
       C(h)=\|a-Ub\|_P^2+\|c-Vb\|_Q^2,\qquad P,Q\succ0,\qquad
       e=B^{-1/2} b,\qquad h=(a,b,c),
$$
where $B\succ0$ is the original covariance of $b$. The budget $\beta$ is the original expectation of $C$. We minimize total cost subject to $\sum e_i e_i^*=I_2$.

Let $m$ be the line minimum, $m_j$ the minimum with at most $j$ corrections, and $m_*$ the unrestricted admissible minimum. Define
$$
        d_j=m-m_j,\qquad g=m-m_* .
$$
All minima exist and $m_4=m_*$ by [weight elimination](RowCovariances.md). Drop zero pivots, keep at most four terms, put the possible corrections first and take a limit using boundedness from the cost and pivot. The condition on the full matrix rank and the line condition are closed.

**Results for review.** Three corrections recover at least half of $g$. Two can recover an arbitrarily small fraction even on a fixed strictly PPT example, but satisfy a quadratic lower bound of sharp order. The guarantees apply without PPT. A [separate local theorem](LineBoundary.md) addresses the actual PPT budget uniformly over costs.

## 1. A two-ray budget test

For line slopes $z\ne0$, write $D_z$ for the cost on $(zb,b,z^{-1}b)$ in normalized pivot coordinates. Denote the unique optimal line dual by $J_0$, so $J_0\preceq D_z$ for all $z$ and $\operatorname{tr}J_0=m$. Suppose $\delta=m-\beta>0$ and put
$$
 \mathcal S_\beta=\{J=J^*:\operatorname{tr}J=\beta,\ J\preceq D_z\text{ for all }z\ne0\}.
$$
It is compact by the fixed trace and one matrix upper bound. It contains $J_0-\delta I/2$.

Then $m_2\le\beta$ if and only if there are two admissible vectors $h_i$ with unit pivots $u_i$ and weights $\lambda_i\ge0$ summing to one, such that
$$
      \sum_{i=1}^2\lambda_i C(h_i)
      \ \le\ \min_{J\in\mathcal S_\beta}
        \operatorname{tr}\Big(J\sum_{i=1}^2\lambda_i u_i u_i^*\Big). \tag{22}
$$
Repetitions are allowed and the weights are for the dual test. They need not be the optimal primal weights.

Indeed for fixed rays the dual maximizes the trace under the line constraints and $u_i^*Ju_i\le C(h_i)$, as in [Phases, (15)](Phases.md). There is a feasible dual of trace greater than $\beta$ precisely when some $J$ in the slice satisfies both extra constraints strictly. Subtract a scalar identity for one direction, and mix with a little $J_0$ for the converse. Absence of such a strict point means the compact convex image
$(u_i^*Ju_i-C(h_i))_{i=1}^2$ misses the open negative quadrant. Separation gives the nonnegative weights in (22), and the converse is immediate. Finally optimize over the two rays.

## 2. A quadratic two-correction bound

Take any line optimum with unit pivot directions $v_l$, squared lengths $p_l>0$ and slopes $z_l$. As in [equations (17) and (21)](OneCorrection.md),
$$
 D_{z_l}-J_0=\rho_l(I-v_lv_l^*),\qquad L=\sum_l p_l/\rho_l .
$$
Use $1/L=0$ if any $\rho_l=0$. For any line-feasible $J$ of trace $m-d$, writing $J_0-J=dI/2+v\cdot\sigma$ in Pauli matrices gives
$$
             \|v\|\le \sqrt{d^2/4+d/L}.
$$
Indeed $\det(J_0-J)+\rho_l v_l^*(J_0-J)v_l\ge0$ at every contact, and $\sum p_l v_l v_l^*=I$.

Take **any** admissible trial frame of cost $\tau\le m$ without zero pivots. Scale each term down or up to unit pivot $u_i$, denote this scaled vector by $h_i$, and write the original pivot as $\sqrt{2w_i}\,u_i$. Define
$$
 u_i u_i^*=(I+n_i\cdot\sigma)/2,\quad
 s_i=u_i^*J_0u_i-C(h_i),\quad H=\sum_i w_i n_i n_i^T .
$$
The $n_i$ are unit real three-vectors, $\sum w_i=1$, $\sum w_i n_i=0$, and $m-\tau=2\sum w_i s_i$. Then
$$
 \boxed{\quad m-\tau\ \le\ d_2+\alpha\sqrt{d_2^2+4d_2/L},\qquad
       \alpha=\sqrt{\frac{1-\operatorname{tr}(H^2)}2}\ \le\ \frac1{\sqrt3} .\quad} \tag{23}
$$
Thus $m_2\le\beta$ follows if $m-\tau\ge\delta+\alpha\sqrt{\delta^2+4\delta/L}$ when $\delta>0$.

**Proof.** For each pair $i,j$ take an optimal dual adjoining just those two rays. Its trace is $m-d$ with $0\le d\le d_2$. Both gains are bounded above by $d/2+v\cdot n$ in their respective directions. Adding gives
$$
   s_i+s_j\le d_2+\sqrt{d_2^2+4d_2/L}\left\|\frac{n_i+n_j}{2}\right\| .
$$
Average under the joint law $\pi_{ij}=w_i w_j(1-n_i\cdot n_j)$. Each marginal is $w$ by the zero mean. The mean squared midpoint length is
$$
    \tfrac12\sum_{ij}w_iw_j(1-(n_i\cdot n_j)^2)
      =\tfrac12(1-\operatorname{tr}(H^2)).
$$
Cauchy-Schwarz proves the claim since $H$ has trace one and dimension three.

Taking an optimal trial gives $g$ on the left. For finite $L$ this yields
$d_2\ge(3/4-o(1))L g^2$ as $Lg\to0$ by inversion of the increasing right side with $\alpha=1/\sqrt3$. When $1/L=0$ it gives $d_2\ge g/(1+1/\sqrt3)$. For collinear trial directions the full trial saving is recovered.

**A linear bound from a planar disk.** If the convex hull of the optimal line contact directions on the Bloch sphere contains a disk of radius $r>0$ centered at zero in some plane, then $d_2\ge rg/(1+r)$. Indeed maximize the average $s_i$ on the optimal trial directions with total probability one and zero mean component normal to the plane. The original distribution is feasible. An optimum supported on at most two directions exists by real weight elimination with these two scalar constraints. Its mean $v$ lies in the plane. Use total probability $r/(1+r)$ on these directions and $1/(1+r)$ on line contacts of mean $-r v$. The resulting zero mean resolves the pivot after multiplying probabilities by two. Line contacts have zero gain, proving the bound.

## 3. Three corrections always recover at least half

Take an optimal unrestricted frame with independent pivot projectors, using weight elimination. If it has at most three terms we are done. Otherwise its four unit projectors $P_i$ are a real basis of Hermitian two-by-two matrices. Let $J_*$ be an optimal unrestricted dual of trace $m_*$, as in [RowCovariances, Section 3](RowCovariances.md). Its slack vanishes at each of these four rays.

Over an optimal line frame the mean slack per unit pivot with probabilities $p_l/2$ is $g/2$. Choose one such ray of slack at most $g/2$ and unit pivot $u$. Starting at $I$, subtract $t uu^*$ up to the first time a coefficient in the basis $P_i$ vanishes. The starting coefficients are positive. This time exists and $0<t\le1$ since the positive cone of the four projectors lies inside the positive semidefinite cone.

Use the remaining at most three unrestricted terms with the resulting coefficients and add the selected line ray with weight $t$. Only that ray has possible slack, so the cost is at most $m_*+g/2$. Hence
$$
                       \boxed{d_3\ge g/2.} \tag{24}
$$
Thus three is the smallest number guaranteeing **any** universal positive fraction, by [the strict PPT example](ThreeRays.md). This concerns the fraction of the optimal saving. Whether two, or even one, suffice whenever the actual PPT budget is exceeded on the line remains open.
