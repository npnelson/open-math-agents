# A single correction can capture a vanishing fraction of the gain

This companion to [the single-correction estimates](OneCorrection.md) uses their convention for the three values $m,m_1,m_*$. We vary the cost on **one fixed PPT input and one fixed row pair**. This separates optimal values. It does not disprove the one-correction conjecture at the original budget.

Use the Hankel inclusion $N h$ with entries $h_{i+j}$ from zero and $h=(a,b,x,y,c,d)^T$. Use the covariance
$$
             K=\operatorname{diag}(10,2,1,1,2,10),\qquad R=N K N^*.
$$
The ordinary rank is six and the partial transpose is positive definite by [the leading-minor check](verify_correction.py). There is no product in the kernel by partial conjugation. Take the first and last rows as the tested pair. They are $(a,b,x,y)$ and $(x,y,c,d)$, with shared pivot $(x,y)$ of covariance $I_2$.

For $0<r<1$ use the sum of the two rank-two row costs
$$
             C_r(h)=r^2(|a|^2+|d|^2)+|b|^2+|c|^2 .
$$
In the orthonormal coefficient convention use $F=NK^{1/2}$ and evaluate the cost at $h=K^{1/2}q$. Write $m_2$ for the minimum allowing two corrections. As $r\downarrow0$,
$$
 \begin{split}
 m&=4r,\\
 m_1&=4r-\kappa r^{5/2}+o(r^{5/2}),\\
 m_*&\sim m_2\sim 2r^2,\qquad
 \kappa=8 z^{5/2}(1-z^2),\quad z=(\sqrt{33}-3)/6 .
 \end{split} \tag{1}
$$
In particular $(m-m_1)/(m-m_*)\sim(\kappa/4)r^{3/2}$ tends to zero, while $m_1/m_*$ diverges. The actual budget is $4+20r^2$, larger even than $m$. Normalizing all costs by this budget preserves both ratios.

## 1. Exact cost on the line for any residual pivot

For a positive semidefinite pivot covariance $T$ the minimum using line terms is
$$
             g(T)=2\sqrt{r^2(\operatorname{tr}T)^2
                              +(1-r^2)^2 |T_{12}|^2}. \tag{2}
$$
Here $T_{12}$ denotes the off-diagonal entry. For a single pivot $(x,y)$ put $s=|x|^2$ and $t=|y|^2$. Its line lifts have outer pairs $\lambda(x,y),\lambda^{-1}(x,y)$. Minimizing over $|\lambda|$ gives
$$
       2\sqrt{(r^2s+t)(s+r^2t)}
         =2\sqrt{r^2(s+t)^2+(1-r^2)^2 st}.
$$
The triangle inequality on the real vector consisting of the weighted trace and complex off-diagonal entry gives the lower bound in (2). For equality, normalize $T$ to trace one. Keeping the off-diagonal fixed, the allowed first diagonal entries form an interval whose endpoints give rank-one matrices. Use their convex combination and undo normalization. The zero case is immediate. In particular $m=g(I)=4r$.

## 2. Two correcting vectors and the unrestricted lower bound

The unscaled vectors
$$
                      (-1,0,1,t,0,-t),\qquad t=\pm1
$$
are rank two, but their tested rows are independent. Divide both by $\sqrt2$ to get the identity pivot and total cost $2r^2$.

For any admissible vector the two consecutive three-column minors give
$$
       a(xc-y^2)=x^3-2bxy+b^2c,\qquad
       d(by-x^2)=y^3-2cxy+c^2 b. \tag{3}
$$
Consider unit pivots $|x|^2+|y|^2=1$ with cost at most $r^2$. Along any sequence $r\to0$ we can take a convergent subsequence, since $a,d$ are bounded while $b,c$ tend to zero. The limiting $x,y$ must both be nonzero by (3). Hence
$$
      \liminf C_r(h)/r^2\ \ge\
          |x|^6/|y|^4 + |y|^6/|x|^4\ \ge 1
$$
on the subsequence, using the limiting coordinates on the right. The last inequality follows from convexity of the cube applied to $|x|^2/|y|^2$ and its reciprocal with weights $|y|^2,|x|^2$. This proves a uniform lower bound $(1-o(1))r^2$ per unit pivot, also immediate when the cost exceeds $r^2$. The total squared pivot length is two. This gives the last line of (1).

## 3. Savings on individual rays

For a unit pivot let $k=|xy|$ and $s=2r-C_r(h)$. For small $r$ define
$$
             J_r=\sup_{s>0}\frac{s}{k}
$$
over admissible vectors with unit pivot. We prove
$$
          J_r\sim J r^{3/4},\qquad
          J=\max_{v>0,\ u\ge0}
              \frac{2-u^2-(u+v^2)^{-2}}{v}. \tag{4}
$$

Reverse the sequence if necessary so $|x|\ge|y|$. The first identity in (3) gives
$$
 |x|^2\le |a||c|+\frac{|a||y|^2}{|x|}
                +2|b||y|+\frac{|b|^2|c|}{|x|}.
$$
For $s>0$ we have $|a|\le\sqrt{2/r}$, $|c|\le\sqrt{2r}$. Multiply the inequality by $2r$ and use $2r|a||c|\le r^2|a|^2+|c|^2$. The last term after multiplication is at most $|b|^2/2$ for sufficiently small $r$, and $4r|b||y|-|b|^2/2\le8r^2|y|^2$. Consequently
$$
              s\le(2r+4\sqrt r+8r^2)|y|^2. \tag{5}
$$
This excludes $k=0$. Together with $s\le2r$, it shows that $s/(k r^{3/4})$ tends to zero if $|y|/r^{1/4}$ tends to zero or infinity.

In the remaining regime pass to a subsequence with $|y|/r^{1/4}\to v\in(0,\infty)$ and $|c|/\sqrt r\to u$. Then $|x|\to1$, $|b|\le\sqrt{2r}$ and the modulus of the first right side in (3) tends to one. Since $|xc-y^2|\le |x||c|+|y|^2$, this forces
$$
         \liminf r|a|^2\ge (u+v^2)^{-2},\qquad
         \liminf C_r(h)/r\ge (u+v^2)^{-2}+u^2 .
$$
This proves the upper estimate in (4).

For the converse take $y=v r^{1/4}$ real, $x=\sqrt{1-y^2}$, $b=0$, $c=-u\sqrt r$ and solve (3) for $a,d$. These are admissible because the two middle columns of the Hankel matrix are independent by the minor $by-x^2\ne0$, so the two vanishing determinants suffice. Here $r|a|^2\to(u+v^2)^{-2}$ and $d=O(r^{3/4})$, giving the asserted limit for every choice with positive numerator.

To evaluate (4), as $v\to0$ the positive part of the numerator is $O(v^2)$ uniformly. Indeed with $w=u+v^2$ use $w^2+w^{-2}\ge2$ and $u\le\sqrt2$ whenever the numerator is positive. At infinity the positive part of the quotient is bounded by $2/v$. The positive maximum is interior, since differentiation in $u$ at zero gives a positive derivative. At that point $u=w^{-3}$ and $4v^2 w^{-3}=2-u^2-w^{-2}$. Thus $z=w^{-2}$ satisfies $3z^3-5z+2=0$ with $0<z<1$, giving the root in (1). It follows that $J^2/2=8z^{5/2}(1-z^2)$.

## 4. The price of restoring the pivot

Give one unit-pivot ray weight $t\in[0,1]$. The other terms must fill the residual by (2). The saving from $4r$ is exactly
$$
       t s -2\left(\sqrt{r^2(2-t)^2+(1-r^2)^2t^2k^2}
                       -r(2-t)\right). \tag{6}
$$
Only $s>0$ can yield a positive saving. Put $w=(1-r^2)tk$. For any positive saving, squaring the inequality in (6) gives
$$
      w^2 < r(2-t)t s+t^2s^2/4,\qquad
      ts\le w J_r/(1-r^2).
$$
Hence $w=O(r J_r)$ uniformly. Rationalizing the square root in (6), the subtracted penalty is at least $(1-o(1)) w^2/(2r)$, since $2-t\le2$ and $w=o(r)$. Maximizing the resulting quadratic upper bound gives a saving of at most $(1+o(1))r J_r^2/2$.

For the matching lower bound use the rays attaining (4) asymptotically from Section 3 and choose $t=r s/k^2$. Here $k$ is of order $r^{1/4}$ and $s$ of order $r$, so $t=O(r^{3/2})$ lies in the allowed interval for small $r$. Now $2-t\to2$, $w=o(r)$ and (6) is asymptotic to $r(s/k)^2/2$. This proves (1).

The limits are analytic arguments. The [checker](verify_correction.py) verifies the example's ranks and positivity, the two non-line terms, the consecutive minor identities, the scalar line identity and the stationary polynomial factorization.
