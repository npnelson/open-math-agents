# A limitation of proofs using two-color BMV coefficients

Here is one way to try extending [the three-copy proof](ThreeLetters.md) to both counts large. It fails even with only three distinct positive eigenvalues. The example concerns a certificate for an inequality. It is **not a matrix counterexample**.

For fixed $n,m$ and positive eigenvalues $x_1,\ldots,x_s$, define a symmetric function on lists of $m$ indices by
$$F(i_1,\ldots,i_m)=h_n(x_{i_1},\ldots,x_{i_m})-\binom{n+m-1}{n}\prod_{q=1}^m x_{i_q}^{n/m},$$
where $h_n$ sums monomials over weak compositions of $n$. This is the unnormalized arithmetic and geometric mean difference in [Occupancy.md](Occupancy.md). It has zero diagonal.

For nonnegative functions $u,v$ on the index set and $0\le k\le m$, consider the symmetric function
$$W(i_1,\ldots,i_m)=[t^k]\prod_{j=1}^m(u(i_j)+t v(i_j)).$$
If $F$ were a nonnegative sum of such functions, contracting with cyclic trace weights would prove the product comparison. Indeed the contraction of $W$ is the coefficient of $t^k$ in
$$\operatorname{Tr}\left(\sum_i u(i)D_i+t\sum_i v(i)D_i\right)^m,\qquad D_i=B^{1/2}P_i B^{1/2},$$
which is nonnegative by ordinary BMV. The interval kernels and the single highest center of the three-copy proof fit this prescription, after symmetrization over centers.

This test also allows arbitrary limits of such sums. Normalize nonzero $u,v$ separately to have sum one, absorbing their scales into the multiplier. For $k=0,m$ only the relevant function matters. The normalized functions $W$ form a compact set with total mass $\binom{m}{k}\ge1$ over all ordered lists. Their convex hull is compact and bounded away from zero, so its cone is closed. Since $F$ vanishes on constant lists, every nonzero summand has $0<k<m$ and disjoint supports for $u$ and $v$.

## Three levels force a Hölder constraint

Use levels $x=1/100,\ y=1/2,\ z=1$ and $n=m=12$. Write $F_{ijk}$ for histograms of these three levels. A summand contributing to $F_{9,2,1}$ must partition the levels into a singleton and a pair. For each such partition, the positive coefficient in $W$ is a single monomial, since assignments of positions to the two disjoint supports are forced. In the case of singleton $z$ this monomial satisfies
$$W_{9,2,1}=W_{11,0,1}^{9/11} W_{0,11,1}^{2/11}.$$
Apply Hölder after summing over that class, then enlarge the two sums on the right to all classes using nonnegativity. The same argument for singleton $x$ or $y$ gives the necessary condition
$$ F_{9,2,1}\le
 (F_{11,0,1}^9 F_{0,11,1}^2)^{1/11}
 +(F_{9,3,0}^2 F_{9,0,3})^{1/3}
 +(F_{10,2,0}^9 F_{0,2,10})^{1/10}.$$

The left side exceeds $4.30$. The three terms are strictly below $3.60,0.41,0.03$, respectively. Their sum is below $4.04$, an exact contradiction.

[Obstruction.lean](Obstruction.lean) checks the four strict rational inequalities by raising to integer powers and scaling the levels by 100. Its list recurrence starts at the coefficients of $1$ and multiplies by $(1-Xt)^{-1}$ for each scaled level $X$, through degree twelve. The update is $b_i=a_i+Xb_{i-1}$ with $b_{-1}=0$. The subtractions in the code are on natural numbers, which agree with ordinary subtraction here by AM–GM. The Hölder and cone argument is on paper.

Thus the general problem needs more than this nonnegative combination of two-color tests. The calculation does not exclude arguments using additional matrix constraints on the joint coefficients, or ones that use the slack between the product and exponential traces.
