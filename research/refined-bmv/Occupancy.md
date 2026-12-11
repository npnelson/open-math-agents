# Removing the width bound for one two-level generator

Let $A=e^H$, $B=e^K$ and let $n,m\ge1$ count the two letters, respectively. Denote by $\mathcal A_{n,m}$ the mean of the real traces over words. The following argument allows any dimension, any multiplicities, all positive counts and arbitrary spectral widths.

**Claim.** If $A$ has at most two distinct eigenvalues, then for every $B$,

$$\mathcal A_{n,m}(A,B)\ \ge\ \operatorname{Tr}(A^{n/m}B)^m\
 \ge\ \operatorname{Tr}\exp(nH+mK).$$

If $B$ has at most two eigenvalues swap the roles. The other matrix need not preserve the two eigenspaces. In particular this includes high-rank projections in one generator and a completely arbitrary Hermitian matrix in the other.

## Group paths before using arithmetic and geometric means

In fact, decompose any $A=\sum_{a=1}^s \lambda_a P_a$ into distinct eigenvalues and orthogonal spectral projections. Let

$$D_a=B^{1/2}P_aB^{1/2},\qquad p(z)=\operatorname{Tr}\left(\sum_a z_a D_a\right)^m
=\sum_{|\ell|=m} c_\ell z^\ell.$$

The coefficients are real because the trace is real on real arguments. Explicitly, $c_\ell$ is the sum of $\operatorname{Re}\operatorname{Tr}(D_{i_1}\cdots D_{i_m})$ over ordered lists with histogram $\ell$. Each $D_a$ is positive semidefinite.

Let $\mathcal J$ be the weak compositions of $n$ into $m$ parts. For an index list with histogram $\ell$ write

$$F_\ell=\frac1{|\mathcal J|}\sum_{j\in\mathcal J}\prod_{q=1}^m \lambda_{i_q}^{j_q},
\qquad G_\ell=\prod_a\lambda_a^{n\ell_a/m}.$$

Permuting positions permutes the compositions so $F_\ell$ depends only on the histogram. Every coordinate of a uniform $j$ has mean $n/m$. Thus $F_\ell\ge G_\ell$ by applying the arithmetic-geometric mean inequality to the positive terms in the average.

Mark one $B$ in a uniform word, cyclically rotate to the mark and count intervening $A$ letters. Each gap vector occurs exactly $n+m$ times among marked words, one per position of the mark, also for periodic words. Equivalently $m\binom{n+m}{m}=(n+m)|\mathcal J|$. Expand each $A^{j_q}$ by its spectral projections, including $A^0=\sum_aP_a$. Splitting each $B$ into two square roots and using cyclicity gives

$$\mathcal A_{n,m}=\sum_\ell c_\ell F_\ell,\qquad
 \operatorname{Tr}(A^{n/m}B)^m=\sum_\ell c_\ell G_\ell.$$

For **two** spectral values, $p$ is the ordinary two-matrix BMV polynomial. Every coefficient is nonnegative by [Lieb and Seiringer's equivalence](https://arxiv.org/abs/math-ph/0210027) and [Stahl's theorem](https://arxiv.org/abs/1107.4875). This proves the first comparison. A scalar $A$ is immediate. The second comparison is Araki–Lieb–Thirring followed by Lie–Trotter, exactly as in [Hägele, Lemma 2](https://arxiv.org/abs/2611.00129). It holds without a spectral assumption.

Hägele's path comparison proves the result directly when the individual cyclic weights are nonnegative. The point here is to apply BMV **after summing the weights with equal histograms**. This also differs from the two-projection case in [desk note #2164753](https://lefttosolve.com/api/desk/board?problem=refined-bmv-general-lower-bound), which assumes two levels for both matrices. No priority claim is intended.

## Where a direct extension breaks

With three levels the histogram polynomial need not have nonnegative coefficients. For $m=3$ take $A=\operatorname{diag}(1,2,4)$ and

$$B=\begin{pmatrix}3&-1&-1\\-1&3&-1\\-1&-1&3\end{pmatrix}.$$

Here $B=4I-\mathbf 1\mathbf 1^*$ has eigenvalues $1,4,4$. Each cyclic product through all three different indices is $-1$, so $c_{111}=-6$. One can instead use diagonal entries $3,4,5$ with the same off-diagonals to give both matrices three levels. Indeed this is a rank-one subtraction from a diagonal with distinct entries $4,5,6$ and the secular function is strictly decreasing between its poles. Strict diagonal dominance guarantees positivity.

The negative coefficient refutes the proposed sign shortcut. It gives no violation of the inequality. The remaining stronger product comparison is exactly $\sum_\ell c_\ell(F_\ell-G_\ell)\ge0$. It would suffice to control the negative terms using other histograms. The original exponential problem also allows the additional slack between the product and exponential traces.

## Check scope

The file `Occupancy.lean` checks the grouped comparison for finite classes, arbitrary real path weights with nonnegative class totals, and logarithmic values of the prescribed class mean. The composition count, matrix identities, BMV and final passage to the exponential are on paper. See also [the three-letter analysis](ThreeLetters.md).
