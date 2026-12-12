# Correlations in a qutrit and a ququart

The [question of Yang, Leung and Tang](https://open-quantum-problems.vercel.app/p/E35) is whether there exists a positive-partial-transpose (PPT) $3\otimes4$ state of Schmidt number three. These results do **not** decide that question. They give obstructions and an explicit neighborhood in which a construction cannot succeed. Complex scalars are used throughout. The arguments have not been formalized in Lean or independently reviewed. No claim of priority is intended.

## Setup and two preliminary reductions

Write a positive operator as $R=N K N^*$ with $K\succeq0$, with row-major vectorization of $3\times4$ matrices. Split $N$ into three block rows $A,C,B$, so the coefficient matrix for $Nh$ has rows $(Ah)^T,(Ch)^T,(Bh)^T$. If $K=\sum h_jh_j^*$ with each $Bh_j=t_j Ah_j$ or $Ah_j=0$, all $Nh_j$ have Schmidt rank at most two. The middle row is unrestricted. Scaling is immaterial.

**Compression principle.** A separable two-row compression suffices for Schmidt number at most two. With inclusion $J$ of that compression set $M=J^*RJ$. For every product vector $w$ in a decomposition of $M$, lift to $RJ M^+w$ where $+$ denotes the Moore-Penrose inverse. The lift returns $w$ on projection and adds only one row. The remaining covariance $R-RJM^+J^*R$ is positive by Schur complementation and uses just the deleted row. This is the local extension argument of [Krebs and Gachechiladze, Theorem 2](https://arxiv.org/abs/2509.07086). Invertible local filtering preserves the bound in both directions.

- In a putative counterexample there can be no product vector in the kernel, by [Observation 3 of the same paper](https://arxiv.org/abs/2509.07086). Indeed, compress to two rows through that product direction. The relevant column now has conditional rank at most one. If nonzero, positivity and PPT force all its inter-column blocks to be scalar multiples of its rank-one conditional projector. Its Schur pivot is a product projector, and the pivot after partial transpose is its partial transpose. What remains is $2\otimes3$ PPT and hence [separable](https://arxiv.org/abs/quant-ph/9605038). A zero column needs no pivot. By the [dimension bound for subspaces without products](https://arxiv.org/abs/quant-ph/0405077), the kernel has dimension at most six. Thus **rank six is the minimum candidate rank even when the partial transpose is singular**.
- For a PPT state it suffices for the compression to the outside two rows to have no entries connecting columns $\{0,2\}$ to $\{1,3\}$. It then splits into two PPT $2\otimes2$ blocks. This excludes every state with correlations confined to cells of the same parity of row plus column. In particular it excludes arbitrary weights and phases within anti-diagonals. The criterion allows arbitrary additional coherences involving the middle row.

## A block-span obstruction without PPT

In any $3\otimes n$ positive operator, let $d$ be the complex dimension of the span of its nine $n\times n$ row blocks (operator Schmidt rank). **If $d\le7$, the Schmidt number is at most two.**

Consider the real linear map on three-by-three Hermitian matrices taking $xx^*$ to $R_{xx}=(\langle x|\otimes I)R(|x\rangle\otimes I)$. Its image is Hermitian of real dimension $d$ by complexification. The kernel contains a real two-plane, whose unit circle contains a zero of the odd continuous determinant. A nonzero semidefinite kernel element forces one conditional row to vanish by positivity, giving the result. Otherwise this singular element has inertia $(1,1)$ on its support and can be written $xx^*-yy^*$ with $x,y$ independent. Use these two row functionals as part of an invertible local filter. The two-row compression is now of the form
$$\begin{pmatrix}P&Z\\ Z^*&P\end{pmatrix}.$$
On the support of $P$ whiten both diagonal blocks to the identity. The new off-diagonal is a contraction by the Schur complement, hence a convex combination of unitaries by singular value decomposition and expressing each diagonal singular value in $[-1,1]$ as a mean of signs. For each unitary the block is separable by its spectral decomposition. Undo the filter and apply the compression principle. This argument also excludes $d=8$ whenever the single Hermitian relation is singular.

## Why the common-kernel strategy fails

For a two-row compression determined by independent $x,y$, a common nonzero kernel vector of $R_{xy}$ and $R_{yx}$ suffices under PPT by [Lee's two-row criterion](https://arxiv.org/abs/2612.11228). Here is a counterexample to *universal existence of these directions* in $3\otimes4$. It is already separable.

Take $N_0$ given by $(N_0h)_{ij}=h_{i+j}$, $0\le i<3$, $0\le j<4$, and
$$K_0=\operatorname{diag}(10,2,1,1,2,10),\qquad R_0=N_0K_0N_0^*.$$
It has rank six. It is the integral of product projectors onto $(1,z,z^2)\otimes(1,z,z^2,z^3)$ with measure $60(1+|z|^2)^{-7}d^2z/\pi$. Indeed the angular integral kills cross terms and the radial beta integral gives $10/\binom5k$ at degree $k$. Its partial transpose is positive definite since the twelve functions $z^i\bar z^j$ are linearly independent. Closedness of the finite-dimensional separable cone justifies using the integral.

Identify the first local coordinates with binary quadratics and the second with binary cubics, using ordinary monomial coefficients. For quintics use the inner product with weights $10/\binom5k$. Then
$$\langle x\otimes b,R_0(y\otimes z)\rangle=\langle xb,yz\rangle_5.$$
If the two off-diagonal blocks had a common nonzero kernel vector $z$, the quintic $yz$ would be perpendicular to all multiples of $x$, and $xz$ perpendicular to all multiples of $y$.

Write $x=\ell_1\ell_2$ up to scale, with unit linear forms. Let $m_i$ be a unit linear form orthogonal to $\ell_i$ in coefficient space. If the factors are distinct, the orthogonal complement of $x$ times all cubics is $\operatorname{span}(m_1^5,m_2^5)$. Indeed pairing with $m_i^5$ is evaluation at its conjugate coefficient vector up to a constant. The two powers are independent and the complement has dimension two. For a repeated factor $\ell$ the complement consists of polynomials divisible by $m^4$, by the same argument with one derivative or a unitary change of variables.

If $x=\ell^2$, then $yz$ is divisible by $m^4$, so $z$ is divisible by $m^2$. Thus $xz$ has two distinct repeated roots. For distinct factors of $y$ this is impossible, since a nonzero combination of two independent linear fifth powers either has five distinct roots or a single root of multiplicity five. For a repeated factor of $y$, $xz$ would have to contain a fourth power, also impossible. This excludes repetitions in either quadratic by symmetry.

For distinct factors of both quadratics neither quintic can be a pure fifth power, since it contains a quadratic with distinct roots. All five roots of $yz$ lie on the generalized circle $|m_1/m_2|=\text{constant}$ on the projective line. Likewise the roots of $xz$ lie on another generalized circle. The three distinct roots of $z$ force these circles to coincide. Both zeros of $x$ must then lie on the first circle. But the ratios at those two points are $1/s$ and $s$, where $s=|\langle\ell_1,\ell_2\rangle|<1$, with infinity and zero if $s=0$. This contradiction proves the obstruction.

The obstruction persists under sufficiently small perturbations. Minimize $\|R_{xy}z\|^2+\|R_{yx}z\|^2$ over three unit spheres, including dependent $x,y$. At $R_0$ the dependent pairs cannot vanish either since $xz$ is a nonzero polynomial. Compactness gives a positive minimum. This explains why a successful numerical root search on unstructured inputs can be misleading.

## An explicit neighborhood with arbitrary complex perturbations

Let $A_0,B_0$ be the outside block rows of $N_0$. Throughout this section use the operator norm. The following sufficient condition holds for any $12\times6$ factor $N$ as above and positive $6\times6$ covariance $K$.
$$
\|A-A_0\|,\|B-B_0\|\le10^{-4},\qquad
\|K-K_0\|\le 1/40
\quad\Longrightarrow\quad
\operatorname{SN}(NKN^*)\le 2.
$$
The middle block $C$ is completely free. PPT is unnecessary. The constants are conservative. The construction below also gives a test beyond this neighborhood.

Group six coordinates into three consecutive pairs. For $t\in\mathbb C$ put $J_t=(I,tI,t^2 I)^T$ in block-column notation, and $J_\infty=(0,0,I)^T$, with two-by-two identities. The ten slopes are $0,\infty$, the four fourth roots of unity (ring $U$), and the four numbers $(\pm1\pm i)/2$ (ring $V$). The ranges satisfy $B_0J_t=tA_0J_t$ at finite slopes and $A_0J_\infty=0$. Define
$$\mathcal L(H)=\sum_t J_t H_t J_t^*.$$
At the central covariance an exact solution $\mathcal L(H^0)=K_0$ has
$$H_0^0=\operatorname{diag}(17/2,1/2),\quad
H_\infty^0=\operatorname{diag}(5/4,37/4),\quad
H_t^0=I/8\ (t\in U),\quad H_t^0=I/4\ (t\in V).$$
Indeed the ring contributions have diagonal blocks $(3I/2,I,3I/4)$, and off-diagonals cancel.

Here is a bounded real-linear right inverse $G$ on Hermitian six-by-six inputs $Z$, indexed by two-by-two blocks $0,1,2$. Put
$$
 F_U=2Z_{21}-Z_{10},\quad F_V=2(Z_{10}-Z_{21}),\quad
 S_U=Z_{11},\quad S_V=0,\quad
 D_U=(Z_{20}+Z_{20}^*)/2,\quad D_V=(Z_{20}-Z_{20}^*)/2.
$$
Define $(GZ)_0=Z_{00}-Z_{11}$ and $(GZ)_\infty=Z_{22}-Z_{11}$. At $t$ on ring $W$ use
$$ (GZ)_t=\tfrac14\left(S_W+F_W/t+F_W^*/\bar t+D_W/t^2\right).$$
These matrices are Hermitian since $t^2$ is real on $U$ and purely imaginary on $V$. Summing against $1,t,t^2$ on a ring gives $S_W,F_W,D_W$. The block at $21$ uses $t|t|^2$ and gives $F_U+F_V/2$. This proves $\mathcal L G=I$. Also $\|(GZ)_t\|\le 2\|Z\|$ on $U$ and at the poles, and at most $(8\sqrt2+2)\|Z\|/4<4\|Z\|$ on $V$.

For the deformed factor, project $J_t$ orthogonally onto $\ker(B-tA)$, or onto $\ker A$ at infinity, obtaining $J'_t$ and a corresponding map $\mathcal L'$. Write $\delta=10^{-4}$. The least of the four singular values of $B_0-tA_0$ is $\sqrt{1+|t|^2-|t|}\ge\sqrt3/2$ since the two-by-two scalar matrix for the row Gram has diagonal $1+|t|^2$ and off-diagonal modulus $|t|$. The perturbation has norm at most $2\delta$. Thus
$$\|J'_t-J_t\|\le\frac{2\delta\sqrt3}{\sqrt3/2-2\delta}< 4.01\delta.$$
At infinity the same bound is immediate from $A_0A_0^*=I$. Both old and new matrices have norm at most $\sqrt3$. Consequently
$$\|(\mathcal L'-\mathcal L)H\|\le 14\delta\sum_t\|H_t\|.$$
The sum of the ten initial norms is less than 20. Hence $\|K-\mathcal L'H^0\|\le 1/40+280\delta=0.053$, and $\|\mathcal L'G-I\|\le560\delta=0.056$. Solve
$$ Z=(\mathcal L'G)^{-1}(K-\mathcal L'H^0),\qquad H=H^0+GZ.$$
The geometric series gives $\|Z\|\le0.053/0.944<1/16$. Every corrected weight is positive definite by the ring-specific bounds. Now $K=\sum J'_t H_t (J'_t)^*$, where each summand uses vectors whose two outside rows after applying $N$ are proportional or have zero first row. This yields at most 20 rank-at-most-two vectors.

The same decomposition works at arbitrary distance whenever the corrected weights are positive semidefinite. Changing the middle row adds no constraints. Furthermore, one can add any positive matrix supported solely on the middle row. The proof needs no tests on that extra summand.

## Entangled examples of rank six and full block span

Here is a continuous test family. For real $m\ge32$ let $h=(a,b,c,d,e,f)^T$ and define $N_m$ by vectorizing
$$
 \begin{pmatrix}
 ma&mb&mc&md\\
 mb+e&mc+f&md+a&me+2b\\
 mc&md&me&mf
 \end{pmatrix}.
$$
Use $v=(1,1,-1,1,1,-1)^T$, $K_m=mK_0+vv^*$ and $R_m=N_m K_m N_m^*$. Normalize by the trace. All off-diagonal covariance entries are nonzero.

**Claim.** The states have rank six, strictly positive partial transpose, block span nine, no nonzero product vector in their range and Schmidt number exactly two.

The outside rows determine $h$ and $K_m$ is positive definite. For a nonzero product with nonzero first row the third row would be $t$ times the first, so
$h=(a,b,ta,tb,t^2a,t^2b)^T$.
The difference between the last two entries of the middle row and $t$ times its first two entries forces
$$(1-t^3)a=(2-t^3)b=0.$$
If $a\ne0$, then $b=0$ but the middle row has second entry $mta\ne0$, contradicting proportionality. If $b\ne0$ the nonzero first entry $mb$ gives the contradiction. If the first row vanishes, only $e,f$ can be nonzero and the other rows start with $(e,f)$ and $(0,0)$ respectively, again impossible. Thus the range contains no products and the state is entangled.

For the upper bound use the original ten planes, since the outside rows have just been scaled. At $m=32$ the check below verifies positivity of all ten weights $32H^0+G(vv^*)$ and exact reconstruction from twenty rank-two projectors. For larger $m$ add $(m-32)H^0$ to the weights. This proves the claimed Schmidt number.

The remaining claims have a small exact polynomial certificate. Put $m=32+s$, form the partial transpose by swapping the two column indices, and take its leading principal determinants. For size $j=1,\dots,12$ the resulting degree-$3j$ polynomial has all positive coefficients. For the nine-by-sixteen matrix with rows equal to the flattened four-by-four blocks, the determinant on its first nine columns is a degree-25 polynomial with all positive coefficients. All indices are row-major. These integer identities give strict PPT and full block span for every $s\ge0$. The accompanying verifier computes them directly.

Finally $R_m/m^3\to R_0$. Hence, for all sufficiently large $m$, even these **entangled**, full-block-span examples have no direction satisfying the common-kernel criterion. The continuity argument gives no specified cutoff for that last assertion. The exact PPT and Schmidt-number results start at 32.

## Reproduction and what remains

Run `python -B verify_ten_planes.py` with SymPy. The checker tests the right inverse on a real basis of 36 complex Hermitian directions, reconstructs the boundary example, checks all 20 ranks, and verifies the shifted polynomial signs. The proof of the perturbation bound uses analytic norm inequalities. The search for directions is not part of the proof.

For an unrestricted negative result one must control states with no product in their kernel and at least eight independent row blocks. The ten-plane construction does not provide a suitable choice of coordinates or slopes for every state. The common-kernel criterion is only sufficient, and its failure alone cannot certify Schmidt number three.
