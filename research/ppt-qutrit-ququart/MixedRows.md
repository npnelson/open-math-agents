# When all three coordinate projections are entangled

This is a counterexample to testing only the three coordinate pairs of rows, followed by two different positive certificates. Neither certificate assumes an invariance of the state.

**Result.** There exists a PPT $3\otimes4$ state of ordinary rank six and partial-transpose rank twelve for which all three coordinate two-row compressions are entangled, yet some other two-row compression is separable. The whole state has Schmidt number exactly two.

The state and witnesses are given as integer arrays in `mixed_data.py`. Set $N=\text{REAL}+i\,\text{IMAG}$ and $R=NN^*$. Normalize by the trace $67158422$. In this note $*$ denotes adjoint. The two checkers use integer and rational arithmetic. They require no numerical solver, external data, or network. These are computer-assisted mathematical checks without formal verification in Lean.

## Why the coordinate choices cannot work

For the deletion of each row, let $H$ denote the unnormalized $8\times8$ compression. The corresponding triple of Hermitian matrices $W,Y,Z$ from the data has dimensions $8,12,16$, respectively. The data encode the diagonal, then the real parts above the diagonal in row-major order, then the imaginary parts in the same order. Define

$$
 U=\begin{pmatrix}1&0&0\\0&1&0\\0&1&0\\0&0&1\end{pmatrix}\otimes I_4,\qquad
 G=U^*(I_2\otimes W-Z^{\Gamma_{2,8}})U-Y^{\Gamma_{3,4}},
$$

where $\Gamma_{p,q}$ transposes the first factor of a $p\otimes q$ matrix. The checker verifies positive definiteness of $Y,Z,G$ by all leading principal minors of their realifications. Here a Hermitian matrix $A+iB$ is realified as $\begin{pmatrix}A&-B\\ B&A\end{pmatrix}$.

For a product $x\otimes b$ in $2\otimes4$, put $v=(x_0^2,x_0x_1,x_1^2)^T\otimes b$. Then $Uv=x\otimes x\otimes b$. Taking the quadratic form of the identity defining $G$ gives

$$ \|x\|^2\langle x\otimes b,W(x\otimes b)\rangle
 = v^*Gv+(Uv)^*Z^{\Gamma_{2,8}}(Uv)+v^*Y^{\Gamma_{3,4}}v\ge0.$$

The partial-transposed terms are nonnegative because their inputs are products in the corresponding bipartitions. Thus a separable $H$ would have $\operatorname{tr}(WH)\ge0$. The exact values instead are

| Deleted row | $\operatorname{tr}(WH)$ |
|---|---:|
| 0 | $-3081432129$ |
| 1 | $-81568380735$ |
| 2 | $-4282741305$ |

Each compression is entangled. This also rules out separability of the full state since local compression preserves separability. The witness construction was motivated by the symmetric extension method of [Doherty, Parrilo and Spedalieri](https://arxiv.org/abs/quant-ph/0308032). The displayed identity is a direct proof of the property used here.

## Direct upper certificate

For each of 36 entries of `RAYS`, read complex coefficients $\alpha\in\mathbb C^3$ from its first six integers (real then imaginary), two free coordinate indices, and $b\in\mathbb C^2$ from the last four integers. Form $L=(\alpha^T\otimes I_4)N$, and let $A$ be its four columns other than those with free indices. Let $B$ be its two free columns. Assign the two free entries of $q$ to $\det(A)b$ and the others to $-\operatorname{adj}(A)Bb$ in their original order. Then $Lq=0$, so the three rows of $Nq$ are dependent. The checker verifies every rank is exactly two.

A six-by-six complex Hermitian matrix has 36 real coordinates. Pack them as for the witnesses. Use the packed $qq^*$ as columns and solve the square system with packed $I_6$ as right-hand side over the rationals. The checker verifies every weight is strictly positive and the equality is exact. Multiplying on both sides gives $R=\sum p_q(Nq)(Nq)^*$. This establishes Schmidt number two, with no need to find a good projection.

## A non-coordinate projection certified by a contraction

For independent $x,y\in\mathbb C^3$ put $C=(x^*\otimes I)R(y\otimes I)$. Seek $z\in\mathbb C^4\setminus\{0\}$ satisfying $Cz=C^*z=0$. The [common-kernel criterion](https://arxiv.org/abs/2612.11228) implies separability of the compression. To see this, take an orthonormal column basis starting with $z/\|z\|$. The off-diagonal block now has a vanishing first row and column. Remove the scalar pivot on the first column in each of the two diagonal blocks, using zero for a zero pivot. Each removal is a product term and the same elimination works on the first-party partial transpose since it merely interchanges the off-diagonal blocks. The remaining $2\otimes3$ matrix is PPT, hence separable. A change to an orthonormal basis for the row plane is an invertible local operation on the compression.

Fix $x_0=y_1=z_2=1$ in zero-based indexing. There are seven free complex entries. The polynomial $F$ consists of the real and imaginary parts of $Cz$ and of $C^*z$ with entry 2 omitted. These fourteen real equations suffice because the omitted equation follows from $z^* C^* z=\overline{z^* C z}$ and $z_2=1$. At a root $x,y$ must be independent since $R^\Gamma$ is positive definite and thus every nonzero product has positive expectation.

Use the center $c$ recorded as fourteen integers divided by $D=10^{15}$ in `verify_rotation.py`. The checker evaluates $P(t)=D^3F(t/D)$ by integer arithmetic. $P$ is affine in each individual real coordinate, so taking a forward difference of one gives an **exact** derivative. Set $J=P'(Dc)$ and $A=J^{-1}$. For the fixed-point map $f(u)=u-D^2 A F(u)$ we have $f'(c)=0$ and $\|f(c)-c\|_\infty=\|AP(Dc)\|_\infty/D$.

Let $M$ be the largest absolute real or imaginary part of an entry of $R$. In the sup norm on the unit box a Lipschitz constant for $F'$ is $3456 M$. Indeed each real equation has at most $3\cdot3\cdot4=36$ complex terms, each expands to at most eight real products of degree at most three, and each such monomial has at most six ordered second partials counted with multiplicity. This even permits the smaller constant $1728M$. The checker verifies that the closed box of radius $r=10^{-11}$ about $c$ lies in the unit box, that the drift is at most $10^{-15}$ (a rounded-up diagnostic), and that
$$D^2\|A\|_\infty\,3456M r < 1/2.$$
The actual acceptance test for drift is $<r/2$. The map is therefore a contraction of this closed box into itself. Its fixed point is an exact root since $A$ is invertible. This certifies a separable two-row compression even though all coordinate choices failed.

## How the example was obtained

A numerical search alternated rank-six spectral projections of a state and its partial transpose. Joint linearized corrections fitted the two factors, and local filters balanced the marginals. Adding a small strictly positive term on the partial-transpose side of that fit, then rounding a scaled state factor to Gaussian integers, produced the stored $N$. A semidefinite search gave the three witnesses, rounded with diagonal shifts. A linear program selected the rays. A least-squares search followed by local root finding gave the center. None of those numerical decisions or solver status messages enters an exact acceptance test.

## Recheck

Run `python -B verify_mixed.py` and `python -B verify_rotation.py` with SymPy and python-flint installed. Keep the data module in the same directory. Assertions must be enabled. The original PPT test and the three witness identities are independently checked from the integer data before accepting the direct decomposition.
