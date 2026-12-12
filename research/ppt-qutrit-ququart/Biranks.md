# A local inverse problem for PPT spectra in three by four

We ask whether a positive semidefinite $R$ with positive partial transpose $R^\Gamma$ on $\mathbb C^3\otimes\mathbb C^4$ can have Schmidt number three. Here $\Gamma$ transposes the qutrit. A vector is reshaped into three rows in row-major order. We call a decomposition $R=\sum_{j=1}^l v_jv_j^*$ a rank-two decomposition if each reshaped vector has matrix rank two. Necessarily $l\ge\operatorname{rank} R$.

**Result for review.** There is a PPT matrix $R_0$ of ranks $(6,6)$ with marginals $4I_3,3I_4$. There are neighborhoods of its spectrum and the spectrum of $R_0^\Gamma$ such that **every** pair of nonnegative spectra in these neighborhoods satisfying
$$
\sum_i \lambda_i=\sum_i\mu_i=12,\qquad
\sum_i\lambda_i^2=\sum_i\mu_i^2
$$
is realized by some PPT matrix $R$ and its partial transpose. We can require all the following simultaneously.

1. The marginals are still $4I_3,3I_4$. Both kernels contain no nonzero product. Both operators have nine independent row blocks. The group of invertible product symmetries of $R$, modulo local scalars, is trivial.
2. Both operators have Schmidt number exactly two. Each has a rank-two decomposition of shortest possible length, respectively $r$ and $s$, the numbers of strictly positive entries in the spectra.
3. The smallest face of the PPT **cone** containing $R$ has real dimension
$$
\max(1,r^2+s^2-144).
$$
Thus the trace-normalized state is extreme precisely when $r^2+s^2\le145$.

Divide all matrices and eigenvalues by 12 for trace-one conventions. Equal purity is necessary because partial transposition preserves the Hilbert–Schmidt norm. The result is local. It makes no assertion about distant pairs of spectra, or about **all** realizations of a given spectral pair. In particular it does not decide the unrestricted Schmidt-number problem.

All 49 ordered rank pairs with $6\le r,s\le12$ occur locally. For the 17 that meet the extremality bound this yields asymmetric extreme PPT states. [Leinaas, Myrheim and Sollid](https://arxiv.org/abs/1002.1949) previously studied rank pairs, extremality and face dimensions numerically. The arguments here combine an interval certificate with local existence proofs. They have not been formalized in Lean or independently reviewed. No priority claim is intended.

## 1. A certified starting point

The data in [birank_data.py](birank_data.py) specify rational approximations to two complex $12\times6$ matrices $F,G$. The approximations themselves need not satisfy the equations. Section 6 proves that within a specified box there exist exact factors satisfying
$$
 R_0=FF^*,\qquad R_0^\Gamma=GG^*,\qquad
 \operatorname{tr}_B R_0=4I_3,\quad \operatorname{tr}_A R_0=3I_4.
$$
Both factors have six independent columns. Every column, reshaped as a $3\times4$ matrix, has rank two. Neither range contains a nonzero product, so both operators are entangled. Both kernels also contain no nonzero product. These last two statements follow from separate tests in Section 6.

Write $\mathcal M(X)$ for the pair of partial traces of a Hermitian $X$, with one diagonal coordinate of the second omitted. Its 24 real coordinates determine both marginals, since their traces agree. Three features of the starting point will matter.

- Each factor admits infinitesimal unitary rotations controlling all the rank-two constraints on its columns (Section 2).
- The two low spectral subspaces, the marginals and nine independent moments can be varied simultaneously (Section 3).
- Specific nested enlargements of the two supports give the smallest possible intersection after partial transposition (Section 4).

## 2. Shortest decompositions persist when rank increases

Here is a general lemma, without a PPT assumption. Let $L$ be a $12\times r$ factor of full column rank with columns of reshaped rank two. Near each such column the rank-two locus is smooth of complex codimension two. Choose a nonzero two-by-two minor and use the two bordering three-by-three determinants as local equations. They have independent complex differentials because the two remaining entries of the third row have that minor as their respective coefficients after permuting rows and columns. Denote the combined real equations by $f$, of length $4r$.

Call the decomposition regular if
$$
 K\longmapsto Df_L(LK),\qquad K^*=-K,
$$
is onto $\mathbb R^{4r}$. This condition is independent of the pivot choices. If it holds, every nearby matrix $L'$ of the same size admits a unitary $U$ near $I$ such that $L'U$ has rank-two columns. Apply the implicit function theorem to $f(L'\exp K)$ on a subspace of skew-Hermitian matrices where the derivative is bijective. The pivot minors stay nonzero.

**Splitting a column preserves regularity.** Append a zero column, then mix it unitarily with the first column to give two copies of $v_1/\sqrt2$. In the sum and difference coordinates of the copies, the factor has columns $v_1,\ldots,v_r,0$. Rotations among the first $r$ coordinates control the common normal component at the copies and all other normal components. This follows from the original surjectivity, since scaling a column by a nonzero constant preserves its tangent space and scales its determinant differentials by a nonzero factor.

Rotations between the last, zero coordinate and the old $r$ coordinates change only the difference column to first order. They allow an arbitrary vector in the complex span of the old columns there. The differential of the two local complex equations at $v_1$ maps that span onto $\mathbb C^2$ as a real space. Indeed the old rotation derivative was onto even after projection to just the first column. Thus the remaining difference of the normal components is freely variable. This proves regularity after splitting and hence after any finite number of splits.

For a positive semidefinite $S$ near $LL^*$ of rank $m\ge r$, it is possible to choose a $12\times m$ factor close to $[L,0]$. To see this, take an orthonormal frame of the top $r$ spectral subspace by projecting a fixed frame at $LL^*$ and orthonormalizing. Choose the original frame to give $L$ on multiplication by $(LL^*)^{1/2}$, for instance the polar factor of $L$. Extend to an orthonormal frame for the range of $S$. Multiplication by $S^{1/2}$ sends the extra columns uniformly to zero as $S\to LL^*$. Apply the same fixed splitting unitary as above and then the implicit function theorem. There are only finitely many possible $m$, and close enough matrices cannot lose one of the $r$ positive eigenvalues.

**Conclusion.** Every nearby positive semidefinite matrix has a decomposition of length exactly its rank into vectors of Schmidt rank two. Applied separately to $F$ and $G$, this controls both sides of the PPT problem, even through rank changes. Entanglement persists on both sides by closedness of the finite-dimensional separable cone. This is stronger than the existence of some finite decomposition in [the earlier stability argument](Stability.md).

## 3. Prescribing two spectra

Near $R_0$ in the full Hermitian space, let $B(X)$ denote the six-by-six matrix of $X$ on the spectral cluster near zero, written in a smooth orthonormal frame. Use a fixed frame of $\ker R_0$, project it onto that cluster and orthonormalize by the inverse square root of its Gram matrix. The spectral projector is smooth because the two clusters are separated, for instance by the resolvent contour formula. Define $C(X)$ similarly for $X^\Gamma$ using a frame of $\ker R_0^\Gamma$. The derivatives of these blocks at $R_0$ are compressions of $\dot X$ and $\dot X^\Gamma$ to the corresponding kernels. Terms differentiating the frames vanish there.

Consider the map
$$
 X\ \longmapsto\
 \left(B(X), C(X), \mathcal M(X),
 (\operatorname{tr}X^k/k)_{k=2}^6,
 (\operatorname{tr}((X^\Gamma)^k)/k)_{k=3}^6\right),
$$
where the last four coordinates are traces of powers. There are $36+36+24+5+4=105$ real components.

**Surjectivity.** The interval test in Section 6 gives the following rank-177 statement. For arbitrary complex variations $\dot F,\dot G$, put
$$
 D=\dot F F^*+F\dot F^*,\qquad E=\dot G G^*+G\dot G^*.
$$
The map to
$$
 \left(D-E^\Gamma,\mathcal M(D),
 (\operatorname{tr}(R_0^j D))_{j=1}^5,
 (\operatorname{tr}((R_0^\Gamma)^j E))_{j=2}^5\right)
$$
is onto. Here $D$ and $E$ vanish on compression to the respective kernels. Given any two desired low-block derivatives, extend them by zero on the complementary subspaces to get $Z,W$. By surjectivity choose $D,E$ to set $D-E^\Gamma=W^\Gamma-Z$ and to match the desired marginal and moment derivatives after subtracting the contributions of $Z,W$. Then $\dot X=Z+D=(W+E)^\Gamma$ has all desired derivatives. This proves the claim.

The submersion theorem now gives a continuous local choice of $X$ for every output near the initial one. We prescribe the low blocks to be diagonal in the two frames, listing their positive entries first and their zero entries last. Keep the marginals fixed. Set the nine remaining outputs from the requested eigenvalues. Each list of six upper eigenvalues has the correct sum by the marginal constraint and subtraction of the low block. The missing second moment on the partial-transpose side follows from equality of the full second moments. After subtracting the low-block contributions, the first six power sums therefore agree with the desired ones on each upper cluster. Newton's identities determine the corresponding multisets. This proves the two spectra are realized exactly, including repeated or zero low eigenvalues. Nonnegativity gives PPT.

All ordered ranks from six through twelve are available. For example, choose $r-6$ and $s-6$ small positive entries in the low blocks, set the others to zero, and keep the nine moments and marginals at their initial values. The upper clusters stay positive by continuity. The script also checks simplicity of the six positive eigenvalues on each side at the center. In particular the spectral assertion is local around two well-defined separated clusters.

## 4. Attaining the minimum face dimension

For subspaces $U,V$ write $\mathcal H(U)$ for the real Hermitian matrices supported on $U$. At a PPT matrix with ranges $U,V$ for itself and its partial transpose, the dimension of its minimal face in the PPT cone is
$$
\dim_{\mathbb R}\left(\mathcal H(U)\cap\mathcal H(V)^\Gamma\right).
$$
Indeed a sum of positive matrices cannot cancel a positive contribution on a kernel. Thus the two support conditions define a face. On the intersection one can perturb the given matrix in either direction by sufficiently small amounts while preserving positivity on each support, so the given matrix is in its relative interior. The dimension is at least $r^2+s^2-144$ by counting, and at least one from the original matrix. The normalized face has dimension one less.

Use the ordered bases
$$
 [F,e_0,\ldots,e_5],\qquad [G,e_6,\ldots,e_{11}]
$$
in $\mathbb C^{12}$ with standard coordinate columns $e_j$. Let $U_r,V_s$ be the spans of their first $r,s$ columns. The verifier confirms these are bases. In Section 3 use frames of the two kernels obtained by orthogonally projecting the six respective extra vectors onto the kernels and applying **ordered Gram–Schmidt**. This choice at the starting point ensures that, as the prescribed low eigenvalues tend to zero along a fixed rank pair and the upper spectra tend to their initial values, the supports tend to $U_r,V_s$. In fact the high cluster plus the first $r-6$ low frame vectors and the transposed counterpart vary continuously even through zero.

To measure the span of the two support spaces, complexify and use the columns $u_i u_j^*$ and $(v_i v_j^*)^\Gamma$ for all ordered pairs within each basis prefix. Their complex rank equals the real dimension of the Hermitian sum, since the original spaces are closed under adjoint after complexification. At the limiting flags there is always the relation $FF^*=(GG^*)^\Gamma$. Dropping the column $(g_6g_6^*)^\Gamma$ for the sixth original column of $G$ preserves the span.

| Rank pairs tested at the limit | What is certified |
|---|---|
| $(6,10),(8,9),(9,8),(10,6)$ | All $r^2+s^2-1$ remaining columns are independent. |
| $(6,11),(7,10),(9,9),(10,7),(11,6)$ | The remaining columns span dimension 144. |

Every pair with $r^2+s^2\le145$ is componentwise bounded above by a pair in the first row, so column independence passes to its sublist. Every other pair dominates a pair in the second row, so spanning passes to its superlist. These lower bounds on matrix rank persist at nearby supports by continuity. The universal intersection bound gives the reverse inequality. Taking a common neighborhood over the finite list proves the face formula for all spectral pairs in the theorem. In particular **the starting matrix is extreme after normalization**, as are the constructed examples at the other 16 small pairs.

## 5. Asymmetry and the remaining open conditions

Trivial invertible product symmetry follows from balance and two commutant tests. Suppose an invertible product takes $R$ to a positive multiple of itself by congruence. Absorb the multiple into one factor. In the input and output singular-vector bases of the two local factors, the respective diagonal tables satisfy
$$p'_{ij}=a_i b_j p_{ij},$$
where $a_i,b_j$ are the squared singular values. Every $p_{ij}$ is positive because the kernel contains no product. Both tables have identical row sums and identical column sums by the scalar marginals. Consequently
$$0=\sum_{ij}(p'_{ij}-p_{ij})(\log a_i+\log b_j)
=\sum_{ij}p_{ij}(a_i b_j-1)\log(a_i b_j).$$
Every term is nonnegative, so all $a_i b_j=1$. We are reduced to a unitary symmetry.

Each local unitary then commutes with the corresponding partial traces of $R^2$ and $R^3$. At the starting point the verifier checks that the joint commutator map has complex rank $n^2-1$ on each party of dimension $n$ by dropping the final diagonal matrix unit. The identity is already in the kernel. Thus only local scalars remain. These ranks stay maximal near $R_0$.

Both kernels continue to exclude products, since the minimum expectation on unit products is strictly positive at the center and varies continuously. Independence of the nine blocks also persists. We only need the absence of products in the **ranges** at the center to show entanglement there. We do not extend that range condition to higher ranks.

## 6. Reproducing the certificate

Run `python -B verify_birank.py` with assertions enabled from this directory. The check uses NumPy object arrays for indexing and python-flint real and complex balls at 224 bits for arithmetic. It was tested with Python 3.12.14, NumPy 2.5.5 and python-flint 0.9.0. The [checker](verify_birank.py) reads only the local data module. It uses no optimizer. If an inequality is inconclusive it fails the assertion.

### Existence of the exact center

The 288 real inputs are the real parts of $F,G$ followed by the imaginary parts. Their initial rational values $z$ come from the integer table divided by $10^{14}$, reordered from the stored real and imaginary blocks. The map $E$ comprises the 144 real Hermitian coordinates of $FF^*-(GG^*)^\Gamma$, 24 independent marginal constraints, and 48 rank equations, four per column of $F,G$. In each column the given two-by-two pivot selects the two bordering determinants described in Section 2. Every pivot stays nonzero on the final box.

Each equation has degree at most two in each individual real input, since a determinant is multilinear in its columns. Hence the symmetric difference at step one is the **exact partial derivative**. The same evaluations on interval inputs enclose all the derivatives on the box. From $J=E'(z)$ the code chooses a fixed dyadic $Y$ by taking midpoints of the computed enclosure of $J^T(JJ^T)^{-1}$, then a dyadic center $c$ from $z-YE(z)$. Their quality is checked directly. In the maximum norm and its induced row-sum norm the checker verifies
$$
 \|Y\|_\infty<1000,\quad \|c-z\|_\infty<10^{-10},\quad
 \|E(c)\|_\infty<10^{-21},\quad
 \sup_{\|b-c\|_\infty\le10^{-16}}\|I-E'(b)Y\|_\infty<1/2 .
$$
Thus $t\mapsto t-E(c+Yt)$ is a strict contraction on the closed ball $\|t\|_\infty\le10^{-20}$ in 216 real coordinates. The image is contained in that ball by the drift and derivative bounds, and $c+Yt$ stays inside the verified box. The fixed point yields an exact zero. Uniqueness applies on this chosen slice. Every subsequent rank test uses the whole box.

### Linear algebra tests

For each desired injectivity test on a possibly rectangular ball matrix $M$, the checker uses its midpoint to propose a left inverse $L$. It accepts only when $\|I-LM\|_\infty<1/2$ on the box. A row-rank test applies the same rule after transposition. The rotation test uses the 30 off-diagonal real generators of skew-Hermitian six-by-six matrices. Diagonal phases do not move a column out of its rank locus. The derivative along $V$ uses the exact cubic identity
$$
 p'(0)=\big(8(p(1/2)-p(-1/2))-(p(1)-p(-1))\big)/6,\qquad p(h)=f(F+hV).
$$
The test gives rank 24 separately for both factors. The moment test constructs the real linear map of Section 3 explicitly on 288 coordinate variations.

For either factor $L$, the absence of a product in the kernel follows from the fifteen maximal minors of $(x^T\otimes I_4)L$. They are quartics in three variables. The table of their evaluations at the fifteen triples of nonnegative integers summing to four is invertible. They therefore span all quartics, so they have no common nonzero zero. For the range, multiply every two-by-two minor of the reshaping of $Lh$ by each of the six variables. The 108 resulting cubics span all 56 cubic monomials. Their common zero must make every $h_i^3$ vanish. The remaining checks implement the flag, row-block and commutator tests above.

### Discovery and limitations

I started from the earlier [mixed-row factor](MixedRows.md), fit two factors by correcting their partial-transpose mismatch, and balanced the marginals. For each factor independently I rotated its six columns unitarily, using the smallest singular direction of each reshaped column to choose the next infinitesimal rotation. The successful numerical fit only produced the starting integers. The existence proof and rank checks above use no assumption that this search converges for other states.

The theorem gives an unspecified local radius for spectral realization. The small box in the contraction proof only bounds the center factors. It does not give a radius in the space of spectra. The proof supplies examples at every viable extreme rank pair with shortest rank-two decompositions. A universal result would still need to control other states, including points where the rotation derivative loses rank.
