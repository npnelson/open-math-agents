# From ordinary eigenvalues to the refined BMV lower bound

The Lean entry point is [RefinedBMV.lean](RefinedBMV.lean). This note describes the part of the proof that supplies all the word signs used in [WordCriterion.md](WordCriterion.md). For the deduction of the trace bound from the planar identities see [General.md](General.md) and the [verification guide](Lean.md).

The quotient pencil is inspired by [Dinh, Le and Vuong, Theorem 3.1](https://arxiv.org/html/2610.31851v1#S3). The proof below uses an algebraic minimum principle, ordinary formal series and polynomial error bounds. It needs no contour integration for the planar step. [CutMoments.md](CutMoments.md) records the alternative residue computation. No external planar theorem is assumed in the Lean proof.

## 1. What must be positive

Fix $A=\operatorname{diag}(a_i)>0$ and $B>0$ Hermitian with spectra strictly inside $[l,R]$, where $0<l<R$. Put $b_i=B_{ii}$ and let $\mathcal A_{j,m}$ be the mean real trace over words with $j$ copies of $A$ and $m$ copies of $B$. Both indices may be zero. Define the functional on two-variable polynomials by
$$
 \mathcal L(x^j y^k)=
 \frac{\mathcal A_{j,k+2}-\sum_i a_i^j b_i^{k+2}}{(k+1)(k+2)}.
$$
We need nonnegativity on every
$(x-l)^\alpha(R-x)^\beta(y-l)^\gamma(R-y)^\delta$
for nonnegative integer exponents. First suppose the $a_i$ are distinct. We will construct, for $t\in(0,R)$ outside these finitely many levels, numbers $q_k(t)$ such that
$$
 \mathcal L(x^j y^k)=\int_0^R t^j q_k(t)\,dt,\qquad
 q_k(t)=0\quad(t<l).
 \tag{1}
$$
The key is to establish the sign after **any** polynomial weight $(y-l)^\gamma(R-y)^\delta$ is applied to the second variable at a fixed cut $t$.

## 2. Build the formal eigenvalues

Work over $\mathbb C[[s]]$. Normalize column $v_j$ to have $j$-th coordinate one. Starting with $v=e_j$, iterate the following map, always computing the right side from the previous column,
$$
 v_j^{\rm new}=1,\qquad
 v_i^{\rm new}=\frac{s}{a_j-a_i}\big((Bv)_i-v_i(Bv)_j\big)\quad(i\ne j).
$$
Here subscripts on $v$ denote coordinates of this one column. Agreement modulo $s^n$ implies agreement of the outputs modulo $s^{n+1}$. The stabilized coefficients give a solution, and $L_j=a_j+s(Bv)_j$ gives $(A+sB)v=vL_j$. Coefficientwise conjugation fixes $s$. Hermiticity gives $(L_j-\overline{L_j})v^*v=0$ and the last factor has constant term one. Hence $L_j$ is real. In particular $L_j'(0)=b_j$.

The matrix of columns is the identity modulo $s$, so it is invertible. Traces of all powers give the formal identities
$$
 \sum_i L_i^N=\operatorname{Tr}(A+sB)^N
 =\sum_{u=0}^N \binom Nu \mathcal A_{N-u,u}s^u .
 \tag{2}
$$
The trace on the right is a real polynomial. Lean first descends the complex polynomial by truncation, then identifies the word coefficients. It also recovers the slopes directly from (2) using a Vandermonde matrix.

See [SeriesFixed](SeriesFixed.lean), [SeriesVector](SeriesVector.lean), [SeriesReality](SeriesReality.lean), [SeriesTrace](SeriesTrace.lean), [FormalColumns](FormalColumns.lean), [OrdinarySeries](OrdinarySeries.lean) and [FirstSlope](FirstSlope.lean).

## 3. The cut table and its integral

Set
$$
 c_{kir}=[s^{k+1}]L'_i(s)(L_i(s)-a_i)^r,\qquad
 q_k(t)=\frac{1}{k+2}\sum_{a_i>t}\sum_{r=0}^k
 c_{kir}\binom kr(a_i-t)^{k-r}.
 \tag{3}
$$
The values at levels have no effect on integration. We have $c_{ki,k+1}=b_i^{k+2}$ and $c_{kir}=0$ for $r>k+1$. The inner sum is $[s^{k+1}]L'_i(L_i-t)^k$. Below all levels its sum over $i$ is zero by differentiating (2) for powers at most $k+1$.

With $N=j+k+1$, differentiation of (2) at exponent $N+1$ yields
$$
 \sum_i\sum_{r=0}^{k+1}c_{kir}\binom Nr a_i^{N-r}
 =\sum_i [s^{k+1}]L'_i L_i^N
 =\binom N{k+1}\mathcal A_{j,k+2}.
$$
For $0\le r\le k$ the beta integral gives
$$
 \binom kr\int_0^{a_i}t^j(a_i-t)^{k-r}\,dt
 =\frac{\binom Nr a_i^{N-r}}{(k+1)\binom N{k+1}} .
$$
Subtract the omitted $r=k+1$ terms, then divide by $k+2$. This gives exactly (1), including the diagonal subtraction.

See [TraceSeries](TraceSeries.lean), [CutPiece](CutPiece.lean), [CutReconstruction](CutReconstruction.lean) and [PoleExpansion](PoleExpansion.lean).

## 4. Reversion at one cut

Write $D=A-tI$ and $E=D^{-1}$. Let $r_i(z)$ list the roots of the characteristic polynomial of
$$
 M(z)=E(zI-B).
$$
We will use the sum of just those with positive imaginary part. The following calculation identifies its negative-power coefficients at infinity.

There are unique formal series $h_i,g_i$ with
$$
 h_i(w)=L_i(w h_i(w))-t,\qquad g_i(w)h_i(w)=1.
$$
Indeed $s/(L_i(s)-t)$ has nonzero linear coefficient, and its compositional inverse is $w h_i(w)$. The starting value $g_i(0)=1/(a_i-t)$ is nonzero. Substitution into the formal eigenvalue equation gives
$$
 \det(g_i I-E+wEB)=0,
$$
since the matrix is $-g_i E$ times $((t+h_i)I-A-wh_i B)$.

For a formal series $P$, abbreviating $h=h_i,g=g_i$, the change of coefficient is
$$
 [s^m]P(s)=[w^m]P(wh)\,g^m(1-wg'h).
$$
To check it, use constant terms at $m=0$. For $m>0$ the contribution of a constant $P$ vanishes by $(g^m)'=m g^{m-1}g'$. A factor $s$ in $P$ lowers $m$ by one since $hg=1$. This proves the identity by induction. Apply it to $(L_i-t)^{k+1}$ at $m=k+2$. The product on the right is $g-wg'$, so
$$
 [s^{k+1}]L'_i(L_i-t)^k=-(k+2)[w^{k+2}]g_i,\qquad
 q_k(t)=-\sum_{a_i>t}[w^{k+2}]g_i.
 \tag{4}
$$

See [SeriesInverse](SeriesInverse.lean), [SubstituteRoot](SubstituteRoot.lean), [QuotientSeries](QuotientSeries.lean), [CutReversion](CutReversion.lean), [LevelSeries](LevelSeries.lean) and [LevelCut](LevelCut.lean).

## 5. From formal coefficients to actual roots

Let $w=1/z$ and $\mu_j(z)=w r_j(z)$. Truncate $g_i$ through degree $n$ to get $P_{in}$. Then
$$
 \prod_j(P_{in}(w)-\mu_j(z))=
 \det(P_{in}(w)I-E+wEB)
 =w^{n+1}Q_{in}(w)
$$
for a polynomial $Q_{in}$. The divisibility follows by subtracting the determinant at the formal root. For $n=0$, the distance from $g_i(0)$ to its nearest scaled root, raised to the power $d$, is bounded by the modulus of this product. Thus the nearest roots tend to $g_i(0)$. Since these constants are distinct, the nearest choices are eventually a permutation. Use this labeling for all large $|z|$ and any labeling elsewhere. Now the product of the factors with $j\ne i$ tends to a nonzero limit for every $n$. Dividing gives
$$
 z^n\big(P_{in}(1/z)-\mu_i(z)\big)\longrightarrow0 .
$$
These estimates are uniform in direction. No series convergence assumption is needed.

For a nonzero eigenvector $v$ of $M(z)$, we have
$$
 z c-b=r_i(z)e,\qquad
 c=v^*v>0,\quad b=v^*Bv\in[lc,Rc],\quad e=v^*Dv\in\mathbb R.
$$
This excludes real roots in the open upper half-plane. For real $z$ outside $[l,R]$, a nonreal root would force $e=0$ and $z=b/c$, which is impossible. Also $\Re(\mu_i(z))e=c-\Re(1/z)b>0$ for $|z|>R$. In the open upper half-plane $\Im(r_i(z))e=\Im(z)c>0$. Consequently the upper roots for all sufficiently large $|z|$ are precisely those with $a_i>t$.

Let $S(z)$ be the sum of the roots in the open upper half-plane, with multiplicity. For each $k\ge0$, reversing $P_{i,k+2}$ and using (4) gives a real polynomial $H_k$ such that
$$
 z\big(z^k S(z)-H_k(z)\big)\longrightarrow-q_k(t)
 \quad(\Im z>0,\ |z|\to\infty).
 \tag{5}
$$

See [ScaledRoot](ScaledRoot.lean), [ScaledProduct](ScaledProduct.lean), [RootError](RootError.lean), [OrderRoots](OrderRoots.lean), [MatchRoot](MatchRoot.lean), [TaylorTail](TaylorTail.lean), [UpperRay](UpperRay.lean), [UpperLimit](UpperLimit.lean) and [BranchTails](BranchTails.lean).

## 6. Positivity by root persistence

Take $G(z)=(z-l)^\gamma(R-z)^\delta=\sum G_k z^k$. By (5), $F=GS-H$ for $H=\sum G_k H_k$ satisfies
$$
 zF(z)\longrightarrow -Q,\qquad Q=\sum G_k q_k(t).
$$
The function $\Im F$ is continuous on the closed upper half-plane. To see this, the unordered roots vary continuously by local boundedness, compactness and the elementary symmetric functions of the tuple. In the interior none can cross the real axis. At a boundary point any root crossing the axis contributes a vanishing imaginary part after multiplication by $G$, which is real there. On the real axis $\Im F\ge0$ since $G\ge0$ on $[l,R]$ and every root is real elsewhere.

Here is the algebraic step. The expression
$$
 P(z,y)=\prod_{J\subseteq\{1,\ldots,d\}}
 \left(y+H(z)-G(z)\sum_{i\in J}r_i(z)\right)
$$
is polynomial in both variables by symmetry in all roots. In the open upper half-plane, the upper subset uniquely maximizes the imaginary part of the **unweighted** subset sum. This remains true at collisions. As $G(z)\ne0$ there, the value $F(z)$ is isolated from all the other subset values. Locally around $(z,F(z))$ the only solutions of $P(u,y)=0$ are on the graph $y=F(u)$. Indeed, otherwise take a convergent subsequence of tuples with a fixed competing subset. In the limit it must maximize the imaginary part, but every root has stable sign there.

If $\Im F$ were negative somewhere, the decay in (5) would give a compact nonempty negative sublevel set. Choose a global minimizer $z_0$ with greatest imaginary part. It is interior. Write $y_0=F(z_0)$ and take $w$ slightly above $z_0$ inside the isolating neighborhood. Then $P(w,y_0)\ne0$ by maximality. For $y$ just below $y_0$, continuity gives
$$
 2^N |P(z_0,y)|<|P(w,y)|,\qquad N=\deg_z P.
$$
Some root $u$ of $P(\cdot,y)$ must have $|u-z_0|<|w-z_0|$. Otherwise every linear factor at $w$ would have modulus at most twice its modulus at $z_0$, contradicting the displayed inequality. Choose the radius and perturbation small enough to stay in the isolating neighborhood. Then $F(u)=y$, contradicting minimality. Thus $\Im F\ge0$. Along $z=iT$ we get $T\Im F(iT)\to Q$, proving $Q\ge0$.

See [RootBarrier](RootBarrier.lean), [AlgebraicMinimum](AlgebraicMinimum.lean), [BivariateRoot](BivariateRoot.lean), [RootTuples](RootTuples.lean), [UpperSelect](UpperSelect.lean), [WeightedSheet](WeightedSheet.lean), [WeightedBoundary](WeightedBoundary.lean), [SpectralTail](SpectralTail.lean), [AlgebraicSigns](AlgebraicSigns.lean), [AffineSpectrum](AffineSpectrum.lean) and [RayleighPencil](RayleighPencil.lean).

## 7. Remove the restrictions

Multiply $Q$ by $(t-l)^\alpha(R-t)^\beta$ on $[l,R]$ and integrate. By (1) and linearity this gives the desired sign. For arbitrary levels take $a_i+\epsilon i$ with $\epsilon>0$ tending to zero inside a common slightly larger positive box. Each pair collides for at most one parameter value. At every fixed choice of degrees the sign passes to the limit by continuity of finite word sums. This handles arbitrary bases in repeated eigenspaces, without taking limits of labeled eigenvectors.

[BuildSeries](BuildSeries.lean) constructs the complete local data. [SimpleSeries](SimpleSeries.lean) supplies the coefficient table. [CutTransfer](CutTransfer.lean), [CutOutside](CutOutside.lean), [SeparateLevels](SeparateLevels.lean) and [AlgebraicCut](AlgebraicCut.lean) give the signs in every dimension. [CountableReduction](CountableReduction.lean) supplies the planar input by Bernstein approximation. [SmoothReduction](SmoothReduction.lean) applies the comparison argument. [RefinedBMV](RefinedBMV.lean) states the resulting theorems with no remaining representation or spectral expansion hypothesis.
