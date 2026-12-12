# A countable word criterion for the planar input

**Scope.** The [countable reduction](CountableReduction.lean) gives a sufficient condition for both BMV bounds and [the grid reduction](GridReduction.lean) restricts testing to rational inputs. [Dinh, Le and Vuong, Theorem 3.1](https://arxiv.org/html/2610.31851v1#S3) implies the signs in a pinched basis. [CutMoments.md](CutMoments.md) gives a separate written derivation of all the signs, with the correction for an arbitrary basis inside repeated levels. The general implication and the all-degree signs are proved in Lean. [AlgebraicProof.md](AlgebraicProof.md) describes the proof.

## 1. Extract a two-index array from word traces

Fix positive definite $A,B$. Diagonalize $A$ and diagonalize the compression of $B$ within each eigenspace of $A$. Write $a_i=A_{ii}$ and $b_i=B_{ii}$ in this basis. Thus $B_{ij}=0$ if $i\ne j$ and $a_i=a_j$. Take $0<l<R$ enclosing both spectra. In the notation of [General.md](General.md), allow either word count to be zero and set
$$
 M_{jk}=\frac{\mathcal A_{j,k+2}(A,B)-\sum_i a_i^j b_i^{k+2}}{(k+1)(k+2)}
 \qquad(j,k\ge0).
$$
Define the linear functional $L$ on real polynomials by $L(a^jb^k)=M_{jk}$.

For $e_i(s)$ the eigenvalues of $sA+B$ and $y_i(s)=sa_i+b_i$,
$$
 L((sa+b)^n)=\frac{\sum_i e_i(s)^{n+2}-\sum_i y_i(s)^{n+2}}{(n+1)(n+2)}.
$$
Indeed the terms with zero or one copy of $B$ cancel, by cyclicity and the choice of diagonal entries. The remaining coefficients agree since
$$
 \frac{\binom{n+2}{j}}{(n+1)(n+2)}
 =\frac{\binom nj}{(n-j+1)(n-j+2)}\qquad(0\le j\le n).
$$
Also $\sum_i e_i(s)=\sum_i y_i(s)$. Taking $n+1$ distinct slopes for each $n$ spans the homogeneous polynomials of degree $n$ by the Vandermonde determinant. Thus for these fixed atoms and box the sign test in [AlgebraicReduction.lean](AlgebraicReduction.lean) is precisely positivity of $L$ on all polynomials nonnegative on the box.

## 2. Reduce to four nonnegative integers

It suffices, and is necessary, to prove
$$
 \boxed{L((a-l)^\alpha(R-a)^\beta(b-l)^\gamma(R-b)^\delta)\ge0}
 \qquad(\alpha,\beta,\gamma,\delta\in\mathbb N). \tag{1}
$$
Here $\mathbb N$ includes zero. Affinely rescale to the unit square. Every tensor Bernstein polynomial of a nonnegative polynomial $P$ has nonnegative coefficients in the displayed basis. To pass to the limit we need no assumed continuity of $L$. For a fixed monomial $x^j$, the degree-$N$ Bernstein approximation is
$$
 \sum_{q=0}^j S(j,q)\frac{N(N-1)\cdots(N-q+1)}{N^j}x^q ,
$$
where $S(j,q)$ are Stirling numbers of the second kind. This follows by expanding the $j$th power of a binomial count into falling factorials. The degrees stay bounded by $j$ and the coefficients converge to those of $x^j$. Apply this in both variables and use linearity on the resulting fixed finite-dimensional space. This proves sufficiency. Necessity follows by testing the displayed nonnegative polynomials.

## 3. Cases with at most one power in the first coordinate

Let $f$ be affine and nonnegative on $[l,R]$, and let $g$ be any polynomial nonnegative there. Choose $G$ with $G''=g$. By the definition of $L$ and cyclicity for words with a single $A$,
$$
 L(f(a)g(b))=\sum_i f(a_i)\left(G(B)_{ii}-G(b_i)\right)\ge0 .
$$
The affine ambiguity of $G$ cancels. Each bracket is nonnegative by scalar Jensen applied to the spectral weights of $B$ at the $i$th basis vector.

## 4. Cases with at most one power in the second coordinate

Now let $f$ be an arbitrary polynomial nonnegative on $[l,R]$. For a level $t$ outside the finite first spectrum let $H=\{i:a_i>t\}$ and $J=\{j:a_j<t\}$. Define vectors
$$
 (v_i)_j=\frac{B_{ji}}{a_i-a_j}\quad(i\in H,j\in J),\qquad
 (w_j)_i=\frac{B_{ij}}{a_i-a_j}\quad(j\in J,i\in H).
$$
The following two densities give $L(f(a))=\int_l^R f(t)q_0(t)\,dt$ and $L(f(a)b)=\int_l^R f(t)q_1(t)\,dt$.
$$
\begin{aligned}
 q_0(t)&=\sum_{i\in H,j\in J}\frac{|B_{ij}|^2}{a_i-a_j}
 =\sum_{i\in H}(a_i-t)\|v_i\|^2+\sum_{j\in J}(t-a_j)\|w_j\|^2,\\
 q_1(t)&=\sum_{i\in H}(a_i-t)v_i^*B_{JJ}v_i
          +\sum_{j\in J}(t-a_j)w_j^*B_{HH}w_j .
\end{aligned}
$$
Consequently $l q_0(t)\le q_1(t)\le R q_0(t)$ by compression of $lI\le B\le RI$. This proves the claim for $g(b)=1,b-l,R-b$ and hence for every nonnegative affine $g$.

**Derivation of the densities.** For $m=2,3$, mark one $B$ in a word and rotate to the marked position. The $m$ gaps of $A$ letters are uniformly distributed over weak compositions of their total $j$. Each gap vector has $j+m$ marked linearizations including the choice of cut, with the position of the mark retained even for periodic words. Thus $\mathcal A_{j,m}$ is the sum over ordered cycles $i_1,\ldots,i_m$ of
$$
 B_{i_1i_2}\cdots B_{i_mi_1}\,
 \mathbb E\left(\sum_{r=1}^m U_r a_{i_r}\right)^j ,
$$
where $U$ is uniform on the probability simplex. This last identity follows by the multinomial theorem and the simplex integral $\mathbb E\prod U_r^{d_r}=(m-1)!\prod d_r!/(j+m-1)!$ for $\sum d_r=j$. The constant cycles cancel the subtracted diagonal term. Any nonconstant cycle entirely within a repeated eigenspace has zero weight.

For two vertices the segment is uniform. The two orientations cancel the factor $1/2$ in $M_{j0}$. For three vertices and a level $t$ with exactly one vertex $i$ above it, the simplex area fraction above $t$ is
$$
 \frac{(a_i-t)^2}{(a_i-a_j)(a_i-a_k)}.
$$
Differentiate its negative to obtain the density. If exactly one vertex is below, use the analogous fraction below $t$. The three cyclic positions of the single vertex and the factor two from differentiation cancel the $1/6$ in $M_{j1}$. Summing over the other two ordered vertices gives precisely the two compression forms in $q_1$. These formulas allow the other two vertices to coincide.

## 5. All quadratic weights in the first coordinate

Let $g\ge0$ on $[l,R]$ be a polynomial of **arbitrary degree**, with $G''=g$. For any real affine $c$, put $C=c(A)$. In an eigenbasis of $B$ write $\lambda_i$ for its eigenvalues. For a continuous $F$, define
$$
 S_C(F)=\sum_{ij}|C_{ij}|^2\int_0^1 F((1-t)\lambda_i+t\lambda_j)\,dt .
$$
The two-vertex rotation calculation with the letters exchanged gives
$$
 L(c(a)^2g(b))=S_C(G)-\sum_i c(a_i)^2 G(b_i). \tag{2}
$$
For clarity, substituting $C=uA+vI$ into the two marked positions gives the same three coefficients as expanding $(ua+v)^2$. If one marked position is the identity, the remaining terms all have trace $\operatorname{Tr}(AB^m)$ by cyclicity. If both are identities, the trace is $\operatorname{Tr} B^m$. The affine part of $G$ cancels in (2).

It suffices to prove the right side of (2) nonnegative for $F(w)=(w-u)_+$ in place of $G$. Indeed $G$ is affine plus the integral of these hinges with nonnegative weight $g(u)\,du$ on $[l,R]$. Let $P$ be the diagonal projection onto $b_i>u$ in the original $A$ basis, set $H=CP$ and $N=C(I-P)$, then express both matrices in the $B$ basis. They are Hermitian and $HN=0$. With $x_i=\lambda_i-u$,
$$
 \sum_i c(a_i)^2(b_i-u)_+=\operatorname{Tr}((B-uI)H^2)=\sum_i x_i (H^2)_{ii}.
$$

**The exact square.** At entry $(i,j)$ write $x=x_i,y=x_j,h=H_{ij},n=N_{ij}$ and $w=\int_0^1((1-t)x+ty)_+\,dt$. The entrywise remainder is
$$
 E=w|h+n|^2-\frac{x+y}{2}|h|^2
 -(x_++y_+)\operatorname{Re}(\bar h n).
$$
The last term sums to zero since both $HN^*$ and $H^*N$ vanish. If $x,y\ge0$ the remainder is $(x+y)|n|^2/2$. If $x,y\le0$ it is $-(x+y)|h|^2/2$. For $x>0\ge y$, the active interval ends at $x/(x-y)$, giving
$$
 w=\frac{x^2}{2(x-y)},\qquad E=\frac{|yh+xn|^2}{2(x-y)}.
$$
Interchange $x,y$ in the remaining case. Summing proves (2) is nonnegative. [SegmentHinge.lean](SegmentHinge.lean) proves the scalar identity and all signs. [OrthogonalHinge.lean](OrthogonalHinge.lean) proves the matrix comparison unconditionally, including the cancellation and the Hermitian reduction.

For the remaining quadratic Bernstein weight put $c(a)=(2a-l-R)/(R-l)$. Convexity gives
$$
 S_C(G)\le\sum_{ij}|C_{ij}|^2\frac{G(\lambda_i)+G(\lambda_j)}2=\operatorname{Tr}(C^2G(B)).
$$
Therefore
$$
 L((1-c(a)^2)g(b))\ge
 \sum_i(1-c(a_i)^2)(G(B)_{ii}-G(b_i))\ge0
$$
in the $A$ basis. This handles $(a-l)(R-a)$ by a positive rescaling. More generally any strictly positive quadratic $f$ on the interval is the square of an affine function plus a nonnegative multiple of $(a-l)(R-a)$. Interpolate $\sqrt{f(l)}$ and $-\sqrt{f(R)}$ by a line and subtract its square. The remainder vanishes at both endpoints and is positive at the line's interior zero. Use $f+\varepsilon$ and let $\varepsilon$ decrease to zero for nonnegative $f$.

## 6. What is proved in Lean

[all_word_signs](RefinedBMV.lean) supplies (1) in all degrees, including for repeated levels. The intermediate bounds below also give separate proofs for some ranges.

[CountableReduction.lean](CountableReduction.lean) gives both bounds from (1) for each positive diagonal first matrix and positive definite second matrix in dimension $d$, on some enclosing positive box. It uses the actual diagonal of the second matrix. [BernsteinPositive.lean](BernsteinPositive.lean) passes through two successive coefficient limits for the finite combinations of line powers. No continuity of the abstract extension on all tests is assumed.

[SegmentSigns.lean](SegmentSigns.lean) proves (1) for $\gamma=\delta=0$ at arbitrary first degree. [QuadraticSigns.lean](QuadraticSigns.lean) proves (1) for $\alpha+\beta\le2$ at arbitrary second degree on a box containing both spectra. This includes the exchange of the letters, the two-sided density estimates for the hinge, its integral against every power, and all subsequent differences. [MixedReduction.lean](MixedReduction.lean) therefore only asks for $\alpha+\beta\ge3$ and $\gamma+\delta\ge1$. Section 4 above also handles $\gamma+\delta=1$ on paper. For a basis with nondiagonal compressions include the vertical contributions in [equation (5) of CutMoments.md](CutMoments.md#2-the-endpoint-correction-and-the-marked-pencil).

## 7. A finite rational stage

For $n>0$ take the grid $\{h/n:h\in\mathbb Z,\ |h|\le n^2\}$. Choose a scalar $r$, a real vector $x$ of length $d$, and the real and imaginary entries of a $d\times d$ matrix $Z$ from that grid. Form
$$
 l=r^2,\qquad a_i=l+x_i^2,\qquad B=lI+ZZ^*,\qquad
 R=1+l+\sum_i a_i+\mathrm{Tr}(B).
$$
Check (1) at $\alpha+\beta=\gamma+\delta=n$. Each stage is finite and uses only rational operations, even for complex entries. The formal definition [FiniteStage](FiniteStages.lean) uses pairs of bounded naturals for each signed numerator and quantifies over natural indices with these two sum constraints. The bound on the number of distinct parameter choices is $(2n^2+1)^{1+d+2d^2}$, each with $(n+1)^2$ signs. This is an existence criterion, with rapid growth in the cost of enumeration. If $r=0$, the resulting semidefinite case also follows in the written argument by letting a positive $r$ decrease to zero.

**Why an unbounded set of passing stages suffices.** Every positive input is represented with real parameters by choosing a common positive floor and taking square roots. The trace bound encloses both spectra. A failure at a fixed quadruple persists on all sufficiently fine approximating grids by continuity at the fixed degrees. At any one such grid point, multiplication by
$$
 (R-l)=(a-l)+(R-a)=(b-l)+(R-b)
$$
elevates either degree without introducing negative coefficients. Thus a failing sign forces some failing sign at every higher balanced degree on that point. The order of these steps avoids a uniform estimate in the degree. [DegreeElevation.lean](DegreeElevation.lean), [GramBox.lean](GramBox.lean) and [negative_persists](FiniteStages.lean) prove the steps. [grid_failure](GridReduction.lean) shows that a violation of the target would force a failed test in its dimension at every sufficiently large stage. A failed test by itself would only refute that stage.

## Exact diagnostics

Run `python -I check_word_criterion.py` to reproduce 9,408 exact signs on 12 real symmetric inputs, 588 pencil identities and 168 checks of the two densities. The signs cover degrees up to six in each coordinate, with three commuting inputs and nine noncommuting inputs. These finite checks cannot substitute for the universal sign condition.
