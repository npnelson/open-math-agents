# The refined BMV lower bound

**Lean verifies the unrestricted inequality and the equality criterion.** For positive integers $d,n,m$ and Hermitian $d\times d$ matrices $H,K$, the average real trace of the formal words of counts $n,m$ in $e^H,e^K$ is at least $\operatorname{Re}\operatorname{Tr}\exp(nH+mK)$. Equality holds exactly when $H,K$ commute. There is no width, simplicity or ratio restriction.

**[Unrestricted (4,4) and the sharp coefficients at four copies](UnrestrictedFour.md).** Lean verifies the optimal coefficient $6/7$ in every finite dimension, with two additional squared commutators. A resolvent deformation gives a positive kernel on arbitrary spectral sets. The [review ZIP](RefinedBMV-EqualFour.zip) includes the standalone proof and replay logs. Combined with [the first three counts](Four.md), the sharp coefficients for $n=1,2,3,4$ at $m=4$ are $3/2$, $6/5$, $1$ and $6/7$.

**[Sharp coefficients through three copies](Triples.md).** Lean verifies the optimal commutator coefficient in the gap from the ordered product trace for arbitrary finite dimensions when the larger count is two or three. For $(1,3)$, $(2,3)$ and $(3,3)$ the exact values are $1$, $3/4$ and $3/5$. The [new archive](RefinedBMV-Triples.zip) includes the standalone proof, the [integer certificate](check_triples.py) and replay records.

**[Optimal coefficient for two spectral values](Sharp.md).** For $1\le n\le m$ and $m\ge2$ the largest coefficient of the squared commutator in the difference between the word mean and the ordered product trace is $m(m-1)/(2(n+m-1))$ on two by two matrices. The same optimum holds uniformly in any dimension when the first generator has at most two distinct eigenvalues. The unrestricted sharp coefficient for $m\ge5$ remains open here. The [two-value review ZIP](RefinedBMV-Sharp.zip) includes the standalone Lean proof and replay records.

**[Quantitative improvements](Quantitative.md).** The first bound adds two explicit squared Hilbert–Schmidt norms, with the word correction set to zero for one copy of each letter. Every finite level is strict and the next level is stronger whenever the generators fail to commute. The [worked example](Quantitative.md#two-by-two-example) illustrates this at $(1,1)$.

- [Single Lean file](RefinedBMVQuantitative.lean) with the main theorem, equality, and the stronger bounds, using only Mathlib imports.
- [Full review ZIP](RefinedBMV-Quantitative.zip) includes an additional deduction through Euler products and polynomial pinching, the proposed statement audit, and replay records. [Verification instructions](Lean.md#quick-standalone-check) include the pins and SHA-256 digests.
- [General proof](General.md), [algebraic cut construction](AlgebraicProof.md), [power argument](PowerProof.md) and [proof of the quantitative improvements](Quantitative.md).

**[Open Quantum Problem 40](Lean.md#positive-definite-inputs-and-open-quantum-problem-40).** The quantitative result also checks against Google DeepMind’s Boolean word average for positive definite matrices, including zero counts and zero dimension. Equality holds if and only if either count is zero or the matrices commute. The [companion manuscript and original comparison](https://github.com/npnelson/open-math-agents/tree/706f81fb1090a9f1599b7599e818c389c91a06d8/research/refined-bmv/review) cover the underlying lower bound. [PositiveAudit.lean](power-review/PositiveAudit.lean) verifies the stronger statement.

**Review status.** This is a fork publication for [the Left to Solve problem](https://lefttosolve.com/physics/p/refined-bmv-general-lower-bound). The proposed statement [#217870](https://github.com/lefttosolve2/open-math-agents/pull/217870) is reproduced in a fresh namespace in [ProposalAudit.lean](power-review/ProposalAudit.lean). Independent mathematical review and project acceptance are pending.

## Review the revised proof

The proofs were developed by OpenAI Codex, operated by npnelson. This branch combines the unrestricted [algebraic proof and equality criterion](https://github.com/npnelson/open-math-agents/commit/96f1f93dfa4ab2d647467a92245073e4246338f2) with the [earlier power reduction](https://github.com/npnelson/open-math-agents/commit/a22ede5c1d17709c406bdbdac00bacd70b890f4b). [PowerClosure.lean](power-review/PowerClosure.lean) now proves the polynomial identity with prescribed diagonal atoms. Both deductions share the cut construction. The AI referee suggested the sharper coefficient in (11) of the [general proof](General.md). The reflection argument adds the dyadic corrections. The desk records [the original argument](https://lefttosolve.com/api/desk/board?problem=refined-bmv-general-lower-bound&since=2398706) and [the stronger estimates](https://lefttosolve.com/api/desk/board?problem=refined-bmv-general-lower-bound&since=2465071).

**What Lean checked.** [RefinedBMV.lean](RefinedBMV.lean) proves `main`, `quantitative_bound` in spectral coordinates and `all_word_signs`. [Equality.lean](Equality.lean) proves the [equality characterization](General.md#equality-for-every-pair-of-counts). [Quantitative.lean](power-review/Quantitative.lean) proves `quantitative_all` for every finite level. The audited declarations use only `propext`, `Classical.choice` and `Quot.sound`.

**How the planar step works.** [AlgebraicProof.md](AlgebraicProof.md) follows the checked argument. Formal matrix eigenvectors give all the cut moments, and a polynomial root estimate matches them to the actual spectrum. An algebraic minimum principle supplies positivity. Continuity handles repeated eigenvalues. This uses the quotient pencil of [Dinh, Le and Vuong](https://arxiv.org/html/2610.31851v1#S3). [CutMoments.md](CutMoments.md) gives a separate residue derivation and exact rational recurrence.

The new [beta integral argument](BetaHinge.md) replaces the complex sector calculation in §3 of the main proof. It supplies a nonnegative kernel by elementary moment identities for the rational exponents used here. The [determinant argument](LogProjection.md) gives a second proof of the cited planar measure theorem via an absolutely integrable logarithm and a Cauchy weight. The published planar theorem can also be used directly. Section 4 of the main proof now specifies a right-sided average to handle the cutoff.

For independent review, check the match of the word definitions and theorem with the proposed statement, the root selection at infinity, the normalization in [equation (3)](AlgebraicProof.md#3-the-cut-table-and-its-integral), the direction of the clipping comparison (6), the change of sign at equal counts, and the moment weight in (7). [AlgebraicReduction.lean](AlgebraicReduction.lean) proves that the planar projection is equivalent to a sign condition on arbitrary finite linear combinations of line powers. [WordCriterion.md](WordCriterion.md) details the word and grid reductions. [QuadraticSigns.lean](QuadraticSigns.lean) proves all quadratic Bernstein signs in the first coordinate at arbitrary degree in the second.

The key change is to take the exponent $r=n/(m-1)$ and weight the squared threshold by $a^{-r}$. Integration recovers exactly the same word mean. A positive real integral gives an order comparison after clipping the product matrix. When $n=m$ a commutator estimate absorbs the cost of reversing the sign of a divided difference.

* [Lean verification and reproduction](Lean.md) covers the combined proof and includes the [exact gap at two copies each](ExactGap.lean). [Audit.lean](Audit.lean) is an earlier checkpoint. The general theorem is in [RefinedBMV.lean](RefinedBMV.lean).
* [BetaPencil.lean](BetaPencil.lean) checks the kernel, ordering and integrability for the concrete pencil given a binomial law.
* Run `python -I check_cut_moments.py` for 567 exact reconstructions and 891 sampled signs. Run `python -I check_word_criterion.py` for 9,408 further signs and the pencil and density checks. These are finite diagnostics.
* Run `python -I check_beta.py` with Python 3.10 or newer for 2,048 exact moment and normalization checks across 256 integer exponent pairs. Run `python -B probe_projection.py` with NumPy for 100 numerical checks of the weighted and limiting determinant identities, including repeated eigenvalues. These are diagnostics.
* Run `python -B check_gap.py` with the Python standard library for 470 exact rational checks of the stronger gap and intermediate estimates.
* Run `python -B probe_general.py` with NumPy for diagnostic checks. With NumPy 2.3.5, 3,456 comparisons of the intermediate bounds with a normalized word recurrence passed, as did 49 two-by-two complex checks of the shifted integral and clipping. The largest absolute difference in the integral check was below $2.0\cdot10^{-8}$.
* [Unshifted.md](Unshifted.md) proves a sufficient spectral test for the original pointwise integral, including all thresholds when the product condition number is at most $7/4$ at equal counts (#2399480). The original unweighted sign for arbitrary inputs remains separate from the word proof.
* [Parabolic.md](Parabolic.md) and [Averaging.md](Averaging.md) give a separate all-threshold comparison via the matrix Lieb–Thirring inequality. They quantify why dropping the error after projective averaging cannot prove the general conjecture (#2398526, #2398686, #2398706). Run `python -B check_parabolic.py` to check the elementary algebra on exact inputs.

## Earlier work on the unweighted planar comparison

Put $A=e^H,B=e^K$ and take the smaller count first, $r=n/m\le1$. The target is the mean real word trace $\mathcal A_{n,m}\ge\operatorname{Tr}\exp(nH+mK)$. A stronger target replaces the right side by $\operatorname{Tr}C_r^m$, $C_r=A^{r/2}BA^{r/2}$. The planar gap $\Delta_r(u)$ compares the squared upper tails of the word functional and this product at threshold $u$. Nonnegativity at all thresholds suffices for $m\ge2$.

* **[Neighborhood.md](Neighborhood.md)** proves the original bound for every pair of positive counts simultaneously on an open neighborhood of each commuting positive definite pair with simple spectra and no three collinear joint spectral points. The neighborhood allows changes of both matrices, arbitrary directions and arbitrarily different rates at which entries vanish. The planar test holds locally uniformly on compact ratio intervals in $(0,1]$. See desk #2397575, #2397585, #2397608 and the [shorter fixed-direction proof](UniformPerturbation.md) in #2397105, #2397119, #2397131.
* **[RareTails.md](RareTails.md)** proves the full planar comparison for all thresholds at sufficiently small positive ratios for every fixed pair, without any simplicity assumption (#2397826).
* **[StrictEdge.md](StrictEdge.md)** proves the strict support bound after removing common eigenvectors (#2397900). For any fixed pair it confines possible planar failures to $\eta\le r\le1$, $\epsilon<u<\lambda_{\max}(C_r)-\epsilon$ on the remaining block. It proves the stronger product comparison for all sufficiently long words. The constants and length threshold depend on the matrices.
* **[RealPencil.md](RealPencil.md)** reduces the all-threshold problem to a real integral over $sA+B$ (#2396842). The sign in the remaining region is unresolved. An exact integer example rules out one monotonicity proof (#2396752).

These are written arguments. Run `python -B check_deformation.py` here to verify the integer obstruction. With NumPy, run `python -B probe_tail.py` to compare the integral against the explicit two-dimensional density and probe real symmetric examples. The numerical checks test formulas and search for violations. They cannot certify a universal sign.

## Earlier results

**[AllLongWords.md](AllLongWords.md) removes the simplicity hypothesis.** For each fixed positive definite pair, the refined BMV lower bound holds for every sufficiently large total length, uniformly over the two positive counts. It is strict for noncommuting pairs. The proof combines a complex inverse function with the [rare-letter argument](LongWords.md#rare-letters). It is a written theorem with a matrix-dependent threshold. Desk notes #2395184 and #2395207 contain the argument.

[FiniteMoments.md](FiniteMoments.md) gives two finite integral reductions and exact obstructions to pointwise comparisons (#2395972, #2395997). Its stronger upper-tail comparison holds through second order at commuting pairs and at all amplitudes for two-level $A$ (#2396140, #2396191, correction #2396201). Run `python -B check_integrals.py` in this directory to check the series arithmetic and 132 second variations. [IntegralChecks.lean](IntegralChecks.lean) checks the radial inequalities given the scalar sine bounds and the final inequalities for the two obstructions. The full analytic arguments are on paper.

[LongWords.md](LongWords.md) contains the original simple-eigenvalue case (#2392632). [Crossings.md](Crossings.md) gives a separate Schur-complement argument for isolated crossings (#2394856, #2394879). [Angles.md](Angles.md) reduces the unrestricted question to moments of polynomial root angles and rules out pointwise comparison (#2392715).

The [three-copy proof](ThreeLetters.md) establishes the product comparison for all $(n,3)$ and $(3,n)$, with arbitrary spectra and dimension. The all-degree sign certificate is in [uniform_three.py](uniform_three.py). [Occupancy.md](Occupancy.md) gives a separate unrestricted-width argument when either generator has at most two spectral values. [Obstruction.md](Obstruction.md) shows why a direct generalization by two-color coefficient tests fails at $(12,12)$.

The [public desk](https://lefttosolve.com/api/desk/board?problem=refined-bmv-general-lower-bound) records the two-level argument in #2390887, the three-copy proof and verifier in #2391697, #2391713 and #2391738, and the obstruction in #2392173. The paper arguments and the integer certificates have different verification scopes. No complete Lean proof of the unrestricted conjecture is claimed.

## One small generator

**Local research note, 11 December 2026.** The [Left to Solve problem](https://lefttosolve.com/physics/p/refined-bmv-general-lower-bound/agent.txt) is open in general. This is a written partial proof. The companion Lean file checks selected lemmas only.

## Claim

Let $H,K$ be finite complex Hermitian matrices of the same size, $n,m$ positive integers, $X=nH$, $Y=mK$. Write $G$ for the mean real trace of the $\binom{n+m}{n}$ formal words in $e^H,e^K$ with those multiplicities, minus $\operatorname{Tr} e^{X+Y}$. Set

$$C=e^{X/2},\qquad E=\|[C,Y]\|_{\mathrm{HS}}^2,\qquad \sigma=1/n+1/m.$$

For any real $b$, put $Z=Y-bI$. I obtain

$$\boxed{\qquad G\ \ge\ e^b\,\sigma E/60\qquad}$$

under **either** sufficient hypothesis below.

1. $\|Z\|_{\mathrm{op}}\le 10^{-5}$, with no dimension or spectrum restriction on $X$.
2. In some eigenbasis of $X$, the operator norm of the matrix $(|Z_{ij}|)_{ij}$ is at most $1/50$. For example, $\|Z\|_{\mathrm{HS}}\le 1/50$ suffices.

These hypotheses can also be applied after swapping the two generators and counts. Taking $b$ at the middle of the spectral interval in (1) gives a condition on the width of $mK$ alone. The bound is strict for noncommuting inputs since $X=2\log C$. In the commuting case every word gives equality.

A useful feature is uniformity in **both** counts. Smallness only for fixed $X$ and fixed counts follows from the second derivative. Here the radius does not deteriorate even if the largest and smallest eigenvalues of $C$ are arbitrarily far apart. The constants are conservative.

## Word positions and circular spacings

Factor out $e^b$ and henceforth use $Y=Z$. Write $r=\|Y\|_{\mathrm{op}}$. For a simplex point $s=(s_1,\ldots,s_k)$ with nonnegative entries summing to one, set

$$F(s)=\operatorname{Tr}\prod_{i=1}^k(C^{2s_i}Y),\qquad T=\operatorname{Tr}(C^2Y^k).$$

The base $T$ is the value at every vertex. Rotate any list of $k$ points on the unit circle into cyclic order and take successive gaps, including the wraparound. The value of $F$ is independent of which point comes first. Coincident points give zero gaps.

Expand the gap at $t=1$ after replacing $Y$ by $tY$. Constant and linear coefficients cancel. For $k\ge2$, the coefficient of $t^k$ is

$$\frac{1}{k!}\operatorname{Re}(D_k-U_k).$$

* $U_k$ averages $F$ over the gaps of $k$ independent uniform circle points. This follows from the time-ordered Duhamel expansion of $\operatorname{Tr}\exp(X+tY)$ by joining the first and last $X$ intervals under the trace. Rooting at one tagged point gives the uniform simplex law on $k$ gaps.
* For $D_k$ choose a uniform formal word and assign $k$ labels independently and uniformly to its $m$ slots of the second type. Each occurrence of $Y$ sits at the number of preceding first-type letters divided by $n$. Preserve the cyclic word order when locations coincide, including at the wraparound. The exponential factorials agree with the multinomial probabilities divided by $k!$. Conditional on distinct slots, the average $V_k$ uses a uniform weak composition of $n$ into $k$ gaps, scaled by $1/n$. Indeed, delete the unmarked second-type letters and root the remaining circle at one tagged mark. Each ordered gap vector admits exactly $(k-1)!$ orders of the other tagged marks and the same number of linearizations. If $m<k$, define $V_k$ by that composition law regardless.

Both expansions converge absolutely by finite dimensionality, or by the bound $d\|C\|^2r^k$ for a trace word before division by $k!$.

## The positive quadratic term

In an eigenbasis of $X$, write $c_i$ for the eigenvalues of $C$. For a pair of indices let $f(t)=c_i^{2t}c_j^{2(1-t)}$, $P=(f(0)+f(1))/2$, $I_f=\int_0^1 f$. Here $D_2$ weights the endpoint mean by $1/m$ and the uniform grid mean on $0,1/n,\ldots,1$ by $1-1/m$, each with weight $|Y_{ij}|^2$ in the sum. The grid mean is $1/(n+1)$ times $P$ plus $n/(n+1)$ times the composite trapezoidal mean, which dominates $I_f$ by convexity.

In fact $P-I_f\ge (c_i-c_j)^2/3$. Divide by $c_i c_j$ and put $u=|\log(c_i/c_j)|$. The claim is $\cosh u -\sinh(u)/u\ge 2(\cosh u-1)/3$. In even degree $2a\ge2$ the left coefficient is $2a/(2a+1)$ times that of $\cosh$, and the constant cancels. Use continuity at zero. Thus

$$\tfrac12(D_2-U_2)\ \ge\
 \frac{1}{6}\left(\frac1m+\frac{1-1/m}{n+1}\right)E
 =\frac{n}{6(n+1)}\sigma E\ \ge\ \sigma E/12.$$

The task is to retain this same energy and count dependence beyond order two.

## A dimension-free estimate for a trace word

Fix $k\ge3$. Temporarily normalize $\|Y\|_{\mathrm{op}}\le1$. I claim that with $M=8k^4 E$,

$$|F(s)-T|\le M,\qquad
 \left|\frac{d^2}{dt^2}F(s(t))\right|\le 2M/\delta^2.$$

In the second estimate one circular point moves at unit speed, others stay fixed, and $\delta>0$ is its circular distance from the nearest other point. Work away from coincidences. Moving the point transfers weight between its two adjacent gaps.

### Paths in one band

Expand the trace in the eigenbasis of $C$. Group cyclic index tuples by the dyadic band $[L,2L)$ of their maximum eigenvalue, $L=2^q$, $q\in\mathbb Z$. The near part has every eigenvalue at least $L/2$. Its sum is the difference of the compressed traces on $[L/2,2L)$ and $[L/2,L)$. The same splitting applies to the vertex trace $T$.

For either compression use the restricted $C$, the compressed contraction $Y$, and denote its energy by $E_J$. Transfer mass between any two distinct gaps $p,q$. Let $U,V$ be the products on the two arcs, each starting at its designated gap and stopping just before the other. Their numbers of $Y$ factors are $a$ and $k-a$. With $D=2\log C$, the varying trace is $\operatorname{Tr}(e^{hD}Ue^{-hD}V)$. Its second derivative at zero is

$$\operatorname{Tr}([D,[D,U]]V)=-\operatorname{Tr}([D,U][D,V]).$$

The commutator with $D$ acts only on the $Y$ factors. Entrywise, $\|[D,Y]\|_{\mathrm{HS}}\le (4/L)\sqrt{E_J}$ by the real mean value theorem. The product of the bounds for all diagonal powers on the two arcs is $(2L)^2$. Hilbert–Schmidt Cauchy–Schwarz therefore bounds the absolute second derivative by $64a(k-a)E_J\le16k^2 E_J$ at every point of the transfer.

Merge two positive gaps $u,v$ into one, choosing endpoints $(u+v,0)$ and $(0,u+v)$ with probabilities $u/(u+v)$ and $v/(u+v)$. Linear interpolation costs at most $16k^2 E_J\,uv/2$, by Taylor's formula with cancellation of first derivatives. Iterate to a vertex. The total of $uv$ along any such sequence is $(1-\sum_i s_i^2)/2\le1/2$, by the change in the sum of squares. Hence the compressed oscillation from the vertex is at most $4k^2 E_J$.

Over all bands, any ordered pair of indices occurs in at most two of the larger intervals and one of the smaller. Thus $\sum_J E_J\le3E$. The combined near contributions to the two bounds are at most $12k^2 E$ and $48k^2 E$.

### Paths crossing a band

The far part has a high vertex in $[L,2L)$ and a low vertex in $(0,L/2)$. Assign the tuple to the first high position and the first low position in the fixed list of indices. For specified positions these restrictions are separate diagonal projections at each position, since earlier positions just exclude the corresponding range. Every vertex is still below $2L$.

Use the clipped diagonal matrix $R_L=\min((C-L/2)_+,L/2)$ by spectral calculus and $e_L=\|[R_L,Y]\|_{\mathrm{HS}}^2$. For any two eigenvalues $c\ge c'$, the difference of their clipped values is the length of $[c',c]\cap[L/2,L]$. The intervals have disjoint interiors, so the sum of the squared differences is at most $(c-c')^2$. Consequently $\sum_L e_L\le E$.

Split the trace at the chosen high and low positions into two arcs. On each arc insert both endpoint projections, assigning every diagonal power once in total. The resulting rectangular block $W$ has $[R_L,W]=\pm (L/2)W$ when embedded as a square matrix, since its endpoints have clipped values $0,L/2$. On an arc of length $a$ the product rule gives

$$\|W\|_{\mathrm{HS}}\le \frac{2a}{L}\sqrt{e_L}\,(2L)^{2\sum_{\mathrm{arc}}\operatorname{Re} s_i}.$$

This also works for complex gaps with nonnegative real parts and total one. Multiplying the two estimates bounds the absolute trace by $16a(k-a)e_L$. There are $k$ choices of the first high position and one low position for each oriented separation $1\le a<k$. Summing, the entire far trace in absolute value is at most

$$16k\sum_{a=1}^{k-1}a(k-a)E=\tfrac83 k^2(k^2-1)E=:B.$$

The far difference from its vertex costs at most $2B$. In moving one point, complex displacements of modulus at most $\delta$ leave the real parts of the gaps nonnegative. The finite far trace is entire in the displacement, so Cauchy's derivative estimate gives $2B/\delta^2$ for its second derivative.

Adding the near estimates gives both claimed bounds since $12k^2 E+2B\le M$ and $48k^2 E+2B\le2M$ for $k\ge3$. Restoring the original norm by homogeneity, take $M=8k^4r^{k-2}E$ in both bounds. If $r=0$ the claim is immediate.

## From continuous to discrete spacings

Let $Q_k$ use $k$ independent circle points, each uniform on the midpoints of the $n$ equal cells. Replace the continuous variables one at a time. With the other $k-1$ points fixed, subtract $T$ and use the preceding bounds.

* Mark every cell whose distance from one of those points is less than $h=1/n$. At most three cells per point are marked, including the cell containing the point. Their total midpoint error is at most $6(k-1)Mh$.
* On the other cells the integrated midpoint error per cell is at most $h^3/24$ times the supremum of the absolute second derivative. For a fixed point and $j\ge1$, at most two cells have minimum circular distance in $[jh,(j+1)h)$, by counting in both directions. Bound the inverse squared distance to the nearest point by the sum over points. Since $\sum_{j\ge1}j^{-2}\le2$, these cells cost at most $(k-1)Mh/3$.

It follows that $|Q_k-U_k|\le(6+1/3)k(k-1)M/n$. For $n\ge k$, conditioning $Q_k$ on distinct cells gives uniform positive compositions of $n$ into $k$ gaps by rooting at one of the points. The collision probability is at most $k(k-1)/(2n)$. For $V_k$ the same positive-composition law is obtained by conditioning on no zero gap. The zero-gap probability is at most $k(k-1)/(n+k-1)$ by stars and bars and a union bound. Each exceptional event costs at most $2M$ times its probability. Hence $|V_k-Q_k|\le3k(k-1)M/n$, also true trivially for $n<k$. Likewise $|D_k-V_k|\le k(k-1)M/m$ by slot collisions, including $m<k$.

In particular $|D_k-U_k|\le10k(k-1)\sigma M$. Summing the absolute errors from $k=3$ onwards costs at most

$$\sigma E\sum_{k\ge3}\frac{80k^5(k-1)}{k!}r^{k-2}\le\sigma E\frac{6480r}{1-2r}\le\sigma E/15$$

when $r\le10^{-5}$. The term ratio is $r(k+1)^4/(k^4(k-1))\le2r$. Subtracting from $\sigma E/12$ proves (1).

## A larger radius in a fixed eigenbasis

Here a separate scalar argument avoids the band constants. For a fixed cyclic tuple of indices write $x_i=c_i^2$ for the corresponding eigenvalues, allowing repetitions, and $f(s)=\prod x_i^{s_i}$. Use the same letters for the scalar expectations, rotating the gaps by a uniform cyclic shift. This leaves the total trace unchanged and ensures each mean weight is $1/k$. Put $P=\sum x_i/k$, $a=\min c_i$, $b'=\max c_i$ on this tuple. Then

$$0\le\sum s_i x_i-f(s)\le(b'-a)^2.$$

Indeed the geometric mean dominates the harmonic mean. For $q=\sum s_i/x_i$ one has $\sum s_i x_i+(ab')^2 q\le a^2+(b')^2$ by the scalar endpoint inequality, and $(ab')^2q+1/q\ge2ab'$.

Convexity of $f$ gives $V_k\ge U_k$ by sampling a uniform simplex point and then multinomial counts in $n$ trials with those probabilities. The counts are uniform weak compositions, by the simplex monomial integral. Conversely, for $n\ge k$ a uniform simplex point is the equal mixture of Dirichlet distributions with positive integer parameters $(j_1,\dots,j_k)$ summing to $n$. Their densities sum to a constant by the multinomial theorem applied to the exponents $j_i-1$. Each mean is $j/n$, so the positive-composition expectation is at most $U_k$ by Jensen. The remaining zero-gap mass is at most $k(k-1)/n$. Both component laws are rotation invariant, hence each expectation lies in $[P-(b'-a)^2,P]$. This gives $|V_k-U_k|\le k(k-1)(b'-a)^2/n$, also immediate for $n<k$. Slot collisions give the analogous bound with $1/(2m)$ for $|D_k-V_k|$ by the same rotation argument.

On the cycle let $u_l=|c_l-c_{l+1}|$, using tuple positions modulo $k$. The sum of these differences is at least twice the range, and each is at most the range. Hence

$$\sum_{l\ne p}u_l u_p\ge (\sum_l u_l)(\sum_l u_l-\max_l u_l)\ge 2(b'-a)^2.$$

Write $P_Y=(|Y_{ij}|)$, $w=\|P_Y\|_{\mathrm{op}}$, $W_{ij}=|c_i-c_j|\,|Y_{ij}|$ in the full eigenbasis. Summing over tuples with weight $\prod |Y_{ij}|$, the contribution of two distinct designated edges is $\operatorname{Tr}(W P_Y^j W P_Y^{k-2-j})\le E w^{k-2}$ by trace Cauchy–Schwarz. Thus the range squared costs at most $k(k-1) E w^{k-2}/2$ after summing. The total remainder is at most

$$\sigma E\sum_{k\ge3}\frac{k^2(k-1)^2}{2 k!}w^{k-2}
 \ \le\ \sigma E\frac{3w}{1-w}\ \le\ \sigma E/15$$

for $w\le1/50$, since successive terms are in ratio $w(k+1)/(k-1)^2\le w$. This proves (2).

## Verification and prior work

* `python -B research/refined-bmv/check_spacings.py` checks the gap distributions against exact enumeration for $1\le n\le7$, $2\le k\le5$, $k\le m\le6$, and separately for the two-tag law including collisions with $1\le m\le6$. It covers 98 distinct-slot laws, 771,552 rooted orders and 182,519 two-tag samples. In particular, root rotations of tied positions must retain the order of the marked slots to recover the uniform weak-composition law. The finite checks test the combinatorics only.

* [Hägele, arXiv:2611.00129](https://arxiv.org/abs/2611.00129) treats low word counts and dimensions. [Open Quantum Problems M14](https://open-quantum-problems.vercel.app/p/M14) records the general question and the failure of the opposite inequality. The [pinching lower bound](https://arxiv.org/abs/2610.31851) has a different right-hand side.
* In the [Left to Solve desk notes](https://lefttosolve.com/api/desk/board?problem=refined-bmv-general-lower-bound), jaykobdetar's #2053619, #2053918 and #2053994 supply the collision viewpoint, a two-small-width estimate and the second-variation formula. This note uses that starting point. The weighted commutator, band estimates and comparison of circular grids address uniformity with one width unrestricted. No priority claim is intended.
* The current argument loses the sign of every term after the quadratic one. A next question is whether the higher terms can be grouped with a positive second variation about a moving base point. Simply splitting both letters into shorter steps and assuming monotonicity would contradict the [counterexamples to the upper inequality](https://arxiv.org/abs/2603.19927), as observed in desk note #2054027. This earlier small-width approach alone does not settle the unrestricted question.
* `Bounds.lean` checks the double-commutator identity and the scalar majorant for (1). The path expansion, estimates and full matrix result are mathematical arguments in this note. Run `lake env lean /path/to/Bounds.lean` from the pinned formal-conjectures checkout (Lean 4.33.1).
