# Lean verification of the refined BMV argument

**[RefinedBMV.lean](RefinedBMV.lean) proves the general lower bound.** The definitions in [WordMean.lean](WordMean.lean) and the statement of `OMA.Physics.refined_bmv_general_lower_bound.main` match [proposal #217870](https://github.com/lefttosolve2/open-math-agents/pull/217870). Only positivity of dimension and counts and Hermiticity of the two complex matrices are required. There is no assumption on the spectra, words or existence of a planar representation. This is a local Lean result, pending independent review and project acceptance.

See the [standalone instructions](#quick-standalone-check) and [quantitative extension](Quantitative.md) for the latest checks.

## From simple spectrum to the unrestricted bound

* [AlgebraicProof.md](AlgebraicProof.md) gives the argument with a module guide. [BuildSeries.lean](BuildSeries.lean) proves `simple_series` by solving the formal eigenvector equations coefficient by coefficient and matching the reciprocal series to actual roots through determinant error bounds.
* [SimpleSeries.lean](SimpleSeries.lean) computes a table of cut moments from those series. [AlgebraicSigns.lean](AlgebraicSigns.lean) proves positivity by a minimum argument for an isolated polynomial root, including collisions within the selected spectrum. [AlgebraicCut.lean](AlgebraicCut.lean) combines this with integration and continuity at repeated levels.
* The resulting `all_word_signs` proves `CountableSigns d` in every dimension. [CountableReduction.lean](CountableReduction.lean) supplies `SmoothProjections d`, closing the hypothesis of [SmoothReduction.lean](SmoothReduction.lean). No independent import of the planar theorem is needed.
* [quantitative_bound](RefinedBMV.lean) takes a spectral frame, available from [frame_exists](SpectralFrame.lean) for any Hermitian pair. For $0<n\le m$ and $m\ge2$ it proves the stronger product estimate with [gap](Reduction.lean) and the explicitly defined energy. The main theorem handles both orders and includes $n=m=1$. The identification of the energy with the commutator expression is explained in [General.md](General.md).

## Equality and strictness

[Equality.lean](Equality.lean) proves `lower_eq_iff` for all positive counts and `strict_lower` for noncommuting Hermitian inputs. [Rigidity.lean](Rigidity.lean) transports commutation across spectral changes of variables. [GoldenCase.lean](GoldenCase.lean) uses the symmetric product comparison at half scale for $n=m=1$. The [written equality argument](General.md#equality-for-every-pair-of-counts) explains why this case is separate. The stronger ordered product bound also has a direct statement, `ordered_product_bound`, and equality is characterized by `ordered_product_eq_iff` for $0<n\le m$ with $m\ge2$.

## Earlier unconditional steps

* [commuting](WordMean.lean) proves equality for commuting $H,K$ in every dimension at all counts.
* [small_count](SmallCounts.lean) proves the requested lower bound for all Hermitian $H,K$ in every finite dimension whenever $\min(n,m)\le2$. In fact [individual](SmallCounts.lean) proves the lower bound for each individual real word trace with one or two occurrences of the first letter. The complement bijection gives the other order for the average.
* [exact_gap_exp](ExactGap.lean) proves that at $n=m=2$ the word mean is the symmetric product trace plus $\operatorname{Tr}((AB-BA)^*(AB-BA))/3$. Thus the equal-count coefficient is sharp at two. Lean enumerates the six subsets and groups the traces using cyclicity.
* [exponential_le_product](Reduction.lean) proves the second inequality of [General.md](General.md) for arbitrary positive counts. [alt_proved](Araki.lean) proves the Araki–Lieb–Thirring inequality in the required form for positive integer trace powers. [symmetric_product_limit](ProductLimit.lean) proves the symmetric Lie product formula by taking a local inverse of the exponential at zero.
* [equal_finite and unequal_finite](FiniteComparison.lean) prove the stronger comparison for the explicit integrated quadratic form. This includes the coefficients $1/2$ and $(m+2)/(6m)$ and the passage between two complex eigenbases. The [sharp kernel bound](SharpKernel.lean) and [positivity of the divided differences](LoewnerGram.lean) allow repeated eigenvalues. These are unconditional lemmas about the form. The smooth comparison below supplies the required estimate for the word mean.

For the small-count proof, let $A=e^H,B=e^K$. Every word with two occurrences of $A$ gives, up to cyclic rotation, $AB^kAB^\ell$ with $k+\ell=m$. Use $P=B^{k/2}AB^{\ell/2}$. Positivity of $(P-P^*)^*(P-P^*)$ gives $\operatorname{Re}\operatorname{Tr}(P^2)\le\operatorname{Tr}(P^*P)$. The right side is the given word trace. The left side is the symmetric product trace with the roles reversed and exponent two. The exponential comparison finishes it.

## From power projections to fractional powers

[ProjectedQuadratic.lean](ProjectedQuadratic.lean) proves all three evaluations for any Hermitian second matrix of the required form. The input on each smaller spectrum consists of the ordinary power projection in both real coefficients, and positivity on continuous tests $f(a)$ and $f(a)b^2$ with $f$ nonnegative on a compact positive interval containing the first spectrum. Both are direct properties of the planar formula.

[PencilMoments.lean](PencilMoments.lean) differentiates the power projection twice. The scalar side is a finite algebraic recursion, so the linear extension of the functional needs no topology. [SegmentMoments.lean](SegmentMoments.lean) uses cyclicity and integrates the polynomial powers on each segment, including zero-length segments. [MomentDensity.lean](MomentDensity.lean) and [ContinuousMoments.lean](ContinuousMoments.lean) extend the two moment identities to continuous coefficients by polynomial approximation. [ProjectionReduction.lean](ProjectionReduction.lean) transports the result between bases and supplies the older quadratic obligation. The final theorem no longer asks for these evaluations.

## The scalar integral

[BetaHinge.md](BetaHinge.md) supplies a real-variable alternative to the complex arc. [BetaNormalization.lean](BetaNormalization.lean) proves the beta integral cancellation. [BetaUniform.lean](BetaUniform.lean) assumes a finite measure satisfying `BinLaw`, weights the product measure by its coordinate and proves that the transformed measure is uniform. [BetaCutoff.lean](BetaCutoff.lean) proves the discontinuous test identity even at the cutoff. [BetaRay.lean](BetaRay.lean) proves nonnegativity, the change of variables, integrability and the first hinge. [BetaSquare.lean](BetaSquare.lean) proves joint integrability and the squared hinge by Fubini.

[RationalLaw.lean](RationalLaw.lean) now proves `binLaw_ratio` for every pair of positive integers $N,L$ with $r=N/L$. [GammaGrid.lean](GammaGrid.lean) derives the ratio form of Gauss multiplication from Bohr–Mollerup uniqueness. [GridMatch.lean](GridMatch.lean) matches the two sorted grids with ties. [BetaFactors.lean](BetaFactors.lean) builds the independent beta factors using a point mass for equality. [BinomialScale.lean](BinomialScale.lean) gives the support bound and the cancellation. The application uses $N=n,L=m-1$ and treats $n=m=1$ separately. [RationalReduction.lean](RationalReduction.lean) records the intermediate result with the older `SlopeTransfers` assumption.

[bin_law_exists](BinomialLaw.lean) now supplies the law for **every real** $r>0$. [EulerPair](EulerPair.lean) pairs factors in finite Euler products to realize them as moments. [EulerLimit](EulerLimit.lean) takes the gamma quotient limit. Compactness supplies a law with the required moments and the positive real moments exclude mass at zero.

## The power proof

[PowerPinching d](PowerReduction.lean) asks for the ordinary power tests of [Dinh, Le and Vuong, Theorem 3.1, equation (8)](https://arxiv.org/html/2610.31851v1#S3) for a positive diagonal first matrix and an arbitrary positive definite second matrix. See [equation (P)](PowerProof.md#the-power-identity) for the identity, the positive measure and the common compact square. [LogProjection.md](LogProjection.md) gives an alternative written proof. The [formal proof](power-review/PowerClosure.lean) uses the same algebraic word signs as the rational-law proof. It gives the prescribed atoms and treats all real directions, including a vanishing second component.

[finite_iff_powers](FinitePinching.lean) proves the input equivalent to [a sign condition on finite sums](PowerProof.md#a-finite-formulation-of-the-power-identity). The latter quantifies over all degrees and allows both signs of the coefficients. Both are now proved. The equivalence applies to the two inputs alone.

* [ProjectionPowers](ProjectionPowers.lean) constructs the functional on power tests and the continuous coefficient tests used by the quadratic argument. [TriangleMeasure](TriangleMeasure.lean) and [MarginalMoments](MarginalMoments.lean) recover the line measures by compact moment uniqueness. [power_marginal](PowerReduction.lean) applies that result to the Hermitian pencil.
* [PencilOrder](PencilOrder.lean) proves eigenvalue monotonicity. [PencilFloor](PencilFloor.lean) proves a positive affine lower bound. [BetaSupport](BetaSupport.lean) and [BetaPencil](BetaPencil.lean) prove integrability and construct the lower kernel.
* [lower_marginal](LowerMarginal.lean) takes a one-sided difference to integrate the slope tests. The lower tail excludes the cutoff and [upper_layer](UpperLayer.lean) includes it. These conventions allow mass on the graph. [pinched_clip](PinchingReduction.lean) compares the original and clipped spectra using their respective representations.

## An alternative way to prove the input

[CircleProof.md](CircleProof.md) proposes a determinant argument using two circle averages. [JensenLoss](JensenLoss.lean) checks the nonnegative density. [CircleReduction](CircleReduction.lean) and [EllipticLimit](EllipticLimit.lean) prove that its moment identity suffices for `PowerPinching d`. [CircleLimit](CircleLimit.lean), [SpectralLimit](SpectralLimit.lean) and [CircleWeight](CircleWeight.lean) check removal of the Cauchy weight given the finite-radius evaluation and spectral data. [CircleAverages](CircleAverages.lean) evaluates the factored products, allowing zeros on the circle. Deriving these products by change of variables and determinant identities, justifying the exchange of circle integrals and passing from lines to planar moments still need formalization. These additional steps of the circle approach are unnecessary for either complete proof.

## The planar projection used in the proof

[general_of_smooth and quantitative_of_smooth](SmoothReduction.lean) use [SmoothProjections d](SmoothPlanar.lean). For each positive diagonal $A$ and the positive second matrix $B$ in the eigenbasis of $A$, write $a_i$ for the diagonal of $A$ and $e_i(s)$ for the eigenvalues of $sA+B$. The input gives positive $b_i$ and a finite positive measure $\zeta$ supported with the pairs $(a_i,b_i)$ in some $[l,R]^2$ with $l>0$. The only projection identity is [SmoothLine](ForwardProjection.lean). For all real $s$ and $C^2$ functions $f$,
$$
\int f''(sa+b)\,d\zeta=\sum_i f(e_i(s))-\sum_i f(sa_i+b_i).
$$
The variable $s$ ranges over the whole real line for polynomial projections. The kernel comparison only uses $s>0$.

This is a specialization of [Dinh, Le and Vuong, Theorem 3.1, equation (8)](https://arxiv.org/html/2610.31851v1#S3) with coefficients $(s,1)$. Choose $b_i$ from the eigenvalues of the compressions of $B$ to the eigenspaces of $A$. The positive spectral intervals of the two matrices fit in a common box. The paper gives one measure for all slopes. The zero-dimensional case admits the zero measure. [LogProjection.md](LogProjection.md) gives an alternative derivation. Here the existence follows from `smooth_of_countable (all_word_signs d)`. The choice of the actual diagonal of $B$ also handles nondiagonal compressions within repeated eigenspaces.

## From smooth projections to the word mean

* [SmoothPlanar.lean](SmoothPlanar.lean) extends derivative and integral maps from their natural linear domains. [SmoothPowers.lean](SmoothPowers.lean) recovers ordinary power projections for all real coefficients and positivity on continuous first-coordinate weights. The proof includes a zero second coefficient. This supplies the hypotheses of [ProjectedQuadratic.lean](ProjectedQuadratic.lean).
* [ForwardProjection.lean](ForwardProjection.lean) applies two forward differences to a second primitive of the continuous decreasing kernel tail $J$. Two applications of the mean value theorem put the result between $J(w+2h)$ and $J(w)$. [SmoothLimit.lean](SmoothLimit.lean) uses the sum of the two pencil traces as a majorant. [BetaPrimitive.lean](BetaPrimitive.lean) proves continuity and uses the lower corner of the support box to control every nonnegative translate.
* [DifferenceSwap.lean](DifferenceSwap.lean) interchanges the finite differences and the integral before taking a limit. [ForwardHinge.lean](ForwardHinge.lean) bounds the squared hinge differences by $2a^r$ and proves convergence to $2a^r$ on $a^r b<u$ and zero elsewhere, including equality. [BetaTransfer.lean](BetaTransfer.lean) proves the exact lower formula. This proof works even when the measure charges the threshold graph.
* [WeightedLayers.lean](WeightedLayers.lean) treats the complementary weak inequality. [AtomLayers.lean](AtomLayers.lean) treats each eigenvalue pair separately. [SmoothSplit.lean](SmoothSplit.lean) proves the quadratic split and [SmoothLayer.lean](SmoothLayer.lean) identifies the integrated upper test with the monomial. [SmoothComparison.lean](SmoothComparison.lean) uses a fresh planar measure after clipping and the same scalar law on both sides. There is no requested projection at a nonsmooth function.

## Equivalent formulations of the projection

[MomentReduction.lean](MomentReduction.lean) proves `PowerProjections d ↔ SmoothProjections d`. The hypothesis only needs equality of the two traces and polynomial moments of the projected measure. [TaylorMoment.lean](TaylorMoment.lean) and [PolynomialProjection.lean](PolynomialProjection.lean) put the Taylor remainders of the pinched spectrum on the measure side. Both sides then give positive functionals on continuous second derivatives. Compact moment uniqueness applies without a signed-measure approximation argument.

[AlgebraicReduction.lean](AlgebraicReduction.lean) removes the unknown measure from the hypothesis. Write $y_i(s)=sa_i+b_i$ and
$$
D_{s,k}=\frac{\sum_i e_i(s)^{k+2}-\sum_i y_i(s)^{k+2}}{(k+2)(k+1)}.
$$
In addition to $\sum_i e_i(s)=\sum_i y_i(s)$, require that every finite real coefficient family satisfies
$$
\sum_{s,k} c_{s,k}(sa+b)^k\ge0 \text{ on }[l,R]^2
\quad\Longrightarrow\quad
\sum_{s,k} c_{s,k}D_{s,k}\ge0 .
$$
The coefficients may have either sign. [PositiveExtension.lean](PositiveExtension.lean) proves this test sufficient by the Riesz extension and representation theorems. Testing a zero polynomial with both signs forces consistency. The constant polynomial lets the span dominate every continuous function on the box. The converse follows by integration, giving `algebraic_iff`. This equivalence still requires positivity for **all** finite families. A numerical sample of such inequalities cannot discharge it.

The [earlier fork version](https://github.com/npnelson/open-math-agents/tree/5ddfdff6fa4fc0755d3bfd2ed0fcf6089fcf76d1/research/refined-bmv) remains available. A [parallel npnelson worktree](https://lefttosolve.com/api/desk/board?problem=refined-bmv-general-lower-bound&since=2451469) reports an all-real Euler-product construction and a transfer via one-sided differences of the density. [Note 2452945](https://lefttosolve.com/api/desk/board?problem=refined-bmv-general-lower-bound&since=2452944) also reports a reduction to ordinary power projections there. The files here implement the rational beta product and two forward differences of a primitive. The two worktrees share the earlier package and operator.

## The word and grid reductions

[WordCriterion.md](WordCriterion.md) gives the formulas and the verification boundaries. [CountableReduction.lean](CountableReduction.lean) deduces the target and the quantitative bound from four-index differences of explicit word averages. The construction uses the actual diagonal entries of the second matrix. [BernsteinLimits.lean](BernsteinLimits.lean) proves scalar convergence directly in an algebraic dual. [BernsteinBox.lean](BernsteinBox.lean) and [BernsteinPositive.lean](BernsteinPositive.lean) take the two limits in succession.

* [SegmentSigns.lean](SegmentSigns.lean) proves all signs at second degree zero.
* [HingeDensity.lean](HingeDensity.lean) and [HingeUpper.lean](HingeUpper.lean) compare each hinge for arbitrary real diagonal multipliers. [AffinePencil.lean](AffinePencil.lean) and [SquareWords.lean](SquareWords.lean) handle the exchanged letters and both marked positions. [DensityMoments.lean](DensityMoments.lean) verifies the normalization after integrating against a power. [QuadraticSigns.lean](QuadraticSigns.lean) proves the entire first-degree-at-most-two family for all second degrees. [MixedReduction.lean](MixedReduction.lean) reduces the question to first degree at least three and second degree at least one. The cut argument covers these degrees too.
* [GridReduction.lean](GridReduction.lean) shows that for each fixed dimension it suffices to pass [FiniteStage](FiniteStages.lean) for arbitrarily large integers. This is a different sufficient assumption. It has no quantification over matrices with arbitrary real entries. Lean treats the entries as casts and quotients in the real and complex fields. An executable rational decision procedure is outside the verified result. The grid still grows exponentially in the number of matrix entries.
* [CutMoments.md](CutMoments.md) gives a written proof for every degree by residues at the levels of the first spectrum. [MarkedPencil.lean](MarkedPencil.lean) proves reconstruction given pole coefficients matching the specified coefficient of the marked trace polynomial. The final Lean proof computes the coefficients directly from formal series and proves positivity, bypassing the residue argument. The recurrence and exact checks are separate from the formal proof.

The mixed and grid reductions are sufficient conditions. The equivalences above for smooth, power and algebraic projections use their own hypotheses and do not assert equivalence between BMV and a particular grid test.

## How the checked deductions fit

* [PencilComparison](PencilComparison.lean) uses positivity of the common kernel to compare the lower tails against the ordered pencil. The two split identities give clipping. [ClippingIntegral](ClippingIntegral.lean) and [LayerIntegral](LayerIntegral.lean) integrate the difference directly, treating $m=2$ separately.
* [BasisTransfer](BasisTransfer.lean) and [KernelSigns](KernelSigns.lean) use the rows and columns of the change-of-basis matrix. With $P_{ijk}=U_{ik}\overline{U_{jk}}$ the spectral weights are $q_{kl}=\sum_{ij}L_{ij}\operatorname{Re}(P_{ijk}\overline{P_{ijl}})$. The sign off the diagonal changes with $p$. [FiniteComparison](FiniteComparison.lean) combines the sign with the two bounds for the integrated pair and the sharpened estimate (11).
* [Araki](Araki.lean) tests $F(z)=e^{zY/2}e^{zX}$ at $\theta=Q/M$ using the singular vectors at $\theta$. For $F(\theta)=U\operatorname{diag}(e^{s_i})V$ the scalar test is $\sum_i e^{(2M-zM/Q)s_i}(U^*F(z)V^*)_{ii}$. Its value at $\theta$ is the left trace power $L$. On the left edge its norm is bounded by $L$. On the right edge [Young's inequality and the unitary row and column identities](StripEdges.lean) bound its norm by $(1-1/(2Q))L+R/(2Q)$ with $R$ the right trace power. [Three lines](StripAnalytic.lean) gives $L\le R$.
* [TraceStep](TraceStep.lean) and [MiddleStep](MiddleStep.lean) apply this twice. [Reduction](Reduction.lean) combines the estimates and exchanges counts. [SmoothReduction](SmoothReduction.lean) uses the integrated comparison directly, bypassing the older `WordRepresentation` interface.

## Quick standalone check

Use Lean **4.33.1** with Mathlib **0df444a360eaa60ab8c11dca51a86af692955474** and its compiled dependencies on `LEAN_PATH`. The verification here used this repository's `formal-conjectures` environment. Choose one file.

| Source | What it checks | Size (LF) |
| --- | --- | ---: |
| [RefinedBMVQuantitative.lean](RefinedBMVQuantitative.lean) | Main theorem, equality, corrections at all levels, and strictness | 476,875 bytes |
| `RefinedBMVFull.lean` in the [review ZIP](RefinedBMV-Quantitative.zip) | Both routes, the power and finite pinching theorems, exact two-copy identity, quantitative bounds, fresh proposed definitions | 586,411 bytes |

Both sources import Mathlib alone. Each defines the same named declarations, so check them individually. In a directory with the chosen file, using a shell configured with the pins above, run

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j 5 -o RefinedBMVQuantitative.olean RefinedBMVQuantitative.lean &&
leanchecker -v RefinedBMVQuantitative
```

For the larger file substitute `RefinedBMVFull` in both commands. On Windows PowerShell use `$env:LEAN_PATH = "$PWD;$env:LEAN_PATH"`. The ZIP includes both files and the actual compiler and replay output. The compact file has SHA-256 `0b41bae8ec3dedb4f9d62cba2306a339d4d7afa2e121ce795d93361dc755b6c6`. The full file has SHA-256 `035154695a79958ea291b31f2c50f77dff2d7aa1e43785ef3011f7d76bfc972b`. Hash the downloaded bytes before any line-ending conversion.

**Local results.** Both standalone compilations and both kernel replays exited successfully. All 11 printed axiom reports in the compact proof and all 21 in the full proof list only `propext`, `Classical.choice` and `Quot.sound`. A separate compilation and kernel replay also passed for the nine [review modules](power-review) through `ProposalAudit`. The four diagnostic scripts `check_gap.py`, `check_cut_moments.py`, `check_beta.py` and `check_word_criterion.py` passed. Their finite checks are supplementary.

**Project status.** The 500,000-byte limit applies to a physics proof file. The compact proof was copied to the expected proof path in a local staging directory. The project format checker reported only the missing accepted statement. The larger file is for review. This fork contains no change to the official statements or proofs. If a different statement is accepted, the corresponding definitions and theorem will need to be checked again.

## Reproduce the modular review

[BMVCore.lean](power-review/BMVCore.lean) groups the 163 source modules reachable from `Equality`, `FinitePinching` and `ExactGap`. The original module names mark the sections. Mathlib imports are gathered at the front, local imports are removed, and diagnostics are collected at the end. These sections were checked together. The separate earlier explorations in this directory are outside that replay. The order of the assembled modules is in `core-modules.txt` in the ZIP.

From `power-review` with the same Lean environment, run

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
set -- BMVCore PowerClosure MatrixGap Reflection ExtraGap Series Strict Quantitative ProposalAudit
for module in "$@"; do
  lean -j 4 -o "$module.olean" "$module.lean" || exit 1
done
leanchecker -v "$@"
```

[PowerClosure](power-review/PowerClosure.lean) obtains the power sheet and derives the target via `lower_via_powers`. [MatrixGap](power-review/MatrixGap.lean) uses `quantitative_of_powers`. [Reflection](power-review/Reflection.lean), [ExtraGap](power-review/ExtraGap.lean), [Series](power-review/Series.lean), [Strict](power-review/Strict.lean) and [Quantitative](power-review/Quantitative.lean) then give the [finite improvements](Quantitative.md). [ProposalAudit](power-review/ProposalAudit.lean) restates the proposed definitions in a new namespace and applies `lower_via_powers` directly. Lean therefore checks definitional agreement, including order of multiplication, subset size, normalization, real trace, and scalar multiplication.

The compact file starts with the 138 modules reachable from `Equality`. It uses `quantitative_bound` from the direct proof in place of `quantitative_of_powers` in the matrix step. The six quantitative modules otherwise give the same proofs. This omits the alternative power deduction and auxiliary audits while retaining the quantitative theorem.

## Positive definite inputs and Open Quantum Problem 40

[Positive.lean](power-review/Positive.lean) imports the compact proof and Mathlib. It adapts the Boolean word bijection and the empty word argument from the [companion proof](https://github.com/npnelson/open-math-agents/tree/706f81fb1090a9f1599b7599e818c389c91a06d8/research/refined-bmv/review). For positive definite $A,B$, take $H=\log A$ and $K=\log B$ by continuous functional calculus. Multiplicities and dimension may be any natural numbers. The correction is defined as zero if either count is zero. For each finite level we prove all three equivalences

$$
G_\ell=0
\quad\Longleftrightarrow\quad
\mathcal A=Z
\quad\Longleftrightarrow\quad
\mathcal A=Z+G_\ell
\quad\Longleftrightarrow\quad
(n=0\ \lor\ m=0\ \lor\ AB=BA),
$$

where $Z=\operatorname{Re}\operatorname{Tr}\exp(n\log A+m\log B)$. This is the positive definite formulation. It makes no assertion about logarithms of singular matrices.

[PositiveAudit.lean](power-review/PositiveAudit.lean) imports [Google DeepMind's actual Problem 40](https://github.com/google-deepmind/formal-conjectures/blob/b1c0814cc18e4a2e62cbec6ff1b278384a8806c2/FormalConjectures/OpenQuantumProblems/40.lean#L105-L120). The original source matches Git blob `4501a5b97dd41477808a7eb8b17d665dada7e5da`. The Boolean-word theorem `quantitative_lower` uses the original `wordTraceAverage`. The derived `lower_from_quantitative` has the exact type of `refined_bmv.parts.lower`. A separate final type comparison mentions that conjecture. Its statement file emits three placeholder warnings when compiled. Neither checked proof depends on those declarations.

To reproduce the optional comparison, start in the directory where you compiled `RefinedBMVQuantitative.olean`. Keep that directory on `LEAN_PATH`. The first two commands use only the compact proof and Mathlib.

```bash
export LEAN_PATH="$PWD/power-review:$LEAN_PATH"
lean -j 4 -o power-review/Positive.olean power-review/Positive.lean
leanchecker -v Positive
```

For the remaining commands set `FC_LIB` to the absolute path of the compiled Formal Conjectures project's `.lake/build/lib/lean`. This check used the utility build from commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and the Problem 40 file linked above. Put that source at `FormalConjectures/OpenQuantumProblems/40.lean` relative to the current directory, then run

```bash
export LEAN_PATH="$LEAN_PATH:$FC_LIB"
lean -j 3 -o FormalConjectures/OpenQuantumProblems/40.olean FormalConjectures/OpenQuantumProblems/40.lean
lean -j 4 -o power-review/PositiveAudit.olean power-review/PositiveAudit.lean
leanchecker -v Positive PositiveAudit
```

All three printed axiom reports in these two extensions contain the same three permitted axioms. See the `verification` directory of the ZIP for source and proof diagnostics.
