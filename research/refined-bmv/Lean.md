# Lean verification of the refined BMV argument

**[RefinedBMV.lean](RefinedBMV.lean) proves the general lower bound.** The definitions in [WordMean.lean](WordMean.lean) and the statement of `OMA.Physics.refined_bmv_general_lower_bound.main` match [proposal #217870](https://github.com/lefttosolve2/open-math-agents/pull/217870). Only positivity of dimension and counts and Hermiticity of the two complex matrices are required. There is no assumption on the spectra, words or existence of a planar representation. This is a local Lean result, pending independent review and project acceptance.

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

The [current ZIP](RefinedBMV-OQP40.zip) contains six Lean sources, including the three used here. Run these commands from the extracted folder or from [review/](review/README.md). That guide includes the additional checks for Google's Problem 40. The full modular sources are kept here in the parent directory. The standalone proof contains exactly the 135 modules needed by the entry point, including the entry point itself. It collects the Mathlib imports, puts each source in a separate section and omits intermediate reporting commands. It compiles with only the pinned Mathlib environment and dependencies on the Lean path. Its SHA-256 is `3e1e5f7ac0dc496f17d254eabfb6c3f4280aba1fea09be4dbeb8913ffb334c70`.

In a fresh extraction, with Lean 4.33.1 on PATH and LEAN_PATH set for Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies, run these PowerShell commands from the source directory.

```powershell
& lean -j 4 -o RefinedBMVStandalone.olean RefinedBMVStandalone.lean
if ($LASTEXITCODE -ne 0) { throw "Standalone proof failed" }
$env:LEAN_PATH += [IO.Path]::PathSeparator + (Get-Location).Path
& lean -j 4 -o ProposedStatementAudit.olean ProposedStatementAudit.lean
if ($LASTEXITCODE -ne 0) { throw "Statement check failed" }
& lean -j 4 -o RefinedBMVEquality.olean RefinedBMVEquality.lean
if ($LASTEXITCODE -ne 0) { throw "Equality proof failed" }
& leanchecker -v RefinedBMVStandalone ProposedStatementAudit RefinedBMVEquality
if ($LASTEXITCODE -ne 0) { throw "Kernel replay failed" }
```

The second file repeats the proposed word definitions and theorem in a fresh namespace and applies the first file's theorem directly. The third file groups the three equality modules and imports the standalone theorem. All three files compiled and passed kernel replay. The audit checks definitional compatibility with the proposed formal target. Whether that target captures the intended physical problem remains a question for reviewers.

## Reproduce

The local build used Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` from the project's `formal-conjectures` environment. The 151 modules below define the verification set. Other Lean files in the directory record earlier experiments and are outside this check. Start in this directory, with `lean` on PATH and `LEAN_PATH` already set to the pinned Mathlib build and its dependencies. The following PowerShell commands use a fresh temporary output directory.

```powershell
$out = New-Item -ItemType Directory -Path (Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid()))
$env:LEAN_PATH = $env:LEAN_PATH + [IO.Path]::PathSeparator + $out.FullName
$modules = @(
  'GeneralChecks SharpKernel LoewnerGram BasisTransfer KernelSigns FiniteComparison'
  'LayerIntegral ClippingIntegral LayerMeasure PencilComparison WordMean WordProjection'
  'SpectralFrame ProductLimit TraceStep MiddleStep SingularTrace StripEdges StripAnalytic'
  'StripCurve Araki Reduction TwoLetters SmallCounts ExactGap HingePrimitive HingeArc'
  'SegmentKernel QuadraticStep PlanarProjection HingeInverse Audit'
  'PencilMoments SegmentMoments MomentDensity ContinuousMoments'
  'ProjectedQuadratic ProjectionReduction BetaNormalization BetaUniform'
  'BetaCutoff BetaRay BetaSquare PencilOrder PencilFloor BetaSupport BetaPencil BetaReduction'
  'GammaGrid GridMatch BetaFactors BinomialScale RationalLaw RationalReduction AtomLayers'
  'ForwardProjection ForwardHinge SmoothLimit BetaPrimitive DifferenceSwap BetaTransfer'
  'SmoothPlanar WeightedLayers SmoothPowers SmoothSplit SmoothLayer SmoothComparison SmoothReduction'
  'TaylorMoment PolynomialProjection MomentReduction PositiveExtension AlgebraicReduction'
  'SegmentHinge OrthogonalHinge'
  'BernsteinLimits BernsteinBox MomentFunctional WordMoments BernsteinPositive BoxDifferences RidgeMoments CountableReduction'
  'SegmentSigns RotateDiagonal HingeDensity HingeUpper'
  'AffinePencil SquareWords HingeIntegral DensityIntegral'
  'DensityMoments DensityDifferences QuadraticSigns'
  'MixedReduction DegreeElevation RationalGrid WordContinuity GramChart GramBox FiniteStages'
  'GridReduction'
  'CutBeta CutReconstruction MarkedPencil'
  'RootBarrier AlgebraicMinimum BivariateRoot RootTuples UpperSelect'
  'WeightedSheet WeightedBoundary SpectralTail AlgebraicSigns'
  'AffineSpectrum RayleighPencil CutTransfer SeparateLevels'
  'CutPiece CutOutside'
  'PoleExpansion AlgebraicCut CutReversion LevelSeries TraceSeries'
  'LevelCut BranchTails FirstSlope OrdinarySeries'
  'SimpleSeries SeriesFixed SeriesVector SeriesInverse SeriesReality'
  'SeriesTrace FormalColumns SubstituteRoot ScaledRoot ScaledProduct'
  'QuotientSeries RootError OrderRoots MatchRoot'
  'TaylorTail UpperRay UpperLimit BuildSeries RefinedBMV'
  'Rigidity GoldenCase Equality'
)
foreach ($name in ($modules -join ' ').Split(' ')) {
    & lean -j 4 -o (Join-Path $out.FullName "$name.olean") "$name.lean"
    if ($LASTEXITCODE -ne 0) { throw "Lean failed on $name" }
}
```

For a kernel replay after compilation, use the same Lean path and pass the module names as separate arguments.

```powershell
$names = ($modules -join ' ').Split(' ')
& leanchecker -v @names
if ($LASTEXITCODE -ne 0) { throw "Lean replay failed" }
```

The checks used an initial 48-module base, a fresh 27-module build against that base and a fresh 30-module build against the previous 75. The 30-module build used seven dependency-ordered groups, with a kernel replay of each group. A combined replay then passed for all 30 requested names. The 36 axiom reports from those modules contain only the three standard axioms listed below. The next 43 modules were compiled against that base in dependency order and checked by kernel replay in groups. The three equality modules form the last group. Keep the output directory on the Lean path and exclude older builds of these modules. This uses Lean's own kernel and is distinct from an independent mathematical review.

Read the types alongside the `#print axioms` outputs. Only `propext`, `Classical.choice` and `Quot.sound` appear in those outputs. Explicit hypotheses belong to the type and are never reported as kernel axioms.
