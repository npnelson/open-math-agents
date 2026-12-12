# Lean verification of the refined BMV argument

**The general proof is incomplete in Lean.** Start with [general_of_transfer](BetaReduction.lean) and its last two hypotheses. [Audit.lean](Audit.lean) lists the preceding results, including the older reduction. The definitions of `word` and `averageTrace` in [WordMean.lean](WordMean.lean) follow [proposed statement #217870](https://github.com/lefttosolve2/open-math-agents/pull/217870). This is local research. No upstream proof acceptance is implied.

## What is unconditional

* [commuting](WordMean.lean) proves equality for commuting $H,K$ in every dimension at all counts.
* [small_count](SmallCounts.lean) proves the requested lower bound for all Hermitian $H,K$ in every finite dimension whenever $\min(n,m)\le2$. In fact [individual](SmallCounts.lean) proves the lower bound for each individual real word trace with one or two occurrences of the first letter. The complement bijection gives the other order for the average.
* [exact_gap_exp](ExactGap.lean) proves that at $n=m=2$ the word mean is the symmetric product trace plus $\operatorname{Tr}((AB-BA)^*(AB-BA))/3$. Thus the equal-count coefficient is sharp at two. Lean enumerates the six subsets and groups the traces using cyclicity.
* [exponential_le_product](Reduction.lean) proves the second inequality of [General.md](General.md) for arbitrary positive counts. [alt_proved](Araki.lean) proves the Araki–Lieb–Thirring inequality in the required form for positive integer trace powers. [symmetric_product_limit](ProductLimit.lean) proves the symmetric Lie product formula by taking a local inverse of the exponential at zero.
* [equal_finite and unequal_finite](FiniteComparison.lean) prove the stronger comparison for the explicit integrated quadratic form. This includes the coefficients $1/2$ and $(m+2)/(6m)$ and the passage between two complex eigenbases. The [sharp kernel bound](SharpKernel.lean) and [positivity of the divided differences](LoewnerGram.lean) allow repeated eigenvalues. These are unconditional lemmas about the form. Identifying a lower bound on the word mean by that form still needs analysis.

For the small-count proof, let $A=e^H,B=e^K$. Every word with two occurrences of $A$ gives, up to cyclic rotation, $AB^kAB^\ell$ with $k+\ell=m$. Use $P=B^{k/2}AB^{\ell/2}$. Positivity of $(P-P^*)^*(P-P^*)$ gives $\operatorname{Re}\operatorname{Tr}(P^2)\le\operatorname{Tr}(P^*P)$. The right side is the given word trace. The left side is the symmetric product trace with the roles reversed and exponent two. The exponential comparison finishes it.

## From power projections to fractional powers

[ProjectedQuadratic.lean](ProjectedQuadratic.lean) proves all three evaluations for any Hermitian second matrix of the required form. The input on each smaller spectrum consists of the ordinary power projection in both real coefficients, and positivity on continuous tests $f(a)$ and $f(a)b^2$ with $f$ nonnegative on a compact positive interval containing the first spectrum. Both are direct properties of the planar formula.

[PencilMoments.lean](PencilMoments.lean) differentiates the power projection twice. The scalar side is a finite algebraic recursion, so the linear extension of the functional needs no topology. [SegmentMoments.lean](SegmentMoments.lean) uses cyclicity and integrates the polynomial powers on each segment, including zero-length segments. [MomentDensity.lean](MomentDensity.lean) and [ContinuousMoments.lean](ContinuousMoments.lean) extend the two moment identities to continuous coefficients by polynomial approximation. [ProjectionReduction.lean](ProjectionReduction.lean) transports the result between bases and supplies the older quadratic obligation. The final theorem no longer asks for these evaluations.

## The scalar integral

[BetaHinge.md](BetaHinge.md) supplies a real-variable alternative to the complex arc. [BetaNormalization.lean](BetaNormalization.lean) proves the beta integral cancellation. [BetaUniform.lean](BetaUniform.lean) assumes a finite measure satisfying `BinLaw`, weights the product measure by its coordinate and proves that the transformed measure is uniform. [BetaCutoff.lean](BetaCutoff.lean) proves the discontinuous test identity even at the cutoff. [BetaRay.lean](BetaRay.lean) proves nonnegativity, the change of variables, integrability and the first hinge. [BetaSquare.lean](BetaSquare.lean) proves joint integrability and the squared hinge by Fubini.

This chain has an explicit input. `BinLaw` requires the gamma quotient moments for every nonnegative integer index and an almost sure bound. The last section of [BetaHinge.md](BetaHinge.md) supplies this law on paper using the beta product, Gauss multiplication and a compactness argument. The earlier finite calculation using only a subsequence of moments already suffices for the rational exponents in the written proof.

## The precise open input

[BetaReduction.lean](BetaReduction.lean) uses `BinomialLaws` and `SlopeTransfers d`. The former is the existence of the scalar laws just described for $0<r\le2$. The latter asks for a [SlopeTransfer](BetaReduction.lean) in each [spectral frame](SpectralFrame.lean), $r=1+p$. For every smaller positive spectrum $V$ the second matrix has the form $T^{1/2}U\operatorname{diag}(V)U^*T^{1/2}$, with $T=A^{-r}$ and $U$ the eigenbasis of $C$ in the first basis.

[PencilOrder.lean](PencilOrder.lean) proves eigenvalue monotonicity for Hermitian matrices and applies it to this concrete pencil in both arguments. [PencilFloor.lean](PencilFloor.lean) proves a positive affine lower bound. [BetaSupport.lean](BetaSupport.lean) and [BetaPencil.lean](BetaPencil.lean) prove the integrability obligations, construct the lower kernel and identify its scalar action. The remaining matrix transfer has two parts.

1. **Positive planar representation.** Construct the functional $\mathcal W$ of §2, including its projection rule for ordinary powers and compact positivity at every relevant input. Construct the finite measures providing the upper tests and the monomial rule. The principal external result here is [Dinh, Le and Vuong, Theorem 3.1](https://arxiv.org/html/2610.31851v1#S3). [LogProjection.md](LogProjection.md) gives another derivation. Only the span of the displayed test functions matters. An algebraic linear extension to the full function space need not preserve positivity outside that span.
2. **Integral projection.** Prove that the functional is local to the positive quadrant at positive spectra and maps the integral of scalar slope tests to the integral of the pencil traces. The one-sided averaging in §4 of [General.md](General.md) gives this argument in prose. `SlopeTransfer.evaluations` states the required upper-tail and integral projection laws explicitly. `SlopeTransfer.toProjection` then invokes the checked scalar identity and ordered kernel. The earlier [complex-arc approach](HingeInverse.lean) is optional.

Here is the measure convention needed in item 1. At each input, let $(a_i,b_i)$ be the pinching atoms and $\zeta$ the planar measure from the paper. On $a>0,b\ge0$ set
$$
 d\tau=d\zeta+\sum_i\delta_{a_i}(da)\,(b_i-b)_+\,db,\qquad
 d\sigma=2a^r\,d\tau.
$$
For tests vanishing with their first $b$ derivative at zero, twice integrating the second derivative against the triangular densities recovers the atoms. This gives
$$
 \mathcal W(a^j b^k)=\tfrac{k(k-1)}{2}\int a^{j-r}b^{k-2}\,d\sigma
 \quad(k\ge2),\qquad
 F_+(u)=\sigma\{a^r b\ge u\}.
$$
Equality at a cutoff is immaterial since $\zeta$ has a density and each triangular measure gives the graph zero mass. With $r=n/(m-1)$ the integrand $a^{n-r}b^{m-2}$ is $(a^r b)^{m-2}$. The [pushforward](PlanarProjection.lean), [moment integration](LayerMeasure.lean), and [coefficient extraction](WordProjection.lean) are verified given these rules.

## How the checked deductions fit

* [PencilComparison](PencilComparison.lean) uses positivity of the common kernel to compare the lower tails against the ordered pencil. The two split identities give clipping. [ClippingIntegral](ClippingIntegral.lean) and [LayerIntegral](LayerIntegral.lean) integrate the difference directly, treating $m=2$ separately.
* [BasisTransfer](BasisTransfer.lean) and [KernelSigns](KernelSigns.lean) use the rows and columns of the change-of-basis matrix. With $P_{ijk}=U_{ik}\overline{U_{jk}}$ the spectral weights are $q_{kl}=\sum_{ij}L_{ij}\operatorname{Re}(P_{ijk}\overline{P_{ijl}})$. The sign off the diagonal changes with $p$. [FiniteComparison](FiniteComparison.lean) combines the sign with the two bounds for the integrated pair and the sharpened estimate (11).
* [Araki](Araki.lean) tests $F(z)=e^{zY/2}e^{zX}$ at $\theta=Q/M$ using the singular vectors at $\theta$. For $F(\theta)=U\operatorname{diag}(e^{s_i})V$ the scalar test is $\sum_i e^{(2M-zM/Q)s_i}(U^*F(z)V^*)_{ii}$. Its value at $\theta$ is the left trace power $L$. On the left edge its norm is bounded by $L$. On the right edge [Young's inequality and the unitary row and column identities](StripEdges.lean) bound its norm by $(1-1/(2Q))L+R/(2Q)$ with $R$ the right trace power. [Three lines](StripAnalytic.lean) gives $L\le R$.
* [TraceStep](TraceStep.lean) and [MiddleStep](MiddleStep.lean) apply this twice. [Reduction](Reduction.lean) combines the estimates and exchanges counts. `general_of_planar` supplies the intermediate `WordRepresentation` from the explicit analytic data.

## Reproduce

The local build used Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` from the project's `formal-conjectures` environment. The 48 modules below define the verification set. Other Lean files in the directory record earlier experiments and are outside this check. Start in this directory, with `lean` on PATH and `LEAN_PATH` already set to the pinned Mathlib build and its dependencies. The following PowerShell commands use a fresh temporary output directory.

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
)
foreach ($name in ($modules -join ' ').Split(' ')) {
    & lean -j 4 -o (Join-Path $out.FullName "$name.olean") "$name.lean"
    if ($LASTEXITCODE -ne 0) { throw "Lean failed on $name" }
}
```

For a kernel replay after compilation, use the same Lean path and run `leanchecker -v` with the module names above as separate arguments. Keep the output directory on the Lean path and exclude older builds of these modules. This uses Lean's own kernel and is distinct from an independent mathematical review.

Read the types alongside the `#print axioms` outputs. Only `propext`, `Classical.choice` and `Quot.sound` appear in those outputs. Explicit hypotheses belong to the type and are never reported as kernel axioms.
