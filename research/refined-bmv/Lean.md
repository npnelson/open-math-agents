# Lean verification of the refined BMV argument

**The all-count theorem has one unproved mathematical input in Lean.** Start with [general_of_powers](PowerReduction.lean), the [PowerSheet](ProjectionPowers.lean) data it uses, and the [proof guide](PowerProof.md). [PowerAudit.lean](PowerAudit.lean) prints the final types and kernel dependencies. [Audit.lean](Audit.lean) covers the earlier results. The definitions of `word` and `averageTrace` in [WordMean.lean](WordMean.lean) follow [proposed statement #217870](https://github.com/lefttosolve2/open-math-agents/pull/217870). This is local research. No upstream proof acceptance is implied.

## What is unconditional

* [commuting](WordMean.lean) proves equality for commuting $H,K$ in every dimension at all counts.
* [small_count](SmallCounts.lean) proves the requested lower bound for all Hermitian $H,K$ in every finite dimension whenever $\min(n,m)\le2$. In fact [individual](SmallCounts.lean) proves the lower bound for each individual real word trace with one or two occurrences of the first letter. The complement bijection gives the other order for the average.
* [exact_gap_exp](ExactGap.lean) proves that at $n=m=2$ the word mean is the symmetric product trace plus $\operatorname{Tr}((AB-BA)^*(AB-BA))/3$. Thus the equal-count coefficient is sharp at two. Lean enumerates the six subsets and groups the traces using cyclicity.
* [exponential_le_product](Reduction.lean) proves the second inequality of [General.md](General.md) for arbitrary positive counts. [alt_proved](Araki.lean) proves the Araki–Lieb–Thirring inequality in the required form for positive integer trace powers. [symmetric_product_limit](ProductLimit.lean) proves the symmetric Lie product formula by taking a local inverse of the exponential at zero.
* [equal_finite and unequal_finite](FiniteComparison.lean) prove the stronger comparison for the explicit integrated quadratic form. This includes the coefficients $1/2$ and $(m+2)/(6m)$ and the passage between two complex eigenbases. The [sharp kernel bound](SharpKernel.lean) and [positivity of the divided differences](LoewnerGram.lean) allow repeated eigenvalues. These are unconditional lemmas about the form. The identification with a bound on the word mean follows from the power identity described below.

For the small-count proof, let $A=e^H,B=e^K$. Every word with two occurrences of $A$ gives, up to cyclic rotation, $AB^kAB^\ell$ with $k+\ell=m$. Use $P=B^{k/2}AB^{\ell/2}$. Positivity of $(P-P^*)^*(P-P^*)$ gives $\operatorname{Re}\operatorname{Tr}(P^2)\le\operatorname{Tr}(P^*P)$. The right side is the given word trace. The left side is the symmetric product trace with the roles reversed and exponent two. The exponential comparison finishes it.

## From power projections to fractional powers

[ProjectedQuadratic.lean](ProjectedQuadratic.lean) proves all three evaluations for any Hermitian second matrix of the required form. The input on each smaller spectrum consists of the ordinary power projection in both real coefficients, and positivity on continuous tests $f(a)$ and $f(a)b^2$ with $f$ nonnegative on a compact positive interval containing the first spectrum. Both are direct properties of the planar formula.

[PencilMoments.lean](PencilMoments.lean) differentiates the power projection twice. The scalar side is a finite algebraic recursion, so the linear extension of the functional needs no topology. [SegmentMoments.lean](SegmentMoments.lean) uses cyclicity and integrates the polynomial powers on each segment, including zero-length segments. [MomentDensity.lean](MomentDensity.lean) and [ContinuousMoments.lean](ContinuousMoments.lean) extend the two moment identities to continuous coefficients by polynomial approximation. [ProjectionReduction.lean](ProjectionReduction.lean) transports the result between bases and supplies the older quadratic obligation. The final theorem no longer asks for these evaluations.

## The scalar integral

[BetaHinge.md](BetaHinge.md) supplies a real-variable alternative to the complex arc. [BetaNormalization.lean](BetaNormalization.lean) proves the beta integral cancellation. [BetaUniform.lean](BetaUniform.lean) assumes a finite measure satisfying `BinLaw`, weights the product measure by its coordinate and proves that the transformed measure is uniform. [BetaCutoff.lean](BetaCutoff.lean) proves the discontinuous test identity even at the cutoff. [BetaRay.lean](BetaRay.lean) proves nonnegativity, the change of variables, integrability and the first hinge. [BetaSquare.lean](BetaSquare.lean) proves joint integrability and the squared hinge by Fubini.

[bin_law_exists](BinomialLaw.lean) now supplies the law for **every real** $r>0$. [EulerPair](EulerPair.lean) pairs factors in finite Euler products to realize them as moments. [EulerLimit](EulerLimit.lean) takes the gamma quotient limit. Compactness supplies a law with the required moments and the positive real moments exclude mass at zero.

## The precise open input

[PowerPinching d](PowerReduction.lean) asks for the ordinary power tests of [Dinh, Le and Vuong, Theorem 3.1, equation (8)](https://arxiv.org/html/2610.31851v1#S3) for a positive diagonal first matrix and an arbitrary positive definite second matrix. See [equation (P)](PowerProof.md#the-external-input) for the identity, the positive measure and the common compact square. [LogProjection.md](LogProjection.md) gives an alternative written proof. Neither proof of this input has been formalized here.

[finite_iff_powers](FinitePinching.lean) proves the input equivalent to [a sign condition on finite sums](PowerProof.md#a-finite-formulation-of-the-open-input). The latter quantifies over all degrees and allows both signs of the coefficients. It suffices to prove either one. The equivalence applies to the two inputs alone.

* [ProjectionPowers](ProjectionPowers.lean) constructs the functional on power tests and the continuous coefficient tests used by the quadratic argument. [TriangleMeasure](TriangleMeasure.lean) and [MarginalMoments](MarginalMoments.lean) recover the line measures by compact moment uniqueness. [power_marginal](PowerReduction.lean) applies that result to the Hermitian pencil.
* [PencilOrder](PencilOrder.lean) proves eigenvalue monotonicity. [PencilFloor](PencilFloor.lean) proves a positive affine lower bound. [BetaSupport](BetaSupport.lean) and [BetaPencil](BetaPencil.lean) prove integrability and construct the lower kernel.
* [lower_marginal](LowerMarginal.lean) takes a one-sided difference to integrate the slope tests. The lower tail excludes the cutoff and [upper_layer](UpperLayer.lean) includes it. These conventions allow mass on the graph. [pinched_clip](PinchingReduction.lean) compares the original and clipped spectra using their respective representations.

## An alternative way to prove the input

[CircleProof.md](CircleProof.md) proposes a determinant argument using two circle averages. [JensenLoss](JensenLoss.lean) checks the nonnegative density. [CircleReduction](CircleReduction.lean) and [EllipticLimit](EllipticLimit.lean) prove that its moment identity suffices for `PowerPinching d`. [CircleLimit](CircleLimit.lean), [SpectralLimit](SpectralLimit.lean) and [CircleWeight](CircleWeight.lean) check removal of the Cauchy weight given the finite-radius evaluation and spectral data. [CircleAverages](CircleAverages.lean) evaluates the factored products, allowing zeros on the circle. Deriving these products by change of variables and determinant identities, justifying the exchange of circle integrals and passing from lines to planar moments still need formalization. This is a route toward the same missing input.

## How the checked deductions fit

* [PencilComparison](PencilComparison.lean) uses positivity of the common kernel to compare the lower tails against the ordered pencil. The two split identities give clipping. [ClippingIntegral](ClippingIntegral.lean) and [LayerIntegral](LayerIntegral.lean) integrate the difference directly, treating $m=2$ separately.
* [BasisTransfer](BasisTransfer.lean) and [KernelSigns](KernelSigns.lean) use the rows and columns of the change-of-basis matrix. With $P_{ijk}=U_{ik}\overline{U_{jk}}$ the spectral weights are $q_{kl}=\sum_{ij}L_{ij}\operatorname{Re}(P_{ijk}\overline{P_{ijl}})$. The sign off the diagonal changes with $p$. [FiniteComparison](FiniteComparison.lean) combines the sign with the two bounds for the integrated pair and the sharpened estimate (11).
* [Araki](Araki.lean) tests $F(z)=e^{zY/2}e^{zX}$ at $\theta=Q/M$ using the singular vectors at $\theta$. For $F(\theta)=U\operatorname{diag}(e^{s_i})V$ the scalar test is $\sum_i e^{(2M-zM/Q)s_i}(U^*F(z)V^*)_{ii}$. Its value at $\theta$ is the left trace power $L$. On the left edge its norm is bounded by $L$. On the right edge [Young's inequality and the unitary row and column identities](StripEdges.lean) bound its norm by $(1-1/(2Q))L+R/(2Q)$ with $R$ the right trace power. [Three lines](StripAnalytic.lean) gives $L\le R$.
* [TraceStep](TraceStep.lean) and [MiddleStep](MiddleStep.lean) apply this twice. [Reduction](Reduction.lean) combines the estimates and exchanges counts. [integrated_of_pinching](PinchingReduction.lean) supplies the integrated lower bound. [quantitative_of_powers](PowerReduction.lean) includes the stronger commutator coefficient and [general_of_finite](FinitePinching.lean) gives the all-count consequence in the finite formulation.

## Reproduce

The local build used Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` from the project's `formal-conjectures` environment. The 77 modules below define the verification set. Other Lean files in the directory record earlier experiments and are outside this check. Start in this directory, with `lean` and `leanchecker` on PATH and `LEAN_PATH` already set to the pinned Mathlib build and its dependencies. The following PowerShell commands use a fresh temporary output directory.

```powershell
$out = New-Item -ItemType Directory -Path (Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid()))
$env:LEAN_PATH = $env:LEAN_PATH + [IO.Path]::PathSeparator + $out.FullName
$modules = @(
  'GeneralChecks SharpKernel LoewnerGram BasisTransfer KernelSigns FiniteComparison'
  'LayerIntegral ClippingIntegral LayerMeasure PencilComparison WordMean WordProjection'
  'SpectralFrame ProductLimit TraceStep MiddleStep SingularTrace StripEdges'
  'StripAnalytic StripCurve Araki Reduction TwoLetters SmallCounts'
  'ExactGap HingePrimitive HingeArc SegmentKernel QuadraticStep PlanarProjection'
  'HingeInverse Audit PencilMoments SegmentMoments MomentDensity ContinuousMoments'
  'ProjectedQuadratic ProjectionReduction BetaNormalization BetaUniform BetaCutoff BetaRay'
  'BetaSquare PencilOrder PencilFloor BetaSupport BetaPencil BetaReduction'
  'UnitMoments EulerPair EulerLimit BinomialLaw TransferBound RightRamp'
  'SlopeDensity PlaneLimit SlopeLimit LowerMarginal PlaneUpper UpperLayer'
  'PinchingLaw PinchingReduction JetExtension ProjectionPowers TriangleMeasure MarginalMoments'
  'PowerReduction PositiveMoments FinitePinching PowerAudit'
  'EllipticLimit JensenLoss CircleReduction CircleLimit SpectralLimit CircleWeight CircleAverages'
)
foreach ($name in ($modules -join ' ').Split(' ')) {
    & lean -j 4 -o (Join-Path $out.FullName "$name.olean") "$name.lean"
    if ($LASTEXITCODE -ne 0) { throw "Lean failed on $name" }
}
$names = ($modules -join ' ').Split(' ')
$env:LEAN_NUM_THREADS = '3'
& leanchecker -v @names
if ($LASTEXITCODE -ne 0) { throw "Kernel replay failed" }
```

Keep the output directory on the Lean path and exclude older builds of these modules. This uses Lean's own kernel and is distinct from an independent mathematical review.

Read the types alongside the `#print axioms` outputs. Only `propext`, `Classical.choice` and `Quot.sound` appear in those outputs. Explicit hypotheses belong to the type and are never reported as kernel axioms.
