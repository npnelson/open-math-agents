# Lean verification of the refined BMV argument

**The general proof is incomplete in Lean.** The executable review entry point is [Audit.lean](Audit.lean). Start with the type of [general_of_planar](PlanarProjection.lean), especially its last hypothesis. The definitions of `word` and `averageTrace` in [WordMean.lean](WordMean.lean) follow [proposed statement #217870](https://github.com/lefttosolve2/open-math-agents/pull/217870). This is local research. No upstream proof acceptance is implied.

## What is unconditional

* [commuting](WordMean.lean) proves equality for commuting $H,K$ in every dimension at all counts.
* [small_count](SmallCounts.lean) proves the requested lower bound for all Hermitian $H,K$ in every finite dimension whenever $\min(n,m)\le2$. In fact [individual](SmallCounts.lean) proves the lower bound for each individual real word trace with one or two occurrences of the first letter. The complement bijection gives the other order for the average.
* [exact_gap_exp](ExactGap.lean) proves that at $n=m=2$ the word mean is the symmetric product trace plus $\operatorname{Tr}((AB-BA)^*(AB-BA))/3$. Thus the equal-count coefficient is sharp at two. Lean enumerates the six subsets and groups the traces using cyclicity.
* [exponential_le_product](Reduction.lean) proves the second inequality of [General.md](General.md) for arbitrary positive counts. [alt_proved](Araki.lean) proves the Araki–Lieb–Thirring inequality in the required form for positive integer trace powers. [symmetric_product_limit](ProductLimit.lean) proves the symmetric Lie product formula by taking a local inverse of the exponential at zero.
* [equal_finite and unequal_finite](FiniteComparison.lean) prove the stronger comparison for the explicit integrated quadratic form. This includes the coefficients $1/2$ and $(m+2)/(6m)$ and the passage between two complex eigenbases. The [sharp kernel bound](SharpKernel.lean) and [positivity of the divided differences](LoewnerGram.lean) allow repeated eigenvalues. These are unconditional lemmas about the form. Identifying a lower bound on the word mean by that form still needs analysis.

For the small-count proof, let $A=e^H,B=e^K$. Every word with two occurrences of $A$ gives, up to cyclic rotation, $AB^kAB^\ell$ with $k+\ell=m$. Use $P=B^{k/2}AB^{\ell/2}$. Positivity of $(P-P^*)^*(P-P^*)$ gives $\operatorname{Re}\operatorname{Tr}(P^2)\le\operatorname{Tr}(P^*P)$. The right side is the given word trace. The left side is the symmetric product trace with the roles reversed and exponent two. The exponential comparison finishes it.

## The precise open input

[PlanarExistence](PlanarProjection.lean) asks for the construction of `PlanarInputs` in each [spectral frame](SpectralFrame.lean), for $-1<p\le1$, $r=1+p$. Lean constructs the frame itself. Write $A=e^H$, $B=e^K$, $T=A^{-r}$, $C=T^{-1/2}BT^{-1/2}$. Work in the $A$ basis. For a fixed eigenbasis $U$ of $C$ and each positive spectrum $V\le\lambda(C)$, the intended second input is $B_V=T^{1/2}U\operatorname{diag}(V)U^*T^{1/2}$. Three obligations remain.

1. **Positive planar representation.** Construct the functional $\mathcal W$ of §2, including its projection rule for ordinary powers at the base input. Construct the finite measures providing the upper tests and the monomial rule. The principal external result here is [Dinh, Le and Vuong, Theorem 3.1](https://arxiv.org/html/2610.31851v1#S3). Only the span of the displayed test functions matters. An algebraic linear extension to the full function space need not preserve positivity outside that span.
2. **Three evaluations.** Establish the [quadratic rule](QuadraticStep.lean) for $a^{-r}, b, a^r b^2$ in each of these bases. The last evaluation is (2) with $h(a)=a^r$. Lean evaluates the [segment integral](SegmentKernel.lean) and derives $Q$ on the shifted spectrum from these three evaluations.
3. **Lower-test representation.** Construct the common nonnegative kernel, ordered pencil eigenvalues and the integral identity for the lower tests in §§3–4. This includes the continuous sector branch at the two cutoffs, integrability, the smoothing limit for the projection formula and eigenvalue ordering. [continuous_arc_identity](HingeInverse.lean) proves the normalized real integral on the active interval assuming the existence of a continuous lifted branch with the stated endpoint and sign properties. It proves interior differentiability itself. This lemma is available for constructing the kernel. It is separate from the conditional deduction.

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

The local build used Lean 4.33.1 and the matching built Mathlib from `formal-conjectures`. Start in this directory, with `lean` on PATH and `LEAN_PATH` already set to the pinned Mathlib build and its dependencies. The following PowerShell commands use a fresh temporary output directory.

```powershell
$out = New-Item -ItemType Directory -Path (Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid()))
$env:LEAN_PATH = $env:LEAN_PATH + [IO.Path]::PathSeparator + $out.FullName
$modules = @(
  'GeneralChecks SharpKernel LoewnerGram BasisTransfer KernelSigns FiniteComparison'
  'LayerIntegral ClippingIntegral LayerMeasure PencilComparison WordMean WordProjection'
  'SpectralFrame ProductLimit TraceStep MiddleStep SingularTrace StripEdges StripAnalytic'
  'StripCurve Araki Reduction TwoLetters SmallCounts ExactGap HingePrimitive HingeArc'
  'SegmentKernel QuadraticStep PlanarProjection HingeInverse Audit'
)
foreach ($name in ($modules -join ' ').Split(' ')) {
    & lean -j 4 -o (Join-Path $out.FullName "$name.olean") "$name.lean"
    if ($LASTEXITCODE -ne 0) { throw "Lean failed on $name" }
}
```

Read the types alongside the `#print axioms` outputs. Only `propext`, `Classical.choice` and `Quot.sound` appear in those outputs. Explicit hypotheses belong to the type and are never reported as kernel axioms.
