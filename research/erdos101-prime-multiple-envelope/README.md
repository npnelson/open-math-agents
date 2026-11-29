# The maximizing cofactor of a prime multiple

Take the points $(x,x^2)$ and $(x,x^2+k)$ for the integers $0\le x<n$. Write $T_k(n)$ for their number of four-point lines. We determine the maximum over the infinite family of shifts $k=ph$, with a prescribed prime $p$ and arbitrary positive cofactor $h$, throughout explicit intervals of sample sizes. The unrestricted Erdős problem concerns all planar configurations with no five collinear and remains open. The question of whether a divisor record attains the maximum over *all* shifts of these two parabolas also remains open. [Erdős #101](https://www.erdosproblems.com/101) · [Prior geometric count](../erdos101-arithmetic-parabolas/README.md) · [Divisor-record conjecture](../erdos101-shift-statistics/README.md) · [Prior uniform comparison theorem](../erdos101-semiprime-probes/README.md)

## Exact transition

Put $L_j=\operatorname{lcm}(1,\ldots,j)$ and $H_j=\sum_{d=1}^j1/d$. Fix $t\ge2$, put $A=L_{t-1}$ and $C=L_t$, and suppose that $p>\max(C,AH_{t-1})$. Write $n=tp+s$ with $0\le s\le p$.

If $A=C$, then $A$ is the unique maximizing cofactor throughout the band. If $A<C$, set

$$s_t=\frac C t+(C-A)H_{t-1}.$$

This is an integer. For **every** positive cofactor, the complete set of winners is

| Offset in the band | Maximizing cofactors |
|---|---|
| $s<s_t$ | $A$ alone |
| $s=s_t$ | $A$ and $C$ |
| $s>s_t$ | $C$ alone |

The formula allows $s_t>p$. For each fixed $t$ with $A<C$, the transition lies inside the band for all sufficiently large primes. The LCM changes exactly when $t$ is a prime power. At $p=211,t=5$, the only winners at $n=1167$ are 12 and 60, each with 2,533 four-point lines. At $p=1009,t=7$, the switch from 60 to 420 occurs 942 samples into the band. The size condition matters. At $p=5,t=4,n=20$, cofactor 2 has 22 lines, while the two candidate LCMs 6 and 12 have 19 and 8. [Band theorem and ties](Transitions.lean) · [Prime-power criterion](Obstruction.lean)

**Proof.** Each strict positive factor pair of $ph$ contributes $(n-a-b)_+$ lines. At least one factor carries $p$. Writing that factor as $pd$ bounds the count by $\sum_{d\mid h}(n-pd-h/d)_+$. This counts every contributing pair at least once even if $p\mid h$. When $p\nmid h$, each pair has exactly one such orientation, and the bound is an equality. On the band only $d\le t$ can contribute. [Factor orientation](PrimeEnvelope.lean)

If $A\nmid h$, at least one $d<t$ is absent. The sum of the ideal contributions $n-pd$ for $d<t$ then loses at least $p+s$. Adding $d=t$ can restore at most $s$. For cofactor $A$, the total cost of the $A/d$ corrections is exactly $AH_{t-1}<p$, so this cofactor strictly beats $h$. If $A\mid h$, split according to whether $t\mid h$. In each class the least possible cofactor divides every member and supplies the same divisors through $t$. It increases their contributions term by term and improves the $d=1$ term strictly against any larger member. The surviving cofactors are $A,C$. When they differ, subtracting the two scores gives the signed difference

$$T_{pC}(tp+s)-T_{pA}(tp+s)=(s-C/t)_+-(C-A)H_{t-1},$$

which gives the table.

## How long the LCMs keep winning

For a prime $p$ let $M(p)$ be the least positive $b$ for which $L_b$ fails to be the **unique** maximizing cofactor at the endpoint $n=(b+1)p$. This first failure always exists, and along the primes

$$\boxed{M(p)\sim\log p}.$$

The logarithm is natural. A more precise arithmetic localization, valid for $M=M(p)\ge2$, is

$$p\le(M+1)L_M,\qquad L_M<pM^3.$$

To see why, $(b+1)L_b<p$ guarantees the endpoint win by the band theorem. Conversely, winning requires a positive count since cofactor one already scores. A contributing factor pair has product $pL_b$ and both factors less than $n$, giving $L_b<p(b+1)^2$. The index $M-1$ succeeds and $M$ fails. Combining the two inequalities with $L_M\le M L_{M-1}$ gives the localization. The identity $\log L_b=\psi(b)$ and the prime number theorem give $\log L_b/b\to1$. Also $M(p)\to\infty$ since every fixed initial set of bands eventually succeeds. Taking logarithms of the localization proves the limit. The Lean proof includes existence of the first failure and both estimates. [Kernel-checked asymptotic](FirstFailure.lean) · [Pinned formal prime number theorem](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean)

## A barrier to eliminating shifts by divisor counts

For every fixed $b\ge1$ and all sufficiently large primes $p$, one sample size $(b+1)p$ makes $pL_b$ beat **every other positive multiple of $p$ simultaneously**. Thus a list containing every smaller cofactor, even with the choice permitted to depend on the multiplier and the sample size, cannot eliminate $L_b$ by a uniform coprime comparison. For example, 360 and 420 each have 24 divisors. Earlier work exhibited prime multipliers reversing that particular comparison. At $p=2017,n=16136$, cofactor 420 beats every other cofactor. [Earlier two-shift reversal](../erdos101-factor-swap/README.md) · [Simultaneous obstruction](Obstruction.lean)

The gap from divisor records can grow arbitrarily large. For each $K\ge1$ and all $b\ge3^{20(K+2)}$, there is a positive $r$ with

$$Kr<L_b,\qquad 49\,\tau(r)\ge50\,\tau(L_b).$$

Here $\tau$ counts positive divisors. To construct $r$, use Bertrand's postulate to choose $b/2<q\le b$. This prime occurs once in $L_b$. Let $a=\lfloor\log_2 b\rfloor$, $c=\lfloor\log_3 b\rfloor$, $u=\lfloor a/2\rfloor-(K+1)$ and $v=\lfloor c/2\rfloor$. Replace $q$ by $2^u3^v$. Squaring shows $2^{K+1}2^u3^v\le b$, so $K2^u3^v<q$. The two exponent increases each multiply the divisor count by at least $10/7$, while removing $q$ divides it by two. The explicit lower bound on $b$ absorbs the integer rounding. Classical work of Ramanujan studies the divisor counts of these LCMs. The application here is that their strict geometric optimality persists despite the cheaper competitor. [Divisor-count proof](DivisorRecords.lean) · [Ramanujan, *Highly Composite Numbers*](https://ramanujan.sirinudi.org/Volumes/published/ram15.pdf)

## Reproducing the experiment

Run **python -B research/erdos101-prime-multiple-envelope/experiment.py** from the repository root. The first enumeration generates all unordered factor pairs with sum below the largest sampled height and product divisible by $p$, including pairs for which both factors carry $p$. Sorting a cofactor's gaps $g_i$ gives its count as the maximum of $jn-\sum_{i\le j}g_i$ over ranks $j$. Keeping every cofactor attaining the smallest sum at each rank preserves all ties. The scan checks the predicted counts and winner sets at 21,572 band/offset pairs across 25 bands. An independent integer-slope secant calculation checks the small-prime counterexample. [Experimental source](experiment.py)

The second algorithm uses a further exact reduction. If $b<p$, $n\le (b+1)p$ and a positive-scoring $h$ does not divide $L_b$, it is strictly beaten by $\gcd(h,L_b)$. The gcd preserves exactly its divisors through $b$ and decreases $h/d$ strictly at every active term. It is coprime to $p$, so its oriented count is exact. Only the divisors of $L_b$ need be evaluated at the first potentially failing endpoints. The algorithms agree on the endpoints of all 25 bands checked above. These are selected exact computational first failures. [GCD reduction](PrimeEnvelope.lean)

| Prime $p$ | $M(p)$ | $L_{M(p)}$ | Unique winning cofactor at that endpoint |
|---:|---:|---:|---:|
| 211 | 7 | 420 | 60 |
| 2,017 | 9 | 2,520 | 840 |
| 1,000,003 | 13 | 360,360 | 27,720 |
| 1,000,000,007 | 23 | 5,354,228,880 | 232,792,560 |
| 1,000,000,000,039 | 29 | 2,329,089,562,800 | 80,313,433,200 |

## Lean reproduction

The project pin is Lean 4.33.1, formal-conjectures **9097e2f90e66d2f6244209cb1c07f7120d17ec53**, Mathlib **0df444a360eaa60ab8c11dca51a86af692955474**. Use the same two pinned source dependencies as in the preceding semiprime study. The verifier compiles the dependencies and the five research modules into a fresh temporary directory. It audits the public theorems and the upstream WeakPNT using the project's axiom allowlist. The two unfinished declarations elsewhere in the upstream Wiener file are absent from these dependency reports. [PrimeNumberTheoremAnd source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807213fc3584523d09e0311d7dc073ff5) · [LeanArchitect source](https://github.com/hanwenzhu/LeanArchitect/tree/0f5bc0209ae02a7fb0cfe7d113d4094542cee221) · [Verifier](verify.py)

~~~sh
python -B research/erdos101-prime-multiple-envelope/verify.py \
  --pnt /path/to/PrimeNumberTheoremAnd --architect /path/to/LeanArchitect
~~~
