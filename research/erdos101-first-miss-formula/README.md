# Which cofactor wins at the first LCM failure?

On the two vertically shifted parabolas sampled at $x=0,\ldots,n-1$, let $T_{ph}(n)$ count the lines through four sample points for shift $ph$. Fix a prime $p$ and allow every positive integer cofactor $h$. Write $L_b=\operatorname{lcm}(1,\ldots,b)$. At the endpoint $n=(b+1)p$, let $M(p)$ be the first positive index $b$ where $L_b$ fails to win uniquely. The preceding study proved $M(p)\sim\log p$. The following exact arithmetic formula identifies both the index and the winner. The unrestricted shift maximization question and Erdős #101 remain open. [Earlier result](../erdos101-prime-multiple-envelope/README.md) · [Erdős #101](https://www.erdosproblems.com/101)

## Exact first failure

For each prime power $t\ge2$, write $A=L_{t-1}$, $C=L_t$, and define the integer

$$S_t=\frac Ct+(C-A)\sum_{d=1}^{t-1}\frac1d.$$

For **every prime $p$**, $M(p)$ is the least prime power $t$ with $S_t\ge p$. At that endpoint $L_{t-1}$ is the unique winner among all positive cofactors. The thresholds are even, so for odd primes the test is $S_t>p$. Direct kernel-checked counts handle $p=2,3$, giving $M(2)=2$ and $M(3)=3$. Computing $M(p)$ now takes only a scan of successive LCM changes. [First-failure theorem and small-prime certificates](ExactMiss.lean)

| $t$ | 2 | 3 | 4 | 5 | 7 | 8 | 9 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $S_t$ | 2 | 8 | 14 | 112 | 942 | 1,194 | 4,846 | 76,330 |

For $p=211$, the first crossing is $t=7$. At $n=8p$ the unique winning cofactor is 60. For $p=1{,}000{,}000{,}000{,}039$, the crossing is $t=29$ with $S_{29}=8{,}911{,}641{,}922{,}484$, and the winner is $L_{28}=80{,}313{,}433{,}200$.

## Why a competitor cannot catch up

At the endpoint indexed by $b<p$, the earlier GCD reduction puts every positive-scoring maximizer among the divisors of $L_b$. For such a divisor $h$, the score is the sum over $d\mid h$, $1\le d\le b$, of $((b+1-d)p-h/d)_+$, where $x_+=\max(x,0)$. [Factor-pair count and GCD reduction](../erdos101-prime-multiple-envelope/PrimeEnvelope.lean)

Suppose $L_b$ has won uniquely and $L_b\le pb$. At $n=(b+1)p$ every old summand for $L_b$ is already active or zero at its breakpoint because $d(b+1-d)\ge b$. Increasing $n$ by $p$ therefore adds exactly $bp$ to its old terms. Any cofactor missing an old divisor gains at most $(b-1)p$ from those terms and at most $p$ from the new divisor $b+1$. It began strictly behind, so it stays behind. This increment argument applies to the exact scores of divisors of $L_{b+1}$ when $b+1<p$. A cofactor containing all old divisors but missing $b+1$ loses to $L_b$ if it is larger. A divisor of $L_{b+1}$ containing all the old divisors and $b+1$ must be $L_{b+1}$. [Propagation theorem](Propagation.lean)

For a jump $A=L_b<C=L_{b+1}$, comparing the two survivors at the next endpoint favors $C$ exactly when $p>S_{b+1}$, with equality giving a tie. If $C>p(b+1)$, its new term is zero and it already loses to $A$ among the old terms. Otherwise every term is in the linear range and direct subtraction gives the threshold.

At a successful jump, $C\le2S_{b+1}<2p$. Indeed the cost increase from $d=1$ alone is $C-A\ge C/2$. Between jumps the LCM is constant. Starting from $L_1=1$, this supplies the activity bound for each step before the first miss. A failure must occur before $b=p$ when $p\ge5$, since $(p-2)(p-1)$ divides $L_{p-1}$ and exceeds $2p$. The LCM changes exactly at prime powers. These facts allow induction through the first failure.

Finally put $N_b=L_b H_b$, where $H_b=\sum_{d\le b}1/d$. Exactly one summand $L_b/d$ is odd, the one with $d$ equal to the largest power of 2 at most $b$. Thus $N_b$ is odd and $S_t=N_t-N_{t-1}$ is even. The Lean proof uses Mathlib's formalization of the classical 2-adic valuation of harmonic numbers. [Mathlib harmonic-number proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Harmonic/Int.lean)

## One endpoint later

For **every prime $163\le p\le779$**, the first miss is $7$, with unique winner $60$ at $n=8p$. At $n=9p$, the unique winner is **120**, which equals no $L_j$. In this range every divisor of $L_8=840$ has a score affine in $p$. For example, the scores of $60$, $120$, and $420$ are respectively $33p-147$, $34p-309$, and $35p-1089$. The middle line overtakes the first at 162 and meets the third at 780. A kernel-checked certificate compares it with every divisor throughout the intervening integer range. At $p=211$, a separate enumeration of unordered factor pairs gives 6,865 lines for the winning shift $211\cdot120$. [Affine certificate](Propagation.lean) · [Two consecutive winners](ExactMiss.lean)

The next question is which old prime power a new winner can afford to omit. At $b=8$, $120=L_8/7$ retains the new power of 2 and omits the prime introduced at index 7. The experiment also tests a restriction one endpoint beyond the first miss. With $m=M(p)$, every winner there other than $L_{m-1}$ in the scan either contains every $d\le m$, or misses exactly one such positive $d$ and contains $m+1$ as a divisor. This last observation is computational. A general rule selecting the winning omission remains to be found.

## Reproduction

Run the following commands from the repository root, using the formal-conjectures, Mathlib, PrimeNumberTheoremAnd and LeanArchitect pins in the [preceding verification instructions](../erdos101-prime-multiple-envelope/README.md#lean-reproduction).

~~~sh
python -B research/erdos101-first-miss-formula/experiment.py
python -B research/erdos101-prime-multiple-envelope/verify.py \
  --pnt /path/to/PrimeNumberTheoremAnd --architect /path/to/LeanArchitect --first-miss-formula
~~~

The experiment checks every earlier endpoint and the entire winning set at the first miss for all 667 primes from 5 through 4,999 and the six listed probes in its source. It checks the two exceptional primes by direct factor pairs, then compares the affine profiles with an independent factor-pair enumeration at $p=211$. The verifier builds the Lean dependencies in a fresh directory and audits the public theorems against the project's axiom allowlist. [Experiment](experiment.py) · [Verifier](../erdos101-prime-multiple-envelope/verify.py)
