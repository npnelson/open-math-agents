# Which divisor can a parabola shift omit after the first LCM failure?

For a prime $p$, compare all shifts $ph$, $h\ge1$, of the two parabolas $(x,x^2)$ and $(x,x^2+ph)$ sampled at the integers $0\le x<n$. The score $T_{ph}(n)$ counts their four-point lines. Write $L_j=\operatorname{lcm}(1,\ldots,j)$, and let $m=M(p)$ be the first positive index at which $L_m$ fails to be the unique maximizing cofactor at $n=p(m+1)$. The earlier theorem determines $m$ exactly and gives $L_{m-1}$ as the unique winner there. The question here concerns the entire subsequent interval $n=p(m+1)+s$, $0\le s\le p$. [Earlier first-failure theorem](../erdos101-first-miss-formula/README.md) · [Geometric line count](../erdos101-arithmetic-parabolas/ParabolaLines.lean) · [Erdős #101](https://www.erdosproblems.com/101)

## Three candidates give the exact winner set

Put $A=L_{m-1}$, $X=L_m$ and $Y=\operatorname{lcm}(A,m+1)$. For every prime $p$ and every integer $0\le s\le p$, **a positive cofactor is globally maximizing if and only if it belongs to $\{A,X,Y\}$ and has the largest of their three scores**. This includes every tie. Consequently every integer from 1 through $m-1$ divides every winner. The only choice is whether to retain $A$, adopt $m$, or adopt $m+1$. If $m+1$ is not a prime power then $Y=A$, leaving at most two candidates. [Three-score equivalence](Selection.lean) · [Prefix divisibility](FourCandidates.lean)

### Explicit switch at consecutive prime powers

Suppose $p\ge5$ and $m+1$ is also a prime power. Define $H=\sum_{d=1}^{m-1}1/d$. The two integer offsets at which the challengers can catch $A$ are

$$d_X=\frac Xm+(X-A)H-p,\qquad d_Y=\frac Y{m+1}+(Y-A)H.$$

Before $\min(d_X,d_Y)$, $A$ wins uniquely. At that offset it ties with the challenger or challengers attaining the minimum. After it, precisely the challengers attaining the minimum win. An offset exceeding $p$ falls outside the band. The formula follows by removing the positive-part truncation from the score of each supported divisor. These untruncated sums are lower bounds and every winning candidate attains its bound. Relative to $A$, the two challengers' resulting scores are $s-d_X$ and $s-d_Y$. [Double-switch theorem](Selection.lean)

For $m=7$, the three candidates are $60$, $420$, and $120$. The delays are $942-p$ and $162$. All three outcomes occur as $p$ varies within this same first-failure class.

| Prime | Winning cofactors as the offset increases |
|---:|---|
| 113 | 60 throughout |
| 211 | 60 through offset 161, a tie with 120 at 162, then 120 |
| 787 | 60 through offset 154, a tie with 420 at 155, then 420 |

Thus for $p=211$ the next winner omits 7 in order to admit 8. For $p=787$ it admits 7 and omits 8. The closed formula determines the choice before computing a geometric line count.

## Proof of the reduction

1. **Count the active divisors.** For $p\ge5$, $m+1<p$. The GCD reduction puts every positive-scoring winner among the divisors of $L_{m+1}$. A supported index $d$ contributes $(n-pd-h/d)_+$, and each active index can gain at most $s$ over $s$ additional samples. At $n=p(m+1)$ the incumbent $A$ wins strictly and has all $m-1$ old terms active. It gains at least $(m-1)s$. Any cofactor that ties or overtakes it must therefore have at least $m$ active terms among $1,\ldots,m+1$. The primes 2 and 3 keep their incumbents at every offset, as verified from the exact factor-pair formula. [Growth proof](OneOmission.lean) · [Small-prime certificates](../erdos101-first-miss-formula/ExactMiss.lean)

2. **Identify a single omission.** Suppose $h\mid L_B$ and exactly one integer $e\le B$ fails to divide $h$. Then $2e>B$, since missing $e$ also excludes every multiple. All smaller indices divide $h$, so the LCM jumps at $e$ and $e=q^k$ is a prime power. Since $e/q\mid h$, every index through $B$ divides $qh$. Hence $L_B/h$ is a nontrivial divisor of $q$, giving $h=L_B/q$. For a winning challenger, every supported term is active in this case. [Deletion theorem](Deletion.lean)

3. **Exclude an omission before $m$.** Write $B=m+1$. If either $m$ or $B$ is prime, take that later prime $Q>e$. Replacing $L_B/q$ by $L_B/Q$ decreases the cofactor and preserves all common divisors. Pair the removed index $Q$ with the newly available $e$. Its gap strictly decreases because $pe<pQ$ and $(L_B/Q)/e\le (L_B/q)/Q$. Since the old $Q$ term is active, the exchange improves the score strictly. [Prime exchange](Exchanges.lean)

   If $B$ is not a prime power, $B\mid A$. To compare an alleged winner $h$ missing an older $e$ with $A$, set $K=\gcd(h,A)$. At the earlier height $pm$, $A$ already beats $K$. The missing old divisor leaves room for at most one extra term, at $m$, during the next $p+s$ samples. Also $h\ge2K$ because $m\mid h$ but $m\nmid A$. The term at $d=1$ therefore costs $h$ at least $K$ more than $K$ itself would cost. Since $A\le eK$, this difference covers the entire $A/B$ correction on the term at $B$. The earlier strict deficit survives. [Two-band comparison](Exchanges.lean)

   The remaining case has consecutive composite prime powers. The only such pair is $8,9$. The Lean proof uses elementary parity and factorization to obtain this special case. At $m=8$ an earlier omission permits only $h=360$ or $504$. Neither can beat $840$ anywhere in the band when $M(p)=8$. The full theorem on consecutive perfect powers is due to Mihăilescu. [Elementary proof](Neighbors.lean) · [Score comparison](FourCandidates.lean) · [Mihăilescu on Catalan’s conjecture](https://www.math.mcgill.ca/goren/cnta7/invited/Mihailescu.pdf)

4. **Exclude adopting both new prime powers.** After the preceding exclusions the four possibilities are $A,X,Y,L_B$. If $L_B>X$, then $L_B\ge2X$. Until its $B$ term activates, $X$ beats any positive score of $L_B$ on the old terms. Once that term is active all old terms fit, and their cost increase is at least $X H_m$. The first-failure threshold gives $p\le XH_m$, while the $B$ term pays strictly less than $p$. Thus $L_B$ cannot win. When $L_B=X$, the list already has at most three distinct entries. [Final elimination and exact selection](Selection.lean)

## Reproduction

Run from the repository root with the [previously documented dependency pins](../erdos101-prime-multiple-envelope/README.md#lean-reproduction).

~~~sh
python -B research/erdos101-one-omission/experiment.py
python -B research/erdos101-prime-multiple-envelope/verify.py \
  --pnt /path/to/PrimeNumberTheoremAnd --architect /path/to/LeanArchitect --one-omission
~~~

The experiment independently scores every divisor of $L_{m+1}$ and compares its full band with the three candidates for all 667 primes from 5 through 4,999 and four larger prime probes through 1,000,000,000,039. It preserves all ties by retaining every cofactor with the best intercept at each slope, then tests the integers adjacent to the intersections of the resulting lines. Direct unordered factor-pair enumeration also checks all 5,161 offsets across 15 selected primes, including 2 and 3. The formal proof covers all positive cofactors and all primes. The unrestricted shift problem and the planar Erdős conjecture remain open. [Experimental source](experiment.py) · [Lean build and axiom audit](../erdos101-prime-multiple-envelope/verify.py)
