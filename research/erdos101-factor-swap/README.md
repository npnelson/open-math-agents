# A sharp factor exchange for four-point lines

For the two sampled parabolas $(x,x^2)$ and $(x,x^2+k)$, $0\le x<n$, let $T_k(n)$ count the lines through four selected points. The strict positive factor pairs of $k$ give the exact count $T_k(n)=\sum_{ab=k,\,a<b}(n-a-b)_+$. An earlier experiment found that $27{,}720$ dominates $30{,}240$ for every $n$, although no divisor record can match its factor pairs individually with weakly smaller sums. The two shifts differ by a factor of $11/12$. [Geometric count](../erdos101-arithmetic-parabolas/README.md) · [Earlier obstruction and record conjecture](../erdos101-shift-statistics/README.md) · [Erdős #101](https://www.erdosproblems.com/101)

## The exchange theorem

Let $A\ge2,\ B\ge1$ be integers. The following statements are equivalent.

1. For **every** positive integer $m$ coprime to $66$ and every sample size $n$, the shift $k=2^A3^Bm$ satisfies $T_{11k/12}(n)\ge T_k(n)$.
2. $A\ge5$ and $B\ge3$.

If either threshold fails, **every sufficiently large prime** $p$ reverses the inequality at $m=p,\ n=11p$. The proof gives a finite lower bound on such primes below.

**Consequence for the maximizer search.** Any multiple of $864$ indivisible by $11$ can be replaced by the strictly smaller shift $11k/12$ at every sample size. Such a shift can never be the *smallest* maximizer. Ties can occur. The result includes the earlier pair on taking $m=35$. It also removes infinitely many candidates with consecutive prime factors and decreasing exponents, such as $2^A3^3$ for $A\ge5$. Whether some highly composite shift always attains the overall maximum remains open.

## Why two pairs can succeed together

The smallest exponent rectangle compares $k=864$ with $r=792$. Retain both orientations $(d,k/d)$ for each divisor $d$. A further coprime multiplier scales these two coordinates by positive weights $u,v$. A replacement must work even when these weights differ.

Sixteen of the 24 ordered pairs can be matched individually to coordinatewise smaller pairs. The remaining eight can be matched in four groups. For $s=2,3,4,6$, set $t=12/s$. The two source points are $(8s,9t),(9s,8t)$, and the two replacement points are $(6s,11t),(11s,6t)$. Both coordinates satisfy $6+11=8+9$. The first source point is the average of the replacement points with weights $3/5,2/5$. The second uses weights $2/5,3/5$. Since $(x,y)\mapsto(n-ux-vy)_+$ is convex, summing the two inequalities gives the desired comparison for all $u,v,n$. This is the two-point averaging principle used in majorization. [Marshall, Olkin and Arnold, *Inequalities*](https://link.springer.com/book/10.1007/978-0-387-68276-1)

## From 24 rectangles to all exponents

Write $w=A+1,\ h=B+1$. The source has one ordered point for each $0\le i<w,\ 0\le j<h$,

$$\big(2^i3^j,\ 2^{w-1-i}3^{h-1-j}\big).$$

The replacement has a rectangle of widths $w-2,h-1$ and a factor of $11$ in either coordinate. For $6\le w\le11,\ 4\le h\le7$, the file of exact certificates covers every source point once, using each replacement point at most once. A singleton rule checks both coordinates directly. A two-point rule checks both coordinates of each weighted average and verifies that the two rows use complementary weights. Coordinatewise monotonicity and convexity then prove the inequality for arbitrary weights and sample size. Unused replacement points have nonnegative contributions.

For a larger width $w=w_1+w_2$ with $w_i\ge6$, split the source into two consecutive strips. Pull the scale $2^{w_2}$ into the second coordinate of the first strip and $2^{w_1}$ into the first coordinate of the second. Inside the replacement, use the first $w_1-2$ columns and the last $w_2-2$ columns. Two intervening columns are free. The same two scales reproduce the smaller replacement comparisons exactly. Heights split in the same way with base $3$ and one free row. Repeatedly peeling off width 6 and height 4 reduces all rectangles to the stated 24. Arbitrary directional weights are essential to this step.

Coprime factorization now expands the multiplier $m$ into oriented divisor pairs, each supplying one choice of $u,v$. The replacement contains $11$ to precisely the first power, so it has no diagonal factor pair. Its ordered score is exactly twice its geometric count. The source ordered score is at least twice its geometric count, including when the source is a square. This proves the positive direction for the actual lines.

## Why the thresholds are necessary

Write $K=2^A3^B$, $R=11K/12$. For $b\ge1$ put

$$S_b(K)=\sum_{d\mid K}(b-d)_+,\qquad L(K)=\sum_{d\mid K}K/d.$$

If $p>K$ is prime, the unique factor carrying $p$ gives $T_{pK}(bp)=\sum_{d\mid K}(bp-pd-K/d)_+$. In particular

$$pS_b(K)-L(K)\le T_{pK}(bp)\le pS_b(K).$$

Every divisor of $R$ below 11 divides $K/12$, hence divides $K$. If $A<5$, the divisor $2^{A-1}\le8$ belongs to $K$ and is missing from $R$. If $B<3$, the divisor $3^B\le9$ plays the same role. Thus $S_{11}(K)\ge S_{11}(R)+1$. Every prime $p>\max(K,R,L(K),66)$ gives $T_{pK}(11p)>T_{pR}(11p)$. This argument also gives a general obstruction whenever two small-divisor sums differ.

Two boundary examples illustrate the difference between dominance at multiplier one and dominance for every coprime multiplier. In each row the smaller shift wins weakly for all $n$ at multiplier one, verified by the finite prefix criterion. After multiplication the larger shift wins at the displayed size. The counts come from summing the contributions of its strict factor pairs directly for each shift.

| Larger shift $K$ | Smaller shift $R$ | Multiplier $p$ | $n$ | $T_{pK}(n)$ | $T_{pR}(n)$ |
|---:|---:|---:|---:|---:|---:|
| 1,152 | 1,056 | 37 | 835 | 2,685 | 2,684 |
| 3,888 | 3,564 | 29 | 988 | 1,769 | 1,768 |

Even starting from a divisor record does not make common multiplication preserve an all-size comparison. The record $360$ dominates $420$ at every size by the prefix test. For every prime $p\ge211$ the difference $T_{420p}(8p)-T_{360p}(8p)$ equals $p-207>0$. To see this, index each unordered pair by the divisor $d$ for which its $p$-bearing factor is $pd$. The six shared divisors $d=1,\ldots,6$ contribute a total difference $-60\sum_{d=1}^6 1/d=-147$. The extra divisor $7$ contributes $p-60$, and $d\ge8$ contributes zero. This rules out an induction that multiplies an arbitrary successful single-record comparison by a common prime.

## Reproduction and verification

From this directory run the deterministic search and compare its emitted Lean source with the checked-in certificate. Python 3.10 or later suffices.

~~~bash
python -B experiment.py
python -B experiment.py --lean | diff -u Certificates.lean -
~~~

Across the 24 rectangles the search used **896 singleton rules and 113 two-point rules**, visiting 1,055 search nodes. The search limits its candidate pairs to a fixed neighborhood and stops after 20,000 nodes per rectangle. Soundness depends only on the returned certificate. A second algorithm checked all prefix ranks at **3,396 rational directions**, counting directions separately for each rectangle. On each interval between consecutive replacement ordering changes, the replacement prefix cost is affine and the source prefix cost is a minimum of affine functions. It suffices to check the two endpoints. Exchanging coordinates accounts for the other half of the directions. The script also performs direct checks on square shifts, split rectangles and both reversal examples.

Compile against the project's pinned Lean 4.33.1 environment. Run from the repository root in Bash.

~~~bash
set -e -o pipefail
src="$PWD/research/erdos101-factor-swap"
previous="$PWD/research/erdos101-arithmetic-parabolas"
out="$PWD/.oma/factor-swap-lean"
mkdir -p "$out"
cd .oma/formal-conjectures
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --root="$previous" -o "$out/ParabolaLines.olean" "$previous/ParabolaLines.lean"
for module in FactorSwap Certificates ParabolaExchange Sharpness; do
  lake env lean --root="$src" -o "$out/$module.olean" "$src/$module.lean"
done
{
  echo "import Sharpness"
  for module in FactorSwap Certificates ParabolaExchange Sharpness; do
    sed -n 's/^\(@\[simp\] \)\?theorem \([A-Za-z0-9_]*\).*/#print axioms FactorSwap.\2/p' "$src/$module.lean"
  done
} | lake env lean --stdin
~~~

All 18 public declarations passed a fresh build and axiom audit, with only `propext`, `Classical.choice` and `Quot.sound` in the reports. The final equivalence is `FactorSwap.exchange_iff`. Its exponents $a=A-2,\ b=B-1$ describe the common factor $K/12$. The Lean statement compares the cardinalities of `ParabolaLines.fourLines` on both sides. The exclusion in terms of divisibility of the original shift is `FactorSwap.smaller_dominating_shift`. The generic prime-multiplier result and the arbitrarily large boundary reversals are also formalized. [Certificate checker and rectangle extension](FactorSwap.lean) · [Finite certificates](Certificates.lean) · [Geometric count comparison](ParabolaExchange.lean) · [Sharp converse](Sharpness.lean)
