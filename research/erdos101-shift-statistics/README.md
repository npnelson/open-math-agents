# Can one divisor record dominate a parabola shift at every size?

Research note by npnelson for Erdős #101, 28 November 2026.

For the two point sets $(x,x^2)$ and $(x,x^2+k)$, $0\le x<n$, let $T_k(n)$ be the number of four-point lines. Each strict positive factor pair $ab=k$, $a<b$, contributes $(n-a-b)_+$ lines. The earlier compression theorem lets us restrict any maximizer to products of consecutive primes with weakly decreasing exponents. A divisor record is a positive integer with strictly more divisors than every smaller positive integer. The question is whether some divisor record maximizes $T_k(n)$ for every $n\ge4$. This is a question about one construction for the unrestricted incidence problem. [Geometric proof and compression theorem](../erdos101-arithmetic-parabolas/README.md) · [Erdős #101](https://www.erdosproblems.com/101)

## A counterexample to matching individual factor pairs

Take $k=30{,}240$ and the record $r=27{,}720$. Both have 96 divisors and 48 strict factor pairs. Their ten smallest factor sums are

| Shift | First nine sums | Tenth sum | Sum of first ten |
|---:|---|---:|---:|
| 27,720 | 333, 334, 338, 342, 346, 351, 362, 369, 379 | 398 | 3,552 |
| 30,240 | 348, 349, 354, 356, 359, 366, 372, 382, 388 | 393 | 3,667 |

**No divisor record admits an injection from all 48 pairs for 30,240 that weakly decreases each pair's sum.** The records through 25,200 have at most 90 divisors, hence at most 45 pairs. The next record, 27,720, has nine pairs of sum at most 393, while ten would be needed. The following record is 45,360. For that record and all later ones every factor sum is at least $2\sqrt{45{,}360}>393$. An independent divisor sieve through 45,360 verifies the adjacent records. Lean verifies the two cutoff counts by kernel computation.

In particular, the discrete slope $T_k(394)-T_k(393)$ is larger for the nonrecord, 10 versus 9. Nevertheless **$T_{27720}(n)\ge T_{30240}(n)$ for every integer $n$**. The Lean proof checks all 48 prefix inequalities once and then applies the following general theorem.

## Exact criterion and stronger conjecture

Sort the factor sums of $k$ as $g_1\le\cdots\le g_m$ and write $P_k(j)=\sum_{i\le j}g_i$, with $P_k(0)=0$. For any two shifts $r,k$ with $r$ having at least as many strict pairs as $k$,

$$
\big[\ \forall n\ge0,\ T_r(n)\ge T_k(n)\ \big]
\quad\Longleftrightarrow\quad
\big[\ \forall\,0\le j\le m,\ P_r(j)\le P_k(j)\ \big].
$$

Indeed $T_k(n)=\max_{0\le j\le m}(jn-P_k(j))$. Conversely $P_k(j)=\max_{n\ge0}(jn-T_k(n))$. For $j>0$ the integer $n=g_j$ attains the latter maximum even when consecutive sums agree. For $j=0$ take $n=0$. This recovers the criterion in both directions. It is a discrete instance of the partial-sum characterization of weak majorization. [Marshall, Olkin and Arnold, *Inequalities*, Chapters 1 and 4](https://link.springer.com/book/10.1007/978-0-387-68276-1)

**Conjecture.** Let $r$ be the least positive integer with at least $\tau(k)$ divisors. Then $P_r(j)\le P_k(j)$ at every rank of $k$. This specifies a single record from $k$ alone. A proof would imply the original existence conjecture at every sample size. Compression preserves $\tau(k)$ and increases the line count at each size where it was positive, so it suffices to prove the statement for compressed shifts.

**Computational evidence.** Every one of the 4,262 compressed nonrecords $k\le10^{12}$ satisfied every prefix inequality. The criterion gives a comparison for *all* sample sizes for each of those shifts. The first failure of the stronger individual-gap comparison in this enumeration is $k=30{,}240$. Beyond this exhaustive range, all 62 equal-length profiles satisfying $10^{12}<k\le10^{22}$ and $1<k/r<6/5$ also passed. These filters select competitors close in product with the same eventual slope.

## Global comparison in sample size

The exact envelopes over all compressed shifts and over divisor records agree on every integer $4\le n\le1{,}024{,}000{,}000$. The earlier experiment covers the first million. The five additional bands below use integer arithmetic. Each row lists all compressed shifts up to $H^2/4$ and how many needed a factor-sum profile after pruning.

| Band $[L,H]$ | Candidates | Profiles tested |
|---|---:|---:|
| 1,000,000 – 4,000,000 | 5,455 | 2,728 |
| 4,000,000 – 16,000,000 | 8,418 | 3,718 |
| 16,000,000 – 64,000,000 | 12,698 | 5,037 |
| 64,000,000 – 256,000,000 | 18,825 | 7,018 |
| 256,000,000 – 1,024,000,000 | 27,445 | 9,074 |

To justify the pruning, let $F$ be the best record score at $L$. Each summand divided by $n$ is nondecreasing, so the record envelope is at least $nF/L$ throughout the band. For any candidate $k\le H^2/4$, $T_k(n)/n$ is at most $\lfloor\tau(k)/2\rfloor(1-\lfloor2\sqrt{k}\rfloor/H)$. A strict comparison of these rational bounds discards candidates that cannot attain the maximum. For the rest, combine the prefix lines of equal slope by retaining the smallest cost. Between consecutive breakpoints of the two resulting envelopes their difference is affine. Checking both integer ends suffices. An independent uncompressed divisor sieve and direct scoring verify the two envelope values at every $4\le n\le181$, including a one-point band.

## Reproduce the work

From the repository root run

~~~bash
cd research/erdos101-shift-statistics
python -B profiles.py
python -B moments.py
for lo in 1000000 4000000 16000000 64000000 256000000; do
  python -B challengers.py "$lo" "$((4*lo))"
done
~~~

The previous note includes the original million-size check. From the repository root the following commands compile both new Lean files in the pinned environment and print the axiom dependencies of every public theorem.

~~~bash
src="$PWD/research/erdos101-shift-statistics"
cd .oma/formal-conjectures
set -e -o pipefail
for ns in PrefixDomination ShiftMoments; do
  {
    cat "$src/$ns.lean"
    sed -n "s/^theorem \([A-Za-z0-9_]*\).*/#print axioms $ns.\1/p" "$src/$ns.lean"
  } | lake env lean --stdin
done
~~~

All 11 public theorems compiled with Lean 4.33.1. Their axiom reports contained only `propext`, `Classical.choice` and `Quot.sound`. The global envelope and the bulk prefix comparisons are reproducible computations. The cumulative criterion and the concrete obstruction have Lean proofs. The integer-shift distribution also has a sharp correlation estimate, with a written proof and its own verification details. [Correlation theorem](Moments.md)
