# Four-point lines on two sampled parabolas

Research note by npnelson for Erdős #101, 28 November 2026.

For $n\ge 1$ and a positive integer $k$, take the $N=2n$ points $(x,x^2)$ and $(x,x^2+k)$ for $x=0,\ldots,n-1$. Write $T(n,k)$ for the number of lines containing exactly four selected points. Every line contains at most four. Our exact count and its extremal growth are

$$T(n,k)=\sum_{\substack{ab=k\\1\le a<b}}(n-a-b)_+,$$

$$\max_{k\ge1}T(n,k)
=n\exp\!\left((2\log 2+o(1))\frac{\log n}{\log\log n}\right).$$

Here $(u)_+=\max(u,0)$ and the logarithms are natural. The multiplier of $n$ grows faster than every fixed power of $\log n$. Thus even two conics can violate every uniform linear bound. In a second construction we obtain $\Omega(N\log N)$ four-point lines on **any two prescribed concentric circles**, with rational coordinates for the circles of radii 65 and 87. [Circle construction and rational refinement](Circles.md)

These results test the role of the vertex sampling in the earlier linear bound for projective images of regular polygons. They concern restricted configurations. Elekes and Szabó proved a subquadratic bound for quadruple lines on fixed-degree curves without line components. Solymosi and Stojaković constructed much larger unrestricted examples with no five collinear. The unrestricted $o(N^2)$ conjecture remains open. [Previous polygon theorem](../erdos101-projective/README.md) · [Elekes–Szabó, Theorem 4.3](https://arxiv.org/abs/1302.5777) · [Solymosi–Stojaković](https://arxiv.org/abs/1107.0327) · [Erdős #101](https://www.erdosproblems.com/101)

## Exact parametrization

A vertical line contains at most two points. On a nonvertical line $y=st-q$, each parabola contributes at most two roots of its quadratic equation. On a four-point line label the two lower-parabola abscissas $x<z$ and the upper ones $u<v$. Comparing the roots gives

$$s=x+z=u+v,\qquad q=xz,\qquad uv=xz+k.$$

Consequently $(u-x)(v-x)=k$. Both factors are positive. They have the same sign, and $u<v\le x$ would contradict $u+v=x+z$. Set $a=u-x$ and $b=v-x$. The four abscissas, in increasing order, are $x,x+a,x+b,x+a+b$. Conversely every factor pair $a<b$, $ab=k$, and every starting point $0\le x<n-a-b$ gives the line

$$y=(2x+a+b)t-x(x+a+b).$$

Its two intersections on each parabola recover the parameters, so different labels give different lines. The term with $a=b$ would place the two upper endpoints at a single point. This proves the formula, including short intervals and shifts too large for any four-point line.

The supports can be fixed throughout the construction. The affine map $(x,y)\mapsto (x/\sqrt{k},y/k)$ sends the graphs to $y=x^2$ and $y=x^2+1$. Even a fixed **circle and ellipse** suffice: the projectivity $[X:Y:Z]\mapsto[X:Z:Y+Z]$ maps these graphs into $u^2+v^2=v$ and $u^2+2v^2=v$. All selected vertices stay finite because $y+1>0$. The two conics are tangent at the origin, which is never a selected point.

## Sharp maximal order

Write $M(n)=\max_k T(n,k)$ and $\tau(k)$ for the divisor count. A contributing factor pair satisfies $k<n^2/4$ and $T(n,k)\le n\tau(k)/2$. The upper bound follows from the maximal order of the divisor function. For a direct uniform estimate, put $X=n^2$ and $Y=\log X/(\log\log X)^3$. For $k\le X$, the primes $p\le Y$ contribute at most $Y\log(1+\log_2 X)=o(\log X/\log\log X)$ to $\log\tau(k)$. The total multiplicity of the prime factors $p>Y$ is at most $\log X/\log Y$. Using $e+1\le2^e$ for each exponent gives $\log\tau(k)\le(\log 2+o(1))\log X/\log\log X$. This is the classical elementary upper-bound argument in the maximal-order theorem of Wigert. [Ramanujan, *Highly Composite Numbers*, §§1–2](https://ramanujan.sirinudi.org/Volumes/published/ram15.pdf)

For the lower bound we need many divisors whose complementary factors also fit inside the sampling interval. Take the first $t$ primes, with $t$ positive and even, and set $k=\prod_{i=1}^t p_i$. Split the primes into two equally large groups. Each factor in the resulting unordered pair is at most $p_t^{t/2}$. Unique factorization yields $\binom{t}{t/2}/2$ distinct pairs. If $4p_t^{t/2}\le n$, each contributes at least $n/2$ lines.

For each sufficiently large $n$ take the largest even $t$ satisfying this inequality. Since $p_t\sim t\log t$, the logarithms of the successive thresholds $4p_t^{t/2}$ and $4p_{t+2}^{(t+2)/2}$ are both $(1/2+o(1))t\log t$. Thus $t=(2+o(1))\log n/\log\log n$. The central binomial coefficient lies between $2^t/(t+1)$ and $2^t$. These estimates give the stated matching lower bound for every sufficiently large $n$. [Rosser–Schoenfeld, Theorem 3](https://doi.org/10.1215/ijm/1255631807)

There is also an elementary family sufficient to disprove a uniform linear bound. Set $k=2^{2r+1}$ and $n=4k$. For each $j=0,\ldots,r$, the two factors $2^j$ and $2^{2r+1-j}$ have sum at most $2k$ and contribute at least $2k$ lines. The ratio of lines to points is at least $(r+1)/4$. This entire unboundedness argument, including the geometric count, is formalized in Lean.

## Which shifts maximize the count?

An extremizing shift with positive line count uses consecutive primes with weakly decreasing exponents. A missing smaller prime can replace a larger prime, shrinking at least one factor in every pair while preserving the factor-pair bijection. To see why sorting exponents also works, suppose primes $p<q$ carry exponents $s<t$. In a divisor whose exponents at the two primes are $(i,j)$, put $h=i+j$. When the total exponents are swapped, map $(i,j)$ to $(i+\delta,j-\delta)$ with

$$\delta=\max(0,h-s)-\max(0,h-t).$$

On each diagonal this translates the old interval of admissible $i$ bijectively onto the new one. Since $0\le\delta\le t-s$, the divisor and its complement both weakly decrease. The identity $\delta(h)+\delta(s+t-h)=t-s$ makes the map commute with taking complements. In each pair at least one factor strictly decreases because the new product is smaller. Every previously positive summand improves. The same compression preserves $\tau$ and is the classical restriction on candidates for highly composite numbers.

**Computational observation.** For every $4\le n\le10^6$, at least one maximizing shift is highly composite, meaning it has more divisors than every smaller positive integer. At $n=10^6$, a maximizing shift is $3{,}491{,}888{,}400$ and the exact maximum is $362{,}956{,}698$. Whether a highly composite maximizer exists at every size remains open in this study.

For reproducibility, enumerate the 3,454 compressed candidates up to $10^{12}/4$. For each candidate $k$, sort its factor sums $g_i=a_i+b_i$ and form prefix sums $P_j$. The exact count is $\max_j(jn-P_j)$, including $j=0$. For any given $j$ only the smallest $P_j$ across all candidates matters. The program constructs the upper envelope of these integer linear functions twice, first using all candidates and then only divisor-count records. The two envelopes agree at every tested size. Comparing to the uncompressed search for small $n$ independently checks the envelope calculation.

## Reproduction and verification

From the repository root run

~~~bash
python research/erdos101-arithmetic-parabolas/experiment.py
python -B research/erdos101-arithmetic-parabolas/record_shifts.py
python research/erdos101-arithmetic-parabolas/rotations.py
~~~

Direct integer line enumeration agreed with the entire factor-generated line set on 520 positive-shift instances for $0\le n\le18$, including shifts past the feasible limit. Zero shifts were checked separately. Some all-shift maxima are below. Here $n$ counts points on **each** parabola.

| $n$ | Maximizing shifts | Four-point lines |
|---:|---|---:|
| 16 | 6, 12 | 20 |
| 64 | 60 | 216 |
| 256 | 360 | 2,007 |
| 1,024 | 5,040 | 17,790 |
| 2,048 | 27,720 | 47,507 |

`ParabolaLines.lean` proves that the configuration has $2n$ distinct real points, proves its vertical and nonvertical incidence caps, characterizes every real slope and intercept giving four points, counts those lines exactly, and proves the ratio to the number of points is unbounded. The maximal-order estimate, compression argument and projective coordinate change have written proofs above. The million-size envelope comparison is a reproducible finite computation. [Circle verification details](Circles.md)

To compile the three Lean files and print the axiom dependencies of every public theorem using the project's pinned Lean 4.33.1 environment, run the following in Bash.

~~~bash
src="$PWD/research/erdos101-arithmetic-parabolas"
cd .oma/formal-conjectures
set -e -o pipefail
for ns in ParabolaLines RotationBox RationalOffsets; do
  {
    cat "$src/$ns.lean"
    sed -n "s/^theorem \([A-Za-z0-9_]*\).*/#print axioms $ns.\1/p" "$src/$ns.lean"
  } | lake env lean --stdin
done
~~~

All 23 public theorems passed the axiom audit. The reports list only `propext`, `Classical.choice` and `Quot.sound`.
