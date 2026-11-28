# How four-point-line counts correlate across parabola shifts

For the two sampled parabolas, write $T_k=\sum_{ab=k,\,1\le a<b}(n-a-b)_+$ and take $T_k=0$ for $k\le0$. The offset correlation

$$C_h(n)=\sum_{k\in\mathbb Z}T_kT_{k+h}$$

counts ordered pairs of four-point lines, the first in the configuration with shift $k$ and the second in the one with shift $k+h$. The two lines may differ. These correlations describe how the entire sequence changes on translation. They do not identify which individual shift maximizes it. [Geometry and exact count](../erdos101-arithmetic-parabolas/README.md)

## Theorem

For natural logarithms and $n\to\infty$,

$$
C_0(n)=\frac{4\log 2-1}{4\pi^2}\,n^4\log n+O(n^4).
$$

For $h\ne0$ put $\sigma_{-1}(h)=\sum_{d\mid |h|}1/d$. Uniformly over all nonzero integers $h$ we have $C_h(n)\ll n^4\sigma_{-1}(h)$. Uniformly for $1\le |h|\le n^2/256$ the matching lower bound holds as well. In particular

$$
\max_{h\ne0}\frac{C_h(n)}{C_0(n)}
\asymp \frac{\log\log n}{\log n}.
$$

Thus even the nonzero offset with the greatest overlap accounts for a vanishing fraction of the zero-offset correlation. All constants in the order comparison are absolute.

Equal-product counts and fixed-determinant correlations have a substantial literature. Ayyad, Cochrane and Zheng studied equal products in boxes. Duke, Friedlander and Iwaniec studied weighted determinant equations. Recent box estimates already exhibit the factor $\sigma_{-1}(h)$. Here the triangle weight and strict factor ordering come from counting distinct points on the two parabolas. We derive the coefficient and both uniform bounds for those weights. [Ayyad–Cochrane–Zheng](https://doi.org/10.1006/jnth.1996.0105) · [Duke–Friedlander–Iwaniec](https://www.math.ucla.edu/~wdduke/preprints/quadraticdiv.pdf) · [Counting integer matrices with a given determinant](https://arxiv.org/abs/2509.20259)

## Equal shifts

Write $w(a,b)=(n-a-b)_+$ for positive $a,b$ and $S_k=\sum_{ab=k}w(a,b)$ for the ordered count. Expanding $\sum_k S_k^2$ leads to $ab=cd$. Set $g=\gcd(a,c)$, $a=gu$ and $c=gv$. Coprimality forces $b=sv$ and $d=su$ for a unique positive $s$. Hence the squared ordered count sums

$$w(gu,sv)w(gv,su)$$

over all coprime positive $u,v$ and all positive $g,s$. The single primitive diagonal $u=v=1$ contributes $O(n^4)$.

For $U=\max(u,v)<n$ and $t=\min(u,v)/U$, use mesh $\delta=U/n$ in the $(g,s)$ sum. After extracting $n^2$, its summand is the function

$$f_t(x,y)=(1-x-ty)_+(1-tx-y)_+$$

at the lattice point $(g\delta,s\delta)$. It is bounded by 1, coordinatewise decreasing on the positive quadrant, and supported in the unit square there. The lower and upper rectangular sums for its integral differ by $O(\delta)$, uniformly in $t$. Indeed, shifting all positive lattice indices down by one in both coordinates leaves only the two boundary rows after cancellation, each with at most $1+1/\delta$ nonzero terms. Writing $I(t)=\int f_t$, the contribution of each primitive pair is therefore

$$\frac{n^4}{U^2}I(t)+O(n^3/U).$$

There are at most $2U$ pairs for each $U$, so the total error is $O(n^4)$. For $U\ge n$ the discrete summands vanish.

To evaluate $I(t)$, split the square along $x=y$. On the half $x\ge y$ write $x=y+r$, $z=1-(1+t)y$ and integrate over $0\le r\le z$. The inner integral of $(z-r)(z-tr)$ is $z^3(3-t)/6$. Integrating in $y$ up to $1/(1+t)$ and doubling gives

$$I(t)=\frac{3-t}{12(1+t)},\qquad A=\int_0^1I(t)\,dt=\frac{4\log 2-1}{12}.$$

For $U\ge2$, summing over the other coordinate counts each orientation once. Möbius inversion and monotonicity of $I$ give

$$\sum_{\substack{v\le U\\(v,U)=1}} I(v/U)=\varphi(U)A+O(\tau(U)).$$

Indeed, for each $d\mid U$ the ordinary right-endpoint sum on the grid of $U/d$ points is $(U/d)A+O(1)$. The errors are summable against $U^{-2}$ since $\sum\tau(U)/U^2=\zeta(2)^2$. Using $\varphi(U)/U=\sum_{d\mid U}\mu(d)/d$ and the harmonic sum yields $\sum_{U<n}\varphi(U)/U^2=\log(n)/\zeta(2)+O(1)$. The error follows from convergence of $\sum_{d\ge1}(1+\log d)/d^2$. The ordered coefficient is consequently $2A/\zeta(2)$.

Finally $2T_k=S_k-D_k$, where $D_{a^2}=(n-2a)_+$ and $D_k=0$ off the squares. For $a<n/2$, $S_{a^2}\le n\tau(a^2)\le2na$ and $D_{a^2}\le n$. Summing the correction from $2S_kD_k-D_k^2$ costs $O(n^4)$. Division by four and $\zeta(2)=\pi^2/6$ give the claimed coefficient.

## Different shifts

By symmetry take $h>0$. Each term in $C_h$ comes from $cd-ab=h$ with $a<b,\ c<d$ and has weight at most $n^2$. All four factors of a positive-weight term lie in $[1,n]$. Set $g=\gcd(a,c)$, so $g\mid h$, and write $a=gu$, $c=gv$ as before. With fixed $u,v$ the equation is $vd-ub=h/g$. Any two solutions $(b,d)$ differ by an integer multiple of $(v,u)$. For $t=\max(u,v)$ there are at most $1+n/t$ solutions in the box and at most $2t$ choices of $(u,v)$. Summing up to $t\le n/g$ gives $O(n^2/g)$ solutions per $g$. Multiplying by $n^2$ and summing over divisors gives the uniform upper bound.

For the lower bound suppose $h\le n^2/256$ and $g\mid h$, $g\le\sqrt n$. Choose coprime integers $u,v$ in $[n/(16g),n/(12g)]$. There are $\gg(n/g)^2$ such pairs uniformly for large $n$. In a scaled interval $[X/16,X/12]$, Möbius inversion of the squared count of multiples gives $X^2/(48^2\zeta(2))+O(X\log(2X))$, and here $X\ge\sqrt n$.

Set $a=gu$, $c=gv$. Choose $n/4<b\le n/3$ in the residue class $ub\equiv-h/g\pmod v$, then set $d=(ab+h)/c$. This gives at least $g$ choices for $b$ because the interval has length $n/12\ge gv$. For each choice

$$
\frac{3n}{16}<d\le\frac{4n}{9}+\frac{n}{16}.
$$

Thus $a<b$, $c<d$ and both weights exceed $n/3$. Each constructed tuple recovers $g,u,v,b$, so the tuples contribute without duplication. Their weight for a given $g$ is $\gg n^4/g$. The omitted divisor tail is at most $\tau(h)/\sqrt n=O(n^{-1/4})$ by the elementary divisor bound $\tau(h)\ll h^{1/8}$. For completeness, $e+1\le 2^e\le p^{e/8}$ for $p\ge256$, and for each of the finitely many smaller primes $(e+1)/p^{e/8}$ has a finite supremum. Since $\sigma_{-1}(h)\ge1$, the retained divisors give the claimed lower bound uniformly.

To maximize over $h$, shifts with $|h|>n^2/4$ have zero correlation. Grönwall's upper bound gives $\sigma_{-1}(h)\ll\log\log(3+|h|)$. For the other direction take $m=\lfloor\sqrt{\log n}\rfloor$ and $h=m!$. For large $n$ this lies below $n^2/256$, and every $1\le j\le m$ divides it. Thus $\sigma_{-1}(h)\ge\sum_{j\le m}1/j\gg\log\log n$. Combining with the equal-shift estimate proves the sharp ratio. [Grönwall's original paper](https://doi.org/10.1090/S0002-9947-1913-1500940-6)

## Experimental and formal checks

The first moment supplies an independent check on the normalization. For $n\ge1$,

$$2\sum_k T_k=\binom n3-\left\lfloor (n-1)^2/4\right\rfloor.$$

The ordered count equals the number of positive triples $a,b,j$ with $a+b+j\le n$, which is $\binom n3$. Removing $a=b$ subtracts $\sum_{a\ge1}(n-2a)_+$.

The script compares direct product counts against the determinant expansion at **every offset** for $1\le n\le34$ and independently enumerates the coprime ratios for the ordered second moment. At larger sizes it reports the first moment, six exact correlations and the dyadic change in $C_0(n)/n^4$ divided by $\log2$. The slope is a numerical diagnostic. The $O(n^4)$ remainder alone does not imply convergence of the dyadic slopes.

| $n$ | $C_0(n)$ | $C_1(n)$ | Dyadic slope |
|---:|---:|---:|---:|
| 256 | 706,491,440 | 182,468,724 | 0.045395976 |
| 512 | 13,463,016,810 | 2,993,722,584 | 0.045329222 |
| 1,024 | 249,858,885,252 | 48,563,814,154 | 0.045203463 |
| 2,048 | 4,547,663,264,338 | 782,898,443,576 | 0.045097775 |

The analytic coefficient is approximately $0.044900197$. Lean verifies the finite determinant expansion for arbitrary weights, the gcd divisibility condition, the primitive rectangle parametrization including uniqueness, and the three integral evaluations. The lattice-sum remainder, Möbius estimates, uniform nonzero-offset counting bounds and final asymptotic assembly have written proofs here. Formalizing those steps remains open. [Reproduction and axiom audit](README.md)
