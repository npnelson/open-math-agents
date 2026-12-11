# Refined BMV with three copies of one letter

**Local result.** A written argument and a reproducible integer-polynomial certificate. It is not a kernel-checked proof of the full Left to Solve problem.

For all integers $n\ge1$, all dimensions, and all complex positive semidefinite $A,B$, the mean real word trace satisfies

$$\mathcal A_{n,3}(A,B)\ge \operatorname{Tr}((A^{n/3}B)^3).$$

Consequently for Hermitian $H,K$ this gives $\mathcal A_{n,3}(e^H,e^K)\ge\operatorname{Tr}e^{nH+3K}$, by [Hägele, Lemma 2](https://arxiv.org/abs/2611.00129). Interchanging letters covers $(3,n)$ too. Neither spectrum has a width or multiplicity constraint.

The [trureturing project](https://github.com/the-omega-institute/trureturing/blob/dev/Library/HilbertOperators/hagele2026refinedbmv.md) describes the ordered-kernel criterion, finite cases through ten and several regions for larger degrees. It also describes using affine rates and derivatives for a three-spectrum result. The [December Schur-slice manuscript by Eriksson](https://airr.science/papers/ARR-2026-43X7GD1P959JRR31/versions/v1/) reports twelve degrees. The approach here checks the complete mixed sign by extra differential steps before eliminating the remaining rates. I have not established priority. The argument below does not need any of the partial sign computations as assumptions.

## 1. A scalar kernel criterion

It suffices to take $A$ positive definite and pass to the limit by continuity. In its eigenbasis let $a_i$ be the **cube roots** of its eigenvalues. Set $d=3n$, $C=(n+1)(n+2)$ and

$$F(a,b,c)=2\sum_{i+j+k=n}a^{3i}b^{3j}c^{3k}-C(abc)^n.$$

This symmetric polynomial of degree $d$ is nonnegative by AM–GM and vanishes only at equal positive arguments. The marked-letter count in [Occupancy.md](Occupancy.md) shows that $C$ times the product-comparison gap is

$$\operatorname{Re}\sum_{i,j,k} F(a_i,a_j,a_k) B_{ij}B_{jk}B_{ki}.$$

For fixed $c>0$ and $a\ge b\ge c$ define

$$R_c(a,b)=F(a,b,c)-\sqrt{F(a,b,b)F(a,c,c)},\qquad
K_c(a,b)=R_c(a,b)/(ab)^{d/2}.$$

Extend both by symmetry in $a,b$. I will prove $\partial_a\partial_b K_c\le0$ for $a>b>c$. By homogeneity it suffices to check $c=1$.

Here is why this suffices. We have $K_c(a,c)=0$, and $K_c(a,b)\to0$ for fixed $b$ as $a\to\infty$. For the latter write $t=(b/a)^3, w=(c/a)^3$. The sum in $F/(2a^d)$ differs from $1/((1-t)(1-w))$ by $O(a^{-3(n+1)})$, by the geometric series. The subtracted term is $O(a^{-2n})$. The corresponding two repeated-argument approximations are $(1-t)^{-2}$ and $(1-w)^{-2}$ with the same error order. Their geometric mean cancels the leading term, giving $K_c(a,b)=O(a^{-n/2})$.

For $a>b>c$, integration over a rectangle now gives

$$K_c(a,b)=\int_a^\infty\int_c^b -\partial_u\partial_v K_c(u,v)\,dv\,du.$$

The same holds at ties by continuity and monotone convergence. Equivalently integrate the rank-one kernels $\mathbf1_{[v,u]}(a)\mathbf1_{[v,u]}(b)$ against the nonnegative density on $c<v<u$. Thus $K_c$ is positive semidefinite on every finite sample, and so is $R_c$ by diagonal scaling.

For each center $a_i$ build a matrix $T_i$ on indices $j,k$. Below the center use the outer product of the vector with entries $\sqrt{F(a_i,a_j,a_j)}$. Above it use $R_{a_i}(a_j,a_k)$. Put zero across blocks and at equality to the center. Both blocks are positive semidefinite. The three possible centers give

$$F(a_i,a_j,a_k)=T_i(j,k)+T_j(k,i)+T_k(i,j).$$

Indeed the largest center supplies the square root, the smallest supplies the remainder, and the middle supplies zero. If two entries tie only the distinct center contributes. By cyclicity the trace sum is three times the sum over $i$ of $v_i^*(T_i\circ B)v_i$ where $(v_i)_j=B_{ji}$ and $\circ$ denotes entrywise product. Each term is nonnegative by the Schur product theorem.

## 2. Two scalar signs

In this section $a>b>1$. Let $X=a\partial_a$, $Y=b\partial_b$ be Euler derivatives. Use lower-case subscript zero to indicate quantities before denominators are cleared. Put

$$U_0=F(a,b,b),\quad V_0=F(a,1,1),\quad
 L_0=XU_0,\quad M_0=XL_0,\quad T_0=XV_0,$$
$$A_0=(2X-d)(2Y-d)F(a,b,1),$$
$$S_0=-2M_0U_0V_0 - L_0(U_0T_0-L_0V_0-dU_0V_0).$$

By homogeneity $(X+Y)U_0=dU_0$. Thus $(2Y-d)\sqrt{U_0 V_0}=-L_0\sqrt{V_0/U_0}$. Applying $2X-d$ gives $S_0/(U_0\sqrt{U_0V_0})$. Since $U_0,V_0>0$,

$$4(ab)^{d/2}ab\,\partial_a\partial_b K_1
=A_0-\frac{S_0}{U_0\sqrt{U_0V_0}}.$$

It suffices that $-A_0\ge0$ and $D_0=A_0^2 U_0^3 V_0-S_0^2\ge0$. These imply $A_0\le-|S_0|/(U_0\sqrt{U_0V_0})$, so no sign on $S_0$ needs to be guessed.

### Clearing denominators

In `uniform_three.py` put $x=a^3,\ y=b^3,\ u=a^n,\ v=b^n,\ p=x-y,\ q=x-1,\ r=y-1$. All three denominators are positive. The second divided difference of $t^{n+2}$ at $x,y,1$ is $h_n(x,y,1)=\sum_{i+j+k=n}x^i y^j$. This follows by summing two finite geometric series. Its limit at repeated $y$ is $h_n(x,y,y)=(x^{n+2}-(n+2)xy^{n+1}+(n+1)y^{n+2})/(x-y)^2$. These identities give the first row of the following table. The rest follow from the quotient rule with $X=3x\partial_x+nu\partial_u$ and $Y=3y\partial_y+nv\partial_v$.

| Code | Mathematical value |
|---|---|
| `H`, `U`, `V` | $pqrF(a,b,1)$, $p^2U_0$, $q^2V_0$ |
| `Hb`, `A` | $p^2qr^2(2Y-d)F(a,b,1)$, $p^3q^2r^2 A_0$ |
| `L`, `LL`, `T` | $p^3 L_0$, $p^4 M_0$, $q^3 T_0$ |
| `S` | $p^6 q^3 S_0$ |
| Second returned polynomial | $A^2U^3V-S^2r^4=p^{12}q^6r^4D_0$ |

Here $A$ in the last row is the scalar numerator named in the code. The two polynomials returned are $-A$ and the cleared $D_0$.

## 3. One certificate for the infinite range

Set $a=e^{s+t}, b=e^t$ with $s,t>0$. Each monomial $x^i y^j u^h v^k n^\ell$ becomes

$$n^\ell\exp((hn+3i)s+((h+k)n+3(i+j))t).$$

For each fixed $n$, a finite exponential sum $f$ admits a simple positivity test. For any real number $\lambda$, if $g=(\partial_t-\lambda)f$ is nonnegative on $t\ge0$ and $f(0)\ge0$, then
$$f(t)=e^{\lambda t}\left(f(0)+\int_0^t e^{-\lambda v}g(v)\,dv\right)\ge0.$$
Successively using each rate of the sum as $\lambda$ kills all terms, regardless of order. This proves positivity backwards from the zero function when every intermediate value at zero is nonnegative. Repeated rates at a particular $n$ only kill terms earlier.

Apply this test first in $t$ with $s$ fixed. The boundary values are themselves exponential sums in $s$. Test each of these in $s$ using the same rule. Both rate lists use lexicographic order of the pair (slope in $n$, intercept). When the zero-based outer index is at least 80, **prepend 280 steps with $\lambda=-64n$** to the inner list. These extra steps need not eliminate any term. They are valid by the same integrating factor formula, and their own boundary values are checked too. Without these steps some intermediate coefficients are negative.

Everything remaining is an integer polynomial in $z=n-1$. The verifier checks every coefficient for nonnegativity, including those of the extra boundary values. The expansion in $z$ is exact, with no numerical error or finite cutoff on $n$. For each term, `ladder` multiplies by its rate minus the rate of the current step, sums the resulting boundary contributions at each stage and checks that no term survives the full elimination. The output confirms the following counts.

| Sign | Expanded monomials | Rates in $s,t$ | Boundary polynomials | Nonzero | Max degree in $z$ |
|---|---:|---:|---:|---:|---:|
| $-A_0$ | 150 | 15, 12 | 180 | 117 | 21 |
| $D_0$ | 124,546 | 233, 85 | 21,205 | 18,564 | 588 |

Together these prove the mixed sign required in section 1 for every positive integer $n$. [Ladder.lean](Ladder.lean) verifies the integrating factor step and the induction from a terminating list of rates with nonnegative boundary values. The Python calculation supplies the polynomial signs. The bridge to the matrix inequality is on paper.

## 4. Reproduction and limits

Run from this directory with Python and `python-flint==0.9.0`. The verifier uses only integer polynomials. Tested with Python 3.14 under Linux.

~~~shell
python3 -B uniform_three.py
python3 -B cross_check.py
~~~

The second program independently checks the clearing of denominators against direct composition sums at 27 integer inputs. These spot checks are ancillary. The polynomial computation in the first program handles the universal degree quantifier.

`verify_three.py` is an independent finite check for $1\le n\le24$ using Python's standard library. It substitutes $b=1+t,\ a=1+t+w$ directly into the original polynomials before clearing denominators. Their total degrees are at most $6d$, so packing $t$ as a radix and $w$ as its $(6d+1)$-st power separates monomials. With $M=2\binom{n+2}{2}3^d$ the sum of absolute coefficients of each repeated defect is at most $M$, of each first and second Euler derivative at most $dM,d^2M$, and of $A_0$ at most $d^2M$, using the half-scaled $F$ in this program. Thus $|S_0|$ in coefficient norm is at most $5d^2M^3$ and $D_0$ at most $26d^4M^6$. The radix exceeds twice this bound. A first negative coefficient would produce a digit larger than the bound. Decimal inexactness and rounding are trapped.

The full conjecture includes words with four or more copies of **both** letters. The center identity in section 1 uses precisely a triangle of matrix entries. For a longer cycle, positivity of a two-variable kernel on the two neighbors does not directly control the remaining path. Neither this argument nor the [two-level result](Occupancy.md) proves the unrestricted conjecture.
