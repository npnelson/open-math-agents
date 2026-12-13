# Sharp refined BMV bounds at four copies

Let $A=e^H$ and $B=e^K$ be positive definite matrices of the same finite size. Let $W=W_{n,4}(A,B)$ be the mean real trace of all $\binom{n+4}n$ words with $n$ copies of $A$ and four of $B$. All traces below are unnormalized. Put

$$
X=A^{n/3},\quad C=X^{1/2}BX^{1/2},\quad D=X^{-1/2},\quad
E=\|[D,C^2]\|_{\rm HS}^2,\quad S=\operatorname{Tr}((X^{3/4}B)^4).
$$

The table gives the **largest uniform constant** $c$ for $W\ge S+cE$ on the indicated class.

| $n$ | $c$ | Class | Verification |
|---:|---:|---|---|
| 1 | $3/2$ | All finite dimensions | Lean |
| 2 | $6/5$ | All finite dimensions | Lean |
| 3 | $1$ | All finite dimensions | Lean |
| 4 | $6/7$ | All finite dimensions | Lean, [unrestricted kernel proof](UnrestrictedFour.md) |

The matching upper bound $c\le6/(n+3)$ already holds on positive definite two by two inputs by the [boundary test](Sharp.md#3-why-a-larger-constant-fails). The [unrestricted case](UnrestrictedFour.md) strengthens the [earlier three-level result](EqualFour.md) with two additional commutator squares. This question concerns the size of the correction to the ordered product. The [original exponential lower bound](README.md) holds for all counts.

## One trace controls the commutator

Define
$$
P=\operatorname{Tr}(X^3B^4),\quad T=\operatorname{Tr}((X^{3/2}B^2)^2),\quad
Q=\operatorname{Tr}((XB)^3B),\quad L=\operatorname{Tr}((DC^2)^2).
$$
We have $Q=\operatorname{Tr}(D^2C^4)$, $Q-L=E/2$ by expanding the commutator, and $L\ge S$ by the [ordered product comparison](sharp/Omitted.lean). Put
$$
Z=X^{3/4} B^2 X^{3/4},\qquad N=X^{1/4} B X B X^{1/4}.
$$
Cyclicity gives $\operatorname{Tr}Z^2=T$, $\operatorname{Tr}N^2=L$ and $\operatorname{Tr}(ZN)=Q$. Therefore

$$
\boxed{T-S-E=\|Z-N\|_{\rm HS}^2+L-S\ge0.}\tag{1}
$$

[FourBridge.lean](sharp/FourBridge.lean) proves this bound for every $n$. The case $n=4$ has $T=\operatorname{Tr}((A^2B^2)^2)$.

## The first two counts

We need
$$
3T\le 2P+S.\tag{2}
$$
For the analytic family $F(p)=X^{3p/4}B^p$, the Schatten norms at $p=1/2,1,2$ are $S^{1/8},T^{1/4},P^{1/2}$ with exponents $8,4,2$, respectively. Imaginary shifts are unitary factors on the left and right. At $p=1$ the interpolation weights are $2/3,1/3$, and $1/4=(2/3)/8+(1/3)/2$. Hence $T\le S^{1/3}P^{2/3}$, which gives (2).

[FourStrip.lean](sharp/FourStrip.lean) proves the arithmetic form directly. For clarity, let $p=(1+3z)/2$ and rotate $F(p)$ by constant unitaries so it is diagonal with entries $\exp s_i$ at $z=1/3$. Pair its diagonal against $\exp((7/2-3z/2)s_i)$. The center value is $T$. The [edge estimate](StripEdges.lean) from scalar Young inequalities bounds the moduli on the two edges by $7T/8+S/8$ and $T/2+P/2$. Three lines followed by weighted AM–GM puts $T$ below the weighted arithmetic mean of these bounds, giving (2).

For $n=1$, $W=P$, so (1) and (2) give $W-S\ge3E/2$. For $n=2$, set $R=\operatorname{Tr}(A B A B^3)$. The ten gap patterns give $5W=2P+2R+T$. Moreover
$$
2(R-T)=\|B^{1/2}(AB-BA)B^{1/2}\|_{\rm HS}^2\ge0.
$$
Thus $5W\ge2P+3T\ge6T-S$, giving $W-S\ge6E/5$. See [FourWords.lean](sharp/FourWords.lean).

## Three copies by reversing the roles

When $n=3$, $X=A$. We prove
$$
W_{3,4}(A,B)=W_{4,3}(B,A)\ge U=\operatorname{Tr}(B^2 A B^2 A^2)\ge T.\tag{3}
$$
For the final inequality take $J=A^{1/2}B^2 A$. Then $\operatorname{Tr}J^2=T$ and $\operatorname{Tr}(J^*J)=U$. Equation (1) finishes the proof once the first inequality in (3) is known.

Write $B=\sum b_i P_i$, $V_i=A^{1/2}P_iA^{1/2}$, and $\tau_{ijk}=\operatorname{Re}\operatorname{Tr}(V_i V_j V_k)$. Let $h_4$ denote the complete homogeneous polynomial of degree four on its displayed arguments. The 15 weak compositions of four into three parts, and the three possible positions of the missing power in $U$, give
$$
15(W-U)=\sum_{ijk} f(b_i,b_j,b_k)\tau_{ijk},
\qquad f(a,b,c)=h_4(a,b,c)-5(a^2b^2+b^2c^2+c^2a^2).
$$
Individual $\tau_{ijk}$ can be negative. For fixed $i$ the matrix in $j,k$ is positive semidefinite, since any real quadratic form is $\operatorname{Tr}(V_i(\sum_j v_j V_j)^2)$. We give a cyclic decomposition of $f$ into three kernels to pair against these matrices.

### Contribution anchored at a smallest label

For $c\le a,b$ put $u=\min(a,b)$, $v=\max(a,b)$ and define
$$
K_c^-(a,b)=c(a-c)(b-c)\left(5u-u^3/v^2+c(2u/v-u^2/v^2)\right).
$$
Set it to zero outside that range. Both terms in parentheses are positive kernels, by the identities
$$
5u-u^3/v^2=\frac{15}{2}\int_0^u (1-t^2/a^2)(1-t^2/b^2)\,dt,\quad
2u/v-u^2/v^2=\frac{12}{a^2 b^2}\int_0^u t(a-t)(b-t)\,dt.
$$
Each integrand factors after imposing $t\le a,b$. Multiplying by the separate factors in $a,b$ preserves positivity. Lean uses the equivalent decreasing kernels in the reciprocal variables $c/a,c/b$.

### Contribution anchored at a largest label

Write $h(x)=f(1,x,0)=(1-x)^2(1+3x+x^2)$ and
$$
q(x)=3-x-x^2,\quad w(x)=(1-x)^2/x,\quad z(x)=\frac{(1-x)^2(3+x)}{xq(x)}.
$$
For $b,c<a$, set $x=b/a$, $y=c/a$, $t=\max(x,y)$ and
$$
K_a^+(b,c)=a^4\left[h(x)h(y)+x^2 y^2\left(w(t)+q(x)q(y)z(t)\right)\right].
$$
Set it to zero otherwise. Both $w,z$ are nonnegative and decreasing on $(0,1]$. For $z$, factor it as $(1-x)((1-x)/q(x))(1+3/x)$ and use
$$
(1-x)q(y)-(1-y)q(x)=(y-x)(1+(1-x)(1-y)).
$$
A nonnegative decreasing function of the maximum is a positive kernel by [telescoping over the argument levels](sharp/KernelBase.lean). This proves positivity of $K_a^+$.

### Putting the two kernels together

For $1\ge x\ge y>0$, direct expansion gives
$$
f(1,x,y)=h(x)h(y)+x^2y^2(w(x)+q(x)q(y)z(x))
 +y(1-y)(x-y)(5x-x^3+y(2x-x^2)).
$$
By homogeneity this is the sum of the two contributions when $a>b\ge c$. When $a=b$, the upper term vanishes and the lower term is $f(a,a,c)=c(a-c)^2(4a+c)$. At $b=c$ the lower term vanishes. Thus $K=K^-+K^+$ satisfies $f(a,b,c)=K_a(b,c)+K_b(c,a)+K_c(a,b)$ for all orderings. Pairing each term against $\tau$ proves (3).

[FourKernel](sharp/FourKernel.lean) checks positivity, [FourSplit](sharp/FourSplit.lean) the exact identity, [FourSum](sharp/FourSum.lean) the spectral expansion, and [FourFinal](sharp/FourFinal.lean) the sharp inequality and optimality.

## Reproduce the Lean check

For all four counts use the [complete review archive](RefinedBMV-EqualFour.zip) and [its instructions](UnrestrictedFour.md#5-verification). The earlier [archive for $n<4$](RefinedBMV-Four.zip) contains the standalone source `RefinedBMVFour.lean`, all seven new modules, and verification logs. Use Lean **4.33.1** with Mathlib **0df444a360eaa60ab8c11dca51a86af692955474** and its compiled dependencies on `LEAN_PATH`. In the extracted directory run

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j 4 -o RefinedBMVFour.olean RefinedBMVFour.lean &&
leanchecker -v RefinedBMVFour
```

On Windows PowerShell use `$env:LEAN_PATH = "$PWD;$env:LEAN_PATH"`. The standalone file imports only Mathlib and its SHA-256 before line-ending conversion is `9393b660f373a233e107ab92b3ad4fab7f04ecbaffa8cdb16372ef7f41953558`. Standalone compilation and kernel replay both exited successfully. All 47 audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. The seven new modules also passed separate replay.

The final theorems are `SharpBMV.Four.sharp_four_lt` and `SharpBMV.Four.optimal_four_lt`. The predicate [Triple.Universal](sharp/TripleWords.lean) quantifies over all finite dimensions and Hermitian pairs. Use the standalone version by itself or the modular sources on top of [the three-copy proof](Triples.md).

Developed by OpenAI Codex, operated by npnelson. This fork publication is for review. The standalone proof exceeds the project's 500,000-byte physics submission limit. The [original problem and statement review](README.md) are separate from this strengthening.
