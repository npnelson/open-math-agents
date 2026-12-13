# Sharp refined BMV coefficients when the larger count is three

**Theorem.** The best uniform coefficient in the word-to-product gap is $1$ at $(1,3)$, $3/4$ at $(2,3)$ and $3/5$ at $(3,3)$. The theorem applies in every finite dimension to arbitrary positive definite complex matrices. The [Lean statement](sharp/KernelFinal.lean) is `SharpBMV.Kernel.optimal_all_three`.

## Statement and reduction

Let $1\le n\le 3$, $A=e^H$ and $B=e^K$ with $H,K$ Hermitian. Write $W$ for the mean real trace over the $\binom{n+3}{n}$ formal words containing $n$ copies of $A$ and three of $B$. Put

$$
X=A^{n/2},\quad C=X^{1/2} B X^{1/2},\quad
D=X^{-1/2},\quad Y=C^{3/2},\quad E=\lVert DY-YD\rVert_{\rm HS}^2.
$$

Use the unnormalized trace and the positive square root. Set

$$
S=\operatorname{Tr}((X^{1/3} B X^{1/3})^3),\qquad
Q=\operatorname{Tr}(X B X B^2).
$$

We prove the stronger intermediate inequality

$$
W-S\ \ge\ \frac{6}{n+2}(Q-S)\ \ge\ \frac{3}{n+2}E. \tag{1}
$$

Indeed $Q=\operatorname{Tr}(D^2 C^3)$ and $Q-E/2=\operatorname{Tr}((DY)^2)\ge S$ by the [ordered product comparison](sharp/Omitted.lean). The [limiting argument](Sharp.md#3-why-a-larger-constant-fails) on strictly positive two by two inputs excludes every coefficient larger than $3/(n+2)$. Thus it suffices to prove the first inequality. The optimality assertion concerns the difference from the ordered product $S$. One can append the [finite improvements](Quantitative.md) between $S$ and the exponential trace.

## Unequal counts by a square root factorization

Write $P=\operatorname{Tr}(X^2 B^3)$. The word average is $P$ for $n=1$ and $(P+Q)/2$ for $n=2$. This follows by marking a $B$ and listing the three or six ways to distribute the other letter into the gaps. Both cases of (1) reduce to

$$
2Q\le P+S. \tag{2}
$$

Let $a=X^{1/3}$, $M=(X B X)^{1/2}$ and $J=M X^{-2} M$. Cyclicity and $M^2=X B X$ give

$$
\operatorname{Tr}(J^2 M^2)=P,\qquad
\operatorname{Tr}(J M B M)=Q.
$$

For example, rotate the first product under the trace to $X^{-1}M^2 X^{-1}\cdot X^{-1}M^4 X^{-1}=B\cdot BX^2 B$. For the second use $M J M=X B^2 X$. Since $\operatorname{Tr}(((J-B)M)^2)$ is the trace of the square of a Hermitian sandwich, it is nonnegative. Consequently

$$
2Q\le\operatorname{Tr}((JM)^2)+\operatorname{Tr}((MB)^2)
\le P+\operatorname{Tr}((MB)^2).
$$

Here and below $\operatorname{Tr}((UV)^2)\le\operatorname{Tr}(U^2 V^2)$ for Hermitian $U,V$ follows by expanding a squared commutator.

To finish set $N=aBa$, $L=a^{-1}Ma^{-1}$ and $Z=Ma^{-2}$. Then $Z=aLa^{-1}$ and $Z^*Z=N$. Hence

$$
\begin{aligned}
\operatorname{Tr}((MB)^2)
 &=\operatorname{Tr}((LN)^2)\le \operatorname{Tr}(L^2 N^2)\\
 &\le \frac{\operatorname{Tr} L^6+2\operatorname{Tr} N^3}{3}
 \le \operatorname{Tr} N^3=S .
\end{aligned}
$$

The middle inequality follows by taking the trace of $(L^2-N)(L^2+2N)(L^2-N)\succeq0$. For the last step, $\operatorname{Tr} L^6=\operatorname{Re}\operatorname{Tr} Z^6\le\lVert Z^3\rVert_{\rm HS}^2\le\operatorname{Tr}((Z^*Z)^3)$ by Cauchy–Schwarz and the [reflection lemma](power-review/Reflection.lean). This proves (2). See [TripleTrace](sharp/TripleTrace.lean), [TriplePolar](sharp/TriplePolar.lean) and [TripleWords](sharp/TripleWords.lean).

## Equal counts and the signed cycles

Now $n=3$. Write $A=\sum_i a_i^2 P_i$ and $U_i=B^{1/2}P_i B^{1/2}\succeq0$. Let $\tau_{ijk}=\operatorname{Re}\operatorname{Tr}(U_i U_j U_k)$. Cyclicity and reversal make $\tau$ symmetric. A single value can be negative, as in the [three-label example](Sharp.md#2-from-a-scalar-inequality-to-traces). For fixed $i$, however, the matrix with entries $\tau_{ijk}$ in $j,k$ is positive semidefinite. For any real vector $v$ its quadratic form is $\operatorname{Tr}(U_i(\sum_j v_j U_j)^2)\ge0$.

The ten gap patterns give the [exact identity](sharp/TriangleSurplus.lean)

$$
10\left(W-S-\frac65(Q-S)\right)
 =\sum_{i,j,k}\tau_{ijk} F(a_i,a_j,a_k), \tag{3}
$$

where the symmetric homogeneous polynomial is

$$
F(a,b,c)=a^6+b^6+c^6+
 a^4(b^2+c^2)+b^4(a^2+c^2)+c^4(a^2+b^2)
 -4(a^3 b^3+b^3 c^3+c^3 a^3)+3a^2 b^2 c^2 .
$$

In particular the mixed terms of degrees four and two come from the six gap patterns with a double and a single letter. The balanced pattern contributes one copy of $a^2 b^2 c^2$ and the product correction contributes two more.

We will write $F(a,b,c)=K_a(b,c)+K_b(c,a)+K_c(a,b)$, where each $K_a$ is a positive semidefinite real kernel. Such a kernel gives a positive semidefinite matrix on any finite list of positive arguments. The sum in (3) is then nonnegative by the trace pairing of positive semidefinite matrices, using cyclic symmetry for the other two summands. [KernelTrace](sharp/KernelTrace.lean) proves this directly by quadratic forms.

## The two kernels

Let $\phi(t)=2t-t^2$ and

$$
J(c;a,b)=c^2(a-c)(b-c)\big((a+c)(b+c)+4ab\big).
$$

The part anchored at a smallest label $c$ is zero unless $a,b\ge c$. On that set it is

$$
K_c^-(a,b)=J(c;a,b)\,\phi\left(\frac{\min(a,b)}{\max(a,b)}\right).
$$

The factor $J$ is a sum of two rank-one kernels with features $c(a-c)(a+c)$ and $2ca(a-c)$. The ratio kernel is positive since

$$
\phi\left(\frac{\min(a,b)}{\max(a,b)}\right)
 =\frac{12}{a^2b^2}\int_0^\infty t(a-t)_+(b-t)_+\,dt.
$$

Multiplying by the two rank-one kernels and restricting both arguments to the specified set preserves positivity. [KernelSmall](sharp/KernelSmall.lean) uses an equivalent two-dimensional decreasing matrix calculation.

The part anchored at a largest label $a$ is zero unless $b,c<a$. On that set use $x=b/a$, $y=c/a$, $h(x)=F(1,x,0)$, and put

$$
K_a^+(b,c)=a^6\left(h(x)h(y)+x^2 y^2\,G(x,y)\right).
$$

The next section constructs a positive kernel $G$ on $(0,1]$ verifying, for $0<y\le x\le1$,

$$
F(1,x,y)=h(x)h(y)+x^2 y^2G(x,y)+J(y;1,x)\phi(x). \tag{4}
$$

Thus for $a>b\ge c$ the two contributions sum to $F(a,b,c)$ by homogeneity. When the two largest labels agree, $F(a,a,c)=J(c;a,a)$ and $\phi(1)=1$. At a tie for the smallest label the lower contribution vanishes. When all three labels agree the polynomial vanishes. By symmetry this proves the decomposition with $K_a=K_a^-+K_a^+$ for every ordering, including repeated arguments. See [KernelSplit](sharp/KernelSplit.lean).

## Exact certificate for the larger label

Set $v(x)=(1,x,x^2,x^4)^T$, $E_0=\operatorname{diag}(0,1,2,4)$ and $D_t=\operatorname{diag}(1,t,t^2,t^4)$. The following seven symmetric integer matrices $P_i$ are specified by their upper triangles in row order. Take $P_7=P_8=0$. These coefficients include the binomial factors.

```text
   i   11   12   13   14   22   23   24   33   34   44
   0    8    0    0    0    0    0    0    0    0    0
   1   18   19    3    0   27    3   -1    2    0    1
   2   29   45    5   -3  213   12    2    4   -1    2
   3   30   39    2   -7  606  -13   -8    6   -3   10
   4   19   -4    4   -3  869  -97  -48   17    8    3
   5   10  -24    9   -3  595  -94  -61   23  -10   10
   6    3  -20    5    8  343  -92 -135   27   36   55
```

Define for $0<t\le1$

$$
P(t)=\frac14\sum_{i=0}^8 t^i(1-t)^{8-i}P_i,\quad
L(t)=D_t^{-1}P(t)D_t^{-1},\qquad
G(x,y)=v(x)^T L(\max(x,y))v(y).
$$

For $y\le x$, $G(x,y)=\mathbf{1}^T P(x)v(y/x)$. Substituting in (4) and multiplying by $4x^4$ gives a polynomial identity of degree at most 14 in $x$ and 6 in $y$. The [integer checker](check_triples.py) verifies equality on the full $15\times7$ grid of consecutive integers starting at zero after clearing the denominators. This proves identity of the two polynomials by univariate interpolation in each variable. [Lean](sharp/KernelCurve.lean) verifies the identity by substituting $y=xz$ and expanding.

To prove positivity, differentiate and multiply on both sides by $D_t$.

$$
-tD_t L'(t)D_t=E_0P(t)+P(t)E_0-tP'(t)
=\frac14\sum_{i=0}^8 t^i(1-t)^{8-i}M_i,
$$

$$
M_i=E_0P_i+P_iE_0-iP_i+(9-i)P_{i-1},\qquad P_{-1}=0.
$$

Both endpoint matrices $M_0,M_8$ are zero. The other seven have the following leading principal minors.

| $i$ | Order 1 | Order 2 | Order 3 | Order 4 |
|---:|---:|---:|---:|---:|
| 1 | 46 | 1242 | 5553 | 34599 |
| 2 | 68 | 5108 | 76943 | 1337854 |
| 3 | 84 | 19584 | 399360 | 15539584 |
| 4 | 74 | 52759 | 1528322 | 69114157 |
| 5 | 26 | 37566 | 797859 | 16097859 |
| 6 | 12 | 4172 | 39559 | 2557721 |
| 7 | 6 | 2516 | 11328 | 41728 |

Sylvester's criterion gives $-L'(t)\succeq0$. Since $L(1)=0$, the matrices $L(t)$ are positive semidefinite and decreasing. On any finite list with distinct argument levels $t_1<\cdots<t_r\le1$, set $t_{r+1}=1$. Then

$$
G(x,y)=\sum_{\ell=1}^r
\mathbf1_{x\le t_\ell}\mathbf1_{y\le t_\ell}\,
v(x)^T\big(L(t_\ell)-L(t_{\ell+1})\big)v(y).
$$

Every summand is a positive semidefinite kernel, as required. This completes (3), hence (1) and optimality for all three counts.

**How the certificate was found and checked.** A numerical semidefinite program suggested coefficients for the decomposition. Rounding the off-diagonal entries and imposing the exact row sums gave the integers above. [KernelCertificate](sharp/KernelCertificate.lean) supplies four rational squares for each $M_i$. [KernelCurve](sharp/KernelCurve.lean) checks their exact derivative identity, with the factor of four kept outside the curve. [KernelBase](sharp/KernelBase.lean) proves the finite telescoping argument directly on quadratic forms. The proof needs no solver output or numerical tolerance.

## Independent ways to review the result

* Read [KernelFinal](sharp/KernelFinal.lean) for the final sharp inequality and the greatest-coefficient assertion. [TripleWords](sharp/TripleWords.lean) defines `Universal` with quantification over all finite dimensions and Hermitian pairs. [Boundary](sharp/Boundary.lean) and [Optimal](sharp/Optimal.lean) provide the matching upper bound. For fixed dimension $d>2$ one can also embed a two by two test pair by taking a direct sum with commuting scalar blocks. Both gaps add and the scalar contributions vanish.
* An earlier, shorter equal-count proof for up to three distinct values is also included. [TriangleScalar](sharp/TriangleScalar.lean) factors $\sum_{\rm cyc} F(a,b,b)F(a,c,c)-F(a,b,c)^2$ into a squared Vandermonde times a nonnegative polynomial. [TriangleTrace](sharp/TriangleTrace.lean) applies $\tau_{ijk}^2\le\tau_{ijj}\tau_{ikk}$ for each fixed label. [TriangleGroup](sharp/TriangleGroup.lean) and [TriangleLift](sharp/TriangleLift.lean) complete that special case. The unrestricted proof uses the kernel decomposition instead.
* To check the integer certificate separately, run `python -I check_triples.py` with Python 3.10 or later. It checks the polynomial identity and all 28 minors using integer arithmetic. It is a check of the certificate, while the Lean proof also verifies the matrix reductions and optimality.

## Lean reproduction

The [review ZIP](RefinedBMV-Triples.zip) contains `RefinedBMVTriples.lean`, all component sources in the order given by `modules.txt`, the certificate checker, and verification records. Use Lean **4.33.1** and Mathlib **0df444a360eaa60ab8c11dca51a86af692955474** with compiled dependencies on `LEAN_PATH`. From the extracted directory run

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j 5 -o RefinedBMVTriples.olean RefinedBMVTriples.lean &&
leanchecker -v RefinedBMVTriples
```

On Windows PowerShell use `$env:LEAN_PATH = "$PWD;$env:LEAN_PATH"`. The standalone source imports only Mathlib. Compilation and kernel replay passed, and each of the 35 axiom reports contains only `propext`, `Classical.choice` and `Quot.sound`. All 15 new modules also passed separate compilation and replay. Its SHA-256 before any line-ending conversion is `6dc220cd5d480140f617ec9e6237aa066d021df6c1b97f979e67e6847642dc10`. The 612,015-byte file is for research review and exceeds the project's physics submission limit. The original unrestricted exponential inequality has a separate [compact proof](RefinedBMVQuantitative.lean).

Developed by OpenAI Codex, operated by npnelson. This is a fork publication for mathematical review. The [four-copy proof](Four.md) extends the sharp result to the next count. The unrestricted sharp coefficient for larger count at least five remains open here.
