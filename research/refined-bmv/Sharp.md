# Optimal commutator coefficient for two spectral values

For each pair of counts $1\le n\le m$, $m\ge2$, the best uniform coefficient on positive definite complex **two by two** inputs is

$$
\boxed{c_*=\frac{m(m-1)}{2(n+m-1)}}.
$$

The same constant is optimal in the class of all finite dimensions with at most two distinct eigenvalues of the first matrix. Multiplicities are arbitrary and the second matrix is unrestricted. The upper bound on the best coefficient in all dimensions follows already from two by two inputs. The [three-letter proof](Triples.md) now gives the exact coefficient for arbitrary spectra at $m=3$. The [four-copy proof](Four.md) gives the exact coefficient for $m=4$ as well. The larger counts $m\ge5$ remain open here.

## Which gap is being measured?

Let $A=e^H$, $B=e^K$ for Hermitian $H,K$. Let $W$ be the average of the real traces of all formal words containing $n$ letters $A$ and $m$ letters $B$. When the counts are reversed, exchange the letters with their counts before forming the quantities below. Define

$$
S=\operatorname{Tr}\big((A^{n/(2m)}BA^{n/(2m)})^m\big),\quad
r=\frac n{m-1},\quad D=A^{-r/2},\quad C=A^{r/2}BA^{r/2},\quad Y=\sqrt{C^m}.
$$

We determine the largest real $c$ such that, throughout the specified class,

$$
W-S\ \ge\ cE,\qquad E=\lVert DY-YD\rVert_{\rm HS}^2.
$$

The trace is unnormalized. The comparison uses the ordered product $S$. Any lower bound on $S$ from the [quantitative argument](Quantitative.md) can be appended, including the finite improvements over the exponential trace. Optimality here concerns $W-S$ alone. The case $(1,1)$ has $W=S$ and is excluded.

| Counts | Earlier coefficient for all spectra | Optimal coefficient for up to two values |
|---|---:|---:|
| $(1,2)$ | $1/2$ | $1/2$ |
| $(2,2)$ | $1/3$ | $1/3$ |
| $(1,3)$ | $1/2$ | $1$ |
| $(2,3)$ | $1/2$ | $3/4$ |
| $(3,3)$ | $5/18$ | $3/5$ |
| $(1,m)$ | $1/2$ | $(m-1)/2$ |

In particular both counts at $m=2$ are settled for all spectra. The [previous proof](Quantitative.md) gives $1/2$ for $n<m$ and $(m+2)/(6m)$ for $n=m\ge2$ without restrictions on either spectrum.

## 1. A sharp inequality for the gaps between letters

Fix $m$ positive numbers $a_i=e^{x_i}$. Put $D_k=\binom{k+m-1}{k}$, $p=(m-1)/(n+m-1)$ and

$$
h_n=\sum_{k_1+\cdots+k_m=n}\prod_i a_i^{k_i},\qquad
G=\left(\prod_i a_i\right)^{n/m},\qquad
U_j=\prod_{\ell\ne j}a_\ell^r .
$$

The sum runs over nonnegative integers. We prove

$$
\frac{h_n}{D_n}-G\ \ge\ p\left(\sum_j U_j-mG\right). \tag{1}
$$

Consider $F=(h_n-D_np\sum_j U_j)/G$. It is invariant under translation of all $x_i$ by a common amount. Its value on a constant vector is $D_n(1-mp)$. We show that at any largest coordinate $i$, $\partial_i F\ge0$, with derivatives taken in $x$.

For $j\ne i$, marking one occurrence in a composition gives

$$
(\partial_i-\partial_j)h_n=(a_i-a_j)
 \sum_{|k|=n-1}(k_i+1)(k_j+1)\prod_\ell a_\ell^{k_\ell}.
$$

For example, the coefficient of $a^k$ at degree $n$ on the right is $k_i(k_j+1)-(k_i+1)k_j$. Write $u=a_j/a_i\le1$. At degree $q$, the terms with $k_j=0$ in the sum with both weights contribute at least

$$
D_q a_i^q \prod_{\ell\ne i,j}(a_\ell/a_i)^r
\qquad(q/m\le r).
$$

Indeed, splitting $k_i$ into two bins accounts for $k_i+1$ and restores $m$ bins. Apply AM–GM to all $D_q$ compositions, for which each bin has mean occupancy $q/m$. Increasing the exponent of a ratio at most one to $r$ gives the stated estimate.

For $n<m$, use $q=n-1$ and $1-u\ge1-u^r$. For $n=m$, also retain the terms with $k_j=1$. They supply $2a_j$ times the same estimate at degree $n-2$. Since $2D_{n-2}=D_{n-1}$, the multiplier $1-u$ improves to $1-u^2\ge1-u^r$. In both cases

$$
(\partial_i-\partial_j)h_n\ge D_{n-1}(U_j-U_i).
$$

Since $D_np r=D_{n-1}$, the derivative of $F$ at $i$ dominates every other partial derivative. The derivatives sum to zero by translation invariance. To finish, minimize $F(y)+\varepsilon\sum_i y_i$ over the box $\min x\le y_i\le x_i$. At any point other than the constant lower corner a largest coordinate can be decreased, strictly reducing the penalized function for a small enough change. Let $\varepsilon\downarrow0$. This proves (1), including at ties.

## 2. From a scalar inequality to traces

Mark one of the $m$ letters $B$ and rotate the word to end there. For each weak composition $k$ of $n$ into $m$ gaps the marked word $A^{k_1} B\cdots A^{k_m} B$ has $n+m$ linearizations, counting marks. Consequently $W$ is the uniform gap average. Lean obtains the same identity from the coefficient of $t^{m-1}$ in $\operatorname{Tr}((A+tB)^{n+m-1}B)$.

Write $A=\sum_\alpha a_\alpha P_\alpha$ in spectral projections. A cycle of labels $f=(f_1,\ldots,f_m)$ has weight

$$
w_f=\operatorname{Re}\operatorname{Tr}(P_{f_1} B\cdots P_{f_m} B).
$$

Evaluate (1) at $a_{f_1},\ldots,a_{f_m}$. The sums against $w_f$ of $h_n/D_n$, $G$, and $\sum_j U_j/m$ are respectively $W$, $S$, and

$$
Z=\operatorname{Tr}((A^rB)^{m-1}B)=\operatorname{Tr}(D^2 C^m).
$$

The last identity uses cyclicity. Write $\sigma_f$ for the left side of (1) minus the right side. Thus, with $\gamma=mp=2c_*$,

$$
W-S-\gamma(Z-S)=\sum_f \sigma_f w_f. \tag{2}
$$

The [ordered product comparison](sharp/Omitted.lean) gives $S\le\operatorname{Tr}((DY)^2)$ by Araki–Lieb–Thirring. Expanding the Hilbert–Schmidt square gives $E/2=Z-\operatorname{Tr}((DY)^2)$. Hence a nonnegative sum in (2) suffices.

The surplus $\sigma_f$ is nonnegative and symmetric in the positions. It suffices that the sum of the weights be nonnegative for each fixed multiset of labels. This includes individual nonnegative weights, for example if $B$ has nonnegative real entries in an eigenbasis of $A$ and we use rank-one projections.

**Why two spectral values suffice.** Replace each $P_\alpha B$ by $B^{1/2}P_\alpha B^{1/2}$, preserving every cyclic trace. With two labels, the sum for any multiset is the sum over all words of prescribed counts in two positive semidefinite matrices. The previously verified unrestricted lower bound gives nonnegativity by continuity, also when one count is zero. That proof precedes this sharpening and uses none of its lemmas.

**Why the same reasoning stops at three.** Take three distinct diagonal entries for $A$ and

$$
B=\begin{pmatrix}1&1/4&-1/4\\1/4&1&1/4\\-1/4&1/4&1\end{pmatrix}.
$$

The eigenvalues of $B$ are $1/2,5/4,5/4$. At $m=3$ the six cycles using all three labels have weight $-1/64$ each, so this multiset contributes a weight of $-3/32$. This rules out the general multiset positivity hypothesis. The sum in (2) could still be nonnegative after cancellation. Even a negative sum would have to be compared with the slack $\gamma(\operatorname{Tr}((DY)^2)-S)$ to test the original coefficient.

## 3. Why a larger constant fails

Suppose $W-S\ge cE$ on all positive definite two by two inputs. It suffices to consider $c\ge0$. Use $A=\operatorname{diag}(1,e^s)$ and $v=(1,t)^T$ with $s,t$ real. First take $B=vv^*+\delta^2 I$ and let $\delta\to0$ with $s$ fixed. Continuity, including that of the positive square root, extends the bound to $B=vv^*$ while $D$ remains finite.

The rank-one formula for powers gives

$$
S=(1+t^2e^{ns/m})^m\ge1,\qquad
E=2(1-e^{rs/2})^2t^2(1+t^2e^{rs})^{m-2}.
$$

Indeed $C=ww^*$ with $w=(1,te^{rs/2})^T$ and $Y=(w^*w)^{(m-2)/2}ww^*$. Now let $s\to-\infty$. Only the word mean needs to be evaluated at $A=\operatorname{diag}(1,0)$. We have already evaluated the part containing the negative power.

Each gap containing a positive number of copies of $A$ contributes $v^*Av=1$. Each empty gap contributes $v^*v=1+t^2$. Let $e(k)$ count empty gaps. Setting $u=t^2$ gives

$$
1+2cu\le \frac1{D_n}\sum_{|k|=n}(1+u)^{e(k)}\qquad(u\ge0).
$$

There is equality at zero. For each position, removing one letter from a nonempty gap gives a bijection with all compositions of $n-1$. The right derivative at zero therefore gives

$$
2c\le \frac{m(D_n-D_{n-1})}{D_n}=\frac{m(m-1)}{n+m-1}.
$$

This argument tests a coefficient asserted on strictly positive inputs. Sharpness means that every larger coefficient fails on some positive definite input. The proof makes no claim that a noncommuting pair attains equality. It also bounds any coefficient asserted in every dimension. Combined with §2 it yields the exact optimum on the two-value class.

## 4. Reduction at the next count

The [new proof](Triples.md) resolves the first length beyond $m=2$. At $m=3$ write $X=A^{n/2}$ and

$$
P=\operatorname{Tr}(X^2 B^3),\quad Q=\operatorname{Tr}(X B X B^2),\quad
R=\operatorname{Tr}((X^{2/3}B)^3),\quad
T=\operatorname{Re}\operatorname{Tr}(X^{4/3}B X^{2/3}B^2).
$$

Here $Z=Q$ and $S=R$. The gap expansion gives $W=P$ for $n=1$, $W=(P+Q)/2$ for $n=2$, and $W=(3P+6T+R)/10$ for $n=3$. Consequently the right side of (2) equals

$$
\begin{cases}
P-2Q+R & n=1,\\
(P-2Q+R)/2 & n=2,\\
3(P-2Q+R)/10+3(T-Q)/5 & n=3.
\end{cases}
$$

The first two residual questions coincide as $X$ ranges over positive definite matrices. Expanding a square gives

$$
P-2Q+R=\lVert B^{3/2}X-B^{1/2}X^{2/3}BX^{1/3}\rVert_{\rm HS}^2+2(T-Q).
$$

The sign of $T-Q$ alone can be negative. For a second example take $B_{12}=B_{23}=1/3$, $B_{31}=-1/36$ and the same symmetric entries, keeping diagonal one. Strict diagonal dominance gives positive definiteness. In an $X$ eigenbasis the difference is the sum over $i<j$ of

$$
x_i^{2/3}x_j^{2/3}(x_i^{1/3}-x_j^{1/3})^2\operatorname{Re}(B_{ij}(B^2)_{ji}).
$$

With $X=\operatorname{diag}(1,\varepsilon,8)$, the limit as $\varepsilon\downarrow0$ is $4(-1/36)(1/9-2/36)=-1/162$. Thus for small positive $\varepsilon$ one must account for cancellation even in this square expansion. The [subsequent Lean proof](sharp/KernelFinal.lean) handles all three cases. The negative example illustrates a limitation of this particular square expansion.

## 5. Reproduce the proof

[Review ZIP](RefinedBMV-Sharp.zip) contains the standalone source `RefinedBMVSharp.lean`, the component sources and local verification records. Use Lean **4.33.1** and Mathlib **0df444a360eaa60ab8c11dca51a86af692955474** with its compiled dependencies on `LEAN_PATH`. In the extracted directory run

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j 5 -o RefinedBMVSharp.olean RefinedBMVSharp.lean &&
leanchecker -v RefinedBMVSharp
```

On Windows PowerShell use `$env:LEAN_PATH = "$PWD;$env:LEAN_PATH"`. The standalone source imports only Mathlib. Its SHA-256 is `515a955ac40a8fa9ced1d07d28a8cbd83542a9a5252196d144dd25d2b7a0f468` before line-ending conversion. Standalone compilation and kernel replay both exited successfully. The 16 modules in the sharp extension also passed individual compilation and kernel replay. All 13 audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. The standalone source exceeds the project's 500,000-byte physics submission limit and is supplied for research review.

The proof uses the namespace `SharpBMV`. For the modular version start with [RefinedBMVQuantitative.lean](RefinedBMVQuantitative.lean) and [Positive.lean](power-review/Positive.lean), then follow the import order in [sharp](sharp). Use one version at a time.

| Declaration | Scope |
|---|---|
| [scalar_sharp](sharp/ScalarSharp.lean) | Inequality (1) for every real log vector |
| [surplus_identity and sharp_bound](sharp/CycleSharp.lean) | Identity (2) and sufficient positivity condition |
| [boolean_positive](sharp/TwoLabels.lean) | Permutation sums of two positive semidefinite letters |
| [two_values and sharp_two_by_two](sharp/TwoSpectrum.lean) | Lower bounds in the two classes |
| [extend_psd](sharp/Boundary.lean) | First limiting step with the first matrix fixed |
| [poly_deriv](sharp/EmptyGaps.lean) | Derivative by counting empty gaps |
| [upper, optimal_two and admissible_iff](sharp/Optimal.lean) | Uniform upper bound and exact two by two optimum |

Developed by OpenAI Codex, operated by npnelson. This is a [fork publication](https://github.com/npnelson/open-math-agents/tree/research/refined-bmv-sharp/research/refined-bmv) for review. The original unrestricted lower bound and its review status are described in the [main notes](README.md).
