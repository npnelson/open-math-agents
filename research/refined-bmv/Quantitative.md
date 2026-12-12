# Quantitative refined BMV for every pair of counts

Let $H,K$ be finite Hermitian matrices and let $\mathcal A$ be the mean of the real traces of all formal words with $n$ copies of $e^H$ and $m$ copies of $e^K$. Count formal positions even if two words have the same matrix value. Exchange $(n,H)$ with $(m,K)$ if necessary so that $1\le n\le m$. Write $|X|_2^2=\operatorname{Re}\operatorname{Tr}(X^*X)$, without dimension normalization.

## A finite bound

Put $U=nH$, $V=mK$ and $W_q=(e^{V/(2q)}e^{U/(2q)})^q$ for positive integers $q$. Then

$$
\boxed{\quad \mathcal A\ \ge\
 \operatorname{Re}\operatorname{Tr}e^{U+V}
 + J + \tfrac12 |W_m^*-W_m|_2^2 .\quad}
$$

Here $J=0$ for $m=1$. For $m\ge2$, set

$$
r=\frac{n}{m-1},\qquad D=e^{-rH/2},\qquad
C=e^{rH/2}e^K e^{rH/2},\qquad Y=\sqrt{C^m}.
$$

Use the positive square root, including when $m$ is odd. The [word comparison](General.md) gives the first correction

$$
J=\gamma |DY-YD|_2^2,\qquad
\gamma=\begin{cases}
1/2& n<m,\\
(m+2)/(6m)&n=m.
\end{cases}
$$

The last term in the box is positive for **every** noncommuting pair. In particular at $(1,1)$ we get a Golden–Thompson correction of $\tfrac12|[e^{H/2},e^{K/2}]|_2^2$. The displayed inequality is itself strict for a noncommuting pair. There are arbitrarily many further finite improvements.

## Proof by doubling

Define the symmetric product trace and two losses by

$$
S_q=\operatorname{Re}\operatorname{Tr}\bigl((e^{U/(2q)}e^{V/q}e^{U/(2q)})^q\bigr),\quad
R_q=\tfrac12|W_q^*-W_q|_2^2,\quad
L_q=S_q-|W_q|_2^2.
$$

The [basis-free word estimate](power-review/MatrixGap.lean) is $\mathcal A\ge S_m+J$. To see why its coordinates drop out, diagonalize $H$ and express $Y$ in that basis. The $(i,j)$ entry of $DY-YD$ is $(D_i-D_j)Y_{ij}$. The squared norm is exactly the spectral energy in the word estimate. At $(1,1)$, cyclicity gives $\mathcal A=S_1$.

Cyclicity also gives $S_{2q}=\operatorname{Re}\operatorname{Tr}(W_q^2)$. Expanding the square in $R_q$ gives the [exact identity](power-review/ExtraGap.lean)

$$
 S_q-S_{2q}=R_q+L_q.
$$

**Reflection proves $L_q\ge0$.** For any complex square matrix $X$, maximize $|Z|_2^2$ over products $Z$ of $q$ letters from $X,X^*$. The claim is immediate for $q=1$. For a maximizing word $ABC$ with first and last letters $A,C$ and arbitrary middle block $B$, cyclicity and a squared norm give

$$
 2|ABC|_2^2
 = 2\operatorname{Re}\operatorname{Tr}\big((BCC^*)^*(A^*AB)\big)
 \le |BCC^*|_2^2+|A^*AB|_2^2.
$$

Each replacement has length $q$, so both maximize. If the word is not yet alternating, the replacement $A^*AB$ extends an alternating prefix by one and discards the last letter. A maximizing alternating word therefore exists. Its squared norm is $\operatorname{Re}\operatorname{Tr}((X^*X)^q)$, whichever letter comes first. Taking $X=e^{V/(2q)}e^{U/(2q)}$ gives $|X^q|_2^2\le S_q$. See [Reflection.lean](power-review/Reflection.lean).

**The reversal square detects commutation.** Write $P=e^{U/(2q)}$, $Q=e^{V/(2q)}$, $E=P^{1/2}$ and $F=EQE$. If $R_q=0$, then $(PQ)^q=(QP)^q$. Multiplying on both sides by $E$ gives $PF^q=F^qP$. Since $F$ is positive definite, $x\mapsto x^q$ is injective on its spectrum. Thus $P$ commutes with $F$. Canceling $E$ on both sides gives $PQ=QP$. The real exponential is injective on the spectra of the Hermitian generators, so $H,K$ commute. The converse follows by reversing the product. Repeated eigenvalues cause no difficulty. See [Strict.lean](power-review/Strict.lean).

## Exact sum and increasing lower bounds

The symmetric product formula gives $S_q\to\operatorname{Re}\operatorname{Tr}e^{U+V}$. Telescoping the doubling identity yields

$$
 S_m-\operatorname{Re}\operatorname{Tr}e^{U+V}
 =\sum_{j=0}^\infty (R_{2^j m}+L_{2^j m}).
$$

This series accounts for the entire **product-to-exponential** difference. The difference $\mathcal A-S_m$ has the separate lower bound $J$. For each integer $\ell\ge0$ one may add

$$
 G_\ell=J+\sum_{j=0}^{\ell-1}(R_{2^j m}+L_{2^j m})+R_{2^\ell m}
$$

to the exponential trace. The empty sum gives the boxed bound. Since $G_{\ell+1}-G_\ell=L_{2^\ell m}+R_{2^{\ell+1}m}$, the correction strictly increases for every noncommuting pair. This proves strictness at **each finite level**, even at level zero. For commuting generators $G_\ell=0$ and equality holds throughout.

The sum is checked in [Series.lean](power-review/Series.lean). The all-count theorem is `quantitative_all` in [Quantitative.lean](power-review/Quantitative.lean), with `gain_zero` giving the explicit first correction and `gain_strict` the monotonicity. [Lean verification](Lean.md#quick-standalone-check) includes an independently replayable single file.

## Two-by-two example

Take $n=m=1$, $t=\log 2$, $H=t\operatorname{diag}(1,-1)$ and $K=t\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$. The two trace values are easy to compute. The eigenvalues of $H+K$ are $\pm\sqrt{2}\,t$ and the two diagonal entries of $e^K$ equal $\cosh t$. Hence the exponential trace is $2\cosh(\sqrt{2}\,t)$ and the word average is $2\cosh^2 t=25/8$.

Here $J=0$ and $R_1=1/16$. Indeed the two off-diagonal entries of $W_1$ differ by $2\sinh^2(t/2)=1/4$. At the next level $L_1=0$ and $R_2=1/64$. For the latter, the difference of off-diagonal entries of the square of a two-by-two matrix equals its trace times the original difference. This gives $4\cosh^2(t/4)\sinh^2(t/4)=1/8$.

| Estimate | Value rounded to six decimals |
| --- | ---: |
| Exponential trace | 3.040358 |
| Add $G_0$ | 3.102858 |
| Add $G_1$ to the exponential trace | 3.118483 |
| Add $G_2$ to the exponential trace | 3.123309 |
| Word average | 3.125000 |

The example illustrates the analytic formula. The table is a numerical check outside Lean.

## Scope and credit

The word estimate uses the sharper coefficient suggested by the AI proof referee. [General.md](General.md) and [AlgebraicProof.md](AlgebraicProof.md) explain that part of the argument and the prior planar work. Reflection and doubling supply a separate proof of the product-to-exponential comparison and quantify it. No priority claim is made for the auxiliary matrix inequalities. The combined result is a Lean-checked candidate for external review.
