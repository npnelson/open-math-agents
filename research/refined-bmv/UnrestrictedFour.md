# The sharp refined BMV inequality at (4,4)

Let $A=e^H$ and $B=e^K$ for Hermitian $H,K$ of any common finite size. Equivalently, take any two complex positive definite matrices. Write $W$ for the mean real trace of the 70 formal words with four copies of each matrix. All traces are unnormalized. Define

$$
\begin{aligned}
S&=\operatorname{Tr}((AB)^4), & T&=\operatorname{Tr}((A^2B^2)^2),\\
C&=A^{2/3}BA^{2/3}, & D&=A^{-2/3},\\
E&=\|[D,C^2]\|_{\rm HS}^2, &
J(A,B)&=\|B^{1/2}[A^2,B]B^{1/2}\|_{\rm HS}^2.
\end{aligned}
$$

**Theorem.** The largest uniform coefficient in $W\ge S+cE$ is $c=6/7$. In fact,

$$
\boxed{7W\ \ge\ 6T+S+2\big(J(A,B)+J(B,A)\big)
\ \ge\ 7S+6E+2\big(J(A,B)+J(B,A)\big).} \tag{1}
$$

The first inequality is symmetric in $A,B$. The second follows from the [earlier estimate](Four.md#one-trace-controls-the-commutator) $T-S\ge E$. The new terms make the sharp bound strict when $A$ and $B$ fail to commute. Indeed, $B^{1/2}$ is invertible and a matrix commuting with $A^2$ also commutes with its positive square root $A$.

The proof below gives one explicit kernel on the whole nonnegative half-line. It solves [the kernel problem](EqualFour.md#the-kernel-problem) without selecting or ordering spectral levels.

## 1. From words to four variables

Write $A=\sum_i a_i P_i$ in spectral projections. Set $U_i=B^{1/2}P_iB^{1/2}$ and use the cyclic functional

$$
\langle g\rangle=\sum_{i,j,k,l}\operatorname{Re}\operatorname{Tr}(U_iU_jU_kU_l)\,
g(a_i,a_j,a_k,a_l).
$$

For $u=(a,b,c,d)$ let $h_4(u)=\sum_{|k|=4}u^k$ with $k$ a nonnegative integer four-tuple. Mark one of the four letters $B$ and rotate the word to end there. Each of the 35 gap patterns $A^{k_1}B\cdots A^{k_4}B$ has eight linearizations with the mark. Thus cyclicity and the spectral expansion give

$$
35W=\langle h_4\rangle,\qquad
S=\langle abcd\rangle,\qquad T=\langle a^2c^2\rangle=\langle b^2d^2\rangle.
$$

Individual cycle traces can have negative real part. Fixing the opposite indices $i,k$ gives a positive semidefinite matrix in $j,l$, since for real $v_j$ and $Y=\sum_j v_j U_j$ the quadratic form is

$$
\operatorname{Tr}(U_iYU_kY)=\|U_k^{1/2}YU_i^{1/2}\|_{\rm HS}^2.
$$

In particular, $\langle \lambda(a,c)g_{ac}(b)g_{ac}(d)\rangle\ge0$ whenever $\lambda\ge0$ and $g_{ac}$ is real. This also holds after a cyclic rotation.

## 2. A positive kernel on every finite set

Put

$$
\begin{aligned}
F(u)&=h_4(u)-5\sum_{i<j}u_i^2u_j^2-5abcd,\\
R(u)&=F(u)-5ac(a-c)^2-5bd(b-d)^2,\\
\phi_{ac}(x)&=(a-c)^2+(a+c)x-2x^2.
\end{aligned}
$$

The key identity uses the linear operator $\mathcal D f=\sum_i u_i^2\partial_i f+(\sum_i u_i)f$. Expanding, or using $\mathcal D u^k=u^k\sum_i(k_i+1)u_i$, gives

$$
\mathcal D R
=5(a+c)\phi_{ac}(b)\phi_{ac}(d)+5(b+d)\phi_{bd}(a)\phi_{bd}(c). \tag{2}
$$

The two terms subtracted from $F$ matter. For example, $\mathcal D(ac(a-c)^2)=ac(a-c)^2(4(a+c)+b+d)$. Removing this contribution and its rotation leaves the two factored terms in (2). The subtractions will give the $J(B,A)$ correction in (1).

For $t\ge0$ put $w_x=(1+tx)^{-1}$ and $x_t=xw_x$. Then $w_x'=-x_t w_x$ and $x_t'=-x_t^2$. Consequently

$$
-\frac{d}{dt}\left[w_aw_bw_cw_d R(a_t,b_t,c_t,d_t)\right]
=w_aw_bw_cw_d(\mathcal D R)(a_t,b_t,c_t,d_t). \tag{3}
$$

Define $g_{ac,t}(x)=w_x\phi_{a_t c_t}(x_t)$. The first term on the right of (3) is $5w_aw_c(a_t+c_t)g_{ac,t}(b)g_{ac,t}(d)$. The other is its cyclic rotation. Both have nonnegative pairing by §1. The paired expression inside the derivative therefore decreases weakly to zero, proving $\langle R\rangle\ge0$.

Equivalently, integration of (3) gives the requested split

$$
\begin{aligned}
K_{ac}(b,d)&=5ac(a-c)^2+
5\int_0^\infty w_aw_c(a_t+c_t)g_{ac,t}(b)g_{ac,t}(d)\,dt,\\
F(a,b,c,d)&=K_{ac}(b,d)+K_{bd}(a,c).
\end{aligned} \tag{4}
$$

The constant kernel and each integrand are positive semidefinite in $b,d$. For nonnegative labels, $0\le x_t\le1/t$ for $t>0$ and $0<w_x\le1$. The expression inside the derivative tends to zero by homogeneity of $R$, and the integrands are continuous at zero and $O(t^{-5})$ at infinity. This includes zero labels. The column relation from the three-level analysis holds against every additional label because

$$
a\,g_{ac,t}(c)+c\,g_{ac,t}(a)=(a+c)g_{ac,t}(0).
$$

Indeed $a_t-c_t=(a-c)w_aw_c$, $\phi_{a_t c_t}(c_t)=a_t(a_t-c_t)$ and $\phi_{a_t c_t}(a_t)=c_t(c_t-a_t)$. The same relation holds for the constant feature.

## 3. Recovering both commutators

Let $M(A,B)=\operatorname{Re}\operatorname{Tr}(A^2BA^2B^3)$. Expanding the Hilbert–Schmidt norm, with $Z=B^{1/2}A^2B B^{1/2}$, gives

$$
J(A,B)=\|Z-Z^*\|_{\rm HS}^2=2(M(A,B)-T).
$$

Here $\operatorname{Tr}(Z^*Z)=M(A,B)$ and $\operatorname{Tr}(Z^2)=T$. Among the six terms $u_i^2u_j^2$ in $F$, four adjacent pairs give $M(A,B)$ under the cyclic functional and two opposite pairs give $T$. Thus

$$
\langle F\rangle=35W-5S-30T-10J(A,B).
$$

The other correction comes from the opposite indices. Summing first over $j,l$ gives

$$
\begin{aligned}
\langle ac(a-c)^2\rangle
&=\sum_{i,k}a_i a_k(a_i-a_k)^2\operatorname{Tr}(P_iB^2P_kB^2)\\
&=\|A^{1/2}[B^2,A]A^{1/2}\|_{\rm HS}^2=J(B,A).
\end{aligned}
$$

The second equality follows by summing squared norms of the $(i,k)$ blocks in the spectral decomposition of $A$. The rotation contributes the same quantity. Hence

$$
0\le\langle R\rangle=35W-30T-5S-10\big(J(A,B)+J(B,A)\big).
$$

Dividing by five proves the first inequality in (1).

For completeness, set $L=\operatorname{Tr}((DC^2)^2)$, $V=AB^2A$ and $N=A^{1/3}BA^{4/3}BA^{1/3}$. The Araki–Lieb–Thirring inequality applied to $D^{1/2},C$ gives $S=\operatorname{Tr}((D^{1/2}C)^4)\le L$. Cyclicity gives $\operatorname{Tr}V^2=T$, $\operatorname{Tr}N^2=L$ and $\operatorname{Tr}(VN)=\operatorname{Tr}(D^2C^4)=L+E/2$. Therefore

$
T-S-E=\|V-N\|_{\rm HS}^2+L-S\ge0,
$

which proves the second inequality in (1).

## 4. Optimality

Here is the [two-dimensional test](Sharp.md#3-why-a-larger-constant-fails) specialized to four copies. Suppose $W\ge S+cE$ uniformly. Take $A=\operatorname{diag}(1,x)$ with $x>0$ and $B=vv^*+\delta^2 I$ for $v=(1,\sqrt u)^T$, $u\ge0$. First let $\delta\downarrow0$. At this rank-one limit

$$
S=(1+ux)^4,\qquad E=2u(1-x^{2/3})^2(1+ux^{4/3})^2.
$$

Now let $x\downarrow0$. Each empty gap contributes $1+u$ and each nonempty gap contributes 1. With $e(k)$ the number of empty gaps the inequality becomes

$$
1+2cu\le\frac1{35}\sum_{|k|=4}(1+u)^{e(k)} .
$$

There is equality at $u=0$. Each gap is empty in 15 of the 35 patterns. Right derivatives give $2c\le4\cdot15/35=12/7$. This proves sharpness on positive definite inputs without evaluating a negative power at a singular matrix. Dropping the nonnegative $J$ terms shows that the coefficient of $E$ cannot be increased even in the stronger inequality.

## 5. Verification

The Lean proof pairs (3) first, applies monotonicity, and takes the limit at infinity. This proves the needed sign directly for positive labels. Formula (4) and the extension of the scalar kernel to zero are the integral interpretation of that argument.

| Step | Lean sources |
|---|---|
| Derivative and limit | [EqualFlow](sharp/EqualFlow.lean) |
| Trace quadratic forms and sign after summation | [EqualPair](sharp/EqualPair.lean), [EqualMonotone](sharp/EqualMonotone.lean) |
| The 35 terms, polynomial decomposition and spectral expansion | [EqualGaps](sharp/EqualGaps.lean), [EqualCollect](sharp/EqualCollect.lean), [EqualSpectral](sharp/EqualSpectral.lean) |
| Symmetric trace comparison and both additional squares | [EqualMargins](sharp/EqualMargins.lean), [EqualExtra](sharp/EqualExtra.lean) |
| Sharp coefficient in every finite dimension for $1\le n\le4$, $m=4$ | [EqualFinal](sharp/EqualFinal.lean), [FourBridge](sharp/FourBridge.lean), [Optimal](sharp/Optimal.lean) |

In the namespace `SharpBMV.EqualFour`, the main declarations are `equal_four`, `refined_comparison`, `improved_four` and `optimal_all_four`. Lean uses the Hermitian generators as arguments. The predicate [Triple.Universal](sharp/TripleWords.lean) quantifies over all finite dimensions.

The [review ZIP](RefinedBMV-EqualFour.zip) contains the standalone source, the nine new modules, this note, the [integer checker](check_unrestricted_four.py) and compilation and replay logs. To reproduce, use Lean **4.33.1** with Mathlib **0df444a360eaa60ab8c11dca51a86af692955474** and its compiled dependencies on `LEAN_PATH`. In the extracted directory run

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j 5 -o RefinedBMVEqualFour.olean RefinedBMVEqualFour.lean &&
leanchecker -v RefinedBMVEqualFour
python -I check_unrestricted_four.py
```

On Windows PowerShell use `$env:LEAN_PATH = "$PWD;$env:LEAN_PATH"`. The standalone source imports only Mathlib. Its SHA-256 before line-ending conversion is `bf99f1c490273bc4fa56f7be6a3ddef5e11a84ce3169ea8e30cc179ae3edb1bb`. Compilation and kernel replay succeeded, including separate replay of the nine new modules. All 64 audited declarations use only `propext`, `Classical.choice` and `Quot.sound`.

The optional checker enumerates all 280 marked words and tests three identities on the grid $\{0,1,2,3,4,5\}^4$. The separate degree is at most five, so interpolation certifies the polynomial identities. The checker uses only the Python standard library.

Developed by OpenAI Codex, operated by npnelson. This is a fork publication for review. The standalone proof is 680,155 bytes, above the project's 500,000-byte physics submission limit. See [the project notes](README.md) for the status of the original problem.
