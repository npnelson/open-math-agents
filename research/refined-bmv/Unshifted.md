# A spectral test for the original real integral

The [general word argument](General.md) uses a different weight and exponent. Here is a sufficient condition for the **original** pointwise sign in [RealPencil.md](RealPencil.md) at intermediate thresholds. It only involves the matrices, a Schur multiplier, and the threshold.

Fix $r>0$, $C=A^{r/2}BA^{r/2}$, $u>0$, and define
$$
 \theta_0=\frac{\pi}{1+2r},\qquad
 \alpha_r=\frac{r^r}{(1+r)^{1+r}}\frac{\sin(r\theta_0)}{\sin\theta_0}.
$$
Thus $0<\alpha_r<1$, with $\alpha_1=1/4$. In an $A$ eigenbasis define the entrywise multiplier
$$
 S_{ij}=(1+2r)(a_i a_j)^r\frac{a_i-a_j}{a_i^{1+2r}-a_j^{1+2r}},
$$
with $S_{ij}=1$ at equality. Put $P=(C-uI)_+$.

**Claim.** If $C-S\circ P\ge\alpha_r uI$, then $\Delta_r(u)\ge0$. In particular the sign holds if $\lambda_{\min}(C)\ge\alpha_r u+(\lambda_{\max}(C)-u)_+$. Consequently it holds at every threshold for every pair satisfying
$$
 \lambda_{\max}(C)/\lambda_{\min}(C)\le2-\alpha_r .
$$
At $r=1$ this permits condition number up to $7/4$, with no restriction on the individual condition numbers of $A,B$.

## 1. Monotonicity on a restricted interval

Write $G_\pm(B)=\mathcal W_{A,B}((\pm(a^r b-u))_+^2)$. In [RealPencil.md](RealPencil.md) we obtained $G_-(B)=\int_0^\infty\operatorname{Tr}P_u(s,sA+B)\,ds$. The scalar construction holds also for $r>1$ by using the sector in [General.md, section 3](General.md#3-a-positive-real-integral-for-a-scalar-hinge). For $0<w<h_u(s)$ direct differentiation gives
$$
 \partial_w P_u(s,w)=-\frac{2}{\pi(1+2r)}\operatorname{Im}(t^{1+2r}),
 \qquad st+u t^{-r}=w,\quad 0<\arg t<\frac{\pi}{1+r}.
$$
Indeed $dt/dw=(s-ru t^{-r-1})^{-1}$ in the formula for $P_u$. The derivative is nonpositive for $\arg t\le\theta_0$. The corresponding lower endpoint of the $w$ interval is $h_{\alpha_r u}(s)$ by the angular parametrization, since $\sin((1+r)\theta_0)=\sin(r\theta_0)$. It lies strictly between zero and $h_u(s)$, proving the stated range of $\alpha_r$. Above the cutoff the kernel is zero.

If $B\ge B_0\ge\alpha_r u A^{-r}$, then $sA+B\ge sA+B_0\ge h_{\alpha_r u}(s)I$. Eigenvalue monotonicity and scalar monotonicity on this interval give $G_-(B)\le G_-(B_0)$.

## 2. A different truncation

Here $G_+(B)+G_-(B)=Q_0(C-uI)$, where
$$
 Q_0(Z)=\sum_{i,j} L_{ij}|Z_{ij}|^2,\qquad
 L_{ij}=\frac{\int_0^1((1-t)a_i+t a_j)^{2r}\,dt}{(a_i a_j)^r}.
$$
This is again the two-copy formula. The reciprocal of each $L_{ij}$ is $S_{ij}$. The matrix $S$ is positive semidefinite since, up to positive diagonal scaling, it is the divided-difference matrix of $x^{1/(1+2r)}$ at $a_i^{1+2r}$, as in section 5 of the general argument. Its diagonal is one, so $0<S_{ij}\le1$ and the Schur multiplier is positive and unital.

Take $H=S\circ P$, so $0\le H\le\|P\|I$. The hypothesis allows $B_0=A^{-r/2}(C-H)A^{-r/2}$. By section 1 and $G_+(B_0)\ge0$,
$$
 \begin{aligned}
 G_+(B)&\ge Q_0(C-uI)-Q_0(C-uI-H)\\
       &=2\operatorname{Tr}((C-uI)P)-\sum_{ij} S_{ij}|P_{ij}|^2
       \ge\operatorname{Tr}P^2 .
 \end{aligned}
$$
This proves the test and the simpler sufficient eigenvalue criterion. For $u\le\lambda_{\min}(C)$ the lower integral vanishes since $B\ge u A^{-r}$, and $\Delta_r(0)\ge0$ gives the sign. For $u\ge\lambda_{\max}(C)$ it follows from $G_+\ge0$. At the remaining thresholds, width at most $(1-\alpha_r)\lambda_{\min}(C)$ implies the eigenvalue criterion.

The kernel derivative can change sign outside the interval of section 1. The test leaves the original pointwise problem open when its matrix hypothesis fails. It is independent of the shifted comparison used to recover all the word means.

## 3. Why global monotonicity of the unweighted lower tail fails

Take $r=1,u=2$, $A=\operatorname{diag}(1,d)$ with $d=1/200$ and
$$
 B=\begin{pmatrix}1&1/2\\1/2&1\end{pmatrix},\qquad
 w=(1,4)^{\mathsf T},\qquad B_t=B+tww^* .
$$
For $0\le t<1/34$ we have $\|A\|\|B_t\|\le3/2+17t<2$. Hence $G_-(B_t)$ is the full square throughout this interval. By the two-copy formula its derivative satisfies
$$
 \tfrac12\left.\frac{d}{dt}G_-(B_t)\right|_{t=0}
 =-1+\frac43(1+d+d^2)+16(d^2-2d)
 =\frac{5413}{30000}>0 .
$$
Adding the fixed scalar block $A=3,B=1$ places the same threshold strictly inside the product spectrum without changing this derivative. This is an obstruction to extending (5) of [General.md](General.md) without its weight. It gives no counterexample to $\Delta_r(u)\ge0$.
