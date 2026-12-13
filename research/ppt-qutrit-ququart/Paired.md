# Two conditional vectors and a test on the remainder

We study positive operators on $\mathbb C^3\otimes\mathbb C^4$. The goal is a decomposition into projectors of Schmidt rank at most two. The [quotient result](Quotient.md) discards one direction and loses some correlations. Here the two selected vectors and the remainder sum **exactly** to the original state. The sufficient condition is positivity of the partial transpose on the projected remainder.

**Results for review.**

- If $\ker R$ has no nonzero product, two suitable conditional vectors always exist. They have Schmidt rank at most two, and we can subtract both projectors with explicit weights while keeping a positive semidefinite remainder of rank $\operatorname{rank}R-2$. This part needs no PPT assumption.
- One six-by-six partial-transpose check on the remainder suffices to certify Schmidt number at most two for $R$. We give a formula for the difference between this check and the Schur complement of the original partial transpose.
- The check succeeds on open neighborhoods of three earlier examples. In one, the **specific two-row projection used is entangled before subtraction**. Thus this procedure can succeed on a projection that fails the direct separability test.
- Pairs making the correction singular always exist. On a particular separable state, every such pair fails. The unrestricted choice succeeds on that same state.

**Update.** [Boundary](Boundary.md) exhibits a separable input on which every pair fails. These are conditional vectors of the original state, a different use of two vectors from the [kernel exclusion problem](TwoRelations.md).

## 1. Keeping all the correlations

Use row-major reshaping. Write
$$
 R_{a,c}=(a^*\otimes I_4)R(c\otimes I_4).
$$
Choose nonzero $x,y,u,v\in\mathbb C^3$ and $b\in\mathbb C^4$ satisfying
$$
 R_{u,x}b=0,\qquad R_{v,y}b=0,\qquad b^*R_{x,y}b=0. \tag{1}
$$
We call this the paired choice. Put
$$
 p=x\otimes b,\qquad q=y\otimes b,\qquad
 f=Rp,\quad g=Rq,\qquad d=p^*Rp,\quad e=q^*Rq .
$$
The two denominators are positive by the kernel hypothesis. The first two equations of (1) are left annihilators of the three-by-four matrices of $f,g$. The last equation gives $p^*Rq=0$, so $x,y$ are independent. Define
$$
 D=R-\frac{ff^*}{d}-\frac{gg^*}{e}. \tag{2}
$$
Writing $R=FF^*$ with independent columns shows that $D$ is obtained by inserting the orthogonal projector off $F^*p,F^*q$ between $F$ and $F^*$. These two vectors are nonzero and orthogonal. This proves the positivity and rank claim, with $Dp=Dq=0$.

Let $A$ have rows $x^*,y^*$ and let $C$ be any rank-three map with kernel $\mathbb C b$. Compute
$$
 S=(A\otimes C)D(A\otimes C)^*.
$$
**Sufficient test.** If $S^\Gamma\succeq0$, then $R$ has Schmidt number at most two. The test is independent of the basis of output coordinates chosen for $C$.

Indeed $S$ is separable by the [two-by-three PPT criterion](https://arxiv.org/abs/quant-ph/9605038). The compression $M=(A\otimes I)D(A\otimes I)^*$ is supported on $\mathbb C^2\otimes b^\perp$ since $Dp=Dq=0$. On this support the column change by $C$ is invertible, so $M$ is separable as well. To see the lift directly, write $L=A\otimes I$. Lift each product vector $w$ in a decomposition of $M$ to $DL^*M^+w$, where $M^+$ is the Moore–Penrose inverse. Its projection is $w$, so its full matrix has rank at most two. The positive remainder $D-DL^*M^+LD$ is supported on $\ker L$, which has only one first-party direction. This proves the claim by adding back the two terms of (2). See also the [compression principle](TenPlanes.md).

## 2. Why the equations always have solutions

Fix **any** projective line of choices for $[x]$ and **any** projective plane of choices for $[b]$. Keep $[y],[u],[v]$ unrestricted in $\mathbb{CP}^2$. The parameter space has complex dimension nine. Denote the respective hyperplane classes for $x,y,u,v,b$ by $X,Y,U,V,B$.

A scalar expression linear in a homogeneous vector has hyperplane class $+1$ in that variable, and one linear in its conjugate has class $-1$. In bundle terms these are the dual tautological line and its conjugate. Thus the nine scalar equations (1) give a smooth section with top Chern class
$$
 (X-U+B)^4(Y-V+B)^4(Y-X).
$$
The $b$ in the last equation occurs both conjugated and unconjugated, giving zero net class. By the [product formula and Euler class obstruction](https://math.stanford.edu/~ralph/fiber.pdf), a nonzero integral forces a zero. The coefficient of $XY^2U^2V^2B^2$ is
$$
 36[XY^2B^2](X+B)^2(Y+B)^2(Y-X)=108.
$$
This proves existence. It does not count distinct solutions in a nontransverse family.

There is also a **triangular choice**, obtained by imposing $v=x$. The two vector equations become
$$
 R_{u,x}b=0,\qquad R_{x,y}b=0 . \tag{3}
$$
The scalar condition follows. Leave $x,y,u$ unrestricted and again restrict $b$ to a projective plane. The top Chern number is
$$
 [X^2Y^2U^2B^2](X-U+B)^4(Y-X+B)^4
 =36[X^2B^2](X+B)^2(B-X)^2=-72 .
$$
Thus (3) also always has solutions. Neither topological argument decides the sign of the residual partial transpose.

## 3. The remaining matrix inequality

Take $R$ PPT and fix a pair (1). For this calculation compress to the rows $x^*,y^*$, scale them by $d^{-1/2},e^{-1/2}$ and take $b$ as the first column direction. One may normalize $b$ to unit length first. Group the compressed state by columns so the blocks are two-by-two. Its $00$ block is $I_2$. Write $M_j$ for the $j0$ block, $j=1,2,3$, and $Q_{jk}$ for the lower blocks. Use transpose on the column party here, which is equivalent for positivity to transpose on the row party by full transposition.

The Schur complement for the original partial transpose is
$$
 A_{jk}=Q_{kj}-M_j^* M_k,\qquad A\succeq0 .
$$
In these coordinates the subtraction in (2) takes the ordinary Schur complement and zeros the first block row and column. Thus the partial transpose of the remaining three-column state has blocks
$$
 G_{jk}=Q_{kj}-M_k M_j^*=A_{jk}+M_j^*M_k-M_kM_j^* . \tag{4}
$$
The correction need not be positive. For a compact expression use the standard Pauli matrices $\sigma_i$ and write $M_j=\alpha_j I+\sum_i Z_{ij}\sigma_i$. With $P=[\sigma_1\ \sigma_2\ \sigma_3]$,
$$
 G=A+2(Z\otimes I_2)^*(P^*P-I_6)(Z\otimes I_2).
$$
Indeed $[\sigma_i,\sigma_j]=2(\sigma_i\sigma_j-\delta_{ij}I)$. The middle matrix $2(P^*P-I_6)$ has eigenvalues $4,4,-2,-2,-2,-2$ since $PP^*=3I_2$. For a particular input the sufficient problem is to choose a pair for which $A$ compensates the negative part in (4). If all $M_j$ commute with all $M_k^*$ the correction vanishes, but that property cannot be assumed.


### A singular correction can always be arranged

Put
$$
 \Delta=\det[\,R_{x,x}b,\ R_{y,x}b,\ R_{x,y}b,\ R_{y,y}b\,].
$$
At a solution of (1), $\Delta=0$ exactly when $\det Z=0$. Indeed, after the invertible normalizations in this section, the four contraction columns are the entries of the four blocks $I_2,M_1,M_2,M_3$ read down the column index. Their dependence is equivalent to dependence of the traceless parts of the last three blocks. Thus $\Delta=0$ also characterizes singularity of the correction in (4). It includes every triangular choice.

One may impose $\Delta=0$ in addition to (1) if the column $b$ is now unrestricted in $\mathbb{CP}^3$. In every determinant term the phases of $x,y$ cancel, and there are four factors of $b$. The extra line bundle has first Chern class $4B$. Keeping $[x]$ on any projective line, the top Chern number is now
$$
 [XY^2U^2V^2B^3]\,4B(X-U+B)^4(Y-V+B)^4(Y-X)=432.
$$
As with (3), the lower rank does not ensure the sign.

## 4. A separable state defeating every singular correction

Let $(Nh)_{ij}=h_{i+j}$ in matrix form, starting at zero. Use the [Hankel state](TenPlanes.md)
$$
 R_0=N\operatorname{diag}(10,2,1,1,2,10)N^* .
$$
It is separable with positive definite partial transpose and no product in its kernel. We first show that **all** solutions of (3) fail the residual test on $R_0$, then prove this for every pair with $\Delta=0$. Section 5 verifies a passing pair for (1) on this very state.

As in the earlier common-kernel argument, identify row vectors of coefficients with binary quadratics, four-vectors with binary cubics, and use the invariant quintic inner product with monomial weights $10/\binom 5j$. Then
$$
 \langle a\otimes c,R_0(d\otimes b)\rangle=\langle ac,db\rangle_5.
$$
The weights come from the symmetric tensor inner product up to scale. Hence a common unitary change of the two polynomial variables preserves (3) and the sign test by invertible local changes of coordinates. More explicitly, the induced maps $T_2,T_3$ on the input coefficients satisfy $(T_2\otimes T_3)^*R_0(T_2\otimes T_3)=R_0$. Changing $p,q$ accordingly transforms $D$ by the inverse adjoint congruence, so the corresponding two-row states are related by an invertible column filter.

For a quadratic $x=\ell_1\ell_2$ choose linear forms $m_i$ orthogonal to $\ell_i$ in the two-dimensional coefficient space. When the factors are distinct the orthogonal complement of $x$ times all cubics is spanned by $m_1^5,m_2^5$. When $x=\ell^2$ it consists of the quintics divisible by $m^4$. These descriptions follow by evaluation at the conjugate coefficients of $m_i$ and, for a double root, first derivatives, or by unitary reduction in the repeated case. In either case the complement has dimension two. A combination of two independent fifth powers with both coefficients nonzero has five distinct roots on a generalized circle, since in the coordinate $m_1/m_2$ it solves a nonzero fifth-power equation.

By (3), $yb$ belongs to the complement determined by $x$, and $xb$ belongs to that determined by $u$.

1. If $x=\ell^2$, then $b$ is divisible by $m^2$. The quintic $xb$ has two different repeated roots, so neither description of the complement for $u$ is possible.
2. Suppose $x$ has distinct factors and $yb$ is not a pure power. Then $b$ has three distinct roots. Hence $xb$ cannot contain a fourth power and cannot be a pure power. Both quintics must have five distinct roots on generalized circles. The circles share the three roots of $b$, so coincide. Thus the two roots of $x$ are on the circle $|m_1/m_2|=\text{constant}$. For unit factors the two moduli there are $s$ and $1/s$ with $s=|\langle\ell_1,\ell_2\rangle|<1$, including zero and infinity when $s=0$. This is impossible.
3. Therefore $yb$ is proportional to some $m_i^5$, with $b$ proportional to $m_i^3$ and $y$ to $m_i^2$. The triple factor in $xb$ forces a fourth power. Thus $m_i$ divides $x$, whose two factors are consequently orthogonal.

Up to the above coordinate changes and nonzero scalings, we have $x=e_1,y=e_0,b=e_0$. Equation (2) leaves
$$
 D=N\operatorname{diag}(0,0,1,1,2,10)N^* .
$$
Retaining the rows in order $1,0$ and columns $1,2,3$, the first partial transpose has principal submatrix $\begin{pmatrix}1&1\\1&0\end{pmatrix}$ on zero-based indices $1,3$. Its determinant is $-1$.

**All singular corrections fail.** We now weaken (3) to (1) and $\Delta=0$. Assume neither off-diagonal contraction vanishes, since otherwise we can interchange the two rows if necessary and use the preceding triangular case. For each of $d=x,y$, the vectors $R_{x,d}b,R_{y,d}b$ are independent. Indeed the off-diagonal one is nonzero and orthogonal to $b$, whereas the diagonal one has positive pairing with $b$.

The quintics $xb,yb$ each belong to a complement of the type described above by (1). If either has a repeated root it has a factor $m^4$. Then $m^2$ divides $b$, so the other quintic must also have a factor $m^4$. If $b$ had any other factor, their common divisibility by $m^4$ and that factor would make them proportional. Hence $b$ is proportional to $m^3$ and $x,y$ span $m$ times all linear forms. This gives the very same subtraction and row plane as in the triangular case after a unitary change of variables. Indeed (2) projects off the span of $F^*p,F^*q$, independent of the orthogonal basis chosen there. An invertible change of row basis preserves the sign of the test.

Otherwise each quintic is a sum of two fifth powers with nonzero coefficients and independent underlying linear forms. If the forms for $db$ are $m,n$, the contractions $R_{a,d}b$ are in the span of $m^3,n^3$. This follows by contracting each fifth power against $a$ in the invariant inner product, leaving the cubic evaluation functional. By the independence above, the two contractions span exactly that plane. Cubes of four pairwise nonproportional linear forms are independent by the Vandermonde determinant. Thus $\Delta=0$ forces the two pairs of linear forms to share a projective direction.

Write the two quintics as combinations of $m^5,n^5$ and $m^5,l^5$ respectively. The three distinct roots of $b$ have finite, distinct coordinates $t=n/m$ and satisfy both $|t|=\text{constant}$ and $|a t+c|=\text{constant}$, where $l=a n+c m$ with $a\ne0$. Two circles with three common points coincide, hence $c=0$. The two independent quintics would then span $m^5,n^5$, impossible since both are divisible by $b$. This exhausts the cases.

Failure of all singular choices persists near $R_0$. Otherwise take unit representatives of passing singular choices along a converging sequence of states and pass to a subsequence on the compact parameter spaces. Conditions (1) and $\Delta=0$ pass to the limit. The denominators stay positive and PPT of the two-row remainder is closed, giving a passing singular choice at $R_0$.

## 5. Exact existence certificates for the paired choice

The [checker](verify_pair.py) with [integer data](pair_data.py) proves the following strict results. The lower bounds on the eigenvalues of $S^\Gamma$ use the coordinates and scales specified below.

| State | Ranks of the state and its partial transpose | Lower bound |
|---|---|---:|
| $R_0$ above | $(6,12)$ | $0.0005$ |
| [Extreme Hankel state](TwoVectors.md) | $(6,10)$ | $0.05$ |
| [Mixed-row example](MixedRows.md), divided by $4\,000\,000$ | $(6,12)$ | $0.0005$ |

All three pairs have $|\Delta|>0.00007$ and two nonzero off-diagonal columns $R_{x,y}b$ and $R_{y,x}b$. Both selected vectors have Schmidt rank exactly two. The checks apply to the **original states**, with no added projector. Earlier proofs already gave Schmidt-number bounds for them. What is established here is that this procedure works, including on a projection that is itself entangled.

### Enclosing the roots

The variables in order are $x,y,u,v,b$, a total of sixteen complex entries. The list of 32 real coordinates consists of their real parts followed by their imaginary parts. The data specify centers with denominator $10^{28}$, and 18 active real coordinates. Freeze the others at the centers. Let $F$ denote the 18 real equations in (1), ordered by real parts followed by imaginary parts.

Let $c$ be the active center and $J$ a fixed dyadic approximation of the inverse midpoint Jacobian there. On the closed maximum-norm box $B$ of radius $10^{-18}$ the checker proves
$$
 \|JF(c)\|_\infty<4\cdot10^{-19},\qquad
 \sup_{t\in B}\|I-JF'(t)\|_\infty<0.4.
$$
The derivatives by symmetric differences of step one are exact polynomial identities because the degree in each real variable separately is at most two. The interval computation encloses all evaluations with outward rounding. The map $t\mapsto t-JF(t)$ is a contraction into the box, and $JF'(t)$ is invertible. Consequently there is an actual root and the selected real derivative is nonsingular there.

For $C$, choose the index $k=2,3,1$ respectively, with zero-based numbering. Its three rows are $e_i^T-(b_i/b_k)e_k^T$ for $i\ne k$ in increasing order. The code bounds the two denominators away from zero, verifies nonzero two-by-two minors of the lifts, and checks positive leading principal minors after subtracting the tabulated multiple of the identity from $S^\Gamma$. The true matrices are Hermitian, so the signs of the real parts of the enclosed determinants suffice. Nonsingularity of the selected Jacobian and the strict signs imply persistence by the real implicit function theorem under small Hermitian perturbations of the state. This gives open neighborhoods relative to positive semidefinite inputs and in particular relative to PPT inputs, without an explicit radius.

### The chosen projection of the mixed-row example is entangled

Here $M_0=(A\otimes I_4)R(A\otimes I_4)^*$ **before** (2). The integer data give Hermitian $W,Y,Z$ in the packing of [the mixed-row verification](verify_mixed.py). Write
$$
 U=\begin{pmatrix}1&0&0\\0&1&0\\0&1&0\\0&0&1\end{pmatrix}\otimes I_4,\qquad
 G=U^*(I_2\otimes W-Z^{\Gamma_{2,8}})U-Y^{\Gamma_{3,4}},
$$
where the subscript specifies the two factor dimensions and the transpose is on the first. Exact integer arithmetic verifies $Y,Z,G\succ0$. For any product $a\otimes d$ let $s=(a_0^2,a_0a_1,a_1^2)^T\otimes d$. Then $Us=a\otimes a\otimes d$, and
$$
 \|a\|^2\langle a\otimes d,W(a\otimes d)\rangle
 = s^*Gs + (Us)^* Z^{\Gamma_{2,8}} (Us) + s^*Y^{\Gamma_{3,4}}s\ge0 .
$$
The last two terms use partial conjugation of product vectors. Yet the interval pairing at the enclosed root satisfies $\operatorname{tr}(WM_0)<-1184000$ in the supplied unnormalized scales. This proves entanglement of this projection. It makes no assertion about all other two-row projections.

## Reproduction and limitations

With assertions enabled, Python, NumPy, SymPy and python-flint, run `python -B verify_pair.py` in this directory. Keep `pair_data.py`, `mixed_data.py` and `verify_mixed.py` alongside it. The centers came from numerical root searches and local optimization. A semidefinite optimization suggested the witness, which was rounded with strict slack. No numerical optimizer is used by the verifier. For checks on the input states themselves see the earlier notes linked in the table.

The calculations certify examples, Chern polynomial coefficients and block identities. The topological existence argument, classification of singular choices and neighborhood extension are written proofs for independent review. No Lean verification or priority claim is made. The [later example](Boundary.md) proves that (4) can fail for all pairs on one input. This failure does not imply Schmidt number three.
