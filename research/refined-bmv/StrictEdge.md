# The upper edge and the stronger eventual comparison

Fix finite positive definite $A,B$ and put the smaller count first. Write $0<r\le1$, $C_r=A^{r/2}BA^{r/2}$. Use the support $S$ of [AllLongWords.md, section 1](AllLongWords.md#1-a-compact-set-controlling-the-exponential-rate), including the pinched points, and set
$$
 U_r=\max_{(a,b)\in S} a^r b,\qquad L_r=\lambda_{\max}(C_r).
$$
Throughout the proof remove common eigenvectors first. They contribute equality at every threshold and count. Assume a nonempty block is left, and compute $S,U_r,L_r$ on this block.

**Written results.** We have $L_r<U_r$ for every $0<r\le1$. Thus the [planar gap](RealPencil.md#2-the-matrix-identity) is strictly positive at the top eigenvalue of the comparator. Combining this with [RareTails.md](RareTails.md) bounds the region where a failure could occur away from both ratio zero and the upper and lower threshold edges. It also proves the stronger product comparison for every sufficiently long word at a fixed pair.

## 1. Strictness from the second coefficient of the inverse

The [inverse argument](AllLongWords.md#3-a-matrix-inequality-from-the-inverse) gives $T=U_r A^{-r}-B\ge0$. To handle equality, let $c>U_r$ and use that argument with $f_c(x)=c x^{-r}$ (so $c$ here is the coefficient of the power). It gives a holomorphic matrix $X_c(z)$ for $\operatorname{Im}z>0$, with $\operatorname{Im}X_c(z)\ge0$ and $X_c(\infty)=A$. Near infinity, write $t=1/z$ and $Y_c(t)=X_c(1/t)$. Then
$$ Y_c(t)+t f_c(Y_c(t))=A+tB,\quad Y_c(0)=A. $$

This equation admits a unique local analytic solution near $Y=A,t=0,c=U_r$, **including at $c=U_r$**, by the finite-dimensional implicit function theorem. The matrix power is analytic there by contour calculus and the derivative with respect to $Y$ at $t=0$ is the identity. Hence there is a common disk for $t$ and a common neighborhood of the limiting coefficient. For real $c>U_r$ sufficiently close to $U_r$ this solution agrees with $X_c(1/t)$ on the lower half of that disk, first near zero by uniqueness and then everywhere there by analytic continuation. For real $t$ it is Hermitian by uniqueness under adjoint.

Taking $c\downarrow U_r$ now gives $\operatorname{Im}Y_{U_r}(t)\ge0$ for small $\operatorname{Im}t<0$ in the disk. In particular on a real interval about zero,
$$ Y'_{U_r}(s)\le0, $$
by dividing $\operatorname{Im}Y_{U_r}(s-i\epsilon)$ by $\epsilon$ and taking the limit. With $f(x)=U_r x^{-r}$ the Taylor expansion is
$$
 Y_{U_r}(t)=A-tT+t^2 Df_A[T]+O(t^3).
$$
For $v\in\ker T$ the scalar derivative $\langle v,Y'_{U_r}(s)v\rangle$ attains its maximum zero at the interior point $s=0$. Hence $\langle v,Df_A[T]v\rangle=0$.

Use $f(x)=\int_0^\infty(x+l)^{-1}\,d\nu(l)$, with $\nu=U_r\delta_0$ for $r=1$, and $d\nu(l)=U_r\sin(\pi r)l^{-r}\,dl/\pi$ for $0<r<1$. The derivative of the inverse gives
$$
 0=-\langle v,Df_A[T]v\rangle
 =\int_0^\infty \|T^{1/2}(A+lI)^{-1}v\|^2\,d\nu(l).
$$
The integrand is continuous and nonnegative. At $r=1$ the point mass gives $A^{-1}v\in\ker T$ directly. For $r<1$ the density is positive on the entire positive line, so take the limit $l\downarrow0$ for the same conclusion. Thus the kernel is invariant under $A^{-1}$. Any nonzero kernel contains an eigenvector of $A$, necessarily also an eigenvector of $B=f(A)-T$. This is impossible on the remaining block. Therefore $T>0$, giving $L_r<U_r$ by congruence.

## 2. Where a planar failure could occur

On this block $\Delta_r(L_r)>0$: the trace term vanishes and the strict support inequality leaves either a pinched atom above $L_r$ or positive planar mass above it. The same reasoning gives $\Delta_r(u)>0$ for $L_r\le u<U_r$, and $\Delta_r(u)=0$ for $u\ge U_r$. At zero the explicit two-letter formula of [RealPencil.md](RealPencil.md#2-the-matrix-identity) gives $\Delta_r(0)>0$ because the block is noncommuting.

By [RareTails.md](RareTails.md) take $\eta>0$ excluding all failures with $0<r<\eta$. On $[\eta,1]$ the gap is jointly continuous in $r,u$ by the density formula and bounded convergence off threshold graphs, and $L_r$ is continuous. Compactness gives $\epsilon>0$ such that any negative gap would require
$$
 \eta\le r\le1,\qquad \epsilon<u<L_r-\epsilon.
$$
The constants depend on the matrices. This reduction does not control the sign inside the displayed region.

## 3. All sufficiently long words compared with the product

For a fixed original noncommuting pair and $1\le n\le m$, we have
$$
 \mathcal A_{n,m}>\operatorname{Tr}(A^{n/(2m)} B A^{n/(2m)})^m
 \quad\text{whenever } n+m\ge N(A,B)
$$
for some finite $N(A,B)$. Indeed for $n/m<\eta$ use the planar comparison and the [layer formula](RealPencil.md#3-exact-scope), with strictness from the positive gap at zero and continuity. Otherwise if a sequence with $m\to\infty$ violated the claim, take a subsequence with $n/m\to r\in[\eta,1]$. Work on the block without common eigenvectors. The $m$th root of the mean tends to $U_r$ by the positive integral formula, since every neighborhood of a maximizing point has positive mass for the atoms plus the density, and the extra factors $m(m-1)y^{-2}$ have $m$th root tending uniformly to one. The $m$th root of the trace tends to $L_r$, contradicting section 1.

Swap matrices for $m<n$, so the exponent in the product is always at most one. Take the larger of the two length bounds. The commuting case gives equality throughout. This improves the comparator in [AllLongWords.md](AllLongWords.md), with the same limitation that the length threshold depends on the input pair.
