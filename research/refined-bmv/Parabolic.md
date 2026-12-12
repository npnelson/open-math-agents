# A sharp comparison for parabolic thresholds

The [real pencil problem](RealPencil.md) uses thresholds $a^r b>u$. Here is a related comparison for **all parabolic thresholds**, valid in any finite dimension. Projective changes of variables give weighted tests on $ab>u$ and a lower bound for every finite word mean. The trace bound by itself falls short of the exponential target, as proved in [Averaging.md](Averaging.md).

## 1. A positive error with an exact integral

For arbitrary complex Hermitian matrices $X,Y$ use the functional
$$
 \mathcal W_{X,Y}(g)=\sum_i g(x_i,y_i)+\int g_{yy}(x,y)\,d\zeta_{X,Y}(x,y)
$$
of [Dinh, Le and Vuong, Theorem 3.1](https://arxiv.org/html/2610.31851v1#S3). Here $x_i$ are the eigenvalues of $X$ and the corresponding $y_i$ come from compressing $Y$ to those eigenspaces. It satisfies $\mathcal W(h(l(x,y)))=\operatorname{Tr}h(l(X,Y))$ for affine $l$ and smooth $h$. Polarization gives the normalized word means on monomials, and hence affine covariance on polynomials. Approximation with two derivatives gives affine covariance on smooth functions on a neighborhood of the relevant compact rectangles. One can first extend smoothly with a cutoff, convolve with a narrow Gaussian and use Taylor polynomials of the convolution. For squared hinges used below, smooth the scalar hinge, with bounded second derivatives, and pass to the limit off the threshold curve by absolute continuity of the planar measures.

**Theorem (written proof).** Put $D=Y-X^2$. Then
$$
 E_{X,Y}(z)=\mathcal W_{X,Y}\big((y-x^2-z)_+^2\big)-\operatorname{Tr}(D-zI)_+^2
 \ \ge0\qquad(z\in\mathbb R),\qquad
 \int_\mathbb R E_{X,Y}(z)\,dz=\frac{\|[X,Y]\|_{\rm HS}^2}{6}.
$$
In particular this gives the same sign with $x^2$ replaced by any convex quadratic by scaling and shear, and with the positive part raised to any real power $k\ge2$ by integrating in $z$ with positive weights.

**Proof.** Because there is at most one $Y$ in the mixed term,
$$
 \mathcal W_{X,Y}\big((y-x^2-z)^2\big)=\operatorname{Tr}(D-zI)^2 .
$$
Put $V=zI-D$. The elementary integral of $(c-t^2)_+^{3/2}$ over $t\in\mathbb R$ is $3\pi c_+^2/8$. Hence
$$
 \mathcal W_{X,Y}\big((z+x^2-y)_+^2\big)
 =\frac8{3\pi}\int_\mathbb R\operatorname{Tr}\big(V-(pI-X)^2\big)_+^{3/2}\,dp. \tag{1}
$$
Indeed $V-(pI-X)^2=(z-p^2)I+2pX-Y$ is affine. To justify using the projection formula, smooth the entire scalar identity in $z$ with a compactly supported approximate identity. Only a compact range of $p$ enters on a fixed spectral rectangle, also after smoothing. Now pass to the limit by bounded convergence on the trace side and on the pinching side as above.

The last integral is at most $3\pi\operatorname{Tr} V_+^2/8$. For completeness, this is the constant-coefficient consequence of the sharp matrix [Lieb–Thirring inequality of Laptev and Weidl, (2.10)](https://arxiv.org/pdf/math-ph/9903007). First replace $V$ by $V_+$ by eigenvalue monotonicity. On $[0,L]$ with Dirichlet boundary consider
$$
 (-i\,d/dx-X)^2-V_+ .
$$
Multiplication by $e^{ixX}$ transforms the quadratic form to the ordinary kinetic energy minus the potential $e^{-ixX}V_+ e^{ixX}$. Extend the potential by zero to the line. The min-max principle by zero extension of Dirichlet functions and the sharp whole-line inequality bound the sum of the $3/2$ powers of the absolute negative eigenvalues by $(3/16)L\operatorname{Tr}V_+^2$. For the original constant-coefficient problem the periodic form domain contains the Dirichlet one with codimension $d$, the matrix dimension. Thus interlacing increases this sum by at most $d\|V_+\|^{3/2}$. Periodic Fourier modes give the matrices $(2\pi j I/L-X)^2-V_+$ for $j\in\mathbb Z$. Divide by $L$ and let $L\to\infty$. The continuous compactly supported Riemann sum gives $dp/(2\pi)$, proving the bound.

Subtract (1) from the full square identity. This gives $E\ge0$. The error has compact support because of the same identity for low thresholds and vanishing for high ones. Its integral is one third of the gap on $(y-x^2)^3$, by integrating from a common sufficiently low threshold and cancelling all lower moments. In that cube only $-3x^2y^2$ gives a discrepancy. Explicitly
$$
 \mathcal W(x^2y^2)=\frac23\operatorname{Tr}X^2Y^2+\frac13\operatorname{Tr}XYXY
 =\operatorname{Tr} X^2Y^2-\frac16\|[X,Y]\|_{\rm HS}^2.
$$
This proves the mass formula. For $k>2$ the positive weight to pass from squares to power $k$ at threshold $z$ is $(k-2)(k-1)k\,t^{k-3}/2$ applied at thresholds $z+t$ for $t>0$.

## 2. Projective covariance

Let $L,M,N$ be real affine forms, with $L$ strictly positive on the spectral rectangle of $A,B$. Use the same capitals for the evaluated matrices. For
$$ X=L^{-1/2} M L^{-1/2},\qquad Y=L^{-1/2} N L^{-1/2} $$
we have
$$
 \mathcal W_{X,Y}(g)=\mathcal W_{A,B}\big(g(M/L,N/L)\big). \tag{2}
$$
In the right-hand expression the letters denote scalar forms. It suffices on polynomials to test powers of a linear combination $R$ of $M,N$. Expand $L^{-1}=h^{-1}\sum_{j\ge0}(I-L/h)^j$ with $h$ above the scalar range and the spectrum of $L$. The terms of total degree $j$ in $\operatorname{Tr}(L^{-1}R)^k$, $k\ge1$, give $h^{-k}\binom{j+k-1}{k-1}$ times the normalized trace word mean with $j$ copies of $I-L/h$ and $k$ copies of $R$, by marking one copy of $R$ and counting the cyclic gaps. These are exactly the terms in $\mathcal W_{A,B}((R/L)^k)$ by affine covariance. The series converges with two derivatives. Approximate on a rectangle containing both the image of the original rectangle and the spectral rectangle of the transformed pair. Smooth approximation as in section 1 proves (2) also for squared hinges with nonconstant algebraic threshold here. The exceptional curves have zero area.

## 3. Weighted hyperbolic comparisons

For $A,B>0$, take $s>0$, $v\in\mathbb R$, and set
$$
 U=e^v A,\quad V=e^{-v} B,\quad L=U+V+2sI,\qquad
 X=L^{-1/2}(U-V)L^{-1/2},\qquad Y=I-4sL^{-1}.
$$
In scalar coordinates, $y-x^2=4(ab-s^2)/(e^v a+e^{-v} b+2s)^2$. Thus for every $k\ge2$
$$
 \boxed{\mathcal W_{A,B}\left(\frac{4^k(ab-s^2)_+^k}{(e^v a+e^{-v} b+2s)^{2k}}\right)
 \ \ge\ \operatorname{Tr}(Y-X^2)_+^k .} \tag{3}
$$
At $k=2$ the exact difference is $E_{X,Y}(0)$. The comparison holds at arbitrary intermediate thresholds. The weight depends on both variables, so this is a different sign test from [RealPencil.md](RealPencil.md).

Taking instead $L=A$, $M=sI$, $N=B$ in (2) gives
$$
 \mathcal W_{A,B}\left(\frac{(ab-s^2)_+^2}{a^4}\right)
 \ge \operatorname{Tr}\left(A^{-1/2}(B-s^2 A^{-1})A^{-1/2}\right)_+^2 . \tag{4}
$$
This last weight depends only on $a$. For instance it implies the unweighted lower bound
$$
 \mathcal W_{A,B}((ab-s^2)_+^2)\ge
 \lambda_{\min}(A)^4\operatorname{Tr}
 \left(A^{-1/2}(B-s^2 A^{-1})A^{-1/2}\right)_+^2
$$
by comparing the scalar weights both at the atoms and in the nonnegative second $b$ derivative. Neither (3) nor (4) gives the unweighted product comparison directly.
