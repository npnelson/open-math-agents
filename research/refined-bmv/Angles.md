# A sector integral for the general problem

This is an alternative reduction, inspired by the level curves in [Eremenko's account of Stahl's proof](https://arxiv.org/abs/1312.6003). It gives a positive integral and a concrete obstruction to a pointwise comparison. It does not settle the sign of the difference of the integrals.

Take $A,B$ positive definite, $n,m>0$ and $L=n+m$. For $c>0$ put

$$P_c(w)=\det(A+w^L B-c w^m I),\qquad
 \Theta_{A,B}(c)=\sum_{\substack{P_c(w)=0\\0<\arg w<\pi/L}}\arg w.$$

Count algebraic multiplicities. Then for every positive integer $k$,

$$\boxed{\binom{kL}{km}\mathcal A_{kn,km}(A,B)
=\frac{kL^2}{\pi}\int_0^\infty c^{kL-1}\Theta_{A,B}(c)\,dc.}$$

For the lower conjecture put $D=\exp((n\log A+m\log B)/L)$. The required inequality for $(kn,km)$ is precisely nonnegativity of the corresponding moment of $\Theta_{A,B}-\Theta_{D,D}$ since the word mean for $D,D$ is $\operatorname{Tr}D^{kL}$.

## Proof

Work over the sector $0<\arg w<\pi/L$ on the normalized algebraic curve of eigenvalues $h$ of $w^{-m}A+w^n B$. More explicitly use the normalization of each distinct irreducible component of $P_h(w)=0$ with its factor multiplicity, so that all sheets together count the trace. Away from $w=0,\infty$, $h$ is holomorphic and nonconstant on each component. It cannot be constant because $P_c(0)=\det A$.

On writing $w=r e^{i\psi}$, every eigenvalue satisfies $h=r^{-m}e^{-im\psi}a+r^ne^{in\psi}b$ for some unit-vector expectations $a,b$ of $A,B$, by taking the inner product with a right eigenvector. Thus on the upper ray $h$ is a real multiple of $e^{-im\pi/L}$. In the sector any real $h$ is strictly positive since cancellation of the imaginary parts gives

$$h=r^{-m}a\,\frac{\sin(L\psi)}{\sin(n\psi)}.$$

The ratio $\sin(m\psi)/\sin(n\psi)$ is bounded above and below by positive constants on the open angle interval, by continuity at the ends. Consequently $\operatorname{Im}h<0$ on every sheet for small $r$, and $\operatorname{Im}h>0$ for large $r$, uniformly in the angle. In particular all the interior real-value curves lie in a compact annulus, so $\Theta$ vanishes for sufficiently large $c$.

Truncate to such inner and outer radii. Integrate the holomorphic differential $h^{kL}\,dw/w$ around the positively oriented boundary of the part where $\operatorname{Im}h<0$, and take imaginary parts. The total is zero. The decomposition into arcs is legitimate on the normalized surface. A regular real level of the imaginary part is locally a smooth arc and at a critical point the local model is the preimage of the real axis by a power map. There are finitely many critical points of the nonconstant meromorphic maps on the compactified components. On the bottom ray $h$ is real on every sheet, so regular arcs there coincide locally with the boundary. On the upper ray only zeros can meet the real locus. One may excise small disks at the finitely many junctions and branch points, whose contributions tend to zero.

* On the straight rays $h^{kL}$ is real, giving no contribution. No outer circle occurs.
* The inner circle goes clockwise over all sheets. Summing gives the trace of $(w^{-m}A+w^n B)^{kL}$. Its Laurent powers are integer multiples of $L$ with real coefficients, so every nonconstant term has zero integral of its real part in $\psi$ from $0$ to $\pi/L$. The contribution is $-\pi/L$ times the constant coefficient $\binom{kL}{km}\mathcal A_{kn,km}$.
* On the interior arcs put $h=c>0$. The contribution is $\int c^{kL}\,d\psi$. After integration by parts the endpoint terms cancel at internal junctions by boundary orientation. At the bottom $\psi=0$ and at the top $c=0$. On each regular arc $c$ decreases in the oriented direction because the lower half-plane lies on the left in the holomorphic coordinate $h$. Thus what remains, summed with multiplicities, is $kL\int_0^\infty c^{kL-1}\Theta_{A,B}(c)\,dc$. For generic $c$ the preimages on the normalized sheets count exactly the roots in the definition. Exceptional values do not affect the integral.

This proves the formula.

## A pointwise comparison fails already in dimension two

Take $n=m=1$, $A=\operatorname{diag}(4,1/4)$, $B=U\operatorname{diag}(1/4,4)U^*$ where $U$ is a plane rotation with sine $1/5$. At $c=5/2$ divide the quartic $P_c(w)$ by $w^2$ and put $u=w+w^{-1}$. The result is

$$u^2-\tfrac{85}{8}u+\tfrac{79}{4}.$$

Indeed both matrices have determinant one, trace $17/4$ and the coefficient of $z$ in $\det(A+zB)$ is $(24/25)(16+1/16)+2/25=31/2$. The quadratic takes the values $5/2,-27/4,27/2$ at $2,4,10$. Both roots exceed two, so the four roots in $w$ are distinct positive reals. Hence $\Theta_{A,B}(5/2)=0$.

In contrast $\tfrac12(\log A+\log B)$ has eigenvalues $\pm(\log 4)/5$, by the two-by-two rotation formula. Thus $\lambda_{\max}(D)=4^{1/5}>5/4$ since $3125/1024<4$. For this eigenvalue $\lambda$, the scalar equation $\lambda(1+w^2)=cw$ has a root in the open first quadrant. Hence $\Theta_{D,D}(5/2)>0$. The strict separation persists on an interval by the same inequalities.

The negative region must be compensated elsewhere in the integral. This example has two levels, so the [two-level theorem](Occupancy.md) already gives the desired comparison of the moments for all $k$.
