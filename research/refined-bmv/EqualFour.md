# The equal case at four copies with three spectral values

**Update.** The [unrestricted proof](UnrestrictedFour.md) now gives a single kernel on the whole half-line and a Lean proof of the sharp bound for all finite spectra.

**Earlier claim.** The sharp coefficient $6/7$ holds in every finite dimension at $(4,4)$ if **either** matrix has at most three distinct eigenvalues. The argument below is a written proof. The [integer checker](check_four.py) verifies the algebraic identities. The Lean development for [four copies](Four.md) includes the reduction $T\ge S+E$ and the matching upper bound, but does not formalize the rest of this page.

## A symmetric sufficient inequality

Use $A,B,W,S,T,E$ from [Four.md](Four.md) at $n=4$, so $T=\operatorname{Tr}((A^2 B^2)^2)$ and $S=\operatorname{Tr}((AB)^4)$. It suffices to prove
$$
7W\ge6T+S. \tag{1}
$$
Indeed $T-S\ge E$ by [FourBridge](sharp/FourBridge.lean). The three quantities in (1) are invariant under exchanging $A,B$. This is why we may choose the matrix with the smaller spectrum for $A$, even though the commutator $E$ is defined in a specific order.

Write $A=\sum_i a_i P_i$, set $V_i=B^{1/2}P_iB^{1/2}$, and put $\tau_{ijkl}=\operatorname{Re}\operatorname{Tr}(V_i V_j V_k V_l)$. Let
$$
F(a,b,c,d)=h_4(a,b,c,d)-5\sum_{i<j} u_i^2u_j^2-5abcd,\qquad u=(a,b,c,d).
$$
Here $h_4$ sums all 35 monomials of degree four. The uniform gap expansion and cyclicity give, for $R=\operatorname{Tr}(A^2 B A^2 B^3)$,
$$
\sum_{ijkl} F(a_i,a_j,a_k,a_l)\tau_{ijkl}=35W-5(4R+2T)-5S.
$$
Four pairs are adjacent and two are opposite. Since $2(R-T)=\|B^{1/2}[A^2,B]B^{1/2}\|_{\rm HS}^2\ge0$, nonnegativity of this sum implies (1).

We seek real kernels symmetric in each pair of arguments with
$$
F(a,b,c,d)=K_{ac}(b,d)+K_{bd}(a,c). \tag{2}
$$
Each $K_{ac}$ should be positive semidefinite in $b,d$ on the spectral levels. This suffices. With $i,k$ fixed the matrix in $j,l$ of $\tau_{ijkl}$ is positive semidefinite, since a quadratic form with real coefficients $v_j$ equals
$$
\operatorname{Tr}(V_i Y V_k Y)=\|V_k^{1/2}Y V_i^{1/2}\|_{\rm HS}^2,\qquad Y=\sum_j v_j V_j .
$$
The trace pairing of positive semidefinite matrices is nonnegative. The second term in (2) has the same sum by rotation.

## Removing a common shift

For a symmetric $2\times2$ matrix $M$, write $k(M;b,d)=(1,b)M(1,d)^T$. Define
$$
M_3(a,c)=\begin{pmatrix}
7(a^3+c^3)-3ac(a+c)&-3(a^2+c^2)-2ac\\
-3(a^2+c^2)-2ac&4(a+c)
\end{pmatrix},
\quad
M_2(a,c)=\begin{pmatrix}
6(a^2+c^2)-8ac&-2(a+c)\\
-2(a+c)&4
\end{pmatrix}.
$$
Direct expansion gives
$$
F(a+t,b+t,c+t,d+t)=F(a,b,c,d)+
\sum_{j=2}^3 t^{4-j}\left(k(M_j(a,c);b,d)+k(M_j(b,d);a,c)\right).
$$
For $a,c\ge0$ both matrices have nonnegative diagonals and their determinants are $(a-c)^2(19a^2+42ac+19c^2)$ and $20(a-c)^2$, respectively. Therefore any kernel decomposition at the shifted-down levels lifts to the original levels for $t\ge0$. This identity works for any number of levels.

Subtract the smallest eigenvalue and divide by the resulting maximum. A zero maximum gives the constant case $F=0$. Since $F$ has degree four, the remaining task for three distinct levels is (2) on $0,x,1$ with $0<x<1$. Two levels can use the same construction with an unused intermediate label.

## Exact three-level certificate

Set $y=(1-x)^2$ and $h=y(1+3x+x^2)$. In row and column order $0,x,1$, the following six matrices give (2). The anchors are unordered.

$$
\begin{aligned}
K_{00}&=0, &
K_{0x}&=\operatorname{diag}(x^4,0,xy(4+x)),\\
K_{xx}&=\operatorname{diag}(0,0,4xy),&
K_{11}&=\operatorname{diag}(0,4xy,0),\\
K_{01}&=\begin{pmatrix}1&h&0\\h&y(1+4x)&0\\0&0&0\end{pmatrix},&
K_{x1}&=\begin{pmatrix}
h&y(1+4x)&xy(4+x)\\
y(1+4x)&y(1+5x)&4xy\\
xy(4+x)&4xy&xy(5+x)
\end{pmatrix}.
\end{aligned}
$$

The nonzero block of $K_{01}$ has determinant $x^3 y(10-4x^2-x^3)>0$. The leading two-by-two block of $K_{x1}$ has determinant $5x^3 y^2>0$. Its columns satisfy $(1+x)C_0=C_x+xC_1$, so the quadratic form reduces to that leading block. The four diagonal matrices are positive semidefinite by inspection.

To check (2), substitute each of the $3^4$ ordered tuples. The [checker](check_four.py) uses only integer arithmetic in the Python standard library. It tests each identity at $x=0,1,\ldots,12$, sufficient even for the determinants of degree at most eight. The shift and determinant identities have separate degrees at most four in every variable, so the tensor grid $\{0,1,2,3,4\}^5$ suffices. Polynomial interpolation proves the identities over the reals. Run `python check_four.py` from this directory.

This proves (1) on the stated class. The [two-by-two upper bound](Sharp.md#3-why-a-larger-constant-fails) proves optimality there.

## The kernel problem

For general spectra, (2) on arbitrary finite sets containing zero would suffice. There are stringent consistency conditions. For instance, $F(0,0,0,0)=F(a,a,a,a)=F(a,a,a,0)=F(a,0,a,0)=0$ forces the respective zero rows by positivity. On $0<x<1$ the block $K_{x1}$ above is then forced. In particular its column relation must hold against every additional label, not just the three shown. At four distinct levels the extra entries must satisfy these relations and positivity simultaneously.

A split supported only on pairs containing a largest or a smallest label cannot suffice for all finite sets. Otherwise $K_{10}(b,d)=F(1,b,0,d)$ on $0<b,d<1$. As $b$ tends to one, its diagonal tends to zero and its pairing with $d=1/2$ tends to $F(1,1,0,1/2)>0$, contradicting the two-by-two determinant bound. This rules out that restriction on the kernels. The [resolvent kernel](UnrestrictedFour.md#2-a-positive-kernel-on-every-finite-set) avoids this restriction and satisfies the column relations simultaneously.
