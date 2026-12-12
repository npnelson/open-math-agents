# How many directions suffice for linear span?

**The sharp universal number is $(n+1)^2$ for a fixed two-row projection in $3\otimes n$.** In particular it is 25 for $3\otimes4$. This concerns the span of the available projectors over the reals. It does not guarantee that a specific covariance is a positive combination of them.

Use the [factor and kernel notation](Stability.md) and assume $\ker R$ contains no nonzero product. Fix independent $u,v\in\mathbb C^3$. A slope $t$ gives access to every projector $qq^*$ with $q\in\ker M_{u+tv}(F)$. Take the following universal set of finite slopes. For each $j=0,\ldots,n$ take $2j+1$ distinct points on the circle of radius $j+1$ centered at zero. These can all be Gaussian rationals, for example
$$
 t_{j,\ell}=(j+1)\frac{1+i\ell}{1-i\ell},\qquad 0\le\ell\le 2j .
$$

## Upper bound

A polynomial $P(z,w)$ of degree at most $n$ in each variable which vanishes at all $(t,\bar t)$ on this list is identically zero. Indeed on the last circle put $a=(n+1)^2$. The polynomial $z^n P(z,a/z)$ has degree at most $2n$ and at least $2n+1$ distinct nonzero roots. Thus $zw-a$ divides $P$ (the quotient ring by $zw-a$ identifies with Laurent polynomials in $z$). Unless $P=0$, the quotient by this factor has degree at most $n-1$ in each variable, since multiplication by $zw-a$ increases each degree by one. All the earlier sample points are still zeros of that quotient. Induction ends with a constant at $j=0$.

Now take any Hermitian $H$ orthogonal in trace pairing to every available sampled projector. Write $M(t)=M_{u+tv}(F)$. Choose any $n$ columns $A(t)$ of $M(t)$ forming a minor that is not identically zero. Denote the other columns by $B(t)$. In this column ordering form
$$Z(t)=\begin{pmatrix}-\operatorname{adj}(A(t))B(t)\\ \det(A(t))I_{r-n}\end{pmatrix}.$$
The entries have degree at most $n$. The identity $M(t)Z(t)=0$ holds even at singular values of the chosen minor, so $Z(t)^*H Z(t)=0$ by polarization at every sampled point. Apply the interpolation result entrywise, treating $t,\bar t$ as two variables. Thus $Z(s)^*H Z(t)=0$ for every independent pair $s,t$. The columns of $Z(t)$ span the kernel at all but finitely many $t$. Their joint span is $\mathbb C^r$ by the vector argument in [the stability proof](Stability.md). Hence $H=0$, proving the upper bound.

## Matching lower bound

Take $r=n+2$ and $(Fh)_{ij}=h_{i+j}$ for $0\le i\le2$ and $0\le j<n$. The factor is injective. Its range has no product in its orthogonal complement because $F^*$ takes a product to the coefficients of the product of two nonzero polynomials. Take $u=e_1,v=e_2$ in zero-based indices. Then
$$ M_{u+tv}(F)h=0\quad\Longleftrightarrow\quad h_{j+1}+t h_{j+2}=0\quad(0\le j<n).$$
The kernel is spanned by $e_0$ and $(0,(-t)^n,(-t)^{n-1},\ldots,-t,1)^T$. At infinity it is spanned by $e_0,e_1$. For each slope all the projectors compress to a single real ray on the last $n+1$ coordinates. Those coordinates alone require $(n+1)^2$ dimensions to span their Hermitian space, so fewer slopes cannot work, even if chosen adaptively for this example.

For $n=4$ one can use the same range as the strictly PPT separable $R_0$ in [the ten-plane construction](TenPlanes.md), with the invertible coefficient change $K_0^{1/2}$. This preserves the dimension count. The ten-plane decomposition there uses a different pair of rows. Neither the lower bound nor the interpolation argument gives a lower bound on the number of terms needed to decompose a single state.
