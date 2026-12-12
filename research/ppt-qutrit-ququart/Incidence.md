# A forced singularity for the two-dimensional kernel test

**Question.** At a possible optimizing PPT state with ranks $(6,10)$, can the strict [kernel witness](KernelWitness.md) exist? This note proves a topological restriction and certifies a family where a single vector excludes it. **Update.** [Two vectors can be necessary](TwoVectors.md) refutes the universal sign claim with a different family at the same ranks.

Let $U\subset \mathbb C^3\otimes\mathbb C^4$ be any six-dimensional complex subspace and $L$ any two-dimensional complex subspace. Use row-major reshaping, and transpose the first factor for $\Gamma$. Write $J$ for any full-column-rank frame for $L$. For $v\in U$ put
$$
 B(v)=J^*(vv^*)^\Gamma J.
$$
A change of frame acts by invertible congruence and preserves inertia. In the intended application $U=\operatorname{ran}R$ and $L=\ker R^\Gamma$.

## Result

1. There is a nonzero $v\in U$ of Schmidt rank at most two for which $B(v)$ is singular. In fact one can arrange $(vv^*)^\Gamma t=0$ for some nonzero $t\in L$. No positivity assumption on a state is needed. The zero problem below has signed count $-6$ when transverse, using the conjugate parameter convention specified below.
2. If any such $v$ has $\operatorname{tr}B(v)\le0$, then $B(v)\preceq0$, which excludes **every** strict kernel witness at this pair of subspaces. Consequently a successful strict witness for ranks $(6,10)$ requires positive trace at **every** incidence. Positivity at these particular vectors alone would not suffice.
3. For a relatively open family of asymmetric extreme PPT states of ranks $(6,10)$, there are incidences of **both signs at the same state**. The negative one certifies exclusion using a single vector instead of the four-vector general convexity bound. The family comes from [the two-spectrum construction](Biranks.md), so we know independently that its members near the center have Schmidt number two.

The one-vector test generally excludes a state as the optimizing extreme point in the kernel reduction. By itself it does not produce a rank-two decomposition of that state.

## The eight equations and their topological count

Fix an injective $12\times6$ factor $F$ with range $U$ and a basis $D_0,D_1$ of $L$ in matrix form. Use the product
$$
 X=\mathbb{CP}^2\times\mathbb{CP}^5\times\mathbb{CP}^1
$$
with coordinates $[x],[q],[w]$ and respective positive hyperplane classes $h,z,y$. Let $V$ be the matrix of $Fq$, $P_x=\ker x^T\subset\mathbb C^3$, and $\Pi_x$ the Hermitian orthogonal projector onto $P_x$. Parameterize the **conjugate** line by setting $D=\bar w_0 D_0+\bar w_1 D_1$. Thus $D^*$ is linear in $w$. Consider the two equations
$$
 x^T V=0,\qquad \Pi_x V D^* \Pi_x^T=0.
$$
The tensor in the second equation belongs to $P_x\otimes P_x$, of complex dimension four. At a joint zero, $\Pi_x V=V$ and $\Pi_x^T\bar V=\bar V$. Thus $V D^*\bar V=0$. The reshaping of $(vv^*)^\Gamma t$ is $\bar V D^T V$ for $v=\operatorname{vec} V$ and $t=\operatorname{vec}D$, as follows by expanding its $(i,j)$ entry as $\sum_{k,l}V_{kj}\bar V_{il}D_{kl}$. Hence the incidence forces the claimed annihilation. Also $v\ne0$ and has rank at most two. A singular Hermitian two-by-two matrix has eigenvalues zero and its trace, giving the sign criterion.

These equations are a smooth section of the complex rank-eight bundle
$$
 \mathcal O(1,1,0)^{\oplus4}
 \oplus
 (P\otimes P)\otimes\mathcal O(0,1,1),
$$
where $P$ is the bundle of the planes $P_x$. The projection depends on conjugates of $x$, so the section need not be holomorphic. We use the [Euler class interpretation of the top Chern class](https://ocw.mit.edu/courses/18-966-geometry-of-manifolds-spring-2007/4699443c64f6c6f5bdbab98172674dbd_lect11.pdf) and the [splitting principle](https://math.stanford.edu/~ralph/bookR4.pdf).

From the quotient by $P$ onto $\mathcal O(1)$ we have $c(P)=1-h+h^2$. If $a,b$ are the formal roots, $a+b=-h$ and $(a-b)^2=-3h^2$. The four roots of $P\otimes P$ are $2a,a+b,a+b,2b$. Thus the top class of the whole bundle is
$$
 (h+z)^4\bigl((z+y-h)^4+3h^2(z+y-h)^2\bigr).
$$
In the ring with $h^3=z^6=y^2=0$ the coefficient of $h^2z^5y$ is
$$
 [h^2z^5]\,(h+z)^4(4z^3-12hz^2+18h^2z)
 =24-48+18=-6.
$$
This nonzero Euler number forces a zero even without transversality. In the transverse case it counts triples with orientation signs. It does not count distinct physical states or give a sign for the eigenvalue of $B(v)$. The two signs play different roles.

## Certifying opposite trace signs near the same supports

Use the exact center factors $F,G$ of [Biranks.md](Biranks.md), with zero-based coordinates $e_j$. Take
$$
 U=\operatorname{ran}F,\qquad W=[G,e_6,e_7,e_8,e_9],\qquad
 L=(\operatorname{ran}W)^\perp.
$$
This $L$ is the limiting two-plane for the $(6,10)$ construction. At the center itself the partial transpose has rank six, so its full kernel is larger. Use as a frame for $L$ the orthogonal projections of $e_0,e_1$ onto $L$. The checker verifies independence.

Choose the charts $x=(1,x_1,x_2)^T$, $q=(1,q_1,\ldots,q_5)^T$, $w=(1,w_1)^T$. Use the two columns of
$$
 P=\begin{pmatrix}-x_1&-x_2\\1&0\\0&1\end{pmatrix}
$$
as a frame of $P_x$. Impose the four complex entries of $x^TV$ and the four entries of the bottom two rows of $V D^*\bar P$. These equations suffice because the first equation makes the top row a linear combination of the bottom two, and $\bar P$ spans the range of $\Pi_x^T$. There are eight complex variables, treated as sixteen real variables.

The [checker](verify_incidence.py) first encloses the exact center using the earlier contraction. It evaluates the new equations with the resulting interval factors and kernel frame. For each of the two rational starting centers $c$ in the script, write $f$ for the real equations and choose a fixed dyadic matrix $A$ by midpoint inversion. On the closed maximum-norm box $D$ of radius $10^{-7}$ around $c$ it verifies
$$
 \|Af(c)\|_\infty<5\cdot10^{-8},\qquad
 \sup_{b\in D}\|I-Af'(b)\|_\infty<1/2.
$$
The symmetric coordinate differences are exact derivatives because every real variable enters with degree at most one individually. The resulting contraction $b\mapsto b-Af(b)$ maps $D$ into itself. The derivative bound implies $A$ and the square Jacobian are invertible, so this gives a zero with an invertible real derivative. For $v=Fq$ the checker certifies respectively
$$
 \frac{\operatorname{tr} B(v)}{\|v\|^2}<-0.02,\qquad
 \frac{\operatorname{tr} B(v)}{\|v\|^2}>0.02 .
$$
These numerical margins refer to the specified frame only. The signs at the zeros are independent of the chosen frame.

By the real implicit function theorem both roots persist under arbitrary sufficiently small changes to the two frames. Their strict signs persist as well. In [Section 4 of the construction](Biranks.md#4-attaining-the-minimum-face-dimension) the limiting flags for $(6,10)$ are precisely $U$ and $\operatorname{ran}W$ for the two ranges. Choosing four small positive entries for the second low block and none for the first gives extreme PPT states whose range and partial-transpose kernel approach $(U,L)$. The two incidences thus hold simultaneously at actual rank-$(6,10)$ states and throughout a relative neighborhood in that rank stratum. The examples can be chosen balanced and asymmetric as proved there.

For another way to use the test, any pair $(U,L)$ carrying a negative incidence with invertible derivative is excluded throughout a neighborhood, even when no decomposition is supplied. This applies to arbitrary six-planes and two-planes. A different family in [TwoVectors.md](TwoVectors.md) avoids every nonpositive incidence but is still excluded from the optimization by a two-vector combination.

## Reproduction

Run `python -B verify_birank.py` and `python -B verify_incidence.py` with Python assertions enabled, NumPy and python-flint, in this directory. Both checkers use interval arithmetic. The Euler class calculation, the passage to nearby supports and the kernel witness reduction are written arguments for independent review. No Lean verification is claimed.
