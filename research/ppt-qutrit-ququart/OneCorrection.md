# When does one correction suffice?

We study [equation (15) in Phases](Phases.md) for a rank-six $3\otimes4$ operator $R=FF^*$ with product-free kernel. As before $R$ is PPT when $R^\Gamma\succeq0$. A coefficient vector is admissible if the three-by-four matrix from $Fq$ has rank at most two. Fix a balanced pair of row directions as in [Phases, Section 1](Phases.md). After the column change, the two outputs are $(a,b),(b,c)$ with all three coordinates in $\mathbb C^2$. The three coordinates together are invertible on the six-dimensional coefficient space. A **line term** has these two output rows dependent. A **correction** is an admissible term outside this line of relations.

**Results for review**

* Vary the displacement in any test for which the line alone exceeds budget. For PPT inputs there is a unique crossing into excess cost as the displacement increases from zero. For a generic third row, **one correction suffices on an interval beyond that crossing**. At full partial-transpose rank of the two-row compression the possible exceptions lie in a complex linear subspace of codimension at least two. The statement fixes the two rows and the test before varying the third row.
* A quantitative bound transfers a gain from unrestricted terms to a gain from one correction. A stronger linear estimate holds if the optimal line pivot directions surround a ball. These tests use only the line optimum and trial vectors.
* On the [earlier obstruction](RowCovariances.md), for a specific cost derived from its separating form, **two terms** consisting of one line term and one correction cost less than $27/50$ of budget. The line alone exceeds budget.
* There is no uniform positive fraction of the optimal improvement that a single correction can always realize. A [fixed PPT example with varying costs](CorrectionGap.md) separates the improvement orders for one and two corrections. The example already meets the original budget on the line.

The general one-correction question remains open. In particular these results do not prove the unrestricted rank-six Schmidt number bound.

**Follow-up.** [LineBoundary](LineBoundary.md) treats all costs in one neighborhood. [TwoCorrections](TwoCorrections.md) and [ThreeRays](ThreeRays.md) determine how many corrections guarantee a positive fraction of the best saving.

## 1. Values and pivot conventions

Use the coefficient covariance $I_6$. In $(a,b,c)$ coordinates let the diagonal covariances be $A,B,D$ respectively. Thus $B\succ0$, and the normalized pivot $e=B^{-1/2}b$ has identity covariance. This is unitarily equivalent to the orthogonal pivot of [RowCovariances, Section 2](RowCovariances.md) since it has orthonormal rows with the same common kernel.

Write the positive cost as
$$
       C(h)=\|a-U b\|_P^2+\|c-V b\|_Q^2,\qquad h=(a,b,c),\qquad P,Q\succ0 ,
       \tag{16}
$$
where $\|y\|_P^2=y^*P y$. These are exactly the two rank-two costs there before normalization, by Schur complementation. Let $\beta$ be the cost of the original covariance, so the earlier normalization divides by $\beta$.

Prescribe $\sum e_i e_i^*=I_2$. Denote the minimum total cost by $m$ on the line, $m_1$ with at most one correction, and $m_*$ with all admissible terms permitted. Put $\delta=m-\beta$. Line terms of nonzero pivot are exactly
$$
              h=(z b,b,z^{-1} b),\qquad z\in\mathbb C^\times.
$$
Write $D_z$ for the two-by-two cost matrix of this lift in the $e$ coordinate. Terms of zero pivot can be dropped. All three minima exist. Weight elimination as in RowCovariances keeps at most four terms and never increases the number of corrections. Bounded cost and pivots bound the vectors by (16), and the constraint of at most one correction is closed after putting the possible exception first. For the unrestricted problem the rank condition is closed as well.

The line dual has a maximizer $J_0$,
$$
          m=\operatorname{tr}J_0,\qquad J_0\preceq D_z\quad\text{for all }z.
$$
This follows from the supporting-functional proof in [RowCovariances, Section 3](RowCovariances.md). For a line-optimal ensemble write $e_i=\sqrt{p_i}\,u_i$ with unit $u_i$ and $p_i>0$. Then
$$
       \sum_i p_i u_i u_i^*=I_2,\qquad
       D_{z_i}-J_0=\rho_i (I_2-u_i u_i^*),\qquad \rho_i\ge0. \tag{17}
$$
Indeed every nonnegative slack must vanish on the corresponding pivot. This also proves uniqueness of $J_0$ because any two maximizers agree on the spanning family of pivots.

## 2. A local theorem at the budget crossing

Replace $U,V$ by $\theta U,\theta V$ for $0\le\theta\le1$. Suppose $m(1)>\beta(1)$. For a PPT input, there is a unique $\theta_0\in[0,1)$ at which $m=\beta$. The line meets budget to the left, and exceeds it everywhere to the right.

To see this, the difference $m(\theta)-\beta(\theta)$ is concave because the common quadratic term is fixed by the pivot and cancels, leaving an infimum of affine functions. It is continuous, for example by uniform boundedness of minimizing ensembles on the compact parameter interval. At zero, any line ensemble resolving $B=\sum b_i b_i^*$ cost at least
$$
       2\sum_i \|P^{1/2} b_i\|\ \|Q^{1/2} b_i\|
             \ \ge\ 2\|P^{1/2} B Q^{1/2}\|_1 , \tag{18}
$$
where $\|\cdot\|_1$ denotes the sum of singular values. The first inequality optimizes each $|z_i|$. The second is the triangle inequality for rank-one matrices. Equality is attainable. Take $b_i=B^{1/2}v_i$, where the $v_i$ are an orthonormal eigenbasis of the positive definite $T$ solving
$$
        T B^{1/2} P B^{1/2} T=B^{1/2}Q B^{1/2}.
$$
For positive $L,R$ invertible the solution of $TLT=R$ is $L^{-1/2}(L^{1/2} R L^{1/2})^{1/2} L^{-1/2}$. There is a unitary carrying $P^{1/2}B^{1/2}T$ to $Q^{1/2}B^{1/2}$ by left multiplication since the Gram matrices agree. Thus all rank-one terms in (18) become positive after the same right unitary, giving equality.

By [Phases, (8)](Phases.md), the matrix with diagonal blocks $A,D$ and both off-diagonal blocks $B$ is positive semidefinite. Hence $\operatorname{tr}(PA+QD)\ge2\|P^{1/2} B Q^{1/2}\|_1$. For example factor the positive block as a Gram matrix, apply the two weights and use the trace norm bound for a product by the product of Frobenius norms. This proves $m(0)\le\beta(0)$. The crossing claim follows by concavity and strict positivity at one.

### Varying the third row

Keep the two measured row maps and cost path fixed, writing the remaining row as an arbitrary linear map $N$ from the six coordinates to four-space. The following statement applies in particular to those $N$ for which the resulting operator is PPT.

At the crossing choose one optimal line ensemble. For any of its terms $h_i=(z_i b_i,b_i,z_i^{-1}b_i)$ let
$$
   r_i=\binom{a_i-\theta_0 U b_i}{c_i-\theta_0 V b_i},
   \quad P_0=\operatorname{diag}(P,Q),\quad
   T_i=\operatorname{diag}(I_2,-z_i I_2),\quad
   g_i=r_i^*P_0 T_i^{-1}N h_i . \tag{19}
$$
If any $g_i\ne0$ then $m_1(\theta)<\beta(\theta)$ throughout a neighborhood of $\theta_0$, including a nonempty interval where $m(\theta)>\beta(\theta)$.

In fact perturb the relation between the two rows to
$$
              (a,b)-z_i(b,c)+s N h=0
$$
at fixed $b=b_i$, viewing each displayed output as a column. The map on $(a,c)$ at zero is $T_i$, so the solution is analytic in $s$ nearby. Its derivative on $(a,c)$ is $-T_i^{-1}N h_i$. The first-order change in cost is $-2\operatorname{Re}(s g_i)$. Choose the phase to decrease cost. This replaces only one term, keeping the pivot exact. The strict saving persists by continuity. More explicitly, for the resulting fixed ensemble its cost less budget is affine in $\theta$. If this difference is $-\epsilon<0$ at $\theta_0$ and $b_1'$ at one, it is negative all the way to one if $b_1'<0$, and at least up to the open endpoint $\theta_0+(1-\theta_0)\epsilon/(\epsilon+b_1')$ otherwise.

The possible exceptions satisfy $g_i=0$ for every term. Since $\beta(\theta_0)>0$, some $r_i$ is nonzero. Thus this is a proper complex linear subspace of third-row maps. The equations vanish on the span of the two old row maps because at $h_i$ either of those outputs merely changes the slope of a line term, stationary at its minimum for that pivot.

### At least two independent conditions when the projected partial transpose is definite

In that case every $r_i$ is nonzero. Otherwise the line-nonnegative form $G=C-e^*J_0 e$ at $\theta_0$, in quadratic form notation, would annihilate $h_i$. Indeed zero cost kills the cost matrix there and (17) kills $J_0 e_i$ since $D_{z_i}e_i=0$. The expectation of $G$ on the original covariance is zero and the form is nonzero because its restriction to $b=0$ is positive definite.

For clarity, the quotient argument is as follows. Transform the two output rows so this line vector has rows $(0,d)$ for some $d\ne0$, then project the columns modulo $d$ to three-space. The kernel on the six-dimensional support is exactly the span of the chosen vector. Indeed in the original coordinates the two tested rows of any killed vector would both have to be multiples of the same four-vector $(z_i b_i,b_i)$. Consistency of the shared block forces proportionality of the whole triple.

Every product in the projected support with first row nonzero lifts to a line vector after adding a suitable multiple of $h_i$, since the discrepancy of the second row from a multiple of the first lies in $\mathbb C d$. The same holds in the limit for products with first row zero. The projected support has codimension one, and its orthogonal complement is product-free by lifting a putative product to the original kernel. Thus its defining equation on products with rows $(t w,w)$ has the form $(t f+g)w=0$ with $f,g$ independent. The kernels vary continuously at $t=0$. This justifies the limit inside the support.

Now $G$ descends to a nonzero form on this support, nonnegative on products there. The projected covariance is positive definite on its support and its partial transpose is positive definite on the entire two-by-three space by the hypothesis. Consequently all sufficiently small Hermitian perturbations within the support are still PPT, hence separable by the [two-by-three PPT theorem](https://arxiv.org/abs/quant-ph/9605038). This contradicts the zero expectation of the descended form. This is the fixed-line version of the [quotient method](Quotient.md).

Choose two line terms with independent pivots, hence independent $h_i$. The two corresponding conditions (19) on $N$ are independent since its values on those terms can be set independently. The exceptional subspace therefore has complex codimension at least two, also modulo additions of the tested rows. For full positive definite $R^\Gamma$, PPT persists under small changes to $N$, so genericity here applies within an open PPT family. We make no genericity assertion within a singular stratum of extensions.

## 3. Transferring an improvement to a single correction

These estimates also work without PPT. Use any optimal line frame (17), and write
$$
   \Delta=m-m_1,\qquad
   s=\max_{\substack{h\ {\rm admissible}\\\|e\|=1}}
                          \big(e^*J_0 e-C(h)\big),\qquad
   L=\sum_i p_i/\rho_i .
$$
Take $1/L=0$ if some $\rho_i=0$. The maximum exists by coercivity at fixed bounded pivot. It is nonnegative by the line contacts. We have
$$
       \boxed{\qquad
          \Delta\ge \frac{s^2}{s+1/L},\qquad
          s\ge\frac{m-m_*}{2}.
       \qquad} \tag{20}
$$
The fraction is taken as zero when $s=0$. In particular an individual trial ray of gain $s_0>0$ proves a successful one-vector correction if $s_0^2\ge\delta(s_0+1/L)$. For $\delta>0$ this is a sufficient condition for [Phases, (15)](Phases.md), with the cost divided by $\beta$ there.

**Proof.** Fix a proposed corrective term of unit pivot $u$ and adjoin just its ray to the line. Write $m-d$ for the resulting minimum cost. There is an optimal dual $J$ of that trace with $J\preceq D_z$ for all line slopes and $u^*Ju$ at most the trial cost, by the same dual argument as for (15). Write $T=J_0-J$. In the orthonormal basis starting with $u_i$, positivity and the determinant of $D_{z_i}-J$ give
$$
            u_i^*T u_i\ge0,\qquad
            \det T+\rho_i\,u_i^*T u_i\ge0 .
$$
Since $\sum p_i u_i u_i^*=I_2$ and $\operatorname{tr}T=d$, we have $\det T\ge-d/L$, including the zero-slack case. Therefore
$$
             \lambda_{\max}(T)\le d/2+\sqrt{d^2/4+d/L}. \tag{21}
$$
A positive trial gain $s_0$ is at most $u^*Tu$ and hence at most this bound. Rearranging yields $d\ge s_0^2/(s_0+1/L)$. This proves the first claim since $\Delta\ge d$. For the second claim sum the defining bound on $s$ over a full optimal ensemble, whose total squared pivot length is two. Zero-pivot terms add no gain.

The same determinant argument applies to **every** feasible line dual of trace $\beta$ with $d=\delta$. In the ball formulation, writing $J_0=m I/2+\mathbf b_0\cdot\boldsymbol\sigma$, the entire intersection at height $\beta/2$ is contained in the ball around $\mathbf b_0$ of radius $\sqrt{\delta^2/4+\delta/L}$. In particular, a failure of the single-correction test with $\delta>0$ requires
$$
          \beta-m_* < \sqrt{\delta^2+4\delta/L}.
$$
Here strictness follows by applying (21) to $\Delta<\delta$ and using $m-m_*\le2s$.

### A linear estimate from the pivot directions

Write $u_i u_i^*=(I+\mathbf n_i\cdot\boldsymbol\sigma)/2$. If the convex hull of the vectors $\mathbf n_i$ contains the Euclidean ball centered at zero of radius $r>0$, then
$$
              \Delta\ge \frac{2r}{1+r}\,s
                  \ \ge\ \frac{r}{1+r}(m-m_*). \tag{22}
$$
In fact the inequalities $u_i^*T u_i\ge0$ for $T=d I/2+\mathbf v\cdot\boldsymbol\sigma$ give $r\|\mathbf v\|\le d/2$. Bound $\lambda_{\max}(T)$ as before. This is useful, for example, with four affinely independent pivot directions with positive weights. For a trial term with pivot precisely $u_i$, replacing the corresponding term directly gives the alternative bound $\Delta\ge p_i s_0$.

There is no positive universal linear factor without a geometric condition. See [the Hankel separation](CorrectionGap.md). It also shows why an upper bound on the ratio of the **costs** $m_1/m_*$ cannot hold in general.

## 4. A strict two-term check at a cost that fails on the line

Use $N,K,H$ of the [earlier obstruction](RowCovariances.md) in its unwhitened coordinates. With $W$ the four outer indices $0,1,4,5$, set
$$
             P_0=H_{W,W},\qquad C=H_{:,W}P_0^{-1}H_{W,:}.
$$
Then $P_0$ is positive definite and block diagonal. Thus $C$ is a cost of the form (16), and $C-H$ is supported on the pivot. On the line $H$ is nonnegative while $\operatorname{tr}(HK)<0$. Consequently $m\ge\operatorname{tr}((C-H)K)>\beta=\operatorname{tr}(CK)$. This cost uses both outer blocks. It differs from the orthogonal projector used for the four-dimensional pivot in the earlier obstruction.

Let $L$ lift a raw middle block $b$ to the line using $z=3i/5$. Let $M$ lift it using the row relation
$$
                  (16,\ 15-26i,\ 20).
$$
The checker verifies the latter solve is nonsingular. Write $D=L^* C L$, $A=M^* C M$ and $B=K_{2:4,2:4}$. On complementary unit pivots $u,v$ use $M B^{1/2}u$ and $L B^{1/2}v$. The lowest cost among these pairs is
$$
          \operatorname{tr}(BD)+\lambda_{\min}(B^{1/2}(A-D)B^{1/2}).
$$
For $t=27\beta/50-\operatorname{tr}(BD)$ the exact check gives $\det(A-D-t B^{-1})<0$, so this minimum is strictly below $27\beta/50$. Thus only two vectors suffice at this cost. Two is the smallest possible number since the pivot covariance has rank two. The strict margin persists under small changes preserving these coordinates and solves. This certificate is for one cost. The earlier [28-vector certificate](Phases.md) matches both row covariances at once.

Run `python -B verify_correction.py` with SymPy and assertions enabled. It checks this example and the algebraic data of the Hankel example. The general arguments and limits are written proofs for independent review. No Lean verification or priority claim is intended.
