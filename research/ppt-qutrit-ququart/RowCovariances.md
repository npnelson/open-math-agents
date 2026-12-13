# Two row covariances and a four-vector test at rank six

Consider a positive operator $R=FF^*$ on $\mathbb C^3\otimes\mathbb C^4$ of rank six, with $F$ of size $12\times6$. Assume $\ker R$ contains no product vector, so every nonzero row contraction
$$
 M_x=(x^T\otimes I_4)F,\qquad K_x=\ker M_x,\qquad V_x=K_x^\perp
$$
has rank four. Here $x$ denotes a row direction in $\mathbb{CP}^2$, with a representative chosen for calculations. A coefficient $q\in\mathbb C^6$ is admissible if the three-by-four reshaping of $Fq$ has rank at most two, equivalently if $q$ belongs to some $K_z$. Let $\mathcal C$ be the cone of sums of $qq^*$ for admissible $q$. Its trace-one section is compact by convexity in finite dimension and compactness of the generating rays after normalization. Thus $\mathcal C$ is closed. The question is whether $I_6\in\mathcal C$, equivalently whether $R$ has Schmidt number at most two.

**Results for review.** The following are equivalent, with no PPT assumption for this equivalence.

1. $I_6\in\mathcal C$.
2. For every pair $x,y$ with $K_x\cap K_y=0$, there is an $X\in\mathcal C$ matching the two individual row covariances
   $$
      M_x X M_x^*= M_x M_x^*,\qquad M_y X M_y^*=M_y M_y^*. \tag{1}
   $$
   The cross covariance $M_x X M_y^*$ is free. Different pairs may use different ensembles.
3. The four-vector bound (3) below holds for every such pair and every pair of positive rank-two costs specified there. It fixes only a two-by-two covariance.

In the PPT problem these are also equivalent to [the orthogonal projector test (10)](ScalarCost.md). The costs, pivot and number of terms change together. The four vectors are for one test. A rank-six state itself needs at least six vectors.

PPT guarantees (1) for pairs sufficiently close to having intersecting kernels, including near equal rows. Section 5 gives an exact PPT obstruction to insisting that the row relations in (1) or in (10) come from the tested row pair. The unrestricted bound is open.

## 1. Two orthogonal fibers for an indefinite form

Let $G$ be a Hermitian form on coefficient space, strictly positive on every nonzero admissible vector. Then there are $x,y$ such that
$$
             u^*Gv=0\quad (u\in K_x,\ v\in K_y). \tag{2}
$$
In particular these two planes are disjoint and $x\ne y$.

**Proof.** The bundle $K$ of row kernels on $\mathbb{CP}^2$ is the kernel of a surjection from the trivial six-bundle to $\mathcal O(1)^{\oplus4}$. Thus $c(K)=1-4h+10h^2$ with $h$ the hyperplane class. Over the product of two copies, use subscripts 1 and 2 for the pullbacks. The pairings in (2) define a continuous section of
$$
                 \overline{K_1}^{\,*}\otimes K_2^* .
$$
This has complex rank four. Its top Chern class is **$120 h_1^2 h_2^2$**. Indeed write $a_1,a_2$ for the roots on the first factor, $b_1,b_2$ for those on the second. In $\prod_{i,j}(a_i+b_j)$ the only terms that survive are
$$
 (a_1^2+a_2^2)b_1b_2 + a_1a_2(b_1+b_2)^2.
$$
Substitution gives $(16-20)10+10\cdot16=120$. This uses the [splitting principle and the top Chern obstruction](https://people.math.harvard.edu/~dafr/M392C-2012/Readings/BottTuChap4.pdf). A nowhere-zero section would split off a trivial complex line, forcing the class to vanish. At a zero any nonzero common vector of the two planes would contradict strict positivity. This proves (2). The characteristic number alone gives no count of distinct pairs for a particular $G$.

For a disjoint pair write $E=(K_x+K_y)^\perp=V_x\cap V_y$. It has dimension two. Use the direct sum
$$
             q=e+a+b,\qquad e\in E,\ a\in K_x,\ b\in K_y .
$$
Only $E$ is required to be orthogonal to the other summands. The $x$ row sees exactly $(e,b)$ up to an invertible change, since its kernel is $K_x$. Likewise the $y$ row sees $(e,a)$. Thus (1) specifies every covariance block in these coordinates except the $a,b$ cross block and its adjoint. The target in the new coordinates is the transformed covariance of $I_6$.

If $I_6\notin\mathcal C$, strict separation and then a sufficiently small positive identity shift give such a $G$ with negative trace, nonnegative on $\mathcal C$ in trace pairing. Use its pair (2). The missing block has zero coefficient in $q^*Gq$, so (1) gives $\operatorname{tr}(GX)=\operatorname{tr}G<0$, impossible. Conversely the identity itself works if available.

## 2. Four vectors and a shared two-dimensional pivot

At a disjoint pair, take any two positive semidefinite forms $C_x,C_y$ on coefficient space satisfying
$$
 \begin{split}
 &\operatorname{rank} C_x=\operatorname{rank} C_y=2,\quad
 C_x K_x=C_y K_y=0,\\
 &C_x|_{K_y}\succ0,\qquad C_y|_{K_x}\succ0 .
 \end{split}
$$
Restrictions here mean compressions. Each cost is a measurement on just its named row, since $C_x=M_x^*D_x M_x$ for a positive rank-two form $D_x$ on four-space, and likewise for $y$. Set $C=C_x+C_y$ and normalize $\operatorname{tr} C=1$. Let $P_E$ be orthogonal projection to $E$.

The bound to prove is
$$
 \boxed{\quad
 \min \sum_{j=1}^{m} q_j^*C q_j\ \le 1,\qquad
 m\le4,\quad q_j\ \text{admissible},\quad
 e_j=P_E q_j,\quad \sum_j e_j e_j^*=I_E .
 \quad} \tag{3}
$$

Indeed a matching ensemble in (1) has this pivot and costs exactly one. Keep at most four terms without increasing cost. Delete any term with zero pivot. When there are more than four, a real dependence of the two-by-two pivot projectors has both signs. Adjust the weights along this dependence in the direction of nonincreasing cost until a weight vanishes, then repeat. Existence of some feasible frame independently of (1) follows from Section 3. The minimum is attained because $C$ is positive definite on $K_x+K_y$. Hence the cost and the bounded pivots together bound all vectors in a minimizing sequence.

Conversely, take a strict negative-trace separator $G$ and use (2). For isometric inclusions $U_x,U_y$ of the respective kernel planes, define
$$
 C_x= G U_y (U_y^*G U_y)^{-1} U_y^*G,\qquad
 C_y= G U_x (U_x^*G U_x)^{-1} U_x^*G .
$$
Before trace normalization these obey all the row conditions. Moreover $C-G$ kills $K_x+K_y$, so $C-G=P_E^* B P_E$ for a Hermitian $B$ on $E$. Here the projection has codomain $E$. Now $\operatorname{tr}B>\operatorname{tr} C$ and any feasible ensemble costs at least $\operatorname{tr}B$, by nonnegativity of $G$ on its terms. Dividing both forms by $\operatorname{tr} C$ contradicts (3).

This reduction does not require varying a displacement separately. The two row costs include the correlations with $E$. They need not be orthogonal projections.

## 3. An explicit problem on two-by-two matrices

For the chosen pair let $W=K_x+K_y$. Away from the quartic
$$
                    \det (M_z|_W)=0
$$
in fixed bases, define maps from $E$ by
$$
 L_z e=e-(M_z|_W)^{-1} M_z e,\qquad D(z)=L_z^* C L_z .
$$
Then $L_z$ maps $E$ onto $K_z$ with $P_E L_z=I_E$. Everything here can be evaluated by solving four linear equations. One may use any basis of $W$.

**The quartic is not identically zero.** Consider the map
$$
 \mathbb{CP}^2\times\mathbb{CP}^3\longrightarrow\mathbb{CP}^5,
 \qquad ([u],[d])\longmapsto [F^*(u\otimes d)] .
$$
It is linear projection on the Segre variety, with center disjoint from that variety by the product-free kernel condition. Every fiber is finite. Indeed the center is a hyperplane in the projective preimage of a point under the linear projection. A positive-dimensional projective subset in this preimage would meet that hyperplane by [projective dimension](https://stacks.math.columbia.edu/tag/0B2R). Consequently the inverse image of the projective line $\mathbb P(E)$ has dimension at most one. A singular restriction $M_z|_W$ gives a nonzero $d$ with $M_z^*d\in E$, hence $[\bar z]$ belongs to the first projection of this inverse image. This proves the claim.

**No exceptional lifts need be discarded in the bound.** The kernels vary continuously with $z$. Approximate each admissible vector in a singular fiber by vectors in neighboring nonsingular fibers, for example by orthogonal projection. To restore the exact pivot after approximating a finite frame, first shrink the approximants by a common factor tending to one so the resulting covariance is at most $I_E$. Lift the small positive deficit with any one fixed regular $L_z$ using the spectral decomposition of the deficit. The extra cost tends to zero. Eliminate weights as in Section 2. Thus the minimum in (3) equals the infimum over at most four regular lifts.

A useful dual description of its value is
$$
             \max_{B=B^*}\{\operatorname{tr}B:B\preceq D(z)
                        \text{ for every regular }z\}. \tag{4}
$$
For the proof, let the prescribed pivot be a variable positive matrix $D$. The infimum over finite ensembles is convex and positively homogeneous in $D$, bounded below by zero and above by $\operatorname{tr}(D(z_0)D)$ at any fixed regular direction $z_0$. At $I_E$ there is a supporting linear functional $\operatorname{tr}(B D)$, with zero constant by homogeneity. Its bound extends to singular targets by mixing with $I_E$. Testing a single regular lift gives the constraints in (4). Conversely those constraints give the bound for every ensemble by continuity. This proves equality with attainment on the dual side.

For instance write $D(z)=d_0(z)I+\mathbf d(z)\cdot\boldsymbol\sigma$ in the usual three Pauli matrices. A violation of (3) is equivalent to existence of a real $t>1/2$ and a point $\mathbf b\in\mathbb R^3$ satisfying
$$
             \|\mathbf b-\mathbf d(z)\|\le d_0(z)-t
                   \quad\text{for every regular }z. \tag{5}
$$
A negative right side makes that constraint impossible. This follows by taking $B=tI+\mathbf b\cdot\boldsymbol\sigma$ in (4). It leaves a precise question about how PPT constrains a family of balls. A finite sample with common intersection cannot certify a violation.

## 4. A region where PPT suffices

Assume now that $R^\Gamma\succeq0$ for the partial transpose on the first party. There is an open neighborhood of
$$
              \{(x,y):K_x\cap K_y\ne0\}
$$
on which the two individual covariances in (1) can always be matched. This includes all sufficiently close rows, uniformly for the fixed input. In fact the target lies in the relative interior of the image of $\mathcal C$ under the two covariance maps there.

To see this, failure of that interior property gives a nonzero Hermitian form
$$
          G=M_x^*H_x M_x+M_y^* H_y M_y,\qquad
          G\in\mathcal C^*,\qquad \operatorname{tr}G\le0 .
$$
Indeed separate in the linear image of the Hermitian space, using the [full span](Directions.md) of $\mathcal C$. Relative interior is unchanged on taking the closure of a convex cone. Normalize $G$ to unit norm. Every such form satisfies the orthogonality identity (2) at the given pair by its displayed row representation. If failing pairs converge to an intersecting pair, a limit of the normalized forms still satisfies (2) by continuity of the kernel planes. For $x=y$ this would make the whole two-dimensional compression zero, excluded by [AllQuotients, Section 4](AllQuotients.md). For $x\ne y$ a common nonzero vector gives a product after applying $F$, and its quadratic value is zero, also excluded there. This proves the claim by compactness.

For disjoint pairs allow $C_x,C_y$ of rank at most two with the same row annihilations and total trace one. Suppose one cost is singular in compression to the opposite kernel. If the total cost is supported on $E$, the pivot fixes its value at one. In all other cases there is a strict saving. Indeed some nonzero admissible $a\in W$ is killed by both costs and by $P_E$. The identity projected off $a$ is interior by [the one-direction quotient theorem](AllQuotients.md). Perturb the projected identity by subtracting a small projector on a direction of $W\cap a^\perp$ with positive cost. It is still attainable in the quotient and preserves the pivot. Lift and eliminate weights as before. This argument gives a strict saving for the infimum without needing compactness of the lifts.

## 5. Why the tested two rows cannot supply all the relations

**Update.** [Phases, Section 5](Phases.md) gives an exact positive certificate matching the two individual row covariances here with just one vector outside the tested line. The same note gives correlation bounds for the ball test in Section 3.

It is tempting to prove (1) using only vectors whose two tested rows are proportional, allowing zero rows. These are exactly the vectors with some row relation in the line spanned by $x,y$. This restriction fails even for the separate covariances, and even for the fixed budget of [ScalarCost, (10)](ScalarCost.md).

### State and separating form

All integer arrays and rational operations are specified in [verify_row_covariances.py](verify_row_covariances.py). Here $h=(a,b,c)$ denotes three two-component blocks in **unwhitened** coordinates. Use the map $N$ whose three output rows, viewed as columns, are
$$
                10000(a,b),\qquad 10000(b,c),\qquad E_0 h ,
$$
where $E_0$ is the complex four-by-six integer matrix called E in the checker. Write $K_0$ for the array KR plus $i$ times KI and $H$ for HR plus $i$ times HI. The first and last two-block cross term of $H$ is zero. Put
$$
 S=H_{0:2,:},\qquad A=H_{0:2,0:2}\succ0,\qquad T=54599446926 .
$$
Use $K_0$ with the following correction added just to its first two-by-two principal block to obtain $K$.
$$
                 A^{-1}(TA-S K_0 S^*) A^{-1}.
$$
Then $S K S^*=T A$. The example is $R=N K N^*$, with $F=N K^{1/2}$ and $h=K^{1/2}q$. Exact leading principal minors give $K\succ0$ and $R^\Gamma\succ0$. Thus the ranks are $(6,12)$ and the kernel is product-free, by partial conjugation. Normalize by trace if desired.

If the first two rows are dependent, then
$$
               h=D(u,v)d,\qquad
 D(u,v)=\begin{pmatrix}u^2 I_2\\uv I_2\\v^2 I_2\end{pmatrix}
$$
for some $[u:v]\in\mathbb{CP}^1$ and $d\in\mathbb C^2$. Indeed for a finite ratio the blocks are successive multiples in geometric progression, and the two endpoints allow either outer block alone. The checker proves
$$
       D(u,v)^* H D(u,v)\succ0,\qquad
       \operatorname{tr}(H K)=-\frac{1669584589726148}{5857511}<-\frac T{200}.
$$
The expectation of $H$ is determined just by the two separate covariances of $(a,b)$ and $(b,c)$. This proves impossibility in (1) under the restriction.

### The orthogonal cost

Take $x$ to select the **second** row and $y$ the first. Write
$$
       P=S^*A^{-1}S,\qquad Q=K^{1/2} P K^{1/2}/T .
$$
The normalization makes $P K P=T P$, so $Q$ is an orthogonal rank-two projector. It measures only the first row because $S$ kills the last block. The first block row and column of $P-H$ vanish. Therefore the pivot condition in (10), which fixes the covariance of the second row, implies
$$
 \sum_j \|Qq_j\|^2
   =\frac{\sum_j h_j^*P h_j}{T}
   \ge \frac{\operatorname{tr}((P-H)K)}{T}
   =2-\frac{\operatorname{tr}(H K)}{T}
   >2+\frac1{200}
$$
whenever all relations lie in the tested line.

The restricted frame constraint by itself is feasible. The covariance of $(b,c)$ is positive definite with positive definite partial transpose, since up to scale it is the compression to the first two rows and the last two columns. Thus it is interior to the two-by-two separable cone by the [PPT theorem](https://arxiv.org/abs/quant-ph/9605038). Product terms with nonzero last row suffice by density and interior, for instance by approximating the vertices of a surrounding simplex. All such terms lift to the displayed $D(u,v)d$. Hence the failure concerns the cost itself.

### What the exact checks cover

For positivity on the entire projective line use the two charts $(1,z)$ and $(z,1)$ with both real coordinates of $z$ in $[-1,1]$. They cover because one may take $|z|\le1$. On each square the checker proves positivity of the first principal entry and determinant using strictly positive Bernstein coefficients after subdivision. On $[0,1]$ the degree-$n$ coefficient of $t^j$ at index $i$ is $\binom{i}{j}/\binom{n}{j}$ in this basis by the binomial theorem. Apply this in both variables after the affine coordinate change. Repeated adjacent averaging gives coefficients on the two halves, by expanding the Bernstein basis under the two half-interval substitutions. The code clears positive common denominators and uses integer addition and shifts. The four certificates use 7, 49, 22 and 61 leaf squares, respectively, at depth at most five.

The state itself has Schmidt number **two**. Separability would give a decomposition with the first two rows dependent in every term, already excluded. The positive certificate supplies 36 vectors with row relations of the form $(s,s,t)$ or $(s,-s,t)$ with $t\ne0$. Each row of RAYS records the real and imaginary parts of three row coefficients, two free coordinate indices and one complex numerator. Set the two free values to that numerator and $100000$, solve the four remaining equations by Cramer's rule and clear the determinant. The checker verifies rank two and solves the real 36-dimensional linear system expressing $K$ as a sum of the resulting projectors. The system is nonsingular and all weights are positive. This also places $K$ in the interior of the admissible cone in these coordinates. In particular the unrestricted cost in (10) is at most two.

Numerical searches helped choose the arrays. The certificate itself uses only exact arithmetic. Run `python -B verify_row_covariances.py` with SymPy and assertions enabled. The geometric and convex arguments are written proofs for independent review. There is no Lean verification or priority claim.
