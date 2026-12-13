# Varying the third row inside the PPT kernel constraints

This refines [the local boundary theorem](LineBoundary.md) when the two-row partial transpose is singular. We retain its notation and hypotheses on the matching, $K\succ0$ and the full PPT input with product-free kernel. Let $d$ be the real dimension of the span of the inward normals $\mathcal F$, and let $t>0$ be the nullity of the two-row partial transpose.

**Claim for review.** The uniform one-correction conclusion holds generically **inside the complex linear space of third rows allowed by the kernel equations** if
$$
                   d\le4,\qquad\text{or}\qquad t=1,\ d\le6.
$$
In particular this applies generically among extensions for which the Schur complement on the third row is positive definite. It makes no measure claim within a smaller stratum where that complement is necessarily singular.

## 1. The linear space

Let $P$ be the kernel of the two-row partial transpose. It contains no product because the original two rows are jointly in balanced coordinates and every nonzero linear combination is onto. A product in the new kernel would give a product in the old one by partial conjugation. For $(p_1,p_2)\in P$ positivity of the whole partial transpose forces
$$
                    L_1 K N^*p_1+L_2 K N^*p_2=0.
$$
Write $\mathcal E$ for the linear space of $N$ satisfying these equations. They are exactly the cross-block range conditions for the Schur complement. Relative to the Hilbert-Schmidt pairing, $\mathcal E^\perp$ consists of sums
$$
         \sum_{\ell=1}^r\sum_{i=1}^2 p_{\ell i}(K L_i^* y_\ell)^*,
         \qquad (p_{\ell1},p_{\ell2})\in P,\quad y_\ell\in\mathbb C^4. \tag{1}
$$
In any nonzero such matrix we may take the $r$ pairs independent and also the $r$ vectors $y_\ell$ independent, by factoring the coefficient matrix in bases of the two spaces.

**Rank lemma.** No nonzero matrix in (1) has rank one. For a rank-two member, its adjoint range after applying $K^{-1}$ is contained in one of
$$
       \operatorname{span}(L_1^* y,L_2^* y),\qquad
       \{(a f,b f,c f):a,b,c\in\mathbb C\}                 \tag{2}
$$
for some $y\ne0$ or $f\ne0$.

To see this, factor (1) as $A B^* K$ with $2r$ columns of $A$ given by the $p_{\ell i}$ and corresponding columns of $B$ by $L_i^*y_\ell$. Every nonzero scalar combination of the two row projections on the span of the pairs is injective by product exclusion. So $\operatorname{rank} A\ge r+1$. Equality to $r$ would give a square pencil invertible everywhere on the projective line, impossible by its homogeneous determinant. In particular $r\le3$. The same argument gives $\operatorname{rank}B\ge r+1$ by injectivity of every nonzero combination of $L_i^*$. Thus the rank of (1) is at least $(r+1)+(r+1)-2r=2$.

For rank two both bounds must be equalities. Write $D=\operatorname{span}(y_\ell)$. The intersection of $L_1^*D$ and $L_2^*D$ consists of $(0,f,0)$ for which both $(0,f)$ and $(f,0)$ belong to $D$. It must have dimension $r-1$, which excludes $r=3$ because a three-plane cannot contain both full coordinate blocks. When $r=2$, $D$ therefore consists of $(a f,b f)$ for a fixed $f$, giving the second possibility in (2). When $r=1$ we have the first.

## 2. Two independent equations for every nullity

Choose a basis $h_1,\ldots,h_s$ from the matching vectors as in [Section 2](LineBoundary.md#2-counting-the-contacts-and-their-tangent-spaces), so $s=5$ or $6$. Consider a potential nonzero normal $H$ nonnegative on all admissible terms. As in Section 6 there, $Hh_j=M_j^* b_j\ne0$ for every selected contact by [AllQuotients](AllQuotients.md). The equations on $N$ are
$$
                   b_j^* N h_j=0.
$$
Their representing matrices $G_j=b_j h_j^*$ remain nonzero modulo $\mathcal E^\perp$ by the rank lemma.

They span at least two complex dimensions modulo $\mathcal E^\perp$. Otherwise, for each $j>1$, some linear combination with both coefficients nonzero of $G_1,G_j$ would have rank two and lie in $\mathcal E^\perp$. Its adjoint range is $\operatorname{span}(h_1,h_j)$. Put $Z_j=K^{-1}h_j$. Then each pair $Z_1,Z_j$ must lie together in some space of type (2).

To check the impossibility, identify $(a,b,c)$ with the vector of binary quadratics $a X^2+b XY+cY^2$. A plane of the first type consists of the multiples of one fixed vector of linear forms by scalar linear forms. If the two scalar components of $Z_1$ are independent, they have at most one common projective linear factor. Thus at most one first-type plane is available, by division, and no second-type space. If instead $Z_1$ has a fixed vector direction $f$, division by any common factor preserves that direction. Then all available planes lie inside the same three-space of the second type. Neither alternative permits $s\ge5$ independent vectors.

## 3. A third independent equation at nullity one

Now fix a generator $(p_1,p_2)$ of $P$. In (1) a matrix is determined by one $y$, and every nonzero $y$ gives rank two. The $G_j$ are independent before restriction because the $h_j$ are. Let $D$ consist of $y$ for which the corresponding matrix lies in their span. The dimension lost in restricting to $\mathcal E$ is exactly $\dim D$.

If $s=5$, take a nonzero $z$ orthogonal to the span of the $h_j$. Both $L_1 K z,L_2 K z$ are orthogonal to $D$ by (1) and independence of $p_1,p_2$. They are independent. Indeed the matching covariance $K'$ kills $z$, so $Kz=(K-K')z$ has middle block zero. Both outer blocks must be nonzero since the difference has only the outer cross block and $z^*Kz>0$. Thus $\dim D\le2$.

If $s=6$ and $\dim D=4$, the adjoint ranges over all $y$ span six-space since $L_1,L_2$ are jointly injective. Consequently every $G_j$ occurs with a nonzero coefficient in some such combination. All $b_j$ then belong to $\operatorname{span}(p_1,p_2)$ by applying the combination to a vector dual to $h_j$. This puts all $Hh_j$ in the sum of the two images of that two-plane under $L_i^*$, giving $\operatorname{rank}H\le4$. This contradicts the [rank-five lower bound for supporting forms](AllQuotients.md). Thus $\dim D\le3$.

In either case at least three independent complex equations remain.

## 4. Incidence count

Restrict the unit sphere of the span of $\mathcal F$ to forms with every $Hh_j\ne0$ and rank at least five. Both conditions are necessary for a full supporting form as just explained. For each such normal the restrictions to $\mathcal E$ have rank at least $k=2$, or $k=3$ if $t=1$. Locally solve $k$ independent equations using nonzero minors in coordinates of $\mathcal E$. The dimension of the resulting parameter space is at most
$$
             \dim_{\mathbb R}\mathcal E-2k+d-1.
$$
For $d\le2k$ the projection to $\mathcal E$ has measure zero, by the same chart argument as in [LineBoundary](LineBoundary.md). Outside this set no nonzero normal is nonnegative on all admissible terms. The finite-cover argument and the uniform per-cost proof there now apply. The statement concerns neighborhoods in the original balanced coordinates once such a third row is fixed.

These are written arguments for review. The case of higher-dimensional normal cones inside the constrained extension space is unresolved by this count.
