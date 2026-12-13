# Why a nonsingular row relation alone cannot replace PPT

**Obstruction for review.** There exists a positive operator on $\mathbb C^3\otimes\mathbb C^4$ of rank six, with product-free kernel, whose nine row blocks span dimension eight and obey the unique relation up to scale
$$
                     R_{11}+R_{22}=R_{33},
$$
yet its Schmidt number is three. Its partial transpose is **indefinite**. Thus this example defeats an extension based on the row relation alone. It does not answer the PPT question.

Compare [EqualRows](EqualRows.md). A singular nonzero Hermitian relation gives the Schmidt number bound already without PPT, and yields stability with PPT and product-free kernel. A nonsingular relation at a product-free kernel must be indefinite and reduces to the displayed case by invertible row changes and a choice of sign.

## 1. A required moment that rank-two terms cannot supply

Start with a map $F_0$ on $q=(a,b,x,y,u,v)^T$ whose three successive output rows are
$$
 A_0 q=(y,0,x,0),\qquad B_0 q=(0,y,0,x),\qquad Cq=(a,b,x,y).
$$
Write $F$ for any perturbation of Frobenius distance at most $\epsilon=10^{-5}$ with operator norm at most one for each individual row map. Suppose $q$ is a unit vector and $Fq$ has Schmidt rank at most two. Every three-column minor at $F_0 q$ then has modulus at most $3\epsilon$. Indeed the corresponding determinant at $Fq$ is zero, and we change one row at a time, using the row norm bound and Hadamard's inequality. The minors on the first three columns and on columns one, two and four give
$$
                |xy(a-y)|\le3\epsilon,\qquad
                |y(bx-y^2)|\le3\epsilon .
$$
Consequently
$$
     |a-y|\,|y|^3\le 3\epsilon |a-y|+|b|\,|xy(a-y)|
         \le 9\epsilon,\qquad
     |(a-y)\bar y|^3\le36\epsilon .
$$

If $F$ is injective and $FF^*$ has Schmidt number at most two, lift its decomposition back to a frame of these unit $q_i$ with positive weights $\lambda_i$, so $\sum_i\lambda_i q_i q_i^*=I_6$. The weights sum to six. The required moment gives a contradiction,
$$
     1=\left|\sum_i\lambda_i(a_i-y_i)\bar y_i\right|
          \le 6(36\epsilon)^{1/3}<1.
$$
This also explains the limiting construction. At zero perturbation, whenever $y\ne0$ the two minors force $x\ne0$ and $a=y$. The missing moment obstructs rank-two decompositions even after a small perturbation restores the two unused coordinates.

## 2. A rational perturbation preserving the relation

Use zero-based matrix indices here. Let $S$ be skew symmetric with $+1$ at
$$
            (2,1),(3,4),(9,11),(8,6),(3,11),(2,6)
$$
and $-1$ at the transposed positions, zero elsewhere. Set
$$
     n=10^6,\quad Q=(nI-S)(nI+S)^{-1},\qquad [A\ B]=[A_0\ B_0]Q,
     \qquad F=\begin{pmatrix} A\\B\\C\end{pmatrix}.
$$
Orthogonality gives $AA^*+BB^*=CC^*=I_4$, hence the relation and the three row norm bounds. The change has Frobenius norm at most $2\sqrt{12}/n$ by $Q-I=-2S(nI+S)^{-1}$ and skew symmetry. The [exact checker](verify_invertible_relation.py) verifies rank six of $F$, dimension eight of the block span and a negative principal minor of $(FF^*)^\Gamma$ on indices $1,4$.

For the product-free kernel test consider the fifteen maximal minors of $\alpha A+\beta B+\gamma C$. These homogeneous quartics span the entire fifteen-dimensional space of ternary quartics. Indeed evaluate at $(i,j,1)$ for $i,j\ge0$, $i+j\le4$, ordered by increasing $i$ then $j$, with the four-column choices in lexicographic order. The evaluation determinant reduces to $688$ modulo $1009$, with all denominators invertible there. Independence of the evaluations implies independence of the forms. They have no common projective zero since their span contains all three pure fourth powers. Thus every nonzero row combination is onto, as required.

Run **python -B verify_invertible_relation.py** with SymPy and assertions enabled. The moment proof is analytic. The checker verifies its polynomial identities and constants and all the finite matrix claims. No Lean verification is claimed.
