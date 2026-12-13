# Three zero-cost rays and a sharp loss for two corrections

This example concerns the improvement bounds in [TwoCorrections](TwoCorrections.md). On a **fixed** rank-six PPT operator with positive definite partial transpose we vary only the cost. For all sufficiently small $\epsilon>0$,
$$
          m_3=m_*=0,\qquad m=\Theta(\epsilon),\qquad
          m-m_2=\Theta(\epsilon^2).
$$
The real PPT budget is **above** $m$ here. This example rules out a linear transfer in general. It leaves open the budget question when the line alone fails.

## 1. Data

For $h=(a,b,x,y,c,d)^T\in\mathbb C^6$, let $N h$ vectorize in row order the matrix
$$
 \begin{pmatrix}
  a&b&x&y\\ b&x&y&c\\ x&y&c&d
 \end{pmatrix}.
$$
Use $R=N K N^*$ with $K=\operatorname{diag}(10,2,1,6/7,2,10)$. The rank is six. All leading principal minors of $R^\Gamma$ are positive, as checked in [the exact script](verify_two_corrections.py). This also excludes product vectors in the kernel by partial conjugation. Test the first and last rows. The raw pivot $(x,y)$ has covariance $B=\operatorname{diag}(1,6/7)$.

Set $k=6/5$, $z=c+x$, $w=z-2(x+k y)$ and
$$
 C_0=|a+x|^2+|b-y|^2+|d-y-kz|^2,\quad C_1=|w|^2,\qquad
 C_\epsilon=C_0+\epsilon C_1 .
$$
For $\epsilon>0$ this is a valid pair of rank-two row costs. On the last outer block the two linear parts are $(-k,1)$ and $(1,0)$, independent. The budget and an upper bound on the line minimum are
$$
  \beta=\frac{5081+1389\epsilon}{175},\qquad
  m\le M\epsilon,\qquad M=4(1+k^2\cdot 6/7)=1564/175 .
$$
For the latter use the two pivot axes with $a=-x,b=y,c=-x,d=y$. These are line terms. Dividing all costs by $\beta$ leaves the saving ratios unchanged.

## 2. Six transverse directions

In $V=\ker C_0$ write $h=(-x,y,x,y,z-x,y+kz)$. In the three independent directions
$$
  A=(-1,0,1,0),\quad D=(0,1,0,1),\quad E=(0,0,1,k)
$$
the tested rows are $xA+yD$ and $-xA+yD+zE$. They are dependent exactly on the three coordinate axes of $(x,y,z)$. The functional $(-k,-1,-k,1)$ annihilates those three directions and evaluates to $w$ on the middle row $(y,x,y,z-x)$. Thus admissibility implies
$$
                   wxy=wxz=wyz=0.
$$
Equivalently the three polynomials are linear combinations of the full three-row minors on $V$. On $w=0$ the minors in order of omitted column are
$$
        \frac1{25}(-12,10,-12,-10)(x+2y)(5x^2-4xy+3y^2).
$$
There are just three further rays, given by $x=1,\ y=t,\ z=2(1+kt)$ with
$$
              t=-\tfrac12,\quad(2+i\sqrt{11})/3,\quad(2-i\sqrt{11})/3 .
$$
These are the only nonzero admissible rays with $C_\epsilon=0$. Their raw pivots $(1,t)$ resolve $B$ with weights $4/7,3/14,3/14$ respectively, so $m_3=m_*=0$. No two of the slopes lie on opposite real rays. Hence no two can cancel the off-diagonal entry with positive weights, and $m_2>0$ by attainment.

At each axis $w\ne0$ and the pairwise products give two independent differentials in a projective chart. At each of the other three rays $xy\ne0$ gives the transverse equation $w=0$, and the cubic has a simple root on that plane. In particular the restricted minor Jacobian has complex rank two at all six rays.

## 3. Quantitative loss

There is a constant $A_0$ such that every admissible $h$ has distance at most $A_0\sqrt{C_0(h)}$ from the union of the six complex lines. For line terms we can restrict the union to the three axes in $V$.

To prove this, work on the unit sphere. Keeping $x,y,z$ and replacing $a,b,d$ by their values in $V$ moves $h$ a distance $\sqrt{C_0(h)}$. The relevant minors of this projection are $O(\sqrt{C_0(h)})$ by bounded derivatives and their vanishing at $h$. Near each projective zero, two independent minor differentials bound the distance to that ray by a constant times the minor residual, by the inverse function theorem in a chart. For the line case use the two-row minors and their pairwise products on $V$. Compactness covers the complement and homogeneity removes the normalization.

Take an $m_2$ optimizer with at most four terms and let $D_0$ be the total $C_0$. We have $D_0\le M\epsilon$ and total $C_1\le M$. All vectors stay bounded for $0<\epsilon\le1$, since the pivot bounds $x,y$, then $w$ bounds $z$ and $C_0$ bounds the remaining coordinates. Replace the terms by nearby rays as above, with line terms going to axes. This changes each entry of the pivot covariance and the total $C_1$ by $O(\sqrt{D_0})$.

On the axes $\bar x y=0$. The other at most two replaced terms contribute $\sum_i \lambda_i t_i$ to this moment, with $\lambda_i=|x_i|^2$. Its magnitude is at least a fixed positive constant times $\sum_i\lambda_i$, by compactness of the finitely many segments joining pairs of slopes, all missing zero. Thus $\sum_i\lambda_i=O(\sqrt{D_0})$. Both diagonal pivot entries are therefore supplied by the axes up to $O(\sqrt{D_0})$. On those axes $C_1$ is respectively $4|x|^2,4k^2|y|^2,|z|^2$. It follows that
$$
       m_2\ \ge\ D_0+\epsilon(M-O(\sqrt{D_0}))
                  \ \ge\ M\epsilon-O(\epsilon^2)
$$
by completing the square. Together with $m_2\le m\le M\epsilon$ this already proves $(m-m_2)/m\to0$.

For the reverse order bound choose a line optimum with at most four terms. One has $|x|\ge1/2$ by the pivot constraint. Its slope $a/x$ tends to $-1$ since its $C_0$ tends to zero, so the line cost matrix at that slope stays bounded. The optimal dual is bounded above by the line matrix at $-1$ and has bounded trace, hence is bounded. The selected contact therefore has bounded slack eigenvalue and normalized pivot squared length at least $1/4$. In [equation (23)](TwoCorrections.md) this bounds $1/L$ from above uniformly. Since $g=m=\Theta(\epsilon)$, that equation forces $m-m_2=\Omega(\epsilon^2)$. This proves the stated orders.

Run **python -B verify_two_corrections.py** with SymPy and assertions enabled. It checks the matrix data, budget, polynomial identities, Jacobians, slopes and weights exactly. The compactness and asymptotic arguments are written proofs for review.
