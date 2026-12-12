# An equivalent problem on the kernel of the partial transpose

This is an unrestricted reduction. It identifies a sufficient and necessary way to find **some** positive-partial-transpose (PPT) state of Schmidt number three. At an individual state the test is sufficient for Schmidt number three. Necessity uses an optimization that can change the state.

## Kernel criterion

Work on $\mathbb C^3\otimes\mathbb C^4$ with $\Gamma$ the first partial transpose. For a PPT state $R$ put
$$
 U=\operatorname{ran}R,\qquad L=\ker R^\Gamma,\qquad
 r=\dim U,\quad s=\operatorname{rank} R^\Gamma,\quad k=\dim L=12-s.
$$
Let $J$ have orthonormal columns spanning $L$. For every unit $v\in U$ of Schmidt rank at most two define the Hermitian $k\times k$ matrix
$$B(v)=J^*(vv^*)^\Gamma J.$$

**Theorem.** The following global statements are equivalent.

1. There exists a PPT state of Schmidt number three.
2. There exists an extreme PPT state $R$ with a $k\times k$ positive semidefinite $T$ of trace one such that
$$
 \operatorname{tr}(T B(v))>0
 \quad\text{for every such }v.
$$
3. There exists an extreme PPT state $R$ for which no convex combination of at most $k^2$ of the $B(v)$ is negative semidefinite.

For 2 and 3 restrict to $r,s\ge6$, $r^2+s^2\le145$ and no product in either kernel, so $k\ge2$. In 2 one may insist on $T$ positive definite on $L$. None of the statements is claimed to have been proved true or false here.

### Proof of the reduction

For 2 implies 1, every rank-at-most-two decomposition of $R$ would be supported on $U$. Taking weighted expectations of the strict inequality would give $\operatorname{tr}(T J^* R^\Gamma J)>0$, impossible. This direction uses no extremality.

For the reverse direction, suppose one PPT state has Schmidt number three. Strictly separate it from the closed convex cone of operators of Schmidt number at most two by a Hermitian $W$, nonnegative on all vectors of Schmidt rank at most two and negative in expectation on that state. Minimize $\operatorname{tr}(WX)$ over normalized PPT states. Take an extreme minimizer $R$, with value $-\alpha<0$.

Then $W+\alpha I$ belongs to the dual of the PPT cone, and hence
$$ W+\alpha I=S+Q^\Gamma,\qquad S,Q\succeq0.$$
For completeness, the sum of the two self-dual cones of positive semidefinite and partial-transposed positive semidefinite matrices is closed. For a converging sum the traces of the two positive factors are bounded by the trace of the sum. Extract converging subsequences. The dual of the sum is the PPT cone, so the claimed identity follows from the bipolar theorem.

Complementarity gives $SR=0$ and $QR^\Gamma=0$ since each of the two nonnegative trace pairings vanishes. Thus $Q=JT_0J^*$ and for every tested $v$
$$
 \operatorname{tr}(T_0 B(v))=v^*(W+\alpha I)v\ge\alpha.
$$
Here $Q\ne0$ since $W+\alpha I=S$ would vanish on $U$, which contains nonzero vectors of Schmidt rank at most two. For example, any one linear combination of the three rows imposes just four equations on $r\ge6$ coefficients. Normalize $T_0$ by its trace. Compactness gives a uniform strict margin, so a small mixture with $I_k/k$ is also possible. The rank and product-kernel restrictions follow from [the product-kernel obstruction](TenPlanes.md) and [the extreme rank bound](Symmetries.md).

Finally the convex hull of the $B(v)$ is compact. If it misses the closed negative semidefinite cone, strict separation gives a nonzero positive semidefinite $T$ satisfying 2, and conversely. If the hull meets that cone, a point of intersection is a combination of at most $k^2$ terms. Indeed the ambient real dimension is $d=k^2$. If the affine dimension is smaller, apply Carathéodory's theorem directly. Otherwise start at a point of intersection and move along $-I_k$ to the last point still in the compact hull. That point is still negative semidefinite and lies in a supporting face of dimension at most $d-1$. Any representation uses only points on that face, and Carathéodory there gives at most $d$ terms.

## What this saves

| Partial-transpose rank $s$ | Possible ordinary ranks $r$ | Size of $T$ | Mixture bound |
|---|---|---|---:|
| 10 | 6 | $2\times2$ | 4 |
| 9 | 6, 7, 8 | $3\times3$ | 9 |
| 8 | 6, 7, 8, 9 | $4\times4$ | 16 |
| 7 | 6, 7, 8, 9 | $5\times5$ | 25 |
| 6 | 6, 7, 8, 9, 10 | $6\times6$ | 36 |

For example at $(6,10)$ the absence of the strict witness can be certified with at most four vectors, even though reconstructing the state requires at least six. The combination need only be negative semidefinite **after compression of its partial transpose to the two-dimensional kernel**. Proving that every extreme state in the table has such a combination would settle the problem negatively. Finding one such combination for one state eliminates it as the optimizing extreme state in this proof. This is weaker than proving the individual state has Schmidt number at most two. A failed numerical search for a combination proves nothing. Conversely a proven strict witness at one state suffices to settle existence positively.

The matrix in 2 lifts to an ordinary witness by choosing $Q=JTJ^*$ and adding a large multiple of the orthogonal projection onto $U^\perp$ to $Q^\Gamma$. Strict positivity persists near the compact set of tested vectors, and the added term dominates on the remaining unit vectors of Schmidt rank at most two. The resulting operator has zero expectation on $R$, so subtracting a small multiple of the identity detects $R$.

## A topological restriction on low-rank witnesses

In this section $m$ is the rank of $T$, which might be smaller than $k$. Suppose the strict test succeeds and write $Q=\sum_{\ell=1}^m t_\ell t_\ell^*$. The following necessary bounds apply even before padding $T$ to full rank.
$$
 m=1\ \Longrightarrow\ r=6,\qquad
 m\ge2\ \Longrightarrow\ r\le 3m+2.
$$
In particular ranks seven and eight need at least two witness directions, and ranks nine and ten need at least three.

**Proof.** Let $R=FF^*$ with $r$ independent columns. For $[x]\in\mathbb{CP}^2$ define
$$
 P_x=\ker(x^T:\mathbb C^3\to\mathbb C),\qquad
 K_x=\ker((x^T\otimes I_4)F).
$$
These form complex vector bundles of ranks two and $r-4$ since there is no product in $\ker R$. The defining maps to the hyperplane line bundle $\mathcal O(1)$ and to its fourfold direct sum are surjective. With $h=c_1(\mathcal O(1))$, the total Chern classes are $c(P)=(1+h)^{-1}$ and $c(K)=(1+h)^{-4}$ in $\mathbb Z[h]/(h^3)$.

Reshape $Fq$ and $t_\ell$ as three-by-four matrices $V,D_\ell$. For $q\in K_x$, set $A_\ell=V D_\ell^*$. A direct expansion gives
$$
 (Fq)^* (t_\ell t_\ell^*)^\Gamma (Fq)
 =\sum_{a,b}\overline{(A_\ell)_{ab}}(A_\ell)_{ba}.
$$
Viewing $A_\ell$ as a tensor in $P_x\otimes\mathbb C^3$, this is the pairing with its swap. The part in $P_x\otimes P_x^\perp$ contributes zero, including all cross terms. On $P_x\otimes P_x$ the swap has eigenvalues $+1$ on symmetric and $-1$ on alternating tensors. Project each $A_\ell$ orthogonally to $\operatorname{Sym}^2 P_x$. The resulting continuous complex-linear bundle map
$$K\ \longrightarrow\ (\operatorname{Sym}^2 P)^{\oplus m}$$
is injective on every fiber. Otherwise the strict test would be nonpositive on a nonzero vector of Schmidt rank at most two.

By the [splitting principle and product formula](https://math.stanford.edu/~ralph/bookR4.pdf), roots $a,b$ for $P$ give roots $2a,a+b,2b$ for its symmetric square. Since $a+b=-h$ and $ab=h^2$, its total Chern class is $1-3h+6h^2$. The quotient bundle has rank $3m-r+4$ and class
$$
 (1-3h+6h^2)^m (1+h)^4
 =1+(4-3m)h+\tfrac32(m-1)(3m-4)h^2.
$$
The first Chern class is nonzero for every positive integer $m$. The second is nonzero for $m\ge2$. Thus the quotient has rank at least one for $m=1$ and at least two for $m\ge2$, proving the bounds. This leaves the full-rank kernel test possible in every row of the table.
