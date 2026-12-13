# How much of both row correlations does PPT recover?

We study [the ball intersection test (5)](RowCovariances.md) at ordinary rank six. Throughout, $R=FF^*$ acts on $\mathbb C^3\otimes\mathbb C^4$, $F$ has six independent columns, $R^\Gamma\succeq0$, and $\ker R$ contains no nonzero product. Write $M_x=(x^T\otimes I_4)F$ and $K_x=\ker M_x$. An admissible vector $q$ has $M_z q=0$ for some row relation $[z]$. For a tested pair $x,y$, call the relations in their projective line **on the line**. They require the two tested rows of $Fq$ to be dependent.

**Results for review**

* On a dense open set of pairs, there are coordinates in which the two rows are $(a,b)$ and $(b,c)$ with two-component blocks. Using just relations on the line, PPT lets us keep the three diagonal covariances and **at least $1/\sqrt3$ of both cross covariances with $b$**, with the same multiplier on both. There is a computable improvement for each input and a test for keeping both in full. The constant is sharp for a specified two-phase construction.
* A separate condition recovers the last cross block too and gives Schmidt number at most two for the **whole state**. This works on an open family including the extreme example of ranks $(6,10)$ from [TwoVectors](TwoVectors.md).
* On the [previous obstruction](RowCovariances.md), even $999/1000$ retention is impossible on the line. But **one vector outside the line is necessary and sufficient** to recover both individual row covariances in full. The same holds nearby. This is a result for that pair of rows. Matching on one pair alone does not decide Schmidt number.

The exclusion of common points above height one half in (5) remains open. The estimates here control correlations, with a separate conversion to a cost bound in Section 4.

## 1. Coordinates and the relevant dense set

Suppose $K_x\cap K_y=0$. Then $V_i=K_i^\perp$ for $i=x,y$ intersect in a two-plane $E$. Take two-by-four matrices $L,J$ such that the rows of $L M_x=J M_y$ are a basis of the common row space. Suppose stacking $J,L$ gives an invertible four-by-four matrix. Applying it to both outputs gives
$$
       a=J M_x q,\qquad b=L M_x q=J M_y q,\qquad c=L M_y q. \tag{6}
$$
The six coordinates are invertible since the two row maps are jointly injective. We call this a balanced pair. In particular the line terms are precisely
$$
            (a,b,c)=(u^2 d,uvd,v^2d),\qquad [u:v]\in\mathbb{CP}^1,\quad d\in\mathbb C^2 . \tag{7}
$$
This includes the endpoints with just one outer block. A lift back to the six coefficients is unique.

Here is a proof that balanced pairs form a dense open set. It uses only row surjectivity, which follows from the kernel assumption. First, the coefficient space contains no two-plane whose images under $F$ are all in $\mathbb C^3\otimes d$ for a fixed $d$. Otherwise projecting the output columns modulo $d$ would give dimension at most four in $3\otimes3$ with product-free orthogonal complement, impossible by the [product-free dimension bound](https://arxiv.org/abs/quant-ph/0405077).

For generic $x,y$ the kernels are disjoint. Otherwise, for fixed $x$, a common vector would give a product in $F K_x$ for every possible first factor killed by $x$, as $y$ varies. Indeed failure of disjointness is closed algebraic, so failure generically means failure everywhere. The projective line of $F K_x$ would contain infinitely many products, hence consist of products by the minor equations. Two independent rank-one matrices with independent first factors can span only products if the second factor is fixed. This was just excluded.

At a disjoint pair put $P=M_x K_y$ and $Q=M_y K_x$. These are two-planes. The kernels of $J,L$ in (6) are $Q,P$, respectively. Thus balance means $P\cap Q=0$. They cannot be equal. Modulo a common plane the entire pencil would act by two-by-two maps from the quotient by $K_x+K_y$, invertible at every projective parameter by row surjectivity. A homogeneous quadratic determinant must vanish somewhere.

Suppose then that generically $\dim(P\cap Q)=1$. The pencil $s M_x+t M_y$ has a unique linear kernel vector $q(s,t)=s u+t v$ up to scale. Indeed $u\in K_x$, $v\in K_y$ and $M_y u=-M_x v$ is a generator of the common line. The coefficients $u,v$ are independent. Every homogeneous quadratic kernel vector is this one times a linear polynomial. To check the dimension, write the quadratic as $s^2 u'+st w+t^2 v'$. Its middle coefficient must have $M_x w\in Q$ and $M_y w\in P$, which determine the outer coefficients uniquely. These are four independent scalar conditions. On $K_x+K_y$ they impose two independent constraints, one on each summand. The two remaining equations are $\ell M_x w=\ell M_y w=0$ where $\ell$ kills $P+Q$. They vanish on both summands and are independent by row surjectivity of the pencil.

Choose the coefficients of $q$ rationally on an open set by linear elimination. Vary $x$ or $y$ in the same direction $z$. Differentiating the pencil equation shows that
$$
                      s\,\partial_y q-t\,\partial_x q
$$
is a quadratic kernel vector, where the derivatives use that direction. At $(s,t)=(1,0)$ this implies that the projective class of $u$ does not vary with $y$. A rational function in characteristic zero with all these derivatives zero is constant in $y$. We obtain a rational projective map $[x]\mapsto [u(x)]$. Rescaling the row direction does not change the class by uniqueness. On a generic line its restriction is $[su+tv]$, again by uniqueness after reparametrization.

Represent the map by homogeneous polynomials of one degree after removing the common factor. The base set is then finite and a generic line misses it. The line restriction has degree one, so the polynomials are linear. This gives a nonzero linear map $U$ with $M_x Ux=0$ for all $x$. Rank one is impossible by injectivity of $F$. In rank two take a basis $e_1,e_2,e_3$ with $Ue_3=0$. Polarization gives $M_{e_i}Ue_j=-M_{e_j}Ue_i$. Thus both independent images $FUe_1,FUe_2$ have all their rows along the same column direction, excluded above. Rank three would give a nowhere-zero section of the kernel bundle $K(1)$. But $c(K)=1-4h+10h^2$ as in [the two-row argument](RowCovariances.md), so $c_2(K(1))=(10-4+1)h^2\ne0$. This contradicts the [top Chern obstruction](https://people.math.harvard.edu/~dafr/M392C-2012/Readings/BottTuChap4.pdf). This proves density, and openness follows from the rank conditions.

Consequently it suffices to prove **full** matching of both row covariances for balanced pairs, allowing arbitrary relations for the matching. At a disjoint limiting pair joint injectivity bounds the trace of any matching positive covariance uniformly near the pair. Pass to a convergent subsequence in the closed admissible cone. This argument does not pass a fractional guarantee through a singular change of coordinates.

## 2. A moment construction on a real line

Use the covariance of $(a,b,c)$ induced by $I_6$ and set
$$
 K_0=\begin{pmatrix} A&X&Z\\ X^*&B&Y^*\\ Z^*&Y&D\end{pmatrix},
 \qquad
 M=\begin{pmatrix}A&B\\ B&D\end{pmatrix},\qquad
 T=\binom{X}{Y^*},\quad T'=\binom{X^*}{Y}.
$$
In particular $B\succ0$. Our two row covariances fix every block except $Z,Z^*$. The partial transpose of the two-row compression, after the column change in (6) and reordering the four blocks as first, last, second, third, is
$$
      \begin{pmatrix}
         M&T&T'\\
         T^*&B&Z^*\\
         {T'}^*&Z&B
      \end{pmatrix}\succeq0 . \tag{8}
$$
This follows by swapping the off-diagonal four-by-four blocks before reordering. In particular $M\succeq0$.

For a phase $p$ of modulus one define
$$
      H_p=\frac{\bar p T+p T'}{2}=\binom{H_1}{H_2},\qquad
      a_p=\|M^{+1/2} H_p B^{-1/2}\|_{\rm op},
$$
where $M^{+1/2}$ denotes the positive square root of the Moore–Penrose inverse. Both $H_i$ are Hermitian. By (8), $T,T'$ take values in the range of $M$ and both normalized stacks $M^{+1/2} T B^{-1/2}$ and $M^{+1/2} T' B^{-1/2}$ are contractions.

For any $s\ge a_p$ there is a finite ensemble of (7) having diagonal blocks $s(A,B,D)$ and
$$
             X_p=p H_1,\qquad Y_p=\bar p H_2,\qquad Z_p=p^2 s B . \tag{9}
$$
In fact the block matrix with diagonal $sM,sB$ and off-diagonal $H_p$ is positive by the norm inequality on the range. Reordering gives the positive block Hankel matrix
$$
             \begin{pmatrix}
                sA&H_1&sB\\
                H_1&sB&H_2\\
                sB&H_2&sD
             \end{pmatrix}. \tag{10}
$$
It is a sum of projectors on $(d,r d,r^2 d)$ with real $r$, allowing $(0,0,d)$ at infinity. Multiplication of the first and last blocks by $p,\bar p$ now gives (9).

For completeness, in the positive definite case use the three two-column blocks of a Gram factor as six basis vectors. The shift from the first two blocks to the last two is symmetric on its domain by the Hankel identities. Extend it to a self-adjoint matrix by filling the missing block row by adjunction and the remaining diagonal block by zero. In an eigenbasis the three blocks have rows in the ratio $1:r:r^2$. Their Gram sum proves the assertion. In the singular case add a vanishing positive multiple of a positive definite Hankel matrix, for instance the sum for $r=0,1,2$ and both coordinate vectors. The limiting cone including infinity is closed by compactness of its normalized generating set. This projective endpoint avoids a nonsingularity assumption.

## 3. Recovering both cross blocks simultaneously

For any unit phase $p$ set $s_p=a_p+a_{ip}$. We can keep $A,B,D$ exactly, leave $Z$ free and recover
$$
          (\eta X,\eta Y),\qquad
          0\le\eta\le1,\quad \eta s_p\le1 . \tag{11}
$$
Indeed apply (9) for $p,ip$ with the minimum weights, then multiply both covariances by $\eta$. The cross terms add correctly since $p H_p+ip H_{ip}=T$, with the second entry understood as $Y^*$. Fill the unused diagonal weight by (10) with zero odd blocks. In particular $s_p\le1$ is sufficient for matching both row covariances exactly. If $s_p=0$ both cross terms vanish.

**Universal estimate.** Some choice of $p$ satisfies $s_p\le\sqrt3$. Put $U=M^{+1/2}T B^{-1/2}$ and $V=M^{+1/2}T' B^{-1/2}$. Then
$$
           2s_p=\|U+p^2 V\|+\|U-p^2 V\|.
$$
Triangularize the two-by-two contraction $U^*V$ by a unitary. Choose $p^2$ so that the two diagonal entries after multiplication by $p^2$ have equal real part $c$. The Hermitian part has eigenvalues $c\pm d$ with $0\le d\le1/2$ because the off-diagonal entry of the triangular contraction has modulus at most one. Using $U^*U+V^*V\preceq 2I$ gives
$$
       2s_p\le\sqrt{2+2d+2c}+\sqrt{2+2d-2c}
                 \le2\sqrt{2+2d}\le2\sqrt3 .
$$
This proves (11) with $1/\sqrt3$. No lower eigenvalue bound on $M$ is required.

### Sharpness for this choice of two stacks

The minimum of $s_p$ over phases can approach $\sqrt3$ even for separable inputs in our setting. This concerns the particular prescription using $H_p,H_{ip}$ and proportional diagonal blocks in (9). In this example all correlations can of course be kept by the original product ensemble.

Start with four terms
$$
     (a_j,b_j,c_j)=(z_j d_j,d_j,z_j^{-1}d_j),\quad
     d_j=(1,i^j)^T/2,\quad z_j=r_j e^{i\pi j/4},
     \quad(r_0,r_1,r_2,r_3)=(1,1,2,2).
$$
Here $B=I$ and $M=WW^*$ where the four columns of $W$ are $(r_j d_j,r_j^{-1}d_j)$. This matrix is invertible. Up to the common left unitary $M^{-1/2}W$, the rows of $U,V$ are $e^{\pm i\pi j/4}d_j^*$. Thus both are isometries and
$$
                 U^*V=\begin{pmatrix}0&0\\1&0\end{pmatrix}.
$$
Both norms in the sum for $2s_p$ are $\sqrt3$ for every phase.

Add two terms with $z_4=3,z_5=4$, $d_4=(1,2)^T,d_5=(1,3)^T$, with arbitrarily small positive weights. For each of the six terms use the three-row product
$$
                  (1,z_j^{-1},z_j^{-2})^T\otimes(z_j d_j,d_j).
$$
Any three first factors are independent by Vandermonde and any four second factors are independent by exact minors. Thus a product cannot be orthogonal to all six. The six triples $(a_j,b_j,c_j)$ are independent, so the state has rank six and the first two rows are balanced. The minimum of $s_p$ tends to $\sqrt3$ by continuity on the compact phase circle since the original $M,B$ were invertible.

## 4. Consequences for the ball test

Fix a cost $C$ as in [RowCovariances, Section 2](RowCovariances.md), normalized to trace one in coefficient coordinates. Let $\widehat C$ be its form in the coordinates of (6), obtained by pulling back along the inverse coordinate change. Its $a,c$ block vanishes because it is a sum of individual row costs. Put
$$
 S=\operatorname{tr}(\widehat C\operatorname{diag}(A,B,D)),
 \qquad \operatorname{tr}(\widehat C K_0)=1 .
$$
Fixing $B$ in our notation fixes the required pivot identity since the map $q\mapsto b$ restricts to an isomorphism on $E$. For any $\eta$ in (11) the recovered ensemble costs $S+\eta(1-S)$. Weight elimination keeping the pivot gives at most four terms at no higher cost. In the notation of [the ball inequality (5)](RowCovariances.md), every common point at height $t$ must therefore satisfy
$$
                     2t\le 1+(1-\eta)(S-1). \tag{12}
$$
The inference also holds for singular row relations by the continuity argument there. In particular $S\le1$ or $\min_p s_p\le1$ rules out violation. The factor $1/\sqrt3$ in (11) is a guarantee on correlations, not a constant factor bound on the total cost.

There is a stronger cost-specific exclusion. For a stack $W=(W_1,W_2)^T$ of two matrix blocks write $f(W)$ for the real linear contribution to the cost from $X=W_1,Y=W_2^*$ and their adjoints, with the other blocks zero. Put
$$
     \ell=f(T)=1-S,\qquad m=\sqrt{f(T')^2+f(iT')^2}.
$$
The ensemble for the single phase $p$ with $s=1$ is always available by contraction. Its stack is $(T+p^2 T')/2$. Minimizing over $p$ gives
$$
              2t\le S+(\ell-m)/2=1+(S-1-m)/2. \tag{13}
$$
Thus a violating pair of costs must satisfy $S>1+m$. More precisely, normalizing (9) by $a_p$ when positive shows it must satisfy
$$
              f(p H_p)>-a_p(S-1)
$$
for every such $p$. Zero $a_p$ gives a zero stack. These restrictions use all phases and can be imposed before searching for a common point of the balls.

### A sufficient condition for the whole state

We can also retain $Z$ under an extra condition. For $r>0$ and $0\le\epsilon<1$ put
$$
 W_r=\begin{pmatrix}r^2 B&B\\B&r^{-2}B\end{pmatrix},
 \qquad M_\epsilon=M-\epsilon W_r .
$$
Suppose $\|B^{-1/2} Z B^{-1/2}\|\le\epsilon$ and, for some unit $p$,
$$
  \begin{pmatrix}M_\epsilon&2 H_j\\ 2 H_j^*&(1-\epsilon)B\end{pmatrix}
               \succeq0,\qquad j=p,ip. \tag{14}
$$
Use half of each matrix in (14) in the Hankel construction with its indicated phase. Their outer cross blocks cancel. They recover $X,Y$ in full, leaving just $\epsilon W_r$ for the outer moment matrix, $\epsilon B$ for the middle covariance and $Z$ for the outer cross term.

When $\epsilon>0$, express $Z/\epsilon$ as $\sum_j \lambda_j B_j$ with $|\lambda_j|=1$, $B_j\succeq0$, $\sum B_j=B$. Indeed a contraction is the average of two unitaries by a singular value decomposition, writing each singular value as the average of two unit phases. Spectrally decompose these unitaries and undo the whitening. For each term choose $p_j^2=\lambda_j$ and use
$$
           (r p_j d,\ \pm d,\ r^{-1}\bar p_j d)
$$
with equal sign weights and $d$ of total covariance $\epsilon B_j$. These are line vectors and supply precisely the residual. The zero case needs no residual. This gives $K_0$ itself and hence Schmidt number at most two, even without PPT if (14) and the other assumptions on coordinates and $Z$ hold.

For example use the first and third Hankel rows of [the extreme state of ranks $(6,10)$](TwoVectors.md). In the given Hankel coordinates,
$$
 A=\operatorname{diag}(85/7,3),\quad B=I,\quad D=\operatorname{diag}(3,85/7),
 \quad X=Y^*=\begin{pmatrix}0&1/2\\0&0\end{pmatrix},\quad Z=0 .
$$
The two inequalities are strict at $p=1,\epsilon=0$ by the exact checker. Fix $r=1$ and then fix a sufficiently small positive $\epsilon$ so both remain strict and the bound on $Z$ has slack. This proves the assertion in a neighborhood among rank-six inputs. Balanced coordinates can be chosen continuously there by solving constant-rank linear systems. This is another proof for the example, whose Schmidt number was already known.

## 5. One vector using the third row

For the fixed pair in [the rank $(6,12)$ obstruction](RowCovariances.md), use the same $N,K,H$ as in that example. Divide out the common row scale $10000$ in the first two rows, so $K_0=K$ in the coordinates above. The separator $H$ has zero $a,c$ block and is positive on every nonzero line vector. With $G_0=\operatorname{diag}(A,B,D)$ the exact checker gives
$$
             0<\operatorname{tr}(G_0 H)
              <\frac{999}{1000}\operatorname{tr}((G_0-K)H).
$$
Thus even $999/1000$ in (11) is impossible using only the line. The proof of positivity on the whole line is rerun in the checker. In particular the best universal retention factor when arbitrary line ensembles are permitted is in $[1/\sqrt3,999/1000)$.

**One extra vector suffices to match (1) of RowCovariances in full.** Use the relation $(-i,-1,4)$ for that vector. For the three successive four-row blocks $N_0,N_1,N_2$ of $N$ solve
$$
              (-i N_0-N_1+4N_2)h=0
$$
with $h_0=100000$ and $h_2=39189-23777 i$ using zero-based indices. The four other coordinates are uniquely determined. The checker multiplies by the common determinant, which rescales the weight. The two tested rows of this vector are independent.

The remaining 27 vectors are of the form (7), specified by ON_LINE in [the checker](verify_phases.py). Keep exactly the real coordinates of a six-by-six Hermitian matrix other than the outer cross block and its adjoint. The resulting dimension is $36-8=28$. The 28 projected projectors are linearly independent and the unique weights for the projected $K$ are all positive by exact integer linear algebra. This matches the two row covariances simultaneously. It makes no prescription for the missing block. The previous 36-vector certificate is still the separate check for the complete state.

Consequently for **every** test (3) at this pair we may take at most four vectors including at most one outside the line, by weight elimination. In particular the obstruction to using the line alone does not persist after one correction. The exact one-vector count for matching persists for nearby rank-six inputs and nearby tested pairs. Use continuous balanced coordinates, keep the 27 line generators fixed there and continue the remaining vector by the same nonsingular solve in the moving coordinates. Its independence of the two tested rows and the strictly positive weights persist. The separator on the line still works because its negative expectation on the target is strict and (7) is unchanged in these coordinates.

### A test for a single correction in general

**Update.** [OneCorrection](OneCorrection.md) gives a local result at the budget crossing and quantitative bounds for this test. The [gap example](CorrectionGap.md) separates the best savings from one and two corrections.

There is an exact criterion for when one extra vector suffices **for a given cost**. Assume the best line cost exceeds one, since otherwise no correction is needed. Use the orthonormal pivot on $E$ as in RowCovariances and the regular lifts $L_z$ there. Let
$$
 \mathcal S=\{J=J^*:\operatorname{tr}J=1,\quad
              J\preceq L_z^*C L_z\ \text{for every regular }z
                     \text{ on the line}\}.
$$
This is a nonempty compact convex set. One regular bound and the fixed trace bound both eigenvalues. Every nonendpoint of (7) gives a regular lift because $b=uvd$ determines $d$ there. The endpoints have zero pivot.

For an extra admissible $q$ with $w=P_E q\ne0$, the line plus that ray achieves cost at most one if and only if
$$
                q^* C q\ \le\ \min_{J\in\mathcal S} w^* J w . \tag{15}
$$
Indeed the dual maximum trace for the line is attained by the same supporting-functional argument as in [RowCovariances, Section 3](RowCovariances.md). That proof also applies after adjoining the ray, which adds only $w^*Jw\le q^*Cq$ to the dual before fixing the trace. Primal attainment follows by the four-term reduction, boundedness and closedness of the permitted rays. If (15) holds, a feasible form of trace greater than one would violate (15) after subtracting a scalar identity to reach trace one. If (15) fails, a minimizing $J$ has strict slack in the added constraint. Mix in a sufficiently small amount of a line-feasible form of trace greater than one to retain feasibility and raise the trace.

In the three-dimensional ball picture $\mathcal S$ is exactly the intersection for line directions at height $1/2$. The right side in (15) requires just a linear minimum over that intersection. Whether PPT always supplies such a ray when needed is open. A negative answer would still leave open the possibility of using several corrections.

## Verification

Run `python -B verify_phases.py` with SymPy and assertions enabled in this directory. It imports the preceding exact example and checks the sharpness construction, both strict phase inequalities at the extreme example, the upper obstruction and the one-vector correction. The general arguments are written proofs for review. No Lean verification or priority claim is intended.
