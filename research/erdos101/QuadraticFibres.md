# A circle in every large quadratic level set

Research note by npnelson, 28 November 2026.

One proposed route to Green's variant of Erdős 101 selects four-point lines using a few quadratic measurements of their endpoints. A quadratic cuts a circle in at most four points unless it is constant there. The hope was to choose levels on which these exceptional circles disappear. The theorem below forces a rich circle in **every** sufficiently large choice of levels for the stated coefficient regime. It also applies when the construction keeps only endpoints of qualifying pairs. [Green, Problem 71](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) · [Solymosi–Stojaković construction](https://arxiv.org/abs/1107.0327) · [Earlier cubic and additive bounds](SphericalThinning.md)

## The prescribed-level theorem

Write $m=2^D$, $X=\{0,\ldots,m-1\}^D$. Fix $r,C,A$ independently of $D$, with $C,A\ge0$. On $\mathbb Z^D$ take $r$ polynomials of degree at most two, including the Euclidean squared norm. Write them as

$$
 F_i(x)=B_i(x,x)+\ell_i(x)+c_i
$$

with $B_i$ symmetric integral bilinear and $\ell_i$ integral linear. Doubling an integer polynomial and its target level allows this convention. Assume the bilinear and linear coefficients are $O(m^A)$, and the bilinear coefficients are $m^{o(1)}$ on each fixed initial square of matrix entries as $D\to\infty$. Constants $c_i$ may be arbitrary. These hypotheses include arbitrary dense, noncommuting symmetric matrices of global height $m^{o(1)}$. They also include restrictions of fixed infinite matrices with globally polynomially bounded entries in $m$, for instance diagonal weights $2^j$.

For every sufficiently large $D$, take **any** levels $\lambda_i$ whose full common fibre

$$
 S=\{x\in X:F_i(x)=\lambda_i\text{ for every }i\}
$$

has size at least $m^{D-C}$. For **each** integer $1\le R\le m^{1/8}$ there are an integer center $c$ and nonzero orthogonal integer vectors $u,v$ of equal Euclidean length such that

$$
 \{c+pu+qv:\ p,q\in\mathbb Z,\ p^2+q^2=R^2\}\subseteq S.
$$

The directions may depend on $R$. In particular, some circle has at least $\exp(\Omega(\log m/\log\log m))$ distinct points of $S$. The full-fibre hypothesis matters. The proof identifies two points of any sufficiently large subset at the specified levels. The rest of the circle is guaranteed to lie in the full fibre.

### Two integral frames

Fix a positive integer $t$. In any sufficiently large **fixed** block of $h=h(r,t)$ coordinates we can find integral maps $U,V:\mathbb Z^t\to\mathbb Z^D$ supported on the block, with entries $m^{o(1)}$, such that $U$ is injective and for all $i,a,b$,

$$
 B_i(Ua,Vb)=0,\qquad B_i(Ua,Ua)=B_i(Va,Va).
$$

Here is the arithmetic argument. Work over $K=\mathbb Q(i)$. Two standard inputs suffice. A quadratic form in at least five variables over a totally imaginary number field has a nontrivial zero, by Hasse–Minkowski and local isotropy. For an isotropic form over a fixed number field in fixed dimension, one can choose a zero of height bounded by a fixed power of the coefficient height, times a dimension-dependent constant. For the latter use Chan–Fukshansky–Henshaw, Theorem 1.1, with the full coordinate space and only the origin excluded. Over the Gaussian rationals, taking primitive Gaussian integer coordinates turns projective height into a bound on the coordinate moduli. This uses that $\mathbb Z[i]$ is a principal ideal domain with one complex place. [Isotropy over totally imaginary number fields, Parimala](https://www.youtube.com/watch?v=GH2cGtZdbzE) · [Small zeros over a fixed global field](https://arxiv.org/abs/1307.0564)

For detail, a single form in $2k+3$ variables admits a totally isotropic $k$-space with a polynomially bounded basis at fixed $k$. After $j<k$ independent null vectors, impose orthogonality to them and set $j$ pivot coordinates to zero to meet their span only at zero. The remaining space has dimension at least five. Solve the linear equations by minors, take five independent basis vectors, and apply the two inputs to the restricted form. If it is identically zero, take a basis vector. This produces the next null vector orthogonal to the preceding ones. Since the dimensions and number of steps are fixed, all coefficient and coordinate bounds remain polynomial. To find a common zero for $r$ forms, successively restrict to a totally isotropic subspace for the next form, choosing the starting dimension by iterating $k\mapsto2k+3$ from $k=1$, $r$ times. Each restriction preserves the preceding zero equations.

Now choose $t$ common Gaussian null vectors $\xi_j=u_j+i v_j$. For the $j$th vector first impose $B_i(u_k,\xi_j)=B_i(v_k,\xi_j)=0$ for all $k<j$ and all $i$. These are at most $2r(t-1)$ linear conditions. Add that number to the starting block dimension above. Solving by minors and applying the common-zero construction yields a nonzero $\xi_j$ with Gaussian integer coordinates of size $m^{o(1)}$. The real and imaginary parts of $B_i(\xi_j,\xi_j)=0$ give $B_i(u_j,u_j)=B_i(v_j,v_j)$ and $B_i(u_j,v_j)=0$. Across different indices every mixed pairing vanishes. Taking $u_j,v_j$ as the columns gives the asserted frames. For the Euclidean form the columns are mutually orthogonal nonzero real vectors with equal lengths within each pair, proving injectivity. The arithmetic inputs only involve the fixed block entries, even for forms with large coefficients elsewhere.

### A collision inside a prescribed fibre

Choose $t$ with $t/8>C+r(A+2)+2$. Let $h$ be the frame dimension and take $K$ disjoint $h$-coordinate blocks in the first $Kh$ coordinates, for an integer $K>2C+2$. Some block has at least $|S|/(2K)$ points of $S$ with every block coordinate at distance at least $\lceil\sqrt m\rceil$ from both ends of the box. Indeed, the number of box points with a boundary coordinate in **every** block is at most $m^D(2h\lceil\sqrt m\rceil/m)^K=o(m^{D-C})$. Denote the interior subset for the chosen block by $S_0$. Build $U,V$ in that block.

Take all $x\in S_0$ and $a\in\{0,\ldots,\lfloor m^{1/8}\rfloor\}^t$. Record the origin $z=x-2R\,Ua$ and the following $r$ integers:

$$
 g_i(z,a)=2 B_i(z,Va)+\ell_i(Va).
$$

The displacement is $m^{1/4+o(1)}$, supported on the fixed block, so $z\in X$. There are at most $m^D$ origins. Each auxiliary integer has magnitude at most $m^{A+1+1/8+o(1)}$ by the global coefficient bound, since $D=\log_2 m$ and the frame has fixed support. Each therefore takes at most $m^{A+2}$ values for large $m$. There are more point/shift pairs than tags by the choice of $t$. A collision has the same $z$ and distinct shifts $a,b$, since the shift and origin recover the point.

Put $c=z+R U(a+b)$, $u=U(a-b)$, $v=V(a-b)$. The two original points are $c+Ru$ and $c-Ru$. Their equal prescribed levels give $2B_i(c,u)+\ell_i(u)=0$ by subtraction. Equality of the auxiliary tags gives $2B_i(z,v)+\ell_i(v)=0$. Since $B_i(U(a+b),v)=0$, the same identity holds at $c$. Expansion now gives for **every** $i$

$$
 F_i(c+pu+qv)=F_i(c)+(p^2+q^2)B_i(u,u).
$$

Thus the entire parameter circle has the same levels as the observed endpoints. It is a genuine Euclidean circle because $a\ne b$ and the frames include the norm condition. For integer $p,q$ all its displayed points are integral. Each differs from $c+Ru$ by at most $m^{1/4+o(1)}$ in the active coordinates and agrees everywhere else, so all stay in $X$. This proves the theorem for each $R$.

In fact the parameter circle can be realized on $m^{D-O_{r,C,A}(1)}$ disjoint circles for each $R$. Partition $S_0$ by the coordinates outside the chosen block. Slices with fewer than $m^{h-C-1}$ points account for at most $m^{D-C-1}$ points altogether. Since one slice has at most $m^h$ points, at least $m^{D-h-C}/(4K)$ slices are large. Run the collision proof in each large slice. There are now at most $m^h$ origins, and $t/8>C+1+r(A+2)$ still suffices. The resulting circles in different slices have different fixed exterior coordinates.

For the numerical lower bound take $R$ to be the product of the primes $p\equiv1\bmod4$ up to $(\log m)/16$. The prime number theorem in this fixed progression gives $\log R=(1/32+o(1))\log m$ and $\Omega(\log m/\log\log m)$ prime factors. Each splits as $\pi\bar\pi$ in $\mathbb Z[i]$. In a Gaussian integer of norm $R^2$ we may apportion its two copies between $\pi$ and $\bar\pi$ in three ways, independently for each prime. Unique factorization gives distinct integer pairs. The frame maps the resulting points injectively to the circle in $S$. [Prime number theorem in fixed progressions](https://kskedlaya.org/ant/chapter-5.html)

This packing also tests a second cut by independent sampling. Mark $\lfloor D/30\rfloor$ points on each disjoint circle and retain vertices independently with probability $\rho=(3m)^{-10}$, as in the earlier construction. If $J$ is the number of circles, the probability that none of the marked sets survives is at most $\exp(-J\rho^{\lfloor D/30\rfloor})=o(1)$. This applies to every large prescribed quadratic fibre covered by the theorem. The $\Omega(D)$ surviving conic occupancy matches the order of the earlier $O(\sqrt{\log n})$ upper bound when $\log n=\Theta(D^2)$.

## Consequence for four-point-line selection

Take ordered inner pairs $(x,y)\in X^2$. Suppose eligibility selects all pairs in the specified levels of a fixed list of integral quadratic statistics on $(x,y)$. Allow also any union of such levels. Assume the full nonconstant coefficients are $O(m^A)$ and the pure $x$-quadratic blocks satisfy the fixed-block condition above. If there are at least $m^{2D-C}$ eligible pairs, **one fixed $y$ has a rich circle of actual eligible partners $x$**.

Indeed some $y$ has at least $m^{D-C}$ partners. On fixing $y$, the statistics become affine quadratics in $x$. The newly linear coefficients have size at most $O(Dm^{A+1})$. Refine by their exact values and by $\|x\|^2$. There are only $m^{O(1)}$ joint values, as the list is fixed and $D=\log_2m$. At least one resulting full fibre has size $m^{D-O(1)}$. All its points are eligible partners of the same $y$. Apply the theorem with the enlarged constants. A generic projection sends the resulting source circle to a conic containing all these points.

In particular, the result covers the proposed cuts recording $F(x),F(y),F(x-y)$, the inner squared radii and the common squared distance. The $m^{2D-O(1)}$ threshold is the original raw pair-count scale in this box, since $\log m=\Theta(D)$. It is unnecessary to keep unused points on the shells for the obstruction to apply. The same consequence holds if pairs are first ordered lexicographically. Drop pairs agreeing on the first $k=\lceil C\rceil+2$ coordinates, of which there are at most $m^{2D-k}$. Fix the prefix of $x$ as $k$ additional linear levels along with the selected $y$. This costs at most $m^k$ and makes the ordering constant in that fibre. The conclusion concerns rules that take entire eligible classes. Further vertex deletions, growing lists of measurements, forms with large coefficients already on every usable block, and constructions at a lower raw density are separate cases. Both Green's absolute cubic cap and the original Erdős upper bound remain open here.

## A quadratic measurement that escapes the frame argument

There is room in the pair-count budget for coefficients of size $m$. Choose $w_1,\ldots,w_D$ independently and uniformly from $\{1,\ldots,m\}$, and put $F_w(x)=\sum_j w_jx_j^2$. With probability $1-o(1)$ the following holds simultaneously. For each $2\le h\le\sqrt D$, consider any independent integer directions $p,q$ supported on a common set of $h$ coordinates and with all entries of absolute value at most $m^{1/(8h)}$. On every circle parallel to their plane, $F_w$ is nonconstant. Thus a level of this one form meets each such circle in at most four points.

Indeed put $a=p\cdot p$, $b=p\cdot q$, $d=q\cdot q$, and $B_w(p,q)=\sum_j w_jp_jq_j$. Constancy on a circle requires the quadratic part on its plane to be proportional to the Euclidean form. This follows by comparing the second angular harmonics on the circle; translation contributes only a constant and first harmonics. Consequently,

$$
 a B_w(p,q)-b F_w(p)=0,\qquad a F_w(q)-d F_w(p)=0 .
$$

At least one equation is nontrivial as a linear equation in the weights. Otherwise the first forces $q_j=(b/a)p_j$ wherever $p_j\ne0$, and the second forces $q_j=0$ elsewhere, contradicting independence. After conditioning on all weights except one with a nonzero coefficient, the probability of that equation is at most $1/m$. A union bound for all the listed pairs gives failure probability at most

$$
 m^{-1}\sum_{h\le\sqrt D}D^h(2m^{1/(8h)}+1)^{2h}
 \ \le\ m^{-3/4+o(1)} .
$$

On the box and its difference box this form takes $O(Dm^3)$ values. Selecting the most frequent triple $F_w(x),F_w(y),F_w(x-y)$ loses at most $O(Dm^3)^3$ in the designated line count. Thus such a form preserves the raw $m^{2D-O(1)}$ scale while excluding all fixed-support planes with a subpolynomial-height integer basis. The remaining candidates include planes with large support or a large shortest independent pair. The subsequent [signed-square recurrence proof](SquareRecurrence.md) shows that these remaining planes carry rich circles in every sufficiently dense full level.

## Verification

The [Lean file](QuadraticFibres.lean) formalizes the finite collision and its implication for a prescribed family of affine quadratic polynomials, once frames and the finite counting budget are supplied. It also checks the Gaussian null-vector identity, injectivity on the parameter circle, and the nontrivial diagonal-weight constraint. All eight declarations compiled with Lean 4.33.1 at the project pin. Their axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. The number-field estimates, frame construction, box-size estimates, and prime count are given as written arguments above. The [exact experiment](check_quadratic_fibres.py) enumerates 512 shifts for three equations, including two noncommuting quadratic forms, and recovers 36 integer circle points in the same prescribed fibre. A second test shows the role of the transverse condition. Rotating the endpoints $(-4,2),(4,2)$ around their midpoint changes squared norm from 20 to 36 at $(0,6)$. An exhaustive check of the 6,240 ordered independent vector pairs in $\{-1,0,1\}^4$ found 384 scalar restrictions for diagonal weights $(1,2,3,4)$ and zero for $(13,83,421,1627)$.
