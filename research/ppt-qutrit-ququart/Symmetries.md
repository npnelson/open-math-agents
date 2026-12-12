# A restriction on every local symmetry of a possible counterexample

Let $R$ be a PPT operator on $\mathbb C^3\otimes\mathbb C^4$ of Schmidt number three. This note gives necessary conditions, without asserting that such a state exists. The [compression principle and product-kernel obstruction](TenPlanes.md) are used throughout. We have no Lean verification or priority claim.

## Classification

Let $G$ consist of all invertible local pairs $(A,B)$ such that
$$(A\otimes B)R(A\otimes B)^*=cR,\qquad c>0,$$
where pairs differing by a nonzero scalar on either local factor are identified. Then **$G$ is trivial, cyclic of order three, or cyclic of order five**. After a fixed invertible local change of coordinates, a nontrivial generator is unitary of one of the following forms. Exponents are for the same primitive root of the indicated order, up to scalar phases and permutations.

| Order | First-party exponents | Second-party exponents |
|---|---|---|
| 3 | $0,1,2$ | $0,0,1,2$ |
| 5 | $0,1,2$ | $0,1,2,3$ |

In particular any continuous nontrivial local symmetry, any nontrivial local involution, or two local symmetries that do not commute projectively exclude Schmidt number three.

### Step 1. One local change of coordinates suffices

There is no product vector in $\ker R$. Its expectation on unit product vectors therefore has a positive minimum $m$ and a finite maximum $M$. For a stabilizing pair choose unit vectors that maximize the two norms $\|A^*x\|,\|B^*y\|$ simultaneously, and then vectors minimizing both. This gives
$$m\|A\|^2\|B\|^2\le cM,\qquad
 cm\le M\sigma_{\min}(A)^2\sigma_{\min}(B)^2.$$
Thus the product of the condition numbers is bounded by $M/m$. Use the subgroup of all representatives of determinant one on each side. Each pair of projective classes has such representatives, and the bound now gives uniform bounds on the two matrices and their inverses. The subgroup is closed since the scalar in the state identity is determined by the trace and stays positive at invertible limits. It is compact. Averaging the two usual inner products over this subgroup gives invariant positive definite inner products. Changing basis by their positive square roots makes both local actions unitary and transforms $R$ by the same local filters. This preserves PPT and Schmidt number. In these coordinates $c=1$ by the trace.

### Step 2. The column eigenvalues must be connected for every row pair

Fix any nonidentity projective pair $(U,V)$. If $V$ is scalar the state splits into blocks on the eigenspaces of $U$, each using at most two rows. If $V$ is nonscalar and $U$ has a repeated eigenvalue, take two row directions with the same eigenvalue. The compression is block diagonal on eigenspaces of $V$, each of dimension at most three. Every block is PPT on $2\otimes n$ with $n\le3$ and is [separable](https://arxiv.org/abs/quant-ph/9605038). Lifting gives Schmidt number at most two. We may therefore assume $U$ has three distinct eigenvalues and $V$ is nonscalar.

For any two row eigenvalues $\alpha,\beta$, draw a graph on the distinct column eigenvalues. Join two vertices if their ratio is $\alpha/\beta$ or its inverse. The two-row compression splits across connected components. Indeed the diagonal blocks preserve the column eigenspaces and a nonzero matrix element between the two rows requires equal products of row and column eigenvalues. Disconnection again gives a sum of PPT blocks with column dimensions at most three. Thus **all three graphs must be connected**.

Each row ratio occurs as a ratio of column eigenvalues, and connectedness expresses every column ratio as its power. All three row ratios therefore generate the same cyclic group. If this group were infinite its only generators would be the two unit steps in opposite directions. Three distinct integers cannot have every pairwise difference of absolute value one. Write $n$ for its finite order. Every difference among the three row exponents is a unit modulo $n$. Hence $n$ is odd, since three integers cannot have distinct parities.

Fix a row ratio as primitive root. The distinct column exponents are a connected subset of its cycle, hence a consecutive interval (possibly the whole cycle). There must be at least three of them. With only two, every eigenspace of $U\otimes V$ uses at most two rows, since the row eigenvalues are distinct. The state would split into such spaces and have Schmidt number at most two.

If $n\ge7$, an interval of three or four consecutive vertices stays connected only for steps $\pm1$. A step with cyclic distance two connects just equal parities within the interval. Distances three or greater give at most a single edge. This contradicts the three row differences, since the cycle has no triangle. For $n=5$, an interval of three vertices likewise fails for steps $\pm2$, so four distinct column eigenvalues are necessary. Any three of the five row exponents form an arithmetic progression after a translation and multiplication by a unit. Indeed the complement is a pair, and an affine map takes any pair to any other pair. A separate shift normalizes the four column exponents. For $n=3$ the four columns must have multiplicities $2,1,1$. This proves the two possibilities for each individual nonidentity element.

### Step 3. The whole group has at most five elements

The compact projective subgroup is finite. Otherwise there would be nonidentity elements tending to the identity, impossible since their fifteenth powers are the identity and the ratios of their eigenvalues take values in a finite set. Equivalently, choose the determinant-one representatives, whose eigenvalues also belong to a fixed finite set.

On the sixteen-dimensional space of four-by-four matrices consider the representation by conjugation by $V$. Scalars cancel. The trace of each representing operator is $|\operatorname{tr}V|^2$. It equals one for either allowed nonidentity spectrum. Summing a full set of roots leaves just the repeated root in order three or the negative of the missing root in order five. At the identity it is sixteen. Averaging the representation gives a projection onto its invariant space with integer trace
$$1+\frac{15}{|G|}.$$
Thus $|G|$ divides fifteen. A group of order fifteen is cyclic (the Sylow subgroups of orders three and five are both normal), so it would contain an element of forbidden order fifteen. This leaves precisely the asserted alternatives.

## One more test for order five

Here every projection onto two row eigenvectors has a graph that is a path on four distinct column vertices. After ordering columns along the path and filtering them diagonally, both diagonal blocks are diagonal, say $\operatorname{diag}(a_j^2)$ and $I$, where $a_j>0$. The off-diagonal block has only three possible entries $z_j$ on one adjacent diagonal. Positivity and PPT imply $|z_j|\le\min(a_j,a_{j+1})$.

If there is a positive $t$ satisfying
$$|z_j|\le t \min(1,a_j/t)\min(1,a_{j+1}/t)\qquad (j=0,1,2),$$
the projection is separable. To prove it, use a product with first factor $(t,1)$ and column magnitudes $b_j=\min(1,a_j/t)$. Independently randomize the three successive phase differences to give mean phases $z_j/(t b_j b_{j+1})$ in the required orientation. Each such mean in the unit disk is achievable with two phases. Average the resulting product projectors over the order-five symmetry. This preserves the three intended correlations and diagonal entries and kills other entries. The unused diagonal is nonnegative and separable.

For a nonzero edge the allowed $t$ form the interval $[|z_j|,a_ja_{j+1}/|z_j|]$. Zero edges impose no condition. Each interval contains the endpoints $a_j,a_{j+1}$. Successive intervals intersect, so failure requires the **two end intervals to be disjoint**. In particular the first two $a_j$ must be strictly separated from the last two.

In the exponent ordering of the table let $p_{ij}=R_{ij,ij}>0$, $a_j=\sqrt{p_{0j}/p_{1j}}$, $b_j=\sqrt{p_{2j}/p_{1j}}$. For rows $0,1$ and $2,1$ the path is $0,1,2,3$ up to reversal. For rows $0,2$ it is $2,0,3,1$, with ratios $a_j/b_j$. Thus both $a$ and $b$ must have the same strict separation direction between $\{0,1\}$ and $\{2,3\}$. If they had opposite directions the ratios on the first set would all be strictly smaller or all strictly larger than those on the second. That precludes strict separation between $\{2,0\}$ and $\{3,1\}$. These are only necessary conditions.

## Rank bounds for the remaining search

If a counterexample exists, there is an extreme PPT counterexample by convexity of the Schmidt-number-two cone. Write $r,s$ for the ordinary and partial-transpose ranks. Both are at least six, since product kernels are equivalent after conjugation of the second factor. Hermitian perturbations supported on the two ranges, undoing partial transpose on the second space, have real dimensions $r^2,s^2$ in dimension 144. If their intersection had dimension greater than one, a traceless nonzero perturbation would be available in both signs, contradicting extremality. Thus $r^2+s^2\le145$. This familiar [PPT extremality argument](https://arxiv.org/abs/1002.1949) leaves 17 ordered pairs, with $6\le r,s\le10$. Extremality is a reduction for the unrestricted search. Decomposing a symmetric state into unrestricted extreme points need not preserve its symmetry.
