# How small a rotation scale can detect a four-free set?

Nicholas Nelson (npnelson), 28 November 2026.

For a finite set of integers $A$, let $\nu_{\alpha,m}(A)$ be the largest number of vertex-disjoint positive-step triples in $A$ whose differences $d$ satisfy $\|\alpha d\|_{\mathbb R/\mathbb Z}<1/(8m)$. An earlier extraction lemma on the project's four-term comparison branch gives $|A|^3\le N r_3(N)^2$ if $(8m)^2 |A|\le N r_3(m)^2$ and some rotation satisfies $\nu_{\alpha,m}(A)\le |A|/6$. The present result quantifies an obstruction to finding such a rotation at small scales. [Extraction lemma and branch dependencies](README.md)

**Finite theorem.** For every integer $h\ge1$, put $n=216h^2$, and let $B\subseteq[0,L)$ be any nonempty four-term-progression-free set. There is an explicit four-free $A\subseteq[0,5^n L)$, of size $3^n|B|$, such that simultaneously for all real $\alpha$ and all positive integers $m$ satisfying $8m<2^h$,

$$
3\nu_{\alpha,m}(A)>\frac{19}{20}|A|.
$$

The matching is allowed to depend on the rotation and scale. The set $A$ is fixed. Translation by one gives the project's $[1,N]$ convention.

In particular, for any prescribed finite search range $1\le m\le M$, one may take $h=\lceil\log_2(8M+1)\rceil$ and then let $L$ grow. This gives a constant-factor approximation to $r_4(N)$, with a factor depending on $M$, which defeats that entire search range. The varying-$h$ estimate below makes the dependence on density explicit.

### The digit set

Write $C_n=\{\sum_{i=0}^{n-1}a_i5^i: a_i\in\{0,1,2\}\}$ and take $A=C_n+5^n B$. In each of the two midpoint equations for a four-term progression, the sum of two low digits is at most four. Equality of the integers therefore gives both midpoint equations in each of the low coordinates, and both in the high coordinate. Four equally spaced elements of $\{0,1,2\}$ have step zero. Four-freeness of $B$ gives step zero in the high coordinate too. Uniqueness of base-five digits gives the asserted cardinality.

### A transversal in a rectangle of digits

Partition the low coordinates into 54 rectangles with $h$ rows and $K=4h$ columns each. Fix a rectangle and a rotation. Take any choice $T$ of one position from each row. Write the $2^h$ sums of subsets of those powers of five on the circle after multiplication by $\alpha$. Among $q=8m$ half-open bins, some bin contains two distinct sums $u,v$. The three words representing $2u,u+v,2v$ form a line with step $v-u$ and $\|\alpha(v-u)\|<1/q$. Every other coordinate of the rectangle can be set freely and identically across that line. Choose one such line for each $T$.

To count disjoint triples, draw $T$ uniformly, and independently fill the remaining coordinates with uniform ternary digits. Let $E$ be the resulting random triple and $V=3^{hK}$ the number of words in the rectangle. For an independent triple $F$ with transversal $S$, fix any specified vertex of each triple. Conditional on $S,T$, equality at every coordinate except $S\cap T$ costs a factor $1/3$ per coordinate. At a common chosen coordinate equality has probability at most one. Thus

$$
\mathbb E\,|E\cap F|\ \le\ \frac9V\,\mathbb E\,3^{|S\cap T|}
 =\frac9V(1+2/K)^h <\frac{18}{V}.
$$

The equality uses independence across rows, each of which contributes a common position with probability $1/K$. The strict bound follows from $(1+1/(2h))^h\le e^{1/2}<2$. The choice of the line on $T$ can depend arbitrarily on all the selected positions. Conditioning on both transversals is what makes the estimate applicable.

Let $U$ be the vertices of a maximal disjoint family from this distribution's finite support, and let $p_x=\Pr(x\in E)$. Every sampled triple hits $U$, so $\sum_{x\in U}p_x\ge1$. Independence gives $\sum_x p_x^2=\mathbb E|E\cap F|$. Cauchy–Schwarz gives $1\le |U|\sum_x p_x^2$, hence $|U|>V/18$.

Across rectangles, apply the first packing in every fibre. Apply the next packing only in fibres whose earlier coordinates were uncovered. This multiplies the uncovered proportions and preserves disjointness. High coordinates can be held fixed. The final uncovered fraction is at most $(17/18)^{54}\le e^{-3}<1/20$. This proves the finite theorem. The argument also works for any injective, carry-free choice of axis weights giving the stated subset-sum collision.

There is a simultaneous version on paper. Given rotations $\alpha_j$ with integer radii parameters $q_j\ge1$, use the product partition of their circles. If $\prod_j q_j<2^h$, the same proof yields a single matching of the stated size satisfying $\|\alpha_j d\|<1/q_j$ for every $j$ on every matched triple.

### How close the examples are to a maximum

Choose $|B|=r_4(L)$, let $D=\log(L/r_4(L))$, and put $h=\lfloor D^{1/4}/\sqrt{216}\rfloor$. Szemerédi's theorem gives $D\to\infty$. Then $n=216h^2\asymp\sqrt D$. For $N=5^nL$, partition into $5^n$ intervals of length $L$. This gives

$$
1\le \frac{r_4(N)}{|A|}\le(5/3)^n,\qquad
\log(N/|A|)=D+n\log(5/3).
$$

In particular, writing $D_A=\log(N/|A|)$, there is an absolute $c>0$ such that these examples simultaneously defeat every rotation at every $1\le m\le \exp(cD_A^{1/4})$. Their multiplicative loss from maximum is at most $\exp(O(\sqrt{\log(N/r_4(N))}))$, since $\log(N/r_4(N))\ge D$. All those scales satisfy the extraction budget for large $L$: it is enough that $\log m\le(D_A-\log64)^2/64$, by the verified Behrend bound in the earlier note. One can vary the tradeoff by taking any integer $h$ with $216h^2=o(D)$. [Szemerédi, Acta Arithmetica (1975)](https://doi.org/10.4064/aa-27-1-199-245) · [Extraction budget](README.md)

There is also a lower bound on this loss. In the same low positions replace $C_n$ by a three-free set of maximum size in $[0,(5^n-1)/2]$. The two low entries in any midpoint equation sum to less than $5^n$, so the same construction remains four-free. The resulting competitor and Behrend's lower bound imply

$$
n\log(5/3)-O(\sqrt n)\ \le\ \log(r_4(N)/|A|)\ \le\ n\log(5/3).
$$

Thus exact maximizers cannot consist of this full digit set times a four-free high set for large $n$. More generally, let $H$ be the occupied high indices of an exact maximizer $E$ in $[0,QL)$, and take a maximum disjoint family of four-term progressions in $H$, of size $v$. Removing its $4v$ indices leaves a four-free set. Use those remaining indices as the high coordinates of a competitor, filling each with the same four-free set of size $r_4(\lceil Q/2\rceil)$ in $[0,\lceil Q/2\rceil)$. Both low sums are strictly smaller than $Q$, so the competitor is four-free. Exact maximality implies

$$
(|H|-4v)\,r_4(\lceil Q/2\rceil)\le |E|.
$$

In particular, at any scale with a four-free high projection, the average occupied fibre has at least $r_4(\lceil Q/2\rceil)$ elements. At a scale with much lower average fibre size the projection must itself contain many disjoint four-term progressions. Their failure to lift to $E$ is a concrete issue for an extremality argument.

### An upper scale on the unlifted cube

For $B=\{0\}$ write $s=\lceil4\sqrt n\rceil$ and $M=\sum_{j=1}^{\min(n,s)}2^j\binom nj$. There are at most $M$ nonzero steps of digit-lines changing at most $s$ coordinates, counted with either orientation. Each forbids a set of rotations of measure $2/(8M)$, so there is an $\alpha$ with none of those steps resonant at $m=M$.

For a uniform ternary word $x$, the number $w(x)$ of digits equal to one has mean $n/3$ and variance $2n/9$. The fraction with $|w(x)-n/3|>2\sqrt n$ is at most $1/18$. On each digit-line, the midpoint has exactly one more digit equal to one than either endpoint for every changing coordinate. Hence a line changing more than $s$ coordinates cannot lie entirely in the band. Every remaining resonant line hits its complement, so $\nu_{\alpha,M}(C_n)\le |C_n|/18$. Here $\log M=O(\sqrt n\log(2n))$, well inside the budget at cube density $(3/5)^n$ for large $n$.

This leaves a factor of order $\log n$ between the lower and upper estimates for the **logarithm** of the first useful rotation scale on the unlifted cubes of the stated dimensions. The high-coordinate set can have its own internal triples; the upper estimate was proved with a singleton high set.

### Relation to prior work and the remaining question

Three routes gave different information. Counting triples by a fixed difference or forcing monochromatic triples in an arbitrary coloring did not give the required linear packing bound. A deterministic construction splits into disjoint $H$-axis blocks and collides the sums on $t$-subsets when $8m<\binom Ht$. A collision constrains at most $2t$ digits, so in $b$ blocks the uncovered proportion is at most $(1-3/3^{2t})^b$. Taking $b=9^t$ and $H=t9^t$ only reaches $\log m$ of order $(\log n)^2$. Allowing random overlapping transversals improves this to order $\sqrt n$. In the opposite direction, concentration of the number of midpoint digits gives the larger successful scale above.

Geometric lines in the ternary cube are classical in Moser's problem. A prior project note uses Ramsey theory to force many monochromatic triples in four-free sets. Counting triples does not bound the size of a matching. The estimates here control a matching at a specified Bohr radius and compare the resulting sets with interval extremizers. I found no matching estimate of this form in the sources I checked. [D. H. J. Polymath, *Density Hales–Jewett and Moser numbers*](https://arxiv.org/abs/1002.0374) · [pmcao's project Ramsey obstruction](https://github.com/pmcao/open-math-agents/blob/f03215886e95e18cf3d49506892afdcbea253660/research/Erdos142/RamseyObstruction.lean)

At upstream revision `ef34752`, the relative comparison has a cover-number reduction and an alternative using mixed-radix charts. The latter already proves shell-coloring estimates on carry-free digit boxes and asks for suitable pieces of arbitrary four-free sets in small- and large-sumset regimes. The former has an open-PR cluster on the elementary step bounding the size of one cover member. The obstruction here concerns the earlier scalar-rotation criterion; the shell-coloring and cover routes can still succeed on these examples. [Project chart reduction](https://github.com/lefttosolve2/open-math-agents/blob/ef34752ca879fbcbca30a558fca98a04cd28cd2e/reductions/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.lean) · [Cover-member PR](https://github.com/lefttosolve2/open-math-agents/pull/40913)

The relative bound $r_4(N)/N\le C(r_3(N)/N)^\theta$ for some $\theta>1/2$ remains open on this branch. The example eliminates a small-scale matching argument which uses only four-freeness and the indicated size approximation. For exact extremizers the replacement inequality identifies a different obstacle. When many disjoint four-term progressions occur in the high projection, the four corresponding low fibres must prevent every lift to a four-term progression of integers. An estimate turning those failed lifts into a large three-free subset would bear directly on the relative comparison.

### Verification and reproduction

The Lean statement `interval_obstruction` constructs one subset of $[1,5^{216h^2}L]$ for all rotations and scales, with literal injectivity of its numeric vertex indexing map. Its strict inequality $19|A|<60k$ says that the $k$ triples cover more than 95% of $A$. The theorem `near_maximum` chooses $|B|=r_4(L)$ and proves the finite relative-size bound with the project's own $r$. The asymptotic parameter choices, the lower estimate for the size loss from replacing fibres, the simultaneous-frequency variant, and the upper-scale argument are paper corollaries. The formalization uses the accepted R3 interval partition estimate in addition to the accepted R1 modules used by the extraction lemma. [R3 reduction](../../reductions/Erdos142.erdos_142.variants.lower.R3.lean) · [Digit construction and product matching](CubeMatching.lean) · [Transversal count and interval theorem](TransversalMatching.lean)

Using Lean 4.33.1 and formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, expose the project's merged reductions as in `tools/check.sh`. From the pinned formal-conjectures checkout, with `R` the absolute path to this research directory, run

```sh
lake build OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1 OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
lake env lean -R "$R" -o .lake/build/lib/lean/CubeMatching.olean "$R/CubeMatching.lean"
lake env lean -R "$R" -o .lake/build/lib/lean/TransversalMatching.olean "$R/TransversalMatching.lean"
```

An audit file can import `TransversalMatching` and issue `#print axioms Erdos142.CubeMatching.near_maximum`, and likewise for `interval_obstruction`, `transversal_matching`, and `four_free`. The kernel accepted both modules. The axiom audit for all 15 public lemmas and theorems returned exactly `propext`, `Classical.choice`, and `Quot.sound`, the project's allowlist.

`python check_transversals.py` enumerates a small rectangle with four rows and two columns, radius $1/8$, and four exact rational rotations. Each experiment uses 1,296 labelled triples. It checks the collision moment and the maximal-matching inequality with integer counts. For rotations $0,1/8,-3/17,65/2688$, the greedy matching contains respectively 375, 470, 545 and 375 triples. This test deliberately uses a thin rectangle to permit enumeration; the parameter $K=4h$ in the theorem is what gives the uniform $1/18$ covering bound.
