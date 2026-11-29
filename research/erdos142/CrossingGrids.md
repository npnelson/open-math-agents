# Three-term progressions between parallel ternary grids

Two fixed endpoint grids in a four-free family of complete parallel ternary grids of rank $d$ support at most $6^d$ ordered three-term progressions through the entire family. Equality occurs at every positive rank, even with three-free grid centres. A separate rotation argument controls disjoint progressions when the coordinate defects have few representations or most of them admit a common linear certificate.

On the four-versus-three branch of Erdős #142, the exact-maximizer reduction transports a putative failure of the relative density comparison to a maximizer nearly attaining the local extremal number in every cell of a prescribed grid. Its remaining child asks for an improvement in one cell. On the extraction route, a counterexample at the cubic threshold requires a large matching of resonant triples for every admissible rotation. The results here describe the contribution that complete parallel grids can make to that matching. Applying them to an unknown extremizer still requires information about its structure. [Matching criterion](README.md) · [First-crossing reduction](https://github.com/lefttosolve2/open-math-agents/pull/37344) · [Registered exact-maximizer split](https://github.com/lefttosolve2/open-math-agents/pull/43239) · [Transport proof](https://github.com/lefttosolve2/open-math-agents/pull/46948)

## A sharp count with fixed endpoint grids

Write $Q_j=[-j,j]^d\cap\mathbb Z^d$, $F(u)=\sum_i h_i u_i$ with all $h_i\ne0$, and $B$ for the finite set of centres. Assume $b+F(Q_1)\subset A$ for each $b\in B$, where $A$ contains no nonconstant four-term arithmetic progression. For any integer $s$, there are at most $6^d$ solutions of

$$ (b,x,y,z)\in B\times Q_1^3,\qquad 2b=s+F(x+z-2y). $$

For endpoint centres $a,c$, use $s=a+c$. The union $U$ of the grids therefore supports at most $|B|^2 6^d=(2/3)^d|U|^2$ ordered progressions, including constant ones. The earlier enlargement theorem gives disjointness and properness of the grids. [Enlargement and doubled-centre separation](TernaryRigidity.md) · [Lean count](CrossingTriples.lean)

In one coordinate the defects $-4,\ldots,4$ have multiplicities $1,2,4,4,5,4,4,2,1$. Assign the 27 ordered letters to six classes with these defect lists.

| Class | Defects |
|---|---|
| 1 | $-4,-3,-2,-1,0$ |
| 2 | $-3,-2,-1,0,1$ |
| 3 and 4 | $-2,-1,0,1,2$ in each |
| 5 | $0,1,2,3,4$ |
| 6 | $2,3$ |

Within a class the defect determines the letter, and its range has diameter at most four. Two records with the same product of classes have defects $v,w$ with $2(b-b')=F(v-w)$ and $v-w\in Q_4$. Doubled-centre separation gives $b=b'$. Subtract a common offset in each coordinate to put $v,w$ in the same translate of $Q_2$. The enlarged grid is proper, so $v=w$ and all three letters agree in each coordinate.

For equality, take direction 2 and centres $0,18,23,40$. Their four complete grids form a four-free set, the centres are three-free, and the endpoints $0,40$ admit six records. Take Cartesian powers and encode each coordinate in base 256. The digit bounds force midpoint equalities to hold in every coordinate, preserving four-freeness and giving $6^d$ records. Any further gain for matching needs information beyond this per-pair count. [Lean equality construction](CrossingSharpness.lean)

## One rotation for internal and crossing progressions

Let $s,t$ be nonnegative integers with $t>0$. Define two sets from the axes and centres,

$$ V=\{v\in Q_4:F(v)=2b-a-c,\ a,b,c\in B\}, $$

$$ D=\{b-a+F(u):a,b\in B,\ u\in Q_2,\ |\operatorname{supp}u|\le t+2s\}\setminus\{0\}. $$

If $|D|<4M$, there exist a single rotation $\alpha\in\mathbb R/\mathbb Z$ and a single set of exceptional words $E\subset Q_1$ with

$$ |E|/3^d\le 8d/(9t^2)+2|V|(24/25)^s. $$

Deleting those words from every chart meets every nonconstant progression with $\|k\alpha\|\le1/(8M)$, where $k$ is its step. This holds simultaneously for all choices of its three centres. [Tail estimates](CrossingTails.lean) · [Family theorem](CrossingRotation.lean)

For a defect $v=x+z-2y$ with support size $j$, put $S_v(w)=\sum_i\operatorname{sgn}(v_i)w_i$. The identity $S_v(x)+S_v(z)-2S_v(y)=\sum_i|v_i|\ge j$ puts at least one word in the tail $|4S_v(w)|\ge j$. For uniform ternary digits, the one-sided exponential moment with base $9/8$ costs at most $24/25$ per supported coordinate. Sum over both tails and the candidate defects with support greater than $s$.

For the remaining defects put $H(w)=3\#\{i:w_i=0\}-d$. The digit inequality gives $3|\operatorname{supp}(y-x)|\le H(y)-H(x)+6|\operatorname{supp}v|$. Removing the tails $|2H(w)|>3t$ costs at most $8d/(9t^2)$. Every surviving step lies in $D$. For each nonzero $k\in D$ the excluded phases on the circle have measure $1/(4M)$, so their union leaves an admissible rotation.

For example, if $F$ is injective on $Q_4$ and $K=|B|$ grows polynomially in $d$, then $|V|\le K^3$. Taking $t=\lceil8\sqrt d\rceil$ and the smallest $s$ with $2K^3(24/25)^s\le1/72$ gives loss at most $1/36$. There are at most $K^2\sum_{i\le t+2s}\binom di4^i$ candidate steps, so one can take $\log M=O(\sqrt d\log(d+1))$. Four-freeness gives properness on $Q_2$. The $Q_4$ hypothesis used in this corollary is stronger.

## Exponentially many defects with a common certificate

Choose rational weights $g$ and a threshold $L>0$. Apply the preceding bound to $V_0=\{v\in V:|\langle g,v\rangle|<L\}$ and add $32\|g\|_2^2/(3L^2)$ to the deletion fraction. Indeed, a large projected defect forces one of its three words to have $|4\langle g,w\rangle|\ge L$, and the uniform-word variance is $2\|g\|_2^2/3$. This deletion reaches every large-projection triple at every step. [Certificate theorem](CrossingProjection.lean)

Take $d=2m$, with paired directions $256^i,5\cdot256^i$ for $0\le i<m$. Write $S=\sum_{i<m}256^i$ and take centres $0,27S,52S$. The single-block alphabet $\{0,27,52\}+\{-1,0,1\}+5\{-1,0,1\}$ is four-free, and base 256 separates midpoint equations between blocks. For the displayed ordering of the centres, each block must have defect $u+5v=2$. Both $(2,0)$ and $(-3,1)$ occur, with 20 and 8 choices of the three letters respectively. This gives $2^m$ distinct defects and $28^m$ ordered progressions for the same three charts.

Give the two axes in each pair weights $1,5$. For every ordering of the centres, each block has the same combined defect $j$. When $j=0$, the digit bounds force the entire defect to vanish. Otherwise $|j|\ge2$, so the absolute projection is at least $2m$ and $\|g\|_2^2=26m$. Deleting at most a fraction $208/(3m)$ of the words in each chart meets every crossing. The centres are three-free, so every progression using different charts has nonzero centre defect. [Lean construction and cover](CrossingBlocks.lean)

## A base-five obstruction to linear certificates

Let $d=n+1$. Take axes $2\cdot5^i$ and centres $0,L+T,2L$, where $T=(5^n-1)/2$. Sufficiently large $L$ makes their union four-free. The two midpoint equations of a four-term progression would force the three-valued chart indices to form a four-term progression themselves. All four indices then agree and each individual grid is four-free. [Lean host construction](RadixCrossingHost.lean)

Fix the displayed centre ordering, put $e_0=0$, and choose arbitrary bits $e_1,\ldots,e_n$. The defects

$$ v_i=2+e_i-5e_{i+1}\quad(0\le i<n),\qquad v_n=e_n $$

are distinct, have support at least $n$, and telescope to $\sum_i5^iv_i=T$. Conversely, reducing the target equation successively modulo five with digits in $[-4,4]$ gives exactly these choices. Each is realized because every integer in $[-4,4]$ occurs as a one-coordinate defect. The two carry states have transition multiplicities $(4,2)$ and $(2,4)$, followed by top-digit multiplicities $5,4$. This ordering has $(3\cdot6^d+2^d)/4$ progressions.

For independent fair bits and any $g$, expansion in the independent signs $2e_i-1$ gives the exact second moment

$$ 4\mathbb E\,\langle g,v\rangle^2=(g_n-g_0)^2+\sum_{i<n}(g_{i+1}-5g_i)^2\le40\|g\|_2^2. $$

For any finite collection of linear tests $g_j$ normalized to threshold one, at least $2^n(1-10\sum_j\|g_j\|_2^2)$ distinct defects obey $|\langle g_j,v\rangle|<1$ for every $j$. An additive Chebyshev deletion budget of $1/12$ therefore leaves at least $59/64$ of these defects. Even several inexpensive linear certificates cannot reduce this residual list to polynomial size. [Lean fibre, moment and residual bound](RadixCrossing.lean)

The remaining finite question is whether a positive fraction of the $3^d$ words can occur in disjoint crossings of these three charts for arbitrarily large $d$. One approach is to seek a probability distribution on compatible paths whose three word marginals are each bounded by $C3^{-d}$. Scaling gives a fractional matching, and the vertices of any maximal ordinary matching cover all edges, so the matching has size at least $3^d/(3C)$. In the other direction, one can seek a fixed block statistic whose three vertex costs sum to at least one on every compatible block and whose mean total cost is strictly below one for uniform words. Concentration across disjoint blocks would then give a small exceptional set.

An exact integer search constructs 3,213 disjoint paths of length eight that start and end in carry state zero. Each selected path has a different word in every role, and its digits satisfy $X+Z-2Y=(5^8-1)/2$ in base five. The numerical fractional-cover optima for zero-to-zero boundaries in lengths one through five were $2,5,14,41,122$. These equal the number of eligible middle words: in digits $0,1,2$, the identity $X+Z-2Y=(5^r-1)/2$ forces $Y\le(5^r-1)/4$. With free or cyclic boundaries the fractional optima were $3^r$ at each tested length. The integer witnesses are checked directly. The fractional-cover values are numerical observations. [Reproducible matching experiments](check_crossing_matchings.py)

A matching need not cover every eligible middle word. At rank three with both boundary states zero, write the three digits as an integer in base five. Of 14 eligible middle values, at most 13 can be covered, and the checker attains 13. The eight values $31,6,26,30,11,1,27,25$ already conflict. Matching 31 uses $(62,62)$ for its endpoints. Then 6, 26 and 30 force $(37,37),(57,57),(61,61)$. Matching 11 and 1 now uses 52 in both endpoint roles. This forces 25 to use $(56,56)$, while 27 needs 56 in at least one role. Fixing every higher middle digit at one and the final state at zero forces the corresponding endpoint digits to be two. The same obstruction therefore rules out covering every eligible middle word in any longer zero-to-zero block. [Finite Lean certificate](RadixFiniteObstruction.lean)

## Many disjoint crossings and a gap in the possible growth rates

The two-state automaton gives a larger unconditional matching than tensoring the finite witnesses. Let $M_n$ count a maximum set of vertex-disjoint progressions with the fixed three charts in the stated order at rank $n+1$. For $n=12k$,

$$
 M_{12k}\ \ge\
 \frac{1}{3}\binom{12k}{5k}\binom{7k}{4k}
 \left(\frac{3888}{4096}\right)^k .
$$

In particular $\limsup_n M_n^{1/n}\ge2.9247626\ldots$. These are disjoint integer progressions with the three charts fixed before choosing a matching. Their common differences can be arbitrary. An exact integer certificate also gives $M_n\ge 2.9^n/3$ whenever $1200$ divides $n$. It applies Vandermonde's identity to propagate a single factorial inequality at $n=1200$. [Digit automaton](RadixPaths.lean) · [Matching bound](RadixPathMatching.lean) · [Digit types](RadixPathTypes.lean) · [Integer embedding](RadixIntegerMatching.lean) · [Rational rate certificate](RadixRate.lean)

At incoming state zero, the six possible digit triples in uncentred notation are $002,101,200,021,120,212$. State one complements each digit. The first three rows share a middle digit and keep the state, the next two share a middle digit and switch state, and the last row has middle digit one and keeps the state. Thus the sequence of middle digits determines the full sequence of these three actions. Prescribe $5k,4k,3k$ actions of the respective types. Each ordering of those actions has $3^{5k}2^{4k}=3888^k$ realizations. For *either* fixed endpoint word there are at most $2^n$ compatible paths, because every endpoint digit occurs exactly twice in each state. The selected middle words each have at most $2^n=4096^k$ paths as well. Every path meets a maximal matching in at least one of its three roles. Counting there gives the displayed inequality. The top digit absorbs the final carry, and disjointness within each role gives disjointness of the integer vertices because the three grids are disjoint. Stirling's formula gives the stated exponential rate by taking the $12k$-th root.

A second result shows that a subexponential loss would already suffice for positive density. At any block length $r$, choose a maximal matching of paths starting in state zero, requiring distinct words in each of the three roles. Its size $m$ is at most $M_r$ since each path can be completed with a top digit. Its words in each role cover all such paths. Adding their digitwise complements covers paths starting in state one too, with at most $2m$ words in each role.

If $6M_r<3^r$ at even one length, put $p=2m/3^r<1/3$. Consider $j$ disjoint length-$r$ blocks in any longer crossing. In some role at least $j/3$ of those blocks fall in the corresponding cover. Choose $t>1$ so close to one that $p(t^2+t+1)<1$. For independent uniform blocks in that role, the exponential moment gives the upper bound

$$
 \rho^j,\qquad \rho=\frac{1+p(t^3-1)}{t}<1
$$

for the fraction of words hitting the cover that often. The unused digits, including the top digit, are arbitrary. Summing over the three roles gives $M_n\le 3^{n+2}\rho^{\lfloor n/r\rfloor}$. The finite alternatives are therefore sharp enough to distinguish two asymptotic outcomes: either $M_n\ge3^n/6$ at **every** length, or $\limsup M_n^{1/n}<3$. In particular, a lower bound of $3^{n-o(n)}$ on a subsequence proves the former. Finding which outcome holds remains open. The formal block theorem allows arbitrary incoming states independently in each block. [Cover amplification](RadixMatchingGap.lean)

The Moser-cube literature studies geometric lines within a chart. Pohoata and Roche-Newton construct four-free sets with three-term progressions in every sufficiently large subset. The estimates here concern prescribed endpoint charts, resonant steps and common deletions across translates. I did not find the stated bounds in either paper. [D.H.J. Polymath](https://arxiv.org/abs/1002.0374) · [Pohoata and Roche-Newton](https://arxiv.org/abs/1905.08457)

The subsequent collision argument gives an all-rank base of $55696/18706=2.97744039\ldots$. The growth rate exists and has finite entropy approximations. Two endpoint constructions place the uniform word between their radial tails at every rank, ruling out any monotone radial endpoint witness to exponential loss. [Growth rate, transport criterion and tail comparison](RadixCapacity.md)

## Reproduction

Use the project's formal-conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with Lean 4.33.1 and the accepted OMAReductions library. Set SRC to the absolute path to this directory. The independent Python checks enumerate 154 four-free families, verify the equality construction through rank three, and check the base-five multiplicities and moments through rank ten.

~~~sh
lake build OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
for m in TernaryRigidity TernaryRotation TernarySharpness CrossingTriples CrossingSharpness \
         CrossingTails CrossingRotation CrossingProjection CrossingBlocks RadixCrossing RadixCrossingHost \
         RadixPaths RadixPathRecovery RadixPathMatching RadixPathTypes RadixIntegerMatching \
         RadixRate RadixMatchingGap RadixFiniteObstruction RadixCapacity RadixCollision \
         RadixDisplacement RadixQuantile RadixUniform RadixEndpointOrder RadixFiveWindow \
         RadixDigitSum RadixWindowSharpness RadixWindowOverlap RadixExcursionGap RadixCarryBias \
         RadixWaiting RadixForcedRuns RadixPrediction RadixCausal; do
  lake env lean -j 1 -R "$SRC" -o ".lake/build/lib/lean/$m.olean" "$SRC/$m.lean" || exit 1
done
lake env lean -R "$SRC" "$SRC/CrossingAudit.lean"
python "$SRC/check_crossings.py"
python "$SRC/check_crossing_matchings.py"
python "$SRC/check_crossing_capacity.py"
python "$SRC/check_window_couplings.py"
node "$SRC/check_endpoint_costs.js"
~~~

The optional argument --lp 5 to the matching checker reproduces the fractional-cover experiments with SciPy.
