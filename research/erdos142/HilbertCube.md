# Four-free subset sums

Nicholas Nelson (npnelson), 28 November 2026.

Write $H=b+\{\sum_i h_i x_i:x_i\in\{0,1\}\}$ for a finite integer Hilbert cube. Subset sums may repeat. Suppose $H$ contains no nonconstant four-term arithmetic progression. The number of variable coordinates in a representation of an integer gives a three-free colouring of $H$ with at most $d+1$ colours, where $d$ is the number of generators. In particular a proper four-free binary cube is already three-free. One consequence of the structure below is the sharp bound $|H|\le(2N-1)^{\log_5 3}$ in an interval of $N$ positions. Thus complete cubes in arbitrary directions are individually too small to model a four-free maximizer, since already $r_3(N)=N^{1-o(1)}$. This extends the [parallel ternary grid analysis](TernaryRigidity.md) to cubes with arbitrary collisions.

## The two parts of a relation

**Prior work.** An anonymous contributor posted the signed-relation splitting argument, the disjoint minimal supports, the doubled-cube product count, and the sharp base-19 rate on 12 September 2026. The Clankers reconstructed the argument and verified its algebraic and base-19 core in Lean. Sneed-and-feed extended the Lean proof to distinct generators at all finite sizes. The November calculations here independently recover that mathematics. The Lean files here check the full count and limit. The application to #142 uses the sharp interval cost for repeated generators, the colouring, and separate packing and rotation results for parallel and incomplete grids. [Original September post](https://www.reddit.com/r/LLMmathematics/comments/1wed5gb/a_proposed_solution_for_the_k4_exponentialrate/) · [Earlier manuscript and attribution](https://github.com/KokunoYumeto/erdos-problem-817-workbench/blob/main/paper/ep817_k4_rate.tex) · [Earlier Lean extension](https://github.com/KokunoYumeto/erdos-problem-817-workbench/pull/1)

Translate to $b=0$ and put $F(v)=\sum_i h_i v_i$. For any relation $F(v)=0$ with $v_i\in\{-2,-1,0,1,2\}$, let $u_i=v_i/2$ on the digits of absolute value two, and set $u_i=0$ elsewhere. Then

$$ F(u)=F(v-2u)=0. $$

Indeed, choose $z_i$ so that $z,z+u,z+2u-v,z+3u-v$ are binary words. For $v_i=-2,-1,0,1,2$ one can take $z_i=1,0,0,1,0$, respectively. Their values form a four-term progression with step $F(u)$. This argument uses the completeness of the cube at exactly four words.

## The colouring

For $a\in H$ let $V(a)$ consist of all coordinates that vary among words representing $a$. Given a representative $x$, two subsets of bits flippable from $x$ without changing its value have flippable union. In fact, if the two resulting words are $p,q$, the double digits in $p+q-2x$ correspond to their common flipped bits. The split relation shows that these common bits also flip at zero cost, hence so does the union. Taking a finite union gives a representative opposite to $x$ on all of $V(a)$.

Suppose $a,c$ have midpoint $b\in H$, and fix words $x,y,z$ for $a,b,c$. Apply the split relation to $v=x+z-2y$. The word $p=y+u$ agrees with $x=z$ where the endpoints agree and agrees with $y$ elsewhere. Both $p$ and $q=x+z-p$ represent $b$. Thus wherever $b$ has a fixed bit, the bits of both endpoints are fixed and coincide with it. This proves $V(a)\subseteq V(b)$. In case of equality, add a representative for $a$ to its opposite, and do the same for $b$. The two coordinatewise sums agree, equalling one on variable coordinates and twice the same fixed bit elsewhere. Applying $F$ gives $2a=2b$. Consequently $V(a)\subsetneq V(b)$ along every nonconstant triple. The same conclusion holds at the other endpoint. The integer colour $|V(a)|$ takes values $0,\ldots,d$. [Kernel-checked colouring](HilbertCube.lean)

## Disjoint minimal relations and exact counts

Discard zero generators, which do not change $H$. Call a nonzero signed relation $r\in\{-1,0,1\}^d$ minimal if no nonempty proper restriction of it to its support is a relation. If $r,s$ are signed relations, apply the split rule to $r+s$ and $r-s$. The restrictions of $r$ to the coordinates at which $s$ agrees with it, and to those at which $s$ has the opposite sign, are both relations. Thus any signed relation on the support of a minimal relation agrees with it everywhere, has the opposite sign everywhere, or vanishes everywhere there. Two minimal supports that meet are equal, with signs agreeing up to reversal.

Every signed relation is a sum of minimal relations with disjoint supports, by successively removing nonempty minimal restrictions. Every relation of height at most two is therefore a sum of scalar multiples of the same disjoint minimal relations, by the split rule. Conversely all such sums are relations. This characterizes **all collisions** of both the binary word map and the doubled cube. Let $s_1,\ldots,s_k$ be the sizes of the minimal supports and let $f$ count the coordinates outside them.

On a support of size $s$, reverse the digits at its negative signs. Two words with digits from $0,\ldots,q$ then represent the same local class exactly when they differ by a constant in every coordinate, for $q=1,2$. Each class has one representative with minimum coordinate zero. There are $(q+1)^s-q^s$ choices. Choices from distinct supports and free coordinates are independent by the characterization of collisions. Therefore

$$
 |H|=2^f\prod_j(2^{s_j}-1),\qquad
 |H+H|=3^f\prod_j(3^{s_j}-2^{s_j}).
$$

Every $s_j\ge2$. Put $\beta=\log(5)/\log(3)$. The free factor satisfies $2^\beta<3$, and $(2^s-1)^\beta\le3^s-2^s$ for $s\ge2$, with equality at $s=2$. One can verify the elementary estimate without decimal logarithms. Use $\beta<3/2$ since $25<27$. For $s=3$, $7^3<19^2$. For $s\ge4$, $(3^s-2^s)/2^{3s/2}=(3/\sqrt8)^s(1-(2/3)^s)$ increases, and $3^4-2^4=65>64$. This proves $|H|^\beta\le |H+H|\le2N-1$. Repeating each generator $1,5,\ldots,5^{d-1}$ twice attains equality for $N=(5^d+1)/2$.

## Distinct generators and the exponential rate at length four

In a separate problem, Erdős and Sárközy defined $g_k(n)$ to be the least $M$ such that some $n$ distinct positive integers in $[1,M]$ have $k$-progression-free subset sums. Korsky obtained general bounds in June 2026. The September proof determined the exponential rate for $k=4$. The finite bounds and limit verified here are [the earlier manuscript's results](https://github.com/KokunoYumeto/erdos-problem-817-workbench/blob/main/paper/ep817_k4_rate.tex).

$$
\frac{19^{n/3}-1}{2n}\ \le\ g_4(n)\ \le\ 8\cdot19^{\lceil n/3\rceil-1}\quad(n\ge1),
\qquad \lim_{n\to\infty}g_4(n)^{1/n}=\sqrt[3]{19}.
$$

For the lower bound, distinct positive generators exclude supports of sizes one and two. For $s\ge3$, the inequality $3^s-2^s\ge19^{s/3}$ follows by raising both sides to the power $3/s$ and using $1-(2/3)^s\ge19/27$ and $3/s\le1$. Each free coordinate contributes $3\ge19^{1/3}$ also. Since $H+H\subset[0,2nM]$, the product estimate gives the stated bound. [Korsky, definition and previous bounds](https://arxiv.org/abs/2606.24139)

For the construction take the three generators $1,7,8$. Their subset sums form $C=\{0,1,7,8,9,15,16\}$, which is four-free. The 19 distinct integers of $C+C$ map bijectively to $\mathbb Z/19\mathbb Z$. Consequently the set of all $\sum_{j=0}^{m-1}19^j c_j$ with $c_j\in C$ is four-free. Reduce each of the two midpoint equations modulo 19. At the low digit equality of residues of pair sums forces equality as integers. The four low digits then form a four-term progression in $C$ and are equal. Subtract and divide by 19 to continue. This gives $3m$ distinct generators, with largest $8\cdot19^{m-1}$. Delete extra generators for intermediate $n$. The proof allows carries in the ordinary radix notation of a pair sum.

The rate concerns the generators of a **complete subset-sum set**. Erdős #142 concerns arbitrary progression-free subsets of an interval. The structural theorem rules out complete cubes as a dense obstruction on the four-versus-three branch. Crossing relations among many different cubes or incomplete cubes remain a separate issue. [Erdős comparison branch](https://lefttosolve.com/p/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1)

In particular, if $K$ complete cubes contained in a four-free maximizer cover even a fixed fraction $\mu>0$ of it, then $K\ge\mu r_4(N)/(2N-1)^{\log_5 3}\ge N^{1-\log_5 3-o(1)}$. The second inequality uses the Behrend lower bound for $r_3(N)$ and $r_4(N)\ge r_3(N)$. A proof based on combining the internal colourings of a subpolynomial number of complete cubes therefore cannot cover a fixed fraction of a maximizer. [Extraction estimates used on the project branch](README.md)

Dietmann and Elsholtz bound the dimension of cubes in progression-free sets. Cilleruelo and Tesoro show that a nonproper sumset contains a three-term progression. Pohoata and Roche-Newton investigate how large a three-free subset can be forced inside a general four-free set. The earlier #817 product count supplies the starting point for the sharp density corollary even though its published generator hypotheses exclude repeated directions. [Dietmann–Elsholtz](https://ems.press/journals/rmi/articles/13580) · [Cilleruelo–Tesoro, Lemma 2.2](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/On%20sets%20free%20of%20sumsets%20-%20Combinatorica.pdf) · [Pohoata–Roche-Newton](https://arxiv.org/abs/1905.08457)

## Reproducing the proofs

The representation argument, disjoint restrictions and product count have separate Lean modules. The cardinality theorem and the exponential limit import these common results. The definition of $g_4$ minimizes over injective lists of positive generators in $[1,M]$ and checks four-freeness of their entire binary cube. [Relations](HilbertRelations.lean) · [Counting independent factors](HilbertCounting.lean) · [Counting a minimal support](HilbertBlocks.lean) · [Product formula](HilbertSpectrum.lean) · [Sharp interval bound](HilbertDensity.lean) · [Equality examples](HilbertAttainment.lean) · [Base-19 construction](BaseNineteen.lean) · [Limit theorem](SubsetSumRate.lean)

The independent Python enumeration checks 20,348 multisets of one to five generators from 1 through 16, among which 1,274 yield four-free cubes. It checks all 4,547 nonconstant triples in those cubes against the strict variable-coordinate inclusion, computes minimal supports from binary word collisions, and compares both predicted cardinalities to exact integer sets. It also checks the base-19 product through nine generators. [Run the checker](check_hilbert_cubes.py)

Use the pinned formal-conjectures checkout at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with Lean 4.33.1. After exposing the project's accepted OMAReductions library as in its checker, set SRC to the absolute path of this research directory and run the following in the checkout.

~~~sh
lake build OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
for m in TernaryRigidity TernarySharpness TernaryRotation PuncturedPacking PuncturedStability PuncturedBoundary HilbertCube HilbertRelations \
         HilbertCounting HilbertBlocks HilbertSpectrum HilbertDensity HilbertAttainment \
         BaseNineteen SubsetSumRate; do
  lake env lean -R "$SRC" -o ".lake/build/lib/lean/$m.olean" "$SRC/$m.lean" || exit 1
done
lake env lean -R "$SRC" "$SRC/HilbertAudit.lean"
python "$SRC/check_hilbert_cubes.py"
~~~
