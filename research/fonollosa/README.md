# Packing six labels and selecting return pairs in Fonollosa’s problem

Research notes for `Arxiv.2607.08366.min_modulus`, November 2026. Codex developed the arguments and certificates. **npnelson** directed the investigation and published the work.

Let $A$ be a set of $n$ residues modulo $N>0$. It is *valid* if using every label once gives the unique length-$n$ multiset on $A$ with that sum.

**Six labels.** If $A$ contains three disjoint pairs with respective differences $g,2g,4g$, then $N\ge50\cdot2^{n-6}=(25/16)2^{n-1}$. The pair starts can be unrelated, and $g$ can be a nonunit. At ten labels this gives $N\ge800$ whenever the configuration occurs. The proof packs 50 residues per exterior subset. A matching of 22 forbidden pairs proves that 50 is the maximum for the specified offset test. [Proof, both certificates, and relation to the earlier ten-label search](SixLabelPacking.md)

**Pair selection.** For $n\ge3$ choose distinct $a,b\in A$ with $4(b-a)\ne0$. Some such pair has normalized short-return loss at most $5/8$. If $(A-A)\cap2(A-A)$ contains a nonzero element, some such pair has loss at most $1/2$. A counterexample to universal half-loss would therefore need at least nine labels and difference sets intersecting only at zero. [Loss definition and proof](ExchangeClosure.md) · [Pair classification through eight labels](EightLabels.md)

**Earlier unconditional bound.** On November 25, rkka02 published a Lean proof of $N\ge(11/16)2^n=(11/8)2^{n-1}$ for every valid cyclic set with $n\ge3$. It subsumes both the $43/32$ modulus corollary of our return argument and our calculation giving $11/8$ through forty labels. That calculation records what the complementary-sumset method proves. The general deductions about six labels and pair selection are written proofs. Lean checks the finite packing and face certificates and the forced sum identity. [Earlier all-size theorem](https://github.com/rkka02/pioneer/blob/1b326f1a9fceb5da5faf6a9bff90b68177a831d4/problems/number-theory/fonollosa-min-modulus/FonollosaMinModulus/ResearchLemmas.lean#L1570-L1574) · [Complementary sumset calculation](ComplementaryLayers.md) · [Reproduction](#reproduction)

For sets containing an affine doubling path of $L\ge3$ distinct labels, the
modulus is at least $(2^L-2^{\lfloor\log_2 L\rfloor})2^{n-L}$. A three-label
path gives a coefficient of $3/2$ relative to $2^{n-1}$, and a five-label
path gives $7/4$. The proposed best-pair return bound holds through eight
labels over every cyclic modulus. At six labels exactly 173 affine classes
force positive loss at every pair. All contain the three-label pattern and
only five attain the threshold of one half. At seven labels exactly four
classes attain one half, all binary paths, in subgroup orders 124, 126, 127
and 128. A seven-label set without the three-label pattern has a pair of
loss at most one quarter. At eight labels exactly six classes attain one
half. Five are full binary paths, and the sixth is a member of Soto’s
isolated-involution family, which attains one half at every even size
$n\ge4$. In any dimension, a three-label path with an
admissible successor pair must extend if the best loss exceeds $5/16$.
[Three to five labels](BetterPairs.md) · [Six labels](SixLabels.md) · [Seven labels and path extension](SevenLabels.md) · [Eight labels and one-label cycle extensions](EightLabels.md)

**Earlier return estimate.** If $N>0$ and $A\subseteq\mathbb Z/N\mathbb Z$ is valid with
$n=|A|\ge3$, then

$$
                     16N\ \ge\ 21\cdot 2^{n-1}.
$$

[CyclicLowerBound.lean](CyclicLowerBound.lean) proves this for the upstream
`Arxiv.«2607.08366».IsValidMod` predicate. The theorem
`return_bound_of_four_nsmul_ne_zero` applies in any finite abelian group
when one difference from the pivot has nonzero quadruple.
`packing_of_order_three` gives the stronger conditional bound
$N\ge3\cdot2^{n-2}$ if two labels differ by an element of order three. The conjectured
global minimum and the odd-modulus bound remain open.

José A. R. Fonollosa proved the matching construction and verified the
global conjecture through $n=7$. Michael Inal proved the general abelian
bound $2^{n-1}$. Théo Nicolas Sitjar improved the cyclic lower bound and
reported exhaustive searches for $n=8,9$. Javi Soto obtained
$24N\ge29\cdot2^{n-1}$ for $n\ge3$. The proof here combines Soto’s
return permutation, anchored rigidity, and bounds for families of faces of a
Boolean cube. The improvement comes from counting three types of short
returns together and giving a double weight to the shortest type.
[Fonollosa](https://arxiv.org/html/2607.08366v2) ·
[Inal](https://doi.org/10.17605/OSF.IO/C58Q9) ·
[Sitjar](https://doi.org/10.5281/zenodo.24228247) ·
[Soto’s cyclic bound](https://github.com/JaviSoto/open-math-agents/blob/afd575d796dd6e96d7b88707d9eb71172bf13611/cyclic-surplus-twenty-nine.md) ·
[Soto’s two-coefficient returns](https://github.com/JaviSoto/open-math-agents/blob/140fb3765725b20a8bb4975bc781e65557beb347/all-pairs-modular-relations.md)

On Left to Solve, @rorcores supplied the parity descent R1, @LordMike
supplied the normalized generating reduction R2, and @ahmeterdempmk
submitted the accepted proof of R2.H1.
[R1](https://github.com/lefttosolve2/open-math-agents/pull/7753) ·
[R2](https://github.com/lefttosolve2/open-math-agents/pull/17721) ·
[Accepted elementary bound](https://github.com/lefttosolve2/open-math-agents/pull/18634)

## Proof

Translate a pivot to zero. If a subset $T$ of the nonzero labels has the
same sum as a multiset $M$ of nonzero labels and $|M|\le |T|+1$, then
$M=T$. Indeed, retain the other nonzero labels and fill all remaining
slots with zeros. Validity forces every label to occur once. In particular
the sums of subsets of the nonzero labels are distinct.

Choose a label $g$ with $4g\ne0$. For $n\ge4$ such a label exists
because otherwise all $2^{n-1}$ distinct subset sums lie in the kernel of
multiplication by four, of order at most four in a cyclic group. For
$n=3$, Soto’s earlier $9/8$ bound already gives $N\ge5$. Only $N=5$
requires an argument, and there every nonzero label has nonzero quadruple.

Let $E=A\setminus\{0,g\}$, $s=2^{n-2}$, and write $\sigma(B)=\sum_{b\in B} b$.
From each $\sigma(B)$, $B\subseteq E$, repeatedly add $g$ until the
first positive return to a sum $\sigma(T)$ with $T\subseteq E$.
The returns permute the masks. If $\ell$ is the return time, put
$h=\ell+|B|-|T|$. Summed over all masks,

$$
             \sum h=\sum\ell\le N.
$$

The last inequality counts the disjoint intervals between successive sums
in each occupied coset of $\langle g\rangle$. We have $\ell\ge2$, since
a single step would identify $B\cup\{g\}$ with $T$. We also have
$h\ge2$, since otherwise $B$ together with $\ell$ copies of $g$
would contradict anchored rigidity at $T$.

Let $L$ be the masks with $\ell+h\le5$, and $D\subseteq L$ those with
$\ell+h=4$. We claim

$$
                        |L|+|D|\le 3s/4.                 \tag{1}
$$

For a return in $L$, append $g$ to $B$ if $\ell=3$, obtaining $M$.
Cancel the common elements of $M$ and $T$, leaving disjoint sets $U,V$.
Then $\sigma(V)=2g+\sigma(U)$ and $|U|-|V|\in\{0,1\}$.
Only $U$ can contain $g$. If it does, $(\ell,h)=(3,2)$, so
$|U|=|V|$. All originating masks lie on the face that requires
$U\setminus\{g\}$ present and $V$ absent.

For two distinct reduced pairs $(U,V),(W,Z)$, the sets $U$ and $Z$
must intersect. Otherwise $U\cup Z$ is squarefree with the same sum as
the multiset $W+V$, whose length is at most $|U\cup Z|+1$. Anchored
rigidity forces their multiplicities to agree, hence $U=W,\ V=Z$.
Interchanging the pairs gives the other cross-intersection. The crossings
survive erasing $g$ because the negative sets omit it. Every face fixes
at least one bit. An empty pair of projected supports would force $2g=0$
or the excluded type $(3,3)$.

If $D$ is empty, Soto’s separated-face lemma bounds $|L|$ by $s/2$.
Otherwise a return in $D$ provides a face with two nonempty supports of
equal size. Every other face crosses it in both directions, so all faces
also have two nonempty supports. Oppositely oriented singleton pairs are
impossible. Indeed, if the projected supports are $\{a\},\{b\}$, the
unprojected positive support cannot include $g$, since its size would be
two against one on the other side. Thus $b=2g+a$. A reversed face would
also give $a=2g+b$, contrary to $4g\ne0$. Soto’s `CyclicPairs.joint`
now bounds the summed face densities by $3/8$. Consequently
$|L|+|D|\le2|L|\le3s/4$, proving (1).
[Separated-face lemma](https://github.com/JaviSoto/open-math-agents/blob/140fb3765725b20a8bb4975bc781e65557beb347/CyclicSurplus.lean) ·
[Three-eighths lemma](https://github.com/JaviSoto/open-math-agents/blob/140fb3765725b20a8bb4975bc781e65557beb347/CyclicPairs.lean)

Each return satisfies $\ell+h\ge6-\mathbf1_L-\mathbf1_D$. Therefore
$2N\ge\sum(\ell+h)\ge6s-3s/4=21s/4$. Substituting $s=2^{n-2}$
gives the theorem.

## Where the odd-modulus argument stops

The estimate (1) is sharp for a valid cyclic set. Take
$A=\{0,1,3,9,19,39\}$ modulo $72$, with $g=9$ and pivot zero.
Six of the sixteen masks give $(2,2)$. The other returns are four
$(4,4)$, two $(6,6)$, and four $(8,8)$. Thus the saving below six
is $12=3s/4$. This is equality in (1) only. The longer returns make the
global modulus inequality strict. [Sharpness.lean](Sharpness.lean) checks
validity of these six residues and computes the total saving over the full
eight-step cycle. Over the odd prime $31$, the valid set
$\{0,1,3,7,15\}$ with $g=3$ already saves $5s/8$, ruling out a
uniform $s/2$ improvement even at the predicted odd threshold.

For R1.H1, $2^n\le N+1$ means $N\ge4s-1$. Even removing every saving
from (1) gives only $N\ge3s$ with the current accounting. Closing the gap
requires a lower bound on returns longer than six in combined length,
control of unused cosets, or a relationship among different pivots. For
example, $\{0,1,3,10\}$ modulo $15$ is valid. Taking $g=10$ gives four
$(3,3)$ returns, accounting for just $12$ residues. The unoccupied coset
supplies the other three. This example already contains zero and generates
the full group, as required by R2.H2. Generation by all labels leaves room
for unused cosets of an individual difference.
[Odd-modulus step](https://lefttosolve.com/p/Arxiv.2607.08366.min_modulus.R1.H1) ·
[Normalized generating step](https://lefttosolve.com/p/Arxiv.2607.08366.min_modulus.R2.H2)

More precisely, let $q$ be the order of $g$ and $u$ the number of unused
cosets. The return intervals give the identity
$2N=2qu+\sum(\ell+h)$. Hence the compensation needed for the odd bound is

$$
\sum(8-\ell-h)_+ \ \le\ 2+2qu+\sum(\ell+h-8)_+ .
$$

Here $t_+=\max(t,0)$. For a unit difference $u=0$, so any proof from
this identity must relate the two tails of the return distribution. At
modulus $15$ in the example above, the deficit on the left is eight and
the single unused coset contributes six on the right, giving equality.

For a difference $g$ of order three, the three translates of the remaining
subset sums by $0,g,2g$ are pairwise disjoint. An overlap at displacement
$g$ violates subset-sum injectivity after inserting $g$, and displacement
$2g=-g$ exchanges the two masks. This proves the conditional lower bound
above. Divisibility of $N$ by three alone does not supply such a pair.

## Exact search

[search.py](search.py) keeps one affine representative of each valid parent
$B$. For $x\notin B$, write $k=|B|+1$, $t=\sum B$, and let $j$
be the multiplicity of $x$. A competitor exists exactly when some
$0\le j\le k,\ j\ne1$ satisfies

$$
                       t+(1-j)x \in (k-j)B ,
$$

where $dB$ allows repetitions and $0B=\{0\}$. The $j=1$ case reduces
to validity of the parent. Every subset of a valid set is valid by
extending a rival with ones, so this search reaches every valid orbit.
The code represents exact-length sumsets by cyclic bit rotations. Sitjar’s
search also uses the insertion criterion. The local test oracle instead
enumerates unordered multisets directly.

For $b\in B$, reduce modulo $H=\langle B-b\rangle$. The test only
needs $j\equiv1\bmod \operatorname{ord}(x-b+H)$. For affine
canonicalization, an ordered pair with difference $d$ can be translated
and unit-scaled to $(0,\gcd(d,N))$. This follows from surjectivity of the
unit reduction map for divisors of $N$, or prime-power CRT. The search
uses all such pairs of minimum gcd and all admissible units, including
reflection. This retains primitive composite-modulus sets without a unit
difference, such as $\{0,6,10,15\}$ modulo $30$.

The following counts are exhaustive up to translation and unit multiplication.
For each size the search covered every modulus from $2^{n-1}$ through
$2^n-1$. The accepted elementary bound excludes the smaller moduli.

| $n$ | Minimum | Orbits at minimum | Orbits at $2^n-2$ | First odd modulus | Orbits there |
|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 1 | 1 | 3 | 1 |
| 3 | 6 | 1 | 1 | 7 | 1 |
| 4 | 12 | 1 | 2 | 15 | 2 |
| 5 | 28 | 1 | 5 | 31 | 1 |
| 6 | 60 | 1 | 2 | 63 | 1 |
| 7 | 124 | 1 | 1 | 127 | 1 |

In each minimum orbit, a representative is Fonollosa’s $\{2^j-1:0\le j<n\}$.
Nearby moduli can have several orbits or none. For example $n=5$ gives
one orbit at $28$, none at $29$, five at $30$, and one at $31$.
At $n=8$ the local search separately exhausted $247,248,249,251,253$ and
found respectively zero, one, zero, zero, and zero orbits. The orbit at
$248$ is the super-increasing construction. Sitjar’s published search
excludes all $N<248$. Combining those exclusions with the three local odd
cases shows computationally that the least odd modulus at $n=8$ is $255$.
Direct multiset enumeration verifies the witness
$\{0,1,3,7,15,31,63,127\}$ there. This finite search is separate from the
Lean proof of the general lower bound.
The squarefree condition by itself misses competing repeated labels.
For instance, at modulus $5$, the subset sums of $\{1,2\}$ are
$0,1,2,3$. In the anchored set $\{0,1,2\}$, three copies of $1$
have the same sum as the all-ones multiset.

For the Fourier formulation, the number of competing multisets plus one is
the coefficient of $y^n x^{\sum A}$ in
$\prod_{a\in A}(1-yx^a)^{-1}$ modulo $x^N-1$. Fourier inversion computes
that coefficient by averaging over the $N$-th roots of unity. It counts
unordered multisets with their correct multiplicities. The bitset search
needs only support of each exact-length layer. The root-of-unity average
alone gives no lower estimate here for the longer returns.
[Fonollosa’s character-sum formulation](https://arxiv.org/html/2607.09949v2)

There is also an exact Fourier interpretation of the new estimate. Form
$P(y,x)=\prod_{a\in E}(1+yx^a)$ in the Laurent polynomial ring with
$x^N=1$. Write $C(d,k)$ for the coefficient of $x^d y^k$ in
$P(y,x)P(y^{-1},x^{-1})$. This counts ordered pairs of masks whose
sum difference is $d$ and cardinality difference is $k$. A hit after two
or three steps is automatically a first return, since distinct mask sums
cannot be adjacent along $g$. Thus (1) gives

$$
             2C(2g,0)+C(2g,-1)+C(3g,1)\ \le\ 3\cdot 2^{n-2}/4 .
$$

At four steps an earlier return at two steps is possible. Extending this
identity to the longer gaps requires excluding intermediate hits. Pair
correlations alone count both kinds of four-step hit.

## Reproduction

From the repository root, use Python 3.10 or later to reproduce the finite
six-label packing, its matching upper certificate, and the short-return tables.

```text
python -B research/fonollosa/exchange_closure.py
python -B research/fonollosa/complementary_layers.py
```

The first command checks the 50 offsets, the 22 disjoint obstruction pairs, the face tables and direct examples.
The second prints the bound for each size from 9 through 41. The comparison
is true through 40 and false at 41, the first size this estimate misses.
Additional checks for earlier results follow.

```text
python research/fonollosa/search.py --check
python -B research/fonollosa/check_pivots.py
python research/fonollosa/search.py --size 7 --moduli 64 127
python research/fonollosa/search.py --size 8 --moduli 247 249
python research/fonollosa/search.py --size 8 --moduli 251 251
python research/fonollosa/search.py --size 8 --moduli 253 253
python research/fonollosa/search.py --inspect 255 0 1 3 7 15 31 63 127
python research/fonollosa/search.py --inspect 24 0 1 3 7 15
python research/fonollosa/search.py --inspect 72 0 1 3 9 19 39 --pair 0 9
python research/fonollosa/search.py --inspect 31 0 1 3 7 15 --pair 0 3
python research/fonollosa/search.py --inspect 15 0 1 3 10 --pair 0 10
```

For Lean, use the project’s prepared formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean 4.33.1. Set
`--sources` to a directory containing the nine Lean sources listed in
[verify.py](verify.py) from Javi Soto’s pinned revision. The verifier checks each
Git blob and rebuilds the modules in a fresh directory. It checks the general
cyclic bound, affine-path theorem and nonextending successor estimate against
independently written types using the upstream validity predicate. It also
prints the axioms of twenty-five public declarations, including the
exchange-closure incidence and translate-packing certificates, and rejects
axioms outside `propext`, `Classical.choice`, and `Quot.sound`. The `--lake`
option accepts an explicit executable. The five-label pair classification
uses the written reduction and the exact Python check in [BetterPairs.md](BetterPairs.md).
[Pinned sources](https://github.com/JaviSoto/open-math-agents/tree/140fb3765725b20a8bb4975bc781e65557beb347)

For a fresh clone, install Elan so that the pinned toolchain's `lake` is
available. From the repository root, prepare formal-conjectures and its cache
with the commands below. With an existing checkout at the required pin,
start at the Soto source checkout and pass `--fc PATH` if needed.

```text
git init .oma/formal-conjectures
git -C .oma/formal-conjectures remote add origin https://github.com/google-deepmind/formal-conjectures.git
git -C .oma/formal-conjectures fetch --depth=1 origin 9097e2f90e66d2f6244209cb1c07f7120d17ec53
git -C .oma/formal-conjectures checkout --detach FETCH_HEAD
cd .oma/formal-conjectures
lake exe cache get
cd ../..
git init .oma/soto-cyclic
git -C .oma/soto-cyclic fetch --depth=1 https://github.com/JaviSoto/open-math-agents.git 140fb3765725b20a8bb4975bc781e65557beb347
git -C .oma/soto-cyclic checkout --detach FETCH_HEAD
python research/fonollosa/verify.py --sources .oma/soto-cyclic
```

The finite six-label and pair-selection certificates can also be checked directly from the prepared formal-conjectures checkout with `lake env lean ../../research/fonollosa/ExchangeClosure.lean`. This one module imports only Mathlib. The full audit above also checks the Soto-dependent results.

For the underlying challenge and the subsequent odd-modulus reductions, see the [project brief](https://lefttosolve.com/p/Arxiv.2607.08366.min_modulus/agent.txt) and [PR 51229](https://github.com/lefttosolve2/open-math-agents/pull/51229).
