# Short returns on six labels

Let a valid set of six labels generate, after translation, a cyclic group of order
$m$. Its original ambient modulus may be any multiple of $m$. Identify the
generated group with the order-$m$ subgroup of $\mathbb Q/\mathbb Z$. This
preserves multiset validity, first returns, and admissibility of a pair
($4(b-a)\ne0$). The loss of a pair is the total short-return charge divided by
the 16 subsets of its four exterior labels. Fonollosa had already verified
the numerical minimum through seven labels. Here the quantity under study
is the loss attained by the best pivot pair within each valid set.
[Return definitions](BetterPairs.md) · [Original problem](https://arxiv.org/abs/2607.08366)

## Classification

**Every valid six-label cyclic set has an admissible pair of loss zero except
for 173 affine classes in their generated subgroups.** Every exception contains
three distinct labels $a,a+g,a+3g$. Its best pair loses exactly $1/8$ in
168 classes and exactly $1/2$ in the other five. Consequently $1/2$ is the
sharp worst-case value for six labels, and a set avoiding that triple always
admits a zero-loss pair. [All 173 representatives and their minimum charges](six_positive.tsv)

| Generated subgroup order | Canonical representative with best loss $1/2$ |
|---:|---|
| 60 | $\{0,1,3,7,15,31\}$ |
| 62 | $\{0,1,3,7,15,31\}$ |
| 62 | $\{0,1,16,24,28,30\}$ |
| 63 | $\{0,1,3,7,15,31\}$ |
| 64 | $\{0,1,3,7,15,31\}$ |

The largest generated order with positive loss at every pair is **134**.
It occurs for $\{0,1,3,12,19,94\}$, whose best loss is $1/8$. Thus orders
above 134 always admit a zero-loss pair. An ambient group of larger order can
still contain a scaled copy of any listed example.

For the six-label modulus argument this gives a direct dichotomy. A
zero-loss pair yields $2N\ge6\cdot16$, and the three-label packing theorem
gives $N\ge6\cdot 2^3$ in every exception. Both give $N\ge48$. Fonollosa's
verified numerical minimum at six labels is 60. The classification describes
the behavior of the pivot method on every set, including sets at larger
moduli. [Three-label packing](TriplePacking.lean) · [Fonollosa](https://arxiv.org/abs/2607.08366)

## Equations forced by positive loss

Fix endpoints $a,b$. Cancel shared labels in a return from one exterior mask
to another. Write $U$ for the removed labels and $V$ for the added labels.
The forward and reverse lengths $l,h$ are at least two and
$h=l+|U|-|V|$. A positive charge requires $(l,h)$ in
$\{(2,2),(2,3),(3,2)\}$. The resulting equation in the original coordinates is

$$
 h a-l b-\sum_{x\in U}x+\sum_{y\in V}y=0.
$$

Conversely, at an admissible pair of a valid set each such equation gives
exactly $2^{4-|U|-|V|}$ originating masks. The other exterior bits are free.
A hit at step two or three must be first, since two neighboring hits would
contradict anchored subset-sum injectivity. Each mask returns to a unique
target, so charging these faces by $6-l-h$ counts the exact loss numerator.
There are 50 possible signed equations at each pair. An empty swap of type
$(2,2)$ would force $2(b-a)=0$ and is excluded by admissibility.

At least one pair is admissible because six distinct elements cannot lie in
a coset of the four-torsion subgroup. Name such a pair $x_0,x_1$ and translate
$x_0$ to zero. If every admissible pair has positive loss, a first equation,
up to reversing the endpoints and permuting the exterior labels, has one of
the following four coefficient rows.

```text
 2 -2  -1  1  0  0
 2 -2  -1 -1  1  1
 2 -3   1  0  0  0
 2 -3  -1  1  1  0
```

## Why the enumeration stops for every modulus

At an intermediate stage write the six labels as
$x_i=o_i/m+\sum_j B_{ji}t_j$ in $\mathbb Q/\mathbb Z$, where the $t_j$ range
independently over that group. Order their integer vectors of free
coefficients lexicographically. Select labels at opposite extremes and
orient them from low to high. Let $D>0$ be the difference of their free
coefficient vectors. The exterior vectors, after translation, lie between
$0$ and $D$ in this ordered abelian group.

For a short equation to hold independently of the free parameters, the sum
of the added exterior vectors minus the removed ones must equal $lD$.
For $(2,3)$ there is room for at most one added label. For $(3,2)$ there
is room for at most two. Neither can reach its required displacement. For
$(2,2)$ the only possibility is two added labels both at the high extreme and
two removed labels both at the low extreme. That uses all four exterior labels.

Thus a permanent short hit at opposite extremes requires a three-against-three
split. Write $X,Y$ for the low and high triples of actual labels. For
$a\in X,b\in Y$ the unique possible permanent hit would imply

$$
                   3(b-a)=\sum Y-\sum X.
$$

If this held permanently for all nine cross pairs, the three members of $X$
would lie in one coset of the three-torsion subgroup. If distinct they form a
three-term progression, which violates validity by replacing its two ends
with two copies of its middle. Coincident labels also disqualify the set.
Hence at least one extreme pair has no permanent short hit on any component
that can contain a valid six-label solution.

For that pair, either $4(b-a)=0$ at the desired point or a nonpermanent short
equation holds there. Each gives a row with a nonzero free slope. Integer
Euclidean column operations change the free basis unimodularly and turn
the slope into $(d,0,\ldots,0)$ with $d>0$. An equation
$d t_1=c$ in $\mathbb Q/\mathbb Z$ has exactly $d$ solutions, all retained.
Each component now has one fewer free parameter. After the first row there
are only four parameters left. This proves finiteness without imposing a
modulus cutoff.

There is also a numerical bound independent of the search program. The five
independent rows along a branch have coordinate sum zero. After removing the
column of $x_0$, the absolute determinant annihilates the five remaining
labels by the adjugate identity. Thus $m$ divides it. All six maximal minors
have the same absolute value, so the determinant is at most the product of
the full row norms divided by $\sqrt6$ by Cauchy–Binet and Hadamard.
A short row has norm at most $4$. A four-torsion row has norm $\sqrt{32}$.
At most three distinct four-torsion rows can occur in a valid branch, since
any three distinct labels in the same coset of the cyclic four-torsion form
a three-term progression. Consequently any all-positive primitive set has
$m\le\lfloor(\sqrt{32})^3\,4^2/\sqrt6\rfloor=1182$. When $m$ is odd all
five rows are short and $m\le418$.

## Reproduction

Run the checker from the repository root with Python 3.9 or later.

```text
python -B research/fonollosa/six_pivots.py --list
python -B research/fonollosa/six_pivots.py --check-ledger
```

The four possible first equations can run on four independent CPU workers.
`--workers 1` runs them serially. Each branch prunes permanent rival
multisets. On the last free line the checker intersects exact rational root
sets and checks every surviving point against all 15 endpoint pairs. The
list uses the subgroup generated by the label differences. Its representatives
are the lexicographically least sorted sets over translations and multiplication
by units. The program rechecks validity by direct multiset enumeration and
rescans first returns in both orientations on every listed orbit. The
independent search builds valid sets one label at a time over moduli 32 through
134. It found 275,559 primitive valid affine classes in that interval and
recovered exactly the same 173 exceptions. The torus enumeration examined
70,946,354 rational parameter values at its last stage, counting repetitions
across branches. It also covers generated orders above 134. The second
command runs the independent checks alone.
This is a written reduction and exact computation. The Lean formalizations
in this project concern the earlier packing theorems.
[Exact verifier](six_pivots.py) · [Independent search](search.py)

## A finite target for seven labels

The same extremal argument gives a reduction for seven labels before any
enumeration. Suppose every admissible pair loses more than $1/8$. With
five exterior labels, a heavy short return can exchange at most two labels
on each side. A flat heavy equation at the extremes must therefore remove
two lows and add two highs. For type $(2,3)$ there can be at most two added
labels, so a flat hit must add two highs and remove three lows. For type
$(3,2)$ it must add three highs and remove two lows. Here a flat equation
means that its free coefficients vanish. In every case the removed labels
are all low and the added labels all high.

At a valid point two distinct short faces must cross in both directions.
Two faces of the preceding forms cannot cross even once. Thus at most one
flat face can contribute at the chosen pair. Its normalized contribution is
at most $2/2^4=1/8$. An inadmissible pair supplies a new four-torsion row.
An admissible pair losing more than $1/8$ supplies a new short row with
nonzero free slope. Either way six independent equations can be obtained.
[Crossing proof](README.md#proof)

The determinant argument now has seven columns. At most three independent
four-torsion rows occur, and each short row has squared norm at most 18.
Thus the generated subgroup order is at most
$\lfloor24^3/\sqrt7\rfloor=5224$, or
$\lfloor18^3/\sqrt7\rfloor=2204$ if odd. These bounds apply in particular
to any counterexample to the half-loss rule on seven labels. The subsequent
seven-label calculation proves the rule and classifies its equality cases.
[Seven-label proof](SevenLabels.md)

At eight labels the six exterior coordinates permit one additional flat
return type. A heavy swap can use all six coordinates, exchanging a
three-element subset $U$ for its complement. It requires
$2\sigma(U)=\sigma(E)-2(b-a)$ in coordinates anchored at $a$.
Exterior subset sums are injective, and doubling in a cyclic group has at
most two preimages. Thus at most two such swaps contribute, each charging
only $2/64$. All other flat faces are saturated at the extrema just as in
the seven-label argument, so together they charge at most $1/8$.
Any admissible extreme pair losing more than $3/16$ therefore supplies
a new equation. Seven independent rows suffice. With at most four
four-torsion rows and squared short-row norm at most 18, the resulting
subgroup order is at most $27648$, or $8748$ for odd order. This also gives
a finite search for the eight-label half-loss question.
