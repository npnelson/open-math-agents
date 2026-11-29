# A doubled difference forces a half-loss pair

Let $A$ be a valid set of $n\ge3$ labels in $\mathbb Z/N\mathbb Z$. Validity means that the only $n$-term multiset over $A$ with sum $\sum A$ is the all-ones multiset. In particular, a sum of distinct labels cannot equal a different multiset sum of the same length. Appending the unused labels would give a rival.

**Theorem.** Some admissible pair has normalized short-return loss at most $5/8$. If $A-A$ and $2(A-A)$ share any nonzero element, some admissible pair has loss at most $1/2$. The return inequality consequently gives

$$
  N\ge\left\lceil\frac{43}{32}2^{n-1}\right\rceil
  \quad\text{for every valid set},\qquad
  N\ge\left\lceil\frac{11}{8}2^{n-1}\right\rceil
  \quad\text{in the doubled-difference case}.
$$

Thus a counterexample to the half-loss conjecture would need at least nine labels and $(A-A)\cap2(A-A)=\{0\}$. This criterion includes a doubled difference realized by four distinct labels with unrelated starting points. All arguments below allow an arbitrary number of exterior labels. [Original conjecture](https://arxiv.org/abs/2607.08366) · [Return inequality and face reduction](README.md#proof) · [Half-loss through eight labels](EightLabels.md)

The $11/8$ **modulus** bound also holds for all sets through forty labels, by counting complementary sumsets in the remaining difference-set case. [Complementary layers](ComplementaryLayers.md)

## Counting faces after fixing a few coordinates

For a pivot pair $a,b$ with $4(b-a)\ne0$, a short return removes $U$ and adds $V$ among the exterior labels. It satisfies

$$
     \ell b+\sum U=h a+\sum V,\qquad h=\ell+|U|-|V|.
$$

Its source masks contain $U$ and omit $V$. A heavy face has $(\ell,h)=(2,2)$ and weight two. Light faces have types $(2,3)$ and $(3,2)$ and weight one. A face of support size $j$ contributes its weight times $2^{-j}$ to the loss. For distinct faces $(U,V),(W,Z)$ both $U\cap Z$ and $W\cap V$ are nonempty. Two heavy faces cannot reverse each other since $4(b-a)\ne0$. A three-label path $a,a+d,a+3d$ already supplies a half-loss pair, so throughout the proof we can assume there is no such path. Both supports of every light face are then nonempty. [Three-label theorem](BetterPairs.md) · [Earlier uniform argument](FourThirds.md)

By Bollobás's inequality the permutation weights $1/\binom{u+v}{u}$ sum to at most one, where $u=|U|,v=|V|$. A uniform random permutation places $U$ before $V$ with that probability, and crossing makes these events disjoint. The ratio of unweighted density to permutation weight is $\binom{u+v}{u}/2^{u+v}$. This is at most $1/2$ for nonempty support, and at most $3/8$ for support of size at least three. The central binomial probability decreases from one even size to the next. In particular, heavy faces of size $(r,r)$ for $r\ge3$ have weighted ratio at most $5/8$.

Fix some coordinates $C$ and a mask $M$ on them. Two faces compatible with $M$ must still cross in both directions *outside* $C$. A face fully supported on $C$ supplies its exact charge on each of its source masks and is alone there. Any other face must fix an outside coordinate. Their total conditional weighted charge is at most one, or at most $1/2$ when only light faces can occur. In the finite checks, a mask available to a further face must meet $V$ and omit at least one element of $U$ for every selected internal face $(U,V)$. This test uses crossing in both directions; it can overestimate the available masks.

## Switching from a disjoint exchange to a mixed pair

Suppose $a,b,x,y$ are distinct labels satisfying $y-x=2(b-a)$. Consider the mixed pair $(a,x)$ if admissible. A face with $\ell=2$ satisfies

$$
          x+y+\sum U=(h-2)a+2b+\sum V.
$$

This follows by substituting $2a=2b+x-y$ into the return equation. The two sides have the same length. If $y\notin U$, the left side is squarefree and the right contains $b$ twice. Therefore **every heavy face and every $(2,3)$ light face at this pair requires $y$ present**.

**Mixed-pair lemma.** If this mixed pair has no singleton heavy exchange, its loss is at most $1/2$.

First suppose there is no two-for-two heavy face either. Deleting $y$ from all heavy source supports preserves all heavy-to-heavy crossings, since no heavy target contains $y$. The permutation weight of each heavy face doubles on deletion, by $\binom{2r}{r}=2\binom{2r-1}{r}$. The original heavy faces therefore consume permutation weight $H\le1/2$. Each has weighted ratio at most $5/8$, and light faces have ratio at most $3/8$. The total is at most $(5/8)H+(3/8)(1-H)\le1/2$.

Otherwise fix one two-for-two face as $(\{0,1\},\{2,3\})$ on four *coordinate indices*, with 0 designating $y$. Enumerate the fully internal faces. All heavy and $(2,3)$ faces must have bit 0 in $U$. The remaining light type may use any nonempty disjoint supports of its prescribed sizes. For a mask available to other faces, an outside heavy face is possible only if bit 0 is present and each internal $U$ has an absent element *other than bit 0*. Indeed the new heavy target must meet $U$ and cannot contain $y$. Give such an assignment conditional charge one, and all other available assignments at most $1/2$. Summing the exact internal charges and these allowances over the 16 assignments gives at most 8 in each of the 22 possible internal families. The following section uses the same small enumeration for a second bound. [Python checker](exchange_closure.py) · [Lean mixed-pair certificate](ExchangeClosure.lean)

## Two forced completions contradict validity

Suppose for contradiction that every admissible pair loses more than $1/2$. For every disjoint exchange as above, admissibility of $(a,x)$ forces a singleton face at this pair by the mixed-pair lemma. Its removed label must be $y$. The new label is consequently

$$
                 z=y+2(x-a)=x+2(y-b).
$$

It is distinct from $a,x,y$. Applying the same lemma to the seed $(b,a,y,x)$ forces the same $z$, distinct from $b,y,x$, whenever $(b,y)$ is admissible. This rule also applies when the original step $b-a$ has order four.

Translate $a$ to zero and put $b=g$, $x=h$, $y=h+2g$. We first show that **both** mixed pairs are admissible. If $4h=4g=0$, the four labels lie in a single coset of the subgroup killed by four. Its order is at most four, and four distinct labels in it include a three-term arithmetic progression, violating validity. If $4h=0$ but $4g\ne0$, then $(b,y)$ is admissible and forces $z=3h+2g$, distinct from $b,y,x$. Now $(b,y,x,z)$ is an exchange, and its mixed pair $(b,x)$ is admissible because $4(x-b)=-4g\ne0$. Its forced singleton target is $z+2(x-b)=5h=x$, one of the pivots. This is impossible. Reversing the original seed also excludes $4(y-b)=0$.

Thus $z$ is distinct from all four initial labels. Apply the rule to $(a,x,y,z)$ and $(b,y,x,z)$. In any exchange with base step $d$ satisfying $4d\ne0$, the two mixed steps differ by $d$, so at least one is admissible. Both new seeds meet this condition, and they force the labels

$$
           P=z+2(y-a)=5h+6g,\qquad Q=z+2(x-b)=5h.
$$

The four labels $x,y,P,Q$ are distinct. We already know $P-y=4(y-b)\ne0$ and $Q-x=4h\ne0$. If $P=x$ then $y=3x-2z$, giving the three-label path $z,x,y$. If $Q=y$ then $x=3y-2z$, giving the path $z,y,x$. Finally, $P=Q$ would give $6g=0$, so $y-x=2g$ has order three. That pair loses zero: a two-step hit would also be an adjacent hit, and the three-step return to the original mask has $(\ell,h)=(3,3)$. These possibilities all contradict the assumptions.

But $x+y+P+Q=12h+8g=4z$. Replacing the four distinct labels by four copies of $z$ contradicts validity. This proves the half-loss conclusion for disjoint doubled differences.

If two edges realizing $g$ and $2g\ne0$ meet, they either coincide as unordered edges, giving an order-three step, or their three labels form an arithmetic progression or a three-label path after translation and reversal. An arithmetic progression violates validity and the other two cases already supply a qualifying pair. This covers every nonzero element of $(A-A)\cap2(A-A)$.

## The remaining uniform bound

We prove a local assertion: **at any admissible pair of a path-free set with no singleton exchange at that pair, the loss is at most $5/8$.** With no two-for-two heavy face, the permutation ratios already give this bound. Two other finite cases suffice.

* With exactly one two-for-two heavy face, fix its four coordinates as above. Enumerate all fully internal light faces. Every other heavy face has size $(r,r)$ with $r\ge3$. An available core mask of size one or three leaves at least two required outside bits on one side of every such heavy face. Its outside weighted ratio is at most $3/4$: for total outside support two the only case with two on one side is $(2,0)$ or $(0,2)$, and for support at least three use the $3/8$ binomial bound. On a size-two mask use one. Sizes zero and four cannot cross the selected face. The 21 internal families give a maximum total charge of 10 on 16 assignments.
* With at least two two-for-two heavy faces, fix two of them. Their support union has at most six coordinates, since the second must cross the first twice. Enumerate all further fully internal **heavy** faces. Each remaining available assignment has charge at most one: a fully internal light face would be alone there, and otherwise the outside-coordinate bound applies. The table gives the maximum total charge over all choices of internal heavy faces, including the two selected faces.

The first selected face has masks $(3,12)$ in binary-mask notation. The six possibilities for the second face come from the counts of the joint membership classes (required, omitted, free) of the two faces. Those counts classify relabelings, including relabelings of previously free coordinates.

| Core size | Second face | Internal heavy families | Maximum total charge / assignments |
|---:|---:|---:|---:|
| 4 | $(5,10)$ | 3 | $10/16$ |
| 5 | $(5,18)$ | 27 | $20/32$ |
| 5 | $(12,17)$ | 16 | $18/32$ |
| 5 | $(20,3)$ | 16 | $18/32$ |
| 5 | $(20,9)$ | 27 | $20/32$ |
| 6 | $(20,33)$ | 284 | $34/64$ |

These estimates give $5/8$ in all cases. When the difference sets intersect only at zero, every admissible pair lacks a singleton exchange, and the preceding meeting-edge argument rules out a three-label path. An admissible pair exists for $n\ge3$: otherwise all labels lie in a coset of the subgroup killed by four, in which any three distinct elements include an arithmetic progression. For a qualifying pair of loss $L$, the established return inequality is $N\ge(6-L)2^{n-1}/4$. Substitution proves the two modulus bounds. [Return inequality](FourThirds.md#recover-the-modulus) · [Lean finite tables](ExchangeClosure.lean)

There is a further reduction for the **modulus** question. A counterexample to the $11/8$ modulus bound of smallest cardinality would have no antipodal pair. Indeed, translate such a pair to $0,e$, with $e$ of order two. A second antipodal pair would give two equal squarefree two-term sums. The quotient by $\langle e\rangle$ therefore has $n-1$ distinct image labels. A rival of length $n-1$ in the quotient could be lifted arbitrarily and padded with either $0$ or $e$ to match the original total. Its image still differs from that of the original multiset, contradicting validity. Both the modulus and $2^{n-1}$ halve in this reduction. The earlier small cases supply the base. Thus, in a smallest modulus counterexample, the $n^2$ ordered sums $a+2b$ would all be distinct: an equality gives an element of $(A-A)\cap2(A-A)$, and doubling is injective on the labels once antipodes are excluded. [Sitjar's unique-antipode observation as formalized by Soto](https://github.com/JaviSoto/open-math-agents/blob/140fb3765725b20a8bb4975bc781e65557beb347/AffineDoubling.lean)

## Six labels supporting a chain give a stronger modulus

Suppose $A$ contains three disjoint pairs with differences $g,2g,4g$. After translation their labels are the images of the formal integer vectors

$$
          (0,0,0),(1,0,0),(0,1,0),(2,1,0),(0,0,1),(4,0,1).
$$

Then $N\ge50\cdot2^{n-6}=(25/16)2^{n-1}$. No independence assumption on the images of the three coordinate directions is needed.

To see this, for a general formal core of $k$ distinct images containing zero, let $s$ be the sum of its formal labels. Write $c(v)$ for the least length of a word in the core with formal sum $v$. If $c(s+t)+c(s-t)\le2k+1$, the nonzero formal displacement $t$ is forbidden between sums of *any* two exterior masks. Indeed, if $w(T)-w(S)$ equals the image of $t$ and $\delta=|T|-|S|$, one of the integer inequalities $c(s+t)\le k+\delta$, $c(s-t)\le k-\delta$ holds. In the first case replace the core and $T\setminus S$ by a word representing $s+t$ and $S\setminus T$, padding with zero to match lengths. The second case reverses $S,T$. Distinct exterior masks give a rival. For equal masks the replacement word still differs from the original core because the formal sums differ and the core labels have distinct images. For $t=0$, distinct masks are likewise excluded by the same replacement, since $c(s)\le k$. Thus a set of $H$ distinct offsets with this property for all pairwise differences gives $H\,2^{n-k}$ different residues.

Here $k=6$, $s=(7,2,2)$. Take $(i,j,l)$ with the following inclusive intervals for $i$.

| $j$ | $l=-1$ | $l=0$ | $l=1$ |
|---:|---:|---:|---:|
| 0 | $[-1,1]$ | $[-1,5]$ | $[2,6]$ |
| 1 | $[-1,3]$ | $[-1,6]$ | $[2,6]$ |
| 2 | $[-1,5]$ | $[0,6]$ | $[4,6]$ |

These 50 offsets have 1,225 unordered pairs. The largest cost sum is 12. The Python check computes shortest lengths by breadth-first search. The Lean check independently represents $(i,j,l)$ using $j$ middle coins, $l$ upper coins, and $i-2v-4w$ unit coins for $0\le v\le j$, $0\le w\le l$ with nonnegative remainder. [Python verification](exchange_closure.py) · [Lean certificate](ExchangeClosure.lean)

The incidence tables, the 50 offsets and the forced sum identity have Lean certificates. The reductions from validity and from arbitrary exterior masks are written proofs. Running `python -B research/fonollosa/exchange_closure.py` also recomputes the seven powers of two modulo 127 and all seven deletions. Their best losses are $1/2$ and zero, respectively. The proof switches pairs in the original set and never assumes that deleting a label preserves its optimal loss.
