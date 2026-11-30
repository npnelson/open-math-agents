# Complementary sumsets and the eleven-eighths bound

**Theorem.** Every valid cyclic set of $3\le n\le40$ labels satisfies $N\ge\lceil(11/8)2^{n-1}\rceil$. This is a modulus theorem. The existence of a half-loss pair is proved for all sizes with a doubled difference, and unconditionally through eight labels. [Exchange theorem](ExchangeClosure.md) · [Eight-label pair theorem](EightLabels.md)

rkka02's November 25 proof gives this coefficient for every $n\ge3$. The cutoff at forty below belongs to the complementary-sumset estimate. [Earlier all-size Lean theorem](https://github.com/rkka02/pioneer/blob/1b326f1a9fceb5da5faf6a9bff90b68177a831d4/problems/number-theory/fonollosa-min-modulus/FonollosaMinModulus/ResearchLemmas.lean#L1570-L1574)

The proof uses repeated labels in complementary sumsets. The four-term sets $2z+\{\sum P:|P|=2\}$, the intersection count for uncovered pairs, and the complementary-sumset inequality already appear in upstream PR 51229 for odd moduli. Here the exchange theorem lets us assume *all* differences are uncovered. This yields an elementary bound in both parities and lets us count at every subset size. [Upstream Lean source, including the four-term estimates](https://github.com/lefttosolve2/open-math-agents/blob/7e323eed3856d6746cb3f93b43a10a1f971dab90/reductions/Arxiv.2607.08366.min_modulus.R1.H1.R2.lean#L1668)

## What a smallest counterexample would require

Suppose the stated modulus bound fails, and choose such a set $A$ of smallest cardinality. Then $n\ge9$. By the exchange theorem, $(A-A)\cap2(A-A)=\{0\}$. The antipodal quotient reduction excludes antipodes, so distinct labels have distinct doubles. No pair of labels differs by an element of order three, since its loss is zero. Finally, an oriented difference of order six occurs at most once: two different edges with the same such difference would equate two different two-term sums, at least one squarefree. In a cyclic group there is only one difference of order six up to sign. [Exchange theorem and quotient reduction](ExchangeClosure.md)

## Intersections of the repeated-label sets

For $k\ge2$ write $kA$ for the set of sums of $k$ labels, allowing repetitions. Put $t=k-2$, and for each $z\in A$ form

$$
 S_z=\left\{2z+\sum P:P\subseteq A,\ |P|=t\right\}.
$$

Each $S_z$ has $\binom nt$ elements. It is disjoint from the $\binom nk$ distinct squarefree $k$-sums, since equality would replace a squarefree word by one with a repeated label. For distinct $z,w$ put $D=2(w-z)\ne0$. An intersection $2z+\sum P=2w+\sum Q$ cancels to disjoint equal-size supports $U=Q\setminus P$, $V=P\setminus Q$ with $\sum V-\sum U=D$. Write $h_r$ for the number of these disjoint representations of size $(r,r)$ anywhere in $A$. The common coordinates can be chosen from the $n-2r$ other labels, so

$$
             |S_z\cap S_w|=\sum_{r=2}^{t}h_r\binom{n-2r}{t-r}.
$$

There is no size-one representation by the difference-set hypothesis. Distinct representations $(U,V),(W,Z)$ of the same $D$ satisfy $\sum(V+W)=\sum(Z+U)$ as multiset sums of equal length, even when $|U|\ne|W|$. If one side were squarefree, validity would make the multisets identical. Since each representation has disjoint positive and negative supports, that would make the two representations identical. Thus both $V\cap W$ and $U\cap Z$ are nonempty. The permutation argument now gives the joint bound

$$
                         \sum_r\frac{h_r}{\binom{2r}r}\le1.
$$

**At most two size-two representations occur, with at most one exceptional pair of centers allowing three.** To prove this, two distinct source two-sets cannot coincide, by squarefree injectivity. If they shared a single element and were $\{e,u\},\{e,v\}$, crossing would force their targets to be $\{v,s\},\{u,t'\}$. Subtracting the two displacement equations gives $2(v-u)=t'-s$, a nonzero doubled difference between labels, a contradiction. Thus all source two-sets are disjoint, and reversing the roles proves that the targets are also disjoint. Each target must meet every other source, so there are at most three. With three, each target takes one label from each of the other two sources. The three disjoint targets therefore partition the same six labels as the sources. Summing all three equations gives $3D=0$. Then $6(w-z)=0$, and the only possible center step is of order six. There is at most one such unordered center pair.

For $t\ge2$ define

$$
 a=6\binom{n-4}{t-2},\qquad
 b=\max_{3\le r\le t}\binom{2r}{r}\binom{n-2r}{t-r},\qquad
 H_j=b+\left\lfloor\frac{j\max(a-b,0)}6\right\rfloor .
$$

Use zero for an empty maximum or a binomial coefficient outside its range. For $t<2$ put $H_j=0$. When $h_2\le j$, the permutation-weight bound gives $|S_z\cap S_w|\le H_j$: size two uses weight $h_2/6$ with return $a$ per unit, and the other sizes return at most $b$ per unit. The floor is valid since the intersection size is integral.

## Counting residues in complementary layers

Let $I=n\binom nt$ and $J=(\binom n2-1)H_2+H_3$. For each residue let $m$ be the number of sets $S_z$ containing it. Then $\sum m=I$ and $\sum\binom m2\le J$. For every positive integer $q$,

$$
 \binom{q+1}2\,\mathbf1_{m>0}\ \ge\ q m-\binom m2.
$$

For $m>0$ the difference is $(m-q)(m-q-1)/2\ge0$. Adding the squarefree $k$-sums, we obtain

$$
 |kA|\ \ge\ B(n,k):=\binom nk+
     \max_{1\le q\le n}\left\lceil\frac{qI-J}{\binom{q+1}2}\right\rceil .
$$

An intersection of $kA$ with $\sum A-(n-k)A$ must be a squarefree $k$-sum: the two representing words concatenate to an $n$-term word with the all-ones total. Consequently, for $k=\lfloor n/2\rfloor$,

$$
             N\ \ge\ B(n,k)+B(n,n-k)-\binom nk .
$$

This last formula is valid at every size under the residual hypotheses. Evaluating it certifies the desired modulus bound for every integer $9\le n\le40$. The earlier small cases and the minimal-counterexample reduction complete the theorem in both parities of $N$. The first missed size for this estimate is 41.

| Labels | Lower bound under the residual hypotheses | Required for $11/8$ |
|---:|---:|---:|
| 9 | 617 | 352 |
| 10 | 1,100 | 704 |
| 20 | 864,740 | 720,896 |
| 38 | 193,349,372,748 | 188,978,561,024 |
| 39 | 380,750,872,537 | 377,957,122,048 |
| 40 | 762,408,102,054 | 755,914,244,096 |
| 41 | 1,501,284,397,616 | 1,511,828,488,192 |

The finite arithmetic has independent Python and Lean implementations. As a direct check on the counting construction, the first nine powers of three are valid modulo 59,050 and 59,051 and have no doubled difference. In each modulus the squarefree and repeated-center sets occupy 429 residues at length four and 797 at length five, with largest pairwise overlaps 1 and 5, respectively. The reduction from the original validity predicate to the counting inequalities is a written proof. [Python evaluation and direct controls](complementary_layers.py) · [Lean arithmetic certificate](ComplementaryLayers.lean)
