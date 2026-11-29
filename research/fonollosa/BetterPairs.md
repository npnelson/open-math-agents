# Choosing the pivot in Fonollosa’s minimum-modulus problem

Let $A$ be a valid set of $n$ residues modulo $N>0$. Validity means that its all-ones multiset is the only size-$n$ multiset on these labels with that sum. For $n\ge3$ the previous proof gives $N\ge(21/16)2^{n-1}$. [Previous proof](README.md#proof) This note studies whether some ordered pair $a,b$, with $4(b-a)\ne0$, always has short-return loss at most one half. The general pair-selection question remains open.

## A three-label pattern selects a good pair

Suppose $a,a+g,a+3g$ are distinct labels. Pivot at $a$, use $g$ as step, and write $c=3g$ for the third normalized label. Let $B,T$ be masks on the $n-2$ labels other than the pivot and the step label. Denote their subset sums by $v(B),v(T)$. A first return satisfies $v(T)=v(B)+\ell g$, and its length at the other pivot is $h=\ell+|B|-|T|$. Both lengths are at least two. The loss is the sum of $(6-\ell-h)_+$ over the masks, divided by $s=2^{n-2}$.

If $\ell=2$ and $h\le3$, then $v(B)+c=v(T)+g$ and $|B|\le|T|+1$. The right side is squarefree. The multiset on the left omits the step label and uses at most one more label than the right side. This contradicts anchored uniqueness. If $\ell=3,h=2$, anchored uniqueness applied to $v(B)+c=v(T)$ forces $c\notin B$ and $T=B\cup\{c\}$. Conversely every mask omitting $c$ returns at step three. A step-one hit violates subset-sum injectivity, and a step-two hit would be adjacent to the known step-three hit, which violates the same injectivity. Exactly half of all masks omit $c$. **The loss for this pair is exactly $1/2$.** The step is admissible. Orders one, two, and three violate distinctness. Order four would give the invalid three-term progression $-g,0,g$ after translation. [Lean proof of the short returns](TriplePacking.lean)

The direct packing argument gives more. Pivoting at the middle label $a+g$ turns the other two marked labels into $-g,2g$. Write $D$ for the subset sums of the $n-3$ exterior labels. The four offsets $-1,0,1,2$ come from the marked labels' subset sums, so exterior sums cannot differ by $g,2g,3g$. Suppose $v(T)-v(B)=kg$ for $k=4$ or $5$, and put $e=k-4$. Use the two representations

$$
kg=2(2g)-e(-g),\qquad -kg=(2+e)(-g)-(2g).
$$

The first gives a forbidden multiset replacement when $|B|+2\le |T|+e+1$. The second gives one when $|T|+2+e\le|B|+2$. One inequality holds for every pair of integer sizes. Thus $D,D+g,\ldots,D+5g$ are disjoint, and

$$
N\ge6\,2^{n-3}=\tfrac32\,2^{n-1}.
$$

Soto's earlier argument pivoted at the end of the same triple and packed five translates. Six is sharp already for $A=\{0,1,3\}$ modulo 6. [Soto’s five-translate proof](https://github.com/JaviSoto/open-math-agents/blob/140fb3765725b20a8bb4975bc781e65557beb347/cyclic-surplus-twenty-nine.md) · [Lean proof of six-translate separation and the modulus bound](TriplePacking.lean)

## One binary path of any length

Suppose that $A$ contains the $L\ge 3$ distinct labels $u+2^j d$, $0\le j<L$. Put $W=2^L$, $H=2^{\lfloor\log_2 L\rfloor}$, and $M=W-H$. Then

$$
\boxed{\quad N\ge M\,2^{n-L}.\quad}
$$

For $L=3,4,5,6,7$ the numbers of disjoint translates are $6,12,28,60,124$. At $n=L$ the constant $M$ is attained by Fonollosa’s construction. Soto proves the full conjectured bound on a different range, where a path is logarithmically long in the total number of labels. The bound above also applies to a fixed path and arbitrarily many exterior labels. [Fonollosa’s paper](https://arxiv.org/abs/2607.08366) · [Soto’s long-path theorem](https://github.com/JaviSoto/open-math-agents/blob/140fb3765725b20a8bb4975bc781e65557beb347/logarithmic-doubling-path.md)

**Proof.** Translate all labels by $-u$, which preserves validity, so the path coins are $2^j d$. For an exterior mask $S$, use the start $v(S)=\sum_{x\in S}(x-Hd)$. These starts are distinct by anchored subset-sum injectivity with pivot $Hd$. Suppose $v(T)=v(S)+kd$ with $1\le k<M$. Write $\delta=|T|-|S|$ and $s=W-1$. A representation of $s+k+H\delta$ by exactly $L+\delta$ path coins replaces the full path together with $T$ by those coins together with $S$, at the same group sum and length. The reversed replacement uses weight $s-k-H\delta$ and length $L-\delta$. Either contradicts validity by extending the squarefree side to all of $A$. If the exterior masks agree, the new path word differs from the original in ordinary integer weight by $k>0$.

Any integer $v$ between zero and $2W-2$ can be written with at most $L+1$ coins. Below $W$ use its binary expansion. At or above $W$ use two top coins plus the binary expansion of $v-W\le W-2$, which omits at least one bit. Splitting a coin into two halves increases the length by one, so any length between this representation's length and $v$ is attainable.

* If $\delta\ge1$, the weight $s+k+H$ lies between $L+1$ and $2W-2$. Use exactly $L+1$ coins and append $\delta-1$ copies of $H$.
* If $\delta\le-1$, the weight $s-k+H$ lies between $2H\ge L+1$ and $2W-2$. Use exactly $L+1$ coins and append $-\delta-1$ copies of $H$ in the reverse direction.
* If $\delta=0$, write $r=s-k\ge H$. When $r\ge L$, split its binary representation to length $L$ for the reverse replacement. Otherwise $H<r+1\le L<2H$, so $r+1$ has at least two set bits. Also $r+1\le L<W/2$. The forward weight $s+k=2W-1-(r+1)$ uses three top coins and the $L-1$ low bits complementary to $r+1$. At most $L$ coins are needed and splitting reaches exactly $L$.

This excludes every positive displacement below $M$, even a return to the same start. The $M$ translates of the $2^{n-L}$ exterior starts are disjoint. [Formal statement and proof](PathPacking.lean)

## Sharpness of the one-half threshold

Take $A=\{1,2,4,\ldots,2^{n-1}\}$ modulo $2^n-1$, for $n\ge3$. This is a known valid family. Indeed, cyclically carry any two equal powers to the next power. This preserves the group sum and decreases the number of summands. The only nonempty subset of distinct powers with sum zero consists of all $n$ powers. A zero-sum word starting with $n$ terms therefore cannot perform a single carry. [Soto’s classification](https://github.com/JaviSoto/open-math-agents/blob/140fb3765725b20a8bb4975bc781e65557beb347/affine-doubling-classification.md)

Consecutive powers in doubling order give a pair of loss one half by the three-label result. Reversing a pair preserves loss. To see reversal directly, the old return from $B$ to $T$ at $\ell$ becomes a hit from $T$ to $B$ at $h$ at the reversed pivot. For a short return $\ell,h\in\{2,3\}$, and this hit is first since valid masks have no adjacent sums. This bijects short returns in the two orientations and interchanges $\ell,h$. For nonadjacent powers $a,b$, the labels $2a,2b$ are distinct exterior labels. Every mask containing $2a$ and omitting $2b$ can swap the former for the latter. This produces a first return $(2,2)$ for one quarter of the masks, contributing loss at least one half. **The best loss is exactly one half for arbitrarily large sets.**

In fact for $n\ge5$ **only adjacent powers attain one half**. For a nonadjacent pair put $x=2a,y=2b$. If the two endpoints are at least three doubling steps apart in both directions, the six labels $a,b,x,y,4a,4b$ are distinct. A mask containing $y,4a$ and omitting $x,4b$ can replace the former two by the latter two. The step difference is $2(b-a)$ and the cardinality stays constant. This adds another $2/16$ to the loss on masks disjoint from the first family. At distance two, orient the pair so $b=4a$ and take $e=4b$. The labels $a,b,x,y,e$ are distinct. A mask containing $y$ but neither $x$ nor $e$ can replace $y$ by $x,e$. In coordinates relative to $a$ the sum increases by $3(b-a)$ and the cardinality by one. Its first return is $(3,2)$, contributing another $1/8$. Thus every nonadjacent pair loses at least $5/8$. A uniformly random ordered pair succeeds with probability exactly $2/(n-1)$, which tends to zero.

## Five labels over every modulus

Consider a bad admissible pair, of loss strictly above one half. Normalize it to $0,g$. A heavy return has $(\ell,h)=(2,2)$; it exchanges two disjoint supports of equal size whose sums differ by $2g$. Without a heavy return the [separated-face bound](README.md#proof) gives loss at most one half. For $n\le4$ there are at most two exterior labels, and a heavy return can only exchange singletons. Its reverse would require $4g=0$. No additional short face can cross it with this few labels. This bounds the loss by one half. An admissible pair exists for $n\ge3$, since three distinct labels in a coset of the four-torsion subgroup of a cyclic group would contain a three-term progression.

For $n=5$ the exterior has three labels. A heavy return must again exchange singletons $x,y=x+2g$. Those masks occupy one quarter of the cube and contribute exactly one half to the loss. Any additional short face must require $y$ present and $x$ absent by the two crossing conditions in the earlier proof. An additional heavy face is impossible because at most one exterior coordinate is left and the exact reverse would give $4g=0$. Write $e$ for the remaining label. A return of type $(2,3)$ needs $2g+y+e=x$, hence $e=-4g$. A return of type $(3,2)$ needs $3g+y=x+e$, hence $e=5g$. In the first case reverse the pivot pair. Every bad pair can therefore be oriented so that

$$
A=\{0,g,5g,x,x+2g\}.
$$

Assume every admissible pair is bad and choose $g$ of maximal difference order $q$. If $q>36$, the pair $0,5g$ is admissible. The preceding classification in either orientation requires one of its three remaining labels to be $-20g$ or $25g$, and the other two to differ by $\pm10g$. The exceptional label cannot be $g$, since then $q$ divides 21 or 24. Its partner at distance $2g$ is therefore one of $-22g,-18g,23g,27g$. Its difference from $g$ is one of $-23g,-19g,22g,26g$. Equality with $\pm10g$ would force $q$ to divide a nonzero integer of absolute value at most 36. Thus $q\le36$.

The order $t$ of $x$ is also at most 36 by maximality. Inside the cyclic subgroup generated by $g,x$, the modulus is $m=\operatorname{lcm}(q,t)$. Validity and return times are identical inside that subgroup. A cyclic automorphism takes $g$ to $m/q$. Each possible $x$ of order $t$ is then $j m/t$ with $0\le j<t$ and $\gcd(j,t)=1$. This gives a finite exhaustion for **all original moduli**, including sets with no unit difference. The independent multiset oracle finds 9,384 valid parameter choices among 12,485 with five distinct labels. Each has a pair of loss at most $4/8$. These are parameter counts and can include equivalent configurations.

The pilot independently reproduced all 706 affine orbits, 10,718 ordered pair scores, and 21 tight configurations. All 21 contain the three-label pattern. A valid stress case without that pattern is $\{0,4,20,39,47\}$ modulo 48. The pair $(0,4)$ loses $5/8$, and the pair $(0,39)$ loses zero. The finite counts, the five-label exhaustion, this stress case and the binary cycle examples through size 12 can be replayed with `python -B research/fonollosa/check_pivots.py`. The files use integer arithmetic throughout. [Search and assertions](check_pivots.py)

## What a counterexample would have to contain

For each admissible pair $a,b$ in a counterexample there must be **disjoint exterior sets** $U,V$ with $1\le |U|=|V|\le4$ and

$$
2(b-a)=\sum_{v\in V}v-\sum_{u\in U}u .
$$

Indeed, use the projected faces of short returns in the [weighted return proof](README.md#proof). A face fixing $i$ positive and $j$ negative coordinates has density $2^{-m}$, $m=i+j$. Each face is proper, the two supports are disjoint, and distinct faces cross in both directions. Bollobás’s set-pairs inequality bounds the sum of $1/\binom mi$ by one. Any singly charged face costs at most half this weight because $\binom mi\le2^{m-1}$ for $m\ge1$. A doubly charged face comes from equal, nonempty support sizes $i=j$. If $i\ge5$, its doubled density also costs less than half the weight because the central binomial probability decreases with $i$ and $2\binom{10}{5}/2^{10}<1/2$. Thus loss above one half requires a doubly charged face with at most four coordinates on each side. Cancelling common elements gives the displayed identity. Equal sizes cancel the pivot's translation. [Soto’s formal set-pairs inequality](https://github.com/JaviSoto/open-math-agents/blob/140fb3765725b20a8bb4975bc781e65557beb347/CyclicPairs.lean)

Any counterexample must avoid every triple $a,a+g,a+3g$ and satisfy the bounded-size relation for **every** admissible pair. The subsequent classifications exclude six, seven and eight labels, so a counterexample needs at least nine. [Six-label results](SixLabels.md) · [Seven-label results](SevenLabels.md) · [Eight-label results](EightLabels.md)
