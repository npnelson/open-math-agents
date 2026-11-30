# Six labels with differences $g,2g,4g$

Let $A\subseteq\mathbb Z/N\mathbb Z$ be valid. The all-ones multiset on $A$ is the unique multiset of length $n=|A|$ with sum $\sum A$. Suppose $A$ has three disjoint ordered pairs $(a,b),(c,d),(e,f)$ with $b-a=g$, $d-c=2g$, and $f-e=4g$. Then
$$
N\ge 50\,2^{n-6}=\frac{25}{16}\,2^{n-1}.
$$
The hypotheses allow arbitrary starting labels and composite moduli. For $n=10$ they imply $N\ge800$. In a November 25 analysis, rkka02 identified precisely this configuration, with normalized differences $1,2,4$, in several branches of a ten-label exclusion. That work also gives the unconditional $N\ge(11/8)2^{n-1}$ for every $n\ge3$. The argument here rules out the configuration below the displayed threshold at every size. [Earlier ten-label analysis](https://github.com/rkka02/pioneer/blob/1b326f1a9fceb5da5faf6a9bff90b68177a831d4/problems/number-theory/fonollosa-min-modulus/RESEARCH_ANALYSIS.md#L490-L498) · [Earlier unconditional theorem](https://github.com/rkka02/pioneer/blob/1b326f1a9fceb5da5faf6a9bff90b68177a831d4/problems/number-theory/fonollosa-min-modulus/FonollosaMinModulus/ResearchLemmas.lean#L1570-L1574)

For example, their unit-normalized ten-label argument forces a chain at $712\le N\le719$. Substitution of $n=10$ in the theorem above excludes that case without enumerating its completions. At $N=720,721$ their reduction also allows a second configuration, which requires a separate argument. [Ten-label case split](https://github.com/rkka02/pioneer/blob/1b326f1a9fceb5da5faf6a9bff90b68177a831d4/problems/number-theory/fonollosa-min-modulus/RESEARCH_ANALYSIS.md#L492-L498)

## Why each exterior subset contributes 50 residues

Translate $a$ to zero. Define $\phi(x,y,z)=xg+y(c-a)+z(e-a)$ and use the formal core
$$
C=\{(0,0,0),(1,0,0),(0,1,0),(2,1,0),(0,0,1),(4,0,1)\}.
$$
Its six images are distinct by hypothesis, and its sum is $s=(7,2,2)$. For $v\in\mathbb Z^3$, let $c(v)$ be the least number of core vectors summing to $v$, counting repetitions. Set $c(v)=\infty$ when there is no representation. Only the six individual labels need distinct images under $\phi$.

Take a set of offsets $P\subset\mathbb Z^3$ such that for every nonzero difference $t$ of two offsets,
$$
                       c(s+t)+c(s-t)\le13. \tag{1}
$$
For a subset $S$ of the $n-6$ exterior labels write $w(S)$ for its sum in the translated coordinates. The residues $\phi(p)+w(S)$ are distinct as $(p,S)$ runs over all choices.

Indeed, suppose $\phi(p)+w(S)=\phi(q)+w(T)$ and put $t=p-q$ and $\delta=|T|-|S|$. Then $w(T)-w(S)=\phi(t)$. If $t\ne0$, integrality and (1) give $c(s+t)\le6+\delta$ or $c(s-t)\le6-\delta$, since failure of both would give a sum at least 14. Interchange the two sides if necessary to use the first inequality. Replace the six core labels and $T\setminus S$ by a core word of formal sum $s+t$ and the labels of $S\setminus T$. The two sides have the same residue. The proposed replacement is short enough to pad to the required length with copies of the zero core label. If $S\ne T$, at least one exterior multiplicity changes. If $S=T$, the formal core sum changes by $t\ne0$, so some core multiplicity changes even after padding. In either case appending the unused labels contradicts validity.

For $p=q$ the same argument with $t=0$ applies after orienting the masks so $|S|\le|T|$ and taking the original six labels as the core word. Distinct masks would again change an exterior multiplicity. This establishes the injection and gives $N\ge |P|2^{n-6}$.

For 50 offsets take all $(i,j,l)$ in the following inclusive intervals for $i$.

| $j$ | $l=-1$ | $l=0$ | $l=1$ |
|---:|---:|---:|---:|
| 0 | $[-1,1]$ | $[-1,5]$ | $[2,6]$ |
| 1 | $[-1,3]$ | $[-1,6]$ | $[2,6]$ |
| 2 | $[-1,5]$ | $[0,6]$ | $[4,6]$ |

Across the 1,225 unordered pairs, the largest cost sum is 12. The costs can be checked by breadth-first search, or by minimizing $y+z+x-2u-4v$ over $0\le u\le y$, $0\le v\le z$, $2u+4v\le x$ in integers. Indeed any shortest word for $(x,y,z)$ uses $y$ middle coins and $z$ upper coins, of which $u,v$ use the shifted choices. The remaining $x-2u-4v$ coins are unit steps. [Python breadth-first check](exchange_closure.py) · [Lean arithmetic certificates](ExchangeClosure.lean)

## Why 50 is optimal for this offset test

Any offset set satisfying (1) translates into the box $[0,7]\times[0,2]\times[0,2]$ of 72 integer points. For every difference $t$, both $s+t$ and $s-t$ must be representable, hence coordinatewise nonnegative. The coordinate diameters are therefore at most $7,2,2$.

For $d_1=(2,0,-2)$, $d_2=(2,-2,-1)$ and $d_3=(4,2,-2)$, the pairs of costs $(c(s+d),c(s-d))$ are $(7,7),(6,8),(7,7)$ respectively. Each sum is 14, so offsets separated by any of these differences cannot both belong to a set satisfying (1). Pair each starting point in the table with the point obtained by adding the indicated displacement.

| Starting point | Inclusive range of $i$ | Displacement | Pairs |
|---|---|---|---:|
| $(i,0,2)$ | $0,\ldots,3$ | $d_3$ | 4 |
| $(i,0,2)$ | $4,5$ | $d_1$ | 2 |
| $(i,1,2)$ | $0,\ldots,5$ | $d_1$ | 6 |
| $(i,2,2)$ | $0,1$ | $d_1$ | 2 |
| $(i,2,2)$ | $2,\ldots,5$ | $d_2$ | 4 |
| $(i,2,1)$ | $0,\ldots,3$ | $d_2$ | 4 |

All 44 endpoints are distinct points of the box. At least one point per pair must be omitted, leaving at most $72-22=50$. Together the two certificates give the exact maximum for (1) with this formal core and zero pivot. A larger modulus bound could still come from additional exclusions supplied by validity.

## Verification

Run the Python certificate from the repository root.

~~~sh
python -B research/fonollosa/exchange_closure.py
~~~

The script checks the 50 offsets, all 1,225 cost sums, the three forbidden displacements, and the 22 disjoint pairs. The Lean declarations `fifty_offsets` and `packing_ceiling_certificate` check the finite data independently, using the explicit coin formula. Lean 4.33.1 reports that both declarations are axiom-free. The reduction from validity to the injection and the box argument are the written proofs above. [Full pinned Lean reproduction](README.md#reproduction)
