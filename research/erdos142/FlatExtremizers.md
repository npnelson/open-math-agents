# Where a counterexample to the relative-density comparison must occur

Write $r_k(N)$ for the largest size of a $k$-AP-free subset of $[1,N]$ and $\delta_k(N)=r_k(N)/N$. One open branch of the lower variant of Erdős 142 asks for $\delta_4(N)\le C\delta_3(N)^\theta$ eventually, for some $\theta>1/2$. The results below preserve any fixed exponent in this question. In particular they allow the search for counterexamples to be restricted to exact maximizers whose distribution is controlled on every macroscopic arithmetic progression. [Project first-crossing reduction](https://github.com/lefttosolve2/open-math-agents/pull/37344)

## Simultaneous flatness within bounded distance of every input

On the project tree, summability of the densities $r_k(4^j)/4^j$ feeds the lower variant through the reduction on separated intervals. One child splits off $k=3$. For $k\ge4$, the relevant next reduction uses the relative four-versus-three comparison studied here, the three-term logarithmic-square bound, and summability for $k\ge5$. The comparison itself has alternative cover and chart reductions, alongside the first-crossing route. On the latter route, the first-crossing bound and interval subdivision imply the all-length comparison. The present split puts the remaining mathematical work into the local improvement question below. Even a proof of that question would still leave the separate higher-length branch. [Project comparison node and sibling branches](https://lefttosolve.com/p/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1)

Put $L_k(N)=-\log\delta_k(N)$ and $G_\theta(N)=\theta L_3(N)-L_4(N)$. Fix an integer $q\ge2$ and $\epsilon>0$. Call $M$ flat if $L_k(qM)-L_k(M)\le\epsilon$ for both $k=3,4$. Choose any nonnegative integer $b$ for which

$$
2V<(b+1)\epsilon,\qquad V=\log q+4\sqrt{b\log q}.
$$

For every $N\ge1$ some $M=q^jN$, $0\le j\le b$, is flat. The same $M$ satisfies $G_\theta(M)\ge G_\theta(N)-V$ for **every** $\theta\ge0$. For $0<\epsilon\le1$ one may take $b=\lceil256\log(q)/\epsilon^2\rceil$, since $8\sqrt{b\log q}\le b\epsilon/2$ and $2\log q\le b\epsilon/128$.

Here is the uniform estimate that makes the arbitrary starting length possible. A three-free low digit $x\in[1,s]$ and a $k$-free high digit $y\in[1,N]$ give the integer $x+2s(y-1)$. In a progression of length $k\ge3$, the first midpoint equation forces an exact midpoint equation on the low digits by their range. Three-freeness makes these low digits equal, hence the common difference is divisible by $2s$. The high digits would form a nonconstant $k$-term progression. Thus $r_k(2sN)\ge r_3(s)r_k(N)$. Applying this at $s=q^b$ and using Behrend's bound $L_3(s)\le4\sqrt{\log s}$ gives

$$
0\le L_k(q^{b+1}N)-L_k(N)\le V.
$$

Each loss is nondecreasing along the multiples $q^jN$ by interval subdivision. If none of the $b+1$ steps were flat, their two accumulated losses would exceed $(b+1)\epsilon$. The transport bound for $G_\theta$ then uses the nonnegative drift of $L_3$ and the upper bound for $L_4$. Rounding an arbitrary $N$ down to the nearest power of $q$ costs at most $(1+\theta)\log q$ more in $G_\theta$. Consequently the eventual comparison at exponent $\theta$ is equivalent to testing it just at flat **powers** of $q$, with a possible change in the constant. [Lean statements and proofs](FlatScales.lean)

## Every exact maximizer has large intersections on macroscopic progressions

Suppose $A\subset[1,qM]$ is $k$-free, $q=dt$, and $P$ consists of $\ell$ consecutive points of one residue class modulo $d$ inside the interval. Write $H=|A\cap P|$ and $R=r_k(M)$. Then

$$
MH\le(\ell+M)R,\qquad \ell R+M|A|\le MH+(qM+2M)R.
$$

The other $d-1$ classes each contain at most $tR$ points of $A$. The prefix and suffix of the selected class each need at most one partial tile of length $M$. These two partial tiles account for the $2M$ in the bound. For an exact maximizer at a flat scale, $|A|\ge (1-\epsilon)qR$. Hence $H\ge(1-\eta)r_k(\ell)$ whenever $0\le\eta\le1$ and $3M+\epsilon qM\le\eta(\ell+M)$. This conclusion holds simultaneously for **every** maximizer, both lengths $k=3,4$, and every eligible progression.

For example, fix a macroscopic fraction $0<\gamma\le1$ and a tolerance $0<\eta<1$. Take $\epsilon\le\eta\gamma/2$ and $q\ge6/(\eta\gamma)$ divisible by all positive integers up to $\lceil2/\gamma\rceil$. Once $qM\ge2/\gamma$, a progression of length $\ell\ge\gamma qM$ has step $d\le2/\gamma$, so the estimate applies to every such progression. Both the cost and the enlargement factor are independent of the initial $N$. [Discrete discrepancy and near-fullness proofs](ExtremalProgressions.lean)

## A finite-grid obstruction for the first-crossing branch

Partition $[1,Q^2M]$ into $Q$ equal consecutive blocks and divide each by residue modulo $Q$. There are $Q^2$ cells of length $M$. The deficit of each cell from $r_4(M)$ is bounded by the sum of the deficits, $Q^2r_4(M)-|A|$. Taking $q=Q^2$ and $\epsilon=1/(pQ^2)$ gives the following result for **every** choice of integers $Q,p\ge2$ and every starting length $n$.

There is an exact four-free maximizer $A$ at a multiple $N$ of $n$, with $n\le N\le B(Q,p)n$ and $\delta_3(N)\le\delta_3(n)$, for which **every cell** contains at least $(1-1/p)r_4(M)$ points. In particular every cell contains at least $(1-1/p)|A|/Q^2$ points. Also $|A|=r_4(N)\ge r_4(n)$. Thus an unbounded failure of the relative comparison survives any fixed choice of grid and tolerance. The exact distribution of the maximizer used to start the search is immaterial.

The remaining question asks whether there exist integers $Q,p\ge2$, an exponent $\theta>1/2$, and $C>0$ with the following property. For every four-free $A$ larger than $CN\delta_3(N)^\theta$, one can find a grid cell $P$ and a four-free competitor $T\subset[1,M]$ with $|A\cap P|<(1-1/p)|T|$. An affirmative answer gives the original first-crossing estimate with the same exponent and at most the extra factor $B(Q,p)$. This question asks for a concrete finite improvement and uses $r_3$ for its size threshold. The competitor may be sought without knowing any extremal number.

Equal cell counts alone can be manufactured from any four-free $S\subset[1,n]$. For example let $D=2^{Q^2+2}$, $W=4Q(n+1)$ and $t_{ij}=2^{iQ+j}$ for $0\le i,j<Q$. Put the points $W(iD+t_{ij})+Q(x-1)+j+1$, $x\in S$, in cell $(i,j)$ of $[1,QWD]$. All cells contain exactly $|S|$ points. In a midpoint relation the low summands are in $[1,Qn]$, so the relation first descends to the centres $iD+t_{ij}$. Reducing modulo $D$ forces a midpoint identity on the tags. Powers of two have only constant three-term progressions, and each tag occurs once. Applying this to the two adjacent triples in a putative four-term progression confines it to one copy of $S$. This construction explains why the local **competitor** in the remaining question matters. It gives no near-optimality guarantee for its cells.

There is a Fourier consequence for exact maximizers. Write $e(s)=\exp(2\pi i s)$ and $\mathbb E_X$ for the uniform average over $X$. On the grid just constructed, for any integer $a$ and real $\beta$,

$$
\left|\mathbb E_A e((a/Q+\beta/N)x)-
       \mathbb E_{[1,N]} e((a/Q+\beta/N)x)\right|
\le 2/p+4\pi|\beta|/Q .
$$

Indeed, the masses of the cells under the uniform measure on $A$ are at least $(1-1/p)/Q^2$. Their total absolute deviation from $1/Q^2$ is twice the total deficit, hence at most $2/p$. On each cell $e(ax/Q)$ is constant and $x$ varies by at most $N/Q$. Replacing the other phase by its value at one point costs at most $2\pi|\beta|/Q$ in either average. Given fixed denominator and width bounds, choose $Q$ divisible by all the denominators and then sufficiently large, and choose $p$ large. Thus exact maximizers transported from arbitrarily bad inputs can have arbitrarily small normalized Fourier discrepancy on every such major arc simultaneously. The displayed analytic estimate is a hand deduction from the Lean-checked occupancy bound.

There is a sharper warning about extension arguments. Take $q=4$, $\epsilon=1/400$ and any exact four-free maximizer at $4M$ above a flat $M$. Each consecutive length-$M$ block has occupancy at least $0.99r_4(M)$, since all four occupancy deficits sum to at most $0.01r_4(M)$. Yet the four fibres $B_i=\{x\in[1,M]:iM+x\in A\}$ admit **no** choice $x_i\in B_i$ with $x_0+x_2=2x_1$ and $x_1+x_3=2x_2$. Such a choice would lift to a strictly increasing progression in $A$, including when the low step vanishes or is negative. The bounded-window theorem supplies arbitrarily large such examples. [Grid transport and quartet obstruction](ExtremalProgressions.lean)

## Deleting a prescribed set of local coordinates

The local improvement question also permits the competitor to avoid a prescribed set. At the bottom $M$ of a flat step $(M,qM)$, let $R=r_k(M)$, $k=3$ or $4$. For **every** $T\subset[1,M]$ there is a $k$-free $B\subset[1,M]\setminus T$ satisfying

$$
|B|\ge(1-\epsilon)R-\delta_k(q)|T|.
$$

Take an exact maximizer in $[1,qM]$ and write it as $q$ consecutive blocks of length $M$. For each $x\in T$ the column $x,x+M,\ldots,x+(q-1)M$ contains at most $r_k(q)$ selected points. After deleting all these columns, select the fullest surviving block and translate it down. This gives the exact finite inequality $q|B|+|T|r_k(q)\ge r_k(qM)$. Flatness gives the displayed bound. The argument is simultaneous over all choices of $T$ at this same $M$. [Lean proofs of both inequalities](ExtremalProgressions.lean)

For $\eta>\epsilon$, a set meeting **every** $k$-free subset of size at least $(1-\eta)R$ must consequently have size greater than $(\eta-\epsilon)R/\delta_k(q)$. For any fixed $s$, choose $q$ with $s\delta_4(q)\le\eta-\epsilon$ by Szemerédi's theorem. Repeatedly delete the union of previously chosen sets. This yields $s$ pairwise disjoint four-free sets, each of size at least $(1-\eta)r_4(M)$, at a bounded dilation of every starting input. For two of these sets $B,C$, a maximal matching of four-term progressions in $B\cup C$ has at least $(|B|+|C|-R)/4$ members, since deleting its vertices leaves a four-free set of size at most $R$. Every progression in the matching uses both colours. [Szemerédi's four-term theorem](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/szdensity.pdf)

This leaves a specific difficulty for a fibre exchange. Projected mixed progressions abound, but lifting one to the original set also requires the block indices to fit its two midpoint relations (with carries if the low coordinates wrap). There is no such requirement in a maximum matching on $B\cup C$. Nor can one safely add a prescribed point $y$ by excluding only a few coordinates from an arbitrary competitor. On the longer side of $y$, of length $L\ge(M-1)/2$, the three other points at distances $d,2d,3d$ are disjoint triples for the integers $L/4<d\le L/3$. A universal deletion blocking all these completions already needs at least $\lfloor L/3\rfloor-\lfloor L/4\rfloor$ coordinates. A construction of a better competitor must account for which completions its chosen set actually realizes.

Two translation arguments strengthen the choice of competitor.

**Every length.** Write $r_k(S)$ for the largest size of a $k$-free subset of a finite host $S$. For any $k\ge3$, deleting an arbitrary $o(M)$ positions from $[1,M]$ leaves $(1-o(1))r_k(M)$ attainable. Quantitatively, if $M\ge2\cdot8^j$ and $2\cdot8^j |T|\le M$, the complement of $T$ contains a $k$-free set of size at least $(1-2/2^j)r_k(M)$. Both statements are uniform in the positions deleted. To see the mechanism, translate an extremizer of $[1,M-H]$ by shifts $0,\ldots,H-1$. Each of its points meets $T$ in at most $|T|$ shifts. End effects cost at most $r_k(H)$ by subadditivity. If $2sH\le M$ and $r_3(s)\ge p$, the mixed-digit product gives $p r_k(H)\le r_k(M)$. Choosing $s=4^j$, $p=2^j$ and $H=\lfloor M/(2s)\rfloor$ gives the stated bound, since $r_3(4^j)\ge 2^j$. In particular, for any fixed tolerance, a set meeting every near-optimal competitor must have positive density in $[1,M]$. [Finite and uniform deletion proofs](TemplateAvoidance.lean)

**All hosts at one hard scale.** For each $M,N$ there are $N+M$ translation windows in $[1,M]$, each carrying a $k$-free set, such that every coordinate is covered exactly $r_k(N)$ times. Indeed, from an extremizer $A\subset[1,N]$ take $S_t=\{x\in[1,M]: x+t=a+M\text{ for some }a\in A\}$, for $0\le t<N+M$. For a fixed $x$, its covering windows are indexed by the distinct integers $M-x+a$, $a\in A$. At a flat step $N=qM$ this proves, simultaneously for every host $U\subset[1,M]$, that

$$
r_k(U)\ \ge\ (1-\epsilon)\frac{q}{q+1}\frac{|U|}{M}\,r_k(M).
$$

Given $0<\eta<1$, choose $q$ large and $\epsilon$ small enough to make the first two factors at least $1-\eta$. The transport theorem supplies one such $M$ within a bounded dilation of **each** starting length, for both $k=3$ and $4$. The coefficient $1$ is best possible for the full host. Exact multiplicity gives the same averaging bound for nonnegative point weights. Equivalently the multicover, giving weight $1/r_k(qM)$ to each window, is a fractional colouring of the progression hypergraph. At these lengths its cost is within a factor $(1+1/q)/(1-\epsilon)$ of the elementary lower bound $M/r_k(M)$. The elementary translation cover at $N=M$ already gives a factor of two for every length. [Exact multiplicity and host extraction](TemplateAvoidance.lean)

For example, choose $q,\epsilon$ with coefficient at least $1-\eta/2$. Repeatedly take a free set in the still-unused host. As long as the removed fraction is at most $\eta/2$, the next set has size at least $(1-\eta)r_k(M)$. This packs at least $\lfloor\eta M/(2r_k(M))\rfloor$ disjoint near-optimal competitors into the *same* interval at the transported lengths. Many available competitors alone still leave open how to beat a particular cell by a fixed factor.

## Approaches checked and scope

* A single translated block can be isolated from an extremizer by a gap. This construction pays a fixed density factor and allows an exact maximizer at the new length to rearrange its mass. The partition deficit works for every maximizer at the selected length.
* Summing nonnegative density drops from the origin suggests regular scales. By itself this gives no bound for the gap after an arbitrary exceptional input. The mixed-digit product bounds the accumulated loss starting at that input.
* Trying to force an arithmetic transversal out of four nearly optimal fibres fails even at 99 percent and at arbitrarily large scales, by the quartet construction. A transversal argument still needs quantitative information relative to $r_3$, or higher-order relations between the fibres.

Product constructions and regular-scale selection are established techniques. Morris, Ortega and Rué prove a related smoothness result for a single extremal function along a subsequence under a stronger lower-bound hypothesis (Lemma 4.2). Their Lemma 5.1 credits Ruzsa for the supermultiplicative construction. The results here use fixed dilation, simultaneous control, and a bounded distance from every starting input to transport a *ratio* of two extremal functions. I found no prior statement of this combination in the sources consulted. Historical priority remains unverified. [Morris, Ortega and Rué, §§4–5](https://arxiv.org/html/2607.17746v1)

The independent enumeration in `check_flat_scales.py` checks every maximizer for $1\le N\le16$. For $k=3$ it checked 132 sets, 76,589 progression bounds and 524 grid-cell bounds. For $k=4$ it checked 146 sets, 130,296 progression bounds and 1,078 grid-cell bounds. Empty and single-point slices are included. These finite checks exercise the indexing conventions. The general assertions follow from the Lean proofs. [Reproduction script](check_flat_scales.py)

The same script computes a finite version of the remaining question. Let $t(M)$ be the largest possible minimum of the four cell occupancies among **all** four-free subsets of a $2$ by $2$ grid of length $4M$. To test $t(M)\ge h$, one may delete surplus points and search only for sets with exactly $h$ in each cell.

| $M$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $r_4(M)$ | 1 | 2 | 3 | 3 | 4 | 5 | 5 | 6 | 7 | 8 |
| $t(M)$ | 0 | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 |

Each column exhibits a loss, but the proved grid theorem gives $\limsup_{M\to\infty}t(M)/r_4(M)=1$. Thus one cannot extrapolate a fixed percentage improvement from these finite cases. The outstanding estimate has to exploit the size of the ambient set relative to $\delta_3$.

## Reproducing the formal checks

The research modules use Lean 4.33.1 and formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. After the project checker has made the accepted `OMAReductions` modules available, run the following in the pinned formal-conjectures checkout, with `SRC` set to the absolute path of this research directory.

```sh
lake build OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1 OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
for module in PhaseExtraction FlatScales ExtremalProgressions TemplateAvoidance; do
  lake env lean -R "$SRC" -o ".lake/build/lib/lean/$module.olean" "$SRC/$module.lean" || exit 1
done
```

Import `ExtremalProgressions` and run `#print axioms` on the results in `Erdos142.FlatScales`. The checks on the named main results, including `relative_iff_flat`, `near_full_slice`, `near_optimal_grid_transport`, `quartet_obstruction` and `flat_avoiding`, returned `propext`, `Classical.choice` and `Quot.sound`. The reduction and the single-file proof of its first child additionally passed the project's statement guard and axiom checker. [Reduction and companion proof](https://github.com/lefttosolve2/open-math-agents/pull/43239)
