# Matchings in the three base-five grids

Let $M_n$ be the maximum number of vertex-disjoint integer progressions from the first grid through the second to the third in the [base-five construction](CrossingGrids.md#a-base-five-obstruction-to-linear-certificates). Each grid has $3^{n+1}$ points. For all $n$,

$$
 M_n\ge \frac{43}{405}\left(\frac{55696}{18706}\right)^n .
$$

The base is $2.97744039\ldots$. The limit $\lambda=\lim M_n^{1/n}$ exists. The remaining alternatives are $\lambda<3$ and $M_n\ge 3^n/6$ at every rank. They can be distinguished by the existence of a coupling of three specified Cantor distributions. This model measures disjoint crossings with unrestricted common difference. The extraction route to the four-versus-three density estimate needs control of resonant differences in an unknown extremizer. [Model and gap theorem](CrossingGrids.md#many-disjoint-crossings-and-a-gap-in-the-possible-growth-rates) · [Merged extremizer transport proof](https://github.com/lefttosolve2/open-math-agents/pull/46948)

Two explicit endpoint constructions rule out every finite separating witness whose symmetrized endpoint cost is monotone in distance from the centre, even after independently changing the signs of any coordinates. The middle-word cost can be arbitrary. [Endpoint comparison](#a-separating-endpoint-cost-must-change-direction)

## A collision bound at every rank

Read the $n$ low digits starting at carry zero. At carry zero the six rows, in uncentred endpoint–middle–endpoint order, are $002,101,200,021,120,212$. At carry one complement all three digits. Only the fourth and fifth rows switch the carry. Give the rows respective integer weights $23,37,23,42,42,69$ at either state. Give a path the product of its row weights. Its total mass over all paths is $236^n$.

Take two paths. For a fixed role, retain only pairs emitting the same digit at every position. For either endpoint, the matrix of one-step pair weights, indexed by equal or unequal incoming and outgoing carries, is

$$ K=\begin{pmatrix}13890&5040\\10836&7365\end{pmatrix},
\qquad K\binom{45}{43}\le18706\binom{45}{43}. $$

For the middle role, the three action masses are $83,84,69$. Equal incoming carries have total collision weight $83^2+84^2+69^2=18706$. Unequal carries give at most this sum by Cauchy–Schwarz. It follows by induction that, for each role $r$, the squared word masses satisfy $43\sum_x d_r(x)^2\le45\cdot18706^n$.

If $S$ is any maximal matching of the low paths, its at most $3|S|$ role-labelled words meet every path. Their combined mass is at least $236^n$. Cauchy–Schwarz over those words proves the displayed bound. Completing each path with a top digit gives an integer progression. The embedding is injective on all $3|S|$ vertices. [Lean collision bound and integer theorem](RadixCollision.lean)

## Growth rate and finite approximations

Write $m_n$ for the maximum matching of the low words starting at zero, with unrestricted final carry. Concatenate each selected length-$n$ path with every path of a length-$k$ matching. The terminal carry of the prefix chooses whether all three suffix words are complemented. Two equal outputs in one role first give equal prefixes, hence the same carry, and then equal suffixes. Thus $m_{n+k}\ge m_nm_k$.

Every low matching completes to a full matching. Conversely, the three sets of low words of a maximal low matching meet every full progression after its top digit is removed. In any fixed role, each such low word admits at most three full words. Hence $m_n\le M_n\le9m_n$. Fekete's lemma applied to $\log m_n$ gives existence of $\log\lambda$, and $\lambda=\sup_{n\ge1}m_n^{1/n}$. The comparison includes every admissible top digit. [Lean comparison and convergence](RadixCapacity.lean)

There is also an upper approximation with an explicit error. For a positive integer $r$, let $E_r$ consist of all length-$r$ paths with either incoming carry. If $p$ is a probability distribution on $E_r$, write $p_j$ for its distribution on the role-$j$ word. Define

$$ h_r=\max_p\min_{j=0,1,2} H(p_j),\qquad H(q)=-\sum_x q(x)\log q(x). $$

Then

$$ \frac{h_r}{r+1}\ \le\ \log\lambda\ \le\ \frac{h_r}{r}. $$

For the upper bound, choose a full matched triple uniformly at rank $n$ and divide its low digits into $k=\lfloor n/r\rfloor$ disjoint windows. Each role word has entropy $\log M_n$. The unused digits including the top one account for at most $r\log 3$. By entropy subadditivity the sum of the $k$ block entropies in *each* role is at least $\log M_n-r\log 3$. Average the $k$ path laws. Concavity gives one law on $E_r$ for which all three entropies exceed or equal $(\log M_n-r\log3)/k$. Let $n$ tend to infinity. [Lean window recovery](RadixPathRecovery.lean)

For the lower bound use a rational $p$ and take $k$ a multiple of its denominator. Uniformly permute $kp(a)$ copies of each block $a$. The resulting block sequence in role $j$ is uniform on its whole type class by permutation invariance. This class has size $D_j=k!/\prod_x(kp_j(x))!$. Prescribe one connecting digit before each block to reach its required incoming carry, starting at zero. Every transition between two carry states is possible. Reading the displayed $r$ digits out of each group of $r+1$ recovers the role's original sequence, so any single full role word has probability at most $1/D_j$. The vertices of a maximal matching cover total mass one, giving a matching of size at least $\min_j D_j/3$. Stirling's formula, then density of rational laws, gives the claimed lower bound. The bracket width is at most $\log 3/(r+1)$. The optimization uses only the enumerated automaton and continuous entropy on a finite simplex. Rational grids and continuity give certified approximations in principle. These entropy inequalities are paper proofs. Related tensor-power work treats induced matchings and uses marginal entropies. [Duy-Hoang Ta, *Asymptotic properties of hypergraphs and channels*](https://inspirehep.net/files/a8988d1bc8c928bcb9cdb52054155c49)

## Exactly what a uniform construction must supply

The following statements are equivalent.

1. $\lambda=3$.
2. At every $r$, some probability distribution on $E_r$ has exactly uniform marginals on each of the three sets of ternary words.
3. Let $\mu$ be the law of $Y=\sum_{i\ge1}D_i5^{-i}$ for independent uniform $D_i\in\{-1,0,1\}$. There exist $X,Y,Z$, each with law $\mu$, such that

   $$ (X+Z)/2=Y-\tfrac14\operatorname{sgn}Y\quad\text{almost surely}. $$

For $1\Rightarrow2$, the upper entropy bound gives $h_r=r\log 3$. A maximizer exists by compactness, and attaining the maximum entropy of a finite alphabet forces uniformity in every role. Conversely, from a fixed-incoming maximal matching of size $m_r$ take its role words and their complements. Together they meet every path with either incoming carry. Under a uniform-marginal distribution these at most $6m_r$ vertices have total marginal mass at most $6m_r/3^r$. The cover has mass at least one. All constraints are rational, so any feasible finite instance has a rational solution. [Lean finite packing implication](RadixUniform.lean)

For $2\Rightarrow3$, read a uniform-marginal block backwards, with its most significant digit first, and divide the centred integer represented by each role by $5^r$. The values lie in $[-1/4,1/4]$. The integer carry identity gives

$$ X_r+Z_r-2Y_r=\tfrac12-e_r+(e_0-\tfrac12)5^{-r}. $$

Take a weakly convergent subsequence of joint laws on the compact cube. Each marginal converges to $\mu$, and the limiting difference belongs to $\{-1/2,1/2\}$. The bounds on $X+Z$ determine which sign occurs whenever $Y\ne0$. The event $Y=0$ has probability zero.

Conversely take the first $r$ digits in each of the three series under the coupling in 3. After multiplication by $5^r$, the remaining difference of tails belongs to $[-1,1]$ and is a half-integer, hence is $-1/2$ or $1/2$. This gives exactly the two permissible boundary bits in the integer carry equation. Successive reduction modulo five recovers an allowed finite path, with uniform marginal words. Moreover the low boundary bit is the sign bit of the remaining middle tail, which is fair and independent of the entire middle prefix. [Lean prefix recovery](RadixUniform.lean)

Consequently a negative answer has a finite witness. At any infeasible rank separate the uniform marginal vector strictly from the convex hull of the edge incidence vectors. After subtracting each role's uniform mean and a sufficiently small common constant one obtains costs $f_j$ with negative uniform means and $\sum_j f_j(x_j)\ge0$ on every edge. For sufficiently small $t>0$ the three uniform means of $g_j=\exp(tf_j)$ are all at most some $\rho<1$, by differentiating the finite sums at zero. Every edge has product of its weights at least one. In $k$ consecutive blocks some role has product at least one, while at most a fraction $\rho^k$ of uniform role words do by the product moment bound. Thus a single rational separating hyperplane yields exponential decay. [Lean multiplicative certificate](RadixUniform.lean)

The scalar problem in 3 is a joint mixability question for two copies of $\mu$ and the negative doubled folded law. The standard sufficient conditions for several absolutely continuous classes do not cover these singular distributions. [Wang and Wang](https://www.math.uwaterloo.ca/~wang/papers/2015Wang-Wang-MOR.pdf)

## A separating endpoint cost must change direction

At every rank there are two admissible laws with exactly uniform middle word, even conditional on the low carry. In each law the two endpoints have the same symmetric distribution. Let $X_c,X_w$ denote their respective centred endpoint values and let $U$ be a uniform centred ternary word read in base five. At every threshold $h\ge0$,

$$ \Pr(|X_c|>h)\ \le\ \Pr(|U|>h)\ \le\ \Pr(|X_w|>h). $$

For each fixed pattern of signs $\sigma_i\in\{-1,1\}$ the result also holds with endpoint values read as $\sum_i\sigma_i5^i(x_i-1)$. The endpoint laws may depend on the signs and work simultaneously at every threshold. The same proof allows any positive place values $a_i>2\sum_{j<i}a_j$, since only their lexicographic ordering enters. [Lean digit compatibility and tail theorem](RadixEndpointOrder.lean)

Choose a uniform middle word and an independent fair low carry. Each coordinate prescribes the uncentred sum $s=x+z\in\{0,1,2,3,4\}$. For the wide pair take the smallest allowed $x=\max(0,s-2)$ in every digit and set $z=s-x$. For the close pair read from the most significant digit. Split even sums equally until the first odd sum. There give $x$ the larger half. In every lower digit give $x$ the smallest allowed value. The first unequal digit dominates all lower digits, so the choices give the widest and closest numerical pairs for that sum. Randomly swap the two endpoints. Complementing all digits preserves the input law and gives the reflected unordered pair.

For the finite certificate, read the digits backwards starting with a fair high carry $t$. Each digit has three equiprobable incoming possibilities $(e,y)$. For $t=0$ they are $(0,0),(0,1),(1,0)$, and for $t=1$ they are $(0,2),(1,1),(1,2)$. The six possibilities biject with all $(e,y)$ pairs independently of the split history, giving the required law of low carry and middle word. Track the carry, whether the endpoints have separated, and the side chosen by the swap. These are eight states. An additional state emits each digit once and provides the uniform reference.

For a row vector $v$ of path counts and a threshold digit $d$, let $v_d$ retain transitions emitting $d$, and let $L(v,d)=\sum_{a>d}\lVert v_a\rVert_1$. Changing a coordinate sign complements its digits and both adjacent carries. Its transformed sum is $4-s$. Apply the split rules to these transformed sums. Between neighbours with opposite signs relabel the carry, keeping the split flag and orientation; call this permutation $J$. Take $J$ to be the identity if the signs agree. If $T(v,w)$ counts outputs lexicographically above $w$, then

$$ T(v,dw)=3^{|w|}L(v,d)+T(Jv_d,w). $$

The certificate stores 33 rows $(p,q,b)$ plus a flag recording whether the threshold prefix already exceeds the central word. Its invariant is $T(p,w)\le 3^{|w|}b+T(q,w)$ on the permitted suffixes. For a next digit $d$, if $L(p,d)+\lVert p_d\rVert_1\le3b+L(q,d)$, the whole cylinder on the left already fits. Otherwise for either relabelling a listed row $(p',q',b')$ with the correct flag satisfies $Jp_d\le p'$, $q'\le Jq_d$ and $L(p,d)+b'\le3b+L(q,d)$. Lean checks the integer comparisons and proves the invariant by induction on word length. Twenty rows bound the close endpoint by uniform, and thirteen bound uniform by the wide endpoint. Lexicographic order agrees with numerical order. Reflection gives the inequalities for the absolute values.

Suppose a finite dual witness has endpoint costs $f_0,f_2$ and arbitrary middle cost $f_1$. Average the witness over endpoint swap and simultaneous reflection. Both endpoint costs become the same even function $f$. If $f$ is nondecreasing in radius, integrate the edge inequalities against the close-pair law. Its mean endpoint cost is at most the uniform mean, and its middle cost has exactly the uniform mean. This contradicts strict separation. For nonincreasing $f$, the wide-pair law gives the same contradiction. Thus even accounting for the gaps in the Cantor support, neither a convex nor a concave common endpoint cost can separate. More generally the symmetrized endpoint cost must have both an increase and a decrease as radius increases. Annular or oscillating costs remain candidates.

## Constraints and unsuccessful constructions

**Scalar convex-order tests all pass.** Put $a=1/4$ and $W=Y-a\operatorname{sgn}Y$. Write $g(t)$ for the uncentred base-five number obtained by reading the ternary digits of $t\in[0,1]$ in base five. Then $g(U)-a$ has law $\mu$ for uniform $U$. Ternary addition, read in base five, is superadditive when the sum stays below one. Each carry replaces three lower units by five at that place value. Applying this to finite truncations and passing to the limit away from the countable ambiguous expansions gives $g(t+1/2)-g(t)\ge a$, since $1/2=0.111\ldots$ in base three. [Lean integer inequality](RadixQuantile.lean)

For uniform $T$ in $[0,1/2]$, both $R_1=g(T+1/2)-a$ and $R_2=a-g(T)$ have the law of $|Y|$. The digit inequality gives $R_1\ge a-R_2$, whose right side has the law of $|W|$. This explicitly couples the magnitudes in stochastic order. By symmetry, the even part of any convex test is nondecreasing on nonnegative arguments, so $\mathbb E\phi(W)\le\mathbb E\phi(Y)$ for all convex $\phi$ on the interval. Jensen's necessary condition therefore supplies no obstruction. The open requirement is to put both endpoints in the Cantor set with exactly the prescribed marginals and the same midpoint.

**Word sums obey a bounded displacement identity.** In a length-$k$ block with uniform endpoint words and a uniform middle word conditional on each incoming carry, write $B_X,B_Z$ for the sums of the centred endpoint digits. Then

$$ \mathbb E(B_X-B_Z)^2=\tfrac32(1-3^{-k}). $$

Indeed the digit sum $S=X_i+Z_i$ of centred endpoints is fixed by the incoming state and the middle digit. In state zero the three values in middle-digit order are $0,2,-1$, and in state one they are $1,-2,0$. The new carry is zero for middle digit zero, one for digit two, and otherwise unchanged. Summing the first and second moments recursively gives $\mathbb E(B_X+B_Z)^2=8k/3-(3/2)(1-3^{-k})$ in either initial state. Each endpoint has second moment $2k/3$. The parallelogram identity proves the formula. The Lean theorem permits arbitrary rational masses with the stated marginals. A feasible real block law obeys the same linear identity by the calculation above. [Lean moment identity](RadixDisplacement.lean)

There is also a one-digit obstruction to a natural construction. If both endpoint digits were uniform conditional on the incoming carry, equality of their three row and column sums forces the weights on the first three rows to be equal and the weights on the last three rows to be equal, within each state. The flip probability would then be twice the probability of the last row. A middle word uniform conditional on the incoming carry requires both probabilities to equal $1/3$. Exact couplings must retain dependence between an endpoint and the carry.

A stronger finite feasibility search fixes the initial state to zero, prescribes a uniform middle word, and asks for uniform endpoint words after a fair simultaneous complement and endpoint swap. This is justified by statement 3 and the independence of the middle tail. The linear program reported feasibility at every tested rank through seven. Rank seven had 140,032 variables after the endpoint-swap symmetry. Rank eight reached the solver's time limit. These are floating-point feasibility reports.

An exact search then allowed nonmonotone endpoint costs. Read a word with any deterministic three-state automaton and charge an arbitrary real cost for its final state. Through rank 30, no common endpoint cost of this form gave strict separation in either reading direction, even after optimizing the middle cost separately for each middle word and low carry. For a fixed middle record the search propagates the reachable unordered pairs of automaton states and takes the least sum of their endpoint costs. It compares their mean over the records with twice the uniform mean. After shifting and scaling, the three costs are $0,a,2$ up to permutation. Among the six pair sums the only interior order change is at $a=1$, so $a=0,1,2$ suffice. All $3^9=19{,}683$ transition tables are tested, including those using fewer states. Integer accumulators stay below $8\cdot3^{30}<2^{53}$. The search covers this finite class of costs. [Exact search](check_endpoint_costs.js)

The Lean files establish the all-rank integer bound, the existence of the full logarithmic growth rate, finite packing and covering implications, prefix recovery, the endpoint tail inequalities, the integer quantile inequality and the rational displacement identity. The entropy bracket and compactness equivalence above are additional paper arguments. The independent checker enumerates both endpoint laws from the digit equation. Its optional argument `--lp 7` repeats the numerical feasibility search with SciPy. [Reproduction commands](CrossingGrids.md#reproduction) · [Independent checker](check_crossing_capacity.py)
