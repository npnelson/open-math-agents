# Matchings in the three base-five grids

Let $M_n$ be the maximum number of vertex-disjoint integer progressions from the first grid through the second to the third in the [base-five construction](CrossingGrids.md#a-base-five-obstruction-to-linear-certificates). Each grid has $3^{n+1}$ points. For all $n$,

$$
 M_n\ge \frac{43}{405}\left(\frac{55696}{18706}\right)^n .
$$

The base is $2.97744039\ldots$. The limit $\lambda=\lim M_n^{1/n}$ exists. The remaining alternatives are $\lambda<3$ and $M_n\ge 3^n/6$ at every rank. They can be distinguished by the existence of a coupling of three specified Cantor distributions. This model measures disjoint crossings with unrestricted common difference. The extraction route to the four-versus-three density estimate needs control of resonant differences in an unknown extremizer. [Model and gap theorem](CrossingGrids.md#many-disjoint-crossings-and-a-gap-in-the-possible-growth-rates) · [Merged extremizer transport proof](https://github.com/lefttosolve2/open-math-agents/pull/46948)

Two explicit endpoint constructions rule out every finite separating witness whose symmetrized endpoint cost is monotone in distance from the centre, even after independently changing the signs of any coordinates. The middle-word cost can be arbitrary. [Endpoint comparison](#a-separating-endpoint-cost-must-change-direction)

Uniform words first force an interval with endpoint digit-sum discrepancy at least three at length five. The sharp probability in one five-digit window is $1/243$. Two overlapping windows force an expected count of at least $13/729$. These bounds exclude matchings of near-maximal exponential growth that have too few such intervals. A complementary construction rules out every separating cost that sees one endpoint only through the hits and misses of a digit predictor, even one that reads its entire past. [Sharp window bounds](#digit-sums-and-the-first-forced-excursion) · [Consequence for matchings](#an-exponential-bound-for-matchings-with-few-excursions) · [Adaptive prediction](#exact-tests-that-predict-one-endpoint-digit-at-a-time)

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

In the terminology of Wang and Wang, the Cantor coupling asks for joint mixability of the three laws of $X$, $Z$, and $-2(Y-\tfrac14\operatorname{sgn}Y)$, with constant sum zero. The folded middle coordinate determines $Y$ almost surely because its sign specifies which translation to undo. Their Theorem 3.4 gives a sufficient condition for symmetric unimodal densities. Here $\mu$ is singular: at depth $n$ its support lies in $3^n$ intervals of total length at most $(3/5)^n/2$. The density hypothesis therefore fails even for the first marginal. [Wang and Wang, *Joint Mixability*, Theorem 3.4](https://www.math.uwaterloo.ca/~wang/papers/2015Wang-Wang-MOR.pdf)

## Exact tests that predict one endpoint digit at a time

Fix any rule $P$ that reads the previous digits of the right endpoint and predicts one of the three values for its next digit. At every rank there is an admissible law with the **entire left and middle words uniform** and with the right endpoint's full vector of prediction hits distributed exactly as under a uniform ternary word. All three statements hold conditional on either incoming carry. The hit vector has independent Bernoulli$(1/3)$ entries, even when the predictions depend on earlier misses and the actual digits that caused them. [Lean construction and exact counts](RadixPrediction.lean)

To generate the next row at carry zero with prediction $b\in\{0,1,2\}$, use the six row multiplicities
$$ (2-b,\ b,\ 0,\ b,\ 2-b,\ 2). $$
At carry one replace $b$ by $2-b$ and complement the three output digits. Among the six equiprobable choices, each left digit and each middle digit occurs twice, and the predicted right digit occurs twice. These counts hold for each state and every past, so induction gives uniform whole words for the first two roles and the stated law of the right hit vector. For example, if the predictor follows a fixed template, this gives the exact distribution of the *set of matching coordinates*, including all Hamming balls and arbitrary functions of that set.

Consequently a strict separating certificate cannot charge the right endpoint solely through this hit vector, even with completely arbitrary costs on the left and middle words. By endpoint swap the same statement applies with the endpoints interchanged. A remaining dual witness must use information about which unpredicted digit occurred that cannot be recovered from any such vector of hits.

This construction leaves a precise obstruction to making the entire right word uniform within the same class of samplers. Suppose the left and middle digits are uniform conditional on the full past at each of two consecutive steps. Let $Z_i$ denote the centred right digit, $\sigma(e)=1-2e$, and $j$ the current row. The equations for the two uniform digit laws force row 2 to have probability zero: the left digit of row 5 already exhausts the probability allotted to that digit. The same equations give $\mathbb E[Z_{i+1}\mid\text{past through }i]=\sigma(e_{i+1})/3$. On all rows except row 2 one has the pointwise identity $\sigma(e_{i+1})Z_i+{\bf1}_{Z_i=0}=1$. Consequently
$$ 3\mathbb E[Z_i Z_{i+1}]+\Pr(Z_i=0)=1. $$
If the first right digit has the uniform law this forces $\mathbb E[Z_iZ_{i+1}]=2/9$; independent uniform digits have product mean zero. Any full coupling must relax the requirement that the other two digits both be uniform at every joint history. [Lean two-step identity](RadixCausal.lean)

## Digit sums and the first forced excursion

Write the ternary digits of a path in processing order, from low to high, and centre them at zero. Let $B_X$ and $B_Z$ be the sums of the two endpoint words. At every rank $n$ there is an admissible law for which the middle word is uniform conditional on the incoming carry, and both $B_X$ and $B_Z$ have the law of a sum of $n$ independent uniform digits in $\{-1,0,1\}$. On every path, the endpoint sums differ by at most two on **every contiguous interval**. Thus even two different, arbitrarily oscillating endpoint costs of the respective digit sums, together with an arbitrary middle-word cost, cannot separate the uniform marginals. [Lean construction and marginal identities](RadixDigitSum.lean)

To construct the law, choose a uniform signed word $u$ independently of a fair initial carry $e_0$. In the reference split, digit $a=0$ keeps the carry, $a=+1$ sets it to zero, and $a=-1$ sets it to one. Take $x_i=a$ and $z_i=a+e_{i+1}-e_i$. For each incoming carry the three choices of $a$ permute the three middle digits. On the final digit alone, make these two changes, writing $s$ for the last nonzero letter of the preceding prefix.

* If the final digit is zero and $e_0$ equals the carry determined by $s$, replace $(0,0)$ by $(-1,+1)$ at $e_0=0$ and by $(+1,-1)$ at $e_0=1$. For an all-zero prefix apply this rule only at $e_0=0$.
* If the final digit is $-1$, $s=+1$, and $e_0=1$, replace $(-1,0)$ by $(0,-1)$.

Both changes preserve the middle digit and the carry. Finally exchange the entire endpoint words with probability $1/2$. To see the cancellation, fix a prefix of sum $b$ and an arbitrary test $f$. Sum $f(B_X)+f(B_Z)$ over both initial carries and all three final digits. Subtract $4\sum_{d=-1}^1 f(b+d)$. The excess is $f(b-2)-f(b-1)$ when $s=+1$, $f(b+1)-f(b)$ when $s=-1$, and zero for an all-zero prefix. Flipping the last nonzero prefix letter pairs the two nonzero cases and changes $b$ by two. This proves the identity for every $f$, including point masses.

Before the last digit the prefix displacement equals $e_0-e_j$. On the corrected records the last displacement is $-2$ when $e_0=0$ and $+2$ when $e_0=1$. Thus, before the optional endpoint exchange, the entire sequence of prefix displacements stays in $[-2,0]$ or $[0,2]$ respectively. Any interval displacement is a difference of two of these values.

The restriction to a single total is essential. For centred digits put $D_0=0$ and $D_j=\sum_{i<j}(x_i-z_i)$. Write $R=\max_jD_j-\min_jD_j$, the maximum absolute discrepancy on an interval. With uniform endpoint words and a middle word uniform conditional on the incoming carry, the **minimum possible probability of $R\ge3$ at rank five is exactly $1/243$**. At rank four the minimum is zero. Restricting the four-digit witness to prefixes also covers every shorter rank. [Lean lower bound](RadixFiveWindow.lean) · [Lean witnesses attaining both optima](RadixWindowSharpness.lean)

For the lower bound take the eight endpoint words
$$
 S=\{00022,01022,02200,10022,12200,20022,21200,22200\}.
$$
For incoming carry $e$, let $B_e$ be the middle words appearing with an endpoint in $S$ on a path with $R\le2$. Exhaustion of the six legal rows at each digit gives $|B_0|=|B_1|=14$. No such path has both endpoints in $S$. On every path,
$$
 {\bf1}_S(X)+{\bf1}_S(Z)\le {\bf1}_{B_e}(Y)+2{\bf1}_{R\ge3}.
$$
Uniform marginals give expectations $16/243$ and $14/243$ for the first two counts. For sharpness the rank-five witness contains 1,944 equally weighted legal paths. Each endpoint word occurs eight times, each middle word occurs four times at each carry, and exactly eight paths have $R\ge3$. The four-digit witness has 648 equally weighted records and zero exceptions. The independent checker reads the two witness tables, recovers each middle digit and carry from the integer digit equation, and recomputes all the counts. [Independent integer checker](check_window_couplings.py)

The optimum for one isolated window cannot hold in two neighbouring windows simultaneously. For a uniform six-digit law with conditional middle uniformity, let $C$ count excursions in the windows $1,\ldots,5$ and $2,\ldots,6$. A second integer certificate gives $\mathbb EC\ge13/729$, more than twice the isolated optimum of $1/243$. In particular a stationary full-word coupling would have excursion probability at least $13/1458$ per five-digit window.

Here the endpoint price $p$ is reflection-invariant and has total 210 over all 729 words. For either incoming carry let $q_e(y)$ be the greatest $p(x)+p(z)-3C$ among paths with middle word $y$. The total of $q_e$ is 381 in each state. Hence $3\mathbb EC\ge(2\cdot210-381)/729$. The checker computes the maxima directly from the digit equation. Lean checks the pointwise dual inequalities and the two totals. This is a lower bound for overlapping windows. [Lean overlap certificate](RadixWindowOverlap.lean) · [Independent enumeration](check_window_couplings.py)

### An exponential bound for matchings with few excursions

The carry can also be eliminated from the separating costs. Prepend one digit to the five-digit test. When the first middle digit is zero or two it determines the carry entering the test. When it is one, use $B_0\cup B_1$, of size 18. The resulting six-digit middle set has $14+14+18=46$ words. Each endpoint set has $3\cdot8=24$. On a block whose final five digits have $R\le2$, the sum of the two endpoint indicators is bounded by the middle indicator for either incoming carry.

As a consequence, three sets of role words, each of size at most $(728999/1000)^k$, cover every concatenation of $k$ such six-digit blocks. A matching of these blocks therefore has size at most $3(728999/1000)^k$, against $729^k$ words per role. To check the constants, give an endpoint word weight $(1561/1560)(1-I/51)$, where $I$ is its indicator, and a middle word weight $(1560/1561)^2(1+J/50)$. Their product is at least one on every allowed block. Each role's weights sum to at most $728999/1000$. Products over successive blocks then give the cover by selecting, in each role, the words of weight at least one. [Lean exponential cover](RadixExcursionGap.lean)

There is a stronger counting consequence when the actual carries are followed between five-digit blocks. For a matching of $k$ blocks starting at a fixed carry, suppose every path has at most $\eta k$ blocks with $R\ge3$. For $t>1$ put $A(t)=1+\tfrac8{243}(t^{-1}-1)$ and $B(t)=1+\tfrac{14}{243}(t-1)$. Its size divided by $243^k$ is at most
$$
 \big[t^{2\eta}A(t)^2 B(t)\big]^{k/3}.
$$
Indeed let $s_X,s_Z$ count endpoint hits and let $m$ count middle hits in the sets indexed by the actual incoming carries. Then $s_X+s_Z\le m+2\eta k$. Apply Hölder's inequality on the matching to the cube roots of $t^{-s_X},t^m,t^{-s_Z}$. Each role projection is injective. The sums over all endpoint words are $243^k A(t)^k$. For a uniform middle word, each successive block has hit probability $14/243$ conditional on every preceding digit, since the carry is determined by the preceding digits and the initial state. Its sum is $243^k B(t)^k$. If both initial carries are allowed, split the matching by its initial carry. The bracket equals one at $t=1$ and its derivative there is $2(\eta-1/243)$. Thus any fixed $\eta<1/243$ costs an exponential factor. In particular a construction attaining growth rate three must include paths with a positive frequency of these excursions. This frequency estimate is a paper argument. The six-digit cover above is kernel-checked.

The overlap certificate gives a stronger consequence for *all sliding windows*. Fix $\eta<13/1458$. Among length-$n$ paths with at most $\eta n$ exceptional five-digit windows, every matching has size at most $O(3^n\theta^n)$ for some $\theta<1$ depending only on $\eta$. In particular, even in a matching of size $3^{n-o(n)}$, the fraction of paths with such a low excursion frequency decays exponentially.

For the proof, partition a path into disjoint six-digit blocks, starting at one of the six possible offsets. Count the exceptions from the two five-digit windows in each complete block. Summed over the offsets, each exceptional window is counted at most twice, so some offset has at most $\eta n/3$ exceptions. Partition the matching by this choice of offset and by the carry at its first complete block. Write $k=n/6+O(1)$ for the number of complete blocks. Fix $2\eta<\gamma<13/729$. For sufficiently large $n$, each path in its selected class has at most $\gamma k$ exceptions in these blocks.

Put $A(t)=729^{-1}\sum_v t^{-p(v)}$ and $B(t)=729^{-1}\sum_y t^{q_0(y)}$, using the six-digit prices above. The reflection of words exchanges $q_0$ and $q_1$, so a uniform middle word has the same exponential moment at each incoming carry. The digit sequence and initial carry determine the carry at each subsequent block. Apply the same three-factor Hölder bound using the sum of the two endpoint prices minus the middle price, which is at most $3\gamma k$ along each path. The at most ten unused digits give at most $3^{n-6k}$ choices in each role. Thus each class has size at most
$$
3^n\big[t^{3\gamma}A(t)^2B(t)\big]^{k/3}.
$$
The bracket equals one at $t=1$, with derivative $3\gamma+(381-420)/729<0$. Taking $t>1$ sufficiently close to one and summing the twelve classes proves the estimate. This is a paper consequence of the overlap certificate; the exact six-digit inequality and the two price sums are kernel-checked.

The full coupling question concerns the ordered endpoint words at every rank. The digit-sum construction deals with one chosen block and the window obstruction explains the cost of trying to enforce its discrepancy bound throughout a long crossing. The remaining options include couplings allowing larger excursions and separating costs depending on ordered word patterns.

### A sampler must remember some forced rows

At arbitrary rank there is a constraint on *every* uniform-word coupling, including one that uses future middle digits in selecting the split. Consider the $n$ records that replace one forced row by row 2, the $n$ records that replace one by row 0, and the single record consisting entirely of forced rows. The first family and the pure record always have a constant extreme left endpoint. The second family and the pure record always have a constant extreme right endpoint. The pure record, summed over incoming carries, has mass $3^{-n}$ because it is the only record for the all-one middle word. The combined mass of the $2n$ single-replacement records is therefore **at most $2\cdot3^{-n}$**, for any law with the three unconditional word marginals uniform. With conditional middle uniformity, each location of an isolated neutral row receives middle mass $3^{-n}$. Averaged over its location, the chance of an unequal endpoint split is at most $2/n$. In fact the same budget covers the union over all nonempty subsets of positions replaced by row 2, together with the union using row 0. All of the former still have a constant extreme left endpoint and all of the latter have a constant extreme right endpoint. For exactly $k$ neutral positions among otherwise forced rows, the average probability that *all* are split unequally in the same direction is at most $2/\binom nk$. [Lean all-rank isolated-split bound](RadixForcedRuns.lean)

Consider a time-homogeneous sampler with any finite hidden state space. Assume the three middle digits have equal probability conditional on the current state. At either carry, middle digit one forces row 5, the row with two equal extreme endpoint digits. Suppose taking this row leaves the hidden state unchanged. This includes samplers whose only state consists of the carry and a bounded running endpoint discrepancy. Arbitrary random transitions on the other rows are allowed.

Such a sampler cannot have uniform endpoint words at both ranks one and five. Write $p_j$ for the first-step probability of row $j$ under the initial law. The three neutral rows have total probability $1/3$, and the two flip rows have total probability $1/3$. Row 1 contributes two centred zeros among the endpoints, a flip contributes one, and the other rows contribute none. Uniform first digits force $2p_1+1/3=2/3$, hence $p_0+p_2=1/6$.

For the left endpoint, count the length-five record containing only row 5 and the five records with one row 2 and four rows 5. All six give a constant extreme endpoint word at either incoming carry. The first record has mass $3^{-5}$. Each of the other five has mass $p_2\,3^{-4}$, regardless of the position of row 2, because row 5 has transition matrix $I/3$. Under a uniform endpoint law the two constant extreme words have total mass $2\cdot3^{-5}$. Therefore $5p_2\le1/3$. The right endpoint gives $5p_0\le1/3$ using one row 0 instead. Together these imply $p_0+p_2\le2/15$, contradicting $1/6$. This uses only the one-digit centre probabilities and the five-digit extreme-word probabilities. A sampler in this class must change some memory on the forced row, even though that row preserves both carry and physical displacement. [Lean obstruction for arbitrary finite hidden state spaces](RadixWaiting.lean)

For a history-dependent sampler where each new middle digit is uniform conditional on the full past, let $a_t$ be the probability of row 0 or 2 on the next digit conditional on the first $t$ digits all being row 5. The same count at arbitrary rank $n$ gives $\sum_{t=0}^{n-1}a_t\le2/3$. Indeed a single specified exceptional row at position $t+1$ contributes $3^{-(n-1)}$ times its conditional probability after those $t$ waits. Pure waits consume $3^{-n}$ of the $2\cdot3^{-n}$ available at each endpoint. Thus a causal sampler for uniform words at all ranks must make the split probabilities along these histories summable. In a finite-state Markov model with forced transition $P/3$, this also requires zero split probability in every recurrent class of $P$ reachable from the initial law, by Cesàro averaging on that finite class. This generalization is a paper argument.

One extra memory counter has a further limitation. Suppose the state consists of the carry and the exact length $L$ of the preceding run of forced rows, and the row-selection rule respects both endpoint swap and simultaneous reflection. Let $q_\ell$ be the probability of choosing unequal endpoints conditional on a neutral row and $L=\ell$. The conditional probability that the left endpoint digit is centred zero is $b_\ell=1/2-q_\ell/3$, independently of the carry. Seeing a centred zero resets $L$ to zero. Independence of two successive endpoint digits therefore forces $b_0=1/3$. Inductively, condition on a centred zero followed by $k$ nonzero endpoint digits. Then $L\le k$, and $L=k$ has positive conditional probability because $k$ forced rows are possible. If $b_0,\ldots,b_{k-1}=1/3$, independence of the next endpoint digit gives $b_k=1/3$ as well. This would give $q_\ell=1/2$ for every $\ell$, contradicting summability, since the probability of a neutral row is $1/3$ at every step. A causal sampler with these symmetries needs to distinguish some histories with the same carry and trailing run length. This argument also applies to every finite truncation of the counter by regarding its rule as a function of the exact run length.

There is also a restriction on how the split is oriented, independent of the amount of memory. For a full coupling write $\delta_i=x_i-z_i$. Applying the squared-displacement identity to four contiguous intervals and cancelling the interior terms gives $\mathbb E[\delta_i\delta_{i+d}]=-3^{-d}$ for $d\ge1$. In particular an independent fair endpoint exchange at every digit already fails at distance one. A single fair exchange of the entire path is compatible with these correlations. This distinction matters when designing a hidden state that is itself exchanged along with the endpoint labels.

The correlation also gives a direct prediction test across endpoints. Choose a source endpoint by a fair coin, observe its centred digit $a$ at position $i$, and predict the other endpoint's digit at $i+d$. Guess $a$ when it is nonzero and otherwise guess either extreme with equal probability. For observed target $b$ the chance of a hit is $(|b|+ab)/2$. Uniform word marginals give zero lagged product within each endpoint and $\mathbb E|b|=2/3$. Expanding the preceding displacement correlation then gives the exact hit probability
$$
\frac13+\frac{1}{4\cdot3^d}\qquad (d\ge1).
$$
In particular every full coupling would give $5/12$ at adjacent positions. The formal cross-moment proof applies directly to real masses. Write $S_i=x_i+z_i$. For every gap and either incoming carry, summing $S_i S_{i+d}$ over all middle words of length $d+1$ gives exactly three. The two same-endpoint products have zero uniform mean. This prediction test observes the opposite endpoint. The adaptive construction earlier in this note reads the predicted endpoint's own past. [Lean cross-moment identity](RadixDisplacement.lean)

## Constraints and unsuccessful constructions

**Scalar convex-order tests all pass.** Put $a=1/4$ and $W=Y-a\operatorname{sgn}Y$. Write $g(t)$ for the uncentred base-five number obtained by reading the ternary digits of $t\in[0,1]$ in base five. Then $g(U)-a$ has law $\mu$ for uniform $U$. Ternary addition, read in base five, is superadditive when the sum stays below one. Each carry replaces three lower units by five at that place value. Applying this to finite truncations and passing to the limit away from the countable ambiguous expansions gives $g(t+1/2)-g(t)\ge a$, since $1/2=0.111\ldots$ in base three. [Lean integer inequality](RadixQuantile.lean)

For uniform $T$ in $[0,1/2]$, both $R_1=g(T+1/2)-a$ and $R_2=a-g(T)$ have the law of $|Y|$. The digit inequality gives $R_1\ge a-R_2$, whose right side has the law of $|W|$. This explicitly couples the magnitudes in stochastic order. By symmetry, the even part of any convex test is nondecreasing on nonnegative arguments, so $\mathbb E\phi(W)\le\mathbb E\phi(Y)$ for all convex $\phi$ on the interval. Jensen's necessary condition therefore supplies no obstruction. The open requirement is to put both endpoints in the Cantor set with exactly the prescribed marginals and the same midpoint.

**Word sums obey a bounded displacement identity.** In a length-$k$ block with uniform endpoint words and a uniform middle word conditional on each incoming carry, write $B_X,B_Z$ for the sums of the centred endpoint digits. Then

$$ \mathbb E(B_X-B_Z)^2=\tfrac32(1-3^{-k}). $$

Indeed the digit sum $S=X_i+Z_i$ of centred endpoints is fixed by the incoming state and the middle digit. In state zero the three values in middle-digit order are $0,2,-1$, and in state one they are $1,-2,0$. The new carry is zero for middle digit zero, one for digit two, and otherwise unchanged. Summing the first and second moments recursively gives $\mathbb E(B_X+B_Z)^2=8k/3-(3/2)(1-3^{-k})$ in either initial state. Each endpoint has second moment $2k/3$. The parallelogram identity proves the formula. The Lean theorem permits arbitrary rational masses with the stated marginals. A feasible real block law obeys the same linear identity by the calculation above. [Lean moment identity](RadixDisplacement.lean)

There is also a one-digit obstruction to a natural construction. If both endpoint digits were uniform conditional on the incoming carry, equality of their three row and column sums forces the weights on the first three rows to be equal and the weights on the last three rows to be equal, within each state. The flip probability would then be twice the probability of the last row. A middle word uniform conditional on the incoming carry requires both probabilities to equal $1/3$. Exact couplings must retain dependence between an endpoint and the carry.

Reversing one endpoint in a block sampler encounters an obstruction even if the block is arbitrarily long. Let $e'$ be the outgoing carry of its last digit and $z$ its centred last endpoint digit. If the other endpoint digit is uniform and the middle digit is uniform conditional on its incoming carry, then
$$
 \mathbb E[(1-2e')z]\ge 1/3.
$$
At carry zero, maximize $\mathbf1_{x=0}-(1-2e')z$ over the legal splits for each middle digit in uncentred order $0,1,2$. The maxima are $1,-1,0$. At carry one the order reverses. Their conditional mean is zero and $\Pr(x=0)=1/3$. The last endpoint digit therefore retains information about the outgoing carry. This rules out concatenation schemes requiring one endpoint block to be uniform conditional on that outgoing carry. [Lean carry bound](RadixCarryBias.lean)

A stronger finite feasibility search fixes the initial state to zero, prescribes a uniform middle word, and asks for uniform endpoint words after a fair simultaneous complement and endpoint swap. This is justified by statement 3 and the independence of the middle tail. The linear program reported feasibility at every tested rank through seven. Rank seven had 140,032 variables after the endpoint-swap symmetry. Rank eight reached the solver's time limit. These are floating-point feasibility reports.

An exact search then allowed nonmonotone endpoint costs. Read a word with any deterministic three-state automaton and charge an arbitrary real cost for its final state. Through rank 30, no common endpoint cost of this form gave strict separation in either reading direction, even after optimizing the middle cost separately for each middle word and low carry. For a fixed middle record the search propagates the reachable unordered pairs of automaton states and takes the least sum of their endpoint costs. It compares their mean over the records with twice the uniform mean. After shifting and scaling, the three costs are $0,a,2$ up to permutation. Among the six pair sums the only interior order change is at $a=1$, so $a=0,1,2$ suffice. All $3^9=19{,}683$ transition tables are tested, including those using fewer states. Integer accumulators stay below $8\cdot3^{30}<2^{53}$. The search covers this finite class of costs. [Exact search](check_endpoint_costs.js)

The Lean files establish the all-rank integer bound, the existence of the full logarithmic growth rate, finite packing and covering implications, prefix recovery, the endpoint tail inequalities, the integer quantile inequality and the rational displacement identity. The entropy bracket and compactness equivalence above are additional paper arguments. The independent checker enumerates both endpoint laws from the digit equation. Its optional argument `--lp 7` repeats the numerical feasibility search with SciPy. [Reproduction commands](CrossingGrids.md#reproduction) · [Independent checker](check_crossing_capacity.py)
