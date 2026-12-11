# Arbitrarily long words at fixed generators

The [new proof](AllLongWords.md) removes the eigenvalue hypothesis on the interior proportions. It still uses the rare-letter estimate below.

Let $A,B$ be fixed finite positive definite matrices, $H=\log A$, $K=\log B$. Let $L=n+m$ and $\mathcal A_{n,m}$ be the average trace of words with these counts. Remove a maximal orthogonal family of common eigenvectors. They contribute equally on the two sides at every degree. All hypotheses below concern the remaining pair. If nothing remains, equality holds.

**Result.** Without any width condition, there is a $\delta>0$ depending on the pair such that the lower bound is strict whenever $\min(n,m)/L<\delta$, with $n,m>0$.

Suppose in addition that each $A+t B$ for $t>0$ has a simple largest eigenvalue. Then the lower bound is strict for **all sufficiently large $L$**, uniformly over the division into two positive counts. It suffices that the top eigenspace has a single pair of expectations of $A,B$ at each $t$. One may also apply this test separately on common reducing blocks. There is no universal cutoff asserted here.

The extra condition permits arbitrary dimension and spectra of unbounded width. For example take $A$ diagonal with distinct positive entries and $B$ a positive definite real tridiagonal with strictly positive subdiagonal. All the pencils have simple spectrum by the eigenvector recurrence. The condition on the pencil is sufficient only. It cannot be imposed by a density argument because the degree threshold depends on the pair.

## Rare letters

We prove the first assertion for $r=m/n$ small. Denote the top eigenvalue of $H$ by $h$, its spectral projection by $P$ and the dimension of the remaining pair by $d$. Write $T=PKP$ and $D=PBP$ on the range of $P$. Since there are no common eigenvectors, $P\ne I$. For every unit vector $u$ in that range,

$$\langle u,T u\rangle < \log\langle u,D u\rangle$$

by strict scalar Jensen on the spectral measure of $B$. In particular $\gamma=\log\lambda_{\max}(D)-\lambda_{\max}(T)>0$. In an eigenbasis of $T$, scalar Jensen for the positive integer power gives

$$\operatorname{Tr}D^m > \operatorname{Tr}e^{mT}\qquad(m\ge1).$$

By [Dinh, Le and Vuong, Theorem 4.2](https://arxiv.org/html/2610.31851v1#S4), spectral pinching at $A$ gives

$$\mathcal A_{n,m}(A,B)\ge e^{nh}\operatorname{Tr}D^m.$$

Let $\Delta>0$ be the gap below $h$ and $M=\|K\|$. For $r M\le\Delta/4$, on the splitting at $P$ we have

$$H+rK\ \le\ (h I+rT+4r^2 M^2 I/\Delta)\ \oplus\ (h-\Delta/2)I.$$

Indeed the cross term on $(u,v)$ is bounded by $4r^2 M^2\|u\|^2/\Delta+\Delta\|v\|^2/4$. Eigenvalue monotonicity gives

$$e^{-nh}\operatorname{Tr}e^{nH+mK}\le
 e^{4mr M^2/\Delta}\operatorname{Tr}e^{mT}+d e^{-n\Delta/2}.$$

For $4r M^2/\Delta\le\gamma/2$ the first term is at most $d e^{-m\gamma/2}\lambda_{\max}(D)^m$. The second, divided by $\lambda_{\max}(D)^m$, is at most $d e^{-n\Delta/4}$ since $\log\lambda_{\max}(D)\ge-M$. Thus for $r\le1$ small enough and $m$ large enough the desired strict comparison follows. For each remaining positive $m$, let $n$ grow and use the strict trace comparison above. Shrinking the allowed $r$ handles this finite list simultaneously. Swap the letters to finish.

## Interior proportions

Use the positive tracial joint spectral measure $\mu$ of [Heinävaara, Theorem 1.4](https://arxiv.org/pdf/2310.03227). For every real linear form $\ell(x,y)=a x+b y$, its pushforward away from zero is the sum, over eigenvalues $c$ of $aA+bB$, of the images of $(1-t)\,dt/t$ under $t\mapsto tc$, $0<t<1$. In particular

$$\mathcal A_{n,m}(A,B)=L(L+1)\int x^n y^m\,d\mu(x,y),$$

by comparing polynomial coefficients. Its support away from zero lies in $C=\operatorname{conv}(\{0\}\cup W)$, where $W$ is the set of pairs of expectations of $A,B$ in unit vectors. This follows by separating any outside point with a linear form. Every point of $C$ uniquely maximizing a positive linear form belongs to the support, since the pushforward reaches the top eigenvalue and $C$ is compact.

For $0<p<1$ put

$$s(p)=\lambda_{\max}(pH+(1-p)K),\qquad
 f_p(x,y)=x^p y^{1-p}.$$

A unit top eigenvector for $s(p)$ gives a point in $W$ with $f_p>e^{s(p)}$ by scalar Jensen and absence of common eigenvectors. Take a maximizer $(a,b)$ of $f_p$ on $C$. Both coordinates are positive. The first derivative along every segment starting there shows that $(a,b)$ maximizes the linear form $p x/a+(1-p)y/b$. The pencil hypothesis makes this exposed face a singleton. Thus $(a,b)$ is in the support of $\mu$.

There is an open neighborhood $U$ of $(a,b)$ away from zero, an interval of proportions about $p$ and $\eta>0$ such that $f_q(x,y)> e^{s(q)+\eta}$ on that neighborhood for all $q$ in the interval. Hence for $q=n/L$ there,

$$\frac{\mathcal A_{n,m}(A,B)}{\operatorname{Tr}e^{nH+mK}}
\ \ge\ \frac{L(L+1)}{d}\mu(U)e^{L\eta}.$$

Take a finite cover of the compact interval left over from the rare-letter result. This proves the assertion.

More generally the interior argument only needs **one support point** with $f_p>e^{s(p)}$ for each relevant $p$. Without simplicity the maximizing face may contain a segment, and the projection formula alone does not place the maximizer in its support. In all cases along any sequence $n/L\to p\in(0,1)$ the exact exponential rate of $\mathcal A_{n,m}$ is $\max_{\operatorname{supp}\mu} f_p$, meaning the limit of its $L$th root. For the lower estimate use a neighborhood as above. For the upper estimate factor out $xy$ to obtain a finite measure and bound the remaining powers by the maximum at proportion $(n-1)/(L-2)$. The maxima converge by continuity on the compact set with the origin adjoined.

These arguments concern fixed matrices as lengths grow. They do not compare all finite moments or settle the general conjecture.
