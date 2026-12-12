# A real integral proof of the lower hinge by binomial moments

This replaces §3 of [General.md](General.md), including the construction of the kernel used in §4. It works for every positive rational exponent, in particular $r=n/(m-1)$ with $m\ge2$. It needs neither an implicit complex root nor analytic continuation. The last paragraph gives the extension to real exponents by a known binomial moment theorem.

## A probability law from ordinary beta integrals

Write $r=N/L$ with $N,L$ positive integers, $M=N+L$, and
$$
D=\frac{(1+r)^{1+r}}{r^r},\qquad D^L=\frac{M^M}{N^N L^L}.
$$
We need a random variable $0<X\le D$ such that
$$
 \mathbb E X^{Lj}=\binom{Mj}{Lj},\qquad j=0,1,\ldots . \tag{A}
$$
Here is a construction for completeness. Put $\alpha_i=i/M$, $1\le i\le M$. Let $\beta_i$ be the sorted concatenation of the two lists $1/N,\ldots,N/N$ and $1/L,\ldots,L/L$, retaining ties. The number of entries at most $x\in[0,1]$ is $\lfloor Nx\rfloor+\lfloor Lx\rfloor\le Mx$. Thus $\beta_i\ge\alpha_i$.

Take independent $Z_i\sim\mathrm{Beta}(\alpha_i,\beta_i-\alpha_i)$, with $Z_i=1$ in case of equality. By the beta integral, $\mathbb E Z_i^j=(\alpha_i)_j/(\beta_i)_j$ with rising factorials. Set $X=D(\prod_i Z_i)^{1/L}$. Grouping the factors by residue gives
$$
 \prod_{i=1}^{k}(i/k)_j=\frac{(kj)!}{k^{kj}}.
$$
Applying this three times proves (A). This construction is an instance of the binomial moment laws of [Młotkowski and Penson](https://arxiv.org/abs/1309.0595).

## Uniformization on a logarithmic scale

For every nonnegative Borel function $g$ on $(0,1]$,
$$
 \frac r{1+r}\int_0^1\mathbb E\left[g(Xt^r(1-t))\right]\frac{dt}{t(1-t)}
   =\int_0^1 g(y)\,\frac{dy}{y}. \tag{B}
$$
Indeed $t^r(1-t)$ has maximum $D^{-1}$ at $t=r/(1+r)$. For $g(y)=y^{Lj}$, $j\ge1$, the left side is exactly
$$
 \frac NM\binom{Mj}{Lj}\,\mathrm B(Nj,Lj)=\frac1{Lj}.
$$
This uses $\mathrm B(i,k)=(i-1)!(k-1)!/(i+k-1)!$ for positive integers. The two measures in (B) need not have finite mass. First weight both by $y^L$ and then push forward by $y\mapsto y^L$. The resulting finite measures on $[0,1]$ agree on all polynomial moments, starting with degree zero. Polynomial approximation gives equality. The power map is a homeomorphism and the weight is strictly positive off zero, which proves (B).

## A nonnegative kernel

For $u,s,w>0$ define
$$
  H=(uXs^r)^{1/(1+r)},\qquad
  K_u(s,w)=\frac{ru}{(1+r)s}\,\mathbb E\left[
     (w/H)^{1+r}\mathbf 1_{\{w<H\}}\right].
$$
Define the kernel to be zero for nonpositive arguments. It is measurable, nonnegative, bounded above by $ru/((1+r)s)$ and vanishes for $w\ge (uDs^r)^{1/(1+r)}$.

For $a,b>0$ put $z=a^r b/u$. Substitute $t=sa/(sa+b)$, so $ds/s=dt/(t(1-t))$ and
$$
 \left(\frac{sa+b}{H}\right)^{1+r}=\frac{z}{X t^r(1-t)} .
$$
Apply (B) to $g_z(y)=(z/y)\mathbf 1_{\{z<y\}}$. This gives the pointwise identity
$$
 \int_0^\infty K_u(s,sa+b)\,ds
   =u\int_0^1 g_z(y)\frac{dy}y
   =u(1-z)_+=(u-a^r b)_+.
$$
This includes the equality cutoff. No distributional differentiation of a boundary value is involved.

By Tonelli, integrating in $b$ from its current value to infinity and multiplying by two gives
$$
 a^{-r}(u-a^r b)_+^2=\int_0^\infty J_u(s,sa+b)\,ds,\qquad
 J_u(s,w)=2\int_w^\infty K_u(s,v)\,dv.
$$
For $w>0$ this is explicitly
$$
 J_u(s,w)=\frac{2ru}{(1+r)(2+r)s}
  \mathbb E\left[H\left(1-(w/H)^{2+r}\right)_+\right].
$$
This function is continuous by dominated convergence on compact subsets of the positive quadrant. It is nonincreasing in $w$. When $a,b$ have positive lower bounds, the cutoff confines $s$ to a common compact subinterval of $(0,\infty)$. These are precisely the properties required in §4 of [General.md](General.md) for mollification, the pencil trace and its order comparison. The formula also holds at $u=0$ with both sides zero.

## Extension and scope

The finite calculation above suffices for the written proof. For clarity we also derive the slightly stronger law used by the Lean interface. For rational $r$ as above, the beta integral gives for each real $q>0$
$$
 \mathbb E X^q
 =D^q\prod_{i=1}^M
 \frac{\Gamma(i/M+q/L)}{\Gamma(i/M)}
 \frac{\Gamma(\beta_i)}{\Gamma(\beta_i+q/L)}
 =\frac{\Gamma(1+(1+r)q)}{\Gamma(1+rq)\Gamma(1+q)} .
$$
For the last equality apply Gauss multiplication in the form
$\prod_{i=1}^k\Gamma(i/k+v)/\Gamma(i/k)=k^{-kv}\Gamma(1+kv)$
with $k=M,N,L$. The powers cancel exactly against $D^q$. Taking $q=Lj$ recovers (A).

For arbitrary $r>0$ take positive rational exponents tending to $r$. The corresponding laws are all supported in one compact interval because $D$ depends continuously on $r$. A weakly convergent subsequence exists. Its limit is supported in $[0,D]$ and has the displayed moments for each real $q>0$, by continuity in $r$ and continuity of $x^q$ on that interval. Letting $q\downarrow0$ by bounded convergence shows that the limiting law gives mass one to $(0,D]$. This also follows from the binomial moment construction in the literature. In (B) one can now take every integer moment, using $\mathrm B(rj,j)$ in place of $\mathrm B(Nj,Lj)$.

[BetaNormalization.lean](BetaNormalization.lean) through [BetaPencil.lean](BetaPencil.lean) use the all-integer moment rule and support as a hypothesis. They prove the uniform measure identity after weighting by the first power of the coordinate, the discontinuous cutoff formula, the substitution along rays, and the scalar squared hinge. [BinomialLaw.lean](BinomialLaw.lean) now constructs the law for all real $r>0$ by a [different proof using finite Euler products](PowerProof.md#the-scalar-law-at-every-real-exponent). The Gauss multiplication argument above remains a written alternative. [RationalLaw.lean](RationalLaw.lean) also constructs the law for every positive rational exponent by the grid argument, which suffices for the word counts.
