# Superlinear quadruple lines on two fixed concentric circles

**Theorem.** Fix any $0<r<R$. For every sufficiently large $N$ one can select $N$ distinct points on the circles of radii $r$ and $R$ centered at the origin so that $\Omega(N\log N)$ lines each contain exactly four selected points. The implied constant is absolute. For radii 65 and 87 one can choose every point in $\mathbb Q^2$. No line can meet these two circles in five distinct points.

This tests whether the earlier linear bound for regular polygons on two circles extends to arbitrary sampling on the same supports. Finite sets of rotations with several generators admit more common chords than the vertices of two regular polygons. For context, Lin, Makhul, Nassajian Mojarrad, Schicho, Swanepoel and de Zeeuw give an $O(N^{11/6})$ upper bound that applies to two circles, via the collinearity theorem of Raz, Sharir and de Zeeuw. Determining the maximum order for two prescribed circles remains a separate question. [Earlier regular-polygon bounds](../erdos101-concentric/README.md) · [Lin et al., Proposition 6.3](https://arxiv.org/abs/1607.06597)

## Rotating a family of secants

Choose $m$ distinct distances $0<d_i<r$. The vertical line at $x=d_i$ meets the two circles at angles $\pm\alpha_i$ and $\pm\beta_i$, respectively, where $\cos\alpha_i=d_i/r$ and $\cos\beta_i=d_i/R$. Work in the additive circle group of angles modulo $2\pi$. Let $F$ consist of all sums of the $2m$ angles $\alpha_i,\beta_i$ with each coefficient in $\{0,\ldots,7\}$. Use every angle in $F$ on **both** circles. This gives exactly $2|F|$ distinct points and $|F|\le8^{2m}$. Relations among the generators are allowed.

For any one generator $g$, write $F=H+\{0,g,\ldots,7g\}$ by omitting its coordinate from the other sums. A point $t\in F$ for which $t+g\notin F$ must end a run of eight group elements. Its points $t,t-g,\ldots,t-7g$ all belong to $F$. The lists associated with different exits are disjoint, and contain no repetitions. Indeed, any equality $t-ig=u-jg$ with $i<j$ would put $t+g=u-(j-i-1)g$ in $F$, contrary to its being an exit. This also handles a generator of finite order. Thus at most $|F|/8$ starts fail a given positive step. Reversing the eight-term progression gives the same bound for the negative step.

For a fixed $i$, at least $|F|/2$ normals $t\in F$ satisfy all four conditions $t\pm\alpha_i,t\pm\beta_i\in F$, by the union bound. Rotating $x=d_i$ by each such $t$ gives a four-point line. The distance to the origin determines $i$, and the positive offset determines the oriented normal modulo $2\pi$. Thus all $m|F|/2$ guaranteed lines are distinct.

For a prescribed $N$ take $m=\lfloor\log(N/2)/(2\log 8)\rfloor$. Then $2|F|\le N$. Place $\lfloor N/(2|F|)\rfloor$ rotated copies of the two-ring configuration on the same circles, each disjoint from all earlier copies. Only finitely many rotations are forbidden at each step. A counted line already meets the two circles at its four selected points, so disjoint copies give disjoint lists of counted lines. Add arbitrary further circle points to reach $N$. The copies use at least $N/2$ points and supply at least $mN/8$ lines.

## Infinitely many rational offsets for radii 65 and 87

We require positive rational numbers $d<65$ with $4225-d^2$ and $7569-d^2$ both rational squares. Each gives four rational endpoints on $x=d$. The elliptic-curve method for simultaneous squares is classical. The following argument gives an explicit sequence and an elementary infinitude certificate for these radii. [Ono, *Euler's Concordant Forms*](https://uva.theopenscholar.com/files/ken-ono/files/016.pdf)

Put $a=4225$, $b=7569$, $f(x)=x(x-a)(x-b)$. The point $P=(3600,94500)$ lies on $y^2=f(x)$ because $3600=60^2$, $a-3600=25^2$ and $b-3600=63^2$. At $(x,y)$ with $y\ne0$, take the tangent and reflect its third intersection in the horizontal axis. Its new abscissa is

$$D(x)=\frac{(x^2-ab)^2}{4x(x-a)(x-b)}.$$

This follows from the tangent slope $f'(x)/(2y)$ and Vieta's formula. Direct expansion also shows that $D(x)$, $D(x)-a$, and $D(x)-b$ are all rational squares. Their respective square roots, up to sign, have denominator $2y$ and numerators $x^2-ab$, $x^2-2ax+ab$ and $x^2-2bx+ab$.

Start with $Q_0$ obtained by doubling $P$ and continue doubling. Its abscissa $x_0=7145151841/705600$ has 2-adic valuation $-6$. Whenever $v_2(x)<0$, the factors $x-a,x-b$ have valuation $v_2(x)$ and $x^2-ab$ has valuation $2v_2(x)$. Thus $v_2(D(x))=v_2(x)-2$. All $Q_j$ are well defined and their abscissas have distinct valuations $-6-2j$. In particular none is an integer or a root of $f$.

Let $\ell(t)=mt+l$ join $P$ and $Q_j$, with abscissas $x_P$ and $x_j$. Write $z=a+b+m^2-x_P-x_j$ for the third abscissa. Factoring the monic cubic $f(t)-\ell(t)^2$ and evaluating at each $e\in\{0,a,b\}$ gives

$$(x_P-e)(x_j-e)(z-e)=\ell(e)^2.$$

Each $x_j-e$ is a nonzero rational square. The three $x_P-e$ are $60^2,-25^2,-63^2$. It follows that $z,a-z,b-z$ are rational squares, allowing zero.

Infinitely many distinct $z$ occur. For a fixed $z$, substituting $x_j=a+b+m^2-x_P-z$ in the identity at $e=0$ gives

$$x_P(z-x_P)m^2 + 2y_Px_Pm + x_Pz(a+b-x_P-z)-y_P^2=0.$$

The linear coefficient is nonzero, including when $z=x_P$. Therefore each $z$ gives at most two possible slopes $m$, each determining $x_j$. Finitely many $z$ could not account for the infinitely many different $x_j$. Removing $0$ and $a$ leaves infinitely many positive rational square roots $d=\sqrt z<65$ with the required properties.

For these offsets the rotations by $\pm\alpha_i$ and $\pm\beta_i$ have rational sine and cosine. Their products preserve $\mathbb Q^2$. In the packing argument choose additional rotations and any padding points using the infinite rational unit circle, for instance $((1-t^2)/(1+t^2),2t/(1+t^2))$ for $t\in\mathbb Q$. This gives the rational version for every sufficiently large $N$.

## Exact checks

`rotations.py` tests the first four doubled-and-added offsets by integer square roots of the numerators and denominators. The first is $52635776460/4604991841$. For an independent incidence test it uses offsets 60 and 63 on the same two circles, rescaled by $1/65$. Their four positive-angle rotations have rational coordinates $(12,5)/13$, $(20,21)/29$, $(63,16)/65$, and $(21,20)/29$. The $8^4$ coefficient choices give 3,072 distinct rotations. On the resulting 6,144 points the program checks 1,920 distinct lines at each offset by exact dot products. These 3,840 lines are a certified subfamily.

`RotationBox.lean` proves the box-size and half-of-all-normals estimates in an arbitrary abelian group, including groups with torsion. It also verifies the rotated chord equation and that normalized line coefficients recover the positive offset and normal. `RationalOffsets.lean` checks the tangent and secant identities, the valuation descent, and the rational-square construction. The final identification of rotations and normals with distinct circle secants, and the padding argument for every $N$, are given above. [Reproduction commands](README.md#reproduction-and-verification)
