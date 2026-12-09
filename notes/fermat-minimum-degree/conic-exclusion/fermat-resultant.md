# Exact content and a degree test at the exponent

Fix an odd prime $p$ and $F=X^p+Y^p-1$. Let $f\in\mathbb Z[X,Y]$ be a nonzero primitive polynomial of total degree $e<p$. Write
$$
 b(Y)=\big((1-Y)^p+Y^p-1\big)/p,\qquad
 f(T+1-Y,Y)=\sum_{i=0}^e a_i(Y)T^i .
$$
Bars denote reduction modulo $p$. Let $r$ be the smallest index with $\bar a_r\ne0$, equivalently the multiplicity of $X+Y-1$ in $\bar f$. Then for $R=\operatorname{Res}_X(F,f)$ with the **monic Fermat polynomial first**,
$$
 \operatorname{content}(R)=p^r,\qquad
 \overline{R/p^r}=(-1)^{pr}\bar b^r\bar a_r^p\quad\text{in }\mathbb F_p[Y].
$$
This is unconditional. The content is the positive gcd of all coefficients. In the [height estimate](critical-height.md) this gives the finite-place correction for the Fermat section exactly, including primes where the auxiliary curve degenerates.

For any prime $q\ne p$, the projective Fermat curve is smooth over $\overline{\mathbb F}_q$, hence geometrically irreducible by Bézout. Its degree exceeds that of $\bar f$, which is nonzero by primitivity. Therefore its monic norm cannot vanish identically modulo $q$, including when the $X$-degree of $f$ drops. For $q=p$, work over the completion of $\mathbb Q(Y)$ at the $p$-adic Gauss valuation. Translation gives
$$
 F(T+1-Y,Y)=T^p+p\left(b(Y)+\sum_{j=1}^{p-1} b_j(Y)T^j\right)
$$
with integral $b_j$. The coefficient of $Y$ in $b$ is $-1$. The polynomial is Eisenstein and its root $\theta$ is a uniformizer in a totally ramified degree-$p$ extension with unchanged residue field. Normalize the extension valuation by $v(\theta)=1$. In $\sum_i a_i\theta^i$ the $r$th term has valuation $r$, all other terms have greater valuation since $r<p$. Its quotient by $a_r\theta^r$ therefore reduces to one. Its norm also reduces to one, as all conjugates are congruent to one in the algebraic closure. Finally $N(\theta)=(-1)^p p b(Y)$. Taking the norm gives both the valuation and the claimed identity in $\mathbb F_p(Y)$, hence in $\mathbb F_p[Y]$. The [Lean check](FirstCoefficient.lean) proves the first-unit valuation calculation over a DVR.

## A certificate ruling out all degrees below $p$

Let $f$ now be a primitive homogeneous form of degree $e\ge1$, and set $s(Y)=\bar f(1-Y,Y,1)$. Suppose $\deg s=e$ and $\gcd(s,\bar b)=1$. Then **every closed point** of the projective intersection with $X^p+Y^p=Z^p$ has degree divisible by $p$. In fact $p$ times the gcd of the degrees of the irreducible factors of $s$ divides every such degree. If $s$ is irreducible, the entire intersection is a single reduced closed point of degree $ep$.

To see this, take the residue field $K$ of an intersection point in characteristic zero and any place $v\mid p$. Primitive projective coordinates reduce onto the distinguished line. The degree assumption excludes its point at infinity, so scale $Z$ to one. Then $\bar y$ is a root of $s$ and $\bar b(\bar y)\ne0$. The translated equation gives $v(p)=p\,v(x+y-1)$ because the coefficient in parentheses is a unit. Thus $p$ divides the ramification index at every place, and the degree of the residue factor containing $\bar y$ divides the residue degree there. Sum the products of the two indices over all places above $p$. In the irreducible case this forces $ep$ to divide every degree. The curves meet properly since $s\ne0$, and Bézout gives total degree $ep$. In particular, for $p=29$ the conic $XZ+Y^2+2Z^2=0$ cuts out one degree-58 point by this test.

For a uniformly selected projective line over $\mathbb F_p$, the number of residue classes certified to give an irreducible degree-$p$ section for **every rational lift** is $p(p-N_p)$ of the $p^2+p+1$ classes, where $N_p=\#\{y\in\mathbb F_p:\bar b(y)=0\}$. Each of the $p-N_p$ good points on the affine distinguished line has $p$ other lines through it. At 29 the count is 783 of 871. The identity
$$
 \bar b(Y)=-\sum_{i=1}^{p-1}Y^i/i
$$
follows by reducing $\binom pi/p=\binom{p-1}{i-1}/i$. The Mit'kin–Heath-Brown bound gives $N_p=O(p^{2/3})$, so these certified classes have proportion $1-O(p^{-1/3})$. The density here is over *all* residue classes of the line coefficients. Lines selected because they already contain a low-degree point obey additional constraints. [Heath-Brown, Lemma 4 and the attribution to Mit'kin](https://ora.ox.ac.uk/objects/uuid%3A455db511-6d3c-433c-b391-7b7dc22b723c/files/m73afbaf3523093bee3f76580d0c32d24)

For a uniformly selected coefficient vector of a homogeneous form of degree $e\ge1$ over $\mathbb F_p$, the restriction to the distinguished line is uniform among polynomials of degree at most $e$, since the linear restriction map is onto. The probability of degree drop is $1/p$. Each linear factor of $\bar b$ costs at most $1/p$ by a union bound. A nonlinear factor of degree $j\le e$ costs $p^{-j}$; factors of larger degree do not divide any nonzero restriction of degree $e$. There are at most $(p-1)/2$ nonlinear factors. Thus a proportion $1-O(p^{-1/3})$ of auxiliary coefficient vectors forces *every* closed degree to be divisible by $p$, uniformly in $e$. Passing to nonzero projective coefficient vectors gives the same estimate.

The [earlier four-line criterion](../degree-reductions.pdf) also treats low-degree points on lines meeting a zero of $\bar b$. The coprimality test here gives ramification divisible by $p$ at every place, and works in arbitrary auxiliary degree.

The [exact calculator](check_height_resultants.py) checks the primitive reduction including its sign on 84 sections, exceptional graph content, and the conic and line counts at 29. Run it from this directory with Python and python-flint.

    python check_height_resultants.py

It also encloses the sum of root heights of eight resultants by integer root-squaring. In each step the Mahler measure doubles logarithmically, while the coefficient $\ell^1$ norm gives bounds differing by at most the degree in base-two units. These checks include $(1-2Y)X-(Y-2)$, whose root in $X$ has modulus one on the entire unit circle. The complex proof of the height theorem includes that case. The reported intervals are for resultant roots prior to removing any excluded critical fibers. In the pinned environment in ../thirteen/lean the local algebra and finite margins can be replayed with

    lake env lean ../../conic-exclusion/FirstCoefficient.lean
    lake env lean ../../conic-exclusion/GraphContent.lean
    lake env lean ../../conic-exclusion/FiniteConic.lean
