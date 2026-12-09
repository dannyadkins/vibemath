# The permutation-invariant conics at a prime Fermat exponent

Write $L=X+Y+Z$, $s_2=XY+YZ+ZX$, and $C_b:s_2=bL^2$. These are all rational permutation-invariant conics apart from the double distinguished line. Let $p\ge11$ be prime, let $F_p:X^p+Y^p+Z^p=0$, and suppose $b\in\mathbb Q$ is integral at $p$, with no restriction on its other denominators or its height. Write $W$ for the sum of the two standard cube-root points. The following are unconditional deductions about rational closed points except where the relative $abc$ hypothesis is specified.

* If $p\equiv1\pmod6$, remove $W$. Every remaining point has degree at least $p-1$. Over $\mathbb Q_p$ the remainder is exactly two points, each totally ramified of degree $p-1$.
* Suppose $p\equiv5\pmod6$ and set $b_*=(p+1)/6$. If $b\not\equiv b_*\pmod p$, the intersection is $2W$ plus **one simple closed point of degree $2(p-2)$**. Its field has precisely one place over $p$, with residue degree two and ramification index $p-2$.
* At the exact value $b=b_*$, the intersection is $5W$ plus **one simple closed point of degree $2(p-5)$**. Its field again has one place over $p$, now with residue degree two and ramification index $p-5$.
* If $p\equiv5\pmod6$ and $k=v_p(b-b_*)$ is finite and positive, remove $2W$. There is one local point of degree $2(p-5)$ and six remaining geometric points. If $3\nmid k$ they give one local point with $(e,f)=(3,2)$. If $3\mid k$ they give three local points, each with $(e,f)=(1,2)$. Globally there is just one orbit containing the large local point. If any other rational orbit occurs, the six remaining geometric points constitute a full free permutation orbit. Their common field degree is two or six. Thus these conics cannot supply a minimum between seven and $p-2$.

In the last case the other six geometric points may belong to the same global orbit as the large local point. Under the supplied all-fields relative $abc$ inequality the [coarse linear lower bound for the field degree](../mirimanoff/dominant-factor.md#consequence-for-the-whole-fermat-curve) in particular excludes non-torsion points through degree six for all sufficiently large primes. Consequently for all sufficiently large $p\equiv5\pmod6$, **every $p$-integral member of the pencil has one nonstandard orbit, of degree $2p-4$ except at $b_*$ where it has degree $2p-10$**. Only exclusion through degree six is needed for this inference.

For $b=1/6$ the remaining global splitting question can be [settled unconditionally for every prime](fixed-symmetric-conic.md), including the class $p\equiv1\pmod6$.

## The characteristic-zero contacts

In the chart $Z=-1$ introduce $u=x+y-1$ and $v=xy$. On the conic $v=1+u+bu^2$. Define
$$
 S_0=2,\quad S_1=1+u,\quad S_n=(1+u)S_{n-1}-(1+u+bu^2)S_{n-2},
 \qquad F(u)=S_p-1.
$$
A root of $F$ together with an ordering of the roots of $T^2-(1+u)T+1+u+bu^2$ gives a Fermat point. The inverse sends a point to $u=x+y-1$ and $T=x$. Since $S_p$ is a power sum, $F\equiv u^p\pmod p$ even with $b$ indeterminate. In particular its leading coefficient is a unit at $p$. There is no point at $Z=0$: there $X+Y$ cannot vanish on the conic, and normalizing it to one would make the leading coefficient of $F$ vanish. All roots $u$ reduce to zero. The ordering quadratic has discriminant $-3$ at $u=0$, a unit, so the two geometric sheets are distinct at every point.

For $p\equiv1\pmod6$, the constant and linear coefficients of $F$ are $0,p$. For $p\equiv5\pmod6$, its first two coefficients vanish and
$$
 [u^2]F=p(b-b_*).
$$
At $b=b_*$ the coefficients of degrees three and four also vanish and
$$
 [u^5]F=\frac{p(2p-1)(p-2)(p+1)(p-1)}{3240}.
$$
The valuation of this last expression is exactly one at every prime in question.

Here is one finite proof of the identities. Take the companion matrix $M$ with trace $1+u$ and determinant $1+u+bu^2$, so $S_n=\operatorname{tr}M^n$. At $u=0$ its characteristic polynomial is $T^2-T+1$, hence $M^6-I$ is divisible by $u$. The coefficient of $u^j$ in $S_{6t+h}$ for $h=1,5$ is polynomial in $t$ of degree at most $j$, by expanding $M^h(I+(M^6-I))^t$ through its $j$th binomial term. Its degree in $b$ is at most $\lfloor j/2\rfloor$ because $b$ always appears with $u^2$. Substitution of $b=t+1$ for $h=5$ gives degree at most seven through order five. It suffices to check $0\le t\le7$ there. For the generic first two coefficients check $t=0,1,2$ and $b=0,1$. The [Lean certificate](SymmetricConicJets.lean) evaluates the integer recurrence at all these interpolation points.

## The local fields and their discriminants

In the first three cases divide $F$ by $u^h$ with $h=1,2,5$, respectively. Up to a unit the remainder is Eisenstein of degree $p-h$. Its field over $\mathbb Q_p$ is totally ramified. The ordering quadratic splits over this field for $p\equiv1\pmod6$ and gives the unramified quadratic extension for $p\equiv5\pmod6$, by its separable reduction. This proves the stated multiplicities, degrees and global irreducibility in the two cases with a single local orbit.

For finite $k>0$ consider $F/u^2$. Its constant coefficient has valuation $k+1$. Its next two coefficients have valuation at least $k+1$: they are polynomials in $b$ divisible by $p$, and after dividing by $p$ they vanish at $b_*$. The coefficient at index three has valuation one by the order-five formula and $b\equiv b_*\pmod p$. All coefficients below the unit leading term have positive valuation. The Newton polygon therefore has successive horizontal widths $3,p-5$ with slopes $-k/3,-1/(p-5)$. The second block is a single simple totally ramified point. When $3\nmid k$ the first block likewise gives one totally ramified cubic. When $k=3j$ use $u=p^j z$ and divide out $p^{k+1}$. The initial polynomial for the three points is $A+Bz^3$ with both coefficients nonzero. It has one root over $\mathbb F_p$ and the other two over $\mathbb F_{p^2}$, all simple. Hensel lifting and the ordering quadratic give the local fields in the statement.

Any rational orbit apart from the one containing the large point has size at most six. The latter orbit has degree $>p$ for $p\ge11$, so is unique in that range and is stable under the coordinate permutations. The complementary divisor is also stable. A point fixed projectively by a three-cycle is one of the two standard points or $(1:1:1)$, the latter being off the curve. A transposition fixes a cusp or a point with equal coordinates, which has degree $p$ in the torus by Eisenstein for $T^p-2$. Nonrational cusps have degree $p-1$. The three rational cusps are off $C_b$. Thus every remaining point has trivial stabilizer. If the complementary divisor is nonempty its size is exactly six, and $S_3$ acts simply transitively. Galois acts through the centralizer of the regular permutation action, so all its orbits have the same size dividing six. The residue degree at $p$ forces an even size. In particular points in these small orbits would be non-torsion, since the other torus torsion points have degree $2(p-1)$.

All local fields above are tame. For the product of discriminants of the distinct nonstandard point fields the **exact** valuation at $p$ is $2(p-2)$ when $p\equiv1\pmod6$. For $p\equiv5\pmod6$ it is $2(p-3)$ in the generic case, $2(p-6)$ at $b=b_*$, and $2(p-6)+4\mathbf 1_{3\nmid k}$ at positive finite depth. This counts the different of each local field with its residue degree. The [PARI certificate](check_symmetric_conics.gp) checks local maximal orders independently of the polynomial discriminant.

    gp -fq -s 700M check_symmetric_conics.gp
