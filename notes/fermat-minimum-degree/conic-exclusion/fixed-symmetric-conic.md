# Exact minimum on one symmetric conic for every prime exponent

Let $F_p:X^p+Y^p+Z^p=0$, let $L=X+Y+Z$ and set $C:L^2=6(XY+YZ+ZX)$. For **every prime $p\ge11$**, the intersection consists of the standard conjugate cube-root pair and **a single simple non-torsion closed point**. The exact degree of that point is
$$
 \begin{cases}
  2p-4, &p\equiv5\pmod6,\\
  2p-2, &p\equiv1\pmod6.
 \end{cases}
$$
The standard points each have multiplicity two and one respectively. This computer-assisted proof draft uses no uniform height conjecture, class-number assumption or GRH. It concerns the full intersection with this conic. The minimum on the entire Fermat curve remains a separate question.

At every prime $p\equiv5\pmod6$, this is precisely the fixed parameter $b=1/6$ that lies in the exceptional congruence class of the [symmetric pencil](symmetric-pencil.md). The argument below excludes the remaining six geometric points from splitting off globally, even though they do split off locally at $p$.

## The rational parameter forced by a split

For $p\equiv5\pmod6$ let $m=(p-2)/3$. Here $v_p(1/6-(p+1)/6)=1$. If the residual intersection splits, the pencil calculation gives a nonempty permutation orbit of six points stable under Galois. Normalize each triple to have sum one, which is possible since $L=0$ on this conic only at the two standard points. Its pair sum is $1/6$ and its product $c$ is rational: all permutations have the same product. Write $N_p(c)$ for the sum of the $p$th powers of the roots of $z^3-z^2+z/6-c$. We would have $N_p(c)=0$.

The identity $-\log(1-t+t^2/6-ct^3)=\sum_{n\ge1}N_n(c)t^n/n$ gives
$$
 N_p(c)/p=\sum_{r=0}^m C_r(p)c^{m-r},\qquad
 C_r(T)=\sum_{i+2j=3r+2}\frac{(-1/6)^j}{i!j!}
      \prod_{h=1}^{i+j-1}\left(\frac{T-2}{3}-r+h\right).
$$
The sum is over nonnegative $i,j$. In particular $C_0(T)=T/6$ and $C_1(0)=-1/1620$.

A rational root would make **$M=6pc$ an integer with $|M|\le300p^4$**. Here are the denominator and size arguments.

* At primes away from $6p$ the Newton recurrence has integral coefficients and leading coefficient $p^2/6$ a unit. At $q=2,3$ the coefficient at index $r$ from the top has denominator dividing $6^{\lfloor(3r+2)/2\rfloor}$. Indeed the power sum has integer coefficients in the elementary symmetric functions before specializing the pair sum. If $v_q(c)=-s\le-2$, the term indexed by any $r>0$ has valuation greater than the leading term by at least $sr-\lfloor3r/2\rfloor>0$. Thus $v_q(c)\ge-1$.
* At $p$ the power sum reduces to $1$ by Frobenius, so $c$ must have negative valuation. Its leading coefficient has valuation two, all lower positive-degree coefficients are divisible by $p$, and the constant is a unit. If $v_p(c)\le-2$ the leading term has uniquely least valuation, using $m\ge3$. Hence $v_p(c)=-1$ and $p\nmid M$.
* At $T=p$, the product defining $C_r$ has absolute value at most $p^{i+j-1}$. Thus $|C_r(p)|\le4p^{3r+1}$, using $\sum_{i,j}1/(i!6^jj!)=\exp(7/6)<4$. If $|c|>50p^3$, the ratios of the nonleading terms to the leading term have absolute sum bounded by $24\sum_{r\ge1}50^{-r}<1$. This proves the size bound.

## The same integer to high precision

For $s=9$ or $17$, compute a rational Taylor polynomial $B(T)$ modulo $T^s$ with $B(0)=1/45$ by solving
$$
 B(T)=-\sum_{r=1}^s 6^{r+1} T^{r-1}C_r(T) B(T)^{1-r}\pmod{T^s}.       \tag{1}
$$
The right side has constant term $-36C_1(0)=1/45$ and its dependence on $B$ gains one power of $T$. This determines all coefficients successively. For instance the first three are $1/45,-7/72,1215/4928$. Their signs refer to the cubic with constant term $-c$.

For $p>3s+2$ and $m\ge s+2$, **$M\equiv B(p)\pmod{p^s}$**. Substitute $c=M/(6p)$ in the exact identity, divide by its leading term and multiply by $M$. This gives (1) at $T=p$ before truncation. The coefficients $C_r(p)$ for $r<m$ are $p$-integral because their positive-degree power-sum coefficients are divisible by $p$. At $r=m$ the possible single denominator $p$ is harmless since $m-2\ge s$. For $r\le s$ the polynomial coefficients $C_r(T)$ are integral at $p$ by their factorial formula. The fixed point iteration stays integral with unit constant term and gains one digit on units agreeing modulo $p$. This proves the congruence.

For $p\ge1{,}250{,}000$ use two explicit integer polynomials $P,Q$ in $T,M$ supported on $T^i M^j$ with $i+4j\le12$, $0\le j\le3$. The [coefficient lists](symmetric_relations.json) use increasing $j$ and then increasing $i$. For each polynomial the [exact verifier](symmetric_exception.py) checks
$$
 P(T,B(T))=0\pmod{T^{17}},\qquad
 \sum_{i,j}|P_{ij}|300^j H^{i+4j}<H^{17},\quad H=1{,}250{,}000 .
$$
The same checks hold for $Q$. The second inequality persists with $H$ replaced by any $p\ge H$, since every weighted degree is below seventeen. Consequently $P(p,M),Q(p,M)$ are integers divisible by $p^{17}$ with absolute value strictly below $p^{17}$. Both must vanish. Their resultant in $M$ is a nonzero integer polynomial of degree 36 whose only integer root is zero. This excludes every prime in the range. The verifier computes the resultant and its integer roots from the two supplied rows. Lattice reduction was used to find the rows, and is unnecessary for verification.

For $61<p<H$ use the nine-digit congruence. For each of the 48,284 primes congruent to five modulo six in this interval, the least absolute integer in that residue class exceeds $300p^4$. For the eight primes from 11 through 61 in the same class, the verifier constructs $N_p$ by the cubic recurrence and checks directly that it has no rational root. This finishes the exclusion at all exponents congruent to five modulo six.

## The other congruence class and the order of the coordinates

If $p\equiv1\pmod6$, the parameter $u=x+y-1$ of a nonstandard point generates a degree-$(p-1)$ field by the Eisenstein argument for the pencil. Its ordering quadratic has discriminant $D(u)=u^2/3-2u-3$. It suffices to find one real embedding of this field with $D(u)<0$.

For $0<u<u_0=3+3\sqrt2$, the two quadratic roots are $R e^{\pm i\theta}$ with $R=\sqrt{1+u+u^2/6}>1$. Choose $\theta$ continuously with endpoint values $\pi/3$ and zero. At some interior parameter $\theta=\pi/p$ the power sum is negative. At $u_0$ it exceeds one because the double real root $(1+u_0)/2$ exceeds one. Continuity gives an interior parameter where the power sum equals one, with strictly negative discriminant. The ordering extension is therefore quadratic and the residual orbit has degree $2(p-1)$. More generally the two ordered local factors in the $p\equiv1\pmod6$ pencil fuse over $\mathbb Q$ whenever $-1<b<1/4$ and $b$ is integral at $p$. Indeed $D_b=(1-4b)u^2-2u-3$ is negative at $u=0,1$ and has a positive zero $u_0>1$. The same angular argument applies up to that zero. The same real argument provides a nonstandard point in both exponent classes with coordinate modulus greater than one, proving that the unique residual orbit is non-torsion.

As a uniform consequence, for any rational $b=A/D$ in lowest terms with $D>0$ and $7\max(|A|,D)<p$, the conic $s_2=bL^2$ contributes no non-torsion point of degree at most $p-2$. In the class $p\equiv5\pmod6$ its one nonstandard orbit has degree $2p-4$. Indeed $D$ is a unit at $p$ and $|6A-D|<p$; the exceptional congruence therefore gives $6A=D$, exactly the case treated here. More generally, for every fixed rational $b$ the same conclusions hold for all sufficiently large primes. This last statement includes the reducible geometric member at $b=1/3$.

Lean verifies the [weighted cutoff and integer divisibility lemmas](IntegerContact.lean). A [moving-parameter version](moving-symmetric-conics.md) uses the fifth digit and controls denominators as the conic varies.

Run the integer, power-series and resultant checks with python-flint.

    python symmetric_exception.py
