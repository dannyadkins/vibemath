# A fourth moment for lifting permutation symmetry

**Research draft.** Let $p=2g+1\ge29$ be a regular prime. On the Fermat curve $X^p+Y^p+Z^p=0$ we obtain the following extension of [permutation symmetry in characteristic zero](orbit-lift.md).

**Theorem.** For every noncuspidal closed point of degree
$$
                             d\le g+7=(p+13)/2
$$
the Galois orbit contains every permutation of the point. Outside the standard pair the reduction includes a nonstandard node, $6\mid d$, and the point field has a subgroup of automorphisms isomorphic to $S_3$. In particular the lower bound for the non-torsion degree becomes $\min(g+8,6f)$ where $f$ is the least irreducible factor degree of [$T_p$](moments.md#one-variable-for-each-geometric-orbit) over $\mathbb F_p$.

We also give a test through $p-6$ in terms of the reductions alone. For instance, permutation symmetry holds through $\min(g+19,p-6)$ if there are at least 42 noncuspidal reductions counted with multiplicities and the sixth-root nodes outside the prime field have multiplicity at most seven. The latter proviso is empty at split primes.

This proof uses [symmetry in reduction](../cyclotomic-reduction/exponent-orbits.md) and the four logarithm equations $W_{-3}=W_{-1}=W_0=W_1=0$, available in the [plane argument](homogeneous.md) or from [the cyclic quotient calculations](bernoulli.md). It needs no arithmetic orbit rank computation. The geometric and arithmetic arguments require independent review.

## A comparison in terms of the reductions

Let $D$ be the orbit divisor of the closed point, $d\le p-6$. Let $A\ge B\ge C$ be the cusp counts, $K=A+B+C$, and $M=d-K$. For each occupied torus node $x$ write $s_x$ for its multiplicity. By symmetry in reduction every such multiplicity is at most $g$, since the smallest orbit has size two. Define
$$
 T=\sum_{x\in\mathbb F_p}(s_x-6)_+
      +\sum_{x\notin\mathbb F_p}(2s_x-7)_+,\quad
 E=\sum_{x\notin\mathbb F_p}(s_x-7)_+,\qquad T\le M+E .
$$
Here $v_+=\max(v,0)$, and only torus nodes are in the sums. For a coordinate permutation $\sigma$ let $a,b,c$ be the three componentwise maxima of the cusp counts for $D$ and $\sigma D$. The following test suffices for $\sigma D=D$.
$$
              2+(a-3)_++(b-3)_++(c-3)_++T < p-2.                           \tag{115}
$$
In particular if $\sigma$ is a transposition swapping cusps whose sizes differ by $e$, a sufficient condition is $d+e+E<p-4$, since $a+b+c=K+e$.

Pad both divisors with rational cusp centers to the same reduction as in [the earlier comparison](orbit-lift.md#two-divisors-with-the-same-noncuspidal-reductions). Their difference gives a rational Jacobian class. Unless the padded divisors are identical take the [first differing coefficient level](rigidity.md#the-first-differing-digit) $n$. The torus calculations apply directly. At any cusp of size $s$ the Newton power sums for the difference satisfy (108), including when neither comparison consists of centers there. For $j\ge p-1$ the same tail bound uses only $s\le p-2$. For $1\le j<p-1$ a surviving difference term at weight $i+pj$ contains exactly $j+1$ factors, because $i+pj>js$ and the integral loses $j$ digits. The differing factor has valuation exactly $n$ and the others have valuation one. If $m$ is the largest index at that cusp attaining valuation $n$ in the difference, then
$$
                        i+pj\le m+sj,\qquad i+j<m,\qquad m\ge7 .
$$
Here $s\le p-6$. If no index attains $n$ the cusp has no contribution. Thus even after padding, each correction has lower order than a compulsory ordinary term at its own cusp.

Use $W_{-3}$ as a rational function of $u$ by [(22) and (23)](poles.md#the-five-sets-of-columns).

* A cusp of size $s$ costs $(s-3)_+$ poles in addition to the allowance of two degrees at infinity. In the two finite charts this is the pole of $X_s,Y_s$, and in the third the polynomial degree is $s-1$. All terms from the finite cusps grow at most quadratically at infinity. A correction multiplies the ordinary term of index $i$ by a scalar times a linear polynomial to power $j$ in the local quotient parameter, so the preceding strict bound applies at that cusp. In the finite charts these factors are bounded at infinity.
* At a torus node the column of index $0\le r<s_x$ is $(u-x^p)^r B_{r-3}(x;u)$. For $r\le2$ this is polynomial of degree at most two, by [backward integration](bernoulli.md#more-nonsplit-clusters). Outside the prime field all $r\ge3$ have distinct positive orders $2r-5$. The term $r=3$ uses $B_0$ directly. Every column grows at most quadratically at infinity.
* At a prime-field node $r=3$ vanishes. At $r=4,5$ the numerator includes $r+1$ copies of $u-x$, exceeding the maximum denominator exponent $2r-5$. Hence the rational expression agrees with the original zero at $u=x$ too. For $s_x\ge7$ omit $u=x$ temporarily. At $r=6$ the rational expression takes value $5!![x(1-x)]^3\ne0$ there, whereas the original column is zero. For $r>6$ the pole order is $r-6$. This gives cost $(s_x-6)_+$ including any omitted parameter.

By (115) the rational function vanishes identically. Descending the distinct positive orders and the degrees above two at infinity leaves only cusp indices at most three and no corrections. Restoring the omitted evaluations kills the index-six terms by their jumps. At prime-field nodes at most six terms remain and elsewhere at most three.

Now use [$W_{-1}$](orbit-lift.md#two-divisors-with-the-same-noncuspidal-reductions). The capped torus costs are at most the corresponding original sizes $s_x$. The cusp costs sum to at most $\min(6,2K)$, so the total is at most $M+K+3\le p-3$. The identity and restoration leave only cusp indices one, prime-field indices zero and one, and other torus indices zero. Finally $W_0$ costs at most $M+2<p-2$. The [middle equation](rigidity.md#removing-and-restoring-the-prime-field-nodes) kills everything, a contradiction. Thus the padded divisors agree. Removing the actual cusp centers proves the assertion for the original divisors.

The same comparison works with the actual standard centers in place of $\sigma D$ whenever all reductions are standard, using $a,b,c=A,B,C$ without padding. Equality then forces support on the standard centers.

## Large orbits

Suppose there is a nonstandard reduction. Away from the standard pair the only possible orbit of size less than six is the triple with two equal coordinates. This orbit lies in the prime field and every transposition fixes one of its members. If a nonprime-field node other than the pair has $s_x\ge8$, the six nodes of its orbit together contribute at least 42 to $M-E$. In particular if $M\ge42$ and the pair outside the prime field has size at most seven per member, $M-E\ge42$ whether or not there is such a large node. Then
$$
              2+K+e+T\le 2+2d-42<p-2\qquad(d\le g+19).
$$
This proves the extension under the indicated hypotheses. More generally for $d\le p-6$, if every nonprime-field node has size at most seven, the two inequalities $d+A-B<p-4$ and $d+B-C<p-4$ suffice since those two transpositions generate $S_3$.

## The unconditional count within the regular-prime argument

Now take $d\le g+7$, so $d\le p-6$. Continue to assume some reduction is nonstandard. There is a potentially exceptional situation where the only nonstandard orbit is the equal-coordinate triple with multiplicity one and $T=0$. In this situation take the cheaper of the transpositions just used. Then $3e\le K$ since $A\ge B\ge C$, and $K\le g+4$. Consequently $2+K+e<p-2$. By (115) this transposition preserves $D$. It must fix the single geometric point lying over its fixed member of the triple. But no transposition fixes a noncuspidal point of degree less than $p$ in characteristic zero, by Eisenstein at two as in [the field argument](orbit-lift.md#consequences-for-the-point-field). This situation cannot occur.

In all other cases
$$
                  2M-T\ge12,\qquad T>0\ \Longrightarrow\ 2M-T\ge18 .
$$
Indeed a six-element orbit contributes at least 12 to the saving, and at least 18 if it costs anything. The equal-coordinate triple contributes at least six, at least 12 if the common size is at least two, and at least 18 if its cost is positive. If only the pair has positive cost its saving is at least 14, in addition to the nonstandard orbit. Each claim follows by substitution in $T$.

The three padded cusp costs sum to at most $2(K-3)_+$ by bounding each maximum by the sum of the two positive parts, then summing separately for each divisor. Thus for every permutation
$$
                       2+2(K-3)_++T<p-2.
$$
For $K\ge3$ the left side is at most $2d-16\le2g-2$. For $K<3$ use the second saving bound or $T=0$. This proves the desired invariance. The free action, field automorphisms and the bound involving $f$ now follow from [the point-field argument](orbit-lift.md#consequences-for-the-point-field).

## The standard case without any rank tables

If all reductions are standard, use (115) with the actual centers. The cusp cost excluding the two degrees at infinity is $(A-3)_++(B-3)_++(C-3)_+$. For the split pair the torus cost is at most $M$. For the nonsplit pair it is $2(2h-7)_+$ with $h$ its multiplicity per member. If $h\le3$ this costs zero. In all these cases (115) suffices since $d+2<p-2$.

In the remaining nonsplit case we may replace $h$ by the effective length, one plus the largest index surviving on the pair at the first differing digit, setting it to zero for no surviving indices. The two sides have equal effective length by Frobenius. If (115) still fails then $h\ge4$. Put
$$
          m=3+(A-3)_++(B-3)_++(C-3)_+,\qquad q=m+4h-13-p .
$$
The failure gives $q\ge0$. Since $K+2h\le g+7$ we have $q\le3-2K+(K-3)_+$. Thus $K\le1$, $m=3$, and $q$ is odd, either one or three. Put $b=h-4$, so $4b=p+q-6$ and $b\ge6$.

Use [the two ends of the fourth moment, (76)–(79)](edges.md#the-quotient), with $b$ in place of the index there. There is a polynomial $Q$ of degree $q$ with $Q(0)\ne0$. Both $Q/(1-Z^3)$ and the corresponding reversed expression must satisfy (79) after normalizing the constant to one. In particular both coefficients of $Z$ are zero. This is impossible for $q=1$. For $q=3$ it gives $Q=a+cZ^3$ with $ac\ne0$. Now $b=-3/4$ in the residue field. Both third coefficients must be
$$
                     -\frac{(b-2)(b-3)}{5(2b-1)}=\frac{33}{40}.
$$
Thus $40(a+c)=33a=33c$. For $p\ge29$ we obtain $a=c$ and $p=47$.

At 47 we have $b=11$, and the normalized coefficients at positions three, six, nine are all two. The four ratios $R_{11,1},R_{11,2},R_{11,3},R_{8,1}$ of (78) are respectively $2,25,24,9$ modulo 47. The ninth coefficient required by (79) is $24+(2-25)9=5\bmod47$, a contradiction. This excludes every first difference and hence gives the standard-case assertion. In particular the argument only uses the short expansions from that note.

## Verification

[FourthMomentLift.lean](FourthMomentLift.lean) checks the column cost bounds, the large-orbit saving, the two-divisor cusp correction bound, the remaining budgets, and the cubic elimination. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/FourthMomentLift.lean` from `notes/uniform-fermat/lean`. To reproduce the four residues from (78) with python-flint in this directory run

```python
from edges import columns
M = columns(11)
def mod47(x):
    return int(x.numerator) * pow(int(x.denominator), -1, 47) % 47
assert [mod47(M[j][i]) for j,i in [(0,3),(0,6),(0,9),(3,9)]] == [2,25,24,9]
```

The arithmetic descent, local analytic and geometric arguments and this short series calculation remain outside Lean. The theorem is a restriction on low-degree points. It does not exclude all nonstandard orbits of low degree or determine the general minimum.
