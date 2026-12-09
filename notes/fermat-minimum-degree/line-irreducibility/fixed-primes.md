# Every rational line for every prime exponent from 11 through 59

Let $F_p$ be the smooth plane curve $X^p+Y^p+Z^p=0$. At the following exponents the minimum degree of a non-torsion point **lying on a rational line** is given by the second row.

| $p$ | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 41 | 43 | 47 | 53 | 59 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum on rational lines | 6 | 6 | 12 | 12 | 18 | 24 | 24 | 30 | 36 | 36 | 42 | 48 | 54 |

For $p\ge29$ in the table assume that $\mathbb Q(2^{1/p})$ has odd class number. Stoll verifies these instances under GRH. For the five smaller exponents the argument uses the individual low-degree classifications. This computer-assisted proof draft is independent of the uniform $abc$ assumptions. [Stoll, Proposition 7.4](https://arxiv.org/pdf/1506.04286) · [Previous classifications and sources](../README.md)

More precisely, omit the distinguished line $X+Y+Z=0$, the three coordinate axes and the three tangents at the rational cusps. Every other rational line cuts out one simple non-torsion closed point of degree $p$ if it misses the rational cusps, or $p-1$ if it contains one. Thus $T^p+(1-T)^p+a^p$ is irreducible over $\mathbb Q$ for every rational $a\notin\{0,1,-1\}$ at each listed exponent, under the same hypotheses. Use the line $Z=a(X+Y)$ and remove its simple cusp at infinity. This settles these prime slices of Karapetyan and Hambardzumyan's Question 1.2. [Question 1.2](https://arxiv.org/html/2510.00020v4)

## Reduction to finitely many disks

Write $g=(p-1)/2$. Consider a non-torsion closed point of degree at most $g$ on a rational line. Through this degree at $p=11$ the classification is due to Gross and Rohrlich. Through the [verified degrees at 13](../thirteen/sextic-orbits.md), [17](../seventeen/), [19](../nineteen/), [23](../twentythree/) and [29 through 59](../twentynine/higher-divisors.md), every such point, if present, is a full pullback under coordinate permutations. The higher-degree computations needed here are all degrees from the endpoint of the previous classification up to $g$. [Gross and Rohrlich](https://doi.org/10.1007/BF01403161)

Normalize the line equation to have primitive integral coefficients. Its reduction modulo two is a line, and its intersection with the Fermat curve is a divisor of degree $p$. Indeed the Fermat curve has smooth geometrically integral reduction at two, so the line is not a component. A rational subdivisor of the characteristic-zero intersection specializes to a Frobenius-stable subdivisor with the same degree. This follows by specializing it and its effective complement in the proper symmetric powers and adding. The seven binary lines have three permutation orbits, represented by coefficient vectors $(1,0,0),(1,1,0),(1,1,1)$.

The verifier factors the binary line restriction, includes its root at infinity, and enumerates all choices of multiplicity up to the available multiplicity at each Frobenius orbit. If the orbit degrees and multiplicities are $(n_i,m_i)$, the count in degree $d$ is checked against the coefficient of $t^d$ in $\prod_i(1+t^{n_i}+\cdots+t^{m_i n_i})$. Each divisor goes through the same shallow and deep logarithm tests as in the [symmetric-power proof](../twentynine/higher-divisors.md). Every disk is excluded, forces a cusp, or gives a reference divisor or a full permutation pullback with standard padding. The reference and padding cases consist of cusps or the standard quadratic orbit unless a full permutation fiber is present. Consequently a single non-torsion closed point in the tested range has permutation-invariant support.

Such a support contains at least two distinct points and spans a unique line if collinear. The line must then be invariant under $S_3$. A nonzero linear equation for it affords a one-dimensional character. The trivial character gives $X+Y+Z$, and no nonzero form changes sign under every transposition. Thus the distinguished line is the only possibility. The [Lean proof by subtracting permuted line equations](PermutationLine.lean) checks this step and the small-constituent degree test below.

## Axis specializations at 41, 43 and 47

A line that reduces to $X=0$ cuts the special fiber in a simple rational cusp and simple Frobenius orbits of primitive $p$th roots. The orders of two are $20,14,23$ at $p=41,43,47$, respectively. Consequently the only additional degrees at 43 are 14 and 15. The projection with unit denominator and vanishing numerator maps the entire divisor to the same finite cusp residue on $H$. At both shallow and deep digits the projected log matrix there has rank $d$ for each of these degrees. Its local divisor is therefore exactly $d$ copies of the cusp. This forces an actual Fermat cusp. At 47 only degree 23 remains. The projection with denominator $X$ sends all support to infinity. The shallow and deep matrices have rank 12, leaving precisely the eleven parameters of the complete hyperelliptic fibers plus one copy of infinity. Fitting these parameters at every depth forces an actual cusp once more. The argument is the [single-projection lifting proof](../twentynine/higher-divisors.md#a-test-on-a-single-hyperelliptic-projection), with the matrices tested against the explicit unit characters.

At 41 only degree twenty is possible, and its reduction consists of one whole orbit of twenty primitive roots. Write $X=aY+bZ$ over $\mathbb Z_2$ with $a,b$ even, and omit the axis itself. Put $s=\min(v_2(a),v_2(b))\ge1$. On the chart $Z=1$ each point of the divisor has $y=-\zeta+O(2^{41s})$ with $\zeta$ running through one Frobenius orbit of 41st roots of unity. Indeed $y^{41}=-1-(ay+b)^{41}$ and the derivative of the 41st-power map is a unit at these residues. Each lift is unramified by the simple-root criterion. In the finite projection $t=-xy$ we have $t=b\zeta-a\zeta^2+O(2^{42s})$.

Let $\eta$ be the sum of this orbit of roots, $\eta'$ the other orbit sum. Doubling permutes each orbit, while cubing interchanges them. Also $\eta+\eta'=-1$ and $\eta\eta'=-10$. The latter follows by counting sums of an exponent in each of the two cosets modulo 41. Zero never occurs and each nonzero exponent occurs ten times, as the verifier checks. Thus $v_2(\eta)\le1$ and $\eta-\eta'$ is odd.

Write $L_i$ for the trace of the integral of $t^{i-1}dt/\sqrt{1+4t^{41}}$ from the finite cusp, choosing the square root with constant term one. Changing sheets changes all signs and has no effect on the argument. Up to errors of valuation strictly greater than $2s$ its first two coordinates are
$$
 L_1=(b-a)\eta,\qquad L_2=\eta(b-a)^2/2+ab(\eta-\eta').
$$
The convergent integral has leading term $t^i/i$. Subsequent terms have the form $(-1)^n\binom{2n}{n}t^{i+41n}/(i+41n)$, of valuation greater than $2s$. If $a,b$ have unequal valuation then $v_2(L_1)\le s+1\le2s$. At equal valuation the second summand in $L_2$ has valuation exactly $2s$ and the first has larger valuation. Thus the leading nonzero log digit occurs at depth at most $2s$. For $1\le i\le20$ outside $1,2,4$, we have $is-v_2(i)>2s$. The digit is therefore nonzero and supported on $e_1,e_2,e_4$. The three columns of the global unit test on these indices are independent. This excludes the degree-twenty orbit on every line in this disk.

## The two high-degree line factors at 59

For the distinguished binary line the restriction has one cusp at infinity and finite factors of degrees $1,1,2,27,27$, all simple. The two high-degree factors are interchanged by $T\mapsto T+1$. A divisor of degree 16 through 29 on this section must contain exactly one of those factors. The [large-orbit check](large_orbit.py) works in the degree-27 field with the first factor as modulus. Its two residue roots for the two factors are $T$ and $T+1$, respectively. It tests the reference log offset against the span of the shallow columns for every allowable choice of additional small places. All offsets are excluded. On the binary cusp tangent the extra square-ideal relation in the [unit certificate](../twentynine/virtual_units.json) supplies injective shallow and deep matrices through degree 29. The binary axis has an orbit of degree 58 and a single rational cusp.

## Recovering the complete line section

A nonrational cusp and one of its distinct conjugates determine a coordinate axis. Every other torus torsion point besides the standard pair has coordinates generating a field containing both a primitive cube root and a primitive $p$th root, hence has degree at least $2(p-1)>p$. This follows by taking $p$th powers of the two ratios to the third coordinate. These are the two primitive cube roots because they have modulus one and sum to $-1$. The two standard points determine the distinguished line. Two rational cusps likewise determine it. A rational cusp is simple except on its tangent, whose entire section is that cusp with multiplicity $p$.

On the remaining lines the non-torsion residual divisor has degree $p$ or $p-1$. If it has two closed constituents counting multiplicity, one has degree at most $g$, which the previous argument excludes. On an axis all points are cusps. On the distinguished line one cusp is at infinity, and in the affine coordinate $T$ the known factors are $T(T-1)(T^2-T+1)^m$, where $m=2$ for $p\equiv1\pmod6$ and $m=1$ otherwise. Exact factorization over $\mathbb Q$ of the residual polynomial gives one simple irreducible factor of the displayed degree in all thirteen cases. This proves the table. The minimum on the whole curve at the listed primes $p\ge29$ still requires controlling points whose conjugates span the plane.

Run the [verifier](check_sections.py) with python-flint in the environment used by the [symmetric-power sieve](../twentynine/). Each invocation initializes a fresh finite-field and logarithm cache.

```sh
for p in 11 13 17 19 23 29 31 37 41 43 47 53 59; do
  python check_sections.py "$p" || exit 1
done
```
