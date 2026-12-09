# Every rational line at nine prime exponents

Let $F_p$ be the smooth plane curve $X^p+Y^p+Z^p=0$. At the following exponents the minimum degree of a non-torsion point **lying on a rational line** is given by the second row.

| $p$ | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 53 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum on rational lines | 6 | 6 | 12 | 12 | 18 | 24 | 24 | 30 | 48 |

For $p=29,31,37,53$ assume that $\mathbb Q(2^{1/p})$ has odd class number. Stoll verifies these instances under GRH. For the five smaller exponents the argument uses the individual low-degree classifications. This computer-assisted proof draft is independent of the uniform $abc$ assumptions. [Stoll, Proposition 7.4](https://arxiv.org/pdf/1506.04286) · [Previous classifications and sources](../README.md)

More precisely, omit the distinguished line $X+Y+Z=0$, the three coordinate axes and the three tangents at the rational cusps. Every other rational line cuts out one simple non-torsion closed point of degree $p$ if it misses the rational cusps, or $p-1$ if it contains one. Thus $T^p+(1-T)^p+a^p$ is irreducible over $\mathbb Q$ for every rational $a\notin\{0,1,-1\}$ at each listed exponent, under the same hypotheses. Use the line $Z=a(X+Y)$ and remove its simple cusp at infinity. This settles these prime slices of Karapetyan and Hambardzumyan's Question 1.2. [Question 1.2](https://arxiv.org/html/2510.00020v4)

## Reduction to finitely many disks

Write $g=(p-1)/2$. Consider a non-torsion closed point of degree at most $g$ on a rational line. Through this degree at $p=11$ the classification is due to Gross and Rohrlich. Through the [verified degrees at 13](../thirteen/sextic-orbits.md), [17](../seventeen/), [19](../nineteen/), [23](../twentythree/) and [29 through 53](../twentynine/higher-divisors.md), every such point, if present, is a full pullback under coordinate permutations. The higher-degree computations needed here are degrees 14–15 at 31, 16–18 at 37 and 16–26 at 53. [Gross and Rohrlich](https://doi.org/10.1007/BF01403161)

Normalize the line equation to have primitive integral coefficients. Its reduction modulo two is a line, and its intersection with the Fermat curve is a divisor of degree $p$. Indeed the Fermat curve has smooth geometrically integral reduction at two, so the line is not a component. A rational subdivisor of the characteristic-zero intersection specializes to a Frobenius-stable subdivisor with the same degree. This follows by specializing it and its effective complement in the proper symmetric powers and adding. The seven binary lines have three permutation orbits, represented by coefficient vectors $(1,0,0),(1,1,0),(1,1,1)$.

The verifier factors the binary line restriction, includes its root at infinity, and enumerates all choices of multiplicity up to the available multiplicity at each Frobenius orbit. If the orbit degrees and multiplicities are $(n_i,m_i)$, the count in degree $d$ is checked against the coefficient of $t^d$ in $\prod_i(1+t^{n_i}+\cdots+t^{m_i n_i})$. Each divisor goes through the same shallow and deep logarithm tests as in the [symmetric-power proof](../twentynine/higher-divisors.md). Every disk is excluded, forces a cusp, or gives a reference divisor or a full permutation pullback with standard padding. The reference and padding cases consist of cusps or the standard quadratic orbit unless a full permutation fiber is present. Consequently a single non-torsion closed point in the tested range has permutation-invariant support.

Such a support contains at least two distinct points and spans a unique line if collinear. The line must then be invariant under $S_3$. A nonzero linear equation for it affords a one-dimensional character. The trivial character gives $X+Y+Z$, and no nonzero form changes sign under every transposition. Thus the distinguished line is the only possibility.

## Recovering the complete line section

A nonrational cusp and one of its distinct conjugates determine a coordinate axis. Every other torus torsion point besides the standard pair has coordinates generating a field containing both a primitive cube root and a primitive $p$th root, hence has degree at least $2(p-1)>p$. This follows by taking $p$th powers of the two ratios to the third coordinate. These are the two primitive cube roots because they have modulus one and sum to $-1$. The two standard points determine the distinguished line. Two rational cusps likewise determine it. A rational cusp is simple except on its tangent, whose entire section is that cusp with multiplicity $p$.

On the remaining lines the non-torsion residual divisor has degree $p$ or $p-1$. If it has two closed constituents counting multiplicity, one has degree at most $g$, which the previous argument excludes. On an axis all points are cusps. On the distinguished line one cusp is at infinity, and in the affine coordinate $T$ the known factors are $T(T-1)(T^2-T+1)^m$, where $m=2$ for $p\equiv1\pmod6$ and $m=1$ otherwise. Exact factorization over $\mathbb Q$ of the residual polynomial gives one simple irreducible factor of the displayed degree in all nine cases. This proves the table. The minimum on the whole curve at $p=29,31,37,53$ still requires controlling points whose conjugates span the plane.

Run the [verifier](check_sections.py) with python-flint in the environment used by the [symmetric-power sieve](../twentynine/). Each invocation initializes a fresh finite-field and logarithm cache.

```sh
for p in 11 13 17 19 23 29 31 37 53; do
  python check_sections.py "$p" || exit 1
done
```
