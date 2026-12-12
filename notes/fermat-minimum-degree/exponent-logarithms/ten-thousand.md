# Non-torsion Fermat points at the 1,225 primes below 10,000 from 11

**Computer-assisted proof draft.** The arithmetic geometry and $p$-adic comparison arguments require independent review. Parts of the algebra are checked in Lean. The result as a whole is not a Lean theorem. It uses no new height or effective finiteness conjecture.

Let $p$ be prime, $11\le p<10000$. On $X^p+Y^p+Z^p=0$ over $\mathbb Q$ consider the degree of a closed point, equivalently the size of a Galois orbit. The minimum for a point with nonzero coordinates and at least one coordinate ratio of infinite multiplicative order is
$$
 \boxed{\displaystyle
      D(p)=\begin{cases}
                p-5 & p\equiv5\pmod6,\\
                p-7 & p\equiv1\pmod6 .
            \end{cases}}
$$
In fact the list of closed points of degree at most $p-2$ consists of the three rational cusps, the degree-two point given by $(w,1-w,-1)$ with $w^2-w+1=0$, and **one** point of degree $D(p)$. All lie on $X+Y+Z=0$. Every point of degree exactly $p-1$ is the residual intersection with a rational line through a rational cusp after removing that cusp.

## How the arguments fit together

1. Intersect with the line. In the chart $(x,1-x,-1)$ the nonconstant equation is $x^p+(1-x)^p-1=0$. At the two sixth roots the multiplicity is one for $p\equiv5$ and two for $p\equiv1$ modulo six. Each rational cusp has multiplicity one. Removing those contributions leaves the rational divisor $H$ of degree in the box. The [line calculation](rigidity.md#comparing-with-the-distinguished-line) also shows that no further point on the line has both ratios roots of unity.
2. A torus orbit of degree at most $p-2$ reduces at $p$ to a multiset on the line. Away from the cusps the reduced parameter satisfies $\ell(x)=\sum_{a=1}^{p-1}x^a/a=0$. Use [permutation symmetry](irregular-table.md), the [global unit equations](lifted.md) and the [projected orbit calculation](arithmetic.md) at that exponent. The arithmetic inputs include the verified Vandiver range of [Hart, Harvey and Ong](https://arxiv.org/pdf/1605.02398#page=1). The test uses (95), selected nonexceptional rows (96), and the rank difference (104). It does not require the cup product test at irregular indices.
3. Outside the cusps and the sixth-root pair, the only possible reductions are the empty multiset or the full reduction of $H$. Indeed proportionality modulo $p$ suffices. A simple orbit of size at least six gives a multiplier $a$ with $6a<p$. All the required multiplicities are then $a$ or $2a$, without wrapping, and $2\deg H>p-2$. Applied to any nonempty rational subdivisor of $H$ this already proves irreducibility.
4. Compare with the rational divisor having the same reductions, made from the cusp centers, the sixth-root pair and, in the second case, $H$. The [lifting lemma](rigidity.md) gives equality whenever $H$ occurs or $p\equiv1\bmod6$. In particular one must treat double roots in the prime field separately in the logarithm comparison. For $p\equiv5\bmod6$ with only standard reductions, use the same lemma if each sixth root has count at most one. For larger counts use the [first three equations at every parameter](arithmetic.md#the-depth-bound-at-all-quotient-parameters) and the nonsplit matrices below. They kill the first differing logarithm digit.
5. A closed point has a single orbit, so the comparison divisor must itself be one of the stated closed points. Points with a zero coordinate other than the rational cusps have degree $p-1$. This proves the classification and the minimum, subject to the cited draft arguments and numerical tests.
6. At degree $p-1$ use [the pencil comparison](pencil.md). It treats a single totally ramified cusp orbit separately, using the absence of a triple root at permissible slopes. The pencil matrices supply both the extra degree and the nonsplit lifting argument for the lower degrees.

## Coverage and replay

| Input | Exponents | What is checked |
|---|---:|---|
| [Arithmetic](arithmetic.txt) | 1,225 | Orbit rank deficit zero and depth tests successful |
| [Split lifting](rigidity.md#comparing-with-the-distinguished-line) | 610 | Pole argument with no additional matrix |
| [Nonsplit lifting](pencil.txt) | 615 | Pencil matrices and 2,844,342 prefix tests |
| [Cusp slopes](slope.txt) | 1,225 | 5,733,929 polynomials and no triple roots at allowed residues |
| [Additional nonsplit lifting](wide.txt) | 493 | Earlier matrices through 7691 and 1,767,226 prefix tests |

The [pencil implication](rigidity.md#using-the-degree-p--1-tests) through degree $p-2$ needs no test on slopes. The two nonsplit tables overlap through 7691.

Run `python range_check.py` with python-flint and assertions enabled. This [cross-check](range_check.py) enumerates the primes by trial division, joins the records, checks the dimension and success fields and recomputes the entire list of exceptional depths by a different formula from the exponential series in `arithmetic.py`. For even $2\le i<p-1$ it uses
$$
     \sum_{a=1}^{p-1} a^i\,\frac{a^{p-1}-1}{p}=-B_i/i\pmod p .
$$
Indeed $\sum_{a=1}^{p-1}\omega(a)^i=0$ for the Teichmüller lift $\omega(a)\equiv a^p\bmod p^2$, and $\sum a^i\equiv pB_i\bmod p^2$ by Faulhaber's formula. Expand $a^{pi}$ to first order. The even Fourier transform uses a primitive root and $2uv=(u+v)^2-u^2-v^2$ to compute all entries by one polynomial multiplication. The check covers all 631 exceptional depths at the 497 irregular primes.

This is a coverage audit. For the actual matrix calculations use the [arithmetic replay](arithmetic.md#verification) or [two-operator replay](two-operators.md), the [nonsplit replays](rigidity.md#verification) and the [slope calculation](pencil.md#direct-evaluation-at-the-slopes), including the checks against direct summation. The general minimum remains unresolved.
