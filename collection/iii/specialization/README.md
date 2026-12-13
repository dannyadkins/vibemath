# Specialization on arithmetic curves

[Paper · 24 pages](all.pdf) · [Source](all.tex) · [Lean checks](#reproducing-the-checks) · [Collection](../../)

A family of abelian varieties has a Galois action on torsion of every order. How much of that action can disappear when a parameter is replaced by an algebraic point? The question involves both the image at each prime and the relations between different primes.

[Theorem 4](all.pdf#page=2) treats **every fixed abelian scheme over a smooth geometrically connected curve over a number field** $k$, allowing constant factors. Fix $d$. There is one exceptional set among points of degree at most $d$. At multiplicative height at most $X$ it contains $O_{d,\epsilon}(X^\epsilon)$ points for every $\epsilon>0$, with the family and height fixed. At every other point $x$, the bounds hold for **every** extension $L/k(x)$ of total degree $[L:k]\le d$.

Let $\Gamma$ and $\Delta$ be the arithmetic and geometric images of the family on the full product of Tate modules. Write $H$ for the image over $L$ and $H'$ for its closed commutator. The general bounds as $d$ grows are

$$
 [\Gamma:H]\le d^{3+o(1)},\qquad
 [\Delta:\Delta\cap H']\le d^{2+o(1)},\qquad
 \Delta(m)\subset H'\quad\text{for some }m\ll d^2\log^{2a}(2d).
$$

Here $\Delta(m)$ is the kernel on the given lattices modulo $m$. The constants and $a$ depend on the family and $k$. These indices compare a specialization with its family. They do not assert openness in an arbitrary Mumford–Tate group. The proof uses no December comparison hypothesis.

## What changes with the primes?

| Prime set | Exceptional set | Upper bound for the arithmetic index |
|---|---|---|
| One prescribed prime | Finite, depending on $d$ and the prime | $O(d)$ |
| Prescribed finite $T$ | Finite, depending on $d,T$ | $O(d\log^a(2d))$, or $O(d)$ for elliptic schemes |
| All primes together | One sparse set for each $d$, possibly infinite | $d^{3+o(1)}$ |

In the first two rows the constants are independent of the chosen primes. For elliptic schemes the geometric commutator index and level have sharp bounds of orders $d^2(\log\log(3d))^2$ and $d\log\log(3d)$, respectively, even allowing the sparse deletion. The proof leaves the sharp order of the general arithmetic index open.

[Theorem 5](all.pdf#page=2) gives an absolute statement. Outside one sparse set of $j$-invariants for each $d$, for every non-CM elliptic curve over every field of absolute degree at most $d$, the product of primes $p\ge5$ where the residual image fails to contain $\mathrm{SL}_2(\mathbb F_p)$ is at most $1600d/7$. A restricted determinant alone does not qualify a prime for this product.

## Checking the proof

1. [Pages 3–7](all.pdf#page=3) estimate the gonality of covers arising from a fixed congruence test. The degree of the field of the geometric component reduces the remaining degree budget for the points. One fixed prime then gives the required generic Mumford–Tate group outside a finite set.
2. [Pages 8–13](all.pdf#page=8) record failure of the linear span on a graph of an isogeny quotient. Bounded-degree graphs would force stability of the very subgroup used to define the quotient. Exchanging representations with matching Hodge gradings detects a second failure, a proper Lie algebra with the same commutant.
3. [Pages 13–19](all.pdf#page=13) track Frobenius through a permutation of conjugates. One simultaneous torus tests all moving factors in the chosen slot. A characteristic polynomial divisibility test excludes a hidden relation with the constant part. The integral lift starts over the simply connected residual image.
4. [Pages 19–23](all.pdf#page=19) replace the preliminary bound by one fixed test with the **same commutator**. This makes the final constants independent of the counting exponent. The lower bounds use covers with points rational over the actual residue fields.

The three supporting papers supply [commutator estimates](../commutators/), [the graph count and integral monodromy](../sparse-orders/) and [the determinant and reduction arguments](../frobenius/). The references in the PDF link to fixed editions.

## Reproducing the checks

In this directory run `tectonic --untrusted all.tex` and `python3 -B check.py`. The [finite examples](check.py) test 7,560 perturbed commutators and 1,920 pairs congruent to scalars, and illustrate the graph and divisibility obstructions.

From the repository root with the [pinned Lean environment](../../../notes/abelian-varieties/verification/) installed, run

```sh
cd notes/abelian-varieties/verification
lake env bash ../../../collection/iii/specialization/replay.sh
```

[Curves.lean](Curves.lean) checks commutator lifting from a finite test, linear factorization through a projection given a section on its range, and the depth inequalities. [Intersection.lean](Intersection.lean) checks that a compact group mapping onto a perfect group still maps onto it from the common kernel of nested finite $p$-group tests with closed kernels, under the continuity and separation conditions there. The [script](replay.sh) compiles both modules, prints the theorem axioms and replays the proofs with `leanchecker`. The geometric, arithmetic and analytic arguments remain written proofs.

Danny Adkins directs the project. OpenAI Codex developed the arguments, manuscript and checks.
