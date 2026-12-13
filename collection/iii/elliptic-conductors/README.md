# Sharp multiplicity bounds for elliptic conductors from truncated Vojta

[Paper · 7 pages](conductors.pdf) · [Source](conductors.tex) · [Weighted deletion in Lean](Deletion.lean) · [Arithmetic checks](checks.py) · [Collection](../../)

How many elliptic curves share a conductor? Fix a number field $k$ and count curves up to $k$-isomorphism. Under the stated case of truncated Vojta, the upper bound for squarefree conductor is a constant depending only on $k$. For a general conductor the number $a$ of additive primes controls the answer. The number of multiplicative primes can be arbitrarily large.

**Hypothesis.** The input is the [rational-point inequality on page 2](conductors.pdf#page=2), an instance of truncated Vojta on a power of the projective line with the three coordinate boundaries $0,1,\infty$. A place counts once even when several coordinates meet the boundary. The paper treats [OpenAI, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) as an external hypothesis.

| Prescribed data | Upper bound | Input |
|---|---|---|
| Squarefree conductor | $O_k(1)$ | Seven factors |
| Any conductor | $O_k(5^a)$ | 37 factors |
| Any conductor, excluding $j=0,1728$ | $O_k(2^a)$ | 37 factors |
| Good reduction outside $s$ prescribed places | $O_k(6^s)$ | 37 factors |

[The constructions on pages 5–6](conductors.pdf#page=5) show unconditionally that the three exponential bases are optimal. With the inequality in every power, [Corollaries 5 and 6](conductors.pdf#page=6) give subexponential bounds for distinct $j$-invariants and for solutions of the two-variable $S$-unit equation with arbitrary nonzero coefficients. The ground field stays fixed.

For squarefree conductors over the rationals, page 5 gives an explicit reduction to one exceptional polynomial and one additive constant. No numerical value for either is claimed.

## Checking the proof

1. **A grid, pp. 2–3.** Work over the ground field with $x=j/1728$. At the first two marks, divisible contacts use at most one third and one half of the height, up to an additive constant. The remaining fraction is positive. A Cartesian power of the points of sufficiently large height must lie on a fixed polynomial.
2. **Weighted deletion, p. 3.** Every remaining point misses a positive fraction of the available log norm. Delete one place with probability proportional to its log norm. A point missing that place acquires a larger weight after deletion. Iteration bounds the total weight independently of the mandatory set.
3. **Counting twists, pp. 3–5.** At an additive prime where a good twist exists, the good valuation parity is forbidden. This saves exactly the factor needed for the sum over ordinary invariants. Quartic and sextic twists account for the two exceptional invariants.

## Reproduction

`Conductors.weighted_deletion` in [Deletion.lean](Deletion.lean) proves the finite weighted estimate of Proposition 3. It assumes a bound $C$ on exceptional counts for each remaining support and a strict mass bound with fraction $\lambda$ on the other admissible points. With $q=1/r<1-\lambda$, it gives the uniform bound $(1-\lambda)C/(1-\lambda-q)$. The derivation of those hypotheses from heights, the twist counts and the conjectural input are written mathematics.

From the repository root with the [pinned Lean dependencies](../../../notes/abelian-varieties/verification/) built, run

```sh
cd notes/abelian-varieties/verification
lake env bash ../../../collection/iii/elliptic-conductors/replay.sh
```

The [script](replay.sh) runs Lean 4.36.0 with warnings as errors and kernel replay. Six axiom reports list only propositional extensionality, classical choice and quotient soundness.

In this directory, `python3 checks.py` tests the coefficient identities, parameter choices, 1,503 valuation pairs and 108 finite weighted sums. Build the paper with `tectonic --untrusted conductors.tex`. Danny Adkins directs the project. OpenAI Codex developed the argument, manuscript and checks.
