# Subexponential Shafarevich bounds from Vojta with empty divisor

**Series III · Uniformity in Arithmetic Geometry** &nbsp; [Collection](../../) · [Paper](shafarevich.pdf) · [LaTeX](shafarevich.tex) · [Lean](Counting.lean) · [Replay](replay.sh)

How many abelian varieties over a fixed number field have good reduction away from a list of $s$ places? The list might include very large primes. The bound here depends on how many places are allowed, independently of their sizes. Every subset of the list is permitted.

**Assumption.** The upper bounds require the bounded-degree Vojta inequality for the canonical divisor in §1, with empty boundary. This is a case of [OpenAI, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf). The paper treats this inequality as an external hypothesis.

## Results

* **Theorem 1.** Fix the number field and a dimension or genus bound. For every $r>1$, the number of geometric isomorphism classes is at most $C_r r^s$. This covers abelian varieties with or without a principal polarization, and smooth projective geometrically connected curves of genus at least two. For curves the reduction conditions can be imposed on the Jacobian. For semistable objects the bound also counts isomorphism classes over the fixed field.
* **[Theorem 2](shafarevich.pdf#page=2).** The analogous bound holds for integral points on a fixed Shimura variety of abelian type at neat level. In this theorem $S$ is a set of rational primes. The count includes points over the union of extensions of bounded degree unramified outside $S$ and the fixed omissions. Theorem 1 has a corresponding version for geometric classes.
* **[Lower bounds](shafarevich.pdf#page=9).** Unconditionally, for every $0<\gamma<2-\sqrt2$, there exist arbitrarily large sets of $s$ primes with at least $\exp(s^\gamma)$ geometric classes of curves in each fixed genus at least two. This uses [Konyagin and Soundararajan, Theorem 1](https://arxiv.org/pdf/math/0604453v1#page=1). General ramified twists can give exponentially many ground-field classes.

The [exact-support paper](../exact-support/) gives a constant bound with stronger restrictions. See [Goel, Theorems 1.1–1.2](https://hexagonmath.org/pdf/2612.01092v1) for proposed effective counts that depend on the sizes of the primes. The present argument is qualitative.

## Proof guide and checks

[Sections 2–4](shafarevich.pdf#page=2) compare heights with the primes of ramification and boundary contact. They use the [relative inequality and selection lemma](../exact-support/support.pdf#page=5) and pass to higher full level. The result controls points of large relative height outside a proper subset when the monodromy has simple adjoint.

[Section 5](shafarevich.pdf#page=6) removes the height restriction by deleting a prime chosen with probability proportional to its logarithm. Induction on the derived dimension and on the dimension of the locus treats exceptional sets and products. The [integral group theorem](../ramification/ramification.pdf#page=10) is needed for the unpolarized count in §7. The principally polarized, curve and Shimura counts use the geometric inequality without this group finiteness theorem.

The Lean theorem `Shafarevich.allPoints` proves Lemma 7, assuming the high-point estimates for every proportional threshold and a bound on the weight of the support in terms of height. The weights in the application are $\log_2 p$ so that they are at least one. The proof works on arbitrary finite subcollections. The arithmetic estimates and the geometric induction are outside the formal statement.

With the [pinned project](../../../notes/abelian-varieties/verification/) built, run from the repository root

```sh
cd notes/abelian-varieties/verification
lake env bash ../../../collection/iii/shafarevich/replay.sh
```

The replay uses Lean 4.36.0 and `leanchecker`. The paper builds with `tectonic shafarevich.tex`.

**13 December 2026.** Danny Adkins directs the project. OpenAI Codex developed the arguments, wrote the manuscript and formalized the deletion step.
