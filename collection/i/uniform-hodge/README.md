# Uniform Hodge Zilber–Pink with arbitrary constant parameters

[Paper · 27 pages](uniform.pdf) · [Source](uniform.tex) · [Collection](../../)

As a family varies, a fiber may acquire extra rational Hodge tensors. A single family can have infinitely many places where that happens. Is there a bound on the complexity of the exceptional subvarieties that are larger than dimension counting predicts? Can the same bound work after varying the family?

**[Theorem 1](uniform.pdf#page=2) is conditional on (U) and applies in range (G).** Fix a smooth connected complex quasi-projective base in a projective embedding. Bound the rank of the variation and the degree of the input subvariety. Allow any constant mixed Hodge structure as an extra summand, bounding only the dimension of the orbit of its flag. Its rank can be arbitrarily large. The theorem bounds three sums of degrees, including points.

## Two ways of counting dimensions

For an irreducible subvariety $Z$ let $d$ be the dimension of the complex orbit of the Hodge flag under the generic Mumford–Tate group of $Z$. Let $r$ be the generic rank of its period map. The two defects are $b=d-\dim Z$ and $e=d-r$. For either choice an optimum has strictly smaller defect than every strict irreducible enlargement in the input.

- Each list of optima has bounded sum of degrees. For a closed input the third list consists of maximal special subvarieties of the base **entirely contained** in it.
- [Corollary 2](uniform.pdf#page=2) bounds the degree sum for maximal special subvarieties with strict excess in period dimension. The two-sided and singular-image conventions give qualitative finiteness.
- [Corollary 3](uniform.pdf#page=3) gives algebraicity of the entire Hodge locus for pure variations of level at least three in the stated range. The [mixed version](uniform.pdf#page=24) requires perfect connected monodromy Lie algebra and the level condition on every rational simple graded factor.

**An important distinction for density.** A proper special with the same base defect as the base forces Zariski density of the full Hodge locus, and analytic density in the pure case. This implication uses neither (G) nor (U). Equality of period defects alone fails. In the [blowup on pages 8–9](uniform.pdf#page=8), the exceptional divisor contracts to a point. The full Hodge locus is the union of that divisor and the strict transform of the special curve. Both have base defect 13, while the base has defect 14. Under (G) and (U), density is equivalent to equality of period defects on some proper special meeting the open of maximal period rank. This equivalence by itself gives no algorithm for finding one.

## Inputs and proof route

**(G)** On a dense open the simple rational Betti constituents are subquotients of realizations of motivic local systems in [Jacobsen’s sense](https://doi.org/10.2140/ant.2026.20.147). The variation is admissible, graded-polarizable and integral. Mixed extensions and the Hodge filtration may vary.

**(U)** [Section 3](uniform.pdf#page=9) uses OpenAI’s [December comparison manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/paper.pdf), Theorem 7.6(i)–(ii) in the ordinary enlargement, with the low algebraic calculus, sectors and graph lifting in Sections 6–7 and fixed-chart estimates including Lemma 10.3. It needs these results for fixed path-geometric systems, including Tate, level four and the indicated products. The final mixed Shimura bounds alone would not suffice.

1. [Lemma 8](uniform.pdf#page=10) moves inside a comparison fiber and returns to the original point by analytic continuation. This passes from a finite-precision locus to the ordinary algebraic locus.
2. [Lemma 12](uniform.pdf#page=13) uses $t+a+1$ copies for a parameter space of dimension $t$ and a constant of orbit dimension at most $a$. The constant contributes only once to the dimension count.
3. [Sections 5–6](uniform.pdf#page=14) pass to geometric families and then to a single generator at bounded rank. Control of the kernels of period differentials permits the change of defect.
4. [Theorem 20](uniform.pdf#page=19) proves an equivalence without comparison assumptions. Qualitative nondensity for all integral variations would imply the corresponding uniform bounds for all of them, and conversely. The equivalence leaves the unrestricted assertions open.
5. [Theorem 22](uniform.pdf#page=21) lists the whole Hodge locus in the high-level pure case given a valid effective presentation on level. This needs **(R) in addition to (U)**, the model-uniform input on pages 22–23. It gives no algorithm uniform over arbitrary filtrations from a rank bound alone.

Build with `tectonic --untrusted uniform.tex`. Danny Adkins directs the project. OpenAI Codex developed the arguments and manuscript. A separate Codex reading found the contracted-component example and supplied the corrected criterion. The comparison hypotheses remain external. There is no Lean verification of these arguments.
