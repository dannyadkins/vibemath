# Uniform Hodge Zilber–Pink with arbitrary constant parameters

[Paper · 29 pages](uniform.pdf) · [Source](uniform.tex) · [Collection](../../)

As a family varies, a fiber may acquire extra rational Hodge tensors. A single family can have infinitely many places where that happens. Is there a bound on the complexity of the exceptional subvarieties that are larger than dimension counting predicts? Can the same bound work after varying the family?

**[Theorem 1](uniform.pdf#page=2) is conditional on (U) and applies in range (G).** Fix a smooth connected complex quasi-projective base in a projective embedding. Bound the rank of the variation and the degree of the input subvariety. Allow any constant mixed Hodge structure as an extra summand, bounding only the dimension of the orbit of its flag. Its rank can be arbitrarily large. The theorem bounds three sums of degrees, including points.

## Two ways of counting dimensions

For an irreducible subvariety $Z$ let $d$ be the dimension of the complex orbit of the Hodge flag under the generic Mumford–Tate group of $Z$. Let $r$ be the generic rank of its period map. The two defects are $b=d-\dim Z$ and $e=d-r$. For either choice an optimum has strictly smaller defect than every strict irreducible enlargement in the input.

- Each list of optima has bounded sum of degrees. For a closed input the third list consists of maximal special subvarieties of the base **entirely contained** in it.
- [Corollary 2](uniform.pdf#page=2) bounds a single list containing the maximal special subvarieties for every selection by the pair $(b,e)$, with the input itself eligible. In particular it bounds the degree sums for strict excess and for the two-sided condition $e(Z)\ne e(Y)$. Including the singular-image exception gives finiteness, with a degree bound if the exceptional set also has bounded degree.
- [Corollary 3](uniform.pdf#page=3) gives algebraicity of the entire Hodge locus for pure variations of level at least three in the stated range. The [mixed version](uniform.pdf#page=25) requires perfect connected monodromy Lie algebra and the level condition on every rational simple graded factor.

**An important distinction for density.** A proper special with the same base defect as the base forces Zariski density of the full Hodge locus, and analytic density in the pure case. This implication uses neither (G) nor (U). Equality of period defects alone fails. In the [blowup on page 8](uniform.pdf#page=8), the exceptional divisor contracts to a point. The full Hodge locus is the union of that divisor and the strict transform of the special curve. Both have base defect 13, while the base has defect 14. Under (G) and (U), density is equivalent to equality of period defects on some proper special meeting the open of maximal period rank. This equivalence by itself gives no algorithm for finding one.

## Why the constant matters

The [example on pages 13–15](uniform.pdf#page=13) is unconditional. Take one Kummer variation on each factor of $(\mathbb{G}_m\setminus\{1\})^2$ and restrict to $x+y=1$. The proper optima for each defect are exactly the solutions with both coordinates in a multiplicative group of rank at most $a$. The input line itself adds one to each of the first two degree sums.

For every sufficiently large integer $a$, some constant of flag-orbit dimension $a$ gives at least $\exp(a^{2-\sqrt{2}}/(48(\log a)^{\sqrt{2}-1}))$ points. The count follows the construction of [Konyagin and Soundararajan, §2](https://arxiv.org/pdf/math/0604453#page=2). The [Beukers–Schlickewei upper bound](https://matwbn.icm.edu.pl/ksiazki/aa/aa78/aa7826.pdf) concerns this unit equation. The growth rate of the general bound remains open.

When the parameter space is a point, the common section in [Lemma 12](uniform.pdf#page=12) can require all $a+1$ copies. This is sharpness for that proof step. The numerical inequality can hold with fewer copies.

## Inputs and proof route

**(G)** On a dense open the simple rational Betti constituents are subquotients of realizations of motivic local systems in [Jacobsen’s sense](https://doi.org/10.2140/ant.2026.20.147). The variation is admissible, graded-polarizable and integral. Mixed extensions and the Hodge filtration may vary.

**(U)** [Section 3](uniform.pdf#page=9) uses OpenAI’s [December comparison manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/paper.pdf), Theorem 7.6(i)–(ii) in the ordinary enlargement, with the low algebraic calculus, sectors and graph lifting in Sections 6–7 and fixed-chart estimates including Lemma 10.3. It needs these results for fixed path-geometric systems, including Tate, level four and the indicated products. The final mixed Shimura bounds alone would not suffice.

1. [Lemma 8](uniform.pdf#page=10) moves inside a comparison fiber and returns to the original point by analytic continuation. This passes from a finite-precision locus to the ordinary algebraic locus.
2. [Lemma 12](uniform.pdf#page=12) uses $t+a+1$ copies for a parameter space of dimension $t$ and a constant of orbit dimension at most $a$. The constant contributes only once to the dimension count.
3. [Sections 5–6](uniform.pdf#page=15) pass to geometric families and then to a single generator at bounded rank. Control of the kernels of period differentials permits the change of defect.
4. [Theorem 20](uniform.pdf#page=21) proves an equivalence without comparison assumptions. Qualitative nondensity for all integral variations would imply the corresponding uniform bounds for all of them, and conversely. The equivalence leaves the unrestricted assertions open.
5. [Theorem 22](uniform.pdf#page=22) lists the whole Hodge locus in the high-level pure case given a valid effective presentation on level. This needs **(R) in addition to (U)**, the model-uniform input on pages 23–24. For a valid record over the algebraic numbers the [same algorithm on page 25](uniform.pdf#page=25) also lists the two numerical atypical loci without the high-level condition. It gives no algorithm uniform over arbitrary filtrations from a rank bound alone.

## Checking the two-sided bound

In a smooth constant-rank piece $A$, a special subvariety $Z$ with general point in $A$ fills the local fibers of the period map. Thus $e(Z)-b(Z)=\dim A-r(A)$. Suppose $Z$ is maximal among special subvarieties with its pair of defects. An enlargement inside the piece with no greater base defect would close up to another special subvariety with the same base defect by Lemma 5. The fiber identity would give it the same period defect as well. This contradicts maximality. So each member of the list comes from a base optimum in a rank piece. See [Lemma 7 and the deduction of Corollary 2](uniform.pdf#page=6).

[Defects.lean](Defects.lean) verifies the order argument. The order is inclusion, with no infinite strictly ascending chain because dimension increases. The label of a subvariety is the piece containing its general point. By intersection and relative closure, strict enlargements in the same piece correspond to strict enlargements with that label. The inputs are the base inequality for specials, a strict decrease of base defect on some enlargement of every nonspecial, and the fiber identity for specials with equal labels. The last theorem, `DefectPairs.filterCorrect`, checks the exact filter for any predicate on the two defects, including the removal of spurious candidates.

The file does not establish the geometric inputs, construct the lists of optima or estimate their degrees. To replay the four deductions from the repository root, use the [pinned Lean environment](../../../notes/abelian-varieties/verification/).

```sh
cd notes/abelian-varieties/verification
lake env bash ../../../collection/i/uniform-hodge/replay.sh
```

Build with `tectonic --untrusted uniform.tex`. Danny Adkins directs the project. OpenAI Codex developed the arguments and manuscript. A separate Codex reading found the contracted-component example and supplied the corrected criterion. A further Codex review supplied the degree bound for both signs of the period-defect difference. The comparison hypotheses remain external. The geometric arguments remain informal.
