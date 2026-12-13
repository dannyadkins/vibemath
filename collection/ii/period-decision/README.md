# Deciding equality and algebraic relations of Kontsevich–Zagier periods

[Paper · 12 pages](decision.pdf) · [Source](decision.tex) · [External input](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/paper.pdf) · [Collection](../../)

**Conditional on OpenAI’s Theorem 7.6(ii) in setting R and the inputs in [Section 2](decision.pdf#page=2).** Given two periods as absolutely convergent integrals, is there an algorithm that always decides whether their values agree? Certified approximation detects inequality. A rule for when to stop is the missing ingredient for equality.

[Theorem 1 and Corollary 2](decision.pdf) give such a rule, and more generally a terminating procedure to compute a Gröbner basis for **all polynomial relations** over the algebraic numbers of any finite tuple of these periods. The input specifies rational functions, real semialgebraic domains and algebraic coefficients with isolating data. Absolute convergence is promised. The procedure decides assertions about numerical values. It leaves open whether identities follow from the formal rules of integration.

## An alternative for the decision problems

For a single tuple, [Section 6](decision.pdf#page=9) uses only comparisons over a point. The equality test needs the representative with gap on the graph. Computing all relations also uses the exact tangent image and the calculus of low algebraic loci. One finite true theory must work across all inputs. On [page 10](decision.pdf#page=10), search directly for a proof of equality conditional on validity of the input, in parallel with numerical evidence of inequality. With the tangent input, the search returns a reduced Gröbner basis and a proof, conditional on validity, that it generates the entire ideal. These proofs use set theory with fixed premises. The geometric data chosen for a tuple do not become additional axioms. The proof of the uniform bounds in Theorem 1 still uses families.

## Why two bounds are necessary

For a fixed format, let $H\ge 2$ bound the common field degree, the joint logarithmic height and the degree of a proposed polynomial $P$. The conditional separation bound makes every nonzero $P(z)$ at least $2^{-H^C}$ in absolute value. Approximation to less than a quarter of this threshold decides vanishing.

An infinite list of possible relations would still be left to test. The second bound, using only the input parameters, limits the size, degrees, field degree and heights of a defining list for the algebraic locus of the tuple. There are only finitely many candidates. Test them using fresh bounds for each polynomial, then take the radical of the resulting ideal.

## Checking the implication

1. **Uniform geometry, pp. 3–6.** Resolution separates the two finite volumes. At the boundary, collapsing one circle per divisor gives an absolute cycle. Fixed affine families, finitely many markings, and level covers are chosen before the parameters vary.
2. **Separation, pp. 6–7.** The argument extends the point test of OpenAI’s Lemma 17.2. A nearby representative on the comparison graph with the gap property has the same algebraic base coordinates, hence the same frame in the chosen sector.
3. **All relations, p. 7.** At a larger scale even a proposed relation of very high degree has low complexity. The exact tangent image in (7.3) gives the same dimension at both scales, since the algebraic base is fixed and the frame differential is injective. The nested irreducible loci therefore coincide. This step uses no separate small comparison assertion.
4. **Effectivity, pp. 8–11.** One fixed finite theory supports a proof search for the exponent in every input format. Setting U alone gives a separate existence statement for each fixed format in this proof. Setting R supplies the uniformity in models used for the algorithm. The alternative proof on pp. 9–11 uses only systems over a point for the decision algorithms. The equality test there needs only the graph representative assertion in addition to the fixed-data and model hypotheses. No feasible running time or implementation is claimed.

The [earlier algorithm for 1-periods](../../../notes/abelian-varieties/periods/periods.pdf) uses different inputs. For unconditional linear relations and equality of 1-periods see [Sertöz, Ouaknine and Worrell](https://arxiv.org/abs/2505.20397).

Build the paper with `tectonic --untrusted decision.tex`. Danny Adkins directs the project. OpenAI Codex developed the argument and manuscript. The proof is written mathematics. There is no Lean verification of the algorithm or of the external comparison results.
