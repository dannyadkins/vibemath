# Defining periods in the real exponential field

[Paper · 9 pages](definitions.pdf) · [Source](definitions.tex) · [Hypotheses](definitions.pdf#page=2) · [Collection](../../)

A sentence can use a constant such as $\pi$ without giving it a decimal expansion. Give the area of the unit disk instead. What if a sentence contains several such integrals, with unknown relations among them, together with arbitrary quantifiers over the reals and the unrestricted exponential function?

**Theorem 1 is conditional on the closure formula (X).** Under (X), decidability with all real Kontsevich–Zagier periods named is equivalent to decidability of the original theory (B) together with an equality test for integral presentations (Eq). The equivalence persists for real algebraic roots over the period field given with isolating data. Each sentence uses finitely many names. Quantification over the set of periods is outside the language.

**Theorem 3 assumes (X), the full relation algorithm (E) and a joint orbit inclusion (O).** Given the same kinds of real inputs, the algorithm decides whether one is definable from the others in the original language and supplies a definition when it is. This is a separate computation of definable-closure rank. It does not need (B).

## A route through the proof

1. [Pages 1–4](definitions.pdf) turn a sentence into a test on an algebraic set in a rational box. A small box alone could miss a dependence such as $b^2=a$. The search enumerates true polynomial constraints with logarithms of positive algebraic numbers. The implicit function theorem and o-minimality show why some box and constraints suffice.
2. [Pages 5–6](definitions.pdf#page=5) treat the infinite set of logarithms in (X). A missing translation in a joint Kummer group would produce a product whose power is an $S$-unit, by descent and ramification. Under (O), [Lemma 4](definitions.tex#L426-L441) applies to any finite tuple of logarithms of algebraic numbers that is linearly independent over $\mathbb Q$ modulo the $S$-unit logarithm space $L_U$. Such a tuple is algebraically independent over $D(L_U)$. The proof [chooses a basis modulo the real part of this space](definitions.tex#L651-L656).
3. [Pages 6–9](definitions.pdf#page=6) compute a number field containing the field cut out by the action modulo four. Bounds on its degree and discriminant suffice. A finite set of logarithms then works for **every subtuple** of the input. The last step selects the correct components for the specified real roots.

## External inputs

- The [exponential comparison paper](../exponentials/) gives (X) and, using Macintyre–Wilkie, (B) under its [setting U hypotheses](../exponentials/exponentials.pdf#page=2). This uses the joint comparison for moving logarithms and fixed period parameters.
- The [period decision paper](../period-decision/) gives (Eq) from uniform separation and (E) from the full ideal computation. Its [setting R assumptions](../period-decision/decision.pdf#page=2) include uniformity over arithmetic models. The cited edition in the paper uses the family argument. The [alternative proof in §6](../period-decision/decision.pdf#page=9) uses only point presentations for the two decision problems, still with one finite theory for all input codes. A separate theory for each input would leave the uniform algorithm unproved.
- (O) uses [OpenAI, Theorem 7.3](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf#page=41), for the stated sums of smooth cohomologies, Kummer pairs and Tate twists. Section 2 gives an alternative using point comparison and [Theorem 15.3](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/paper.pdf). The external December comparison results are assumptions throughout.

Build with `tectonic --untrusted definitions.tex`. Danny Adkins directs the project. OpenAI Codex developed and checked the arguments. The procedures are termination proofs. No implementation, complexity bound or Lean verification is claimed.
