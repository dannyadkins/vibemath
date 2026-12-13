# Fields of definition and computation of Betti strata

**Series I · The Arithmetic of Hodge Classes** &nbsp; [Collection](../../) · [Eleven-page paper](betti.pdf) · [LaTeX](betti.tex)

Local Betti coordinates are real analytic. The locus where their fibers have at least a given dimension is nevertheless algebraic, by Gao and Zhang. If the original cycles are defined over a number field, do the equations of this locus require a larger field?

**Theorem 3.** In the setting of [Gao and Zhang, §7](https://arxiv.org/pdf/2601.11805v2#page=21), the reduced Betti strata descend to the given number field itself. This gives [Conjecture 7.1 in version 2](https://arxiv.org/pdf/2601.11805v2#page=22). The hypotheses concern the family, the polarization and the primitive homologically trivial cycles. No general period conjecture or December preprint is required.

## The pointwise formula

For each irreducible algebraic subvariety $Y$ through $s$, take the connected algebraic monodromy of the extension on its smooth locus. Write $U_Y$ for the kernel of its action on the pure part. [Theorem 1](betti.pdf#page=2) identifies the complex dimension of the local Betti fiber with

$$
\beta(s)=\max_{Y\ni s}\left(\dim Y-\tfrac12\dim U_Y\right).
$$

The right side uses the underlying rational local systems. It is preserved by comparison with geometric étale monodromy of the cycle extensions. This explains why conjugation can preserve all the strata without preserving the real Betti coordinates.

## Referee route

1. [Pages 3–4](betti.pdf#page=3) give both inequalities. The lower bound uses the fixed part after quotienting out the translation directions. For the upper bound apply frame Ax–Schanuel on the algebraic closure of the analytic germ itself. See [Bakker and Tsimerman, Theorem 1.3, Lemmas 2.7–2.8 and §3](https://doi.org/10.1017/fms.2025.10036). Estimate the dimension of the constructible incidence before taking its closure.
2. [Pages 7–8](betti.pdf#page=7) give descent. For the Betti strata alone one can use the pointwise formula, the closedness result of Gao and Zhang and the extension comparison. The localization sequence needs only the supported cycle class in the kernel of the ordinary class map. Compare [Charles, Proposition 9 and the discussion of (5)–(6)](https://arxiv.org/pdf/0902.1948#page=9).
3. [Pages 4–7](betti.pdf#page=4) describe the algebraic construction of Theorem 2 on smooth bases. It requires the algebraic filtered connection as input. The polynomial bound concerns output degrees in fixed dimensions. There is no runtime guarantee. [Pages 8–10](betti.pdf#page=8) prove Theorem 11 on finiteness of the possible dimension functions at bounded total rank on one fixed smooth base. See [Deligne, Théorème 0.5](https://publications.ias.edu/node/402).

The value of a normal function can be torsion even where its local Betti fiber is discrete. The separate [two-page example](../../iv/betti-torsion/) addresses Question 7.2.

## Source and credit

Rebuild with `tectonic betti.tex`. This is a written proof. No end-to-end program for constructing the strata or formal verification of the geometric theorems accompanies this edition.

**13 December 2026.** First edition. Danny Adkins directs the project. OpenAI Codex developed the arguments and performed mathematical cross-checks. Independent mathematical review remains open.
