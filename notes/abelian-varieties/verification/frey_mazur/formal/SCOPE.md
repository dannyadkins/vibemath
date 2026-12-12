# From the transfer lemma to the statements of Paper I

[Transfer.lean](Transfer.lean#L841-L854) separates the counting argument from the geometry of abelian varieties. Its hypotheses describe intermediate steps. The final results are [Chow.coleman and Chow.tate](Chow.lean#L47-L57). The [geometric inputs](../../GEOMETRY.md) identify the assumptions still required for those theorems.

| Step | Formal statement |
|---|---|
| From quotient data to lifting torsion maps | [Transfer](Transfer.lean#L902-L915) |
| The isogeny assertion for every lift | [SchemeTateAt](Descent.lean#L561-L564) |
| Existence of the quotients in characteristic zero | [Quotient](Quotient.lean#L190-L211) |
| Galois descent of endomorphisms | [Origin](Origin.lean#L287) |
| The role of a counting bound in constructing the geometric data | [Marked](Marked.lean#L821-L843) |
| From a principal Riemann form to a match on the marked charts | [Siegel](Siegel.lean#L81-L97) |
| Algebraicity of complex linear maps preserving the period lattices | [Chow](Chow.lean#L14-L24) |

The counting assumption [FixedCount](Charts.lean#L10-L18) is qualitative and applies to each fixed finite family of charts. The other assumption [Chow.Inputs](Chow.lean#L32-L38) supplies the forms and the chart system. The Tate statement uses the data at three times the dimension bound. The second lifting argument of §7 uses [a separate proof about trace projection](../../interpolation/Projection.lean).
