# Two reductions and the integral cycle map

**Series IV · Algebraic Cycles** &nbsp; [Collection](../../) · [Paper](exact.pdf) · [LaTeX](exact.tex) · [Exact tests](check.py)

Can an étale double cover make integral algebraicity harder? Consider a nine-dimensional smooth projective variety on which every rational degree-four class is algebraic. The **defect** is the quotient of integral degree-four cohomology by classes of complex codimension-two cycles. In these examples all torsion is algebraic over the rationals, so removing torsion gives the same answer.

**Theorem 1.** For each even $r\ge4$, a ninefold over the rationals has exactly three connected geometric double covers. All three have models over the rationals. Its defect and those of the covers are vector spaces over the field with two elements.

| Variety | Dimension of defect | At $r=4$ |
|---|---:|---:|
| Base | $r(r+1)/2-1$ | 9 |
| Two of the double covers | $0$ | 0 |
| Third double cover | $r^2-1$ | 15 |
| Universal geometric cover | $0$ | 0 |

On the third cover the invariant part of the defect has one more dimension than the pullback from the base. The paper computes both pullback and transfer. The entire twisted degree-four cohomology with 2-adic coefficients is Galois fixed.

**Theorem 5 and Corollary 6.** Changing the branch labels on just one of the two surfaces gives a second family. Every positive multiple of four occurs as the defect rank, with geometric fundamental group of order two. A blowup realizes these same cokernels in degree six on smooth rational nineteenfolds.

## Checking the argument

1. [Sections 2–3](exact.pdf#page=2) identify the possible missing classes using the integral Picard lattice of a split conic bundle. Euler classes show that these tensors actually lift to integral cohomology.
2. [Lemma 2](exact.pdf#page=4) detects their parities on a product of fixed curves. Injectivity of restriction uses **integral** dyadic coefficients. Reduction modulo two comes afterwards.
3. [Lemma 3 and Proposition 4](exact.pdf#page=5) use the [trace formula for curves](https://stacks.math.columbia.edu/tag/03U1) at two primes. The residues of character sums distinguish all binary digits of the character fractions, even at composite orders. Branch labels impose both rotation constraints on the same tensor. For equal surfaces only the diagonal survives.
4. [Sections 6–7](exact.pdf#page=7) compute the maps and torsion. With independent labels, the group acts transitively on one set of labels alone. Every row of a mixed tensor is then constant with odd length and sum zero.

The [earlier lower bound](../ninefold/) uses different equations. The new equality applies to the families constructed here. Neither paper asserts a failure of rational algebraicity.

Run `python3 check.py` with Python 3.9 or later. The checks cover 924 minors, 2,640 nonzero pairs in two prime fields, 49 odd sizes through 101, all 65,536 binary matrices for the displayed example, and 64 pairs of sizes for Theorem 5. They test the arithmetic and finite linear algebra. The geometric arguments are written proofs. Rebuild the PDF with `tectonic exact.tex`.
