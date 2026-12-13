# Integral cycle descent on ninefolds

**Series IV · Algebraic Cycles** &nbsp; [Collection](../../) · [Six-page paper](ninefold.pdf) · [LaTeX](ninefold.tex) · [Arithmetic checks](check.py)

Suppose every degree-four rational cohomology class on a smooth projective variety comes from algebraic cycles. Integral coefficients can still fail, even after torsion has been removed from cohomology. How many independent failures can a single étale double cover eliminate?

**Theorem 1.** The number is unbounded in dimension nine. For each even $m\ge4$ the paper constructs a smooth projective ninefold $Y$ over the rationals. Its rational degree-four cohomology is spanned by cycles over the rationals. Form the integral defect group

$$
D(Y)=\frac{H^4(Y(\mathbb C),\mathbb Z)/\mathrm{torsion}}{\mathrm{image}\big(\mathrm{CH}^2(Y_{\mathbb C})\big)}.
$$

Then $2D(Y)=0$ and $D(Y)$ has a split quotient of dimension $m-2$ over the field with two elements. On a connected étale double cover $Y'$ the group $D(Y')$ vanishes. The dimension is a lower bound. The example is compatible with the rational Hodge conjecture.

## Guide to the proof

* **Equations, pp. 1–3.** Modulo 13 the Vandermonde condition forces smoothness and excludes all fixed loci. A second prime gives a degeneration containing a smooth free open with a multiplicative parameter and a punctured plane. Only this open is used.
* **Parity, pp. 3–4.** The punctured plane modulo sign supplies a line bundle of order two. Its coefficient in the diagonal restriction detects a square by excess intersection. A connected multiplicative parameter forces the numerical degrees on the different components to agree modulo two.
* **Specialization, pp. 4–5.** Move a proposed algebraic representative to a number field without changing its Betti class. The pullback to the pair of lines uses a regular immersion on each fiber. The lines are proper over the trait, so degree survives even with a nonproper ambient open. See Fulton, [Intersection Theory](https://link.springer.com/book/10.1007/978-1-4612-1700-8), Chapter 6 and §20.3.
* **Integral descent, pp. 5–6.** A pair of antiunitary maps preserves real orientation in rank four. The actual equivariant bundle yields an integral Euler class downstairs. On the intermediate double cover, orbit sums and invariant product cycles account for the entire invariant lattice. Transfer then kills the original defect by two.

## Reproduction and credit

```sh
python3 -B check.py
tectonic ninefold.tex
```

The checks cover 924 Vandermonde minors, invariant monomials, eigenspace sizes, 11,088 Jacobian evaluations in two finite fields and Euler evaluation matrices up to $m=200$. The geometric proof works for every even $m\ge4$ and uses no Lean verification.

**13 December 2026.** First edition. The ninefold construction replaces earlier versions in dimensions fourteen and ten. Danny Adkins directs the project. OpenAI Codex developed the proof and performed the checks. Independent mathematical review remains open.
