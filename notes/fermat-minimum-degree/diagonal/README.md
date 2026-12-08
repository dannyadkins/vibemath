# The least field degree on fixed diagonal curves

[Conditional manuscript](diagonal-degrees.pdf) · [LaTeX](diagonal-degrees.tex)

For each fixed triple of nonzero rational coefficients the proposed theorem gives the exact least degree of a non-torsion point on its prime-exponent Fermat curve, for sufficiently large primes. The threshold can depend on the triple. For three nonzero powers in nonconstant arithmetic progression the proposed least degree is $p-3$.

The proof uses the two stated uniform number-field $abc$ inequalities, the argument of the [degree-spectrum manuscript](../spectrum/), and a separate rank-one argument using the relative Dobrowolski bound over abelian fields. The global degree claims are manuscript arguments pending independent review.

Run the 105 exact line-section factorizations with python-flint and SymPy. The [exponent-nineteen requirements](../nineteen/requirements.txt) specify the versions used.

```sh
python check_sections.py
python check_ramification.py
```

The second script checks 17 examples of the field-discriminant step on quadratic and cubic graphs. It locates a simple critical point modulo a prime, checks the valuation-one condition modulo its square, and calculates the discriminant of the monic irreducible factor over the rationals. Valuation one in the polynomial discriminant forces valuation one in the field discriminant by the index formula.

For a proof audit, the central step is the uniform lower bound for the sum of the field discriminants as the auxiliary curve varies. The local examples check whether individual primes reach a point field. The global height estimate must supply enough of these primes for every possible section.

From the pinned environment in `../thirteen/lean`, check the arithmetic of the torsion classification and the two coefficients at the tangent point with the following command.

```sh
lake env lean ../../diagonal/TorsionTriangle.lean
```
