# Fermat exponent seventeen

The [manuscript](fermat-seventeen.pdf) gives a computer-assisted argument that the standard conjugate pair exhausts the quadratic points, and that a cubic closed point, if it exists, has cyclic residue field. It uses published bounds on the Jacobian of a Fermat quotient. The arithmetic and geometric arguments await independent review.

Run the tangent computations from this directory with Python 3.9 or later.

```sh
python3 tangent_check.py
```

The program enumerates the seven degree-two and fifteen degree-three residue divisors at 2 and tests their nonzero tangent directions under six quotient maps. Lean independently checks the quadratic cases. From the pinned environment in `../thirteen/lean`, run the following.

```sh
lake env lean ../../seventeen/QuadraticJets.lean
```
