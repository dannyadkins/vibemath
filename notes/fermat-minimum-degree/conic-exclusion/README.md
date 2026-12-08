# Eventual exact degree

The manuscript assumes the two all-fields inequalities in the supplied relative abc statement. Its starting discriminant bound uses the companion [asymptotic minimum](../asymptotic/fermat-asymptotic.pdf) and [line-irreducibility](../line-irreducibility/fermat-lines.pdf) arguments. The numerical threshold and the exact values for all primes below it have yet to be determined.

The new argument uses two reductions. The first transfers divisibility at a root-of-unity slice to a critical point of the Fermat power sum on the conic. The second forces tame quadratic ramification in a field of definition of a Fermat point. The specialization estimate in the manuscript controls the heights needed by the two abc applications.

From this directory, the example calculations run with Python and SymPy.

```sh
python check_disks.py
```

From the pinned environment in `../thirteen/lean`, run the following.

```sh
lake env lean ../../conic-exclusion/ConicIdentities.lean
```

The Lean declarations cover the derivative and critical-value algebra, the simple-prime weight inequality, and the final numerical gap. The field-discriminant comparison, specialization estimate and global argument are manuscript proofs pending independent review.
