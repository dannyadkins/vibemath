# Fermat exponent seventeen

The [exact-degree manuscript](fermat-seventeen-exact.pdf) gives a computer-assisted proof draft of $D(17)=12$. It classifies all rational effective divisors of degree at most eleven. The inputs are published rank and torsion bounds for two quotient Jacobians. The argument is independent of the uniform number-field $abc$ assumptions. Independent review of the mathematical proof remains outstanding.

Run the finite certificate with Python 3.11 and NumPy 2.4.6. It constructs the residue fields, enumerates the divisors, computes the four congruence directions, and tests every surviving disk. The last column in each output tuple counts the octic cusp disks entering the moment test. A successful run excludes them all.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install numpy==2.4.6
.venv/bin/python verify17.py
```

From the pinned environment in `../thirteen/lean`, the following commands check the characteristic-two tangent expansion, the quintic relation, the degree-twelve line factorization and the earlier quadratic tangent calculation.

```sh
lake env lean ../../seventeen/Hermitian.lean
lake env lean ../../seventeen/QuadraticJets.lean
```

The [earlier quadratic and cubic argument](fermat-seventeen.pdf) gives a shorter route to those two low-degree constraints and its binary calculation can be replayed with `python3 tangent_check.py`.
