# Fermat exponent nineteen

The [exact-degree manuscript](fermat-nineteen-exact.pdf) gives a computer-assisted proof draft of $D(19)=12$. It classifies the rational effective divisors of degree at most eleven, using published Mordell–Weil bounds for two Fermat quotients. The [source](fermat-nineteen-exact.tex) gives the argument for the first congruences and the higher logarithm tests. The proof awaits independent review.

The [earlier manuscript](fermat-nineteen.pdf) determines the rational points on a genus-three quotient and proves the preliminary degree bounds. Its quartic model and local section routines are also used in the exact-degree calculation.

Run the finite certificate from this directory with Python 3.11 and the versions in `requirements.txt`.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
OPENBLAS_NUM_THREADS=1 .venv/bin/python minimum/verify_minimum.py
OPENBLAS_NUM_THREADS=1 .venv/bin/python minimum/check_symmetric_logs.py
```

The verifier uses the finite-field and truncated-series routines in the sibling `seventeen` directory. It tests all 4,095 degree-eleven residue divisors, including repeated places. The degree-twelve line section supplies a positive control. Its actual tangent digit is 780. The second command compares the integrals with a separate Newton power-sum computation at 40 choices of cluster, quotient, depth and precision.

The earlier computations can be replayed separately.

```sh
.venv/bin/python verify.py
.venv/bin/python sextic.py
.venv/bin/python quadratic_fibers.py
```

To check the two earlier identities, the Hermitian tangent expansion, the quartic line section and the degree-twelve section with the pinned Lean toolchain, run the following from the sibling directory `thirteen/lean` after following its setup instructions.

```sh
lake env lean ../../nineteen/Identities.lean
```

The sextic calculation excludes a rational effective divisor of degree six whose reduction at 2 is a single closed point of residue degree six. Of the nine such residue points, six fail the two characteristic-two torsion-class tests. The last three have one representative up to coordinate permutations; all 64 unramified lifts modulo four fail the simultaneous divisor-equivalence tests. The exact-degree manuscript treats the remaining residue types by the higher logarithm tests.

The quadratic-fiber calculation determines the inverse images of four explicit quadratic points of the genus-three quotient. Three yield degree-114 points, and the fourth has only torsion preimages. It uses exact polynomial elimination and three residue-field certificates.
