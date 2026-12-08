# Fermat exponent nineteen

The manuscript gives a computer-assisted argument for two rational points on the genus-three quotient and the bounds $6\le D(19)\le12$. Its mathematical arguments await independent review. The source identifies the rank and torsion theorems used.

Run the finite certificate from this directory with Python 3.11 and the versions in `requirements.txt`.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python verify.py
.venv/bin/python sextic.py
.venv/bin/python quadratic_fibers.py
```

To check the two polynomial identities with the pinned Lean toolchain, run the following from the sibling directory `thirteen/lean` after following its setup instructions.

```sh
lake env lean ../../nineteen/Identities.lean
```

The sextic calculation excludes a rational effective divisor of degree six whose reduction at 2 is a single closed point of residue degree six. Of the nine such residue points, six fail the two characteristic-two torsion-class tests. The last three have one representative up to coordinate permutations; all 64 unramified lifts modulo four fail the simultaneous divisor-equivalence tests. The other residue types still permit a sextic point.

The quadratic-fiber calculation determines the inverse images of four explicit quadratic points of the genus-three quotient. Three yield degree-114 points, and the fourth has only torsion preimages. It uses exact polynomial elimination and three residue-field certificates.
