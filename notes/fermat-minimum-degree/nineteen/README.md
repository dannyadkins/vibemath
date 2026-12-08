# Fermat exponent nineteen

The manuscript gives a computer-assisted argument for two rational points on the genus-three quotient and the bounds $6\le D(19)\le12$. Its mathematical arguments await independent review. The source identifies the rank and torsion theorems used.

Run the finite certificate from this directory with Python 3.11 and the versions in `requirements.txt`.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python verify.py
```

To check the two polynomial identities with the pinned Lean toolchain, run the following from the sibling directory `thirteen/lean` after following its setup instructions.

```sh
lake env lean ../../nineteen/Identities.lean
```
