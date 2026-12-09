# The minimum degree at Fermat exponent thirteen

The [proof draft](fermat-thirteen.pdf) gives a computer-assisted argument that the smallest field degree of a non-torsion solution of $x^{13}+y^{13}=1$ with both coordinates nonzero is six. The [source](fermat-thirteen.tex) gives the geometric reductions and the derivation of the certificate.

The [sextic orbit classification](sextic-orbits.md) extends the proof through degree seven. The [exact quotient calculation](../sextic-points/) leaves one sextic closed point with Galois group $S_3$. The orbit classification also excludes degree seven. The note includes both additional reproduction commands.

## Replay the finite certificate

From this directory, run the following command with Python 3.11 or later. It uses only the standard library.

```sh
python3 verify.py
```

The run checks the two Jacobian group orders used in the torsion bound, the cotangent ranks and classifications of the 31 degree-four and 63 degree-five residue divisors, the lifts modulo four for four orbit representatives, and the three repeated-cusp calculations. The last line confirms that all checks passed.

## Build the Lean proofs

With Lean's toolchain manager Elan installed, run these commands. Lake uses the toolchain and mathlib revision pinned in the project.

```sh
cd lean
lake exe cache get
lake build
lake env lean KernelAudit.lean
```

The four audited declarations cover the degree-six upper bound, two explicit polynomial identities for the genus-two model, and the final integral-domain implication at a repeated cusp. The exclusion of degrees four and five uses the written geometric argument and the Python certificate. The complete equality still awaits independent review and a full Lean formalization.
