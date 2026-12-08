# Field degrees above the minimum

[Conditional manuscript](fermat-spectrum.pdf) · [LaTeX source](fermat-spectrum.tex)

Fix a real constant $A$. Under the two stated uniform number-field $abc$ inequalities, the draft places every exact residue-field degree $d\le Ap$ of a non-torsion Fermat point within a bounded distance below a positive integer multiple of $p$. It predicts the entire degree set through $2p$ for all sufficiently large prime exponents. In particular the first degree above $p$ is $2p-4$ for $p\equiv1\pmod6$ and $2p-10$ for $p\equiv5\pmod6$.

The uniform irreducibility argument extends the [conic manuscript](../conic-exclusion/) to auxiliary curves of any fixed degree. Its height and field-discriminant arguments and the transfer to all bounded multiples of $p$ require independent review. The argument gives no numerical threshold.

The test restricts the Fermat equation to a rational conic in each residue class of primes, computes the exact resultant, divides out the known intersections, and checks the degree and irreducibility over the rationals. Run with SymPy and, for faster factorization, python-flint (see the versions in [the exponent-nineteen directory](../nineteen/requirements.txt)).

```sh
python check_conics.py
```

The Lean file verifies the cancellation and the first nonzero coefficient at each of the two order-five contacts of the special conic. From the pinned environment in `../thirteen/lean`, run the following.

```sh
lake env lean ../../spectrum/Contact.lean
```
