# Low-degree points on Fermat curves

For each prime exponent, the question is the least field degree of a nonzero solution of the Fermat equation with at least one coordinate of infinite multiplicative order. The formula for all primes remains open.

- [Exponent thirteen](thirteen/fermat-thirteen.pdf) gives a computer-assisted proof draft of minimum degree six. Its [certificate and Lean reproduction instructions](thirteen/) identify the parts checked by each tool. Independent mathematical review remains outstanding.
- [Integral points and the Mirimanoff line](mirimanoff/fermat-line.pdf) excludes all six possible exceptions in Tzermias's degree bound on the distinguished line and gives a growing unconditional degree bound for integral coordinates. [Lean checks the six finite residue tests](mirimanoff/Residues.lean). From the pinned environment in `thirteen/lean`, run `lake env lean ../../mirimanoff/Residues.lean`.
- [Degree reductions](degree-reductions.pdf) derives a lower asymptotic ratio of one quarter from the all-fields relative abc bound and gives unconditional restrictions for points on lines and low-degree auxiliary curves. The [line search](check_lines.py) uses python-flint.

Each PDF has a LaTeX source beside it.
