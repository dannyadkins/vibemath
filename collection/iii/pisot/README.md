# Hilbert irreducibility along a sequence of Pisot units

**Series III · Uniformity in Arithmetic Geometry** &nbsp; [Collection](../../) · [Four-page paper](pisot.pdf) · [LaTeX](pisot.tex) · [Construction](pisot.py) · [Exact checks](check.py)

Can a single sequence preserve irreducibility for every fixed cover, even if its height tends to zero? The points here are chosen before the cover or even the number field. There is one real algebraic unit $z_d>1$ of every degree $d\ge2$. Every other conjugate has absolute value less than one.

**Theorem 1.** For any prescribed positive integers $b(d)\to\infty$ the construction gives $d h(z_d)<\min(\log d,b(d)\log 2)$ eventually. For every number field $k$ and every connected finite étale cover of an open of the projective line over $k$, eventually $[k(z_d):k]=d$ and the fiber at $z_d$ is connected over $k(z_d)$. The starting degree can depend on the cover.

**Corollary 2.** Pull back along a degree-$e$ map from a smooth projective geometrically integral curve. This gives points of degree $ed$ over $k$. Each continuous integral representation on an open of the curve at a **fixed finite set of primes** eventually retains its full joint arithmetic image. This includes every power of those primes.

## Checking the proof

1. **Degree and height, page 2.** The coefficient of $X^{d-1}$ dominates all the others on the unit circle. A factor supported entirely inside the circle would have a nonzero integer constant term of absolute value below one. Control of the small coefficients is independent of the degree above the cutoff.
2. **Specialization, page 3.** Use [Serre, Proposition 3.3.1 and Theorem 3.4.1](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf) on the connected torsor. Pick a good prime for each class by [Chebotarev, Theorem 28.9](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf). Equality of the reductions identifies the local torsors by [Stacks, 04GK](https://stacks.math.columbia.edu/tag/04GK). A proper subgroup misses a class. The constant cover handles the change to an arbitrary number field.
3. **Simultaneous powers, page 4.** The successive congruence layers form increasing subspaces of a fixed matrix space starting at depth two. Stabilization gives a single finite test for the compact image. The proof keeps the whole finite quotient, including relations between primes.

## Reproduction

Use Python 3.9 or later. The first command computes the degree-120 example with $b(120)=7$. The second checks 1,890 pairs of parameters and lifts 4,916 simple roots by trying every possible next digit through modulus $p^4$.

```sh
python3 -B pisot.py 120 7
python3 -B check.py
tectonic pisot.tex
```

The tests cover the coefficient construction, the dominance inequality and the local roots. The specialization proof is mathematical. There is no Lean verification of the paper.

## History and credit

**13 December 2026.** First edition. The project is directed by Danny Adkins. OpenAI Codex developed the construction, wrote the proof and carried out the computational checks. Independent mathematical review remains open.
