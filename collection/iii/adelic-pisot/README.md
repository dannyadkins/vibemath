# Pisot units with full adelic image

**Series III · Uniformity in Arithmetic Geometry** &nbsp; [Collection](../../) · [Nine-page paper](adelic-pisot.pdf) · [LaTeX](adelic-pisot.tex) · [Generator](units.py) · [Exact checks](test_units.py) · [Lean](lean/)

A finite list of congruences can detect the full image at a fixed finite set of primes. How can one control the primes that escape every such list? This paper uses pairs of conjugate points that collide at a large prime. The pairs give enough divisibility in one determinant to control every torsion level up to a power of the degree. A prescribed good reduction then brings the remaining primes within the scope of Zywina's large-prime theorem.

## Statement

There is an explicit sequence of real Pisot units $z_d$, one of each degree $d\ge2$, with

$$
h(z_d)\ll\frac{\log(2d)\log\log(3d)}{d}.
$$

* **Theorem 1.** For every fixed connected finite étale cover of a nonempty open of the projective line over the rationals, the fiber eventually remains connected over $\mathbb Q(z_d)$.
* **Theorem 2.** For every fixed abelian scheme on such an open, specialization at $z_d$ over $\mathbb Q(z_d)$ eventually preserves the full image on the product of all integral Tate modules. The equality is simultaneous over all primes. No December comparison theorem, GRH or Mumford–Tate conjecture is assumed.

One sequence works for all families. The starting degree may depend on the family and is not asserted to be computable. The [applications on page 8](adelic-pisot.pdf#page=8) include curves over number fields and elliptic curves with $j=z_d$ and full $\mathrm{GL}_2(\widehat{\mathbb Z})$ image over the point field.

The [shorter paper on Hilbert irreducibility](../pisot/) constructs a different sequence. Its height bound is stronger, and its integral image conclusion concerns a fixed finite set of primes. The two arguments agree on the use of prescribed residues.

## Checking the proof

**The determinant, sections 3–5.** Fix the degree, level and coset cover before taking jets of increasing length. This lets all constants from the choice of generators disappear. For each useful pair of conjugates the two lifts lie in one residue disc by inertia and étaleness. Two groups of $r$ columns gain the $r^2$-th power of the difference. The resulting leading coefficient is $1/2$. Index at least five would allow at most $2/5$. Check the change of derivative basis and the integral trace identity at the exceptional vertical primes.

**From four cosets to the commutator, sections 6–7.** A power of exponent at most four lands in the specialized subgroup. On a residual element of order $p>4$ this recovers the generator. A fixed power of two in the tested level detects the component kernel. The independence argument keeps all exceptional primes together in one block.

* [Zywina, Families, Lemma 2.6](https://arxiv.org/pdf/1910.14174#page=8) supplies the equal-rank criterion after matching commutants. [Pazuki, Corollary 1.3](https://arxiv.org/pdf/0907.1458#page=3) bounds the stable height from a fixed theta height.
* [Zywina, An effective open image theorem, Lemma 2.7 and Theorem 1.2(c,d)](https://pi.math.cornell.edu/~zywina/papers/EffectiveOpenImage.pdf) uses a place where the Frobenius roots generate a free abelian group of maximal rank. A fixed rational fiber supplies this place for the sequence by the prescribed reduction. The commutator conclusion uses no unramifiedness hypothesis on the coefficient prime. Lemmas 4.22–4.24 and Proposition 4.25 supply the local structure for the fixed comparison fiber.
* [Serre, Theorem 5](https://arxiv.org/pdf/1006.2442#page=8) separates simple groups at distinct sufficiently large characteristics.

**The last quotient, §8.** The geometric image in the quotient by the component commutator is finite. Two distinct residues at the same rational prime are used. Choose one Frobenius lift, then conjugate it by an element of the specified constant-field subgroup carrying the second letter to the first. Independent choices of lifts need not have equal constant terms.

## Reproduction and credit

```sh
python3 -B units.py 3 6 10 42
python3 -B test_units.py
tectonic adelic-pisot.tex
```

The output lists coefficients in increasing exponent order. Select the largest real root. The default formula uses only integer arithmetic. The tests check 78 polynomials through degree 144, 34 discriminants, the schedule choices at nine degrees and six deliberately adverse coefficient adjustments. They do not compute an adelic image. The [Lean guide](lean/README.md) gives the exact hypotheses of the group argument and instructions for replay.

**13 December 2026.** First edition. Danny Adkins directs the project. OpenAI Codex developed the proof, software and formal deductions and performed cross-checks. Independent mathematical review remains open.
