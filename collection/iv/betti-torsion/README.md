# Torsion outside the first Betti stratum

**Series IV · Algebraic Cycles** &nbsp; [Collection](../../) · [Two-page note](torsion.pdf) · [LaTeX](torsion.tex) · [Checks](check.py)

As a cycle varies in a family, its Abel–Jacobi image can be followed in local real coordinates. A point lies in the first Betti stratum when the normal function stays on the same local Betti leaf along a positive-dimensional germ. Can the cycle class be torsion away from that stratum?

**Yes.** This gives a negative answer to the nontorsion question in [Gao and Zhang, Question 7.2, version 2](https://arxiv.org/pdf/2601.11805v2#page=22). On a constant elliptic curve parametrized by itself, the section $s\mapsto [s]-[0]$ already supplies the example. The intersection germs are discrete, including at every torsion point.

The note gives a varying family over an open of the affine line over the rationals in each codimension. The first Betti stratum is empty. One rational parameter gives exact order two. Every nonempty complex analytic open $D$ contains at least $c_D N^2$ algebraic parameters giving exact order $N$ in integral Chow, for every sufficiently large $N$. All those classes vanish in rational Chow.

## Scope and proof checks

* [Definition (1.3)](https://arxiv.org/pdf/2601.11805v2#page=2) uses local intersection dimension. A critical point of the Betti map alone would not establish membership. The proof uses one transverse intersection with a flat two-torsion section and real analytic continuation.
* The [cycle hypotheses in §7](https://arxiv.org/pdf/2601.11805v2#page=21) require primitivity on each fiber. In the product construction $d=2n-1$, so one multiplication by the chosen ample class must kill the cycle. The two terms on each pair of projective lines cancel integrally.
* The same product has a left inverse both in Chow and on integral cohomology. This preserves the exact orders and recovers the elliptic normal function. For context on torsion specializations and the Betti map see [Corvaja, Demeio, Masser and Zannier](https://arxiv.org/abs/1909.01253).
* The examples concern algebraic points. The assertion about transcendental points following Question 7.2 and the field-of-definition conjecture in the same section are unaffected.

## Reproduction and credit

```sh
python3 -B check.py
tectonic torsion.tex
```

The program checks the section identity, exact-order counts on two rectangles through order 154 and the integral product identities through codimension 11. These are examples of the computations in the proof. There is no Lean verification of the geometric argument.

**13 December 2026.** First edition. Danny Adkins directs the project. OpenAI Codex developed the construction, proof and checks. Independent mathematical review remains open.
