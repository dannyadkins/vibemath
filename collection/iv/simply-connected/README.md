# Simply connected varieties and algebraic correspondences

[Paper · 11 pages](simply.pdf) · [Source](simply.tex) · [Check on products of elliptic curves](check_simply.py) · [Collection](../../)

How much of a variety survives if the fundamental group has to disappear? For a smooth connected projective complex variety $X$ of dimension $n\ge 2$, the answer in rational Chow motives is everything except two summands. They come from the Albanese variety and account for degrees $1$ and $2n-1$. Both degrees necessarily vanish on a simply connected target.

[Theorem 1](simply.pdf) produces a smooth simply connected projective $Y$ of the **same dimension** with ample canonical bundle. A pair of correspondences through $Y$ gives a projector on $X$ modulo rational equivalence. When $H^1(X)=0$ their composite is the diagonal. No finite-dimensionality hypothesis on the motive of $X$ is required.

Consequently the rational Hodge conjecture in a given dimension and codimension reduces to that class of targets. Constructing cycles for arbitrary Hodge classes on those targets remains open.

## Checking the proof

1. **Topology, pp. 2–5.** Cut a fiber of addition to the Albanese on a high power. A surface section in a neighborhood of a singular fiber supplies injectivity on fundamental groups. Track the transpositions killed in the resolved quotient and the residual finite group before passing to the universal cover.
2. **Pairing, pp. 5–7.** Compare the diagonal and off-diagonal contributions to the normalized intersection matrix. The two exclusions correspond to the vanishing of the pairing on the outer copies of degree one in the Lefschetz decomposition.
3. **Rational equivalence, pp. 7–10.** Fix the exponent in the second slot before summing the off-diagonal terms. This gives a factorization in Chow groups through twists of the Albanese motive. Kimura’s nilpotence theorem applies there. Polynomial interpolation then lifts the cohomological projection to an idempotent.
4. **Applications, pp. 10–11.** For the Lefschetz standard conjecture the correspondence on the target needs only a generalized inverse. The degree-one inverse on $X$ comes from the theorem on divisors.

Run `python3 check_simply.py` with Python 3.10 or later. In dimensions two through five the script verifies 96 full ranks modulo $1\,000\,000\,007$, 32 exact zero matrices and 14 leading coefficients by finite differences. These examples test the pairing calculation. The geometric argument is a written proof.

To build the paper run `tectonic --untrusted simply.tex`. Danny Adkins directs the project. OpenAI Codex developed the argument, manuscript and checks.
