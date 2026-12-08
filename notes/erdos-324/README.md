# A height criterion for polynomial Sidon sequences

Danny Adkins · December 7, 2026

[Paper (PDF)](polynomial-sidon.pdf) · [LaTeX](polynomial-sidon.tex) · [Lean proof](lean/Sidon324.lean) · [Erdős problem 324](https://www.erdosproblems.com/324)

Erdős and Graham asked for an integer polynomial whose sums $f(a)+f(b)$ are distinct for all nonnegative $a<b$. Proposition 1 gives a criterion for powers on an arithmetic progression. If every primitive nontrivial positive solution of $x_1^k+x_2^k=x_3^k+x_4^k$ has all four coordinates below $M$, then the values $(Mn+1)^k$ have distinct pair sums, even when a summand is repeated.

**The degree-seven example is conditional.** Assume Alpöge’s four-term height inequality and set $C=\operatorname{Ack}(13,30)$ and $M=2^{C+1}$. Theorem 2 gives the polynomial $(MX+1)^7$. The same $M$ works for every integer $k\ge 7$ except $8$. Corollary 3 gives a sufficient condition for all positive $k$th powers themselves to form a Sidon sequence.

## Formal proof

Proposition 1 is `Sidon324.sidon_progression_of_primitive_bound`. Theorem 2 is `Sidon324.sidon_progression`, and `Sidon324.erdos324_injOn` gives the original ordered-pair formulation. Corollary 3 is `Sidon324.sidon_pure_powers`, with its integer cutoff in `Sidon324.sidon_pure_powers_from`.

Theorem 2 and Corollary 3 take `FourTermEquation.Statement` as an explicit argument. The definitions of the hypothesis come from Alpöge’s December 2026 archive, where the proof of `statement` is left as `sorry`. [Hypothesis used here](lean/Sidon324/FourTermInput.lean) · [Original archive](https://alpo.ge/statements_only.tar.gz) · [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/ErdosProblems/324.lean)

With [Elan](https://github.com/leanprover/elan) installed, run these commands from this note’s directory. The toolchain and dependency manifest pin the versions of Lean and Mathlib.

```sh
cd lean
lake exe cache get
lake build
lake env leanchecker --verbose Sidon324
```

To typeset the paper, run `tectonic polynomial-sidon.tex` from this note’s directory.

Codex assisted with editing the manuscript and formalizing the proof.
