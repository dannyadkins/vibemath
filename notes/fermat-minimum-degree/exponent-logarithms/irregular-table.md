# Full-degree permutation symmetry at every prime below $2^{31}$

**Computer-assisted proof draft.** For every prime $11\le p<2^{31}$ and every rational effective divisor of degree at most $p-1$ on $X^p+Y^p+Z^p=0$, remove the three cusps in the reduction at $p$. The remaining multiplicities are invariant under all permutations of $X,Y,Z$.

The [previous computation](../cyclotomic-reduction/irregular-symmetry.md) in this prime range treated degree at most 64, and covered the full range through exponent 1013. Here the calculation uses only the irregular indices at each prime. It needs no factorization or Frobenius orbit data. It does not exclude smaller orbits on the curve, nor does it settle the minimum in this prime range. The arithmetic arguments require independent review.

## A rank test for any number of missing characters

Use the notation and [inverse formula (89)](irregular-index.md#inverting-the-missing-moments). Let
$$
         I=\{a:3\le a\le p-2,\ a\ {\rm odd},\
                        p\mid\operatorname{num} B_{p-a}\}.
$$
If the set is empty use [the regular case](../cyclotomic-reduction/exponent-orbits.md). Suppose permutation invariance fails. Put a failing full chart first, as in the [single missing index argument](irregular-index.md#comparing-the-three-charts). Its signed numerator has the form
$$
                    \sum_{a\in I} x_a(G_a-G_1)
$$
for a nonzero vector $x$. In all three charts the numerator belongs to the span of $G_1$, the $G_a$ with $a\in I$ and polynomials of degree at most $L-1$ with $L\le(p-2)/2$. Indeed at a cusp of size $c$ we can take $L=\lfloor c/(p-c)\rfloor$, and $c\le p-2$ since there is a noncuspidal point. The cyclic sum of the first numerator therefore belongs to this same span.

Choose an odd limit $b$ with $3\le b\le(p-3)/2$. For odd $1\le k\le b$ the terms of degree below $L$ do not affect $z^{p-2-k}$. Read these coefficients as in (90), now with a linear combination of the left sides. Eliminate the coefficient of $G_1$ by subtracting $H_k$ times the equation at $k=1$. Thus with rows $k=3,5,\ldots,b$ the following columns must have a linear dependence involving the first block:
$$
 \begin{aligned}
 A_{ka}&=\sum_{i=1}^{k+1}(-1)^{i-1}\binom{k+1}i i^{-a}
                    -(k+1)^{-a}-(2-2\cdot2^{-a})H_k &&(a\in I),\\
 E_{ka}&=\frac{[X^{k-a}]\prod_{i=1}^k(1+iX)}{k!}
                                                &&(a\in I,\ a\le b).
 \end{aligned}                                                               \tag{91}
$$
Use zero for negative coefficient indices. The second block is the high-coefficient formula from [the small-index calculation](irregular-index.md#the-multiplicative-contradiction). The entries in its eliminated first row are zero. All columns of that form with $a>b$ are zero and have been omitted. Consequently **full column rank of $[A\ E]$ suffices**. The test continues to apply at arbitrarily large primes for which the index set is available.

## Results

Use the [Hart–Harvey–Ong computation](https://arxiv.org/abs/1605.02398) and [the authors' data](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2). This takes the tabulated irregular indices as input. The file contains 105,097,564 records for the odd primes through 2,147,483,647. Of these 63,751,120 have empty index sets. The other **41,346,444** all passed the rank test.

| Number of missing indices | Prime count | Limit $b$ | Primes first passing at that limit |
|---:|---:|---:|---:|
|1|31,873,681|3|31,873,677|
|2|7,963,496|5|7,963,499|
|3|1,326,171|7|1,326,172|
|4|165,211|9|165,211|
|5|16,410|11|16,410|
|6|1,384|13|1,384|
|7|86|15|86|
|8|4|17|4|
|9|1|19|1|

The two distributions are separate. The first two columns count irregular indices. The last two give the first successful limit starting at $2|I|+1$ and increasing by two. The largest limit is 19, reached at $p=1{,}767{,}218{,}027$.

## Replay

Extract `twobillion/indices.txt` from the authors' archive. With python-flint, assertions enabled and a C++17 compiler, run

```sh
python irregular_table.py /path/to/twobillion/indices.txt
```

The [driver](irregular_table.py) compiles the [integer scan](irregular_table.cpp), checking the authors' published MD5 `1058f8add5f70c71d578c7cd87e00a7e` on the input stream. It compares the first 100,000 records with a separate computation using successive finite differences, retaining the harmonic column, and checks the Bernoulli numerators directly through 1013. The option `--sample-only` runs just the comparison. The main scan works modulo $p$ with unsigned 64-bit arithmetic. The largest numerator in matrix elimination is below $2p^2<2^{63}$, and binomial coefficients through row 48 fit in 64 bits. It checks independence by eliminating below each nonzero pivot using cross multiplication.

[IrregularTable.lean](IrregularTable.lean) checks the degree inequality, cyclic-sum identity and elimination of the harmonic column given the rank hypothesis. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/IrregularTable.lean` from `notes/uniform-fermat/lean`. The table, the character calculation and the rank computations are external to Lean.
