# Abelian quotients in semisimple adelic groups

**Series III · Uniformity in Arithmetic Geometry** &nbsp; [Collection](../../) · [Paper · 15 pages](levels.pdf) · [LaTeX](levels.tex) · [Reproduce the checks](#reproducing-the-checks)

An open subgroup of a matrix group can have many more abelian quotients than the ambient group. How much can be lost on passing to its commutator? For the group acting on elliptic curve torsion, there are sharp answers for both the index and the first congruence level.

Let $G=\mathrm{GL}_2(\widehat{\mathbb Z})$, $D=\mathrm{SL}_2(\widehat{\mathbb Z})$ and let $U'$ be the closed commutator of an open subgroup $U$ of $G$. Write $\ell(U')$ for the least $m$ such that $U'$ contains the principal kernel of $D$ modulo $m$.

**[Theorems 6 and 7](levels.pdf#page=8).** With Euler’s constant $\gamma$, as $X$ tends to infinity,

$$
\max_{[G:U]\le X}[D:U']\sim
\frac{e^{2\gamma}}{\zeta(2)}X^2(\log\log X)^2,
\qquad
\max_{[G:U]\le X}\ell(U')\sim e^\gamma X\log\log X .
$$

Both equivalents hold even with surjective determinant. The same family attains both asymptotically. These are group bounds. Realizing such groups as Galois images is a separate question.

## Referee’s route

* [Theorem 1 and Corollary 4](levels.pdf#page=1) apply to a fixed semisimple group with integral simply connected images at almost all primes and fixed compact opens elsewhere. At index $n$ the abelianization has order at most $n^{1+o(1)}$. Locally the bound is linear, uniformly in the prime. The subgroup and its commutator contain principal kernels of levels $O(n)$ and $O(n^2)$ respectively. The residual subgroup argument uses [Larsen–Pink, Theorem 0.2](https://people.math.ethz.ch/~pinkri/ftp/LP5.pdf#page=2).
* [Theorem 5](levels.pdf#page=7) treats subgroups of $D$ itself. If $r(X)$ counts how many consecutive primes starting at five have product of $(p^2-1)/2$ within budget $X$, the maximum abelianization has order $X4^{r(X)}$ up to constant factors. The maximum commutator level has order $X2^{r(X)}$.
* [Theorem 6](levels.pdf#page=8) proves the exact local maximum of the commutator index divided by the squared subgroup index. It is $(p+1)/(p-1)$ at **every prime**, attained by a nonsplit Cartan preimage. [The dyadic argument](levels.pdf#page=10) uses cumulative input layers. It allows the first commutator layer to lose a scalar under squaring.
* [Theorem 7](levels.pdf#page=11) computes supported levels, including when the projections at two and three are linked. For the lower bounds use Cartan preimages through $(\log X)/4$ and one additional upper triangular preimage to fill the remaining budget.

## Reproducing the checks

In this directory, with Python 3.9 or later, a C++17 compiler and Tectonic, run

```sh
python3 -B linear-controls.py
python3 -B rankone.py
c++ -std=c++17 -O3 census.cpp -o census
./census
tectonic levels.tex
```

The [Cartan](linear-controls.py) and [root subgroup](rankone.py) checks use matrices modulo $p^2$. The [census](census.cpp) enumerates all 32,296 subgroups across the six moduli in the table on [page 14](levels.pdf#page=14). It tests the two maxima in the finite quotients, including 428 subgroups with linked projections modulo 6.

From the repository root using the [pinned Lean 4.36.0 environment](../../../notes/abelian-varieties/verification/), run

```sh
cd notes/abelian-varieties/verification
lake env bash ../../../collection/iii/commutators/replay.sh
```

[Growth.lean](Growth.lean) verifies a filtration insertion identity and bracket compatibility. [Layers.lean](Layers.lean) proves that passing to cumulative input spaces preserves the bracket inclusions and does not increase the cost. It also checks the depth sum given the three independent bracket contributions. [The script](replay.sh) compiles both files and replays them with `leanchecker`. The residual group theory, matrix calculations at arbitrary depth and asymptotic estimates are written proofs.
