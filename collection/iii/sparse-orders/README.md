# Sparse exceptions to uniform Galois orders

**Series III · Uniformity in Arithmetic Geometry** &nbsp; [Collection](../../) · [Paper · 20 pages](scarcity.pdf) · [LaTeX](scarcity.tex) · [Checks](#reproducing-the-checks)

If two elliptic curves have isomorphic torsion at a large level, must they be isogenous? One can ask instead how many pairs could fail this test. This paper counts geometric classes over all number fields of bounded degree at once. It uses established results on isogenies, monodromy and CM points. No Diophantine conjecture is assumed.

## The quantifiers

Fix $\epsilon>0$. Count geometric isomorphism classes of abelian varieties with stable Faltings height at most $\log X$. The precise height normalization in the paper changes $X$ by a bounded factor.

**One exceptional set.** There is a set $E_\epsilon$ containing $O_{g,\epsilon}(X^\epsilon)$ classes up to that height in dimensions at most $g$. The same set works for every fixed dimension bound $g$ and number-field degree bound $d$. For two surviving geometrically simple varieties $A,B$ in the range below over a common field $K$ of degree at most $d$, one integer $D=D(g,d,\epsilon)$ kills the cokernel of

$$
\mathrm{Hom}_K(A,B)/n\ \longrightarrow\ \mathrm{Hom}_{G_K}(A[n],B[n])
$$

for every positive integer $n$. Thus isomorphic torsion with $n\nmid D$ implies a $K$-isogeny. See [the deduction on page 19](scarcity.pdf#page=19).

**A separate pair count.** Even before removing individual classes, only $O_{g,d,\epsilon}(X^\epsilon)$ ordered pairs of geometrically nonisogenous classes in the stated range admit models over some common field of degree at most $d$ with an equivariant torsion map of additive order above a fixed cutoff. Both heights are bounded. The cutoff can grow as $\epsilon$ decreases. This estimate allows infinitely many exceptional pairs.

**Range.** [Theorem 14](scarcity.pdf#page=15) covers every geometrically simple abelian variety through dimension seven and in every prime dimension. In any dimension it includes those with geometric endomorphism ring $\mathbb Z$, those with positive potential toric rank at some finite place, and the other types specified there.

| Additional conclusion | Scope |
|---|---|
| [Theorem 1](scarcity.pdf#page=2) | For a bounded list of pairwise geometrically nonisogenous surviving factors with endomorphism ring $\mathbb Z$, one integer bounds the index of the **linear span** of the joint Galois action, simultaneously at every prime and after all bounded-index restrictions. This is an order in a matrix algebra. A group index requires further arguments. |
| [Theorem 11](scarcity.pdf#page=11) and [Corollary 13](scarcity.pdf#page=15) | For a bounded list of surviving pairwise geometrically nonisogenous simple types in the range above, the isogeny, torsion-map and geometric Brauer invariant **exponents** are uniform throughout the category of products up to $K$-isogeny. Multiplicities can be arbitrary. Degree and cardinality bounds still require bounded total dimension. |

The earlier [Coleman paper](../../../notes/abelian-varieties/coleman/coleman.pdf) treats uniformity without a deletion under weak Bombieri–Lang over number fields.

## Referee’s route

1. [Proposition 5](scarcity.pdf#page=4) passes from rational to bounded-degree points via split forms. The real chart estimate in Lemma 4 uses [Binyamini–Novikov, Theorem 1](https://arxiv.org/pdf/1802.07577#page=2) at fixed derivative order.
2. [Lemmas 6–7 and Proposition 8](scarcity.pdf#page=5) control small curves. The integral monodromy list is taken on a fixed fine level before the varying presentation cover. If one factor is constant, only its projector is recovered.
3. [Lemma 9 and Proposition 10](scarcity.pdf#page=8) encode an order by a quotient of a power, using the [isogeny and discriminant estimates of Gaudron–Rémond](https://smf.emath.fr/system/files/filepdf/smf_mem_176_0.pdf#page=16). Deleting the higher endpoint of each bad pair makes the height count work.
4. [Sections 5–6](scarcity.pdf#page=10) use the Cayley transform, the bounded-degree locus and [Gaudron–Rémond, Theorems 1.3 and 1.5](https://smf.emath.fr/system/files/filepdf/smf_mem_176_0.pdf#page=12). [Lemma 15](scarcity.pdf#page=16) replaces the moving coordinates by a special point while retaining the constant Hodge information. Its finiteness step uses [Tsimerman, Theorem 5.1](https://arxiv.org/pdf/1506.01466#page=6). The positive toric rank case uses [Vasiu, Basic Theorem 1.2](https://arxiv.org/pdf/math/0408421#page=2) at the specified point and a separate argument for the very general group.

## Reproducing the checks

Run `python3 -B check.py` and `tectonic scarcity.tex` here. The [finite tests](check.py) include 23,780 right stabilizer tests, 625 Cayley transforms, and a triple on which the largest pairwise denominator does not suffice.

From the repository root in the [pinned Lean 4.36.0 environment](../../../notes/abelian-varieties/verification/), run

```sh
cd notes/abelian-varieties/verification
lake env bash ../../../collection/iii/sparse-orders/replay.sh
```

[Scarcity.lean](Scarcity.lean) proves the order and lattice implications, the finite pair count given its charging map, and the Cayley identities. [Deletion.lean](Deletion.lean) proves the graph criterion and constructs a single exceptional set from a countable collection of estimates and a growth comparison. The [replay](replay.sh) prints dependencies and checks both modules. The arithmetic input bounds, determinant estimates and geometric arguments are written proofs.
