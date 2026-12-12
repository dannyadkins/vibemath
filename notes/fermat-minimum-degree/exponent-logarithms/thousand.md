# Minimum-degree computations through exponent 997

**Computer-assisted proof drafts.** These 49 cases complete the coverage of all 164 primes from 11 through 997. They require independent verification of the arithmetic and geometry. There is no use of a height conjecture in these finite tests. The [Lean checks](HigherCertificates.lean) cover the numerical lower bounds given the reduced matrices.

Use the [specialization symmetry test](../cyclotomic-reduction/irregular-symmetry.md) and take each block once as a variable. Its cost is its number of distinct roots divided by six. Multiplicities in a candidate divisor are arbitrary nonnegative integers. The driver checks the total degree using the actual multiplicities of the distinguished-line reduction, which can include double blocks. In particular the displayed costs alone need not sum to the proposed degree divided by six.

* At 691 and 877 use [the fourth kernel at irregular primes](irregular-four.md). At 691 the exceptional depths are 678 and 490, the nonvanishing tests give 61 and 12 and the split witness is 6911. At 877 the exceptional depth is 8, the test gives 477 and the split witness is 14033. These two cases use only the first two congruences.
* For every other row use the [eighth kernel](higher.md), including the test with $k=10$ in the character exclusions. Use $r=3$ at 619 and $r=2$ elsewhere. The formulas for arbitrary $r$ in that argument are unchanged. Each parameter passes the wildness and normalization checks, and the driver computes the split witnesses and the three coefficients of the action. All four rows are used in the matrix reduction, even when a subset would suffice.
* Use the [ordinary and large-cusp rank tests](README.md#the-finite-rank-certificates) at each prime. At 701 the test using only wild quotients failed. This is a regular prime and the [additional parameter argument](poles.md#all-quotient-parameters-at-regular-primes) permits the twelve extra quotients. The full matrix has 2097 rows and rank 1967. The large-cusp intervals end at 523, 609, 652, 674, 685, 690 and 695. On the last interval the ranks are 2080 and 2075. At the other primes the wild quotients suffice.

Thus a smaller non-torsion orbit would require a nonempty combination of nonstandard blocks satisfying the congruences. The cost bounds exclude these, and the distinguished line supplies the matching upper bound.

## Finite results

| $p$ | $D(p)$ | $r$ | Kernel length | Block costs |
|---:|---:|---:|---:|:---|
| 607 | 600 | 2 | 8 | 4, 9, 19, 68 |
| 613 | 606 | 2 | 8 | 19, 19, 63 |
| 617 | 612 | 2 | 8 | 1, 3, 3, 37, 58 |
| 619 | 612 | 3 | 8 | 1, 1, 2, 29, 68 |
| 631 | 624 | 2 | 8 | 1, 1, 2, 5, 10, 27, 58 |
| 641 | 636 | 2 | 8 | 1, 4, 5, 6, 7, 10, 22, 51 |
| 643 | 636 | 2 | 8 | 1, 1, 3, 16, 24, 61 |
| 647 | 642 | 2 | 8 | 1, 6, 50, 50 |
| 653 | 648 | 2 | 8 | 2, 2, 7, 27, 35, 35 |
| 659 | 654 | 2 | 8 | 1, 2, 5, 8, 93 |
| 661 | 654 | 2 | 8 | 1, 5, 34, 69 |
| 673 | 666 | 2 | 8 | 2, 2, 13, 15, 29, 50 |
| 677 | 672 | 2 | 8 | 2, 3, 5, 6, 21, 75 |
| 683 | 678 | 2 | 8 | 1, 1, 3, 5, 50, 53 |
| 691 | 684 | 2 | 4 | 1, 2, 3, 10, 97 |
| 701 | 696 | 2 | 8 | 1, 1, 2, 2, 3, 3, 102 |
| 709 | 702 | 2 | 8 | 1, 2, 8, 13, 19, 74 |
| 719 | 714 | 2 | 8 | 1, 1, 5, 7, 105 |
| 727 | 720 | 2 | 8 | 1, 1, 1, 2, 25, 90 |
| 733 | 726 | 2 | 8 | 4, 5, 46, 66 |
| 743 | 738 | 2 | 8 | 2, 11, 51, 59 |
| 751 | 744 | 2 | 8 | 2, 15, 19, 88 |
| 757 | 750 | 2 | 8 | 1, 2, 8, 12, 14, 87 |
| 761 | 756 | 2 | 8 | 1, 3, 7, 53, 62 |
| 769 | 762 | 2 | 8 | 1, 5, 13, 21, 42, 45 |
| 773 | 768 | 2 | 8 | 5, 29, 42, 52 |
| 787 | 780 | 2 | 8 | 1, 4, 5, 8, 111 |
| 797 | 792 | 2 | 8 | 1, 3, 16, 29, 83 |
| 809 | 804 | 2 | 8 | 1, 1, 5, 27, 100 |
| 811 | 804 | 2 | 8 | 35, 99 |
| 821 | 816 | 2 | 8 | 3, 5, 6, 7, 22, 93 |
| 827 | 822 | 2 | 8 | 7, 63, 67 |
| 839 | 834 | 2 | 8 | 1, 1, 3, 5, 15, 22, 92 |
| 857 | 852 | 2 | 8 | 1, 1, 1, 34, 104 |
| 863 | 858 | 2 | 8 | 5, 7, 8, 9, 32, 33, 49 |
| 877 | 870 | 2 | 4 | 1, 3, 9, 36, 38, 58 |
| 881 | 876 | 2 | 8 | 3, 5, 9, 17, 112 |
| 883 | 876 | 2 | 8 | 1, 3, 4, 4, 19, 32, 83 |
| 887 | 882 | 2 | 8 | 1, 1, 3, 4, 29, 43, 65 |
| 907 | 900 | 2 | 8 | 1, 1, 1, 4, 142 |
| 911 | 906 | 2 | 8 | 1, 6, 143 |
| 919 | 912 | 2 | 8 | 2, 3, 9, 23, 115 |
| 929 | 924 | 2 | 8 | 1, 5, 19, 20, 21, 87 |
| 937 | 930 | 2 | 8 | 1, 4, 16, 17, 39, 78 |
| 941 | 936 | 2 | 8 | 1, 6, 29, 120 |
| 953 | 948 | 2 | 8 | 5, 153 |
| 971 | 966 | 2 | 8 | 1, 1, 20, 51, 87 |
| 977 | 972 | 2 | 8 | 1, 1, 15, 144 |
| 997 | 990 | 2 | 8 | 1, 1, 1, 2, 2, 6, 6, 33, 113 |

## Reproduction and scope

Run `python thousand.py` with python-flint, assertions enabled and a C++17 compiler. The driver checks the coverage of the tables, recomputes the specialization data and verifies the inputs to [the kernel certificates](HigherCertificates.lean) as in [the higher comparison](higher.md#verification-and-limits). It runs all 49 rank tests. The option `--skip-rank` omits the latter for faster comparisons. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/HigherCertificates.lean` from `notes/uniform-fermat/lean` for the lower bounds.

The [coverage audit](thousand.py) checks for missing and repeated exponents and verifies the degree labels across the four previous tables and this one. The first eight exponents, 11 through 37, are entered separately. The other 156 each have a numerical bound in exactly one of [OrbitCertificates](OrbitCertificates.lean), [NinthCertificates](NinthCertificates.lean) and [HigherCertificates](HigherCertificates.lean). This accounting does not formalize the arithmetic input or settle any larger prime.
