# A small missing index and an unrestricted second index

**Computer-assisted research draft.** Suppose the missing odd characters
$$
 I=\{j:3\le j\le p-2,\ j\text{ odd},\ p\mid\operatorname{num} B_{p-j}\}
$$
are precisely $a<b$ with $a\le511$. For every prime $p\ge11$ under this condition, a rational effective divisor of degree through $p-1$ on $X^p+Y^p+Z^p=0$ has permutation-invariant noncuspidal multiplicities in reduction at $p$. The larger index is unrestricted.

This covers, for example, the case of an irregularity-two prime with $p\mid\operatorname{num}B_{p-3}$. The proof treats the second character as an unknown multiplicative function. The arithmetic inputs from the [character test](irregular-index.md) and the calculation require independent review. This does not give a minimum degree by itself.

## A recurrence with three scalar inputs

For $p<2^{31}$ use the [table calculation](irregular-table.md). Assume henceforth $p>2^{31}$. If $b\le523$, use [(109)](period-shift.md) with $J=523$, $B=0$. Suppose $b>523$ and symmetry fails. With the notation of [(110)](period-shift.md#a-relation-on-an-interval), put $P=p-1=2g$ and $M=\min(b,P-L)$, with $L\le g-1$ the largest cusp loss. Thus $M>523$. For every even $2\le n\le M$ we have $e_b(n-1)=0$. If $x_b=0$, the [single-index proof](irregular-index.md#the-multiplicative-contradiction) for $a$ applies directly, since it only needs even steps through $\max(a-1,8)$. Take $x_b=1$ by rescaling, and put
$$
          c=x_a,\qquad d=y_a,\qquad f(i)=i^{-b},\qquad x=f(2).
$$

Eliminate $y_1$ with $n=2$. Write $H_k=\sum_{i=1}^k1/i$ and
$$
        R_a(n)=h_a(n)-n^{-a}-(2-2\cdot2^{-a})H_{n-1}.
$$
Equation (110) becomes
$$
 \sum_{i=1}^n(-1)^{i-1}\binom ni f(i)-f(n)
             =(2-2x)H_{n-1}-cR_a(n)+d e_a(n-1).                               \tag{114}
$$
Beginning with $f(1)=1$, $f(2)=x$, determine $f(n)=xf(n/2)$ at the even step $n\ge4$. Now (114) specifies $f(n-1)$ since its coefficient is $n$. Thus one obtains formal expressions
$$
                   f(i)=A_i(x)+cB_i(x)+dC_i(x)
$$
over $\mathbb Q[x]$, with denominators supported on primes at most the final step.

## The composite equations

Use only the steps through
$$
 N=\begin{cases}
        80 & a\le13,\\
        2a+6 &15\le a\le35,\\
        36 &37\le a\le511 .
    \end{cases}
$$
For every odd composite $n-1=uv$ with $3\le u\le v$, form the coefficients of $f(u)f(v)-f(n-1)$ on
$$
                            1,\ c,\ d,\ c^2,\ cd,\ d^2 .
$$
These are rows of a polynomial matrix $A(x)$. Discard identically zero columns. In order, the column counts for $a\le7$, $9\le a\le13$, $15\le a\le35$ and $37\le a\le511$ are $6,5,4,3$. In the last range the columns are $1,c,c^2$. In all earlier ranges the first four columns survive.

The following three solutions over $\mathbb Q$ are useful even in characteristics where two first coordinates coincide.
$$
\begin{array}{c|ccc|c}
      & x & c & d & f(i)\\\hline
  1   & 1 & 0 & 0 & 1\\
  2   & 1/2 & 0 & 0 & 1/i\\
  3   & 2^{-a} & -1 & 0 & i^{-a}
\end{array}
$$
They satisfy (114) by the binomial theorem, the harmonic binomial identity and the definition of $R_a$ respectively. Hence every maximal minor using all columns is divisible by
$$
                           h(x)=(x-1)(2x-1)(2^a x-1).
$$

The [integer calculation](two_indices.py) below proves that the quotients of the selected minors by $h$ have no common root over any field of characteristic greater than 2048. In particular at the actual $x$ at least one of these minors vanishes to order exactly the multiplicity of $x$ as a root of $h$. Since there is a nonzero solution, this multiplicity is positive. The nullity of $A(x)$ at that value is at most the multiplicity. Indeed, after a constant invertible change of basis taking the first columns to a basis of the kernel, each such column of the polynomial matrix vanishes at $x$, giving a linear factor in every determinant.

For a simple root this leaves exactly the displayed vector with first entry one. If two roots coincide, they must be the third with one of the first two. Their vectors remain independent by the $c$ column, so they span the kernel. On this span the coordinate for $c^2$ is minus the coordinate for $c$. Thus $c(c+1)=0$ and again the proposed vector is one of those displayed. In particular $d=0$ whenever that column is present.

## Recovering the last coefficient

If $a\ge37$, let $f_0$ be the chosen solution from the table. We know $x,c$ but the $d$ column has yet to appear. Agreement of $f$ and $f_0$ extends through $a-1$ using (114) since $e_a(n-1)$ is zero at these steps. Every even $n\le a+11$ still gives agreement by doubling, since $n/2<a$. For odd $a\le l\le a+10$ write
$$
                   (l+1)!\,(f(l)-f_0(l))=d D_l .
$$
The integers $D_l$ are given by
$$
 D_l=[T^{l-a}]\prod_{i=1}^l(1+iT)
       -\sum_{\substack{a\le k<l\\ k\text{ odd}}}
                         \frac{l!}{(k+1)!}\binom{l+1}k D_k .
$$
Indeed subtract the two recurrences at $n=l+1$ and multiply by $l!$. The term from the elementary harmonic sum gives the first coefficient by reversing the product. Every composite $l$ in this interval has both proper factors in a nontrivial factorization below $a$, hence $dD_l=0$ by multiplicativity. For each of the 238 lower indices in this range, the gcd of the $D_l$ at these composite arguments is nonzero and supported on primes at most 2048. This is the `tail` check. It gives $d=0$ in all cases.

Now (114) gives agreement through $M-1$ with a function $i^{-u}$ for $u=0,1,a$. Thus $X^{b-u}-1$ vanishes at $1,\ldots,M-1$. If $M=b$ use the [two additional roots by doubling](irregular-index.md#the-multiplicative-contradiction), namely $b+1,b+3<p$ since $b\le p-4$. There are more roots than the degree. Otherwise $M\ge g+1$. If needed, doubling an integer at most $g$ supplies one more root above $g$, for instance $2g$. A proper subgroup of $\mathbb F_p^\times$ has size at most $g$, while $0<b-u<P$. This gives the final contradiction.

## Replaying the integer calculation

Run `python two_indices.py` with python-flint and assertions enabled. The program uses fraction-free elimination over $\mathbb Q[x]$ and checks exact division at every step. The pseudorandom samples select sets of rows for the determinants. For each nonzero determinant divide by $h$ and take the numerator over a common denominator. Denominators are units at every prime in question, since the matrix entries use only primes through $N$ and the leading coefficient of $h$ is a power of two.

A nonzero integer resultant of two numerator polynomials restricts all possible bad primes to its divisors. Taking gcds with further resultants is allowed. Remove factors supported on $2048!$. For the remaining modulus $m$, run polynomial Euclidean reduction by pseudo-remainders. Whenever the leading coefficient has a nontrivial gcd $d'$ with $m$, restart separately modulo $d'$ and modulo the part of $m$ supported away from $d'$. These smaller moduli cover all its prime divisors. With unit leading coefficients the pseudo-remainders preserve simultaneous vanishing in every residue characteristic under consideration. Reaching a unit constant certifies that part of the modulus. Further minors can be added until every prime has been excluded. The program obtains this conclusion for all 255 choices of $a$, with 884 nonzero minors used in total. The greatest offset needed in the composite calculation is ten.

[TwoIndices.lean](TwoIndices.lean) checks the linear recurrence arithmetic, the product expansion, the collision argument given the spanning vectors, a quotient identity for roots, the composite implication and endpoint bounds. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/TwoIndices.lean` from `notes/uniform-fermat/lean`. See also [IrregularIndex.lean](IrregularIndex.lean) for recurrence uniqueness and the two added roots. The matrix construction, nullity argument, integer computation and arithmetic geometry remain outside Lean.
