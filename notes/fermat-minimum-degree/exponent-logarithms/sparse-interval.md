# Missing characters above the midpoint

**Research draft.** For a prime $p\ge11$ put $P=p-1=2g$ and
$$
 I=\{a:3\le a\le p-2,\ a\text{ odd},\ p\mid\operatorname{num} B_{p-a}\}.
$$
Suppose $r=|I|\ge2$. Write $t=\min I-g$. Either of the following conditions suffices for permutation symmetry of the noncuspidal reductions of every rational effective divisor of degree through $p-1$ on $X^p+Y^p+Z^p=0$.

1. $r=2$ and $t>\sqrt p$.
2. For some integer $N\ge2$,
$$
                  t>\frac{2rP}{N}+\sqrt{(r-1)pN^{r-1}}.                     \tag{112}
$$

For example with $r$ fixed the second condition requires a gap of order $p^{r/(r+1)}$ by taking $N=\lceil p^{1/(r+1)}\rceil$. Thus for any fixed positive $\epsilon$ and fixed $r$, having $\min I>(1/2+\epsilon)p$ suffices for all sufficiently large primes. The [single-index proof](irregular-index.md) allows any position for $r=1$. The conclusion addresses one step of the minimum degree problem. It relies on the same arithmetic inputs as the [character test](irregular-index.md#the-three-tests-including-a-large-cusp) and needs independent review.

## Reflection leaves a sparse polynomial

Assume there is a failure of symmetry. Put $B=P-\min I=g-t$. Here $B\ge3$ since $B_2=1/6$ is never missing. Let $d$ be the noncuspidal count. By the [triangular moment argument](../cyclotomic-reduction/irregular-symmetry.md#reconstruction-in-finite-characteristic) in a failing full chart, $2d\ge\min I-1\ge g$. Consequently in every chart the loss $L=\lfloor c/(p-c)\rfloor$ at the cusp of size $c$ is at most two, since $c+d\le P$ gives $c<3(p-c)$.

Apply [(110)](period-shift.md#a-relation-on-an-interval) on the interval
$$
                   \mathcal I=[B+1,P-B]\quad\text{of length }2t.
$$
It is available since $B\ge L$. At every $m$ here the terms $h_a(m)$ and $e_a(m-1)$ for $a\in I$ all vanish. Precisely, $h_a$ vanishes by finite differences of $i^{P-a}$, and $e_a$ vanishes because $m-1<a$. We get
$$
  F(m)+y H_{m-1}=0,\qquad
  F(X)=\sum_{a\in I}x_a X^{P-a}\ne0,\qquad H_j=\sum_{i=1}^j1/i.
$$
Since $F$ is odd and $H_{p-1-m}=H_m$, adding the equation at $p-m$ gives $y(H_{m-1}+H_m)=0$. Now subtract the equations for this sum at $g$ and $g-1$. The factor $1/g+1/(g-1)$ is nonzero, and the four underlying arguments are in $\mathcal I$ since $t\ge2$. Hence $y=0$.

The remaining task is to bound an interval of zeros of a nonzero sparse polynomial **over the prime field**. Complex estimates below are used only to count elements of subsets of the field.

## A weighted interval count

Let $W(x)$ be the number of representations $x=B+1+i+j$ for $0\le i,j<t$, divided by $t$. It is supported on $\mathcal I$, takes values between zero and one and sums to $t$. For the unnormalized additive Fourier transform on $\mathbb F_p$,
$$
                         \sum_b|\widehat W(b)|=p .
$$
In fact the absolute value of the transform is the squared absolute value of the transform of the length-$t$ indicator divided by $t$. The sum follows by orthogonality.

If $F$ has just one term, it has no such roots. If it has two terms, all the points of $\mathcal I$ lie in one coset of the kernel of a nontrivial power map, by taking the ratio of the two terms. Choose a nontrivial complex multiplicative character $\chi$ trivial on that kernel and extend by zero at zero. It is constant on the interval. The additive transform of $\chi$ vanishes at zero and has constant magnitude on the other $P$ arguments by substitution. The identity $\sum_b|\widehat\chi(b)|^2=pP$ gives that magnitude as $\sqrt p$. Fourier inversion now gives $t=|\sum_x W(x)\chi(x)|\le\sqrt p$. This proves the first assertion.

For the second assertion we will use the following counting fact. Let $A$ be a union of cosets of an index-$D$ subgroup of $\mathbb F_p^\times$, and put $\delta=|A|/P$. Then
$$
       \left|\sum_x W(x)1_A(x)-\delta t\right|
                            \le\sqrt{pD\delta(1-\delta)}.                     \tag{113}
$$
Indeed set $f=1_A-\delta 1_{\mathbb F_p^\times}$. Its transform vanishes at zero and is constant on cosets on the nonzero frequencies. Every nonzero frequency comes with $P/D$ repetitions in the sum $\sum_b|\widehat f(b)|^2=pP\delta(1-\delta)$. This proves the transform bound, and the formula for $W$ gives (113).

## Rescaling the exponents without a coprimality assumption

After division by one monomial, write the function on the nonzero residues as $\sum_{i=1}^s c_i X^{b_i}$, where $s\le r$, $b_1=0$ and the $b_i$ are distinct modulo $P$. Use only nonzero coefficients. Divide $[0,P)$ into $N$ equal half-open intervals. For integers $0\le j\le N^{s-1}$ compare the boxes containing the least residues of the vectors $j(b_2,\ldots,b_s)$ modulo $P$. Subtract two vectors in a common box to obtain
$$
             1\le k\le N^{s-1},\qquad u_i\equiv k b_i\bmod P,\qquad
                       |u_i|<P/N,\qquad u_1=0.
$$
Put $D=\gcd(k,P)$ and $H=(\mathbb F_p^\times)^k$, of index $D$. On a coset $xH$ the values are parametrized by
$$
              \sum_u C_u(x)Y^u,\qquad
              C_u(x)=\sum_{i:u_i=u} c_i x^{b_i},\qquad Y\in\mathbb F_p^\times .
$$
Here we used the argument $xY^k$. Call a coset active when at least one $C_u(x)$ is nonzero. The definition is independent of the representative since changing $x$ by $Y^k$ multiplies $C_u$ by $Y^u$. On an active coset there are at most $(\max u_i-\min u_i)/D$ zeros. Indeed clear the least Laurent exponent and use the root bound, observing that each argument has $D$ preimages. Thus in the union $A$ of the active cosets there are fewer than $2P/N$ zeros in total.

To check the density of $A$, fix any nonempty block $u$ of size $w$. Visit the cosets in cyclic order using a generator $z$ of the field's multiplicative group. The values $C_u(z^j)$ are sums of $w$ powers with distinct bases $z^{b_i}$ and nonzero coefficients. They cannot vanish at $w$ consecutive indices by the Vandermonde determinant. Nonvanishing is periodic modulo $D$ by the coset property. Thus every cyclic window of length $w$ contains an active coset. Counting these windows gives $\delta\ge1/w\ge1/r$.

Now all of $\mathcal I$ consists of roots. Therefore
$$
       \delta t-\sqrt{pD\delta(1-\delta)}\le\sum_x W(x)1_A(x)\le 2P/N .
$$
Divide by $\delta$ and use $D\le N^{r-1}$. This contradicts (112), proving the second assertion.

## Verification

Run `python sparse_interval.py` with python-flint and assertions enabled. The [checks](sparse_interval.py) include 6,780 reflected terms and 113,698 tests of pairs of powers on the shortest middle interval with $t>\sqrt p$ for primes from 11 through 241. They also count roots and test (113) with exact integer arithmetic in 2,940 rescaling examples. Of these, 993 have $D=1$, 751 have $D>1$ with all blocks of size one and 1,196 have exponents that coincide after rescaling.

[SparseInterval.lean](SparseInterval.lean) checks the loss bound, cancellation at reflected arguments, the pigeonhole and Vandermonde steps, the ratio identity and the final inequality given the squared error bound. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/SparseInterval.lean` from `notes/uniform-fermat/lean`. The link to reduction, the finite differences, Fourier estimates and coset counting remain manuscript arguments.
