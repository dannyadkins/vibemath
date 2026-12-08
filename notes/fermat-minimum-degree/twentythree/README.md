# Quadratic points at Fermat exponent 23

The only points of exact degree two on $F_{23}:X^{23}+Y^{23}+Z^{23}=0$ are the pair $T_0$ consisting of $(\omega:\omega^2:1)$ and its conjugate, where $\omega^2+\omega+1=0$. The argument below gives the preliminary bounds $3\le D(23)\le18$. It uses the published rank bound for one quotient and a finite computation. The proof awaits independent review.

## A rational logarithm direction

On $Z=1$, use the quotient $H:v^{23}=t(1-t)^3$ with $t=-x^{23}$ and $v=xy^3$. Its Jacobian has rational rank at most two. Indeed for $(a,b,c)=(1,3,-4)$ the criterion $-2abc\,q(a^a b^b c^c)$ is $7\bmod 23$, a nonsquare, where $q(z)=(z^{22}-1)/23\bmod 23$ on 23-adic units. This is the wild non-split case of the rank bound after Theorem 1.6. We use the six maps obtained by permuting the Fermat coordinates. [McCallum–Tzermias](https://archive.math.arizona.edu/wmc/Research/McCallumTzermiasFinal.pdf)

Write $I$ for the point of $H$ above infinity and $B$ for the image divisor of $T_0$. At one geometric point of $B$ we have $t=1+\omega$, $v=\omega$. Put $N=667$ and $U=t^2-t+1$, a parameter at each point of $B$. The following calculation produces a rational class $W=N[B-2I]$ in the first congruence kernel of $\operatorname{Jac}(H)$ at 2.

Use the functions
$$
v^j(1-t)^{-\lfloor3j/23\rfloor}t^e U^i,
\qquad 0\le j<23,\quad 0\le e\le1,\quad i\ge0,
$$
with pole order $4j-23\lfloor3j/23\rfloor+23(e+2i)\le2N$ at $I$. They have no other poles. At the point over $t=1$, the orders of $v$ and $1-t$ are 3 and 23. The pole orders at $I$ are distinct, first by reduction modulo 23 and then by the parity of $e$. Expand at $B$ modulo two in $U$ over $\mathbb F_4$. Binary elimination on the first $N$ coefficients gives a one-dimensional kernel. Its nonzero section therefore cuts $NB$ on the special fiber, by the pole bound and conjugation. This construction replaces the Hermitian tangent sections used at exponent 19.

Lift its coefficients as zeros and ones, calling the function $G$. For $b=1,2$, set $L=bN$, and use precision $4b$. The principal part comparing $G^b$ with $U^L$ gives, against a differential $f(U)dU$, the binary coordinate
$$
\operatorname{Tr}_{\mathbb F_4/\mathbb F_2}[U^{L-1}]
\frac{(G^b\bmod U^L)/(2b)}{(G^b\bmod2)/U^L} f(U)\pmod2 .
$$
This is the square-zero comparison and Serre duality calculation in the [exponent-19 proof](../nineteen/fermat-nineteen-exact.pdf). For $i+j+k=23$, $i,j,k>0$, $j\equiv3i\bmod23$, the Fermat adjunction forms pulled back from $H$ have $f=x^{i-23}y^{j-23}$ modulo two in this chart, since $dU/dt=1\bmod2$. The code gets binary vectors 1399 for $W\bmod4$ and 1789 for $2W\bmod8$, least significant bit first in order of increasing $i$. In particular the saturated rational logarithm space contains a primitive vector reducing to 1789, by taking $\log(2W)/4$.

## The seven residue disks

Raising to the 23rd power is bijective over both $\mathbb F_2$ and $\mathbb F_4$. The degree-two residue divisors are the six unordered rational cusp pairs with repetitions and $\overline T_0$. Each has a rational lift $D_0$ on the same support. Suppose a rational divisor differs from it, and write its signed elementary displacements in each cluster of multiplicity $m$ as $2^s z_1,\ldots,2^s z_m$ where $s\ge1$ is maximal across the joint tuple and some digit is odd.

In the local parameter $u$ centered at the specified lift, the first digit of the integral of $f(u)du$ on the difference, after division by $2^s$, is the trace of
$$
\sum_{j=1}^{m}[u^{j-1}]f\,\bar z_j
+\mathbf 1_{s=1}\sum_{j=1}^{m}[u^{2j-1}]f\,\bar z_j^2 .
$$
Expand $-2^{-s}\log(1+2^s\sum z_j T^j)$ and pair the coefficients with the differential. Terms of total degree three and higher vanish modulo two. For $s=1$ the surviving quadratic term is a square over the residue field. This calculation includes ramified quadratic lifts. In the Fermat chart the form is $x_{\rm free}^{w_{\rm free}-1}x_{\rm dep}^{w_{\rm dep}-23}du$ modulo two, with $w$ the permuted triple.

All six projected integral vectors must belong to the saturated rational logarithm space. For each of the seven disks, each of its three nonzero binary displacement vectors, and each of the two depth cases, their joint binary rank with 1789 is at least three. This contradicts the rank bound. Fermat's last theorem handles rational points. The section $X+Y+Z=0$ supplies the upper bound by removing the three simple cusps and the two simple primitive-cube-root points from its degree-23 intersection.

## Reproduction

In this directory, using the environment and pinned dependencies from [exponent 19](../nineteen/README.md), run

```sh
../nineteen/.venv/bin/python quadratic.py
```

The certificate reconstructs the section, its logarithm direction, and all 42 rank tests. Its finite computations use Python and FLINT.
