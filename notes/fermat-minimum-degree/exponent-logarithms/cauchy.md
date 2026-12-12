# Computing specialization constraints from two calibrated equations

**Computer-assisted proof draft.** This gives $D(p)=p-7$ at 70 additional primes between 1000 and 5000. All are regular and congruent to one modulo six. It uses just the two rows of indices 8 and 10. The rational sixth-root pair fixes all required regulator constants. In 14 cases index 8 alone suffices, and there is also an argument for that index using division on the plane Jacobian. The geometry, local analysis and descent still require independent review.

## Calibrating two rows

Use the notation of [the moment transform](moments.md). Let $p\ge47$ be regular, $P=p-1=2g$, and take a rational effective divisor of degree at most $p-2$ away from the coordinate cusps in characteristic zero. Its noncuspidal reductions have multiplicities constant on Frobenius and permutation orbits by [exponent descent](../cyclotomic-reduction/exponent-orbits.md). In the notation of [(34)](primitive.md#removal-of-the-poles) and [(47)](moments.md#eliminating-the-squared-denominators) write
$$
 a=R_5(0),\qquad c=R_7(0),\qquad u=R'_8(0),\qquad s=R'_{10}(0).
$$
Use subscript $G$ for evaluation on just the rational divisor consisting of the two sixth-root points. The necessary equations are
$$
  u=k a,\qquad s=l c+\tfrac12\beta_5 a,\qquad
  k=\frac{u_G}{a_G},\qquad l=\frac{s_G-\tfrac12\beta_5 a_G}{c_G}.           \tag{92}
$$
Indeed apply [the coordinate-symbol argument](full.md), i.e. (48) at $n=8,10$. By (47) and the cancellation following it, these are exactly the two derivatives (37). In that formula $R_3=0$, $C(4,4)=1/2$, and the other two coefficients are $k=\beta_3 C(2,4)$ and $l=\beta_3 C(2,6)$. Apply the same identities to $G$. For $\beta_j=B_{p-j}/(p-j)$ one has
$$
 \frac{A_j(G)}{\beta_j}=-(2^{p-j}-1)(3^{p-j}-1).
$$
In fact the product in (46) is $\Phi_6(T)=(T^6-1)(T-1)/((T^3-1)(T^2-1))$. Use the coefficient $B_m/(m\,m!)$ at even $m=p-j$ in $\log((e^h-1)/h)$, obtained by differentiation. The three ratios at $j=3,5,7$ are $-2/3,-25/27,-637/648$. Hence
$$
 a_G=7\beta_5/27,\qquad c_G=205\beta_7/648.
$$
Both are nonzero by regularity and the prime bound. This proves (92) and gives a way of computing the two constants without solving any exterior systems.

## A second argument for index eight

Here we use [the plane division argument](plane.md) and [the homogeneous equations](homogeneous.md). We explain why (81) can also be used after subtracting the special local direction. Use $U$ for the quotient parameter. On every wild block take the integral logarithm of the pushed forward rational divisor class, as justified in [the passage to a digit](residue-test.md#passing-from-residue-classes-to-the-logarithm-digit). Its digit on that block alone belongs to the space used in (81). Indeed pull the class back to the plane Jacobian. On the indicated block the log is multiplied by $p$, the degree of the quotient map. It vanishes on the others by the deck action of the kernel of the quotient. The differentials on the quotient pull back to $\eta_{ab}$ by $t=x^p$, $v=xy^r$.

One may enlarge the space of digits in that proof by the [directions $D$ in (29)](bernoulli.md#the-local-direction) on the wild blocks, including their permutations. Here are details of the lifting step. For $j=3,5,7$ put $N=P-1-j$. The local class $L$ producing $D$ has free depth at least $g-1$. Pull it back, apply the homogeneous operation of degree $N+P$ and divide by $p^2$ as there. The action of each deck difference on this block belongs to the maximal ideal of the cyclic endomorphism ring. Thus one may perform the operation **on the cyclic factor** before pulling back, with remaining free depth at least
$$
              g-1+N+P-2P=g-2-j\ge1.
$$
Take a representative divisible by the cyclic deck difference and then project to character $N$. Its pullback has trivial $f_1$ evaluation since it is divisible by $\tau_x-1$. This works for every permutation too, since every one of the three coordinate deck generators acts on the cyclic factor by a nonidentity power of the cyclic generator.

For any combined test annihilating (67) choose the local representative supplied by plane interpolation. Subtract the local representatives just constructed. Its evaluation is unchanged and its logarithm is now the specified target for the rational classes alone. After multiplying back by $p^2$ the discrepancy is local torsion. Thus the detection and torsion argument applies exactly as in (81). The first three zeros for the extra inputs follow from (29) and (27). The enlarged space is permutation stable, so the symmetrization still applies.

On a wild block subtract a multiple of $D$ so as to kill $W_{-2}$. By [(32)–(34)](primitive.md#removal-of-the-poles) the remaining $W_{1-n}$ for $n=5,8$ are $R_n(U)$. At $j=7$ the coefficient on $W_{-6}$ in (81) is zero since there is no symmetric form of degree one. The coefficient on $W_{-4}$ is a constant times $J=U(1-U)$. This constant is common to the divisor and $G$. By (35), $R_5$ is a multiple of $\Delta$ and $R_8$ a multiple of $\Delta J$. There exists a wild parameter with $\Delta\ne0$ since every nonwild parameter is a double root of $\ell$ by [the critical value calculation](fourth.md#an-analytic-disk-through-the-three-cusps), and at most three parameters are zeros of $\Delta$. Thus $R_8$ is the same constant times $J R_5$ identically for both divisors. Differentiating at zero proves the first equation of (92).

## Inverting the derivative

Subtract a multiple of $G$ in the residue field to make the total noncuspidal mass zero. This does not affect the equations. With $\ell(z)=\sum_{i=1}^P z^i/i$ put
$$
 U(z)=\ell(z)\sum_y\frac{m_y}{z-y},\qquad
 \mathcal A(X)=\sum_{j=3,5,\ldots,p-2} A_j X^j .
$$
The sum runs over noncuspidal reductions. The following formulas amount to a change of basis for inversion-symmetric multiplicities of total mass zero:
$$
 [z^{k-1}]U(z)=\mathcal A'(k)\quad (1\le k\le P),\qquad
 A_j=-\frac1j\sum_{k=1}^P k^{1-j}[z^{k-1}]U(z).                               \tag{93}
$$
Indeed $S(k)=\sum_y m_y y^k/(1-y)^p=-\mathcal A(k)$ on the nonzero residues by the power sums, inversion and $\ell(y)=0$. This holds also at zero since inversion gives $2S(0)=\sum m_y=0$. Apply the operator $\mathcal C$ of [the moment calculation](moments.md#eliminating-the-squared-denominators). On the one hand this gives $\mathcal A'(k)$. On the other, by unwrapping the terms across $p$, it gives
$$
 \sum_{t=0}^{k-1}\sum_y\frac{m_y y^t}{t-k}
   =-[z^k]\ell(z)\sum_y\frac{m_y}{1-yz}=[z^{k-1}]U(z).
$$
The last step uses inversion and zero mass. The second equation follows by summing against $k^{1-j}$. In the code, if $k=\pm h^r$ for a primitive root $h$ and $j=2i+1$, the exponent $-2ir=i(i+1)+r(r+1)-(i+r)(i+r+1)$ allows one polynomial product for each functional.

## The arithmetic blocks

Use $v=z(1-z)$, $Q=1-v$, $t=Q^3/v^2$, $d=\lfloor(g-1)/3\rfloor$, $b=g-1-3d$ and $T=T_p$ from [(49)](moments.md#one-variable-for-each-geometric-orbit). For each distinct monic irreducible factor $f$ of $T$ write
$$
 n=\deg f,\qquad H_f=v^{2n} f(t),\qquad
 U_f=\frac1e\left(\frac{\ell}{H_f}H_f'-3n\frac{\ell}{Q}Q'\right),
$$
where $e=2$ if $f=t-27/4$ and $e=1$ otherwise. This is (93)'s numerator for multiplicity one on the entire block and the correction on $G$. Indeed $H_f$ has $6n/e$ distinct roots, exactly the permutations and Frobenius conjugates, each repeated $e$ times. The correction subtracts $3n/e$ at each of the two sixth roots. The line multiplicity on the block is $e\,\mathrm{ord}_f(T)$. We check that the total line cost equals $6d$ and that both rows kill it.

There is also a version without factoring. Write
$$
 \frac{U(z)}{\ell(z)}\,dz=\frac{B(t)}{tT(t)}\,dt,\qquad \deg B<d.
$$
Indeed the right hand differential can be chosen by prescribing simple poles of residue $m_y/e$ at the corresponding distinct roots of $T$, with a compensating residue at zero and no pole at infinity. Pullback multiplies residues by ramification indices, including three above zero, so the difference is regular everywhere and vanishes. Since $t'=-\Delta Q^2/v^3$, we have $U=-\Delta Q^{b-1}v^{2d}B(t)$. The line gives $B=tT'-dT$.

Let $\lambda(F)$ be the coefficient of $t^{-1}$ at infinity in $FB/(tT)$. It is a functional on $\mathbb F_p[t]/(tT)$ vanishing on constants. All such functionals arise uniquely, by the nondegenerate coefficient pairing (pair a nonzero numerator with a monomial making the leading power $-1$). For arithmetic multiplicities impose
$$
                      \lambda(t^{pi}-t^i)=0,\qquad 1\le i\le d.             \tag{94}
$$
These conditions kill nilpotents by iteration of Frobenius, so the differential has at most simple poles. In detail $\lambda$ annihilates all multiples of the squarefree part $D$ of $tT$, so $DB/(tT)$ is polynomial by testing against all monomials. On each field factor of the reduced algebra, the Frobenius-invariant functionals are scalar multiples of the trace by trace duality. Thus residues at conjugate poles agree and lie in the prime field. Conversely those residues give (94). With the zero-mass correction there is exactly one dimension per distinct irreducible factor of $T$.

## Finite results

The following primes use only the first equation:

1021, 1063, 1459, 1867, 1999, 2029, 2179, 2203, 2281, 3163, 3307, 3361, 3907, 4111.

The following use both:

1009, 1051, 1069, 1087, 1171, 1231, 1249, 1321, 1399, 1423, 1447, 1453, 1543, 1549, 1567, 1579, 1747, 1801, 1861, 2011, 2083, 2161, 2221, 2287, 2341, 2473, 2521, 2593, 2617, 2677, 2797, 2803, 2851, 2887, 3121, 3169, 3217, 3253, 3259, 3343, 3673, 3769, 3877, 3943, 4153, 4201, 4327, 4363, 4423, 4513, 4549, 4567, 4603, 4651, 4729, 4759.

In each case the [Lean bounds](NinthCertificates.lean) imply that any positive nonstandard cost is at least $6d=p-7$. The inputs are block sizes divided by six and the two left-minus-right differences in (92) multiplied by 8 and 10 respectively. There are no $e=2$ blocks among these examples. In the first group we zero the second row and adjoin one auxiliary block of cost one with column $(0,1)$. Any actual pattern extends with auxiliary multiplicity zero. The checker solves for two pivot multiplicities modulo $p$ and exhausts the rest below the cost bound. For any putative non-torsion point of smaller degree its rational orbit must therefore specialize entirely to the five standard points. [The split argument](poles.md) forces support there already in characteristic zero. The residual distinguished-line divisor supplies the opposite bound, as in [the earlier cases](../README.md).

## Reproduction

Run with assertions enabled, using python-flint:

- `python cauchy.py` checks (93) in the invariant basis against (49) and checks the dimension from (94) at the primes from 11 through 199.
- `python block_test.py` scans regular primes congruent to one modulo six between 1000 and 5000. It uses the inverse exponential series for the Bernoulli test and [the transform](cauchy.py) for (92). It checks the generated Lean declarations against the file. There are 161 candidate primes and 30,688 leaves for the 70 accepted certificates. The remaining 91 cases are undecided by this run. The program skips stabilizer-two blocks and stops individual unsuccessful searches after at most 200,000 leaves.
- `python block_replay.py` rebuilds the accepted inputs by a separate calculation. It checks irreducibility by powering and gcds, checks the complete product on the line, and uses Newton power sums weighted by $(1-y^p)^{-1}$ and its square. It computes the two derivatives from $J-I-\sum k^{-n}D(k)$ in the [derivation of (47)](moments.md#eliminating-the-squared-denominators) and the three Bernoulli factors by power sums modulo $p^2$. Thus it avoids (93) and the Bernoulli matrix.

From `notes/uniform-fermat/lean` run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/NinthCertificates.lean`. The `large_` theorems verify the integer implications given these inputs. Neither the derivation of (92) nor conversion from the prime to the block table is formalized.
