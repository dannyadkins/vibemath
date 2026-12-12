# Lifting permutation symmetry beyond half the exponent

**Computer-assisted research draft.** Let $p=2g+1\ge11$ be regular. The following extends the [fourth-moment result](fourth-lift.md) using the same first-difference construction. The global and local arithmetic and the new comparisons and integer calculations require review.

1. At degree $d\le\min(g+28,p-6)$ every noncuspidal closed point of $X^p+Y^p+Z^p=0$ has a Galois orbit containing all its coordinate permutations. Outside the standard pair it has a nonstandard reduction, its degree is divisible by six, and its field has an $S_3$ subgroup of automorphisms.
2. Consequently, if $f$ is the least irreducible factor degree of the [invariant polynomial $T_p$](moments.md#one-variable-for-each-geometric-orbit), the least non-torsion degree is at least $\min(g+29,6f)$.
3. For a rational effective divisor with only standard reductions, the conclusion that it is already supported on the standard centers holds through degree $\min(g+80,p-6)$.

These are restrictions on a potential counterexample to the predicted minimum, which remains open for general $p$. For $p<10000$ these conclusions follow from the [earlier classification](ten-thousand.md). In that case the residual line point has all its permutations on the same closed point and has a nonstandard reduction by [the simple-root argument](lifted.md#why-reduction-modulo-p-suffices-for-the-degree). In what follows take $p>10000$.

## The two comparisons

For the first statement compare the orbit divisor $D$ with its image under a permutation, padding both sides at the cusps by rational centers as in [the earlier comparison](fourth-lift.md#a-comparison-in-terms-of-the-reductions). For the third statement it suffices to work one closed point at a time. Actual cusps of degree below $p-1$ are rational centers. For every noncuspidal closed point, [symmetry in reduction](../cyclotomic-reduction/exponent-orbits.md) gives equal multiplicities on the pair in either splitting type. Thus every torus cluster has size at most $g$. When all reductions are standard we compare directly with the centers taken with these multiplicities, which form a rational divisor.

As in the earlier comparison, suppose the divisors differ and take the first nonzero level of the differences of their elementary symmetric coefficients on all disks. The corresponding logarithm digit is given by (108)–(109) and the cusp terms of [the fourth-moment calculation](fourth-lift.md#a-comparison-in-terms-of-the-reductions), including its correction bounds. Write $F_i=W_{-i}$, using the rational expressions in $u$ when discussing poles. The sampled $F_3$ is zero. We recall two rules.

* A cusp of padded size $a$ costs $(a-3)_+$ poles for $F_3$, with a separate allowance of two degrees at infinity. Here $t_+=\max(0,t)$. At a torus node of size $s$ the cost is $(2s-7)_+$ off the prime field or $(s-6)_+$ on it. The latter includes removal of the node itself when $s\ge7$, with its value restored separately.
* If $F_3$ is identically zero as a rational function then the comparison succeeds. Indeed descend through the distinct positive orders, restore the omitted evaluations and use $F_1,F_0$ exactly as in the [proof after (115)](fourth-lift.md#a-comparison-in-terms-of-the-reductions). At every stage a cusp correction is below a compulsory ordinary term. All these arguments apply also to comparisons with centers.

For standard reductions we are left only with the nonsplit case. In the split case the $F_3$ cost including the allowance is at most $d+2<p-2$, so this case is complete.

## A shorter pole at each nonstandard node

For the permutation comparison only, assume $d\le g+28$. The following combination removes the possibility of a large pole at any nonstandard torus node outside the prime field. Use $S=1-u+u^2$ and $J=u(1-u)$. We have
$$
           F_5=h_0 J F_2,\quad F_7=a SJ F_2+bJ F_4,\quad
           F_9=c S^2J F_2+d_0 SJ F_4+eJ F_6
$$
at all the sample arguments, with $h_0=\beta_3/2,\ d_0=\beta_5/2$ nonzero. The first two equations are from [(26)](bernoulli.md) and [(81)](homogeneous.md). For the last one it suffices to use (152) and the [diagonal cochain argument](line-jets.md#two-annihilators) on every functional $\Lambda$ killing $b_3Z_7,b_7Z_3$. Here retain the $Z_{10}$ term. That argument gives $\Lambda(Z_{10}-b_5Z_5/2)=0$, so taking the double annihilator gives the displayed formula. This use needs no global symbol determination. Equivalently one can use (153) when the relevant symbols are available.

Form the sampled zero
$$
 h_0 b F_9-h_0 d_0 S F_7+(d_0 a-b c) S^2 F_5-h_0 b e J F_6 .                \tag{158}
$$
The coefficient of $F_7$ is nonzero wherever $S\ne0$. For $i=5,6,7,9$ the same pole calculation as for $F_3$ gives costs $(a-i)_+$ at a cusp and $(2s-2i-1)_+$ or $(s-2i)_+$ at a torus node, in addition to a degree allowance of $i-1$. Indeed an index $r<i$ contributes a polynomial of degree at most $i-1$ by [(31)](primitive.md#the-polynomial-primitive). At $r\ge i$ use the column $(u-x^p)^r B_{r-i}(x;u)$ at node $x$. For $x$ in the prime field the rational expression has its possible jump at $r=2i$ by the $r+1$ factors in the numerator for $r>i$, just as at $i=3$. At $r=i$ on that field the entire column is zero. The same bound on corrections at a cusp follows by $a'+j\le a$ for a correction of order $j$ on index $a'$. Multiplying by the coefficients in (158) raises the degree allowance to eight. For the pole costs in the combined expression use $i=5$.

If a nonstandard orbit off the prime field has size at least eight **per node**, its six or more nodes save at least $6\cdot11$ against the bound twice the total degree. Indeed every such permutation orbit has six nodes, and the padded cusp counts total at most twice the original cusp mass. Thus the total budget is at most
$$
                             8+2d-66<p-2.
$$
Consequently (158) is identically zero. At any nonstandard node off the prime field both $S$ and $J$ are nonzero. If the highest surviving index $r$ is at least seven, use the smallest $i$ with a nonzero multiplier in (158), necessarily at most seven. Its pole of order $2(r-i)+1$ is unique, since each larger $i$ or smaller $r$ costs strictly less. This is impossible. In all cases we may therefore use
$$
                 \min(7,(2s-7)_+)                                           \tag{159}
$$
for the $F_3$ cost at each nonstandard node off the prime field.

## The reflected cusp

Continue with the permutation comparison. By the standard case proved below we can assume at least one nonstandard orbit occurs. Order the cusp counts $A\ge B\ge C$, write $K=A+B+C$, and let $T$ be the total torus cost for $F_3$, using (159). Write $a=(A-3)_+$, $b=(B-3)_+$ and $c=(C-3)_+$. For any permutation, the sum of the three padded cusp costs is at most $2a+b$, and for the transposition $\tau$ fixing the first cusp it is $a+2b$. A comparison succeeds whenever the following excess is negative:
$$
                 q=4-p+\text{sum of padded cusp costs}+T .                    \tag{160}
$$
This uses the root count for $F_3$. A failed comparison means the two unpadded divisors differ, so in particular the rational function $F_3$ cannot vanish identically.

Suppose $\tau D=D$. Then $B=C$. If invariance under all permutations fails, it fails at the transposition $\sigma$ exchanging the first two cusps. Use the chart in which the three cusps in order have parameters $\infty,0,1$. We claim failure requires
$$
                            a-c<2q+2,\qquad q=4-p+2a+c+T .                  \tag{161}
$$
For this purpose keep the original symmetric torus budgets $T$, before reducing to the effective length at the sixth roots. Put $F=F_3$ for $D-\sigma D$ at its first differing level $n$ after padding, and $H(u)=\prod_x(u-x)^{t_x}$ with $t_x$ the prescribed costs on the torus including omissions. The symmetry ensures $H(1-u)=\pm H(u)$. We have
$$
             F(u)=\frac{L(u)Q(u)}{u^a(1-u)^c H(u)},\qquad
             L(u)=\frac{u^p-u}{u(u-1)},\qquad 0\ne Q,\quad \deg Q\le q .
$$
Indeed $L$ accounts for the $p-2$ roots including any restored by the spare factor at an omitted argument. The bound at infinity is $a+2$.

The growth of $F(u)+F(1-u)$ at infinity has degree at most $c+2$. To verify it, only the contribution at that cusp needs consideration. Under $\tau$ the logarithm coordinates change by $z_{ab}\mapsto-z_{ba}$ as in [the signed permutation rule](homogeneous.md#permutations), so the sum is the local difference of the original comparison and its transform. At that cusp this removes the first divisor, which is $\tau$-invariant, leaving two clusters of size $C$ plus centers. The transformation holds for the separate disk integrals since $\tau$ fixes the center. These local integrals of the difference are divisible by $p^n$. If the small clusters already differed at a lower coefficient level, their integrals would have a nonzero digit there by the largest attaining index and the strict correction bound. Hence the size-$C$ calculation applies at level $n$, allowing a zero digit. The resulting identity between cusp contributions holds as polynomials since they have degree less than $p-2$ and agree on all sample arguments.

Since $L(1-u)=-L(u)$ this gives, for one sign,
$$
           \deg\big((1-u)^{a-c}Q(u)\pm u^{a-c} Q(1-u)\big)\le q .
$$
If $a-c\ge2q+2$, homogenize in degree $a-c+q$. The two terms and their sum belong to three independent spaces of dimension $q+1$, with factors $(y-x)^{a-c}$, $x^{a-c}$ and $y^{a-c}$ respectively. Use the [binary form argument](line-jets.md#separating-the-five-directions), since $3(q+1)\le a-c+q+1$ and $a+q\le g+28+59<p$. This contradicts $Q\ne0$ and proves (161).

## How many cases remain

We give the budget details for the permutation comparison. Until a particular failed comparison is selected, keep the full torus costs $T$ just used. Since $2d+4-p\le59$, a saving of $s$ in the torus cost against twice the torus count gives
$$
                  q+2K\ \le\ 59-s+\text{sum of padded cusp costs}.           \tag{162}
$$

1. If $A\ge111$, the comparison for $\tau$ succeeds since $a+2b+A\le2K$. Thus $B=C$. A failure at $\sigma$ gives $q+3C\le53$ since $2a+c+6+3C\le2K$. This contradicts (161). Hence failure requires $A\le110$.
2. All torus costs are at most their respective counts after (159), except possibly at a nonsplit sixth-root pair. With $A\le110$, the inequality $2+3\cdot110+d<p-2$ shows that failure requires the pair to be nonsplit with cost greater than its count. It saves fourteen against twice its count. A nonstandard orbit saves at least six more. Thus $59-s\le39$ in (162). If $A\ge40$ the comparison for $\tau$ succeeds, giving $B=C$ and $q+3C\le33$ for a failure at $\sigma$. By (161) this forces $A\le70$.
3. In case of failure, for $A\ge40$ choose $\sigma$ as above and otherwise any failing permutation. Write $P_0$ for its sum of padded cusp costs. Then $P_0\le141$. Indeed if $A\le39$ use $3\cdot36$. Otherwise (161) gives $A-3-C<68-6C$, hence $A+5C<71$. This bounds $2a+c$ by $134$.
4. In the chosen comparison reduce the sixth-root length to its effective value $h$, one plus the largest index with nonzero coefficient at one root, or zero if there is none. The two lengths agree by Frobenius. The same argument as in step 2 forces positive pole order at the pair. Let $T_0$ be the total cost on the remaining torus nodes. Now put
$$
                 \lambda=4h-p,\qquad q=P_0+T_0+\lambda-10 .                  \tag{163}
$$
Here $q\ge0$ by the same root count, and $A+2h\le g+28$ gives $A\le28-(1+\lambda)/2$. The estimates for (161) used the unreduced $q$.

If $T_0=0$, we obtain $-131\le\lambda\le55$ and $A\le70$. If $T_0>0$, its positive part comes from just one orbit, as follows.

* A nonstandard orbit outside the prime field which costs anything saves at least $42$, and at size eight or more per node saves at least $54$ by (159). There are only $59-14=45$ available. Thus such a contribution requires exactly six nodes of size $s=4,5,6,7$. The remaining budget of at most three gives $q+2K\le3+2a+b$, so $A\le1$ and $P_0=0$. Put $r=2s-7$. We have $T_0=6r$ and $q=\lambda+6r-10$ is odd and at most three.
* On the prime field, positive cost requires size $s\ge7$ and saves $s+6$ per node. This permits only the equal-coordinate triple and forces $s=7,8,9$. Put $r=s-6$. Here $T_0=3r$ and $q+2K\le45-3(s+6)+2a+b$, so $q\le6$. If $A\ge4$, this forces $B=C=0$, $s=7$, $q=0$. The comparison for $\tau$ succeeds since $a<2A-6$ in this range, and (161) at the original budget (also zero) forces $A=4$. Thus either $P_0=0$ or $P_0=2$ with $s=7,q=0$. In particular $1\le\lambda\le13$.

The three-point orbit is the only possible nonstandard orbit of size below six. The estimates count all geometric nodes in the permutation and Frobenius orbit, so in the six-node case it is stable under both operations.

## The common series at the pair

It remains to exclude a nonzero $F_3$ for (163) and for the separate comparison with the standard centers. In the standard comparison take $d\le g+80$. Use the unpadded cusp costs and $T_0=0$, and again take the effective length $h$ of the pair. The root count forces $h\ge4$ and
$$
              0\le q=P_0+\lambda-10,\qquad
                 P_0\le K\le80-(1+\lambda)/2,\qquad
                 -139\le\lambda\le159.                                     \tag{164}
$$
For all calculations below put $B_*=\lambda-16$, $b_* = h-4=(p+B_*)/4$. As $p>10000$ and $\lambda$ is odd, the reduction of $b_*$ is a fixed quarter-integer $B_*/4$ with odd numerator.

Use [the two ends of the fourth moment](edges.md#the-quotient) and write $Z=(u-w')/(u-w)$ for the sixth-root parameter. The cusp arguments are the cube roots of unity. The combined row in the normalization (72) has extreme powers $2-L,L$ at the pair, with $L=2b_*+3$. All other terms are regular at zero with growth at infinity of degree at most two, except for the respective poles at the other centers, which are finite and nonzero in $Z$. Let $D(Z)$ clear those poles with the prescribed costs, including the omitted arguments, and one extra copy at each cusp. One may further enlarge those costs. Normalize $D(0)=1$. Then
$$
           Z^{L-2} D(Z) F_{\rm norm}(Z)=(1-Z^{p+1})Q(Z),\qquad
                   \deg Q=\deg D+\lambda-13 .                              \tag{165}
$$
This follows by the $p+1$ roots of unity exactly as in (76), since zeros at the excluded parameters are supplied by the extra factors. Both extreme coefficients of $Q$ are nonzero. With the original costs its degree is (163). We always take $D(Z)=D_0(Z^3)$ in the calculations below.

At zero read just the exponents divisible by three, writing $t=Z^3$. The power series of $Q/D$ at these exponents comes entirely from the pair through the precision used, by (77)–(78). In the notation there, only $E_{3j}$ can contribute. Define $G$ by $3G''=1-(G')^3$, $G(0)=G'(0)=0$, and $H(V^3)=6G(V)/V^2$. For $b=B_*/4$, put
$$
 \begin{aligned}
 V_j(t)&=t^{2j}\sum_{i\ge0} v_{j,i}t^i ,\\
 v_{j,i}&=6^{3i}\frac{(b-3j)_{\underline{3i}}}{(2b-6j)_{\underline{3i}}}
               [X^i]H(X)^{b-3j-3i}.                                        \tag{166}
 \end{aligned}
$$
The subscripts denote falling factorials. The necessary condition through degree $n$ is
$$
 \sum_{i\ge0} Q_{3i}t^i \equiv D_0(t)\sum_{2j\le n} c_j V_j(t)
                      \pmod{t^{n+1}},\qquad c_0\ne0.                        \tag{167}
$$
It holds also with the coefficients of $Q$ reversed when the reversed $D$ is a scalar multiple of $D$. The two sets of $c_j$ need not agree.

To check (166) directly take $e=b_*-3j$ in (71) with column power $e-3i$ and divide by the coefficient at $e$. The ratio is the one in (166) before replacing $b_*$ by its reduction. For $n\le200$ and $2j+i\le n$ we have $3(j+i)<b_*$, $3n<2b_*$ and $2b_*<p$. Thus the factorials are units, no missing columns enter and the $Z^{p+1}$ term has no effect. The denominator factors in (166) after clearing powers of two are nonzero odd integers of absolute value at most $|B_*|+12n<p$. The graph recurrence and the rational powers use only divisions by units through this precision. Hence one rational matrix works for every such prime with this $\lambda$.

### Integer matrices

When $\deg Q\le q'$ put $a_0=\lfloor q'/3\rfloor$. Negative $a_0$ is impossible. For an integer $e_0$ put $n=2a_0+1+2e_0$. In (167) take the rows
$$
         \left([t^k]D_0 V_j\right)_{0\le j\le\lfloor n/2\rfloor},
                              \qquad a_0+1\le k\le n.
$$
All these rows must annihilate the $c_j$. Clear denominators separately in each row. Take the $e_0+1$ square minors using consecutive rows. For every case listed below their integer gcd is positive with no prime divisor above 10000. Thus the matrix has full column rank, impossible since $c_0\ne0$.

* With $T_0=0$, let $m=\max(1,K_*-2)$. Use $D_0=(1-t)^m$, $q'=3m+\lambda-13$ and $e_0=2$. In the permutation comparison take $K_*=\min(70,28-(1+\lambda)/2)$ at the 94 odd values from $-131$ through 55. In the standard comparison take $K_*=80-(1+\lambda)/2$ at the 150 odd values from $-139$ through 159. These bounds on the largest padded size suffice at all three cusps.
* For the equal-coordinate triple the three parameters are $Z^3=-1$. Indeed the argument $1/2$ gives $Z=-1$ and the three-cycle rotates by a cube root of unity. Take $D_0=(1-t)^2(1+t)^r$ with $r=1,2,3$, so $q'=6+3r+\lambda-13$. Here $e_0=3$. Check the odd values $1\le\lambda\le13$ with $0\le q'\le9$ as required by the triple case of (163).

For the remaining six-node case, the denominator is
$$
                     D_0(t)=(1-t)(1-\gamma t+t^2)^r .
$$
In fact rotation and inversion give the six parameters from one, and $r$ is the common pole bound. Here $q=1,3$ and $r=1,3,5,7$. The coefficient at $t$ in $V_0$ is $R_b=-(b-2)(b-3)/(5(2b-1))$. At $q=1$ set $l=0$. At $q=3$ put $l=Q_3/Q_0$ and compare the two ends in (167). They give $R_b=1+r\gamma+l=1+r\gamma+1/l$, so $l=\pm1$. Thus in every case
$$
                 \gamma=(R_b-1-l)/r,\qquad \lambda=q+10-6r.
$$
In (167) the normalized left side is $1+lt$. Subtract $D_0 V_0$ and then the appropriate multiples of $D_0 V_j$ to clear each even power $2j$ through eight. For the twelve possibilities the gcd of the numerators at the remaining odd positions through nine is again nonzero and supported on primes at most 10000. This completes the exclusion.

## Conclusion and verification

This rules out the first differing digit for a comparison with standard centers in the asserted range. For the permutation comparison it excludes every possible failure, so the padded divisors coincide. The padding is supported on actual cusps and neither unpadded orbit contains such a point. Thus the orbit itself is permutation invariant. The [point-field argument](orbit-lift.md#consequences-for-the-point-field) gives the free action outside the pair and the subgroup of automorphisms. In reduction the stabilizer of a torus node acts freely on its geometric preimages. Consequently each permutation orbit of nonstandard reductions uses at least six conjugates, and Frobenius produces at least $f$ such orbits. This gives the lower bound also when the degree cutoff is $p-6$, since $6f\le6\deg T_p\le p-5$.

Run `python half_window.py 80` here with python-flint and assertions enabled. The [script](half_window.py) checks coefficients directly against (71), tests the triple and six-node cases, then checks the two families of minors. For the two families the largest $n$ used is respectively 75 and 197. The command without the last argument skips the larger standard family.

[HalfWindow.lean](HalfWindow.lean) checks the elimination, the degree estimates, several budget and reflection inequalities, the two-end scalar argument and the precision bounds. From `notes/uniform-fermat/lean` run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/HalfWindow.lean`. The arithmetic inputs, the geometric and analytic arguments, the series identity and the integer matrix calculations remain outside Lean. The general minimum and the exclusion of all small nonstandard orbits remain open.
