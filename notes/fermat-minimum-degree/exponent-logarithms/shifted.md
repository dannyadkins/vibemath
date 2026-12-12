# A regulator condition at the first surviving sixth-root index

**Research draft.** Let $p\ge47$ be regular and $p\equiv5\bmod6$. Suppose a nonzero rational logarithm digit is supported on the two sixth roots, with $2h\le p-6$ as in [the homogeneous calculation](homogeneous.md). Let $s$ be the least index on either side. Then $s$ is even and $6\le s\le(p-3)/3$. Use the constants $C$ from [the derivative comparison (37)](derivative.md#statement). If a global symbol combination as there is available for the single exterior pair $V_2\wedge V_s$, then
$$
                           C(2,s)=1,\qquad C(s,2)=0.                          \tag{83}
$$
This tests the restriction (82) by a different descent. It also gives a way to avoid fitting the unknown higher polynomials of (81). All arithmetic arguments require independent review.

## The input for the cochains

Take $N=s+4\le g-3$, and use [the Jacobi sum action and local comparison](derivative.md#the-jacobi-sum-action) through degree $N$. We specify two details about its application.

1. **Use all parameters.** In the extra case of [the graph over the critical point](poles.md#all-quotient-parameters-at-regular-primes), use the common disk $t=t_*+\pi^{g+1}Y$ as in [the calculation of (26)](bernoulli.md#global-restrictions). The graph over it is analytic because the exponential has argument of valuation at least two. The endpoint $Y=\pi^{g-j-1}$ at index $j$ gives $t-t_*=\pi^{P-j}$. Use the same average with Teichmüller multipliers as in the derivative calculation. The linear terms have a common leading scalar for all $j$, with nonzero first evaluation from $1-t$. The derivative of the normalized analytic unit for each higher evaluation is integral after removing a meromorphic $p$th power and a constant on this disk by Weierstrass preparation. Thus the bounds in (40) apply unchanged. They use the endpoint exponents, the integrality of the derivatives and the divisibility by $p$ of the error in their transformation, all valid here. The torsion input for this case is also supplied by the [critical-point graph](bernoulli.md#the-local-direction).
2. **Use $k=2$ for the target itself.** In each cyclic quotient the integral digit after division by its specified power of $p$ has zero coordinates through index one by (63). For a class at level $p^d$, divide in the free quotient at depth $dP+2$, using [saturation at regular primes](../twentynine/cyclotomic-depth.md). The terms of the digit give the combination of $\pi^{j-2}Y_j$ through $j=N-1$ up to the fixed normalization of the leading logarithms. Higher terms have depth at least $N-2$ after division, and the error from lifting the digit gains one period before division by $\pi^2$. Equivalently one can first divide the full log by $p^d$ in the local cyclic factor using the integral basis through index $g-2$ and then divide by $\pi^2$ using the three zeros. Local torsion discrepancies lift globally, and one projects to character $-2$. Thus one can keep the whole digit including the deep direction. No subtraction involving the standard orbit is needed.

By (27) the input series can be taken to be $Z_n(u)=W_{1-n}(u)$ for $3\le n\le N$, absorbing $-u$ in the common scalar of the cochains. Use $f_n$ of (39), with the same projected functionals $\tau_n$ in all parameters. The local comparison (41) then gives
$$
 f_n(\tau_n;u)= Z_n(u)+\sum_{3\le i<n} M_{ni}(u) Z_i(u),
                    \qquad \deg M_{ni}\le n-i.                              \tag{84}
$$
Indeed $h_u$ in (40) has polynomial coefficients of the corresponding degrees by the torsion calculation. Its first three nonconstant coefficients vanish. In degrees four and five this follows from $d_4=0,d_5=b_5$ and the values of the torsion cochain. At degree six use $d_6=b_3^2/2$ and $2e_{3,3}=-1$ from the opposite-order local comparison. Thus $M_{n,n-3}=e_{3,n-3} b_3$, where $e$ is the single-factor coefficient in (41), and $M_{n,n-1}=M_{n,n-2}=0$ whenever the inputs occur.

## Extracting a single commutator

Put the side attaining $s$ first and use $Z=(u-w')/(u-w)$ for the parameter, distinct from the input coefficients $Z_n$. For a function on the allowed arguments define $\Lambda$ by extending arbitrarily to the $p+1$ roots of unity, interpolating in degrees $0,\ldots,p$ and taking coefficient $s$ minus coefficient $s-3$. The extension does not matter. A change at the excluded cube roots gives a polynomial with coefficients periodic modulo three. Write
$$
                   \Lambda_n(f)=\Lambda((1-Z)^{n-2} f).
$$
Let $A=\Lambda_{s+1}(Z_{s+1})\ne0$. The same end comparison as for [equation (82)](homogeneous.md#a-necessary-value-in-the-next-odd-equation) proves, for **every** polynomial $B(u)$ of degree at most $N-n$,
$$
 \Lambda_n((1-Z)^{N-n} B(u) Z_n)=
 \begin{cases}
 0&n\le s,\\
 A\,B(w')& n=s+1 .
 \end{cases}                                                               \tag{85}
$$
In the first case all first-side indices are at least $s>n-1$, so their unwrapped powers start above $s$. The multiplier $(1-Z)^{N-n} B(u)$ is polynomial of degree at most $N-n$. The first-side wrapped terms and all reflected terms avoid the test positions by the bounds in that comparison. In the second case only the constant coefficient of the multiplier contributes. We also have $\Lambda_N(Z_N)=A b_3(w')$ by the same diagonal evaluation. In (85) one can use any polynomial in $Z$ of degree at most $N-n$ as multiplier in place of $(1-Z)^{N-n} B(u)$, by the invertible linear fractional substitution.

For $n\le s$ the same weighted functionals kill $f_n(\sigma;u)$ for every $\sigma$. Indeed, induct on $n$ using (39). Every error of additivity is a product of action coefficients with some $f_i$, $i<n$, and the polynomial multiplying $f_i$ has degree at most $n-i$. The resulting functionals at level $i$ are of the type just considered since each conversion from $\Lambda_n$ to $\Lambda_i$ supplies $(1-Z)^{n-i}$. Thus the weighted cochain is additive. The same argument with (84) and (85) gives value zero at $\tau_n$. This forces vanishing by the [character argument](derivative.md#interpolation-of-the-actual-global-cochains), using scalar extension to the coefficient field. For $n=s+1$ the weighted cochain is still additive, with value $A\,B(w')$ at $\tau_{s+1}$. Its character is therefore $A\,B(w')\chi_s$.

Now apply $\Lambda_N$ to $f_N$ and call the result $F$. In (39) every nonconstant action term has degree at least three in the series variable, leaving only the term with $b_3$ and $f_{s+1}$. Hence
$$
 F(\sigma\gamma)-F(\sigma)-F(\gamma)
                 =-A b_3(w')\chi_2(\sigma)\chi_s(\gamma).
$$
From (84) we have $F(\tau_N)=A b_3(w')(1+e_{3,s+1})$. On the other hand the [central extension comparison (11)](ninth.md#the-global-comparison) as used for (44) gives
$$
                     F(\tau_N)=-A b_3(w')r_{\tau_N}(\Xi_{3,s+1}).
$$
Since $A b_3(w')\ne0$ by regularity, the [last comparison in the derivative argument](derivative.md#the-last-comparison) now yields $C(2,s)=-e_{3,s+1}-r_{\tau_N}(\Xi_{3,s+1})=1$. This proves (83).

## Replay

Run `python shifted.py` with python-flint and assertions enabled. The [program](shifted.py) computes 952 entries at the 26 regular primes congruent to five modulo six in $[47,499]$, with all required pairs found in the symbol systems. The only equality $C(2,s)=1$ occurs at $(53,16)$. There the two coefficients in [the independent series test](obstruction.md) are $11,47$ modulo $53$. Thus the two necessary conditions together exclude every index in this sample. The series test alone already succeeded in this interval.

[Shifted.lean](Shifted.lean) checks the range, the gap estimates, character identification given detection, the scalar cancellation at degree six and the final comparison. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Shifted.lean` from `notes/uniform-fermat/lean`. The cochain calculations, analytic comparisons and symbol computations remain outside Lean. No universal exclusion of the simultaneous conditions is known here.
