# Unit coordinates on Fermat curves over CM fields

Let $K$ be any CM number field and let $n>2$ be an integer. If $x,y\in K^\times$ satisfy $x^n+y^n=1$ and either coordinate is an algebraic unit, then **both are roots of unity**. This is independent of the degree of $K$ and uses no conjectural height input. For odd $n$, permutation of the homogeneous coordinates shows that no ordered coordinate ratio of a non-torsion Fermat point over a CM field can be a global unit.

Let a bar denote CM conjugation. If $x$ is a unit then $y$ is integral because $y^n=1-x^n$ is integral. We first show that *any* integral pair as above satisfies $x\bar x=y\bar y$. At an embedding put $a=|x|$, $b=|y|$, both positive. The equation gives $a^n\le1+b^n$. If $a^2\ge1+b^2$, then $a>1$ and $a>b$, hence
$$
 a^n\ge a^{n-2}+b^2 a^{n-2}>1+b^n .
$$
Interchanging the two coordinates gives $|a^2-b^2|<1$. CM conjugation induces ordinary complex conjugation at every embedding. All conjugates of the algebraic integer $x\bar x-y\bar y$ thus have absolute value less than one, so it vanishes by the integer norm.

Now put $t=(x\bar x)^{-1}$, a totally positive algebraic integer. Since $a=b$, the triangle inequality gives $1\le 2a^n$. Thus $0<t\le4^{1/n}<2$ at every embedding. The algebraic integer $t-1$ again has all conjugates of absolute value less than one. Hence $t=1$, and all conjugates of $x$ and $y$ have absolute value one. Kronecker's theorem gives the conclusion. Raising to the $n$th power gives precisely the two primitive sixth roots summing to one. The underlying argument also works in a totally real field with ordinary conjugation replaced by the identity.

As a consequence, if $x,y$ are integral but the point is non-torsion, their two principal ideals are nontrivial, coprime, and exchanged by CM conjugation. Indeed the two equal-modulus complex numbers $x^n,y^n$ sum to one, so $y^n=\bar x^n$. Thus $y/\bar x$ is an $n$th root of unity. Each prime dividing $(x)$ lies over a prime of the maximal totally real subfield that splits in $K$. These statements allow nonunit integral coordinates.

[Lean proofs of the norm identity and the unit-coordinate theorem](CMUnit.lean)

From the pinned project in `../thirteen/lean`, run `lake env lean ../../real-embeddings/CMUnit.lean`. The file prints the dependencies of both theorems.
