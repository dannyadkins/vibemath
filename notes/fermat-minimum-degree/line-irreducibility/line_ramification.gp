\\ Exact tame field-discriminant exponent on a rational Fermat line.
\\ The line is aX+bY=cZ and X^p+Y^p=Z^p. All three coefficients are nonzero.

gooddisks(p,a,b,c,q) = {
  my(n=p-1,G=b*x^n-a,V=b*(a*x+b)^n-c^p);
  G=G/gcd(G,V);G=G/content(G);
  if(poldegree(G)==0,return(0));
  my(R=polresultant(G,V),k=valuation(R,q));
  if(k==0,return(0));
  my(fac=factormod(G,q),total=0);
  for(i=1,matsize(fac)[1],
    my(g=lift(fac[i,1]),f=poldegree(g));
    if(subst(V,x,Mod(x,Mod(1,q)*g))!=0,next);
    \\ Use the unramified ring defined by an arbitrary lift of the residue factor.
    my(t=Mod(x*(1+O(q^(k+2))),g));
    for(j=1,logint(k+2,2)+2,t-=(b*t^n-a)/(b*n*t^(n-1)));
    my(v=valuation(lift(b*(a*t+b)^n-c^p),q));
    if(v>k,error("unresolved local order"));
    total+=f*(v%2);
  );
  return(total);
};

line_exp(p,a,b,c,q) = {
  if(!isprime(p) || p<5 || !isprime(q) || (2*p*(p-1))%q==0 ||
     a*b*c==0 || gcd(a,gcd(b,c))!=1,error("ineligible line or prime"));
  my(n=p-1,nz=(a%q==0)+(b%q==0)+(c%q==0));
  if(nz==0,return(gooddisks(p,a,b,c,q)));
  if(nz==2,return(0));
  \\ Permutations use the signed coordinates (X,Y,-Z).
  if(b%q==0,return(line_exp(p,b,a,c,q)));
  if(c%q==0,return(line_exp(p,c,b,a,q)));
  my(s=valuation(a,q),k=valuation(c^p-b^p,q));
  if(c==b,return(n-gcd(n,s)));
  if(k==0,return(0));
  if(n*k<p*s,return(p-gcd(p,k)));
  if(n*k>p*s,return(n-gcd(n,s)));
  my(h=s/n,F=b^p*x^p+(c-a*x)^p-b^p,g=subst(F,x,q^h*x)/q^(p*h));
  my(B=polcoef(g,1),C=polcoef(g,0));
  my(t=lift(Mod(-p*C,q)/((p-1)*B)));
  if(subst(g,x,t)%q || subst(deriv(g),x,t)%q,return(0));
  \\ This critical residue is unique. The other roots are simple.
  my(disc=poldisc(g),v=valuation(disc,q));
  if(disc==0,error("unexpected characteristic-zero tangency at coefficient prime"));
  return(v%2);
};

actual(p,a,b,c,q) = {
  my(F=b^p*x^p+(c-a*x)^p-b^p,f=factor(F));
  return(sum(i=1,matsize(f)[1],valuation(nfdisc([f[i,1],[q]]),q)));
};

check(p,a,b,c,q,expected=-1) = {
  my(pred=line_exp(p,a,b,c,q),got=actual(p,a,b,c,q));
  if(pred!=got || (expected>=0 && pred!=expected),error("discriminant mismatch",[p,a,b,c,q,pred,got]));
  return(pred);
};

run() = {
  my(tests=0);
  forprime(p=5,17,
    for(a=1,3,for(b=1,3,for(c=1,3,if(gcd(a,gcd(b,c))==1,
      forprime(q=3,41,if((p*(p-1))%q,check(p,a,b,c,q);tests++)))))));
  \\ Both sides of the Newton polygon threshold, including an actual cusp.
  check(11,7,1,8,7,10);check(11,7,1,50,7,9);check(11,49,1,1,7,8);
  \\ A degree drop at infinity modulo 7 and two coefficients zero modulo 7.
  check(11,1,1,3,7);check(11,7,14,3,7,0);
  \\ At 31 four rational critical residues have orders 2,2,1,1.
  check(11,1,1,5,31,2);
  if(valuation(poldisc(x^11+(5-x)^11-1),31)!=6,error("mixed-order polynomial discriminant"));
  \\ At 13 the two rational disks alone account for only two of the four.
  check(29,1,1,3,13,4);
  \\ Equal slopes: choose the constant digit to force double residue 1,
  \\ then lift it through orders 1, 2 and 3 in the scaled critical value.
  my(p=5,q=7,a=q^4,b=1,c,base=1+(p-1)*q^p,seen=Map());
  for(i=0,q^3-1,
    c=base+i*q^p;
    my(F=b^p*x^p+(c-a*x)^p-b^p,g=subst(F,x,q*x)/q^p);
    if(valuation(polcoef(g,0),q)!=0,next);
    my(v=valuation(poldisc(g),q));
    if(v<=3 && !mapisdefined(seen,v),check(p,a,b,c,q,v%2);mapput(seen,v,c));
    if(#seen==4,break);
  );
  if(#seen!=4,error("missing equal-slope tests",seen));
  print(tests," small sections and primes; mixed critical disks and equal-slope orders 0 through 3 verified");
};

iferr(run(),E,print(E);quit(1));
