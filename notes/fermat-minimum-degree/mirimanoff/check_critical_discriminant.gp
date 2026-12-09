\\ Count each simple valuation in its own cyclotomic field, with residue degree.
critical_product(p, normalized=0) = {
  my(n=p-1, product=1);
  fordiv(n, m,
    if(m==2 || m==3, next);
    my(phi=polcyclo(m), value=Mod((1+x)^n-1,phi), field, primes);
    if(normalized, value=-value/p);
    if(denominator(lift(value))!=1, error("nonintegral critical value"));
    if(value==0, next);
    primes=factor(abs(norm(value)))[,1];
    if(#primes==0, next);
    field=nfinit(phi);
    for(i=1,#primes,
      my(q=primes[i]);
      if(!normalized && (6*p*n)%q==0, next);
      foreach(idealprimedec(field,q), place,
        if(idealval(field,value,place)==1, product*=q^place.f)
      )
    )
  );
  if(normalized && p%6==5, product/=3);
  if(denominator(product)!=1, error("standard quadratic correction"));
  return(product);
}

check(p) = {
  my(b=if(p%6==5,1,2), section=(x^p+(1-x)^p-1)/p);
  my(residual=section/(x*(x-1)*(x^2-x+1)^b), factors=factor(residual));
  my(discriminants=1, bound=critical_product(p));
  if(poldegree(residual)!=p-3-2*b || pollead(residual)!=1, error("residual degree"));
  for(i=1,matsize(factors)[1],
    if(factors[i,2]!=1, error("repeated residual factor"));
    discriminants*=abs(poldisc(factors[i,1]))
  );
  my(exact=critical_product(p,1));
  if(exact%bound || discriminants%exact, error("critical contribution exceeds discriminant valuation"));
  if(p<=43 && prod(i=1,matsize(factors)[1],abs(nfdisc(factors[i,1])))%exact, error("field discriminant test"));
  if(p==59 && exact/bound!=59^12,error("exponent prime contribution"));
  print("p=",p,", additional all-prime contribution=",factor(exact/bound));
  print("p=",p,", degree=",poldegree(residual),", critical contribution=",factor(bound));
}

foreach([11,13,17,19,23,29,31,37,41,43,47,53,59,61],p,check(p));
