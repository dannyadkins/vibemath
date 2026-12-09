\\ The critical point (u,u) on the parabola has critical value 2u^11.
\\ Modulo seven it is the only multiple point. q-maximal orders compute
\\ the exponent in the actual factor fields independently of the Taylor chart.
checks() = {
  my(p=11,q=7,u=2);
  for(k=1,6,
    while(valuation(2*u^p-1,q)<k,u+=q^(k-1));
    if(valuation(2*u^p-1,q)>k,u+=q^k);
    if(valuation(2*u^p-1,q)!=k,error("critical order",k,u));
    my(g=x^p+(2*u-x+(x-u)^2)^p-1,red=Mod(1,q)*g,
       rep=gcd(red,deriv(red)),parts=factor(g),fieldval=0);
    if(rep/pollead(rep)!=x-Mod(u,q),error("extra critical residue"));
    for(i=1,matsize(parts)[1],
      if(parts[i,2]!=1,error("repeated characteristic-zero root"));
      fieldval+=valuation(nfdisc([parts[i,1],[q]]),q));
    if(valuation(poldisc(g),q)!=k || fieldval!=k%2,
      error("maximal-order valuation",[u,k,fieldval]));
    print("u=",u,", critical order ",k,", field-discriminant exponent ",fieldval);
  );
};
iferr(checks(),E,print(E);quit(1));
