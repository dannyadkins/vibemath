\\ Use the first affine coordinate as a primitive element and check its degree.
checkpencil(p,b,order,expected) = {
  my(u=x, s=1+u, prod=1+u+b*u^2, a=2, z=s, t, section, eqn, split, places=List(), dval=0);
  for(j=2,p, t=s*z-prod*a; a=z; z=t);
  if(valuation(z-1,x)!=order,error("wrong contact order"));
  section=(z-1)/u^order;
  eqn=polresultant(section,y^2-s*y+prod,u);
  eqn=subst(eqn,y,x);
  eqn=eqn/content(eqn);
  if(poldegree(eqn)!=2*(p-order) || poldegree(gcd(eqn,deriv(eqn)))>0,error("primitive element collision"));
  split=factor(eqn);
  if(b==1/6 && matsize(split)[1]!=1,error("split fixed-conic section"));
  for(i=1,matsize(split)[1],
    my(f=split[i,1], K=nfinit([f,[p]],3), primes=idealprimedec(K,p));
    for(j=1,#primes,listput(places,[primes[j].e,primes[j].f]));
    dval+=valuation(nfdisc([f,[p]]),p);
  );
  if(vecsort(Vec(places))!=vecsort(expected),error("wrong local factors",Vec(places)));
  if(dval!=sum(i=1,#expected,(expected[i][1]-1)*expected[i][2]),error("wrong field discriminant"));
  print("p=",p," b=",b," contact=",order," (e,f)=",Vec(places)," discriminant exponent=",dval);
}
checkpencil(11,0,2,[[9,2]]);
checkpencil(17,3,5,[[12,2]]);
checkpencil(29,5,5,[[24,2]]);
checkpencil(11,13,2,[[6,2],[3,2]]);
checkpencil(11,1333,2,[[6,2],[1,2],[1,2],[1,2]]);
checkpencil(13,0,1,[[12,1],[12,1]]);
checkpencil(11,1/6,2,[[3,2],[6,2]]);
checkpencil(13,1/6,1,[[12,1],[12,1]]);
