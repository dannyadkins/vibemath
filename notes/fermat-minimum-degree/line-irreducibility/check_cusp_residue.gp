\\ Check local degrees directly, including the linear root at the cusp when a=b.
checkcase(p,a,b,c) = {
  my(s=valuation(c,p), g=gcd(s+1,p-1), n=(p-1)/g);
  my(v=Mod(c/p^s,p)/Mod(b,p), m=n*znorder(v^n));
  my(F=b^p*(1+x^p)-(a+c*x)^p);
  my(k=valuation(polcoef(F,0),p));
  if(polcoef(F,0)!=0 && (p-1)*k <= p*(s+1),error("constant term is on the other side"));
  my(factors=factorpadic(F,p,14), degrees=List());
  for(i=1,matsize(factors)[1],
    my(d=poldegree(factors[i,1]));
    for(j=1,factors[i,2],listput(degrees,d));
  );
  my(ds=vecsort(Vec(degrees)));
  if(ds[1]!=1 || vecsum(ds)!=p,error("unexpected local degrees",ds));
  for(i=2,#ds,if(ds[i]%m,error("degree divisor failed",ds,m)));
  if(m==p-1 && ds!=[1,p-1],error("irreducibility failed",ds));
  print([p,a,b,c]," -> ",ds,", divisor ",m);
  return(ds);
};
forprime(p=5,19,checkcase(p,1+p^2,1,p*lift(znprimroot(p))));
checkcase(11,1,1,22);
checkcase(13,1+13^3,1,2*13^2);
checkcase(7,2+7^2,2,7);
if(checkcase(11,1+11^5,1,11^4)!=[1,2,2,2,2,2],error("quadratic boundary case"));
twoprimes(p) = {
  my(g=(p-1)/2, a=1+2*p^g, c=(p+1)*p^(g-1), F=1+x^p-(a+c*x)^p);
  my(atp=checkcase(p,a,1,c), at2=factorpadic(F,2,8));
  if(atp!=concat([1],vector(g,i,2)),error("quadratic factors at p",p));
  if(matsize(at2)[1]!=1 || poldegree(at2[1,1])!=p,error("Eisenstein at two",p));
};
forprime(p=5,19,twoprimes(p));
quit
