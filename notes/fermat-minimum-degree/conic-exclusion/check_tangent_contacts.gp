\\ Residual section degrees over Q and Q_q. The coordinate in each
\\ eliminant is t=y-1. The entries include multiplicities.
degrees(factors) = vecsort(concat(vector(matsize(factors)[1],i,vector(factors[i,2],j,poldegree(factors[i,1])))));
tangent(q,k,r,expected) = {
  my(p=29,B=q^k,H=((1+x)^p-1)\x,F,Q,L);
  if(r==0, F=(x^2-B)^p+B^p*((1+x)^p-1));
  if(r==1, F=x^(2*p-1)+B^p*H);
  if(r==2, F=x^(p-2)*(x-B)^p-B^p*H^2);
  Q=degrees(factor(F)); L=degrees(factorpadic(F,q,5));
  if(Q!=[2*p-r] || L!=expected,error("unexpected section degrees",[Q,L]));
  print([q,k,r],"  ",Q,"  ",L);
};
twoprimes() = {
  my(p=29,M=5^2*11^29,F=(x^2-M)^p+M^p*((1+x)^p-1));
  my(result=[degrees(factor(F)),degrees(factorpadic(F,5,7)),degrees(factorpadic(F,11,7))]);
  if(result!=[[58],[29,29],[2,56]],error("wrong two-prime factor degrees",result));
  print("Rational, 5-adic and 11-adic degrees  ",result);
};
graphcontacts() = {
  my(p=11,D=2,G=51*x^2+6*x+10,F=G^p+D^p*(x^p-1),U=G^(p-1)*deriv(G)+D^p*x^(p-1));
  my(l=pollead(F),d=poldegree(F),N=subst(F,x,x/l)*l^(d-1),data=List());
  if(d!=22 || l!=51^11 || pollead(N)!=1 || !polisirreducible(N),error("wrong point field"));
  forprime(q=2,500,if(l%q,
    my(T=factormod(F,q),W=0);
    for(i=1,matsize(T)[1],if(T[i,2]>=2,
      my(t=lift(T[i,1]));
      if(valuation(content(F%t),q)==1,
        if(q!=p && Mod(1,q)*(U%t)!=0,error("critical residue",t));
        W+=poldegree(t))));
    if(W,listput(data,[q,W,valuation(nfdisc([N,[q]]),q)]))));
  if(Vec(data)!=[[7,2,2],[11,2,22],[251,1,1]],error("wrong field discriminants",data));
  print("First-order weights and maximal-order valuations  ",Vec(data));
};
criticalplaces(p,D,G,q,want) = {
  my(F=G^p+D^p*(x^p-1),U=G^(p-1)*deriv(G)+D^p*x^(p-1),h=pollead(U),l=pollead(F));
  my(V=h^(poldegree(U)-1)*subst(U,x,x/h),N=l^(poldegree(F)-1)*subst(F,x,x/l));
  if(!polisirreducible(V) || !polisirreducible(N),error("expected two irreducible polynomials"));
  my(K=nfinit([V,[q]]),b=Mod(x,V)/h,good=List(),v=subst(F,x,b),du=subst(deriv(U),x,b));
  my(places=idealprimedec(K,q));
  for(i=1,#places,
    my(P=places[i]);
    if(idealval(K,v,P)==1 && idealval(K,du,P)==0,listput(good,[P.e,P.f,idealnorm(K,P)])));
  my(result=[valuation(K.index,q),Vec(good),valuation(nfdisc([N,[q]]),q)]);
  if(result!=want,error("wrong critical-place norms",result));
  print("Critical order index valuation, eligible primes and target discriminant at ",q,"  ",result);
};
iferr(tangent(29,1,0,[58]);tangent(29,2,0,[29,29]);tangent(29,1,1,[19,38]);tangent(29,1,2,[56]);tangent(2,1,1,[57]);twoprimes();graphcontacts();criticalplaces(11,2,51*x^2+6*x+10,7,[0,[[1,2,49]],2]);criticalplaces(11,1,-x^2+3*x+7,7,[45,[[1,1,7]],1]),E,print(E);quit(1));
