\\ Direct rational factorizations on monomial curves.
\\ The parameter z generates the point field since gcd(r,s)=1.
section(p,r,s,A,B) = {
  my(lo=min(0,min(s,-r)), w=max(0,max(s,-r))-lo);
  my(g=A^p*x^(p*(s-lo))+B^p*x^(p*(-r-lo))-x^(-p*lo));
  if(g==0 || poldegree(g)!=p*w || subst(g,x,0)==0,
    error("degenerate parameterization",[p,r,s,A,B]));
  my(f=factor(g), deg=vector(matsize(f)[1],i,poldegree(f[i,1])));
  for(i=1,#deg,
    if(deg[i]>w && deg[i]%p && deg[i]%(p-1),
      error("unexpected degree",[p,r,s,A,B,deg])));
  return(vecsort(deg));
};

checks() = {
  my(n=0);
  forprime(p=5,29,
    for(r=-3,3,for(s=-3,3,
      if(!r || !s || r+s==0 || gcd(r,s)!=1,next);
      for(A=1,2,section(p,r,s,A,1);n++)));
    if(section(p,1,1,1,1)!=[2,2*(p-1)],error("torsion lifts"));
    if(section(p,1,1,2,1)!=[2*p],error("degree twice the exponent"));
    \\ Two conjugate vertical lines. The y-coordinate generates the point field
    \\ because x^p=1-y^p generates Q(sqrt(2)) for x^2=2 and odd p.
    my(f=factor((1-x^p)^2-2^p));
    for(i=1,matsize(f)[1],my(d=poldegree(f[i,1]));
      if(d>2 && d%p && d%(p-1),error("quadratic vertical components")));
  );
  my(orbit=Mod(x,polcyclo(29)));
  for(k=0,28,my(X=orbit^k,Y=orbit^(-6*k));
    if(X^6*Y+X*Y^5-2!=0,error("determinant-29 orbit")));
  print(n," monomial sections, cyclotomic and degree-2p lifts, quadratic vertical components, and the determinant-29 orbit verified");
};
iferr(checks(),E,print(E);quit(1));
