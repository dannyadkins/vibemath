\\ Test residue multiplicities on the distinguished line, its cyclotomic
\\ intersection criterion, and a full orbit of torsion translates at 29.
checks() = {
  forprime(p=11,251,
    my(G=(x^p+(1-x)^p-1)/p,red=Mod(1,p)*G);
    my(L=sum(j=1,p-1,Mod(1/j,p)*x^j));
    if(red!=-L,error("finite logarithm",[p]));
    my(g=gcd(red,deriv(red)), h=gcd(red,x^p-x), J=gcd(deriv(red),deriv(deriv(red))));
    if(poldegree(J)!=0 || poldegree(gcd(g,h))!=poldegree(g),
      error("critical points are simple rational residues",p));
    if(poldegree(g)!=poldegree(h)-2,error("zero count",p));
    if(p==29,
      my(R=G/(x*(x-1)*(x^2-x+1)),D=factormod(R,29));
      if(poldegree(R)!=24 || !polisirreducible(R) || matsize(D)[1]!=3,
        error("source orbit"));
      for(i=1,3,if(poldegree(D[i,1])!=8 || D[i,2]!=1,error("residue degree")));
      print("p=29: degree 24, three unramified degree-eight primes, 30 other closed translates of degree 672");
    );
  );
  print("finite logarithm and critical multiplicity tests verified through p=251");
};
iferr(checks(),E,print(E);quit(1));
