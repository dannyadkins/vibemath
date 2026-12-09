\\ Rational graphs with the same critical value and different powers in the cleared numerator.
fractional(m,wantBits,wantDisc) = {
  my(p=29,D=4,G=4*m*x^2-4*(m+1)*x+m+4,F=G^p+D^p*(x^p-1));
  my(U=G^(p-1)*deriv(G)+D^p*x^(p-1),s=pollead(U),t=1/2);
  my(w=t^p+(subst(G,x,t)/D)^p,z=s^poldegree(F)*subst(F,x,t));
  if(subst(U,x,t)!=0 || w!=2^(1-p) || logint(abs(1+z),2)!=wantBits,error("critical height",m));
  my(H=(m*x^2-2*x+2)^p+2^p*(x+1)^p-4^p,N=H/content(H),qs=[3,5,29,43,113,127]);
  if(subst(F,x,(x+1)/2)!=H || pollead(N)!=1 || !polisirreducible(N),error("point field",m));
  my(v=vector(#qs,i,valuation(nfdisc([N,[qs[i]]]),qs[i])));
  if(v!=wantDisc,error("field discriminant valuations",v));
  for(i=1,#qs,my(q=qs[i]);if(valuation(subst(deriv(U),x,t),q)==0 && (v[i]<1 || valuation(w-1,q)!=1),error("missing contact",q)));
  print("graph m=",m,", height in bits 28, cleared numerator floor log2 ",wantBits,", discriminant valuations ",v);
};

pencil(p,u,v,localcheck=0) = {
  my(d=2*v,e=u+v,A=e*x^2+d*x,B=d*(1+x),Q=B+e*x^2,H=A^p+B^p-Q^p);
  if(v<=0 || gcd(d*e,p)>1,error("outside degree alternatives"));
  my(R=H/x^2,k=p-2);
  if(type(R)!="t_POL" || poldegree(R)!=2*k || pollead(R)!=-d*p*e^(p-1) || subst(R,x,0)!=-e*p*d^(p-1),error("endpoints", [p,u,v]));
  if(Mod(1,p)*R!=Mod(d,p)*x^k || !polisirreducible(R),error("residual section",[p,u,v]));
  if(localcheck,my(T=factorpadic(R,p,6),degrees=vecsort(vector(matsize(T)[1],i,poldegree(T[i,1]))));
    if(degrees!=[k,k],error("local split",degrees));
    print("p=",p,", lambda=",u/v,", local degrees ",degrees,", rational degree ",2*k));
};

diagonal(p,r,shape) = {
  my(T=factor((1+x^p)^2-(x^2+r)^p));
  my(d=vector(matsize(T)[1],i,[poldegree(T[i,1]),T[i,2]]));
  if(d!=shape,error("diagonal section",[p,r,d]));
};

run() = {
  fractional(1,3479,[3,1,59,1,1,1]); fractional(2,5161,[29,1,60,1,1,1]);
  my(count=0);
  forprime(p=5,97,for(j=1,5,my(pair=[[0,1],[1,1],[1,2],[3,7],[101,11]][j],u=pair[1],v=pair[2]);
    if((2*v*(u+v))%p,pencil(p,u,v);count++)));
  print(count," eligible pencil sections checked");
  pencil(29,0,1,1); pencil(29,3,7,1); pencil(29,-49,50,1);
  for(i=1,2,my(v=[50,10000][i],d=2*v,A=x^2+d*x,B=d*(1+x),Q=B+x^2,R=(A^29+B^29-Q^29)/x^2);
    if(polsturm(R)!=[0,2][i] || !polisirreducible(R),error("real-root boundary",v)));

  diagonal(29,1,[[1,2],[54,1]]); diagonal(29,-1,[[1,2],[54,1]]);
  for(i=1,4,diagonal(29,[2,1/2,-2,5/7][i],[[56,1]]));
};
iferr(run(),E,print(E);quit(1));
