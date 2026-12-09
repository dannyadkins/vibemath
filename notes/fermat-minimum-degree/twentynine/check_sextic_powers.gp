\\ Return homogenized power sums. d,b,c are z,x,y respectively.
homogeneous(p) = {
  my(t=3,u=1,v=z-2*x,w);
  for(j=3,p,w=if(j%2,v-x*u+y*t,z*v-x*u+z*y*t);t=u;u=v;v=w);
  return(v);
};
certificate(p) = {
  my(m=(p-1)/2,F=homogeneous(p),division=divrem(F-z^m,p*(y-x),x));
  my(L=division[1]);
  if(division[2] || denominator(L,1)!=1 || subst(L,z,0)!=(-x)^(m-1),error("power decomposition",p));
  if(subst(L,y,x)!=sum(j=0,m-1,(-x)^j*z^(m-1-j)),error("diagonal digit",p));
  return(L);
};
mass(f) = if(type(f)=="t_POL",sum(i=0,poldegree(f),mass(polcoef(f,i))),abs(f));
run() = {
  forprime(p=5,97,certificate(p));
  my(p=29,m=14,L=certificate(p),q=7,d=q,b=3,c=b);
  \\ Lift a nontrivial cusp point to modulus 7^20, testing the exact cusp exponent.
  my(P=subst(L,y,x-y),sizes=vector(13,j,mass(polcoef(P,13-j,x))));
  if(pollead(P)!=-1 || sizes!=[1,13,45,141,427,1043,2269,4201,6567,8410,8388,5896,2248],error("archimedean bounds"));
  for(j=1,13,if(sizes[j]+1>4^j || 3*poldegree(polcoef(P,13-j,x),y)>2*j,error("coefficient degree",j)));
  if((58*10^4641)^5<=(10^(57*29)*13^3)^14 || (58*10^4641)^34<=(10^(388*29)*13^3)^14,error("denominator gap"));
  my(F=homogeneous(p),f=subst(subst(F,x,b),z,d),Q=q^20);
  my(root=lift(polrootspadic(f,q,20)[1]));
  if(subst(f,y,root)%Q || valuation(root-b,q)!=14,error("cusp digit",[root,b]));
  if(subst(subst(subst(L,x,b),z,d),y,root)%q==0,error("cusp cofactor"));
  print("Prime exponents through 97 checked. At 29 the 7-adic test has valuation ",valuation(root-b,q));
};
iferr(run(),E,print(E);quit(1));
