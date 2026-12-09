\\ Check the exponent prime, including its three cusp tangent reductions.
field_exp(g,p) = {
  my(F=factor(g),v=0);
  for(i=1,matsize(F)[1],if(poldegree(F[i,1])>1,
    v+=valuation(nfdisc([F[i,1],[p]]),p)));
  return(v);
};

critical_order(G,D,p,i) = {
  my(t=i,n=1,D2=deriv(D),k=valuation(subst(G,x,t),p));
  while(k>=n,
    n*=2;
    my(tmod=Mod(t,p^n));
    t=lift(tmod-subst(D,x,tmod)/subst(D2,x,tmod));
    k=valuation(subst(G,x,t),p);
  );
  return(k);
};

aligned(G,p) = {
  my(D=deriv(G),H=gcd(G,D),v=0);
  H=H/content(H);
  for(i=0,p-1,
    if(subst(G,x,i)%p || subst(D,x,i)%p || !(subst(H,x,i)%p),next);
    my(k=critical_order(G,D,p,i));
    v+=k%2;
  );
  return(v);
};

cusp_exp(g,p,a) = {
  my(s=valuation(a,p),k=valuation(subst(g,x,0),p),n=p-1);
  if(k==+oo || n*k>p*(1+s),return(n-gcd(n,1+s)));
  if(n*k==p*(1+s),return(0));
  if(k%p,return(2*p-1-max(0,n*k-p*s)));
  my(h=k/p,H=subst(g,x,p^h*x)/p^k,t=0);
  for(i=1,p-1,if(!(subst(H,x,i)%p),t=i;break));
  if(!t,error("missing unit residue"));
  my(D=deriv(H)/p);
  if(subst(D,x,t)%p,return(if(subst(H,x,t)%p^2,p,p-2)));
  my(V=gcd(H,D));V=V/content(V);
  if(!(subst(V,x,t)%p),return(p-3));
  my(j=critical_order(H,D,p,t));
  return(if(j==1,p+1,p-3+(j-1)%2));
};

check(p,a,b,c) = {
  my(g=b^p*x^p+(c-a*x)^p-b^p,w);
  if((a-b)%p==0,
    if((c-b)%p || b%p==0,return(0));
    w=aligned(g/p,p);
  ,
    if(b%p==0,return(0));
    my(r=lift(Mod(c-b,p)/Mod(a-b,p)),delta=(b*r^(p-1)-a*(1-r)^(p-1))%p);
    w=if(delta==0,cusp_exp(g,p,a),if(subst(g,x,r)%p^2,p,p-2));
  );
  my(actual=field_exp(g,p));
  if(actual!=w,error("exponent-prime mismatch",[p,a,b,c,actual,w]));
  return(1);
};

checks() = {
  my(n=0,breaks=0);
  forprime(p=5,19,
    for(a=1,5,for(b=1,5,for(c=1,5,n+=check(p,a,b,c))));
    for(a=-2,2,for(c=-2,2,n+=check(p,1+p*a,1,1+p*c)));
    n+=check(p,p,1,2)+check(p,p,1,p);
  );
  \\ Find a prime where there are nonstandard double critical residues;
  \\ actual valuations can change between distinct lifts of the same line.
  forprime(p=5,97,
    my(G=(x^p+(1-x)^p-1)/p,d=poldegree(gcd(Mod(1,p)*G,Mod(1,p)*deriv(G))));
    if(d>2*(p%3==1),
      breaks=p;break);
  );
  if(!breaks,error("no nonstandard critical residues in sample"));
  for(c=0,2,n+=check(breaks,1,1,1+breaks*c));
  forprime(p=5,7,
    for(s=1,p,for(k=2,p+1,n+=check(p,p^s,1,1+p^(k-1))));
    n+=check(p,p,1,1)+check(p,2*p^(p-1),1,1+p^(p-1));
  );
  my(p=5,a=p^(p-1),seen=vector(4));
  for(C=1,2*p^4,
    if(!(C%p),next);
    my(c=1+a*C,g=x^p+(c-a*x)^p-1,H=subst(g,x,p*x)/p^p,t=(-C)%p);
    my(j=critical_order(H,deriv(H)/p,p,t));
    if(j<=4 && !seen[j],seen[j]=C;n+=check(p,a,1,c));
    if(vecmin(seen)>0,break);
  );
  if(vecmin(seen)==0,error("missing secondary critical order"));
  print("secondary cusp critical orders 1 through 4 at parameters ",seen);
  print(n," section-prime cases at the exponent verified; first nonstandard double residues at ",breaks);
};
iferr(checks(),E,print(E);quit(1));
