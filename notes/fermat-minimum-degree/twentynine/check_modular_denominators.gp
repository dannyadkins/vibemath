\\ Series on the W branch with c=1, z=d/c and w=b/c.
w_series(order) = {
  my(u=5+O(z^(order+2)),H);
  for(i=1,order,
    H=0;
    for(b=0,14,for(c=0,9,if(2*b+3*c<=29,
      my(a=29-2*b-3*c);
      H+=(-1)^b*(a+b+c-1)!/(a!*b!*c!)*u^b*z^(9-c))));
    \\ H(0,u)=5-u. Each successive coefficient is killed by adding its residual.
    u+=polcoef(H,i)*z^i);
  return(z*u);
};

contact() = {
  my(h=13,k=104,w=w_series(k),V=vector(k+1),index=0);
  for(i=0,h,for(j=0,h-i,index++;V[index]=z^i*w^j));
  if(index!=k+1,error("monomial count"));
  my(A=matrix(k,k+1,i,j,polcoef(V[j],i-1)),basis=matker(A));
  if(#basis!=1,error("contact kernel dimension"));
  my(v=basis[,1]);v=denominator(v)*v;v=v/content(v);
  if(A*v!=Col(vector(k)),error("contact jets"));
  my(lc=sum(j=1,k+1,v[j]*polcoef(V[j],k)));
  if(lc==0 || valuation(lc,59)!=0,error("leading contact coefficient"));
  my(size=sum(j=1,k+1,abs(v[j])),Q=7*23*53*83*107,count=0);
  forprime(q=2,20000,if(q%29==1,count++;Q*=q));
  if(count!=84 || size>=10^7830,error("coefficient bound or primes"));
  if(Q^k<=size*10^(2039*h) || Q^k<=size*232^h*10^(145*14*h),error("height comparison"));
  if((29*Q)^29<=256*10^9600,error("cusp comparison"));
  print("Degree 13, exact contact 104, unit leading coefficient at 59");
  print("Primitive coefficient sum has ",#digits(size)," digits; W height > 10^2039 and ratio leading coefficient > 10^145");
};

pole(q,twist) = {
  my(p=29,x0=q+O(q^100),b0=-exp(log(1+x0^p)/p));
  if(twist,b0*=teichmuller(4+O(q^100)));
  if(valuation(1+b0^p+x0^p,q)<90,error("local Fermat lift"));
  my(c=x0*b0,U=(1+x0)*(1+b0)*(x0+b0)/c);
  my(S=(x0*b0)^p+x0^p+b0^p,J=-S^3/c^(2*p));
  my(expected=if(twist,-1,p-1-(q==p)));
  if(valuation(U,q)!=expected || valuation(J,q)!=-2*p,error("local cusp",[q,twist]));
};
cube_zero(q) = {
  my(z0=q+O(q^100),u=5+O(q^100),p=29,G,T);
  for(step=1,30,
    G=0;
    for(b=0,14,for(c=0,9,if(2*b+3*c<=p,my(a=p-2*b-3*c);
      G+=(-1)^b*(a+b+c-1)!/(a!*b!*c!)*u^b*z0^(9-c))));
    u+=G);
  if(valuation(G,q)<25,error("cube disk lift",q));
  T=0;
  for(b=0,14,for(c=0,9,if(2*b+3*c<=p,my(a=p-2*b-3*c);
    T+=p*(-1)^b*(a+b+c-1)!/(a!*b!*c!)*u^a*z0^(19-b-2*c))));
  if(valuation(-z0*T^3,q)!=1+3*(q==p),error("modular zero",q));
};
\\ Check the modular and ratio denominators on a noncentral orbit,
\\ and the two exceptional dyadic norm residues.
quintic() = {
  my(P=25*x^3-25*x^2-100*x+101);
  my(z0=Mod(x,P),t=z0^5);
  if(!polisirreducible(P) || trace(t)!=0,error("quintic test triple"));
  my(c=-101/25,b=-4,U=(b-c)/c,J=-(trace(t)^2-trace(t^2))^3/(8*c^10));
  if(U!=-1/101 || denominator(J)!=101^10,error("quintic modular value"));
  \\ Here d=25, b=-100, c=-101, so u=1. The projective standard-cusp
  \\ pole at 5 is absent: 5 divides v, and J has no denominator there.
  if(denominator(J)!=(101^2)^5,error("quintic leading coefficient"));
  my(N=J*(101^2)^5);
  if(!ispower(N/25,3) || core(4*N-27*(101^2)^5)!=core(poldisc(P)),error("twisted signature"));
  my(R=polresultant(subst(P,x,x*y),subst(P,x,y),y)/(x-1)^3);
  R=R/content(R);
  if(abs(pollead(R))!=101^2,error("six pair ratios"));
  forprime(p=11,199,my(k=p\3,n=p-2*k);
    if(binomial(n,k)/n!=if(p%3==1,1,(k+1)/2),error("constant at b=0",p)));
  if(lift(Mod(2,11)^5)!=10 || lift(Mod(2,13)^6)!=12,error("dyadic norm"));
  print("Six ratio polynomial, powered-triple invariant, and dyadic exclusions checked");
};
iferr(pole(7,0);pole(29,0);pole(59,1);cube_zero(29);cube_zero(59);quintic();contact(),E,print(E);quit(1));
