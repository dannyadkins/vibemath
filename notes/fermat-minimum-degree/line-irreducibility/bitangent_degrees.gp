\\ Closed-point degrees of nodes in the image (x^m,y^m) of x^p+y^p=1.
\\ Run with gp -fq -s 120M bitangent_degrees.gp.

centered(a,p) = lift(Mod(a+(p-1)/2,p))-(p-1)/2;

\\ A nonzero residue row proves that the corresponding two Kummer classes
\\ span at least one dimension. Two independent rows certify dimension two.
classrank(p,h,i,j,z,u,v) = {
  my(ord=if(h%2,2*h,h));
  if(u^ord==1 && v^ord==1, return(0));
  my(a0=0,b0=0,have=0);
  for(k=1,600,
    my(q=k*lcm(h,p)+1);
    if(!isprime(q),next);
    my(g=znprimroot(q),eta=g^((q-1)/h),gp0=g^((q-1)/p));
    for(c=1,h,if(gcd(c,h)==1,
      my(A=eta^(c*i),B=eta^(c*j),du=(1-B)/(A-B),dv=1-du);
      my(a=znlog(du^((q-1)/p),gp0,p),b=znlog(dv^((q-1)/p),gp0,p));
      if(a==0 && b==0,next);
      if(!have,
        a0=a;b0=b;have=1;
        \\ Try the shortest representative of the possible relation.
        my(best=p^2,aa=0,bb=0);
        for(t=1,p-1,my(ta=centered(t*b,p),tb=centered(-t*a,p));
          if(abs(ta)+abs(tb)<best,best=abs(ta)+abs(tb);aa=ta;bb=tb));
        my(rel=u^aa*v^bb);
        if(rel^ord==1,return(1));
      ,
        if((a0*b-b0*a)%p,return(2))
      )
    ))
  );
  if(!have,error("increase residue search, no nonzero witness"));
  my(aa=centered(b0,p),bb=centered(-a0,p),rel=u^aa*v^bb);
  if(#nfroots(nfinit(component(z,1)),x^p-rel),return(1));
  return(2);
};

addorbit(M,d,mult) = {
  my(old=0);mapisdefined(M,d,&old);mapput(M,d,old+mult);return(M);
};

spectrum(p,m) = {
  if(!isprime(p) || p<5 || m<4 || m%p==0,
    error("expected m>=4 coprime to prime p>=5"));
  my(degrees=Map(),tors=Map(),counts=[0,0,0]);
  fordiv(m,h,if(h>=3,
    my(phi=eulerphi(h),z=Mod(y,polcyclo(h,y)),seen=Map());
    for(i=1,h-1,for(j=1,h-1,
      if(i==j || gcd(h,gcd(i,j))>1 || mapisdefined(seen,[i,j]),next);
      for(k=1,h,if(gcd(k,h)==1,mapput(seen,[(k*i)%h,(k*j)%h],1)));
      my(A=z^i,B=z^j,u=(1-B)/(A-B),v=1-u,r=classrank(p,h,i,j,z,u,v));
      if(p>=11,
        my(expected=if(h==3,0,if((i+j)%h==0 || (i-2*j)%h==0 || (j-2*i)%h==0,1,2)));
        if(r!=expected,error("rank differs from the chord classification",[p,h,i,j,r])));
      counts[r+1]++;
      if(r==0,
        if(h!=3 || u^2-u+1!=0,error("torsion powered coordinates"));
        tors=addorbit(tors,phi/2,1);tors=addorbit(tors,phi*(p-1)/2,p+1),
        if(r==1,
          degrees=addorbit(degrees,p*phi/2,1);degrees=addorbit(degrees,p*(p-1)*phi/2,1),
          degrees=addorbit(degrees,p^2*phi/2,1))
      )
    ));
  ));
  my(N=Mat(degrees),T=Mat(tors),total=0);
  for(r=1,matsize(N)[1],total+=N[r,1]*N[r,2]);
  for(r=1,matsize(T)[1],total+=T[r,1]*T[r,2]);
  if(2*total!=p^2*(m-1)*(m-2),error("geometric node count"));
  my(smallest=vecmin(apply(eulerphi,select(d->d>=4,divisors(m)))));
  if(N[1,1]!=p*smallest/2,error("minimum degree",p,m,N));
  if(p>=11,
    my(formula=Map());
    fordiv(m,d,if(d>=4,
      my(f=eulerphi(d),psi=d*prod(i=1,#factor(d)[,1],1+1/factor(d)[i,1]));
      formula=addorbit(formula,p*f/2,3);
      formula=addorbit(formula,p*(p-1)*f/2,3);
      if(psi>6,formula=addorbit(formula,p^2*f/2,psi-6))));
    if(Mat(formula)!=N,error("full closed spectrum",[p,m])));
  if(p==29 && m==28,print("p=29 closed nodes [degree, count]: ",N));
  print("p=",p,", m=",m,", ranks 0/1/2: ",counts,", minimum ",N[1,1],
        ", geometric nodes ",total);
  return(N);
};

sharp_line(p) = {
  my(m=p-1,j=if(m%4==0,4,factor(m/2)[1,1]),z=Mod(y,polcyclo(j,y)),c=(1-z)^m);
  my(node=charpoly(c),M=minpoly(c),F=c*x^p+(1-x)^p-c);
  if(poldegree(M)!=eulerphi(j)/2 || node!=M^2,error("real node base"));
  if(!polisirreducible(subst(M,x,x^p)),error("witness bitangent degree"));
  my(d=gcd(F,deriv(F)));
  if(d/pollead(d)!=(x-z)*(x-1/z),error("contact pair"));
  if(p==29,my(f=factor(lift(F)));
    if(c!=-2^14 || vector(matsize(f)[1],i,[poldegree(f[i,1]),f[i,2]])!=[[1,1],[2,2],[24,1]],
      error("pure degree-29 bitangent")));
};

iferr(forprime(p=5,61,spectrum(p,p-1));spectrum(29,10);spectrum(17,12);spectrum(11,9);spectrum(11,35);spectrum(13,44);forprime(p=5,29,sharp_line(p));print("Minimal bitangent fields and direct tangent intersections checked through 29"),E,print(E);quit(1));
