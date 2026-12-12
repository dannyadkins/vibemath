\\ Exact comparisons with maximal orders and all critical factors in one disk.
check_cluster(p,q,u,s,expected_degrees,expected_norms,expected_diff) = {
  my(f=(u+x)^p+(u-x+s*x^2)^p-1, h=deriv(f), modq=Mod(1,q));
  if(valuation(polcoef(f,0),q)!=1 || polcoef(h,0)!=0,error("missing first digit"));
  if(valuation(f*modq,x)!=3 || !polisirreducible(f),error("cubic disk or orbit"));
  my(other=lift(f*modq/x^3)*modq);
  if(poldegree(gcd(other,deriv(other)))>0,error("another ramified disk"));
  my(listB=List(),norms=List(),all=factorpadic(h,q,14));
  for(j=1,matsize(all)[1],my(b=all[j,1],d=poldegree(b));
    if(lift(b*modq)==x^d,
      for(k=1,all[j,2],
        my(v=valuation(polresultant(b,f),q));
        if(v>=13,error("insufficient precision"));
        listput(listB,d);listput(norms,v))));
  if(vecsort(Vec(listB))!=expected_degrees || vecsort(Vec(norms))!=expected_norms,
    error("critical factors or norms",[listB,norms]));
  my(actual=valuation(nfdisc([f,[q]]),q));
  if(actual!=expected_diff || vecsum(Vec(norms))!=actual,error("maximal-order different"));
  print([p,q]," critical degrees ",listB,", norm valuations ",norms,", field-discriminant exponent ",actual);
};
\\ Prepare only the digits which can affect the different of an Eisenstein disk.
disk_exponent(f,q) = {
  my(m=valuation(f*Mod(1,q),x),s=1+valuation(m,q),P=x^m);
  if(m<1 || valuation(polcoef(f,0),q)!=1,error("not an Eisenstein disk"));
  if(s==1,return(m-1));
  my(g=sum(j=0,m*s-1,(polcoef(f,j)%q^(s-j\m))*x^j));
  my(u0=(g*Mod(1,q))/x^m,inv=1/Mod(u0,x^m));
  for(k=1,s-1,
    my(r=g%P);
    if(r && valuation(content(r),q)<k,error("lost precision"));
    P+=q^k*liftall(lift(Mod(r/q^k*Mod(1,q),x^m)*inv)));
  return(vecmin(vector(m,j,if(polcoef(P,j),m*valuation(j*polcoef(P,j),q)+j-1,m*s))));
};
quadratic_residue_disk() = {
  my(q=3,k=(x^2+2*x+2)*Mod(1,3),g=2*x^5+x^4+2*x^3+2*x^2+x+4,
     f=x^11+g^11-1,other=(f*Mod(1,3))/k^3,
     fs=factorpadic(deriv(f),q,12),hits=List());
  if(!polisirreducible(f) || valuation(f*Mod(1,q),k)!=3 ||
     poldegree(gcd(other,deriv(other)))>0,error("quadratic residue disk"));
  if(valuation(content(f%lift(k)),q)!=1,error("first digit over the unramified quadratic field"));
  for(j=1,matsize(fs)[1],my(h=fs[j,1],red=h*Mod(1,q));
    if(poldegree(gcd(red,k))>0,listput(hits,[poldegree(h),valuation(polresultant(h,f),q)])));
  if(Vec(hits)!=[[6,6]] || valuation(nfdisc([f,[q]]),q)!=6,error("residue-degree accounting"));
  print("Degree-55 field: one cubic disk of residue degree two, discriminant exponent 6");
};
run() = {
  check_cluster(11,7,2,2,[1,1],[1,1],2);
  check_cluster(11,3,5,1,[1,2],[1,2],3);
  check_cluster(17,3,5,1,[1,3],[1,3],4);
  check_cluster(23,3,5,1,[1,1,1],[1,1,1],3);
  my(patterns=Map());
  forstep(a=5,53,6,my(g=(5+x)^a+(5-x+x^2)^a-1,
    row=[polcoef(g,0)%9,polcoef(g,1)%9,polcoef(g,2)%9,
         polcoef(g,3)%3,polcoef(g,4)%3,polcoef(g,5)%3]);
    if(mapisdefined(patterns,a%18),if(mapget(patterns,a%18)!=row,error("inconsistent row")),mapput(patterns,a%18,row)));
  forprime(p=11,180,if(p%6==5,
    my(f=(5+x)^p+(5-x+x^2)^p-1);
    if(disk_exponent(f,3)!=3+(p%18==17),error("finite jet",p))));
  quadratic_residue_disk();
  print("cubic coefficients by exponent modulo 18: ",Mat(patterns));
};
iferr(run(),E,print(E);quit(1));
