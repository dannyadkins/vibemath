weights(F,U,q) = {
  my(h=factor(gcd(Mod(1,q)*U,Mod(1,q)*F)),w=0);
  for(i=1,matsize(h)[1],my(g=lift(h[i,1]));
    if((Mod(1,q)*deriv(U))%h[i,1]!=0 && valuation(content(F%g),q)==1 && (Mod(1,q)*deriv(F))%h[i,1]==0,w+=poldegree(g)));
  return(w);
};
section(p,k,P,Q) = {
  my(A=P*deriv(Q)-deriv(P)*Q,B=k*P*Q+x*A,n=p-1,U=x^n*B+A,F=Q^p*(1+x^p)^k-P^p,J=n*B*A+x*(deriv(B)*A-B*deriv(A)));
  if(B*(1+x^p)-x*U!=k*P*Q || x*B*deriv(U)-(n*B+x*deriv(B))*U!=-J,error("critical identities"));
  my(sq=U/gcd(U,deriv(U)));
  if(poldegree(sq/gcd(sq,P*Q*A*B*x))<p-12,error("critical cardinality"));
  if(p==29 && k==1 && P==8*x^2-x+1 && Q==1+x,
    my(q=7,fs=factor(F),degrees=vector(matsize(fs)[1],i,poldegree(fs[i,1])),disc=sum(i=1,matsize(fs)[1],valuation(nfdisc([fs[i,1],[q]]),q)));
    if(degrees!=[1,57] || valuation(pollead(F),q)!=1 || weights(F,U,q)!=1 || disc!=1,error("actual point field",[degrees,disc]));
    print("Mixed conic at exponent 29, degrees ",degrees,", critical weight and field discriminant valuation both 1 at prime 7"));
};
run() = {
  forprime(p=17,97,section(p,1,8*x^2-x+1,1+x);section(p,2,3*x^3+2*x^2+1,x+5);section(p,3,1+x^3+x^4,3*x-2));
};
iferr(run(),E,print(E);quit(1));
