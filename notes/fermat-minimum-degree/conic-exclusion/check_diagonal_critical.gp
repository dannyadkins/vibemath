\\ Number-field discriminant at a prime dividing the leading coefficient.
nonmonic() = {
  my(p=29,q=7,F=8^p*(1+x^p)^2-(1+x^2)^p,U=x^(p-2)-1);
  if(!polisirreducible(F) || valuation(pollead(F),q)!=1,error("section field"));
  my(h=factor(gcd(Mod(1,q)*U,Mod(1,q)*F)),weight=0);
  for(i=1,matsize(h)[1],my(g=lift(h[i,1]));
    if(valuation(content(F%g),q)==1 && (Mod(1,q)*deriv(F))%h[i,1]==0,weight+=poldegree(g)));
  my(v=valuation(nfdisc([F,[q]]),q));
  if(weight!=1 || v!=3,error("projective contact",[weight,v]));
  print("Exponent 29, prime 7, leading valuation 1, simple weight ",weight,", field discriminant valuation ",v);
};

\\ Exact finite-place part for s=(b+a*t^2)/c. Its degree-n polynomial
\\ carries root multiplicities even if s=0 or the binomial splits.
finite_height(p,e,a,b,c) = {
  my(n=p-e,P=b^max(e,0)*(c*x-b)^n-b^max(-e,0)*a^p);
  if(gcd([a,b,c])!=1 || a*b*c==0,error("coefficients"));
  my(qs=factor(abs(n*a*b*c))[,1],lc=pollead(P),cont=content(P));
  for(i=1,#qs,my(q=qs[i],av=valuation(a,q),bv=valuation(b,q),cv=valuation(c,q));
    my(generic=min(n*av+e*(av-bv),min(n*bv,n*cv)));
    \\ Sum of local log maxima, in units of -log(q).
    my(actual=n*cv+valuation(cont,q)-valuation(lc,q));
    my(loss=actual-generic);
    if(loss<0 || loss>cv+valuation(n,q) || (loss && !(av==bv && bv<cv)),error("finite average",[p,a,b,c,q,loss])));
};

shape(p,a,b,c,want) = {
  my(F=c^p*(1+x^p)^2-(a*x^2+b)^p,T=factor(F));
  my(degs=vector(matsize(T)[1],i,[poldegree(T[i,1]),T[i,2]]));
  if(degs!=want,error("diagonal factors",[p,a,b,c,degs,want]));
};

signed_section(p,e,a,b,c) = {
  my(l=abs(e),n=p-e,k=if(e>0,e,2*l),S=1+x^p,R=b+a*x^e);
  my(F=if(e>0,c^p*S^e-R^p,c^p*x^(l*p)-(b*x^l+a)^p*S^l));
  my(cusps=if(e>0,e*((a==c)+(b==c)+(b==(-1)^(e+1)*a)),0));
  my(rho=Mod(x,x^2-x+1),tor=(a*rho^e+b*rho^(-e)==c),mult=tor*(1+(a==b && n%3==0)));
  my(known=(x^2+x+1)^mult);
  if(e>0 && b==c,known*=x^e);
  if(e>0 && b==(-1)^(e+1)*a,known*=(x+1)^e);
  my(D=divrem(F,known));
  if(D[2] || poldegree(D[1])!=k*p-cusps-2*mult || !polisirreducible(D[1]),error("signed family",[p,e,a,b,c]));
  if(e*deriv(S)*R-p*deriv(R)*S!=e*p*x^(e-1)*(b*x^n-a),error("log derivative"));
};

run() = {
  nonmonic();
  forprime(p=5,47,for(a=1,6,for(b=-5,5,if(b,for(c=1,8,if(gcd([a,b,c])==1,finite_height(p,2,a,b,c)))))));
  finite_height(29,2,1,1,7^13*3^9);finite_height(31,2,2^21,3^9,-11^8);
  for(i=1,2,my(p=[29,31][i],m=if(p%3==2,2,1));
    shape(p,1,1,-1,[[2,m],[2*p-2*m,1]]);
    shape(p,1,1,1,[[1,2],[2*p-4,1]]);
    shape(p,1,2,3,[[2*p,1]]));
  my(es=[1,2,3,4,-1,-2,-3],params=[[1,1,1],[1,1,-1],[1,2,3],[1,-1,2],[1,2,-3]]);
  for(i=1,#es,for(j=1,#params,my(e=es[i],a=params[j][1],b=params[j][2],c=params[j][3]);
    signed_section(29,e,a,b,c);finite_height(29,e,a,b,c)));
  print("35 signed-power sections at exponent 29 checked");
  print("Finite-place bounds and the diagonal cusp and torsion examples checked");
};
iferr(run(),E,print(E);quit(1));
