\\ A smooth conic with all six coefficients nonzero, missing the
\\ coordinate vertices. Both projection sheets occur in the sample.
sample(p,checkrank=0) = {
  my(n=p-1,A=2*x^2+3*x+5,B=7*x+11,C=13,L=(3*x+10)*x^n-(4*x+3),N=7-11*x^n);
  my(V=A*N^2+B*N*L+C*L^2,d=poldegree(V));
  if(gcd(V,deriv(V))!=1 || gcd(V,N*L*x)!=1 || d!=2*p,error("critical sample",[p,d]));
  my(hsize=vecsum(abs(Vec(V))));
  if(checkrank,
    my(q=1009,f=V*Mod(1,q),t=Mod(x,f),y=Mod(N,f)/Mod(L,f),J=sqrtint(d),I=(d-1-2*J)\2);
    if(subst(A,x,t)*y^2+subst(B,x,t)*y+C!=0,error("point algebra"));
    my(M=matrix(d,(I+3)*(J+1)),col=0,sm);
    for(i=0,I+2,for(j=0,J,my(z=lift(t^i*y^j));col++;for(h=0,d-1,M[h+1,col]=polcoef(z,h))));
    my(b=(I+1)*(J+1),rel=(I-1)*(J-1),r0=matrank(M[,1..b]),r1=matrank(M));
    if(r0!=b-rel || r1!=d,error("interpolation ranks",[d,r0,r1]));
    print("Exponent ",p,", ",d," critical points, boxes ",[I,J]," and ",[I+2,J],", ranks ",[r0,r1],", integral relations in first box ",rel));
  return(hsize);
};
two_centers() = {
  my(p=29,n=28,q=3191,d=-75,c=1827);
  \\ The actual critical points have t=1, with y=21 and y=29.
  for(i=1,2,my(y0=[21,29][i],B=3*y0^2+d*y0,fy=6*y0+2*d);
    if(3*y0^2+2*d*y0+c!=0 || valuation(2*y0^p-1,q)!=1 || (fy*B*(n*B-y0^2))%q==0,error("paired critical centers",y0)));
  my(G=polresultant(y^2+(x+d)*y+x^2+d*x+c,y^p+x^p-1,y));
  if(poldegree(G)!=58 || !polisirreducible(G) || valuation(nfdisc([G,[q]]),q)!=2,error("paired center discriminant"));
  print("Two critical centers with the same ratio, one degree-58 field, discriminant valuation 2 at 3191");
};
lift_checks() = {
  my(roots=[-3,1/2,2],D=#roots,u=Mod(x,x^2+1));
  for(k=1,5,
    my(V=matrix(D+k,D+k,i,j,if(i<=D,roots[i]^(j-1),if(j-1<i-D-1,0,binomial(j-1,i-D-1)*u^(j-i+D)))));
    my(expected=prod(i=1,D,(u-roots[i])^k*prod(h=1,i-1,roots[i]-roots[h])));
    if(matdet(V)!=expected,error("confluent Vandermonde",k)));
  forprime(l=5,31,for(a=2,8,forstep(sign=-1,1,2,
    my(g=polcyclo(l,x),computed=polresultant(g,a*x^2+sign*x,x));
    if(computed!=subst(g,x,-sign*a),error("split branch norm",[l,a,sign])))));
  print("Confluent determinants and both branch norms on the moving split conic checked");
};
independent_rows() = {
  my(I=5,J=4,N=25,b=(I+1)*(J+1),L=(I-2)*(J-1),m=b-L);
  my(E=matrix(N,b,h,c,my(k=h-1); (k^2)^((c-1)\(J+1))*(k^2+k^3)^((c-1)%(J+1))));
  my(K=matrix(b,L),lead=List(),col=0);
  for(i=0,I-3,for(j=0,J-2,
    col++;listput(lead,1+(J+1)*i+j+2);
    K[1+(J+1)*i+j+2,col]=1;
    K[1+(J+1)*(i+1)+j+1,col]=-2;
    K[1+(J+1)*(i+2)+j,col]=1;
    K[1+(J+1)*(i+3)+j,col]=-1));
  my(S=Set(Vec(lead)),C=setminus([1..b],S),A=E[1..m,],minor=matdet(matrix(m,m,h,c,A[h,C[c]])));
  if(E*K!=matrix(N,L) || abs(matdet(matrix(L,L,h,c,K[S[h],c])))!=1 || minor==0,error("selected rows or lattice basis"));
  if(matdet(A*A~)!=minor^2*matdet(K~*K),error("complementary Gram determinants"));
  print("Selected ",m," of ",N," geometric rows including a cusp, with exact complementary Gram identity");
};
run() = {
  independent_rows();
  lift_checks();
  two_centers();
  my(z=sample(29,1));for(i=1,3,if(sample([31,101,1009][i])!=z,error("moving exponent coefficient sum")));
  print("Exact critical resultant coefficient sum ",z," at 29,31,101,1009");
};
iferr(run(),E,print(E);quit(1));
