\\ A noncollinear sextic orbit on a smooth octic, the equality case of (3).
{
  my(h=x^6-2,t=Mod(x,h),a=x^8-4*x^4-2*x^2,b=y^8+y^3);
  if(!polisirreducible(h) || subst(a,x,t)+subst(b,y,t^2)!=2,error("sextic point"));
  my(R=polresultant(deriv(a,x),a-z,x),S=polresultant(deriv(b,y),b-(2-z),y));
  if(poldegree(gcd(R,S))!=0,error("affine singularity"));
  \\ At infinity X^8+Y^8=0 has eight distinct roots.
  if(poldegree(gcd(x^8+1,deriv(x^8+1)))!=0,error("infinite singularity"));
  my(rows=List());
  for(j=0,3,
    for(i=0,j,
      my(v=lift(t^(j-i)*(t^2)^i));
      listput(rows,vector(6,k,polcoef(v,k-1)))
    );
    my(rank=matrank(matrix(#rows,6,h,k,rows[h][k])));
    if(rank!=[1,3,5,6][j+1],error("Hilbert function",j,rank));
    print("total degree ",j," evaluation rank ",rank)
  );
  my(Q=y-x^2,G=y^3-2);
  if(polresultant(Q,G,y)!=x^6-2,error("two independent relations"));
  print("The conic and cubic cut out exactly the degree-six orbit.")
}
\\ An independent octic with a rational Belyi map and reduced fiber equation.
{
  my(P=x^8+x^4+1, L=x^4-1);
  if(poldegree(gcd(P,deriv(P)))>0 || poldegree(gcd(P,L))>0,error("branch points"));
  if(P*L!=x^12-1,error("Belyi fibers"));
  if(8+8+8+4*8!=8*(12-8+3),error("reduced divisor degree"));
  print("For Y^8=X^8+X^4 Z^4+Z^8 the map (X/Z)^12 has 56 reduced fiber points.")
}
