\\ Local maximal-order checks for three degree-22 Fermat intersections.
checkdisk(b,c,expected) = {
  my(F=x^11+(x^2+b*x+c)^11-1, d=deriv(F), a, taylor, result);
  if(!polisirreducible(F), error("reducible intersection"));
  if(gcd(Mod(1,7)*F,Mod(1,7)*d) != Mod(1,7)*(x^2-x-1), error("critical residue"));
  a = Mod((1+O(7^5))*t,t^2-t-1);
  for(j=1,3, a-=subst(d,x,a)/subst(deriv(d),x,a));
  if(valuation(lift(subst(d,x,a)),7)<5, error("critical lift"));
  \\ Every lift through this critical residue gives the same first test modulo 49.
  for(j=0,6, for(k=0,6,
    my(z=Mod(t+7*(j+k*t),t^2-t-1));
    if(valuation(lift(subst(F,x,z)-subst(F,x,a)),7)<2, error("test lift changed digit"))));
  taylor=valuation(lift(subst(F,x,a)),7);
  result=[taylor,valuation(poldisc(F),7),valuation(nfdisc([F,[7]]),7)];
  if(result!=expected, error("local discriminants",result));
  print([b,c], "  ", result);
}
checkdisk(3,5,[1,2,2]);
checkdisk(31,40,[2,4,0]);
checkdisk(80,285,[3,6,2]);

\\ Three distinct ramified places in the same number field above five.
{
  my(F = x^22+x^11-1, K, places, red);
  if(!polisirreducible(F), error("reducible intersection"));
  red = factormod(F,5);
  if(vecsort(vector(matsize(red)[1],i,[poldegree(red[i,1]),red[i,2]]))
      != [[1,2],[5,2],[5,2]], error("unexpected residue disks"));
  K = nfinit([F,[5]]);
  places = vecsort(apply(P->[P.e,P.f],idealprimedec(K,5)));
  if(places != [[2,1],[2,5],[2,5]], error("wrong ramification or residue degrees"));
  if(valuation(nfdisc([F,[5]]),5) != 11, error("wrong field discriminant at five"));
  print("At five, (e,f) = ",places,", field-discriminant valuation 11");
}

\\ Higher contact at a quadratic residue, including wild ramification.
checkcontact(r,different) = {
  my(F = (x^2-x-1)^r-7, K, prim);
  if(!polisirreducible(F), error("expected a single point"));
  K = nfinit([F,[7]]);
  prim = idealprimedec(K,7);
  if(#prim != 1 || prim[1].e != r || prim[1].f != 2, error("wrong contact index"));
  if(valuation(nfdisc([F,[7]]),7) != different, error("wrong discriminant valuation"));
  print("At seven, contact ", r, " has (e,f) = ", [r,2], " and discriminant valuation ", different);
}
checkcontact(3,4);
checkcontact(7,26);

\\ Two double residues of the same section have different maximal-order behavior.
{
  my(F=x^29+(x^2+30*x-26)^29-1, q=23, K, P, t, e2, places);
  if(!polisirreducible(F),error("expected one degree-58 field"));
  forstep(a=2,5,3,
    if(subst(F,x,a)%q || subst(deriv(F),x,a)%q || subst(deriv(deriv(F)),x,a)%q==0,
      error("expected an exactly double root")));
  if((subst(F,x,2)/q)%q!=15 || (subst(F,x,5)/q)%q!=0,error("unexpected first digits"));
  K=nfinit([F,[q]]);
  if([valuation(poldisc(F),q),valuation(K.index,q),valuation(K.disc,q)]!=[3,1,1],
    error("wrong local discriminant or index"));
  P=idealprimedec(K,q);
  places=vecsort(apply(v->[v.e,v.f],P));
  if(places!=[[1,1],[1,2],[1,16],[1,37],[2,1]],error("wrong splitting",places));
  e2=select(v->v.e==2,P)[1];
  t=nfmodpr(K,Mod(x,F),e2);
  if(t!=2,error("ramified place at wrong residue"));
  print("At 23 on the degree-58 section, x = ",t," ramifies. Index and field valuations are both 1.");
}
