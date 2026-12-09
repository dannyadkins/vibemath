\\ Local factors of the ordered Fermat point field, using the coordinate X/(2X+3Y+Z).
{
  my(X=x,Y=y,Z=1-2*x-3*y);
  my(F=X^29+Y^29+Z^29,G=(X*Y+X*Z+Y*Z)*(X+Y)*(X+Z)*(Y+Z)+14);
  my(R=polresultant(F,G,y),q=7);
  if(poldegree(R)!=145 || valuation(pollead(R),q)!=0,error("projective chart"));
  my(v=valuation(poldisc(R),q), facts=factorpadic(R,q,24), total=0);
  if(v!=105 || vecsort(apply(poldegree,facts[,1])~)!=concat([vector(5,i,2),vector(8,i,6),vector(3,i,29)]),error("factor degrees"));
  for(i=1,matsize(facts)[1],
    my(g=facts[i,1],n=poldegree(g),disc=poldisc(g),dif=if(n==6,0,n-1));
    if(facts[i,2]!=1 || padicprec(disc,q)<=dif || valuation(disc,q)!=dif,error("factor discriminant"));
    if(n==6,if(!polisirreducible(Mod(liftall(g),q)),error("unramified sextic")),
      my(good=0);
      for(a=0,q-1,
        my(h=subst(g,x,x+a));
        if(valuation(polcoef(h,0),q)==1 && sum(j=1,n-1,valuation(polcoef(h,j),q)<1)==0,good=1)
      );
      if(!good,error("missing Eisenstein shift"))
    );
    total+=dif
  );
  if(total!=89,error("maximal order discriminant"));
  print("Field exponent ",total,", coordinate discriminant exponent ",v,", coordinate index exponent ",(v-total)/2);
}
