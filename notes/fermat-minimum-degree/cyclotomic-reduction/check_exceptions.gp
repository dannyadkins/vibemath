\\ Newton sums give the sum of a polynomial f at the roots of U^2-aU+b.
moment(j) = {my(f='t);for(i=2,j,f='t*(1-'t)*deriv(f,'t));f};
pair(f,a,b) = {my(s=2,r=a,h=2*polcoef(f,0,'t)+a*polcoef(f,1,'t),v);for(i=2,poldegree(f,'t),v=a*r-b*s;h+=polcoef(f,i,'t)*v;s=r;r=v);h};
equations(j) = {my(f=moment(j),a='y,b='x,c=1-a+b);[pair(f,a,b),simplify(b^j*pair(f,a/b,1/b)),simplify(c^j*pair(f,(2-a)/c,1/c))]};
check(p,J) = {
  my(eqs=vector(0),mixed=0,one=Mod(1,p),f,a,b,q,res,roots,count=0);
  for(i=1,#J,
    my(j=J[i],v=equations(j));
    eqs=concat(eqs,one*v);
    f=moment(j);mixed=gcd(mixed,one*f);
    mixed=gcd(mixed,one*simplify(('t-1)^j*subst(f,'t,'t/('t-1))));
  );
  for(i=1,#(roots=polrootsmod(mixed,p)),
    if(roots[i]!=0 && roots[i]!=1,error("unexpected mixed solution ",p," ",roots[i])));
  res=0;
  for(i=2,#eqs,res=gcd(res,polresultant(eqs[1],eqs[i],'x)));
  if(res==0,error("elimination failed"));
  my(sums=polrootsmod(res,p));
  for(i=1,#sums,
    a=sums[i];q=0;
    for(j=1,#eqs,q=gcd(q,subst(eqs[j],'y,a)));
    if(q==0,error("unrestricted product"));
    roots=polrootsmod(q,p);
    for(j=1,#roots,
      b=roots[j];
      if(b!=0 && 1-a+b!=0,
        if(a!=1 || b!=1,error("unexpected torus solution ",p," ",[a,b]));
        count++;
      );
    );
  );
  if(count!=1,error("expected standard pair"));
  print(p,"  moments ",J,"  unique torus pair (sum, product) = (1,1); no mixed pair");
};
check(37,[3,7]);
check(16843,[5,7]);
check(2124679,[5,7]);
check(325669433,[3,7]);
