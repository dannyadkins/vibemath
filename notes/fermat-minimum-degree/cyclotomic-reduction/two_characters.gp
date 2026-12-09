\\ Run from this directory. The first file defines the moments and the
\\ finite-field elimination, and replays the four data-table exceptions.
read("check_exceptions.gp");

\\ If a prime does not divide k, any common residue root of v is a
\\ root of the indicated monic gcd h. This follows from the integer
\\ resultant identity for each pair of polynomials v_i/h,v_j/h.
bad_primes(v,h) = {
  my(k=0);
  v=apply(z->simplify(z/h),v);
  for(i=1,#v,
    if(type(v[i])!="t_POL" && type(v[i])!="t_INT",error("division by h failed"));
    if(denominator(content(v[i]))!=1,error("nonintegral quotient"));
    for(j=i+1,#v,if(v[i] && v[j],k=gcd(k,polresultant(v[i],v[j]))));
  );
  if(!k,error("zero resultant bound"));
  Set(Vec(factor(k)[,1]));
};

check_two(J) = {
  my(e=concat(equations(J[1]),equations(J[2])),R,M=[],bad,b,h,p);
  R=vector(#e-1,i,polresultant(e[1],e[i+1],'x));
  h='y*('y-2)*('y-1)^(if(J[1]==3,2,4));
  bad=bad_primes(R,h);
  for(a=0,2,
    b=if(a==0,'x,'x-1);
    bad=setunion(bad,bad_primes(apply(z->subst(z,'y,a),e),b));
  );
  for(i=1,#J,
    my(j=J[i],f=moment(j));
    M=concat(M,[f,simplify(('t-1)^j*subst(f,'t,'t/('t-1)))]);
  );
  bad=setunion(bad,bad_primes(M,'t));
  for(i=1,#bad,
    p=bad[i];if(p<11,next);
    if((J==[3,7] && p==23) || (J==[5,7] && (p==239 || p==196087)),
      \\ Faulhaber's formula gives this power sum as p B_(p-j) modulo p^2.
      forstep(j=3,5,2,
        if(sum(a=1,p-1,Mod(a,p^2)^(p-j))==0,error("irregular fallback index")));
      check(p,[3,5]),
      check(p,J)
    );
  );
  print("Verified the all-prime elimination for moments ",J);
};
check_two([3,7]);
check_two([5,7]);
