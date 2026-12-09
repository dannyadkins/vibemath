\\ Four different integral charts for a single degree-ten critical field.
{
  my(n=5,s=1,r=2,pol=x^10-176*567^9,K=nfinit(pol));
  my(y0=Mod(x,pol)/567,t0=2/(3*y0^2));
  my(f=3*u*v^2-2,a=14,b=33,charts=List(),j0=n*a*b*subst(subst(deriv(f,v),u,t0),v,y0));
  if(t0^n*b!=a,error("power equation"));
  forprime(q=2,11,
    my(P=idealprimedec(K,q));
    for(k=1,#P,
      my(i=idealval(K,t0,P[k])<0,j=idealval(K,y0,P[k])<0);
      my(U=if(i,1/t0,t0),V=if(j,1/y0,y0),scale=u^(s*i)*v^(r*j));
      my(F=simplify(scale*subst(subst(f,u,if(i,1/u,u)),v,if(j,1/v,v))));
      my(A=scale*if(i,b,a),B=scale*if(i,a,b),power=u^n*B-A);
      my(jac=deriv(F,v)*deriv(power,u)-deriv(F,u)*deriv(power,v));
      my(J=n*A*B*deriv(F,v)+u*A*(deriv(F,v)*deriv(B,u)-deriv(F,u)*deriv(B,v))-u*B*(deriv(F,v)*deriv(A,u)-deriv(F,u)*deriv(A,v)));
      my(ev=subst(subst(J,u,U),v,V),raw=subst(subst(jac,u,U),v,V));
      my(dif=idealval(K,K.diff,P[k]),exp=idealval(K,raw,P[k]));
      if(ev!=(-1)^j*t0^(-3*s*i)*y0^(-(3*r-2)*j)*j0,error("chart transition"));
      if(ev!=U*subst(subst(B,u,U),v,V)*raw,error("Jacobian identity"));
      if(dif>exp || exp>idealval(K,ev,P[k]),error("different exponent",q,i,j));
      listput(charts,2*i+j);
      print("q=",q," chart=",i,j," (e,f)=",[P[k].e,P[k].f]," different=",dif," Jacobian=",exp)
    )
  );
  if(vecsort(Vec(charts),,8)!=[0,1,2,3],error("missing integral chart"))
}
