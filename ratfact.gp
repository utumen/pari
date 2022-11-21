/* Find all rational roots */

/* P assumed univariate */

factrat(P)=
{
  my(v=variable(P),N,D,L=[]);
  if(type(P)!="t_POL",error("not a polynomial in factrat"));
  if(type(subst(P,v,Euler))!="t_REAL",
    error("not a univariate real polynomial in factrat"));
  P=P/content(P);N=subst(P,v,0);D=pollead(P);
  if(N==0,L=[0];P/=v^valuation(P,v);N=subst(P,v,0));
  fordiv(D,d,
    fordiv(N,n,
      forstep(k=-1,1,2,
        if(subst(P,v,k*n/d)==0,L=concat(L,k*n/d)))));
  L;
}

  
  
  
