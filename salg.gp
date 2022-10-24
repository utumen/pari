myalgdep(r,k)=
{
  my(L=lindep(concat(exp(1),powers(r,k))),M);
  if(L[1],return(0));
  M=factor(Polrev(L[^1]))[,1];
  for(i=1,#M,
    my(P=M[i]);
    if(exponent(subst(P,'x,r))<-50,
      if(poldegree(P)<=2,return(0),return(P))
    )
  );
  return(0);
}

myalgdep2(r,k)=
{
  my(L=lindep(concat(exp(1),powers(r,k))),M);
  if(L[1],return(0));
  M=factor(Polrev(L[^1]))[,1];
  for(i=1,#M,
    my(P=M[i]);
    if(exponent(subst(P,'x,r))<-50,return(P))
  );
  return(0);
}

mypolroots(P)=my(fa=factor(P)[,1],V=[]);for(i=1,#fa,my(r=fa[i]);if(poldegree(r)==1&&pollead(r)==1,my(m=-polcoef(r,0));if(m>=0,V=concat(V,m))));V;

isinvec(V,a)=for(i=1,#V,if(a==V[i],return(1)));0;

mycheck(v)=
{
  my(r,s);
  default(realprecision,38);
  r=cflimit(v);s=myalgdep(r,3);
  if(s==0,return(0));
  default(realprecision,115);
  r=cflimit(v);return(polredabs(myalgdep(r,3)));
}

mycheck2(v)=
{
  my(r,s);
  default(realprecision,38);
  r=cflimit(v);s=fracdep(r,2^(1/3));
  if(s==0,return(0));
  default(realprecision,115);
  r=cflimit(v);return(fracdep(r,2^(1/3)));
}

  default(realprecision,77);
  C=[lfun(-3,2),lfun(-4,2),lfun(-7,2),lfun(-8,2)];
  
mycheck3(v)=
{
  my(r);
  default(realprecision,77);
  r=cflimit(v);
  if (exponent(r)<-80,return(0));
  return(fracdep(r,C));
}

mycheck4(v)=
{
  my(r);
  default(realprecision,38);
  r=cflimit(v);
  if (exponent(r)<-50,return(0));
  return(fracdep(Pi*[1,1/sqrt(2),1/sqrt(3),1/sqrt(5)],r));
}

do(lim)=my(v,s);for(a1=1,lim,for(a0=-lim,lim,parfor(b2=-lim,lim,if(b2&&a1^2+4*b2>0,for(b1=-lim,lim,for(b0=-lim,lim,if(issquare(b1^2-4*b0*b2),my(V=mypolroots(b2*x^2+b1*x+b0));v=[n->a1*n+a0,n->if(isinvec(V,n),1,b2*n^2+b1*n+b0)];s=mycheck(v);if(s,print([[a1*'n+a0],[b2*'n^2+b1*'n+b0]],": ",s)))))))));

do2(lim)=my(v,s);for(a1=1,lim,for(a0=-lim,lim,parfor(b2=-lim,lim,if(b2&&a1^2+4*b2>0,for(b1=-lim,lim,for(b0=-lim,lim,if(issquare(b1^2-4*b0*b2),my(V=mypolroots(b2*x^2+b1*x+b0));v=[n->a1*n+a0,n->if(isinvec(V,n),1,b2*n^2+b1*n+b0)];s=mycheck2(v);if(s,print([[a1*'n+a0],[b2*'n^2+b1*'n+b0]],": ",s)))))))));

do3(lim)=my(v,s);for(a1=1,lim,for(a0=-lim,lim,parfor(b2=-lim,lim,if(b2&&4*a1^2+4*b2>0,for(b1=-lim,lim,for(b0=-lim,lim,if(issquare(b1^2-4*b0*b2),my(V=concat(0,mypolroots(b2*x^2+b1*x+b0)));v=[n->(2*n-1)*(a1*(n^2-n)+a0),n->if(isinvec(V,n),1,n^4*(b2*n^2+b1*n+b0))];s=mycheck3(v);if(s,print([[a1*'n+a0],[b2*'n^2+b1*'n+b0]],": ",s)))))))));

do4(lim)=my(v,s);for(a1=1,lim,for(a0=-lim,lim,parfor(b2=-lim,lim,if(b2&&a1^2+4*b2>0,for(b1=-lim,lim,for(b0=-lim,lim,if(issquare(b1^2-4*b0*b2),my(V=mypolroots(b2*x^2+b1*x+b0));v=[n->a1*n+a0,n->if(isinvec(V,n),1,b2*n^2+b1*n+b0)];s=mycheck4(v);if(s,print([[a1*'n+a0],[b2*'n^2+b1*'n+b0]],": ",s)))))))));

exportall()

