/* r=(a*pi+b)/(c*pi+d) */
   
findpi(r)=
{
  my(pi=Pi(),V,F);
  V=lindep([Euler(),pi*r,r,pi,1]);
  if (V[1],return([1,0]));
  V=V[^1];if(V[1]==0 && V[3]==0,return([1,0]));
  if (V[1]*V[4]==V[3]*V[2],return([1,0]));
  F=(-V[3]*'x-V[4])/(V[1]*'x+V[2]);
  [F,exponent(subst(F,'x,pi)-r)];
}

findgen(C,r)=
{
  my(V,F);
  V=lindep([Euler(),C*r,r,C,1]);
  if (V[1],return([1,0]));
  V=V[^1];if(V[1]==0 && V[3]==0,return([1,0]));
  if (V[1]*V[4]==V[3]*V[2],return([1,0]));
  F=(-V[3]*'x-V[4])/(V[1]*'x+V[2]);
  [F,exponent(subst(F,'x,C)-r)];
}

OKrt(b0,b1,b2)=
{
  my(fa);
  if(!issquare(b1^2-4*b0*b2),return(1));
  fa=factor(b0*'x^2+b1*'x+b2)[,1];
  for(i=1,#fa,
    my(P=fa[i],r=-polcoef(P,0)/polcoef(P,1));
    if(r>=0 && denominator(r)==1,return(0))
  );return(1);
}
  
exam(a0,b0,lim=20)=
{
  my(a,a1,b,b1,b2,r);
  for(b1=-lim,lim,
    for(b2=-lim,lim,
      if(OKrt(b0,b1,b2),
        b=(n->b0*n^2+b1*n+b2);
        parfor(a1=-lim,lim,
          a=(n->a0*n+a1);
/*          print1([b1,b2,a1]); */
          r=cflimit([a,b]);
          if(r,
            my([F,e]=findpi(r));
            if(e<-50,print([a1,b1,b2,F,e])))))));
}

examsqgen(C,a0,b0,lim=20)=
{
  my(a,b,r);
  for(b1=-lim,lim,
    for(b2=-lim,lim,
      if(OKrt(b0,b1,b2),
        b=(n->b0*n^2+b1*n+b2);
        for(a1=-lim,lim,
          a=(n->a0*n+a1);
/*          print1([b1,b2,a1]); */
          if(a0^2+a1^2,
          r=cflimit([a,b]);
          if(r,
            my([F,e]=findgen(C,r),T);
            if(e<-50,T=cftype([a,b]);if(T[3]==6,print([a0*'x+a1,b0*'x^2+b1*'x+b2,F,T[2][2],e])))))))));
}

exampi2(lim=20)=
{
  my(a,a1,a2,a3,b,b1,r,C=Pi^2);
  for(b1=-lim,lim,
    if(!b1,next());
    for(b0=-lim,lim,
     if(b0%b1==0&&b0*b1<0,next());
     b=(n->(n+1)^3*(b1*n+b0));
     for(a0=1,lim,
       if(a0^2+4*b1<=0,next());
       for(a1=-lim,lim,
         parfor(a2=-lim,lim,
          a=(n->a0*n^2+a1*n+a2);
          r=cflimit([a,b]);
          if(r,
            my([F,e]=findgen(C,r),T);
            if(e<-50,T=cftype([a,b]);if(T[3]==6,print([a0,a1,a2,b0,b1,F,T[2][2],e])))))))));
}

exampigen(C,lim=20)=
{
  my(a,a1,a2,a3,b,b1,r);
  for(b1=-lim,lim,
    if(!b1,next());
     b=(n->b1*(n+1)^4);
     for(a0=1,lim,
       for(a1=-lim,lim,
         parfor(a2=-lim,lim,
          a=(n->a0*n^2+a1*n+a2);
          r=cflimit([a,b]);
          if(r,
            my([F,e]=findgen(C,r),T);
            if(e<-50,T=cftype([a,b]);if(T[3]==6,print([a0,a1,a2,b1,F,T[2][2],e]))))))));
}

exampi3(lim=20)=
{
  my(a,b,r,C=Pi^3);
  for(b1=-lim,lim,
    if(!b1,next());
     b=(n->b1*(n+1)^6);
     for(a0=1,lim,
       if(a0^2+4*b1<=0,next());
       for(a1=-lim,lim,
         for(a2=-lim,lim,
          parfor(a3=-lim,lim,
          a=(n->a0*n^3+a1*n^2+a2*n+a3);
          r=cflimit([a,b]);
          if(r,
            my([F,e]=findgen(C,r),T);
            if(e<-50,T=cftype([a,b]);if(T[3]==6,print([a0,a1,a2,a3,b1,F,T[2][2],e])))))))));
}

exam2(lim=20)=
{
  my(a,b,r);
  for(b1=0,lim,
    for(b2=-lim,lim,
      b=(n->-(4*(n+1)^2+b1*(n+1)+b2));
      for(a1=0,lim,
        parfor(a2=0,lim,
          a=(n->4*n^2+a1*n+a2);
/*          if(a1==0&&a2==2&&b1==0&&b2==1,print([a,b,cflimit([a,b])])); */
          r=cflimit([a,b]);
          if(r,
            my([F,e]=finde(r));
            if(e<-50,print([a1,a2,b1,b2,F,e])))))));
}

OK(a1,a2,b1,b2)=
{
  my(d,r=issquare(a1^2-4*a2,&d),lap,lam,Qp,Qm,P);
  if(!r,return(1));
  lap=(-a1+d)/2;lam=(-a1-d)/2;
  Qp=('x-lap)*('x+1-lap);Qm=('x-lam)*('x+1-lam);
  P=('x+1)*(('x+1)^2+b1*('x+1)+b2);
  if(P%Qp==0||P%Qm==0,return(0));
  return(1);
}
  
exam21(lim=20)=
{
  my(a,b,r,d,la);
  for(b1=0,lim,
    for(b2=0,lim,
      b=(n->-((n+1)^3+b1*(n+1)^2+b2*(n+1)));
      for(a1=0,lim,
        parfor(a2=0,lim,
          a=(n->n^2+a1*n+a2);
          if(OK(a1,a2,b1,b2),
            r=cflimit([a,b]);
            if(r,
              my([F,e]=finde(r));
              if(e<-50,print([a1,a2,b1,b2,F,e]))))))));
}

exam2test(lim=10)=
{
  my(a,b,r);
  for(b1=0,lim,
    for(b2=-lim,lim,
      b=(n->-(4*(n+1)^2+b1*(n+1)+b2));
      for(a1=-lim,lim,
        parfor(a2=0,lim*lim,
          a=(n->4*n^2+a1*n+a2);
/*          if(a1==0&&a2==2&&b1==0&&b2==1,print([a,b,cflimit([a,b])])); */
          r=cflimit([a,b]);
          if(r,
            my([F,e]=finde(r));
            if(e<-50,print([a1,a2,b1,b2,F,e])))))));
}

exam2new(lim=10)=
{
  my(a=(n->4*n^2+'a1*n+'a2),b=(n->-(4*(n+1)^2+'b1*(n+1)+'b2)),ab=[a,b],r);
  for(bb1=0,lim,
    my(ab1=cfsubst(ab,'b1,bb1));
    for(bb2=0,lim^2,
      my(ab2=cfsubst(ab1,'b2,bb2));
      for(aa1=0,4*lim,
        my(ab3=cfsubst(ab2,'a1,aa1));
        parfor(aa2=0,4*lim*lim,
          my(ab0=cfsubst(ab3,'a2,aa2));
          if(aa1==0&&aa2==2&&bb1==0&&bb2==1,print([ab0,cflimit(ab0)]));
          r=cflimit(ab0);
          if(r,
            my([F,e]=finde(r));
            if(e<-50,print([a1,a2,b1,b2,F,e])))))));
}

exam3(b1,lim=40)=
{
  my(b=(n->-(n+b1)*(n+1)^2));
  for(a1=-lim,lim,
    parfor(a2=-lim,lim,
      my(a=(n->n^2+a1*n+a2));
      my(r=cflimit([a,b]));
      if(r,
        my([F,e]=finde(r));
        if(F&&e<-50,print([a1,a2,F,e])))));
}

exam4(b1,lim=40)=
{
  my(b=(n->(n+b1)*(n+1)^2));
  for(a1=-lim,lim,
    parfor(a2=-lim,lim,
      my(a=(n->n^2+a1*n+a2));
      my(r=cflimit([a,b]));
      if(r,
        my([F,e]=finde(r));
        if(F&&e<-50,print([a1,a2,F,e])))));
}

            
      
/* [1/(k!*(exp(1)-sum(j=0,k,1/j!))),[n+k],[n+1]] */
/* [(-1)^(k+1)/(k!*(1-sum(j=0,k,(-1)^j/j!)*exp(1))),[n+k+2],[-(n+1)]] */
