/* r=(a*e+b)/(c*e+d)
   c*e*r+d*r-a*e-b */
   
finde(r)=
{
  my(e=exp(1),V,F);
  V=lindep([1/Pi,e*r,r,e,1]);
  if (V[1],return([1,0]));
  V=V[^1];if(V[1]==0 && V[3]==0,return([1,0]));
  if (V[1]*V[4]==V[3]*V[2],return([1,0]));
  F=(-V[3]*'x-V[4])/(V[1]*'x+V[2]);
  [F,exponent(subst(F,'x,e)-r)];
}

exam(k,si)=
{
  my(b=(n->si*(n+1)),a=(n->n+k),r=cflimit([a,b]));
  finde(r);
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

exam21(lim=20)=
{
  my(a,b,r);
  for(b1=0,lim,
    for(b2=0,0,
      b=(n->-((n+1)^3+b1*(n+1)^2));
      for(a1=0,lim,
        parfor(a2=0,lim,
          a=(n->n^2+a1*n+a2);
/*          if(a1==0&&a2==2&&b1==0&&b2==1,print([a,b,cflimit([a,b])])); */
          r=cflimit([a,b]);
          if(r,
            my([F,e]=finde(r));
            if(e<-50,print([a1,a2,b1,b2,F,e])))))));
}

exam21(lim=20)=
{
  my(a,b,r);
  for(b1=0,lim,
    for(b2=0,0,
      b=(n->-((n+1)^3+b1*(n+1)^2));
      for(a1=0,lim,
        parfor(a2=0,lim,
          a=(n->n^2+a1*n+a2);
/*          if(a1==0&&a2==2&&b1==0&&b2==1,print([a,b,cflimit([a,b])])); */
          r=cflimit([a,b]);
          if(r,
            my([F,e]=finde(r));
            if(e<-50,print([a1,a2,b1,b2,F,e])))))));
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
