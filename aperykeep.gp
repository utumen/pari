/* Given a, b, find r(n) and new CF */

install(cftypeshort,"GD0,L,");
mysqrt(z)=my(t,y);t=issquare(z,&y);return(if(t,y,sqrt(z)));

mypolroots(P)=
{ my(fa=factor(P)[,1],V=[]);
  for(i=1,#fa,
    my(Q=fa[i]);
    if(poldegree(Q)==1,
      V=concat(V,-polcoef(Q,0)/polcoef(Q,1)),
      V=concat(V,polroots(Q))));
  V;
}

/* Case 4: be = 2*al+2 and b0 > 0 */
cfb4gen(a,b,TA,TB)=
{ my(al=TA[1],a0=TA[2],b0=TB[2],ab0=abs(a0)/mysqrt(b0));
  my(A,B,R,RC,DC,Z,an,bn,VR);
  A=Ser(concat(1,TA[3..#TA]));B=Ser(concat(1,TB[3..#TB]));
  VR=vector(al+1,m,eval(Str("r",m)));
  R=1+sum(m=1,al+1,VR[m]*x^m)+O(x^(al+2));
  Z=R*(ab0*x*subst(A,x,x/(1+x))+(1+x)*subst(R,x,x/(1+x)))-(1+x)^(-al)*B;
  if (polcoef(Z,0),error("bug 40"));
  R=1;
  for(m=1,al+1,
    my(z=subst(polcoef(Z,m),VR[m],x),c=polcoef(z,1));
    if(!c,
      break(),
      c=-polcoef(z,0)/c;Z=subst(Z,VR[m],c);R+=c/'n^m));
  R*=sign(a0)*mysqrt(b0)*'n^(al+1);
  RC=(n->if(n==0||n==1,0,subst(R,'n,n)));
  DC=(n->RC(n)*(a(n+1)+RC(n+1))-b(n));
  if(DC(3)==0,error("no acceleration found in case 4"));
  if(DC(0),
     an=(n->if(n==0,a(0)+RC(0),if(n==1,a(1)+RC(1),a(n)+RC(n)-RC(n-2)*DC(n-1)/DC(n-2))));
     bn=(n->if(n==0,-DC(0),b(n-1)*DC(n)/DC(n-1)));
     print("type 1"),
     an=(n->if(n==0,0,if(n==1,a(1)+RC(1),if(n==2,a(2)+RC(2),a(n)+RC(n)-RC(n-2)*DC(n-1)/DC(n-2)))));
     bn=(n->if(n==0,1,if(n==1,-b(0),b(n-1)*DC(n)/DC(n-1))));
     print("type 2")
  );
  return ([RC,DC,an,bn]);
}

/* Case 8: be = 2*al, a0^2+4*b0 = 0, 2*a1 = b1-al, and B3 > 0 */
/* r1 = (2*a1+1+sqrt(B3))/2 with B3 = (2*a1+2*al-1)^2-2*al*(al-1) */
cfb8gen(a,b,TA,TB)=
{ my(al=TA[1],a0=TA[2]);
  my(A,B,R,RC,DC,Z,z,an,bn,LR,RR,ct,jk,P,VR);
  P=cftype(a,b)[2][4];
  A=Ser(concat(concat(1,TA[3..#TA]),[0,0]));B=Ser(concat(1,TB[3..#TB]));
  VR=vector(al+2,m,eval(Str("r",m)));
  R=1+sum(m=1,al+2,VR[m]*x^m)+O(x^(al+3));
  Z=R*(-2*subst(A,x,x/(1+x))+subst(R,x,x/(1+x)))+(1+x)^(-al)*B;
  if (polcoef(Z,0),error("bug 80"));
  if (polcoef(Z,1),error("bug 81"));
  z=subst(polcoef(Z,2),'r1,x);
  if (poldegree(z)!=2,error("bug 82"));
  LR=mypolroots(z);RR=vector(#LR);ct=0;jk=0;
  for(j=1,#LR,
    my(Z0);
    R=1+LR[j]/'n;Z0=subst(Z,r1,LR[j]);
    for(m=2,al,
      z=subst(polcoef(Z0,m+1),VR[m],x);
      c=polcoef(z,1);
      if(!c,
        break(),
        c=-polcoef(z,0)/c;Z0=subst(Z0,VR[m],c);R+=c/'n^m));
    R*=(-a0/2)*'n^al;
    RC=(n->if(n==0||n==1,0,subst(R,'n,n)));
    DC=(n->RC(n)*(a(n+1)+RC(n+1))-b(n));
    if (DC(3)==0,
      RR[j]=0,
      if (DC(0),
        an=(n->if(n==0,a(0)+RC(0),if(n==1,a(1)+RC(1),a(n)+RC(n)-RC(n-2)*DC(n-1)/DC(n-2))));
        bn=(n->if(n==0,-DC(0),b(n-1)*DC(n)/DC(n-1)));
        print("type 1"),
        an=(n->if(n==0,0,if(n==1,a(1)+RC(1),if(n==2,a(2)+RC(2),a(n)+RC(n)-RC(n-2)*DC(n-1)/DC(n-2)))));
        bn=(n->if(n==0,1,if(n==1,-b(0),b(n-1)*DC(n)/DC(n-1))));
        print("type 2")
      );
      if(cftype(an,bn)[2][4]<=P,RR[j]=0,ct++;jk=j;RR[j]=[RC,DC,an,bn])
    );
  );
  if(ct==0,error("no bauer acceleration found?"));
  if(ct==1,return(RR[jk]));
  error("two bauer accelerations found?");
}

cfbauergen(a,b,flag=0)=
{ my(T=cftype(a,b),TA,TB,R);
  if(T[3]!=4&&T[3]!=8,return(0));
  TA=cftypeshort(a);TB=cftypeshort(b);
  R=if(T[3]==4,cfb4gen(a,b,TA,TB),cfb8gen(a,b,TA,TB));
  return(if(flag,R,R[3..4]));
}                 

clostopolold(a)=
{ V=vector(10,n,a(n+3));subst(polinterpolate(V),x,x-3); }

/* sum_{j>=1}g!(j-1)/f!(j) */

cffromserold(f,g)=
{ my(a=(n->if(n==0,0,if(n==1,f(1),f(n)+g(n-1)))));
  my(b=(n->if(n==0,1,-f(n)*g(n))));
  [a,b];
}

cfprintold(a,b,N:small)=
{
  my(s:small);
  for(n:small=0,N-1,s=sign(b(n));print1(a(n));print1(if(s==1,"+","-"));print1(abs(b(n)),"/");if(n<N-1,print1("(")));
  print1(a(N));for(j=1,N-1,print1(")"));print("\n");
}

cfprint2(a,b,N:small)=
{
  my(s:small,R="");
  for(n:small=0,N-1,
    s=sign(b(n));
    R=concat(R,a(n));
    R=concat(R,if(s==1,"+","-"));
    R=concat(R,abs(b(n)));
    R=concat(R,"/");
    if(n<N-1,R=concat(R,"(")));
  R=concat(R,a(N));for(j=1,N-1,R=concat(R,")"));
  R;
}
