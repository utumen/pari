/* coeff a(n) of F_k(\G_1(N),a). */

san(N,k,n,a)=
{
  my(L=divisors(n),S=0,m,mk);
  for(i=1,#L,
    m=L[i]; mk=m^(k-1);
    if ((m-a)%N==0,S+=mk);
    if ((m+a)%N==0,S+=(-1)^k*mk)
  );
  S;
}

sanall(N,k,n)=
{
   my(L=divisors(n),V=vectorv(N),m,mk);
   for(i=1,#L,
      m=L[i]; mk=m^(k-1); mkm=(-1)^k*mk;
      V[m%N+1]+=mk; V[(-m)%N+1]+=mkm
   );
   if (k==2,V[1]-=2*sigma(n));
   return (V);
}

sanall0(N,k)=
{
  my(P=bernpol(k)/k);
  my(V=-N^(k-1)*vectorv(N,a,subst(P,x,(a-1)/N)));
  if (k==1,V[1]-=1/2);
  if (k==2,V[1]+=1/12);
  return (V);
}

/* F_k(\G_1(N);a) */

FK3(N,k,a,lim=100)=
{
 my(P,z,a0,V);
 if ((2*a)%N==0 && k%2==1,return(vectorv(lim+1)));
 a0=-N^(k-1)*subst(bernpol(k),x,frac(a/N))/k;
 if (k==1 && a%N==0,a0-=1/2);
 V=vectorv(lim+1); V[1]=a0;
 for (n=1,lim,V[n+1]=san(N,k,n,a));
 if (k==2 && a%N==0,
   V[1]+=1/12; for(n=1,lim,V[n+1]-=2*sigma(n))
 );V;
}

FK3all(N,k,lim=100)=
{
  M=matrix(N,lim+1);
  M[,1]=sanall0(N,k);
  for (n=1,lim,M[,n+1]=sanall(N,k,n));
  return (M~);
}
   
myvecprod(V1,V2)=
{
 return (vectorv(#V1,n,sum(m=0,n-1,V1[m+1]*V2[n-m])));
}

/* M_k(\G_0(N)) */

gunspacega0(N,k)=
{
  my(M,limm2,dim,lim,ra,S,limA,vind);
  dim=mfdim([N,k]); lim=mfsturm([N,k])+1;
  M=mfcoefs(mfinit([N,k],3),lim);
  limA=if(N<=2,1,N\2);
  vind=vector(matsize(M)[2],j,[0,0,0]);
  for (l=1,k\2,
    my(Va1,Va2);        
    Va1=FK3all(N,l,lim);
    if(2*l==k,Va2=Va1,Va2=FK3all(N,k-l,lim));
    fordiv(N,a1,
      my(g=gcd(a1,N/a1));
      for (a2=0,N\(2*a1),
        if (gcd(a2,g)>1,next());
        vind=concat(vind,[[l,a1,a2]]);
        S=sum(A=1,limA,if(gcd(A,N)>1,0,myvecprod(Va1[,(A*a1)%N+1],Va2[,(A*a2)%N+1])));
        M=concat(M,Mat(S));
        if (matsize(M)[2]>=dim,ra=matrank(M));
        if (ra==dim,
          my(vrank=matindexrank(M));
          return([matsize(M),dim,ra,vecextract(vind,vrank[2])]))
      )
    )
  );
  [matsize(M),dim,matrank(M)];
}

do0(N)=
{
  forstep(k=4,8,2,
    res=gunspacega0(N,k);
    if(res[2]!=res[3],print([N,k]);error("Hum"));
  );
  return(N);
}

/********************************************************************/

/* F_k(a)|_k\ga : s(gn) */

/* gavec contains [N,k,A,D,g,N/g,(C/g)^(-1)] */

sanga(gavec,a,n)=
{
   my(N,k,A,D,g,Ng,Cgi,V);
   [N,k,A,D,g,Ng,Cgi]=gavec;
   V=vector(Ng);
   fordiv(n,m,
     my(s=0);
     if ((m-A*a)%g==0,s=2);
     if ((m+A*a)%g==0,s--);
/* if none: 0; if only +: 2; if only -: -1; if both: 1 */
     if (s,
       my(mk=m^(k-1));             
       if (s>0,V[(((D*m-a)/g)*(n/m)*Cgi)%Ng+1]+=mk);
       if (s%2,V[(((D*m+a)/g)*(n/m)*Cgi)%Ng+1]+=(-1)^k*mk)
     )
   );
   return(V);
}

/* polk contains -g^{k-1}B_k(X/g)/k */

sa0ga(gavec,a,polk)=
{
   my(N,k,A,D,g,Ng,Cgi,V);
   [N,k,A,D,g,Ng,Cgi]=gavec;
   V=vector(N/g);
   V[1]=subst(polk,x,(a*A)%g);
   if (k>1,return(V));
   if (a%N==0,
     V[1]-=1/2; return(V),
     if (a%g,
       return(V),
       V[1]-=1/2;         
       for (m=1,Ng-1,
         my(ind=(m*(a/g)*Cgi)%Ng+1);
         V[ind]+=1/2-m/Ng
       );
       return(V)
     )
   );
   return (V); /* not reached */
}

       
FKga(N,k,a,ga,lim)=
{
   my(A=ga[1,1],C=ga[2,1],D=ga[2,2],g=gcd(C,N),Ng=N/g);
   my(Cgi=lift(1/Mod(C/g,Ng)));
   my(polk=-g^(k-1)/k*subst(bernpol(k),x,x/g));
   my(gavec=[N,k,A,D,g,Ng,Cgi],W=vector(lim+1));
   W[1]=sa0ga(gavec,a,polk);
   for (n=1,lim,W[n+1]=sanga(gavec,a,n));
   return (W);
}

