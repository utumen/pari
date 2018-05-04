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
  my(M,limm2,dim,lim,ra,S,limA);
  dim=mfdim([N,k]); lim=mfsturm([N,k])+1;
  M=mfcoefs(mfinit([N,k],3),lim);
  limA=if(N<=2,1,N\2);
  for (l=1,k\2,
    my(Va1,Va2);        
    Va1=FK3all(N,l,lim);
    if(2*l==k,Va2=Va1,Va2=FK3all(N,k-l,lim));
    fordiv(N,a1,
      my(g=gcd(a1,N/a1));
      for (a2=0,N\(2*a1),
        if (gcd(a2,g)>1,next());
        S=sum(A=1,limA,if(gcd(A,N)>1,0,myvecprod(Va1[,(A*a1)%N+1],Va2[,(A*a2)%N+1])));
        M=concat(M,Mat(S));
        if (matsize(M)[2]>=dim,ra=matrank(M));
        if (ra==dim,return([matsize(M),dim,ra]))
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
