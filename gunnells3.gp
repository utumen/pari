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

sbngen(N,k,n,m1,m2)=
{
  my(g=gcd(N,m1),Ng=N/g,mg=m1/g,L=divisors(n),S=0,m,mk);
  for(i=1,#L,
    m=L[i]; mk=m^(k-1);
    if ((n/m-mg)%Ng==0 && (m-m2)%g==0,S+=mk);
    if ((n/m+mg)%Ng==0 && (m+m2)%g==0,S+=(-1)^k*mk)
  );
  S;
}

Q(k)=if(k==1,1/(x-1),x*(Q(k-1))');

/* F_k(\G_1(N);a) */

FK3(N,k,a,lim=100)=
{
 my(P,z,a0,V);
 if ((2*a)%N==0 && k%2==1,return(vector(lim+1)));
 a0=-N^(k-1)*subst(bernpol(k),x,frac(a/N))/k;
 if (k==1 && a%N==0,a0-=1/2);
 V=vectorv(lim+1); V[1]=a0;
 for (n=1,lim,V[n+1]=san(N,k,n,a));
 if (k==2 && a%N==0,
   V[1]+=1/12; for(n=1,lim,V[n+1]-=2*sigma(n))
 );V;
}

Ck(N,k,m1,m2)=
{
  my(g=gcd(m1,N),P,z,a0);
  if (m1%N,
    if (k!=1 || m2%g,
      return(0),
      return(1/2-frac(m1/N))
    ),
    P=Q(k); z=Mod('y,polcyclo(g,'y));
    a0=-(bernfrac(k)/k+simplify(lift(sum(m3=1,g-1,z^(-m2*m3)*subst(P,x,z^m3)))))/g;
    if (k==1 && m2%g==0,a0-=1/2);
  );
  return (a0);
}

/* F_k(\G_1(N);(m_1,m_2)) */

FK3gen(N,k,m1,m2,lim=100)=
{
 my(V);
 V=vectorv(lim+1); V[1]=Ck(N,k,m1,m2);
 for (n=1,lim,V[n+1]=sbngen(N,k,n,m1,m2));
 if (k==2 && m2%gcd(m1,N)==0,
   V[1]+=1/12; for(n=1,lim,V[n+1]-=2*sigma(n))
 );V;
}

myvecprod(V1,V2)=
{
 return (vectorv(#V1,n,sum(m=0,n-1,V1[m+1]*V2[n-m])));
}

gunspace(N,k,space)=
{
  my(M=Mat([]),V1,V2,g,limm2,dim,lim);
  dim=mfdim1(N,k,space); lim=dim+20;
  for (m1=0,N\2,
    g=gcd(m1,N);
    if ((2*m1)%N==0,limm2=g\2,limm2=g-1);
    for (m2=0,limm2,
      V1=FK3gen(N,k,m1,m2,lim);
      if (V1,M=concat(M,Mat(V1)))	      
    )
  );
  if(space==3,return ([matsize(M),mfdim1(N,k,3),matrank(M)]));
  M=vecextract(M,matindexrank(M)[2]);
  Vall=vector(k,l,vector(N\2+1,a,FK3(N,l,a-1,lim)));
  for (l=1,k\2,
    for (a1=0,N\2,
      V1=Vall[l][a1+1];
      if (V1,
        for (a2=0,N\2,
	  my(ra);
          V2=Vall[k-l][a2+1];
	  if (V2,M=concat(M,Mat(myvecprod(V1,V2))));
	  ra=matrank(M);
	  if (ra==dim,return([matsize(M),dim,ra]))
        )
      )
    )
  );
  [matsize(M),dim,matrank(M)];
}

mfdim1(N,k,space=4)=
{
 sum(j=1,N,if(gcd(j,N)==1,mfdim([N,k,Mod(j,N)],space),0));
}

do(N,space=4)=for(k=3,6,print1(gunspace(N,k,space)," "));

dos(N)=for(k=1,6,r1=mfdim1(N,k,3);M=gunspace(N,k,3,r1+20);print(k,": ",[matsize(M)[2],matrank(M)]));

/* M_k(\G_0(N)) */

gunspacega0(N,k)=
{
  my(M,limm2,dim,lim,ra,g,S,Vall);
  dim=mfdim([N,k]); lim=mfsturm([N,k])+1;
  M=mfcoefs(mfinit([N,k],3),lim);
  Vall=vector(k-1);
  for (l=1,k-1,
    my(s=(-1)^l,V=vector(N+1));
    for (a=0,N\2,V[a+1]=FK3(N,l,a,lim); V[N-a+1]=s*V[a+1]);
    Vall[l]=V;
  ); 
  for (l=1,k\2,
    fordiv(N,a1,
      g=gcd(a1,N/a1);
      for (a2=0,N\(2*a1),
        if (gcd(a2,g)>1,next());
        S=sum(A=1,N,if(gcd(A,N)>1,0,myvecprod(Vall[l][(A*a1)%N+1],Vall[k-l][(A*a2)%N+1])));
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
