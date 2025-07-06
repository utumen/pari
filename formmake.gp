toprint(F)=
{
  my(E=mfisetaquo(F),mf=mfinit(F),Nk=mfparams(F)[1..2]);
  [E,concat(Nk,mfcuspval(mf,F,oo))];
}

mkord(N)=toprint(formmaxordstarmake(N));
                  
mymake(N)=
{
  if(N<=10,return(mkord(N)));
  if(issquarefree(N),
    my(r=24/gcd(sigma(N),24),D=divisors(N),ld=#D,M);
    if(isprime(N)&&(N%8==7),r*=2);
    M=concat(Mat(D~),Mat(vectorv(ld,i,r)));
    if(!isplus(M,1),
      r*=2; M=concat(Mat(D~),Mat(vectorv(ld,i,r)));
      if(!isplus(M,1),error("cannot find r")));
    return([M,[N,ld*r/2,sigma(N)*r/24]]));
  if(isprime(N),
    if(N%6==1,
      return([[1,12;N,12],[N,12,(N+1)/2]]),
      return([[1,4;N,4],[N,4,(N+1)/6]])));
  if(N%4==2&&isprime(N/2),
    if((N/2)%4==1,
      return([[1,4;2,4;N/2,4;N,4],[N,8,(N+2)/4]]),
      return([[1,2;2,2;N/2,2;N,2],[N,4,(N+2)/8]])));
  if(N%8==4&&isprime(N/4),
    return([[1,4;2,-4;4,4;N/4,4;N/2,-4;N,4],[N,4,(N+4)/8]]));
  if(N%3==0&&isprime(N/3),
    if((N/3)%6==1,
      return([[1,6;3,6;N/3,6;N,6],[N,12,(N+3)/3]]),
      return([[1,2;3,2;N/3,2;N,2],[N,4,(N+3)/9]])));
  return(mkord(N));
}

/* test if eta quotient can be square rooted */

/* test if eta quotient is legal and in the +++ space */

isplus(etaq,fl=0)=
{
  my(mf,F,N,k,chi,van,co,W);
  F=mffrometaquo(etaq);if(!F,return(0));
  mf=mfinit(F);[N,k,chi]=mfparams(mf);van=mfcuspval(mf,F,oo);
  co=mfcoef(F,van+1);W=[];
  if(chi!=1||denominator(k)>1,return(0));
  fordiv(N,Q,
    if(gcd(Q,N/Q)==1&&omega(Q)==1,
      my(mfatk=mfatkininit(mf,Q),G=mfatkin(mfatk,F));
      if(mfcuspval(mf,G,oo)!=van,error("bug in testsq"));
      W=concat(W,mfcoef(G,van+1)/co)));
  if(fl==1,
    for(i=1,#W,if(W[i]!=1,return(0)));
    return(1));
  return(W);
}

testsq(etaq,fl=0)=
{
  my(lipr=etaq[,1],liex=etaq[,2],M);
  if(liex%2,return(1),M=concat(Mat(lipr),Mat(liex/2)));
  return(isplus(M,fl));
}

isinv(N)=
{
  my(D=divisors(N),ld=#D);
  for(i=1,ld,
    my(d=D[i]);
    for(j=1,ld,
      my(Q=D[j]);
      if(gcd(Q,N/Q)==1,
        my(dinv=d*Q/gcd(d,Q)^2);
        if(dinv*Q/gcd(dinv,Q)^2!=d,print([N,Q,d]);error("not inv"))
      )));
  return(1);
}

  
