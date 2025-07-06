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
    my(r=24/gcd(sigma(N),24),D=divisors(N),ld=#D);
    if(isprime(N)&&(N%8==7),r*=2);
    M=concat(Mat(D~),Mat(vectorv(ld,i,r)));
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

  
