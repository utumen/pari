test(N)=
{
  my(D=divisors(N),lD=#D,V=[],lV);
  for(i=1,lD,my(d=D[i]);if(gcd(d,N/d)==1,V=concat(V,d)));
  lV=#V;W=vector(lD,r,r);
  for(i=1,lD,
    my(d=D[i]);
    for(j=1,lV,
      my(Q=V[j],r2=d*Q/gcd(d,Q)^2,i2=vecsearch(D,r2));
      if(i2>i,W[i2]=W[i])
    )
  );
  W;
}

      
