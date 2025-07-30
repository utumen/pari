install(polredjoux,"GDGDGD4,L,p");
install(b_worker,GGGp);

test(p,Bfg=6,c=4,fl=1)=
{
  my(k=8);
  while(!isprime(k*p+1),k+=2);
  my(P=polsubcyclofast(k*p+1,p)[1]);
  my(Q=polredjoux(P,Bfg,c,fl));
  return([P,Q]);
}
