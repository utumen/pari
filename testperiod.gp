/* \r installquasi.gp */
global(RES);

test(N,k,M=0,fl=0)=
{
  my(mf=mfinit([N,k],0),mf4=mfinit([N,k]));
  my(B=mfeigenbasis(mf),LF=mffields(mf));
  my(RES=[],res=[],pers=[],P,fper,Fper,r,h,n);
  for(i=1,#LF,
    if(poldegree(LF[i])==1,
      my(f=B[i]);
      forprime(p=2,oo,
        if(N%p,
          my(ap=mfcoef(f,p),Tp=mfheckemat(mf4,p));
          if(#matker(Tp-ap)==1,
            print("choosing p = ", p);
            P = if(M, mfperiod([N,k],[p,ap],M), mfperiod([N,k],[p,ap]));
            [fper,Fper,r,f,F,h,n] = P;
            RES = concat(RES, [P]); res = concat(res, r);
            pers = concat(pers,[[fper[4],Fper[4];fper[3],Fper[3]]]);
            break;
          )
        )
      )
    )
  );
  return(if(fl,RES,[pers,res]));
}          

gammarandom(N,k=0)=
{
  if(k==0,k=random(10)+1);
  my(c=k*N,a=0);
  while(gcd(a,c)!=1,a=random(c));
  [d,b]=gcdext(a,c);b=-b;
  [a,b;c,d];
}

normalizeper(fper)=
{
  my([Pm,Pp,om,op]=fper,ct);
  Pm=bestappr(Pm,10^8);ct=content(Pm);
  if(real(om)<0,ct=-ct);Pm/=ct;om*=ct;
  Pp=bestappr(Pp,10^8);ct=content(Pp);
  if(imag(op)<0,ct=-ct);Pp/=ct;op*=ct;
  return([Pm,Pp,om,op]);
}

normalizeres(P,k)=
{
  my(P1=normalizeper(P[1]),P2=normalizeper(P[2]));
  my([Pm,Pp,om,op]=P1,[Qm,Qp,em,ep]=P2,d,r);
  if(Pm%Qm,error("Pm and Qm differ"));
  ct=simplify(Pm/Qm);em/=ct;
  if(Pp%Qp,error("Pp and Qp differ"));
  ct=simplify(Pp/Qp);ep/=ct;
  d=(op*em-om*ep)/(2*Pi*I)^(k-1);r=bestappr(d,10^8);
  [Pm,Pp,om,op,em,ep,r];
}
