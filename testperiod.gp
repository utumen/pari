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

test2(mf,f,M=0,fl=0)=
{
  my([N,k]=mfparams(mf),mf4=mfinit([N,k]));
  my(RES=[],res=[],pers=[],P,fper,Fper,r,h,n);
  forprime(p=2,oo,
    if(N%p,
      my(ap=mfcoef(f,p),Tp=mfheckemat(mf4,p));
      if(#matker(Tp-ap)==1,
        print("choosing p = ", p);
        P = if(M, mfperiod([N,k],[p,ap],M), mfperiod([N,k],[p,ap]));
        [fper,Fper,r,f,F,h,n] = P;
        pers = [fper[4],Fper[4];fper[3],Fper[3]];
      )
    )
  );
  return(if(fl,P,[pers,r]));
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

/*
matatkin(N,Q)=
{
  if(N%Q,error("Q does not divide N"));
  my(NQ=N/Q,z,x,d);
  [x,z,d]=gcdext(Q,NQ);
  if(d!=1,error("Q is not coprime to N/Q"));
  z=-z;[Q*x,1;N*z,Q]; }

mfatkineigen(mf,f,Q)=
{
  my([N,k]=mfparams(f),M=matatkin(N,Q));
  my(a=M[1,1],b=M[1,2],c=M[2,1],d=M[2,2],t=I/Pi);
  my(tg=(a*t+b)/(c*t+d));
  round(Q^(k/2)*(c*t+d)^(-k)*mfeval(mf,f,tg)/mfeval(mf,f,t));
}

mfatkineigens(mf,f)=
{
  my([N,k]=mfparams(f),fa=factor(N),lipr=fa[,1],liex=fa[,2]);
  my(lfa=#lipr);
  VQ=vector(lfa,i,lipr[i]^liex[i]);
  VAQ=vector(lfa,i,mfatkineigen(mf,f,VQ[i]));
  [VQ,VAQ]; }
*/

mfsmallspace(mf,f)=
{
  my([N,k,chi]=mfparams(f),[VQ,VAQ]=mfatkineigens(mf,f),lx=#VQ);
  forstep(k=2,12,2,
    my(mf4=mfinit([N,k,chi]),K=[],B=mfbasis(mf4));
    for(i=1,lx,
      my(Q=VQ[i],MQ=mfatkininit(mf4,Q)[2]);
      my(Ki=matker(MQ-VAQ[i]));
      if(i==1,K=Ki,K=matintersect(K,Ki));
    );
    my(lk=#K);
); }


  

  
