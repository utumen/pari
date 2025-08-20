/* \r installquasi.gp */
global(RES);

DEBUG=0;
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
            if(DEBUG,print("choosing p = ", p));
            P = if(M, mfperiod([N,k],[p,ap],M), mfperiod([N,k],[p,ap]));
            [fper,Fper,r,h,n] = P;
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

test2(mf,f,M=0,fl=1)=
{
  my([N,k]=mfparams(mf),mf4=mfinit([N,k]));
  forprime(p=2,oo,
    if(N%p,
      my(ap=mfcoef(f,p),Tp=mfheckemat(mf4,p));
      if(#matker(Tp-ap)==1,
        if(DEBUG,print("choosing p = ", p));
        P = if(M, mfperiod([N,k],[p,ap],M,fl), mfperiod([N,k],[p,ap],,fl));
        return(P)
      )
    )
  );
}

test2dual(mf,f)=
{
  my([N,k]=mfparams(mf),mf4=mfinit([N,k]));
  forprime(p=2,oo,
    if(N%p,
      my(ap=mfcoef(f,p),Tp=mfheckemat(mf4,p));
      if(#matker(Tp-ap)==1,
        if(DEBUG,print("choosing p = ", p));
        my(hnnum=forms_without_residues(N, k));
        my([h,n,nums]=hnnum,[fbig,F]=filter(hnnum,[p,ap]));
        my(hn=mfpow(h,n),fnew=mfdiv(fbig,hn));
        if(!mfisequal(f,fnew),error("fnew is not equal to f"));
        return([F,hn]);
      )
    )
  );
}

test3(mf,f,M=0,fl=1)=
{
  my([N,k]=mfparams(mf),mf4=mfinit([N,k]));
  forprime(p=2,oo,
    if(N%p,
      my(ap=mfcoef(f,p),Tp=mfheckemat(mf4,p));
      if(#matker(Tp-ap)==1,
        if(DEBUG,print("choosing p = ", p));
        P = if(M, mfperiodstar(f,[p,ap],M,fl), mfperiodstar(f,[p,ap],,fl));
        return(P)
      )
    )
  );
}


test3dual(mf,f)=
{
  my([N,k]=mfparams(mf),mf4=mfinit([N,k]));
  forprime(p=2,oo,
    if(N%p,
      my(ap=mfcoef(f,p),Tp=mfheckemat(mf4,p));
      if(#matker(Tp-ap)==1,
        if(DEBUG,print("choosing p = ", p));
        my(hnnum=forms_without_residuesstar(f));
        my([h,n,nums]=hnnum,[fbig,F]=filter(hnnum,[p,ap]));
        my(hn=mfpow(h,n),fnew=mfdiv(fbig,hn));
        if(!mfisequal(f,fnew),error("fnew is not equal to f"));
        return([F,hn]);
      )
    )
  );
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
  my(B=getlocalbitprec());
  if(Pm%Qm,error("Pm and Qm differ"));
  ct=simplify(Pm/Qm);em/=ct;
  if(Pp%Qp,error("Pp and Qp differ"));
  ct=simplify(Pp/Qp);ep/=ct;
  d=(op*em-om*ep)/(2*Pi*I)^(k-1);r=bestappr(d,2^(B\2));
  [Pm,Pp,om,op,em,ep,r];
}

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


hecke(fser,k,m,lim)=
{
  my(v=variable(fser),l=-valuation(fser,v));
  my(limm=lim\m);
  sum(i=-l*m,limm,sumdiv(gcd(i,m),r,r^(k-1)*polcoef(fser,i*m/r^2,v)*q^i),O(q^(limm+1)));
}

  
/*
 
Dual of Delta:
 
598428*D^2+1992*D*E6^2+E6^4 / D (remove D^2 if desired)
142236*D^2-1464*D*E4^3+E4^6 / D

 E4^3*(j-1464)
 
 */
