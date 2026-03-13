IsMagicParam(J,i,j,Ms,Mb,tb,Mu,tu)=
{
  my(ts);
  if(Mod(Ms[j],p)==0,return(-1)); \\ Pole at s
  ts = ZpXQ_div(Ms[i],Ms[j],T,p^2,p,2);
  if(Mod(ts-tb,p)==0,
    if(ModCrvMPtEqVal(J,Ms,Mb)>0,print("Justified collision b"),return(1))
  );
  if(Mod(ts-tu,p)==0,
    if(ModCrvMPtEqVal(J,Ms,Mu)>0,print("Justified collision u"),return(1))
  );
  0;
}

GetMagicParam(Mui,MT2ui,MT3ui,val)=
{
  my(S,t,i,j,tb,Mu,tu,Mu2,tu2,test);
  S = concat([MT2diag[,1],MT3diag[,1],MT2b[,1],MT3b[,1],MT2ui[1][,1],MT3ui[1][,1]]); \\ Suspects
  while(1,
    print("Attempting magic");
    t = modcrvparaminit(JeBig,b);
    print([i,j] = t[1]);
    tb = ZpXQ_div(Mb[1][i],Mb[1][j],T,p^2,p,2);
    Mu = Mui[1][1];
    if(Mod(Mu[j],p)==0,print("Undef u");next);
    tu = ZpXQ_div(Mu[i],Mu[j],T,p^(val+1),p,val+1);
    Mu2 = Mui[2][1];
    tu2 = ZpXQ_div(Mu2[i],Mu2[j],T,p^(val+1),p,val+1);
    if(Mod(tu2-tu,p^(val+valuation(Mu2-Mu,p)))==0,print("Not param u");next);
    test = apply(s->IsMagicParam(J2,i,j,s[1],Mb[1],tb,Mu,tu),S);
    if(test==0,return(t));
    print("Not magic: ",test);
  );
}

ValDiscs=vector(nDiscs,i,ModCrvMPtEqVal(Je,MuAll[i][1][1],MuAll[i][2][1]));

Magict = vector(nDiscs,i,GetMagicParam(MuAll[i],MT2uAll[i],MT3uAll[i],ValDiscs[i]));
Magict = ZqT_retract(emb,Magict,1);

