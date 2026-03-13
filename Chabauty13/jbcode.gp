jb_pick(V,s)=
{ \\ Pick random i: sgn(V[i])=s
  my(S);
  S = select(x->x*s>0,V,1);
  S[1 + random(#S)];
}

\\ h = T3-T2
jb_Du(MT2u,MT3u)=
{
  my(D,A);
  D=MT3u;

  A=MT2u;
  A[,2] *= -1;
  D = matconcat([D,A]~);

  A=MT3b;
  D = matconcat([D,A]~);

  A=MT2b;
  A[,2] *= -1;
  D = matconcat([D,A]~);

  A=MT3diag;
  A[,2] *= -1;
  D = matconcat([D,A]~);

  A=MT2diag;
  D = matconcat([D,A]~);

  D;
}

Push4aux(X)=ModPoincarePush4M(X[1],X[2],X[3],X[4],X[5],X[6]);

jb_tens(PJ,Mu,MT2u,MT3u,t)=
{
  my(D,MP,nP,j,MQ1,MQ2,L,M);
  D = jb_Du(MT2u,MT3u);
  MP = D[,1]; nP = D[,2];
  L = List();
  while(nP!=0,
    j = jb_pick(nP,+1);
    \\print1("Picked Q1=",j);
    MQ1 = MP[j]; nP[j] -= 1;
    j = jb_pick(nP,-1);
    \\print(", Q2=",j);
    MQ2 = MP[j]; nP[j] += 1;
    listput(L,[PJ,Mu,Mb,MQ1,MQ2,t]);
  );
  print("Parallel push");
  M = parapply(Push4aux,Vec(L));
  print("Prod");
  poincarerprod(PJ,M);
}

jb2_combine(a,b)=
{
  my(ta,pa,va,tb,pb,vb);
  [ta,pa,va] = a;
  [tb,pb,vb] = b;
  if(va!=vb,error("Not p-adic unit in 2nd term of jbtilde"));
  ZpXQ_div(ta,tb,T,p^e2,p,e2);
}

jb_(PJ,Mu,MT2u,MT3u,t,const1)=
{
  my(a,b,T2c,T3c,T2diag,T2b,T2,T3diag,T3b,T3,term2,X);

  a = ModPic_tDx(Je,t,MT2diag,Mb,e2);
  b = ModPic_tDx(Je,t,MT2b,Mb,e2);
  T2c = jb2_combine(a,b);
  a = ModPic_tDx(Je,t,MT3diag,Mb,e2);
  b = ModPic_tDx(Je,t,MT3b,Mb,e2);
  T3c = jb2_combine(a,b);

  a = ModPic_tDx(Je,t,MT2u,Mu,e2);
  b = ModPic_tDx(Je,t,MT2diag,Mu,e2);
  T2diag = jb2_combine(a,b);
  a = ModPic_tDx(Je,t,MT3u,Mu,e2);
  b = ModPic_tDx(Je,t,MT3diag,Mu,e2);
  T3diag = jb2_combine(a,b);

  a = ModPic_tDx(Je,t,MT2b,Mu,e2);
  b = ModPic_tDx(Je,t,MT2u,Mb,e2);
  T2b = jb2_combine(a,b);
  a = ModPic_tDx(Je,t,MT3b,Mu,e2);
  b = ModPic_tDx(Je,t,MT3u,Mb,e2);
  T3b = jb2_combine(a,b);

  T2 = Fq_mul(T2diag,T2b,T,p^e2);
  T2 = Fq_mul(T2,T2c,T,p^e2);
  T3 = Fq_mul(T3diag,T3b,T,p^e2);
  T3 = Fq_mul(T3,T3c,T,p^e2);
  term2 = ZpXQ_div(T3,T2,T,p^e2,p,e2);

  /*print("T2c = ",T2c);
  print("T3c = ",T3c);
  print("T2diag = ",T2diag);
  print("T3diag = ",T3diag);
  print("T2b = ",T2b);
  print("T3b = ",T3b);*/

  X = jb_tens(PJ,Mu,MT2u,MT3u,t);
  X[3] = Fq_mul(X[3],term2,T,p^e2);
  if(const1!=1,X[3] = Fq_mul(X[3],const1,T,p^e2));
  X;
}

\\jb_const1(PJ,t)=ZpXQ_inv(poincarecompare(PJ,jb(PJ,Mb,MT2b,MT3b,t,1)),T,p,2);
jb_const1(PJ,t)=ZpXQ_inv(poincarecompare(PJ,jb_tens(PJ,Mb,MT2b,MT3b,t)),T,p,e2);

jb(disc,def)=jb_(PJ,MuAll[disc][def],MT2uAll[disc][def],MT3uAll[disc][def],Magict[disc],1);

