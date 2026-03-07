install("JacEmbed","GG");
install("ZqT_embed","GG");
install("PicRetract","GGGGDGD0,L,");
install("ZqT_retract","GGL");
install("Zq_embed_init","GGGL");
install("Fq_mul","GGGG");
install("ZpXQ_inv","GGGL");
install("ZpXQ_div","GGGGGL");
install("ZpX_ZpXQ_liftroot","GGGGL");
install("ModPicPushDiv","GG");
\\install("ModPoincarePush4Pts_Retract_Z","GGGGGGG");
install("JgetW0","G");

install("gpModCrvParam","GGG","modcrvparam");
install("ModCrvParamInit","GG","modcrvparaminit");
install("ModCrvParam_def_param","lGGG");
install("ModCrvMPtEqVal","lGGG");

install("ModCrvPtEvalUpTo","GGL");
install("ModPoincarePush4M","GGGGGG");
install("ModPic_tDx","GGGGL");

setdebug("pic",1);

Version="_0220v2.out";
read(Str("jbtildedata_basept",Version));
read(Str("jbtildedata_T2ofb",Version));
read(Str("jbtildedata_T3ofb",Version));
read(Str("jbtildedata_T2ofu",Version));
read(Str("jbtildedata_T3ofu",Version));
read(Str("jbtildedata_T2diagonal",Version));
read(Str("jbtildedata_T3diagonal",Version));
read(Str("jbtildedata_udeformations",Version));

rJ=3;
e=7;
pe = p^e;

T=liftall(ffinit(p,12,'t));
emb=Zq_embed_init(T,genpoly,p,e);
zN=ZqT_retract(emb,mu,0);
Je=modpicinit(N,-2,p,[T,zN],e);
JeBig=JacEmbed(Je,emb)[1];

ModCrvDivEvalUpTo(J,D,n)=
{
  my(E=D,m);
  m = #D~;
  for(i=1,m,E[i,1]=ModCrvPtEvalUpTo(J,D[i,1],n));
  E;
}

Mb = ModCrvPtEvalUpTo(JeBig,b,4);
MT2b = ModCrvDivEvalUpTo(JeBig,T2ofb,4);
MT3b = ModCrvDivEvalUpTo(JeBig,T3ofb,4);

MT2diag = ModCrvDivEvalUpTo(JeBig,DiagonalT2,4);
MT3diag = ModCrvDivEvalUpTo(JeBig,DiagonalT3,4);

Mui = apply(u->ModCrvPtEvalUpTo(JeBig,u,4),u_deformations);
MT2ui = apply(u->ModCrvDivEvalUpTo(JeBig,u,4),T2ofu);
MT3ui = apply(u->ModCrvDivEvalUpTo(JeBig,u,4),T3ofu);


Mb = ZqT_retract(emb,Mb,1);
MT2b = ZqT_retract(emb,MT2b,1);
MT3b = ZqT_retract(emb,MT3b,1);

MT2diag = ZqT_retract(emb,MT2diag,1);
MT3diag = ZqT_retract(emb,MT3diag,1);

Mui = ZqT_retract(emb,Mui,1);
MT2ui = ZqT_retract(emb,MT2ui,1);
MT3ui = ZqT_retract(emb,MT3ui,1);


J = Je;
PJ = poincareinit(picsetprec(J,2));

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

GetMagicParam()=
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
		tu = ZpXQ_div(Mu[i],Mu[j],T,p^2,p,2);
		Mu2 = Mui[2][1];
		tu2 = ZpXQ_div(Mu2[i],Mu2[j],T,p^2,p,2);
		if(Mod(tu2-tu,p^(1+valuation(Mu2-Mu,p)))==0,print("Not param u");next);
		test = apply(s->IsMagicParam(Je,i,j,s[1],Mb[1],tb,Mu,tu),S);
		\\if(i==4&&j==3,breakpoint());
		if(test==0,return(t));
		print("Not magic: ",test);
	);
}

setrand(29);
tbBig = GetMagicParam();
tb = ZqT_retract(emb,tbBig,1);
tbBig2 = GetMagicParam();
tb2 = ZqT_retract(emb,tbBig2,1);
tbBig3 = GetMagicParam();
tb3 = ZqT_retract(emb,tbBig3,1);

jb_pick(V,s)=
{ \\ Pick random i: sgn(V[i])=s
	my(S);
	S = select(x->x*s>0,V,1);
	S[1 + random(#S)];
}

\\ h = T3-T2
jb_Di(MT2u,MT3u)=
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
  D = jb_Di(MT2u,MT3u);
  MP = D[,1]; nP = D[,2];
  L = List();
  while(nP!=0,
    j = jb_pick(nP,+1);
    print1("Picked Q1=",j);
    MQ1 = MP[j]; nP[j] -= 1;
    j = jb_pick(nP,-1);
    print(", Q2=",j);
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
	ZpXQ_div(ta,tb,T,p^2,p,2);
}

jb(PJ,Mu,MT2u,MT3u,t,const1)=
{
	my(a,b,T2c,T3c,T2diag,T2b,T2,T3diag,T3b,T3,term2,X);

	a = ModPic_tDx(J,t,MT2diag,Mb,2);
  b = ModPic_tDx(J,t,MT2b,Mb,2);
  T2c = jb2_combine(a,b);
  a = ModPic_tDx(J,t,MT3diag,Mb,2);
  b = ModPic_tDx(J,t,MT3b,Mb,2);
  T3c = jb2_combine(a,b);

	a = ModPic_tDx(J,t,MT2u,Mu,2);
	b = ModPic_tDx(J,t,MT2diag,Mu,2);
	T2diag = jb2_combine(a,b);
	a = ModPic_tDx(J,t,MT3u,Mu,2);
  b = ModPic_tDx(J,t,MT3diag,Mu,2);
  T3diag = jb2_combine(a,b);

	a = ModPic_tDx(J,t,MT2b,Mu,2);
  b = ModPic_tDx(J,t,MT2u,Mb,2);
  T2b = jb2_combine(a,b);
	a = ModPic_tDx(J,t,MT3b,Mu,2);
  b = ModPic_tDx(J,t,MT3u,Mb,2);
  T3b = jb2_combine(a,b);

	T2 = Fq_mul(T2diag,T2b,T,p^2);
	T2 = Fq_mul(T2,T2c,T,p^2);
	T3 = Fq_mul(T3diag,T3b,T,p^2);
	T3 = Fq_mul(T3,T3c,T,p^2);
	term2 = ZpXQ_div(T3,T2,T,p^2,p,2);

	print("T2c = ",T2c);
	print("T3c = ",T3c);
	print("T2diag = ",T2diag);
	print("T3diag = ",T3diag);
	print("T2b = ",T2b);
	print("T3b = ",T3b);

	X = jb_tens(PJ,Mu,MT2u,MT3u,t);
	X[3] = Fq_mul(X[3],term2,T,p^2);
	if(const1!=1,X[3] = Fq_mul(X[3],const1,T,p^2));
	X;
}

\\jb_const1(PJ,t)=ZpXQ_inv(poincarecompare(PJ,jb(PJ,Mb,MT2b,MT3b,t,1)),T,p,2);
jb_const1(PJ,t)=ZpXQ_inv(poincarecompare(PJ,jb_tens(PJ,Mb,MT2b,MT3b,t)),T,p,2);

/*jb_i(PJ,t,i)=
{
}*/

c1=jb_const1(PJ,tb);
c2=jb_const1(PJ,tb2);
c3=jb_const1(PJ,tb3);

X1=jb(PJ,Mui[1],MT2ui[1],MT3ui[1],tb,c1);
X2=jb(PJ,Mui[1],MT2ui[1],MT3ui[1],tb2,c2);
X3=jb(PJ,Mui[1],MT2ui[1],MT3ui[1],tb3,c3);
