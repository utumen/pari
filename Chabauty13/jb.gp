install("JacEmbed","GG");
install("ZqT_embed","GG");
install("PicRetract","GGGGDGD0,L,");
install("Zq_retract","GGL");
install("Zq_embed_init","GGGL");
install("ZpXQ_inv","GGGL");
install("ZpX_ZpXQ_liftroot","GGGGL");
install("ModPicPushDiv","GG");
install("ModPoincarePush4Pts_Retract_Z","GGGGGGG");
install("JgetW0","G");

install("gpModCrvParam","GGG","modcrvparam");
install("ModCrvParamInit","GG","modcrvparaminit");
install("ModCrvParam_def_param","lGGG");
install("ModCrvPtEqVal","lGGG");

setdebug("pic",1);

read("jbtildedata_basept_0206v2.out");
read("jbtildedata_T2ofb_0206v2.out");
read("jbtildedata_T3ofb_0206v2.out");
read("jbtildedata_T2ofu_0206v2.out");
read("jbtildedata_T3ofu_0206v2.out");
read("jbtildedata_T2diagonal_0206v2.out");
read("jbtildedata_T3diagonal_0206v2.out");
read("jbtildedata_udeformations_0206v2.out");

rJ=3;
e=3;
pe = p^e;

T=liftall(ffinit(p,12,'t));
emb=Zq_embed_init(T,genpoly,p,e);
zN=Zq_retract(emb,mu,0);
Je=modpicinit(N,-2,p,[T,zN],e);
JeBig=JacEmbed(Je,emb)[1];

J = JeBig;

install("ModPoincarePush4M","GGGGGG");
install("ModCrvPtEvalUpTo","GGL");

ModCrvDivEvalUpTo(J,D,n)=
{
	my(E=D,m);
	m = #D~;
	for(i=1,m,E[i,1]=ModCrvPtEvalUpTo(J,D[i,1],n));
	E;
}

PJ = poincareinit(J);
tb = modcrvparaminit(J,b); \\ TODO check magic

jb_pick(V,s)=
{ \\ Pick random i: sgn(V[i])=s
	my(S);
	S = select(x->x*s>0,V,1);
	S[1 + random(#S)];
}

/*jb_tens(PJ,n,b,t)=
{
	my(D,P,nP,i,Q1,Q2);
	D = jb_Di(n);
	P = D[,1]; nP = D[,2];
	L = List();
	while(nP!=0,
		i = jb_pick(nP,-1);
		print("Picked Q1=",i);
		Q1 = P[i]; nP[i] += 1;
		i = jb_pick(nP,+1);
    print("Picked Q2=",i);
    Q2 = P[i]; nP[i] -= 1;
		print("Push");
		listput(L,ModPoincarePush4M(PJ,Mui[n],Mb,Q1,Q2,t));
	);
	print("Prod");
	L = Vec(L);
	poincarerlc(PJ,vector(#L,i,1),L);
}*/

Mb = ModCrvPtEvalUpTo(J,b,4);
MT2b = ModCrvDivEvalUpTo(J,T2b,4);
MT3b = ModCrvDivEvalUpTo(J,T3b,4);

MT2diag = ModCrvDivEvalUpTo(J,T2diag,4);
MT3diag = ModCrvDivEvalUpTo(J,T3diag,4);

Mui = apply(u->ModCrvPtEvalUpTo(J,u,4),ui);
MT2ui = apply(u->ModCrvDivEvalUpTo(J,u,4),T2ui);
MT3ui = apply(u->ModCrvDivEvalUpTo(J,u,4),T3ui);

\\ h =T3-T2
jb_Di(i)=
{
	my(D,A);
	D=MT3ui[i];

	A=MT2ui[i];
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

install("PoincareRSum","GG");
Push4aux(X)=ModPoincarePush4M(X[1],X[2],X[3],X[4],X[5],X[6]);

jb_tens(PJ,i,t)=
{
  my(D,P,nP,j,Q1,Q2,L,M);
  D = jb_Di(i);
  P = D[,1]; nP = D[,2];
  L = List();
  while(nP!=0,
    j = jb_pick(nP,-1);
    print1("Picked Q1=",j);
    Q1 = P[j]; nP[j] += 1;
    j = jb_pick(nP,+1);
    print(", Q2=",j);
    Q2 = P[j]; nP[j] -= 1;
    listput(L,[PJ,Mui[i],Mb,Q1,Q2,t]);
  );
  print("Parallel push");
  L = Vec(L);
	M = parapply(Push4aux,L);
	print("Prod");
  PoincareRSum(PJ,M);
}

