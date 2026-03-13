
\\ Install functions

install("JacEmbed","GG");
install("ZqT_embed","GG");
install("PicRetract","GGGGDGD0,L,");
install("ZqT_retract","GGL");
install("Zq_embed_init","GGGL");
install("Fq_mul","GGGG");
install("ZpXQ_inv","GGGL");
install("ZpXQ_div","GGGGGL");
install("ZpX_ZpXQ_liftroot","GGGGL");
install("ModPicPushMDiv","GG");
install("JgetW0","G");

install("gpModCrvParam","GGG","modcrvparam");
install("ModCrvParamInit","GG","modcrvparaminit");
install("ModCrvParam_def_param","lGGG");
install("ModCrvMPtEqVal","lGGG");

install("ModCrvPtEvalUpTo","GGL");
install("ModPoincarePush4M","GGGGGDG");
install("ModPic_tDx","GGGGL");

setdebug("pic",1);

\\ Read data files

nDiscs=10;
\\read("MaximalOrderPoints.out");
Version="_0312.out";
read(Str("jbtildedata_pts",Version));
read(Str("jbtildedata_basept",Version));
read(Str("jbtildedata_T2ofb",Version));
read(Str("jbtildedata_T3ofb",Version));
read(Str("jbtildedata_T7ofb",Version));
read(Str("jbtildedata_T2diagonal",Version));
read(Str("jbtildedata_T3diagonal",Version));
read(Str("jbtildedata_T7diagonal",Version));

uAll=vector(nDiscs);
T2uAll=vector(nDiscs);
T3uAll=vector(nDiscs);
T7uAll=vector(nDiscs);
{
for(i=1,nDiscs,
	read(Str("jbtildedata_udeformations_disc",i,Version));
	uAll[i]=u_deformations;
	read(Str("jbtildedata_T2ofu_disc",i,Version));
	T2uAll[i]=T2ofu;
	read(Str("jbtildedata_T3ofu_disc",i,Version));
	T3uAll[i]=T3ofu;
	read(Str("jbtildedata_T7ofu_disc",i,Version));
	T7uAll[i]=T7ofu;
);
}

\\ Construct embedding and Jacobians

rJ=3;
e=7;
pe = p^e;

T=liftall(ffinit(p,12,'t));
emb=Zq_embed_init(T,genpoly,p,e);
zN=ZqT_retract(emb,mu,0);
Je=modpicinit(N,-2,p,[T,zN],e);
JeBig=JacEmbed(Je,emb)[1];

\\ Construct Poincaré

J2 = picsetprec(Je,2);
PJ = poincareinit(J2);

\\ Convert data

ModCrvDivEvalUpTo(J,D,n)=
{
  my(E=D,m);
  m = #D~;
  for(i=1,m,E[i,1]=ModCrvPtEvalUpTo(J,D[i,1],n));
  E;
}

MHeeg = ZqT_retract(emb,apply(P->ModCrvPtEvalUpTo(JeBig,P,4),generators),1);

Mb = ZqT_retract(emb,ModCrvPtEvalUpTo(JeBig,b,4),1);
MT2b = ZqT_retract(emb,ModCrvDivEvalUpTo(JeBig,T2ofb,4),1);
MT3b = ZqT_retract(emb,ModCrvDivEvalUpTo(JeBig,T3ofb,4),1);

MT2diag = ZqT_retract(emb,ModCrvDivEvalUpTo(JeBig,DiagonalT2,4),1);
MT3diag = ZqT_retract(emb,ModCrvDivEvalUpTo(JeBig,DiagonalT3,4),1);

MuAll = ZqT_retract(emb,vector(nDiscs,i,apply(u->ModCrvPtEvalUpTo(JeBig,u,4),uAll[i])),1);
MT2uAll = ZqT_retract(emb,vector(nDiscs,i,apply(u->ModCrvDivEvalUpTo(JeBig,u,4),T2uAll[i])),1);
MT3uAll = ZqT_retract(emb,vector(nDiscs,i,apply(u->ModCrvDivEvalUpTo(JeBig,u,4),T3uAll[i])),1);

DiscVals=vector(nDiscs,i,ModCrvMPtEqVal(Je,MuAll[i][1][1],MuAll[i][2][1]));

\\ Intersection/Z

nPts=#generators;
deg1root(f)=-polcoef(f,0)/polcoef(f,1);
jPts = apply(P->deg1root(P[1]),generators);
MCorrZ=matrix(nPts,nPts,i,j,1);
MCorrZ[4,6]=MCorrZ[6,4]=2;
MCorrZ[1,5]=MCorrZ[5,1]=2;
MCorrZ[3,5]=MCorrZ[5,3]=3;
for(i=1,nPts,for(j=1,nPts,if(i==j,next);MCorrZ[i,j]*=N^valuation(jPts[i]-jPts[j],N)));

Poincare4Z(a,b,c,d)=
{
  my(X,s);
  X = ModPoincarePush4M(PJ,MHeeg[a],MHeeg[b],MHeeg[c],MHeeg[d]);
  s = MCorrZ[a,d]*MCorrZ[b,c]/(MCorrZ[a,c]*MCorrZ[b,d]);
  s = liftint(Mod(s,pe));
  X[3] *= s;
  X;
}

Parmatrix(m,n,f)=
{
	my(V);
	V = parvector(m*n,k,f((k-1)\n+1,(k-1)%n+1));
	matrix(m,n,i,j,V[n*(i-1)+(j-1)+1]);
}

\\ MW generators

LG=[[1,7],[2,4],[5,6]];
/* Pi-P7:
[1 2 7 2 -4 -4 0]
[0 1 1 0  1  1 0]
[0 1 4 1 -2 -3 0] */
GPi = [1,2,7,2,-4,-4;0,1,1,0,1,1;0,1,4,1,-2,-3];
WPi = matrix(7,6);
for(i=1,6,WPi[i,i]=1;WPi[7,i]=-1);
\\TODO DEBUG
G=vector(rJ,k,ModPicPushMDiv(J2,[MHeeg[LG[k][1]],1;MHeeg[LG[k][2]],-1]));

/* Ker mod p = g2-55g1, g3+65g1 */
NJ = subst(piccharpoly(Je),'x,1);
BG = [NJ,0,0;-55,1,0;65,0,1]~;

GetAltG(m)=
{
  my(i,j,A,B,K,K1,K2,a,b,u,v,g);
  [i,j] = LG[m];
  A = matconcat([GPi,WPi[i,],WPi[j,]]~);
  B = vector(rJ+2,k,0)~;
  B[m] = -1;
  A = matconcat([A,B]);
  K = matkerint(A);
  [a,b] = K[nPts,];
  [u,v,g] = gcdext(a,b);
  u/=g;v/=g; /* au+bv=1 */
  [K1,K2] = Vec(K[1..nPts-1,]);
  [u*K1+v*K2,b*K1-a*K2];
}
PZG(i,j,test)=
{
  my(a,b,c,d,L,C);
  [a,b]=LG[i];
  if(j!=i,
    [c,d]=LG[j];
    return(Poincare4Z(a,b,c,d));
  );
  L = GetAltG(i);
	L = L[1] + test*L[2];
  if(a==nPts||b==nPts,
    while(1,
      d=1+random(nPts);
      if(d!=a&&d!=b,break)
    )
  ,
    d=nPts;
  );
  print("PZG: d=",d);
  C = select(c->c!=d&&L[c],[1..nPts-1]);
  poincarerlc(PJ,vecextract(L,C),apply(c->Poincare4Z(a,b,c,d),C));
}
export(nPts,LG,GPi,WPi,MHeeg,MCorrZ,T,pe,p,e,rJ,PJ);
export(GetAltG);
export(PZG);
export(Poincare4Z);
print("Computing PG/Z");
PG = Parmatrix(rJ,rJ,(i,j)->PZG(i,j,0));

poincareblc(PJ,M,u,v)=
{
  my(x);
  x = parvector(#u,i,poincarerlc(PJ,v,M[i,]));
  poincarellc(PJ,u,x);
}
export(poincareblc);
export(PG,BG);

\\print("Computing PB/Z");
\\PB = matrix(rJ,rJ,i,j,poincarerpow(PJ,poincareblc(PJ,(p-1)*PG,BG[,i],BG[,j]),p-1));
\\PB = Parmatrix(rJ,rJ,(i,j)->poincarerpow(PJ,poincareblc(PJ,PG,BG[,i],BG[,j]),p-1));
\\PB = Parmatrix(rJ,rJ,(i,j)->poincareblc(PJ,PG,(p-1)*BG[,i],(p-1)*BG[,j]));

print("Creating TJ");
B=vector(rJ,k,piclc(J2,BG[,k],G));
TJ=pictginit(J2,B);

J1=picsetprec(J2,1);
g0 = G[1];
P13=pictorspairinginit(J1,13);
Ph=picmul(J1,G[1],29);
Ph2=picmul(J1,G[1],13);
{while(1,
	WP = picrand(J1);
	ph = pictorspairing(J1,P13,Ph,WP);
	if(ph,break);
);}

Jlog(X)=
{
	my(m,W);
	m = centerlift(pictorspairing(J1,P13,picmul(J1,X,29),WP));
	m = centerlift(m/ph);
	W = picmul(J1,g0,m);
	for(n=0,28,
		if(piceq(J1,X,W),return(centerlift(Mod(m+13*n,NJ))));
		W = picadd(J1,W,Ph2);
	);
	error("dlog failed in J1");
}

Jlog1(X)=
{
  my(W=g0);
  if(piciszero(J1,X),return(0));
  for(n=1,NJ,
    if(piceq(J1,X,W),return(n));
    W = picadd(J1,W,g0);
  );
  error("dlog failed in J1");
}

p1trick(u)=(p-1)*centerlift(Mod(u,p*NJ)/(p-1));

PJcoord(PJ,X,m,n)=
{
	my(Wu,Wv,u,v,Y);
	/*m = Jlog(X[1]);
	n = Jlog(X[2]);
	[m,n] = apply(x->centerlift(Mod(x,NJ)),[m,n]);*/
	Wu = picsub(J2,X[1],picmul(J2,g0,m));
	Wv = picsub(J2,X[2],picmul(J2,g0,n));
	u = pictgrev(TJ,Wu);
	v = pictgrev(TJ,Wv);
	\\u*=(1-p); v*=(1-p);
	u = BG*u; u[1] += m;
	v = BG*v; v[1] += n;
	\\u = p1trick(u); v = p1trick(v);
	print("u=",u);
	print("v=",v);
	if(piceq(J2,X[1],piclc(J2,u,G))==0,error("Wrong u"));
	if(piceq(J2,X[2],piclc(J2,v,G))==0,error("Wrong v"));
	Y = poincareblc(PJ,PG,u,v);
	poincarecompare(PJ,Y,X);
}

\\ Magic param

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

\\tbBig = GetMagicParam();
\\tb = ZqT_retract(emb,tbBig,1);
/*tbBig2 = GetMagicParam();
tb2 = ZqT_retract(emb,tbBig2,1);
tbBig3 = GetMagicParam();
tb3 = ZqT_retract(emb,tbBig3,1);*/
Magict = vector(nDiscs,i,GetMagicParam(MuAll[i],MT2uAll[i],MT3uAll[i],2));
Magict = ZqT_retract(emb,Magict,1);

\\ Code for jb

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

	a = ModPic_tDx(Je,t,MT2diag,Mb,2);
  b = ModPic_tDx(Je,t,MT2b,Mb,2);
  T2c = jb2_combine(a,b);
  a = ModPic_tDx(Je,t,MT3diag,Mb,2);
  b = ModPic_tDx(Je,t,MT3b,Mb,2);
  T3c = jb2_combine(a,b);

	a = ModPic_tDx(Je,t,MT2u,Mu,2);
	b = ModPic_tDx(Je,t,MT2diag,Mu,2);
	T2diag = jb2_combine(a,b);
	a = ModPic_tDx(Je,t,MT3u,Mu,2);
  b = ModPic_tDx(Je,t,MT3diag,Mu,2);
  T3diag = jb2_combine(a,b);

	a = ModPic_tDx(Je,t,MT2b,Mu,2);
  b = ModPic_tDx(Je,t,MT2u,Mb,2);
  T2b = jb2_combine(a,b);
	a = ModPic_tDx(Je,t,MT3b,Mu,2);
  b = ModPic_tDx(Je,t,MT3u,Mb,2);
  T3b = jb2_combine(a,b);

	T2 = Fq_mul(T2diag,T2b,T,p^2);
	T2 = Fq_mul(T2,T2c,T,p^2);
	T3 = Fq_mul(T3diag,T3b,T,p^2);
	T3 = Fq_mul(T3,T3c,T,p^2);
	term2 = ZpXQ_div(T3,T2,T,p^2,p,2);

	/*print("T2c = ",T2c);
	print("T3c = ",T3c);
	print("T2diag = ",T2diag);
	print("T3diag = ",T3diag);
	print("T2b = ",T2b);
	print("T3b = ",T3b);*/

	X = jb_tens(PJ,Mu,MT2u,MT3u,t);
	X[3] = Fq_mul(X[3],term2,T,p^2);
	if(const1!=1,X[3] = Fq_mul(X[3],const1,T,p^2));
	X;
}

\\jb_const1(PJ,t)=ZpXQ_inv(poincarecompare(PJ,jb(PJ,Mb,MT2b,MT3b,t,1)),T,p,2);
jb_const1(PJ,t)=ZpXQ_inv(poincarecompare(PJ,jb_tens(PJ,Mb,MT2b,MT3b,t)),T,p,2);

jb_i(i)=jb(PJ,Mui[i],MT2ui[i],MT3ui[i],tb,1);

\\ TODO c = 1 ?
\\c1=jb_const1(PJ,tb);
\\c2=jb_const1(PJ,tb2);
\\c3=jb_const1(PJ,tb3);

\\X1=jb(PJ,Mui[1],MT2ui[1],MT3ui[1],tb,1); \\ c1
\\X2=jb(PJ,Mui[1],MT2ui[1],MT3ui[1],tb2,c2);
\\X3=jb(PJ,Mui[1],MT2ui[1],MT3ui[1],tb3,c3);

/*X=vector(6,i,jb_i(i));
mX=Jlog(X[1][1]);
nX=Jlog(X[1][2]);
S=apply(x->PJcoord(PJ,x,mX,nX),X);*/
