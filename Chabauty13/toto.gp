install("JacEmbed","GG");
install("ZqT_embed","GG");
install("PicRetract","GGGGDGD0,L,");
install("Zq_retract","GGL");
install("Zq_embed_init","GGGL");
install("ZpXQ_inv","GGGL");
install("ZpX_ZpXQ_liftroot","GGGGL");
install("ModPicPushMDiv","GG");
install("JgetW0","G");

setdebug("pic",1);

\\read("7ratpts");
read("MaximalOrderPoints.out");
\\PtsBig = apply(x->x[1],PtsBig);
read("T2ofPoints.out");
read("T3ofPoints.out");

rJ=3;
e=3;
pe = p^e;
T=liftall(ffinit(p,12,'t));
emb=Zq_embed_init(T,TBig,p,e);

zN=Zq_retract(emb,zNBig,0);
\\zN=ZpXQ_inv(zN,T,p,1);
\\zN=ZpX_ZpXQ_liftroot('x^N-1,zN,T,p,e);

Je=modpicinit(N,-2,p,[T,zN],e);
JeBig=JacEmbed(Je,emb)[1];
PJe=poincareinit(Je);
\\TJe=pictginit(Je);

nPts=#PtsBig;
\\MWeBig=vector(nPts-1,i,ModPicPushDiv(JeBig,[PtsBig[i],1;PtsBig[nPts],-1]));
\\MWe=apply(x->PicRetract(Je,JeBig,x,emb),MWeBig);
\\MWe=vector(nPts,i,if(i<nPts,PicRetract(Je,JeBig,MWeBig[i],emb),JgetW0(Je))); \\ Pi-P7
/*Davide's corrections */
MCorr23=matrix(nPts,nPts,i,j,1);
MCorr23[4,6]=MCorr23[6,4]=2;
MCorr23[1,5]=MCorr23[5,1]=2;
MCorr23[3,5]=MCorr23[5,3]=3;
/* Function including Davide's corrections */
Poincare4Z(a,b,c,d)=
{
	my(X,s);
	X = ModPoincarePush4Pts_Retract_Z(PJe,JeBig,emb,PtsBig[a],PtsBig[b],PtsBig[c],PtsBig[d]);
	s = MCorr23[a,d]*MCorr23[b,c]/(MCorr23[a,c]*MCorr23[b,d]);
	s = liftint(Mod(s,pe));
	X[3] *= s;
	X;
}

LG=[[1,7],[2,4],[5,6]];
\\Ge=apply(v->picsub(Je,MWe[v[1]],MWe[v[2]]),LGe);
GeBig=apply(x->ModPicPushDiv(JeBig,[PtsBig[x[1]],1;PtsBig[x[2]],-1]),LG);
Ge=apply(x->PicRetract(Je,JeBig,x,emb),GeBig);
/* Pi-P7:
[1 2 7 2 -4 -4 0]
[0 1 1 0  1  1 0]
[0 1 4 1 -2 -3 0] */
GPi = [1,2,7,2,-4,-4;0,1,1,0,1,1;0,1,4,1,-2,-3];
WPi = matrix(7,6);
for(i=1,6,WPi[i,i]=1;WPi[7,i]=-1);
/* Ker mod p = g2-55g1, g3+65g1 */
NJ = subst(piccharpoly(Je),'x,1);
BG = [NJ,0,0;-55,1,0;65,0,1]~;
BTJ=vector(rJ,j,piclc(Je,BG[,j],Ge));
TJe=pictginit(Je,BTJ);

\\Lift to P(Z)
GetAltG(m)=
{
	my(i,j,A,B,K,K1,K2,a,b,u,v);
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
PZG(i,j)=
{
	my(a,b,c,d,L,C);
	[a,b]=LG[i];
	if(j!=i,
		[c,d]=LG[j];
		return(Poincare4Z(a,b,c,d));
	);
	L = GetAltG(i)[1];
	if(a==nPts||b==nPts,
		while(1,
			d=1+random(nPts);
			if(d!=a&&d!=b,break)
		)
	,
	  d=nPts;
  );
	print("d=",d);
	C = select(c->c!=d&&L[c],[1..nPts-1]);
	poincarerlc(PJe,vecextract(L,C),apply(c->Poincare4Z(a,b,c,d),C));
}
PG = matrix(rJ,rJ,i,j,PZG(i,j));

poincareblc(PJ,M,u,v)=
{
	my(x);
	x = vector(#u,i,poincarellc(PJ,v,M[,i]));
	poincarerlc(PJ,u,x);
}

PB = matrix(rJ,rJ,i,j,poincareblc(PJe,PG,BG[,i],BG[,j]));

\\ Hecke

TPush(X,v)=
{
	my(Di,Dj,D,W);
	Di=X[v[1]]; Dj=X[v[2]];
	Dj[,2]*=-1;
	D=matconcat([Di,Dj]~);
	W=ModPicPushDiv(JeBig,D);
	PicRetract(Je,JeBig,W,emb);
}

\\Matrices of T2 and T3 
/*T2Ge=apply(v->TPush(T2Big,v),LG);
T2B=vector(rJ,j,piclc(Je,BG[,j],T2Ge));
MT2B=matconcat(apply(w->pictgrev(TJe,w),T2B));

T3Ge=apply(v->TPush(T3Big,v),LG);
T3B=vector(rJ,j,piclc(Je,BG[,j],T3Ge));
MT3B=matconcat(apply(w->pictgrev(TJe,w),T3B));
*/

\\Lift to P(Z)


\\Old stuff

/*
CWe=matconcat(apply(w->pictgrev(TJe,picmul(Je,w,NJ)),MWe));
CGe=matconcat(apply(w->pictgrev(TJe,picmul(Je,w,NJ)),Ge));
*/


/*
J1=picsetprec(Je,1);
J1Big=picsetprec(JeBig,1);
*/

\\[P,Q,R,S]=PtsBig;
/*BPts=[-1, 2, -1, -1, 3, 1; 1, 0, -2, 2, 1, 0; 1, -1, 1, -2, 0, 2; 0, 0, 0, -1, 0, -3; -1, 0, -1, 0, -2, 0; -1, -2, 1, 0, 0, 1; 1, 1, 2, 2, -2, -1];
BeBig=vector(n-1,i,ModPicPushDiv(JeBig,matconcat([PtsBig~,BPts[,i]])));*/


