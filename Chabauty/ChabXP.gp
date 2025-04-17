install("ModPicPushDiv","GG");
install("FpXQE_weilpairing","GGGGGG"); \\ P,Q,N,a4,T,p
install("FpXQE_mul","GGGGG"); \\ P,N,a4,T,p 

CheckPtX(P,N,zNpows,T,p)=
{
	my(minj,Q,a4,a6,x,y,t=variable(T),w);
	[minj,a4,a6,P,Q] = P;
	[x,y] = Mod(Mod(P,T),p); if(x^3+a4*x+a6-y^2,error("P not on E"));
	[x,y] = Mod(Mod(Q,T),p); if(x^3+a4*x+a6-y^2,error("P not on E"));
	a4 = a4*t/t;
	if(FpXQE_mul(P,N,a4,T,p)!=[0],error("P is not torsion"));
	if(FpXQE_mul(Q,N,a4,T,p)!=[0],error("Q is not torsion"));
	w = FpXQE_weilpairing(P,Q,N,a4,T,p);
	if(w!=zNpows[1],error("Wrong Weil:",select(z->z==w,zNpows,1)));
	1;
}

install("JgetT","G");
install("Jgetp","G");
install("Jgetpe","G");
install("Jgete","lG");
install("Jgetg","lG");
install("Jgetd0","lG");
install("JgetV","GU");
install("JgetKV","GU");
LoadJ(J=J)=
{
	g = Jgetg(J); d0 = Jgetd0(J);
	p=Jgetp(J);pe=Jgetpe(J);e=Jgete(J);T=JgetT(J);t=variable(T);
	[Gdata,zNpows,vw2,U0,uv4] = J[18];
	T;
}
\\ Zq mod p^e = Z[t]/(p^e,T(t))

install("EllWithTorsBasis","UGGGLGD0,L,"); \\ N, T, p^e, p, e, Badj
\\ Returns [a4,a6,j],P,Q,eN(P,Q),MFrob
install("EllMl1","GUGGUGGGL"); \\ a4, N, P, Q, m, T, p^e, p, e
\\ w.r.t. basis [m*P,Q] of E[N]
install("GetMl1","UGGGGLDGG"); \\ N, Pts, PtTags, T, p, e, zNpref_pows, Badj

\\install("M2_worker","mGGGGGG"); \\ vw, Ml1, TH, Mpts, T, p^e
\\ TH : transversal of Gamma in SL2/+-1
\\ Mpts[i] = elt of SL2(Z) whose bot row is Pts[i]
install("M2mat","GGGGGG"); \\ vw, Ml1, TH, MPts, T, p^e

install("Fp_elldivpol","GGLG"); \\ a4, a6, N, p
install("ZqE_LiftTorsPt","GGGGGGGL"); \\ a4, a6, P, D, T, p^e, p, e

GetNewPt(Badj=[])=
{
  my(N=#zNpows,E,a4,a6,j,P,Q,w,m);
  [E,P,Q,w] = EllWithTorsBasis(N,T,pe,p,e,Badj);
  [a4,a6,j] = E;
  print("j=",j);
  m = select(z->z==w,zNpows,1)[1];
  [j,a4,a6,P,Q,m];
}

DeformPQ(a4,a6,N,P,Q,T,pe,p,e)=
{
	my(D,P1,Q1);
	D = Fp_elldivpol(a4,a6,N,pe);
	P1 = ZqE_LiftTorsPt(a4,a6,P,D,T,pe,p,e);
	Q1 = ZqE_LiftTorsPt(a4,a6,Q,D,T,pe,p,e);
	[P1,Q1];
}

DeformPt(P,d=[p,0])=
{
	my(N=#zNpows,a4,a6,Q,m);
	[a4,a6,P,Q,m] = P;
	a4 += d[1]; a6 += d[2];
	[P,Q] = DeformPQ(a4,a6,N,P,Q,T,pe,p,e);
	[a4,a6,P,Q,m];
}

install("ZpXQ_div","GGGGGL");

GetLocalParam(P)=
{
	my(d,a,b,P1,MP,f,f1);
	MP = PtXEval1(P)[1,];
	d = #MP;
	while(1,
		a = 1+random(d);
		b = 1+random(d);
		if(a==b,next);
		P1 = [random(p),random(p)];
		if(P1==0,next);
		if(Mod(MP[b],p)==0,next);
		f = ZpXQ_div(MP[a],MP[b],T,pe,p,e);
		P1 = DeformPt(P,p*P1);
		MP1 = PtXEval1(P1)[1,];
		f1 = ZpXQ_div(MP1[a],MP1[b],T,pe,p,e);
		if(Mod(f1-f,p),error("Bug f"));
		if(Mod(f1-f,p^2),return([a,b,f]));
	);
}

ParamEval(f,P)=
{
	my([a,b,f0]=f,MP);
	MP = PtXEval1(P)[1,];
	ZpXQ_div(MP[a],MP[b],T,pe,p,e)-f0;
}

install("Fq_red","GGG");
install("FqM_mul","GGGG");
install("matkerpadic","GGGGL"); \\ M,T,pe,p,e

PtXEval1(P)=
{
	my(N=#zNpows,a4,a6,Q,m,Ml1,MP);
	[a4,a6,P,Q,m] = P;
	Ml1 = EllMl1(a4,N,P,Q,m,T,pe,p,e);
	MP = M2mat(vw2,Ml1,TH,[MPts[1]],T,pe);
	FqM_mul(MP,U0,T,pe);
}

M2V2(M)=matrix(#M~,#uv4,i,j,Fq_red(M[i,uv4[j][1]]*M[i,uv4[j][2]],T,pe));
PtXEval2(P)=M2V2(PtXEval1(P));

install("DivAdd0","GGUGGGUD0,U,"); \\ WA,WB,dim,T,pe,p,excess,maxattempts
install("DivSub","GGGUGGLGD2,U,"); \\ WA,WB,KV,dim,T,p,e,pe,nIGS

Push1Pt(P,Pad)=
{
	my(VP,WP);
	VP = PtXEval2(P);
	\\ TODO DBG
	\\VP = Mat(JgetV(J,2)[random(10)+1,]);
	VP = matkerpadic(VP,T,pe,p,e);
	VP = FqM_mul(JgetV(J,2),VP,T,pe);
	WP = DivAdd0(VP,Pad,3*d0+1-g,T,pe,p,0);
	WP = DivSub(JgetV(J,2),WP,JgetKV(J,2),d0+1-g,T,p,e,pe);
}

DiffPts(P,Q)=
{ \\ TODO make more efficient
	my(Pad,WP,WQ);
	Pad = JgetV(J,2)[1..d0-1,];
	Pad = matkerpadic(Pad,T,pe,p,e);
	Pad = FqM_mul(JgetV(J,2),Pad,T,pe);
	WP = Push1Pt(P,Pad);
	WQ = Push1Pt(Q,Pad);
	picsub(J,WP,WQ);
}
