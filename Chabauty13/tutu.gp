install("JacEmbed","GG");
install("ZqT_embed","GG");
install("PicRetract","GGGGDGD0,L,");
install("Zq_retract","GGL");
install("Zq_embed_init","GGGL");
install("ZpXQ_inv","GGGL");
install("ZpX_ZpXQ_liftroot","GGGGL");
install("ModPicPushDiv","GG");
install("ModPoincarePush4Pts_Retract","GGGGGGG");

setdebug("pic",1);

\\read("7ratpts");
read("MaximalOrderPoints.out");
\\PtsBig = apply(x->x[1],PtsBig);
read("T2ofPoints.out");
read("T3ofPoints.out");
read("T2IntersectDiag.out");
read("T3IntersectDiag.out");

z = ffgen(Mod(TBig,p));
zN = subst(zNBig,'z,z);

CheckPt(X)=
{
	my(minj,a,b,P,Q,E,w);
	[minj,a,b,P,Q]=subst(Mod(X,p),'z,z);
	E=ellinit([a,b],z);
	if(!ellisoncurve(E,P),error("P is not on E"));
	if(!ellisoncurve(E,Q),error("Q is not on E"));
	if(ellmul(E,P,N)!=0,error("P is not torsion"));
	if(ellmul(E,Q,N)!=0,error("Q is not torsion"));
	w=ellweilpairing(E,Q,P,N); \\ Swap P,Q because of reverse normalisation of PARI va magma
	if(w!=zN,error("Wrong Weil"));
	print("All fine");
}

