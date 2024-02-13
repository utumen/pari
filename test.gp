install("PicSpaceDisjoint","iGGUGU");
install("Picm0n0","GU");
install("PoincareEq","GGGGGGGG");
install("PoincareLAdd","GGGGGGG");
install("PicRand1","GD&");
install("JgetV","GU");
install("DivMul","GGGG"); \\ f,V,T,pe
install("RandVec_1","GG"); \\ A,pe
install("RandVec_padic","GGGG"); \\ A,T,p,pe
install("PicEq_fn","GGG");

N=22;
p=7;
a=10;
J=modpicinit(N,1,p,a);
g=J[2];
d0=J[3];
T=J[5];

WD1=PicRand1(J);
WD2=PicRand1(J);
WD3=PicRand1(J);
WE=PicRand1(J);
/*W3=picadd(J,W1,W2);
W4=picsub(J,W1,W2);
PicSpaceDisjoint(J,W3,2,W4,2)*/
V1 = JgetV(J,1);

Test0()=
{
	my(m0,n0,M,N);
	m0=RandVec_1(V1,p);
	n0=RandVec_1(V1,p);
	M=DivMul(m0,V1,T,p);
	N=DivMul(n0,V1,T,p);
	PicSpaceDisjoint(J,M,2,N,2);
}

MN0=[m0,n0,M0,N0]=Picm0n0(J,1);

one=variable(T)/variable(T);

TestLEq()=
{
	my(WDa,ta,WDb,tb);
	[WDa,ta] = PoincareLAdd(J,MN0,WD1,WD2,WE,one,one);
	[WDb,tb] = PoincareLAdd(J,MN0,WD1,WD2,WE,one,one);
	PoincareEq(J,MN0,WDa,WE,ta,WDb,WE,tb);
}

TestLAbelian()=
{
  my(WDa,ta,WDb,tb);
  [WDa,ta] = PoincareLAdd(J,MN0,WD1,WD2,WE,one,one);
  [WDb,tb] = PoincareLAdd(J,MN0,WD2,WD1,WE,one,one);
  PoincareEq(J,MN0,WDa,WE,ta,WDb,WE,tb);
}

TestLAssoc()=
{
	my(WD12,t12,WDa,ta,WD23,t23,WDb,tb);
	[WD12,t12] = PoincareLAdd(J,MN0,WD1,WD2,WE,one,one);
	[WDa,ta] = PoincareLAdd(J,MN0,WD12,WD3,WE,t12,one);
	[WD23,t23] = PoincareLAdd(J,MN0,WD2,WD3,WE,one,one);
	[WDb,tb] = PoincareLAdd(J,MN0,WD1,WD23,WE,one,t23);
  PoincareEq(J,MN0,WDa,WE,ta,WDb,WE,tb);
}


