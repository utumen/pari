z;w;t;b;a;
i = Mod(a,a^2+1);
F=-256*x^56 + 6144*x^55 - 62464*x^54 + 333824*x^53 - 859648*x^52 - 120832*x^51 + 7252992*x^50 - 16046080*x^49 - 9891072*x^48 + 90136576*x^47 - 73076736*x^46 - 237805568*x^45 + 420485120*x^44 + 341843968*x^43 - 1165840384*x^42 - 192667648*x^41 + 2178936320*x^40 - 238563328*x^39 - 3063240704*x^38 + 639488000*x^37 + 3412593664*x^36 - 639488000*x^35 - 3063240704*x^34 + 238563328*x^33 + 2178936320*x^32 + 192667648*x^31 - 1165840384*x^30 - 341843968*x^29 + (-288*y^4 + 420485120)*x^28 + (3456*y^4 + 237805568)*x^27 + (-14400*y^4 - 73076736)*x^26 + (14976*y^4 - 90136576)*x^25 + (56160*y^4 - 9891072)*x^24 + (-142848*y^4 + 16046080)*x^23 + (-52992*y^4 + 7252992)*x^22 + (400896*y^4 + 120832)*x^21 + (-55872*y^4 - 859648)*x^20 + (-624384*y^4 - 333824)*x^19 + (134784*y^4 - 62464)*x^18 + (624384*y^4 - 6144)*x^17 + (-55872*y^4 - 256)*x^16 + (16*y^6 - 400896*y^4)*x^15 + (-96*y^6 - 52992*y^4)*x^14 + (-384*y^6 + 142848*y^4)*x^13 + (3232*y^6 + 56160*y^4)*x^12 + (-5424*y^6 - 14976*y^4)*x^11 + (960*y^6 - 14400*y^4)*x^10 - 3456*y^4*x^9 + (960*y^6 - 288*y^4)*x^8 + 5424*y^6*x^7 + 3232*y^6*x^6 + 384*y^6*x^5 - 96*y^6*x^4 - 16*y^6*x^3 + 27*y^8;
f = 4*x^3 + (8*y - 12*z)*x^2 + (-11*y^2 - 6*z*y + 12*z^2)*x + (3*y^3 + 6*z*y^2 - 4*z^3);
f = -x^2 + (y^2 + 3*y - 4)*x + (-y^3 - 2*y^2 + 6*y - 4);
F1=x^4+y^4+2*x^3+x*(x+y);
FE=(y^2-x^2)*(x-1)*(2*x-3)-4*(x^2+y^2-2*x)^2;
F2=y^3-x^7+2*x^3*y;
F3=y^9+3*x^2*y^6+3*x^4*y^3+x^6+y^2;
F4=x^5 - 6*x^3 + 6*x^2 + y*x + (y^5 - 3*y^2);
F5=y^2*x^7 - 4*y*x^5 + 4*x^3 - y;
install("gvar","lG")
vt=gvar(t);vb=gvar(b);va=gvar(a);
install("AlgFactor_Q","GG")
install("AlgFactor_nf","GGG")
install("AlgFactor_Fp","GGG")
install("AlgFactor_Fq","GGG")
install("PtIsOnCrv","iGG")
install("PtIsSing","iGG")
install("RgXY_NewtonPolygon","G")
install("Branches0","GLGGLI")
install("BranchExpand","GU")
install("BranchOrigin","G")
install("BranchesAbove","GGGLL")
install("Pt2Branch","GG");
install("Branch_PolarMat_diff","GGGLLLL")
install("CrvInit","GnnDG")
install("PtEq","iGGGL")
install("CrvRR","GG")
install("PointPrint","vGD1,L,")
install("BranchPrint","vGLD1,L,")
install("DivZerosPoles","G");
install("DivDeg","lGG")
install("DivPrint","vGGD1,L,")
install("CrvPrint","vGD1,L,")
install("BranchVal1","lGGG");
install("FnDeg","uGGD1,L,");
install("FnDiv","GGD1,L,");
install("FnDiv2","GGD1,L,");
install("dxDiv","GD1,L,");
install("DiffDiv","GGD1,L,DG");
install("CrvPtCount","GDG");
install("CrvZeta","GD0,L,");
install("CrvCan","GDG");
install("CrvEll","GG");
install("CrvIsHyperell","iG");
install("CrvHyperell","GDG");
install("Crv0Rat","GDGDG");
install("Crv0_conic","G");
install("Conic_FindRatPt","GGL");
install("CrvRed","GG");
install("CrvPic","GGGLGDG");
install("DivPushMakInit","GG");
install("DivPushMak","GGGG");

B0=BranchesAbove(F1,0,[0,0],vt,va);
B1=BranchesAbove(F1,-1,[0,0],vt,va);
Boo=BranchesAbove(F1,oo,[0,0],vt,va);
C=CrvInit(F1,t,a);
B=C[4][1][2][1];
D=[[-1,1],-2;2,7;1,-2;[-1,0],-1];
E=CrvInit(y^6-x^4*(x-1)^3,t,b);
A=ffgen(9,'a);
C1=CrvInit(Mod(F1,7),t,a);
\\print("a");CrvPrint(C1);
C2=CrvInit(y^2-x^3+x^2+A,t,b);
\\print("b");CrvPrint(C1);
C3=CrvInit(F3,t,b);
\\print("c");CrvPrint(C1);

K=nfinit(a^3+a+1);aa=Mod(a,K.pol);C=CrvInit(y^7-x^2*(x-aa)^3,t,b,K);
\\print("d");CrvPrint(C1);
C0=CrvInit(y^8-x^3*(x-1)^5,t,a);

A=ffgen([5,4],'a);


C=CrvInit(y^3-x^4-x^2,'t,'a);CrvPrint(C);
D0=Mat([1,6]);
J=CrvPic(C,11,2,1,D0);
PJ=DivPushMakInit(J,D0);
D=[1,1;[0,1,0],-1];


/* TODO bugs
[t, 0, y] BranchExpand
substpol(F3,x^2,x) -> g=6??
f=y*x^3 - x^2 - x + (y^3 + y^2) -> [1,0,0] NOT singular
 */
