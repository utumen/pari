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

\\ Tangent space

print("Creating TJ");
B=vector(rJ,k,piclc(J2,BG[,k],G));
TJ=pictginit(J2,B);
