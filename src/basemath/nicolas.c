#include "pari.h"
#include "paripriv.h"

/* Geometry in Z^2 with t_VECSMALLs */

GEN
sEqnLineJoin(GEN P, GEN Q, int s)
{
  /* P, Q Vecsmalls of size 2
     Finds ax+by=c through P and Q
     if s, set b >= 0;
     otherwise a,b have sign of -dx,dy. */
  long xP,xQ,yP,yQ,a,b,c,g;
  xP=P[1]; yP=P[2]; xQ=Q[1]; yQ=Q[2];
  a = yP-yQ;
  b = xQ-xP;
  c = xQ*yP-yQ*xP;
  g = cgcd(a,b);
  if(g==0)
		pari_err(e_MISC,"Non-distinct points");
  g = cgcd(g,c);
  a/=g; b/=g; c/=g;
  if(s && b<0) { a=-a; b=-b; c=-c; }
  return mkvecsmall3(a,b,c);
}

long
sEqnLineEval(GEN L, GEN P)
{ /* Vecsmalls [a,b,c],[x,y] -> ax+by-c */
  return L[1]*P[1]+L[2]*P[2]-L[3];
}

long
sCrossProd2(GEN A, GEN B, GEN C)
{
  return (B[1]-A[1])*(C[2]-A[2])-(B[2]-A[2])*(C[1]-A[1]);
}

GEN
ConvexHullEqn(GEN Pts)
{ /* Pts vec of VECSMALLs of size 2
		 -> vec of VECSMALLs [a,b,c]
		 representing line eqns ax+by=c.
		 Inside hull <=> ax+by>=c. */
  pari_sp av = avma;
  ulong n,i,nL,nU,h;
  GEN L,U,P,V,H;
  n = lg(Pts);
  Pts = vecsort0(Pts,NULL,0);
  L = cgetg(t_VEC,n);
  U = cgetg(t_VEC,n);
  nU = nL = 0;
  for(i=1;i<n;i++) /* Lower part of hull */
  {
    P = gel(Pts,i);
    for( ; nL>=2 && sCrossProd2(gel(L,nL-1),gel(L,nL),P)<=0 ; nL--) {}
    nL++;
    gel(L,nL) = P;
  }
  for(i=n-1;i;i--) /* Upper part of hull */
  {
    P = gel(Pts,i);
    for( ; nU>=2 && sCrossProd2(gel(U,nU-1),gel(U,nU),P)<=0; nU--) {}
    nU++;
    gel(U,nU) = P;
  }
  h = nL+nU;
  V = cgetg(h,t_VEC); /* Whole hull, as vertices */
  for(i=1;i<nL;i++) gel(V,i) = gel(L,i);
  for(i=1;i<=nU;i++) gel(V,i+nL-1) = gel(U,i);
  H = cgetg(h-1,t_VEC); /* Whole hull, as line equations */
  for(i=1;i<h-1;i++) gel(H,i) = sEqnLineJoin(gel(V,i),gel(V,i+1),0);
  return gerepileupto(av,H);
}

