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

GEN
RgXY_NewtonPolygon(GEN f)
{ /* Lower Newton poly of f(x,y), x hz, y vert */
  pari_sp av = avma;
  GEN V,c,P,D;
  long x,y,d,nV,nP,i,istart,iend;
  V = variables_vecsmall(f); x = V[1]; y = V[2];
  d = poldegree(f,y);
  V = cgetg(d+2,t_VEC); /* Vertices */
  nV = 0;
  for(i=0;i<=d;i++)
  {
    c = polcoef(f,i,y);
    if(gequal0(c)) continue;
    gel(V,++nV) = mkvecsmall2(i,gval(c,x));
  }
  P = cgetg(nV,t_VEC);
  nP = 1;
  istart = 1; iend = nV;
  while(istart<iend)
  {
    D = sEqnLineJoin(gel(V,istart),gel(V,iend),1);
    for(i=iend-1;i>istart;i--)
    {
      if(sEqnLineEval(D,gel(V,i))<0)
      {
        iend = i;
        D = sEqnLineJoin(gel(V,istart),gel(V,iend),1);
      }
    }
    gel(P,nP++) = D;
    istart = iend; iend = nV;
  }
  setlg(P,nP);
  return gerepilecopy(av,P);
}

/* Newton on power series */

GEN
RgXYn_eval(GEN f, GEN a, long x, long y, ulong n)
{ /* f(x)(y) in R[x][y], a in R[y] -> f(a,y) mod y^n, using Horner */
  pari_sp av = avma;
  long d,i;
  GEN res,c;
  d = degpol(f);
  if(d==-1) return pol_0(y);
  res = gel(f,d+2);
  if(typ(res) != t_POL) res = scalarpol(res,y);
  for(i=d+1;i>=2;i--)
  {
    res = RgXn_mul(res,a,n);
    c = gel(f,i);
    if(gequal0(c)) continue;
    if(typ(c) != t_POL) c = scalarpol(c,y);
    res = RgX_add(res,c);
  }
  return gerepileupto(av,res);
}

GEN
RgXYn_root0(GEN f, long x, long y, ulong n)
{ /* f(x,y) such that f(0,0)=0 and fx(0,0) invertible
     -> unique s(y) mod y^n such that f(s(y),y) = 0 mod y^n. */
  pari_sp av = avma;
  GEN df,s,z,dz;
  ulong mask,l;
  df = deriv(f,x);
  mask = quadratic_prec_mask(n);
  s = pol_0(y);
  for(l=1;mask>1;mask>>=1)
  {
    l<<=1; if(mask&1) l--;
    z = RgXYn_eval(f,s,x,y,l);
    dz = RgXYn_eval(df,s,x,y,l);
    s = RgX_sub(s,RgXn_div(z,dz,l));
  }
  return gerepileupto(av,s);
}
