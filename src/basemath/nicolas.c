#include "pari.h"
#include "paripriv.h"

/* Geometry in Z^2 with t_VECSMALLs */

static GEN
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

static long
sEqnLineEval(GEN L, GEN P)
{ /* Vecsmalls [a,b,c],[x,y] -> ax+by-c */
  return L[1]*P[1]+L[2]*P[2]-L[3];
}

static long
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
  return gc_upto(av,H);
}

GEN
RgXY_Support(GEN f)
{
  pari_sp av = avma;
  GEN V,S,fj;
  long x,y,dx,dy,n,i,j;
  V = variables_vecsmall(f); x = V[1]; y = V[2];
  dx = degpol(f); dy = poldegree(f,y);
  S = cgetg((dx+1)*(dy+1)+1,t_VEC);
  n = 1;
  for(j=0;j<=dx;j++)
  {
    fj = polcoef(f,j,x);
    dy = poldegree(fj,y);
    for(i=0;i<=dy;i++)
    {
      if(!gequal0(polcoef(fj,i,y)))
        gel(S,n++) = mkvecsmall2(i,j);
    }
  }
  setlg(S,n);
  return gc_GEN(av,S);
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
  return gc_GEN(av,P);
}

/* Newton on power series */

GEN
RgXYn_eval(GEN f, GEN a, long x, long y, ulong n)
{ /* f(x)(y) in R[x][y], a in R[y] -> f(a,y) mod y^n, using Horner */
  pari_sp av = avma;
  long d,i;
  GEN res,c;
  d = poldegree(f,x);
  if(d<0) return pol_0(y);
  res = polcoef(f,d,x);
  if(typ(res)!=t_POL || gvar(res)!=y) res = scalarpol(res,y);
  for(i=d-1;i>=0;i--)
  {
    res = RgXn_mul(res,a,n);
    c = polcoef(f,i,x);
    if(gequal0(c)) continue;
    if(typ(c)!=t_POL || gvar(c)!=y) c = scalarpol(c,y);
    res = RgX_add(res,c);
  }
  return gc_upto(av,res);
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
    dz = gvar(dz)==y ? RgXn_div(z,dz,l) : gdiv(z,dz);
    s = gsub(s,dz);
  }
  return gc_upto(av,s);
}

/* Polynomials */

long
RgX_totaldegree(GEN F)
{
  GEN Fi;
  long D,d,di,i;
  if(gequal0(F)) return -1;
  if(typ(F)!=t_POL) return 0;
  d = degree(F);
  D = -1;
  for(i=0;i<=d;i++)
  {
    Fi = gel(F,i+2);
    if(gequal0(Fi)) continue;
    di = i+RgX_totaldegree(Fi);
    if(di>D) D = di;
  }
  return D;
}

long
RgX_totaldegree_vars(GEN F, GEN vars)
{
  GEN Fi;
  long D,d,di,i,v,nv,j;
  if(gequal0(F)) return -1;
  if(typ(F)!=t_POL) return 0;
  nv = lg(vars);
  v = gvar(F);
  for(j=1;j<nv;j++)
  {
    if(v==vars[j]) break;
  }
  d = degree(F);
  D = -1;
  for(i=0;i<=d;i++)
  {
    Fi = gel(F,i+2);
    if(gequal0(Fi)) continue;
    di = (j==nv?0:i)+RgX_totaldegree_vars(Fi,vars);
    if(di>D) D = di;
  }
  return D;
}

GEN
RgX_homogenise(GEN f, GEN z, long D)
{
  pari_sp av = avma;
  GEN F;
  long d,i;
  if(gequal0(f)) return gcopy(gen_0);
  if(typ(f)!=t_POL)
  {
    if(D==-1) return gcopy(f);
    F = gmul(f,gpowgs(z,D));
    return gc_upto(av,F);
  }
  F = gcopy(f);
  d = degree(f);
  if(D==-1) D = RgX_totaldegree(F);
  for(i=0;i<=d;i++)
  {
    gel(F,i+2) = RgX_homogenise(gel(f,i+2),z,D-i);
  }
  return gc_GEN(av,F);
}

GEN
RgXY_RgX_div(GEN N, GEN D, long vx, long vy, ulong dy)
{
  pari_sp av = avma;
  GEN V,N1,D1,G,R,s;
  ulong dx,i,dG;
  V = variables_vecsmall(N);
  if(lg(V)<3 || gvar(D)!=vx || lg(V)<3 || V[1]!=vx || V[2]!=vy)
  {
    set_avma(av);
    return gdiv(N,D);
  }
  /* N(y)(x) = sum_i N_i(y)*x^i, i=0..dx */
  /* N1(y)(x) = N(x)(y) = sum_j N1_j(y)*x^j, j=0..dy */
  dx = degpol(N);
  N1 = RgXY_swap(N,dy,vy);
  dy = degpol(N1);
  D1 = gcopy(D);
  setvarn(D1,vy);
  V = cgetg(dy+3,t_VEC); /* Vector of the N1_j(y), j=0..dy */
  for(i=0;i<=dy;i++)
  {
    gel(V,i+1) = gel(N1,i+2);
  }
  gel(V,dy+2) = D1; /* Append D(y) */
  G = content0(V,NULL);
  for(i=0;i<=dy;i++)
  {
    gel(N1,i+2) = RgX_div(gel(N1,i+2),G);
  }
  dG = degpol(G);
  if(degpol(D1)==dG)
  {
    s = gdiv(gel(G,dG+2),gel(D1,dG+2));
    for(i=0;i<=dy;i++)
      gel(N1,i+2) = RgX_Rg_mul(gel(N1,i+2),s);
    N1 = RgXY_swap(N1,dx-dG,vy);
    return gc_GEN(av,N1);
  }
  D1 = RgX_div(D1,G);
  setvarn(D1,vx);
  R = cgetg(3,t_RFRAC);
  gel(R,1) = RgXY_swap(N1,dx-dG,vy);
  gel(R,2) = D1;
  return gc_GEN(av,R);
}

GEN
RgXYV_RgX_div(GEN N, GEN D, long vx, long vy, ulong dy)
{
  ulong n,i;
  GEN Q;
  n = lg(N);
  Q = cgetg(n,t_VEC);
  for(i=1;i<n;i++)
    gel(Q,i) = RgXY_RgX_div(gel(N,i),D,vx,vy,dy);
  return Q;
}
