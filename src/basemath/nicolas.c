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
  return gerepileupto(av,H);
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
  return gerepilecopy(av,S);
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
    return gerepileupto(av,F);
  }
  F = gcopy(f);
  d = degree(f);
  if(D==-1) D = RgX_totaldegree(F);
  for(i=0;i<=d;i++)
  {
    gel(F,i+2) = RgX_homogenise(gel(f,i+2),z,D-i);
  }
  return gerepilecopy(av,F);
}

GEN
RgXY_RgX_div(GEN N, GEN D, ulong dy)
{
  pari_sp av = avma;
  GEN V,N1,D1,G,R;
  ulong vx,vy,dx,i,dG;
  V = variables_vecsmall(N);
  if(lg(V)<3 || lg(variables_vecsmall(D))==1)
	{
		set_avma(av);
    return gdiv(N,D);
	}
  vx = V[1];
  vy = V[2];
  dx = degpol(N);
  N1 = RgXY_swap(N,dy,vy);
  dy = degpol(N1);
  D1 = gcopy(D);
  setvarn(D1,vy);
  V = cgetg(dy+3,t_VEC);
  for(i=0;i<=dy;i++)
  {
    gel(V,i+1) = gel(N1,i+2);
  }
  gel(V,dy+2) = D1;
  G = content0(V,NULL);
  for(i=0;i<=dy;i++)
  {
    gel(N1,i+2) = RgX_div(gel(N1,i+2),G);
  }
  dG = degpol(G);
  if(degpol(D1)==dG)
  {
    N1 = RgXY_swap(N1,dx-dG,vy);
    return gerepilecopy(av,N1);
  }
  D1 = RgX_div(D1,G);
  setvarn(D1,vx);
  R = cgetg(3,t_RFRAC);
  gel(R,1) = RgXY_swap(N1,dx-dG,vy);
  gel(R,2) = D1;
  return gerepilecopy(av,R);
}

GEN
ZX_inivals_interpol(GEN Y, long var)
{ /* Y=[f(0),f(1),...,f(n)] in Z^{n+1} -> f(x) in Z[x] of deg <= n. */
  pari_sp av = avma,av1;
  ulong n,i,j;
  GEN c,C,D,F;
  n = lg(Y);
  if(n==1) return pol_0(var);
  if(n==2) return scalarpol(gel(Y,1),var);
  Y = gcopy(Y);
  for(i=n-1;i>=2;i--)
  {
    /* Apply operator D : f(x) |-> f(x+1)-f(x). Store f(0) separately. */
    c = gel(Y,1);
    for(j=1;j<i;j++)
      gel(Y,j) = subii(gel(Y,j+1),gel(Y,j));
    gel(Y,i) = c;
    if(gc_needed(av,1))
      Y = gerepilecopy(av,Y);
  }
  /* Now Y contains the D^k(f)(0) for k from n down to 0 */
  /* Reconstruct f, using that D b_n = b_{n-1} where b_n(x) = binom(x,n) */
  av1 = avma;
  C = cgetg(2,t_VEC);
  gel(C,1) = gel(Y,1);
  for(i=2;i<n;i++)
  {
    D = cgetg(i+1,t_VEC);
    gel(D,i) = diviuexact(gel(C,i-1),n-i);
    for(j=i-1;j>1;j--)
      gel(D,j) = diviuexact(subii(gel(C,j-1),muliu(gel(C,j),n-1-i)),n-i);
    gel(D,1) = subii(gel(Y,i),muliu(diviuexact(gel(C,1),n-i),n-1-i));
    C = D;
    if(gc_needed(av1,1))
      C = gerepilecopy(av1,C);
  }
  F = cgetg(n+1,t_POL);
  F[1] = 0;
  setvarn(F,var);
  for(i=1;i<n;i++)
    gel(F,i+1) = gel(C,i);
  F = normalizepol(F);
  return gerepilecopy(av,F);
}

GEN
ZXY_disc_1(GEN A, GEN F, ulong var)
{ /* f(x,y) -> disc f(x,A) if var=1, disc f(A,y) if var = 2 */
  pari_sp av = avma;
  GEN FA,D;
  ulong n,i;
  if(var==1)
  {
    n = lg(F);
    FA = cgetg(n,t_POL);
    gel(FA,1) = gel(F,1);
    for(i=2;i<n;i++)
      gel(FA,i) = poleval(gel(F,i),A);
  }
  else FA = poleval(F,A);
  FA = normalizepol(FA);
  D = ZX_disc(FA);
  return gerepileupto(av,D);
}

GEN
ZXY_disc(GEN F, ulong var) /* var should be 1 or 2, indicates which var we consider for disc */
{
  pari_sp av = avma;
  GEN Y,vars,D,Fi,lc;
  GEN vF,vi,worker,done;
  struct pari_mt pt;
  ulong n,m,d,i;
  long s,k,workid,pending;
  if(var==0 || var>=3) pari_err(e_MISC,"variable");
  n = lg(F);
  if(var==1 && n<=3) return gcopy(gen_0);
  m = 3;
  for(i=2;i<n;i++)
  {
    d = lg(gel(F,i));
    if(d>m) m = d;
  }
  if(var==2 && m<=3) return gcopy(gen_0);
  n -= 3; /* deg // x */
  m -= 3; /* deg // y */
  if((var==1 && m==0) || (var==2 && n==0))
    return ZXY_disc_1(gen_0,F,var);
  d = 1 + (var == 1 ? (2*n-1)*m : (2*m-1)*n);
  if(DEBUGLEVEL>=5) printf("ZXY_disc: n=%lu m=%lu -> d=%lu\n",n,m,d);
  /* Get lead coef */
  if(var==1)
  {
    lc = gel(F,n+2);
  }
  else
  {
    lc = cgetg(n+3,t_POL);
    lc[1] = 0;
    setvarn(lc,varn(F));
    for(i=0;i<=n;i++)
    {
      Fi = gel(F,i+2);
      gel(lc,i+2) = lg(Fi)==(m+3)?gel(Fi,m+2):gen_0;
    }
    lc = normalizepol(lc);
  }
  /* Find s such that lc does not vanish on [s,oo) */
  if(lg(lc)>3)
  {
    s = 1<<(long)(ceil(fujiwara_bound_real(lc,1)));
    s++;
  }
  else s = 0;
  Y = cgetg(d+1,t_VEC);
  vF = cgetg(3,t_VEC);
  gel(vF,1) = F;
  gel(vF,2) = utoi(var);
  vi = cgetg(2,t_VEC);
  worker = snm_closure(is_entry("_ZXY_disc_worker"),vF);
  mt_queue_start_lim(&pt,worker,d);
  for(k=d-1;k>=0||pending;k--)
  {
    if(k>=0)
    {
      gel(vi,1) = stoi(k+s);
      mt_queue_submit(&pt,k,vi);
    }
    else mt_queue_submit(&pt,k,NULL);
    done = mt_queue_get(&pt,&workid,&pending);
    if(done) gel(Y,workid+1) = done;
  }
  mt_queue_end(&pt);
  vars = variables_vecsmall(F);
  D = ZX_inivals_interpol(Y,lg(vars)==3?vars[3-var]:0);
  if(s) D = ZX_translate(D,stoi(-s));
  return gerepileupto(av,D);
}

/* Eval FlxqX at Flxq */

GEN
FlxqX_eval(GEN x, GEN y, GEN T, ulong p)
{
  pari_sp av;
  GEN p1, r;
  long j, i=lg(x)-1;
  if (i<=2)
    return (i==2)? gcopy(gel(x,2)): mkvecsmall(0);
  av=avma; p1=gel(x,i);
  /* specific attention to sparse polynomials (see poleval)*/
  /*You've guessed it! It's a copy-paste(tm)*/
  for (i--; i>=2; i=j-1)
  {
    for (j=i; lg(gel(x,j))==1; j--)
      if (j==2)
      {
        if (i!=j) y = Flxq_powu(y, i-j+1, T, p);
        return gerepileupto(av, Flxq_mul(p1,y, T, p));
      }
    r = (i==j)? y: Flxq_powu(y, i-j+1, T, p);
    p1 = Flx_add(Flxq_mul(p1,r,T,p), gel(x,j), p);
  }
  return gerepileupto(av, p1);
}
