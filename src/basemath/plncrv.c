#include "pari.h"
#include "paripriv.h"

#define DEBUGLEVEL DEBUGLEVEL_crv
#define PLNCRV_MAXREDABS 8
#define PLNCRV_MAXREDBEST 48

static GEN
RgX_without(GEN A, GEN B)
{ /* Largest divisor of A that is corpime to B */
  GEN G;
  if(B==NULL)
    return A;
  for(;;)
  {
    G = RgX_gcd(A,B);
    if(degpol(G))
      A = RgX_div(A,G);
    else
      return A;
  }
}

/* Algebraic extensions */

/* K ground field coded by vector [p,data] where
 * p = characteristic
 * data = nfinit() if K number field
 * data = a t_FFELT if K=Fq
 * data = 0 if K = Q or Fp
 * data = -1 for other fields
 * other fields assume char=0 and factor() will work */

enum GroundFieldType {FIELD_Q,FIELD_NF,FIELD_Fp,FIELD_Fq,FIELD_OTHER};

static int
CrvK_GetType(GEN K, GEN* data)
{
  GEN K1 = gel(K,1), K2 = gel(K,2);
  if(gequal0(gel(K,1)))
  {
    if(typ(K2)==t_INT)
      return gequal0(K2) ? FIELD_Q : FIELD_OTHER;
    if(data) *data = K2;
    return FIELD_NF;
  }
  if(typ(K2)==t_INT)
  {
    if(data) *data = K1;
    return FIELD_Fp;
  }
  if(data) *data = K2;
  return FIELD_Fq;
}

static GEN
CrvK_charact(GEN K)
{
  return gcopy(gel(K,1));
}

static int
CrvK_charact_positive(GEN K)
{
  return !gequal0(gel(K,1));
}

static int
CrvK_is_Q(GEN K)
{
  return CrvK_GetType(K,NULL) == FIELD_Q;
}

static int
CrvK_is_Q_or_NF(GEN K)
{
  int t = CrvK_GetType(K,NULL);
  return t == FIELD_Q || t == FIELD_NF;
}


static GEN
CrvK_get_q(GEN K)
{
  GEN Kdata;
  switch(CrvK_GetType(K,&Kdata))
  {
    case FIELD_Fp:
      return gcopy(Kdata);
    case FIELD_Fq:
      return FF_q(Kdata);
    default:
      return gcopy(gen_0);
  }
}

/*unused
static long
CrvK_ext_var(GEN K)
{
  GEN Kdata;
  switch(CrvK_GetType(K,&Kdata))
  {
    case FIELD_Fq:
      return FF_var(Kdata);
    case FIELD_NF:
      return gvar(Kdata);
    default:
      return -1;
  }
}*/

/* Algebraic extensions */

GEN
AlgContent(GEN a, long e)
{ /* Let a in Q or Q(t)/T.
     Let c=n/d=prod p^v with n min and d max s.t. c*a in Zbar;
     returns prod p^-round(v/e). */
  pari_sp av = avma;
  GEN E,X,d,n,fa,pfa,vfa,p,Xj;
  ulong m,l,v,w,i,j;
  if(typ(a)==t_POLMOD)
  {
    X = charpoly(a,0);
    m = degpol(X);
    d = Q_denom(X);
    X = RgX_rescale(X,d);
    setlg(X,m+2); /* drop leading term x^m */
    n = Q_content(X);
    fa = factor(n);
    pfa = gel(fa,1);
    l = lg(pfa);
    for(i=1;i<l;i++)
    {
      p = gel(pfa,i);
      v = gvaluation(gel(X,2),p)/m;
      for(j=1;j<m;j++)
      {
        Xj = gel(X,2+j);
        if(gequal0(Xj))
          continue;
        w = gvaluation(Xj,p)/(m-j);
        v = v <= w ? v : w;
      }
      gcoeff(fa,i,2) = stoi(v);
    }
    fa = famat_reduce(famat_div_shallow(fa,factor(d)));
  }
  else
    fa = factor(a);
  vfa = gel(fa,2);
  E = stoi(-e);
  l = lg(vfa);
  for(i=1;i<l;i++)
    gel(vfa,i) = ground(gdiv(gel(vfa,i),E));
  return gc_upto(av,factorback(fa));
}

static int
IsAlgExt(GEN x, long a)
{
  return typ(x)==t_POLMOD && varn(gel(x,1))==a;
}

static int
IsReallyAlgExt(GEN x, long a)
{
  return typ(x)==t_POLMOD && varn(gel(x,1))==a && poldegree(gel(x,2),a);
}

static GEN
RelMinPoly(GEN X, long x, long a)
{
  pari_sp av;
  GEN U;
  if(X==NULL || typ(X)==t_INFINITY)
    return pol_0(x);
  if(IsAlgExt(X,a))
    return minpoly(X,x);
  else
  {
    av = avma;
    U = deg1pol(gen_1,gneg(X),x);
    return gc_upto(av,U);
  }
}

GEN
ExtApply(GEN X, long a, GEN aB)
{ /* X = Mod(F(a),A(a)) -> F(aB) */
  pari_sp av = avma;
  X = lift0(X,a);
  X = gsubst(X,a,aB);
  return gc_upto(av,X);
}

int
IsPolOver(GEN F, GEN K)
{
  pari_sp av = avma;
  long vF;
  GEN vK;
  ulong nvK,i;
  if(typ(F) != t_POL)
    return 0;
  vF = varn(F);
  vK = variables_vecsmall(K);
  nvK = lg(vK);
  for(i=1;i<nvK;i++)
    if(vK[i]==vF) return gc_int(av,0);
  return gc_int(av,1);
}

int
IsSomeSortOfNF(GEN K)
{
  long t = nftyp(K);
  return t==typ_NF||t==typ_BNF||t==typ_BNR;
}

GEN
RootRed(GEN F, GEN K)
{
  pari_sp av = avma;
  GEN p,Kdata,nf,T,z;
  long d;
  if(IsPolOver(F,K)==0)
  { /* Constant */
    z = cgetg(3,t_VEC);
    gel(z,1) = gen_0;
    gel(z,2) = gcopy(F);
    return z;
  }
  d = degpol(F);
  if(d==1)
  { /* Deg 1 */
    z = cgetg(3,t_VEC);
    gel(z,1) = gen_0;
    if(gequal1(gel(F,3)))
      gel(z,2) = gneg(gel(F,2));
    else
      gel(z,2) = gdiv(gneg(gel(F,2)),gel(F,3));
    return z;
  }
  p = Kdata = NULL;
  switch(CrvK_GetType(K,&Kdata))
  {
    case FIELD_Fq: // TODO handled by default case?
      p = FF_p(Kdata);
    case FIELD_Fp:
      p = p ? p : Kdata;
      z = cgetg(3,t_VEC);
      gel(z,1) = gcopy(F);
      gel(z,2) = gmodulo(gmodulo(pol_x(varn(F)),p),F);
      return gc_upto(av,z);
    case FIELD_Q:
      if(d<=PLNCRV_MAXREDBEST)
      {
        z = d<=PLNCRV_MAXREDABS ? polredabs0(F,nf_ORIG|nf_PARTIALFACT) : polredbest(F,1);
        return gc_upto(av,z);
      }
      z = cgetg(3,t_VEC);
      gel(z,1) = gcopy(F);
      gel(z,2) = gmodulo(pol_x(varn(F)),F);
      return gc_upto(av,z);
    case FIELD_NF:
      T = get_nfpol(Kdata,&nf);
      if(d*degpol(T)<=PLNCRV_MAXREDBEST)
        return gc_upto(av,rnfpolredbest(nf,F,1));
  }
  z = cgetg(3,t_VEC);
  gel(z,1) = gcopy(F);
  gel(z,2) = gmodulo(pol_x(varn(F)),F);
  return gc_upto(av,z);
}

/* Factorisation */

static GEN
factor_other(GEN f, long x)
{ /* Drop factors whose variable is not x (constants => units) */
  pari_sp av = avma;
  ulong i,j,n;
  GEN fa,fi;
  if(gvar(f)!=x || poldegree(f,x)==0)
  {
    fa = cgetg(3,t_MAT);
    gel(fa,1) = gel(fa,2) = cgetg(1,t_COL);
    return fa;
  }
  fa = factor(f);
  n = lg(gel(fa,1));
  for(i=j=1;i<n;i++)
  {
    fi = gcoeff(fa,i,1);
    if(gvar(fi)==x)
    {
      gcoeff(fa,j,1) = fi;
      gcoeff(fa,j++,2) = gcoeff(fa,i,2);
    }
  }
  setlg(gel(fa,1),j);
  setlg(gel(fa,2),j);
  return gc_GEN(av,fa);
}

GEN
Kfactor(GEN K, GEN f, long vx)
{
  GEN Kdata;
  switch(CrvK_GetType(K,&Kdata))
  {
    case FIELD_NF:
      return nffactor(Kdata,f);
    case FIELD_Fp:
    case FIELD_Fq:
      return factormod0(f,Kdata,0);
    default:
      return factor_other(f,vx);
  }
}

GEN
nffactor_denom(GEN A, GEN F)
{ /* Factor F(x) over Q[a]/A(a), where A need not be monic. Drops multiplicities */
  pari_sp av = avma;
  GEN c,B,fa;
  long a;
  c = gel(A,lg(A)-1);
  if(gequal1(c))
    return gc_GEN(av,gel(nffactor(A,F),1));
  a = gvar(A);
  B = RgX_rescale(A,c);
  B = gdiv(B,c);
  fa = gel(nffactor(B,F),1);
  fa = gsubst(lift0(fa,a),a,gmodulo(deg1pol(c,gen_0,a),A));
  return gc_upto(av,fa);
}

GEN
AlgFactor_Q(GEN A, GEN F)
{
  pari_sp av = avma;
  if(A) return nffactor_denom(A,F);
  return gc_GEN(av,gel(factor(F),1));
}

GEN
AlgFactor_Fp(GEN p, GEN A, GEN F)
{
  pari_sp av = avma;
  F = liftall(F);
  A = liftall(A);
  return gc_GEN(av,gel(A?FpXQX_factor(F,A,p):FpX_factor(F,p),1));
}

static GEN
AlgFactor_nf_aux(GEN K, GEN A, long a, GEN F, long x, GEN* pk, GEN* pU)
{
  GEN DF,s,F1,R,ki,Rk,DRk,g,fa,U,V;
  long z,k;
  F = gmodulo(F,A);
  DF = deriv(F,x);
  DF = RgX_gcd(F,DF);
  F = gdiv(F,DF); /* Drop multiplicities */
  z = fetch_var();
  s = gmul(pol_x(a),pol_x(z));
  s = gsub(pol_x(x),s);
  F1 = gsubst(F,x,s);
  F1 = lift0(F1,a); /* F(x-z*a,a) */
  R = polresultant0(F1,A,a,0); /* R(x,z) = Res_a(above,A(a)) */
  for(k=0;;k=k>0?-k:1-k)
  {
    ki = stoi(k);
    Rk = gsubst(R,z,ki);
    DRk = deriv(Rk,x);
    g = pU ? RgX_extgcd(DRk,Rk,&U,&V) : RgX_gcd(DRk,Rk);
    if(degpol(g)==0) break;
  }
  *pk = ki;
  if(pU)
  {
    U = gdiv(U,g);
    U = gmul(gneg(U),gsubst(deriv(R,z),z,ki));
    setvarn(U,a);
    *pU = U;
  }
  delete_var();
  fa = K ? nffactor(K,Rk) : factor_other(Rk,x);
  return gel(fa,1);
}

GEN
AlgFactor_nf(GEN K, GEN A, GEN F, long vx)
{
  pari_sp av = avma;
  GEN fa,k,s,f;
  ulong n,i;
  long a;
  if(A)
  {
    a = gvar(A);
    fa = AlgFactor_nf_aux(K,A,a,F,vx,&k,NULL);
    n = lg(fa);
    s = gmul(k,gmodulo(pol_x(a),A));
    for(i=1;i<n;i++)
    {
      f = gel(fa,i);
      f = RgX_Rg_translate(f,s);
      f = RgX_gcd(F,f);
      f = RgX_normalize(f);
      gel(fa,i) = f;
    }
    return gc_GEN(av,fa);
  }
  else
  {
    fa = K ? nffactor(K,F) : factor_other(F,vx);
    return gc_GEN(av,gel(fa,1));
  }
}

GEN
AlgFactor_other(GEN A, GEN F, long vx)
{
  return AlgFactor_nf(NULL,A,F,vx);
}

static GEN
FFT_to_FpXQXT_i(GEN X)
{ /* X(a) where a is a FF -> X('a) */
  long t;
  ulong n,i;
  t = typ(X);
  if(t==t_FFELT)
    return FF_to_FpXQ_i(X);
  if(t==t_INT)
    return X;
  if(t==t_INTMOD)
    return gel(X,2);
  if(t!=t_POL)
    pari_err_IMPL("other types");
  n = lg(X);
  for(i=2;i<n;i++)
    gel(X,i) = FFT_to_FpXQXT_i(gel(X,i));
  return X;
}

static GEN
FFT_to_FlxqT_i(GEN X)
{ /* X(a) where a is a FF -> X('a) */
  long t;
  ulong n,i;
  t = typ(X);
  if(t==t_FFELT)
    return FF_to_Flxq_i(X);
  if(t==t_INT)
    return mkvecsmall2(0,itou(X));
  if(t==t_INTMOD)
    return mkvecsmall2(0,itou(gel(X,2)));
  if(t!=t_POL)
    pari_err_IMPL("other types");
  n = lg(X);
  for(i=2;i<n;i++)
    gel(X,i) = FFT_to_FlxqT_i(gel(X,i));
  return X;
}

GEN
AlgFactor_Fq(GEN Fqelt, GEN B, GEN F)
{
  pari_sp av = avma;
  GEN p,A,T,at,Bt,bt,M,ati,u,C,tab,tabj,fat,Ft,res;
  long a,b,x,X;
  ulong m,n,mn,i,j,k,nfa;
  b = gvar(B);
  F = lift0(F,b);
  p = FF_p_i(Fqelt);
  A = FF_mod(Fqelt);
  a = varn(A);
  x = varn(F);
  X = fetch_var_higher();
  m = FF_f(Fqelt); /* [K:Fp] */
  n = poldegree(B,b); /* [L:K] */
  mn = m*n; /* [L:Fp] */
  T = init_Fq(p,m*n,x); /* phi : L ~ Fp[t]/T(t) */
  at = gel(FpXQX_roots(A,T,p),1); /* a(t) = phi(a) */
  Bt = gcopy(B);
  setvarn(Bt,X);
  Bt = gsubst(FFT_to_FpXQXT_i(Bt),a,at);
  bt = gel(FpXQX_roots(Bt,T,p),1); /* b(t) = phi(b) */
  M = cgetg(m*n+1,t_MAT); /* Matrix of phi over Fp */
  for(i=0,ati=pol_1(x); i<m ; i++, ati=Fq_mul(ati,at,T,p))
  {
    for(j=0,u=ati; j<n ; j++,u=Fq_mul(u,bt,T,p))
    {
      C = gel(M,1+i+m*j) = cgetg(mn+1,t_COL);
      for(k=0;k<mn;k++)
        gel(C,k+1) = polcoef(u,k,x);
    }
  }
  /* Find phi^-1(t) */
  C = cgetg(mn+1,t_COL);
  gel(C,1) = gen_0; gel(C,2) = gen_1;
  for(k=3;k<=mn;k++) gel(C,k) = gen_0;
  C = FpM_FpC_gauss(M,C,p);
  tab = cgetg(n+2,t_POL); /* t(a,b) = phi^-1(t) */
  tab[1] = 0;
  setvarn(tab,b);
  for(j=0;j<n;j++)
  {
    tabj = cgetg(m+2,t_POL);
    tabj[1] = 0;
    setvarn(tabj,a);
    for(i=0;i<m;i++)
      gel(tabj,i+2) = gel(C,1+i+m*j);
    gel(tab,j+2) = Fq_to_FF(tabj,Fqelt);
  }
  Ft = gcopy(F);
  setvarn(Ft,X);
  Ft = gsubst(Ft,b,bt);
  Ft = gsubst(FFT_to_FpXQXT_i(Ft),a,at); /* F^phi(X) */
  fat = gel(FpXQX_factor(Ft,T,p),1); /* Facto of F over Fp[t]/T(t) */
  nfa = lg(fat);
  res = cgetg(nfa,t_VEC);
  for(i=1;i<nfa;i++) /* Apply phi^-1 to transfer factor to L */
  {
    gel(res,i) = gsubst(gel(fat,i),x,tab);
    gel(res,i) = lift0(gmodulo(gel(res,i),B),b);
    setvarn(gel(res,i),x);
  }
  delete_var();
  return gc_GEN(av,res);
}

GEN
AlgFactor(GEN K, GEN A, GEN F, long vx)
{
  GEN Kdata;
  if(gvar(F)!=vx)
    return cgetg(1,t_COL); /* Constant poly */
  switch(CrvK_GetType(K,&Kdata))
  {
    case FIELD_Q:
      return AlgFactor_Q(A,F);
    case FIELD_NF:
      return AlgFactor_nf(Kdata,A,F,vx);
    case FIELD_Fp:
      return AlgFactor_Fp(Kdata,A,F);
    case FIELD_Fq:
      return AlgFactor_Fq(Kdata,A,F);
    default:
      return AlgFactor_other(A,F,vx);
  }
}

/* Alg extensions :
     let f(x) in L[x], L = K(a)/A(a)
     factor as prod f_i^e_i, f_i(x) irred in L[x]
     ignore multiplicities e_i
     -> M_i = L[x]/f_i(x) ~ K[b]/B_i(b),
     r_i = x in M_i = root of f(x)
     returns vector_i of
     [B_i(a), r_i, a in M_i] */

GEN
AlgExtend_Q(GEN A, long a, GEN f)
{
  pari_sp av = avma;
  GEN fa,fi,eq,B,aB,k,r,red,res;
  ulong n,i,d;
  long x = varn(f);
  if(A && gequal0(A)) A = NULL;
  if(A)
    fa = nffactor_denom(A,f);
  else
    fa = gel(factor(f),1);
  n = lg(fa);
  res = cgetg(n,t_VEC);
  /* TODO case A=NULL */
  for(i=1;i<n;i++)
  {
    fi = gel(fa,i);
    d = poldegree(fi,x);
    if(d==1)
    {
      r = gdiv(gneg(gel(fi,2)),gel(fi,3));
      if(A)
      {
        r = gmodulo(r,A);
        aB = gmodulo(pol_x(a),A);
        B = A;
      }
      else B = aB = gen_0;
    }
    else
    {
      if(A)
      {
        eq = rnfequation2(A,fi);
        B = gel(eq,1);
        aB = gel(eq,2);
        k = gel(eq,3);
        setvarn(B,a);
        setvarn(gel(aB,2),a); gel(aB,1) = B;
      }
      else
        B = fi;
      setvarn(B,a);
      d = poldegree(B,a);
      if(d<=PLNCRV_MAXREDBEST)
      {
        if(d<=PLNCRV_MAXREDABS)
        {
          red = polredabs0(B,nf_ORIG|nf_PARTIALFACT);
        }
        else
          red = polredbest(B,1);
        B = gel(red,1);
        r = gel(red,2);
        if(A)
          aB = gsubst(gel(aB,2),a,r);
      }
      else
      {
        if(DEBUGLEVEL) printf("Skipping polred over Q: degree %ld\n",d);
        r = gmodulo(pol_x(a),B);
      }
      if(A)
        r = gsub(r,gmul(k,aB));
      else
        aB = gen_0;
    }
    gel(res,i) = mkvec3(B,r,aB);
  }
  return gc_GEN(av,res);
}

GEN
AlgExtend_nf(GEN K, GEN A, long a, GEN F, long vx)
{
  pari_sp av = avma;
  ulong n,i,d,dK,dA;
  long x;
  GEN fa,Fi,res,k,s,U,a1;
  x = varn(F);
  dK = K ? nf_get_degree(checknf(K)) : 0;
  if(A==NULL || gequal0(A))
  {
    fa = K ? nffactor(K,F) : factor_other(F,vx);
    fa = gel(fa,1);
    n = lg(fa);
    res = cgetg(n,t_VEC);
    for(i=1;i<n;i++)
    {
      gel(res,i) = cgetg(4,t_VEC);
      gmael(res,i,3) = gen_0;
      Fi = gel(fa,i);
      d = poldegree(Fi,x);
      if(d==1)
      {
        gmael(res,i,1) = gen_0;
        gmael(res,i,2) = gdiv(gneg(gel(Fi,2)),gel(Fi,3));
      }
      else
      {
        setvarn(Fi,a);
        if(K && d*dK <= PLNCRV_MAXREDBEST)
        {
          Fi = rnfpolredbest(K,Fi,1);
          gmael(res,i,1) = gel(Fi,1);
          gmael(res,i,2) = gel(Fi,2);
        }
        else
        {
          if(K && DEBUGLEVEL) printf("Skipping rnfpolredbest: total degree %lu\n",d*dK);
          gmael(res,i,1) = Fi;
          gmael(res,i,2) = gmodulo(pol_x(a),Fi);
        }
      }
    }
  }
  else
  {
    dA = poldegree(A,a);
    fa = AlgFactor_nf_aux(K,A,a,F,vx,&k,&U);
    s = NULL;
    if(!gequal0(k)) s = gmul(k,pol_x(a));
    n = lg(fa);
    res = cgetg(n,t_VEC);
    for(i=1;i<n;i++)
    {
      gel(res,i) = cgetg(4,t_VEC);
      Fi = gel(fa,i);
      d = degpol(Fi);
      if(d==dA)
      { /* Linear factor -> don't change model */
        if(s) Fi = RgX_Rg_translate(Fi,s);
        Fi = RgX_gcd(Fi,F);
        gmael(res,i,1) = A;
        gmael(res,i,2) = gdiv(gneg(gel(Fi,2)),gel(Fi,3)); /* Root of deg 1 */
        gmael(res,i,3) = gmodulo(pol_x(a),A);
      }
      else
      {
        setvarn(Fi,a);
        if(K && d*dK<=PLNCRV_MAXREDBEST)
        {
          a1 = RgX_rem(U,Fi); /* a1(a) */
          Fi = rnfpolredbest(K,Fi,1);
          gmael(res,i,1) = gel(Fi,1);
          gmael(res,i,3) = a1 = gsubst(a1,a,gel(Fi,2));
          gmael(res,i,2) = gsub(gel(Fi,2),gmul(k,a1));
        }
        else
        {
          if(K && DEBUGLEVEL) printf("Skipping rnfpolredbest: total degree %lu\n",d*dK);
          gmael(res,i,1) = Fi;
          gmael(res,i,3) = a1 = gmodulo(U,Fi);
          gmael(res,i,2) = gsub(pol_x(a),gmul(k,a1));
        }
      }
    }
    delete_var();
  }
  return gc_GEN(av,res);
}

GEN
AlgExtend_other(GEN A, long a, GEN F, long vx)
{
  return AlgExtend_nf(NULL,A,a,F,vx);
}

GEN
AlgExtend_Fp(GEN p, GEN A, long a, GEN F)
{
  pari_sp av = avma;
  GEN fa,res,fi,T,Tp,Ap,Ax,a1,Fx;
  ulong n,i,d,e;
  long x;
  F = liftall(F);
  if(A==NULL || gequal0(A))
  { /* Over Fp */
    setvarn(F,a);
    fa = gel(FpX_factor(F,p),1);
    n = lg(fa);
    res = cgetg(n,t_VEC);
    for(i=1;i<n;i++)
    {
      gel(res,i) = cgetg(4,t_VEC);
      gmael(res,i,3) = gmodulo(gen_0,p);
      fi = gmodulo(gel(fa,i),p);
      if(degpol(fi)==1)
      {
        gmael(res,i,1) = gen_0;
        gmael(res,i,2) = gdiv(gneg(gel(fi,2)),gel(fi,3));
      }
      else
      {
        gmael(res,i,1) = fi;
        gmael(res,i,2) = gmodulo(pol_x(a),fi);
      }
    }
  }
  else
  { /* Over Fq = Fp(a), A(a)=0 */
    x = gvar(F);
    e = degpol(A);
    A = liftint(A);
    Ap = gmodulo(A,p);
    Ax = gcopy(A);
    setvarn(Ax,x);
    fa = gel(FpXQX_factor(F,A,p),1);
    n = lg(fa);
    res = cgetg(n,t_VEC);
    for(i=1;i<n;i++)
    {
      gel(res,i) = cgetg(4,t_VEC);
      fi = gel(fa,i);
      d = degpol(fi);
      if(d==1)
      {
        gmael(res,i,1) = Ap;
        gmael(res,i,2) = gdiv(gneg(gel(fi,2)),gmodulo(gel(fi,3),Ap));
        gmael(res,i,3) = gmodulo(pol_x(a),Ap);
      }
      else
      {
        T = init_Fq(p,d*e,a);
        gmael(res,i,1) = Tp = gmodulo(T,p);
        a1 = gel(FqX_roots(Ax,T,p),1);
        a1 = gmodulo(a1,Tp);
        gmael(res,i,3) = a1;
        Fx = liftall(gsubst(fi,a,a1));
        gmael(res,i,2) = gmodulo(gel(FqX_roots(Fx,T,p),1),Tp);
      }
    }
  }
  return gc_GEN(av,res);
}

static GEN
AlgExtend_Fq_1(GEN Fqelt, GEN B, GEN F, long t, long X)
{ /* Fq=Fp(a) where A(a)=0
     L = Fq(b) where B(b,a)=0
     F(x,a,b) in L[x] irreducible
     -> M=L[x]/F(x)=Fq(c) where C(c)=0.
     Return [C,x(c),b(c)]. */
  pari_sp av = avma,av1;
  long a,b;
  ulong d,i,nfa;
  GEN p,A,T,at,Bt,bt,Ft,xt,faT,T1,xt1,bt1,res,Fqa;
  d = degpol(F);
  if(d==1)
  {
    xt = gdiv(gneg(gel(F,2)),gmodulo(gel(F,3),B));
    res = cgetg(4,t_VEC);
    gel(res,1) = gcopy(B);
    gel(res,2) = gcopy(xt);
    gel(res,3) = gmodulo(pol_x(varn(B)),B);
    return gc_upto(av,res);
  }
  p = FF_p(Fqelt); A = FF_mod(Fqelt);
  a = varn(A); b = varn(B);
  F = gcopy(F); setvarn(F,X);
  T = init_Fq(p,degpol(A)*degpol(B)*d,t); /* M ~ Fp[t]/T(t) */
  at = gel(FqX_roots(A,T,p),1); /* a(t) */
  Bt = gcopy(B);
  setvarn(Bt,X);
  Bt = gsubst(FFT_to_FpXQXT_i(Bt),a,at);
  bt = gel(FqX_roots(Bt,T,p),1); /* b(t) */
  Ft = gsubst(F,b,bt);
  Ft = gsubst(FFT_to_FpXQXT_i(Ft),a,at);
  xt = gel(FqX_roots(Ft,T,p),1); /* x(t) */
  setvarn(T,b);
  setvarn(xt,b);
  setvarn(bt,b);
  setvarn(at,b);
  faT = gel(FFX_factor(T,Fqelt),1);
  nfa = lg(faT);
  res = cgetg(4,t_VEC);
  av1 = avma;
  Fqa = FF_gen(Fqelt);
  for(i=1;i<nfa;i++)
  {
    T1 = gel(faT,i);
    if(gequal(gmodulo(at,T1),Fqa))
    { /* Found embedding of Fq into M such that a->a */
      set_avma(av1);
      gel(res,1) = T1 = gcopy(gel(faT,i));
      gel(res,2) = xt1 = gmodulo(xt,T1);
      gel(res,3) = bt1 = gmodulo(bt,T1);
      return gc_upto(av,res);
    }
  }
  pari_err_BUG("AlgExt_Fq");
  return NULL;
}

GEN
AlgExtend_Fq(GEN Fqelt, GEN B, long b, GEN F)
{ /* K=Fq=Fp(a) where A(a)=0
     L=Fq(b) where B(b,a)=0
     F(x,a,b) in L[x]
     Factor F=prod Fi^ei over L, and for each Fi,
     let Mi=L[x]/Fi(x)=Fq(c) where C(c)=0.
     Return vector_i of [C,x(c),b(c)] */
  pari_sp av = avma;
  GEN fa,fi,res;
  long x,X;
  ulong n,i;
  F = liftall(F);
  x = gvar(F);
  if(B==NULL || gequal0(B))
  {
    setvarn(F,b);
    fa = gel(FFX_factor(F,Fqelt),1);
    n = lg(fa);
    res = cgetg(n,t_VEC);
    for(i=1;i<n;i++)
    {
      gel(res,i) = cgetg(4,t_VEC);
      gmael(res,i,3) = FF_zero(Fqelt);
      fi = gel(fa,i);
      if(degpol(fi)==1)
      {
        gmael(res,i,1) = gen_0;
        gmael(res,i,2) = FF_div(FF_neg(gel(fi,2)),gel(fi,3));
      }
      else
      {
        gmael(res,i,1) = fi;
        gmael(res,i,2) = gmodulo(pol_x(b),fi);
      }
    }
    return gc_GEN(av,res);
  }
  fa = AlgFactor_Fq(Fqelt,B,F);
  n = lg(fa);
  X = fetch_var_higher();
  res = cgetg(n,t_VEC);
  for(i=1;i<n;i++)
    gel(res,i) = AlgExtend_Fq_1(Fqelt,B,gel(fa,i),x,X);
  delete_var();
  return gc_upto(av,res);
}

GEN AlgExtend(GEN K, GEN A, long a, GEN f, long vx)
{
  GEN Kdata;
  if(gvar(f)!=vx)
    return cgetg(1,t_VEC);
  switch(CrvK_GetType(K,&Kdata))
  {
    case FIELD_Q:
      return AlgExtend_Q(A,a,f);
    case FIELD_NF:
      return AlgExtend_nf(Kdata,A,a,f,vx);
    case FIELD_Fp:
      return AlgExtend_Fp(Kdata,A,a,f);
    case FIELD_Fq:
      return AlgExtend_Fq(Kdata,A,a,f);
    default:
      return AlgExtend_other(A,a,f,vx);
  }
}

/* Other ground field functions */

static GEN
randK(GEN K, long rand)
{
  GEN Kdata;
  switch(CrvK_GetType(K,&Kdata))
  {
    case FIELD_Fp:
      return randomi(Kdata);
    case FIELD_Fq:
      return ffrandom(Kdata);
    default:
      return stoi(random_Fl(2*rand+1)-rand);
  }
}

static GEN
randK_vec(GEN V, GEN K, long rand)
{ /* /!\ Not stack-clean */
  ulong n,i;
  GEN v;
  n = lg(V);
  if(n==1)
    return gen_0;
  v = gmul(randK(K,rand),gel(V,1));
  for(i=2;i<n;i++)
    v = gadd(v,gmul(randK(K,rand),gel(V,i)));
  return v;
}

/* Points */

int
PtIsOnCrv(GEN f, GEN P)
{
  pari_sp av = avma;
  GEN s,v,px,py,Q;
  long d,i,x,y;
  if(lg(P)==4)
  {
    if(gequal0(gel(P,3)))
    {
      v = variables_vecsmall(f); x = v[1]; y = v[2];
      setlg(v,3);
      d = RgX_totaldegree_vars(f,v);
      px = gpowers(gel(P,1),d);
      py = gpowers(gel(P,2),d);
      s = gmul(polcoef(polcoef(f,d,x),0,y),gel(px,d+1));
      for(i=1;i<d;i++)
      s = gadd(s,gmul(polcoef(polcoef(f,d-i,x),i,y),gmul(gel(px,d+1-i),gel(py,i+1))));
      s = gadd(s,gmul(polcoef(polcoef(f,0,x),d,y),gel(py,d+1)));
      return gc_int(av,gequal0(s));
    }
    if(!gequal1(gel(P,3)))
    {
      Q = cgetg(3,t_VEC);
      gel(Q,1) = gdiv(gel(P,1),gel(P,3));
      gel(Q,2) = gdiv(gel(P,2),gel(P,3));
      P = Q;
    }
  }
  s = poleval(poleval(f,gel(P,1)),gel(P,2));
  return gc_int(av,gequal0(s));
}

int
PtIsSing(GEN f, GEN P)
{
  pari_sp av = avma;
  GEN v,u,s,Q;
  long d,i,x,y;
  v = variables_vecsmall(f); x = v[1]; y = v[2];
  setlg(v,3);
  if(lg(P)==4)
  {
    if(gequal0(gel(P,3)))
    {
      d = RgX_totaldegree_vars(f,v);
      if(gequal0(gel(P,2)))
      { /* [1:0:0] */
        s = polcoef(polcoef(f,d-1,x),0,y);
        if(!gequal0(s))
          return gc_int(av,0);
        s = polcoef(polcoef(f,d-1,x),1,y);
        return gc_int(av,gequal0(s));
      }
      else
      { /* [u:1:0] */
        u = gdiv(gel(P,1),gel(P,2));
        s = polcoef(polcoef(f,d-1,x),0,y);
        for(i=d-2;i>=0;i--)
        {
          s = gmul(s,u);
          s = gadd(s,polcoef(polcoef(f,i,x),d-1-i,y));
        } /* sum_{i=0}^{d-1} a_{i,d-1-i} u^i = df/dz */
        if(!gequal0(s))
          return gc_int(av,0);
        s = gmulgs(polcoef(polcoef(f,d,x),0,y),d);
        for(i=d-1;i>0;i--)
        {
          s = gmul(s,u);
          s = gadd(s,gmulgs(polcoef(polcoef(f,i,x),d-i,y),i));
        } /* sum_{i=1}^{d} i a_{i,d-i} u^{i-1} = df/dx */
        return gc_int(av,gequal0(s));
      }
    }
    if(!gequal1(gel(P,3)))
    {
      Q = cgetg(3,t_VEC);
      gel(Q,1) = gdiv(gel(P,1),gel(P,3));
      gel(Q,2) = gdiv(gel(P,2),gel(P,3));
      P = Q;
    }
  }
  s = poleval(poleval(deriv(f,x),gel(P,1)),gel(P,2));
  if(!gequal0(s))
    return gc_int(av,0);
  s = poleval(poleval(deriv(f,y),gel(P,1)),gel(P,2));
  return gc_int(av,gequal0(s));
}

/* Puiseux */

GEN
Branches0(GEN f, long t, GEN K, GEN A, long a, int flag)
{ /* Branches above x=0 in K[a]/A(a) (=K if A=NULL or 0). If flag, only y=0. */
  pari_sp av = avma;
  GEN vars,P,branches,L,g,extg,ext,B,b,aB,c,d,x1,y1,fB,rec,X,X1,P1,Q1,aB1,xt,yt;
  long x,y,p,q,r,u,v;
  ulong dy,nP,iP,nB,ng,ig,nrec,ir,charact;
  long i0,j0,m,k;
  if(DEBUGLEVEL>2) printf("Branches0: Newton polygon\n");
  charact = itou(CrvK_charact(K));
  vars = variables_vecsmall(f);
  x = vars[1]; y = vars[2]; /* f = sum a_i,j y^i x^j */
  dy = poldegree(f,y);
  P = RgXY_NewtonPolygon(f);
  nP = lg(P);
  branches = cgetg(dy+1,t_VEC);
  nB = 1;
  for(iP=1;iP<nP;iP++) /* Loop over Newton polygon */
  {
    if(DEBUGLEVEL>2) printf("Branches0: segment %lu/%lu\n",iP,nP-1);
    L = gel(P,iP);
    p = L[1]; q = L[2]; r = L[3];
    if(flag && p*q<=0) continue; /* Ignore roots of nonpositive valuation */
    cbezout(p,q,&u,&v); /* pu+qv=1 */
    i0 = p ? smodss(r*u,q) : 0; /* Smallest i>=0 on pi+qj=r */
    j0 = (r-p*i0)/q;
    m = (dy-i0)/q; /* pi+qj=r, i,j>=0 <-> 0<=k<=m */
    /* f(b^-u*t^q,b^v*t^p) = t^r sum_{pi+qj=r} a_{i,j} b^k + H.O.T. */
    g = cgetg(m+2,t_VEC);
    for(k=0;k<=m;k++)
      gel(g,k+1) = polcoef(polcoef(f,j0-p*k,x),i0+k*q,y);
    g = polrecip(gtopoly(g,x)); /* Drop extreme 0 coefs */
    if(charact && q>1) /* Puiseux fail? */
    {
      if(poldegree(g,x)==1 && q%charact==0)
        return gc_const(av,gen_0); /* TODO */
    }
    if(DEBUGLEVEL==3) printf("Branches0: factoring\n");
    if(DEBUGLEVEL>3)
    {
      if(A && !gequal0(A))
        pari_printf("Branches0: factoring %Ps mod %Ps\n",g,A);
      else
        pari_printf("Branches0: factoring %Ps\n",g);
    }
    extg = AlgExtend(K,A,a,g,x);
    ng = lg(extg);
    for(ig=1;ig<ng;ig++)
    {
      if(DEBUGLEVEL>2) printf("Branches0: factor %lu/%lu\n",ig,ng-1);
      ext = gel(extg,ig);
      B = gel(ext,1); b = gel(ext,2); aB = gel(ext,3);
      /* New model: K[t]/B(t), b root of irred factor of g, aB = img of a in this new model */
      fB = (A && !gequal0(A)) ? ExtApply(f,a,aB) : f; /* Push f to new model */
      c = gpowgs(b,-u); /* TODO have Mod? */
      d = gpowgs(b,v);
      /* Change x=c*x^q, y=d*x^p*(1+y) */
      x1 = RgX_Rg_mul(pol_xn(q,x),c); /* c*x^q */
      fB = gsubst(fB,x,x1);
      y1 = deg1pol(gen_1,gen_1,y);
      y1 = RgX_Rg_mul(y1,d);
      y1 = gmul(y1,pol_xnall(p,x)); /* d*(1+y)*x^p */
      fB = gsubst(fB,y,y1);
      fB = gmul(fB,pol_xnall(-r,x));
      if(poldegree(fB,x)==0)
        fB = scalarpol(pol_x(y),x); /* y*x^0 */
      if(gequal0(polcoef(polcoef(fB,0,x),1,y)))
      { /* Still singular -> recurse */
        if(DEBUGLEVEL>2) printf("Branches0: recursing\n");
        rec = Branches0(fB,t,K,B,a,1);
        if(gequal0(rec))
          return gc_const(av,gen_0); /* TODO */
        nrec = lg(rec);
        for(ir=1;ir<nrec;ir++)
        {
          X = gel(rec,ir); /* [Branch,e,B of model, a in this model] */
          /* Update ramif index */
          gel(X,2) = mulis(gel(X,2),q);
          /* Change model */
          aB1 = gel(X,4);
          c = ExtApply(c,a,aB1);
          d = ExtApply(d,a,aB1);
          gel(X,4) = ExtApply(aB,a,aB1);
          /* Change vars */
          X1 = gel(X,1); /* [xt, yt, fB] */
          P1 = gel(X1,1); Q1 = gel(X1,2);
          Q1 = gadd(Q1,gen_1); /* 1+Q1 */
          Q1 = gmul(Q1,d); /* d*(1+Q1) */
          Q1 = gmul(Q1,gpowgs(P1,p)); /* d*P1^p*(1+Q1) */
          P1 = gmul(c,gpowgs(P1,q)); /* c*P1^q */
          gel(X1,1) = P1; gel(X1,2) = Q1;
          gel(branches,nB++) = X;
        }
      }
      else
      { /* Nonsingular -> finished */
        if(DEBUGLEVEL>2) printf("Branches0: finished\n");
        fB = poleval(fB,pol_x(t)); /* fB(t,y) */
        xt = RgX_Rg_mul(pol_xn(q,t),c); /* c*t^q */
        yt = deg1pol(gen_1,gen_1,y);
        yt = gmul(yt,gmul(pol_xnall(p,t),d)); /* d*t^p*(1+y) */
        gel(branches,nB++) = mkvec4(mkvec3(xt,yt,fB),stoi(q),B,aB);
      }
    }
  }
  setlg(branches,nB);
  return gc_GEN(av,branches);
}

static void
BranchSimplify(GEN B, GEN K, long t)
{ /* Shallow, not mem-clean */
  GEN c;
  long e;
  int tK;
  tK = CrvK_GetType(K,NULL);
  if(tK==FIELD_Q || (tK==FIELD_NF && gequal0(gel(B,3))))
  { /* Coefs in Q or Q(a)/A */
    c = gmael(B,1,1); /* c*t^n */
    e = poldegree(c,t);
    c = polcoef(c,e,t);
    c = AlgContent(c,e);
    gel(B,1) = gsubst(gel(B,1),t,deg1pol(c,gen_0,t));
    gmael(B,1,3) = Q_primpart(gmael(B,1,3));
  }
}

GEN
BranchGetDefPol(GEN B)
{
  return gel(B,3);
}

GEN
BranchGetU(GEN B)
{ /* Minpoly of x(B), 0 if oo */
  return gel(B,5);
}

ulong
BranchGetDeg(GEN B)
{
  GEN A;
  A = BranchGetDefPol(B);
  return gequal0(A) ? 1 : degpol(A);
}

ulong
BranchGetRamif(GEN B)
{
  return itou(gel(B,2));
}

long
BranchGete(GEN B)
{
  long e;
  e = itos(gel(B,2));
  if(gequal0(BranchGetU(B)))
    e = -e;
  return e;
}

GEN
BranchExpand(GEN B, long e)
{
  pari_sp av = avma;
  GEN P,Q,f,v,PQ,s;
  long y,t,w;
  if(e<=0)
    pari_err_DOMAIN("BranchExpand","prec","<=",gen_0,stoi(e));
  P = gel(B,1); Q = gel(B,2); f = gel(B,3);
  v = variables_vecsmall(f);
  y = v[1];
  if(lg(v)==2)
  {
    set_avma(av);
    PQ = cgetg(3,t_VEC);
    gel(PQ,1) = gsubst(P,y,gen_0);
    gel(PQ,2) = gsubst(Q,y,gen_0);
    return PQ;
  }
  t = v[2];
  s = RgXYn_root0(f,y,t,e);
  if(gequal0(s))
    s = zeroser(t,e);
  else
  {
    w = RgX_val(s);
    s = RgX_to_ser_i(s,e-w+2,w,0);
  }
  PQ = cgetg(3,t_VEC);
  gel(PQ,1) = gsubst(P,y,s);
  gel(PQ,2) = gsubst(Q,y,s);
  return gc_upto(av,PQ);
}

static GEN
PtSimplify_shallow(GEN P)
{
  GEN t;
  if(lg(P)==3) return P; /* Affine */
  t = gel(P,3);
  if(gequal0(t))
  {
    t = gel(P,2);
    if(gequal0(t))
      gel(P,1) = gen_1;
    else
    {
      gel(P,1) = gdiv(gel(P,1),t);
      gel(P,2) = gen_1;
    }
  }
  else
  {
    setlg(P,3);
    P = gdiv(P,t);
  }
  return P;
}

GEN
BranchOrigin(GEN B)
{
  pari_sp av = avma;
  GEN Be,org;
  ulong e;
  long vx,vy,v,t;
  for(e=2;;e<<=1)
  {
    set_avma(av);
    Be = BranchExpand(B,e);
    t = gvar(gel(Be,1));
    vx = gval(gel(Be,1),t);
    vy = gval(gel(Be,2),t);
    if(!gequal0(gel(Be,2)) || vy>vx) break;
  }
  v = vx < vy ? vx : vy;
  if(v>=0)
  {
    org = cgetg(3,t_VEC);
    gel(org,1) = vx ? gen_0 : polcoef_i(gel(Be,1),0,t);
    gel(org,2) = vy ? gen_0 : polcoef_i(gel(Be,2),0,t);
  }
  else
  {
    org = cgetg(4,t_VEC);
    gel(org,1) = polcoef_i(gel(Be,1),v,t);
    gel(org,2) = polcoef_i(gel(Be,2),v,t);
    gel(org,3) = gen_0;
  }
  return gc_GEN(av,PtSimplify_shallow(org));
}

GEN
BranchesAbove(GEN f, GEN U, GEN K, long t, long a)
{
  /* Format branch: SerData, ramif index, pol describing field of def, root of U in field of def, U, origin */
  pari_sp av = avma;
  GEN fU,BU,x0,A,b,xB,B;
  ulong n,i,j;
  if(U==NULL || typ(U)==t_INFINITY)
  { /* x = oo */
    xB = mkoo();
    fU = RgX_recip_shallow(f);
    BU = Branches0(fU,t,K,NULL,a,0);
    if(gequal0(BU)) return gc_const(av,gen_0);
    n = lg(BU);
    for(i=1;i<n;i++)
    {
      B = gel(BU,i);
      BranchSimplify(B,K,t);
      b = cgetg(7,t_VEC);
      for(j=1;j<=3;j++) gel(b,j) = gel(B,j);
      gmael(b,1,1) = ginv(gmael(b,1,1));
      gel(b,4) = xB;
      gel(b,5) = gen_0;
      gel(b,6) = BranchOrigin(gel(b,1));
      gel(BU,i) = b;
    }
  }
  else
  {
    if(typ(U)==t_VEC)
    {
      A = gel(U,1);
      x0 = gel(U,2);
      U = charpoly(x0,gvar(f));
    }
    else
    {
      x0 = RootRed(U,K);
      A = gel(x0,1);
      x0 = gel(x0,2);
      if(gequal0(A))
        U = deg1pol(gen_1,gneg(x0),gvar(f));
      else
      {
        U = gcopy(U);
        setvarn(U,gvar(f));
      }
    }
    fU = RgX_Rg_translate(f,x0);
    BU = Branches0(fU,t,K,A,a,0);
    if(gequal0(BU)) return gc_const(av,gen_0);
    n = lg(BU);
    for(i=1;i<n;i++)
    {
      B = gel(BU,i);
      BranchSimplify(B,K,t);
      b = cgetg(7,t_VEC);
      for(j=1;j<=3;j++) gel(b,j) = gel(B,j);
      xB = gel(b,4) = ExtApply(x0,a,gel(B,4));
      gmael(b,1,1) = gadd(gmael(b,1,1),xB);
      gel(b,5) = U;
      gel(b,6) = BranchOrigin(gel(b,1));
      gel(BU,i) = b;
    }
  }
  return gc_GEN(av,BU);
}

GEN
BranchGetOrg(GEN B)
{
  if(lg(B)==7) return gel(B,6);
  return BranchOrigin(gel(B,1));
}

GEN
IndexBranchesSortByDegree_shallow(GEN I, GEN B)
{ /* Not memory-clean */
  ulong n,i;
  GEN ij,A,D,I1;
  n = lg(I);
  D = cgetg(n,t_VEC); /* Degrees */
  for(i=1;i<n;i++)
  {
    ij = gel(I,i);
    A = gmael4(B,ij[1],2,ij[2],3);
    gel(D,i) = gequal0(A) ? gen_1 : stoi(degpol(A));
  }
  D = indexsort(D);
  I1 = cgetg(n,t_VEC);
  for(i=1;i<n;i++)
    gel(I1,i) = gel(I,D[i]);
  return I1;
}

/* Integral closure */

static void
FnsMultideg(GEN F, GEN den, long x, long y, long* px, long* py)
{
  GEN f;
  ulong n,i;
  long dx,dy,d;
  if(den)
  {
    dx = poldegree(den,x);
    dy = poldegree(den,y);
  }
  else dx = dy = 0;
  n = lg(F);
  for(i=1;i<n;i++)
  {
    f = gel(F,i);
    d = poldegree(f,x); dx = d>dx?d:dx;
    d = poldegree(f,y); dy = d>dy?d:dy;
  }
  *px = dx; *py = dy;
}

static GEN
EvalMatInit(GEN X, GEN Y, long dx, long dy)
{
  GEN M;
  long i;
  M = cgetg(dx+2,t_VEC);
  gel(M,1) = gpowers(Y,dy);
  for(i=1;i<=dx;i++)
    gel(M,i+1) = gmul(X,gel(M,i));
  return M;
}

static GEN
RgXY_RgM_eval(GEN f, GEN M, long x, long y, GEN X, GEN Y)
{
  pari_sp av = avma;
  GEN c,ev;
  long dx,dy,Mx,My,i,j;
  Mx = lg(M)-2;
  My = lg(gel(M,1))-2;
  dx = poldegree(f,x);
  dy = poldegree(f,y);
  if(dx>Mx || dy>My)
  {
    printf("Out of M\n");
    ev = gsubst(gsubst(f,y,Y),x,X);
    return gc_upto(av,ev);
  }
  ev = gen_0;
  for(i=0;i<=dx;i++)
  {
    c = polcoef(f,i,x);
    dy = poldegree(c,y);
    for(j=0;j<=dy;j++)
      ev = gadd(ev,gmul(polcoef(c,j,y),gmael(M,i+1,j+1)));
  }
  return gc_upto(av,ev);
}

static GEN
FnsBranchSers(GEN B, GEN F, GEN den, long e, long* pprec, int diff, GEN der, long x, long y, long t)
{ /* Assumes F is a vector of K(x)[y] and den in K[x,y].
     Returns series of the f/den (or f, if den=NULL) along B for f in F.
     If diff, multiplies by dx.
     If deriv!=NULL, must be a t_VECSMALL. 0 = Id, 1 = d/dt, 2 = dlog/dt, -1 = d/dx, -2 = dlog/dx.
     Initially, B expanded at prec O(t^e).
     If pprec is set, increase e if needed and returns series up to O(t^pprec).
     Otherwise, directly return series (but then prec is less predictable). */
  pari_sp av = avma;
  GEN dF,Bx,Mx,Fx,denx,fx,Dx;
  long dx,dy,n,i,prec;
  int failed;
  denx = Dx = NULL;
  n = lg(F);
  if(n==1) return cgetg(1,t_VEC);
  dF = denominator_v(F,x);
  if(!gequal1(dF))
  {
    if(DEBUGLEVEL>3) pari_printf("FnsBranchMat: detected denom %Ps\n",dF);
    F = gmul(F,dF); /* Clear denom */
    den = den ? gmul(den,dF) : dF;
  }
  /* Now F has entries in K[x,y]. */
  Fx = cgetg(n,t_VEC);
  FnsMultideg(F,den,x,y,&dx,&dy);
  for(failed=0;;) /* Loop until enough accuracy */
  {
    if(DEBUGLEVEL>3) printf("FnsBranchSers: exp prec %lu\n",e);
    Bx = BranchExpand(gel(B,1),e);
    Mx = EvalMatInit(gel(Bx,1),gel(Bx,2),dx,dy);
    if(den)
    { /* Eval den; if 0, increase e and restart */
      denx = RgXY_RgM_eval(den,Mx,x,y,gel(Bx,1),gel(Bx,2));
      if(gequal0(denx))
      {
        e <<= 1;
        continue;
      }
      denx = ginv(denx); /* 1/den(t) */
    }
    if(diff || der)
      Dx = deriv(gel(Bx,1),t); /* dx(t)/dt */
    for(i=1;i<n;i++) /* Eval F */
    {
      fx = RgXY_RgM_eval(gel(F,i),Mx,x,y,gel(Bx,1),gel(Bx,2));
      if(den)
        fx = gmul(fx,denx);
      if(der)
      {
        switch(der[i])
        {
          case 1:
            fx = deriv(fx,t);
            if(diff)
              fx = gmul(fx,Dx);
            break;
          case 2:
            if(gequal0(fx))
              failed = 1;
            else
            {
              fx = gdiv(deriv(fx,t),fx);
              if(diff)
                fx = gmul(fx,Dx);
            }
            break;
          case -1:
            fx = deriv(fx,t);
            if(!diff)
              fx = gdiv(fx,Dx);
            break;
          case -2:
            if(gequal0(fx))
              failed = 1;
            else
              fx = gdiv(deriv(fx,t),diff?fx:gmul(fx,Dx));
            break;
          default:
            if(diff)
              fx = gmul(fx,Dx);
        }
      }
      else
      {
        if(diff)
          fx = gmul(fx,Dx);
      }
      if(typ(fx)!=t_SER)
      {
        if(gequal0(fx))
        {
          gel(Fx,i) = zeroser(t,pprec?*pprec:e);
          continue;
        }
        if(pprec)
        {
          prec = *pprec - gval(fx,t);
          if(prec<0) prec = 0;
        }
        else prec = e;
        if(prec<1)
          prec = 1;
        fx = gtoser_prec(fx,t,prec);
      }
      gel(Fx,i) = fx;
    }
    if(failed)
    {
      e <<= 1;
      failed = 0;
      continue;
    }
    prec = serprec(Fx,t);
    if(pprec && prec<*pprec) /* Do we have a precision target, and have we missed it? */
      e += *pprec - prec;
    else
      break;
  }
  return gc_GEN(av,Fx);
}

/* TODO debug */
GEN
gpFnsBranchSers(GEN B, GEN F, GEN den, long e, long pprec, long diff, GEN der, long x, long y, long t)
{
  return FnsBranchSers(B, F, den, e, &pprec, diff, der,  x, y, t);
}

static GEN
Sers2Mat(GEN F, long v, long prec, ulong d, long t, long a)
{ /* Not mem clean */
  long i,j,k,n;
  GEN M,c;
  n = lg(F);
  if(n==1)
    return cgetg(1,t_MAT);
  /* Coefs start at t^v and known to O(t^prec) */
  if(v>prec) v=prec; /* Don't create t_COLs of negative size below */
  /* Need prec-v coefs: from t^v to t^(prec-1) */
  M = cgetg(n,t_MAT);
  for(j=1;j<n;j++)
  {
    gel(M,j) = cgetg(1+d*(prec-v),t_COL);
    for(i=v;i<prec;i++)
    {
      c = polcoef_i(gel(F,j),i,t);
      if(d>1)
      {
        c = lift0(c,a);
        for(k=0;k<d;k++)
          gcoeff(M,d*(i-v)+k+1,j) = polcoef(c,k,a);
      }
      else
        gcoeff(M,i-v+1,j) = c;
    }
  }
  return M;
}

static GEN
FnsBranchMat(GEN B, GEN F, GEN den, long e, long* pprec, int diff, GEN deriv, long x, long y, long t, long a)
{ /* Assumes F is a vector of K(x)[y] and den in K[x,y].
     Returns matrix of coefs of the f/den (or f, if den=NULL) along B for f in F.
     Initially, B expanded at prec O(t^e).
     If pprec is set, increase e if needed and returns coefs exactly up to O(t^pprec).
     Otherwise, directly return coefs (but then prec is less predictable). */
  pari_sp av = avma;
  long v,prec;
  if(lg(F)==1)
    return cgetg(1,t_MAT);
  F = FnsBranchSers(B,F,den,e,pprec,diff,deriv,x,y,t);
  v = gval(F,t);
  prec = pprec ? *pprec : serprec(F,t); /* If precision target, truncate */
  return gc_GEN(av,Sers2Mat(F,v,prec,BranchGetDeg(B),t,a));
}

GEN
CrvIntClosure1(GEN y1, long n, GEN U, GEN BU, long x, long y, long t, long a)
{
  pari_sp av = avma;
  ulong d,i,j,k,nB,r,m,mk;
  GEN L,Lr,MB,M,Mk,X,K,den,den1;
  long prec = 0;
  d = degpol(U);
  L = cgetg(n+1,t_VEC);
  Lr = cgetg(d*(n-1)+2,t_VEC);
  X = d>1 ? gpowers(pol_x(x),d-1) : NULL;
  nB = lg(BU);
  MB = cgetg(nB,t_VEC);
  gel(L,1) = den = den1 = gen_1;
  for(r=1;r<n;r++)
  {
    gel(L,r+1) = gmul(y1,gel(L,r));
    for(;;)
    {
      for(j=1;j<=r;j++)
      {
        gel(Lr,j) = gel(L,j);
        for(i=1;i<d;i++)
          gel(Lr,i*r+j) = gmul(gel(L,j),gel(X,i+1));
      }
      gel(Lr,d*r+1) = gel(L,r+1);
      setlg(Lr,d*r+2);
      den1 = gmul(den,U);
      m = 1;
      for(k=1;k<nB;k++)
      {
        gel(MB,k) = Mk = FnsBranchMat(gel(BU,k),Lr,den1,2,&prec,0,NULL,x,y,t,a);
        m += lg(gel(Mk,1))-1;
      }
      /* vconcat */
      M = cgetg(d*r+2,t_MAT);
      for(j=1;j<d*r+2;j++)
        gel(M,j) = cgetg(m,t_COL);
      m = 0;
      for(k=1;k<nB;k++)
      {
        Mk = gel(MB,k);
        mk = lg(gel(Mk,1))-1;
        for(j=1;j<d*r+2;j++)
        {
          for(i=1;i<=mk;i++)
            gcoeff(M,m+i,j) = gcoeff(Mk,i,j);
        }
        m += mk;
      }
      K = ker(M);
      if(lg(K)==1) break;
      K = gel(K,1);
      gel(L,r+1) = RgV_RgC_mul(Lr,K);
      for(j=1;j<=r;j++)
        gel(L,j) = gmul(gel(L,j),U);
      den = den1;
    }
  }
  L = mkvec2(L,den);
  return gc_GEN(av,L);
}

GEN
CrvIntClosure(GEN f, GEN B, long x, long y, long t, long a)
{
  pari_sp av = avma;
  GEN lf,y1,args,OCloc,OC,M,col,c,dens,dens1;
  long dy,nB,i,j,k,drop;
  GEN worker,done;
  long workid,pending;
  struct pari_mt pt;
  dy = poldegree(f,y);
  lf = polcoef(f,dy,y);
  y1 = pol_x(y);
  if(poldegree(lf,x))
    y1 = gmul(lf,y1);
  nB = lg(B)-1;
  if(nB==1)
  {
    OC = cgetg(4,t_VEC);
    gel(OC,1) = gpowers(y1,dy-1);
    gel(OC,2) = pol_1(x);
    gel(OC,3) = matid(dy);
    return gc_upto(av,OC);
  }
  args = cgetg(9,t_VEC);
  gel(args,1) = y1;
  gel(args,2) = stoi(dy);
  gel(args,5) = stoi(x);
  gel(args,6) = stoi(y);
  gel(args,7) = stoi(t);
  gel(args,8) = stoi(a);
  worker = strtofunction("_CrvIntClosure_worker");
  OCloc = cgetg(nB,t_VEC);
  mt_queue_start_lim(&pt,worker,nB-1);
  for(k=1;k<nB||pending;k++)
  {
    if(k<nB)
    {
      gel(args,3) = gmael(B,k,1);
      gel(args,4) = gmael(B,k,2);
      mt_queue_submit(&pt,k,args);
    }
    else
      mt_queue_submit(&pt,k,NULL);
    done = mt_queue_get(&pt,&workid,&pending);
    if(done) gel(OCloc,workid) = done;
  }
  mt_queue_end(&pt);
  if(DEBUGLEVEL>1) printf("CrvIntegralClosure: Got local integral closures\n");
  /* Drop trivial local OC */
  drop = 0;
  for(k=1;k<nB;k++)
  {
    if(gequal1(gmael(OCloc,k,2)))
      drop++;
    else
      gel(OCloc,k-drop) = gel(OCloc,k);
  }
  nB -= drop;
  setlg(OCloc,nB);
  if(nB==1)
  {
    OC = cgetg(4,t_VEC);
    gel(OC,1) = gpowers(y1,dy-1);
    gel(OC,2) = pol_1(x);
    gel(OC,3) = matid(dy);
    return gc_upto(av,OC);
  }
  if(nB==2)
  {
    OC = gmael(OCloc,1,1);
    dens = gmael(OCloc,1,2);
  }
  else
  {
    /* HNF */
    if(DEBUGLEVEL>1) printf("CrvIntegralClosure: HNF\n");
    dens = cgetg(nB,t_VEC);
    for(k=1;k<nB;k++)
      gel(dens,k) = gmael(OCloc,k,2);
    dens1 = cgetg(nB,t_VEC);
    for(k=1;k<nB;k++)
      gel(dens1,k) = gen_1;
    for(k=1;k<nB;k++)
    {
      for(j=1;j<nB;j++)
      {
        if(j==k) continue;
        gel(dens1,j) = gmul(gel(dens1,j),gel(dens,k));
      }
    }
    M = cgetg((nB-1)*dy+1,t_MAT);
    for(k=1;k<nB;k++)
    {
      for(j=1;j<=dy;j++)
      {
        c = gmael3(OCloc,k,1,j);
        col = gel(M,j+(k-1)*dy) = cgetg(dy+1,t_COL);
        for(i=1;i<=dy;i++)
          gel(col,i) = gmul(polcoef(c,i-1,y),gel(dens1,k));
      }
    }
    M = hnf(M);
    OC = RgV_RgM_mul(pol_x_powers(dy,y),M);
    dens = gmul(gel(dens1,1),gel(dens,1)); /* Total denom */
  }
  for(j=1;j<=dy;j++) /* Drop Q-content */
    gel(OC,j) = Q_primpart(gel(OC,j));
  M = cgetg(dy+1,t_MAT); /* Transition matrix power_basis(y) -> OC */
  for(j=1;j<=dy;j++)
  {
    gel(M,j) = col = cgetg(dy+1,t_COL);
    for(i=0;i<dy;i++)
      gel(col,i+1) = polcoef(gel(OC,j),i,y);
  }
  M = gmul(ginv(M),dens);
  OC = mkvec3(OC,dens,M);
  return gc_GEN(av,OC);
}

/* Differentials */

GEN
Branch_PolarMat_diff_old(GEN B, GEN D, GEN den, long m, long x, long y, long t, long a)
{ /* TODO simplify */
  pari_sp av = avma;
  GEN Bx,Mx,Dx,denx,M;
  long n,d,dx,dy,prec,v,e,me,vd,k;
  n = lg(D);
  if(n==1) return cgetg(1,t_MAT);
  d = BranchGetDeg(B);
  FnsMultideg(D,den,x,y,&dx,&dy);
  Dx = cgetg(n,t_VEC);
  for(prec=2;;)
  {
    Bx = BranchExpand(gel(B,1),prec);
    e = poldegree(gel(Bx,1),t);
    me = m+1-e;
    Mx = EvalMatInit(gel(Bx,1),gel(Bx,2),dx,dy);
    denx = RgXY_RgM_eval(den,Mx,x,y,gel(Bx,1),gel(Bx,2));
    if(gequal0(denx))
    {
      prec += 10;
      continue;
    }
    for(k=1;k<n;k++)
      gel(Dx,k) = RgXY_RgM_eval(gel(D,k),Mx,x,y,gel(Bx,1),gel(Bx,2));
    v = serprec(Dx,t); // Prec numerator
    if(v<LONG_MAX)
    {
      vd = gval(denx,t);
      v = minss(serprec(denx,t),v+vd)-vd;
      v += e-1-vd; // Total prec
    }
    if(v<me)
    {
      prec += me-v;
      continue;
    }
    Dx = gmul(Dx,ginv(denx));
    v = serprec(Dx,t);
    if(v>=me)
      break;
    prec += me-v;
  }
  v = gval(Dx,t);
  M = Sers2Mat(Dx,v,me,d,t,a);
  return gc_GEN(av,M);
}

static GEN
Crv_RegularDifferentials(GEN f, GEN fy, GEN SB, long x, long y, long t, long a)
{
  pari_sp av = avma;
  GEN H,W,L,P;
  long i,j,k,dx,dy,nB,nW,nH,prec0=0;
  int in;
  dx = degpol(f); dy = poldegree(f,y);
  H = ConvexHullEqn(RgXY_Support(f));
  nH = lg(H);
  W = cgetg((dx-1)*(dy-1)+1,t_VEC); /* {x^(i-1)*y^(j-1) | (i,j) strict inside H} */
  nW = 1;
  for(j=1;j<dx;j++)
  {
    for(i=1;i<dy;i++)
    {
      in = 1;
      for(k=1;k<nH;k++)
      {
        L = gel(H,k);
        if(L[1]*i+L[2]*j<=L[3])
        {
          in = 0;
          break;
        }
      }
      if(in)
        gel(W,nW++) = gmul(pol_xn(j-1,x),pol_xn(i-1,y));
    }
  }
  if(DEBUGLEVEL>1) printf("RegularDifferentials: %lu differentials strictly in convex hull of support\n",nW-1);
  setlg(W,nW);
  nB = lg(SB);
  for(i=1;i<nB;i++)
  {
    P = FnsBranchMat(gel(SB,i),W,fy,2,&prec0,1,NULL,x,y,t,a);
    //P = Branch_PolarMat_diff(gel(SB,i),W,fy,0,x,y,t,a);
    P = ker(P);
    nW = lg(P);
    if(DEBUGLEVEL>1) printf("RegularDifferentials: Branch %lu -> g drops to %lu\n",i,nW-1);
    W = RgV_RgM_mul(W,P);
    if(nW==1) break;
  }
  return gc_upto(av,W);
}

/* CrvInit */

static GEN
CrvInit_K(GEN f, GEN* pK, long* px, long* py, GEN* pVars)
{
  GEN vf,fi,c,cmod,K,p,Kdata,Kpol,pc,reason_other;
  long x,y;
  long m,n,i,j,nvf;
  if(typ(f)!=t_POL)
    pari_err_TYPE("curve equation",f);
  *pVars = vf = variables_vecsmall(f);
  nvf = lg(vf);
  if(nvf<3)
    pari_err(e_MISC,"Too few variables");
  *px = x = vf[1]; *py = y = vf[2];
  p = Kdata = Kpol = reason_other = NULL;
  K = *pK;
  if(K)
  {
    switch(typ(K))
    {
    case t_INT:
    case t_FRAC:
      p = Kdata = gen_0; /* Q */
      break;
    case t_POLMOD:
      p = gen_0; /* number field */
      Kpol = gel(K,1);
      Kdata = nfinit(Kpol,DEFAULTPREC);
      break;
    case t_INTMOD:
      p = gel(K,1); Kdata = gen_0; /* Fp */
      break;
    case t_FFELT:
      Kdata = K; p = FF_p(K); /* Fq */
      break;
    case t_VEC:
      if(lg(K)==3)
      { /* Internal encoding, TODO check */
        p = gel(K,1);
        Kdata = gel(K,2);
        break;
      }
      p = gen_0;
      Kpol = get_nfpol(K,&Kdata); /* nfinit struct */
      if(Kpol) break;
    default:
      pari_err(e_MISC,"Ground field not understood");
    };
  }
  /* First pass: get p and Kdata and check consistency */
  m = lg(f);
  for(i=2;i<m;i++)
  {
    fi = gel(f,i);
    n = poldegree(fi,y);
    for(j=0;j<=n;j++)
    {
      c = polcoef(fi,j,y);
      switch(typ(c))
      {
      case t_INT:
        break;
      case t_FRAC:
        if(p && !gequal1(gcdii(p,gel(c,2))))
          pari_err(e_MISC,"Rational coefficient incompatible with characteristic");
        break;
      case t_POLMOD:
        if(p && !gequal0(p))
          pari_err_IMPL("handling infinite fields of positive characteristic");
        cmod = gel(c,1);
        if(Kpol && !gequal(Kpol,cmod))
          pari_err(e_MISC,"Inconsistent coefficients");
        if(lg(variables_vecsmall(gel(c,2)))>2)
        {
          Kdata = gen_m1; // Other
          reason_other = NULL; // Sure other -> no justification
          break;
        }
        if(Kpol==NULL || (reason_other && gvar(reason_other) == gvar(cmod)))
        {
          Kpol = cmod;
          Kdata = nfinit(cmod,DEFAULTPREC);
          reason_other = NULL;
        }
        break;
      case t_POL:
        if(p && !gequal0(p))
          pari_err_IMPL("handling infinite fields of positive characteristic");
        if(lg(variables_vecsmall(c))>2)
        {
          Kdata = gen_m1; // Other
          reason_other = NULL; // Sure other -> no justification
          break;
        }
        if(!Kpol || gvar(Kpol)!=gvar(c))
        {
          Kdata = gen_m1; // Other
          reason_other = c;
        }
        break;
      case t_INTMOD:
        pc = gel(c,1);
        if(p)
        {
          if(!gequal(p,pc))
            pari_err(e_MISC,"Inconsistent characteristic");
        }
        else p = pc;
        break;
      case t_FFELT:
        pc = FF_p(c);
        if(p)
        {
          if(!gequal(p,pc))
            pari_err(e_MISC,"Inconsistent characteristic");
        }
        else p = pc;
        if(Kdata)
        {
          if(!FF_samefield(Kdata,c))
            pari_err(e_MISC,"Inconsistent coefficients");
        }
        else Kdata = c;
        break;
      default:
        pari_err(e_MISC,"Coefficient not understood");
      };
    }
  }
  /* Second pass: p,Kdata known, harmonise coefs */
  if(p==NULL) p = gen_0;
  if(!gequal0(p))
  {
    f = gmodulo(f,p);
    if(Kdata && Kdata != gen_0)
      Kdata = FF_primroot(Kdata,NULL); /* Ensure primroot */
  }
  if(Kdata==NULL) Kdata = gen_0;
  if(Kpol)
    f = gmodulo(f,Kpol);
  *pK = mkvec2(p,Kdata);
  return f;
}

static GEN
Crv_oo_reg(GEN f, GEN K, ulong d, long x, long y, long a)
{
  pari_sp av = avma;
  GEN res,f0,fa,P;
  ulong i,nfa,m;
  res = cgetg(d+1,t_VEC);
  f0 = cgetg(d+2,t_VEC);
  for(i=0;i<=d;i++)
    gel(f0,i+1) = polcoef(polcoef(f,i,x),d-i,y);
  f0 = gtopoly(f0,y);
  fa = poldegree(f0,y) ? AlgExtend(K,NULL,a,f0,y) : cgetg(1,t_VEC);
  nfa = lg(fa);
  for(i=m=1;i<nfa;i++)
  {
    P = mkvec3(gen_1,gmael(fa,i,2),gen_0);
    if(!PtIsSing(f,P))
      gel(res,m++) = P;
  }
  if(gequal0(polcoef(polcoef(f,0,x),d,y)))
  {
    P = mkvec3(gen_0,gen_1,gen_0);
    if(!PtIsSing(f,P))
      gel(res,m++) = P;
  }
  setlg(res,m);
  return gc_GEN(av,res);
}

/* Format Crv: [f,K,[x,y,t,a],Branches,indices_sing_branches,OC,W1,deg,reg_oo] */

void
check_crv(GEN C)
{
  if(typ(C)==t_INT && !signe(C))
    pari_err_TYPE("Undefined curve [failed crvinit]",C);
  if(typ(C)!=t_VEC || lg(C)!=10)
    pari_err_TYPE("check_crv [please apply crvinit()]",C);
  if(typ(gel(C,1))!=t_POL)
    pari_err_TYPE("check_crv [please apply crvinit()]",gel(C,1));
  if(typ(gel(C,2))!=t_VEC || lg(gel(C,2))!=3)
    pari_err_TYPE("check_crv [please apply crvinit()]",gel(C,2));
  if(typ(gmael(C,2,1))!=t_INT)
    pari_err_TYPE("check_crv [please apply crvinit()]",gmael(C,2,1));
  if(typ(gel(C,3))!=t_VECSMALL || lg(gel(C,3))!=5)
    pari_err_TYPE("check_crv [please apply crvinit()]",gel(C,3));
  if(typ(gel(C,4))!=t_VEC)
    pari_err_TYPE("check_crv [please apply crvinit()]",gel(C,4));
  if(typ(gel(C,5))!=t_VEC)
    pari_err_TYPE("check_crv [please apply crvinit()]",gel(C,5));
  if(typ(gel(C,6))!=t_VEC || lg(gel(C,6))!=4)
    pari_err_TYPE("check_crv [please apply crvinit()]",gel(C,6));
  if(typ(gel(C,8))!=t_INT)
    pari_err_TYPE("check_crv [please apply crvinit()]",gel(C,8));
  if(typ(gel(C,9))!=t_VEC)
    pari_err_TYPE("check_crv [please apply crvinit()]",gel(C,9));
}

/* Format of branch: [SerData, ramif index, field of def, root of U in field of def, U, origin] */
void
check_crv_branch(GEN B)
{
  if(typ(B)!=t_VEC || lg(B)!=7)
    pari_err_TYPE("check_crv_branch",B);
  if(typ(gel(B,1))!=t_VEC || lg(gel(B,1))!=4)
    pari_err_TYPE("check_crv_branch",gel(B,1));
  if(typ(gel(B,2))!=t_INT)
    pari_err_TYPE("check_crv_branch",gel(B,2));
  if(!gequal0(gel(B,5)) && typ(gel(B,5))!=t_POL)
    pari_err_TYPE("check_crv_branch",gel(B,5));
  long n = lg(gel(B,6));
  if(typ(gel(B,6))!=t_VEC || n<3 || n>4)
    pari_err_TYPE("check_crv_branch",gel(B,6));
}

void
check_crv_pt(GEN P)
{
  long t = typ(P);
  if(t==t_INT) return;
  if(t!=t_VEC)
    pari_err_TYPE("check_crv_pt",P);
  long n = lg(P);
  if(n>4)
    check_crv_branch(P);
  if(n<3)
    pari_err_TYPE("check_crv_pt",P);
}

void
check_crv_div(GEN D)
{
  if(typ(D)!=t_MAT || lg(D)!=3)
    pari_err_TYPE("check_crv_div",D);
  long n = nbrows(D), i;
  for(i=1;i<n;i++)
  {
    check_crv_pt(gcoeff(D,i,1));
    if(typ(gcoeff(D,i,2))!=t_INT)
      pari_err_TYPE("check_crv_div_coef",gcoeff(D,i,2));
  }
}

/* TODO check geom integral */

GEN
CrvInit(GEN f, long t, long a, GEN K)
{ /* TODO: have defaults for t and a? */
  pari_sp av = avma;
  long x,y;
  GEN vars,fy,D,B,BD,faD,lf,falf,faDi,vC,C,BS,BSB,ij,WC,BDi,Bmin;
  ulong nD,nS,n,i,j,d,dB,dBmin,nBDi;
  if(DEBUGLEVEL>2) printf("CrvInit: Checks\n");
  f = CrvInit_K(f,&K,&x,&y,&vars);
  if(DEBUGLEVEL>2) pari_printf("CrvInit: detected x=%Ps,y=%Ps, K=%Ps, new f=%Ps\n",pol_x(x),pol_x(y),K,f);
  if(varncmp(y,t)>=0)
    pari_err_PRIORITY("crvinit",pol_x(t),"<=",y);
  if(varncmp(t,a)>=0)
    pari_err_PRIORITY("crvinit",pol_x(a),"<=",t);
  n = lg(vars);
  for(i=3;i<n;i++)
  {
    if(varncmp(a,vars[i])>=0)
      pari_err_PRIORITY("crvinit",pol_x(vars[i]),"<=",a);
  }
  C = cgetg(10,t_VEC);
  gel(C,1) = f;
  gel(C,2) = K;
  gel(C,3) = vC = cgetg(5,t_VECSMALL);
  vC[1] = x; vC[2] = y; vC[3] = t; vC[4] = a;
  if(DEBUGLEVEL>2) printf("CrvInit: Disc\n");
  if(CrvK_is_Q(K))
    D = ZXY_disc(f,2);
  else
    D = poldisc0(f,y);
  if(gequal0(D))
    return gc_const(av,gen_0);
  if(!polisirreducible(f))
    return gc_const(av,gen_0); // TODO check abs irred
 if(poldegree(D,x))
 {
  D = ggcd(D,RgX_deriv(D));
   faD = Kfactor(K,D,x); /* Factor disc_y f(x,y) */
 }
 else faD = famat_triv();
  /* Take lc_y(f) into account */
  lf = polcoef(f,poldegree(f,y),y);
  if(poldegree(lf,x)>0)
  {
    falf = Kfactor(K,lf,x);
    faD = famat_reduce(famat_mul(faD,falf));
  }
  nD = lg(gel(faD,1)); /* # factors */
  if(DEBUGLEVEL>3) pari_printf("CrvInit: faD=%Ps\n%lu factors\n",faD,nD-1);
  if(DEBUGLEVEL>2) printf("CrvInit: Branches above interesting values of x\n");
  gel(C,4) = BD = cgetg(nD+1,t_VEC); /* vector of [U,BU] where U=irr factor of disc and BU=branches above U(x)=0 */
  /* Format of branch: [SerData, ramif index, field of def, root of U in field of def, U, origin] */
  n = 0;
  for(i=1;i<nD;i++)
  {
    faDi = gcoeff(faD,i,1);
    if(DEBUGLEVEL>3) pari_printf("CrvInit: Branches above %Ps = 0\n",faDi);
    gel(BD,i) = cgetg(3,t_VEC);
    gmael(BD,i,1) = gcopy(faDi);
    setvarn(faDi,a);
    gmael(BD,i,2) = B = BranchesAbove(f,faDi,K,t,a);
    if(gequal0(B)) return gc_const(av,gen_0);
    n += lg(B)-1;
  }
  if(DEBUGLEVEL>3) printf("CrvInit: Branches above oo\n");
  gel(BD,nD) = cgetg(3,t_VEC); /* Final entry in BD: [0,Branches above x=oo] */
  gmael(BD,nD,1) = gen_0;
  gmael(BD,nD,2) = B = BranchesAbove(f,NULL,K,t,a); /* Branches above x=oo */
  if(gequal0(B)) return gc_const(av,gen_0);
  n += lg(B)+1;
  if(DEBUGLEVEL>2) printf("CrvInit: Integral closure\n");
  gel(C,6) = CrvIntClosure(f,BD,x,y,t,a);
  if(DEBUGLEVEL>2) printf("CrvInit: Singular branches\n");
  BS = cgetg(n,t_VEC); /* Vec of [i,j] such that branch BD[i][j] is singular, plus one branch of small degree for CrvGetAnyBranch */
  for(nS=i=1,dBmin=0,Bmin=NULL;i<=nD;i++)
  {
    BDi = gmael(BD,i,2);
    nBDi = lg(BDi);
    for(j=1;j<nBDi;j++)
    {
      B = gel(BDi,j);
      dB = BranchGetDeg(B);
      if(dBmin==0 || dB<dBmin)
      {
        Bmin = mkvecsmall2(i,j);
        dBmin = dB;
      }
      if(PtIsSing(f,BranchGetOrg(B)))
        gel(BS,nS++) = mkvecsmall2(i,j);
    }
  }
  gel(BS,nS) = Bmin;
  setlg(BS,nS);
  gel(C,5) = BS;
  BS = IndexBranchesSortByDegree_shallow(BS,BD); // TODO reuse degrees read while searching for dBmin
  if(DEBUGLEVEL>2) printf("CrvInit: Regular differentials\n");
  BSB = cgetg(nS,t_VEC); /* Same as BS, but with actual branches instead of indices (needed to get holo diffs, eventually discarded) */
  for(i=1;i<nS;i++)
  {
    ij = gel(BS,i);
    gel(BSB,i) = gmael3(BD,ij[1],2,ij[2]);
  }
  setlg(gel(C,5),nS+1);
  fy = deriv(f,y);
  WC = Crv_RegularDifferentials(f,fy,BSB,x,y,t,a);
  gel(C,7) = mkvec2(WC,fy);
  if(DEBUGLEVEL>2) printf("CrvInit: Regular points at oo\n");
  setlg(vars,3);
  d = RgX_totaldegree_vars(f,vars);
  gel(C,8) = utoi(d);
  if(DEBUGLEVEL>3) printf("CrvInit: Degree %lu\n",d);
  gel(C,9) = Crv_oo_reg(f,K,d,x,y,a);
  return gc_GEN(av,C);
}

GEN
CrvGetEqn(GEN C)
{
  return gel(C,1);
}

GEN
CrvGetK(GEN C)
{
  return gel(C,2);
}

GEN
CrvGetp(GEN C)
{
  return gmael(C,2,1);
}

GEN
CrvGetq(GEN C)
{
  return CrvK_get_q(CrvGetK(C));
}

static long
CrvGetVarx(GEN C)
{
  return gel(C,3)[1];
}

static long
CrvGetVary(GEN C)
{
  return gel(C,3)[2];
}

/*static long
CrvGetVart(GEN C)
{
  return gel(C,3)[3];
}*/

static long
CrvGetVara(GEN C)
{
  return gel(C,3)[4];
}

GEN
CrvGetVars(GEN C)
{
  return gel(C,3);
}

static void
CrvGetVarsxyta(GEN C, long* x, long* y, long* t, long* a)
{
  GEN v = gel(C,3);
  if(x) *x = v[1];
  if(y) *y = v[2];
  if(t) *t = v[3];
  if(a) *a = v[4];
}

static GEN
CrvGetXY(GEN C)
{
  long x,y;
  CrvGetVarsxyta(C,&x,&y,NULL,NULL);
  return mkvec2(pol_x(x),pol_x(y));
}

static GEN
CrvGetxy(GEN C)
{
  GEN v = gel(C,3);
  return mkvecsmall2(v[1],v[2]);
}

static long
CrvGetDegy(GEN C)
{
  return poldegree(CrvGetEqn(C),CrvGetVary(C));
}

GEN
CrvGetKnownBranches(GEN C)
{
  return gel(C,4);
}

static GEN
CrvGetKnownBranches_vec(GEN C, GEN* pU)
{
  GEN B,VB,Ui,Bi;
  ulong nB,i,m,nBi,j;
  if(pU)
    *pU = NULL;
  B = CrvGetKnownBranches(C);
  nB = lg(B);
  for(i=m=1;i<nB;i++)
    m += lg(gmael(B,i,2))-1;
  VB = cgetg(m,t_VEC);
  for(i=m=1;i<nB;i++)
  {
    if(i<nB-1 && pU)
    {
      Ui = gmael(B,i,1);
      *pU = *pU ? gmul(*pU,Ui) : Ui;
    }
    Bi = gmael(B,i,2);
    nBi = lg(Bi);
    for(j=1;j<nBi;j++)
      gel(VB,m++) = gel(Bi,j);
  }
  return VB;
}

GEN
CrvGetSingBranches(GEN C)
{
  return gel(C,5);
}

GEN
CrvGetSingBranch(GEN C, GEN N)
{
  GEN B,BS,ij;
  long b;
  b = itos(N);
  BS = CrvGetSingBranches(C);
  B = CrvGetKnownBranches(C);
  if(b<=0 || b>=lg(BS)-1)
      pari_err_DOMAIN("","singular branch index","",NULL,N);
  ij = gel(BS,b);
  return gmael3(B,ij[1],2,ij[2]);
}

long
CrvFindSingBranch(GEN C, GEN B)
{
  GEN S,I,R;
  long n,i;
  S = CrvGetSingBranches(C);
  R = CrvGetKnownBranches(C);
  n = lg(S);
  for(i=1;i<n-1;i++)
  {
    I = gel(S,i);
    if(gequal(gmael3(R,I[1],2,I[2]),B))
      return i;
  }
  return 0;
}

static GEN
CrvGetAnyBranch(GEN C, long* prec, long* deg)
{
  GEN B;
  long dB;
  B = CrvGetSingBranches(C);
  B = gel(B,lg(B)-1);
  B = gmael4(C,4,B[1],2,B[2]);
  dB = BranchGetDeg(B);
  if(deg)
    *deg = dB;
  if(prec)
    *prec = (*prec+dB-1)/dB;
  return B;
}

static GEN
CrvGetAnyPt(GEN C)
{
  return CrvGetAnyBranch(C,NULL,NULL);
}

GEN
CrvGetO(GEN C)
{
  return gel(C,6);
}

GEN
CrvGetDiffs(GEN C)
{
  return gel(C,7);
}

long
CrvGetg(GEN C)
{
  return lg(gmael(C,7,1))-1;
}

long
crvgenus(GEN C)
{
  check_crv(C);
  return CrvGetg(C);
}

ulong
CrvGetdeg(GEN C)
{
  return itou(gel(C,8));
}

static GEN
CrvGetRegOO(GEN C)
{
  return gel(C,9);
}

long
CrvCheckPt(GEN C, GEN P)
{
  GEN f = CrvGetEqn(C);
  if(!PtIsOnCrv(f,P))
    return 0;
  return PtIsSing(f,P)?-1:1;
}

long
crvcheckpt(GEN C, GEN P)
{
  check_crv(C);
  check_crv_pt(P); // TODO no branches
  return CrvCheckPt(C,P);
}

void
check_crv_fn(GEN C, GEN f)
{
  GEN K;
  long x,y,a,v;
  switch(typ(f))
  {
    case t_INT:
    case t_FRAC:
      return;
    case t_INTMOD:
      if(gequal(CrvGetp(C),gel(f,1)))
        return;
      break;
    case t_FFELT:
      K = gel(CrvGetK(C),2);
      if(typ(K)==t_FFELT && FF_samefield(f,K))
        return;
      break;
    case t_POLMOD:
      K = checknf_i(gel(CrvGetK(C),2));
      if(K==NULL)
        break;
      if(gequal(gel(f,1),nf_get_pol(K)))
      {
        check_crv_fn(C,gel(f,2));
        return;
      }
      break;
    case t_RFRAC:
      check_crv_fn(C,gel(f,1));
      check_crv_fn(C,gel(f,2));
      return;
    case t_POL:
      CrvGetVarsxyta(C,&x,&y,NULL,&a);
      v = varn(f);
      if(v==x || v==y || ((K=checknf_i(gel(CrvGetK(C),2))) && v==nf_get_varn(K)))
      {
        long d = degpol(f), i;
        for(i=0;i<d;i++)
          check_crv_fn(C,gel(f,i+2));
        return;
      }
  }
  pari_err_TYPE("check_crv_fn",f);
}

GEN
FnNormalise(GEN C, GEN f)
{
  pari_sp av = avma;
  GEN f1,eqn,T;
  long x,y,t;
  CrvGetVarsxyta(C,&x,&y,&t,NULL);
  T = pol_x(t);
  f1 = gsubst(f,x,T);
  if(gvar(f1)!=y)
  {
    set_avma(av);
    return f;
  }
  eqn = gsubst(CrvGetEqn(C),x,T);
  f1 = gmodulo(f1,eqn);
  f1 = gsubst(gel(f1,2),t,pol_x(x));
  return gc_upto(av,f1);
}

void
check_crv_P_d(GEN C, GEN p, ulong d)
{
  check_crv(C);
  if(d==0)
    pari_err_DOMAIN("charcharpoly","d","=",gen_0,gen_0);
  switch(CrvK_GetType(CrvGetK(C),NULL))
  {
    case FIELD_Q:
      if(p)
      {
        if(typ(p)==t_INT)
          return;
        pari_err_TYPE("crvcharpoly",p);
      }
      else
        pari_err_DOMAIN("crvcharpoly","P","=",gen_0,gen_0);
    case FIELD_NF:
      if(p)
      {
        checkprid(p);
        return;
      }
      else
        pari_err_DOMAIN("crvcharpoly","P","=",gen_0,gen_0);
    case FIELD_Fp:
    case FIELD_Fq:
      if(p)
        pari_err_DOMAIN("crvcharpoly","P","!=",gen_0,p);
      return;
    default:
      pari_err_DOMAIN("crvcharpoly","K","!=",strtoGENstr("finite field or a number field"),CrvGetK(C));
  }
}

static GEN
CrvGetBranchesAboveU(GEN C, GEN U)
{ /* Shallow, and not memory-clean */
  GEN BC;
  ulong nBC,i;
  long t,a;
  if(U==NULL)
    U = gen_0;
  BC = CrvGetKnownBranches(C);
  nBC = lg(BC);
  for(i=1;i<nBC;i++)
  {
    if(gequal(gmael(BC,i,1),U))
      return gmael(BC,i,2);
  }
  CrvGetVarsxyta(C,NULL,NULL,&t,&a);
  U = gcopy(U); setvarn(U,a);
  return BranchesAbove(CrvGetEqn(C),U,CrvGetK(C),t,a);
}

static void
CheckRegRatPt(GEN C, GEN P)
{
  pari_sp av = avma;
  GEN f;
  long l,i,a;
  l = lg(P);
  if(l<3||l>4)
    pari_err(e_MISC,"Point format %Ps not understood",P);
  if(l==4)
  { /* Dehomogenize */
    for(i=1;i<4;i++)
    {
      if(!gequal0(gel(P,i)))
      {
        P = gdiv(P,gel(P,i));
        break;
      }
    }
  }
  a = CrvGetVara(C);
  for(i=1;i<l;i++)
  {
    if(IsReallyAlgExt(gel(P,i),a))
      pari_err(e_MISC,"The point %Ps is not rational",P);
  }
  f = CrvGetEqn(C);
  if(!PtIsOnCrv(f,P))
    pari_err(e_MISC,"The point %Ps is not on this curve",P);
  if(PtIsSing(f,P))
    pari_err(e_MISC,"The point %Ps is singular, please specify a branch number",P);
  set_avma(av);
}

/* Print */

long BranchDeg(GEN B)
{
  GEN A;
  A = gel(B,3);
  return gequal0(A) ? 1 : degpol(A);
}

long PtDeg(GEN C, GEN P)
{
  pari_sp av = avma;
  GEN K,x,y,u,Mx,My,fa;
  ulong nfa,i;
  long a,v,d;
  if(typ(P)==t_INT) /* Sing branch number */
    P = CrvGetSingBranch(C,P);
  if(lg(P)==7) /* Sing branch */
    return BranchDeg(P);
  /* Actual point */
  K = CrvGetK(C);
  a = CrvGetVara(C);
  if(lg(P)==4)
  {
    if(gequal0(gel(P,3)))
    {
      y = gen_0;
      x = gequal0(gel(P,2)) ? gen_0 : gdiv(gel(P,1),gel(P,2));
    }
    else
    {
      u = gel(P,3);
      if(gequal(u,gen_1))
      {
        x = gel(P,1); y = gel(P,2);
      }
      else
      {
        u = ginv(u);
        x = gmul(gel(P,1),u); y = gmul(gel(P,2),u);
      }
    }
  }
  else
    x = gel(P,1); y = gel(P,2);
  if(IsAlgExt(x,a))
  {
    Mx = minpoly(x,a);
    if(IsReallyAlgExt(y,a))
    {
      v = fetch_var_higher();
      //My = charpoly(y,v); TODO bug?
      My = deg1pol(gen_1,gneg(gel(y,2)),v);
      My = polresultant0(My,gel(y,1),a,0);
      fa = AlgFactor(K,Mx,My,v); /* Find minpoly of yP over K(a) */
      nfa = lg(fa);
      for(i=1;i<=nfa;i++)
      {
        if(i==nfa)
          pari_err_BUG("PtDeg");
        My = lift0(gel(fa,i),a);
        if(gequal0(gsubst(gsubst(My,a,x),v,y)))
          break;
      }
      d = degpol(Mx)*degpol(My);
      delete_var();
      return gc_long(av,d);
    }
    return gc_long(av,degpol(Mx));
  }
  else
  {
    if(IsReallyAlgExt(y,a))
    {
      My = minpoly(y,a);
      return gc_long(av,degpol(My));
    }
  }
  return gc_long(av,1);
}

static GEN
PtGetDefPol(GEN P, long a)
{
  GEN x,A,Ax;
  ulong n,i;
  n = lg(P);
  for(A=NULL,i=1;i<n;i++)
  {
    x = gel(P,i);
    if(IsAlgExt(x,a))
    {
      Ax = gel(x,1);
      if(A)
      {
        if(!gequal(A,Ax))
          pari_err(e_MISC,"Inconsistent moduli in point coordinates");
      }
      else
        A = Ax;
    }
  }
  return A?A:gen_0;
}

/*unused
static GEN
PtOrBranchGetDefPol(GEN C, GEN P)
{
  if(typ(P)==t_INT)
    P = CrvGetSingBranch(C,P);
  if(lg(P)>4)
    return BranchGetDefPol(P);
  return PtGetDefPol(P,CrvGetVara(C));
}*/

void
PointPrint(GEN P, long a)
{
  pari_sp av = avma;
  GEN A;
  P = PtSimplify_shallow(gcopy(P));
  A = PtGetDefPol(P,a);
  if(!gequal0(A))
    pari_printf("%Ps, where %Ps = 0",liftall(P),liftall(A));
  else
    pari_printf("%Ps",liftall(P));
  set_avma(av);
}

void
BranchPrint(GEN B, long n, GEN x, GEN y, long a, long e)
{
  pari_sp av = avma;
  GEN Bx,P,A;
  Bx = liftall(BranchExpand(gel(B,1),e));
  P = liftall(BranchGetOrg(B));
  A = liftall(BranchGetDefPol(B));
  if(n)
  {
    if(degree(A)>1)
      pari_printf("Singular branch #%ld over %Ps given by %Ps = %Ps, %Ps = %Ps, where %Ps = 0\n",n,P,x,gel(Bx,1),y,gel(Bx,2),A);
    else
      pari_printf("Singular branch #%ld over %Ps given by %Ps = %Ps, %Ps = %Ps\n",n,P,x,gel(Bx,1),y,gel(Bx,2));
  }
  else
  {
    if(degree(A)>1)
      pari_printf("Branch over %Ps given by %Ps = %Ps, %Ps = %Ps, where %Ps = 0\n",P,x,gel(Bx,1),y,gel(Bx,2),A);
    else
      pari_printf("Branch over %Ps given by %Ps = %Ps, %Ps = %Ps\n",P,x,gel(Bx,1),y,gel(Bx,2));
  }
  set_avma(av);
}

long
DivDeg(GEN C, GEN D)
{
  long n,i,d;
  check_crv(C); // TODO check D
  n = lg(gel(D,1));
  for(d=0,i=1;i<n;i++)
    d += itos(gcoeff(D,i,2)) * PtDeg(C,gcoeff(D,i,1));
  return d;
}

long
crvdivdeg(GEN C, GEN D)
{
  check_crv(C); //FIXME checked twice
  check_crv_div(D);
  return DivDeg(C,D);
}

void
DivPrint(GEN C, GEN D, long e)
{
  pari_sp av = avma;
  GEN N,P,B,x,y;
  ulong n,i,j;
  long vx,vy,a;
  check_crv(C); // TODO check D
  CrvGetVarsxyta(C,&vx,&vy,NULL,&a);
  x = pol_x(vx); y = pol_x(vy);
  n = lg(gel(D,1));
  printf("Divisor of degree %ld:\n",DivDeg(C,D));
  for(i=1;i<n;i++)
  {
    N = gcoeff(D,i,2);
    if(gequal0(N))
      continue;
    pari_printf("%Ps * ",N);
    P = gcoeff(D,i,1);
    if(typ(P)==t_INT)
    {
      B = CrvGetSingBranch(C,P);
      BranchPrint(B,itos(P),x,y,a,e);
      continue;
    }
    if(typ(gel(P,1))==t_VEC)
    {
      B = P;
      j = CrvFindSingBranch(C,B);
      BranchPrint(B,j,x,y,a,e);
      continue;
    }
    PointPrint(P,a);
    printf("\n");
  }
  set_avma(av);
}

void
crvdivprint(GEN C, GEN D, long e)
{
  check_crv(C);
  check_crv_div(D);
  DivPrint(C,D,e);
}

GEN
Crv_x010(GEN f)
{ /* Assumes P=[0:1:0] is on f=0 and smooth, returns x(P) */
  pari_sp av = avma;
  long d,x,y;
  GEN v,a0,a1;
  v = variables_vecsmall(f);
  x = v[1]; y = v[2];
  setlg(v,3); /* First two vars */
  d = RgX_totaldegree_vars(f,v);
  x = v[1]; y = v[2];
  a1 = polcoef(polcoef(f,1,x),d-1,y);
  if(gequal0(a1))
  {
    set_avma(av);
    return mkoo();
  }
  a0 = polcoef(polcoef(f,0,x),d-1,y);
  return gc_upto(av,gdiv(gneg(a0),a1));
}

void
CrvPrint(GEN C, long e)
{
  pari_sp av = avma;
  GEN f,K,p,Kdata,S,B,ij,nf,x,y,regoo,P;
  ulong nS,nregoo,g,d,i;
  long vx,vy,a;
  check_crv(C);
  f = liftall(CrvGetEqn(C));
  K = CrvGetK(C);
  CrvGetVarsxyta(C,&vx,&vy,NULL,&a);
  x = pol_x(vx); y = pol_x(vy);
  d = CrvGetdeg(C);
  g = CrvGetg(C);
  S = CrvGetSingBranches(C);
  B = CrvGetKnownBranches(C);
  regoo = CrvGetRegOO(C);
  nS = lg(S)-1;
  nregoo = lg(regoo);
  pari_printf("Plane curve of degree %lu defined by %Ps = 0",d,f);
  switch(CrvK_GetType(K,&Kdata))
  {
    case FIELD_Q:
      printf(" over Q");
      break;
    case FIELD_NF:
      Kdata = get_nfpol(Kdata,&nf);
      pari_printf(" over Q(%Ps), where %Ps = 0",pol_x(varn(Kdata)),Kdata);
      break;
    case FIELD_Fp:
      pari_printf(" over F%Ps",Kdata);
      break;
    case FIELD_Fq:
      p = FF_p(Kdata);
      Kdata = FF_mod(Kdata);
      pari_printf(" over F%Ps(%Ps), where %Ps = 0",p,pol_x(varn(Kdata)),Kdata);
      break;
    default:
      break;
  }
  printf("\n\nGenus %lu\n\n",g);
  if(nregoo>1)
  {
    printf("Regular points at infinity:\n");
    for(i=1;i<nregoo;i++)
    {
      P = gel(regoo,i);
      PointPrint(P,a);
      if(gequal0(gel(P,1))) /* (0:1:0) */
        pari_printf(" (above x = %Ps)",Crv_x010(f));
      printf("\n");
    }
  }
  else
    printf("No regular points at infinity\n");
  printf("\n");
  if(nS>1)
  {
    printf("Singular branches:\n");
    for(i=1;i<nS;i++)
    {
      printf("%lu: ",i);
      ij = gel(S,i);
      BranchPrint(gmael3(B,ij[1],2,ij[2]),0,x,y,a,e);
    }
  }
  else
    printf("No singularities\n");
  set_avma(av);
}

/* Equality of pts and branches (under various forms) */

GEN
PtUx(GEN f, GEN P, long x, long a)
{
  pari_sp av = avma;
  GEN xP;
  if(lg(P)==4)
  {
    if(gequal0(gel(P,3)))
    {
      if(gequal0(gel(P,1)))
        xP = Crv_x010(f);
      else
        return gen_0;
    }
    else
      xP = gdiv(gel(P,1),gel(P,3));
  }
  else
    xP = gel(P,1);
  return gc_upto(av,RelMinPoly(xP,x,a));
}

int
PtEq(GEN C, GEN P, GEN Q)
{
  pari_sp av = avma;
  GEN K,xP,yP,zP,xQ,yQ,zQ,MxP,fa,MyP;
  ulong nfa,i;
  long a,v;
  int res;
  if(typ(P)==t_INT)
    P = CrvGetSingBranch(C,P);
  if(typ(Q)==t_INT)
    Q = CrvGetSingBranch(C,Q);
  if(gidentical(P,Q))
    return 1;
  if(lg(P)>4)
  { /* P branch */
    if(lg(Q)>4)
      return 0; /* P,Q, distinct branches */
    return PtEq(C,BranchOrigin(gel(P,1)),Q); /* P branch, Q pt */
  }
  if(lg(Q)>4) /* Q branch, P pt */
    return PtEq(C,P,BranchOrigin(gel(Q,1)));
  K = CrvGetK(C);
  a = CrvGetVara(C);
  if(lg(P)==4)
  { /* P homog */
    if(lg(Q)==4) /* P,Q homog */
    {
      if(gequal0(gel(P,3)))
      { /* P,Q homog, P at oo */
        if(gequal0(gel(Q,3)))
        { /* P,Q both at oo */
          if(gequal0(gel(P,2)))
            return gequal0(gel(Q,2));
          /* P of the form [x:1:0], Q at oo */
          if(gequal0(gel(Q,2)))
            return 0; /* P=[x:1:0], Q=[1:0:0] */
          /* P,Q both of the form [x:1:0] */
          zP = gdiv(gel(P,1),gel(P,2));
          zQ = gdiv(gel(Q,1),gel(Q,2));
          if(IsReallyAlgExt(zP,a))
          {
            v = fetch_var_higher();
            zP = minpoly(zP,v);
            res = gequal0(gsubst(zP,v,zQ));
            delete_var();
            return gc_int(av,res);
          }
          else
            return gc_int(av,gequal(zP,zQ));
        }
        else
          return gc_int(av,0);
      }
      else
      { /* P,Q homog, P not at oo */
        if(gequal0(gel(Q,3)))
          return 0;
        else
        {
          zP = ginv(gel(P,3));
          P = mkvec2(gmul(gel(P,1),zP),gmul(gel(P,2),zP));
          zQ = ginv(gel(Q,3));
          Q = mkvec2(gmul(gel(Q,1),zQ),gmul(gel(Q,2),zQ));
        }
      }
    }
    else
    { /* P homog, Q affine */
      if(gequal0(gel(P,3)))
        return gc_int(av,0);
      zP = ginv(gel(P,3));
      P = mkvec2(gmul(gel(P,1),zP),gmul(gel(P,2),zP));
    }
  } /* Now P affine */
  xP = gel(P,1); yP = gel(P,2);
  if(lg(Q)==4)
  {
    if(gequal0(gel(Q,3)))
      return 0; /* Q at oo */
    xQ = gdiv(gel(Q,1),gel(Q,3)); yQ = gdiv(gel(Q,2),gel(Q,3));
  }
  else
  {
    xQ = gel(Q,1); yQ = gel(Q,2);
  }
  /* Now P,Q affine */
  if(IsAlgExt(xP,a))
  {
    MxP = minpoly(xP,a);
    //pari_printf("MxP=%Ps\n");
    if(!gequal0(gsubst(MxP,a,xQ)))
      return gc_int(av,0); /* xP and xQ are not K-conjugate */
    if(IsAlgExt(yP,a))
    {
      v = fetch_var_higher();
      //My = charpoly(yP,v); TODO bug?
      MyP = deg1pol(gen_1,gneg(gel(yP,2)),v);
      MyP = polresultant0(MyP,gel(yP,1),a,0);
      fa = AlgFactor(K,MxP,MyP,v); /* Find mipoly of yP over K(a) */
      nfa = lg(fa);
      for(i=1;i<nfa;i++)
      {
        MyP = lift0(gel(fa,i),a);
        if(gequal0(gsubst(gsubst(MyP,a,xP),v,yP)))
          break;
      }
      res = gequal0(gsubst(gsubst(MyP,a,xQ),v,yQ));
      delete_var();
      return gc_int(av,res);
    }
    else
      return gc_int(av,gequal(yP,yQ));
  }
  else
  {
    if(!gequal(xP,xQ))
      return gc_int(av,0);
    if(IsReallyAlgExt(yP,a))
    {
      MyP = minpoly(yP,a);
      return gc_int(av,gequal0(gsubst(MyP,a,yQ)));
    }
    else
      return gc_int(av,gequal(yP,yQ));
  }
}

static long
FindPt(GEN C, GEN V, GEN P, long nmax)
{ /* if P=V[i] for some i<nmax, returns i; otherwise, returns 0 */
  long i;
  nmax = nmax ? nmax : lg(V);
  for(i=1;i<nmax;i++)
  {
    if(PtEq(C,gel(V,i),P))
      return i;
  }
  return 0;
}

static ulong
FindBranchOfOrigin(GEN C, GEN B, GEN P)
{
  ulong n,i;
  n = lg(B);
  for(i=1;i<n;i++)
  {
    if(PtEq(C,P,BranchGetOrg(gel(B,i))))
      return i;
  }
  pari_err_BUG("FindBranchOfOrigin");
  return 0;
}

GEN
Pt2Branch(GEN C, GEN P)
{
  /* Not mem-clean */
  GEN F,U,B;
  ulong b;
  long x,a;
  if(typ(P)==t_INT) /* Singular branch index */
    return CrvGetSingBranch(C,P);
  if(typ(gel(P,1))==t_VEC) /* Already a branch */
    return P;
  F = CrvGetEqn(C);
  if(!PtIsOnCrv(F,P))
    pari_err(e_MISC,"This point is not on this curve");
  if(PtIsSing(F,P))
    pari_err(e_MISC,"This point is singular; please specify a singular branch index instead");
  CrvGetVarsxyta(C,&x,NULL,NULL,&a);
  U = PtUx(F,P,x,a);
  B = CrvGetBranchesAboveU(C,U); //TODO! Faster: centre y too
  b = FindBranchOfOrigin(C,B,P);
  return gel(B,b);
}

static GEN
CrvGetBranchesAboveSingPt(GEN C, GEN P)
{ /* /!\ Not stack-clean, not gerepile-safe */
  GEN BK,BS,B,b,ij;
  ulong nS,i,j;
  BK = CrvGetKnownBranches(C);
  BS = CrvGetSingBranches(C);
  nS = lg(BS)-1; // -1 because last BS = branch of small deg
  B = cgetg(nS,t_VEC);
  for(i=j=1;i<nS;i++)
  {
    ij = gel(BS,i);
    b = gmael3(BK,ij[1],2,ij[2]);
    if(PtEq(C,P,BranchGetOrg(b)))
      gel(B,j++) = b;
  }
  setlg(B,j);
  return B;
}

GEN
crvbranchesabove(GEN C, GEN X)
{
  pari_sp av = avma;
  long n;
  check_crv(C);
  switch(typ(X))
  {
    case t_INFINITY:
      return gc_GEN(av,CrvGetBranchesAboveU(C,NULL));
    case t_POL:
      return gc_GEN(av,CrvGetBranchesAboveU(C,X));
    case t_VEC:
      check_crv_pt(X); // TODO restrict no branches
      n = CrvCheckPt(C,X);
      if(n==0)
        pari_err(e_MISC,"This point is not on the curve");
      if(n==1)
        return gc_GEN(av,mkvec(Pt2Branch(C,X)));
      return gc_GEN(av,CrvGetBranchesAboveSingPt(C,X));
  }
  pari_err_TYPE("CrvBranchesAbove",X);
  return NULL;
}

static void
CrvParam(GEN C, GEN B, GEN* pU, GEN* pV, long* pu, long* pv)
{ /* Not stack-clean. Return U(x), V(y) such that U^u*V^v is a uniformiser. */
  GEN Bx,y0;
  long p,q,x,y,t,a;

  CrvGetVarsxyta(C,&x,&y,&t,&a);

  B = Pt2Branch(C,B);

  Bx = BranchExpand(gel(B,1),1);
  p = poldegree(gel(Bx,1),t);
  *pU = p<0 ? pol_x(x) : BranchGetU(B); /* in K(x), valuation p */

  Bx = gel(Bx,2);
  q = gval(Bx,t);
  if(q==0)
  {
      y0 = polcoef(Bx,0,t);
      Bx = gsub(Bx,y0);
      q = gval(Bx,t);
      *pV = IsAlgExt(y0,a) ? minpoly(y0,y) : deg1pol(gen_1,gneg(y0),y);
  }
  else
    *pV = pol_x(y);

  cbezout(q,p,pv,pu);
  return;
}

GEN
crvparam(GEN C, GEN P)
{ /* TODO branches should contain p, q, and minpoly of x, y */
  pari_sp av = avma;
  GEN U,V,W;
  long u,v;
  check_crv(C);
  check_crv_pt(P);
  CrvParam(C,P,&U,&V,&u,&v);
  W = gmul(gpowgs(U,u),gpowgs(V,v));
  return gc_upto(av,W);
}

GEN
crvfnexpansion(GEN C, GEN f, GEN P, long n, GEN w)
{ /* TODO use specialised expansion code when user supplies uniformiser? */
  pari_sp av = avma;
  GEN B,U,V,Bt,xt,yt,Vt,Ut,wt,ft,fw;
  long u,v,p,e,x,y,t;
  check_crv(C);
  check_crv_pt(P);
  check_crv_fn(C,f);
  CrvGetVarsxyta(C,&x,&y,&t,NULL);
  B = Pt2Branch(C,P);
  f = FnNormalise(C,f);
  if(w)
  {
    check_crv_fn(C,w);
    w = FnNormalise(C,w);
  }
  else
    CrvParam(C,P,&U,&V,&u,&v);
  for(e=(n>2?n:2);;)
  {
    Bt = BranchExpand(gel(B,1),e);
    xt = gel(Bt,1); yt = gel(Bt,2);
    if(w)
      wt = gsubst(gsubst(w,y,yt),x,xt);
    else
    {
      Vt = gsubst(V,y,yt);
      if(gequal0(Vt))
      {
        e <<= 1;
        continue;
      }
      Ut = gsubst(U,x,xt);
      wt = gmul(gpowgs(Ut,u),gpowgs(Vt,v));
    }
    p = serprec(wt,t);
    if(p<2)
    {
      e <<= 1;
      continue;
    }
    if(w && gval(wt,t)!=1)
      pari_err(e_MISC,"Not a uniformiser");
    if(typ(wt)!=t_SER)
      wt = gtoser_prec(wt,t,e);
    wt = serreverse(wt);
    ft = gsubst(gsubst(f,y,yt),x,xt);
    fw = gsubst(ft,t,wt);
    p = serprec(fw,t);
    if(p>=n)
    {
      fw = sertoser(fw,n-gval(fw,t));
      return gerepilecopy(av,fw);
    }
    e += n-p;
  }
}

/* Elementary divisor arithmetic */

static GEN
Div2Mat(GEN D)
{ /* /!\ Not stack clean, shallow. */
  return typ(D)==t_VEC ? gtomat(D) : D;
}

static GEN
Div2MatCopy(GEN D)
{
  return typ(D)==t_VEC ? gtomat(D) : gcopy(D);
}

static GEN
Pt2Div(GEN P)
{ /* /!\ Not stack clean, shallow. */
  GEN D,c;
  D = cgetg(3,t_MAT);
  c = gel(D,1) = cgetg(2,t_COL);
  gel(c,1) = P;
  c = gel(D,2) = cgetg(2,t_COL);
  gel(c,1) = gen_1;
  return D;
}

GEN
DivZerosPoles(GEN D)
{ /* Expresses D as E1-E2, Ei effective */
  pari_sp av = avma;
  GEN P,v,vi,D1,D2;
  ulong n,i,i1,i2;
  D = Div2Mat(D);
  P = gel(D,1);
  v = gel(D,2);
  n = lg(P);
  D1 = cgetg(3,t_MAT);
  D2 = cgetg(3,t_MAT);
  gel(D1,1) = cgetg(n,t_COL);
  gel(D1,2) = cgetg(n,t_COL);
  gel(D2,1) = cgetg(n,t_COL);
  gel(D2,2) = cgetg(n,t_COL);
  for(i=i1=i2=1;i<n;i++)
  {
    vi = gel(v,i);
    if(signe(vi)>0)
    {
      gcoeff(D1,i1,1) = gcoeff(D,i,1);
      gcoeff(D1,i1,2) = vi;
      i1++;
    }
    else
    {
      gcoeff(D2,i2,1) = gcoeff(D,i,1);
      gcoeff(D2,i2,2) = gneg(vi);
      i2++;
    }
  }
  setlg(gel(D1,1),i1);
  setlg(gel(D1,2),i1);
  setlg(gel(D2,1),i2);
  setlg(gel(D2,2),i2);
  return gc_GEN(av,mkvec2(D1,D2));
}

static void
famatD_remove0(GEN D, ulong n)
{
  ulong s,i;
  s = 0;
  for(i=1;i<n;i++)
  {
    if(gequal0(gcoeff(D,i,2)))
      s++;
    else
    {
      gcoeff(D,i-s,1) = gcoeff(D,i,1);
      gcoeff(D,i-s,2) = gcoeff(D,i,2);
    }
  }
  for(i=1;i<=2;i++)
    setlg(gel(D,i),n-s);
}

GEN
famatD_reduce(GEN C, GEN D)
{
  pari_sp av = avma;
  GEN P,v,R,Q,w;
  long n,i,j,m;
  D = Div2Mat(D);
  P = gel(D,1); v = gel(D,2);
  n = lg(P);
  R = cgetg(3,t_MAT);
  Q = gel(R,1) = cgetg(n,t_COL);
  w = gel(R,2) = cgetg(n,t_COL);
  for(m=i=1;i<n;i++)
  {
    j = FindPt(C,Q,gel(P,i),m);
    if(j)
      gel(w,j) = addii(gel(w,j),gel(v,i));
    else
    {
      gel(Q,m) = gcopy(gel(P,i));
      gel(w,m) = gcopy(gel(v,i));
      m++;
    }
  }
  famatD_remove0(R,m);
  return gc_GEN(av,R);
}

GEN
famatD_add(GEN C, GEN D1, GEN D2)
{
  pari_sp av = avma;
  GEN D;
  D = vconcat(Div2Mat(D1),Div2Mat(D2));
  return gc_upto(av,famatD_reduce(C,D));
}

GEN
famatD_sub(GEN C, GEN D1, GEN D2)
{
  pari_sp av = avma;
  GEN D;
  D = Div2MatCopy(D2);
  gel(D,2) = gneg(gel(D,2));
  D = vconcat(Div2Mat(D1),D);
  return gc_upto(av,famatD_reduce(C,D));
}

GEN
crvdivadd(GEN C, GEN D1, GEN D2)
{
  check_crv(C);
  check_crv_div(D1);
  check_crv_div(D2);
  return famatD_add(C,D1,D2);
}

GEN
crvdivsub(GEN C, GEN D1, GEN D2)
{
  check_crv(C);
  check_crv_div(D1);
  check_crv_div(D2);
  return famatD_sub(C,D1,D2);
}

GEN
famatD_shift(GEN D, GEN s)
{
  pari_sp av = avma;
  GEN D1,N;
  ulong l,i;
  D1 = Div2MatCopy(D);
  N = gel(D1,2);
  l = lg(N);
  for(i=1;i<l;i++)
    gel(N,i) = addii(gel(N,i),s);
  return gc_GEN(av,D1);
}

GEN
famatD_sup(GEN C, GEN D1, GEN D2)
{
  pari_sp av = avma;
  GEN D,P;
  ulong l1,l2,i,j,m;
  l1 = lg(gel(D1,1));
  l2 = lg(gel(D2,2));
  D = cgetg(3,t_MAT);
  gel(D,1) = cgetg(l1+l2-1,t_COL);
  gel(D,2) = cgetg(l1+l2-1,t_COL);
  for(i=1;i<l1;i++)
  {
    gcoeff(D,i,1) = gcoeff(D1,i,1);
    gcoeff(D,i,2) = gcoeff(D1,i,2);
  }
  for(m=l1,j=1;j<l2;j++)
  {
    P = gcoeff(D2,j,1);
    for(i=1;i<l1;i++)
    {
      if(PtEq(C,P,gcoeff(D1,i,1)))
      {
        gcoeff(D,i,2) = gmax(gcoeff(D1,i,2),gcoeff(D2,j,2));
        break;
      }
    }
    gcoeff(D,m,1) = P;
    gcoeff(D,m++,2) = gcoeff(D2,j,2);
  }
  setlg(gel(D,1),m);
  setlg(gel(D,2),m);
  return gc_GEN(av,D);
}

int
DivIsEffective(GEN D)
{
  long n,i;
  D = gel(D,2);
  n = lg(D);
  for(i=1;i<n;i++)
  {
    if(signe(gel(D,i))<0)
      return 0;
  }
  return 1;
}

void
CheckDivIsEffectiveDeg(GEN C, GEN D, long d)
{
  if(DivIsEffective(D)==0)
    pari_err(e_MISC,"Non-effective divisor");
  if(DivDeg(C,D)!=d)
    pari_err(e_MISC,"Incorrect divisor degree");
}

/* Riemann-Roch */

static void
FindRawBranch(GEN B, GEN BC, ulong* i, ulong* j)
{
  GEN Bk;
  ulong nC,nk,k,l;
  nC = lg(BC);
  for(k=1;k<nC;k++)
  {
    Bk = gmael(BC,k,2);
    nk = lg(Bk);
    for(l=1;l<nk;l++)
    {
      if(gequal(B,gel(Bk,l)))
      {
        *i = k; *j = l;
        return;
      }
    }
  }
  pari_err_BUG("FindRawBranch");
}

static ulong
RR_D0_FindU(GEN D0, ulong* n0, GEN U, GEN B, GEN C)
{ /* Finds U component in D0.
     If it does not exist, append it
     (if B given, assume that it is B; otherwise look for it in C[4],
     if still not found, compute it).
     Returns index of U component. */
  GEN DU,BC;
  ulong i,nC;
  long a,t;
  /* First, look if it is already in D0 */
  for(i=1;i<*n0;i++)
  {
    if(gequal(gmael(D0,i,1),U))
    {
      return i; /* Found */
    }
  }
  /* It was not already in D0, so we append it. */
  DU = gel(D0,(*n0)++) = cgetg(4,t_VEC);
  gel(DU,1) = U;
  if(B)
    gel(DU,2) = B; /* Given to us */
  else
  {
    gel(DU,2) = NULL; /* Mark not found */
    BC = CrvGetKnownBranches(C);
    nC = lg(BC);
    for(i=1;i<nC;i++)
    {
      if(gequal(gmael(BC,i,1),U))
      {
        gel(DU,2) = gmael(BC,i,2);
        break;
      }
    }
    if(gel(DU,2)==NULL)
    { /* Still not found -> compute it */
      CrvGetVarsxyta(C,NULL,NULL,&t,&a);
      U = gcopy(U); setvarn(U,a);
      gel(DU,2) = BranchesAbove(CrvGetEqn(C),U,CrvGetK(C),t,a);
      /* TODO catch Branch failure */
      /* TODO use CrvGetBranchesAbove? */
    }
  }
  gel(DU,3) = const_vecsmall(lg(gel(DU,2))-1,0);
  return *n0-1;
}

static void
RR_DivParse(GEN C, GEN D, GEN* D0, GEN* Doo)
{
  GEN f,BC,BS,P,U,ij;
  ulong nD,nBC,nS,n0,d,u,i,j,lP;
  long m,b,a,x;
  i=j=0; /* Prevent compiler freakout (FindRawBranch) */
  nD = lg(gel(D,1));
  f = CrvGetEqn(C);
  x = varn(f);
  a = CrvGetVara(C);
  BC = CrvGetKnownBranches(C);
  nBC = lg(BC)-1;
  BS = CrvGetSingBranches(C);
  nS = lg(BS)-1;
  *D0 = cgetg(nD,t_VEC); // Format: [U, Branches above U=0, mults D]
  n0 = 1;
  *Doo = gmael(BC,nBC,2);
  *Doo = mkvec2(*Doo,const_vecsmall(lg(*Doo)-1,0));
  for(d=1;d<nD;d++)
  {
    P = gcoeff(D,d,1);
    m = itos(gcoeff(D,d,2));
    if(m==0) continue;
    if(typ(P)==t_INT)
    { /* Singular branch number. We already know this branch. */
      b = itos(P);
      if(b<=0 || b>=nS)
        pari_err_DOMAIN("Riemann-Roch","singular branch index","",NULL,P);
      ij = gel(BS,b); i=ij[1]; j=ij[2]; /* TODO re-use other code to simplify */
      if(i==nBC)
      { /* Branch above x=oo */
        gel(*Doo,2)[j] = m;
      }
      else
      {
        u = RR_D0_FindU(*D0,&n0,gmael(BC,i,1),gmael(BC,i,2),C);
        gmael(*D0,u,3)[j] = m;
      }
      continue;
    }
    lP = lg(P);
    if(lP<=2 || lP==5 || lP==6 || lP>7)
      pari_err_TYPE("Riemann-Roch",P);
    if(lP==7)
    { /* Raw branch. We already know it. */
      if(DEBUGLEVEL>4) printf("Raw branch ");
      FindRawBranch(P,BC,&i,&j);
      if(DEBUGLEVEL>4) printf("found %lu %lu\n",i,j);
      if(i==nBC)
      { /* Branch above x=oo */
        gel(*Doo,2)[j] = m;
      }
      else
      {
        U = gmael(BC,i,1);
        u = RR_D0_FindU(*D0,&n0,U,gmael(BC,i,2),C);
        gmael(*D0,u,3)[j] = m;
      }
      continue;
    }
    /* Now P is an actual point */
    if(!PtIsOnCrv(f,P))
      pari_err(e_MISC,"The point %Ps is not on this curve",P);
    if(PtIsSing(f,P))
      pari_err(e_MISC,"The point %Ps is singular; specify a singular branch number instead",P); /* TODO be nice if there is only one possibility? */
    U = PtUx(f,P,x,a);
    if(gequal0(U))
    { // Find P in Boo
      j = FindBranchOfOrigin(C,gel(*Doo,1),P);
      gel(*Doo,2)[j] = m;
    }
    else
    {
      u = RR_D0_FindU(*D0,&n0,U,NULL,C);
      j = FindBranchOfOrigin(C,gmael(*D0,u,2),P);
      gmael(*D0,u,3)[j] = m;
    }
  }
  setlg(*D0,n0);
}

static GEN
RR_Initial_L(GEN OC, GEN X, ulong m)
{
  GEN L;
  ulong dy,i,j,k;
  dy = lg(OC)-1;
  L = cgetg(1+m*dy,t_VEC);
  k = 1;
  for(i=1;i<=dy;i++)
  {
    gel(L,k++) = gel(OC,i);
    for(j=1;j<m;j++,k++)
      gel(L,k) = gmul(gel(L,k-1),X);
  }
  return L;
}

/* TODO remove */
void printdiv1(GEN P, GEN V)
{
  ulong n,i;
  n = lg(P);
  for(i=1;i<n;i++)
  {
    pari_printf("%ld*%Ps, ",V[i],BranchGetOrg(gel(P,i)));
  }
  printf("\n");
}

GEN
CrvRR(GEN C, GEN D, long flag)
{
  pari_sp av = avma;
  GEN D0,Doo,OC,OCden,den,B,X,L,M;
  ulong n0,noo,dy,ni,w,w1,e,degden,dim,extra;
  ulong i,j,m,m0;
  long v,g,g2,d,prec;
  long x,y,t,a;
  CrvGetVarsxyta(C,&x,&y,&t,&a);
  D0=Doo=NULL;
  D = famatD_reduce(C,D);
  RR_DivParse(C,D,&D0,&Doo);
  if(DEBUGLEVEL>1) printf("Riemann-Roch: D parsed\n");
  n0 = lg(D0); /* Part above finite x */
  noo = lg(gel(Doo,1)); /* Part above x=oo */
  if(DEBUGLEVEL>3)
  {
    for(i=1;i<n0;i++) printdiv1(gmael(D0,i,2),gmael(D0,i,3));
    printdiv1(gel(Doo,1),gel(Doo,2));
  }
  OC = CrvGetO(C);
  OCden = gel(OC,2);
  OC = gel(OC,1);
  dy = lg(OC)-1;
  /* Find common denom */
  den = pol_1(x);
  for(i=1;i<n0;i++)
  {
    w = 0;
    ni = lg(gmael(D0,i,2));
    for(j=1;j<ni;j++)
    {
      e = itou(gmael4(D0,i,2,j,2));
      v = gmael(D0,i,3)[j];
      if(DEBUGLEVEL>3) printf("e=%lu v=%ld   ",e,v);
      if(v<0) continue;
      w1 = ceildivuu((ulong)v,e);
      if(w1>w) w = w1;
    }
    if(DEBUGLEVEL>3) printf(" --> w = %lu\n",w);
    if(w)
    {
      den = RgX_mul(den,gpowgs(gmael(D0,i,1),w));
      for(j=1;j<ni;j++)
        gmael(D0,i,3)[j] -= w * itou(gmael4(D0,i,2,j,2));
      if(DEBUGLEVEL>2) pari_printf("Riemann-Roch: Multiplicities become %Ps\n",gmael(D0,i,3));
    }
  }
  /* Update Doo and compute degree */
  degden = degpol(den);
  if(DEBUGLEVEL>1) printf("Riemann-Roch: Denominator of degree %lu\n",degden);
  d = 0;
  for(i=1;i<noo;i++)
  {
    B = gmael(Doo,1,i);
    e = BranchGetRamif(B);
    gel(Doo,2)[i] += degden * e;
    d += gel(Doo,2)[i] * BranchGetDeg(B);
  }
  /* Is deg(Doo) >= 2g-1 ? If not, increase it */
  g = CrvGetg(C);
  g2 = 2*g-1;
  extra = 0;
  if(d<g2)
  {
    extra = ceildivuu(g2-d,dy);
    d += dy * extra;
  }
  if(DEBUGLEVEL>1) printf("Riemann-Roch: extra = %lu\n",extra);
  dim = d+1-g;
  m0 = ceildivuu(dim,dy);
  X = pol_x(x);
  for(m=m0;;m=m?m<<1:1)
  {
    if(DEBUGLEVEL>2) printf("Riemann-Roch: m = %lu\n",m);
    L = RR_Initial_L(OC,X,m);
    for(i=1;i<noo;i++)
    {
      B = gmael(Doo,1,i);
      prec = -gel(Doo,2)[i]-extra*BranchGetRamif(B);
      M = FnsBranchMat(B,L,OCden,2,&prec,0,NULL,x,y,t,a);
      L = RgV_RgM_mul(L,ker(M));
    }
    if(DEBUGLEVEL>2) printf("Riemann-Roch: Got dim %ld out of %ld\n",lg(L)-1,dim);
    if(lg(L)==1+dim)
      break;
  }
  if(DEBUGLEVEL>3) pari_printf("Riemann-Roch: L = %Ps\n",L);
  if(extra)
  { /* Now back to initial Doo */
    for(i=1;i<noo;i++)
    {
      prec = -gel(Doo,2)[i];
      M = FnsBranchMat(gmael(Doo,1,i),L,OCden,2,&prec,0,NULL,x,y,t,a);
      L = RgV_RgM_mul(L,ker(M));
    }
  }
  if(DEBUGLEVEL>3) pari_printf("Riemann-Roch: Conditions at oo -> %Ps\n",L);
  /* Now impose conditions from D0 */
  for(i=1;i<n0;i++)
  {
    ni = lg(gmael(D0,i,2));
    for(j=1;j<ni;j++)
    {
      if(lg(L)==1) break;
      prec = -gmael(D0,i,3)[j];
      //printf("BranchMat\n");
      M = FnsBranchMat(gmael3(D0,i,2,j),L,OCden,2,&prec,0,NULL,x,y,t,a);
      //printf("Size M: %lu * %lu\n",lg(gel(M,1))-1,lg(M)-1);
      M = ker(M);
      //printf("Got ker\n");
      L = RgV_RgM_mul(L,M);
      //printf("Done\n");
    }
  }
  if(DEBUGLEVEL>3) pari_printf("Riemann-Roch: Finite conditions -> %Ps\n",L);
  /* Finally, remove content and divide by denominators */
  if(!CrvK_charact_positive(CrvGetK(C)))
    L = vec_Q_primpart(L);
  den = RgX_mul(den,OCden);
  if(flag)
    return gc_GEN(av,mkvec2(L,den));
  L = RgXYV_RgX_div(L,den,x,y,dy);
  return gc_upto(av,L);
}

GEN
crvRR(GEN C, GEN D)
{
  check_crv(C);
  check_crv_div(D);
  return CrvRR(C,D,0);
}

/* Divisors of functions and of forms */

static GEN
FnOnOC(GEN C, GEN f)
{ /* Assumes f = N(x,y)/D(x) normalised */
  pari_sp av = avma;
  GEN OCM,fden,F;
  long x,y;
  ulong d,i;
  CrvGetVarsxyta(C,&x,&y,NULL,NULL);
  d = poldegree(CrvGetEqn(C),y);
  OCM = gmael(C,6,3);
  if(typ(f)==t_RFRAC && gvar(f)==x)
  {
    fden = gel(f,2); /* D(x) */
    f = gel(f,1); /* N(x,y) in K[x,y], deg < d */
  }
  else
    fden = NULL;
  F = cgetg(d+1,t_COL);
  for(i=1;i<=d;i++)
    gel(F,i) = polcoef(f,i-1,y);
  F = RgM_RgC_mul(OCM,F);
  if(fden)
    F = gdiv(F,fden);
  return gc_upto(av,F);
}

GEN
CrvFnEval(GEN C, GEN f, GEN B)
{
  pari_sp av = avma;
  GEN n,d,Bx,nx,dx=NULL,res;
  long x,y,t;
  long m,v;
  CrvGetVarsxyta(C,&x,&y,&t,NULL);
  f = FnNormalise(C,f);
  B = Pt2Branch(C,B);
  if(typ(f)==t_RFRAC)
  {
    n = gel(f,1); d = gel(f,2);
  }
  else
  {
    n = f; d = NULL;
  }
  for(m=1;;m<<=1)
  {
    Bx = BranchExpand(gel(B,1),m);
    nx = gsubst(gsubst(n,x,gel(Bx,1)),y,gel(Bx,2));
    if(typ(nx)!=t_SER)
      nx = gtoser_prec(nx,t,1);
    v = valser(nx);
    if(d)
    {
      dx = gsubst(gsubst(d,x,gel(Bx,1)),y,gel(Bx,2));
      if(typ(dx)!=t_SER)
        dx = gtoser_prec(dx,t,1);
      if(gequal0(nx)&&gequal0(dx))
        continue; /* 0/0 indeterminate form */
      v -= valser(dx);
      if(gequal0(dx))
      {
        if(v<0)
          return gc_upto(av,mkoo());
        else continue; /* dx not accurate enough to decide */
      }
    }
    if(v>0)
      return gc_const(av,gen_0); /* O(t^positive) */
    if(gequal0(nx))
      continue; /* O(t^nonpositive) */
    if(v<0)
      return gc_upto(av,mkoo());
    res = gel(nx,2); /* Constant term */
    if(d)
      res = gdiv(res,gel(dx,2));
    return gc_upto(av,res);
  }
  return NULL;
}

GEN
crvfneval(GEN C, GEN f, GEN P)
{
  check_crv(C);
  check_crv_fn(C,f);
  check_crv_pt(P);
  return CrvFnEval(C,f,P);
}

long
BranchVal(GEN numf, GEN denf, GEN B, long x, long y, long t)
{ /* Not mem-clean */
  GEN U,BO,Bx,fx;
  ulong m;
  long v = 0; /* v(denf) */
  int vdone = 0; /* Marks whether v has been computed */
  if(gequal0(numf))
    return LONG_MAX;
  U = BranchGetU(B);
  BO = BranchGetOrg(B);
  if(lg(BO)==3)
  { /* Affine pt -> can do easy check */
    if(denf)
      v = gvaluation(denf,U) * BranchGetRamif(B);
    vdone = 1;
    if(!gequal0(gsubst(gsubst(numf,x,gel(BO,1)),y,gel(BO,2))))
      return -v;
  }
  for(m=1;;m<<=1)
  {
    Bx = BranchExpand(gel(B,1),m);
    fx = gsubst(gsubst(numf,x,gel(Bx,1)),y,gel(Bx,2));
    if(!gequal0(fx))
    { /* Done, but don't forget den */
      if(denf && vdone==0)
        v = gval(gsubst(denf,x,gel(Bx,1)),t);
      return gval(fx,t)-v;
    }
  }
}

long
BranchVal1(GEN C, GEN f, GEN B)
{
  pari_sp av = avma;
  GEN n,d;
  long x,y,t;
  B = Pt2Branch(C,B);
  f = FnNormalise(C,f);
  if(typ(f)==t_RFRAC)
  {
    n = gel(f,1); d = gel(f,2);
  }
  else
  {
    n = f; d = NULL;
  }
  CrvGetVarsxyta(C,&x,&y,&t,NULL);
  return gc_long(av,BranchVal(n,d,B,x,y,t));
}

GEN
crvfnord(GEN C, GEN f, GEN B)
{
  check_crv(C);
  check_crv_fn(C,f);
  check_crv_pt(B);
  long v = BranchVal1(C,f,B);
  return v==LONG_MAX?mkoo():stoi(v);
}

long
DiffVal(GEN C, GEN w, GEN B)
{
  pari_sp av = avma;
  B = Pt2Branch(C,B);
  long v = BranchVal1(C,w,B);
  if(v!=LONG_MAX)
    v += BranchGete(B)-1; /* TODO wild ramif? */
  return gc_long(av,v);
}

GEN
crvdifford(GEN C, GEN w, GEN B)
{
  check_crv(C);
  check_crv_fn(C,w);
  check_crv_pt(B);
  long v = DiffVal(C,w,B);
  return v==LONG_MAX?mkoo():stoi(v);
}

ulong
FnDeg(GEN C, GEN f, long normalise)
{
  pari_sp av = avma;
  GEN K,denf,numf,fa,U,BU,B;
  ulong nfa,nBU,i,j;
  long v,d;
  long x,y,t,a;
  d = 0;
  K = CrvGetK(C);
  CrvGetVarsxyta(C,&x,&y,&t,&a);
  if(normalise)
    f = FnNormalise(C,f);
  if(typ(f)==t_RFRAC)
  {
      denf = gel(f,2); numf = gel(f,1);
      fa = gel(Kfactor(K,denf,x),1); nfa = lg(fa);
  }
  else
  {
    denf = fa = NULL; numf = f; nfa = 1;
  }
  if(poldegree(f,x)==0 && poldegree(f,y)==0)
    return gc_long(av,0);
  for(i=0;i<nfa;i++)
  {
    U = i ? gel(fa,i) : gen_0;
    if(DEBUGLEVEL>2) pari_printf("FnDeg: Factor %lu/%lu (U=%Ps), getting branches\n",i,nfa-1,U);
    BU = CrvGetBranchesAboveU(C,U);
    if(gequal0(BU))
      pari_err(e_IMPL,"handling this curve in this characteristic");
    nBU = lg(BU);
    if(DEBUGLEVEL>2) pari_printf("FnDeg: %lu branches above U=%Ps, getting valuations\n",nBU-1,U);
    for(j=1;j<nBU;j++)
    {
      B = gel(BU,j);
      v = BranchVal(numf,denf,B,x,y,t);
      if(v<0)
        d += (-v)*BranchDeg(B);
    }
  }
  return gc_ulong(av,(ulong)d);
}

ulong
crvfndeg(GEN C, GEN f)
{
  check_crv(C);
  check_crv_fn(C,f);
  return FnDeg(C,f,1);
}


static GEN
FnDiv_along(GEN C, GEN numf, GEN denf, GEN R, ulong dy, GEN eqnC, GEN K, long x, long y, long t, long a)
{ /* f = numf(x,y)/den(x), check vals of f along R(x)=0 */
  GEN fa,D,DP,Dv,U,BU,B,P;
  ulong nfa,nD,i,nBU,j;
  long v;
  if(R)
  {
    fa = gel(Kfactor(K,denf,x),1); nfa = lg(fa);
  }
  else
  {
    fa = mkvec(gen_0); nfa = 2;
  }
  if(R) pari_printf("R = %Ps\n",R);
  D = cgetg(3,t_VEC);
  gel(D,1) = DP = cgetg(nfa*dy+1,t_COL);
  gel(D,2) = Dv = cgetg(nfa*dy+1,t_COL);
  nD = 1;
  for(i=1;i<nfa;i++)
  {
    U = gel(fa,i);
    if(DEBUGLEVEL>2) pari_printf("FnDiv: Factor %lu/%lu (U=%Ps), getting branches\n",i,nfa-1,U);
    BU = CrvGetBranchesAboveU(C,U);
    if(gequal0(BU))
      pari_err(e_IMPL,"handling this curve in this characteristic");
    nBU = lg(BU);
    if(DEBUGLEVEL>2) pari_printf("FnDiv: %lu branches above U=%Ps, getting valuations\n",nBU-1,U);
    for(j=1;j<nBU;j++)
    {
      B = gel(BU,j);
      v = BranchVal(numf,denf,B,x,y,t);
      if(v==0) continue;
      P = BranchGetOrg(B);
      gel(DP,nD) = PtIsSing(eqnC,P) ? B : P;
      gel(Dv,nD++) = stoi(v);
    }
  }
  setlg(DP,nD); setlg(Dv,nD);
  return D;
}

GEN
FnDiv2(GEN C, GEN f, long print)
{
  pari_sp av = avma;
  GEN f1,f2,num,den,D,DP,Dv,lc,skip,I;
  GEN eqnC,K;
  ulong dy,dlc,nD;
  ulong i,j;
  long x,y,t,a;
  eqnC = CrvGetEqn(C);
  K = CrvGetK(C);
  CrvGetVarsxyta(C,&x,&y,&t,&a);
  dy = poldegree(eqnC,y);
  f1 = FnNormalise(C,f);
  if(typ(f1)==t_RFRAC)
  {
    num = gel(f1,1); den = gel(f1,2);
  }
  else
  {
    num = f1; den = NULL;
  }
  /* Above x=oo */
  printf("Div2: oo\n");
  D = FnDiv_along(C,num,den,NULL,dy,eqnC,K,x,y,t,a);
  DP = gel(D,1);
  Dv = gel(D,2);
  /* Above lc(x) = 0 */
  lc = polcoef(eqnC,dy,y);
  dlc = poldegree(lc,x);
  if(dlc)
  {
  printf("Div2: lc\n");
    D = FnDiv_along(C,num,den,lc,dy,eqnC,K,x,y,t,a);
    skip = lc;
    DP = gconcat(DP,gel(D,1));
    Dv = gconcat(Dv,gel(D,2));
  }
  else skip = NULL;
  /* Other poles of f */
  if(den)
  {
  printf("Div2: poles\n");
    D = FnDiv_along(C,num,den,RgX_without(den,skip),dy,eqnC,K,x,y,t,a);
    skip = skip ? gmul(skip,den) : den;
    DP = gconcat(DP,gel(D,1));
    Dv = gconcat(Dv,gel(D,2));
  }
  /* Other zeroes of f */
  f2 = FnNormalise(C,ginv(f));
  if(typ(f2)==t_RFRAC)
  {
  printf("Div2: zeros\n");
    num = gel(f2,1); den = gel(f2,2);
    D = FnDiv_along(C,num,den,RgX_without(den,skip),dy,eqnC,K,x,y,t,a);
    DP = gconcat(DP,gel(D,1));
    Dv = gconcat(Dv,gneg(gel(D,2)));
  }
  printf("Sort\n");
  /* Sort and display */
  I = indexsort(Dv);
  nD = lg(I);
  D = cgetg(3,t_MAT);
  gel(D,1) = cgetg(nD,t_COL);
  gel(D,2) = cgetg(nD,t_COL);
  for(i=1;i<nD;i++)
  {
    j = I[nD-i];
    gcoeff(D,i,1) = gel(DP,j);
    gcoeff(D,i,2) = gel(Dv,j);
  }
  if(print)
    DivPrint(C,D,print);
  return gc_GEN(av,D);
}

GEN
FnDiv(GEN C, GEN f)
{
  pari_sp av = avma;
  GEN eqnC,K,fO,denf,numf,R,fa,D,DP,Dv,U,BU,B,P,I;
  ulong dy,nfa,nD,nBU,i,j;
  long v;
  long x,y,t,a;
  eqnC = CrvGetEqn(C);
  K = CrvGetK(C);
  CrvGetVarsxyta(C,&x,&y,&t,&a);
  dy = poldegree(eqnC,y);
  if(DEBUGLEVEL>3) printf("FnDiv: Expressing f on OC\n");
  f = FnNormalise(C,f);
  if(gequal0(f))
    pari_err_DOMAIN("FnDiv","f","=",gen_0,f);
  fO = FnOnOC(C,f);
  denf = content(fO);
  if(typ(denf)==t_RFRAC && gvar(denf)==x)
  {
    denf = gel(denf,2);
    numf = gmul(f,denf); /* No poles at finite x */
  }
  else
  {
    denf = NULL;
    numf = f;
  }
  if(DEBUGLEVEL>2) printf("FnDiv: Evaluating resultant\n");
  R = polresultant0(eqnC,numf,y,0); /* Interesting values of x (also oo) */
  if(poldegree(R,x)==0)
  {
    set_avma(av);
    D = cgetg(3,t_MAT);
    gel(D,1) = gel(D,2) = cgetg(1,t_COL);
    return D;
  }
  if(DEBUGLEVEL>2) printf("FnDiv: Factoring resultant\n");
  fa = Kfactor(K,R,x);
  if(denf)
    fa = famat_reduce(famat_mul(fa,Kfactor(K,denf,x)));
  fa = gel(fa,1);
  nfa = lg(fa);
  if(typ(f)==t_RFRAC)
  {
      denf = gel(f,2); numf = gel(f,1);
  }
  else
  {
    denf = NULL; numf = f;
  }
  DP = cgetg(nfa*dy+1,t_VEC);
  Dv = cgetg(nfa*dy+1,t_VEC);
  nD = 1;
  for(i=0;i<nfa;i++)
  {
    U = i ? gel(fa,i) : gen_0;
    if(DEBUGLEVEL>2) pari_printf("FnDiv: Factor %lu/%lu (U=%Ps), getting branches\n",i,nfa-1,U);
    BU = CrvGetBranchesAboveU(C,U);
    if(gequal0(BU))
      pari_err(e_IMPL,"handling this curve in this characteristic");
    nBU = lg(BU);
    if(DEBUGLEVEL>2) pari_printf("FnDiv: %lu branches above U=%Ps, getting valuations\n",nBU-1,U);
    for(j=1;j<nBU;j++)
    {
      B = gel(BU,j);
      v = BranchVal(numf,denf,B,x,y,t);
      if(v==0) continue;
      P = BranchGetOrg(B);
      gel(DP,nD) = PtIsSing(eqnC,P) ? B : P;
      gel(Dv,nD++) = stoi(v);
    }
  }
  setlg(DP,nD); setlg(Dv,nD);
  /* Sort */
  I = indexsort(Dv);
  D = cgetg(3,t_MAT);
  gel(D,1) = cgetg(nD,t_COL);
  gel(D,2) = cgetg(nD,t_COL);
  for(i=1;i<nD;i++)
  {
    j = I[nD-i];
    gcoeff(D,i,1) = gel(DP,j);
    gcoeff(D,i,2) = gel(Dv,j);
  }
  return gc_GEN(av,D);
}

GEN
dxDiv(GEN C)
{
  pari_sp av = avma;
  GEN f,K,D,fa,B,P;
  ulong dy,nfa,nB,n,i,j;
  long x,y,e;
  f = CrvGetEqn(C);
  CrvGetVarsxyta(C,&x,&y,NULL,NULL);
  dy = poldegree(f,y);
  K = CrvGetK(C);
  if(CrvK_GetType(K,NULL)==FIELD_Q)
    D = ZXY_disc(f,2);
  else
    D = poldisc0(f,y);
  fa = gel(Kfactor(K,D,x),1);
  nfa = lg(fa);
  D = cgetg(3,t_MAT);
  for(j=1;j<=2;j++)
    gel(D,j) = cgetg(nfa*dy+1,t_COL);
  n = 1;
  for(i=0;i<nfa;i++)
  {
    B = CrvGetBranchesAboveU(C,i?gel(fa,i):gen_0);
    nB = lg(B);
    for(j=1;j<nB;j++)
    {
      e = BranchGetRamif(gel(B,j));
      e = i ? e-1 : -e-1;
      if(e)
      {
        gcoeff(D,n,2) = stoi(e);
        P = BranchGetOrg(gel(B,j));
        gcoeff(D,n++,1) = PtIsSing(f,P) ? gel(B,j) : P;
      }
    }
  }
  for(j=1;j<=2;j++)
    setlg(gel(D,j),n);
  return gc_GEN(av,D);
}

GEN
DiffDiv(GEN C, GEN w, GEN dxdiv)
{
  pari_sp av = avma;
  GEN D = FnDiv(C,w);
  if(dxdiv==NULL)
  {
    if(DEBUGLEVEL) printf("DiffDiv: Computing (dx)\n");
    dxdiv = dxDiv(C);
  }
  D = famatD_add(C,D,dxdiv);
  return gc_upto(av,D);
}

GEN
crvfndiv(GEN C, GEN f, long print)
{
  check_crv(C);
  check_crv_fn(C,f);
  GEN D = FnDiv(C,f);
  if(print)
    DivPrint(C,D,print);
  return D;
}

GEN
crvdxdiv(GEN C, long print)
{
  check_crv(C);
  GEN D = dxDiv(C);
  if(print)
    DivPrint(C,D,print);
  return D;
}

GEN
crvdiffdiv(GEN C, GEN w, long print, GEN dxdiv)
{
  check_crv(C);
  check_crv_fn(C,w);
  if(dxdiv)
    check_crv_div(dxdiv);
  GEN D = DiffDiv(C,w,dxdiv);
  if(print)
    DivPrint(C,D,print);
  return D;
}

static GEN
DiffPolarPlaces(GEN C, GEN w)
{ /* Not mem-clean. Vector of branches containing all the poles of w (and maybe other branches). w must be normalised. */
  GEN den,xplaces,F,cF,fa,places,U,BU;
  long x,y;
  long dF;
  ulong i,j,m,nfa,nBU;
  GEN  P;
  CrvGetVarsxyta(C,&x,&y,NULL,NULL);
  xplaces = gen_1;
  if(typ(w)==t_RFRAC)
  {
    den = gel(w,2);
    if(gvar(den)==x)
      xplaces = den;
  }
  F = CrvGetEqn(C);
  dF = poldegree(F,y);
  cF = polcoef(F,dF,y);
  if(poldegree(cF,x))
    xplaces = glcm(xplaces,cF);
  fa = Kfactor(CrvGetK(C),xplaces,x);
  fa = gel(fa,1);
  nfa = lg(fa);
  places = cgetg(nfa*dF+1,t_VEC);
  for(i=0,m=1;i<nfa;i++)
  {
    U = i?gel(fa,i):gen_0;
    BU = CrvGetBranchesAboveU(C,U);
    if(gequal0(BU))
      pari_err(e_MISC,"Unable to handle this characteristic");
    nBU = lg(BU);
    for(j=1;j<nBU;j++)
    {
      //TODO make RR understand unfamilar brabches TODO gel(places,m++) = gel(BU,j);
      P = BranchOrigin(gmael(BU,j,1));
      gel(places,m++) = PtIsSing(F,P) ? gel(BU,j) : P;
    }
  }
  setlg(places,m);
  return places;
}

static GEN
DiffResidueVal(GEN C, GEN w, GEN den, GEN P, long* val)
{
  /* Assumes w normalised */
  pari_sp av = avma;
  GEN denw,B,Be,dene,we;
  long e,p,v;
  long x,y,t;
  CrvGetVarsxyta(C,&x,&y,&t,NULL);
  if(typ(w)==t_RFRAC)
  {
    denw = gel(w,2);
    if(gvar(denw)==x)
    {
      w = gel(w,1);
      den = den?gmul(den,denw):denw;
    }
  }
  B = Pt2Branch(C,P);
  for(e=2;;)
  {
    Be = BranchExpand(gel(B,1),e);
    if(den)
    {
      dene = gsubst(gsubst(den,y,gel(Be,2)),x,gel(Be,1));
      if(gequal0(dene))
      {
        e<<=1;
        continue;
      }
    }
    we = gsubst(gsubst(w,y,gel(Be,2)),x,gel(Be,1));
    we = gmul(we,deriv(gel(Be,1),t));
    if(den)
      we = gdiv(we,dene);
    if(typ(we)!=t_SER)
      we = gtoser_prec(we,t,maxss(-gval(we,t),0));
    p = serprec(we,t);
    if(p>=0)
    {
      if(val)
      {
        v = gval(we,t);
        *val = v>0?0:v;
      }
      return gc_GEN(av,polcoef(we,-1,t));
    }
    e -= p;
  }
}

GEN
DiffResidue(GEN C, GEN w, GEN P)
{
  pari_sp av = avma;
  GEN res;
  w = FnNormalise(C,w);
  res = DiffResidueVal(C,w,NULL,P,NULL);
  return gc_upto(av,res);
}

GEN
crvdiffresidue(GEN C, GEN w, GEN P)
{
  check_crv(C);
  check_crv_fn(C,w);
  check_crv_pt(P);
  return DiffResidue(C,w,P);
}

GEN
DiffResidueDiv(GEN C, GEN w, long normalised, GEN places)
{ /* 3-column matrix: pole, val, residue. */
  pari_sp av = avma;
  GEN R,res;
  ulong nplaces,i,m;
  long val;
  if(normalised==0)
    w = FnNormalise(C,w);
  places = places? places : DiffPolarPlaces(C,w);
  nplaces = lg(places);
  R = cgetg(4,t_MAT);
  for(i=1;i<4;i++)
    gel(R,i) = cgetg(nplaces,t_COL);
  for(i=m=1;i<nplaces;i++)
  {
    res = DiffResidueVal(C,w,NULL,gel(places,i),&val);
    if(val<0)
    {
      gcoeff(R,m,1) = gel(places,i);
      gcoeff(R,m,2) = stoi(val);
      gcoeff(R,m,3) = res;
      m++;
    }
  }
  for(i=1;i<4;i++)
    setlg(gel(R,i),m);
  return gc_GEN(av,R);
}

GEN
crvdiffresiduediv(GEN C, GEN w)
{
  check_crv(C);
  check_crv_fn(C,w);
  return DiffResidueDiv(C,w,0,NULL);
}

/* Reduction of a curve */

static GEN
nfmodpr_rec_sub(GEN K, long vK, GEN x, GEN pr, int deg1)
{ /* Shallow, not stack clean */
  long n,i;
  switch(typ(x))
  {
    case t_POL:
      if(varn(x)==vK)
        break;
      n = lg(x);
      for(i=2;i<n;i++)
        gel(x,i) = nfmodpr_rec_sub(K,vK,gel(x,i),pr,deg1);
      return x;
    case t_COL:
    case t_VEC:
    case t_MAT:
      n = lg(x);
      for(i=1;i<n;i++)
        gel(x,i) = nfmodpr_rec_sub(K,vK,gel(x,i),pr,deg1);
      return x;
    case t_RFRAC:
      if(gvar(x)==vK)
      {
        x = famat_div_shallow(gel(x,1),gel(x,2));
        break;
      }
      for(i=1;i<=2;i++)
        gel(x,i) = nfmodpr_rec_sub(K,vK,gel(x,i),pr,deg1);
      return x;
    default:
      break;
  }
  x = nfmodpr(K,x,pr);
  if(deg1)
    x = liftint(x);
  /*{
      x = FF_to_FpXQ(x);
      x = poleval(x,gen_0);
  } BUG 2580 */
  return x;
}

GEN
nfmodpr_rec(GEN K, GEN x, GEN P)
{
  pari_sp av = avma;
  long vK = nf_get_varn(K);
  GEN pr = nfmodprinit(K,P);
  x = gcopy(x);
  return gc_GEN(av,nfmodpr_rec_sub(K,vK,x,pr,pr_get_f(P)==1));
}

GEN
CrvRed(GEN C, GEN P)
{
  pari_sp av = avma;
  GEN f,K,Fq,Cp;
  long t,a;
  f = CrvGetEqn(C);
  CrvGetVarsxyta(C,NULL,NULL,&t,&a);
  switch(CrvK_GetType(CrvGetK(C),&K))
  {
    case FIELD_Q:
      Fq = mkvec2(P,gen_0);
      break;
    case FIELD_NF:
      f = nfmodpr_rec(K,f,P);
      /* Now f / FF_ELT, or / INT if fP==1 */
      Fq = pr_get_f(P)==1 ? mkvec2(pr_get_p(P),gen_0) : NULL;
      break;
    default:
      pari_err_IMPL("Ground field other than number fields");
      return NULL;
  }
  Cp = CrvInit(f,t,a,Fq);
  return gc_upto(av,Cp);
}

/* Zeta functions */

GEN
ZetaFromPointCount(GEN N, ulong q)
{ // TODO make q t_INT?
  pari_sp av = avma;
  GEN Z,L,Qi;
  ulong g,i;
  g = lg(N)-1;
  if(g==0)
    return pol_1(0);
  Z = cgetg(g+2,t_SER);
  Z[1] = 0;
  setsigne(Z,1);
  setvarn(Z,0);
  setvalp(Z,1);
  for(i=1;i<=g;i++) gel(Z,i+1) = Qdiviu(gel(N,i),i);
  Z = gexp(Z,0);
  Z = gmul(Z,deg1pol_shallow(gen_1,gen_m1,0));
  Z = gmul(Z,deg1pol_shallow(utoi(q),gen_m1,0));
  L = cgetg(2*g+3,t_POL);
  L[1] = 0;
  setvarn(L,0);
  setsigne(L,1);
  gel(L,2*g+2) = gen_1;
  for(i=1;i<=g;i++) gel(L,2*g+2-i) = gel(Z,i+2);
  Qi = gen_1;
  for(i=1;i<=g;i++)
  {
    Qi = muliu(Qi,q);
    gel(L,g+2-i) = mulii(gel(L,g+2+i),Qi);
  }
  return gc_GEN(av,L);
}

ulong
CrvPtCount_worker(GEN f, GEN BadU, GEN T, ulong q, ulong p, GEN u1, GEN s, ulong r, ulong l, long Fq)
{ /* q^d-1 = (q-1)*r
     Fq^d* = Z/(q^d-1) ->> Z/(q-1), work in fibre u1*<s>, s=g^(q-1), u1 = g^l */
  pari_sp av = avma, av1;
  GEN u,fu,done;
  ulong n,m,i,i1,j,lgf;
  n = 0;
  u = u1;
  lgf = lg(f);
  done = cgetg(r+1,t_VECSMALL);
  for(i=1;i<=r;i++)
    done[i] = 0;
  if(gequal0(BadU))
    BadU = NULL;
  av1 = avma;
  for(i=1;i<=r;i++)
  {
    u = Flxq_mul(u,s,T,p);
    if(gc_needed(av1,3)) u = gc_upto(av1,u);
    if(done[i])
      continue;
    m = 0;
    if(Fq)
    {
      if(BadU && lgpol(FlxqX_eval(BadU,u,T,p))==0)
        continue;
      fu = gcopy(f);
      for(j=2;j<lgf;j++)
        gel(fu,j) = FlxqX_eval(gel(fu,j),u,T,p);
    }
    else
    {
      if(BadU && lgpol(Flx_Flxq_eval(BadU,u,T,p))==0)
      continue;
      fu = FlxY_Flxq_evalx(f,u,T,p);
    }
    m = FlxqX_nbroots(fu,T,p);
    i1 = i;
    while(done[i1]==0)
    {
      done[i1]=1;
      n += m;
      i1 = (i1*q+l)%r;
      if(i1==0) i1=r;
    }
  }
  return gc_ulong(av,n);
}

static GEN
CrvPtCount(GEN C, ulong dmin, ulong dmax)
{
  pari_sp av = avma, avd;
  GEN N,Z,Nd,f,Kdata,B,BadU,DB,f0,Fq,TK,T,gT,u,ad,fd,BadUd;
  long y;
  ulong p,q,dy,nB,g,dK,nf0,nDB,lgf,db,qd,r,n;
  ulong d,i;
  GEN worker,done,args;
  long workid,pending;
  struct pari_mt pt;
  g = CrvGetg(C);
  if(dmin>dmax)
    return cgetg(1,t_VEC);
  N = cgetg(dmax-dmin+2,t_VEC);
  if(dmax>g)
  { /* Use Zeta function */
    Z = CrvZeta(C,NULL,1,1);
    Z = gtoser_prec(Z,0,dmax+1);
    Z = glog(Z,0);
    for(d=dmin;d<=dmax;d++)
      gel(N,d-dmin+1) = gmul(polcoef(Z,d,0),utoi(d));
    return gc_GEN(av,N);
  }
  f = CrvGetEqn(C);
  f0 = gel(f,2); /* f(x=0,y) */
  y = CrvGetVary(C);
  dy = poldegree(f,y);
  f = RgXY_swap(f,dy,y);
  B = CrvGetKnownBranches_vec(C,&BadU);
  nB = lg(B);
  DB = cgetg(nB,t_VECSMALL); /* degs of branches */
  for(i=1;i<nB;i++)
    DB[i] = BranchGetDeg(gel(B,i));
  switch(CrvK_GetType(CrvGetK(C),&Kdata))
  {
    case FIELD_Fp:
      p = q = itou(Kdata);
      Fq = TK = NULL; dK = 1;
      break;
    case FIELD_Fq:
      Fq = Kdata;
      p = itou(FF_p_i(Fq));
      q = itou(FF_q(Fq));
      dK = FF_f(Fq);
      TK = FF_mod(Fq);
      for(i=0;i<=dK;i++)
        gel(TK,i+2) = mkvecsmall2(0,itou(gel(TK,i+2)));
      break;
    default:
      pari_err(e_MISC,"Ground field must be finite");
      return NULL;
  }

  if(BadU==NULL || !gequal0(gel(BadU,2))) /* BadU(x=0) != 0 */
  { /* BadU(x=0) != 0 -> treat x=0 separately */
    f0 = gel(Fq?FFX_degfact(f0,Fq):Flx_degfact(RgX_to_Flx(f0,p),p),1);
    nf0 = lg(f0);
  }
  else
  {
    f0 = NULL;
    nf0 = 0;
  }

  nDB = lg(DB);
  lgf = lg(f);
  worker = strtofunction("_CrvPtCount_worker");
  args = cgetg(11,t_VEC);
  gel(args,4) = utoi(q);
  gel(args,5) = utoi(p);
  gel(args,10) = Fq?gen_1:gen_0;
  if(BadU==NULL)
    gel(args,2) = gen_0;
  if(Fq==NULL)
  {
    gel(args,1) = f = ZXX_to_FlxX(liftint(f),p,0);
    if(BadU)
      gel(args,2) = BadU = ZX_to_Flx(liftint(BadU),p);
  }

  for(d=dmin;d<=dmax;d++)
  {
    avd = avma;
    Nd = gel(N,d-dmin+1);
    n = 0;
    /* Include branches */
    for(i=1;i<nDB;i++)
    {
      db = DB[i];
      if(d%db==0)
        n += db;
    }
    /* Include x=0 */
    for(i=1;i<nf0;i++)
    {
      if(d%f0[i]==0)
        n += f0[i];
    }
    Nd = utoi(n);
    if(d==1)
    { /* Special case, no nedd for alg ext */
      if(Fq)
      {
        gT = FF_primroot(Fq,NULL);
        for(u=FF_1(Fq),i=1;i<q;i++,u=FF_mul(u,gT))
        {
          if(BadU && gequal0(poleval(BadU,u)))
            continue;
          Nd = addis(Nd,FFX_nbroots(gsubst(f,y,u),Fq));
        }
      }
      else
      {
        for(i=1;i<p;i++)
        {
          if(BadU && Flx_eval(BadU,i,p)==0)
            continue;
          Nd = addiu(Nd,Flx_nbroots(FlxY_evalx(f,i,p),p));
        }
      }
      gel(N,1) = gc_upto(avd,Nd);
      continue;
    }
    /* Prepare Fq^d */
    gel(args,3) = T = init_Flxq(p,d*dK,0);
    gT = gener_Flxq(T,p,NULL);
    gel(args,7) = Flxq_powu(gT,q-1,T,p);
    qd = upowuu(q,d);
    r = (qd-1)/(q-1);
    gel(args,8) = utoi(r);
    if(Fq)
    { /* Embed f, BadU into Fq^d */
      ad = gel(FlxqX_roots(TK,T,p),1);
      gel(args,1) = fd = FFT_to_FlxqT_i(gcopy(f)); /* Lift f -> f(a)(x)(y) */
      for(i=2;i<lgf;i++)
        gel(fd,i) = FlxY_Flxq_evalx(gel(fd,i),ad,T,p); /* eval ad->a */
      if(BadU)
      {
        BadUd = FFT_to_FlxqT_i(gcopy(BadU));
        gel(args,2) = FlxY_Flxq_evalx(BadUd,ad,T,p);
      }
    }
    /* Parallel calls */
    mt_queue_start_lim(&pt,worker,q-1);
    for(i=0;i<q-1||pending;i++)
    {
      if(i<q-1)
      {
        gel(args,6) = Flxq_powu(gT,i,T,p);
        gel(args,9) = utoi(i);
        mt_queue_submit(&pt,i,args);
      }
      else
        mt_queue_submit(&pt,i,NULL);
      done = mt_queue_get(&pt,&workid,&pending);
      if(done)
        Nd = addii(Nd,done);
    }
    mt_queue_end(&pt);
    gel(N,d-dmin+1) = gc_upto(avd,Nd);
  }
  return gc_GEN(av,N);
}

GEN
crvptcount(GEN C, GEN deg)
{
  pari_sp av;
  ulong dmin,dmax;
  GEN N;
  check_crv(C);
  if(deg==NULL) deg = gen_1;
  switch(typ(deg))
  {
    case t_INT:
      av = avma;
      dmin = dmax = itou(deg);
      N = CrvPtCount(C,dmin,dmax);
      return gc_upto(av,gel(N,1));
    case t_VEC:
      if(lg(deg)!=3)
        pari_err_TYPE("PointCount",deg);
      dmin = itou(gel(deg,1));
      dmax = itou(gel(deg,2));
      break;
    case t_VECSMALL:
      if(lg(deg)!=3)
        pari_err_TYPE("PointCount",deg);
      dmin = deg[1];
      dmax = deg[2];
      break;
    default:
      pari_err_TYPE("crvptcount",deg);
      return NULL;
  }
  return CrvPtCount(C,dmin,dmax);
}

GEN
CrvZeta_Basechange(GEN L, ulong d)
{ /* L/Fq -> L/Fq^d */
  pari_sp av = avma;
  long x,y;
  GEN M;
  if(gequal1(L))
    return gcopy(gen_1);
  x = gvar(L);
  y = fetch_var_higher();
  M = deg1pol(gen_1,gneg(pol_xn(d,x)),y);
  L = polresultant0(L,M,x,0);
  setvarn(L,x);
  delete_var();
  return gc_upto(av,L);
}

GEN
CrvZeta(GEN C, GEN p, ulong d, long frac)
{ /* If frac=1, Lp^rev/(1-t)(1-qt). If frac=0, just Lp. */
  pari_sp av = avma;
  GEN N,Z,q,D;
  ulong g = CrvGetg(C);
  if(p)
  {
    C = CrvRed(C,p);
    if(gequal0(C) || CrvGetg(C)!=g)
      return gc_const(av,gen_0);
  }
  q = CrvGetq(C);
  N = CrvPtCount(C,1,g);
  Z = ZetaFromPointCount(N,itou(q));
  if(d>1)
  {
    q = powiu(q,d);
    Z = CrvZeta_Basechange(Z,d);
  }
  if(frac)
  {
    D = gmul(deg1pol_shallow(gen_1,gen_m1,0),deg1pol_shallow(q,gen_m1,0));
    Z = gdiv(polrecip(Z),D);
  }
  return gc_upto(av,Z);
}

GEN
Crvh(GEN C, GEN p, ulong d)
{
  pari_sp av = avma;
  GEN L,h;
  L = CrvZeta(C,p,1,0);
  if(d==1)
    h = poleval(L,gen_1);
  else
  {
    long x = gvar(L);
    h = polresultant0(L,gsub(pol_xn(d,x),gen_1),x,0);
  }
  return gc_upto(av,h);
}

GEN
crvcharpoly(GEN C, GEN p, ulong d)
{
  check_crv_P_d(C,p,d);
  return CrvZeta(C,p,d,0);
}

GEN
crvzeta(GEN C, GEN p, ulong d)
{
  check_crv_P_d(C,p,d);
  return CrvZeta(C,p,d,1);
}

GEN
crvh(GEN C, GEN p, ulong d)
{
  check_crv_P_d(C,p,d);
  return Crvh(C,p,d);
}

/* Bound #Jtors over number fields */

static GEN
Z_prime_to_part(GEN N, GEN p)
{
  return diviiexact(N,powis(p,gvaluation(N,p)));
}

static GEN
TorsBound_combine(GEN x1, GEN x2)
{ /* x1=[p1,M1], x2=[p2,M2]
     -> facto of M = p1(M2)*p2(M1)*gcd(M1 perp p1,M2 perp p2)
     If a tors pt has order M1 mod p1 and M2 mod p2 then its order divides M */
  GEN p1,p2,M1,M2,fa,fa2;
  ulong n,i;
  long v;
  p1 = gel(x1,1); M1 = gel(x1,2);
  p2 = gel(x2,1); M2 = gel(x2,2);
  M1 = Z_prime_to_part(M1,p1);
  M2 = Z_prime_to_part(M2,p2);
  fa = factorint(gcdii(M1,M2),0);
  n = lg(gel(fa,1));
  fa2 = cgetg(3,t_MAT);
  gel(fa2,1) = cgetg(n+2,t_COL);
  gel(fa2,2) = cgetg(n+2,t_COL);
  for(i=1;i<n;i++)
  {
    gcoeff(fa2,i,1) = gcoeff(fa,i,1);
    gcoeff(fa2,i,2) = gcoeff(fa,i,2);
  }
  v = gvaluation(M2,p1);
  if(v)
  {
    gcoeff(fa2,n,1) = p1;
    gcoeff(fa2,n,2) = stoi(v);
    n++;
  }
  v = gvaluation(M1,p2);
  if(v)
  {
    gcoeff(fa2,n,1) = p2;
    gcoeff(fa2,n,2) = stoi(v);
    n++;
  }
  setlg(gel(fa2,1),n);
  setlg(gel(fa2,2),n);
  return fa2;
}

static GEN
CrvTorsBound_Q(GEN C, long effort)
{
  GEN p,B,Bp;
  forprime_t iterp;
  ulong np;
  B = NULL;
  forprime_init(&iterp,gen_2,NULL);
  for(np=0;effort>0||np<2;)
  {
    p = gcopy(forprime_next(&iterp));
    if(DEBUGLEVEL) pari_printf("CrvTorsBound: trying p = %Ps\n",p);
    Bp = Crvh(C,p,1);
    if(gequal0(Bp))
    {
      if(DEBUGLEVEL>1) pari_printf("Bad reduction mod %Ps\n",p);
      continue;
    }
    np++;
    if(np<=2)
    {
      Bp = mkvec2(p,Bp);
      B = np==1? Bp : TorsBound_combine(B,Bp);
      continue;
    }
    Bp = famat_Z_gcd(B,Bp);
    if(gequal(B,Bp))
      effort--;
    B = Bp;
  }
  return B;
}

GEN
CrvTorsBound_Q_Basechange(GEN C, GEN K, long effort)
{
  pari_sp av = avma;
  GEN p,pK,Lp,B,Bp,BP;
  long f;
  forprime_t iterp;
  ulong np,g,i;
  B = NULL;
  forprime_init(&iterp,gen_2,NULL);
  for(np=0;effort>0||np<2;)
  {
    p = gcopy(forprime_next(&iterp));
    if(DEBUGLEVEL) pari_printf("CrvTorsBound: trying p = %Ps\n",p);
    Lp = CrvZeta(C,p,1,0);
    if(gequal0(Lp))
    {
      if(DEBUGLEVEL>1) pari_printf("Bad reduction mod %Ps\n",p);
      continue;
    }
    pK = idealprimedec(K,p);
    g = lg(pK);
    for(i=1,Bp=NULL;i<g;i++)
    {
      f = pr_get_f(gel(pK,i));
      BP = ZX_resultant(Lp,gadd(gpowgs(pol_x(0),f),gen_m1));
      if(DEBUGLEVEL) pari_printf("#J(FP)=%Ps (NP=%Ps^%ld)\n",BP,p,f);
      Bp = Bp?gcdii(Bp,BP):BP;
    }
    np++;
    if(np<=2)
    {
      Bp = mkvec2(p,Bp);
      B = np==1? Bp : TorsBound_combine(B,Bp);
      continue;
    }
    Bp = famat_Z_gcd(B,Bp);
    if(gequal(B,Bp))
      effort--;
    B = Bp;
  }
  return gc_GEN(av,B);
}

static GEN
CrvTorsBound_NF(GEN C, GEN K, long effort, long skipconjs)
{
  GEN dec,P,ip,B,Bp,N;
  ulong NP,p,fP,gp,np,i;
  for(NP=2,np=0,B=NULL;np<2||effort>0;NP++)
  {
    if(uisprimepower(NP,&p))
    {
      if(DEBUGLEVEL) printf("CrvTorsBound_NF: looking for primes of norm %lu\n",NP);
      ip = utoi(p);
      dec = idealprimedec(K,ip);
      gp = lg(dec);
      for(Bp=NULL,i=1;i<gp;i++)
      {
        P = gel(dec,i);
        fP = pr_get_f(P);
        if(upowuu(p,fP)!=NP)
          continue;
        if(DEBUGLEVEL) pari_printf("CrvTorsBound_NF: trying prime P = %Ps\n",P);
        N = Crvh(C,P,1);
        if(gequal0(N))
        {
          if(DEBUGLEVEL) pari_printf("Bad reduction mod %Ps\n",P);
          continue;
        }
        if(DEBUGLEVEL) pari_printf("#J(FP)=%Ps (NP=%lu^%lu)\n",N,p,fP);
        if(Bp==NULL)
        {
          Bp = N;
          if(skipconjs)
            break;
        }
        else
          Bp = gcdii(Bp,N);
      }
      if(Bp==NULL)
        continue;
      np++;
      if(np<=2)
      {
        if(np==2)
        {
          if(gequal(ip,gel(B,1)))
          {
            np = 1;
            gel(B,2) = gcdii(gel(B,2),Bp);
          }
          else
            B = TorsBound_combine(B,mkvec2(ip,Bp));
        }
        else
          B = mkvec2(ip,Bp);
        continue;
      }
      Bp = famat_Z_gcd(B,Bp);
      if(gequal(B,Bp))
        effort--;
      B = Bp;
    }
  }
  return B;
}

GEN
CrvTorsBound(GEN C, long effort, long skipconjs)
{
  pari_sp av = avma;
  GEN Kdata,res;
  switch(CrvK_GetType(CrvGetK(C),&Kdata))
  {
    case FIELD_Q:
      res = CrvTorsBound_Q(C,effort);
      break;
    case FIELD_NF:
      res = CrvTorsBound_NF(C,Kdata,effort,skipconjs);
      break;
    default:
      pari_err_IMPL("Ground fields other than number fields");
      res = NULL;
  }
  return gc_GEN(av,res);
}

GEN
crvtorsbound(GEN C, long effort, long skipconjs)
{
  check_crv(C);
  return CrvTorsBound(C,effort,skipconjs);
}

/* Generators of Pic(C) */

//TODO as branches -> more efficient for RR?

GEN
CrvGenPlaces_worker(GEN f, ulong dy, GEN BadU, GEN T, ulong p, GEN TT, ulong q, GEN u1, GEN s, ulong r, ulong l, long va, long Fq)
{ /* q^d-1 = (q-1)*r
     Fq^d* = Z/(q^d-1) ->> Z/(q-1), work in fibre u1*<s>, s=g^(q-1), u1 = g^l */
  pari_sp av;
  GEN res,P,u,xdone,Y,ydone,Pts,xP,yP,yQ,fu,qdegu;
  ulong lgf,i,i1,m,j,n,degu,nY;
  res = cgetg(3,t_VEC);
  av = avma;
  lgf = lg(f);
  u = u1;
  xdone = cgetg(r+1,t_VECSMALL);
  ydone = cgetg(dy+1,t_VECSMALL);
  Pts = cgetg(r*dy+1,t_VEC);
  for(i=1;i<=r;i++)
    xdone[i] = 0;
  if(gequal0(BadU))
    BadU = NULL;
  m = 1; n = 0;
  for(i=1;i<=r;i++)
  {
    u = Flxq_mul(u,s,T,p);
    if(xdone[i])
      continue;
    if(BadU && lgpol((Fq?FlxqX_eval:Flx_Flxq_eval)(BadU,u,T,p))==0)
      continue;
    /* Mark Frob orbit of x as done
     * -> get degu = [Fq(u):Fq]*/
    for(i1=i,degu=0;xdone[i1]==0;degu++)
    {
      xdone[i1] = 1;
      i1 = (i1*q+l)%r;
      if(i1==0) i1=r;
    }
    /* Get pts at x=u */
    if(Fq)
    {
      fu = gcopy(f);
      for(j=2;j<lgf;j++)
        gel(fu,j) = FlxqX_eval(gel(fu,j),u,T,p);
    }
    else
      fu = FlxY_Flxq_evalx(f,u,T,p);
    Y = FlxqX_roots(fu,T,p);
    nY = lg(Y);
    if(nY==1)
      continue; /* No pts with x=u */
    qdegu = powuu(q,degu);
    xP = Flx_to_ZX(u); setvarn(xP,va); xP = gmodulo(xP,TT);
    for(j=1;j<nY;j++)
      ydone[j] = 0;
    for(j=1;j<nY;j++)
    {
      if(ydone[j])
        continue;
      yP = yQ = gel(Y,j);
      /* Go through Frob orbit of P
       * don't catch P twice if same x but conj y! */
      for(;;)
      { /* Do degu Frobenius steps so as to come back to initial x */
        n+=degu;
        yQ = Flxq_pow(yQ,qdegu,T,p);
        if(gequal(yQ,yP))
          break; /* Back to initial y as well */
        for(i1=j+1;i1<nY;i1++) /* Same x but new y, mark this y */
        {
          if(gequal(yQ,gel(Y,i1)))
          {
            ydone[i1] = 1;
            break;
          }
        }
      }
      /* Record pt
       * TODO simplify pt (smaller field)? */
      yP = Flx_to_ZX(yP); setvarn(yP,va);
      gel(Pts,m++) = P = cgetg(3,t_VEC);
      gel(P,1) = xP;
      gel(P,2) = gmodulo(yP,TT);
    }
  }
  setlg(Pts,m);
  gel(res,1) = gc_GEN(av,Pts);
  gel(res,2) = utoi(n);
  return res;
  /* TODO avoid long copy */
}

GEN
CrvPicGenPlaces(GEN C)
{
  pari_sp av = avma;
  GEN f,Kdata,B,BadU,f0,p,q,Fq,TK,Places,Bi,fi,P,gT,u,Y,T,TT,ad,adi,fd,BadUd,s,N,res;
  long y,a;
  ulong dy,g,nB,up,uq,qd,dK,nf0,nmax,n,m,di,l,lgf,r,dmax;
  ulong d,i,j;
  GEN worker,done,args;
  long workid,pending;
  struct pari_mt pt;

  g = CrvGetg(C);
  if(g==0)
  {
    res = cgetg(3,t_VEC);
    gel(res,1) = gel(res,2) = cgetg(1,t_VEC);
    return res;
  }
  CrvGetVarsxyta(C,NULL,&y,NULL,&a);
  f = CrvGetEqn(C);
  f0 = gel(f,2); /* f(x=0,y) */
  if(gvar(f0)!=y)
    f0 = NULL;
  else
  {
    f0 = gcopy(f0);
    setvarn(f0,a);
  }
  dy = poldegree(f,y);
  f = RgXY_swap(f,dy,y);
  lgf = lg(f);
  B = CrvGetKnownBranches_vec(C,&BadU);
  nB = lg(B);
  switch(CrvK_GetType(CrvGetK(C),&Kdata))
  {
    case FIELD_Fp:
      p = q = Kdata;
      Fq = TK = NULL;
      dK = 1;
      break;
    case FIELD_Fq:
      Fq = Kdata;
      p = FF_p_i(Fq);
      q = FF_q(Fq);
      TK = FF_mod(Fq);
      dK = FF_f(Fq);
      break;
    default:
      pari_err(e_MISC,"Ground field must be finite");
      return NULL;
  }
  up = itou(p);
  uq = itou(q);

  if(f0 && (BadU==NULL || !gequal0(gel(BadU,2)))) /* BadU(x=0) != 0 */
  { /* BadU(x=0) != 0 -> treat x=0 separately */
    f0 = gel(Fq?FFX_factor(f0,Fq):FpX_factor(liftint(f0),p),1);
    nf0 = lg(f0);
  }
  else
  {
    f0 = NULL;
    nf0 = 1;
  }

  /* Prepare parallel calls */
  worker = strtofunction("_CrvGenPlaces_worker");
  args = cgetg(14,t_VEC);
  gel(args,2) = utoi(dy);
  if(BadU)
  {
    if(Fq==NULL)
      gel(args,3) = BadU = ZX_to_Flx(liftint(BadU),up);
  }
  else
    gel(args,3) = gen_0;
  gel(args,5) = p;
  gel(args,7) = q;
  gel(args,12) = stoi(a);
  gel(args,13) = Fq ? gen_1 : gen_0;
  if(Fq==NULL)
    gel(args,1) = f = ZXX_to_FlxX(liftint(f),up,0);

  dmax = itou(gceil(gmul(gen_2,gdiv(glog(utoi(4*g-2),DEFAULTPREC),glog(q,DEFAULTPREC)))));
  printf("dmax = %lu\n",dmax);
  N = cgetg(1+dmax,t_VEC);
  /* Loop until Nd > (2g-2)p^(d/2) */
  for(d=1;;d++)
  {
    printf("CrvPicGenPlaces: degree %lu\n",d);
    qd = upowuu(uq,d);
    nmax = qd+1+usqrt(4*g*g*qd);
    Places = cgetg(nmax+1,t_COL);
    m = 1; n = 0;
    /* Include branches */
    for(i=1;i<nB;i++)
    {
      Bi = gel(B,i);
      di = BranchDeg(Bi);
      if(d%di==0)
      {
        gel(Places,m++) = Bi;
        n += di;
      }
    }
    /* Include x=0 */
    for(i=1;i<nf0;i++)
    {
      fi = gel(f0,i);
      di = degpol(fi);
      if(d%di==0)
      {
        P = cgetg(3,t_VEC);
        gel(P,1) = gen_0;
        if(di==1)
          gel(P,2) = Fq?gneg(gel(fi,2)):Fp_neg(gel(fi,2),p);
        else
          gel(P,2) = gmodulo(pol_x(a),fi);
        gel(Places,m++) = P;
        n += di;
      }
    }
    if(d==1)
    { /* Special case of deg 1: no need for alg ext, no parallelism */
      if(Fq)
      {
        gT = FF_primroot(Fq,NULL);
        for(i=1,u=FF_1(Fq);i<uq;i++,u=FF_mul(u,gT))
        {
          if(BadU && gequal0(poleval(BadU,u)))
            continue;
          Y = FFX_roots(gsubst(f,y,u),Fq);
          l = lg(Y);
          for(j=1;j<l;j++)
          {
            P = cgetg(3,t_VEC);
            gel(P,1) = u;
            gel(P,2) = gel(Y,j);
            gel(Places,m++) = P;
            n++;
          }
        }
      }
      else
      {
        for(i=1;i<up;i++)
        {
          if(BadU && Flx_eval(BadU,i,up)==0)
            continue;
          Y = Flx_roots(FlxY_evalx(f,i,up),up);
          l = lg(Y);
          for(j=1;j<l;j++)
          {
            P = cgetg(3,t_VEC);
            gel(P,1) = utoi(i);
            gel(P,2) = utoi(Y[j]);
            gel(Places,m++) = P;
            n++;
          }
        }
      }
    }
    else
    {
      gel(args,4) = T = init_Flxq(up,d*dK,0); /* Absolute model of Fq^d */
      if(Fq)
      { /* Construct relative model of Fq^d, and push coefs to absolute model */
        TT = gmael(FFX_factor(Flx_to_ZX(T),Fq),1,1); // Minpoly of gen of Fq^d/Fq
        setvarn(TT,a);
        gel(args,6) = TT;
        ad = FlxqX_roots(TK,T,up);
        for(i=1;;i++) // Get gen of Fq in absolute model
        {
          adi = Flx_to_ZX(gel(ad,i));
          setvarn(adi,a);
          adi = gmodulo(adi,TT);
          if(gequal(adi,FF_gen(Fq)))
          {
            ad = gel(ad,i);
            break;
          }
        }
        gel(args,1) = fd = FFT_to_FlxqT_i(gcopy(f)); /* Lift f -> f(a)(x)(y) */
        for(i=2;i<lgf;i++)
          gel(fd,i) = FlxY_Flxq_evalx(gel(fd,i),ad,T,up); /* eval ad->a */
        if(BadU)
        {
          BadUd = FFT_to_FlxqT_i(gcopy(BadU));
          gel(args,3) = FlxY_Flxq_evalx(BadUd,ad,T,up);
        }
      }
      else
      {
        TT = Flx_to_ZX(T);
        setvarn(TT,a);
        gel(args,6) = gmodulo(TT,p);
      }
      gT = gener_Flxq(T,up,NULL); /* Primitive root of Fq^d */
      gel(args,9) = s = Flxq_powu(gT,uq-1,T,up);
      r = (qd-1)/(uq-1);
      gel(args,10) = utoi(r);
      /* Parallel calls */
      mt_queue_start_lim(&pt,worker,uq-1);
      for(i=0;i<uq-1||pending;i++)
      {
        if(i<uq-1)
        {
          gel(args,8) = Flxq_powu(gT,i,T,up);
          gel(args,11) = utoi(i);
          mt_queue_submit(&pt,i,args);
        }
        else
          mt_queue_submit(&pt,i,NULL);
        done = mt_queue_get(&pt,&workid,&pending);
        if(done)
        {
          n += itou(gel(done,2));
          done = gel(done,1);
          l = lg(done);
          for(j=1;j<l;j++)
            gel(Places,m++) = gel(done,j);
        }
      }
      mt_queue_end(&pt);
    }
    gel(N,d) = utoi(n);
    if(cmpii(sqru(n),muliu(sqru(2*(g-1)),qd))>0)
    {
      setlg(Places,m);
      setlg(N,d+1);
      res = cgetg(3,t_VEC);
      gel(res,1) = N;
      gel(res,2) = Places;
      return gc_GEN(av,res);
    }
  }
}

static GEN
CrvSunit_DivOnS(GEN C, GEN f, GEN S, ulong nS, ulong dS, GEN D1)
{
  /* /!\ Not mem-clean
   * S = list of places of deg | dS
   * Check if div(f) supported by S
   * if so return div(f) on S
   * else return NULL */
  pari_sp av = avma;
  GEN Df,Pf,P,nf,V;
  ulong n,i,j,di;
  //pari_printf("f=%Ps\n",f);
  Df = FnDiv(C,f);
  if(DivDeg(C,Df)!=0) //TODO
    pari_printf("Deg error: %Ps\n",f);
  if(D1)
    Df = famatD_add(C,Df,D1);
  Pf = gel(Df,1); nf = gel(Df,2);
  n = lg(Pf);
  for(i=1;i<n;i++)
  {
    di = PtDeg(C,gel(Pf,i));
    if(dS%di)
    {
      //printf("Reject: %lu\n",di);
      return gc_NULL(av);
    }
  }
  V = cgetg(nS+1,t_COL);
  for(j=1;j<=nS;j++)
    gel(V,j) = gen_0;
  for(i=1;i<n;i++)
  {
    P = gel(Pf,i);
    for(j=1;;j++)
    {
      //TODO DBG
      if(j>nS)
        pari_printf("%Ps not found!!\n",P);
      if(PtEq(C,P,gel(S,j)))
      {
        gel(V,j) = gel(nf,i);
        break;
      }
    }
  }
  return V;
}

GEN
CrvGetSunits(GEN C, GEN S, ulong dS, ulong t, GEN D1)
{
  pari_sp av = avma;
  GEN D,DP,Dn,P,L,SU,f,Df;
  ulong nS,i,dP,nL,m,l;
  long g,nP,degD;
  g = CrvGetg(C);
  nS = lg(S)-1;
  /* Create divisor D = sum n_i P_i, 0<=n_i<=t, deg D >= g */
  D = cgetg(3,t_MAT);
  degD = D1 ? DivDeg(C,D1) : 0;
  l = g+2;
  gel(D,1) = DP = cgetg(l,t_COL);
  gel(D,2) = Dn = cgetg(l,t_COL);
  for(i=1;degD<g;i++)
  {
    gel(DP,i) = P = gel(S,random_Fl(nS)+1);
    dP = PtDeg(C,P);
    nP = random_Fl(t);
    if(nP<=0)
      nP--; /* Avoid nP=0 */
    gel(Dn,i) = stoi(nP);
    degD += nP*dP;
    if(i>=l-1)
    {
      l<<=1;
      DP = vec_lengthen(DP,l);
      Dn = vec_lengthen(Dn,l);
    }
  }
  gel(DP,i) = gel(S,/*1*/random_Fl(nS)+1);
  gel(Dn,i) = stoi((g-degD)/PtDeg(C,gel(DP,i)));
  setlg(DP,i+1);
  setlg(Dn,i+1);
  if(D1)
    D = famatD_add(C,D,D1);
  //printf("Sunit D:");
  //DivPrint(C,D,1);
  L = CrvRR(C,D,0);
  nL = lg(L);
  //printf("Sunit: dim L = %lu\n",nL-1);
  SU = cgetg(nL,t_VEC);
  for(i=1,m=1;i<nL;i++)
  {
    f = gel(L,i);
    if(gequal1(f))
      continue;
    Df = CrvSunit_DivOnS(C,f,S,nS,dS,D1);
    if(Df)
    {
      //printf("Got relation\n");
      if(D1)
        return gc_GEN(av,Df);
      gel(SU,m++) = Df;
    }
  }
  setlg(SU,m);
  return gc_GEN(av,SU);
}

GEN
CrvPicStruct(GEN C)
{
  pari_sp av = avma;
  GEN Pts,NC,q,Dh,h1,R,R1,SU,SNF,U,D,D1,N,di,log22,G,gi,res;
  ulong uq,uqd,g,d,dPts,dh,nPts,nR,i,nSU,tgnR,extra,n,t;
  g = CrvGetg(C);
  // TODO case g=0
  log22 = gmul(ghalf,mplog2(DEFAULTPREC));
  Pts = CrvPicGenPlaces(C);
  NC = gel(Pts,1);
  dPts = lg(NC)-1;
  printf("Pic generated by places of degree %lu\n",dPts);
  Pts = gel(Pts,2);
  q = CrvGetq(C);
  uq = itou(q);
  Dh = gsqrt(subii(q,gen_1),DEFAULTPREC); /* sqrt(q-1) */
  Dh = gdiv(utoi(6*g),Dh); /* 6g/sqrt(q-1) */
  Dh = glog(Dh,DEFAULTPREC);
  Dh = gdiv(Dh,glog(q,DEFAULTPREC));
  Dh = gmul(Dh,gen_2); /* 2*log(6g/sqrt(q-1))/log(q) */
  dh = itou(mpceil(Dh));
  printf("Estimating h requires degree %lu\n",dh);
  // TODO case dh>=g
  if(dh>dPts)
    NC = gconcat(NC,CrvPtCount(C,dPts+1,dh));
  for(d=1,uqd=uq,h1=gen_0;d<=dh;d++,uqd*=uq) /* Sum_{d=1..dh} (N[d]-q^d-1)/(d*q^d) */
    h1 = gadd(h1,divru(itor(subii(gel(NC,d),utoi(uqd+1)),DEFAULTPREC),d*uqd));
  h1 = gmul(powiu(q,g),gexp(h1,DEFAULTPREC));
  pari_printf("Estimated h: %Ps\n",h1);
  nPts = lg(Pts);
  //TODO parallel
  R = NULL;
  D1 = cgetg(nPts,t_VEC);
  tgnR = nPts; // TODO
  for(nR=0,extra=1,t=3;;tgnR+=extra++)
  {
    for(;nR<tgnR;)
    {
      SU = CrvGetSunits(C,Pts,dPts,t,NULL); //TODO t
      nSU = lg(SU);
      if(nSU==1)
        continue;
      R1 = cgetg(nSU,t_MAT);
      for(i=1;i<nSU;i++)
      {
        //pari_printf("New relation: %Ps\n",gel(SU,i));
        gel(R1,i) = gel(SU,i);
      }
      R = R ? gconcat(R,R1) : R1;
      nR += nSU-1;
      printf("%lu%% ",itou(roundr(divru(itor(utoi(100*nR),DEFAULTPREC),tgnR))));
      fflush(stdout);
    }
    printf("\n");
    SNF = matsnf0(R,1);
    D = gel(SNF,3);
    N = gen_1;
    for(i=1;i<nPts;i++)
    {
      di = gcoeff(D,i,nR-nPts+1+i);
      if(gequal1(di))
      {
        setlg(D1,i);
        break;
      }
      gel(D1,i) = di;
      if(i>1)
      {
        N = mulii(N,di);
        if(gequal0(di))
          extra++;
      }
    }
    if(random_Fl(t)==0)
      t++;
    pari_printf("SNF: %Ps -> tentative h: %Ps\n",D1,N);
    if(gequal0(N))
      continue;
    if(cmprr(mpabs(glog(gdiv(h1,N),DEFAULTPREC)),log22)<0)
    {
      res = cgetg(6,t_VEC);
      gel(res,1) = D1;
      U = RgM_inv(gel(SNF,1));
      n = i;
      gel(res,2) = G = cgetg(n,t_VEC);
      for(i=1;i<n;i++)
      {
        gi = cgetg(3,t_MAT);
        gel(gi,1) = Pts;
        gel(gi,2) = gel(U,i);
        gel(G,i) = famatD_reduce(C,gi);
      }
      gel(res,3) = Pts;
      gel(res,4) = utoi(dPts);
      U = gel(SNF,1);
      for(i=1;i<nPts;i++)
        setlg(gel(U,i),n);
      gel(res,5) = U;
      return gc_GEN(av,res);
    }
  }
}

GEN
CrvPicWord(GEN C, GEN J, GEN X)
{
  pari_sp av = avma;
  GEN D,Pts,U,R;
  ulong dPts,n,i,t;
  D = gel(J,1);
  n = lg(D);
  Pts = gel(J,3);
  dPts = itou(gel(J,4));
  U = gel(J,5);
  for(t=3;;)
  {
    R = CrvGetSunits(C,Pts,dPts,t,X);
    if(lg(R)>1)
    {
      R = ZM_ZC_mul(U,R);
      for(i=2;i<n;i++)
        gel(R,i) = gmodulo(gel(R,i),gel(D,i));
      return gc_GEN(av,R);
    }
  }
  return NULL;
}

/* Special forms */

static GEN
Fns1Rel(GEN F, GEN B, GEN vars)
{ /* We know there is exactly one lindep on F, find it */
  pari_sp av = avma;
  ulong n,d,e;
  GEN M,K;
  n = lg(F);
  d = BranchGetDeg(B);
  for(e=(2*n+d)/(2*d);;)
  {
    M = FnsBranchMat(B,F,NULL,e,NULL,0,NULL,vars[1],vars[2],vars[3],vars[4]);
    K = ker(M);
    if(lg(K)==2)
      return gc_GEN(av,gel(K,1));
    e += lg(K);
  }
  return NULL;
}

static GEN
FnsRels(GEN C, GEN F, GEN B, GEN vars)
{ /* Find all lindeps on F */
  pari_sp av = avma;
  ulong n,d,e,m,i;
  GEN M,K,FK;
  n = lg(F);
  d = BranchGetDeg(B);
  m = 1;
  for(e=(2*n+3*d)/(2*d);m;e+=m+1)
  {
    M = FnsBranchMat(B,F,NULL,e,NULL,0,NULL,vars[1],vars[2],vars[3],vars[4]);
    K = ker(M);
    FK = RgV_RgM_mul(F,K);
    n = lg(FK);
    for(m=0,i=1;i<n;i++) /* Count fake relations */
      if(!gequal0(FnNormalise(C,gel(FK,i)))) m++;
  }
  return gc_GEN(av,K);
}

static GEN
Fns2QuadRel(GEN C, GEN F, ulong deg, int normalise)
{ /* Find the only quad dep on F, #F=2 */
  pari_sp av = avma;
  GEN B,F1,F1B,F2,r,s,M;
  long x,y,t,a;
  long dB,etg,e,emiss;
  long v1,v2,v,p1,p2,p;
  CrvGetVarsxyta(C,&x,&y,&t,&a);
  etg = 2*deg+1;
  B = CrvGetAnyBranch(C,&etg,&dB);
  F1 = normalise ? mkvec2(FnNormalise(C,gel(F,1)),FnNormalise(C,gel(F,2))) : F;
  r = s = NULL; /* Prevent compiler freakout */
  for(e=6,emiss=1;emiss>0;e+=emiss)
  {
    F1B = FnsBranchSers(B,F1,NULL,e,NULL,0,NULL,x,y,t);
    r = gel(F1B,1);
    s = gel(F1B,2);
    v1 = gval(r,t);
    v2 = gval(s,t);
    p1 = serprec(r,t) - v1;
    p2 = serprec(s,t) - v2;
    p = minss(p1,p2);
    v = minss(v1,v2);
    emiss = etg-(2*v+p);
  }
  F2 = cgetg(7,t_VEC);
  gel(F2,1) = gsqr(r);
  gel(F2,2) = gmul(r,s);
  gel(F2,3) = gsqr(s);
  gel(F2,4) = r;
  gel(F2,5) = s;
  gel(F2,6) = gen_1;
  M = Sers2Mat(F2,minss(2*v,0),etg,BranchGetDeg(B),t,a);
  M = ker(M);
  M = gel(M,1);
  return gc_GEN(av,M);
}

static GEN
Fns2PolyRel(GEN C, GEN rs, long degr, long degs, int normalise)
{ /* Find F(r,s)=0 with deg_r F <= degs, deg_s <= degr */
  pari_sp av = avma;
  GEN B,F1,F1B,F2,T,X,Y,rB,sB,R,S,M;
  long x,y,t,a;
  long dB,etg,e,emiss;
  long vr,vs,v,pr,ps,p;
  long m,k,i,j;
  CrvGetVarsxyta(C,&x,&y,&t,&a);
  m = (degr+1)*(degs+1); /* # terms */
  etg = 2*degr*degs+1;
  B = CrvGetAnyBranch(C,&etg,&dB);
  if(DEBUGLEVEL>=3) printf("PolyRel: degs %ld %ld on %ld -> etg = %ld\n",degr,degs,dB,etg);
   F1 = normalise ? mkvec2(FnNormalise(C,gel(rs,1)),FnNormalise(C,gel(rs,2))) : rs;
  rB = sB = NULL; /* Prevent compiler freakout */
  for(e=m,emiss=1;emiss>0;e+=emiss)
  {
    F1B = FnsBranchSers(B,F1,NULL,e,NULL,0,NULL,x,y,t);
    rB = gel(F1B,1);
    sB = gel(F1B,2);
    vr = gval(rB,t);
    vs = gval(sB,t);
    v = degs*minss(vr,0)+degr*minss(vs,0);
    pr = serprec(rB,t) - vr;
    ps = serprec(sB,t) - vs;
    p = minss(pr,ps);
    emiss = etg-(v+p);
  }
  if(DEBUGLEVEL>=3) printf("PolyRels e=%ld: r val=%ld prec=%ld, s val=%ld prec=%ld\n",e,vr,vr+pr,vs,vs+ps);
  R = gpowers(rB,degs);
  S = gpowers(sB,degr);
  X = gpowers(pol_x(x),degs);
  Y = gpowers(pol_x(y),degr);
  T = cgetg(m+1,t_VEC);
  F2 = cgetg(m+1,t_VEC);
  for(k=1,j=0;j<=degr+degs;j++)
  { /* Order by total deg -> 1st ker vec is irred */
    for(i=0;i<=j;i++)
    {
      if(i<=degs && j-i<=degr)
      {
        gel(F2,k) = gmul(gel(R,i+1),gel(S,j-i+1));
        gel(T,k++) = gmul(gel(X,i+1),gel(Y,j-i+1));
      }
    }
  }
  if(DEBUGLEVEL>=3) printf("PolyRels F2: val %ld (v=%ld), prec %ld (etg=%ld)\n",gval(F2,t),v,serprec(F2,t),etg);
  M = Sers2Mat(F2,v,etg,dB,t,a);
  M = ker(M);
  M = gel(M,1);
  return gc_upto(av,RgV_RgC_mul(T,M));
}

GEN
Crv0_conic(GEN C)
{
  pari_sp av;
  GEN res,D,L,F;
  long x,y,t,a;
  res = cgetg(3,t_VEC);
  av = avma;
  CrvGetVarsxyta(C,&x,&y,&t,&a);
  D = dxDiv(C);
  gel(D,2) = gneg(gel(D,2)); /* Anticanonical divisor */
  L = gel(CrvRR(C,D,1),1);
  F = cgetg(3,t_VEC);
  gel(F,1) = gdiv(gel(L,2),gel(L,1));
  gel(F,2) = gdiv(gel(L,3),gel(L,1));
  gel(res,2) = F = gc_upto(av,F);
  gel(res,1) = Fns2QuadRel(C,F,2,1);
  return res;
}

static GEN
Conic2Mat(GEN C)
{
  GEN M;
  ulong i;
  M = cgetg(4,t_MAT);
  for(i=1;i<4;i++)
    gel(M,i) = cgetg(4,t_COL);
  gcoeff(M,1,1) = gel(C,1);
  gcoeff(M,2,2) = gel(C,3);
  gcoeff(M,3,3) = gel(C,6);
  gcoeff(M,1,2) = gcoeff(M,2,1) = gdiv(gel(C,2),gen_2);
  gcoeff(M,1,3) = gcoeff(M,3,1) = gdiv(gel(C,4),gen_2);
  gcoeff(M,2,3) = gcoeff(M,3,2) = gdiv(gel(C,5),gen_2);
  return M;
}

static GEN
QfDiag1(GEN M)
{ /* M nonsing symm mat => [orthogonal basis ei, qf(ei)] */
  pari_sp av = avma;
  GEN B,D,res,B1,D1,res1,v,c,vM,vMv,vPerp,M1;
  ulong n,i,j;
  n = lg(M)-1;
  res = cgetg(3,t_VEC);
  B = gel(res,1) = cgetg(n+1,t_MAT);
  D = gel(res,2) = cgetg(n+1,t_VEC);
  if(n==0)
    return res;
  if(n==1)
  {
    gel(B,1) = mkcol(gen_1);
    gel(D,1) = gcoeff(M,1,1);
    return res;
  }
  v = cgetg(n+1,t_VEC);
  c = cgetg(n+1,t_COL); /* v~ */
  for(;;)
  {
    /* Take random vec with all entries 0s except for at most two 1s */
    for(i=1;i<=n;i++)
      gel(c,i) = gel(v,i) = gen_0;
    for(i=1;i<=2;i++)
    {
      j = 1+random_Fl(n); /* Random in 1..n */
      gel(c,j) = gel(v,j) = gen_1;
    }
    vM = RgV_RgM_mul(v,M);
    vMv = RgV_RgC_mul(vM,c);
    if(!gequal0(vMv))
      break; /* Found anisotropic v */
  }
  vPerp = ker(RgV_to_RgM(vM,1));
  M1 = RgM_mul(RgM_mul(shallowtrans(vPerp),M),vPerp); /* Induced QF */
  res1 = QfDiag1(M1); /* Recurse -> orthog basis of vPerp */
  B1 = gel(res1,1);
  D1 = gel(res1,2);
  gel(B,n) = c;
  gel(D,n) = vMv;
  for(i=1;i<n;i++)
  {
    gel(B,i) = RgM_RgC_mul(vPerp,gel(B1,i));
    gel(D,i) = gel(D1,i);
  }
  return gc_GEN(av,res);
}

GEN
QfDiag(GEN M)
{ /* Same as above, except M may be singular */
  pari_sp av = avma;
  GEN KM,S,MS,res,B,D,B1,D1;
  ulong i,k,n;
  KM = ker(M);
  k = lg(KM);
  if(k==1)
  {
    set_avma(av);
    return QfDiag1(M);
  }
  n = lg(M);
  S = suppl(KM);
  for(i=k;i<n;i++)
    gel(S,i-k+1) = gel(S,i);
  setlg(S,n-k+1);
  MS = RgM_mul(shallowtrans(S),RgM_mul(M,S));
  res = QfDiag1(MS);
  B1 = gel(res,1);
  D1 = gel(res,2);
  gel(res,1) = B = cgetg(n,t_MAT);
  gel(res,2) = D = cgetg(n,t_VEC);
  for(i=1;i<k;i++)
  {
    gel(B,i) = gel(KM,i);
    gel(D,i) = gen_0;
  }
  for(i=k;i<n;i++)
  {
    gel(B,i) = RgM_RgC_mul(S,gel(B1,i-k+1));
    gel(D,i) = gel(D1,i-k+1);
  }
  return gc_GEN(av,res);
}

GEN
Conic_eval(GEN C, GEN X, GEN Y, GEN Z)
{
  GEN D;
  D = cgetg(7,t_VEC);
  gel(D,1) = gsqr(X);
  gel(D,2) = gmul(X,Y);
  gel(D,3) = gsqr(Y);
  gel(D,4) = gmul(X,Z);
  gel(D,5) = gmul(Y,Z);
  gel(D,6) = gsqr(Z);
  return RgV_RgC_mul(D,C);
}

static GEN
Conic_easy(GEN Con, long m)
{
  long a,b,c;
  GEN A,B,C;
  if(gequal0(gel(Con,1)))
    return mkvec3(gen_1,gen_0,gen_0);
  if(gequal0(gel(Con,3)))
    return mkvec3(gen_0,gen_1,gen_0);
  if(gequal0(gel(Con,6)))
    return mkvec3(gen_0,gen_0,gen_1);
  for(a=0;a<=m;a++)
  {
    A = stoi(a);
    for(b=0;b<=m;b=b>0?-b:1-b)
    {
      B = stoi(b);
      for(c=0;c<=m;c=c>0?-c:1-c)
      {
        if(a==0&&b==0&&c==0)
          continue;
        C = stoi(c);
        if(gequal0(Conic_eval(Con,C,B,A)))
        {
          //printf("%ld %ld %ld\n",c,b,a);
          return mkvec3(C,B,A);
        }
      }
    }
  }
  return NULL;
}

GEN
Conic_FindRatPt(GEN C, GEN K, long vx)
{
  pari_sp av = avma;
  GEN MC,KC,BD,D,B,P,d,n,Kdata,den,den2,T,fa,L,N,x,x2,Y,g;
  ulong y;
  int tK;
  if(DEBUGLEVEL) pari_printf("Looking for rat pt on conic %Ps\n",C);
  if(lg(C)==7)
  { /* Long form, diagonalise */
    if(CrvK_is_Q(K))
    {
      P = Conic_easy(C,10);
      if(P) return gc_GEN(av,P);
    }
    set_avma(av);
    MC = Conic2Mat(C);
    KC = ker(MC);
    if(lg(KC)>1)
    {
      printf("Singular conic\n");
      return gc_GEN(av,gel(KC,1));
    }
    BD = QfDiag1(MC);
    B = gel(BD,1);
    D = gel(BD,2);
    P = Conic_FindRatPt(D,K,vx);
    if(P==NULL)
    {
      set_avma(av);
      return NULL;
    }
    P = RgM_RgC_mul(B,P);
    return gc_upto(av,P);
  }
  /* Now C = [a,b,c] meaning ax^2+by^2+cz^2=0 */
  if(gequal0(gel(C,1)))
    return mkvec3(gen_1,gen_0,gen_0);
  if(gequal0(gel(C,2)))
    return mkvec3(gen_0,gen_1,gen_0);
  if(gequal0(gel(C,3)))
    return mkvec3(gen_0,gen_0,gen_1);
  /* Now a,b,c all nonzero */
  d = gdiv(gel(C,2),gel(C,1));
  n = gneg(gdiv(gel(C,3),gel(C,1)));
  /* x^2+dy^2=n: Norm equation */
  switch(tK=CrvK_GetType(K,&Kdata))
  {
    case FIELD_Q:
    case FIELD_NF:
      den = denominator(d,gen_1);
      den2 = sqri(den);
      d = gmul(d,den2);
      n = gmul(n,den2);
      T = mkpoln(3,gen_1,gen_0,d);
      fa = AlgFactor(K,NULL,T,0); /* Check square */
      if(lg(fa)==3)
      { /* -d is a square in K */
        fa = gel(fa,1);
        P = cgetg(4,t_VEC);
        gel(P,1) = gdiv(gel(fa,2),gmul(gel(fa,3),den)); /* sqrt -d */
        gel(P,2) = gen_1;
        gel(P,3) = gen_0;
        return gc_upto(av,P);
      }
      /* -d is not a square -> norm eqn over K(sqrt -d) */
      if(tK==FIELD_Q)
      { /* Q */
        L = bnfinit0(T,1,NULL,DEFAULTPREC);
        N = bnfisnorm(L,n,0);
      }
      else
      { /* Number field */
        if(nftyp(Kdata)==typ_NF)
          Kdata = bnfinit0(Kdata,1,NULL,nf_get_prec(Kdata));
        L = rnfisnorminit(Kdata,T,1);
        N = rnfisnorm(L,n,0);
      }
      if(gequal1(gel(N,2)))
      { /* Found */
        N = lift0(gel(N,1),vx);
        P = cgetg(4,t_VEC);
        gel(P,1) = gdiv(polcoef(N,0,vx),den);
        gel(P,2) = polcoef(N,1,vx);
        gel(P,3) = gcopy(gen_1);
        return gc_upto(av,P);
      }
      else
      {
        set_avma(av);
        return NULL;
      }
    case FIELD_Fp:
      d = liftint(d); n = liftint(n);
      for(x=NULL,y=0;x==NULL;y++)
      {
        Y = utoi(y);
        x2 = Fp_sub(n,Fp_mul(d,Fp_sqr(Y,Kdata),Kdata),Kdata);
        x = Fp_sqrt(x2,Kdata);
      }
      P = cgetg(4,t_VEC);
      gel(P,1) = x;
      gel(P,2) = Y;
      gel(P,3) = gcopy(gen_1);
      P = gmodulo(P,Kdata);
      return gc_upto(av,P);
    case FIELD_Fq:
      g = FF_primroot(Kdata,NULL);
      for(Y=g;;Y=FF_mul(Y,g))
      {
        x2 = FF_sub(n,FF_mul(d,FF_sqr(Y)));
        if(FF_issquare(x2))
          break;
      }
      P = cgetg(4,t_VEC);
      gel(P,1) = FF_sqrt(x2);
      gel(P,2) = Y;
      gel(P,3) = gen_1;
      return gc_GEN(av,P);
    default:
      //pari_err_IMPL("General ground fields");
      return NULL;
  }
}

static GEN
Conic_param(GEN rs, GEN P)
{
  GEN r,s;
  r = gel(rs,1); s = gel(rs,2);
  if(gequal0(gel(P,3)))
    return gsub(gmul(gel(P,2),r),gmul(gel(P,1),s)); /* Pt at oo -> parallel pencil */
  P = gdiv(P,gel(P,3)); /* Dehomogenise */
  return gdiv(gsub(s,gel(P,2)),gsub(r,gel(P,1))); /* Pencil through P */
}

GEN
Crv0_parameter(GEN C, GEN P, GEN Q, GEN R)
{
  pari_sp av = avma;
  GEN Conrs,Con,rs,D,L,t;
  long x,y,v;
  if(CrvGetg(C))
    pari_err(e_MISC,"This curve has nonzero genus");
  if((P==NULL && (Q || R)) || (Q==NULL && R))
    pari_err(e_MISC,"Missing parameters");
  if(P==NULL)
  { /* No rat pt provided. We check if one exists. */
    Conrs = Crv0_conic(C);
    rs = gel(Conrs,2); /* Morphism C -> Conic */
    Con = gel(Conrs,1); /* Conic coefs */
    P = Conic_FindRatPt(Con,CrvGetK(C),CrvGetVarx(C)); /* Check if rat pt exists */
    if(P==NULL)
      return Conrs; /* No rat pt -> return conic form */
    t = Conic_param(rs,P);
    return gc_upto(av,FnNormalise(C,t));
  }
  /* Rat pt provided -> Find param by RR so t(P)=oo */
  if(typ(P)==t_VEC)
    CheckRegRatPt(C,P);
  D = cgetg(3,t_MAT);
  if(Q)
  { /* Adjust so t(Q)=0 */
    if(typ(Q)==t_VEC)
      CheckRegRatPt(C,Q);
    if(PtEq(C,P,Q))
      pari_err(e_MISC,"P and Q must be distinct");
    gel(D,1) = cgetg(3,t_COL);
    gel(D,2) = cgetg(3,t_COL);
    gcoeff(D,2,1) = Q;
    gcoeff(D,2,2) = gen_m1;
  }
  else
  {
    gel(D,1) = cgetg(2,t_COL);
    gel(D,2) = cgetg(2,t_COL);
  }
  gcoeff(D,1,1) = P;
  gcoeff(D,1,2) = gen_1;
  L = CrvRR(C,D,0);
  CrvGetVarsxyta(C,&x,&y,NULL,NULL);
  t = simplify(gel(L,1));
  v = gvar(t);
  if(v!=x && v!=y) /* Constant? */
    t = gel(L,2);
  if(R)
  { /* Adjust so t(R)=1 */
    if(typ(R)==t_VEC)
      CheckRegRatPt(C,R);
    if(PtEq(C,P,R))
      pari_err(e_MISC,"P and R must be distinct");
    if(PtEq(C,Q,R))
      pari_err(e_MISC,"Q and R must be distinct");
    t = gdiv(t,CrvFnEval(C,t,R));
  }
  return gc_GEN(av,t);
}

static GEN
Crv0_parametrisation(GEN C, GEN txy)
{ /* txy=t(x,y) in K(x)[y] parameter of C -> x(t), y(t) */
  pari_sp av = avma;
  GEN f,X,t,x,y,xy;
  long x0,vx,vy,vt;
  f = CrvGetEqn(C);
  CrvGetVarsxyta(C,&vx,&vy,&vt,NULL);
  x0 = fetch_var_higher();
  X = pol_x(x0);
  t = pol_x(vt);
  x = polresultant0(f,gsub(X,txy),vy,0); /* c(x)*(b(X)x-a(X)), where x(t) = a(t)/b(t) and c(x) in K(x) */
  x = primpart(x); /* b(X)*x-a(X) */
  x = gsubst(x,x0,t);
  txy = lift0(gmodulo(txy,f),vx); /* t in K(y)[x] */
  y = polresultant0(f,gsub(X,txy),vx,0); /* c(y)*(b(X)y-a(X)), where y(t) = a(t)/b(t) and c(y) in K(y) */
  y = primpart(y); /* b(X)*y-a(X) */
  y = gsubst(y,x0,t);
  xy = cgetg(3,t_VEC);
  gel(xy,1) = gdiv(gneg(gel(x,2)),gel(x,3));
  gel(xy,2) = gdiv(gneg(gel(y,2)),gel(y,3));
  (void)delete_var();
  return gc_upto(av,xy);
}

GEN
Crv0Rat(GEN C, GEN P, GEN Q, GEN R)
{
  pari_sp av = avma;
  GEN res,t;
  res = cgetg(3,t_VEC);
  gel(res,1) = t = Crv0_parameter(C,P,Q,R);
  if(typ(t)==t_VEC)
    return gc_upto(av,t); /* Pointless conic */
  gel(res,2) = Crv0_parametrisation(C,t);
  return res;
}

GEN
crvrat(GEN C, GEN P, GEN Q, GEN R)
{
  check_crv(C);
  if(P) check_crv_pt(P);
  if(Q) check_crv_pt(Q);
  if(R) check_crv_pt(R);
  return Crv0Rat(C,P,Q,R);
}

GEN
CrvCan(GEN C, GEN uvw)
{ /* Projection of canonical image onto proj plane [omega_u:omega_v:omega_w] */
  pari_sp av = avma;
  GEN W,r,s,res,rs;
  long g,d,u,v,w;
  W = gel(CrvGetDiffs(C),1);
  g = lg(W)-1;
  if(g<3)
    pari_err(e_MISC,"Genus too low");
  d = 2*g-2;
  //d2 = ((d+2)*(d+1))/2; TODO
  if(uvw)
  {
    if(typ(uvw)!=t_VEC || lg(uvw)!=4)
      pari_err_TYPE("crvcan",uvw);
    u = itos(gel(uvw,1));
    v = itos(gel(uvw,2));
    w = itos(gel(uvw,3));
    if(u<1||v<1||w<1||u>g||v>g||w>g)
      pari_err(e_MISC,"Differential index out of range");
  }
  else
  {
    u=3; v=2; w=1;
  }
  res = cgetg(3,t_VEC);
  gel(res,2) = rs = cgetg(3,t_VEC);
  gel(rs,1) = r = FnNormalise(C,gdiv(gel(W,u),gel(W,w)));
  gel(rs,2) = s = FnNormalise(C,gdiv(gel(W,v),gel(W,w))); // TODO
  gel(res,1) = Fns2PolyRel(C,rs,d,d,0);
  return gc_upto(av,res);
}

GEN
crvcan(GEN C, GEN uvw)
{
  check_crv(C);
  return CrvCan(C,uvw);
}

GEN
CrvEll(GEN C, GEN P)
{
  pari_sp av = avma;
  GEN B,D,L,M,K,X,Y,Z,XY,E,U;
  long x,y,t,a,prec;
  ulong i;
  if(CrvGetg(C)!=1)
    pari_err(e_MISC,"This curve does not have genus 1");
  CrvGetVarsxyta(C,&x,&y,&t,&a);
  /* TODO if(P==NULL) find P */
  B = Pt2Branch(C,P);
  if(BranchGetDeg(B)!=1)
    pari_err(e_MISC,"Please provide a rational point or branch");
  D = mkmat2(mkcol(P),mkcol(utoi(3))); /* 3*P */
  L = CrvRR(C,D,1);
  Z = gel(L,2);
  L = gel(L,1);
  prec = -1;
  M = FnsBranchMat(B,L,Z,2,&prec,0,NULL,x,y,t,a);
  for(Y=NULL,i=1;i<=3;i++) /* Find fn Y of val -3 */
  {
    if(!gequal0(gcoeff(M,1,i)))
    {
      Y = gel(L,i);
      break;
    }
  }
  /* Find fn X of val -2 */
  for(i=1;i<=3;i++) setlg(gel(M,i),2);
  K = ker(M);
  L = RgV_RgM_mul(L,K);
  for(i=1;i<=3;i++) setlg(gel(M,i),3);
  M = RgM_mul(M,K);
  X = gequal0(gcoeff(M,2,1)) ? gel(L,2) : gel(L,1);
  /* Make [Z^3,Z^2*X,Z*2*Y,Z*X^2,Z*X*Y,X^3,Z*Y^2] */
  L = cgetg(8,t_VEC);
  gel(L,2) = X; gel(L,3) = Y;
  for(i=2;i<=4;i++)
    gel(L,i+2) = gmul(gel(L,i),X);
  Z = gpowers(Z,3);
  gel(L,1) = gel(Z,4);
  for(i=2;i<=5;i++)
    gel(L,i) = gmul(gel(L,i),gel(Z,(9-i)/2));
  gel(L,7) = gmul(gsqr(Y),gel(Z,2));
  K = Fns1Rel(L,B,CrvGetVars(C));
  K = gdiv(K,gel(K,7));
  XY = gmul(mkvec2(X,Y),gneg(gel(K,6)));
  XY = RgXYV_RgX_div(XY,gel(Z,2),x,y,CrvGetDegy(C));
  E = cgetg(6,t_VEC); /* Long Wei coefs */
  gel(E,1) = gel(K,5);
  gel(E,2) = gneg(gel(K,4));
  gel(E,3) = gneg(gmul(gel(K,3),gel(K,6)));
  gel(E,4) = gmul(gel(K,2),gel(K,6));
  gel(E,5) = gmul(gneg(gel(K,1)),gsqr(gel(K,6)));
  E = ellinit(E,NULL,0);
  if(CrvK_is_Q(CrvGetK(C)))
  { /* We are over the rationals -> minimise */
    E = ellminimalmodel(E,&U);
    XY = ellchangepoint(XY,U); // TODO divide by Z only after that
    for(i=1;i<=2;i++) gel(XY,i) = FnNormalise(C,gel(XY,i));
    /*ID = ellidentify(E);
    if(lg(ID)>1)
    {  Identified
      ID = gmael(ID,1,1);
      TODO pull-back basis of E(Q)
    }*/
  }
  return gc_GEN(av,mkvec2(E,XY));
}

GEN
crvell(GEN C, GEN P)
{
  check_crv(C);
  check_crv_pt(P);
  return CrvEll(C,P);
}

int
CrvIsHyperell(GEN C)
{
  pari_sp av = avma;
  GEN W,W2,K;
  long g,g2,i,j,k;
  W = gmael(C,7,1);
  g = lg(W)-1;
  if(g<2)
    return 0;
  g2 = (g*(g+1))/2;
  W2 = cgetg(g2+1,t_VEC);
  for(i=k=1;i<=g;i++)
  {
    for(j=1;j<=i;j++)
      gel(W2,k++) = gmul(gel(W,i),gel(W,j));
  }
  K = FnsRels(C,W2,CrvGetAnyBranch(C,NULL,NULL),CrvGetVars(C));
  return gc_int(av,g2-lg(K)==2*g-2?1:0);
}

int
crvishyperell(GEN C)
{
  check_crv(C);
  return CrvIsHyperell(C);
}

static GEN
Eqn0_parameter(GEN f, GEN K, GEN v)
{
  GEN D,u;
  long x,y,t,a;
  x=v[1]; y=v[2]; t=v[3]; a=v[4];
  if(poldegree(f,x)==1)
    return pol_x(y);
  if(poldegree(f,y)==1)
    return pol_x(x);
  D = CrvInit(f,t,a,K);
  if(gequal0(D))
    pari_err(e_MISC,"Unable to handle this characteristic");
  u = Crv0_parameter(D,NULL,NULL,NULL);
  if(typ(u)==t_VEC) /* Pointless conic */
    return NULL;
  return u;
}

GEN
CrvHyperell_Quot(GEN C)
{ /* Tries to find param for quot by hyperell invol */
  pari_sp av = avma;
  GEN W,w1,w2,w3,K,rs,f,u;
  long g,g2;
  ulong i,j,k;
  long rand;
  K = CrvGetK(C);
  W = gel(CrvGetDiffs(C),1);
  g = lg(W)-1;
  if(g==2)
    return gdiv(gel(W,1),gel(W,2));
  g2 = 2*g-2;
  for(rand=-g*g;;rand++)
  {
    if(rand>0)
    {
      for(;;)
      {
        w1 = randK_vec(W,K,rand);
        w2 = randK_vec(W,K,rand);
        w3 = randK_vec(W,K,rand);
        if(!gequal0(w1)&&!gequal0(w2)&&!gequal0(w3)) break;
      }
      if(DEBUGLEVEL) pari_printf("w1 = %Ps\nw2 = %Ps\nw3= %Ps\n",w1,w2,w3);
    }
    else
    {
      for(i=j=k=0;i==j||j==k||k==i;)
      {
        i = random_Fl(g)+1;
        j = random_Fl(g)+1;
        k = random_Fl(g)+1;
      }
      w1 = gel(W,i); w2 = gel(W,j); w3 = gel(W,k);
    }
    rs = mkvec2(gdiv(w2,w1),gdiv(w3,w1));
    f = Fns2PolyRel(C,rs,g2,g2,1);
    if(DEBUGLEVEL) pari_printf("Quot: f = %Ps\n",f);
    u = Eqn0_parameter(f,K,CrvGetVars(C));
    if(u==NULL)
      return gc_const(av,gen_m1); /* Hyperell over pointless conic */
    u = gsubstvec(u,CrvGetXY(C),rs);
    u = FnNormalise(C,u);
    if(FnDeg(C,u,0)==2)
      return gc_upto(av,u);
    //printf(">>>>>WRONG DEGREE!!!!<<<<<\n");
  }
}

static void
RgX_squarepart(GEN F, GEN* pR, GEN* pS)
{ /* F = R*S^2, gcd(R,S)=1. Not mem clean. */
  GEN fa;
  ulong n,i;
  fa = factor(F); /* TODO squarefree facto */
  n = lg(gel(fa,1));
  for(i=1;i<n;i++)
    gcoeff(fa,i,2) = shifti(gcoeff(fa,i,2),-1);
  if(gequal0(gel(fa,2)))
  {
    *pS = pol_1(gvar(F));
    *pR = gcopy(F);
    return;
  }
  *pS = factorback(fa);
  *pR = RgX_div(F,RgX_sqr(*pS));
}

static GEN
CrvHyperell_aux(GEN C, GEN B, GEN u, GEN v, long n)
{
  pari_sp av = avma;
  long d,m,o,e,emin,eu,ev;
  long vx,vy,vt,va,vY;
  long i,k,l,kmax,nrows;
  GEN Be,uv,uB,vB,ui,M,KM,col,c,A,D,R,S,f,u1,Y;
  f = CrvGetEqn(C);
  CrvGetVarsxyta(C,&vx,&vy,&vt,&va);
  if(gequal(CrvK_charact(CrvGetK(C)),gen_2))
    pari_err(e_IMPL,"Hyperelliptic curves in characteristic 2");
  d = BranchGetDeg(B);
  /* Find equation relating u,v, deg_u<=2, deg_v<=n, using branch B */
  m = 0;
  emin = (4*n+d)/d; /* ceil((4n+1)/d). If Phi(u,v) = O(t^emin) then Phi=0. */
  /* TODO use PolyRel */
  for(e=emin,i=1;;i++)
  {
    Be = BranchExpand(gel(B,1),e);
    uB = gsubst(gsubst(u,vx,gel(Be,1)),vy,gel(Be,2));
    if(gequal0(uB))
    {
      e += i;
      continue;
    }
    vB = gsubst(gsubst(v,vx,gel(Be,1)),vy,gel(Be,2));
    if(gequal0(vB))
    {
      e += i;
      continue;
    }
    m = 0;
    o = gval(uB,vt);
    if(o<0) m = n*o;
    eu = typ(uB)==t_SER ? serprec(uB,vt)-o : LONG_MAX;
    o = gval(vB,vt);
    if(o<0) m += 2*o;
    ev = typ(vB)==t_SER ? serprec(vB,vt)-o : LONG_MAX;
    if(ev<eu) eu = ev; /* Min */
    if(eu>=emin-m) break;
    e += emin-m-eu;
  }
  M = cgetg(3*n+4,t_MAT);
  kmax = emin-m; /* Look at coefs from t^m to t^emin-1 */
  if(typ(uB)!=t_SER)
    uB = gtoser_prec(uB,vt,kmax);
  if(typ(vB)!=t_SER)
    vB = gtoser_prec(vB,vt,kmax);
  nrows = d*kmax+1;
  for(i=0;i<=n;i++)
  {
    if(i<=1) ui = i?uB:gen_1;
    else ui = gmul(ui,uB); /* u^i */
    uv = ui; /* u^i */
    col = gel(M,1+i) = cgetg(nrows,t_COL);
    for(k=0;k<kmax;k++)
    {
      c = lift0(polcoef(uv,m+k,vt),va);
      for(l=0;l<d;l++)
      {
        gel(col,d*k+l+1) = polcoef(c,l,va);
      }
    }
    uv = gmul(uv,vB); /* u^i * v*/
    col = gel(M,n+2+i) = cgetg(nrows,t_COL);
    for(k=0;k<kmax;k++)
    {
      c = lift0(polcoef(uv,m+k,vt),va);
      for(l=0;l<d;l++)
      {
        gel(col,d*k+l+1) = polcoef(c,l,va);
      }
    } /* u^i * v^2 */
    uv = gmul(uv,vB);
    col = gel(M,2*n+3+i) = cgetg(nrows,t_COL);
    for(k=0;k<kmax;k++)
    {
      c = lift0(polcoef(uv,m+k,vt),va);
      for(l=0;l<d;l++)
      {
        gel(col,d*k+l+1) = polcoef(c,l,va);
      }
    }
  }
  KM = ker(M);
  if(lg(KM)==1) return NULL;
  KM = gel(KM,1);
  c = cgetg(n+2,t_VEC);
  for(i=1;i<=n+1;i++) gel(c,i) = gel(KM,i);
  C = gtopolyrev(c,vx);
  for(i=1;i<=n+1;i++) gel(c,i) = gel(KM,n+1+i);
  B = gtopolyrev(c,vx);
  for(i=1;i<=n+1;i++) gel(c,i) = gel(KM,2*n+2+i);
  A = gtopolyrev(c,vx);
  if(gequal0(A)) return NULL; /* v in K(u) */
  D = RgX_mul(A,C);
  D = RgX_Rg_mul(D,stoi(-4));
  D = RgX_add(RgX_sqr(B),D); /* B^2-4AC */
  if(gequal0(D)) return NULL; /* v in K(u) */
  /* Now K(C) = K(u,v), A(u)v^2+B*(u)v+C(u)=0. */
  RgX_squarepart(D,&R,&S); /* D=R*S^2 */
  vY = fetch_var_higher();
  Y = pol_x(vY);
  u1 = gmodulo(gsubst(u,vy,Y),gsubst(f,vy,Y));
  //u1 = gmodulo(u,f);
  A = gsubst(A,vx,u1);
  B = gsubst(B,vx,u1);
  S = gsubst(S,vx,u1);
  v = gdiv(gadd(gmul(gmul(A,v),gen_2),B),S); /* v <- (2Av+B)/S */
  v = lift0(v,vY);
  v = gsubst(v,vY,pol_x(vy));
  /* Now v^2=R(u), R squarefree */
  return gc_GEN(av,mkvec2(R,mkvec2(u,v)));
}

static GEN
CrvHyperell_hidiffs(GEN W, GEN B, ulong g, GEN vars)
{
  GEN M,M2,K,K1,K2;
  long e,m,n;
  ulong i;
  long vx=vars[1], vy=vars[2], vt=vars[3], va=vars[4];
  // Find e : w=O(t^e) <=> w/den*dx = O(t^2g-2)
  e = 2*g-1 - poldegree(gmael(B,1,1),vt) + BranchVal(gel(W,2),NULL,B,vx,vy,vt);
  W = gel(W,1);
  M = FnsBranchMat(B,W,NULL,e<1?1:e,&e,0,NULL,vx,vy,vt,va);
  n = lg(gel(M,1));
  for(m=0,e=g-2;m!=2;e+=m-2)
  {
    for(i=1;i<=g;i++) setlg(gel(M,i),e+1);
    K2 = ker(M); // Combinations with first e terms vanishing
    m = lg(K2)-1; // Want m=2
  }
  for(i=1;i<=g;i++) setlg(gel(M,i),n);
  M2 = RgM_mul(M,K2);
  for(m=0,e++;m!=1;e+=m-1)
  {
    setlg(gel(M2,1),e+1); setlg(gel(M2,2),e+1);
    K1 = ker(M2); // Combinations with first e terms vanishing
    m = lg(K1)-1; // Want m=1
  }
  // Return u = highest ord / 2nd highest ord
  K = cgetg(3,t_MAT);
  K1 = gel(K,1) = RgM_RgC_mul(K2,gel(K1,1));
  gel(K,2) = gel(K2,2);
  K2 = rank(K)==1 ? gel(K2,1) : gel(K2,2);
  return gdiv(RgV_RgC_mul(W,K1),RgV_RgC_mul(W,K2));
}

static void
Hyperell_Apply_Rev_Isom(GEN e, GEN M, GEN H, ulong g, GEN* pu, GEN* pv)
{
  GEN u = *pu, v = *pv;
  GEN M1 = RgM_inv(M);
  *pu = u = gdiv(gadd(gmul(gcoeff(M1,1,1),u),gcoeff(M1,1,2)),gadd(gmul(gcoeff(M1,2,1),u),gcoeff(M1,2,2)));
  *pv = gdiv(gsub(gmul(v,gpowgs(gadd(gmul(gcoeff(M,2,1),u),gcoeff(M,2,2)),g+1)),poleval(H,u)),e);
}

static GEN
CrvHyperell_min_Q(GEN H, ulong g)
{
  GEN R,u,v,c,d,n,n2,cd,d12,M;
  R = gel(H,1); u = gmael(H,2,1); v = gmael(H,2,2);
  c = Q_content(R);
  if(typ(c)==t_FRAC)
  {
    d = gel(c,2);
    n = gel(c,1);
  }
  else
  {
    n = c;
    d = gen_1;
  }
  /* v^2 = R(u), R = n/d*R1, n=n1*n2^2, d=d1*d2^2 */
  n2 = gel(core2(n),2);
  if(!gequal1(n2))
  {
    R = gdiv(R,sqri(n2)); /* n1/d*R1 */
    v = gdiv(v,n2); /* (v/n2)^2 = n1/d*R1(u) */
  }
  if(!gequal1(d))
  {
    cd = core2(d);
    d12 = mulii(gel(cd,1),gel(cd,2)); /* d1*d2 */
    R = gmul(R,sqri(d12)); /* n1*d1*R1 */
    v = gmul(v,d12); /* (d1*d2*v/n2)^2 = n1*d1*R1(u) */
  }
  /* Now let the big guys take over */
  R = hyperellminimalmodel(R,&M,NULL);
  Hyperell_Apply_Rev_Isom(gel(M,1),gel(M,2),gel(M,3),g,&u,&v);
  R = hyperellred(R,&M);
  Hyperell_Apply_Rev_Isom(gel(M,1),gel(M,2),gel(M,3),g,&u,&v);
  if(gequal0(gel(R,2)))
    R = gel(R,1);
  return mkvec2(R,mkvec2(u,v));
}

GEN
CrvHyperell(GEN C, GEN P)
{
  pari_sp av = avma;
  ulong g;
  GEN B,u,F,H;
  long vx,vy;
  if(CrvIsHyperell(C)==0)
    return gen_0;
  g = CrvGetg(C);
  if(g<=1) /* TODO g=1 -> CrvEll */
    return gen_0;
  F = CrvGetEqn(C);
  CrvGetVarsxyta(C,&vx,&vy,NULL,NULL);
  /* Get fn u of deg 2 */
  if(P)
  {
    B = Pt2Branch(C,P);
    if(BranchDeg(B)>1)
      pari_err(e_MISC,"This point or branch is not rational");
    u = CrvHyperell_hidiffs(CrvGetDiffs(C),B,g,CrvGetVars(C));
  }
  else
  {
    B = CrvGetAnyBranch(C,NULL,NULL);
    u = CrvHyperell_Quot(C);
    if(gequal(u,gen_m1))
      return gc_const(av,gen_m1);
  }
  H = CrvHyperell_aux(C,B,u,pol_x(vx),poldegree(F,vy));
  if(H==NULL)
    H = CrvHyperell_aux(C,B,u,pol_x(vy),poldegree(F,vx));
  if(CrvK_is_Q(CrvGetK(C))) /* Over Q, minimise and reduce */
    H = CrvHyperell_min_Q(H,g);
  //H = CrvHyperell_simplify(H);
  gmael(H,2,1) = FnNormalise(C,gmael(H,2,1));
  gmael(H,2,2) = FnNormalise(C,gmael(H,2,2));
  return gc_GEN(av,H);
}

GEN
crvhyperell(GEN C, GEN P)
{
  check_crv(C);
  if(P) check_crv_pt(P);
  return CrvHyperell(C,P);
}

/* crv -> pic */

static GEN
Crv_get_Mak_L_bad(GEN C, GEN D0, GEN E12)
{
  ulong g;
  long d0;
  GEN Lbad,L,L1,L3,E,bad;
  if(!CrvK_is_Q_or_NF(CrvGetK(C)))
    pari_err_IMPL("Ground fields other than number fields");
  g = CrvGetg(C);
  d0 = DivDeg(C,D0);
  if(d0<=2*g)
    pari_err(e_MISC,"deg(D0) too low");
  Lbad = cgetg(3,t_VEC);
  gel(Lbad,1) = L = cgetg(4,t_VEC);
  gel(L,1) = L1 = CrvRR(C,D0,0);
  if(DEBUGLEVEL>1) pari_printf("L1=%Ps\n",L1);
  gel(Lbad,2) = bad = denominator_v(L1,CrvGetVarx(C));
  if(DEBUGLEVEL>1) pari_printf("bad=%Ps\n",bad);
  D0 = gcopy(D0);
  gel(D0,2) = gmul(gel(D0,2),gen_2);
  gel(L,2) = CrvRR(C,D0,0);
  if(E12)
  {
    gel(L,3) = L3 = cgetg(3,t_VEC);
    E = gel(E12,1);
    CheckDivIsEffectiveDeg(C,E,d0-g);
    gel(L3,1) = CrvRR(C,famatD_sub(C,D0,E),0);
    E = gel(E12,2);
    CheckDivIsEffectiveDeg(C,E,d0-g);
    gel(L3,2) = CrvRR(C,famatD_sub(C,D0,E),0);
  }
  else
    gel(L,3) = gen_0;
  return Lbad;
}

GEN
CrvPic(GEN C, GEN p, GEN a, long e, GEN D0, GEN E12)
{
  pari_sp av = avma;
  GEN Cp,Lbad,Lp,J;
  long g,d0;
  D0 = Div2Mat(D0);
  if(!CrvK_is_Q(CrvGetK(C)))
    pari_err_IMPL("Ground fields other than Q");
  g = CrvGetg(C);
  d0 = DivDeg(C,D0);
  if(d0<=2*g)
    pari_err(e_MISC,"deg(D0) too low");
  Cp = CrvRed(C,p);
  if(CrvGetg(Cp)<g)
    pari_err(e_MISC,"Bad reduction at this prime");
  Lbad = Crv_get_Mak_L_bad(C,D0,E12);
  Lp = CrvZeta(Cp,NULL,1,0);
  J = PicInit(CrvGetEqn(C),cgetg(1,t_VEC),g,d0,gel(Lbad,1),gel(Lbad,2),p,a,e,Lp);
  return gc_upto(av,J);
}

long
CrvFF_minext_nbpts(GEN Lp, GEN q, GEN mini)
{ /* smallest a : #C(Fq^a) >= mini */
  pari_sp av = avma;
  GEN D,Z,S;
  long n,i;
  D = gmul(deg1pol_shallow(gen_1,gen_m1,0),deg1pol_shallow(q,gen_m1,0));
  Z = gdiv(polrecip(Lp),D);
  n = degpol(Lp);
  S = rfrac_to_ser(Z,n+2);
  S = glog(S,0);
  for(i=1;;i++)
  {
    if(i>=n)
    {
      n <<= 1;
      S = rfrac_to_ser(Z,n+2);
      S = glog(S,0);
    }
    if(cmpii(gmulgs(polcoef(S,i,0),i),mini)>=0)
      return gc_long(av,i);
  }
  return -1;
}

GEN
DivPushMakInit(GEN C, GEN p, GEN aP, GEN D0, ulong d0, GEN L, GEN bad, GEN Lp)
{
  pari_sp av = avma;
  GEN Auts,fC,pe,T,aT,J,D02,VP,VP1,VPn,V2,KV2,PJ,Va;
  ulong g,n,fP,d;
  long va,vT,e;
  Auts = cgetg(1,t_VEC);
  g = CrvGetg(C);
  vT = CrvGetVara(C);
  fP = 1; Va = aT = NULL;
  fC = CrvGetEqn(C);
  if(aP)
  {
    Va = gel(aP,1);
    va = itos(Va);
    if(typ(gel(aP,2))==t_INTMOD)
    {
      aT = liftint(gel(aP,2));
      fC = gsubst(lift0(fC,va),va,aT);
      bad = gsubst(lift0(bad,va),va,aT);
      aP = NULL; /* Done with aT */
    }
    else
    {
      aT = gel(aP,2);
      fP = FF_f(aT);
    }
  }
  d = CrvFF_minext_nbpts(Lp,powiu(p,fP),utoi(10*d0)) * fP;
  T = init_Fq(p,d,vT); /* Model for Fq */
  if(aP) /* More work to figure out embedding? */
  {
    aT = FqX_roots(FF_minpoly(aT),T,p);
    if(lg(aT)==1)
      pari_err_BUG("DivPushMakInit (residue field does not embed in Fq)");
    aT = gel(aT,1); /* Generator of FP embedded into Fq */
    aT = gmodulo(aT,T);
    fC = lift0(gsubst(lift0(fC,va),va,aT),vT); /* Push eqn of C into Fq */
    bad = lift0(gsubst(lift0(bad,va),va,aT),vT); /* Push eqn of C into Fq */
  }
  if(aT)
  {
    aT = mkvec2(Va,aT);
    L = vec_append(L,aT); /* Tell PicInit to apply embedding */
  }
  e = 1; pe = p; // TODO higher prec?
  J = PicInit(fC,Auts,g,d0,L,bad,p,T,1,Lp);
  V2 = JgetV(J,2); KV2 = JgetKV(J,2);
  PJ = cgetg(aT?6:5,t_VEC);
  gel(PJ,1) = C;
  gel(PJ,2) = J;
  if(aT)
    gel(PJ,5) = aT;
  gel(PJ,3) = D02 = Div2MatCopy(D0);
  gel(D02,2) = gmul(gel(D02,2),gen_2); /* 2*D0 */
  gel(PJ,4) = VP = cgetg(d0+1,t_VEC); /* [ V2(-n*P) | n=1..d0 ], where P = 1st eval pt in Mak model of J */
  VP1 = PicSubspaceVanishAt(V2,mkvecsmall(1),T,pe,p,e);
  gel(VP,1) = VP1;
  d0 = Jgetd0(J); g = Jgetg(J);
  for(n=2;n<=d0;n++)
  {
    VPn = DivAdd(gel(VP,n-1),VP1,4*d0+1-g-n,T,pe,p,0,0);
    VPn = DivSub(V2,VPn,KV2,2*d0+1-g-n,T,p,e,pe,2);
    gel(VP,n) = VPn;
  }
  return gc_GEN(av,PJ);
}

GEN
PJ_get_J(GEN PJ)
{
  return gel(PJ,2);
}

GEN
PJ_get_p(GEN PJ)
{
  return Jgetp(PJ_get_J(PJ));
}

GEN
DivPushMak(GEN PJ, GEN D)
{
  pari_sp av = avma;
  GEN C,J,aT,P,v,vars,T,pe,p,Z,V2,KV2,W,Pi,Di,Li,D02,VP;
  ulong n,i,g,d0,di;
  long e;
  C = gel(PJ,1);
  J = gel(PJ,2);
  D = Div2Mat(D);
  P = gel(D,1);
  v = gel(D,2);
  n = lg(P);
  vars = CrvGetxy(C);
  JgetTpe(J,&T,&pe,&p,&e);
  g = Jgetg(J);
  d0 = Jgetd0(J);
  V2 = JgetV(J,2);
  KV2 = JgetKV(J,2);
  Z = JgetZ(J);
  D02 = gel(PJ,3);
  VP = gel(PJ,4);
  aT = lg(PJ)==6?gel(PJ,5):NULL;
  W = cgetg(n,t_VEC);
  for(i=1;i<n;i++)
  {
    Pi = gel(P,i);
    di = PtDeg(C,Pi);
    if(di>d0)
      pari_err(e_MISC,"Point degree too high");
    Di = famatD_sub(C,D02,Pt2Div(Pi)); /* 2D0-Pi */
    Li = CrvRR(C,Di,0); // TODO have FnsEval avvecept [num,den]
    Li = FnsEvalAt_Rescale(Li,Z,vars,T,p,e,pe,aT);
    if(di<d0)
    {
      Li = DivAdd(Li,gel(VP,d0-di),3*d0+1-g,T,pe,p,0,0);
      Li = DivSub(V2,Li,KV2,d0+1-g,T,p,e,pe,2);
    }
    gel(W,i) = Li;
  }
  W = PicLC(J,gneg(v),W);
  W = PicChord(J,W,PicMul(J,gel(VP,d0),vecsum(v),2),0);
  return gc_upto(av,W);
}

/* Torsion in Jac(C) */

GEN
DivIsPpal(GEN C, GEN D)
{
  pari_sp av = avma;
  GEN L;
  D = Div2MatCopy(D);
  if(DivDeg(C,D))
    return gc_const(av,gen_0);
  gel(D,2) = gneg(gel(D,2));
  L = CrvRR(C,D,0);
  if(lg(L)==1)
    return gc_const(av,gen_0);
  return gc_GEN(av,gel(L,1));
}

GEN
crvdivisprincipal(GEN C, GEN D)
{
  check_crv(C);
  check_crv_div(D);
  return DivIsPpal(C,D);
}

GEN
DivIsTorsion_RR(GEN C, GEN D, GEN B)
{
  pari_sp av = avma;
  GEN Dn,V,L,f,N;
  ulong v,m,i,vi;
  Dn = cgetg(3,t_VEC);
  gel(Dn,1) = gel(D,1);
  V = gel(D,2);
  f = NULL; /* Torsion certif */
  B = gcopy(B);
  m = lg(gel(B,1));
  for(i=m-1;i;i--)
  {
    vi = itou(gcoeff(B,i,2));
    for(v=0;v<vi;v++)
    {
      gcoeff(B,i,2) = stoi(v);
      gel(Dn,2) = gmul(V,negi(factorback(B)));
      L = CrvRR(C,Dn,0);
      if(lg(L)>1)
      { /* v is the exact exponent */
        f = gel(L,1);
        break;
      }
    }
    if(v==vi)
      gcoeff(B,i,2) = stoi(vi); /* vi was the best exponent */
  }
  if(f)
    return gc_GEN(av,mkvec2(factorback(B),f));
  N = factorback(B);
  gel(Dn,2) = gmul(V,negi(N));
  L = CrvRR(C,Dn,0);
  if(lg(L)>1)
    return gc_GEN(av,mkvec2(N,gel(L,1)));
  return gc_const(av,gen_0);
}

static GEN
DivIsTorsion_init_end(GEN C, GEN p1, GEN n1, GEN Lp1, GEN aP1, GEN p2, GEN n2, GEN Lp2, GEN aP2, GEN MakMin)
{
  GEN B,X,PJ,P,D0,Lbad,L,bad,D02;
  ulong g,dP,d0;
  B = TorsBound_combine(mkvec2(p1,n1),mkvec2(p2,n2));
  X = cgetg(5,t_VEC);
  gel(X,1) = C;
  gel(X,2) = B;
  gel(X,3) = MakMin;
  if(cmpii(factorback(B),MakMin)>=0)
  {
    P = CrvGetAnyPt(C); // Used to construct D0. TODO better choice?
    dP = PtDeg(C,P);
    g = CrvGetg(C);
    d0 = (2*g)/dP + 1;
    D0 = gtomat(mkvec2(P,utoi(d0)));
    d0 *= dP;
    Lbad = Crv_get_Mak_L_bad(C,D0,NULL);
    L = gel(Lbad,1); bad = gel(Lbad,2);
    D02 = gcopy(D0);
    gel(D02,2) = gmul(gel(D0,2),gen_2);
    gel(L,2) = CrvRR(C,D02,0);
    gel(L,3) = gen_0;
    gel(X,4) = PJ = cgetg(3,t_VEC);
    // TODO parallel
    gel(PJ,1) = DivPushMakInit(C,p1,aP1,D0,d0,L,bad,Lp1);
    gel(PJ,2) = DivPushMakInit(C,p2,aP2,D0,d0,L,bad,Lp2);
    B = factorback(B);
    if(gvaluation(B,p1)>0 && gvaluation(B,p2)==0)
    { /* Swap */
      B = gel(PJ,1);
      gel(PJ,1) = gel(PJ,2);
      gel(PJ,2) = B;
    }
  }
  else
    gel(X,4) = gen_0;
  return X;
}

GEN
DivIsTorsion_init_Q(GEN C, GEN MakMin)
{
  pari_sp av = avma;
  GEN p,Lp,p1,p2,n1,n2,Lp1,Lp2;
  forprime_t iterp;
  forprime_init(&iterp,gen_2,NULL);
  for(p1=p2=Lp1=Lp2=NULL;;)
  {
    p = forprime_next(&iterp);
    if(DEBUGLEVEL) pari_printf("DivIsTorsion_init_Q: trying p = %Ps\n",p);
    Lp = CrvZeta(C,p,1,0);
    if(gequal0(Lp))
    {
      if(DEBUGLEVEL) pari_printf("Bad reduction at p=%Ps\n",p);
      continue;
    }
    if(p1)
    {
      p2 = p;
      n2 = poleval(Lp,gen_1);
      Lp2 = Lp;
      break;
    }
    p1 = gcopy(p);
    n1 = poleval(Lp,gen_1);
    Lp1 = Lp;
  }
  return gc_GEN(av,DivIsTorsion_init_end(C,p1,n1,Lp1,NULL,p2,n2,Lp2,NULL,MakMin));
}

GEN
CrvBaseChange(GEN C, GEN BaseChange)
{
  GEN F;
  long t,a;
  F = CrvGetEqn(C);
  CrvGetVarsxyta(C,NULL,NULL,&t,&a);
  return CrvInit(F,t,a,BaseChange);
}

GEN
DivIsTorsion_init_Q_Basechange(GEN K, GEN C, GEN MakMin)
{
  pari_sp av = avma;
  ulong i,m,f;
  GEN p,pK,Lp,p1,p2,aP1,aP2,P,aP,nP,n,n1,n2,Lp1,Lp2,vK,CK;
  forprime_t iterp;
  vK = stoi(nf_get_varn(K));
  CK = CrvBaseChange(C,K);
  forprime_init(&iterp,gen_2,NULL);
  for(p1=p2=Lp1=Lp2=aP1=aP2=NULL;;)
  {
    p = forprime_next(&iterp);
    if(DEBUGLEVEL) pari_printf("DivIsTorsion_init_Q: trying p = %Ps\n",p);
    Lp = CrvZeta(C,p,1,0);
    if(gequal0(Lp))
    {
      if(DEBUGLEVEL) pari_printf("Bad reduction at p=%Ps\n",p);
      continue;
    }
    pK = idealprimedec(K,p);
    m = lg(pK);
    for(n=NULL,i=1;i<m;i++)
    {
      f = pr_get_f(gel(pK,i));
      nP = ZX_resultant(Lp,gadd(gpowgs(pol_x(0),f),gen_m1));
      if(DEBUGLEVEL) pari_printf("#J(FP)=%Ps (NP=%Ps^%ld)\n",nP,p,f);
      n = n?gcdii(n,nP):nP;
    }
    P = gel(pK,1);
    aP = mkvec2(vK,nfmodpr(K,pol_x(nf_get_varn(K)),P));
    Lp = CrvZeta_Basechange(Lp,pr_get_f(P));
    if(p1)
    {
      p2 = p;
      n2 = n;
      aP2 = aP;
      Lp2 = Lp;
      break;
    }
    p1 = gcopy(p);
    n1 = n;
    aP1 = aP;
    Lp1 = Lp;
  }
  return gc_GEN(av,DivIsTorsion_init_end(CK,p1,n1,Lp1,aP1,p2,n2,Lp2,aP2,MakMin));
}

GEN
DivIsTorsion_init_nf(GEN K, GEN C, GEN MakMin)
{
  pari_sp av = avma;
  ulong NP,p,m,i,fP;
  GEN P,ip,LP,n,aP,p1,n1,Lp1,aP1,p2,n2,Lp2,aP2,dec,vK;
  vK = stoi(nf_get_varn(K));
  for(NP=2,p1=p2=n1=n2=Lp1=Lp2=aP1=aP2=NULL;;NP++)
  {
    if(!uisprimepower(NP,&p))
      continue;
    if(DEBUGLEVEL) printf("DivIsTors_init: looking for primes of norm %lu\n",NP);
    ip = utoi(p);
    if(p1 && gequal(p1,ip))
      continue;
    dec = idealprimedec(K,ip);
    m = lg(dec);
    for(n=NULL,i=1;i<m;i++)
    {
      P = gel(dec,i);
      fP = pr_get_f(P);
      if(upowuu(p,fP)!=NP)
        continue;
      LP = CrvZeta(C,P,1,0);
      if(!gequal0(LP))
      {
        n = poleval(LP,gen_1);
        aP = mkvec2(vK,nfmodpr(K,pol_x(nf_get_varn(K)),P));
        break;
      }
      if(DEBUGLEVEL) pari_printf("Bad reduction mod %Ps\n",P);
    }
    if(n==NULL)
      continue;
    if(p1)
    {
      p2 = ip;
      n2 = n;
      Lp2 = LP;
      aP2 = aP;
      break;
    }
    p1 = ip;
    n1 = n;
    Lp1 = LP;
    aP1 = aP;
  }
  return gc_GEN(av,DivIsTorsion_init_end(C,p1,n1,Lp1,aP1,p2,n2,Lp2,aP2,MakMin));
}

GEN
DivIsTorsion_init(GEN C, GEN BaseChange, GEN MakMin)
{
  pari_sp av = avma;
  GEN Kdata,CK,B;
  if(CrvGetg(C)==0)
  {
    CK = BaseChange ? CrvBaseChange(C,BaseChange) : C;
    B = cgetg(3,t_MAT);
    gel(B,1) = gel(B,2) = cgetg(1,t_COL);
    return gc_GEN(av,mkvec4(CK,B,gen_0,gen_0));
  }
  if(MakMin==NULL)
    MakMin = utoi(10);
  switch(CrvK_GetType(CrvGetK(C),&Kdata))
  {
    case FIELD_Q:
      if(BaseChange)
        return gc_GEN(av,DivIsTorsion_init_Q_Basechange(BaseChange,C,MakMin));
      return gc_GEN(av,DivIsTorsion_init_Q(C,MakMin));
    case FIELD_NF:
      if(BaseChange)
        pari_err_IMPL("Base change from number field othe than Q");
     return gc_GEN(av,DivIsTorsion_init_nf(Kdata,C,MakMin));
    default:
      pari_err_IMPL("Ground fields other than number fields");
    return NULL;
  }
}

static int
Z_is_power_of(GEN n, GEN p)
{
  pari_sp av = avma;
  long v;
  if(gequal0(n))
    return 0;
  v = gvaluation(n,p);
  return gc_int(av,gequal(n,powis(p,v)));
}

GEN
DivPushMak_order(GEN PJ, GEN D, GEN B)
{
  pari_sp av = avma;
  GEN W,J,n;
  W = DivPushMak(PJ,D);
  J = PJ_get_J(PJ);
  n = PicTorsOrd(J,W,B);
  return gc_upto(av,n);
}

GEN
DivIsNTorsion(GEN C, GEN D, GEN n) // TODO use in gp
{
  pari_sp av = avma;
  GEN Dn,L;
  if(DEBUGLEVEL) pari_printf("Divistorsion: testing order %Ps by RR\n",n);
  Dn = Div2MatCopy(D);
  gel(Dn,2) = gmul(gel(D,2),negi(n));
  L = CrvRR(C,Dn,0);
  return lg(L)==2 ? gc_GEN(av,mkvec2(n,gel(L,1))) : gc_const(av,gen_0);
}

GEN
DivIsTorsion(GEN TorsBoundData, GEN D)
{
  pari_sp av = avma;
  GEN C,B,MinMak,PJ,PJ1,fan1,n1,p1,PJ2,fan2,n2,p2,B2,n;
  long Bvp1;
  if(lg(TorsBoundData)==5) C = gel(TorsBoundData,1);
  else { C = TorsBoundData; TorsBoundData = NULL; }
  D = famatD_reduce(C,D);
  /* D==0 ? */
  if(lg(gel(D,1))==1)
    return mkvec2(gen_1,gen_1);
  /* deg(D)<>0 ? */
  if(DivDeg(C,D))
  {
    if(DEBUGLEVEL) printf("DivIsTorsion: nonzero degree\n");
    return gc_const(av,gen_0);
  }
  if(TorsBoundData==NULL)
    TorsBoundData = DivIsTorsion_init(C,NULL,NULL);
  /* Unpack data */
  B = gel(TorsBoundData,2);
  MinMak = gel(TorsBoundData,3);
  PJ = gel(TorsBoundData,4);
  if(gequal0(PJ)) /* No Mak data ? Then rely on RR */
  {
    if(DEBUGLEVEL) printf("Divistorsion: Using Riemann-Roch method\n");
    //TODO sort B!!!! TODO
    return gc_GEN(av,DivIsTorsion_RR(C,D,B));
  }
  /* Check that ord(D) | B on J1 */
  PJ1 = gel(PJ,1);
  p1 = PJ_get_p(PJ1);
  if(DEBUGLEVEL) pari_printf("Divistorsion: Using Makdisi mod %Ps\n",p1);
  fan1 = DivPushMak_order(PJ1,D,B);
  if(DEBUGLEVEL) pari_printf("Divistorsion: order %Ps mod %Ps\n",fan1,p1);
  if(typ(fan1)==t_INT && gequal0(fan1))
  {
    if(DEBUGLEVEL) printf("Divistorsion: order violates bound\n");
    return gc_const(av,gen_0);
  }
  n1 = factorback(fan1);
  Bvp1 = gvaluation(factorback(B),p1); // If D is tors, then ord(D) = p1^x * n1, x<=Bvp1
  if(Bvp1==0 && cmpii(n1,MinMak)<0) /* n1 small, check if it is correct order */
    return gc_upto(av,DivIsNTorsion(C,D,n1));
  PJ2 = gel(PJ,2);
  p2 = PJ_get_p(PJ2);
  B2 = famat_reduce(famat_mul(fan1,to_famat(p1,stoi(Bvp1-gvaluation(n1,p1))))); /* Bound on order, assuming order n1 mop p1 */
  if(DEBUGLEVEL) pari_printf("Divistorsion: new bound %Ps\n",B2);
  fan2 = DivPushMak_order(PJ2,D,B2);
  if(DEBUGLEVEL) pari_printf("Divistorsion: order %Ps mod %Ps\n",fan2,p2);
  if(typ(fan2)==t_INT && gequal0(fan2))
    return gc_const(av,gen_0); // Incompatible orders
  n2 = factorback(fan2);
  n = lcmii(n1,n2); // If D is tors, then ord(D) = n.
  if(!Z_is_power_of(diviiexact(n,n1),p1))
    return gc_const(av,gen_0);
  if(!Z_is_power_of(diviiexact(n,n2),p2))
    return gc_const(av,gen_0);
  return gc_upto(av,DivIsNTorsion(C,D,n));
}

/* Symbolic integration of algebraic functions */

GEN
Fn_deriv_x(GEN C, GEN f)
{
  pari_sp av = avma;
  GEN F,mdydx,fx;
  long x,y;
  check_crv(C);
  CrvGetVarsxyta(C,&x,&y,NULL,NULL);
  F = CrvGetEqn(C);
  mdydx = gdiv(deriv(F,x),deriv(F,y));
  fx = gsub(deriv(f,x),gmul(deriv(f,y),mdydx));
  fx = FnNormalise(C,fx);
  return gc_upto(av,fx);
}

GEN
crvderiv(GEN C, GEN f)
{
  check_crv(C);
  check_crv_fn(C,f);
  return Fn_deriv_x(C,f);
}

GEN
Diffto3(GEN C, GEN w)
{ /* Find f in K(C) : w-df only has simple poles.
     Returns [f,w-df,residues(w)], or [] if no such f exists. */
  pari_sp av = avma;
  GEN D,DP,Dn,L,B,M,L1,f,c,der;
  ulong n,m,i,j;
  long x,y,t,a;
  long precm1 = -1;
  w = FnNormalise(C,w);
  D = DiffResidueDiv(C,w,1,NULL);
  DP = gel(D,1); Dn = gel(D,2); m = lg(Dn);
  if(m==1)
  {
    f = mkvec3(gen_0,w,gel(D,3));
    return gc_GEN(av,f);
  }
  for(i=1;i<m;i++)
    gel(Dn,i) = gsub(gen_m1,gel(Dn,i));
  L = CrvRR(C,D,0); // TODO 0->1
  n = lg(L);
  if(n==1)
  {
    set_avma(av);
    return cgetg(1,t_VEC);
  }
  der = cgetg(n+1,t_VECSMALL);
  CrvGetVarsxyta(C,&x,&y,&t,&a);
  L1 = cgetg(n+1,t_VEC); // L and then w
  for(i=1;i<n;i++)
  {
    gel(L1,i) = gel(L,i);
    der[i] = -1;
  }
  gel(L1,n) = w;
  der[n] = 0;
  M = cgetg(m,t_COL);
  for(j=1;j<m;j++)
  {
    B = Pt2Branch(C,gel(DP,j));
    gel(M,j) = FnsBranchMat(B,L1,NULL,2,&precm1,1,der,x,y,t,a);
  }
  M = matconcat(M);
  M = ker(M);
  m = lg(M);
  for(j=1;j<m;j++)
  {
    if(!gequal0(gcoeff(M,n,j)))
    {
      M = gel(M,j);
      f = gen_0;
      for(i=1;i<n;i++)
      {
        c = gdiv(gel(M,i),gel(M,n));
        f = gsub(f,gmul(c,gel(L,i)));
      }
      w = gsub(w,Fn_deriv_x(C,f));
      return gc_GEN(av,mkvec3(f,w,gel(D,3)));
    }
  }
  set_avma(av);
  return cgetg(1,t_VEC);
}

GEN
IntAlg_Step3(GEN C, GEN w1, GEN dlogs, long identify)
{ /* Let w1*dx of 1st kind on C
     and dlogs vector of [c,f] such that w0 = w1*dx - sum c*dlog(f) is regular
     Checks whether w0==0.
     If identify, identifies w0 on basis of regular differentials. */
  pari_sp av = avma;
  GEN F,der,B,S,s,W,M,KM;
  long n,i,g,dB,prec;
  long x,y,t,a;
  CrvGetVarsxyta(C,&x,&y,&t,&a);
  n = lg(dlogs);
  F = cgetg(n+1,t_VEC);
  der = cgetg(n+1,t_VECSMALL);
  gel(F,n) = w1; der[n] = 0;
  for(i=1;i<n;i++)
  {
    gel(F,i) = gmael(dlogs,i,2);
    der[i] = -2;
  }
  g = CrvGetg(C);
  prec = 2*g-1;
  B = CrvGetAnyBranch(C,&prec,&dB);
  S = FnsBranchSers(B,F,NULL,2,&prec,1,der,x,y,t);
  s = gel(S,n);
  for(i=1;i<n;i++)
    s = gsub(s,gmul(gmael(dlogs,i,1),gel(S,i)));
  if(gval(s,t)>=prec)
    return gc_const(av,gen_0);
  if(identify==0)
    return gc_upto(av,s);
  W = CrvGetDiffs(C);
  S = FnsBranchSers(B,gel(W,1),gel(W,2),2,&prec,1,NULL,x,y,t);
  S = gconcat(S,s);
  M = Sers2Mat(S,0,prec,dB,t,a);
  KM = ker(M);
  if(lg(KM)==1||gequal0(gcoeff(KM,g+1,1)))
    pari_err_BUG("IntAlg_step_3");
  KM = gel(KM,1);
  s = gel(KM,g+1);
  setlg(KM,g+1);
  KM = gdiv(KM,gneg(s));
  return gc_GEN(av,KM);
}

/* de Rham cohomology */

static GEN
deRham_cup_series(GEN s, GEN S, long t, GEN A, long a)
{
  GEN r;
  r = gmul(s,S);
  r = polcoef(r,-1,t);
  if(A)
  {
    r = lift0(r,a);
    r = RgXQ_trace(r,A);
  }
  return r;
}

GEN
deRham_init(GEN C, GEN D)
{
  pari_sp av = avma;
  GEN Ddx,LD,PD,D1,D2,WD1,WDden,R,col,r,KR,P,w,B,dPD,der,MB,KB,H,M,AD,A,KRB,Sj,N,KN,X,W,Wden,WB;
  ulong i,j,k,m,nD,nWD1,nLD,nKR,s,g;
  long x,y,t,a;
  long dP,prec,dB;
  g = CrvGetg(C);
  CrvGetVarsxyta(C,&x,&y,&t,&a);
  if(D==NULL)
  {
    prec = 2*g;
    B = CrvGetAnyBranch(C,&prec,NULL);
    D = mkvec2(B,stoi(prec));
  }
  D = Div2MatCopy(D);
  if(!DivIsEffective(D))
    pari_err(e_MISC,"Divisor must be effective");
  if(DivDeg(C,D)<=2*g-2)
    pari_err(e_MISC,"Divisor degree is too low");
  Ddx = dxDiv(C);
  LD = CrvRR(C,D,1);
  nLD = lg(gel(LD,1));
  D1 = famatD_shift(D,gen_1); /* Raise all mults by 1 */
  D2 = famatD_add(C,D1,Ddx); /* D2 = D1 + (dx) */
  WD1 = CrvRR(C,D2,1); /* f in L(D2) <=> f*dx in W(D1) */
  WDden = gel(WD1,2); WD1 = gel(WD1,1); /* Common denom(x), nums(x,y) */
  nWD1 = lg(WD1);
  PD = gel(D,1); /* supp(D) */
  nD = lg(PD);
  AD = cgetg(nD,t_VEC); /* Get fields of def and degs of pts in supp(D), and turn into branches */
  dPD = cgetg(nD,t_VECSMALL);
  for(s=0,i=1;i<nD;i++)
  {
    P = gel(PD,i);
    gel(PD,i) = P = Pt2Branch(C,P);
    A = BranchGetDefPol(P);
    dP = poldegree(A,a);
    if(dP<=1)
    {
      A = NULL;
      dP = 1;
    }
    gel(AD,i) = A;
    dPD[i] = dP;
    s += dP;
  } /* s = sum_{P in supp(D)} deg(P) */
  R = cgetg(nWD1,t_MAT); /* Matrix: cols = basis of W(D1), rows = residues on K-basis */
  for(j=1;j<nWD1;j++)
  {
    gel(R,j) = col = cgetg(s+1,t_COL);
    w = gel(WD1,j);
    for(m=i=1;i<nD;i++)
    {
      P = gel(PD,i);
      dP = dPD[i];
      r = DiffResidueVal(C,w,WDden,P,NULL);
      r = lift0(r,a);
      for(k=0;k<dP;k++)
        gel(col,m++) = polcoef(r,k,a);
    }
  }
  KR = ker(R);
  KR = RgV_RgM_mul(WD1,KR); /* Differentials with no residues */
  nKR = lg(KR);
  prec = DivDeg(C,D1)+2*g-1; /* ord(w)>=prec => w=0 */
  B = CrvGetAnyBranch(C,&prec,&dB);
  /* TODO rewrite FnsBranch to aceept several denoms -> only 1 call
  der = cgetg(nLD+nKR-1,t_VECSMALL);
  for(i=1;i<nLD+nKR-1;i++)
    der[i] = i<nKR?0:-1;
  MB = FnsBranchMat(B,concat(KR,LD),NULL,2,&prec,1,der,x,y,t,a); */
  MB = FnsBranchSers(B,KR,WDden,2,&prec,1,NULL,x,y,t); /* Series of basis of KR along B */
  der = cgetg(nLD,t_VECSMALL);
  for(i=1;i<nLD;i++)
    der[i] = 1;
  MB = gconcat(MB,FnsBranchSers(B,gel(LD,1),gel(LD,2),2,&prec,0,der,x,y,t)); /* Append series of d(f) for f in basis of L(D) */
  MB = Sers2Mat(MB,gval(MB,t),prec,BranchGetDeg(B),t,a);
  KB = ker(MB); /* Relations : d(LD) in terms of KR */
  if(lg(KB)!=nLD)
    pari_err_BUG("deRham_basis");
  for(j=1;j<nLD;j++)
    setlg(gel(KB,j),nKR);
  KB = image(KB); /* nLD-1 */
  KB = suppl(KB); /* 1..nLD-2: drop. nLD-2..nKR-1: basis. */
  for(j=1;j<=2*g;j++)
    gel(KB,j) = gel(KB,nLD+j-2);
  setlg(KB,2*g+1);
  KR = RgV_RgM_mul(KR,KB); /* Basis of No-res/d(LD) */
  W = gel(C,7);
  Wden = gel(W,2); W = gel(W,1);
  M = zeromatcopy(2*g,2*g); /* Matrix of pairings KR|KR */
  N = zeromatcopy(g,2*g); /* Matrix of pairings W|KR */
  for(k=1;k<nD;k++)
  {
    B = gel(PD,k);
    A = gel(AD,k);
    prec = itos(gcoeff(D1,k,2))-1;
    KRB = FnsBranchSers(B,KR,WDden,2,&prec,1,NULL,x,y,t);
    WB = FnsBranchSers(B,W,Wden,2,&prec,1,NULL,x,y,t);
    for(j=1;j<=2*g;j++)
    {
      Sj = integ(gel(KRB,j),t);
      for(i=1;i<=2*g;i++) // TODO use antisymmetry
      {
        r = deRham_cup_series(gel(KRB,i),Sj,t,A,a);
        gcoeff(M,i,j) = k==1? r : gadd(r,gcoeff(M,i,j));
      }
      for(i=1;i<=g;i++)
      {
        r = deRham_cup_series(gel(WB,i),Sj,t,A,a);
        gcoeff(N,i,j) = k==1? r : gadd(r,gcoeff(N,i,j));
      }
    }
  }
  KN = RgM_invimage(N,scalarmat(gen_1,g));
  X = RgM_mul(shallowtrans(KN),RgM_mul(M,KN));
  for(j=1;j<=g;j++)
  {
    for(i=1;i<=j;i++)
      gcoeff(X,i,j) = gen_0;
  }
  W = RgM_invimage(shallowtrans(M),shallowtrans(N));
  H = RgM_add(KN,RgM_mul(W,X));
  H = gconcat(W,H);
  H = RgV_RgM_mul(KR,H);
  //H = RgXYV_RgX_div(H,WDden,x,y,CrvGetDegy(C));
  return gc_GEN(av,mkvec2(mkvec2(H,WDden),D));
}

GEN
deRham_decomp(GEN C, GEN H, GEN w)
{
  pari_sp av = avma;
  GEN Dw,DH,D,LD,LDden,H1,H1den,den,D1,B,L,der,M,KM,u,K1,res;
  ulong nLD,g,i;
  long prec,dB,x,y,t,a;
  CrvGetVarsxyta(C,&x,&y,&t,&a);
  g = CrvGetg(C);
  Dw = DiffResidueDiv(C,w,0,NULL);
  if(!gequal0(gel(Dw,3)))
    pari_err(e_MISC,"Nonzero residue");
  setlg(Dw,3);
  gel(Dw,2) = gneg(gel(Dw,2));
  DH = gel(H,2);
  D = famatD_sup(C,DH,famatD_shift(Dw,gen_m1));
  LD = CrvRR(C,D,1);
  LDden = gel(LD,2); LD = gel(LD,1);
  nLD = lg(LD);
  H1 = gel(H,1);
  H1den = gel(H1,2); H1 = gel(H1,1);
  den = glcm(LDden,H1den);
  H1 = gmul(H1,RgX_div(den,H1den));
  LD = gmul(LD,RgX_div(den,LDden));
  w = gmul(w,den);
  D1 = famatD_shift(D,gen_1);
  prec = 2*g-1+DivDeg(C,D1);
  B = CrvGetAnyBranch(C,&prec,&dB);
  L = gconcat(LD,H1);
  L = gconcat(L,w);
  der = cgetg(nLD+2*g+1,t_VECSMALL);
  for(i=1;i<=nLD+2*g;i++)
    der[i] = i<nLD?-1:0;
  M = FnsBranchMat(B,L,den,2,&prec,1,der,x,y,t,a);
  KM = ker(M);
  if(lg(KM)!=3)
    pari_err_BUG("deRham_decomp");
  KM = gel(KM,2);
  u = ginv(gneg(gel(KM,nLD+2*g)));
  setlg(KM,2*g+nLD);
  KM = gmul(KM,u);
  res = cgetg(3,t_VEC);
  gel(res,1) = K1 = cgetg(2*g+1,t_COL);
  for(i=1;i<=2*g;i++)
    gel(K1,i) = gcopy(gel(KM,nLD+i-1));
  setlg(KM,nLD);
  gel(res,2) = RgXY_RgX_div(RgV_RgC_mul(LD,KM),den,CrvGetVarx(C),CrvGetVary(C),CrvGetDegy(C));
  return gc_upto(av,res);
}

GEN
deRham_pairing(GEN C, GEN H, GEN w, GEN h)
{
  pari_sp av = avma;
  ulong g,i;
  GEN c;
  w = gel(deRham_decomp(C,H,w),1);
  h = gel(deRham_decomp(C,H,h),1);
  c = gen_0;
  g = CrvGetg(C);
  for(i=1;i<=g;i++)
  {
    c = gadd(c,gmul(gel(w,i),gel(h,g+i)));
    c = gsub(c,gmul(gel(w,g+i),gel(h,i)));
  }
  return gc_upto(av,c);
}
