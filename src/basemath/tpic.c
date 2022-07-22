#include "pari.h"
#include "paripriv.h"

#define DEBUGLEVEL DEBUGLEVEL_pic

/* Arithmetic in Zq[t]/(p^e,t^h), Zq=Zp[a]/T(a) TODO optimise!!! */

GEN ZqXn_0(ulong h, long vt, long va)
{
  GEN A,Fq0;
  ulong i;
  A = cgetg(h+2,t_POL);
  A[1] = 0;
  setsigne(A,0);
  setvarn(A,vt);
  Fq0 = pol_0(va);
  for(i=0;i<h;i++)
    gel(A,i+2) = Fq0;
  return A;
}

GEN ZqXn_from_Zq(GEN x, ulong h, long vt)
{
  GEN A,Fq0;
  ulong i;
  long va = varn(x);
  A = cgetg(h+2,t_POL);
  A[1] = 0;
  setsigne(A,0);
  setvarn(A,vt);
  gel(A,2) = gcopy(x);
  if(h==1) return A;
  Fq0 = pol_0(va);
  for(i=1;i<h;i++)
    gel(A,i+2) = Fq0;
  return A;
}

GEN ZqXn_from_Z(GEN x, ulong h, long vt, long va)
{
  return ZqXn_from_Zq(scalarpol(x,va),h,vt);
}

GEN ZqXn_1(ulong h, long vt, long va)
{
  return ZqXn_from_Zq(pol_1(va),h,vt);
}

GEN ZqXn_setprec(GEN A, ulong h2, long vT)
{
  ulong m1,h1,i;
  GEN B;
  m1 = lg(A);
  h1 = m1-2;
  B = cgetg(h2+2,t_POL);
  B[1] = 0;
  setsigne(B,signe(A));
  setvarn(B,varn(A));
  for(i=0;i<h2;i++)
    gel(B,i+2) = i<h1 ? gcopy(gel(A,i+2)) : pol_0(vT);
  return B;
}

GEN ZqXn_red_shallow(GEN A, GEN T, GEN pe)
{
  ulong m,i;
  m = lg(A);
  for(i=2;i<m;i++)
    gel(A,i) = T ? Fq_red(gel(A,i),T,pe) : FpX_red(gel(A,i),pe);
  return A;
}

GEN ZqXn_red(GEN A, GEN T, GEN pe)
{
  GEN B;
  ulong m,i;
  m = lg(A);
  B = cgetg(m,t_POL);
  B[1] = 0;
  setsigne(B,signe(A));
  setvarn(B,varn(A));
  for(i=2;i<m;i++)
    gel(B,i) = T ? Fq_red(gel(A,i),T,pe) : FpX_red(gel(A,i),pe);
  return B;
}

GEN ZqXn_negred(GEN A, GEN pe)
{
  GEN B;
  ulong m,i;
  m = lg(A);
  B = cgetg(m,t_POL);
  B[1] = 0;
  setsigne(B,signe(A));
  setvarn(B,varn(A));
  for(i=2;i<m;i++)
    gel(B,i) = FpX_neg(gel(A,i),pe);
  return B;
}

GEN ZqXn_add(GEN A, GEN B)
{
  GEN C;
  ulong m,i;

  m = lg(A);
  C = cgetg(m,t_POL);
  C[1] = 0;
  setsigne(C,1);
  setvarn(C,varn(A));
  for(i=2;i<m;i++)
    gel(C,i) = ZX_add(gel(A,i),gel(B,i));
  return C;
}

GEN ZqXn_sub(GEN A, GEN B)
{
  GEN C;
  ulong m,i;

  m = lg(A);
  C = cgetg(m,t_POL);
  C[1] = 0;
  setsigne(C,1);
  setvarn(C,varn(A));
  for(i=2;i<m;i++)
    gel(C,i) = ZX_sub(gel(A,i),gel(B,i));
  return C;
}

GEN ZqXn_mul(GEN A, GEN B, GEN T, GEN pe)
{ // TODO try Karatsuba
  pari_sp av = avma;
  ulong m,h,i,j;
  GEN C,c;

  m = lg(A);
  h = m-2;
  C = cgetg(m,t_POL);
  C[1] = 0;
  setsigne(C,1);
  setvarn(C,varn(A));
  for(j=0;j<h;j++)
  {
    c = ZX_mul(gel(A,2),gel(B,j+2));
    for(i=1;i<=j;i++)
      c = ZX_add(c,ZX_mul(gel(A,i+2),gel(B,j+2-i)));
    gel(C,j+2) = Fq_red(c,T,pe);
  }
  return gerepilecopy(av,C);
}

GEN ZqXn_inv(GEN A, GEN T, GEN pe, GEN p, long e)
{
  pari_sp av = avma;
  GEN Fq0,B,AB,C,c;
  ulong m,h,k,k2,i,j;

  Fq0 = pol_0(varn(T));
  m = lg(A);
  h = m-2;
  B = cgetg(m,t_POL);
  B[1] = 0;
  setsigne(B,1);
  setvarn(B,varn(A));
  gel(B,2) = ZpXQ_inv(gel(A,2),T,p,e);
  for(j=3;j<m;j++) gel(B,j) = Fq0;
  k = 1; // Inverse correct up to O(t^k)
  // TODO better steps
  while(k<h)
  {
    k2 = k*2;
    // -A*B mod t^k
    if(k2>h) k2=h;
    AB = cgetg(k2+2,t_POL);
    AB[1] = 0;
    setsigne(AB,1);
    setvarn(AB,varn(A));
    for(j=0;j<k2;j++)
    {
      c = ZX_mul(gel(B,2),gel(A,j+2));
      for(i=1;i<=j && i<k;i++)
        c = ZX_add(c,ZX_mul(gel(B,i+2),gel(A,j+2-i)));
      c = Fq_red(c,T,pe);
      gel(AB,j+2) = ZX_neg(c);
    }
    // 2-A*B
    gmael(AB,2,2) = addii(gmael(AB,2,2),gen_2);
    // B*(2-A*B)
    C = cgetg(k+2,t_POL);
    C[1] = 0;
    setsigne(C,1);
    setvarn(C,varn(A));
    for(j=0;j<k2;j++)
    {
      c = ZX_mul(gel(B,2),gel(AB,j+2));
      for(i=1;i<=j && i<k;i++)
        c = ZX_add(c,ZX_mul(gel(B,i+2),gel(AB,j+2-i)));
      gel(C,j+2) = Fq_red(c,T,pe);
    }
    for(j=0;j<k2;j++) gel(B,j+2) = gel(C,j+2);
    k = k2;
  }
  return gerepilecopy(av,B);
}

GEN ZqXn_div(GEN A, GEN B, GEN T, GEN pe, GEN p, long e)
{
  // TODO can do better
  return ZqXn_mul(A,ZqXn_inv(B,T,pe,p,e),T,pe);
}

long
ZqXn_is0mod(GEN x, GEN p)
{
  pari_sp av = avma;
  GEN red;
  long res;
  if(typ(x)==t_POL)
  {
    if(typ(gel(x,2))==t_POL)
      x = gel(x,2); // COnstant coef of series
    red = FpX_red(x,p);
  }
  else
    red = Fp_red(x,p);
  res = gequal0(red);
  /* signe(red) */
  avma = av;
  return res;
  /* return gc_bool(av,...); */
}

/* Linear algebra over Zq[t]/(p^e,t^h) */

GEN ZqXnM_mul(GEN A, GEN B, GEN T, GEN pe)
{ // TODO Strassen?
  pari_sp av = avma;
  long m,n,r,s,i,j,k;
  GEN C,c;

  RgM_dimensions(A,&m,&r);
  RgM_dimensions(B,&s,&n);
  if(n==0) return cgetg(1,t_MAT);
  if(r!=s) pari_err(e_DIM,"ZqXnM_mul");
  if(r==0) return gcopy(B);
  C = cgetg(n+1,t_MAT);
  for(j=1;j<=n;j++)
  {
    gel(C,j) = cgetg(m+1,t_COL);
    for(i=1;i<=m;i++)
    {
      c = ZqXn_mul(gcoeff(A,i,1),gcoeff(B,1,j),T,pe);
      for(k=2;k<=r;k++)
        c = ZqXn_add(c,ZqXn_mul(gcoeff(A,i,k),gcoeff(B,k,j),T,pe));
      s = lg(c);
      for(k=2;k<s;k++)
        gel(c,k) = FpX_red(gel(c,k),pe);
      gcoeff(C,i,j) = c;
    }
  }
  return gerepilecopy(av,C);
}

GEN
ZqXnM_inv(GEN A, GEN T, GEN pe, GEN p, long e)
{
  pari_sp av = avma, avk;
  ulong n,i,j,k;
  ulong h,vt,va;
  GEN B,col,l,col2,C;
  GEN I;
  GEN R0,R1;

  n = lg(A)-1;
  if(n==0) return cgetg(1,t_MAT);
  I = cgetg(n+1,t_VECSMALL); /* Vector of permutation of rows */
  for(i=1;i<=n;i++) I[i] = i;
  B = gcoeff(A,1,1);
  h = lg(B)-2;
  vt = varn(B);
  va = varn(gel(B,2));
  R0 = ZqXn_0(h,vt,va);
  R1 = ZqXn_1(h,vt,va);
  B = cgetg(n+1,t_MAT);
  /* Phase 1: to U1 form */
  for(k=n;k;k--)
  {
    avk = avma;
    col = cgetg(2*n+1,t_COL);
    /* Cols n to k+1 processed, now do col k */
    for(i=1;i<=n;i++)
    {
      gel(col,i) = gcoeff(A,i,k);
      gel(col,i+n) = i==k? R1 : R0;
    }
    /* Col is now vcat Ak,Ik */
    /* The last k cols of B are known */
    /* Upper part of B is UT1, lower part is LT */
    /* Reduce Ck using Cj for j=n..k+1 */
    /* Actually only need coeffs for i<k and i>=n+k */
    for(j=n;j>k;j--)
    {
      l = ZqXn_negred((gel(col,I[j])),pe);
      /* Ck += l*Cj */
      for(i=1;i<=j;i++)
        gel(col,I[i]) = ZqXn_add(gel(col,I[i]),ZqXn_mul(l,gcoeff(B,I[i],j),T,pe));
      for(i=n+j;i<=2*n;i++)
        gel(col,i) = ZqXn_add(gel(col,i),ZqXn_mul(l,gcoeff(B,i,j),T,pe));
      col = gerepileupto(avk,col);
    }
    for(i=1;i<=k;i++) gel(col,I[i]) = ZqXn_red(gel(col,I[i]),NULL,pe);
    for(i=n+k+1;i<=2*n;i++) gel(col,i) = ZqXn_red_shallow(gel(col,i),NULL,pe);
    /* Now coefs k+1..n of col are 0 */
    /* Find pivot above k (hopefully k) */
    for(i=k;i;i--)
    {
      l = gel(col,I[i]);
      if(ZqXn_is0mod(l,p)==0) break;
    }
    if(i!=k)
    {
      j = I[k]; I[k] = I[i]; I[i] = j;
    }
    /* Divide by pivot */
    l = ZqXn_inv(l,T,pe,p,e);
    col2 = cgetg(2*n+1,t_COL);
    for(i=1;i<k;i++) gel(col2,I[i]) = ZqXn_mul(gel(col,I[i]),l,T,pe);
    gel(col2,I[k]) = R1;
    for(i=k+1;i<=n;i++) gel(col2,I[i]) = R0;
    for(i=n+1;i<n+k;i++) gel(col2,i) = R0;
    for(i=n+k;i<=2*n;i++) gel(col2,i) = ZqXn_mul(gel(col,i),l,T,pe);
    gel(B,k) = gerepileupto(avk,col2);
  }
  /* Phase 2 : to 1 form */
  /* Upper B is UT1, imagine we reduce it to 1 but do not actually do it */
  /* Then the inverse is lower B with cols permuted by I */
  C = cgetg(n+1,t_MAT);
  gel(C,I[1]) = cgetg(n+1,t_COL);
  for(i=1;i<=n;i++)
    gcoeff(C,i,I[1]) = gcoeff(B,i+n,1);
  for(k=2;k<=n;k++)
  {
    avk = avma;
    col = cgetg(n+1,t_COL);
    for(i=1;i<=n;i++)
      gel(col,i) = gcoeff(B,i+n,k);
    for(j=1;j<k;j++)
    {
      l = ZqXn_negred(gcoeff(B,I[j],k),pe);
      /* Ck += l*Cj */
      for(i=(k==2?j:1);i<=n;i++) gel(col,i) = ZqXn_add(gel(col,i),ZqXn_mul(l,gcoeff(C,i,I[j]),T,pe));
      col = gerepileupto(avk,col);
    }
    col2 = cgetg(n+1,t_COL);
    for(i=1;i<=n;i++) gel(col2,i) = ZqXn_red(gel(col,i),NULL,pe);
    gel(C,I[k]) = gerepileupto(avk,col2);
  }
  /* Ensure C is suitable for gerepile */
  for(i=1;i<=n;i++)
    gcoeff(C,i,I[1]) = gcopy(gcoeff(C,i,I[1]));
  return gerepileupto(av,C);
}

GEN
ZqXnM_ker(GEN A, GEN T, GEN pe, GEN p, long e)
{ /* Assumes good red, i.e. the rank does not decrease mod p */
  pari_sp av = avma, av1;
  GEN Ared,IJ,I,J,J1,P,A1,A2,B,K;
  ulong h,r,i,j;
  long m,n,vt,va;
  GEN R0,Rm1;
  RgM_dimensions(A,&m,&n);
  if(m*n==0)
    pari_err(e_IMPL,"Size zero case");
  vt = varn(gcoeff(A,1,1));
  va = varn(T);
  h = lg(gcoeff(A,1,1))-2;
  Ared = cgetg(n+1,t_MAT); /* Mat of const coefs of series */
  for(j=1;j<=n;j++)
  {
    gel(Ared,j) = cgetg(m+1,t_COL);
    for(i=1;i<=m;i++)
      gcoeff(Ared,i,j) = gmael3(A,j,i,2);
  }
  if(h==1) /* Constant series, call ZqM_ker */
  {
    Ared = ZqM_ker(Ared,T,pe,p,e);
    /* Turn constants into constant series */
    r = lg(Ared);
    K = cgetg(r,t_MAT);
    for(j=1;j<r;j++)
    {
      gel(K,j) = cgetg(n+1,t_COL);
      for(i=1;i<=n;i++)
        gcoeff(K,i,j) = ZqXn_from_Zq(gcoeff(Ared,i,j),1,vt);
    }
    return gerepileupto(av,K);
  }
  IJ = FqM_indexrank(Ared,T,p);
  I = gel(IJ,1); /* Rows spanning the eqns, ignore others (good red) */
  J = gel(IJ,2); /* Cols forming invertible block */
  r = lg(J)-1;
  J1 = VecSmallCompl(J,n); /* Other cols */
  P = cgetg(n+1,t_VECSMALL);
  for(j=1;j<=r;j++) P[j] = J[j];
  for(j=1;j<=n-r;j++) P[r+j] = J1[j];
  av1 = avma;
  A1 = cgetg(r+1,t_MAT); /* Invertible block */
  for(j=1;j<=r;j++)
  {
    gel(A1,j) = cgetg(r+1,t_COL);
    for(i=1;i<=r;i++) gcoeff(A1,i,j) = gcoeff(A,I[i],P[j]);
  }
  B = gerepileupto(av1,ZqXnM_inv(A1,T,pe,p,e));
  A2 = cgetg(n-r+1,t_MAT); /* Other block */
  for(j=1;j<=n-r;j++)
  {
    gel(A2,j) = cgetg(r+1,t_COL);
    for(i=1;i<=r;i++) gcoeff(A2,i,j) = gcoeff(A,I[i],P[j+r]);
  }
  /* K = vcat of A1^-1*A2, -Id_{n-r}, with perm P^-1 of rows */
  B = gerepileupto(av1,ZqXnM_mul(B,A2,T,pe));
  R0 = ZqXn_0(h,vt,va);
  Rm1 = ZqXn_from_Z(gen_m1,h,vt,va);
  K = cgetg(n-r+1,t_MAT);
  for(j=1;j<=n-r;j++)
  {
    gel(K,j) = cgetg(n+1,t_COL);
    for(i=1;i<=r;i++)
      gcoeff(K,P[i],j) = gcoeff(B,i,j);
    for(i=r+1;i<=n;i++)
      gcoeff(K,P[i],j) = j+r==i?Rm1:R0;
  }
  return gerepilecopy(av,K);
}

GEN
ZqXnM_eqn(GEN A, GEN T, GEN pe, GEN p, long e)
{ /* Assumes good red, i.e. the rank does not decrease mod p */
  pari_sp av = avma, av1;
  GEN Ared,IJ,I,J,I1,P,A1,A2,B,K;
  ulong h,r,i,j;
  long m,n,vt,va;
  GEN R0,Rm1;
  RgM_dimensions(A,&m,&n);
  if(m*n==0)
    pari_err(e_IMPL,"Size zero case");
  vt = varn(gcoeff(A,1,1));
  va = varn(T);
  h = lg(gcoeff(A,1,1))-2;
  Ared = cgetg(n+1,t_MAT); /* Mat of const coefs of series */
  for(j=1;j<=n;j++)
  {
    gel(Ared,j) = cgetg(m+1,t_COL);
    for(i=1;i<=m;i++)
      gcoeff(Ared,i,j) = gmael3(A,j,i,2);
  }
  if(h==1) /* Constant series, call ZqM_eqn */
  {
    Ared = ZqM_eqn(Ared,T,pe,p,e);
    /* Turn constants into constant series */
     RgM_dimensions(Ared,&m,&n);
    K = cgetg(n+1,t_MAT);
    for(j=1;j<=n;j++)
    {
      gel(K,j) = cgetg(m+1,t_COL);
      for(i=1;i<=m;i++)
        gcoeff(K,i,j) = ZqXn_from_Zq(gcoeff(Ared,i,j),1,vt);
    }
    return gerepileupto(av,K);
  }
  IJ = FqM_indexrank(Ared,T,p);
  I = gel(IJ,1); /* Rows forming invertible block */
  J = gel(IJ,2); /* Columns spanning the space, ignore others (good red) */
  r = lg(I)-1;
  I1 = VecSmallCompl(I,m); /* Other rows */
  P = cgetg(n+1,t_VECSMALL); /* First I then I1 */
  for(i=1;i<=r;i++) P[i] = I[i];
  for(i=1;i<=m-r;i++) P[r+i] = I1[i];
  av1 = avma;
  A1 = cgetg(r+1,t_MAT); /* Invertible block */
  for(j=1;j<=r;j++)
  {
    gel(A1,j) = cgetg(r+1,t_COL);
    for(i=1;i<=r;i++) gcoeff(A1,i,j) = gcoeff(A,P[i],J[j]);
  }
  B = gerepileupto(av1,ZqXnM_inv(A1,T,pe,p,e));
  A2 = cgetg(r+1,t_MAT); /* Other block */
  for(j=1;j<=r;j++)
  {
    gel(A2,j) = cgetg(m-r+1,t_COL);
    for(i=1;i<=m-r;i++) gcoeff(A2,i,j) = gcoeff(A,P[i+r],J[j]);
  }
  /* E = hcat of A2*A1^-1, -Id_{n-r}, with perm P^-1 of cols*/
  B = gerepileupto(av1,ZqXnM_mul(A2,B,T,pe));
  R0 = ZqXn_0(h,vt,va);
  Rm1 = ZqXn_from_Z(gen_m1,h,vt,va);
  K = cgetg(m+1,t_MAT);
  for(j=1;j<=r;j++)
    gel(K,P[j]) = gel(B,j);
  for(j=r+1;j<=m;j++)
  {
    gel(K,P[j]) = cgetg(m-r+1,t_COL);
    for(i=1;i<=m-r;i++) gcoeff(K,i,P[j]) = i+r==j?Rm1:R0;
  }
  return gerepilecopy(av,K);
}
