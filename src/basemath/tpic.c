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

GEN ZqXn_from_Zq(GEN x, ulong h, long vt, long va)
{
  GEN A,Fq0;
  ulong i;
  A = cgetg(h+2,t_POL);
  A[1] = 0;
  setsigne(A,0);
  setvarn(A,vt);
  gel(A,2) = gcopy(x);
  Fq0 = pol_0(va);
  for(i=1;i<h;i++)
    gel(A,i+2) = Fq0;
  return A;
}

GEN ZqXn_scalar(GEN x, ulong h, long vt, long va)
{
  return ZqXn_from_Zq(scalarpol(x,va),h,vt,va);
}

GEN ZqXn_1(ulong h, long vt, long va)
{
  return ZqXn_from_Zq(pol_1(va),h,vt,va);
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

/* Linear algebra over Zq[t]/(p^e,t^h) */

GEN ZqXnM_mul(GEN A, GEN B, GEN T, GEN pe)
{ // TODO Strassen?
  pari_sp av = avma;
  long m,n,r,s,i,j,k;
  GEN C,c;

  RgM_dimensions(A,&m,&r);
  RgM_dimensions(B,&s,&n);
  if(r!=s) pari_err(e_DIM,"ZqXnM_mul");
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
