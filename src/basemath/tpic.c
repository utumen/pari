#include "pari.h"
#include "paripriv.h"

#define DEBUGLEVEL DEBUGLEVEL_pic

/* Arithmetic in Zq[t]/(p^e,t^h), Zq=Zp[a]/T(a) TODO optimise!!! */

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
  ulong m,h,k,i,j;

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
    k *= 2;
    // -A*B mod t^k
    if(k>h) k=h;
    AB = cgetg(k+2,t_POL);
    AB[1] = 0;
    setsigne(AB,1);
    setvarn(AB,varn(A));
    for(j=0;j<k;j++)
    {
      c = ZX_mul(gel(A,2),gel(B,j+2));
      for(i=1;i<=j;i++)
        c = ZX_add(c,ZX_mul(gel(A,i+2),gel(B,j+2-i)));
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
    for(j=0;j<k;j++)
    {
      c = ZX_mul(gel(B,2),gel(AB,j+2));
      for(i=1;i<=j;i++)
        c = ZX_add(c,ZX_mul(gel(B,i+2),gel(AB,j+2-i)));
      gel(C,j+2) = Fq_red(c,T,pe);
    }
    for(j=0;j<k;j++) gel(B,j+2) = gel(C,j+2);
  }
  return gerepilecopy(av,B);
}
