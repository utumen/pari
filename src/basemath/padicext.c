/* Copyright (C) 2000  The PARI group.

This file is part of the PARI/GP package.

PARI/GP is free software; you can redistribute it and/or modify it under the
terms of the GNU General Public License as published by the Free Software
Foundation. It is distributed in the hope that it will be useful, but WITHOUT
ANY WARRANTY WHATSOEVER.

Check the License for details. You should have received a copy of it, along
with the package; see the file 'COPYING'. If not, write to the Free Software
Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA. */
#include "pari.h"
#include "paripriv.h"

/*******************************************************************/
/*                                                                 */
/*                        P-ADIC RINGS                             */
/*                contributed by Aurel Page (2020)                 */
/*                                                                 */
/*******************************************************************/


/*
 * TODO
 * - initialised version: (T,P,p,[e,f],[pi^i mod p | i=1..e-1],T mod p)
 *   powers of pi make this data quadratic in the ramif degree:
 *   O(log(p)ne) = O(log(p)fe^2). reasonable? really useful?
 * - check Schoenemann polynomial, compute corresponding P
 */

GEN Rv_get_T(GEN Rv) { return gel(Rv,1); }
GEN Rv_get_P(GEN Rv) { return gel(Rv,2); }
GEN Rv_get_p(GEN Rv) { return gel(Rv,3); }
GEN Rv_get_ef(GEN Rv) { return gel(Rv,4); }
GEN Rv_get_pipowers(GEN Rv) { return gel(Rv,5); }
GEN Rv_get_Tmodp(GEN Rv) { return gel(Rv,6); }
ulong Rv_get_e(GEN Rv) { return Rv_get_ef(Rv)[1]; }
ulong Rv_get_f(GEN Rv) { return Rv_get_ef(Rv)[2]; }
GEN Rv_get_pi(GEN Rv) { return gel(Rv_get_pipowers(Rv),1); } //fail if e=1
GEN Rv_get_pipow(GEN Rv, ulong i) { return gel(Rv_get_pipowers(Rv),i); }; // 1<=i<e

static GEN
makeRv_i(GEN T, GEN P, GEN p, GEN Tmodp)
{
  ulong e,f,i;
  GEN pipowers;
  f = degree(P);
  e = degree(T) / f;
  pipowers = cgetg(e,t_VEC);
  if (e>1) gel(pipowers,1) = FpX_red(P,p);
  for (i=2; i<e; i++)
    gel(pipowers,i) = FpX_mul(gel(pipowers,i-1),gel(pipowers,1),p);
  return mkvecn(6,T,P,p,mkvecsmall2(e,f),pipowers,Tmodp);
}

static GEN
makeRv(GEN T, GEN p)
{
  GEN fa, Tmodp;
  Tmodp = FpX_red(T,p);
  fa = FpX_factor_squarefree(Tmodp,p);
  //TODO error if #fa != 1
  return makeRv_i(T, gel(fa,1), p, Tmodp);
}

static GEN
ZX_Z_divrem(GEN x, GEN n, GEN *r)
{
  GEN q;
  long i, l = lg(x);
  q = cgetg(l,t_POL); q[1] = x[1];
  *r = cgetg(l,t_POL); *r[1] = x[1];
  for (i=2; i<l; i++)
    gel(q,i) = truedvmdii(gel(x,i),n,r?&gel(*r,i):NULL);
  q = RgX_normalize(q);
  if (r) *r = RgX_normalize(*r);
  return q;
}

//reduction mod p^k pi^v with 0 <= v < e
//version with quo possible if given u s.t. p = u*pi^e (approx only, TODO)
GEN
Rv_red(GEN Rv, GEN x, ulong k, ulong v)
{
  pari_sp av = avma;
  GEN p = Rv_get_p(Rv), pk, q, r, piv;
  pk = powiu(p,k);
  if (!v) return gerepileupto(av, FpX_red(x,pk));
  piv = Rv_get_pipow(Rv, v);
  q = ZX_Z_divrem(x, pk, &r);
  r = ZX_add(r, ZX_Z_mul(FpX_rem(q,piv,p),pk));
  return gerepilecopy(av, r);
}

/* valuation
 * +u mod p where a*u=p^k*pi^v */
//assume deg(x) < deg(T)
ulong
Rv_val_i(GEN Rv, GEN x, GEN* u)
{
  pari_sp av = avma;
  ulong k = ULONG_MAX, i;
  GEN p = Rv_get_p(Rv), q, d;
  if (gequal0(x)) return ULONG_MAX;
  for (i=2; i<lg(x); i++)
    if (signe(gel(x,i))) k = minuu(k,Z_pval(gel(x,i),p));
  if (k) q = ZX_Z_divexact(x, powiu(p,k));
  else   q = x;
  d = FpX_extgcd(Rv_get_Tmodp(Rv), q, p, NULL, u);
  gerepileall(av,1,u);
  return k*Rv_get_e(Rv) + degree(d)/Rv_get_f(Rv);
}

/* valuation
 * +u s.t. a=u*p^k*pi^v */
ulong
Rv_valrem(GEN Rv, GEN x, GEN* y)
{
  //TODO
  return 0;
}

//valuation
ulong
Rv_val(GEN Rv, GEN x)
{
  return Rv_val_i(Rv,x,NULL);
}

//inverse of unit mod p^k*pi^v
GEN
Rv_inv(GEN Rv, GEN x, ulong k, ulong v)
{
  //TODO
  return NULL;
}

//init from nf
GEN
nf_Rv_init(GEN nf, GEN pr, GEN* maps)
{
  //TODO
  return makeRv(gen_0,gen_0);
}

//vec of init from pol seen in Qp (factorpadic)
GEN
ZX_Rv_init(GEN pol, GEN p, GEN* maps)
{
  //TODO
  return NULL;
}

//precision change on maps...
