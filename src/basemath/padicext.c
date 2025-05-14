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
 * init: (T, U, pi, p, [e,f], T mod p)
 * - p prime number
 * - T, U monic ZX
 * - U irreducible mod p of degree f
 * - T = U^e mod p
 * - (T-U^e)/p != 0 mod (p,U)
 * - pi = U mod T (uniformiser)
 *
 * In particular when e=1, T=U is not allowed, and the uniformiser pi is not necessarily p
 * When e>1 we have pi = U ; when e=1 we have pi = U - T
 *
 * The structure has size linear in the degree.
 *
 * TODO
 * - check Schoenemann polynomial, compute corresponding U
 * - unramified extension, Frobenius action
 */

GEN Rv_get_T(GEN Rv) { return gel(Rv,1); }
GEN Rv_get_U(GEN Rv) { return gel(Rv,2); }
GEN Rv_get_pi(GEN Rv) { return gel(Rv,3); }
GEN Rv_get_p(GEN Rv) { return gel(Rv,4); }
GEN Rv_get_ef(GEN Rv) { return gel(Rv,5); }
GEN Rv_get_Tmodp(GEN Rv) { return gel(Rv,6); }
ulong Rv_get_e(GEN Rv) { return Rv_get_ef(Rv)[1]; }
ulong Rv_get_f(GEN Rv) { return Rv_get_ef(Rv)[2]; }

static GEN
makeRv_i(GEN T, GEN U, GEN p, GEN Tmodp)
{
  GEN pi;
  ulong e,f;
  f = degree(U);
  e = degree(T) / f;
  if (e>1)  pi = U;
  else      pi = ZX_sub(U, T);
  return mkvecn(6,T,U,pi,p,mkvecsmall2(e,f),Tmodp);
}

/* does not check that T is a Schoenemann polynomial */
GEN
makeRv(GEN T, GEN p)
{
  pari_sp av = avma;
  GEN fa, Tmodp, U;
  Tmodp = FpX_red(T,p);
  fa = FpX_factor_squarefree(Tmodp,p);
  U = gel(fa,lg(fa)-1);
  if (gequal(U,T)) U = ZX_Z_add(U,p);
  return gc_GEN(av,makeRv_i(T, U, p, Tmodp));
}

/* TODO: move somewhere else */
static GEN
ZX_Z_divrem(GEN x, GEN n, GEN* r)
{
  GEN q;
  long i, l = lg(x);
  //pari_printf("divrem: pol=%Ps n=%Ps\n", x, n);
  //pari_printf("type(x)==t_POL? %d\n", typ(x)==t_POL);
  //pari_printf("deg(x): %d\n", degree(x));
  //pari_printf("lg(x): %d\n", lg(x));
  if (l<=1)
  {
    *r = pol_0(varn(x));
    return pol_0(varn(x));
  }
  q = cgetg(l,t_POL); q[1] = x[1];
  *r = cgetg(l,t_POL); (*r)[1] = x[1];
  for (i=2; i<l; i++)
    gel(q,i) = truedvmdii(gel(x,i),n,r?&gel(*r,i):NULL);
  q = normalizepol(q);
  if (r) *r = normalizepol(*r);
  return q;
}

//reduction mod p^k pi^v with 0 <= v < e
//TODO version with quo
GEN
Rv_red2(GEN Rv, GEN x, ulong k, ulong v)
{
  pari_sp av = avma;
  GEN p = Rv_get_p(Rv), pk, q, r, piv;
  if (!k && !v) return pol_0(varn(Rv_get_T(Rv)));
  //pari_printf("k=%d v=%d\n", k, v);
  pk = powiu(p,k);
  //pari_printf("pk=%Ps\n",pk);
  if (!v) return gc_upto(av, FpX_rem(x, Rv_get_T(Rv), pk));
  x = FpX_rem(x, Rv_get_T(Rv), mulii(pk,p));
  //pari_printf("initial red: %Ps\n",x);
  piv = FpX_powu(Rv_get_pi(Rv),v,p); //TODO could give as argument?
  //pari_printf("piv=%Ps\n", piv);
  q = ZX_Z_divrem(x, pk, &r);
  //pari_printf("q=%Ps\n", q);
  //pari_printf("r=%Ps\n", r);
  //pari_printf("q mod piv=%Ps\n", FpX_rem(q,piv,p));
  r = ZX_add(r, ZX_Z_mul(FpX_rem(q,piv,p),pk));
  return gc_GEN(av, r);
}

GEN
Rv_red(GEN Rv, GEN x, ulong val)
{
  ulong e = Rv_get_e(Rv);
  return Rv_red2(Rv, x, val/e, val%e);
}

/* valuation
 * + u mod p such that (a/p^k)*u = pi^v mod p
 * + q = a/p^k
 * assume deg(x) < deg(T)
 */
static ulong
Rv_val_i(GEN Rv, GEN x, GEN* u, GEN* q)
{
  ulong k = ULONG_MAX, i, degd;
  GEN p = Rv_get_p(Rv), d, c;
  if (gequal0(x)) return ULONG_MAX;
  for (i=2; i<lg(x); i++)
    if (signe(gel(x,i))) k = minuu(k,Z_pval(gel(x,i),p));
  if (k) *q = ZX_Z_divexact(x, powiu(p,k));
  else   *q = x;
  d = FpX_extgcd(Rv_get_Tmodp(Rv), *q, p, NULL, u);
  /* d not necessarily monic */
  degd = degree(d);
  c = gel(d,2+degd); /* leading coefficient */
  if (u && !gequal1(c)) *u = FpX_Fp_div(*u,c,p);
  return k*Rv_get_e(Rv) + degd/Rv_get_f(Rv);
}

ulong
Rv_val(GEN Rv, GEN x)
{
  pari_sp av = avma;
  GEN u,q;
  ulong v = Rv_val_i(Rv,x,&u,&q);
  return gc_ulong(av,v);
}

/* inverse of unit mod p^k, NULL if not invertible */
static GEN
Rv_inv1(GEN Rv, GEN x, ulong k)
{
  pari_sp av = avma;
  ulong val;
  GEN u, q;
  val = Rv_val_i(Rv, x, &u, &q);
  if (val) { set_avma(av); return NULL; }
  return gc_upto(av, ZpXQ_invlift(x,u,Rv_get_T(Rv),Rv_get_p(Rv),k));
}

/* assume prec > 0 and deg(x) < deg(T)
 * inverse of unit mod pi^prec, NULL if not invertible */
GEN
Rv_inv(GEN Rv, GEN x, ulong prec)
{
  ulong e = Rv_get_e(Rv);
  return Rv_inv1(Rv, x, prec/e + ((prec%e)?1:0));
}

static ulong
Rv_valrem_i(GEN Rv, GEN x, GEN* u, ulong prec, int left)
{
  ulong val, v, e, ku, precu;
  GEN ul, ur, q, p, pi, T, pku;

  val = Rv_val_i(Rv, x, u, &q); /* x*u = p^k*pi^v, u mod p, x = q*p^k */
  if (prec <= val)
  {
    *u = pol_1(varn(Rv_get_T(Rv)));
    return val;
  }
  /* prec > val */
  precu = prec - val;
  e = Rv_get_e(Rv);
  v = val%e;
  if (!v)
  {
    if (!left) *u = q;
    else *u = Rv_inv(Rv, q, precu);
    return val;
  }
  /* v>0 => e>1 */
  p = Rv_get_p(Rv);
  T = Rv_get_T(Rv);
  ku = precu/e + 1; /* we will divide by p: need +1 p-adic prec */
  if (precu%e) ku++;
  if (e-v >= precu)
  {
    if (!left) *u = FpXQ_inv(*u, T, p);
    return val;
  }
  pku = powiu(p, ku);
  pi = Rv_get_pi(Rv);
  ul = FpX_powu(pi, e, pku);
  ul = ZX_sub(ul, T);
  ul = ZX_Z_divexact(ul, p);
  /* pi^e == ul*p */
  ur = FpX_powu(pi, e-v, pku);
  ur = FpXQ_mul(ur, q, T, pku);
  ur = ZX_Z_divexact(ur, p);
  /* pi^e*x == p^{k+1}*pi^v */
  if (left) ur = Rv_inv1(Rv, ur, ku);
  else      ul = Rv_inv1(Rv, ul, ku);
  *u = FpXQ_mul(ur, ul, T, pku);
  return val;
}

/* assume deg(x) < deg(T)
 * valuation val = k*e+v
 * + u s.t. a = u*p^k*pi^v mod pi^prec
 *          a*u = p^k*pi^v mod pi^prec if left
 */
ulong
Rv_valrem(GEN Rv, GEN x, GEN* u, ulong prec, int left)
{
  pari_sp av = avma;
  ulong val = Rv_valrem_i(Rv, x, u, prec, left);
  gc_all(av,1,u);
  return val;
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

//TODO precision change on maps, apply maps
