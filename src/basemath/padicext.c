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
 * Define gene(val) = p^k*pi^v where val = k*e+v is the division of val by e.
 *
 * Functions that are supposed to compute a result modulo pi^prec
 * do not necessarily reduce to an exact representative.
 */

GEN Rv_get_T(GEN Rv) { return gel(Rv,1); }
GEN Rv_get_U(GEN Rv) { return gel(Rv,2); }
GEN Rv_get_pi(GEN Rv) { return gel(Rv,3); }
GEN Rv_get_p(GEN Rv) { return gel(Rv,4); }
GEN Rv_get_ef(GEN Rv) { return gel(Rv,5); }
GEN Rv_get_Tmodp(GEN Rv) { return gel(Rv,6); }
long Rv_get_e(GEN Rv) { return Rv_get_ef(Rv)[1]; }
long Rv_get_f(GEN Rv) { return Rv_get_ef(Rv)[2]; }
long Rv_get_var(GEN Rv) { return varn(Rv_get_T(Rv)); }

long Rv_prec_to_pprec(GEN Rv, long prec)
{
  long e = Rv_get_e(Rv), pprec;
  if (e==1) return prec;
  pprec = prec/e;
  return (prec%e) ? pprec+1 : pprec;
}

static GEN
makeRv_i(GEN T, GEN U, GEN p, GEN Tmodp)
{
  GEN pi;
  long e,f;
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
  //q = normalizepol(q);
  q = ZX_renormalize(q,l);
  //if (r) *r = normalizepol(*r);
  if (r) *r = ZX_renormalize(*r,l);
  return q;
}

//reduction mod p^k pi^v with 0 <= v < e
/* TODO version with quo ? */
GEN
Rv_red2(GEN Rv, GEN x, long k, long v)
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
Rv_red(GEN Rv, GEN x, long val)
{
  long e = Rv_get_e(Rv);
  return Rv_red2(Rv, x, val/e, val%e);
}

/* valuation
 * + u mod p such that (a/p^k)*u = pi^v mod p
 * + q = a/p^k
 * assume deg(x) < deg(T)
 */
static long
Rv_val_i(GEN Rv, GEN x, GEN* u, GEN* q)
{
  long k = LONG_MAX, i, degd;
  GEN p = Rv_get_p(Rv), d, c;
  if (gequal0(x)) return LONG_MAX;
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

long
Rv_val(GEN Rv, GEN x)
{
  pari_sp av = avma;
  GEN u,q;
  long v = Rv_val_i(Rv,x,&u,&q);
  return gc_long(av,v);
}

/* inverse of unit mod p^k, NULL if not invertible */
static GEN
Rv_inv1(GEN Rv, GEN x, long pprec)
{
  pari_sp av = avma;
  long val;
  GEN u, q;
  val = Rv_val_i(Rv, x, &u, &q);
  if (val) { set_avma(av); return NULL; }
  return gc_upto(av, ZpXQ_invlift(x,u,Rv_get_T(Rv),Rv_get_p(Rv),pprec));
}

/* assume prec > 0 and deg(x) < deg(T)
 * inverse of unit mod pi^prec, NULL if not invertible */
GEN
Rv_inv(GEN Rv, GEN x, long prec)
{
  long e = Rv_get_e(Rv);
  return Rv_inv1(Rv, x, prec/e + ((prec%e)?1:0));
}

/* u such that pi^e = u*p mod pk
 * where pk = p^k
 * no GC */
static GEN
Rv_piunit(GEN Rv, GEN pk)
{
  GEN u;
  u = FpX_powu(Rv_get_pi(Rv), Rv_get_e(Rv), pk);
  u = ZX_sub(u, Rv_get_T(Rv));
  u = ZX_Z_divexact(u, Rv_get_p(Rv));
  return u;
}

static long
Rv_valrem_i(GEN Rv, GEN x, GEN* u, long prec, int left)
{
  long val, v, e, ku, precu;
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
  ul = Rv_piunit(Rv, pku);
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
long
Rv_valrem(GEN Rv, GEN x, GEN* u, long prec, int left)
{
  pari_sp av = avma;
  long val = Rv_valrem_i(Rv, x, u, prec, left);
  gc_all(av,1,u);
  return val;
}

/* return gene(val) = p^k*pi^v mod p^pprec
 * where val = k*e + v
 * no GC */
static GEN
Rv_gene_kv(GEN Rv, long k, long v, long pprec)
{
  GEN p = Rv_get_p(Rv), g;
  /* v<e: do not reduce mod T */
  g = FpX_powu(Rv_get_pi(Rv), v, powiu(p,pprec));
  return ZX_Z_mul(g, powiu(p,k));
}
GEN
Rv_gene_i(GEN Rv, long val, long pprec)
{
  long e = Rv_get_e(Rv);
  return Rv_gene_kv(Rv, val/e, val%e, pprec);
}

/* assume val1 >= val2 >= 0
 * compute a solution of gene(val2)*x = gene(val1) mod pi^prec */
static GEN
Rv_gene_divexact(GEN Rv, long val1, long val2, long prec)
{
  long e, k1, k2, v1, v2, var, pprec;
  GEN p, pi, ppow, u, x;
  if (val1 < val2) return NULL;
  var = Rv_get_var(Rv);
  if (val1 >= prec) return pol_0(var);
  e = Rv_get_e(Rv);
  p = Rv_get_p(Rv);
  pi = Rv_get_pi(Rv);
  k1 = val1/e;
  v1 = val1%e;
  k2 = val2/e;
  v2 = val2%e;
  //pari_printf("e=%d k1=%d v1=%d k2=%d v2=%d\n", e, k1, v1, k2, v2);
  if (v1 == v2) return scalarpol_shallow(powiu(p,k1-k2), var);
  else if (v1 > v2) return Rv_gene_i(Rv, val1-val2, prec-val2);
  else /* v1<v2 ==> k1>k2 */
  {
    pprec = Rv_prec_to_pprec(Rv, prec-val1+val2);
    ppow = powiu(p,pprec+1);
    u = Rv_piunit(Rv, ppow); /* pi^e/p mod p^pprec */
    u = Rv_inv1(Rv, u, pprec); /* u = p/pi^e mod p^pprec */
    pprec = Rv_prec_to_pprec(Rv, prec)-k2+k1+1;
    ppow = powiu(p, pprec);
    /* v1+e-v2<e: do not reduce mod T */
    x = FpX_powu(pi, v1+e-v2, ppow);
    x = FpXQ_mul(x, u, Rv_get_T(Rv), ppow);
    return ZX_Z_mul(x, powiu(p,k1-k2-1));
  }
}

/* assume val(x) >= val(y)
 * compute a solution z of y*z = x mod pi^prec */
GEN
Rv_divexact(GEN Rv, GEN x, GEN y, long prec)
{
  pari_sp av = avma;
  long valx, valy, pprec;
  GEN urx, uly, z, ppow, T = Rv_get_T(Rv), p = Rv_get_p(Rv);
  //pari_printf("start; prec=%ld\n", prec);
  if (gequal0(x)) return pol_0(Rv_get_var(Rv));
  valx = Rv_valrem_i(Rv, x, &urx, prec, 0);
  valy = Rv_valrem_i(Rv, y, &uly, prec, 1);
  if (valx >= prec) return pol_0(Rv_get_var(Rv));
  //pari_printf("here valx=%ld valy=%ld\n", valx, valy);
  z = Rv_gene_divexact(Rv, valx, valy, prec);
  //pari_printf("gene_divexact done: z==NULL? %d\n", z==NULL);
  //pari_printf("z=%Ps\n", z);
  pprec = Rv_prec_to_pprec(Rv, prec-valy);
  //pari_printf("pprec = %ld\n", pprec);
  ppow = powiu(p, pprec);
  return gc_upto(av, FpXQ_mul(FpXQ_mul(urx,uly,T,ppow),z,T,ppow));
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

