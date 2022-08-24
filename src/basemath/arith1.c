/* Copyright (C) 2000  The PARI group.

This file is part of the PARI/GP package.

PARI/GP is free software; you can redistribute it and/or modify it under the
terms of the GNU General Public License as published by the Free Software
Foundation; either version 2 of the License, or (at your option) any later
version. It is distributed in the hope that it will be useful, but WITHOUT
ANY WARRANTY WHATSOEVER.

Check the License for details. You should have received a copy of it, along
with the package; see the file 'COPYING'. If not, write to the Free Software
Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA. */

/*********************************************************************/
/**                     ARITHMETIC FUNCTIONS                        **/
/**                         (first part)                            **/
/*********************************************************************/
#include "pari.h"
#include "paripriv.h"

#define DEBUGLEVEL DEBUGLEVEL_arith

/******************************************************************/
/*                 GENERATOR of (Z/mZ)*                           */
/******************************************************************/
static GEN
remove2(GEN q) { long v = vali(q); return v? shifti(q, -v): q; }
static ulong
u_remove2(ulong q) { return q >> vals(q); }
GEN
odd_prime_divisors(GEN q) { return gel(Z_factor(remove2(q)), 1); }
static GEN
u_odd_prime_divisors(ulong q) { return gel(factoru(u_remove2(q)), 1); }
/* p odd prime, q=(p-1)/2; L0 list of (some) divisors of q = (p-1)/2 or NULL
 * (all prime divisors of q); return the q/l, l in L0 */
static GEN
is_gener_expo(GEN p, GEN L0)
{
  GEN L, q = shifti(p,-1);
  long i, l;
  if (L0) {
    l = lg(L0);
    L = cgetg(l, t_VEC);
  } else {
    L0 = L = odd_prime_divisors(q);
    l = lg(L);
  }
  for (i=1; i<l; i++) gel(L,i) = diviiexact(q, gel(L0,i));
  return L;
}
static GEN
u_is_gener_expo(ulong p, GEN L0)
{
  const ulong q = p >> 1;
  long i;
  GEN L;
  if (!L0) L0 = u_odd_prime_divisors(q);
  L = cgetg_copy(L0,&i);
  while (--i) L[i] = q / uel(L0,i);
  return L;
}

int
is_gener_Fl(ulong x, ulong p, ulong p_1, GEN L)
{
  long i;
  if (krouu(x, p) >= 0) return 0;
  for (i=lg(L)-1; i; i--)
  {
    ulong t = Fl_powu(x, uel(L,i), p);
    if (t == p_1 || t == 1) return 0;
  }
  return 1;
}
/* assume p prime */
ulong
pgener_Fl_local(ulong p, GEN L0)
{
  const pari_sp av = avma;
  const ulong p_1 = p-1;
  long x;
  GEN L;
  if (p <= 19) switch(p)
  { /* quick trivial cases */
    case 2:  return 1;
    case 7:
    case 17: return 3;
    default: return 2;
  }
  L = u_is_gener_expo(p,L0);
  for (x = 2;; x++)
    if (is_gener_Fl(x,p,p_1,L)) return gc_ulong(av, x);
}
ulong
pgener_Fl(ulong p) { return pgener_Fl_local(p, NULL); }

/* L[i] = set of (p-1)/2l, l ODD prime divisor of p-1 (l=2 can be included,
 * but wasteful) */
int
is_gener_Fp(GEN x, GEN p, GEN p_1, GEN L)
{
  long i, t = lgefint(x)==3? kroui(x[2], p): kronecker(x, p);
  if (t >= 0) return 0;
  for (i = lg(L)-1; i; i--)
  {
    GEN t = Fp_pow(x, gel(L,i), p);
    if (equalii(t, p_1) || equali1(t)) return 0;
  }
  return 1;
}

/* assume p prime, return a generator of all L[i]-Sylows in F_p^*. */
GEN
pgener_Fp_local(GEN p, GEN L0)
{
  pari_sp av0 = avma;
  GEN x, p_1, L;
  if (lgefint(p) == 3)
  {
    ulong z;
    if (p[2] == 2) return gen_1;
    if (L0) L0 = ZV_to_nv(L0);
    z = pgener_Fl_local(uel(p,2), L0);
    return gc_utoipos(av0, z);
  }
  p_1 = subiu(p,1); L = is_gener_expo(p, L0);
  x = utoipos(2);
  for (;; x[2]++) { if (is_gener_Fp(x, p, p_1, L)) break; }
  return gc_utoipos(av0, uel(x,2));
}

GEN
pgener_Fp(GEN p) { return pgener_Fp_local(p, NULL); }

ulong
pgener_Zl(ulong p)
{
  if (p == 2) pari_err_DOMAIN("pgener_Zl","p","=",gen_2,gen_2);
  /* only p < 2^32 such that znprimroot(p) != znprimroot(p^2) */
  if (p == 40487) return 10;
#ifndef LONG_IS_64BIT
  return pgener_Fl(p);
#else
  if (p < (1UL<<32)) return pgener_Fl(p);
  else
  {
    const pari_sp av = avma;
    const ulong p_1 = p-1;
    long x ;
    GEN p2 = sqru(p), L = u_is_gener_expo(p, NULL);
    for (x=2;;x++)
      if (is_gener_Fl(x,p,p_1,L) && !is_pm1(Fp_powu(utoipos(x),p_1,p2)))
        return gc_ulong(av, x);
  }
#endif
}

/* p prime. Return a primitive root modulo p^e, e > 1 */
GEN
pgener_Zp(GEN p)
{
  if (lgefint(p) == 3) return utoipos(pgener_Zl(p[2]));
  else
  {
    const pari_sp av = avma;
    GEN p_1 = subiu(p,1), p2 = sqri(p), L = is_gener_expo(p,NULL);
    GEN x = utoipos(2);
    for (;; x[2]++)
      if (is_gener_Fp(x,p,p_1,L) && !equali1(Fp_pow(x,p_1,p2))) break;
    return gc_utoipos(av, uel(x,2));
  }
}

static GEN
gener_Zp(GEN q, GEN F)
{
  GEN p = NULL;
  long e = 0;
  if (F)
  {
    GEN P = gel(F,1), E = gel(F,2);
    long i, l = lg(P);
    for (i = 1; i < l; i++)
    {
      p = gel(P,i);
      if (absequaliu(p, 2)) continue;
      if (i < l-1) pari_err_DOMAIN("znprimroot", "n","=",F,F);
      e = itos(gel(E,i));
    }
    if (!p) pari_err_DOMAIN("znprimroot", "n","=",F,F);
  }
  else
    e = Z_isanypower(q, &p);
  if (!BPSW_psp(e? p: q)) pari_err_DOMAIN("znprimroot", "n","=", q,q);
  return e > 1? pgener_Zp(p): pgener_Fp(q);
}

GEN
znprimroot(GEN N)
{
  pari_sp av = avma;
  GEN x, n, F;

  if ((F = check_arith_non0(N,"znprimroot")))
  {
    F = clean_Z_factor(F);
    N = typ(N) == t_VEC? gel(N,1): factorback(F);
  }
  N = absi_shallow(N);
  if (abscmpiu(N, 4) <= 0) { set_avma(av); return mkintmodu(N[2]-1,N[2]); }
  switch(mod4(N))
  {
    case 0: /* N = 0 mod 4 */
      pari_err_DOMAIN("znprimroot", "n","=",N,N);
      x = NULL; break;
    case 2: /* N = 2 mod 4 */
      n = shifti(N,-1); /* becomes odd */
      x = gener_Zp(n,F); if (!mod2(x)) x = addii(x,n);
      break;
    default: /* N odd */
      x = gener_Zp(N,F);
      break;
  }
  return gerepilecopy(av, mkintmod(x, N));
}

/* n | (p-1), returns a primitive n-th root of 1 in F_p^* */
GEN
rootsof1_Fp(GEN n, GEN p)
{
  pari_sp av = avma;
  GEN L = odd_prime_divisors(n); /* 2 implicit in pgener_Fp_local */
  GEN z = pgener_Fp_local(p, L);
  z = Fp_pow(z, diviiexact(subiu(p,1), n), p); /* prim. n-th root of 1 */
  return gerepileuptoint(av, z);
}

GEN
rootsof1u_Fp(ulong n, GEN p)
{
  pari_sp av = avma;
  GEN z, L = u_odd_prime_divisors(n); /* 2 implicit in pgener_Fp_local */
  z = pgener_Fp_local(p, Flv_to_ZV(L));
  z = Fp_pow(z, diviuexact(subiu(p,1), n), p); /* prim. n-th root of 1 */
  return gerepileuptoint(av, z);
}

ulong
rootsof1_Fl(ulong n, ulong p)
{
  pari_sp av = avma;
  GEN L = u_odd_prime_divisors(n); /* 2 implicit in pgener_Fl_local */
  ulong z = pgener_Fl_local(p, L);
  z = Fl_powu(z, (p-1) / n, p); /* prim. n-th root of 1 */
  return gc_ulong(av,z);
}

/*********************************************************************/
/**                     INVERSE TOTIENT FUNCTION                    **/
/*********************************************************************/
/* N t_INT, L a ZV containing all prime divisors of N, and possibly other
 * primes. Return factor(N) */
GEN
Z_factor_listP(GEN N, GEN L)
{
  long i, k, l = lg(L);
  GEN P = cgetg(l, t_COL), E = cgetg(l, t_COL);
  for (i = k = 1; i < l; i++)
  {
    GEN p = gel(L,i);
    long v = Z_pvalrem(N, p, &N);
    if (v)
    {
      gel(P,k) = p;
      gel(E,k) = utoipos(v);
      k++;
    }
  }
  setlg(P, k);
  setlg(E, k); return mkmat2(P,E);
}

/* look for x such that phi(x) = n, p | x => p > m (if m = NULL: no condition).
 * L is a list of primes containing all prime divisors of n. */
static long
istotient_i(GEN n, GEN m, GEN L, GEN *px)
{
  pari_sp av = avma, av2;
  GEN k, D;
  long i, v;
  if (m && mod2(n))
  {
    if (!equali1(n)) return 0;
    if (px) *px = gen_1;
    return 1;
  }
  D = divisors(Z_factor_listP(shifti(n, -1), L));
  /* loop through primes p > m, d = p-1 | n */
  av2 = avma;
  if (!m)
  { /* special case p = 2, d = 1 */
    k = n;
    for (v = 1;; v++) {
      if (istotient_i(k, gen_2, L, px)) {
        if (px) *px = shifti(*px, v);
        return 1;
      }
      if (mod2(k)) break;
      k = shifti(k,-1);
    }
    set_avma(av2);
  }
  for (i = 1; i < lg(D); ++i)
  {
    GEN p, d = shifti(gel(D, i), 1); /* even divisors of n */
    if (m && cmpii(d, m) < 0) continue;
    p = addiu(d, 1);
    if (!isprime(p)) continue;
    k = diviiexact(n, d);
    for (v = 1;; v++) {
      GEN r;
      if (istotient_i(k, p, L, px)) {
        if (px) *px = mulii(*px, powiu(p, v));
        return 1;
      }
      k = dvmdii(k, p, &r);
      if (r != gen_0) break;
    }
    set_avma(av2);
  }
  return gc_long(av,0);
}

/* find x such that phi(x) = n */
long
istotient(GEN n, GEN *px)
{
  pari_sp av = avma;
  if (typ(n) != t_INT) pari_err_TYPE("istotient", n);
  if (signe(n) < 1) return 0;
  if (mod2(n))
  {
    if (!equali1(n)) return 0;
    if (px) *px = gen_1;
    return 1;
  }
  if (istotient_i(n, NULL, gel(Z_factor(n), 1), px))
  {
    if (!px) set_avma(av);
    else
      *px = gerepileuptoint(av, *px);
    return 1;
  }
  return gc_long(av,0);
}

/*********************************************************************/
/**                        KRONECKER SYMBOL                         **/
/*********************************************************************/
/* t = 3,5 mod 8 ?  (= 2 not a square mod t) */
static int
ome(long t)
{
  switch(t & 7)
  {
    case 3:
    case 5: return 1;
    default: return 0;
  }
}
/* t a t_INT, is t = 3,5 mod 8 ? */
static int
gome(GEN t)
{ return signe(t)? ome( mod2BIL(t) ): 0; }

/* assume y odd, return kronecker(x,y) * s */
static long
krouu_s(ulong x, ulong y, long s)
{
  ulong x1 = x, y1 = y, z;
  while (x1)
  {
    long r = vals(x1);
    if (r)
    {
      if (odd(r) && ome(y1)) s = -s;
      x1 >>= r;
    }
    if (x1 & y1 & 2) s = -s;
    z = y1 % x1; y1 = x1; x1 = z;
  }
  return (y1 == 1)? s: 0;
}

long
kronecker(GEN x, GEN y)
{
  pari_sp av = avma;
  long s = 1, r;
  ulong xu;

  if (typ(x) != t_INT) pari_err_TYPE("kronecker",x);
  if (typ(y) != t_INT) pari_err_TYPE("kronecker",y);
  switch (signe(y))
  {
    case -1: y = negi(y); if (signe(x) < 0) s = -1; break;
    case 0: return is_pm1(x);
  }
  r = vali(y);
  if (r)
  {
    if (!mpodd(x)) return gc_long(av,0);
    if (odd(r) && gome(x)) s = -s;
    y = shifti(y,-r);
  }
  x = modii(x,y);
  while (lgefint(x) > 3) /* x < y */
  {
    GEN z;
    r = vali(x);
    if (r)
    {
      if (odd(r) && gome(y)) s = -s;
      x = shifti(x,-r);
    }
    /* x=3 mod 4 && y=3 mod 4 ? (both are odd here) */
    if (mod2BIL(x) & mod2BIL(y) & 2) s = -s;
    z = remii(y,x); y = x; x = z;
    if (gc_needed(av,2))
    {
      if(DEBUGMEM>1) pari_warn(warnmem,"kronecker");
      gerepileall(av, 2, &x, &y);
    }
  }
  xu = itou(x);
  if (!xu) return is_pm1(y)? s: 0;
  r = vals(xu);
  if (r)
  {
    if (odd(r) && gome(y)) s = -s;
    xu >>= r;
  }
  /* x=3 mod 4 && y=3 mod 4 ? (both are odd here) */
  if (xu & mod2BIL(y) & 2) s = -s;
  return gc_long(av, krouu_s(umodiu(y,xu), xu, s));
}

long
krois(GEN x, long y)
{
  ulong yu;
  long s = 1;

  if (y <= 0)
  {
    if (y == 0) return is_pm1(x);
    yu = (ulong)-y; if (signe(x) < 0) s = -1;
  }
  else
    yu = (ulong)y;
  if (!odd(yu))
  {
    long r;
    if (!mpodd(x)) return 0;
    r = vals(yu); yu >>= r;
    if (odd(r) && gome(x)) s = -s;
  }
  return krouu_s(umodiu(x, yu), yu, s);
}
/* assume y != 0 */
long
kroiu(GEN x, ulong y)
{
  long r;
  if (odd(y)) return krouu_s(umodiu(x,y), y, 1);
  if (!mpodd(x)) return 0;
  r = vals(y); y >>= r;
  return krouu_s(umodiu(x,y), y, (odd(r) && gome(x))? -1: 1);
}

/* assume y > 0, odd, return s * kronecker(x,y) */
static long
krouodd(ulong x, GEN y, long s)
{
  long r;
  if (lgefint(y) == 3) return krouu_s(x, y[2], s);
  if (!x) return 0; /* y != 1 */
  r = vals(x);
  if (r)
  {
    if (odd(r) && gome(y)) s = -s;
    x >>= r;
  }
  /* x=3 mod 4 && y=3 mod 4 ? (both are odd here) */
  if (x & mod2BIL(y) & 2) s = -s;
  return krouu_s(umodiu(y,x), x, s);
}

long
krosi(long x, GEN y)
{
  const pari_sp av = avma;
  long s = 1, r;
  switch (signe(y))
  {
    case -1: y = negi(y); if (x < 0) s = -1; break;
    case 0: return (x==1 || x==-1);
  }
  r = vali(y);
  if (r)
  {
    if (!odd(x)) return gc_long(av,0);
    if (odd(r) && ome(x)) s = -s;
    y = shifti(y,-r);
  }
  if (x < 0) { x = -x; if (mod4(y) == 3) s = -s; }
  return gc_long(av, krouodd((ulong)x, y, s));
}

long
kroui(ulong x, GEN y)
{
  const pari_sp av = avma;
  long s = 1, r;
  switch (signe(y))
  {
    case -1: y = negi(y); break;
    case 0: return x==1UL;
  }
  r = vali(y);
  if (r)
  {
    if (!odd(x)) return gc_long(av,0);
    if (odd(r) && ome(x)) s = -s;
    y = shifti(y,-r);
  }
  return gc_long(av, krouodd(x, y, s));
}

long
kross(long x, long y)
{
  ulong yu;
  long s = 1;

  if (y <= 0)
  {
    if (y == 0) return (labs(x)==1);
    yu = (ulong)-y; if (x < 0) s = -1;
  }
  else
    yu = (ulong)y;
  if (!odd(yu))
  {
    long r;
    if (!odd(x)) return 0;
    r = vals(yu); yu >>= r;
    if (odd(r) && ome(x)) s = -s;
  }
  x %= (long)yu; if (x < 0) x += yu;
  return krouu_s((ulong)x, yu, s);
}

long
krouu(ulong x, ulong y)
{
  long r;
  if (odd(y)) return krouu_s(x, y, 1);
  if (!odd(x)) return 0;
  r = vals(y); y >>= r;
  return krouu_s(x, y, (odd(r) && ome(x))? -1: 1);
}

/*********************************************************************/
/**                          HILBERT SYMBOL                         **/
/*********************************************************************/
/* x,y are t_INT or t_REAL */
static long
mphilbertoo(GEN x, GEN y)
{
  long sx = signe(x), sy = signe(y);
  if (!sx || !sy) return 0;
  return (sx < 0 && sy < 0)? -1: 1;
}

long
hilbertii(GEN x, GEN y, GEN p)
{
  pari_sp av;
  long oddvx, oddvy, z;

  if (!p) return mphilbertoo(x,y);
  if (is_pm1(p) || signe(p) < 0) pari_err_PRIME("hilbertii",p);
  if (!signe(x) || !signe(y)) return 0;
  av = avma;
  oddvx = odd(Z_pvalrem(x,p,&x));
  oddvy = odd(Z_pvalrem(y,p,&y));
  /* x, y are p-units, compute hilbert(x * p^oddvx, y * p^oddvy, p) */
  if (absequaliu(p, 2))
  {
    z = (Mod4(x) == 3 && Mod4(y) == 3)? -1: 1;
    if (oddvx && gome(y)) z = -z;
    if (oddvy && gome(x)) z = -z;
  }
  else
  {
    z = (oddvx && oddvy && mod4(p) == 3)? -1: 1;
    if (oddvx && kronecker(y,p) < 0) z = -z;
    if (oddvy && kronecker(x,p) < 0) z = -z;
  }
  return gc_long(av, z);
}

static void
err_prec(void) { pari_err_PREC("hilbert"); }
static void
err_p(GEN p, GEN q) { pari_err_MODULUS("hilbert", p,q); }
static void
err_oo(GEN p) { pari_err_MODULUS("hilbert", p, strtoGENstr("oo")); }

/* x t_INTMOD, *pp = prime or NULL [ unset, set it to x.mod ].
 * Return lift(x) provided it's p-adic accuracy is large enough to decide
 * hilbert()'s value [ problem at p = 2 ] */
static GEN
lift_intmod(GEN x, GEN *pp)
{
  GEN p = *pp, N = gel(x,1);
  x = gel(x,2);
  if (!p)
  {
    *pp = p = N;
    switch(itos_or_0(p))
    {
      case 2:
      case 4: err_prec();
    }
    return x;
  }
  if (!signe(p)) err_oo(N);
  if (absequaliu(p,2))
  { if (vali(N) <= 2) err_prec(); }
  else
  { if (!dvdii(N,p)) err_p(N,p); }
  if (!signe(x)) err_prec();
  return x;
}
/* x t_PADIC, *pp = prime or NULL [ unset, set it to x.p ].
 * Return lift(x)*p^(v(x) mod 2) provided it's p-adic accuracy is large enough
 * to decide hilbert()'s value [ problem at p = 2 ]*/
static GEN
lift_padic(GEN x, GEN *pp)
{
  GEN p = *pp, q = gel(x,2), y = gel(x,4);
  if (!p) *pp = p = q;
  else if (!equalii(p,q)) err_p(p, q);
  if (absequaliu(p,2) && precp(x) <= 2) err_prec();
  if (!signe(y)) err_prec();
  return odd(valp(x))? mulii(p,y): y;
}

long
hilbert(GEN x, GEN y, GEN p)
{
  pari_sp av = avma;
  long tx = typ(x), ty = typ(y);

  if (p && typ(p) != t_INT) pari_err_TYPE("hilbert",p);
  if (tx == t_REAL)
  {
    if (p && signe(p)) err_oo(p);
    switch (ty)
    {
      case t_INT:
      case t_REAL: return mphilbertoo(x,y);
      case t_FRAC: return mphilbertoo(x,gel(y,1));
      default: pari_err_TYPE2("hilbert",x,y);
    }
  }
  if (ty == t_REAL)
  {
    if (p && signe(p)) err_oo(p);
    switch (tx)
    {
      case t_INT:
      case t_REAL: return mphilbertoo(x,y);
      case t_FRAC: return mphilbertoo(gel(x,1),y);
      default: pari_err_TYPE2("hilbert",x,y);
    }
  }
  if (tx == t_INTMOD) { x = lift_intmod(x, &p); tx = t_INT; }
  if (ty == t_INTMOD) { y = lift_intmod(y, &p); ty = t_INT; }

  if (tx == t_PADIC) { x = lift_padic(x, &p); tx = t_INT; }
  if (ty == t_PADIC) { y = lift_padic(y, &p); ty = t_INT; }

  if (tx == t_FRAC) { tx = t_INT; x = p? mulii(gel(x,1),gel(x,2)): gel(x,1); }
  if (ty == t_FRAC) { ty = t_INT; y = p? mulii(gel(y,1),gel(y,2)): gel(y,1); }

  if (tx != t_INT || ty != t_INT) pari_err_TYPE2("hilbert",x,y);
  if (p && !signe(p)) p = NULL;
  return gc_long(av, hilbertii(x,y,p));
}

/*******************************************************************/
/*                       SQUARE ROOT MODULO p                      */
/*******************************************************************/
static void
checkp(ulong q, ulong p)
{ if (!q) pari_err_PRIME("Fl_nonsquare",utoipos(p)); }
/* p = 1 (mod 4) prime, return the first quadratic nonresidue, a prime */
static ulong
nonsquare1_Fl(ulong p)
{
  forprime_t S;
  ulong q;
  if ((p & 7UL) != 1) return 2UL;
  q = p % 3; if (q == 2) return 3UL;
  checkp(q, p);
  q = p % 5; if (q == 2 || q == 3) return 5UL;
  checkp(q, p);
  q = p % 7; if (q != 4 && q >= 3) return 7UL;
  checkp(q, p);
  /* log^2(2^64) < 1968 is enough under GRH (and p^(1/4)log(p) without it)*/
  u_forprime_init(&S, 11, 1967);
  while ((q = u_forprime_next(&S)))
  {
    if (krouu(q, p) < 0) return q;
    checkp(q, p);
  }
  checkp(0, p);
  return 0; /*LCOV_EXCL_LINE*/
}
/* p > 2 a prime */
ulong
nonsquare_Fl(ulong p)
{ return ((p & 3UL) == 3)? p-1: nonsquare1_Fl(p); }

/* allow pi = 0 */
ulong
Fl_2gener_pre(ulong p, ulong pi)
{
  ulong p1 = p-1;
  long e = vals(p1);
  if (e == 1) return p1;
  return Fl_powu_pre(nonsquare1_Fl(p), p1 >> e, p, pi);
}

ulong
Fl_2gener_pre_i(ulong  ns, ulong p, ulong pi)
{
  ulong p1 = p-1;
  long e = vals(p1);
  if (e == 1) return p1;
  return Fl_powu_pre(ns, p1 >> e, p, pi);
}

static ulong
Fl_sqrt_i(ulong a, ulong y, ulong p)
{
  long i, e, k;
  ulong p1, q, v, w;

  if (!a) return 0;
  p1 = p - 1; e = vals(p1);
  if (e == 0) /* p = 2 */
  {
    if (p != 2) pari_err_PRIME("Fl_sqrt [modulus]",utoi(p));
    return ((a & 1) == 0)? 0: 1;
  }
  if (e == 1)
  {
    v = Fl_powu(a, (p+1) >> 2, p);
    if (Fl_sqr(v, p) != a) return ~0UL;
    p1 = p - v; if (v > p1) v = p1;
    return v;
  }
  q = p1 >> e; /* q = (p-1)/2^oo is odd */
  p1 = Fl_powu(a, q >> 1, p); /* a ^ [(q-1)/2] */
  if (!p1) return 0;
  v = Fl_mul(a, p1, p);
  w = Fl_mul(v, p1, p);
  if (!y) y = Fl_powu(nonsquare1_Fl(p), q, p);
  while (w != 1)
  { /* a*w = v^2, y primitive 2^e-th root of 1
       a square --> w even power of y, hence w^(2^(e-1)) = 1 */
    p1 = Fl_sqr(w, p);
    for (k=1; p1 != 1 && k < e; k++) p1 = Fl_sqr(p1, p);
    if (k == e) return ~0UL;
    /* w ^ (2^k) = 1 --> w = y ^ (u * 2^(e-k)), u odd */
    p1 = y;
    for (i=1; i < e-k; i++) p1 = Fl_sqr(p1, p);
    y = Fl_sqr(p1, p); e = k;
    w = Fl_mul(y, w, p);
    v = Fl_mul(v, p1, p);
  }
  p1 = p - v; if (v > p1) v = p1;
  return v;
}

/* Tonelli-Shanks. Assume p is prime and (a,p) != -1. Allow pi = 0 */
ulong
Fl_sqrt_pre_i(ulong a, ulong y, ulong p, ulong pi)
{
  long i, e, k;
  ulong p1, q, v, w;

  if (!pi) return Fl_sqrt_i(a, y, p);
  if (!a) return 0;
  p1 = p - 1; e = vals(p1);
  if (e == 0) /* p = 2 */
  {
    if (p != 2) pari_err_PRIME("Fl_sqrt [modulus]",utoi(p));
    return ((a & 1) == 0)? 0: 1;
  }
  if (e == 1)
  {
    v = Fl_powu_pre(a, (p+1) >> 2, p, pi);
    if (Fl_sqr_pre(v, p, pi) != a) return ~0UL;
    p1 = p - v; if (v > p1) v = p1;
    return v;
  }
  q = p1 >> e; /* q = (p-1)/2^oo is odd */
  p1 = Fl_powu_pre(a, q >> 1, p, pi); /* a ^ [(q-1)/2] */
  if (!p1) return 0;
  v = Fl_mul_pre(a, p1, p, pi);
  w = Fl_mul_pre(v, p1, p, pi);
  if (!y) y = Fl_powu_pre(nonsquare1_Fl(p), q, p, pi);
  while (w != 1)
  { /* a*w = v^2, y primitive 2^e-th root of 1
       a square --> w even power of y, hence w^(2^(e-1)) = 1 */
    p1 = Fl_sqr_pre(w,p,pi);
    for (k=1; p1 != 1 && k < e; k++) p1 = Fl_sqr_pre(p1,p,pi);
    if (k == e) return ~0UL;
    /* w ^ (2^k) = 1 --> w = y ^ (u * 2^(e-k)), u odd */
    p1 = y;
    for (i=1; i < e-k; i++) p1 = Fl_sqr_pre(p1, p, pi);
    y = Fl_sqr_pre(p1, p, pi); e = k;
    w = Fl_mul_pre(y, w, p, pi);
    v = Fl_mul_pre(v, p1, p, pi);
  }
  p1 = p - v; if (v > p1) v = p1;
  return v;
}

ulong
Fl_sqrt(ulong a, ulong p)
{ ulong pi = (p & HIGHMASK)? get_Fl_red(p): 0; return Fl_sqrt_pre_i(a, 0, p, pi); }

ulong
Fl_sqrt_pre(ulong a, ulong p, ulong pi)
{ return Fl_sqrt_pre_i(a, 0, p, pi); }

/* allow pi = 0 */
static ulong
Fl_lgener_pre_all(ulong l, long e, ulong r, ulong p, ulong pi, ulong *pt_m)
{
  ulong x, y, m, le1 = upowuu(l, e-1);
  for (x = 2; ; x++)
  {
    y = Fl_powu_pre(x, r, p, pi);
    if (y==1) continue;
    m = Fl_powu_pre(y, le1, p, pi);
    if (m != 1) break;
  }
  *pt_m = m; return y;
}

/* solve x^l = a , l prime in G of order q.
 *
 * q =  (l^e)*r, e >= 1, (r,l) = 1
 * y generates the l-Sylow of G
 * m = y^(l^(e-1)) != 1 */
static ulong
Fl_sqrtl_raw(ulong a, ulong l, ulong e, ulong r, ulong p, ulong pi, ulong y, ulong m)
{
  ulong u2, p1, v, w, z, dl;
  if (a==0) return a;
  u2 = Fl_inv(l%r, r);
  v = Fl_powu_pre(a, u2, p, pi);
  w = Fl_powu_pre(v, l, p, pi);
  w = pi? Fl_mul_pre(w, Fl_inv(a, p), p, pi): Fl_div(w, a, p);
  if (w==1) return v;
  if (y==0) y = Fl_lgener_pre_all(l, e, r, p, pi, &m);
  while (w!=1)
  {
    ulong k = 0;
    p1 = w;
    do
    {
      z = p1; p1 = Fl_powu_pre(p1, l, p, pi);
      if (++k == e) return ULONG_MAX;
    } while (p1!=1);
    dl = Fl_log_pre(z, m, l, p, pi);
    dl = Fl_neg(dl, l);
    p1 = Fl_powu_pre(y,dl*upowuu(l,e-k-1),p,pi);
    m = Fl_powu_pre(m, dl, p, pi);
    e = k;
    v = pi? Fl_mul_pre(p1,v,p,pi): Fl_mul(p1,v,p);
    y = Fl_powu_pre(p1,l,p,pi);
    w = pi? Fl_mul_pre(y,w,p,pi): Fl_mul(y,w,p);
  }
  return v;
}

/* allow pi = 0 */
static ulong
Fl_sqrtl_i(ulong a, ulong l, ulong p, ulong pi, ulong y, ulong m)
{
  ulong r, e = u_lvalrem(p-1, l, &r);
  return Fl_sqrtl_raw(a, l, e, r, p, pi, y, m);
}
/* allow pi = 0 */
ulong
Fl_sqrtl_pre(ulong a, ulong l, ulong p, ulong pi)
{ return Fl_sqrtl_i(a, l, p, pi, 0, 0); }

ulong
Fl_sqrtl(ulong a, ulong l, ulong p)
{ ulong pi = (p & HIGHMASK)? get_Fl_red(p): 0;
  return Fl_sqrtl_i(a, l, p, pi, 0, 0); }

/* allow pi = 0 */
ulong
Fl_sqrtn_pre(ulong a, long n, ulong p, ulong pi, ulong *zetan)
{
  ulong m, q = p-1, z;
  ulong nn = n >= 0 ? (ulong)n: -(ulong)n;
  if (a==0)
  {
    if (n < 0) pari_err_INV("Fl_sqrtn", mkintmod(gen_0,utoi(p)));
    if (zetan) *zetan = 1UL;
    return 0;
  }
  if (n==1)
  {
    if (zetan) *zetan = 1;
    return n < 0? Fl_inv(a,p): a;
  }
  if (n==2)
  {
    if (zetan) *zetan = p-1;
    return Fl_sqrt_pre_i(a, 0, p, pi);
  }
  if (a == 1 && !zetan) return a;
  m = ugcd(nn, q);
  z = 1;
  if (m!=1)
  {
    GEN F = factoru(m);
    long i, j, e;
    ulong r, zeta, y, l;
    for (i = nbrows(F); i; i--)
    {
      l = ucoeff(F,i,1);
      j = ucoeff(F,i,2);
      e = u_lvalrem(q,l, &r);
      y = Fl_lgener_pre_all(l, e, r, p, pi, &zeta);
      if (zetan)
      {
        ulong Y = Fl_powu_pre(y, upowuu(l,e-j), p, pi);
        z = pi? Fl_mul_pre(z, Y, p, pi): Fl_mul(z, Y, p);
      }
      if (a!=1)
        do
        {
          a = Fl_sqrtl_raw(a, l, e, r, p, pi, y, zeta);
          if (a==ULONG_MAX) return ULONG_MAX;
        } while (--j);
    }
  }
  if (m != nn)
  {
    ulong qm = q/m, nm = (nn/m) % qm;
    a = Fl_powu_pre(a, Fl_inv(nm, qm), p, pi);
  }
  if (n < 0) a = Fl_inv(a, p);
  if (zetan) *zetan = z;
  return a;
}

ulong
Fl_sqrtn(ulong a, long n, ulong p, ulong *zetan)
{
  ulong pi = (p & HIGHMASK)? get_Fl_red(p): 0;
  return Fl_sqrtn_pre(a, n, p, pi, zetan);
}

/* Cipolla is better than Tonelli-Shanks when e = v_2(p-1) is "too big".
 * Otherwise, is a constant times worse; for p = 3 (mod 4), is about 3 times worse,
 * and in average is about 2 or 2.5 times worse. But try both algorithms for
 * S(n) = (2^n+3)^2-8 with n = 750, 771, 779, 790, 874, 1176, 1728, 2604, etc.
 *
 * If X^2 := t^2 - a  is not a square in F_p (so X is in F_p^2), then
 *   (t+X)^(p+1) = (t-X)(t+X) = a,   hence  sqrt(a) = (t+X)^((p+1)/2)  in F_p^2.
 * If (a|p)=1, then sqrt(a) is in F_p.
 * cf: LNCS 2286, pp 430-434 (2002)  [Gonzalo Tornaria] */

/* compute y^2, y = y[1] + y[2] X */
static GEN
sqrt_Cipolla_sqr(void *data, GEN y)
{
  GEN u = gel(y,1), v = gel(y,2), p = gel(data,2), n = gel(data,3);
  GEN u2 = sqri(u), v2 = sqri(v);
  v = subii(sqri(addii(v,u)), addii(u2,v2));
  u = addii(u2, mulii(v2,n));
  retmkvec2(modii(u,p), modii(v,p));
}
/* compute (t+X) y^2 */
static GEN
sqrt_Cipolla_msqr(void *data, GEN y)
{
  GEN u = gel(y,1), v = gel(y,2), a = gel(data,1), p = gel(data,2);
  ulong t = gel(data,4)[2];
  GEN d = addii(u, mului(t,v)), d2 = sqri(d);
  GEN b = remii(mulii(a,v), p);
  u = subii(mului(t,d2), mulii(b,addii(u,d)));
  v = subii(d2, mulii(b,v));
  retmkvec2(modii(u,p), modii(v,p));
}
/* assume a reduced mod p [ otherwise correct but inefficient ] */
static GEN
sqrt_Cipolla(GEN a, GEN p)
{
  pari_sp av;
  GEN u, n, y, pov2;
  ulong t;

  if (kronecker(a, p) < 0) return NULL;
  pov2 = shifti(p,-1); /* center to avoid multiplying by huge base*/
  if (cmpii(a,pov2) > 0) a = subii(a,p);
  av = avma;
  for (t=1; ; t++, set_avma(av))
  {
    n = subsi((long)(t*t), a);
    if (kronecker(n, p) < 0) break;
  }

  /* compute (t+X)^((p-1)/2) =: u+vX */
  u = utoipos(t);
  y = gen_pow_fold(mkvec2(u, gen_1), pov2, mkvec4(a,p,n,u),
                   sqrt_Cipolla_sqr, sqrt_Cipolla_msqr);
  /* Now u+vX = (t+X)^((p-1)/2); thus
   *   (u+vX)(t+X) = sqrt(a) + 0 X
   * Whence,
   *   sqrt(a) = (u+vt)t - v*a
   *   0       = (u+vt)
   * Thus a square root is v*a */
  return Fp_mul(gel(y,2), a, p);
}

/* Return NULL if p is found to be composite.
 * p odd, q = (p-1)/2^oo is odd */
static GEN
Fp_2gener_all(GEN q, GEN p)
{
  long k;
  for (k = 2;; k++)
  {
    long i = kroui(k, p);
    if (i < 0) return Fp_pow(utoipos(k), q, p);
    if (i == 0) return NULL;
  }
}

/* Return NULL if p is found to be composite */
GEN
Fp_2gener(GEN p)
{
  GEN q = subiu(p, 1);
  long e = Z_lvalrem(q, 2, &q);
  if (e == 0 && !equaliu(p,2)) return NULL;
  return Fp_2gener_all(q, p);
}

GEN
Fp_2gener_i(GEN ns, GEN p)
{
  GEN q = subiu(p,1);
  long e = vali(q);
  if (e == 1) return q;
  return Fp_pow(ns, shifti(q,-e), p);
}

static GEN
nonsquare_Fp(GEN p)
{
  forprime_t T;
  ulong a;
  if (mod4(p)==3) return gen_m1;
  if (mod8(p)==5) return gen_2;
  u_forprime_init(&T, 3, ULONG_MAX);
  while((a = u_forprime_next(&T)))
    if (kroui(a,p) < 0) return utoi(a);
  pari_err_PRIME("Fp_sqrt [modulus]",p);
  return NULL; /* LCOV_EXCL_LINE */
}

static GEN
Fp_rootsof1(ulong l, GEN p)
{
  GEN z, pl = diviuexact(subis(p,1),l);
  ulong a;
  forprime_t T;
  u_forprime_init(&T, 3, ULONG_MAX);
  while((a = u_forprime_next(&T)))
  {
    z = Fp_pow(utoi(a), pl, p);
    if (!equali1(z)) return z;
  }
  pari_err_PRIME("Fp_sqrt [modulus]",p);
  return NULL; /* LCOV_EXCL_LINE */
}

static GEN
Fp_gausssum(long D, GEN p)
{
  long i, l = labs(D);
  GEN z = Fp_rootsof1(l, p);
  GEN s = z, x = z;
  for(i = 2; i < l; i++)
  {
    long k = kross(i,l);
    x = mulii(x, z);
    if (k==1) s = addii(s, x);
    else if (k==-1) s = subii(s, x);
  }
  return s;
}

static GEN
Fp_sqrts(long a, GEN p)
{
  long v = vals(a)>>1;
  GEN r = gen_0;
  a >>= v << 1;
  switch(a)
  {
    case 1:
      r = gen_1;
      break;
    case -1:
      if (mod4(p)==1)
        r = Fp_pow(nonsquare_Fp(p), shifti(p,-2),p);
      else
        r = NULL;
      break;
    case 2:
      if (mod8(p)==1)
      {
        GEN z = Fp_pow(nonsquare_Fp(p), shifti(p,-3),p);
        r = Fp_mul(z,Fp_sub(gen_1,Fp_sqr(z,p),p),p);
      } else if (mod8(p)==7)
        r = Fp_pow(gen_2, shifti(addiu(p,1),-2),p);
      else
        return NULL;
      break;
    case -2:
      if (mod8(p)==1)
      {
        GEN z = Fp_pow(nonsquare_Fp(p), shifti(p,-3),p);
        r = Fp_mul(z,Fp_add(gen_1,Fp_sqr(z,p),p),p);
      } else if (mod8(p)==3)
        r = Fp_pow(gen_m2, shifti(addiu(p,1),-2),p);
      else
        return NULL;
      break;
    case -3:
      if (umodiu(p,3)==1)
      {
        GEN z = Fp_rootsof1(3, p);
        r = Fp_sub(z,Fp_sqr(z,p),p);
      }
      else
        return NULL;
      break;
    case 5: case 13: case 17: case 21: case 29: case 33:
    case -7: case -11: case -15: case -19: case -23:
      if (umodiu(p,labs(a))==1)
        r = Fp_gausssum(a,p);
      else
        return gen_0;
      break;
    default:
      return gen_0;
  }
  return remii(shifti(r, v), p);
}

static GEN
Fp_sqrt_ii(GEN a, GEN y, GEN p)
{
  pari_sp av = avma;
  GEN  q, v, w, p1 = subiu(p,1);
  long i, k, e = vali(p1), as;

  /* direct formulas more efficient */
  if (e == 0) pari_err_PRIME("Fp_sqrt [modulus]",p); /* p != 2 */
  if (e == 1)
  {
    q = addiu(shifti(p1,-2),1); /* (p+1) / 4 */
    v = Fp_pow(a, q, p);
    /* must check equality in case (a/p) = -1 or p not prime */
    av = avma; e = equalii(Fp_sqr(v,p), a); set_avma(av);
    return e? v: NULL;
  }
  as = itos_or_0(a);
  if (!as) as = itos_or_0(subii(a,p));
  if (as)
  {
    GEN res = Fp_sqrts(as, p);
    if (!res) return gc_NULL(av);
    if (signe(res)) return gerepileupto(av, res);
  }
  if (e == 2)
  { /* Atkin's formula */
    GEN I, a2 = shifti(a,1);
    if (cmpii(a2,p) >= 0) a2 = subii(a2,p);
    q = shifti(p1, -3); /* (p-5)/8 */
    v = Fp_pow(a2, q, p);
    I = Fp_mul(a2, Fp_sqr(v,p), p); /* I^2 = -1 */
    v = Fp_mul(a, Fp_mul(v, subiu(I,1), p), p);
    /* must check equality in case (a/p) = -1 or p not prime */
    av = avma; e = equalii(Fp_sqr(v,p), a); set_avma(av);
    return e? v: NULL;
  }
  /* On average, Cipolla is better than Tonelli/Shanks if and only if
   * e(e-1) > 8*log2(n)+20, see LNCS 2286 pp 430 [GTL] */
  if (e*(e-1) > 20 + 8 * expi(p)) return sqrt_Cipolla(a,p);
  /* Tonelli-Shanks */
  av = avma; q = shifti(p1,-e); /* q = (p-1)/2^oo is odd */
  if (!y)
  {
    y = Fp_2gener_all(q, p);
    if (!y) pari_err_PRIME("Fp_sqrt [modulus]",p);
  }
  p1 = Fp_pow(a, shifti(q,-1), p); /* a ^ (q-1)/2 */
  v = Fp_mul(a, p1, p);
  w = Fp_mul(v, p1, p);
  while (!equali1(w))
  { /* a*w = v^2, y primitive 2^e-th root of 1
       a square --> w even power of y, hence w^(2^(e-1)) = 1 */
    p1 = Fp_sqr(w,p);
    for (k=1; !equali1(p1) && k < e; k++) p1 = Fp_sqr(p1,p);
    if (k == e) return NULL; /* p composite or (a/p) != 1 */
    /* w ^ (2^k) = 1 --> w = y ^ (u * 2^(e-k)), u odd */
    p1 = y;
    for (i=1; i < e-k; i++) p1 = Fp_sqr(p1,p);
    y = Fp_sqr(p1, p); e = k;
    w = Fp_mul(y, w, p);
    v = Fp_mul(v, p1, p);
    if (gc_needed(av,1))
    {
      if(DEBUGMEM>1) pari_warn(warnmem,"Fp_sqrt");
      gerepileall(av,3, &y,&w,&v);
    }
  }
  return v;
}

/* Assume p is prime and return NULL if (a,p) = -1; y = NULL or generator
 * of Fp^* 2-Sylow */
GEN
Fp_sqrt_i(GEN a, GEN y, GEN p)
{
  pari_sp av = avma, av2;
  GEN q;

  if (lgefint(p) == 3)
  {
    ulong pp = uel(p,2), u = umodiu(a, pp);
    if (!u) return gen_0;
    u = Fl_sqrt(u, pp);
    return (u == ~0UL)? NULL: utoipos(u);
  }
  a = modii(a, p); if (!signe(a)) return gen_0;
  a = Fp_sqrt_ii(a, y, p); if (!a) return gc_NULL(av);
  /* smallest square root */
  av2 = avma; q = subii(p, a);
  if (cmpii(a, q) > 0) a = q; else set_avma(av2);
  return gerepileuptoint(av, a);
}
GEN
Fp_sqrt(GEN a, GEN p) { return Fp_sqrt_i(a, NULL, p); }

/*********************************************************************/
/**                        GCD & BEZOUT                             **/
/*********************************************************************/

GEN
lcmii(GEN x, GEN y)
{
  pari_sp av;
  GEN a, b;
  if (!signe(x) || !signe(y)) return gen_0;
  av = avma; a = gcdii(x,y);
  if (absequalii(a,y)) { set_avma(av); return absi(x); }
  if (!equali1(a)) y = diviiexact(y,a);
  b = mulii(x,y); setabssign(b); return gerepileuptoint(av, b);
}

/* given x in assume 0 < x < N; return u in (Z/NZ)^* such that u x = gcd(x,N) (mod N);
 * set *pd = gcd(x,N) */
GEN
Fp_invgen(GEN x, GEN N, GEN *pd)
{
  GEN d, d0, e, v;
  if (lgefint(N) == 3)
  {
    ulong dd, NN = N[2], xx = umodiu(x,NN);
    if (!xx) { *pd = N; return gen_0; }
    xx = Fl_invgen(xx, NN, &dd);
    *pd = utoi(dd); return utoi(xx);
  }
  *pd = d = bezout(x, N, &v, NULL);
  if (equali1(d)) return v;
  /* vx = gcd(x,N) (mod N), v coprime to N/d but need not be coprime to N */
  e = diviiexact(N,d);
  d0 = Z_ppo(d, e); /* d = d0 d1, d0 coprime to N/d, rad(d1) | N/d */
  if (equali1(d0)) return v;
  if (!equalii(d,d0)) e = lcmii(e, diviiexact(d,d0));
  return Z_chinese_coprime(v, gen_1, e, d0, mulii(e,d0));
}

/*********************************************************************/
/**                      CHINESE REMAINDERS                         **/
/*********************************************************************/

/* Chinese Remainder Theorem.  x and y must have the same type (integermod,
 * polymod, or polynomial/vector/matrix recursively constructed with these
 * as coefficients). Creates (with the same type) a z in the same residue
 * class as x and the same residue class as y, if it is possible.
 *
 * We also allow (during recursion) two identical objects even if they are
 * not integermod or polymod. For example:
 *
 * ? x = [1, Mod(5, 11), Mod(X + Mod(2, 7), X^2 + 1)];
 * ? y = [1, Mod(7, 17), Mod(X + Mod(0, 3), X^2 + 1)];
 * ? chinese(x, y)
 * %3 = [1, Mod(16, 187), Mod(X + mod(9, 21), X^2 + 1)] */

static GEN
gen_chinese(GEN x, GEN(*f)(GEN,GEN))
{
  GEN z = gassoc_proto(f,x,NULL);
  if (z == gen_1) retmkintmod(gen_0,gen_1);
  return z;
}

/* x t_INTMOD, y t_POLMOD; promote x to t_POLMOD mod Pol(x.mod) then
 * call chinese: makes Mod(0,1) a better "neutral" element */
static GEN
chinese_intpol(GEN x,GEN y)
{
  pari_sp av = avma;
  GEN z = mkpolmod(gel(x,2), scalarpol_shallow(gel(x,1), varn(gel(y,1))));
  return gerepileupto(av, chinese(z, y));
}

GEN
chinese1(GEN x) { return gen_chinese(x,chinese); }

GEN
chinese(GEN x, GEN y)
{
  pari_sp av;
  long tx = typ(x), ty;
  GEN z,p1,p2,d,u,v;

  if (!y) return chinese1(x);
  if (gidentical(x,y)) return gcopy(x);
  ty = typ(y);
  if (tx == ty) switch(tx)
  {
    case t_POLMOD:
    {
      GEN A = gel(x,1), B = gel(y,1);
      GEN a = gel(x,2), b = gel(y,2);
      if (varn(A)!=varn(B)) pari_err_VAR("chinese",A,B);
      if (RgX_equal(A,B)) retmkpolmod(chinese(a,b), gcopy(A)); /*same modulus*/
      av = avma;
      d = RgX_extgcd(A,B,&u,&v);
      p2 = gsub(b, a);
      if (!gequal0(gmod(p2, d))) break;
      p1 = gdiv(A,d);
      p2 = gadd(a, gmul(gmul(u,p1), p2));

      z = cgetg(3, t_POLMOD);
      gel(z,1) = gmul(p1,B);
      gel(z,2) = gmod(p2,gel(z,1));
      return gerepileupto(av, z);
    }
    case t_INTMOD:
    {
      GEN A = gel(x,1), B = gel(y,1);
      GEN a = gel(x,2), b = gel(y,2), c, d, C, U;
      z = cgetg(3,t_INTMOD);
      Z_chinese_pre(A, B, &C, &U, &d);
      c = Z_chinese_post(a, b, C, U, d);
      if (!c) pari_err_OP("chinese", x,y);
      set_avma((pari_sp)z);
      gel(z,1) = icopy(C);
      gel(z,2) = icopy(c); return z;
    }
    case t_POL:
    {
      long i, lx = lg(x), ly = lg(y);
      if (varn(x) != varn(y)) break;
      if (lx < ly) { swap(x,y); lswap(lx,ly); }
      z = cgetg(lx, t_POL); z[1] = x[1];
      for (i=2; i<ly; i++) gel(z,i) = chinese(gel(x,i),gel(y,i));
      if (i < lx)
      {
        GEN _0 = Rg_get_0(y);
        for (   ; i<lx; i++) gel(z,i) = chinese(gel(x,i),_0);
      }
      return z;
    }
    case t_VEC: case t_COL: case t_MAT:
    {
      long i, lx;
      z = cgetg_copy(x, &lx); if (lx!=lg(y)) break;
      for (i=1; i<lx; i++) gel(z,i) = chinese(gel(x,i),gel(y,i));
      return z;
    }
  }
  if (tx == t_POLMOD && ty == t_INTMOD) return chinese_intpol(y,x);
  if (ty == t_POLMOD && tx == t_INTMOD) return chinese_intpol(x,y);
  pari_err_OP("chinese",x,y);
  return NULL; /* LCOV_EXCL_LINE */
}

/* init chinese(Mod(.,A), Mod(.,B)) */
void
Z_chinese_pre(GEN A, GEN B, GEN *pC, GEN *pU, GEN *pd)
{
  GEN u, d = bezout(A,B,&u,NULL); /* U = u(A/d), u(A/d) + v(B/d) = 1 */
  GEN t = diviiexact(A,d);
  *pU = mulii(u, t);
  *pC = mulii(t, B);
  if (pd) *pd = d;
}
/* Assume C = lcm(A, B), U = 0 mod (A/d), U = 1 mod (B/d), a = b mod d,
 * where d = gcd(A,B) or NULL, return x = a (mod A), b (mod B).
 * If d not NULL, check whether a = b mod d. */
GEN
Z_chinese_post(GEN a, GEN b, GEN C, GEN U, GEN d)
{
  GEN b_a;
  if (!signe(a))
  {
    if (d && !dvdii(b, d)) return NULL;
    return Fp_mul(b, U, C);
  }
  b_a = subii(b,a);
  if (d && !dvdii(b_a, d)) return NULL;
  return modii(addii(a, mulii(U, b_a)), C);
}
static ulong
u_chinese_post(ulong a, ulong b, ulong C, ulong U)
{
  if (!a) return Fl_mul(b, U, C);
  return Fl_add(a, Fl_mul(U, Fl_sub(b,a,C), C), C);
}

GEN
Z_chinese(GEN a, GEN b, GEN A, GEN B)
{
  pari_sp av = avma;
  GEN C, U; Z_chinese_pre(A, B, &C, &U, NULL);
  return gerepileuptoint(av, Z_chinese_post(a,b, C, U, NULL));
}
GEN
Z_chinese_all(GEN a, GEN b, GEN A, GEN B, GEN *pC)
{
  GEN U; Z_chinese_pre(A, B, pC, &U, NULL);
  return Z_chinese_post(a,b, *pC, U, NULL);
}

/* return lift(chinese(a mod A, b mod B))
 * assume(A,B)=1, a,b,A,B integers and C = A*B */
GEN
Z_chinese_coprime(GEN a, GEN b, GEN A, GEN B, GEN C)
{
  pari_sp av = avma;
  GEN U = mulii(Fp_inv(A,B), A);
  return gerepileuptoint(av, Z_chinese_post(a,b,C,U, NULL));
}
ulong
u_chinese_coprime(ulong a, ulong b, ulong A, ulong B, ulong C)
{ return u_chinese_post(a,b,C, A * Fl_inv(A % B,B)); }

/* chinese1 for coprime moduli in Z */
static GEN
chinese1_coprime_Z_aux(GEN x, GEN y)
{
  GEN z = cgetg(3, t_INTMOD);
  GEN A = gel(x,1), a = gel(x, 2);
  GEN B = gel(y,1), b = gel(y, 2), C = mulii(A,B);
  pari_sp av = avma;
  GEN U = mulii(Fp_inv(A,B), A);
  gel(z,2) = gerepileuptoint(av, Z_chinese_post(a,b,C,U, NULL));
  gel(z,1) = C; return z;
}
GEN
chinese1_coprime_Z(GEN x) {return gen_chinese(x,chinese1_coprime_Z_aux);}

/*********************************************************************/
/**                    MODULAR EXPONENTIATION                       **/
/*********************************************************************/
/* xa ZV or nv */
GEN
ZV_producttree(GEN xa)
{
  long n = lg(xa)-1;
  long m = n==1 ? 1: expu(n-1)+1;
  GEN T = cgetg(m+1, t_VEC), t;
  long i, j, k;
  t = cgetg(((n+1)>>1)+1, t_VEC);
  if (typ(xa)==t_VECSMALL)
  {
    for (j=1, k=1; k<n; j++, k+=2)
      gel(t, j) = muluu(xa[k], xa[k+1]);
    if (k==n) gel(t, j) = utoi(xa[k]);
  } else {
    for (j=1, k=1; k<n; j++, k+=2)
      gel(t, j) = mulii(gel(xa,k), gel(xa,k+1));
    if (k==n) gel(t, j) = icopy(gel(xa,k));
  }
  gel(T,1) = t;
  for (i=2; i<=m; i++)
  {
    GEN u = gel(T, i-1);
    long n = lg(u)-1;
    t = cgetg(((n+1)>>1)+1, t_VEC);
    for (j=1, k=1; k<n; j++, k+=2)
      gel(t, j) = mulii(gel(u, k), gel(u, k+1));
    if (k==n) gel(t, j) = gel(u, k);
    gel(T, i) = t;
  }
  return T;
}

/* return [A mod P[i], i=1..#P], T = ZV_producttree(P) */
GEN
Z_ZV_mod_tree(GEN A, GEN P, GEN T)
{
  long i,j,k;
  long m = lg(T)-1, n = lg(P)-1;
  GEN t;
  GEN Tp = cgetg(m+1, t_VEC);
  gel(Tp, m) = mkvec(modii(A, gmael(T,m,1)));
  for (i=m-1; i>=1; i--)
  {
    GEN u = gel(T, i);
    GEN v = gel(Tp, i+1);
    long n = lg(u)-1;
    t = cgetg(n+1, t_VEC);
    for (j=1, k=1; k<n; j++, k+=2)
    {
      gel(t, k)   = modii(gel(v, j), gel(u, k));
      gel(t, k+1) = modii(gel(v, j), gel(u, k+1));
    }
    if (k==n) gel(t, k) = gel(v, j);
    gel(Tp, i) = t;
  }
  {
    GEN u = gel(T, i+1);
    GEN v = gel(Tp, i+1);
    long l = lg(u)-1;
    if (typ(P)==t_VECSMALL)
    {
      GEN R = cgetg(n+1, t_VECSMALL);
      for (j=1, k=1; j<=l; j++, k+=2)
      {
        uel(R,k) = umodiu(gel(v, j), P[k]);
        if (k < n)
          uel(R,k+1) = umodiu(gel(v, j), P[k+1]);
      }
      return R;
    }
    else
    {
      GEN R = cgetg(n+1, t_VEC);
      for (j=1, k=1; j<=l; j++, k+=2)
      {
        gel(R,k) = modii(gel(v, j), gel(P,k));
        if (k < n)
          gel(R,k+1) = modii(gel(v, j), gel(P,k+1));
      }
      return R;
    }
  }
}

/* T = ZV_producttree(P), R = ZV_chinesetree(P,T) */
GEN
ZV_chinese_tree(GEN A, GEN P, GEN T, GEN R)
{
  long m = lg(T)-1, n = lg(A)-1;
  long i,j,k;
  GEN Tp = cgetg(m+1, t_VEC);
  GEN M = gel(T, 1);
  GEN t = cgetg(lg(M), t_VEC);
  if (typ(P)==t_VECSMALL)
  {
    for (j=1, k=1; k<n; j++, k+=2)
    {
      pari_sp av = avma;
      GEN a = mului(A[k], gel(R,k)), b = mului(A[k+1], gel(R,k+1));
      GEN tj = modii(addii(mului(P[k],b), mului(P[k+1],a)), gel(M,j));
      gel(t, j) = gerepileuptoint(av, tj);
    }
    if (k==n) gel(t, j) = modii(mului(A[k], gel(R,k)), gel(M, j));
  } else
  {
    for (j=1, k=1; k<n; j++, k+=2)
    {
      pari_sp av = avma;
      GEN a = mulii(gel(A,k), gel(R,k)), b = mulii(gel(A,k+1), gel(R,k+1));
      GEN tj = modii(addii(mulii(gel(P,k),b), mulii(gel(P,k+1),a)), gel(M,j));
      gel(t, j) = gerepileuptoint(av, tj);
    }
    if (k==n) gel(t, j) = modii(mulii(gel(A,k), gel(R,k)), gel(M, j));
  }
  gel(Tp, 1) = t;
  for (i=2; i<=m; i++)
  {
    GEN u = gel(T, i-1), M = gel(T, i);
    GEN t = cgetg(lg(M), t_VEC);
    GEN v = gel(Tp, i-1);
    long n = lg(v)-1;
    for (j=1, k=1; k<n; j++, k+=2)
    {
      pari_sp av = avma;
      gel(t, j) = gerepileuptoint(av, modii(addii(mulii(gel(u, k), gel(v, k+1)),
            mulii(gel(u, k+1), gel(v, k))), gel(M, j)));
    }
    if (k==n) gel(t, j) = gel(v, k);
    gel(Tp, i) = t;
  }
  return gmael(Tp,m,1);
}

static GEN
ncV_polint_center_tree(GEN vA, GEN P, GEN T, GEN R, GEN m2)
{
  long i, l = lg(gel(vA,1)), n = lg(P);
  GEN mod = gmael(T, lg(T)-1, 1), V = cgetg(l, t_COL);
  for (i=1; i < l; i++)
  {
    pari_sp av = avma;
    GEN c, A = cgetg(n, typ(P));
    long j;
    for (j=1; j < n; j++) A[j] = mael(vA,j,i);
    c = Fp_center(ZV_chinese_tree(A, P, T, R), mod, m2);
    gel(V,i) = gerepileuptoint(av, c);
  }
  return V;
}

static GEN
nxV_polint_center_tree(GEN vA, GEN P, GEN T, GEN R, GEN m2)
{
  long i, j, l, n = lg(P);
  GEN mod = gmael(T, lg(T)-1, 1), V, w;
  w = cgetg(n, t_VECSMALL);
  for(j=1; j<n; j++) w[j] = lg(gel(vA,j));
  l = vecsmall_max(w);
  V = cgetg(l, t_POL);
  V[1] = mael(vA,1,1);
  for (i=2; i < l; i++)
  {
    pari_sp av = avma;
    GEN c, A = cgetg(n, typ(P));
    if (typ(P)==t_VECSMALL)
      for (j=1; j < n; j++) A[j] = i < w[j] ? mael(vA,j,i): 0;
    else
      for (j=1; j < n; j++) gel(A,j) = i < w[j] ? gmael(vA,j,i): gen_0;
    c = Fp_center(ZV_chinese_tree(A, P, T, R), mod, m2);
    gel(V,i) = gerepileuptoint(av, c);
  }
  return ZX_renormalize(V, l);
}

static GEN
nxCV_polint_center_tree(GEN vA, GEN P, GEN T, GEN R, GEN m2)
{
  long i, j, l = lg(gel(vA,1)), n = lg(P);
  GEN A = cgetg(n, t_VEC);
  GEN V = cgetg(l, t_COL);
  for (i=1; i < l; i++)
  {
    for (j=1; j < n; j++) gel(A,j) = gmael(vA,j,i);
    gel(V,i) = nxV_polint_center_tree(A, P, T, R, m2);
  }
  return V;
}

static GEN
polint_chinese(GEN worker, GEN mA, GEN P)
{
  long cnt, pending, n, i, j, l = lg(gel(mA,1));
  struct pari_mt pt;
  GEN done, va, M, A;
  pari_timer ti;

  if (l == 1) return cgetg(1, t_MAT);
  cnt = pending = 0;
  n = lg(P);
  A = cgetg(n, t_VEC);
  va = mkvec(A);
  M = cgetg(l, t_MAT);
  if (DEBUGLEVEL>4) timer_start(&ti);
  if (DEBUGLEVEL>5) err_printf("Start parallel Chinese remainder: ");
  mt_queue_start_lim(&pt, worker, l-1);
  for (i=1; i<l || pending; i++)
  {
    long workid;
    for(j=1; j < n; j++) gel(A,j) = gmael(mA,j,i);
    mt_queue_submit(&pt, i, i<l? va: NULL);
    done = mt_queue_get(&pt, &workid, &pending);
    if (done)
    {
      gel(M,workid) = done;
      if (DEBUGLEVEL>5) err_printf("%ld%% ",(++cnt)*100/(l-1));
    }
  }
  if (DEBUGLEVEL>5) err_printf("\n");
  if (DEBUGLEVEL>4) timer_printf(&ti, "nmV_chinese_center");
  mt_queue_end(&pt);
  return M;
}

GEN
nxMV_polint_center_tree_worker(GEN vA, GEN T, GEN R, GEN P, GEN m2)
{
  return nxCV_polint_center_tree(vA, P, T, R, m2);
}

static GEN
nxMV_polint_center_tree_seq(GEN vA, GEN P, GEN T, GEN R, GEN m2)
{
  long i, j, l = lg(gel(vA,1)), n = lg(P);
  GEN A = cgetg(n, t_VEC);
  GEN V = cgetg(l, t_MAT);
  for (i=1; i < l; i++)
  {
    for (j=1; j < n; j++) gel(A,j) = gmael(vA,j,i);
    gel(V,i) = nxCV_polint_center_tree(A, P, T, R, m2);
  }
  return V;
}

static GEN
nxMV_polint_center_tree(GEN mA, GEN P, GEN T, GEN R, GEN m2)
{
  GEN worker = snm_closure(is_entry("_nxMV_polint_worker"), mkvec4(T, R, P, m2));
  return polint_chinese(worker, mA, P);
}

static GEN
nmV_polint_center_tree_seq(GEN vA, GEN P, GEN T, GEN R, GEN m2)
{
  long i, j, l = lg(gel(vA,1)), n = lg(P);
  GEN A = cgetg(n, t_VEC);
  GEN V = cgetg(l, t_MAT);
  for (i=1; i < l; i++)
  {
    for (j=1; j < n; j++) gel(A,j) = gmael(vA,j,i);
    gel(V,i) = ncV_polint_center_tree(A, P, T, R, m2);
  }
  return V;
}

GEN
nmV_polint_center_tree_worker(GEN vA, GEN T, GEN R, GEN P, GEN m2)
{
  return ncV_polint_center_tree(vA, P, T, R, m2);
}

static GEN
nmV_polint_center_tree(GEN mA, GEN P, GEN T, GEN R, GEN m2)
{
  GEN worker = snm_closure(is_entry("_polint_worker"), mkvec4(T, R, P, m2));
  return polint_chinese(worker, mA, P);
}

/* return [A mod P[i], i=1..#P] */
GEN
Z_ZV_mod(GEN A, GEN P)
{
  pari_sp av = avma;
  return gerepilecopy(av, Z_ZV_mod_tree(A, P, ZV_producttree(P)));
}
/* P a t_VECSMALL */
GEN
Z_nv_mod(GEN A, GEN P)
{
  pari_sp av = avma;
  return gerepileuptoleaf(av, Z_ZV_mod_tree(A, P, ZV_producttree(P)));
}
/* B a ZX, T = ZV_producttree(P) */
GEN
ZX_nv_mod_tree(GEN B, GEN A, GEN T)
{
  pari_sp av;
  long i, j, l = lg(B), n = lg(A)-1;
  GEN V = cgetg(n+1, t_VEC);
  for (j=1; j <= n; j++)
  {
    gel(V, j) = cgetg(l, t_VECSMALL);
    mael(V, j, 1) = B[1]&VARNBITS;
  }
  av = avma;
  for (i=2; i < l; i++)
  {
    GEN v = Z_ZV_mod_tree(gel(B, i), A, T);
    for (j=1; j <= n; j++)
      mael(V, j, i) = v[j];
    set_avma(av);
  }
  for (j=1; j <= n; j++)
    (void) Flx_renormalize(gel(V, j), l);
  return V;
}

static GEN
to_ZX(GEN a, long v) { return typ(a)==t_INT? scalarpol(a,v): a; }

GEN
ZXX_nv_mod_tree(GEN P, GEN xa, GEN T, long w)
{
  pari_sp av = avma;
  long i, j, l = lg(P), n = lg(xa)-1;
  GEN V = cgetg(n+1, t_VEC);
  for (j=1; j <= n; j++)
  {
    gel(V, j) = cgetg(l, t_POL);
    mael(V, j, 1) = P[1]&VARNBITS;
  }
  for (i=2; i < l; i++)
  {
    GEN v = ZX_nv_mod_tree(to_ZX(gel(P, i), w), xa, T);
    for (j=1; j <= n; j++)
      gmael(V, j, i) = gel(v,j);
  }
  for (j=1; j <= n; j++)
    (void) FlxX_renormalize(gel(V, j), l);
  return gerepilecopy(av, V);
}

GEN
ZXC_nv_mod_tree(GEN C, GEN xa, GEN T, long w)
{
  pari_sp av = avma;
  long i, j, l = lg(C), n = lg(xa)-1;
  GEN V = cgetg(n+1, t_VEC);
  for (j = 1; j <= n; j++)
    gel(V, j) = cgetg(l, t_COL);
  for (i = 1; i < l; i++)
  {
    GEN v = ZX_nv_mod_tree(to_ZX(gel(C, i), w), xa, T);
    for (j = 1; j <= n; j++)
      gmael(V, j, i) = gel(v,j);
  }
  return gerepilecopy(av, V);
}

GEN
ZXM_nv_mod_tree(GEN M, GEN xa, GEN T, long w)
{
  pari_sp av = avma;
  long i, j, l = lg(M), n = lg(xa)-1;
  GEN V = cgetg(n+1, t_VEC);
  for (j=1; j <= n; j++)
    gel(V, j) = cgetg(l, t_MAT);
  for (i=1; i < l; i++)
  {
    GEN v = ZXC_nv_mod_tree(gel(M, i), xa, T, w);
    for (j=1; j <= n; j++)
      gmael(V, j, i) = gel(v,j);
  }
  return gerepilecopy(av, V);
}

GEN
ZV_nv_mod_tree(GEN B, GEN A, GEN T)
{
  pari_sp av;
  long i, j, l = lg(B), n = lg(A)-1;
  GEN V = cgetg(n+1, t_VEC);
  for (j=1; j <= n; j++) gel(V, j) = cgetg(l, t_VECSMALL);
  av = avma;
  for (i=1; i < l; i++)
  {
    GEN v = Z_ZV_mod_tree(gel(B, i), A, T);
    for (j=1; j <= n; j++) mael(V, j, i) = v[j];
    set_avma(av);
  }
  return V;
}

static GEN
ZM_nv_mod_tree_t(GEN M, GEN xa, GEN T, long t)
{
  pari_sp av = avma;
  long i, j, l = lg(M), n = lg(xa)-1;
  GEN V = cgetg(n+1, t_VEC);
  for (j=1; j <= n; j++) gel(V, j) = cgetg(l, t);
  for (i=1; i < l; i++)
  {
    GEN v = ZV_nv_mod_tree(gel(M, i), xa, T);
    for (j=1; j <= n; j++) gmael(V, j, i) = gel(v,j);
  }
  return gerepilecopy(av, V);
}

GEN
ZM_nv_mod_tree(GEN M, GEN xa, GEN T)
{ return ZM_nv_mod_tree_t(M, xa, T, t_MAT); }

GEN
ZVV_nv_mod_tree(GEN M, GEN xa, GEN T)
{ return ZM_nv_mod_tree_t(M, xa, T, t_VEC); }

static GEN
ZV_sqr(GEN z)
{
  long i,l = lg(z);
  GEN x = cgetg(l, t_VEC);
  if (typ(z)==t_VECSMALL)
    for (i=1; i<l; i++) gel(x,i) = sqru(z[i]);
  else
    for (i=1; i<l; i++) gel(x,i) = sqri(gel(z,i));
  return x;
}

static GEN
ZT_sqr(GEN x)
{
  if (typ(x) == t_INT) return sqri(x);
  pari_APPLY_type(t_VEC, ZT_sqr(gel(x,i)))
}

static GEN
ZV_invdivexact(GEN y, GEN x)
{
  long i, l = lg(y);
  GEN z = cgetg(l,t_VEC);
  if (typ(x)==t_VECSMALL)
    for (i=1; i<l; i++)
    {
      pari_sp av = avma;
      ulong a = Fl_inv(umodiu(diviuexact(gel(y,i),x[i]), x[i]), x[i]);
      set_avma(av); gel(z,i) = utoi(a);
    }
  else
    for (i=1; i<l; i++)
      gel(z,i) = Fp_inv(diviiexact(gel(y,i), gel(x,i)), gel(x,i));
  return z;
}

/* P t_VECSMALL or t_VEC of t_INT  */
GEN
ZV_chinesetree(GEN P, GEN T)
{
  GEN T2 = ZT_sqr(T), P2 = ZV_sqr(P);
  GEN mod = gmael(T,lg(T)-1,1);
  return ZV_invdivexact(Z_ZV_mod_tree(mod, P2, T2), P);
}

static GEN
gc_chinese(pari_sp av, GEN T, GEN a, GEN *pt_mod)
{
  if (!pt_mod)
    return gerepileupto(av, a);
  else
  {
    GEN mod = gmael(T, lg(T)-1, 1);
    gerepileall(av, 2, &a, &mod);
    *pt_mod = mod;
    return a;
  }
}

GEN
ZV_chinese_center(GEN A, GEN P, GEN *pt_mod)
{
  pari_sp av = avma;
  GEN T = ZV_producttree(P);
  GEN R = ZV_chinesetree(P, T);
  GEN a = ZV_chinese_tree(A, P, T, R);
  GEN mod = gmael(T, lg(T)-1, 1);
  GEN ca = Fp_center(a, mod, shifti(mod,-1));
  return gc_chinese(av, T, ca, pt_mod);
}

GEN
ZV_chinese(GEN A, GEN P, GEN *pt_mod)
{
  pari_sp av = avma;
  GEN T = ZV_producttree(P);
  GEN R = ZV_chinesetree(P, T);
  GEN a = ZV_chinese_tree(A, P, T, R);
  return gc_chinese(av, T, a, pt_mod);
}

GEN
nxV_chinese_center_tree(GEN A, GEN P, GEN T, GEN R)
{
  pari_sp av = avma;
  GEN m2 = shifti(gmael(T, lg(T)-1, 1), -1);
  GEN a = nxV_polint_center_tree(A, P, T, R, m2);
  return gerepileupto(av, a);
}

GEN
nxV_chinese_center(GEN A, GEN P, GEN *pt_mod)
{
  pari_sp av = avma;
  GEN T = ZV_producttree(P);
  GEN R = ZV_chinesetree(P, T);
  GEN m2 = shifti(gmael(T, lg(T)-1, 1), -1);
  GEN a = nxV_polint_center_tree(A, P, T, R, m2);
  return gc_chinese(av, T, a, pt_mod);
}

GEN
ncV_chinese_center(GEN A, GEN P, GEN *pt_mod)
{
  pari_sp av = avma;
  GEN T = ZV_producttree(P);
  GEN R = ZV_chinesetree(P, T);
  GEN m2 = shifti(gmael(T, lg(T)-1, 1), -1);
  GEN a = ncV_polint_center_tree(A, P, T, R, m2);
  return gc_chinese(av, T, a, pt_mod);
}

GEN
ncV_chinese_center_tree(GEN A, GEN P, GEN T, GEN R)
{
  pari_sp av = avma;
  GEN m2 = shifti(gmael(T, lg(T)-1, 1), -1);
  GEN a = ncV_polint_center_tree(A, P, T, R, m2);
  return gerepileupto(av, a);
}

GEN
nmV_chinese_center_tree(GEN A, GEN P, GEN T, GEN R)
{
  pari_sp av = avma;
  GEN m2 = shifti(gmael(T, lg(T)-1, 1), -1);
  GEN a = nmV_polint_center_tree(A, P, T, R, m2);
  return gerepileupto(av, a);
}

GEN
nmV_chinese_center_tree_seq(GEN A, GEN P, GEN T, GEN R)
{
  pari_sp av = avma;
  GEN m2 = shifti(gmael(T, lg(T)-1, 1), -1);
  GEN a = nmV_polint_center_tree_seq(A, P, T, R, m2);
  return gerepileupto(av, a);
}

GEN
nmV_chinese_center(GEN A, GEN P, GEN *pt_mod)
{
  pari_sp av = avma;
  GEN T = ZV_producttree(P);
  GEN R = ZV_chinesetree(P, T);
  GEN m2 = shifti(gmael(T, lg(T)-1, 1), -1);
  GEN a = nmV_polint_center_tree(A, P, T, R, m2);
  return gc_chinese(av, T, a, pt_mod);
}

GEN
nxCV_chinese_center_tree(GEN A, GEN P, GEN T, GEN R)
{
  pari_sp av = avma;
  GEN m2 = shifti(gmael(T, lg(T)-1, 1), -1);
  GEN a = nxCV_polint_center_tree(A, P, T, R, m2);
  return gerepileupto(av, a);
}

GEN
nxCV_chinese_center(GEN A, GEN P, GEN *pt_mod)
{
  pari_sp av = avma;
  GEN T = ZV_producttree(P);
  GEN R = ZV_chinesetree(P, T);
  GEN m2 = shifti(gmael(T, lg(T)-1, 1), -1);
  GEN a = nxCV_polint_center_tree(A, P, T, R, m2);
  return gc_chinese(av, T, a, pt_mod);
}

GEN
nxMV_chinese_center_tree_seq(GEN A, GEN P, GEN T, GEN R)
{
  pari_sp av = avma;
  GEN m2 = shifti(gmael(T, lg(T)-1, 1), -1);
  GEN a = nxMV_polint_center_tree_seq(A, P, T, R, m2);
  return gerepileupto(av, a);
}

GEN
nxMV_chinese_center(GEN A, GEN P, GEN *pt_mod)
{
  pari_sp av = avma;
  GEN T = ZV_producttree(P);
  GEN R = ZV_chinesetree(P, T);
  GEN m2 = shifti(gmael(T, lg(T)-1, 1), -1);
  GEN a = nxMV_polint_center_tree(A, P, T, R, m2);
  return gc_chinese(av, T, a, pt_mod);
}

/**********************************************************************
 **                    Powering  over (Z/NZ)^*, small N              **
 **********************************************************************/

/* 2^n mod p; assume n > 1 */
static ulong
Fl_2powu_pre(ulong n, ulong p, ulong pi)
{
  ulong y = 2;
  int j = 1+bfffo(n);
  /* normalize, i.e set highest bit to 1 (we know n != 0) */
  n<<=j; j = BITS_IN_LONG-j; /* first bit is now implicit */
  for (; j; n<<=1,j--)
  {
    y = Fl_sqr_pre(y,p,pi);
    if (n & HIGHBIT) y = Fl_double(y, p);
  }
  return y;
}

/* 2^n mod p; assume n > 1 and !(p & HIGHMASK) */
static ulong
Fl_2powu(ulong n, ulong p)
{
  ulong y = 2;
  int j = 1+bfffo(n);
  /* normalize, i.e set highest bit to 1 (we know n != 0) */
  n<<=j; j = BITS_IN_LONG-j; /* first bit is now implicit */
  for (; j; n<<=1,j--)
  {
    y = (y*y) % p;
    if (n & HIGHBIT) y = Fl_double(y, p);
  }
  return y;
}

/* allow pi = 0 */
ulong
Fl_powu_pre(ulong x, ulong n0, ulong p, ulong pi)
{
  ulong y, z, n;
  if (!pi) return Fl_powu(x, n0, p);
  if (n0 <= 1)
  { /* frequent special cases */
    if (n0 == 1) return x;
    if (n0 == 0) return 1;
  }
  if (x <= 2)
  {
    if (x == 2) return Fl_2powu_pre(n0, p, pi);
    return x; /* 0 or 1 */
  }
  y = 1; z = x; n = n0;
  for(;;)
  {
    if (n&1) y = Fl_mul_pre(y,z,p,pi);
    n>>=1; if (!n) return y;
    z = Fl_sqr_pre(z,p,pi);
  }
}

ulong
Fl_powu(ulong x, ulong n0, ulong p)
{
  ulong y, z, n;
  if (n0 <= 2)
  { /* frequent special cases */
    if (n0 == 2) return Fl_sqr(x,p);
    if (n0 == 1) return x;
    if (n0 == 0) return 1;
  }
  if (x <= 1) return x; /* 0 or 1 */
  if (p & HIGHMASK)
    return Fl_powu_pre(x, n0, p, get_Fl_red(p));
  if (x == 2) return Fl_2powu(n0, p);
  y = 1; z = x; n = n0;
  for(;;)
  {
    if (n&1) y = (y*z) % p;
    n>>=1; if (!n) return y;
    z = (z*z) % p;
  }
}

/* Reduce data dependency to maximize internal parallelism; allow pi = 0 */
GEN
Fl_powers_pre(ulong x, long n, ulong p, ulong pi)
{
  long i, k;
  GEN z = cgetg(n + 2, t_VECSMALL);
  z[1] = 1; if (n == 0) return z;
  z[2] = x;
  if (pi)
  {
    for (i = 3, k=2; i <= n; i+=2, k++)
    {
      z[i] = Fl_sqr_pre(z[k], p, pi);
      z[i+1] = Fl_mul_pre(z[k], z[k+1], p, pi);
    }
    if (i==n+1) z[i] = Fl_sqr_pre(z[k], p, pi);
  }
  else if (p & HIGHMASK)
  {
    for (i = 3, k=2; i <= n; i+=2, k++)
    {
      z[i] = Fl_sqr(z[k], p);
      z[i+1] = Fl_mul(z[k], z[k+1], p);
    }
    if (i==n+1) z[i] = Fl_sqr(z[k], p);
  }
  else
    for (i = 2; i <= n; i++) z[i+1] = (z[i] * x) % p;
  return z;
}

GEN
Fl_powers(ulong x, long n, ulong p)
{
  return Fl_powers_pre(x, n, p, (p & HIGHMASK)? get_Fl_red(p): 0);
}

/**********************************************************************
 **                    Powering  over (Z/NZ)^*, large N              **
 **********************************************************************/
typedef struct muldata {
  GEN (*sqr)(void * E, GEN x);
  GEN (*mul)(void * E, GEN x, GEN y);
  GEN (*mul2)(void * E, GEN x);
} muldata;

/* modified Barrett reduction with one fold */
/* See Fast Modular Reduction, W. Hasenplaugh, G. Gaubatz, V. Gopal, ARITH 18 */

static GEN
Fp_invmBarrett(GEN p, long s)
{
  GEN R, Q = dvmdii(int2n(3*s),p,&R);
  return mkvec2(Q,R);
}

/* a <= (N-1)^2, 2^(2s-2) <= N < 2^(2s). Return 0 <= r < N such that
 * a = r (mod N) */
static GEN
Fp_rem_mBarrett(GEN a, GEN B, long s, GEN N)
{
  pari_sp av = avma;
  GEN P = gel(B, 1), Q = gel(B, 2); /* 2^(3s) = P N + Q, 0 <= Q < N */
  long t = expi(P)+1; /* 2^(t-1) <= P < 2^t */
  GEN u = shifti(a, -3*s), v = remi2n(a, 3*s); /* a = 2^(3s)u + v */
  GEN A = addii(v, mulii(Q,u)); /* 0 <= A < 2^(3s+1) */
  GEN q = shifti(mulii(shifti(A, t-3*s), P), -t); /* A/N - 4 < q <= A/N */
  GEN r = subii(A, mulii(q, N));
  GEN sr= subii(r,N);     /* 0 <= r < 4*N */
  if (signe(sr)<0) return gerepileuptoint(av, r);
  r=sr; sr = subii(r,N);  /* 0 <= r < 3*N */
  if (signe(sr)<0) return gerepileuptoint(av, r);
  r=sr; sr = subii(r,N);  /* 0 <= r < 2*N */
  return gerepileuptoint(av, signe(sr)>=0 ? sr:r);
}

/* Montgomery reduction */

INLINE ulong
init_montdata(GEN N) { return (ulong) -invmod2BIL(mod2BIL(N)); }

struct montred
{
  GEN N;
  ulong inv;
};

/* Montgomery reduction */
static GEN
_sqr_montred(void * E, GEN x)
{
  struct montred * D = (struct montred *) E;
  return red_montgomery(sqri(x), D->N, D->inv);
}

/* Montgomery reduction */
static GEN
_mul_montred(void * E, GEN x, GEN y)
{
  struct montred * D = (struct montred *) E;
  return red_montgomery(mulii(x, y), D->N, D->inv);
}

static GEN
_mul2_montred(void * E, GEN x)
{
  struct montred * D = (struct montred *) E;
  GEN z = shifti(_sqr_montred(E, x), 1);
  long l = lgefint(D->N);
  while (lgefint(z) > l) z = subii(z, D->N);
  return z;
}

static GEN
_sqr_remii(void* N, GEN x)
{ return remii(sqri(x), (GEN) N); }

static GEN
_mul_remii(void* N, GEN x, GEN y)
{ return remii(mulii(x, y), (GEN) N); }

static GEN
_mul2_remii(void* N, GEN x)
{ return Fp_double(_sqr_remii(N, x), (GEN)N); }

struct redbarrett
{
  GEN iM, N;
  long s;
};

static GEN
_sqr_remiibar(void *E, GEN x)
{
  struct redbarrett * D = (struct redbarrett *) E;
  return Fp_rem_mBarrett(sqri(x), D->iM, D->s, D->N);
}

static GEN
_mul_remiibar(void *E, GEN x, GEN y)
{
  struct redbarrett * D = (struct redbarrett *) E;
  return Fp_rem_mBarrett(mulii(x, y), D->iM, D->s, D->N);
}

static GEN
_mul2_remiibar(void *E, GEN x)
{
  struct redbarrett * D = (struct redbarrett *) E;
  return Fp_double(_sqr_remiibar(E, x), D->N);
}

static long
Fp_select_red(GEN *y, ulong k, GEN N, long lN, muldata *D, void **pt_E)
{
  if (lN >= Fp_POW_BARRETT_LIMIT && (k==0 || ((double)k)*expi(*y) > 2 + expi(N)))
  {
    struct redbarrett * E = (struct redbarrett *) stack_malloc(sizeof(struct redbarrett));
    D->sqr = &_sqr_remiibar;
    D->mul = &_mul_remiibar;
    D->mul2 = &_mul2_remiibar;
    E->N = N;
    E->s = 1+(expi(N)>>1);
    E->iM = Fp_invmBarrett(N, E->s);
    *pt_E = (void*) E;
    return 0;
  }
  else if (mod2(N) && lN < Fp_POW_REDC_LIMIT)
  {
    struct montred * E = (struct montred *) stack_malloc(sizeof(struct montred));
    *y = remii(shifti(*y, bit_accuracy(lN)), N);
    D->sqr = &_sqr_montred;
    D->mul = &_mul_montred;
    D->mul2 = &_mul2_montred;
    E->N = N;
    E->inv = init_montdata(N);
    *pt_E = (void*) E;
    return 1;
  }
  else
  {
    D->sqr = &_sqr_remii;
    D->mul = &_mul_remii;
    D->mul2 = &_mul2_remii;
    *pt_E = (void*) N;
    return 0;
  }
}

GEN
Fp_powu(GEN A, ulong k, GEN N)
{
  long lN = lgefint(N);
  int base_is_2, use_montgomery;
  muldata D;
  void *E;
  pari_sp av;

  if (lN == 3) {
    ulong n = uel(N,2);
    return utoi( Fl_powu(umodiu(A, n), k, n) );
  }
  if (k <= 2)
  { /* frequent special cases */
    if (k == 2) return Fp_sqr(A,N);
    if (k == 1) return A;
    if (k == 0) return gen_1;
  }
  av = avma; A = modii(A,N);
  base_is_2 = 0;
  if (lgefint(A) == 3) switch(A[2])
  {
    case 1: set_avma(av); return gen_1;
    case 2:  base_is_2 = 1; break;
  }

  /* TODO: Move this out of here and use for general modular computations */
  use_montgomery = Fp_select_red(&A, k, N, lN, &D, &E);
  if (base_is_2)
    A = gen_powu_fold_i(A, k, E, D.sqr, D.mul2);
  else
    A = gen_powu_i(A, k, E, D.sqr, D.mul);
  if (use_montgomery)
  {
    A = red_montgomery(A, N, ((struct montred *) E)->inv);
    if (cmpii(A, N) >= 0) A = subii(A,N);
  }
  return gerepileuptoint(av, A);
}

GEN
Fp_pows(GEN A, long k, GEN N)
{
  if (lgefint(N) == 3) {
    ulong n = N[2];
    ulong a = umodiu(A, n);
    if (k < 0) {
      a = Fl_inv(a, n);
      k = -k;
    }
    return utoi( Fl_powu(a, (ulong)k, n) );
  }
  if (k < 0) { A = Fp_inv(A, N); k = -k; };
  return Fp_powu(A, (ulong)k, N);
}

/* A^K mod N */
GEN
Fp_pow(GEN A, GEN K, GEN N)
{
  pari_sp av;
  long s, lN = lgefint(N), sA, sy;
  int base_is_2, use_montgomery;
  GEN y;
  muldata D;
  void *E;

  s = signe(K);
  if (!s) return dvdii(A,N)? gen_0: gen_1;
  if (lN == 3 && lgefint(K) == 3)
  {
    ulong n = N[2], a = umodiu(A, n);
    if (s < 0) a = Fl_inv(a, n);
    if (a <= 1) return utoi(a); /* 0 or 1 */
    return utoi(Fl_powu(a, uel(K,2), n));
  }

  av = avma;
  if (s < 0) y = Fp_inv(A,N);
  else
  {
    y = modii(A,N);
    if (!signe(y)) { set_avma(av); return gen_0; }
  }
  if (lgefint(K) == 3) return gerepileuptoint(av, Fp_powu(y, K[2], N));

  base_is_2 = 0;
  sy = abscmpii(y, shifti(N,-1)) > 0;
  if (sy) y = subii(N,y);
  sA = sy && mod2(K);
  if (lgefint(y) == 3) switch(y[2])
  {
    case 1:  set_avma(av); return sA ? subis(N,1): gen_1;
    case 2:  base_is_2 = 1; break;
  }

  /* TODO: Move this out of here and use for general modular computations */
  use_montgomery = Fp_select_red(&y, 0UL, N, lN, &D, &E);
  if (base_is_2)
    y = gen_pow_fold_i(y, K, E, D.sqr, D.mul2);
  else
    y = gen_pow_i(y, K, E, D.sqr, D.mul);
  if (use_montgomery)
  {
    y = red_montgomery(y, N, ((struct montred *) E)->inv);
    if (cmpii(y,N) >= 0) y = subii(y,N);
  }
  if (sA) y = subii(N, y);
  return gerepileuptoint(av,y);
}

static GEN
_Fp_mul(void *E, GEN x, GEN y) { return Fp_mul(x,y,(GEN)E); }
static GEN
_Fp_sqr(void *E, GEN x) { return Fp_sqr(x,(GEN)E); }
static GEN
_Fp_one(void *E) { (void) E; return gen_1; }

GEN
Fp_pow_init(GEN x, GEN n, long k, GEN p)
{ return gen_pow_init(x, n, k, (void*)p, &_Fp_sqr, &_Fp_mul); }

GEN
Fp_pow_table(GEN R, GEN n, GEN p)
{ return gen_pow_table(R, n, (void*)p, &_Fp_one, &_Fp_mul); }

GEN
Fp_powers(GEN x, long n, GEN p)
{
  if (lgefint(p) == 3)
    return Flv_to_ZV(Fl_powers(umodiu(x, uel(p, 2)), n, uel(p, 2)));
  return gen_powers(x, n, 1, (void*)p, _Fp_sqr, _Fp_mul, _Fp_one);
}

GEN
FpV_prod(GEN V, GEN p) { return gen_product(V, (void *)p, &_Fp_mul); }

static GEN
_Fp_pow(void *E, GEN x, GEN n) { return Fp_pow(x,n,(GEN)E); }
static GEN
_Fp_rand(void *E) { return addiu(randomi(subiu((GEN)E,1)),1); }

static GEN Fp_easylog(void *E, GEN a, GEN g, GEN ord);
static const struct bb_group Fp_star={_Fp_mul,_Fp_pow,_Fp_rand,hash_GEN,
                                      equalii,equali1,Fp_easylog};

static GEN
_Fp_red(void *E, GEN x) { return Fp_red(x, (GEN)E); }
static GEN
_Fp_add(void *E, GEN x, GEN y) { (void) E; return addii(x,y); }
static GEN
_Fp_neg(void *E, GEN x) { (void) E; return negi(x); }
static GEN
_Fp_rmul(void *E, GEN x, GEN y) { (void) E; return mulii(x,y); }
static GEN
_Fp_inv(void *E, GEN x) { return Fp_inv(x,(GEN)E); }
static int
_Fp_equal0(GEN x) { return signe(x)==0; }
static GEN
_Fp_s(void *E, long x) { (void) E; return stoi(x); }

static const struct bb_field Fp_field={_Fp_red,_Fp_add,_Fp_rmul,_Fp_neg,
                                        _Fp_inv,_Fp_equal0,_Fp_s};

const struct bb_field *get_Fp_field(void **E, GEN p)
{ *E = (void*)p; return &Fp_field; }

/*********************************************************************/
/**               ORDER of INTEGERMOD x  in  (Z/nZ)*                **/
/*********************************************************************/
ulong
Fl_order(ulong a, ulong o, ulong p)
{
  pari_sp av = avma;
  GEN m, P, E;
  long i;
  if (a==1) return 1;
  if (!o) o = p-1;
  m = factoru(o);
  P = gel(m,1);
  E = gel(m,2);
  for (i = lg(P)-1; i; i--)
  {
    ulong j, l = P[i], e = E[i], t = o / upowuu(l,e), y = Fl_powu(a, t, p);
    if (y == 1) o = t;
    else for (j = 1; j < e; j++)
    {
      y = Fl_powu(y, l, p);
      if (y == 1) { o = t *  upowuu(l, j); break; }
    }
  }
  return gc_ulong(av, o);
}

/*Find the exact order of a assuming a^o==1*/
GEN
Fp_order(GEN a, GEN o, GEN p) {
  if (lgefint(p) == 3 && (!o || typ(o) == t_INT))
  {
    ulong pp = p[2], oo = (o && lgefint(o)==3)? uel(o,2): pp-1;
    return utoi( Fl_order(umodiu(a, pp), oo, pp) );
  }
  return gen_order(a, o, (void*)p, &Fp_star);
}
GEN
Fp_factored_order(GEN a, GEN o, GEN p)
{ return gen_factored_order(a, o, (void*)p, &Fp_star); }

/* return order of a mod p^e, e > 0, pe = p^e */
static GEN
Zp_order(GEN a, GEN p, long e, GEN pe)
{
  GEN ap, op;
  if (absequaliu(p, 2))
  {
    if (e == 1) return gen_1;
    if (e == 2) return mod4(a) == 1? gen_1: gen_2;
    if (mod4(a) == 1) op = gen_1; else { op = gen_2; a = Fp_sqr(a, pe); }
  } else {
    ap = (e == 1)? a: remii(a,p);
    op = Fp_order(ap, subiu(p,1), p);
    if (e == 1) return op;
    a = Fp_pow(a, op, pe); /* 1 mod p */
  }
  if (equali1(a)) return op;
  return mulii(op, powiu(p, e - Z_pval(subiu(a,1), p)));
}

GEN
znorder(GEN x, GEN o)
{
  pari_sp av = avma;
  GEN b, a;

  if (typ(x) != t_INTMOD) pari_err_TYPE("znorder [t_INTMOD expected]",x);
  b = gel(x,1); a = gel(x,2);
  if (!equali1(gcdii(a,b))) pari_err_COPRIME("znorder", a,b);
  if (!o)
  {
    GEN fa = Z_factor(b), P = gel(fa,1), E = gel(fa,2);
    long i, l = lg(P);
    o = gen_1;
    for (i = 1; i < l; i++)
    {
      GEN p = gel(P,i);
      long e = itos(gel(E,i));

      if (l == 2)
        o = Zp_order(a, p, e, b);
      else {
        GEN pe = powiu(p,e);
        o = lcmii(o, Zp_order(remii(a,pe), p, e, pe));
      }
    }
    return gerepileuptoint(av, o);
  }
  return Fp_order(a, o, b);
}

/*********************************************************************/
/**               DISCRETE LOGARITHM  in  (Z/nZ)*                   **/
/*********************************************************************/
static GEN
Fp_log_halfgcd(ulong bnd, GEN C, GEN g, GEN p)
{
  pari_sp av = avma;
  GEN h1, h2, F, G;
  if (!Fp_ratlift(g,p,C,shifti(C,-1),&h1,&h2)) return gc_NULL(av);
  if ((F = Z_issmooth_fact(h1, bnd)) && (G = Z_issmooth_fact(h2, bnd)))
  {
    GEN M = cgetg(3, t_MAT);
    gel(M,1) = vecsmall_concat(gel(F, 1),gel(G, 1));
    gel(M,2) = vecsmall_concat(gel(F, 2),zv_neg_inplace(gel(G, 2)));
    return gerepileupto(av, M);
  }
  return gc_NULL(av);
}

static GEN
Fp_log_find_rel(GEN b, ulong bnd, GEN C, GEN p, GEN *g, long *e)
{
  GEN rel;
  do { (*e)++; *g = Fp_mul(*g, b, p); rel = Fp_log_halfgcd(bnd, C, *g, p); }
  while (!rel);
  return rel;
}

struct Fp_log_rel
{
  GEN rel;
  ulong prmax;
  long nbrel, nbmax, nbgen;
};

static long
tr(long i) { return odd(i) ? (i+1)>>1: -(i>>1); }

static long
rt(long i) { return i>0 ? 2*i-1: -2*i; }

/* add u^e */
static void
addifsmooth1(struct Fp_log_rel *r, GEN z, long u, long e)
{
  pari_sp av = avma;
  long off = r->prmax+1;
  GEN F = cgetg(3, t_MAT);
  gel(F,1) = vecsmall_append(gel(z,1), off+rt(u));
  gel(F,2) = vecsmall_append(gel(z,2), e);
  gel(r->rel,++r->nbrel) = gerepileupto(av, F);
}

/* add u^-1 v^-1 */
static void
addifsmooth2(struct Fp_log_rel *r, GEN z, long u, long v)
{
  pari_sp av = avma;
  long off = r->prmax+1;
  GEN P = mkvecsmall2(off+rt(u),off+rt(v)), E = mkvecsmall2(-1,-1);
  GEN F = cgetg(3, t_MAT);
  gel(F,1) = vecsmall_concat(gel(z,1), P);
  gel(F,2) = vecsmall_concat(gel(z,2), E);
  gel(r->rel,++r->nbrel) = gerepileupto(av, F);
}

/* Let p=C^2+c
 * Solve h = (C+x)*(C+a)-p = 0 [mod l]
 * h= -c+x*(C+a)+C*a = 0  [mod l]
 * x = (c-C*a)/(C+a) [mod l]
 * h = -c+C*(x+a)+a*x */
GEN
Fp_log_sieve_worker(long a, long prmax, GEN C, GEN c, GEN Ci, GEN ci, GEN pi, GEN sz)
{
  pari_sp ltop = avma;
  long i, j, th, n = lg(pi)-1, rel = 1, ab = labs(a), ae;
  GEN sieve = zero_zv(2*ab+2)+1+ab;
  GEN L = cgetg(1+2*ab+2, t_VEC);
  pari_sp av = avma;
  GEN z, h = addis(C,a);
  if ((z = Z_issmooth_fact(h, prmax)))
  {
    gel(L, rel++) = mkvec2(z, mkvecsmall3(1, a, -1));
    av = avma;
  }
  for (i=1; i<=n; i++)
  {
    ulong li = pi[i], s = sz[i], al = smodss(a,li);
    ulong iv = Fl_invsafe(Fl_add(Ci[i],al,li),li);
    long u;
    if (!iv) continue;
    u = Fl_add(Fl_mul(Fl_sub(ci[i],Fl_mul(Ci[i],al,li),li), iv ,li),ab%li,li)-ab;
    for(j = u; j<=ab; j+=li) sieve[j] += s;
  }
  if (a)
  {
    long e = expi(mulis(C,a));
    th = e - expu(e) - 1;
  } else th = -1;
  ae = a>=0 ? ab-1: ab;
  for (j = 1-ab; j <= ae; j++)
    if (sieve[j]>=th)
    {
      GEN h = absi(addis(subii(mulis(C,a+j),c), a*j));
      if ((z = Z_issmooth_fact(h, prmax)))
      {
        gel(L, rel++) = mkvec2(z, mkvecsmall3(2, a, j));
        av = avma;
      } else set_avma(av);
    }
  /* j = a */
  if (sieve[a]>=th)
  {
    GEN h = absi(addiu(subii(mulis(C,2*a),c), a*a));
    if ((z = Z_issmooth_fact(h, prmax)))
      gel(L, rel++) = mkvec2(z, mkvecsmall3(1, a, -2));
  }
  setlg(L, rel); return gerepilecopy(ltop, L);
}

static long
Fp_log_sieve(struct Fp_log_rel *r, GEN C, GEN c, GEN Ci, GEN ci, GEN pi, GEN sz)
{
  struct pari_mt pt;
  long i, j, nb = 0;
  GEN worker = snm_closure(is_entry("_Fp_log_sieve_worker"),
               mkvecn(7, utoi(r->prmax), C, c, Ci, ci, pi, sz));
  long running, pending = 0;
  GEN W = zerovec(r->nbgen);
  mt_queue_start_lim(&pt, worker, r->nbgen);
  for (i = 0; (running = (i < r->nbgen)) || pending; i++)
  {
    GEN done;
    long idx;
    mt_queue_submit(&pt, i, running ? mkvec(stoi(tr(i))): NULL);
    done = mt_queue_get(&pt, &idx, &pending);
    if (!done || lg(done)==1) continue;
    gel(W, idx+1) = done;
    nb += lg(done)-1;
    if (DEBUGLEVEL && (i&127)==0)
      err_printf("%ld%% ",100*nb/r->nbmax);
  }
  mt_queue_end(&pt);
  for(j = 1; j <= r->nbgen && r->nbrel < r->nbmax; j++)
  {
    long ll, m;
    GEN L = gel(W,j);
    if (isintzero(L)) continue;
    ll = lg(L);
    for (m=1; m<ll && r->nbrel < r->nbmax ; m++)
    {
      GEN Lm = gel(L,m), h = gel(Lm, 1), v = gel(Lm, 2);
      if (v[1] == 1)
        addifsmooth1(r, h, v[2], v[3]);
      else
        addifsmooth2(r, h, v[2], v[3]);
    }
  }
  return j;
}

static GEN
ECP_psi(GEN x, GEN y)
{
  long prec = realprec(x);
  GEN lx = glog(x, prec), ly = glog(y, prec);
  GEN u = gdiv(lx, ly);
  return gpow(u, gneg(u),prec);
}

struct computeG
{
  GEN C;
  long bnd, nbi;
};

static GEN
_computeG(void *E, GEN gen)
{
  struct computeG * d = (struct computeG *) E;
  GEN ps = ECP_psi(gmul(gen,d->C), stoi(d->bnd));
  return gsub(gmul(gsqr(gen),ps),gmulgs(gaddgs(gen,d->nbi),3));
}

static long
compute_nbgen(GEN C, long bnd, long nbi)
{
  struct computeG d;
  d.C = shifti(C, 1);
  d.bnd = bnd;
  d.nbi = nbi;
  return itos(ground(zbrent((void*)&d, _computeG, gen_2, stoi(bnd), DEFAULTPREC)));
}

static GEN
_psi(void*E, GEN y)
{
  GEN lx = (GEN) E;
  long prec = realprec(lx);
  GEN ly = glog(y, prec);
  GEN u = gdiv(lx, ly);
  return gsub(gdiv(y ,ly), gpow(u, u, prec));
}

static GEN
opt_param(GEN x, long prec)
{
  return zbrent((void*)glog(x,prec), _psi, gen_2, x, prec);
}

static GEN
check_kernel(long nbg, long N, long prmax, GEN C, GEN M, GEN p, GEN m)
{
  pari_sp av = avma;
  long lM = lg(M)-1, nbcol = lM;
  long tbs = maxss(1, expu(nbg/expi(m)));
  for (;;)
  {
    GEN K = FpMs_leftkernel_elt_col(M, nbcol, N, m);
    GEN tab;
    long i, f=0;
    long l = lg(K), lm = lgefint(m);
    GEN idx = diviiexact(subiu(p,1),m), g;
    pari_timer ti;
    if (DEBUGLEVEL) timer_start(&ti);
    for(i=1; i<l; i++)
      if (signe(gel(K,i)))
        break;
    g = Fp_pow(utoi(i), idx, p);
    tab = Fp_pow_init(g, p, tbs, p);
    K = FpC_Fp_mul(K, Fp_inv(gel(K,i), m), m);
    for(i=1; i<l; i++)
    {
      GEN k = gel(K,i);
      GEN j = i<=prmax ? utoi(i): addis(C,tr(i-(prmax+1)));
      if (signe(k)==0 || !equalii(Fp_pow_table(tab, k, p), Fp_pow(j, idx, p)))
        gel(K,i) = cgetineg(lm);
      else
        f++;
    }
    if (DEBUGLEVEL) timer_printf(&ti,"found %ld/%ld logs", f, nbg);
    if(f > (nbg>>1)) return gerepileupto(av, K);
    for(i=1; i<=nbcol; i++)
    {
      long a = 1+random_Fl(lM);
      swap(gel(M,a),gel(M,i));
    }
    if (4*nbcol>5*nbg) nbcol = nbcol*9/10;
  }
}

static GEN
Fp_log_find_ind(GEN a, GEN K, long prmax, GEN C, GEN p, GEN m)
{
  pari_sp av=avma;
  GEN aa = gen_1;
  long AV = 0;
  for(;;)
  {
    GEN A = Fp_log_find_rel(a, prmax, C, p, &aa, &AV);
    GEN F = gel(A,1), E = gel(A,2);
    GEN Ao = gen_0;
    long i, l = lg(F);
    for(i=1; i<l; i++)
    {
      GEN Ki = gel(K,F[i]);
      if (signe(Ki)<0) break;
      Ao = addii(Ao, mulis(Ki, E[i]));
    }
    if (i==l) return Fp_divu(Ao, AV, m);
    aa = gerepileuptoint(av, aa);
  }
}

static GEN
Fp_log_index(GEN a, GEN b, GEN m, GEN p)
{
  pari_sp av = avma, av2;
  long i, j, nbi, nbr = 0, nbrow, nbg;
  GEN C, c, Ci, ci, pi, pr, sz, l, Ao, Bo, K, d, p_1;
  pari_timer ti;
  struct Fp_log_rel r;
  ulong bnds = itou(roundr_safe(opt_param(sqrti(p),DEFAULTPREC)));
  ulong bnd = 4*bnds;
  if (!bnds || cmpii(sqru(bnds),m)>=0) return NULL;

  p_1 = subiu(p,1);
  if (!is_pm1(gcdii(m,diviiexact(p_1,m))))
    m = diviiexact(p_1, Z_ppo(p_1, m));
  pr = primes_upto_zv(bnd);
  nbi = lg(pr)-1;
  C = sqrtremi(p, &c);
  av2 = avma;
  for (i = 1; i <= nbi; ++i)
  {
    ulong lp = pr[i];
    while (lp <= bnd)
    {
      nbr++;
      lp *= pr[i];
    }
  }
  pi = cgetg(nbr+1,t_VECSMALL);
  Ci = cgetg(nbr+1,t_VECSMALL);
  ci = cgetg(nbr+1,t_VECSMALL);
  sz = cgetg(nbr+1,t_VECSMALL);
  for (i = 1, j = 1; i <= nbi; ++i)
  {
    ulong lp = pr[i], sp = expu(2*lp-1);
    while (lp <= bnd)
    {
      pi[j] = lp;
      Ci[j] = umodiu(C, lp);
      ci[j] = umodiu(c, lp);
      sz[j] = sp;
      lp *= pr[i];
      j++;
    }
  }
  r.nbrel = 0;
  r.nbgen = compute_nbgen(C, bnd, nbi);
  r.nbmax = 2*(nbi+r.nbgen);
  r.rel = cgetg(r.nbmax+1,t_VEC);
  r.prmax = pr[nbi];
  if (DEBUGLEVEL)
  {
    err_printf("bnd=%lu Size FB=%ld extra gen=%ld \n", bnd, nbi, r.nbgen);
    timer_start(&ti);
  }
  nbg = Fp_log_sieve(&r, C, c, Ci, ci, pi, sz);
  nbrow = r.prmax + nbg;
  if (DEBUGLEVEL)
  {
    err_printf("\n");
    timer_printf(&ti," %ld relations, %ld generators", r.nbrel, nbi+nbg);
  }
  setlg(r.rel,r.nbrel+1);
  r.rel = gerepilecopy(av2, r.rel);
  K = check_kernel(nbi+nbrow-r.prmax, nbrow, r.prmax, C, r.rel, p, m);
  if (DEBUGLEVEL) timer_start(&ti);
  Ao = Fp_log_find_ind(a, K, r.prmax, C, p, m);
  if (DEBUGLEVEL) timer_printf(&ti," log element");
  Bo = Fp_log_find_ind(b, K, r.prmax, C, p, m);
  if (DEBUGLEVEL) timer_printf(&ti," log generator");
  d = gcdii(Ao,Bo);
  l = Fp_div(diviiexact(Ao, d) ,diviiexact(Bo, d), m);
  if (!equalii(a,Fp_pow(b,l,p))) pari_err_BUG("Fp_log_index");
  return gerepileuptoint(av, l);
}

static int
Fp_log_use_index(long e, long p)
{
  return (e >= 27 && 20*(p+6)<=e*e);
}

/* Trivial cases a = 1, -1. Return x s.t. g^x = a or [] if no such x exist */
static GEN
Fp_easylog(void *E, GEN a, GEN g, GEN ord)
{
  pari_sp av = avma;
  GEN p = (GEN)E;
  /* assume a reduced mod p, p not necessarily prime */
  if (equali1(a)) return gen_0;
  /* p > 2 */
  if (equalii(subiu(p,1), a))  /* -1 */
  {
    pari_sp av2;
    GEN t;
    ord = get_arith_Z(ord);
    if (mpodd(ord)) { set_avma(av); return cgetg(1, t_VEC); } /* no solution */
    t = shifti(ord,-1); /* only possible solution */
    av2 = avma;
    if (!equalii(Fp_pow(g, t, p), a)) { set_avma(av); return cgetg(1, t_VEC); }
    set_avma(av2); return gerepileuptoint(av, t);
  }
  if (typ(ord)==t_INT && BPSW_psp(p) && Fp_log_use_index(expi(ord),expi(p)))
    return Fp_log_index(a, g, ord, p);
  return gc_NULL(av); /* not easy */
}

GEN
Fp_log(GEN a, GEN g, GEN ord, GEN p)
{
  GEN v = get_arith_ZZM(ord);
  GEN F = gmael(v,2,1);
  long lF = lg(F)-1, lmax;
  if (lF == 0) return equali1(a)? gen_0: cgetg(1, t_VEC);
  lmax = expi(gel(F,lF));
  if (BPSW_psp(p) && Fp_log_use_index(lmax,expi(p)))
    v = mkvec2(gel(v,1),ZM_famat_limit(gel(v,2),int2n(27)));
  return gen_PH_log(a,g,v,(void*)p,&Fp_star);
}

/* assume !(p & HIGHMASK) */
static ulong
Fl_log_naive(ulong a, ulong g, ulong ord, ulong p)
{
  ulong i, h=1;
  for (i = 0; i < ord; i++, h = (h * g) % p)
    if (a==h) return i;
  return ~0UL;
}

static ulong
Fl_log_naive_pre(ulong a, ulong g, ulong ord, ulong p, ulong pi)
{
  ulong i, h=1;
  for (i = 0; i < ord; i++, h = Fl_mul_pre(h, g, p, pi))
    if (a==h) return i;
  return ~0UL;
}

static ulong
Fl_log_Fp(ulong a, ulong g, ulong ord, ulong p)
{
  pari_sp av = avma;
  GEN r = Fp_log(utoi(a),utoi(g),utoi(ord),utoi(p));
  return gc_ulong(av, typ(r)==t_INT ? itou(r): ~0UL);
}

/* allow pi = 0 */
ulong
Fl_log_pre(ulong a, ulong g, ulong ord, ulong p, ulong pi)
{
  if (!pi) return Fl_log(a, g, ord, p);
  if (ord <= 200) return Fl_log_naive_pre(a, g, ord, p, pi);
  return Fl_log_Fp(a, g, ord, p);
}

ulong
Fl_log(ulong a, ulong g, ulong ord, ulong p)
{
  if (ord <= 200)
    return (p&HIGHMASK)? Fl_log_naive_pre(a, g, ord, p, get_Fl_red(p))
                       : Fl_log_naive(a, g, ord, p);
  return Fl_log_Fp(a, g, ord, p);
}

/* find x such that h = g^x mod N > 1, N = prod_{i <= l} P[i]^E[i], P[i] prime.
 * PHI[l] = eulerphi(N / P[l]^E[l]).   Destroys P/E */
static GEN
znlog_rec(GEN h, GEN g, GEN N, GEN P, GEN E, GEN PHI)
{
  long l = lg(P) - 1, e = E[l];
  GEN p = gel(P, l), phi = gel(PHI,l), pe = e == 1? p: powiu(p, e);
  GEN a,b, hp,gp, hpe,gpe, ogpe; /* = order(g mod p^e) | p^(e-1)(p-1) */

  if (l == 1) {
    hpe = h;
    gpe = g;
  } else {
    hpe = modii(h, pe);
    gpe = modii(g, pe);
  }
  if (e == 1) {
    hp = hpe;
    gp = gpe;
  } else {
    hp = remii(hpe, p);
    gp = remii(gpe, p);
  }
  if (hp == gen_0 || gp == gen_0) return NULL;
  if (absequaliu(p, 2))
  {
    GEN n = int2n(e);
    ogpe = Zp_order(gpe, gen_2, e, n);
    a = Fp_log(hpe, gpe, ogpe, n);
    if (typ(a) != t_INT) return NULL;
  }
  else
  { /* Avoid black box groups: (Z/p^2)^* / (Z/p)^* ~ (Z/pZ, +), where DL
       is trivial */
    /* [order(gp), factor(order(gp))] */
    GEN v = Fp_factored_order(gp, subiu(p,1), p);
    GEN ogp = gel(v,1);
    if (!equali1(Fp_pow(hp, ogp, p))) return NULL;
    a = Fp_log(hp, gp, v, p);
    if (typ(a) != t_INT) return NULL;
    if (e == 1) ogpe = ogp;
    else
    { /* find a s.t. g^a = h (mod p^e), p odd prime, e > 0, (h,p) = 1 */
      /* use p-adic log: O(log p + e) mul*/
      long vpogpe, vpohpe;

      hpe = Fp_mul(hpe, Fp_pow(gpe, negi(a), pe), pe);
      gpe = Fp_pow(gpe, ogp, pe);
      /* g,h = 1 mod p; compute b s.t. h = g^b */

      /* v_p(order g mod pe) */
      vpogpe = equali1(gpe)? 0: e - Z_pval(subiu(gpe,1), p);
      /* v_p(order h mod pe) */
      vpohpe = equali1(hpe)? 0: e - Z_pval(subiu(hpe,1), p);
      if (vpohpe > vpogpe) return NULL;

      ogpe = mulii(ogp, powiu(p, vpogpe)); /* order g mod p^e */
      if (is_pm1(gpe)) return is_pm1(hpe)? a: NULL;
      b = gdiv(Qp_log(cvtop(hpe, p, e)), Qp_log(cvtop(gpe, p, e)));
      a = addii(a, mulii(ogp, padic_to_Q(b)));
    }
  }
  /* gp^a = hp => x = a mod ogpe => generalized Pohlig-Hellman strategy */
  if (l == 1) return a;

  N = diviiexact(N, pe); /* make N coprime to p */
  h = Fp_mul(h, Fp_pow(g, modii(negi(a), phi), N), N);
  g = Fp_pow(g, modii(ogpe, phi), N);
  setlg(P, l); /* remove last element */
  setlg(E, l);
  b = znlog_rec(h, g, N, P, E, PHI);
  if (!b) return NULL;
  return addmulii(a, b, ogpe);
}

static GEN
get_PHI(GEN P, GEN E)
{
  long i, l = lg(P);
  GEN PHI = cgetg(l, t_VEC);
  gel(PHI,1) = gen_1;
  for (i=1; i<l-1; i++)
  {
    GEN t, p = gel(P,i);
    long e = E[i];
    t = mulii(powiu(p, e-1), subiu(p,1));
    if (i > 1) t = mulii(t, gel(PHI,i));
    gel(PHI,i+1) = t;
  }
  return PHI;
}

GEN
znlog(GEN h, GEN g, GEN o)
{
  pari_sp av = avma;
  GEN N, fa, P, E, x;
  switch (typ(g))
  {
    case t_PADIC:
    {
      GEN p = gel(g,2);
      long v = valp(g);
      if (v < 0) pari_err_DIM("znlog");
      if (v > 0) {
        long k = gvaluation(h, p);
        if (k % v) return cgetg(1,t_VEC);
        k /= v;
        if (!gequal(h, gpowgs(g,k))) { set_avma(av); return cgetg(1,t_VEC); }
        return gc_stoi(av, k);
      }
      N = gel(g,3);
      g = Rg_to_Fp(g, N);
      break;
    }
    case t_INTMOD:
      N = gel(g,1);
      g = gel(g,2); break;
    default: pari_err_TYPE("znlog", g);
      return NULL; /* LCOV_EXCL_LINE */
  }
  if (equali1(N)) { set_avma(av); return gen_0; }
  h = Rg_to_Fp(h, N);
  if (o) return gerepileupto(av, Fp_log(h, g, o, N));
  fa = Z_factor(N);
  P = gel(fa,1);
  E = vec_to_vecsmall(gel(fa,2));
  x = znlog_rec(h, g, N, P, E, get_PHI(P,E));
  if (!x) { set_avma(av); return cgetg(1,t_VEC); }
  return gerepileuptoint(av, x);
}

GEN
Fp_sqrtn(GEN a, GEN n, GEN p, GEN *zeta)
{
  if (lgefint(p)==3)
  {
    long nn = itos_or_0(n);
    if (nn)
    {
      ulong pp = p[2];
      ulong uz;
      ulong r = Fl_sqrtn(umodiu(a,pp),nn,pp, zeta ? &uz:NULL);
      if (r==ULONG_MAX) return NULL;
      if (zeta) *zeta = utoi(uz);
      return utoi(r);
    }
  }
  a = modii(a,p);
  if (!signe(a))
  {
    if (zeta) *zeta = gen_1;
    if (signe(n) < 0) pari_err_INV("Fp_sqrtn", mkintmod(gen_0,p));
    return gen_0;
  }
  if (absequaliu(n,2))
  {
    if (zeta) *zeta = subiu(p,1);
    return signe(n) > 0 ? Fp_sqrt(a,p): Fp_sqrt(Fp_inv(a, p),p);
  }
  return gen_Shanks_sqrtn(a,n,subiu(p,1),zeta,(void*)p,&Fp_star);
}

/*********************************************************************/
/**                              FACTORIAL                          **/
/*********************************************************************/
GEN
mulu_interval_step(ulong a, ulong b, ulong step)
{
  pari_sp av = avma;
  ulong k, l, N, n;
  long lx;
  GEN x;

  if (!a) return gen_0;
  if (step == 1) return mulu_interval(a, b);
  n = 1 + (b-a) / step;
  b -= (b-a) % step;
  if (n < 61)
  {
    if (n == 1) return utoipos(a);
    x = muluu(a,a+step); if (n == 2) return x;
    for (k=a+2*step; k<=b; k+=step) x = mului(k,x);
    return gerepileuptoint(av, x);
  }
  /* step | b-a */
  lx = 1; x = cgetg(2 + n/2, t_VEC);
  N = b + a;
  for (k = a;; k += step)
  {
    l = N - k; if (l <= k) break;
    gel(x,lx++) = muluu(k,l);
  }
  if (l == k) gel(x,lx++) = utoipos(k);
  setlg(x, lx);
  return gerepileuptoint(av, ZV_prod(x));
}
/* return a * (a+1) * ... * b. Assume a <= b  [ note: factoring out powers of 2
 * first is slower ... ] */
GEN
mulu_interval(ulong a, ulong b)
{
  pari_sp av = avma;
  ulong k, l, N, n;
  long lx;
  GEN x;

  if (!a) return gen_0;
  n = b - a + 1;
  if (n < 61)
  {
    if (n == 1) return utoipos(a);
    x = muluu(a,a+1); if (n == 2) return x;
    for (k=a+2; k<b; k++) x = mului(k,x);
    /* avoid k <= b: broken if b = ULONG_MAX */
    return gerepileuptoint(av, mului(b,x));
  }
  lx = 1; x = cgetg(2 + n/2, t_VEC);
  N = b + a;
  for (k = a;; k++)
  {
    l = N - k; if (l <= k) break;
    gel(x,lx++) = muluu(k,l);
  }
  if (l == k) gel(x,lx++) = utoipos(k);
  setlg(x, lx);
  return gerepileuptoint(av, ZV_prod(x));
}
GEN
muls_interval(long a, long b)
{
  pari_sp av = avma;
  long lx, k, l, N, n = b - a + 1;
  GEN x;

  if (a <= 0 && b >= 0) return gen_0;
  if (n < 61)
  {
    x = stoi(a);
    for (k=a+1; k<=b; k++) x = mulsi(k,x);
    return gerepileuptoint(av, x);
  }
  lx = 1; x = cgetg(2 + n/2, t_VEC);
  N = b + a;
  for (k = a;; k++)
  {
    l = N - k; if (l <= k) break;
    gel(x,lx++) = mulss(k,l);
  }
  if (l == k) gel(x,lx++) = stoi(k);
  setlg(x, lx);
  return gerepileuptoint(av, ZV_prod(x));
}

GEN
mpprimorial(long n)
{
  pari_sp av = avma;
  if (n <= 12) switch(n)
  {
    case 0: case 1: return gen_1;
    case 2: return gen_2;
    case 3: case 4: return utoipos(6);
    case 5: case 6: return utoipos(30);
    case 7: case 8: case 9: case 10: return utoipos(210);
    case 11: case 12: return utoipos(2310);
    default: pari_err_DOMAIN("primorial", "argument","<",gen_0,stoi(n));
  }
  return gerepileuptoint(av, zv_prod_Z(primes_upto_zv(n)));
}

GEN
mpfact(long n)
{
  pari_sp av = avma;
  GEN a, v;
  long k;
  if (n <= 12) switch(n)
  {
    case 0: case 1: return gen_1;
    case 2: return gen_2;
    case 3: return utoipos(6);
    case 4: return utoipos(24);
    case 5: return utoipos(120);
    case 6: return utoipos(720);
    case 7: return utoipos(5040);
    case 8: return utoipos(40320);
    case 9: return utoipos(362880);
    case 10:return utoipos(3628800);
    case 11:return utoipos(39916800);
    case 12:return utoipos(479001600);
    default: pari_err_DOMAIN("factorial", "argument","<",gen_0,stoi(n));
  }
  v = cgetg(expu(n) + 2, t_VEC);
  for (k = 1;; k++)
  {
    long m = n >> (k-1), l;
    if (m <= 2) break;
    l = (1 + (n >> k)) | 1;
    /* product of odd numbers in ]n / 2^k, n / 2^(k-1)] */
    a = mulu_interval_step(l, m, 2);
    gel(v,k) = k == 1? a: powiu(a, k);
  }
  a = gel(v,--k); while (--k) a = mulii(a, gel(v,k));
  a = shifti(a, factorial_lval(n, 2));
  return gerepileuptoint(av, a);
}

ulong
factorial_Fl(long n, ulong p)
{
  long k;
  ulong v;
  if (p <= (ulong)n) return 0;
  v = Fl_powu(2, factorial_lval(n, 2), p);
  for (k = 1;; k++)
  {
    long m = n >> (k-1), l, i;
    ulong a = 1;
    if (m <= 2) break;
    l = (1 + (n >> k)) | 1;
    /* product of odd numbers in ]n / 2^k, 2 / 2^(k-1)] */
    for (i=l; i<=m; i+=2)
      a = Fl_mul(a, i, p);
    v = Fl_mul(v, k == 1? a: Fl_powu(a, k, p), p);
  }
  return v;
}

GEN
factorial_Fp(long n, GEN p)
{
  pari_sp av = avma;
  long k;
  GEN v = Fp_powu(gen_2, factorial_lval(n, 2), p);
  for (k = 1;; k++)
  {
    long m = n >> (k-1), l, i;
    GEN a = gen_1;
    if (m <= 2) break;
    l = (1 + (n >> k)) | 1;
    /* product of odd numbers in ]n / 2^k, 2 / 2^(k-1)] */
    for (i=l; i<=m; i+=2)
      a = Fp_mulu(a, i, p);
    v = Fp_mul(v, k == 1? a: Fp_powu(a, k, p), p);
    v = gerepileuptoint(av, v);
  }
  return v;
}

/*******************************************************************/
/**                      LUCAS & FIBONACCI                        **/
/*******************************************************************/
static void
lucas(ulong n, GEN *a, GEN *b)
{
  GEN z, t, zt;
  if (!n) { *a = gen_2; *b = gen_1; return; }
  lucas(n >> 1, &z, &t); zt = mulii(z, t);
  switch(n & 3) {
    case  0: *a = subiu(sqri(z),2); *b = subiu(zt,1); break;
    case  1: *a = subiu(zt,1);      *b = addiu(sqri(t),2); break;
    case  2: *a = addiu(sqri(z),2); *b = addiu(zt,1); break;
    case  3: *a = addiu(zt,1);      *b = subiu(sqri(t),2);
  }
}

GEN
fibo(long n)
{
  pari_sp av = avma;
  GEN a, b;
  if (!n) return gen_0;
  lucas((ulong)(labs(n)-1), &a, &b);
  a = diviuexact(addii(shifti(a,1),b), 5);
  if (n < 0 && !odd(n)) setsigne(a, -1);
  return gerepileuptoint(av, a);
}

/*******************************************************************/
/*                      CONTINUED FRACTIONS                        */
/*******************************************************************/
static GEN
icopy_lg(GEN x, long l)
{
  long lx = lgefint(x);
  GEN y;

  if (lx >= l) return icopy(x);
  y = cgeti(l); affii(x, y); return y;
}

/* continued fraction of a/b. If y != NULL, stop when partial quotients
 * differ from y */
static GEN
Qsfcont(GEN a, GEN b, GEN y, ulong k)
{
  GEN  z, c;
  ulong i, l, ly = lgefint(b);

  /* times 1 / log2( (1+sqrt(5)) / 2 )  */
  l = (ulong)(3 + bit_accuracy_mul(ly, 1.44042009041256));
  if (k > 0 && k+1 > 0 && l > k+1) l = k+1; /* beware overflow */
  if (l > LGBITS) l = LGBITS;

  z = cgetg(l,t_VEC);
  l--;
  if (y) {
    pari_sp av = avma;
    if (l >= (ulong)lg(y)) l = lg(y)-1;
    for (i = 1; i <= l; i++)
    {
      GEN q = gel(y,i);
      gel(z,i) = q;
      c = b; if (!gequal1(q)) c = mulii(q, b);
      c = subii(a, c);
      if (signe(c) < 0)
      { /* partial quotient too large */
        c = addii(c, b);
        if (signe(c) >= 0) i++; /* by 1 */
        break;
      }
      if (cmpii(c, b) >= 0)
      { /* partial quotient too small */
        c = subii(c, b);
        if (cmpii(c, b) < 0) {
          /* by 1. If next quotient is 1 in y, add 1 */
          if (i < l && equali1(gel(y,i+1))) gel(z,i) = addiu(q,1);
          i++;
        }
        break;
      }
      if ((i & 0xff) == 0) gerepileall(av, 2, &b, &c);
      a = b; b = c;
    }
  } else {
    a = icopy_lg(a, ly);
    b = icopy(b);
    for (i = 1; i <= l; i++)
    {
      gel(z,i) = truedvmdii(a,b,&c);
      if (c == gen_0) { i++; break; }
      affii(c, a); cgiv(c); c = a;
      a = b; b = c;
    }
  }
  i--;
  if (i > 1 && gequal1(gel(z,i)))
  {
    cgiv(gel(z,i)); --i;
    gel(z,i) = addui(1, gel(z,i)); /* unclean: leave old z[i] on stack */
  }
  setlg(z,i+1); return z;
}

static GEN
sersfcont(GEN a, GEN b, long k)
{
  long i, l = typ(a) == t_POL? lg(a): 3;
  GEN y, c;
  if (lg(b) > l) l = lg(b);
  if (k > 0 && l > k+1) l = k+1;
  y = cgetg(l,t_VEC);
  for (i=1; i<l; i++)
  {
    gel(y,i) = poldivrem(a,b,&c);
    if (gequal0(c)) { i++; break; }
    a = b; b = c;
  }
  setlg(y, i); return y;
}

GEN
gboundcf(GEN x, long k)
{
  pari_sp av;
  long tx = typ(x), e;
  GEN y, a, b, c;

  if (k < 0) pari_err_DOMAIN("gboundcf","nmax","<",gen_0,stoi(k));
  if (is_scalar_t(tx))
  {
    if (gequal0(x)) return mkvec(gen_0);
    switch(tx)
    {
      case t_INT: return mkveccopy(x);
      case t_REAL:
        av = avma;
        c = mantissa_real(x,&e);
        if (e < 0) pari_err_PREC("gboundcf");
        y = int2n(e);
        a = Qsfcont(c,y, NULL, k);
        b = addsi(signe(x), c);
        return gerepilecopy(av, Qsfcont(b,y, a, k));

      case t_FRAC:
        av = avma;
        return gerepileupto(av, Qsfcont(gel(x,1),gel(x,2), NULL, k));
    }
    pari_err_TYPE("gboundcf",x);
  }

  switch(tx)
  {
    case t_POL: return mkveccopy(x);
    case t_SER:
      av = avma;
      return gerepileupto(av, gboundcf(ser2rfrac_i(x), k));
    case t_RFRAC:
      av = avma;
      return gerepilecopy(av, sersfcont(gel(x,1), gel(x,2), k));
  }
  pari_err_TYPE("gboundcf",x);
  return NULL; /* LCOV_EXCL_LINE */
}

static GEN
sfcont2(GEN b, GEN x, long k)
{
  pari_sp av = avma;
  long lb = lg(b), tx = typ(x), i;
  GEN y,p1;

  if (k)
  {
    if (k >= lb) pari_err_DIM("contfrac [too few denominators]");
    lb = k+1;
  }
  y = cgetg(lb,t_VEC);
  if (lb==1) return y;
  if (is_scalar_t(tx))
  {
    if (!is_intreal_t(tx) && tx != t_FRAC) pari_err_TYPE("sfcont2",x);
  }
  else if (tx == t_SER) x = ser2rfrac_i(x);

  if (!gequal1(gel(b,1))) x = gmul(gel(b,1),x);
  for (i = 1;;)
  {
    if (tx == t_REAL)
    {
      long e = expo(x);
      if (e > 0 && nbits2prec(e+1) > realprec(x)) break;
      gel(y,i) = floorr(x);
      p1 = subri(x, gel(y,i));
    }
    else
    {
      gel(y,i) = gfloor(x);
      p1 = gsub(x, gel(y,i));
    }
    if (++i >= lb) break;
    if (gequal0(p1)) break;
    x = gdiv(gel(b,i),p1);
  }
  setlg(y,i);
  return gerepilecopy(av,y);
}

GEN
gcf(GEN x) { return gboundcf(x,0); }
GEN
gcf2(GEN b, GEN x) { return contfrac0(x,b,0); }
GEN
contfrac0(GEN x, GEN b, long nmax)
{
  long tb;

  if (!b) return gboundcf(x,nmax);
  tb = typ(b);
  if (tb == t_INT) return gboundcf(x,itos(b));
  if (! is_vec_t(tb)) pari_err_TYPE("contfrac0",b);
  if (nmax < 0) pari_err_DOMAIN("contfrac","nmax","<",gen_0,stoi(nmax));
  return sfcont2(b,x,nmax);
}

GEN
contfracpnqn(GEN x, long n)
{
  pari_sp av = avma;
  long i, lx = lg(x);
  GEN M,A,B, p0,p1, q0,q1;

  if (lx == 1)
  {
    if (! is_matvec_t(typ(x))) pari_err_TYPE("pnqn",x);
    if (n >= 0) return cgetg(1,t_MAT);
    return matid(2);
  }
  switch(typ(x))
  {
    case t_VEC: case t_COL: A = x; B = NULL; break;
    case t_MAT:
      switch(lgcols(x))
      {
        case 2: A = row(x,1); B = NULL; break;
        case 3: A = row(x,2); B = row(x,1); break;
        default: pari_err_DIM("pnqn [ nbrows != 1,2 ]");
                 return NULL; /*LCOV_EXCL_LINE*/
      }
      break;
    default: pari_err_TYPE("pnqn",x);
      return NULL; /*LCOV_EXCL_LINE*/
  }
  p1 = gel(A,1);
  q1 = B? gel(B,1): gen_1; /* p[0], q[0] */
  if (n >= 0)
  {
    lx = minss(lx, n+2);
    if (lx == 2) return gerepilecopy(av, mkmat(mkcol2(p1,q1)));
  }
  else if (lx == 2)
    return gerepilecopy(av, mkmat2(mkcol2(p1,q1), mkcol2(gen_1,gen_0)));
  /* lx >= 3 */
  p0 = gen_1;
  q0 = gen_0; /* p[-1], q[-1] */
  M = cgetg(lx, t_MAT);
  gel(M,1) = mkcol2(p1,q1);
  for (i=2; i<lx; i++)
  {
    GEN a = gel(A,i), p2,q2;
    if (B) {
      GEN b = gel(B,i);
      p0 = gmul(b,p0);
      q0 = gmul(b,q0);
    }
    p2 = gadd(gmul(a,p1),p0); p0=p1; p1=p2;
    q2 = gadd(gmul(a,q1),q0); q0=q1; q1=q2;
    gel(M,i) = mkcol2(p1,q1);
  }
  if (n < 0) M = mkmat2(gel(M,lx-1), gel(M,lx-2));
  return gerepilecopy(av, M);
}
GEN
pnqn(GEN x) { return contfracpnqn(x,-1); }
/* x = [a0, ..., an] from gboundcf, n >= 0;
 * return [[p0, ..., pn], [q0,...,qn]] */
GEN
ZV_allpnqn(GEN x)
{
  long i, lx = lg(x);
  GEN p0, p1, q0, q1, p2, q2, P,Q, v = cgetg(3,t_VEC);

  gel(v,1) = P = cgetg(lx, t_VEC);
  gel(v,2) = Q = cgetg(lx, t_VEC);
  p0 = gen_1; q0 = gen_0;
  gel(P, 1) = p1 = gel(x,1); gel(Q, 1) = q1 = gen_1;
  for (i=2; i<lx; i++)
  {
    GEN a = gel(x,i);
    gel(P, i) = p2 = addmulii(p0, a, p1); p0 = p1; p1 = p2;
    gel(Q, i) = q2 = addmulii(q0, a, q1); q0 = q1; q1 = q2;
  }
  return v;
}

/* write Mod(x,N) as a/b, gcd(a,b) = 1, b <= B (no condition if B = NULL) */
static GEN
mod_to_frac(GEN x, GEN N, GEN B)
{
  GEN a, b, A;
  if (B) A = divii(shifti(N, -1), B);
  else
  {
    A = sqrti(shifti(N, -1));
    B = A;
  }
  if (!Fp_ratlift(x, N, A,B,&a,&b) || !equali1( gcdii(a,b) )) return NULL;
  return equali1(b)? a: mkfrac(a,b);
}

static GEN
mod_to_rfrac(GEN x, GEN N, long B)
{
  GEN a, b;
  long A, d = degpol(N);
  if (B >= 0) A = d-1 - B;
  else
  {
    B = d >> 1;
    A = odd(d)? B : B-1;
  }
  if (varn(N) != varn(x)) x = scalarpol(x, varn(N));
  if (!RgXQ_ratlift(x, N, A, B, &a,&b) || degpol(RgX_gcd(a,b)) > 0) return NULL;
  return gdiv(a,b);
}

/* k > 0 t_INT, x a t_FRAC, returns the convergent a/b
 * of the continued fraction of x with b <= k maximal */
static GEN
bestappr_frac(GEN x, GEN k)
{
  pari_sp av;
  GEN p0, p1, p, q0, q1, q, a, y;

  if (cmpii(gel(x,2),k) <= 0) return gcopy(x);
  av = avma; y = x;
  p1 = gen_1; p0 = truedvmdii(gel(x,1), gel(x,2), &a); /* = floor(x) */
  q1 = gen_0; q0 = gen_1;
  x = mkfrac(a, gel(x,2)); /* = frac(x); now 0<= x < 1 */
  for(;;)
  {
    x = ginv(x); /* > 1 */
    a = typ(x)==t_INT? x: divii(gel(x,1), gel(x,2));
    if (cmpii(a,k) > 0)
    { /* next partial quotient will overflow limits */
      GEN n, d;
      a = divii(subii(k, q1), q0);
      p = addii(mulii(a,p0), p1); p1=p0; p0=p;
      q = addii(mulii(a,q0), q1); q1=q0; q0=q;
      /* compare |y-p0/q0|, |y-p1/q1| */
      n = gel(y,1);
      d = gel(y,2);
      if (abscmpii(mulii(q1, subii(mulii(q0,n), mulii(d,p0))),
                   mulii(q0, subii(mulii(q1,n), mulii(d,p1)))) < 0)
                   { p1 = p0; q1 = q0; }
      break;
    }
    p = addii(mulii(a,p0), p1); p1=p0; p0=p;
    q = addii(mulii(a,q0), q1); q1=q0; q0=q;

    if (cmpii(q0,k) > 0) break;
    x = gsub(x,a); /* 0 <= x < 1 */
    if (typ(x) == t_INT) { p1 = p0; q1 = q0; break; } /* x = 0 */

  }
  return gerepileupto(av, gdiv(p1,q1));
}
/* k > 0 t_INT, x != 0 a t_REAL, returns the convergent a/b
 * of the continued fraction of x with b <= k maximal */
static GEN
bestappr_real(GEN x, GEN k)
{
  pari_sp av = avma;
  GEN kr, p0, p1, p, q0, q1, q, a, y = x;

  p1 = gen_1; a = p0 = floorr(x);
  q1 = gen_0; q0 = gen_1;
  x = subri(x,a); /* 0 <= x < 1 */
  if (!signe(x)) { cgiv(x); return a; }
  kr = itor(k, realprec(x));
  for(;;)
  {
    long d;
    x = invr(x); /* > 1 */
    if (cmprr(x,kr) > 0)
    { /* next partial quotient will overflow limits */
      a = divii(subii(k, q1), q0);
      p = addii(mulii(a,p0), p1); p1=p0; p0=p;
      q = addii(mulii(a,q0), q1); q1=q0; q0=q;
      /* compare |y-p0/q0|, |y-p1/q1| */
      if (abscmprr(mulir(q1, subri(mulir(q0,y), p0)),
                   mulir(q0, subri(mulir(q1,y), p1))) < 0)
                   { p1 = p0; q1 = q0; }
      break;
    }
    d = nbits2prec(expo(x) + 1);
    if (d > realprec(x)) { p1 = p0; q1 = q0; break; } /* original x was ~ 0 */

    a = truncr(x); /* truncr(x) will NOT raise e_PREC */
    p = addii(mulii(a,p0), p1); p1=p0; p0=p;
    q = addii(mulii(a,q0), q1); q1=q0; q0=q;

    if (cmpii(q0,k) > 0) break;
    x = subri(x,a); /* 0 <= x < 1 */
    if (!signe(x)) { p1 = p0; q1 = q0; break; }
  }
  if (signe(q1) < 0) { togglesign_safe(&p1); togglesign_safe(&q1); }
  return gerepilecopy(av, equali1(q1)? p1: mkfrac(p1,q1));
}

/* k t_INT or NULL */
static GEN
bestappr_Q(GEN x, GEN k)
{
  long lx, tx = typ(x), i;
  GEN a, y;

  switch(tx)
  {
    case t_INT: return icopy(x);
    case t_FRAC: return k? bestappr_frac(x, k): gcopy(x);
    case t_REAL:
      if (!signe(x)) return gen_0;
      /* i <= e iff nbits2lg(e+1) > lg(x) iff floorr(x) fails */
      i = bit_prec(x); if (i <= expo(x)) return NULL;
      return bestappr_real(x, k? k: int2n(i));

    case t_INTMOD: {
      pari_sp av = avma;
      a = mod_to_frac(gel(x,2), gel(x,1), k); if (!a) return NULL;
      return gerepilecopy(av, a);
    }
    case t_PADIC: {
      pari_sp av = avma;
      long v = valp(x);
      a = mod_to_frac(gel(x,4), gel(x,3), k); if (!a) return NULL;
      if (v) a = gmul(a, powis(gel(x,2), v));
      return gerepilecopy(av, a);
    }

    case t_COMPLEX: {
      pari_sp av = avma;
      y = cgetg(3, t_COMPLEX);
      gel(y,2) = bestappr(gel(x,2), k);
      gel(y,1) = bestappr(gel(x,1), k);
      if (gequal0(gel(y,2))) return gerepileupto(av, gel(y,1));
      return y;
    }
    case t_SER:
      if (ser_isexactzero(x)) return gcopy(x);
      /* fall through */
    case t_POLMOD: case t_POL: case t_RFRAC:
    case t_VEC: case t_COL: case t_MAT:
      y = cgetg_copy(x, &lx);
      if (lontyp[tx] == 1) i = 1; else { y[1] = x[1]; i = 2; }
      for (; i<lx; i++)
      {
        a = bestappr_Q(gel(x,i),k); if (!a) return NULL;
        gel(y,i) = a;
      }
      if (tx == t_POL) return normalizepol(y);
      if (tx == t_SER) return normalizeser(y);
      return y;
  }
  pari_err_TYPE("bestappr_Q",x);
  return NULL; /* LCOV_EXCL_LINE */
}

static GEN
bestappr_ser(GEN x, long B)
{
  long dN, v = valser(x), lx = lg(x);
  GEN t;
  x = normalizepol(ser2pol_i(x, lx));
  dN = lx-2;
  if (v > 0)
  {
    x = RgX_shift_shallow(x, v);
    dN += v;
  }
  else if (v < 0)
  {
    if (B >= 0) B = maxss(B+v, 0);
  }
  t = mod_to_rfrac(x, pol_xn(dN, varn(x)), B);
  if (!t) return NULL;
  if (v < 0)
  {
    GEN a, b;
    long vx;
    if (typ(t) == t_POL) return RgX_mulXn(t, v);
    /* t_RFRAC */
    vx = varn(x);
    a = gel(t,1);
    b = gel(t,2);
    v -= RgX_valrem(b, &b);
    if (typ(a) == t_POL && varn(a) == vx) v += RgX_valrem(a, &a);
    if (v < 0) b = RgX_shift_shallow(b, -v);
    else if (v > 0) {
      if (typ(a) != t_POL || varn(a) != vx) a = scalarpol_shallow(a, vx);
      a = RgX_shift_shallow(a, v);
    }
    t = mkrfraccopy(a, b);
  }
  return t;
}
static GEN
gc_empty(pari_sp av) { set_avma(av); return cgetg(1, t_VEC); }
static GEN
_gc_upto(pari_sp av, GEN x) { return x? gerepileupto(av, x): NULL; }

static GEN bestappr_RgX(GEN x, long B);
/* B >= 0 or < 0 [omit condition on B].
 * Look for coprime t_POL a,b, deg(b)<=B, such that a/b ~ x */
static GEN
bestappr_RgX(GEN x, long B)
{
  pari_sp av;
  switch(typ(x))
  {
    case t_INT: case t_REAL: case t_INTMOD: case t_FRAC: case t_FFELT:
    case t_COMPLEX: case t_PADIC: case t_QUAD: case t_POL:
      return gcopy(x);
    case t_RFRAC:
      if (B < 0 || degpol(gel(x,2)) <= B) return gcopy(x);
      av = avma; return _gc_upto(av, bestappr_ser(rfrac_to_ser_i(x, 2*B+1), B));
    case t_POLMOD:
      av = avma; return _gc_upto(av, mod_to_rfrac(gel(x,2), gel(x,1), B));
    case t_SER:
      av = avma; return _gc_upto(av, bestappr_ser(x, B));
    case t_VEC: case t_COL: case t_MAT: {
      long i, lx;
      GEN y = cgetg_copy(x, &lx);
      for (i = 1; i < lx; i++)
      {
        GEN t = bestappr_RgX(gel(x,i),B); if (!t) return NULL;
        gel(y,i) = t;
      }
      return y;
    }
  }
  pari_err_TYPE("bestappr_RgX",x);
  return NULL; /* LCOV_EXCL_LINE */
}

/* allow k = NULL: maximal accuracy */
GEN
bestappr(GEN x, GEN k)
{
  pari_sp av = avma;
  if (k) { /* replace by floor(k) */
    switch(typ(k))
    {
      case t_INT:
        break;
      case t_REAL: case t_FRAC:
        k = floor_safe(k); /* left on stack for efficiency */
        if (!signe(k)) k = gen_1;
        break;
      default:
        pari_err_TYPE("bestappr [bound type]", k);
        break;
    }
  }
  x = bestappr_Q(x, k);
  return x? x: gc_empty(av);
}
GEN
bestapprPade(GEN x, long B)
{
  pari_sp av = avma;
  GEN t = bestappr_RgX(x, B);
  return t? t: gc_empty(av);
}

static GEN
serPade(GEN S, long p, long q)
{
  pari_sp av = avma;
  long va, v, t = typ(S);
  if (t!=t_SER && t!=t_POL && t!=t_RFRAC) pari_err_TYPE("bestapprPade", S);
  va = gvar(S); v = gvaluation(S, pol_x(va));
  if (p < 0) pari_err_DOMAIN("bestapprPade", "p", "<", gen_0, stoi(p));
  if (q < 0) pari_err_DOMAIN("bestapprPade", "q", "<", gen_0, stoi(q));
  if (v == LONG_MAX) return gc_empty(av);
  S = gadd(S, zeroser(va, p + q + 1 + v));
  return gerepileupto(av, bestapprPade(S, q));
}

GEN
bestapprPade0(GEN x, long p, long q)
{
  return (p >= 0 && q >= 0)? serPade(x, p, q)
                           : bestapprPade(x, p >= 0? p: q);
}

/* Convergence types of continued fractions. Taken directly from
   KB-HC book. */

/* Utility functions */

static int
isreal(GEN z)
{
  long tz = typ(z);
  return tz == t_INT || tz == t_FRAC || tz == t_REAL;
}

static GEN
mysqrt(GEN x, long prec)
{
  GEN a;
  long r;
  x = simplify(x); r = issquareall(x, &a);
  if (r) return a;
  if (isreal(x)) return gsqrt(x, prec);
  a = pol_x(1);
  return gmodulo(a, gsub(gsqr(a), x));
}

static GEN
mypolroots(GEN P, long prec)
{
  GEN lpr = gel(factor(P), 1), V = cgetg(1, t_VEC);
  long i, v = gvar(P);
  for (i = 1; i < lg(lpr); i++)
  {
    GEN Q = gel(lpr, i);
    if (poldegree(Q, v) == 1)
      V = gconcat(V, gneg(gdiv(polcoef(Q, 0, v), polcoef(Q, 1, v))));
    else V = gconcat(V, realroots(Q, NULL, prec));
  }
  return V;
}

static GEN
cferr()
{
  /*  pari_err(e_MISC, "cannot conclude, probably diverges"); */
  return gen_0;
}

static double
solvemullog(double a, double b)
{
  if (b <= 0) pari_err(e_MISC, "b <= 0 in solvemullog");
  return b / gtodouble(mplambertW(dbltor(b * exp(-a)), LOWDEFAULTPREC));
}

static GEN
myeval0(GEN f, long prec)
{
  return typ(f) == t_CLOSURE ? closure_callgen0prec(f, prec) : f;
}

static GEN
cc1(GEN f, GEN gn) { return closure_callgen1(f, gn); }

static GEN
mycc1(GEN a, GEN gn)
{
  return typ(a) == t_CLOSURE ? cc1(a, gn) : gel(a, itos(gn) + 1);
}

static GEN
myeval(GEN f, long n)
{
  if (typ(f) == t_CLOSURE) return cc1(f, stoi(n));
  else return gsubst(f, gvar(f), stoi(n));
}

static GEN
myevalgen(GEN f, GEN gn)
{
  if (typ(f) == t_CLOSURE) return cc1(f, gn);
  else return gsubst(f, gvar(f), gn);
}

static GEN
myevalp(GEN f, long n, long prec)
{ GEN R = myeval(f, n); return prec ? gprec_w(R, prec) : R; }

static GEN
myevalp2(GEN f, long fl, long n, long prec)
{
  GEN R;
  if (!fl) return myevalp(f, n, prec);
  R = myevalp(f, n >> 1, prec);
  return n & 1L ? gel(R, 2) : gel(R, 1);
}

/* Continued fractions are given as a single object ab, with ab = [a, b]. */
/* For now, assume both a and b give scalars, or both 2-component vectors,
   and a, b closures. F = 0 or 1 determines if we want a or b. */
static GEN
cc2(GEN a, GEN gN, long fl)
{
  if (fl) return cc1(a, gN);
  gN = gmul2n(gN, 1);
  return mkvec2(cc1(a, gN), cc1(a, gaddgs(gN, 1)));
}

static GEN
mycc2(GEN a, GEN gn, long fl)
{
  return typ(a) == t_CLOSURE ? cc2(a, gn, fl) : gel(a, itos(gn) + 1);
}

GEN
cfabdoub(GEN N, GEN ab, GEN gfl, GEN F)
{
  GEN A, Nm = gsubgs(N, 1), Np = gaddgs(N, 1);
  GEN a = gel(ab, 1), b = gel(ab, 2);
  long f = gequal0(F), fl = itos(gfl), fla = fl & 1L, flb = fl & 2L;
  if (gequal0(N))
    return f ? gel(cc2(a, N, fla), 1) : gmul(gel(cc2(a, Np, fla), 1), gel(cc2(b, N, flb), 1));
  if (f)
  {
    A = gadd(gmul(gel(cc2(a, N, fla), 1), gel(cc2(a, Nm,fla), 2)), gel(cc2(b, Nm, flb), 2));
    if (typ(N) != t_INT || gcmpgs(N, 2) >= 0)
      A = gadd(A, gdiv(gmul(gel(cc2(a, N, fla), 1), gel(cc2(b, Nm, flb), 1)), gel(cc2(a, Nm, fla), 1)));
    return A;
  }
  return gneg(gdiv(gmul(gmul(gel(cc2(a, Np, fla), 1), gel(cc2(b, N, flb), 1)), gel(cc2(b, Nm, flb), 2)), gel(cc2(a, N, fla), 1)));
}

GEN
cfabdoub2(GEN N, GEN ab, GEN F)
{
  GEN A, N2 = gmul2n(N, 1), N2m1 = gsubgs(N2, 1), N2m2 = gsubgs(N2, 2);
  GEN N22 = gaddgs(N2, 2), a = gel(ab, 1), b = gel(ab, 2);
  long f = gequal0(F);
  if (gequal0(N))
    return f ? cc1(a, N) : gmul(cc1(a, N22), cc1(b, N2));
  if (f)
  {
    A = gadd(gmul(cc1(a, N2), cc1(a, N2m1)), cc1(b, N2m1));
    if (typ(N) != t_INT || gcmpgs(N, 2) >= 0)
      A = gadd(A, gdiv(gmul(cc1(a, N2), cc1(b, N2m2)), cc1(a, N2m2)));
    return A;
  }
  return gneg(gdiv(gmul(gmul(cc1(a, N22), cc1(b, N2)), cc1(b, N2m1)), cc1(a, N2)));
}

GEN
cfabdoub3(GEN N, GEN ab, GEN F)
{
  GEN N2 = gmul2n(N, 1), N2m1 = gsubgs(N2, 1);
  GEN N2p1 = gaddgs(N2, 1), N2p3 = gaddgs(N2, 3);
  GEN a = gel(ab, 1), b = gel(ab, 2);
  long f = gequal0(F);
  if (gequal0(N))
    return f ? gdiv(gadd(cc1(b, N2), gmul(cc1(a, N2), cc1(a, N2p1))), cc1(a, N2p1)) : gneg(gdiv(gmul(gmul(cc1(b, N2), cc1(b, N2p1)), cc1(a, N2p3)), cc1(a, N2p1)));
  if (gequal1(N))
    return f ? gadd(gmul(cc1(a, N2m1), gadd(cc1(b, N2), gmul(cc1(a, N2), cc1(a, N2p1)))), gmul(cc1(b, N2m1), cc1(a, N2p1))) : gneg(gdiv(gmul(gmul(gmul(cc1(b, N2), cc1(b, N2p1)), cc1(a, N2m1)), cc1(a, N2p3)), cc1(a, N2p1)));
  return f ? gadd(gadd(cc1(b, N2), gmul(cc1(a, N2), cc1(a, N2p1))), gdiv(gmul(cc1(b, N2m1), cc1(a, N2p1)), cc1(a, N2m1))) : gneg(gdiv(gmul(gmul(cc1(b, N2), cc1(b, N2p1)), cc1(a, N2p3)), cc1(a, N2p1)));
}

static void
cfcheck(GEN ab)
{
  if (typ(ab) != t_VEC || lg(ab) != 3 || typ(gel(ab, 1)) != t_CLOSURE || typ(gel(ab, 2)) != t_CLOSURE)
    pari_err_TYPE("cf type error", ab);
  return;
}

static void
cfcheckweak(GEN ab)
{
  if (typ(ab) != t_VEC || lg(ab) != 3) pari_err_TYPE("cf type error", ab);
  return;
}

/* a already known to be closure */
static int
closisdouble(GEN a)
{
  pari_sp ltop = avma;
  int fl = typ(myeval(a, 0)) == t_VEC;
  avma = ltop; return fl;
}

static int
cfisdouble(GEN ab)
{
  GEN a = gel(ab, 1), b = gel(ab, 2);
  if (typ(a) != t_CLOSURE || typ(b) != t_CLOSURE) return 0;
  return closisdouble(a) + 2 * closisdouble(b);
}

GEN
cfdoubletosingle(GEN ab)
{
  pari_sp ltop = avma;
  long fl;
  cfcheck(ab);
  fl = cfisdouble(ab); if (!fl) return ab;
  return gerepilecopy(ltop, mkvec2(strtoclosure("cfabdoub", 3, ab, stoi(fl), gen_0), strtoclosure("cfabdoub", 3, ab, stoi(fl), gen_1)));
}

GEN
cfcontract(GEN ab, long odd)
{
  pari_sp ltop = avma;
  cfcheck(ab);
  if (cfisdouble(ab))
  {
    if (odd) pari_err(e_MISC, "cfcontract odd for non-scalar valued");
    return cfdoubletosingle(ab);
  }
  return odd ? gerepilecopy(ltop, mkvec2(strtoclosure("cfabdoub3", 2, ab, gen_0), strtoclosure("cfabdoub3", 2, ab, gen_1))) : gerepilecopy(ltop, mkvec2(strtoclosure("cfabdoub2", 2, ab, gen_0), strtoclosure("cfabdoub2", 2, ab, gen_1)));
}

static long mygsigne2(GEN x);

GEN
cfhalf(GEN FEDP, long withc, long prec)
{
  pari_sp ltop = avma;
  GEN F = gel(FEDP, 1), E = gel(FEDP, 2), D = gel(FEDP, 3), P = gel(FEDP, 4);
  GEN sE = gen_0;
  long s = mygsigne2(E);
  E = gmul2n(gmulsg(s, E), -itos(F));
  sE = mysqrt(E, prec);
  if (withc) return gerepilecopy(ltop, mkvec5(gmul2n(F, -1), sE, gmul2n(D, -1), gadd(P, gmul2n(F, -2)), gdiv(gpow(Pi2n(1, prec), gmul2n(F, -2), prec), gpow(gen_2, P, prec))));
  else return gerepilecopy(ltop, mkvec4(gmul2n(F, -1), sE, gmul2n(D, -1), gadd(P, gmul2n(F, -2))));
}

GEN
clostodoubi(GEN gN, GEN a)
{
  GEN N2 = gmul2n(gN, 1);
  return mkvec2(closure_callgen1(a, N2), closure_callgen1(a, gaddgs(N2, 1)));
}

/* a known to be a closure */
static GEN
clostodouble(GEN a)
{
  if (closisdouble(a)) return a;
  return strtoclosure("clostodoubi", 1, a);
}

GEN
cftodouble(GEN ab)
{
  pari_sp ltop = avma;
  GEN a, b;
  cfcheck(ab); a = gel(ab, 1); b = gel(ab, 2);
  return gerepilecopy(ltop, mkvec2(clostodouble(a), clostodouble(b)));
}

/* Type */
static GEN
cftype_i(GEN f, long N)
{
  GEN a0, P, V, X = pol_x(0);
  long al, v, d, i;
  if (typ(f) == t_CLOSURE) { v = fetch_user_var("n"); f = simplify(cc1(f, pol_x(v))); }
  else v = gvar(f);
  f = gsubst(gsubst(f, 0, pol_x(32767)), v, pol_x(0));
  al = poldegree(f, 0); d = maxss(al, 2); if (N) d = maxss(d, N);
  V = cgetg(d + 3, t_VEC); gel(V, 1) = stoi(al);
  P = gmul(gsubst(gdiv(f, gpowgs(X, al)), 0, ginv(X)), gaddsg(1, zeroser(0, d + 1)));
  a0 = polcoef(P, 0, 0); gel(V, 2) = a0;
  for (i = 1; i <= d; i++) gel(V, i + 2) = gdiv(polcoef(P, i, 0), a0);
  return gsubst(V, 32767, X);
}

GEN
cftypeshort(GEN f, long N)
{
  pari_sp ltop = avma;
  return gerepilecopy(ltop, cftype_i(f, N));
}

static long
mygsigne(GEN z)
{
  if (gequal0(z)) return 0;
  return isreal(z) ? gsigne(z) : 1;
}

static GEN
cftype_work(GEN ab, long prec)
{
  GEN a0, a1, a2, b0, b1, b2, c0, R, D, D2, D3, s3, t0, VA, VB;
  GEN a = gel(ab, 1), b = gel(ab, 2);
  long al, be, r1, sD;
  VA = cftype_i(a, 0); VB = cftype_i(b, 0);
  al = itos(gel(VA, 1)); a0 = gel(VA, 2); a1 = gel(VA, 3); a2 = gel(VA, 4);
  be = itos(gel(VB, 1)); b0 = gel(VB, 2); b1 = gel(VB, 3); b2 = gel(VB, 4);
  r1 = 2*al - be;
  if ((isreal(b0) && gsigne(b0) <= 0) && r1 <= -1) return cferr();
  if (isreal(a0) && gsigne(a0) < 0) a0 = gneg(a0);
  t0 = gdiv(gsqr(a0), b0);
  if (r1)
  {
    if (r1 > 1)
      R = mkvec3(mkvec4(stoi(al), a0, gen_0, a1), mkvec4(stoi(r1), gneg(t0), gen_0, gaddsg(al, gsub(gmul2n(a1, 1), b1))), gen_1);
    else if (r1 == 1)
      R = mkvec3(mkvec4(stoi(al), a0, gen_0, gadd(a1, ginv(t0))), mkvec4(gen_1, gneg(t0), gen_0, gadd(gmul2n(ginv(t0), 1), gaddsg(al, gsub(gmul2n(a1, 1), b1)))), gen_2);
    else if (r1 == -1)
      R = mkvec3(mkvec4(sstoQ(be, 2), mysqrt(b0, prec), t0, gsub(gmul2n(b1, -1), sstoQ(be, 4))), mkvec4(gen_0, gen_m1, gmul2n(t0, 2), gen_0), stoi(3));
    else if (r1 == -2)
    {
      GEN s0 = gdiv(a0, mysqrt(b0, prec));
      R = mkvec3(mkvec4(sstoQ(be, 2), gdiv(a0, s0), gen_0, gsub(gmul2n(gadd(b1, s0), -1), sstoQ(be, 4))), mkvec4(gen_0, gen_m1, gen_0, s0), stoi(4));
    }
    else
      R = mkvec3(mkvec4(sstoQ(-r1, 2), mysqrt(ginv(t0), prec), gen_0, gsub(gmul2n(b1, -1), gadd(a1, sstoQ(be, 4)))), mkvec4(gen_0, gen_1, gen_0, sstoQ(-(r1 + 2), 2)), stoi(5));
    return R;
  }
  /* Here r1 = 0, in other words be = 2*al */
  D = gadd(gsqr(a0), gmul2n(b0, 2)); sD = mygsigne(D);
  if (sD < 0) return cferr();
  if (sD > 0)
  {
    GEN s = mysqrt(D, prec);
    c0 = gmul2n(gadd(a0, s), -1);
    R = mkvec3(mkvec4(stoi(al), c0, gen_0, gadd(a1, gmul(gsub(gmul2n(b1, -1), gadd(a1, sstoQ(al, 2))), gsubsg(1, gdiv(a0, s))))), mkvec4(gen_0, gneg(gdiv(gsqr(c0), b0)), gen_0, gdiv(gmul(gaddgs(gsub(gmul2n(a1, 1), b1), al), a0), s)), stoi(6));
    return R;
  }
  /* Here be = 2*al and a0^2 + 4*b0 = 0 */
  D2 = gaddgs(gsub(gmul2n(a1, 1), b1), al); sD = mygsigne(D2);
  if (sD < 0) return cferr();
  if (sD > 0)
  {
    R = mkvec3(mkvec4(stoi(al), gmul2n(a0, -1), gmul2n(D2, 2), gadd(sstoQ(1, 4), gmul2n(gsubgs(b1, al), -1))), mkvec4(gen_0, gen_1, gmul2n(D2, 4), gen_0), stoi(7));
    return R;
  }
  /* Here be = 2*al and a0^2 + 4*b0 = 0, and 2*a1 - b1 + al = 0 */
  D3 = gsub(gsqr(gaddgs(b1, al - 1)), gaddsg(be * (al - 1), gmul2n(gsub(b2, gmul2n(a2, 1)), 2))); sD = mygsigne(D3);
  if (sD <= 0) return cferr();
  s3 = mysqrt(D3, prec);
  R = mkvec3(mkvec4(stoi(al), gmul2n(a0, -1), gen_0, gadd(a1, gmul2n(gaddsg(1, s3), -1))), mkvec4(gen_0, gen_1, gen_0, s3), stoi(8));
  return R;
}

static GEN
cleanmod(GEN T)
{
  GEN A = gel(T, 1), B = gel(T, 2), V, tmp;
  long i;
  V = cgetg(4, t_VEC); gel(V, 3) = gel(T, 3);
  for (i = 1; i <= 4; i++)
  {
    tmp = lift(gel(A, i));
    if (poldegree(tmp, 1) <= 0)
      gel(A, i) = typ(tmp) == t_POL ? polcoef(tmp, 0, 1) : tmp;
    tmp = lift(gel(B, i));
    if (poldegree(tmp, 1) <= 0)
      gel(B, i) = typ(tmp) == t_POL ? polcoef(tmp, 0, 1) : tmp;
  }
  gel(V, 1) = A; gel(V, 2) = B; return V;
}

static GEN
cfquadtoclos(GEN V12)
{
  GEN V1 = gel(V12, 1), V2 = gel(V12, 2), a, b, gE = gen_1;
  if (lg(V1) > 1 && typ(gel(V1, 1)) == t_VEC) /* iff e != 1 */
  { gE = gmael(V1, 1, 1); V1 = vecslice(V1, 2, lg(V1) - 1); }
  a = strtoclosure("cfquad", 2, V1, V2);
  b = strtoclosure("triv", 1, gE);
  return mkvec2(a, b);
}

static GEN
isfromquad(GEN ab)
{
  GEN a = gel(ab, 1), b = gel(ab, 2), V12, e;
  long ta = typ(a), tb = typ(b);
  if (ta == t_VEC && tb == t_VEC)
  { ab = cfquadtoclos(ab); a = gel(ab, 1); b = gel(ab, 2); }
  if (typ(a) != t_CLOSURE || typ(b) != t_CLOSURE) return NULL;
  if (!gequal(compo(a, 5), strtoGENstr("cfquad")) || !gequal(compo(b, 5), strtoGENstr("triv"))) return NULL;
  V12 = compo(a, 6); e = gel(compo(b, 6), 1);
  return mkvec2(V12, e);
}

static GEN cftypequad(GEN V12, long e, long prec);

#if 0
/* ab=[a,b] closures giving 2-component vectors */
static GEN
cfgetsigns(GEN ab)
{
  GEN a = gel(ab, 1), b = gel(ab, 2);
#endif

GEN
cftype(GEN ab, long prec)
{
  pari_sp ltop = avma;
  GEN T, R;
  int fldouble;
  cfcheckweak(ab);
  R = isfromquad(ab);
  if (R) return cftypequad(gel(R, 1), itos(gel(R, 2)), prec);
  fldouble = cfisdouble(ab);
  if (fldouble) ab = cfdoubletosingle(ab);
  T = cftype_work(ab, prec);
  if (gequal0(T)) return T;
  if (fldouble)
  {
    GEN F1 = cfhalf(gel(T, 1), 0, prec);
    GEN F2 = cfhalf(gel(T, 2), 0, prec), tmp;
    tmp = gequal1(gel(F2, 1)) ? gen_2: gel(T, 3);
    T = mkvec3(F1, F2, tmp);
  }
  return gerepilecopy(ltop, cleanmod(T));
}

/* Let [F,E,D,P] code an asymptotic expansion of type
 * n!^F * E^n * e^{(D*n)^{1/2}} * n^P.
 * Compute value at n. */

static GEN
cftypeeval(GEN FEDP, long n, long prec)
{
  pari_sp ltop = avma;
  GEN S, f, e, d, p;
  if (typ(FEDP) == t_CLOSURE) FEDP = closure_callgen0prec(FEDP, prec);
  f = gel(FEDP, 1); e = gel(FEDP, 2); d = gel(FEDP, 3); p = gel(FEDP, 4);
  S = gequal0(f) ? gen_1 : gpow(mpfactr(n, prec), f, prec);
  if (!gequal1(e)) S = gmul(S, gpowgs(e, n));
  if (!gequal0(d)) S = gmul(S, gexp(gsqrt(gmulsg(n, d), prec), prec));
  if (!gequal0(p)) S = gmul(S, gpow(stoi(n), p, prec));
  return gerepileupto(ltop, S);
}

static long
newacc(GEN al, long prec)
{
  long d = itos(Q_denom(al));
  double c = 0.;
  if (gequal0(al)) return prec;
  switch (d)
  {
    case 1: c = 1.612; break;
    case 2: c = 2.645; break;
    case 3: c = 4.79; break;
    default: c = 11.61; break;
  }
  return nbits2prec((long)ceil(c * prec2nbits(prec)));
}

/* Let a(0)+b(0)/(a(1)+b(1)/(a(2)+...)) be a continued
 * fraction; compute [[p1,q1], ..., [pn,qn]]. */

static GEN
cfpnqn_i(GEN ab, GEN al, long N, long prec)
{
  GEN V, a, b, r1, M, C1, C2;
  long n, fl = 0, flab, fla, flb, P;
  cfcheckweak(ab); a = gel(ab, 1); b = gel(ab, 2);
  flab = cfisdouble(ab); fla = flab & 1L; flb = flab & 2L;
  if (!N) return cgetg(1, t_VEC);
  if (N < 0) { fl = 1; N = -N; }
  V = cgetg(N + 1, t_VEC);
  if (gequal(al, gen_m1)) { P = 0; r1 = gen_1; }
  else { P = newacc(al, prec); r1 = real_1(P); }
  gel(V, 1) = mkvec2(gadd(gmul(myevalp2(a, fla, 0, P), myevalp2(a, fla, 1, P)), gmul(r1, myevalp2(b, flb, 0, P))), gmul(r1, myevalp2(a, fla, 1, P)));
  if (N > 1)
  {
    gel(V, 2) = gadd(gmul(myevalp2(a, fla, 2, P), gel(V, 1)), gmul(myevalp2(b, flb, 1, P), mkvec2(myevalp2(a, fla, 0, P), gen_1)));
    for (n = 2; n <= N - 1; n++)
      gel(V, n + 1) = gadd(gmul(myevalp2(a, fla, n + 1, P), gel(V, n)), gmul(myevalp2(b, flb, n, P), gel(V, n - 1)));
  }
  if (!fl) return V;
  M = cgetg(3, t_MAT); C1 = cgetg(3, t_COL); C2 = cgetg(3, t_COL);
  gel(M, 1) = C1; gel(M, 2) = C2;
  gel(C1, 1) = gmael(V, N, 1); gel(C1, 2) = gmael(V, N, 2);
  if (N > 1)
  { gel(C2, 1) = gmael(V, N - 1, 1); gel(C2, 2) = gmael(V, N - 1, 2); }
  else { gel(C2, 1) = gen_1; gel(C2, 2) = gen_0; }
  return M;
}

GEN
cfpnqn(GEN ab, GEN gN, long prec)
{
  pari_sp ltop = avma;
  GEN al = gen_m1;
  long tn = typ(gN);
  if (tn == t_REAL)
  {
    al = gequal0(gmael(cftype(ab, prec), 1, 3)) ? gen_1 : ghalf;
    gN = ground(gN);
  }
  else if (tn != t_INT) pari_err_TYPE("cfpnqn", gN);
  return gerepilecopy(ltop, cfpnqn_i(ab, al, itos(gN), prec));
}

static GEN
cfpnqnfloat(GEN ab, long N, long prec)
{ return cfpnqn(ab, gmulsg(N, real_1(prec)), prec); }

GEN
cfvec(GEN gN, GEN ab, GEN al, GEN mulprec)
{
  pari_sp ltop = avma;
  long N = itos(gN), mul = mulprec[1], prec = mulprec[2], n;
  GEN V = cfpnqn_i(ab, al, mul * N, prec), W = cgetg(N + 1, t_VEC);
  for (n = 1; n <= N; n++)
  {
    GEN pq = gel(V, mul * n);
    gel(W, n) = gdiv(gel(pq, 1), gel(pq, 2));
  }
  return gerepilecopy(ltop, W);
}

/* Compute limit. */
/* Case 1: 1/n!^F, case 2: 1/n!, case 3: exp(-(Dn)^(1/2)),
   case 4: (-1)^n/n^P, case 5: 0, case 6: 1/E^n,
   case 7: exp(-(Dn)^(1/2)), case 8: 1/n^P. */

static GEN
cfcalc(GEN ab, GEN al, long N, long prec)
{
  GEN pq = gel(cfpnqn_i(ab, al, N, prec), N);
  return gprec_wtrunc(gdiv(gel(pq, 1), gel(pq, 2)), prec);
}

/* Convergence in 1/n!^f */
static GEN
cflim1(GEN ab, long f, GEN E, long prec)
{
  long B = prec2nbits(prec), N;
  double bb = B * M_LN2 / f;
  double aa = 1 - log(gtodouble(gabs(E, prec))) / f;
  N = (long)ceil(solvemullog(aa, bb)) + 1;
  return cfcalc(ab, gen_1, N, prec);
}

/* Convergence in exp(-(Dn)^(1/2)) */
static GEN
cflim3(GEN ab, GEN D, long prec)
{
  long B = prec2nbits(prec), N;
  double u = B * M_LN2;
  double v = 0.5 * fabs(gtodouble(gadd(greal(D), gabs(D, prec))));
  N = (long)ceil(u * u / v) + 1;
  return cfcalc(ab, ghalf, N, prec);
}

/* Convergence in 1/E^n */
static GEN
cflim6(GEN ab, GEN E, long prec)
{
  long B = prec2nbits(prec), N;
  double u = B * M_LN2;
  N = (long)ceil(u / log(gtodouble(gabs(E, prec)))) + 1;
  return cfcalc(ab, gen_1, N, prec);
}

/* Convergence in 1/n^P */
static GEN
cflim4(GEN ab, GEN P, long mul, long prec)
{
  GEN VU, al;
  if (!mul) mul = 10;
  P = greal(P);
  al = ginv(Q_denom(P));
  VU = strtoclosure("cfvec", 3, ab, al, mkvecsmall2(mul, prec));
  return limitnum0(VU, al, prec);
}

static GEN
cfgettail(GEN ab, GEN R, long N)
{
  GEN V = concat(mkvec2(mkvec2(gen_1, gen_0), mkvec2(myeval(gel(ab, 1), 0), gen_1)), cfpnqn_i(ab, gen_m1, N - 1, 0));
  GEN bnm1 = myeval(gel(ab, 2), N - 1);
  GEN num = gsub(gmul(bnm1, gmael(V, N, 1)), gmul(gmul(bnm1, gmael(V, N, 2)), R));
  GEN den = gsub(gmul(gmael(V, N + 1, 2), R), gmael(V, N + 1, 1));
  return gdiv(num, den);
}

static GEN cflimitquad(GEN V12, long e, long prec);

GEN
cflimit(GEN ab, long tail, long mul, long prec)
{
  pari_sp ltop = avma;
  GEN T, FEDP, R;
  long t;
  cfcheckweak(ab);
  R = isfromquad(ab);
  if (R) R = cflimitquad(gel(R, 1), itos(gel(R, 2)), prec);
  else
  {
    if (cfisdouble(ab)) ab = cfdoubletosingle(ab);
    T = cftype(ab, prec);
    if (gequal0(T)) { avma = ltop; return T; }
    FEDP = gel(T, 2); t = itos(gel(T, 3));
    switch (t)
    {
      case 1: R = cflim1(ab, itos(gel(FEDP, 1)), gel(FEDP, 2), prec); break;
      case 2: R = cflim1(ab, 1, gel(FEDP, 2), prec); break;
      case 6: R = cflim6(ab, gel(FEDP, 2), prec); break;
      case 3: case 7: R = cflim3(ab, gel(FEDP, 3), prec); break;
      case 4: if (odd(mul)) mul++; /* fall through */
      case 8: R = cflim4(ab, gel(FEDP, 4), mul, prec); break;
      default: avma = ltop; return gen_0;
    }
  }
  if (tail) R = cfgettail(ab, R, tail);
  return gerepilecopy(ltop, R);
}

/* f(n) known function such that q(n) is asymptotic to
 * C.[F,E,D,P](n) (syntax as above) for some constant C
 * with asymptotic behavior in integral powers of 1/n^al.
 * Compute C. All parameters MUST be given as closures. */
GEN
cfqnvec(GEN gN, GEN ab, GEN FEDP, GEN mulprec)
{
  long N = itos(gN), mul = mulprec[1], prec = mulprec[2], n;
  GEN V = cfpnqnfloat(ab, mul * N, prec), W = cgetg(N + 1, t_VEC);
  for (n = 1; n <= N; n++)
    gel(W, n) = gdiv(gmael(V, mul * n, 2), cftypeeval(FEDP, mul * n, prec));
  return W;
}

static GEN
cfqnasymp(GEN ab, long mul, long prec)
{
  GEN T, FEDP, VU, R, al = ghalf;
  long precnew;
  int fldouble = cfisdouble(ab);
  if (fldouble) ab = cfdoubletosingle(ab);
  T = cftype(ab, prec); if (gequal0(T)) return T;
  FEDP = gel(T, 1);
  al = gequal0(gel(FEDP, 3)) && typ(gel(FEDP, 4)) == t_INT ? gen_1 : ghalf;
  precnew = newacc(al, prec);
  T = cftype(ab, precnew); FEDP = gel(T, 1);
  if (!mul) mul = gequal0(gel(FEDP, 3)) ? 10 : 30;
  VU = strtoclosure("cfqnvec", 3, ab, FEDP, mkvecsmall2(mul, precnew));
  R = limitnum0(VU, al, prec);
  if (fldouble)
  {
    T = cfhalf(gel(T, 1), 1, precnew);
    gel(T, 5) = gmul(R, gel(T, 5));
  }
  else T = concat(FEDP, R);
  return T;
}

/* Assume known limit S, and f(n) a known function such that
 * S-p(n)/q(n) is asymptotic to C/f(n) = C/[F,E,D,P](n)
 * (syntax as above) for some constant C with asymptotic
 * behavior in integral powers of 1/n^al. Compute C.
 * All parameters MUST be given as closures. */
GEN
cfSmpnqnasympvec(GEN gN, GEN ab, GEN S, GEN FEDP, GEN mulprec)
{
  long N = itos(gN), mul = mulprec[1], prec = mulprec[2], n;
  long B = prec2nbits(prec) + gexpo(cftypeeval(FEDP, mul * N, prec));
  GEN V, W = cgetg(N + 1, t_VEC), s;
  prec = nbits2prec(B);
  V = cfpnqnfloat(ab, mul * N, prec);
  s = typ(S) == t_VEC ? cflimit(ab, 0, mul, prec) : myeval0(S, prec);
  for (n = 1; n <= N; n++)
  {
    GEN pq = gel(V, mul * n);
    gel(W, n) = gmul(cftypeeval(FEDP, mul * n, prec), gsub(s, gdiv(gel(pq, 1), gel(pq, 2))));
  }
  return W;
}

static GEN
cfSmpnqnasymp(GEN ab, GEN S, long mul, long prec)
{
  GEN T, FEDP, VU, R, al = ghalf;
  long precnew;
  int fldouble = cfisdouble(ab);
  if (fldouble) ab = cfdoubletosingle(ab);
  T = cftype(ab, prec); if (gequal0(T)) return T;
  FEDP = gel(T, 2);
  al = gequal0(gel(FEDP, 3)) && typ(gel(FEDP, 4)) == t_INT ? gen_1 : ghalf;
  precnew = newacc(al, prec);
  T = cftype(ab, precnew); FEDP = gel(T, 2);
  if (!mul) mul = gequal0(gel(FEDP, 3)) ? 10 : 30;
  if (!S) S = cgetg(1, t_VEC);
  VU = strtoclosure("cfSmpnqnasympvec", 4, ab, S, FEDP, mkvecsmall2(mul, precnew));
  R = limitnum0(VU, al, prec);
  if (fldouble)
  {
    T = cfhalf(gel(T, 2), 1, precnew);
    gel(T, 5) = gdiv(R, gel(T, 5));
  }
  else T = concat(FEDP, R);
  return T;
}

static GEN cfasympquad(GEN V12, long e, long prec);

/* code = 0: all, code = 1: qn, code = 2: S - pn/qn */
GEN
cfasymp(GEN ab, long code, long mul, long prec)
{
  pari_sp ltop = avma;
  GEN T, S = gen_0;
  GEN FEDPCq = gen_0, FEDPCS = gen_0, R;
  if (code < 0 || code > 2)
    pari_err(e_MISC, "incorrect flag in cfasymp");
  R = isfromquad(ab);
  if (R)
  {
    R = cfasympquad(gel(R, 1), itos(gel(R, 2)), prec);
    if (code == 0) return R;
    S = code == 1 ? gel(R, 2) : gel(R, 3);
    return gerepilecopy(ltop, S);
  }
  T = cftype(ab, prec); if (gequal0(T)) { avma = ltop; return gen_0; }
  if (code == 0 || code == 1) FEDPCq = cfqnasymp(ab, mul, prec);
  if (code == 0 || code == 2) FEDPCS = cfSmpnqnasymp(ab, NULL, mul, prec);
  if (code == 0) S = cflimit(ab, 0, mul, prec);
  switch (code)
  {
    case 1: R = FEDPCq; break;
    case 2: R = FEDPCS; break;
    case 0: R = mkvec4(S, FEDPCq, FEDPCS, gel(T, 3)); break;
  }
  return gerepilecopy(ltop, R);
}

/* CF Acceleleration */

/* Rational interpolation. Export ? */
GEN
ratint(GEN V, long t)
{
  pari_sp ltop = avma;
  GEN A, B, M, a0, X, R, Xm, num, den;
  long d, m;
  d = (lg(V) - 2) >> 1;
  M = cgetg(2 * d + 1, t_MAT);
  for (m = 1; m <= 2 * d; m++)
  {
    GEN C = cgetg(2 * d + 1, t_COL), mj = gen_1;
    long j;
    for (j = 1; j <= d; j++)
    {
      mj = mulsi(m, mj);
      gel(C, j) = gmul(gel(V, m + 1), mj);
      gel(C, d + j) = negi(mj);
    }
    gel(M, m) = C;
  }
  M = gtrans(M);
  B = cgetg(2 * d + 1, t_COL); a0 = gel(V, 1);
  for (m = 1; m <= 2 * d; m++) gel(B, m) = gsub(a0, gel(V, m + 1));
  A = inverseimage(M, B); if (lg(A) == 1) { avma = ltop; return gen_0; }
  if (t < 0) t = 0; X = pol_x(t);
  num = a0; den = gen_1; Xm = gen_1;
  for (m = 1; m <= d; m++)
  {
    Xm = gmul(X, Xm);
    num = gadd(num, gmul(gel(A, d + m), Xm));
    den = gadd(den, gmul(gel(A, m), Xm));
  }
  R = gdiv(num, den);
  R = gsubst(R, t, gsubgs(X, 1)); /* when interpolation starts at 1 */
  return gerepileupto(ltop, R);
}

static GEN
myevaldoub(GEN a, long n, long fl)
{
  GEN tmp = myeval(a, n);
  return fl ? gel(tmp, fl) : tmp;
}

static GEN
myevalgendoub(GEN a, GEN gn, long fl)
{
  GEN tmp = myevalgen(a, gn);
  return fl ? gel(tmp, fl) : tmp;
}

static GEN
clostopol_i(GEN a, long lim1, long lim2, long fl)
{
  GEN V = cgetg(lim2 + 1, t_VEC), R;
  long n;
  for (n = 1; n <= lim2; n++) gel(V, n) = myevaldoub(a, n + lim1, fl);
  R = polint(V, NULL, NULL, NULL);
  if (!gequal(myevaldoub(a, lim1 + lim2 + 1, fl), gsubst(R, 0, stoi(lim2 + 1))))
  {
    R = ratint(V, 0);
    if (!gequal(myevaldoub(a, lim1 + lim2 + 1, fl), gsubst(R, 0, stoi(lim2 + 1))))
      return myevalgendoub(a, pol_x(0), fl);
  }
  return gsubst(R, 0, gsubgs(pol_x(0), lim1));
}

/* Assume a polynomial of degree <= lim2 for n > lim1. */
static GEN
clostopol(GEN a, long lim1, long lim2)
{
  GEN R1, R2;
  if (typ(a) != t_CLOSURE) pari_err_TYPE("cftopol", a);
  if (!lim2) lim2 = 10;
  if (!lim1) lim1 = 4;
  if (!closisdouble(a)) return clostopol_i(a, lim1, lim2, 0);
  R1 = clostopol_i(a, lim1, lim2, 1); R2 = clostopol_i(a, lim1, lim2, 2);
  return mkvec2(R1, R2);
}

GEN
cftopol(GEN ab, long lim1, long lim2)
{
  pari_sp ltop = avma;
  GEN AB;
  long ta = typ(ab), la, i;
  if (ta == t_CLOSURE) return gerepilecopy(ltop, clostopol(ab, lim1, lim2));
  if (ta != t_VEC) pari_err_TYPE("cftopol", ab);
  la = lg(ab); AB = cgetg(la, t_VEC);
  for (i = 1; i < la; i++) gel(AB, i) = clostopol(gel(ab, i), lim1, lim2);
  return gerepilecopy(ltop, AB);
}

GEN
cfabser(GEN gN, GEN f, GEN g, GEN F)
{
  long z = gequal0(F);
  if (gequal0(gN)) return z ? gen_0 : gen_1;
  if (z) return gequal1(gN) ? cc1(f, gN) : gadd(cc1(f, gN), cc1(g, gsubgs(gN, 1)));
  return gneg(gmul(cc1(f, gN), cc1(g, gN)));
}

static GEN
cffromsernum(GEN f, GEN g)
{
  pari_sp ltop = avma;
  return gerepilecopy(ltop, mkvec2(strtoclosure("cfabser", 3, f, g, gen_0), strtoclosure("cfabser", 3, f, g, gen_1)));
}

GEN
cfRC(GEN gn, GEN R, GEN RV)
{
  if (typ(gn) == t_INT && gcmpgs(gn, lg(RV) - 1) < 0)
    return gel(RV, itos(gn) + 1);
  else return gsubst(R, gvar(R), gn);
}

GEN
cfDC(GEN gn, GEN ab, GEN RC)
{
  GEN a = gel(ab, 1), b = gel(ab, 2), gn1 = gaddsg(1, gn);
  return gsub(gmul(cc1(RC, gn), gadd(cc1(a, gn1), cc1(RC, gn1))), cc1(b, gn));
}

GEN
cfabn(GEN gn, GEN ab, GEN F, GEN RC, GEN DC)
{
  GEN a = gel(ab, 1), b = gel(ab, 2);
  GEN A = gadd(cc1(a, gn), cc1(RC, gn)), gn1, gn2;
  long f = gequal0(F);
  if (gequal0(gn)) return f ? A : gneg(cc1(DC, gen_0));
  gn1 = gsubgs(gn, 1);
  if (f)
  {
    gn2 = gsubgs(gn, 2);
    return gequal1(gn) ? A : gsub(A, gdiv(gmul(cc1(RC, gn2), cc1(DC, gn1)), cc1(DC, gn2)));
  }
  return gdiv(gmul(cc1(b, gn1), cc1(DC, gn)), cc1(DC, gn1));
}

GEN
cfabn2(GEN gn, GEN ab, GEN F, GEN RC, GEN DC)
{
  GEN a = gel(ab, 1), b = gel(ab, 2), gp1, gn1;
  long f = gequal0(F);
  if (gequal0(gn))
  {
    if (f) return gadd(cc1(a, gn), gdiv(cc1(b, gn), gadd(cc1(a, gen_1), cc1(RC, gen_1))));
    return gdiv(gmul(cc1(b, gn), cc1(DC, gen_1)), gsqr(gadd(cc1(a, gen_1), cc1(RC, gen_1))));
  }
  if (!f) return gdiv(gmul(cc1(b, gn), cc1(DC, gaddgs(gn, 1))), cc1(DC, gn));
  if (gequal1(gn))
    return gdiv(gadd(gmul(gadd(cc1(a, gen_2), cc1(RC, gen_2)), cc1(a, gn)), cc1(b, gn)), gadd(cc1(a, gn), cc1(RC, gn)));
  gp1 = gaddgs(gn, 1); gn1 = gsubgs(gn, 1);
  return gsub(gadd(cc1(a, gp1), cc1(RC, gp1)), gdiv(gmul(cc1(RC, gn1), cc1(DC, gn)), cc1(DC, gn1)));
}

static GEN
endfbloop(GEN ab, GEN RC)
{
  GEN DC = strtoclosure("cfDC", 2, ab, RC);
  if (gequal0(cc1(DC, stoi(3)))) return NULL;
  return mkvec4(strtoclosure("cfabn", 4, ab, gen_0, RC, DC), strtoclosure("cfabn", 4, ab, gen_1, RC, DC), RC, DC);
}

static GEN
endfb2loop(GEN ab, GEN RC)
{
  GEN DC = strtoclosure("cfDC", 2, ab, RC);
  if (gequal0(cc1(DC, stoi(3)))) return NULL;
  return mkvec4(strtoclosure("cfabn2", 4, ab, gen_0, RC, DC), strtoclosure("cfabn2", 4, ab, gen_1, RC, DC), RC, DC);
}

/* Bauer-Muir acceleration for case 4 */
static GEN
cfb4(GEN ab, GEN TA, GEN TB, GEN RV, long flag, long prec)
{
  GEN a0 = gel(TA, 2), b0 = gel(TB, 2);
  GEN ab0 = gdiv(a0, mysqrt(b0, prec));
  GEN A, B, R, RC, Z, VR, X = pol_x(0), Xn, RES;
  GEN X1 = gdiv(X, gaddsg(1, X));
  long al = itos(gel(TA, 1)), m, vn, si = gsigne(a0);
  if (si < 0) ab0 = gneg(ab0);
  A = gtoser(gconcat(gen_1, vecslice(TA, 3, lg(TA) - 1)), 0, prec);
  B = gtoser(gconcat(gen_1, vecslice(TB, 3, lg(TB) - 1)), 0, prec);
  VR = cgetg(al + 2, t_VEC); R = gadd(gen_1, zeroser(0, al + 2));
  for (m = 1; m <= al + 1; m++)
  {
    gel(VR, m) = geval(Str(mkvec2(strtoGENstr("r"), stoi(m))));
    R = gadd(R, gmul(gel(VR, m), gpowgs(X, m)));
  }
  Z = gsub(gmul(R, gadd(gmul(gmul(ab0, X), gsubst(A, 0, X1)), gmul(gaddsg(1, X), gsubst(R, 0, X1)))), gdiv(B, gpowgs(gaddsg(1, X), al)));
  R = gen_1; vn = fetch_user_var("n"); Xn = pol_x(vn);
  for (m = 1; m <= al + 1; m++)
  {
    long vm = gvar(gel(VR, m));
    GEN z = gsubst(polcoef(Z, m, 0), vm, X), c = polcoef(z, 1, 0);
    if (gequal0(c)) break;
    c = gneg(gdiv(polcoef(z, 0, 0), c));
    Z = gsubst(Z, vm, c); R = gadd(R, gdiv(c, gpowgs(Xn, m)));
  }
  R = gmul(gmul(R, mysqrt(b0, prec)), gpowgs(Xn, al + 1));
  if (si < 0) R = gneg(R);
  RC = strtoclosure("cfRC", 2, R, RV);
  RES = flag & 1L ? endfbloop(ab, RC) : endfb2loop(ab, RC);
  if (!RES) pari_err(e_MISC, "no acceleration found in case 4");
  return RES;
}

/* Bauer-Muir acceleration for case 8 */
static GEN
cfb8(GEN ab, GEN TA, GEN TB, GEN RV, long flag, long prec)
{
  GEN a0 = gel(TA, 2), A, B, R, RC, Z, z, RES;
  GEN LR, RR, VR, X = pol_x(0), Xn, P, X1 = gdiv(X, gaddsg(1, X));
  long al = itos(gel(TA, 1)), m, vn, llR, j, ct, jk;
  P = gmael(cftype(ab, prec), 2, 4);
  A = gtoser(gconcat(gen_1, gconcat(vecslice(TA, 3, lg(TA) - 1), mkvec2(gen_0, gen_0))), 0, prec);
  B = gtoser(gconcat(gen_1, vecslice(TB, 3, lg(TB) - 1)), 0, prec);
  VR = cgetg(al + 3, t_VEC); R = gadd(gen_1, zeroser(0, al + 3));
  for (m = 1; m <= al + 2; m++)
  {
    gel(VR, m) = geval(Str(mkvec2(strtoGENstr("r"), stoi(m))));
    R = gadd(R, gmul(gel(VR, m), gpowgs(X, m)));
  }
  Z = gadd(gmul(R, gsubst(gsub(R, gmul2n(A, 1)), 0, X1)), gdiv(B, gpowgs(gaddsg(1, X), al)));
  if (!gequal0(polcoef(Z, 0, 0))) pari_err(e_MISC, "bug 80");
  if (!gequal0(polcoef(Z, 1, 0))) pari_err(e_MISC, "bug 81");
  vn = fetch_user_var("n"); Xn = pol_x(vn);
  z = gsubst(polcoef(Z, 2, 0), gvar(gel(VR, 1)), X);
  if (poldegree(z, 0) != 2) pari_err(e_MISC, "bug 82");
  LR = mypolroots(z, prec); llR = lg(LR); ct = 0; jk = 0;
  RR = cgetg(llR, t_VEC);
  for (j = 1; j < llR; j++)
  {
    GEN tmp = gel(LR, j), Z0 = gsubst(Z, gvar(gel(VR, 1)), tmp);
    R = gaddsg(1, gdiv(tmp, Xn));
    for (m = 2; m <= al; m++)
    {
      long vm = gvar(gel(VR, m));
      GEN z = gsubst(polcoef(Z0, m + 1, 0), vm, X), c = polcoef(z, 1, 0);
      if (gequal0(c)) break;
      c = gneg(gdiv(polcoef(z, 0, 0), c));
      Z0 = gsubst(Z0, vm, c); R = gadd(R, gdiv(c, gpowgs(Xn, m)));
    }
    R = gmul(gmul(R, gneg(gmul2n(a0, -1))), gpowgs(Xn, al));
    RC = strtoclosure("cfRC", 2, R, RV);
    RES = flag & 1L ? endfbloop(ab, RC) : endfb2loop(ab, RC);
    if (!RES) gel(RR, j) = gen_0;
    else
    {
      GEN an = gel(RES, 1), bn = gel(RES, 2), T;
      T = cftype(mkvec2(an, bn), prec);
      if (gequal0(T)) gel(RR, j) = gen_0;
      else
      {
        GEN tmp = simplify(gsub(gmael(T, 2, 4), P));
        if (isreal(tmp) && gsigne(tmp) <= 0) gel(RR, j) = gen_0;
        else { ct++; jk = j; gel(RR, j) = RES; }
      }
    }
  }
  if (!ct) pari_err(e_MISC, "no Bauer acceleration found in case 8 ?");
  if (ct > 1) pari_err(e_MISC, "two Bauer accelerations found in case 8 ?");
  return gel(RR, jk);
}

GEN
cfbauer(GEN ab, GEN RC, long flag, long prec)
{
  pari_sp ltop = avma;
  GEN T, RES;
  long num, trc;
  cfcheckweak(ab);
  if (!RC) RC = zerovec(2);
  trc = typ(RC);
  if (trc == t_VEC)
  {
    T = cftype(ab, prec); num = itos(gel(T, 3));
    if (num != 4 && num != 8)
      RES = mkvec4(gel(ab, 1), gel(ab, 2), gen_0, gen_0);
    else
    {
      GEN TA = cftypeshort(gel(ab, 1), 0), TB = cftypeshort(gel(ab, 2), 0);
      RES = num == 4 ? cfb4(ab, TA, TB, RC, flag, prec) : cfb8(ab, TA, TB, RC, flag, prec);
    }
  }
  else
  {
    if (trc != t_CLOSURE) pari_err_TYPE("cfbauer", RC);
    RES = endfbloop(ab, RC);
  }
  if (flag & 2L)
  {
    GEN tmp = cfsimplify(mkvec2(gel(RES, 1), gel(RES, 2)), 0);
    gel(RES, 1) = gel(tmp, 1); gel(RES, 2) = gel(tmp, 2);
  }
  if (!(flag & 4L)) RES = gcopy(mkvec2(gel(RES, 1), gel(RES, 2)));
  return gerepilecopy(ltop, RES);
}

static int
isterm(GEN bn)
{
  GEN V = strsplit(concat(strtoGENstr(""), bn), NULL);
  GEN pl = strtoGENstr("+"), mi = strtoGENstr("-");
  long i;
  for (i = 1; i < lg(V); i++)
    if (gequal(gel(V, i), pl) || gequal(gel(V, i), mi)) return 1;
  return 0;
}

static long
mygsigne2(GEN x)
{
  long tn = typ(x);
  if (tn == t_INT || tn == t_FRAC || tn == t_REAL) return gsigne(x);
  if (tn == t_POL) return mygsigne2(pollead(x, -1));
  if (tn == t_RFRAC) return mygsigne2(pollead(numer(x), -1));
  if (tn == t_POLMOD) return mygsigne2(gel(x, 2));
  return 1;
}

static GEN
tocharstep(GEN an, GEN bn, GEN R, long flsl)
{
  GEN pl = strtoGENstr("+"), mi = strtoGENstr("-");
  GEN sl = strtoGENstr("/"), op = strtoGENstr("("), cp = strtoGENstr(")");
  long s = mygsigne2(bn);
  if (s == -1) bn = gneg(bn);
  R = gconcat(R, an);
  if (flsl)
  {
    R = gconcat(R, s == 1 ? pl : mi);
    if (isterm(bn))
    { R = gconcat(R, op); R = gconcat(R, bn); R = gconcat(R, cp); }
    else R = gconcat(R, bn);
    R = gconcat(R, sl);
  }
  return R;
}

GEN
cftochar(GEN ab, long N)
{
  pari_sp ltop = avma;
  GEN R = strtoGENstr(""), op = strtoGENstr("("), cp = strtoGENstr(")");
  GEN sp = strtoGENstr(" "), X, a, b, V, an, bk;
  long n, i, ta, tb, er = 0, la, lb, fl, Nkeep;
  cfcheckweak(ab); a = gel(ab, 1); b = gel(ab, 2);
  ta = typ(a); tb = typ(b); la = lg(a); lb = lg(b);
  if (ta == t_VEC && tb == t_VEC)
    return gerepileupto(ltop, cftochar(cfquadtoclos(ab), N));
  if (tb != t_VEC && tb != t_CLOSURE)
  {
    if (ta != t_VEC) er = 1;
    else
    {
      b = vecslice(a, 2, la - 1); a = concat(gen_0, vecslice(a, 1, la - 2));
      N = la - 2;
    }
  }
  else
  {
    if (ta != t_CLOSURE)
    {
      if (ta != t_VECSMALL || tb != t_VEC) er = 1;
      else
      {
        if (la == 3)
        {
          GEN tmp = cgetg(lb, t_VECSMALL);
          tmp[1] = a[1]; for (i = 2; i < lb; i++) tmp[i] = a[2];
          a = tmp;
        }
        else if (la != lb) er = 1;
        X = pol_x(0); bk = cgetg(lb, t_VEC);
        for (i = 1; i < lb; i++)
          gel(bk, i) = gmul(gel(b, i), gpowgs(X, a[i]));
        b = bk; a = const_vec(lb - 1, gen_1); gel(a, 1) = gen_0;
      }
    }
    else if (tb != t_CLOSURE) er = 1;
  }
  if (er) pari_err_TYPE("cftochar", ab);
  if (!N) N = 6;
  Nkeep = N; fl = cfisdouble(ab); if (fl) N = (N + 1) >> 1;
  for (n = 0; n < N; n++)
  {
    GEN gn = stoi(n), an, bn;
    if (!fl)
    { an = mycc1(a, gn); bn = mycc1(b, gn); R = tocharstep(an, bn, R, 1); }
    else
    {
      long flsl = 0;
      an = mycc2(a, gn, fl & 1L); bn = mycc2(b, gn, fl & 2L);
      R = tocharstep(gel(an, 1), gel(bn, 1), R, 1); R = gconcat(R, op);
      if (n < N - 1 || !(Nkeep & 1L)) flsl = 1;
      R = tocharstep(gel(an, 2), gel(bn, 2), R, flsl);
    }
    if (n < N - 1 || !fl || !(Nkeep & 1L)) R = gconcat(R, op);
  }
  if (!fl || !(Nkeep & 1L))
  {
    an = fl ? mycc2(a, stoi(N), fl & 1L) : mycc1(a, stoi(N));
    R = gconcat(R, fl ? gel(an, 1) : an);
  }
  for (n = 1; n <= Nkeep; n++) R = gconcat(R, cp);
  R = strsplit(R, NULL);
  V = strtoGENstr("");
  for (i = 1; i < lg(R); i++)
  {
    GEN c = gel(R, i);
    if (!gequal(c, sp)) V = gconcat(V, c);
  }
  return gerepilecopy(ltop, V);
}

static GEN
cffromserformalfull(GEN f)
{
  GEN X, Gm1, G0, Vp, Va;
  long v, Nk, k, N, vf;
  if (typ(f) != t_SER) pari_err_TYPE("cffromser", f);
  vf = gvar(f); X = pol_x(vf); v = valp(f); f = gdiv(f, gpowgs(X, v));
  G0 = gtovec(f); N = lg(G0) - 1;
  Vp = cgetg(N + 2, t_VECSMALL); Va = cgetg(N + 2, t_VEC);
  Vp[1] = v; gel(Va, 1) = polcoef(f, 0, vf);
  G0 = gdiv(G0, gel(Va, 1));
  Gm1 = zerovec(N); gel(Gm1, 1) = gen_1;
  Nk = N; k = 1;
  while(1)
  {
    long fl = 0, n;
    k++;
    for (n = 1; n <= Nk; n++)
    {
      GEN al = gsub(gel(G0, n), gel(Gm1, n));
      if (!gequal0(al))
      {
        GEN G1;
        long pk = n - 1, m;
        Vp[k] = pk; gel(Va, k) = gneg(al); Nk -= pk; /* why gneg ? */
        G1 = cgetg(Nk + 1, t_VEC);
        for (m = 1; m <= Nk; m++)
          gel(G1, m) = gdiv(gsub(gel(G0, m + pk), gel(Gm1, m + pk)), al);
        Gm1 = G0; G0 = G1; fl = 1; break;
      }
    }
    if (!fl && Nk > 0) gel(Va, k) = gen_0;
    if (!fl || Nk <= 0)
      return mkvec2(vecslice(Vp, 1, k - 1), vecslice(Va, 1, k - 1));
  }
}

static GEN
mygtoser(GEN S, long precdl)
{
  long ts = typ(S), v;
  if (ts == t_SER) return S;
  v = (ts == t_RFRAC || ts == t_POL) ? gvar(S) : 0;
  return gtoser(S, v, precdl + 1);
}

/* Quodif algorithm: compute vector c such that
   S = c[1] / (1 + c[2]z / (1 + c[3]z / (1 + ... c[N]z))) */
static GEN
cffromserformal(GEN S, long flag, long precdl)
{
  pari_sp ltop = avma;
  GEN X, Sm, RES;
  S = mygtoser(S, precdl);
  if (flag) RES = cffromserformalfull(S);
  else
  {
    long dou = 1, vp, i, v;
    v = gvar(S); X = pol_x(v); S = gdiv(S, gpowgs(X, vp = valp(S)));
    Sm = gsubst(S, v, gneg(X));
    if (gequal(Sm, S)) { S = gsubstpol(S, gsqr(X), X); dou = 2; }
    S = gtovec(S);
    for (i = 1; i < lg(S); i++)
      if (gequal0(gel(S, i))) gel(S, i) = gadd(gel(S, i), pol_x(1));
    RES = mkvec2(mkvecsmall2(vp, dou), gsubst(quodif(S, -1), 1, gen_0));
  }
  return gerepilecopy(ltop, RES);
}

static GEN
cftoser2(GEN ab, long N, long t)
{
  pari_sp ltop = avma;
  GEN a, b, V, vnm1, vnm2, A, B, R;
  long v, d1, d2;
  a = gel(ab, 1); b = gel(ab, 2);
  if (!N) N = 6;
  V = concat(mkvec2(mkvec2(gen_1, gen_0), mkvec2(myeval(a, 0), gen_1)), cfpnqn_i(ab, gen_m1, N - 1, 0));
  A = myeval(a, N); B = myeval(b, N - 1);
  vnm1 = gel(V, N + 1); vnm2 = gel(V, N);
  v = t < 0 ? maxss(maxss(gvar(V), gvar(A)), gvar(B)) : t;
  R = gadd(gmul(A, vnm1), gmul(B, vnm2));
  R = gdiv(gel(R, 1), gel(R, 2));
  d1 = poldegree(numer(R), v); if (d1 < 0) d1 = 0;
  d2 = poldegree(denom(R), v); if (d2 < 0) d2 = 0;
  return gerepileupto(ltop, gadd(R, zeroser(v, d1 + d2 + 1)));
}

GEN
cftoser(GEN V, long N, long t)
{
  pari_sp ltop = avma;
  GEN S, VE, VC, X;
  long lve, lvc, i, fl, ex = 1;
  cfcheckweak(V);
  if (typ(gel(V, 1)) != t_VECSMALL) return cftoser2(V, N, t);
  VE = gel(V, 1); VC = gel(V, 2);
  if (t < 0) t = 0; X = pol_x(t);
  lve = lg(VE); lvc = lg(VC); fl = 0;
  if (lve == 3)
  {
    GEN VEN;
    switch (lvc)
    {
      case 1: S = zeroser(t, VE[1]); fl = 1; break;
      case 2: S = gmul(gel(VC, 1), gmul(gpowgs(X, VE[1]), gaddsg(1, zeroser(t, VE[2])))); fl = 1; break;
      default: VEN = cgetg(lvc, t_VECSMALL); VEN[1] = VE[1];
        for (i = 2; i < lvc; i++) VEN[i] = VE[2];
        VE = VEN; lve = lvc; ex = VE[2];
    }
  }
  if (!fl)
  {
    if (lve != lvc)
      pari_err(e_MISC, "length error in cftoser");
    if (N) lve = minss(lve, N + 1);
    S = zeroser(t, ex);
    for (i = lve - 1; i >= 1; i--)
      S = gdiv(gmul(gel(VC, i), gpowgs(X, VE[i])), gaddsg(1, S));
  }
  return gerepileupto(ltop, S);
}

GEN
cfabn3(GEN gn, GEN f, GEN a, GEN F)
{
  long z = gequal0(F);
  if (gequal0(gn)) return z ? cc1(f, gn) : gmul(a, cc1(f, gen_1));
  if (z)
    return gequal1(gn) ? gn : gaddsg(1, gmul(a, gdiv(cc1(f, gn), cc1(f, gsubgs(gn, 1)))));
  return gneg(gmul(a, gdiv(cc1(f, gaddsg(1, gn)), cc1(f, gn))));
}

static GEN
cffromservisk(GEN f, GEN g, long precdl)
{
  pari_sp ltop = avma;
  GEN V0, V1, R;
  long N, i, k, v;
  if (!g) g = gen_1;
  if (typ(f) == t_SER) precdl = minss(precdl, lg(f) - 3);
  f = mygtoser(f, precdl); g = mygtoser(g, precdl);
  v = gvar(f);
  if (gvar(g) != v) pari_err_TYPE("cffomser", mkvec2(f, g));
  N = precdl + 1;
  V0 = cgetg(N + 1, t_VEC); V1 = cgetg(N + 1, t_VEC); R = cgetg(N + 2, t_VEC);
  for (i = 0; i < N; i++)
  { gel(V0, i + 1) = polcoef(g, i, v); gel(V1, i + 1) = polcoef(f, i, v); }
  gel(R, 1) = gel(V0, 1); gel(R, 2) = gel(V1, 1);
   for (k = 2; k <= N; k++)
  {
    GEN V2 = cgetg(N + 2 - k, t_VEC);
    GEN ckm2 = gel(V0, 1), ckm1 = gel(V1, 1);
    long j;
    for (j = 0; j < N + 1 - k; j++)
      gel(V2, j + 1) = gsub(gmul(ckm1, gel(V0, j + 2)), gmul(ckm2, gel(V1, j + 2)));
    V0 = V1; V1 = V2; gel(R, k + 1) = gel(V1, 1);
  }
  return gerepilecopy(ltop, R);
}

/* Series to continued fraction; implement the following possibilities:
(1) \sum_{j\ge1}g!(j-1)/f!(j) : f, g closures.
(2) \sum_{j\ge0}c(j)a^j : f closure, a constant
(3) \sum_{n\ge j\ge0}a(j)x^j + O(x^(n+1)) : power series */

/* For (2), use (1) with g(j)=a*c(j+1)*h(j), f(j)=c(j-1)*h(j-1)
   g!(j-1)=a^(j-1)c!(j)h!(j-1)
   f!(j)=c!(j-1)h!(j-1) so sum a^(j-1)c(j) */

GEN
cffromser(GEN f, GEN g, long precdl)
{
  if (!g) g = gen_0;
  if (typ(f) == t_CLOSURE)
  {
    pari_sp ltop = avma;
    if (typ(g) == t_CLOSURE) return cffromsernum(f, g);
    if (gequal0(g)) g = gen_1;
    return gerepilecopy(ltop, mkvec2(strtoclosure("cfabn3", 3, f, g, gen_0), strtoclosure("cfabn3", 3, f, g, gen_1)));
  }
  if (typ(g) == t_INT && (gequal0(g) || gequal1(g)))
    return cffromserformal(f, itos(g), precdl);
  /* Here f not closure, g not 0 or 1 */
  return cffromservisk(f, g, precdl);
}

/* Given closures a and b, try to simplify them if they are polynomials for
   n > lim */
GEN
clossimp(GEN gN, GEN A, GEN VA)
{
  if (typ(gN) == t_INT)
  {
    long N = itos(gN);
    return N >= lg(VA) - 1 ? gsubst(A, 0, gN) : gel(VA, N + 1);
  }
  return gsubst(A, 0, gN);
}

GEN
cfsimplify(GEN ab, long lim)
{
  pari_sp ltop = avma;
  GEN AB, A, B, VA, VB, gi, a, b;
  long i;
  cfcheck(ab); a = gel(ab, 1); b = gel(ab, 2);
  if (!lim) lim = 4;
  AB = cftopol(ab, lim, 0); A = gel(AB, 1); B = gel(AB, 2);
  if (!gequal0(A) && !gequal0(B))
  {
    long lim0 = lim + 1;
    for (i = lim + 1; i >= 1; i--)
    {
      GEN gi = stoi(i);
      if (gequal(gsubst(A, 0, gi), cc1(a, gi)) && gequal(gsubst(B, 0, gi), cc1(b, gi))) lim0--;
      else break;
    }
    VA = cgetg(lim0 + 2, t_VEC); VB = cgetg(lim0 + 2, t_VEC);
    for (i = 1; i <= lim0 + 1; i++)
    { gi = stoi(i - 1); gel(VA, i) = cc1(a, gi); gel(VB, i) = cc1(b, gi); }
    a = strtoclosure("clossimp", 2, A, VA);
    b = strtoclosure("clossimp", 2, B, VB);
  }
  return gerepilecopy(ltop, mkvec2(a, b));
}

GEN
mycfs(GEN gN, GEN a, GEN gv, GEN z)
{
  return gsubst(cc1(a, gN), itos(gv), z);
}

GEN
cfsubst(GEN ab, long v, GEN z)
{
  pari_sp ltop = avma;
  GEN a, b, gv = stoi(v), a0, b0;
  cfcheck(ab); a = gel(ab, 1); b = gel(ab, 2);
  a0 = strtoclosure("mycfs", 3, a, gv, z);
  b0 = strtoclosure("mycfs", 3, b, gv, z);
  return gerepilecopy(ltop, mkvec2(a0, b0));
}

static GEN
mygdiv(GEN a, GEN b, long e)
{ return e > 0 ? gfloor(gdiv(a, b)) : gceil(gdiv(a, b)); }

static GEN
cfgetABD(GEN z)
{
  GEN P, D, A, B;
  P = charpoly(z, 0); P = gdiv(P, content(P)); D = poldisc0(P, 0);
  if (poldegree(P, 0) != 2 || gsigne(D) <= 0 || issquare(D))
    pari_err(e_MISC, "not a real quadratic irrational in cffromquad");
  A = gmul2n(polcoef(P, 2, 0), 1); B = gneg(polcoef(P, 1, 0));
  return mkvec4(B, gen_1, A, D);
}

static GEN
cfcheckABCD(GEN ABCD)
{
  GEN A, B, C, D;
  if (typ(ABCD) != t_VEC) pari_err_TYPE("cffromquad", ABCD);
  if (lg(ABCD) == 2) ABCD = mkvec4(gen_0, gen_1, gen_1, gcopy(ABCD));
  if (lg(ABCD) != 5) pari_err_TYPE("cffromquad", ABCD);
  A = gel(ABCD, 1); B = gel(ABCD, 2); C = gel(ABCD, 3); D = gel(ABCD, 4);
  if (typ(A) != t_INT || typ(B) != t_INT || typ(C) != t_INT || typ(D) != t_INT || gequal0(B) || gequal0(C) || gsigne(D) <= 0 || issquare(D))
    pari_err_TYPE("cffromquad", ABCD);
  return ABCD;
}

/* e = 1 for ordinary CF, e = -1 for negative CF */
static GEN
cffromquad_i(GEN z, long e)
{
  GEN D, A, B, V, u, LD, V1, V2, sqD, ABD;
  long tz = typ(z), ct, i, j, period, preperiod, col, si;
  if (e != 1 && e != -1) pari_err_TYPE("cffromquad", stoi(e));
  if (tz != t_QUAD && tz != t_POLMOD)
  {
    z = cfcheckABCD(z); A = gel(z, 1); B = gel(z, 2); D = gel(z, 4);
    z = gdiv(gmodulo(gadd(A, gmul(B, pol_x(0))), gsub(gsqr(pol_x(0)), D)), gel(z, 3));
    tz = t_POLMOD;
  }
  si = gsigne(tz == t_QUAD ? compo(z, 3) : polcoef(compo(z, 2), 1, -1));
  if (!si) pari_err_TYPE("cffromquad", z);
  ABD = cfgetABD(z); A = gel(ABD, 3); B = gel(ABD, 1); D = gel(ABD, 4);
  sqD = sqrtint(D); if (e == -1) sqD = gaddgs(sqD, 1);
  if (si == -1) sqD = gneg(sqD);
  /* (B + sqrt(D)) / A */
  u = gdiv(A, ggcd(A, gsub(gsqr(B), D)));
  if (!gequal1(u))
  { A = gmul(u, A); B = gmul(u, B); D = gmul(gsqr(u), D); }
  /* A | B^2 - D */
  V = cgetg(1000000, t_VEC); ct = 0;
  while (ct <= 999997)
  {
    GEN Q = mygdiv(gadd(B, sqD), A, e); ct++;
    gel(V, ct) = mkvec3(A, B, Q);
    B = gsub(gmul(A, Q), B); A = gdiv(gsub(D, gsqr(B)), A);
    if (e == -1) A = gneg(A);
    Q = mygdiv(gadd(B, sqD), A, e); ct++;
    gel(V, ct) = mkvec3(A, B, Q);
    B = gsub(gmul(A, Q), B); A = gdiv(gsub(D, gsqr(B)), A);
    if (e == -1) A = gneg(A);
    if (gequal(gel(V, ct), gel(V, ct >> 1))) break;
  }
  if (ct > 999997) pari_err(e_MISC, "not enough storage in cffromquad");
  col = ct >> 1;
  LD = divisorsu(col); period = col;
  for (i = 1; i < lg(LD); i++)
    if (gequal(gel(V, col), gel(V, col + LD[i]))) { period = LD[i]; break; }
  for (j = col - 1; j >= 1; j--)
    if (!gequal(gel(V, j), gel(V, j + period))) break;
  preperiod = j;
  V1 = cgetg(preperiod + 1, t_VEC);
  for (j = 1; j <= preperiod; j++) gel(V1, j) = gmael(V, j, 3);
  if (e == -1) V1 = gconcat(mkvec(const_vec(1, gen_m1)), V1);
  V2 = cgetg(period + 1, t_VEC);
  for (j = 1; j <= period; j++) gel(V2, j) = gmael(V, j + preperiod, 3);
  return mkvec2(V1, V2);
}

static GEN
cfqcanon(GEN A, GEN B, GEN C)
{
  GEN g = ggcd(ggcd(A, B), C);
  if (!gequal1(g)) { A = gdiv(A, g); B = gdiv(B, g); C = gdiv(C, g); }
  if (gsigne(B) < 0) { A = gneg(A); B = gneg(B); C = gneg(C); }
  return mkvec3(A, B, C);
}

static GEN
cfqstep(GEN ABC, GEN D, long e)
{
  GEN A = gel(ABC, 1), B = gel(ABC, 2), C = gel(ABC, 3);
  GEN qa = gdiv(gadd(A, gmul(B, gsqrt(D, 6))), C), q = e > 0 ? gfloor(qa) : gceil(qa);
  GEN tmp = gsub(A, gmul(q, C));
  GEN Ap = gmulsg(e, gmul(C, tmp)), Bp = gmulsg(-e, gmul(B, C)), Cp = gsub(gsqr(tmp), gmul(gsqr(B), D));
  return mkvec2(q, cfqcanon(Ap, Bp, Cp));
}

/* CF with numerator e of (A+B*sqrt(D))/C */
static GEN
cfquadgen_i(GEN ABCD, long e)
{
  GEN A, B, C, D, ABC, V, V1, V2, LD;
  long ct, col, preperiod, period, i, j, tz = typ(ABCD);
  if (tz == t_QUAD || tz == t_POLMOD) ABCD = cfgetABD(ABCD);
  else ABCD = cfcheckABCD(ABCD);
  A = gel(ABCD, 1); B = gel(ABCD, 2); C = gel(ABCD, 3); D = gel(ABCD, 4);
  if (!e) pari_err_TYPE("cffromquad", stoi(e));
  V = cgetg(1000000, t_VEC); ct = 0;
  ABC = mkvec3(A, B, C);
  while (ct <= 999997)
  {
    GEN qABC = cfqstep(ABC, D, e); ct++;
    gel(V, ct) = mkvec2(ABC, gel(qABC, 1)); ABC = gel(qABC, 2);
    qABC = cfqstep(ABC, D, e); ct++;
    gel(V, ct) = mkvec2(ABC, gel(qABC, 1)); ABC = gel(qABC, 2);
    if (gequal(gel(V, ct), gel(V, ct >> 1))) break;
    if (gexpo(gel(ABC, 2)) > 10000) return gen_0;
  }
  if (ct > 999997) return gen_0;
  col = ct >> 1;
  LD = divisorsu(col); period = col;
  for (i = 1; i < lg(LD); i++)
    if (gequal(gel(V, col), gel(V, col + LD[i]))) { period = LD[i]; break; }
  for (j = col - 1; j >= 1; j--)
    if (!gequal(gel(V, j), gel(V, j + period))) break;
  preperiod = j;
  V1 = cgetg(preperiod + 1, t_VEC);
  for (j = 1; j <= preperiod; j++) gel(V1, j) = gmael(V, j, 2);
  if (e != 1) V1 = gconcat(mkvec(const_vec(1, stoi(e))), V1);
  V2 = cgetg(period + 1, t_VEC);
  for (j = 1; j <= period; j++) gel(V2, j) = gmael(V, j + preperiod, 2);
  return mkvec2(V1, V2);
}

GEN
triv(GEN gN, GEN ge)
{ return ge; }

GEN
cfquad(GEN gN, GEN V1, GEN V2)
{
  long N, lv1 = lg(V1) - 1, lv2 = lg(V2) - 1;
  if (typ(gN) != t_INT) return gen_1;
  if (gcmpgs(gaddgs(gN, 1), lv1) <= 0) return gel(V1, itos(gN) + 1);
  N = smodis(gsubgs(gN, lv1), lv2);
  return gel(V2, N + 1);
}

GEN
cffromquad(GEN z, long e, long clos)
{
  pari_sp ltop = avma;
  GEN V12 = labs(e) == 1 ? cffromquad_i(z, e) : cfquadgen_i(z, e);
  if (gequal0(V12)) { avma = ltop; return gen_0; }
  if (clos) V12 = cfquadtoclos(V12);
  return gerepilecopy(ltop, V12);
}

static GEN
treatm(GEN V, long e)
{
  GEN M = cgetg(3, t_MAT), C, gE;
  long lv = lg(V) - 1;
  if (lv <= 1)
  { M = pnqn(V); if (lv) gel(M, 2) = gmulsg(e, gel(M, 2)); return M; }
  gE = stoi(e); C = gconcat(gen_1, const_vec(lv - 1, gE)); settyp(C, t_COL);
  gel(M, 1) = C; gel(M, 2) = gtrans(V);
  M = pnqn(gtrans(M)); gel(M, 2) = gmulsg(e, gel(M, 2));
  return M;
}

/* Assume V12=[V1,V2]=[preperiod,period] */
static GEN
cflimitsquad_i(GEN V12, long e, long prec)
{
  GEN V1 = gel(V12, 1), V2 = gel(V12, 2);
  GEN M1, M2, a, b, c, al, num, den, L1, L2, rho;
  long k;
  if (e == 1) { M1 = pnqn(V1); M2 = pnqn(V2); }
  else
  { M1 = treatm(V1, e); M2 = treatm(V2, e); }
  a = gcoeff(M2, 2, 1); b = gsub(gcoeff(M2, 2, 2), gcoeff(M2, 1, 1));
  c = gneg(gcoeff(M2, 1, 2));
  al = gdiv(gsub(gsqrt(gsub(gsqr(b), gmul2n(gmul(a, c), 2)), prec), b), gmul2n(a, 1));
  num = gadd(gmul(al, gcoeff(M1, 1, 1)), gcoeff(M1, 1, 2));
  den = gadd(gmul(al, gcoeff(M1, 2, 1)), gcoeff(M1, 2, 2));
  L1 = gdiv(num, den);
  k = lg(V2) - 1;
  b = gneg(gadd(gcoeff(M2, 1, 1), gcoeff(M2, 2, 2)));
  c = k&1L ? gen_m1 : gen_1;
  rho = gmul2n(gsub(gsqrt(gsub(gsqr(b), gmul2n(c, 2)), prec), b), -1);
  L2 = gpow(rho, ginv(stoi(k)), prec);
  return mkvec2(L1, L2);
}

static void
checkcfquad(GEN V12)
{
  if (typ(V12) != t_VEC || lg(V12) != 3 || typ(gel(V12, 1)) != t_VEC || typ(gel(V12, 2)) != t_VEC)
    pari_err_TYPE("cfquad function", V12);
  return;
}

static GEN
cftypequad(GEN V12, long e, long prec)
{
  pari_sp ltop = avma;
  GEN L12, tmp;
  checkcfquad(V12);
  L12 = cflimitsquad_i(V12, e, prec);
  tmp = gsqr(gel(L12, 2)); if (e == 1) tmp = gneg(tmp);
  return gerepilecopy(ltop, mkvec3(mkvec4(gen_0, gel(L12, 2), gen_0, gen_0), mkvec4(gen_0, tmp, gen_0, gen_0), stoi(6)));
}

static GEN
cflimitquad(GEN V12, long e, long prec)
{
  pari_sp ltop = avma;
  checkcfquad(V12);
  return gerepilecopy(ltop, gel(cflimitsquad_i(V12, e, prec), 1));
}

static GEN
cfasympquad(GEN V12, long e, long prec)
{
  pari_sp ltop = avma;
  GEN L12, tmp;
  checkcfquad(V12);
  L12 = cflimitsquad_i(V12, e, prec);
  tmp = gsqr(gel(L12, 2)); if (e == 1) tmp = gneg(tmp);
  return gerepilecopy(ltop, mkvec4(gel(L12, 1), mkvec5(gen_0, gel(L12, 2), gen_0, gen_0, gen_0), mkvec5(gen_0, tmp, gen_0, gen_0, gen_0), stoi(6)));
}

/* V=cffromquad(z,,1);V[2]=(v1)->triv(v1,1);
   W=V[1];component(V,5)="cfquad";component(V,6)=[V1,V2];
   cfpnqn(V,N)=[[p1,q1],...,[pN,qN]] */

GEN
cftogen(GEN V, long t)
{
  pari_sp ltop = avma;
  GEN X, V1, V2, R, a, b, c, D, al, num, den, M1, M2, df;
  long t1, t2, l1, l2, i, e = 1;
  cfcheckweak(V); V1 = gel(V, 1); V2 = gel(V, 2);
  if (t < 0) t = 0; X = pol_x(t);
  t1 = typ(V1); t2 = typ(V2);
  if (t2 != t_VEC || (t1 != t_VEC && t1 != t_VECSMALL))
    pari_err_TYPE("cftogen", V);
  l1 = lg(V1); l2 = lg(V2);
  if (t1 == t_VECSMALL)
  {
    if (l1 != 3 && l1 != l2) pari_err_TYPE("cftogen", V);
    if (l1 < l2)
    {
      GEN tmp = cgetg(l2, t_VECSMALL);
      tmp[1] = V1[1]; for (i = 2; i < l2; i++) tmp[i] = V1[2];
      V1 = tmp;
    }
    R = gen_1;
    for (i = l2 - 1; i >= 2; i--)
      R = gaddsg(1, gdiv(gmul(gel(V2, i), gpowgs(X, V1[i])), R));
    R = gdiv(gmul(gel(V2, 1), gpowgs(X, V1[1])), R);
    return gerepileupto(ltop, R);
  }
  if (l1 > 1 && typ(gel(V1, 1)) == t_VEC)
  { e = itos(gmael(V1, 1, 1)); V1 = vecslice(V1, 2, l1 - 1); }
  if (e == 1) { M1 = pnqn(V1); M2 = pnqn(V2); }
  else { M1 = treatm(V1, e); M2 = treatm(V2, e); }
  a = gcoeff(M2, 2, 1); b = gsub(gcoeff(M2, 2, 2), gcoeff(M2, 1, 1));
  c = gneg(gcoeff(M2, 1, 2)); D = gsub(gsqr(b), gmul2n(gmul(a, c), 2));
  df = core2(D);
  al = gdiv(gmodulo(gsub(gmul(gel(df, 2), X), b), gsub(gsqr(X), gel(df, 1))), gmul2n(a, 1));
  num = gadd(gmul(al, gcoeff(M1, 1, 1)), gcoeff(M1, 1, 2));
  den = gadd(gmul(al, gcoeff(M1, 2, 1)), gcoeff(M1, 2, 2));
  return gerepileupto(ltop, gdiv(num, den));
}

long
cfisequiv(GEN ab, GEN cd, long N)
{
  GEN a, b, c, d, r;
  long m;
  cfcheck(ab); cfcheck(cd);
  a = gel(ab, 1); b = gel(ab, 2); c = gel(cd, 1); d = gel(cd, 2);
  if (!gequal(myeval(a, 0), myeval(c, 0))) return 0;
  if (!N) N = 10;
  r = gen_1;
  for (m = 1; m <= N; m++)
  {
    GEN rn = gdiv(myeval(c, m), myeval(a, m));
    if (!gequal(gmul(gmul(r, rn), myeval(b, m - 1)), myeval(d, m - 1)))
      return 0;
    r = rn;
  }
  return 1;
}

GEN
cfmula(GEN gN, GEN a, GEN r)
{
  GEN an, rn;
  if (!closisdouble(a) && !closisdouble(r))
  {
    if (gequal0(gN)) return myeval(a, 0);
    rn = myevalgen(r, gN);
    if(gequal0(rn)) pari_err(e_MISC, "zero multiplier in cfmul");
    return gmul(myevalgen(a, gN), rn);
  }
  a = clostodouble(a); r = clostodouble(r);
  an = myevalgen(a, gN); rn = myevalgen(r, gN);
  if (gequal0(gel(rn, 1)) || gequal0(gel(rn, 2)))
    pari_err(e_MISC, "zero multiplier in cfmul");
  if (gequal0(gN)) return gcopy(mkvec2(gel(an, 1), gmul(gel(an, 2), gel(rn, 2))));
  return gcopy(mkvec2(gmul(gel(an, 1), gel(rn, 1)), gmul(gel(an, 2), gel(rn, 2))));
}

GEN
cfmulb(GEN gN, GEN b, GEN r)
{
  GEN bn, rn, rn2;
  if (!closisdouble(b) && !closisdouble(r))
  {
    if (gequal0(gN)) return gmul(myevalgen(b, gen_0), myevalgen(r, gen_1));
    return gmul(myevalgen(b, gN), gmul(myevalgen(r, gN), myevalgen(r, gaddgs(gN, 1))));
  }
  bn = myevalgen(b, gN); rn = myevalgen(r, gN);
  rn2 = myevalgen(r, gaddgs(gN, 1));
  if (gequal0(gN)) return gcopy(mkvec2(gmul(gel(bn, 1), gel(rn, 2)), gmul(gmul(gel(bn, 2), gel(rn, 2)), gel(rn2, 1))));
  return gcopy(mkvec2(gmul(gmul(gel(bn, 1), gel(rn, 1)), gel(rn, 2)), gmul(gmul(gel(bn, 2), gel(rn, 2)), gel(rn2, 1))));
}

GEN
cfmul(GEN ab, GEN r)
{
  pari_sp ltop = avma;
  GEN c, d;
  cfcheck(ab);
  c = strtoclosure("cfmula", 2, gel(ab, 1), r);
  d = strtoclosure("cfmulb", 2, gel(ab, 2), r);
  return gerepilecopy(ltop, mkvec2(c, d));
}

GEN
cftoclos(GEN m, GEN la, GEN A, GEN funs)
{
  if ((typ(m) == t_INT) && (gcmp(m, gsubgs(la, 1)) < 0))
    return gel(A, itos(gaddgs(m, 1)));
  else return gsubst(funs, fetch_user_var("n"), m);
}

/* Convert Dico to Closure */

static GEN
vectoclos(GEN A)
{
  long la = lg(A) - 1, i;
  GEN funs = gel(A, la);
  funs = gel(A, la);
  if (typ(funs) != t_VEC)
    return strtoclosure("cftoclos", 3, stoi(la), A, funs);
  if (lg(funs) != 3) pari_err(e_MISC, "period > 2 not yet implemented");
  for (i = 1; i <= la - 1; i++)
  {
    GEN guns = gel(A, i);
    if ((typ(guns) != t_VEC) || lg(guns) != 3)
        pari_err(e_MISC, "incorrect guns");
  }
  return strtoclosure("cftoclos", 3, stoi(la), A, funs);
}

GEN
cfconvert(GEN V)
{
  pari_sp ltop = avma;
  GEN A, B, a, b;
  if ((typ(V) != t_VEC) || lg(V) != 4)
    pari_err(e_MISC, "type 1 error in cfconvert");
  A = gel(V, 2); B = gel(V, 3);
  if ((typ(A) != t_VEC) || (typ(B) != t_VEC))
    pari_err(e_MISC, "type 2 error in cfconvert");
  a = vectoclos(A); b = vectoclos(B);
  return gerepilecopy(ltop, mkvec2(a, b));
}
