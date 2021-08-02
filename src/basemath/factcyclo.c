/* Copyright (C) 2000, 2012  The PARI group.

This file is part of the PARI/GP package.

PARI/GP is free software; you can redistribute it and/or modify it under the
terms of the GNU General Public License as published by the Free Software
Foundation. It is distributed in the hope that it will be useful, but WITHOUT
ANY WARRANTY WHATSOEVER.

Check the License for details. You should have received a copy of it, along
with the package; see the file 'COPYING'. If not, write to the Free Software
Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA. */

/* written by Takashi Fukuda
*  2019.10.27 : Flx_factcyclo_gen, FpX_factcyclo_gen
*  2019.10.28 : Flx_factcyclo_lift, FpX_factcyclo_lift
*  2019.11.3  : Flx_factcyclo_newton, FpX_factcyclo_newton
*  2019.11.12 : gausspol for prime
*  2019.11.13 : gausspol for prime power
*  2019.11.14 : ZpX_roots_nonsep with ZX_Zp_root
*  2019.11.15 : test ZpX_roots_nonsep with polrootspadic
*  2019.11.16 : accept variable number
*  2019.11.17 : gen_ascent
*  2019.11.20 : ZpX_roots_nonsep with FpX_roots
*  2021.7.19  : Flx_factcyclo_newton_general
*  2021.7.22  : Flx_conductor_lift
*/

#include "pari.h"
#include "paripriv.h"

/*
#define DEBUGLEVEL 6
#define DEBUGLEVEL 2
*/

#define GENERAL        1
#define NEWTON_POWER   2
#define NEWTON_GENERAL 3
#define ASCENT         4
#define MAX_DEG        5

/* meanings of flag */
#define USE_GEN                 1L
#define USE_FACT_CHOOSE        (1L<<1)
#define USE_FACT_GEN           (1L<<2)
#define USE_FACT_POWER         (1L<<3)
#define USE_NEWTON_POWER       (1L<<4)
#define USE_NEWTON_GENERAL     (1L<<5)
#define USE_NEWTON_GENERAL_NEW (1L<<6)
#define USE_GAUSSPOL           (1L<<7)
#define USE_GAUSSPOL_NEW       (1L<<8)
#define USE_GALOISPOL          (1L<<9)
#define USE_GALOISSUBCYCLO     (1L<<10)
#define USE_FPX_FACT           (1L<<11)
#define USE_TEST1              (1L<<12)
#define USE_TEST2              (1L<<13)
#define USE_TEST3              (1L<<14)
#define USE_TEST (USE_FPX_FACT | USE_TEST1 | USE_TEST2 | USE_TEST3)
#define USE_FACT (USE_FACT_CHOOSE | USE_FACT_GEN | USE_FACT_POWER)

#define Flx_polcyclo(n, p) ZX_to_Flx(polcyclo(n, 0), p)
#define FpX_polcyclo(n, p) FpX_red(polcyclo(n, 0), p)

/* return NULL if x mod el does not exist */
static GEN
RgX_to_Flx_safe(GEN x, ulong el)
{
  pari_sp av = avma;
  long i, lx = lg(x);
  GEN a = cgetg(lx, t_VECSMALL);
  a[1]=((ulong)x[1])&VARNBITS;
  for (i=2; i<lx; i++)
  {
     GEN z = gel(x, i);ulong z1, z2;
     switch(typ(z))
     {
       case t_INT:
         a[i] = umodiu(z, el);
         break;
       case t_FRAC:
         z1 = umodiu(gel(z, 1), el);
         if(z1==0) {a[i] = 0;break;}
         z2 = umodiu(gel(z, 2), el);
         if(z2) {a[i] = Fl_div(z1, z2, el);break;}
         avma = av;return NULL;
       default:
         avma = av;return NULL;
     }
  }
  return Flx_renormalize(a, lx);
}

/* 0 <= z[i] <= ULONG_MAX */
static GEN
ZX_to_nx(GEN z)
{
  long i, r = lg(z);
  GEN x = cgetg(r, t_VECSMALL);
  for(i=2;i<r;i++) x[i] = itou(gel(z, i));
  return x;
}

static long
RgX_den_pval(GEN x, GEN p)
{
  long i, v_max = 0, l = lg(x);
  for(i=2;i<l;i++)
  {
    long v;GEN z = gel(x, i);
    if(typ(z)==t_FRAC && (v = Z_pval(gel(z, 2), p))>v_max) v_max = v;
  }
  return v_max;
}

static long
RgXV_den_pval(GEN vT, GEN kT, GEN p)
{
  long k, r, r_max = 0, l = lg(kT);
  for(k=1;k<l;k++)
    if((r=RgX_den_pval(gel(vT, kT[k]), p)) > r_max) r_max = r;
  return r_max;
}

/* return (Z/nZ)^*, f=phi(n) */
static GEN
znstar_0(ulong n, ulong f)
{
  GEN G = cgetg(1+f, t_VECSMALL);
  long i, j = 0;
  for(i=1;i<n;i++) if(ugcd(i, n)==1) G[++j] = i;
  return G;
}

/*
*  n=el^e, p^d=1 (mod n), d is in [1,el-1], phi(n)=d*f.
*  E[i] : 1 <= i <= n-1
*  E[g^i*p^j mod n] = i+1  (0 <= i <= f-1, 0 <= j <= d-1)
*  We use E[i] (1 <= i <= d). Namely i < el.
*/
static GEN
set_E(long pmodn, long n, long d, long f, long g)
{
  long i, j, x;
  GEN C = Fl_powers(g, f-1, n);
  GEN E = const_vecsmall(n-1, 0);
  for(i=1;i<=f;i++)
  {
    x = C[i];
    for(j=0;j<d;j++) E[x=Fl_mul(x, pmodn, n)] = i;
  }
  return E;
}

static GEN
ZX_chinese_center(GEN x1, GEN p1, GEN x2, GEN p2)
{
  long i, l = lg(x1);
  GEN x = cgetg(l, t_POL);
  GEN y1, y2, q1, q2, m = mulii(p1, p2), m2 = shifti(m, -1);
  x[1] = x1[1];
  bezout(p1, p2, &q1, &q2);y1 = Fp_mul(p2, q2, m);y2 = Fp_mul(p1, q1, m);
  for(i=2;i<l;i++)
  {
    GEN y = Fp_add(mulii(gel(x1, i), y1), mulii(gel(x2, i), y2), m);
    if(cmpii(y, m2)>0) y = subii(y, m);
    gel(x, i) = y;
  }
  return x;
}

/* find prime el s.t. el=1 (mod n) and el does divide d(T) */
static ulong
next_el_n(ulong el, ulong n, GEN d1)
{
  if(n&1) n<<=1;
  for(el+=n;uisprime(el)==0 || dvdiu(d1, el);el+=n);
  return el;
}

/* If we use el = (100000/n)*n+1, then vT is obtained incorrectly.
*  For example, factcyclo(1000,7,,,5) failed.
*  Perhaps get_vT guesses false coefficients if el is small.
*  So we must start with a large el.
*/
static ulong
start_el_n(ulong n)
{
  ulong el, MAXHLONG = 1L<<(BITS_IN_LONG-1);
  el = (MAXHLONG/n)*n+1;
  if((el&1)==0) el+=n;  /* if el is even, then n is odd */
  return el+n+n;
}

static long
find_conj(GEN pol, ulong n, GEN p, ulong d, ulong f, ulong g)
{
  pari_sp av = avma;
  GEN T = NULL, H, vz_n;
  long j, k, el, z_n, pmodn = umodiu(p, n), t = 0, t_g = 0;

  for(el=n+1;el;el+=n)
    if(uisprime(el) && (T = RgX_to_Flx_safe(pol, el))) break;
  z_n = rootsof1_Fl(n, el);
  vz_n = Fl_powers(z_n, n-1, el)+1;
  H = Fl_powers(pmodn, d, n);
  for(j=1;j<=d;j++)
    t = Fl_add(t, vz_n[H[j]], el);
  for(j=1;j<=d;j++)
    t_g = Fl_add(t_g, vz_n[Fl_mul(H[j], g, n)], el);
  for(k=1;k<=f;k++)
  {
    t = Flx_eval(T, t, el);
    if(t == t_g) break;
  }
  if(t != t_g) pari_err(e_MISC,"find_conj");
  avma = av;
  return k;
}

/*
*  G = H_1*H_2*...*H_m is cyclic of order n, H_i=<perms[i]>
*  G is not necessarily a direct product.
*  If p^e || n, then p^e || |H_i| for some i.
*  return a generator of G.
*/
static GEN
find_gen(GEN perms, long n)
{
  long i, j, l = lg(perms);
  GEN fa = factoru(n), P = gel(fa, 1), E = gel(fa, 2);
  long r = lg(P);
  GEN gen = cgetg(r, t_VEC), orders = cgetg(l, t_VECSMALL), perm;

  for(i=1;i<l;i++) orders[i] = perm_orderu(gel(perms, i));
  for(i=1;i<r;i++)
  {
    long pe = upowuu(P[i], E[i]);
    for(j=1;j<l;j++) if(orders[j]%pe==0) break;
    gel(gen, i) = perm_powu(gel(perms, j), orders[j]/pe);
  }
  perm = gel(gen, 1);
  for(i=2;i<l;i++) perm = perm_mul(perm, gel(gen, i));
  return perm;
}

static GEN
galoispol(GEN T, long n, GEN p, long d, long nf, long g)
{
  pari_sp av = avma;
  long k;GEN F, G, perm, perms;
  pari_timer ti;
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  G = galoisinit(T, NULL);
  perms = gal_get_gen(G);
  perm = (lg(perms)==2)?gel(perms, 1):find_gen(perms, nf);
  F = galoispermtopol(G, perm);
  k = find_conj(F, n, p, d, nf, g);
  F = galoispermtopol(G, perm_powu(perm, k));
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "galoispol");
  return gerepilecopy(av, F);
}

static GEN
galoispol_new(GEN G, long n, GEN p, long d, long nf, long g)
{
  pari_sp av = avma;
  long k;
  GEN F, perm, perms;
  pari_timer ti;
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  perms = gal_get_gen(G);
  perm = (lg(perms)==2)?gel(perms, 1):find_gen(perms, nf);
  F = galoispermtopol(G, perm);
  k = find_conj(F, n, p, d, nf, g);
  F = galoispermtopol(G, perm_powu(perm, k));
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "galoispol_new");
  return gerepilecopy(av, F);
}

/*
*  n=odd prime power, F=Q(zeta_n), G=G(F/Q)=(Z/nZ)^*, H=<p>, K <--> H,
*  t_k=Tr_{F/K}(zeta_n^k), T=minimal pol. of t_1 over Q.
*  g is a given generator of G(K/Q).
*  There exists a unique G(x) in Q[x] s.t. t_g=G(t_1).
*  return G(x) mod el assuming that el does not divide d(T), in which case
*  T(x) is separable over F_el and so Vandermonde mod el is regular.
*/
static GEN
gausspol_el(GEN H, ulong n, GEN p, ulong d, ulong f, ulong g, ulong el)
{
  ulong j, k, z_n = rootsof1_Fl(n, el);
  GEN vz_n, L = cgetg(1+f, t_VECSMALL), x = cgetg(1+f, t_VECSMALL), X;

  vz_n = Fl_powers(z_n, n-1, el)+1;
  for(k=0;k<f;k++)
  {
    long gk = Fl_powu(g, k, n), t = 0;
    for(j=1;j<=d;j++)
      t = Fl_add(t, vz_n[Fl_mul(H[j], gk, n)], el);
    L[1+k] = t;
    x[1+(k+f-1)%f] = t;
  }
  X = Flv_invVandermonde(L, 1, el);
  return Flv_to_Flx(Flm_Flc_mul(X, x, el), 0);
}

/* Data = [H, p, d0, d1, [n, d, f, g]] */
static GEN
get_G(GEN Data, ulong el, long  k)
{
  GEN H = gel(Data, 1), p = gel(Data, 2), d0 = gel(Data, 3), d1 = gel(Data, 4);
  GEN N = gel(Data, 5);
  long n = N[1], d = N[2], f = N[3], g = N[4];
  GEN POL = cgetg(1+k, t_VEC), EL = cgetg(1+k, t_VECSMALL), G, M, x;
  long i;
  pari_timer ti;
  for(i=1;i<=k;i++)
  {
    el = next_el_n(el, n, d1);
    x = gausspol_el(H, n, p, d, f, g, el);
    gel(POL, i) = Flx_Fl_mul(x, umodiu(d0, el), el);
    EL[i] = el;
  }
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  G = nxV_chinese_center(POL, EL, &M);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "nxV_chinese_center k=%ld",k);
  retmkvec3(G, M, utoi(el));
}

static long
size_rat(GEN z)
{
  GEN a = shifti(gen_1, BITS_IN_LONG-1);
  if(typ(z)==t_FRAC)
   return maxss(logint(absi(gel(z, 1)), a), logint(absi(gel(z, 2)), a));
  else return logint(absi(z), a);
}

/* return max log_a(|x[i]|), a=2^(BITS_IN_LONG-1) */
static long
size_pol(GEN x)
{
  long i, l = lg(x), y, max = 0;
  for(i=2;i<l;i++)
    if((y = size_rat(absi(gel(x, i)))) > max) max = y;
  return max;
}

static GEN
gausspol(GEN T, GEN H, GEN N, GEN p, ulong d, ulong f, ulong g)
{
  pari_sp av = avma;
  long n = N[1], el0 = N[2];
  GEN F, G1, G2, M1, M2, G, d0, d1, dT = absi(RgX_disc(T)), Data;
  ulong k, el, start;
  pari_timer ti;

  if(Z_lval(dT, el0)&1)
  {
    d0 = diviuexact(dT, el0);
    d1 = muliu(dT, el0);
  }
  else d0 = d1 = dT;
  d0 = sqrti(d0);  /* d0*F is in Z[X] */
  d1 = sqrti(d1);  /* d1 has same prime factors as dT */
  Data = mkvec5(H, p, d0, d1, mkvecsmall4(n, d, f, g));
  start = logint(d0, gen_2)/(BITS_IN_HALFULONG-1)+1;
  /*
  start = usqrt(2*start);
  */
  start = usqrt(start);
  k = (start*(start-1))/2+1;
  el = start_el_n(n);

  if (DEBUGLEVEL >= 6) timer_start(&ti);
  G = get_G(Data, el, k);
  G1 = gel(G, 1);M1 = gel(G, 2);el = itou(gel(G, 3));
  for(k=start;k;k++)
  {
    G = get_G(Data, el, k);
    G2 = gel(G, 1);M2 = gel(G, 2);el = itou(gel(G, 3));
    if(degree(FpX_sub(G1, G2, M2))<0) break;  /* G1 = G2 (mod M2) */
if (DEBUGLEVEL >= 6) timer_start(&ti);
    G2 = ZX_chinese_center(G1, M1, G2, M2);M2 = mulii(M1, M2);
if (DEBUGLEVEL >= 6) timer_printf(&ti, "ZX_chinese_center");
#ifdef DEBUG
    err_printf("gausspol:(k1,k,k2)=(%ld,%ld,%ld)\n",(k*(k-1))/2,k,(k*(k+1))/2);
#endif
    G1 = G2;M1 = M2;
  }
  F = RgX_Rg_div(G1, d0);
if (DEBUGLEVEL == 2)
  pari_printf("G1 is %ld words, d0 is %ld words, F is %ld words\n",
               size_pol(G1), size_rat(d0), size_pol(F));
if (DEBUGLEVEL >= 6) timer_printf(&ti, "gausspol");
  return gerepilecopy(av, F);
}

/* Data = [H, p, d0, d1, [n, d, f, g]] */
static GEN
get_G_data(GEN Data, ulong el, long  k)
{
  GEN H = gel(Data, 1), p = gel(Data, 2), d0 = gel(Data, 3), d1 = gel(Data, 4);
  GEN N = gel(Data, 5);
  long n = N[1], d = N[2], f = N[3], g = N[4];
  GEN POL = cgetg(1+k, t_VEC), EL = cgetg(1+k, t_VECSMALL), x;
  long i;
  for(i=1;i<=k;i++)
  {
    el = next_el_n(el, n, d1);
    x = gausspol_el(H, n, p, d, f, g, el);
    gel(POL, i) = Flx_Fl_mul(x, umodiu(d0, el), el);
    EL[i] = el;
  }
  retmkvec3(POL, EL, utoi(el));
}

static GEN
gausspol_new(GEN T, GEN H, GEN N, GEN p, ulong d, ulong f, ulong g)
{
  pari_sp av = avma;
  long n = N[1], el0 = N[2];
  GEN F1, G1, G2, M1, M2, G, d0, d1, dT = absi(RgX_disc(T)), Data;
  GEN POL1, POL2, EL1, EL2;
  ulong k, el, start;
  pari_timer ti;

  if(Z_lval(dT, el0)&1)
  {
    d0 = diviuexact(dT, el0);
    d1 = muliu(dT, el0);
  }
  else d0 = d1 = dT;
  d0 = sqrti(d0);  /* d0*F is in Z[X] */
  d1 = sqrti(d1);  /* d1 has same prime factors as dT */
  start = logint(d0, gen_2)/(BITS_IN_HALFULONG-1)+1;
  /*
  start = usqrt(2*start);
  */
  start = usqrt(start);
  k = (start*(start-1))/2+1;
  el = start_el_n(n);

  if (DEBUGLEVEL == 2) pari_printf("gausspol_new: start=%ld k=%ld\n",start,k);
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  Data = mkvec5(H, p, d0, d1, mkvecsmall4(n, d, f, g));
  /*
  G = get_G_data(n, p, d, f, g, el, k, d0, d1);
  */
  G = get_G_data(Data, el, k);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "get_G_data: k=%ld",k);
  POL1 = gel(G, 1);EL1 = gel(G, 2);el = itou(gel(G, 3));
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  G1 = nxV_chinese_center(POL1, EL1, &M1);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "nxV_chinese_center: lg(POL1)=%ld",lg(POL1));
  for(k=start;k;k++)
  {
  if (DEBUGLEVEL >= 6) timer_start(&ti);
    Data = mkvec5(H, p, d0, d1, mkvecsmall4(n, d, f, g));
    /*
    G = get_G_data(n, p, d, f, g, el, k, d0, d1);
    */
    G = get_G_data(Data, el, k);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "get_G_data: k=%ld",k);
    POL2 = shallowconcat(POL1, gel(G, 1));
    EL2 = shallowconcat(EL1, gel(G, 2));
    el = itou(gel(G, 3));
  if (DEBUGLEVEL >= 6) timer_start(&ti);
    G2 = nxV_chinese_center(POL2, EL2, &M2);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "nxV_chinese_center: lg(POL2)=%ld",lg(POL2));
#ifdef DEBUG
    err_printf("gausspol:(k1,k,k2)=(%ld,%ld,%ld)\n",(k*(k-1))/2,k,(k*(k+1))/2);
#endif
    if(RgX_equal(G1, G2)==1) break;
    G1 = G2;M1 = M2;
  }
  F1 = RgX_Rg_div(G1, d0);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "gausspol");
  return gerepilecopy(av, F1);
}

/* Data = [H, GH, i_t, d0d1, kT, [n, d, f, n_T, mitk]]
*  v_t_el[k]=t_k mod el, 1<= k <= n-1
*/
static GEN
mk_v_t_el(GEN vT, GEN Data, ulong el)
{
  pari_sp av = avma;
  GEN H = gel(Data, 1), GH = gel(Data,2), i_t = gel(Data, 3), N=gel(Data, 6);
  GEN vz_n;
  ulong n = N[1], d = N[2], f = N[3];
  ulong z_n = rootsof1_Fl(n, el);
  long i, k;
  GEN v_t_el = const_vecsmall(n-1, 0);

  vz_n = Fl_powers(z_n, n-1, el)+1;
  for(k=1;k<=d;k++)
  {
    if(k>1 && gel(vT, k)!=NULL) continue; /* k=1 is always handled */
    for(i=1;i<=f;i++)
    {
      long j, t = 0, x = Fl_mul(k, GH[i], n), y = i_t[x]; /* x!=0, y!=0 */
      if(v_t_el[y]) continue;
      for(j=1;j<=d;j++) t = Fl_add(t, vz_n[Fl_mul(x, H[j], n)], el);
      v_t_el[y] = t;
    }
  }
  return gerepilecopy(av, v_t_el);
}

/* G=[[G_1,...,G_d],M,el]
* Data = [H, GH, i_t, d0d1, kT, [n, d, f, n_T, mitk]]
*/
static GEN
get_vG(GEN vT, GEN Data, long el, long n_el)
{
  GEN GH = gel(Data, 2), i_t = gel(Data, 3);
  GEN d0 = gmael(Data, 4, 1), d1 = gmael(Data, 4, 2);
  GEN kT = gel(Data, 5), N = gel(Data, 6);
  long n = N[1], f = N[3], n_T = N[4], mitk = N[5];
  GEN G = const_vec(mitk, NULL), vPOL = cgetg(1+mitk, t_VEC);
  GEN EL = cgetg(1+n_el, t_VECSMALL), M, X, v_t_el;
  GEN L = cgetg(1+f, t_VECSMALL), x = cgetg(1+f, t_VECSMALL);
  long i, j, k;

  for(k=1;k<=mitk;k++) gel(vPOL, k) = cgetg(1+n_el, t_VEC);
  for(i=1;i<=n_el;i++)
  {
    long d0model;
    el = next_el_n(el, n, d1);
    d0model = umodiu(d0, el);
    EL[i] = el;
    v_t_el = mk_v_t_el(vT, Data, el);
    for(j=1;j<=f;j++) L[j] = v_t_el[i_t[GH[j]]];
    X = Flv_invVandermonde(L, 1, el);
    for(k=1;k<=n_T;k++)
    {
      GEN y;
      long itk = kT[k];
      if(gel(vT, itk)!=NULL) continue;
      for(j=1;j<=f;j++) x[j] = v_t_el[i_t[Fl_mul(itk, GH[j], n)]];
      y = Flv_to_Flx(Flm_Flc_mul(X, x, el), 0);
      gmael(vPOL, itk, i) = Flx_Fl_mul(y, d0model, el);
    }
  }
  for(k=1;k<=n_T;k++)
  {
    long itk = kT[k];
    if(gel(vT, itk)!=NULL) continue;
    gel(G, itk) = nxV_chinese_center(gel(vPOL, itk), EL, &M);
  }
  return mkvec3(G, M, utoi(el));
}

/* G=[[G_1,...,G_d],M,el]
* Data = [H, GH, i_t, d0d1, kT, [n, d, f, n_T, mitk]]
*/
static GEN
get_vG_new(GEN vT, GEN Data, long el, long n_el)
{
  GEN GH = gel(Data, 2), i_t = gel(Data, 3);
  GEN d0 = gmael(Data, 4, 1), d1 = gmael(Data, 4, 2);
  GEN kT = gel(Data, 5), N = gel(Data, 6);
  long n = N[1], f = N[3], n_T = N[4], mitk = N[5];
  GEN G = const_vec(mitk, NULL), vPOL = cgetg(1+mitk, t_VEC);
  GEN EL = cgetg(1+n_el, t_VECSMALL), M, X, v_t_el;
  GEN L = cgetg(1+f, t_VECSMALL), x = cgetg(1+f, t_VECSMALL);
  long i, j, k;

  for(k=1;k<=mitk;k++) gel(vPOL, k) = cgetg(1+n_el, t_VEC);
  for(i=1;i<=n_el;i++)
  {
    long d0model;
    el = next_el_n(el, n, d1);
    d0model = umodiu(d0, el);
    EL[i] = el;
    v_t_el = mk_v_t_el(vT, Data, el);
    for(j=1;j<=f;j++) L[j] = v_t_el[i_t[GH[j]]];
    X = Flv_invVandermonde(L, 1, el);
    for(k=1;k<=n_T;k++)
    {
      GEN y;
      long itk = kT[k];
      if(gel(vT, itk)!=NULL) continue;
      for(j=1;j<=f;j++) x[j] = v_t_el[i_t[Fl_mul(itk, GH[j], n)]];
      y = Flv_to_Flx(Flm_Flc_mul(X, x, el), 0);
      gmael(vPOL, itk, i) = Flx_Fl_mul(y, d0model, el);
    }
  }
  for(k=1;k<=n_T;k++)
  {
    long itk = kT[k];
    if(gel(vT, itk)!=NULL) continue;
    gel(G, itk) = nxV_chinese_center(gel(vPOL, itk), EL, &M);
  }
  return mkvec3(G, M, utoi(el));
}

/* F=Q(zeta_n), H=<p> in (Z/nZ)^*, K<-->H, t_k=Tr_{F/K}(zeta_n^k).
*  i_t[i]==k ==> iH=kH, i.e. t_i==t_k. We use t_k instead of t_i.
*  the number of k << the number of i.
*/
static GEN
get_i_t(long n, long p)
{
  long a;
  GEN v_t = const_vecsmall(n-1, 0);
  GEN i_t = cgetg(n, t_VECSMALL);  /* access i_t[a] with 1 <= a <= n-1 */
  for(a=1;a<n;a++)
  {
    long b;
    while(a<n && v_t[a]) a++;
    if(a==n) break;
    b = a;
    do {v_t[b]=1;i_t[b]=a;}
    while((b=Fl_mul(b, p, n))!=a);
  }
  return i_t;
}

/* get T_k(x) 1<= k <= d. d0*T_k(x) is in Z[x].
*  T_0(x)=T_n(x)=f.
*  Data = [H, GH, i_t, d0d1, kT, [n, d, f, n_T, mitk]]
*/
static GEN
get_vT(GEN Data)
{
  GEN d0 = gmael(Data, 4, 1), kT = gel(Data, 5), N=gel(Data, 6);
  long n=N[1], n_T = N[4], mitk = N[5];
  GEN vT = const_vec(mitk, NULL); /* vT[k]!=NULL ==> vT[k]=T_k */
  ulong n_el, k, n_k = 0, el, start = logint(d0, gen_2)/(BITS_IN_HALFULONG-1)+1;
  GEN G1 = cgetg(1+mitk, t_VEC), G2 = cgetg(1+mitk, t_VEC), G, M1, M2;
  pari_timer ti;

  if (DEBUGLEVEL >= 6) timer_start(&ti);
  gel(vT, 1) = pol_x(0);n_k++;
  /*
  start = usqrt(2*start);
  */
  start = usqrt(start);
  n_el = (start*(start-1))/2+1;
  el = start_el_n(n);

  if (DEBUGLEVEL == 2) pari_printf("get_vT: start=(%ld,%ld)\n",n_el,start);

  G = get_vG(vT, Data,  el, n_el);
  for(k=1;k<=mitk;k++) gel(G1, k) = gmael(G, 1, k);
  M1 = gel(G, 2);el = itou(gel(G, 3));
  for(n_el=start;n_el;n_el++)
  {
    G = get_vG(vT, Data, el, n_el);
    for(k=1;k<=mitk;k++) gel(G2, k) = gmael(G, 1, k);
    M2 = gel(G, 2);el = itou(gel(G, 3));
    for(k=1;k<=n_T;k++)
    {
      long itk = kT[k];
      if(gel(vT, itk)!=NULL) continue;
      if(degree(FpX_sub(gel(G1, itk), gel(G2, itk), M2))<0) /* G1=G2 (mod M2) */
      {
        gel(vT, itk) = RgX_Rg_div(gel(G1, itk), d0);
        n_k++;
if (DEBUGLEVEL == 2)
        pari_printf("G1 is %ld words, d0 is %ld words, vT[%ld] is %ld words\n",
        size_pol(gel(G1, itk)), size_rat(d0), itk, size_pol(gel(vT, itk)));
      }
      else
        gel(G1, itk) = ZX_chinese_center(gel(G1, itk), M1, gel(G2, itk), M2);
    }
    if(n_k==n_T) break;
    M1 = mulii(M1, M2);
  }
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "get_vT");
  return vT;
}

static GEN
get_vT_new(GEN Data)
{
  GEN d0 = gmael(Data, 4, 1), kT = gel(Data, 5), N=gel(Data, 6);
  long n=N[1], n_T = N[4], mitk = N[5];
  GEN vT = const_vec(mitk, NULL); /* vT[k]!=NULL ==> vT[k]=T_k */
  ulong n_el, k, n_k = 0, el, start = logint(d0, gen_2)/(BITS_IN_HALFULONG-1)+1;
  GEN G1 = cgetg(1+mitk, t_VEC), G2 = cgetg(1+mitk, t_VEC), G, M1, M2;
  pari_timer ti;

  if (DEBUGLEVEL >= 6) timer_start(&ti);
  /*
  start = usqrt(2*start);
  */
  start = usqrt(start);
  n_el = (start*(start-1))/2+1;
  el = start_el_n(n);

  if (DEBUGLEVEL == 2) pari_printf("get_vT_new: start=(%ld,%ld)\n",n_el,start);

  G = get_vG_new(vT, Data,  el, n_el);
  for(k=1;k<=mitk;k++) gel(G1, k) = gmael(G, 1, k);
  M1 = gel(G, 2);el = itou(gel(G, 3));
  for(n_el=start;n_el;n_el++)
  {
    G = get_vG_new(vT, Data, el, n_el);
    for(k=1;k<=mitk;k++) gel(G2, k) = gmael(G, 1, k);
    M2 = gel(G, 2);el = itou(gel(G, 3));
    for(k=1;k<=n_T;k++)
    {
      long itk = kT[k];
      if(gel(vT, itk)!=NULL) continue;
      if(degree(FpX_sub(gel(G1, itk), gel(G2, itk), M2))<0) /* G1=G2 (mod M2) */
      {
        gel(vT, itk) = RgX_Rg_div(gel(G1, itk), d0);
        n_k++;
if (DEBUGLEVEL == 2)
        pari_printf("G1 is %ld words, d0 is %ld words, vT[%ld] is %ld words\n",
        size_pol(gel(G1, itk)), size_rat(d0), itk, size_pol(gel(vT, itk)));
      }
      else
        gel(G1, itk) = ZX_chinese_center(gel(G1, itk), M1, gel(G2, itk), M2);
    }
    if(n_k==n_T) break;
    M1 = mulii(M1, M2);
  }
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "get_vT_new");
  return vT;
}

/* d0=sqrti(x) is a multiple of (O_K:Z[t_1]). i.e. d0*T_k(x) is in Z[x].
*  d1=sqrti(y) has the same prime factors as d(T) */
static GEN
get_d0_d1(GEN dT, GEN fn)
{
  GEN EL = gel(fn, 1), x = dT, y = dT;
  long i, l = lg(EL);
  for(i=1;i<l;i++)
  {
    long parity = Z_lval(dT, EL[i]) & 1;
    x = parity ? diviuexact(x, EL[i]) : x;
    y = parity ? muliu(y, EL[i]) : y;
  }
  return mkvec2(sqrti(x), sqrti(y));  /* x and y are square */
}

/* return sorted kT={i_t[k] | 1<=k<=d}
*  {T_k(x) | k in kT} are all the different T_k(x) (1<=k<=d)
*/
static GEN
get_kT(GEN i_t, long d)
{
  long k;
  GEN x = cgetg(1+d, t_VECSMALL);
  for(k=1;k<=d;k++) x[k] = i_t[k];
  return vecsmall_uniq(x);
}

static GEN
get_kT_all(GEN GH, GEN i_t, long n, long d, long m)
{
  long i, j, k = 0;
  GEN x = const_vecsmall(d*m, 0);
  for(i=1;i<=m;i++) for(j=1;j<=d;j++)
  {
    x[++k] = i_t[Fl_mul(GH[i], j, n)];
  }
  return vecsmall_uniq(x);
}

static GEN
kT_from_kt(GEN gGH, GEN kt, GEN i_t, long n)
{
  GEN EL = gel(gGH, 1);
  long i, k = 0, lEL = lg(EL), lkt = lg(kt);
  GEN x = cgetg(lkt, t_VECSMALL);

  for(i=1;i<lEL;i++) x[++k] = i_t[EL[i]];
  for(i=1;i<lkt;i++) if(ugcd(kt[i], n)>1) x[++k] = kt[i];
  return vecsmall_uniq(vecsmall_shorten(x, k));
}

/* T is separable over Zp but not separable over Fp.
*  receive all roots mod p^s and return all roots mod p^(s+1) */
static GEN
ZpX_roots_nonsep(GEN T, GEN R0, GEN p, long s)
{
  long i, j, n = 0, lr = lg(R0);
  GEN ps = powiu(p, s), ps1 = mulii(ps, p), v = cgetg(lr, t_VEC), R;
  for(i=1;i<lr;i++)
  {
    GEN f = ZX_unscale_div(RgX_translate(T, gel(R0, i)), ps);
    (void)ZX_pvalrem(f, p, &f);
    GEN z = FpX_roots(f, p);
    gel(v, i) = z;
    n += lg(z)-1;
  }
  R = cgetg(n+1, t_VEC);n = 0;
  for(i=1;i<lr;i++)
  {
    GEN z = gel(v, i);long lz = lg(z);
    for(j=1;j<lz;j++)
      gel(R, ++n) = Fp_add(gel(R0, i), mulii(gel(z, j), ps), ps1);
  }
  return ZV_sort_uniq(R);
}

/* x : roots of T in Zp. r < n.
*  receive vec of x mod p^r and return vec of x mod p^n.
*  under the assumtion lg(v)-1==degpol(T), x is uniquely determined by
*  x mod p^r. Namely, x mod p^n is unique. */
static GEN
ZX_Zp_liftroots(GEN T, GEN v, GEN p, long r, long n)
{
  long i, l = lg(v);GEN R = cgetg(l, t_VEC);
  GEN pr = powiu(p, r), pn = powiu(p, n);
  for(i=1;i<l;i++)
  {
    GEN x = gel(v, i);
    GEN f = ZX_unscale_div(RgX_translate(T, x), pr);
    (void)ZX_pvalrem(f, p, &f);
    GEN y = FpX_roots(f, p);
    GEN z = (n==r+1) ? y : ZX_Zp_root(f, gel(y, 1), p, n-r);
    if(lg(y)!=2 || lg(z)!=2)
      pari_err(e_MISC,"ZX_Zp_liftroots: roots are not separable");
    gel(R, i) = Fp_add(x, mulii(gel(z, 1), pr), pn);
  }
  return R;
}

static GEN
set_R(GEN T, GEN F, GEN Rs, GEN p, long nf, long r, long s, long u)
{
  long i;
  GEN x, pr = powiu(p, r), prs = powiu(p, r+s), R = cgetg(1+nf, t_VEC), Rrs;
  Rrs = r ? ZX_Zp_liftroots(T, Rs, p, s, r+s) : Rs;
  x = gel(Rrs, 1);
  for(i=1;i<=nf;i++)
  {
    x = FpX_eval(F, x, prs);
    if(r) x = gel(Rrs, ZV_search(Rs, diviiexact(x, pr)));
    gel(R, i) = x;  /* R[i]=t_1^(g^i), t_1=Rrs[1], mod p^(r+s) */
  }
  if(r+s<u) R = ZX_Zp_liftroots(T, R, p, r+s, u);
  else if(r+s>u) R = FpV_red(R, powiu(p, u));
  return R;  /* mod p^u, accuracy for pol_newton */
}

/* 1+y+ ... +y^(el-1), y=x^(el^(e-1)) */
static GEN
RgX_polcyclo_el_e(ulong el, ulong e)
{
  long i;GEN x = cgetg(el+2, t_POL);
  x[1] = evalsigne(1) | evalvarn(0);
  for(i=0;i<el;i++) gel(x, 2+i) = gen_1;
  return (e>1) ? RgX_inflate(x, upowuu(el, e-1)) : x;
}

static GEN
Flx_polcyclo_el_e(ulong el, ulong e)
{
  GEN x = const_vecsmall(el+1, 1);
  return (e>1) ? Flx_inflate(x, upowuu(el, e-1)) : x;
}

/*
*  preparation for factoring polcyclo(el^e) mod p
*  f_0(x) : irred factor of polcyclo(el^e0) mod p
*  f_1(x)=f_0(x^(el^e1)) : irred factor of polcyclo(el^e) mod p
*
*  p^d0 = 1 (mod el^e0), p^d = 1 (mod el^e)
*
*  case el=2, 2^s || (p-1), s>=2
*  d=1 (1 <= e <= s), d=2^(e-s) (s < e)
*  e0=e, e1=0 if e <= s
*  e0=s, e1=e-s if s < e
*  d0=1
*
*  case el=2, 2^s || (p+1), s>=2
*  d=1 (e == 1), d=2 (2 <= e <= s), d=2^(e-s) ( s < e )
*  e0=e, e1=0 if e <= s+1
*  e0=s+1, e1=e-s-1 if s+1 < e
*  d0=1 if e==1,  d0=2 if e>1
*
*  case el>2, el^s || (p^d0-1)
*  d=d0 (1 <= e <= s), d=d0*el^(e-s) (s < e)
*  e0=e, e1=0 if e <= s
*  e0=s, e1=e-s if s < e
*  d0 is min d s.t. p^d=1 (mod el)
*
*  We do not need d. So d is not returned.
*/
static GEN
set_e0_e1(ulong el, ulong e, GEN p)
{
  ulong s, d0, e0, e1, f0, n, phin, g, up = (lgefint(p)==3)?p[2]:0;
#ifdef DEBUG
  ulong d;
#endif

  if(el==2)
  {
    ulong pmod4 = up ? up&3 : p[2]&3;
    if(pmod4==3)  /* p+1 = 0 (mod 4) */
    {
      s = up ? vals(up+1) : vali(addiu(p, 1));
#ifdef DEBUG
      if(e==1) d = 1;
      else if(e<=s) d = 2;
      else d = 1L<<(e-s);
#endif
      if(e<=s+1) {e0 = e;e1 = 0;}
      else {e0 = s+1;e1= e-s-1;}
      d0 = (e==1)?1:2;
    }
    else  /* p-1 = 0 (mod 4) */
    {
      s = up ? vals(up-1) : vali(subiu(p, 1));
#ifdef DEBUG
      d = (e<=s)?1:1L<<(e-s);
#endif
      if(e<=s) {e0 = e;e1 = 0;}
      else {e0 = s;e1= e-s;}
      d0 = 1;
    }
    phin = 1L<<(e0-1);
  }
  else  /* el is odd */
  {
    ulong pmodel = up ? up%el : umodiu(p, el);
    d0 = Fl_order(pmodel, el-1, el);
#ifdef DEBUG
    d = d0;
#endif
    s = Z_lval(subiu(powiu(p, d0), 1), el);
#ifdef DEBUG
    if(s<e) d *= upowuu(el, e-s);
#endif
    if(e<=s) {e0 = e;e1 = 0;}
    else {e0 = s;e1= e-s;}
    phin = (el-1)*upowuu(el, e0-1);
  }
  n = upowuu(el, e0);f0 = phin/d0;
  g = (el==2) ? 1 : pgener_Zl(el);
  return mkvecsmalln(7, n, e0, e1, phin, g, d0, f0);
}

/* return 1 if newton is fast, return 0 if gen is fast */
static long
use_newton(long d, long f)
{
  if(d > f) return 1;
  else if(d>100 && d>20+f) return 1;
  else if(d>200 && d>50+f) return 1;
  else if(d>300) return 1;
  return 0;
}

/* return 1 if newton_general is fast, return 0 otherwise */
static long
use_newton_general(long d, long f, long max_deg)
{
  if(max_deg==1) return 0;
  else if(f<=2) return 1;
  else if(max_deg<50) return 0;
  else if(f<=10) return 1;
  else if(max_deg<100) return 0;
  else if(f<=20) return 1;
  else if(max_deg<200) return 0;
  else if(f<=40) return 1;
  else if(max_deg<300) return 0;
  else if(f<=50) return 1;
  else if(d<200) return 0;
  else if(f<=70) return 1;
  else if(d<300) return 0;
  else if(f<=80) return 1;
  else if(6*max_deg < f*f) return 0;
  else return 1;
}

static void
debug_out(GEN fa, long n, long d, long nf, GEN p)
{
  GEN EL = gel(fa, 1), E = gel(fa, 2);
  long i, l = lg(EL)-1;
  err_printf("n=%lu=",n);
  for(i=1;i<=l;i++)
  {
    long el = EL[i], e = E[i];
    err_printf("%ld",el);
    if(e>1) err_printf("^%ld",e);
    if(i<l) err_printf("*");
  }
  err_printf(", p=%Ps, phi(%lu)=%lu*%lu\n", p, n, d, nf);
}

static GEN
gen_ascent(GEN fa, GEN p, long d, long f)
{
  GEN EL = gel(fa, 1), E = gel(fa, 2);
  long i, l = lg(EL), d0 = 1, f0 = 1, d1, f1, m0 = 0, m1 = 0, max_deg = 1;
  GEN D = cgetg(l, t_VECSMALL), F = cgetg(l, t_VECSMALL);
  GEN gen = const_vecsmall(MAX_DEG, 0);
  gen[MAX_DEG] = 1;

  if(l==2)  /* n is a prime power */
  {
    if(EL[1]==2 || use_newton(d, f)==0) gen[GENERAL] = 1;
    else gen[NEWTON_POWER] = 1;
    return gen;
  }
  if(f <= 2) gen[NEWTON_GENERAL] = 1;
  else if(d <= 10) gen[GENERAL] = 1;
  else if(f <= 10) gen[NEWTON_GENERAL] = 1;
  else if(d <= 20) gen[GENERAL] = 1;
  else if(f <= 20) gen[NEWTON_GENERAL] = 1;
  else if(d <= 30) gen[GENERAL] = 1;
  else if(f <= 30) gen[NEWTON_GENERAL] = 1;
  else if(d <= 50) gen[GENERAL] = 1;
  else if(f <= 40) gen[NEWTON_GENERAL] = 1;
  else if(d <= 100) gen[GENERAL] = 1;
  if(gen[GENERAL] || gen[NEWTON_GENERAL]) return gen;

  for(i=1;i<l;i++)
  {
    long x;
    long el = EL[i], e = E[i];
    long ni = upowuu(el, e), phini = (el==2)?(1<<(e-1)):(el-1)*upowuu(el, e-1);
    long di = Fl_order(umodiu(p, ni), phini, ni), fi = phini/di;
    D[i] = di;F[i] = fi;
    d0 *= di;f0 *= fi;
    x = ugcd(max_deg, di);max_deg = max_deg*di/x;
    if(x>1) gen[MAX_DEG] = max_deg*x;
    if (DEBUGLEVEL == 2) err_printf("(%ld,%ld), ",di,fi);
  }
  if (DEBUGLEVEL == 2) err_printf("(d0,f0)=(%ld,%ld)\n",d0,f0);
  max_deg = gen[MAX_DEG];
  if(use_newton_general(d, f, max_deg))  /* does not decompose n */
    {gen[NEWTON_GENERAL] = 1;return gen;}

  if(d <= 30 && d < max_deg) gen[GENERAL] = 1;
  if(max_deg <= 3*d) gen[GENERAL] = 0;
  else if(d <= 200) gen[GENERAL] = 1;
  else if(max_deg <= 10*d) gen[GENERAL] = 0;
  else if(d <= 500) gen[GENERAL] = 1;
  else if(max_deg <= 20*d) gen[GENERAL] = 0;
  else if(d <= 1000) gen[GENERAL] = 1;
  else gen[GENERAL] = 0;
  if(l<=3) return gen;  /* n has two factors */

  d0 = f0 = 1;  /* decompose n */
  for(i=1;i<l;i++)
  {
    long di = D[i], fi = F[i];
    long d = ulcm(d0, di), f = (d0*di*f0*fi)/d;
    d1 = d0*di;f1 = f0*fi;
    d0 = d;f0 = f;
    m0 += d1*d1*f1;
    if (DEBUGLEVEL == 2) err_printf("(%ld,%ld), ",d1,f1);
  }
  if (DEBUGLEVEL == 2) err_printf("(d0,f0)=(%ld,%ld)\n",d0,f0);
  d0 = f0 = 1;
  for(i=l-1;i>=1;i--)
  {
    long di = D[i], fi = F[i];
    long d = ulcm(d0, di), f = (d0*di*f0*fi)/d;
    d1 = d0*di;f1 = f0*fi;
    d0 = d;f0 = f;
    m1 += d1*d1*f1;
    if (DEBUGLEVEL == 2) err_printf("(%ld,%ld), ",d1,f1);
  }
  if (DEBUGLEVEL == 2) err_printf("(d0,f0)=(%ld,%ld)\n",d0,f0);
  if (DEBUGLEVEL == 2) err_printf("(m0,m1)=(%lu,%lu) %ld\n",m0,m1,m0<=m1);
  gen[ASCENT] = (m0<=m1);
  return gen;
}

/*  Data = [H, GH, i_t, d0, kT, [n, d, f, n_T, mitk]]
    Data2 = [vT, polcyclo_n, p, pr, pu, pru] */
static GEN
FpX_pol_newton_general(GEN Data, GEN Data2, GEN x)
{
  GEN i_t = gel(Data, 3), kT = gel(Data, 5), N = gel(Data, 6);
  long k, d = N[2], n_T = N[4], mitk = N[5];
  GEN vT = gel(Data2, 1), polcyclo_n = gel(Data2, 2), p = gel(Data2, 3);
  GEN pr = gel(Data2, 4), pu = gel(Data2, 5), pru = gel(Data2, 6);
  GEN S = cgetg(2+d, t_VEC), R = cgetg(1+mitk, t_VEC), P;

  for(k=1;k<=n_T;k++)
   gel(R, kT[k]) = diviiexact(FpX_eval(gel(vT, kT[k]), x, pru), pr);
  gel(S, 1) = utoi(d);
  for(k=1;k<=d;k++) gel(S, 1+k) = gel(R, i_t[k]);
  P = FpX_red(FpX_fromNewton(RgV_to_RgX(S, 0), pu), p);
  if(degpol(FpX_rem(polcyclo_n, P, p))>=0)
    pari_err(e_MISC,"FpX_pol_newton_general failed");
  return P;
}

/* n is any integer prime to p, but must be equal to the conductor
*  of the splitting field of p in Q(zeta_n).
*  GH=G/H={g_1, ... ,g_f} */
static GEN
FpX_factcyclo_newton_general(GEN GH, GEN fn, ulong n, GEN p, long d, long f, long m)
{
  pari_sp av = avma;
  long pmodn = umodiu(p, n);
  long i, k, n_T, mitk, r, s = 0, u = 1;
  GEN vT, kT, H, i_t, T, d0d1, Data, Data2, R, Rs, pr, pu, pru, pols;
  pari_timer ti;

#if DEBUGLEVEL==1
  pari_printf("(%ld,%ld,%ld)\n",n,d,f);
#endif
  if(m!=1) m = f;
  pols = cgetg(1+m, t_VEC);
  for(pu=p;cmpiu(pu,d)<=0;u++) pu =mulii(pu, p);  /* d<pu, pu=p^n */

  H = Fl_powers(pmodn, d-1, n); /* H=<p> */
  i_t = get_i_t(n, pmodn); /* i_t[1+i]=k ==> t_i=t_k */
  kT = get_kT(i_t, d);n_T = lg(kT)-1;mitk = kT[n_T];
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  T = galoissubcyclo(utoi(n), utoi(pmodn), 0, 0);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "galoissubcyclo");
  d0d1 = get_d0_d1(absi(RgX_disc(T)), fn); /* d0*T_k(x) is in Z[x] */
  Data=mkvecn(6, H, GH, i_t, d0d1, kT, mkvecsmalln(5, n, d, f, n_T, mitk));
  vT = get_vT(Data);
  r = RgXV_den_pval(vT, kT, p);
  Rs = FpX_roots(T, p); /* FpX_roots returns sorted roots */
  for(s=1;lg(Rs)!=f+1;s++) Rs = ZpX_roots_nonsep(T, Rs, p, s);
  if(r+u<s) pari_err(e_MISC,"T(x) is not separable mod p^(r+u)");
  /* R and vT are mod p^(r+u) */
  R = (r+u==s) ? Rs : ZX_Zp_liftroots(T, Rs, p, s, r+u);
  pr = powiu(p, r);pru = powiu(p, r+u); /* Usually, r=0, s=1, pr=1, pru=p */
  for(k=1;k<=n_T;k++)
  {
    long itk = kT[k];
    gel(vT, itk) = r ? RgX_to_FpX(RgX_Rg_mul(gel(vT, itk), pr), pru):
                        RgX_to_FpX(gel(vT, itk), pru);
  }
  GEN polcyclo_n = FpX_polcyclo(n, p);
  Data2 = mkvecn(6, vT, polcyclo_n, p, pr, pu, pru);
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  for(i=1;i<=m;i++)
    gel(pols, i) = FpX_pol_newton_general(Data, Data2, gel(R, i));
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "FpX_pol_newton_general");
  return gerepilecopy(av, pols);
}

/* Data = [T, vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs, [n, r, s, n_t,mitk]] */
static void
Fp_next_gen(long x, long i, GEN v_t_p, GEN t, GEN Data)
{
  GEN vT = gel(Data, 2), gGH = gel(Data, 3), Rs = gel(Data, 4);
  GEN Rrs = gel(Data, 5), i_t = gel(Data, 6);
  GEN pu = gel(Data, 9), pr = gel(Data, 10), prs = gel(Data, 11);
  GEN EL = gel(gGH, 1), E = gel(gGH, 2);
  long n = mael(Data, 12, 1), mitk = mael(Data, 12, 5);
  long r = mael(Data, 12, 2);
  long j, l = lg(EL);
  if(i>=l) return;
  for(j=0;j<E[i];j++)
  {
    if(j>0)
    { long itx = i_t[x];
      if(itx<=mitk)
      {
        t = FpX_eval(gel(vT, i_t[EL[i]]), t, prs); /* mod p^(r+s) */
        if(r) t = gel(Rrs, ZV_search(Rs, diviiexact(t, pr))); /* mod p^(r+s) */
        gel(v_t_p, itx) = Fp_red(t, pu); /* mod p^u, accuracy for newton */
      }
    }
    Fp_next_gen(x, i+1, v_t_p, t, Data);
    x = Fl_mul(x, EL[i], n);
  }
}

/* Data = [T, vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs, [n, r, s, n_t,mitk]] */
static GEN
Fp_mk_v_t_p(GEN Data)
{
  /* v_t_p[k]!=NULL ==> v_t_p[k]=t_k mod p^u */
  GEN Rs = gel(Data, 4), Rrs = gel(Data, 5);
  GEN pu = gel(Data, 9), pr = gel(Data, 10), prs = gel(Data, 11);
  GEN vT = gel(Data, 2), i_t = gel(Data, 6), kt = gel(Data, 7);
  long r = mael(Data, 12, 2), mitk = mael(Data, 12, 5);
  long k, n = mael(Data, 12, 1), n_t = mael(Data, 12, 4);
  GEN v_t_p = const_vec(mitk, gen_0);
  pari_timer ti;
  if (DEBUGLEVEL >= 6) timer_start(&ti);

  gel(v_t_p, 1) = Fp_red(gel(Rs, 1), pu); /* mod p^u, guaranteed u<=s */
  Fp_next_gen(1, 1, v_t_p, gel(Rrs, 1), Data);
  for(k=1;k<=n_t;k++)
  {
    long itk = i_t[kt[k]];
    GEN x;
    if(ugcd(n, itk)==1) continue;
    x= FpX_eval(gel(vT, itk), gel(Rrs, 1), prs);
    if(r) x = diviiexact(x, pr); /* mod p^s */
    gel(v_t_p, itk) = Fp_red(x, pu);
  }
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "Fp_mk_v_t_p");
  return v_t_p;
}

/*  Data = [v_t_p, i_t, polcyclo_n, p, pu, [n, d]] */
static GEN
FpX_pol_newton_general_new(GEN Data, long k)
{
  GEN v_t_p = gel(Data, 1), i_t = gel(Data, 2), polcyclo_n = gel(Data, 3);
  GEN p = gel(Data, 4), pu = gel(Data, 5);
  long i, n = mael(Data, 6, 1), d = mael(Data, 6, 2);
  GEN S = cgetg(2+d, t_VEC), P;

  gel(S, 1) = utoi(d);
  for(i=1;i<=d;i++) gel(S, 1+i) = gel(v_t_p, i_t[Fl_mul(k, i, n)]);
  P = FpX_red(FpX_fromNewton(RgV_to_RgX(S, 0), pu), p);
  if(degpol(FpX_rem(polcyclo_n, P, p))>=0)
    pari_err(e_MISC,"FpX_pol_newton_general failed");
  return P;
}

static GEN
newton_general_new_pre(GEN gGH, GEN GH, GEN fn, ulong n, GEN p, long d, long f, long m)
{
  pari_sp av = avma;
  long pmodn = umodiu(p, n);
  long k, n_t, n_T, mitk, miTk, r, s = 0, u = 1;
  GEN vT, kt, kT, H, i_t, T = NULL, d0d1, Data, Data2, Rs, Rrs;
  GEN pr, pu, prs, v_t_p;
  pari_timer ti;

  for(pu=p;cmpiu(pu,d)<=0;u++) pu =mulii(pu, p);  /* d<pu, pu=p^u */

  H = Fl_powers(pmodn, d-1, n); /* H=<p> */
  i_t = get_i_t(n, pmodn); /* i_t[1+i]=k ==> t_i=t_k */
  kt = get_kT_all(GH, i_t, n, d, m);n_t = lg(kt)-1;mitk = kt[n_t];
  kT = kT_from_kt(gGH, kt, i_t, n);n_T = lg(kT)-1;miTk = kT[n_T];
  if (DEBUGLEVEL == 2) pari_printf("kT=%Ps %ld elements\n",kT,n_T);

  if (DEBUGLEVEL >= 6) timer_start(&ti);
  T = galoissubcyclo(utoi(n), utoi(pmodn), 0, 0);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "galoissubcyclo");
  d0d1 = get_d0_d1(absi(RgX_disc(T)), fn); /* d0*T_k(x) is in Z[x] */
  Data=mkvecn(6, H, GH, i_t, d0d1, kT, mkvecsmalln(5, n, d, f, n_T, miTk));
  vT = get_vT_new(Data);
  r = RgXV_den_pval(vT, kT, p);
  Rs = FpX_roots(T, p); /* FpX_roots returns sorted roots */
  for(s=1;lg(Rs)!=f+1;s++) Rs = ZpX_roots_nonsep(T, Rs, p, s);
  if (DEBUGLEVEL == 2) pari_printf("(u,s,r)=(%ld,%ld,%ld)\n",u,s,r);
  if(s<u)
  {
    Rs = ZX_Zp_liftroots(T, Rs, p, s, u);
    s = u;
  }
  /* Rs : mod p^s, Rrs : mod p^(r+s), vT : mod p^(r+s) */
  Rrs = r ? ZX_Zp_liftroots(T, Rs, p, s, r+s) : Rs;
  pr = powiu(p, r);prs = powiu(p, r+s); /* Usually, r=0, s=1, pr=1, pru=p */
  for(k=1;k<=n_T;k++)
  {
    long itk = kT[k];
    gel(vT, itk) = r ? RgX_to_FpX(RgX_Rg_mul(gel(vT, itk), pr), prs):
                       RgX_to_FpX(gel(vT, itk), prs);
  }
  Data = mkvecn(12, T, vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs,
                     mkvecsmalln(5, n, r, s, n_t, mitk));
  v_t_p = Fp_mk_v_t_p(Data);
  if (DEBUGLEVEL == 2) pari_printf("v_t_p=%Ps\n",v_t_p);
  if(lgefint(pu)>3)
  {
    GEN polcyclo_n = FpX_polcyclo(n, p);
    Data2 = mkvecn(6, v_t_p, i_t, polcyclo_n, p, pu, mkvecsmall2(n, d));
  }
  else
  {
    ulong up = itou(p), upu = itou(pu);
    GEN polcyclo_n = Flx_polcyclo(n, up);
    v_t_p = ZV_to_nv(v_t_p);
    Data2 = mkvec4(v_t_p, i_t, polcyclo_n, mkvecsmall4(n, d, up, upu));
  }
  return gerepilecopy(av, Data2);
}

static GEN
FpX_factcyclo_newton_general_new(GEN gGH, GEN GH, GEN fn, ulong n, GEN p, long d, long f, long m)
{
  pari_sp av = avma;
  long i ;
  GEN Data, pols;
  pari_timer ti;

#if DEBUGLEVEL==1
  pari_printf("(%ld,%ld,%ld)\n",n,d,f);
#endif
  if(m!=1) m = f;
  pols = cgetg(1+m, t_VEC);
  Data = newton_general_new_pre(gGH, GH, fn, n, p, d, f, m);
if (DEBUGLEVEL >= 6) timer_start(&ti);
  for(i=1;i<=m;i++)
    gel(pols, i) = FpX_pol_newton_general_new(Data, GH[i]);
if (DEBUGLEVEL >= 6) timer_printf(&ti, "FpX_pol_newton_general_new");
  return gerepilecopy(av, pols);
}

/* return normalized z(-x) */
static GEN
FpX_1st_lift_2(GEN z, GEN p)
{
  long i, r = lg(z);
  GEN x = cgetg(r, t_POL);
  x[1] = evalsigne(1) | evalvarn(0);
  for(i=2;i<r;i++) gel(x, i) = (i&1) ? Fp_neg(gel(z, i), p) : gel(z, i);
  return (r&1) ? x : FpX_neg(x, p);
}

static GEN
FpX_1st_lift(GEN z, GEN p, ulong e, ulong el, GEN vP)
{
   GEN P, z2, z3;
   if(gel(vP, e)==NULL) gel(vP, e) = FpX_polcyclo(e, p);
   P = gel(vP, e);
   z2 = RgX_inflate(z, el);
   z3 = FpX_normalize(FpX_gcd(P, z2, p), p);
   return FpX_div(z2, z3, p);
}

static GEN
FpX_lift(GEN z, GEN p, ulong e, ulong el, ulong r, ulong s, GEN vP)
{
  if(s==0) z = (el==2) ? FpX_1st_lift_2(z, p) : FpX_1st_lift(z, p, e, el, vP);
  if(s>0) z = RgX_inflate(z, upowuu(el, r-s));
  else if(r>=2) z = RgX_inflate(z, upowuu(el, r-1));
  return z;
}

/* e is the conductor of the splitting field of p in Q(zeta_n) */
static GEN
FpX_conductor_lift(GEN z, GEN p, ulong n, ulong e, GEN vP)
{
  GEN fn = factoru(n), EL = gel(fn, 1), En = gel(fn, 2);
  long i, r = lg(EL), new_e = e;

  for(i=1;i<r;i++)
  {
    long el = EL[i], en = En[i], ee = u_lval(e, el);
    if(ee < en)
    {
      z = FpX_lift(z, p, new_e, el, en, ee, vP);
      new_e *= upowuu(el, en-ee);
    }
  }
  return z;
}

/* R0 is mod p^u, d < p^u */
static GEN
FpX_pol_newton(long j, GEN Data, GEN N, long d, long f, GEN p)
{
  pari_sp av = avma;
  long el = N[2], e = N[3];
  GEN R0 = gel(Data, 1), E = gel(Data, 2), D3 = gel(Data, 3);
  long i, u = D3[3];
  GEN S = cgetg(2+d, t_VEC), R = cgetg(1+f, t_VEC), pu = powiu(p, u), P;

  for(i=1;i<=f;i++) gel(R, i) = gel(R0, 1+(i+j)%f);
  gel(S, 1) = utoi(d);
  for(i=1;i<=d;i++) gel(S, 1+i) = gel(R, E[i]);
  P = FpX_red(FpX_fromNewton(RgV_to_RgX(S, 0), pu), p);
  if(degpol(FpX_rem(RgX_polcyclo_el_e(el, e), P, p))>=0)
    pari_err(e_MISC,"FpX_pol_newton: gausspol failed");
  return gerepilecopy(av, P);
}

/* Data = [T, F, Rs, [d, nf, g, r, s, u]], nf>1 */
static GEN
FpX_factcyclo_newton_pre(GEN Data, GEN N, GEN p, ulong m)
{
  pari_sp av = avma;
  GEN T = gel(Data, 1), F = gel(Data, 2), Rs = gel(Data, 3), D4 = gel(Data, 4);
  long d = D4[1], nf = D4[2], g = D4[3], r = D4[4], s = D4[5], u = D4[6];
  GEN pols, E, R, Data3;
  ulong i, n = N[1], pmodn = umodiu(p, n);
  pari_timer ti;

  if(m!=1) m = nf;
  pols = cgetg(1+m, t_VEC);
  E = set_E(pmodn, n, d, nf, g);
  R = set_R(T, F, Rs, p, nf, r, s, u);
  Data3 = mkvec3(R, E, mkvecsmall3(r, s, u));
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  for(i=1;i<=m;i++)
    gel(pols, i) = FpX_pol_newton(i, Data3, N, d, nf, p);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "FpX_pol_newton");
  return gerepilecopy(av, pols);
}

/*
*  gcd(n1,n2)=1, e = gcd(d1,d2).
*  phi(n1) = d1*nf1, phi(n2) = d2*nf2.
*  d = lcm(d1,d2) = d1*d2/e, nf = phi(n1)*phi(n2)/d = nf1*nf2*e.
*/
static GEN
FpX_factcyclo_lift(long n1, GEN v1, long n2, GEN v2, GEN p, long m)
{
  pari_sp av = avma;
  long d1 = degpol(gel(v1, 1)), lv1 = lg(v1), nf1 = eulerphiu(n1)/d1;
  long d2 = degpol(gel(v2, 1)), lv2 = lg(v2), nf2 = eulerphiu(n2)/d2;
  long e = ugcd(d1, d2), nf = nf1*nf2*e, need_factor = (e!=1);
  long i, j, k = 0;
  GEN z = NULL;
  pari_timer ti;

  if (DEBUGLEVEL >= 6) timer_start(&ti);
  if(m!=1) m = nf;
  GEN v = cgetg(1+m, t_VEC);
  if(m==1)
  {
    GEN x1 = gel(v1, 1), x2 = gel(v2, 1);
    z = FpX_gcd(RgX_inflate(x1, n2), RgX_inflate(x2, n1), p);
    z = FpX_normalize(z, p);  /* FpX_gcd sometimes returns non-monic */
    gel(v, 1) = (!need_factor)? z : gmael(FpX_factor(z, p), 1, 1);
  }
  else
  {
    for(i=1;i<lv1;i++) for(j=1;j<lv2;j++)
    {
      GEN x1 = gel(v1, i), x2 = gel(v2, j);
      z = FpX_gcd(RgX_inflate(x1, n2), RgX_inflate(x2, n1), p);
      z = FpX_normalize(z, p);  /* needed */
      if(!need_factor) gel(v, ++k) = z;
      else
      {
        GEN z1 = gel(FpX_factor(z, p), 1);
        long i, l = lg(z1);
        for(i=1;i<l;i++) gel(v, ++k) = gel(z1, i);
      }
    }
  }
  if (DEBUGLEVEL == 2)
    timer_printf(&ti, "FpX_factcyclo_lift (%ld,%ld)*(%ld,%ld)-->(%ld,%ld)-->(%ld,%ld)",
                     d1, nf1, d2, nf2, degpol(z), nf1*nf2, d1*d2/e, nf);
  return gerepilecopy(av, v);
}

/* n is any integer prime to p.
*  d>1 and f>1 */
static GEN
FpX_factcyclo_gen(GEN GH, ulong n, GEN p, long m)
{
  pari_sp av = avma;
  GEN fn = factoru(n), fa = zm_to_ZM(fn);
  GEN A, T, X, pd_n, v, pols;
  long i, j, pmodn = umodiu(p, n), phin = eulerphiu_fact(fn);
  long d = Fl_order(pmodn, phin, n), f = phin/d;

  if (DEBUGLEVEL == 2) err_printf("phi(%lu)=%lu*%lu\n", n, d, f);
  if(m!=1) m = f;
  if(m!=1 && GH==NULL)
  {
    GEN H = znstar_generate(n, mkvecsmall(pmodn));
    GH = znstar_cosets(n, phin, H); /* representatives of G/H */
  }

  pols = cgetg(1+m, t_VEC);
  v = cgetg(1+d, t_VEC);
  pd_n = diviuexact(subis(powiu(p, d), 1), n); /* (p^d-1)/n */
  T = init_Fq(p, d, 1);
  A = pol_x(1);  /* A is a generator of F_q, q=p^d */
  if (d == 1) A = FpX_rem(A, T, p);
  random_FpX(degpol(T), varn(T), p); /* skip 1st one */
  do X = FpXQ_pow(random_FpX(degpol(T), varn(T), p), pd_n, T, p);
  while(lg(X)<3 || equaliu(FpXQ_order(X, fa, T, p), n)==0); /* find zeta_n */

  if(m==1)
  {
    for(j=1;j<=d;j++)
    {
      gel(v, j) = pol_x(0);
      gmael(v, j, 2) = FpX_neg(X, p);
      if(j<d) X = FpXQ_pow(X, p, T, p);
    }
    gel(pols, 1) = ZXX_evalx0(FpXQXV_prod(v, T, p));
  }
  else
  {
    GEN vX = FpXQ_powers(X, n, T, p)+1;
    GEN vp = Fl_powers(pmodn, d, n);
    for(i=1;i<=m;i++)
    {
      for(j=1;j<=d;j++)
      {
        gel(v, j) = pol_x(0);
        gmael(v, j, 2) = FpX_neg(gel(vX, Fl_mul(GH[i], vp[j], n)), p);
      }
      gel(pols, i) = ZXX_evalx0(FpXQXV_prod(v, T, p));
    }
  }
  return gerepilecopy(av, pols);
}

/* n is an odd prime power prime to p and equal to the conductor
*  of the splitting field of p in Q(zeta_n). d>1 and nf>1 */
static GEN
FpX_factcyclo_newton_power(GEN N, GEN p, ulong m, long flag)
{
  pari_sp av = avma;
  long n = N[1], el = N[2], phin = N[4], g = N[5];
  GEN Rs, H, T = NULL, F = NULL, Data, pr, prs, pu;
  long pmodn = umodiu(p, n), pmodel = umodiu(p, el);
  long d = Fl_order(pmodel, el-1, el), nf = phin/d;
  long r, s = 0, u = 1;
  pari_timer ti;

  if (DEBUGLEVEL == 2)
    err_printf("Fpx_factcyclo_newton_power: phi(%ld)=%ld*%ld\n", n, d, nf);
  if(m!=1) m = nf;
  for(pu=p;cmpiu(pu,d)<=0;u++) pu = mulii(pu,p);  /* d<p^u, pu=p^u */
  H = Fl_powers(pmodn, d, n);

  if((flag&USE_GALOISSUBCYCLO)==0)
    T = galoissubcyclo(utoi(n), utoi(pmodn), 0, 0);
  if(flag&USE_GAUSSPOL)
    F = gausspol(T, H, N, p, d, nf, g);
  else if(flag&USE_GAUSSPOL_NEW)
    F = gausspol_new(T, H, N, p, d, nf, g);
  else if(flag&USE_GALOISPOL)
    F = galoispol(T, n, p, d, nf, g);
  if(flag&USE_GALOISSUBCYCLO)
  {
    if (DEBUGLEVEL >= 6) timer_start(&ti);
    GEN G = galoissubcyclo(utoi(n), utoi(pmodn), 3, 0);
    if (DEBUGLEVEL >= 6) timer_printf(&ti, "galoissubcyclo");
    T = gel(G, 1);
    F = galoispol_new(G, n, p, d, nf, g);
  }
  r = RgX_den_pval(F, p);
  Rs = FpX_roots(T, p); /* FpX_roots returns sorted roots */
  for(s=1;lg(Rs)!=nf+1;s++) Rs = ZpX_roots_nonsep(T, Rs, p, s);
  pr = powiu(p, r);prs = powiu(p, r+s); /* Usually, r=0, s=1, pr=1, prs=p */
  F = r ? RgX_to_FpX(RgX_Rg_mul(F, pr), prs) : RgX_to_FpX(F, prs);
#ifdef DEBUG
  err_printf("FpX_factcyclo_newton_power:(r,s)=(%ld,%ld)\n",r,s);
#endif
  Data = mkvec4(T, F, Rs, mkvecsmalln(6, d, nf, g, r, s, u));
  return gerepilecopy(av, FpX_factcyclo_newton_pre(Data, N, p, m));
}

static GEN
FpX_split(ulong n, GEN p, long f, long m)
{
  pari_sp av = avma;
  long i;
  GEN v = cgetg(1+m, t_VEC);
  GEN C = (m==1) ? const_vecsmall(1, 1) : znstar_0(n, f); /* (Z/nZ)^* */
  GEN x = Fp_pow(pgener_Fp(p), diviuexact(subiu(p, 1), n), p);
  GEN vx = Fp_powers(x, (m==1)?1:n, p)+1;
  for(i=1;i<=m;i++)
  {
    gel(v, i) = pol_x(0);
    gmael(v, i, 2) = Fp_neg(gel(vx, C[i]), p);
  }
  return gerepilecopy(av, v);
}

/* n is a prime power prime to p. n is not necessarily equal to the
*  conductor of the splitting field of p in Q(zeta_n). */
static GEN
FpX_factcyclo_prime_power(long el, long e, GEN p, long m, long flag)
{
  pari_sp av = avma;
  GEN z = set_e0_e1(el, e, p), v;
  long n = z[1], e0 = z[2], e1 = z[3], phin = z[4], g = z[5];
  long d = z[6], f = z[7]; /* d and f for n=el^e0 */

  if(f==1) v = mkvec(FpX_polcyclo(n, p));
  else if(d==1) v = FpX_split(n, p, f, (m==1)?1:f);
  else if(el==2) v = FpX_factcyclo_gen(NULL, n, p, m); /* d==2 in this case */
  else
  {
    GEN N = mkvecsmall5(n, el, e0, phin, g);
    long x = use_newton(d,f);
    if(flag&USE_FACT_CHOOSE)
      v = x ? FpX_factcyclo_newton_power(N, p, m, flag) :
              FpX_factcyclo_gen(NULL, n, p, m);
    else if(flag&USE_FACT_GEN)
      v = FpX_factcyclo_gen(NULL, n, p, m);
    else /* USE_FACT_POWER */
      v = FpX_factcyclo_newton_power(N, p, m, flag);
  }
  if(e1)
  {
    long i, l = lg(v), ele1 = upowuu(el, e1);
    for(i=1;i<l;i++) gel(v, i) = RgX_inflate(gel(v, i), ele1);
  }
  return gerepilecopy(av, v);
}

static GEN
FpX_factcyclo_fact(ulong n, GEN p, ulong m, long flag, GEN gen)
{
  pari_sp av = avma;
  GEN fa = factoru(n), EL = gel(fa, 1), E = gel(fa, 2), v1, v2;
  long l = lg(EL), i, n1, n2;
  long ascent = gen[ASCENT];

  n1 = ascent ? upowuu(EL[1], E[1]):upowuu(EL[l-1], E[l-1]);
  v1 = ascent ? FpX_factcyclo_prime_power(EL[1], E[1], p, m, flag)
              : FpX_factcyclo_prime_power(EL[l-1], E[l-1], p, m, flag);
  for(i=2;i<l;i++)
  {
    n2 = ascent ? upowuu(EL[i], E[i]):upowuu(EL[l-i], E[l-i]);
    v2 = ascent ? FpX_factcyclo_prime_power(EL[i], E[i], p, m, flag)
                : FpX_factcyclo_prime_power(EL[l-i], E[l-i], p, m, flag);
    v1 = FpX_factcyclo_lift(n1, v1, n2, v2, p, m);
    n1 *= n2;
  }
  return gerepilecopy(av, v1);
}

static GEN
Flv_FlvV_factorback(GEN g, GEN x, ulong q)
{ pari_APPLY_ulong(Flv_factorback(g, gel(x,i), q)) }

/* return the structure and the generators of G/H.
*  G=(Z/nZ)^, H=<p> */
static GEN
get_GH_gen(long n, long pmodn)
{
  GEN H = znstar_generate(n, mkvecsmall(pmodn)), gH = gel(H, 1);
  GEN G = znstar0(utoipos(n), 1), cycG = znstar_get_cyc(G);
  long i, lgH = lg(gH);
  GEN P = cgetg(lgH, t_MAT), U, Ui, GHgen;

  for (i = 1; i < lgH; i++) gel(P, i) = Zideallog(G, utoi(gH[i]));
  GEN cycGH = ZV_to_nv(ZM_snf_group(hnfmodid(P, cycG), &U, &Ui));
  long expG = itou(gel(cycG, 1));
  GEN gG = ZV_to_Flv(znstar_get_gen(G), n);
  GEN gGH = Flv_FlvV_factorback(gG, ZM_to_Flm(Ui, expG), n);
  GHgen = mkvec2(gGH, cycGH);
  if (DEBUGLEVEL >= 6)
    pari_printf("G(K/Q)=%Ps gen=%Ps\n", zv_to_ZV(cycGH), zv_to_ZV(gGH));
  return GHgen;
}

static GEN
FpX_factcyclo_just_conductor(ulong n, GEN p, ulong m, long flag)
{
  GEN fn = factoru(n), EL = gel(fn, 1), E = gel(fn, 2);
  long phin = eulerphiu_fact(fn), pmodn = umodiu(p, n);
  long d = Fl_order(pmodn, phin, n), f = phin/d;
  GEN H = znstar_generate(n, mkvecsmall(pmodn));
  GEN GH = znstar_cosets(n, phin, H); /* representatives of G/H */
  GEN GHgen = NULL; /* gen and order of G/H */
  GEN gen = gen_ascent(fn, p, d, f);

  if(lg(EL)>2) GHgen = get_GH_gen(n, pmodn);  /* n is not prime power */
#if DEBUGLEVEL==1
  pari_printf("gen=%Ps\n",gen);
#endif
  if(d==1) /* may occur. f==1 is already handled in FpX_factcyclo */
    return FpX_split(n, p, f, m);
  else if(flag&USE_GEN)
    return FpX_factcyclo_gen(GH, n, p, m);
  else if(flag&USE_FACT)
    return FpX_factcyclo_fact(n, p, m, flag, gen);
  else if(flag&USE_NEWTON_GENERAL)
    return FpX_factcyclo_newton_general(GH, fn, n, p, d, f, m);
  else if(flag&USE_NEWTON_GENERAL_NEW)
    return FpX_factcyclo_newton_general_new(GHgen, GH, fn, n, p, d, f, m);

  if(gen[GENERAL])
    return FpX_factcyclo_gen(GH, n, p, m);
  else if(gen[NEWTON_POWER])
    return FpX_factcyclo_prime_power(EL[1], E[1], p, m, flag);
  else if(gen[NEWTON_GENERAL])
    return FpX_factcyclo_newton_general(GH, fn, n, p, d, f, m);
  else
    return FpX_factcyclo_fact(n, p, m, flag, gen);
}

GEN
FpX_factcyclo(ulong n, GEN p, ulong m, ulong flag)
{
  pari_sp av = avma;
  GEN fa = factoru(n), z;
  long phin = eulerphiu_fact(fa), pmodn = umodiu(p, n);
  long d = Fl_order(pmodn, phin, n), f = phin/d, fK;

#if DEBUGLEVEL==1
  pari_printf("(n,d,f)=(%ld,%ld,%ld) --> ",n,d,f);
#endif
  if (DEBUGLEVEL == 2) debug_out(fa, n, d, f, p);
  if(m != 1) m = f;
  if(f == 1)
    {GEN P = polcyclo(n, 0);retmkvec(FpX_red(P, p));}
  else if(d == 1)  /* p=1 (mod n), zeta_n in Z_p */
    return FpX_split(n, p, f, m);
  fK = znstar_conductor(znstar_generate(n, mkvecsmall(pmodn)));
  z = FpX_factcyclo_just_conductor(fK, p, m, flag);
  if(n>fK)
  {
    long i;
    GEN vP = const_vec(n, NULL);
    for(i=1;i<=m;i++) gel(z, i) = FpX_conductor_lift(gel(z, i), p, n, fK, vP);
  }
  return gerepilecopy(av, z);
}

/*  Data = [H, GH, i_t, d0, kT, [n, d, f, n_T, mitk]]
*   Data2 = [vT, polcyclo_n, [p, pr, pu, pru]] */
static GEN
Flx_pol_newton_general(GEN Data, GEN Data2, ulong x)
{
  GEN i_t = gel(Data, 3), kT = gel(Data, 5);
  GEN N = gel(Data, 6), N2 = gel(Data2, 3);
  long k, d = N[2], n_T = N[4], mitk = N[5];
  GEN vT = gel(Data2, 1), polcyclo_n = gel(Data2, 2);
  long p = N2[1], pr = N2[2], pu = N2[3], pru = N2[4];
  GEN S = cgetg(2+d, t_VECSMALL), R = cgetg(1+mitk, t_VECSMALL), P;

  for(k=1;k<=n_T;k++) R[kT[k]] = Flx_eval(gel(vT, kT[k]), x, pru)/pr;
  S[1] = d;
  for(k=1;k<=d;k++) S[1+k] = R[i_t[k]];
  P = Flx_red(Flx_fromNewton(Flv_to_Flx(S, 0), pu), p);
  if(degpol(Flx_rem(polcyclo_n, P, p))>=0)
    pari_err(e_MISC,"Flx_pol_newton_general failed");
  return P;
}

/* n is any integer prime to p, but must be equal to the conductor
*  of the splitting field of p in Q(zeta_n).
*  GH=G/H={g_1, ... ,g_f} */
static GEN
Flx_factcyclo_newton_general(GEN gGH, GEN GH, GEN fn, ulong n, ulong up, long d, long f, long m)
{
  pari_sp av = avma;
  GEN p = utoi(up);
  long pmodn = up%n;
  long i, k, n_T, mitk, r, s = 0, u = 1;
  GEN vT, kT, H, i_t, T, d0d1, Data, Data2, R, Rs, pr, pu, pru, pols;
  pari_timer ti;

#if DEBUGLEVEL==1
  pari_printf("(%ld,%ld,%ld)\n",n,d,f);
#endif
  if(m!=1) m = f;
  pols = cgetg(1+m, t_VEC);
  for(pu=p;cmpiu(pu,d)<=0;u++) pu =muliu(pu, up);  /* d<pu, pu=p^u */

  H = Fl_powers(pmodn, d-1, n); /* H=<p> */
  i_t = get_i_t(n, pmodn); /* i_t[1+i]=k ==> t_i=t_k */
  kT = get_kT(i_t, d);n_T = lg(kT)-1;mitk = kT[n_T];
  if (DEBUGLEVEL == 2) pari_printf("GH=%Ps\nkT=%Ps %ld elements\n",GH,kT,n_T);
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  T = galoissubcyclo(utoi(n), utoi(pmodn), 0, 0);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "galoissubcyclo");
  d0d1 = get_d0_d1(absi(RgX_disc(T)), fn); /* d0*T_k(x) is in Z[x] */
  Data=mkvecn(6, H, GH, i_t, d0d1, kT, mkvecsmalln(5, n, d, f, n_T, mitk));
  vT = get_vT(Data);
  r = RgXV_den_pval(vT, kT, p);
  Rs = FpX_roots(T, p); /* FpX_roots returns sorted roots */
  for(s=1;lg(Rs)!=f+1;s++) Rs = ZpX_roots_nonsep(T, Rs, p, s);
  if(r+u<s) pari_err(e_MISC,"T(x) is not separable mod p^(r+u)");
  /* R and vT are mod p^(r+u) */
  R = (r+u==s) ? Rs : ZX_Zp_liftroots(T, Rs, p, s, r+u);
  pr = powiu(p, r);pru = powiu(p, r+u); /* Usually, r=0, s=1, pr=1, pru=p */
  if(lgefint(pru)>3)  /* ULONG_MAX < p^(r+u), probably not occur */
  {
    for(k=1;k<=n_T;k++)
    {
      long itk = kT[k];
      gel(vT, itk) = r ? RgX_to_FpX(RgX_Rg_mul(gel(vT, itk), pr), pru):
                         RgX_to_FpX(gel(vT, itk), pru);
    }
    GEN polcyclo_n = FpX_polcyclo(n, p);
    Data2 = mkvecn(6, vT, polcyclo_n, p, pr, pu, pru);
    for(i=1;i<=m;i++)
      gel(pols, i) = ZX_to_nx(FpX_pol_newton_general(Data, Data2, gel(R, i)));
    return gerepilecopy(av, pols);
  }
  else
  {
    ulong upr = itou(pr), upru = itou(pru), upu = itou(pu);
    for(k=1;k<=n_T;k++)
    {
      long itk = kT[k];
      gel(vT, itk) = r ? RgX_to_Flx(RgX_muls(gel(vT, itk), upr), upru):
                         RgX_to_Flx(gel(vT, itk), upru);
    }
    GEN polcyclo_n = Flx_polcyclo(n, up);
    Data2 = mkvec3(vT, polcyclo_n, mkvecsmall4(up, upr, upu, upru));
    R = ZV_to_nv(R);
if (DEBUGLEVEL >= 6) timer_start(&ti);
    for(i=1;i<=m;i++)
      gel(pols, i) = Flx_pol_newton_general(Data, Data2, R[i]);
if (DEBUGLEVEL >= 6) timer_printf(&ti, "Flx_pol_newton_general");
    return gerepilecopy(av, pols);
  }
}

/*  Data = [v_t_p, i_t, polcyclo_n, [n, d, p, pu]] */
static GEN
Flx_pol_newton_general_new(GEN Data, long k)
{
  GEN v_t_p = gel(Data, 1), i_t = gel(Data, 2), polcyclo_n = gel(Data, 3);
  long n = mael(Data, 4, 1), d = mael(Data, 4, 2);
  long p = mael(Data, 4, 3), pu = mael(Data, 4, 4), i;
  GEN S = cgetg(2+d, t_VECSMALL), P;

  S[1] = d;
  for(i=1;i<=d;i++) S[1+i] = v_t_p[i_t[Fl_mul(k, i, n)]];
  P = Flx_red(Flx_fromNewton(Flv_to_Flx(S, 0), pu), p);
  if(degpol(Flx_rem(polcyclo_n, P, p))>=0)
    pari_err(e_MISC,"Flx_pol_newton_general failed");
  return P;
}

static GEN
Flx_factcyclo_newton_general_new(GEN gGH, GEN GH, GEN fn, ulong n, ulong up, long d, long f, long m)
{
  pari_sp av = avma;
  GEN p = utoi(up), Data, pu, pols;
  long i, u;
  pari_timer ti;

#if DEBUGLEVEL==1
  pari_printf("(%ld,%ld,%ld)\n",n,d,f);
#endif
  if(m!=1) m = f;
  pols = cgetg(1+m, t_VEC);
  for(pu=p;cmpiu(pu,d)<=0;u++) pu =muliu(pu, up);  /* d<pu, pu=p^u */
  Data = newton_general_new_pre(gGH, GH, fn, n, p, d, f, m);

  if(lgefint(pu)>3)  /* ULONG_MAX < p^u, probably not occur */
  {
    for(i=1;i<=m;i++)
      gel(pols, i) = ZX_to_nx(FpX_pol_newton_general_new(Data, GH[i]));
    return gerepilecopy(av, pols);
  }
  else
  {
if (DEBUGLEVEL >= 6) timer_start(&ti);
    for(i=1;i<=m;i++)
      gel(pols, i) = Flx_pol_newton_general_new(Data, GH[i]);
if (DEBUGLEVEL >= 6) timer_printf(&ti, "Flx_pol_newton_general_new");
    return gerepilecopy(av, pols);
  }
}

/* return normalized z(-x) */
static GEN
Flx_1st_lift_2(GEN z, ulong p)
{
  long i, r = lg(z);
  GEN x = cgetg(r, t_VECSMALL);
  for(i=2;i<r;i++) x[i] = (i&1) ? Fl_neg(z[i], p) : z[i];
  return (r&1) ? x : Flx_neg(x, p);
}

/* el does not divides e.
*  construct Phi_{e*el}(x) from Phi_e(x). */
static GEN
Flx_1st_lift(GEN z, ulong p, ulong e, ulong el, GEN vP)
{
   GEN P, z2, z3;
   if(gel(vP, e)==NULL) gel(vP, e) = Flx_polcyclo(e, p);
   P = gel(vP, e);
   z2 = Flx_inflate(z, el);
   z3 = Flx_normalize(Flx_gcd(P, z2, p), p);
   return Flx_div(z2, z3, p);
}

static GEN
Flx_lift(GEN z, ulong p, ulong e, ulong el, ulong r, ulong s, GEN vP)
{
  if(s==0) z = (el==2) ? Flx_1st_lift_2(z, p) : Flx_1st_lift(z, p, e, el, vP);
  if(s>0) z = Flx_inflate(z, upowuu(el, r-s));
  else if(r>=2) z = Flx_inflate(z, upowuu(el, r-1));
  return z;
}

/* e is the conductor of the splitting field of p in Q(zeta_n) */
static GEN
Flx_conductor_lift(GEN z, ulong p, ulong n, ulong e, GEN vP)
{
  GEN fn = factoru(n), EL = gel(fn, 1), En = gel(fn, 2);
  long i, r = lg(EL), new_e = e;

  for(i=1;i<r;i++)
  {
    long el = EL[i], en = En[i], ee = u_lval(e, el);
    if(ee < en)
    {
      z = Flx_lift(z, p, new_e, el, en, ee, vP);
      new_e *= upowuu(el, en-ee);
    }
  }
  return z;
}

/* R0 is mod p^u, d < p^u */
static GEN
Flx_pol_newton(long j, GEN Data, GEN N, long d, long f, ulong p)
{
  pari_sp av = avma;
  long el = N[2], e = N[3];
  GEN R0 = gel(Data, 1), E = gel(Data, 2), D3 = gel(Data, 3);
  ulong i, u = D3[3], pu = upowuu(p, u);
  GEN S = cgetg(2+d, t_VECSMALL), R = cgetg(1+f, t_VECSMALL), P;

  for(i=1;i<=f;i++) R[i] = R0[1+(i+j)%f];
  S[1] = d;
  for(i=1;i<=d;i++) S[1+i] = R[E[i]];
  P = Flx_red(Flx_fromNewton(Flv_to_Flx(S, 0), pu), p);
  if(degpol(Flx_rem(Flx_polcyclo_el_e(el, e), P, p))>=0)
    pari_err(e_MISC,"Flx_pol_newton: gausspol failed");
  return gerepilecopy(av, P);
}

/* Data = [T, F, Rs, [d, nf, g, r, s, u]], nf>1 */
static GEN
Flx_factcyclo_newton_pre(GEN Data, GEN N, ulong p, ulong m)
{
  pari_sp av = avma;
  GEN T = gel(Data, 1), F = gel(Data, 2), Rs = gel(Data, 3), D4 = gel(Data, 4);
  long d = D4[1], nf = D4[2], g = D4[3], r = D4[4], s = D4[5], u = D4[6];
  GEN pols, E, R, p0 = utoi(p), Data3;
  ulong i, n = N[1], pmodn = p%n;
  pari_timer ti;

  if(m!=1) m = nf;
  pols = cgetg(1+m, t_VEC);
  E = set_E(pmodn, n, d, nf, g);
  R = set_R(T, F, Rs, p0, nf, r, s, u);
  R = ZV_to_nv(R);
  Data3 = mkvec3(R, E, mkvecsmall3(r, s, u));
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  for(i=1;i<=m;i++)
    gel(pols, i) = Flx_pol_newton(i, Data3, N, d, nf, p);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "Flx_pol_newton");
  return gerepilecopy(av, pols);
}

/*
*  gcd(n1,n2)=1, e = gcd(d1,d2).
*  phi(n1) = d1*nf1, phi(n2) = d2*nf2.
*  d = lcm(d1,d2) = d1*d2/e, nf = phi(n1)*phi(n2)/d = nf1*nf2*e.
*/
static GEN
Flx_factcyclo_lift(long n1, GEN v1, long n2, GEN v2, long p, long m)
{
  pari_sp av = avma;
  long d1 = degpol(gel(v1, 1)), lv1 = lg(v1), nf1 = eulerphiu(n1)/d1;
  long d2 = degpol(gel(v2, 1)), lv2 = lg(v2), nf2 = eulerphiu(n2)/d2;
  long e = ugcd(d1, d2), nf = nf1*nf2*e, need_factor = (e!=1);
  long i, j, k = 0;
  GEN z = NULL;
  pari_timer ti;

  if (DEBUGLEVEL >= 6) timer_start(&ti);
  if(m!=1) m = nf;
  GEN v = cgetg(1+m, t_VEC);
  if(m==1)
  {
    GEN x1 = gel(v1, 1), x2 = gel(v2, 1);
    GEN z = Flx_gcd(Flx_inflate(x1, n2), Flx_inflate(x2, n1), p);
    z = Flx_normalize(z, p);  /* Flx_gcd sometimes returns non-monic */
    gel(v, 1) = (!need_factor)? z : gmael(Flx_factor(z, p), 1, 1);
  }
  else
  {
    for(i=1;i<lv1;i++) for(j=1;j<lv2;j++)
    {
      GEN x1 = gel(v1, i), x2 = gel(v2, j);
      z = Flx_gcd(Flx_inflate(x1, n2), Flx_inflate(x2, n1), p);
      z = Flx_normalize(z, p);  /* needed */
      if(!need_factor) gel(v, ++k) = z;
      else
      {
        GEN z1 = gel(Flx_factor(z, p), 1);
        long i, l = lg(z1);
        for(i=1;i<l;i++) gel(v, ++k) = gel(z1, i);
      }
    }
  }
  if (DEBUGLEVEL == 2)
    timer_printf(&ti, "Flx_factcyclo_lift (%ld,%ld)*(%ld,%ld)-->(%ld,%ld)-->(%ld,%ld)",
                     d1, nf1, d2, nf2, degpol(z), nf1*nf2, d1*d2/e, nf);
  return gerepilecopy(av, v);
}

/* factor polcyclo(n) mod p based on an idea of Bill Allombert.
*  d>1 and nf>1 */
static GEN
Flx_factcyclo_gen(GEN GH, ulong n, ulong p, ulong m)
{
  pari_sp av = avma;
  GEN fu = factoru(n), fa = zm_to_ZM(fu), p0 = utoi(p);
  GEN T, X, pd_n, v, pols;
  long i, j, pmodn = p%n, phin = eulerphiu_fact(fu);
  long d = Fl_order(pmodn, phin, n), nf = phin/d;
  pari_timer ti;

  if (DEBUGLEVEL == 2) err_printf("phi(%ld)=%ld*%ld\n", n, d, nf);
  if(m!=1) m = nf;
  if(m!=1 && GH==NULL)
  {
    GEN H = znstar_generate(n, mkvecsmall(pmodn));
    GH = znstar_cosets(n, phin, H); /* representatives of G/H */
  }

  pols = cgetg(1+m, t_VEC);
  v = cgetg(1+d, t_VEC);
  pd_n = diviuexact(subis(powiu(p0, d), 1), n); /* (p^d-1)/n */
  T = ZX_to_Flx(init_Fq(p0, d, evalvarn(1)), p);
  random_Flx(degpol(T), T[1], p);  /* skip 1st one */
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  do X = Flxq_pow(random_Flx(degpol(T), T[1], p), pd_n, T, p);
  while(lg(X)<3 || equaliu(Flxq_order(X, fa, T, p), n)==0); /* find zeta_n */
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "find X");

  if(m==1)
  {
    for(j=1;j<=d;j++)
    {
      gel(v, j) = polx_FlxX(0, 1);
      gmael(v, j, 2) = Flx_neg(X, p);
      if(j<d) X = Flxq_powu(X, p, T, p);
    }
    gel(pols, 1) = FlxX_to_Flx(FlxqXV_prod(v, T, p));
  }
  else
  {
    GEN vX = Flxq_powers(X, n, T, p)+1;
    GEN vp = Fl_powers(pmodn, d, n);
    for(i=1;i<=m;i++)
    {
      for(j=1;j<=d;j++)
      {
        gel(v, j) = polx_FlxX(0, 1);
        gmael(v, j, 2) = Flx_neg(gel(vX, Fl_mul(GH[i], vp[j], n)), p);
      }
      gel(pols, i) = FlxX_to_Flx(FlxqXV_prod(v, T, p));
    }
  }
  return gerepilecopy(av, pols);
}

/*
*  factor polcyclo(n) mod p using Gaussian period
*  n = el^e, p^d=1 (mod el) with d | (el-1) and p^d=1 (mod n)
*  d>1 and nf>1
*/
static GEN
Flx_factcyclo_newton_power(GEN N, ulong p, ulong m, long flag)
{
  pari_sp av = avma;
  long n = N[1], el = N[2], phin = N[4], g = N[5];
  GEN Rs, H, T = NULL, F = NULL, Data, pr, prs, pu, p0 = utoi(p);
  long pmodn = p%n, pmodel = p%el;
  long d = Fl_order(pmodel, el-1, el), nf = phin/d;
  long r, s = 0, u = 1;
  pari_timer ti;

  /*
  *  n=el^e, e0<=e, phin=phi(el^e0),
  *  order of p in (Z/el)^* = order of p in (Z/el^e0)^*
  */
  if (DEBUGLEVEL == 2)
    err_printf("Flx_factcyclo_newton_power: phi(%ld)=%ld*%ld\n", n, d, nf);
  if(m!=1) m = nf;
  for(pu=p0;cmpiu(pu,d)<=0;u++) pu = muliu(pu,p);  /* d<p^u, pu=p^u */
  H = Fl_powers(pmodn, d, n);

  if((flag&USE_GALOISSUBCYCLO)==0)
    T = galoissubcyclo(utoi(n), utoi(pmodn), 0, 0);
  if(flag&USE_GAUSSPOL)
    F = gausspol(T, H, N, p0, d, nf, g);
  else if(flag&USE_GAUSSPOL_NEW)
    F = gausspol_new(T, H, N, p0, d, nf, g);
  else if(flag&USE_GALOISPOL)
    F = galoispol(T, n, p0, d, nf, g);
  else if(flag&USE_GALOISSUBCYCLO)
  {
    if (DEBUGLEVEL >= 6) timer_start(&ti);
    GEN G = galoissubcyclo(utoi(n), utoi(pmodn), 3, 0);
    if (DEBUGLEVEL >= 6) timer_printf(&ti, "galoissubcyclo");
    T = gel(G, 1);
    F = galoispol_new(G, n, p0, d, nf, g);
  }
  else /* flag==0 */
    F = gausspol(T, H, N, p0, d, nf, g);
  r = RgX_den_pval(F, p0);
  Rs = FpX_roots(T, p0); /* FpX_roots returns sorted roots */
  for(s=1;lg(Rs)!=nf+1;s++) Rs = ZpX_roots_nonsep(T, Rs, p0, s);
  pr = powuu(p, r);prs = powuu(p, r+s); /* Usually, r=0, s=1, pr=1, prs=p */
  F = r ? RgX_to_FpX(RgX_Rg_mul(F, pr), prs) : RgX_to_FpX(F, prs);
#ifdef DEBUG
  err_printf("Flx_factcyclo_newton_power:(r,s)=(%ld,%ld)\n",r,s);
#endif
  if(lgefint(pu)>3)  /* ULONG_MAX < p^u, probably not occur */
  {
    GEN Data = mkvec4(T, F, Rs, mkvecsmalln(6, d, nf, g, r, s, u));
    GEN z = FpX_factcyclo_newton_pre(Data, N, p0, m);
    long i, l = lg(z);GEN pols = cgetg(l, t_VEC);
    for(i=1;i<l;i++) gel(pols, i) = ZX_to_nx(gel(z, i));
    return gerepilecopy(av, pols);
  }

  Data = mkvec4(T, F, Rs, mkvecsmalln(6, d, nf, g, r, s, u));
  return gerepilecopy(av, Flx_factcyclo_newton_pre(Data, N, p, m));
}

/* p=1 (mod n). If m!=1, then m=phi(n) */
static GEN
Flx_split(ulong n, ulong p, ulong f, ulong m)
{
  pari_sp av = avma;
  long i;
  GEN v = cgetg(1+m, t_VEC);
  GEN C = (m==1) ? const_vecsmall(1, 1) : znstar_0(n, f); /* (Z/nZ)^* */
  /*
  long x = Fl_powu(pgener_Fl(p), (p-1)/n, p);
  */
  ulong z_n = rootsof1_Fl(n, p);
  GEN vx = Fl_powers(z_n, (m==1)?1:n, p)+1;
  for(i=1;i<=m;i++)
  {
    gel(v, i) = polx_Flx(0);
    mael(v, i, 2) = Fl_neg(vx[C[i]], p);
  }
  return gerepilecopy(av, v);
}

/* d==1 or f==1 occurs */
static GEN
Flx_factcyclo_prime_power(long el, long e, long p, long m, long flag)
{
  pari_sp av = avma;
  GEN z = set_e0_e1(el, e, utoi(p)), v;
  long n = z[1], e0 = z[2], e1 = z[3], phin = z[4], g = z[5];
  long d = z[6], f = z[7]; /* d and f for n=el^e0 */

  if(f==1) v = mkvec(Flx_polcyclo(n, p));
  else if(d==1) v = Flx_split(n, p, f, (m==1)?1:f);
  else if(el==2) v = Flx_factcyclo_gen(NULL, n, p, m); /* d==2 in this case */
  else
  {
    GEN N = mkvecsmall5(n, el, e0, phin, g);
    long x = use_newton(d, f);
    if(flag&USE_FACT_CHOOSE)
      v = x ? Flx_factcyclo_newton_power(N, p, m, flag) :
              Flx_factcyclo_gen(NULL, n, p, m);
    else if(flag&USE_FACT_GEN)
      v = Flx_factcyclo_gen(NULL, n, p, m);
    else /* USE_FACT_POWER */
      v = Flx_factcyclo_newton_power(N, p, m, flag);
  }
  if(e1)
  {
    long i, l = lg(v), ele1 = upowuu(el, e1);
    for(i=1;i<l;i++) gel(v, i) = Flx_inflate(gel(v, i), ele1);
  }
  return gerepilecopy(av, v);
}

static GEN
Flx_factcyclo_fact(ulong n, ulong p, ulong m, long flag, GEN gen)
{
  pari_sp av = avma;
  GEN fa = factoru(n), EL = gel(fa, 1), E = gel(fa, 2), v1, v2;
  long l = lg(EL), i, n1, n2;
  long ascent = gen[ASCENT];

  n1 = ascent ? upowuu(EL[1], E[1]):upowuu(EL[l-1], E[l-1]);
  v1 = ascent ? Flx_factcyclo_prime_power(EL[1], E[1], p, m, flag)
              : Flx_factcyclo_prime_power(EL[l-1], E[l-1], p, m, flag);
  for(i=2;i<l;i++)
  {
    n2 = ascent ? upowuu(EL[i], E[i]):upowuu(EL[l-i], E[l-i]);
    v2 = ascent ? Flx_factcyclo_prime_power(EL[i], E[i], p, m, flag)
                : Flx_factcyclo_prime_power(EL[l-i], E[l-i], p, m, flag);
    v1 = Flx_factcyclo_lift(n1, v1, n2, v2, p, m);
    n1 *= n2;
  }
  return gerepilecopy(av, v1);
}

static GEN
Flx_factcyclo_just_conductor(ulong n, ulong p, ulong m, long flag)
{
  GEN fn = factoru(n), EL = gel(fn, 1), E = gel(fn, 2);
  long phin = eulerphiu_fact(fn), pmodn = p%n;
  long d = Fl_order(pmodn, phin, n), f = phin/d;
  GEN H = znstar_generate(n, mkvecsmall(pmodn));
  GEN GH = znstar_cosets(n, phin, H); /* representatives of G/H */
  GEN GHgen = NULL; /* gen and order of G/H */
  GEN gen = gen_ascent(fn, utoi(p), d, f);

  if(lg(EL)>2) GHgen = get_GH_gen(n, pmodn);  /* n is not prime power */
#if DEBUGLEVEL==1
  pari_printf("gen=%Ps\n",gen);
#endif
  if(d==1) /* may occur. f==1 is already handled in Flx_factcyclo */
    return Flx_split(n, p, f, m);
  else if(flag&USE_GEN)
    return Flx_factcyclo_gen(GH, n, p, m);
  else if(flag&USE_FACT)
    return Flx_factcyclo_fact(n, p, m, flag, gen);
  else if(flag&USE_NEWTON_GENERAL)
    return Flx_factcyclo_newton_general(GHgen, GH, fn, n, p, d, f, m);
  else if(flag&USE_NEWTON_GENERAL_NEW)
    return Flx_factcyclo_newton_general_new(GHgen, GH, fn, n, p, d, f, m);

  if(gen[GENERAL])
    return Flx_factcyclo_gen(GH, n, p, m);
  else if(gen[NEWTON_POWER])
    return Flx_factcyclo_prime_power(EL[1], E[1], p, m, flag);
  else if(gen[NEWTON_GENERAL])
    return Flx_factcyclo_newton_general(GHgen, GH, fn, n, p, d, f, m);
  else
    return Flx_factcyclo_fact(n, p, m, flag, gen);
}

GEN
Flx_factcyclo(ulong n, ulong p, ulong m, ulong flag)
{
  pari_sp av = avma;
  GEN fa = factoru(n), z;
  long phin = eulerphiu_fact(fa), pmodn = p%n;
  long d = Fl_order(pmodn, phin, n), f = phin/d, fK;

#if DEBUGLEVEL==1
  pari_printf("(n,d,f)=(%ld,%ld,%ld) --> ",n,d,f);
#endif
  if (DEBUGLEVEL == 2) debug_out(fa, n, d, f, utoi(p));
  if(m!=1) m = f;
  if(f == 1)
    {GEN P = polcyclo(n, 0);retmkvec(ZX_to_Flx(P, p));}
  else if(d==1)  /* p=1 (mod n), zeta_n in Z_p */
     return Flx_split(n, p, f, m);
  fK = znstar_conductor(znstar_generate(n, mkvecsmall(pmodn)));
  z = Flx_factcyclo_just_conductor(fK, p, m, flag);
  if(n>fK)
  {
    long i;
    GEN vP = const_vec(n, NULL);
    for(i=1;i<=m;i++) gel(z, i) = Flx_conductor_lift(gel(z, i), p, n, fK, vP);
  }
  return gerepilecopy(av, z);
}

static void
checkp(long n, GEN p, const char *fun)
{
  if (!BPSW_psp(p)) pari_err_PRIME(fun, p);
  if (equaliu(p, 2)) pari_err_DOMAIN(fun,"p","=", gen_2, p);
  if (dvdui(n, p)) pari_err(e_MISC,"n=%lu is divisible by p=%Ps",n,p);
}

static GEN
get_s_u(long n, GEN p)
{
  pari_sp av = avma;
  GEN fn = factoru(n);
  long pmodn = umodiu(p, n);
  long phin = eulerphiu_fact(fn), d = Fl_order(pmodn, phin, n), f = phin/d;
  long s = 0, u = 1;
  GEN T, y, Rs;

  for(y=p;cmpiu(y,d)<=0;u++) y = mulii(y, p);
  T = galoissubcyclo(utoi(n), utoi(pmodn), 0, 0);
  Rs = FpX_roots(T, p); /* FpX_roots returns sorted roots */
  for(s=1;lg(Rs)!=f+1;s++) Rs = ZpX_roots_nonsep(T, Rs, p, s);
  return gerepilecopy(av, mkvecn(6, utoi(n), p, utoi(d), utoi(f), utoi(s), utoi(u)));
}

static GEN
get_cond(long n, GEN p)
{
  GEN fn, z1, z2, z3;
  long pmodn,phin,d,f;
  GEN gen;

  pmodn = umodiu(p, n);
  fn = factoru(n);pmodn = umodiu(p, n);
  phin = eulerphiu_fact(fn);d = Fl_order(pmodn, phin, n);f = phin/d;
  z1 = mkvec3(utoi(n), utoi(d), utoi(f));

  n = znstar_conductor(znstar_generate(n, mkvecsmall(pmodn)));
  fn = factoru(n);pmodn = umodiu(p, n);
  phin = eulerphiu_fact(fn);d = Fl_order(pmodn, phin, n);f = phin/d;

  if(n==1)
  {
    z2 = mkvec3(gen_1,gen_1,gen_1);
    z3 = mkvec3(gen_1,gen_1,gen_1);
  }
  else
  {
    gen = gen_ascent(fn, p, d, f);
    z2 = mkvec3(utoi(n), utoi(d), utoi(f));
    z3 = vecsmall_to_vec(gen);
  }
  return mkvec4(p, z1, z2, z3);
}

static void
next_div(long x, long i, GEN fn)
{
  GEN EL = gel(fn, 1), E = gel(fn,2);
  long j, l = lg(EL);
  if(i>=l) return;
  for(j=0;j<=E[i];j++)
  {
    if(j>0) pari_printf("(i,j,x)=(%ld,%ld,%ld)\n",i,j,x);
    next_div(x,i+1,fn);
    x*=EL[i];
  }
}

static void
test_div(long n)
{
  GEN fn = factoru(n);
  next_div(1,1,fn);
}


GEN
factcyclo(long n, GEN p, long m, long v, long flag)
{
  pari_sp av = avma;
  const char *fun = "factcyclo";
  if (v<0) v = 0;
  if (n<=0) pari_err_DOMAIN("factcyclo","n","<=",gen_0,stoi(n));
  if (typ(p) != t_INT) pari_err_TYPE(fun, p);
  checkp(n, p, fun);
  if((flag&USE_TEST)==0)
  {
    if(lgefint(p)==3)
    {
      GEN z = Flx_factcyclo(n, p[2], m, flag);
      long i, l = lg(z);
      for(i=1;i<l;i++)
      {
        gel(z, i) = Flx_to_ZX(gel(z, i));
        setvarn(gel(z, i), v);
      }
      return gerepilecopy(av, z);
    }
    else
    {
      GEN z = FpX_factcyclo(n, p, m, flag);
      long i, l = lg(z);
      for(i=1;i<l;i++) setvarn(gel(z, i), v);
      return gerepilecopy(av, z);
    }
  }
  else if(flag&USE_FPX_FACT)
  {
    if(lgefint(p)==3)
    {
      GEN v = gel(Flx_factor(Flx_polcyclo(n, p[2]), p[2]), 1);
      long i, l = lg(v);
      GEN z = cgetg(l, t_VEC);
      for(i=1;i<l;i++) gel(z, i) = Flx_to_ZX(gel(v, i));
      if(m==1) return gerepilecopy(av, mkvec(gel(z, 1)));
      else return gerepilecopy(av, z);
    }
    else
    {
      GEN v = gel(FpX_factor(FpX_polcyclo(n, p), p), 1);
      long i, l = lg(v);
      GEN z = cgetg(l, t_VEC);
      for(i=1;i<l;i++) gel(z, i) = gel(v, i);
      if(m==1) return gerepilecopy(av, mkvec(gel(z, 1)));
      else return gerepilecopy(av, z);
    }
  }
  else if(flag&USE_TEST1)
  {
    GEN z = get_cond(n, p);
    return gerepilecopy(av, z);
  }
  else if(flag&USE_TEST2)
  {
    GEN z = get_s_u(n, p);
    return gerepilecopy(av, z);
  }
  else if(flag&USE_TEST3)
  {
    test_div(n);
    return gen_0;
  }
  else return gen_0;
}
