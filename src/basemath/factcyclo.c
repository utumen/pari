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

#define DEBUGLEVEL DEBUGLEVEL_factcyclo

#define GENERAL            1
#define NEWTON_POWER       2
#define NEWTON_GENERAL     3
#define NEWTON_GENERAL_NEW 4
#define ASCENT             5
#define MAX_DEG            6

/* meanings of flag */
#define USE_GEN                  1L
#define USE_FACT_CHOOSE         (1L<<1)
#define USE_FACT_GEN            (1L<<2)
#define USE_FACT_POWER          (1L<<3)
#define USE_NEWTON_POWER        (1L<<4)
#define USE_NEWTON_GENERAL      (1L<<5)
#define USE_NEWTON_GENERAL_NEW  (1L<<6)
#define USE_NEWTON_GENERAL_NEW2 (1L<<7)
#define USE_NEWTON_GENERAL_NEW3 (1L<<8)
#define USE_GAUSSPOL            (1L<<9)
#define USE_GAUSSPOL_NEW        (1L<<10)
#define USE_GALOISPOL           (1L<<11)
#define USE_GALOISSUBCYCLO      (1L<<12)
#define USE_FPX_FACT            (1L<<13)
#define USE_TEST1               (1L<<14)
#define USE_TEST2               (1L<<15)
#define USE_TEST3               (1L<<16)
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

/* return (Z/nZ)^* as vecsmall */
static GEN
znstar_0(ulong n)
{
  GEN zn = znstar_small(znstar(utoi(n)));
  return znstar_elts(n, mkvec2(gel(zn, 3), gel(zn, 2)));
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

/* return min el s.t. 2^63<el and el=1 (mod n). */
static ulong
start_el_n(ulong n)
{
  ulong el, MAXHLONG = 1L<<(BITS_IN_LONG-1);
  el = (MAXHLONG/n)*n+1;
  if((el&1)==0) el+=n;  /* if el is even, then n is odd */
  return el+n+n;
}

/* start probably catches d0*T_k(x). So small second is enough. */
static GEN
get_n_el(GEN d0)
{
  long start = ((lgefint(d0)-2)*BITS_IN_LONG)/(BITS_IN_LONG-1)+1, second = 1;
  if(start>10) second++;
  if(start>100) {start++;second++;}
  if(start>500) {start++;second++;}
  if(start>1000) {start++;second++;}
  return mkvecsmall2(start, second);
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
  long n = N[1], d = N[2], f = N[3], g = N[4], i;
  GEN POL = cgetg(1+k, t_VEC), EL = cgetg(1+k, t_VECSMALL), G, M, x;
  pari_timer ti;

  if (DEBUGLEVEL >= 6) timer_start(&ti);
  for(i=1;i<=k;i++)
  {
    el = next_el_n(el, n, d1);
    x = gausspol_el(H, n, p, d, f, g, el);
    gel(POL, i) = Flx_Fl_mul(x, umodiu(d0, el), el);
    EL[i] = el;
  }
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "get_G : make data k=%ld",k);
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  G = nxV_chinese_center(POL, EL, &M);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "get_G : nxV_chinese_center k=%ld",k);
  retmkvec3(G, M, utoi(el));
}

static long
size_rat(GEN z)
{
  if(typ(z)==t_FRAC)
   return maxss(lgefint(gel(z, 1))-2, lgefint(gel(z, 2))-2);
  else return lgefint(z)-2;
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

/* return max x[i] */
static GEN
norm_pol(GEN x)
{
  long i, l = lg(x);GEN y, max = gen_0;
  for(i=2;i<l;i++)
    if(cmpii(y=absi(gfloor(gel(x, i))), max) > 0) max = y;
  return max;
}

static void
size_vT(GEN vT, GEN kT, long n_T)
{
  long i;
  for(i=1;i<=n_T;i++)
  err_printf("vT[%ld]=%Ps\n",kT[i],norm_pol(gel(vT, kT[i])));
}

/* theoretical upper bound of d0. large for practical calculation.
*  but it seems to have the same order. */
static long
bound_d0(long d, long f)
{
  long x = f*(f-1)*log2((double)2*d)/(2*BITS_IN_LONG);
  return x;
}

static GEN
gausspol(GEN T, GEN H, GEN N, GEN p, ulong d, ulong f, ulong g)
{
  pari_sp av = avma;
  long n = N[1], el0 = N[2];
  GEN F, G1, G2, M1, M2, G, d0, d1, dT = absi(RgX_disc(T)), Data;
  ulong el, n_el, start, second;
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
  GEN z = get_n_el(d0);
  start = z[1];second = z[2];
  el = start_el_n(n);

if (DEBUGLEVEL >= 6) timer_start(&ti);
if (DEBUGLEVEL == 2) err_printf("gausspol:start=(%ld,%ld)\n",start,second);
  G = get_G(Data, el, start);
  G1 = gel(G, 1);M1 = gel(G, 2);el = itou(gel(G, 3));
  for(n_el=second;n_el;n_el++)
  {
    G = get_G(Data, el, n_el);
    G2 = gel(G, 1);M2 = gel(G, 2);el = itou(gel(G, 3));
    if(degree(FpX_sub(G1, G2, M2))<0) break;  /* G1 = G2 (mod M2) */
if (DEBUGLEVEL == 2)
    err_printf("G1:%ld, G2:%ld\n",size_pol(G1), size_pol(G2));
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
  err_printf("G1:%ld, d0:%ld, M1:%ld, F:%ld\n",
               size_pol(G1), size_rat(d0), size_rat(M1), size_pol(F));
if (DEBUGLEVEL >= 6) timer_printf(&ti, "gausspol");
  return gerepilecopy(av, F);
}

/* Data = [H, p, d0, d1, [n, d, f, g]] */
static GEN
get_G_data(GEN Data, ulong el, long  k)
{
  GEN H = gel(Data, 1), p = gel(Data, 2), d0 = gel(Data, 3), d1 = gel(Data, 4);
  GEN N = gel(Data, 5);
  long n = N[1], d = N[2], f = N[3], g = N[4], i;
  GEN POL = cgetg(1+k, t_VEC), EL = cgetg(1+k, t_VECSMALL), x;
  pari_timer ti;

  if (DEBUGLEVEL >= 6) timer_start(&ti);
  for(i=1;i<=k;i++)
  {
    el = next_el_n(el, n, d1);
    x = gausspol_el(H, n, p, d, f, g, el);
    gel(POL, i) = Flx_Fl_mul(x, umodiu(d0, el), el);
    EL[i] = el;
  }
  retmkvec3(POL, EL, utoi(el));
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "get_G_data");
}

static GEN
gausspol_new(GEN T, GEN H, GEN N, GEN p, ulong d, ulong f, ulong g)
{
  pari_sp av = avma;
  long n = N[1], el0 = N[2];
  GEN F1, G1, G2, M1, M2, G, d0, d1, dT = absi(RgX_disc(T)), Data;
  GEN POL1, POL2, EL1, EL2;
  ulong el, n_el, start, second;
  pari_timer ti;

  if(Z_lval(dT, el0)&1)
  {
    d0 = diviuexact(dT, el0);
    d1 = muliu(dT, el0);
  }
  else d0 = d1 = dT;
  d0 = sqrti(d0);  /* d0*F is in Z[X] */
  d1 = sqrti(d1);  /* d1 has same prime factors as dT */
  GEN z = get_n_el(d0);
  start = z[1];second = z[2];
  el = start_el_n(n);

if (DEBUGLEVEL == 2) err_printf("gausspol_new: start=%ld k=%ld\n",start,second);
  Data = mkvec5(H, p, d0, d1, mkvecsmall4(n, d, f, g));
  G = get_G_data(Data, el, start);
  POL1 = gel(G, 1);EL1 = gel(G, 2);el = itou(gel(G, 3));
if (DEBUGLEVEL >= 6) timer_start(&ti);
  G1 = nxV_chinese_center(POL1, EL1, &M1);
if (DEBUGLEVEL >= 6)
  timer_printf(&ti, "nxV_chinese_center: lg(POL1)=%ld",lg(POL1));
  for(n_el=second;n_el;n_el++)
  {
    Data = mkvec5(H, p, d0, d1, mkvecsmall4(n, d, f, g));
    G = get_G_data(Data, el, n_el);
    POL2 = shallowconcat(POL1, gel(G, 1));
    EL2 = shallowconcat(EL1, gel(G, 2));
    el = itou(gel(G, 3));
if (DEBUGLEVEL >= 6) timer_start(&ti);
    G2 = nxV_chinese_center(POL2, EL2, &M2);
if (DEBUGLEVEL >= 6)
    timer_printf(&ti, "nxV_chinese_center: lg(POL2)=%ld",lg(POL2));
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
  ulong k, n_k = 0, el, n_el, start, second;
  GEN G1 = cgetg(1+mitk, t_VEC), G2 = cgetg(1+mitk, t_VEC), G, M1, M2;
  pari_timer ti;

  if (DEBUGLEVEL >= 6) timer_start(&ti);
  gel(vT, 1) = pol_x(0);n_k++;
  GEN z = get_n_el(d0);
  start = z[1];second = z[2];
  el = start_el_n(n);

  if (DEBUGLEVEL == 2) err_printf("get_vT: start=(%ld,%ld)\n",start,second);

  G = get_vG(vT, Data,  el, start);
  for(k=1;k<=mitk;k++) gel(G1, k) = gmael(G, 1, k);
  M1 = gel(G, 2);el = itou(gel(G, 3));
  for(n_el=second;n_el;n_el++)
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
        err_printf("G1:%ld, d0:%ld, M1:%ld, vT[%ld]:%ld words\n",
        size_pol(gel(G1, itk)), size_rat(d0), size_rat(M1), itk, size_pol(gel(vT, itk)));
      }
      else
      {
if (DEBUGLEVEL == 2)
        err_printf("G1:%ld, G2:%ld\n",
                  size_pol(gel(G1, itk)),size_pol(gel(G2, itk)));
        gel(G1, itk) = ZX_chinese_center(gel(G1, itk), M1, gel(G2, itk), M2);
      }
    }
    if(n_k==n_T) break;
    M1 = mulii(M1, M2);
  }
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "get_vT");
  return vT;
}

/*  Data = [H, GH, i_t, d0d1, kT, [n, d, f, n_T, miTk]] */
static GEN
get_vT_new(GEN Data)
{
  GEN d0 = gmael(Data, 4, 1), kT = gel(Data, 5), N=gel(Data, 6);
  long n=N[1], d = N[2], f = N[3], n_T = N[4], mitk = N[5];
  GEN vT = const_vec(mitk, NULL); /* vT[k]!=NULL ==> vT[k]=T_k */
  ulong k, n_k = 0, el, n_el, start, second;
  GEN G1 = cgetg(1+mitk, t_VEC), G2 = cgetg(1+mitk, t_VEC), G, M1, M2;
  pari_timer ti;

  if (DEBUGLEVEL >= 6) timer_start(&ti);
  GEN z = get_n_el(d0);
  start = z[1];second = z[2];
  el = start_el_n(n);

  if (DEBUGLEVEL == 2) err_printf("get_vT_new: start=(%ld,%ld)\n",start,second);

  G = get_vG_new(vT, Data,  el, start);
  for(k=1;k<=mitk;k++) gel(G1, k) = gmael(G, 1, k);
  M1 = gel(G, 2);el = itou(gel(G, 3));
  for(n_el=second;n_el;n_el++)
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
        err_printf("G1:%ld, d0:%ld, M1:%ld, vT[%ld]:%ld, bound(d0):%ld\n",
          size_pol(gel(G1, itk)), size_rat(d0), size_rat(M1), itk,
          size_pol(gel(vT, itk)), bound_d0(d, f));
      }
      else
      {
if (DEBUGLEVEL == 2)
        err_printf("G1:%ld, G2:%ld\n",
                   size_pol(gel(G1, itk)),size_pol(gel(G2, itk)));
        gel(G1, itk) = ZX_chinese_center(gel(G1, itk), M1, gel(G2, itk), M2);
      }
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

static GEN
kT_from_kt_new(GEN gGH, GEN kt, GEN i_t, long n)
{
  GEN EL = gel(gGH, 1);
  long i, k = 0, lEL = lg(EL), lkt = lg(kt);
  GEN x = cgetg(lEL+lkt, t_VECSMALL);

  for(i=1;i<lEL;i++) x[++k] = i_t[EL[i]];
  for(i=2;i<lkt;i++) if(n%kt[i]==0) x[++k] = kt[i];
  return vecsmall_uniq(vecsmall_shorten(x, k));
}

static GEN
get_kTdiv(GEN kT, long n)
{
  long i, k = 0, l = lg(kT);
  GEN div = cgetg(l, t_VECSMALL);
  for(i=1;i<l;i++) if(n%kT[i]==0) div[++k] = kT[i];
  return vecsmall_shorten(div, k);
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
  pari_timer ti;

  if (DEBUGLEVEL >= 6) timer_start(&ti);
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
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "ZX_Zp_liftroots");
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
  if(2*d <= f) return 0;
  else if(f <= d) return 1;
  else if(d <= 50) return 0;
  else if(f <= 60) return 1;
  else if(d <= 90) return 0;
  else if(f <= 150) return 1;
  else if(d <= 150) return 0;
  else if(f <= 200) return 1;
  else if(200*d <= f*f) return 0;
  else return 1;
}

/* return 1 if newton_general is fast, return 0 otherwise */
static long
use_newton_general(long d, long f, long max_deg)
{
  if(max_deg==1) return 0;
  else if(f<=40) return 1;
  else if(max_deg<20) return 0;
  else if(f<=50) return 1;
  else if(max_deg<30) return 0;
  else if(f<=60) return 1;
  else if(max_deg<40) return 0;
  else if(f<=70) return 1;
  else if(max_deg<50) return 0;
  else if(f<=80) return 1;
  else if(d>200) return 0;
  else if(f<=100) return 1;
  else if(d>300) return 0;
  else if(f<=120) return 1;
  else if(6*max_deg < f*f) return 0;
  else return 1;
}

static GEN
set_action(GEN fa, GEN p, long d, long f)
{
  GEN EL = gel(fa, 1), E = gel(fa, 2);
  long i, l = lg(EL), d0 = 1, f0 = 1, d1, f1, m0 = 0, m1 = 0, max_deg = 1;
  GEN D = cgetg(l, t_VECSMALL), F = cgetg(l, t_VECSMALL);
  GEN action = const_vecsmall(MAX_DEG, 0);
  action[MAX_DEG] = 1;

  d += 10*(lgefint(p)-3);
  if(l==2)  /* n is a prime power */
  {
    if(EL[1]==2 || use_newton(d, f)==0) action[GENERAL] = 1;
    else action[NEWTON_POWER] = 1;
    return action;
  }
  if(f <= 2) action[NEWTON_GENERAL] = 1;
  else if(d <= 10) action[GENERAL] = 1;
  else if(f <= 10) action[NEWTON_GENERAL] = 1;
  else if(d <= 20) action[GENERAL] = 1;
  else if(f <= 20) action[NEWTON_GENERAL] = 1;
  else if(d <= 30) action[GENERAL] = 1;
  else if(f <= 30) action[NEWTON_GENERAL] = 1;
  if(action[NEWTON_GENERAL] && 20<d)
  {
    action[NEWTON_GENERAL] = 0;action[NEWTON_GENERAL_NEW] = 1;
  }
  if(action[GENERAL] || action[NEWTON_GENERAL] || action[NEWTON_GENERAL_NEW])
    return action;

  for(i=1;i<l;i++)
  {
    long x;
    long el = EL[i], e = E[i];
    long ni = upowuu(el, e), phini = (el==2)?(1<<(e-1)):(el-1)*upowuu(el, e-1);
    long di = Fl_order(umodiu(p, ni), phini, ni), fi = phini/di;
    D[i] = di;F[i] = fi;
    d0 *= di;f0 *= fi;
    x = ugcd(max_deg, di);max_deg = max_deg*di/x;
    if(x>1) action[MAX_DEG] = max_deg*x;
    if (DEBUGLEVEL == 4) err_printf("(%ld,%ld), ",di,fi);
  }
  if (DEBUGLEVEL == 4) err_printf("(d0,f0)=(%ld,%ld)\n",d0,f0);
  max_deg = action[MAX_DEG];
  if(max_deg == 1) return action;
  if(use_newton_general(d, f, max_deg))  /* does not decompose n */
  {
    if(20 < d) action[NEWTON_GENERAL_NEW] = 1;
    else action[NEWTON_GENERAL] = 1;
    return action;
  }

  if(d <= 50) action[GENERAL] = 1;
  if(max_deg <= 3*d) action[GENERAL] = 0;
  else if(d <= 200) action[GENERAL] = 1;
  else if(max_deg <= 10*d) action[GENERAL] = 0;
  else if(d <= 500) action[GENERAL] = 1;
  else if(max_deg <= 20*d) action[GENERAL] = 0;
  else if(d <= 1000) action[GENERAL] = 1;
  else action[GENERAL] = 0;
  if(l<=3) return action;  /* n has two factors */

  d0 = f0 = 1;  /* decompose n */
  for(i=1;i<l;i++)
  {
    long di = D[i], fi = F[i];
    long d = ulcm(d0, di), f = (d0*di*f0*fi)/d;
    d1 = d0*di;f1 = f0*fi;
    d0 = d;f0 = f;
    m0 += d1*d1*f1;
    if (DEBUGLEVEL == 4) err_printf("(%ld,%ld), ",d1,f1);
  }
  if (DEBUGLEVEL == 4) err_printf("(d0,f0)=(%ld,%ld)\n",d0,f0);
  d0 = f0 = 1;
  for(i=l-1;i>=1;i--)
  {
    long di = D[i], fi = F[i];
    long d = ulcm(d0, di), f = (d0*di*f0*fi)/d;
    d1 = d0*di;f1 = f0*fi;
    d0 = d;f0 = f;
    m1 += d1*d1*f1;
    if (DEBUGLEVEL == 4) err_printf("(%ld,%ld), ",d1,f1);
  }
  if (DEBUGLEVEL == 4) err_printf("(d0,f0)=(%ld,%ld)\n",d0,f0);
  if (DEBUGLEVEL == 4) err_printf("(m0,m1)=(%lu,%lu) %ld\n",m0,m1,m0<=m1);
  action[ASCENT] = (m0<=m1);
  return action;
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
*  GH=G/H={g_1, ... ,g_f}
*  Data = [GHgen, GH, fn, p, [n, d, f, m]] */
static GEN
FpX_factcyclo_newton_general(GEN Data)
{
  pari_sp av = avma;
  GEN GH = gel(Data, 2), fn = gel(Data, 3), p = gel(Data, 4);
  long n = mael(Data, 5, 1), d = mael(Data, 5, 2), f = mael(Data, 5, 3);
  long m = mael(Data, 5, 4), pmodn = umodiu(p, n);
  long i, k, n_T, mitk, r, s = 0, u = 1;
  GEN vT, kT, H, i_t, T, d0d1, Data2, Data3, R, Rs, pr, pu, pru, pols;
  pari_timer ti;

  if(m!=1) m = f;
  pols = cgetg(1+m, t_VEC);
  for(pu=p;cmpiu(pu,d)<=0;u++) pu =mulii(pu, p);  /* d<pu, pu=p^n */

  H = Fl_powers(pmodn, d-1, n); /* H=<p> */
  i_t = get_i_t(n, pmodn); /* i_t[1+i]=k ==> t_i=t_k */
  kT = get_kT(i_t, d);n_T = lg(kT)-1;mitk = kT[n_T];
  if (DEBUGLEVEL == 2) err_printf("kT=%Ps %ld elements\n",kT,n_T);
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  T = galoissubcyclo(utoi(n), utoi(pmodn), 0, 0);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "galoissubcyclo");
  d0d1 = get_d0_d1(absi(RgX_disc(T)), fn); /* d0*T_k(x) is in Z[x] */
  Data2 = mkvecn(6, H, GH, i_t, d0d1, kT, mkvecsmalln(5, n, d, f, n_T, mitk));
  vT = get_vT(Data2);
  if (DEBUGLEVEL == 4) err_printf("vT=%Ps\n",vT);
  if (DEBUGLEVEL == 2) size_vT(vT, kT, n_T);
  r = RgXV_den_pval(vT, kT, p);
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  Rs = FpX_roots(T, p); /* FpX_roots returns sorted roots */
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "FpX_roots, deg=%ld", degpol(T));
  for(s=1;lg(Rs)!=f+1;s++) Rs = ZpX_roots_nonsep(T, Rs, p, s);
  if (DEBUGLEVEL >= 2) err_printf("(u,s,r)=(%ld,%ld,%ld)\n",u,s,r);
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
  Data3 = mkvecn(6, vT, polcyclo_n, p, pr, pu, pru);
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  for(i=1;i<=m;i++)
    gel(pols, i) = FpX_pol_newton_general(Data2, Data3, gel(R, i));
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "FpX_pol_newton_general");
  return gerepilecopy(av, pols);
}

/* Data = [vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs, [n, r, s, n_t,mitk]] */
static void
Fp_next_gen(long x, long i, GEN v_t_p, GEN t, GEN Data)
{
  GEN vT = gel(Data, 1), gGH = gel(Data, 2), Rs = gel(Data, 3);
  GEN Rrs = gel(Data, 4), i_t = gel(Data, 5);
  GEN pu = gel(Data, 8), pr = gel(Data, 9), prs = gel(Data, 10);
  GEN EL = gel(gGH, 1), E = gel(gGH, 2);
  long n = mael(Data, 11, 1), mitk = mael(Data, 11, 5);
  long r = mael(Data, 11, 2);
  long j, l = lg(EL);
  if(i>=l) return;
  for(j=0;j<E[i];j++)
  {
    if(j>0)
    { long itx = i_t[x];
      t = FpX_eval(gel(vT, i_t[EL[i]]), t, prs); /* mod p^(r+s) */
      if(r) t = gel(Rrs, ZV_search(Rs, diviiexact(t, pr))); /* mod p^(r+s) */
      if(itx<=mitk) gel(v_t_p, itx) = Fp_red(t, pu); /* mod p^u */
    }
    Fp_next_gen(x, i+1, v_t_p, t, Data);
    x = Fl_mul(x, EL[i], n);
  }
}

/* Data = [vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs, [n, r, s, n_t,mitk]] */
static GEN
Fp_mk_v_t_p(GEN Data)
{
  /* v_t_p[k]!=NULL ==> v_t_p[k]=t_k mod p^u */
  GEN Rs = gel(Data, 3), Rrs = gel(Data, 4);
  GEN pu = gel(Data, 8), pr = gel(Data, 9), prs = gel(Data, 10);
  GEN vT = gel(Data, 1), i_t = gel(Data, 5), kt = gel(Data, 6);
  long r = mael(Data, 11, 2), mitk = mael(Data, 11, 5);
  long k, n = mael(Data, 11, 1), n_t = mael(Data, 11, 4);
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

/* Data = [vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs, [n, r, s, n_t,mitk]] */
static GEN
Fp_mk_v_t_p2(GEN Data, long i)
{
  /* v_t_p[k]!=NULL ==> v_t_p[k]=t_k mod p^u */
  GEN Rs = gel(Data, 3), Rrs = gel(Data, 4);
  GEN pu = gel(Data, 8), pr = gel(Data, 9), prs = gel(Data, 10);
  GEN vT = gel(Data, 1), i_t = gel(Data, 5), kt = gel(Data, 6);
  long r = mael(Data, 11, 2), mitk = mael(Data, 11, 5);
  long k, n = mael(Data, 11, 1), n_t = mael(Data, 11, 4);
  GEN v_t_p = const_vec(mitk, gen_0);

  gel(v_t_p, 1) = Fp_red(gel(Rs, i), pu); /* mod p^u, guaranteed u<=s */
  Fp_next_gen(1, 1, v_t_p, gel(Rrs, i), Data);
  for(k=1;k<=n_t;k++)
  {
    long itk = i_t[kt[k]];
    GEN x;
    if(ugcd(n, itk)==1) continue;
    x= FpX_eval(gel(vT, itk), gel(Rrs, i), prs);
    if(r) x = diviiexact(x, pr); /* mod p^s */
    gel(v_t_p, itk) = Fp_red(x, pu);
  }
  return v_t_p;
}

/* Data = [vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs, [n, r, s, n_t,mitk]] */
static void
Fl_next_gen(long x, long i, GEN v_t_p, ulong t, GEN Data)
{
  GEN vT = gel(Data, 1), gGH = gel(Data, 2), Rs = gel(Data, 3);
  GEN Rrs = gel(Data, 4), i_t = gel(Data, 5);
  long pu = mael(Data, 8, 2), pr = mael(Data, 9, 2), prs = mael(Data, 10, 2);
  GEN EL = gel(gGH, 1), E = gel(gGH, 2);
  long n = mael(Data, 11, 1), mitk = mael(Data, 11, 5);
  long r = mael(Data, 11, 2);
  long j, l = lg(EL);
  if(i>=l) return;
  for(j=0;j<E[i];j++)
  {
    if(j>0)
    { long itx = i_t[x];
      t = Flx_eval(gel(vT, i_t[EL[i]]), t, prs); /* mod p^(r+s) */
      if(r) t = Rrs[zv_search(Rs, t/pr)]; /* mod p^(r+s) */
      if(itx<=mitk) v_t_p[itx] = t%pu; /* mod p^u */
    }
    Fl_next_gen(x, i+1, v_t_p, t, Data);
    x = Fl_mul(x, EL[i], n);
  }
}

/* Data = [vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs, [n, r, s, n_t,mitk]] */
static GEN
Fl_mk_v_t_p2(GEN Data, long i)
{
  /* v_t_p[k]!=NULL ==> v_t_p[k]=t_k mod p^u */
  GEN Rs = gel(Data, 3), Rrs = gel(Data, 4);
  ulong pu = mael(Data, 8, 2), pr = mael(Data, 9, 2), prs = mael(Data, 10, 2);
  GEN vT = gel(Data, 1), i_t = gel(Data, 5), kt = gel(Data, 6);
  long r = mael(Data, 11, 2), mitk = mael(Data, 11, 5);
  long k, n = mael(Data, 11, 1), n_t = mael(Data, 11, 4);
  GEN v_t_p = const_vecsmall(mitk, 0);

  v_t_p[1] = Rs[i]%pu; /* mod p^u, guaranteed u<=s */
  Fl_next_gen(1, 1, v_t_p, Rrs[i], Data);
  for(k=1;k<=n_t;k++)
  {
    ulong x, itk = i_t[kt[k]];
    if(ugcd(n, itk)==1) continue;
    x= Flx_eval(gel(vT, itk), Rrs[i], prs);
    if(r) x /= pr; /* mod p^s */
    v_t_p[itk] = x%pu;
  }
  return v_t_p;
}

/* Data = [vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs,
          [n, r, s, n_t,mitk], div, polcyclo_n] */
static void
Fp_next_gen3(long x, long i, GEN v_t_p, GEN t, GEN Data)
{
  GEN vT = gel(Data, 1), gGH = gel(Data, 2), Rs = gel(Data, 3);
  GEN Rrs = gel(Data, 4), i_t = gel(Data, 5);
  GEN pu = gel(Data, 8), pr = gel(Data, 9), prs = gel(Data, 10);
  GEN EL = gel(gGH, 1), E = gel(gGH, 2), div = gel(Data, 12);
  long n = mael(Data, 11, 1), mitk = mael(Data, 11, 5);
  long r = mael(Data, 11, 2);
  long j, k, l = lg(EL), ld = lg(div);

  if(i>=l) return;
  for(j=0;j<E[i];j++)
  {
    if(j>0)
    { long itx = i_t[x];
      t = FpX_eval(gel(vT, i_t[EL[i]]), t, prs); /* mod p^(r+s) */
      if(r) t = gel(Rrs, ZV_search(Rs, diviiexact(t, pr))); /* mod p^(r+s) */
      if(itx<=mitk) gel(v_t_p, itx) = Fp_red(t, pu); /* mod p^u */
      for(k=1;k<ld;k++)
      {
        long y = Fl_mul(x, div[k], n), ity = i_t[y];
        GEN v;
        if(ity>mitk || gel(v_t_p, ity)!=NULL) continue;
        v = FpX_eval(gel(vT, i_t[div[k]]), t, prs); /* mod p^(r+s) */
        if(r) v = diviiexact(v, pr); /* mod p^s */
        gel(v_t_p, ity) = Fp_red(v, pu);
      }
    }
    Fp_next_gen3(x, i+1, v_t_p, t, Data);
    x = Fl_mul(x, EL[i], n);
  }
}

/* Data = [vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs,
          [n, r, s, n_t, mitk], div, polcyclo_n] */
static GEN
Fp_mk_v_t_p3(GEN Data, long i)
{
  /* v_t_p[k]!=NULL ==> v_t_p[k]=t_k mod p^u */
  GEN Rs = gel(Data, 3), Rrs = gel(Data, 4);
  GEN pu = gel(Data, 8), pr = gel(Data, 9), prs = gel(Data, 10);
  GEN vT = gel(Data, 1), i_t = gel(Data, 5);
  GEN div = gel(Data, 12);
  long r = mael(Data, 11, 2), mitk = mael(Data, 11, 5);
  long k, ld = lg(div);
  GEN v_t_p = const_vec(mitk, NULL);

  gel(v_t_p, 1) = Fp_red(gel(Rs, i), pu); /* mod p^u, guaranteed u<=s */
  Fp_next_gen3(1, 1, v_t_p, gel(Rrs, i), Data);
  for(k=1;k<ld;k++)
  {
    GEN x;
    ulong itk = i_t[div[k]];
    x= FpX_eval(gel(vT, itk), gel(Rrs, i), prs);
    if(r) x = diviiexact(x, pr); /* mod p^s */
    gel(v_t_p, itk) = Fp_red(x, pu);
  }
  return v_t_p;
}

/* Data = [vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs,
          [n, r, s, n_t,mitk], div, polcyclo_n] */
static void
Fl_next_gen3(long x, long i, GEN v_t_p, ulong t, GEN Data)
{
  GEN vT = gel(Data, 1), gGH = gel(Data, 2), Rs = gel(Data, 3);
  GEN Rrs = gel(Data, 4), i_t = gel(Data, 5);
  long pu = mael(Data, 8, 2), pr = mael(Data, 9, 2), prs = mael(Data, 10, 2);
  GEN EL = gel(gGH, 1), E = gel(gGH, 2), div = gel(Data, 12);
  long n = mael(Data, 11, 1), mitk = mael(Data, 11, 5);
  long r = mael(Data, 11, 2);
  long j, k, l = lg(EL), ld = lg(div);
  if(i>=l) return;
  for(j=0;j<E[i];j++)
  {
    if(j>0)
    { long itx = i_t[x];
      t = Flx_eval(gel(vT, i_t[EL[i]]), t, prs); /* mod p^(r+s) */
      if(r) t = Rrs[zv_search(Rs, t/pr)]; /* mod p^(r+s) */
      if(itx<=mitk) v_t_p[itx] = t%pu; /* mod p^u */
      for(k=1;k<ld;k++)
      {
        long y = Fl_mul(x, div[k], n), ity = i_t[y], v;
        if(ity>mitk || v_t_p[ity]) continue;
        v = Flx_eval(gel(vT, i_t[div[k]]), t, prs); /* mod p^(r+s) */
        if(r) v /= pr; /* mod p^s */
        v_t_p[ity] = v%pu;
      }
    }
    Fl_next_gen3(x, i+1, v_t_p, t, Data);
    x = Fl_mul(x, EL[i], n);
  }
}

/* Data = [vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs,
          [n, r, s, n_t, mitk], div, polcyclo_n] */
static GEN
Fl_mk_v_t_p3(GEN Data, long i)
{
  /* v_t_p[k]!=NULL ==> v_t_p[k]=t_k mod p^u */
  GEN Rs = gel(Data, 3), Rrs = gel(Data, 4);
  ulong pu = mael(Data, 8, 2), pr = mael(Data, 9, 2), prs = mael(Data, 10, 2);
  GEN vT = gel(Data, 1), i_t = gel(Data, 5);
  GEN div = gel(Data, 12);
  long r = mael(Data, 11, 2), mitk = mael(Data, 11, 5);
  long k, ld = lg(div);
  GEN v_t_p = const_vecsmall(mitk, 0);

  v_t_p[1] = Rs[i]%pu; /* mod p^u, guaranteed u<=s */
  Fl_next_gen3(1, 1, v_t_p, Rrs[i], Data);
  for(k=1;k<ld;k++)
  {
    ulong x, itk = i_t[div[k]];
    x= Flx_eval(gel(vT, itk), Rrs[i], prs);
    if(r) x /= pr; /* mod p^s */
    v_t_p[itk] = x%pu;
  }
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

/* Data = [GHgen, GH, fn, p, [n, d, f, m]] */
static GEN
newton_general_new_pre(GEN Data)
{
  pari_sp av = avma;
  GEN gGH = gel(Data, 1), GH = gel(Data, 2), fn = gel(Data, 3);
  GEN p = gel(Data, 4), N = gel(Data, 5);
  long n = N[1], d = N[2], f = N[3], m = N[4], pmodn = umodiu(p, n);
  long k, n_t, n_T, mitk, miTk, r, s = 0, u = 1;
  GEN vT, kt, kT, H, i_t, T = NULL, d0d1, Data2, Data3, Rs, Rrs;
  GEN pr, pu, prs, v_t_p;
  pari_timer ti;

  for(pu=p;cmpiu(pu,d)<=0;u++) pu =mulii(pu, p);  /* d<pu, pu=p^u */

  H = Fl_powers(pmodn, d-1, n); /* H=<p> */
  i_t = get_i_t(n, pmodn); /* i_t[1+i]=k ==> t_i=t_k */
  kt = get_kT_all(GH, i_t, n, d, m);n_t = lg(kt)-1;mitk = kt[n_t];
  kT = kT_from_kt(gGH, kt, i_t, n);n_T = lg(kT)-1;miTk = kT[n_T];
  if (DEBUGLEVEL == 2) err_printf("kT=%Ps %ld elements\n",kT,n_T);

  if (DEBUGLEVEL >= 6) timer_start(&ti);
  T = galoissubcyclo(utoi(n), utoi(pmodn), 0, 0);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "galoissubcyclo");
  d0d1 = get_d0_d1(absi(RgX_disc(T)), fn); /* d0*T_k(x) is in Z[x] */
  Data2 = mkvecn(6, H, GH, i_t, d0d1, kT, mkvecsmalln(5, n, d, f, n_T, miTk));
  vT = get_vT_new(Data2);
  if (DEBUGLEVEL == 4) err_printf("vT=%Ps\n",vT);
  if (DEBUGLEVEL == 2) size_vT(vT, kT, n_T);
  r = RgXV_den_pval(vT, kT, p);
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  Rs = FpX_roots(T, p); /* FpX_roots returns sorted roots */
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "FpX_roots, deg=%ld", degpol(T));
  for(s=1;lg(Rs)!=f+1;s++) Rs = ZpX_roots_nonsep(T, Rs, p, s);
  if (DEBUGLEVEL >= 2) err_printf("(u,s,r)=(%ld,%ld,%ld)\n",u,s,r);
  if(s<u)
  {
    Rs = ZV_sort(ZX_Zp_liftroots(T, Rs, p, s, u));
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
  Data2 = mkvecn(11, vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs,
                     mkvecsmalln(5, n, r, s, n_t, mitk));
  v_t_p = Fp_mk_v_t_p(Data2);
  if (DEBUGLEVEL == 3) err_printf("v_t_p=%Ps\n",v_t_p);
  if(lgefint(pu)>3)
  {
    GEN polcyclo_n = FpX_polcyclo(n, p);
    Data3 = mkvecn(6, v_t_p, i_t, polcyclo_n, p, pu, mkvecsmall2(n, d));
  }
  else
  {
    GEN polcyclo_n = Flx_polcyclo(n, p[2]);
    v_t_p = ZV_to_nv(v_t_p);
    Data3 = mkvecn(6, v_t_p, i_t, polcyclo_n, p, pu, mkvecsmall2(n, d));
  }
  return gerepilecopy(av, Data3);
}

static GEN
/* Data = [GHgen, GH, fn, p, [n, d, f, m]] */
newton_general_new_pre2(GEN Data)
{
  GEN gGH = gel(Data, 1), GH = gel(Data, 2), fn = gel(Data, 3), p = gel(Data, 4);
  long n = mael(Data, 5, 1), d = mael(Data, 5, 2), f = mael(Data, 5, 3);
  long pmodn = umodiu(p, n);
  long k, n_t, n_T, mitk, miTk, r, s = 0, u = 1;
  GEN vT, kt, kT, H, i_t, T = NULL, d0d1, Data2, Data3, Rs, Rrs;
  GEN pr, pu, prs;
  pari_timer ti;

  for(pu=p;cmpiu(pu,d)<=0;u++) pu =mulii(pu, p);  /* d<pu, pu=p^u */

  H = Fl_powers(pmodn, d-1, n); /* H=<p> */
  i_t = get_i_t(n, pmodn); /* i_t[1+i]=k ==> t_i=t_k */
  kt = get_kT_all(GH, i_t, n, d, 1);n_t = lg(kt)-1;mitk = kt[n_t];
  kT = kT_from_kt(gGH, kt, i_t, n);n_T = lg(kT)-1;miTk = kT[n_T];
  if (DEBUGLEVEL == 2)
    err_printf("kt=%Ps %ld elements\nkT=%Ps %ld elements\n",kt,n_t,kT,n_T);
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  T = galoissubcyclo(utoi(n), utoi(pmodn), 0, 0);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "galoissubcyclo");
  d0d1 = get_d0_d1(absi(RgX_disc(T)), fn); /* d0*T_k(x) is in Z[x] */
  Data2 = mkvecn(6, H, GH, i_t, d0d1, kT, mkvecsmalln(5, n, d, f, n_T, miTk));
  vT = get_vT_new(Data2);
  if (DEBUGLEVEL == 4) err_printf("vT=%Ps\n",vT);
  if (DEBUGLEVEL == 2) size_vT(vT, kT, n_T);
  r = RgXV_den_pval(vT, kT, p);
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  Rs = FpX_roots(T, p); /* FpX_roots returns sorted roots */
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "FpX_roots, deg=%ld", degpol(T));
  for(s=1;lg(Rs)!=f+1;s++) Rs = ZpX_roots_nonsep(T, Rs, p, s);
  if (DEBUGLEVEL >= 2) err_printf("(u,s,r)=(%ld,%ld,%ld)\n",u,s,r);
  if(s<u)
  {
    Rs = ZV_sort(ZX_Zp_liftroots(T, Rs, p, s, u));
    s = u;
  }
  /* Rs : mod p^s, Rrs : mod p^(r+s), vT : mod p^(r+s) */
  Rrs = r ? ZX_Zp_liftroots(T, Rs, p, s, r+s) : Rs;
  pr = powiu(p, r);prs = powiu(p, r+s); /* Usually, r=0, s=1, pr=1, pru=p */
  if(lgefint(prs)>3)  /* ULONG_MAX < p^(r+s), usually occur */
  {
    for(k=1;k<=n_T;k++)
    {
      long itk = kT[k];
      gel(vT, itk) = r ? RgX_to_FpX(RgX_Rg_mul(gel(vT, itk), pr), prs):
                         RgX_to_FpX(gel(vT, itk), prs);
    }
    Data3 = mkvecn(11, vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs,
                   mkvecsmalln(6, n, r, s, n_t, mitk, d));
  }
  else  /* p^(r+s) < ULONG_MAX, frequently occur */
  {
    ulong upr = itou(pr), uprs = itou(prs);
    for(k=1;k<=n_T;k++)
    {
      long itk = kT[k];
      gel(vT, itk) = r ? RgX_to_Flx(RgX_muls(gel(vT, itk), upr), uprs):
                         RgX_to_Flx(gel(vT, itk), uprs);
    }
    Rs = ZV_to_nv(Rs);Rrs = ZV_to_nv(Rrs);
    Data3 = mkvecn(11, vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs,
                   mkvecsmalln(6, n, r, s, n_t, mitk, d));
  }
  return Data3;
}

static GEN
/* Data = [GHgen, GH, fn, p, [n, d, f, m]] */
newton_general_new_pre3(GEN Data)
{
  GEN gGH = gel(Data, 1), GH = gel(Data, 2), fn = gel(Data, 3);
  GEN p = gel(Data, 4);
  long n = mael(Data, 5, 1), d = mael(Data, 5, 2), f = mael(Data, 5, 3);
  long pmodn = umodiu(p, n);
  long k, n_t, n_T, mitk, miTk, r, s = 0, u = 1;
  GEN vT, kt, kT, H, i_t, T = NULL, d0d1, Data2, Data3, Rs, Rrs, kTdiv;
  GEN pr, pu, prs;
  pari_timer ti;

  for(pu=p;cmpiu(pu,d)<=0;u++) pu =mulii(pu, p);  /* d<pu, pu=p^u */

  H = Fl_powers(pmodn, d-1, n); /* H=<p> */
  i_t = get_i_t(n, pmodn); /* i_t[1+i]=k ==> t_i=t_k */
  kt = get_kT_all(GH, i_t, n, d, 1);n_t = lg(kt)-1;mitk = kt[n_t];
  kT = kT_from_kt_new(gGH, kt, i_t, n);n_T = lg(kT)-1;miTk = kT[n_T];
  kTdiv = get_kTdiv(kT, n);
  if (DEBUGLEVEL == 2)
    err_printf("kt=%Ps %ld elements\nkT=%Ps %ld elements\n",kt,n_t,kT,n_T);
  if (DEBUGLEVEL == 2)
    err_printf("kTdiv=%Ps\n",kTdiv);

  if (DEBUGLEVEL >= 6) timer_start(&ti);
  T = galoissubcyclo(utoi(n), utoi(pmodn), 0, 0);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "galoissubcyclo");
  d0d1 = get_d0_d1(absi(RgX_disc(T)), fn); /* d0*T_k(x) is in Z[x] */
  Data2 = mkvecn(6, H, GH, i_t, d0d1, kT, mkvecsmalln(5, n, d, f, n_T, miTk));
  vT = get_vT_new(Data2);
  if (DEBUGLEVEL == 4) err_printf("vT=%Ps\n",vT);
  if (DEBUGLEVEL == 2) size_vT(vT, kT, n_T);
  r = RgXV_den_pval(vT, kT, p);
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  Rs = FpX_roots(T, p); /* FpX_roots returns sorted roots */
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "FpX_roots, deg=%ld", degpol(T));
  for(s=1;lg(Rs)!=f+1;s++) Rs = ZpX_roots_nonsep(T, Rs, p, s);
  if (DEBUGLEVEL >= 2) err_printf("(u,s,r)=(%ld,%ld,%ld)\n",u,s,r);
  if(s<u)
  {
    Rs = ZV_sort(ZX_Zp_liftroots(T, Rs, p, s, u));
    s = u;
  }
  /* Rs : mod p^s, Rrs : mod p^(r+s), vT : mod p^(r+s) */
  Rrs = r ? ZX_Zp_liftroots(T, Rs, p, s, r+s) : Rs;
  pr = powiu(p, r);prs = powiu(p, r+s); /* Usually, r=0, s=1, pr=1, pru=p */
  if(lgefint(prs)>3)  /* ULONG_MAX < p^(r+s), usually occur */
  {
    for(k=1;k<=n_T;k++)
    {
      long itk = kT[k];
      gel(vT, itk) = r ? RgX_to_FpX(RgX_Rg_mul(gel(vT, itk), pr), prs):
                         RgX_to_FpX(gel(vT, itk), prs);
    }
    Data3 = mkvecn(12, vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs,
                   mkvecsmalln(6, n, r, s, n_t, mitk, d), kTdiv);
  }
  else  /* p^(r+s) < ULONG_MAX, frequently occur */
  {
    ulong upr = itou(pr), uprs = itou(prs);
    for(k=1;k<=n_T;k++)
    {
      long itk = kT[k];
      gel(vT, itk) = r ? RgX_to_Flx(RgX_muls(gel(vT, itk), upr), uprs):
                         RgX_to_Flx(gel(vT, itk), uprs);
    }
    Rs = ZV_to_nv(Rs);Rrs = ZV_to_nv(Rrs);
    Data3 = mkvecn(12, vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs,
                   mkvecsmalln(6, n, r, s, n_t, mitk, d), kTdiv);
  }
  return Data3;
}

/* Data = [GHgen, GH, fn, p, [n, d, f, m]] */
static GEN
FpX_factcyclo_newton_general_new(GEN Data)
{
  pari_sp av = avma;
  GEN GH = gel(Data, 2), Data2, pols;
  long i, f = mael(Data, 5, 3), m = mael(Data, 5, 4);
  pari_timer ti;

  if(m!=1) m = f;
  pols = cgetg(1+m, t_VEC);
  Data2 = newton_general_new_pre(Data);
if (DEBUGLEVEL >= 6) timer_start(&ti);
  for(i=1;i<=m;i++)
    gel(pols, i) = FpX_pol_newton_general_new(Data2, GH[i]);
if (DEBUGLEVEL >= 6) timer_printf(&ti, "FpX_pol_newton_general_new");
  return gerepilecopy(av, pols);
}

/*  Data=[vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs,
*        [n, r, s, n_t, mitk, d], polcyclo_n] */
static GEN
FpX_pol_newton_general_new2(GEN Data, long k)
{
  GEN i_t = gel(Data, 5), p = gel(Data, 7), pu = gel(Data, 8);
  long i, d = mael(Data, 11, 6);
  GEN polcyclo_n = gel(Data, 12), S = cgetg(2+d, t_VEC), v_t_p, P;

  v_t_p = Fp_mk_v_t_p2(Data, k);
  if( DEBUGLEVEL == 3) err_printf("v_t_p=%Ps\n",v_t_p);
  gel(S, 1) = utoi(d);
  for(i=1;i<=d;i++) gel(S, 1+i) = gel(v_t_p, i_t[i]);
  P = FpX_red(FpX_fromNewton(RgV_to_RgX(S, 0), pu), p);
  if(degpol(FpX_rem(polcyclo_n, P, p))>=0)
    pari_err(e_MISC,"FpX_pol_newton_general_new2 failed");
  return P;
}

/* Data = [GHgen, GH, fn, p, [n, d, f, m]] */
static GEN
FpX_factcyclo_newton_general_new2(GEN Data)
{
  pari_sp av = avma;
  GEN p = gel(Data, 4), Data2, pols;
  long i, n = mael(Data, 5, 1), f = mael(Data, 5, 3), m = mael(Data, 5, 4);
  pari_timer ti;

  if(m!=1) m = f;
  pols = cgetg(1+m, t_VEC);
  Data2 = newton_general_new_pre2(Data);
  Data2 = vec_append(Data2, FpX_polcyclo(n, p));
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  for(i=1;i<=m;i++)
    gel(pols, i) = FpX_pol_newton_general_new2(Data2, i);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "FpX_pol_newton_general_new2");
  return gerepilecopy(av, pols);
}

/*  Data=[vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs,
*        [n, r, s, n_t, mitk, d], div, polcyclo_n] */
static GEN
FpX_pol_newton_general_new3(GEN Data, long k)
{
  GEN i_t = gel(Data, 5), p = gel(Data, 7), pu = gel(Data, 8);
  GEN polcyclo_n = gel(Data, 13);
  long i, d = mael(Data, 11, 6);
  GEN S = cgetg(2+d, t_VECSMALL), v_t_p, P;

  v_t_p = Fp_mk_v_t_p3(Data, k);
  if( DEBUGLEVEL == 3) err_printf("v_t_p=%Ps\n",v_t_p);
  gel(S, 1) = utoi(d);
  for(i=1;i<=d;i++) gel(S, 1+i) = gel(v_t_p, i_t[i]);
  P = FpX_red(FpX_fromNewton(RgV_to_RgX(S, 0), pu), p);
  if(degpol(FpX_rem(polcyclo_n, P, p))>=0)
    pari_err(e_MISC,"FpX_pol_newton_general_new3 failed");
  return P;
}

/* Data = [GHgen, GH, fn, p, [n, d, f, m]] */
static GEN
FpX_factcyclo_newton_general_new3(GEN Data)
{
  pari_sp av = avma;
  GEN p = gel(Data, 4), Data2, pols;
  long n = mael(Data, 5, 1), f = mael(Data, 5, 3), m = mael(Data, 5, 4);
  long i;
  pari_timer ti;

  if(m!=1) m = f;
  pols = cgetg(1+m, t_VEC);
  Data2 = newton_general_new_pre3(Data);
  /* Data2 = [vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs,
              [n, r, s, n_t, mitk, d], div] */

  Data2 = vec_append(Data2, FpX_polcyclo(n, p));
if (DEBUGLEVEL >= 6) timer_start(&ti);
  for(i=1;i<=m;i++)
    gel(pols, i) = FpX_pol_newton_general_new3(Data2, i);
if (DEBUGLEVEL >= 6) timer_printf(&ti, "FpX_pol_newton_general_new3");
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
  if (DEBUGLEVEL >= 6)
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
  pari_timer ti;

  if(m!=1) m = f;
  if(m!=1 && GH==NULL) /* FpX_factcyclo_fact is used */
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
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  do X = FpXQ_pow(random_FpX(degpol(T), varn(T), p), pd_n, T, p);
  while(lg(X)<3 || equaliu(FpXQ_order(X, fa, T, p), n)==0); /* find zeta_n */
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "find X");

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
  if (DEBUGLEVEL >= 6) timer_start(&ti);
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
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "FpXQXV_prod");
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
  else if(flag&USE_GALOISSUBCYCLO)
  {
    if (DEBUGLEVEL >= 6) timer_start(&ti);
    GEN G = galoissubcyclo(utoi(n), utoi(pmodn), 3, 0);
    if (DEBUGLEVEL >= 6) timer_printf(&ti, "galoissubcyclo");
    T = gel(G, 1);
    F = galoispol_new(G, n, p, d, nf, g);
  }
  else /* flag==0 */
    F = gausspol(T, H, N, p, d, nf, g);
  r = RgX_den_pval(F, p);
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  Rs = FpX_roots(T, p); /* FpX_roots returns sorted roots */
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "FpX_roots, deg=%ld", degpol(T));
  for(s=1;lg(Rs)!=nf+1;s++) Rs = ZpX_roots_nonsep(T, Rs, p, s);
  if (DEBUGLEVEL >= 2) err_printf("(u,s,r)=(%ld,%ld,%ld)\n",u,s,r);
  pr = powiu(p, r);prs = powiu(p, r+s); /* Usually, r=0, s=1, pr=1, prs=p */
  F = r ? RgX_to_FpX(RgX_Rg_mul(F, pr), prs) : RgX_to_FpX(F, prs);
  Data = mkvec4(T, F, Rs, mkvecsmalln(6, d, nf, g, r, s, u));
  return gerepilecopy(av, FpX_factcyclo_newton_pre(Data, N, p, m));
}

static GEN
FpX_split(ulong n, GEN p, long f, long m)
{
  pari_sp av = avma;
  long i;
  GEN v = cgetg(1+m, t_VEC);
  GEN C = (m==1) ? const_vecsmall(1, 1) : znstar_0(n); /* (Z/nZ)^* */
  GEN z_n = rootsof1u_Fp(n, p);
  GEN vx = Fp_powers(z_n, (m==1)?1:n, p)+1;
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
    if(flag&USE_FACT_GEN)
      v = FpX_factcyclo_gen(NULL, n, p, m);
    else if(flag&USE_FACT_POWER)
      v = FpX_factcyclo_newton_power(N, p, m, flag);
    else  /* include USE_FACT_CHOOSE */
      v = x ? FpX_factcyclo_newton_power(N, p, m, flag) :
              FpX_factcyclo_gen(NULL, n, p, m);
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
  GEN P = cgetg(lgH, t_MAT), U, Ui;

  for (i = 1; i < lgH; i++) gel(P, i) = Zideallog(G, utoi(gH[i]));
  GEN cycGH = ZV_to_nv(ZM_snf_group(hnfmodid(P, cycG), &U, &Ui));
  long expG = itou(gel(cycG, 1));
  GEN gG = ZV_to_Flv(znstar_get_gen(G), n);
  GEN gGH = Flv_FlvV_factorback(gG, ZM_to_Flm(Ui, expG), n);
  return mkvec2(gGH, cycGH);
}

static void
header(GEN fn, long n, long d, long f, GEN p, GEN action, GEN GHgen, long flag)
{
  GEN EL = gel(fn, 1), E = gel(fn, 2);
  long i, l = lg(EL)-1;
  if(flag==0) /* 1st output */
  {
    err_printf("n=%lu=",n);
    for(i=1;i<=l;i++)
    {
      long el = EL[i], e = E[i];
      err_printf("%ld",el);
      if(e>1) err_printf("^%ld",e);
      if(i<l) err_printf("*");
    }
    err_printf(", p=%Ps, phi(%lu)=%lu*%lu\n", p, n, d, f);
    err_printf("(n,d,f) : (%ld,%ld,%ld) --> ",n,d,f);
  }
  else /* 2nd output */
  {
    GEN cycGH = zv_to_ZV(gel(GHgen, 2)), gGH = zv_to_ZV(gel(GHgen, 1));
    err_printf("(%ld,%ld,%ld)  action=%Ps\n", n, d, f, zv_to_ZV(action));
    err_printf("G(K/Q)=%Ps gen=%Ps\n", cycGH, gGH);
  }
}

static GEN
FpX_factcyclo_just_conductor(ulong n, GEN p, ulong m, long flag)
{
  GEN fn = factoru(n), EL = gel(fn, 1), E = gel(fn, 2);
  long phin = eulerphiu_fact(fn), pmodn = umodiu(p, n);
  long d = Fl_order(pmodn, phin, n), f = phin/d;
  GEN H = znstar_generate(n, mkvecsmall(pmodn));
  GEN GH = znstar_cosets(n, phin, H); /* representatives of G/H */
  GEN GHgen = get_GH_gen(n, pmodn);  /* gen and order of G/H */
  GEN action = set_action(fn, p, d, f);
  GEN Data = mkvec5(GHgen, GH, fn, p, mkvecsmall4(n, d, f, m));

  if (DEBUGLEVEL >= 1) header(fn, n, d, f, p, action, GHgen, 1);
  if(d==1) /* may occur. f==1 is already handled in FpX_factcyclo */
    return FpX_split(n, p, f, m);
  else if(flag&USE_GEN)
    return FpX_factcyclo_gen(GH, n, p, m);
  else if(flag&USE_FACT)
    return FpX_factcyclo_fact(n, p, m, flag, action);
  else if(flag&USE_NEWTON_GENERAL)
    return FpX_factcyclo_newton_general(Data);
  else if(flag&USE_NEWTON_GENERAL_NEW)
    return FpX_factcyclo_newton_general_new(Data);
  else if(flag&USE_NEWTON_GENERAL_NEW2)
    return FpX_factcyclo_newton_general_new2(Data);
  else if(flag&USE_NEWTON_GENERAL_NEW3)
    return FpX_factcyclo_newton_general_new3(Data);
  else if((flag&USE_NEWTON_POWER) && lg(EL)==2) /* n is prime power */
    return FpX_factcyclo_prime_power(EL[1], E[1], p, m, flag);

  if(action[GENERAL])
    return FpX_factcyclo_gen(GH, n, p, m);
  else if(action[NEWTON_POWER])
    return FpX_factcyclo_prime_power(EL[1], E[1], p, m, flag);
  else if(action[NEWTON_GENERAL])
    return FpX_factcyclo_newton_general(Data);
  else if(action[NEWTON_GENERAL_NEW])
    return FpX_factcyclo_newton_general_new3(Data);
  else
    return FpX_factcyclo_fact(n, p, m, flag, action);
}

GEN
FpX_factcyclo(ulong n, GEN p, ulong m, ulong flag)
{
  pari_sp av = avma;
  GEN fn = factoru(n), z;
  long phin = eulerphiu_fact(fn), pmodn = umodiu(p, n);
  long d = Fl_order(pmodn, phin, n), f = phin/d, fK;

  if (DEBUGLEVEL >= 1) header(fn, n, d, f, p, NULL, NULL, 0);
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
*  GH=G/H={g_1, ... ,g_f}
*  Data = [GHgen, GH, fn, p, [n, d, f, m]] */
static GEN
Flx_factcyclo_newton_general(GEN Data)
{
  pari_sp av = avma;
  GEN GH = gel(Data, 2), fn = gel(Data, 3), p = gel(Data, 4);
  long up = p[2], n = mael(Data, 5, 1), pmodn = up%n;
  long d = mael(Data, 5, 2), f = mael(Data, 5, 3), m = mael(Data, 5, 4);
  long i, k, n_T, mitk, r, s = 0, u = 1;
  GEN vT, kT, H, i_t, T, d0d1, Data2, Data3, R, Rs, pr, pu, pru, pols;
  pari_timer ti;

  if(m!=1) m = f;
  pols = cgetg(1+m, t_VEC);
  for(pu=p;cmpiu(pu,d)<=0;u++) pu =muliu(pu, up);  /* d<pu, pu=p^u */

  H = Fl_powers(pmodn, d-1, n); /* H=<p> */
  i_t = get_i_t(n, pmodn); /* i_t[1+i]=k ==> t_i=t_k */
  kT = get_kT(i_t, d);n_T = lg(kT)-1;mitk = kT[n_T];
  if (DEBUGLEVEL == 2) err_printf("kT=%Ps %ld elements\n",kT,n_T);
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  T = galoissubcyclo(utoi(n), utoi(pmodn), 0, 0);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "galoissubcyclo");
  d0d1 = get_d0_d1(absi(RgX_disc(T)), fn); /* d0*T_k(x) is in Z[x] */
  Data2 = mkvecn(6, H, GH, i_t, d0d1, kT, mkvecsmalln(5, n, d, f, n_T, mitk));
  vT = get_vT(Data2);
  if (DEBUGLEVEL == 4) err_printf("vT=%Ps\n",vT);
  if (DEBUGLEVEL == 2) size_vT(vT, kT, n_T);
  r = RgXV_den_pval(vT, kT, p);
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  Rs = FpX_roots(T, p); /* FpX_roots returns sorted roots */
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "FpX_roots, deg=%ld", degpol(T));
  for(s=1;lg(Rs)!=f+1;s++) Rs = ZpX_roots_nonsep(T, Rs, p, s);
  if (DEBUGLEVEL >= 2) err_printf("(u,s,r)=(%ld,%ld,%ld)\n",u,s,r);
  if(r+u<s) pari_err(e_MISC,"T(x) is not separable mod p^(r+u)");
  /* R and vT are mod p^(r+u) */
  R = (r+u==s) ? Rs : ZV_sort(ZX_Zp_liftroots(T, Rs, p, s, r+u));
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
    Data3 = mkvecn(6, vT, polcyclo_n, p, pr, pu, pru);
    for(i=1;i<=m;i++)
      gel(pols, i) = ZX_to_nx(FpX_pol_newton_general(Data2, Data3, gel(R, i)));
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
    Data3 = mkvec3(vT, polcyclo_n, mkvecsmall4(up, upr, upu, upru));
    R = ZV_to_nv(R);
if (DEBUGLEVEL >= 6) timer_start(&ti);
    for(i=1;i<=m;i++)
      gel(pols, i) = Flx_pol_newton_general(Data2, Data3, R[i]);
if (DEBUGLEVEL >= 6) timer_printf(&ti, "Flx_pol_newton_general");
    return gerepilecopy(av, pols);
  }
}

/*  Data = [v_t_p, i_t, polcyclo_n, p, pu, [n, d]] */
static GEN
Flx_pol_newton_general_new(GEN Data, long k)
{
  GEN v_t_p = gel(Data, 1), i_t = gel(Data, 2), polcyclo_n = gel(Data, 3);
  GEN p = gel(Data, 4), pu = gel(Data, 5);
  long n = mael(Data, 6, 1), d = mael(Data, 6, 2), i;
  GEN S = cgetg(2+d, t_VECSMALL), P;

  S[1] = d;
  for(i=1;i<=d;i++) S[1+i] = v_t_p[i_t[Fl_mul(k, i, n)]];
  P = Flx_red(Flx_fromNewton(Flv_to_Flx(S, 0), pu[2]), p[2]);
  if(degpol(Flx_rem(polcyclo_n, P, p[2]))>=0)
    pari_err(e_MISC,"Flx_pol_newton_general_new failed");
  return P;
}

/* Data = [GHgen, GH, fn, p, [n, d, f, m]] */
static GEN
Flx_factcyclo_newton_general_new(GEN Data)
{
  pari_sp av = avma;
  GEN GH = gel(Data, 2), p = gel(Data, 4), N = gel(Data, 5), Data2, pu, pols;
  long d = N[2], f = N[3], m = N[4], up = p[2], i, u;
  pari_timer ti;

  if(m!=1) m = f;
  pols = cgetg(1+m, t_VEC);
  for(pu=p;cmpiu(pu,d)<=0;u++) pu =muliu(pu, up);  /* d<pu, pu=p^u */
  Data2 = newton_general_new_pre(Data);

  if(lgefint(pu)>3)  /* ULONG_MAX < p^u, probably not occur */
  {
    for(i=1;i<=m;i++)
      gel(pols, i) = ZX_to_nx(FpX_pol_newton_general_new(Data2, GH[i]));
    return gerepilecopy(av, pols);
  }
  else
  {
if (DEBUGLEVEL >= 6) timer_start(&ti);
    for(i=1;i<=m;i++)
      gel(pols, i) = Flx_pol_newton_general_new(Data2, GH[i]);
if (DEBUGLEVEL >= 6) timer_printf(&ti, "Flx_pol_newton_general_new");
    return gerepilecopy(av, pols);
  }
}

/*  Data=[vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs,
*        [n, r, s, n_t, mitk, d], polcyclo_n] */
static GEN
Flx_pol_newton_general_new2(GEN Data, long k)
{
  GEN i_t = gel(Data, 5), p = gel(Data, 7), pu = gel(Data, 8);
  GEN prs = gel(Data, 10), polcyclo_n = gel(Data, 12);
  long i, d = mael(Data, 11, 6);
  GEN S = cgetg(2+d, t_VECSMALL), v_t_p, P;

  v_t_p = (lgefint(prs)>3) ? ZV_to_nv(Fp_mk_v_t_p2(Data, k))
                           : Fl_mk_v_t_p2(Data, k);
  if( DEBUGLEVEL == 3) err_printf("v_t_p=%Ps\n",v_t_p);
  S[1] = d;
  for(i=1;i<=d;i++) S[1+i] = v_t_p[i_t[i]];
  P = Flx_red(Flx_fromNewton(Flv_to_Flx(S, 0), pu[2]), p[2]);
  if(degpol(Flx_rem(polcyclo_n, P, p[2]))>=0)
    pari_err(e_MISC,"lx_pol_newton_general_new2 failed");
  return P;
}

/* Data = [GHgen, GH, fn, p, [n, d, f, m]] */
static GEN
Flx_factcyclo_newton_general_new2(GEN Data)
{
  pari_sp av = avma;
  GEN p = gel(Data, 4), Data2, pu, pols;
  long n = mael(Data, 5, 1), f = mael(Data, 5, 3), m = mael(Data, 5, 4);
  long i, up = p[2];
  pari_timer ti;

  if(m!=1) m = f;
  pols = cgetg(1+m, t_VEC);
  Data2 = newton_general_new_pre2(Data);pu = gel(Data2, 8);

  if(lgefint(pu)>3)  /* ULONG_MAX < p^u, probably not occur */
  {
    Data2 = vec_append(Data2, FpX_polcyclo(n, p));
    for(i=1;i<=m;i++)
      gel(pols, i) = ZX_to_nx(FpX_pol_newton_general_new2(Data2, i));
    return gerepilecopy(av, pols);
  }
  else
  {
    Data2 = vec_append(Data2, Flx_polcyclo(n, up));
if (DEBUGLEVEL >= 6) timer_start(&ti);
    for(i=1;i<=m;i++)
      gel(pols, i) = Flx_pol_newton_general_new2(Data2, i);
if (DEBUGLEVEL >= 6) timer_printf(&ti, "Flx_pol_newton_general_new2");
    return gerepilecopy(av, pols);
  }
}

/*  Data=[vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs,
*        [n, r, s, n_t, mitk, d], div, polcyclo_n] */
static GEN
Flx_pol_newton_general_new3(GEN Data, long k)
{
  GEN i_t = gel(Data, 5), p = gel(Data, 7), pu = gel(Data, 8);
  GEN prs = gel(Data, 10), polcyclo_n = gel(Data, 13);
  long i, d = mael(Data, 11, 6);
  GEN S = cgetg(2+d, t_VECSMALL), v_t_p, P;

  v_t_p = (lgefint(prs)>3) ? ZV_to_nv(Fp_mk_v_t_p3(Data, k))
                           : Fl_mk_v_t_p3(Data, k);
  if( DEBUGLEVEL == 3) err_printf("v_t_p=%Ps\n",v_t_p);
  S[1] = d;
  for(i=1;i<=d;i++) S[1+i] = v_t_p[i_t[i]];
  P = Flx_red(Flx_fromNewton(Flv_to_Flx(S, 0), pu[2]), p[2]);
  if(degpol(Flx_rem(polcyclo_n, P, p[2]))>=0)
    pari_err(e_MISC,"Flx_pol_newton_general_new2 failed");
  return P;
}

/* Data = [GHgen, GH, fn, p, [n, d, f, m]] */
static GEN
Flx_factcyclo_newton_general_new3(GEN Data)
{
  pari_sp av = avma;
  GEN p = gel(Data, 4), Data2, pu, pols;
  long n = mael(Data, 5, 1), f = mael(Data, 5, 3), m = mael(Data, 5, 4);
  long i, up = p[2];
  pari_timer ti;

  if(m!=1) m = f;
  pols = cgetg(1+m, t_VEC);
  Data2 = newton_general_new_pre3(Data);pu = gel(Data2, 8);
  /* Data2 = [vT, gGH, Rs, Rrs, i_t, kt, p, pu, pr, prs,
              [n, r, s, n_t, mitk, d], div] */

  if(lgefint(pu)>3)  /* ULONG_MAX < p^u, probably not occur */
  {
    Data2 = vec_append(Data2, FpX_polcyclo(n, p));
    for(i=1;i<=m;i++)
      gel(pols, i) = ZX_to_nx(FpX_pol_newton_general_new3(Data2, i));
    return gerepilecopy(av, pols);
  }
  else
  {
    Data2 = vec_append(Data2, Flx_polcyclo(n, up));
if (DEBUGLEVEL >= 6) timer_start(&ti);
    for(i=1;i<=m;i++)
      gel(pols, i) = Flx_pol_newton_general_new3(Data2, i);
if (DEBUGLEVEL >= 6) timer_printf(&ti, "Flx_pol_newton_general_new3");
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
    z = Flx_gcd(Flx_inflate(x1, n2), Flx_inflate(x2, n1), p);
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
  if (DEBUGLEVEL >= 6)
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

  if(m!=1) m = nf;
  if(m!=1 && GH==NULL) /* Flx_factcyclo_fact is used */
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
  if (DEBUGLEVEL >= 6) timer_start(&ti);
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
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "FlxqXV_prod");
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
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  Rs = FpX_roots(T, p0); /* FpX_roots returns sorted roots */
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "FpX_roots, deg=%ld", degpol(T));
  for(s=1;lg(Rs)!=nf+1;s++) Rs = ZpX_roots_nonsep(T, Rs, p0, s);
  if (DEBUGLEVEL >= 2) err_printf("(u,s,r)=(%ld,%ld,%ld)\n",u,s,r);
  pr = powuu(p, r);prs = powuu(p, r+s); /* Usually, r=0, s=1, pr=1, prs=p */
  F = r ? RgX_to_FpX(RgX_Rg_mul(F, pr), prs) : RgX_to_FpX(F, prs);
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
Flx_split(ulong n, ulong phin, ulong p, ulong f, ulong m)
{
  pari_sp av = avma;
  long i;
  GEN v = cgetg(1+m, t_VEC);
  GEN C = (m==1) ? const_vecsmall(1, 1) : znstar_0(n); /* (Z/nZ)^* */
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
  else if(d==1) v = Flx_split(n, phin, p, f, (m==1)?1:f);
  else if(el==2) v = Flx_factcyclo_gen(NULL, n, p, m); /* d==2 in this case */
  else
  {
    GEN N = mkvecsmall5(n, el, e0, phin, g);
    long x = use_newton(d, f);
    if(flag&USE_FACT_GEN)
      v = Flx_factcyclo_gen(NULL, n, p, m);
    else if(flag&USE_FACT_POWER)
      v = Flx_factcyclo_newton_power(N, p, m, flag);
    else  /* include USE_FACT_CHOOSE */
      v = x ? Flx_factcyclo_newton_power(N, p, m, flag) :
              Flx_factcyclo_gen(NULL, n, p, m);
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
  GEN GHgen = get_GH_gen(n, pmodn); /* gen and order of G/H */
  GEN action = set_action(fn, utoi(p), d, f);
  GEN Data = mkvec5(GHgen, GH, fn, utoi(p), mkvecsmall4(n, d, f, m));

  if (DEBUGLEVEL >= 1) header(fn, n, d, f, utoi(p), action, GHgen, 1);
  if(d==1) /* may occur. f==1 is already handled in Flx_factcyclo */
    return Flx_split(n, phin, p, f, m);
  else if(flag&USE_GEN)
    return Flx_factcyclo_gen(GH, n, p, m);
  else if(flag&USE_FACT)
    return Flx_factcyclo_fact(n, p, m, flag, action);
  else if(flag&USE_NEWTON_GENERAL)
    return Flx_factcyclo_newton_general(Data);
  else if(flag&USE_NEWTON_GENERAL_NEW)
    return Flx_factcyclo_newton_general_new(Data);
  else if(flag&USE_NEWTON_GENERAL_NEW2)
    return Flx_factcyclo_newton_general_new2(Data);
  else if(flag&USE_NEWTON_GENERAL_NEW3)
    return Flx_factcyclo_newton_general_new3(Data);
  else if((flag&USE_NEWTON_POWER) && lg(EL)==2) /* n is prime power */
    return Flx_factcyclo_prime_power(EL[1], E[1], p, m, flag);

  if(action[GENERAL])
    return Flx_factcyclo_gen(GH, n, p, m);
  else if(action[NEWTON_POWER])
    return Flx_factcyclo_prime_power(EL[1], E[1], p, m, flag);
  else if(action[NEWTON_GENERAL])
    return Flx_factcyclo_newton_general(Data);
  else if(action[NEWTON_GENERAL_NEW])
    return Flx_factcyclo_newton_general_new3(Data);
  else
    return Flx_factcyclo_fact(n, p, m, flag, action);
}

GEN
Flx_factcyclo(ulong n, ulong p, ulong m, ulong flag)
{
  pari_sp av = avma;
  GEN fn = factoru(n), z;
  long phin = eulerphiu_fact(fn), pmodn = p%n;
  long d = Fl_order(pmodn, phin, n), f = phin/d, fK;

  if( DEBUGLEVEL >= 1) header(fn, n, d, f, utoi(p), NULL, NULL, 0);
  if(m!=1) m = f;
  if(f == 1)
    {GEN P = polcyclo(n, 0);retmkvec(ZX_to_Flx(P, p));}
  else if(d==1)  /* p=1 (mod n), zeta_n in Z_p */
     return Flx_split(n, phin, p, f, m);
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
  GEN action;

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
    action = set_action(fn, p, d, f);
    z2 = mkvec3(utoi(n), utoi(d), utoi(f));
    z3 = vecsmall_to_vec(action);
  }
  return mkvec4(p, z1, z2, z3);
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
  else return gen_0;
}
