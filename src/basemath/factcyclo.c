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
*/

#include "pari.h"
#include "paripriv.h"

/*
#define DEBUGLEVEL 6
*/
#define USE_GAUSSPOL
#define CHECK_GAUSSPOL

struct _gen_order {unsigned gen : 1;unsigned ascent : 1;};

#define order_f_x(f, x) Fl_order(x, eulerphiu(f), f)
#define Flx_polcyclo(n, p) ZX_to_Flx(polcyclo(n ,0), p)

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
srh_x(GEN T, long n, long x)
{
  for (; x<n; x++) if (!T[x]) return x;
  return -1;
}

/*
* G is a cyclic group of order d. hat(G)=<chi>.
* chi, chi^p, ... , chi^(p^(d_chi-1)) are conjugate.
* {chi^j | j in C} are repre. of Q_p-congacy classes of inj. chars.
*
*  C is a set of representatives of H/<p>, where H=(Z/dZ)^*
*/
static GEN
set_C(long p, long d, long d_chi, long n_conj)
{
  long i, j, x, y, pmodd = p%d;
  GEN T = const_vecsmall(d, 0)+1;
  GEN C = cgetg(1+n_conj, t_VECSMALL);
  if(n_conj==1) {C[1] = 1;return C;}
  for (i=0, x=1; x >= 0; x = srh_x(T, d, x))
  {
    if (cgcd(x, d)==1) C[++i] = x;
    for (j=0, y=x; j<d_chi; j++) T[y=Fl_mul(y, pmodd, d)] = 1;
  }
  return C;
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

/* find prime el s.t. el=1 (mod n) and gcd((el-1)/n,n)=1 */
static ulong
next_el_n(ulong el, ulong n)
{
  if(n&1) n<<=1;
  for(el+=n;uisprime(el)==0 || ugcd((el-1)/n, n)>1;el+=n);
  return el;
}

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
  long j, k, el, g_el, z_n, pmodn = umodiu(p, n), t = 0, t_g = 0;

  for(el=n+1;el;el+=n)
    if(uisprime(el) && (T = RgX_to_Flx_safe(pol, el))) break;
  g_el = pgener_Fl(el);
  z_n = Fl_powu(g_el, (el-1)/n, el);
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

  for(i=1;i<l;i++) orders[i] = perm_order(gel(perms, i));
  for(i=1;i<r;i++)
  {
    long pe = upowuu(P[i], E[i]);
    for(j=1;j<l;j++) if(orders[j]%pe==0) break;
    gel(gen, i) = perm_pow(gel(perms, j), orders[j]/pe);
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
  F = galoispermtopol(G, perm_pow(perm, k));
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "galoispol");
  return gerepilecopy(av, F);
}

/*
*  n=odd prime power, F=Q(zeta_n), G=G(F/Q)=(Z/nZ)^*, H=<p>, K <--> H,
*  t_k=Tr_{F/K}(zeta_n^k).
*  g is a given generator of G(K/Q).
*  There exists a unique G(x) in Q[x] s.t. t_g=G(t_1).
*  return G(x) mod el as a vector assuming gcd((el-1)/n,n)==1, in which case
*  t_i==t_j in K <==> t_i==t_j in Z_el and Vandermonde mod el is regular.
*/
static GEN
gausspol_el(ulong n, GEN p, ulong d, ulong f, ulong g, ulong el)
{
  ulong g_el = pgener_Fl(el), z_n = Fl_powu(g_el, (el-1)/n, el);
  ulong pmodn = umodiu(p, n), j, k;
  GEN vz_n, H, L = cgetg(1+f, t_VECSMALL), x = cgetg(1+f, t_VECSMALL), X;

  vz_n = Fl_powers(z_n, n-1, el)+1;
  H = Fl_powers(pmodn, d, n);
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

static GEN
get_G(long n, GEN p, long d, long f, long g, ulong el, long  k, GEN d0)
{
  GEN POL = cgetg(1+k, t_VEC), EL = cgetg(1+k, t_VECSMALL), G, M, x;
  long i;
  for(i=1;i<=k;i++)
  {
    el = next_el_n(el, n);
    x = gausspol_el(n, p, d, f, g, el);
    gel(POL, i) = d0 ? Flx_Fl_mul(x, umodiu(d0, el), el) : x;
    EL[i] = el;
  }
  G = nxV_chinese_center(POL, EL, &M);
  retmkvec3(G, M, utoi(el));
}

static GEN
gausspol(GEN T, GEN N, GEN p, ulong d, ulong f, ulong g)
{
  pari_sp av = avma;
  long n = N[1], el0 = N[2];
  GEN F1, G1, G2, M1, M2, G;
  GEN dT = absi(RgX_disc(T));
  GEN x = (Z_lval(dT, el0)&1)?diviuexact(dT, el0):dT;
  GEN d0 = sqrti(x);  /* d0*F is in Z[X] */
  ulong k, el, start = logint(d0, gen_2)/(BITS_IN_HALFULONG-1)+1;
  pari_timer ti;

  start = usqrt(2*start);
  k = (start*(start-1))/2+1;
  el = start_el_n(n);

  if (DEBUGLEVEL >= 6) timer_start(&ti);
  G = get_G(n, p, d, f, g, el, k, d0);
  G1 = gel(G, 1);M1 = gel(G, 2);el = itou(gel(G, 3));
  for(k=start;k;k++)
  {
    G = get_G(n, p, d, f, g, el, k, d0);
    G2 = gel(G, 1);M2 = gel(G, 2);el = itou(gel(G, 3));
    G2 = ZX_chinese_center(G1, M1, G2, M2);M2 = mulii(M1, M2);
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

static ulong
eulerphi_fact(GEN f)
{     
  GEN P = gel(f,1), E = gel(f,2);
  long i, m = 1, l = lg(P); 
  for (i = 1; i < l; i++)
  {  
    ulong p = mael(P,i,2), e = mael(E,i,2);
    if (!e) continue;
    if (p == 2)
    { if (e > 1) m <<= e-1; }
    else
    { 
      m *= (p-1);
      if (e > 1) m *= upowuu(p, e-1);
    }
  }
  return m;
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
*  receive x mod p^r and return x mod p^n.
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
#if defined(USE_GAUSSPOL) && defined(CHECK_GAUSSPOL)
  if(degpol(FpX_rem(RgX_polcyclo_el_e(el, e), P, p))>=0)
    pari_err(e_MISC,"FpX_pol_newton: gausspol failed");
#endif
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
#if defined(USE_GAUSSPOL) && defined(CHECK_GAUSSPOL)
  if(degpol(Flx_rem(Flx_polcyclo_el_e(el, e), P, p))>=0)
    pari_err(e_MISC,"Flx_pol_newton: gausspol failed");
#endif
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
*  gcd(n1,n2)=1, d = lcm(d1,d2), nf = phi(n1)*phi(n2)/d.
*  phi(n1) = d1*nf1, phi(n2) = d2*nf2.
*/
static GEN
Flx_factcyclo_lift(long n1, GEN v1, long n2, GEN v2, long p, long m)
{
  pari_sp av = avma;
  long d1 = degpol(gel(v1, 1)), lv1 = lg(v1), nf1 = eulerphiu(n1)/d1;
  long d2 = degpol(gel(v2, 1)), lv2 = lg(v2), nf2 = eulerphiu(n2)/d2;
  long d = ulcm(d1, d2), nf = (d1*nf1*d2*nf2)/d, need_factor = (nf!=nf1*nf2);
  long i, j, k = 0;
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
      GEN z = Flx_gcd(Flx_inflate(x1, n2), Flx_inflate(x2, n1), p);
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
                       d1, nf1, d2, nf2, d1*d2, nf1*nf2, d, nf);
  return gerepilecopy(av, v);
}

/*
*  factor polcyclo(n) mod p based on an idea of Bill Allombert.
*  return one factor if m==1.
*  return all factors if m!=1.
*/
static GEN
Flx_factcyclo_gen(ulong n, ulong p, ulong m)
{
  pari_sp av = avma;
  GEN fa = factorint(utoi(n), 0), p0 = utoi(p);
  GEN T, X, pd_n, v, pols, C;
  long i, j, d, nf, pmodn = p%n, phin = eulerphi_fact(fa);
  pari_timer ti;

  d = order_f_x(n, pmodn);nf = phin/d;
  if (DEBUGLEVEL >= 6) err_printf("phi(%ld)=%ld*%ld\n", n, d, nf); 
  if(nf == 1) {GEN P = polcyclo(n, 0);retmkvec(ZX_to_Flx(P, p));}
  if(m!=1) m = nf;

  pols = cgetg(1+m, t_VEC);
  v = cgetg(1+d, t_VEC);
  C = (m==1) ? const_vecsmall(1, 1) : set_C(pmodn, n, d, nf);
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
        gmael(v, j, 2) = Flx_neg(gel(vX, Fl_mul(C[i], vp[j], n)), p);
      }
      gel(pols, i) = FlxX_to_Flx(FlxqXV_prod(v, T, p));
    }
  }
  return gerepilecopy(av, pols);
}

/*
*  factor polcyclo(n) mod p using Gaussian period
*  n = el^e, p^d=1 (mod el) with d | (el-1) and p^d=1 (mod n)
*/
static GEN
Flx_factcyclo_newton(GEN N, ulong p, ulong m)
{
  pari_sp av = avma;
  long n = N[1], el = N[2], phin = N[4], g = N[5];
  GEN Rs, T, F, Data, pr, prs, pu, y, p0 = utoi(p);
  long pmodn = p%n, pmodel = p%el;
  long d, nf, r, s = 0, u = 1;

  d = order_f_x(el, pmodel);nf = phin/d;
  if (DEBUGLEVEL >= 6) err_printf("phi(%ld)=%ld*%ld\n", n, d, nf); 
  if(nf == 1) {GEN P = polcyclo(n, 0);retmkvec(ZX_to_Flx(P, p));}
  for(y=p0;cmpiu(y,d)<=0;u++) y=muliu(y,p);  /* d < p^u */

  T = galoissubcyclo(utoi(n), utoi(pmodn), 0, 0);
#ifdef USE_GAUSSPOL
  F = gausspol(T, N, p0, d, nf, g);
#else
  F = galoispol(T, n, p0, d, nf, g);
#endif
  r = RgX_den_pval(F, p0);
  Rs = FpX_roots(T, p0); /* FpX_roots returns sorted roots */
  for(s=1;lg(Rs)!=nf+1;s++) Rs = ZpX_roots_nonsep(T, Rs, p0, s);
  pr = powuu(p, r);prs = powuu(p, r+s); /* Usually, r=0, s=1, pr=1, prs=p */
  F = r ? RgX_to_FpX(RgX_Rg_mul(F, pr), prs) : RgX_to_FpX(F, prs);
#ifdef DEBUG
  err_printf("Flx_factcyclo_newton:(r,s)=(%ld,%ld)\n",r,s); 
#endif
  pu = powuu(p, u);
  if(lgefint(pu)>3)  /* ULONG_MAX < p^u, probably not occur */
  {
    GEN Data = mkvec4(T, F, Rs, mkvecsmalln(6, d, nf, g, r, s, u));
    GEN z = FpX_factcyclo_newton_pre(Data, N, p0, m);
    long i, l = lg(z);GEN pols = cgetg(l, t_VEC);
    for(i=1;i<l;i++) gel(pols, i) = ZX_to_Flx(gel(z, i), p);
    return gerepilecopy(av, pols);
  }

  if(m!=1) m = nf;
  Data = mkvec4(T, F, Rs, mkvecsmalln(6, d, nf, g, r, s, u));
  return gerepilecopy(av, Flx_factcyclo_newton_pre(Data, N, p, m));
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
*/
static GEN
set_e0_e1(ulong el, ulong e, GEN p)
{
  ulong s, d0, d, e0, e1, n, phin, g, up = (lgefint(p)==3)?p[2]:0;

  if(el==2)
  {
    ulong pmod4 = up ? up&3 : p[2]&3;
    if(pmod4==3)  /* p+1 = 0 (mod 4) */
    {
      s = up ? vals(up+1) : vali(addiu(p, 1));
      if(e==1) d = 1;
      else if(e<=s) d = 2;
      else d = 1L<<(e-s);
      if(e<=s+1) {e0 = e;e1 = 0;}
      else {e0 = s+1;e1= e-s-1;}
      d0 = (e==1)?1:2;
    }
    else  /* p-1 = 0 (mod 4) */
    {
      s = up ? vals(up-1) : vali(subiu(p, 1));
      d = (e<=s)?1:1L<<(e-s);
      if(e<=s) {e0 = e;e1 = 0;}
      else {e0 = s;e1= e-s;}
      d0 = 1;
    }
    phin = 1L<<(e0-1);
  }
  else  /* el is odd */
  {
    ulong pmodel = up ? up%el : umodiu(p, el);
    d = d0 = order_f_x(el, pmodel);
    s = Z_lval(subiu(powiu(p, d0), 1), el);
    if(s<e) d *= upowuu(el, e-s);
    if(e<=s) {e0 = e;e1 = 0;}
    else {e0 = s;e1= e-s;}
    phin = (el-1)*upowuu(el, e0-1);
  }
  n = upowuu(el, e0);
  g = (el==2) ? 1 : pgener_Zl(el);
  return mkvecsmall5(n, e0, e1, phin, g);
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

static GEN
Flx_factcyclo_prime_power(long el, long e, long p, long m)
{
  pari_sp av = avma;
  GEN z = set_e0_e1(el, e, utoi(p)), v;
  long n = z[1], e0 = z[2], e1 = z[3], phin = z[4], g = z[5];
  if(el==2) v = Flx_factcyclo_gen(n, p, m);
  else
  {
    GEN N = mkvecsmall5(n, el, e0, phin, g);
    long d = order_f_x(el, p%el), f = phin/d, x = use_newton(d, f);
    v = x ? Flx_factcyclo_newton(N, p, m) : Flx_factcyclo_gen(n, p, m);
  }
  if(e1)
  {
    long i, l = lg(v), ele1 = upowuu(el, e1);
    for(i=1;i<l;i++) gel(v, i) = Flx_inflate(gel(v, i), ele1);
  }
  return gerepilecopy(av, v);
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

static struct _gen_order
gen_ascent(GEN fa, GEN p, long d, long f)
{
  struct _gen_order gen ={1,1};
  if(d <= 20) return gen;
  GEN EL = gel(fa, 1), E = gel(fa, 2);
  long i, l = lg(EL), d0, f0, d1, f1, m0 = 0, m1 = 0;
  GEN D = cgetg(l, t_VECSMALL), F = cgetg(l, t_VECSMALL);
  d0 = f0 = 1;
  for(i=1;i<l;i++)
  {
    long el = EL[i], e = E[i];
    long ni = upowuu(el, e), phini = (el==2)?(1<<(e-1)):(el-1)*upowuu(el, e-1);
    long di = order_f_x(ni, umodiu(p, ni)), fi = phini/di;
    D[i] = di;F[i] = fi;
    d0 *= di;f0 *= fi;
    if (DEBUGLEVEL >= 6) err_printf("(%ld,%ld), ",di,fi);
  }
  if (DEBUGLEVEL >= 6) err_printf("(d0,f0)=(%ld,%ld)\n",d0,f0);
  if(d <= 30 && d < d0) return gen;
  if(d0 <= 3*d) gen.gen = 0;
  else if(d <= 200) return gen;
  else if(d0 <= 10*d) gen.gen = 0;
  else if(d <= 500) return gen;
  else if(d0 <= 20*d) gen.gen = 0;
  else if(d <= 2000) return gen;
  else gen.gen = 0;
  if(l<=3) return gen;

  d0 = f0 = 1;
  for(i=1;i<l;i++)
  {
    long di = D[i], fi = F[i];
    long d = ulcm(d0, di), f = (d0*di*f0*fi)/d;
    d1 = d0*di;f1 = f0*fi;
    d0 = d;f0 = f;
    m0 += d1*d1*f1;
    if (DEBUGLEVEL >= 6) err_printf("(%ld,%ld), ",d1,f1);
  }
  if (DEBUGLEVEL >= 6) err_printf("(d0,f0)=(%ld,%ld)\n",d0,f0);
  d0 = f0 = 1;
  for(i=l-1;i>=1;i--)
  {
    long di = D[i], fi = F[i];
    long d = ulcm(d0, di), f = (d0*di*f0*fi)/d;
    d1 = d0*di;f1 = f0*fi;
    d0 = d;f0 = f;
    m1 += d1*d1*f1;
    if (DEBUGLEVEL >= 6) err_printf("(%ld,%ld), ",d1,f1);
  }
  if (DEBUGLEVEL >= 6) err_printf("(d0,f0)=(%ld,%ld)\n",d0,f0);
  if (DEBUGLEVEL >= 6) err_printf("(m0,m1)=(%lu,%lu) %ld\n",m0,m1,m0<=m1);
  if (DEBUGLEVEL >= 6) {gen.gen = 0;return gen;}
  gen.ascent = (m0<=m1);
  return gen;

}

GEN
Flx_factcyclo(ulong n, ulong p, ulong m)
{
  pari_sp av = avma;
  GEN fa = factoru(n), EL = gel(fa, 1), E = gel(fa, 2), v1, v2;
  long l = lg(EL), i, n1, n2, d, nf, phin = eulerphiu_fact(fa), pmodn = p%n;
  struct _gen_order gen;long ascent;

  d = order_f_x(n, pmodn);nf = phin/d;
  if (DEBUGLEVEL >= 6) debug_out(fa, n, d, nf, utoi(p));
  if(m!=1) m = nf;
  if(nf == 1)
    {GEN P = polcyclo(n, 0);retmkvec(ZX_to_Flx(P, p));}
  else if(d==1)  /* p=1 (mod n), zeta_n in Z_p */
  {
    GEN v = cgetg(1+m, t_VEC);
    GEN C = (m==1) ? const_vecsmall(1, 1) : set_C(1, n, d, nf);
    long x = Fl_powu(pgener_Fl(p), (p-1)/n, p);
    GEN vx = Fl_powers(x, (m==1)?1:n, p)+1;
    for(i=1;i<=m;i++)
    {
      gel(v, i) = polx_Flx(0);
      mael(v, i, 2) = Fl_neg(vx[C[i]], p);
    }
    return v;
  }
  gen = gen_ascent(fa, utoi(p), d, nf);
  if(gen.gen) return gerepilecopy(av, Flx_factcyclo_gen(n, p, m));
  ascent = gen.ascent;
  n1 = ascent ? upowuu(EL[1], E[1]):upowuu(EL[l-1], E[l-1]);
  v1 = ascent ? Flx_factcyclo_prime_power(EL[1], E[1], p, m)
              : Flx_factcyclo_prime_power(EL[l-1], E[l-1], p, m);
  for(i=2;i<l;i++)
  {
    n2 = ascent ? upowuu(EL[i], E[i]):upowuu(EL[l-i], E[l-i]);
    v2 = ascent ? Flx_factcyclo_prime_power(EL[i], E[i], p, m)
                : Flx_factcyclo_prime_power(EL[l-i], E[l-i], p, m);
    v1 = Flx_factcyclo_lift(n1, v1, n2, v2, p, m);
    n1 *= n2;
  }
  return gerepilecopy(av, v1);
}

static GEN
polx_FpXX(long v, long sv)
{
  GEN z = cgetg(4, t_POL);
  z[1] = evalsigne(1) | evalvarn(v);
  gel(z,2) = pol_0(sv);
  gel(z,3) = pol_1(sv); return z;
}

static GEN
ZXX_evalx0(GEN y)
{
  long i, l = lg(y);
  GEN z = cgetg(l,t_POL); z[1] = y[1];
  for(i=2; i<l; i++)
  {
    GEN yi = gel(y,i);
    gel(z,i) = typ(yi)==t_INT? yi: constant_coeff(yi);
  }
  return ZX_renormalize(z,l); 
}

/*
*  gcd(n1,n2)=1, d = lcm(d1,d2), nf = phi(n1)*phi(n2)/d.
*  phi(n1) = d1*nf1, phi(n2) = d2*nf2.
*/
static GEN
FpX_factcyclo_lift(long n1, GEN v1, long n2, GEN v2, GEN p, long m)
{
  pari_sp av = avma;
  long d1 = degpol(gel(v1, 1)), lv1 = lg(v1), nf1 = eulerphiu(n1)/d1;
  long d2 = degpol(gel(v2, 1)), lv2 = lg(v2), nf2 = eulerphiu(n2)/d2;
  long d = ulcm(d1, d2), nf = (d1*nf1*d2*nf2)/d, need_factor = (nf!=nf1*nf2);
  long i, j, k = 0;GEN z = NULL;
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
                       d1, nf1, d2, nf2, degpol(z), nf1*nf2, d, nf);
  return gerepilecopy(av, v);
}

static GEN
FpX_factcyclo_gen(long n, GEN p, long m)
{
  pari_sp av = avma;
  GEN fa = factorint(utoi(n), 0);
  GEN A, T, X, pd_n, v, pols, C;
  long i, j, d, nf, pmodn = umodiu(p, n), phin = eulerphi_fact(fa);

  d = order_f_x(n, pmodn);nf = phin/d;
  if (DEBUGLEVEL >= 6) err_printf("phi(%lu)=%lu*%lu\n", n, d, nf); 
  if(nf == 1) {GEN P = polcyclo(n, 0);retmkvec(FpX_red(P, p));}
  if(m!=1) m = nf;

  pols = cgetg(1+m, t_VEC);
  v = cgetg(1+d, t_VEC);
  C = (m==1) ? const_vecsmall(1, 1) : set_C(pmodn, n, d, nf);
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
      gel(v, j) = polx_FpXX(0, 1);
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
        gel(v, j) = polx_FpXX(0, 1);
        gmael(v, j, 2) = FpX_neg(gel(vX, Fl_mul(C[i], vp[j], n)), p);
      }
      gel(pols, i) = ZXX_evalx0(FpXQXV_prod(v, T, p));
    }
  }
  return gerepilecopy(av, pols);
}

/* n must be a prime */
static GEN
FpX_factcyclo_newton(GEN N, GEN p, ulong m)
{
  pari_sp av = avma;
  long n = N[1], el = N[2], phin = N[4], g = N[5];
  GEN Rs, T, F, Data, pr, prs, y;
  long pmodn = umodiu(p, n), pmodel = umodiu(p, el);
  long d, nf, r, s = 0, u = 1;

  d = order_f_x(el, pmodel);nf = phin/d;
  if (DEBUGLEVEL >= 6) err_printf("phi(%lu)=%lu*%lu\n", n, d, nf); 
  if(nf == 1) {GEN P = polcyclo(n, 0);retmkvec(FpX_red(P, p));}
  for(y=p;cmpiu(y,d)<=0;u++) y=mulii(y,p);  /* d < p^u */
  if(m!=1) m = nf;
  T = galoissubcyclo(utoi(n), utoi(pmodn), 0, 0);
#ifdef USE_GAUSSPOL
  F = gausspol(T, N, p, d, nf, g);
#else
  F = galoispol(T, n, p, d, nf, g);
#endif
  r = RgX_den_pval(F, p);
  Rs = FpX_roots(T, p); /* FpX_roots returns sorted roots */
  for(s=1;lg(Rs)!=nf+1;s++) Rs = ZpX_roots_nonsep(T, Rs, p, s);
  pr = powiu(p, r);prs = powiu(p, r+s); /* Usually, r=0, s=1, pr=1, prs=p */
  F = r ? RgX_to_FpX(RgX_Rg_mul(F, pr), prs) : RgX_to_FpX(F, prs);
#ifdef DEBUG
  err_printf("FpX_factcyclo_newton:(r,s)=(%ld,%ld)\n",r,s);
#endif
  Data = mkvec4(T, F, Rs, mkvecsmalln(6, d, nf, g, r, s, u));
  return gerepilecopy(av, FpX_factcyclo_newton_pre(Data, N, p, m));
}

static GEN
FpX_factcyclo_prime_power(long el, long e, GEN p, long m)
{
  pari_sp av = avma;
  GEN z = set_e0_e1(el, e, p), v;
  long n = z[1], e0 = z[2], e1 = z[3], phin = z[4], g = z[5];
  if(el==2) v = FpX_factcyclo_gen(n, p, m);
  else
  {
    GEN N = mkvecsmall5(n, el, e0, phin, g);
    long d = order_f_x(el, umodiu(p, el)), f = phin/d, x = use_newton(d, f);
    v = x ? FpX_factcyclo_newton(N, p, m) : FpX_factcyclo_gen(n, p, m);
  }
  if(e1)
  {
    long i, l = lg(v), ele1 = upowuu(el, e1);
    for(i=1;i<l;i++) gel(v, i) = RgX_inflate(gel(v, i), ele1);
  }
  return gerepilecopy(av, v);
}

GEN
FpX_factcyclo(ulong n, GEN p, ulong m)
{
  pari_sp av = avma;
  GEN fa = factoru(n), EL = gel(fa, 1), E = gel(fa, 2), v1, v2;
  long l = lg(EL), i, n1, n2, d, nf;
  long phin = eulerphiu_fact(fa), pmodn = umodiu(p, n);
  struct _gen_order gen;long ascent;

  d = order_f_x(n, pmodn);nf = phin/d;
  if (DEBUGLEVEL >= 6) debug_out(fa, n, d, nf, p);
  if(m != 1) m = nf;
  if(nf == 1)
    {GEN P = polcyclo(n, 0);retmkvec(FpX_red(P, p));}
  else if(d == 1)  /* p=1 (mod n), zeta_n in Z_p */
  {
    GEN v = cgetg(1+m, t_VEC);
    GEN C = (m==1) ? const_vecsmall(1, 1) : set_C(1, n, d, nf);
    GEN x = Fp_pow(pgener_Fp(p), diviuexact(subiu(p, 1), n), p);
    GEN vx = Fp_powers(x, (m==1)?1:n, p)+1;
    for(i=1;i<=m;i++)
    {
      gel(v, i) = pol_x(0);
      gmael(v, i, 2) = Fp_neg(gel(vx, C[i]), p);
    }
    return v;
  }
  gen = gen_ascent(fa, p, d, nf);
  if(gen.gen) return gerepilecopy(av, FpX_factcyclo_gen(n, p, m));
  ascent = gen.ascent;
  n1 = ascent ? upowuu(EL[1], E[1]):upowuu(EL[l-1], E[l-1]);
  v1 = ascent ? FpX_factcyclo_prime_power(EL[1], E[1], p, m)
              : FpX_factcyclo_prime_power(EL[l-1], E[l-1], p, m);
  for(i=2;i<l;i++)
  {
    n2 = ascent ? upowuu(EL[i], E[i]):upowuu(EL[l-i], E[l-i]);
    v2 = ascent ? FpX_factcyclo_prime_power(EL[i], E[i], p, m)
                : FpX_factcyclo_prime_power(EL[l-i], E[l-i], p, m);
    v1 = FpX_factcyclo_lift(n1, v1, n2, v2, p, m);
    n1 *= n2;
  }
  return gerepilecopy(av, v1);
}

static GEN test_gauss(long n, GEN p);
static GEN test_norm(long n);

static void
checkp(long n, GEN p, const char *fun)
{
  if (!BPSW_psp(p)) pari_err_PRIME(fun, p);
  if (equaliu(p, 2)) pari_err_DOMAIN(fun,"p","=", gen_2, p);
  if (dvdui(n, p)) pari_err(e_MISC,"n=%lu is divisible by p=%Ps",n,p);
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
  if(flag==0)
  {
    if(lgefint(p)==3)
    {
      GEN z = Flx_factcyclo(n, p[2], m);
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
      GEN z = FpX_factcyclo(n, p, m);
      long i, l = lg(z);
      for(i=1;i<l;i++) setvarn(gel(z, i), v);
      return gerepilecopy(av, z);
    }
  }
  else if(flag==1)
  {
    GEN v = Flx_factcyclo_gen(n, p[2], m);
    long i, l = lg(v);
    for(i=1;i<l;i++) gel(v, i) = Flx_to_ZX(gel(v, i));
    return gerepilecopy(av, v);
  }
  else if(flag==2)
  {
    GEN fa = factoru(n);long el = mael(fa, 1, 1), e = mael(fa, 2, 1);
    GEN z = set_e0_e1(el, e, p);
    long n = z[1], e0 = z[2], e1 = z[3], phin = z[4], g = z[5];
    GEN N = mkvecsmall5(n, el, e0, phin, g);
    GEN v = Flx_factcyclo_newton(N, p[2], m);
    long i, l = lg(v);
    if(e1)
    {
      long ele1 = upowuu(el, e1);
      for(i=1;i<l;i++) gel(v, i) = Flx_inflate(gel(v, i), ele1);
    }
    for(i=1;i<l;i++) gel(v, i) = Flx_to_ZX(gel(v, i));
    return gerepilecopy(av, v);
  }
  else if(flag==3)
  {
    GEN v = gel(Flx_factor(Flx_polcyclo(n, p[2]), p[2]), 1);
    long i, l = lg(v);
    for(i=1;i<l;i++) gel(v, i) = Flx_to_ZX(gel(v, i));
    if(m==1) return gerepilecopy(av, mkvec(gel(v, 1)));
    else return gerepilecopy(av, v);
  }
  else if(flag==4)
    return FpX_factcyclo_gen(n, p, m);
  else if(flag==5)
  {
    GEN fa = factoru(n);long el = mael(fa, 1, 1), e = mael(fa, 2, 1);
    GEN z = set_e0_e1(el, e, p);
    long n = z[1], e0 = z[2], e1 = z[3], phin = z[4], g = z[5];
    GEN N = mkvecsmall5(n, el, e0, phin, g);
    GEN v = FpX_factcyclo_newton(N, p, m);
    long i, l = lg(v);
    if(e1)
    {
      long ele1 = upowuu(el, e1);
      for(i=1;i<l;i++) gel(v, i) = RgX_inflate(gel(v, i), ele1);
    }
    return gerepilecopy(av, v);
  }
  else if(flag==6)
  {
    GEN v = gel(FpX_factor(polcyclo(n, 0), p), 1);
    if(m==1) return gerepilecopy(av, mkvec(gel(v, 1)));
    else return gerepilecopy(av, v);
  }
  else if(flag==20)
    return test_gauss(n, p);
  else if(flag==30)
    return test_norm(n);
  else return gen_0;
}

/* Codes below are for experiment and will be removed in future. */

static GEN
vec_to_col(GEN z)
{
  z[0] = evallg(lg(z)) | evaltyp(t_COL);
  return z;
}

static long
bound_G(ulong n, ulong d, ulong f, GEN p, ulong g, GEN d0)
{
  GEN  H, x = cgetg(1+f, t_VEC), X, y;
  GEN vz_n, V = cgetg(1+f, t_MAT);
  ulong j, k, prec, pmodn = umodiu(p, n);
  prec = logint(d0, gen_2)>>9;  /* divide by 512, determined by experiment */
  if(prec < MEDDEFAULTPREC) prec = MEDDEFAULTPREC;
  if(prec > 10) prec = 10;
  vz_n = grootsof1(n, prec)+1;

  H = Fl_powers(pmodn, d, n);
  for(k=0;k<f;k++)
  {
    long gk = Fl_powu(g, k, n);
    GEN t = gen_0;
    for(j=1;j<=d;j++)
      t = gadd(t, gel(vz_n, Fl_mul(H[j], gk, n)));
    gel(V, 1+k) = vec_to_col(gpowers(t, f-1));
    gel(x, 1+(k+f-1)%f) = t;
  }
  X = RgM_inv(gtrans(V));
  y = RgV_Rg_mul(RgM_RgC_mul(X, x), d0);
  /* pari_printf("%Ps\n",y); */
  return logint(floor_safe(gsupnorm(y, prec)), gen_2);
}

static GEN
gausspol5(GEN F0, GEN T, GEN N, GEN p, ulong d, ulong f, ulong g)
{
  long n = N[1], el0 = N[2];
  GEN F1, G1, G2, M1, M2, G;
  GEN dT = absi(RgX_disc(T));
  GEN x = (Z_lval(dT, el0)&1)?diviuexact(dT, el0):dT;
  GEN d0 = sqrti(x);  /* d0*F is in Z[X] */
  long start = logint(d0, gen_2)/(BITS_IN_HALFULONG-1)+1;
  ulong k, el;
  pari_timer ti;

  start = usqrt(2*start);
  k = (start*(start-1))/2+1;
  el = start_el_n(n);

  if (DEBUGLEVEL >= 6) timer_start(&ti);
  G = get_G(n, p, d, f, g, el, k, d0);
  G1 = gel(G, 1);M1 = gel(G, 2);el = itou(gel(G, 3));
  timer_start(&ti);
  for(k=start;k;k++)
  {
    G = get_G(n, p, d, f, g, el, k, d0);
    G2 = gel(G, 1);M2 = gel(G, 2);el = itou(gel(G, 3));
    G2 = ZX_chinese_center(G1, M1, G2, M2);M2 = mulii(M1, M2);
     pari_printf("(k1,k,k2)=(%ld,%ld,%ld)\n",(k*(k-1))/2,k,(k*(k+1))/2); 
    if(RgX_equal(G1, G2)==1) break;
    G1 = G2;M1 = M2;
  }
  F1 = RgX_Rg_div(G1, d0);
  pari_printf("RgX_equal(F0, F1)=%ld\n",RgX_equal(F0, F1));
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "galoispol5");
  return F1;
}

static GEN
gausspol6(GEN F0, GEN T, GEN N, GEN p, ulong d, ulong f, ulong g)
{
  long n = N[1], el0 = N[2];
  GEN F1, G1;
  GEN dT = absi(RgX_disc(T));
  GEN x = (Z_lval(dT, el0)&1)?diviuexact(dT, el0):dT;
  GEN d0 = sqrti(x);  /* d0*F is in Z[X] */
  ulong el, bound;
  pari_timer ti;

  if (DEBUGLEVEL >= 6) timer_start(&ti);
  bound = bound_G(n, d, f, p, g, d0)/(BITS_IN_HALFULONG-1)+2;
  pari_printf("bound=%ld %ld\n",logint(d0, gen_2)/31+1,bound); 
  el = start_el_n(n);
  G1 = gel(get_G(n, p, d, f, g, el, bound, d0), 1);
  F1 = RgX_Rg_div(G1, d0);
  pari_printf("RgX_equal(F0, F1)=%ld\n",RgX_equal(F0, F1));
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "galoispol6");
  return F1;
}

static GEN
RgX_den_lcm(GEN x)
{
  long i, l = lg(x);GEN z = gen_1;
  for(i=2;i<l;i++)
  {
    GEN y = gel(x, i);
    if(typ(y)==t_FRAC) z = lcmii(z, gel(y, 2));
  }
  return z;
}

static GEN
mul_T(GEN x, GEN d)
{
  long i, l = lg(x), f = degpol(x);GEN z = cgetg(l, t_POL);
  z[1] = x[1];
  for(i=0;i<=f;i++) gel(z, 2+i) = mulii(gel(x, 2+i), powiu(d, f-i));
  return z;
}

static void
anal_F(GEN T, GEN F, ulong n)
{
  GEN dT = absi(RgX_disc(T));
  GEN x = (Z_lval(dT, n)&1)?diviuexact(dT, n):dT;
  GEN d0 = sqrti(x);
  GEN den = RgX_den_lcm(F);
  GEN F1 = RgX_Rg_mul(F, den);
  GEN F2 = RgX_Rg_mul(F, d0);
  GEN T1 = mul_T(T, den);
  GEN T2 = mul_T(T, d0);
  GEN Y;
  pari_timer ti;
  /*
  */
  return;
  x = gsupnorm(T,10);x = gtofp(x, 20);
  pari_printf("supnorm(T)=%Ps\n",x);
  x = gsupnorm(F,10);x = gtofp(x, 20);
  pari_printf("supnorm(F)=%Ps\n",x);
  x = gnorml2(F);x = gtofp(x, 20);
  pari_printf("norm2(F)=%Ps\n",x);

  /*
  pari_printf("T=%Ps\n",T);
  pari_printf("F=%Ps\n",F);
  */
  pari_printf("den=%Ps\n",den);
  pari_printf("d0=%Ps\n",d0);
  /*
  pari_printf("F1=%Ps\n",F1);
  pari_printf("F2=%Ps\n",F2);
  */
  timer_start(&ti);
  Y = RgX_RgXQ_eval(T, F, T);
  timer_printf(&ti, "RgX_RgXQ_eval(T, F, T)");
  pari_printf("RgX_RgXQ_eval(T, F, T)=%ld\n",degpol(Y));
  Y = RgX_RgXQ_eval(T1, F1, T);
  timer_printf(&ti, "RgX_RgXQ_eval(T1, F1, T)");
  pari_printf("RgX_RgXQ_eval(T1, F1, T)=%ld\n",degpol(Y));
  Y = RgX_RgXQ_eval(T2, F2, T);
  timer_printf(&ti, "RgX_RgXQ_eval(T2, F2, T)");
  pari_printf("RgX_RgXQ_eval(T2, F2, T)=%ld\n",degpol(Y));
}

static GEN
test_gauss(long n, GEN p)
{
  GEN fa = factoru(n);long el = mael(fa, 1, 1);
  GEN N = mkvecsmall2(n, el);
  GEN T, F, X, norm_F, norm_x;
  long d, nf, pmodn = umodiu(p, n), phin = eulerphiu(n), g = pgener_Zl(el);

  d = order_f_x(n, pmodn);nf = phin/d;
   pari_printf("phi(%ld)=%ld*%ld\n",n,d,nf);
  if(nf == 1) return gen_0;
  T = galoissubcyclo(utoi(n), utoi(pmodn), 0, 0);
  F = galoispol(T, n, p, d, nf, g);
  anal_F(T, F, n);
  norm_F = gnorml2(F);norm_F = gtofp(norm_F, 20);
  norm_x = gnorml2(roots(T, 20));
  pari_printf("norml2(F)=%Ps\n",norm_F);
  pari_printf("norml2(x)=%Ps\n",norm_x);
  X = gausspol5(F, T, N, p, d, nf, g);
  X = gausspol6(F, T, N, p, d, nf, g);
  return X;
}

static GEN
test_norm(long n)
{
  GEN fa = factoru(n);
  long el = mael(fa, 1, 1), e = mael(fa, 2, 1), phin = (el-1)*upowuu(el, e-1);
  GEN  G, F, T, perm, perms, div = divisorsu(phin), normF, normx;
  long i, l = lg(div)-1, g = pgener_Zl(el), d, f, x;

  n = upowuu(el, e);
  pari_printf("div=%Ps\n",div);
  for(i=2;i<l;i++)
  {
    x = Fl_powu(g, div[i], n);
    d = order_f_x(n, x);
    f = phin/d;
    if(f>100) break;
    pari_printf("n=%ld x=%ld d=%ld f=%ld\n",n,x,d,f);
    T = galoissubcyclo(utoi(n), utoi(x), 0, 0);
    G = galoisinit(T, NULL);
    perms = gal_get_gen(G);
    perm = gel(perms, 1);
    F = galoispermtopol(G, perm);
    /* pari_printf("F=%Ps\n",F); */
    normF = gnorml2(F);normF = gtofp(normF, 20);
    pari_printf("norm2(F)=%Ps\n",normF);
    normx = gnorml2(roots(T, 10));
    pari_printf("norm2(x)=%Ps\n",normx);
  }
  return gen_0;
}
