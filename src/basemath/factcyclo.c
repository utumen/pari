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

struct _gen_order {unsigned gen : 1;unsigned ascent : 1;long max_deg;};

#define order_f_x(f, x) Fl_order(x, eulerphiu(f), f)
#define Flx_polcyclo(n, p) ZX_to_Flx(polcyclo(n ,0), p)
#define FpX_polcyclo(n, p) FpX_red(polcyclo(n ,0), p)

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
RgXn_den_pval(GEN x, GEN kT, long n_T, GEN p)
{
  long k, r, r_max = 0;
  for(k=1;k<=n_T;k++)
    if((r=RgX_den_pval(gel(x, kT[k]), p)) > r_max) r_max = r;
  return r_max;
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

/*
*  n=odd prime power, F=Q(zeta_n), G=G(F/Q)=(Z/nZ)^*, H=<p>, K <--> H,
*  t_k=Tr_{F/K}(zeta_n^k).
*  g is a given generator of G(K/Q).
*  There exists a unique G(x) in Q[x] s.t. t_g=G(t_1).
*  return G(x) mod el assuming gcd((el-1)/n,n)==1, in which case
*  t_i==t_j in K <==> t_i==t_j in F_el and so Vandermonde mod el is regular.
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

/* Data = [H, GH, i_t, d0, kT, [n, pmodn, d, f, n_T, mitk]]
*  v_t_el[k]=t_k mod el, 1<= k <= n-1
*/
static GEN
mk_v_t_el(GEN v_T, GEN Data, ulong el)
{
  pari_sp av = avma;
  GEN H = gel(Data, 1), GH = gel(Data,2), i_t = gel(Data, 3), N=gel(Data, 6);
  GEN vz_n;
  ulong n = N[1], d = N[3], f = N[4];
  ulong g_el = pgener_Fl(el), z_n = Fl_powu(g_el, (el-1)/n, el);
  long i, k;
  GEN v_t_el = const_vecsmall(n-1, 0);

  vz_n = Fl_powers(z_n, n-1, el)+1;
  for(k=1;k<=d;k++)
  {
    if(k>1 && gel(v_T, k)!=NULL) continue; /* k=1 is always handled */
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
* Data = [H, GH, i_t, d0, kT, [n, pmodn, d, f, n_T, mitk]]
*/
static GEN
get_v_G(GEN v_T, GEN Data, long el, long n_el)
{
  GEN GH = gel(Data, 2), i_t = gel(Data, 3), d0 = gel(Data, 4);
  GEN kT = gel(Data, 5), N = gel(Data, 6);
  long n = N[1], f = N[4], n_T = N[5], mitk = N[6];
  GEN G = const_vec(mitk, NULL), v_POL = cgetg(1+mitk, t_VEC);
  GEN EL = cgetg(1+n_el, t_VECSMALL), M, X, v_t_el;
  GEN L = cgetg(1+f, t_VECSMALL), x = cgetg(1+f, t_VECSMALL);
  long i, j, k;

  for(k=1;k<=mitk;k++) gel(v_POL, k) = cgetg(1+n_el, t_VEC);
  for(i=1;i<=n_el;i++)
  {
    long d0model;
    el = next_el_n(el, n);
    d0model = umodiu(d0, el);
    EL[i] = el;
    v_t_el = mk_v_t_el(v_T, Data, el);
    for(j=1;j<=f;j++) L[j] = v_t_el[i_t[GH[j]]];
    X = Flv_invVandermonde(L, 1, el);
    for(k=1;k<=n_T;k++)
    {
      GEN y;
      long itk = kT[k];
      if(gel(v_T, itk)!=NULL) continue;
      for(j=1;j<=f;j++) x[j] = v_t_el[i_t[Fl_mul(itk, GH[j], n)]];
      y = Flv_to_Flx(Flm_Flc_mul(X, x, el), 0);
      gmael(v_POL, itk, i) = Flx_Fl_mul(y, d0model, el);
    }
  }
  for(k=1;k<=n_T;k++)
  {
    long itk = kT[k];
    if(gel(v_T, itk)!=NULL) continue;
    gel(G, itk) = nxV_chinese_center(gel(v_POL, itk), EL, &M);
  }
  return mkvec3(G, M, utoi(el));
}

/* fa = factoru(n) */
static GEN
znstar_0(GEN fn, long n)
{
  GEN EL = gel(fn, 1);
  GEN G = const_vecsmall(n, 1); /* 1<= a <= n, a in (Z/nZ)^* <==> G[a]==1 */
  long i, l = lg(EL);
  for(i=1;i<l;i++)
  {
    long j, el = EL[i], m = n/el;
    for(j=1;j<=m;j++) G[el*j]=0;
  }
  return G;
}

/* G=(Z/nZ)^*, H=<p>.
*  return representatives of G/H. */
static GEN
get_GH(GEN fn, long n, long p, long d, long f)
{
  GEN GH = cgetg(1+f, t_VECSMALL);
  GEN G = znstar_0(fn, n);
  long i, j, x = 0, y;
  for(i=1;i<=f;i++)
  {
    while(G[++x]==0);
    GH[i] = y = x;
    for(j=1;j<=d;j++) G[y=Fl_mul(y, p, n)]=0;
  }
  return GH;
}

/* F=Q(zeta_n), H=<p> in (Z/nZ)^*, K<-->H, t_k=Tr_{F/K}(zeta_n^k).
*  i_t[i]==k ==> t_i==t_k. We use t_k instead of t_i.
*  the number of k << the number of i.
*/
static GEN
get_i_t(long n, long p)
{
  long a;
  GEN v_t = const_vecsmall(n-1, 0);
  GEN i_t = cgetg(n, t_VECSMALL);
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
*  Data = [H, GH, i_t, d0, kT, [n, pmodn, d, f, n_T, mitk]]
*/
static GEN
get_v_T(GEN Data)
{
  GEN d0 = gel(Data, 4), kT = gel(Data, 5), N=gel(Data, 6);
  long n=N[1], n_T = N[5], mitk = N[6];
  GEN v_T = const_vec(mitk, NULL); /* v_T[k]!=NULL ==> v_T[k]=T_k */
  ulong n_el, k, n_k = 0, el, start = logint(d0, gen_2)/(BITS_IN_HALFULONG-1)+1;
  GEN G1 = cgetg(1+mitk, t_VEC), G2 = cgetg(1+mitk, t_VEC), G, M1, M2;

  start = usqrt(2*start);
  n_el = (start*(start-1))/2+1;
  el = start_el_n(n);

  G = get_v_G(v_T, Data,  el, n_el);
  for(k=1;k<=mitk;k++) gel(G1, k) = gmael(G, 1, k);
  M1 = gel(G, 2);el = itou(gel(G, 3));
  for(n_el=start;n_el;n_el++)
  {
    G = get_v_G(v_T, Data, el, n_el);
    for(k=1;k<=mitk;k++) gel(G2, k) = gmael(G, 1, k);
    M2 = gel(G, 2);el = itou(gel(G, 3));
    for(k=1;k<=n_T;k++)
    {
      long itk = kT[k];
      if(gel(v_T, itk)!=NULL) continue;
      gel(G2, itk) = ZX_chinese_center(gel(G1, itk), M1, gel(G2, itk), M2);
      if(RgX_equal(gel(G1, itk), gel(G2, itk))==1)
      {
        gel(v_T, itk) = RgX_Rg_div(gel(G1, itk), d0);
        n_k++;
      }
    }
    if(n_k==n_T) break;
    G1 = G2;M1 = mulii(M1, M2);
  }
  return v_T;
}

static GEN
get_d0(GEN dT, GEN fn)
{
  GEN EL = gel(fn, 1), x = dT;
  long i, l = lg(EL);
  for(i=1;i<l;i++) x = (Z_lval(x, EL[i])&1)?diviuexact(x, EL[i]):x;
  return sqrti(x);  /* x is square */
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

static long
He_is_containded(long e, GEN H, GEN G)
{
  long a, n = lg(H)-1;
  for(a=1;a<n;a+=e) if(G[a] && H[a]==0) return 0;
  return 1;
}

/* F=Q(zeta_n), <p> <--> K \subset F.
*  return the conductor of K.
*/
static long
cond_K(GEN fn, long n, long p, long f)
{
  GEN G = znstar_0(fn, n);
  GEN H = const_vecsmall(n, 0), div = divisorsu_fact(fn);
  long i, e =1 , x = 1, end = lg(div)-1;

  do H[x]=1;while((x=Fl_mul(x,p,n))!=1);
  for(i=1;i<=end;i++)
  {
    e = div[i];
    if(e<f) continue;  /* f = |G/H| */
    if(He_is_containded(div[i], H, G)) break;
  }
  return e;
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

static long
use_newton_general(long n, long d, long f, struct _gen_order gen)
{
  return 0;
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
  struct _gen_order gen ={1,1,1};
  if(d <= 20) return gen;
  GEN EL = gel(fa, 1), E = gel(fa, 2);
  long i, l = lg(EL), d0 = 1, f0 = 1, d1, f1, m0 = 0, m1 = 0, max_deg = 1;
  GEN D = cgetg(l, t_VECSMALL), F = cgetg(l, t_VECSMALL);
  for(i=1;i<l;i++)
  {
    long x;
    long el = EL[i], e = E[i];
    long ni = upowuu(el, e), phini = (el==2)?(1<<(e-1)):(el-1)*upowuu(el, e-1);
    long di = order_f_x(ni, umodiu(p, ni)), fi = phini/di;
    D[i] = di;F[i] = fi;
    d0 *= di;f0 *= fi;
    x = ugcd(max_deg, di);max_deg = max_deg*di/x;
    if(x>1) gen.max_deg = max_deg;
    if (DEBUGLEVEL >= 6) err_printf("(%ld,%ld), ",di,fi);
  }
  gen.max_deg = max_deg;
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

/*  Data = [H, GH, i_t, d0, kT, [n, pmodn, d, f, n_T, mitk]]
    Data2 = [v_T, p, pr, pu, pru, [r,u]] */
static GEN
FpX_pol_newton_general(GEN Data, GEN Data2, GEN x)
{
  GEN i_t = gel(Data, 3), kT = gel(Data, 5), N = gel(Data, 6);
  long k, n = N[1], d = N[3], n_T = N[5], mitk = N[6];
  GEN v_T = gel(Data2, 1), p = gel(Data2, 2), pr = gel(Data2, 3);
  GEN pu = gel(Data2, 4), pru = gel(Data2, 5);
  GEN S = cgetg(2+d, t_VEC), R = cgetg(1+mitk, t_VEC), P;

  for(k=1;k<=n_T;k++)
   gel(R, kT[k]) = diviiexact(FpX_eval(gel(v_T, kT[k]), x, pru), pr);
  gel(S, 1) = utoi(d);
  for(k=1;k<=d;k++) gel(S, 1+k) = gel(R, i_t[k]);
  P = FpX_red(FpX_fromNewton(RgV_to_RgX(S, 0), pu), p);
  if(degpol(FpX_rem(FpX_polcyclo(n, p), P, p))>=0)
    pari_err(e_MISC,"FpX_pol_newton_general failed");
  return P;
}

/* n is any integer prime to p, but must be equal to the conductor
*  of the splitting field of p in Q(zeta_n) */
static GEN
FpX_factcyclo_newton_general(ulong n, GEN p, ulong m)
{
  pari_sp av = avma;
  GEN fn = factoru(n);
  long pmodn = umodiu(p, n);
  long phin = eulerphiu_fact(fn), d = Fl_order(pmodn, phin, n), f = phin/d;
  long i, k, n_T, mitk, r, s = 0, u = 1;
  GEN v_T, kT, H, GH, i_t, T, d0, Data, Data2, y, R, Rs, pr, pu, pru, pols;
  pari_timer ti;

#if DEBUGLEVEL==1
  pari_printf("(%ld,%ld,%ld)\n",n,d,f);
#endif
  if(m!=1) m = f;
  pols = cgetg(1+m, t_VEC);
  for(y=p;cmpiu(y,d)<=0;u++) y = mulii(y, p);  /* d < p^u */
  pu = powiu(p, u);

  H = Fl_powers(pmodn, d-1, n); /* H=<p> */
  GH = get_GH(fn, n, pmodn, d, f); /* GH={g_1, ... ,g_f} */
  i_t = get_i_t(n, pmodn); /* i_t[1+i]=k ==> t_i=t_k */
  kT = get_kT(i_t, d);n_T = lg(kT)-1;mitk = kT[n_T];
  T = galoissubcyclo(utoi(n), utoi(pmodn), 0, 0);
  d0 = get_d0(absi(RgX_disc(T)), fn); /* d0*T_k(x) is in Z[x] */
  Data=mkvecn(6, H, GH, i_t, d0, kT, mkvecsmalln(6, n, pmodn, d, f, n_T, mitk));
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  v_T = get_v_T(Data);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "get_v_G");
  r = RgXn_den_pval(v_T, kT, n_T, p);
  Rs = FpX_roots(T, p); /* FpX_roots returns sorted roots */
  for(s=1;lg(Rs)!=f+1;s++) Rs = ZpX_roots_nonsep(T, Rs, p, s);
  if(r+u<s) pari_err(e_MISC,"T(x) is not separable mod p^(r+u)");
  /* R and v_T are mod p^(r+u) */
  R = (r+u==s) ? Rs : ZX_Zp_liftroots(T, Rs, p, s, r+u);
  pr = powiu(p, r);pru = powiu(p, r+u); /* Usually, r=0, s=1, pr=1, pru=p */
  for(k=1;k<=n_T;k++)
  {
    long itk = kT[k];
    gel(v_T, itk) = r ? RgX_to_FpX(RgX_Rg_mul(gel(v_T, itk), pr), pru):
                        RgX_to_FpX(gel(v_T, itk), pru);
  }
  Data2 = mkvecn(6, v_T, p, pr, pu, pru, mkvecsmall2(r, u));
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  for(i=1;i<=m;i++)
    gel(pols, i) = FpX_pol_newton_general(Data, Data2, gel(R, i));
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "FpX_pol_newton_general");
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

/* n is any integer prime to p */
static GEN
FpX_factcyclo_newton_general_lift(ulong n, GEN p, ulong m)
{
  pari_sp av = avma;
  GEN fn = factoru(n), z;
  long pmodn = umodiu(p, n);
  long phin = eulerphiu_fact(fn), d = Fl_order(pmodn, phin, n), f = phin/d;
  long fK = znstar_conductor(znstar_generate(n, mkvecsmall(pmodn)));

#if DEBUGLEVEL==1
  pari_printf("(n,d,f)=(%ld,%ld,%ld)--> ",n,d,f);
#endif
  if(m!=1) m = f;
  z = FpX_factcyclo_newton_general(fK, p, m);
  if(n>fK)
  {
    long i;
    GEN vP = const_vec(n, NULL);
    for(i=1;i<=m;i++) gel(z, i) = FpX_conductor_lift(gel(z, i), p, n, fK, vP);
  }
  return gerepilecopy(av, z);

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

/* n is any integer prime to p. */
static GEN
FpX_factcyclo_gen(long n, GEN p, long m)
{
  pari_sp av = avma;
  GEN fu = factoru(n), fa = zm_to_ZM(fu);
  GEN A, T, X, pd_n, v, pols, C;
  long i, j, pmodn = umodiu(p, n), phin = eulerphiu_fact(fu);
  long d = Fl_order(pmodn, phin, n), nf = phin/d;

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
        gmael(v, j, 2) = FpX_neg(gel(vX, Fl_mul(C[i], vp[j], n)), p);
      }
      gel(pols, i) = ZXX_evalx0(FpXQXV_prod(v, T, p));
    }
  }
  return gerepilecopy(av, pols);
}

/* n is an odd prime power prime to p and equal to the conductor
*  of the splitting field of p in Q(zeta_n). */
static GEN
FpX_factcyclo_newton_power(GEN N, GEN p, ulong m)
{
  pari_sp av = avma;
  long n = N[1], el = N[2], phin = N[4], g = N[5];
  GEN Rs, T, F, Data, pr, prs, y;
  long pmodn = umodiu(p, n), pmodel = umodiu(p, el);
  long d = Fl_order(pmodel, el-1, el), nf = phin/d;
  long r, s = 0, u = 1;

  if (DEBUGLEVEL >= 6) err_printf("phi(%lu)=%lu*%lu\n", n, d, nf);
  if(nf == 1) {GEN P = polcyclo(n, 0);retmkvec(FpX_red(P, p));}
  for(y=p;cmpiu(y,d)<=0;u++) y=mulii(y,p);  /* d < p^u */
  if(m!=1) m = nf;
  T = galoissubcyclo(utoi(n), utoi(pmodn), 0, 0);
  F = gausspol(T, N, p, d, nf, g);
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

/* n is a prime power prime to p. n is not necessarily equal to the
*  conductor of the splitting field of p in Q(zeta_n). */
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
    long d = Fl_order(umodiu(p, el), el-1, el), f = phin/d, x = use_newton(d,f);
    v = x ? FpX_factcyclo_newton_power(N, p, m) : FpX_factcyclo_gen(n, p, m);
  }
  if(e1)
  {
    long i, l = lg(v), ele1 = upowuu(el, e1);
    for(i=1;i<l;i++) gel(v, i) = RgX_inflate(gel(v, i), ele1);
  }
  return gerepilecopy(av, v);
}

GEN
FpX_factcyclo_just_conductor(ulong n, GEN p, ulong m)
{
  pari_sp av = avma;
  GEN fa = factoru(n), EL = gel(fa, 1), E = gel(fa, 2), v1, v2;
  long l = lg(EL), i, n1, n2;
  long phin = eulerphiu_fact(fa), pmodn = umodiu(p, n);
  long d = Fl_order(pmodn, phin, n), nf = phin/d;
  struct _gen_order gen;long ascent;

  gen = gen_ascent(fa, p, d, nf);
#if DEBUGLEVEL==1
  pari_printf("(%ld,%ld,%ld) gen=%ld max_deg=%ld\n",n,d,nf,gen.gen,gen.max_deg);
#endif
  if(gen.gen)
    return gerepilecopy(av, FpX_factcyclo_gen(n, p, m));
  else if(use_newton_general(n, d, nf, gen))
    return gerepilecopy(av, FpX_factcyclo_newton_general(n, p, m));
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

GEN
FpX_factcyclo(ulong n, GEN p, ulong m)
{
  pari_sp av = avma;
  GEN fa = factoru(n), z;
  long phin = eulerphiu_fact(fa), pmodn = umodiu(p, n);
  long d = Fl_order(pmodn, phin, n), nf = phin/d;
  long fK = znstar_conductor(znstar_generate(n, mkvecsmall(pmodn)));

#if DEBUGLEVEL==1
  pari_printf("(n,d,f)=(%ld,%ld,%ld) --> ",n,d,nf);
#endif
  if (DEBUGLEVEL >= 6) debug_out(fa, n, d, nf, p);
  if(m != 1) m = nf;
  if(nf == 1)
    {GEN P = polcyclo(n, 0);retmkvec(FpX_red(P, p));}
  else if(d == 1)  /* p=1 (mod n), zeta_n in Z_p */
  {
    long i;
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
  z = FpX_factcyclo_just_conductor(fK, p, m);
  if(n>fK)
  {
    long i;
    GEN vP = const_vec(n, NULL);
    for(i=1;i<=m;i++) gel(z, i) = FpX_conductor_lift(gel(z, i), p, n, fK, vP);
  }
  return gerepilecopy(av, z);
}

/*  Data = [H, GH, i_t, d0, kT, [n, pmodn, d, f, n_T, mitk]]
*   Data2 = [v_T, [p, pr, pu, pru, r, u]] */
static GEN
Flx_pol_newton_general(GEN Data, GEN Data2, ulong x)
{
  GEN i_t = gel(Data, 3), kT = gel(Data, 5);
  GEN N = gel(Data, 6), N2 = gel(Data2, 2);
  long k, n = N[1], d = N[3], n_T = N[5], mitk = N[6];
  GEN v_T = gel(Data2, 1);
  long p = N2[1], pr = N2[2], pu = N2[3], pru = N2[4];
  GEN S = cgetg(2+d, t_VEC), R = cgetg(1+mitk, t_VEC), P;
  pari_timer ti;

  for(k=1;k<=n_T;k++) R[kT[k]] = Flx_eval(gel(v_T, kT[k]), x, pru)/pr;
  S[1] = d;
  for(k=1;k<=d;k++) S[1+k] = R[i_t[k]];
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  P = Flx_red(Flx_fromNewton(Flv_to_Flx(S, 0), pu), p);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "Flx_fromNewton");
  if(degpol(Flx_rem(Flx_polcyclo(n, p), P, p))>=0)
    pari_err(e_MISC,"Flx_pol_newton_general failed");
  return P;
}

/* n is any integer prime to p, but must be equal to the conductor
*  of the splitting field of p in Q(zeta_n) */
static GEN
Flx_factcyclo_newton_general(ulong n, ulong up, ulong m)
{
  pari_sp av = avma;
  GEN fn = factoru(n), p = utoi(up);
  long pmodn = up%n;
  long phin = eulerphiu_fact(fn), d = Fl_order(pmodn, phin, n), f = phin/d;
  long i, k, n_T, mitk, r, s = 0, u = 1;
  GEN v_T, kT, H, GH, i_t, T, d0, Data, Data2, y, R, Rs, pr, pu, pru, pols;
  pari_timer ti;

#if DEBUGLEVEL==1
  pari_printf("(%ld,%ld,%ld)\n",n,d,f);
#endif
  if(m!=1) m = f;
  pols = cgetg(1+m, t_VEC);
  for(y=p;cmpiu(y,d)<=0;u++) y =muliu(y,up);  /* d < p^u */
  pu = powiu(p, u);

  H = Fl_powers(pmodn, d-1, n); /* H=<p> */
  GH = get_GH(fn, n, pmodn, d, f); /* GH={g_1, ... ,g_f} */
  i_t = get_i_t(n, pmodn); /* i_t[1+i]=k ==> t_i=t_k */
  kT = get_kT(i_t, d);n_T = lg(kT)-1;mitk = kT[n_T];
  T = galoissubcyclo(utoi(n), utoi(pmodn), 0, 0);
  d0 = get_d0(absi(RgX_disc(T)), fn); /* d0*T_k(x) is in Z[x] */
  Data=mkvecn(6, H, GH, i_t, d0, kT, mkvecsmalln(6, n, pmodn, d, f, n_T, mitk));
  if (DEBUGLEVEL >= 6) timer_start(&ti);
  v_T = get_v_T(Data);
  if (DEBUGLEVEL >= 6) timer_printf(&ti, "get_v_G");
  r = RgXn_den_pval(v_T, kT, n_T, p);
  Rs = FpX_roots(T, p); /* FpX_roots returns sorted roots */
  for(s=1;lg(Rs)!=f+1;s++) Rs = ZpX_roots_nonsep(T, Rs, p, s);
  if(r+u<s) pari_err(e_MISC,"T(x) is not separable mod p^(r+u)");
  /* R and v_T are mod p^(r+u) */
  R = (r+u==s) ? Rs : ZX_Zp_liftroots(T, Rs, p, s, r+u);
  pr = powiu(p, r);pru = powiu(p, r+u); /* Usually, r=0, s=1, pr=1, pru=p */
  if(lgefint(pru)>3)  /* ULONG_MAX < p^(r+u), probably not occur */
  {
    for(k=1;k<=n_T;k++)
    {
      long itk = kT[k];
      gel(v_T, itk) = r ? RgX_to_FpX(RgX_Rg_mul(gel(v_T, itk), pr), pru):
                          RgX_to_FpX(gel(v_T, itk), pru);
    }
    Data2 = mkvecn(6, v_T, p, pr, pu, pru, mkvecsmall2(r, u));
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
      gel(v_T, itk) = r ? RgX_to_Flx(RgX_muls(gel(v_T, itk), upr), upru):
                          RgX_to_Flx(gel(v_T, itk), upru);
    }
    Data2 = mkvec2(v_T, mkvecsmalln(6, up, upr, upu, upru, r, u));
    R = ZV_to_nv(R);
if (DEBUGLEVEL >= 6) timer_start(&ti);
    for(i=1;i<=m;i++)
      gel(pols, i) = Flx_pol_newton_general(Data, Data2, R[i]);
if (DEBUGLEVEL >= 6) timer_printf(&ti, "Flx_pol_newton_general");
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

/* n is any integer prime to p */
static GEN
Flx_factcyclo_newton_general_lift(ulong n, ulong up, ulong m)
{
  pari_sp av = avma;
  GEN fn = factoru(n), z;
  long pmodn = up%n;
  long phin = eulerphiu_fact(fn), d = Fl_order(pmodn, phin, n), f = phin/d;
  long fK = znstar_conductor(znstar_generate(n, mkvecsmall(pmodn)));

#if DEBUGLEVEL==1
  pari_printf("(n,d,f)=(%ld,%ld,%ld)--> ",n,d,f);
#endif
  if(m!=1) m = f;
  z = Flx_factcyclo_newton_general(fK, up, m);
  if(n>fK)
  {
    long i;
    GEN vP = const_vec(n, NULL);
    for(i=1;i<=m;i++) gel(z, i) = Flx_conductor_lift(gel(z, i), up, n, fK, vP);
  }
  return gerepilecopy(av, z);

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
  if (DEBUGLEVEL >= 6)
    timer_printf(&ti, "Flx_factcyclo_lift (%ld,%ld)*(%ld,%ld)-->(%ld,%ld)-->(%ld,%ld)",
                     d1, nf1, d2, nf2, degpol(z), nf1*nf2, d1*d2/e, nf);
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
  GEN fu = factoru(n), fa = zm_to_ZM(fu), p0 = utoi(p);
  GEN T, X, pd_n, v, pols, C;
  long i, j, pmodn = p%n, phin = eulerphiu_fact(fu);
  long d = Fl_order(pmodn, phin, n), nf = phin/d;
  pari_timer ti;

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
Flx_factcyclo_newton_power(GEN N, ulong p, ulong m)
{
  pari_sp av = avma;
  long n = N[1], el = N[2], phin = N[4], g = N[5];
  GEN Rs, T, F, Data, pr, prs, pu, y, p0 = utoi(p);
  long pmodn = p%n, pmodel = p%el;
  long d, nf, r, s = 0, u = 1;

  /*
  *  n=el^e, e0<=e, phin=phi(el^e0),
  *  order of p in (Z/el)^* = order of p in (Z/el^e0)^*
  */
  d = Fl_order(pmodel, el-1, el);nf = phin/d;
  if (DEBUGLEVEL >= 6) err_printf("phi(%ld)=%ld*%ld\n", n, d, nf);
  if(nf == 1) {GEN P = polcyclo(n, 0);retmkvec(ZX_to_Flx(P, p));}
  for(y=p0;cmpiu(y,d)<=0;u++) y=muliu(y,p);  /* d < p^u */

  T = galoissubcyclo(utoi(n), utoi(pmodn), 0, 0);
  F = gausspol(T, N, p0, d, nf, g);
  r = RgX_den_pval(F, p0);
  Rs = FpX_roots(T, p0); /* FpX_roots returns sorted roots */
  for(s=1;lg(Rs)!=nf+1;s++) Rs = ZpX_roots_nonsep(T, Rs, p0, s);
  pr = powuu(p, r);prs = powuu(p, r+s); /* Usually, r=0, s=1, pr=1, prs=p */
  F = r ? RgX_to_FpX(RgX_Rg_mul(F, pr), prs) : RgX_to_FpX(F, prs);
#ifdef DEBUG
  err_printf("Flx_factcyclo_newton_power:(r,s)=(%ld,%ld)\n",r,s);
#endif
  pu = powuu(p, u);
  if(lgefint(pu)>3)  /* ULONG_MAX < p^u, probably not occur */
  {
    GEN Data = mkvec4(T, F, Rs, mkvecsmalln(6, d, nf, g, r, s, u));
    GEN z = FpX_factcyclo_newton_pre(Data, N, p0, m);
    long i, l = lg(z);GEN pols = cgetg(l, t_VEC);
    for(i=1;i<l;i++) gel(pols, i) = ZX_to_nx(gel(z, i));
    return gerepilecopy(av, pols);
  }

  if(m!=1) m = nf;
  Data = mkvec4(T, F, Rs, mkvecsmalln(6, d, nf, g, r, s, u));
  return gerepilecopy(av, Flx_factcyclo_newton_pre(Data, N, p, m));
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
    long d = Fl_order(p%el, el-1, el), f = phin/d, x = use_newton(d, f);
    v = x ? Flx_factcyclo_newton_power(N, p, m) : Flx_factcyclo_gen(n, p, m);
  }
  if(e1)
  {
    long i, l = lg(v), ele1 = upowuu(el, e1);
    for(i=1;i<l;i++) gel(v, i) = Flx_inflate(gel(v, i), ele1);
  }
  return gerepilecopy(av, v);
}

GEN
Flx_factcyclo_just_conductor(ulong n, ulong p, ulong m)
{
  pari_sp av = avma;
  GEN fa = factoru(n), EL = gel(fa, 1), E = gel(fa, 2), v1, v2;
  long l = lg(EL), i, n1, n2;
  long phin = eulerphiu_fact(fa), pmodn = p%n;
  long d = Fl_order(pmodn, phin, n), nf = phin/d;
  struct _gen_order gen;long ascent;

  gen = gen_ascent(fa, utoi(p), d, nf);
#if DEBUGLEVEL==1
  pari_printf("(%ld,%ld,%ld) gen=%ld max_deg=%ld\n",n,d,nf,gen.gen,gen.max_deg);
#endif
  if(gen.gen)
    return gerepilecopy(av, Flx_factcyclo_gen(n, p, m));
  else if(use_newton_general(n, d, nf, gen))
    return gerepilecopy(av, Flx_factcyclo_newton_general(n, p, m));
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

GEN
Flx_factcyclo(ulong n, ulong p, ulong m)
{
  pari_sp av = avma;
  GEN fa = factoru(n),  z;
  long phin = eulerphiu_fact(fa), pmodn = p%n;
  long d = Fl_order(pmodn, phin, n), nf = phin/d;
  long fK = znstar_conductor(znstar_generate(n, mkvecsmall(pmodn)));

#if DEBUGLEVEL==1
  pari_printf("(n,d,f)=(%ld,%ld,%ld) --> ",n,d,nf);
#endif
  if (DEBUGLEVEL >= 6) debug_out(fa, n, d, nf, utoi(p));
  if(m!=1) m = nf;
  if(nf == 1)
    {GEN P = polcyclo(n, 0);retmkvec(ZX_to_Flx(P, p));}
  else if(d==1)  /* p=1 (mod n), zeta_n in Z_p */
  {
    long i;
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
  z = Flx_factcyclo_just_conductor(fK, p, m);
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
  GEN fn,z1,z2,z3;
  long pmodn,phin,d,f,fK;
  struct _gen_order gen;

  fn = factoru(n);pmodn = umodiu(p, n);
  phin = eulerphiu_fact(fn);d = Fl_order(pmodn, phin, n);f = phin/d;
  /*
  fK = cond_K(fn, n, pmodn, f);
  */
  fK = znstar_conductor(znstar_generate(n, mkvecsmall(pmodn)));
  z1 = mkvec4(utoi(n), utoi(fK), utoi(d), utoi(f));

  n = fK;
  if(n==1)
  {
    z2 = mkvec4(gen_1,gen_1,gen_1,gen_1);
    z3 = mkvec2(gen_1,gen_1);
  }
  else
  {
    fn = factoru(n); pmodn = umodiu(p, n);
    phin = eulerphiu_fact(fn);d = Fl_order(pmodn, phin, n);f = phin/d;
    /*
    fK = cond_K(fn, n, pmodn, f);
    */
    fK = znstar_conductor(znstar_generate(n, mkvecsmall(pmodn)));
    z2 = mkvec4(utoi(n), utoi(fK), utoi(d), utoi(f));
    gen = gen_ascent(fn, p, d, f);
    z3 = mkvec2(utoi(gen.gen), utoi(gen.max_deg));
  }
  return mkvec4(p, z1, z2, z3);
}

static GEN
get_cond1(long n, GEN p)
{
  GEN fn = factoru(n),z;
  long pmodn=umodiu(p,n);
  long phin = eulerphiu_fact(fn),d = Fl_order(pmodn, phin, n),f = phin/d;
  long fK = cond_K(fn, n, pmodn, f);
  z = mkvec3(p, utoi(n), utoi(fK));
  return z;
}

static GEN
get_cond2(long n, GEN p)
{
  GEN z;
  long pmodn = umodiu(p, n);
  long fK = znstar_conductor(znstar_generate(n, mkvecsmall(pmodn)));
  z = mkvec3(p, utoi(n), utoi(fK));
  return z;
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
    GEN v = Flx_factcyclo_newton_power(N, p[2], m);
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
  {
    GEN z = (lgefint(p)>3)?FpX_factcyclo_newton_general_lift(n, p, m):
                           Flx_factcyclo_newton_general_lift(n, p[2], m);
    long i, l = lg(z);
    if(lgefint(p)<=3) for(i=1;i<l;i++) gel(z, i) = Flx_to_ZX(gel(z, i));
    for(i=1;i<l;i++) setvarn(gel(z, i), v);
    return gerepilecopy(av, z);
  }
  else if(flag==5)
  {
    GEN z = get_s_u(n, p);
    return gerepilecopy(av, z);
  }
  else if(flag==6)
  {
    GEN z = get_cond(n, p);
    return gerepilecopy(av, z);
  }
  else if(flag==7)
  {
    GEN z = get_cond1(n, p);
    return gerepilecopy(av, z);
  }
  else if(flag==8)
  {
    GEN z = get_cond2(n, p);
    return gerepilecopy(av, z);
  }
  else return gen_0;
}
