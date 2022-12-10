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

/*****************************************************************/
/*             All programs to compute L(chi,s)                */
/*      for Im(s) large, chi primitive Dirichlet character       */
/*****************************************************************/

/*
   This file contains programs to compute L(chi, s) for chi
   a Dirichlet character, and s a complex number with large
   imaginary part. Note that when Im(s) is "small", with the
   exception of Euler--MacLaurin, some of the programs may
   give completely wrong results, although the driver program
   tries to catch this. Similarly when |Re(s)| is large.
   As in lfun programs, chi is always converted to its primitive equivalent.

   Currently, in addition to the built-in lfun program, the file contains
   seven different programs for L(chi, s):
   (0) lfunlarge(C, s, "LF"): use the preexisting lfun.
   (1) lfunlarge(C, s, "EM"): use Euler--MacLaurin summation.
   (2) lfunlarge(0, s, "RS") or lfunlarge(, s, "RS"): use Riemann--Siegel
       for zeta(s) based on the paper of Arias de Reyna, but using the
       script in the book of Belabas--Cohen.
   (3) lfunlarge(C, s, "RS"): experimental version of Riemann--Siegel
       for L(chi, s) based on Siegel's original paper and
       a preprint of Cohen.
   (4) lfunlarge(C, s, "ZF"): use the Zetafast algorithm of Fischer,
       with as much parallelism as possible. Uses large amounts of
       memory, so unusable for large conductor of C or Im(s).
   (5) lfunlarge(C, s, "ZFN"): same, using slightly different
       parameters and less parallelism, so much less memory.
       Slower than "ZF" for small conductor or Im(s), faster otherwise.
   (6) lfunlarge(C, s, "RSST"): use Sandeep Tyagi's implementation
       of Riemann--Siegel, not always fastest but most robust.

   For all programs except "EM", "LF", and "RSST", adding "AB" (for abort)
   such as "RSAB" returns an error if the program does not work, otherwise the
   driver program tries another program, usually "LF" or "EM".

   In addition, C can also be a polynomial defining an abelian
   extension of Q.

   This file also provides the program zetahurwitzlarge(s, x)
   designed to be used when |Im(s)| is large, and much faster than
   zetahurwitz in that case.

   Finally, it also provides lerchlarge(s,a,lam), Riemann--Siegel
   type implementation of the Lerch transcendent by S. Tyagi, for now
   restricted to Im(lam) >= 0.
*/

/*******************************************************************/
/*                     parallel dirpowerssumfun                    */
/*******************************************************************/

/* Assume f is a totally multiplicative function of modulus 0 or 1
   (essentially a Dirichlet character). Compute simultaneously
   \sum_{1\le n\le N} f(n)n^s and \sum_{1\le n\le N} f(n)n^{-1-conj(s)}.
   Warning: s is conjugated, but not f. Main application for RS, where
   we need R(chi,s) and conj(R(chi,1-conj(s))). */

static GEN
Qtor(GEN x, long prec)
{ return typ(x) == t_FRAC? fractor(x, prec): x; }

static GEN
mycallvec(GEN f, long n, long prec)
{
  long tf = typ(f), N;
  if (tf == t_CLOSURE) return closure_callgen1prec(f, stoi(n), prec);
  N = lg(f) - 1; return gel(f, (n - 1) % N + 1);
}

static GEN
smalldirpowerssum(ulong N, GEN s, long fl, long prec)
{
  GEN vg = vecpowug(N, s, prec), S1;
  long n;
  S1 = Qtor(RgV_sum(vg), prec);
  if (!fl) return mkvec2(S1, S1);
  for (n = 1; n <= N; n++)
    gel(vg, n) = ginv(gmulsg(n, gconj(gel(vg, n))));
  return mkvec2(S1, Qtor(RgV_sum(vg), prec));
}

static GEN
mylfuncreatesmall(GEN f)
{
  GEN L = lfuncreate(f), gv = ldata_get_gammavec(L);
  if (lg(gv) != 2) pari_err_TYPE("mycharinit", f);
  return L;
}

/* mycallvec(f,n,prec) now gives vector of values */

static GEN
mycharvecinit(GEN f, long *ptisscal, long prec)
{
  GEN L, R;
  long tf, m, i, lf = 0, j;
  if (!f) { *ptisscal = 1; return f; }
  tf = typ(f); if (tf == t_CLOSURE) { *ptisscal = -1; return f; }
  if (tf != t_VEC || (lf = lg(f)) <= 2 || typ(gel(f, 1)) != t_INFINITY)
  { L = mkvec(mylfuncreatesmall(f)); lf = 3; *ptisscal = 1; }
  else
  {
    *ptisscal = 0; L = cgetg(lf - 1, t_VEC);
    for (i = 1; i < lf - 1; i++)
    {
      GEN tmp = gel(f, i + 1);
      if (gequal0(tmp)) tmp = gen_1;
      gel(L, i) = mylfuncreatesmall(tmp);
    }
  }
  m = 1;
  for (i = 1; i < lf - 1; i++)
    m = clcm(m, itos(ldata_get_conductor(gel(L, i))));
  for (i = 1; i < lf - 1; i++) gel(L, i) = lfunan(gel(L, i), m, prec);
  R = cgetg(m + 1, t_VEC);
  for (j = 1; j <= m; j++)
  {
    GEN tmp = cgetg(lf - 1, t_VEC);
    for (i = 1; i < lf - 1; i++) gel(tmp, i) = gmael(L, i, j);
    gel(R, j) = tmp;
  }
  return R;
}

static GEN
ginvvec(GEN V)
{
  long lv, i;
  GEN W;
  if (typ(V) != t_VEC) return ginv(V);
  lv = lg(V); W = cgetg(lv, t_VEC);
  for (i = 1; i < lv; i++) gel(W, i) = ginv(gel(V, i));
  return W;
}

static GEN
gmulvec(GEN V1, GEN V2)
{
  long lv, i;
  GEN W;
  if (typ(V1) != t_VEC) return gmul(V1, V2);
  lv = lg(V1);
  if (lg(V2) != lv) pari_err_TYPE("gmulvec", V2);
  W = cgetg(lv, t_VEC);
  for (i = 1; i < lv; i++) gel(W, i) = gmul(gel(V1, i), gel(V2, i));
  return W;
}

static GEN
gsqrvec(GEN V)
{
  long lv, i;
  GEN W;
  if (typ(V) != t_VEC) return gsqr(V);
  lv = lg(V); W = cgetg(lv, t_VEC);
  for (i = 1; i < lv; i++) gel(W, i) = gsqr(gel(V, i));
  return W;
}

static GEN
gmulvecsqlv(GEN Q, GEN V)
{
  long lq, i;
  GEN W;
  if (typ(V) != t_VEC) return RgV_Rg_mul(Q, V);
  lq = lg(Q); W = cgetg(lq, t_VEC);
  for (i = 1; i < lq; i++) gel(W, i) = gmulvec(gel(Q, i), V);
  return W;
}

/* P = prime divisors of (squarefree) n, V[i] = i^s for i <= sq.
 * Return NULL if n is not sq-smooth, else f(n)n^s */
static GEN
smallfactvec(ulong n, GEN P, ulong sq, GEN V)
{
  long i, l;
  ulong p, m, o;
  GEN c;
  if (n <= sq) return gel(V,n);
  l = lg(P); m = p = uel(P, l-1); if (p > sq) return NULL;
  for (i = l-2; i > 1; i--, m = o) { p = uel(P,i); o = m*p; if (o > sq) break; }
  c = gel(V,m); n /= m; /* m <= sq, o = m * p > sq */
  if (n > sq) { c = gmulvec(c, gel(V,p)); n /= p; }
  return gmulvec(c, gel(V,n));
}

GEN
_parsqfboth_worker(GEN gk, GEN vZ, GEN vVQ, GEN vV, GEN P, GEN Nsqstep)
{
  pari_sp av2 = avma;
  GEN Z1 = gel(vZ, 1), Z2 = gel(vZ, 2), V1 = gel(vV, 1), V2 = gel(vV, 2);
  GEN VQ1 = gel(vVQ, 1), VQN, v, S1, S2;
  GEN Q1 = gel(VQ1, 1), Q2 = gel(VQ1, 2), Q3 = gel(VQ1, 3), Q6 = gel(VQ1, 4);
  GEN QN = gen_0, Q2N = gen_0, Q3N = gen_0, Q6N = gen_0;
  long k = itos(gk), N = Nsqstep[1], sq = Nsqstep[2], step = Nsqstep[3];
  long x1 = 1 + step * k, x2, j, lv, fl = !gcmp0(V2), lvv = 0;
  ulong a, b, c, e, q;
  if (typ(gel(V1, 1)) == t_VEC)
  { lvv = lg(gel(V1, 1)) - 1; S1 = zerovec(lvv); S2 = zerovec(lvv); }
  else { S1 = gen_0; S2 = gen_0; }
  if (fl)
  { VQN = gel(vVQ, 2); QN = gel(VQN, 1); Q2N = gel(VQN, 2);
    Q3N = gel(VQN, 3); Q6N = gel(VQN, 4); }
  /* beware overflow, fuse last two bins (avoid a tiny remainder) */
  x2 = (N >= 2*step && N - 2*step >= x1)? x1 - 1 + step: N;
  v = vecfactorsquarefreeu_coprime(x1, x2, P);
  lv = lg(v);
  for (j = 1; j < lv; j++)
    if (gel(v,j))
    {
      ulong d = x1 - 1 + j; /* squarefree, coprime to 6 */
      GEN t1 = smallfactvec(d, gel(v,j), sq, V1), t2 = gen_0, u1, u2 = gen_0;
      /* = f(d) d^s */
      if (!t1 || gequal0(t1)) continue;
      if (fl) t2 = ginvvec(gmulsg(d, gconj(t1)));
      /* warning: gives 1/conj(f(d)) d^(-1-conj(s)), equal to
         f(d) d^(-1-conj(s)) only if |f(d)|=1. */
      /* S += f(d) d^s * Z[q] */
      q = N / d;
      if (q == 1)
      {
        S1 = gadd(S1, t1); if (fl) S2 = gadd(S2, t2);
        continue;
      }
      if (q <= sq) { u1 = gel(Z1, q); if (fl) u2 = gel(Z2, q); }
      else
      {
        a = usqrt(q); b = usqrt(q / 2); c = usqrt(q / 3); e = usqrt(q / 6);
        u1 = gadd(gadd(gel(Q1,a), gel(Q2,b)), gadd(gel(Q3,c), gel(Q6,e)));
        if (fl)
          u2 = gadd(gadd(gel(QN,a), gel(Q2N,b)), gadd(gel(Q3N,c), gel(Q6N,e)));
      }
      S1 = gadd(S1, gmulvec(t1, u1)); if (fl) S2 = gadd(S2, gmulvec(t2, u2));
    }
  return gerepilecopy(av2, mkvec2(S1, S2));
}

/* does n^s require log(x) ? */
static long
get_needlog(GEN s)
{
  switch(typ(s))
  {
    case t_REAL: return 2; /* yes but now powcx */
    case t_COMPLEX: return 1; /* yes using powcx */
    default: return 0; /* no */
  }
}

GEN
_parsumprimeWfunboth_worker(GEN gk, GEN s, GEN W1, GEN W2, GEN f, GEN Nsqprec)
{
  pari_sp av2;
  GEN S1, S2 = gen_0, logp;
  forprime_t T;
  long k = itou(gk), N = Nsqprec[1], sq = Nsqprec[2], precp;
  long STEP = Nsqprec[3], prec0 = Nsqprec[4], prec1 = Nsqprec[5], p;
  long gp[] = {evaltyp(t_INT)|_evallg(3), evalsigne(1)|evallgefint(3),0};
  long needlog = get_needlog(s), fl = !gequal0(W2), lv;

  if (f && gequal0(f)) f = NULL;
  if (!f) lv = 0;
  else
  {
    GEN tmp = mycallvec(f, 1, prec1);
    lv = typ(tmp) == t_VEC ? lg(tmp) - 1 : 0;
  }
  precp = 0; logp = NULL;
  if (lv) { S1 = const_vec(lv, real_0(prec1)); if (fl) S2 = const_vec(lv, real_0(prec1)); }
  else { S1 = real_0(prec1); if (fl) S2 = real_0(prec1); }
  u_forprime_init(&T, k * STEP + sq + 1, minss(N, (k + 1) * STEP + sq));
  av2 = avma;
  while ((p = u_forprime_next(&T)))
  {
    GEN u = gen_0, ks = f ? mycallvec(f, p, prec1) : gen_1;
    long zks = !gequal0(ks);
    gp[2] = p;
    if (needlog)
    {
      if (!logp)
        logp = logr_abs(utor(p, prec1));
      else
      { /* log p = log(precp) + 2 atanh((p - precp) / (p + precp)) */
        ulong a = p >> 1, b = precp >> 1; /* p = 2a + 1, precp = 2b + 1 */
        GEN z = atanhuu(a - b, a + b + 1, prec1); /* avoid overflow */
        shiftr_inplace(z, 1); logp = addrr(logp, z);
      }
      if (zks)
        u = needlog == 1? powcx(gp, logp, s, prec0) : mpexp(gmul(s, logp));
    }
    else { if (zks) u = gpow(gp, s, prec0); }
    if (zks)
    {
      S1 = gadd(S1, gmulvec(gel(W1, N / p), gmul(ks, u)));
      if (fl)
        S2 = gadd(S2, gdiv(gmulvec(ks, gel(W2, N / p)), gmulsg(p, gconj(u))));
    }
    precp = p;
    if ((p & 0x1ff) == 1)
    {
      if (!logp) gerepileall(av2, 2, &S1, &S2);
      else gerepileall(av2, 3, &S1, &S2, &logp);
    }
  }
  return gcopy(mkvec2(S1, S2));
}

static GEN
smalldirpowerssumfunvec_i(GEN f, ulong N, GEN s, long prec)
{
  long n;
  GEN S = real_0(prec);
  if (f && gequal0(f)) f = NULL;
  if (f)
  {
    GEN tmp = mycallvec(f, 1, prec);
    if (typ(tmp) == t_VEC) S = const_vec(lg(tmp) - 1, real_0(prec));
  }
  for (n = 1; n <= N; n++)
  {
    GEN ks = mycallvec(f, n, prec);
    if (!gequal0(ks)) S = gadd(S, gmul(ks, gpow(utoipos(n), s, prec)));
  }
  return S;
}

static GEN
smalldirpowerssumfunvec(GEN f, ulong N, GEN s, long fl, long prec)
{
  GEN tmp = smalldirpowerssumfunvec_i(f, N, s, prec);
  if (fl) return mkvec2(tmp, smalldirpowerssumfunvec_i(f, N, gsubgs(gneg(gconj(s)), 1), prec));
  else return mkvec2(tmp, tmp);
}

static GEN
getscal(GEN V, long isscal)
{
  long lv;
  if (isscal != 1 || typ(V) != t_VEC) return V;
  lv = lg(V);
  switch (lv)
  {
    case 2: return gel(V, 1);
    case 3: return mkvec2(getscal(gel(V, 1), 1), getscal(gel(V, 2), 1));
    default: pari_err_TYPE("getscal", V);
  }
  return NULL; /*LCOV_EXCL_LINE*/
}

GEN
pardirpowerssumfun(GEN f, ulong N, GEN s, long both, long prec)
{
  const ulong step = 2048;
  pari_sp av = avma;
  GEN P, V1, W1, Q1, V2 = gen_0, W2 = gen_0, QN = gen_0, c2, c2N;
  GEN Q2, Q2N = gen_0, Q3, Q3N = gen_0, Q6, Q6N = gen_0;
  GEN S1, S2, RES, Z1, Z2 = gen_0, logp;
  long gp[] = {evaltyp(t_INT)|_evallg(3), evalsigne(1)|evallgefint(3),0};
  ulong a, b, c, e, q, n, sq, fl;
  long prec0, prec1, needlog, lv = 0, isscal;
  GEN unvec, zervec, re0, re1, tmp2;

  f = mycharvecinit(f, &isscal, prec);
  if (f)
  {
    tmp2 = mycallvec(f, 2, prec + EXTRAPRECWORD);
    if (typ(tmp2) == t_VEC)
    {
      lv = lg(tmp2) - 1; unvec = const_vec(lv, gen_1);
      zervec = const_vec(lv, gen_0);
    }
    else { unvec = gen_1; zervec = gen_0; }
  }
  else { tmp2 = gen_1; unvec = gen_1; zervec = gen_0; }
  if (N <= 0) return f ? zerovec(lv) : gen_0;
  fl = both && gcmp(real_i(s), gneg(ghalf));
  if (f && N < 49)
    return gerepilecopy(av, getscal(smalldirpowerssumfunvec(f, N, s, fl, prec), isscal));
  if (!f && N < 10000UL)
    return gerepilecopy(av, smalldirpowerssum(N, s, fl, prec));
  sq = usqrt(N);
  V1 = cgetg(sq+1, t_VEC); W1 = cgetg(sq+1, t_VEC); Q1 = cgetg(sq+1, t_VEC);
  if (fl)
  {
    V2 = cgetg(sq+1, t_VEC); W2 = cgetg(sq+1, t_VEC); QN = cgetg(sq+1, t_VEC);
  }
  prec1 = prec0 = prec + EXTRAPRECWORD;
  s = gprec_w(s, prec0);
  needlog = get_needlog(s);
  if (needlog == 1) prec1 = powcx_prec(log2((double)N), s, prec);
  gel(V1,1) = gel(W1,1) = gel(Q1,1) = unvec;
  if (fl) { gel(V2,1) = gel(W2,1) = gel(QN,1) = unvec; }
  c2 = gpow(gen_2, s, prec0); c2N = ginv(gmul2n(gconj(c2), 1));
  re0 = real_0(prec0); re1 = real_1(prec0);
  if (f)
  { c2 = gmul(c2, tmp2); c2N = gmul(c2N, tmp2); }
  gel(V1,2) = c2; /* f(2) 2^s */
  gel(W1,2) = gmul(re1, gadd(c2, unvec));
  gel(Q1,2) = gmul(re1, gadd(gsqrvec(c2), unvec));
  if (fl)
  {
    gel(V2,2) = c2N; gel(W2,2) = gmul(re1, gadd(c2N, unvec));
    gel(QN,2) = gmul(re1, gadd(gsqrvec(c2N), unvec));
  }
  logp = NULL;
  for (n = 3; n <= sq; n++)
  {
    GEN u1 = zervec, u2 = zervec, ks = f ? mycallvec(f, n, prec) : gen_1;
    long zks = !gequal0(ks);
    if (odd(n))
    {
      gp[2] = n;
      if (needlog)
      {
        if (!logp)
          logp = logr_abs(utor(n, prec1));
        else
        { /* log n = log(n-2) + 2 atanh(1 / (n - 1)) */
          GEN z = atanhuu(1, n - 1, prec1);
          shiftr_inplace(z, 1); logp = addrr(logp, z);
        }
        if (zks)
          u1 = needlog == 1? powcx(gp, logp, s, prec0) : mpexp(gmul(s, logp));
      }
      else { if (zks) u1 = gpow(gp, s, prec0); }
      if (zks)
      {
        if(fl) u2 = gmul(ks, ginv(gmulsg(n, gconj(u1))));
        u1 = gmul(ks, u1); /* f(n) n^s */
      }
    }
    else
    {
      u1 = gmulvec(c2, gel(V1, n >> 1));
      if (fl) u2 = gmulvec(c2N, gel(V2, n >> 1));
    }
    gel(V1,n) = u1; /* f(n) n^s */
    gel(W1,n) = gadd(gel(W1,n-1), gel(V1,n));       /* = sum_{i<=n} f(i)i^s */
    gel(Q1,n) = gadd(gel(Q1,n-1), gsqrvec(gel(V1,n))); /* = sum_{i<=n} f(i^2)i^2s */
    if (fl)
    {
      gel(V2,n) = u2;
      gel(W2,n) = gadd(gel(W2,n-1), gel(V2,n));
      gel(QN,n) = gadd(gel(QN,n-1), gsqrvec(gel(V2,n)));
    }
  }
  Q2 = gmulvecsqlv(Q1, gel(V1,2));
  Q3 = gmulvecsqlv(Q1, gel(V1,3));
  Q6 = gmulvecsqlv(Q1, gel(V1,6));
  if (fl)
  {
    Q2N = gmulvecsqlv(QN, gel(V2,2));
    Q3N = gmulvecsqlv(QN, gel(V2,3));
    Q6N = gmulvecsqlv(QN, gel(V2,6));
  }
  if (typ(zervec) == t_VEC)
  { S1 = const_vec(lv, re0); S2 = const_vec(lv, re0); }
  else { S1 = re0; S2 = re0; }
  RES = mkvec2(S1, S2);
  {
    GEN fspec = f ? f : gen_0;
    long m = mt_nbthreads();
    long STEP = maxss(N / (4 * m), 1);
    GEN VS = mkvecsmalln(5, N, sq, STEP, prec0, prec1);
    GEN FUN = strtoclosure("_parsumprimeWfunboth_worker", 5, s, W1, W2, fspec, VS);
    RES = gadd(RES, parsum(gen_0, utoipos((N - 1) / STEP), FUN));
  }
  P = mkvecsmall2(2, 3);
  Z1 = cgetg(sq+1, t_VEC);
  /* a,b,c,e = sqrt(q), sqrt(q/2), sqrt(q/3), sqrt(q/6)
   * Z[q] = Q[a] + 2^s Q[b] + 3^s Q[c] + 6^s Q[e], with Q[0] = 0 */
  gel(Z1, 1) = unvec;
  gel(Z1, 2) = gel(W1, 2);
  gel(Z1, 3) = gel(W1, 3);
  gel(Z1, 4) = gel(Z1, 5) = gel(W1, 4);
  gel(Z1, 6) = gel(Z1, 7) = gadd(gel(W1, 4), gel(V1, 6));
  if (fl)
  {
    Z2 = cgetg(sq+1, t_VEC);
    gel(Z2, 1) = unvec;
    gel(Z2, 2) = gel(W2, 2);
    gel(Z2, 3) = gel(W2, 3);
    gel(Z2, 4) = gel(Z2, 5) = gel(W2, 4);
    gel(Z2, 6) = gel(Z2, 7) = gadd(gel(W2, 4), gel(V2, 6));
  }
  a = 2; b = c = e = 1;
  for (q = 8; q <= sq; q++)
  { /* Gray code: at most one of a,b,c,d differs (by 1) from previous value */
    GEN z1 = gel(Z1, q - 1), z2 = gen_0;
    ulong na, nb, nc, ne, na2, nb2, nc2, ne2;
    if (fl) z2 = gel(Z2, q - 1);
    if ((na = usqrt(q)) != a)
    { a = na; na2 = na * na; z1 = gadd(z1, gel(V1, na2)); if (fl) z2 = gadd(z2, gel(V2, na2)); }
    else if ((nb = usqrt(q / 2)) != b)
    { b = nb; nb2 = 2 * nb * nb; z1 = gadd(z1, gel(V1, nb2)); if (fl) z2 = gadd(z2, gel(V2, nb2)); }
    else if ((nc = usqrt(q / 3)) != c)
    { c = nc; nc2 = 3 * nc * nc; z1 = gadd(z1, gel(V1, nc2)); if (fl) z2 = gadd(z2, gel(V2, nc2)); }
    else if ((ne = usqrt(q / 6)) != e)
    { e = ne; ne2 = 6 * ne * ne; z1 = gadd(z1, gel(V1, ne2)); if (fl) z2 = gadd(z2, gel(V2, ne2)); }
    gel(Z1,q) = z1; if (fl) gel(Z2,q) = z2;
  }
  {
    GEN vQ1 = mkvec4(Q1, Q2, Q3, Q6), vQ2 = gen_0, FUN;
    if (fl) vQ2 = mkvec4(QN, Q2N, Q3N, Q6N);
    FUN = strtoclosure("_parsqfboth_worker", 5, mkvec2(Z1, Z2), mkvec2(vQ1, vQ2), mkvec2(V1, V2), P, mkvecsmall3(N, sq, step));
    RES = gadd(RES, parsum(gen_0, utoipos(maxss(0, (N - 1) / step - 1)), FUN));
  }
  if (!fl) gel(RES, 2) = gel(RES, 1);
  return gerepilecopy(av, getscal(RES, isscal));
}

GEN
pardirpowerssum0(GEN N, GEN s, GEN f, long both, long prec)
{
  pari_sp av = avma;
  GEN R;
  if (typ(N) != t_INT) pari_err_TYPE("pardirpowerssum", N);
  R = pardirpowerssumfun(f, itou(N), s, both, prec);
  return both ? R : gerepilecopy(av, gel(R, 1));
}

GEN
pardirpowerssum(ulong N, GEN s, long prec)
{
  pari_sp av = avma;
  return gerepilecopy(av, gel(pardirpowerssumfun(NULL, N, s, 0, prec), 1));
}

/*****************************************************************/
/*                      Character programs                       */
/*****************************************************************/

/* A character, always assumed primitive can be given in the following formats:
   -- omitted or 0: special to zetaRS,
   -- a t_INT: assumed to be a discriminant,
   -- a t_INTMOD: a conrey character,
   -- a pair [G,chi] or [bnr,chi],
   -- a vector [oo,C1,C2,...] where the Ci are characters as above having
   the same moduli. This last format is reserved for implementation purposes,
   but should not be used by a casual user.
*/

/* Is C a list of chars beginning with oo */
static long
islistchars(GEN C)
{
  long lC;
  return C && typ(C) == t_VEC && (lC = lg(C)) >= 3 && typ(gel(C, 1)) == t_INFINITY ? lC : 0;
}

/* Given a true char C (not a list or 0), give
   [lfuncreate(C),parity (0 or 1), rootno, conductor, Gauss sum */
static GEN
mylfuncreate(GEN C, long prec)
{
  GEN L = lfuncreate(C), gv = ldata_get_gammavec(L), ga, gm, e, ro = gen_1;
  if (lg(gv) != 2) pari_err_TYPE("lfunlarge", C);
  gm = ldata_get_conductor(L); e = gel(gv, 1);
  if (typ(C) != t_INT) ro = gel(lfunrootres(L, prec2nbits(prec)), 3);
  ga = gmul(ro, gsqrt(gm, prec)); if (!gequal0(e)) ga = mulcxI(ga);
  return mkvec5(L, e, ro, gm, ga);
}

/* Given char or listchar C, give
   [listvecan, modulus, listparities, listrootnos, listgaussums,
   C, maxt, prec, algonum], with listvecan transposed so as to be callable
   directly. If maxt is set, no vecan longer than maxn depending on the
   algorithm used. maxt is assumed to be T+|sig|. */

static GEN zetahurwitzinit(GEN s, long bitprec);
static GEN zetafastdata(long q, GEN T, long bit);

static GEN
mycharinit(GEN C, GEN maxt, long num, long prec)
{
  GEN L, LVC, CR, LE, LRO, LGA;
  long F, i, j, lC, lc, maxn = 0, mlim, bitprec = prec2nbits(prec);
  if (!C || gequal0(C)) return mkvecn(9, mkvec(gen_1), gen_1, mkvec(gen_0), mkvec(gen_1), mkvec(gen_1), gen_0, maxt, stoi(prec), stoi(num));
  lC = islistchars(C); if (lC == 3) { C = gel(C, 2); lC = 0; }
  if (!lC)
  {
    CR = mylfuncreate(gequal0(C) ? gen_1 : C, prec + 1); lC = 3;
    L = mkvec(gel(CR, 1)); LE = mkvec(gel(CR, 2)); LRO = mkvec(gel(CR, 3));
    LGA = mkvec(gel(CR, 5)); F = itos(gel(CR, 4));
  }
  else
  {
    F = 0; lc = lC - 1;
    L = cgetg(lc, t_VEC); LE = cgetg(lc, t_VEC); LRO = cgetg(lc, t_VEC);
    LGA = cgetg(lc, t_VEC);
    for (i = 1; i < lc; i++)
    {
      GEN tmp = gel(C, i + 1);
      long Fp;
      if (gequal0(tmp)) tmp = gen_1;
      CR = mylfuncreate(tmp, prec + 1);
      gel(L, i) = gel(CR, 1); gel(LE, i) = gel(CR, 2);
      gel(LRO, i) = gel(CR, 3); gel(LGA, i) = gel(CR, 5);
      Fp = itos(gel(CR, 4));
      if (!F) F = Fp;
      else if(F != Fp)
        pari_err(e_MISC, "not the same conductors in mycharinit");
    }
  }
  if (maxt)
  {
    GEN Z;
    long LD = LOWDEFAULTPREC, anum = labs(num);
    switch(anum)
    {
      case 0: maxn = zetahurwitzinit(gmul(maxt, gen_I()), bitprec + 64)[1]; break;
      case 1: case 3: Z = zetafastdata(F, maxt, bitprec + 64);
        maxn = maxss(Z[3], Z[4]); break;
      case 2: maxn = itos(gceil(gsqrt(gdiv(gmulsg(F, maxt), Pi2n(1, LD)), LD))); break;
      case 5: maxn = F; break;
      case 4: pari_err(e_MISC, "no need to initialize character in lfun");
      default: pari_err(e_MISC, "incorrect algorithm number");
    }
    maxn += 3;
  }
  mlim = maxn ? minss(F, maxn) : F;
  for (i = 1; i < lC - 1; i++)
    gel(L, i) = lfunan(gel(L, i), mlim, prec + 1);
  if (lC == 3) LVC = gel(L, 1);
  else
  {
    LVC = cgetg(mlim + 1, t_VEC);
    for (j = 1; j <= mlim; j++)
    {
      GEN tmp = cgetg(lC - 1, t_VEC);
      for (i = 1; i < lC - 1; i++) gel(tmp, i) = gmael(L, i, j);
      gel(LVC, j) = tmp;
    }
  }
  return mkvecn(9, LVC, stoi(F), LE, LRO, LGA, C, maxt, stoi(prec), stoi(num));
}

static int
ischarinit(GEN VCALL)
{
  long i;
  if (typ(VCALL) != t_VEC || lg(VCALL) != 10) return 0;
  for (i = 1; i <= 5; i++)
    if (i != 2 && typ(gel(VCALL, i)) != t_VEC) return 0;
  return 1;
}

/* Fundamental assumptions: n >= 1, and if n > #VC then #VC = F,
   the conductor of the character or multicharacter X.
   VC contains [X(1),X(2),...X(L)], with L <= F, and L >= 2 when F > 1.
   In particular, F = 1 if and only if L = 1. */
static GEN
mycall(GEN VC, long n)
{
  long lv = lg(VC) - 1;
  GEN tmp = n <= lv ? gel(VC, n) : gel(VC, ((n - 1) % lv) + 1);
  return gequal0(tmp) ? NULL : tmp;
}

static GEN
myzncharconj(GEN CHI)
{
  long tc = 0, lC;
  GEN chi, G;
  if (!CHI) return CHI; else tc = typ(CHI);
  if ((lC = islistchars(CHI)))
  {
    GEN R = cgetg(lC, t_VEC);
    long i;
    gel(R, 1) = gel(CHI, 1);
    for (i = 2; i < lC; i++) gel(R, i) = myzncharconj(gel(CHI, i));
    return R;
  }
  switch(tc)
  {
    case t_INT: return CHI;
    case t_INTMOD: return ginv(CHI);
    case t_VEC: case t_COL:
      if (lg(CHI) != 3) break;
      G = gel(CHI, 1); chi = gel(CHI, 2);
      return mkvec2(G, charconj(G, chi));
    default: break;
  }
  pari_err_TYPE("myzncharconj", CHI);
  return NULL; /*LCOV_EXCL_LINE*/
}

static GEN get_chivec(GEN VCALL) { return gel(VCALL, 1); }
static long get_modulus(GEN VCALL) { return itos(gel(VCALL, 2)); }
static GEN get_signat(GEN VCALL) { return gel(VCALL, 3); }
static GEN get_rootno(GEN VCALL) { return gel(VCALL, 4); }
static GEN get_gauss(GEN VCALL) { return gel(VCALL, 5); }
static GEN get_char(GEN VCALL) { return gel(VCALL, 6); }
static GEN get_maxt(GEN VCALL) { return gel(VCALL, 7); }
static long get_prec(GEN VCALL) { return itos(gel(VCALL, 8)); }
static long get_algo(GEN VCALL) { return itos(gel(VCALL, 9)); }

static GEN
gnegvec(GEN V1, GEN V2)
{
  long lv, i;
  GEN W;
  if (typ(V1) != t_VEC) return gequal0(V1) ? V2 : gneg(V2);
  lv = lg(V1);
  if (lg(V2) != lv) pari_err_TYPE("gdivvec", V2);
  W = cgetg(lv, t_VEC);
  for (i = 1; i < lv; i++)
    gel(W, i) = gequal0(gel(V1, i)) ? gel(V2, i) : gneg(gel(V2, i));
  return W;
}

static GEN
mygconj(GEN V)
{
  GEN W;
  long tv = typ(V), lv, i;
  if (tv != t_VEC)
    return tv == t_INFINITY || tv == t_VECSMALL ? V : gconj(V);
  lv = lg(V); W = cgetg(lv, t_VEC);
  for (i = 1; i < lv; i++) gel(W, i) = mygconj(gel(V, i));
  return W;
}

/* warning: 3 is signat, 5 is gauss */
static GEN
myinitconj(GEN VCALL)
{
  GEN CONJ = mygconj(VCALL);
  gel(CONJ, 5) = gnegvec(gel(CONJ, 3), gel(CONJ, 5));
  return CONJ;
}

/*****************************************************************/
/*                   Euler--MacLaurin algorithm                  */
/*****************************************************************/

static GEN
zetahurwitzinit(GEN s, long bitprec)
{
  GEN a = gneg(s), ra = real_i(a), rndra = ground(ra);
  long k, N, prec = nbits2prec(bitprec);

  if (gsigne(rndra) >= 0 && gexpo(gsub(a, rndra)) < 16 - bitprec)
    /* s ~ negative integer */
    return mkvecsmall3(1, 2 * itos(gceil(gmul2n(gaddgs(ra, 1), -1))), prec);
  else
  {
    long LD = LOWDEFAULTPREC;
    double c = typ(a) == t_INT ? 1. : 20. * log(bitprec * 1.);
    double kd = bitprec * LOG2 / (1 + rtodbl(glambertW(dbltor(M_PI / c), 0, LD)));
    double ke = gtodouble(ra) + 1.5;
    if (ke > kd) kd = ke;
    kd *= 10; /* heuristic!!! */
    k = (long) 2 * ceil(kd / 2);
    N = itos(gceil(gadd(ghalf,gpow(gabs(gmul2n(gdivgs(gmul(binomial0(a, stoi(k + 1)), bernreal(k + 2, LD)), k + 2), bitprec + 1), LD), ginv(gsubsg(k + 1, ra)), LD))));
    if (N < 1) N = 1;
  }
  (void)bernvec(k >> 1);
  return mkvecsmall3(N, k, prec);
}

static GEN
zetahurwitzS2(GEN s, GEN x, GEN Nkprec)
{
  long N = Nkprec[1], k = Nkprec[2], prec = Nkprec[3], j;
  GEN Nx = gaddgs(x, N - 1), Nx2 = gpowgs(Nx, -2), a = gneg(s), S2 = gen_0;
  for (j = k; j >= 2; j -= 2)
  {
    GEN aj = gsubgs(a, j);
    S2 = gmul(gdivgs(gmul(aj, gaddgs(aj, 1)), j * (j + 1)), gmul(S2, Nx2));
    S2 = gadd(S2, gdivgs(bernreal(j, prec), j));
  }
  S2 = gadd(ghalf, gdiv(gmul(S2, a), Nx));
  if (!gequal1(s)) S2 = gadd(S2, gdiv(Nx, gaddgs(a, 1)));
  S2 = gmul(gpow(Nx, a, prec), S2);
  if (gequal1(s)) S2 = gadd(S2, glog(Nx, prec));
  return S2;
}

GEN
_hurwitzS2_worker(GEN gr, GEN s, GEN Nkprec, GEN VC, GEN gF)
{
  long r = itos(gr), F = itou(gF);
  GEN c = mycall(VC, r);
  if (!c) return gen_0;
  return gmul(c, zetahurwitzS2(s, sstoQ(r, F), Nkprec));
}

static GEN
scal(GEN z)
{
  if(typ(z) == t_VEC && lg(z) == 2) z = gel(z, 1);
  return z;
}

static GEN
scalboth(GEN z)
{
  GEN y; long lz, i;
  if (typ(z) != t_VEC) return z;
  lz = lg(z); y = cgetg(lz, t_VEC);
  for (i = 1; i < lz; i++) gel(y, i) = scal(gel(z, i));
  return y;
}

static GEN
lfunEM_i(GEN VCALL, GEN s, long bitprec)
{
  GEN Nkprec, S2, S1, a = gneg(s), gF;
  GEN C = get_char(VCALL), VC = get_chivec(VCALL);
  long prec, F = get_modulus(VCALL);
  gF = utoipos(F); bitprec += 32;
  Nkprec = zetahurwitzinit(s, bitprec); prec = Nkprec[3];
  S2 = parsum(gen_1, gF, strtoclosure("_hurwitzS2_worker", 4, s, Nkprec, VC, gF));
  S2 = scal(S2);
  if (C && gequal0(C)) C = NULL;
  S1 = gel(pardirpowerssumfun(C, F * Nkprec[1], a, 0, prec), 1);
  S1 = scal(S1);
  return gsub(S1, gmul(gpow(gF, a, prec), S2));
}

static GEN lfunEM(GEN C, GEN s, long bitprec);

/*****************************************************************/
/*                      Zetafast for L(chi,s)                    */
/*                   Algorithms of Kurt Fischer                  */
/*                    Naive version from book                    */
/*****************************************************************/

static double
solvedivlog(double a, double b)
{
  double x = a * log(a) + b;
  long i;
  if (a <= 0 || x < a)
    pari_err(e_MISC, "incorrect input in solvedivlog");
  for (i = 1; i <= 2; i++) x = (a * (log(x) - 1) + b) / (1 - a / x);
  return x;
}

static GEN
zetafastdata(long q, GEN T, long bit)
{
  double qT = q * gtodouble(T), L;
  long v = bit >> 1, N, M0, M, LD = LOWDEFAULTPREC;
  N = maxss((long)floor(0.5 + 5 * sqrt(qT) / bit), 1);
  L = bit * M_LN2 - gtodouble(glog(mpfactr(v, LD), LD));
  M0 = (long)ceil(qT * exp(L / v) / (2 * M_PI * N));
  M = (long)ceil(N * solvedivlog(v * 1., L));
  return mkvecsmall4(v, N, M0, M);
}

static GEN
vecsumchi(GEN V, GEN VC)
{
  GEN S, un = mycall(VC, 1);
  long n;
  if (lg(VC) == 2) return gmul(un, vecsum(V));
  S = gmul(un, gel(V, 1));
  for (n = 2; n < lg(V); n++)
  {
    GEN c = mycall(VC, n);
    if (c) S = gadd(S, gmul(c, gel(V, n)));
  }
  return S;
}

static GEN
vecsumchi2(GEN MV, GEN VC, long M0, long w)
{
  GEN S = gmul(mycall(VC, 1), gmael(MV, 1, w + 1));
  long n;
  for (n = 2; n <= M0; n++)
  {
    GEN c = mycall(VC, n);
    if (c) S = gadd(S, gmul(c, gmael(MV, n, w + 1)));
  }
  return S;
}

GEN
_MVE_worker(GEN gm, GEN Z, GEN s, GEN vFprec)
{
  long m = itou(gm), v = vFprec[1], F = vFprec[2], prec = vFprec[3];
  GEN Zm;
  if (cgcd(F, m) > 1) return zerovec(v);
  Zm = gaddsg(m, Z);
  return gpowers0(ginv(Zm), v - 1, gpow(Zm, s, prec));
}

GEN
_V2_worker(GEN gw, GEN VCE, GEN MVE, GEN VC, GEN gM0)
{
  pari_sp av = avma;
  long w = itou(gw), M0 = itou(gM0);
  return gerepileupto(av, gmul(gel(VCE, w + 1), vecsumchi2(MVE, VC, M0, w)));
}

static GEN
gdivvec(GEN V1, GEN V2)
{
  long lv, i;
  GEN W;
  if (typ(V1) != t_VEC) return gdiv(V1, V2);
  lv = lg(V1);
  if (lg(V2) != lv) pari_err_TYPE("gdivvec", V2);
  W = cgetg(lv, t_VEC);
  for (i = 1; i < lv; i++) gel(W, i) = gdiv(gel(V1, i), gel(V2, i));
  return W;
}

static GEN
zetafastE1_i(GEN VCALL, GEN s, GEN data, long par, long bit)
{
  GEN VCE, S, MVE, Z, tmp, G, VC = get_chivec(VCALL), gau;
  long v = data[1], N = data[2], M0 = data[3], q = get_modulus(VCALL);
  long prec = nbits2prec(bit), w;
  Z = mulcxI(gdivsg(q, gmulsg(2 * N, mppi(prec))));
  S = vecsumchi(dirpowers(M0, s, prec), VC);
  if (par)
  {
    VCE = cgetg(v + 1, t_VEC); gel(VCE, 1) = gen_1; tmp = gen_1;
    for (w = 0; w <= v - 2; w++)
    {
      tmp = gmul(tmp, gdivgs(gmul(Z, gsubgs(s, w)), -(w + 1)));
      gel(VCE, w + 2) = tmp;
    }
    MVE = parvector(M0, strtoclosure("_MVE_worker", 3, Z, s, mkvecsmall3(v, q, prec)));
    S = gsub(S, parsum(gen_0, stoi(v - 1), strtoclosure("_V2_worker", 4, VCE, MVE, VC, stoi(M0))));
  }
  else
  {
    GEN VZ = gpowers(gneg(Z), v - 1), C;
    GEN VE = cgetg(M0 + 1, t_VEC), E = cgetg(M0 + 1, t_VEC);
    long m;
    for (m = 1; m <= M0; m++)
    {
      GEN ks = mycall(VC, m);
      if (!ks) { gel(VE, m) = gen_0; gel(E, m) = gen_0; }
      else
      {
        GEN zm = gaddsg(m, Z); gel(E, m) = ginv(zm);
        gel(VE, m) = gmul(ks, gpow(zm, s, prec));
      }
    }
    C = gen_1;
    for (w = 0; w <= v - 1; w++)
    {
      S = gsub(S, gmul(gmul(C, gel(VZ, w + 1)), vecsum(VE)));
      if (w < v - 1)
      {
        C = gmul(C, gdivgs(gsubgs(s, w), w + 1));
        for (m = 1; m <= M0; m++)
          if (cgcd(m, q) == 1) gmulz(gel(VE, m), gel(E, m), gel(VE, m));
      }
    }
  }
  G = gpow(gdivgs(Pi2n(1, prec), q), s, prec);
  G = gmul(G, gmul(ggamma(gneg(s), prec), gexp(gmul(gneg(gen_I()), gmul(Pi2n(-1, prec), s)), prec)));
  gau = get_gauss(VCALL); if (typ(S) != t_VEC) gau = gel(gau, 1);
  return gdivvec(gmul(G, S), gau);
}

static GEN
poleval_u(GEN P, ulong u)
{
  long i = lg(P) - 1;
  GEN z = gel(P, i);
  for (i--; i >= 2; i--) z = addii(muliu(z, u), gel(P, i));
  return z;
}

static long
len(GEN VC)
{
  GEN tmp;
  long lC;
  if ((lC = islistchars(VC))) return lC - 1;
  tmp = gel(VC, 1);
  return typ(tmp) == t_VEC ? lg(tmp) : 0;
}

GEN
_Q_worker(GEN gn, GEN VS, GEN VE, GEN P, GEN VC)
{
  GEN R, c;
  long n = itou(gn);
  c = mycall(VC, n);
  if (!c)
  { long lv = len(VC); return lv ? zerovec(lv - 1) : gen_0; }
  R = gmul(gmul(gel(VS, n), gel(VE, n + 1)), poleval_u(P, n));
  return gmul(c, R);
}

static GEN
zetafastQ(GEN VC, GEN s, GEN data, long bit)
{
  GEN VS, VE, P, P0, S;
  long v = data[1], N = data[2], M = data[4], w;
  long prec = nbits2prec(bit);
  VS = dirpowers(M, gneg(s), prec);
  VE = gpowers(gexp(sstoQ(-1, N), prec), M);
  P = cgetg(v + 1, t_VEC); gel(P, v) = gen_1;
  for (w = v - 1; w >= 1; w--)
    gel(P, w) = mulsi(w * N, gel(P, w + 1));
  P0 = gel(P, 1); P = gtopolyrev(P, 0);
  S = parsum(gen_1, stoi(M), strtoclosure("_Q_worker", 4, VS, VE, P, VC));
  return gdiv(S, P0);
}

static GEN
myexp(GEN z, long bit)
{
  long E = (long)ceil((bit + 20) * M_LN2), prec = nbits2prec(bit);
  return gcmpgs(real_i(z), -E) > 0 ? gexp(z, prec) : real_0(prec);
}

static GEN
zetafastG(GEN s, GEN data, long bit)
{
  GEN tmp;
  long v = data[1], N = data[2], prec = nbits2prec(bit);
  tmp = gadd(glngamma(gaddsg(v, s), prec), gmul(s, glog(stoi(N), prec)));
  tmp = gsub(tmp, glog(gmul(s, mpfactr(v - 1, prec)), prec));
  return myexp(tmp, bit);
}

static GEN
zetafast_ii(GEN VCALL, GEN s, long par, long abort, long bit)
{
  GEN data, T = imag_i(s), S, VC = get_chivec(VCALL);
  GEN VCCONJALL = myinitconj(VCALL);
  long v, prec, q = get_modulus(VCALL);
  bit += gexpo(stoi(q)); prec = nbits2prec(bit);
  data = zetafastdata(q, gmax(T, stoi(100)), bit);
  v = data[1];
  if (gcmpgs(T, 3*v) < 0)
  {
    if (abort)
      pari_err(e_MISC, "Im(s) too small for zetafast, use EM instead");
    if (DEBUGLEVEL)
      pari_warn(warner, "Im(s) too small for zetafast, using EM instead");
    return lfunEM_i(VCALL, s, bit);
  }
  bit += 32;
  s = bitprecision0(s, bit);
  S = gadd(zetafastQ(VC, s, data, bit), zetafastE1_i(VCCONJALL, gsubgs(s, 1), data, par, bit));
  S = scal(S);
  if (q == 1) S = gsub(S, zetafastG(gsubsg(1, s), data, bit));
  return gprec_w(S, prec);
}

static GEN
zetafast_i(GEN VCALL, GEN s, long abort, long bit)
{ return zetafast_ii(VCALL, s, 1, abort, bit); }

static GEN
zetafastnew_i(GEN VCALL, GEN s, long abort, long bit)
{ return zetafast_ii(VCALL, s, 0, abort, bit); }

/*******************************************************************/
/*          Algorithms based on Riemann--Siegel formulas           */
/*******************************************************************/

/********************************************************************/
/*           zeta(s) from A. de Reyna and Belabas-Cohen             */
/********************************************************************/

/* Solve a * x - x * log(x) = b; b > 0 and a >= 1 + log(b);
* one solution is x = -b / W_{-1}(-b * exp(-a)); */
static GEN
Solvemulneglog(GEN a, GEN b)
{
  GEN x, y;
  long e, i, LD = LOWDEFAULTPREC;
  a = gprec_w(a, LD); b = gprec_w(b, LD);
  x = gdiv(b, a);
  y = gsubgs(gsub(a, glog(b, LD)), 1);
  e = gexpo(y);
  if (gsigne(b) <= 0 || gsigne(y) < 0)
    pari_err(e_MISC, "a < 1 + log(b) in Solvemulneglog");
  for (i = 1; i <= 5 - e; ++i)
    x = gdiv(gsub(b, x), gsub(gsubgs(a, 1), glog(x, LD)));
  return x;
}

static long
FindK(GEN sig, GEN T, long bitprec)
{
  long LD = LOWDEFAULTPREC;
  GEN E, A;
  E = gmul(gaddsg(bitprec, gmul(sstoQ(3, 2), sig)), glog(gen_2, LD));
  A = gsub(glog(T, LD), strtor("1.528", LD));
  return 1 + itos(gceil(gmulsg(2, Solvemulneglog(A, gsub(E, gdivgs(gadd(A, ghalf), 2))))));
}

static GEN
GetC(long K, GEN T, long bitprec)
{
  GEN V, W, W1, W2, VE, E, C, c1, c2;
  long M, j, n, prec;

  /*  M = ((2 * bitprec + 160) * K) / bitprec; */
  M = 3 * K + 5;
  prec = nbits2prec(bitprec + 5 * M);
  c1 = mkcomplex(gen_0, gneg(ginv(gsqrt(gen_2, prec))));
  c2 = gdivgs(gexp(gmulsg(3, PiI2n(-3, prec)), prec), 2);
  V = cgetg(2 * M + 2, t_VEC);
  gel(V, 2*M + 1) = ginv(mpfactr(2*M, prec));
  for (j = 2 * M; j >= 1; j--) gel(V, j) = mulsr(j, gel(V, j + 1));
  W = gpowers(PiI2n(-1, prec), 2 * M);
  E = eulervec(M);
  W1 = cgetg(M + 2, t_VEC);
  for (n = 1; n <= M + 1; n++)
    gel(W1, n) = gmul(gel(V, 2 * n - 1), gel(W, 2 * n - 1));
  W2 = cgetg(M + 2, t_VEC);
  for (n = 1; n <= M + 1; n++)
    gel(W2, n) = gadd(gmul(c1, gel(W1, n)), gmul(c2, gmul(gel(V, n), gel(W, n))));
  VE = cgetg(M + 2, t_VEC);
  for (n = 1; n <= M + 1; n++)
    gel(VE, n) = gmul2n(gmul(gel(E, n), gel(W1, n)), 2 * n - 2);
  /*  writebin("tmpser1", Ser0(VE, -1, NULL, precdl));
      writebin("tmpser2", Ser0(W2, -1, NULL, precdl)); */
  C = gtovec(gmul(Ser0(VE, -1, NULL, precdl), Ser0(W2, -1, NULL, precdl)));
  for (n = 2; n < lg(W); n += 2) gel(W, n) = gneg(gel(W, n));
  return mkvec2(C, W);
}

static GEN
GetD(long K, GEN sig, long prec)
{
  GEN D = cgetg(K + 2, t_VEC), A = cgetg((3 * K) / 2 + 1, t_VEC);
  GEN e = gsub(gmul2n(real_1(prec), 1), gmul2n(sig, 2));
  long d, k;
  gel(A, 1) = gen_2;
  for (d = 2; d < lg(A); d++)
    gel(A, d) = gmulsg(2 - 4 * d, gel(A, d - 1));
  gel(D, 1) = mkvec(gen_1); gel(D, 2) = mkvec2(sstoQ(1, 12), gmul2n(e, -2));
  for (k = 2; k <= K; k++)
  {
    pari_sp av2 = avma;
    long k3 = 3 * k, J = (k3 - 1) >> 1, j, c;
    GEN Ds = cgetg((k3 / 2) + 2, t_VEC), Dk = gel(D, k), tmp;
    GEN Dke = gmul(e, Dk);
    gel(Ds, 1) = gdivgs(gel(Dk, 1), 4 * k3);
    gel(Ds, 2) = gdivgs(gadd(gel(Dk, 2), gel(Dke, 1)), 4 * (k3 - 2));
    for (j = 2; j <= J; j++)
    {
      c = k3 - 2 * j; tmp = gel(Dke, j);
      if (j < J) tmp = gadd(gel(Dk, j + 1), tmp);
      gel(Ds, j + 1) = gsub(gdivgs(tmp, 4 * c), gmulsg(c + 1, gel(Dk, j - 1)));
    }
    if (!odd(k))
    {
      tmp = gen_0;
      for(j = 0; j <= J; j++)
        tmp = gadd(tmp, gmul(gel(A, J - j + 1), gel(Ds, j + 1)));
      gel(Ds, J + 2) = tmp;
    }
    gel(D, k + 1) = gerepilecopy(av2, Ds);
  }
  return D;
}

GEN
_SRS_worker(GEN gk, GEN W, GEN D, GEN F, GEN b)
{
  long j, k = itos(gk);
  GEN tmp = gen_0, Dk = gel(D, k + 1);
  for (j = 0; 2 * j <= 3 * k; j++)
    tmp = gadd(tmp, gmul(gmul(gel(W, j + 1), gel(Dk, j + 1)), gel(F, 3 * k + 1 - 2 * j)));
  return gmul(gel(b, k + 1), tmp);
}

INLINE void gmulsgz(long x, GEN y, GEN z)
{ pari_sp av = avma; gaffect(gmulsg(x,y), z); set_avma(av); }

/* s and 1 - conj(s) */
static GEN
RiemannSiegel(GEN s, long bitprec)
{
  GEN sig = real_i(s), T = imag_i(s), F, D1, D2 = gen_0;
  GEN S1, S2 = gen_0, a, CW, C, W, p, v, b, P, U;
  long K = FindK(sig, T, bitprec), N, prec, lv, n, j, fl;
  double ls = 2*M_LN2/log(gtodouble(T)/(2*M_PI));
  long lim = maxss(3, 1 + (long)ceil(ls*bitprec));

  /*  pari_printf("[K, lim] = [%ld, %ld]\n", K, lim); */
  if (DEBUGLEVEL) pari_printf("K = %ld\n", K);
  bitprec += 32 + (long)ceil(lim*log(lim)); prec = nbits2prec(bitprec);
  T = gprec_w(T, prec);
  a = gsqrt(gdiv(T, Pi2n(1, prec)), prec); N = itos(gfloor(a));
  p = gsubsg(1, gmul2n(gsubgs(a, N), 1));
  /*  K += maxss(0, (long)ceil(log(bitprec)*log(2.*fabs(rtodbl(p)))/(log(2.)*log(2.)))); */
  if (DEBUGLEVEL) gettime();
  CW = GetC(K, T, bitprec); C = gel(CW, 1); W = gel(CW, 2);
  if (DEBUGLEVEL) pari_printf("time CW = %ld\n", gettime());
  v = gpowers(gsqr(p), lg(C) - 2); lv = lg(v);
  for (n = 1; n < lv; n++) gel(v, n) = gmul(gel(v, n), gel(C, n));
  P = gpowers(ginv(p), 3 * K);
  F = cgetg(3 * K + 2, t_VEC);
  for (j = 1; j <= 3 * K + 1; j++)
  {
    if (j != 1)
      for (n = 1; n < lv; n++) gmulsgz(2 * n - j, gel(v, n), gel(v, n));
    gel(F, j) = gmul(vecsum(v), gel(P, j));
  }
  if (DEBUGLEVEL) pari_printf("time F = %ld\n", gettime());
  b = gpowers(ginv(gmul(gsqr(mppi(prec)), a)), K);
  fl = gequal(sig, ghalf) ? 0 : 1;
  D1 = GetD(K, sig, prec); if (fl) D2 = GetD(K, gsubsg(1, sig), prec);
  if (DEBUGLEVEL) pari_printf("time D = %ld\n", gettime());
  S1 = parsum(gen_0, stoi(K), strtoclosure("_SRS_worker", 4, W, D1, F, b));
  if (fl)
    S2 = parsum(gen_0, stoi(K), strtoclosure("_SRS_worker", 4, W, D2, F, b));
  if (DEBUGLEVEL) pari_printf("time S = %ld\n", gettime());
  U = mkcomplex(gen_0, gadd(gmul2n(T, -1), Pi2n(-3, prec)));
  S1 = gmul(S1, gexp(gsub(U, gmul(s, glog(a, prec))), prec));
  if (fl)
    S2 = gmul(S2, gexp(gsub(U, gmul(gsubsg(1, gconj(s)), glog(a, prec))), prec));
  if (!odd(N)) { S1 = gneg(S1); if(fl) S2 = gneg(S2); }
  if (!fl) S2 = S1;
  return gadd(pardirpowerssumfun(NULL, N, gneg(s), 1, prec), mkvec2(S1, S2));
}

static GEN
Getchis(GEN s, long bitprec)
{
  GEN T = imag_i(s), G;
  long newbit = bitprec + gexpo(gmul(T, gsubgs(glog(T, LOWDEFAULTPREC), 1)));
  long prec = nbits2prec(newbit);
  G = gsub(glngamma(gmul2n(gsubsg(1, s), -1), prec), glngamma(gmul2n(s, -1), prec));
  prec = nbits2prec(bitprec + 32);
  return gexp(gadd(G, gmul(gsub(s, ghalf), glog(mppi(prec), prec))), prec);
}

GEN
ZetaRiemannSiegel(GEN s, long abort, long bitprec)
{
  pari_sp ltop = avma;
  GEN X, z1, z2, T = imag_i(s), h = gsub(real_i(s), ghalf), z1z2;
  long flconj = gsigne(T) < 0;
  s = gprec_w(s, nbits2prec(bitprec + 32));
  if (flconj) s = gconj(s);
  X = Getchis(s, bitprec);
  if (gsigne(h) < 0) s = gsubsg(1, gconj(s));
  if (gcmpgs(gabs(T, LOWDEFAULTPREC), 12 * bitprec) < 0)
  {
    if (abort)
      pari_err(e_MISC, "Im(s) too small for RS, use EM instead");
    if (DEBUGLEVEL)
      pari_warn(warner, "Im(s) too small for RS, using EM instead");
    return lfunEM(NULL, s, bitprec);
  }
  z1z2 = RiemannSiegel(s, bitprec);
  z1 = gel(z1z2, 1); z2 = gel(z1z2, 2);
  if (gsigne(h) < 0) { GEN z3 = z1; z1 = z2; z2 = z3; }
  z1 = gadd(z1, gmul(X, gconj(z2)));
  if (flconj) z1 = gconj(z1);
  return gerepileupto(ltop, z1);
}

/********************************************************************/
/*   Second algorithm: Riemann-Siegel for Dirichlet L-functions     */
/*         More heuristic, and fails for very special s             */
/********************************************************************/

static GEN
cot4(GEN x, long k, long m, long prec)
{
  GEN s, c;
  gsincos(x, &s, &c, prec);
  if (m&1L)
  {
    GEN si = gmul2n(ginv(s), 1), ci = gmul2n(ginv(c), 1);
    return ((k - m)&3L) == 0 ? gadd(si, ci) : gsub(si, ci);
  }
  return gmul2n(((k - m)&3L) == 0 ? gdiv(c, s) : ginv(s), 2);
}

static GEN
mygaussRS(GEN VC, long m, long k, GEN vm, long prec)
{
  GEN R = gen_0;
  long m16 = m << 4, n;
  long m8 = m & 7L, k4 = k & 3L;
  if (m8 == 4 && k4 == 0) return gen_0;
  if (m8 == 0 && k4 == 2) return gen_0;
  for (n = 1; n <= m; n++)
  {
    GEN g = mycall(VC, n);
    if (g)
    {
      GEN tmp = gel(vm, smodss(n * (n - k) << 3, m16) + 1);
      R = gadd(R, gmul(g, tmp));
    }
  }
  R = gmul(gel(vm, (k * k) % m16 + 1), R);
  return gexpo(R) < -30 ? gen_0 : R;
}

GEN
_T1_worker(GEN gn, GEN uall, GEN VC, GEN gprec)
{
  GEN tmp;
  long n = itos(gn), prec = itos(gprec);
  GEN g = mycall(VC, n), pii2surm = gel(uall, 1), u1 = gel(uall, 2), u2 = gel(uall, 3);
  if (!g) return gen_0;
  tmp = gexp(gmul(pii2surm, gsub(gadd(u2, sstoQ(n * n, 2)), gmulsg(2 * n, u1))), prec);
  return gmul(g, tmp);
}

GEN
_T2_worker(GEN gj, GEN u, GEN vm, GEN VC, GEN KP)
{
  GEN g, tmp;
  long m = KP[1], kinit = KP[2], j = itos(gj), prec = KP[3];
  long k = kinit + 2*j - 2;
  g = mygaussRS(VC, m, k, vm, prec);
  if (gequal0(g)) return gen_0;
  tmp = gmul(gdivgs(gmulsg(kinit, mppi(prec)), m), gsub(u, sstoQ(k, 4)));
  return gmul(g, cot4(tmp, k, m, prec));
}

static GEN
mypolcoeff(GEN pol, long n)
{
  GEN R;
  long lp, i;
  if (typ(pol) != t_VEC) return polcoeff0(pol, n, -1);
  lp = lg(pol); R = cgetg(lp, t_VEC);
  for (i = 1; i < lp; i++) gel(R, i) = polcoeff0(gel(pol, i), n, -1);
  return R;
}

GEN
_hermite_worker(GEN gr, GEN vsq, GEN scal, GEN pol)
{
  long r = itos(gr);
  GEN tmp1 = gmul(gel(vsq,r),gmul(mypolcoeff(pol,r-1),mpfact(r-1)));
  GEN tmp2 = RgX_unscale(polhermite(r-1,2),scal);
  return gcopy(mkvec2(tmp1, tmp2));
}

GEN
_Ck_worker(GEN gj, GEN vecpk, GEN vsq, GEN veccoher, GEN veca)
{
  pari_sp ltop = avma;
  long k = itos(gj) - 1, j;
  GEN pk = gel(vecpk, k + 1), Ck = gen_0;
  for (j = 0; j <= (3*k) >> 1; j++)
  {
    long jc = 3*k - 2*j;
    GEN djk = gmul(polcoeff0(pk, jc, -1), gmul2n(gel(vsq, jc+1), -jc));
    GEN coher = gel(veccoher, jc+1);
    Ck = gadd(Ck, gmul(djk, gel(coher, 1)));
    pk = gsub(pk, gmul(djk, gel(coher, 2)));
  }
  return gerepileupto(ltop, gmul(Ck, gel(veca, k + 1)));
}

static GEN
finbou(GEN vecpk, GEN vsq, GEN veccoher, GEN veca, GEN F2, long lim, long *ptemin, long bitprec)
{
  GEN vck;
  long ef2 = bitprec + gexpo(F2), ebound = ef2 / 30, emin, k;
  vck = parvector(lim, strtoclosure("_Ck_worker", 4, vecpk, vsq, veccoher, veca));
  emin = -bitprec;
  for (k = lim - 2; k <= lim; k++)
    emin = maxss(emin, gexpo(gel(vck, k)) + ef2);
  if (DEBUGLEVEL) pari_printf("[emin, ebound] = [%ld, %ld]\n", emin, ebound);
  if (emin > ebound)
  {
    if (ptemin) *ptemin = emin;
    return NULL;
  }
  else
  {
    if (ptemin) *ptemin = 0;
    return gmul(F2, vecsum(vecslice(vck, 1, lim - 3)));
  }
}

static GEN
RiemannSiegelgen_i(GEN VCALL, GEN s, long bitprec)
{
  GEN sig = real_i(s), t, a, u, m2pi, S1, T1, T2, F2, F3, pol;
  GEN G, vecpk, scalz, veccoher, vsq, vm, zx;
  GEN mtsur2pi, tmp, tmp0, q, veca, VC = get_chivec(VCALL), C = get_char(VCALL);
  GEN sN = gen_0, sigN = gen_0, S1N = gen_0, F2N = gen_0;
  GEN GN = gen_0, vecpkN = gen_0, pii2surm, u1, u2, maxt = get_maxt(VCALL);
  long NEWB = bitprec, m = get_modulus(VCALL), N, lim, kinit, j, extmp, BDEN, ct;
  long prec, precinit = nbits2prec(bitprec + 32), fl = gcmp(sig, ghalf);
  long emin, eminnew, eminnew2;
  double isq = gtodouble(imag_i(s))/(2*M_PI*m), ls = 2*M_LN2/log(isq);
  double dlim = 1 + ceil(ls*NEWB);
  lim = maxss(3, (long)ceil(dlim));
  if (m > 10)
  {
    long sq = itou(sqrtint(stoi(m)));
    lim += (sq * lim) / maxss(bitprec - sq, sq / 2) + 1;
  }
  lim += 3;
  NEWB += 32 + (long)ceil(3.*lim*log(lim)); prec = nbits2prec(NEWB);
  emin = bitprec; ct = 0;
  while(ct < 8)
  {
    tmp = gmulsg(2*m, gsub(gsqrt(gdiv(imag_i(s), gmulsg(2*m, mppi(prec))), prec), sstoQ(1, 4)));
    tmp = gsub(tmp, ground(tmp)); extmp = gexpo(tmp);
    BDEN = bitprec + extmp;
    if (12 * BDEN < bitprec)
      pari_err(e_MISC, "Riemann--Siegel too close to a singular value");
    NEWB -= lim * extmp; NEWB = (NEWB * bitprec) / BDEN;
    prec = nbits2prec(NEWB);
    if (gprecision(VC)) VC = get_chivec(mycharinit(C, maxt, 2, prec));
    s = bitprecision0(s, NEWB); sig = real_i(s); t = imag_i(s);
    if (fl) { sigN = gsubsg(1, sig); sN = mkcomplex(sigN, t); }
    m2pi = mulsr(m, Pi2n(1, prec));
    a = gsqrt(gdiv(t, m2pi), prec); N = m * itos(ground(a));
    u = gmulsg(m, gadd(gadd(a, pol_x(0)), zeroser(0, 3*lim + 1)));
    mtsur2pi = gdiv(gmulsg(m, t), Pi2n(1, prec));
    F2 = gexp(gmul2n(gsub(mkcomplex(gen_0, t), gmul(s, glog(mtsur2pi, prec))), -1), prec);
    if (fl) F2N = gexp(gmul2n(gsub(mkcomplex(gen_0, t), gmul(sN, glog(mtsur2pi, prec))), -1), prec);
    F3 = gexp(gneg(gmul(PiI2n(2, prec), u)), prec);
    F3 = ginv(m&1L? gaddsg(1, F3):gsubsg(1, F3));
    if (N&1L) F3 = gneg(F3);
    pii2surm = gdivgs(PiI2(prec), m); u1 = gsubgs(u, N); u2 = gsqr(u1);
    T1 = gmul(F3, vecsum(parvector(m, strtoclosure("_T1_worker", 3, mkvec3(pii2surm, u1, u2), VC, stoi(prec)))));
    kinit = m&1L ? 1 : 2;
    vm = grootsof1(16*m, prec);
    T2 = gmul(gdivgs(gen_I(), 8*m), vecsum(parvector(m, strtoclosure("_T2_worker", 4, u, vm, VC, mkvecsmall3(m, kinit, prec)))));
    pol = gadd(T1, T2);
    zx = gneg(gmul(pol_x(0), pol_x(2))); tmp0 = zeroser(0, lim + 3);
    q = gsqr(zx);
    for (j = 3; j <= lim + 2; j++)
    { q = gmul(q, zx); tmp0 = gadd(tmp0, gdivgs(q, j)); }
    tmp = gmul(gadd(sig, gdiv(gmul(m2pi, gen_I()), gsqr(pol_x(0)))), tmp0);
    tmp = gadd(tmp, gmul(sig, gadd(zx, gmul2n(gsqr(zx), -1))));
    G = gexp(tmp, prec); vecpk = gtovec(G);
    if (fl)
    {
      tmp = gmul(gadd(sigN, gdiv(gmul(m2pi, gen_I()), gsqr(pol_x(0)))), tmp0);
      tmp = gadd(tmp, gmul(sigN, gadd(zx, gmul2n(gsqr(zx), -1))));
      GN = gexp(tmp, prec); vecpkN = gtovec(GN);
    }
    scalz = gmul(mkcomplex(gen_1, gen_m1), gsqrt(gmul2n(m2pi, -1), prec));
    vsq = gpowers(ginv(scalz), 3*lim);
    veccoher = parvector(3*lim + 1, strtoclosure("_hermite_worker", 3, vsq, scalz, pol));
    veca = gpowers(ginv(a), lim - 1);
    S1 = finbou(vecpk, vsq, veccoher, veca, F2, lim, &eminnew, bitprec);
    S1N = S1;
    if (S1 && fl)
      S1N = finbou(vecpkN, vsq, veccoher, veca, F2N, lim, &eminnew2, bitprec);
    if (S1 && S1N) break;
    else
    {
      if (eminnew < emin)
      {
        emin = eminnew; NEWB += (NEWB >> 1); ct++;
        if(DEBUGLEVEL) pari_warn(warner, "increasing NEWB, NEWB = %ld", NEWB);
      }
      else
      {
        lim += 5;
        if(DEBUGLEVEL) pari_warn(warner, "increasing lim, lim = %ld", lim);
        NEWB = bitprec + 32 + (long)ceil(6.*lim*log(lim));
        prec = nbits2prec(NEWB); emin = bitprec; ct++;
      }
    }
  }
  if (ct >= 8)
  {
    if(DEBUGLEVEL)
      pari_warn(warner, "unable to apply Riemann-Siegel in lfunRS");
    return NULL;
  }
  S1 = scal(S1); S1N = scal(S1N);
  return gadd(mkvec2(S1, S1N), scalboth(pardirpowerssumfun(C, N, gneg(s), 1, precinit)));
}

static GEN
Getchism(GEN s, long m, long e, long bitprec)
{
  double T = gtodouble(imag_i(s));
  long prec = nbits2prec(bitprec + (long)(log(T * (log(T) - 1)) / LOG2));
  GEN S;
  S = gsub(glngamma(gmul2n(gsubsg(1 + e, s), -1), prec), glngamma(gmul2n(gaddsg(e, s), -1), prec));
  S = gadd(S, gmul(gsub(s, ghalf), glog(gdivgs(mppi(prec), m), prec)));
  return gprec_w(gexp(S, prec), nbits2prec(bitprec));
}

static GEN
Getchismvec(GEN s, long m, GEN e, long bitprec)
{
  GEN G, c0 = gen_0, c1 = gen_0;;
  long le, i;
  if (typ(e) != t_VEC) return Getchism(s, m, itos(e), bitprec);
  le = lg(e); G = cgetg(le, t_VEC);
  for (i = 1; i < le; i++)
  {
    if (gequal0(gel(e, i)))
    {
      if (c0 == gen_0) c0 = Getchism(s, m, 0, bitprec);
      gel(G, i) = c0;
    }
    else
    {
      if (c1 == gen_0) c1 = Getchism(s, m, 1, bitprec);
      gel(G, i) = c1;
    }
  }
  return G;
}

static GEN
lfunRS_i(GEN VCALL, GEN s, long abort, long bitprec)
{
  long m, prec = nbits2prec(bitprec), conj, swi = 0;
  GEN chis, sig, T, R, z1, z2, e, ro, C = get_char(VCALL);

  if (!C||gequal0(C))
    return gprec_w(ZetaRiemannSiegel(s, abort, bitprec), prec);
  ro = get_rootno(VCALL); m = get_modulus(VCALL); e = get_signat(VCALL);
  sig = real_i(s); T = imag_i(s); conj = gsigne(T) < 0;
  if (gcmpgs(gabs(T, prec), 12 * itos(sqrtint(stoi(m))) * bitprec) < 0)
  {
    if (abort) return NULL;
    if (DEBUGLEVEL)
      pari_warn(warner, "Im(s) too small in lfunRS, using EM instead");
    return lfunEM(C, s, bitprec);
  }
  if (conj) { s = gconj(s); T = gneg(T); }
  chis = gmulvec(ro, Getchismvec(s, m, e, bitprec));
  chis = scal(chis);
  if (gcmp(sig, ghalf) < 0)
  { s = gsubsg(1, gconj(s)); swi = 1; }
  R = RiemannSiegelgen_i(VCALL, s, bitprec);
  if (!R) return NULL;
  if (swi) { z1 = gel(R, 2); z2 = gel(R, 1); }
  else { z1 = gel(R, 1); z2 = gel(R, 2); }
  return gadd(z1, gmulvec(chis, gconj(z2)));
}

/********************************************************************/
/*                          Driver Program                          */
/********************************************************************/

static int
algotrans(const char *g)
{
  const char *s = "unsupported algorithm (%s): use one of\n\
  \"EM\", \"ZF\", \"RS\", \"LF\", or \"RSST\"";
  if(!strcmp(g, "EM")) return 0;
  if(!strcmp(g, "ZF")) return 1;
  if(!strcmp(g, "RS")) return 2;
  if(!strcmp(g, "ZFN")) return 3;
  if(!strcmp(g, "LF") || !strcmp(g, "LFAB")) return 4;
  if(!strcmp(g, "RSST") || !strcmp(g, "")) return 5;
  if(!strcmp(g, "ZFAB")) return -1;
  if(!strcmp(g, "RSAB")) return -2;
  if(!strcmp(g, "ZFNAB")) return -3;
  pari_err(e_MISC, s, g);
  return 6;/*LCOV_EXCL_LINE*/
}

static int
algonum(GEN algo)
{
  int num = 5;
  if(algo)
  {
    switch(typ(algo))
    {
      case t_STR: num = algotrans(GSTR(algo)); break;
      case t_INT: num = itos(algo); break;
      default: num = algotrans("NONE");
    }
  }
  return num;
}

/* algo = 0: Euler--MacLaurin;
   algo = 1: Zetafast;
   algo = 2: Riemann--Siegel;
   algo = 3: Zetafastnew;
   algo = 4: lfun.
   algo = 5: Riemann--Siegel using DE (Sandeep Tyagi)
   -algo: same but abort if algo fails.
 */

static int
isnegint(GEN s, GEN *ptN, long bitprec)
{
  GEN rs = real_i(s), is = imag_i(s), N;
  long bl = -(9 * bitprec) / 10, e;
  if (gexpo(is) > bl) return 0;
  /*  *ptN = grndtoi(rs, &e); for now bug when rs a t_FRAC */
  N = ground(rs); *ptN = N; e = gexpo(gsub(N, rs));
  return e < bl;
}

static GEN
lfun1(GEN CHI, GEN s, long lam, long bitprec)
{
  long lC;
  if (!CHI||gequal0(CHI)) CHI = gen_1;
  if ((lC = islistchars(CHI)))
  {
    GEN R = cgetg(lC - 1, t_VEC);
    long i;
    for (i = 1; i < lC - 1; i++)
      gel(R, i) = lfun1(gel(CHI, i + 1), s, lam, bitprec);
    return R;
  }
  if (lam == 0) return lfun0(CHI, s, 0, bitprec);
  if (lam == 1) return lfunlambda0(CHI, s, 0, bitprec);
  return lfunhardy(CHI, s, bitprec);
}

static GEN RZchi(GEN VCALL, GEN s, long bitprec);

static GEN
lfunlarge_char_i(GEN VCALL, GEN s, GEN algo, long bitprec)
{
  int num = algonum(algo);
  long sgn = num < 0 ? 1 : 0;
  num = labs(num);
  switch(num)
  {
    case 0: return lfunEM_i(VCALL, s, bitprec);
    case 1: return zetafast_i(VCALL, s, sgn, bitprec);
    case 2: return lfunRS_i(VCALL, s, sgn, bitprec);
    case 3: return zetafastnew_i(VCALL, s, sgn, bitprec);
    case 4: return lfun1(get_char(VCALL), s, 0, bitprec);
    case 5: return RZchi(VCALL, s, bitprec);
    default: num = algotrans("NONE");
      return NULL;/*LCOV_EXCL_LINE*/
  }
  return NULL;/*LCOV_EXCL_LINE*/
}

static GEN
applyfuneq(GEN gau, GEN s, GEN z, long odd, long q, long bitprec)
{
  long prec;
  GEN t, S, N;
  if (!gequal0(s)) bitprec += maxss(gexpo(s), 0);
  prec = nbits2prec(bitprec);
  S = gmul(Pi2n(-1, prec), gsubgs(s, odd));
  if (odd) gau = mulcxI(gneg(gau));
  if (!isnegint(s, &N, bitprec))
    t = ginv(gmul2n(gmul(gcos(S, prec), ggamma(s, prec)), 1));
  else
  {
    if(mpodd(N) == odd) return gen_0;
    t = gdiv(ggamma(gsubsg(1, s), prec), mppi(prec));
    if (mod4(gaddgs(N, odd - 1)) == 2) t = gneg(t);
  }
  t = gmul(gpow(gdivgs(Pi2n(1, prec), q), s, prec), t);
  return gmul(gmul(gau, t), z);
}

/* VCALL already initialized by lfuncharinit */
static GEN
lfunlarge_char(GEN VCALL, GEN s, GEN algo, long bitprec)
{
  pari_sp av = avma;
  GEN sig, tau, z, CHI = get_char(VCALL);
  long funeq = 0, ts = typ(s);
  long stau, flconj = 0, q, num = algonum(algo);
  if (!is_real_t(ts) && ts != t_COMPLEX)
    pari_err(e_MISC, "Incorrect type in lfunlarge");
  sig = real_i(s); tau = imag_i(s);
  if ((gexpo(tau) < 1 && num) || num == 4)
  {
    if (num < 0)
      pari_err(e_MISC, "Im(s) too small for lfunlarge, use lfun instead");
    if (DEBUGLEVEL && num != 4)
      pari_warn(warner, "Im(s) too small for lfunlarge, using lfun instead");
    return lfun1(CHI, s, 0, bitprec);
  }
  stau = gsigne(tau); if (stau < 0) tau = gneg(tau);
  if (gcmp(sig, ghalf) < 0) { funeq = 1; sig = gsubsg(1, sig); }
  if (stau < 0) VCALL = myinitconj(VCALL);
  if ((stau > 0 && funeq) || (stau < 0 && !funeq)) flconj = 1;
  q = get_modulus(VCALL); bitprec += gexpo(stoi(q));
  if (q == 1)
  {
    if (gequal0(s)) return gneg(ghalf);
    if (gequal1(s)) return lfun1(CHI, s, 0, bitprec);
  }
  z = lfunlarge_char_i(VCALL, mkcomplex(sig, tau), algo, bitprec);
  if (!z)
  {
    if (num < 0)
      pari_err(e_MISC, "Riemann--Siegel fails, probably Im(s) too small");
    if (DEBUGLEVEL)
      pari_warn(warner, "algorithm fails, trying EM instead");
    z = lfunlarge_char_i(VCALL, mkcomplex(sig, tau), strtoGENstr("EM"), bitprec);
  }
  if (flconj) z = gconj(z);
  if (funeq)
  {
    GEN odd = get_signat(VCALL), gau = get_gauss(VCALL), Vz;
    if (typ(gau) == t_VEC)
    {
      long lC = lg(gau), j;
      if (typ(z) != t_VEC) z = mkvec(z);
      Vz = cgetg(lC, t_VEC);
      for (j = 1; j < lC; j++)
        gel(Vz, j) = applyfuneq(gel(gau, j), s, gel(z, j), itos(gel(odd, j)), q, bitprec);
      z = Vz;
    }
    else z = applyfuneq(gau, s, z, itos(odd), q, bitprec);
  }
  z = scal(z);
  return gerepilecopy(av, z);
}

static GEN
lfunEM(GEN C, GEN s, long bitprec)
{ return lfunlarge_char(C, s, gen_0, bitprec); }

static GEN
lfungetchars(GEN pol)
{
  GEN LC0, LC, LCALL, LS;
  GEN bnfy, condall, bnr, sentinel = mkoo();
  long i, lc, ls;
  if (gequal0(pol) || poldegree(pol, -1) == 1) return mkvec(mkvec(gen_0));
  bnfy = Buchall(pol_x(1), 0, LOWDEFAULTPREC);
  if (!rnfisabelian(bnfy, pol))
    pari_err_IMPL("lfunlarge for non-abelian number fields");
  condall = rnfconductor(bnfy, pol); bnr = gel(condall, 2);
  LC0 = bnrchar(bnr, gel(condall, 3), NULL); lc = lg(LC0);
  LC = cgetg(lc, t_VEC);
  for (i = 1; i < lc; i++)
  {
    GEN chi = gel(LC0, i), cond = bnrconductor(bnr, chi, 0);
    gel(LC, i) = gcoeff(gel(cond, 1), 1, 1);
  }
  LS = gtoset(LC); ls = lg(LS); LCALL = cgetg(ls, t_VEC);
  for (i = 1; i < ls; i++)
  {
    GEN gm = gel(LS, i), Vi = cgetg(lc + 1, t_VEC);
    long ct = 2, j;
    gel(Vi, 1) = sentinel;
    for (j = 1; j < lc; j++)
      if (gequal(gel(LC, j), gm))
      { gel(Vi, ct++) = gequal1(gm) ? gen_0 : mkvec2(bnr, gel(LC0, j)); }
    setlg(Vi, ct); gel(LCALL, i) = Vi;
  }
  return LCALL;
}

/* char or listchar: 0, pol: 1, charinit: 10, else -1 */
static int
lfungettype(GEN CHI)
{
  long t;
  if (!CHI || gequal0(CHI)) CHI = gen_1;
  if (ischarinit(CHI)) return 10;
  if (islistchars(CHI)) CHI = gel(CHI, 2);
  t = ldata_get_type(lfuncreate(CHI));
  if (t == t_LFUN_ZETA || t == t_LFUN_KRONECKER || t == t_LFUN_CHIZ || t == t_LFUN_CHIGEN) return 0;
  return typ(CHI) == t_POL ? 1 : -1;
}

static GEN
lfungetgap(GEN CHI, long *ptd, long prec)
{
  GEN CHI2 = CHI && !gequal0(CHI) ? CHI : gen_1;
  GEN L = lfuncreate(CHI2), N = ldata_get_conductor(L), C;
  long d = ldata_get_degree(L);
  *ptd = d;
  C = gmax(gen_1, gdiv(N, gpowgs(Pi2n(-1, prec), d)));
  C = gaddsg(d, gmul2n(glog(C, prec), 1));
  return C;
}

/********************************************************************/
/*           NEW RS IMPLEMENTATIONS FROM SANDEEP TYAGI              */
/********************************************************************/

static GEN m_n0(GEN sel) { return gel(sel, 1); }
static GEN m_r0(GEN sel) { return gel(sel, 2); }
static GEN m_al(GEN sel) { return gel(sel, 3); }
static GEN m_aleps(GEN sel) { return gel(sel, 4); }
static GEN m_h(GEN sel) { return gel(sel, 5); }
static GEN m_lin(GEN sel) { return gel(sel, 6); }
static GEN m_np(GEN sel) { return gel(sel, 7); }
static GEN m_pz(GEN sel) { return gel(sel, 8); }

static GEN
build_n0_r0(GEN s, long md, long prec)
{
  GEN r0 = gsqrt(gdiv(gmulgs(s, md), PiI2(prec)), prec);
  return mkvec2(gfloor(gsub(greal(r0), gimag(r0))), r0);
}

static GEN
double_exp_residue_pos_h0(GEN sel, long k, long prec)
{
  GEN r0 = m_r0(sel), aleps = m_aleps(sel), h = m_h(sel), t;
  long n0 = itos(m_n0(sel));
  t = gdiv(gsubsg(n0 + k, r0), aleps);
  return gdiv(gasinh(t, prec), h);
}

static GEN
phi_hat(GEN x, long prec)
{
  GEN y;
  if (signe(gimag(x)) > 0)
    y = ginv(gsubsg(1, gexp(gneg(gmul(PiI2(prec), x)), prec)));
  else
    y = ginv(gsubgs(gexp(gmul(PiI2(prec), x), prec), 1));
  return y;
}

static GEN
phi_hat_h0(GEN sel, long m, long prec)
{ return phi_hat(double_exp_residue_pos_h0(sel, m, prec), prec); }

static GEN
wd(GEN VCALL, GEN x, GEN PZ, long prec)
{
  GEN VC = get_chivec(VCALL), ve0 = get_signat(VCALL), y = NULL;
  long md = get_modulus(VCALL), k, lve = lg(ve0), i;
  GEN pmd = gdivgs(mppi(prec), md), ve = cgetg(lve, t_VEC);
  for (i = 1; i < lve; i++)
    gel(ve, i) = gequal0(gel(ve0, i)) ? gen_1 : gen_m1;
  for (k = 1; k <= (md - 1) / 2; ++k)
  {
    GEN xc = mycall(VC, k);
    if (xc && !gequal0(xc))
    {
      GEN p1 = gmul(xc, gel(PZ, (k * k) % (2 * md) + 1));
      GEN p2 = gmul(pmd, gsubgs(x, k)), p3 = gmul(pmd, gaddgs(x, k)), vp;
      p2 = odd(md) ? ginv(gsin(p2, prec)) : gcotan(p2, prec);
      vp = const_vec(lve - 1, p2);
      if (typ(p1) != t_VEC) p1 = mkvec(p1);
      p1 = odd(md) ? gmulvec(p1, gadd(vp, gmul(ve, ginv(gsin(p3, prec))))) : gmulvec(p1, gadd(vp, gmul(ve, gcotan(p3, prec))));
      y = y ? gadd(y, p1) : p1;
    }
  }
  if (lve == 2) y = gel(y, 1);
  return gdiv(y, gmulsg(2*md, gen_I()));
}

static GEN
series_h0(long n0, GEN s, GEN VCALL, long fl, long prec)
{
  GEN R, C = get_char(VCALL);
  if (get_modulus(VCALL) == 1) C = NULL;
  R = pardirpowerssumfun(C, n0, gneg(s), fl, prec);
  return fl ? R : gel(R, 1);
}

static GEN
series_residues_h0(GEN sel, GEN s, GEN VCALL, long prec)
{
  long n0 = itos(m_n0(sel)), num_of_poles = itos(m_np(sel)), k;
  GEN val = gen_0, VC = get_chivec(VCALL);
  for (k = -num_of_poles + 1; k <= num_of_poles + 1; ++k)
  {
    if (n0 + k > 0)
    {
      GEN nk = mycall(VC, n0 + k);
      if (nk)
        val = gadd(val, gmul(gmul(phi_hat_h0(sel, k, prec), nk), gpow(stoi(n0 + k), gneg(s), prec)));
    }
  }
  return val;
}

static GEN
integrand_h0(GEN sel, GEN s, GEN VCALL, GEN x, long prec)
{
  long md = get_modulus(VCALL);
  GEN r0 = m_r0(sel), aleps = m_aleps(sel), zn, p1, ix = ginv(x);
  zn = gadd(r0, gdivgs(gmul(aleps, gsub(x, ix)), 2));
  p1 = gexp(gdivgs(gmul(PiI2n(0, prec), gsqr(zn)), md), prec);
  p1 = gmul(p1, gmul(gpow(zn, gneg(s), prec), gmul(aleps, gadd(x, ix))));
  if (md == 1)
    p1 = gdiv(gmul(p1, gen_I()), gmul2n(gsin(gmul(mppi(prec), zn), prec), 2));
  else
    p1 = gdivgs(gmul(p1, wd(VCALL, zn, m_pz(sel), prec)), -2);
  return p1;
}

GEN
_int_h0_worker(GEN j, GEN sel, GEN s, GEN VCALL, GEN lin_grid, GEN gprec)
{
  return integrand_h0(sel, s, VCALL, gel(lin_grid, itos(j)), itos(gprec));
}

static GEN
integral_h0(GEN sel, GEN s, GEN VCALL, long prec)
{
  GEN lin_grid = m_lin(sel);
  return gmul(m_h(sel), parsum(gen_1, stoi(lg(lin_grid) - 1), strtoclosure("_int_h0_worker", 5, sel, s, VCALL, lin_grid, stoi(prec))));
}

static GEN
mylog(GEN x, long prec)
{
  return gequal0(x) ? gneg(powis(stoi(10), 20))
                    : gdiv(glog(x, prec), glog(gen_2, prec));
}

static GEN
solver(GEN fun, GEN a, GEN b)
{
  GEN c, fa, fb, fc;
  long eps0 = -59, N = 1, LD = DEFAULTPREC;
  if (gcmp(a, b) > 0) {c = a; a = b; b = c; }
  fa = closure_callgen1(fun, gexp(a, LD));
  fb = closure_callgen1(fun, gexp(b, LD));
  if (gsigne(fa) * gsigne(fb) > 0) pari_err(e_MISC, "same sign in solver");
  while (N <= 500)
  {
    c = gdivgs(gadd(a, b), 2); fc = closure_callgen1(fun, gexp(c, LD));
    if (gexpo(fc) <= eps0 || gexpo(gsub(b, a)) <= eps0) return c;
    ++N;
    if (gsigne(fc) == gsigne(fa)) { a = c; fa = fc; }
    else { b = c; fb = fc; }
  }
  pari_err(e_MISC, "solver fails");
  return gen_0;
}

static GEN
findq(GEN fun, GEN lq, long B)
{
  GEN q_est, q_low, q_hi, q_right, q_left, e_low, e_hi, low_val, high_val;
  long prec = DEFAULTPREC;
  q_est = gasinh(lq, prec);
  q_low = gdivgs(gmulsg(4, q_est), 5); q_hi = gdivgs(gmulsg(3, q_est), 2);
  e_low = gexp(q_low, prec); e_hi = gexp(q_hi, prec);
  low_val = closure_callgen1(fun, e_low); high_val = closure_callgen1(fun, e_hi);
  if (gsigne(low_val) * gsigne(high_val) < 0)
    q_right = solver(fun, q_low, q_hi);
  else
    q_right = q_est;
  low_val = closure_callgen1(fun, ginv(e_low)); high_val = closure_callgen1(fun, ginv(e_hi));
  if (gsigne(low_val) * gsigne(high_val) < 0)
    q_left = gneg(solver(fun, gneg(q_low), gneg(q_hi)));
  else
    q_left = q_est;
  return bitprecision0(gmax(q_right, q_left), B);
}

GEN
_fun_q_worker(GEN x, GEN sel, GEN s, GEN VCALL, GEN gB)
{
  long LD = DEFAULTPREC;
  GEN tmp = integrand_h0(sel, s, VCALL, x, LD);
  if (typ(tmp) == t_VEC) tmp = vecsum(tmp);
  return gadd(mylog(gabs(tmp, LD), LD), gB);
}

static GEN
set_q_value(GEN sel, GEN s, GEN VCALL, long prec)
{
  GEN al = m_al(sel), lq, fun0;
  long md = get_modulus(VCALL), B = prec2nbits(prec), LD = DEFAULTPREC;
  lq = gdiv(gsqrt(gdiv(gmulsg(B * md, glog(gen_2, LD)), Pi2n(1, LD)), LD), al);
  fun0 = strtoclosure("_fun_q_worker", 4, sel, s, VCALL, stoi(B));
  return findq(fun0, lq, B);
}

static GEN
setlin_grid_exp(GEN q, long m, long prec)
{
  GEN step, vex, w;
  long i;
  step = gdivgs(gmulsg(2, q), m - 1);
  vex = gpowers(gexp(step, prec), (m - 1)/2);
  w = cgetg(m+1, t_VEC); gel(w, (m + 1)/2) = gen_1;
  for (i = (m + 3)/2; i <= m; ++i)
  {
    GEN t1 = gel(vex, i - ((m - 1)/2));
    gel(w, i) = t1; gel(w, (m + 1) - i) = ginv(t1);
  }
  return w;
}

static GEN
set_m_and_h_values(GEN q, long prec)
{
  GEN h, m;
  long B = prec2nbits(prec);
  h = gdiv(sqrr(mppi(prec)), gmulsg(4 * B, glog(gen_2, prec)));
  m = stoi((2*gtos(gfloor(gdiv(q, h)))) + 1);
  return mkvec2(m, gdiv(gmulsg(2, q), gsubgs(m, 1)));
}

static GEN
RZinit(GEN s, GEN VCALL, GEN al, GEN num_of_poles, long prec)
{
  GEN aleps, n0, r0, q, m, h, lin_grid, p1, p2, p3, PZ;
  long md = get_modulus(VCALL);
  if (!num_of_poles) num_of_poles = gen_1;
  p1 = build_n0_r0(s, md, prec);
  n0 = gel(p1, 1); r0 = gel(p1, 2);
  if (!al || gequal0(al))
  { al = gcmpgs(gabs(gimag(s), prec), 100) < 0 ? ginv(stoi(4)) : gen_1; }
  aleps = gmul(al, gexp(PiI2n(-2, prec), prec));
  PZ = gpowers(gexp(gdivgs(PiI2n(0, prec), -md), prec), 2*md);
  p2 = mkvecn(8, n0, r0, al, aleps, gen_0, gen_0, gen_0, PZ);
  q = set_q_value(p2, s, VCALL, prec);
  p3 = set_m_and_h_values(q, prec);
  m = gel(p3, 1); h = gel(p3, 2);
  lin_grid = setlin_grid_exp(q, itos(m), prec);
  return mkvecn(8, n0, r0, al, aleps, h, lin_grid, num_of_poles, PZ);
}

/* fl = 0: compute only for s; fl = 1 compute for s and 1-conj(s)
   and put second result in *ptaux; fl = -1 take *ptaux as serh0. */
static GEN
total_value(GEN sel, GEN s, GEN VCALL, GEN *ptaux, long fl, long prec)
{
  GEN series_and_residues_h0, val_our, serh0, serh0aux;
  if (fl == -1) serh0 = *ptaux;
  else
  {
    serh0aux = series_h0(itos(m_n0(sel)), s, VCALL, fl, prec);
    if (fl == 0) serh0 = serh0aux;
    else { serh0 = gel(serh0aux, 1); *ptaux = gel(serh0aux, 2); }
  }
  series_and_residues_h0 = gsub(serh0, series_residues_h0(sel, s, VCALL, prec));
  val_our = gadd(integral_h0(sel, s, VCALL, prec), series_and_residues_h0);
  return val_our;
}

static GEN
xpquo_one(GEN s, GEN cs, GEN ga, GEN e, long md, long prec)
{
  GEN a, rho;
  e = gequal0(e) ? gen_1 : gen_m1;
  a = gdivgs(gsubsg(1, e), 2);
  rho = gmul(gdiv(gpow(gen_I(), gdivgs(gneg(a), 2), prec), gsqrt(ga, prec)), gpow(stoi(md), ginv(stoi(4)), prec));
  return gmul(gdiv(gconj(gmul(rho, gpow(divsr(md, mppi(prec)), gdivgs(cs, 2), prec))), gmul(rho, gpow(divsr(md, mppi(prec)), gdivgs(s, 2), prec))), gexp(gsub(gconj(glngamma(gdivgs(gadd(cs, a), 2), prec)), glngamma(gdivgs(gadd(s, a), 2), prec)), prec));
}

static GEN
xpquo(GEN s, GEN VCALL, long prec)
{
  long md = get_modulus(VCALL), n, lve, i;
  GEN cd = NULL, z, pz, cs, VC = get_chivec(VCALL), ve, R;
  if (!gequal0(s)) prec = nbits2prec(prec2nbits(prec) + maxss(gexpo(s), 0));
  z = gexp(gdivgs(PiI2(prec), -md), prec);
  if (md == 1)
    return gmul(gpow(mppi(prec), gsub(s, ghalf), prec), gexp(gsub(glngamma(gdivgs(gsubsg(1, s), 2), prec), glngamma(gdivgs(s, 2), prec)), prec));
  pz = gpowers(z, md - 1);
  for (n = 1; n < md; n++)
  {
    GEN xn = mycall(VC, n);
    if (xn)
    {
      GEN tmp = gmul(xn, gel(pz, n + 1));
      cd = cd ? gadd(cd, tmp) : tmp;
    }
  }
  cs = gsubsg(1, gconj(s));
  if (typ(cd) != t_VEC) cd = mkvec(cd);
  ve = get_signat(VCALL); lve = lg(ve); R = cgetg(lve, t_VEC);
  for (i = 1; i < lve; i++)
    gel(R, i) = xpquo_one(s, cs, gel(cd, i), gel(ve, i), md, prec);
  if (lve == 2) R = gel(R, 1);
  return R;
}

static GEN
dirichlet_ours(GEN sel, GEN s, GEN VCALL, long prec)
{
  GEN cs, sum1, sum2, aux, pre_fac = xpquo(s, VCALL, prec);
  if (gequal(greal(s), ghalf))
  { sum1 = total_value(sel, s, VCALL, NULL, 0, prec); sum2 = sum1; }
  else
  {
    sum1 = total_value(sel, s, VCALL, &aux, 1, prec);
    cs = gsubsg(1, gconj(s));
    sum2 = total_value(sel, cs, VCALL, &aux, -1, prec);
  }
  return gadd(sum1, gmulvec(pre_fac, gconj(sum2)));
}

static GEN
RZchi(GEN VCALL, GEN s, long bitprec)
{
  GEN val, sel, al = gen_0, num_of_poles = gen_1;
  long prec, NB;
  if (gsigne(gimag(s)) > 0)
  {
    if (gexpo(gsub(s, ground(greal(s)))) < -bitprec)
    { NB = 2*bitprec + 32; s = gadd(bitprecision0(s, NB), gpowgs(gen_2, -bitprec-1)); }
    else { NB = bitprec + 64; s = bitprecision0(s, NB); }
    prec = nbits2prec(NB);
    sel = RZinit(s, VCALL, al, num_of_poles, prec);
    val = bitprecision0(dirichlet_ours(sel, s, VCALL, prec), bitprec);
  }
  else
    val = gconj(RZchi(myinitconj(VCALL), gconj(s), bitprec));
  return val;
}

/********************************************************************/
/*           LERCH RS IMPLEMENTATION FROM SANDEEP TYAGI             */
/********************************************************************/

static GEN
build_n_r(GEN s, GEN a, GEN lam, long prec)
{
  GEN c = gmul2n(gadd(a, lam), -1), w0, w1, w2, n0, n1, n2;
  GEN c2 = gsub(gsqr(c), gdiv(s, PiI2(prec))), pinv = ginv(PiI2(prec));
  w0 = gadd(c, gsqrt(c2, prec));
  w1 = gsqrt(gadd(c2, pinv), prec); w2 = gsub(w1, c); w1 = gneg(gadd(w1, c));
  n0 = gfloor(gsub(gadd(greal(w0), gimag(w0)), a));
  n1 = gneg(gfloor(gadd(gsub(greal(w1), gimag(w1)), lam)));
  n2 = gfloor(gadd(gsub(greal(w2), gimag(w2)), lam));
  return mkvecn(6, n0, w0, n1, w1, n2, w2);
}

static GEN
double_exp_residue_pos_h(GEN selsm, long k, long ind, long prec)
{
  long nk = itos(gel(selsm, 1)) + k;
  GEN r = gel(selsm, 2), ale = gel(selsm, 3), aor = gel(selsm, 4);
  GEN h = gel(selsm, 5), t = gen_0;
  switch(ind)
  {
    case 0: t = gaddsg(nk, aor); break;
    case 1: t = gneg(gaddsg(nk, aor)); break;
    case 2: t = gsubsg(nk, aor); break;
  }
  return gdiv(gasinh(gdiv(gsub(t, r), ale), prec), h);
}

static GEN
phi_hat_h(GEN selsm, long m, long ind, long prec)
{ return phi_hat(double_exp_residue_pos_h(selsm, m, ind, prec), prec); }

static long
myex(GEN is)
{ return gequal0(is) ? 0 : maxss(0, 2 + gexpo(is)); }

static GEN
gaminus(GEN s, long prec)
{
  GEN is = gimag(s), tmp;
  long B = prec2nbits(prec);
  if (gcmpgs(is, -5*B) < 0) return gen_0;
  prec = nbits2prec(B + myex(is));
  tmp = gexp(gsub(glngamma(s, prec), gmul(PiI2n(-1, prec), s)), prec);
  return bitprecision0(tmp, B);
}

static GEN
gaplus(GEN s, long prec)
{
  GEN is = gimag(s), tmp;
  long B = prec2nbits(prec);
  if (gcmpgs(is, 5*B) > 0) return gen_0;
  prec = nbits2prec(B + myex(is));
  tmp = gexp(gadd(glngamma(s, prec), gmul(PiI2n(-1, prec), s)), prec);
  return bitprecision0(tmp, B);
}

static GEN
mypow(GEN x, long n, long prec)
{
  long B = prec2nbits(prec);
  x = bitprecision0(x, B + 32);
  return bitprecision0(gpowers(x, n), B);
}

GEN
_serh_worker(GEN gk, GEN V, GEN a, GEN ns, GEN gprec)
{
  long k = itos(gk);
  return gmul(gel(V, k + 1), gpow(gaddsg(k, a), ns, itos(gprec)));
}

static GEN
series_h0l(GEN n0, GEN s, GEN a, GEN lam, long prec)
{
  GEN V = mypow(gexp(gmul(PiI2(prec), lam), prec), itos(n0), prec);
  return parsum(gen_0, n0, strtoclosure("_serh_worker", 4, V, a, gneg(s), stoi(prec)));
}

static GEN
series_h1(GEN n1, GEN s, GEN a, GEN lam, long prec)
{
  GEN sum1, pre_factor, V, sn = gsubgs(s, 1);
  GEN ini = gequal0(lam) ? gen_1 : gen_0;
  pre_factor = gaplus(gneg(sn), prec);
  if (gequal0(pre_factor)) return gen_0;
  pre_factor = gmul(gmul(pre_factor, gexp(gneg(gmul(PiI2(prec), gmul(a, lam))), prec)), gpow(Pi2n(1, prec), sn, prec));
  V = mypow(gexp(gneg(gmul(PiI2(prec), a)), prec), itos(n1) - 1, prec);
  sum1 = parsum(ini, gsubgs(n1, 1), strtoclosure("_serh_worker", 4, V, lam, sn, stoi(prec)));
  return gmul(pre_factor, sum1);
}

static GEN
series_h2(GEN n2, GEN s, GEN a, GEN lam, long prec)
{
  GEN sum2, pre_factor, V, sn = gsubgs(s, 1);
  pre_factor = gaminus(gneg(sn), prec);
  if (gequal0(pre_factor)) return gen_0;
  pre_factor = gmul(gmul(pre_factor, gexp(gneg(gmul(PiI2(prec), gmul(a, lam))), prec)), gpow(Pi2n(1, prec), sn, prec));
  V = mypow(gexp(gmul(PiI2(prec), a), prec), itos(n2), prec);
  sum2 = parsum(gen_1, n2, strtoclosure("_serh_worker", 4, V, gneg(lam), sn, stoi(prec)));
  return gmul(pre_factor, sum2);
}

static GEN
series_residues_h0l(long num_of_poles, GEN selsm0, GEN s, GEN a, GEN lam, long prec)
{
  GEN val = gen_0, ra = greal(a);
  long n0 = itos(m_n0(selsm0)), k;
  for (k = -num_of_poles + 1; k <= num_of_poles; k++)
  {
    if (gsigne(gaddsg(n0 + k, ra)) > 0)
      val = gadd(val, gmul(gmul(phi_hat_h(selsm0, k, 0, prec), gexp(gmul(PiI2(prec), gmulgs(lam, n0 + k)), prec)), gpow(gaddsg(n0 + k, a), gneg(s), prec)));
  }
  return val;
}

static GEN
series_residues_h1(long num_of_poles, GEN selsm1, GEN s, GEN a, GEN lam, long prec)
{
  GEN val = gen_0, rlam = greal(lam), pre_factor, sn = gsubgs(s, 1);
  long n1 = itos(m_n0(selsm1)), k;
  pre_factor = gaplus(gneg(sn), prec);
  if (gequal0(pre_factor)) return gen_0;
  pre_factor = gmul(gmul(pre_factor, gexp(gneg(gmul(PiI2(prec), gmul(a, lam))), prec)), gpow(Pi2n(1, prec), sn, prec));
  for (k = -num_of_poles; k <= num_of_poles - 1; k++)
  {
    if (gsigne(gaddsg(n1 + k, rlam)) > 0)
      val = gadd(val, gmul(gmul(phi_hat_h(selsm1, k, 1, prec), gexp(gneg(gmul(PiI2(prec), gmulgs(a, n1 + k))), prec)), gpow(gaddsg(n1 + k, lam), sn, prec)));
  }
  return gmul(pre_factor, val);
}

static GEN
series_residues_h2(long num_of_poles, GEN selsm2, GEN s, GEN a, GEN lam, long prec)
{
  GEN val = gen_0, rlam = greal(lam), pre_factor, sn = gsubgs(s, 1);
  long n2 = itos(m_n0(selsm2)), k;
  pre_factor = gaminus(gneg(sn), prec);
  if (gequal0(pre_factor)) return gen_0;
  pre_factor = gmul(gmul(pre_factor, gexp(gneg(gmul(PiI2(prec), gmul(a, lam))), prec)), gpow(Pi2n(1, prec), sn, prec));
  for (k = -num_of_poles + 1; k <= num_of_poles; k++)
  {
    if (gsigne(gsubsg(n2 + k, rlam)) > 0)
      val = gsub(val, gmul(gmul(phi_hat_h(selsm2, k, 2, prec), gexp(gmul(PiI2(prec), gmulgs(a, n2 + k)), prec)), gpow(gsubsg(n2 + k, lam), sn, prec)));
  }
  return gmul(pre_factor, val);
}

static GEN
integrand_h0l(GEN selsm0, GEN s, GEN alam, GEN x, long prec)
{
  GEN r0 = gel(selsm0, 2), ale = gel(selsm0, 3), a = gel(selsm0, 4);
  GEN zn = gadd(r0, gmul2n(gmul(ale, gsub(x, ginv(x))), -1));
  GEN pii = PiI2n(0, prec), den, num;
  den = gsub(gexp(gmul(pii, gsub(zn, gmul2n(a, 1))), prec), gexp(gneg(gmul(pii, zn)), prec));
  num = gexp(gmul(gmul(pii, zn), gsub(gmul2n(alam, 1), zn)), prec);
  num = gmul(gmul(gmul(num, ale), gmul2n(gadd(x, ginv(x)), -1)), gpow(zn, gneg(s), prec));
  return gdiv(num, den);
}

static GEN
integrand_h12(GEN selsm1, GEN s, GEN alam, GEN x, long prec)
{
  GEN r1 = gel(selsm1, 2), ale = gel(selsm1, 3), lam = gel(selsm1, 4);
  GEN zn = gadd(r1, gmul2n(gmul(ale, gsub(x, ginv(x))), -1));
  GEN pii = PiI2n(0, prec), den, num, y;
  den = gsub(gexp(gmul(pii, gadd(zn, gmul2n(lam, 1))), prec), gexp(gneg(gmul(pii, zn)), prec));
  num = gexp(gmul(gmul(pii, zn), gadd(gmul2n(alam, 1), zn)), prec);
  num = gmul(gmul(gmul(num, ale), gmul2n(gadd(x, ginv(x)), -1)), gpow(zn, gsubgs(s, 1), prec));
  y = gdiv(num, den);
  if (gcmp(garg(zn, prec), Pi2n(-2, prec)) > 0)
    y = gmul(y, gexp(gmul(PiI2(prec), gsubsg(1, s)), prec));
  return y;
}

GEN
_inth0_worker(GEN j, GEN selsm0, GEN s, GEN alam, GEN lin_grid, GEN gprec)
{
  return integrand_h0l(selsm0, s, alam, gel(lin_grid, itos(j)), itos(gprec));
}

static GEN
integral_h0l(GEN lin_grid, GEN selsm0, GEN s, GEN a, GEN lam, long prec)
{
  GEN alam = gadd(a, lam), sum0;
  sum0 = parsum(gen_1, stoi(lg(lin_grid) - 1), strtoclosure("_inth0_worker", 5, selsm0, s, alam, lin_grid, stoi(prec)));
  return gmul(gmul(m_h(selsm0), sum0), gexp(gneg(gmul(PiI2n(0, prec), gmul(a, gaddsg(1, gadd(a, gmul2n(lam, 1)))))), prec));
}

GEN
_inth12_worker(GEN j, GEN selsm1, GEN s, GEN alam, GEN lin_grid, GEN gprec)
{
  return integrand_h12(selsm1, s, alam, gel(lin_grid, itos(j)), itos(gprec));
}

/* do not forget a minus sign for index 2 */
static GEN
integral_h12(GEN lin_grid, GEN selsm1, GEN s, GEN a, GEN lam, long prec)
{
  GEN alam = gadd(a, lam), sum1, ga = gaminus(gsubsg(1, s), prec);
  if (gequal0(ga)) return gen_0;
  sum1 = parsum(gen_1, stoi(lg(lin_grid) - 1), strtoclosure("_inth12_worker", 5, selsm1, s, alam, lin_grid, stoi(prec)));
  if(gequal0(sum1)) return gen_0;
  return gmul(gmul(gmul(gmul(m_h(selsm1), sum1), ga), gexp(gmul(PiI2n(0, prec), gmul(lam, gaddgs(lam, 1))), prec)), gpow(Pi2n(1, prec), gsubgs(s, 1), prec));
}

GEN
_fun_q0_worker(GEN x, GEN selsm0, GEN s, GEN alam, GEN gB)
{
  long LD = DEFAULTPREC;
  return gadd(mylog(gabs(integrand_h0l(selsm0, s, alam, x, LD), LD), LD), gB);
}

GEN
_fun_q12_worker(GEN x, GEN selsm1, GEN s, GEN alam, GEN gB)
{
  long LD = DEFAULTPREC;
  return gadd(mylog(gabs(integrand_h12(selsm1, s, alam, x, LD), LD), LD), gB);
}

static GEN
set_q_valuel(GEN selsm0, GEN selsm1, GEN selsm2, GEN s, GEN a, GEN lam, GEN al, long prec)
{
  GEN q_h0, q_h1, q_h2, alam = gadd(a, lam), lq, fun0, fun1, fun2;
  long B = prec2nbits(prec), LD = DEFAULTPREC;
  lq = gmul(gsqrt(gmul(gdivsg(B, Pi2n(1, LD)), glog(gen_2, LD)), LD), al);
  fun0 = strtoclosure("_fun_q0_worker", 4, selsm0, s, alam, stoi(B));
  q_h0 = findq(fun0, lq, B);
  if (!gequal1(al)) lq = gdiv(lq, gsqr(al));
  fun1 = strtoclosure("_fun_q12_worker", 4, selsm1, s, alam, stoi(B));
  q_h1 = findq(fun1, lq, B);
  fun2 = strtoclosure("_fun_q12_worker", 4, selsm2, s, alam, stoi(B));
  q_h2 = findq(fun2, lq, B);
  return vecmax(mkvec3(q_h0, q_h1, q_h2));
}

static GEN
RZLERinit(GEN s, GEN a, GEN lam, GEN al, GEN num_of_poles, long prec)
{
  GEN eps, n0, r0, n1, r1, n2, r2, q, h, m, nall;
  GEN selp0, selp1, selp2, mh, lin_grid;
  if (!al || gequal0(al))
    al = gcmpgs(gabs(gimag(s), prec), 100) < 0 ? ginv(stoi(4)) : gen_1;
  if (!num_of_poles) num_of_poles = gen_1;
  eps = gexp(PiI2n(-2, prec), prec);
  nall = build_n_r(s, a, lam, prec);
  n0 = gel(nall, 1); r0 = gel(nall, 2); n1 = gel(nall, 3);
  r1 = gel(nall, 4); n2 = gel(nall, 5); r2 = gel(nall, 6);
  selp0 = mkvec5(n0, r0, gdiv(al, eps), a, gen_0);
  selp1 = mkvec5(n1, r1, gmul(al, eps), lam, gen_0);
  selp2 = mkvec5(n2, r2, gmul(al, eps), lam, gen_0);
  q = set_q_valuel(selp0, selp1, selp2, s, a, lam, al, prec);
  mh = set_m_and_h_values(q, prec); m = gel(mh, 1); h = gel(mh, 2);
  gel(selp0, 5) = h; gel(selp1, 5) = h; gel(selp2, 5) = h;
  lin_grid = setlin_grid_exp(q, itos(m), prec);
  return mkvec5(selp0, selp1, selp2, lin_grid, num_of_poles);
}

static GEN
lerch_ours(GEN sel, GEN s, GEN a, GEN lam, long prec)
{
  GEN selsm0 = gel(sel, 1), selsm1 = gel(sel, 2), selsm2 = gel(sel, 3);
  GEN lin_grid = gel(sel, 4), val_h0, val_h1, val_h2;
  GEN serandres_h0, serandres_h1, serandres_h2;
  long num_of_poles = itos(gel(sel, 5));
  serandres_h0 = gadd(series_h0l(m_n0(selsm0), s, a, lam, prec), series_residues_h0l(num_of_poles, selsm0, s, a, lam, prec));
  val_h0 = gadd(integral_h0l(lin_grid, selsm0, s, a, lam, prec), serandres_h0);
  serandres_h1 = gadd(series_h1(m_n0(selsm1), s, a, lam, prec), series_residues_h1(num_of_poles, selsm1, s, a, lam, prec));
  val_h1 = gadd(integral_h12(lin_grid, selsm1, s, a, lam, prec), serandres_h1);  serandres_h2 = gadd(series_h2(m_n0(selsm2), s, a, lam, prec), series_residues_h2(num_of_poles, selsm2, s, a, lam, prec));
  val_h2 = gadd(gneg(integral_h12(lin_grid, selsm2, s, a, lam, prec)), serandres_h2);
  return gadd(gadd(val_h0, val_h1), val_h2);
}

GEN
_serhlong_worker(GEN gk, GEN z, GEN a, GEN ns, GEN gprec)
{
  long k = itos(gk);
  return gmul(gpowgs(z, k), gpow(gaddsg(k, a), ns, itos(gprec)));
}

static GEN
RZlerch_easy(GEN s, GEN a, GEN lam, long prec)
{
  pari_sp ltop = avma;
  GEN z, V, y, gnlim;
  long B = prec2nbits(prec), nlim, LD = LOWDEFAULTPREC;
  gnlim = gceil(gdiv(gmulsg(B + 5, glog(gen_2, LD)), gmul(Pi2n(1, prec), gimag(lam))));
  if (gexpo(gnlim) > 40)
    pari_err(e_MISC, "imag(lam) too small for RZlerch_easy");
  nlim = itos(gnlim); prec++;
  z = gexp(gmul(PiI2(prec), lam), prec);
  if (nlim < 10000000)
  {
    V = gpowers(z, nlim);
    y = parsum(gen_0, gnlim, strtoclosure("_serh_worker", 4, V, a, gneg(s), stoi(prec)));
  }
  else
    y = parsum(gen_0, gnlim, strtoclosure("_serhlong_worker", 4, z, a, gneg(s), stoi(prec)));
  return gerepileupto(ltop, bitprecision0(y, B));
}

GEN
lerchlarge(GEN s, GEN a, GEN lam, GEN al, GEN num_of_poles, long prec)
{
  pari_sp ltop = avma;
  GEN val, sel;
  long B = prec2nbits(prec), NB = B + 64, sl = gsigne(gimag(lam));
  if (sl < 0)
    pari_err(e_MISC, "imag(lam) < 0, not yet implemented");
  if (sl > 0) return RZlerch_easy(s, a, lam, prec);
  /*  if (!gequal0(gimag(a)))
      pari_err(e_MISC, "a or lam nonreal not yet implemented"); */
  if (gcmpgs(greal(a), 1) < 0)
    return gerepileupto(ltop, gadd(gpow(a, gneg(s), prec), gmul(gexp(gmul(PiI2(prec), lam), prec), lerchlarge(s, gaddgs(a, 1), lam, al, num_of_poles, prec))));
  if (gcmpgs(greal(a), 2) >= 0)
    return gerepileupto(ltop, gmul(gexp(gneg(gmul(PiI2(prec), lam)), prec), gsub(lerchlarge(s, gsubgs(a, 1), lam, al, num_of_poles, prec), gpow(gsubgs(a, 1), gneg(s), prec))));
  if (gsigne(gimag(s)) > 0)
    return gerepileupto(ltop, gconj(lerchlarge(gconj(s), a, gfrac(gneg(lam)), al, num_of_poles, prec)));
  a = bitprecision0(a, NB); lam = bitprecision0(lam, NB);
  s = bitprecision0(s, NB); prec = nbits2prec(NB);
  sel = RZLERinit(s, a, lam, al, num_of_poles, prec);
  val = lerch_ours(sel, s, a, lam, prec);
  return gerepilecopy(ltop, bitprecision0(val, B));
}

GEN
zetahurwitzlerchlarge(GEN s, GEN a, long prec)
{ return lerchlarge(s, a, gen_0, gen_1, gen_1, prec); }

GEN
zetalerchlarge(GEN s, long prec)
{ return lerchlarge(s, gen_1, gen_0, gen_1, gen_1, prec); }

/* Here chi in naive format chi(0),... */
GEN
dirichletlerchlarge(GEN chi, GEN s, long prec)
{
  pari_sp ltop = avma;
  GEN S = gen_0;
  long md = lg(chi) - 1, k;
  for (k = 1; k <= md; k++)
  {
    GEN ks = gel(chi, k%md + 1);
    if (!gequal0(ks))
      S = gadd(S, gmul(ks, zetahurwitzlerchlarge(s, sstoQ(k, md), prec)));
  }
  return gerepileupto(ltop, gmul(gpow(stoi(md), gneg(s), prec), S));
}

/********************************************************************/
/*                         Utility Functions                        */
/********************************************************************/

static GEN
lfunlambdalarge_char_i(GEN VCALL, GEN s, long bitprec)
{
  GEN R, ve = get_signat(VCALL);
  long lE = lg(ve), i, q = get_modulus(VCALL), prec = nbits2prec(bitprec);
  R = cgetg(lE, t_VEC);
  for (i = 1; i < lE; i++)
  {
    GEN e = gel(ve, i), se = gmul2n(gadd(s, e), -1), tmp;
    tmp = gmul(gpow(gdivsg(q, mppi(prec)), se, prec), ggamma(se, prec));
    if (!gequal0(e)) tmp = gdiv(tmp, gsqrt(stoi(q), prec));
    gel(R, i) = tmp;
  }
  if (lE == 2) R = gel(R, 1);
  return R;
}

GEN
lfunlambdalarge_char(GEN VCALL, GEN s, GEN algo, long bitprec)
{
  GEN R = lfunlambdalarge_char_i(VCALL, s, bitprec);
  GEN z = lfunlarge_char(VCALL, s, algo, bitprec);
  if (!z) pari_err(e_MISC, "lfunlarge fails, try another algorithm");
  return gmulvec(R, z);
}

static GEN
lfunhardylarge_char_i(GEN VCALL, GEN tau, GEN z, long bitprec)
{
  pari_sp ltop = avma;
  GEN R, pi, CHI = get_char(VCALL), s, tmp1, tmp0, tmp2, E, ve;
  long lC = islistchars(CHI), prec, e, i, lE;
  if (!gequal0(imag_i(tau)))
    pari_err_DOMAIN("lfunhardylarge", "Im(tau)", "!=", gen_0, tau);
  if (gcmpgs(tau, -1) >= 0 && gcmpgs(tau, 1) <= 0)
  {
    if (lC == 3) { lC = 0; CHI = gel(CHI, 1); }
    if (!lC) return lfunhardy(CHI && !gequal0(CHI) ? CHI : gen_1, tau, bitprec);
    else
    {
      R = cgetg(lC - 1, t_VEC);
      for (i = 1; i < lC - 1; i++)
      {
        GEN C = gel(CHI, i + 1);
        gel(R, i) = lfunhardy(C && !gequal0(C) ? C : gen_1, tau, bitprec);
      }
      return gerepilecopy(ltop, R);
    }
  }
  if (gsigne(tau) < 0)
  { tau = gneg(tau); CHI = myzncharconj(CHI); }
  prec = nbits2prec(bitprec + gexpo(tau) + 32); pi = mppi(prec);
  s = mkcomplex(ghalf, tau);
  ve = get_signat(VCALL); lE = lg(ve);
  if (typ(z) != t_VEC)
  {
    if (lE != 2) pari_err(e_MISC, "something is wrong in lfunhardylarge");
    z = mkvec(z);
  }
  R = cgetg(lE, t_VEC);
  for (i = 1; i < lE; i++)
  {
    e = itos(gel(ve, i)); E = gmul2n(gsubsg(e, ghalf), -2);
    tmp1 = gmul(gmul2n(s, -1), glog(gdivsg(get_modulus(VCALL), pi), prec));
    tmp1 = gadd(tmp1, glngamma(gmul2n(gaddsg(e, s), -1), prec));
    tmp0 = gmul(gmul2n(tau, -1), gatan(gmul2n(tau, 1), prec));
    tmp0 = gexp(gsub(gadd(tmp0, real_i(tmp1)), gmul(E, glog(gnorm(s), prec))), prec);
    tmp2 = real_i(gdiv(gmul(gexp(mkcomplex(gen_0, imag_i(tmp1)), prec), gel(z, i)), gsqrt(gel(get_rootno(VCALL), i), prec)));
    if (e) tmp2 = gdiv(tmp2, gsqrt(mppi(prec), prec));
    gel(R, i) = gmul(tmp0, tmp2);
  }
  if (lE == 2) R = gel(R, 1);
  return gerepilecopy(ltop, R);
}

GEN
lfunhardylarge_char(GEN VCALL, GEN tau, GEN algo, long bitprec)
{
  GEN z = lfunlarge_char(VCALL, mkcomplex(ghalf, tau), algo, bitprec);
  if (!z) pari_err(e_MISC, "lfunlarge fails, try another algorithm");
  return lfunhardylarge_char_i(VCALL, tau, z, bitprec);
}

static GEN
lfuncharall(GEN VCALL, GEN s, long lam, GEN algo, long bitprec)
{
  int num = algonum(algo);
  if (num == 4) return lfun1(get_char(VCALL), s, lam, bitprec);
  if (lam == 0) return lfunlarge_char(VCALL, s, algo, bitprec);
  if (lam == 1) return lfunlambdalarge_char(VCALL, s, algo, bitprec);
  return lfunhardylarge_char(VCALL, s, algo, bitprec);
}

static GEN
lfunpolall(GEN LCALL, GEN s, long lam, GEN algo, long bit)
{
  pari_sp ltop = avma;
  GEN S = gen_1;
  long ls = lg(LCALL), i;
  for (i = 1; i < ls; i++)
  {
    GEN VCALL = gel(LCALL, i), tmp;
    tmp = lfuncharall(VCALL, s, lam, algo, bit);
    if (typ(tmp) == t_VEC)
    {
      GEN T = gen_1;
      long j;
      for (j = 1; j < lg(tmp); j++)
        T = j > 1 ? gmulvec(gel(tmp, j), T) : gel(tmp, j);
      tmp = T;
    }
    S = i > 1 ? gmulvec(S, tmp) : tmp;
  }
  return gerepileupto(ltop, S);
}

/* Initialize chars for working up to height T. maxt = |T| + |sig|. */

GEN
lfunlargeinit(GEN C, GEN maxt, GEN algo, long prec)
{
  pari_sp ltop = avma;
  GEN LCALL;
  long ls, i, num = algonum(algo);
  int t = lfungettype(C);
  if (num == 4) return C;
  if (t < 0) pari_err(e_MISC, "incorrect argument in lfunlargeinit");
  if (t >= 10)
  {
    /* already an lfunlargeinit */
    if (gcmp(get_maxt(C), maxt) >= 0 && get_prec(C) >= prec && get_algo(C) == num) return (C);
    else return lfunlargeinit(get_char(C), maxt, algo, prec);
    /* maxt or prec too small, need to redo init */
  }
  if (!t) return gerepilecopy(ltop, mycharinit(C, maxt, num, prec + 1));
  /* Here t = 1, C is a pol */
  LCALL = lfungetchars(C); ls = lg(LCALL);
  for (i = 1; i < ls; i++)
    gel(LCALL, i) = mycharinit(gel(LCALL, i), maxt, num, prec + 1);
  return gerepilecopy(ltop, mkvecn(9, LCALL, gen_1, mkvec(gen_0), mkvec(gen_0), mkvec(gen_0), C, maxt, stoi(prec), stoi(num)));
}

GEN
lfunlargeall(GEN CHI, GEN s, long lam, GEN algo, long bitprec)
{
  GEN VCALL, maxt;
  long prec;
  int t;
  if (algonum(algo) == 4) return lfun1(CHI, s, lam, bitprec);
  prec = nbits2prec(bitprec);
  maxt = gadd(gabs(real_i(s), prec), gabs(imag_i(s), prec));
  VCALL = lfunlargeinit(CHI, maxt, algo, prec);
  t = lfungettype(get_char(VCALL));
  if (!t) return lfuncharall(VCALL, s, lam, algo, bitprec);
  else if (t == 1) return lfunpolall(get_chivec(VCALL), s, lam, algo, bitprec);
  else pari_err_IMPL("lfunlarge for general L-functions");
  return NULL; /*LCOV_EXCL_LINE*/
}

GEN
lfunlarge(GEN CHI, GEN s, GEN algo, long bitprec)
{ return lfunlargeall(CHI, s, 0, algo, bitprec); }

GEN
lfunlambdalarge(GEN CHI, GEN s, GEN algo, long bitprec)
{ return lfunlargeall(CHI, s, 1, algo, bitprec); }

GEN
lfunhardylarge(GEN CHI, GEN tau, GEN algo, long bitprec)
{ return lfunlargeall(CHI, tau, 2, algo, bitprec); }

static GEN
wrap_lfunhardy(void * _cargs, GEN t)
{
  GEN _args = (GEN) _cargs;
  return lfunhardylarge(gel(_args, 1), t, gel(_args, 2), itos(gel(_args, 3)));
}
static GEN
lfunzeroslarge_i(GEN CHI, GEN range, GEN algo, long divz, long bitprec)
{
  pari_sp ltop = avma;
  GEN T, Tmax, T0, w, num, C;
  long tr = typ(range), s, d, prec = nbits2prec(bitprec);
  if (!CHI) CHI = gen_0;
  if (is_real_t(tr)) { T = gen_0; Tmax = range; }
  else
  {
    if ((tr != t_VEC && tr != t_COL) || lg(range) != 3)
      pari_err_TYPE("lfunzeroslarge", range);
    T = gel(range, 1); Tmax = gel(range, 2);
    if (!is_real_t(typ(T)) || !is_real_t(typ(Tmax)))
      pari_err_TYPE("lfunzeroslarge", range);
  }
  if (gcmp(Tmax, T) < 0) return cgetg(1, t_VEC);
  s = gsigne(lfunhardylarge(CHI, T, algo, bitprec));
  w = listinit(gtolist(cgetg(1, t_VEC)));
  T0 = T;
  if (!divz) divz = 8;
  num = divrs(Pi2n(1, prec), divz);
  C = lfungetgap(CHI, &d, prec);
  while (gcmp(T, Tmax) < 0)
  {
    GEN e = glog(gmax(gabs(gdiv(T, Pi2n(1, prec)), prec), gen_2), prec), gap;
    gap = gdiv(num, gadd(C, gmulsg(d, e)));
    T = gmin(gadd(T, gap), Tmax);
    if (s == gsigne(lfunhardylarge(CHI, T, algo, bitprec))) continue;
    listput0(w, zbrent(mkvec3(CHI, algo, stoi(bitprec)), wrap_lfunhardy, T0, T, prec), 0);
    s = -s; T0 = T;
  }
  return gerepileupto(ltop, gtovec(w));
}

/* Given an imaginary part of a zero z obtained at low accuracy,
   refine it to given bit accuracy using Newton */

static GEN
lfunhardylargederiv(GEN CHI, GEN z, GEN algo, long bitprec)
{
  pari_sp ltop = avma;
  GEN eps = gpowgs(gen_2, -(bitprec >> 1)), tmp;
  long B = (3 * bitprec) >> 1, prec = nbits2prec(B);
  z = gprec_w(z, prec);
  tmp = gmul2n(gsub(lfunhardylarge(CHI, gadd(z, eps), algo, B), lfunhardylarge(CHI, gsub(z, eps), algo, B)), (bitprec >> 1) - 1);
  return gerepileupto(ltop, tmp);
}

static GEN
lfunhardylargederiv2(GEN CHI, GEN z, GEN algo, long bitprec)
{
  pari_sp ltop = avma;
  GEN eps = gpowgs(gen_2, -(bitprec >> 1)), tmp;
  long B = bitprec << 1, prec = nbits2prec(B);
  z = gprec_w(z, prec);
  tmp = gmul2n(gsub(gadd(lfunhardylarge(CHI, gadd(z, eps), algo, B), lfunhardylarge(CHI, gsub(z, eps), algo, B)), gmul2n(lfunhardylarge(CHI, z, algo, B), 1)), bitprec);
  return gerepileupto(ltop, tmp);
}

static GEN
lfunzerorefine(GEN CHI, GEN z, GEN algo, long bitprec)
{
  pari_sp ltop = avma;
  GEN z0, NUM, DEN = gen_1;
  long e0, e1, e2, e, n, c, j;
  z0 = bitprecision0(z, 128);
  e0 = gexpo(lfunhardylarge(CHI, z0, algo, 128)); e1 = gexpo(lfunhardylargederiv(CHI, z0, algo, 128));
  e2 = gexpo(lfunhardylargederiv2(CHI, z0, algo, 128));
  e = maxss(e2 - e1, 0);
  e2 = minss(e1 - e0, 128) - e;
  if (e2 <= 0)
    pari_err(e_MISC, "insufficient accuracy in lfunzerorefine");
  n = 1 + expu((bitprec + 64 - e) / e2);
  c = 1 + e + ((bitprec - e) >> n);
  for (j = 1; j <= n; j++)
  {
    c = 2 * c - e; z = bitprecision0(z, c);
    NUM = lfunhardylarge(CHI, z, algo, c);
    DEN = lfunhardylargederiv(CHI, z, algo, maxss(32, c + gexpo(NUM)));
    z = gsub(z, gdiv(NUM, DEN));
  }
  z = gsub(z, gdiv(lfunhardylarge(CHI, z, algo, bitprec), DEN));
  return gerepileupto(ltop, bitprecision0(z, bitprec));
}

static GEN
lfunzeronext(GEN CHI, GEN T, GEN algo, long divz, long all, long bitprec)
{
  pari_sp ltop = avma;
  GEN gap, V, R;
  long prec = nbits2prec(bitprec);
  if (!is_real_t(typ(T)) || gsigne(T) < 0)
    pari_err_TYPE("lfunzeronext", T);
  T = gmax(T, stoi(14));
  gap = gdiv(divrs(Pi2n(1, prec), divz), glog(gmax(gabs(gdiv(T, Pi2n(1, prec)), prec), gen_2), prec));
  V = cgetg(1, t_VEC);
  while (lg(V) == 1)
  {
    GEN Tmax = gadd(T, gap);
    V = lfunzeroslarge_i(CHI, mkvec2(T, Tmax), algo, divz, 128);
    T = Tmax;
  }
  if (all)
  {
    if (bitprec <= 128) R = V;
    else
    {
      long lv = lg(V), i;
      R = cgetg(lv, t_VEC);
      for (i = 1; i < lv; i++)
        gel(R, i) = lfunzerorefine(CHI, gel(V, i), algo, bitprec);
    }
  }
  else
  {
    R = gel(V, 1);
    if (bitprec > 128) R = lfunzerorefine(CHI, R, algo, bitprec);
  }
  return gerepilecopy(ltop, R);
}

GEN
lfunzeroslarge(GEN CHI, GEN range, GEN algo, long divz, long bitprec)
{
  pari_sp ltop = avma;
  GEN V, W;
  long i, lv;
  if (typ(range) == t_VEC && lg(range) == 2)
    return lfunzeronext(CHI, gel(range, 1), algo, divz, 0, bitprec);
  V = lfunzeroslarge_i(CHI, range, algo, divz, 128);
  if (bitprec <= 128) return V;
  lv = lg(V);
  W = cgetg(lv, t_VEC);
  for (i = 1; i < lv; i++)
    gel(W, i) = lfunzerorefine(CHI, gel(V, i), algo, bitprec);
  return gerepileupto(ltop, W);
}

/************************************************************************/
/*   Computing \sum_{n >= 1, n\equiv a\pmod q} n^{-s} = q^(-s)z(s,a/q)  */
/*                           when 1 <= a <= q                           */
/************************************************************************/

/************************************************************************/
/*                        Naive use of EM                               */
/************************************************************************/

GEN
_EM_worker(GEN gm, GEN sn, GEN qaprec)
{
  GEN n = addii(gel(qaprec, 2), mulii(gel(qaprec, 1), gm));
  return gpow(n, sn, itos(gel(qaprec, 3)));
}

static GEN
dirpsspec_i(GEN D, long N, GEN sn, long prec)
{
  return gel(pardirpowerssumfun(D, N, sn, 0, prec), 1);
}

static GEN
dirpsspec(GEN gq, GEN ga, long N, GEN sn, long fl, long prec)
{
  GEN tmp1, tmp2, tmp3, R;
  long q, a;
  if (gcmpgs(gq, 4) > 0 || fl)
    return parsum(gen_0, stoi(N - 1), strtoclosure("_EM_worker", 2, sn, mkvec3(gq, ga, stoi(prec))));
  q = itos(gq); a = itos(ga);
  switch(q)
  {
    case 1: R = dirpsspec_i(NULL, N, sn, prec); break;
    case 2: tmp1 = dirpsspec_i(NULL, 2 * N, sn, prec);
      tmp2 = dirpsspec_i(NULL, N, sn, prec);
      R = gsub(tmp1, gmul(gpow(gen_2, sn, prec), tmp2)); break;
    case 3: tmp1 = dirpsspec_i(NULL, 3 * N, sn, prec);
      tmp2 = dirpsspec_i(NULL, N, sn, prec);
      tmp1 = gsub(tmp1, gmul(gpow(stoi(3), sn, prec), tmp2));
      tmp3 = dirpsspec_i(stoi(-3), 3 * N, sn, prec);
      tmp3 = a == 1 ? gadd(tmp1, tmp3) : gsub(tmp1, tmp3);
      R = gmul2n(tmp3, -1); break;
    case 4: tmp1 = dirpsspec_i(NULL, 4 * N, sn, prec);
      tmp2 = dirpsspec_i(NULL, 2 * N, sn, prec);
      tmp1 = gsub(tmp1, gmul(gpow(gen_2, sn, prec), tmp2));
      tmp3 = dirpsspec_i(stoi(-4), 4 * N, sn, prec);
      tmp3 = a == 1 ? gadd(tmp1, tmp3) : gsub(tmp1, tmp3);
      R = gmul2n(tmp3, -1); break;
    default: R = NULL; /*LCOV_EXCL_LINE*/
  }
  return R;
}

static GEN
lfunEMhur_i(GEN qa, GEN s, long bitprec)
{
  pari_sp ltop = avma;
  GEN Nkprec, S2, S1, sn = gneg(s), q, a;
  long prec;
  if (typ(qa) != t_VEC) pari_err_TYPE("lfunEMhur", qa);
  q = gel(qa, 1); a = gel(qa, 2);
  bitprec += 32;
  Nkprec = zetahurwitzinit(s, bitprec); prec = Nkprec[3];
  S2 = zetahurwitzS2(s, gdiv(a, q), Nkprec);
  S1 = dirpsspec(q, a, Nkprec[1], sn, 0, prec);
  S1 = gmul(gpow(q, s, prec), S1);
  return gerepileupto(ltop, gsub(S1, S2));
}

/* gives zetahurwitz(s, x), s complex, x positive real. */
GEN
zetahurwitzlarge(GEN s, GEN x, long bitprec)
{
  pari_sp ltop = avma;
  GEN S, a, q, m;
  long tx = typ(x), sm;
  switch (tx)
  {
    case t_INT: a = x; q = gen_1; break;
    case t_REAL: x = bestappr(x, gpowgs(gen_2, bitprec + 32)); /* fall through */
    case t_FRAC: a = numer_i(x); q = denom_i(x); break;
    default: a = q = gen_1; pari_err_TYPE("zetahurwitzlarge", x);
  }
  m = gfloor(gdiv(a, q)); a = subii(a, mulii(m, q));
  if (gequal0(a)) { m = gsubgs(m, 1); a = gadd(a, q); }
  S = lfunEMhur_i(mkvec2(q, a), s, bitprec);
  sm = gsigne(m);
  if (sm)
  {
    GEN aq = gdiv(a, q), sn = gneg(s);
    long prec = nbits2prec(bitprec), j;
    if (sm < 0)
      for (j = -1; gcmpsg(j, m) >= 0; j--) S = gadd(S, gpow(gaddsg(j, aq), sn, prec));
    else
      for (j = 0; gcmpsg(j, m) < 0; j++) S = gsub(S, gpow(gaddsg(j, aq), sn, prec));
  }
  return gerepileupto(ltop, S);
}

/*******************/
/* Just for trial */
/******************/

static GEN
sernormalize(GEN S, GEN *params)
{
  GEN v, coe;
  long vS;
  if (typ(S) != t_SER) pari_err_TYPE("sernormalize", S);
  v = pol_x(gvar(S)); vS = gvaluation(S, v);
  S = gdiv(S, gpowgs(v, vS));
  coe = polcoef(S, 0, -1);
  *params = mkvec3(v, stoi(vS), coe);
  return gdiv(S, coe);
}

GEN
serisetaquo(GEN S, long N, GEN k, long prec)
{
  pari_sp ltop = avma;
  GEN params, v, R, weight, M, p2;
  long vS, lR, m, ctrm = 0;
  S = sernormalize(S, &params);
  v = gel(params, 1); vS = itos(gel(params, 2)); lR = lg(S) - 2;
  if (!N || N >= lR) N = lR - 1;
  R = cgetg(N + 1, t_VEC);
  for (m = 1; m <= N; ++m)
  {
    GEN rm = gneg(polcoef(S, m, -1)); gel(R, m) = rm;
    if (!gequal0(rm))
    {
      ctrm++;
      S = gdiv(S, gpow(eta0(gadd(gpowgs(v, m), ggrando(v, lR)), 0, prec), rm, prec));
    }
  }
  if (!gequal1(gtrunc(S))) return gen_0;
  /* Not an eta quotient */
  weight = gdivgs(vecsum(R), 2);
  if (k && !gequal(weight, k))
    pari_printf("Warning: eta quotient of incorrect weight\n");
  for (p2 = gen_0, m = 1; m <= N; ++m) p2 = gadd(p2, gmulsg(m, gel(R, m)));
  if (!gequalgs(p2, 24 * vS))
    pari_printf("Warning: eta quotient of incorrect valuation\n");
  M = cgetg(ctrm + 1, t_MAT); ctrm = 1;
  for (m = 1; m <= N; ++m)
    if (!gequal0(gel(R, m)))
      gel(M, ctrm++) = mkcol2(stoi(m), gel(R, m));
  return gerepileupto(ltop, gtrans(M));
}

GEN
sertoproduct(GEN S, long prec)
{
  pari_sp ltop = avma;
  GEN params, v, R;
  long lR, m;
  S = sernormalize(S, &params);
  v = gel(params, 1); lR = lg(S) - 2;
  R = cgetg(lR, t_VEC);
  for (m = 1; m < lR; m++)
  {
    GEN a = polcoeff0(S, m, -1); gel(R, m) = gneg(a);
    if (m < lR - 1)
      S = gmul(S, gpow(gadd(gsubsg(1, gpowgs(v, m)), ggrando(v, lR + 1)), a, prec));
  }
  return gerepilecopy(ltop, R);
}
