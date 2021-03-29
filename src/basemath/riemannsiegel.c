/* Copyright (C) 2020  The PARI group.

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
/*                        Riemann--Siegel                          */
/*******************************************************************/

static GEN
smallfact(long n, long sq, GEN V)
{
  GEN M, P, E, S;
  long lfa, p, q, i;

  if (n == 1) return gen_1;
  M = factoru(n); P = gel(M, 1); E = gel(M, 2);
  lfa = lg(P) - 1; p = P[lfa];
  if (p > sq || E[vecsmall_indexmax(E)] > 1) return NULL;
  q = n / p;
  if (q <= sq) S = gmul(gel(V, q), gel(V, p));
  else { S = gen_1; for (i = 1; i <= lfa; i++) S = gmul(S, gel(V, P[i])); }
  return S;
}

/* sum_{1<=n<=N} n^s */

static GEN
parsump_i(GEN F, GEN CC, long q)
{
  GEN c;
  switch (q)
  {
    case 1: c = gen_1; break;
    case 2: c = gel(CC, 4); break;
    case 3: c = gel(CC, 5); break;
    case 4: case 5: c = gel(CC, 6); break;
    default: c = gadd(gel(F, usqrt(q)), gmul(gel(CC, 1), gel(F, usqrt(q >> 1))));
      c = gadd(c, gmul(gel(CC, 2), gel(F, usqrt(q / 3))));
      c = gadd(c, gmul(gel(CC, 3), gel(F, usqrt(q / 6)))); break;
  }
  return c;
}

GEN
parsump(GEN m, GEN V, GEN F, GEN CC, GEN sm)
{
  long N = sm[1], sq = sm[2], d = 6 * itou(m) + 1;
  GEN tmp = smallfact(d, sq, V), S = gen_0;
  if (tmp) S = gmul(parsump_i(F, CC, N / d), tmp);
  d += 4;
  if (d <= N)
  {
    tmp = smallfact(d, sq, V);
    if (tmp) S = gadd(S, gmul(parsump_i(F, CC, N / d), tmp));
  }
  return S;
}

GEN
parsumprimeWboth(GEN gk, GEN s, GEN W1, GEN W2, GEN DNsqprec)
{
  GEN T1, T2 = gen_0, tmp;
  forprime_t iter;
  long k = itou(gk), D = DNsqprec[1], N = DNsqprec[2], sq = DNsqprec[3], pprec;
  long STEP = DNsqprec[4], prec = DNsqprec[5], p, fl = !gequal0(W2);
  T1 = real_0(prec); if (fl) T2 = real_0(prec);
  pprec = 1; tmp = gen_1;
  u_forprime_init(&iter, k * STEP + sq + 1, minss(N, (k + 1) * STEP + sq));
  while ((p = u_forprime_next(&iter)))
  {
    long Np = N / p, ks = kross(D, p);
    GEN pp = sstoQ(p, pprec);
    tmp = gmul(tmp, gpow(pp, s, prec)); pprec = p;
    if (ks)
    {
      GEN pro = gmul(gel(W1, Np), tmp);
      T1 = ks > 0 ? gadd(T1, pro) : gsub(T1, pro);
      if (fl)
      {
        pro = gdiv(gel(W2, Np), gmulsg(p, gconj(tmp)));
        T2 = ks > 0 ? gadd(T2, pro) : gsub(T2, pro);
      }
    }
  }
  return gcopy(mkvec2(T1, T2));
}

static GEN
sumprimeWboth(long D, long N, long sq, GEN s, long fl, GEN W1, GEN W2, long prec)
{
  GEN S1 = real_0(prec), S2 = fl ? real_0(prec) : gen_0, p1;
  GEN RES = mkvec2(S1, S2);
  parfor_t iter;
  long m = itos(default0("nbthreads", NULL));
  long STEP = maxss(N / (4 * m), 1);
  parfor_init(&iter, gen_0, utoipos((N - 1) / STEP), strtoclosure("parsumprimeWboth", 4, s, W1, W2, mkvecsmall5(D, N, sq, STEP, prec)));
  while ((p1 = parfor_next(&iter))) RES = gadd(RES, gel(p1, 2));
  return RES;
}

static GEN
mydips(long D, long N, GEN s, long prec)
{
  return D == 1 ? dirpowerssum(N, s, prec) : dirpowerssum0(utoipos(N), s, strtoclosure("anon_0", 1, stoi(D)), prec);
}

GEN dirpowerssumquad(long D, ulong N, GEN s, long prec);

/* sum_{1<=n<=N} (D/n)n^s and sum_{1<=n<=N} (D/n)n^{-conj(s)-1} if "both" set,
   otherwise sum_{1<=n<=N} (D/n)n^s and itself. */
static GEN
sumpowersboth(long D, long N, GEN s, long both, long prec)
{
  pari_sp ltop = avma;
  long sq = usqrt(N), n, fl, ks;
  GEN V1 = cgetg(sq + 1, t_VEC), W1 = cgetg(sq + 1, t_VEC);
  GEN F1 = cgetg(sq + 1, t_VEC), V2 = gen_0, W2 = gen_0, F2 = gen_0;
  GEN c2, c3, c6, c12, c123, c1234, CC, tmp, RES;
  GEN c2N = gen_0, c3N = gen_0, c6N = gen_0, c12N = gen_0;
  GEN c123N = gen_0, c1234N = gen_0, CCN = gen_0, S1 = gen_0, S2 = gen_0;

  fl = both && gcmp(real_i(s), gneg(ghalf));
  if (!fl)
  {
    GEN tmp = dirpowerssumquad(D, N, s, prec);
    return mkvec2(tmp, tmp);
  }
  if (N <= 9)
  {
    GEN tmp = mydips(D, N, s, prec);
    if (fl) return mkvec2(tmp, mydips(D, N, gneg(gaddsg(1, gconj(s))), prec));
    else return mkvec2(tmp, tmp);
  }
  prec++;
  V1 = dirpowers(sq, s, prec);
  gel(W1, 1) = gen_1; gel(F1, 1) = gen_1;
  if (fl)
  {
    V2 = cgetg(sq + 1, t_VEC);
    W2 = cgetg(sq + 1, t_VEC); F2 = cgetg(sq + 1, t_VEC);
    gel(V2, 1) = gen_1; gel(W2, 1) = gen_1; gel(F2, 1) = gen_1;
  }
  for (n = 2; n <= sq; n++)
  {
    tmp = gel(V1, n); ks = kross(D, n);
    if (ks)
    {
      gel(W1, n) = ks > 0 ? gadd(gel(W1, n - 1), tmp) : gsub(gel(W1, n - 1), tmp);
      gel(F1, n) = gadd(gel(F1, n - 1), gsqr(tmp));
    }
    else { gel(W1, n) = gel(W1, n - 1); gel(F1, n) = gel(F1, n - 1); }
    if (fl)
    {
      tmp = ginv(gmulsg(n, gconj(tmp)));
      gel(V2, n) = tmp;
      if (ks)
      {
        gel(W2, n) = ks > 0 ? gadd(gel(W2, n - 1), tmp) : gsub(gel(W2, n - 1), tmp);
        gel(F2, n) = gadd(gel(F2, n - 1), gsqr(tmp));
      }
      else { gel(W2, n) = gel(W2, n - 1); gel(F2, n) = gel(F2, n - 1); }
    }
  }
  c2 = gmulsg(kross(D, 2), gel(V1, 2));
  c3 = gmulsg(kross(D, 3), gel(V1, 3)); c6 = gmul(c2, c3); c12 = gaddsg(1, c2);
  c123 = gadd(c12, c3); c1234 = gadd(gel(F1, 2), gadd(c2, c3));
  CC = mkvecn(6, c2, c3, c6, c12, c123, c1234);
  if (fl)
  {
    c2N = ginv(gmulsg(2, gconj(c2)));
    c3N = ginv(gmulsg(3, gconj(c3))); c6N = gmul(c2N, c3N);
    c12N =gaddsg(1, c2N); c123N = gadd(c12N, c3N);
    c1234N = gadd(gel(F2, 2), gadd(c2N, c3N));
    CCN = mkvecn(6, c2N, c3N, c6N, c12N, c123N, c1234N);
  }
  RES = sumprimeWboth(D, N, sq, s, fl, W1, W2, prec);
  S1 = gel(RES, 1); if (fl) S2 = gel(RES, 2);
  S1 = gadd(S1, parsum(gen_0, utoipos((N - 1) / 6), strtoclosure("parsump", 4, V1, F1, CC, mkvecsmall2(N, sq))));
  if (fl)
    S2 = gadd(S2, parsum(gen_0, utoipos((N - 1) / 6), strtoclosure("parsump", 4, V2, F2, CCN, mkvecsmall2(N, sq))));
  if (!fl) S2 = S1;
  return gerepilecopy(ltop, gprec_w(mkvec2(S1, S2), prec - 1));
}

GEN
sumpowers(long D, long N, GEN s, long prec)
{
  pari_sp ltop = avma;
  GEN tmp;
  tmp = sumpowersboth(D, N, s, 0, prec);
  return gerepilecopy(ltop, gel(tmp, 1));
}

/* New version, from master */

/* P = prime divisors of (squarefree) n, V[i] = i^s for i <= sq.
 * Return NULL if n is not sq-smooth, else n^s */
static GEN
smallfactnew(ulong n, GEN P, ulong sq, GEN V)
{
  long i, l;
  ulong p, m, o;
  GEN c;
  if (n <= sq) return gel(V,n);
  l = lg(P); m = p = uel(P, l-1); if (p > sq) return NULL;
  for (i = l-2; i > 1; i--, m = o) { p = uel(P,i); o = m*p; if (o > sq) break; }
  c = gel(V,m); n /= m; /* m <= sq, o = m * p > sq */
  if (n > sq) { c = gmul(c, gel(V,p)); n /= p; }
  return gmul(c, gel(V,n));
}
static GEN
Qtor(GEN x, long prec)
{ return typ(x) == t_FRAC? fractor(x, prec): x; }
/* does n^s require log(x) ? */
static long
get_needlog(GEN s)
{
  switch(typ(s))
  {
    case t_REAL: return 2; /* yes but not powcx */
    case t_COMPLEX: return 1; /* yes using powcx */
    default: return 0; /* no */
  }
}

GEN
parsumprimeWbothnew(GEN gk, GEN s, GEN W1, GEN W2, GEN DNsqprec)
{
  pari_sp av2;
  GEN S1, S2 = gen_0, logp;
  forprime_t T;
  long k = itou(gk), D = DNsqprec[1], N = DNsqprec[2], sq = DNsqprec[3], precp;
  long STEP = DNsqprec[4], prec0 = DNsqprec[5], prec1 = DNsqprec[6], p;
  long gp[] = {evaltyp(t_INT)|_evallg(3), evalsigne(1)|evallgefint(3),0};
  long needlog = get_needlog(s), fl = !gequal0(W2);

  precp = 0; logp = NULL; S1 = gen_0; if (fl) S2 = gen_0;
  u_forprime_init(&T, k * STEP + sq + 1, minss(N, (k + 1) * STEP + sq));
  av2 = avma;
  while ((p = u_forprime_next(&T)))
  {
    GEN u = gen_0;
    long ks = kross(D, p);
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
      if (ks)
        u = needlog == 1? powcx(gp, logp, s, prec0) : mpexp(gmul(s, logp));
    }
    else { if (ks) u = gpow(gp, s, prec0); }
    if (ks)
    {
      GEN pro;
      if (D != 1 && ks < 0) u = gneg(u); /* f(p) p^s */
      pro = gmul(gel(W1, N / p), u); S1 = gadd(S1, pro);
      if (fl) S2 = gadd(S2, gdiv(gel(W2, N / p), gmulsg(p, gconj(u))));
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

GEN
parsqfboth(GEN gk, GEN vZ, GEN vVQ, GEN vV, GEN P, GEN Nsqstep)
{
  pari_sp av2 = avma;
  GEN Z1 = gel(vZ, 1), Z2 = gel(vZ, 2), V1 = gel(vV, 1), V2 = gel(vV, 2);
  GEN VQ1 = gel(vVQ, 1), VQN, v, S1 = gen_0, S2 = gen_0;
  GEN Q1 = gel(VQ1, 1), Q2 = gel(VQ1, 2), Q3 = gel(VQ1, 3), Q6 = gel(VQ1, 4);
  GEN QN = gen_0, Q2N = gen_0, Q3N = gen_0, Q6N = gen_0;
  long k = itos(gk), N = Nsqstep[1], sq = Nsqstep[2], step = Nsqstep[3];
  long x1 = 1 + step * k, x2, j, lv, fl = !gcmp0(V2);
  ulong a, b, c, e, q;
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
      GEN t1 = smallfactnew(d, gel(v,j), sq, V1), t2 = gen_0, u1, u2 = gen_0;
      /* = d^s */
      if (!t1) continue;
      if (fl) t2 = ginv(gmulsg(d, gconj(t1)));
      /* S += d^s * Z[q] */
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
      S1 = gadd(S1, gmul(t1, u1)); if (fl) S2 = gadd(S2, gmul(t2, u2));
    }
  return gerepilecopy(av2, mkvec2(S1, S2));
}

GEN
dirpowerssumquad_i(long D, ulong N, GEN s, long both, long prec)
{
  const ulong step = 2048;
  pari_sp av = avma;
  GEN P, V1, W1, Q1, V2 = gen_0, W2 = gen_0, QN = gen_0, c2, c2N;
  GEN Q2, Q2N = gen_0, Q3, Q3N = gen_0, Q6, Q6N = gen_0;
  GEN S1, S2, RES, Z1, Z2 = gen_0, logp;
  long gp[] = {evaltyp(t_INT)|_evallg(3), evalsigne(1)|evallgefint(3),0};
  ulong a, b, c, e, q, n, sq, fl;
  long prec0, prec1, needlog;

  fl = both && gcmp(real_i(s), gneg(ghalf));
  if (!N) return gen_0;
  if (D != 1)
  {
    if (N < 49)
    {
      GEN tmp = mydips(D, N, s, prec);
      if (fl) return mkvec2(tmp, mydips(D, N, gneg(gaddsg(1, gconj(s))), prec));
      else return mkvec2(tmp, tmp);
    }
  }
  else if (N < 10000UL)
  {
    GEN vg = vecpowug(N, s, prec);
    long n;
    S1 = Qtor(RgV_sum(vg), prec);
    if (!fl) return gerepilecopy(av, mkvec2(S1, S1));
    for (n = 1; n <= N; n++)
      gel(vg, n) = ginv(gmulsg(n, gconj(gel(vg, n))));
    return gerepilecopy(av, mkvec2(S1, Qtor(RgV_sum(vg), prec)));
  }
  sq = usqrt(N);
  V1 = cgetg(sq+1, t_VEC); W1 = cgetg(sq+1, t_VEC); Q1 = cgetg(sq+1, t_VEC);
  if (fl)
  {
    V2 = cgetg(sq+1, t_VEC); W2 = cgetg(sq+1, t_VEC);
    QN = cgetg(sq+1, t_VEC);
  }
  prec1 = prec0 = prec + EXTRAPRECWORD;
  s = gprec_w(s, prec0);
  needlog = get_needlog(s);
  if (needlog == 1) prec1 = powcx_prec(log2((double)N), s, prec);
  gel(V1,1) = gel(W1,1) = gel(Q1,1) = gen_1;
  if (fl) { gel(V2,1) = gel(W2,1) = gel(QN,1) = gen_1; }
  if (!odd(D)) { c2 = c2N = gen_0; }
  else
  {
    c2 = gpow(gen_2, s, prec0); if (kross(D, 2) < 0) c2 = gneg(c2);
    c2N = ginv(gmul2n(gconj(c2), 1));
  }
  gel(V1,2) = c2; /* f(2) 2^s */
  gel(W1,2) = Qtor(gaddgs(c2, 1), prec0);
  gel(Q1,2) = Qtor(gaddgs(gsqr(c2), 1), prec0);
  if (fl)
  {
    gel(V2,2) = c2N; gel(W2,2) = Qtor(gaddgs(c2N, 1), prec0);
    gel(QN,2) = Qtor(gaddgs(gsqr(c2N), 1), prec0);
  }
  logp = NULL;
  for (n = 3; n <= sq; n++)
  {
    GEN u1 = gen_0, u2 = gen_0;
    long ks = kross(D, n);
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
        if (ks)
          u1 = needlog == 1? powcx(gp, logp, s, prec0) : mpexp(gmul(s, logp));
      }
      else { if (ks) u1 = gpow(gp, s, prec0); }
      if (ks < 0) u1 = gneg(u1); /* f(n) n^s */
      if (fl && ks) u2 = ginv(gmulsg(n, gconj(u1)));
    }
    else
    {
      u1 = gmul(c2, gel(V1, n >> 1));
      if (fl) u2 = gmul(c2N, gel(V2, n >> 1));
    }
    gel(V1,n) = u1; /* f(n) n^s */
    gel(W1,n) = gadd(gel(W1,n-1), gel(V1,n));       /* = sum_{i<=n} f(i)i^s */
    gel(Q1,n) = gadd(gel(Q1,n-1), gsqr(gel(V1,n))); /* = sum_{i<=n} f(i^2)i^2s */
    if (fl)
    {
      gel(V2,n) = u2;
      gel(W2,n) = gadd(gel(W2,n-1), gel(V2,n));
      gel(QN,n) = gadd(gel(QN,n-1), gsqr(gel(V2,n)));
    }
  }
  Q2 = RgV_Rg_mul(Q1, gel(V1,2));
  Q3 = RgV_Rg_mul(Q1, gel(V1,3));
  Q6 = RgV_Rg_mul(Q1, gel(V1,6));
  if (fl)
  {
    Q2N = RgV_Rg_mul(QN, gel(V2,2));
    Q3N = RgV_Rg_mul(QN, gel(V2,3));
    Q6N = RgV_Rg_mul(QN, gel(V2,6));
  }
  S1 = S2 = real_0(prec0); RES = mkvec2(S1, S2);
  {
    parfor_t iter;
    GEN p1;
    long m = itos(default0("nbthreads", NULL));
    long STEP = maxss(N / (4 * m), 1);
    parfor_init(&iter, gen_0, utoipos((N - 1) / STEP), strtoclosure("parsumprimeWbothnew", 4, s, W1, W2, mkvecsmalln(6, D, N, sq, STEP, prec0, prec1)));
    while ((p1 = parfor_next(&iter))) RES = gadd(RES, gel(p1, 2));
  }
  P = mkvecsmall2(2, 3);
  Z1 = cgetg(sq+1, t_VEC);
  /* a,b,c,e = sqrt(q), sqrt(q/2), sqrt(q/3), sqrt(q/6)
   * Z[q] = Q[a] + 2^s Q[b] + 3^s Q[c] + 6^s Q[e], with Q[0] = 0 */
  gel(Z1, 1) = gen_1;
  gel(Z1, 2) = gel(W1, 2);
  gel(Z1, 3) = gel(W1, 3);
  gel(Z1, 4) = gel(Z1, 5) = gel(W1,4);
  gel(Z1, 6) = gel(Z1, 7) = gadd(gel(W1,4), gel(V1,6));
  if (fl)
  {
    Z2 = cgetg(sq+1, t_VEC);
    gel(Z2, 1) = gen_1;
    gel(Z2, 2) = gel(W2, 2);
    gel(Z2, 3) = gel(W2, 3);
    gel(Z2, 4) = gel(Z2, 5) = gel(W2,4);
    gel(Z2, 6) = gel(Z2, 7) = gadd(gel(W2,4), gel(V2,6));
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
    parfor_t iter;
    GEN p1, vQ1 = mkvec4(Q1, Q2, Q3, Q6), vQ2 = gen_0;
    if (fl) vQ2 = mkvec4(QN, Q2N, Q3N, Q6N);
    parfor_init(&iter, gen_0, utoipos(maxss(0, (N - 1) / step - 1)), strtoclosure("parsqfboth", 5, mkvec2(Z1, Z2), mkvec2(vQ1, vQ2), mkvec2(V1, V2), P, mkvecsmall3(N, sq, step)));
    while ((p1 = parfor_next(&iter))) RES = gadd(RES, gel(p1, 2));
  }
  return gerepileupto(av, RES);
}

GEN
dirpowerssumquad(long D, ulong N, GEN s, long prec)
{
  pari_sp ltop = avma;
  return gerepilecopy(ltop, gel(dirpowerssumquad_i(D, N, s, 0, prec), 1));
}

static GEN
Maked(long K, GEN sig)
{
  GEN D = cgetg(K + 2, t_VEC), sig2 = gsubsg(1, gmul2n(sig, 1));
  long k;
  gel(D, 1) = mkvec(gen_1);
  for (k = 1; k <= K; k++)
  {
    long k3 = 3 * k, jlim = k3 >> 1, j;
    GEN Ds = cgetg(jlim + 2, t_VEC), tmp;
    GEN De = shallowconcat(zerovec(2), shallowconcat(gel(D, k), zerovec(1)));
    for (j = 0; j <= jlim; j++)
    {
      if ((j << 1) != k3)
      {
        long kj = 3 * k - (j << 1);
        tmp = gadd(gmul2n(gel(De, j + 3), -1), gmul(sig2, gel(De, j + 2)));
        tmp = gdivgs(gsub(tmp, gmulsg((kj << 1) * (kj + 1), gel(De, j + 1))), kj << 1);
      }
      else
      {
        GEN pr = gen_m1;
        long i;
        tmp = gen_0;
        for (i = 1; i <= j; i++)
        { pr = mulsi(2 - 4 * i, pr); tmp = gadd(tmp, gmul(pr, gel(Ds, j + 1 - i))); }
      }
      gel(Ds, j + 1) = tmp;
    }
    gel(D, k + 1) = Ds;
  }
  return D;
}

static long
FindK(GEN sig, GEN T, long bitprec)
{
  double A = log(1.73 * gtodouble(T)), Bp = bitprec * LOG2;
  return (((long)ceil(Bp / (A - log(Bp / A)))) << 1) + 1 + gexpo(sig);
}

static long
FindN(long K, long bitprec)
{
  double Bp = bitprec * LOG2, A;
  /*  return (long)ceil(Bp / (log(2 * Bp / (M_PI * K)) + 1)); */
  Bp += 3 * K * log(2 * Bp); A = log(0.2342 * Bp);
  return (long)ceil(Bp / (A - log(A)));
}

static GEN
Getc(long K, long bitprec)
{
  GEN PW, VE, V, C, E, c1, c2;
  long N = FindN(K, bitprec), j, prec, n;
  E = eulervec(N); C = cgetg(N + 2, t_VEC);
  prec = nbits2prec(bitprec + (long)ceil(3.6 * N) + 32);
  /*  prec = nbits2prec(bitprec + (long)ceil(3.303 * N) + 32); */
  c1 = mkcomplex(gen_0, negr(gmul2n(gsqrt(gen_2, prec), -1)));
  c2 = gmul2n(gexp(gmulsg(3, PiI2n(-3, prec)), prec), -1);
  V = cgetg(2 * N + 2, t_VEC); gel(V, 2 * N + 1) = ginv(mpfactr(2 * N, prec));
  for (j = 2 * N; j >= 1; j--) gel(V, j) = mulsr(j, gel(V, j + 1));
  VE = cgetg(N + 2, t_VEC);
  for (n = 1; n <= N + 1; n++)
    gel(VE, n) = gmul2n(gmul(gel(E, n), gel(V, 2 * n - 1)), 2 * (n - 1));
  PW = gpowers(PiI2n(-1, prec), 2 * N);
  for (n = 0; n <= N; n++)
  {
    GEN S1 = gen_0, S2 = gen_0;
    long j;
    for (j = 0; j <= n; j++)
    {
      S1 = gadd(S1, gmul(gel(V, 2 * j + 1), gel(VE, n - j + 1)));
      S2 = gadd(S2, gmul(gmul(gel(V, n - j + 1), gel(VE, j + 1)), gel(PW, n + j + 1)));
    }
    gel(C, n + 1) = gadd(gmul(gel(PW, 2 * n + 1), gmul(c1, S1)), gmul(c2, S2));
  }
  return mkvec2(bitprecision0(C, bitprec + 32), PW);
}

static GEN
mygmulsg(long a, GEN b)
{ return a ? gmulsg(a, b) : gen_0; }

static GEN
GetD(GEN p, long K, long bitprec)
{
  GEN CPW = Getc(K, bitprec), C = gel(CPW, 1), PW = gel(CPW, 2), Vp;
  GEN Vcp, res;
  long lC = lg(C) - 2, M = 3 * K, j, n;
  res = cgetg(M + 2, t_VEC);
  Vp = gpowers(gsqr(p), lC); Vcp = cgetg(lC + 2, t_VEC);
  for (n = 1; n <= lC + 1; n++) gel(Vcp, n) = gmul(gel(Vp, n), gel(C, n));
  for (j = 0; j <= M; j++)
  {
    gel(res, j + 1) = vecsum(Vcp);
    if (j < M)
      for (n = 1; n <= lC + 1; n++)
        gel(Vcp, n) = gdiv(mygmulsg(2 * n - 2 - j, gel(Vcp, n)), p);
  }
  return mkvec2(res, PW);
}

/* R(s) and R(1-conj(s)) */
static GEN
RiemannSiegel(GEN s, long bitprec)
{
  GEN sig = real_i(s), T = imag_i(s), D1, D2, S1 = gen_0, S2 = gen_0;
  GEN PW, VD, TE, U, a, p, bvec, VDPW, T2PI;
  long K1, K2 = 0, k, N, fl, prec = nbits2prec(bitprec);
  fl = gcmp(sig, ghalf);
  if (fl < 0) sig = gsubsg(1, sig);
  K1 = FindK(sig, T, bitprec); if (fl) K2 = FindK(gsubsg(1, sig), T, bitprec);
  T2PI = gdiv(T, Pi2n(1, prec)); a = gsqrt(T2PI, prec);
  N = itos(gfloor(a)); p = gsubsg(1 + 2 * N, gmul2n(a, 1)); prec++;
  bvec = gpowers(ginv(gmul(gsqr(mppi(prec)), a)), K1);
  VDPW = GetD(p, K1, bitprec); VD = gel(VDPW, 1); PW = gel(VDPW, 2);
  D1 = Maked(K1, sig); if (fl) D2 = Maked(K2, gsubsg(1, sig));
  for (k = 0; k <= K1; k++)
  {
    GEN T1 = gen_0, T2 = gen_0;
    long j;
    for (j = 0; j <= (3 * k) >> 1; j++)
    {
      GEN tmp = gmul(gmul(gel(PW, j + 1), gmael(D1, k + 1, j + 1)), gel(VD, 3 * k - 2 * j + 1));
      T1 = odd(j) ? gsub(T1, tmp) : gadd(T1, tmp);
    }
    S1 = gadd(S1, gmul(gel(bvec, k + 1), T1));
    if (fl && k <= K2)
    {
      for (j = 0; j <= (3 * k) >> 1; j++)
      {
        GEN tmp = gmul(gmul(gel(PW, j + 1), gmael(D2, k + 1, j + 1)), gel(VD, 3 * k - 2 * j + 1));
        T2 = odd(j) ? gsub(T2, tmp) : gadd(T2, tmp);
      }
      S2 = gadd(S2, gmul(gel(bvec, k + 1), T2));
    }
  }
  TE = gsub(gmul(T2PI, gsubgs(glog(T2PI, prec), 1)), sstoQ(1, 8));
  U = gexp(mkcomplex(gen_0, gneg(gmul(mppi(prec), TE))), prec);
  S1 = gmul(gmul(S1, U), gpow(a, gneg(sig), prec));
  if (fl) S2 = gmul(gmul(S2, U), gpow(a, gsubgs(sig, 1), prec));
  if (!odd(N)) { S1 = gneg(S1); if (fl) S2 = gneg(S2); }
  if (fl < 0) { GEN S3 = S1; S1 = S2; S2 = S3; }
  if (!fl) S2 = S1;
  return gprec_w(gadd(mkvec2(S1, S2), sumpowersboth(1, N, gneg(s), 1, prec - 1)), nbits2prec(bitprec));
}

static GEN
Getchis(GEN s, long bitprec)
{
  double T = gtodouble(imag_i(s));
  long prec = nbits2prec(bitprec + (long)(log(T * (log(T) - 1)) / LOG2));
  GEN S = gsub(glngamma(gmul2n(gsubsg(1, s), -1), prec), glngamma(gmul2n(s, -1), prec));
  S = gadd(S, gmul(gsub(s, ghalf), glog(mppi(prec), prec)));
  return gexp(S, prec);
}

GEN
zetaRS(GEN s, long bitprec)
{
  pari_sp ltop = avma;
  GEN chis, sig, T, z, z1, z2;
  long conj, swi = 0, prec = nbits2prec(bitprec), ts = typ(s);

  sig = real_i(s); T = imag_i(s); conj = gsigne(T) < 0;
  if (!is_real_t(ts) && ts != t_COMPLEX) return gzeta(s, prec);
  if (gcmpgs(gabs(T, prec), 5 * bitprec) < 0)
    return gzeta(s, nbits2prec(bitprec));
  if (conj) { s = gconj(s); T = gneg(T); }
  chis = Getchis(s, bitprec);
  if (gcmp(sig, ghalf) < 0)
  { s = gsubsg(1, gconj(s)); swi = 1; }
  z = RiemannSiegel(s, bitprec);
  if (swi) { z1 = gel(z, 2); z2 = gel(z, 1); }
  else { z1 = gel(z, 1); z2 = gel(z, 2); }
  z = gadd(z1, gmul(chis, gconj(z2)));
  if (conj) z = gconj(z);
  return gerepileupto(ltop, z);
}

/********************************************************************/
/*        Riemann-Siegel for Dirichlet L-functions                  */
/********************************************************************/

/* For now quadratic character, but trivial to change for general. */
/* Heuristic: increase in lim and working accuracy NEWB */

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
mygauss(long D, long k, GEN vm, long prec)
{
  GEN R = gen_0;
  long m = labs(D), n;
  for (n = 1; n <= m; n++)
  {
    long g = kross(D, n);
    if (g)
    {
      GEN tmp = gel(vm, smodss(n*(n-k),2*m) + 1);
      R = g > 0 ? gadd(R, tmp) : gsub(R, tmp);
    }
  }
  return gmul(gexp(gdivgs(gmulsg(k*k, PiI2n(0, prec)), 8*m), prec), R);
  return gexpo(R) < -30 ? gen_0 : R;
}

GEN
anon_0(GEN n, GEN D)
{ return stoi(kronecker(D, n)); }

GEN
anon_1(GEN gn, GEN u, GEN DNP)
{
  GEN tmp;
  long D = DNP[1], m = labs(D), N = DNP[2], n = itos(gn), prec = DNP[3];
  long g = kross(D, n);
  if (!g) return gen_0;
  tmp = gexp(gmul(gdivgs(PiI2(prec), m), gsub(gsqr(gsubgs(u, N + n)), sstoQ(n*n, 2))), prec);
  return g > 0 ? tmp : gneg(tmp);
}

GEN
anon_2(GEN gj, GEN u, GEN vm, GEN DKP)
{
  GEN g, tmp;
  long D = DKP[1], m = labs(D), kinit = DKP[2], j = itos(gj), prec = DKP[3];
  long k = kinit + 2*j - 2;
  g = mygauss(D, k, vm, prec);
  if (!g) return gen_0;
  tmp = gmul(gdivgs(gmulsg(kinit, mppi(prec)), m), gsub(u, sstoQ(k, 4)));
  return gmul(g, cot4(tmp, k, m, prec));
}

GEN
anon_3(GEN gr, GEN vsq, GEN pol)
{
  long r = itos(gr);
  return gmul(gel(vsq,r),gmul(polcoeff0(pol,r-1,-1), mpfact(r-1)));
}

GEN
anon_4(GEN gr, GEN scalz)
{
  long r = itos(gr);
  return gsubst(polhermite(r-1, -1), 0, scalz);
}

static GEN
RS(long D, GEN s, long bitprec)
{
  GEN sig, t, a, u, m2pi, S1, S2, T1, T2, F2, F3, pol;
  GEN G, vecpk, scal, vecco, vecher, vt1, vt2, vsq, vm, zx;
  GEN mtsur2pi, tmp, q, scalz;
  long NEWB, m = labs(D), N, ekeep, lim, kinit, ef2, j, k;
  long prec, precinit = nbits2prec(bitprec + 32);
  double dlim;
  dlim = 2*bitprec*log(2.)/log(gtodouble(imag_i(s))/(2*M_PI*m));
  dlim += dlim > 6 ? 3*log(dlim) : 1;
  lim = (long)ceil(dlim);
  NEWB = bitprec + 32 + (long)ceil(3*dlim*log(dlim));
  prec = nbits2prec(NEWB);
  s = bitprecision0(s, NEWB); sig = real_i(s); t = imag_i(s);
  m2pi = mulsr(m, Pi2n(1, prec));
  a = gsqrt(gdiv(t, m2pi), prec); N = m * itos(gfloor(a));
  u = gmulsg(m, gadd(gadd(a, pol_x(0)), zeroser(0, 3*lim + 1)));
  S1 = dirpowerssumquad(D, N, gneg(s), precinit);
  mtsur2pi = gdiv(gmulsg(m, t), Pi2n(1, prec));
  F2 = gexp(gmul2n(gsub(mkcomplex(gen_0,t), gmul(s, glog(mtsur2pi, prec))), -1), prec);
  F3 = gexp(gneg(gmul(PiI2n(2, prec), u)), prec);
  F3 = ginv(m&1L? gaddsg(1, F3):gsubsg(1, F3));
  if (N&1L) F3 = gneg(F3);
  vt1 = parvector(m, strtoclosure("anon_1", 2, u, mkvecsmall3(D, N, prec)));
  T1 = gmul(F3, vecsum(vt1));
  kinit = m&1L ? 1 : 2;
  vm = grootsof1(2*m, prec);
  vt2 = parvector(m, strtoclosure("anon_2", 3, u, vm, mkvecsmall3(D, kinit, prec)));
  T2 = gdivgs(gmul(vecsum(vt2), gen_I()), 8*m);
  pol = gadd(T1, T2);
  zx = gneg(gmul(pol_x(0), pol_x(2))); tmp = zeroser(0, lim + 3);
  q = gsqr(zx);
  for (j = 3; j <= lim + 2; j++)
  { q = gmul(q, zx); tmp = gadd(tmp, gdivgs(q, j)); }
  tmp = gmul(gadd(sig, gdiv(gmul(m2pi, gen_I()), gsqr(pol_x(0)))), tmp);
  tmp = gadd(tmp, gmul(sig, gadd(zx, gmul2n(gsqr(zx), -1))));
  G = gexp(tmp, prec); vecpk = gtovec(G);
  S2 = gen_0;
  scal = gmul(mkcomplex(gen_1, gen_m1), gsqrt(gmul2n(m2pi, -1), prec));
  vsq = gpowers(ginv(scal), 3*lim);
  vecco = parvector(3*lim + 1, strtoclosure("anon_3", 2, vsq, pol));
  scalz = gmul(scal, pol_x(2));
  vecher = parvector(3*lim + 1, strtoclosure("anon_4", 1, scalz));
  ekeep = 1000*bitprec; ef2 = bitprec + gexpo(F2);
  for (k = 0; k < lim; k++)
  {
    GEN pk = gel(vecpk, k + 1), Ck = gen_0, Ckdiv;
    long e;
    for (j = 0; j <= (3*k) >> 1; j++)
    {
      long jc = 3*k - 2*j;
      GEN djk = gmul(polcoeff0(pk, jc, -1), gmul2n(gel(vsq, jc+1), -jc));
      Ck = gadd(Ck, gmul(djk, gel(vecco, jc+1)));
      pk = gsub(pk, gmul(djk, gel(vecher, jc+1)));
    }
    Ckdiv = gdiv(Ck, gpowgs(a, k));
    e = gexpo(Ckdiv) + ef2;
    if ((k >= 3 && e > ekeep) || e < -5)
    {
      if (ekeep > 3*bitprec >> 2)
      {
        pari_printf("%ld bits lost\n", ekeep);
        pari_err(e_MISC, "imag(s) too small for Riemann-Siegel");
      }
      if (ekeep > 5)
        pari_printf("warning 1: %ld bits lost", ekeep);
      break;
    }
    else ekeep = e;
    S2 = gadd(S2, Ckdiv);
    if (k == lim - 1)
    {
      if (ekeep > 5)
        pari_printf("warning 2: %ld bits lost", ekeep);
    }
  }
  return gadd(S1, gmul(F2, S2));
}

static GEN
gafac(GEN s, long m, long e, long prec)
{
  GEN tmp = gpow(gdivsg(m, mppi(prec)), gmul2n(s, -1), prec);
  return gmul(tmp, ggamma(gmul2n(gaddgs(s, e), -1), prec));
}

GEN
lfunRS(long D, GEN s, long lambda, long bitprec)
{
  pari_sp ltop = avma;
  long m = labs(D), e = D > 0 ? 0 : 1, prec = nbits2prec(bitprec);
  GEN R, RC, fa, gas;
  gas = gafac(s, m, e, prec);
  fa = gdiv(gafac(gsubsg(1, s), m, e, prec), gas);
  R = RS(D, s, bitprec);
  RC = gequal(real_i(s), ghalf) ? R : RS(D, gsubsg(1, gconj(s)), bitprec);
  R = gadd(R, gmul(fa, gconj(RC)));
  if (lambda) R = gmul(R, gas);
  return gerepileupto(ltop, R);
}

/********************************************************************/
/*                         Utility Functions                        */
/********************************************************************/

GEN
zetahardyRS(GEN tau, long bitprec)
{
  pari_sp ltop = avma;
  long prec = nbits2prec(bitprec);
  GEN s, tmp, tmp0, tmp1, tmp2, E, pi = mppi(prec);
  if (!gequal0(imag_i(tau)))
    pari_err_DOMAIN("zetaRShardy", "Im(tau)", "!=", gen_0, tau);
  s = gequal0(tau) ? ghalf : mkcomplex(ghalf, tau);
  tmp = zetaRS(s, bitprec);
  tmp1 = gexp(gmul(gmul2n(tau, -1), gatan(gmul2n(tau, 1), prec)), prec);
  tmp0 = gpow(pi, gneg(gmul2n(s, -1)), prec);
  E = gpow(gnorm(s), ginv(stoi(8)), prec);
  tmp2 = gmul(ggamma(gmul2n(s, -1), prec), E);
  return gerepileupto(ltop, greal(gmul(gmul(gmul(tmp2, tmp1), tmp0), tmp)));
}

static GEN
wrap_hardy(void * _cargs, GEN t)
{
  return zetahardyRS(t, itos(gel((GEN) _cargs, 1)));
}

/* Search and store zeros of Hardy Z-function on critical line,
* Im(z) in range = [T,Tmax]. For each t, assume there is at most a
* single zero in [t, t + gap] */
static GEN
zetazeros_i(GEN range, long divz, long bitprec)
{
  pari_sp ltop = avma;
  GEN T, Tmax, T0, w, num;
  long tr = typ(range), s, prec = nbits2prec(bitprec);
  if (is_real_t(tr)) { T = gen_0; Tmax = range; }
  else
  {
    if ((tr != t_VEC && tr != t_COL) || lg(range) != 3)
      pari_err_TYPE("zetazeros", range);
    T = gel(range, 1); Tmax = gel(range, 2);
    if (!is_real_t(typ(T)) || !is_real_t(typ(Tmax)))
      pari_err_TYPE("zetazeros", range);
  }
  if (gcmp(Tmax, T) < 0) return cgetg(1, t_VEC);
  if (gsigne(T) < 0) pari_err(e_MISC, "range must be nonnegative");
  T = gmax(T, stoi(14));
  s = gsigne(zetahardyRS(T, bitprec));
  w = listinit(gtolist(cgetg(1, t_VEC)));
  T0 = T;
  if (!divz) divz = 8;
  num = divrs(Pi2n(1, prec), divz);
  while (gcmp(T, Tmax) < 0)
  {
    GEN gap = gdiv(num, glog(T, prec));
    T = gmin(gadd(T, gap), Tmax);
    if (s == gsigne(zetahardyRS(T, bitprec))) continue;
    listput0(w, zbrent(mkvecs(bitprec), wrap_hardy, T0, T, prec), 0);
    s = -s; T0 = T;
  }
  return gerepileupto(ltop, gtovec(w));
}

/* Given an imaginary part of a zero z obtained at low accuracy,
   refine it to given bit accuracy using Newton */

GEN
zetahardyRSderiv(GEN z, long bitprec)
{
  pari_sp ltop = avma;
  GEN eps = gpowgs(gen_2, -(bitprec >> 1)), tmp;
  long B = (3 * bitprec) >> 1, prec = nbits2prec(B);
  z = gprec_w(z, prec);
  tmp = gmul2n(gsub(zetahardyRS(gadd(z, eps), B), zetahardyRS(gsub(z, eps), B)), (bitprec >> 1) - 1);
  return gerepileupto(ltop, tmp);
}

GEN
zetahardyRSderiv2(GEN z, long bitprec)
{
  pari_sp ltop = avma;
  GEN eps = gpowgs(gen_2, -(bitprec >> 1)), tmp;
  long B = bitprec << 1, prec = nbits2prec(B);
  z = gprec_w(z, prec);
  tmp = gmul2n(gsub(gadd(zetahardyRS(gadd(z, eps), B), zetahardyRS(gsub(z, eps), B)), gmul2n(zetahardyRS(z, B), 1)), bitprec);
  return gerepileupto(ltop, tmp);
}

GEN
zetazerorefine(GEN z, long bitprec)
{
  pari_sp ltop = avma;
  GEN z0;
  long e0, e1, e2, e, n, c, j;
  z0 = bitprecision0(z, 128);
  e0 = gexpo(zetahardyRS(z0, 128)); e1 = gexpo(zetahardyRSderiv(z0, 128));
  e2 = gexpo(zetahardyRSderiv2(z0, 128));
  e = maxss(e2 - e1, 0);
  e2 = minss(e1 - e0, 128) - e;
  if (e2 <= 0)
    pari_err(e_MISC, "insufficient accuracy in zetazerorefine");
  n = 1 + expu((bitprec + 64 - e) / e2);
  c = 1 + e + ((bitprec - e) >> n);
  for (j = 1; j <= n; j++)
  {
    c = 2 * c - e; z = bitprecision0(z, c);
    z = gsub(z, gdiv(zetahardyRS(z, c), zetahardyRSderiv(z, c)));
  }
  return gerepileupto(ltop, bitprecision0(z, bitprec));
}

GEN
zetazeros(GEN range, long divz, long bitprec)
{
  pari_sp ltop = avma;
  GEN V = zetazeros_i(range, divz, 128), W;
  long i, lv = lg(V);
  if (bitprec <= 128) return V;
  W = cgetg(lv, t_VEC);
  for (i = 1; i < lv; i++)
    gel(W, i) = zetazerorefine(gel(V, i), bitprec);
  return gerepileupto(ltop, W);
}

GEN
zetazeronext(GEN T, long divz, long all, long bitprec)
{
  pari_sp ltop = avma;
  GEN gap, V, R;
  long prec = nbits2prec(bitprec);
  if (!is_real_t(typ(T)) || gsigne(T) < 0)
    pari_err_TYPE("zetazeronext", T);
  T = gmax(T, stoi(14));
  gap = gdiv(Pi2n(1, prec), glog(gdiv(T, Pi2n(1, prec)), prec));
  V = cgetg(1, t_VEC);
  while (lg(V) == 1)
  {
    GEN Tmax = gadd(T, gap);
    V = zetazeros_i(mkvec2(T, Tmax), divz, 128);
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
        gel(R, i) = zetazerorefine(gel(V, i), bitprec);
    }
  }
  else
  {
    R = gel(V, 1);
    if (bitprec > 128) R = zetazerorefine(R, bitprec);
  }
  return gerepilecopy(ltop, R);
}

