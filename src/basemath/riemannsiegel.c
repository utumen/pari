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
  return (((long)ceil(Bp / (A - log(Bp / A)))) << 1) + 1 + maxss(gexpo(sig), 0);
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
  VDPW = GetD(p, K1, bitprec+32); VD = gel(VDPW, 1); PW = gel(VDPW, 2);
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
  return gprec_w(gadd(mkvec2(S1, S2), dirpowerssumfun(NULL, N, gneg(s), 1, 1, prec - 1)), nbits2prec(bitprec));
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

GEN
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

GEN
mygauss(long D, long k, GEN vm, long prec)
{
  GEN R = gen_0;
  long m = labs(D), m16 = m << 4, n;
  for (n = 1; n <= m; n++)
  {
    long g = kross(D, n);
    if (g)
    {
      GEN tmp = gel(vm, smodss(n*(n-k)<<3, m16) + 1);
      R = g > 0 ? gadd(R, tmp) : gsub(R, tmp);
    }
  }
  R = gmul(gel(vm, (k*k) % m16 + 1), R);
  return gexpo(R) < -30 ? gen_0 : R;
}

GEN
mygaussgen(GEN C, long k, GEN vm, long prec)
{
  GEN R = gen_0;
  long m = mymodulus(C), m16 = m << 4, n;
  for (n = 1; n <= m; n++)
  {
    GEN g = mycall(C, n, prec);
    if (!gequal0(g))
    {
      GEN tmp = gel(vm, smodss(n*(n-k)<<3, m16) + 1);
      R = gadd(R, gmul(g, R));
    }
  }
  R = gmul(gel(vm, (k*k) % m16 + 1), R);
  return gexpo(R) < -30 ? gen_0 : R;
}

GEN
_T1_worker(GEN gn, GEN u, GEN DNP)
{
  GEN tmp;
  long D = DNP[1], m = labs(D), N = DNP[2], n = itos(gn), prec = DNP[3];
  long g = kross(D, n);
  if (!g) return gen_0;
  tmp = gexp(gmul(gdivgs(PiI2(prec), m), gsub(gsqr(gsubgs(u, N + n)), sstoQ(n*n, 2))), prec);
  return g > 0 ? tmp : gneg(tmp);
}

GEN
_T1gen_worker(GEN gn, GEN u, GEN C, GEN NP)
{
  GEN tmp;
  long m = mymodulus(C), N = NP[1], n = itos(gn), prec = NP[2];
  GEN g = mycall(C, n, prec);
  if (gequal0(g)) return gen_0;
  tmp = gexp(gmul(gdivgs(PiI2(prec), m), gsub(gsqr(gsubgs(u, N + n)), sstoQ(n*n, 2))), prec);
  return gmul(g, tmp);
}

GEN
_T2_worker(GEN gj, GEN u, GEN vm, GEN DKP)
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
_T2gen_worker(GEN gj, GEN u, GEN vm, GEN C, GEN KP)
{
  GEN g, tmp;
  long m = mymodulus(C), kinit = DKP[1], j = itos(gj), prec = DKP[2];
  long k = kinit + 2*j - 2;
  g = mygaussgen(C, k, vm, prec);
  if (gequal0(g)) return gen_0;
  tmp = gmul(gdivgs(gmulsg(kinit, mppi(prec)), m), gsub(u, sstoQ(k, 4)));
  return gmul(g, cot4(tmp, k, m, prec));
}

GEN
_hermite_worker(GEN gr, GEN vsq, GEN scal, GEN pol)
{
  long r = itos(gr);
  GEN tmp1 = gmul(gel(vsq,r),gmul(polcoeff0(pol,r-1,-1),mpfact(r-1)));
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
  long ef2 = bitprec + gexpo(F2), emin, k;
  vck = parvector(lim, strtoclosure("_Ck_worker", 4, vecpk, vsq, veccoher, veca));
  emin = -bitprec;
  for (k = lim - 2; k <= lim; k++)
    emin = maxss(emin, gexpo(gel(vck, k)) + ef2);
  if (emin > 5)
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
RiemannSiegelchar(long D, GEN s, long WARN, long bitprec)
{
  GEN sig = real_i(s), t, a, u, m2pi, S1, T1, T2, F2, F3, pol;
  GEN G, vecpk, scal, veccoher, vsq, vm, zx;
  GEN mtsur2pi, tmp, tmp0, q, veca;
  GEN sN = gen_0, sigN = gen_0, S1N = gen_0, F2N = gen_0;
  GEN GN = gen_0, vecpkN = gen_0;
  long NEWB = bitprec, m = labs(D), N, lim, kinit, j, extmp, BDEN, ct;
  long prec, precinit = nbits2prec(bitprec + 32), fl = gcmp(sig, ghalf);
  long emin, eminnew, eminnew2;
  double isq = gtodouble(imag_i(s))/(2*M_PI*m), ls = 2*log(2.)/log(isq);
  double dlim = 1 + ceil(ls*NEWB);
  lim = maxss(3, (long)ceil(dlim));
  if (m > 10)
  { long sq = itou(sqrtint(stoi(m))); lim += (sq * lim) / (bitprec - sq) + 1; }
  lim += 3;
  NEWB += 32 + (long)ceil(6.*lim*log(lim)); prec = nbits2prec(NEWB);
  emin = bitprec; ct = 0;
  while(ct < 7)
  {
    tmp = gmulsg(2*m, gsub(gsqrt(gdiv(imag_i(s), gmulsg(2*m, mppi(prec))), prec), sstoQ(1, 4)));
    tmp = gsub(tmp, ground(tmp)); extmp = gexpo(tmp);
    BDEN = bitprec + extmp;
    if (12 * BDEN < bitprec)
      pari_err(e_MISC, "Riemann--Siegel too close to a singular value");
    NEWB -= lim * extmp; NEWB = (NEWB * bitprec) / BDEN;
    prec = nbits2prec(NEWB);
    s = bitprecision0(s, NEWB); sig = real_i(s); t = imag_i(s);
    if (fl < 0) sig = gsubsg(1, sig);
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
    T1 = gmul(F3, vecsum(parvector(m, strtoclosure("_T1_worker", 2, u, mkvecsmall3(D, N, prec)))));
    kinit = m&1L ? 1 : 2;
    vm = grootsof1(16*m, prec);
    T2 = gmul(gdivgs(gen_I(), 8*m), vecsum(parvector(m, strtoclosure("_T2_worker", 3, u, vm, mkvecsmall3(D, kinit, prec)))));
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
    scal = gmul(mkcomplex(gen_1, gen_m1), gsqrt(gmul2n(m2pi, -1), prec));
    vsq = gpowers(ginv(scal), 3*lim);
    veccoher = parvector(3*lim + 1, strtoclosure("_hermite_worker", 3, vsq, scal, pol));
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
        if(WARN) pari_warn(warner, "increasing NEWB, NEWB = %ld", NEWB);
      }
      else
      {
        lim += 5;
        if(WARN) pari_warn(warner, "increasing lim, lim = %ld", lim);
        NEWB = bitprec + 32 + (long)ceil(6.*lim*log(lim));
        prec = nbits2prec(NEWB); emin = bitprec; ct = 0;
      }
    }
  }
  if (ct >= 7) pari_err(e_MISC, "unable to apply Riemann-Siegel in lfunRS");
  if (fl < 0) { GEN S3 = S1; S1 = S1N; S1N = S3; }
  return gadd(mkvec2(S1, S1N), dirpowerssumfun(stoi(D), N, gneg(s), 1, 1, precinit));
}

static GEN
RiemannSiegelgen(GEN C, GEN s, long WARN, long bitprec)
{
  GEN sig = real_i(s), t, a, u, m2pi, S1, T1, T2, F2, F3, pol;
  GEN G, vecpk, scal, veccoher, vsq, vm, zx;
  GEN mtsur2pi, tmp, tmp0, q, veca;
  GEN sN = gen_0, sigN = gen_0, S1N = gen_0, F2N = gen_0;
  GEN GN = gen_0, vecpkN = gen_0;
  long NEWB = bitprec, m = mymodulus(C), N, lim, kinit, j, extmp, BDEN, ct;
  long prec, precinit = nbits2prec(bitprec + 32), fl = gcmp(sig, ghalf);
  long emin, eminnew, eminnew2;
  double isq = gtodouble(imag_i(s))/(2*M_PI*m), ls = 2*log(2.)/log(isq);
  double dlim = 1 + ceil(ls*NEWB);
  lim = maxss(3, (long)ceil(dlim));
  if (m > 10)
  { long sq = itou(sqrtint(stoi(m))); lim += (sq * lim) / (bitprec - sq) + 1; }
  lim += 3;
  NEWB += 32 + (long)ceil(6.*lim*log(lim)); prec = nbits2prec(NEWB);
  emin = bitprec; ct = 0;
  while(ct < 7)
  {
    tmp = gmulsg(2*m, gsub(gsqrt(gdiv(imag_i(s), gmulsg(2*m, mppi(prec))), prec), sstoQ(1, 4)));
    tmp = gsub(tmp, ground(tmp)); extmp = gexpo(tmp);
    BDEN = bitprec + extmp;
    if (12 * BDEN < bitprec)
      pari_err(e_MISC, "Riemann--Siegel too close to a singular value");
    NEWB -= lim * extmp; NEWB = (NEWB * bitprec) / BDEN;
    prec = nbits2prec(NEWB);
    s = bitprecision0(s, NEWB); sig = real_i(s); t = imag_i(s);
    if (fl < 0) sig = gsubsg(1, sig);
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
    T1 = gmul(F3, vecsum(parvector(m, strtoclosure("_T1gen_worker", 3, u, C, mkvecsmall2(N, prec)))));
    kinit = m&1L ? 1 : 2;
    vm = grootsof1(16*m, prec);
    T2 = gmul(gdivgs(gen_I(), 8*m), vecsum(parvector(m, strtoclosure("_T2gen_worker", 4, u, vm, C, mkvecsmall2(kinit, prec)))));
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
    scal = gmul(mkcomplex(gen_1, gen_m1), gsqrt(gmul2n(m2pi, -1), prec));
    vsq = gpowers(ginv(scal), 3*lim);
    veccoher = parvector(3*lim + 1, strtoclosure("_hermite_worker", 3, vsq, scal, pol));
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
        if(WARN) pari_warn(warner, "increasing NEWB, NEWB = %ld", NEWB);
      }
      else
      {
        lim += 5;
        if(WARN) pari_warn(warner, "increasing lim, lim = %ld", lim);
        NEWB = bitprec + 32 + (long)ceil(6.*lim*log(lim));
        prec = nbits2prec(NEWB); emin = bitprec; ct = 0;
      }
    }
  }
  if (ct >= 7) pari_err(e_MISC, "unable to apply Riemann-Siegel in lfunRS");
  if (fl < 0) { GEN S3 = S1; S1 = S1N; S1N = S3; }
  return gadd(mkvec2(S1, S1N), dirpowerssumfun(C, N, gneg(s), 1, 1, precinit));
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

/**********************************************************************/
/*                           lfunsimple                               */
/**********************************************************************/

static GEN
zetahurwitzinit(GEN s, long bitprec)
{
  GEN a = gneg(s), ra = real_i(a), rndra = ground(ra);
  long k, N;

  if (gsigne(rndra) >= 0 && gexpo(gsub(a, rndra)) < 16 - bitprec)
    /* s ~ negative integer */
    return mkvecsmall2(1, k = 2 * itos(gceil(gmul2n(gaddgs(ra, 1), -1))));
  else
  {
    long LD = LOWDEFAULTPREC;
    double c = typ(a) == t_INT ? 1. : 20. * log(bitprec*1.);
    double kd = bitprec * LOG2 / (1 + rtodbl(glambertW(dbltor(M_PI / c), 0, LD)));
    double ke = gtodouble(ra) + 1.5;
    if (ke > kd) kd = ke;
    kd *= 10; /* heuristic!!! */
    k = (long) 2 * ceil(kd / 2);
    N = itos(gceil(gadd(ghalf,gpow(gabs(gmul2n(gdivgs(gmul(binomial0(a, stoi(k + 1)), bernreal(k + 2, LD)), k + 2), bitprec + 1), LD), ginv(gsubsg(k + 1, ra)), LD))));
    if (N < 1) N = 1;
  }
  (void)bernvec(k >> 1);
  return mkvecsmall2(N, k);
}

static GEN
zetahurwitzS2(GEN s, GEN x, GEN Nk, long prec)
{
  long N = Nk[1], k = Nk[2], j;
  GEN Nx = gaddgs(x, N - 1), Nx2 = gpowgs(Nx, -2), a = gneg(s), S2 = gen_0;
  for (j = k; j >= 2; j -= 2)
  {
    GEN aj = gsubgs(a, j);
    S2 = gmul(gdivgs(gmul(aj, gaddgs(aj, 1)), j * (j + 1)), gmul(S2, Nx2));
    S2 = gadd(S2, gdivgs(bernreal(j, prec), j));
  }
  S2 = gadd(ghalf, gdiv(gmul(S2, a), Nx));
  if (!gequal1(s)) S2 = gadd(S2, gdiv(Nx, gaddgs(a, 1)));
  return gmul(gpow(Nx, a, prec), S2);
}

GEN
_hurwitzS2gen_worker(GEN gr, GEN s, GEN Nk, GEN C, GEN gprec)
{
  GEN Z;
  long r = itos(gr), prec = itos(gprec), F;
  GEN c = mycall(C, r, prec);
  if (!gequal0(c)) return gen_0;
  F = mymodulus(C);
  Z = zetahurwitzS2(s, sstoQ(r, F), Nk, prec);
  return gmul(c, Z);
}

GEN
lfunsimple(long D, GEN s, long bitprec)
{
  pari_sp ltop = avma;
  GEN Nk = zetahurwitzinit(s, bitprec), S2, S1, a = gneg(s);
  long F = labs(D), prec = nbits2prec(bitprec);
  S2 = parsum(gen_1, utoipos(F), strtoclosure("_hurwitzS2_worker", 3, s, Nk, mkvecsmall2(D, prec)));
  S1 = gel(dirpowerssumfun(stoi(D), F * Nk[1], a, 0, 1, prec), 1);
  return gerepileupto(ltop, gsub(S1, gmul(gpow(stoi(F), a, prec), S2)));
}

GEN
lfunsimplegen(GEN C, GEN s, long bitprec)
{
  pari_sp ltop = avma;
  GEN Nk = zetahurwitzinit(s, bitprec), S2, S1, a = gneg(s);
  long F = labs(D), prec = nbits2prec(bitprec);
  S2 = parsum(gen_1, utoipos(F), strtoclosure("_hurwitzS2_worker", 3, s, Nk, mkvecsmall2(D, prec)));
  S1 = gel(dirpowerssumfun(stoi(D), F * Nk[1], a, 0, 1, prec), 1);
  return gerepileupto(ltop, gsub(S1, gmul(gpow(stoi(F), a, prec), S2)));
}

/* temporary hack: D = 0 corresponds to zetaRS */

GEN
lfunRS(long D, GEN s, int WARN, long bitprec)
{
  pari_sp ltop = avma;
  long m = labs(D), e = D > 0 ? 0 : 1, prec = nbits2prec(bitprec);
  GEN chis, sig, T, R, z1, z2;
  long conj, swi = 0, ts = typ(s);

  if (!D) return gerepilecopy(ltop, gprec_w(zetaRS(s, bitprec+64), prec));
  sig = real_i(s); T = imag_i(s); conj = gsigne(T) < 0;
  if (!is_real_t(ts) && ts != t_COMPLEX)
  {
    if (D == 1) return gzeta(s, prec);
    else pari_err_IMPL("lfunRS for non real or complex");
  }
  if (WARN < 0 || gcmpgs(gabs(T, prec), 12 * itos(sqrtint(stoi(m))) * bitprec) < 0)
    return lfunsimple(D, s, bitprec);
  if (conj) { s = gconj(s); T = gneg(T); }
  chis = Getchism(s, m, e, bitprec);
  if (gcmp(sig, ghalf) < 0)
  { s = gsubsg(1, gconj(s)); swi = 1; }
  R = RiemannSiegelchar(D, s, WARN, bitprec);
  if (swi) { z1 = gel(R, 2); z2 = gel(R, 1); }
  else { z1 = gel(R, 1); z2 = gel(R, 2); }
  return gerepileupto(ltop, gadd(z1, gmul(chis, gconj(z2))));
}

/********************************************************************/
/*                         Utility Functions                        */
/********************************************************************/

GEN
lfunhardyRS(long D, GEN tau, int WARN, long bitprec)
{
  pari_sp ltop = avma;
  long prec = nbits2prec(bitprec), e;
  GEN s, tmp0, tmp1, tmp2, E, pi = mppi(prec);
  if (!gequal0(imag_i(tau)))
    pari_err_DOMAIN("lfunhardyRS", "Im(tau)", "!=", gen_0, tau);
  s = gequal0(tau) ? ghalf : mkcomplex(ghalf, tau);
  e = D > 0 ? 0 : 1; E = gmul2n(gsubsg(e, ghalf), -2);
  tmp1 = gmul(gmul2n(s, -1), glog(gdivsg(labs(D), pi), prec));
  tmp1 = gadd(tmp1, glngamma(gmul2n(gaddsg(e, s), -1), prec));
  tmp0 = gmul(gmul2n(tau, -1), gatan(gmul2n(tau, 1), prec));
  tmp0 = gexp(gsub(gadd(tmp0, real_i(tmp1)), gmul(E, glog(gnorm(s), prec))), prec);
  tmp2 = real_i(gmul(gexp(mkcomplex(gen_0, imag_i(tmp1)), prec), lfunRS(D, s, WARN, bitprec)));
  return gerepileupto(ltop, gmul(tmp0, tmp2));
}

static GEN
wrap_lfunhardy(void * _cargs, GEN t)
{
  GEN _args = (GEN) _cargs;
  return lfunhardyRS(itos(gel(_args, 1)), t, 0, itos(gel(_args, 2)));
}
static GEN
lfunzerosRS_i(long D, GEN range, long divz, long bitprec)
{
  pari_sp ltop = avma;
  GEN T, Tmax, T0, w, num;
  long tr = typ(range), s, prec = nbits2prec(bitprec);
  if (is_real_t(tr)) { T = gen_0; Tmax = range; }
  else
  {
    if ((tr != t_VEC && tr != t_COL) || lg(range) != 3)
      pari_err_TYPE("lfunzerosRS", range);
    T = gel(range, 1); Tmax = gel(range, 2);
    if (!is_real_t(typ(T)) || !is_real_t(typ(Tmax)))
      pari_err_TYPE("lfunzerosRS", range);
  }
  if (gcmp(Tmax, T) < 0) return cgetg(1, t_VEC);
  if (gsigne(T) < 0) pari_err(e_MISC, "range must be nonnegative");
  T = gmax(T, gpowgs(gen_2,-32));
  s = gsigne(lfunhardyRS(D, T, 0, bitprec));
  w = listinit(gtolist(cgetg(1, t_VEC)));
  T0 = T;
  if (!divz) divz = 8;
  num = divrs(Pi2n(1, prec), divz);
  while (gcmp(T, Tmax) < 0)
  {
    GEN gap = gdiv(num, glog(T, prec));
    T = gmin(gadd(T, gap), Tmax);
    if (s == gsigne(lfunhardyRS(D, T, 0, bitprec))) continue;
    listput0(w, zbrent(mkvec2(stoi(D), stoi(bitprec)), wrap_lfunhardy, T0, T, prec), 0);
    s = -s; T0 = T;
  }
  return gerepileupto(ltop, gtovec(w));
}

/* Given an imaginary part of a zero z obtained at low accuracy,
   refine it to given bit accuracy using Newton */

GEN
lfunhardyRSderiv(long D, GEN z, long bitprec)
{
  pari_sp ltop = avma;
  GEN eps = gpowgs(gen_2, -(bitprec >> 1)), tmp;
  long B = (3 * bitprec) >> 1, prec = nbits2prec(B);
  z = gprec_w(z, prec);
  tmp = gmul2n(gsub(lfunhardyRS(D, gadd(z, eps), 0, B), lfunhardyRS(D, gsub(z, eps), 0, B)), (bitprec >> 1) - 1);
  return gerepileupto(ltop, tmp);
}

GEN
lfunhardyRSderiv2(long D, GEN z, long bitprec)
{
  pari_sp ltop = avma;
  GEN eps = gpowgs(gen_2, -(bitprec >> 1)), tmp;
  long B = bitprec << 1, prec = nbits2prec(B);
  z = gprec_w(z, prec);
  tmp = gmul2n(gsub(gadd(lfunhardyRS(D, gadd(z, eps), 0, B), lfunhardyRS(D, gsub(z, eps), 0, B)), gmul2n(lfunhardyRS(D, z, 0, B), 1)), bitprec);
  return gerepileupto(ltop, tmp);
}

GEN
lfunzerorefine(long D, GEN z, long bitprec)
{
  pari_sp ltop = avma;
  GEN z0, NUM, DEN;
  long e0, e1, e2, e, n, c, j;
  z0 = bitprecision0(z, 128);
  e0 = gexpo(lfunhardyRS(D, z0, 0, 128)); e1 = gexpo(lfunhardyRSderiv(D, z0, 128));
  e2 = gexpo(lfunhardyRSderiv2(D, z0, 128));
  e = maxss(e2 - e1, 0);
  e2 = minss(e1 - e0, 128) - e;
  if (e2 <= 0)
    pari_err(e_MISC, "insufficient accuracy in lfunzerorefine");
  n = 1 + expu((bitprec + 64 - e) / e2);
  c = 1 + e + ((bitprec - e) >> n);
  for (j = 1; j <= n; j++)
  {
    c = 2 * c - e; z = bitprecision0(z, c);
    NUM = lfunhardyRS(D, z, 0, c);
    DEN = lfunhardyRSderiv(D, z, maxss(32, c + gexpo(NUM)));
    z = gsub(z, gdiv(NUM, DEN));
  }
  z = gsub(z, gdiv(lfunhardyRS(D, z, 0, bitprec), DEN));
  return gerepileupto(ltop, bitprecision0(z, bitprec));
}

static GEN
lfunzeronext(long D, GEN T, long divz, long all, long bitprec)
{
  pari_sp ltop = avma;
  GEN gap, V, R;
  long prec = nbits2prec(bitprec);
  if (!is_real_t(typ(T)) || gsigne(T) < 0)
    pari_err_TYPE("lfunzeronext", T);
  T = gmax(T, stoi(14));
  gap = gdiv(Pi2n(1, prec), glog(gdiv(T, Pi2n(1, prec)), prec));
  V = cgetg(1, t_VEC);
  while (lg(V) == 1)
  {
    GEN Tmax = gadd(T, gap);
    V = lfunzerosRS_i(D, mkvec2(T, Tmax), divz, 128);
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
        gel(R, i) = lfunzerorefine(D, gel(V, i), bitprec);
    }
  }
  else
  {
    R = gel(V, 1);
    if (bitprec > 128) R = lfunzerorefine(D, R, bitprec);
  }
  return gerepilecopy(ltop, R);
}

GEN
lfunzerosRS(long D, GEN range, long divz, long bitprec)
{
  pari_sp ltop = avma;
  GEN V, W;
  long i, lv;
  if (typ(range) == t_VEC && lg(range) == 2)
    return lfunzeronext(D, gel(range, 1), divz, 0, bitprec);
  V = lfunzerosRS_i(D, range, divz, 128);
  if (bitprec <= 128) return V;
  lv = lg(V);
  W = cgetg(lv, t_VEC);
  for (i = 1; i < lv; i++)
    gel(W, i) = lfunzerorefine(D, gel(V, i), bitprec);
  return gerepileupto(ltop, W);
}

