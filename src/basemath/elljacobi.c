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

/********************************************************************/
/**                                                                **/
/**     Primitive Implementation of Jacobian Elliptic Functions    **/
/**                                                                **/
/********************************************************************/
#include "pari.h"
#include "paripriv.h"

GEN
ellnome(GEN k, long prec)
{
  pari_sp ltop = avma;
  GEN kp = gsqrt(gsubsg(1, gsqr(k)), prec);
  GEN N = gneg(gmul(mppi(prec), ellK(kp, prec)));
  return gerepileupto(ltop, gexp(gdiv(N, ellK(k, prec)), prec));
}

static GEN
clearim(GEN x, long prec)
{
  return gexpo(imag_i(x)) < 20 - prec2nbits(prec) ? real_i(x) : x;
}

static GEN
elltheta1(GEN z, GEN q, long prec)
{
  pari_sp ltop = avma;
  GEN S = gen_1, tau = gdiv(glog(q, prec), PiI2n(0, prec)), tmp;
  while (gexpo(imag_i(tau)) < -1)
  {
    GEN r = gfloor(gadd(ghalf, real_i(tau))), taup = gneg(ginv(tau));
    GEN I = gen_I(), In = gneg(I);
    z = gsub(z, r); S = gmul(S, gexp(gmul(r, PiI2n(-2, prec)), prec));
    tmp = gdiv(gmul(I, gmul(taup, gsqr(z))), mppi(prec));
    tmp = gdiv(gexp(tmp, prec), gsqrt(gmul(In, tau), prec));
    S = gmul(S, gmul(In, tmp));
    z = gmul(z, taup); tau = taup;
  }
  tmp = theta(gexp(gmul(PiI2n(0, prec), tau), prec), z, prec);
  return gerepilecopy(ltop, clearim(gmul(S, tmp), prec));
}

static GEN
elltheta2(GEN z, GEN q, long prec)
{
  pari_sp ltop = avma;
  return gerepileupto(ltop, elltheta1(gadd(z, Pi2n(-1, prec)), q, prec));
}

static GEN
elltheta3(GEN z, GEN q, long prec)
{
  pari_sp ltop = avma;
  GEN tau = gdiv(glog(q, prec), PiI2n(0, prec));
  GEN tmp = elltheta2(gadd(z, gmul(Pi2n(-1, prec), tau)), q, prec);
  GEN tmp2 = gexp(gmul(gen_I(), gadd(z, gmul(Pi2n(-2, prec), tau))), prec);
  return gerepilecopy(ltop, clearim(gmul(tmp, tmp2), prec));
}

static GEN
elltheta4(GEN z, GEN q, long prec)
{
  pari_sp ltop = avma;
  return gerepileupto(ltop, elltheta3(gadd(z, Pi2n(-1, prec)), q, prec));
}

GEN
elltheta(long num, GEN z, GEN q, long prec)
{
  if (num < 0)
  {
    /* Here q is in fact a tau */
    pari_sp ltop = avma;
    q = gexp(gmul(PiI2n(0, prec), q), prec);
    return gerepileupto(ltop, elltheta(-num, z, q, prec));
  }
  switch(num)
  {
    case 1: return elltheta1(z, q, prec);
    case 2: return elltheta2(z, q, prec);
    case 3: return elltheta3(z, q, prec);
    case 4: return elltheta4(z, q, prec);
    default: pari_err(e_MISC, "incorrect elltheta index");
  }
  return gen_0; /* LCOV_EXCL_LINE */
}

static GEN
ellthetaprime_i(long num, GEN z, GEN q, long iter, long prec)
{
  pari_sp ltop = avma;
  long B = prec2nbits(prec), prec2 = nbits2prec(3*B/2);
  GEN eps, TP, TM, R;
  if (iter < 0) pari_err(e_MISC, "negative theta derivation");
  if (iter == 0) return elltheta(num, z, q, prec);
  eps = gpowgs(gen_2, -B/2);
  z = gprec_w(z, prec2); q = gprec_w(q, prec2);
  TP = ellthetaprime_i(num, gadd(z, eps), q, iter - 1, prec2);
  TM = ellthetaprime_i(num, gsub(z, eps), q, iter - 1, prec2);
  R = gdiv(gsub(TP, TM), gmul2n(eps, 1));
  return gerepilecopy(ltop, gprec_w(R, prec));
}

GEN
ellthetaprime(long num, GEN z, GEN q, long prec)
{ return ellthetaprime_i(num, z, q, 1, prec); }

GEN
ellnomeinv(GEN q, long prec)
{
  pari_sp ltop = avma;
  GEN R = gdiv(elltheta2(gen_0, q, prec), elltheta3(gen_0, q, prec));
  return gerepileupto(ltop, gsqr(R));
}

/* om1=1/2, om3=tau/2 */
GEN
ellweierstrass(GEN z, GEN tau, long prec)
{
  pari_sp ltop = avma;
  GEN q = gexp(gmul(PiI2n(0, prec), tau), prec);
  GEN Z2 = gsqr(elltheta2(gen_0, q, prec)), Z24 = gsqr(Z2);
  GEN Z3 = gsqr(elltheta3(gen_0, q, prec)), Z34 = gsqr(Z3), T1, T12, T42;
  GEN Pi = mppi(prec), Pi2 = gsqr(Pi), Pi2s3 = gdivgs(Pi2, 3);
  GEN P, Pp, E, S, eta1, eta3, zp;
  GEN e1 = gmul(Pi2s3, gsub(gmul2n(Z34, 1), Z24));
  GEN e2 = gmul(Pi2s3, gsub(gmul2n(Z24, 1), Z34));
  GEN e3 = gneg(gmul(Pi2s3, gadd(Z24, Z34)));
  GEN Z1p = ellthetaprime_i(1, gen_0, q, 1, prec);
  GEN e12 = gmul(e1, e2), tmp = gmul(e3, gadd(e1, e2));
  GEN g2 = gmulgs(gadd(e12, tmp), -4), g3 = gmul2n(gmul(e12, e3), 2);
  zp = gmul(z, Pi); T1 = elltheta1(zp, q, prec); T12 = gsqr(T1);
  T42 = gsqr(elltheta4(zp, q, prec));
  P = gadd(e3, gmul(Pi2, gmul(gmul(Z2, Z3), gdiv(T42, T12))));
  Pp = gneg(gdiv(gmul(gmul(Pi, Pi2), gmul(elltheta1(gmul2n(zp, 1), q, prec), gpowgs(Z1p, 3))), gsqr(T12)));
  eta1 = gdivgs(gmul(Pi2, gdiv(ellthetaprime_i(1, gen_0, q, 3, prec), Z1p)), -6);
  eta3 = gsub(gmul(tau, eta1), PiI2n(0, prec));
  E = gadd(gmul(z, gmul2n(eta1, 1)), gmul(Pi, gdiv(ellthetaprime_i(1, zp, q, 1, prec), T1)));
  S = gdiv(gmul(gexp(gmul(eta1, gsqr(z)), prec), T1), gmul(Pi, Z1p));
  return gerepilecopy(ltop, mkvecn(7, P, Pp, E, S, mkvec2(g2, g3), mkvec3(e1, e2, e3), mkvec2(eta1, eta3)));
}

/* flag = 1: eps, flag = 0: Z */
static GEN
elleps_i(GEN z, GEN k, long flag, long prec)
{
  GEN q = ellnome(k, prec);
  GEN Z32 = gsqr(elltheta3(gen_0, q, prec)), ksi = gdiv(z, Z32);
  GEN T4 = elltheta4(ksi, q, prec), T4D = ellthetaprime(4, ksi, q, prec);
  GEN ZJ = gdiv(T4D, gmul(Z32, T4));
  return flag ? gadd(ZJ, gmul(z, gdiv(ellE(k, prec), ellK(k, prec)))) : ZJ;
}

static GEN elljacobi_all(GEN z, GEN k, long prec);

static GEN
elleps_all(GEN z, GEN k, long flag, long prec)
{
  long tz = typ(z);
  if (flag && (tz == t_POL || tz == t_RFRAC || tz == t_SER))
    return integ(gsqr(gel(elljacobi_all(z, k, prec), 3)), -1);
  return elleps_i(z, k, flag, prec);
}

static GEN
elljacobi_cmpx(GEN z, GEN k, long prec)
{
  GEN zet = gdiv(gmul(Pi2n(-1, prec), z), ellK(k, prec)), q = ellnome(k, prec);
  GEN T1 = elltheta1(zet, q, prec), T2 = elltheta2(zet, q, prec);
  GEN T3 = elltheta3(zet, q, prec), T4 = elltheta4(zet, q, prec);
  GEN Z2 = elltheta2(gen_0, q, prec), Z3 = elltheta3(gen_0, q, prec);
  GEN Z4 = elltheta4(gen_0, q, prec), SN, CN, DN;
  SN = gdiv(gmul(Z3, T1), gmul(Z2, T4));
  CN = gdiv(gmul(Z4, T2), gmul(Z2, T4));
  DN = gdiv(gmul(Z4, T3), gmul(Z3, T4));
  return mkvec3(SN, CN, DN);
}

static GEN
elljacobi_pol(long N, GEN k)
{
  pari_sp ltop = avma;
  GEN S = cgetg(N + 1, t_VEC); gel(S, 1) = gen_1;
  GEN C = cgetg(N + 1, t_VEC); gel(C, 1) = gen_1;
  GEN D = cgetg(N + 1, t_VEC); gel(D, 1) = gen_1;
  GEN SS, SC, SD, X, X2, q;
  long n, j;
  for (n = 1; n < N; n++)
  {
    GEN T = gen_0;
    for (j = 0; j < n; j++)
      T = gadd(T, gmul(binomialuu(2*n-1, 2*j+1), gmul(gel(S, j+1), gel(D, n-j))));
    gel(C, n+1) = T;
    T = gen_0;
    for (j = 0; j < n; j++)
      T = gadd(T, gmul(binomialuu(2*n-1, 2*j+1), gmul(gel(S, j+1), gel(C, n-j))));
    gel(D, n+1) = gmul(T, gsqr(k));
    T = gen_0;
    for (j = 0; j <= n; j++)
      T = gadd(T, gmul(binomialuu(2*n, 2*j), gmul(gel(C, j+1), gel(D, n+1-j))));
    gel(S, n+1) = T;
  }
  X = pol_x(0); X2 = gsqr(X); SS = X; SC = gen_1; SD = gen_1;
  q = X;
  for (j = 1; j < N; j++)
  {
    q = gdivgs(gmul(q, X2), -(2*j+1)*(2*j));
    SS = gadd(SS, gmul(q, gel(S, j+1)));
  }
  SS = gadd(SS, zeroser(0, 2*N + 1));
  q = gen_1;
  for (j = 1; j < N; j++)
  {
    q = gdivgs(gmul(q, X2), -(2*j)*(2*j-1));
    SC = gadd(SC, gmul(q, gel(C, j+1)));
    SD = gadd(SD, gmul(q, gel(D, j+1)));
  }
  SC = gadd(SC, zeroser(0, 2*N));
  SD = gadd(SD, zeroser(0, 2*N));
  return gerepilecopy(ltop, mkvec3(SS, SC, SD));
}

static GEN
elljacobi_all(GEN z, GEN k, long prec)
{
  long tz = typ(z);
  switch (tz)
  {
    case t_QUAD: z = gtofp(z, prec); /* fall through */
    case t_INT: case t_REAL: case t_FRAC: case t_COMPLEX:
      return elljacobi_cmpx(z, k, prec);
    case t_POL: case t_RFRAC:
      return gsubst(elljacobi_pol((precdl + 3) >> 1, k), 0, z);
    case t_SER:
      return gsubst(elljacobi_pol(lg(z) - 1, k), 0, z);
    default: pari_err_TYPE("elljacobi", z);
  }
  return gen_0; /* LCOV_EXCL_LINE */
}

static GEN
ellam(GEN z, GEN k, long prec)
{
  GEN K = ellK(k, prec), K2 = gmul2n(K, 1), zr = real_i(z), r, tmp, R;
  r = gfloor(gdiv(gadd(K, zr), K2));
  tmp = elljacobi_all(gsub(z, gmul(r, K2)), k, prec);
  R = garg(gadd(gel(tmp, 2), gmul(gen_I(), gel(tmp, 1))), prec);
  return gadd(R, gmul(r, mppi(prec)));
}

static GEN
ellcoam(GEN z, GEN k, long prec)
{
  GEN K = ellK(k, prec);
  return ellam(gsub(K, z), k, prec);
}

static GEN
elldixon_cmpx(GEN z, long prec)
{
  pari_sp ltop = avma;
  GEN gen_3 = stoi(3), pow23 = gpow(gen_2, ginv(gen_3), prec);
  GEN pi3 = gdiv(gmul(gpowgs(ggamma(ginv(gen_3), prec), 3), gsqrt(gen_3, prec)), Pi2n(1, prec));
  GEN k0 = gexp(gmul(sstoQ(5, 12), PiI2n(0, prec)), prec), k = gsqr(k0);
  GEN th3 = gmul(gsqrt(gsqrt(gen_3, prec), prec), k0);
  GEN u = gdiv(gadd(z, gdivgs(pi3, 6)), gmul(pow23, th3));
  GEN scd = elljacobi_cmpx(u, k, prec), ts = gmul(th3, gel(scd, 1));
  GEN T = gmul(ts, gmul(gel(scd, 2), gel(scd, 3)));
  GEN sm = gdiv(gsubgs(T, 1), gaddgs(T, 1));
  GEN cm = gdiv(gmul(pow23, gaddgs(gsqr(ts), 1)), gaddgs(T, 1));
  return gerepilecopy(ltop, mkvec3(sm, cm, pi3));
}

static GEN
elllemn_cmpx(GEN z, long prec)
{
  GEN sq2 = gsqrt(gen_2, prec), isq2 = gmul2n(sq2, -1);
  GEN tmp = gsqr(ggamma(ginv(stoi(4)), prec));
  GEN om = gdiv(tmp, gsqrt(Pi2n(3, prec), prec));
  GEN z2 = gmul(sq2, z);
  GEN SCD = elljacobi_cmpx(z2, isq2, prec);
  GEN sl = gmul(isq2, gdiv(gel(SCD, 1), gel(SCD, 3)));
  GEN cl = gel(SCD, 2);
  GEN slt = gmul(gmul(isq2, gel(SCD, 2)), gel(SCD, 1));
  GEN clt = gmul(gel(SCD, 2), gel(SCD, 3));
  GEN SCD2 = elljacobi_cmpx(z, isq2, prec);
  GEN slh = gdiv(gmul(gel(SCD2, 1), gel(SCD2, 3)), gel(SCD2, 2));
  GEN clh = ginv(slh);
  return mkvecn(7, sl, cl, slt, clt, om, slh, clh);
}

static GEN
elllemn_pol(long N)
{
  GEN V = cgetg(N + 1, t_VEC), X = pol_x(0), X4 = gpowgs(X, 4), q = X, P = X;
  GEN CL, SL, TL, CLT, SLT, SCD, SLH, CLH, Y;
  long n, j, k;
  gel(V, 1) = gen_1;
  if (N > 1)
  {
    gel(V, 2) = gen_0;
    for (n = 0; n < N - 2; n++)
    {
      GEN S = gen_0;
      for (j = 0; j <= n; j++)
      {
        GEN T = gen_0;
        for (k = 0; k <= j; k++)
          T = gadd(T, gmul(binomialuu(2*j+1, 2*k+1), gmul(gel(V, k + 1), gel(V, j - k + 1))));
        S = gadd(S, gmul(binomialuu(2*n+2, 2*j+2), gmul(gel(V, n - j + 1), T)));
      }
      gel(V, n + 3) = gmulgs(S, -12);
    }
  }
  for (n = 1; n <= (N - 1) / 2; n++)
  {
    q = gdivgs(gdivgs(gmul(q, X4), (4*n+1)*(4*n)), (4*n-1)*(4*n-2));
    P = gadd(P, gmul(q, gel(V, 2*n+1)));
  }
  SL = gadd(P, zeroser(0, 2*N + 3)); TL = gaddsg(1, gsqr(SL));
  CL = gdiv(deriv(SL, 0), TL); CLT = gdiv(CL, gsqrt(TL, 3));
  SLT = gmul(CLT, SL); Y = pol_x(1);
  SCD = gsubstpol(elljacobi_pol(N, Y), gsqr(Y), ghalf);
  SLH = gdiv(gmul(gel(SCD, 1), gel(SCD, 3)), gel(SCD, 2));
  CLH = ginv(SLH);
  return mkvecn(7, SL, CL, SLT, CLT, gen_1, SLH, CLH);
}

static GEN
elllemn_all(GEN z, long prec)
{
  pari_sp ltop = avma;
  long tz = typ(z);
  switch (tz)
  {
    case t_QUAD: z = gtofp(z, prec); /* fall through */
    case t_INT: case t_REAL: case t_FRAC: case t_COMPLEX:
      return elllemn_cmpx(z, prec);
    case t_POL: case t_RFRAC:
      return gerepileupto(ltop, gsubst(elllemn_pol((precdl + 3) >> 1), 0, z));
    case t_SER:
      return gerepileupto(ltop, gsubst(elllemn_pol(lg(z) - 1), 0, z));
    default: pari_err_TYPE("elllemn", z);
  }
  return gen_0; /* LCOV_EXCL_LINE */
}

static GEN
elldixon_pol(long N)
{
  pari_sp ltop = avma;
  GEN S = cgetg(N + 1, t_VEC); gel(S, 1) = gen_1;
  GEN C = cgetg(N + 1, t_VEC); gel(C, 1) = gen_1;
  GEN X, X3;
  long n, k;
  for (n = 1; n < N; n++)
  {
    GEN T = gen_0;
    for (k = 0; k <= n - 1; k++)
      T = gadd(T, gmul(gel(S, k + 1), gel(S, n - k)));
    gel(C, n + 1) = gdivgs(T, -3*n);
    T = gen_0;
    for (k = 0; k <= n; k++)
      T = gadd(T, gmul(gel(C, k + 1), gel(C, n + 1 - k)));
    gel(S, n + 1) = gdivgs(T, 3*n + 1);
  }
  X = pol_x(0); X3 = gpowgs(X, 3);
  S = gmul(X, gsubst(gtoser(S, 0, 3), 0, X3));
  C = gsubst(gtoser(C, 0, 3), 0, X3);
  return gerepilecopy(ltop, mkvec2(S, C));
}

static GEN
elldixon_all(GEN z, long prec)
{
  pari_sp ltop = avma;
  long tz = typ(z);
  switch (tz)
  {
    case t_QUAD: z = gtofp(z, prec); /* fall through */
    case t_INT: case t_REAL: case t_FRAC: case t_COMPLEX:
      return elldixon_cmpx(z, prec);
    case t_POL: case t_RFRAC:
      return gerepileupto(ltop, gsubst(elldixon_pol((precdl + 5) / 3), 0, z));
    case t_SER:
      return gerepileupto(ltop, gsubst(elldixon_pol(lg(z) - 1), 0, z));
    default: pari_err_TYPE("elldixon", z);
  }
  return gen_0; /* LCOV_EXCL_LINE */
}

static long
jactranslate(const char *g)
{
  if (!strcmp(g, "")) return 123;
  if (!strcmp(g, "sn")) return 1;
  if (!strcmp(g, "ns")) return 2;
  if (!strcmp(g, "cn")) return 3;
  if (!strcmp(g, "nc")) return 4;
  if (!strcmp(g, "dn")) return 5;
  if (!strcmp(g, "nd")) return 6;
  if (!strcmp(g, "sd")) return 7;
  if (!strcmp(g, "ds")) return 8;
  if (!strcmp(g, "cd")) return 9;
  if (!strcmp(g, "dc")) return 10;
  if (!strcmp(g, "sc")) return 11;
  if (!strcmp(g, "cs")) return 12;
  if (!strcmp(g, "am")) return 20;
  if (!strcmp(g, "eps")) return 21;
  if (!strcmp(g, "zeta")) return 22;
  if (!strcmp(g, "coam")) return 23;
  if (!strcmp(g, "sm")) return 30;
  if (!strcmp(g, "cm")) return 31;
  if (!strcmp(g, "smcm")) return 32;
  if (!strcmp(g, "pi3")) return 33;
  if (!strcmp(g, "sl")) return 40;
  if (!strcmp(g, "cl")) return 41;
  if (!strcmp(g, "slt")) return 42;
  if (!strcmp(g, "clt")) return 43;
  if (!strcmp(g, "slcl")) return 44;
  if (!strcmp(g, "pi4")) return 45;
  if (!strcmp(g, "slh")) return 46;
  if (!strcmp(g, "clh")) return 47;
  return 0;
}

GEN
elljacobi(GEN GP, GEN z, GEN k, long prec)
{
  pari_sp ltop = avma;
  GEN J, R = gen_0;
  long num;
  if (GP && typ(GP) != t_STR) pari_err_TYPE("elljacobi", GP);
  num = GP ? jactranslate(GSTR(GP)) : 123;
  if (num && (num < 20 || num > 100)) J = elljacobi_all(z, k, prec);
  switch (num)
  {
    case 123: R = gcopy(J); break;
    case 1: R = gcopy(gel(J, 1)); break;
    case 2: R = ginv(gel(J, 1)); break;
    case 3: R = gcopy(gel(J, 2)); break;
    case 4: R = ginv(gel(J, 2)); break;
    case 5: R = gcopy(gel(J, 3)); break;
    case 6: R = ginv(gel(J, 3)); break;
    case 7: R = gdiv(gel(J, 1), gel(J, 3)); break;
    case 8: R = gdiv(gel(J, 3), gel(J, 1)); break;
    case 9: R = gdiv(gel(J, 2), gel(J, 3)); break;
    case 10: R = gdiv(gel(J, 3), gel(J, 2)); break;
    case 11: R = gdiv(gel(J, 1), gel(J, 2)); break;
    case 12: R = gdiv(gel(J, 2), gel(J, 1)); break;
    case 20: R = ellam(z, k, prec); break;
    case 21: R = elleps_all(z, k, 1, prec); break;
    case 22: R = elleps_i(z, k, 0, prec); break;
    case 23: R = ellcoam(z, k, prec); break;
    case 30: R = gcopy(gel(elldixon_all(z, prec), 1)); break;
    case 31: R = gcopy(gel(elldixon_all(z, prec), 2)); break;
    case 32: R = gcopy(elldixon_all(z, prec)); break;
    case 33: R = gdiv(gmul(gpowgs(ggamma(ginv(stoi(3)), prec), 3), gsqrt(stoi(3), prec)), Pi2n(1, prec)); break;
    case 40: R = gcopy(gel(elllemn_all(z, prec), 1)); break;
    case 41: R = gcopy(gel(elllemn_all(z, prec), 2)); break;
    case 42: R = gcopy(gel(elllemn_all(z, prec), 3)); break;
    case 43: R = gcopy(gel(elllemn_all(z, prec), 4)); break;
    case 44: R = gcopy(elllemn_all(z, prec)); break;
    case 45: R = gdiv(gsqr(ggamma(ginv(stoi(4)), prec)), gsqrt(Pi2n(3, prec), prec)); break;
    case 46: R = gcopy(gel(elllemn_all(z, prec), 6)); break;
    case 47: R = gcopy(gel(elllemn_all(z, prec), 7)); break;
    default: pari_err_TYPE("elljacobi", GP);
  }
  return gerepileupto(ltop, R);
}

GEN
elljacobitoweierstrass(GEN k, long prec)
{
  pari_sp ltop = avma;
  GEN m = gsqr(k), e1 = gdivgs(gsubsg(2, m), 3);
  GEN e2 = gdivgs(gsubgs(gmulsg(2, m), 1), 3);
  GEN e3 = gdivgs(gaddgs(m, 1), -3);
  GEN e12 = gmul(e1, e2), tmp = gmul(e3, gadd(e1, e2));
  GEN g2 = gmulgs(gadd(e12, tmp), -4), g3 = gmul2n(gmul(e12, e3), 2);
  GEN sq = gsqrt(gsub(e1, e3), prec), om1 = gdiv(ellK(k, prec), sq);
  GEN kp = gsqrt(gsubsg(1, gsqr(k)), prec);
  GEN om3 = gmul(gen_I(), gdiv(ellK(kp, prec), sq));
  return gerepilecopy(ltop, mkvec3(mkvec3(e1, e2, e3), mkvec2(g2, g3), mkvec2(om1, om3)));
}

static GEN
guderman_i(GEN z, long prec)
{
  pari_sp ltop = avma;
  GEN u = gtanh(gmul2n(z, -1), prec);
  return gerepileupto(ltop, gmul2n(gatan(u, prec), 1));
}

static GEN
guderman_inv(GEN z, long prec)
{
  pari_sp ltop = avma;
  GEN u = gtan(gmul2n(z, -1), prec);
  return gerepileupto(ltop, gmul2n(gatanh(u, prec), 1));
}

GEN
guderman(GEN z, long inv, long prec)
{ return inv ? guderman_inv(z, prec) : guderman_i(z, prec); }
