/* Copyright (C) 2015  The PARI group.

This file is part of the PARI/GP package.

PARI/GP is free software; you can redistribute it and/or modify it under the
terms of the GNU General Public License as published by the Free Software
Foundation. It is distributed in the hope that it will be useful, but WITHOUT
ANY WARRANTY WHATSOEVER.

Check the License for details. You should have received a copy of it, along
with the package; see the file 'COPYING'. If not, write to the Free Software
Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA. */

/********************************************************************/
/**                                                                **/
/**                       L-functions                              **/
/**                                                                **/
/********************************************************************/

#include "pari.h"
#include "paripriv.h"

#define EXP1 2.718281828459045236
#define PI M_PI

/* First trivial case Vga = [0]: K(x^(1/2)) = 2*exp(-Pi*x). */

static GEN
mellininv_0(GEN x, long bitprec)
{
  pari_sp ltop = avma;
  long prec = nbits2prec(bitprec);
  GEN p1 = gmulsg(2, gexp(gmul(negr(mppi(prec)), x), prec));
  return gerepileupto(ltop, p1);
}

/* Second trivial case Vga = [1]: K(x^(1/2)) = 2*x^(1/2)*exp(-Pi*x). */

static GEN
mellininv_1(GEN x, long bitprec)
{
  pari_sp ltop = avma;
  long prec = nbits2prec(bitprec);
  GEN p1 = gmul(gmulsg(2, gsqrt(x, prec)), gexp(gmul(negr(mppi(prec)), x), prec));
  return gerepileupto(ltop, p1);
}

/* Third trivial case Vga = [0,1]: K(x) = 2*exp(-2*Pi*x). */

static GEN
mellininv_01(GEN x, long bitprec)
{
  pari_sp ltop = avma;
  long prec = nbits2prec(bitprec);
  GEN p1 = gmulsg(2, gexp(gmul(mulsr(-2, mppi(prec)), x), prec));
  return gerepileupto(ltop, p1);
}

/* Poles of the gamma factor. */

static GEN
gammapoles(GEN Vga)
{
  long i, m, d = lg(Vga)-1;
  GEN P, V;
  GEN B = cgetg(d+1,t_VEC);
  for (i = 1; i <= d; ++i)
    gel(B, i) = gel(gdiventres(gel(Vga, i), gen_2), 2);
  P = gen_indexsort(B, (void*)gcmp, cmp_nodata);
  V = cgetg(d+1, t_VEC);
  for (i = 1, m = 1; i <= d;)
  {
    long n, k, j;
    GEN Vm;
    GEN u = gel(B, P[i]);
    for(k = i + 1; k <= d; ++k)
      if (gcmp(gel(B, P[k]), u))
        break;
    n = k - i;
    if (n == 0) break;
    Vm = cgetg(n+1, t_VEC);
    for(j = 1; j <= n; ++j)
      gel(Vm, j) = gel(Vga, P[j+i-1]);
    gel(V, m++) = Vm;
    i = k;
  }
  setlg(V, m);
  return V;
}

/* Compute coefficient matrix for generalized power series expansion
   of inverse Mellin around x = 0. */

static GEN
coeffall(GEN Vga, GEN mj, GEN lj, long limn, long prec)
{
  long i, j, n, N = lg(lj)-1, d = lg(Vga)-1;
  GEN call, p5;
  GEN pols = cgetg(N+1, t_MAT);
  for (j = 1; j <= N; ++j)
  {
    GEN polj = cgetg(d+1, t_COL);
    for (i = 1; i <= d; ++i)
      gel(polj, i) = deg1pol(ghalf,gdivgs(gadd(gel(mj, j), gel(Vga, i)), 2), 0);
    gel(pols, j) = polj;
  }
  call = cgetg(limn+2, t_MAT);
  p5 = cgetg(N+1, t_COL);
  for (j = 1; j <= N; ++j)
  {
    pari_sp btop = avma;
    GEN pr = gen_1;
    for (i = 1; i <= d; ++i)
      pr = gmul(pr, ggamma(RgX_to_ser(gmael(pols, j, i), lj[j]+3), prec));
    gel(p5, j) = gerepileupto(btop, pr);
  }
  gel(call, 1) = p5;
  for (n = 1; n <= limn; ++n)
  {
    GEN p16 = cgetg(N+1, t_COL);
    for (j = 1; j <= N; ++j)
    {
      pari_sp btop = avma;
      GEN pr = cgetg(d+1, t_COL);
      for (i = 1; i <= d; ++i)
        gel(pr, i) = gsubgs(gmael(pols, j, i), n);
      pr = divide_conquer_prod(pr, gmul);
      gel(p16, j) = gerepileupto(btop, gdiv(gcoeff(call, j, n), pr));
    }
    gel(call, n + 1) = p16;
  }
  return call;
}

/* Should be in libpari. */

static GEN
mysercoeff(GEN x, long n)
{
  long N = n - valp(x);
  return (N < 0)? gen_0: gel(x, N+2);
}

/* Initialization for generalized power series expansion of
   inverse Mellin around x = 0. */

static GEN
computeKsmallinit(GEN Vga, double C, long bitprec)
{
  pari_sp av = avma;
  long prec;
  long d = lg(Vga)-1, N;
  GEN LA, lj, mj;
  long limn;
  GEN call, matvec;
  long j, n;
  double C2;

  if (!is_matvec_t(typ(Vga))) pari_err_TYPE("computeKsmallinit",Vga);
  LA = gammapoles(Vga); N = lg(LA)-1;
  lj = cgetg(N+1, t_VECSMALL);
  for (j = 1; j <= N; ++j) lj[j] = lg(gel(LA, j))-1;
  mj = cgetg(N+1, t_VEC);
  for (j = 1; j <= N; ++j) gel(mj, j) = gsubsg(2,vecmin(gel(LA, j)));
  C2 = C*C;
  prec = nbits2prec((long)(1+bitprec*(1+PI*d/C2)));
  limn = ceil(2*LOG2*bitprec/(d*rtodbl(mplambertW(dbltor(C2/(PI*EXP1))))));
  call = coeffall(Vga, mj, lj, limn, prec);
  matvec = cgetg(N + 1, t_VEC);
  for (j = 1; j <= N; ++j)
  {
    long k, ljj = lj[j];
    gel(matvec, j) = cgetg(ljj+1, t_COL);
    for (k = 0; k < ljj; ++k)
    {
      GEN L = cgetg(limn+1, t_VEC);
      for (n = 1; n <= limn; ++n)
        gel(L, n) = gtofp(mysercoeff(gcoeff(call, j, n + 1), -(k + 1)), prec);
      gmael(matvec, j, k + 1) = L;
    }
  }
  return gerepilecopy(av, mkvec3(lj, mj, matvec));
}

/* Same for m-th derivatives. */

static GEN
computeKderivsmallinit(GEN Vga, long m, double C, long bitprec)
{
  pari_sp av = avma;
  GEN vv, lj, mj, matvec, matpol;
  long N, j, i;
  if (!is_matvec_t(typ(Vga))) pari_err_TYPE("computeKderivsmallinit",Vga);
  vv = computeKsmallinit(Vga, C, bitprec);
  lj = gel(vv, 1); mj = gel(vv, 2); matvec = gel(vv, 3);
  N = lg(lj)-1;
  matpol = cgetg(N + 1, t_VEC);
  for (j = 1; j <= N; ++j)
  {
    long k, ljj = lj[j];
    gel(matpol, j) = cgetg(ljj+1, t_COL);
    for (k = 0; k < ljj; ++k)
    {
      GEN p1 = RgV_to_RgX(gmael(matvec, j, k + 1), 0);
      gmael(matpol, j, k + 1) = RgX_shift(p1, 1);
    }
  }
  for (i = 1; i <= m; ++i)
    for (j = 1; j <= N; ++j)
    {
      long k, ljj = lj[j];
      for (k = 0; k < ljj; ++k)
      {
        GEN p1 = gmael(matpol, j, k + 1), p3 = RgX_shift(RgX_deriv(p1), 1);
        GEN p2 = (k < ljj - 1) ? gmael(matpol, j, k + 2) : gen_0;
        gmael(matpol, j, k + 1) = gsub(gmul2n(p3, 1), gadd(p2, gmul(gel(mj, j), p1)));
      }
      gel(mj, j) = gaddgs(gel(mj, j), 1);
    }
  for (j = 1; j <= N; ++j)
  {
    long k, ljj = lj[j];
    for (k = 0; k < ljj; ++k)
    {
      GEN p1 = RgX_shift(gmael(matpol, j, k + 1), -1);
      gmael(matvec, j, k + 1) = RgX_to_RgC(p1, lgpol(p1));
    }
  }
  return gerepilecopy(av, mkvec3(lj, mj, matvec));
}

/* Evaluate a vector considered as a polynomial using Horner's
   rule. Warning: unstable. */

static GEN
evalvec(GEN vec, long lim, GEN u, long prec)
{
  pari_sp ltop = avma;
  GEN S, ui;
  long n;
  if (!is_matvec_t(typ(vec))) pari_err_TYPE("evalvec",vec);
  lim = minss(lim, lg(vec)-1); S = gen_0;
  if (gcmp(gnorml2(u), gen_1) <= 0)
  {
    for (n = lim; n >= 1; --n)
      S = gmul(u, gadd(gel(vec, n), S));
    return gerepileupto(ltop, S);
  }
  ui = ginv(gtofp(u, prec));
  for (n = 1; n <= lim; ++n)
    S = gmul(ui, gadd(gel(vec, n), S));
  return gerepileupto(ltop, gmul(gpowgs(u, lim + 1), S));
}

/* x^k/k! for 0 <= k <= n. */

static GEN
gpowersdivfact(GEN x, long n)
{
  pari_sp av = avma;
  long j;
  GEN xp = cgetg(n+2, t_VEC);
  gel(xp, 1) = gen_1;
  for (j = 1; j <= n; ++j)
    gel(xp, j+1) = gdivgs(gmul(x, gel(xp, j)), j);
  return gerepilecopy(av, xp);
}

/* Compute m-th derivative of inverse Mellin at x by generalized
   power series around x = 0. */

static GEN
computeKderivsmall(GEN Vga, long m, GEN x, GEN vv, long bitprec)  /* mp */
{
  pari_sp ltop = avma, btop;
  long prec;
  GEN lj, mj, matvec;  /* vec */
  GEN Lx, Lxp;  /* real */
  GEN x2;  /* mp */
  long d;
  GEN A;
  long N, D;
  GEN S;  /* real */
  long limn;
  double Ed, xd, Wd, Wd0;
  long NEWD;
  long j, k;
  long mlj;
  double eps = 1E-13;
  GEN p1;
  if (!is_matvec_t(typ(Vga))) pari_err_TYPE("computeKderivsmall",Vga);
  D = bitprec;
  lj = gel(vv, 1); mj = gel(vv, 2); matvec = gel(vv, 3);
  N = lg(lj)-1; d = lg(Vga)-1; A = vecsum(Vga);
  Ed = LOG2*D/d;
  xd = PI*gtodouble(gabs(x, LOWDEFAULTPREC)); if (xd < eps) xd = eps;
  if (xd > Ed)
    pari_err_DOMAIN("computeKderivsmall (use computeKderivlarge)","x",">=",dbltor(Ed),x);
  Wd0 = Ed/(EXP1*xd); Wd=log(1.+Wd0);
  Wd*=(1.-log(Wd/Wd0))/(1.+Wd); Wd*=(1.-log(Wd/Wd0))/(1.+Wd);
  limn = (long) ceil(2*Ed/Wd);
  NEWD = (long) ceil(D+d*xd/LOG2); prec = nbits2prec(NEWD);
  x = gmul(gtofp(x, prec), mppi(prec));
  x = odd(d) ? gsqrt(gpowgs(x, d), prec) : gpowgs(x, d/2);
  Lx = gneg(glog(x, prec)); x2 = gsqr(x);
  btop = avma;
  mlj = vecsmall_max(lj);
  Lxp = gpowersdivfact(Lx, mlj);
  p1 = gen_0;
  for (j = 1; j <= N; ++j)
  {
    GEN s = real_0(prec);
    long ljj = lj[j];
    for (k = 0; k < ljj; ++k)
      s = gadd(s, gmul(gel(Lxp, k+1), evalvec(gmael(matvec, j, k + 1), limn, x2, prec)));
    p1 = gadd(p1, gmul(gpow(x, gneg(gel(mj, j)), prec), s));
    if (gc_needed(btop, 1))
      p1 = gerepilecopy(btop, p1);
  }
  A = gsubsg(m*d, A);
  S = gequal0(A) ? p1 : gmul(gsqrt(gpow(mppi(prec), A, prec), prec), p1);
  return gerepileupto(ltop, gtofp(S, nbits2prec(bitprec)));
}

/* Compute inverse Mellin at x by generalized power series
   around x = 0. */

static GEN
computeKsmall(GEN Vga, GEN x, GEN vv, long bitprec)
{
  return computeKderivsmall(Vga, 0, x, vv, bitprec);
}

/* Compute some coefficients necessary for computing
   asymptotic expansion of inverse Mellin. */

static GEN
fun_vp(long p, long n, long d, GEN SM, GEN vsinh)
{
  pari_sp ltop = avma;
  long m, j, k;
  GEN s = gen_0;
  for (m = 0; m <= p; ++m)
  {
    long pm2 = (p - m)/2;
    GEN pr = gen_1, s2 = gen_0;
    for (j = m; j < p; ++j)
      pr = gmulgs(pr, d - j);
    for (k = 0; k <= pm2; ++k)
    {
      GEN e = gdiv(gpowgs(stoi(2*n - p + 1), p - m - 2*k), mpfact(p - m - 2*k));
      s2 = gadd(s2, gmul(e, RgX_coeff(gel(vsinh, d - p + 1), 2*k)));
    }
    s = gadd(s, gmul(gmul(gel(SM, m + 1), pr), s2));
    if (gc_needed(ltop, 1))
      s = gerepilecopy(ltop, s);
  }
  return gerepileupto(ltop, gmul(gdivsg(-d, powuu(2*d, p)), s));
}

/* Returns the asymptotic expansion of inverse Mellin, to
   length nlimmax. In the special cases d = 1 or
   d = 2 and Vga[2] - Vga[1] is odd, the asymptotic expansion
   is finite so return only the necessary number of terms. */

static GEN
computeKlargeinit0(GEN Vga, long nlimmax)  /* vec */
{
  pari_sp ltop = avma;
  long prec = LOWDEFAULTPREC;
  long k, n, m;
  GEN pol, SM, nS1, se, vsinh, M, dk;
  long d = lg(Vga)-1;
  if (!is_matvec_t(typ(Vga))) pari_err_TYPE("computeKlargeinit0",Vga);
  if (d == 1 || (d == 2 && gequal1(gabs(gsub(gel(Vga, 1), gel(Vga, 2)), prec))))
    return gerepilecopy(ltop, mkvec(gen_1));
  pol = roots_to_pol(gneg(Vga), 0);
  nS1 = gpowers(gneg(RgX_coeff(pol, d - 1)), d);
  dk = gpowers(utoi(d), d - 1);
  SM = cgetg(d+3, t_VEC);
  for (m = 0; m <= d; ++m)
  {
    pari_sp btop = avma;
    GEN s = gmul(gdivgs(gel(nS1, m + 1), d), binomialuu(d, m));
    for (k = 1; k <= m; ++k)
    {
      GEN e = gmul(gel(nS1, m - k + 1), gel(dk, k));
      s = gadd(s, gmul(gmul(e, binomialuu(d - k, m - k)), RgX_coeff(pol, d - k)));
    }
    gel(SM, m + 1) = gerepileupto(btop, s);
  }
  se = gdiv(gsinh(gadd(pol_x(0), zeroser(0, d + 2)), prec), pol_x(0));
  vsinh = gpowers(se, d);
  if (d == 2)
  {
    GEN di = gsub(gel(Vga, 1), gel(Vga, 2));
    if (typ(di)==t_INT && mpodd(di))
      nlimmax = itos(absi(di))/2 + 1;
  }
  M = cgetg(nlimmax+1, t_VEC);
  gel(M, 1) = gen_1;
  for (n = 2; n <= nlimmax; ++n)
  {
    pari_sp btop = avma;
    long p, ld = minss(d, n);
    GEN s = gen_0;
    for (p = 2; p <= ld; ++p)
      s = gadd(s, gmul(fun_vp(p, n - 1, d, SM, vsinh), gel(M, n + 1 - p)));
    gel(M, n) = gerepileupto(btop, gdivgs(s, n - 1));
  }
  return gerepileupto(ltop, M);
}

/* Are we in the special case d = 1 or d = 2 and
   Vga[2] - Vga[1] odd ? */

static long
isvgaspec(GEN Vga)
{
  pari_sp ltop = avma;
  long d = lg(Vga)-1, fl = 0;
  if (d == 1) return 1;
  if (d == 2)
  {
    GEN di = gsub(gel(Vga, 2), gel(Vga, 1));
    fl = (typ(di) == t_INT && mpodd(di));
    avma = ltop;
  }
  return fl;
}

/* Include here all the Vga you know with zero Hankel determinants.
   For the moment the only special cases encountered are Vga = [a,a,a,a,a].
   Add more if more are found. */

static long
ishankelspec(GEN Vga)
{
  long i, d = lg(Vga)-1;
  GEN v1;
  if (d != 5) return 0;
  v1 = gel(Vga, 1);
  for (i = 2; i <= 5; ++i)
    if (!gequal(gel(Vga, i), v1)) return 0;
  return 1;
}

/* Exponent of t in asymptotic expansion. */

static GEN
gammavec_expo(GEN Vga)
{
  long d = lg(Vga)-1;
  return gdivgs(gaddsg(1 - d, vecsum(Vga)), d);
}

/* Returns the asymptotic expansion of the m-th derivative of
   inverse Mellin, to length nlimmax. In the special cases d = 1 or
   d = 2 and Vga[2] - Vga[1] is odd, the asymptotic expansion
   is finite so return only the necessary number of terms. */

static GEN
computeKderivlargeinit0(GEN Vga, long m, long nlimmax)  /* vec */
{
  pari_sp ltop = avma;
  GEN M, A;
  long d, i, nlim, n;
  M = computeKlargeinit0(Vga, nlimmax);
  if (m == 0) return gerepileupto(ltop, M);
  d = lg(Vga)-1; A = gammavec_expo(Vga);
  if (isvgaspec(Vga))
  {
    GEN p1 = cgetg(m+1, t_VEC);
    for (i = 1; i <= m; ++i) gel(p1, i) = gen_0;
    M = concat(M, p1);
  }
  nlim = lg(M)-1;
  for (i = 1; i <= m; ++i)
  {
    for (n = nlim - 1; n >= 1; --n)
      gel(M, n + 1) = gsub(gel(M, n + 1), gmul(gel(M, n), gsub(gdivgs(A, 2), gdivgs(stoi(n - 1), d))));
    A = gadd(A, gsubgs(gdivgs(gen_2, d), 1));
  }
  return gerepileupto(ltop, M);
}

/* The quotient-difference algorithm. Given a vector $M$,
compute the $c[n]$ such that
$\sum_{n\ge0}M[n+1]z^n=c[1]/(1+c[2]z/(1+c[3]z/(1+..c[lim]z)))$,
assuming lim is less than the length of $M$. If flo is set, do the
computations in floating point (much faster but may be
unstable). Does not work for Vga=[0,0,0,0,0]. */
/* M is the vector of coefficients of the power series,
the result is the vector of numerators of the continued
fraction. */

static GEN
quodif(GEN M, long lim, long flo/*=0*/, long prec) /* vec */
{
  pari_sp ltop = avma, av;
  GEN e, q, c;
  long lim2;
  long j, k;
  if (!is_matvec_t(typ(M))) pari_err_TYPE("quodif",M);
  c = zerovec(lim+1); gel(c, 1) = gel(M, 1);
  if (flo)
  {
    GEN R0 = real_0(prec), R1 = real_1(prec);
    e = cgetg(lim+1, t_VEC); q = cgetg(lim+1, t_VEC);
    for (k = 1; k <= lim; ++k)
    {
      gel(e, k) = R0;
      gel(q, k) = gmul(gdiv(gel(M, k + 1), gel(M, k)), R1);
    }
  }
  else
  {
    e = cgetg(lim+1, t_VEC); q = cgetg(lim+1, t_VEC);
    for (k = 1; k <= lim; ++k)
    {
      gel(e, k) = gen_0;
      gel(q, k) = gdiv(gel(M, k + 1), gel(M, k));
    }
  }
  lim2 = lim/2; av = avma;
  for (j = 1; j <= lim2; ++j)
  {
    long l;
    gel(c, 2*j) = gneg(gel(q, 1));
    l = lim - 2*j;
    for (k = 0; k <= l; ++k)
      gel(e, k + 1) = gsub(gadd(gel(e, k + 2), gel(q, k + 2)), gel(q, k + 1));
    gel(c, 2*j + 1) = gneg(gel(e, 1));
    for (k = 0; k < l; ++k)
      gel(q, k + 1) = gdiv(gmul(gel(q, k + 2), gel(e, k + 2)), gel(e, k + 1));
    if (gc_needed(av, 1))
    {
      if (DEBUGMEM>1) pari_warn(warnmem,"quodif, %ld/%ld",j,lim2);
      gerepileall(av, 3, &e, &c, &q);
    }
  }
  if (odd(lim)) gel(c, lim + 1) = gneg(gel(q, 1));
  return gerepilecopy(ltop, c);
}

/* Given a continued fraction CF output by the quodif program,
convert it into an Euler continued fraction A(n), B(n), where
$1/(1+c[2]z/(1+c[3]z/(1+..c[lim]z)))
=1/(1+A[1]*z+B[1]*z^2/(1+A[2]*z+B[2]*z^2/(1+...1/(1+A[lim\2]*z)))). */

GEN
cftoeuler(GEN CF)
{
  pari_sp ltop = avma;
  GEN A, B;
  long lim, lima, limb, i;
  lim = lg(CF)-1;
  lima = lim/2; limb = (lim - 1)/2;
  A = cgetg(lima+1, t_VEC); B = cgetg(limb+1, t_VEC);
  gel (A, 1) = gel(CF, 2);
  for (i = 2; i <= lima; ++i)
    gel(A, i) = gadd(gel(CF, 2*i), gel(CF, 2*i - 1));
  for (i = 1; i <= limb; ++i)
    gel(B, i) = gneg(gmul(gel(CF, 2*i + 1), gel(CF, 2*i)));
  return gerepilecopy(ltop, mkvec2(A, B));
}

/* Evaluate at 1/tinv the nlim first terms of the continued
   fraction output by cftoeuler(quodif). Slightly faster
   to give tinv than 1/tinv. */

GEN
fraceulereval(GEN CFAB, long nlim, GEN tinv)
{
  pari_sp ltop = avma, btop;
  long j;
  GEN S = gen_0, S1, S2, S3, A, B;
  A = gel(CFAB, 1); B = gel(CFAB, 2);
  if (!is_matvec_t(typ(A)) || !is_matvec_t(typ(B)))
    pari_err_TYPE("fraceulereval",CFAB);
  if (lg(A) <= nlim || lg(B) <= nlim - 1)
    pari_err(e_MISC, "fraceulereval: continued fraction too short");
  btop = avma;
  if (nlim <= 1)
    return gerepileupto(ltop, gdiv(tinv, gadd(gel(A, 1), tinv)));
  if (nlim%3 == 2)
  {
    S = gdiv(gel(B, nlim - 1), gadd(gel(A, nlim), tinv));
    nlim--;
  }
  if (nlim%3 == 0)
  {
    S1 = gadd(gel(A, nlim), tinv);
    S2 = gadd(gmul(gadd(gel(A, nlim - 1), tinv), S1), gel(B, nlim - 1));
    S = gdiv(gmul(gel(B, nlim - 2), S1), S2);
    nlim -= 2;
  }
  for (j = nlim; j >= 4; j -= 3)
  {
    S1 = gadd(gadd(gel(A, j), tinv), S);
    S2 = gadd(gmul(gadd(gel(A, j - 1), tinv), S1), gel(B, j - 1));
    S3 = gadd(gmul(gadd(gel(A, j - 2), tinv), S2), gmul(gel(B, j - 2), S1));
    S = gdiv(gmul(gel(B, j - 3), S2), S3);
    if (gc_needed(btop, 1))
      S = gerepilecopy(btop, S);
  }
  S = gdiv(tinv, gadd(gadd(gel(A, 1), tinv), S));
  return gerepileupto(ltop, S);
}

/* Initialization for evaluation of the continued fraction giving
   the asymptotic expansion of the m-th derivative of
   inverse Mellin at infinity. */
/* The optimal value of $C$ must be determined by
   experimentation on a specific machine. */

static GEN
computeKderivlargeinit(GEN Vga, long m, double C, long bitprec)  /* vec */
{
  pari_sp ltop = avma;
  long d, D, prec;
  GEN M;
  long nlimmax, i;
  GEN p2, p3;
  double CC;
  if (!is_matvec_t(typ(Vga))) pari_err_TYPE("computeKlargeinit",Vga);
  D = bitprec; d = lg(Vga)-1; CC = d <= 2 ? 81. : 101.;
  nlimmax = ceil(D*C*C*LOG2/CC);
  /* Comment: since we are in computeKlarge, we have tdd > tmax = LOG2*D/(C*C). Thus, nlim < LOG2*D*C*C/CC. */
  M = computeKderivlargeinit0(Vga, m, nlimmax);
  prec = nbits2prec((4*D)/3);
  if (ishankelspec(Vga))
  {
    GEN eps = ginv(mppi(prec));
    for (i = 2; i < lg(M); ++i)
      gel(M, i) = gadd(gel(M, i), gmul(gel(M, i - 1), eps));
  }
  p2 = cftoeuler(quodif(M, lg(M) - 2, 1, prec));
  p3 = mkvec2(p2, gsqrt(gdivgs(int2n(d + 1), d), nbits2prec(D)));
  return gerepilecopy(ltop, p3);
}

/* Initialization for evaluation of the continued fraction giving
   the asymptotic expansion of inverse Mellin at infinity. */

static GEN
computeKlargeinit(GEN Vga, double C, long bitprec)
{
  return computeKderivlargeinit(Vga, 0, C, bitprec);
}

/* Compute m-th derivative of inverse Mellin at t by
   continued fraction of asymptotic expansion. */

static GEN
computeKderivlarge(GEN Vga, long m, GEN t, GEN vv, long bitprec)
{
  pari_sp ltop = avma;
  long d;
  GEN tdA, A2, P, P0, S, pi, pit, cd;
  double E, CC, tdd;
  long nlim;
  long D, NEWD, prec;
  if (!is_matvec_t(typ(Vga))) pari_err_TYPE("computeKderivlarge",Vga);
  d = lg(Vga)-1; A2 = gaddsg(m*(2 - d) + 1 - d, vecsum(Vga));
  D = bitprec;
  tdd = gtodouble(gabs(t, LOWDEFAULTPREC));
  NEWD = maxss(LOWDEFAULTPREC, ceil(D+BITS_IN_LONG-(PI*d*tdd-gtodouble(A2)*log(tdd)/2)/LOG2));
  prec = nbits2prec(NEWD);
  t = gtofp(t, prec);
  cd = (d <= 2) ? gen_2 : gel(vv, 2);
  if (typ(A2) == t_INT && !mpodd(A2))
    tdA = gmul(gpowgs(t, itos(A2)/2), cd);
  else
    tdA = gmul(gsqrt(gpow(t, A2, prec), prec), cd);
  pi = mppi(prec); pit = gmul(pi, t);
  P0 = gmul(tdA, gexp(gmulsg(-d, pit), prec));
  P = m ? gmul(gpowgs(gmulsg(-2, pi), m), P0) : P0;
  if (isvgaspec(Vga))
  {
    GEN z = poleval(RgV_to_RgX(vv, 0), ginv(pit));
    return gerepilecopy(ltop, gmul(P, z));
  }
  E = LOG2*D;
  CC = d <= 2 ? 81. : 101.;
  nlim = ceil(E*E/(CC*tdd));
  S = fraceulereval(gel(vv, 1), nlim/2, pit);
  if (ishankelspec(Vga)) S = gmul(S, gsubsg(1, ginv(gmul(pit, pi))));
  return gerepileupto(ltop, gmul(P, S));
}

static GEN
computeKlarge(GEN Vga, GEN t, GEN vv, long bitprec)
{
  return computeKderivlarge(Vga, 0, t, vv, bitprec);
}

/* Compute inverse Mellin at x using all precomputed data.
tmax is the largest value of $t$ for which we use Ksmall, In
principle, it is always set by the calling program.
WARNING: it is assumed that the accuracy has been increased according
to tmax by the CALLING program. */

static GEN
mellininv(GEN x, GEN tmax, GEN Vga, GEN VVS, GEN VVL, long bitprec)
{
  long d = lg(Vga)-1;
  if (d == 1)
  {
    GEN c = gel(Vga, 1);
    if (gequal0(c))
      return mellininv_0(x, bitprec);
    if (gequal1(c))
      return mellininv_1(x, bitprec);
  }
  else
    if (d == 2 && gequal0(gel(Vga, 1)) && gequal1(gel(Vga, 2)))
      return mellininv_01(x, bitprec);
  if (gcmp(gabs(x, LOWDEFAULTPREC), tmax) < 0)
    return computeKsmall(Vga, x, VVS, bitprec);
  else
    return computeKlarge(Vga, x, VVL, bitprec);
}

/* Compute m-th derivative of inverse Mellin at x
   using all precomputed data. */

static GEN
mellininvderiv(GEN x, GEN tmax, GEN Vga, GEN gm, GEN VVS, GEN VVL, long bitprec)
{
  long m = itos(gm);
  if (gcmp(gabs(x, LOWDEFAULTPREC), tmax) < 0)
    return computeKderivsmall(Vga, m, x, VVS, bitprec);
  else
    return computeKderivlarge(Vga, m, x, VVL, bitprec);
}

/* When K(t) is an exponential, give the formula (for now, if K(t)
is a Bessel function it is better to use the present program, in
particular because we only want absolute accuracy). Otherwise use the
power series for $t<tmax$, the continued fraction to at most nlimmax
terms if $t>tmax$, where $tmax$ is computed by the program. The output
is a COLUMN vector. */
/* Warning: we compute here K(x^(d/2)) instead of K(x) because
this is all that is needed in Lfuninit. */

/* Initialize all necessary data for computing inverse Mellin. */

GEN
gammamellininvinit_bitprec(GEN Vga, long bitprec)
{
  pari_sp ltop = avma;
  const double C = 11;
  GEN VVS, VVL;  /* vec */
  long d = lg(Vga)-1;
  GEN tmax = gen_0;   /* mp */
  double E, EC2;
  if (!is_matvec_t(typ(Vga))) pari_err_TYPE("gammamellininvinit",Vga);
  if (d == 1)
  {
    GEN c = gel(Vga, 1);
    if (gequal0(c) || gequal1(c))
      retmkcol4(gen_0, gcopy(Vga), gen_0, gen_0);
  }
  else
    if (d == 2 && gequal0(gel(Vga, 1)) && gequal1(gel(Vga, 2)))
      retmkcol4(gen_0, gcopy(Vga), gen_0, gen_0);
  E = LOG2*bitprec; EC2=E/(C*C); tmax = dbltor(EC2);
  VVS = computeKsmallinit(Vga, C, bitprec);
  if (d == 2)
  {
    GEN di = gsub(gel(Vga, 1), gel(Vga, 2));
    if (typ(di) == t_INT && mpodd(di))
      VVL = computeKlargeinit0(Vga, 0);
    else
      VVL = computeKlargeinit(Vga, C, bitprec);
  }
  else
    VVL = computeKlargeinit(Vga, C, bitprec);
  return gerepilecopy(ltop, mkcol4(tmax, Vga, VVS, VVL));
}

GEN
gammamellininvinit(GEN Vga, long prec)
{
  return gammamellininvinit_bitprec(Vga, prec2nbits(prec));
}

/* Compute inverse Mellin at s^(d/2) using initialization data. */

GEN
gammamellininvrt_bitprec(GEN K, GEN s, long bitprec)
{
  return mellininv(s, gel(K, 1), gel(K, 2), gel(K, 3), gel(K, 4), bitprec);
}

GEN
gammamellininvrt(GEN K, GEN s, long prec)
{
  return mellininv(s, gel(K, 1), gel(K, 2), gel(K, 3), gel(K, 4), prec2nbits(prec));
}
/* Initialize all necessary data for computing m-th
   derivative of inverse Mellin. */

GEN
gammamellininvderivinit_bitprec(GEN Vga, long m, long bitprec)
{
  pari_sp ltop = avma;
  const double C = 11;
  GEN VVS, VVL;  /* vec */
  GEN tmax;
  double E, EC2;
  if (!is_matvec_t(typ(Vga))) pari_err_TYPE("computeK",Vga);
  E = LOG2*bitprec; EC2=E/(C*C); tmax = dbltor(EC2);
  VVS = computeKderivsmallinit(Vga, m, C, bitprec);
  if (isvgaspec(Vga))
    VVL = computeKderivlargeinit0(Vga, m, 0);
  else
    VVL = computeKderivlargeinit(Vga, m, C, bitprec);
  return gerepilecopy(ltop, mkcol5(tmax, Vga, stoi(m), VVS, VVL));
}

GEN
gammamellininvderivinit(GEN Vga, long m, long prec)
{
  return gammamellininvderivinit_bitprec(Vga, m, prec2nbits(prec));
}

/* Compute inverse Mellin at s. K can either be a Vga, in which
   case the initialization data is computed, or an initialization
   data itself. In application to Lfuninit, this is not needed
   since only inverse Mellin at s^(d/2) is useful. */

GEN
gammamellininv_bitprec(GEN K, GEN s, long bitprec)
{
  pari_sp ltop = avma;
  GEN s2d, p1;
  if (typ(K) == t_VEC)
    K = gammamellininvinit_bitprec(K, bitprec);
  else if (typ(K) != t_COL || lg(K) != 5)
    pari_err_TYPE("gammamellininv", K);
  s2d = gpow(s, gdivgs(gen_2, lg(gel(K, 2))-1), nbits2prec(bitprec));
  p1 = gammamellininvrt_bitprec(K, s2d, bitprec);
  return gerepileupto(ltop, p1);
}

GEN
gammamellininv(GEN K, GEN s, long prec)
{
  return gammamellininv_bitprec(K, s, prec2nbits(prec));
}

/* Compute m-th derivative of inverse Mellin at s^(d/2)
   using initialization data, which contains m = gel(K, 3). */

GEN
gammamellininvderivrt_bitprec(GEN K, GEN s, long bitprec)
{
  return mellininvderiv(s, gel(K, 1), gel(K, 2), gel(K, 3), gel(K, 4), gel(K, 5), bitprec);
}

GEN
gammamellininvderivrt(GEN K, GEN s, long prec)
{
  return mellininvderiv(s, gel(K, 1), gel(K, 2), gel(K, 3), gel(K, 4), gel(K, 5), prec2nbits(prec));
}

/* Compute m-th derivative of inverse Mellin at s. K can either be a Vga,
   in which case the initialization data is computed, or an initialization
   data itself. */

GEN
gammamellininvderiv_bitprec(GEN K, long m, GEN s, long bitprec)
{
  pari_sp ltop = avma;
  GEN s2d, p1;
  if (typ(K) == t_VEC)
    K = gammamellininvderivinit_bitprec(K, m, bitprec);
  else if (typ(K) != t_COL || lg(K) != 6)
    pari_err_TYPE("gammamellininvderiv", K);
  s2d = gpow(s, gdivgs(gen_2, lg(gel(K, 2))-1), nbits2prec(bitprec));
  p1 = gammamellininvderivrt_bitprec(K, s2d, bitprec);
  return gerepileupto(ltop, p1);
}

GEN
gammamellininvderiv(GEN K, long m, GEN s, long prec)
{
  return gammamellininvderiv_bitprec(K, m, s , prec2nbits(prec));
}

/******************************************************/
/* Second part: computations only involving $\Th(t)$. */
/******************************************************/

GEN
lfun_get_an(GEN Ldata) { return gel(Ldata, 1); }

GEN
lfun_get_selfdual(GEN Ldata) { return gel(Ldata, 2); }

GEN
lfun_get_gammavec(GEN Ldata) { return gel(Ldata, 3); }

long
lfun_get_degree(GEN Ldata) { return lg(gel(Ldata, 3))-1; }

long
lfun_get_weight(GEN Ldata) { return itos(gel(Ldata, 4)) + 1; }

GEN
lfun_get_conductor(GEN Ldata) { return gel(Ldata, 5); }

GEN
lfun_get_rootno(GEN Ldata) { return gel(Ldata, 6); }

GEN
lfun_get_residue(GEN Ldata) { return lg(Ldata) == 7 ? NULL: gel(Ldata, 7); }

GEN
lfuninit_get_step(GEN vv) { return gel(vv, 1);}

long
lfuninit_get_precision(GEN vv) {return gprecision(gel(vv, 1));}

GEN
lfuninit_get_pol(GEN vv) { return gel(vv, 2);}

GEN
lfuninit_get_Residue(GEN vv) { return gel(vv, 3);}

GEN
lfuninit_get_ehk(GEN vv) { return gel(vv, 4);}

long
lfuninit_get_maxt(GEN vv) { return itos(gel(vv, 5));}

long
lfuninit_get_maxs(GEN vv) { return itos(gel(vv, 6));}

static GEN
gamma_R(GEN s, long prec)
{
  pari_sp ltop = avma;
  GEN p2 = gdivgs(s, 2);
  GEN p1 = gdiv(ggamma(p2, prec), gpow(mppi(prec), p2, prec));
  return gerepileupto(ltop, p1);
}

static GEN
gammaproduct(GEN Vga, GEN s, long prec)
{
  pari_sp ltop = avma;
  long d;
  GEN pr, t;
  long ct;
  long j;
  GEN rt;  /* int */
  if (!is_matvec_t(typ(Vga))) pari_err_TYPE("gammaproduct",Vga);
  d = lg(Vga)-1; pr = gen_1; ct = 0;
  for (j = 1; j <= d; ++j)
  {
    t = gadd(s, gel(Vga, j)); rt = ground(greal(gdivgs(t, 2)));
    if (cmpis(rt, 0) <= 0 && gequal(gdivgs(t, 2), rt))
    {
      long srt = itos(negi(rt));
      ++ct;
      pr = gmul(pr, gdivsg(odd(srt)? -2: 2, mpfact(srt)));
    }
    else pr = gmul(pr, gamma_R(t, prec));
  }
  if (ct == 0) return gerepileupto(ltop, pr);
  else
  {
    if (ct >= 2) return gerepilecopy(ltop, mkvec2(mkoo(), mkoo()));
    else return gerepilecopy(ltop, mkvec2(mkoo(), pr));
  }
}

/* Initialization for all Theta and L function computations. */
/* Set fl=0 if Theta is never used directly, e.g., no root number,
residue, or conductor computation. */

long
Lfunthetaneed_bitprec(GEN Ldata, GEN tinf/*=1*/, long bitprec)
{
  GEN Vga;
  long k, d;
  double A, E, N, suppl, L;
  if (!is_matvec_t(typ(Ldata))) pari_err_TYPE("Lfunthetaneed",Ldata);
  if (lg(Ldata) == 3) Ldata = gel(Ldata, 1);
  if (tinf == NULL) tinf = gen_1;
  Vga = lfun_get_gammavec(Ldata); k = lfun_get_weight(Ldata);
  N = gtodouble(lfun_get_conductor(Ldata)); d = lg(Vga)-1;
  A = gtodouble(gammavec_expo(Vga));
  E = LOG2*bitprec;
  suppl = k - 1.; if (lg(Ldata) == 7) suppl = suppl/2.;
  E += suppl*log(N)/2; A += suppl;
  if (!gequal0(gimag(tinf)))
  {
    tinf = gmul(gcos(garg(tinf, LOWDEFAULTPREC), LOWDEFAULTPREC), gabs(tinf, LOWDEFAULTPREC));
  }
  L = ceil(pow(E/(d*PI)+(A/(2*PI))*log(E/(d*PI)),d/2.)*sqrt(N)/gtodouble(tinf))+5;
  return (long)L;
}
  
long
Lfunthetaneed(GEN Ldata, GEN tinf/*=1*/, long prec)
{
  return Lfunthetaneed_bitprec(Ldata, tinf, prec2nbits(prec));
}
 
long
Lfunneed_bitprec(GEN Ldata, long maxt, long maxs, GEN tinf, long bitprec)
{
  long d, bitprecnew;
  if (!is_matvec_t(typ(Ldata))) pari_err_TYPE("Lfunneed",Ldata);
  if (!maxt) maxt = 50;
  if (!maxs) maxs = 10;
  if (lg(Ldata) == 3) Ldata = gel(Ldata, 1);
  d = lg(lfun_get_gammavec(Ldata))-1;
  bitprecnew = bitprec +(PI/(4*LOG2))*d*labs(maxt);
  return Lfunthetaneed_bitprec(Ldata, tinf, bitprecnew);
}

long
Lfunneed(GEN Ldata, long maxt, long maxs, GEN tinf, long prec)
{
  return Lfunneed_bitprec(Ldata, maxt, maxs, tinf, nbits2prec(prec));
}

GEN
dirkilleuler_shallow(GEN v, GEN p)
{
  long lv = lg(v), k, ip = itos(p);
  for (k = ip; k < lv; k += ip) gel(v, k) = gen_0;
  return v;
}

GEN
dirkilleuler(GEN v, GEN p)
{
  return dirkilleuler_shallow(gcopy(v), p);
}

GEN
dirmuleuler_shallow(GEN v, GEN p, GEN pol)
{
  long l = poldegree(pol, -1), ip = itos(p), lv = lg(v), k;
  for (k = ip; k < lv; k += ip)
  {
    pari_sp btop = avma;
    GEN s;
    long pfm, f;
    pfm = k;
    f = 0; s = gen_0;
    while(pfm%ip == 0 && (f < l))
    {
      f++; pfm /= ip; 
      s = gadd(s, gmul(polcoeff0(pol, f, -1), gel(v, pfm)));
    }
    gel(v, k) = gsub(gel(v, k), s);
    if (gc_needed(btop, 1))
      v = gerepilecopy(btop, v);
  }
  return v;
}

GEN
dirmuleuler(GEN v, GEN p, GEN pol)
{
  return dirmuleuler_shallow(gcopy(v), p, pol);
}

GEN
dirseteuler_shallow(GEN v, GEN p, GEN pol)
{
  return dirmuleuler_shallow(dirkilleuler_shallow(v, p), p, pol);
}

GEN
dirseteuler(GEN v, GEN p, GEN pol)
{
  return dirseteuler(gcopy(v), p, pol);
}

static GEN
localfactor(void *E, GEN p)
{
  GEN v = (GEN)E;
  GEN L = gel(v, 1);
  GEN a = gel(v, 2);
  return ginv(closure_callgen2(a, p, stoi(logint(L, p, NULL))));
}

GEN
direxpand(GEN a, long L)
{
  pari_sp ltop = avma;
  long ta, ca, n;
  ta = typ(a);
  if (ta == t_CLOSURE)
  {
    ca = closure_arity(a);
    if (ca == 1) 
    {
      GEN vecan = cgetg(L+1, t_VEC);
      for (n = 1; n <= L; ++n) gel(vecan, n) = closure_callgen1(a, stoi(n));
      return vecan;
   } /* TODO: catch error if a(L) too large */
    else
    {
      GEN GL = stoi(L);
      void *E = (void*)mkvec2(GL, a);
      if (ca != 2) pari_err(e_MISC, " Incorrect arity in direxpand");
      return direuler(E, localfactor, gen_2, GL, GL);
    }
  }
  else if(ta == t_VEC || ta == t_COL)
  {
    long la = lg(a)-1, t1;
    if (la == 0) pari_err(e_MISC, "empty vector in direxpand");
    t1 = typ(gel(a, 1));
    if (t1 == t_CLOSURE || t1 == t_VEC || t1 == t_COL)
    {
      GEN dir;
      long i;
      dir = direxpand(gel(a, 1), L);
      for (i = 2; i <= la; ++i)
      {
	GEN tmp = gel(a, i);
	if ((typ(tmp) != t_VEC && typ(tmp) != t_COL) || (lg(tmp) != 3))
	  pari_err(e_MISC, "wrong format for exceptional primes");
	dir = dirseteuler_shallow(dir, gel(tmp, 1), gel(tmp, 2));
      }
      return gerepilecopy(ltop, dir);
    }
    else
    {
      long la = lg(a)-1;
      if (la < L)
      {
	pari_warn(warner, "vector too short, results may be imprecise");
	return gcopy(a);
      }
      else
      {
	GEN dir = cgetg(L+1, t_VEC);
	long i;
	for (i = 1; i <= L; ++i) gel(dir, i) = gcopy(gel(a, i));
	return dir;
      }
    }
  }
  else 
    pari_err(e_MISC, "wrong format in direxpand");
  return gen_0;
}

GEN
Lfunthetainit_bitprec(GEN Ldata, GEN tinf/*=1*/, long bitprec)
{
  pari_sp ltop = avma;
  long k, prec, L;
  GEN Vga, r, R, K, N, vecan;
  if (!is_matvec_t(typ(Ldata))) pari_err_TYPE("Lfunthetainit",Ldata);
  if (lg(Ldata) == 3) Ldata = gel(Ldata, 1);
  Vga = lfun_get_gammavec(Ldata);
  k = lfun_get_weight(Ldata); N = lfun_get_conductor(Ldata);
  L = Lfunthetaneed_bitprec(Ldata, tinf, bitprec);
  K = gammamellininvinit_bitprec(Vga, bitprec); R = gen_0;
  r = lg(Ldata) <= 7? gen_0: gel(Ldata, 7);
  prec = nbits2prec(bitprec);
  if (!gequal0(r))
    R = gmul(gmul(r, gpow(N, gdivgs(stoi(k), 2), prec)), gammaproduct(Vga, stoi(k), prec));
  vecan = direxpand(lfun_get_an(Ldata), L);
  return gerepilecopy(ltop, mkvec4(vecan, K, R, stoi(bitprec)));
}

GEN
Lfunthetainit(GEN Ldata, GEN tinf/*=1*/, long prec)
{
  return Lfunthetainit_bitprec(Ldata, tinf, prec2nbits(prec));
}

/* return [1^(2/d), 2^(2/d),...,lim^(2/d)] if fl = 0,
   [1^(2/d), 3^(2/d), ..., N^(2/d)] if fl = 1, where N = 2*lim\2-1. */

static GEN
mkvroots(long d, long lim, long fl, long prec)
{
  pari_sp ltop = avma;
  GEN v, d2, pinit;
  long n, stq;
  if (d <= 2)
  {
    long d2s = 2/d;
    if (fl)
    {
      long ll = lim/2;
      v = cgetg(ll + 1, t_VEC);
      for (n = 1; n <= ll; ++n)
        gel(v, n) = gpowgs(stoi(2*n-1), d2s);
    }
    else
    {
      v = cgetg(lim + 1, t_VEC);
      for (n = 1; n <= lim; ++n)
        gel(v, n) = gpowgs(stoi(n), d2s);
    }
    return gerepileupto(ltop, v);
  }
  if (d == 4)
  {
    if (fl)
    {
      long ll = lim/2;
      v = cgetg(ll + 1, t_VEC);
      for (n = 1; n <= ll; ++n)
        gel(v, n) = gsqrt(stoi(2*n-1), prec);
    }
    else
    {
      v = cgetg(lim + 1, t_VEC);
      for (n = 1; n <= lim; ++n)
        gel(v, n) = gsqrt(stoi(n), prec);
    }
    return gerepileupto(ltop, v);
  }
  if (fl) {pinit = stoi(3); stq = 2;} else {pinit = gen_2; stq = 1;}
  v = cgetg(lim + 1, t_VEC);
  for (n = 1; n <= lim; ++n) gel(v, n) = gen_1;
  d2 = gdivgs(gen_2, d);
  {
    forprime_t iter;          /* forprime */
    forprime_init(&iter, pinit, stoi(lim));;
    {
      pari_sp btop = avma;
      GEN gp, tmp, tmpq;
      long p, q, n, limp;
      while ((gp = forprime_next(&iter)))
      {
        p = itos(gp); limp = lim/p + 1;
        tmp = gpow(gp, d2, prec); q = p; tmpq = tmp;
        {
          pari_sp btop = avma;
          while (1)
          {
            for (n = q; n <= lim; n+=stq*q)
            {
              if ((n/q) % p)
                gel(v, n) = gmul(gel(v, n), tmpq);
              if (gc_needed(btop, 1))
                gerepileall(btop, 1, &v);
            }
            if (q >= limp)
              break;
            q *= p;
            tmpq = gmul(tmpq, tmp);
          }
          if (gc_needed(btop, 1))
            gerepileall(btop, 2, &v, &tmpq);
        }
        if (gc_needed(btop, 1))
          gerepileall(btop, 4, &v, &tmp, &gp, &tmpq);
      }
    }
  }
  if (!fl)
    return gerepilecopy(ltop, v);
  else
  {
    GEN p10;
    long ll = lim/2;
    p10 = cgetg(ll + 1, t_VEC);
    for (n = 1; n <= ll; ++n)
      gel(p10, n) = gel(v, 2*n-1);
    return gerepilecopy(ltop, p10);
  }
  avma = ltop;
  return gen_0;
}

/* return [x^1,x^4,...,x^{n^2}] */

GEN
gsqrpowers(GEN q, long n)
{
  pari_sp av = avma;
  GEN q1 = q, q2 = gsqr(q);
  long i;
  GEN v = cgetg(n+1, t_VEC);
  gel(v, 1) = q;
  for (i = 2; i <= n ; ++i)
  {
    q1 = gmul(q1, q2); q = gmul(q, q1);
    gel(v, i) = q;
  }
  return gerepilecopy(av, v);
}

/* $Theta_0(t)=\sum_{n\ge1}a(n)K(nt)$. */

GEN
Lfuntheta0_bitprec(GEN Ldata, GEN t, GEN thetainit, long bitprec)
{
  pari_sp ltop = avma;
  long L, limt, d;
  GEN K, vecan, Vga;
  GEN S;
  long n, prec;
  if (!is_matvec_t(typ(Ldata))) pari_err_TYPE("Lfuntheta0",Ldata);
  if (lg(Ldata) == 3) Ldata = gel(Ldata, 1);
  if (!thetainit) 
  {
    if (!bitprec) 
      pari_err(e_MISC, "need thetainit and/or bitprec in Lfuntheta0");
    thetainit = Lfunthetainit_bitprec(Ldata, gen_1, bitprec);
  }
  else 
  {
    long bitprecnew = itos(gel(thetainit, 4));
    if (bitprec > bitprecnew)
      thetainit = Lfunthetainit_bitprec(Ldata, gen_1, bitprec);
    else bitprec = bitprecnew;
  }
  vecan = gel(thetainit, 1); K = gel(thetainit, 2);
  L = lg(vecan)-1;
  limt = minss(L, itos(gceil(gdivsg(L, gabs(t, LOWDEFAULTPREC)))));
  Vga = lfun_get_gammavec(Ldata); d = lg(Vga) - 1;
  prec = nbits2prec(bitprec);
  S = gen_0;
  if (d == 1)
  {
    pari_sp btop;
    GEN q = gexp(gmul(negr(mppi(prec)), gsqr(t)), prec);
    GEN vexp = gsqrpowers(q, limt);
    btop = avma;
    for (n = 1; n <= limt; ++n)
    {
      S = gadd(S, gmul(gmul(gel(vecan, n), gpow(gmulsg(n, t), gel(Vga, 1), prec)), gel(vexp, n)));
      if (gc_needed(btop, 1))
        S = gerepilecopy(btop, S);
    }
    return gerepileupto(ltop, gmulsg(2, S));
  }
  if (d == 2 && gequal1(gabs(gsub(gel(Vga, 1), gel(Vga, 2)), prec)))
  {
    GEN q = gexp(gmul(mulsr(-2, mppi(prec)), t), prec);
    GEN v = vecmin(Vga);
    for (n = limt; n >= 1; --n)
      S = gadd(gmul(gpow(gmulsg(n, t), v, prec), gel(vecan, n)), gmul(q, S));
    return gerepileupto(ltop, gmul(gmulsg(2, q), S));
  }
  else
  {
    GEN d2 = gdivgs(gen_2, d);
    for (n = 1; n <= limt; ++n)
    {
      GEN an = gel(vecan, n);
      if (!gequal0(an))
	S = gadd(S, gmul(an, gammamellininvrt_bitprec(K, gpow(gmulsg(n, t), d2, prec), bitprec)));
    }
    return gerepileupto(ltop, S);
  }
}

GEN
Lfuntheta0(GEN Ldata, GEN t, GEN thetainit, long prec)
{
  return Lfuntheta0_bitprec(Ldata, t, thetainit, prec2nbits(prec));
}

/* $Theta(t)=\sum_{n\ge1}a(n)K(nt/N^(1/2))$. */

GEN
Lfuntheta_bitprec(GEN Ldata, GEN t, GEN thetainit, long bitprec)
{
  pari_sp ltop = avma;
  GEN p1;
  if (!thetainit)
  {
    if (!bitprec)
      pari_err(e_MISC, "need thetainit and/or bitprec in Lfuntheta");
  }
  else
    bitprec = maxss(bitprec, itos(gel(thetainit, 4)));
  if (lg(Ldata) == 3) Ldata = gel(Ldata, 1);
  p1 = Lfuntheta0_bitprec(Ldata, gdiv(t, gsqrt(lfun_get_conductor(Ldata), nbits2prec(bitprec))), thetainit, bitprec);
  return gerepileupto(ltop, p1);
}

GEN
Lfuntheta(GEN Ldata, GEN t, GEN thetainit, long prec)
{
  return Lfuntheta_bitprec(Ldata, t, thetainit, prec2nbits(prec));
}

/* Lfuntheta for t=sqrt(2) and t=1/sqrt(2) simultaneously */
/* If vv is set keep the current accuracy, otherwise increase
it to perform the computation. */

GEN
Lfunthetaspec_bitprec(GEN Ldata, GEN thetainit, long bitprec)
{
  pari_sp ltop = avma;
  long L, prec;
  GEN vK, t, Vga, vecan, K;
  GEN tv2, tv12, va, d2;
  long n, d;
  long l3;
  if (!is_matvec_t(typ(Ldata))) pari_err_TYPE("Lfunthetaspec",Ldata);
  if (lg(Ldata)== 3) Ldata = gel(Ldata, 1);
  if (!thetainit)
  {
    if (!bitprec)
      pari_err(e_MISC, "need thetainit and/or bitprec in Lfunthetaspec");
    bitprec += BITS_IN_LONG;
    thetainit = Lfunthetainit_bitprec(Ldata, gen_1, bitprec);
  }
  else 
  {
    long bitprecnew = itos(gel(thetainit, 4));
    if (bitprec > bitprecnew)
      thetainit = Lfunthetainit_bitprec(Ldata, gen_1, bitprec);
    else bitprec = bitprecnew;
  }
  prec = nbits2prec(bitprec);
  Vga = lfun_get_gammavec(Ldata); d = lg(Vga)-1;
  if (d == 1 || (d == 2 && gequal1(gabs(gsub(gel(Vga, 1), gel(Vga, 2)), prec))))
  {
    GEN v2 = gsqrt(gen_2, prec), v12 = gmul2n(v2, -1);
    GEN p6 = cgetg(3, t_VEC);
    gel(p6, 1) = Lfuntheta_bitprec(Ldata, v2,  thetainit, bitprec);
    gel(p6, 2) = Lfuntheta_bitprec(Ldata, v12, thetainit, bitprec);
    return gerepileupto(ltop, p6);
  }
  vecan = gel(thetainit, 1); K = gel(thetainit, 2); L = lg(vecan)-1;
  t = ginv(gsqrt(gmul2n(lfun_get_conductor(Ldata), 1), prec));
  l3 = L/2;
  va = cgetg(L+1, t_VECSMALL);
  for (n = 1; n <= L; n++)
    va[n] = gequal0(gel(vecan, n)) ? 0 : 1;
  for (n = 1; n <= l3; n++)
    if (!gequal0(gel(vecan, n))) va[2*n] = 1;
  vK = cgetg(L+1, t_VEC); d2 = gdivgs(gen_2, d);
  for (n = 1; n <= L; ++n)
    gel(vK, n) = va[n] ? gammamellininvrt_bitprec(K, gpow(gmulsg(n, t), d2, prec), bitprec) : gen_0;
  tv2 = gen_0;
  for (n = 1; n <= l3; ++n)
    tv2 = gadd(tv2, gmul(gel(vecan, n), gel(vK, 2*n)));
  tv12 = gen_0;
  for (n = 1; n <= L; ++n)
    tv12 = gadd(tv12, gmul(gel(vecan, n), gel(vK, n)));
  return gerepilecopy(ltop, mkvec2(tv2, tv12));
}

GEN
Lfunthetaspec(GEN Ldata, GEN thetainit, long prec)
{
  return Lfunthetaspec_bitprec(Ldata, thetainit, prec2nbits(prec));
}

/* Function to round root number if close to 1. */

static GEN
ropm1(GEN rootno, long prec)
{
  long tx = typ(rootno);
  if (tx == t_INT) return rootno;
  if ((tx == t_FRAC) || (tx == t_REAL) || (tx == t_COMPLEX))
  {
    long bitprec = prec2nbits(prec);
    GEN eps = gpowgs(stor(2, prec), -bitprec/2);
    GEN r = ground(rootno);
    if (gcmp(gabs(gsub(rootno, r), prec), eps) < 0)
      return r;
    else return rootno;
  }
  return rootno;
}

/* Compute both the root number and the residues */
/* Returns [r,R,w]. If vv is set, keep the current accuracy,
otherwise increase it to perform the computation. */

GEN
Lfunrootres_bitprec(GEN Ldata, GEN thetainit, long bitprec)
{
  pari_sp ltop = avma;
  GEN Vga, N, rootno, r, R, a, b, c, d, e, f, dete, Nk, th1, th2, res;
  long k;
  GEN tv2, tv12, p2k;
  GEN h, hi, h2;
  long prec;
  if (!is_matvec_t(typ(Ldata))) pari_err_TYPE("Lfunrootres",Ldata);
  if (thetainit && !is_matvec_t(typ(thetainit))) 
    pari_err_TYPE("Lfunrootres",thetainit);
  if (lg(Ldata) == 3) Ldata = gel(Ldata, 1);
  if (!lfun_get_residue(Ldata))
  {
    rootno = lfun_get_rootno(Ldata);
    if (!gequal0(rootno))
      return gerepilecopy(ltop, mkvec3(gen_0, gen_0, rootno));
  }
  if (!thetainit)
  {
    if (!bitprec)
      pari_err(e_MISC, "need thetainit and/or bitprec in Lfunrootres");
    bitprec += BITS_IN_LONG;
    thetainit = Lfunthetainit_bitprec(Ldata, gen_1, bitprec);
  }
  else 
  {
    long bitprecnew = itos(gel(thetainit, 4));
    if (bitprec > bitprecnew)
      thetainit = Lfunthetainit_bitprec(Ldata, gen_1, bitprec);
    else bitprec = bitprecnew;
  }
  prec = nbits2prec(bitprec);
  k = lfun_get_weight(Ldata);
  if (!lfun_get_residue(Ldata))
  {
    GEN res = Lfuntheta_bitprec(Ldata, gen_1, thetainit, bitprec);
    GEN eps = gpowgs(stor(2, prec), -bitprec/2);
    if (gcmp(gabs(res, prec), eps) > 0)
      rootno = gdiv(res,gconj(res));
    else
    {
      res = Lfunthetaspec_bitprec(Ldata, thetainit, bitprec);
      tv2 = gel(res, 1); tv12 = gel(res, 2);
      rootno = gmul(gpow(gen_2, gdivgs(stoi(-k), 2), prec),
          gdiv(tv12, gconj(tv2)));
    }
    return gerepilecopy(ltop, mkvec3(gen_0, gen_0, ropm1(rootno, prec)));
  }
  Vga = lfun_get_gammavec(Ldata);
  N = lfun_get_conductor(Ldata);
  rootno = lfun_get_rootno(Ldata); r = lfun_get_residue(Ldata);
  Nk = gmul(gpow(N, gdivgs(stoi(k), 2), prec), gammaproduct(Vga, stoi(k), prec));
  if (gequalm1(rootno))
  {
    if (!gequal0(r))
    {
      return gerepilecopy(ltop, mkvec3(r, gmul(Nk, r), gen_m1));
    } else
    {
      GEN R = Lfuntheta_bitprec(Ldata, gen_1, thetainit, bitprec);
      return gerepilecopy(ltop, mkvec3(gdiv(R, Nk), R, gen_m1));
    }
  }
  res = Lfunthetaspec_bitprec(Ldata, thetainit, bitprec);
  tv2 = gel(res, 1); tv12 = gel(res, 2);
  p2k = int2n(k);
  a = gconj(gsub(gmul(p2k, tv2), tv12));
  b = subis(p2k, 1);
  e = gmul(gpow(gen_2, gdivgs(stoi(k), 2), prec), gsub(tv12, tv2));
  if (!gequal0(r))
  {
    R = gmul(Nk, r);
    if (gequal0(rootno)) rootno = gdiv(gsub(e, gmul(b, R)), a);
    return gerepilecopy(ltop, mkvec3(r, R, ropm1(rootno, prec)));
  }
  if (!gequal0(rootno))
  {
    R = gdiv(gsub(e, gmul(a, rootno)), b);
    return gerepilecopy(ltop, mkvec3(gdiv(R, Nk), R, rootno));
  }
  h  = mkfrac(stoi(11),stoi(10));
  hi = mkfrac(stoi(10),stoi(11));
  h2 = mkfrac(stoi(121),stoi(100));
  th1 = Lfuntheta_bitprec(Ldata, h,  thetainit, bitprec);
  th2 = Lfuntheta_bitprec(Ldata, hi, thetainit, bitprec);
  c = gconj(gsub(gmul(gpowgs(h2, k), th1), th2));
  d = gsubgs(gpowgs(h2, k), 1);
  f = gmul(gpowgs(h, k), gsub(th2, th1));
  dete = gsub(gmul(a, d), gmul(b, c));
  rootno = gdiv(gsub(gmul(d, e), gmul(b, f)), dete);
  R =   gdiv(gsub(gmul(a, f), gmul(c, e)), dete);
  return gerepilecopy(ltop, mkvec3(gdiv(R, Nk), R, ropm1(rootno, prec)));
}

GEN
Lfunrootres(GEN Ldata, GEN thetainit, long prec)
{
  return Lfunrootres_bitprec(Ldata, thetainit, prec2nbits(prec));
}

/* Lfunconductor */

GEN
fun_th0(GEN t, GEN r, GEN k, GEN LD, GEN vv, long prec)
{
  pari_sp ltop = avma;
  GEN p1;
  p1 = gadd(gmul(gneg(r), gpow(t, gneg(k), prec)), Lfuntheta0(LD, t, vv, prec));
  return gerepileupto(ltop, p1);
}

GEN
fun_g(GEN N, GEN w2, GEN th0, long prec)
{
  pari_sp ltop = avma;
  GEN p1;
  p1 = gimag(gmul(w2, closure_callgen1(th0, ginv(gsqrt(N, prec)))));
  return gerepileupto(ltop, p1);
}

/* I prefer my own derivative routine. */

GEN
myder(GEN th, GEN a, long prec)
{
  pari_sp ltop = avma;
  long precinit, bitprec;
  GEN eps, res;
  precinit = prec; bitprec = prec2nbits(prec); prec = nbits2prec(3*bitprec/2);
  eps = gpowgs(stor(2, prec), -bitprec/2);
  res = gdiv(gsub(closure_callgen1(th, gadd(a, eps)), closure_callgen1(th, gsub(a, eps))), gmulsg(2, eps));
  return gerepileupto(ltop, gprec(res, precinit));
}

GEN
fun_th1(GEN t, GEN th0, long prec)
{
  pari_sp ltop = avma;
  return gerepileupto(ltop, myder(th0, t, prec));
}

GEN
anon_7(GEN N, GEN w2, GEN k, GEN th0, GEN th1, long prec)
{
  pari_sp ltop = avma;
  GEN p1, sqN, sqNi;
  sqN = gsqrt(N, prec); sqNi = ginv(sqN);
  p1 = greal(gmul(w2, gadd(gmul(k, closure_callgen1(th0, sqNi)), gdiv(gmulsg(2, closure_callgen1(th1, sqNi)), sqN))));
  return gerepileupto(ltop, p1);
}

static GEN
wrap_anon_75(void * _cargs, GEN N)
{
  GEN _args = (GEN) _cargs;
  return closure_callgen1(gel(_args,1), N);
}

GEN
Lfunconductor(GEN Ldata, GEN maxcond, long plotfl, GEN steps, long prec)
{
  pari_sp ltop = avma;
  long precnew;
  GEN LD, Vga, gk, eno, vv, r, th0, th1, w2, g, a, b, abi, c, cr, w, st;
  GEN g01, geps;
  if (!maxcond) maxcond = stoi(10000);
  if (!steps) steps = stoi(15);
  if (lg(Ldata) == 3) Ldata = gel(Ldata, 1);
  if (gequal0(lfun_get_rootno(Ldata)) || ((lg(Ldata) >= 8) && gequal0(lfun_get_residue(Ldata))))
  {
    GEN tmp;
    tmp = Lfunrootres(Ldata, NULL, prec);
    Ldata = gcopy(Ldata);
    if (gequal0(lfun_get_rootno(Ldata))) gel(Ldata, 6) = gel(tmp, 3);
    if ((lg(Ldata) >= 8) && gequal0(lfun_get_residue(Ldata))) gel(Ldata, 7) = gel(tmp, 1);
  }
  if (typ(maxcond) != t_VEC)
    maxcond = mkvec2(gdivgs(stoi(9), 10), gcopy(maxcond));
  LD = gcopy(Ldata);
  Vga = lfun_get_gammavec(LD); gk = stoi(lfun_get_weight(LD)); eno = lfun_get_rootno(LD);
  gel(LD, 5) = gdiventgs(gceil(gel(maxcond, 2)), 4);
  precnew = nbits2prec(3*prec2nbits(prec)/2);
  w2 = ginv(gsqrt(eno, precnew));
  if (lg(Ldata) == 7) r = gen_0;
  else r = lfun_get_residue(Ldata);
  vv = Lfunthetainit(LD, gen_1, precnew);
  if (!gequal0(r)) r = gmul(r, gammaproduct(Vga, gk, prec));
  th0 = strtoclosure("fun_th0", 4, r, gk, LD, vv);
  g01 = strtor("0.1", prec); geps = strtor("0.0000000001", prec);
  if (gcmp(gabs(gimag(gmul(gmul(w2, gexp(gmul(gdivgs(gk, 2), g01), prec)), closure_callgen1(th0, mpexp(g01)))), prec), geps) > 0)
    g = strtoclosure("fun_g", 2, w2, th0);
  else
  {
    th1 = strtoclosure("fun_th1", 1, th0);
    g = strtoclosure("anon_7", 4, w2, gk, th0, th1);
  }
  if (odd(plotfl))
  {
    /*    myploth(gel(maxcond, 1), gel(maxcond, 2), g); */
    return gerepileupto(ltop, cgetg(1, t_VEC));
  }
  w = cgetg(1, t_VEC);
  abi = gel(maxcond, 1);
  a = closure_callgen1(g, abi);
  st = gpow(gsub(gel(maxcond, 2), gel(maxcond, 1)), ginv(steps), prec);
  /* we try only steps steps geometrically. */
  {
    pari_sp btop = avma;
    while (gcmp(abi, gel(maxcond, 2)) < 0)
    {
      b = closure_callgen1(g, gmul(st, abi));
      if (gcmpgs(gmul(a, b), 0) < 0)
      {
        c = zbrent(mkvec(g), wrap_anon_75, abi, gmul(st, abi), prec);
        if (plotfl & 2) w = concat(w, c);
        else
        {
          cr = ground(c);
          if (gcmp(gabs(gsub(c, cr), prec), strtor("0.000001", prec)) < 0)
          {
            if (typ(gel(maxcond, 2)) == t_INT)
              w = concat(w, cr);
            else
              w = concat(w, gprec(c, 19));
          }
        }
      }
      abi = gmul(st, abi);
      a = b;
      if (gc_needed(btop, 1))
        gerepileall(btop, 6, &a, &b, &abi, &c, &cr, &w);
    }
  }
  if (lg(w) == 2)
    return gerepilecopy(ltop, gel(w, 1));
  else
    return gerepileupto(ltop, w);
  avma = ltop;
  return gen_0;
}

/********************************************************/
/* Third Part: Computation of $L$-Functions             */
/* The function Lfuninit returns a 2-component        */
/* vector [Ldata (complete), Technical data]            */
/* In all L-function programs one can give either only  */
/* an Ldata (complete or not), or this 2-component vec. */
/* maxt is the maximum abs. imaginary part for which    */
/* L(s) will be computed, maxs the max. abs real part.  */
/********************************************************/

GEN
Lfuninit_bitprec(GEN Ldata, long maxt, long maxs, long bitprec)
{
  pari_sp ltop = avma;
  GEN vecan, K, R, h;
  long k1, M, L, k, d, fle, flr;
  GEN sqN, q, qk, poqk, ehk, pol, eno, vv, Vga, r;
  GEN sqNd, d2d, h2d, d2, vroots, eh2d, tmp0;
  double A, Ap, E, Ep, hd, X1, logN, LL/*, exsig*/;
  long N, D, NEWD, prec;
  GEN r0, R0, eno0, mvec, tmp, fa, vecc;
  long v, m0, v0, lim1, qq, rr, l1;
  long i;
  long m, sig;
  GEN p8, tinf;
  if (!is_matvec_t(typ(Ldata))) pari_err_TYPE("Lfuninit",Ldata);
  if (!maxt) maxt = 50;
  if (!maxs) maxs = 10;
  if (!bitprec) bitprec = 128;
  if (lg(Ldata) == 3)
  {
    vv = gel(Ldata, 2);
    if ((lfuninit_get_maxt(vv) >= maxt) && (lfuninit_get_maxs(vv) >= maxs))
      return gerepilecopy(ltop, Ldata);
    else Ldata = gel(Ldata, 1);
  }
  maxt = maxss(maxt, 2);
  Vga = lfun_get_gammavec(Ldata);
  k = lfun_get_weight(Ldata);
  N = itos(lfun_get_conductor(Ldata));
  eno = lfun_get_rootno(Ldata);
  d = lg(Vga)-1; fle = 0; flr = 0;
  k1 = (double)(k - 1); if (lg(Ldata)!=8) k1/=2.;
  if (lg(Ldata) > 7)
  {
    r = gel(Ldata, 7);
    if (gequal0(r)) flr = 1;
  }
  else r = gen_0;
  if (gequal0(eno)) fle = 1;
  D = bitprec;
  NEWD = (long) ceil(D+(PI/(4*LOG2))*d*maxt);
  prec = nbits2prec(NEWD); E = LOG2*NEWD;
  sig = maxss(1, maxss(maxs, k - maxs));
  hd = d*PI*PI/(2*(E+maxdd(PI*labs(maxt)*d/2,(d*(sig-1)-1)*log(E))));
  m0 = (long)ceil(LOG2/hd);
  h  = divrs(mplog2(prec), m0);
  hd = LOG2/m0;
  /*  exsig = (sig-k/2.)/m0; */
  A  = gtodouble(gammavec_expo(Vga));
  Ap = (A+sig+k1)/(2*PI);
  logN = log(N);
  Ep = (E+(sig+k1)*logN/2)/(d*PI);
  X1 = Ep+Ap*log(Ep);
  M = (long) ceil((logN/2+d*log(maxdd(X1,Ap))/2)/hd)+5;
  //err_printf("E=%g sig=%d Ap=%g M=%d Ep=%g X1=%g\n",E,sig,Ap,M,Ep,X1);
  tinf= (fle || flr) ? gsqrt(ghalf, LOWDEFAULTPREC) : gen_1;
  vv = Lfunthetainit_bitprec(Ldata, tinf, NEWD);
  vecan = gel(vv, 1); K = gel(vv, 2); R = gel(vv, 3); L = lg(vecan)-1;
  if (fle || flr)
  {
    GEN p10;  /* vec */
    p10 = Lfunrootres_bitprec(Ldata, vv, NEWD);
    r0 = gel(p10, 1); R0 = gel(p10, 2); eno0 = gel(p10, 3);
    L = (long) ceil(L/sqrt(2));
    if (fle) eno = eno0;
    if (flr) {r = r0; R = R0;}
  }
  sqN = gsqrt(stoi(N), prec); q = mpexp(h); qk = gpow(q, gdivgs(stoi(k), 2), prec);
  poqk = gpowers(qk, M); gel(poqk, 1) = ghalf;
  d2 = gdivgs(gen_2, d); sqNd = gpow(sqN, d2, prec);
  d2d = gpow(gen_2, d2, prec); h2d = gdivgs(gmulsg(2, h), d);
  LL = log(L);
  vroots = mkvroots(d, L + 1, 1, prec);
  v0 = (long)(floor(LL/LOG2));
  l1 = v0 + 1;
  mvec = cgetg(v0+2, t_MAT);
  for (i = 1; i <= l1; ++i) gel(mvec, i) = cgetg(m0+1, t_COL);
  tmp0 = gen_1; eh2d = gexp(h2d, prec);
  for (rr = 0; rr < m0; ++rr)
  {
    long qq;
    tmp = tmp0; tmp0 = gmul(tmp0, eh2d);
    for (qq = 0; qq <= v0; ++qq)
    {
      pari_sp btop = avma, av2;
      GEN tmp2 = zerovec(qq + 1);
      double tmplim;
      long n2;
      tmplim = pow(gtodouble(tmp), d/2.);
      lim1 = (floor(L/tmplim) - 1)/2; if (lim1 < 0) lim1 = 0;
      fa = mpdiv(tmp, sqNd); tmp = gmul(tmp, d2d);
      av2 = avma;
      for (n2 = 0; n2 <= lim1; ++n2)
      {
        long l17 = qq + 1;
        long j, ind;
        GEN tmp3 = cgetg(l17+1, t_VEC);
        ind = 2*n2 + 1;
        for (j = 1; j <= l17; ++j, ind *= 2)
          gel(tmp3, j) = ind <= L ? gel(vecan, ind) : gen_0;
        if (!gequal0(tmp3))
          tmp2 = gadd(tmp2, gmul(gammamellininvrt_bitprec(K, mpmul(gel(vroots, n2 + 1), fa), NEWD), tmp3));
        if (gc_needed(av2, 1))
        {
          if (DEBUGMEM>1) pari_warn(warnmem,"Lfuninit, %ld/%ld/%ld",n2,rr,m0-1);
          tmp2 = gerepileupto(av2, tmp2);
        }
      }
      gerepileall(btop, 2, &tmp2, &tmp);
      gcoeff(mvec, rr + 1, qq + 1) = tmp2;
    }
  }
  if (DEBUGLEVEL>=1) pari_printf(" \n");
  vecc = cgetg(M + 2, t_VEC);
  for (m = 0; m <= M; ++m)
  {
    pari_sp btop = avma;
    GEN p20 = gen_0;
    long qp;
    qq = m/m0; rr = m%m0;
    v = (long) floor((LL-rr*hd)/LOG2);
    for (qp = qq; qp <= v; ++qp)
    {
      p20 = gadd(p20, gel(gcoeff(mvec, rr + 1, qp + 1), (qp - qq) + 1));
      if (gc_needed(btop, 1)) p20 = gerepilecopy(btop, p20);
    }
    gel(vecc, m + 1) = gerepileupto(btop, p20);
  }
  pol = cgetg(M + 3, t_POL);
  pol[1] = evalsigne(1) | evalvarn(0);
  for (m = 1; m <= M + 1; ++m)
    gel(pol, m+1) = gprec_w(gmul(gel(poqk, m), gel(vecc, m)), prec);
  pol = RgX_renormalize_lg(pol, M+3);
  ehk = invr(qk);
  Ldata = gcopy(Ldata);
  gel(Ldata, 6) = eno;
  if (lg(Ldata) > 7) gel(Ldata, 7) = r;
  p8 = mkvec2(Ldata, mkvecn(6, h, pol, R, ehk, stoi(maxt), stoi(maxs)));
  return gerepilecopy(ltop, p8);
}

GEN
Lfuninit(GEN Ldata, long maxt, long maxs, long prec)
{
  return Lfuninit_bitprec(Ldata, maxt, maxs, prec2nbits(prec));
}

static long
mustinit(GEN Ldata, GEN s)  /* bool */
{
  pari_sp ltop = avma;
  long l1;  /* bool */
  l1 = (lg(Ldata) > 3 || gcmp(gel(gel(Ldata, 2), 5), gabs(gimag(s), LOWDEFAULTPREC)) < 0) || gcmp(gel(gel(Ldata, 2), 6), gabs(greal(s), LOWDEFAULTPREC)) < 0;
  avma = ltop;
  return l1;
}

/* If flag is odd, return Lambda(s), otherwise L(s) */
/* If flag & 2, do not reinitialize except if truly necessary.
Do not use unless you know what you are doing. */

GEN
Lfun_bitprec(GEN Ldata, GEN s, long flag/*=0*/, long bitprec)
{
  pari_sp ltop = avma;
  GEN Vga, N, eno, Ldataf, vv, h, pol, R, ehk;
  long k, prec;
  GEN gas, z, zi, S, tmp, k2;
  long xx = fetch_user_var("x");
  if (!is_matvec_t(typ(Ldata))) pari_err_TYPE("Lfun",Ldata);
  if (!((flag & 2L) && lg(Ldata) == 3) && mustinit(Ldata, s))
  {
    long maxt = 1+(long)ceil(fabs(gtodouble(gimag(s))));
    long maxs = 1+(long)ceil(fabs(gtodouble(greal(s))));;
    Ldata = Lfuninit_bitprec(Ldata, maxt, maxs, bitprec);
  }
  Ldataf = gel(Ldata, 1);
  Vga = lfun_get_gammavec(Ldataf);
  k =  lfun_get_weight(Ldataf);
  N = lfun_get_conductor(Ldataf);
  eno = lfun_get_rootno(Ldataf);
  vv = gel(Ldata, 2);
  h = lfuninit_get_step(vv); prec = gprecision(h);
  pol = lfuninit_get_pol(vv);
  R = lfuninit_get_Residue(vv);
  ehk = lfuninit_get_ehk(vv);
  k2 = gdivgs(stoi(k), 2);
  z = gexp(gmul(h, gsub(s, k2)), prec);
  if (gequal(greal(s), k2))
  {
    tmp = gsubst(pol, xx, z); zi = gconj(z);
    S = gmul(h, gadd(tmp, gmul(eno, gconj(tmp))));
  }
  else
  {
    zi = ginv(z);
    S = gmul(h, gadd(gsubst(pol, xx, z), gmul(eno, gconj(gsubst(pol, xx, gconj(zi))))));
  }
  if (!gequal0(R))
  {
    if (gequalgs(s, k)) S = mkvec2(mkoo(), R);
    else
    {
      if (gequal0(s))
      {
        if (flag & 4L)
        {
          S = gadd(S, gmul(gmul(h, R), gadd(ginv(gsubgs(gmul(ehk, z), 1)), ghalf)));
          return gerepileupto(ltop, S);
        }
        else
          S = mkvec2(mkoo(), gmul(gneg(eno), gconj(R)));
      }
      else
        S = gadd(S, gadd(gmul(gmul(h, R), gadd(ginv(gsubgs(gmul(ehk, z), 1)), ghalf)), gmul(gmul(gmul(h, eno), gconj(R)), gadd(ginv(gsubgs(gmul(ehk, zi), 1)), ghalf))));
    }
  }
  if (flag&1L)
  {
    if (typ(S) == t_VEC) { avma = ltop; return mkoo(); }
    else return gerepilecopy(ltop, S);
  }
  gas = gammaproduct(Vga, s, prec);
  if (typ(S) == t_VEC)
  {
    if (typ(gas) == t_VEC)
    {
      if (gequal(gel(gas, 2), mkoo())) {avma = ltop; return gen_0;}
      else
      {
        GEN p3 = gdiv(gel(S, 2), gmul(gpow(N, gdivgs(s, 2), prec), gel(gas, 2)));
        return gerepileupto(ltop, p3);
      }
    }
    else return gerepilecopy(ltop, mkoo());
  }
  else if (typ(gas) != t_VEC)
  {
    GEN p5 = gdiv(S, gmul(gpow(N, gdivgs(s, 2), prec), gas));
    return gerepileupto(ltop, p5);
  }
  avma = ltop;
  return gen_0;
}

GEN
Lfun(GEN Ldata, GEN s, long flag/*=0*/, long prec)
{
  return Lfun_bitprec(Ldata, s, flag, prec2nbits(prec));
}

/* Derivatives */

/* $\Lambda^{(j_0)}(s)$. For $L^{(j_0)}(s)$ see Lfunderiv. */
/* If fl & 1, compute the vector of $\Lambda^{(j)}(s)$
for $0\le j\le j_0$. */
/* If fl & 4, and s=0 compute the derivatives of
$\Lambda(s)+eno*conj(R)/s$ instead. */

GEN
Lfunlambdaderiv(GEN Ldata, long j0, GEN s, long fl, long prec)
{
  pari_sp ltop = avma;
  GEN eno, ehk, Ldataf, vv, h, pol, R, z, zi, S, T = gen_0, vres;
  long j, k, l4 = 0;
  if (mustinit(Ldata, s))
  {
    long maxt = 1+(long)ceil(fabs(gtodouble(gimag(s))));
    long maxs = 1+(long)ceil(fabs(gtodouble(greal(s))));;
    Ldata = Lfuninit(Ldata, maxt, maxs, prec);
  }
  if (j0 == 0)
  {
    long l5;
    l5 = (fl%8) >= 4 ? 5 : 1;
    S = Lfun(Ldata, s, l5, prec);
    if (odd(fl)) return gerepilecopy(ltop, mkvec(S));
    else return gerepileupto(ltop, S);
  }
  Ldataf = gel(Ldata, 1); vv = gel(Ldata, 2);
  k =  lfun_get_weight(Ldataf);
  eno = lfun_get_rootno(Ldataf);
  h = lfuninit_get_step(vv);
  pol = lfuninit_get_pol(vv);
  R = lfuninit_get_Residue(vv);
  ehk = lfuninit_get_ehk(vv);
  if (!gequal0(R))
  {
    if (gequal(s, stoi(k)) || (gequal0(s) && (fl&4L)==0))
    {
      avma = ltop;
      if (odd(fl))
        retconst_vec(j0+1, mkoo());
      else
        return mkoo();
    }
    if (!gequal0(s))
      pol = gadd(pol, gadd(gdiv(R, gsubgs(gmul(ehk, pol_x(0)), 1)), ghalf));
  }
  z = gexp(gmul(h, gsub(s, gdivgs(stoi(k), 2))), prec);
  zi = ginv(z);
  if (!gequal0(R) && gequal0(s))
    T = gadd(gmul(gmul(h, R), gadd(ginv(gsubgs(gmul(gsqr(ehk), gexp(gadd(gmul(h, pol_x(0)), zeroser(0, j0 + 2)), prec)), 1)), ghalf)), gmul(gmul(gmul(h, eno), gconj(R)), gsubst(gadd(gadd(ginv(gsubgs(gexp(gadd(gneg(pol_x(0)), zeroser(0, j0 + 3)), prec), 1)), ghalf), ginv(pol_x(0))), 0, gmul(h, pol_x(0)))));
  if (!odd(fl))
  {
    for (j = 1; j <= j0; ++j)
      pol = gmul(pol_x(0), deriv(pol,-1));
    S = gmul(gpowgs(h, j0 + 1), gadd(gsubst(pol, 0, z), gmul(gmul(gpowgs(gen_m1, j0), eno), gconj(gsubst(pol, 0, gconj(zi))))));
    if (!gequal0(R) && gequal0(s))
    {
      GEN p10 = gadd(S, gmul(polcoeff0(T, j0, -1), mpfact(j0)));
      return gerepileupto(ltop, p10);
    }
    else
      return gerepileupto(ltop, S);
  }
  l4 = (fl%8) >= 4 ? 5 : 1;
  vres = cgetg(j0+2, t_VEC);
  gel(vres, 1) = Lfun(Ldata, s, l4, prec);
  for (j = 1; j <= j0; ++j)
  {
    pol = gmul(pol_x(0), deriv(pol,-1));
    gel(vres, j+1) = gmul(gpowgs(h, j+1), gadd(gsubst(pol, 0, z), gmul(gmul(gpowgs(gen_m1, j), eno), gconj(gsubst(pol, 0, gconj(zi))))));
    if (!gequal0(R) && gequal0(s))
      gel(vres, j+1) = gadd(gel(vres, j+1), gmul(polcoeff0(T, j, -1), mpfact(j)));
  }
  return gerepilecopy(ltop, vres);
}

/* derivatives of f(s) = 1/(N^{s/2}\ga(s)),
returns f^{(j)}(s) for 0<=j<=k. */

GEN
invgader(GEN Vga, GEN N, GEN s, long k, long prec)          /* vec */
{
  pari_sp ltop = avma;
  long d = lg(Vga)-1;
  GEN LQ, tmp;
  long j;
  GEN p2, p4;
  LQ = gdivgs(glog(gdiv(N, gpowgs(mppi(prec), d)), prec), 2);
  p2 = gen_1;
  for (j = 1; j <= d; ++j)
    p2 = gmul(p2, ggamma(gadd(gdivgs(gadd(gadd(pol_x(0), s), gel(Vga, j)), 2), zeroser(0, k+1)), prec));
  tmp = gdiv(gmul(gmul(gpow(mppi(prec), gdivgs(vecsum(Vga), 2), prec), gexp(gmul(gneg(s), LQ), prec)), gexp(gadd(gmul(gneg(pol_x(0)), LQ), zeroser(0, k+1)), prec)), p2);
  p4 = cgetg(k+2, t_VEC);
  for (j = 1; j <= k+1; ++j)
    gel(p4, j) = gmul(mpfact(j - 1), polcoeff0(tmp, j - 1, -1));
  return gerepilecopy(ltop, p4);
}

/* $L^{(j_0)}(s)$. If fl is set, compute the vector
of $L^{(j)}(s)$ for $0\le j\le j_0$. */

GEN
Lfunderiv(GEN Ldata, long j0, GEN s, long fl, long prec)
{
  pari_sp ltop = avma;
  GEN S, Ldataf, Vga, N, tmp1, tmp2, vres, enR;
  long k, j, j1;
  if (j0 == 0)
  {
    S = Lfun(Ldata, s, 0, prec);
    if (fl == 0) return S;
    else
      return gerepilecopy(ltop, mkvec(S));
  }
  if (lg(Ldata) > 3)
  {
    long maxt = 1+(long)ceil(fabs(gtodouble(gimag(s))));
    long maxs = 1+(long)ceil(fabs(gtodouble(greal(s))));;
    Ldata = Lfuninit(Ldata, maxt, maxs, prec);
  }
  Ldataf = gel(Ldata, 1);
  Vga = lfun_get_gammavec(Ldataf);
  k =  lfun_get_weight(Ldataf);
  N = lfun_get_conductor(Ldataf);
  tmp1 = Lfunlambdaderiv(Ldata, j0, s, 5, prec);
  tmp2 = invgader(Vga, N, s, j0 + 1, prec);
  enR = gen_0;
  if (lg(Ldataf) > 7)
  {
    if (gequalgs(s, k))
    {
      if (odd(fl))
      {
        GEN p9;
        p9 = cgetg(j0+2, t_VEC);
          for (j = 1; j <= j0+1; ++j)
            gel(p9, j) = mkoo();
          return gerepileupto(ltop, p9);
      }
      else {avma = ltop; return mkoo();}
    }
    if (gequal0(s))
      enR = gmul(gneg(lfun_get_rootno(Ldataf)), gconj(gel(gel(Ldata, 2), 3)));
  }
  if (fl == 0)
  {
    S = gen_0;
    for (j = 0; j <= j0; ++j)
      S = gadd(S, gmul(gmul(binomialuu(j0, j), gel(tmp1, j0 - j + 1)), gel(tmp2, j + 1)));
    if (!gequal0(enR))
      S = gadd(S, gdivgs(gmul(enR, gel(tmp2, j0 + 2)), j0 + 1));
    return gerepileupto(ltop, S);
  }
  vres = cgetg(j0+2, t_VEC);
  for (j1 = 0; j1 <= j0; ++j1)
  {
    GEN p9;
    p9 = gen_0;
    for (j = 0; j <= j1; ++j)
      p9 = gadd(p9, gmul(gmul(binomialuu(j1, j), gel(tmp1, j1 - j + 1)), gel(tmp2, j + 1)));
    gel(vres, j1+1) = p9;
    if (!gequal0(enR))
      gel(vres, j1+1) = gadd(gel(vres, j1+1), gdivgs(gmul(enR, gel(tmp2, j1 + 2)), j1 + 1));
  }
  return gerepilecopy(ltop, vres);
}

/* Assume L^{(j)}(k/2)=0 for j<j_0 with (-1)^{j_0}=\eps.
Computes L^{(j_0)}(k/2). */

GEN
Lfuncenterderiv(GEN Ldata, long j0, long prec)
{
  pari_sp ltop = avma;
  GEN sd, Vga, N, eno, Ldataf, vv, h, pol, R, gas, S, ehk, tmp, gk;
  long j, k;
  if (lg(Ldata) > 3)
    Ldata = Lfuninit(Ldata, 2, 2 + lfun_get_weight(Ldata)/2, prec);
  Ldataf = gel(Ldata, 1);
  k = lfun_get_weight(Ldataf); gk = stoi(k);
  if (j0 == 0)
  {
    GEN p3;
    p3 = Lfun(Ldata, gdivgs(gk, 2), 0, prec);
    return gerepileupto(ltop, p3);
  }
  sd = lfun_get_selfdual(Ldataf);
  Vga = lfun_get_gammavec(Ldataf);
  N = lfun_get_conductor(Ldataf);
  eno = lfun_get_rootno(Ldataf);
  vv = gel(Ldata, 2);
  h = lfuninit_get_step(vv);
  pol = lfuninit_get_pol(vv);
  R = lfuninit_get_Residue(vv);
  ehk = lfuninit_get_ehk(vv);
  if (gequal0(sd) && !gequal1(gmul(gpowgs(gen_m1, j0), eno)))
  {
    avma = ltop;
    return real_0(prec);
  }
  if (!gequal0(R))
    pol = gadd(pol, gdiv(R, gsubgs(gmul(ehk, pol_x(0)), 1)));
  for (j = 1; j <= j0; ++j)
    pol = gmul(pol_x(0), deriv(pol,-1));
  tmp = gsubst(pol, 0, gen_1);
  S = gmul(gpowgs(h, j0 + 1), gadd(tmp, gmul(gmul(gpowgs(gen_m1, j0), eno), gconj(tmp))));
  gas = gammaproduct(Vga, gdivgs(gk, 2), prec);
  S = gdiv(S, gmul(gpow(N, gdivgs(gk, 4), prec), gas));
  return gerepileupto(ltop, S);
}

/* Plot on k/2+it for 0<=t<=lim or on an interval. */
/* Note: since in both programs a warning is printed if height too
large, we use flag = 3 in Lfun. */

GEN
myploth(GEN lim1, GEN lim2, GEN Ldata, long prec)
{
  pari_sp ltop = avma;
  GEN listx, listy, lim12, Ldataf, w2;
  long d, j, k;
  Ldataf = gel(Ldata, 1); k = lfun_get_weight(Ldataf);
  w2 = ginv(gsqrt(lfun_get_rootno(Ldataf), prec));
  d = lg(lfun_get_gammavec(Ldataf)) - 1;
  lim12 = gsub(lim2, lim1);
  listx = cgetg(1001, t_VEC); listy = cgetg(1001, t_VEC);
  for (j = 1; j <= 1000; ++j)
  {
    GEN t;
    t = gadd(lim1, gdivgs(gmulsg(j - 1, lim12), 999));
    gel(listx, j) = t;
    gel(listy, j) = gmul(gexp(gmul(gmulgs(divrs(mppi(prec), 4), d), gabs(t, prec)), prec), greal(gmul(w2, Lfun(Ldata, gadd(gdivgs(stoi(k), 2), gmul(gen_I(), t)), 3, prec))));
  }
  return gerepilecopy(ltop, mkvec2(listx, listy));
}

GEN
Lfunplot(GEN Ldata, GEN lim, long prec)
{
  pari_sp ltop = avma;
  long maxt;
  GEN vv;
  GEN p3;          /* vec */
  if (!is_matvec_t(typ(Ldata))) pari_err_TYPE("Lfunplot",Ldata);
  if (!lim) lim = stoi(50);
  if (typ(lim) == t_VEC) maxt = itos(gceil(gel(lim, 2)));
  else {maxt = itos(gceil(lim)); lim = mkvec2(gen_0, gcopy(lim));}
  if (lg(Ldata) > 3)
    Ldata = Lfuninit(Ldata, maxt, 1 + lfun_get_weight(Ldata)/2, prec);
  vv = gel(Ldata, 2);
  if (maxt > lfuninit_get_maxt(vv))
    pari_printf("Warning: plot to larger height than initialization\n");
  prec = maxss(prec, lfuninit_get_precision(vv));
  p3 = myploth(gel(lim, 1), gel(lim, 2), Ldata, prec);
  return gerepileupto(ltop, p3);
}

long
Lfunorderzero(GEN Ldata, long prec)
{
  pari_sp ltop = avma;
  GEN eps, eno, Ldataf;
  long ct0, ct, st, res = 0;
  if (lg(Ldata) > 3)
    Ldata = Lfuninit(Ldata, 2, 2 + lfun_get_weight(Ldata)/2, prec);
  Ldataf = gel(Ldata, 1);
  eno = lfun_get_rootno(Ldataf);
  eps = gpowgs(stor(2, prec), -prec2nbits(prec)/2);
  if (gequal0(lfun_get_selfdual(Ldataf)))
  {
    ct0 = gequal1(eno) ? 0 : 1;
    st = 2;
  }
  else
  {
    ct0 = 0; st = 1;
  }
  for (ct = ct0; ct <= 100; ct += st)
  {
    if (gcmp(gabs(Lfuncenterderiv(Ldata, ct, prec), prec), eps) > 0)
    {
      res = ct;
      break;
    }
  }
  avma = ltop;
  return res;
}

GEN
fun_Y(GEN t, GEN dpi4, GEN w2, GEN Ldata, GEN k2, GEN gprec)
{
  pari_sp ltop = avma;
  GEN p1;
  long prec = itos(gprec);
  p1 =  gprec_w(gmul(gexp(gmul(dpi4, t), prec), greal(gmul(w2, Lfun(Ldata, gadd(k2, gmul(gen_I(), t)), 3, prec)))), prec);
  return gerepileupto(ltop, p1);
}

static GEN
wrap_anon_8(void * _cargs, GEN t)
{
  GEN _args = (GEN) _cargs;
  return fun_Y(t, gel(_args,1), gel(_args,2), gel(_args,3), gel(_args,4), gel(_args,5));
}

GEN
Lfunzeros(GEN Ldata, GEN lim, long divz/*=0*/, long prec)
{
  pari_sp ltop = avma, btop;
  GEN Ldataf, vv, Vga, N, eno, w2, pi, pi2, dpi4, k2, Y, cN, pi2div, eps, w, T, T0, tmp, p2;
  long k, maxt, d, D, NEWD, precinit, ct, s, s1;
  if (!divz) divz = 8;
  if (!lim) lim = stoi(50);
  if (typ(lim) == t_VEC)
    maxt = ceil(gtodouble(gel(lim, 2)));
  else
  {
    maxt = ceil(gtodouble(lim)); lim = mkvec2(gen_0, lim);
  }
  if (lg(Ldata) > 3)
    Ldata = Lfuninit(Ldata, maxt, 2 + lfun_get_weight(Ldata)/2, prec);
  Ldataf = gel(Ldata, 1); vv = gel(Ldata, 2);
  if (maxt > lfuninit_get_maxt(vv))
    pari_warn(warner, "Warning: zeros to larger height than initialization");
  Vga = lfun_get_gammavec(Ldataf); d = lg(Vga) - 1;
  k = lfun_get_weight(Ldataf);
  N = lfun_get_conductor(Ldataf);
  eno = lfun_get_rootno(Ldataf);
  vv = gel(Ldata, 2);
  D = prec2nbits(prec);
  NEWD = minss((long) ceil(D+(PI/(4*LOG2))*d*maxt), prec2nbits(lfuninit_get_precision(vv)));
  precinit = prec; prec = nbits2prec(NEWD);
  w2 = ginv(gsqrt(eno, prec)); pi = mppi(prec); pi2 = gmul2n(pi, 1);
  dpi4 = gmulsg(d, gdivgs(pi, 4)); k2 = gdivgs(stoi(k), 2);
  Y = mkvec5(dpi4, w2, Ldata, k2, stoi(prec));
  cN = gaddsg(d, gmulsg(2, glog(gmax(gen_1, gdiv(N, gpowgs(gdivgs(pi, 2), d))), prec)));
  pi2div = gdivgs(pi2, divz);
  eps = gpowgs(stor(2, prec), -prec2nbits(prec)/2);
  w = zerovec(10000); ct = 0;
  if (gequal0(gel(lim, 1)))
  {
    if ((lg (Ldataf) <= 7) || gequal0(lfun_get_residue(Ldataf)))
      ct = Lfunorderzero(Ldata, prec);
  }
  if (ct)
    T = gmax(gel(lim, 1), gpow(eps, gdivgs(gen_1, ct), prec));
  else
    T = gel(lim, 1);
  s = gsigne(fun_Y(T, dpi4, w2, Ldata, k2, stoi(prec)));
  btop = avma;
  while (gcmpgs(T, maxt) < 0)
  {
    s1 = s; T0 = T;
    while (s1 == s)
    {
      T = gadd(T, gdiv(pi2div, gadd(cN, gmulsg(d, glog(gmax(gen_1, gdiv(T, pi2)), prec)))));
      if (gcmpgs(T, maxt) > 0) goto label1;
      else s1 = gsigne(fun_Y(T, dpi4, w2, Ldata, k2, stoi(prec)));
      if (gc_needed(btop, 1))
        T = gerepilecopy(btop, T);
    }
    tmp = zbrent(Y, wrap_anon_8, T0, T, prec);
    if (gcmpgs(tmp, maxt) <= 0)
    {
      ++ct; gel(w, ct) = tmp; s = s1;
    }
    if (gc_needed(btop, 1))
      gerepileall(btop, 4, &w, &T0, &T, &tmp);
  }
 label1:;
  {
    long i;
    p2 = cgetg(ct+1, t_VEC);
    for (i = 1; i <= ct; ++i)
    {
      GEN wi;
      wi = gel(w, i);
      gel(p2, i) = (typ(wi) == t_REAL) ? rtor(wi, precinit) : wi;
    }
  }
  return gerepilecopy(ltop, p2);
}

/***************************************************************/
/*  $L$-series of Dirichlet characters. A character CHI modulo */
/*  $N$, always assumed primitive (a partial check is made in  */
/*  the program) can be represented in 3 different ways:       */
/*  Either as a vector with $N$ components                     */
/*  [CHI[1],...,CHI[N]], or as an integer D assumed to         */
/*  represent the kronecker symbol (D/.), or as a 2-component  */
/*  vector [f,N], where f is a closure and N the modulus. This */
/*  will certainly change.                                     */
/***************************************************************/

GEN
anon_13(GEN n, GEN CHI, GEN N)
{
  pari_sp ltop = avma;
  GEN p1;
  p1 = gel(CHI, itos(addis(modii(subis(n, 1), N), 1)));
  return gerepilecopy(ltop, p1);
}

GEN zetak2init(GEN pol, long maxt, long maxs, long prec);

GEN
Lfunchivecinit(GEN CHI, long maxt/*=50*/, long maxs/*=10*/, long prec)
{
  pari_sp ltop = avma;
  GEN N, sd, sig, Ldchi, w, eps;
  GEN p1;
  N = stoi(lg(CHI) - 1);
  if (equali1(N))
    return gerepileupto(ltop, zetak2init(pol_x(0), maxt, maxs, prec));
  sd = stoi(!gequal(gconj(CHI), CHI));
  eps = gpowgs(stor(2, prec), -prec2nbits(prec)/2);
  if (gcmp(gabs(gsubgs(gel(CHI, itos(subis(N, 1))), 1), prec), eps) < 0)
    sig = gen_0;
  else
    sig = gen_1;
  p1 = strtoclosure("anon_13", 2, CHI, N);
  Ldchi = mkvecn(6, p1, sd, mkvec(sig), gen_0, N, gen_0);
  w = gel(Lfunrootres(Ldchi, NULL, prec), 3);
  if (gcmp(gabs(gsubgs(gabs(w, prec), 1), prec), eps) > 0)
    pari_err(e_MISC, "CHI is not primitive in Lfunchinit");
  gel(Ldchi, 6) = w;
  return gerepileupto(ltop, Lfuninit(Ldchi, maxt, maxs, prec));
}

GEN
anon_14(GEN n, GEN CHI)
{
  pari_sp ltop = avma;
  return gerepilecopy(ltop, closure_callgen1(CHI, n));
}

GEN
Lfunchiclosinit(GEN CHI, long maxt/*=50*/, long maxs/*=10*/, long prec)
{
  pari_sp ltop = avma;
  GEN N, sig, Ldchi, w, eps;
  GEN p2;
  N = gel(CHI, 2);
  CHI = gel(CHI, 1);
  if (equali1(N))
    return zetak2init(pol_x(0), maxt, maxs, prec);
  eps = gpowgs(stor(2, prec), -prec2nbits(prec)/2);
  if (gequal1(closure_callgen1(CHI, subis(N, 1))))
    sig = gen_0;
  else
    sig = gen_1;
  p2 = strtoclosure("anon_14", 1, CHI);
  Ldchi = mkvecn(6, p2, gen_1, mkvec(sig), gen_0, N, gen_0);
  w = gel(Lfunrootres(Ldchi, NULL, prec), 3);
  if (gcmp(gabs(gsubgs(gabs(w, prec), 1), prec), eps) > 0)
    pari_err(e_MISC, "CHI is not primitive in Lfunchinit");
  gel(Ldchi, 6) = w;
  return gerepileupto(ltop, Lfuninit(Ldchi, maxt, maxs, prec));
}

long
anon_15(GEN n, GEN D)
{
  return kronecker(D, n);
}

GEN
Lfunchiquadinit(GEN D, long maxt/*=50*/, long maxs/*=10*/, long prec)
{
  pari_sp ltop = avma;
  GEN N, Ldchi, w, eps;
  GEN p1;
  if (typ(D) != t_INT)
    pari_err_TYPE("Lfunchiquadinit",D);
  N = mpabs(D);
  if (equali1(N))
    return zetak2init(pol_x(0), maxt, maxs, prec);
  eps = gpowgs(stor(2, prec), -prec2nbits(prec)/2);
  p1 = strtoclosure("anon_15", 1, D);
  Ldchi = mkvecn(6, p1, gen_0, mkvec(stoi(cmpis(D, 0) < 0)), gen_0, N, gen_0);
  w = gel(Lfunrootres(Ldchi, NULL, prec), 3);
  if (gcmp(gabs(gsubgs(gabs(w, prec), 1), prec), eps) > 0)
    pari_err(e_MISC, "CHI is not primitive in Lfunquadnit");
  gel(Ldchi, 6) = w;
  return gerepileupto(ltop, Lfuninit(Ldchi, maxt, maxs, prec));
}

GEN
Lfunchiinit(GEN CHI, long maxt/*=50*/, long maxs/*=10*/, long prec)
{
  long tc = typ(CHI);
  if (tc == t_INT)
    return Lfunchiquadinit(CHI, maxt, maxs, prec);
  if (tc != t_VEC)
    pari_err(e_MISC, "incorrect type in Lfunchiinit");
  if (lg(CHI) == 3)
    return Lfunchiclosinit(CHI, maxt, maxs, prec);
  return Lfunchivecinit(CHI, maxt, maxs, prec);
}

/* Assume LC given by Lfunchiinit */

GEN
Lfunchi(GEN LC, GEN s, long fl/*=0*/, long prec)
{
  return Lfun(LC, s, fl, prec);
}

GEN
Lfunchiplot(GEN LC, GEN lim, long prec)
{
  return Lfunplot(LC, lim, prec);
}

GEN
Lfunchizeros(GEN LC, GEN lim, long divz/*=0*/, long prec)
{
  return Lfunzeros(LC, lim, divz, prec);
}

/*****************************************************************/
/*                 Dedekind zeta functions                       */
/*****************************************************************/

GEN
zetak2init(GEN pol, long maxt/*=50*/, long maxs/*=10*/, long prec)
{
  pari_sp ltop = avma;
  GEN bnf, nf;
  long r1, r2;
  double E, A;
  long d;
  GEN Vga;
  long L;
  GEN nfvec, res, Ldata;
  long D, NEWD, precinit;
  GEN N;          /* int */
  long l1, i;
  if (!maxt) maxt = 50;
  maxt = maxss(maxt, 2);
  if (!maxs) maxs = 10;
  r1 = sturmpart(pol, NULL, NULL);
  d = poldegree(pol, -1);
  r2 = (d - r1)/2;
  A = gtodouble(gdivgs(stoi(1 - (r1 + r2)), d));
  D = prec2nbits(prec);
  precinit = prec;
  NEWD = (long) ceil(D+(PI/(4*LOG2))*d*maxt);
  prec = nbits2prec(NEWD); E = LOG2*prec2nbits(prec);
  bnf = Buchall(pol, 0, prec);
  nf = member_nf(bnf);
  N = gabs(member_disc(nf), prec);
  l1 = r1 + r2;
  Vga = cgetg(d + 1, t_VEC);
  for (i = 1; i <= l1; ++i) gel(Vga, i) = gen_0;
  for (i = l1 + 1; i <= d; ++i) gel(Vga, i) = gen_1;
  L = (long) ceil(pow(E/(d*PI)+(A/(2*PI))*log(E/(d*PI)),d/2.)*sqrt((double)(2*itos(N))))+5;
  nfvec = dirzetak(nf, stoi(L));
  res = gdiv(gmul(gmul(gmul(powis(gen_2, r1), gpowgs(mulsr(2, mppi(prec)), r2)), member_reg(bnf)), gel(member_clgp(bnf), 1)), gmul(gel(member_tu(bnf), 1), gsqrt(N, prec)));
  Ldata = mkvecn(7, nfvec, gen_0, Vga, gen_0, N, gen_1, res);
  return gerepileupto(ltop, Lfuninit(Ldata, maxt, maxs, precinit));
}

/* Assume zk is given by zetak2init */

GEN
zetak2(GEN zk, GEN s, long fl/*=0*/, long prec)
{
  return Lfun(zk, s, fl, prec);
}

GEN
zetak2plot(GEN zk, GEN lim, long prec)
{
  return Lfunplot(zk, lim, prec);
}

GEN
zetak2zeros(GEN zk, GEN lim, long divz/*=0*/, long prec)
{
  return Lfunzeros(zk, lim, divz, prec);
}

/* From now on we assume the Artin conjecture that $\z_K(s)$ is divisible by
$\z_k(s)$ for all subfields $k$ of $K$. */

GEN
zetak2zoldinit(GEN pol, long maxt/*=50*/, long maxs/*=10*/, long prec)
{
  pari_sp ltop = avma;
  GEN nf;
  long r1, r2;
  double E, A;
  long d;
  GEN Vga;
  long L;
  GEN nfvec, Ldata;
  long D, NEWD;
  GEN N;
  GEN p1;
  long i, l2;
  GEN p5;
  if (poldegree(pol, -1) == 1) return gen_0;
  if (!maxt) maxt = 50;
  maxt = maxss(maxt, 2);
  if (!maxs) maxs = 10;
  nf = nfinit0(pol, 0, prec);
  p1 = member_sign(nf);
  r1 = itos(gel(p1, 1)); r2 = itos(gel(p1, 2));
  d = r1 + 2*r2 - 1;
  Vga = cgetg(d + 1, t_VEC);
  l2 = (r1 + r2) - 1;
  for (i = 1; i <= l2; ++i) gel(Vga, i) = gen_0;
  for (i = l2 + 1; i <= d; ++i) gel(Vga, i) = gen_1;
  A = gtodouble(gdivgs(stoi(2 - (r1 + r2)), d));
  D = prec2nbits(prec);
  NEWD = (long) ceil(D+(PI/(4*LOG2))*d*maxt);
  E = LOG2*prec2nbits(nbits2prec(NEWD));
  N = gabs(member_disc(nf), prec);
  L = (long) ceil(pow(E/(d*PI)+(A/(2*PI))*log(E/(d*PI)),d/2.)*sqrt((double)(2*itos(N))))+5;
  p5 = cgetg(L+1, t_VEC);
  for (i = 1; i <= L; ++i) gel(p5, i) = gen_1;
  nfvec = dirdiv(dirzetak(nf, stoi(L)), p5);
  Ldata = mkvecn(6, nfvec, gen_0, Vga, gen_0, N, gen_1);
  return gerepileupto(ltop, Lfuninit(Ldata, maxt, maxs, prec));
}

/* Assume zkz is given by zetak2zinit */

GEN
zetak2zold(GEN zkz, GEN s, long fl/*=0*/, long prec)
{
  pari_sp ltop = avma;
  GEN p1, p2, p3;
  if (gequal1(s))
    return mkoo();
  p1 = (!gequal0(zkz)) ? Lfun(zkz, s, fl, prec) : gen_1;
  p2 = fl ? gamma_R(s, prec) : gen_1;
  p3 = gmul(gmul(p1, gzeta(s, prec)), p2);
  return gerepileupto(ltop, p3);
}

GEN
myplothzold(GEN lim1, GEN lim2, GEN zkz, long prec)
{
  pari_sp ltop = avma;
  GEN listx, listy, lim12;
  long d, j;
  lim12 = gsub(lim2, lim1);
  listx = cgetg(1001, t_VEC); listy = cgetg(1001, t_VEC);
  d = lg(lfun_get_gammavec(gel(zkz, 1)));
  for (j = 1; j <= 1000; ++j)
  {
    GEN t;
    t = gadd(lim1, gdivgs(gmulsg(j - 1, lim12), 999));
    gel(listx, j) = t;
    gel(listy, j) = gmul(gexp(gmul(gmulgs(divrs(mppi(prec), 4), d), gabs(t, prec)), prec), greal(zetak2zold(zkz, gadd(ghalf, gmul(gen_I(), t)), 1, prec)));
  }
  return gerepilecopy(ltop, mkvec2(listx, listy));
}

GEN
zetak2zoldplot(GEN zkz, GEN lim, long prec)
{
  pari_sp ltop = avma;
  GEN p1;          /* vec */
  if (!lim) lim = stoi(50);
  if (typ(lim) != t_VEC) lim = mkvec2(gen_0, gcopy(lim));
  prec = maxss(prec, lfuninit_get_precision(gel(zkz, 2)));
  if (gcmpgs(gel(lim, 2), lfuninit_get_maxt(gel(zkz, 2))) > 0)
    pari_printf("Warning: plot to larger height than initialization\n");
  p1 = myplothzold(gel(lim, 1), gel(lim, 2), zkz, prec);
  return gerepileupto(ltop, p1);
}

GEN
zetak2zoldzeros(GEN zkz, GEN lim, long divz/*=0*/, long prec)
{
  pari_sp ltop = avma;
  GEN p1;
  long maxt;
  if (!lim) lim = stoi(50);
  if (typ(lim) == t_VEC)
    maxt = ceil(gtodouble(gel(lim, 2)));
  else
  {
    maxt = ceil(gtodouble(lim)); lim = mkvec2(gen_0, gcopy(lim));
  }
  p1 = vecsort0(concat(Lfunzeros(zkz, lim, divz, prec), Lfunzeros(zetak2init(pol_x(0), maxt, 2 + lfun_get_weight(gel(zkz, 1))/2, prec), lim, divz, prec)), NULL, 0);
  return gerepileupto(ltop, p1);
}

GEN
zetak2zinit(GEN pol, long maxt/*=50*/, long maxs/*=10*/, long prec)
{
  pari_sp ltop = avma;
  GEN nf;
  long r1, r2;
  double E, A;
  long d;
  GEN Vga;
  long L;
  GEN nfvec, Ldata;
  long D, NEWD;
  GEN N;
  GEN p1, p2, p3;
  long i, l2;
  GEN zvec, Ldz;
  D = prec2nbits(prec);
  if (poldegree(pol, -1) == 1)
  {
    NEWD = (long) ceil(D+(PI/(4*LOG2))*maxt);
    E = LOG2*prec2nbits(nbits2prec(NEWD));
    L = (long) ceil(sqrt((E/PI+(1/(2*PI))*log(E/PI))*2))+5;
    zvec = cgetg(L+1, t_VEC);
    for (i = 1; i <= L; ++i) gel(zvec, i) = gen_1;
    Ldz = mkvecn(7, zvec, gen_0, mkvec(gen_0), gen_0, gen_1, gen_1, gen_1);
    return gerepilecopy(ltop, mkvec2(gen_0, Lfuninit(Ldz, maxt, maxs, prec)));
  }
  if (!maxt) maxt = 50;
  maxt = maxss(maxt, 2);
  if (!maxs) maxs = 10;
  nf = nfinit0(pol, 0, prec);
  p1 = member_sign(nf);
  r1 = itos(gel(p1, 1)); r2 = itos(gel(p1, 2));
  d = r1 + 2*r2 - 1;
  Vga = cgetg(d + 1, t_VEC);
  l2 = (r1 + r2) - 1;
  for (i = 1; i <= l2; ++i) gel(Vga, i) = gen_0;
  for (i = l2 + 1; i <= d; ++i) gel(Vga, i) = gen_1;
  A = gtodouble(gdivgs(stoi(2 - (r1 + r2)), d));
  NEWD = (long) ceil(D+(PI/(4*LOG2))*d*maxt);
  E = LOG2*prec2nbits(nbits2prec(NEWD));
  N = gabs(member_disc(nf), prec);
  L = (long) ceil(pow(E/(d*PI)+(A/(2*PI))*log(E/(d*PI)),d/2.)*sqrt((double)(2*itos(N))))+5;
  zvec = cgetg(L+1, t_VEC);
  for (i = 1; i <= L; ++i) gel(zvec, i) = gen_1;
  nfvec = dirdiv(dirzetak(nf, stoi(L)), zvec);
  Ldata = mkvecn(6, nfvec, gen_0, Vga, gen_0, N, gen_1);
  Ldz = mkvecn(7, zvec, gen_0, mkvec(gen_0), gen_0, gen_1, gen_1, gen_1);
  p2 = Lfuninit(Ldata, maxt, maxs, prec);
  p3 = Lfuninit(Ldz, maxt, maxs, prec);
  return gerepilecopy(ltop, mkvec2(p2, p3));
}

/* Assume zkz is given by zetak2zinit */

GEN
zetak2z(GEN zkz, GEN s, long fl/*=0*/, long prec)
{
  pari_sp ltop = avma;
  GEN p1;
  if (gequal1(s)) return mkoo();
  p1 = Lfun(gel(zkz, 2), s, fl, prec);
  if (!gequal0(gel(zkz, 1)))
    p1 = gmul(p1, Lfun(gel(zkz, 1), s, fl, prec));
  return gerepileupto(ltop, p1);
}

GEN
myplothz(GEN lim1, GEN lim2, GEN zkz, long prec)
{
  pari_sp ltop = avma;
  GEN listx, listy, lim12;
  long d, j;
  lim12 = gsub(lim2, lim1);
  listx = cgetg(1001, t_VEC); listy = cgetg(1001, t_VEC);
  if (gequal0(gel(zkz, 1))) d = 1;
  else d = lg(lfun_get_gammavec(gel(gel(zkz, 1), 1)));
  for (j = 1; j <= 1000; ++j)
  {
    GEN t;
    t = gadd(lim1, gdivgs(gmulsg(j - 1, lim12), 999));
    gel(listx, j) = t;
    gel(listy, j) = gmul(gexp(gmul(gmulgs(divrs(mppi(prec), 4), d), gabs(t, prec)), prec), greal(zetak2z(zkz, gadd(ghalf, gmul(gen_I(), t)), 1, prec)));
  }
  return gerepilecopy(ltop, mkvec2(listx, listy));
}

GEN
zetak2zplot(GEN zkz, GEN lim, long prec)
{
  pari_sp ltop = avma;
  GEN p1;
  if (!lim) lim = stoi(50);
  if (typ(lim) != t_VEC) lim = mkvec2(gen_0, gcopy(lim));
  if (gequal0(gel(zkz, 1))) return Lfunplot(gel(zkz, 2), lim, prec);
  prec = maxss(prec, lfuninit_get_precision(gel(gel(zkz, 1), 2)));
  if (gcmpgs(gel(lim, 2), lfuninit_get_maxt(gel(gel(zkz, 1), 2))) > 0)
    pari_printf("Warning: plot to larger height than initialization\n");
  p1 = myplothz(gel(lim, 1), gel(lim, 2), zkz, prec);
  return gerepileupto(ltop, p1);
}

GEN
zetak2zzeros(GEN zkz, GEN lim, long divz/*=0*/, long prec)
{
  pari_sp ltop = avma;
  GEN p1;
  p1 = Lfunzeros(gel(zkz, 2), lim, divz, prec);
  if (!gequal0(gel(zkz, 1)))
    p1 = vecsort0(concat(Lfunzeros(gel(zkz, 1), lim, divz, prec), p1), NULL, 0);
  return gerepileupto(ltop, p1);
}

GEN
zetak2kinit(GEN pol, long maxt/*=50*/, long maxs/*=10*/, long prec)
{
  pari_sp ltop = avma;
  GEN nf, nfs, polk, nfk;
  long r1k, r2k, r1, r2;
  double E, A;
  long d;
  GEN Vga;
  long L;
  GEN nfvec, Ldata;
  long D, NEWD;
  GEN N;
  GEN p1, p2;
  long l3, i;
  GEN p8, p9;
  if (poldegree(pol, -1) == 1)
    return zetak2zinit(pol, maxt, maxs, prec);
  if (!maxt) maxt = 50;
  maxt = maxss(maxt, 2);
  if (!maxs) maxs = 10;
  nf = nfinit0(pol, 0, prec);
  p1 = member_sign(nf);
  r1 = itos(gel(p1, 1)); r2 = itos(gel(p1, 2));
  nfs = nfsubfields(nf, 0);
  polk = gel(gel(nfs, glength(nfs) - 1), 1);
  if (gequal(polk, pol_x(0)))
    return gerepilecopy(ltop, mkvec(zetak2zinit(pol, maxt, maxs, prec)));
  nfk = nfinit0(polk, 0, prec);
  p2 = member_sign(nfk);
  r1k = itos(gel(p2, 1)); r2k = itos(gel(p2, 2));
  l3 = (r1 + r2) - (r1k + r2k);
  d = l3 + r2 - r2k;
  Vga = cgetg(d+1, t_VEC);
  for (i = 1; i <= l3; ++i) gel(Vga, i) = gen_0;
  for (i = l3 + 1; i <= d; ++i) gel(Vga, i) = gen_1;
  A = gtodouble(gdivgs(stoi(((1 - d) + r2) - r2k), d));
  D = prec2nbits(prec);
  NEWD = (long) ceil(D+(PI/(4*LOG2))*d*maxt);
  E = LOG2*prec2nbits(nbits2prec(NEWD));
  N = gabs(gdiv(member_disc(nf), member_disc(nfk)), prec);
  L = (long) ceil(pow(E/(d*PI)+(A/(2*PI))*log(E/(d*PI)),d/2.)*sqrt((double)(2*itos(N))))+5;
  nfvec = dirdiv(dirzetak(nf, stoi(L)), dirzetak(nfk, stoi(L)));
  Ldata = mkvecn(6, nfvec, gen_0, Vga, gen_0, N, gen_1);
  p8 = mkvec(zetak2kinit(polk, maxt, maxs, prec));
  p9 = mkvec(Lfuninit(Ldata, maxt, maxs, prec));
  return gerepileupto(ltop, concat(p8, p9));
}

/* Assume zkk is given by zetak2kinit */

GEN
zetak2k(GEN zkk, GEN s, long fl/*=0*/, long prec)
{
  pari_sp ltop = avma;
  GEN p1;
  if (gequal0(gel(zkk, 1)))
    return zetak2z(zkk, s, fl, prec);
  if (lg(zkk) == 2)
    return zetak2z(gel(zkk, 1), s, fl, prec);
  p1 = gmul(zetak2k(gel(zkk, 1), s, fl, prec), Lfun(gel(zkk, 2), s, fl, prec));
  return gerepileupto(ltop, p1);
}

long
computed(GEN zkk)
{
  if (gequal0(gel(zkk, 1))) return 1;
  if (lg(zkk) == 2) return lg(lfun_get_gammavec(gel(gel(gel(zkk, 1), 1), 1)));
  return lg(lfun_get_gammavec(gel(gel(zkk, 2), 1))) - 1 + computed(gel(zkk, 1));
}

GEN
myplothk(GEN lim1, GEN lim2, GEN zkk, long prec)
{
  pari_sp ltop = avma;
  GEN listx, listy, lim12;
  long d, j;
  d = computed(zkk);
  lim12 = gsub(lim2, lim1);
  listx = cgetg(1001, t_VEC); listy = cgetg(1001, t_VEC);
  for (j = 1; j <= 1000; ++j)
  {
    GEN t;
    t = gadd(lim1, gdivgs(gmulsg(j - 1, lim12), 999));
    gel(listx, j) = t;
    gel(listy, j) = gmul(gexp(gmul(gmulgs(divrs(mppi(prec), 4), d), gabs(t, prec)), prec), greal(zetak2k(zkk, gadd(ghalf, gmul(gen_I(), t)), 1, prec)));
  }
  return gerepilecopy(ltop, mkvec2(listx, listy));
}

GEN
zetak2kplot(GEN zkk, GEN lim, long prec)          /* vec */
{
  pari_sp ltop = avma;
  GEN p1;
  if (gequal0(gel(zkk, 1))) return zetak2zplot(zkk, lim, prec);
  if (lg(zkk) == 2) return zetak2zplot(gel(zkk, 1), lim, prec);
  if (!lim) lim = stoi(50);
  if (typ(lim) != t_VEC) lim = mkvec2(gen_0, gcopy(lim));
  prec = maxss(prec, lfuninit_get_precision(gel(gel(zkk, 2), 2)));
  if (gcmpgs(gel(lim, 2), lfuninit_get_maxt(gel(gel(zkk, 2), 2))) > 0)
    pari_printf("Warning: plot to larger height than initialization\n");
  p1 = myplothk(gel(lim, 1), gel(lim, 2), zkk, prec);
  return gerepileupto(ltop, p1);
}

GEN
zetak2kzeros(GEN zkk, GEN lim, long divz/*=0*/, long prec)          /* vecsmall */
{
  pari_sp ltop = avma;
  GEN p1;
  if (!lim) lim = stoi(50);
  if (gequal0(gel(zkk, 1)))
    return gerepileupto(ltop, zetak2zzeros(zkk, lim, divz, prec));
  if (lg(zkk) == 2)
    return gerepileupto(ltop, zetak2zzeros(gel(zkk, 1), lim, divz, prec));
  p1 = vecsort0(concat(zetak2kzeros(gel(zkk, 1), lim, divz, prec), Lfunzeros(gel(zkk, 2), lim, divz, prec)), NULL, 0);
  return gerepileupto(ltop, p1);
}

/***************************************************************/
/*             Elliptic Curves and Modular Forms               */
/***************************************************************/

GEN
ellLfuninit(GEN e, long maxt/*=50*/, long maxs/*=10*/, long prec)
{
  pari_sp ltop = avma;
  GEN N, eno, Lvec, Ldata;
  long D, NEWD, L;
  double E;
  e = ellinit(e, NULL, prec);
  N = gel(ellglobalred(e), 1);
  eno = stoi(ellrootno(e, NULL));
  if (!maxt) maxt = 50;
  maxt = maxss(maxt, 2);
  if (!maxs) maxs = 10;
  D = prec2nbits(prec); NEWD = (long) ceil(D+(PI/(2*LOG2))*maxt);
  E = LOG2*prec2nbits(nbits2prec(NEWD));
  L = (long) ceil(E*sqrt((double)(2*itos(N)))/(2*PI)) + 5;
  Lvec = anell(e, L);
  Ldata = mkvecn(6, Lvec, gen_0, mkvec2(gen_0, gen_1), gen_1, N, eno);
  return gerepileupto(ltop, Lfuninit(Ldata, maxt, maxs, prec));
}

/* Assume EL is given by ellLfuninit */

GEN
ellLfun(GEN EL, GEN s, long fl/*=0*/, long prec)
{
  return Lfun(EL, s, fl, prec);
}

GEN
ellLfunderiv(GEN EL, long j, GEN s, long fl/*=0*/, long prec)
{
  return Lfunderiv(EL, j, s, fl, prec);
}

GEN
ellLfun1(GEN EL, long j/*=0*/, long prec)
{
  return Lfuncenterderiv(EL, j, prec);
}

GEN
ellLfunplot(GEN EL, GEN lim, long prec)          /* vec */
{
  return Lfunplot(EL, lim, prec);
}

GEN
ellLfunzeros(GEN EL, GEN lim, long divz/*=0*/, long prec)
{
  return Lfunzeros(EL, lim, divz, prec);
}

/* Return special values and periods */

GEN
Lfunmfspec(GEN Ldata, long prec)          /* vec */
{
  pari_sp ltop = avma;
  GEN sd, Vga;
  long k;
  GEN Ldataf, valeven, valodd, omminus, omplus, bigeps;
  GEN p2;
  long l3, j;
  long l5;
  GEN p7;
  if (lg(Ldata) == 3)
  {
    Ldataf = gel(Ldata, 1);
    if (lfuninit_get_maxt(gel(Ldata, 2)) < lfun_get_weight(Ldataf))
      Ldata = Lfuninit(Ldataf, 2, lfun_get_weight(Ldataf) + 1, prec);
  }
  else
  {
    Ldataf = Ldata;
    Ldata = Lfuninit(Ldataf, 2, maxss(20, lfun_get_weight(Ldataf) + 1), prec);
  }
  sd = lfun_get_selfdual(Ldataf);
  Vga = lfun_get_gammavec(Ldataf);
  k = lfun_get_weight(Ldataf);
  p2 = cgetg(3, t_VEC);
  gel(p2, 1) = gen_0;
  gel(p2, 2) = gen_1;
  if (!gequal0(sd) || !gequal0(gel(Vga, 1)) || !gequal1(gel(Vga, 2)))
    pari_err(e_MISC, "incorrect Ldata in Lfunmfspec");
  if (k%2)
    pari_err(e_MISC, "odd weight not yet implemented in Lfunmfspec");
  l3 = (k - 2)/2;
  valeven = cgetg(l3+1, t_VEC);
  for (j = 1; j <= l3; ++j)
    gel(valeven, j) = Lfun(Ldata, stoi(2*j), 1, prec);
  l5 = k/2;
  valodd = cgetg(l5+1, t_VEC);
  for (j = 1; j <= l5; ++j)
    gel(valodd, j) = Lfun(Ldata, stoi((2*j) - 1), 1, prec);
  if (k > 2)
  {
    omminus = gel(valeven, 1);
    valeven = gdiv(valeven, omminus);
  }
  else
    omminus = gen_1;
  if (k > 2)
    omplus = gel(valodd, 2);
  else
    omplus = gel(valodd, 1);
  valodd = gdiv(valodd, omplus);
  bigeps = gpowgs(stor(2, prec), prec2nbits(prec)/4);
  p7 = mkvec4(bestappr(valeven, bigeps), bestappr(valodd, bigeps), omminus, omplus);
  return gerepilecopy(ltop, p7);
}

/* Symmetric square of a Hecke eigenform, cuspform. Assume Ldata is the Ldata
of such a cusp form. Find the Ldata of its symmetric square, and in particular
the conductor and bad Euler factors. */

GEN
anon_20(GEN n, GEN veceul, GEN a, GEN k, long prec)
{
  pari_sp ltop = avma;
  long lfa, j;
  GEN vv;
  GEN p1, p2, p3, p4, tmp;
  lfa = lg(veceul) - 1;
  vv = cgetg(lfa+1, t_VECSMALL);
  for (j = 1; j <= lfa; ++j)
    vv[j] = gvaluation(n, gel(gel(veceul, j), 1));
  p2 = gen_1;
  for (j = 1; j <= lfa; ++j)
    p2 = gmul(p2, gpowgs(gel(gel(veceul, j), 1), vv[j]));
  tmp = gdiv(n, p2);
  p3 = gen_1;
  for (j = 1; j <= lfa; ++j)
    p3 = gmul(p3, gpowgs(gel(gel(veceul, j), 2), vv[j]));
  p1 = divisors(tmp);
  p4 = gen_0;
  for (j = 1; j < lg(p1); ++j)
  {
    GEN m = gel(p1, j);
    p4 = gadd(p4, gmul(gmul(powis(gen_m1, bigomega(m)), gpowgs(m, itos(k) - 1)), gsqr(closure_callgen1(a, gdivent(n, m)))));
  }
  return gerepileupto(ltop, gmul(p3, p4));
}


/* veceul is of the form [[p,a_p],...] */

GEN
Lfunsymsq1(GEN a, long k, GEN veceul)          /* closure */
{
  return strtoclosure("_anon_20", 3, veceul, a, stoi(k));
}

/* Find conductor and missing Euler factors in symmetric square. If flall is
set, output all possibilities, otherwise only the first. */

GEN
Lfunsymsqfind(GEN Ldata, long flall/*=0*/, long prec)
{
  pari_sp ltop = avma;
  GEN a;
  long k;
  GEN N;          /* int */
  GEN fa, lipr, liex;
  long lfa;
  GEN veceul, vforsig, vforexp, eps, vres, LD, vsqf, vecsqf;
  long l3, j;
  GEN p7;          /* vec */
  if (lg(Ldata) == 3) Ldata = gel(Ldata, 1);
  a = lfun_get_an(Ldata);
  k = lfun_get_weight(Ldata);
  N = lfun_get_conductor(Ldata);
  eps = gpowgs(stor(2, prec), -prec2nbits(prec)/2);
  if (equali1(N))
    return gerepilecopy(ltop, mkvec2(gen_1, cgetg(1, t_VEC)));
  fa = Z_factor(N);
  lipr = gel(fa, 1); liex = gel(fa, 2); lfa = lg(lipr) - 1;
  vsqf = gen_1;
  for (j = 1; j <= lfa; ++j)
    if (gequal1(gel(liex, j))) vsqf = gmul(vsqf, gel(lipr, j));
  fa = gel(factor(vsqf), 1);
  l3 = lg(fa) - 1;
  vecsqf = cgetg(l3+1, t_VEC);
  for (j = 1; j <= l3; ++j)
  {
    GEN p10 = gel(fa, j);
    gel(vecsqf, j) = mkvec2(p10, gsqr(closure_callgen1(a, p10)));
  }
  fa = factor(gdiv(N, vsqf));
  lipr = gel(fa, 1);
  liex = gel(fa, 2);
  lfa = lg(lipr) - 1;
  vforsig = cgetg(lfa+1, t_VEC);
  for (j = 1; j <= lfa; ++j)
    gel(vforsig, j) = mkvec2(gen_m1, gen_1);
  vforexp = cgetg(lfa+1, t_VEC);
  for (j = 1; j <= lfa; ++j)
  {
    GEN p12;          /* vec */
    long l13;
    p12 = cgetg(3, t_VEC);
    gel(p12, 1) = gen_0;
    if (gcmpgs(gel(lipr, j), 3) > 0)
      l13 = 2;
    else
      l13 = gequalgs(gel(lipr, j), 3) ? 4 : 6;
    gel(p12, 2) = gminsg(k - 1, gmulsg(l13, gel(liex, j)));
    gel(vforexp, j) = p12;
  }
  vres = cgetg(1, t_VEC);
  localprec(38);
  p7 = divisors(gdiv(N, vsqf));
  {
    pari_sp btop = avma;
    long l15;
    GEN M;          /* int */
    for (l15 = 1; l15 < lg(p7); ++l15)
    {
      M = gel(p7, l15);
      {
        forvec_t iter;          /* forvec */
        forvec_init(&iter, vforsig, 0);
        {
          pari_sp btop = avma;
          GEN vsig;          /* vec */
          while ((vsig = forvec_next(&iter)))
          {
            {
              forvec_t iter;          /* forvec */
              forvec_init(&iter, vforexp, 0);
              {
                pari_sp btop = avma;
                GEN vexp;          /* vec */
                while ((vexp = forvec_next(&iter)))
                {
                  {
                    GEN p16;          /* vec */
                    {
                      long j;
                      p16 = cgetg(lfa+1, t_VEC);
                      for (j = 1; j <= lfa; ++j)
                      {
                        GEN p19;          /* vec */
                        p19 = cgetg(3, t_VEC);
                        gel(p19, 1) = gel(lipr, j);
                        gel(p19, 2) = gmul(gel(vsig, j), gpow(gel(lipr, j), gel(vexp, j), prec));
                        gel(p16, j) = p19;
                      }
                    }
                    veceul = concat(vecsqf, p16);
                    LD = cgetg(7, t_VEC);
                    gel(LD, 1) = Lfunsymsq1(a, k, veceul);
                    gel(LD, 2) = gen_0;
                    gel(LD, 3) = mkvec3(stoi(2 - k), gen_0, gen_1);
                    gel(LD, 4) = stoi(2*k - 2);
                    gel(LD, 5) = gsqr(gdiv(N, M));
                    gel(LD, 6) = gen_0;
                    if (gcmp(gabs(gsubgs(gel(Lfunrootres(LD, NULL, prec), 3), 1), prec), eps) < 0)
                    {
                      if (flall)
                      {
                        GEN p20;
                        p20 = mkvec(mkvec2(gsqr(gdiv(N, M)), veceul));
                        vres = concat(vres, p20);
                      }
                      else
                      {
                        GEN p22;          /* vec */
                        p22 = mkvec2(gsqr(gdiv(N, M)), vecsort0(veceul, gen_1, 0));
                        return gerepilecopy(ltop, p22);
                      }
                    }
                  }
                  if (gc_needed(btop, 1))
                    gerepileall(btop, 4, &veceul, &vres, &LD, &vexp);
                }
              }
            }
            if (gc_needed(btop, 1))
              gerepileall(btop, 4, &veceul, &vres, &LD, &vsig);
          }
        }
      }
      if (gc_needed(btop, 1))
        gerepileall(btop, 4, &veceul, &vres, &LD, &M);
    }
  }
  if (lg(vres) == 1)
    pari_err(e_MISC, "cannot find sym2");
  pari_printf("Warning: several possibilities found in sym2\n");
  return gerepilecopy(ltop, vres);
}

GEN
Lfunsymsqinit(GEN Ldata, long maxt/*=50*/, long maxs/*=10*/, GEN known, long prec)
{
  pari_sp ltop = avma;
  GEN res, a;
  long k;
  GEN LD;
  if (!known) known = cgetg(1, t_VEC);
  if (lg(Ldata) == 3) Ldata = gel(Ldata, 1);
  if (lg(known) == 1) res = Lfunsymsqfind(Ldata, 0, prec);
  else res = known;
  if (lg(res) == 1)
    pari_err(e_MISC, "unable to find bad Euler factors/conductor in Lfunsymsq");
  a = lfun_get_an(Ldata);
  k = lfun_get_weight(Ldata);
  LD = cgetg(7, t_VEC);
  gel(LD, 1) = Lfunsymsq1(a, k, gel(res, 2));
  gel(LD, 2) = gen_0;
  gel(LD, 3) = mkvec3(stoi(2 - k), gen_0, gen_1);
  gel(LD, 4) = stoi(2*k - 2);
  gel(LD, 5) = gel(res, 1);
  gel(LD, 6) = gen_1;
  return gerepileupto(ltop, Lfuninit(LD, maxt, maxs, prec));
}

GEN
Lfunsymsq(GEN LSQ, GEN s, long fl/*=0*/, long prec)
{
  return Lfun(LSQ, s, fl, prec);
}

GEN
Lfunsymsqplot(GEN LSQ, GEN lim, long prec)          /* vec */
{
  return Lfunplot(LSQ, lim, prec);
}

GEN
Lfunsymsqzeros(GEN LSQ, GEN lim, long divz/*=0*/, long prec)
{
  return Lfunzeros(LSQ, lim, divz, prec);
}

/* Ldata is either the Ldata of the modular form, or the output
LSQ of Lfunsymsqinit. */

GEN
Lfunsymsqspec(GEN Ldata, long prec)          /* vec */
{
  pari_sp ltop = avma;
  long k;
  GEN valeven, om2, valeven2, bigeps;
  long l1, j;
  GEN p5;          /* vec */
  if (lg(Ldata) != 3)
    Ldata = Lfunsymsqinit(Ldata, 2, 20, NULL, prec);
  k = lfun_get_weight(gel(Ldata, 1));
  l1 = (k + 1)/4;
  valeven = cgetg(l1+1, t_VEC);
  for (j = 1; j <= l1; ++j)
    gel(valeven, j) = greal(Lfun(Ldata, stoi(2*j + (k - 3)/2), 1, prec));
  om2 = gel(valeven, 1);
  valeven2 = cgetg(l1+1, t_VEC);
  for (j = 1; j <= l1; ++j)
    gel(valeven2, j) = gdiv(gel(valeven, j), gmul(gpowgs(mppi(prec), j - 1), om2));
  bigeps = gpowgs(stor(2, prec), prec2nbits(prec)/4);
  p5 = mkvec2(bestappr(valeven2, bigeps), om2);
  return gerepilecopy(ltop, p5);
}

/* Petersson square of modular form, for the moment in squarefree level.
Ldata must be the data of the modular form itself. */

GEN
Lfunsymsqpeters(GEN Ldata, long prec)
{
  pari_sp ltop = avma;
  long k;
  GEN N;          /* int */
  GEN Ldata2, p2;
  if (lg(Ldata) == 3) Ldata = gel(Ldata, 1);
  k = lfun_get_weight(Ldata);
  N = lfun_get_conductor(Ldata);
  Ldata2 = Lfunsymsqinit(Ldata, 2, 20, NULL, prec);
  p2 = gmul(mpdiv(mpmul(mpdiv(mulsi(2, N), mppi(prec)), mpfact(k - 1)), gpowgs(mulsr(4, mppi(prec)), k)), greal(Lfun(Ldata2, stoi(k), 0, prec)));
  return gerepileupto(ltop, p2);
}

