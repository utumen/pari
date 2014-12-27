/* Copyright (C) 2014  The PARI group.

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

static GEN
mellininv_0(GEN x, long prec)
{
  pari_sp ltop = avma;
  GEN p1 = gmulsg(2, gexp(gmul(negr(mppi(prec)), x), prec));
  return gerepileupto(ltop, p1);
}

static GEN
mellininv_1(GEN x, long prec)
{
  pari_sp ltop = avma;
  GEN p1 = gmul(gmulsg(2, gsqrt(x, prec)), gexp(gmul(negr(mppi(prec)), x), prec));
  return gerepileupto(ltop, p1);
}

static GEN
mellininv_01(GEN x, long prec)
{
  pari_sp ltop = avma;
  GEN p1 = gmulsg(2, gexp(gmul(mulsr(-2, mppi(prec)), x), prec));
  return gerepileupto(ltop, p1);
}

static GEN
gammapoles(GEN Vga)
{
  long i, m, d = lg(Vga)-1;
  GEN P, V;
  GEN B = cgetg(d+1,t_VEC);
  for (i=1; i<=d; i++)
    gel(B,i) = gel(gdiventres(gel(Vga, i), gen_2), 2);
  P = gen_indexsort(B, (void*)gcmp,cmp_nodata);
  V = cgetg(d+1, t_VEC);
  for (i=1, m=1; i<=d;)
  {
    long n, k, j;
    GEN Vm;
    GEN u = gel(B, P[i]);
    for(k=i+1; k<=d; k++)
      if (gcmp(gel(B,P[k]), u))
        break;
    n = k-i;
    if (n==0) break;
    Vm = cgetg(n+1, t_VEC);
    for(j=1; j<=n; j++)
      gel(Vm, j) = gel(Vga,P[j+i-1]);
    gel(V, m++) = Vm;
    i = k;
  }
  setlg(V, m);
  return V;
}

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

static GEN
mysercoeff(GEN x, long n)
{
  long N = n - valp(x);
  return (N < 0)? gen_0: gel(x,N+2);
}

GEN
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
        gel(L, n) = gtofp(mysercoeff(gcoeff(call, j, n + 1), -1-k), prec);
      gmael(matvec, j, k+1) = L;
    }
  }
  return gerepilecopy(av, mkvec3(lj, mj, matvec));
}

GEN
computeKderivsmallinit(GEN Vga, long m, double C, long bitprec)
{
  pari_sp av = avma;
  GEN vv, lj, mj, matvec, matpol, addun;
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
      GEN p1;
      p1 = gmul(gtopolyrev(gmael(matvec, j, k+1),0), pol_x(0));
      gmael(matpol, j, k+1) = p1;
    }
  }
  addun = cgetg(N+1, t_VEC);
  for (j = 1; j <= N; ++j) gel(addun, j) = gen_1;
  for (i = 1; i <= m; ++i)
  {
    for (j = 1; j <= N; ++j)
    {
      long k, ljj = lj[j];
      for (k = 0; k < ljj; ++k)
      {
        GEN p2, p1 = gmael(matpol, j, k+1);
        p2 = (k < ljj - 1) ? gmael(matpol, j, k+2) : gen_0;
        gmael(matpol,j, k+1) = gsub(gmul2n(gmul(pol_x(0), deriv(p1, 0)), 1), gadd(p2, gmul(gel(mj, j), p1)));
      }
    }
    mj = gadd(mj, addun);
  }
  for (j = 1; j <= N; ++j)
  {
    long k, ljj = lj[j];
    for (k = 0; k < ljj; ++k)
    {
      GEN p1;
      p1 = gtovecrev(gdiv(gmael(matpol, j, k+1), pol_x(0)));
      gmael(matvec, j, k+1) = p1;
    }
  }
  return gerepilecopy(av, mkvec3(lj, mj, matvec));
}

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

static GEN
gpowersdivfact(GEN x, long n)
{
  pari_sp av = avma;
  long j;
  GEN xp = cgetg(n+2, t_VEC);
  gel(xp,1) = gen_1;
  for (j = 1; j <= n; ++j)
    gel(xp, j+1) = gdivgs(gmul(x, gel(xp,j)), j);
  return gerepilecopy(av, xp);
}


GEN
computeKderivsmall(GEN Vga, long m, GEN x, GEN vv, long prec)  /* mp */
{
  pari_sp ltop = avma, btop;
  long bitprec;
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
  double eps = 0.0000000000001;
  GEN p1;
  if (!is_matvec_t(typ(Vga))) pari_err_TYPE("computeKderivsmall",Vga);
  bitprec = prec2nbits(prec); D = bitprec;
  lj = gel(vv, 1); mj = gel(vv, 2); matvec = gel(vv, 3);
  N = lg(lj)-1; d = lg(Vga)-1; A = vecsum(Vga);
  Ed = LOG2*D/d;
  xd = PI*gtodouble(gabs(x, LOWDEFAULTPREC)); if (xd < eps) xd = eps;
  if (xd > Ed)
    pari_err_DOMAIN("computeKderivsmall (use computeKderivlarge)","x",">=",dbltor(Ed),x);
  Wd0 = Ed/(EXP1*xd); Wd=log(1.+Wd0);
  Wd*=(1.-log(Wd/Wd0))/(1.+Wd); Wd*=(1.-log(Wd/Wd0))/(1.+Wd);
  limn = (long) ceil(2*Ed/Wd);
  NEWD = (long) ceil(D+d*xd/LOG2); prec=nbits2prec(NEWD);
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

GEN
computeKsmall(GEN Vga, GEN x, GEN vv, long prec)  /* mp */
{
  return computeKderivsmall(Vga, 0, x, vv, prec);
}

static GEN
fun_vp(long p, long n, long d, GEN SM, GEN vsinh)
{
  pari_sp ltop = avma;
  long m, j, k;
  GEN s = gen_0;
  for (m = 0; m <= p; ++m)
  {
    long l5 = (p - m)/2;
    GEN pr = gen_1, s2 = gen_0;
    for (j = m; j < p; ++j)
      pr = gmulgs(pr, d - j);
    for (k = 0; k <= l5; ++k)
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

GEN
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
  nS1 = gpowers(gneg(RgX_coeff(pol, d-1)), d);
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
      nlimmax = itos(absi(di))/2+1;
  }
  M = cgetg(nlimmax+1, t_VEC);
  gel(M, 1) = gen_1;
  for (n = 2; n <= nlimmax; ++n)
  {
    pari_sp btop = avma;
    long p, ld = minss(d, n);
    GEN s = gen_0;
    for (p = 2; p <= ld; ++p)
      s = gadd(s, gmul(fun_vp(p, n-1, d, SM, vsinh), gel(M, n + 1 - p)));
    gel(M, n) = gerepileupto(btop, gdivgs(s, n-1));
  }
  return gerepileupto(ltop, M);
}

long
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

/* Include here all the Vga you know with zero Hankel determinants. */

long
ishankelspec(GEN Vga)
{
  long i, d = lg(Vga)-1;
  GEN v1;
  if (d!=5) return 0;
  v1 = gel(Vga, 1);
  for (i = 2; i <= 5; ++i)
    if (!gequal(gel(Vga, i), v1)) return 0;
  return 1;
}

GEN
gammavec_expo(GEN Vga)
{
  long d = lg(Vga)-1;
  return gdivgs(gaddsg(1 - d, vecsum(Vga)), d);
}

GEN
computeKderivlargeinit0(GEN Vga, long m, long nlimmax)  /* vec */
{
  pari_sp ltop = avma;
  GEN M, A;
  long d, i, nlim, n;
  M = computeKlargeinit0(Vga, nlimmax);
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
    for (n = nlim-1; n >= 1; --n)
    {
      gel(M, n+1) = gsub(gel(M, n+1), gmul(gel(M, n), gsub(gdivgs(A, 2), gdivgs(stoi(n - 1), d))));
    }
    A = gadd(A, gsubgs(gdivgs(gen_2, d), 1));
  }
  return gerepileupto(ltop, M);
}

/* The quotient-difference algorithm. Given a vector $M$,
compute the $c[n]$ such that
$\sum_{n\ge0}M[n+1]z^n=1/(1+c[1]z/(1+c[2]z/(1+..c[lim]z)))$,
assuming lim is less than the length of $M$. If flo is set, do the
computations in floating point (much faster but may be
unstable). Does not work for Vga=[0,0,0,0,0]. */
/* M is the vector of coefficients of the power series,
the result is the vector of numerators of the continued
fraction. */

GEN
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

/* Given a continued fraction CF output by
the quodif program, evaluate it at t. */

GEN
fraceval(GEN CF, long nlim, GEN t)
{
  pari_sp ltop = avma, btop;
  long j;
  GEN S = gen_0, S1, S2, tinv = ginv(t);
  if (!is_matvec_t(typ(CF))) pari_err_TYPE("fraceval",CF);
  if (lg(CF) <= nlim)
    pari_err(e_MISC, "fraceval: continued fraction too short");
  btop = avma;
  if (nlim%3 == 2) {S = gmul(t, gel(CF, nlim)); nlim--;}
  if (nlim%3 == 0)
  {
    S = gdiv(gel(CF, nlim-1), gadd(tinv, gel(CF, nlim))); nlim-=2;
  }
  if (nlim%3 == 1)
  {
    S = gmul(gel(CF, nlim-2), gaddsg(1, gmul(t, gel(CF, nlim))));
    S = gdiv(S, gadd(tinv, gadd(gel(CF, nlim-1), gel(CF, nlim))));
    nlim-=3;
  }
  for (j = nlim; j >= 4; j-=3)
  {
    S1 = gaddsg(1, S);
    S2 = gadd(gel(CF, j), gmul(gadd(tinv, gel(CF, j-1)), S1));
    S = gdiv(gmul(gadd(S1, gmul(t, gel(CF, j))), gel(CF, j-2)), S2);
    if (gc_needed(btop, 1))
      S = gerepilecopy(btop, S);
  }
  return gerepileupto(ltop, ginv(gaddsg(1, S)));
}

/* The optimal value of $C$ must be determined by
experimentation on a specific machine. */

GEN
computeKlargeinit(GEN Vga, double C, long bitprec)  /* vec */
{
  pari_sp ltop = avma;
  long D, prec;
  GEN M;
  long nlimmax, i;
  GEN p2;
  if (!is_matvec_t(typ(Vga))) pari_err_TYPE("computeKlargeinit",Vga);
  D = bitprec;
  nlimmax = ceil(D*C*C/(16*PI/LOG2));
  /* A modifier: 72.51 -> 81/log(2) ? */
  M = computeKlargeinit0(Vga, nlimmax);
  prec = nbits2prec((4*D)/3);
  if (ishankelspec(Vga))
  {
    GEN eps = ginv(mppi(prec));
    for (i = 2; i < lg(M); ++i)
      gel(M, i) = gadd(gel(M, i), gmul(gel(M, i-1), eps));
  }
  p2 = quodif(M, lg(M) - 2, 1, prec);
  return gerepileupto(ltop, p2);
}

GEN
computeKderivlargeinit(GEN Vga, long m, double C, long bitprec)  /* vec */
{
  pari_sp ltop = avma;
  long D, prec;
  GEN M;
  long nlimmax, i;
  GEN p2;
  if (!is_matvec_t(typ(Vga))) pari_err_TYPE("computeKlargeinit",Vga);
  D = bitprec;
  nlimmax = ceil(D*C*C/(16*PI/LOG2));
  /* A modifier: 72.51 -> 81/log(2) ? */
  M = computeKderivlargeinit0(Vga, m, nlimmax);
  prec = nbits2prec((4*D)/3);
  if (ishankelspec(Vga))
  {
    GEN eps = ginv(mppi(prec));
    for (i = 2; i < lg(M); ++i)
      gel(M, i) = gadd(gel(M, i), gmul(gel(M, i-1), eps));
  }
  p2 = quodif(M, lg(M) - 2, 1, prec);
  return gerepileupto(ltop, p2);
}

GEN
computeKlarge(GEN Vga, GEN t, GEN vv, long prec)
{
  pari_sp ltop = avma;
  long bitprec;
  long d;
  GEN tdA, tdi, A2, P, S, pi, pit;
  double E, CC, tdd;
  long nlim;
  long D, NEWD;
  if (!is_matvec_t(typ(Vga))) pari_err_TYPE("computeKlarge",Vga);
  d = lg(Vga)-1; A2 = gaddsg(1 - d, vecsum(Vga)); bitprec = prec2nbits(prec);
  D = bitprec;
  tdd = gtodouble(gabs(t, LOWDEFAULTPREC));
  NEWD = maxss(LOWDEFAULTPREC,ceil(D+BITS_IN_LONG-(PI*d*tdd-gtodouble(A2)*log(tdd)/2)/LOG2));
  prec=nbits2prec(NEWD);
  t = gtofp(t, prec);
  if (typ(A2)==t_INT && !mpodd(A2))
    tdA = gmul(gpowgs(t, itos(A2)/2), gsqrt(gdivgs(int2n(d + 1), d), prec));
  else
    tdA = gsqrt(gmul(gpow(t, A2, prec), gdivgs(int2n(d + 1), d)), prec);
  pi = mppi(prec); pit = gmul(pi, t);
  P = gmul(tdA, gexp(gmulsg(-d, pit), prec));
  if (d == 1 || (d == 2 && gequal1(gabs(gsub(gel(Vga, 1), gel(Vga, 2)), prec))))
    return gerepilecopy(ltop, P);
  tdi = ginv(pit);
  if (d == 2)
  {
    GEN di = gsub(gel(Vga, 1), gel(Vga, 2));
    if (typ(di)==t_INT && mpodd(di))
    {
      GEN z = poleval(gtopolyrev(vv, 0), tdi);
      return gerepilecopy(ltop, gmul(P, z));
    }
  }
  E = LOG2*D;
  CC = d <= 2 ? 81. : 101.;
  nlim = ceil(E*E/(CC*tdd));
  S = fraceval(vv, nlim, tdi);
  if (ishankelspec(Vga)) S = gmul(S, gsubsg(1, gdiv(tdi, pi)));
  return gerepileupto(ltop, gmul(P, S));
}

GEN
computeKderivlarge(GEN Vga, long m, GEN t, GEN vv, long prec)
{
  pari_sp ltop = avma;
  long bitprec;
  long d;
  GEN tdA, tdi, A2, P, S, pi;
  double E, CC, tdd;
  long nlim;
  long D, NEWD;
  if (!is_matvec_t(typ(Vga))) pari_err_TYPE("computeKlarge",Vga);
  d = lg(Vga)-1; A2 = gaddsg(m*(2 - d) + 1 - d, vecsum(Vga));
  bitprec = prec2nbits(prec);
  D = bitprec;
  tdd = gtodouble(gabs(t, LOWDEFAULTPREC));
  NEWD = maxss(LOWDEFAULTPREC,ceil(D+BITS_IN_LONG-(PI*d*tdd-gtodouble(A2)*log(tdd)/2)/LOG2));
  prec=nbits2prec(NEWD);
  t = gtofp(t, prec);
  if (typ(A2)==t_INT && !mpodd(A2))
    tdA = gmul(gpowgs(t, itos(A2)/2), gsqrt(gdivgs(int2n(d + 1), d), prec));
  else
    tdA = gsqrt(gmul(gpow(t, A2, prec), gdivgs(int2n(d + 1), d)), prec);
  pi = mppi(prec);
  P = gmul(gpowgs(gmulsg(-2, pi), m), gmul(tdA, gexp(gmul(gmulsg(-d, pi), t), prec)));
  tdi = ginv(gmul(pi, t));
  if (isvgaspec(Vga))
  {
    GEN z = poleval(gtopolyrev(vv,0),tdi);
    return gerepilecopy(ltop, gmul(P, z));
  }
  E = LOG2*D;
  CC = d <= 2 ? 81. : 101.;
  nlim = ceil(E*E/(CC*tdd));
  S = fraceval(vv, nlim, tdi);
  if (ishankelspec(Vga)) S = gmul(S, gsubsg(1, gdiv(tdi, pi)));
  return gerepileupto(ltop, gmul(P, S));
}

/* tmax is the largest value of $t$ for which we use Ksmall, In
principle, it is always set by the calling program.
WARNING: it is assumed that the accuracy has been increased according
to tmax by the CALLING program. */

GEN
mellininv(GEN x, GEN tmax, GEN Vga, GEN VVS, GEN VVL, long prec)
{
  long d = lg(Vga)-1;
  if (d==1)
  {
    GEN c = gel(Vga,1);
    if (gequal0(c))
      return mellininv_0(x, prec);
    if (gequal1(c))
      return mellininv_1(x, prec);
  }
  else
    if (d==2 && gequal0(gel(Vga,1)) && gequal1(gel(Vga,2)))
      return mellininv_01(x, prec);
  if (gcmp(gabs(x, LOWDEFAULTPREC), tmax) < 0)
    return computeKsmall(Vga, x, VVS, prec);
  else
    return computeKlarge(Vga, x, VVL, prec);
}

GEN
mellininvderiv(GEN x, GEN tmax, GEN Vga, GEN gm, GEN VVS, GEN VVL, long prec)
{
  long m = itos(gm);
  if (gcmp(gabs(x, LOWDEFAULTPREC), tmax) < 0)
    return computeKderivsmall(Vga, m, x, VVS, prec);
  else
    return computeKderivlarge(Vga, m, x, VVL, prec);
}

/* When K(t) is an exponential, give the formula (for now, if K(t)
is a Bessel function it is better to use the present program, in
particular because we only want absolute accuracy). Otherwise use the
power series for $t<tmax$, the continued fraction to at most nlimmax
terms if $t>tmax$, where $tmax$ is computed by the program. The output
is a closure. */
/* In this new version, computeK(x) = K(x^(d/2)) instead of K(x). */

GEN
gammamellininvinit(GEN Vga, long prec)
{
  pari_sp ltop = avma;
  const double C = 9.5;
  GEN VVS, VVL;  /* vec */
  long d = lg(Vga)-1;
  GEN tmax = gen_0;   /* mp */
  double E, EC2;
  GEN p4;  /* closure */
  long bitprec;
  if (!is_matvec_t(typ(Vga))) pari_err_TYPE("computeK",Vga);
  if (d==1)
  {
    GEN c = gel(Vga,1);
    if (gequal0(c))
      return mkvec4(gen_0, Vga, gen_0, gen_0);
    if (gequal1(c))
      return mkvec4(gen_0, Vga, gen_0, gen_0);
  }
  else
    if (d==2 && gequal0(gel(Vga,1)) && gequal1(gel(Vga,2)))
      return mkvec4(gen_0, Vga, gen_0, gen_0);
  bitprec = prec2nbits(prec);
  E = LOG2*bitprec; EC2=E/(C*C);
  tmax = dbltor(EC2);
  VVS = computeKsmallinit(Vga, C, bitprec);
  if (d == 2)
  {
    GEN di = gsub(gel(Vga, 1), gel(Vga, 2));
    if (typ(di)==t_INT && mpodd(di))
      VVL = computeKlargeinit0(Vga, 0);
    else
      VVL = computeKlargeinit(Vga, C, bitprec);
  }
  else
    VVL = computeKlargeinit(Vga, C, bitprec);
  p4 = mkvec4(tmax, Vga, VVS, VVL);
  return gerepilecopy(ltop, p4);
}

GEN
gammamellininvrt(GEN K, GEN s, long prec)
{
  return mellininv(s, gel(K, 1), gel(K,2), gel(K, 3), gel(K,4), prec);
}

GEN
computeKderiv(GEN Vga, long m, long prec)  /* closure */
{
  pari_sp ltop = avma;
  const double C = 8.5;
  GEN VVS, VVL;  /* vec */
  GEN tmax = gen_0;   /* mp */
  double E, EC2;
  GEN p4;  /* closure */
  long bitprec;
  if (!is_matvec_t(typ(Vga))) pari_err_TYPE("computeK",Vga);
  bitprec = prec2nbits(prec);
  E = LOG2*bitprec; EC2=E/(C*C);
  tmax = dbltor(EC2);
  VVS = computeKderivsmallinit(Vga, m, C, bitprec);
  if (isvgaspec(Vga))
    VVL = computeKderivlargeinit0(Vga, m, 0);
  else
    VVL = computeKderivlargeinit(Vga, m, C, bitprec);
  p4 = strtoclosure("_mellininvderiv", 5, tmax, Vga, stoi(m), VVS, VVL);
  return gerepilecopy(ltop, p4);
}

GEN
gammamellininv(GEN K, GEN s, long prec)
{
  pari_sp ltop = avma;
  GEN sd, p1;
  if (typ(K)==t_VEC)
    K = gammamellininvinit(K, prec);
  else if (typ(K)!=t_COL || lg(K)!=5)
    pari_err_TYPE("gammamellininv",K);
  sd = gpow(s, gdivgs(gen_2, lg(gel(K,2))-1), prec);
  p1 = gammamellininvrt(K, sd, prec);
  return gerepileupto(ltop, p1);
}

GEN
gammamellininvderiv(GEN Vga, long m, GEN s, long prec)
{
  pari_sp ltop = avma;
  GEN sd, p1;
  sd = gpow(s, gdivgs(gen_2, lg(Vga)-1), prec);
  p1 = closure_callgen1prec(computeKderiv(Vga, m, prec), sd, prec);
  return gerepileupto(ltop, p1);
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
lfun_get_weight(GEN Ldata) { return itos(gel(Ldata, 4)); }

GEN
lfun_get_conductor(GEN Ldata) { return gel(Ldata, 5); }

GEN
lfun_get_rootno(GEN Ldata) { return gel(Ldata, 6); }

GEN
lfun_get_residue(GEN Ldata) { return lg(Ldata)==7 ? NULL: gel(Ldata, 7); }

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

GEN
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

GEN
Lfunthetainit(GEN Ldata, long fl/*=1*/, long prec)  /* vec */
{
  pari_sp ltop = avma;
  long d, k, bitprec, L, N, NB;
  double A, E, k1;
  GEN a, Vga, r, R, K, vecan;
  long ta, la;
  if (!is_matvec_t(typ(Ldata))) pari_err_TYPE("Lfunthetainit",Ldata);
  if (lg(Ldata) == 3) Ldata = gel(Ldata, 1);
  a = lfun_get_an(Ldata); Vga = lfun_get_gammavec(Ldata);
  k = lfun_get_weight(Ldata);
  N = itos(lfun_get_conductor(Ldata)); d = lg(Vga)-1;
  A = gtodouble(gammavec_expo(Vga));
  bitprec = prec2nbits(prec); E = LOG2*bitprec;
  NB = fl ? 2*N: N;
  k1 = (double)(k-1); if (lg(Ldata)!=8) k1/=2.;
  E += k1*log(N)/2; A += k1;
  L = ceil(pow(E/(d*PI)+(A/(2*PI))*log(E/(d*PI)),d/2.)*sqrt((double)NB))+5;
  ta = typ(a);
  if (is_vec_t(ta))
  {
    la = lg(a)-1;
    if (la < L)
      pari_warn(warner,"vector of length %ld in Lfunthetainit, need %ld, results may be imprecise\n", la, L);
    L = minss(L, la);
    if (L < la)
    {
      long n;
      vecan = cgetg(L+1, t_VEC);
      for (n = 1; n <= L; ++n) gel(vecan, n) = gel(a, n);
    }
    else vecan = a;
  }
  else
  {
    long n;
    vecan = cgetg(L+1, t_VEC);
    for (n = 1; n <= L; ++n) gel(vecan, n) = closure_callgen1prec(a, stoi(n), prec);
  }
  K = gammamellininvinit(Vga, prec); R = gen_0;
  r = lg(Ldata) <= 7? gen_0: gel(Ldata, 7);
  if (!gequal0(r))
    R = gmul(gmul(r, gpow(stoi(N), gdivgs(stoi(k), 2), prec)), gammaproduct(Vga, stoi(k), prec));
  return gerepilecopy(ltop, mkvec3(vecan, K, R));
}

/* return [1^(2/d), 2^(2/d),...,lim^(2/d)] if fl = 0,
   [1^(2/d), 3^(2/d), ..., N^(2/d)] if fl = 1, where N = 2*lim\2-1. */

GEN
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
      long p, q, n;
      while ((gp = forprime_next(&iter)))
      {
        p = itos(gp);
        tmp = gpow(gp, d2, prec); q = p; tmpq = tmp;
        {
          pari_sp btop = avma;
          while (q <= lim)
          {
            for (n = q; n <= lim; n+=stq*q)
            {
              if ((n/q) % p)
                gel(v, n) = gmul(gel(v, n), tmpq);
              if (gc_needed(btop, 1))
                gerepileall(btop, 1, &v);
            }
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
Lfuntheta0(GEN Ldata, GEN t, GEN thetainit, long prec)
{
  pari_sp ltop = avma;
  long L, limt, d;
  GEN K, vecan, Vga;
  long n;
  if (!is_matvec_t(typ(Ldata))) pari_err_TYPE("Lfuntheta0",Ldata);
  if (lg(Ldata) == 3) Ldata = gel(Ldata, 1);
  if (!thetainit) thetainit = Lfunthetainit(Ldata, 1, prec);
  vecan = gel(thetainit, 1); K = gel(thetainit, 2);
  L = lg(vecan)-1;
  limt = minss(L, itos(gceil(gdivsg(L, gabs(t, prec)))));
  Vga = lfun_get_gammavec(Ldata); d = lg(Vga) - 1;
  if (d == 1)
  {
    pari_sp btop;
    GEN p3 = gen_0;
    GEN q = gexp(gmul(negr(mppi(prec)), gsqr(t)), prec);
    GEN vexp = gsqrpowers(q, limt);
    btop = avma;
    for (n = 1; n <= limt; ++n)
    {
      p3 = gadd(p3, gmul(gmul(gel(vecan, n), gpow(gmulsg(n, t), gel(Vga, 1), prec)), gel(vexp, n)));
      if (gc_needed(btop, 1))
        p3 = gerepilecopy(btop, p3);
    }
    return gerepileupto(ltop, gmulsg(2, p3));
  }
  if (d == 2 && gequal1(gabs(gsub(gel(Vga, 1), gel(Vga, 2)), prec)))
  {
    GEN s = gen_0;
    GEN q = gexp(gmul(mulsr(-2, mppi(prec)), t), prec);
    GEN v = vecmin(Vga);
    for (n = limt; n >= 1; --n)
      s = gadd(gmul(gpow(gmulsg(n, t), v, prec), gel(vecan, n)), gmul(q, s));
    return gerepileupto(ltop, gmul(gmulsg(2, q), s));
  }
  else
  {
    GEN s = gen_0, d2 = gdivgs(gen_2, d);
    for (n = 1; n <= limt; ++n)
    {
      GEN an = gel(vecan, n);
      if (!gequal0(an))
        s = gadd(s, gmul(an, gammamellininvrt(K, gpow(gmulsg(n, t), d2, prec), prec)));
    }
    return gerepileupto(ltop, s);
  }
}

GEN
Lfuntheta(GEN Ldata, GEN t, GEN thetainit, long prec)
{
  pari_sp ltop = avma;
  GEN res;
  if (!is_matvec_t(typ(Ldata))) pari_err_TYPE("Lfuntheta",Ldata);
  if (thetainit && !is_matvec_t(typ(thetainit))) pari_err_TYPE("Lfuntheta",thetainit);
  if (lg(Ldata) == 3) Ldata = gel(Ldata, 1);
  res = Lfuntheta0(Ldata, gdiv(t, gsqrt(lfun_get_conductor(Ldata), prec)), thetainit, prec);
  return gerepileupto(ltop, res);
}

/* Lfuntheta for t=sqrt(2) and t=1/sqrt(2) simultaneously */
/* If vv is set keep the current accuracy, otherwise increase
it to perform the computation. */

GEN
Lfunthetaspec(GEN Ldata, GEN thetainit, long prec)
{
  pari_sp ltop = avma;
  long L, D, NEWD;
  GEN vK, t, Vga, vecan, K;
  GEN tv2, tv12, va, d2;
  long n, d;
  long l3;
  if (!is_matvec_t(typ(Ldata))) pari_err_TYPE("Lfunthetaspec",Ldata);
  if (lg(Ldata)== 3) Ldata = gel(Ldata, 1);
  D = prec2nbits(prec);
  NEWD = !thetainit ? D + BITS_IN_LONG: D;
  prec = nbits2prec(NEWD);
  if (!thetainit) thetainit = Lfunthetainit(Ldata, 1, prec);
  Vga = lfun_get_gammavec(Ldata); d = lg(Vga)-1;
  if (d == 1 || (d == 2 && gequal1(gabs(gsub(gel(Vga, 1), gel(Vga, 2)), prec))))
  {
    GEN v2 = gsqrt(gen_2, prec), v12 = gmul2n(v2, -1);
    GEN p6 = cgetg(3, t_VEC);
    gel(p6, 1) = Lfuntheta(Ldata, v2,  thetainit, prec);
    gel(p6, 2) = Lfuntheta(Ldata, v12, thetainit, prec);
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
    gel(vK, n) = va[n] ? gammamellininvrt(K, gpow(gmulsg(n, t), d2, prec), prec) : gen_0;
  tv2 = gen_0;
  for (n = 1; n <= l3; ++n)
    tv2 = gadd(tv2, gmul(gel(vecan, n), gel(vK, 2*n)));
  tv12 = gen_0;
  for (n = 1; n <= L; ++n)
    tv12 = gadd(tv12, gmul(gel(vecan, n), gel(vK, n)));
  return gerepilecopy(ltop, mkvec2(tv2, tv12));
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
Lfunrootres(GEN Ldata, GEN thetainit, long prec)
{
  pari_sp ltop = avma;
  GEN Vga, N, rootno, r, R, a, b, c, d, e, f, dete, Nk, th1, th2, res;
  long k, D, NEWD;
  GEN tv2, tv12, p2k;
  GEN h, hi, h2;
  if (!is_matvec_t(typ(Ldata))) pari_err_TYPE("Lfunrootres",Ldata);
  if (thetainit && !is_matvec_t(typ(thetainit))) pari_err_TYPE("Lfunrootres",thetainit);
  if (lg(Ldata) == 3) Ldata = gel(Ldata, 1);
  if (!lfun_get_residue(Ldata))
  {
    rootno = lfun_get_rootno(Ldata);
    if (!gequal0(rootno))
      return gerepilecopy(ltop, mkvec3(gen_0, gen_0, rootno));
  }
  D = prec2nbits(prec);
  NEWD = !thetainit ? D + BITS_IN_LONG: D;
  prec = nbits2prec(NEWD);
  if (!thetainit) thetainit = Lfunthetainit(Ldata, 1, prec);
  k = lfun_get_weight(Ldata);
  if (!lfun_get_residue(Ldata))
  {
    GEN res = Lfuntheta(Ldata, gen_1, thetainit, prec);
    long bitprec = prec2nbits(prec);
    GEN eps = gpowgs(stor(2, prec), -bitprec/2);
    if (gcmp(gabs(res, prec), eps) > 0)
      rootno = gdiv(res,gconj(res));
    else
    {
      res = Lfunthetaspec(Ldata, thetainit, prec);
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
      GEN R = Lfuntheta(Ldata, gen_1, thetainit, prec);
      return gerepilecopy(ltop, mkvec3(gdiv(R, Nk), R, gen_m1));
    }
  }
  res = Lfunthetaspec(Ldata, thetainit, prec);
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
  th1 = Lfuntheta(Ldata, h,  thetainit, prec);
  th2 = Lfuntheta(Ldata, hi, thetainit, prec);
  c = gconj(gsub(gmul(gpowgs(h2, k), th1), th2));
  d = gsubgs(gpowgs(h2, k), 1);
  f = gmul(gpowgs(h, k), gsub(th2, th1));
  dete = gsub(gmul(a, d), gmul(b, c));
  rootno = gdiv(gsub(gmul(d, e), gmul(b, f)), dete);
  R =   gdiv(gsub(gmul(a, f), gmul(c, e)), dete);
  return gerepilecopy(ltop, mkvec3(gdiv(R, Nk), R, ropm1(rootno, prec)));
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
Lfuninit(GEN Ldata, long maxt, long maxs, long prec)  /* vec */
{
  pari_sp ltop = avma;
  GEN vecan, K, R, h;
  long bitprec;
  long k1, M, L, k, d, fle, flr;
  GEN sqN, q, qk, poqk, ehk, pol, eno, vv, Vga, r;
  GEN sqNd, d2d, h2d, d2, vroots, eh2d, tmp0;
  double A, Ap, E, Ep, hd, X1, logN, LL;
  long N, D, NEWD;
  GEN r0, R0, eno0, mvec, tmp, fa, vecc;
  long v, m0, v0, lim1, qq, rr, l1;
  long i;
  long m, sig;
  GEN p8;
  if (!is_matvec_t(typ(Ldata))) pari_err_TYPE("Lfuninit",Ldata);
  if (!maxt) maxt = 50;
  if (!maxs) maxs = 10;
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
  k1 = (double)(k-1); if (lg(Ldata)!=8) k1/=2.;
  if (lg(Ldata) > 7)
  {
    r = gel(Ldata, 7);
    if (gequal0(r)) flr = 1;
  }
  else r = gen_0;
  if (gequal0(eno)) fle = 1;
  bitprec = prec2nbits(prec);
  D = bitprec;
  NEWD = (long) ceil(D+(PI/(4*LOG2))*d*maxt);
  E = LOG2*NEWD;
  prec = nbits2prec(NEWD);
  vv = Lfunthetainit(Ldata, fle || flr, prec);
  vecan = gel(vv, 1); K = gel(vv, 2); R = gel(vv, 3); L = lg(vecan)-1;
  if (fle || flr)
  {
    GEN p10;  /* vec */
    p10 = Lfunrootres(Ldata, vv, prec);
    r0 = gel(p10, 1); R0 = gel(p10, 2); eno0 = gel(p10, 3);
    L = (long) ceil(L/sqrt(2));
    if (fle) eno = eno0;
    if (flr) {r = r0; R = R0;}
  }
  sig = maxss(1, maxss(maxs, k-maxs));
  hd = d*PI*PI/(2*(E+maxdd(PI*labs(maxt)*d/2,(d*(sig-1)-1)*log(E))));
  m0 = (long)ceil(LOG2/hd);
  h  = divrs(mplog2(prec), m0);
  hd = LOG2/m0;
  A  = gtodouble(gammavec_expo(Vga));
  Ap = (A+sig+k1)/(2*PI);
  logN = log(N);
  Ep = (E+sig*logN/2)/(d*PI);
  X1 = Ep+Ap*log(Ep);
  M = (long) ceil((logN/2+d*log(maxdd(X1,Ap))/2)/hd)+5;
  //err_printf("E=%g sig=%d Ap=%g M=%d Ep=%g X1=%g\n",E,sig,Ap,M,Ep,X1);
  sqN = gsqrt(stoi(N), prec); q = mpexp(h); qk = gpow(q, gdivgs(stoi(k), 2), prec);
  poqk = gpowers(qk, M); gel(poqk, 1) = ginv(gen_2);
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
      GEN tmp2 = gen_0, tmplim;
      long n2;
      tmplim = odd(d) ? gsqrt(gpowgs(tmp, d), LOWDEFAULTPREC) : gpowgs(tmp, d/2);
      lim1 = (floor(L/gtodouble(tmplim)) - 1)/2;
      if (lim1 < 0) lim1 = 0;
      fa = mpdiv(tmp, sqNd); tmp = gmul(tmp, d2d);
      {
        pari_sp btop = avma;
        for (n2 = 0; n2 <= lim1; ++n2)
        {
          long l17 = qq + 1;
          long j, ind;
          GEN tmp3 = cgetg(l17+1, t_VEC);
          ind = 2*n2 + 1;
          for (j = 1; j <= l17; ++j, ind *= 2)
            gel(tmp3, j) = gel(vecan, ind);
          if (!gequal0(tmp3))
            tmp2 = gadd(tmp2, gmul(gammamellininvrt(K, mpmul(gel(vroots, n2 + 1), fa), prec), tmp3));
          if (gc_needed(btop, 1)) tmp2 = gerepilecopy(btop, tmp2);
        }
      }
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
    gel(pol, m+1) = gmul(gel(poqk, m), gel(vecc, m));
  pol = RgX_renormalize_lg(pol, M+3);
  ehk = invr(qk);
  Ldata = gcopy(Ldata);
  gel(Ldata, 6) = eno;
  if (lg(Ldata) > 7) gel(Ldata, 7) = r;
  p8 = mkvec2(Ldata, mkvecn(6, h, pol, R, ehk, stoi(maxt), stoi(maxs)));
  return gerepilecopy(ltop, p8);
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
Lfun(GEN Ldata, GEN s, long flag/*=0*/, long prec)
{
  pari_sp ltop = avma;
  GEN Vga, N, eno, Ldataf, vv, h, pol, R, ehk;
  long k;
  GEN gas, z, zi, S, tmp, k2;
  long xx = fetch_user_var("x");
  if (!is_matvec_t(typ(Ldata))) pari_err_TYPE("Lfun",Ldata);
  if (!((flag & 2L) && lg(Ldata) == 3) && mustinit(Ldata, s))
  {
    long maxt = 1+(long)ceil(fabs(gtodouble(greal(s))));
    long maxs = 1+(long)ceil(fabs(gtodouble(gimag(s))));;
    Ldata = Lfuninit(Ldata, maxs, maxt, prec);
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
  else
  {
    if (typ(gas) == t_VEC) {avma = ltop; return gen_0;}
    else
    {
      GEN p5 = gdiv(S, gmul(gpow(N, gdivgs(s, 2), prec), gas));
      return gerepileupto(ltop, p5);
    }
  }
  avma = ltop;
  return gen_0;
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
  long k, l4 = 0;
  if (mustinit(Ldata, s))
  {
    long maxt = 1+(long)ceil(fabs(gtodouble(greal(s))));
    long maxs = 1+(long)ceil(fabs(gtodouble(gimag(s))));;
    Ldata = Lfuninit(Ldata, maxs, maxt, prec);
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
    if (gequal(s, stoi(k)) || (gequal0(s) && ((fl%8) < 4)))
    {
      if (odd(fl))
      {
        GEN p9;
        long j;
        p9 = cgetg(j0+2, t_VEC);
          for (j = 1; j <= j0+1; ++j)
            gel(p9, j) = mkoo();
          return gerepileupto(ltop, p9);
      }
      else
      {
        avma = ltop; return mkoo();
      }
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
    long j;
    for (j = 1; j <= j0; ++j)
      pol = gmul(pol_x(0), deriv(pol,-1));
    S = gmul(gpowgs(h, j0 + 1), gadd(gsubst(pol, 0, z), gmul(gmul(gpowgs(gen_m1, j0), eno), gconj(gsubst(pol, 0, gconj(zi))))));
    if (!gequal0(R) && gequal0(s))
    {
      GEN p10;
      p10 = gadd(S, gmul(polcoeff0(T, j0, -1), mpfact(j0)));
      return gerepileupto(ltop, p10);
    }
    else
      return gerepileupto(ltop, S);
  }
  {
    long l11;
    vres = cgetg(j0+2, t_VEC);
    for (l11 = 1; l11 <= j0 + 1; ++l11) gel(vres, l11) = gen_0;
  }
  l4 = (fl%8) >= 4 ? 5 : 1;
  gel(vres, 1) = Lfun(Ldata, s, l4, prec);
  {
    long j;
    for (j = 1; j <= j0; ++j)
    {
      pol = gmul(pol_x(0), deriv(pol,-1));
      gel(vres, j+1) = gmul(gpowgs(h, j+1), gadd(gsubst(pol, 0, z), gmul(gmul(gpowgs(gen_m1, j), eno), gconj(gsubst(pol, 0, gconj(zi))))));
      if (!gequal0(R) && gequal0(s))
      {
        gel(vres, j+1) = gadd(gel(vres, j+1), gmul(polcoeff0(T, j, -1), mpfact(j)));
      }
    }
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
    long maxt = 1+(long)ceil(fabs(gtodouble(greal(s))));
    long maxs = 1+(long)ceil(fabs(gtodouble(gimag(s))));;
    Ldata = Lfuninit(Ldata, maxs, maxt, prec);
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
