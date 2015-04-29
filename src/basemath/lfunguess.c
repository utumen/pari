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
/**                 L-functions: Guess missing data                **/
/**                                                                **/
/********************************************************************/

#include "pari.h"
#include "paripriv.h"

#define PI M_PI

/*******************************************************************/
/*                   Theta equations                               */
/*******************************************************************/

static GEN
lfunF(GEN data, GEN x, long prec)
{
  GEN N, r, R = gen_0, exk2;
  GEN ldata;
  long k, bitprec;
  if (!is_matvec_t(typ(data))) pari_err_TYPE("lfunF",data);
  bitprec = prec2nbits(prec);
  data = lfunthetacheckinit(data, gexp(x, LOWDEFAULTPREC), 0, &bitprec, 1);
  ldata = ldesc_get_ldata(data);
  k = ldata_get_weight(ldata); N = ldata_get_conductor(ldata);
  r = ldata_get_residue(ldata);
  R = lfunrtoR(gammafactor(ldata_get_gammavec(ldata)), N, r, k, prec);
  exk2 = gexp(gdivgs(gmulsg(k, x), 2), prec);
  return gsub(gmul(exk2, lfuntheta(data, gexp(x, prec), 0, prec)), gdiv(R, exk2));
}

static GEN
matderivF(long nr, GEN w12)
{
  GEN M = cgetg(nr+1, t_MAT);
  long i, j;
  pari_sp av = avma;
  for(j=1; j<= nr; ++j)
    gel(M, j) = zerocol(nr);
  gcoeff(M, 1, 1) = gen_1;
  for(j=1; j< nr; ++j)
  {
    for(i=1; i<=j; ++i)
    {
      /* M[i,j+1] += (w12+i-1)*M[i,j]; */
      gcoeff(M, i, j+1) = gadd(gcoeff(M, i, j+1), gmul(gaddgs(w12,i-1), gcoeff(M, i,j)));
      /* M[i+1,j+1] += M[i,j]; */
      gcoeff(M, i+1, j+1) = gadd(gcoeff(M, i+1, j+1), gcoeff(M, i,j));
    }
  }
  return gerepilecopy(av, M);
}

GEN
vecFl(GEN ldata, GEN x, GEN w12, long nr, long L, long prec)
{
  GEN t, tN, tr, Fl;
  long r,l;
  t = gexp(x, prec);
  tN = gdiv(t, gsqrt(ldata_get_conductor(ldata), prec));
  tr = gpow(t, w12, prec);
  Fl = cgetg(nr+1, t_MAT);
  for(r=0; r<nr; ++r)
  {
    GEN Kr, Flr;
    Flr = cgetg(L+1, t_COL);
    Kr = gammamellininvinit(ldata_get_gammavec(ldata), r, prec);
    for(l=1; l<=L; ++l)
      gel(Flr, l) = gmul(powuu(l,r), gammamellininv(Kr, mulsr(l,tN), r, prec));
    if(r) tr = gmul(tr, tN);
    gel(Fl, r+1) = gmul(tr, Flr);
  }
  return Fl;
}

GEN
vecF(GEN ldata, GEN x, long nr, long L, long prec)
{
  GEN w12 = gdiv(stoi(ldata_get_weight(ldata)),stoi(2));
  return gmul(vecFl(ldata, x, w12, nr, L, prec), matderivF(nr, w12));
}

/* select null equations */
GEN
vecFnull(GEN ldata, long nr, long L, long prec)
{
  long i, j;
  GEN vFn, vF;
  pari_sp av = avma;
  if( !is_pm1(ldata_get_rootno(ldata)) )
    pari_err(e_MISC, "vecFnull: need root number = +/-1");
  vFn = cgetg(nr + 1, t_MAT);
  /* select columns 1, 3, ... if odd and 2, 4, ... if even */
  j = gequal1(ldata_get_rootno(ldata)) ?  2 : 1;
  nr = 2*nr - 2 + j;
  vF = vecF(ldata, gen_0, nr, L, prec);
  for (i=1; j<=nr; j+=2) vFn[i++] = vF[j];
  return gerepilecopy(av, vFn);
}

/* write a system of n equations which should be 0 */
GEN
polynomialsystem(GEN ldata, long n, long flag, long prec)
{
  GEN data, eno, Eq;
  long d;
  d = ldata_get_degree(ldata); eno = ldata_get_rootno(ldata);
  Eq = cgetg(n+1, t_VEC);
  if(flag == 0)
  {
    /* use F(it) values for 0 < t < d*Pi/4 */
    GEN tmax = gtofp(dbltor(d*PI/4*.5), prec);
    long k;
    data = lfunthetainit(ldata, expIr(gmul(tmax, mkfrac(stoi(11), stoi(10)))), 0, prec);
    for(k = 1; k <= n; ++k)
      gel(Eq, k) = lfunF(data, gdivgs(gmulsg(k, gmul(gen_I(), tmax)), n), prec);
    if (gequal1(eno)) Eq = gimag(Eq);
    else if (gequalm1(eno)) Eq = greal(Eq);
    else Eq = gsub(Eq, gmul(eno, gconj(Eq)));
  }
  else if(flag == 1)
  {
    long L = lfunthetaneed(ldata, gen_1, 2*n+1, prec);
    Eq = gmul(lfundir(ldata, L, prec), vecFnull(ldata, n, L, prec));
  }
  else
    pari_err(e_MISC, "other types of systems not yet implemented");
  return Eq;
}

/*******************************************************************/
/*       Compute root number and residues + guess conductor        */
/*******************************************************************/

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

/* Several cases:
1) (Most frequent): N known, w, R's unknown.
2) (Less frequent): N unknown, R's known, and w known.
3) (Less frequent): N unknown, R's known, and w unknown.
4) (Less frequent): N unknown, R's unknown, and w known.
5) (Least frequent): N unknown, R's unknown, w unknown.
*/

/* Called from lfunroot_bitprec: bitprec and thetainit are OK. */

/*
static GEN
lfunrootvecres_bitprec(GEN ldata, GEN thetainit, long bitprec)
{
*/

/* lfuntheta for t=sqrt(2) and t=1/sqrt(2) simultaneously */
/* If tech is set keep the current accuracy, otherwise increase
it to perform the computation. */

static GEN
lfunthetaspec_bitprec(GEN data, long bitprec)
{
  pari_sp ltop = avma;
  GEN vK, t, Vga, vecan, K, ldata, theta, thetainit;
  GEN tv2, tv12, va, v2, v12;
  GEN t2, vroots;
  long L, Lhalf, prec, n, d;
  v2 = gsqrt(gen_2, nbits2prec(bitprec)); v12 = gmul2n(v2, -1);
  theta = lfunthetacheckinit(data, v12, 0, &bitprec, 1);
  ldata = ldesc_get_ldata(theta); thetainit = ldesc_get_tech(theta);
  prec = nbits2prec(bitprec);
  Vga = ldata_get_gammavec(ldata); d = lg(Vga)-1;
  if (d == 1 || lfunisvgaell(Vga, 1))
  {
    GEN res = cgetg(3, t_VEC);
    gel(res, 1) = lfuntheta_bitprec(theta, v2,  0, bitprec);
    gel(res, 2) = lfuntheta_bitprec(theta, v12, 0, bitprec);
    return gerepileupto(ltop, res);
  }
  vecan = theta_get_an(thetainit); L = lg(vecan)-1; K = theta_get_K(thetainit);
  t = ginv(gsqrt(gmul2n(ldata_get_conductor(ldata), 1), prec));
  Lhalf = L/2;
  va = cgetg(L+1, t_VECSMALL);
  for (n = 1; n <= L; n++)
    va[n] = gequal0(gel(vecan, n)) ? 0 : 1;
  for (n = 1; n <= Lhalf; n++)
    if (!gequal0(gel(vecan, n))) va[2*n] = 1;
  vroots = mkvroots(d, L, 0, prec);
  t2 = gpow(t, gdivgs(gen_2, d), prec);
  vK = cgetg(L+1, t_VEC);
  for (n = 1; n <= L; ++n)
    gel(vK, n) = va[n] ? gammamellininvrt_bitprec(K, gmul(t2, gel(vroots,n)), bitprec) : gen_0;
  tv2 = gen_0;
  for (n = 1; n <= Lhalf; ++n)
    tv2 = gadd(tv2, gmul(gel(vecan, n), gel(vK, 2*n)));
  tv12 = gen_0;
  for (n = 1; n <= L; ++n)
    tv12 = gadd(tv12, gmul(gel(vecan, n), gel(vK, n)));
  return gerepilecopy(ltop, mkvec2(tv2, tv12));
}

/* To be used when R is known. r is either NULL or [[be, R_be]]. */
/* Not stack safe. */

static GEN
lfunrootno_bitprec(GEN data, long bitprec)
{
  GEN ldata = ldesc_get_ldata(data);
  GEN thetainit = ldesc_get_tech(data), res, eps;
  GEN r, R, be = gen_0, Rbe = gen_0, tv2, tv12, p2k, rootno, rnop;
  long prec = nbits2prec(bitprec);
  r = ldata_get_residue(ldata);
  if(r)
  {
    R = theta_get_R(thetainit);
    if (typ(R) == t_VEC)
    {
      R = gel(R, 1); be = gel(R, 1); Rbe = gel(R, 2);
      r = gmael(r, 1, 2);
    }
    else {Rbe = R; be = stoi(ldata_get_weight(ldata));}
  }
  else r = gen_0;
  res = gsub(lfuntheta_bitprec(data, gen_1, 0, bitprec), Rbe);
  eps = gpowgs(stor(2, prec), -bitprec/2);
  if (gcmp(gabs(res, prec), eps) > 0) rootno = gdiv(res, gconj(res));
  else
  {
    res = lfunthetaspec_bitprec(data, bitprec);
    tv2 = gel(res, 1); tv12 = gel(res, 2);
    if (!gequal0(Rbe))
    {
      GEN tbe = gpow(gen_2, gdivgs(be, 2), prec);
      tv12 = gsub(tv12, gmul(Rbe, tbe)); tv2 = gsub(tv2, gdiv(Rbe, tbe));
    }
    p2k = int2n(ldata_get_weight(ldata));
    rootno = gdiv(tv12, gmul(gsqrt(p2k, prec), gconj(tv2)));
  }
  rnop = ldata_get_rootno(ldata);
  if ((!gequal0(rnop)) && gcmp(gabs(gsub(rnop, rootno), prec), eps) > 0)
    pari_err(e_MISC, "given root number incorrect in lfunrootres");
  return mkvec3(r, Rbe, ropm1(rootno, prec));
}

/* Find root number and/or residues when L-function coefficients and
   conductor are known. For the moment at most a single residue allowed. */

GEN
lfunrootres_bitprec(GEN data, long bitprec)
{
  pari_sp ltop = avma;
  GEN N, rootno, r, R, a, b, c, d, e, f, dete, th1, th2, res;
  GEN tv2, tv12, p2k, t0, be, tbe, tkbe, tk2, tmp;
  GEN ldata, FVga;
  long k, prec = nbits2prec(bitprec);
  ldata = lfunmisc_to_ldata(data, prec);
  r = ldata_get_residue(ldata); k = ldata_get_weight(ldata);
  data = lfunthetacheckinit(data, gsqrt(ghalf, prec), 0, &bitprec, 1);
  if (r && (typ(r) != t_VEC)) r = mkvec(mkvec2(stoi(k), gcopy(r)));
  if (!r || (lg(r) == 1) || ((lg(r) == 2) && !gequal0(gmael(r, 1, 2))))
    return gerepilecopy(ltop, lfunrootno_bitprec(data, bitprec));
  if (lg(r) > 2)
    pari_err(e_MISC, "multiple poles not yet implemented in lfunrootres");
  /* Now residue unknown, and r = [[be,0]]. */
  prec = nbits2prec(bitprec);
  be = gmael(r, 1, 1);
  N = ldata_get_conductor(ldata);
  rootno = ldata_get_rootno(ldata);
  FVga = gammafactor(ldata_get_gammavec(ldata));
  if (ldata_isreal(ldata) && gequalm1(rootno))
  {
    GEN R = lfuntheta_bitprec(data, gen_1, 0, bitprec);
    tmp = mkvec(mkvec2(be, R)); r = lfunRtor(FVga, N, tmp, k, prec);
    return gerepilecopy(ltop, mkvec3(gmael(r, 1, 2), R, gen_m1));
  }
  res = lfunthetaspec_bitprec(data, bitprec);
  tv2 = gel(res, 1); tv12 = gel(res, 2);
  if (gequalgs(gmulsg(2, be), k))
    pari_err(e_MISC, "pole at k/2 not yet implemented in lfunrootres");
  if (gequalgs(be, k))
  {
    p2k = int2n(k);
    a = gconj(gsub(gmul(p2k, tv2), tv12));
    b = subis(p2k, 1);
    e = gmul(gsqrt(p2k, prec), gsub(tv12, tv2));
  }
  else
  {
    tk2 = gsqrt(int2n(k), prec);
    tbe = gpow(gen_2, be, prec);
    tkbe = gpow(gen_2, gdivgs(gsubsg(k, be), 2), prec);
    a = gconj(gsub(gmul(tbe, tv2), tv12));
    b = gsub(gdiv(tbe, tkbe), tkbe);
    e = gsub(gmul(gdiv(tbe, tk2), tv12), gmul(tk2, tv2));
  }
  if (!gequal0(rootno)) R = gdiv(gsub(e, gmul(a, rootno)), b);
  else
  {
    /* Now residue unknown, r = [[be,0]], and rootno unknown. */
    t0  = mkfrac(stoi(11),stoi(10));
    th1 = lfuntheta_bitprec(data, t0,  0, bitprec);
    th2 = lfuntheta_bitprec(data, ginv(t0), 0, bitprec);
    tbe = gpow(t0, gmulsg(2, be), prec);
    tkbe = gpow(t0, gsubsg(k, be), prec); tk2 = gpowgs(t0, k);
    c = gconj(gsub(gmul(tbe, th1), th2));
    d = gsub(gdiv(tbe, tkbe), tkbe);
    f = gsub(gmul(gdiv(tbe, tk2), th2), gmul(tk2, th1));
    dete = gsub(gmul(a, d), gmul(b, c));
    rootno = gdiv(gsub(gmul(d, e), gmul(b, f)), dete);
    R = gdiv(gsub(gmul(a, f), gmul(c, e)), dete);
  }
  tmp = mkvec(mkvec2(be, R)); r = lfunRtor(FVga, N, tmp, k, prec);
  return gerepilecopy(ltop, mkvec3(gmael(r, 1, 2), R, ropm1(rootno, prec)));
}

GEN
lfunrootres(GEN data, long prec)
{
  return lfunrootres_bitprec(data, prec2nbits(prec));
}

/* lfunconductor */

/* Find conductor if unknown. */

static GEN
wrap1(void *E, GEN N)
{
  GEN data = (GEN)E, ldata, thetainit, tk, tbe, sqN, p1, p1inv, FVga;
  GEN r, R, be, t = mkfrac(stoi(11), stoi(10));
  long k, prec;
  ldata = ldesc_get_ldata(data); thetainit = ldesc_get_tech(data);
  k = ldata_get_weight(ldata); tk = gpowgs(t, k);
  prec = nbits2prec(theta_get_bitprec(thetainit)); sqN = gsqrt(N, prec);
  r = ldata_get_residue(ldata);
  if (!r) {R = gen_0; tbe = gen_1;}
  else
  {
    if (typ(r) != t_VEC) {be = stoi(k); tbe = tk;}
    else
    {
      if (lg(r) != 2)
        pari_err(e_MISC, "Should not have multiple poles in wrap1");
      r = gel(r, 1); be = gel(r, 1); r = gel(r, 2);
      tbe = gpow(t, be, prec);
    }
    FVga = gammafactor(ldata_get_gammavec(ldata));
    R = gmul(gmul(r, gpow(N, gdivgs(be, 2), prec)), gammafactproduct(FVga, be, prec));
  }
  p1 = gsub(lfuntheta0(data, gdiv(t, sqN), 0, prec), gdiv(R, tbe));
  p1inv = gsub(lfuntheta0(data, ginv(gmul(t, sqN)), 0, prec), gmul(R, tbe));
  return glog(gabs(gmul(tk, gdiv(p1, p1inv)), prec), prec);
}

static GEN
wrap2(void *E, GEN N)
{
  GEN data = (GEN)E, ldata, t1k, t2k, sqN, p1, p1inv, p2, p2inv;
  GEN thetainit, R;
  GEN t1 = mkfrac(stoi(11), stoi(10)), t2 = mkfrac(stoi(13), stoi(11));
  GEN t1be, t2be, t1bemk, t2bemk, t1kmbe, t2kmbe;
  GEN F11, F12, F21, F22, P1, P2, res;
  long k, prec;
  ldata = gel(data, 1); thetainit = gel(data, 2);
  k = ldata_get_weight(ldata);
  prec = nbits2prec(theta_get_bitprec(thetainit)); sqN = gsqrt(N, prec);
  p1 = lfuntheta0(data, gdiv(t1, sqN), 0, prec);
  p1inv = lfuntheta0(data, ginv(gmul(t1, sqN)), 0, prec);
  p2 = lfuntheta0(data, gdiv(t2, sqN), 0, prec);
  p2inv = lfuntheta0(data, ginv(gmul(t2, sqN)),  0, prec);
  t1k = gpowgs(t1, k); t2k = gpowgs(t2, k);
  R = theta_get_R(thetainit);
  if (typ(R) == t_VEC)
  {
    GEN be;
    if (lg(R) != 2)
      pari_err(e_MISC, "Should not have multiple poles in wrap2");
    be = gmael(R, 1, 1);
    t1be = gpow(t1, be, prec); t2be = gpow(t2, be, prec);
    t1bemk = gdiv(gsqr(t1be), t1k); t2bemk = gdiv(gsqr(t2be), t2k);
    t1kmbe = gdiv(t1k, t1be); t2kmbe = gdiv(t2k, t2be);
  }
  else
  {
    t1be = t1k; t2be = t2k; t1bemk = t1k; t2bemk = t2k;
    t1kmbe = gen_1; t2kmbe = gen_1;
  }
  F11 = gconj(gsub(gmul(gsqr(t1be), p1), p1inv));
  F12 = gconj(gsub(gmul(gsqr(t2be), p2), p2inv));
  F21 = gsub(gmul(t1k, p1), gmul(t1bemk, p1inv));
  F22 = gsub(gmul(t2k, p2), gmul(t2bemk, p2inv));
  P1 = gsub(gmul(t1bemk, t1be), t1kmbe);
  P2 = gsub(gmul(t2bemk, t2be), t2kmbe);
  res = gdiv(gsub(gmul(P2, F21), gmul(P1, F22)), gsub(gmul(P2, F11), gmul(P1, F12)));
  return glog(gabs(res, prec), prec);
}

/* If flag = 0 (default) return all conductors found as integers. If
flag = 1, return the approximations, not the integers. If flag = 2,
return all, even nonintegers. */

static GEN
checkconductor(GEN v, long flag)
{
  GEN w, N, err;
  long j;
  if (flag == 2) return v;
  w = cgetg(1, t_VEC);
  for (j = 1; j < lg(v); ++j)
  {
    N = gel(v, j);
    err = gabs(gsub(N, ground(N)), LOWDEFAULTPREC);
    if (gcmpgs(gmulsg(8192, err), 1) < 0)
      w = flag ? concat(w, N) : concat(w, ground(N));
  }
  return (lg(w) == 2) ? gel(w, 1) : w;
}

long
lfunconductorneed(GEN data, GEN maxcond, long prec)
{
  pari_sp av = avma;
  GEN ldata, r, ld;
  long precnew, L;
  if (!maxcond || lg(maxcond) == 1) maxcond = stoi(10000);
  ldata = lfunmisc_to_ldata(data, prec);
  r = ldata_get_residue(ldata);
  if (r && (typ(r) == t_VEC))
  {
    if (lg(r) > 2)
      pari_err(e_MISC, "multiple poles not yet implemented in lfunconductor");
    else r = gmael(r, 1, 2);
  }
  if (typ(maxcond) == t_VEC) maxcond = vecmax(maxcond);
  ld = gcopy(ldata); gel(ld, 5) = maxcond;
  precnew = nbits2prec(3*prec2nbits(prec)/2);
  if ((!r) || (!gequal0(r)))
    L = lfunthetaneed(ld, mkfrac(stoi(10), stoi(11)), 0, precnew);
  else
    L = lfunthetaneed(ld, mkfrac(stoi(11), stoi(13)), 0, precnew);
  avma = av;
  return L;
}

GEN
lfunconductor(GEN data, GEN maxcond, long flag, long prec)
{
  pari_sp ltop = avma;
  long precnew;
  GEN ld, r, v, ldata;
  if (!maxcond) maxcond = stoi(10000);
  ldata = lfunmisc_to_ldata(data, prec);
  r = ldata_get_residue(ldata);
  if (r && (typ(r) == t_VEC))
  {
    if (lg(r) > 2)
      pari_err(e_MISC, "multiple poles not yet implemented in lfunconductor");
    else r = gmael(r, 1, 2);
  }
  if (typ(maxcond) != t_VEC)
    maxcond = mkvec2(mkfrac(stoi(9), stoi(10)), gcopy(maxcond));
  ld = gcopy(ldata); gel(ld, 5) = gel(maxcond, 2);
  precnew = nbits2prec(3*prec2nbits(prec)/2);
  if ((!r) || (!gequal0(r)))
  {
    data = lfunthetainit(ld, mkfrac(stoi(10), stoi(11)), 0, precnew);
    v = zhunt((void*)data, wrap1, gel(maxcond, 1), gel(maxcond, 2), gen_2, 14, precnew);
  }
  else
  {
    data = lfunthetainit(ld, mkfrac(stoi(11), stoi(13)), 0, precnew);
    v = zhunt((void*)data, wrap2, gel(maxcond, 1), gel(maxcond, 2), gen_2, 14, precnew);
  }
  return gerepilecopy(ltop, checkconductor(v, flag));
}

/*******************************************************************/
/*                           Zeros                                 */
/*******************************************************************/

static GEN
lfunhardyzeros(GEN ldata, GEN t, GEN gprec)
{
  pari_sp ltop = avma;
  long prec = itos(gprec);
  GEN p1;
  p1 = lfunhardy(ldata, t, prec);
  return gerepileupto(ltop, gprec_w(p1, prec));
}

static GEN
wrap_lfunhardy(void * _cargs, GEN t)
{
  GEN _args = (GEN) _cargs;
  return lfunhardyzeros(gel(_args,1), t, gel(_args,2));
}

static GEN
lfuncenterinit_bitprec(GEN ldata, long maxt, long bitprec)
{
  if (is_ldesc(ldata) && ldesc_get_type(ldata) == t_LDESC_INIT)
    return ldata;
  ldata = lfunmisc_to_ldata(ldata, nbits2prec(bitprec));
  return lfuninit_bitprec(ldata, maxt, 2 + ldata_get_weight(ldata)/2, 0, bitprec);
}

long
lfunorderzero_bitprec(GEN ldata, long bitprec)
{
  pari_sp ltop = avma;
  GEN eps, eno, ldataf;
  long ct0, ct, st, res = 0;
  long prec = nbits2prec(bitprec);
  if (is_ldesc(ldata) && ldesc_get_type(ldata) == t_LDESC_PRODUCT)
  {
    GEN M = gel(ldesc_get_tech(ldata), 1);
    long ct = 0, i;
    for (i = 1; i < lg(M); ++i)
      ct += lfunorderzero_bitprec(gel(M, i), bitprec);
    return ct;
  }
  ldata = lfuncenterinit_bitprec(ldata, 2, bitprec);
  ldataf = ldesc_get_ldata(ldata);
  eno = ldata_get_rootno(ldataf);
  eps = real2n(-bitprec/2, prec);
  if (!ldata_get_selfdual(ldataf))
  {
    ct0 = gequal1(eno) ? 0 : 1;
    st = 2;
  }
  else
  {
    ct0 = 0; st = 1;
  }
  for (ct = ct0; ct <= 100; ct += st)
    if (gcmp(gabs(lfuncenterderiv_bitprec(ldata, ct, bitprec), prec), eps) > 0)
    {
      res = ct;
      break;
    }
  avma = ltop;
  return res;
}

long
lfunorderzero(GEN ldata, long prec)
{
  return lfunorderzero_bitprec(ldata, prec2nbits(prec));
}

GEN
lfunzeros_bitprec(GEN ldata, GEN lim, long divz/*=0*/, long bitprec)
{
  pari_sp ltop = avma, btop;
  GEN ldataf, tech, N, pi2, Y, cN, pi2div, eps, w, T, T0, tmp, p2, Vga;
  long maxt, d, NEWD, precinit, ct, s, s1;
  long prec = nbits2prec(bitprec);
  if (!divz) divz = 8;
  if (!lim) lim = stoi(50);
  if (typ(lim) == t_VEC)
    maxt = ceil(gtodouble(gel(lim, 2)));
  else
  {
    maxt = ceil(gtodouble(lim)); lim = mkvec2(gen_0, lim);
  }
  if (is_ldesc(ldata) && ldesc_get_type(ldata) == t_LDESC_PRODUCT)
  {
    GEN M = gel(ldesc_get_tech(ldata), 1);
    long i, l = lg(M)-1;
    GEN p2 = cgetg(l+1, t_VEC);
    for (i = 1; i <= l; ++i)
      p2 = lfunzeros_bitprec(gel(M, i), lim, divz, bitprec);
    return gerepileupto(ltop, vecsort0(shallowconcat1(p2), NULL, 0));
  }
  ldata = lfuncenterinit_bitprec(ldata, maxt, bitprec);
  ldataf = ldesc_get_ldata(ldata);
  tech = ldesc_get_tech(ldata);
  if (maxt > lfun_get_maxt(tech))
    pari_warn(warner, "Warning: zeros to larger height than initialization");
  Vga = ldata_get_gammavec(ldataf); d = lg(Vga) - 1;
  N = ldata_get_conductor(ldataf);
  NEWD = minss((long) ceil(bitprec+(PI/(4*LOG2))*d*maxt), prec2nbits(lfun_get_precision(tech)));
  precinit = prec; prec = nbits2prec(NEWD);
  pi2 = Pi2n(1, prec);
  Y = mkvec2(ldata, stoi(prec));
  cN = gaddsg(d, gmulsg(2, glog(gmax(gen_1, gdiv(N, gpowgs(Pi2n(-1, prec), d))), prec)));
  pi2div = gdivgs(pi2, labs(divz));
  eps = real2n(-prec2nbits(prec)/2, prec);
  w = zerovec(10000); ct = 0;
  if (gequal0(gel(lim, 1)))
  {
    if (lg(ldataf) <= 7 || gequal0(ldata_get_residue(ldataf)))
      ct = lfunorderzero(ldata, prec);
  }
  if (ct)
    T = gmax(gel(lim, 1), gpow(eps, gdivgs(gen_1, ct), prec));
  else
    T = gel(lim, 1);
  s = gsigne(lfunhardyzeros(ldata, T, stoi(prec)));
  btop = avma;
  while (gcmpgs(T, maxt) < 0)
  {
    s1 = s; T0 = T;
    while (s1 == s)
    {
      T = gadd(T, gdiv(pi2div, gadd(cN, gmulsg(d, glog(gmax(gen_1, gdiv(T, pi2)), prec)))));
      if (gcmpgs(T, maxt) > 0) goto label1;
      else s1 = gsigne(lfunhardyzeros(ldata, T, stoi(prec)));
      if (gc_needed(btop, 1))
        T = gerepilecopy(btop, T);
    }
    tmp = zbrent(Y, wrap_lfunhardy, T0, T, prec);
    if (gcmpgs(tmp, maxt) <= 0)
    {
      gel(w, ++ct) = tmp; s = s1;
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
      GEN wi = gel(w, i);
      gel(p2, i) = (typ(wi) == t_REAL) ? rtor(wi, precinit) : wi;
    }
  }
  return gerepilecopy(ltop, p2);
}

GEN
lfunzeros(GEN ldata, GEN lim, long divz, long prec)
{
  return lfunzeros_bitprec(ldata, lim, divz, prec2nbits(prec));
}

/*******************************************************************/
/*                   Euler factors                                 */
/*******************************************************************/

/* introduce formal Euler factor at p of degree d and weight w
   if fl=0, assume regular prime, ie all roots have absolute
   value p^w/2 */

/*
 install(formaleuler,"GLLD0,L,")
 formaleuler(3,4,3)
 */
GEN
formaleuler(GEN p, long d, long w, long fl)
{
  GEN pol, var, range, s;
  long nv = d/2, vs, j;
  pari_sp av = avma;
  /* local sign unknown ? */
  if( w%2 ) {
    s = gen_1;
    vs = 0;
  } else {
    s = varlower("s",-1);
    vs = 1;
  }
  /* unknown coefficients */
  var = cgetg(nv+vs+1, t_VEC);
  for(j=1;j<=nv;++j)
  {
    GEN name = Strprintf("c%s_%ld",mkvec2(p,stoi(j)));
    gel(var, j) = varlower(GSTR(name), -1);
  }
  if (vs)
    gel(var, nv+vs) = s;
  /* ranges and Ramanujan bound */
  range = cgetg(nv+vs+1, t_VEC);
  for(j=1;j<=nv;++j)
  {
    GEN m = gfloor(mulii(binomialuu(d,j), gpowgs(p, j*w/2)));
    gel(range, j) = mkvec2(gneg(m), m);
  }
  if (vs)
    gel(range, nv+vs) = mkvec2(gen_m1, gen_1);
  /* polynomial */
  pol = cgetg(d+2, t_VEC);
  gel(pol, 1) = gen_1;
  gel(pol, d+1) = gmul(s, gpowgs(p, w*d/2));
  for(j=1;j<=d/2;++j)
    gel(pol, j+1) = gel(var, j);
  for(j=1;j<=(d-1)/2;++j)
    gel(pol, d-j+1) = gmul(s, gmul(gel(var, j), gpowgs(p, w*(d-2*j)/2)));
  pol = gtopolyrev(pol, -1);

  return gerepilecopy(av, mkvec3(pol, var, range));
}

/* replace 0 Euler factors by formal ones.
 * first replace all zero factors in lfundef and
 * add extra factors in P */

/*
 install(ldefsetformaleuler, "G")
 ldefsetformaleuler([[ n->1,[3,0]],0,[0,1],1,13,1])
 */

static GEN
ldefsetformaleuler_shallow(GEN lfundef, GEN P)
{
  long w, d, nbad, j;
  GEN dir, var, range;
  pari_sp av = avma;

  if (ldata_get_type(lfundef) != t_LFUN_GENERIC)
    pari_err(e_MISC, "ldefsetformaleuler: only applies to generic L-functions");

  var = cgetg(1, t_VEC);
  range = cgetg(1, t_VEC);

  d = ldata_get_degree(lfundef);
  w = ldata_get_weight(lfundef)-1;
  dir = gel(ldata_get_an(lfundef), 2);
  if (typ(dir)==t_VEC)
  {
    if (lg(dir) > 1)
    {
      long t = typ(gel(dir, 1));
      if(t==t_VEC||t==t_CLOSURE)
      {
        nbad = lg(dir);
        for(j=2;j<nbad;++j)
        {
          GEN fp, p, pol;
          fp = gel(dir, j);
          p = gel(fp, 1); pol = gel(fp, 2);
          if( gequal0(pol) )
          {
            GEN tmp = formaleuler(p, d, w, 0);
            gel(fp, 2) = gel(tmp, 1);
            var = concat(var, gel(tmp, 2));
            range = concat(range, gel(tmp, 3));
          }
        }
        return gerepilecopy(av, mkvec3(lfundef, var, range));
      }
    }
  }
  return lfundef;
}

GEN
ldefsetformaleuler(GEN lfundef, GEN P)
{
  return ldefsetformaleuler_shallow(gcopy(lfundef), P);
}

/* solve polynomial system */

static GEN
intsolve_trial(GEN eq, GEN var, GEN range, long prec)
{
  GEN best, zbest = gen_0, z, r, score;
  forvec_t T;
  pari_sp av = avma;
  best = stoi(lg(var));
  if (!forvec_init(&T, range, 0))
  { avma = av;
    return mkvec2(cgetg(1, t_VEC),gen_0);
  }
  while ((z = forvec_next(&T)))
  {
    r = gsubstvec(eq, var, z);
    score = vecmax(gabs(r, prec));
    if (gcmp(score, best)<0)
    {
      best = score;
      zbest = z;
    }
    /*if (loop_break()) break;*/
  }
  return gerepilecopy(av, mkvec2(zbest, best));
}

static GEN
matjacobi(GEN eq, GEN var)
{
  long ne, nv, i, j;
  GEN jac;
  pari_sp av=avma;
  ne = lg(eq);
  nv = lg(var);
  jac = cgetg(nv, t_MAT);
  for(j=1; j < nv;++j)
  {
    gel(jac, j) = cgetg(ne, t_COL);
    for(i=1;i < ne;++i)
      gmael(jac, i, j) = deriv(gel(eq, i), gvar(gel(var, j)));
  }
  return gerepilecopy(av, jac);
}

static  GEN
_colsubstvec(GEN eq, GEN v, GEN z)
{
  long ne, i;
  GEN eqz;
  ne = lg(eq);
  eqz = cgetg(ne, t_COL);
  for (i = 1; i < ne; ++i)
      gel(eqz, i) = gsubstvec(gel(eq, i), v, z);
  return eqz;
}

static  GEN
_matsubstvec(GEN mat, GEN v, GEN z)
{
  long nc, j;
  GEN matz;
  nc = lg(mat);
  matz = cgetg(nc, t_MAT);
  for (j = 1; j < nc; ++j)
      gel(matz, j) = _colsubstvec(gel(mat, j), v, z);
  return matz;
}

static GEN
_randomcol(GEN range, long prec)
{
  GEN z;
  long i;
  i = lg(range);
  z = cgetg(i, t_COL);
  for(--i;i>0;--i)
  {
    GEN m = gmael(range, i, 1), M = gmael(range, i, 2);
    gel(z, i) = gadd(m, gmul(gsub(M, m), randomr(prec)));
  }
  return z;
}

static GEN
intsolve_newton(GEN eq, GEN var, GEN range, long maxz, long niter, long prec)
{
  long i;
  GEN jac, z, jacz, eqz, score, best, zbest = gen_0;
  pari_sp av, av2;
  av = avma;
  jac = matjacobi(eq, var);
  best = stoi(lg(range));
  av2 = avma;
  for(;maxz>0;--maxz)
  {
    z = _randomcol(range, prec);
    for(i=0;i<niter;++i)
    {
      eqz = _colsubstvec(eq, var, z);
      jacz = _matsubstvec(jac, var, z);
      z = gsub(z, gmul(ginv(jacz), eqz));
      if (gc_needed(av2, 1))
        z = gerepilecopy(av2, z);
    }
    score = vecsum(gabs(gsub(z, ground(z)), prec));
    if( gcmp(score, best) < 0 )
    {
      best = score;
      zbest = z;
    }
  }
  return gerepilecopy(av, mkvec2(zbest, best));
}

/* remark: in place */
GEN
lfunguesseuler(GEN lfundef, long flag, long prec)
{
  GEN tmp, lfunvar, eq, var, range, z;
  pari_sp av = avma;
  tmp = ldefsetformaleuler(lfundef, NULL);
  lfunvar = gel(tmp, 1);
  var = gel(tmp, 2);
  range = gel(tmp, 3);
  eq = polynomialsystem(lfunvar, lg(var)-1, 0, prec);
  if( flag == 0)
    tmp = intsolve_newton(eq, var, range, 10, 10, prec);
  else
    tmp = intsolve_trial(eq, var, range, prec);

  /* TODO: check success */
  z = ground(gel(tmp, 1));

  /* write corrected Euler factors in lfundef */
  {
    GEN dir;
    long nbad, j;
    dir = ldata_get_an(lfunvar);
    nbad = lg(dir);
    for(j=2;j<nbad;++j)
        gmael(dir, j, 2) = gsubstvec(gmael(dir, j, 2), var, z);
  }
  return gerepilecopy(av, lfunvar);
}

