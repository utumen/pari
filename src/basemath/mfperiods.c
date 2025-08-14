/* Copyright (C) 2016  The PARI group.

This file is part of the PARI/GP package.

PARI/GP is free software; you can redistribute it and/or modify it under the
terms of the GNU General Public License as published by the Free Software
Foundation; either version 2 of the License, or (at your option) any later
version. It is distributed in the hope that it will be useful, but WITHOUT
ANY WARRANTY WHATSOEVER.

Check the License for details. You should have received a copy of it, along
with the package; see the file 'COPYING'. If not, write to the Free Software
Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA. */

/*************************************************************************/
/*                                                                       */
/*              Periods and Quasi-periods of Modular forms               */
/*                                                                       */
/*************************************************************************/
#include "pari.h"
#include "paripriv.h"

#define DEBUGLEVEL DEBUGLEVEL_mf

/* Computation of $r_f(ga) */

static GEN
normalizevec(GEN P, long prec)
{
  long lx, i, ik = 0, e = -1000;
  GEN Q = cgetg_copy(P, &lx), r = NULL, E = gneg(gexp(gen_1, prec)), s;
  setvarn(Q, 0);
  for (i = 2; i < lx; i++)
  {
    long ez = gexpo(gel(P, i));
    if (ez > e) { e = ez; ik = i; }
  }
  r = gabs(gel(P, ik), prec);
  if (gequal0(r)) return mkvec2(gen_0, gen_0);
  for (i = 2; i < lx; i++)
  {
    GEN v = lindep0(mkvec3(E, gen_m1, gdiv(gel(P, i), r)), 0);
    if (!gequal0(gel(v, 1)))
      pari_err(e_MISC, "cannot rationalize in nomalizevec");
    gel(Q, i) = gdiv(gel(v, 2), gel(v, 3));
  }
  s = content(Q); Q = gdiv(Q, s); r = gmul(r, s);
  if (gsigne(r) < 0) { Q = gneg(Q); r = gneg(r); }
  return mkvec2(Q, r);
}

GEN
mfperiodsgamma(GEN mf, GEN f, GEN ga, long prec)
{
  pari_sp av = avma;
  GEN Nk = mfparams(mf), N = gel(Nk, 1), c, d;
  GEN FS, R, RR, RI;
  long k = itos(gel(Nk, 2));
  if (typ(ga) == t_MAT) { c = gcoeff(ga, 2, 1); d = gcoeff(ga, 2, 2); }
  else { c = N; d = gneg(gmul(c, ga)); }
  if (typ(c) != t_INT || typ(d) != t_INT)
    pari_err_TYPE("mfperiodgamma", mkvec2(c, d));
  if (signe(modii(c, N)))
    pari_err(e_MISC,"ga not in gamma0(N) in mfperiodsgamma");
  if(!signe(c)) return gc_GEN(av, mkvec2(mkvec2(gen_0, gen_0), mkvec2(gen_0, gen_0)));
  FS = mfsymbol(mf, f, prec);
  R = mfsymboleval(FS, mkvec2(gneg(gdiv(d, c)), mkoo()), NULL, prec);
  R = gmul(gdiv(gpowgs(PiI2(prec), k - 1), mpfact(k - 2)), R);
  RI = normalizevec(gimag(R), prec); RR = normalizevec(greal(R), prec);
  return gc_GEN(av, mkvec2(RI, RR));
}

/* Include if patch lim/40 not included */
#if 0
GEN
mymfatkininit(GEN mf, long Q, long flag, long prec)
{
  long ct = 0;
  while (ct <= 2)
  {
    GEN M = gel(mfatkininit_i(mf, Q, flag, prec), 2);
    if (gequal1(gsqr(M))) return M;
    ct++; prec <<= 1;
  }
  pari_err(e_MISC, "cannot compute mfatkininit");
  return NULL; /* LCOV_EXCL_LINE */
}
#endif

GEN
mfatkinker(GEN mf, long Q, long eps, long fl, long prec)
{
  pari_sp av = avma;
  GEN M, Nk, cM, Z, B;
  long N, lm, lz, i;
  mf = checkMF(mf); Nk = mfparams(mf); N = itos(gel(Nk, 1));
  if (N%Q||cgcd(N/Q,Q) != 1) pari_err(e_MISC,"incorrect Q in mfatkinker");
  M = gel(mfatkininit(mf, Q, prec), 2);
  cM = content(M); lm = lg(M);
  M = gdiv(M, content(M));
  Z = ZM_ker(gsub(M, gmul(gdivsg(eps, cM), matid(lm - 1))));
  if (fl)
  {
    lz = lg(Z); B = cgetg(lz, t_VEC);
    for (i = 1; i < lz; i++) gel(B, i) = mflinear(mfbasis(mf, 4), gel(Z, i));
  }
  else B = Z;
  return gc_upto(av, B);
}

GEN
mfveccoefs(GEN B, long m)
{
  GEN M;
  long lB = lg(B), j;
  M = cgetg(lB, t_MAT);
  for (j = 1; j < lB; j++)
    gel(M, j) = shallowtrans(mfcoefs(gel(B, j), m, 1));
  return M;
}

long
matsturm(GEN M)
{
  pari_sp av = avma;
  long d = lg(M) - 1, lim, st;
  if (d == 0 || typ(M) != t_MAT) pari_err_TYPE("matsturm", M);
  lim = lg(gel(M, 1)) - 1;
  for (st = d; st <= lim; st++)
  {
    long r = rank(matslice(M, 1, st, 1, d));
    if (r == d) return gc_long(av, st - 1);
  }
  pari_err(e_MISC, "not enough coefs in matsturm");
  return 0; /* LCOV_EXCL_LINE */
}

long
mfpartsturm(GEN B, long stfull)
{
  pari_sp av = avma;
  GEN R = mfveccoefs(B, stfull);
  return gc_long(av, matsturm(R));
}

/* vQ is the vecsmall of p_i^e_i and vatk is a vecsmall of +-1
   corresponding to the desired Atkin-Lehner eigenvalues for p_i^e_i */
static GEN
mfbasisstar_i(GEN mf, GEN vqatk)
{
  long i;
  GEN Z = NULL , B, BR, vQ = gel(vqatk, 1), vatk = gel(vqatk, 2);
  B = mfbasis(mf, 4);
  for (i = 1; i < lg(vQ); i++)
  {
    GEN ZQ = mfatkinker(mf, vQ[i], itos(gel(vatk, i)), 0, MEDDEFAULTPREC);
    Z = i == 1 ? ZQ : intersect(Z, ZQ);
  }
  if (Z)
  {
    long lz = lg(Z);
    BR = cgetg(lz, t_VEC);
    for (i = 1; i < lz; i++) gel(BR, i) = mflinear(B, gel(Z, i));
  }
  else BR = B;
  return BR;
}

static GEN
makevQ(long N)
{
  GEN fa = factoru(N), lipr = gel(fa, 1), liex = gel(fa, 2), vQ;
  long lfa = lg(lipr), i;
  vQ = cgetg(lfa, t_VECSMALL);
  for (i = 1; i < lfa; i++) vQ[i] = upowuu(lipr[i], liex[i]);
  return vQ;
}


GEN
matatkinlehner(long N, long Q)
{
  long g, u, v;
  if (N%Q) pari_err(e_MISC, "Q\nmid N in matatkinlehner");
  g = cbezout(Q, N/Q, &u, &v);
  if (g != 1) pari_err(e_MISC, "(Q,N/Q)!=1 in matatkinker");
  return mkvecsmall4(Q*u, 1, -N*v, Q);
}

GEN
mfatkineigen(GEN mf, GEN F, long Q)
{
  pari_sp av = avma;
  GEN Nk = mfparams(mf), M, J, t, tg, E, tmp;
  long N = itos(gel(Nk, 1)), k = itos(gel(Nk, 2)), prec = DEFAULTPREC;
  M = matatkinlehner(N, Q);
  t = gdiv(gen_I(), mppi(prec));
  J = gaddsg(M[4], gmulsg(M[3], t));
  tg = gdiv(gaddsg(M[2], gmulsg(M[1], t)), J);
  E = mfeval(mf, F, mkvec2(t, tg), prec);
  tmp = gmul(gpowgs(J, -k), gdiv(gel(E, 2), gel(E, 1)));
  tmp = ground(gmul(gpow(stoi(Q), sstoQ(k, 2), prec), tmp));
  return gc_upto(av, tmp);
}

GEN
mfatkineigens(GEN mf, GEN F)
{
  pari_sp av = avma;
  GEN Nk = mfparams(mf), fa = factoru(itos(gel(Nk, 1)));
  GEN lipr = gel(fa, 1), liex = gel(fa, 2), VQ, VAQ;
  long lfa = lg(lipr), i;
  VQ = cgetg(lfa, t_VECSMALL);
  VAQ = cgetg(lfa, t_VEC);
  for (i = 1; i < lfa; i++)
  {
    VQ[i] = upowuu(lipr[i], liex[i]);
    gel(VAQ, i) = mfatkineigen(mf, F, VQ[i]);
  }
  return gc_GEN(av, mkvec2(VQ, VAQ));
}

GEN
mfbasisstar(GEN mf, GEN F)
{
  pari_sp av = avma;
  GEN vqatk;
  long N;
  mf = checkMF(mf); N = itos(gel(mfparams(mf), 1));
  if (!F)
  {
    GEN vQ = makevQ(N);
    vqatk = mkvec2(vQ, const_vec(lg(vQ) - 1, gen_1));
  }
  else vqatk = mfatkineigens(mf, F);
  return gc_upto(av, mfbasisstar_i(mf, vqatk));
}

/************************************************************************/
/*                Quasi-periods: scripts of Kilian Boenisch             */
/************************************************************************/

/* form with maximal vanishing order */

GEN
formmaxord(long N)
{
  pari_sp ltop = avma;
  long ind = lg(mfcosets(utoi(N))) - 1, wstep = 12 / ugcd(ind, 12), wt;
  for (wt = wstep; ; wt += wstep)
  {
    GEN mf = mfinit(mkvec2s(N, wt), 4), scal;
    GEN lkern, tmp, form, etaq;
    long vanord = (wt * ind) / 12, dim = MF_get_dim(mf);
    if (!dim || mfsturm_mf(mf) < vanord) continue;
    tmp = shallowtrans(mfcoefs(mf, vanord, 1));
    lkern = gel(ker(shallowtrans(vecsplice(tmp, vanord + 1))), 1);
    scal = gmul(shallowtrans(gel(tmp, vanord + 1)), lkern);
    form = mflinear(mf, gdiv(lkern, scal));
    etaq = mfisetaquo(form, 0);
    if (gequal0(etaq)) pari_err(e_MISC, "not an eta quotient in formmaxord");
    return gc_upto(ltop, mffrometaquo(etaq, 0));
  }
}

static GEN
formmaxordstar_ii(long N, long vanord, long wt)
{
  GEN mf = mfinit(mkvec2s(N, wt), 4), scal;
  GEN lkern, tmp, B, K;
  long dim = MF_get_dim(mf);
  if (!dim || mfsturm_mf(mf) < vanord) return NULL;
  B = mfbasisstar(mf, NULL); if (lg(B) == 1) return NULL;
  tmp = shallowtrans(mfveccoefs(B, vanord));
  K = ker(shallowtrans(vecsplice(tmp, vanord + 1)));
  if (lg(K) == 1) return NULL;
  lkern = gel(K, 1);
  scal = gmul(shallowtrans(gel(tmp, vanord + 1)), lkern);
  if (gequal0(scal)) return NULL;
  return mflinear(B, gdiv(lkern, scal));
}

GEN
formmaxordstar_i(long N, long vanord)
{
  long wt;
  for (wt = 2; wt <= 12 ; wt += 2)
  {
    GEN R = formmaxordstar_ii(N, vanord, wt);
    if (R) return R;
  }
  return gen_0;
}

GEN
formmaxordstarmake(long N)
{
  pari_sp av = avma;
  long van, lim = lg(mfcosets(utoi(N))) - 1;
  for (van = N <= 10 ? 1 : 2; van <= lim; van++)
  {
    GEN F = formmaxordstar_i(N, van), E;
    if (!F||gequal0(F)) continue;
    E = mfisetaquo(F, 0);
    if (!gequal0(E))
    {
      GEN Ekeep = E;
      long vbn, wt = itos(gel(mfparams(F), 2));
      for (vbn = van + 1; vbn <= lim; vbn++)
      {
        GEN Fnew = formmaxordstar_ii(N, vbn, wt), Enew;
        if (!Fnew||gequal0(Fnew)) continue;
        Enew = mfisetaquo(Fnew, 0); if (!gequal0(Enew)) Ekeep = Enew;
      }
      return gc_upto(av, mffrometaquo(Ekeep, 0));
    }
  }
  pari_err(e_MISC, "cannot find vanord");
  return 0; /* LCOV_EXCL_LINE */
}

GEN
formmaxordstar(long N)
{
  pari_sp av = avma;
  const GEN VF=mkvecn(100,mkvec3(mkvecsmalln(1,1L),mkvecsmalln(1,24L),mkvecsmall3(1,12,1)),mkvec3(mkvecsmalln(2,1L,2L),mkvecsmalln(2,8L,8L),mkvecsmall3(2,8,1)),mkvec3(mkvecsmalln(2,1L,3L),mkvecsmalln(2,12L,12L),mkvecsmall3(3,12,2)),mkvec3(mkvecsmalln(3,1L,2L,4L),mkvecsmalln(3,8L,-8L,8L),mkvecsmall3(4,4,1)),mkvec3(mkvecsmalln(2,1L,5L),mkvecsmalln(2,4L,4L),mkvecsmall3(5,4,1)),mkvec3(mkvecsmalln(4,1L,2L,3L,6L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(6,4,1)),mkvec3(mkvecsmalln(2,1L,7L),mkvecsmalln(2,12L,12L),mkvecsmall3(7,12,4)),mkvec3(mkvecsmalln(4,1L,2L,4L,8L),mkvecsmalln(4,8L,-4L,-4L,8L),mkvecsmall3(8,4,2)),mkvec3(mkvecsmalln(3,1L,3L,9L),mkvecsmalln(3,6L,-4L,6L),mkvecsmall3(9,4,2)),mkvec3(mkvecsmalln(4,1L,2L,5L,10L),mkvecsmalln(4,4L,4L,4L,4L),mkvecsmall3(10,8,3)),mkvec3(mkvecsmalln(2,1L,11L),mkvecsmalln(2,4L,4L),mkvecsmall3(11,4,2)),mkvec3(mkvecsmalln(6,1L,2L,4L,3L,6L,12L),mkvecsmalln(6,4L,-4L,4L,4L,-4L,4L),mkvecsmall3(12,4,2)),mkvec3(mkvecsmalln(2,1L,13L),mkvecsmalln(2,12L,12L),mkvecsmall3(13,12,7)),mkvec3(mkvecsmalln(4,1L,2L,7L,14L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(14,4,2)),mkvec3(mkvecsmalln(4,1L,3L,5L,15L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(15,4,2)),mkvec3(mkvecsmalln(4,1L,2L,8L,16L),mkvecsmalln(4,8L,-4L,-4L,8L),mkvecsmall3(16,4,4)),mkvec3(mkvecsmalln(2,1L,17L),mkvecsmalln(2,4L,4L),mkvecsmall3(17,4,3)),mkvec3(mkvecsmalln(6,1L,2L,3L,6L,9L,18L),mkvecsmalln(6,3L,3L,-2L,-2L,3L,3L),mkvecsmall3(18,4,3)),mkvec3(mkvecsmalln(2,1L,19L),mkvecsmalln(2,12L,12L),mkvecsmall3(19,12,10)),mkvec3(mkvecsmalln(6,1L,2L,4L,5L,10L,20L),mkvecsmalln(6,4L,-4L,4L,4L,-4L,4L),mkvecsmall3(20,4,3)),mkvec3(mkvecsmalln(4,1L,3L,7L,21L),mkvecsmalln(4,6L,6L,6L,6L),mkvecsmall3(21,12,8)),mkvec3(mkvecsmalln(4,1L,2L,11L,22L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(22,4,3)),mkvec3(mkvecsmalln(2,1L,23L),mkvecsmalln(2,4L,4L),mkvecsmall3(23,4,4)),mkvec3(mkvecsmalln(8,1L,2L,3L,4L,6L,8L,12L,24L),mkvecsmalln(8,4L,-2L,4L,-2L,-2L,4L,-2L,4L),mkvecsmall3(24,4,4)),mkvec3(mkvecsmalln(3,1L,5L,25L),mkvecsmalln(3,5L,-2L,5L),mkvecsmall3(25,4,5)),mkvec3(mkvecsmalln(4,1L,2L,13L,26L),mkvecsmalln(4,4L,4L,4L,4L),mkvecsmall3(26,8,7)),mkvec3(mkvecsmalln(4,1L,3L,9L,27L),mkvecsmalln(4,6L,-2L,-2L,6L),mkvecsmall3(27,4,6)),mkvec3(mkvecsmalln(6,1L,2L,4L,7L,14L,28L),mkvecsmalln(6,4L,-4L,4L,4L,-4L,4L),mkvecsmall3(28,4,4)),mkvec3(mkvecsmalln(2,1L,29L),mkvecsmalln(2,4L,4L),mkvecsmall3(29,4,5)),mkvec3(mkvecsmalln(8,1L,2L,3L,5L,6L,10L,15L,30L),mkvecsmalln(8,1L,1L,1L,1L,1L,1L,1L,1L),mkvecsmall3(30,4,3)),mkvec3(mkvecsmalln(2,1L,31L),mkvecsmalln(2,12L,12L),mkvecsmall3(31,12,16)),mkvec3(mkvecsmalln(4,1L,2L,16L,32L),mkvecsmalln(4,8L,-4L,-4L,8L),mkvecsmall3(32,4,8)),mkvec3(mkvecsmalln(4,1L,3L,11L,33L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(33,4,4)),mkvec3(mkvecsmalln(4,1L,2L,17L,34L),mkvecsmalln(4,4L,4L,4L,4L),mkvecsmall3(34,8,9)),mkvec3(mkvecsmalln(4,1L,5L,7L,35L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(35,4,4)),mkvec3(mkvecsmalln(9,1L,2L,3L,4L,6L,9L,12L,18L,36L),mkvecsmalln(9,6L,-6L,-4L,6L,4L,6L,-4L,-6L,6L),mkvecsmall3(36,4,6)),mkvec3(mkvecsmalln(2,1L,37L),mkvecsmalln(2,12L,12L),mkvecsmall3(37,12,19)),mkvec3(mkvecsmalln(4,1L,2L,19L,38L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(38,4,5)),mkvec3(mkvecsmalln(4,1L,3L,13L,39L),mkvecsmalln(4,6L,6L,6L,6L),mkvecsmall3(39,12,14)),mkvec3(mkvecsmalln(8,1L,2L,4L,5L,8L,10L,20L,40L),mkvecsmalln(8,4L,-2L,-2L,4L,4L,-2L,-2L,4L),mkvecsmall3(40,4,6)),mkvec3(mkvecsmalln(2,1L,41L),mkvecsmalln(2,4L,4L),mkvecsmall3(41,4,7)),mkvec3(mkvecsmalln(8,1L,2L,3L,6L,7L,14L,21L,42L),mkvecsmalln(8,1L,1L,1L,1L,1L,1L,1L,1L),mkvecsmall3(42,4,4)),mkvec3(mkvecsmalln(2,1L,43L),mkvecsmalln(2,12L,12L),mkvecsmall3(43,12,22)),mkvec3(mkvecsmalln(6,1L,2L,4L,11L,22L,44L),mkvecsmalln(6,4L,-4L,4L,4L,-4L,4L),mkvecsmall3(44,4,6)),mkvec3(mkvecsmalln(6,1L,3L,5L,9L,15L,45L),mkvecsmalln(6,3L,-2L,3L,3L,-2L,3L),mkvecsmall3(45,4,6)),mkvec3(mkvecsmalln(4,1L,2L,23L,46L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(46,4,6)),mkvec3(mkvecsmalln(2,1L,47L),mkvecsmalln(2,4L,4L),mkvecsmall3(47,4,8)),mkvec3(mkvecsmalln(8,1L,2L,3L,6L,8L,16L,24L,48L),mkvecsmalln(8,4L,-2L,4L,-2L,-2L,4L,-2L,4L),mkvecsmall3(48,4,8)),mkvec3(mkvecsmalln(3,1L,7L,49L),mkvecsmalln(3,14L,-4L,14L),mkvecsmall3(49,12,28)),mkvec3(mkvecsmalln(6,1L,2L,5L,10L,25L,50L),mkvecsmalln(6,5L,5L,-2L,-2L,5L,5L),mkvecsmall3(50,8,15)),mkvec3(mkvecsmalln(4,1L,3L,17L,51L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(51,4,6)),mkvec3(mkvecsmalln(6,1L,2L,4L,13L,26L,52L),mkvecsmalln(6,4L,-4L,4L,4L,-4L,4L),mkvecsmall3(52,4,7)),mkvec3(mkvecsmalln(2,1L,53L),mkvecsmalln(2,4L,4L),mkvecsmall3(53,4,9)),mkvec3(mkvecsmalln(8,1L,2L,3L,6L,9L,18L,27L,54L),mkvecsmalln(8,3L,3L,-1L,-1L,-1L,-1L,3L,3L),mkvecsmall3(54,4,9)),mkvec3(mkvecsmalln(4,1L,5L,11L,55L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(55,4,6)),mkvec3(mkvecsmalln(8,1L,2L,4L,7L,8L,14L,28L,56L),mkvecsmalln(8,4L,-2L,-2L,4L,4L,-2L,-2L,4L),mkvecsmall3(56,4,8)),mkvec3(mkvecsmalln(4,1L,3L,19L,57L),mkvecsmalln(4,6L,6L,6L,6L),mkvecsmall3(57,12,20)),mkvec3(mkvecsmalln(4,1L,2L,29L,58L),mkvecsmalln(4,4L,4L,4L,4L),mkvecsmall3(58,8,15)),mkvec3(mkvecsmalln(2,1L,59L),mkvecsmalln(2,4L,4L),mkvecsmall3(59,4,10)),mkvec3(mkvecsmalln(12,1L,2L,3L,4L,5L,6L,10L,12L,15L,20L,30L,60L),mkvecsmalln(12,2L,-2L,2L,2L,2L,-2L,-2L,2L,2L,2L,-2L,2L),mkvecsmall3(60,4,6)),mkvec3(mkvecsmalln(2,1L,61L),mkvecsmalln(2,12L,12L),mkvecsmall3(61,12,31)),mkvec3(mkvecsmalln(4,1L,2L,31L,62L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(62,4,8)),mkvec3(mkvecsmalln(6,1L,3L,7L,9L,21L,63L),mkvecsmalln(6,3L,-2L,3L,3L,-2L,3L),mkvecsmall3(63,4,8)),mkvec3(mkvecsmalln(4,1L,2L,32L,64L),mkvecsmalln(4,8L,-4L,-4L,8L),mkvecsmall3(64,4,16)),mkvec3(mkvecsmalln(4,1L,5L,13L,65L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(65,4,7)),mkvec3(mkvecsmalln(8,1L,2L,3L,6L,11L,22L,33L,66L),mkvecsmalln(8,1L,1L,1L,1L,1L,1L,1L,1L),mkvecsmall3(66,4,6)),mkvec3(mkvecsmalln(2,1L,67L),mkvecsmalln(2,12L,12L),mkvecsmall3(67,12,34)),mkvec3(mkvecsmalln(6,1L,2L,4L,17L,34L,68L),mkvecsmalln(6,4L,-4L,4L,4L,-4L,4L),mkvecsmall3(68,4,9)),mkvec3(mkvecsmalln(4,1L,3L,23L,69L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(69,4,8)),mkvec3(mkvecsmalln(8,1L,2L,5L,7L,10L,14L,35L,70L),mkvecsmalln(8,1L,1L,1L,1L,1L,1L,1L,1L),mkvecsmall3(70,4,6)),mkvec3(mkvecsmalln(2,1L,71L),mkvecsmalln(2,4L,4L),mkvecsmall3(71,4,12)),mkvec3(mkvecsmalln(12,1L,2L,3L,4L,6L,8L,9L,12L,18L,24L,36L,72L),mkvecsmalln(12,6L,-3L,-4L,-3L,2L,6L,6L,2L,-3L,-4L,-3L,6L),mkvecsmall3(72,4,12)),mkvec3(mkvecsmalln(2,1L,73L),mkvecsmalln(2,12L,12L),mkvecsmall3(73,12,37)),mkvec3(mkvecsmalln(4,1L,2L,37L,74L),mkvecsmalln(4,4L,4L,4L,4L),mkvecsmall3(74,8,19)),mkvec3(mkvecsmalln(6,1L,3L,5L,15L,25L,75L),mkvecsmalln(6,5L,5L,-2L,-2L,5L,5L),mkvecsmall3(75,8,20)),mkvec3(mkvecsmalln(6,1L,2L,4L,19L,38L,76L),mkvecsmalln(6,4L,-4L,4L,4L,-4L,4L),mkvecsmall3(76,4,10)),mkvec3(mkvecsmalln(4,1L,7L,11L,77L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(77,4,8)),mkvec3(mkvecsmalln(8,1L,2L,3L,6L,13L,26L,39L,78L),mkvecsmalln(8,1L,1L,1L,1L,1L,1L,1L,1L),mkvecsmall3(78,4,7)),mkvec3(mkvecsmalln(2,1L,79L),mkvecsmalln(2,12L,12L),mkvecsmall3(79,12,40)),mkvec3(mkvecsmalln(8,1L,2L,5L,8L,10L,16L,40L,80L),mkvecsmalln(8,4L,-2L,4L,-2L,-2L,4L,-2L,4L),mkvecsmall3(80,4,12)),mkvec3(mkvecsmalln(4,1L,3L,27L,81L),mkvecsmalln(4,6L,-2L,-2L,6L),mkvecsmall3(81,4,18)),mkvec3(mkvecsmalln(4,1L,2L,41L,82L),mkvecsmalln(4,4L,4L,4L,4L),mkvecsmall3(82,8,21)),mkvec3(mkvecsmalln(2,1L,83L),mkvecsmalln(2,4L,4L),mkvecsmall3(83,4,14)),mkvec3(mkvecsmalln(12,1L,2L,3L,4L,6L,7L,12L,14L,21L,28L,42L,84L),mkvecsmalln(12,2L,-2L,2L,2L,-2L,2L,2L,-2L,2L,2L,-2L,2L),mkvecsmall3(84,4,8)),mkvec3(mkvecsmalln(4,1L,5L,17L,85L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(85,4,9)),mkvec3(mkvecsmalln(4,1L,2L,43L,86L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(86,4,11)),mkvec3(mkvecsmalln(4,1L,3L,29L,87L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(87,4,10)),mkvec3(mkvecsmalln(8,1L,2L,4L,8L,11L,22L,44L,88L),mkvecsmalln(8,4L,-2L,-2L,4L,4L,-2L,-2L,4L),mkvecsmall3(88,4,12)),mkvec3(mkvecsmalln(2,1L,89L),mkvecsmalln(2,4L,4L),mkvecsmall3(89,4,15)),mkvec3(mkvecsmalln(12,1L,2L,3L,5L,6L,9L,10L,15L,18L,30L,45L,90L),mkvecsmalln(12,3L,3L,-2L,3L,-2L,3L,3L,-2L,3L,-2L,3L,3L),mkvecsmall3(90,8,18)),mkvec3(mkvecsmalln(4,1L,7L,13L,91L),mkvecsmalln(4,6L,6L,6L,6L),mkvecsmall3(91,12,28)),mkvec3(mkvecsmalln(6,1L,2L,4L,23L,46L,92L),mkvecsmalln(6,4L,-4L,4L,4L,-4L,4L),mkvecsmall3(92,4,12)),mkvec3(mkvecsmalln(4,1L,3L,31L,93L),mkvecsmalln(4,6L,6L,6L,6L),mkvecsmall3(93,12,32)),mkvec3(mkvecsmalln(4,1L,2L,47L,94L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(94,4,12)),mkvec3(mkvecsmalln(4,1L,5L,19L,95L),mkvecsmalln(4,2L,2L,2L,2L),mkvecsmall3(95,4,10)),mkvec3(mkvecsmalln(8,1L,2L,3L,6L,16L,32L,48L,96L),mkvecsmalln(8,4L,-2L,4L,-2L,-2L,4L,-2L,4L),mkvecsmall3(96,4,16)),mkvec3(mkvecsmalln(2,1L,97L),mkvecsmalln(2,12L,12L),mkvecsmall3(97,12,49)),mkvec3(mkvecsmalln(6,1L,2L,7L,14L,49L,98L),mkvecsmalln(6,7L,7L,-2L,-2L,7L,7L),mkvecsmall3(98,12,42)),mkvec3(mkvecsmalln(6,1L,3L,9L,11L,33L,99L),mkvecsmalln(6,3L,-2L,3L,3L,-2L,3L),mkvecsmall3(99,4,12)),mkvec3(mkvecsmalln(9,1L,2L,4L,5L,10L,20L,25L,50L,100L),mkvecsmalln(9,5L,-5L,5L,-2L,2L,-2L,5L,-5L,5L),mkvecsmall3(100,4,15)));
  GEN vf, F, M = cgetg(3, t_MAT);
  long i;
  if (N > 100) return formmaxordstarmake(N);
  vf = gel(VF, N);
  for (i = 1; i <= 2; i++)
  {
    GEN C = vecsmall_to_vec(gel(vf, i));
    settyp(C, t_COL); gel(M, i) = C;
  }
  F = mffrometaquo(M, 0);
  if (!F) pari_err(e_MISC, "bug formmaxordstar");
  return gc_upto(av, F);
}

/* Standard row reduction (translated from Wikipedia pseudo code).
   Returns row reduced matrix and list of pivot columns.         */

GEN
matechelon(GEN M)
{
  pari_sp ltop = avma;
  GEN pivotcols = cgetg(1, t_VEC);
  long cols = lg(M) - 1, rows, row, pivotcol;
  if (!cols) return gcopy(mkvec2(M, pivotcols));
  rows = lg(gel(M, 1)) - 1;
  if (!rows) return gcopy(mkvec2(M, pivotcols));
  M = gcopy(M); pivotcol = 1;
  for (row = 1; row <= rows; row++)
  {
    GEN scal;
    long i, col;
    if (pivotcol > cols)
      return gc_GEN(ltop, mkvec2(M, pivotcols));
    i = row;
    while (gequal0(gcoeff(M, i, pivotcol)))
    {
      i++;
      if (i > rows)
      {
        i = row; pivotcol++;
        if (pivotcol > cols) return gc_GEN(ltop, mkvec2(M, pivotcols));
      }
    }
    for (col = 1; col <= cols; col++)
    {
      GEN tmp = gcoeff(M, i, col);
      gcoeff(M, i, col) = gcoeff(M, row, col);
      gcoeff(M, row, col) = tmp;
    }
    scal = gcoeff(M, row, pivotcol);
    if (!gequal0(scal))
    {
      pivotcols = gconcat(pivotcols, utoi(pivotcol));
      for (col = 1; col <= cols; col++)
        gcoeff(M, row, col) = gdiv(gcoeff(M, row, col), scal);
    }
    for (i = 1; i <= rows; i++)
    {
      if (i != row)
      {
        scal = gcoeff(M, i, pivotcol);
        for (col = 1; col <= cols; col++)
          gcoeff(M, i, col) = gsub(gcoeff(M, i, col), gmul(scal, gcoeff(M, row, col)));
      }
    }
    pivotcol++;
  }
  return gc_GEN(ltop, mkvec2(M, pivotcols));
}

/* extract single line from matrix as a matrix
   assuming nonempty */

static GEN
linex(GEN M, long i)
{
  GEN V;
  long lins = lg(M), j;
  V = cgetg(lins, t_MAT);
  for (j = 1; j < lins; j++)
  {
    GEN col = cgetg(2, t_COL);
    gel(col, 1) = gcoeff(M, i, j);
    gel(V, j) = col;
  }
  return V;
}

/* Returns triple [h, n, forms_numerator] so that forms_numerator[i] / h^n
gives representatives of a basis of modular forms with vanishing residues
modulo derivatives. */

GEN
forms_without_residues(long N, long k)
{
  pari_sp ltop = avma;
  GEN h;
  long dim = itou(mfdim(mkvec2s(N, k), 1)), expected_dim = dim << 1;
  long wth, vanordh, n;
  if (!dim) return gen_0;
  expected_dim = dim << 1;
  h = formmaxord(N);
  wth = itou(gel(mfparams(h), 2));
  vanordh = (wth * (lg(mfcosets(utoi(N))) - 1)) / 12;
  for (n = 1; ; n++)
  {
    GEN space1, space2, den_sers, space1_sers, space2_sers, M1, M2;
    GEN ker1, ker2, coefs1, coefs1_ech, coefs2, pivcols;
    GEN coefsnum, lcombs, formsnum;
    long sturm_bd, lM1, lM2, i, j, lcols, ct, requiredord, lker2, llc;
    if (gequal0(mfdim(mkvec2s(N, k + n*wth), 1))) continue;
    space1 = mfinit(mkvec2s(N, k + n*wth), 1);
    space2 = mfinit(mkvec2s(N, 2 - k + n*wth), 4);
    sturm_bd = mfsturm(space1);
    requiredord = maxss(sturm_bd, n*vanordh);
    den_sers = gpowgs(gtoser(mfcoefs(h, requiredord + vanordh, 1), 0, 0), n);
    M1 = mfcoefs(space1, requiredord, 1); lM1 = lg(M1);
    space1_sers = cgetg(lM1, t_VEC);
    for (j = 1; j < lM1; j++)
      gel(space1_sers, j) = gdiv(gtoser(gel(M1, j), 0, 0), den_sers);
    M2 = mfcoefs(space2, requiredord, 1); lM2 = lg(M2);
    space2_sers = cgetg(lM2, t_VEC);
    for (j = 1; j < lM2; j++)
      gel(space2_sers, j) = gdiv(gtoser(gel(M2, j), 0, 0), den_sers);
    coefs1 = cgetg(requiredord + 2, t_COL);
    for (i = 0; i <= requiredord; i++)
    {
      GEN lin = cgetg(lM1, t_VEC);
      long d = i - n*vanordh;
      for (j = 1; j < lM1; j++)
        gel(lin, j) = polcoef(gel(space1_sers, j), d, 0);
      gel(coefs1, i + 1) = lin;
    }
    coefs1 = matconcat(coefs1);
    coefs2 = cgetg(requiredord + 2, t_COL);
    for (i = 0; i <= requiredord; i++)
    {
      long d = i - n*vanordh;
      GEN lin = cgetg(lM2, t_VEC), po = powiu(stoi(d), k - 1);
      for (j = 1; j < lM2; j++)
        gel(lin, j) = gmul(po, polcoef(gel(space2_sers, j), d, 0));
      gel(coefs2, i + 1) = lin;
    }
    coefs2 = matconcat(coefs2);
    if (k == 2) coefs2 = image(coefs2);
    ker1 = ker(linex(coefs1, n*vanordh + 1));
    ker2 = lg(coefs2) == 1 ? matid(0) : ker(linex(coefs2, 1));
    if (lg(ker1) - lg(ker2) < expected_dim) continue;
    coefs1 = gmul(coefs1, ker1);
    coefs2 = gmul(coefs2, ker2);
    coefs1_ech = gtomat(gtovecrev(shallowtrans(gel(matechelon(shallowtrans(coefs1)), 1))));
    pivcols = gel(matechelon(matconcat(mkvec2(coefs2, coefs1_ech))), 2);
    lcols = lg(pivcols); lker2 = lg(ker2); ct = 0;
    for (j = 1; j < lcols; j++) if (gcmpgs(gel(pivcols, j), lker2) >= 0) ct++;
    coefsnum = cgetg(ct + 1, t_MAT); ct = 0;
    for (j = 1; j < lcols; j++)
    {
      long pivcol = itou(gel(pivcols, j));
      if (pivcol >= lker2)
      { ct++; gel(coefsnum, ct) = gel(coefs1_ech, pivcol + 1 - lker2); }
    }
    lcombs = gmul(ker1, inverseimage(coefs1, coefsnum));
    llc = lg(lcombs);
    formsnum = cgetg(llc, t_VEC);
    for (i = 1; i < llc; i++)
      gel(formsnum, i) = mflinear(space1, gel(lcombs, i));
    return gc_GEN(ltop, mkvec3(h, utoi(n), formsnum));
  }
}

GEN
forms_without_residuesstar(GEN F)
{
  pari_sp ltop = avma;
  GEN h, Nk = mfparams(F), B0, mf0, vqatk;
  long N = itou(gel(Nk, 1)), k = itou(gel(Nk, 2));
  /*  long dim = itou(mfdim(mkvec2s(N, k), 1)), expected_dim = dim << 1; */
  long wth, vanordh, n, dim, expected_dim;
  mf0 = mfinit(mkvec2s(N, k), 1);
  B0 = mfbasisstar(mf0, F);
  dim = lg(B0) - 1; if (!dim) return gen_0;
  expected_dim = dim << 1;
  h = formmaxordstar(N);
  wth = itou(gel(mfparams(h), 2));
  vanordh = itos(mfcuspval(mfinit(h,4), h, mkoo(), MEDDEFAULTPREC));
  vqatk = mfatkineigens(mf0, F);
  for (n = 1; ; n++)
  {
    GEN space1, space2, den_sers, space1_sers, space2_sers, M1, M2;
    GEN ker1, ker2, coefs1, coefs1_ech, coefs2, pivcols;
    GEN coefsnum, lcombs, formsnum, mftmp;
    long sturm_bd, lM1, lM2, i, j, lcols, ct, requiredord, lker2, llc;
    if (gequal0(mfdim(mkvec2s(N, k + n*wth), 1))) continue;
    mftmp = mfinit(mkvec2s(N, k + n*wth), 1);
    space1 = mfbasisstar_i(mftmp, vqatk);
    space2 = mfbasisstar_i(mfinit(mkvec2s(N, 2 - k + n*wth), 4), vqatk);
    sturm_bd = mfpartsturm(space1, mfsturm(mftmp));
    requiredord = maxss(sturm_bd, n*vanordh);
    den_sers = gpowgs(gtoser(mfcoefs(h, requiredord + vanordh, 1), 0, 0), n);
    M1 = mfveccoefs(space1, requiredord); lM1 = lg(M1);
    space1_sers = cgetg(lM1, t_VEC);
    for (j = 1; j < lM1; j++)
      gel(space1_sers, j) = gdiv(gtoser(gel(M1, j), 0, 0), den_sers);
    M2 = mfveccoefs(space2, requiredord); lM2 = lg(M2);
    space2_sers = cgetg(lM2, t_VEC);
    for (j = 1; j < lM2; j++)
      gel(space2_sers, j) = gdiv(gtoser(gel(M2, j), 0, 0), den_sers);
    coefs1 = cgetg(requiredord + 2, t_COL);
    for (i = 0; i <= requiredord; i++)
    {
      GEN lin = cgetg(lM1, t_VEC);
      long d = i - n*vanordh;
      for (j = 1; j < lM1; j++)
        gel(lin, j) = polcoef(gel(space1_sers, j), d, 0);
      gel(coefs1, i + 1) = lin;
    }
    coefs1 = matconcat(coefs1);
    coefs2 = cgetg(requiredord + 2, t_COL);
    for (i = 0; i <= requiredord; i++)
    {
      long d = i - n*vanordh;
      GEN lin = cgetg(lM2, t_VEC), po = powiu(stoi(d), k - 1);
      for (j = 1; j < lM2; j++)
        gel(lin, j) = gmul(po, polcoef(gel(space2_sers, j), d, 0));
      gel(coefs2, i + 1) = lin;
    }
    coefs2 = matconcat(coefs2);
    if (k == 2) coefs2 = image(coefs2);
    ker1 = ker(linex(coefs1, n*vanordh + 1));
    ker2 = lg(coefs2) == 1 ? matid(0) : ker(linex(coefs2, 1));
    if (lg(ker1) - lg(ker2) < expected_dim) continue;
    coefs1 = gmul(coefs1, ker1);
    coefs2 = gmul(coefs2, ker2);
    coefs1_ech = gtomat(gtovecrev(shallowtrans(gel(matechelon(shallowtrans(coefs1)), 1))));
    pivcols = gel(matechelon(matconcat(mkvec2(coefs2, coefs1_ech))), 2);
    lcols = lg(pivcols); lker2 = lg(ker2); ct = 0;
    for (j = 1; j < lcols; j++) if (gcmpgs(gel(pivcols, j), lker2) >= 0) ct++;
    coefsnum = cgetg(ct + 1, t_MAT); ct = 0;
    for (j = 1; j < lcols; j++)
    {
      long pivcol = itou(gel(pivcols, j));
      if (pivcol >= lker2)
      { ct++; gel(coefsnum, ct) = gel(coefs1_ech, pivcol + 1 - lker2); }
    }
    lcombs = gmul(ker1, inverseimage(coefs1, coefsnum));
    llc = lg(lcombs);
    formsnum = cgetg(llc, t_VEC);
    for (i = 1; i < llc; i++)
      gel(formsnum, i) = mflinear(space1, gel(lcombs, i));
    return gc_GEN(ltop, mkvec3(h, utoi(n), formsnum));
  }
}

static GEN
matfromser(GEN series, long nbrows, long shift)
{
  GEN M;
  long lser = lg(series), i, j;
  M = cgetg(lser, t_MAT);
  for (j = 1; j < lser; j++)
  {
    GEN Mcol = cgetg(nbrows + 1, t_COL);
    for (i = 1; i <= nbrows; i++)
      gel(Mcol, i) = polcoef(gel(series, j), i - shift, 0);
    gel(M, j) = Mcol;
  }
  return M;
}

/* Returns matrix giving action of hecke operator T_m on
   basis = [h, n, forms_numerator] obtained from forms_without_residues.
   It is assumed that m is coprime to the level. */

GEN
hecke_matrix(GEN basis, long m)
{
  pari_sp ltop = avma;
  GEN h = gel(basis, 1), formsnum = gel(basis, 3), params = mfparams(h);
  GEN hser, hser2, series, hecke_series, bnd_series, bas2mk;
  GEN B, M1, M2, res, vpro;
  long n = itou(gel(basis, 2)), N = itou(gel(params, 1)), wt;
  long wth = itou(gel(params, 2)), l, sturm;
  long lforms = lg(formsnum), i, j, nbco0, nbco1, nbco2, lbas2mk;
  if (lforms == 1) return matid(0);
  if (cgcd(N, m) != 1)
    pari_err(e_MISC, "m not coprime to the level in hecke_matrix");
  l = itos(mfcuspval(mfinit(h, 4), h, mkoo(), LOWDEFAULTPREC));
  wt = itou(gel(mfparams(gel(formsnum, 1)), 2)) - n*wth;
  sturm = mfsturm(mfinit(mkvec2s(N, wt + n*m*wth), 4));
  series = cgetg(lforms, t_VEC);
  hecke_series = cgetg(lforms, t_VEC);
  nbco0 = sturm - l*n*m;
  nbco1 = m*nbco0 + l*n;
  nbco2 = nbco1 + l*n - 1 + l;
  hser = gpowgs(gtoser(mfcoefs(h, nbco2, 1), 0, 0), n);
  for (j = 1; j < lforms; j++)
  {
    GEN tmp = gdiv(gtoser(mfcoefs(gel(formsnum, j), nbco1, 1), 0, 0), hser);
    GEN S = zeroser(0, nbco0 + 1), X = pol_x(0);
    gel(series, j) = tmp;
    for(i = -l*n*m; i <= nbco0; i++)
    {
      GEN D = divisorsu(cgcd(i, m)), C = gen_0;
      long k;
      for (k = 1; k < lg(D); k++)
      {
        long d = D[k];
        C = gadd(C, gmul(powiu(utoi(d), wt - 1), polcoef(tmp, i*m/(d*d), 0)));
      }
      S = gadd(S, gmul(C, gpowgs(X, i)));
    }
    gel(hecke_series, j) = S;
  }
  bas2mk = mfbasis(mkvec2s(N, 2 - wt + n*m*wth), 4);
  lbas2mk = lg(bas2mk);
  hser2 = gpowgs(gtoser(mfcoefs(h, sturm + l + l*n*m, 1), 0, 0), n*m);
  bnd_series = cgetg(lbas2mk, t_VEC);
  for (j = 1; j < lbas2mk; j++)
    gel(bnd_series, j) = gdiv(gtoser(mfcoefs(gel(bas2mk, j), sturm, 1), 0, 0), hser2);
  for (i = 1; i <= wt - 1; i++)
    bnd_series = gmul(pol_x(0), deriv(bnd_series, 0));
  B = matfromser(hecke_series, sturm + 1, l*n*m + 1);
  M1 = matfromser(series, sturm + 1, l*n*m + 1);
  M2 = matfromser(bnd_series, sturm + 1, l*n*m + 1);
  res = gauss(matconcat(mkvec2(M1, M2)), B);
  vpro = cgetg(lforms, t_VECSMALL); for(i = 1; i < lforms; i++) vpro[i] = i;
  return gc_GEN(ltop, extract0(res, vpro, vpro));
}

static GEN jdenact(GEN g, GEN t)
{ return gadd(gmul(gcoeff(g, 2, 1), t), gcoeff(g, 2, 2)); }

static GEN jnumact(GEN g, GEN t)
{ return gadd(gmul(gcoeff(g, 1, 1), t), gcoeff(g, 1, 2)); }

static GEN sl2act(GEN g, GEN t)
{ return gdiv(jnumact(g, t), jdenact(g, t)); }

static
GEN polbnd(GEN P, GEN g, long d, long vt)
{
  GEN t = pol_x(vt);
  return gsub(gmul(gpowgs(jdenact(g, t), d), gsubst(P, vt, sl2act(g, t))), P);
}

static void
checksl2(GEN g)
{
  long i, j;
  if (typ(g) != t_MAT || lg(g) != 3 || lg(gel(g, 1)) != 3)
    pari_err(e_MISC, "incorrect SL2 matrix");
  for (i = 1; i <= 2; i++)
    for (j = 1; j <= 2; j++)
      if (typ(gcoeff(g, i, j)) != t_INT)
        pari_err(e_MISC, "not in SL2(Z)");
  if (!gequal1(ZM_det(g))) pari_err(e_MISC, "not in SL2(Z)");
  return;
}

GEN
period_pol(GEN fserints, GEN g, long prec)
{
  pari_sp ltop = avma;
  GEN tau0, tau1, scal, intmat, cg, tmp;
  GEN tmp1, tmp2, main_term, bnd_term, pi2i = PiI2(prec);
  long wt, i, j, vz = fetch_user_var("z"), vt = fetch_user_var("tau");
  GEN Z = pol_x(vz), T = pol_x(vt);
  checksl2(g); cg = gcoeff(g, 2, 1);
  if (gequal0(cg)) return gen_0;
  wt = lg(fserints);
  tau0 = gdiv(mkcomplex(gmulsg(signe(cg), gcoeff(g, 1, 1)), gen_1), absi(cg));
  tau1 = sl2act(ginv(g), tau0);
  tmp = cgetg(wt, t_COL);
  for (i = 1; i < wt; i++)
    gel(tmp, i) = gdiv(gtrunc(gel(fserints, i)), gpowgs(pi2i, i));
  fserints = tmp;
  scal = gdiv(gpowgs(pi2i, wt - 1), mpfact(wt - 2));
  intmat = cgetg(wt, t_MAT);
  for (j = 1; j < wt; j++)
  {
    GEN intcol = cgetg(wt + 1, t_COL);
    for (i = 1; i <= wt; i++)
      gel(intcol, i) = derivn(gpowgs(Z, i - 1), j - 1, -1);
    gel (intmat, j) = odd(j) ? intcol : gneg(intcol);
  }
  main_term = gpowgs(gsub(T, Z), wt - 2);
  tmp = cgetg(wt + 1, t_VEC);
  for (i = 0; i < wt; i++)
    gel(tmp, i + 1) = polcoef(main_term, i, vz);
  tmp1 = gmul(gmul(tmp, gsubst(intmat, vz, tau0)), gsubst(fserints, 0, gexp(gmul(pi2i, tau0), prec)));
  tmp2 = gmul(gmul(tmp, gsubst(intmat, vz, tau1)), gsubst(fserints, 0, gexp(gmul(pi2i, tau1), prec)));
  main_term = gsub(tmp1, tmp2);
  bnd_term = gdivgs(bernpol_eval(wt - 1, gsub(T, Z)), wt - 1);
  bnd_term = gsub(bnd_term, gsubst(bnd_term, vz, gen_0));
  bnd_term = polbnd(bnd_term, g, wt - 2, vt);
  for (i = 0; i < wt; i++)
    gel(tmp, i + 1) = polcoef(bnd_term, i, vz);
  tmp1 = gmul(gmul(tmp, gsubst(intmat, vz, gsubgs(tau0, 1))), gsubst(fserints, 0, gexp(gmul(pi2i, gsubgs(tau0, 1)), prec)));
  tmp2 = gmul(gmul(tmp, gsubst(intmat, vz, tau0)), gsubst(fserints, 0, gexp(gmul(pi2i, tau0), prec)));
  bnd_term = gsub(tmp1, tmp2);
  return gc_upto(ltop, gmul(scal, gadd(main_term, bnd_term)));
}

static GEN
proj31(GEN P, GEN cdktp)
{
  long c = cdktp[1], d = cdktp[2], k = cdktp[3], vt = cdktp[4];
  return gsub(gmulsg(3*d*d, polcoef(P, 3, vt)), gmulsg(((k-3)*(k-4)*c*c)/2, polcoef(P, 1, vt)));
}

static GEN
proj42(GEN P, GEN cdktp)
{
  long c = cdktp[1], d = cdktp[2], k = cdktp[3], vt = cdktp[4];
  return gsub(gmulsg(6*d*d, polcoef(P, 4, vt)), gmulsg(((k-4)*(k-5)*c*c)/2, polcoef(P, 2, vt)));
}

static GEN
pererr(void)
{
  pari_err(e_MISC, "choose another matrix if you want the periods");
  return NULL; /*LCOV_EXCL_LINE*/
}

GEN
findper(GEN fper, long re, GEN cdktp, long* ptnum)
{
  GEN per;
  long k = cdktp[3], vt = cdktp[4], p2 = cdktp[5] >> 1, wt;
  for (wt = minss(2, k - 2); wt >= 0; wt--)
  {
    GEN tmp = polcoef(fper, wt, vt);
    per = re ? greal(tmp) : gmul(gen_I(), gimag(tmp));
    if (gexpo(per) > -p2) { *ptnum = wt; return per; }
  }
  return NULL;
}

/* Returns [[Re(fper)/wp, I*Im(fper)/wm, wp, wm],[Re(Fpernew)/ep, I*Im(Fpernew)/wm, ep, em], r] */
GEN
treatperpols(GEN fper, GEN Fper, GEN cdktp)
{
  long k = cdktp[3], vt = cdktp[4], prec = cdktp[5];
  long nump, numm, nvmp, nvmm;
  GEN tmp, wp, wm, ep, em, r, rp, rm, bnd = greal(Fper), pro;
  if (k <= 0) pari_err_DOMAIN("treatperpols", "k", "<=", gen_0, stoi(k));
  if (odd(k)) pari_err_IMPL("k odd in mfperiod");
  wp = findper(fper, 1, cdktp, &nump); if (!wp) return NULL;
  wm = findper(fper, 0, cdktp, &numm); if (!wm) return NULL;
  if (k == 2)
  {
    tmp = polcoef(Fper, 0, vt);
    ep = greal(tmp); em = gmul(gen_I(), gimag(tmp));
    if (minss(gexpo(ep), gexpo(em)) < -prec/2) return NULL;
    r = gdiv(gsub(gmul(wp, em), gmul(ep, wm)), PiI2(prec));
    tmp = pol_1(vt);
    return mkvec3(mkvec4(tmp, tmp, wp, wm), mkvec4(tmp, tmp, ep, wm), r);
  }
  rp = gdiv(greal(fper), wp); rm = gmul(gen_I(), gdiv(gimag(fper), wm));
  ep = findper(Fper, 1, cdktp, &nvmp); if (!ep) return NULL;
  em = findper(Fper, 0, cdktp, &nvmm); if (!em) return NULL;
  if (nvmm != numm)
  { em = gdiv(em, polcoef(rm, nvmm, vt)); bnd = gsub(bnd, gmul(em, rm)); }
  if (k == 4)
  { if (nvmp != nump) ep = gdiv(ep, polcoef(rp, nvmp, vt)); }
  else
  {
    ep = proj31(greal(Fper), cdktp); pro = proj31(rp, cdktp);
    if (minss(gexpo(ep), gexpo(pro)) < -prec/2)
    {
      ep = proj42(greal(Fper), cdktp); pro = proj42(rp, cdktp);
      if (minss(gexpo(ep), gexpo(pro)) < -prec/2) return NULL;
    }
    ep = gdiv(ep, pro);
  }
  bnd = gsub(bnd, gmul(ep, rp)); Fper = gsub(Fper, bnd);
  r = gdiv(gsub(gmul(wp, em), gmul(ep, wm)), gpowgs(PiI2(prec), k - 1));
  return mkvec3(mkvec4(rp, rm, wp, wm), mkvec4(gdiv(greal(Fper), ep), gmul(gen_I(), gdiv(gimag(Fper), em)), ep, em), r);
}

static long
getord(GEN h, GEN cdktp)
{
  GEN M = mfisetaquo(h, 0), lipr, liex;
  double S = 0., lac, tmp;
  long lfa, i, c = cdktp[1], prec = cdktp[5];
  if (gequal0(M))
    pari_err(e_MISC, "h is not an eta quotient");
  lipr = gel(M, 1); liex = gel(M, 2); lfa = lg(lipr);
  for (i = 1; i < lfa; i++)
  {
    double ei = 1.*itos(gel(liex, i));
    if (ei > 0) S += ei/itos(gel(lipr, i));
  }
  lac = sqrt(S/6.)*c/2;
  tmp = lac + sqrt(lac*lac + prec*labs(c)/9);
  return ceil(tmp*tmp);
}

static GEN
filter(GEN hnnum, GEN pap)
{
  GEN nums = gel(hnnum, 3), Tp, K;
  if (!pap)
  {
    if (lg(nums) != 3) pari_err(e_MISC,"ap does not determine F uniquely");
    return nums;
  }
  Tp = hecke_matrix(hnnum, itos(gel(pap, 1)));
  K = ker(gsub(Tp, gel(pap, 2)));
  if (lg(K) != 3) pari_err(e_MISC,"ap does not determine F uniquely");
  return mkvec2(mflinear(nums, gel(K, 1)), mflinear(nums, gel(K, 2)));
}

static GEN
mybestappr(GEN z, long prec)
{ return bestappr(z, shifti(gen_1, prec/3)); }

GEN
rationalizeper(GEN f1F1r, long prec)
{
  pari_sp av = avma;
  GEN f1 = gel(f1F1r, 1), F1 = gel(f1F1r, 2), r = gel(f1F1r, 3);
  GEN f1p = mybestappr(gel(f1, 1), prec), f1m = mybestappr(gel(f1, 2), prec);
  GEN wp = gel(f1, 3), wm = gel(f1, 4);
  GEN F1p = mybestappr(gel(F1, 1), prec), F1m = mybestappr(gel(F1, 2), prec);
  GEN ep = gel(F1, 3), em = gel(F1, 4);
  GEN ctp = content(f1p), ctm = content(f1m);
  if (gsigne(real_i(wp)) < 0) ctp = gneg(ctp);
  if (gsigne(imag_i(wm)) < 0) ctm = gneg(ctm);
  f1p = gdiv(f1p, ctp); wp = gmul(wp, ctp);
  F1p = gdiv(F1p, ctp); ep = gmul(ep, ctp);
  f1m = gdiv(f1m, ctm); wm = gmul(wm, ctm);
  F1m = gdiv(F1m, ctm); em = gmul(em, ctm);
  r = gmul(r, gmul(ctp, ctm));
  return gc_GEN(av, mkvec3(mkvec4(f1p, f1m, wp, wm), mkvec4(F1p, F1m, ep, em), r));
}

GEN
gammarandom(long N, long k)
{
  pari_sp av = avma;
  long a, b, c, d;
  if (!k) k = itos(genrand(stoi(10))) + 1;
  c = k*N; a = 0; while(cgcd(a, c) != 1) a = itos(genrand(stoi(c)));
  (void)cbezout(a, c, &d, &b);
  return gc_GEN(av, mkvecsmall4(a, -b, c, d));
}

GEN
mfperiod(GEN Nk, GEN pap, GEN M, long flrat, long prec)
{
  pari_sp av = avma;
  long N = itos(gel(Nk, 1)), k = itos(gel(Nk, 2));
  GEN hnnum = forms_without_residues(N,k), fF = filter(hnnum, pap);
  GEN f, F, fser, Fser, fserint, Fserint, fper, Fper, hsern;
  GEN cdktp, X = pol_x(0), h = gel(hnnum, 1), f1F1r;
  long n = itos(gel(hnnum, 2)), i, vt = fetch_user_var("tau"), c, d, ord;
  f = gel(fF, 1); F = gel(fF, 2);
  if(!M) M = mkmat22s(1, 0, N, 1);
  c = itos(gcoeff(M, 2, 1)); d = itos(gcoeff(M, 2, 2));
  cdktp = mkvecsmall5(c, d, k, vt, prec);
  /*  ord = maxss((prec*labs(c) + 8)/9, 1000); */
  ord = getord(h, cdktp);
  hsern = gpowgs(gtoser(mfcoefs(h, ord, 1), 0, 0), n);
  fser = gdiv(gtoser(mfcoefs(f, ord, 1), 0, 0), hsern);
  Fser = gdiv(gtoser(mfcoefs(F, ord, 1), 0, 0), hsern);
  fserint = cgetg(k, t_VEC);
  Fserint = cgetg(k, t_VEC);
  gel(fserint, 1) = integ(gdiv(fser, X), 0);
  gel(Fserint, 1) = integ(gdiv(Fser, X), 0);
  for(i = 2; i < k; i++)
  {
    gel(fserint, i) = integ(gdiv(gel(fserint, i - 1), X), 0);
    gel(Fserint, i) = integ(gdiv(gel(Fserint, i - 1), X), 0);
  }
  fper = period_pol(fserint, M, prec);
  Fper = period_pol(Fserint, M, prec);
  f1F1r = treatperpols(fper, Fper, cdktp);
  if (!f1F1r) return pererr();
  if (flrat) f1F1r = rationalizeper(f1F1r, prec);
  return gc_GEN(av, gconcat(f1F1r, mkvec3(h, stoi(n), F)));
}

GEN
mfperiodstar(GEN F0, GEN pap, GEN M, long flrat, long prec)
{
  pari_sp av = avma;
  GEN Nk = mfparams(F0);
  long N = itos(gel(Nk, 1)), k = itos(gel(Nk, 2));
  GEN hnnum = forms_without_residuesstar(F0), fF = filter(hnnum, pap);
  GEN f, F, fser, Fser, fserint, Fserint, fper, Fper, hsern;
  GEN cdktp, X = pol_x(0), h = gel(hnnum, 1), f1F1r;
  long n = itos(gel(hnnum, 2)), i, vt = fetch_user_var("tau"), c, d, ord;
  f = gel(fF, 1); F = gel(fF, 2);
  if(!M) M = mkmat22s(1, 0, N, 1);
  c = itos(gcoeff(M, 2, 1)); d = itos(gcoeff(M, 2, 2));
  cdktp = mkvecsmall5(c, d, k, vt, prec);
  /*  ord = maxss((prec*labs(c) + 8)/9, 1000); */
  ord = getord(h, cdktp);
  hsern = gpowgs(gtoser(mfcoefs(h, ord, 1), 0, 0), n);
  fser = gdiv(gtoser(mfcoefs(f, ord, 1), 0, 0), hsern);
  Fser = gdiv(gtoser(mfcoefs(F, ord, 1), 0, 0), hsern);
  fserint = cgetg(k, t_VEC);
  Fserint = cgetg(k, t_VEC);
  gel(fserint, 1) = integ(gdiv(fser, X), 0);
  gel(Fserint, 1) = integ(gdiv(Fser, X), 0);
  for(i = 2; i < k; i++)
  {
    gel(fserint, i) = integ(gdiv(gel(fserint, i - 1), X), 0);
    gel(Fserint, i) = integ(gdiv(gel(Fserint, i - 1), X), 0);
  }
  fper = period_pol(fserint, M, prec);
  Fper = period_pol(Fserint, M, prec);
  f1F1r = treatperpols(fper, Fper, cdktp);
  if (!f1F1r) return pererr();
  if (flrat) f1F1r = rationalizeper(f1F1r, prec);
  return gc_GEN(av, gconcat(f1F1r, mkvec3(h, stoi(n), F)));
}
