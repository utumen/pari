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
/**                 L-functions: Applications                      **/
/**                                                                **/
/********************************************************************/

#include "pari.h"
#include "paripriv.h"

#define PI M_PI

GEN
lfunconvolclos(GEN n, GEN a1, GEN a2)
{
  pari_sp ltop = avma;
  GEN p1, p2;
  p1 = closure_callgen1(a1, n); p2 = closure_callgen1(a2, n);
  return gerepileupto(ltop, dirmul(p1, p2));
}

GEN
lfunconvol(GEN a1, GEN a2)
{
  long ta1 = typ(a1), ta2 = typ(a2);
  if (ta1 == t_VEC)
  {
    if (ta2 == t_VEC)
      return dirmul(a1, a2);
    else
      return dirmul(a1, closure_callgen1(a2, stoi(lg(a1)-1)));
  }
  else
  {
    if (ta2 == t_VEC)
      return dirmul(a2, closure_callgen1(a1, stoi(lg(a2)-1)));
    else return strtoclosure("_lfunconvolclos", 2, a1, a2);
  }
}

static GEN
lfunmulresidues(GEN ldata1, GEN ldata2, long prec)
{
  GEN r1, r2, r;
  long k = ldata_get_weight(ldata1);
  r1 = ldata_get_residue(ldata1);
  if (r1 && typ(r1) != t_VEC) r1 = mkvec(mkvec2(stoi(k), gcopy(r1)));
  r2 = ldata_get_residue(ldata2);
  if (r2 && typ(r2) != t_VEC) r2 = mkvec(mkvec2(stoi(k), gcopy(r2)));
  if (!r1)
  {
    if (!r2) return r1;
    else
    {
      long l2 = lg(r2), j;
      r = cgetg(l2, t_VEC);
      for (j = 1; j < l2; ++j)
      {
        GEN rj, be;
        rj = gel(r2, j); be = gel(rj, 1);
        gel(r, j) = mkvec2(be, gmul(gel(rj, 2), lfun(ldata1, be, 0, prec)));
      }
      return r;
    }
  }
  else
  {
    if (!r2) return lfunmulresidues(ldata2, ldata1, prec);
    else
    {
      long l1 = lg(r1), l2 = lg(r2), j1, j2, ct;
      for (j1 = 1; j1 < l1; ++j1)
        for (j2 = 1; j2 < l2; ++j2)
          if (gequal(gmael(r1, j1, 1), gmael(r2, j2, 1)))
            pari_err(e_MISC, "would give higher order poles in lfunmul");
      r = cgetg(l1 + l2 - 1, t_VEC); ct = 0;
      for (j1 = 1; j1 < l1; ++j1)
      {
        GEN r1j = gel(r1, j1), be1 = gel(r1j, 1);
        ct++;
        gel(r, ct) = mkvec2(be1, gmul(gel(r1j, 2), lfun(ldata2, be1, 0, prec)));
      }
      for (j2 = 1; j2 < l2; ++j2)
      {
        GEN r2j = gel(r2, j2), be2 = gel(r2j, 1);
        ct++;
        gel(r, ct) = mkvec2(be2, gmul(gel(r2j, 2), lfun(ldata1, be2, 0, prec)));
      }
      return r;
    }
  }
}

GEN
lfunmul(GEN ldata1, GEN ldata2, long prec)
{
  pari_sp ltop = avma;
  GEN r, N, Vga, sd, eno, a1a2, LD;
  long k;
  ldata1 = lfun_get_ldataf(ldata1, prec);
  ldata2 = lfun_get_ldataf(ldata2, prec);
  k = ldata_get_weight(ldata1);
  if (ldata_get_weight(ldata2) != k)
    pari_err(e_MISC, "not the same weight in lfunmul");
  r = lfunmulresidues(ldata1, ldata2, prec);
  N = gmul(ldata_get_conductor(ldata1), ldata_get_conductor(ldata2));
  Vga = vecsort0(concat(ldata_get_gammavec(ldata1), ldata_get_gammavec(ldata2)), NULL, 0);
  eno = gmul(ldata_get_rootno(ldata1), ldata_get_rootno(ldata2));
  sd = stoi((ldata_get_selfdual(ldata1) + ldata_get_selfdual(ldata2) + 1)/2);
  a1a2 = lfunconvol(ldata_get_an(ldata1), ldata_get_an(ldata2));
  if (r)
    LD = mkvecn(7, mkvec2(mkvecsmall(t_LFUN_GENERIC), a1a2), sd, Vga, stoi(k - 1), N, eno, r);
  else
    LD = mkvecn(6, mkvec2(mkvecsmall(t_LFUN_GENERIC), a1a2), sd, Vga, stoi(k - 1), N, eno);
  return gerepilecopy(ltop, LD);
}

GEN
lfunconvolinvclos(GEN n, GEN a1, GEN a2)
{
  pari_sp ltop = avma;
  GEN p1, p2;
  p1 = closure_callgen1(a1, n); p2 = closure_callgen1(a2, n);
  return gerepileupto(ltop, dirdiv(p1, p2));
}

GEN
lfunconvolinv(GEN a1, GEN a2)
{
  long ta1 = typ(a1), ta2 = typ(a2);
  if (ta1 == t_VEC)
  {
    if (ta2 == t_VEC)
      return dirdiv(a1, a2);
    else
      return dirdiv(a1, closure_callgen1(a2, stoi(lg(a1) - 1)));
  }
  else
  {
    if (ta2 == t_VEC)
      return dirdiv(closure_callgen1(a1, stoi(lg(a2) -1)), a2);
    else return strtoclosure("_lfunconvolinvclos", 2, a1, a2);
  }
}

static GEN
lfundivresidues(GEN ldata1, GEN ldata2, long prec)
{
  GEN r1, r2, r;
  long k = ldata_get_weight(ldata1);
  r1 = ldata_get_residue(ldata1);
  if (r1 && typ(r1) != t_VEC) r1 = mkvec(mkvec2(stoi(k), gcopy(r1)));
  r2 = ldata_get_residue(ldata2);
  if (r2 && typ(r2) != t_VEC) r2 = mkvec(mkvec2(stoi(k), gcopy(r2)));
  if (!r1) return r1;
  else
  {
    if (!r2)
    {
      long l1 = lg(r1), j;
      r = cgetg(l1, t_VEC);
      for (j = 1; j < l1; ++j)
      {
        GEN rj, be;
        rj = gel(r1, j); be = gel(rj, 1);
        gel(r, j) = mkvec2(be, gdiv(gel(rj, 2), lfun(ldata2, be, 0, prec)));
      }
      return r;
    }
    else
    {
      long l1 = lg(r1), l2 = lg(r2), j1, j2, ct;
      r = cgetg(1, t_VEC); ct = 0;
      for (j1 = 1; j1 < l1; ++j1)
      {
        GEN r1j = gel(r1, j1), be1 = gel(r1j, 1);
        long flis = 1;
        for (j2 = 1; j2 < l2; ++j2)
        {
          if (gequal(gmael(r2, j2, 1), be1))
          {
            flis = 0; break;
          }
        }
        if (flis)
        {
          ct++;
          gel(r, ct) = mkvec2(be1, gdiv(gel(r1j, 2), lfun(ldata2, be1, 0, prec)));
        }
      }
      return ct ? r : NULL;
    }
  }
}

GEN
lfundiv(GEN ldata1, GEN ldata2, long prec)
{
  pari_sp ltop = avma;
  GEN r, N, Vga, Vga1, Vga2, sd, eno, a1a2, artif, LD;
  long k, j1, j2, l1, l2;
  ldata1 = lfun_get_ldataf(ldata1, prec);
  ldata2 = lfun_get_ldataf(ldata2, prec);
  k = ldata_get_weight(ldata1);
  if (ldata_get_weight(ldata2) != k)
    pari_err(e_MISC, "not the same weight in lfundiv");
  r = lfundivresidues(ldata1, ldata2, prec);
  N = gdiv(ldata_get_conductor(ldata1), ldata_get_conductor(ldata2));
  if (gcmpgs(denom(N), 1) > 0)
    pari_err(e_MISC, "impossible division (N) in lfundiv");
  a1a2 = lfunconvolinv(ldata_get_an(ldata1), ldata_get_an(ldata2));
  sd = stoi((ldata_get_selfdual(ldata1) + ldata_get_selfdual(ldata2) + 1)/2);
  eno = gdiv(ldata_get_rootno(ldata1), ldata_get_rootno(ldata2));
  Vga1 = gcopy(ldata_get_gammavec(ldata1));
  Vga2 = gcopy(ldata_get_gammavec(ldata2));
  l1 = lg(Vga1); l2 = lg(Vga2); artif = stoi(-1000000);
  for (j2 = 1; j2 < l2; ++j2)
  {
    long fl = 1;
    for (j1 = 1; j1 < l1; ++j1)
      if (gequal(gel(Vga1, j1), gel(Vga2, j2)))
      {
        gel(Vga1, j1) = artif; fl = 0; break;
      }
    if (fl) pari_err(e_MISC, "impossible division (Vga) in lfundiv");
  }
  Vga = cgetg(1, t_VEC);
  for (j1 = 1; j1 < l1; ++j1)
    if (!gequal(gel(Vga1, j1), artif))
      Vga = concat(Vga, gel(Vga1, j1));
  if (r)
    LD = mkvecn(7, a1a2, sd, Vga, stoi(k - 1), N, eno, r);
  else
    LD = mkvecn(6, a1a2, sd, Vga, stoi(k - 1), N, eno);
  return gerepilecopy(ltop, LD);
}

/*****************************************************************/
/*  $L$-series of Dirichlet characters. A character CHI modulo   */
/*  $N$, always assumed primitive (a partial check is made in    */
/*  the program) can be represented in 3 different ways:         */
/*  Either as an integer D assumed to represent the kronecker    */
/*  symbol (D/.), or as a 2-component vector [f,N], where f is   */
/*  a closure and N the modulus, or as a 2-component vector      */
/*  [[a_1,...,a_N],n], where CHI(i)=0 if gcd(i,N)>1 and          */
/*  CHI(i)=\zeta_n^{a_i} if gcd(i,N)=1. This will certainly      */
/*  change. See functions lfunchigen below for Hecke characters. */
/*****************************************************************/

/* If called with N=0, often insufficient for use with other L-functions. */

GEN
lfunzeta(void)
{
  GEN zet = mkvec2(mkvecsmall(t_LFUN_ZETA), gen_1);
  return mkvecn(7, zet, gen_0, mkvec(gen_0), gen_0, gen_1, gen_1, gen_1);
}

GEN
lfunzetainit_bitprec(long maxt, long maxs, long bitprec)
{
  pari_sp ltop = avma;
  return gerepileupto(ltop, lfuninit_bitprec(lfunzeta(), maxt, maxs, bitprec));
}

GEN
lfunzetainit(long maxt, long maxs, long prec)
{
  return lfunzetainit_bitprec(maxt, maxs, prec2nbits(prec));
}

GEN
lfunchivecclos(GEN gn, GEN CHI)
{
  pari_sp ltop = avma;
  GEN p1, zn, znvec;
  long N, i, n = itos(gn), prec = itos(gel(CHI, 3)), ord = itos(gel(CHI, 2));
  zn = gexp(gdivgs(mkcomplex(gen_0, Pi2n(1, prec)), ord), prec);
  znvec = gpowers(zn, ord);
  CHI = gel(CHI, 1); N = lg(CHI) - 1; p1 = cgetg(n+1, t_VEC);
  for (i = 1; i <= n; ++i)
  {
    if (cgcd(i, N) > 1) gel(p1, i) = gen_0;
    else
    {
      long ind = 1 + smodss(itos(gel(CHI, (i - 1)%N + 1)), ord);
      gel(p1, i) = gel(znvec, ind);
    }
  }
  return gerepilecopy(ltop, p1);
}

static GEN
lfunchivec(GEN CHI, long bitprec)
{
  pari_sp ltop = avma;
  GEN sd, sig = gen_1, Ldchi, w;
  GEN p1, eps, vecchi;
  long N, prec, n, rn;
  n = itos(gel(CHI, 2)); vecchi = gel(CHI, 1); N = lg(vecchi) - 1;
  if (N == 1) return lfunzeta();
  sd = stoi(smodis(mulsi(2, content(vecchi)), n) != 0);
  prec = nbits2prec(bitprec); eps = gpowgs(gen_2, -bitprec/2);
  rn = smodss(itos(gel(vecchi, N - 1)), n);
  if (rn == 0) sig = gen_0;
  else if (2*rn == n) sig = gen_1;
  else pari_err(e_MISC, "CHI(-1) is not equal to +-1");
  p1 = strtoclosure("_lfunchivecclos", 1, concat(CHI, stoi(prec)));
  Ldchi = mkvecn(6, mkvec2(mkvecsmall(t_LFUN_GENERIC), p1), sd, mkvec(sig), gen_0, stoi(N), gen_0);
  w = gel(lfunrootres_bitprec(Ldchi, bitprec), 3);
  if (gcmp(gabs(gsubgs(gabs(w, prec), 1), prec), eps) > 0)
    pari_err(e_MISC, "CHI is not primitive in lfunchinit");
  gel(Ldchi, 6) = w;
  return gerepilecopy(ltop, Ldchi);
}

GEN
lfunchiclosclos(GEN gn, GEN CHI)
{
  GEN p1;
  long i, n = itos(gn);
  p1 = cgetg(n+1, t_VEC);
  for (i = 1; i <= n; ++i)
    gel(p1, i) = closure_callgen1(CHI, stoi(i));
  return p1;
}

static GEN
lfunchiclos(GEN CHI, long bitprec)
{
  pari_sp ltop = avma;
  GEN N, sig, Ldchi, w, eps, p1;
  long prec = nbits2prec(bitprec);
  N = gel(CHI, 2); CHI = gel(CHI, 1);
  if (equali1(N)) return lfunzeta();
  eps = gpowgs(gen_2, -bitprec/2);
  sig = stoi(!gequal1(closure_callgen1(CHI, subis(N, 1))));
  p1 = strtoclosure("_lfunchiclosclos", 1, CHI);
  Ldchi = mkvecn(6, mkvec2(mkvecsmall(t_LFUN_GENERIC), p1), gen_1, mkvec(sig), gen_0, N, gen_0);
  w = gel(lfunrootres_bitprec(Ldchi, bitprec), 3);
  if (gcmp(gabs(gsubgs(gabs(w, prec), 1), prec), eps) > 0)
    pari_err(e_MISC, "CHI is not primitive in lfunchinit");
  gel(Ldchi, 6) = w;
  return gerepilecopy(ltop, Ldchi);
}

static GEN
lfunchiquad(GEN D, long bitprec)
{
  pari_sp ltop = avma;
  GEN N, Ldchi, w, eps;
  long prec = nbits2prec(bitprec);
  if (typ(D) != t_INT)
    pari_err_TYPE("lfunchiquad", D);
  if (!isfundamental(D))
    pari_err(e_MISC, "CHI is not primitive in lfunchiquad");
  N = mpabs(D);
  if (equali1(N)) return lfunzeta();
  eps = gpowgs(gen_2, -bitprec/2);
  Ldchi = mkvecn(6, mkvec2(mkvecsmall(t_LFUN_KRONECKER), D), gen_0, mkvec(stoi(cmpis(D, 0) < 0)), gen_0, N, gen_0);
  w = gel(lfunrootres_bitprec(Ldchi, bitprec), 3);
  if (gcmp(gabs(gsubgs(gabs(w, prec), 1), prec), eps) > 0)
    pari_err(e_MISC, "CHI is not primitive in lfunquadinit");
  if (!gequal1(w))
    pari_err(e_MISC, "bug in lfunchiquad");
  gel(Ldchi, 6) = w;
  return gerepilecopy(ltop, Ldchi);
}

/* Quad: 0, Vec: 1, Closure: 2, else: -1 */

long
lfunchitype(GEN CHI)
{
  long tc = typ(CHI);
  if (tc == t_INT) return 0;
  if (tc != t_VEC || lg(CHI) != 3 || typ(gel(CHI, 2)) != t_INT)
    return -1;
  tc = typ(gel(CHI, 1));
  if (tc == t_CLOSURE) return 2;
  if (tc == t_VEC) return 1;
  return -1;
}

GEN
lfunchi(GEN CHI, long prec)
{
  long bitprec = prec2nbits(prec);
  switch(lfunchitype(CHI))
  {
    case 0: return lfunchiquad(CHI, bitprec);
    case 1: return lfunchivec(CHI, bitprec);
    case 2: return lfunchiclos(CHI, bitprec);
  }
  pari_err(e_MISC, "incorrect type in lfunchi");
  return gen_0;
}

/* Begin Hecke characters. Here a character is assumed to be given by a
   vector on the generators of the ray class group clgp of CL_m(K).
   If clgp = [h,[d1,...,dk],[g1,...,gk]] with dk|...|d2|d1, a character chi
   is given by [a1,a2,...,ak] such that chi(gi)=\zeta_di^ai. */

/* Is character CHI compatible with the class group clgp. */
/* Here clgp can be any finite abelian group [h, cyc, gens]. */

static void
chigencheck(GEN clgp, GEN CHI)
{
  GEN cyc;
  long lcyc, i;
  if (lg(clgp) < 4)
    pari_err(e_MISC, "please give generators in chigencheck");
  cyc = gel(clgp, 2); lcyc = lg(cyc);
  if (typ(CHI) != t_VEC || lg(CHI) != lcyc)
    pari_err(e_MISC, "wrong character format in chigencheck");
  for (i = 1; i < lcyc; ++i)
    if (typ(gel(CHI, i)) != t_INT)
      pari_err(e_MISC, "wrong character component in chigencheck");
}

/* Value of CHI on x. bnr is either a 6 component vector output by bnrinit(,,1)
   or a 2 component vector [nf, bid] where bid is output by idealstar with
   nonzero flag. */
/* If prec = 0, return exponent of zeta_d1, otherwise complex value. */
/* Hack: if prec < 0, consider that the result is real with precision |prec|. */

GEN
cyc_get_d1(GEN cyc) {return lg(cyc) == 1 ? gen_1 : gel(cyc, 1);}

GEN
chigeneval(GEN bnr, GEN CHI, GEN x, long ssd, long prec)
{
  pari_sp ltop = avma;
  GEN N, p1, ll, nf = gen_0, bid = gen_0, clgp = gen_0, cyc, d1, res;
  long i, flbnr = 0;
  if (lg(bnr) == 7)
  {
    nf = bnr_get_nf(bnr); clgp = bnr_get_clgp(bnr);
    N = bnr_get_mod(bnr); N = gel(N, 1); flbnr = 1;
  }
  else
  {
    nf = gel(bnr, 1); bid = gel(bnr, 2); clgp = bid_get_grp(bid);
    N = bid_get_ideal(bid);
  }
  cyc = gel(clgp, 2);
  if (!gequal1(idealnorm(nf, idealadd(nf, x, N))))
  {
    if (ssd) return gen_0;
    else pari_err(e_MISC, "chigeneval with not coprime argument");
  }
  if (lg(cyc) == 1) return ssd ? gen_1 : gen_0;
  d1 = cyc_get_d1(cyc);
  ll = flbnr ? isprincipalray(bnr, x) : ideallog(nf, x, bid);
  p1 = gen_0;
  for (i = 1; i < lg(ll); ++i)
    p1 = addii(p1, mulii(mulii(gel(CHI, i), gel(ll, i)), divii(d1, gel(cyc, i))));
  if (!ssd) res = modii(p1, d1);
  else
  {
    GEN a;
    a = gdiv(gmul(gmulsg(2, mppi(prec)), p1), d1);
    res = (ssd < 0) ? gcos(a, prec) : gexp(gmul(a, gen_I()), prec);
  }
  return gerepileupto(ltop, res);
}

GEN
chigen_vecan(GEN an, long n, long prec)
{
  pari_sp ltop = avma;
  GEN p1, nf;
  long i;
  GEN bnr = gel(an, 1), CHI = gel(an, 2);
  long ssd = itos(gel(an, 3));
  p1 = cgetg(n+1, t_VEC);
  nf = lg(bnr) == 7 ? bnr_get_nf(bnr) : gel(bnr, 1);
  if (poldegree(gel(nf, 1), -1) == 1)
    for (i = 1; i <= n; ++i) gel(p1, i) = chigeneval(bnr, CHI, stoi(i), ssd, prec);
  else
  {
    GEN L = ideallist0(nf, n, 4);
    for (i = 1; i <= n; ++i)
    {
      GEN Li = gel(L, i), S = gen_0;
      long j;
      for (j = 1; j < lg(Li); ++j)
        S = gadd(S, chigeneval(bnr, CHI, gel(Li, j), ssd, prec));
      gel(p1, i) = S;
    }
  }
  return gerepilecopy(ltop, p1);
}

/* Recall that bnr is either a 6 component vector output by bnrinit(,,1)
   or a 2 component vector [nf, bid] where bid is output by idealstar with
   nonzero flag. Should be used only for primitive characters. */

GEN
lfunchigen(GEN bnr, GEN CHI, long prec)
{
  pari_sp ltop = avma;
  GEN N = gen_0, sd, eps, sig = gen_0, Ldchi, w, nf = gen_0;
  GEN clgp = gen_0, cyc, NN;
  long lcyc, i, ssd, flbnr = 0, bitprec = prec2nbits(prec);
  if (lg(bnr) == 7)
  {
    long j, r2;
    nf = bnr_get_nf(bnr); clgp = bnr_get_clgp(bnr);
    N = bnr_get_mod(bnr); sig = gcopy(gel(N, 2));
    r2 = itos(gmael(nf, 2, 2));
    for (j = 1; j <= r2; ++j) sig = concat(sig, mkvec2(gen_0, gen_1));
    N = gel(N, 1); flbnr = 1;
  }
  else if ((lg(bnr) != 3) || (lg(gel(bnr, 2)) != 6))
    pari_err(e_MISC, "wrong format in lfunchigen");
  else
  {
    GEN bid;
    nf = checknf(gel(bnr, 1)); bid = gel(bnr, 2);
    clgp = bid_get_grp(bid); N = bid_get_ideal(bid);
  }
  chigencheck(clgp, CHI);
  NN = idealnorm(nf, N);
  /* FIXME: wrong of course */
  if (equali1(NN))
    return gerepilecopy(ltop, lfunzeta());
  cyc = gel(clgp, 2); lcyc = lg(cyc); sd = gen_0; ssd = -1;
  for (i = 1; i < lcyc; ++i)
    if (!gequal0(modii(gmulsg(2, gel(CHI, i)), gel(cyc, i))))
    {
      sd = gen_1; ssd = 1; break;
    }
  eps = gpowgs(gen_2, -bitprec/2);
  if (!flbnr)
  {
    if (poldegree(gel(nf, 1), -1) == 1)
      sig = mkvec(gequal0(chigeneval(bnr, CHI, gen_m1, ssd, prec))? gen_1: gen_0);
    else
      pari_err(e_MISC, "sorry, not yet implemented when base field not Q");
  }
  Ldchi = mkvecn(6, mkvec2(mkvecsmall(t_LFUN_CHIGEN), mkvec3(bnr, CHI, stoi(ssd))), sd, sig, gen_0, NN, gen_0);
  w = gel(lfunrootres_bitprec(Ldchi, bitprec), 3);
  if (gcmp(gabs(gsubgs(gabs(w, prec), 1), prec), eps) > 0)
    pari_err(e_MISC, "CHI is not primitive in lfunchigen");
  gel(Ldchi, 6) = w;
  return gerepilecopy(ltop, Ldchi);
}

/* HNF of kernel of CHI on clgp. */

static GEN
chigenker(GEN clgp, GEN CHI)
{
  pari_sp ltop = avma;
  GEN cyc, d1, p1, p2, col, U;
  long lcyc, i, j;
  chigencheck(clgp, CHI); cyc = gel(clgp, 2); lcyc = lg(cyc) - 1;
  if (lcyc == 0) return cgetg(1, t_MAT);
  d1 = cyc_get_d1(cyc); p1 = cgetg(lcyc + 2, t_VEC);
  for (i = 1; i <= lcyc; ++i)
    gel(p1, i) = mulii(gel(CHI, i), divii(d1, gel(cyc, i)));
  gel(p1, lcyc + 1) = d1;
  U = gel(mathnf0(p1, 1), 2);
  p2 = cgetg(2*lcyc + 1, t_MAT);
  for (j = 1; j <= lcyc; ++j)
  {
    GEN tmp = gel(U, j);
    col = cgetg(lcyc + 1, t_COL);
    for (i = 1; i <= lcyc; ++i)
      gel(col, i) = gel(tmp, i);
    gel(p2, j) = col;
  }
  for (j = lcyc + 1; j <= 2*lcyc; ++j)
  {
    col = cgetg(lcyc + 1, t_COL);
    for (i = 1; i <= lcyc; ++i)
      gel(col, i) = (j == i + lcyc) ? d1 : gen_0;
    gel(p2, j) = col;
  }
  return gerepileupto(ltop, mathnf0(p2, 0));
}

/* Find all characters of clgp whose kernel contain group given by
   HNF HB. */

static GEN
chigenkerfind(GEN clgp, GEN HB)
{
  pari_sp ltop = avma;
  GEN cyc, cycsmall, CHI, res;
  long clno, lcyc, i, m, n, n0;
  clno = itos(gel(clgp, 1)); cyc = gel(clgp, 2); lcyc = lg(cyc) - 1;
  if (lcyc == 0)
  {
    res = cgetg(2, t_VEC); gel(res, 1) = cgetg(1, t_VEC);
    return res;
  }
  cycsmall = cgetg(lcyc+1, t_VECSMALL);
  for (i = 1; i <= lcyc; ++i) cycsmall[i] = itos(gel(cyc, i));
  CHI = cgetg(lcyc + 1, t_VEC); res = cgetg(1, t_VEC);
  for (m = 0; m < clno; ++m)
  {
    n = m;
    for (i = 1; i <= lcyc; ++i)
    {
      n0 = n % cycsmall[i]; n = (n - n0)/cycsmall[i];
      gel(CHI, i) = stoi(n0);
    }
    if (gequal1(denom(gmul(ginv(chigenker(clgp, CHI)), HB))))
      res = concat(res, gcopy(mkvec(CHI)));
  }
  return gerepilecopy(ltop, res);
}

/* Compute primitive character equivalent to CHI. */

static GEN
chigenbnrtobnrs(GEN bnr, GEN bnrs)
{
  pari_sp ltop = avma;
  GEN clgp, gen, clgps, cycs, A, HU, H, U, U2, D;
  long lgem, lgen, i, j;
  clgp = bnr_get_clgp(bnr); gen = gel(clgp, 3);
  clgps = bnr_get_clgp(bnrs); cycs = gel(clgps, 2);
  D = diagonal(cycs);
  lgem = lg(gen); lgen = lg(cycs); A = cgetg(lgem, t_MAT);
  for (j = 1; j < lgem; ++j)
    gel(A, j) = bnrisprincipal(bnrs, gel(gen, j), 0);
  HU = hnfall(concat(A, D)); H = gel(HU, 1); U = gel(HU, 2);
  if (!gequal1(ZM_det(H)))
    pari_err(e_MISC,"noninvertible H in chigenbnrtobnrs");
  U2 = cgetg(lgen, t_MAT);
  for (j = 1; j < lgen; ++j)
  {
    GEN p1, p2 = gel(U, j + lgem - 1);
    p1 = cgetg(lgem, t_COL);
    for (i = 1; i < lgem; ++i) gel(p1, i) = gel(p2, i);
    gel(U2, j) = p1;
  }
  return gerepileupto(ltop, gmul(U2, ginv(H)));
}

static GEN
chigenprimitive(GEN bnr, GEN CHI)
{
  pari_sp ltop = avma;
  GEN id, bnf, clgp, bid, idele, CHIS;
  GEN bnrs, clgps, gens, cycs, p1, cyc, A, B;
  long lgem, lgen, i;
  clgp = bnr_get_clgp(bnr); cyc = gel(clgp, 2); lgem = lg(cyc);
  id = bnrconductorofchar(bnr, CHI); bnf = bnr_get_bnf(bnr);
  bid = bnr_get_bid(bnr); idele = gel(bid, 1);
  if (gequal(id, idele)) return gerepilecopy(ltop, mkvec2(bnr, CHI));
  bnrs = Buchray(bnf, id, nf_INIT|nf_GEN);
  clgps = bnr_get_clgp(bnrs); cycs = gel(clgps, 2);
  gens = gel(clgps, 3);
  lgen = lg(gens); CHIS = cgetg(lgen, t_VEC);
  A = cgetg(lgem, t_VEC);
  for (i = 1; i < lgem; ++i) gel(A, i) = gdiv(gel(CHI, i), gel(cyc, i));
  B = gmul(A, chigenbnrtobnrs(bnr, bnrs));
  for (i = 1; i < lgen; ++i)
  {
    GEN ei = gel(cycs, i);
    p1 = gmul(ei, gel(B, i));
    if (!gequal1(denom(p1)))
      pari_err(e_MISC, "bug 1 in chigenprimitive");
    gel(CHIS, i) = modii(p1, ei);
  }
  return gerepilecopy(ltop, mkvec2(bnrs, CHIS));
}

/* The output is [t_LDESC_ABELREL, [bnf, polrel], [vector of lfuninits]] */

GEN
lfunabelianrelinit_bitprec(GEN bnf, GEN polrel, long maxt/*=50*/, long maxs/*=10*/, long bitprec)
{
  pari_sp ltop = avma;
  GEN cond, listchi, res, bnr, bnrschis;
  long lc, i;
  bnf = checkbnf(bnf);
  if (typ(polrel) != t_POL)
    pari_err_TYPE("lfunabelianrelinit", polrel);
  cond = rnfconductor(bnf, polrel);
  listchi = chigenkerfind(gel(cond, 2), gel(cond, 3));
  lc = lg(listchi) - 1;
  if (lc != poldegree(polrel, -1))
    pari_err(e_MISC, "not an abelian extension in lfunabelianrelinit");
  bnr = Buchray(bnf, gel(cond, 1), nf_INIT|nf_GEN);
  res = cgetg(lc + 1, t_VEC);
  for (i = 1; i <= lc; ++i)
  {
    bnrschis = chigenprimitive(bnr, gel(listchi, i));
    gel(res, i) = lfuninit_bitprec(lfunchigen(gel(bnrschis, 1), gel(bnrschis, 2), nbits2prec(bitprec)), maxt, maxs, bitprec);
  }
  return gerepilecopy(ltop, mkvec3(mkvecsmall(t_LDESC_ABELREL), mkvec2(bnf, polrel), res));
}

GEN
lfunabelianrelinit(GEN bnf, GEN polrel, long maxt/*=50*/, long maxs/*=10*/, long prec)
{
  return lfunabelianrelinit_bitprec(bnf, polrel, maxt, maxs, prec2nbits(prec));
}

/* The output is [4, pol, [vector of lfuninits]] */

static GEN
lfunabelianinit_bitprec(GEN pol, long maxt/*=50*/, long maxs/*=10*/, long bitprec)
{
  pari_sp ltop = avma;
  GEN bnf, p1;
  long prec = nbits2prec(bitprec);
  if (typ(pol) != t_POL)
    pari_err_TYPE("lfunabelianinit", pol);
  bnf = Buchall(pol_x(3), 0, prec);
  p1 = gel(lfunabelianrelinit_bitprec(bnf, pol, maxt, maxs, bitprec), 3);
  return gerepilecopy(ltop, mkvec3(mkvecsmall(t_LDESC_ZETAK), lfunzetak(pol, prec), p1));
}

GEN
lfunabelianinit(GEN pol, long maxt/*=50*/, long maxs/*=10*/, long prec)
{
  return lfunabelianinit_bitprec(pol, maxt, maxs, prec2nbits(prec));
}

GEN
lfunabeliandir(GEN pol, long n, long prec)
{
  pari_sp ltop = avma;
  GEN bnf, cond, listchi, res = gen_1, bnr, bnrschis;
  long lc, i;
  if (typ(pol) != t_POL)
    pari_err_TYPE("lfunabeliandir", pol);
  if (!n) n = 20;
  bnf = Buchall(pol_x(3), 0, prec);
  cond = rnfconductor(bnf, pol);
  listchi = chigenkerfind(gel(cond, 2), gel(cond, 3));
  lc = lg(listchi) - 1;
  if (lc != poldegree(pol, -1))
    pari_err(e_MISC, "not an abelian extension in lfunabeliandir");
  bnr = Buchray(bnf, gel(cond, 1), nf_INIT|nf_GEN);
  for (i = 1; i <= lc; ++i)
  {
    GEN p1;
    bnrschis = chigenprimitive(bnr, gel(listchi, i));
    p1 = chigen_vecan(bnrschis, n, prec);
    res = i == 1 ? p1 : dirmul(res, p1);
  }
  return gerepileupto(ltop, ground(res));
}

/*****************************************************************/
/*                 Dedekind zeta functions                       */
/*****************************************************************/

GEN
lfunzetak(GEN pol, long prec)
{
  pari_sp ltop = avma;
  GEN N, bnf, nf, Vga, res, ldata;
  long r1, r2, d, i, l1;
  r1 = sturmpart(pol, NULL, NULL);
  d = poldegree(pol, -1); r2 = (d - r1)/2;
  bnf = Buchall(pol, 0, prec); nf = member_nf(bnf);
  N = gabs(member_disc(nf), prec);
  l1 = r1 + r2;
  Vga = cgetg(d + 1, t_VEC);
  for (i = 1; i <= l1; ++i) gel(Vga, i) = gen_0;
  for (i = l1 + 1; i <= d; ++i) gel(Vga, i) = gen_1;
  res = gdiv(gmul(gmul(gmul(powis(gen_2, r1), gpowgs(mulsr(2, mppi(prec)), r2)), member_reg(bnf)), gel(member_clgp(bnf), 1)), gmul(gel(member_tu(bnf), 1), gsqrt(N, prec)));
  ldata = mkvecn(7, mkvec2(mkvecsmall(t_LFUN_NF), nf), gen_0, Vga, gen_0, N, gen_1, res);
  return gerepilecopy(ltop, ldata);
}

/* Initialization without assuming Artin's conjecture. */
/* The output is an ordinary lfuninit */

static GEN
lfunzetak0init_bitprec(GEN pol, long maxt/*=50*/, long maxs/*=10*/, long bitprec)
{
  pari_sp ltop = avma;
  GEN ldata;
  ldata = lfunzetak(pol, nbits2prec(bitprec));
  return gerepileupto(ltop, lfuninit_bitprec(ldata, maxt, maxs, bitprec));
}

/* From now on we assume the Artin conjecture that $\z_K(s)$ is divisible by
$\z_k(s)$ for all subfields $k$ of $K$. The output is always a d-component
vector of lfuninits (including d=1), of which we simply must take the product.
*/

static GEN
lfunzetakzinit_bitprec(GEN pol, long maxt/*=50*/, long maxs/*=10*/, long bitprec)
{
  pari_sp ltop = avma;
  GEN nf, Vga, nfvec, ldata, N, Ldz, p1, p2;
  long r1, r2, d, L, D, NEWD, i, l2, prec;
  double E, A;
  D = bitprec; prec = nbits2prec(bitprec);
  if (poldegree(pol, -1) == 1)
  {
    p1 = lfunzetainit_bitprec(maxt, maxs, bitprec);
    return gerepilecopy(ltop, mkvec3(mkvecsmall(t_LDESC_ZETAK), pol, mkvec(p1)));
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
  Ldz = lfunzetainit_bitprec(maxt, maxs, bitprec);
  nfvec = dirdiv(dirzetak(nf, stoi(L)), ldata_vecan(ldesc_get_ldata(Ldz), L, prec));
  ldata = mkvecn(6, mkvec2(mkvecsmall(t_LFUN_GENERIC), nfvec), gen_0, Vga, gen_0, N, gen_1);
  p2 = lfuninit_bitprec(ldata, maxt, maxs, bitprec);
  return gerepilecopy(ltop, mkvec3(mkvecsmall(t_LDESC_ZETAK), lfunzetak(pol, prec), mkvec2(p2, Ldz)));
}

/* Assume zkz is given by lfunzetakzinit */

static GEN
lfunzetakkinit_bitprec(GEN pol, long maxt/*=50*/, long maxs/*=10*/, long bitprec)
{
  pari_sp ltop = avma;
  GEN nf, nfs, polk, nfk, Vga, nfvec, ldata, N, p1, p2, p8, p9;
  long r1k, r2k, r1, r2, d, L, D, NEWD, l3, i, prec;
  double E, A;
  if (poldegree(pol, -1) == 1)
  {
    p1 = lfunzetainit_bitprec(maxt, maxs, bitprec);
    return gerepilecopy(ltop, mkvec3(mkvecsmall(t_LDESC_ZETAK), pol, mkvec(p1)));
  }
  prec = nbits2prec(bitprec);
  if (!maxt) maxt = 50;
  maxt = maxss(maxt, 2);
  if (!maxs) maxs = 10;
  nf = nfinit0(pol, 0, prec);
  p1 = member_sign(nf);
  r1 = itos(gel(p1, 1)); r2 = itos(gel(p1, 2));
  nfs = nfsubfields(nf, 0);
  polk = gel(gel(nfs, glength(nfs) - 1), 1);
  if (gequal(polk, pol_x(0)))
    return gerepilecopy(ltop, lfunzetakzinit_bitprec(pol, maxt, maxs, bitprec));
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
  L = (long) ceil(pow(E/(d*PI)+(A/(2*PI))*log(E/(d*PI)),d/2.)*sqrt(2*gtodouble(N)))+5;
  /* FIXME : can overflow if N too large. */
  nfvec = dirdiv(dirzetak(nf, stoi(L)), dirzetak(nfk, stoi(L)));
  ldata = mkvecn(6, mkvec2(mkvecsmall(t_LFUN_GENERIC), nfvec), gen_0, Vga, gen_0, N, gen_1);
  p8 = lfunzetakkinit_bitprec(polk, maxt, maxs, bitprec);
  if (lg(p8) == 4) p8 = gel(p8, 3);
  p9 = mkvec(lfuninit_bitprec(ldata, maxt, maxs, bitprec));
  return gerepilecopy(ltop, mkvec3(mkvecsmall(t_LDESC_ZETAK), lfunzetak(pol, prec), concat(p8, p9)));
}

/* All the above should be internal. Only exported function is the
   following. If flag=0 (default), assume zeta_K divisible by zeta_k for all
   subfields k of K. If flag=1, only assume zeta_K divisible by zeta.
   If flag=2, do not assume anything. If flag=4, assume K/Q is abelian.
   If flag<0, do not assume anything and the output is the same as lfuninit,
   so can be used directly. */

GEN
lfunzetakinit_bitprec(GEN pol, long maxt/*=50*/, long maxs/*=10*/, long flag/*=0*/, long bitprec)
{
  GEN nf;
  long prec = nbits2prec(bitprec);
  if (typ(pol) != t_POL)
    pari_err_TYPE("lfunzetakinit", pol);
  if (poldegree(pol, -1) == 1)
    return lfunzetainit_bitprec(maxt, maxs, bitprec);
  nf = nfinit0(pol_x(3), 0, prec);
  if (rnfisabelian(nf, pol) && flag >= 0) flag = 4;
  if (flag < 0) return lfunzetak0init_bitprec(pol, maxt, maxs, bitprec);
  else if (flag == 0) return lfunzetakkinit_bitprec(pol, maxt, maxs, bitprec);
  else if (flag == 1) return lfunzetakzinit_bitprec(pol, maxt, maxs, bitprec);
  else if (flag == 2) return gcopy(mkvec3(mkvecsmall(t_LDESC_ZETAK), pol, mkvec(lfunzetak0init_bitprec(pol, maxt, maxs, bitprec))));
  else if (flag == 4) return lfunabelianinit_bitprec(pol, maxt, maxs, bitprec);
  else pari_err(e_MISC, "incorrect flag in lfunzetakinit");
  return gen_0;
}

GEN
lfunzetakinit(GEN pol, long maxt/*=50*/, long maxs/*=10*/, long flag/*=0*/, long prec)
{
  return lfunzetakinit_bitprec(pol, maxt, maxs, flag, prec2nbits(prec));
}

/***************************************************************/
/*             Elliptic Curves and Modular Forms               */
/***************************************************************/

GEN
lfunell(GEN e)
{
  GEN ldata = cgetg(7, t_VEC);
  gel(ldata, 1) = mkvec2(mkvecsmall(t_LFUN_ELL), ellanal_globalred(e, NULL));
  gel(ldata, 2) = gen_0;
  gel(ldata, 3) = mkvec2(gen_0, gen_1);
  gel(ldata, 4) = gen_1;
  gel(ldata, 5) = icopy(ellQ_get_N(e));
  gel(ldata, 6) = stoi(ellrootno_global(e));
  return ldata;
}

GEN
lfunmfspec(GEN ldata, long prec)          /* vec */
{
  pari_sp ltop = avma;
  GEN Vga;
  long k, sd;
  GEN ldataf = gen_0, valeven, valodd, omminus, omplus, bigeps;
  GEN p2;
  long l3, l5, j;
  GEN p7;
  if (is_ldesc(ldata) && ldesc_get_type(ldata) == t_LDESC_INIT)
  {
    ldataf = ldesc_get_ldata(ldata);
    if (lfun_get_maxt(ldesc_get_tech(ldata)) < ldata_get_weight(ldataf))
      ldata = lfuninit(ldataf, 2, ldata_get_weight(ldataf) + 1, prec);
  }
  else
  {
    ldataf = lfun_get_ldataf(ldata, prec);
    ldata = lfuninit(ldataf, 2, maxss(20, ldata_get_weight(ldataf) + 1), prec);
  }
  sd = ldata_get_selfdual(ldataf);
  Vga = ldata_get_gammavec(ldataf);
  k = ldata_get_weight(ldataf);
  p2 = cgetg(3, t_VEC);
  gel(p2, 1) = gen_0;
  gel(p2, 2) = gen_1;
  if (sd || !gequal(Vga, p2))
    pari_err(e_MISC, "incorrect ldata in lfunmfspec");
  if (k%2)
    pari_err(e_MISC, "odd weight not yet implemented in lfunmfspec");
  l3 = (k - 2)/2;
  valeven = cgetg(l3+1, t_VEC);
  for (j = 1; j <= l3; ++j)
    gel(valeven, j) = lfun(ldata, stoi(2*j), 1, prec);
  l5 = k/2;
  valodd = cgetg(l5+1, t_VEC);
  for (j = 1; j <= l5; ++j)
    gel(valodd, j) = lfun(ldata, stoi((2*j) - 1), 1, prec);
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

/* Symmetric square of a Hecke eigenform, cuspform. Assume ldata is the ldata
of such a cusp form. Find the ldata of its symmetric square, and in particular
the conductor and bad Euler factors. */

GEN
lfunsymsqclos(GEN gnn, GEN veceul, GEN ldata, GEN k, long prec)
{
  pari_sp ltop = avma;
  GEN p1, p2, p3, p4, tmp;
  GEN res;
  long lfa, j, n, nn = itos(gnn);
  GEN a = ldata_vecan(ldata, nn, prec);
  lfa = lg(veceul) - 1;
  res = cgetg(nn+1, t_VEC);
  for (n = 1; n <= nn; ++n)
  {
    GEN gn = stoi(n);
    p2 = gen_1; p3 = gen_1;
    for (j = 1; j <= lfa; ++j)
    {
      long vj;
      vj = gvaluation(gn, gmael(veceul, j, 1));
      p2 = gmul(p2, gpowgs(gmael(veceul, j, 1), vj));
      p3 = gmul(p3, gpowgs(gmael(veceul, j, 2), vj));
    }
    tmp = gdiv(gn, p2); p1 = divisors(tmp);
    p4 = gen_0;
    for (j = 1; j < lg(p1); ++j)
    {
      GEN m = gel(p1, j);
      p4 = gadd(p4, gmul(gmul(powis(gen_m1, bigomega(m)), gpowgs(m, itos(k) - 1)), gsqr(gel(a, itos(gdivent(tmp, m))))));
    }
    gel(res, n) = gmul(p3, p4);
  }
  return gerepilecopy(ltop, res);
}

/* veceul is of the form [[p,a_p],...] */

/* Find conductor and missing Euler factors in symmetric square. If flall is
set, output all possibilities, otherwise only the first. */

GEN
lfunsymsqfind(GEN ldata, long flall/*=0*/, long prec)
{
  pari_sp ltop = avma;
  GEN N, fa, lipr, liex, lmax, ash, p1, p7;
  GEN veceul, vforsig, vforexp, eps, vres, ld, vsqf, vecsqf;
  long k, lfa, l3, j;
  ldata = lfun_get_ldataf(ldata, prec);
  k = ldata_get_weight(ldata);
  N = ldata_get_conductor(ldata);
  eps = gpowgs(stor(2, prec), -prec2nbits(prec)/2);
  if (equali1(N))
    return gerepilecopy(ltop, mkvec2(gen_1, cgetg(1, t_VEC)));
  fa = Z_factor(N);
  lipr = gel(fa, 1); liex = gel(fa, 2); lfa = lg(lipr) - 1;
  vsqf = gen_1;
  for (j = 1; j <= lfa; ++j)
    if (gequal1(gel(liex, j))) vsqf = gmul(vsqf, gel(lipr, j));
  fa = gel(factor(vsqf), 1);
  lmax = lg(fa) > 1 ? vecmax(fa) : gen_1;
  ash = ldata_vecan(ldata, itos(lmax), prec);
  l3 = lg(fa) - 1;
  vecsqf = cgetg(l3+1, t_VEC);
  for (j = 1; j <= l3; ++j)
  {
    GEN p10 = gel(fa, j);
    gel(vecsqf, j) = mkvec2(p10, gsqr(gel(ash, itos(p10))));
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
              GEN vforexptmp;
              long jj;
              vforexptmp = gcopy(vforexp);
              for (jj = 1; jj <= lfa; ++jj)
                if (gequal0(gel(vsig, jj)))
                  gel(vforexptmp, jj) = mkvec2(gen_0, gen_0);
              forvec_init(&iter, vforexptmp, 0);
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
                    p1 = strtoclosure("_lfunsymsqclos", 3, veceul, ldata, stoi(k));
                    ld = mkvecn(6, mkvec2(mkvecsmall(t_LFUN_GENERIC), p1),
                                gen_0, mkvec3(stoi(2 - k), gen_0, gen_1),
                                stoi(2*k - 2), gsqr(gdiv(N, M)), gen_0);
                    if (gcmp(gabs(gsubgs(lfuncheckfeq(ld, 0, prec), 1), prec), eps) < 0)
                    {
                      GEN p22;
                      p22 = mkvec2(gsqr(gdiv(N, M)), vecsort0(veceul, gen_1, 0));
                      if (flall)
                        vres = concat(vres, mkvec(p22));
                      else
                        return gerepilecopy(ltop, p22);
                    }
                  }
                  if (gc_needed(btop, 1))
                    gerepileall(btop, 4, &veceul, &vres, &ld, &vexp);
                }
              }
            }
            if (gc_needed(btop, 1))
              gerepileall(btop, 4, &veceul, &vres, &ld, &vsig);
          }
        }
      }
      if (gc_needed(btop, 1))
        gerepileall(btop, 4, &veceul, &vres, &ld, &M);
    }
  }
  if (lg(vres) == 1)
    pari_err(e_MISC, "cannot find sym2");
  if (lg(vres) > 2)
    pari_printf("Warning: several possibilities found in sym2\n");
  return gerepilecopy(ltop, vres);
}

GEN
lfunsymsq(GEN ldata, GEN known, long prec)
{
  pari_sp ltop = avma;
  GEN res, p1;
  long k;
  GEN ld;
  ldata = lfun_get_ldataf(ldata, prec);
  if (!lfunisvgaell(ldata_get_gammavec(ldata), 0))
    pari_err_TYPE("lfunsymsq", ldata);
  if (!known) known = cgetg(1, t_VEC);
  if (lg(known) == 1) res = lfunsymsqfind(ldata, 0, prec);
  else res = known;
  if (lg(res) == 1)
    pari_err(e_MISC, "unable to find bad Euler factors/conductor in lfunsymsq");
  k = ldata_get_weight(ldata);
  p1 = strtoclosure("_lfunsymsqclos", 3, gel(res, 2), ldata, stoi(k));
  ld = mkvecn(6, mkvec2(mkvecsmall(t_LFUN_GENERIC), p1), gen_0,
                 mkvec3(stoi(2 - k), gen_0, gen_1), stoi(2*k - 2), gel(res, 1), gen_1);
  return gerepilecopy(ltop, ld);
}

long
lfunissymsq(GEN Vga)
{
  if (lg(Vga) != 4) return 0;
  return lfunisvgaell(mkvec2(gel(Vga, 2), gel(Vga, 3)), 0);
}

/* ldata is either the ldata of the modular form, or the output
LSQ of lfunsymsq. */

/* fl = 0: no lfunsymsq, lfuninit
   fl = 1: lfuninit
   fl = 2: lfunsymsq and lfuninit */

GEN
lfunsymsqspec(GEN ldata, long prec)
{
  pari_sp ltop = avma;
  GEN valeven, om2, valeven2, bigeps, p5, Vga, ldataf;
  long k, l1, j, code, fl = 2;
  if (is_ldesc(ldata) && ldesc_get_type(ldata) == t_LDESC_INIT)
  {
    ldataf = lfun_get_ldataf(ldata, prec);
    Vga = ldata_get_gammavec(ldataf);
    if (lfunissymsq(Vga)) fl = 0;
    else if (lfunisvgaell(Vga, 0)) fl = 2;
    else pari_err_TYPE("lfunsymsqspec", ldata);
  }
  else
  {
    ldataf = lfun_get_ldataf(ldata, prec);
    code = ldata_get_type(ldata);
    if (code == t_LFUN_GENERIC)
    {
      Vga = ldata_get_gammavec(ldata);
      if (lfunissymsq(Vga)) fl = 1;
      else if (lfunisvgaell(Vga, 0)) fl = 2;
      else pari_err_TYPE("lfunsymsqspec", ldata);
    }
    else if (code == t_LFUN_ETA) fl = 2;
    else pari_err_TYPE("lfunsymsqspec", ldata);
  }
  switch (fl)
  {
    case 2: ldata = lfunsymsq(ldata, NULL, prec); /* FT */
    case 1: ldataf = ldata;
      ldata = lfuninit(ldata, 2, ldata_get_weight(ldata) + 1, prec); /* FT */
  }
  k = ldata_get_weight(ldataf);
  /* Warning: k is the weight of the symmetric square, not of the form. */
  l1 = (k + 1)/4;
  valeven = cgetg(l1+1, t_VEC);
  for (j = 1; j <= l1; ++j)
    gel(valeven, j) = greal(lfun(ldata, stoi(2*j + (k - 3)/2), 1, prec));
  om2 = gel(valeven, 1);
  valeven2 = cgetg(l1+1, t_VEC);
  for (j = 1; j <= l1; ++j)
    gel(valeven2, j) = gdiv(gel(valeven, j), gmul(gpowgs(mppi(prec), j - 1), om2));
  bigeps = gpowgs(stor(2, prec), prec2nbits(prec)/4);
  p5 = mkvec2(bestappr(valeven2, bigeps), om2);
  return gerepilecopy(ltop, p5);
}

/* Petersson square of modular form, for the moment in squarefree level.
ldata must be the data of the modular form itself. */

GEN
lfunmfpeters(GEN ldata, long prec)
{
  pari_sp ltop = avma;
  GEN N, ldata2, p2;
  long k;
  ldata = lfun_get_ldataf(ldata, prec);
  if (!lfunisvgaell(ldata_get_gammavec(ldata),0))
    pari_err(e_MISC, "need the ldata of the modular form itself in lfunmfpeters");
  k = ldata_get_weight(ldata);
  N = ldata_get_conductor(ldata);
  ldata2 = lfunsymsq(ldata, NULL, prec);
  p2 = gmul(mpdiv(mpmul(mpdiv(mulsi(2, N), mppi(prec)), mpfact(k - 1)), gpowgs(mulsr(4, mppi(prec)), k)), greal(lfun(ldata2, stoi(k), 0, prec)));
  return gerepileupto(ltop, p2);
}

/*************************************************************/
/*                        ETA QUOTIENTS                      */
/* An eta quotient is a matrix with 2 columns [m, r_m] with  */
/* m >= 1 representing f(\tau)=\prod_m\eta(m\tau)^{r_m}.     */
/*************************************************************/

/* Check if correct eta quotient and transform into canonical form */

GEN
etaquocheck(GEN mateta)
{
  pari_sp ltop = avma;
  GEN listm, listrm, N, divN, tmp, res;
  long lm, i, ld, j;
  if (typ(mateta) != t_MAT || lg(mateta) != 3)
    pari_err_TYPE("etaquocheck", mateta);
  listm = gel(mateta, 1); listrm = gel(mateta, 2);
  lm = lg(listm); N = glcm0(listm, NULL);
  divN = divisors(N); ld = lg(divN); tmp = cgetg(ld, t_COL);
  for (i = 1; i < ld; ++i)
  {
    GEN S = gen_0, m = gel(divN, i);
    for (j = 1; j < lm; ++j)
      if (gequal(gel(listm, j), m)) S = addii(S, gel(listrm, j));
    gel(tmp, i) = S;
  }
  res = cgetg(3, t_MAT);
  gel(res, 1) = gtrans(divN); gel(res, 2) = gcopy(tmp);
  return gerepileupto(ltop, res);
}

/* Type of etaquotient:
-1: nonholomorphic or not on gamma_0(N)
0: holomorphic noncuspidal
1: cuspidal
2: selfdual noncuspidal
3: selfdual cuspidal
Returns [type, conductor, modular weight, canonical matrix] */

GEN
etaquotype(GEN mateta)
{
  pari_sp ltop = avma;
  GEN can, divN, listrm, S, T, U, denU, N, M, m, Mm, rm;
  long ld, i, j, fl, s;
  can = etaquocheck(mateta);
  divN = gel(can, 1); listrm = gel(can, 2); ld = lg(divN);
  if (ld == 1)
    return gerepilecopy(ltop, mkvec4(gen_2, gen_1, gen_0, can));
  S = gen_0; T = gen_0; U = gen_0;
  for (i = 1; i < ld; ++i)
  {
    rm = gel(listrm, i);
    if (!gequal0(rm))
    {
      S = addii(S, mulii(gel(divN, i), rm));
      T = addii(T, rm);
      U = gadd(U, gdiv(rm, gel(divN, i)));
    }
  }
  if (!gequal0(modis(S, 24)) || ! gequal0(modis(T, 2)))
    return gerepilecopy(ltop, mkvec4(gen_m1, gen_0, gen_0, can));
  T = divis(T, 2); denU = denom(gdivgs(U, 24));
  N = gel(divN, ld - 1); M = glcm(N, denU); fl = 1;
  for (i = 1; i < ld; ++i)
  {
    GEN c = gel(divN, i);
    for (j = 1; j < ld; ++j)
    {
      m = gel(divN, j);
      S = gadd(S, gdiv(gmul(gel(listrm, j), gsqr(ggcd(m, c))), m));
    }
    s = gsigne(S);
    if (s < 0)
      return gerepilecopy(ltop, mkvec4(gen_m1, gen_0, gen_0, can));
    if (s == 0) fl = 0;
  }
  for (i = 1; i < ld; ++i)
  {
    m = gel(divN, i); rm = gel(listrm, i);
    if (!gequal0(rm))
    {
      long j0 = 0;
      Mm = divii(M, m);
      if (!gequal0(modii(N, Mm)))
        return gerepilecopy(ltop, mkvec4(stoi(fl), M, T, can));
      for (j = 1; j < ld; ++j)
        if (gequal(Mm, gel(divN, j))) {j0 = j; break;}
      if (!gequal(rm, gel(listrm, j0)))
        return gerepilecopy(ltop, mkvec4(stoi(fl), M, T, can));
    }
  }
  return gerepilecopy(ltop, mkvec4(stoi(fl + 2), M, T, can));
}

GEN
lfunetaquo(GEN mateta)
{
  pari_sp ltop = avma;
  GEN p1, Ldata;
  long code;
  p1 = etaquotype(mateta);
  code = itos(gel(p1, 1));
  if (code <= 1)
    pari_err(e_MISC, "incorrect eta quotient in lfunetaquo");
  if (code == 2)
    pari_err(e_MISC, "noncuspidal eta quotient not yet implemented");
  Ldata = mkvecn(6, mkvec2(mkvecsmall(t_LFUN_ETA), gel(p1, 4)), gen_0, mkvec2(gen_0, gen_1), subis(gel(p1, 3), 1), gel(p1, 2), gen_1);
  return gerepilecopy(ltop, Ldata);
}

