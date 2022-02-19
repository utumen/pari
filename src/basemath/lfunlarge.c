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
   five different programs for L(chi, s):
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

   For all programs except "EM", adding "AB" (for abort) such as "RSAB"
   returns an error if the program does not work, otherwise the driver
   program tries another program, usually lfun itself or "EM".

   In addition, this file provides the program zetahurwitzlarge(s, x)
   designed to be used when |Im(s)| is large, and much faster than
   zetahurwitz in that case.
*/

/*****************************************************************/
/*                      Character programs                       */
/*****************************************************************/

/* A character can be given in the following formats:
   -- omitted or 0: special to zetaRS.
   -- a t_INT: assumed to be a discriminant.
   -- a t_INTMOD: a conrey character.
   -- a pair [G,chi] or [bnr,chi]. */

static long
mymodulus(GEN C)
{ return (!C || gequal0(C)) ? 1 : itos(ldata_get_conductor(lfuncreate(C))); }

/* different fron the one in dirichlet.c.
   for now 5th component placeholder, not used. */
static GEN
mycharinit(GEN C, long prec)
{
  GEN L, gv, VC, gm, e, ro = gen_1;
  long m;
  if (!C || gequal0(C)) return mkvec5(mkvec(gen_1), gen_0, gen_1, stoi(prec), gen_1);
  L = lfuncreate(C);
  gv = ldata_get_gammavec(L);
  if (lg(gv) != 2) pari_err_TYPE("lfunlarge", C);
  gm = ldata_get_conductor(L); e = gel(gv, 1); m = itou(gm);
  if (typ(C) != t_INT) ro = gel(lfunrootres(L, prec2nbits(prec)), 3);
  if (m <= 1000000L) VC = lfunan(L, m, prec);
  else
  {
    GEN Gchi = znchar(C), G = gel(Gchi, 1), chi = gel(Gchi, 2);
    GEN o = charorder0(G, chi), z = gexp(gdiv(PiI2(prec), o), prec);
    VC = mkvec4(gen_0, G, chi, mkvec2(z, o));
  }
  return mkvec5(VC, e, ro, stoi(prec), gen_1);
}

static int
islong(GEN VC) { return gel(VC, 1) == gen_0; }

static int
islongall(GEN VCALL) { return gmael(VCALL, 1, 1) == gen_0; }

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

static long
islistchars(GEN C)
{
  long lC;
  return typ(C) == t_VEC && (lC = lg(C)) >= 3 && typ(gel(C, 1)) == t_INFINITY ? lC : 0;
}

static GEN
mycharvecinit(GEN C, long *ptisscal, long prec)
{
  GEN L, LVC, CR, LE, LRO, LGA;
  long m, i, j, lC;
  if (!C || gequal0(C)) return mkvec5(mkvec(gen_1), gen_0, gen_1, stoi(prec), gen_1);
  if (!(lC = islistchars(C)))
  {
    CR = mylfuncreate(C, prec); lC = 3; *ptisscal = 1;
    L = mkvec(gel(CR, 1)); LE = mkvec(gel(CR, 2)); LRO = mkvec(gel(CR, 3));
    LGA = mkvec(gel(CR, 5)); m = itou(gel(CR, 4));
  }
  else
  {
    *ptisscal = 0; m = 1;
    L = cgetg(lC - 1, t_VEC); LE = cgetg(lC - 1, t_VEC);
    LRO = cgetg(lC - 1, t_VEC); LGA = cgetg(lC - 1, t_VEC);
    for (i = 1; i < lC - 1; i++)
    {
      GEN tmp = gel(C, i + 1);
      if (gequal0(tmp)) tmp = gen_1;
      CR = mylfuncreate(tmp, prec);
      gel(L, i) = gel(CR, 1); gel(LE, i) = gel(CR, 2);
      gel(LRO, i) = gel(CR, 3); gel(LGA, i) = gel(CR, 5);
      m = clcm(m, itou(gel(CR, 4)));
    }
  }
  for (i = 1; i < lC - 1; i++) gel(L, i) = lfunan(gel(L, i), m, prec);
  LVC = cgetg(m + 1, t_VEC);
  for (j = 1; j <= m; j++)
  {
    GEN tmp = cgetg(lC - 1, t_VEC);
    for (i = 1; i < lC - 1; i++) gel(tmp, i) = gmael(L, i, j);
    gel(LVC, j) = tmp;
  }
  return mkvec5(LVC, LE, LRO, stoi(prec), LGA);
}

static GEN
myzncharconj(GEN CHI)
{
  long tc = 0, LC;
  GEN chi, G;
  if (!CHI) return CHI; else tc = typ(CHI);
  if (lC = islistchars(CHI))
  {
    GEN R = cgetg(lC - 1, t_VEC);
    long i;
    for (i = 1; i < lC - 1; i++) gel(R, i) = myzncharconj(gel(CHI, i + 1));
    return R;
  }
  switch(tc)
  {
    case t_INT: return CHI;
    case t_INTMOD: return ginv(CHI);
    case t_VEC: case t_COL:
      if (lg(CHI) != 3) break;
      G = gel(CHI, 1); chi = gel(CHI, 2);
      return charconj(G, chi);
    default: break;
  }
  pari_err_TYPE("myzncharconj", CHI);
  return NULL; /*LCOV_EXCL_LINE*/
}

static GEN
get_chivec(GEN VCALL) { return gel(VCALL, 1); }

static GEN
get_rootno(GEN VCALL) { return gel(VCALL, 3); }

static GEN
get_gaussvec(GEN VCALL) { return gel(VCALL, 5); }

static long
get_signature(GEN VCALL) { return itos(gel(VCALL, 2)); }

static GEN
get_sigvec(GEN VCALL) { return gel(VCALL, 2); }

static long
get_modulus(GEN VC)
{ return islong(VC) ? itos(znstar_get_N(gel(VC, 2))) : lg(VC) - 1; }

static long
get_modulusall(GEN VCALL) { return get_modulus(gel(VCALL, 1)); }

static long
get_prec(GEN VCALL) { return itos(gel(VCALL, 4)); }

static GEN
get_gauss(GEN VCALL)
{
  GEN ro = get_rootno(VCALL);
  ro = gmul(ro, gsqrt(utoipos(get_modulusall(VCALL)), get_prec(VCALL)));
  return get_signature(VCALL) ? mulcxI(ro) : ro;
}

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
myinitconj(GEN VCALL)
{
  GEN CONJ;
  if (islongall(VCALL))
  {
    GEN VC = get_chivec(VCALL), G = gel(VC, 2), chi = gel(VC, 3);
    CONJ = cgetg(6, t_VEC);
    gel(CONJ, 1) = mkvec4(gen_0, G, charconj(G, chi), gel(VC, 4));
    gel(CONJ, 2) = gel(VCALL, 2); gel(CONJ, 4) = gel(VCALL, 4);
    gel(CONJ, 3) = gconj(gel(VCALL, 3)); gel(CONJ, 5) = gconj(gel(VCALL, 5));
  }
  else CONJ = gconj(VCALL);
  gel(CONJ, 5) = gnegvec(gel(CONJ, 2), gel(CONJ, 5));
  return CONJ;
}

static GEN
mycall(GEN VC, long n)
{
  GEN tmp;
  if (islong(VC))
    tmp = chareval(gel(VC, 2), gel(VC, 3), utoipos(n), gel(VC, 4));
  else { long N = lg(VC) - 1; tmp = gel(VC, (n - 1) % N + 1); }
  return gequal0(tmp) ? NULL : tmp;
}

/*****************************************************************/
/*                   Euler--MacLaurin algorithm                  */
/*****************************************************************/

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
  return mkvecsmall3(N, k, nbits2prec(bitprec));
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
  return gmul(gpow(Nx, a, prec), S2);
}

GEN
_hurwitzS2_worker(GEN gr, GEN s, GEN Nkprec, GEN VC)
{
  long r = itos(gr), F;
  GEN c = mycall(VC, r);
  if (!c) return gen_0;
  F = get_modulus(VC);
  return gmul(c, zetahurwitzS2(s, sstoQ(r, F), Nkprec));
}

static GEN
lfunEM_i(GEN C, GEN VCALL, GEN s, long bitprec)
{
  GEN Nkprec, S2, S1, a = gneg(s), VC = get_chivec(VCALL), gF;
  long prec, F = get_modulus(VC);
  gF = utoipos(F); bitprec += 32;
  Nkprec = zetahurwitzinit(s, bitprec); prec = Nkprec[3];
  S2 = parsum(gen_1, gF, strtoclosure("_hurwitzS2_worker", 3, s, Nkprec, VC));
  if (C && gequal0(C)) C = NULL;
  S1 = gel(dirpowerssumfun(C, F * Nkprec[1], a, 0, prec), 1);
  return gsub(S1, gmul(gpow(gF, a, prec), S2));
}

GEN
zetahurwitztest(GEN s, GEN x, long bitprec)
{
  pari_sp ltop = avma;
  GEN Nkprec = zetahurwitzinit(s, bitprec + 32);
  return gerepileupto(ltop, zetahurwitzS2(s, x, Nkprec));
}

GEN
lfunEM(GEN C, GEN s, long bitprec)
{
  pari_sp ltop = avma;
  GEN VCALL = mycharinit(C, nbits2prec(bitprec + 32));
  return gerepileupto(ltop, lfunEM_i(C, VCALL, s, bitprec));
}

static GEN
lfunvecEM_i(GEN C, GEN VCALL, GEN s, long isscal, long bitprec)
{
  GEN Nkprec, S2, S1, a = gneg(s), VC = get_chivec(VCALL), gF;
  long prec, F = get_modulus(VC);
  gF = utoipos(F); bitprec += 32;
  Nkprec = zetahurwitzinit(s, bitprec); prec = Nkprec[3];
  S2 = parsum(gen_1, gF, strtoclosure("_hurwitzS2_worker", 3, s, Nkprec, VC));
  if (isscal) S2 = gel(S2, 1);
  if (C && gequal0(C)) C = NULL;
  S1 = gel(dirpowerssumfun(C, F * Nkprec[1], a, 0, prec), 1);
  return gsub(S1, gmul(gpow(gF, a, prec), S2));
}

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
  for (i = 1; i <= 2; i++) x = (a*(log(x)-1)+b)/(1-a/x);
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
  long m;
  if (get_modulus(VC) == 1) return gmul(un, vecsum(V));
  S = gmul(un, gel(V, 1));
  for (m = 2; m < lg(V); m++)
  {
    GEN c = mycall(VC, m);
    if (c) S = gadd(S, gmul(c, gel(V, m)));
  }
  return S;
}

static GEN
vecsumchi2(GEN MV, GEN VC, long M0, long w)
{
  GEN S = gmul(mycall(VC, 1), gmael(MV, 1, w + 1));
  long m;
  for (m = 2; m <= M0; m++)
  {
    GEN c = mycall(VC, m);
    if (c) S = gadd(S, gmul(c, gmael(MV, m, w + 1)));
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
zetafastE1_ii(GEN VCALL, GEN s, GEN data, long par, long vec, long bit)
{
  GEN VCE, S, MVE, Z, tmp, G, VC = get_chivec(VCALL);
  long v = data[1], N = data[2], M0 = data[3], q = get_modulus(VC);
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
  if (vec) return gdivvec(gmul(G, S), get_gaussvec(VCALL));
  else return gdiv(gmul(G, S), get_gauss(VCALL));
}

static GEN
zetafastE1_i(GEN VCALL, GEN s, GEN data, long par, long bit)
{ return zetafastE1_ii(VCALL, s, data, par, 0, bit); }

static GEN
zetafastvecE1_i(GEN VCALL, GEN s, GEN data, long par, long bit)
{ return zetafastE1_ii(VCALL, s, data, par, 1, bit); }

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
  GEN tmp = gel(VC, 1);
  if (typ(tmp) == t_VEC) return lg(tmp);
  return 0;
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
zetafast_ii(GEN C, GEN VCALL, GEN s, long par, long abort, long bit)
{
  GEN data, T = imag_i(s), S, VC = get_chivec(VCALL);
  GEN VCCONJALL = myinitconj(VCALL);
  long v, prec = nbits2prec(bit), q = get_modulus(VC);
  data = zetafastdata(q, gmax(T, stoi(100)), bit);
  v = data[1];
  if (gcmpgs(T, 3*v) < 0)
  {
    if (abort) return NULL;
    if (DEBUGLEVEL)
      pari_warn(warner, "Im(s) too small for zetafast, using EM instead");
    return lfunEM_i(C, VCALL, s, bit);
  }
  bit += 32;
  s = bitprecision0(s, bit);
  S = gadd(zetafastQ(VC, s, data, bit), zetafastE1_i(VCCONJALL, gsubgs(s, 1), data, par, bit));
  if (q == 1) S = gsub(S, zetafastG(gsubsg(1, s), data, bit));
  return gprec_w(S, prec);
}

static GEN
zetafast_i(GEN C, GEN VCALL, GEN s, long abort, long bit)
{ return zetafast_ii(C, VCALL, s, 1, abort, bit); }

GEN
zetafast(GEN C, GEN s, long bit)
{
  pari_sp ltop = avma;
  GEN VCALL = mycharinit(C, nbits2prec(bit)), R;
  R = zetafast_i(C, VCALL, s, 1, bit);
  if (!R) pari_err(e_MISC, "zetafast fails");
  return gerepilecopy(ltop, R);
}

static GEN
zetafastnew_i(GEN C, GEN VCALL, GEN s, long abort, long bit)
{ return zetafast_ii(C, VCALL, s, 0, abort, bit); }

GEN
zetafastnew(GEN C, GEN s, long bit)
{
  pari_sp ltop = avma;
  GEN VCALL = mycharinit(C, nbits2prec(bit)), R;
  R = zetafastnew_i(C, VCALL, s, 1, bit);
  if (!R) pari_err(e_MISC, "zetafastnew fails");
  return gerepilecopy(ltop, R);
}

static GEN
zetafastvec_ii(GEN C, GEN VCALL, GEN s, long par, long abort, long isscal, long bit)
{
  GEN data, T = imag_i(s), S, VC = get_chivec(VCALL);
  GEN VCCONJALL = myinitconj(VCALL);
  long v, prec, q = get_modulus(VC);
  bit += gexpo(stoi(q)); prec = nbits2prec(bit);
  data = zetafastdata(q, gmax(T, stoi(100)), bit);
  v = data[1];
  if (gcmpgs(T, 3*v) < 0)
  {
    if (abort) return NULL;
    if (DEBUGLEVEL)
      pari_warn(warner, "Im(s) too small for zetafast, using EM instead");
    return lfunvecEM_i(C, VCALL, s, isscal, bit);
  }
  bit += 32;
  s = bitprecision0(s, bit);
  S = gadd(zetafastQ(VC, s, data, bit), zetafastvecE1_i(VCCONJALL, gsubgs(s, 1), data, par, bit));
  if (isscal && typ(S) == t_VEC) S = gel(S, 1);
  if (q == 1) S = gsub(S, zetafastG(gsubsg(1, s), data, bit));
  return gprec_w(S, prec);
}

static GEN
zetafastvec_i(GEN C, GEN VCALL, GEN s, long abort, long isscal, long bit)
{ return zetafastvec_ii(C, VCALL, s, 1, abort, isscal, bit); }

static GEN
zetafastvecnew_i(GEN C, GEN VCALL, GEN s, long abort, long isscal, long bit)
{ return zetafastvec_ii(C, VCALL, s, 0, abort, isscal, bit); }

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
  return 3 + itos(gceil(gmulsg(2, Solvemulneglog(A, gsub(E, gdivgs(gadd(A, ghalf), 2))))));
}

static GEN
GetC(long K, GEN T, long bitprec)
{
  GEN V, W, W1, W2, VE, E, C, c1, c2;
  long M, j, n, prec;

  M = ((2 * bitprec + 160) * K) / bitprec;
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
    gel(D, k + 1) = Ds;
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

/* s and 1 - conj(s) */
static GEN
RiemannSiegel(GEN s, long bitprec)
{
  GEN sig = real_i(s), T = imag_i(s), F, D1, D2 = gen_0;
  GEN S1, S2 = gen_0, a, CW, C, W, p, v, b, P, U;
  long K = FindK(sig, T, bitprec), N, prec, lv, n, j, fl;
  double ls = 2*M_LN2/log(gtodouble(T)/(2*M_PI));
  long lim = maxss(3, 1 + (long)ceil(ls*bitprec));

  if (DEBUGLEVEL) pari_printf("K = %ld\n", K);
  bitprec += 32 + (long)ceil(lim*log(lim)); prec = nbits2prec(bitprec);
  T = gprec_w(T, prec);
  a = gsqrt(gdiv(T, Pi2n(1, prec)), prec); N = itos(gfloor(a));
  if (DEBUGLEVEL) gettime();
  CW = GetC(K, T, bitprec); C = gel(CW, 1); W = gel(CW, 2);
  if (DEBUGLEVEL) pari_printf("time CW = %ld\n", gettime());
  p = gsubsg(1, gmul2n(gsubgs(a, N), 1));
  v = gpowers(gsqr(p), lg(C) - 2); lv = lg(v);
  for (n = 1; n < lv; n++) gel(v, n) = gmul(gel(v, n), gel(C, n));
  P = gpowers(ginv(p), 3 * K);
  F = cgetg(3 * K + 2, t_VEC);
  for (j = 1; j <= 3 * K + 1; j++)
  {
    if (j != 1)
      for (n = 1; n < lv; n++) gel(v, n) = gmulsg(2 * n - j, gel(v, n));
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
  return gadd(dirpowerssumfun(NULL, N, gneg(s), 1, prec), mkvec2(S1, S2));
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
mygaussRS(GEN VC, long k, GEN vm, long prec)
{
  GEN R = gen_0;
  long m = get_modulus(VC), m16 = m << 4, n, m8 = m&7;
  if (m8 == 4 && ((k & 3) == 0)) return gen_0;
  if (m8 == 0)
  {
    long m32, k8;
    if ((k & 3) == 2) return gen_0;
    m32 = (m >> 3) & 3; k8 = k & 7;
    if ((m32 == 3 && k8 == 0) || (m32 == 1 && k8 == 4)) return gen_0;
  }
  for (n = 1; n <= m; n++)
  {
    GEN g = mycall(VC, n);
    if (g)
    {
      GEN tmp = gel(vm, smodss(n*(n-k)<<3, m16) + 1);
      R = gadd(R, gmul(g, tmp));
    }
  }
  R = gmul(gel(vm, (k*k) % m16 + 1), R);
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
  long m = get_modulus(VC), kinit = KP[1], j = itos(gj), prec = KP[2];
  long k = kinit + 2*j - 2;
  g = mygaussRS(VC, k, vm, prec);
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
RiemannSiegelgen_i(GEN C, GEN VC, GEN s, long isscal, long bitprec)
{
  GEN sig = real_i(s), t, a, u, m2pi, S1, T1, T2, F2, F3, pol;
  GEN G, vecpk, scal, veccoher, vsq, vm, zx;
  GEN mtsur2pi, tmp, tmp0, q, veca;
  GEN sN = gen_0, sigN = gen_0, S1N = gen_0, F2N = gen_0;
  GEN GN = gen_0, vecpkN = gen_0, pii2surm, u1, u2;
  long NEWB = bitprec, m = get_modulus(VC), N, lim, kinit, j, extmp, BDEN, ct;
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
    if (gprecision(VC)) VC = get_chivec(mycharinit(C, prec));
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
    T2 = gmul(gdivgs(gen_I(), 8*m), vecsum(parvector(m, strtoclosure("_T2_worker", 4, u, vm, VC, mkvecsmall2(kinit, prec)))));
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
  if (isscal)
    if (typ(S1) == t_VEC) { S1 = gel(S1, 1); S1N = gel(S1N, 1); }
  return gadd(mkvec2(S1, S1N), dirpowerssumfun(C, N, gneg(s), 1, precinit));
}

static GEN
RiemannSiegelgen(GEN C, GEN VC, GEN s, long bitprec)
{ return RiemannSiegelgen_i(C, VC, s, 1, bitprec); }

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

/* C = 0 corresponds to zetaRS. */
/* Assume sig >= 1/2, T >= 0, done by calling program */
static GEN
lfunRS_i(GEN C, GEN VCALL, GEN s, long abort, long bitprec)
{
  long m, e, prec = nbits2prec(bitprec), conj, swi = 0;
  GEN chis, sig, T, R, z1, z2, VC, ro;

  if (!C||gequal0(C))
    return gprec_w(ZetaRiemannSiegel(s, abort, bitprec), prec);
  VC = get_chivec(VCALL); ro = get_rootno(VCALL);
  m = get_modulus(VC); e = get_signature(VCALL);
  sig = real_i(s); T = imag_i(s); conj = gsigne(T) < 0;
  if (gcmpgs(gabs(T, prec), 12 * itos(sqrtint(stoi(m))) * bitprec) < 0)
  {
    if (abort) return NULL;
    if (DEBUGLEVEL)
      pari_warn(warner, "Im(s) too small in lfunRS, using EM instead");
    return lfunEM_i(C, VCALL, s, bitprec);
  }
  if (conj) { s = gconj(s); T = gneg(T); }
  chis = gmul(ro, Getchism(s, m, e, bitprec));
  if (gcmp(sig, ghalf) < 0)
  { s = gsubsg(1, gconj(s)); swi = 1; }
  R = RiemannSiegelgen(C, VC, s, bitprec);
  if (!R) return NULL;
  if (swi) { z1 = gel(R, 2); z2 = gel(R, 1); }
  else { z1 = gel(R, 1); z2 = gel(R, 2); }
  return gadd(z1, gmul(chis, gconj(z2)));
}

GEN
lfunRS(GEN C, GEN s, long abort, long bitprec)
{
  pari_sp ltop = avma;
  GEN VCALL = mycharinit(C, nbits2prec(bitprec));
  GEN R = lfunRS_i(C, VCALL, s, abort, bitprec);
  if (!R) pari_err(e_MISC, "Riemann-Siegel fails");
  return gerepilecopy(ltop, R);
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

GEN lfunveclarge_char(GEN C, GEN s, GEN algo, long bitprec);
GEN
lfunvecEM(GEN C, GEN s, long bitprec)
{ return lfunveclarge_char(C, s, gen_0, bitprec); }
GEN
zetafastvec(GEN C, GEN s, long abort, long bitprec)
{ return lfunveclarge_char(C, s, abort ? gen_m1 : gen_1, bitprec); }
GEN
lfunvecRS(GEN C, GEN s, long abort, long bitprec)
{ return lfunveclarge_char(C, s, abort ? stoi(-2) : gen_2, bitprec); }
GEN
zetafastvecnew(GEN C, GEN s, long abort, long bitprec)
{ return lfunveclarge_char(C, s, abort ? stoi(-3) : stoi(3), bitprec); }

static GEN
lfunvecRS_i(GEN C, GEN VCALL, GEN s, long abort, long isscal, long bitprec)
{
  long m, prec = nbits2prec(bitprec), conj, swi = 0;
  GEN chis, sig, T, R, z1, z2, VC, e, ro;

  if (!C||gequal0(C))
    return gprec_w(ZetaRiemannSiegel(s, abort, bitprec), prec);
  VC = get_chivec(VCALL); ro = get_rootno(VCALL);
  m = get_modulus(VC); e = get_sigvec(VCALL);
  sig = real_i(s); T = imag_i(s); conj = gsigne(T) < 0;
  if (gcmpgs(gabs(T, prec), 12 * itos(sqrtint(stoi(m))) * bitprec) < 0)
  {
    if (abort) return NULL;
    if (DEBUGLEVEL)
      pari_warn(warner, "Im(s) too small in lfunRS, using EM instead");
    return lfunvecEM(C, s, bitprec);
  }
  if (conj) { s = gconj(s); T = gneg(T); }
  chis = gmulvec(ro, Getchismvec(s, m, e, bitprec));
  if (isscal) chis = gel(chis, 1);
  if (gcmp(sig, ghalf) < 0)
  { s = gsubsg(1, gconj(s)); swi = 1; }
  R = RiemannSiegelgen_i(C, VC, s, isscal, bitprec);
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
  \"EM\", \"ZF\", \"ZFN\", or \"RS\"";
  if(!strcmp(g, "EM")) return 0;
  if(!strcmp(g, "ZF")) return 1;
  if(!strcmp(g, "RS") || !strcmp(g, "")) return 2;
  if(!strcmp(g, "ZFN")) return 3;
  if(!strcmp(g, "LF") || !strcmp(g, "LFAB")) return 4;
  if(!strcmp(g, "ZFAB")) return -1;
  if(!strcmp(g, "RSAB")) return -2;
  if(!strcmp(g, "ZFNAB")) return -3;
  pari_err(e_MISC, s, g);
  return 5;/*LCOV_EXCL_LINE*/
}

static int
algonum(GEN algo)
{
  int num = 2;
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
   -algo: same but abort if algo fails.
 */

static GEN
lfunlarge_char_i(GEN C, GEN VCALL, GEN s, GEN algo, long bitprec)
{
  int num = algonum(algo);
  long sgn = num < 0 ? 1 : 0;
  num = labs(num);
  switch(num)
  {
    case 0: return lfunEM_i(C, VCALL, s, bitprec);
    case 1: return zetafast_i(C, VCALL, s, sgn, bitprec);
    case 2: return lfunRS_i(C, VCALL, s, sgn, bitprec);
    case 3: return zetafastnew_i(C, VCALL, s, sgn, bitprec);
    default: num = algotrans("NONE");
      return NULL;/*LCOV_EXCL_LINE*/
  }
  return NULL;/*LCOV_EXCL_LINE*/
}

static int
isnegint(GEN s, long bitprec)
{
  GEN rs = real_i(s), is = imag_i(s);
  long bl = -9*bitprec/10, e;
  if (gexpo(is) > bl) return 0;
  (void)grndtoi(rs, &e);
  return e < bl;
}

static GEN
lfun1(GEN CHI, GEN s, long lam, long bitprec)
{
  if (!CHI||gequal0(CHI)) CHI = gen_1;
  if (lC = islistchars(CHI))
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

static GEN
lfunlarge_char(GEN CHI, GEN s, GEN algo, long bitprec)
{
  pari_sp av = avma;
  GEN sig, tau, z, VCALL;
  long funeq = 0, prec, ts = typ(s);
  long stau, flconj = 0, q, num = algonum(algo);
  if (!is_real_t(ts) && ts != t_COMPLEX)
    pari_err(e_MISC, "Incorrect type in lfunlarge");
  sig = real_i(s); tau = imag_i(s);
  if (gexpo(tau) < 7 && num)
  {
    if (num < 0)
      pari_err(e_MISC, "Im(s) too small for lfunlarge, use lfun instead");
    if (DEBUGLEVEL)
      pari_warn(warner, "Im(s) too small for lfunlarge, using lfun instead");
    return lfun1(CHI, s, 0, bitprec);
  }
  stau = gsigne(tau); if (stau < 0) tau = gneg(tau);
  if (gcmp(sig, ghalf) < 0) { funeq = 1; sig = gsubsg(1, sig); }
  if ((!funeq && stau < 0) || (funeq && stau > 0))
  { CHI = myzncharconj(CHI); flconj = 1; }
  q = mymodulus(CHI); bitprec += gexpo(stoi(q));
  prec = nbits2prec(bitprec);
  VCALL = mycharinit(CHI, prec);
  z = lfunlarge_char_i(CHI, VCALL, mkcomplex(sig, tau), algo, bitprec);
  if (!z) pari_err(e_MISC, "lfunlarge fails");
  if (flconj) z = gconj(z);
  if (funeq)
  {
    long odd = get_signature(VCALL);
    GEN t, S = gmul(Pi2n(-1, prec), gsubgs(s, odd)), gau = get_gauss(VCALL);
    if (flconj)
    { gau = gdivsg(q, gau); if (odd) gau = gneg(gau); }
    if (odd) gau = mulcxI(gneg(gau));
    if (!isnegint(s, bitprec))
      t = gmul2n(gmul(gcos(S, prec), ggamma(s, prec)), 1);
    else
      t = gdiv(mppi(prec), gmul(gsin(gneg(S), prec), ggamma(gsubsg(1, s), prec)));
    t = gdiv(gpow(gdivgs(Pi2n(1, prec), q), s, prec), t);
    z = gmul(gmul(gau, t), z);
  }
  return gerepilecopy(av, z);
}

static GEN
lfunveclarge_char_i(GEN C, GEN VCALL, GEN s, GEN algo, long isscal, long bitprec)
{
  int num = algonum(algo);
  long sgn = num < 0 ? 1 : 0;
  num = labs(num);
  switch(num)
  {
    case 0: return lfunvecEM_i(C, VCALL, s, isscal, bitprec);
    case 1: return zetafastvec_i(C, VCALL, s, sgn, isscal, bitprec);
    case 2: return lfunvecRS_i(C, VCALL, s, sgn, isscal, bitprec);
    case 3: return zetafastvecnew_i(C, VCALL, s, sgn, isscal, bitprec);
    default: num = algotrans("NONE");
      return NULL;/*LCOV_EXCL_LINE*/
  }
  return NULL;/*LCOV_EXCL_LINE*/
}

/* CHI is either a char or a vector of chars of same conductor,
   beginning with oo. */
static GEN
lfunveclargefull_char(GEN CHI, GEN s, GEN algo, long bitprec)
{
  pari_sp av = avma;
  GEN sig, tau, z, VCALL;
  long funeq = 0, prec, ts = typ(s);
  long stau, flconj = 0, q, num = algonum(algo);
  if (!is_real_t(ts) && ts != t_COMPLEX)
    pari_err(e_MISC, "Incorrect type in lfunlarge");
  sig = real_i(s); tau = imag_i(s);
  if (gexpo(tau) < 7 && num)
  {
    if (num < 0)
      pari_err(e_MISC, "Im(s) too small for lfunlarge, use lfun instead");
    if (DEBUGLEVEL)
      pari_warn(warner, "Im(s) too small for lfunlarge, using lfun instead");
    return lfun1(CHI, s, 0, bitprec);
  }
  stau = gsigne(tau); if (stau < 0) tau = gneg(tau);
  if (gcmp(sig, ghalf) < 0) { funeq = 1; sig = gsubsg(1, sig); }
  if ((!funeq && stau < 0) || (funeq && stau > 0))
  { CHI = myzncharconj(CHI); flconj = 1; }
  q = mymodulus(CHI); bitprec += gexpo(stoi(q));
  prec = nbits2prec(bitprec);
  VCALL = mycharvecinit(CHI, &isscal, prec);
  z = lfunveclarge_char_i(CHI, VCALL, mkcomplex(sig, tau), algo, isscal, bitprec);
  if (!z) pari_err(e_MISC, "lfunlarge fails");
  if (isscal && typ(z) == t_VEC) z = gel(z, 1);
  if (flconj) z = gconj(z);
  if (funeq)
  {
    GEN odd = get_sigvec(VCALL); /* continue here */
    GEN t, S = gmul(Pi2n(-1, prec), gsubgs(s, odd)), gau = get_gaussvec(VCALL);
    if (flconj)
    { gau = gdivsg(q, gau); if (odd) gau = gneg(gau); }
    if (odd) gau = mulcxI(gneg(gau));
    if (!isnegint(s, bitprec))
      t = gmul2n(gmul(gcos(S, prec), ggamma(s, prec)), 1);
    else
      t = gdiv(mppi(prec), gmul(gsin(gneg(S), prec), ggamma(gsubsg(1, s), prec)));
    t = gdiv(gpow(gdivgs(Pi2n(1, prec), q), s, prec), t);
    z = gmul(gmul(gau, t), z);
  }
  return gerepilecopy(av, z);
}

GEN
lfunveclarge_char(GEN C, GEN s, GEN algo, long bitprec)
{
  pari_sp ltop = avma;
  long isscal = 0;
  GEN VCALL = mycharvecinit(C, &isscal, nbits2prec(bitprec));
  GEN R = lfunveclarge_char_i(C, VCALL, s, algo, isscal, bitprec);
  if (!R) pari_err(e_MISC, "lfunlarge algorithm fails");
  if (isscal && typ(R) == t_VEC) R = gel(R, 1);
  return gerepilecopy(ltop, R);
}

/* if sort set, sort according to finite part of conductor */
static GEN
lfungetchars(GEN pol, long sort)
{
  GEN LC0, LC, LCALL, LS;
  GEN bnfy, condall, bnr;
  long i, lc, ls;
  if (gequal0(pol) || poldegree(pol, -1) == 1) return mkvec(gen_0);
  bnfy = Buchall(pol_x(1), 0, LOWDEFAULTPREC);
  if (!rnfisabelian(bnfy, pol))
    pari_err_IMPL("lfunlarge for non-abelian number fields");
  condall = rnfconductor(bnfy, pol); bnr = gel(condall, 2);
  LC0 = bnrchar(bnr, gel(condall, 3), NULL); lc = lg(LC0);
  LC = cgetg(lc, t_VEC);
  if (!sort)
  {
    for (i = 1; i < lc; i++)
    {
      GEN chi = gel(LC0, i);
      gel(LC, i) = gequal0(chi) ? gen_0 : mkvec2(bnr, chi);
    }
    return LC;
  }
  for (i = 1; i < lc; i++)
  {
    GEN chi = gel(LC0, i), cond = bnrconductor(bnr, chi, 0);
    gel(LC, i) = gcoeff(gel(cond, 1), 1, 1);
  }
  LS = gtoset(LC); ls = lg(LS); LCALL = cgetg(ls, t_VEC);
  for (i = 1; i < ls; i++)
  {
    GEN gm = gel(LS, i), Vi = cgetg(lc, t_VEC);
    long ct = 1, j;
    for (j = 1; j < lc; j++)
      if (gequal(gel(LC, j), gm))
      { gel(Vi, ct++) = gequal1(gm) ? gen_0 : mkvec2(bnr, gel(LC0, j)); }
    setlg(Vi, ct); gel(LCALL, i) = Vi;
  }
  return LCALL;
}

static GEN
lfunlarge_pol(GEN pol, GEN s, GEN algo, long bitprec)
{
  pari_sp ltop = avma;
  GEN LC = lfungetchars(pol, 0), S = gen_1;
  long i;
  for (i = 1; i < lg(LC); i++)
    S = gmul(S, lfunlarge_char(gel(LC, i), s, algo, bitprec));
  return gerepileupto(ltop, S);
}

GEN
lfunpolEM(GEN pol, GEN s, long bit)
{
  pari_sp ltop = avma;
  GEN LVC = concat(mkvec(mkoo()), lfungetchars(pol, 0));
  return gerepileupto(ltop, vecprod(lfunvecEM(LVC, s, bit)));
}

static GEN
lfunpolZFRS_i(GEN pol, GEN s, long par, long abort, long bit)
{
  pari_sp ltop = avma;
  GEN LCALL = lfungetchars(pol, 1), S = gen_1;
  long ls = lg(LCALL), i;
  for (i = 1; i < ls; i++)
  {
    GEN Vi = gel(LCALL, i), tmp;
    long lvi = lg(Vi);
    if (lvi == 2) Vi = gel(Vi, 1);
    else Vi = concat(mkvec(mkoo()), Vi);
    if (par == 0) tmp = zetafastvecnew(Vi, s, abort, bit);
    else if (par == 1) tmp = zetafastvec(Vi, s, abort, bit);
    else tmp = lfunvecRS(Vi, s, abort, bit);
    if (lvi > 2) tmp = vecprod(tmp);
    S = gmul(S, tmp);
  }
  return gerepileupto(ltop, S);
}

GEN
lfunpolZF(GEN pol, GEN s, long abort, long bit)
{ return lfunpolZFRS_i(pol, s, 1, abort, bit); }

GEN
lfunpolZFN(GEN pol, GEN s, long abort, long bit)
{ return lfunpolZFRS_i(pol, s, 0, abort, bit); }

GEN
lfunpolRS(GEN pol, GEN s, long abort, long bit)
{ return lfunpolZFRS_i(pol, s, -1, abort, bit); }

/* 0: char, 1: pol, -1: else */
static int
lfungettype(GEN CHI)
{
  GEN CHI2 = CHI && !gequal0(CHI) ? CHI : gen_1;
  long t = ldata_get_type(lfuncreate(CHI2));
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

GEN
lfunlarge(GEN CHI, GEN s, GEN algo, long bitprec)
{
  int t;
  if (algonum(algo) == 4) return lfun1(CHI, s, 0, bitprec);
  t = lfungettype(CHI);
  if (!t) return lfunlarge_char(CHI, s, algo, bitprec);
  else if (t == 1) return lfunlarge_pol(CHI, s, algo, bitprec);
  else pari_err_IMPL("lfunlarge for general L-functions");
  return NULL; /*LCOV_EXCL_LINE*/
}

/********************************************************************/
/*                         Utility Functions                        */
/********************************************************************/

static GEN
lfunlambdalarge_char(GEN CHI, GEN s, GEN algo, long bitprec)
{
  pari_sp ltop = avma;
  GEN G, z, R;
  long odd, q, prec = nbits2prec(bitprec);
  if (!CHI || gcmp0(CHI)) { q = 1; odd = 0; }
  else
  {
    CHI = znchar(CHI); G = gel(CHI, 1); odd = zncharisodd(G, gel(CHI, 2));
    q = itou(znstar_get_N(G));
  }
  z = lfunlarge_char(CHI, s, algo, bitprec);
  s = gmul2n(gaddgs(s, odd), -1);
  R = gmul(gpow(gdivsg(q, mppi(prec)), s, prec), ggamma(s, prec));
  if (odd) R = gdiv(R, gsqrt(stoi(q), prec));
  return gerepileupto(ltop, gmul(R, z));
}

static GEN
lfunlambdalarge_pol(GEN pol, GEN s, GEN algo, long bitprec)
{
  pari_sp ltop = avma;
  GEN LC = lfungetchars(pol, 0), S = gen_1;
  long i;
  for (i = 1; i < lg(LC); i++)
    S = gmul(S, lfunlambdalarge_char(gel(LC, i), s, algo, bitprec));
  return gerepileupto(ltop, S);
}

GEN
lfunlambdalarge(GEN CHI, GEN s, GEN algo, long bitprec)
{
  int t;
  if (algonum(algo) == 4) return lfun1(CHI, s, 1, bitprec);
  t = lfungettype(CHI);
  if (!t) return lfunlambdalarge_char(CHI, s, algo, bitprec);
  else if (t == 1) return lfunlambdalarge_pol(CHI, s, algo, bitprec);
  else pari_err_IMPL("lfunlambdalarge for general L-functions");
  return NULL; /*LCOV_EXCL_LINE*/
}

static GEN
lfunhardylarge_char(GEN CHI, GEN tau, GEN algo, long bitprec)
{
  pari_sp ltop = avma;
  long prec, e;
  GEN s, tmp0, tmp1, tmp2, E, pi, L, VCALL;
  if (!gequal0(imag_i(tau)))
    pari_err_DOMAIN("lfunhardylarge", "Im(tau)", "!=", gen_0, tau);
  if (gsigne(tau) < 0)
  { tau = gneg(tau); CHI = myzncharconj(CHI); }
  if (gcmpgs(tau, 10) <= 0)
    return lfunhardy(CHI && !gequal0(CHI) ? CHI : gen_1, tau, bitprec);
  prec = nbits2prec(bitprec + gexpo(tau) + 32); pi = mppi(prec);
  VCALL = mycharinit(CHI, prec);
  s = mkcomplex(ghalf, tau);
  e = get_signature(VCALL); E = gmul2n(gsubsg(e, ghalf), -2);
  tmp1 = gmul(gmul2n(s, -1), glog(gdivsg(get_modulusall(VCALL), pi), prec));
  tmp1 = gadd(tmp1, glngamma(gmul2n(gaddsg(e, s), -1), prec));
  tmp0 = gmul(gmul2n(tau, -1), gatan(gmul2n(tau, 1), prec));
  tmp0 = gexp(gsub(gadd(tmp0, real_i(tmp1)), gmul(E, glog(gnorm(s), prec))), prec);
  L = lfunlarge_char_i(CHI, VCALL, s, algo, bitprec);
  if (!L) pari_err(e_MISC, "lfunlarge fails");
  tmp2 = real_i(gdiv(gmul(gexp(mkcomplex(gen_0, imag_i(tmp1)), prec), L), gsqrt(get_rootno(VCALL), prec)));
  if (e) tmp2 = gdiv(tmp2, gsqrt(mppi(prec), prec));
  return gerepileupto(ltop, gmul(tmp0, tmp2));
}

static GEN
lfunhardylarge_pol(GEN pol, GEN s, GEN algo, long bitprec)
{
  pari_sp ltop = avma;
  GEN LC = lfungetchars(pol, 0), S = gen_1;
  long i;
  for (i = 1; i < lg(LC); i++)
    S = gmul(S, lfunhardylarge_char(gel(LC, i), s, algo, bitprec));
  return gerepileupto(ltop, S);
}

GEN
lfunhardylarge(GEN CHI, GEN s, GEN algo, long bitprec)
{
  int t;
  if (algonum(algo) == 4) return lfun1(CHI, s, 2, bitprec);
  t = lfungettype(CHI);
  if (!t) return lfunhardylarge_char(CHI, s, algo, bitprec);
  else if (t == 1) return lfunhardylarge_pol(CHI, s, algo, bitprec);
  else pari_err_IMPL("lfunhardylarge for general L-functions");
  return NULL; /*LCOV_EXCL_LINE*/
}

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
  return gel(dirpowerssumfun(D, N, sn, 0, prec), 1);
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
