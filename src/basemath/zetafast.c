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
/*                      Zetafast for L(chi,s)                    */
/*                   Algorithms of Kurt Fischer                  */
/*****************************************************************/

static GEN
get_vchi(GEN data) { GEN v = gel(data,2); return lg(v) == 1? NULL: v; }
static GEN
get_vchiconj(GEN data)
{
  GEN v = get_vchi(data);
  return v? mkvec3(gel(v,1), gel(v,2), conj_i(gel(v,3))): NULL;
}
static long
get_modulus(GEN data) { GEN v = get_vchi(data); return v? itou(gel(v,1)): 1; }

static GEN
mkvchi(GEN G, GEN chi, long prec)
{
  GEN v, chin = znconrey_normalized(G,chi), q = znstar_get_N(G);
  long ord = itou(gel(chin,1));
  if (ord > 2 || cmpiu(q, 1000000) < 0)
    v = ncharvecexpo(G, chin);
  else
    v = zncharisodd(G,chi)? negi(q): q;
  return mkvec3(q, v, grootsof1(ord, prec));
}
/* chi(n), chi mod q > 1 */
static GEN
chi_eval(GEN vchi, long n)
{
  GEN z, v = gel(vchi, 2);
  long q;
  if (typ(v) == t_INT)
  {
    long s = kroiu(gel(vchi,1), n);
    if (!s) return NULL;
    return s == 1? gen_1: gen_m1;
  }
  q = itou(gel(vchi,1));
  if (n > q) { n %= q; if (!n) return NULL; }
   if (v[n] < 0) return NULL;
  z = gel(vchi, 3); return gel(z, v[n]+1);
}

static const double la = 3.5;
struct z_v { double u, RHS, tau, sig, B; ulong q; };
static double
get_r1(double x, ulong q, double tau, double B)
{
  return log(q * sqrt(x*x + tau*tau) / (2 * M_PI * x))
         + (tau * (M_PI/2 - atan(tau / x)) + B) / x;
}
static double
r1(struct z_v *S, double x) { return get_r1(x, S->q, S->tau, S->B); }
/* sig >= 1 */
static GEN
aux_v(void *E, GEN gx)
{
  struct z_v *S = (struct z_v*)E;
  double x = gtodouble(gx);
  return dbltor(S->u * x + (0.5 + S->sig) * log(x) - S->RHS);
}
/* sig < 1 */
static GEN
aux_v2(void *E, GEN gx)
{
  struct z_v *S = (struct z_v*)E;
  double x = gtodouble(gx);
  return dbltor(S->u * x + (1 + S->sig / 2) * log(x)
                         - (1 - S->sig) / 2 * (log(10/la) + r1(S,x)) - S->RHS);
}
/* assume tau >= 0 */
static GEN
mkdatachi(GEN CHI, GEN s, long bit)
{
  GEN sig = real_i(s), tau = imag_i(s), G = NULL, chi = NULL, vchi, g;
  long prec = nbits2prec(bit + 32), v, N, lav, q;
  const double B = bit * M_LN2, logla = log(la);
  double ex, M, dtau = gtodouble(tau), dsig = gtodouble(sig);
  struct z_v S;

  if (!CHI) q = 1;
  else
  {
    GEN F;
    CHI = znchar(CHI); G = gel(CHI,1); chi = gel(CHI,2);
    F = znconreyconductor(G, chi, &chi);
    if (typ(F) != t_INT) G = znstar0(F,1);
    CHI = mkvec2(G, chi);
    q = itou(znstar_get_N(G));
  }
  if (q == 1) { vchi = cgetg(1,t_VEC); g = G = CHI = gen_1; }
  else
  {
    vchi = mkvchi(G, chi, prec);
    g = znchargauss(G, chi, NULL, bit + 32);
    if (zncharisodd(G, chi)) g = gneg(g);
  }
  if (dtau < 1) dtau = 1;
  S.RHS = B - (1 + dsig) * logla;
  S.u = la - 1 - logla;
  S.q = q;
  S.tau = dtau;
  S.sig = dsig;
  S.B = B;
  v = itou(gceil(zbrent((void*)&S, dsig >= 1? aux_v: aux_v2,
                        gen_2, dbltor(B*2 / S.u), LOWDEFAULTPREC)));
  ex = exp(r1(&S ,v) / 2);
  N = ceil(sqrt(10 / (la * v)) * ex); if (N < 1) N = 1.;
  M = ceil(ex * ex / N);
  lav = ceil(la * v);
  if (DEBUGLEVEL) err_printf("[v, N, lavN] = [%ld, %ld, %ld]\n",v,N,lav*N);
  return mkvec4(mkvecsmall4(lav, v, N, M), vchi, g,
                mkvec3(CHI, tau, utoi(bit)));
}

static GEN
Emu(long mu, GEN s, GEN data, long prec)
{
  pari_sp av;
  GEN vs = gel(data, 1), vchiconj = get_vchiconj(data), gau = gel(data, 3);
  GEN in, sm1, smm1, S, tmp, bin, VE, VV, V0;
  long v = vs[2], N = vs[3], M = vs[4], q = get_modulus(data), m, w;

  in = mulcxI(divru(mulur(2*N, mppi(prec)), q));
  if (mu == -1)
  {
    double tau = gtodouble(imag_i(s)), tauv = tau / v;
    double e, m, nu = q / (2* M_PI * N);
    in = gneg(in);
    m = M * exp(-M_PI/2 * tauv);
    e = M_PI/2 - nu / m;
    if (e > 0) m *= exp(-e * tauv);
    M = ceil(m);
  }
  sm1 = gsubgs(s, 1); smm1 = gneg(sm1);
  V0 = cgetg(M + 1, t_VEC);
  for (m = 1; m <= M; m++) gel(V0, m) = ginv(gsubsg(1, gmulsg(m, in)));
  av = avma; S = gen_0; bin = gen_1;
  VE = cgetg(M + 1, t_VEC);
  for (m = 1; m <= M; m++) gel(VE, m) = gpow(gel(V0, m), smm1, prec);
  for (w = 1; w <= v; w++)
  {
    GEN t;
    if (!vchiconj) t = vecsum(VE);
    else
      for (t = gen_0, m = 1; m <= M; m++)
      {
        GEN z = chi_eval(vchiconj, m);
        if (z) t = gadd(t, gmul(z, gel(VE, m)));
      }
    S = gadd(S, gmul(bin, t));
    if (w < v)
    {
      bin = gmul(bin, gsubsg(1, gdivgs(s, w)));
      for (m = 1; m <= M; m++) gel(VE, m) = gmul(gel(VE, m), gel(V0, m));
    }
    if (gc_needed(av, 3))
    {
      if (DEBUGMEM>1) pari_warn(warnmem,"E1CHI, w = %ld / %ld", w, v);
      gerepileall(av, 3, &VE, &bin, &S);
    }
  }
  S = gneg(gmul(S, gpow(gneg(in), smm1, prec)));
  VV = vecpowug(M, sm1, prec);
  if (!vchiconj) S = gadd(S, vecsum(VV));
  else
    for (m = 1; m <= M; m++)
    {
      GEN z = chi_eval(vchiconj, m);
      if (z) S = gadd(S, gmul(z, gel(VV, m)));
    }
  tmp = gmul(gpow(Pi2n(1, prec), sm1, prec), gau);
  tmp = gmul(tmp, gmul(ggamma(smm1, prec), gpow(utoi(q), gneg(s), prec)));
  tmp = gmul(tmp, gexp(gmul(PiI2n(-1, prec), mu == 1? smm1: sm1), prec));
  return gmul(S, tmp);
}

static GEN
poleval_u(GEN P, ulong u)
{
  long i = lg(P)-1;
  GEN z = gel(P,i);
  for (i--; i>=3; i--) z = addrr(mulru(z,u), gel(P,i));
  return addrs(mulru(z,u), 1);
}

static GEN
zetafastQ(GEN s, GEN data, long prec)
{
  pari_sp av0 = avma, av;
  GEN vs = gel(data, 1), vchi = get_vchi(data), z = NULL, VS, P, S, e1, en, iN;
  long n, w, lav = vs[1], N = vs[3], v = vs[2], M = lav*N;

  VS = dirpowers(M, gneg(s), prec);
  iN = invr(utor(N, prec));
  e1 = en = gexp(negr(iN), prec);
  P = cgetg(v+2, t_POL); P[1] = evalvarn(0) | evalsigne(1);
  gel(P,2) = gen_1; gel(P,3) = iN;
  for (w = 3; w <= v; w++) gel(P,w+1) = divru(gel(P,w), N * (w-1));
  av = avma; S = gen_0;
  for (n = 1; n <= M; n++, en = mulrr(en, e1))
  {
    if (!vchi || (z = chi_eval(vchi, n)))
    {
      GEN t = gel(VS,n);
      if (z) t = gmul(z, t);
      S = gadd(S, gmul(t, gmul(en, poleval_u(P, n))));
    }
    if ((n & 0x1ff) == 0) gerepileall(av, 2, &S, &en);
  }
  return gerepileupto(av0, S);
}


/* assume tau >= 0, sig >= 0 */
static GEN
zetafast_i(GEN CHI, GEN s, GEN *pdata, long bit)
{
  long prec = nbits2prec(bit), prec0 = prec + EXTRAPRECWORD;
  GEN vs, S, SQ, data = mkdatachi(CHI, s, bit);
  SQ = zetafastQ(s, data, prec0);
  S = gadd(SQ, gadd(Emu(1, s, data, prec0), Emu(-1, s, data, prec0)));
  vs = gel(data,1);
  if (get_modulus(data) == 1)
  {
    GEN m1s = gsubsg(1, s), t;
    long v = vs[2], N = vs[3];
    t = gmul(ggamma(gaddsg(v, m1s), prec), gpow(utoi(N), m1s, prec));
    S = gsub(S, gdiv(t, gmul(m1s, mpfact(v-1))));
  }
  *pdata = data; return S;
}

GEN
zetafast(GEN CHI, GEN s, long B)
{
  pari_sp av = avma;
  GEN data, z, G = NULL, sig = real_i(s), tau = imag_i(s);
  long funeq = 0, flconj = 0, prec = nbits2prec(B);

  if (CHI) { CHI = znchar(CHI); G = gel(CHI,1); }
  if (gexpo(tau) < 1) return lfun(CHI? CHI: gen_1, s, B);
  if (gsigne(sig) < 0)
  { /* s <--> 1-s */
    funeq = 1;
    sig = gsubsg(1, sig);
    tau = gneg(tau); s = mkcomplex(sig,tau);
    if (CHI) CHI = mkvec2(G, zncharconj(G, gel(CHI,2))); /* chi -> \bar{chi} */
  }
  if (gsigne(tau) < 0) { flconj = 1; tau = gneg(tau); }
  z = zetafast_i(CHI, mkcomplex(sig,tau), &data, B);
  if (flconj) z = gconj(z);
  if (funeq)
  { /* L(1-s,chi) = (q/2Pi)^s G(chi)/q Gamma(s) L(s,\bar{chi}) *
     *              2cos(Pi s/2) [chi even],  -2I sin(Pi s/2) [resp chi odd]*/
    long q = get_modulus(data), odd = 0;
    GEN t, S = gmul(Pi2n(-1,prec),s), gau = gel(data,3); /* chi(-1) G(chi) */
    if (CHI) odd = zncharisodd(G,gel(CHI,2));
    t = gmul(ggamma(s,prec), gpow(gdivsg(q, Pi2n(1,prec)), s, prec));
    t = gmul(t, gdivgs(gau,q));
    t = gmul(t, odd? mulcxI(gsin(S, prec)): gcos(S, prec));
    z = gmul(z, gmul2n(t, 1));
  }
  return gerepileupto(av, z);
}

GEN
zetafasthardy(GEN CHI, GEN tau, long bit)
{
  pari_sp ltop = avma;
  long prec = nbits2prec(bit), q = 1;
  GEN s, tmp, tmp0, tmp1, tmp2, E, pi = mppi(prec);
  if (!gequal0(gimag(tau)))
    pari_err_DOMAIN("zetafasthardy", "Im(tau)", "!=", gen_0, tau);
  if (CHI) { CHI = znchar(CHI); q = itou(znstar_get_N(gel(CHI,1))); }
  s = mkcomplex(ghalf, tau); tmp = zetafast(CHI, s, bit);
  tmp1 = gexp(gmul(gmul2n(tau, -1), gatan(gmul2n(tau, 1), prec)), prec);
  tmp0 = gpow(gdivsg(q, pi), gmul2n(s, -1), prec);
  E = gpow(gnorm(s), ginv(stoi(8)), prec);
  if (CHI && zncharisodd(gel(CHI, 1), gel(CHI, 2)))
    tmp2 = gdiv(ggamma(gmul2n(gaddsg(1, s), -1), prec), gmul(sqrtr(pi), E));
  else
    tmp2 = gmul(ggamma(gmul2n(s, -1), prec), E);
  return gerepileupto(ltop, greal(gmul(gmul(gmul(tmp2, tmp1), tmp0), tmp)));
}

/*                    Naive version from book                    */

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
vecsumchi(GEN V, long D)
{
  GEN S = gen_0;
  long m;
  if (D == 1) return vecsum(V);
  for (m = 1; m < lg(V); m++)
    S = gadd(S, gmulsg(kross(D, m), gel(V, m)));
  return S;
}

static GEN
vecsumchi2(GEN MV, long D, long M0, long w)
{
  GEN S = gen_0;
  long m;
  for (m = 1; m <= M0; m++)
    S = gadd(S, gmulsg(kross(D, m), gmael(MV, m, w + 1)));
  return S;
}

GEN
_MVE_worker(GEN gm, GEN Z, GEN s, GEN vDprec)
{
  long m = itou(gm), v = vDprec[1], D = vDprec[2], prec = vDprec[3];
  GEN Zm;
  if (cgcd(D, m) > 1) return zerovec(v);
  Zm = gaddsg(m, Z);
  return gpowers0(ginv(Zm), v - 1, gpow(Zm, s, prec));
}

GEN
_V2_worker(GEN gw, GEN VC, GEN MVE, GEN DM0)
{
  long w = itou(gw), D = DM0[1], M0 = DM0[2];
  return gmul(gel(VC, w + 1), vecsumchi2(MVE, D, M0, w));
}

GEN
zetafastE1new(long D, GEN s, GEN data, long bit)
{
  GEN VC, S, MVE, Z, tmp, G;
  long v = data[1], N = data[2], M0 = data[3], q = labs(D);
  long prec = nbits2prec(bit), w;
  Z = mulcxI(gdivsg(q, gmulsg(2 * N, mppi(prec))));
  MVE = parvector(M0, strtoclosure("_MVE_worker", 3, Z, s, mkvecsmall3(v, D, prec)));
  S = vecsumchi(dirpowers(M0, s, prec), D);
  VC = cgetg(v + 1, t_VEC); gel(VC, 1) = gen_1; tmp = gen_1;
  for (w = 0; w <= v - 2; w++)
  {
    tmp = gmul(tmp, gdivgs(gmul(Z, gsubgs(s, w)), -(w + 1)));
    gel(VC, w + 2) = tmp;
  }
  S = gsub(S, parsum(gen_0, stoi(v - 1), strtoclosure("_V2_worker", 3, VC, MVE, mkvecsmall2(D, M0))));
  G = gdiv(gpow(gdivgs(Pi2n(1, prec), q), s, prec), gsqrt(stoi(q), prec));
  if (D < 0) G = gneg(mulcxI(G));
  tmp = gmul(ggamma(gneg(s), prec), gexp(gmul(gneg(gen_I()), gmul(Pi2n(-1, prec), s)), prec));
  return gmul(gmul(G, S), tmp);
}

static GEN
poleval_unew(GEN P, ulong u)
{
  long i = lg(P) - 1;
  GEN z = gel(P, i);
  for (i--; i >= 2; i--) z = addii(muliu(z, u), gel(P, i));
  return z;
}

GEN
_Q_worker(GEN gn, GEN VS, GEN VE, GEN P, GEN gD)
{
  GEN R;
  long n = itou(gn), D = itos(gD), k = kross(D, n);
  if (!k) return gen_0;
  R = gmul(gmul(gel(VS, n), gel(VE, n + 1)), poleval_unew(P, n));
  return k > 0 ? R : gneg(R);
}

GEN
zetafastQnew(long D, GEN s, GEN data, long bit)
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
  S = parsum(gen_1, stoi(M), strtoclosure("_Q_worker", 4, VS, VE, P, stoi(D)));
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

GEN
zetafastnew(GEN s, long D, long bit)
{
  pari_sp ltop = avma;
  GEN data, sig = real_i(s), T = imag_i(s), S;
  long v, flconj = 0, prec = nbits2prec(bit);
  if (gequal0(T) && gequal(sig, ground(sig)))
    return lfun0(stoi(D), s, 0, bit);
  if (gcmp(sig, ghalf) < 0)
    pari_err(e_MISC, "please use the functional equation");
  if (gsigne(T) < 0) { flconj = 1; T = gneg(T); }
  data = zetafastdata(labs(D), gmax(T, stoi(100)), bit);
  v = data[1];
  if (gcmpgs(T, 3*v) < 0) return lfun0(stoi(D), s, 0, bit);
  if (flconj) s = gconj(s);
  bit += 32;
  s = bitprecision0(s, bit);
  S = gadd(zetafastQnew(D, s, data, bit), zetafastE1new(D, gsubgs(s, 1), data, bit));
  if (D == 1) S = gsub(S, zetafastG(gsubsg(1, s), data, bit));
  if (flconj) S = gconj(S);
  return gerepilecopy(ltop, gprec_w(S, prec));
}
