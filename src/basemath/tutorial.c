/* Copyright (C) 2015  The PARI group.

This file is part of the PARI/GP package.

PARI/GP is free software; you can redistribute it and/or modify it under the
terms of the GNU General Public License as published by the Free Software
Foundation; either version 2 of the License, or (at your option) any later
version. It is distributed in the hope that it will be useful, but WITHOUT
ANY WARRANTY WHATSOEVER.

Check the License for details. You should have received a copy of it, along
with the package; see the file 'COPYING'. If not, write to the Free Software
Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA. */

/******************************************************************/
/*                                                                */
/*                     TUTORIAL PROGRAMS                          */
/*                                                                */
/******************************************************************/
#include "pari.h"
#include "paripriv.h"

GEN
somos4_simple(long N)
{
  GEN V;
  long i, n;
  V = cgetg(N + 1, t_VEC);
  for (i = 1; i <= 3; i++) gel(V, i) = gen_1;
  gel(V, 4) = gen_2;
  for (n = 5; n <= N; n++)
  {
    GEN R = gadd(gmul(gel(V, n - 1), gel(V, n - 3)), gsqr(gel(V, n - 2)));
    if (!gequal0(gmod(R, gel(V, n - 4))))
      pari_err(e_MISC, "Somos4 sequence is not integral ???");
    gel(V, n) = gdiv(R, gel(V, n - 4));
  }
  return V;
}

GEN
somos4_simple1(long N)
{
  GEN V;
  long i, n;
  V = cgetg(N + 1, t_VEC);
  for (i = 1; i <= 3; i++) gel(V, i) = gen_1;
  gel(V, 4) = gen_2;
  for (n = 5; n <= N; n++)
  {
    GEN R = gadd(gmul(gel(V, n - 1), gel(V, n - 3)), gsqr(gel(V, n - 2)));
    GEN qr = gdiventres(R, gel(V, n - 4));
    if (!gequal0(gel(qr, 2)))
      pari_err(e_MISC, "Somos4 sequence is not integral ???");
    gel(V, n) = gel(qr, 1);
  }
  return V;
}

GEN
somos4_simple2(long N)
{
  GEN V;
  long i, n;
  V = cgetg(N + 1, t_VEC);
  for (i = 1; i <= 3; i++) gel(V, i) = gen_1;
  gel(V, 4) = gen_2;
  for (n = 5; n <= N; n++)
  {
    GEN R = addii(mulii(gel(V, n - 1), gel(V, n - 3)), sqri(gel(V, n - 2)));
    GEN r;
    gel(V, n) = truedvmdii(R, gel(V, n - 4), &r);
    if (!gequal0(r))
      pari_err(e_MISC, "Somos4 sequence is not integral ???");
  }
  return V;
}

GEN
somos4(long N)
{ return gconcat(gen_1, somos4_simple(N)); }

GEN
somos5(long N)
{
  GEN V;
  long i, n;
  if (N < 0) pari_err(e_MISC, "N < 0 in somos5");
  if (N <= 4) return const_vec(N + 1, gen_1);
  V = cgetg(N + 2, t_VEC);
  for (i = 0; i <= 4; i++) gel(V, i + 1) = gen_1;
  for (n = 5; n <= N; n++)
  {
    GEN R = gadd(gmul(gel(V, n), gel(V, n - 3)),
                 gmul(gel(V, n - 1), gel(V, n -2)));
    if (!gequal0(gmod(R, gel(V, n - 4))))
      pari_err(e_MISC, "Somos5 sequence is not integral ???");
    gel(V, n + 1) = gdiv(R, gel(V, n - 4));
  }
  return V;
}

GEN
somos(long N, long k)
{
  GEN V;
  long i, n;
  if (k <= 3) pari_err(e_MISC, "k <= 3 in somos");
  if (N < 0) pari_err(e_MISC, "N < 0 in somos");
  if (N < k) return const_vec(N + 1, gen_1);
  V = cgetg(N + 2, t_VEC);
  for (i = 0; i < k; i++) gel(V, i + 1) = gen_1;
  for (n = k; n <= N; n++)
  {
    GEN R = gen_0;
    long j;
    for (j = 1; j <= k/2; j++)
      R = gadd(R, gmul(gel(V, n - j + 1), gel(V, n - k + j + 1)));
    if (!gequal0(gmod(R, gel(V, n - k + 1))))
      pari_err(e_MISC, "Somos sequence is not integral");
    gel(V, n + 1) = gdiv(R, gel(V, n - k + 1));
  }
  return V;
}

void
somostest()
{
  pari_printf("k = 4:\n%Ps\n", somos(12,4));
  pari_printf("k = 5:\n%Ps\n", somos(12,5));
  pari_printf("k = 6:\n%Ps\n", somos(12,6));
  pari_printf("k = 7:\n%Ps\n", somos(12,7));
  pari_printf("k = 8:\n%Ps\n", somos(17,8));
  pari_printf("k = 9:\n%Ps\n", somos(19,9));
}

GEN
E2(GEN tau, long prec)
{
  GEN q = gexp(gmul(PiI2n(1, prec), tau), prec);
  GEN S = real_0(prec), qn = real_1(prec);
  long n = 0, B = prec2nbits(prec);
  while (gexpo(qn) > -B)
  {
    n++; qn = gmul(qn, q);
    S = gadd(S, gmulsg(n, gdiv(qn, gsubsg(1, qn))));
  }
  return gsubsg(1, gmulsg(24, S));
}

GEN
E2new(GEN tau, long prec)
{ pari_sp av = avma; return gc_GEN(av, E2(tau, prec)); }

GEN
E(long k, GEN tau, long prec)
{
  GEN q = gexp(gmul(PiI2n(1, prec), tau), prec);
  GEN S = real_0(prec), qn = real_1(prec);
  long n = 0, B = prec2nbits(prec);
  while (gexpo(qn) > -B)
  {
    n++; qn = gmul(qn, q);
    S = gadd(S, gmul(powuu(n, k - 1), gdiv(qn, gsubsg(1, qn))));
  }
  return gsubsg(1, gdiv(gmulsg(2*k, S), bernfrac(k)));
}

GEN
Enew(long k, GEN tau, long prec)
{
  GEN q = gexp(gneg(gmul(PiI2n(1, prec), tau)), prec);
  GEN S = real_0(prec), qn = real_1(prec);
  long n = 0, B = prec2nbits(prec);
  while (gexpo(qn) + (k-1)*gexpo(stoi(n+1)) < B)
  {
    n++; qn = gmul(qn, q);
    S = gadd(S, gdiv(powuu(n, k - 1), gsubgs(qn, 1)));
  }
  return gsubsg(1, gdiv(gmulsg(2*k, S), bernfrac(k)));
}

GEN
E2final(GEN tau, long prec)
{
  pari_sp av = avma, av2;
  GEN q = gexp(gmul(PiI2n(1, prec), tau), prec);
  GEN S = real_0(prec), qn = real_1(prec);
  long n = 0, B = prec2nbits(prec);
  av2 = avma;
  while (gexpo(qn) > -B)
  {
    n++; qn = gmul(qn, q);
    S = gadd(S, gmulsg(n, gdiv(qn, gsubsg(1, qn))));
    if (gc_needed(av2, 1)) (void)gc_all(av2, 2, &qn, &S);
  }
  return gc_upto(av, gsubsg(1, gmulsg(24, S)));
}

GEN
Efinal(long k, GEN tau, long prec)
{
  pari_sp av = avma, av2;
  GEN q = gexp(gneg(gmul(PiI2n(1, prec), tau)), prec);
  GEN S = real_0(prec), qn = real_1(prec);
  long n = 0, B = prec2nbits(prec);
  av2 = avma;
  while (gexpo(qn) + (k-1)*gexpo(stoi(n+1)) < B)
  {
    n++; qn = gmul(qn, q);
    S = gadd(S, gdiv(powuu(n, k - 1), gsubgs(qn, 1)));
    if (gc_needed(av2, 1)) (void)gc_all(av2, 2, &qn, &S);
  }
  return gc_upto(av, gsubsg(1, gdiv(gmulsg(2*k, S), bernfrac(k))));
}

GEN
poch(GEN a, ulong m)
{
  GEN P = gen_1;
  long j;
  for (j = 0; j < m; j++) P = gmul(gaddgs(a, j), P);
  return P;
}

GEN
polgegen(GEN a, ulong n)
{
  pari_sp av = avma;
  GEN P = gen_0, X2 = gmul2n(pol_x(0), 1);
  long k;
  for (k = 0; k <= n/2; k++)
  {
    GEN C;
    C = gdiv(poch(a, n - k), gmul(mpfact(k), mpfact(n - 2*k)));
    C = gmul(C, gpowgs(X2, n - 2*k));
    if (odd(k)) C = gneg(C);
    P = gadd(P, C);
  }
  return gc_upto(av, P);
}

GEN
polgegen2(GEN a, ulong n)
{
  pari_sp av = avma;
  long n2 = n/2, k;
  GEN V = cgetg(n2 + 2, t_VEC), P, X2 = gmul2n(pol_x(0), 1);
  for (k = 0; k <= n2; k++)
  {
    GEN C = gdiv(poch(a, n - k), gmul(mpfact(k), mpfact(n - 2*k)));
    gel(V, k + 1) = odd(k) ? gneg(C) : C;
  }
  P = gsubst(gtopoly(V, 0), 0, gsqr(X2));
  if (odd(n)) P = gmul(P, X2);
  return gc_upto(av, P);
}

GEN
polgegen3(GEN a, ulong n)
{
  pari_sp av = avma;
  GEN P = cgetg(n + 3, t_POL);
  GEN FAC = cgetg(n + 2, t_VEC), POCH = cgetg(n + 2, t_VEC);
  long n2 = n/2, k;
  P[1] = evalsigne(1) | evalvarn(0);
  for (k = n - 1; k >= 0; k -= 2) gel(P, k + 2) = gen_0;
  gel(FAC, 1) = gen_1; gel(POCH, 1) = gen_1;
  for (k = 1; k <= n; k++)
  {
    gel(FAC, k + 1) = mulsi(k, gel(FAC, k));
    gel(POCH, k + 1) = gmul(gaddsg(k - 1, a), gel(POCH, k));
  }
  /* gel(FAC, k + 1) now contains k!
     gel(POCH, k + 1) now constains (a)_k, for 0 <= k <= n */
  for (k = 0; k <= n2; k++)
  {
    GEN tmp = gmul2n(gdiv(gel(POCH, n - k + 1), gmul(gel(FAC, k + 1), gel(FAC, n - 2*k + 1))), n - 2*k);
    gel(P, n - 2*k + 2) = odd(k) ? gneg(tmp) : tmp;
  }
  return gc_GEN(av, P);
}

GEN
polgegenvec(GEN a, long N)
{
  pari_sp av = avma;
  GEN V = cgetg(N + 2, t_VEC);
  GEN X = pol_x(0);
  long n;
  gel(V, 1) = pol_1(0);
  gel(V, 2) = gmul2n(gmul(a, X), 1);
  for (n = 2; n <= N; n++)
  {
    GEN T1 = gmul(gmul(gmul2n(X, 1), gaddgs(a, n - 1)), gel(V, n));
    GEN T2 = gmul(gaddgs(gmul2n(a, 1), n - 2), gel(V, n - 1));
    gel(V, n + 1) = gdivgs(gsub(T1, T2), n);
  }
  return gc_GEN(av, V);
}

GEN
poljacobi(GEN a, GEN b, ulong n)
{
  pari_sp av = avma;
  GEN A = gaddsg(n + 1, gadd(a, b)), B = gaddsg(n, a);
  GEN V1 = cgetg(n + 2, t_VEC), V2 = cgetg(n + 2, t_VEC);
  GEN V3 = vecbinomial(n), F = mpfact(n), P = cgetg(n + 3, t_POL);
 /* V3[l+1] contains n!/(l!(n-l)!), F=n! */
  long j, l;
  gel(V1, 1) = gen_1;
  for (j = 1; j <= n; j++)
    gel(V1, j + 1) = gmul(gaddsg(j - 1, A), gel(V1, j));
  /* V1[j+1] contains (n+a+b+1)_j so (n+a+b+1)_l=V1[l+1] */
  gel(V2, 1) = gen_1;
  for (j = 1; j <= n; j++)
    gel(V2, j + 1) = gmul(gaddsg(1 - j, B), gel(V2, j));
  /* V2[j+1] contains (n+a-j+1)_j so (a+l+1)_{n-l}=V2[n-l+1] */
  P[1] = evalsigne(1) | evalvarn(0);
  for (l = 0; l <= n; l++)
    gel(P, l + 2) = gmul2n(gdiv(gmul(gel(V3, l + 1), gmul(gel(V1, l + 1), gel(V2, n - l + 1))), F), -l);
  return gc_upto(av, RgX_translate(P, gen_m1));
}

/* vector of binom(n+a,l) for 0 <= l <= n */
GEN
mkbin(GEN a, long n)
{
  GEN V = cgetg(n + 2, t_VEC);
  GEN A = gaddgs(a, n);
  long l;
  gel(V, 1) = gen_1;
  for (l = 1; l <= n; l++)
    gel(V, l + 1) = gdivgs(gmul(gel(V, l), gsubgs(A, l - 1)), l);
  return V;
}

GEN
mysigma(ulong n, ulong k)
{
  pari_sp av = avma;
  GEN D = divisorsu(n), S = gen_0;
  long i;
  for (i = 1; i < lg(D); i++) S = gadd(S, powuu(D[i], k));
    /* D[i] and not gel(D, i) since D is a vecsmall */
  return gc_INT(av, S);
}

ulong
usigma1u(ulong n)
{
  pari_sp av = avma;
  GEN D = divisorsu(n);
  ulong S = 0, i;
  for (i = 1; i < lg(D); i++) S += D[i];
  return gc_ulong(av, S);
}

int iswolsten(ulong p);

void
dowol(long lim)
{
  pari_sp av = avma;
  forprime_t S;
  ulong p;
  u_forprime_init(&S, 11, lim);
  while((p = u_forprime_next(&S)))
    if(iswolsten(p)) pari_printf("%ld\n", p);
  set_avma(av);
}

int
iswolsten(ulong p)
{
  pari_sp av = avma;
  GEN N = numer(bernfrac(p - 3));
  long R = smodis(N, p);
  return gc_int(av, R == 0);
}

int
iswolsten2(ulong p)
{
  pari_sp av = avma;
  long r;
  GEN N = numer(harmonic(p - 1));
  r = gequal0(modii(N, powuu(p, 3)));
  return gc_int(av, r);
}

int
iswolsten3(ulong p)
{
  pari_sp av = avma;
  long r;
  GEN N = numer(harmonic0(p - 1, gen_2));
  r = gequal0(modii(N, powuu(p, 2)));
  return gc_int(av, r);
}

int
iswolsten4(ulong p)
{
  pari_sp av = avma;
  long R;
  GEN H4 = harmonic0(p/4, stoi(3));
  GEN H6 = harmonic0((p-1)/6, stoi(3));
  GEN N = numer(gsub(H4, H6));
  R = smodis(N, p);
  return gc_int(av, R == 0);
}

int
iswolsten42(ulong p)
{
  pari_sp av = avma;
  long R, lim1 = (p+5)/6, lim2 = p/4, a;
  GEN S = gen_0, N;
  for (a = lim1; a <= lim2; a++) S = gadd(S, gpowgs(utoi(a), -3));
  N = numer(S);
  R = smodis(N, p);
  return gc_int(av, R == 0);
}

int
iswolstenfast(long p)
{
  long lim1 = (p+5)/6, lim2 = p/4;
  long a, S = 0, ct = 0;
  for (a = lim1; a <= lim2; a++)
  {
    long u, v, u3;
    (void)cbezout(a, p, &u, &v);
    /* u will be an inverse of a mod p with |u|<p */
    u3 = (u*u)%p; u3 = (u*u3)%p; /* works if p < 2^31 */
    S += u3; ct++; if (ct%100 == 0) S %= p;
  }
  return S%p == 0;
}

int
iswolstenfast2(ulong p)
{
  long lim1 = (p+5)/6, lim2 = p/4, a;
  ulong S = 0;
  for (a = lim1; a <= lim2; a++)
    S = Fl_add(S, Fl_powu(Fl_inv(a, p), 3, p), p);
  return S == 0;
}

static ulong
stepsum(GEN W, ulong p)
{
  GEN WI = Flv_inv(W, p);
  ulong i, lW = lg(W), S = 0;
  for (i = 1; i < lW; i++) S += Fl_powu(WI[i], 3, p);
  return S;
}

int
iswolstenfast3(ulong p, ulong STEP)
{
  GEN W = cgetg(STEP + 1, t_VECSMALL);
  long lim1 = (p+5)/6, lim2 = p/4;
  long a, S = 0, ct = 0;
  for (a = lim1; a <= lim2; a++)
  {
    ct++; W[ct] = a;
    if (ct % STEP == 0)
    {
      S += stepsum(W, p);
      S %= p; ct = 0;
    }
  }
  if (ct) { setlg(W, ct + 1); S += stepsum(W, p); }
  return S%p == 0;
}

int
iswolstenfast4(ulong p)
{
  long lim1 = (p+5)/6, lim2 = p/4;
  ulong c0 = 1, c1 = 0, a;
  for (a = lim1; a <= lim2; a++)
  {
    ulong s3 = Fl_powu(a, 3, p);
    c1 = Fl_add(c0, Fl_mul(c1, s3, p), p);
    c0 = Fl_mul(c0, s3, p);
  }
  return c1 == 0;
}

int
iswolsten5(ulong p)
{
  pari_sp av = avma;
  GEN C = binomialuu(2*p - 1, p - 1);
  long r;
  r = gequal0(modii(gsubgs(C, 1), powuu(p, 4)));
  return gc_int(av, r);
}

GEN
mybernvec(long N)
{
  pari_sp av = avma;
  GEN X = pol_x(0), E, S, V;
  long k;
  E = gexp(gadd(X, zeroser(0, 2*N + 2)), 0);
  S = gdiv(X, gsubgs(E, 1));
  V = cgetg(N + 2, t_VEC);
  for (k = 1; k <= N + 1; k++)
    gel(V, k) = gmul(mpfact(2*k - 2), polcoef(S, 2*k - 2, 0));
  return gc_GEN(av, V);
}

GEN
mybernvecnew(long N)
{
  pari_sp av = avma;
  GEN X = pol_x(0), E, S, V;
  long k;
  E = zeroser(0, 2*N + 2);
  for (k = 0; k <= 2*N + 1; k++)
    E = gadd(E, gdiv(gpowgs(X, k), mpfact(k)));
  S = gdiv(X, gsubgs(E, 1));
  V = cgetg(N + 2, t_VEC);
  for (k = 1; k <= N + 1; k++)
    gel(V, k) = gmul(mpfact(2*k - 2), polcoef(S, 2*k - 2, 0));
  return gc_GEN(av, V);
}

GEN
mybernveclaplace(long N)
{
  pari_sp av = avma;
  GEN X = pol_x(0), E, S;
  E = gexp(gadd(X, zeroser(0, 2*N + 2)), 0);
  S = gdiv(X, gsubgs(E, 1));
  return gc_GEN(av, gtovec(laplace(S)));
}

GEN
mybernvec3(long N)
{
  pari_sp av = avma;
  GEN V = cgetg(N + 2, t_VEC);
  long n;
  gel(V, 1) = gen_1; /* V[n+1] will contain B_{2n} */
  for (n = 1; n <= N; n++)
  {
    GEN S = gsubsg(-n, ghalf); /* binomial(2n + 1, 1)*B_1 */
    long j;
    for (j = 0; j < n; j++)
      S = gadd(S, gmul(binomialuu(2*n + 1, 2*j), gel(V, j + 1)));
    gel(V, n + 1) = gdivgs(S, -(2*n + 1));
  }
  return gc_GEN(av, V);
}

GEN
mybernvec4(long N)
{
  pari_sp av = avma;
  GEN V = cgetg(N + 2, t_VEC);
  long n;
  gel(V, 1) = gen_1; /* V[n+1] will contain B_{2n} */
  gel(V, 2) = sstoQ(1, 6);
  for (n = 2; n <= N; n++)
  {
    GEN S = gen_0;
    long j;
    for (j = 1; j <= n/2; j++)
      S = gadd(S, gmulsg(2*n - 2*j + 1, gmul(binomialuu(n + 1, 2*j + 1), gel(V, n - j + 1))));
    gel(V, n + 1) = gdivgs(S, -(n + 1)*(2*n + 1));
  }
  return gc_GEN(av, V);
}

GEN
mybernvec2(long N)
{
  pari_sp av = avma;
  GEN M, R, V;
  long j;
  M = cgetg(2*N + 2, t_MAT); /* matrix with 2N+1 columns */
  for (j = 1; j <= 2*N + 1; j++)
  {
    GEN C = cgetg(2*N + 2, t_COL); /* Prepare space for a column */
    long i;                        /*         with 2N+1 entries */
    for (i = 1; i <= 2*N + 1; i++)
    {
      if (i < j) gel(C, i) = gen_0;
      else gel(C, i) = binomialuu(i, j - 1);
    }
    gel(M, j) = C;
  }
  R = gel(ginv(M), 1); /* get first column */
  V = cgetg(N + 2, t_VEC);
  for (j = 0; j <= N; j++) gel(V, j + 1) = gel(R, 2*j + 1);
  return gc_GEN(av, V);
}

static GEN
mygexpcomplex(GEN x, long prec)
{
  GEN S = real_1(prec), xn = real_1(prec), factn = xn;
  long B = prec2nbits(prec), n = 0;
  while (gexpo(xn) - gexpo(factn) > -B)
  {
    n++; xn = gmul(x, xn); factn = mulsr(n, factn);
    /* xn will contain x^n and factn will contain n! */
    S = gadd(S, gdiv(xn, factn));
  }
  return S;
}

GEN mygexp(GEN x, long prec);

static GEN
mygexpser(GEN z, long prec)
{
  GEN S = gen_1, E = gen_1, zn = gen_1, factn = gen_1;
  long v = valser(z), vkeep = v, n, N;
  if (v < 0)
    pari_err(e_MISC, "exponential of a power series with negative valuation");
  if (v == 0)
  {
    GEN a0 = polcoef(z, 0, -1);
    z = gsub(z, a0); z = serchop(z, 1); v = valser(z); E = mygexp(a0, prec);
  }
  N = (maxss(1, lg(z) - 2) + v - 1)/v; /* ceiling of a quotient in C */
  for (n = 1; n <= N; n++)
  {
    zn = gmul(z, zn); factn = mulsi(n, factn);
    S = gadd(S, gdiv(zn, factn));
  }
  return vkeep > 0 ? S : gmul(E, S);
}

static GEN
mygexppadic(GEN z)
{
  GEN S = gen_1, zn = gen_1, factn = gen_1;
  GEN gp = padic_p(z);
  long v = valp(z), pp = precp(z), n, N;
  if (v <= 0)
    pari_err(e_MISC, "exponential of padic with nonpositive valuation");
  N = (pp + v - 1)/v; /* try easy N */
  if (cmpis(gp, N) <= 0)
  {
    long p = itou(gp); /* not easy, slightly more complicated */
    N = ((p - 1)*(pp + v) - 2)/((p - 1)*v - 1);
  }
  for (n = 1; n <= N; n++)
  {
    zn = gmul(z, zn); factn = mulsi(n, factn);
    S = gadd(S, gdiv(zn, factn));
  }
  return S;
}

static GEN
mygexpveccol(GEN z, long prec)
{
  long lz, i;
  GEN V = cgetg_copy(z, &lz);
  for (i = 1; i < lz; i++) gel(V, i) = mygexp(gel(z, i), prec);
  return V;
}

GEN
mygexpveccol2(GEN x, long prec)
{ pari_APPLY_type(t_VEC, mygexp(gel(x, i), prec)); }

GEN
mygexpveccol3(GEN x, long prec)
{ pari_APPLY_same(mygexp(gel(x, i), prec)); }

GEN
mygexp(GEN x, long prec)
{
  pari_sp av = avma;
  GEN RES = gen_0; /* to keep the compiler happy */
  long tx = typ(x);
  switch(tx)
  {
    case t_INT: case t_FRAC: case t_QUAD: case t_REAL: case t_COMPLEX:
      RES = mygexpcomplex(gtofp(x, prec), prec); break;
    case t_POL: case t_RFRAC: case t_SER:
      RES = mygexpser(toser_i(x), prec); break;
    case t_PADIC:
      RES = mygexppadic(x); break;
    case t_VEC: case t_COL:
      RES = mygexpveccol(x, prec); break;
    case t_MAT: pari_err_IMPL("mygexp");
    default: pari_err(e_MISC, "impossible type for mygexp");
  }
  return gc_GEN(av, RES);
}

static int
iscomplextype(GEN z)
{
  long tz = typ(z);
  return is_real_t(tz) || (tz = t_COMPLEX && is_real_t(typ(gel(z, 1))) && is_real_t(typ(gel(z, 2))));
}

static GEN
fracdep_i(GEN x, GEN y, long flag, long prec)
{
   GEN V, a, b, c, d, X, N, D;
   if (!iscomplextype(x) || !iscomplextype(y))
     pari_err_TYPE("fracdep", mkvec2(x, y));
   V = lindep0(mkvec5(mpeuler(prec), gmul(x, y), y, x, gen_1), flag);
   if (!gequal0(gel(V, 1))) return gen_0;
/* linear dependence with gamma, highly implausible */
   c = gel(V, 2); d = gel(V, 3); a = negi(gel(V, 4)); b = negi(gel(V, 5));
   if ((gequal0(a) && gequal0(c)) || gequal(gmul(a, d), gmul(b, c)))
     return gen_0;
/* If a=c=0, fixed rational b/d, if ad-bc=0 also a constant, wrong */
   X = pol_x(0); D = gadd(gmul(c, X), d); N = gadd(gmul(a, X), b);
   if (signe(c) < 0) { D = gneg(D); N = gneg(N); }
   return gdiv(N, D);
}

GEN
fracdep(GEN Vx, GEN Vy, long flag, long prec)
{
  pari_sp av = avma;
  GEN vres;
  long lv, i;
  if (typ(Vx) == t_VEC)
  {
    lv = lg(Vx); vres = cgetg(lv, t_VEC);
    for (i = 1; i < lv; i++)
      gel(vres, i) = fracdep(gel(Vx, i), Vy, flag, prec);
  }
  else
  {
    if (typ(Vy) == t_VEC)
    {
      lv = lg(Vy); vres = cgetg(lv, t_VEC);
      for (i = 1; i < lv; i++)
        gel(vres, i) = fracdep(Vx, gel(Vy, i), flag, prec);
    }
    else vres = fracdep_i(Vx, Vy, flag, prec);
        /* Now Vx and Vy should be scalars */
  }
  return gc_GEN(av, vres);
}

static GEN
fracdepnew_i(GEN Vx, GEN Vy, long flag, long prec)
{
  GEN x;
  if (typ(Vx) == t_VEC)
  { x = Vx; pari_APPLY_same(fracdep(gel(x, i), Vy, flag, prec)); }
  else
  {
    if (typ(Vy) == t_VEC)
    { x = Vy; pari_APPLY_same(fracdep(Vx, gel(x, i), flag, prec)); }
    else return fracdep_i(Vx, Vy, flag, prec);
  }
}

GEN
fracdepnew(GEN Vx, GEN Vy, long flag, long prec)
{
  pari_sp av = avma;
  return gc_GEN(av, fracdepnew_i(Vx, Vy, flag, prec));
}

GEN
harmonicr(ulong n, long prec)
{
  GEN S = cgetr(prec);
  long j;
  pari_sp av = avma;
  affsr(0, S);
  for (j = 1; j <= n; j++)
  { affrr(gadd(S, sstoQ(1, j)), S); set_avma(av); }
  return S;
}

GEN
harmonicr1(ulong n, long prec)
{
  GEN S = real_1(prec);
  long j;
  pari_sp av = avma;
  for (j = 2; j <= n; j++)
  { affrr(gadd(S, sstoQ(1, j)), S); set_avma(av); }
  return S;
}

GEN
harmonicr2(ulong n, long prec)
{
  pari_sp av = avma;
  return gc_upto(av, gadd(gpsi(utoi(n + 1), prec), mpeuler(prec)));
}

GEN
cftochar(GEN V)
{
  GEN R, pus = strtoGENstr("+1/");
  GEN op = strtoGENstr("("), cp = strtoGENstr(")");
  long n = lg(V) - 2, i, ct;
  if (n == 0) return strtoGENstr(""); /* empty string */
  R = cgetg(4*n, t_VEC);
  gel(R, 1) = gel(V, 1); ct = 1;
  for (i = 1; i <= n; i++)
  {
    ct++; gel(R, ct) = pus;
    if (i < n) { ct++; gel(R, ct) = op; }
    ct++; gel(R, ct) = gel(V, i + 1);
  }
  for (i = 1; i <= n - 1; i++) { ct++; gel(R, ct) = cp; }
  return shallowconcat1(R);
}

GEN
cftochar2(GEN V)
{
  pari_str R;
  long n = lg(V) - 2, i;
  if (n == 0) return strtoGENstr(""); /* empty string */
  str_init(&R, 1);
  str_printf(&R, "%Ps", gel(V, 1));
  for (i = 1; i <= n; i++)
  {
    str_puts(&R, "+1/");
    if (i < n) str_putc(&R, '(');
    str_printf(&R, "%Ps", gel(V, i + 1));
  }
  for (i = 1; i <= n - 1; i++) str_putc(&R, ')');
  return strtoGENstr(R.string);
}

GEN
cftochar3(GEN V)
{
  pari_str R;
  long n = lg(V) - 2, i, fl = 0;
  if (n == 0) return strtoGENstr(""); /* empty string */
  str_init(&R, 1);
  if (!gequal0(gel(V, 1))) str_printf(&R, "%Ps", gel(V, 1));
  else fl = 1;
  for (i = 1; i <= n; i++)
  {
    if (i == 1 && fl) str_puts(&R, "1/"); else str_puts(&R, "+1/");
    if (i < n) str_putc(&R, '(');
    str_printf(&R, "%Ps", gel(V, i + 1));
  }
  for (i = 1; i <= n - 1; i++) str_putc(&R, ')');
  return strtoGENstr(R.string);
}

GEN
cftotex(GEN V)
{
  GEN R, pus = strtoGENstr("+\\dfrac{1}");
  GEN op = strtoGENstr("{"), cp = strtoGENstr("}");
  long n = lg(V) - 2, i, ct;
  if (n == 0) return strtoGENstr(""); /* empty string */
  R = cgetg(4*n, t_VEC);
  gel(R, 1) = gel(V, 1); ct = 1;
  for (i = 1; i <= n; i++)
  {
    ct++; gel(R, ct) = pus;
    if (i < n) { ct++; gel(R, ct) = op; }
    ct++; gel(R, ct) = gel(V, i + 1);
  }
  for (i = 1; i <= n - 1; i++) { ct++; gel(R, ct) = cp; }
  return shallowconcat1(R);
}

static GEN
_auxM(void *E, GEN t)
{
  pari_sp av = avma;
  GEN s = gel(E, 1), sm1 = gsubgs(s, 1);
  long prec = itos(gel(E, 2));
  return gc_upto(av, gmul(gpow(t, sm1, prec), kbessel(gen_0, t, prec)));
}

GEN
MellinBesselK0(GEN s, long prec)
{
  pari_sp av = avma;
  GEN R = intnum(mkvec2(s, stoi(prec)), _auxM, gen_0, mkvec2(mkoo(), gen_1), NULL, prec);
  return gc_upto(av, R);
}

typedef struct
{ GEN z;
  long prec;
} mys_t;

static GEN
_auxM3(void *E, GEN t)
{
  pari_sp av = avma;
  mys_t *m = (mys_t*)E;
  GEN s = m->z, sm1 = gsubgs(s, 1);
  long prec = m->prec;
  return gc_upto(av, gmul(gpow(t, sm1, prec), kbessel(gen_0, t, prec)));
}

GEN
MellinBesselK03(GEN s, long prec)
{
  pari_sp av = avma;
  mys_t S;
  S.z = s; S.prec = prec;
  GEN R = intnum((void*)&S, _auxM3, gen_0, mkvec2(mkoo(), gen_1), NULL, prec);
  return gc_upto(av, R);
}

static GEN
_auxE2(void* E, GEN gn)
{
  pari_sp av = avma;
  GEN q = gel(E, 1);
  long n = itos(gn);
  return gc_upto(av, gdivsg(n, gsubgs(gpowgs(q, n), 1)));
}

GEN
E2suminf(GEN tau, long prec)
{
  pari_sp av = avma;
  GEN q = gexp(gneg(gmul(PiI2n(1, prec), tau)), prec);
  GEN R = suminf(mkvec(q), _auxE2, gen_1, prec);
  return gc_upto(av, gsubsg(1, gmulsg(24, R)));
}

static GEN
_auxZE(void *E, GEN n)
{
  pari_sp av = avma;
  GEN s = gel(E, 1);
  long prec = itos(gel(E, 2));
  return gc_upto(av, gpow(n, gneg(s), prec));
}

GEN
ZE(GEN s, long prec)
{
  pari_sp av = avma;
  GEN R = sumnum(mkvec2(s, stoi(prec)), _auxZE, gen_1, NULL, prec);
  return gc_upto(av, R);
}

static GEN
gprec_extend(GEN n)
{
  long B = precision(n);
  return B ? gprec_w(n, nbits2prec(3*B/2)) : n;
}
static GEN
_auxS(void *E, GEN n0)
{
  pari_sp av = avma;
  GEN n = gprec_extend(n0), S;
  long prec = (long)E;
  S = gsub(glngamma(gsub(n, ghalf), prec), glngamma(gaddgs(n, 1), prec));
  return gc_upto(av, gexp(gmul2n(S, 1), prec));
}

GEN
mysum(long prec)
{
  pari_sp av = avma;
  GEN R = sumnum((void*)prec, _auxS, gen_0, NULL, prec);
  return gc_upto(av, gdiv(R, Pi2n(2, prec)));
}

GEN
riemannsum(GEN F, long N, long prec)
{
  pari_sp av = avma;
  GEN S = real_0(prec);
  long n;
  for (n = 1; n <= N; n++)
    S = gadd(S, closure_callgen1prec(F, sstoQ(n, N), prec));
  return gc_upto(av, gdivgs(S, N));
}

GEN
fun(GEN x, GEN a, long prec)
{ return gsin(gmul(a, x), prec); }

GEN
riemanntest(GEN a, long N, long prec)
{
  if (!a) a = mppi(prec);
  return riemannsum(strtoclosure("fun", 1, a), N, prec);
}

static GEN
_auxriemann(void *E, GEN gN, long prec)
{
  ulong N = itou(gN);
  GEN F = (GEN)E;
  GEN f0 = closure_callgen1prec(F, gen_0, prec);
  GEN f1 = closure_callgen1prec(F, gen_1, prec);
  GEN S = gdivgs(gsub(f0, f1), 2*N);
  return gadd(S, riemannsum((GEN)E, N, prec));
}

GEN
intnumriemann(GEN F, long prec)
{ return limitnum((void*)F, _auxriemann, gen_2, prec); }

void
pardowol(long lim)
{
  pari_sp av = avma;
  parforprime_t S;
  GEN gpres;
  GEN worker = strtoclosure("iswolstenfast", 0);
  parforprime_init(&S, stoi(11), stoi(lim), worker);
  while((gpres = parforprime_next(&S)))
    /* gpres will contain [p,iswolsten(p)] as GENs */
    if(!gequal0(gel(gpres, 2))) pari_printf("p = %Ps\n", gel(gpres, 1));
  set_avma(av);
}

void
pardowol3(ulong lim, ulong STEP)
{
  pari_sp av = avma;
  parforprime_t S;
  GEN gpres, gstep = utoi(STEP);
  GEN worker = strtoclosure("iswolstenfast3", 1, gstep);
  parforprime_init(&S, stoi(11), utoi(lim), worker);
  while((gpres = parforprime_next(&S)))
    /* gpres will contain [p,iswolsten(p)] as GENs */
    if(!gequal0(gel(gpres, 2))) pari_printf("p = %Ps\n", gel(gpres, 1));
  set_avma(av);
}

void
pardowol4(ulong lim)
{
  pari_sp av = avma;
  parforprime_t S;
  GEN gpres;
  GEN worker = strtoclosure("iswolstenfast4", 0);
  parforprime_init(&S, stoi(11), utoi(lim), worker);
  while((gpres = parforprime_next(&S)))
    /* gpres will contain [p,iswolsten(p)] as GENs */
    if(!gequal0(gel(gpres, 2))) pari_printf("p = %Ps\n", gel(gpres, 1));
  set_avma(av);
}

GEN
_parsumpow_worker(GEN gn, GEN s, long prec)
{ return gequal1(gn) ? real_1(prec) : gpow(gn, gneg(s), prec); }

GEN
Z(GEN s, long N, long prec)
{
  pari_sp av = avma;
  GEN worker = strtoclosure("parsumpow_worker", 2, s, utoi(prec));
  GEN S = parsum(gen_1, utoi(N), worker);
  return gc_GEN(av, S);
}

GEN
Z2(GEN s, long N, long prec)
{
  pari_sp av = avma;
  GEN worker = snm_closure(is_entry("parsumpow_worker"), mkvec2(s, utoi(prec)));
  GEN S = parsum(gen_1, utoi(N), worker);
  return gc_GEN(av, S);
}
