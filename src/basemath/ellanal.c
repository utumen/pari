/* Copyright (C) 2010  The PARI group.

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
/**                  L functions of elliptic curves                **/
/**                                                                **/
/********************************************************************/
#include "pari.h"
#include "paripriv.h"

#define DEBUGLEVEL DEBUGLEVEL_ellanal

struct baby_giant
{
  GEN baby, giant, sum;
  GEN bnd, rbnd;
};

/* Generic Buhler-Gross algorithm */

struct bg_data
{
  GEN E, N; /* ell, conductor */
  GEN bnd; /* t_INT; will need all an for n <= bnd */
  ulong rootbnd; /* sqrt(bnd) */
  GEN an; /* t_VECSMALL: cache of an, n <= rootbnd */
  GEN p;  /* t_VECSMALL: primes <= rootbnd */
};

typedef void bg_fun(void*el, GEN n, GEN a);

/* a = a_n, where p = bg->pp[i] divides n, and lasta = a_{n/p}.
 * Call fun(E, N, a_N), for all N, n | N, P^+(N) <= p, a_N != 0,
 * i.e. assumes that fun accumulates a_N * w(N) */

static void
gen_BG_add(void *E, bg_fun *fun, struct bg_data *bg, GEN n, long i, GEN a, GEN lasta)
{
  pari_sp av = avma;
  long j;
  ulong nn = itou_or_0(n);
  if (nn && nn <= bg->rootbnd) bg->an[nn] = itos(a);

  if (signe(a))
  {
    fun(E, n, a);
    j = 1;
  }
  else
    j = i;
  for(; j <= i; j++)
  {
    ulong p = bg->p[j];
    GEN nexta, pn = mului(p, n);
    if (cmpii(pn, bg->bnd) > 0) return;
    nexta = mulis(a, bg->an[p]);
    if (i == j && umodiu(bg->N, p)) nexta = subii(nexta, mului(p, lasta));
    gen_BG_add(E, fun, bg, pn, j, nexta, a);
    set_avma(av);
  }
}

static void
gen_BG_init(struct bg_data *bg, GEN E, GEN N, GEN bnd)
{
  bg->E = E;
  bg->N = N;
  bg->bnd = bnd;
  bg->rootbnd = itou(sqrtint(bnd));
  bg->p = primes_upto_zv(bg->rootbnd);
  bg->an = ellanQ_zv(E, bg->rootbnd);
}

static void
gen_BG_rec(void *E, bg_fun *fun, struct bg_data *bg)
{
  long i, j, lp = lg(bg->p)-1;
  GEN bndov2 = shifti(bg->bnd, -1);
  pari_sp av = avma, av2;
  GEN p;
  forprime_t S;
  (void)forprime_init(&S, utoipos(bg->p[lp]+1), bg->bnd);
  av2 = avma;
  if (DEBUGLEVEL)
    err_printf("1st stage, using recursion for p <= %ld\n", bg->p[lp]);
  for (i = 1; i <= lp; i++)
  {
    ulong pp = bg->p[i];
    long ap = bg->an[pp];
    gen_BG_add(E, fun, bg, utoipos(pp), i, stoi(ap), gen_1);
    set_avma(av2);
  }
  if (DEBUGLEVEL) err_printf("2nd stage, looping for p <= %Ps\n", bndov2);
  while ( (p = forprime_next(&S)) )
  {
    long jmax;
    GEN ap = ellap(bg->E, p);
    pari_sp av3 = avma;
    if (!signe(ap)) continue;

    jmax = itou( divii(bg->bnd, p) ); /* 2 <= jmax <= el->rootbound */
    fun(E, p, ap);
    for (j = 2;  j <= jmax; j++)
    {
      long aj = bg->an[j];
      GEN a, n;
      if (!aj) continue;
      a = mulis(ap, aj);
      n = muliu(p, j);
      fun(E, n, a);
      set_avma(av3);
    }
    set_avma(av2);
    if (abscmpii(p, bndov2) >= 0) break;
  }
  if (DEBUGLEVEL) err_printf("3nd stage, looping for p <= %Ps\n", bg->bnd);
  while ( (p = forprime_next(&S)) )
  {
    GEN ap = ellap(bg->E, p);
    if (!signe(ap)) continue;
    fun(E, p, ap);
    set_avma(av2);
  }
  set_avma(av);
}

/******************************************************************
 *
 * L functions of elliptic curves
 * Pascal Molin (molin.maths@gmail.com) 2014
 *
 ******************************************************************/

struct lcritical
{
  GEN h;    /* real */
  long cprec; /* computation prec */
  long L; /* number of points */
  GEN  K; /* length of series */
  long real;
};

static double
logboundG0(long e, double aY)
{
  double cla, loggam;
  cla = 1 + 1/sqrt(aY);
  if (e) cla = ( cla + 1/(2*aY) ) / (2*sqrt(aY));
  loggam = (e) ? M_LN2-aY : -aY + log( log( 1+1/aY) );
  return log(cla) + loggam;
}

static void
param_points(GEN N, double Y, double tmax, long bprec, long *cprec, long *L,
             GEN *K, double *h)
{
  double D, a, aY, X, logM;
  long d = 2, w = 1;
  tmax *= d;
  D = bprec * M_LN2 + M_PI/4*tmax + 2;
  *cprec = nbits2prec(ceil(D / M_LN2) + 5);
  a = 2 * M_PI / sqrt(gtodouble(N));
  aY = a * cos(M_PI/2*Y);
  logM = 2*M_LN2 + logboundG0(w+1, aY) + tmax * Y * M_PI/2;
  *h = ( 2 * M_PI * M_PI / 2 * Y ) / ( D + logM );
  X = log( D / a);
  *L = ceil( X / *h);
  *K = ceil_safe(dbltor( D / a ));
}

static GEN
vecF2_lk(GEN E, GEN K, GEN rbnd, GEN Q, GEN sleh, long prec)
{
  pari_sp av;
  long l, L  = lg(K)-1;
  GEN a = ellanQ_zv(E, itos(gel(K,1)));
  GEN S = cgetg(L+1, t_VEC);

  for (l = 1; l <= L; l++) gel(S,l) = cgetr(prec);
  av = avma;
  for (l = 1; l <= L; l++)
  {
    GEN e1, Sl, z, zB;
    long aB, b, A, B, Kl = itou(gel(K,l));
    pari_sp av2;
    /* FIXME: could reduce prec here (useful for large prec) */
    e1 = gel(Q, l);
    Sl = real_0(prec);;
    /* baby-step giant step */
    B = A = rbnd[l];
    z = powersr(e1, B); zB = gel(z, B+1);
    av2 = avma;
    for (aB = A*B; aB >= 0; aB -= B)
    {
      GEN s = real_0(prec); /* could change also prec here */
      for (b = B; b > 0; --b)
      {
        long k = aB+b;
        if (k <= Kl && a[k]) s = addrr(s, mulsr(a[k], gel(z, b+1)));
        if (gc_needed(av2, 1)) gerepileall(av2, 2, &s, &Sl);
      }
      Sl = addrr(mulrr(Sl, zB), s);
    }
    affrr(mulrr(Sl, gel(sleh,l)), gel(S, l)); /* to avoid copying all S */
    set_avma(av);
  }
  return S;
}

/* Return C, C[i][j] = Q[j]^i, i = 1..nb */
static void
baby_init(struct baby_giant *bb, GEN Q, GEN bnd, GEN rbnd, long prec)
{
  long i, j, l = lg(Q);
  GEN R, C, r0;
  C = cgetg(l,t_VEC);
  for (i = 1; i < l; ++i)
    gel(C, i) = powersr(gel(Q, i), rbnd[i]);
  R = cgetg(l,t_VEC);
  r0 = real_0(prec);
  for (i = 1; i < l; ++i)
  {
    gel(R, i) = cgetg(rbnd[i]+1, t_VEC);
    gmael(R, i, 1) = cgetr(prec);
    affrr(gmael(C, i, 2),gmael(R, i, 1));
    for (j = 2; j <= rbnd[i]; j++)
    {
      gmael(R, i, j) = cgetr(prec);
      affrr(r0, gmael(R, i, j));
    }
  }
  bb->baby = C; bb->giant = R;
  bb->bnd = bnd; bb->rbnd = rbnd;
}

static long
baby_size(GEN rbnd, long Ks, long prec)
{
  long i, s, m, l = lg(rbnd);
  for (s = 0, i = 1; i < l; ++i)
    s += rbnd[i];
  m = 2*s*prec + 3*l + s;
  if (DEBUGLEVEL)
    err_printf("ellL1: BG_add: %ld words, ellan: %ld words\n", m, Ks);
  return m;
}

static void
ellL1_add(void *E, GEN n, GEN a)
{
  pari_sp av = avma;
  struct baby_giant *bb = (struct baby_giant*) E;
  long j, l = lg(bb->giant);
  for (j = 1; j < l; j++)
    if (cmpii(n, gel(bb->bnd,j)) <= 0)
    {
      ulong r, q = uabsdiviu_rem(n, bb->rbnd[j], &r);
      GEN giant = gel(bb->giant, j), baby = gel(bb->baby, j);
      affrr(addrr(gel(giant, q+1), mulri(gel(baby, r+1), a)), gel(giant, q+1));
      set_avma(av);
    } else break;
}

static GEN
vecF2_lk_bsgs(GEN E, GEN bnd, GEN rbnd, GEN Q, GEN sleh, GEN N, long prec)
{
  struct bg_data bg;
  struct baby_giant bb;
  long k, L = lg(bnd)-1;
  GEN S;
  baby_init(&bb, Q, bnd, rbnd, prec);
  gen_BG_init(&bg, E, N, gel(bnd,1));
  gen_BG_rec((void*) &bb, ellL1_add, &bg);
  S = cgetg(L+1, t_VEC);
  for (k = 1; k <= L; ++k)
  {
    pari_sp av = avma;
    long j, g = rbnd[k];
    GEN giant = gmael(bb.baby, k, g+1), Sl = gmael(bb.giant, k, g);
    for (j = g-1; j >=1; j--) Sl = addrr(mulrr(Sl, giant), gmael(bb.giant,k,j));
    gel(S, k) = gerepileuptoleaf(av, mulrr(gel(sleh,k), Sl));
  }
  return S;
}

static long
_sqrt(GEN x) { pari_sp av = avma; return gc_long(av, itou(sqrtint(x))); }

static GEN
vecF(struct lcritical *C, GEN E)
{
  pari_sp av = avma;
  long prec = C->cprec, Ks = itos_or_0(C->K), L = C->L, l;
  GEN N = ellQ_get_N(E), PiN;
  GEN e = mpexp(C->h), elh = powersr(e, L-1), Q, bnd, rbnd, vec;

  PiN = divrr(Pi2n(1,prec), sqrtr_abs(itor(N, prec)));
  setsigne(PiN, -1); /* - 2Pi/sqrt(N) */
  bnd = gpowers0(invr(e), L-1, C->K); /* bnd[i] = K exp(-(i-1)h) */
  rbnd = cgetg(L+1, t_VECSMALL);
  Q  = cgetg(L+1, t_VEC);
  for (l = 1; l <= L; l++)
  {
    gel(bnd,l) = ceil_safe(gel(bnd,l));
    rbnd[l] = _sqrt(gel(bnd,l)) + 1;
    gel(Q, l) = mpexp(mulrr(PiN, gel(elh, l)));
  }
  if (Ks && baby_size(rbnd, Ks, prec) > (Ks>>1))
    vec = vecF2_lk(E, bnd, rbnd, Q, elh, prec);
  else
    vec = vecF2_lk_bsgs(E, bnd, rbnd, Q, elh, N, prec);
  return gerepileupto(av, vec);
}

/* Lambda function by Fourier inversion. vec is a grid, t a scalar or t_SER */
static GEN
glambda(GEN t, GEN vec, GEN h, long real, long prec)
{
  GEN z, r, e = gexp(gmul(mkcomplex(gen_0,h), t), prec);
  long n = lg(vec)-1, i;

  r = real == 1? gmul2n(real_i(gel(vec, 1)), -1): gen_0;
  z = real == 1? e: gmul(powIs(3), e);
  /* FIXME: summing backward may be more stable */
  for (i = 2; i <= n; i++)
  {
    r = gadd(r, real_i(gmul(gel(vec,i), z)));
    if (i < n) z = gmul(z, e);
  }
  return gmul(mulsr(4, h), r);
}

static GEN
Lpoints(struct lcritical *C, GEN e, double tmax, long bprec)
{
  double h = 0, Y = .97;
  GEN N = ellQ_get_N(e);
  param_points(N, Y, tmax, bprec, &C->cprec, &C->L, &C->K, &h);
  C->real = ellrootno_global(e);
  C->h = rtor(dbltor(h), C->cprec);
  return vecF(C, e);
}

static GEN
Llambda(GEN vec, struct lcritical *C, GEN t, long prec)
{
  GEN lambda = glambda(gprec_w(t, C->cprec), vec, C->h, C->real, C->cprec);
  return gprec_w(lambda, prec);
}

/* 2*(2*Pi)^(-s)*gamma(s)*N^(s/2); */
static GEN
ellgammafactor(GEN N, GEN s, long prec)
{
  GEN c = gpow(divrr(gsqrt(N,prec), Pi2n(1,prec)), s, prec);
  return gmul(gmul2n(c,1), ggamma(s, prec));
}

static GEN
ellL1_eval(GEN e, GEN vec, struct lcritical *C, GEN t, long prec)
{
  GEN g = ellgammafactor(ellQ_get_N(e), gaddgs(gmul(gen_I(),t), 1), prec);
  return gdiv(Llambda(vec, C, t, prec), g);
}

static GEN
ellL1_der(GEN e, GEN vec, struct lcritical *C, GEN t, long der, long prec)
{
  GEN r = polcoef_i(ellL1_eval(e, vec, C, t, prec), der, 0);
  r = gmul(r,powIs(C->real == 1 ? -der: 1-der));
  return gmul(real_i(r), mpfact(der));
}

GEN
ellL1(GEN E, long r, long bitprec)
{
  pari_sp av = avma;
  struct lcritical C;
  long prec = nbits2prec(bitprec);
  GEN e, vec, t;
  if (r < 0)
    pari_err_DOMAIN("ellL1", "derivative order", "<", gen_0, stoi(r));
  e = ellanal_globalred(E, NULL);
  if (r == 0 && ellrootno_global(e) < 0) { set_avma(av); return gen_0; }
  vec = Lpoints(&C, e, 0., bitprec);
  t = r ? scalarser(gen_1, 0, r):  zeroser(0, 0);
  setvalser(t, 1);
  return gerepileupto(av, ellL1_der(e, vec, &C, t, r, prec));
}

GEN
ellanalyticrank(GEN E, GEN eps, long bitprec)
{
  pari_sp av = avma, av2;
  long prec = nbits2prec(bitprec);
  struct lcritical C;
  pari_timer ti;
  GEN e, vec;
  long rk;
  if (DEBUGLEVEL) timer_start(&ti);
  if (!eps)
    eps = real2n(-bitprec/2+1, DEFAULTPREC);
  else
    if (typ(eps) != t_REAL) {
      eps = gtofp(eps, DEFAULTPREC);
      if (typ(eps) != t_REAL) pari_err_TYPE("ellanalyticrank", eps);
    }
  e = ellanal_globalred(E, NULL);
  vec = Lpoints(&C, e, 0., bitprec);
  if (DEBUGLEVEL) timer_printf(&ti, "init L");
  av2 = avma;
  for (rk = C.real>0 ? 0: 1;  ; rk += 2)
  {
    GEN Lrk;
    GEN t = rk ? scalarser(gen_1, 0, rk):  zeroser(0, 0);
    setvalser(t, 1);
    Lrk = ellL1_der(e, vec, &C, t, rk, prec);
    if (DEBUGLEVEL) timer_printf(&ti, "L^(%ld)=%Ps", rk, Lrk);
    if (abscmprr(Lrk, eps) > 0)
      return gerepilecopy(av, mkvec2(stoi(rk), Lrk));
    set_avma(av2);
  }
}

/*        Heegner point computation

   This section is a C version by Bill Allombert of a GP script by
   Christophe Delaunay which was based on a GP script by John Cremona.
   Reference: Henri Cohen's book GTM 239.
*/

static void
heegner_L1_bg(void*E, GEN n, GEN a)
{
  struct baby_giant *bb = (struct baby_giant*) E;
  long j, l = lg(bb->giant);
  for (j = 1; j < l; j++)
    if (cmpii(n, gel(bb->bnd,j)) <= 0)
    {
      ulong r, q = uabsdiviu_rem(n, bb->rbnd[j], &r);
      GEN giant = gel(bb->giant, j), baby = gel(bb->baby, j);
      gaffect(gadd(gel(giant, q+1), gdiv(gmul(gel(baby, r+1), a), n)), gel(giant, q+1));
    }
}

static void
heegner_L1(void*E, GEN n, GEN a)
{
  struct baby_giant *bb = (struct baby_giant*) E;
  long j, l = lg(bb->giant);
  for (j = 1; j < l; j++)
    if (cmpii(n, gel(bb->bnd,j)) <= 0)
    {
      ulong r, q = uabsdiviu_rem(n, bb->rbnd[j], &r);
      GEN giant = gel(bb->giant, j), baby = gel(bb->baby, j);
      GEN ex = mulreal(gel(baby, r+1), gel(giant, q+1));
      affrr(addrr(gel(bb->sum, j), divri(mulri(ex, a), n)), gel(bb->sum, j));
    }
}
/* Return C, C[i][j] = Q[j]^i, i = 1..nb */
static void
baby_init2(struct baby_giant *bb, GEN Q, GEN bnd, GEN rbnd, long prec)
{
  long i, j, l = lg(Q);
  GEN R, C, r0;
  C = cgetg(l,t_VEC);
  for (i = 1; i < l; ++i)
    gel(C, i) = gpowers(gel(Q, i), rbnd[i]);
  R = cgetg(l,t_VEC);
  r0 = mkcomplex(real_0(prec),real_0(prec));
  for (i = 1; i < l; ++i)
  {
    gel(R, i) = cgetg(rbnd[i]+1, t_VEC);
    gmael(R, i, 1) = cgetc(prec);
    gaffect(gmael(C, i, 2),gmael(R, i, 1));
    for (j = 2; j <= rbnd[i]; j++)
    {
      gmael(R, i, j) = cgetc(prec);
      gaffect(r0, gmael(R, i, j));
    }
  }
  bb->baby = C; bb->giant = R;
  bb->bnd = bnd; bb->rbnd = rbnd;
}

/* Return C, C[i][j] = Q[j]^i, i = 1..nb */
static void
baby_init3(struct baby_giant *bb, GEN Q, GEN bnd, GEN rbnd, long prec)
{
  long i, l = lg(Q);
  GEN R, C, S;
  C = cgetg(l,t_VEC);
  for (i = 1; i < l; ++i)
    gel(C, i) = gpowers(gel(Q, i), rbnd[i]);
  R = cgetg(l,t_VEC);
  for (i = 1; i < l; ++i)
    gel(R, i) = gpowers(gmael(C, i, 1+rbnd[i]), rbnd[i]);
  S = cgetg(l,t_VEC);
  for (i = 1; i < l; ++i)
  {
    gel(S, i) = cgetr(prec);
    affrr(real_i(gmael(C, i, 2)), gel(S, i));
  }
  bb->baby = C; bb->giant = R; bb->sum = S;
  bb->bnd = bnd; bb->rbnd = rbnd;
}

/* ymin a t_REAL */
static GEN
heegner_psi(GEN E, GEN N, GEN points, long bitprec)
{
  pari_sp av = avma, av2;
  struct baby_giant bb;
  struct bg_data bg;
  long l, k, L = lg(points)-1, prec = nbits2prec(bitprec)+EXTRAPREC64;
  GEN Q, pi2 = Pi2n(1, prec), bnd, rbnd, bndmax;
  GEN B = divrr(mulur(bitprec,mplog2(DEFAULTPREC)), pi2);

  rbnd = cgetg(L+1, t_VECSMALL); av2 = avma;
  bnd = cgetg(L+1, t_VEC);
  Q  = cgetg(L+1, t_VEC);
  for (l = 1; l <= L; ++l)
  {
    gel(bnd,l) = ceil_safe(divrr(B,imag_i(gel(points, l))));
    rbnd[l] = itou(sqrtint(gel(bnd,l)))+1;
    gel(Q, l) = expIxy(pi2, gel(points, l), prec);
  }
  gerepileall(av2, 2, &bnd, &Q);
  bndmax = gel(bnd,vecindexmax(bnd));
  gen_BG_init(&bg, E, N, bndmax);
  if (bitprec >= 1900)
  {
    GEN S = cgetg(L+1, t_VEC);
    baby_init2(&bb, Q, bnd, rbnd, prec);
    gen_BG_rec((void*)&bb, heegner_L1_bg, &bg);
    for (k = 1; k <= L; ++k)
    {
      pari_sp av2 = avma;
      long j, g = rbnd[k];
      GEN giant = gmael(bb.baby, k, g+1), Sl = real_0(prec);
      for (j = g; j >=1; j--) Sl = gadd(gmul(Sl, giant), gmael(bb.giant,k,j));
      gel(S, k) = gerepileupto(av2, real_i(Sl));
    }
    return gerepileupto(av, S);
  }
  else
  {
    baby_init3(&bb, Q, bnd, rbnd, prec);
    gen_BG_rec((void*)&bb, heegner_L1, &bg);
    return gerepilecopy(av, bb.sum);
  }
}

/*Returns lambda_bad list for one prime p, nv = localred(E, p) */
static GEN
lambda1(GEN E, GEN nv, GEN p, long prec)
{
  pari_sp av;
  GEN res, lp;
  long kod = itos(gel(nv, 2));
  if (kod==2 || kod ==-2) return cgetg(1,t_VEC);
  av = avma; lp = glog(p, prec);
  if (kod > 4)
  {
    long n = Z_pval(ell_get_disc(E), p);
    long j, m = kod - 4, nl = 1 + (m >> 1L);
    res = cgetg(nl, t_VEC);
    for (j = 1; j < nl; j++)
      gel(res, j) = gmul(lp, gsubgs(gdivgu(sqru(j), n), j)); /* j^2/n - j */
  }
  else if (kod < -4)
    res = mkvec2(negr(lp), shiftr(mulrs(lp, kod), -2));
  else
  {
    const long lam[] = {8,9,0,6,0,0,0,3,4};
    long m = -lam[kod+4];
    res = mkvec(divru(mulrs(lp, m), 6));
  }
  return gerepilecopy(av, res);
}

static GEN
lambdalist(GEN E, long prec)
{
  pari_sp ltop = avma;
  GEN glob = ellglobalred(E), plist = gmael(glob,4,1), L = gel(glob,5);
  GEN res, v, D = ell_get_disc(E);
  long i, j, k, l, m, n, np = lg(plist), lr = 1;
  v = cgetg(np, t_VEC);
  for (j = 1, i = 1 ; j < np; ++j)
  {
    GEN p = gel(plist, j);
    if (dvdii(D, sqri(p)))
    {
      GEN la = lambda1(E, gel(L,j), p, prec);
      gel(v, i++) = la;
      lr *= lg(la);
    }
  }
  np = i;
  res = cgetg(lr+1, t_VEC);
  gel(res, 1) = gen_0; n = 1; m = 1;
  for (j = 1; j < np; ++j)
  {
    GEN w = gel(v, j);
    long lw = lg(w);
    for (k = 1; k <= n; k++)
    {
      GEN t = gel(res, k);
      for (l = 1, m = n; l < lw; l++, m+=n)
        gel(res, k + m) = mpadd(t, gel(w, l));
    }
    n = m;
  }
  return gerepilecopy(ltop, res);
}

/* P a t_INT or t_FRAC, return its logarithmic height */
static GEN
heightQ(GEN P, long prec)
{
  long s;
  if (typ(P) == t_FRAC)
  {
    GEN a = gel(P,1), b = gel(P,2);
    P = abscmpii(a,b) > 0 ? a: b;
  }
  s = signe(P);
  if (!s) return real_0(prec);
  if (s < 0) P = negi(P);
  return glog(P, prec);
}

/* t a t_INT or t_FRAC, returns max(1, log |t|), returns a t_REAL */
static GEN
logplusQ(GEN t, long prec)
{
  if (typ(t) == t_INT)
  {
    if (!signe(t)) return real_1(prec);
    t = absi_shallow(t);
  }
  else
  {
    GEN a = gel(t,1), b = gel(t,2);
    if (abscmpii(a, b) < 0) return real_1(prec);
    if (signe(a) < 0) t = gneg(t);
  }
  return glog(t, prec);
}

/* See GTM239, p532, Th 8.1.18
 * Return M such that h_naive <= M */
GEN
hnaive_max(GEN ell, GEN ht)
{
  const long prec = LOWDEFAULTPREC; /* minimal accuracy */
  GEN b2     = ell_get_b2(ell), j = ell_get_j(ell);
  GEN logd   = glog(absi_shallow(ell_get_disc(ell)), prec);
  GEN logj   = logplusQ(j, prec);
  GEN hj     = heightQ(j, prec);
  GEN logb2p = signe(b2)? addrr(logplusQ(gdivgu(b2, 12),prec), mplog2(prec))
                        : real_1(prec);
  GEN mu     = addrr(divru(addrr(logd, logj),6), logb2p);
  return addrs(addrr(addrr(ht, divru(hj,12)), mu), 2);
}

static GEN
qfb_root(GEN Q, GEN vDi)
{
  GEN a2 = shifti(gel(Q, 1),1), b = gel(Q, 2);
  return mkcomplex(gdiv(negi(b),a2),divri(vDi,a2));
}

static GEN
qimag2(GEN Q)
{
  pari_sp av = avma;
  GEN z = gdiv(negi(qfb_disc(Q)), shifti(sqri(gel(Q, 1)),2));
  return gerepileupto(av, z);
}

/***************************************************/
/*Routines for increasing the imaginary parts using*/
/*Atkin-Lehner operators                           */
/***************************************************/

static GEN
qfb_mult(GEN Q, GEN a, GEN b, GEN c, GEN d)
{
  GEN A = gel(Q, 1) , B = gel(Q, 2), C = gel(Q, 3), D = qfb_disc(Q);
  GEN a2 = sqri(a), b2 = sqri(b), c2 = sqri(c), d2 = sqri(d);
  GEN ad = mulii(d, a), bc = mulii(b, c), e = subii(ad, bc);
  GEN W1 = addii(addii(mulii(a2, A), mulii(mulii(c, a), B)), mulii(c2, C));
  GEN W3 = addii(addii(mulii(b2, A), mulii(mulii(d, b), B)), mulii(d2, C));
  GEN W2 = addii(addii(mulii(mulii(shifti(b,1), a), A),
                       mulii(addii(ad, bc), B)),
                 mulii(mulii(shifti(d,1), c), C));
  if (!equali1(e)) {
    W1 = diviiexact(W1,e);
    W2 = diviiexact(W2,e);
    W3 = diviiexact(W3,e);
  }
  return mkqfb(W1, W2, W3, D);
}

#ifdef DEBUG
static void
best_point_old(GEN Q, GEN NQ, GEN f, GEN *u, GEN *v)
{
  long n, k;
  GEN U, c, d, A = gel(f,1), B = gel(f,2), C = gel(f,3), D = qfb_disc(f);
  GEN q = mkqfb(mulii(NQ, C), negi(B), diviiexact(A, NQ), D);
  redimagsl2(q, &U);
  *u = c = gcoeff(U, 1, 1);
  *v = d = gcoeff(U, 2, 1);
  if (equali1(gcdii(mulii(*u, NQ), mulii(*v, Q)))) return;
  for (n = 1;; n++)
  {
    for (k = -n; k <= n; k++)
    {
      *u = addis(c, k); *v = addiu(d, n);
      if (equali1(gcdii(mulii(*u, NQ), mulii(*v, Q)))) return;
      *v = subiu(d, n);
      if (equali1(gcdii(mulii(*u, NQ), mulii(*v, Q)))) return;
      *u = addiu(c, n); *v = addis(d, k);
      if (equali1(gcdii(mulii(*u, NQ), mulii(*v, Q)))) return;
      *u = subiu(c, n);
      if (equali1(gcdii(mulii(*u, NQ), mulii(*v, Q)))) return;
    }
  }
}
/* q(x,y) = ax^2 + bxy + cy^2 */
static GEN
qfb_eval(GEN q, GEN x, GEN y)
{
  GEN a = gel(q,1), b = gel(q,2), c = gel(q,3);
  GEN x2 = sqri(x), y2 = sqri(y), xy = mulii(x,y);
  return addii(addii(mulii(a, x2), mulii(b,xy)), mulii(c, y2));
}
#endif

static long
nexti(long i) { return i>0 ? -i : 1-i; }

/* q0 + i q1 + i^2 q2 */
static GEN
qfmin_eval(GEN q0, GEN q1, GEN q2, long i)
{ return addii(mulis(addii(mulis(q2, i), q1), i), q0); }

/* assume a > 0, return gcd(a,b,c) */
static ulong
gcduii(ulong a, GEN b, GEN c)
{
  a = ugcdiu(b, a);
  return a == 1? 1: ugcdiu(c, a);
}

static void
best_point(GEN Q, GEN NQ, GEN f, GEN *pu, GEN *pv)
{
  GEN a = mulii(NQ, gel(f,3)), b = negi(gel(f,2)), c = diviiexact(gel(f,1), NQ);
  GEN D = qfb_disc(f);
  GEN U, qr = redimagsl2(mkqfb(a, b, c, D), &U);
  GEN A = gel(qr,1), B = gel(qr,2), A2 = shifti(A,1), AA4 = sqri(A2);
  GEN V, best;
  long y;

  D = absi_shallow(D);
  /* 4A qr(x,y) = (2A x + By)^2 + D y^2
   * Write x = x0(y) + i, where x0 is an integer minimum
   * (the smallest in case of tie) of x-> qr(x,y), for given y.
   * 4A qr(x,y) = ((2A x0 + By)^2 + Dy^2) + 4A i (2A x0 + By) + 4A^2 i^2
   *            = q0(y) + q1(y) i + q2 i^2
   * Loop through (x,y), y>0 by (roughly) increasing values of qr(x,y) */

  /* We must test whether [X,Y]~ := U * [x,y]~ satisfy (X NQ, Y Q) = 1
   * This is equivalent to (X,Y) = 1 (note that (X,Y) = (x,y)), and
   * (X, Q) = (Y, NQ) = 1.
   * We have U * [x0+i, y]~ = U * [x0,y]~ + i U[,1] =: V0 + i U[,1] */

  /* try [1,0]~ = first minimum */
  V = gel(U,1); /* U *[1,0]~ */
  *pu = gel(V,1);
  *pv = gel(V,2);
  if (is_pm1(gcdii(*pu, Q)) && is_pm1(gcdii(*pv, NQ))) return;

  /* try [0,1]~ = second minimum */
  V = gel(U,2); /* U *[0,1]~ */
  *pu = gel(V,1);
  *pv = gel(V,2);
  if (is_pm1(gcdii(*pu, Q)) && is_pm1(gcdii(*pv, NQ))) return;

  /* (X,Y) = (1, \pm1) always works. Try to do better now */
  best = subii(addii(a, c), absi_shallow(b));
  *pu = gen_1;
  *pv = signe(b) < 0? gen_1: gen_m1;

  for (y = 1;; y++)
  {
    GEN Dy2, r, By, x0, q0, q1, V0;
    long i;
    if (y > 1)
    {
      if (gcduii(y, gcoeff(U,1,1),  Q) != 1) continue;
      if (gcduii(y, gcoeff(U,2,1), NQ) != 1) continue;
    }
    Dy2 = mulii(D, sqru(y));
    if (cmpii(Dy2, best) >= 0) break; /* we won't improve. STOP */
    By = muliu(B,y), x0 = truedvmdii(negi(By), A2, &r);
    if (cmpii(r, A) >= 0) { x0 = subiu(x0,1); r = subii(r, A2); }
    /* (2A x + By)^2 + Dy^2, minimal at x = x0. Assume A2 > 0 */
    /* r = 2A x0 + By */
    q0 = addii(sqri(r), Dy2); /* minimal value for this y, at x0 */
    if (cmpii(q0, best) >= 0) continue; /* we won't improve for this y */
    q1 = shifti(mulii(A2, r), 1);

    V0 = ZM_ZC_mul(U, mkcol2(x0, utoipos(y)));
    for (i = 0;; i = nexti(i))
    {
      pari_sp av2 = avma;
      GEN x, N = qfmin_eval(q0, q1, AA4, i);
      if (cmpii(N , best) >= 0) break;
      x = addis(x0, i);
      if (ugcdiu(x, y) == 1)
      {
        GEN u, v;
        V = ZC_add(V0, ZC_z_mul(gel(U,1), i)); /* [X, Y] */
        u = gel(V,1);
        v = gel(V,2);
        if (is_pm1(gcdii(u, Q)) && is_pm1(gcdii(v, NQ)))
        {
          *pu = u;
          *pv = v;
          best = N; break;
        }
      }
      set_avma(av2);
    }
  }
#ifdef DEBUG
  {
    GEN oldu, oldv, F = mkqfb(a, b, c, qfb_disc(f));
    best_point_old(Q, NQ, f, &oldu, &oldv);
    if (!equalii(oldu, *pu) || !equalii(oldv, *pv))
    {
      if (!equali1(gcdii(mulii(*pu, NQ), mulii(*pv, Q))))
        pari_err_BUG("best_point (gcd)");
      if (cmpii(qfb_eval(F, *pu,*pv), qfb_eval(F, oldu, oldv)) > 0)
      {
        pari_warn(warner, "%Ps,%Ps,%Ps, %Ps > %Ps",
                          Q,NQ,f, mkvec2(*pu,*pv), mkvec2(oldu,oldv));
        pari_err_BUG("best_point (too large)");
      }
    }
  }
#endif
}

static GEN
best_lift(GEN Q, GEN NQ, GEN f)
{
  GEN a, b, c, d, dQ, cNQ;
  best_point(Q, NQ, f, &c, &d);
  dQ = mulii(d, Q); cNQ = mulii(NQ, c);
  (void)bezout(dQ, cNQ, &a, &b);
  return qfb_mult(f, dQ, b, mulii(negi(Q),cNQ), mulii(a,Q));
}

static GEN
lift_points(GEN listQ, GEN f, GEN *pt, GEN *pQ)
{
  pari_sp av = avma;
  GEN yf = gen_0, tf = NULL, Qf = NULL;
  long k, l = lg(listQ);
  for (k = 1; k < l; ++k)
  {
    GEN c = gel(listQ, k), Q = gel(c,1), NQ = gel(c,2);
    GEN t = best_lift(Q, NQ, f), y = qimag2(t);
    if (gcmp(y, yf) > 0) { yf = y; Qf = Q; tf = t; }
  }
  *pt = tf; *pQ = Qf; return gc_all(av, 3, &yf, pt, pQ);
}

/***************************/
/*         Twists          */
/***************************/

static GEN
ltwist1(GEN E, GEN d, long bitprec)
{
  pari_sp av = avma;
  GEN Ed = elltwist(E, d), z = ellL1(Ed, 0, bitprec);
  obj_free(Ed); return gerepileuptoleaf(av, z);
}

/* Return O_re*c(E)/(4*O_vol*|E_t|^2) */

static GEN
heegner_indexmult(GEN om, long t, GEN tam, long prec)
{
  pari_sp av = avma;
  GEN Ovr = gabs(imag_i(gel(om, 2)), prec); /* O_vol/O_re, t_REAL */
  return gerepileupto(av, divru(divir(tam, Ovr), 4*t*t));
}

/* omega(gcd(D, N)), given faN = factor(N) */
static long
omega_N_D(GEN faN, ulong D)
{
  GEN P = gel(faN, 1);
  long i, l = lg(P), w = 0;
  for (i = 1; i < l; i++)
    if (dvdui(D, gel(P,i))) w++;
  return w;
}

static GEN
heegner_indexmultD(GEN faN, GEN a, long D, GEN sqrtD)
{
  pari_sp av = avma;
  GEN c;
  long w;
  switch(D)
  {
    case -3: w = 9; break;
    case -4: w = 4; break;
    default: w = 1;
  }
  c = shifti(stoi(w), omega_N_D(faN,-D)); /* (w(D)/2)^2 * 2^omega(gcd(D,N)) */
  return gerepileupto(av, mulri(mulrr(a, sqrtD), c));
}

static GEN
nf_to_basis(GEN nf, GEN x)
{
  x = nf_to_scalar_or_basis(nf, x);
  if (typ(x)!=t_COL)
    x = scalarcol(x, nf_get_degree(nf));
  return x;
}

static GEN
etnf_to_basis(GEN et, GEN x)
{
  long i, l = lg(et);
  GEN V = cgetg(l, t_VEC);
  for (i = 1; i < l; i++)
    gel(V,i) = nf_to_basis(gel(et,i), x);
  return shallowconcat1(V);
}

static GEN
etnf_get_M(GEN et)
{
  long i, l = lg(et);
  GEN V = cgetg(l, t_VEC);
  for (i = 1; i < l; i++)
    gel(V,i)=nf_get_M(gel(et,i));
  return shallowmatconcat(diagonal(V));
}

static long
etnf_get_varn(GEN et)
{
  return nf_get_varn(gel(et,1));
}

static GEN
heegner_descent_try_point(GEN nfA, GEN z, GEN den, long prec)
{
  pari_sp av = avma;
  GEN etal = gel(nfA,1), A = gel(nfA,2), cb = gel(nfA,3);
  GEN al = gel(nfA,4), th = gel(nfA, 5);
  GEN et = gel(etal,1), zk = gel(etal, 2), T = gel(etal,3);
  GEN M = etnf_get_M(et);
  long i, j, n = lg(th)-1, l = lg(al);
  GEN u2 = gsqr(gel(cb,1)), r = gel(cb,2);
  GEN zz = gdiv(gsub(z,r), u2);
  GEN be = cgetg(n+1, t_COL);
  for (j = 1; j < l; j++)
  {
    GEN aj = gel(al, j), Aj = gel(A,j);
    for (i = 1; i <= n; i++)
      gel(be,i) = gsqrt(gmul(gsub(zz, gel(th,i)), gel(aj,i)), prec);
    for (i = 0; i <= (1<<(n-1))-1; i++)
    {
      long eps;
      GEN s = gmul(den, RgM_solve_realimag(M, be));
      GEN S = grndtoi(s, &eps), V, S2;
      gel(be,1+odd(i)) = gneg(gel(be,1+odd(i)));
      if (eps > -7) continue;
      S2 = QXQ_sqr(RgV_RgC_mul(zk, S), T);
      V = gdiv(QXQ_mul(S2, Aj, T), sqri(den));
      if (typ(V) != t_POL || degpol(V) != 1) continue;
      if (gequalm1(gel(V,3)))
        return gerepileupto(av,gadd(gmul(gel(V,2),u2),r));
    }
  }
  return gc_NULL(av);
}

static GEN
heegner_try_point(GEN E, GEN nfA, GEN lambdas, GEN ht, GEN z, long prec)
{
  long l = lg(lambdas);
  long i, eps;
  GEN P = real_i(pointell(E, z, prec)), x = gel(P,1);
  GEN rh = subrr(ht, shiftr(ellheightoo(E, P, prec),1));
  for (i = 1; i < l; ++i)
  {
    GEN logd = shiftr(gsub(rh, gel(lambdas, i)), -1);
    GEN d, approxd = gexp(logd, prec);
    d = grndtoi(approxd, &eps);
    if (signe(d) > 0 && eps<-10)
    {
      GEN X, ylist;
      if (DEBUGLEVEL > 2)
        err_printf("\nTrying lambda number %ld, logd=%Ps, approxd=%Ps\n", i, logd, approxd);
      X = heegner_descent_try_point(nfA, x, d, prec);
      if (X)
      {
        ylist = ellordinate(E, X, prec);
        if (lg(ylist) > 1)
        {
          GEN P = mkvec2(X, gel(ylist, 1));
          GEN hp = ellheight(E,P,prec);
          if (signe(hp) && cmprr(hp, shiftr(ht,1)) < 0 && cmprr(hp, shiftr(ht,-1)) > 0)
            return P;
          if (DEBUGLEVEL)
            err_printf("found non-Heegner point %Ps\n", P);
        }
      }
    }
  }
  return NULL;
}

static GEN
heegner_find_point(GEN e, GEN nfA, GEN om, GEN ht, GEN z1, long k, long prec)
{
  GEN lambdas = lambdalist(e, prec);
  pari_sp av = avma;
  long m;
  GEN Ore = gel(om, 1), Oim = gel(om, 2);
  if (DEBUGLEVEL)
    err_printf("%ld*%ld multipliers to test: ",k,lg(lambdas)-1);
  for (m = 0; m < k; m++)
  {
    GEN P, z2 = divru(addrr(z1, mulsr(m, Ore)), k);
    if (DEBUGLEVEL > 2)
      err_printf("%ld ",m);
    P = heegner_try_point(e, nfA, lambdas, ht, z2, prec);
    if (P) return P;
    if (signe(ell_get_disc(e)) > 0)
    {
      z2 = gadd(z2, gmul2n(Oim, -1));
      P = heegner_try_point(e, nfA, lambdas, ht, z2, prec);
      if (P) return P;
    }
    set_avma(av);
  }
  pari_err_BUG("ellheegner, point not found");
  return NULL; /* LCOV_EXCL_LINE */
}

/* N > 1, fa = factor(N), return factor(4*N) */
static GEN
fa_shift2(GEN fa)
{
  GEN P = gel(fa,1), E = gel(fa,2);
  if (absequaliu(gcoeff(fa,1,1), 2))
  {
    E = shallowcopy(E);
    gel(E,1) = addiu(gel(E,1), 2);
  }
  else
  {
    P = shallowconcat(gen_2, P);
    E = shallowconcat(gen_2, E);
  }
  return mkmat2(P, E);
}

/* P = prime divisors of N(E). Return the product of primes p in P, a_p != -1
 * HACK: restrict to small primes since large ones won't divide our C-long
 * discriminants */
static GEN
get_bad(GEN E, GEN P)
{
  long k, l = lg(P), ibad = 1;
  GEN B = cgetg(l, t_VECSMALL);
  for (k = 1; k < l; k++)
  {
    GEN p = gel(P,k);
    long pp = itos_or_0(p);
    if (!pp) break;
    if (! equalim1(ellap(E,p))) B[ibad++] = pp;
  }
  setlg(B, ibad); return ibad == 1? NULL: zv_prod_Z(B);
}

/* list of pairs [Q,N/Q], where Q | N and gcd(Q,N/Q) = 1 */
static GEN
find_div(GEN N, GEN faN)
{
  GEN listQ = divisors(faN);
  long j, k, l = lg(listQ);

  gel(listQ, 1) = mkvec2(gen_1, N);
  for (j = k = 2; k < l; ++k)
  {
    GEN Q = gel(listQ, k), NQ = diviiexact(N, Q);
    if (is_pm1(gcdii(Q,NQ))) gel(listQ, j++) = mkvec2(Q,NQ);
  }
  setlg(listQ, j); return listQ;
}

static long
testDisc(GEN bad, long d) { return !bad || ugcdiu(bad, -d) == 1; }
/* bad = product of bad primes. Return the NDISC largest fundamental
 * discriminants D < d such that (D,bad) = 1 and d is a square mod 4N */
static GEN
listDisc(GEN fa4N, GEN bad, long d, long ndisc)
{
  GEN v = cgetg(ndisc+1, t_VECSMALL);
  pari_sp av = avma;
  long j = 1;
  for(;;)
  {
    d -= odd(d)? 1: 3;
    if (testDisc(bad,d) && unegisfundamental(-d) && Zn_issquare(stoi(d), fa4N))
    {
      v[j++] = d;
      if (j > ndisc) break;
    }
    set_avma(av);
  }
  set_avma(av); return v;
}
/* L = vector of [q1,q2] or [q1,q2,q2']
 * cd = (b^2 - D)/(4N) */
static void
listfill(GEN N, GEN b, GEN c, GEN d, GEN D, GEN L, long *s)
{
  long k, l = lg(L);
  GEN add, frm2, a = mulii(d, N), V = mkqfb(a,b,c,D), frm = qfbred_i(V);
  for (k = 1; k < l; ++k)
  { /* Lk = [v,frm] or [v,frm,frm2] */
    GEN Lk = gel(L,k);
    long i;
    for (i = 2; i < lg(Lk); i++) /* 1 or 2 elements */
      if (gequal(frm, gel(Lk,i)))
      {
        GEN v = gel(Lk, 1);
        if (cmpii(a, gel(v,1)) < 0) gel(Lk,1) = V;
        return;
      }
  }
  frm2 = qfbred_i(mkqfb(d, negi(b), mulii(c,N), D));
  add = gequal(frm, frm2)? mkvec2(V,frm): mkvec3(V,frm,frm2);
  vectrunc_append(L, add);
  *s += lg(add) - 2;
}
/* faN4 = factor(4*N) */
static GEN
listheegner(GEN N, GEN faN4, GEN listQ, GEN D)
{
  pari_sp av = avma;
  const long kmin = 30;
  long h = itos(quadclassno(D));
  GEN ymin, b = Zn_sqrt(D, faN4), L = vectrunc_init(h+1);
  long l, k, s = 0;
  for (k = 0; k < kmin || s < h; k++)
  {
    GEN bk = addii(b, mulsi(2*k, N));
    GEN C = diviiexact(shifti(subii(sqri(bk), D), -2), N);
    GEN div = divisors(C);
    long i, l = lg(div);
    for (i = 1; i < l; i++)
    {
      GEN d = gel(div, i), c = gel(div, l-i); /* cd = C */
      listfill(N, bk, c, d, D, L, &s);
    }
  }
  l = lg(L); ymin = NULL;
  for (k = 1; k < l; k++)
  {
    GEN t, Q, Lk = gel(L,k), f = gel(Lk,1);
    GEN y = lift_points(listQ, f, &t, &Q);
    gel(L, k) = mkvec3(t, stoi(lg(Lk) - 2), Q);
    if (!ymin || gcmp(y, ymin) < 0) ymin = y;
  }
  if (DEBUGLEVEL > 1)
    err_printf("Disc %Ps : N*ymin = %Pg\n", D,
                           gmul(gsqrt(ymin, DEFAULTPREC),N));
  return gerepilecopy(av, mkvec3(ymin, L, D));
}

/* Q | N, P = prime divisors of N, R[i] = local epsilon-factor at P[i].
 * Return \prod_{p | Q} R[i] */
static long
rootno(GEN Q, GEN P, GEN R)
{
  long s = 1, i, l = lg(P);
  for (i = 1; i < l; i++)
    if (dvdii(Q, gel(P,i))) s *= R[i];
  return s;
}

static void
heegner_find_disc(GEN *points, GEN *coefs, long *pind, GEN E,
                  GEN indmult, long ndisc, long prec)
{
  long d = 0;
  GEN faN4, bad, N, faN, listQ, listR;

  ellQ_get_Nfa(E, &N, &faN);
  faN4 = fa_shift2(faN);
  listQ = find_div(N, faN);
  bad = get_bad(E, gel(faN, 1));
  listR = gel(obj_check(E, Q_ROOTNO), 2);
  for(;;)
  {
    pari_sp av = avma;
    GEN list, listD = listDisc(faN4, bad, d, ndisc);
    long k, l = lg(listD);
    list = cgetg(l, t_VEC);
    for (k = 1; k < l; ++k)
      gel(list, k) = listheegner(N, faN4, listQ, stoi(listD[k]));
    list = vecsort0(list, gen_1, 0);
    for (k = l-1; k > 0; --k)
    {
      long bprec = 8;
      GEN Lk = gel(list,k), D = gel(Lk,3);
      GEN sqrtD = sqrtr_abs(itor(D, prec)); /* sqrt(|D|) */
      GEN indmultD = heegner_indexmultD(faN, indmult, itos(D), sqrtD);
      do
      {
        GEN mulf, indr;
        pari_timer ti;
        if (DEBUGLEVEL) timer_start(&ti);
        mulf = ltwist1(E, D, bprec+expo(indmultD));
        if (DEBUGLEVEL) timer_printf(&ti,"ellL1twist");
        indr = mulrr(indmultD, mulf);
        if (DEBUGLEVEL) err_printf("Disc = %Ps, Index^2 = %Ps\n", D, indr);
        if (signe(indr)>0 && expo(indr) >= -1) /* indr >=.5 */
        {
          long e, i, l;
          GEN pts, cfs, L, indi = grndtoi(sqrtr_abs(indr), &e);
          if (e > expi(indi)-7)
          {
            bprec++;
            pari_warn(warnprec, "ellL1",bprec);
            continue;
          }
          *pind = itos(indi);
          L = gel(Lk, 2); l = lg(L);
          pts = cgetg(l, t_VEC);
          cfs = cgetg(l, t_VECSMALL);
          for (i = 1; i < l; ++i)
          {
            GEN P = gel(L,i), z = gel(P,2), Q = gel(P,3); /* [1 or 2, Q] */
            long c;
            gel(pts, i) = qfb_root(gel(P,1), sqrtD);
            c = rootno(Q, gel(faN,1), listR);
            if (!equali1(z)) c *= 2;
            cfs[i] = c;
          }
          if (DEBUGLEVEL)
            err_printf("N = %Ps, ymin*N = %Ps\n",N,
                       gmul(gsqrt(gel(Lk, 1), prec),N));
          *coefs = cfs; *points = pts; return;
        }
      } while(0);
    }
    d = listD[l-1]; set_avma(av);
  }
}

GEN
ellanal_globalred_all(GEN e, GEN *cb, GEN *N, GEN *tam)
{
  GEN E = ellanal_globalred(e, cb), red = obj_check(E, Q_GLOBALRED);
  *N = gel(red, 1);
  *tam = gel(red,2);
  if (signe(ell_get_disc(E))>0) *tam = shifti(*tam,1);
  return E;
}

static GEN
vecelnfembed(GEN x, GEN M, GEN et)
{ pari_APPLY_same(gmul(M, etnf_to_basis(et, gel(x,i)))) }

static GEN
QXQV_inv(GEN x, GEN T)
{ pari_APPLY_same(QXQ_inv(gel(x,i), T)) }

static GEN
etnfnewprec(GEN x, long prec)
{ pari_APPLY_same(nfnewprec(gel(x,i),prec)) }

static GEN
vec_etnf_to_basis(GEN et, GEN x)
{ pari_APPLY_same(etnf_to_basis(et,gel(x,i))) }

static GEN
makenfA(GEN sel, GEN A, GEN cb)
{
  GEN etal = gel(sel,1), T = gel(etal,3);
  GEN et = gel(etal,1), M = etnf_get_M(et);
  long v = etnf_get_varn(et);
  GEN al = vecelnfembed(A, M, et);
  GEN th = gmul(M, etnf_to_basis(et, pol_x(v)));
  return mkvec5(etal,QXQV_inv(A, T),cb,al,th);
}

GEN
ellheegner(GEN E)
{
  pari_sp av = avma;
  GEN z, P, ht, points, coefs, s, om, indmult;
  GEN sel, etal, et, cbb, A, dAi, T, Ag, At;
  long ind, indx, lint, k, l, wtor, etor, ndisc, ltors2, selrank;
  long bitprec = 16, prec = nbits2prec(bitprec) + EXTRAPRECWORD;
  pari_timer ti;
  GEN N, cb, tam, torsion, nfA;
  E = ellanal_globalred_all(E, &cb, &N, &tam);
  if (ellrootno_global(E) == 1)
    pari_err_DOMAIN("ellheegner", "(analytic rank)%2","=",gen_0,E);
  torsion = elltors(E);
  wtor = itos( gel(torsion,1) ); /* #E(Q)_tor */
  etor = wtor > 1? itou(gmael(torsion, 2, 1)): 1; /* exponent of E(Q)_tor */
  sel = ell2selmer_basis(E, &cbb, prec);
  etal = gel(sel,1); A = gel(sel,2); et = gel(etal,1); T = gel(etal,3);
  ltors2 = lg(et)-2; selrank = lg(A)-1;
  Ag = selrank > ltors2+1 ? pol_1(etnf_get_varn(et)): gel(A,selrank);
  At = vecslice(A,1,ltors2);
  dAi = gsupnorm(vec_etnf_to_basis(et,A),prec);
  while (1)
  {
    GEN hnaive, l1;
    long bitneeded;
    if (DEBUGLEVEL) timer_start(&ti);
    l1 = ellL1(E, 1, bitprec);
    if (DEBUGLEVEL) timer_printf(&ti,"ellL1");
    if (expo(l1) < 1 - bitprec/2)
      pari_err_DOMAIN("ellheegner", "analytic rank",">",gen_1,E);
    om = ellR_omega(E,prec);
    ht = divrr(mulru(l1, wtor * wtor), mulri(gel(om,1), tam));
    if (DEBUGLEVEL) err_printf("Expected height=%Ps\n", ht);
    hnaive = hnaive_max(E, ht);
    if (DEBUGLEVEL) err_printf("Naive height <= %Ps\n", hnaive);
    hnaive = gadd(shiftr(hnaive,-1),glog(dAi,prec));
    bitneeded = itos(gceil(divrr(hnaive, mplog2(prec)))) + 32;
    if (DEBUGLEVEL) err_printf("precision = %ld\n", bitneeded);
    if (bitprec>=bitneeded) break;
    bitprec = bitneeded;
    prec = nbits2prec(bitprec) + EXTRAPRECWORD;
  }
  indmult = heegner_indexmult(om, wtor, tam, prec);
  ndisc = maxss(10, (long) rtodbl(ht)/10);
  heegner_find_disc(&points, &coefs, &ind, E, indmult, ndisc, prec);
  if (DEBUGLEVEL) timer_start(&ti);
  s = heegner_psi(E, N, points, bitprec);
  if (DEBUGLEVEL) timer_printf(&ti,"heegner_psi");
  l = lg(points);
  z = mulsr(coefs[1], gel(s, 1));
  for (k = 2; k < l; ++k) z = addrr(z, mulsr(coefs[k], gel(s, k)));
  z = gsub(z, gmul(gel(om,1), ground(gdiv(z, gel(om,1)))));
  if (DEBUGLEVEL) err_printf("z=%.*Pg\n",nbits2ndec(bitprec), z);
  lint = wtor > 1 ? ugcd(ind, etor): 1;
  indx = lint*2*ind;
  if (vals(indx) >= vals(etor))
    A = mkvec(Ag);
  else
    A = mkvec2(Ag, QXQ_mul(Ag, gel(At,1), T));
  gmael(sel,1,1) = etnfnewprec(et, prec);
  nfA = makenfA(sel, A, cbb);
  P = heegner_find_point(E, nfA, om, ht, gmulsg(2*lint, z), indx, prec);
  if (DEBUGLEVEL) timer_printf(&ti,"heegner_find_point");
  if (cb) P = ellchangepointinv(P, cb);
  return gerepilecopy(av, P);
}

/* Modular degree */

static GEN
ellisobound(GEN e)
{
  GEN M = gel(ellisomat(e,0,1),2);
  return vecmax(gel(M,1));
}
/* 4Pi^2 / E.area */
static GEN
getA(GEN E, long prec) { return mpdiv(sqrr(Pi2n(1,prec)), ellR_area(E, prec)); }

/* Modular degree of elliptic curve e over Q, assuming Manin constant = 1
 * (otherwise multiply by square of Manin constant). */
GEN
ellmoddegree(GEN E)
{
  pari_sp av = avma;
  GEN N, tam, mc2, d;
  long b;
  E = ellanal_globalred_all(E, NULL, &N, &tam);
  mc2 = sqri(ellisobound(E));
  b = expi(mulii(N, mc2)) + maxss(0, expo(getA(E, LOWDEFAULTPREC))) + 16;
  for(;;)
  {
    long prec = nbits2prec(b), e, s;
    GEN deg = mulri(mulrr(lfunellmfpeters(E, b), getA(E, prec)), mc2);
    d = grndtoi(deg, &e);
    if (DEBUGLEVEL) err_printf("ellmoddegree: %Ps, bit=%ld, err=%ld\n",deg,b,e);
    s = expo(deg);
    if (e <= -8 && s <= b-8) return gerepileupto(av, gdiv(d,mc2));
    b = maxss(s, b+e) + 16;
  }
}

/*******************************************************************/
/*                     MONSKY CONSTRUCTIONS                        */
/*                                                                 */
/*          Initial 1996 GP script by A. E. Robatino,              */
/*        Translated into modern Pari/GP by R. Rathburn,           */
/*        Improved and modified by B. Allombert and H. Cohen       */
/*******************************************************************/

GEN
triples(long D)
{
  GEN L = mklist();
  long B = itos(sqrtint(stoi((-D)/3))), a, b;
  for (b = 0; b <= B/2; b++)
  {
    long q = b*b - (D >> 2), sq = itos(sqrtint(stoi(q)));
    for (a = maxss(1, 2*b); a <= sq; a++)
    {
      if (q%a == 0)
      {
        long c = q/a;
        if (cgcd(cgcd(a, b), c) == 1) listput0(L, mkvecsmall3(a, b, c), 0);
      }
    }
  }
  return gtovec(L);
}

static GEN
mod8matrix(GEN triple)
{
  GEN M;
  long l = triple[1]&7, m = triple[2]&7, n = triple[3]&7;
  long swaplandn = (l&1) == 0, lt = swaplandn ? n : l;
  long r = -1, test = 0, discr = l*n - m*m, tmp, p;
  while(!test)
  {
    r++; tmp = (lt - discr*r*r)&7;
    if (tmp == 0 || tmp == 1 || tmp == 4) test = 1;
  }
  p = itos(centerlift(ginv(gmodulss(lt, 8))));
  p = ((itos(sqrtint(stoi(tmp))) - m*r)*p)&7;
  if (swaplandn) { tmp = p; p = r; r = tmp; }
  M = cgetg(3, t_MAT);
  gel(M, 1) = cgetg(3, t_COL); gel(M, 2) = cgetg(3, t_COL);
  gcoeff(M, 1, 1) = stoi(p&7);
  gcoeff(M, 1, 2) = stoi((-(m*p + n*r))&7);
  gcoeff(M, 2, 1) = stoi(r&7);
  gcoeff(M, 2, 2) = stoi((l*p + m*r)&7);
  return M;
}

static GEN
liftmatrix(GEN Mm, long n)
{
  long LD = LOWDEFAULTPREC;
  GEN g1 = matid(2), g2 = matid(2), M = gcopy(Mm), a, b, c, d, tmp, tmp2;
  while (!gequal0(c = gcoeff(M, 2, 1)))
  {
    a = gcoeff(M, 1, 1);
    if (gequal0(a) || gcmpgs(gabs(gdiv(c, a), LD), 1) < 0)
    {
      tmp = mkmat22(gen_0, gen_1, gen_m1, gen_0);
      M = gmul(tmp, M); g1 = gmul(tmp, g1);
    }
    tmp = mkmat22(gen_1, gen_0, gneg(ground(gdiv(gcoeff(M, 2, 1), gcoeff(M, 1, 1)))), gen_1);
    M = gmul(tmp, M); g1 = gmul(tmp, g1);
  }
  while (!gequal0(b = gcoeff(M, 1, 2)))
  {
    a = gcoeff(M, 1, 1);
    if (gequal0(a) || gcmpgs(gabs(gdiv(b, a), LD), 1) < 0)
    {
      tmp = mkmat22(gen_0, gen_1, gen_m1, gen_0);
      M = gmul(M, tmp); g2 = gmul(g2, tmp);
    }
    tmp = mkmat22(gen_1, gneg(ground(gdiv(gcoeff(M, 1, 2), gcoeff(M, 1, 1)))), gen_0, gen_1);
    M = gmul(M, tmp); g2 = gmul(g2, tmp);
  }
  tmp = mkmat22(gen_1, gen_0, gneg(ground(gdiv(gcoeff(M, 2, 1), gcoeff(M, 1, 1)))), gen_1);
  M = gmul(tmp, M); g1 = gmul(tmp, g1);
  a = gcoeff(M, 1, 1); d = gcoeff(M, 2, 2);
  tmp2 = gmul(gsubgs(gmul(a, d), 1), gcdext0(d, stoi(-n)));
  tmp = mkmat22(gsub(a, gel(tmp2, 1)), gneg(gel(tmp2, 2)), stoi(n), d);
  return gmul(gmul(ginv(g1), tmp), ginv(g2));
}

static GEN
fcubedandf1cubedandf2cubed(GEN z, long prec)
{
  GEN e = gpowgs(eta0(z, 1, prec), 3);
  GEN f = gmul(gexp(gmul2n(gmul(negr(mppi(prec)), gen_I()), -3), prec), gpowgs(eta0(gdivgs(gaddgs(z, 1), 2), 1, prec), 3));
  GEN f1 = gpowgs(eta0(gmul2n(z, -1), 1, prec), 3);
  return mkvec3(gdiv(f, e), gdiv(f1, e), gmul(gsqrt(stoi(8), prec), gdiv(gsqr(e), gmul(f, f1))));
}

static GEN
etatwed(GEN a, long prec)
{
  return gpowgs(eta0(a, 1, prec), 12);
}

static GEN
getylowheeg(GEN a, GEN b, long D)
{
  GEN z, f, f1, e, fsq, f1sq, esq;
  long prec = nbits2prec(64);
  z = gdiv(gadd(gneg(b), gmul(gen_I(), gsqrt(stoi(2*D), prec))), a);
  f = etatwed(gmul2n(gaddgs(z, 1), -1), prec);
  f1 = etatwed(gmul2n(z, -1), prec); e = etatwed(z, prec);
  fsq = gsqr(f); f1sq = gsqr(f1); esq = gsqr(e);
  return gdiv(gmul(gneg(gsqrt(gen_2, prec)), gadd(gmul2n(gmul(f1sq, gsqr(fsq)), -4), gmul2n(gpowgs(esq, 3), 8))), gmul(gmul(gmul(fsq, f1), e), gadd(f1sq, gmul2n(esq, 4))));
}

GEN
f1sixed(GEN z, long prec)
{
  GEN q0, q, y = gen_1, y2 = gen_1, qn = gen_1, ps = gen_1, tmp;
  long sig = 1, fl = 1, l, n;
  q0 = gexp(gdivgs(gmul(gmul(mppi(prec), gen_I()), z), 4), prec);
  q = gpowgs(q0, 4); l =  -itos(bitprecision00(q, NULL));
  for (n = 1; ; n++)
  {
    qn = gmul(qn, q); ps = gmul(ps, qn); sig = -sig;
    tmp = gmulsg(2*n + 1, ps); y = sig > 0 ? gadd(y, tmp) : gsub(y, tmp);
    if (fl)
    {
      tmp = gmulsg(2*n + 1, gsqr(ps));
      y2 = sig > 0 ? gadd(y2, tmp) : gsub(y2, tmp);
    }
    if (fl && (2*gexpo(ps) - gexpo(y2) < l)) fl = 0;
    if (gexpo(ps) - gexpo(y) < l)
      return gdiv(gsqr(gdiv(y, y2)), q0);
  }
  return NULL; /* LCOV_EXCL_LINE */
}

static GEN
twoisogeny(GEN b, GEN p)
{
  GEN x = gel(p, 1), y = gel(p, 2);
  return mkvec2(gsqr(gdiv(y, x)), gmul(y, gsubsg(1, gdiv(b, gsqr(x)))));
}

static GEN
goodform(GEN triple, long D)
{
  GEN tmp;
  long l = triple[1], m = triple[2], n = triple[3];
  long p, q, r, s, a, b, c, atmp, alpha;
  tmp = liftmatrix(mod8matrix(triple), 8);
  p = itos(gcoeff(tmp, 1, 1)); q = itos(gcoeff(tmp, 1, 2));
  r = itos(gcoeff(tmp, 2, 1)); s = itos(gcoeff(tmp, 2, 2));
  atmp = l*p*p + 2*m*p*r + n*r*r;
  b = l*p*q + m*(p*s + q*r) + n*r*s;
  c = l*q*q + 2*m*q*s + n*s*s;
  alpha = 0;
  while(cgcd((a = atmp + 16*alpha*(b + 4*alpha*c)), D) != 1) alpha++;
  b += 8*alpha*c;
  if((b&15) == 8) { b += 8*a; c += 64*a*a + 16*b; }
  return mkvecsmall3(a, b, c);
}

static GEN
rationalize(GEN p0, GEN n, long sq, long bitprec)
{
  GEN x, y, x0, tmp, E;
  long B = bitprec, prec = nbits2prec(B);
  if (lg(p0) == 2) return gen_0;
  E = shifti(gen_1, maxss(itos(bitprecision00(p0, NULL)), B) >> 1);
  x0 = real_i(gel(p0, 1));
  if (gexpo(imag_i(gel(p0, 1))) > 34) return gen_0;
  if (gexpo(x0) > B) return mkvec2(gen_0, gen_1);
  if (gsigne(gmulsg(sq, x0)) < 0) return gen_0;
  x = bestappr(sq == 0 ? x0 : gsqrt(gdivgs(x0, sq), prec), E);
  if (lg(x) == 1) return gen_0;
  if (sq) x = gmulsg(sq, gsqr(x));
  if (issquare(denominator(x, NULL)))
  {
    tmp = gmul(x, gadd(gsqr(x), n));
    if (issquareall(tmp, &y))
      return mkvec2(x, gmulsg(gsigne(real_i(gel(p0, 2))), y));
    else return gen_0;
  }
  else return gen_0;
}

static GEN
rationalfull(GEN fun, long D, long N, GEN n, long sq, long prec)
{
  GEN p = gen_0, p3 = mkvec2(gen_0, gen_1), FAL;
  long B = prec2nbits(prec);
  while (gequal0(p) || gequal(p, p3))
  {
    FAL = closure_callgen1prec(fun, mkvecsmall2(D, N), nbits2prec(B));
    if (lg(FAL) == 2 || B > 320000) return mkvec2(mkvec(gen_0), gen_0);
    p = rationalize(FAL, n, sq, B); B <<= 1;
  }
  return gequal(p, p3) ? mkvec2(mkvec(gen_0), gen_0) : mkvec2(p, stoi(B >> 1));
}

static GEN
myelladd(GEN e, GEN P1, GEN P2)
{
  GEN x1, y1, x2, y2;
  if (lg(P1) == 2) return P2;
  if (lg(P2) == 2) return P1;
  x1 = gel(P1, 1); y1 = gel(P1, 2); x2 = gel(P2, 1); y2 = gel(P2, 2);
  if (gexpo(gsub(P1, P2)) < -16)
  {
    GEN x3 = gadd(x1, x2), y3 = gadd(y1, y2), m;
    if (!gequal0(y3))
    {
      m = gdiv(gadd(gadd(gsqr(x2), gmul(x1, x3)), gel(e, 4)), y3);
      x3 = gsub(gsqr(m), x3);
      return mkvec2(x3, gsub(gmul(m, gsub(x1, x3)), y1));
    }
  }
  return elladd(e, P1, P2);
}

static GEN
myellsub(GEN e, GEN P1, GEN P2)
{
  GEN x1, y1, x2, y2;
  if (lg(P1) == 2) return ellneg(e, P2);
  if (lg(P2) == 2) return P1;
  x1 = gel(P1, 1); y1 = gel(P1, 2); x2 = gel(P2, 1); y2 = gel(P2, 2);
  if (gexpo(gsub(P1, mkvec2(x2, gneg(y2)))) < -16)
  {
    GEN x3 = gadd(x1, x2), y3 = gsub(y1, y2), m;
    if (!gequal0(y3))
    {
      m = gdiv(gadd(gadd(gsqr(x2), gmul(x1, x3)), gel(e, 4)), y3);
      x3 = gsub(gsqr(m), x3);
      return mkvec2(x3, gsub(gmul(m, gsub(x1, x3)), y1));
    }
  }
  return ellsub(e, P1, P2);
}

static GEN
divideout(GEN p0, GEN n, long prec)
{
  GEN e = ellinit(mkvec2(n, gen_0), NULL, prec);
  GEN Q = gel(ellsaturation(e, mkvec(p0), 128, prec), 1);
  GEN Q2 = myelladd(e, Q, mkvec2(gen_0, gen_0));
  GEN H, M, T, r;
  if (gcmp(Q_denom(gel(Q2, 1)), Q_denom(gel(Q, 1))) < 0) Q = Q2;
  if (gsigne(gel(Q, 2)) < 0) Q = mkvec2(gel(Q, 1), gneg(gel(Q, 2)));
  H = ellheight0(e, p0, NULL, prec);
  r = sqrtint(ground(gdiv(H, ellheight0(e, Q, NULL, prec))));
  M = ellmul(e, Q, r); T = myellsub(e, p0, M);
  if (!gequal0(ellheight0(e, T, NULL, prec))) T = myelladd(e, p0, M);
  if (!gequal0(ellheight0(e, T, NULL, prec)))
    pari_err(e_MISC, "cannot find torsion point in divideout");
  return mkvec3(r, Q, T);
}

static GEN
ctoe1(GEN pt)
{
  GEN a = gel(pt, 1), b = gel(pt, 2);
  GEN X = gdiv(gadd(gaddsg(1, gsqr(a)), gmul2n(b, 1)), gsqr(gsubgs(a, 1)));
  GEN Y = gmul(gaddsg(1, a), gadd(gadd(gsubsg(1, a), gsqr(a)), b));
  Y = gdiv(gmul2n(Y, 1), gpowgs(gsubgs(a, 1), 3));
  return mkvec2(X, Y);
}

static GEN
ctoe3(GEN pt)
{
  GEN a = gel(pt, 1), b = gel(pt, 2), a2 = gsqr(a), a4 = gsqr(a2);
  return mkvec2(gdiv(gaddsg(1, a4), a2), gdiv(gmul(b, gsubgs(a4, 1)), gmul(a2, a)));
}

/***************** Mockheegner (Y^2 = X^3 - m^2 X) ************************/
/*                                                                        */
/**************************************************************************/

static GEN
psubfmockheeg(GEN triple, long D, long prec)
{
  GEN y0, z0, z, yq, f1, x, y;
  long a = triple[1], b = triple[2], c = triple[3], akeep, ep, em;
  if ((a&1) == 0) { a = c; b = -b; }
  b *= 1 - a*a;  y0 = getylowheeg(stoi(a), stoi(b), D);
  akeep = a; a = triple[1]; b = triple[2]; c = triple[3];
  z0 = gdivgs(gaddsg(-b, gmul(gen_I(), gsqrt(stoi(2*D), prec))), a);
  if (a&1) { z = gaddgs(z0, a*b); f1 = f1sixed(z, prec); }
  else
  { z = gadd(z0, sstoQ(b*c, 2)); f1 = gdivsg(8, f1sixed(gmul2n(z, 1), prec)); }
  x = gdiv(f1, gsqrt(stoi(8), prec));
  y = gsqrt(gmul2n(gaddgs(gpowgs(x, 4), 1), -1), prec);
  yq = gdiv(y, y0);
  ep = gexpo(gsubgs(yq, 1)); em = gexpo(gaddgs(yq, 1));
  if (ep > em) y = gneg(y);
  if (minss(ep, em) > -32) pari_warn(e_MISC, "result may be incorrect");
  return mkvec3(x, y, stoi(akeep));
}

static GEN
psubcorrect(GEN xya, GEN D)
{
  GEN x = gel(xya, 1), y = gel(xya, 2);
  long a = itos(gel(xya, 3));
  if (Mod4(D) == 1)
  { long k = kross(2, a); x = gmulsg(k, x); y = gmulsg(k, y); }
  else
  { x = gmul(gmulsg(kross(2, a), gen_I()), x); y = gmulsg(kross(-2, a), y); }
  return ctoe1(mkvec2(x, y));
}

static GEN
doadd(GEN e, GEN s, GEN tmp, GEN triple, long D, long N)
{
  long a = triple[1], b = triple[2], c = triple[3], tmp2, alpha = 0, nrm;
  if ((a&1) == 0) { tmp2 = a; a = c; c = tmp2; b = -b; }
  while (cgcd((nrm = a + 4*alpha*(b + alpha*c)), N) != 1) alpha++;
  if ((D&3) == 1) { if (kross(N, nrm) == 1) s = myelladd(e, s, tmp); }
  else
  {
    s = kross(-N, nrm) == 1 ? myelladd(e, s, tmp) : myellsub(e, s, tmp);
  }
  return s;
}

static GEN
negtriple(GEN tr) { return mkvecsmall3(tr[1], -tr[2], tr[3]); }

GEN
_monsky_heeg(GEN j, GEN trips, GEN D, GEN gprec)
{
  GEN triple = gel(trips, itos(j));
  GEN tmp = psubfmockheeg(triple, itos(D), itos(gprec));
  return gcopy(mkvec3(triple, psubcorrect(tmp, D), psubcorrect(gconj(tmp), D)));
}

static GEN
mockheegner(long D, long N, GEN trips, long prec)
{
  parfor_t iter;
  GEN s, e, sqN, p3;
  long Nstar, N8, Ns8, D4/*, j*/;
  if (D <= 0 || (D&1) == 0 || !issquarefree(stoi(D)) || N <= 0 || (2*D)%N)
    pari_err(e_MISC, "incorrect D or N in mockheegner");
  Nstar = 2*D/N; N8 = N&7; Ns8 = Nstar&7; D4 = D&3;
  if (D4 == 1 && ((N8 != 5 && N8 != 6) || (Ns8 != 2 && Ns8 != 3)))
    pari_err(e_MISC, "incorrect D or N mod 8 in mockheegner");
  if (D4 == 3 && ((N8 != 6 && N8 != 7) || (Ns8 != 1 && Ns8 != 2)))
    pari_err(e_MISC, "incorrect D or N mod 8 in mockheegner");
  e = ellinit(mkvec2(gen_m1, gen_0), NULL, prec); s = mkvec(gen_0);
  parfor_init(&iter, gen_1, stoi(lg(trips) - 1), strtoclosure("_monsky_heeg", 3, trips, stoi(D), stoi(prec)));
  while ((p3 = parfor_next(&iter)))
  {
    GEN r = gel(p3, 2), tr = gel(r, 1);
    long a = tr[1], b = tr[2], c = tr[3];
    s = doadd(e, s, gel(r, 2), gel(r, 1), D, N);
    if (b && a != 2*b && a != c)
      s = doadd(e, s, gel(r, 3), negtriple(tr), D, N);
  }
  /*  for (j = 1; j < lg(trips); j++)
  {
    GEN triple = gel(trips, j), tmp = psubfmockheeg(triple, D, prec);
    s = doadd(e, s, psubcorrect(tmp, stoi(D)), triple, D, N);
    if (triple[2]) s = doadd(e, s, psubcorrect(gconj(tmp), stoi(D)), negtriple(triple), D, N); } */
  sqN = gsqrt(stoi(N), prec);
  if ((D&3) == 1)
  {
    s = elladd(e, s, s);
    return lg(s) < 3 ? s : gmulsg(N, mkvec2(gel(s, 1), gmul(sqN, gel(s, 2))));
  }
  else
    return gmulsg(-N, mkvec2(gel(s, 1), gmul(gmul(gen_I(), sqN), gel(s, 2))));
}

/*                    VERSION without 2-cover                             */

GEN
automockheegner(long D, long N, long prec)
{
  pari_sp ltop = avma;
  GEN p = gen_0, trips, gD = stoi(D), R, M;
  long sq, bprec = prec2nbits(prec);
  if (gequal0(gisprime(gD, 0))) sq = 1;
  else
  { if ((D&3) == 1) sq = 1; else sq = (D&7) == 3 ? -2 : -D; }
  trips = triples(-8*D);
  while (gequal0(p))
  {
    prec = nbits2prec(bprec);
    M = mockheegner(D, N, trips, prec);
    p = rationalize(M, stoi(-N*N), sq, bprec);
    if (gequal0(p)) bprec <<= 1;
  }
  R = gequal(p, mkvec2(gen_0, gen_1)) ? mkvec(gen_0) : divideout(p, stoi(-N*N), prec);
  return gerepilecopy(ltop, R);
}

/*                   VERSION with 2-cover (Bill Allombert)               */

static GEN
covertoell(GEN C, GEN P)
{
  GEN /* Q = gel(C, 1), */ F = gel(C, 2);
  if (lg(P) == 3) return gsubstvec(F, mkvec2(pol_x(0), pol_x(1)), P);
  pari_err(e_MISC, "never occurs ???");
  return NULL;
}

static GEN
ellRtocover(GEN C, GEN P, long prec)
{
  GEN Q = gel(C, 1), F = gel(C, 2), R, S, V;
  long i, lS;
  F = gsubst(F, 1, gen_1);
  R = gsub(gel(F, 1), gmul(Q, gel(P, 1)));
  if (poldegree(R, -1) <= 0) return cgetg(1, t_VEC);
  if (poldegree(ggcd(R, Q), -1) > 0)
  {
    GEN YN = pollead(polcoef(R, 0, -1), -1);
    GEN YD = pollead(polcoef(R, 1, -1), -1);
    return mkvec3(gen_1, gneg(gdiv(YN, YD)), gen_0);
  }
  if (gequal0(gel(P, 2))) return cgetg(1, t_VEC);
  S = realroots(R, NULL, prec); lS = lg(S);
  V = zerocol(lS - 1);
  for (i = 1; i < lS; i++)
  {
    GEN si = gel(S, i), den = gsubst(Q, 0, si), tmp;
    if (gequal0(den)) return cgetg(1, t_VEC);
    tmp = gdiv(gsubst(gel(F, 2), 0, si), gmul(gel(P, 2), den));
    gel(V, i) = mkvec2(si, tmp);
  }
  return V;
}

static GEN
automockheegner_desc(long D, long N, long prec)
{
  GEN trips, gN = stoi(N), E, C, T;
  long lt, lc, it, ic, ir, bprec = prec2nbits(prec);
  trips = triples(-8*D);
  E = ellinit(mkvec2(stoi(-N*N), gen_0), NULL, prec);
  C = ell2cover(E, prec);
  if (gisprime(gN, 0))
  {
    lc = lg(C);
    if (lc <= 3) C = cgetg(1, t_VEC);
    else C = const_vec(lc - 3, gel(C, 3));
    T = mkvec(mkvec(gen_0));
  }
  else T = mkvec4(mkvec(gen_0), mkvec2(gen_0, gN), mkvec2(gen_0, stoi(-N)), mkvec2(gen_0, gen_0));
  lt = lg(T); lc = lg(C);
  while(1)
  {
    prec = nbits2prec(bprec);
    GEN Qr = greal(mockheegner(D, N, trips, prec));
    if (lg(Qr) != 2)
    {
      for (it = 1; it < lt; it++)
      {
        GEN Q = myelladd(E, Qr, gel(T, it));
        for (ic = 1; ic < lc; ic++)
        {
          GEN c = gel(C, ic), R = ellRtocover(c, Q, prec);
          for (ir = 1; ir < lg(R); ir++)
          {
            GEN r = gel(R, ir), x, y;
            x = bestappr(gel(r, 1), shifti(gen_1, bprec >> 1));
            if (lg(x) > 1 && issquareall(gsubst(gel(c, 1), 0, x), &y))
              return divideout(covertoell(c, mkvec2(x, y)), stoi(-N*N), prec);
          }
        }
      }
    }
    bprec <<= 1;
  }
  return gcopy(mkvec(gen_0));
}

/************************* First construction ****************************/

static GEN
psubf1old(GEN e, long a, long b, long D, long prec)
{
  GEN f, f1, f2, t, v, w, tmp, c = gsqrt(stoi(8), prec);
  GEN z = gsubgs(gmulsg(D, gen_I()), b);
  tmp = fcubedandf1cubedandf2cubed(gdivgs(z, a), prec);
  f = gel(tmp, 1); f1 = gel(tmp, 2); f2 = gel(tmp, 3);
  w = gdiv(f, gsqrt(c, prec)); t = gsqr(w);
  v = gdiv(gmul(t, gsub(gpowgs(f1, 4), gpowgs(f2, 4))), gmul(c, gaddsg(2, gmul2n(gsqr(t), 2))));
  w = gmul(quarticsymbol(gen_2, ggcd(stoi(a), z)), w);
  tmp = mkvec2(t, gmul(gmul2n(c, -1), gmul(v, w)));
  return myelladd(e, tmp, mkvec2(stoi(kross(2, D)), gen_0));
}

static GEN
getylow1(long a, long b, long D)
{
  long prec = DEFAULTPREC;
  GEN f, f1, f2, t, v, w, tmp, c = gsqrt(stoi(8), prec);
  GEN z = gsubgs(gmulsg(D, gen_I()), b);
  tmp = fcubedandf1cubedandf2cubed(gdivgs(z, a), prec);
  f = gel(tmp, 1); f1 = gel(tmp, 2); f2 = gel(tmp, 3);
  w = gdiv(f, gsqrt(c, prec)); t = gsqr(w);
  v = gdiv(gmul(t, gsub(gpowgs(f1, 4), gpowgs(f2, 4))), gmul(c, gaddsg(2, gmul2n(gsqr(t), 2))));
  return gmul(gmul2n(c, -1), gmul(v, w));
}

static GEN
psubf1(GEN e, long a, long b, long D, long prec)
{
  GEN y0 = getylow1(a, b, D), z = gsubgs(gmulsg(D, gen_I()), b);
  GEN x = gdiv(gpowgs(weberf(gdivgs(z, a), prec), 6), gsqrt(stoi(8), prec));
  GEN y = gsqrt(gmul(x, gsubgs(gsqr(x), 1)), prec), yq = gdiv(y, y0);
  long ep = gexpo(gsubgs(yq, 1)), em = gexpo(gaddgs(yq, 1));
  if (ep > em) { ep = em; y = gneg(y); }
  if (ep > -32) pari_err(e_MISC, "probably incorrect result in psubf1");
  y = gmul(quarticsymbol(gen_2, ggcd(stoi(a), z)), y);
  return myelladd(e, mkvec2(x, y), mkvec2(stoi(kross(2, D)), gen_0));
}

GEN
_monsky_first(GEN j, GEN trips, GEN e, GEN Dnnprec)
{
  pari_sp av = avma;
  GEN tr = gel(trips, itos(j)), ab, tmp2, P1, P2;
  long D = Dnnprec[1], nn = Dnnprec[2], prec = Dnnprec[3], cond, a, b;
  P1 = mkvec(gen_0); P2 = mkvec(gen_0);
  cond = (tr[2] > 0 && tr[1] != tr[3] && tr[1] != 2*tr[2]);
  ab = goodform(tr, D); a = ab[1]; b = ab[2];
  tmp2 = quarticsymbol(stoi(nn), ggcd(stoi(a), gsubgs(gmulsg(D, gen_I()), b)));
  if (gequal1(gsqr(tmp2)))
  {
    P1 = psubf1(e, a, b, D, prec); gel(P1, 2) = gmul(tmp2, gel(P1, 2));
    if (!cond) P1 = greal(P1);
    if (cond && lg(P1) > 2) P2 = gconj(P1);
    if (cond) P1 = greal(myelladd(e, P1, P2));
  }
  return gerepilecopy(av, P1);
}

GEN
firstconst(long D, long N, long prec)
{
  parfor_t iter;
  GEN s, tmp, trips, e, x, y, p5, r;
  long j0, nn, N16 = N&15, D4 = D&3;
  if (D <= 0 || ((D&1) == 0) || N <= 0)
    pari_err(e_MISC, "incorrect D or N in firstconst");
  if (D4 == 1 && N16 != 5 && N16 != 11)
    pari_err(e_MISC, "incorrect D or N mod 16 in firstconst");
  if (D4 == 3 && N16 != 3 && N16 != 13)
    pari_err(e_MISC, "incorrect D or N mod 16 in firstconst");
  tmp = gel(Z_factor(stoi(N)), 1);
  for (j0 = 1; j0 < lg(tmp); j0++)
  { if (D%itos(gel(tmp, j0))) pari_err(e_MISC, "N must divide a power of D"); }
  trips = triples(-4*D*D);
  e = ellinit(mkvec2(gen_m1, gen_0), NULL, prec);
  nn = (N&3) == 1 ? N : 4*N;
  s = mkvec(gen_0);
  parfor_init(&iter, gen_1, stoi(lg(trips) - 1), strtoclosure("_monsky_first", 3, trips, e, mkvecsmall3(D, nn, prec)));
  while((p5 = parfor_next(&iter)))
  { r = gel(p5, 2); if (lg(r) > 2) s = myelladd(e, s, r); }
  if (lg(s) == 2 || gexpo(s) > 8000) return mkvec(gen_0);
  if (D4 == 1) nn *= 4; tmp = gsqrt(stoi(nn), prec);
  x = gmul(tmp, gel(s, 1)); y = gmul(gdivsg(nn, gsqrt(tmp, prec)), gel(s, 2));
  if ((N&3) == 3 && D4 == 1) { x = gmul2n(x, -2); y = gmul2n(y, -3); }
  return mkvec2(x, y);
}

GEN
_w_firstconst(GEN DN, long prec)
{
  pari_sp av = avma;
  return gerepilecopy(av, firstconst(DN[1], DN[2], prec)); }

GEN
autofirstconst(long D, long N, long prec)
{
  GEN p, pb;
  long nn, n2, signN, sq, bprec, D4 = D&3, N4 = N&3, N16 = N&15;
  nn = N4 == 1 ? N : 4*N;
  n2 = D4 == 3 ? nn : (N4 == 1 ? 4*nn : N);
  if (!gequal0(gisprime(stoi(D), 0)))
    sq = D4 == 1 ? -1 : -2;
  else sq = 1;
  pb = rationalfull(strtofunction("_w_firstconst"), D, N, stoi(-n2), sq, prec);
  p = gel(pb, 1); bprec = itos(gel(pb, 2));
  if (lg(p) < 3) return p;
  signN = (N16 == 3 || N16 == 5) ? 1 : -1;
  if (signN == 1)
  {
    p = twoisogeny(stoi(-4*N), p);
    gel(p, 1) = gmul2n(gel(p, 1), -2); gel(p, 2) = gmul2n(gel(p, 2), -3);
  }
  return divideout(p, stoi(signN*N), bprec);
}

/************************* Second construction ****************************/

static GEN
psubf2old(GEN e, long a, long b, long D, long prec)
{
  GEN f, f1, f2, t, u, v, tmp, c = gsqrt(stoi(8), prec);
  GEN z = gsubgs(gmulsg(D, gen_I()), b);
  tmp = fcubedandf1cubedandf2cubed(gdivgs(z, a), prec);
  f = gsqr(gel(tmp, 1)); f1 = gsqr(gel(tmp, 2)); f2 = gsqr(gel(tmp, 3));
  t = gdiv(f, c); u = gsqr(f1); v = gcopy(u);
  tmp = gsqr(f2); u = gadd(u, tmp); v = gsub(v, tmp);
  tmp = gmul2n(f, -3); u = gmul(u, tmp); v = gmul(v, tmp);
  tmp = gmul2n(gsqr(t), 2);
  u = gdiv(u, gsubgs(tmp, 2)); v = gdiv(v, gaddgs(tmp, 2));
  tmp = gsubgs(t, 1);
  tmp = mkvec2(gdiv(gaddgs(t, 1), tmp), gdiv(gmul(c, gmul(u, v)), gsqr(tmp)));
  if (kross(2, D) != 1) tmp = myelladd(e, tmp, mkvec2(gen_0, gen_0));
  return tmp;
}

static GEN
getylow2(long a, long b, long D)
{
  long prec = DEFAULTPREC;
  GEN f18, f28, tmp, f6, f12, f24, c = gsqrt(stoi(8), prec);
  GEN z = gsubgs(gmulsg(D, gen_I()), b);
  tmp = fcubedandf1cubedandf2cubed(gdivgs(z, a), prec);
  f6 = gsqr(gel(tmp, 1)); f12 = gsqr(f6); f24 = gsqr(f12);
  f18 = gpowgs(gel(tmp, 2), 8); f28 = gpowgs(gel(tmp, 3), 8);
  return gdiv(gmul(f12, gsub(f18, f28)), gmul(gmul2n(c, 1), gmul(gsubgs(f24, 16), gsqr(gsubgs(gdiv(f6, c), 1)))));
}

static GEN
psubf2(GEN e, long a, long b, long D, long prec)
{
  GEN y0 = getylow2(a, b, D), z = gsubgs(gmulsg(D, gen_I()), b);
  GEN x = gdiv(gpowgs(weberf(gdivgs(z, a), prec), 6), gsqrt(stoi(8), prec));
  GEN y, yq, tmp;
  long ep, em;
  x = gdiv(gaddgs(x, 1), gsubgs(x, 1));
  y = gsqrt(gmul(x, gaddgs(gsqr(x), 1)), prec); yq = gdiv(y, y0);
  ep = gexpo(gsubgs(yq, 1)); em = gexpo(gaddgs(yq, 1));
  if (ep > em) { ep = em; y = gneg(y); }
  if (ep > -32) pari_err(e_MISC, "probably incorrect result in psubf2");
  tmp = mkvec2(x, y);
  if (kross(2, D) != 1) tmp = myelladd(e, tmp, mkvec2(gen_0, gen_0));
  return tmp;
}

GEN
_monsky_second(GEN j, GEN trips, GEN e, GEN Dnnprec)
{
  pari_sp av = avma;
  GEN tr = gel(trips, itos(j)), ab, tmp2, P1, P2;
  long D = Dnnprec[1], nn = Dnnprec[2], prec = Dnnprec[3], cond, a, b;
  P1 = mkvec(gen_0); P2 = mkvec(gen_0);
  cond = (tr[2] > 0 && tr[1] != tr[3] && tr[1] != 2*tr[2]);
  ab = goodform(tr, D); a = ab[1]; b = ab[2];
  tmp2 = quarticsymbol(stoi(nn), ggcd(stoi(a), gsubgs(gmulsg(D, gen_I()), b)));
  if (gequal1(gsqr(tmp2)))
  {
    P1 = psubf2(e, a, b, D, prec); gel(P1, 2) = gmul(tmp2, gel(P1, 2));
    if (!cond) P1 = greal(P1);
    if (cond && lg(P1) > 2) P2 = gconj(P1);
    if (cond) P1 = greal(myelladd(e, P1, P2));
  }
  return gerepilecopy(av, P1);
}

GEN
secondconst(long D, long N, long prec)
{
  parfor_t iter;
  GEN s, tmp, trips, e, x, y, p5, r;
  long j0, nn, N16 = N&15, D4 = D&3;
  if (D <= 0 || ((D&1) == 0) || N <= 0)
    pari_err(e_MISC, "incorrect D or N in secondconst");
  if (D4 == 1 && N16 != 5 && N16 != 11)
    pari_err(e_MISC, "incorrect D or N mod 16 in secondconst");
  if (D4 == 3 && N16 != 3 && N16 != 13)
    pari_err(e_MISC, "incorrect D or N mod 16 in secondconst");
  tmp = gel(Z_factor(stoi(N)), 1);
  for (j0 = 1; j0 < lg(tmp); j0++)
  { if (D%itos(gel(tmp, j0))) pari_err(e_MISC, "N must divide a power of D"); }
  trips = triples(-4*D*D);
  e = ellinit(mkvec2(gen_1, gen_0), NULL, prec);
  nn = (N&3) == 1 ? N : 4*N;
  s = mkvec(gen_0);
  parfor_init(&iter, gen_1, stoi(lg(trips) - 1), strtoclosure("_monsky_second", 3, trips, e, mkvecsmall3(D, nn, prec)));
  while((p5 = parfor_next(&iter)))
  { r = gel(p5, 2); if (lg(r) > 2) s = myelladd(e, s, r); }
  if (lg(s) == 2 || gexpo(s) > 8000) return mkvec(gen_0);
  nn *= 4; tmp = gsqrt(stoi(nn), prec);
  x = gmul(tmp, gel(s, 1)); y = gmul(gdivsg(nn, gsqrt(tmp, prec)), gel(s, 2));
  if ((N&3) == 3) { x = gmul2n(x, -2); y = gmul2n(y, -3); }
  return mkvec2(x, y);
}

GEN
_w_secondconst(GEN DN, long prec)
{
  pari_sp av = avma;
  return gerepilecopy(av, secondconst(DN[1], DN[2], prec)); }

GEN
autosecondconst(long D, long N, long prec)
{
  GEN p, pb;
  long n2, signN, bprec;
  n2 = (N&3) == 3 ? N : 4*N;
  pb = rationalfull(strtofunction("_w_secondconst"), D, N, stoi(n2), 1, prec);
  p = gel(pb, 1); bprec = itos(gel(pb, 2));
  if (lg(p) < 3) return p;
  signN = ((N&7) == 3) ? 1 : -1;
  if (signN == -1)
  {
    p = twoisogeny(stoi(4*N), p);
    gel(p, 1) = gmul2n(gel(p, 1), -2); gel(p, 2) = gmul2n(gel(p, 2), -3);
  }
  return divideout(p, stoi(signN*N), bprec);
}

/************************* Third construction ****************************/

static GEN
psubf3old(long a, long b, long D, long prec)
{
  GEN f, f1, f2, t, u, w, tmp, c = gsqrt(stoi(8), prec);
  GEN z = gsubgs(gmulsg(D, gen_I()), b);
  tmp = fcubedandf1cubedandf2cubed(gdivgs(z, a), prec);
  f = gel(tmp, 1); f1 = gel(tmp, 2); f2 = gel(tmp, 3);
  w = gdiv(f, gsqrt(c, prec)); t = gsqr(w);
  u = gdiv(gmul(t, gadd(gpowgs(f1, 4), gpowgs(f2, 4))), gmul(c, gsubgs(gmul2n(gsqr(t), 2), 2)));
  w = gmul(quarticsymbol(gen_2, ggcd(stoi(a), z)), w);
  return ((D&3) == 1) ? ctoe1(mkvec2(w, u))
                      : ctoe3(mkvec2(w, gmul(gmul2n(c, -1), u)));
}

static GEN
getylow3(long a, long b, long D)
{
  long prec = DEFAULTPREC;
  GEN tmp, f14, f24, t;
  GEN z = gsubgs(gmulsg(D, gen_I()), b);
  tmp = fcubedandf1cubedandf2cubed(gdivgs(z, a), prec);
  t = gsqr(gel(tmp, 1));
  f14 = gpowgs(gel(tmp, 2), 4); f24 = gpowgs(gel(tmp, 3), 4);
  return gdiv(gmul(t, gadd(f14, f24)), gmul2n(gsubgs(gsqr(t), 4), 2));
}

static GEN
psubf3(long a, long b, long D, long prec)
{
  GEN y0 = getylow3(a, b, D), z = gsubgs(gmulsg(D, gen_I()), b);
  GEN x = gdiv(gpowgs(weberf(gdivgs(z, a), prec), 3), gpow(stoi(8), sstoQ(1, 4), prec));
  GEN y = gsqrt(gmul2n(gaddgs(gpowgs(x, 4), 1), -1), prec);
  GEN yq = gdiv(y, y0), c = gsqrt(gen_2, prec);
  long ep = gexpo(gsubgs(yq, 1)), em = gexpo(gaddgs(yq, 1));
  if (ep > em) { ep = em; y = gneg(y); }
  if (ep > -32) pari_err(e_MISC, "probably incorrect result in psubf3");
  x = gmul(quarticsymbol(gen_2, ggcd(stoi(a), z)), x);
  return ((D&3) == 1) ? ctoe1(mkvec2(x, y)) : ctoe3(mkvec2(x, gmul(c, y)));
}

GEN
_monsky_third(GEN j, GEN trips, GEN e, GEN Dnnprec)
{
  pari_sp av = avma;
  GEN tr = gel(trips, itos(j)), ab, qs, ps3, P1, P2;
  long D = Dnnprec[1], nn = Dnnprec[2], prec = Dnnprec[3], cond, a, b;
  P1 = mkvec(gen_0); P2 = mkvec(gen_0);
  cond = (tr[2] > 0 && tr[1] != tr[3] && tr[1] != 2*tr[2]);
  ab = goodform(tr, D); a = ab[1]; b = ab[2];
  qs = quarticsymbol(stoi(nn), ggcd(stoi(a), gsubgs(gmulsg(D, gen_I()), b)));
  ps3 = gequalm1(qs) ? gen_0 : psubf3(a, b, D, prec);
  if(!cond) ps3 = greal(ps3);
  if (gequal1(qs)) P1 = ps3;
  if (gequal(qs, gneg(gen_I())))
  {
    P1 = ps3;
    if (lg(P1) == 3) { P1 = gneg(P1); gel(P1, 2) = gmul(gen_I(), gel(P1, 2)); }
  }
  if (cond)
  {
    GEN P3;
    ps3 = gconj(ps3);
    if (gequal1(qs)) P2 = ps3;
    if (gequal(qs, gen_I()))
    {
      P2 = ps3;
      if (lg(P2) == 3) { P2 = gneg(P2); gel(P2, 2) = gmul(gen_I(), gel(P2, 2)); }
    }
    P3 = myelladd(e, P1, P2);
    P1 = gequal(P2, gconj(P1)) ? greal(P3) : P3;
  }
  return gerepilecopy(av, P1);
}

GEN
thirdconst(long D, long N, long prec)
{
  parfor_t iter;
  GEN s, tmp, trips, e, x, y, p5, r, en;
  long j0, nn, N16 = N&15, D8 = D&7;
  if (D <= 0 || ((D&1) == 0) || N <= 0)
    pari_err(e_MISC, "incorrect D or N in thirdconst");
  if (N16 != 7 && N16 != 9)
    pari_err(e_MISC, "incorrect N mod 16 in thirdconst");
  tmp = gel(Z_factor(stoi(N)), 1);
  for (j0 = 1; j0 < lg(tmp); j0++)
  { if (D%itos(gel(tmp, j0))) pari_err(e_MISC, "N must divide a power of D"); }
  trips = triples(-4*D*D);
  en = ((D&3) == 1) ? gen_m1 : stoi(-4);
  e = ellinit(mkvec2(en, gen_0), NULL, prec);
  nn = ((N&3) == 1) ? N : 4*N;
  s = mkvec(gen_0);
  parfor_init(&iter, gen_1, stoi(lg(trips) - 1), strtoclosure("_monsky_third", 3, trips, e, mkvecsmall3(D, nn, prec)));
  while((p5 = parfor_next(&iter)))
  { r = gel(p5, 2); if (lg(r) > 2) s = myelladd(e, s, r); }
  if (lg(s) == 2 || gexpo(s) > 8000) return mkvec(gen_0);
  tmp = gsqrt(stoi(nn), prec);
  x = gmul(tmp, gel(s, 1)); y = gmul(gdivsg(nn, gsqrt(tmp, prec)), gel(s, 2));
  if (D8 == 1) return mkvec2(x, y);
  if (D8 == 5)
  {
    s = myelladd(e, s, s);
    x = gmul(tmp, gel(s, 1)); y = gmul(gdivsg(nn, gsqrt(tmp, prec)), gel(s, 2));
  }
  if ((N&3) == 3 && ((D&3) == 3)) { x = gmul2n(x, -2); y = gmul2n(y, -3); }
  return mkvec2(x, y);
}

GEN
_w_thirdconst(GEN DN, long prec)
{
  pari_sp av = avma;
  return gerepilecopy(av, thirdconst(DN[1], DN[2], prec)); }

GEN
autothirdconst(long D, long N, long prec)
{
  GEN p, pb;
  long n2, signN, sq, bprec, D8 = D&7, DN4 = (D - N)&3;
  n2 = DN4 ? 4*N : N;
  if (D8 == 1) sq = 0;
  else
  {
    if (gequal0(gisprime(stoi(D), 0)) || D8 == 5) sq = 1;
    else sq = (D8 == 3) ? D : -D;
  }
  pb = rationalfull(strtofunction("_w_thirdconst"), D, N, stoi(-n2), sq, prec);
  p = gel(pb, 1); bprec = itos(gel(pb, 2));
  if (lg(p) < 3) return p;
  signN = DN4 == 0 ? -1 : 1;
  if (signN == 1)
  {
    p = twoisogeny(stoi(-4*N), p);
    gel(p, 1) = gmul2n(gel(p, 1), -2); gel(p, 2) = gmul2n(gel(p, 2), -3);
  }
  return divideout(p, stoi(signN*N), bprec);
}

/************************ Driver Program ***************************/

static GEN
findD_i(long N0)
{
  GEN L = cgetg(1, t_VEC), gD;
  long N = labs(N0), N16 = N&15, D, DN4;
  gD = vecprod(gel(Z_factor(stoi(N)), 1)); D = itos(gD);
  DN4 = (D - N)&3;
  if (N16 == 1 || N16 == 15) return gen_0;
  if (N16 == 7 || N16 == 9)
  {
    if ((DN4 && N0 > 0) || ((DN4 == 0) && N0 < 0))
      return mkvec2(mkvecsmall(3), gD);
    else return gen_0;
  }
  if (N16 == 3)
  {
    if (N0 > 0)
      return mkvec2(DN4 ? mkvecsmall(2) : mkvecsmall2(1, 2), gD);
    else return gen_0;
  }
  if (N16 == 5)
  {
    if (DN4 == 0 && N0 > 0) L = mkvecsmall(1);
    if (N0 < 0) L = mkvecsmall(2);
    return lg(L) == 1 ? gen_0 : mkvec2(L, gD);
  }
  if (N16 == 11)
  {
    if (DN4 && N0 < 0) L = mkvecsmall(1);
    if (N0 > 0) L = mkvecsmall(2);
    return lg(L) == 1 ? gen_0 : mkvec2(L, gD);
  }
  if (N16 == 13)
  {
    if (N0 < 0)
      return mkvec2(DN4 == 0 ? mkvecsmall(2) : mkvecsmall2(1, 2), gD);
    else return gen_0;
  }
  return gen_0;
}

static GEN
findD(long N0)
{
  GEN L = findD_i(N0), LC, LCN = cgetg(1, t_VEC);
  long N = labs(N0), N16 = N&15, D, D4, i;
  if (gequal0(L)) return L;
  LC = gel(L, 1); D = itos(gel(L, 2)); D4 = D&3;
  for (i = lg(LC) - 1; i >= 1; i--)
  {
    long c = LC[i];
    if (c == 1 || c == 2)
    {
      if (D4 == 1 && (N16 == 5 || N16 == 11)) LCN = gconcat(LCN, stoi(c));
      if (D4 == 3 && (N16 == 3 || N16 == 13)) LCN = gconcat(LCN, stoi(c));
    }
    if (c == 3 && (N16 == 7 || N16 == 9)) LCN = mkvec(stoi(3));
  }
  return lg(LCN) > 1 ? mkvec2(gtovecsmall(LCN), stoi(D)) : gen_0;
}

static int
heegcheck(long D, long N)
{
  long Nst = ((2*D)/N)&7, N8 = N&7;
  if ((D&1) == 0) return 0;
  if ((D&3) == 1)
  {
    if (N8 != 5 && N8 != 6) return 0;
    if (Nst != 2 && Nst != 3) return 0;
  }
  else
  {
    if (N8 != 6 && N8 != 7) return 0;
    if (Nst != 1 && Nst != 2) return 0;
  }
  return 1;
}

/* all for debugging only */

GEN
ellmonsky_i(long N0, long all, long prec)
{
  pari_sp av = avma;
  GEN fa, lipr, liex, M, R, L, LC;
  long N = labs(N0), D, i;
  if (N <= 2) return gen_0;
  fa = Z_factor(stoi(N)); lipr = gel(fa, 1); liex = gel(fa, 2);
  if (gcmpgs(vecmax(liex), 4) >= 0)
  {
    long sq4 = 1;
    for (i = 1; i < lg(lipr); i++)
    { sq4 *= upowuu(itou(gel(lipr, i)), itou(gel(liex, i))/4); }
    R = ellmonsky_i(N0/(sq4*sq4*sq4*sq4), all, prec);
    if (gequal0(R) || gequal(R, mkvec(gen_0))) { set_avma(av); return gen_0; }
    if (all == -1) return gerepilecopy(av, R);
    if (typ(gel(R, 1)) != t_VEC)
    {
      R = mkvec2(gmulsg(sq4*sq4, gel(R, 1)), gmulsg(sq4*sq4*sq4, gel(R, 2)));
    }
    else
    {
      long lR = lg(R);
      GEN R2 = cgetg(lR, t_VEC);
      for (i = 1; i < lR; i++)
      {
        GEN r = gel(R, i);
        gel(R2, i) = mkvec2(gmulsg(sq4*sq4, gel(r, 1)), gmulsg(sq4*sq4*sq4, gel(r, 2)));
      }
      R = R2;
    }
    return gerepilecopy(av, R);
  }
  if (N0 < 0 && issquareall(stoi(-N0), &M))
  {
    GEN sfsq = core2(M), p;
    long sf = itos(gel(sfsq, 1)), sq = itos(gel(sfsq, 2)), sf2;
    sf2 = (sf&1) ? sf : sf/2;
    if (!heegcheck(sf2, sf)) { set_avma(av); return gen_0; }
    if (gequal0(gisprime(stoi(sf), 0)))
      p = gel(automockheegner(sf2, sf, prec), 2);
    /* Change if Bill corrects nonprime inputs */
    else
      p = gel(automockheegner_desc(sf2, sf, prec), 2);
    if (lg(p) > 2)
    {
      if (gsigne(gel(p, 2)) < 0) gel(p, 2) = gneg(gel(p, 2));
      gel(p, 1) = gmulsg(sq*sq, gel(p, 1));
      gel(p, 2) = gmulsg(sq*sq*sq, gel(p, 2));
    }
    return gerepilecopy(av, p);
  }
  L = findD(N0);
  if (gequal0(L)) { set_avma(av); return gen_0; }
  if (all == -1) return gerepilecopy(av, L);
  LC = gel(L, 1); D = itos(gel(L, 2)); R = cgetg(1, t_VEC);
  for (i = 1; i < lg(LC); i++)
  {
    GEN R0 = gen_0;
    long cons = LC[i];
    if (cons == 1) R0 = autofirstconst(D, N, prec);
    if (cons == 2) R0 = autosecondconst(D, N, prec);
    if (cons == 3) R0 = autothirdconst(D, N, prec);
    if (gequal0(R0) || gequal(R0, mkvec(gen_0))) continue;
    else R0 = gel(R0, 2);
    if (lg(R) == 1)
    { R = R0; if (all == 0) return gerepilecopy(av, R); }
    else
    {
      if (!gequal(gel(R0, 1), gel(R, 1))) R = mkvec2(gcopy(R), R0);
    }
  }
  if (lg(R) == 1) { set_avma(av); return gen_0; }
  return gerepilecopy(av, R);
}

GEN
ellmonsky(long N0)
{
  pari_sp av = avma;
  long prec = MEDDEFAULTPREC;
  if ((N0&7) == 4)
  {
    long N1 = (-N0) >> 2;
    GEN R = ellmonsky(N1), x, y, X, Y, Q;
    if (gequal0(R)) { set_avma(av); return gen_0; }
    x = gel(R, 1); y = gel(R, 2);
    X = gadd(x, gdivsg(N1, x)); Y = gmul(y, gsubsg(1, gdivsg(N1, gsqr(x))));
    Q = gel(divideout(mkvec2(X, Y), stoi(N0), prec), 2);
    return gerepilecopy(av, Q);
  }
  else return ellmonsky_i(N0, 0, prec);
}
