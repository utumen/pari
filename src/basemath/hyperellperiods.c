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

/*********************************************************************/
/**                                                                 **/
/**                PERIODS OF HYPERELLIPTIC CURVES                  **/
/**               contributed by Pascal Molin (2019)                **/
/**                                                                 **/
/*********************************************************************/

/*********************************************************************/
/*                                                                   */
/*                 Symplectic pairing and basis                      */
/*                                                                   */
/*********************************************************************/

/* compute symplectic homology basis */

/* exchange rows and columns i,j, in place */
static void
row_swap(GEN m, long i1, long i2)
{
  long k, l = lg(m);
  for (k = 1; k < l; k++)
    swap(gcoeff(m,i1,k),gcoeff(m,i2,k));
}

static void
col_swap(GEN m, long j1, long j2)
{
  swap(gel(m,j1),gel(m,j2));
}

static void
swap_step(GEN p, GEN m, long i1, long i2)
{
  if (i1==i2)
    return;
  col_swap(p, i1, i2);
  row_swap(m, i1, i2);
  col_swap(m, i1, i2);
}

/* ci1 <- u ci1 + v ci2, ci2 <- u1 ci1 + v1 ci2, in place */
static void
row_bezout(GEN m, long i1, long i2, GEN u, GEN v, GEN u1, GEN v1)
{
  long j, l = lg(m);
  for (j = 1; j < l; j++)
  {
    GEN mi1j = gcoeff(m,i1,j), mi2j = gcoeff(m,i2,j);
    gcoeff(m,i1,j) = gadd(gmul(u,mi1j),gmul(v,mi2j));
    gcoeff(m,i2,j) = gadd(gmul(u1,mi1j),gmul(v1,mi2j));
  }
}

static void
col_bezout(GEN m, long j1, long j2, GEN u, GEN v, GEN u1, GEN v1)
{
  GEN mj1 = gel(m,j1), mj2 = gel(m,j2);
  gel(m,j1) = gadd(gmul(u,mj1),gmul(v,mj2));
  gel(m,j2) = gadd(gmul(u1,mj1),gmul(v1,mj2));
}

/* (i,k) <- (u i + v * k, u1 i + v1 k)*/
static void
bezout_step(GEN p, GEN m, long i, long k, GEN a, GEN b)
{
  GEN d,u,v,u1,v1;
  d = gbezout(a,b,&u,&v);
  u1 = gneg(gdiv(b,d));
  v1 = gdiv(a,d);
  col_bezout(p,i,k,u,v,u1,v1);
  row_bezout(m,i,k,u,v,u1,v1);
  col_bezout(m,i,k,u,v,u1,v1);
}

/* i <- i + q * k */
static void
transvect_step(GEN p, GEN m, long i, long k, GEN q)
{
  GEN u = gen_1, v = q, u1 = gen_0, v1 = gen_1;
  col_bezout(p,i,k,u,v,u1,v1);
  row_bezout(m,i,k,u,v,u1,v1);
  col_bezout(m,i,k,u,v,u1,v1);
}

/* choose +/-1 or smallest element */
static long
pivot_line(GEN m, long i, long len)
{
  long j, jx = 0;
  GEN x = NULL;
  for (j = 1; j <= len; j++)
  {
    GEN z = gcoeff(m,i,j);
    if (signe(z)==0)
      continue;
    if (is_pm1(z))
      return j;
    if (x == NULL || abscmpii(x, z) > 0)
      x = z, jx = j;
  }
  return jx;
}

/* returns p s.t. p~*m*p = J_g(d), d vector of diagonal coefficients */
static GEN
symplectic_reduction(GEN m, long g, GEN * d)
{
  long dim, i, j, k, len;
  GEN p, diag;
  pari_sp av = avma;

  len = lg(m)-1;
  if (2 * g > len)
    pari_err_DOMAIN("symplectic_reduction","dimension",">", stoi(g), stoi(len));

  p = matid(len);
  diag = zerovec(g);
  m = shallowcopy(m);
  /* main loop on symplectic 2-subspace */
  for (dim = 0; dim < g; dim++)
  {
    int cleared = 0;
    i = 2 * dim + 1;
    /* lines 0..2d-1 already cleared */
    while ((j = pivot_line(m, i, len)) == 0)
    {
      /* no intersection -> move ci to end */
      swap_step(p, m, i, len);
      len--;
      if (len == 2*dim)
      {
        if (d) *d = diag;
        return gc_all(av, d ? 2 : 1, &p, d);
      }
    }

    /* move j to i + 1 */
    if (j != i+1)
      swap_step(p, m, j, i + 1);
    j = i + 1;

    /* make sure gcoeff(m,i,j) > 0 */
    if (signe(gcoeff(m,i,j)) < 0)
      swap_step(p, m, i, j);

    while(!cleared)
    {
      /* clear row i */
      for (k = j + 1; k <= len; k++)
        if (signe(gcoeff(m,i,k)))
        {
          if (gequal0(remii(gcoeff(m,i,k), gcoeff(m,i,j))))
          {
            GEN q = gneg(gdiv(gcoeff(m,i,k), gcoeff(m,i,j)));
            transvect_step(p, m, k, j, q);
          }
          else
            bezout_step(p, m, j, k, gcoeff(m,i,j), gcoeff(m,i,k));
        }
      cleared = 1;
      /* clear row j */
      for (k = j + 1; k <= len; k++)
        if (signe(gcoeff(m,j,k)))
        {
          if (gequal0(remii(gcoeff(m,j,k), gcoeff(m,i,j))))
          {
            GEN q = gdiv(gcoeff(m,j,k), gcoeff(m,i,j));
            transvect_step(p, m, k, i, q);
          }
          else
          {
            bezout_step(p, m, i, k, gcoeff(m,j,i), gcoeff(m,j,k));
            /* warning: row i now contains some ck.cl... */
                        cleared = 0;
          }
        }
    }
    gel(diag, dim + 1) = gcoeff(m,i,j);
  }
  if (d) *d = diag;
  return gc_all(av, d ? 2: 1, &p, d);
}

/* below is GP code from Pascal converted to C by Bill. */

static GEN
make_Aprim(GEN A, long ia, long ib)
{
  long i, j = 0, lA = lg(A);
  GEN Aprim;
  if (ib)
  {
    GEN a = gel(A, ia), b = gel(A, ib);
    Aprim = cgetg(lA-2, t_VEC);
    for (i = 1; i < lA; ++i)
      if (i != ia && i != ib)
        gel(Aprim, ++j) = gdiv(gsub(gsub(gmulsg(2, gel(A, i)), a), b), gsub(b, a));
  }
  else
  {
    GEN a = gel(A, ia);
    Aprim = cgetg(lA-1, t_VEC);
    for (i = 1; i < lA; ++i)
      if (i != ia)
        gel(Aprim, ++j) = gdiv(gsub(a, gmulsg(2, gel(A, i))), a);
  }
  return Aprim;
}

static GEN
sqrt_affinereduction(GEN Aprim, GEN z, long prec)
{
  pari_sp av = avma;
  GEN p = gen_1;
  long i, l = lg(Aprim), s = 0;
  for (i = 1; i < l; ++i)
  {
    if (signe(real_i(gel(Aprim, i))) > 0)
    {
      s++;
      p = gmul(p, gsqrt(gsub(gel(Aprim, i), z), prec));
    }
    else
      p = gmul(p, gsqrt(gsub(z, gel(Aprim, i)), prec));
  }
  return gc_upto(av, gmul(p, powIs(s)));
}

static long
intersection_abbd(GEN A, long ia, long ib, long ic, long id, long prec)
{
  pari_sp av = avma;
  long k = lg(A)-1;
  GEN a = gel(A, ia), b = gel(A, ib), d = gel(A, id);
  GEN fbd = gmul(gpowgs(gsqrt(gsub(d, b), prec), k),
      sqrt_affinereduction(make_Aprim(A, ib, id), gen_m1, prec));
  GEN fab = gmul(gpowgs(gsqrt(gsub(b, a), prec), k),
      sqrt_affinereduction(make_Aprim(A, ia, ib), gen_1, prec));
  return gc_long(av, gcmpgs(imag_i(gdiv(fbd, fab)), 0) < 0 ? -1: 1);
}

static long
intersection_abcb(GEN A, long ia, long ib, long ic, long id, long prec)
{
  pari_sp av = avma;
  long k = lg(A)-1;
  GEN a = gel(A, ia), b = gel(A, ib), c = gel(A, ic);
  GEN Aprim, fab, fcb;
  Aprim = make_Aprim(A, ic, ib);
  fcb = gmul(gpowgs(gsqrt(gsub(b, c), prec), k), sqrt_affinereduction(Aprim, stoi(1), prec));
  Aprim = make_Aprim(A, ia, ib);
  fab = gmul(gpowgs(gsqrt(gsub(b, a), prec), k), sqrt_affinereduction(Aprim, stoi(1), prec));
  return gc_long(av, gcmpgs(imag_i(gdiv(fab, fcb)), 0) < 0 ? -1: 1);
}

static long
intersection_abad(GEN A, long ia, long ib, long ic, long id, long prec)
{
  pari_sp av = avma;
  long k = lg(A)-1;
  GEN a = gel(A, ia), b = gel(A, ib), d = gel(A, id);
  GEN Aprim, fab, fad;
  long i, j = 0;
  Aprim = make_Aprim(A, ia, id);
  fad = gmul(gpowgs(gsqrt(gsub(d, a), prec), k), sqrt_affinereduction(Aprim, gen_m1, prec));
  Aprim = make_Aprim(A, ia, ib);
  for (i = 1; i <= k; ++i)
  {
    if (!((i == ia) || (i == ib)))
      gel(Aprim, ++j) = gdiv(gsub(gsub(gmulsg(2, gel(A, i)), a), b), gsub(b, a));
  }
  fab = gmul(gpowgs(gsqrt(gsub(b, a), prec), k), sqrt_affinereduction(Aprim, gen_m1, prec));
  return gc_long(av, gcmpgs(imag_i(gdiv(fab, fad)), 0) < 0 ? -1 : 1);
}

/* inner intersection I[ab].I[cd] */
/* assume different end points */
static long
intersection_inner(GEN A, long ia, long ib, long ic, long id, long prec)
{
  pari_sp av = avma;
  GEN a = gel(A, ia), b = gel(A, ib), c = gel(A, ic), d = gel(A, id);
  GEN xp, fp, xpab, pb, xpcd, fpab, fpcd, p;
  long i, lA = lg(A);
  GEN cprim = gdiv(gsub(gsub(gmulsg(2, c), a), b), gsub(b, a));
  GEN dprim = gdiv(gsub(gsub(gmulsg(2, d), a), b), gsub(b, a));
  GEN imc = imag_i(cprim), imd = imag_i(dprim);
  if (signe(imc)*signe(imd) == 1)
    return 0;
  /* on the same side */
  /* p the intersection */
  xp = imag_i(gmul(gconj(cprim), gsub(dprim, cprim)));
  fp = gsub(imd, imc);
  if (gcmp(gabs(xp, prec), gabs(fp, prec)) >= 0)
    return 0;
  /* discard if xp not in ]-1,1[ */
  xpab = gdiv(xp, fp);
  pb = gadd(gmul(gdivgs(gsub(b, a), 2), xpab), gdivgs(gadd(b, a), 2));
  xpcd = gdiv(gsub(gsub(gmulsg(2, pb), c), d), gsub(d, c));
  p = gen_1;
  for (i = 1; i < lA; ++i)
    if (i != ia && i != ib)
      p = gmul(p, gsqrt(gsub(xpab, gdiv(gsub(gsub(gmulsg(2, gel(A, i)), a), b), gsub(b, a))), prec));
  /* should be in ]-1,1[ */
  fpab = gmul(gpowgs(gsqrt(gsub(b, a), prec), lA-1), p);
  p = gen_1;
  for (i = 1; i < lA; ++i)
    if (i != ic && i != id)
      p = gmul(p, gsqrt(gsub(xpcd, gdiv(gsub(gsub(gmulsg(2, gel(A, i)), c), d), gsub(d, c))), prec));
  fpcd = gmul(gpowgs(gsqrt(gsub(d, c), prec), lA-1), p);
  return gc_long(av, 2*signe(fp)*signe(real_i(gdiv(fpab, fpcd))));
}

static long
intersection(GEN A, long ia, long ib, long ic, long id, long prec)
{
  if (ia == ib || ic == id)
    return 0; /* bad entry */
  if ((ia == ic && ib == id) || (ia == id && ib == ic))
    return 0; /* self intersection */
  if (ia == ic)
    return intersection_abad(A, ia, ib, ic, id, prec);
  if (ib == ic)
    return intersection_abbd(A, ia, ib, ic, id, prec);
  if (ia == id)
    return -intersection_abbd(A, ic, id, ia, ib, prec);
  if (ib == id)
    return intersection_abcb(A, ia, ib, ic, id, prec);
  return intersection_inner(A, ia, ib, ic, id, prec);
}

static GEN
intersection_spanning(GEN A, GEN tree, long prec)
{
  long i, j, n = lg(tree)-1;
  GEN res = cgetg(n+1, t_MAT);
  for (i = 1; i <= n; ++i)
    gel(res, i) = cgetg(n+1, t_VECSMALL);
  for (i = 1; i <= n; ++i)
  {
    coeff(res, i, i) = 0;
    for (j = i+1; j <= n; ++j)
    {
      long s = intersection(A, mael(tree, i, 1), mael(tree, i, 2),
                               mael(tree, j, 1), mael(tree, j, 2), prec);
      coeff(res, i, j) = s;
      coeff(res, j, i) = -s;
    }
  }
  return zm_to_ZM(res);
}

static GEN
int_periods_affinereduction(GEN C, long i1, long i2, long prec)   /* vec */
{
  pari_sp av = avma;
  long g = itos(gel(C, 1));
  GEN A = gel(C, 2), a = gel(A, i1), b = gel(A, i2);
  GEN h = gel(C, 4), int_points = gel(C, 5);
  GEN geom_factor, decprim, Aprim, res, fact;
  long i, j, l = lg(int_points);
  if (gcmp(real_i(a), real_i(b)) > 0)
    pari_err_BUG("hyperellperiods");
  geom_factor = gdivgs(gsub(b, a), 2);
  decprim = gdiv(gadd(b, a), gsub(b, a));
  Aprim = make_Aprim(A, i1, i2);
  res = cgetg(g+1, t_COL);
  gel(res, 1) = ginv(sqrt_affinereduction(Aprim, gen_0, prec));
  for (j = 1; j < g; ++j)
    gel(res, j + 1) = gmul(gel(res, j), decprim);
  for (i = 1; i < l; ++i)
  {
    GEN x  = gmael(int_points, i, 1), dx = gmael(int_points, i, 2);
    GEN tp = gdiv(dx, sqrt_affinereduction(Aprim, x, prec));
    GEN tm = gdiv(dx, sqrt_affinereduction(Aprim, gneg(x), prec));
    gel(res, 1) = gadd(gel(res, 1), gadd(tp, tm));
    for (j = 2; j <= g; ++j)
    {
      tp = gmul(tp, gadd(decprim, x));
      tm = gmul(tm, gsub(decprim, x));
      gel(res, j) = gadd(gel(res, j), gadd(tp, tm));
    }
  }
  fact = gdiv(mulcxI(h), gpowgs(gsqrt(geom_factor, prec), lg(Aprim)-1));
  gel(res, 1) = gmul(gel(res, 1), fact);
  for (j = 2; j <= g; ++j)
  {
    fact = gmul(fact, geom_factor);
    gel(res, j) = gmul(gel(res, j), fact);
  }
  return gc_GEN(av, res);
}

static GEN
periods_spanning(GEN C, long prec)
{
  GEN tree = gel(C, 3);
  long k, n = lg(tree)-1;
  GEN res = cgetg(n+1, t_MAT);
  for (k = 1; k <= n; ++k)
  {
    long i = mael(tree, k, 1), j = mael(tree, k, 2);
    gel(res, k) = gmul2n(int_periods_affinereduction(C, i, j, prec), 1);
  }
  return res;
}

static GEN
t_opt(GEN D, GEN M1, GEN lambda, long prec)
{
  return gasinh(gdiv(gadd(D, glog(gmulsg(4, M1), prec)), lambda), prec);
}

static GEN
phi_bound(GEN tau, GEN lambda, long prec)
{
  GEN lam2 = gsqr(lambda);
  GEN Ytau = gsqrt(gmul(lam2, gsin(tau, prec)), prec);
  GEN Xtau = gdiv(gsqrt(gsub(gsqr(Ytau), gmul(lam2, gsqr(gsin(tau, prec)))), prec), gtan(tau, prec));
  return gadd(gdiv(gen_2, gcos(Ytau, prec)), ginv(gsinh(Xtau, prec)));
}

static GEN
h_opt(GEN D, GEN tau, GEN M2, GEN lambda, long prec)
{
  return gdiv(gmul(mulsr(2, mppi(prec)), tau),
              glog(gaddsg(1, gmul(gmul(gmulsg(2, M2), phi_bound(tau, lambda, prec)), gexp(D, prec))), prec));
}

static GEN
integration_parameters(GEN A, GEN tree, GEN tau, GEN D, GEN lambda, long prec, long *pnpoints)
{
  GEN h = h_opt(D, tau, gen_1, lambda, prec);
  *pnpoints = itos(gceil(gdiv(t_opt(D, gen_2, lambda, prec), h)));
  return h;
}

static void
integration_points_thsh(GEN h, long npoints, GEN lambda, long prec, GEN *ph, GEN *pres)
{
  pari_sp av = avma;
  long k;
  GEN eh = gexp(h, prec), eh_inv = ginv(eh), ekh = gen_1, ekh_inv = gen_1;
  GEN res = cgetg(npoints+1, t_VEC);
  for (k = 1; k <= npoints; ++k)
  {
    GEN sh, ch2, esh, esh_inv, chsh2_i, shsh2, thsh;
    ekh = gmul(ekh, eh);
    ekh_inv = gmul(ekh_inv, eh_inv);
    sh = gdivgs(gsub(ekh, ekh_inv), 2);
    ch2 = gadd(ekh, ekh_inv);
    esh = gexp(gmul(lambda, sh), prec);
    esh_inv = ginv(esh);
    chsh2_i = ginv(gadd(esh, esh_inv));
    shsh2 = gsub(esh, esh_inv);
    thsh = gmul(shsh2, chsh2_i);
    gel(res, k) = mkvec2(thsh, gmul(ch2, chsh2_i));
  }
  *ph = gmul(h, lambda);
  *pres = res;
 (void) gc_all(av, 2, ph, pres);
}

static GEN
tau_3(GEN ai, GEN aj, GEN ak, GEN lambda, long prec)
{
  GEN zk = gdiv(gsub(gsub(gmulsg(2, ak), ai), aj), gsub(aj, ai));
  GEN xItau = gasinh(gdiv(gatanh(zk, prec), lambda), prec);
  return gabs(imag_i(xItau), prec);
}

static GEN
tau_edge(GEN A, long i, long j, GEN lambda, long prec)
{
  GEN tauij = utoipos(4);
  long l = lg(A), k;
  for (k = 1; k < l; ++k)
  {
    if (k == i || k == j)
      continue;
    tauij = gmin(tauij, tau_3(gel(A, i), gel(A, j), gel(A, k), lambda, prec));
  }
  return tauij;
}

static void
max_spanning(GEN A, long nedges, GEN lambda, long prec, GEN *ptree, GEN *ptaumin)
{
  pari_sp av = avma;
  GEN tau_v, tau_c, per;
  long z;
  GEN taken, tree, taumin;
  long i, j, k;
  long n = lg(A)-1, m = (n*(n-1))>>1;
  tau_v = cgetg(m+1, t_VEC);
  tau_c = cgetg(m+1, t_VEC);
  z = 1;
  for (i = 1; i <= n; ++i)
    for (j = i+1; j <= n; ++j)
    {
      gel(tau_v, z) = tau_edge(A, i, j, lambda, prec);
      if (gcmp(real_i(gel(A, i)), real_i(gel(A, j))) > 0)
        gel(tau_c, z) = mkvecsmall2(j, i);
      else
        gel(tau_c, z) = mkvecsmall2(i, j);
      z++;
    }
  per = indexsort(tau_v);
  tau_v = vecpermute(tau_v, per);
  tau_c = vecpermute(tau_c, per);
  taken = zero_Flv(n);
  tree = cgetg(nedges+1, t_VEC);
  taken[mael(tau_c, m, 1)] = 1;
  taumin = gel(tau_v, m);
  for (k = 1; k <= nedges; ++k)
  {
    z = m;
    while(taken[mael(tau_c, z, 1)]+taken[mael(tau_c, z, 2)] != 1)
      z--;
    gel(tree, k) = gel(tau_c, z);
    taumin = gmin_shallow(taumin, gel(tau_v, z));
    taken[mael(tau_c, z, 1)] = taken[mael(tau_c, z, 2)] = 1;
  }
  *ptree = tree;
  *ptaumin = taumin;
  (void)gc_all(av, 2, ptaumin, ptree);
}

static GEN
periodmat(GEN P, long prec)
{
  pari_sp av = avma;
  GEN l = leading_coeff(P), A = roots(P, prec);
  GEN hc, lambda;
  GEN tree, tau, h, coh1x_homC, IntC, ABtoC;
  long g = (lg(A)-2)/2;
  long npoints;
  lambda = Pi2n(-1, DEFAULTPREC);
  max_spanning(A, 2*g, lambda, DEFAULTPREC, &tree, &tau);
  h = integration_parameters(A, tree, tau, stoi(prec), lambda,
                             DEFAULTPREC, &npoints);
  h = rtor(h, prec);
  lambda = Pi2n(-1,prec);
  hc = mkvec5(stoi(g), A, tree, gen_0, gen_0);
  integration_points_thsh(h, npoints, lambda, prec, &gel(hc, 4), &gel(hc, 5));
  coh1x_homC = periods_spanning(hc, prec);
  IntC = intersection_spanning(A, tree, prec);
  ABtoC = symplectic_reduction(IntC, g, NULL);
  return gc_upto(av, gdiv(gmul(coh1x_homC, ABtoC), gmul2n(gsqrt(l, prec),-1)));
}
static long
hyperellgenus(GEN H)
{ long d = degpol(H); return ((d+1)>>1)-1; }

/* return 4P + Q^2 */
static GEN
check_hyperell(GEN PQ)
{
  GEN H;
  if (is_vec_t(typ(PQ)) && lg(PQ)==3)
    H = gadd(gsqr(gel(PQ, 2)), gmul2n(gel(PQ, 1), 2));
  else
    H = gmul2n(PQ, 2);
  return typ(H) == t_POL? H: NULL;
}

static GEN
genus2BSDperiod(GEN C, long prec)
{
  pari_sp av = avma;
  forsubset_t iter;
  GEN PQ, P, M, Om = NULL, Omr, d, r, v;
  long g;
  PQ = hyperellminimalmodel(C, NULL, NULL);
  P = gadd(gmulsg(4, gel(PQ, 1)), gsqr(gel(PQ, 2)));
  g = hyperellgenus(P);
  M = real_i(periodmat(P, prec));
  forsubset_init(&iter, mkvec2s(2*g,g));
  while ((v = forsubset_next(&iter)))
  {
    Om = extract0(M, identity_perm(g), v);
    if (expo(gabs(det(Om), prec))>-(prec>>1))
      break;
  }
  Omr = bestappr(gmul(ginv(Om), M), int2n(prec>>1));
  d = denominator(Omr, NULL);
  r = gabs(gdiv(gmul(det(Om), det(mathnf0(gmul(Omr, d), 0))), gsqr(d)), prec);
  return gc_upto(av, r);
}

GEN
hyperellperiods(GEN C, long flag, long prec)
{
  pari_sp av = avma;
  GEN M, H;
  long g;
  if (flag==2) return genus2BSDperiod(C, prec);
  H = check_hyperell(C);
  if (!H) pari_err_TYPE("hyperellperiods", C);
  if (flag<0 || flag>1) pari_err_FLAG("hyperellperiods");
  g = hyperellgenus(H); if (g < 1) pari_err_DOMAIN("hyperellperiods","genus","=",gen_0,C);
  M = periodmat(H, prec);
  if (flag==0) M = gauss(vecslice(M,1,g), vecslice(M,g+1,2*g));
  return gc_upto(av, M);
}
