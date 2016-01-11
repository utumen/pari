/* Copyright (C) 2014  The PARI group.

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

#define dbg_printf(lvl) if (DEBUGLEVEL >= (lvl)) err_printf

/**
 * SECTION: Functions dedicated to finding a j-invariant with a given
 * trace.
 */

/* TODO: This code is shared with
 * torsion_compatible_with_characteristic() in 'torsion.c'. */
static void
hasse_bounds(long *low, long *high, long p)
{
  long two_sqrt_p = usqrt(4*p);
  *low = p + 1 - two_sqrt_p;
  *high = p + 1 + two_sqrt_p;
}


/*
 * a and b must be the result of factoru_pow(), and b must divide a
 * exactly.
 */
INLINE void
famatsmall_divexact(GEN a, GEN b)
{
  long i, j;
  for (i = j = 1; j < lg(gel(a, 1)) && i < lg(gel(b, 1)); ++j)
    if (gel(a, 1)[j] == gel(b, 1)[i])
      gel(a, 2)[j] -= gel(b, 2)[i++];

  for (i = j = 1; j < lg(gel(a, 1)); ++j) {
    if (gel(a, 2)[j]) {
      gel(a, 1)[i] = gel(a, 1)[j];
      gel(a, 2)[i] = gel(a, 2)[j];
      ++i;
    }
  }
  if (i == 1) {
    /* b == a, so a must now be 1. */
    gel(a, 1)[1] = 1;
    gel(a, 2)[1] = 0;
    setlg(gel(a, 1), 2);
    setlg(gel(a, 2), 2);
  } else {
    setlg(gel(a, 1), i);
    setlg(gel(a, 2), i);
  }
}


/*
 * This is Sutherland, 2009, TestCurveOrder.
 *
 * [a4, a6] and p specify an elliptic curve over FF_p.  N is a
 * two-element array containing the two possible curve orders, and n
 * is a two-element array containg the corresponding factorisations as
 * famats.
 */
static long
test_curve_order(
  norm_eqn_t ne, ulong a4, ulong a6,
  long N0, long N1, GEN n0, GEN n1,
  const long hasse[2])
{
  pari_sp ltop = avma, av;
  ulong a4t, a6t;
  long m0, m1;
  long hasse_low, hasse_high;
  ulong p = ne->p, pi = ne->pi, T = ne->T;
  ulong swapped = 0;

  if (p <= 11) {
    long card = (long)p + 1 - Fl_elltrace(a4, a6, p);
    return card == N0 || card == N1;
  }

  /* [a4, a6] is the given curve and [a4t, a6t] is its quadratic
   * twist. */
  Fl_elltwist_disc(a4, a6, T, p, &a4t, &a6t);

  m0 = m1 = 1;

  if (N0 + N1 != 2 * (long)p + 2)
    pari_err_BUG("test_curve_order");

  hasse_low = hasse[0];
  hasse_high = hasse[1];

  av = avma;
  for ( ; ; ) {
    GEN pt, Q, tmp;
    long a1, x, n_s;

    pt = random_Flj_pre(a4, a6, p, pi);
    Q = Flj_mulu_pre(pt, m0, a4, p, pi);
    /* TODO: Work out how to avoid this copying. */
    tmp = gcopy(n0);
    famatsmall_divexact(tmp, factoru(m0));
    n_s = Flj_order_ufact(Q, N0 / m0, tmp, a4, p, pi);

    if (n_s == 0) {
      /* If m0 divides N1 and m1 divides N0 and N0 < N1,
       * then swap. */
      if ( ! swapped && N1 % m0 == 0 && N0 % m1 == 0) {
        swapspec(n0, n1, N0, N1);
        swapped = 1;
        continue;
      } else {
        avma = ltop;
        return 0;
      }
    }

    m0 *= n_s;
    a1 = (2 * p + 2) % m1;
    /* Using ceil(n/d) = (n + d - 1)/d */
    x = (hasse_low + m0 - 1) / m0;
    x *= m0;
    for ( ; x <= hasse_high; x += m0) {
      if ((x % m1) == a1 && x != N0 && x != N1)
        break;
    }
    /* We exited the loop because we finished iterating, not because
     * of the break.  That means every x in N was either N0 or N1, so
     * we return true. */
    if (x > hasse_high) {
      avma = ltop;
      return 1;
    }

    lswap(a4, a4t);
    lswap(a6, a6t);
    lswap(m0, m1);
    avma = av;
  }
}

INLINE int
jac_eq_or_opp(GEN P, GEN Q, ulong p, ulong pi)
{
  /* (X1:Y1:Z1) and (X2:Y2:Z2) in Jacobian coordinates are equal
   * or opposite iff X1 Z2^2 = X2 Z1^2. */
  return ! Fl_sub(Fl_mul_pre(P[1], Fl_sqr_pre(Q[3], p, pi), p, pi),
                  Fl_mul_pre(Q[1], Fl_sqr_pre(P[3], p, pi), p, pi), p);
}


/* This is Sutherland 2009 Algorithm 1.1 */
static long
find_j_inv_with_given_trace(
  ulong *j_t, norm_eqn_t ne, long rho_inv, long max_curves)
{
  pari_sp ltop = avma, av;
  long curves_tested = 0, batch_size;
  long N0, N1, hasse[2];
  GEN n0, n1;
  long i, found = 0;
  ulong p = ne->p, pi = ne->pi;
  long t = ne->t;
  ulong p1 = p + 1, j = 0, m, c_1728 = 1728 % p;
  GEN A4, A6, tx, ty;
  /* This number must be the same as LAST_X1_LEVEL in 'torsion.c', */
  enum { MAX_X1_CURVE_LVL = 39 };

  /* ellap(ellinit(ellfromj(Mod(1,2)))) == -1
   * ellap(ellinit(ellfromj(Mod(1,3)))) ==  1
   * ellap(ellinit(ellfromj(Mod(2,3)))) ==  2 */
  if (p == 2 || p == 3) {
    if (t == 0)
      pari_err_BUG("find_j_inv_with_given_trace");
    *j_t = t;
    return 1;
  }

  N0 = (long)p1 - t;
  N1 = (long)p1 + t;
  n0 = factoru(N0);
  n1 = factoru(N1);

  /* FIXME: Select m more intelligently.  Currently just the biggest
   * common divisor of N0 and N1 less than 39. */
  m = cgcd(N0, N1);
  av = avma;
  if (m > MAX_X1_CURVE_LVL) {
    GEN factm = factoru(m);
    long nfactors = lg(gel(factm, 1)) - 1;
    for (i = 1; i <= nfactors; ) {
      m /= gel(factm, 1)[i];
      if (m <= MAX_X1_CURVE_LVL)
        break;
      gel(factm, 2)[i] -= 1;
      if (gel(factm, 2)[i] == 0)
        ++i;
    }
    avma = av;
  }

  /* Select batch size so that we have roughly a 50% chance of finding
   * a good curve in a batch. */
  batch_size = 1.0 + rho_inv / (2.0 * m);
  A4 = cgetg(batch_size + 1, t_VECSMALL);
  A6 = cgetg(batch_size + 1, t_VECSMALL);
  tx = cgetg(batch_size + 1, t_VECSMALL);
  ty = cgetg(batch_size + 1, t_VECSMALL);

  dbg_printf(2)("  Selected torsion constraint m = %lu and batch "
             "size = %ld\n", m, batch_size);

  hasse_bounds(&hasse[0], &hasse[1], p);

  av = avma;
  while ( ! found && (max_curves <= 0 || curves_tested < max_curves)) {
    random_curves_with_m_torsion((ulong *)(A4 + 1), (ulong *)(A6 + 1),
                                 (ulong *)(tx + 1), (ulong *)(ty + 1),
                                 batch_size, m, p);
    for (i = 1; i <= batch_size; ++i) {
      ulong a4, a6;
      GEN P, p1P, tP;
      ++curves_tested;
      a4 = A4[i];
      a6 = A6[i];
      j = Fl_ellj_pre(a4, a6, p, pi);
      if (j == 0 || j == c_1728)
        continue;

      P = random_Flj_pre(a4, a6, p, pi);
      p1P = Flj_mulu_pre(P, p1, a4, p, pi);
      tP = Flj_mulu_pre(P, t, a4, p, pi);

      if (jac_eq_or_opp(p1P, tP, p, pi)
          && test_curve_order(ne, a4, a6, N0, N1, n0, n1, hasse)) {
        found = 1;
        break;
      }
      avma = av;
    }
  }
  *j_t = j;
  avma = ltop;
  return curves_tested;
}


/**
 * SECTION: Functions for dealing with polycyclic presentations.
 */

static GEN
next_generator(GEN DD, long D, ulong u, long filter, ulong *p)
{
  pari_sp av = avma, av1;
  GEN gen, genred;
  long norm;
  while (1) {
    *p = unextprime(*p + 1);
    if (kross(D, (long)*p) != -1 && u % *p != 0 && filter % *p != 0) {
      gen = primeform_u(DD, *p);
      av1 = avma;

      /* If the reduction of gen has norm = 1, then it is the identity
       * form and is therefore skipped. */
      genred = redimag(gen);
      norm = itos(gel(genred, 1));
      avma = av1;
      if (norm != 1)
        break;
      avma = av;
    }
  }
  return gen;
}


/* These wrappers circumvent a restriction in the C89 standard which
 * requires that, for example, (S (*)(void *)) and (S (*)(T *)) are
 * incompatible function pointer types whenever T != void (which is at
 * least slightly surprising).  This prevents us from using explicit
 * casts (ulong (*)(void *)) hash_GEN and (int (*)(void *, void *))
 * gequal in the call to hash_create and obliges us to use these
 * wrapper functions to do the cast explicitly.
 *
 * Refs:
 * - Annex J.2
 * - Section 6.3.2.3, paragraph 8
 * - Section 6.7.5.1, paragraph 2
 * - Section 6.7.5.3, paragraph 15
 */
static ulong
hash_GEN_wrapper(void *x)
{
  return hash_GEN((GEN) x);
}

static int
gequal_wrapper(void *x, void *y)
{
  return gequal((GEN) x, (GEN) y);
}


INLINE long *
evec_ri(long r[], long i)
{
  return r + (i * (i - 1) >> 1);
}

/* Reduces evec e so that e[i] < n[i] (e[i] are assumed to be
 * nonnegative) using pcp (n,r,k). Does not check for overflow -- this
 * could be an issue for large groups. */
INLINE void
evec_reduce(long e[], long n[], long r[], long k)
{
  long i, j, q, *ri;
  if (!k)
    return;
  for (i = k - 1; i > 0; i--) {
    if (e[i] >= n[i]) {
      q = e[i] / n[i];
      ri = evec_ri(r, i);
      for (j = 0; j < i; j++)
        e[j] += q * ri[j];
      e[i] -= q * n[i];
    }
  }
  e[0] %= n[0];
}

/* Computes e3 = log(a^e1*a^e2) in terms of the given polycyclic
 * presentation (here a denotes the implicit vector of generators) */
INLINE void
evec_compose(long e3[], long e1[], long e2[], long n[], long r[], long k)
{
    long i;
    for (i = 0; i < k; i++)
      e3[i] = e1[i] + e2[i];
    evec_reduce(e3, n, r, k);
}

/* Converts an evec to an integer index corresponding to the
 * multi-radix representation of the evec with moduli corresponding to
 * the subgroup orders m[i] */
INLINE long
evec_to_index(long e[], long m[], long k)
{
  long i, index = e[0];
  for (i = 1; i < k; i++)
    index += e[i] * m[i - 1];
  return index;
}

INLINE void
evec_copy(long f[], long e[], long k)
{
  long i;
  for (i = 0; i < k; ++i)
    f[i] = e[i];
}

INLINE void
evec_clear(long e[], long k)
{
  long i;
  for (i = 0; i < k; ++i)
    e[i] = 0;
}

/* e1 and e2 may overlap */
/* Note that this function is not very efficient because it does not
 * know the orders of the elements in the presentation, only the
 * relative orders */
INLINE void
evec_inverse(long e2[], long e1[], long n[], long r[], long k)
{
  pari_sp av = avma;
  long i, *e3, *e4;

  e3 = new_chunk(k);
  e4 = new_chunk(k);
  evec_clear(e4, k);
  evec_copy(e3, e1, k);
  /* We have e1 + e4 = e3 which we maintain throughout while making e1
   * the zero vector */
  for (i = k - 1; i >= 0; i--) {
    if (e3[i]) {
      e4[i] += n[i] - e3[i];
      evec_reduce(e4, n, r, k);
      e3[i] = n[i];
      evec_reduce(e3, n, r, k);
    }
  }
  evec_copy(e2, e4, k);
  avma = av;
}

/* e1 and e2 may overlap */
/* This is a faster way to compute inverses, if the presentation
 * element orders are known (these are specified in the array o, the
 * array n holds the relative orders) */
INLINE void
evec_inverse_o(long e2[], long e1[], long n[], long o[], long r[], long k)
{
    long j;
    for (j = 0; j < k; j++)
      e2[j] = (e1[j] ? o[j] - e1[j] : 0);
    evec_reduce(e2, n, r, k);
}

/* Computes the order of the group element a^e using the pcp (n,r,k) */
INLINE long
evec_order(long e[], long n[], long r[], long k)
{
  pari_sp av = avma;
  long *f = new_chunk(k);
  long i, j, o, m;

  evec_copy(f, e, k);
  for (o = 1, i = k - 1; i >= 0; i--) {
    if (f[i]) {
      m = n[i] / cgcd(f[i], n[i]);
      for (j = 0; j < k; j++)
        f[j] *= m;
      evec_reduce(f, n, r, k);
      o *= m;
    }
  }
  avma = av;
  return o;
}

/* Computes orders o[] for each generator using relative orders n[]
 * and power relations r[] */
INLINE void
evec_orders(long o[], long n[], long r[], long k)
{
  pari_sp av = avma;
  long i, *e = new_chunk(k);

  evec_clear(e, k);
  for (i = 0; i < k; i++) {
    e[i] = 1;
    if (i)
      e[i - 1] = 0;
    o[i] = evec_order(e, n, r, k);
  }
  avma = av;
}

INLINE int
evec_equal(const long e1[], const long e2[], long k)
{
  long j;
  for (j = 0; j < k; ++j)
    if (e1[j] != e2[j])
      break;
  return j == k;
}

INLINE void
index_to_evec(long e[], long index, const long m[], long k)
{
  long i;
  for (i = k - 1; i > 0; --i) {
    e[i] = index / m[i - 1];
    index -= e[i] * m[i - 1];
  }
  e[0] = index;
}

INLINE void
evec_n_to_m(long m[], const long n[], long k)
{
  long i;
  m[0] = n[0];
  for (i = 1; i < k; ++i)
    m[i] = m[i - 1] * n[i];
}

#define HALFLOGPI 0.57236494292470008707171367567653

/*
 * Based on logfac() in Sutherland's classpoly package.
 *
 * Ramanujan approximation to log(n!), accurate to O(1/n^3)
 */
INLINE double
logfac(long n)
{
  return n * log(n) - (double) n +
    log((double) n * (1.0 + 4.0 * n * (1.0 + 2.0 * n))) / 6.0 +
    HALFLOGPI;
}


#define LOG2E 1.44269504088896340735992468100189


/* This is based on Sutherland 2009, Lemma 8 (p31). */
static double
upper_bound_on_classpoly_coeffs(long D, long h, GEN qfinorms)
{
  pari_sp ltop = avma;
  GEN C = dbltor(2114.567);
  double Mk, m, logbinom;
  GEN tmp = mulrr(mppi(LOWDEFAULTPREC), sqrtr(stor(-D, LOWDEFAULTPREC)));
  /* We treat this case separately since the table is not initialised
   * when h = 1. This is the same as in the for loop below but with ak
   * = 1. */
  double log2Mk = dbllog2r(mpadd(mpexp(tmp), C));
  double res = log2Mk;
  ulong maxak = 1;
  double log2Mh = log2Mk;

  pari_sp btop = avma;
  ulong k;
  for (k = 2; k <= h; ++k) {
    ulong ak = uel(qfinorms, k);
    /* Unfortunately exp(tmp/a[k]) can overflow for even moderate
     * discriminants, so we need to do this calculation with t_REALs
     * instead of just doubles.  Sutherland has a (much more
     * complicated) implementation in the classpoly package which
     * should be consulted if this ever turns out to be a bottleneck.
     *
     * [Note that one idea to avoid t_REALs is the following: we have
     * log(e^x + C) - x <= log(2) ~ 0.69 for x >= log(C) ~ 0.44 and
     * the difference is basically zero for x slightly bigger than
     * log(C).  Hence for large discriminants, we will always have x =
     * \pi\sqrt{-D}/ak >> log(C) and so we could approximate log(e^x +
     * C) by x.] */
    log2Mk = dbllog2r(mpadd(mpexp(divru(tmp, ak)), C));
    res += log2Mk;
    if (ak > maxak) {
      maxak = ak;
      log2Mh = log2Mk;
    }
    avma = btop;
  }

  Mk = pow(2.0, log2Mh);
  m = floor((h + 1)/(Mk + 1.0));
  /* This line computes "log2(itos(binomialuu(h, m)))".  The smallest
   * fundamental discriminant for which logbinom is not zero is
   * -1579751. */
  logbinom = (m > 0 && m < h)
    ? LOG2E * (logfac(h) - logfac(m) - logfac(h - m))
    : 0;
  avma = ltop;
  return res + logbinom - m * log2Mh + 2.0;
}

#if 0
static void
orient_pcp_backup(classgp_pcp_t G, long *ni, long D, long u, hashtable *tbl)
{
  pari_sp av = avma;
  /* NB: MAX_ORIENT_P = 199 seems to suffice, but can be increased if
   * necessary. */
  enum { MAX_ORIENT_P = 199 };
  long *L = G->L, *n = G->n, *r = G->r, *m = G->m, *o = G->o;
  long i, *ps = G->orient_p, *qs = G->orient_q, *reps = G->orient_reps;
  long *e2, *e3, k = G->k, lvl = inv_level(G->inv);
  GEN DD = stoi(D);

  for (i = 0; i < k; ++i) {
    ps[i] = -1;
    if (o[i] > 2)
      break;
  }
  for (++i; i < k; ++i)
    ps[i] = (o[i] > 2) ? 0 : -1; // -!(o[i] > 2)

  e2 = new_chunk(k);
  e3 = new_chunk(k);
  for (i = 0; i < k; ++i) {
    long p;
    if (ps[i])
      continue;
    p = L[i];
    while ( ! ps[i]) {
      pari_sp av1 = avma;
      GEN P;
      long j, *e, idx;
      hashentry *he;

      do p = unextprime(p + 1);
      while (!(u % p) || kross(D, p) == -1
          || !(lvl % p) || !(D % (p * p)));
      if (p > MAX_ORIENT_P)
        break;

      // Get evec e corresponding to P
      P = redimag(primeform_u(DD, p));
      he = hash_search(tbl, P);
      avma = av1;
      if ( ! he)
        pari_err_BUG("orient_pcp");
      idx = itos((GEN) he->val);

      e = &reps[i * k];
      index_to_evec(e, idx, m, k);

      if ( ! e[i])
        continue;
      for (j = i + 1; j < k; ++j)
        if (e[j])
          break;
      if (j < k)
        continue;

      // make sure that swapping L[i] with its inverse in the rep of
      // Ls[i][0] yields an element distinct from both Ls[i][0]
      // *and* its inverse

      // e2 is e except with e[i] inverted
      for (j = 0; j < i; j++)
        e2[j] = e[j];
      e2[j] = o[j] - e[i];
      ++j;
      while (j < k)
        e2[j++] = 0;
      evec_reduce(e2, n, r, k);

      // If e1 == e2, continue...
      if (evec_equal(e, e2, k))
        continue;

      // e3 is the inverse of e
      for (j = 0; j <= i; ++j)
        e3[j] = (e[j] ? o[j] - e[j] : 0);
      while (j < k)
        e3[j++] = 0;
      evec_reduce(e3, n, r, k);

      // If e2 == e3, continue...
      if (evec_equal(e2, e3, k))
        continue;

      ps[i] = p;
      qs[i] = 1;
    }
    if ( ! ps[i])
      pari_err_BUG("orient_pcp");
  }

  // FIXME: Untidy! :(
  if (ni) {
    GEN N = qfb_nform(D, *ni);
    hashentry *he = hash_search(tbl, N);
    if ( ! he)
      pari_err_BUG("oriented_n_action");
    *ni = itos((GEN) he->val);
  }
  avma = av;
}
#endif

INLINE long
distinct_inverses(
  long f[], long ef[], long ei[], long n[], long o[], long r[], long k, long L0, long i)
{
  pari_sp av = avma;
  long j, *e2, *e3;

  if ( ! ef[i] || (L0 && ef[0]))
    return 0;
  for (j = i + 1; j < k; ++j)
    if (ef[j])
      break;
  if (j < k)
    return 0;

  e2 = new_chunk(k);
  evec_copy(e2, ef, i);
  e2[i] = o[i] - ef[i];
  for (j = i + 1; j < k; ++j)
    e2[j] = 0;
  evec_reduce(e2, n, r, k);

  if (evec_equal(ef, e2, k)) {
    avma = av;
    return 0;
  }

  e3 = new_chunk(k);
  evec_inverse_o(e3, ef, n, o, r, k);
  if (evec_equal(e2, e3, k)) {
    avma = av;
    return 0;
  }

  if (f) {
    evec_compose(e3, f, ei, n, r, k);
    if (evec_equal(e2, e3, k)) {
      avma = av;
      return 0;
    }

    evec_inverse_o(e3, e3, n, o, r, k);
    if (evec_equal(e2, e3, k)) {
      avma = av;
      return 0;
    }
  }
  avma = av;
  return 1;
}

INLINE long
next_prime_evec(
  long *qq, long f[], const long m[], long k,
  hashtable *tbl, long D, GEN DD, long u, long lvl, long ubound)
{
  pari_sp av = avma;
  hashentry *he;
  GEN P;
  long idx, q = *qq;

  // FIXME: Copypasta from above
  do q = unextprime(q + 1);
  while (!(u % q) || kross(D, q) == -1
      || !(lvl % q) || !(D % (q * q)));
  if (q > ubound)
    return 0;
  *qq = q;

  // Get evec f corresponding to q
  P = redimag(primeform_u(DD, q));
  he = hash_search(tbl, P);
  if ( ! he)
    pari_err_BUG("next_prime_evec");
  idx = itos((GEN) he->val);
  index_to_evec(f, idx, m, k);

  avma = av;
  return 1;
}

static void
orient_pcp(classgp_pcp_t G, long *ni, long D, long u, hashtable *tbl)
{
  pari_sp av = avma;
  /* NB: MAX_ORIENT_P = 199 seems to suffice, but can be increased if
   * necessary. */
  enum { MAX_ORIENT_P = 199 };
  long *L = G->L, *n = G->n, *r = G->r, *m = G->m, *o = G->o;
  long i, *ps = G->orient_p, *qs = G->orient_q, *reps = G->orient_reps;
  long *ef, *e, *ei, *f, k = G->k, lvl = inv_level(G->inv);
  GEN DD = stoi(D);

  memset(ps, 0, k * sizeof(long));
  memset(qs, 0, k * sizeof(long));
  memset(reps, 0, k * k * sizeof(long));

  for (i = 0; i < k; ++i) {
    ps[i] = -1;
    if (o[i] > 2)
      break;
  }
  for (++i; i < k; ++i)
    ps[i] = (o[i] > 2) ? 0 : -1; // -!(o[i] > 2)

  e = new_chunk(k);
  ei = new_chunk(k);
  f = new_chunk(k);

  for (i = 0; i < k; ++i) {
    long p;
    if (ps[i])
      continue;
    p = L[i];
    ef = &reps[i * k];
    while ( ! ps[i]) {
      if ( ! next_prime_evec(&p, ef, m, k, tbl, D, DD, u, lvl, MAX_ORIENT_P))
        break;
      evec_inverse_o(ei, ef, n, o, r, k);
      if ( ! distinct_inverses(NULL, ef, ei, n, o, r, k, G->L0, i))
        continue;
      ps[i] = p;
      qs[i] = 1;
    }
    if (ps[i])
      continue;

    p = unextprime(L[i] + 1);
    while ( ! ps[i]) {
      long q;

      if ( ! next_prime_evec(&p, e, m, k, tbl, D, DD, u, lvl, MAX_ORIENT_P))
        break;
      evec_inverse_o(ei, e, n, o, r, k);

      q = L[i];
      while ( ! qs[i]) {
        if ( ! next_prime_evec(&q, f, m, k, tbl, D, DD, u, lvl, p - 1))
          break;
        evec_compose(ef, e, f, n, r, k);
        if ( ! distinct_inverses(f, ef, ei, n, o, r, k, G->L0, i))
          continue;

        ps[i] = p;
        qs[i] = q;
      }
    }
    if ( ! ps[i])
      pari_err_BUG("orient_pcp");
  }

  // FIXME: Untidy! :(
  if (ni) {
    GEN N = qfb_nform(D, *ni);
    hashentry *he = hash_search(tbl, N);
    if ( ! he)
      pari_err_BUG("orient_pcp");
    *ni = itos((GEN) he->val);
  }
  avma = av;
}

/*
 * This is Sutherland 2009, Algorithm 2.2 (p16).
 */
static void
classgp_pcp(
  classgp_pcp_t G, double *height, long *ni,
  ulong h, long D, ulong u, long inv, long Lfilter, long orient)
{
  enum { MAX_GENS = 16, MAX_RLEN = MAX_GENS * (MAX_GENS - 1) / 2 };
  pari_sp av = avma;
  ulong curr_p;
  long h2, nelts, lvl = inv_level(inv);
  GEN DD, ident, T, v;
  hashtable *tbl;
  long i, rlen, datalen, L1, L2, filter = clcm(Lfilter, lvl);
  long k = 0, L[MAX_GENS], n[MAX_GENS], r[MAX_RLEN];

  memset(G, 0, sizeof *G);

  G->D = D;
  G->h = h;
  G->inv = inv;
  G->L0 = (inv_double_eta(inv) && inv_ramified(D, inv))
    ? inv_degree(NULL, NULL, inv) : 0;;
  G->enum_cnt = h / (1 + !!G->L0);
  G->Lfilter = filter;

  if (h == 1) {
    if (G->L0) pari_err_BUG("classgp_pcp");
    G->k = 0;
    G->_data = NULL;
    v = const_vecsmall(1, 1);
    *height = upper_bound_on_classpoly_coeffs(D, h, v);
    // FIXME: Set *ni too!?
    avma = av;
    return;
  }

  /* Hash table has a QFI as a key and the (boxed) index of that QFI
   * in T as its value */
  DD = stoi(D);
  tbl = hash_create(h, hash_GEN_wrapper, gequal_wrapper, 1);
  ident = redimag(primeform_u(DD, 1));
  hash_insert(tbl, ident, gen_0);

  T = vectrunc_init(h + 1);
  vectrunc_append(T, ident);
  nelts = 1;
  curr_p = 1;

  while (nelts < h) {
    GEN gamma_i, beta;
    hashentry *e;
    ulong N = glength(T), Tlen = N, ri = 1;

    if (nelts == 1 && G->L0) {
      curr_p = G->L0;
      gamma_i = qfb_nform(D, curr_p);
      beta = redimag(gamma_i);
      if (gequal1(gel(beta, 1))) {
        curr_p = 1;
        gamma_i = next_generator(DD, D, u, filter, &curr_p);
        beta = redimag(gamma_i);
      }
    } else {
      gamma_i = next_generator(DD, D, u, filter, &curr_p);
      beta = redimag(gamma_i);
    }
    while ((e = hash_search(tbl, beta)) == NULL) {
      ulong j;
      for (j = 1; j <= N; ++j) {
        GEN t = qficomp(beta, gel(T, j));
        vectrunc_append(T, t);
        hash_insert(tbl, t, stoi(Tlen++));
      }
      beta = qficomp(beta, gamma_i);
      ++ri;
    }
    if (ri > 1) {
      long j, si;
      L[k] = curr_p;
      n[k] = ri;
      nelts *= ri;

      N = 1;
      si = itos((GEN) e->val);
      for (j = 0; j < k; ++j) {
        evec_ri(r, k)[j] = (si / N) % n[j];
        N *= n[j];
      }
      ++k;
    }
  }

  // FIXME: put check_generators code here;

  v = cgetg(h + 1, t_VECSMALL);
  v[1] = 1;
  for (i = 2; i <= h; ++i)
    uel(v, i) = itou(gmael(T, i, 1));

  h2 = G->L0 ? h / 2 : h;
  *height = upper_bound_on_classpoly_coeffs(D, h2, v);

  /* The norms of the last one or two generators. */
  L1 = L[k - 1];
  L2 = k > 1 ? L[k - 2] : 1;
  /* 4 * L1^2 * L2^2 must fit in a ulong */
  if (2 * (1 + log2(L1) + log2(L2)) >= BITS_IN_LONG)
    pari_err_IMPL("classgp_pcp");

  /* classgp_pcp contains 6 arrays of length k (L, m, n, o, orient_p,
   * orient_q), one of length binom(k, 2) (r) and one of length k^2
   * (orient_reps). */
  rlen = k * (k - 1) / 2;
  datalen = 6 * k + rlen + k * k + 1;
  G->_data = cgetg(datalen, t_VECSMALL);
  G->L = G->_data + 1;
  G->m = G->L + k;
  G->n = G->m + k;
  G->o = G->n + k;
  G->r = G->o + k;
  G->orient_p = G->r + rlen;
  G->orient_q = G->orient_p + k;
  G->orient_reps = G->orient_q + k;
  G->k = k;

  evec_copy(G->L, L, k);
  evec_copy(G->n, n, k);
  evec_copy(G->r, r, rlen);
  evec_orders(G->o, n, r, k);
  evec_n_to_m(G->m, n, k);

  if (G->L0 && (G->L[0] != G->L0 || G->o[0] != 2))
    pari_err_BUG("classgp_pcp");

  if (orient)
    orient_pcp(G, ni, D, u, tbl);

  // FIXME: Repetition of this is ugly
  G->_data = gerepileupto(av, G->_data);
  G->L = G->_data + 1;
  G->m = G->L + k;
  G->n = G->m + k;
  G->o = G->n + k;
  G->r = G->o + k;
  G->orient_p = G->r + rlen;
  G->orient_q = G->orient_p + k;
  G->orient_reps = G->orient_q + k;
  return;
}


/* FIXME: Update these comments */
/* We must avoid situations where alpha_i^{+/-2} = alpha_j^2 (or =
 * alpha_0*alpha_j^2 if ell0 flag is set), with |alpha_i| = |alpha_j|
 * = 4 (or have 4th powers in <ell0> but not 2nd powers in <ell0>) and
 * j < i */
/* These cases cause problems when enumerating roots via gcds */
/* returns the index of the first bad generator, or -1 if no bad
 * generators are found */
long
classgp_pcp_check_generators(classgp_pcp_t G)
{
  pari_sp av = avma;
  long *n = G->n, *r = G->r, k = G->k, *e1, *ei, i, i0, j, s;

  s = !!G->L0;
  e1 = new_chunk(k);

  for (i = s + 1; i < k; i++) {
    if (n[i] != 2)
      continue;
    ei = evec_ri(r, i);
    for (j = s; j < i; j++)
      if (ei[j])
        break;
    if (j == i)
      continue;
    for (i0 = s; i0 < i; i0++) {
      if ((4 % n[i0]))
        continue;
      evec_clear(e1, k);
      e1[i0] = 4;
      evec_reduce(e1, n, r, k);
      for (j = s; j < i; j++)
        if (e1[j])
          break;
      if (j < i)
        continue;       // alpha_i0^4 is not trivial or in <alpha_0>
      evec_clear(e1, k);
      e1[i0] = 2;
      evec_reduce(e1, n, r, k);   // compute alpha_i0^2
      for (j = s; j < i; j++)
        if (e1[j] != ei[j])
          break;
      if (j == i)
        return i;
      evec_inverse(e1, e1, n, r, k);      // compute alpha_i0^{-2}
      for (j = s; j < i; j++)
        if (e1[j] != ei[j])
          break;
      if (j == i)
        return i;
    }
  }
  avma = av;
  return -1;
}

INLINE ulong
classno_wrapper(long D)
{
  pari_sp av = avma;
  GEN clsgp;
  ulong h;
  clsgp = quadclassunit0(stoi(D), 0, 0, DEFAULTPREC);
  h = itou(gel(clsgp, 1));
  avma = av;
  return h;
}


/**
 * SECTION: Functions for calculating class polynomials.
 */

/* NB: Sutherland defines V_MAX to be 1200 with saying why. */
#define V_MAX 1200

#define NSMALL_PRIMES 11
static const long SMALL_PRIMES[11] = {
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31
};

static long
is_smooth_enough(ulong *factors, long v)
{
  long i;
  *factors = 0;
  for (i = 0; i < NSMALL_PRIMES; ++i) {
    long p = SMALL_PRIMES[i];
    if (v % p == 0)
      *factors |= 1UL << i;
    while (v % p == 0)
      v /= p;
    if (v == 1)
      break;
  }
  return v == 1;
}


/* Hurwitz class number of |D| assuming hclassno() and associated
 * conversion to double costs much more than unegisfundamental(). */
INLINE double
hclassno_wrapper(long D, long h)
{
  /* FIXME: Can probably calculate hurwitz faster using -D, factor(u)
   * and classno(D). */
  pari_sp av = avma;
  ulong abs_D = D < 0 ? -D : D;
  double hurwitz;

  if (h && unegisfundamental(abs_D))
    hurwitz = (double) h;
  else
    hurwitz = rtodbl(gtofp(hclassno(utoi(abs_D)), DEFAULTPREC));
  avma = av;
  return hurwitz;
}


/*
 * This is Sutherland 2009, Algorithm 2.1 (p8).
 *
 * NB: This function is not gerepileupto-safe.
 */
static GEN
select_classpoly_prime_pool(
  double min_prime_bits, double delta, classgp_pcp_t G)
{
  pari_sp av;
  double prime_bits = 0.0, hurwitz, z;
  ulong i;
  /* t_min[v] will hold the lower bound of the t we need to look at
   * for a given v. */
  ulong t_min[V_MAX], t_size_lim;
  GEN res;
  long D = G->D, inv = G->inv;

  if (delta <= 0)
    pari_err_BUG("select_suitable_primes");
  hurwitz = hclassno_wrapper(D, G->h);

  res = cgetg(1, t_VEC);
  /* Initialise t_min to be all 2's.  This avoids trace 0 and trace
   * 1 curves. */
  for (i = 0; i < V_MAX; ++i)
    t_min[i] = 2;

  /* maximum possible trace = sqrt(2^BIL - D) */
  t_size_lim = 2.0 * sqrt((1UL << (BITS_IN_LONG - 2)) - (((ulong)-D) >> 2));

  av = avma;
  for (z = -D / (2.0 * hurwitz); ; z *= delta + 1.0) {
    /* v_bound_aux = -4 z H(-D). */
    double v_bound_aux = -4.0 * z * hurwitz;
    ulong v;
    dbg_printf(1)("z = %.2f\n", z);
    for (v = 1; ; ++v) {
      ulong pcount = 0, t, t_max, vfactors;
      ulong m_vsqr_D = v * v * (ulong)(-D);
      /* hurwitz_ratio_bound = 11 * log(log(v + 4))^2 */
      double hurwitz_ratio_bound = log(log(v + 4.0)), max_p, H;
      hurwitz_ratio_bound *= 11.0 * hurwitz_ratio_bound;

      if (v >= v_bound_aux * hurwitz_ratio_bound / D || v >= V_MAX)
        break;

      if ( ! is_smooth_enough(&vfactors, v))
        continue;
      H = hclassno_wrapper(m_vsqr_D, 0);

      /* t <= 2 sqrt(p) and p <= z H(-v^2 D) and
       *
       *   H(-v^2 D) < vH(-D) (11 log(log(v + 4))^2)
       *
       * This last term is v * hurwitz * hurwitz_ratio_bound. */

      max_p = z * v * hurwitz * hurwitz_ratio_bound;
      t_max = 2.0 * mindd(sqrt((1UL << (BITS_IN_LONG - 2)) - (m_vsqr_D >> 2)),
                          sqrt(max_p));
      for (t = t_min[v]; t <= t_max; ++t) {
        ulong possible_4p = t * t + m_vsqr_D;
        if (possible_4p % 4 == 0) {
          ulong possible_p = possible_4p / 4;
          if (uisprime(possible_p) && inv_good_prime(possible_p, inv)) {
            long p = possible_p;
            double rho_inv = p / H;
            GEN hit;

            hit = mkvecsmall5(p, t, v, (long)rho_inv, vfactors);
            /* FIXME: Avoid doing GC for every prime as here. */
            res = gerepileupto(av, gconcat(res, hit));
            prime_bits += log2(p);
            ++pcount;
          }
        }
      }
      t_min[v] = t_max + 1;

      if (pcount) {
        dbg_printf(2)("  Found %lu primes for v = %lu.\n", pcount, v);
        if (gc_needed(av, 2))
          res = gerepilecopy(av, res);
      }
      if (prime_bits > min_prime_bits) {
        dbg_printf(1)("Found %ld primes; total size %.2f bits.\n",
                    glength(res), prime_bits);
        return gerepilecopy(av, res);
      }
    }

    /* Have we exhausted all possible solutions that fit in machine words? */
    if (t_min[1] >= t_size_lim) {
      char *err = stack_sprintf("class polynomial of discriminant %ld", D);
      pari_err(e_ARCH, err);
    }
  }
}

INLINE int
cmp_small(long a, long b)
{
  return a>b? 1: (a<b? -1: 0);
}

static int
primecmp(void *data, GEN v1, GEN v2)
{
  (void)data;
  return cmp_small(v1[4], v2[4]);
}


static long
height_margin(long inv, long D)
{
  (void)D;
  /* NB: avs just uses a height margin of 256 for everyone and everything. */
  if (inv == INV_F)
    return 64;  /* Verified for "many" discriminants up to about -350000 */
  if (inv == INV_G2)
    return 5;

  /* FIXME: This needs to be made more accurate */
  if (inv != INV_J)
    return 256;

  return 0;
}


static GEN
select_classpoly_primes(
  ulong *vfactors, ulong *biggest_v,
  long k, double delta, classgp_pcp_t G, double height)
{
  pari_sp av = avma;
  long i, s, D = G->D, inv = G->inv;
  ulong biggest_p;
  double prime_bits, min_prime_bits, b;
  GEN prime_pool;


  if (k < 2)
    pari_err_BUG("select_suitable_primes");

  s = inv_height_factor(inv);
  b = height / s + height_margin(inv, D);
  dbg_printf(1)("adjusted height = %.2f\n", b);
  min_prime_bits = k * b;

  prime_pool = select_classpoly_prime_pool(min_prime_bits, delta, G);

  /* FIXME: Apply torsion constraints */
  /* FIXME: Rank elts of res according to cost/benefit ratio */
  prime_pool = gen_sort(prime_pool, 0, primecmp);

  prime_bits = 0.0;
  biggest_p = gel(prime_pool, 1)[1];
  *biggest_v = gel(prime_pool, 1)[3];
  *vfactors = 0;
  for (i = 1; i < lg(prime_pool); ++i) {
    ulong p = gel(prime_pool, i)[1];
    ulong v = gel(prime_pool, i)[3];
    prime_bits += log2(p);
    *vfactors |= gel(prime_pool, i)[5];
    if (p > biggest_p)
      biggest_p = p;
    if (v > *biggest_v)
      *biggest_v = v;
    if (prime_bits > b)
      break;
  }
  dbg_printf(1)("Selected %ld primes; largest is %lu ~ 2^%.2f\n",
             i, biggest_p, log2(biggest_p));
  return gerepilecopy(av, vecslice0(prime_pool, 1, i));
}

/*
 * This is Sutherland 2009 Algorithm 1.2.
 */
static long
oneroot_of_classpoly(
  ulong *j_endo, int *endo_cert, ulong j, norm_eqn_t ne, GEN jdb)
{
  pari_sp av = avma;
  long nfactors, L_bound, i;
  ulong p = ne->p, pi = ne->pi;
  GEN factw, factors, u_levels, vdepths;

  if (j == 0 || j == 1728 % p)
    pari_err_BUG("oneroot_of_classpoly");

  *endo_cert = 1;
  if (ne->u * ne->v == 1) {
    *j_endo = j;
    return 1;
  }

  /* TODO: Precalculate all this data further up */
  factw = factoru(ne->u * ne->v);
  factors = gel(factw, 1);
  nfactors = lg(factors) - 1;
  u_levels = cgetg(nfactors + 1, t_VECSMALL);
  for (i = 1; i <= nfactors; ++i)
    u_levels[i] = z_lval(ne->u, gel(factw, 1)[i]);
  vdepths = gel(factw, 2);

  /* FIXME: This should be bigger */
  L_bound = maxdd(log(-ne->D), (double)ne->v);

  /* Iterate over the primes L dividing w */
  for (i = 1; i <= nfactors; ++i) {
    pari_sp bv = avma;
    GEN phi;
    long jlvl, lvl_diff, depth = vdepths[i];
    long L = factors[i];
    if (L > L_bound) {
      *endo_cert = 0;
      break;
    }

    phi = polmodular_db_getp(jdb, L, p);

    /* TODO: See if I can reuse paths created in j_level_in_volcano()
     * later in {ascend,descend}_volcano(), perhaps by combining the
     * functions into one "adjust_level" function. */
    jlvl = j_level_in_volcano(phi, j, p, pi, L, depth);
    lvl_diff = u_levels[i] - jlvl;

    if (lvl_diff < 0) {
      /* j's level is less than v(u) so we must ascend */
      j = ascend_volcano(phi, j, p, pi, jlvl, L, depth, -lvl_diff);
    } else if (lvl_diff > 0) {
      /* Otherwise j's level is greater than v(u) so we descend */
      j = descend_volcano(phi, j, p, pi, jlvl, L, depth, lvl_diff);
    }
    avma = bv;
  }
  avma = av;
  /* At this point the probability that j has the wrong endomorphism
   * ring is about \sum_{p|u_compl} 1/p (and u_compl must be bigger
   * than L_bound, so pretty big), so just return it and rely on
   * detection code in enum_j_with_endo_ring().  Detection is that we
   * hit a previously found j-invariant earlier than expected.  OR, we
   * evaluate class polynomials of the suborders at j and if any are
   * zero then j must be chosen again.  */
  *j_endo = j;
  return j != 0 && j != 1728 % p;
}


/// NEW VOLCANO / ENUM IMPLEMENTATION

#define vecsmall_len(v) (lg(v) - 1)
// FIXME: Copypasta from polmodular.c
#define Flx_coeff(f, d) ((f)[(d) + 2])

INLINE GEN
Flx_remove_root(GEN f, ulong a, ulong p)
{
  ulong r;
  GEN g = Flx_div_by_X_x(f, a, p, &r);
  if (r) pari_err_BUG("Flx_remove_root");
  return g;
}

INLINE ulong
Flx_common_root(GEN f, GEN g, ulong p)
{
  GEN d = Flx_gcd(f, g, p);
  return Flx_deg1_root(d, p);
}

INLINE GEN
get_nbrs(GEN phi, long L, ulong J, const ulong *xJ, ulong p, ulong pi)
{
  pari_sp av = avma;
  GEN f = Flm_Fl_polmodular_evalx(phi, L, J, p, pi);
  if (xJ)
    f = Flx_remove_root(f, *xJ, p);
  return gerepileupto(av, Flx_roots(f, p));
}

/* Return a path of length n along the surface of an L-volcano of
 * height h starting from surface node j0.  Assumes (D|L) = 1 where D
 * is the discriminant of End(j0).
 *
 * Actually, if j0's endomorphism ring is a suborder, we return
 * the corresponding shorter path.
 *
 * W must hold space for n + h nodes.
 *
 * TODO: It could be worth having two versions of this function: one
 * that assumes J has the correct endomorphism ring (hence avoiding
 * several branches in the inner loop) and a second that doesn't
 * assume J has the correct endo ring and accordingly checks for
 * repetitions. */
long
surface_path(
  ulong W[],
  long n, GEN phi, long L, long h, ulong J, const ulong *nJ, ulong p, ulong pi)
{
  pari_sp av = avma, bv;
  GEN T, v;
  long j, k, w, x;
  ulong W0;

  W[0] = W0 = J;
  if (n == 1)
    return 1;

  T = cgetg(h + 2, t_VEC);
  bv = avma;

  v = get_nbrs(phi, L, J, nJ, p, pi);
  /* Insert known neighbour first */
  if (nJ)
    v = gerepileupto(bv, vecsmall_prepend(v, *nJ));
  gel(T, 1) = v;
  k = vecsmall_len(v);

  switch (k) {
  case 0:
    /* We must always have neighbours */
    pari_err_BUG("surface_path");
  case 1:
    /* If volcano is not flat, then we must have more than one
     * neighbour */
    if (h) pari_err_BUG("surface_path");
    W[1] = uel(v, 1);
    avma = av;
    /* Check for bad endo ring */
    if (W[1] == W[0])
      return 1;
    return 2;
  case 2:
    /* If L=2 the only way we can have 2 neighbours is if we have a
     * double root.  This can only happen for |D| <= 16 (by Thm 2.2 of
     * Fouquet-Morain), and if it does we must have a 2-cycle.  This
     * case happens for D=-15. */
    if (L == 2) {
      /* The double root is the neighbour on the surface, who will
       * have exactly one neighbour other than J; the other neighbour
       * of J has either 0 or 2 neighbours that are not J. */
      GEN u = get_nbrs(phi, L, uel(v, 1), &J, p, pi);
      long n = vecsmall_len(u) - !!vecsmall_isin(u, J);
      W[1] = n == 1 ? uel(v, 1) : uel(v, 2);
      avma = av;
      return 2;
    }

    /* Volcano is not flat, but we only found 2 neighbours for the
     * surface node J */
    if (h) pari_err_BUG("surface_path");

    W[1] = uel(v, 1);
    /* TODO: Can we use the other root -- uel(v,2) -- somehow? */
    for (w = 2; w < n; ++w) {
      v = get_nbrs(phi, L, W[w - 1], &W[w - 2], p, pi);
      /* A flat volcano must have exactly one non-previous
       * neighbour */
      if (vecsmall_len(v) != 1) pari_err_BUG("surface_path");
      W[w] = uel(v, 1);
      avma = av;
      /* Detect cycle in case J doesn't have the right endo ring. */
      if (W[w] == W0)
        return w;
    }
    avma = av;
    return n;
  }

  /* Can't have a flat volcano if k > 2. */
  if (!h) pari_err_BUG("surface_path");

  /* At this point, each surface node must have L + 1 distinct
   * neighbours, 2 of which are on the surface. */
  w = 1;
  for (x = 0; ; ++x) {
    /* Get next neighbour of last known surface node to attempt to
     * extend the path. */
    W[w] = umael(T, ((w - 1) % h) + 1, x + 1);

    /* Detect cycle in case the given J didn't have the right endo
     * ring. */
    if (W[w] == W0) {
      avma = av;
      return w;
    }

    /* If we have to test the last neighbour, we know it's on the
     * surface, and if we're done there's no need to extend. */
    if (x == k - 1 && w == n - 1) {
      avma = av;
      return n;
    }

    /* Walk forward until we hit the floor or finish. */
    /* NB: We don't keep the stack completely clean here; usage is
     * determined by the size of T, which will be in the order of Lh,
     * i.e. L roots for each level of the volcano of height h. */
    for (j = w; ; ) {
      long m;
      /* We must get 0 or L neighbours here. */
      v = get_nbrs(phi, L, W[j], &W[j - 1], p, pi);
      m = vecsmall_len(v);
      if ( ! m) {
        /* We hit the floor; save the neighbours of W[w-1] and throw
         * away the rest. */
        GEN nbrs = gel(T, ((w - 1) % h) + 1);
        gel(T, ((w - 1) % h) + 1) = gerepileupto(bv, nbrs);
        break;
      }
      if (m != L) pari_err_BUG("surface_path");

      gel(T, (j % h) + 1) = v;

      W[++j] = uel(v, 1);
      /* If we have our path by h nodes, we know W[w] is on the
       * surface */
      if (j == w + h) {
        ++w;
        /* Detect cycle in case the given J didn't have the right endo
         * ring. */
        if (W[w] == W0) {
          avma = av;
          return w;
        }
        x = 0;
        k = L;
      }
      if (w == n) {
        avma = av;
        return w;
      }
    }
  }
  /* NB: Never reached */
  return -1;
}

long
next_surface_nbr(
  ulong *nJ,
  GEN phi, long L, long h, ulong J, const ulong *pJ, ulong p, ulong pi)
{
  pari_sp av = avma, bv;
  GEN S;
  ulong *P;
  long i, k;

  S = get_nbrs(phi, L, J, pJ, p, pi);
  k = vecsmall_len(S);
  /* If there is a double root and pJ is set, then k will be zero. */
  if ( ! k) {
    avma = av;
    return 0;
  }
  if (k == 1 || ( ! pJ && k == 2)) {
    *nJ = uel(S, 1);
    avma = av;
    return 1;
  }
  if ( ! h) pari_err_BUG("next_surface_nbr");

  P = (ulong *) new_chunk(h + 1);
  P[0] = J;
  bv = avma;
  for (i = 0; i < k; ++i) {
    long j;
    P[1] = uel(S, i + 1);
    for (j = 1; j <= h; ++j) {
      GEN T = get_nbrs(phi, L, P[j], &P[j - 1], p, pi);
      if ( ! vecsmall_len(T))
        break;
      P[j + 1] = uel(T, 1);
    }
    if (j < h) pari_err_BUG("next_surface_nbr");
    avma = bv;
    if (j > h)
      break;
  }
  /* TODO: We could save one get_nbrs call by iterating from i up to
   * k-1 and assume that the last (kth) nbr is the one we want. For
   * now we're careful and check that this last nbr really is on the
   * surface. */
  if (i == k) pari_err_BUG("next_surf_nbr");
  *nJ = uel(S, i + 1);
  avma = av;
  return 1;
}

/* If flag is set, requires a unique common neighor.  Otherwise it
 * will allow 2 common neighbors and return both. */
INLINE long
common_nbr(
  ulong *nbr,
  ulong J1, GEN Phi1, long L1,
  ulong J2, GEN Phi2, long L2,
  ulong p, ulong pi, long flag)
{
  pari_sp av = avma;
  GEN d, f, g, r;
  long rlen;

  g = Flm_Fl_polmodular_evalx(Phi1, L1, J1, p, pi);
  f = Flm_Fl_polmodular_evalx(Phi2, L2, J2, p, pi);
  d = Flx_gcd(f, g, p);
  if (degpol(d) == 1) {
    *nbr = Flx_deg1_root(d, p);
    avma = av;
    return 1;
  }
  if (flag || degpol(d) != 2) pari_err_BUG("common_neighbour");
  r = Flx_roots(d, p);
  rlen = vecsmall_len(r);
  if ( ! rlen) pari_err_BUG("common_neighbour");
  nbr[0] = uel(r, 1);
  /* rlen is 1 or 2 depending on whether the root is unique or not. */
  nbr[1] = uel(r, rlen);
  avma = av;
  return 2;
}

/* Return gcd(Phi1(X,J1)/(X - J0), Phi2(X,J2)). Not stack clean. */
INLINE GEN
common_nbr_pred_poly(
  ulong J1, GEN Phi1, long L1,
  ulong J2, GEN Phi2, long L2,
  ulong J0, ulong p, ulong pi)
{
  GEN f, g;

  g = Flm_Fl_polmodular_evalx(Phi1, L1, J1, p, pi);
  g = Flx_remove_root(g, J0, p);
  f = Flm_Fl_polmodular_evalx(Phi2, L2, J2, p, pi);
  return Flx_gcd(f, g, p);
}

/* Find common neighbour of J1 and J2, where J0 is an L1 predecessor
 * of J1 */
INLINE void
common_nbr_pred(
  ulong *nbr,
  ulong J1, GEN Phi1, long L1,
  ulong J2, GEN Phi2, long L2,
  ulong J0, ulong p, ulong pi)
{
  pari_sp av = avma;
  GEN d;

  d = common_nbr_pred_poly(J1, Phi1, L1, J2, Phi2, L2, J0, p, pi);
  *nbr = Flx_deg1_root(d, p);
  avma = av;
}

INLINE long
common_nbr_verify(
  ulong *nbr,
  ulong J1, GEN Phi1, long L1,
  ulong J2, GEN Phi2, long L2,
  ulong J0, ulong p, ulong pi)
{
  pari_sp av = avma;
  GEN d;

  d = common_nbr_pred_poly(J1, Phi1, L1, J2, Phi2, L2, J0, p, pi);
  if ( ! degpol(d)) {
    avma = av;
    return 0;
  }
  if (degpol(d) > 1) pari_err_BUG("common_neighbour_verify");
  *nbr = Flx_deg1_root(d, p);
  avma = av;
  return 1;
}

INLINE ulong
Flm_Fl_polmodular_evalxy(
  GEN Phi, long L, ulong x, ulong y, ulong p, ulong pi)
{
  pari_sp av = avma;
  GEN f = Flm_Fl_polmodular_evalx(Phi, L, x, p, pi);
  ulong r = Flx_eval_pre(f, y, p, pi);
  avma = av;
  return r;
}

/* Find a common L1-neighbor of J1 and L2-neighbor of J2, given J0 an
 * L2-neighbor of J1 and an L1-neighbor of J2 */
INLINE void
common_nbr_corner(
  ulong *nbr,
  ulong J1, GEN Phi1, long L1, long h1,
  ulong J2, GEN Phi2, long L2, long h2,
  ulong J0, ulong p, ulong pi)
{
  ulong nbrs[2];

  if (common_nbr(nbrs, J1, Phi1, L1, J2, Phi2, L2, p, pi, 0) == 2
      && nbrs[0] != nbrs[1]) {
    ulong nJ1, nJ2;

    if ( ! next_surface_nbr(&nJ2, Phi1, L1, h1, J2, &J0, p, pi))
      pari_err_BUG("common_nbr_corner");
    if ( ! next_surface_nbr(&nJ1, Phi1, L1, h1, nbrs[0], &J1, p, pi))
      pari_err_BUG("common_nbr_corner");

    if (Flm_Fl_polmodular_evalxy(Phi2, L2, nJ1, nJ2, p, pi))
      nbrs[0] = nbrs[1];
    else {
      if ( ! next_surface_nbr(&nJ1, Phi1, L1, h1, nbrs[1], &J1, p, pi))
        pari_err_BUG("common_nbr_corner");
      if ( ! Flm_Fl_polmodular_evalxy(Phi2, L2, nJ1, nJ2, p, pi))
        pari_err_BUG("common_nbr_corner");
    }
  }
  *nbr = nbrs[0];
}

/*
 * Enumerates a surface L1-cycle using gcds with Phi_L2, where
 * alpha_L2=alpha_L1^e and |alpha_L1|=n (Here alpha_a denotes the
 * class represented by the pos def reduced primeform <a,b,c>).
 * Assumes n > e > 1 and that roots[0],...,roots[e-1] are already
 * present in W.
*/
static void
surface_gcd_cycle(
  ulong W[], ulong V[], long n,
  GEN Phi1, long L1, GEN Phi2, long L2, long e, ulong p, ulong pi)
{
  long i1, i2, j1, j2;

  i1 = j2 = 0;
  i2 = j1 = e - 1;
  /* If W != V we assume V actually points to an L2-isogenous
   * parallel L1-path.  e should be 2 in this case */
  if (W != V) {
    i1 = j1 + 1;
    i2 = n - 1;
  }
  do {
    pari_sp av = avma;
    ulong t0, t1, t2, h10, h11, h20, h21;
    long k;
    GEN f, g, h1, h2;

    f = Flm_Fl_polmodular_evalx(Phi2, L2, V[i1], p, pi);
    g = Flm_Fl_polmodular_evalx(Phi1, L1, W[j1], p, pi);
    g = Flx_remove_root(g, W[j1 - 1], p);
    h1 = Flx_gcd(f, g, p);
    if (degpol(h1) != 1) pari_err_BUG("surface_gcd_cycle");
    h11 = Flx_coeff(h1, 1);
    h10 = Flx_coeff(h1, 0);
    avma = av;

    f = Flm_Fl_polmodular_evalx(Phi2, L2, V[i2], p, pi);
    g = Flm_Fl_polmodular_evalx(Phi1, L1, W[j2], p, pi);
    k = j2 + 1;
    if (k == n)
      k = 0;
    g = Flx_remove_root(g, W[k], p);
    h2 = Flx_gcd(f, g, p);
    if (degpol(h2) != 1) pari_err_BUG("surface_gcd_cycle");
    h21 = Flx_coeff(h2, 1);
    h20 = Flx_coeff(h2, 0);
    avma = av;

    ++i1;
    --i2;
    if (i2 < 0)
      i2 = n - 1;
    ++j1;
    --j2;
    if (j2 < 0)
      j2 = n - 1;

    t0 = Fl_mul_pre(h11, h21, p, pi);
    t1 = Fl_inv(t0, p);
    t0 = Fl_mul_pre(t1, h21, p, pi);
    t2 = Fl_mul_pre(t0, h10, p, pi);
    W[j1] = Fl_neg(t2, p);
    t0 = Fl_mul_pre(t1, h11, p, pi);
    t2 = Fl_mul_pre(t0, h20, p, pi);
    W[j2] = Fl_neg(t2, p);
  } while (j2 > j1 + 1);
}

static void
surface_gcd_path(
  ulong W[], ulong V[], long n,
  GEN Phi1, long L1, GEN Phi2, long L2, long e, ulong p, ulong pi)
{
  long i, j;

  i = 0;
  j = e;
  /* If W != V then assume V actually points to a L2-isogenous
   * parallel L1-path.  e should be 2 in this case */
  if (W != V)
    i = j;
  while (j < n) {
    pari_sp av = avma;
    GEN f, g;

    f = Flm_Fl_polmodular_evalx(Phi2, L2, V[i], p, pi);
    g = Flm_Fl_polmodular_evalx(Phi1, L1, W[j - 1], p, pi);
    g = Flx_remove_root(g, W[j - 2], p);
    W[j] = Flx_deg1_root(Flx_gcd(f, g, p), p);
    i++;
    j++;
    avma = av;
  }
}

/*
 * Given a path V of length n on an L1-volcano, and W[0] L2-isogenous
 * to V[0], extends the path W to length n on an L1-volcano, with W[i]
 * L2-isogenous to V[i].
 *
 * Uses gcds unless L2 is too large to make it helpful.  Always uses
 * GCD to get W[1] to ensure consistent orientation.
 */
INLINE long
surface_parallel_path(
  ulong W[], ulong V[], long n,
  GEN Phi1, long L1, long h1, GEN Phi2, long L2, ulong p, ulong pi,
  long cycle)
{
  ulong W2, nbrs[2];

  if (common_nbr(nbrs, W[0], Phi1, L1, V[1], Phi2, L2, p, pi, 0) == 2
      && nbrs[0] != nbrs[1]) {
    if (n > 2) {
      if ( ! common_nbr_verify(&W2, nbrs[0], Phi1, L1,
              V[2], Phi2, L2, W[0], p, pi)) {
        /* nbrs[1] must be the correct choice */
        nbrs[0] = nbrs[1];
      } else if (common_nbr_verify(&W2, nbrs[1], Phi1, L1,
              V[2], Phi2, L2, W[0], p, pi)) {
        /* Both paths extend successfully */
        pari_err_BUG("surface_parallel_path");
      }
      /* Two distinct choices with n = 2; ambiguous. */
    } else pari_err_BUG("surface_parallel_path");
  }
  W[1] = nbrs[0];
  if (n > 2) {
    if (cycle)
      surface_gcd_cycle(W, V, n, Phi1, L1, Phi2, L2, 2, p, pi);
    else
      surface_gcd_path(W, V, n, Phi1, L1, Phi2, L2, 2, p, pi);
  }
  return n;
}

/* roots must have enough space to hold, lots (FIXME: something like
 * #cl(D) + max(heights)) */
GEN
enum_roots(ulong J0, norm_eqn_t ne, GEN fdb, classgp_pcp_t G)
{
  pari_sp av;
  long s = !!G->L0;
  long *n = G->n + s, *L = G->L + s, *o = G->o + s, k = G->k - s;
  long i, t, vlen, *e, *h, *off, *poff, *M, N = G->enum_cnt;
  ulong p = ne->p, pi = ne->pi, *roots;
  GEN vshape, vp, ve, roots_;
  GEN Phi;

  if ( ! k) {
    roots_ = cgetg(2, t_VECSMALL);
    uel(roots_, 1) = J0;
    return roots_;
  }

  // FIXME: Max height 32?!
  roots_ = cgetg(N + 32, t_VECSMALL);
  roots = zv_to_ulongptr(roots_);
  av = avma;

  // FIXME: Shouldn't be factoring this every time. Store in *ne?
  vshape = factoru(ne->v);
  vp = gel(vshape, 1);
  ve = gel(vshape, 2);

  vlen = vecsmall_len(vp);
  Phi = new_chunk(k);
  e = new_chunk(k);
  off = new_chunk(k);
  poff = new_chunk(k);
  // FIXME: Surely we can work these out ahead of time?
  /* h[i] is the valuation of p[i] in v */
  h = new_chunk(k);
  for (i = 0; i < k; ++i) {
    h[i] = 0;
    for (t = 1; t <= vlen; ++t) {
      if (uel(vp, t) == L[i]) {
        h[i] = uel(ve, t);
        break;
      }
    }
    e[i] = 0;
    off[i] = 0;
    gel(Phi, i) = polmodular_db_getp(fdb, L[i], p);
  }

  M = new_chunk(k);
  for (M[0] = 1, i = 1; i < k; ++i)
    M[i] = M[i - 1] * n[i - 1];

  t = surface_path(roots, n[0], gel(Phi, 0), L[0], h[0], J0, NULL, p, pi);
  if (t < n[0]) {
    /* J0 has bad endo ring */
    avma = av;
    return NULL;
  }
  if (k == 1) {
    avma = av;
    setlg(roots_, t + 1);
    return roots_;
  }

  i = 1;
  while (i < k) {
    long j;
    for (j = i + 1; j < k && ! e[j]; ++j);
    if (j < k) {
      if (e[i]) {
        common_nbr_pred(&roots[t], roots[off[i]], gel(Phi, i), L[i],
            roots[t - M[j]], gel(Phi, j), L[j], roots[poff[i]], p, pi);
      } else {
        common_nbr_corner(&roots[t], roots[off[i]], gel(Phi, i), L[i], h[i],
            roots[t - M[j]], gel(Phi, j), L[j], h[j], roots[poff[j]], p, pi);
      }
    } else if ( ! next_surface_nbr(&roots[t], gel(Phi, i), L[i], h[i],
            roots[off[i]], e[i] ? &roots[poff[i]] : NULL, p, pi)) {
      pari_err_BUG("enum_roots");
    }

    if (roots[t] == roots[0]) {
      /* J0 has bad endo ring */
      avma = av;
      return NULL;
    }

    poff[i] = off[i];
    off[i] = t;
    ++e[i];
    for (j = i - 1; j; --j) {
      e[j] = 0;
      off[j] = off[j + 1];
    }

    surface_parallel_path(&roots[t], &roots[poff[i]], n[0],
        gel(Phi, 0), L[0], h[0], gel(Phi, i), L[i], p, pi, n[0] == o[0]);
    // FIXME: Check if any of the new roots is a repeat in the case
    // where J0 has bad endo ring
    t += n[0];
    for (i = 1; i < k && e[i] == n[i] - 1; ++i);
  }
  avma = av;
  // FIXME: Sanity check
  if (t != N) pari_err_BUG("enum_roots");
  setlg(roots_, t + 1);
  return roots_;
}


/// END NEW VOLCANO / ENUM IMPLEMENTATION


#if 0
/*
 * This is Sutherland 2009 Algorithm 1.3 (p14).
 */
static long
enum_j_with_endo_ring_small_disc_r(
  ulong *res, long scale, long offset, norm_eqn_t ne,
  GEN fdb, GEN pcp, long k)
{
  long L = PCP_GEN_NORMS(pcp)[k];
  long r = PCP_REL_ORDERS(pcp)[k];
  /* TODO: Precalculate all volcano depths */
  long d = z_lval(ne->u * ne->v, L); /* volcano_depth(L, u, v); */
  long i, j_idx;
  ulong p = ne->p, pi = ne->pi;

  pari_sp av = avma;
  long plen;
  GEN phi = polmodular_db_getp(fdb, L, p);
  GEN jpath_g = cgetg(d + r + 1, t_VECSMALL);
  ulong *jpath = zv_to_ulongptr(jpath_g);
  jpath[0] = res[offset];
  plen = walk_surface_path(jpath, phi, p, pi, L, d, r - 1);
  if (plen != r - 1) {
    avma = av;
    return 0;
  }

  scale /= r;

  /* j_idx = scale * i + offset */
  for (i = 1, j_idx = scale + offset; i < r; ++i, j_idx += scale)
    res[j_idx] = jpath[i];

  avma = av;

  if (k > 1) {
    --k;
    /* j_idx = scale * i + offset */
    for (i = 0, j_idx = offset; i < r; ++i, j_idx += scale) {
      long ok = enum_j_with_endo_ring_small_disc_r(
        res, scale, j_idx, ne, fdb, pcp, k);
      if ( ! ok)
        return 0;
    }
  }
  return 1;
}
#endif

INLINE long
carray_isin(ulong *v, long n, ulong x)
{
  long i;
  for (i = 0; i < n; ++i)
    if (v[i] == x)
      break;
  return i;
}

#if 0
INLINE long
enum_j_with_endo_ring_small_disc(
  ulong res[], norm_eqn_t ne, GEN fdb, GEN pcp, long max_elts)
{
  long ngens = PCP_NGENS(pcp);
  if (ngens == 0)
    pari_err_BUG("enum_j_with_endo_ring_small_disc");
  return enum_j_with_endo_ring_small_disc_r(
    res, max_elts, 0, ne, fdb, pcp, ngens);
}


/*
 * Given an Flx linpol, assumed to be linear, return its unique root
 * in Fl.
 */
/* FIXME: Essentially the same function exists as Flx_deg1_root */
static long
unique_root(ulong *rt, GEN linpol, ulong p)
{
  ulong t;
  if (lg(linpol) > 4) {
    /* linpol is not linear.  Should only happen when |D| is smaller
     * than 4*L1*L2 where L1 and L2 are the prime norms of a generator
     * of H(D). */
    return 0;
  }
  t = Fl_neg(linpol[2], p);
  if (linpol[3] == 1) {
    *rt = t;
    return 1;
  }
  *rt = Fl_div(t, linpol[3], p);
  return 1;
}

INLINE long
gcd_corner(
  ulong *j,
  ulong left_j, ulong up_j, ulong p, ulong pi,
  GEN phi_row, GEN phi_col, ulong L_col, ulong L_row)
{
  pari_sp av = avma;
  GEN modpol_left_j = Flm_Fl_polmodular_evalx(phi_row, L_col, left_j, p, pi);
  GEN modpol_up_j = Flm_Fl_polmodular_evalx(phi_col, L_row, up_j, p, pi);
  GEN next_j_pol = Flx_gcd(modpol_left_j, modpol_up_j, p);
  long ok = unique_root(j, next_j_pol, p);
  avma = av;
  return ok;
}

/* FIXME: This comment is old; it should be updated. */
/*
 * Assumes M is an nrows x ncols matrix (given as an array of length
 * nrows * ncols) whose first row is an L-thread of j-invariants and
 * the first column is an LL-thread of j-invariants.  This function
 * fills the (nrows-1) x (ncols-1) submatrix following Sutherland,
 * 2012, Section 2.3.  That is, the (i,j) entry is the unique root of
 * the gcd of
 *
 *   Phi_L(X, M[i, j - 1])  and  Phi_LL(X, M[i - 1, j]).
 */
static long
fill_parallel_path(ulong box[], ulong p, ulong pi,
                   GEN phi_row, GEN phi_col,
                   ulong L_col, ulong L_row,
                   ulong direction_scale, ulong thread_scale,
                   ulong idx, ulong end_idx)
{
  ulong i;
  for (i = idx + thread_scale; i < end_idx; i += thread_scale) {
    ulong left_j = box[i - direction_scale];
    ulong up_j   = box[i - thread_scale];
    if ( ! gcd_corner(box + i, left_j, up_j, p, pi,
            phi_row, phi_col, L_col, L_row)) {
      //pari_err_BUG("fill_parallel_path");
      /* This can happen if endo_cert is 0, since repetitions can
       * happen */
      return 0;
    }
#if 0
    GEN modpol_left_j = Flm_Fl_polmodular_evalx(phi_row, L_col, left_j, p, pi);
    GEN modpol_up_j = Flm_Fl_polmodular_evalx(phi_col, L_row, up_j, p, pi);
    GEN next_j_pol = Flx_gcd(modpol_left_j, modpol_up_j, p);
    ok = unique_root(box + i, next_j_pol, p);
    avma = ltop;
    if ( ! ok)
      return 0;
#endif
  }
  return 1;
}


static long
fill_box(
  ulong box[], norm_eqn_t ne, GEN fdb, GEN pcp, ulong max_elts)
{
  pari_sp av = avma;
  ulong ngens = PCP_NGENS(pcp);
  long *gen_norms = zv_to_longptr(PCP_GEN_NORMS(pcp));
  long *rel_ords = zv_to_longptr(PCP_REL_ORDERS(pcp));
  ulong *m = (ulong *) new_chunk(ngens);
  ulong i, p = ne->p, pi = ne->pi;
  long w = ne->u * ne->v, k, plen;
  /* FIXME: Use evec_n_to_m?  No: cf code in AVS enum roots */
  m[0] = 1;
  for (i = 1; i < ngens; ++i)
    m[i] = m[i - 1] * rel_ords[i - 1];

  for (k = ngens - 1; k >= 0; --k) {
    ulong L = gen_norms[k];
    ulong r = rel_ords[k];
    /* FIXME: We should already know d from an earlier calculation. */
    ulong d = u_lval(w, L); /* volcano_depth(L, u, v); */
    ulong g;
    GEN phi_L = polmodular_db_getp(fdb, L, p);
    pari_sp av2 = avma;

    ulong *jpath = (ulong *) new_chunk(d + r);
    //plen = surface_path(jpath, r, phi_L, L, d, box[0], 0, p, pi);
    jpath[0] = box[0];
    plen = walk_surface_path(jpath, phi_L, p, pi, L, d, r - 1);
    if (plen != (long)r - 1) {
      avma = av;
      return 0;
    }

    /* Copy L-thread into box. */
    for (i = 1; i < r; ++i)
      box[i * m[k]] = jpath[i];

    /* Check that jpath is oriented correctly wrt the previous L-thread */
    /* FIXME: This is a bit wasteful, since we throw away the result
     * and which is exactly what's calculated in fill_parallel_path
     * on the first iteration of the for-loop there.  What I should
     * really do is pass the orienting j (from the previous
     * L-thread) into walk_surface_path so that it selects the right
     * neighbour and doesn't ever need to be reversed. */
    if (k != ngens - 1) {
      ulong tmp;
      ulong LL = gen_norms[k + 1];
      /* FIXME: Wasteful reduction mod p! */
      GEN phi_LL = polmodular_db_getp(fdb, LL, p);
      if (! gcd_corner(&tmp, jpath[1], box[m[k + 1]], p, pi,
              phi_LL, phi_L, LL, L)) {
        /* Copy jpath into box *again*, this time backwards */
        for (i = 1; i < r; ++i)
          box[i * m[k]] = jpath[r - i];
      }
    }
    avma = av2;

    /* Extend each existing element of the box (except box[0], hence
     * start with i = 1 instead of i = 0) in parallel with the new
     * thread. */
    for (g = ngens - 1; g > (ulong)k; --g) {
      ulong LL = gen_norms[g];
      /* FIXME: Wasteful reduction mod p! */
      GEN phi_LL = polmodular_db_getp(fdb, LL, p);
      for (i = m[g]; i < max_elts; i += m[g]) {
        if ((g == ngens - 1) || (i % m[g + 1] != 0)) {
          if ( ! fill_parallel_path(box, p, pi, phi_LL, phi_L,
                                    LL, L, m[g], m[k], i, m[k] * r + i)) {
            avma = av;
            return 0;
          }
        }
      }
      avma = av2;
    }
  }
  avma = av;
  return 1;
}


GEN
enum_j_with_endo_ring(
  ulong j0, int endo_cert, norm_eqn_t ne, GEN fdb, GEN pcp, long max_elts)
{
  /* res is a matrix (or rather, a *volume*) for which the (j0, j1,
   * .., jk)th entry is located at j0 * R1k + j1 * R2k + ... + jk
   * where, if (r0, r1, .., rk) are the relative orders of the
   * polycyclic presentation, Rik denotes the product of ri, .., rk. */
  pari_sp av = avma;
  long ngens = PCP_NGENS(pcp), ok = 0, h, L1, L2;
  GEN res_ = cgetg(max_elts + 1, t_VECSMALL);
  ulong *res = zv_to_ulongptr(res_);
  res[0] = j0;

  if (ngens == 0)
    return res_;

  /* The norms of the last one or two generators. */
  GEN gen_norms = PCP_GEN_NORMS(pcp);
  L1 = gen_norms[ngens];
  L2 = ngens > 1 ? gen_norms[ngens - 1] : 1;

  /* If 4 L1^2 L2^2 > |D|, we can't use the GCD enumeration method. */
  if (4 * L1 * L1 * L2 * L2 > -ne->D)
    ok = enum_j_with_endo_ring_small_disc(res, ne, fdb, pcp, max_elts);
  else
    ok = fill_box(res, ne, fdb, pcp, max_elts);

  /* FIXME: Is this right?  That we can only get not ok if we
   * weren't sure of the endo ring? */
  if ( ! ok && endo_cert)
    pari_err_BUG("enum_j_with_endo_ring");

  h = pcp_order(pcp);
  /* If we didn't determine the endomorphism ring of j0 definitively
   * (endo_cert == 0), then verify that it was okay by checking that
   * there are no cycles in res. */
  if ( ! ok || ( ! endo_cert && carray_isin(&res[1], h - 1, res[0]) < h - 1)) {
    avma = av;
    return NULL;
  }
  return res_;
}
#endif

INLINE ulong
select_twisting_param(ulong p)
{
  ulong T;
  do
    T = random_Fl(p);
  while (krouu(T, p) != -1);
  return T;
}


INLINE void
setup_norm_eqn(norm_eqn_t ne, long D, long u, GEN norm_eqn)
{
  ne->D = D;
  ne->u = u;
  ne->t = norm_eqn[2];
  ne->v = norm_eqn[3];
  ne->p = (ulong) norm_eqn[1];
  ne->pi = get_Fl_red(ne->p);
  ne->T = select_twisting_param(ne->p);
}

INLINE ulong
Flv_powsum_pre(GEN v, ulong n, ulong p, ulong pi)
{
  long i;
  ulong psum = 0;
  for (i = 1; i < lg(v); ++i)
    psum += Fl_powu_pre(v[i], n, p, pi);
  return psum;
}

INLINE int
inv_has_sign_ambiguity(long inv)
{
  switch (inv) {
  case INV_F:
  case INV_F3:
  case INV_W2W3E2:
  case INV_W2W7E2:
  case INV_W2W3:
  case INV_W2W5:
  case INV_W2W7:
  case INV_W3W3:
  case INV_W2W13:
  case INV_W3W7:
    return 1;
  }
  return 0;
}

INLINE int
inv_units(int inv)
{
  return inv_double_eta(inv) || inv_weber(inv);
}

INLINE void
adjust_signs(GEN js, ulong p, ulong pi, long inv, GEN T, long e)
{
  if (inv_has_sign_ambiguity(inv)) {
    long negate = 0;
    long h = lg(js) - 1;
    if ((h & 1) && inv_units(inv)) {
      ulong prod = Flv_prod_pre(js, p, pi);
      if (prod != p - 1) {
        if (prod != 1)
          pari_err_BUG("adjust_signs: constant term is not +/-1");
        negate = 1;
      }
    } else {
      ulong tp, t;
      tp = umodiu(T, p);
      t = Fl_div(Flv_powsum_pre(js, e, p, pi), e % p, p);
      if (t != tp) {
        if (Fl_neg(t, p) != tp)
          pari_err_BUG("adjust_signs: incorrect trace");
        negate = 1;
      }
    }
    if (negate)
      Flv_neg_inplace(js, p);
  }
}

/* FIXME: Put this in paripriv.h or wherever */
long modfn_unambiguous_root(
  ulong *r, long inv, ulong j0, norm_eqn_t ne, GEN jdb);

static ulong
find_jinv(
  long *trace_tries, long *endo_tries, int *cert,
  norm_eqn_t ne, long inv, long rho_inv, GEN jdb)
{
  long found, ok = 1;
  ulong j, r;
  do {
    do {
      long tries;
      ulong j_t = 0;
      /* TODO: Set batch size according to expected number of tries and
       * experimental cost/benefit analysis. */
      tries = find_j_inv_with_given_trace(&j_t, ne, rho_inv, 0);
      if (j_t == 0)
        pari_err_BUG("polclass0: Couldn't find j-invariant with given trace.");
      dbg_printf(2)("  j-invariant %ld has trace +/-%ld (%ld tries, 1/rho = %ld)\n",
          j_t, ne->t, tries, rho_inv);
      *trace_tries += tries;

      found = oneroot_of_classpoly(&j, cert, j_t, ne, jdb);
      ++*endo_tries;
    } while ( ! found);

    if (inv_double_eta(inv))
      ok = modfn_unambiguous_root(&r, inv, j, ne, jdb);
    else
      r = modfn_root(j, ne, inv);
  } while ( ! ok);
  return r;
}


static GEN
polclass_roots_modp(
  long *n_trace_curves,
  norm_eqn_t ne, long rho_inv, classgp_pcp_t G, GEN db)
{
  pari_sp av = avma;
  ulong j = 0;
  long inv = G->inv, h = G->h, endo_tries = 0;
  int endo_cert;
  GEN res, jdb, fdb;

  jdb = polmodular_db_for_inv(db, INV_J);
  fdb = polmodular_db_for_inv(db, inv);

  dbg_printf(2)("p = %ld, t = %ld, v = %ld\n", ne->p, ne->t, ne->v);

  do {
    j = find_jinv(n_trace_curves, &endo_tries, &endo_cert, ne, inv, rho_inv, jdb);

    res = enum_roots(j, ne, fdb, G);
    if ( ! res && endo_cert) pari_err_BUG("polclass_roots_modp");
    if (res && ! endo_cert
        && carray_isin((ulong *)&res[2], h - 1, res[1]) < h - 1) {
      avma = av;
      res = NULL;
    }
  } while ( ! res);

  dbg_printf(2)("  j-invariant %ld has correct endomorphism ring "
             "(%ld tries)\n", j, endo_tries);
  dbg_printf(4)("  all such j-invariants: %Ps\n", res);
  return gerepileupto(av, res);
}

INLINE int
inv_inverted_involution(long inv)
{
  return inv_double_eta(inv);
}

INLINE int
inv_negated_involution(long inv)
{
  /* determined by trial and error */
  return inv == INV_F || inv == INV_W3W5 || inv == INV_W3W7
    || inv == INV_W3W3 || inv == INV_W5W7;
}

/* Return true iff Phi_L(j0, j1) = 0. */
INLINE long
verify_edge(ulong j0, ulong j1, ulong p, ulong pi, long L, GEN fdb)
{
  pari_sp av = avma;
  GEN phi = polmodular_db_getp(fdb, L, p);
  GEN f = Flm_Fl_polmodular_evalx(phi, L, j1, p, pi);
  ulong r = Flx_eval_pre(f, j0, p, pi);
  avma = av;
  return !r;
}

INLINE long
verify_2path(
  ulong j1, ulong j2, ulong p, ulong pi, long L1, long L2, GEN fdb)
{
  pari_sp av = avma;
  GEN phi1 = polmodular_db_getp(fdb, L1, p);
  GEN phi2 = polmodular_db_getp(fdb, L2, p);
  GEN f = Flm_Fl_polmodular_evalx(phi1, L1, j1, p, pi);
  GEN g = Flm_Fl_polmodular_evalx(phi2, L2, j2, p, pi);
  GEN d = Flx_gcd(f, g, p);
  long n = degpol(d);
  if (n < 2) {
    avma = av;
    return n;
  }
  n = Flx_nbroots(d, p);
  avma = av;
  return n;
}

static long
oriented_n_action(
  long ni, classgp_pcp_t G, GEN v, ulong p, ulong pi, GEN fdb)
{
  pari_sp av = avma;
  long i, j, k = G->k, *n = G->n, *m = G->m, *o = G->o, *r = G->r;
  long nr = k * (k - 1) / 2;
  long *ps = G->orient_p, *qs = G->orient_q, *reps = G->orient_reps;
  long *signs = new_chunk(k);
  long *e = new_chunk(k);
  long *rels = new_chunk(nr);

  evec_copy(rels, r, nr);

  for (i = 0; i < k; ++i) {
    /* If generator doesn't require orientation, just copy its power
     * relations and continue. */
    if (ps[i] <= 0) {
      signs[i] = 1;
      /* power rels already copied to *rels in initialisation */
      continue;
    }
    /* Get rep of orientation element and express it in terms of the
     * (partially) oriented presentation */
    for (j = 0; j < i; ++j) {
      long t = reps[i * k + j];
      e[j] = (signs[j] < 0 ? o[j] - t : t);
    }
    e[j] = reps[i * k + j];
    for (++j; j < k; ++j)
      e[j] = 0;
    evec_reduce(e, n, rels, k);
    j = evec_to_index(e, m, k);

    /* FIXME: These calls to verify_edge recalculate powers of v[0]
     * and v[j] over and over again, they also reduce
     * Phi_{ps[i]} modulo p over and over again.  Need to cache
     * these things! */
    if (qs[i] > 1) {
      signs[i] =
        (verify_2path(uel(v, 1), uel(v, j + 1), p, pi, ps[i], qs[i], fdb)
            ? 1 : -1);
    } else {
      /* Verify ps[i]-edge to orient ith generator */
      signs[i] =
        (verify_edge(uel(v, 1), uel(v, j + 1), p, pi, ps[i], fdb)
            ? 1 : -1);
    }
    /* Update power relation */
    for (j = 0; j < i; ++j) {
      long t = evec_ri(r, i)[j];
      e[j] = (signs[i] * signs[j] < 0 ? o[j] - t : t);
    }
    while (j < k)
      e[j++] = 0;
    evec_reduce(e, n, rels, k);
    for (j = 0; j < i; ++j)
      evec_ri(rels, i)[j] = e[j];
    /* TODO: This is a sanity check and can be removed if everything
     * is working */
    for (j = 0; j <= i; ++j) {
      long t = reps[i * k + j];
      e[j] = (signs[j] < 0 ? o[j] - t : t);
    }
    while (j < k)
      e[j++] = 0;
    evec_reduce(e, n, rels, k);
    j = evec_to_index(e, m, k);
    if (qs[i] > 1) {
      if ( ! verify_2path(uel(v, 1), uel(v, j + 1), p, pi, ps[i], qs[i], fdb))
        pari_err_BUG("oriented_n_action");
    } else {
      if ( ! verify_edge(uel(v, 1), uel(v, j + 1), p, pi, ps[i], fdb))
        pari_err_BUG("oriented_n_action");
    }
  }

  /* Orient representation of [N] relative to the torsor <signs, rels> */
  index_to_evec(e, ni, m, k);
  for (i = 0; i < k; ++i)
    e[i] = (signs[i] < 0 ? o[i] - e[i] : e[i]);
  evec_reduce(e, n, rels, k);
  /* FIXME: Check that I don't need to do more from torsor_action */
  avma = av;
  return evec_to_index(e, m, k);
}

INLINE void
adjust_orientation(long inv, GEN v, long e, ulong p, ulong pi)
{
  ulong j0 = uel(v, 1), je = uel(v, e);

  if ( ! inv_j_from_2double_eta(inv, NULL, j0, je, p, pi)) {
    if (inv_inverted_involution(inv)) {
//      pari_printf("Inverting!\n");
      Flv_inv_pre_inplace(v, p, pi);
    }
    /* FIXME: Enable? */
    if (inv_negated_involution(inv))
      Flv_neg_inplace(v, p);
  }
//  pari_printf("roots mod %lu: %Ps\n", p, v);
}


static void
polclass_psum(
  GEN *psum, long *d, GEN roots, GEN primes, GEN pilist, ulong h, long inv)
{
  /* Number of consecutive CRT stabilisations before we assume we have
   * the correct answer. */
  enum { MIN_STAB_CNT = 3 };

  if (inv_has_sign_ambiguity(inv)) {
    pari_sp av = avma;
    GEN psum_sqr, P;
    long i, e, stabcnt, nprimes = lg(primes) - 1;

    if ((h & 1) && inv_units(inv)) {
      *psum = gen_1;
      *d = 0;
      return;
    }

    e = -1;
    do {
      e += 2;
      psum_sqr = Z_init_CRT(0, 1);
      P = gen_1;
      for (i = 1, stabcnt = 0; stabcnt < MIN_STAB_CNT && i <= nprimes; ++i) {
        GEN roots_modp;
        ulong ps, p, pi;
        long stab;

        roots_modp = gel(roots, i);
        p = uel(primes, i);
        pi = uel(pilist, i);
        ps = Fl_div(Flv_powsum_pre(roots_modp, e, p, pi), e % p, p);
        ps = Fl_sqr_pre(ps, p, pi);
        stab = Z_incremental_CRT(&psum_sqr, ps, &P, p);

        if (stab)
          ++stabcnt;
        else
          stabcnt = 0;
        if (gc_needed(av, 2))
          gerepileall(av, 2, &psum_sqr, &P);
      }
      if (stabcnt < MIN_STAB_CNT && nprimes >= MIN_STAB_CNT)
        pari_err_BUG("polclass: square of power sum did not stabilise");
    } while (gequal0(psum_sqr));
    if ( ! Z_issquareall(psum_sqr, psum))
      pari_err_BUG("polclass: square of power sum is not square");

    dbg_printf(1)("Classpoly power sum (e = %ld) is %Ps; found with %.2f%% of the primes\n",
               e, *psum, 100 * (i - 1) / (double) nprimes);
    *psum = gerepileupto(av, *psum);
    *d = e;
  } else {
    *psum = NULL;
    *d = -1;
  }
}

GEN
polclass0(long D, long inv, long xvar, GEN *db)
{
  pari_sp av = avma;
  GEN primes;
  long n_curves_tested = 0;
  long nprimes, s, i, e, ni, orient;
  GEN psum, P, H, plist, pilist;
  ulong u, h, L, maxL, vfactors, biggest_v;
  long p1, p2, filter = 1;
  classgp_pcp_t G;
  double height;
  static const long k = 2;
  static const double delta = 0.5;

  /* TODO: H_{-4}(x) = x - 12 for INV_G2 and H_{-4}(x) = x - 1 for INV_F */
  /* TODO: put this in find_jinv */
  /* FIXME: These answers are not correct for some invariants */
  if (D == -3) /* x */
    return pol_x(xvar);
  if (D == -4) /* x - 1728 */
    return gerepileupto(av, deg1pol(gen_1, stoi(-1728), xvar));

  (void) corediscs(D, &u);
  h = classno_wrapper(D);

  dbg_printf(1)("D = %ld, conductor = %ld, inv = %ld\n", D, u, inv);

  ni = inv_degree(&p1, &p2, inv);
  orient = inv_double_eta(inv) && kross(D, p1) && kross(D, p2);
  while (1) {
    pari_sp av = avma;
    long i;
    /* FIXME: classgp_pcp should produce index_to_evec(... ni...), not ni */
    classgp_pcp(G, &height, &ni, h, D, u, inv, filter, orient);
    if ((i = classgp_pcp_check_generators(G)) < 0)
      break;
    /* FIXME: Check for overflow */
    filter *= G->L[i];
    avma = av;
  }
  primes = select_classpoly_primes(&vfactors, &biggest_v, k, delta, G, height);

  /* Prepopulate *db with all the modpolys we might need */
  /* TODO: Clean this up; in particular, note that u is factored later on. */
  /* This comes from L_bound in oneroot_of_classpoly() above */
  maxL = maxdd(log(-D), (double)biggest_v);
  if (u > 1) {
    for (L = 2; L <= maxL; L = unextprime(L + 1))
      if ( ! (u % L))
        polmodular_db_add_level(db, L, INV_J);
  }
  for (i = 0; vfactors; ++i) {
    if (vfactors & 1UL)
      polmodular_db_add_level(db, SMALL_PRIMES[i], INV_J);
    vfactors >>= 1;
  }
  if (p1 > 1)
    polmodular_db_add_level(db, p1, INV_J);
  if (p2 > 1)
    polmodular_db_add_level(db, p2, INV_J);
  s = !!G->L0;
  polmodular_db_add_levels(db, G->L + s, G->k - s, inv);
  if (orient) {
    polmodular_db_add_levels(db, G->orient_p, G->k, inv);
    for (i = 0; i < G->k; ++i)
      if (G->orient_q[i] > 1)
        polmodular_db_add_level(db, G->orient_q[i], inv);
  }

  nprimes = lg(primes) - 1;
  H = cgetg(nprimes + 1, t_VEC);
  plist = cgetg(nprimes + 1, t_VECSMALL);
  pilist = cgetg(nprimes + 1, t_VECSMALL);
  for (i = 1; i <= nprimes; ++i) {
    long rho_inv = gel(primes, i)[4];
    norm_eqn_t ne;
    setup_norm_eqn(ne, D, u, gel(primes, i));

    gel(H, i) =
      polclass_roots_modp(&n_curves_tested, ne, rho_inv, G, *db);
    uel(plist, i) = ne->p;
    uel(pilist, i) = ne->pi;
    if (DEBUGLEVEL && (i & 3L)==0)
      err_printf("%ld%% ", i*100/nprimes);
  }
  if (DEBUGLEVEL) err_printf("\n");

  if (orient) {
    GEN fdb = polmodular_db_for_inv(*db, inv);
    for (i = 1; i <= nprimes; ++i) {
      GEN v = gel(H, i);
      ulong p = uel(plist, i), pi = uel(pilist, i);
      long oni = oriented_n_action(ni, G, v, p, pi, fdb);
      adjust_orientation(inv, v, oni + 1, p, pi);
    }
  }

  // FIXME: if (inv_has_sign_ambiguity(inv)) {
  polclass_psum(&psum, &e, H, plist, pilist, h, inv);
  for (i = 1; i <= nprimes; ++i) {
    GEN v = gel(H, i);
    ulong p = uel(plist, i), pi = uel(pilist, i);

    adjust_signs(v, p, pi, inv, psum, e);
  }

  for (i = 1; i <= nprimes; ++i) {
    GEN v = gel(H, i);
    GEN pol;
    ulong p = uel(plist, i);

    pol = Flv_roots_to_pol(v, p, xvar);
    gel(H, i) = Flx_to_Flv(pol, lg(pol) - 2);
  }

  dbg_printf(1)("Total number of curves tested: %ld\n", n_curves_tested);
  H = ncV_chinese_center(H, plist, &P);
  dbg_printf(1)("Result height: %.2f\n",
             dbllog2r(itor(gsupnorm(H, DEFAULTPREC), DEFAULTPREC)));
  return gerepilecopy(av, RgV_to_RgX(H, xvar));
}


GEN
polclass(GEN DD, long inv, long xvar)
{
  GEN db, H;
  long dummy, D;

  if (xvar < 0)
    xvar = 0;
  check_quaddisc_imag(DD, &dummy, "polclass");

  if (inv < 0)
    inv = INV_J;

  D = itos(DD);
  if ( ! inv_good_discriminant(D, inv) || (D >= -4 && inv != INV_J))
    pari_err_DOMAIN("polclass", "D", "incompatible with given invariant", stoi(inv), DD);

  db = polmodular_db_init(inv);
  H = polclass0(D, inv, xvar, &db);
  gunclone_deep(db);
  return H;
}
