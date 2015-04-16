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

#define dbg_printf0(lvl, fmt) \
  do { if ((lvl) <= DEBUGLEVEL) err_printf(fmt "\n"); } while (0)
#define dbg_printf1(lvl, fmt, a1) \
  do { if ((lvl) <= DEBUGLEVEL) err_printf(fmt "\n", (a1)); } while (0)
#define dbg_printf2(lvl, fmt, a1, a2) \
  do { if ((lvl) <= DEBUGLEVEL) err_printf(fmt "\n", (a1), (a2)); } while (0)
#define dbg_printf3(lvl, fmt, a1, a2, a3) \
  do { if ((lvl) <= DEBUGLEVEL) err_printf(fmt "\n", (a1), (a2), (a3)); } while (0)
#define dbg_printf4(lvl, fmt, a1, a2, a3, a4) \
  do { if ((lvl) <= DEBUGLEVEL) err_printf(fmt  "\n", (a1), (a2), (a3), (a4)); } while (0)
#define dbg_printf dbg_printf1
#define dbg_puts(lvl, str) dbg_printf0(lvl, str)

/**
 * START Code from AVSs "class_inv.h"
 */
#define INV_J 0
#define INV_F 1
#define INV_F2 2
#define INV_F3 3
#define INV_F4 4
#define INV_G2 5

/* actually just returns the square-free part of the level, which is all we care about */
long
inv_level(int inv)
{
  switch (inv) {
  case INV_J:
    return 1;
  case INV_G2:
    return 3;
  case INV_F:
    return 6;
  default:
    pari_err_BUG("inv_level");
  }
  return 0;
}

/* Where applicable, returns N=p1*p2 (possibly p2=1) s.t. two j's
 * related to the same f are N-isogenous, and 0 otherwise.  This is
 * often (but not necessarily) equal to the level. */
long
inv_degree(long *p1, long *p2, int inv)
{
  (void) inv;
  *p1 = 1;
  *p2 = 1;
  return 0;
}


double
inv_height_factor(int inv)
{
  switch (inv) {
  case INV_J:
    return 1.0;
  case INV_G2:
    return 3.0;
  case INV_F:
    return 72.0;
  default:
    pari_err_BUG("inv_height_factor");
  }
  return 0.0;
}


INLINE int
inv_sparse_factor(int inv)
{
  switch (inv) {
  case INV_J:
    return 1;
  case INV_G2:
    return 3;
  case INV_F:
    return 24;
  default:
    pari_err_BUG("inv_sparse_factor");
  }
  return 0;
}

#define IQ_FILTER_1MOD3 1
#define IQ_FILTER_2MOD3 2
#define IQ_FILTER_1MOD4 4
#define IQ_FILTER_3MOD4 8

INLINE int
inv_pfilter(int inv)
{
  switch (inv) {
  case INV_J:
    return 0;
  case INV_G2:
    return IQ_FILTER_1MOD3; /* ensure unique cube roots */
  case INV_F:
    /* also ensure at most two 4th/8th roots */
    return IQ_FILTER_1MOD3 | IQ_FILTER_1MOD4;
  default:
    pari_err_BUG("inv_pfilter");
  }
  return -1;
}

int
inv_good_discriminant(long D, int inv)
{
  switch (inv) {
  case INV_J:
    return 1;
  case INV_G2:
    return !!(D % 3);
  case INV_F:
    return (D % 3) && ((-D & 7) == 7);
  default:
    pari_err_BUG("inv_good_discriminant");
  }
  return 0;
}

/* Certain invariants require that D not have 2 in it's conductor, but
 * this doesn't apply to every invariant with even level so we handle
 * it separately */
INLINE int
inv_odd_conductor(int inv)
{
  switch (inv) {
  case INV_F:
    return 1;
  }
  return 0;
}

int
inv_good_prime(long p, int inv)
{
  switch (inv) {
  case INV_J:
    return 1;
  case INV_G2:
    return (p % 3) == 2;
  case INV_F:
    if ((p % 3) == 2)
      return (p & 3) != 1;
    break;
  default:
    pari_err_BUG("inv_good_prime");
  }
  return 0;
}
/* END Code from "class_inv.h" */


/**
 * SECTION: class group bb_group.
 */

INLINE GEN
mkqfis(long a, long b, long c)
{
  retmkqfi(stoi(a), stoi(b), stoi(c));
}

GEN
clgp_mul(void *E, GEN x, GEN y)
{
  (void) E;
  return qficomp(x, y);
}

GEN
clgp_pow(void *E, GEN x, GEN n)
{
  (void) E;
  return powgi(x, n);
}

int
clgp_equal(GEN x, GEN y)
{
  pari_sp av = avma;
  int res = gequal(redimag(x), redimag(y));
  avma = av;
  return res;
}

int
clgp_equal1(GEN x)
{
  pari_sp av = avma;
  int res = gequal1(gel(redimag(x), 1));
  avma = av;
  return res;
}

GEN
clgp_rand(void *E)
{
  pari_sp av = avma;
  long D = *(long *) E;
  ulong a, b, c;
  do
    a = pari_rand();
  while ( ! a);
  b = pari_rand();
  c = (b * b - D) / (4 * a);
  return gerepileupto(av, redimag(mkqfis(a, b, c)));
}

struct bb_group grp = {
  clgp_mul, clgp_pow, clgp_rand, hash_GEN, clgp_equal, clgp_equal1, 0
};


/**
 * SECTION: Fixed-length dot-product-like functions on Fl's with
 * precomuted inverse.
 */

/* Computes x0y1 + y0x1 (mod p); assumes p < 2^63. */
INLINE ulong
Fl_addmul2(
  ulong x0, ulong x1, ulong y0, ulong y1,
  ulong p, ulong pi)
{
  ulong l0, l1, h0, h1;
  LOCAL_OVERFLOW;
  LOCAL_HIREMAINDER;
  l0 = mulll(x0, y1); h0 = hiremainder;
  l1 = mulll(x1, y0); h1 = hiremainder;
  l0 = addll(l0, l1); h0 = addllx(h0, h1);
  return remll_pre(h0, l0, p, pi);
}


/* Computes x0y2 + x1y1 + x2y0 (mod p); assumes p < 2^62. */
INLINE ulong
Fl_addmul3(
  ulong x0, ulong x1, ulong x2, ulong y0, ulong y1, ulong y2,
  ulong p, ulong pi)
{
  ulong l0, l1, h0, h1;
  LOCAL_OVERFLOW;
  LOCAL_HIREMAINDER;
  l0 = mulll(x0, y2); h0 = hiremainder;
  l1 = mulll(x1, y1); h1 = hiremainder;
  l1 = addll(l0, l1); h1 = addllx(h0, h1);
  l0 = mulll(x2, y0); h0 = hiremainder;
  l1 = addll(l0, l1); h1 = addllx(h0, h1);
  return remll_pre(h1, l1, p, pi);
}


/* Computes x0y3 + x1y2 + x2y1 + x3y0 (mod p); assumes p < 2^62. */
INLINE ulong
Fl_addmul4(
  ulong x0, ulong x1, ulong x2, ulong x3,
  ulong y0, ulong y1, ulong y2, ulong y3,
  ulong p, ulong pi)
{
  ulong l0, l1, h0, h1;
  LOCAL_OVERFLOW;
  LOCAL_HIREMAINDER;
  l0 = mulll(x0, y3); h0 = hiremainder;
  l1 = mulll(x1, y2); h1 = hiremainder;
  l1 = addll(l0, l1); h1 = addllx(h0, h1);
  l0 = mulll(x2, y1); h0 = hiremainder;
  l1 = addll(l0, l1); h1 = addllx(h0, h1);
  l0 = mulll(x3, y0); h0 = hiremainder;
  l1 = addll(l0, l1); h1 = addllx(h0, h1);
  return remll_pre(h1, l1, p, pi);
}

/* Computes x0y4 + x1y3 + x2y2 + x3y1 + x4y0 (mod p); assumes p < 2^62. */
INLINE ulong
Fl_addmul5(
  ulong x0, ulong x1, ulong x2, ulong x3, ulong x4,
  ulong y0, ulong y1, ulong y2, ulong y3, ulong y4,
  ulong p, ulong pi)
{
  ulong l0, l1, h0, h1;
  LOCAL_OVERFLOW;
  LOCAL_HIREMAINDER;
  l0 = mulll(x0, y4); h0 = hiremainder;
  l1 = mulll(x1, y3); h1 = hiremainder;
  l1 = addll(l0, l1); h1 = addllx(h0, h1);
  l0 = mulll(x2, y2); h0 = hiremainder;
  l1 = addll(l0, l1); h1 = addllx(h0, h1);
  l0 = mulll(x3, y1); h0 = hiremainder;
  l1 = addll(l0, l1); h1 = addllx(h0, h1);
  l0 = mulll(x4, y0); h0 = hiremainder;
  l1 = addll(l0, l1); h1 = addllx(h0, h1);
  return remll_pre(h1, l1, p, pi);
}


INLINE GEN
zero_block(long len)
{
  GEN blk;
  long i;

  blk = cgetg_block(len + 1, t_VEC);
  for (i = 1; i <= len; ++i)
    gel(blk, i) = 0;
  return blk;
}

/*
 * A polmodular database for a given class invariant consists of a
 * t_VEC whose L-th entry is 0 or a GEN pointing to Phi_L.  This
 * function produces a pair of databases corresponding to the
 * j-invariant and inv.
 */
GEN
polmodular_db_init(long inv)
{
  GEN res, jdb, fdb;
  enum { DEFAULT_MODPOL_DB_LEN = 32 };

  res = cgetg_block(2 + 1, t_VEC);
  jdb = zero_block(DEFAULT_MODPOL_DB_LEN);
  gel(res, 1) = jdb;
  if (inv != INV_J) {
    fdb = zero_block(DEFAULT_MODPOL_DB_LEN);
    fdb[1] = inv; /* Hackety hack hack */
    gel(res, 2) = fdb;
  } else {
    gel(res, 2) = jdb;
  }
  return res;
}


INLINE void
unclone_db(GEN db)
{
  long i, len = lg(db);
  for (i = 2; i < len; ++i) {
    if (gel(db, i))
      gunclone(gel(db, i));
  }
  killblock(db);
}


void
polmodular_db_clear(GEN db)
{
  if (gel(db, 2) != gel(db, 1))
    unclone_db(gel(db, 2));
  unclone_db(gel(db, 1));
  killblock(db);
}


void
polmodular_db_add_level(GEN *DB, long L, long inv)
{
  long max_L;
  GEN db;

  if (inv == INV_J) {
    db = gel(*DB, 1);
  } else {
    db = gel(*DB, 2);
    if ( ! db || db[1] != inv)
      pari_err_BUG("polmodular_db_add_level");
  }

  max_L = lg(db) - 1;
  if (L > max_L) {
    GEN newdb;
    long i, newlen = 2 * L;

    newdb = cgetg_block(newlen + 1, t_VEC);
    for (i = 1; i <= max_L; ++i)
      gel(newdb, i) = gel(db, i);
    for (i = max_L + 1; i <= newlen; ++i)
      gel(newdb, i) = 0;
    killblock(db);
    /* NB: Uses the fact that INV_J == 0 */
    gel(*DB, 2 - !inv) = db = newdb;
    if (inv == INV_J && gel(*DB, 2)[1] == INV_J)
      gel(*DB, 2) = db;
  }
  if ( ! gel(db, L)) {
    pari_sp av = avma;
    gel(db, L) = gclone(polmodular0_ZM(L, inv, 0, 0, 0, DB));
    avma = av;
  }
}


void
polmodular_db_add_levels(GEN *db, GEN levels, long inv)
{
  long i;
  for (i = 1; i < lg(levels); ++i)
    polmodular_db_add_level(db, levels[i], inv);
}

GEN
polmodular_db_for_inv(GEN db, long inv)
{
  if (inv == INV_J)
    return gel(db, 1);
  return gel(db, 2);
}

/* TODO: Also cache modpoly mod p for most recent p (avoid repeated
 * reductions in, for example, polclass.c:oneroot_of_classpoly(). */
GEN
polmodular_db_getp(GEN db, long L, ulong p)
{
  GEN f = gel(db, L);
  if ( ! f)
    pari_err_BUG("polmodular_db_getp");
  return ZM_to_Flm(f, p);
}


/**
 * SECTION: Table of discriminants to use.
 */
typedef struct {
  long L;        /* modpoly level */
  long D0;       /* fundamental discriminant */
  long D1;       /* chosen discriminant */
  long L0;       /* first generator norm */
  long L1;       /* second generator norm */
  long n1;       /* order of L0 in cl(D1) */
  long n2;       /* order of L0 in cl(D2) where D2 = L^2 D1 */
  long nprimes;  /* number of primes needed for D1 */
  long dl1;      /* m such that L0^m = L in cl(D1) */
  long dl2_0;    /* These two are (m, n) such that L0^m L1^n = form of norm L^2 in D2 */
  long dl2_1;    /* This n is always 1 or 0. */
  long cost;      /* cost to enumerate  subgroup of cl(l^2D):  subgroup size is n2 if ell1=0, 2*n2 o.w. */
  long aux_ell;
  long aux_dl2;   /* DL(ell0,aux_ell) */
  long bits;
  ulong *primes;
  ulong *traces;
  int inv;
} modpoly_disc_info;


static void
modpoly_disc_info_clear(modpoly_disc_info *dinfo)
{
  pari_free(dinfo->primes);
  pari_free(dinfo->traces);
}

#define MODPOLY_MAX_DCNT    64

static long
discriminant_with_classno_at_least(modpoly_disc_info Ds[MODPOLY_MAX_DCNT], ulong L, int inv);

/* NB: The actual table is included at the end of the file. */


/**
 * SECTION: Hard-coded evaluation functions for modular polynomials of
 * small level.
 */

/*
 * Based on phi2_eval_ff() in Sutherland's classpoly programme.
 * Calculates Phi_2(X, j) (mod p) with 6M+7A (4 reductions, not
 * counting those for Phi_2).
 */
INLINE GEN
Flm_Fl_phi2_evalx(GEN phi2, ulong j, ulong p, ulong pi)
{
  GEN res = cgetg(6, t_VECSMALL);
  ulong j2, t1;

  res[1] = 0; /* variable name */

  j2 = Fl_sqr_pre(j, p, pi);
  t1 = Fl_add(j, coeff(phi2, 3, 1), p);
  t1 = Fl_addmul2(j, j2, t1, coeff(phi2, 2, 1), p, pi);
  res[2] = Fl_add(t1, coeff(phi2, 1, 1), p);

  t1 = Fl_addmul2(j, j2, coeff(phi2, 3, 2), coeff(phi2, 2, 2), p, pi);
  res[3] = Fl_add(t1, coeff(phi2, 2, 1), p);

  t1 = Fl_mul_pre(j, coeff(phi2, 3, 2), p, pi);
  t1 = Fl_add(t1, coeff(phi2, 3, 1), p);
  res[4] = Fl_sub(t1, j2, p);

  res[5] = 1;
  return res;
}


/*
 * Based on phi3_eval_ff() in Sutherland's classpoly programme.
 * Calculates Phi_3(X, j) (mod p) with 13M+13A (6 reductions, not
 * counting those for Phi_3).
 */
INLINE GEN
Flm_Fl_phi3_evalx(GEN phi3, ulong j, ulong p, ulong pi)
{
  GEN res = cgetg(7, t_VECSMALL);
  ulong j2, j3, t1;

  res[1] = 0; /* variable name */

  j2 = Fl_sqr_pre(j, p, pi);
  j3 = Fl_mul_pre(j, j2, p, pi);

  t1 = Fl_add(j, coeff(phi3, 4, 1), p);
  res[2] = Fl_addmul3(j, j2, j3, t1,
                      coeff(phi3, 3, 1), coeff(phi3, 2, 1), p, pi);

  t1 = Fl_addmul3(j, j2, j3, coeff(phi3, 4, 2),
                  coeff(phi3, 3, 2), coeff(phi3, 2, 2), p, pi);
  res[3] = Fl_add(t1, coeff(phi3, 2, 1), p);

  t1 = Fl_addmul3(j, j2, j3, coeff(phi3, 4, 3),
                  coeff(phi3, 3, 3), coeff(phi3, 3, 2), p, pi);
  res[4] = Fl_add(t1, coeff(phi3, 3, 1), p);

  t1 = Fl_addmul2(j, j2, coeff(phi3, 4, 3), coeff(phi3, 4, 2), p, pi);
  t1 = Fl_add(t1, coeff(phi3, 4, 1), p);
  res[5] = Fl_sub(t1, j3, p);

  res[6] = 1;

  return res;
}


/*
 * Based on phi5_eval_ff() in Sutherland's classpoly programme.
 * Calculates Phi_5(X, j) (mod p) with 33M+31A (10 reductions, not
 * counting those for Phi_5).
 */
INLINE GEN
Flm_Fl_phi5_evalx(GEN phi5, ulong j, ulong p, ulong pi)
{
  GEN res = cgetg(9, t_VECSMALL);
  ulong j2, j3, j4, j5, t1;

  res[1] = 0; /* variable name */

  j2 = Fl_sqr_pre(j, p, pi);
  j3 = Fl_mul_pre(j, j2, p, pi);
  j4 = Fl_sqr_pre(j2, p, pi);
  j5 = Fl_mul_pre(j, j4, p, pi);

  t1 = Fl_add(j, coeff(phi5, 6, 1), p);
  t1 = Fl_addmul5(j, j2, j3, j4, j5, t1,
                  coeff(phi5, 5, 1), coeff(phi5, 4, 1),
                  coeff(phi5, 3, 1), coeff(phi5, 2, 1),
                  p, pi);
  res[2] = Fl_add(t1, coeff(phi5, 1, 1), p);

  t1 = Fl_addmul5(j, j2, j3, j4, j5,
                  coeff(phi5, 6, 2), coeff(phi5, 5, 2),
                  coeff(phi5, 4, 2), coeff(phi5, 3, 2), coeff(phi5, 2, 2),
                  p, pi);
  res[3] = Fl_add(t1, coeff(phi5, 2, 1), p);

  t1 = Fl_addmul5(j, j2, j3, j4, j5,
                  coeff(phi5, 6, 3), coeff(phi5, 5, 3),
                  coeff(phi5, 4, 3), coeff(phi5, 3, 3), coeff(phi5, 3, 2),
                  p, pi);
  res[4] = Fl_add(t1, coeff(phi5, 3, 1), p);

  t1 = Fl_addmul5(j, j2, j3, j4, j5,
                  coeff(phi5, 6, 4), coeff(phi5, 5, 4),
                  coeff(phi5, 4, 4), coeff(phi5, 4, 3), coeff(phi5, 4, 2),
                  p, pi);
  res[5] = Fl_add(t1, coeff(phi5, 4, 1), p);

  t1 = Fl_addmul5(j, j2, j3, j4, j5,
                  coeff(phi5, 6, 5), coeff(phi5, 5, 5),
                  coeff(phi5, 5, 4), coeff(phi5, 5, 3), coeff(phi5, 5, 2),
                  p, pi);
  res[6] = Fl_add(t1, coeff(phi5, 5, 1), p);

  t1 = Fl_addmul4(j, j2, j3, j4,
                  coeff(phi5, 6, 5), coeff(phi5, 6, 4),
                  coeff(phi5, 6, 3), coeff(phi5, 6, 2),
                  p, pi);
  t1 = Fl_add(t1, coeff(phi5, 6, 1), p);
  res[7] = Fl_sub(t1, j5, p);

  res[8] = 1;

  return res;
}

#if 0
INLINE GEN
Flm_Fl_phi5_s24_evalx(GEN phi5, ulong j, ulong p, ulong pi)
{
  GEN res = cgetg(9, t_VECSMALL);
  ulong j2, j4;

  res[1] = 0; /* variable name */
  j2 = Fl_sqr_pre(j, p, pi);
  j4 = Fl_sqr_pre(j2, p, pi);
  res[2] = Fl_mul_pre(j2, j4, p, pi);
  j2 = Fl_mul_pre(j, j4, p, pi);
  res[7] = Fl_neg(j2, p);
  res[4] = res[5] = res[6] = 0;
  res[3] = Fl_mul_pre(j, coeff(phi5, 2, 2), p, pi);
  res[8] = 1;

  return res;
}
#endif

GEN
Flm_Fl_polmodular_evalx(GEN phi, long L, ulong j, ulong p, ulong pi)
{
  pari_sp av = avma;
  GEN j_powers, modpol;
  switch (L) {
  case 2:
    return Flm_Fl_phi2_evalx(phi, j, p, pi);
  case 3:
    return Flm_Fl_phi3_evalx(phi, j, p, pi);
  case 5:
    /* This is, very surprisingly, not obviously faster than the
     * original code. :(
    if ( ! coeff(phi, 1, 1))
      return Flm_Fl_phi5_s24_evalx(phi, j, p, pi);
    */
    return Flm_Fl_phi5_evalx(phi, j, p, pi);
  }
  j_powers = Fl_powers_pre(j, L + 1, p, pi);
  modpol = Flv_to_Flx(Flm_Flc_mul_pre(phi, j_powers, p, pi), 0);
  return gerepileupto(av, modpol);
}


INLINE GEN
Flm_Fl_phi2_qevalx(GEN phi, ulong a, ulong b, ulong p, ulong pi)
{
    ulong J0, J1, J2, t1;
    GEN f = cgetg(6, t_VECSMALL);

    f[1] = 0;

    t1 = Fl_sqr_pre(b, p, pi);
    J1 = Fl_mul_pre(t1, a, p, pi);
    J0 = Fl_mul_pre(t1, b, p, pi);
    t1 = Fl_sqr_pre(a, p, pi);
    J2 = Fl_mul_pre(t1, b, p, pi);

    f[2] = Fl_addmul4(J0, J1, J2, t1, a,
                      coeff(phi, 1, 3), coeff(phi, 1, 2), coeff(phi, 1, 1),
                      p, pi);
    f[3] = Fl_addmul3(J0, J1, J2,
                      coeff(phi, 2, 3), coeff(phi, 2, 2), coeff(phi, 2, 1),
                      p, pi);
    t1 = Fl_addmul2(J0, J1, coeff(phi, 3, 2), coeff(phi, 3, 1), p, pi);
    f[4] = Fl_sub(t1, J2, p);
    f[5] = J0;

    return f;
}


/* Get pointer to coeffs of f as a ulong*. */
#define Flx_coeffs(f) ((ulong *)((f) + 2))
/* Get coefficient of x^d in f, assuming f is nonzero. */
#define Flx_coeff(f, d) ((f)[(d) + 2])


/* Based on Sutherland's ffpolysmall.h:ff_poly_mgcd_linear_n_3().
 *
 * f and g are monic polynomials, f of degree greater than 3, g of
 * degree 3.
 */
INLINE GEN
Flx_mgcd_linear_n_3(GEN f, GEN g, ulong p, ulong pi)
{
  long i, d = degpol(f);
  ulong s0, s1, s2, t0, t1, t2, t3, t, u;
  GEN h = cgetg(4, t_VECSMALL);

  h[1] = 0;

  s0 = Flx_coeff(g, 0);
  s1 = Flx_coeff(g, 1);
  s2 = Flx_coeff(g, 2);
  /* NB: Sutherland's version also handles deg(f) = 3, but we don't
   * need it, since f will always be the evaluation of a modular
   * polynomial of level > 2, hence of degree > 3. */
  if (d == 4) {
    t3 = Fl_sub(Flx_coeff(f, 3), s2, p);
    t2 = Fl_sub(s1, Flx_coeff(f, 2), p);
    t = Fl_mul_pre(t3, s2, p, pi);
    t2 = Fl_add(t2, t, p);
    t1 = Fl_sub(Flx_coeff(f, 1), s0, p);
    t = Fl_mul_pre(t3, s1, p, pi);
    t1 = Fl_sub(t1, t, p);
    t = Fl_mul_pre(t3, s0, p, pi);
    t0 = Fl_sub(Flx_coeff(f, 0), t, p);

    t = Fl_mul_pre(t2, s2, p, pi);
    s2 = Fl_add(t, t1, p);
    t = Fl_mul_pre(t2, s1, p, pi);
    s1 = Fl_add(t, t0, p);
    Flx_coeff(h, 1) = Fl_addmul2(s1, s2, t1, t2, p, pi);
    t = Fl_mul_pre(t2, s0, p, pi);
    Flx_coeff(h, 0) = Fl_addmul2(t, s2, t0, t2, p, pi);
    return h;
  }

  t2 = Fl_sub(Flx_coeff(f, d - 1), s2, p);
  t1 = Fl_sub(Flx_coeff(f, d - 2), s1, p);
  t = Fl_mul_pre(t2, s2, p, pi);
  t1 = Fl_sub(t1, t, p);
  t0 = Fl_sub(Flx_coeff(f, d - 3), s0, p);
  t = Fl_addmul2(t1, t2, s1, s2, p, pi);
  t0 = Fl_sub(t0, t, p);
  for (i = d - 4; i > 1; --i) {
    t = Fl_addmul3(t0, t1, t2, s0, s1, s2, p, pi);
    t2 = t1;
    t1 = t0;
    t0 = Fl_sub(Flx_coeff(f, i), t, p);
  }
  t = Fl_addmul2(t1, t2, s0, s1, p, pi);
  t2 = Fl_neg(t0, p);
  u = Fl_mul_pre(t1, s0, p, pi);
  t1 = Fl_sub(Flx_coeff(f, 1), t, p);
  t0 = Fl_sub(Flx_coeff(f, 0), u, p);

  t = Fl_mul_pre(t2, s2, p, pi);
  s2 = Fl_add(t, t1, p);
  t = Fl_mul_pre(t2, s1, p, pi);
  s1 = Fl_add(t, t0, p);
  Flx_coeff(h, 1) = Fl_addmul2(s1, s2, t1, t2, p, pi);
  t = Fl_mul_pre(t2, s0, p, pi);
  Flx_coeff(h, 0) = Fl_addmul2(t, s2, t0, t2, p, pi);
  return h;
}


/* Based on Sutherland's ff_poly code,
 * ffpolysmall.h:ff_poly_gcd_linear_n_2() */
/* f deg d_f > 2, g deg 2, neither need be monic, f and g are not
 * modified. */
INLINE GEN
Flx_gcd_linear_n_2(GEN f_, GEN g_, ulong p, ulong pi)
{
  long i;
  ulong s0, s1, s2, t0, t1, t, d = degpol(f_);
  ulong *f = Flx_coeffs(f_);
  ulong *g = Flx_coeffs(g_);
  GEN h = cgetg(4, t_VECSMALL);
  h[1] = 0;

  s0 = Fl_neg(g[0], p);
  s1 = Fl_neg(g[1], p);
  s2 = Fl_sqr_pre(g[2], p, pi);
  s0 = Fl_mul_pre(s0, g[2], p, pi);
  t1 = Fl_addmul2(s1, g[2], f[d - 1], f[d], p, pi);
  t0 = Fl_addmul2(s1, s2, f[d - 2], t1, p, pi);
  t0 = Fl_add(t0, s0, p);
  for (i = d - 3; i > 0; --i) {
    s2 = Fl_mul_pre(s2, g[2], p, pi);
    t = Fl_addmul3(s0, s1, s2, f[i], t0, t1, p, pi);
    t1 = t0;
    t0 = t;
  }
  h[3] = t0;
  s0 = Fl_neg(g[0], p);
  h[2] = Fl_addmul2(s0, s2, f[0], t1, p, pi);

  return h;
}

/* Computes s^2*g/(x-r/s) assuming g(r/s)=0 for a cubic g (not assumed
 * monic) Based on Sutherland's classpoly code,
 * phi_gcd.c:ff_poly_remove_qroot_3(). */
INLINE GEN
Flx_remove_cubic_qroot(GEN g, ulong r, ulong s, ulong p, ulong pi)
{
  ulong t1, t2;
  GEN f = cgetg(5, t_VECSMALL);

  f[1] = 0;

  t2 = Fl_sqr_pre(s, p, pi);
  t1 = Fl_addmul2(Flx_coeff(g, 2), Flx_coeff(g, 3), r, s, p, pi);
  Flx_coeff(f, 0) = Fl_addmul2(t1, t2, Flx_coeff(g, 1), r, p, pi);
  Flx_coeff(f, 1) = Fl_mul_pre(s, t1, p, pi);
  Flx_coeff(f, 2) = Fl_mul_pre(t2, Flx_coeff(g, 3), p, pi);

  return f;
}


/* Based on Sutherland's classpoly code,
 * phi_gcd.c:phi_surface_qgcd_cycle_2_p2().
 *
 * box must point to space for 2n ulongs, the first n of which must
 * point to a (surface) 2-cycle of length n, and box[n] and box[n+1]
 * should be L-isogenous to box[0] and box[1] (with box[1] correctly
 * oriented using gcds. */
static void
fill_parallel_path(
  ulong box[],
  long n, GEN phi_2, GEN phi_L, long L, ulong p, ulong pi)
{
  enum { BATCH_INVERTS = 128, E = 2 };
  long i, j;
  ulong d[BATCH_INVERTS + 2];
  ulong *twocycl = box, *ppath = box + n;

  i = 0;
  j = E;

  /* TODO: Handle avs' strange case "r == r2", I think for
   * enumerating surface elements */
  i = j;

  d[0] = 1;
  while (j < n) {
    long m, j0, k;
    d[1] = 1;
    m = minss(BATCH_INVERTS, n - j);
    j0 = j - 2;
    for (k = 2; k <= m + 1; ++i, ++j, ++k) {
      pari_sp av = avma;
      GEN f, g, h;
      f = Flm_Fl_polmodular_evalx(phi_L, L, twocycl[i], p, pi);
      g = Flm_Fl_phi2_qevalx(phi_2, ppath[j - 1], d[k - 1], p, pi);
      g = Flx_remove_cubic_qroot(g, ppath[j - 2], d[k - 2], p, pi);
      h = Flx_gcd_linear_n_2(f, g, p, pi);
      ppath[j] = Fl_neg(Flx_coeff(h, 0), p);
      d[k] = Flx_coeff(h, 1);
      avma = av;
    }
    /* Make &d[1] into a vecsmall of m elements. Calculates the
     * inverse of d[2] up to d[m + 2]. */
    d[1] = evaltyp(t_VECSMALL) | _evallg(m + 1);
    Flv_inv_pre_inplace((GEN)&d[1], p, pi);
    for (k = 2; k <= m + 1; ++k)
      ppath[j0 + k] = Fl_mul_pre(ppath[j0 + k], d[k], p, pi);
  }
}


/* Put the common neighbour of box[1] and box[r] into box[r+1] */
INLINE void
fill_corner(
  ulong box[], long r, long L, GEN phi_2, GEN phi_L, ulong p, ulong pi)
{
  ulong left = box[1], up = box[r];
  GEN f, g, h;
  f = Flm_Fl_polmodular_evalx(phi_L, L, left, p, pi);
  g = Flm_Fl_phi2_evalx(phi_2, up, p, pi);
  h = Flx_mgcd_linear_n_3(f, g, p, pi);
  if (degpol(h) != 1)
    pari_err_BUG("fill_corner: Wrong number of roots");
  box[r + 1] = Fl_neg(Flx_coeff(h, 0), p);
  if (Flx_coeff(h, 1) != 1)
    box[r + 1] = Fl_div(box[r + 1], Flx_coeff(h, 1), p);
}


/* d is the depth of the 2-volcano, r is the order of [2] in cl(O). */
INLINE void
fill_box(
  ulong box[], long L, long d2, long dL, long r,
  GEN fdb, ulong p, ulong pi)
{
  pari_sp av = avma;
  GEN phi_2 = polmodular_db_getp(fdb, 2, p);
  GEN phi_L = polmodular_db_getp(fdb, L, p);
  ulong *sidestep = (ulong *)new_chunk(2 + dL);

  walk_surface_path(box, phi_2, p, pi, 2, d2, r - 1);
  sidestep[0] = box[0];
  walk_surface_path(sidestep, phi_L, p, pi, L, dL, 1);
  box[r] = sidestep[1];
  fill_corner(box, r, L, phi_2, phi_L, p, pi);
  fill_parallel_path(box, r, phi_2, phi_L, L, p, pi);

  avma = av;
}


static GEN
enum_j_fast(
  ulong j0, long D, long L1, long d2, long dL, long r,
  GEN fdb, ulong p, ulong pi)
{
  enum { L0 = 2 };
  GEN res = cgetg(2 * r + 1, t_VECSMALL);
  if (4 * L0 * L0 * L1 * L1 > -D || d2 > r || dL + 2 > r)
    pari_err_BUG("enum_j_fast: invalid parameters");
  res[1] = j0;
  fill_box((ulong *)&res[1], L1, d2, dL, r, fdb, p, pi);
  return res;
}


/**
 * SECTION: Velu's formula for the codmain curve in the case of small
 * prime base field.
 */

INLINE ulong
Fl_mul4(ulong x, ulong p)
{
  return Fl_double(Fl_double(x, p), p);
}

INLINE ulong
Fl_mul5(ulong x, ulong p)
{
  return Fl_add(x, Fl_mul4(x, p), p);
}

INLINE ulong
Fl_mul8(ulong x, ulong p)
{
  return Fl_double(Fl_mul4(x, p), p);
}

INLINE ulong
Fl_mul6(ulong x, ulong p)
{
  return Fl_sub(Fl_mul8(x, p), Fl_double(x, p), p);
}

INLINE ulong
Fl_mul7(ulong x, ulong p)
{
  return Fl_sub(Fl_mul8(x, p), x, p);
}

INLINE ulong
uQ_calc(ulong a4, ulong a6, ulong xQ, ulong p, ulong pi)
{
  /* uQ = 4 xQ^3 + b2 xQ^2 + 2 b4 xQ + b6
   *    = 4 xQ^3 + 4 a4 xQ + 4 a6
   *    = 4 ((xQ^2 + a4) xQ + a6)
   * (since b2 = 0, b4 = 2 a4 and b6 = 4 a6) */
  ulong t1 = Fl_add(Fl_sqr_pre(xQ, p, pi), a4, p);
  return Fl_mul4(Fl_add(Fl_mul_pre(t1, xQ, p, pi), a6, p), p);
}


/*
 * Given an elliptic curve E = [a4, a6] over F_p and a non-zero point
 * pt on E, return the quotient E' = E/<P> = [a4_img, a6_img].
 *
 * TODO: Compare with an apparently simpler version of this algorithm in
 * Sutherland 2012, Section 6.4.
 */
static void
Fle_quotient_from_kernel_generator(
  ulong *a4_img, ulong *a6_img, ulong a4, ulong a6, GEN pt, ulong p, ulong pi)
{
  pari_sp av = avma;
  ulong t = 0, w = 0;
  GEN Q;
  ulong xQ, tQ, uQ;

  Q = gcopy(pt);
  /* Note that, as L is odd, say L = 2n + 1, we necessarily have
   * [(L - 1)/2]P = [n]P = [n - L]P = -[n + 1]P = -[(L + 1)/2]P.  This is
   * what the condition Q[1] != xQ tests, so the loop will execute n times. */
  do {
    xQ = Q[1];
    /* tQ = 6 xQ^2 + b2 xQ + b4
     *    = 6 xQ^2 + 2 a4 (since b2 = 0 and b4 = 2 a4) */
    tQ = Fl_add(Fl_mul6(Fl_sqr_pre(xQ, p, pi), p), Fl_double(a4, p), p);
    t = Fl_add(t, tQ, p);

    uQ = uQ_calc(a4, a6, xQ, p, pi);
    /* w += uQ + tQ * xQ */
    w = Fl_add(w, Fl_add(uQ, Fl_mul_pre(tQ, xQ, p, pi), p), p);
    Q = Fle_add(pt, Q, a4, p);
  } while ((ulong)Q[1] != xQ);
  avma = av;
  /* a4_img = a4 - 5 * t */
  *a4_img = Fl_sub(a4, Fl_mul5(t, p), p);
  /* a6_img = a6 - b2 * t - 7 * w = a6 - 7 * w
   * (since a1 = a2 = 0 ==> b2 = 0) */
  *a6_img = Fl_sub(a6, Fl_mul7(w, p), p);
}


/**
 * SECTION: Calculation of modular polynomials.
 */

/*
 * Given an elliptic curve [a4, a6] over FF_p, try to find a
 * non-trivial L-torsion point on the curve by considering n times a
 * random point; val controls the maximum L-valuation expected of n
 * times a random point.
 */
static GEN
find_L_tors_point(
  ulong *ival,
  ulong a4, ulong a6, ulong p, ulong pi,
  ulong n, ulong L, ulong val)
{
  pari_sp av = avma;
  ulong i;
  GEN P, Q;
  do {
    Q = random_Flj_pre(a4, a6, p, pi);
    P = Flj_mulu_pre(Q, n, a4, p, pi);
  } while (P[3] == 0);

  for (i = 0; i < val; ++i) {
    Q = Flj_mulu_pre(P, L, a4, p, pi);
    if (Q[3] == 0)
      break;
    P = Q;
  }
  if (ival)
    *ival = i;
  return gerepilecopy(av, P);
}


static GEN
select_curve_with_L_tors_point(
  ulong *a4, ulong *a6,
  ulong L, ulong j, ulong n, ulong card, ulong val,
  norm_eqn_t ne)
{
  pari_sp av = avma;
  ulong A4, A4t, A6, A6t;
  ulong p = ne->p, pi = ne->pi;
  GEN P;
  if (card % L != 0) {
    pari_err_BUG("select_curve_with_L_tors_point: "
                 "Cardinality not divisible by L");
  }

  Fl_ellj_to_a4a6(j, p, &A4, &A6);
  Fl_elltwist(A4, A6, ne->T, p, &A4t, &A6t);

  /* Either E = [a4, a6] or its twist has cardinality divisible by L
   * because of the choice of p and t earlier on.  We find out which
   * by attempting to find a point of order L on each.  See bot p16 of
   * Sutherland 2012. */
  while (1) {
    ulong i;
    P = find_L_tors_point(&i, A4, A6, p, pi, n, L, val);
    if (i < val)
      break;
    avma = av;
    lswap(A4, A4t);
    lswap(A6, A6t);
  }

  *a4 = A4;
  *a6 = A6;
  return gerepilecopy(av, P);
}


/*
 * Return 1 if the L-Sylow subgroup of the curve [a4, a6] (mod p) is
 * cyclic, return 0 if it is not cyclic with "high" probability (I
 * guess around 1/L^3 chance it is still cyclic when we return 0).
 *
 * NB: A return value of 1 means that [a4, a6] (mod p) is on the floor
 * of its L-volcano.
 *
 * This code is based on Sutherland's
 * velu.c:velu_verify_Sylow_cyclic() in classpoly-1.0.1.
 */
INLINE long
verify_L_sylow_is_cyclic(
  long e, ulong a4, ulong a6, ulong p, ulong pi)
{
  /* Number of times to try to find a point with maximal order in the
   * L-Sylow subgroup. */
  enum { N_RETRIES = 3 };
  pari_sp av = avma;
  long i, res = 0;
  GEN P;
  for (i = 0; i < N_RETRIES; ++i) {
    P = random_Flj_pre(a4, a6, p, pi);
    P = Flj_mulu_pre(P, e, a4, p, pi);
    if (P[3] != 0) {
      res = 1;
      break;
    }
  }
  avma = av;
  return res;
}


static ulong
find_noniso_L_isogenous_curve(
  ulong L, ulong n,
  norm_eqn_t ne, long e, ulong val, ulong a4, ulong a6, GEN init_pt)
{
  pari_sp ltop, av;
  ulong p = ne->p, pi = ne->pi, j_res = 0;
  GEN pt = init_pt;
  ltop = av = avma;
  while (1) {
    /* c. Use Velu to calculate L-isogenous curve E' = E/<P> */
    ulong a4_img, a6_img;
    ulong z2 = Fl_sqr_pre(pt[3], p, pi);
    pt = mkvecsmall2(Fl_div(pt[1], z2, p),
                     Fl_div(pt[2], Fl_mul_pre(z2, pt[3], p, pi), p));
    Fle_quotient_from_kernel_generator(&a4_img, &a6_img,
                                       a4, a6, pt, p, pi);

    /* d. If j(E') = j_res has a different endo ring to j(E), then
     *    return j(E').  Otherwise, go to b. */
    if (verify_L_sylow_is_cyclic(e, a4_img, a6_img, p, pi)) {
      j_res = Fl_ellj_pre(a4_img, a6_img, p, pi);
      break;
    }

    /* b. Generate random point P on E of order L */
    avma = av;
    pt = find_L_tors_point(0, a4, a6, p, pi, n, L, val);
  }

  avma = ltop;
  return j_res;
}

/*
 * Given a prime L and a j-invariant j (mod p), return the j-invariant
 * of a curve which has a different endomorphism ring to j and is
 * L-isogenous to j.
 */
INLINE ulong
compute_L_isogenous_curve(
  ulong L, ulong n, norm_eqn_t ne,
  ulong j, ulong card, ulong val)
{
  ulong a4, a6;
  long e;
  GEN pt;

  if (ne->p < 5 || j == 0 || j == 1728 % ne->p) {
    char *err = stack_sprintf("compute_L_isogenous_curve: "
                              "Invalid params j = %lu, p = %lu", j, ne->p);
    pari_err_BUG(err);
  }

  pt = select_curve_with_L_tors_point(&a4, &a6, L, j, n, card, val, ne);

  e = card / L;
  if (e * L != card) {
    char *err = stack_sprintf("compute_L_isogenous_curve: "
                              "L = %lu must divide p + 1 - t = %lu",
                              L, card);
    pari_err_BUG(err);
  }

  return find_noniso_L_isogenous_curve(L, n, ne, e, val, a4, a6, pt);
}

INLINE GEN
get_Lsqr_cycle(const modpoly_disc_info *dinfo)
{
  long i, n1 = dinfo->n1, L = dinfo->L;
  GEN cyc = cgetg(L, t_VECSMALL);
  cyc[1] = 0;
  for (i = 2; i <= L / 2; ++i)
    cyc[i] = cyc[i - 1] + n1;
  if ( ! dinfo->L1) {
    for ( ; i < L; ++i)
      cyc[i] = cyc[i - 1] + n1;
  } else {
    cyc[L - 1] = 2 * dinfo->n2 - n1 / 2;
    for (i = L - 2; i > L / 2; --i)
      cyc[i] = cyc[i + 1] - n1;
  }
  return cyc;
}

INLINE void
update_Lsqr_cycle(GEN cyc, const modpoly_disc_info *dinfo)
{
  long i, L = dinfo->L;
  for (i = 1; i < L; ++i)
    ++cyc[i];
  if (dinfo->L1 && cyc[L - 1] == 2 * dinfo->n2) {
    long n1 = dinfo->n1;
    for (i = L / 2 + 1; i < L; ++i)
      cyc[i] -= n1;
  }
}


static ulong
oneroot_of_classpoly(
  GEN hilb, GEN factu, norm_eqn_t ne, GEN jdb)
{
  pari_sp av = avma;
  ulong j0, p = ne->p, pi = ne->pi;
  long i, nfactors = lg(gel(factu, 1)) - 1;
  GEN hilbp = ZX_to_Flx(hilb, p);

  j0 = Flx_oneroot_split(hilbp, p);
  if (j0 == p) {
    pari_err_BUG("oneroot_of_classpoly: "
                 "Didn't find a root of the class polynomial");
  }
  for (i = 1; i <= nfactors; ++i) {
    long L = gel(factu, 1)[i];
    long val = gel(factu, 2)[i];
    GEN phi = polmodular_db_getp(jdb, L, p);
    val += z_lval(ne->v, L);
    j0 = descend_volcano(phi, j0, p, pi, 0, L, val, val);
    avma = av;
  }
  avma = av;
  return j0;
}


INLINE GEN
enum_volcano_surface(
  const modpoly_disc_info *dinfo, norm_eqn_t ne, ulong j0, GEN fdb)
{
  pari_sp av = avma;
  GEN pcp = mkvec2(mkvecsmall(dinfo->L0), mkvecsmall(dinfo->n1));
  return gerepileupto(av, enum_j_with_endo_ring(j0, 1, ne, fdb, pcp, dinfo->n1));
}


INLINE GEN
enum_floor_curves(
  long L, norm_eqn_t ne, ulong j0_pr, GEN fdb,
  const modpoly_disc_info *dinfo)
{
  /* L^2 D is the discriminant for the order R = Z + L OO. */
  long DR = L * L * ne->D;
  long R_cond = L * ne->u; /* conductor(DR); */
  long w = R_cond * ne->v;
  if (dinfo->L0 == 2 && dinfo->L1 != 0) {
    /* TODO: Calculate these once and for all in polmodular0_ZM(). */
    long d2 = z_lval(w, 2);
    long dL = z_lval(w, dinfo->L1);
    return enum_j_fast(j0_pr, DR, dinfo->L1, d2, dL, dinfo->n2, fdb,
        ne->p, ne->pi);
  } else {
    pari_sp av = avma;
    /* TODO: Calculate these once and for all in polmodular0_ZM(). */
    GEN pcp;
    long max_elts;
    norm_eqn_t eqn;
    memcpy(eqn, ne, sizeof *ne);
    eqn->D = DR;
    eqn->u = R_cond;
    eqn->v = w;
    if (dinfo->L1) {
      pcp = mkvec2(
        mkvecsmall2(dinfo->L0, dinfo->L1),
        mkvecsmall2(dinfo->n2, 2));
      max_elts = 2 * dinfo->n2;
    } else {
      pcp = mkvec2(mkvecsmall(dinfo->L0), mkvecsmall(dinfo->n2));
      max_elts = dinfo->n2;
    }
    return gerepileupto(av, enum_j_with_endo_ring(j0_pr, 1, eqn, fdb, pcp, max_elts));
  }
}


INLINE long
carray_isin(long *arr, long n, long el)
{
  long i = 0;
  while (el != *arr++ && ++i < n)
    ;
  return i;
}

INLINE void
carray_reverse_inplace(long *arr, long n)
{
  long lim = n>>1, i;
  --n;
  for (i = 0; i < lim; i++)
    lswap(arr[i], arr[n - i]);
}

INLINE void
append_neighbours(GEN rts, GEN surface_js, long njs, long L, long m, long i)
{
  long r_idx = (((i - 1) + m) % njs) + 1; /* (i + m) % njs */
  long l_idx = smodss((i - 1) - m, njs) + 1; /* (i - m) % njs */
  rts[L] = surface_js[l_idx];
  rts[L + 1] = surface_js[r_idx];
}

INLINE GEN
roots_to_coeffs(GEN rts, ulong p, long L)
{
  pari_sp av;
  long i, k;
  GEN M = zero_Flm_copy(lg(rts) - 1, L + 2);
  av = avma;
  for (i = 1; i < lg(rts); ++i) {
    GEN modpol = Flv_roots_to_pol(gel(rts, i), p, 0);
    for (k = 1; k <= L + 2; ++k)
      coeff(M, i, k) = modpol[k + 1];
    avma = av;
  }
  return M;
}


/* NB: Assumes indices are offset at 0, not at 1 like in GENs;
 * i.e. indices[i] will pick out v[indices[i] + 1] from v. */
INLINE void
vecsmall_pick(GEN res, GEN v, GEN indices)
{
  long i;
  for (i = 1; i < lg(indices); ++i)
    res[i] = v[indices[i] + 1];
}


/* The first element of surface_js must lie above the first element of
 * floor_js.  Will reverse surface_js if it is not oriented in the
 * same direction as floor_js. */
INLINE GEN
root_matrix(
  long L, ulong p, const modpoly_disc_info *dinfo,
  long njinvs, GEN surface_js, GEN floor_js, ulong j1pr_rt)
{
  pari_sp av;
  long i, m = dinfo->dl1, njs = lg(surface_js) - 1;
  GEN rt_mat = zero_Flm_copy(L + 1, njinvs), rts, cyc;
  av = avma;

  /* i = 1 */
  cyc = get_Lsqr_cycle(dinfo);
  rts = gel(rt_mat, 1);
  vecsmall_pick(rts, floor_js, cyc);
  append_neighbours(rts, surface_js, njs, L, m, 1);

  /* i = 2 */
  update_Lsqr_cycle(cyc, dinfo);
  rts = gel(rt_mat, 2);
  vecsmall_pick(rts, floor_js, cyc);
  /* Fix orientation if necessary */
  /* TODO: Check if the second condition predicts whether we get the
   * correct coeff of X^L Y^L first time or not. */
  if (carray_isin(rts + 1, L - 1, j1pr_rt) == L - 1
      && (dinfo->inv != INV_F || carray_isin(rts + 1, L - 1, Fl_neg(j1pr_rt, p)) == L - 1))
    carray_reverse_inplace(surface_js + 2, lg(surface_js) - 2);
  append_neighbours(rts, surface_js, njs, L, m, 2);

  for (i = 3; i <= njinvs; ++i) {
    update_Lsqr_cycle(cyc, dinfo);
    rts = gel(rt_mat, i);
    vecsmall_pick(rts, floor_js, cyc);
    append_neighbours(rts, surface_js, njs, L, m, i);
  }
  avma = av;
  return rt_mat;
}


INLINE void
interpolate_coeffs(GEN phi_modp, ulong p, GEN j_invs, GEN coeff_mat)
{
  pari_sp av = avma;
  long i;
  GEN pols = Flv_FlvV_polint(j_invs, coeff_mat, p, 0);
  for (i = 1; i < lg(pols); ++i) {
    GEN pol = gel(pols, i);
    long k, maxk = lg(pol);
    for (k = 2; k < maxk; ++k)
      coeff(phi_modp, k - 1, i) = pol[k];
  }
  avma = av;
}


INLINE long
Flv_lastnonzero(GEN v)
{
  long i;
  for (i = lg(v) - 1; i > 0; --i)
    if (v[i])
      break;
  return i;
}


/*
 * Assuming the matrix of coefficients in phi corresponds to
 * polynomials phi_k^* satisfying Y^c phi_k^*(Y^s) for c in {0, 1,
 * ..., s} satisfying c + Lk = L + 1 (mod s), change phi so that the
 * coefficients are for the polynomials Y^c phi_k^*(Y^s) (s is the
 * sparsity factor).
 */
INLINE void
inflate_polys(GEN phi, long L, long s)
{
  long k, deg = L + 1;
  long maxr;
  maxr = nbrows(phi);
  for (k = 0; k <= deg; ) {
    long i, c = smodss(L * (1 - k) + 1, s);
    /* TODO: We actually know that the last non-zero element of
     * gel(phi, k) can't be later than index n + 1, where n is about
     * (L + 1)/s. */
    ++k;
    for (i = Flv_lastnonzero(gel(phi, k)); i > 0; --i) {
      long r = c + (i - 1) * s + 1;
      if (r > maxr) {
        coeff(phi, i, k) = 0;
        continue;
      }
      if (r != i) {
        coeff(phi, r, k) = coeff(phi, i, k);
        coeff(phi, i, k) = 0;
      }
    }
  }
}

INLINE int
safe_abs_sqrt(ulong *r, ulong x, ulong p, ulong pi)
{
  if (krouu(x, p) == -1) {
    x = Fl_neg(x, p);
    if (krouu(x, p) == -1)
      return 0;
  }
  *r = Fl_sqrt_pre(x, p, pi);
  return 1;
}

/* Assumes p = 1 (mod 4) */
INLINE int
eighth_root(ulong *r, ulong x, ulong p, ulong pi)
{
  ulong s;
  if (krouu(x, p) == -1)
    return 0;
  s = Fl_sqrt_pre(x, p, pi);
  if ( ! safe_abs_sqrt(&s, s, p, pi))
    return 0;
  return safe_abs_sqrt(r, s, p, pi);
}


ulong
modfn_root(ulong j, norm_eqn_t ne, long inv)
{
  pari_sp av;
  GEN pol, rts;
  ulong g2, i, f = 0, p = ne->p, pi = ne->pi;
  switch (inv) {
  case INV_J:
    return j;
  case INV_G2:
    return Fl_sqrtl_pre(j, 3, p, pi);
  case INV_F:
    av = avma;
    /* f^8 must be a root of X^3 - \gamma_2 X - 16 */
    g2 = Fl_sqrtl_pre(j, 3, p, pi);

    pol = const_vecsmall(5, 0);
    pol[1] = 0; /* 'x */
    pol[2] = Fl_neg(16 % p, p);
    pol[3] = Fl_neg(g2, p);
    pol[5] = 1;
    rts = Flx_roots(pol, p);
    for (i = 1; i < lg(rts); ++i) {
      if (eighth_root(&f, rts[i], p, pi))
        break;
    }
    if (i == lg(rts))
      pari_err_BUG("modfn_root");
    avma = av;
    return f;
  default:
    pari_err_BUG("modfn_root");
  }
  return ULONG_MAX;
}

INLINE ulong
modfn_preimage(ulong x, norm_eqn_t ne, long inv)
{
  ulong x24, p, pi;
  switch (inv) {
  case INV_J:
    return x;
  case INV_G2:
    return Fl_powu_pre(x, 3, ne->p, ne->pi);
  case INV_F:
    /* If x satisfies (X^24 - 16)^3 - X^24 * j = 0
     * then j = (x^24 - 16)^3 / x^24 */
    p = ne->p;
    pi = ne->pi;
    x24 = Fl_powu_pre(x, 24, p, pi);
    return Fl_div(Fl_powu_pre(Fl_sub(x24, 16 % p, p), 3, p, pi), x24, p);
  default:
    pari_err_BUG("modfn_preimage");
  }
  return ULONG_MAX;
}


INLINE void
Flv_powu_inplace_pre(GEN v, ulong n, ulong p, ulong pi)
{
  long i;
  for (i = 1; i < lg(v); ++i)
    v[i] = Fl_powu_pre(v[i], n, p, pi);
}

INLINE void
normalise_coeffs(GEN coeffs, GEN js, long L, long s, ulong p, ulong pi)
{
  pari_sp av = avma;
  long k;
  GEN pows, inv_js;
  if (s == 1)
    return;

  /* pows[i + 1] contains 1 / js[i + 1]^i for i = 0, ..., s - 1. */
  pows = cgetg(s + 1, t_VEC);
  gel(pows, 1) = const_vecsmall(lg(js) - 1, 1);
  inv_js = Flv_inv_pre(js, p, pi);
  gel(pows, 2) = inv_js;
  for (k = 3; k <= s; ++k) {
    gel(pows, k) = gcopy(inv_js);
    Flv_powu_inplace_pre(gel(pows, k), k - 1, p, pi);
  }

  /* For each column of coefficients coeffs[k] = [a0 .. an],
   *   replace ai by ai / js[i]^c.
   * Said in another way, normalise each row i of coeffs by
   * dividing through by js[i - 1]^c (where c depends on i). */
  for (k = 1; k < lg(coeffs); ++k) {
    long i, c = smodss(L * (1 - (k - 1)) + 1, s);
    GEN col = gel(coeffs, k), C = gel(pows, c + 1);
    for (i = 1; i < lg(col); ++i)
      col[i] = Fl_mul_pre(col[i], C[i], p, pi);
  }
  avma = av;
}

/*
 * This is Sutherland 2012, Algorithm 2.1, p16.
 */
static GEN
polmodular_split_p_Flm(
  ulong L, GEN hilb, GEN factu, norm_eqn_t ne, GEN db,
  const modpoly_disc_info *dinfo)
{
  pari_sp ltop = avma;
  ulong j0, j0_rt, j0pr, j0pr_rt, j1, j1pr, j1pr_rt;
  ulong n, card, val, p = ne->p, pi = ne->pi;
  long s = inv_sparse_factor(dinfo->inv);
  long nj_selected = ceil((L + 1)/(double)s) + 1;
  GEN surface_js, floor_js, rts;
  GEN phi_modp;
  GEN jdb, fdb;
  long switched_signs = 0;

  jdb = polmodular_db_for_inv(db, INV_J);
  fdb = polmodular_db_for_inv(db, dinfo->inv);

  /* Precomputation */
  card = p + 1 - ne->t;
  val = u_lvalrem(card, L, &n); /* n = card / L^{v_L(card)} */

  j0 = oneroot_of_classpoly(hilb, factu, ne, jdb);
  j0_rt = modfn_root(j0, ne, dinfo->inv);
  surface_js = enum_volcano_surface(dinfo, ne, j0_rt, fdb);
  j0pr = compute_L_isogenous_curve(L, n, ne, j0, card, val);
  j0pr_rt = modfn_root(j0pr, ne, dinfo->inv);
  floor_js = enum_floor_curves(L, ne, j0pr_rt, fdb, dinfo);

  /* NB: Not sure this is the correct way to orient the surface and
   * floor but it seems to work. */
  j1 = modfn_preimage(surface_js[2], ne, dinfo->inv);
  j1pr = compute_L_isogenous_curve(L, n, ne, j1, card, val);
  j1pr_rt = modfn_root(j1pr, ne, dinfo->inv);
  rts = root_matrix(L, p, dinfo, nj_selected, surface_js, floor_js, j1pr_rt);

  do {
    pari_sp btop = avma;
    long i;
    GEN coeffs, surf;

    coeffs = roots_to_coeffs(rts, p, L);
    surf = vecsmall_shorten(surface_js, nj_selected);
    if (s > 1) {
      normalise_coeffs(coeffs, surf, L, s, p, pi);
      Flv_powu_inplace_pre(surf, s, p, pi);
    }
    phi_modp = zero_Flm_copy(L + 2, L + 2);
    interpolate_coeffs(phi_modp, p, surf, coeffs);
    if (s > 1)
      inflate_polys(phi_modp, L, s);

    if (coeff(phi_modp, L + 1, L + 1) == p - 1)
      break;

    if (switched_signs)
      pari_err_BUG("polmodular_split_p_Flm");

    avma = btop;
    for (i = 1; i < lg(rts); ++i) {
      surface_js[i] = Fl_neg(surface_js[i], p);
      coeff(rts, L, i) = Fl_neg(coeff(rts, L, i), p);
      coeff(rts, L + 1, i) = Fl_neg(coeff(rts, L + 1, i), p);
    }
    switched_signs = 1;
  } while (1);
  dbg_printf3(3, "  Phi_%lu(X, Y) (mod %lu) = %Ps\n", L, p, phi_modp);

  return gerepileupto(ltop, phi_modp);
}


INLINE void
norm_eqn_init(norm_eqn_t ne, long D, long u)
{
  memset(ne, 0, sizeof(*ne));
  ne->D = D;
  ne->u = u;
}


INLINE void
norm_eqn_update(norm_eqn_t ne, ulong t, ulong p, long L)
{
  long res;
  ulong vL_sqr, vL;

  ne->t = t;
  ne->p = p;
  ne->pi = get_Fl_red(p);

  vL_sqr = (4 * p - t * t) / -ne->D;
  res = uissquareall(vL_sqr, &vL);
  if ( ! res || vL % L)
    pari_err_BUG("norm_eqn_update");

  ne->v = vL;
  ne->w = ne->u * ne->v;

  /* Select twisting parameter. */
  do
    ne->T = random_Fl(p);
  while (krouu(ne->T, p) != -1);
}

INLINE void
Flv_deriv_pre_inplace(GEN v, long deg, ulong p, ulong pi)
{
  long i, ln = lg(v), d = deg % p;
  for (i = ln - 1; i > 1; --i, --d)
    v[i] = Fl_mul_pre(v[i - 1], d, p, pi);
  v[1] = 0;
}

/* NB: Deliberately leave a dirty stack, since the result must be
 * gerepileupto'd straight away in any case. */
INLINE GEN
eval_modpoly_modp(
  GEN modpoly_modp, GEN j_powers, norm_eqn_t ne, int compute_derivs)
{
  ulong p = ne->p, pi = ne->pi;
  long L = lg(j_powers) - 3;
  GEN j_pows_p = ZV_to_Flv(j_powers, p);
  GEN tmp = cgetg(2 + 2 * compute_derivs, t_VEC);
  /* We wrap the result in this t_VEC modpoly_modp to trick the
   * ZM_*_CRT() functions into thinking it's a matrix. */
  gel(tmp, 1) = Flm_Flc_mul_pre(modpoly_modp, j_pows_p, p, pi);
  if (compute_derivs) {
    Flv_deriv_pre_inplace(j_pows_p, L + 1, p, pi);
    gel(tmp, 2) = Flm_Flc_mul_pre(modpoly_modp, j_pows_p, p, pi);
    Flv_deriv_pre_inplace(j_pows_p, L + 1, p, pi);
    gel(tmp, 3) = Flm_Flc_mul_pre(modpoly_modp, j_pows_p, p, pi);
  }
  return tmp;
}


/* The largest level of the "hand written" modular polynomials */
#define MAX_INTERNAL_MODPOLY_LEVEL 7

/* The definitions of these functions are at the end of the file. */
static GEN phi2_ZV(void);
static GEN phi3_ZV(void);
static GEN phi5_ZV(void);
static GEN phi7_ZV(void);


/* NB: Result not suitable for gerepileupto(). */
static GEN
sympol_to_ZM(GEN phi, long L)
{
  GEN res = zeromatcopy(L + 2, L + 2);
  long i, j, c = 1;
  for (i = 1; i <= L + 1; ++i) {
    for (j = 1; j <= i; ++j, ++c)
      gcoeff(res, i, j) = gcoeff(res, j, i) = gel(phi, c);
  }
  gcoeff(res, L + 2, 1) = gcoeff(res, 1, L + 2) = gen_1;
  return res;
}

#define PHI_DIR "/home/hlaw/local/share/classpoly/phi_files/"

GEN
avs_modpoly(long L, long inv)
{
  pari_sp av = avma;
  FILE *f;
  char *fname, *invstr = "", buf[BUFSIZ];
  GEN P;

  switch (inv) {
  case INV_J:
    invstr = "j"; break;
  case INV_F:
    invstr = "f"; break;
  case INV_G2:
    invstr = "g2"; break;
  default:
    pari_err(e_MISC, "Unknown invariant");
  }

  fname = pari_sprintf(PHI_DIR "phi_%s_%d.txt", invstr, L);
  f = fopen(fname, "r");
  pari_free(fname);
  if ( ! f)
    pari_err(e_MISC, "Couldn't open file");

  P = zeromatcopy(L + 2, L + 2);

  while (fgets(buf, BUFSIZ, f)) {
    long a, b;
    char c[BUFSIZ];
    int n;
    GEN z;

    n = sscanf(buf, "[%ld, %ld] %s\n", &a, &b, c);
    if (n == BUFSIZ)
      pari_err(e_MISC, "Line overflow");
    z = gp_read_str(c);
    ++a; ++b;
    gcoeff(P, a, b) = gcoeff(P, b, a) = z;
  }
  fclose(f);

  return gerepileupto(av, P);
}

static long
simple_find_disc(long L, long inv, long L0)
{
  pari_sp av = avma;;
  long d;

  /* Need inv_N coprime to D. */
  for (d = 39; ; d += 4) { /* d = unextprime(d + 1)) { */
    long h;
    GEN D, H;
    if (kross(-d, L0) == 1 && kross(-d, L) == 1
        && unegisfundamental(d)
        && inv_good_discriminant(-d, inv)) {
      D = stoi(-d);
      H = classno(D);
      h = itos(H);
      /* Usually we'd want to limit how big h is, but this function is
       * only called for a few small L and it turns out that picking
       * the first h that's big enough works satisfactorily. */
      if (h >= L + 1) {
        long n = itos(gen_order(primeform_u(D, L0), H, 0, &grp));
        if (n == h)
          break;
      }
    }
    avma = av;
  }
  avma = av;
  return -d;
}


static long select_L0(long, int, long);
static double modpoly_height_bound(long, long);
static int modpoly_pickD_primes(
  ulong *primes, ulong *traces, int max, ulong *xprimes, int xcnt, long *totbits, long minbits,
  modpoly_disc_info *Dinfo);

static GEN
pick_primes_level2(long D, double ht, long inv)
{
  pari_sp av = avma;
  double prime_bits = 0.0;
  ulong v;
  GEN res = vecsmalltrunc_init(ceil(ht / log2(-D)) + 1);
  for (v = 2; v < 100 && prime_bits < ht; v += 2) {
    ulong t, m_vsqr_D = v * v * (ulong)(-D);
    for (t = 6; prime_bits < ht; t += 2) {
      ulong possible_4p = t * t + m_vsqr_D;
      if (possible_4p % 4 == 0) {
        ulong p = possible_4p / 4;
        if (p > (1UL << (BITS_IN_LONG - 2)))
          break;
        if (inv_good_prime(p, inv) && uisprime(p)) {
          vecsmalltrunc_append(res, p);
          prime_bits += log2(p);
        }
      }
    }
  }
  if (prime_bits < ht)
    pari_err_BUG("pick_primes_level2: insufficient primes");

  return gerepileupto(av, res);
}


GEN
compute_g2(long L, GEN mp, long inv)
{
  pari_sp ltop = avma, av;
  long s, D, L0, nprimes, maxprimes, N;
  ulong *ps, *ts;
  double ht;
  GEN pol, P, H;
  modpoly_disc_info dinfo;

  GEN primes;

  if (inv == INV_F) {
    switch (L) {
    case 5:
      /* 7 = L + 2 */
      pol = zeromatcopy(7, 7);
      gcoeff(pol, 1, 7) = gcoeff(pol, 7, 1) = gen_1;
      gcoeff(pol, 2, 2) = stoi(4);
      gcoeff(pol, 6, 6) = gen_m1;
      return pol;
    case 7:
      /* 9 = L + 2 */
      pol = zeromatcopy(9, 9);
      gcoeff(pol, 1, 9) = gcoeff(pol, 9, 1) = gen_1;
      gcoeff(pol, 2, 2) = stoi(-8);
      gcoeff(pol, 5, 5) = stoi(7);
      gcoeff(pol, 8, 8) = gen_m1;
      return pol;
    default:
      pari_err_BUG("compute_g2: Invalid level for Weber");
    }
  }

  L0 = select_L0(L, inv, 0);
  D = simple_find_disc(L, inv, L0);
  ht = modpoly_height_bound(L, inv);
  /* FIXME: Pass in modpoly db */
  H = polclass(stoi(D), INV_J, 0);

  /* FIXME: This is INV_G2-specific.  The 3.0 should probably be
   * inv_degree(inv). */
  /*N = ceil((L + 1)/3.0) + 1;*/
  N = L + 2;

  dinfo.D1 = D;
  dinfo.L0 = L0;
  dinfo.L1 = 0;
  dinfo.L = L;
  dinfo.inv = inv;

  if (L == 2) {
    primes = pick_primes_level2(D, ht, inv);
  } else {
    maxprimes = ceil(ht / (log2(L * L * -D) - 2)) + 1;
    ps = (ulong *) pari_malloc(maxprimes * sizeof(*ps));
    ts = (ulong *) pari_malloc(maxprimes * sizeof(*ts));
    nprimes = modpoly_pickD_primes(ps, ts, maxprimes, 0, 0, 0, ht, &dinfo);

    if ( ! nprimes)
      pari_err_BUG("compute_g2: no primes found");

    /* FIXME: This is unnecessary */
    primes = cgetg(nprimes + 1, t_VECSMALL);
    for (s = 1; s <= nprimes; ++s)
      primes[s] = ps[s - 1];

    pari_free(ps);
    pari_free(ts);
  }

  nprimes = lg(primes);

  av = avma;
  pol = ZM_init_CRT(zero_Flm_copy(N, L + 2), 1);
  P = gen_1;
  for (s = 1; s < nprimes; ++s) {
    pari_sp av2;
    ulong p = /* ps[s] */ primes[s], pi = get_Fl_red(p);
    long i;
    GEN Hrts, Hp, Phip, coeff_mat, pols;
    norm_eqn_t ne;
    ne->p = p;
    ne->pi = pi;

    Hp = ZX_to_Flx(H, p);
    Hrts = Flx_roots(Hp, p);
    Phip = ZM_to_Flm(mp, p);
    coeff_mat = zero_Flm_copy(N, L + 2);
    av2 = avma;
    for (i = 1; i <= N; ++i) {
      long k;
      GEN jpows, modpoly_at_ji, mprts;

      jpows = Fl_powers_pre(Hrts[i], L + 1, p, pi);
      modpoly_at_ji = Flm_Flc_mul_pre(Phip, jpows, p, pi);
      mprts = Flx_roots(Flv_to_Flx(modpoly_at_ji, 0), p);
      if (lg(mprts) != L + 2)
        pari_err_BUG("compute_g2");

      for (k = 1; k < lg(mprts); ++k)
        mprts[k] = modfn_root(mprts[k], ne, inv);

      modpoly_at_ji = Flv_roots_to_pol(mprts, p, 0);

      for (k = 1; k <= L + 2; ++k)
        coeff(coeff_mat, i, k) = modpoly_at_ji[k + 1];
      avma = av2;
    }

    /* FIXME: *almost* the same as interpolate_coeffs() */
    setlg(Hrts, N + 1);
    for (i = 1; i < lg(Hrts); ++i)
      Hrts[i] = modfn_root(Hrts[i], ne, inv);

    pols = Flv_FlvV_polint(Hrts, coeff_mat, p, 0);
    coeff_mat = zero_Flm_copy(N, L + 2);
    for (i = 1; i <= N; ++i) {
      GEN f = gel(pols, i);
      long k, maxk = lg(f);
      for (k = 2; k < maxk; ++k)
        coeff(coeff_mat, i, k - 1) = f[k];
    }
    /* FIXME: lots of stuff still on the stack here. */
    (void) ZM_incremental_CRT(&pol, coeff_mat, &P, p);
    if (gc_needed(av, 2))
      gerepileall(av, 2, &pol, &P);
  }

  /* pari_free(ps); */
  return gerepilecopy(ltop, pol);
}

static GEN
polmodular_small_ZM(long L, long inv)
{
  pari_sp av = avma;
  GEN mp = 0;
  switch (L) {
  case 2:
    mp = phi2_ZV(); break;
  case 3:
    mp = phi3_ZV(); break;
  case 5:
    mp = phi5_ZV(); break;
  case 7:
    mp = phi7_ZV(); break;
  }
  if ( ! mp)
    pari_err_BUG("polmodular_small_ZM");

  mp = sympol_to_ZM(mp, L);

  switch (inv) {
  case INV_J:
    break;
  case INV_G2:
  case INV_F:
    mp = compute_g2(L, mp, inv);
    break;
  }
  return gerepilecopy(av, mp);
}


GEN
polmodular0_ZM(
  long L, long inv, GEN J, GEN Q, int compute_derivs, GEN *db)
{
  pari_sp ltop = avma, zztop;
  long d, Dcnt;
  GEN modpoly, P;
  modpoly_disc_info Ds[MODPOLY_MAX_DCNT];

  dbg_printf1(1, "Calculating modular polynomial of level %lu", L);
  if (L <= MAX_INTERNAL_MODPOLY_LEVEL)
    return polmodular_small_ZM(L, inv);

  Dcnt = discriminant_with_classno_at_least(Ds, L, inv);

  if (J)
    modpoly = ZM_init_CRT(zero_Flm(L + 2, compute_derivs ? 3 : 1), 1);
  else
    modpoly = ZM_init_CRT(zero_Flm(L + 2, L + 2), 1);
  /* P is the product of all the primes. */
  P = gen_1;

  zztop = avma;
  for (d = 0; d < Dcnt; ++d) {
    pari_sp btop;
    long D, DK, i;
    ulong cond;
    GEN j_powers, factu, hilb;
    norm_eqn_t ne;
    modpoly_disc_info *dinfo = &Ds[d];

    polmodular_db_add_level(db, dinfo->L0, inv);
    if (dinfo->L1)
      polmodular_db_add_level(db, dinfo->L1, inv);

    D = dinfo->D1;
    DK = dinfo->D0;
    cond = sqrt(D / DK);
    factu = factoru(cond);
    dbg_printf3(1, "Selected discriminant D = %ld = %ld^2 * %ld.",
                D, cond, DK);

    hilb = polclass0(DK, INV_J, 0, db);
    norm_eqn_init(ne, D, cond);

    if (cond > 1)
      polmodular_db_add_levels(db, gel(factu, 1), INV_J);

    if (DEBUGLEVEL) {
      pari_printf("L0 = %lu, L1 = %lu\n", dinfo->L0, dinfo->L1);
      pari_printf("n1 = %lu, n2 = %lu, dl1 = %lu, dl2_0 = %lu, dl2_1 = %lu\n",
          dinfo->n1, dinfo->n2, dinfo->dl1, dinfo->dl2_0, dinfo->dl2_1);
    }

    j_powers = 0;
    if (J) {
      compute_derivs = !!compute_derivs;
      j_powers = Fp_powers(J, L + 1, Q);
    }

    btop = avma;
    for (i = 0; i < dinfo->nprimes; ++i) {
      pari_sp av = avma;
      ulong p = dinfo->primes[i];
      ulong t = dinfo->traces[i];
      GEN modpoly_modp;

      norm_eqn_update(ne, t, p, L);

      av = avma;
      modpoly_modp = polmodular_split_p_Flm(L, hilb, factu, ne, *db, dinfo);
      if (J) {
        modpoly_modp = eval_modpoly_modp(modpoly_modp, j_powers, ne, compute_derivs);
        modpoly_modp = gerepileupto(av, modpoly_modp);
      }
      (void) ZM_incremental_CRT(&modpoly, modpoly_modp, &P, p);

      if (gc_needed(btop, 2))
        gerepileall(btop, 2, &modpoly, &P);
    }
    modpoly_disc_info_clear(dinfo);
    gerepileall(zztop, 2, &modpoly, &P);
  }

  if (J)
    return gerepileupto(ltop, FpM_red(modpoly, Q));
  return gerepileupto(ltop, modpoly);
}


GEN
polmodular_ZM(long L, long inv)
{
  GEN db, Phi;

  if (L < 2)
    pari_err_DOMAIN("polmodular_ZM", "L", "<", gen_2, stoi(L));

  /* TODO: Handle non-prime L.  This is Algorithm 1.1 and Corollary
   * 3.4 in Sutherland, "Class polynomials for nonholomorphic modular
   * functions". */
  if ( ! uisprime(L))
    pari_err_IMPL("composite level");

  db = polmodular_db_init(inv);
  Phi = polmodular0_ZM(L, inv, 0, 0, 0, &db);
  polmodular_db_clear(db);

  return Phi;
}


GEN
polmodular_ZXX(long L, long inv, long vx, long vy)
{
  pari_sp av = avma;
  GEN phi = polmodular_ZM(L, inv);

  if (vx < 0) vx = 0;
  if (vy < 0) vy = 1;
  if (varncmp(vx, vy) >= 0)
    pari_err_PRIORITY("polmodular_ZXX", pol_x(vx), "<=", vy);

  return gerepilecopy(av, RgM_to_RgXX(phi, vx, vy));
}

INLINE GEN
FpV_deriv(GEN v, long deg, GEN P)
{
  long i, ln = lg(v);
  GEN dv = cgetg(ln, t_VEC);
  for (i = ln - 1; i > 1; --i, --deg)
    gel(dv, i) = Fp_mulu(gel(v, i - 1), deg, P);
  gel(dv, 1) = gen_0;
  return dv;
}

GEN
Fp_polmodular_evalx(
  long L, long inv, GEN J, GEN P, long v, int compute_derivs)
{
  pari_sp av = avma;
  GEN db, phi;

  if (L <= MAX_INTERNAL_MODPOLY_LEVEL) {
    GEN tmp;
    GEN phi = RgM_to_FpM(polmodular_ZM(L, inv), P);
    GEN j_powers = Fp_powers(J, L + 1, P);
    GEN modpol = RgV_to_RgX(FpM_FpC_mul(phi, j_powers, P), v);
    if (compute_derivs) {
      tmp = cgetg(4, t_VEC);
      gel(tmp, 1) = modpol;
      j_powers = FpV_deriv(j_powers, L + 1, P);
      gel(tmp, 2) = RgV_to_RgX(FpM_FpC_mul(phi, j_powers, P), v);
      j_powers = FpV_deriv(j_powers, L + 1, P);
      gel(tmp, 3) = RgV_to_RgX(FpM_FpC_mul(phi, j_powers, P), v);
    } else {
      tmp = modpol;
    }
    return gerepilecopy(av, tmp);
  }

  db = polmodular_db_init(inv);
  phi = polmodular0_ZM(L, inv, J, P, compute_derivs, &db);
  phi = RgM_to_RgXV(phi, v);
  polmodular_db_clear(db);
  return gerepilecopy(av, compute_derivs ? phi : gel(phi, 1));
}

GEN
polmodular(long L, long inv, GEN x, long v, long compute_derivs)
{
  pari_sp av = avma;
  long tx;
  GEN J = NULL, P = NULL, res = NULL, one = NULL;

  if ( ! x || gequalX(x)) {
    long xv = 0;
    if (x)
      xv = varn(x);
    if (compute_derivs)
      pari_err_FLAG("polmodular");
    return polmodular_ZXX(L, inv, xv, v);
  }

  tx = typ(x);
  if (tx == t_INTMOD) {
    J = gel(x, 2);
    P = gel(x, 1);
    one = mkintmod(gen_1, P);
  } else if (tx == t_FFELT) {
    J = FF_to_FpXQ_i(x);
    if (degpol(J) > 0)
      pari_err_DOMAIN("polmodular", "x", "not in prime subfield ", gen_0, x);
    J = constant_term(J);
    P = FF_p_i(x);
    one = p_to_FF(P, 0);
  } else {
    pari_err_TYPE("polmodular", x);
  }

  if (v < 0) v = 1;
  res = Fp_polmodular_evalx(L, inv, J, P, v, compute_derivs);
  res = gmul(res, one);
  return gerepileupto(av, res);
}

/**
 * SECTION: Modular polynomials of level <= MAX_INTERNAL_MODPOLY_LEVEL.
 */

/*
 * These functions return a vector of unique coefficients of classical
 * modular polynomials \Phi_L(X, Y) of small level L.  The number of
 * such coefficients is (L + 1)(L + 2)/2 since \Phi is symmetric.  The
 * i(i+1)/2-th through i(i+3)/2-th entries of the vector are the
 * coefficients of the coefficient of X^i considered as a polynomial
 * in Y (FIXME: this is not exactly correct).  Note that we omit the
 * (common) coefficient of X^{L + 1} and Y^{L + 1} since it is always 1.
 *
 * Use GEN ZV_to_Flv(GEN v, ulong p) to reduce the polynomial modulo p.
 */


/*
 *  Phi2, the modular polynomial of level 2:
 *
 *  X^3
 *  + X^2 * (-Y^2 + 1488*Y - 162000)
 *  + X * (1488*Y^2 + 40773375*Y + 8748000000)
 *  + Y^3 - 162000*Y^2 + 8748000000*Y - 157464000000000
 *
 *  [[3, 0, 1],
 *   [2, 2, -1],
 *   [2, 1, 1488],
 *   [2, 0, -162000],
 *   [1, 1, 40773375],
 *   [1, 0, 8748000000],
 *   [0, 0, -157464000000000]],
 */

static GEN
phi2_ZV(void)
{
  GEN phi2 = cgetg(7, t_VEC);
  gel(phi2, 1) = uu32toi(36662, 1908994048);
  setsigne(gel(phi2, 1), -1);
  gel(phi2, 2) = uu32toi(2, 158065408);
  gel(phi2, 3) = stoi(40773375);
  gel(phi2, 4) = stoi(-162000);
  gel(phi2, 5) = stoi(1488);
  gel(phi2, 6) = gen_m1;
  return phi2;
}


/*
 * L = 3
 *
 * [4, 0, 1],
 * [3, 3, -1],
 * [3, 2, 2232],
 * [3, 1, -1069956],
 * [3, 0, 36864000],
 * [2, 2, 2587918086],
 * [2, 1, 8900222976000],
 * [2, 0, 452984832000000],
 * [1, 1, -770845966336000000],
 * [1, 0, 1855425871872000000000]
 * [0, 0, 0]
 *
 * X^4
 * + X^3 (-Y^3 + 2232*Y^2 - 1069956*Y + 36864000)
 * + X^2 (2232*Y^3 + 2587918086*Y^2 + 8900222976000*Y + 452984832000000)
 * + X (-1069956*Y^3 + 8900222976000*Y^2 - 770845966336000000*Y + 1855425871872000000000)
 * + Y^4 + 36864000*Y^3 + 452984832000000*Y^2 + 1855425871872000000000*Y
 *
 * 1855425871872000000000 == 2^32 * (100 * 2^32 + 2503270400)
 */
static GEN
phi3_ZV(void)
{
  GEN phi3 = cgetg(11, t_VEC);
  pari_sp av = avma;
  gel(phi3, 1) = gen_0;
  gel(phi3, 2) = gerepileupto(av, shifti(uu32toi(100, 2503270400UL), 32));
  gel(phi3, 3) = uu32toi(179476562, 2147483648UL);
  setsigne(gel(phi3, 3), -1);
  gel(phi3, 4) = uu32toi(105468, 3221225472UL);
  gel(phi3, 5) = uu32toi(2072, 1050738688);
  gel(phi3, 6) = utoi(2587918086UL);
  gel(phi3, 7) = stoi(36864000);
  gel(phi3, 8) = stoi(-1069956);
  gel(phi3, 9) = stoi(2232);
  gel(phi3, 10) = gen_m1;
  return phi3;
}


static GEN
phi5_ZV(void)
{
  GEN phi5 = cgetg(22, t_VEC);
  gel(phi5, 1) = mkintn(5, 0x18c2cc9cUL, 0x484382b2UL, 0xdc000000UL, 0x0UL, 0x0UL);
  gel(phi5, 2) = mkintn(5, 0x2638fUL, 0x2ff02690UL, 0x68026000UL, 0x0UL, 0x0UL);
  gel(phi5, 3) = mkintn(5, 0x308UL, 0xac9d9a4UL, 0xe0fdab12UL, 0xc0000000UL, 0x0UL);
  setsigne(gel(phi5, 3), -1);
  gel(phi5, 4) = mkintn(5, 0x13UL, 0xaae09f9dUL, 0x1b5ef872UL, 0x30000000UL, 0x0UL);
  gel(phi5, 5) = mkintn(4, 0x1b802fa9UL, 0x77ba0653UL, 0xd2f78000UL, 0x0UL);
  gel(phi5, 6) = mkintn(4, 0xfbfdUL, 0x278e4756UL, 0xdf08a7c4UL, 0x40000000UL);
  gel(phi5, 7) = mkintn(4, 0x35f922UL, 0x62ccea6fUL, 0x153d0000UL, 0x0UL);
  gel(phi5, 8) = mkintn(4, 0x97dUL, 0x29203fafUL, 0xc3036909UL, 0x80000000UL);
  setsigne(gel(phi5, 8), -1);
  gel(phi5, 9) = mkintn(3, 0x56e9e892UL, 0xd7781867UL, 0xf2ea0000UL);
  gel(phi5, 10) = mkintn(3, 0x5d6dUL, 0xe0a58f4eUL, 0x9ee68c14UL);
  setsigne(gel(phi5, 10), -1);
  gel(phi5, 11) = mkintn(3, 0x1100dUL, 0x85cea769UL, 0x40000000UL);
  gel(phi5, 12) = mkintn(3, 0x1b38UL, 0x43cf461fUL, 0x3a900000UL);
  gel(phi5, 13) = mkintn(3, 0x14UL, 0xc45a616eUL, 0x4801680fUL);
  gel(phi5, 14) = uu32toi(0x17f4350UL, 0x493ca3e0UL);
  gel(phi5, 15) = uu32toi(0x183UL, 0xe54ce1f8UL);
  gel(phi5, 16) = uu32toi(0x1c9UL, 0x18860000UL);
  gel(phi5, 17) = uu32toi(0x39UL, 0x6f7a2206UL);
  setsigne(gel(phi5, 17), -1);
  gel(phi5, 18) = stoi(2028551200);
  gel(phi5, 19) = stoi(-4550940);
  gel(phi5, 20) = stoi(3720);
  gel(phi5, 21) = gen_m1;
  return phi5;
}


static GEN
phi7_ZV(void)
{
  GEN phi7 = cgetg(37, t_VEC);
  gel(phi7, 1) = gen_0;
  gel(phi7, 2) = gen_0;
  gel(phi7, 3) = mkintn(7, 0xb98ef8aUL, 0x5da89820UL, 0x27fcaa10UL, 0xc337ec73UL, 0xe8000000UL, 0x0UL, 0x0UL);
  gel(phi7, 4) = mkintn(7, 0xde8a58bUL, 0xfbf60e2aUL, 0x25371391UL, 0x6b054e99UL, 0x54000000UL, 0x0UL, 0x0UL);
  gel(phi7, 5) = mkintn(7, 0x209d2UL, 0xd2dd3b42UL, 0xf208c229UL, 0xd3f6cd61UL, 0x5aa81000UL, 0x0UL, 0x0UL);
  setsigne(gel(phi7, 5), -1);
  gel(phi7, 6) = mkintn(7, 0x7UL, 0x6f2fd980UL, 0x822116beUL, 0x3dd5c31aUL, 0xc177b28aUL, 0x20000000UL, 0x0UL);
  setsigne(gel(phi7, 6), -1);
  gel(phi7, 7) = mkintn(7, 0x864UL, 0x1e548f80UL, 0x799513d5UL, 0xbd1bf6b2UL, 0xc0855000UL, 0x0UL, 0x0UL);
  gel(phi7, 8) = mkintn(7, 0x14UL, 0xa9082853UL, 0xf7daac9fUL, 0xd3ae375aUL, 0xb11a1708UL, 0xa0000000UL, 0x0UL);
  setsigne(gel(phi7, 8), -1);
  gel(phi7, 9) = mkintn(6, 0x2f287d2UL, 0xa017bd69UL, 0x4c5eb85aUL, 0xa496f0f2UL, 0x68dac000UL, 0x0UL);
  gel(phi7, 10) = mkintn(6, 0xe6dUL, 0x2818206dUL, 0x99adaa70UL, 0x1e05f921UL, 0x26c36d89UL, 0x80000000UL);
  setsigne(gel(phi7, 10), -1);
  gel(phi7, 11) = mkintn(6, 0x1affb90UL, 0x75076431UL, 0x92c2d298UL, 0x18ed8fe9UL, 0x70000000UL, 0x0UL);
  gel(phi7, 12) = mkintn(6, 0x5c6d2UL, 0xc60306c0UL, 0xd36aaa58UL, 0x1dc09f98UL, 0xccac000UL, 0x0UL);
  gel(phi7, 13) = mkintn(6, 0xd3UL, 0x3bee42d3UL, 0x193e211UL, 0x575981bcUL, 0xa77b12beUL, 0x80000000UL);
  gel(phi7, 14) = mkintn(5, 0x325e879UL, 0xcc292d75UL, 0x6086beceUL, 0x8c18673aUL, 0x993d0000UL);
  gel(phi7, 15) = mkintn(5, 0x102UL, 0xb7de9305UL, 0x26c5fde5UL, 0x122a579eUL, 0x7bad0c46UL);
  gel(phi7, 16) = mkintn(6, 0x1cUL, 0xf4fc37ccUL, 0xb61bee0cUL, 0x1aa43057UL, 0x85e38000UL, 0x0UL);
  gel(phi7, 17) = mkintn(5, 0x7209872UL, 0xa810ac3cUL, 0xaf82d027UL, 0x19b659f6UL, 0x0UL);
  setsigne(gel(phi7, 17), -1);
  gel(phi7, 18) = mkintn(5, 0x815eUL, 0xfad28592UL, 0xf33facf6UL, 0x10060813UL, 0x25580000UL);
  gel(phi7, 19) = mkintn(5, 0x2UL, 0xa6529211UL, 0xea123ef6UL, 0x7ad394d2UL, 0xabe49138UL);
  setsigne(gel(phi7, 19), -1);
  gel(phi7, 20) = mkintn(4, 0x2b58cUL, 0x1cbcbb65UL, 0x2ce001cfUL, 0x279429e0UL);
  gel(phi7, 21) = mkintn(3, 0x3b2214c4UL, 0xf2b5e5fbUL, 0x1f81b4ecUL);
  setsigne(gel(phi7, 21), -1);
  gel(phi7, 22) = mkintn(4, 0xb3a0UL, 0x57dd5903UL, 0x23f93a5cUL, 0xc0000000UL);
  gel(phi7, 23) = mkintn(4, 0x332eUL, 0x3435e075UL, 0xaa2299d4UL, 0x3a1e0000UL);
  gel(phi7, 24) = mkintn(4, 0x86UL, 0xddc49282UL, 0xb81e3f32UL, 0xb5d52a1cUL);
  gel(phi7, 25) = mkintn(3, 0x341ab0c9UL, 0x2a5aafc0UL, 0x5c470530UL);
  gel(phi7, 26) = mkintn(3, 0x3b0a4UL, 0x2ced66eaUL, 0x97d5e888UL);
  gel(phi7, 27) = mkintn(3, 0x9UL, 0x999bc197UL, 0x601617f0UL);
  gel(phi7, 28) = uu32toi(0x11c4eUL, 0x9c431839UL);
  gel(phi7, 29) = uu32toi(0x1736b97UL, 0xef4d0000UL);
  gel(phi7, 30) = uu32toi(0x7c5237UL, 0xf1971f08UL);
  setsigne(gel(phi7, 30), -1);
  gel(phi7, 31) = uu32toi(0x28efdUL, 0x46d450f0UL);
  gel(phi7, 32) = uu32toi(0x3b5UL, 0xe122f592UL);
  setsigne(gel(phi7, 32), -1);
  gel(phi7, 33) = uu32toi(0x2UL, 0x32877ba0UL);
  gel(phi7, 34) = stoi(-10246068);
  gel(phi7, 35) = stoi(5208);
  gel(phi7, 36) = gen_m1;
  return phi7;
}

/**
 * SECTION: Select discriminant for given modpoly level.
 */

/* require an ell1, useful for multi-threading */
#define MODPOLY_USE_ELL1    1
/* no bound on ell1 other than the fixed bound MAX_ELL1 - needed to
 * handle small ell for certain invariants (but not for j) */
#define MODPOLY_NO_MAX_ELL1 2
/* don't use any auxilliary primes - needed to handle small ell for
 * certain invariants (but not for j) */
#define MODPOLY_NO_AUX_ELL  4

INLINE double
modpoly_height_bound(long ell, long inv)
{
  double nbits, nbits2;
  double c;
  int hf;

  /* heuristic estimate, this is not the proven bound! */
/*      if ( inv && inv != 2 ) {
        if ( ell > 100 ) { nbits = 6*ell*log2(ell) + 17.3*ell; } else { nbits = 6*ell*log2(ell) + 18*ell; }
        //      nbits = 6*(ell+1)*(log2(ell)+3.0);
        nbits = nbits/inv_height_factor(inv) + 150.0;
        info_printf("Using heuristic height bound\n");
        } else {*/
  /* proven bound (in bits), derived from: 6l*log(l)+16*l+13*sqrt(l)*log(l) */
  nbits = 6.0*ell*log2(ell)+23.0831207*ell+8.0*sqrt(ell)*log2(ell);
  /* alternative proven bound (in bits), derived from: 6l*log(l)+17*l */
  nbits2 = 6.0*ell*log2(ell)+24.525815695*ell;
  if ( nbits2 < nbits ) nbits = nbits2;
  hf = inv_height_factor(inv);
  if (hf > 1.0) {
    /*
   *** Important *** when dividing by the height factor, we only want to reduce terms related
   to the bound on j (the roots of Phi_l(X,y)), not terms arising from binomial coefficients.
   These arise in lemmas 2 and 3 of the height bound paper, terms of (log 2)*ell and 2.085*(ell+1)
   which we convert here to binary logs.
    */
    /* this is a massive overestimate, if you care about speed,
     * determine a good height bound empirically as done for INV_F
     * below */
    nbits2 = nbits - 4.01*ell -3.0;
    nbits = nbits2/hf + 4.01*ell + 3.0;
/*             nbits = (nbits-ell)/hf + ell;           // heuristic bound */
  }

  if (inv == INV_F) {
    if (ell < 30) c = 45;
    else if (ell < 100) c = 36;
    else if (ell < 300) c = 32;
    else if (ell < 600) c = 26;
    else if (ell < 1200) c = 24;
    else if (ell < 2400) c = 22;
    else c = 20;
    nbits = (6.0*ell*log2(ell) + c*ell)/hf;
  }

  return nbits;
}

/* small enough so we can write the factorization of a smooth in a BIL
 * bit integer */
#define SMOOTH_PRIMES  ((BITS_IN_LONG >> 1) - 1)

#define MAX_ELL1      255
#define AUX_ELLS      6   /* maximum number of auxilliary primes to test */

typedef struct {
  ulong m;
  int D, h;
} D_entry;

static long sc_primes[32] = {
  0, 2, 3, 5, 7, 11, 13, 17, 19 , 23, 29, 31, 37,
  41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
  97, 101, 103, 107, 109, 113, 127
};

/* returns a form that generates the classes of norm p^2 in cl(p^2D)
 * (i.e. one with order p-1), where p is an odd prime that splits in D
 * and does not divide its conductor (but this is not verified) */
INLINE GEN
qform_primeform2(long p, long D)
{
  pari_sp ltop = avma, av;
  GEN M;
  long a, b, c;
  register long k;

  M = factor_pn_1(stoi(p), 1);
  av = avma;
  for (k = D & 1; k <= p; k += 2) {
    GEN Q;
    long ord;
    c = (k * k - D) / 4;
    if ( !(c % p))
      continue;
    a = p * p;
    b = k * p;
    Q = redimag(mkqfis(a, b, c));
    /* FIXME: How do we know that Q has order dividing p - 1? If we
     * don't, then the call to gen_order should be replaced with a
     * call to something with fastorder semantics (i.e. return 0 if
     * ord(Q) \ndiv M). */
    ord = itos(gen_order(Q, M, 0, &grp));
    if (ord == p - 1) {
      /* FIXME: This check that gen_order returned the correct result
       * should be removed when gen_order is replaced with something
       * with fastorder semantics. */
      GEN tst = gpowgs(Q, p - 1);
      if (clgp_equal1(tst))
        break;
    }
    avma = av;
  }
  avma = ltop;
  if (k > p)
    return NULL;
  return mkqfis(a, b, c);
}

#undef dbg_printf
/* #define dbg_printf pari_printf*/

static void dbg_printf(char *x, ...) {
  va_list ap;
  va_start(ap, x);
  if (DEBUGLEVEL > 2) {
    pari_vprintf(x, ap);
  }
  va_end(ap);
}

#define info_printf dbg_printf

#define divides(a,b) (!((b) % (a)))

/* This gets around the fact that gen_PH_log returns garbage if g
 * doesn't have order n. */
INLINE GEN
discrete_log(GEN a, GEN g, long n, long D)
{
  pari_sp av = avma;
  GEN X = gen_PH_log(a, g, stoi(n), &D, &grp);
  if (lg(X) == 1 || gequal(powgi(g, X), redimag(a)))
    return gerepileupto(av, X);
  avma = av;
  return cgetg(1, t_VEC);
}

static long
select_L0(long L, int inv, long initial_L0)
{
  int inv_N;
  long L0 = unextprime(initial_L0 + 1);

  inv_N = inv_level(inv);
  if (divides(L, inv_N)) {
    pari_err(e_MISC, "L=%ld divides the level N=%d of invariant %d\n",
             L, inv_N, inv);
  }

  /* inv_level(INV_F3) = 2, but L0=3 does not work properly for
   * INV_F3, so pick ell0 = 5. */
  if (inv == INV_F3)
    return 5;

  /* I've no idea why 5 doesn't work for 19 and 29, nor why 7 and 11
   * don't work for 19 either. */
  if (inv == INV_F) {
    if (L == 19)
      return 13;
    else if (L == 29)
      return 7;
    return 5;
  }

  /* L0 is the smallest small prime different from ell that doesn't divide inv_N. */
  for ( ; L0 == L || divides(L0, inv_N); L0 = unextprime(L0 + 1))
    ;
  return L0;
}

static int
modpoly_pickD(
  modpoly_disc_info Ds[MODPOLY_MAX_DCNT], long ell, int inv, long ell0, long minbits, int flags,
  D_entry *tab, long tablen)
{
  pari_sp ltop = avma, btop, av;
  GEN Q;
  D_entry D0_entry;
  modpoly_disc_info Dinfo;
  pari_timer T;
  long p, q, ell1, ell2, aux_ell, aux_dl2, aux_elli[AUX_ELLS+1], D0_aux_ells[AUX_ELLS+1];
  long tmp, inv_p1, inv_p2;
  int inv_N, inv_deg, max_ell1, deg, use_ell1, twofactor, pfilter, Dcnt, pcnt;
  int how_many_D0s = 0;
  double D0_bits, p_bits, ell_bits;
  ulong *primes, *Dprimes, *Dtraces;
  long D0, D1, D2, m, h0, h1, h2, n0, n1, n2, dl1, dl2[2], d, cost, enum_cost, H_cost, best_cost, totbits, ell0_root_step_cost;
  register long i, j, k;

  if ( !(ell & 1))
    pari_err(e_MISC, "ell=%ld must be an odd prime!\n", ell);

  timer_start(&T);
  d = inv_sparse_factor(inv);
  /*d = ui_ceil_ratio(ell + 1, d) + 1; */
  tmp = (ell + 1) / d;
  d = ((tmp * d < (ell + 1)) ? tmp + 1 : tmp);
  d += 1;
  inv_N = inv_level(inv);
  inv_deg = inv_degree(&inv_p1, &inv_p2, inv);
  pfilter = inv_pfilter(inv);

  /* Now set level to 0 unless we will need to compute N-isogenies */
  if (DEBUGLEVEL > 0) {
    pari_printf("Using ell0=%ld for ell=%ld, d=%ld, inv_N=%d, inv_deg=%d\n",
        ell0, ell, d, inv_N, inv_deg);
  }

  /* Set largest acceptable ell1. */
  max_ell1 = MAX_ELL1;
/*  if ( !(flags & MODPOLY_NO_MAX_ELL1) && !(flags & MODPOLY_USE_ELL1) && max_ell1 > ell/2+2 ) */
    max_ell1 = ell/2+2;    /* for ell=11 we need ell1=7 for j */

  /* We use ell1 if (L0|L) == 1 or if we are forced to by flags. */
  use_ell1 = (kross(ell0,ell) > 0 || (flags & MODPOLY_USE_ELL1));

  /* make a list of candidate auxilliary primes that will be used to
   * accelerate enumeration of ell0-isogeny cycles */
  if ( !(flags & MODPOLY_NO_AUX_ELL)) {
    for (i = 1, k = 0; i <= SMOOTH_PRIMES && k < AUX_ELLS; i++) {
      p = sc_primes[i];
      if (p <= ell0 || p == ell)
        continue;
      if ( ! (inv_N%p))
        continue;
      if (p > MAX_ELL1)
        break;
      aux_elli[k++] = i;
      dbg_printf("aux_ell[%ld]=%ld\n", k, p);
      aux_elli[k] = 0;
    }
  } else {
    aux_elli[0] = 0;
    /*out_printf ("aux ell disabled\n"); */
  }

  Dcnt = 0;
  best_cost = 0;
  ell_bits = log2(ell);
  dbg_printf("use_ell1=%d\n", use_ell1);
  dbg_printf("minbits = %ld\n", minbits);

  /*
   * FIXME FIXME FIXME:
   */
  /*ell0_root_step_cost = poly_root_step_cost(ell0,(ell0==2?1:0),(ell/2)*(ell/2)*(ell/2)*(ell/2),inv); */
  ell0_root_step_cost = 1;

  dbg_printf("poly_root_step_cost(%ld,%d,%ld,%d)=%ld\n",
             ell0,(ell0==2?1:0),(ell/2)*(ell/2)*(ell/2)*(ell/2),inv,ell0_root_step_cost);
  totbits = 0;

  /* Iterate over the fundamental discriminants for ell0 */
  while (how_many_D0s < tablen) {
    D0_entry = tab[how_many_D0s];
    how_many_D0s++;
    /* extract D0 from D0_entry */
    /*D0 = - (long)(D0_entry.Dh>>H_BITS); */
    D0 = D0_entry.D;

    if ( ! inv_good_discriminant(D0, inv))
      continue;
    /* extract class poly degree from D0_entry */
    /*deg = (long)(D0_entry.Dh & MAX_H); */
    deg = D0_entry.h;

    /* compute class number */
    h0 = ((D0_entry.m & 2) ? 2*deg : deg);
    dbg_printf ("D0=%ld\n", D0);

    /* don't allow either inv_p1 or inv_p2 to ramify */
    if (kross(D0, ell) < 1
        || (inv_p1 > 1 && kross(D0, inv_p1) < 1)
        || (inv_p2 > 1 && kross(D0, inv_p2) < 1)) {
      dbg_printf ("Bad D0=%ld due to non-split ell or ramified level\n", D0);
      continue;
    }

    /* (D0_entry.m & 1) is 1 if ord(ell0) < h0, is 0 if ord(ell0) == h0.
     * Hence (D0_entry.m & 1) + 1 is 2 if ord(ell0) < h0 (hence ==
     * h0/2) and is 1 if ord(ell0) == h0.  Hence n0 = ord(ell0). */
    n0 = h0/((D0_entry.m & 1) + 1);

    /* Look for ell1: for each smooth prime p */
    for (i = 1 ; i <= SMOOTH_PRIMES; i++) {
      /* If 1 + (D0 | p) == 1, i.e. if (D0 | p) == 0, i.e. if p | D0. */
      if (((D0_entry.m >> (2*i)) & 3) == 1) {
        /* set ell1 = p if it's not ell0, it's less than the maximum,
         * it doesn't divide inv_N, and (L1 | L) == -1. */
        /* XXX: Why do we want (L1 | L) == -1?  Presumably so (L^2 v^2 D0 | L1) == -1? */
        ell1 = sc_primes[i];
        if (ell1 != ell0 && ell1 <= max_ell1 && (inv_N % ell1) && kross(ell1, ell) < 0)
          break;
      }
    }
    /* Didn't find suitable ell1... */
    if (i > SMOOTH_PRIMES) {
      if (n0 < h0 || use_ell1) {
        /* ...though we needed one. */
        dbg_printf ("Bad D0=%ld because there is no good ell1\n", D0);
        continue;
      }
      ell1 = 0;
    }
    dbg_printf ("Good D0=%ld with ell1=%ld, n0=%ld, h0=%ld, d=%ld\n", D0, ell1, n0, h0, d);

    /* We're finished if we have sufficiently many discriminants that satisfy
     * the cost requirement */
    if (totbits > minbits && best_cost && h0*(ell-1) > 3*best_cost)
      break;

    D0_bits = log2(-D0);
    /* If L^2 D0 is too big to fit in a BIL bit integer, skip D0. */
    if (D0_bits + 2 * ell_bits > (BITS_IN_LONG - 1))
      continue;

    /* XXX: Is m ord(ell0)?  I though n0 was!  Maybe it's the order of
     * ell0 in L^2 D0? */
    /*m = qform_primeform_exp_fastorder(ell0, n0, ell*ell*D0, n0*(ell-1)); */
    av = avma;
    Q = gpowgs(primeform_u(stoi(ell * ell * D0), ell0), n0);
    m = itos(gen_order(Q, Z_factor(stoi(n0 * (ell - 1))), 0, &grp));
    avma = av;
    if ( m < (ell-1)/2 ) {
      dbg_printf ("Bad D0=%ld because %ld is less than (ell-1)/2=%ld\n", D0, m, (ell-1)/2);
      continue;
    }

    /*
     * FIXME FIXME FIXME
     */
    /* empircally, we get better results by overweighting this cost? */
    /*H_cost = poly_split_root_costs_48[deg] / ell0_root_step_cost; */
    H_cost = deg;

    /* If the degree is even, we calculate the square root and so the H_cost is halved. */
    if ( !(deg & 1))
      H_cost >>= 1;
    /* remove inert primes from list of auxilliary candidates */
    for (i = 0, j = 0; aux_elli[i]; i++) {
      if ((D0_entry.m >> (2*aux_elli[i])) & 3)
        D0_aux_ells[j++] = sc_primes[aux_elli[i]];
    }
    D0_aux_ells[j] = 0;

    /* 7 = 2^3 - 1 = 0b111, so D0 & 7 == D0 (mod 8).
     * 0xc = 0b1100, so D0_entry.m & 0xc == 1 + (D0 | 2).
     * Altogether, we get:
     * if D0 = 5 (mod 8), then
     *   if (D0 | 2) == -1, twofactor = 3
     *   otherwise (i.e. (D0 | 2) == 0 or 1), twofactor = 1
     * otherwise
     *   twofactor is 0 */
    if ((D0 & 7) == 5)
      twofactor = ((D0_entry.m & 0xc) ? 1 : 3);
    else
      twofactor = 0;

    btop = avma;
    /* For each small prime... */
    for ( i = 0 ; i <= SMOOTH_PRIMES ; i++ ) {
      avma = btop;
      /* i = 0 corresponds to 1, which we do not want to skip! (i.e. DK = D) */
      if (i) {
        if (inv_odd_conductor(inv) && i == 1)
          continue;
        p = sc_primes[i];
        if (p == ell0 || p == ell1 || p == ell || p == inv_p1 || p == inv_p2)
          continue;
        p_bits = log2(p);
        /* h1 is the class number of D1 = q^2 D0, where q = p^j (j defined in the loop below) */
        h1 = h0 * (p - ((D0_entry.m >> (2*i)) & 0x3) + 1);
        /* q is the smallest power of p such that h1 >= d ~ "ell + 1". */
        for (j = 1, q = p; h1 < d; j++, q *= p, h1 *= p)
          ;
        D1 = q * q * D0;
        /* can't have D1 = 0 mod 16 and hope to get any primes congruent to 3 mod 4 */
        if ((pfilter & IQ_FILTER_1MOD4) && !(D1 & 0xF))
          continue;
      } else {
        /* i = 0, corresponds to "p = 1". */
        h1 = h0;
        D1 = D0;
        p = q = j = 1;
        p_bits = 0;
      }
      /* include a factor of 4 if D1 is 5 mod 8 */
      /* XXX: No idea why he does this. */
      if (twofactor && (q & 1)) {
        if (inv_odd_conductor(inv))
          continue;
        D1 *= 4;
        h1 *= twofactor;
      }
      /* heuristic early abort -- we may miss some good D1's, but this saves a *lot* of time */
      if (totbits > minbits && best_cost && h1*(ell-1) > 2.2*best_cost)
        continue;

      /* log2(D0 * (p^j)^2 * L^2 * twofactor) > (BIL - 1) -- i.e. params too big. */
      if (D0_bits + 2*j*p_bits + 2*ell_bits + (twofactor && (q & 1) ? 2.0 : 0.0) > (BITS_IN_LONG - 1))
        continue;

      /*n1 = n0*qform_primeform_exp_fastorder (ell0,n0,D1,h1); */
      av = avma;
      Q = gpowgs(primeform_u(stoi(D1), ell0), n0);
      n1 = n0 * itos(gen_order(Q, Z_factor(stoi(h1)), 0, &grp));
      avma = av;

      if ( ! n1)
        pari_err(e_MISC, "fastorder failed for D1=%ld, ell0=%ld, h1=%ld\n", D1, ell0, h1);
      if (n1 < d/2 || (!ell1 && n1 < d))  {
        dbg_printf ("Bad D1=%ld for D0=%ld, with n1=%ld, h1=%ld, ell1=%ld, "
                    "ell0 and ell1 don't span subgroup of size d in cl(D1)\n",
                    D1, D0, n1, h1, ell1);
        continue;
      }
      if (n1 < d && !(n1 & 1)) {
        int res;
        /* check whether ell1 is generated by ell0, using the fact that it has order 2 */
        /*qform_primeform_exp (&a1,&b1,&c1,ell0,n1/2,D1); */
        /*qform_primeform (&a2,&b2,&c2,ell1,D1,-1); */
        av = avma;
        Q = gpowgs(primeform_u(stoi(D1), ell0), n1 / 2);
        res = gequal(Q, redimag(primeform_u(stoi(D1), ell1)));
        avma = av;
        if (res) {
          dbg_printf("Bad D1=%ld for D0=%ld, with n1=%ld, h1=%ld, ell1=%ld, "
                     "ell1 generated by ell0 in cl(D1)\n", D1, D0, n1, h1, ell1);
          continue;
        }
      }
      if (n1 < h1) {
        GEN X, Q, R;
        /* for the moment, don't use ell1 to generate ell in cl(D) */
        /*dl1 = qform_primeform_discrete_log_ph(ell0,ell,n1,D1); */
        av = avma;
        Q = redimag(primeform_u(stoi(D1), ell0));
        R = redimag(primeform_u(stoi(D1), ell));
        X = discrete_log(R, Q, n1, D1);
        if (lg(X) == 1) {
          dbg_printf ("Bad D1=%ld for D0=%ld, with n1=%ld, h1=%ld, ell1=%ld, "
                      "ell0 doesn't generate ell in cl(D1)\n", D1, D0, n1, h1, ell1);
          continue;
        }
        dl1 = itos(X);
      } else {
        dl1 = -1;   /* fill it in later, no point in wasting the effort right now */
      }
      dbg_printf("Good D0=%ld, D1=%ld with q=%ld, ell1=%ld, n1=%ld, h1=%ld\n",
                 D0, D1, q, ell1, n1, h1);
      av = avma;
      if (inv_deg) {
        /* If an ideal of norm inv_deg is equivalent to an ideal of
         * norm ell0, we have an orientation ambiguity that we need to
         * avoid. Note that we need to check all the possibilities (up
         * to 8), but we can cheaply check inverses (so at most 2) */

        /*if ( ! qform_primeform(&a1, &b1, &c1, inv_p1, D1,-1)) */
        /*  pari_err(e_MISC, "Couldn't get primeform for p1=%d!\n", i,nv_p1); */
        GEN Q1 = primeform_u(stoi(D1), inv_p1), Q2 = 0, L0;
        if (inv_p2 > 1) {
          if (inv_p1 != inv_p2) {
            /*if ( ! qform_primeform(&a0, &b0, &c0, inv_p2,D1,-1) ) */
            /*  pari_err(e_MISC, "Couldn't get primeform for p2=%d!\n", inv_p2); */
            GEN P2 = primeform_u(stoi(D1), inv_p2);
            /*qform_square(&a2,&b2,&c2, a0,b0,c0,L); */
            GEN Q = gsqr(P2);
            /*qform_square(&a3,&b3,&c3, a1,b1,c1,L); */
            GEN R = gsqr(Q1);
            /* check that p1^2 != p2^{+/-2}, since this leads to
             * ambiguities when converting j's to f's */
            if (gequal(gel(Q, 1), gel(R, 1))
                && (gequal(gel(Q, 2), gel(R, 2))
                    || gequal(gel(Q, 2), gneg(gel(R, 2))))) {
              dbg_printf("Bad D=%ld, a^2=b^2 problem between inv_p1=%d and inv_p2=%d\n",
                         D1, inv_p1, inv_p2);
              continue;
            }
            /* generate both p1*p2 and p1*p2^{-1} */
            /*qform_compose (&a2,&b2,&c2,a1,b1,c1,a0,b0,c0,L); */
            Q2 = gmul(Q1, P2);
            /*qform_invert (&a0,&b0,&c0); */
            P2 = ginv(P2);
            /*qform_compose (&a1,&b1,&c1,a1,b1,c1,a0,b0,c0,L); */
            Q1 = gmul(Q1, P2);
          } else {
            Q1 = gsqr(Q1);
          }
        }
        /*qform_primeform(&a0,&b0,&c0,ell0,D1,-1); */
        /*qform_square (&a0,&b0,&c0,a0,b0,c0,L); */
        L0 = gsqr(primeform_u(stoi(D1), ell0));
        if (gequal(gel(L0, 1), gel(Q1, 1))) {
          dbg_printf("Bad D=%ld, a=b^{+/-2} problem between inv_N=%d and ell0=%ld\n",
                     D1, inv_N, ell0);
          continue;
        }
        if (inv_p2 && inv_p1 != inv_p2 && gequal(gel(L0, 1), gel(Q2, 1))) {
          dbg_printf("Bad D=%ld, a=b^{+/-2} problem between inv_N=%d and ell0=%ld\n",
                     D1, inv_N, ell0);
          continue;
        }
      }
      avma = av;

      D2 = ell * ell * D1;
      h2 = h1 * (ell-1);
      /*m = qform_primeform_exp_fastorder(ell0,n1,D2,h2); */
      av = avma;
      Q = gpowgs(primeform_u(stoi(D2), ell0), n1);
      m = itos(gen_order(Q, stoi(h2), 0, &grp));
      avma = av;
      n2 = n1 * m;
      if ( ! n2)
        pari_err(e_MISC, "fastorder failed for D2=%ld, ell0=%ld, h2=%ld\n", D2, ell0, h2);

      /* This restriction on m is not strictly necessary, but simplifies life in modpoly.c */
      if (m < (ell-1)/2 || (!ell1 && m < ell-1) ) {
        dbg_printf("Bad D2=%ld for D1=%ld, D0=%ld, with n2=%ld, h2=%ld, ell1=%ld, "
                   "order of ell0^n1 in cl(D2) is too small\n", D2, D1, D0, n2, h2, ell1);
        continue;
      }
      if (n2 < d/2*(ell-1) || ( !ell1 && n2 < d*(ell-1) ) ) {
        dbg_printf("Bad D2=%ld for D1=%ld, D0=%ld, with n2=%ld, h2=%ld, ell1=%ld, "
                   "ell0 and ell1 don't span subgroup of size d(ell-1) in cl(D2)\n",
                   D2, D1, D0, n2, h2, ell1);
        continue;
      }
      dl2[0] = n1;
      dl2[1] = 0;
      if (m < ell-1 || n2 < d*(ell-1)) {
        if (n2 < d*(ell-1) && !(n2 & 1)) {
          /* check whether ell1 is generated by ell0, using the fact that it has order 2 */
          /*qform_primeform_exp(&a1,&b1,&c1,ell0,n1/2,D2); */
          GEN Q1 = gpowgs(primeform_u(stoi(D2), ell0), n1 / 2);
          /*qform_primeform (&a2,&b2,&c2,ell1,D2,-1); */
          GEN Q2 = redimag(primeform_u(stoi(D2), ell1));
          if (gequal(Q1, Q2)) {
            dbg_printf("Bad D2=%ld for D1=%ld, D0=%ld, with n2=%ld, h2=%ld, ell1=%ld, "
                       "ell1 generated by ell0 in cl(D2)n", D2, D1, D0, n2, h2, ell1);
            continue;
          }
        }
        if (m < ell - 1) {
          GEN Q1 = qform_primeform2(ell, D1), Q2, X;
          /*if ( ! qform_primeform2(&a1,&b1,&c1,ell,D1) ) */
          if ( ! Q1)
            pari_err(e_MISC, "qform_primeform2 failed for ell=%ld D1=%ld\n", ell, D1);
          /*qform_primeform (&a2,&b2,&c2,ell1,D2,-1); */
          Q2 = primeform_u(stoi(D2), ell1);
          /*qform_compose(&a2,&b2,&c2,a1,b1,c1,a2,b2,c2,L);   // we know this element has order ell-1 */
          Q2 = gmul(Q1, Q2);
          /*qform_primeform (&a1,&b1,&c1,ell0,D2,-1); */
          Q1 = primeform_u(stoi(D2), ell0);
          k = ((n2 & 1) ? 2*n2 : n2)/(ell-1);
          /*qform_exp(&a1,&b1,&c1,a1,b1,c1,k,L); */
          Q1 = gpowgs(Q1, k);
          /*dl2[0] =  qform_discrete_log_ph(a1,b1,c1,a2,b2,c2,(ell-1),L); */
          X = discrete_log(Q2, Q1, ell - 1, D2);
          if (lg(X) == 1) {
            dbg_printf("Bad D2=%ld for D1=%ld, D0=%ld, with n2=%ld, h2=%ld, ell1=%ld, "
                       "form of norm ell^2 not generated by ell0 and ell1\n",
                       D2, D1, D0, n2, h2, ell1);
            continue;
          }
          dl2[0] = itos(X) * k;
          dl2[1] = 1;
        }
      } else {
        if (n1 >= d && ! use_ell1)
          ell1 = 0;  /* we don't need ell1 */
      }
      if ( ! ell1 && use_ell1) {
        dbg_printf ("not using D2=%ld for D1=%ld, D0=%ld, with n2=%ld, h2=%ld, ell1=%ld, "
                    "because we don't need ell1 but must use it\n",
                    D2, D1, D0, n2, h2, ell1);
        continue;
      }
      /* don't allow zero dl2[1] with ell1 for the moment, since
       * modpoly doesn't handle it - we may change this in the future */
      if (ell1 && ! dl2[1])
        continue;
      dbg_printf("Good D0=%ld, D1=%ld, D2=%ld with s=%ld^%ld, ell1=%ld, dl2=%ld, n2=%ld, h2=%ld\n",
                 D0, D1, D2, p, j, ell1, dl2[0], n2, h2);
      enum_cost = 0;
      aux_ell = aux_dl2 = 0;
      for (j = 0 ; (ell2 = D0_aux_ells[j]); j++) {
        GEN X, Q0, Q2;
        long cost_factor;
        avma = av;
        if (ell2 == p)
          continue;
        /*k = qform_primeform_discrete_log_ph(ell0, ell2, n2, D2); */
        Q0 = redimag(primeform_u(stoi(D2), ell0));
        Q2 = redimag(primeform_u(stoi(D2), ell2));
        X = discrete_log(Q2, Q0, n2, D2);
        if (lg(X) == 1)
          continue;
        k = itos(X);
        if (k > n2/2)
          k = n2 - k;
        /*
         * FIXME FIXME FIXME
         */
        /*cost_factor = poly_gcd_step_cost(ell0,ell2,-D2,inv) / ell0_root_step_cost; */
        cost_factor = 1;
        m = (k-1) + ((ell1 ? 2*n2 : n2) - k) * cost_factor;
        if ( ! enum_cost || m < enum_cost ) {
          enum_cost = m;
          aux_ell = ell2;
          aux_dl2 = k;
        }
      }
      avma = av;
      if ( ! enum_cost)
        enum_cost = (ell1 ? 2*n2 : n2);
      if (best_cost && H_cost + enum_cost > 2.2*best_cost)
        break;
      if (best_cost && H_cost + enum_cost >= 0.99*best_cost)
        continue;

      Dinfo.L = ell;
      Dinfo.D0 = D0;
      Dinfo.D1 = D1;
      Dinfo.L0 = ell0;
      Dinfo.L1 = ell1;
      Dinfo.n1 = n1;
      Dinfo.n2 = n2;
      Dinfo.dl1 = dl1;
      Dinfo.dl2_0 = dl2[0];
      Dinfo.dl2_1 = dl2[1];
      Dinfo.cost = H_cost + enum_cost;
      Dinfo.aux_ell = aux_ell;
      Dinfo.aux_dl2 = aux_dl2;
      Dinfo.inv = inv;

      if ( ! modpoly_pickD_primes (0, 0, 0, 0, 0, &Dinfo.bits, minbits, &Dinfo))
        continue;
      cost = enum_cost + H_cost;
      info_printf ("Best D2=%ld, D1=%ld, D0=%ld with s=%ld^%ld, ell1=%ld, "
                   "n1=%ld, n2=%ld, aux_ell=%ld, cost ratio %.2f, bits=%ld\n",
                   D2, D1, D0, p, j, ell1, n1, n2,
                   aux_ell, (double)cost/(d*(ell-1)), Dinfo.bits);
      /* Insert Dinfo into the Ds array.  Ds is sorted by ascending cost. */
      for (j = 0; j < Dcnt; j++)
        if (Dinfo.cost < Ds[j].cost)
          break;
      if (n2 > 100000000 && n2*(ell1 ? 2 : 1) > 1.2* (d*(ell-1)) ) {
        pari_printf ("Not using D1=%ld, D2=%ld for space reasons\n", D1, D2);
        continue;
      }
      if (j == Dcnt && Dcnt == MODPOLY_MAX_DCNT)
        continue;
      totbits += Dinfo.bits;
      if (Dcnt == MODPOLY_MAX_DCNT)
        totbits -= Ds[Dcnt-1].bits;
      if (n2 > 100000000)
        pari_printf ("totbits=%ld, minbits=%ld\n", totbits, minbits);
      if (Dcnt < MODPOLY_MAX_DCNT)
        Dcnt++;
      for (k = Dcnt - 1; k > j; k--)
        Ds[k] = Ds[k - 1];
      Ds[k] = Dinfo;
      if (totbits > minbits)
        best_cost = Ds[Dcnt-1].cost;
      else
        best_cost = 0;
      /* if we were able to use D1 with s = 1, there is no point in using any larger D1 for the same D0 */
      if ( ! i)
        break;
    } /* END FOR over small primes */
  } /* END WHILE over D0's */
  if (DEBUGLEVEL > 0) {
    pari_printf("  checked %d fundamental discriminants to find suitable "
                "discriminant (Dcnt = %ld)\n", how_many_D0s, Dcnt);
  }
  if ( ! Dcnt) {
    if (DEBUGLEVEL > 0)
      pari_printf("*** failed completely for ell=%ld *** \n", ell);
    return 0;
  }

  /* D1 is the discriminant with smallest absolute value among those we found */
  D1 = Ds[0].D1;
  for (i = 1; i < Dcnt; i++) {
    if (Ds[i].D1 > D1)
      D1 = Ds[i].D1;
  }

  /* n1 is now an upper bound on the number of primes we might get. */
  n1= ceil(minbits / (log2(ell*ell*(-D1))-2))+1;
  primes = pari_malloc(n1*sizeof(*primes));
  Dprimes = pari_malloc(n1*sizeof(*Dprimes));
  Dtraces = pari_malloc(n1*sizeof(*Dtraces));
  for (i = 0, totbits = 0, pcnt = 0; i < Dcnt && totbits < minbits; i++) {
    /*printf ("Picking primes for D=%ld (%d), %ld bits\n", Ds[i].D1, i, Ds[i].bits); */
    Ds[i].nprimes = modpoly_pickD_primes(Dprimes, Dtraces, n1, primes, pcnt,
                                         &Ds[i].bits, minbits-totbits, Ds+i);
    Ds[i].primes = pari_malloc(Ds[i].nprimes * sizeof(*Dprimes));
    memcpy(Ds[i].primes, Dprimes, Ds[i].nprimes * sizeof(*Dprimes));

    Ds[i].traces = pari_malloc(Ds[i].nprimes * sizeof(*Dtraces));
    memcpy(Ds[i].traces, Dtraces, Ds[i].nprimes * sizeof(*Dtraces));

    totbits += Ds[i].bits;
    pcnt += Ds[i].nprimes;

    if (totbits >= minbits || i == Dcnt - 1) {
      Dcnt = i + 1;
      break;
    }
    /* merge lists */
    for (j = pcnt - Ds[i].nprimes - 1, k = Ds[i].nprimes - 1, m = pcnt - 1; m >= 0; m--) {
      if (k >= 0) {
        if (j >= 0 && primes[j] > Dprimes[k])
          primes[m] = primes[j--];
        else
          primes[m] = Dprimes[k--];
      } else {
        primes[m] = primes[j--];
      }
    }
  }
  if (totbits < minbits) {
    if (DEBUGLEVEL > 0) {
      pari_printf("Only obtained %ld of %ld bits using %d discriminants\n",
                  totbits, minbits, Dcnt);
    }
    Dcnt = 0;
  }
  pari_free(primes);
  pari_free(Dprimes);
  pari_free(Dtraces);

  /* fill in any missing dl1's */
  for (i = 0 ; i < Dcnt; i++) {
    if (Ds[i].dl1 < 0) {
      /*dl1 = qform_primeform_discrete_log_ph (ell0, ell, Ds[i].n1, Ds[i].D1); */
      long D1i = Ds[i].D1;
      GEN Q = redimag(primeform_u(stoi(D1i), ell0));
      GEN X = discrete_log(redimag(primeform_u(stoi(D1i), ell)), Q, Ds[i].n1, D1i);
      if (lg(X) == 1)
        pari_err(e_MISC, "DL(ell0,ell) failed for D1=%ld with n1=%ld\n", D1i, Ds[i].n1);
      Ds[i].dl1 = itos(X);
    }
  }
  if (DEBUGLEVEL > 0) {
    if (Dcnt > 1) {
      pari_printf("Selected %d discriminants using %ld msecs\n", Dcnt, timer_delay(&T));
      for (i = 0 ; i < Dcnt ; i++) {
        /* FIXME: Reuse the calculation from the D_entry */
        GEN H = classno(stoi(Ds[i].D0));
        long h0 = itos(H);
        pari_printf ("    D0=%ld, h(D0)=%ld, D=%ld, ell0=%ld, ell1=%ld, "
            "aux_ell=%ld, aux_dl2=%ld, cost ratio=%.2f, enum ratio=%.2f,",
            Ds[i].D0, h0, Ds[i].D1, Ds[i].L0, Ds[i].L1,
            Ds[i].aux_ell, Ds[i].aux_dl2, (double)Ds[i].cost/(d*(ell-1)),
            (double)(Ds[i].n2*(Ds[i].L1 ? 2 : 1))/(d*(ell-1)));
        pari_printf (" %d primes, %ld bits\n", Ds[i].nprimes, Ds[i].bits);
      }
    } else {
      GEN H = classno(stoi(Ds[0].D0));
      long h0 = itos(H);
      pari_printf ("Picked D0=%ld, h(D0)=%ld, D=%ld, ell0=%ld, ell1=%ld\n"
          "     aux_ell=%ld, aux_dl2=%ld, cost ratio=%.2f, enum ratio=%.2f, %d primes, %ld bits\n",
          Ds[0].D0, h0, Ds[0].D1, Ds[0].L0, Ds[0].L1,
          Ds[0].aux_ell, Ds[0].aux_dl2, (double)Ds[0].cost/(d*(ell-1)),
          (double)(Ds[0].n2*(Ds[0].L1 ? 2 : 1))/(d*(ell-1)), Ds[0].nprimes, Ds[0].bits);
    }
  }
  avma = ltop;
  return Dcnt;
}


static int
modpoly_pickD_primes(
  ulong *primes, ulong *traces, int max, ulong *xprimes, int xcnt,
  long *totbits, long minbits, modpoly_disc_info *Dinfo)
{
  double bits;
  int m, n, vcnt, pfilter, one_prime, inv;
  long maxp, D;
  register ulong a1, a2, v, t, p, a1_start, a1_delta, ell0, ell1, ell, absD;
  /* FF_BITS = BITS_IN_LONG - NAIL_BITS (latter is 2 or 7) */
  ulong FF_BITS = BITS_IN_LONG - 2;

  D = Dinfo->D1;
  ell0 = Dinfo->L0;
  ell1 = Dinfo->L1;
  ell = Dinfo->L;
  inv = Dinfo->inv;

  absD = -D;

  /* make sure pfilter and D don't preclude the possibility of p=(t^2-v^2D)/4 being prime */
  pfilter = inv_pfilter(inv);
  if ((pfilter & IQ_FILTER_1MOD3) && ! (D % 3))
    return 0;
  if ((pfilter & IQ_FILTER_1MOD4) && ! (D & 0xF))
    return 0;

  /* Naively estimate the number of primes satisfying 4p=t^2-ell^2D
   * with t=2 mod ell and pfilter using the PNT this is roughly #{t:
   * t^2 < max p and t=2 mod ell} / pi(max p) * filter_density, where
   * filter_density is 1, 2, or 4 depending on pfilter.  If this
   * quantity is already more than twice the number of bits we need,
   * assume that, barring some obstruction, we should have no problem
   * getting enough primes.  In this case we just verify we can get
   * one prime (which should always be true, assumingly we chose D
   * properly). */
  one_prime = 0;
  if (totbits)
    *totbits = 0;
  if (max <= 1 && ! one_prime) {
    p = ((pfilter & IQ_FILTER_1MOD3) ? 2 : 1) * ((pfilter & IQ_FILTER_1MOD4) ? 2 : 1);
    one_prime = (1UL << ((FF_BITS+1)/2)) * (log2(ell*ell*(-D))-1)
        > p*ell*minbits*FF_BITS*LOG2;
    if (one_prime && totbits)
      *totbits = minbits+1;   /* lie */
  }

  m = n = 0;
  bits = 0.0;
  maxp = 0;
  for (v = 1; v < 100 && bits < minbits; v++) {
    /* Don't allow v dividing the conductor. */
    if (ugcd(absD, v) != 1)
      continue;
    /* can't get odd p with D=1 mod 8 unless v is even */
    if ((v & 1) && (D & 7) == 1)
      continue;
    /* don't use v divisible by 4 for ell0=2 (we could remove this restriction, for a cost) */
    if (ell0 == 2 && !(v & 3))
      continue;
    /* can't get p=3mod4 if v^2D is 0 mod 16 */
    if ((pfilter & IQ_FILTER_1MOD4) && !((v*v*D) & 0xF))
      continue;
    if ((pfilter & IQ_FILTER_1MOD3) && !(v%3) )
      continue;
    /* avoid ell0-volcanos with non-zero height */
    if (ell0 != 2 && ! (v % ell0))
      continue;
    /* ditto for ell1 */
    if (ell1 && !(v % ell1))
      continue;
    vcnt = 0;
    if ((v*v*absD)/4 > (1L<<FF_BITS)/(ell*ell))
      break;
    if (((v*D) & 1)) {
      a1_start = 1;
      a1_delta = 2;
    } else {
      a1_start = (((v*v*D) & 7) ? 2 : 0 );
      a1_delta = 4;
    }
    for (a1 = a1_start; bits < minbits; a1 += a1_delta) {
      a2 = (a1*a1 + v*v*absD) >> 2;
      if ( !(a2 % ell))
        continue;
      t = a1*ell + 2;
      p = a2*ell*ell + t - 1;
      if ( !(p & 1))
        pari_err(e_MISC, "even p with a1=%lu, v=%lu, a2=%lu, D=%ld\n", a1, v, a2, D);
      /* double check calculation just in case of overflow or other wierdness */
      if (t*t + v*v*ell*ell*absD != 4*p) {
        pari_err(e_MISC, "p=%lu, t=%lu invalid for discriminant D=%ld during scan, "
                 "v=%lu, a1=%lu, ell=%lu\n", p, t, D, v, a1, ell);
      }
      if (p > (1L<<FF_BITS))
        break;
      if (xprimes) {
        while (m < xcnt && xprimes[m] < p)
          m++;
        if (m < xcnt && p == xprimes[m]) {
          printf ("skipping duplicate prime %ld\n", p);
          continue;
        }
      }
      if ( ! uisprime(p))
        continue;
      if ( ! inv_good_prime(p, inv))
        continue;
      if (primes) {
        /* ulong vLp, vLm; */
        if (n >= max)
          goto done;
        /* FIXME: Implement test to filter primes that lead to
         * L-valuation != 2 */
        /*
        vLp = u_lval(p + 1 + t, ell);
        vLm = u_lval(p + 1 - t, ell);
        */
        primes[n] = p;
        traces[n] = t;
      }
      n++;
      vcnt++;
      bits += log2(p);
      if (p > maxp)
        maxp = p;
      if (one_prime)
        goto done;
    }
    if (vcnt)
      info_printf("%d primes with v=%ld, maxp=%ld (%.2f bits)\n", vcnt, v, maxp, log2(maxp));
  }
done:
  if ( ! n) {
    dbg_printf ("check_primes failed completely for D=%ld\n", D);
    return 0;
  }
  info_printf("D=%ld: Found %d primes totalling %0.2f of %ld bits\n", D, n, bits, minbits);
  if (totbits && ! *totbits)
    *totbits = (long)bits;
  return n;
}


#define MAX_ATKIN 255

static int
_qsort_cmp(const void *a, const void *b)
{
  D_entry *x, *y;
  int u, v;

  x = (D_entry *)a;
  y = (D_entry *)b;
  /* u and v are the class numbers of x and y */
  /*u = ((x->Dh & HMASK) * ((x->Dh & (1<<H_BITS)) ? 2 : 1)); */
  /*v = ((y->Dh & HMASK) * ((y->Dh & (1<<H_BITS)) ? 2 : 1)); */
  u = x->h * (!!(x->m & 2) + 1);
  v = y->h * (!!(y->m & 2) + 1);
  /* Sort by class number */
  if (u < v)
    return -1;
  if (u > v)
    return 1;
  /* Sort by discriminant (which is < 0, hence the sign reversal) */
  /*if ((x->Dh >> (H_BITS+1)) < (y->Dh >> (H_BITS+1))) */
  if (x->D > y->D)
    return -1;
  /*if ((x->Dh >> (H_BITS+1)) > (y->Dh >> (H_BITS+1))) */
  if (x->D < y->D)
    return 1;
  return 0;
}

/* FIXME: Same as sc_primes in modpoly_pickD.c */
/* Must have primes at least up to MAX_ATKIN */
static const long PRIMES[] = {
    0,   2,   3,   5,   7,  11,  13,  17,  19,  23,
   29,  31,  37,  41,  43,  47,  53,  59,  61,  67,
   71,  73,  79,  83,  89,  97, 101, 103, 107, 109,
  113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
  229, 233, 239, 241, 251, 257, 263, 269, 271, 277
};

static D_entry *
scanD0(long *tablelen, long maxd, long maxh, int ell0, int verbose)
{
  GEN fact, DD, H, ordL, frm;
  pari_sp av = avma;
  long *q, *e;
  long atkin_enum_primes[] = { 3,5,7,11,13,17,19,23,29,31,41,47,59,71, 0 };
  D_entry *tab;
  ulong m, x;
  long h, d, D, p, n;
  int ell1, cnt, i, j, k;

  if (maxd < 0)
    maxd = -maxd;

  /* NB: As seen in the loop below, the real class number of D can be */
  /* 2*maxh if cl(D) is cyclic. */
  if (maxh < 0)
    pari_err(e_MISC, "Negative maximum class number");

  /* Not checked, but ell0 should be 2, 3, 5 or 7. */

  tab = pari_malloc((maxd/4)*sizeof(*tab)); /* more than we need, but so what */
  cnt = 0;

  /* d = 7, 11, 15, 19, 23, ... */
  /* XXX: What about 8, 12, 16, etc? */
  for (d = 7, cnt = 0; d <= maxd; d += 4) {
    D = -d;
    /* Check to see if (D | L0) = 1 */
    if (kross(D, ell0) < 1)
      continue;

    /* [q, e] is the factorisation of d. */
    /*k = ui_factor(q, e, d); */
    fact = factoru(d);
    q = &gel(fact, 1)[1];
    e = &gel(fact, 2)[1];
    k = lg(gel(fact, 1)) - 1;

    /* Check if the discriminant is square-free */
    for (i = 0; i < k; i++)
      if (e[i] > 1)
        break;
    if (i < k)
      continue;

    /* ell1 is initially the first factor of d if small enough, otherwise ignored. */
    if (k > 1 && q[0] <= MAX_ELL1)
      ell1 = q[0];
    else
      ell1 = 0;

    /* restrict to possibly cyclic class groups */
    /* XXX: Why not check this immediately after factorisation? */
    /* XXX: How does d having 3 or more factors imply that it is not cyclic? */
    if (k > 2)
      continue;

    /* Check if h(D) is too big */
    /*h = qform_class_number(D); */
    DD = stoi(D);
    H = classno(DD);
    h = itos(H);
    if (h > 2*maxh || (!ell1 && h > maxh))
      continue;

    /* Check if ord(q) is not big enough to generate at least half the
     * class group (where q is the ell0-primeform). */
    /*n = qform_primeform_fastorder(ell0, D, h); */
    frm = primeform_u(DD, ell0);
    ordL = gen_order(frm, H, 0, &grp);
    n = itos(ordL);
    /*pari_printf("h = %Ps, n = %ld\n", H, n); */
    if (n < h/2 || (!ell1 && n < h))
      continue;

    /* If q is big enough, great!  Otherwise, for each potential ell1,
     * do a discrete log to see if it is NOT in the subgroup generated
     * by ell0; stop as soon as such is found. */
    for (j = 0; ; j++) {
      /*if (n == h || (ell1 && qform_primeform_discrete_log(ell0, ell1, h, D) < 0)) { */
      if (n == h || (ell1 && lg(discrete_log(primeform_u(DD, ell1), frm, h, D)) == 1)) {
        if (verbose)
          printf("D0=%ld good with ell1=%d\n", D, ell1);
        break;
      }
      if ( ! ell1) break;
      ell1 = (j < k && k > 1 && q[j] <= MAX_ELL1 ? q[j] : 0);
    }

    /* FIXME: After all that, ell1 is not used or saved for later. */

    /* The first bit of m indicates whether q generates a proper
     * subgroup of cl(D) (hence implying that we need ell1) or if q
     * generates the whole class group. */
    m = (n < h ? 1 : 0);

    /* Set p to the smallest Atkin prime that divides D. */
    for (i = 0; (p=atkin_enum_primes[i]); i++) {
      if (-D > p && ! (-D % p))
        break;
    }

    /*pari_printf("h = %ld, m = %lu, p = %ld\n", h, m, p); */
    /* divide h by 2 if D has small prime divisor. */
    if (p) {
      /* if D has a small prime divisor, we can use a class poly of
       * degree h/2, so we let h be up to 2maxh here */
      h >>= 1;
      m += 2;
    } else {
      /* don't allow h > maxh for cases where we can't efficiently
       * convert atkin invariants, but still take advantage of degree
       * h/2 class poly */
      if (h > maxh)
        continue;
      for (i = 12 ; (p=PRIMES[i]) < MAX_ATKIN ; i++)
        if (-D > p && ! (D%p))
          break;
      if (p < MAX_ATKIN) {
        h >>= 1;
        m += 2;
      }
    }

    /*pari_printf("h = %ld, m = %lu, p = %ld\n", h, m, p); */

    /* bits i and i+1 of m give the 2-bit number 1 + (D|p) where p is
     * the ith prime. */
    for (i = 1 ; i <= ((BITS_IN_LONG >> 1) - 1); i++) {
      x = (ulong) (1 + kross(D, PRIMES[i]));
      m |= x << (2*i);
    }
    /*if (verbose) */
    /*  pari_printf("%ld,%d,%ld,%ld,0x%lx\n", h, (Dh&(1<<H_BITS) ? 1 : 0 ), D, (m&3)+1, m); */

    /* Insert d, h and m into the table */
    tab[cnt].D = D;
    tab[cnt].h = h;
    tab[cnt].m = m;
    cnt++;
    avma = av;
  }

  /* Sort the table */
  qsort(tab, cnt, sizeof(*tab), _qsort_cmp);
  *tablelen = cnt;
  return tab;
}


static long
discriminant_with_classno_at_least(
  modpoly_disc_info Ds[MODPOLY_MAX_DCNT], ulong L, int inv)
{
  long maxd, maxh, L0, minbits, Dcnt;
  int flags;
  D_entry *tab;
  long tablen;

  L0 = 0;
  /* TODO: Pick maxd more intelligently */
  maxd = 10000;
  maxh = L + 4;

  L0 = select_L0(L, inv, L0);
  tab = scanD0(&tablen, maxd, maxh, L0, 0);
  flags = 0; /* MODPOLY_USE_ELL1; */ /* MODPOLY_NO_AUX_ELL | MODPOLY_USE_ELL1; */
  if (DEBUGLEVEL > 0)
    pari_printf("Found %ld potential fundamental discriminants\n", tablen);

  minbits = modpoly_height_bound(L, inv);
  Dcnt = modpoly_pickD(Ds, L, inv, L0, minbits, flags, tab, tablen);

  if ( ! Dcnt)
    pari_err(e_ARCH, "modular polynomial of given level and invariant");

  /* TODO: Find a way to re-use tab when we need multiple modpolys */
  pari_free(tab);
  return Dcnt;
}
