/* Copyright (C) 2016 The PARI group.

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
/**             MATRIX PERMANENT, via RYSER'S FORMULA              **/
/**            (initial implementation: C. Greathouse)             **/
/**                                                                **/
/********************************************************************/
#include "pari.h"
#include "paripriv.h"

/* Ryser's formula */
GEN
matpermanent(GEN M)
{
  pari_sp av;
  long n = lg(M)-1, i, x, upper;
  GEN p, in;
  if (typ(M) != t_MAT) pari_err_TYPE("matpermanent", M);
  if (!n) return gen_1;
  if (n != nbrows(M)) pari_err_DIM("matpermanent");
#ifdef LONG_IS_64BIT /* because of vals(long x) => x <= LONG_MAX */
  if (n > 63) pari_err_IMPL("large matrix permanent");
#else
  if (n > 31) pari_err_IMPL("large matrix permanent");
#endif
  if (n == 1) return gcopy(gcoeff(M,1,1));

  av = avma;
  if (RgM_is_QM(M))
  {
    GEN cM;
    M = Q_primitive_part(M, &cM);
    p = ZM_permanent(M);
    if (cM) p = gc_upto(av, gmul(p, gpowgs(cM,n)));
    return p;
  }

  p = gen_0;
  in = zerovec(n);
  upper = 1L << n;
  for (x = 1; x < upper; x++)
  {
    long gray = x ^ (x>>1), k = vals(x);
    GEN col = gel(M,k+1);
    if (gray & (1L<<k))
    { for (i=1; i <= n; ++i) gel(in, i) = gadd(gel(in, i), gel(col, i)); }
    else
    { for (i=1; i <= n; ++i) gel(in, i) = gsub(gel(in, i), gel(col, i)); }
    if (hammingu(gray)&1)
      p = gsub(p, RgV_prod(in));
    else
      p = gadd(p, RgV_prod(in));
    if (gc_needed(av, 1)) (void)gc_all(av, 2, &in, &p);
  }
  if (n&1) p = gneg(p);
  return gc_upto(av, p);
}

/* ||M||_oo = max_i \sum_j | M[i,j] | */
static GEN
ZM_normoo(GEN M)
{
  long i, j, m, l = lg(M);
  GEN N = NULL;
  if (l == 1) return gen_0;
  m = lgcols(M);
  for (i = 1; i < m; i++)
  {
    GEN s = mpabs_shallow(gcoeff(M,i,1));
    for (j = 2; j < l; j++) s = addii(s, mpabs_shallow(gcoeff(M,i,j)));
    if (!N || abscmpii(N, s) < 0) N = s;
  }
  return N;
}

/* Assumes M square; dimensions <= 31x31 (32-bit) or 63x63 (64-bit). */
GEN
ZM_permanent(GEN M)
{
  pari_sp av = avma;
  GEN p, in;
  long i, x, upper, n = lg(M)-1;
  if (!is_bigint(ZM_normoo(M)))
    return gc_INT(av, zm_permanent(ZM_to_zm(M)));
  p = gen_0;
  in = zerocol(n);
  upper = (1L<<n);
  for (x = 1; x < upper; x++)
  {
    long gray = x ^ (x>>1), k = vals(x);
    GEN c, col = gel(M, k+1);
    if (gray & (1L<<k))
    { for (i=1; i <= n; ++i) gel(in, i) = addii(gel(in,i), gel(col,i)); }
    else
    { for (i=1; i <= n; ++i) gel(in, i) = subii(gel(in,i), gel(col,i)); }
    c = ZV_prod(in);
    if (hammingu(gray)&1) togglesign_safe(&c);
    p = addii(p, c);
    if (gc_needed(av, 1)) (void)gc_all(av, 2, &in, &p);
  }
  if (n&1) togglesign_safe(&p);
  return gc_GEN(av, p);
}

/* Assumes M square; dimensions <= 31x31 (32-bit) or 63x63 (64-bit). */
GEN
zm_permanent(GEN M)
{
  pari_sp av = avma;
  long n = lg(M)-1;
  ulong x, upper = (1UL<<n);
  GEN p = gen_0, in = const_vecsmall(n, 0);
  pari_sp av2 = avma;
  for (x = 1; x < upper; x++)
  {
    ulong gray = x ^ (x>>1);
    long i, k = vals(x);
    GEN c, col = gel(M, k+1);
    if (gray & (1UL<<k))
    { for (i = 1; i <= n; ++i) in[i] += col[i]; }
    else
    { for (i = 1; i <= n; ++i) in[i] -= col[i]; }
    c = vecsmall_prod(in);
    if (hammingu(gray)&1) togglesign_safe(&c);
    p = addii(p, c);
    if (gc_needed(av2, 1)) p = gc_INT(av2, p);
  }
  if (n&1) togglesign_safe(&p);
  return gc_INT(av, p);
}

/**********************************************************************/
/*          SIMPLEX ENUM — unified parallel version (all n >= 1)       */
/***********************************************************************/

/* Written almost entirely by Claude */

/* ============================================================
 * Simplex structure — fully exact, GEN only
 * Simplex defined by n+1 vertices in R^n.
 * verts: t_MAT, n+1 columns, each column = one vertex (t_COL of length n)
 * Constraints (n+1 of them):
 *   lam_j(x) = sum_{k=1}^{n} Minv[j,k] * (x_k - v0_k) >= 0, j=1..n
 *   sum_{j=1}^{n} lam_j(x) <= 1
 * where M = [v1-v0 | v2-v0 | ... | vn-v0], Minv = M^{-1}.
 *
 * Two inner algorithms, both parallelised at depth=1 via parsum:
 *
 * SMALL-N algorithm (n <= 3):
 *   depth=1       : vertex bounding box, parallelised via parsum.
 *   depth=2..n-1  : vertex bounding box (outer loop, may be loose).
 *   depth=n       : exact_innermost_bounds (tight, all other coords fixed).
 *   No incremental accumulators; the exact computation is cheap for small n.
 *
 * LARGE-N algorithm (n >= 4):
 *   depth=1       : vertex bounding box, parallelised via parsum.
 *   depth=2..n    : exact bounds via incremental barycentric accumulators
 *                   p[j] and P, intersected with vertex bounding box.
 *
 * Parallelization (both algorithms):
 *   The depth=1 loop is replaced by parsum(glo1, ghi1, closure).
 *
 *   MPI-compatible upvalue encoding:
 *     The closure upvalue is a single GEN object (a t_VEC) that packs all
 *     read-only Simplex data: [n, verts, v0, fun, m, Minv, col_C, vlo, vhi].
 *     Workers unpack this GEN to reconstruct a local Simplex; no raw pointer
 *     crosses process boundaries, so the code works correctly under both
 *     pthreads and MPI.
 *
 *   Each worker allocates its own xfix and (for large-n) p[] on its own
 *   stack — no shared mutable state between threads or processes.
 * ============================================================ */

/* ============================================================
 * Upvalue layout: a t_VEC with the following slots (1-indexed):
 *   [1]  stoi(n)    -- dimension
 *   [2]  verts      -- t_MAT, n+1 columns
 *   [3]  v0         -- t_COL, length n
 *   [4]  fun        -- closure / t_CLOSURE
 *   [5]  stoi(m)    -- scaling factor (long, stored as t_INT)
 *   [6]  Minv       -- t_MAT, n x n
 *   [7]  col_C      -- t_COL, length n
 *   [8]  vlo        -- t_COL, length n
 *   [9]  vhi        -- t_COL, length n
 * ============================================================ */
#define UV_N     1
#define UV_VERTS 2
#define UV_V0    3
#define UV_FUN   4
#define UV_M     5
#define UV_MINV  6
#define UV_COLC  7
#define UV_VLO   8
#define UV_VHI   9
#define UV_LEN   9

typedef struct {
    long n;
    GEN  verts;
    GEN  v0;
    GEN  fun;
    long m;
    GEN  Minv;
    GEN  col_C;
    GEN  vlo;
    GEN  vhi;
} Simplex;

/* Unpack the GEN upvalue (retrieved via get_lex(-1)) into a local Simplex. */
static void unpack_simplex(GEN uv, Simplex *S)
{
    S->n     = itos(gel(uv, UV_N));
    S->verts = gel(uv, UV_VERTS);
    S->v0    = gel(uv, UV_V0);
    S->fun   = gel(uv, UV_FUN);
    S->m     = itos(gel(uv, UV_M));
    S->Minv  = gel(uv, UV_MINV);
    S->col_C = gel(uv, UV_COLC);
    S->vlo   = gel(uv, UV_VLO);
    S->vhi   = gel(uv, UV_VHI);
}

/* Return a [1, 0] sentinel (lo > hi) signalling an empty integer range.
 * gc_GEN(av, ...) is left to the caller via the pattern:
 *   return gc_GEN(av, empty_bounds());  */
static GEN empty_bounds(void)
{ return mkvec2(gen_1, gen_0); }

/***********************************************************************/
/*              SMALL-N algorithm (n <= 3), inner recursion            */
/***********************************************************************/

/* ============================================================
 * Exact bounds for x[depth] when ALL other coordinates are fixed.
 * Called only at the innermost level (depth == n) of the small-n path.
 *
 * For each constraint j:
 *   c_j = Minv[j, depth]
 *   r_j = sum_{k != depth} Minv[j,k] * (xfix[k] - v0[k])
 *
 *   lam_j = c_j*(x[depth]-v0[depth]) + r_j >= 0
 *     c_j > 0 => x[depth] >= v0[depth] - r_j/c_j
 *     c_j < 0 => x[depth] <= v0[depth] - r_j/c_j
 *     c_j = 0 => r_j >= 0 required
 *
 * Sum constraint: C*(x[depth]-v0[depth]) + R <= 1
 *   C = sum_j c_j,  R = sum_j r_j
 *     C > 0 => x[depth] <= v0[depth] + (1-R)/C
 *     C < 0 => x[depth] >= v0[depth] + (1-R)/C
 *     C = 0 => R <= 1 required
 *
 * Returns [ceil(lo), floor(hi)]; lo > hi signals empty.
 * ============================================================ */
static GEN exact_innermost_bounds(const Simplex *S, GEN xfix, long depth)
{
    long n = S->n;
    pari_sp av = avma;
    GEN lo, hi, C, R, ilo, ihi;
    long j, k, sc, sC;

    lo = mkmoo();
    hi = mkoo();
    C  = gen_0;
    R  = gen_0;

    for (j = 1; j <= n; j++) {
        GEN c = gcoeff(S->Minv, j, depth);
        GEN r = gen_0;
        for (k = 1; k <= n; k++) {
            if (k == depth) continue;
            r = gadd(r, gmul(gcoeff(S->Minv, j, k),
                             gsub(gel(xfix, k), gel(S->v0, k))));
        }
        sc = gsigne(c);
        if (sc == 0) {
            if (gsigne(r) < 0) return gc_GEN(av, empty_bounds());
        } else {
            GEN bound = gsub(gel(S->v0, depth), gdiv(r, c));
            if (sc > 0) lo = gmax(lo, bound);
            else        hi = gmin(hi, bound);
        }
        C = gadd(C, c);
        R = gadd(R, r);
    }
    sC = gsigne(C);
    if (sC == 0) {
        if (gcmp(R, gen_1) > 0) return gc_GEN(av, empty_bounds());
    } else {
        GEN bound = gadd(gel(S->v0, depth), gdiv(gsub(gen_1, R), C));
        if (sC > 0) hi = gmin(hi, bound);
        else        lo = gmax(lo, bound);
    }

    ilo = gceil(lo);
    ihi = gfloor(hi);
    if (gcmp(ilo, ihi) > 0) return gc_GEN(av, empty_bounds());
    return gc_GEN(av, mkvec2(ilo, ihi));
}

/* ============================================================
 * Small-n inner recursion, depth >= 2.
 *
 * depth < n : vertex bounding box bounds (loose but cheap).
 * depth == n: exact_innermost_bounds (tight, all other coords fixed).
 * ============================================================ */
static GEN inner_sumsmalln(const Simplex *S, GEN xfix, long depth)
{
    pari_sp av = avma;
    long n = S->n;
    GEN glo, ghi, total, k;

    if (depth == n) {
        GEN bounds = exact_innermost_bounds(S, xfix, depth);
        glo = gel(bounds, 1);
        ghi = gel(bounds, 2);
    } else {
        glo = gel(S->vlo, depth);
        ghi = gel(S->vhi, depth);
    }
    if (gcmp(glo, ghi) > 0) { set_avma(av); return gen_0; }

    total = gen_0;
    for (k = glo; gcmp(k, ghi) <= 0; k = addis(k, 1)) {
        pari_sp av2 = avma;
        GEN contrib;
        gel(xfix, depth) = k;
        if (depth == n) {
            GEN pt = gcopy(xfix);
            contrib = closure_callgen1(S->fun,
                          S->m == 1 ? pt : gdivgs(pt, S->m));
        } else {
            contrib = inner_sumsmalln(S, xfix, depth + 1);
        }
        total = gc_upto(av2, gadd(total, contrib));
    }
    return gc_GEN(av, total);
}

/***********************************************************************/
/*              LARGE-N algorithm (n >= 4), inner recursion            */
/***********************************************************************/

/* ============================================================
 * Tight bounds for x[depth] given partial accumulators p[1..n], P.
 * Called for depth >= 2.
 *
 * p[j] = sum_{k<depth} Minv[j,k]*(x[k]-v0[k]),  P = sum_j p[j].
 *
 * Intersects:
 *  (1) vertex bounding box [vlo[depth], vhi[depth]]
 *  (2a) sum constraint: P + C*(x[depth]-v0[depth]) <= 1
 *  (2b) each lam_j >= 0: p[j] + c_j*(x[depth]-v0[depth]) >= 0
 *
 * Returns [ceil(lo), floor(hi)]; returns [1,0] if empty.
 * ============================================================ */
static GEN exact_bounds_at_depth(const Simplex *S, GEN *p, GEN P, long depth)
{
    long n = S->n;
    pari_sp av = avma;
    GEN lo, hi, v0d, C, ilo, ihi;
    long j, sC, sc;

    lo  = gel(S->vlo, depth);
    hi  = gel(S->vhi, depth);
    v0d = gel(S->v0, depth);

    if (gcmp(lo, hi) > 0) return gc_GEN(av, empty_bounds());

    /* (2a) Sum constraint */
    C  = gel(S->col_C, depth);
    sC = gsigne(C);
    if (sC == 0) {
        if (gcmp(P, gen_1) > 0) return gc_GEN(av, empty_bounds());
    } else {
        GEN bound = gadd(v0d, gdiv(gsub(gen_1, P), C));
        if (sC > 0) hi = gmin(hi, bound);
        else        lo = gmax(lo, bound);
        if (gcmp(lo, hi) > 0) return gc_GEN(av, empty_bounds());
    }

    /* (2b) Individual lam_j >= 0 constraints */
    for (j = 1; j <= n; j++) {
        GEN c = gcoeff(S->Minv, j, depth);
        sc = gsigne(c);
        if (sc != 0) {
            GEN bound = gsub(v0d, gdiv(p[j], c));
            if (sc > 0) lo = gmax(lo, bound);
            else        hi = gmin(hi, bound);
        } else {
            if (depth == n && gsigne(p[j]) < 0) return gc_GEN(av, empty_bounds());
        }
    }

    ilo = gceil(lo);
    ihi = gfloor(hi);
    if (gcmp(ilo, ihi) > 0) return gc_GEN(av, empty_bounds());
    return gc_GEN(av, mkvec2(ilo, ihi));
}

/* ============================================================
 * Large-n inner recursion, depth >= 2.
 *
 * p[]:  C array GEN[1..n], partial barycentric accumulators,
 *       mutated in place and restored after each recursive call.
 * P:    partial lambda sum so far (passed by value).
 *
 * Note: p[] has n+1 entries (indices 1..n); the caller is responsible
 * for allocating at least n+1 elements.  We do NOT use a VLA here so
 * that the code is valid C89; the caller allocates via alloca or a
 * fixed-size buffer sized to the maximum n expected, or by passing a
 * heap-allocated array.  In practice inner_sum is called from the
 * workers where n is known at call time and the array is allocated
 * there (see simplex_slice_worker).
 * ============================================================ */
static GEN inner_sum(const Simplex *S, GEN xfix, GEN *p, GEN P, long depth)
{
    pari_sp av = avma;
    long n = S->n;
    GEN bounds, glo, ghi, v0d, C, total, k;
    long j;

    bounds = exact_bounds_at_depth(S, p, P, depth);
    glo    = gel(bounds, 1);
    ghi    = gel(bounds, 2);
    if (gcmp(glo, ghi) > 0) { set_avma(av); return gen_0; }

    v0d   = gel(S->v0, depth);
    C     = gel(S->col_C, depth);
    total = gen_0;

    for (k = glo; gcmp(k, ghi) <= 0; k = addis(k, 1)) {
        pari_sp av2 = avma;
        GEN delta, P_new, contrib;
        /* Save accumulators, update them, recurse, restore. */
        GEN *p_saved = (GEN *)pari_malloc((n + 1) * sizeof(GEN));

        gel(xfix, depth) = k;
        delta = gsub(k, v0d);

        for (j = 1; j <= n; j++) {
            GEN c = gcoeff(S->Minv, j, depth);
            p_saved[j] = p[j];
            if (gsigne(c) != 0)
                p[j] = gadd(p[j], gmul(c, delta));
        }
        P_new = gadd(P, gmul(C, delta));

        if (depth == n) {
            GEN pt = gcopy(xfix);
            contrib = closure_callgen1(S->fun,
                          S->m == 1 ? pt : gdivgs(pt, S->m));
        } else {
            contrib = inner_sum(S, xfix, p, P_new, depth + 1);
        }

        for (j = 1; j <= n; j++) p[j] = p_saved[j];
        pari_free(p_saved);
        total = gc_upto(av2, gadd(total, contrib));
    }
    return gc_GEN(av, total);
}

/***********************************************************************/
/*                   Parallel workers (one per algorithm)              */
/***********************************************************************/

/* ============================================================
 * Small-n worker (n <= 3): called by parsum for each value of k1.
 * The upvalue GEN is retrieved from lex variable -1 (upvals[1]) and
 * unpacked into a local Simplex — no raw pointer involved, so this
 * is safe under both pthreads and MPI.
 * For n == 1 the point is guaranteed in range by parsum's loop bounds,
 * so we just evaluate.  For n >= 2 we delegate to inner_sumsmalln.
 * ============================================================ */
GEN simplex_slice_worker_smalln(GEN k1, GEN uv)
{
    Simplex S_local;
    long n;
    pari_sp av = avma;
    GEN xfix, contrib;

    unpack_simplex(uv, &S_local);
    n = S_local.n;

    xfix = zerovec(n);
    gel(xfix, 1) = k1;

    if (n == 1) {
        /* 1-D simplex: parsum already restricts k1 to [vlo[1], vhi[1]],
         * which is exactly the integer range of the single edge. */
        contrib = closure_callgen1(S_local.fun,
                      S_local.m == 1 ? k1 : gdivgs(k1, S_local.m));
    } else {
        contrib = inner_sumsmalln(&S_local, xfix, 2);
    }
    return gc_upto(av, contrib);
}

/* ============================================================
 * Large-n worker (n >= 4): called by parsum for each value of k1.
 * The upvalue GEN is retrieved from lex variable -1 (upvals[1]) and
 * unpacked into a local Simplex — no raw pointer involved, so this
 * is safe under both pthreads and MPI.
 * Initialises incremental accumulators for depth=1, then calls
 * inner_sum for depth >= 2.
 *
 * The p[] accumulator array is heap-allocated (pari_malloc) so that
 * the code is valid C89 (no VLAs).
 * ============================================================ */
GEN simplex_slice_worker(GEN k1, GEN uv)
{
    Simplex S_local;
    long n, j;
    pari_sp av = avma;
    GEN xfix, delta1, C1, P_init, contrib;
    GEN *p;

    unpack_simplex(uv, &S_local);
    n = S_local.n;

    xfix   = zerovec(n);
    gel(xfix, 1) = k1;

    delta1 = gsub(k1, gel(S_local.v0, 1));
    C1     = gel(S_local.col_C, 1);
    P_init = gmul(C1, delta1);

    p = (GEN *)pari_malloc((n + 1) * sizeof(GEN));
    for (j = 1; j <= n; j++) {
        GEN c = gcoeff(S_local.Minv, j, 1);
        p[j] = gsigne(c) != 0 ? gmul(c, delta1) : gen_0;
    }

    contrib = inner_sum(&S_local, xfix, p, P_init, 2);
    pari_free(p);
    return gc_upto(av, contrib);
}

/* entree* for each worker, populated once on first call */
static entree *simplex_slice_ep_smalln = NULL;
static entree *simplex_slice_ep        = NULL;

/***********************************************************************/
/*                          Public entry point                         */
/***********************************************************************/

/* ============================================================
 * sumsimplexClaude(verts, fun, m)
 *
 * Enumerates all integer points x in the simplex with vertices verts,
 * accumulates fun(x/m) over them.
 *
 * Dispatches to the small-n (n <= 3) or large-n (n >= 4) algorithm,
 * both parallelised via parsum at depth=1.
 *
 * The closure upvalue is a t_VEC packing all read-only Simplex data
 * (see UV_* constants above).  Workers unpack it on entry; no raw C
 * pointer is ever stored in or retrieved from a GEN object, making
 * the parallelism fully MPI-compatible.
 * ============================================================ */
GEN
sumsimplexClaude(GEN verts, GEN fun, long m)
{
    pari_sp av = avma;
    long n, np1, d, i, j;
    Simplex S;
    GEN M, glo1, ghi1, upvals, clos, res;

    n = nbrows(verts);
    if (lg(verts) != n + 2)
        pari_err(e_MISC, "simplex_init: need n+1 vertices in R^n");
    if (m < 0) m = -m;
    if (!m) m = 1;
    if (m != 1) verts = gmulsg(m, verts);
    S.n     = n;
    S.verts = verts;
    S.v0    = gel(verts, 1);
    S.fun   = fun;
    S.m     = m;

    M = cgetg(n + 1, t_MAT);
    for (i = 1; i <= n; i++)
        gel(M, i) = gsub(gel(verts, i + 1), S.v0);
    S.Minv = ginv(M);

    /* Precompute col_C and vertex bounding box (needed by both algorithms) */
    S.col_C = cgetg(n + 1, t_COL);
    S.vlo   = cgetg(n + 1, t_COL);
    S.vhi   = cgetg(n + 1, t_COL);
    np1 = lg(verts) - 1;
    for (d = 1; d <= n; d++) {
        GEN c  = gen_0;
        GEN lo, hi;
        for (j = 1; j <= n; j++)
            c = gadd(c, gcoeff(S.Minv, j, d));
        gel(S.col_C, d) = c;

        lo = gel(gel(verts, 1), d);
        hi = lo;
        for (i = 2; i <= np1; i++) {
            GEN v = gel(gel(verts, i), d);
            if (gcmp(v, lo) < 0) lo = v;
            if (gcmp(v, hi) > 0) hi = v;
        }
        gel(S.vlo, d) = gceil(lo);
        gel(S.vhi, d) = gfloor(hi);
    }

    glo1 = gel(S.vlo, 1);
    ghi1 = gel(S.vhi, 1);
    if (gcmp(glo1, ghi1) > 0)
        return gc_upto(av, gen_0);

    /* Pack all Simplex fields into a GEN upvalue (MPI-safe: no raw pointer).
     * Workers reconstruct a local Simplex from this object via unpack_simplex.
     */
    upvals = mkvec(
        mkvecn(UV_LEN,
               stoi(S.n),
               S.verts,
               S.v0,
               S.fun,
               stoi(S.m),
               S.Minv,
               S.col_C,
               S.vlo,
               S.vhi));

    if (n <= 3) {
      simplex_slice_ep_smalln = is_entry("_simplex_slice_worker_smalln");
      clos = snm_closure(simplex_slice_ep_smalln, upvals);
    } else {
      simplex_slice_ep = is_entry("_simplex_slice_worker");
      clos = snm_closure(simplex_slice_ep, upvals);
    }

    res = parsum(glo1, ghi1, clos);
    return gc_upto(av, res);
}

GEN
sumsimplex(GEN verts, GEN fun, long m)
{ return sumsimplexClaude(verts, fun, m); }

#if 0
/* Application to number fields */

static GEN
mysig(GEN gx, GEN cod, long n)
{
  GEN nu = gel(cod, 1);
  long j;
  for(j = 1; j < n; j++) nu = gadd(nu, gmul(gel(gx, j), gel(cod, j + 1)));
  T = nfsigma(nf, idealmul(nf, gmulsg(n, nu), di), k - 1);
  if (LCORO) T = gmul(calcco(LCORO, id, d), T);
  return T;
}

GEN
eisennftry(GEN P, long prec)
{
  GEN nf = nfinit(P, prec), zk = gmodulo(gdiv(gel(nf, 7), gmael(nf, 7, 1)), P);
  GEN VTT = gmael(nf, 5, 1), M = gmael(nf, 5, 4), cod = gmul(zk, ginv(M));
  GEN VTTS;
  long d = lg(VTT) - 1, j;
  VTTS = vecslice(VTT, 2, d);

#endif
