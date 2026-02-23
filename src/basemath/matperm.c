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

/***********************************************************************/
/*                       SIMPLEX ENUM chatGPT                          */
/***********************************************************************/

/* Written almost entirely by chatGPT */

typedef struct {
  long n;
  GEN gx;       /* reusable point */
  GEN sum;      /* accumulator */
  GEN perm;
  GEN fun;
  long m;
} FunData;

static GEN
dot(GEN a, GEN b)
{
  GEN S;
  long i, la;
  if (a == b) return gnorml2(a);
  la = lg(a);
  S = gen_0;
  for (i = 1; i < la; i++) S = gadd(S, gmul(gel(a, i), gel(b, i)));
  return S;
}

static GEN
facet_normal(GEN F)
{
  long n = lg(F) - 1, i, j, k;
  GEN edges = cgetg(n + 1, t_MAT), normal = const_col(n, gen_1), norm;
  for (j = 1; j <= n; j++)
  {
    GEN col = cgetg(n, t_COL), base = gcoeff(F, j, 1);
    for (i = 1; i < n; i++) gel(col, i) = gsub(gcoeff(F, j, i + 1), base);
    gel(edges, j) = col;
  }
  edges = shallowtrans(edges);
  for (k = 1; k < n; k++)
  {
    GEN e = gel(edges, k), d = gdiv(dot(normal, e), dot(e, e));
    normal = gsub(normal, gmul(d, e));
  }
  norm = gsqrt(dot(normal, normal), MEDDEFAULTPREC);
  return (gexpo(norm) < -100) ? normal : gdiv(normal, norm);
}

static GEN
compute_halfspaces(GEN V)
{
  long n = lg(V) - 1, k;
  GEN A = cgetg(n + 2, t_MAT), b = cgetg(n + 2, t_VEC);
  V = shallowtrans(V);
  for (k = 1; k <= n + 1; k++)
  {
    GEN F = cgetg(n + 1, t_MAT), normal;
    long ct = 0, j;
    for (j = 1; j <= n + 1; j++)
    {
      if (j != k) { ct++; gel(F, ct) = gel(V, j); }
    }
    normal = facet_normal(F);
    if (gsigne(dot(normal, gsub(gel(V, k), gel(F, 1)))) > 0)
      normal = gneg(normal);
    gel(A, k) = normal;
    gel(b, k) = dot(normal, gel(F, 1));
  }
  return mkvec2(gtrans(A), b);
}

static GEN
compute_perm(GEN V)
{
  long n = lg(V) - 1, j;
  GEN width = cgetg(n + 1, t_VEC);
  for (j = 1; j <= n; j++)
  {
    GEN v = gel(V, j);
    gel(width, j) = gsub(vecmax(v), vecmin(v));
  }
  return vecsort0(width, NULL, 5);
}

static void
rec_enum_cb_start(long k0, GEN x, GEN A, GEN b, GEN perm, long n,
            void (*cb)(GEN, void*), void *data)
{
  pari_sp av = avma;
  long lb = lg(b), k = k0, v;                    /* start at level 1 */
  /* store bounds for every level */
  long *low  = (long*)malloc((n+1)*sizeof(long));
  long *up   = (long*)malloc((n+1)*sizeof(long));
  long *init = (long*)calloc(n+1,sizeof(long)); /* first-time flags */
  while (k >= 1)
  {
    /* ---------- first time entering level k: compute bounds ---------- */
    if (!init[k])
    {
      GEN lower = mkmoo(), upper = mkoo();
      for (long i = 1; i < lb; i++)
      {
        GEN rhs = gel(b,i), c = gcoeff(A,i,k), bd;
        if (gexpo(c) < -50) continue;
        for (long j = 1; j < k; j++)
          rhs = gsub(rhs, gmulgs(gcoeff(A,i,j), x[j]));
        bd = gdiv(rhs, c);
        if (gsigne(c) > 0) upper = gmin(upper, bd);
        else              lower = gmax(lower, bd);
      }
      low[k] = itos(gceil(lower)); up[k] = itos(gfloor(upper));
      v = low[k]; init[k] = 1;
    }
    else v = x[k] + 1;  /* next value */
    /* ---------- finished this level → backtrack ---------- */
    if (v > up[k]) { init[k] = 0; k--; continue; }
    x[k] = v;
    /* ---------- leaf ---------- */
    if (k == n)
    {
      for (v = low[n]; v <= up[n]; v++) { x[n] = v; cb(x, data); }
      /*      cb(x, data); */
      if (gc_needed(av,1))
      {
        FunData *D = (FunData*)data;
        GEN tmp = gc_GEN(av, mkvec2(x, D->sum));
        x = gel(tmp,1); D->sum = gel(tmp,2);
      }
      continue; /* try next v */
    }
    /* ---------- descend ---------- */
    k++;
  }
  free(low); free(up); free(init);
}

static void
rec_enum_cb(GEN x, GEN A, GEN b, GEN perm, long n,
            void (*cb)(GEN, void*), void *data)
{ return rec_enum_cb_start(1, x, A, b, perm, n, cb, data); }

static void
enumerate_simplex_points_cb(GEN V, void (*cb)(GEN, void*), void *data)
{
  long n = lg(V) - 1, j, lA;
  GEN Ab = compute_halfspaces(V), A = gel(Ab, 1), b = gel(Ab, 2);
  GEN perm = compute_perm(V), Ap, x = zero_Flv(n);
  lA = lg(A);
  Ap = cgetg(lA, t_MAT);
  for (j = 1; j < lA; j++) gel(Ap, j) = gel(A, perm[j]);
  rec_enum_cb(x, Ap, b, perm, n, cb, data);
}

static void
fun_cb(GEN p, void *data)
{
  FunData *S = (FunData*)data;
  GEN val, gx = S->gx, perm = S->perm;
  long m = S->m, n = S->n;
  /* copy coordinates into reusable gx (no allocation) */
  for (long i = 1; i <= n; i++) gel(gx, perm[i]) = stoi(p[i]);
  val = closure_callgen1(S->fun, m == 1 ? gx : gdivgs(gx, S->m));
  S->sum = gadd(S->sum, val);
}

GEN
sumsimplexchatGPT(GEN V, GEN fun, long m)
{
  long n = lg(V) - 1;
  pari_sp av = avma;
  FunData S;
  if (m < 0) m = -m; if (!m) m = 1;
  S.n = n;
  S.gx = cgetg(n+1, t_VEC);
  S.sum = gen_0;
  S.perm = compute_perm(V);
  S.fun = fun;
  S.m = m;
  if (m != 1) V = gmulsg(m, V);
  enumerate_simplex_points_cb(V, fun_cb, &S);
  return gc_upto(av, S.sum);
}

#if 0
/* Working version, keep! */
/***********************************************************************/
/*                        SIMPLEX ENUM Claude                          */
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
 * ============================================================ */

typedef struct {
    long n;      /* dimension */
    GEN  verts;  /* t_MAT, n+1 columns: all vertices */
    GEN  v0;     /* t_COL, length n: base vertex = verts[,1] */
    GEN  fun;    /* user function taking Vec of Ints. */
    long m;      /* optional scaling */
    GEN  Minv;   /* t_MAT, n x n: inverse of edge matrix */
} Simplex;

/* ============================================================
 * Bounding box of the simplex projected onto coordinate `coord`.
 * Returns [ceil(min_over_vertices), floor(max_over_vertices)].
 * Always a valid enclosing integer range for that coordinate.
 * ============================================================ */
static GEN vertex_bounds(const Simplex *S, long coord)
{
    pari_sp av = avma;
    long np1 = lg(S->verts) - 1;
    GEN lo = gel(gel(S->verts, 1), coord);
    GEN hi = lo;
    for (long i = 2; i <= np1; i++) {
        GEN v = gel(gel(S->verts, i), coord);
        if (gcmp(v, lo) < 0) lo = v;
        if (gcmp(v, hi) > 0) hi = v;
    }
    return gc_GEN(av, mkvec2(gceil(lo), gfloor(hi)));
}

/* ============================================================
 * Exact bounds for x[depth] when ALL other coordinates are fixed.
 *
 * plam[j] = sum_{k=1}^{depth-1} Minv[j,k] * (xfix[k] - v0[k])
 * psum    = sum_{j=1}^{n} plam[j]
 *
 * These are maintained incrementally by the caller, so this
 * function costs O(n) instead of O(n^2).
 *
 * For each constraint j:
 *   c_j = Minv[j, depth]
 *   r_j = plam[j]   (already computed)
 *
 *   lam_j = c_j*(x[depth]-v0[depth]) + r_j >= 0
 *
 *   c_j > 0: x[depth] >= v0[depth] - r_j/c_j
 *   c_j < 0: x[depth] <= v0[depth] - r_j/c_j
 *   c_j = 0: r_j must be >= 0 or slice is empty
 *
 * Sum constraint: C*(x[depth]-v0[depth]) + R <= 1
 *   C = sum_j c_j,  R = psum
 *   C > 0: x[depth] <= v0[depth] + (1-R)/C
 *   C < 0: x[depth] >= v0[depth] + (1-R)/C
 *   C = 0: R <= 1 must hold or slice is empty
 *
 * Returns [ceil(lo), floor(hi)]; empty if lo > hi.
 * ============================================================ */
static GEN exact_innermost_bounds(const Simplex *S, GEN plam, GEN psum,
                                   long depth)
{
    long n = S->n;
    pari_sp av = avma;

    GEN lo = NULL;
    GEN hi = NULL;

#define UPDATE_LO(val) \
    do { GEN _v=(val); lo=(lo==NULL)?_v:gmax(lo,_v); } while(0)
#define UPDATE_HI(val) \
    do { GEN _v=(val); hi=(hi==NULL)?_v:gmin(hi,_v); } while(0)
#define RETURN_EMPTY \
    do { GEN _r=cgetg(3,t_VEC); gel(_r,1)=gen_1; gel(_r,2)=gen_0; \
         return gc_GEN(av,_r); } while(0)

    GEN C = gen_0;
    GEN v0d = gel(S->v0, depth);

    for (long j = 1; j <= n; j++) {
        GEN c = gcoeff(S->Minv, j, depth);
        GEN r = gel(plam, j);  /* already accumulated by caller */

        long sc = gsigne(c);
        if (sc == 0) {
            if (gsigne(r) < 0) RETURN_EMPTY;
        } else {
            GEN bound = gsub(v0d, gdiv(r, c));
            if (sc > 0) UPDATE_LO(bound);
            else        UPDATE_HI(bound);
        }

        C = gadd(C, c);
    }

    /* psum plays the role of R = sum_j r_j */
    long sC = gsigne(C);
    if (sC == 0) {
        if (gcmp(psum, gen_1) > 0) RETURN_EMPTY;
    } else {
        GEN bound = gadd(v0d, gdiv(gsub(gen_1, psum), C));
        if (sC > 0) UPDATE_HI(bound);
        else        UPDATE_LO(bound);
    }

    GEN ilo = (lo == NULL) ? mkmoo() : gceil(lo);
    GEN ihi = (hi == NULL) ? mkoo()  : gfloor(hi);

    GEN res = cgetg(3, t_VEC);
    gel(res, 1) = ilo;
    gel(res, 2) = ihi;
    return gc_GEN(av, res);

#undef UPDATE_LO
#undef UPDATE_HI
#undef RETURN_EMPTY
}

/* ============================================================
 * Recursive sum over integer points in the simplex.
 *
 * depth goes from 1 up to n.
 * xfix[1..depth-1] are already set.
 *
 * plam[j] = sum_{k=1}^{depth-1} Minv[j,k] * (xfix[k] - v0[k])
 * psum    = sum_{j=1}^{n} plam[j]
 *
 * These are maintained in-place: updated before recursion,
 * restored after, so no allocation is needed per loop step.
 *
 * For depth < n:
 *   Use vertex_bounds(coord=depth) as the outer range.
 *   This is always valid (contains all integer points of the simplex
 *   projected onto that axis) but may be loose.
 *   Recurse; the innermost level prunes via exact bounds.
 *
 * For depth == n (innermost):
 *   Use exact_innermost_bounds with the precomputed plam/psum,
 *   which is exact and now costs O(n) instead of O(n^2).
 * ============================================================ */
static GEN inner_sum(const Simplex *S, GEN xfix, GEN plam, GEN psum,
                     long depth)
{
    pari_sp av = avma;
    long n = S->n;

    GEN bounds = (depth == n)
                 ? exact_innermost_bounds(S, plam, psum, depth)
                 : vertex_bounds(S, depth);

    GEN glo = gel(bounds, 1);
    GEN ghi = gel(bounds, 2);

    if (gcmp(glo, ghi) > 0) {
        set_avma(av);
        return gen_0;
    }

    /* Precompute Minv column for this depth: col[j] = Minv[j, depth].
     * We step plam[j] by col[j] each iteration, avoiding a gmul per step. */
    GEN col = cgetg(n + 1, t_VEC);
    for (long j = 1; j <= n; j++)
        gel(col, j) = gcoeff(S->Minv, j, depth);

    GEN v0d = gel(S->v0, depth);
    GEN total = gen_0;

    /* Initialize plam/psum for k = glo */
    GEN delta = gsub(glo, v0d);
    GEN csum = gen_0;
    for (long j = 1; j <= n; j++) {
        GEN inc = gmul(gel(col, j), delta);
        gel(plam, j) = gadd(gel(plam, j), inc);
        csum = gadd(csum, inc);
    }
    psum = gadd(psum, csum);

    for (GEN k = glo; gcmp(k, ghi) <= 0; k = addis(k, 1)) {
        pari_sp av2 = avma;
        gel(xfix, depth) = k;

        GEN contrib;
        if (depth == n) {
            GEN pt = gcopy(xfix);
            contrib = closure_callgen1(S->fun,
                        S->m == 1 ? pt : gdivgs(pt, S->m));
        } else {
            contrib = inner_sum(S, xfix, plam, psum, depth + 1);
        }

        total = gc_upto(av2, gadd(total, contrib));

        /* Step plam[j] += col[j], psum += sum(col) for next iteration.
         * Do this after the call so that on the last iteration we don't
         * corrupt plam for the caller's restore (we restore below). */
        if (gcmp(k, ghi) < 0) {
            GEN step_sum = gen_0;
            for (long j = 1; j <= n; j++) {
                gel(plam, j) = gadd(gel(plam, j), gel(col, j));
                step_sum = gadd(step_sum, gel(col, j));
            }
            psum = gadd(psum, step_sum);
        }
    }

    /* Restore plam and psum to their values on entry.
     * We added delta + (count-1)*1 = (ghi - v0d) total per column.
     * Net change = (ghi - v0d) * col[j].  Subtract it back. */
    GEN net = gsub(ghi, v0d);
    for (long j = 1; j <= n; j++)
        gel(plam, j) = gsub(gel(plam, j), gmul(gel(col, j), net));
    /* (psum restore not needed: caller passed it by value) */

    return gc_GEN(av, total);
}

GEN
sumsimplexClaude(GEN verts, GEN fun, long m)
{
    pari_sp av = avma;
    long n = nbrows(verts);
    Simplex S;
    if (lg(verts) != n + 2)
        pari_err(e_MISC, "simplex_init: need n+1 vertices in R^n");
    if (m < 0) m = -m; if (!m) m = 1;
    if (m != 1) verts = gmulsg(m, verts);
    S.n = n;
    S.verts = verts;
    S.v0 = gel(verts, 1);
    S.fun = fun;
    S.m = m;
    GEN M = cgetg(n + 1, t_MAT);
    for (long i = 1; i <= n; i++)
        gel(M, i) = gsub(gel(verts, i + 1), S.v0);
    S.Minv = ginv(M);
    GEN res = inner_sum(&S, zerovec(n), zerovec(n), gen_0, 1);
    return gc_upto(av, res);
}
#endif

/***********************************************************************/
/*                        SIMPLEX ENUM Claude                          */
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
 * ============================================================ */

typedef struct {
    long n;        /* dimension */
    GEN  verts;    /* t_MAT, n+1 columns: all vertices */
    GEN  v0;       /* t_COL, length n: base vertex = verts[,1] */
    GEN  fun;      /* user function taking Vec of Ints. */
    long m;        /* optional scaling */
    GEN  Minv;     /* t_MAT, n x n: inverse of edge matrix */
    GEN  colsums;  /* t_VEC, length n: colsums[d] = sum_j Minv[j,d] */
} Simplex;

/* ============================================================
 * Bounding box of the simplex projected onto coordinate `coord`.
 * Returns [ceil(min_over_vertices), floor(max_over_vertices)].
 * Always a valid enclosing integer range for that coordinate.
 * ============================================================ */
static GEN vertex_bounds(const Simplex *S, long coord)
{
    pari_sp av = avma;
    long np1 = lg(S->verts) - 1;
    GEN lo = gel(gel(S->verts, 1), coord);
    GEN hi = lo;
    for (long i = 2; i <= np1; i++) {
        GEN v = gel(gel(S->verts, i), coord);
        if (gcmp(v, lo) < 0) lo = v;
        if (gcmp(v, hi) > 0) hi = v;
    }
    return gc_GEN(av, mkvec2(gceil(lo), gfloor(hi)));
}

/* ============================================================
 * Exact bounds for x[depth] when ALL other coordinates are fixed.
 *
 * plam[j] = sum_{k=1}^{depth-1} Minv[j,k] * (xfix[k] - v0[k])
 * psum    = sum_{j=1}^{n} plam[j]
 *
 * For each constraint j:
 *   c_j = Minv[j, depth]
 *   lam_j = c_j*(x[depth]-v0[depth]) + plam[j] >= 0
 *   c_j > 0: x[depth] >= v0[depth] - plam[j]/c_j
 *   c_j < 0: x[depth] <= v0[depth] - plam[j]/c_j
 *   c_j = 0: plam[j] must be >= 0 or slice is empty
 *
 * Sum constraint: C*(x[depth]-v0[depth]) + psum <= 1
 *   C = sum_j c_j = colsums[depth]
 *   C > 0: x[depth] <= v0[depth] + (1-psum)/C
 *   C < 0: x[depth] >= v0[depth] + (1-psum)/C
 *   C = 0: psum <= 1 must hold or slice is empty
 *
 * Returns [ceil(lo), floor(hi)]; empty if lo > hi.
 * ============================================================ */
static GEN exact_innermost_bounds(const Simplex *S, GEN plam, GEN psum,
                                   long depth)
{
    long n = S->n;
    pari_sp av = avma;

    GEN lo = NULL;
    GEN hi = NULL;

#define UPDATE_LO(val) \
    do { GEN _v=(val); lo=(lo==NULL)?_v:gmax(lo,_v); } while(0)
#define UPDATE_HI(val) \
    do { GEN _v=(val); hi=(hi==NULL)?_v:gmin(hi,_v); } while(0)
#define RETURN_EMPTY \
    do { GEN _r=cgetg(3,t_VEC); gel(_r,1)=gen_1; gel(_r,2)=gen_0; \
         return gc_GEN(av,_r); } while(0)

    GEN v0d = gel(S->v0, depth);

    for (long j = 1; j <= n; j++) {
        GEN c = gcoeff(S->Minv, j, depth);
        GEN r = gel(plam, j);

        long sc = gsigne(c);
        if (sc == 0) {
            if (gsigne(r) < 0) RETURN_EMPTY;
        } else {
            GEN bound = gsub(v0d, gdiv(r, c));
            if (sc > 0) UPDATE_LO(bound);
            else        UPDATE_HI(bound);
        }
    }

    /* Use precomputed column sum for C = sum_j Minv[j, depth]. */
    GEN C = gel(S->colsums, depth);
    long sC = gsigne(C);
    if (sC == 0) {
        if (gcmp(psum, gen_1) > 0) RETURN_EMPTY;
    } else {
        GEN bound = gadd(v0d, gdiv(gsub(gen_1, psum), C));
        if (sC > 0) UPDATE_HI(bound);
        else        UPDATE_LO(bound);
    }

    GEN ilo = (lo == NULL) ? mkmoo() : gceil(lo);
    GEN ihi = (hi == NULL) ? mkoo()  : gfloor(hi);

    GEN res = cgetg(3, t_VEC);
    gel(res, 1) = ilo;
    gel(res, 2) = ihi;
    return gc_GEN(av, res);

#undef UPDATE_LO
#undef UPDATE_HI
#undef RETURN_EMPTY
}

/* ============================================================
 * Recursive sum over integer points in the simplex.
 *
 * depth goes from 1 up to n.
 * xfix[1..depth-1] are already set.
 *
 * plam[j] = sum_{k=1}^{depth-1} Minv[j,k] * (xfix[k] - v0[k])
 * psum    = sum_{j=1}^{n} plam[j]
 *
 * These are maintained in-place: updated before recursion,
 * restored after, so no allocation is needed per loop step.
 *
 * For depth < n: use vertex_bounds (correct outer enclosure).
 * For depth == n: use exact_innermost_bounds (tight, O(n)).
 *
 * The stepping loop uses precomputed colsums[depth] instead of
 * re-summing col[j] on every iteration.
 * ============================================================ */
static GEN inner_sum(const Simplex *S, GEN xfix, GEN plam, GEN psum,
                     long depth)
{
    pari_sp av = avma;
    long n = S->n;

    GEN bounds = (depth == n)
                 ? exact_innermost_bounds(S, plam, psum, depth)
                 : vertex_bounds(S, depth);

    GEN glo = gel(bounds, 1);
    GEN ghi = gel(bounds, 2);

    if (gcmp(glo, ghi) > 0) {
        set_avma(av);
        return gen_0;
    }

    /* Precompute Minv column for this depth: col[j] = Minv[j, depth]. */
    GEN col = cgetg(n + 1, t_VEC);
    for (long j = 1; j <= n; j++)
        gel(col, j) = gcoeff(S->Minv, j, depth);

    /* Precomputed sum of col[j] = colsums[depth]; avoids re-summing
     * n values on every iteration of the loop below. */
    GEN colsum = gel(S->colsums, depth);

    GEN v0d  = gel(S->v0, depth);
    GEN total = gen_0;

    /* Initialize plam/psum for k = glo. */
    GEN delta = gsub(glo, v0d);
    for (long j = 1; j <= n; j++)
        gel(plam, j) = gadd(gel(plam, j), gmul(gel(col, j), delta));
    psum = gadd(psum, gmul(colsum, delta));

    for (GEN k = glo; gcmp(k, ghi) <= 0; k = addis(k, 1)) {
        pari_sp av2 = avma;
        gel(xfix, depth) = k;

        GEN contrib;
        if (depth == n) {
            GEN pt = gcopy(xfix);
            contrib = closure_callgen1(S->fun,
                        S->m == 1 ? pt : gdivgs(pt, S->m));
        } else {
            contrib = inner_sum(S, xfix, plam, psum, depth + 1);
        }

        total = gc_upto(av2, gadd(total, contrib));

        if (gcmp(k, ghi) < 0) {
            for (long j = 1; j <= n; j++)
                gel(plam, j) = gadd(gel(plam, j), gel(col, j));
            psum = gadd(psum, colsum);
        }
    }

    /* Restore plam: net change was (ghi - v0d) * col[j] per row. */
    GEN net = gsub(ghi, v0d);
    for (long j = 1; j <= n; j++)
        gel(plam, j) = gsub(gel(plam, j), gmul(gel(col, j), net));

    return gc_GEN(av, total);
}

GEN
sumsimplexClaude(GEN verts, GEN fun, long m)
{
    pari_sp av = avma;
    long n = nbrows(verts);
    Simplex S;
    if (lg(verts) != n + 2)
        pari_err(e_MISC, "simplex_init: need n+1 vertices in R^n");
    if (m < 0) m = -m; if (!m) m = 1;
    if (m != 1) verts = gmulsg(m, verts);
    S.n     = n;
    S.verts = verts;
    S.v0    = gel(verts, 1);
    S.fun   = fun;
    S.m     = m;
    GEN M = cgetg(n + 1, t_MAT);
    for (long i = 1; i <= n; i++)
        gel(M, i) = gsub(gel(verts, i + 1), S.v0);
    S.Minv = ginv(M);

    /* Precompute column sums of Minv: colsums[d] = sum_j Minv[j,d].
     * Used in exact_innermost_bounds and the stepping loop. */
    S.colsums = cgetg(n + 1, t_VEC);
    for (long d = 1; d <= n; d++) {
        GEN s = gen_0;
        for (long j = 1; j <= n; j++)
            s = gadd(s, gcoeff(S.Minv, j, d));
        gel(S.colsums, d) = s;
    }

    GEN res = inner_sum(&S, zerovec(n), zerovec(n), gen_0, 1);
    return gc_upto(av, res);
}


GEN
sumsimplex(GEN V, GEN fun, long m)
{ return sumsimplexClaude(V, fun, m); }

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
