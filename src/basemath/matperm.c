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
/*                            SIMPLEX ENUM                             */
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
    gel(A, k) = normal; gel(b, k) = dot(normal, gel(F, 1));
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
      cb(x, data);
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

#if 0
static void
rec_enum_cb2(GEN x, GEN A, GEN b, GEN perm, long n,
            void (*cb)(GEN, void*), void *data)
{ return rec_enum_cb_start(2, x, A, b, perm, n, cb, data); }
#endif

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
  GEN val;
  /* copy coordinates into reusable gx (no allocation) */
  for (long i = 1; i <= S->n; i++) S->gx[S->perm[i]] = p[i];
  val = closure_callgen1(S->fun, gdivgs(vecsmall_to_vec(S->gx), S->m));
  S->sum = gadd(S->sum, val);
}

GEN
sumsimplex(GEN V, GEN fun, long m)
{
  long n = lg(V) - 1;
  pari_sp av = avma;
  FunData S;
  if (m < 0) m = -m; if (!m) m = 1;
  S.n = n;
  S.gx = cgetg(n+1, t_VECSMALL);
  S.sum = gen_0;
  S.perm = compute_perm(V);
  S.fun = fun;
  S.m = m;
  if (m != 1) V = gmulsg(m, V);
  enumerate_simplex_points_cb(V, fun_cb, &S);
  return gc_upto(av, S.sum);
}
