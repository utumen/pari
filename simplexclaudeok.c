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
