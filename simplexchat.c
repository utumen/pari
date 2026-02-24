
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

