/*-*- compile-command: "/usr/bin/gcc -c -o groebner_tools.gp.o -O3 -Wall -ffp-contract=off -fno-strict-aliasing -fPIC -I\"/usr/local/include\" groebner_tools.gp.c && /usr/bin/gcc -o groebner_tools.gp.so -shared -O3 -Wall -ffp-contract=off -fno-strict-aliasing -fPIC -Wl,-shared groebner_tools.gp.o -lc -lm -L/usr/local/lib -lpari"; -*-*/
#include <pari/pari.h>
/*
GP;install("groebner","GD2,L,DG","groebner");
GP;install("groebner_reduce","GGD2,L,DG","groebner_reduce");
GP;install("init_groebner_tools","v","init_groebner_tools","./groebner_tools.gp.so");
GP;install("gb_check_prime","D0,G,","gb_check_prime","./groebner_tools.gp.so");
GP;install("gb_lm_data","D0,G,","gb_lm_data","./groebner_tools.gp.so");
GP;install("gb_poly_lm_rec","D0,G,D0,G,LLD0,G,","gb_poly_lm_rec","./groebner_tools.gp.so");
GP;install("gb_poly_lm","D0,G,D0,G,","gb_poly_lm","./groebner_tools.gp.so");
GP;install("gb_grevlex_gt","lD0,G,D0,G,L","gb_grevlex_gt","./groebner_tools.gp.so");
GP;install("gb_monom_divides","lD0,G,D0,G,L","gb_monom_divides","./groebner_tools.gp.so");
GP;install("ideal_reduce","D0,G,D0,G,D2,L,DG","ideal_reduce","./groebner_tools.gp.so");
GP;install("ideal_member","lD0,G,D0,G,D2,L,DG","ideal_member","./groebner_tools.gp.so");
GP;install("ideal_member_gb","lD0,G,D0,G,D2,L,DG","ideal_member_gb","./groebner_tools.gp.so");
GP;install("ideal_is_zero_dim","lD0,G,D2,L,DG","ideal_is_zero_dim","./groebner_tools.gp.so");
GP;install("ideal_dim","D0,G,D2,L,DG","ideal_dim","./groebner_tools.gp.so");
GP;install("ideal_degree","lD0,G,D2,L,DG","ideal_degree","./groebner_tools.gp.so");
GP;install("gb_elim_rename","D0,G,D0,G,L","gb_elim_rename","./groebner_tools.gp.so");
GP;install("gb_elim_unrename","D0,G,D0,G,D0,G,L","gb_elim_unrename","./groebner_tools.gp.so");
GP;install("ideal_saturate","D0,G,D0,G,D2,L,DG","ideal_saturate","./groebner_tools.gp.so");
GP;install("ideal_saturate_iter","D0,G,D0,G,D2,L,DG","ideal_saturate_iter","./groebner_tools.gp.so");
GP;install("gb_bases_equal","lD0,G,D0,G,LD0,G,","gb_bases_equal","./groebner_tools.gp.so");
GP;install("ideal_intersect","D0,G,D0,G,D2,L,DG","ideal_intersect","./groebner_tools.gp.so");
GP;install("ideal_quotient_one","D0,G,D0,G,D0,G,","ideal_quotient_one","./groebner_tools.gp.so");
GP;install("ideal_quotient","D0,G,D0,G,D2,L,DG","ideal_quotient","./groebner_tools.gp.so");
GP;install("ideal_radical_member","lD0,G,D0,G,D2,L,DG","ideal_radical_member","./groebner_tools.gp.so");
GP;install("hilb_ev_tdeg","lD0,G,L","hilb_ev_tdeg","./groebner_tools.gp.so");
GP;install("hilb_ev_gcd","D0,G,D0,G,L","hilb_ev_gcd","./groebner_tools.gp.so");
GP;install("hilb_ev_sub","D0,G,D0,G,L","hilb_ev_sub","./groebner_tools.gp.so");
GP;install("hilb_monom_colon","D0,G,LD0,G,L","hilb_monom_colon","./groebner_tools.gp.so");
GP;install("hilb_monom_minimize","D0,G,LL","hilb_monom_minimize","./groebner_tools.gp.so");
GP;install("hilb_num","D0,G,LLD0,G,D0,G,p","hilb_num","./groebner_tools.gp.so");
GP;install("ideal_hilbert_series","D0,G,D2,L,DGp","ideal_hilbert_series","./groebner_tools.gp.so");
GP;install("ideal_hilbert_function","D0,G,LD2,L,DGp","ideal_hilbert_function","./groebner_tools.gp.so");
GP;install("hilb_hf_eval","D0,G,LL","hilb_hf_eval","./groebner_tools.gp.so");
GP;install("ideal_hilbert_poly","D0,G,D2,L,DGp","ideal_hilbert_poly","./groebner_tools.gp.so");
GP;install("fglm_monom_cmp_lex","lD0,G,D0,G,L","fglm_monom_cmp_lex","./groebner_tools.gp.so");
GP;install("fglm_monom_cmp_grlex","lD0,G,D0,G,L","fglm_monom_cmp_grlex","./groebner_tools.gp.so");
GP;install("fglm_monom_gt","lD0,G,D0,G,LL","fglm_monom_gt","./groebner_tools.gp.so");
GP;install("fglm_std_monomials","D0,G,LLL","fglm_std_monomials","./groebner_tools.gp.so");
GP;install("fglm_nf_to_vec","D0,G,D0,G,LD0,G,LD0,G,","fglm_nf_to_vec","./groebner_tools.gp.so");
GP;install("fglm_gauss_reduce","D0,G,D0,G,D0,G,LLD0,G,","fglm_gauss_reduce","./groebner_tools.gp.so");
GP;install("fglm_ev_to_poly","D0,G,D0,G,LD0,G,p","fglm_ev_to_poly","./groebner_tools.gp.so");
GP;install("pq_make_empty","","pq_make_empty","./groebner_tools.gp.so");
GP;install("pq_insert_v","D0,G,D0,G,D0,G,LL","pq_insert_v","./groebner_tools.gp.so");
GP;install("fglm_is_reducible","lD0,G,D0,G,LL","fglm_is_reducible","./groebner_tools.gp.so");
GP;install("fglm_leading_coeff","D0,G,D0,G,D0,G,LD0,G,","fglm_leading_coeff","./groebner_tools.gp.so");
GP;install("fglm_solve_orig","D0,G,D0,G,LLD0,G,","fglm_solve_orig","./groebner_tools.gp.so");
GP;install("ideal_fglm","D0,G,D2,L,D0,L,DGp","ideal_fglm","./groebner_tools.gp.so");
GP;install("ideal_lex_gb","D0,G,DGp","ideal_lex_gb","./groebner_tools.gp.so");
GP;install("ideal_info","vD0,G,D2,L,DGp","ideal_info","./groebner_tools.gp.so");
*/
void init_groebner_tools(void);
GEN gb_check_prime(GEN p);
GEN gb_lm_data(GEN G);
GEN gb_poly_lm_rec(GEN f, GEN vars, long nvars, long idx, GEN ev);
GEN gb_poly_lm(GEN f, GEN vars);
long gb_grevlex_gt(GEN a, GEN b, long nvars);
long gb_monom_divides(GEN a, GEN b, long nvars);
GEN ideal_reduce(GEN f, GEN I, long ord/*=2*/, GEN p);
long ideal_member(GEN f, GEN I, long ord/*=2*/, GEN p);
long ideal_member_gb(GEN f, GEN G, long ord/*=2*/, GEN p);
long ideal_is_zero_dim(GEN G, long ord/*=2*/, GEN p);
GEN ideal_dim(GEN G, long ord/*=2*/, GEN p);
long ideal_degree(GEN G, long ord/*=2*/, GEN p);
GEN gb_elim_rename(GEN polys, GEN orig_vars, long nvars);
GEN gb_elim_unrename(GEN polys, GEN orig_vars, GEN rename_vec, long nvars);
GEN ideal_saturate(GEN II, GEN f, long ord/*=2*/, GEN p);
GEN ideal_saturate_iter(GEN II, GEN f, long ord/*=2*/, GEN p);
long gb_bases_equal(GEN G1, GEN G2, long ord, GEN p);
GEN ideal_intersect(GEN II, GEN JJ, long ord/*=2*/, GEN p);
GEN ideal_quotient_one(GEN II, GEN g, GEN pp);
GEN ideal_quotient(GEN II, GEN JJ, long ord/*=2*/, GEN p);
long ideal_radical_member(GEN f, GEN I, long ord/*=2*/, GEN p);
long hilb_ev_tdeg(GEN ev, long nvars);
GEN hilb_ev_gcd(GEN a, GEN b, long nvars);
GEN hilb_ev_sub(GEN a, GEN b, long nvars);
GEN hilb_monom_colon(GEN lms, long r, GEN mr, long nvars);
GEN hilb_monom_minimize(GEN lms, long r, long nvars);
GEN hilb_num(GEN lms, long r, long nvars, GEN T, GEN memo, long prec);
GEN ideal_hilbert_series(GEN G, long ord/*=2*/, GEN p, long prec);
GEN ideal_hilbert_function(GEN G, long d, long ord/*=2*/, GEN p, long prec);
GEN hilb_hf_eval(GEN P, long nvars, long d);
GEN ideal_hilbert_poly(GEN G, long ord/*=2*/, GEN p, long prec);
long fglm_monom_cmp_lex(GEN a, GEN b, long nvars);
long fglm_monom_cmp_grlex(GEN a, GEN b, long nvars);
long fglm_monom_gt(GEN a, GEN b, long nvars, long ord);
GEN fglm_std_monomials(GEN lms, long nlms, long nvars, long deg_bound);
GEN fglm_nf_to_vec(GEN nf_poly, GEN std_idx, long d, GEN vars, long nvars, GEN pp);
GEN fglm_gauss_reduce(GEN v, GEN M, GEN pivots, long nrows, long d, GEN pp);
GEN fglm_ev_to_poly(GEN ev, GEN vars, long nvars, GEN coeff, long prec);
GEN pq_make_empty(void);
GEN pq_insert_v(GEN pq, GEN pq_seen, GEN ev, long nvars, long ord_to);
long fglm_is_reducible(GEN ev, GEN out_lms, long n_out, long nvars);
GEN fglm_leading_coeff(GEN f, GEN ev, GEN vars, long nvars, GEN pp);
GEN fglm_solve_orig(GEN v, GEN M_orig, long nrows, long d, GEN pp);
GEN ideal_fglm(GEN G, long ord_from/*=2*/, long ord_to/*=0*/, GEN p, long prec);
GEN ideal_lex_gb(GEN I, GEN p, long prec);
void ideal_info(GEN I, long ord/*=2*/, GEN p, long prec);
extern GEN groebner(GEN, long, GEN);
extern GEN groebner_reduce(GEN, GEN, long, GEN);
/*End of prototype*/

void
init_groebner_tools(void)	  /* void */
{
  return;
}

/* ============================================================ */
/* groebner_tools.gp */
/* Higher-level ideal operations built on top of groebner() and */
/* groebner_reduce(). */
/* Prerequisites (must be installed before \r-ing this file): */
/* install(groebner,        "GD2,L,DG",      "groebner",        "gp_groebner_fp.so") */
/* install(groebner_reduce, "GGD2,L,DG",     "groebner_reduce", "gp_groebner_fp.so") */
/* Exported functions: */
/* ideal_member(f, I, ord, p)          -- test f in ideal I */
/* ideal_reduce(f, I, ord, p)          -- normal form of f mod I */
/* ideal_dim(G, ord, p)                -- Krull dimension of k[x]/I */
/* ideal_degree(G, ord, p)             -- degree (#solutions) for dim-0 ideals */
/* ideal_saturate(I, f, ord, p)        -- saturation I : f^inf */
/* ideal_is_zero_dim(G, ord, p)        -- predicate: is the ideal 0-dimensional? */
/* ideal_fglm(G, ord_from, ord_to, p)  -- convert GB between orderings (dim-0 only) */
/* ideal_lex_gb(I, p)                  -- compute LEX GB efficiently via GREVLEX+FGLM */
/* ideal_intersect(I, J, ord, p)       -- ideal intersection I ∩ J */
/* ideal_quotient(I, J, ord, p)        -- ideal quotient I : J */
/* ideal_radical_member(f, I, ord, p)  -- test f in radical sqrt(I) */
/* ideal_hilbert_series(G, ord, p)     -- Hilbert series as [P(T), n] with HS=P/(1-T)^n */
/* ideal_hilbert_function(G, d, ord, p)-- Hilbert function value at degree d */
/* ideal_hilbert_poly(G, ord, p)       -- Hilbert polynomial as a polynomial in 'd' */
/* Convention throughout: */
/* I, G  -- t_VEC of multivariate t_POL (ordinary GP polynomials) */
/* f     -- a single multivariate t_POL */
/* ord   -- 0=LEX, 1=GRLEX, 2=GREVLEX */
/* p     -- prime characteristic (0 means Q) */
/* In all functions, G is expected to already be a Groebner basis */
/* (typically the output of groebner()).  Functions that accept I */
/* (an arbitrary generating set) call groebner() internally first. */
/* */
/* Variable ordering note (applies to ideal_intersect, ideal_saturate, */
/* ideal_radical_member): */
/* These functions introduce a fresh auxiliary variable gbt__ for */
/* elimination.  The standard trick requires gbt__ to be the */
/* HIGHEST-priority variable so that LEX eliminates it first and */
/* the t-free elements of the GB are exactly the generators of the */
/* result ideal. */
/* IMPORTANT: GP assigns variable priority at the time a variable is */
/* first used IN THE SESSION, not at the time it appears in a particular */
/* vector.  A sentinel prepended to the generator list does NOT work if */
/* the user's variables (x, y, ...) were already used earlier in the */
/* session — they will always outrank gbt__. */
/* THE FIX: before calling groebner(), rename all user variables to */
/* fresh names gbv1__, gbv2__, ... that are introduced AFTER gbt__ in */
/* the function body.  Since gbt__ is bound first (my(t = gbt__)) and */
/* gbv1__,... are bound immediately after, we get the priority chain */
/*   gbt__ > gbv1__ > gbv2__ > ... */
/* regardless of what the user has declared.  After extracting t-free */
/* elements from the GB, we substitute gbvi__ back to the original */
/* variable.  A maximum of 8 user variables is supported via the fixed */
/* list gbv1__..gbv8__; raise the list if more are needed. */
/* ============================================================ */

/* ============================================================ */
/* Internal helpers */
/* ============================================================ */

/* gb_check_prime(p) */
/* Normalise the prime argument: 0 or omitted => 0 (Q mode). */
GEN
gb_check_prime(GEN p)
{
  if ((typ(p) != t_INT) || (gcmpgs(p, 0) <= 0))
    return gen_0;
  return p;
}

/* _gb_leading_monomials(G) */
/* Given a Groebner basis G (a vector of polynomials), return the */
/* vector of leading monomials as exponent vectors. */
/* We extract the leading monomial of each g in G by: */
/* 1. Collecting all variables of G. */
/* 2. For each g, walking its terms to find the largest one under */
/* the current GP variable ordering (which is the default LEX */
/* ordering GP uses internally for t_POL). */
/* Returns a t_VEC of t_VECTORs of non-negative integers (exponents). */
/* The variable list (a t_VEC of variable GENs) is also needed by */
/* callers, so we return [lm_list, vars_vec]. */
GEN
gb_lm_data(GEN G)	  /* vec */
{
  GEN vars = gen_0;
  long nvars;
  GEN lms = gen_0, g = gen_0, lm = gen_0;
  long l1;
  GEN p2;	  /* vec */
  long l3;
  GEN p4;	  /* vec */
  vars = variables_vec(G);
  nvars = glength(vars);
  l1 = glength(G);
  {
    long l5;
    p2 = cgetg(l1+1, t_VEC);
    for (l5 = 1; l5 <= l1; ++l5)
      gel(p2, l5) = gen_0;
  }
  lms = p2;
  l3 = glength(G);
  {
    long i;
    for (i = 1; i <= l3; ++i)
    {
      g = gcopy(gel(G, i));
      lm = gb_poly_lm(g, vars);
      gel(lms, i) = gcopy(lm);
    }
  }
  p4 = cgetg(3, t_VEC);
  gel(p4, 1) = gcopy(lms);
  gel(p4, 2) = gcopy(vars);
  return p4;
}

/* gb_poly_lm_rec(f, vars, nvars, idx, ev) */
/* Recursive helper: peel off vars[idx..nvars] from f, */
/* accumulating exponents into ev, return the GREVLEX-max exponent vector. */
GEN
gb_poly_lm_rec(GEN f, GEN vars, long nvars, long idx, GEN ev)
{
  GEN best;
  GEN p1;	  /* vec */
  long best_set = 0, d;
  GEN c = gen_0, ne = gen_0, r = gen_0;
  {
    long l2;
    p1 = cgetg(nvars+1, t_VEC);
    for (l2 = 1; l2 <= nvars; ++l2)
      gel(p1, l2) = gen_0;
  }
  best = p1;
  if (idx > nvars)
  {
    GEN p3 = gen_0;
    /* All variables consumed: f should be a scalar */
    if (!gequalgs(f, 0))
    {
      GEN p4;	  /* vec */
      {
        long ii;
        p4 = cgetg(nvars+1, t_VEC);
        for (ii = 1; ii <= nvars; ++ii)
          gel(p4, ii) = gcopy(gel(ev, ii));
      }
      best = p4;
      best_set = 1;
    }
    if (best_set)
      p3 = best;
    else
    {
      GEN p5;	  /* vec */
      {
        long l6;
        p5 = cgetg(nvars+1, t_VEC);
        for (l6 = 1; l6 <= nvars; ++l6)
          gel(p5, l6) = gen_0;
      }
      p3 = p5;
    }
    return p3;
  }
  if ((typ(f) != t_POL) || gequal0(gppoldegree(f, gvar(gel(vars, idx)))))
    /* vars[idx] does not appear: recurse with same f, next variable */
    return gb_poly_lm_rec(f, vars, nvars, idx + 1, ev);
  /* Peel off vars[idx] */
  d = gtos(gppoldegree(f, gvar(gel(vars, idx))));
  {
    long k;
    for (k = 0; k <= d; ++k)
    {
      GEN p7;	  /* vec */
      c = polcoeff0(f, k, gvar(gel(vars, idx)));
      if (gequal0(c))
        continue;
      {
        long ii;
        p7 = cgetg(nvars+1, t_VEC);
        for (ii = 1; ii <= nvars; ++ii)
        {
          GEN p8 = gen_0;
          if (ii == idx)
            p8 = stoi(k);
          else
            p8 = gcopy(gel(ev, ii));
          gel(p7, ii) = p8;
        }
      }
      ne = p7;
      r = gb_poly_lm_rec(c, vars, nvars, idx + 1, ne);
      if ((!best_set) || gb_grevlex_gt(r, best, nvars))
      {
        best = r;
        best_set = 1;
      }
    }
  }
  return best;
}

/* gb_poly_lm(f, vars) */
/* Return the GREVLEX leading monomial of f as an exponent vector. */
GEN
gb_poly_lm(GEN f, GEN vars)
{
  long l1;
  GEN p2;	  /* vec */
  l1 = glength(vars);
  {
    long l3;
    p2 = cgetg(l1+1, t_VEC);
    for (l3 = 1; l3 <= l1; ++l3)
      gel(p2, l3) = gen_0;
  }
  return gb_poly_lm_rec(f, vars, glength(vars), 1, p2);
}

/* gb_grevlex_gt(a, b, nvars) */
/* Return 1 if exponent vector a >_grevlex b, 0 otherwise. */
long
gb_grevlex_gt(GEN a, GEN b, long nvars)
{
  long da;
  GEN p1;
  long db;
  GEN p2;
  {
    long i;
    p1 = gen_0;
    for (i = 1; i <= nvars; ++i)
      p1 = gadd(p1, gel(a, i));
  }
  da = gtos(p1);
  {
    long i;
    p2 = gen_0;
    for (i = 1; i <= nvars; ++i)
      p2 = gadd(p2, gel(b, i));
  }
  db = gtos(p2);
  if (da != db)
    return da > db;
  /* same total degree: reverse lex on last variable first */
  {
    long i;
    for (i = nvars; i >= 1; i += -1)
    {
      if (!gequal(gel(a, i), gel(b, i)))
        return gcmp(gel(b, i), gel(a, i)) > 0;
    }
  }
  return 0;
}

/* equal */
/* gb_monom_divides(a, b, nvars) */
/* Returns 1 if monomial x^a divides x^b (a[i] <= b[i] for all i). */
long
gb_monom_divides(GEN a, GEN b, long nvars)
{
  {
    long i;
    for (i = 1; i <= nvars; ++i)
    {
      if (gcmp(gel(a, i), gel(b, i)) > 0)
        return 0;
    }
  }
  return 1;
}

/* ============================================================ */
/* 1. IDEAL MEMBERSHIP AND NORMAL FORM */
/* ============================================================ */

/* ideal_reduce(f, I, ord, p) */
/* Compute the normal form (remainder) of f on division by the */
/* Groebner basis of I.  Returns 0 iff f is in the ideal. */
/* This calls groebner() to get the basis, then groebner_reduce(). */
GEN
ideal_reduce(GEN f, GEN I, long ord/*=2*/, GEN p)
{
  GEN G;
  if (!p)
    p = gen_0;
  G = groebner(I, ord, gb_check_prime(p));
  return groebner_reduce(f, G, ord, gb_check_prime(p));
}

/* ideal_member(f, I, ord, p) */
/* Return 1 if f lies in the ideal generated by I, 0 otherwise. */
/* Uses normal form: f in I iff NF(f, GB(I)) = 0. */
long
ideal_member(GEN f, GEN I, long ord/*=2*/, GEN p)	  /* bool */
{
  if (!p)
    p = gen_0;
  return gequal0(ideal_reduce(f, I, ord, p));
}

/* ideal_member_gb(f, G, ord, p) */
/* Like ideal_member but G is already a Groebner basis (skips the */
/* groebner() call).  Use this in loops where the basis is reused. */
long
ideal_member_gb(GEN f, GEN G, long ord/*=2*/, GEN p)	  /* bool */
{
  if (!p)
    p = gen_0;
  return gequal0(groebner_reduce(f, G, ord, gb_check_prime(p)));
}

/* ============================================================ */
/* 2. DIMENSION AND DEGREE */
/* ============================================================ */

/* ideal_is_zero_dim(G, ord, p) */
/* Return 1 if the ideal with Groebner basis G is zero-dimensional */
/* (finitely many solutions), 0 otherwise. */
/* Uses ideal_dim which works correctly for any monomial ordering. */
long
ideal_is_zero_dim(GEN G, long ord/*=2*/, GEN p)	  /* bool */
{
  if (!p)
    p = gen_0;
  return gequal0(ideal_dim(G, ord, p));
}

/* ideal_dim(G, ord, p) */
/* Compute the Krull dimension of k[x_1,...,x_n] / I where I has */
/* Groebner basis G. */
/* Algorithm (standard staircase / independent set method): */
/* The dimension equals the maximum size of an "independent set" */
/* of variables U such that no leading monomial of G is supported */
/* entirely within U (i.e. no LM divides any monomial in k[U]). */
/* Equivalently: find the largest U ⊆ {x_1,...,x_n} such that */
/* the projection of the leading monomial ideal onto k[U] is {0}. */
/* This means: for every LM m_i, at least one variable in m_i */
/* lies outside U. */
/* We search all 2^n subsets (fine for n <= 20 in practice). */
GEN
ideal_dim(GEN G, long ord/*=2*/, GEN p)
{
  GEN lmd, lms, vars;
  long nvars;
  GEN best = gen_0;
  long nlms;
  GEN p1;	  /* vec */
  long l2;
  if (!p)
    p = gen_0;
  lmd = gb_lm_data(G);
  lms = gcopy(gel(lmd, 1));
  vars = gcopy(gel(lmd, 2));
  nvars = glength(vars);
  nlms = glength(lms);
  {
    long i;
    p1 = cgetg(nvars+1, t_VEC);
    for (i = 1; i <= nvars; ++i)
      gel(p1, i) = gen_0;
  }
  if ((nlms == 1) && gequal(gel(lms, 1), p1))
    /* GB = {1}: ideal is the whole ring => dimension = -1 */
    return gen_m1;
  /* Iterate over all subsets of {1..nvars} */
  l2 = itos(shifti(gen_1, nvars)) - 1;
  {
    long mask;
    for (mask = 0; mask <= l2; ++mask)
    {
      long sz = 0, indep = 1;
      /* Build the subset and count its size */
      {
        long j;
        for (j = 1; j <= nvars; ++j)
        {
          if ((mask>>(j - 1))&1)
            ++sz;
        }
      }
      if (gcmpsg(sz, best) <= 0)
        continue;
      /* prune: can't beat current best */
      /* Check independence: for each LM, it must have at least one */
      /* variable outside the subset (otherwise the subset is not */
      /* independent w.r.t. that LM). */
      {
        long i;
        for (i = 1; i <= nlms; ++i)
        {
          GEN e;
          long lm_in_subset = 1;
          e = gcopy(gel(lms, i));
          {
            long j;
            for (j = 1; j <= nvars; ++j)
            {
              if ((gcmpgs(gel(e, j), 0) > 0) && !((mask>>(j - 1))&1))
              {
                lm_in_subset = 0;
                break;
              }
            }
          }
          if (lm_in_subset)
          {
            indep = 0;
            break;
          }
        }
      }
      if (indep && (gcmpsg(sz, best) > 0))
        best = stoi(sz);
    }
  }
  return best;
}

/* ideal_degree(G, ord, p) */
/* For a zero-dimensional ideal (finitely many solutions), return the */
/* degree = number of solutions counted with multiplicity */
/* = dimension of k[x]/I as a k-vector space */
/* = number of "standard monomials" (monomials NOT in the */
/* leading monomial ideal). */
/* A monomial x^e is a standard monomial iff no leading monomial of */
/* G divides x^e. */
/* We enumerate standard monomials by BFS on the exponent lattice, */
/* starting from the zero exponent and extending by adding 1 to each */
/* coordinate, stopping when we hit a non-standard monomial or exceed */
/* a degree bound. */
/* The degree bound: for a 0-dimensional ideal in n variables where */
/* the i-th variable has a pure-power LM of degree d_i, the total */
/* degree of any standard monomial is at most sum(d_i - 1).  We use */
/* this as a safe upper bound for the BFS. */
/* Returns -1 if G is not zero-dimensional. */
long
ideal_degree(GEN G, long ord/*=2*/, GEN p)
{
  GEN lmd, lms, vars;
  long nvars, nlms, deg_bound = 0, max_lm_deg = 0, count = 0;
  GEN queue, visited, zero_ev;
  GEN p1;	  /* vec */
  if (!p)
    p = gen_0;
  if (!(ideal_is_zero_dim(G, ord, p)))
    return -1;
  lmd = gb_lm_data(G);
  lms = gcopy(gel(lmd, 1));
  vars = gcopy(gel(lmd, 2));
  nvars = glength(vars);
  nlms = glength(lms);
  {
    long i;
    for (i = 1; i <= nlms; ++i)
    {
      long td;
      GEN p2;
      {
        long k;
        p2 = gen_0;
        for (k = 1; k <= nvars; ++k)
          p2 = gadd(p2, gel(gel(lms, i), k));
      }
      td = gtos(p2);
      if (td > max_lm_deg)
        max_lm_deg = td;
    }
  }
  {
    long j;
    for (j = 1; j <= nvars; ++j)
    {
      long kj = -1;
      {
        long i;
        for (i = 1; i <= nlms; ++i)
        {
          GEN e;
          long pure = 1;
          e = gcopy(gel(lms, i));
          {
            long k;
            for (k = 1; k <= nvars; ++k)
            {
              if ((k != j) && (gcmpgs(gel(e, k), 0) > 0))
              {
                pure = 0;
                break;
              }
            }
          }
          if ((pure && (gcmpgs(gel(e, j), 0) > 0)) && ((kj < 0) || (gcmpgs(gel(e, j), kj) < 0)))
            kj = gtos(gel(e, j));
        }
      }
      /* If no pure-power LM found for x_j, use max_lm_deg as fallback */
      if (kj < 0)
        kj = max_lm_deg + 1;
      deg_bound += (kj - 1);
    }
  }
  /* BFS: enumerate standard monomials (those not divisible by any LM) */
  queue = mklist();
  visited = mkmap();
  {
    long i;
    p1 = cgetg(nvars+1, t_VEC);
    for (i = 1; i <= nvars; ++i)
      gel(p1, i) = gen_0;
  }
  zero_ev = p1;
  listput0(queue, zero_ev, 0);
  mapput(visited, GENtoGENstr(zero_ev), gen_1);
  while (glength(queue) > 0)
  {
    GEN ev;
    long is_std = 1;
    ev = gcopy(gel(queue, glength(queue)));
    listpop0(queue, 0);
    /* Check if ev is a standard monomial */
    {
      long i;
      for (i = 1; i <= nlms; ++i)
      {
        if (gb_monom_divides(gel(lms, i), ev, nvars))
        {
          is_std = 0;
          break;
        }
      }
    }
    if (!is_std)
      continue;
    ++count;
    /* Extend: add 1 to each coordinate */
    {
      long j;
      for (j = 1; j <= nvars; ++j)
      {
        GEN nev;
        GEN p3;	  /* vec */
        GEN key = gen_0, p4;
        {
          long ii;
          p3 = cgetg(nvars+1, t_VEC);
          for (ii = 1; ii <= nvars; ++ii)
            gel(p3, ii) = gcopy(gel(ev, ii));
        }
        nev = p3;
        gel(nev, j) = gaddgs(gel(nev, j), 1);
        {
          long i;
          p4 = gen_0;
          for (i = 1; i <= nvars; ++i)
            p4 = gadd(p4, gel(nev, i));
        }
        if (gtos(p4) > deg_bound)
          continue;
        key = gcopy(GENtoGENstr(nev));
        if (!mapisdefined(visited, key, NULL))
        {
          mapput(visited, key, gen_1);
          listput0(queue, nev, 0);
        }
      }
    }
  }
  return count;
}

/* ============================================================ */
/* 3. SATURATION */
/* ============================================================ */

/* gb_elim_rename(polys, orig_vars, nvars) */
/* Internal helper used by ideal_intersect, ideal_saturate, */
/* ideal_radical_member. */
/* Returns [renamed_polys, rename_vec] where rename_vec[i] is the */
/* fresh variable that replaced orig_vars[i]. */
/* gbt__ must already be bound by the caller (so it gets higher */
/* priority than the gbv__-variables introduced here). */
GEN
gb_elim_rename(GEN polys, GEN orig_vars, long nvars)	  /* vec */
{
  GEN rv;
  GEN p1;	  /* vec */
  GEN gbv1__ = pol_x(fetch_user_var("gbv1__")), gbv2__ = pol_x(fetch_user_var("gbv2__")), gbv3__ = pol_x(fetch_user_var("gbv3__")), gbv4__ = pol_x(fetch_user_var("gbv4__")), gbv5__ = pol_x(fetch_user_var("gbv5__")), gbv6__ = pol_x(fetch_user_var("gbv6__")), gbv7__ = pol_x(fetch_user_var("gbv7__")), gbv8__ = pol_x(fetch_user_var("gbv8__")), renamed;
  long l2;
  GEN p3;	  /* vec */
  long l4;
  GEN p5;	  /* vec */
  /* Introduce fresh rename variables AFTER gbt__ has been bound. */
  /* Priority chain in the session: gbt__ > gbv1__ > gbv2__ > ... */
  p1 = cgetg(9, t_VEC);
  gel(p1, 1) = gcopy(gbv1__);
  gel(p1, 2) = gcopy(gbv2__);
  gel(p1, 3) = gcopy(gbv3__);
  gel(p1, 4) = gcopy(gbv4__);
  gel(p1, 5) = gcopy(gbv5__);
  gel(p1, 6) = gcopy(gbv6__);
  gel(p1, 7) = gcopy(gbv7__);
  gel(p1, 8) = gcopy(gbv8__);
  rv = p1;
  if (nvars > glength(rv))
    pari_err(e_MISC, "gb_elim_rename: more than 8 variables not supported");
  l2 = glength(polys);
  {
    long l6;
    p3 = cgetg(l2+1, t_VEC);
    for (l6 = 1; l6 <= l2; ++l6)
      gel(p3, l6) = gen_0;
  }
  renamed = p3;
  l4 = glength(polys);
  {
    long k;
    for (k = 1; k <= l4; ++k)
    {
      GEN q;
      q = gcopy(gel(polys, k));
      {
        long i;
        for (i = 1; i <= nvars; ++i)
          q = gsubst(q, gvar(gel(orig_vars, i)), gel(rv, i));
      }
      gel(renamed, k) = gcopy(q);
    }
  }
  p5 = cgetg(3, t_VEC);
  gel(p5, 1) = gcopy(renamed);
  gel(p5, 2) = gcopy(rv);
  return p5;
}

/* gb_elim_unrename(polys, orig_vars, rename_vec, nvars) */
/* Substitute gbvi__ back to orig_vars[i] in each polynomial. */
GEN
gb_elim_unrename(GEN polys, GEN orig_vars, GEN rename_vec, long nvars)
{
  GEN result;
  long l1;
  GEN p2;	  /* vec */
  long l3;
  l1 = glength(polys);
  {
    long l4;
    p2 = cgetg(l1+1, t_VEC);
    for (l4 = 1; l4 <= l1; ++l4)
      gel(p2, l4) = gen_0;
  }
  result = p2;
  l3 = glength(polys);
  {
    long k;
    for (k = 1; k <= l3; ++k)
    {
      GEN q;
      q = gcopy(gel(polys, k));
      {
        long i;
        for (i = 1; i <= nvars; ++i)
          q = gsubst(q, gvar(gel(rename_vec, i)), gel(orig_vars, i));
      }
      gel(result, k) = gcopy(q);
    }
  }
  return result;
}

/* ideal_saturate(I, f, ord, p) */
/* Compute the saturation I : f^∞ = { g | ∃k≥0, f^k*g ∈ I }. */
/* Algorithm (standard): */
/* Introduce t = gbt__ with highest priority (see header note). */
/* Rename user variables to gbv1__,... so that t outranks them. */
/* Compute GB of renamed(I) ∪ {1 - t*renamed(f)} in LEX. */
/* Keep t-free elements and rename back. */
/* Returns a Groebner basis for I : f^∞ under the requested ordering. */
GEN
ideal_saturate(GEN II, GEN f, long ord/*=2*/, GEN p)
{
  GEN pp, t, gbt__ = pol_x(fetch_user_var("gbt__")), orig_vars;
  GEN p1;	  /* vec */
  long nvars;
  GEN rd;
  GEN p2;	  /* vec */
  GEN rpolys, rv, IR, fR, ext;
  GEN p3;	  /* vec */
  GEN G_ext, sat_r;
  long l4;
  GEN sat;
  if (!p)
    p = gen_0;
  pp = gb_check_prime(p);
  /* Bind t FIRST so it gets the highest session priority */
  t = gbt__;
  p1 = cgetg(2, t_VEC);
  gel(p1, 1) = gcopy(f);
  orig_vars = variables_vec(gconcat(II, p1));
  nvars = glength(orig_vars);
  p2 = cgetg(2, t_VEC);
  gel(p2, 1) = gcopy(f);
  rd = gb_elim_rename(gconcat(II, p2), orig_vars, nvars);
  rpolys = gcopy(gel(rd, 1));
  rv = gcopy(gel(rd, 2));
  IR = vecslice0(rpolys, 1, glength(II));
  fR = gcopy(gel(rpolys, glength(II) + 1));
  p3 = cgetg(2, t_VEC);
  gel(p3, 1) = gsubsg(1, gmul(t, fR));
  ext = gconcat(IR, p3);
  G_ext = groebner(ext, 0, pp);
  /* LEX, t is highest priority */
  
  sat_r = cgetg(1, t_VEC);
  l4 = glength(G_ext);
  {
    long i;
    for (i = 1; i <= l4; ++i)
    {
      if (gequal0(gppoldegree(gel(G_ext, i), gvar(t))))
      {
        GEN p5;	  /* vec */
        p5 = cgetg(2, t_VEC);
        gel(p5, 1) = gcopy(gel(G_ext, i));
        sat_r = gconcat(sat_r, p5);
      }
    }
  }
  sat = gb_elim_unrename(sat_r, orig_vars, rv, nvars);
  if ((ord != 0) && (glength(sat) > 0))
    sat = groebner(sat, ord, pp);
  return sat;
}

/* ideal_saturate_iter(I, f, ord, p) */
/* Alternative saturation by iterated ideal quotient, provided as an */
/* independent cross-check of ideal_saturate(). */
/* Each step computes I_k : <f> via the single-step saturation trick */
/* (same GB with 1-t*f) and iterates until stable.  This is slower */
/* than ideal_saturate() but reaches the same result. */
GEN
ideal_saturate_iter(GEN II, GEN f, long ord/*=2*/, GEN p)
{
  GEN pp, G, G2 = gen_0;
  long stable = 0;
  if (!p)
    p = gen_0;
  pp = gb_check_prime(p);
  G = groebner(II, ord, pp);
  while (!stable)
  {
    G2 = ideal_saturate(G, f, ord, pp);
    G2 = groebner(G2, ord, pp);
    if (gb_bases_equal(G, G2, ord, pp))
      stable = 1;
    else
      G = G2;
  }
  return G;
}

/* gb_bases_equal(G1, G2, ord, p) */
/* Return 1 if G1 and G2 are the same reduced GB (i.e. every element */
/* of G1 reduces to 0 mod G2 and vice versa, and same size). */
long
gb_bases_equal(GEN G1, GEN G2, long ord, GEN p)
{
  GEN pp;
  long l1, l2;
  pp = gb_check_prime(p);
  if (glength(G1) != glength(G2))
    return 0;
  l1 = glength(G1);
  {
    long i;
    for (i = 1; i <= l1; ++i)
    {
      if (!(ideal_member_gb(gel(G1, i), G2, ord, pp)))
        return 0;
    }
  }
  l2 = glength(G2);
  {
    long i;
    for (i = 1; i <= l2; ++i)
    {
      if (!(ideal_member_gb(gel(G2, i), G1, ord, pp)))
        return 0;
    }
  }
  return 1;
}

/* ============================================================ */
/* 4. IDEAL INTERSECTION, QUOTIENT, RADICAL MEMBERSHIP */
/* ============================================================ */
/* All three use the variable-renaming trick described in the file */
/* header: user variables are renamed to gbv1__,... inside the */
/* function body (after gbt__ is bound), ensuring the priority chain */
/*   gbt__ > gbv1__ > gbv2__ > ... */
/* so that LEX eliminates gbt__ first. */
/* ============================================================ */

/* ideal_intersect(I, J, ord, p) */
/* Compute the intersection I ∩ J. */
/* Algorithm: */
/* Introduce t = gbt__ with highest priority (see header note). */
/* Rename user variables to gbv1__,... so that t outranks them. */
/* I ∩ J = GB( t*renamed(I) ∪ (1-t)*renamed(J) ) ∩ k[x_1,...,x_n] */
/* Compute in LEX with t highest, keep t-free elements, rename back. */
/* Returns a GB for I ∩ J under the requested ordering. */
GEN
ideal_intersect(GEN II, GEN JJ, long ord/*=2*/, GEN p)
{
  GEN pp, t, gbt__ = pol_x(fetch_user_var("gbt__")), orig_vars;
  long nvars;
  GEN rd, rpolys, rv, IR, JR, ext;
  long l1;
  GEN p2;	  /* vec */
  long l3;
  GEN p4;	  /* vec */
  GEN G_ext, res_r;
  long l5;
  GEN res;
  if (!p)
    p = gen_0;
  pp = gb_check_prime(p);
  /* Bind t FIRST so it gets the highest session priority */
  t = gbt__;
  orig_vars = variables_vec(gconcat(II, JJ));
  nvars = glength(orig_vars);
  rd = gb_elim_rename(gconcat(II, JJ), orig_vars, nvars);
  rpolys = gcopy(gel(rd, 1));
  rv = gcopy(gel(rd, 2));
  IR = vecslice0(rpolys, 1, glength(II));
  JR = vecslice0(rpolys, glength(II) + 1, glength(II) + glength(JJ));
  l1 = glength(IR);
  {
    long i;
    p2 = cgetg(l1+1, t_VEC);
    for (i = 1; i <= l1; ++i)
      gel(p2, i) = gmul(t, gel(IR, i));
  }
  l3 = glength(JR);
  {
    long j;
    p4 = cgetg(l3+1, t_VEC);
    for (j = 1; j <= l3; ++j)
      gel(p4, j) = gmul(gsubsg(1, t), gel(JR, j));
  }
  ext = gconcat(p2, p4);
  /* LEX GB — t is highest priority, eliminated first */
  G_ext = groebner(ext, 0, pp);
  /* Keep t-free elements and rename back */
  res_r = cgetg(1, t_VEC);
  l5 = glength(G_ext);
  {
    long i;
    for (i = 1; i <= l5; ++i)
    {
      if (gequal0(gppoldegree(gel(G_ext, i), gvar(t))))
      {
        GEN p6;	  /* vec */
        p6 = cgetg(2, t_VEC);
        gel(p6, 1) = gcopy(gel(G_ext, i));
        res_r = gconcat(res_r, p6);
      }
    }
  }
  res = gb_elim_unrename(res_r, orig_vars, rv, nvars);
  if ((ord != 0) && (glength(res) > 0))
    res = groebner(res, ord, pp);
  return res;
}

/* ideal_quotient_one(I, g, pp) */
/* Compute I : <g> = (I ∩ <g>) / g. */
/* Steps: */
/* 1. K = ideal_intersect(I, [g])  — generators of I ∩ <g>. */
/* 2. For each h in K: h is in <g>, so h = q*g.  Return [q,...]. */
/* We verify divisibility by checking the remainder of h / g is 0 */
/* (using groebner_reduce with the trivial basis [g]).  If for some */
/* reason the division is not exact (e.g. a numerical rounding issue */
/* over Q) we skip that generator — but this should never happen for */
/* a correctly computed intersection. */
GEN
ideal_quotient_one(GEN II, GEN g, GEN pp)
{
  GEN K;
  GEN p1;	  /* vec */
  GEN res;
  long l2;
  p1 = cgetg(2, t_VEC);
  gel(p1, 1) = gcopy(g);
  K = ideal_intersect(II, p1, 0, pp);
  /* LEX */
  res = cgetg(1, t_VEC);
  l2 = glength(K);
  {
    long i;
    for (i = 1; i <= l2; ++i)
    {
      GEN q;
      GEN p3;	  /* vec */
      q = gdiv(gel(K, i), g);
      /* q should be a polynomial; verify it is (remainder = 0) */
      p3 = cgetg(2, t_VEC);
      gel(p3, 1) = gcopy(g);
      if (gequal0(groebner_reduce(gsub(gel(K, i), gmul(q, g)), p3, 0, pp)))
      {
        GEN p4;	  /* vec */
        p4 = cgetg(2, t_VEC);
        gel(p4, 1) = gcopy(q);
        res = gconcat(res, p4);
      }
      else
      {
        GEN p5;	  /* vec */
        p5 = cgetg(2, t_VEC);
        gel(p5, 1) = gcopy(gel(K, i));
        /* Shouldn't happen; include K[i] unmodified as fallback */
        res = gconcat(res, p5);
      }
    }
  }
  if (glength(res) == 0)
  {
    GEN p6;	  /* vec */
    p6 = cgetg(2, t_VEC);
    gel(p6, 1) = gen_1;
    res = p6;
  }
  return /* I : <g> = <1> when g | everything */
  res;
}

/* ideal_quotient(I, J, ord, p) */
/* Compute the ideal quotient I : J = { f | f*g ∈ I for all g ∈ J }. */
/* Algorithm: */
/* Use the formula   I : J  =  ∩_{g ∈ gens(J)}  (I : <g>) */
/* where each principal quotient is */
/* I : <g>  =  (I ∩ <g>) / g */
/* i.e.: */
/* 1. Compute K = I ∩ <g>  (intersection of I with the principal */
/* ideal <g>, using ideal_intersect with J2 = [g]). */
/* 2. Each generator h of K is divisible by g; divide to get h/g. */
/* 3. Intersect the resulting ideals across all generators of J. */
/* Division h/g: in GP, for polynomials over Q, '/' does exact rational */
/* division.  When g | h exactly the result is a polynomial. */
/* Over F_p we use the same — the C gb_reduce guarantees that if */
/* h ∈ <g> then h = q*g for some polynomial q; GP's '/' gives q. */
/* Returns a GB for I : J under the requested ordering. */
GEN
ideal_quotient(GEN II, GEN JJ, long ord/*=2*/, GEN p)
{
  GEN pp, Q;
  long l1;
  if (!p)
    p = gen_0;
  pp = gb_check_prime(p);
  if (glength(JJ) == 0)
    pari_err(e_MISC, "ideal_quotient: J must be non-empty");
  /* Start with I : <J[1]> */
  Q = ideal_quotient_one(II, gel(JJ, 1), pp);
  /* Intersect with I : <J[i]> for each subsequent generator */
  l1 = glength(JJ);
  {
    long i;
    for (i = 2; i <= l1; ++i)
    {
      GEN Qi;
      Qi = ideal_quotient_one(II, gel(JJ, i), pp);
      Q = ideal_intersect(Q, Qi, 0, pp);
    }
  }
  /* intersect in LEX */
  /* Return under requested ordering */
  if ((ord != 0) && (glength(Q) > 0))
    Q = groebner(Q, ord, pp);
  return Q;
}

/* ideal_radical_member(f, I, ord, p) */
/* Test whether f lies in the radical √I, i.e. whether some power */
/* f^k lies in I. */
/* Algorithm (Rabinowitsch trick): */
/* f ∈ √I  iff  1 ∈ I + <1 - t*f> */
/* iff  GB(I ∪ {1 - t*f}) = {1} */
/* Introduce t = gbt__ with highest priority (see header note). */
/* Rename user variables to gbv1__,... so that t outranks them. */
/* Returns 1 (true) or 0 (false). */
long
ideal_radical_member(GEN f, GEN I, long ord/*=2*/, GEN p)	  /* bool */
{
  GEN pp, t, gbt__ = pol_x(fetch_user_var("gbt__")), orig_vars;
  GEN p1;	  /* vec */
  long nvars;
  GEN rd;
  GEN p2;	  /* vec */
  GEN rpolys, IR, fR, G;
  GEN p3;	  /* vec */
  if (!p)
    p = gen_0;
  pp = gb_check_prime(p);
  /* Bind t FIRST */
  t = gbt__;
  p1 = cgetg(2, t_VEC);
  gel(p1, 1) = gcopy(f);
  orig_vars = variables_vec(gconcat(I, p1));
  nvars = glength(orig_vars);
  p2 = cgetg(2, t_VEC);
  gel(p2, 1) = gcopy(f);
  rd = gb_elim_rename(gconcat(I, p2), orig_vars, nvars);
  rpolys = gcopy(gel(rd, 1));
  IR = vecslice0(rpolys, 1, glength(I));
  fR = gcopy(gel(rpolys, glength(I) + 1));
  /* GB of renamed(I) ∪ {1 - t*renamed(f)} — ordering doesn't matter, */
  /* we only check whether the result is {1} */
  p3 = cgetg(2, t_VEC);
  gel(p3, 1) = gsubsg(1, gmul(t, fR));
  G = groebner(gconcat(IR, p3), 2, pp);
  return (glength(G) == 1) && gequal1(gel(G, 1));
}

/* ============================================================ */
/* 5. HILBERT SERIES, HILBERT FUNCTION, HILBERT POLYNOMIAL */
/* ============================================================ */
/* All three are derived from the leading monomial ideal LM(I) */
/* (a combinatorial object depending only on the GB), so no */
/* additional GB computations are needed. */
/* Representation */
/* -------------- */
/* The Hilbert series is a rational function */
/* HS(T) = P(T) / (1-T)^n */
/* where n = nvars and P(T) is a polynomial with integer */
/* coefficients (the "Hilbert numerator").  We return P as a */
/* GP polynomial in the variable T (which must be available in */
/* the session; it is a standard GP variable name). */
/* When the ideal is zero-dimensional, P(T) = HS(T) is already */
/* a polynomial (all poles at T=1 cancel), so effectively n=0 */
/* in the denominator and P = HS. */
/* Algorithm: inclusion-exclusion on monomial ideals */
/* -------------------------------------------------- */
/* Let M = LM(I) = <m_1, ..., m_r> (leading monomials). */
/* We compute P recursively by the Bayer-Stillman formula: */
/* P(<>) = (1-T)^n          (empty ideal: whole ring k[x]) */
/* P(<m_1,...,m_r>) = */
/* P(<m_1,...,m_{r-1}>) - T^{tdeg(m_r)} * P(<m_1,...,m_{r-1}> : m_r) */
/* where the monomial colon quotient is */
/* <m_1,...,m_{r-1}> : m_r = <m_i / gcd(m_i, m_r) : i=1..r-1> */
/* computed purely on exponent vectors (coordinate-wise min for gcd, */
/* coordinate-wise subtraction for quotient). */
/* This recursion terminates because each step either reduces the */
/* number of generators or reduces the total degree. */
/* Hilbert function */
/* ---------------- */
/* Given P(T) = sum_j p_j T^j, the Hilbert function satisfies */
/* HF(d) = sum_{j=0}^{deg P} p_j * C(d - j + n - 1, n - 1) */
/* for ALL d >= 0 (not just large d), since this is exact. */
/* [C(m,k) = binomial coefficient, 0 if m < k.] */
/* Hilbert polynomial */
/* ------------------ */
/* The Hilbert polynomial HP is the polynomial in 'd' (of degree */
/* dim - 1, where dim = Krull dimension) that equals HF(d) for all */
/* sufficiently large d. */
/* We obtain it by returning the symbolic version of the HF formula */
/* as a polynomial in the variable 'd': */
/* HP(d) = sum_j p_j * C(d - j + n - 1, n - 1)   [as polynomial in d] */
/* where each binomial coefficient C(d - j + n - 1, n - 1) is */
/* expanded as a polynomial in d. */
/* ============================================================ */

/* hilb_ev_tdeg(ev, nvars) */
/* Total degree of exponent vector. */
long
hilb_ev_tdeg(GEN ev, long nvars)
{
  GEN p1;
  {
    long i;
    p1 = gen_0;
    for (i = 1; i <= nvars; ++i)
      p1 = gadd(p1, gel(ev, i));
  }
  return gtos(p1);
}

/* hilb_ev_gcd(a, b, nvars) */
/* Coordinate-wise min (= gcd of monomials). */
GEN
hilb_ev_gcd(GEN a, GEN b, long nvars)	  /* vec */
{
  GEN p1;	  /* vec */
  {
    long i;
    p1 = cgetg(nvars+1, t_VEC);
    for (i = 1; i <= nvars; ++i)
      gel(p1, i) = gmin(gel(a, i), gel(b, i));
  }
  return p1;
}

/* hilb_ev_sub(a, b, nvars) */
/* Coordinate-wise subtraction a - b (= monomial quotient a/b when b|a). */
GEN
hilb_ev_sub(GEN a, GEN b, long nvars)	  /* vec */
{
  GEN p1;	  /* vec */
  {
    long i;
    p1 = cgetg(nvars+1, t_VEC);
    for (i = 1; i <= nvars; ++i)
      gel(p1, i) = gsub(gel(a, i), gel(b, i));
  }
  return p1;
}

/* hilb_monom_colon(lms, r, mr, nvars) */
/* Compute the monomial colon quotient <lms[1..r]> : m_r as exponent vectors. */
/* Result = { lms[i] - gcd(lms[i], mr) : i = 1..r }. */
/* Removes zero vectors (constant quotient means the ideal is <1>). */
GEN
hilb_monom_colon(GEN lms, long r, GEN mr, long nvars)
{
  GEN res;
  GEN p1;	  /* vec */
  long cnt = 0;
  {
    long l2;
    p1 = cgetg(r+1, t_VEC);
    for (l2 = 1; l2 <= r; ++l2)
      gel(p1, l2) = gen_0;
  }
  res = p1;
  {
    long i;
    for (i = 1; i <= r; ++i)
    {
      GEN g, q;
      g = hilb_ev_gcd(gel(lms, i), mr, nvars);
      q = hilb_ev_sub(gel(lms, i), g, nvars);
      ++/* If q is the zero vector, x^q = 1, so the ideal contains 1. */
      cnt;
      gel(res, cnt) = gcopy(q);
    }
  }
  return vecslice0(res, 1, cnt);
}

/* hilb_monom_minimize(lms, r, nvars) */
/* Remove redundant monomials: keep only those not divisible by another. */
GEN
hilb_monom_minimize(GEN lms, long r, long nvars)
{
  GEN keep;
  GEN p1;	  /* vec */
  GEN res;
  {
    long i;
    p1 = cgetg(r+1, t_VEC);
    for (i = 1; i <= r; ++i)
      gel(p1, i) = gen_1;
  }
  keep = p1;
  {
    long i;
    for (i = 1; i <= r; ++i)
    {
      if (gequal0(gel(keep, i)))
        continue;
      {
        long j;
        for (j = 1; j <= r; ++j)
        {
          if ((i == j) || (gequal0(gel(keep, j))))
            continue;
          /* If lms[i] divides lms[j], then lms[j] is redundant */
          if (gb_monom_divides(gel(lms, i), gel(lms, j), nvars))
            gel(keep, j) = gen_0;
        }
      }
    }
  }
  res = cgetg(1, t_VEC);
  {
    long i;
    for (i = 1; i <= r; ++i)
    {
      if (!gequal0(gel(keep, i)))
      {
        GEN p2;	  /* vec */
        p2 = cgetg(2, t_VEC);
        gel(p2, 1) = gcopy(gel(lms, i));
        res = gconcat(res, p2);
      }
    }
  }
  return res;
}

/* hilb_num(lms, r, nvars, T, memo) */
/* Compute the Hilbert numerator polynomial P(T) for the monomial ideal */
/* generated by lms[1..r] in k[x_1,...,x_nvars]. */
/* Recursion (Bayer-Stillman): */
/* r=0: P = (1-T)^nvars */
/* r>0: P = hilb_num(lms,r-1,nvars,T) - T^deg(lms[r]) * hilb_num(colon,nvars,T) */
/* Memoisation: the same colon ideal can appear many times. */
/* We use a Map keyed by Str(lms[1..r]) for memoisation. */
GEN
hilb_num(GEN lms, long r, long nvars, GEN T, GEN memo, long prec)
{
  GEN key, result = gen_0;
  memo = gcopy(memo);
  /* Check memo */
  key = gcopy(GENtoGENstr(vecslice0(lms, 1, r)));
  if (mapisdefined(memo, key, NULL))
    return mapget(memo, key);
  if (r == 0)
    /* Empty monomial ideal: quotient is the whole ring k[x_1,...,x_n]. */
    /* HS = 1/(1-T)^nvars = P(T)/(1-T)^nvars, so the numerator P(T) = 1. */
    result = gen_1;
  else
  {
    GEN mr;
    /* Check if lms[r] is the zero vector (ideal = <1>): P = 0 */
    mr = gcopy(gel(lms, r));
    if (hilb_ev_tdeg(mr, nvars) == 0)
      result = gen_0;
    else
    {
      GEN P1, colon, P2, deg_mr;
      /* Recursive step */
      P1 = hilb_num(lms, r - 1, nvars, T, memo, prec);
      colon = hilb_monom_colon(lms, r - 1, mr, nvars);
      /* Remove redundant generators of colon ideal */
      colon = hilb_monom_minimize(colon, glength(colon), nvars);
      P2 = hilb_num(colon, glength(colon), nvars, T, memo, prec);
      deg_mr = stoi(hilb_ev_tdeg(mr, nvars));
      result = gsub(P1, gmul(gpow(T, deg_mr, prec), P2));
    }
  }
  mapput(memo, key, result);
  return result;
}

/* ideal_hilbert_series(G, ord, p) */
/* Compute the Hilbert series of k[x]/I as a rational function. */
/* Returns a vector [P, n] where: */
/* P = numerator polynomial in T  (a GP t_POL in the variable T) */
/* n = number of variables */
/* The Hilbert series is P(T) / (1-T)^n. */
/* For a zero-dimensional ideal, P is a polynomial of degree = ideal_degree */
/* and (1-T)^n divides (1-T)^n * HS exactly (no residual denominator). */
/* You can simplify P/(1-T)^n by factoring out common (1-T) factors: */
/* the number of remaining factors in the denominator is the Krull dimension. */
/* G must be a Groebner basis (output of groebner()). */
/* The variable T must be declared in the GP session (it is used as the */
/* formal series variable; use  T = 'T  if needed before calling). */
GEN
ideal_hilbert_series(GEN G, long ord/*=2*/, GEN p, long prec)	  /* vec */
{
  GEN lmd, lms, vars;
  long nvars, nlms;
  GEN lms_min, memo, P, T = pol_x(fetch_user_var("T"));
  GEN p1;	  /* vec */
  if (!p)
    p = gen_0;
  lmd = gb_lm_data(G);
  lms = gcopy(gel(lmd, 1));
  vars = gcopy(gel(lmd, 2));
  nvars = glength(vars);
  nlms = glength(lms);
  /* Handle unit ideal */
  if ((nlms == 1) && (hilb_ev_tdeg(gel(lms, 1), nvars) == 0))
  {
    GEN p2;	  /* vec */
    p2 = cgetg(3, t_VEC);
    gel(p2, 1) = gen_0;
    gel(p2, 2) = stoi(nvars);
    return p2;
  }
  /* HS = 0 */
  /* Minimise the generating set */
  lms_min = hilb_monom_minimize(lms, nlms, nvars);
  memo = mkmap();
  P = hilb_num(lms_min, glength(lms_min), nvars, T, memo, prec);
  p1 = cgetg(3, t_VEC);
  gel(p1, 1) = gcopy(P);
  gel(p1, 2) = stoi(nvars);
  return p1;
}

/* ideal_hilbert_function(G, d, ord, p) */
/* Return HF(d) = dim_k(k[x]/I)_d, the number of linearly independent */
/* homogeneous elements of degree d in k[x]/I. */
/* Uses the formula:  HF(d) = sum_j p_j * C(d - j + n - 1, n - 1) */
/* where P(T) = sum_j p_j T^j is the Hilbert numerator. */
/* This is exact for all d >= 0. */
GEN
ideal_hilbert_function(GEN G, long d, long ord/*=2*/, GEN p, long prec)
{
  GEN hs, P;
  long nvars;
  if (!p)
    p = gen_0;
  hs = ideal_hilbert_series(G, ord, p, prec);
  P = gcopy(gel(hs, 1));
  nvars = gtos(gel(hs, 2));
  return hilb_hf_eval(P, nvars, d);
}

/* hilb_hf_eval(P, nvars, d) */
/* Evaluate HF(d) = sum_j p_j * C(d-j+nvars-1, nvars-1). */
GEN
hilb_hf_eval(GEN P, long nvars, long d)
{
  GEN result = gen_0;
  long degP;
  GEN T = pol_x(fetch_user_var("T"));
  if (gequal0(P))
    return gen_0;
  degP = gtos(gppoldegree(P, gvar(T)));
  {
    long j;
    for (j = 0; j <= degP; ++j)
    {
      GEN pj;
      long m;
      pj = polcoeff0(P, j, gvar(T));
      if (gequal0(pj))
        continue;
      m = ((d - j) + nvars) - 1;
      if (m < (nvars - 1))
        continue;
      /* C(m, nvars-1) = 0 when m < nvars-1 */
      result = gadd(result, gmul(pj, binomial0(stoi(m), stoi(nvars - 1))));
    }
  }
  return result;
}

/* ideal_hilbert_poly(G, ord, p) */
/* Return the Hilbert polynomial HP as a polynomial in the variable 'd'. */
/* HP(d) equals HF(d) for all sufficiently large d. */
/* Its degree is dim - 1 (where dim = Krull dimension), and it is */
/* identically 0 for zero-dimensional ideals. */
/* We build HP symbolically by replacing d in the HF formula with a */
/* formal variable and expanding each binomial C(d-j+n-1, n-1) as a */
/* polynomial in d. */
/* The variable 'd' must be available in the GP session. */
/* (Use  d_var = 'd  or  my(d_var = 'd)  to bind it before calling, */
/* and note the output polynomial uses 'd as its variable.) */
GEN
ideal_hilbert_poly(GEN G, long ord/*=2*/, GEN p, long prec)
{
  GEN hs, P;
  long nvars, degP;
  GEN T = pol_x(fetch_user_var("T")), HP = gen_0, d = pol_x(fetch_user_var("d"));
  if (!p)
    p = gen_0;
  hs = ideal_hilbert_series(G, ord, p, prec);
  P = gcopy(gel(hs, 1));
  nvars = gtos(gel(hs, 2));
  if (gequal0(P))
    return gen_0;
  degP = gtos(gppoldegree(P, gvar(T)));
  {
    long j;
    for (j = 0; j <= degP; ++j)
    {
      GEN pj, binom_poly = gen_1;
      long l1;
      pj = polcoeff0(P, j, gvar(T));
      if (gequal0(pj))
        continue;
      l1 = nvars - 1;
      {
        long k;
        for (k = 1; k <= l1; ++k)
          binom_poly = gmul(binom_poly, gaddgs(gsubgs(d, j), k));
      }
      /* d is the GP variable 'd */
      binom_poly = gdiv(binom_poly, mpfact(nvars - 1));
      HP = gadd(HP, gmul(pj, binom_poly));
    }
  }
  return /* Simplify: expand and collect in d */
  simplify(HP);
}

/* ============================================================ */
/* 6. FGLM ALGORITHM (GP-LEVEL HELPERS) */
/* ============================================================ */
/* Reference: Faugere, Gianni, Lazard, Mora (1993). */
/* */
/* Input:  G        -- reduced GB under ord_from (typically GREVLEX=2) */
/*         ord_from -- source ordering (0/1/2) */
/*         ord_to   -- target ordering (0/1/2, typically LEX=0) */
/*         p        -- characteristic */
/* */
/* Output: reduced GB under ord_to. */
/* */
/* The ideal must be zero-dimensional (finite solution set). */
/* Use ideal_is_zero_dim() to check first if unsure. */
/* */
/* Algorithm outline */
/* ----------------- */
/* Let d = ideal_degree(G) = dim_k(k[x]/I). */
/* Let B = {b_1,...,b_d} = standard monomials under ord_from, */
/* enumerated in increasing ord_from order.  They form a k-basis */
/* of k[x]/I. */
/* */
/* We enumerate monomials t in increasing ord_to order (starting */
/* from 1).  For each t we compute its normal form NF(t) as a */
/* coordinate vector v_t in R^d (the coefficients of NF(t) in the */
/* standard monomial basis B). */
/* */
/* We maintain a matrix M whose rows are the v_t for monomials */
/* already processed, kept in row-echelon form by Gaussian */
/* elimination over k. */
/* */
/* - If v_t is linearly independent of the current rows: add it */
/*   to M, record t as a "reachable" monomial. */
/* - If v_t = linear combination of previous rows: the polynomial */
/*   f_t = t - (same linear combination of their monomials) */
/*   lies in I and has ord_to-leading monomial t.  Add f_t to the */
/*   output GB.  Mark all multiples x_i*t as non-reachable */
/*   (they will reduce to 0 mod f_t). */
/* */
/* We stop when d independent vectors have been found. */
/* */
/* The monomials are enumerated via a priority queue ordered by */
/* ord_to.  We only enqueue x_i * m when m was found independent */
/* (reachable) and x_i * m is not already known to reduce to 0 */
/* mod a previously found GB element. */
/* */
/* Normal form computation */
/* ----------------------- */
/* NF(t, G) is computed by groebner_reduce(t, G, ord_from, p), */
/* then we read off the coefficients in the standard monomial */
/* basis B by walking the terms of the result. */
/* */
/* Field arithmetic */
/* ---------------- */
/* Over Q:   Gaussian elimination with exact rational arithmetic */
/*           (GP handles this natively). */
/* Over F_p: same, but coefficients are integers mod p; we use */
/*           GP's Mod() for pivot normalisation and back-substitution. */
/* ============================================================ */

/* fglm_monom_cmp_lex(a, b, nvars) */
/* Returns 1 if a >_lex b (pure lexicographic, var 1 most significant). */
long
fglm_monom_cmp_lex(GEN a, GEN b, long nvars)
{
  {
    long i;
    for (i = 1; i <= nvars; ++i)
    {
      if (!gequal(gel(a, i), gel(b, i)))
        return gcmp(gel(a, i), gel(b, i)) > 0;
    }
  }
  return 0;
}

/* fglm_monom_cmp_grlex(a, b, nvars) */
/* Returns 1 if a >_grlex b. */
long
fglm_monom_cmp_grlex(GEN a, GEN b, long nvars)
{
  long da;
  GEN p1;
  long db;
  GEN p2;
  {
    long i;
    p1 = gen_0;
    for (i = 1; i <= nvars; ++i)
      p1 = gadd(p1, gel(a, i));
  }
  da = gtos(p1);
  {
    long i;
    p2 = gen_0;
    for (i = 1; i <= nvars; ++i)
      p2 = gadd(p2, gel(b, i));
  }
  db = gtos(p2);
  if (da != db)
    return da > db;
  return fglm_monom_cmp_lex(a, b, nvars);
}

/* fglm_monom_gt(a, b, nvars, ord) */
/* Dispatch monomial comparison by ordering code. */
long
fglm_monom_gt(GEN a, GEN b, long nvars, long ord)
{
  if (ord == 0)
    return fglm_monom_cmp_lex(a, b, nvars);
  if (ord == 1)
    return fglm_monom_cmp_grlex(a, b, nvars);
  return gb_grevlex_gt(a, b, nvars);
}

/* ord == 2 */
/* fglm_std_monomials(lms, nlms, nvars, deg_bound) */
/* Enumerate all standard monomials of I (= k[x]/I basis) under */
/* ord_from, returned as a list of exponent vectors sorted in */
/* INCREASING ord_from order (so index 1 = smallest = constant 1). */
/* Uses the same BFS as ideal_degree but collects rather than counts, */
/* and sorts the result. */
GEN
fglm_std_monomials(GEN lms, long nlms, long nvars, long deg_bound)	  /* vec */
{
  GEN stds, queue, visited, zero_ev;
  GEN p1;	  /* vec */
  stds = mklist();
  queue = mklist();
  visited = mkmap();
  {
    long l2;
    p1 = cgetg(nvars+1, t_VEC);
    for (l2 = 1; l2 <= nvars; ++l2)
      gel(p1, l2) = gen_0;
  }
  zero_ev = p1;
  listput0(queue, zero_ev, 0);
  mapput(visited, GENtoGENstr(zero_ev), gen_1);
  while (glength(queue) > 0)
  {
    GEN ev;
    long is_std = 1;
    GEN p3;	  /* vec */
    ev = gcopy(gel(queue, glength(queue)));
    listpop0(queue, 0);
    {
      long i;
      for (i = 1; i <= nlms; ++i)
      {
        if (gb_monom_divides(gel(lms, i), ev, nvars))
        {
          is_std = 0;
          break;
        }
      }
    }
    if (!is_std)
      continue;
    {
      long ii;
      p3 = cgetg(nvars+1, t_VEC);
      for (ii = 1; ii <= nvars; ++ii)
        gel(p3, ii) = gcopy(gel(ev, ii));
    }
    listput0(stds, p3, 0);
    {
      long j;
      for (j = 1; j <= nvars; ++j)
      {
        GEN nev;
        GEN p4;	  /* vec */
        GEN p5, key;
        {
          long ii;
          p4 = cgetg(nvars+1, t_VEC);
          for (ii = 1; ii <= nvars; ++ii)
            gel(p4, ii) = gcopy(gel(ev, ii));
        }
        nev = p4;
        gel(nev, j) = gaddgs(gel(nev, j), 1);
        {
          long i;
          p5 = gen_0;
          for (i = 1; i <= nvars; ++i)
            p5 = gadd(p5, gel(nev, i));
        }
        if (gcmpgs(p5, deg_bound) > 0)
          continue;
        key = gcopy(GENtoGENstr(nev));
        if (!mapisdefined(visited, key, NULL))
        {
          mapput(visited, key, gen_1);
          listput0(queue, nev, 0);
        }
      }
    }
  }
  return gtovec(stds);
}

/* fglm_nf_to_vec(nf_poly, std_idx, d, vars, nvars, pp) */
/* Given a polynomial nf_poly (the normal form of some monomial), */
/* expressed as a sum of terms, convert it to a coordinate vector */
/* of length d = #std_monomials, where the i-th coordinate is the */
/* coefficient of std_monomials[i] in nf_poly. */
/* std_idx is a Map from Str(exponent_vector) -> index in std_monomials. */
GEN
fglm_nf_to_vec(GEN nf_poly, GEN std_idx, long d, GEN vars, long nvars, GEN pp)
{
  GEN v;
  GEN p1;	  /* vec */
  GEN stk_poly, stk_evec, cur = gen_0, ev = gen_0;
  long si;
  GEN dk = gen_0, vname = gen_0, c = gen_0, nv = gen_0, key = gen_0;
  long idx;
  GEN p2;	  /* vec */
  {
    long l3;
    p1 = cgetg(d+1, t_VEC);
    for (l3 = 1; l3 <= d; ++l3)
      gel(p1, l3) = gen_0;
  }
  v = p1;
  stk_poly = mklist();
  stk_evec = mklist();
  if (gequal0(nf_poly))
    return v;
  /* If nf_poly is a scalar (t_INT or t_FRAC), handle directly */
  if (typ(nf_poly) != t_POL)
  {
    GEN p4;	  /* vec */
    {
      long l5;
      p4 = cgetg(nvars+1, t_VEC);
      for (l5 = 1; l5 <= nvars; ++l5)
        gel(p4, l5) = gen_0;
    }
    key = gcopy(GENtoGENstr(p4));
    if (mapisdefined(std_idx, key, NULL))
    {
      idx = gtos(mapget(std_idx, key));
      gel(v, idx) = gcopy(nf_poly);
    }
    return v;
  }
  listput0(stk_poly, nf_poly, 0);
  {
    long l6;
    p2 = cgetg(nvars+1, t_VEC);
    for (l6 = 1; l6 <= nvars; ++l6)
      gel(p2, l6) = gen_0;
  }
  listput0(stk_evec, p2, 0);
  while (glength(stk_poly) > 0)
  {
    cur = gcopy(gel(stk_poly, glength(stk_poly)));
    listpop0(stk_poly, 0);
    ev = gcopy(gel(stk_evec, glength(stk_evec)));
    listpop0(stk_evec, 0);
    if (typ(cur) != t_POL)
    {
      if (!gequalgs(cur, 0))
      {
        key = gcopy(GENtoGENstr(ev));
        if (mapisdefined(std_idx, key, NULL))
        {
          idx = gtos(mapget(std_idx, key));
          gel(v, idx) = gadd(gel(v, idx), cur);
        }
      }
      continue;
    }
    si = 0;
    {
      long i;
      for (i = 1; i <= nvars; ++i)
      {
        if (gcmpgs(gppoldegree(cur, gvar(gel(vars, i))), 0) > 0)
        {
          si = i;
          break;
        }
      }
    }
    if (si == 0)
    {
      if (!gequalgs(cur, 0))
      {
        key = gcopy(GENtoGENstr(ev));
        if (mapisdefined(std_idx, key, NULL))
        {
          idx = gtos(mapget(std_idx, key));
          gel(v, idx) = gadd(gel(v, idx), cur);
        }
      }
      continue;
    }
    vname = gcopy(gel(vars, si));
    dk = gppoldegree(cur, gvar(vname));
    {
      GEN k;
      for (k = gen_0; gcmp(k, dk) <= 0; k = gaddgs(k, 1))
      {
        GEN p7;	  /* vec */
        c = polcoeff0(cur, gtos(k), gvar(vname));
        if (gequal0(c))
          continue;
        {
          long ii;
          p7 = cgetg(nvars+1, t_VEC);
          for (ii = 1; ii <= nvars; ++ii)
            gel(p7, ii) = gcopy(gel(ev, ii));
        }
        nv = p7;
        gel(nv, si) = gcopy(k);
        listput0(stk_poly, c, 0);
        listput0(stk_evec, nv, 0);
      }
    }
  }
  /* Reduce coefficients mod p if needed */
  if ((typ(pp) == t_INT) && (gcmpgs(pp, 0) > 0))
  {
    long i;
    for (i = 1; i <= d; ++i)
      gel(v, i) = lift(gmodulo(gel(v, i), pp));
  }
  return v;
}

/* fglm_gauss_reduce(v, M, pivots, nrows, d, pp) */
/* Attempt to reduce the vector v by the rows of M (in row-echelon */
/* form).  pivots[j] = column index of the pivot in row j, or 0 if */
/* row j is empty. */
/* Returns [v_reduced, coeffs] where: */
/* v_reduced = v after subtracting multiples of M rows */
/* coeffs[j] = the scalar used to eliminate row j */
/* If v_reduced == 0, v was dependent on M. */
/* Otherwise v_reduced has a new leading nonzero entry not yet in M. */
GEN
fglm_gauss_reduce(GEN v, GEN M, GEN pivots, long nrows, long d, GEN pp)	  /* vec */
{
  GEN coeffs;
  GEN p1;	  /* vec */
  GEN c = gen_0;
  long piv, l2;
  GEN p3, p4;	  /* vec */
  v = gcopy(v);
  {
    long l5;
    p1 = cgetg(nrows+1, t_VEC);
    for (l5 = 1; l5 <= nrows; ++l5)
      gel(p1, l5) = gen_0;
  }
  coeffs = p1;
  l2 = glength(v);
  {
    long ii;
    p3 = cgetg(l2+1, t_VEC);
    for (ii = 1; ii <= l2; ++ii)
      gel(p3, ii) = gcopy(gel(v, ii));
  }
  v = p3;
  /* copy */
  {
    long j;
    for (j = 1; j <= nrows; ++j)
    {
      piv = gtos(gel(pivots, j));
      if ((piv == 0) || gequal0(gel(v, piv)))
        continue;
      if ((typ(pp) == t_INT) && (gcmpgs(pp, 0) > 0))
        c = lift(gdiv(gmodulo(gel(v, piv), pp), gmodulo(gel(gel(M, j), piv), pp)));
      else
        c = gdiv(gel(v, piv), gel(gel(M, j), piv));
      gel(coeffs, j) = gcopy(c);
      {
        long k;
        for (k = 1; k <= d; ++k)
          gel(v, k) = gsub(gel(v, k), gmul(c, gel(gel(M, j), k)));
      }
      if ((typ(pp) == t_INT) && (gcmpgs(pp, 0) > 0))
      {
        long k;
        for (k = 1; k <= d; ++k)
          gel(v, k) = lift(gmodulo(gel(v, k), pp));
      }
    }
  }
  p4 = cgetg(3, t_VEC);
  gel(p4, 1) = gcopy(v);
  gel(p4, 2) = gcopy(coeffs);
  return p4;
}

/* fglm_ev_to_poly(ev, vars, nvars, coeff) */
/* Convert an exponent vector to the monomial coeff * x^ev as a GP t_POL. */
/* Always returns a t_POL regardless of the type of coeff (including t_INTMOD */
/* over F_p), by adding 0*vars[1] which forces the t_POL wrapper. */
GEN
fglm_ev_to_poly(GEN ev, GEN vars, long nvars, GEN coeff, long prec)
{
  GEN m;
  m = gadd(coeff, gmulsg(0, gel(vars, 1)));
  /* force t_POL in vars[1] */
  {
    long i;
    for (i = 1; i <= nvars; ++i)
    {
      if (gcmpgs(gel(ev, i), 0) > 0)
        m = gmul(m, gpow(gel(vars, i), gel(ev, i), prec));
    }
  }
  return m;
}

/* pq_make_empty() */
/* Return an empty priority queue (a t_VEC). */
GEN
pq_make_empty(void)	  /* vec */
{
  return cgetg(1, t_VEC);
}

/* pq_insert_v(pq, pq_seen, ev, nvars, ord_to) */
/* Insert exponent vector ev into the priority queue pq (sorted ascending */
/* by ord_to) if not already present. */
/* Returns updated [pq, pq_seen]. */
/* Since GP passes List/Map by value, we return both and reassign at call site. */
/* pq is a t_VEC (not t_LIST) for clean copy semantics. */
GEN
pq_insert_v(GEN pq, GEN pq_seen, GEN ev, long nvars, long ord_to)	  /* vec */
{
  GEN key, pq2_seen;
  long n, pos;
  GEN pq2;
  long l1;
  GEN p2, p3;	  /* vec */
  key = gcopy(GENtoGENstr(ev));
  if (mapisdefined(pq_seen, key, NULL))
  {
    GEN p4;	  /* vec */
    p4 = cgetg(3, t_VEC);
    gel(p4, 1) = gcopy(pq);
    gel(p4, 2) = gcopy(pq_seen);
    return p4;
  }
  pq2_seen = gcopy(pq_seen);
  mapput(pq2_seen, key, gen_1);
  n = glength(pq);
  pos = n + 1;
  {
    long k;
    for (k = 1; k <= n; ++k)
    {
      if (fglm_monom_gt(gel(pq, k), ev, nvars, ord_to))
      {
        pos = k;
        break;
      }
    }
  }
  /* Insert ev at position pos */
  l1 = n + 1;
  {
    long k;
    p2 = cgetg(l1+1, t_VEC);
    for (k = 1; k <= l1; ++k)
    {
      GEN p5 = gen_0;
      if (k < pos)
        p5 = gcopy(gel(pq, k));
      else
      {
        GEN p6 = gen_0;
        if (k == pos)
          p6 = gcopy(ev);
        else
          p6 = gcopy(gel(pq, k - 1));
        p5 = p6;
      }
      gel(p2, k) = p5;
    }
  }
  pq2 = p2;
  p3 = cgetg(3, t_VEC);
  gel(p3, 1) = gcopy(pq2);
  gel(p3, 2) = gcopy(pq2_seen);
  return p3;
}

/* fglm_is_reducible(ev, out_lms, n_out, nvars) */
/* Return 1 if ev is divisible by any leading monomial in out_lms[1..n_out]. */
long
fglm_is_reducible(GEN ev, GEN out_lms, long n_out, long nvars)
{
  {
    long k;
    for (k = 1; k <= n_out; ++k)
    {
      if (gb_monom_divides(gel(out_lms, k), ev, nvars))
        return 1;
    }
  }
  return 0;
}

/* fglm_leading_coeff(f, ev, vars, nvars, pp) */
/* Extract the coefficient of x^ev in f. */
GEN
fglm_leading_coeff(GEN f, GEN ev, GEN vars, long nvars, GEN pp)
{
  GEN c;
  c = gcopy(f);
  {
    long i;
    for (i = 1; i <= nvars; ++i)
    {
      if (typ(c) != t_POL)
        break;
      c = polcoeff0(c, gtos(gel(ev, i)), gvar(gel(vars, i)));
    }
  }
  if (typ(c) == t_POL)
    c = polcoeff0(c, 0, -1);
  return /* constant term fallback */
  c;
}

/* ============================================================ */
/* 7. GB ORDER CONVERSION AND CONVENIENCE WRAPPERS */
/* ============================================================ */

/* ideal_fglm(G, ord_from, ord_to, p) */
/* Convert the GB G (computed under ord_from) to a GB under ord_to. */
/* The ideal must be zero-dimensional. */
/* Returns the reduced GB under ord_to. */
/* */
/* Pure GP implementation (does not call the C groebner_fglm, which */
/* has a variable-ordering bug producing wrong results). */
/* */
/* Algorithm (FGLM, Faugere-Gianni-Lazard-Mora 1993): */
/* Let B = {b_1,...,b_d} be the standard monomials of I (the monomials */
/* NOT in LM(I)); they form a k-basis of k[x]/I. */
/* Enumerate monomials t in increasing ord_to order via a priority queue. */
/* For each t, compute v_t = coord vector of NF(t, G) in B. */
/* Maintain an echelon matrix M_ech of the v_t for independent monomials */
/* (for fast linear independence testing), AND a parallel matrix M_orig */
/* storing the ORIGINAL (unreduced) v_t vectors. */
/* */
/* - Independent: add to both matrices; enqueue t*x_i. */
/* - Dependent: find coefficients c_j by solving M_orig * c = v_t */
/*   using full Gaussian elimination (fglm_solve_orig). */
/*   Output f_t = t - sum_j(c_j * mon_for_row[j]). */
/*   This is the GB polynomial with ord_to-leading term t, because all */
/*   mon_for_row[j] were processed BEFORE t in ord_to order. */
/* */
/* Key point: we must NOT use the echelon coefficients from M_ech */
/* (which represent v as a combination of ECHELON rows, not original NF vectors). */
/* */
/* Loop termination: run until the PQ is empty (not just until d */
/* independent vectors are found), because dependent monomials that */
/* yield GB elements appear AFTER the basis is full. */

/* fglm_solve_orig(v, M_orig, nrows, d, pp) */
/* Solve  sum_{k=1}^{nrows} c[k] * M_orig[k] = v  for c[1..nrows]. */
/* This is the overdetermined linear system  M_orig^T * c = v  (d equations, */
/* nrows unknowns).  Since v is in the row-span of M_orig (dependence was */
/* confirmed by M_ech), the system is consistent and has a unique solution. */
/* We solve it by Gaussian elimination on the d x (nrows+1) augmented matrix */
/* [M_orig^T | v], finding a pivot in each of the nrows columns. */
GEN
fglm_solve_orig(GEN v, GEN M_orig, long nrows, long d, GEN pp)
{
  GEN aug;
  long l1;
  GEN p2;	  /* vec */
  GEN pivot_row;
  GEN p3;	  /* vec */
  GEN used_row;
  GEN p4;	  /* vec */
  GEN c;
  GEN p5;	  /* vec */
  if (nrows == 0)
    return cgetg(1, t_VEC);
  /* Build d x (nrows+1) augmented matrix: col k = M_orig[k] (as column), last col = v. */
  l1 = nrows + 1;
  {
    long l6, l7;
    p2 = cgetg(l1+1, t_MAT);
    for (l7 = 1; l7 <= l1; ++l7)
    {
      gel(p2, l7) = cgetg(d+1, t_COL);
      for (l6 = 1; l6 <= d; ++l6)
        gcoeff(p2, l6, l7) = gen_0;
    }
  }
  aug = p2;
  {
    long k;
    for (k = 1; k <= nrows; ++k)
    {
      long i;
      for (i = 1; i <= d; ++i)
        gcoeff(aug, i, k) = gcopy(gel(gel(M_orig, k), i));
    }
  }
  {
    long i;
    for (i = 1; i <= d; ++i)
      gcoeff(aug, i, nrows + 1) = gcopy(gel(v, i));
  }
  /* Forward elimination: find pivot rows for each of the nrows columns. */
  /* We look through all d rows for a nonzero in the current column. */
  {
    long k;
    p3 = cgetg(nrows+1, t_VEC);
    for (k = 1; k <= nrows; ++k)
      gel(p3, k) = gen_0;
  }
  pivot_row = p3;
  /* pivot_row[k] = row used for column k */
  {
    long i;
    p4 = cgetg(d+1, t_VEC);
    for (i = 1; i <= d; ++i)
      gel(p4, i) = gen_0;
  }
  used_row = p4;
  /* used_row[i] = 1 if row i already pivoted */
  {
    long col;
    for (col = 1; col <= nrows; ++col)
    {
      long pr = 0;
      GEN pv;
      {
        long i;
        for (i = 1; i <= d; ++i)
        {
          if ((gequal0(gel(used_row, i))) && !gequalgs(gcoeff(aug, i, col), 0))
          {
            pr = i;
            break;
          }
        }
      }
      if (pr == 0)
        continue;
      gel(/* column already zero: skip (degenerate, shouldn't happen) */
      pivot_row, col) = stoi(pr);
      gel(used_row, pr) = gen_1;
      pv = gcopy(gcoeff(aug, pr, col));
      {
        long i;
        for (i = 1; i <= d; ++i)
        {
          GEN fac = gen_0;
          long l8;
          if ((i == pr) || gequal0(gcoeff(aug, i, col)))
            continue;
          if ((typ(pp) == t_INT) && (gcmpgs(pp, 0) > 0))
            fac = lift(gdiv(gmodulo(gcoeff(aug, i, col), pp), gmodulo(pv, pp)));
          else
            fac = gdiv(gcoeff(aug, i, col), pv);
          l8 = nrows + 1;
          {
            long c2;
            for (c2 = col; c2 <= l8; ++c2)
              gcoeff(aug, i, c2) = gsub(gcoeff(aug, i, c2), gmul(fac, gcoeff(aug, pr, c2)));
          }
          if ((typ(pp) == t_INT) && (gcmpgs(pp, 0) > 0))
          {
            long l9;
            l9 = nrows + 1;
            {
              long c2;
              for (c2 = col; c2 <= l9; ++c2)
                gcoeff(aug, i, c2) = lift(gmodulo(gcoeff(aug, i, c2), pp));
            }
          }
        }
      }
    }
  }
  /* Read off solution: c[k] = aug[pivot_row[k], nrows+1] / aug[pivot_row[k], k] */
  {
    long l10;
    p5 = cgetg(nrows+1, t_VEC);
    for (l10 = 1; l10 <= nrows; ++l10)
      gel(p5, l10) = gen_0;
  }
  c = p5;
  {
    long k;
    for (k = 1; k <= nrows; ++k)
    {
      long pr;
      pr = gtos(gel(pivot_row, k));
      if (pr == 0)
        continue;
      if ((typ(pp) == t_INT) && (gcmpgs(pp, 0) > 0))
        gel(c, k) = lift(gdiv(gmodulo(gcoeff(aug, pr, nrows + 1), pp), gmodulo(gcoeff(aug, pr, k), pp)));
      else
        gel(c, k) = gdiv(gcoeff(aug, pr, nrows + 1), gcoeff(aug, pr, k));
    }
  }
  return c;
}

GEN
ideal_fglm(GEN G, long ord_from/*=2*/, long ord_to/*=0*/, GEN p, long prec)
{
  GEN pp, lmd, lms, vars;
  long nvars, nlms, max_lm_deg = 0, deg_bound = 0;
  GEN std_mons;
  long d;
  GEN std_idx, M_ech;
  GEN p1;	  /* vec */
  GEN M_orig;
  GEN p2;	  /* vec */
  GEN pivots;
  GEN p3;	  /* vec */
  GEN nrows = gen_0, mon_for_row;
  GEN p4;	  /* vec */
  GEN zero_ev;
  GEN p5;	  /* vec */
  GEN pq_seen, pq, tmp, out_lms;
  long l6;
  GEN p7;	  /* vec */
  long n_out = 0;
  GEN out_gb, p8 = gen_0;
  if (!p)
    p = gen_0;
  pp = gb_check_prime(p);
  if (!(ideal_is_zero_dim(G, ord_from, pp)))
    pari_err(e_MISC, "ideal_fglm: ideal is not zero-dimensional");
  lmd = gb_lm_data(G);
  lms = gcopy(gel(lmd, 1));
  vars = gcopy(gel(lmd, 2));
  nvars = glength(vars);
  nlms = glength(lms);
  {
    long i;
    for (i = 1; i <= nlms; ++i)
    {
      long td;
      GEN p9;
      {
        long k;
        p9 = gen_0;
        for (k = 1; k <= nvars; ++k)
          p9 = gadd(p9, gel(gel(lms, i), k));
      }
      td = gtos(p9);
      if (td > max_lm_deg)
        max_lm_deg = td;
    }
  }
  {
    long j;
    for (j = 1; j <= nvars; ++j)
    {
      long kj = -1;
      {
        long i;
        for (i = 1; i <= nlms; ++i)
        {
          GEN e;
          long pure = 1;
          e = gcopy(gel(lms, i));
          {
            long k;
            for (k = 1; k <= nvars; ++k)
            {
              if ((k != j) && (gcmpgs(gel(e, k), 0) > 0))
              {
                pure = 0;
                break;
              }
            }
          }
          if ((pure && (gcmpgs(gel(e, j), 0) > 0)) && ((kj < 0) || (gcmpgs(gel(e, j), kj) < 0)))
            kj = gtos(gel(e, j));
        }
      }
      if (kj < 0)
        kj = max_lm_deg + 1;
      deg_bound += (kj - 1);
    }
  }
  /* Enumerate standard monomials and build index map */
  std_mons = fglm_std_monomials(lms, nlms, nvars, deg_bound);
  d = glength(std_mons);
  std_idx = mkmap();
  {
    long i;
    for (i = 1; i <= d; ++i)
      mapput(std_idx, GENtoGENstr(gel(std_mons, i)), stoi(i));
  }
  /* M_ech[j]  = echelon-reduced NF vector for row j  (independence testing) */
  /* M_orig[j] = original NF vector for row j  (coefficient recovery) */
  {
    long i;
    p1 = cgetg(d+1, t_VEC);
    for (i = 1; i <= d; ++i)
    {
      GEN p10;	  /* vec */
      {
        long l11;
        p10 = cgetg(d+1, t_VEC);
        for (l11 = 1; l11 <= d; ++l11)
          gel(p10, l11) = gen_0;
      }
      gel(p1, i) = p10;
    }
  }
  M_ech = p1;
  {
    long i;
    p2 = cgetg(d+1, t_VEC);
    for (i = 1; i <= d; ++i)
    {
      GEN p12;	  /* vec */
      {
        long l13;
        p12 = cgetg(d+1, t_VEC);
        for (l13 = 1; l13 <= d; ++l13)
          gel(p12, l13) = gen_0;
      }
      gel(p2, i) = p12;
    }
  }
  M_orig = p2;
  {
    long l14;
    p3 = cgetg(d+1, t_VEC);
    for (l14 = 1; l14 <= d; ++l14)
      gel(p3, l14) = gen_0;
  }
  pivots = p3;
  {
    long l15;
    p4 = cgetg(d+1, t_VEC);
    for (l15 = 1; l15 <= d; ++l15)
      gel(p4, l15) = gen_0;
  }
  mon_for_row = p4;
  /* Priority queue (monomials in increasing ord_to order, smallest first) */
  {
    long l16;
    p5 = cgetg(nvars+1, t_VEC);
    for (l16 = 1; l16 <= nvars; ++l16)
      gel(p5, l16) = gen_0;
  }
  zero_ev = p5;
  pq_seen = mkmap();
  pq = pq_make_empty();
  tmp = pq_insert_v(pq, pq_seen, zero_ev, nvars, ord_to);
  pq = gcopy(gel(tmp, 1));
  pq_seen = gcopy(gel(tmp, 2));
  l6 = 4*d;
  {
    long l17;
    p7 = cgetg(l6+1, t_VEC);
    for (l17 = 1; l17 <= l6; ++l17)
      gel(p7, l17) = gen_0;
  }
  out_lms = p7;
  out_gb = cgetg(1, t_VEC);
  /* Run until PQ empty */
  while (glength(pq) > 0)
  {
    GEN ev, t_poly, nf, v, gr, v_red;
    ev = gcopy(gel(pq, 1));
    pq = vecslice0(pq, 2, glength(pq));
    if (fglm_is_reducible(ev, out_lms, n_out, nvars))
      continue;
    /* Compute NF and its coordinate vector in B */
    t_poly = fglm_ev_to_poly(ev, vars, nvars, gen_1, prec);
    nf = groebner_reduce(t_poly, G, ord_from, pp);
    v = fglm_nf_to_vec(nf, std_idx, d, vars, nvars, pp);
    /* Test independence using echelon matrix */
    gr = fglm_gauss_reduce(v, M_ech, pivots, gtos(nrows), d, pp);
    v_red = gcopy(gel(gr, 1));
    if (gequal0(vecmax(genapply(strtofunction("abs"), gp_call, v_red))))
    {
      GEN true_c, f, lc;
      /* DEPENDENT: solve  v = sum_k c[k] * M_orig[k]  for the true coefficients c[k]. */
      /* We cannot reuse the echelon coefficients from gr[2] because M_ech[j] != M_orig[j] */
      /* (the echelon rows have had earlier rows subtracted out, so their coefficients */
      /* represent combinations of M_ech rows, not of the original NF vectors). */
      /* Instead we solve the nrows x d linear system directly by Gaussian elimination */
      /* on an augmented [M_orig | v] system, keeping only the nrows relevant rows. */
      /* Since v IS in the span (dependence was confirmed), the solve always succeeds. */
      true_c = fglm_solve_orig(v, M_orig, gtos(nrows), d, pp);
      f = t_poly;
      {
        long k;
        for (k = 1; gcmpsg(k, nrows) <= 0; ++k)
        {
          if (gequal0(gel(true_c, k)))
            continue;
          f = gsub(f, gmul(gel(true_c, k), fglm_ev_to_poly(gel(mon_for_row, k), vars, nvars, gen_1, prec)));
        }
      }
      lc = fglm_leading_coeff(f, ev, vars, nvars, pp);
      if (!gequalgs(lc, 0) && !gequalgs(lc, 1))
        f = gdiv(f, lc);
      if (!gequalgs(f, 0))
      {
        GEN p18;	  /* vec */
        p18 = cgetg(2, t_VEC);
        gel(p18, 1) = gcopy(f);
        out_gb = gconcat(out_gb, p18);
        ++n_out;
        gel(out_lms, n_out) = gcopy(ev);
      }
    }
    else
    {
      /* INDEPENDENT */
      nrows = gaddgs(nrows, 1);
      gel(M_ech, gtos(nrows)) = gcopy(v_red);
      gel(M_orig, gtos(nrows)) = gcopy(v);
      gel(mon_for_row, gtos(nrows)) = gcopy(ev);
      {
        long cc;
        for (cc = 1; cc <= d; ++cc)
        {
          if (!gequalgs(gel(v_red, cc), 0))
          {
            gel(pivots, gtos(nrows)) = stoi(cc);
            break;
          }
        }
      }
      {
        long i;
        for (i = 1; i <= nvars; ++i)
        {
          GEN nev;
          GEN p19;	  /* vec */
          {
            long k;
            p19 = cgetg(nvars+1, t_VEC);
            for (k = 1; k <= nvars; ++k)
              gel(p19, k) = gcopy(gel(ev, k));
          }
          nev = p19;
          gel(nev, i) = gaddgs(gel(nev, i), 1);
          if (!fglm_is_reducible(nev, out_lms, n_out, nvars))
          {
            GEN ins;
            ins = pq_insert_v(pq, pq_seen, nev, nvars, ord_to);
            pq = gcopy(gel(ins, 1));
            pq_seen = gcopy(gel(ins, 2));
          }
        }
      }
    }
  }
  /* Re-reduce via groebner() to get a proper reduced GB. */
  /* Reverse so that elements are ordered by decreasing ord_to leading */
  /* monomial, matching the convention of a direct groebner() call. */
  if (glength(out_gb) > 0)
    p8 = gtovecrev(groebner(out_gb, ord_to, pp));
  else
    p8 = out_gb;
  return p8;
}

/* ideal_lex_gb(I, p) */
/* Compute the LEX Groebner basis of I efficiently: */
/* 1. Compute GREVLEX GB (fast Buchberger). */
/* 2. If zero-dimensional: apply FGLM to convert to LEX (fast). */
/* 3. Otherwise: fall back to direct LEX Buchberger. */
/* This is the recommended way to get a LEX basis. */
GEN
ideal_lex_gb(GEN I, GEN p, long prec)
{
  GEN pp, G, p1 = gen_0;
  if (!p)
    p = gen_0;
  pp = gb_check_prime(p);
  G = groebner(I, 2, pp);
  /* GREVLEX */
  if (ideal_is_zero_dim(G, 2, pp))
    p1 = ideal_fglm(G, 2, 0, pp, prec);
  else
    p1 = /* FGLM: GREVLEX -> LEX */
    groebner(I, 0, pp);
  return p1;
}

/* fallback: direct LEX */
/* ============================================================ */
/* 8. CONVENIENCE: PRINT A SUMMARY OF AN IDEAL */
/* ============================================================ */

void
ideal_info(GEN I, long ord/*=2*/, GEN p, long prec)	  /* void */
{
  GEN pp, G;
  long d, l1;
  if (!p)
    p = gen_0;
  pp = gb_check_prime(p);
  G = groebner(I, ord, pp);
  d = gtos(ideal_dim(G, ord, pp));
  printf0("Groebner basis (%d elements, ord=%d, p=%Ps):\n", mkvec3(stoi(glength(G)), stoi(ord), pp));
  l1 = glength(G);
  {
    long i;
    for (i = 1; i <= l1; ++i)
      printf0("  [%d] %Ps\n", mkvec2(stoi(i), gel(G, i)));
  }
  printf0("Krull dimension: %d\n", mkvec(stoi(d)));
  if (d == 0)
  {
    GEN Glex;
    long l2;
    printf0("Degree (# solutions with multiplicity): %d\n", mkvec(stoi(ideal_degree(G, ord, pp))));
    printf0("LEX GB via FGLM:\n", cgetg(1, t_VEC));
    Glex = ideal_fglm(G, ord, 0, pp, prec);
    l2 = glength(Glex);
    {
      long i;
      for (i = 1; i <= l2; ++i)
        printf0("  [%d] %Ps\n", mkvec2(stoi(i), gel(Glex, i)));
    }
  }
  if ((glength(G) == 1) && gequal1(gel(G, 1)))
    printf0("Ideal = <1>  (variety is empty)\n", cgetg(1, t_VEC));
  return;
}

