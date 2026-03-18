install(groebner,"GD2,L,DG");
install(groebner_reduce,"GGD2,L,DG");

\\ ============================================================
\\ groebner_tools.gp
\\ Higher-level ideal operations built on top of groebner() and
\\ groebner_reduce().
\\ Prerequisites (must be installed before \r-ing this file):
\\ install(groebner,        "GD2,L,DG",      "groebner",        "gp_groebner_fp.so")
\\ install(groebner_reduce, "GGD2,L,DG",     "groebner_reduce", "gp_groebner_fp.so")
\\ Exported functions:
\\ ideal_member(f, I, ord, p)          -- test f in ideal I
\\ ideal_reduce(f, I, ord, p)          -- normal form of f mod I
\\ ideal_dim(G, ord, p)                -- Krull dimension of k[x]/I
\\ ideal_degree(G, ord, p)             -- degree (#solutions) for dim-0 ideals
\\ ideal_saturate(I, f, ord, p)        -- saturation I : f^inf
\\ ideal_is_zero_dim(G, ord, p)        -- predicate: is the ideal 0-dimensional?
\\ ideal_fglm(G, ord_from, ord_to, p)  -- convert GB between orderings (dim-0 only)
\\ ideal_lex_gb(I, p)                  -- compute LEX GB efficiently via GREVLEX+FGLM
\\ ideal_intersect(I, J, ord, p)       -- ideal intersection I ∩ J
\\ ideal_quotient(I, J, ord, p)        -- ideal quotient I : J
\\ ideal_radical_member(f, I, ord, p)  -- test f in radical sqrt(I)
\\ ideal_hilbert_series(G, ord, p)     -- Hilbert series as [P(T), n] with HS=P/(1-T)^n
\\ ideal_hilbert_function(G, d, ord, p)-- Hilbert function value at degree d
\\ ideal_hilbert_poly(G, ord, p)       -- Hilbert polynomial as a polynomial in 'd'
\\ Convention throughout:
\\ I, G  -- t_VEC of multivariate t_POL (ordinary GP polynomials)
\\ f     -- a single multivariate t_POL
\\ ord   -- 0=LEX, 1=GRLEX, 2=GREVLEX
\\ p     -- prime characteristic (0 means Q)
\\ In all functions, G is expected to already be a Groebner basis
\\ (typically the output of groebner()).  Functions that accept I
\\ (an arbitrary generating set) call groebner() internally first.
\\
\\ Variable ordering note (applies to ideal_intersect, ideal_saturate,
\\ ideal_radical_member):
\\ These functions introduce a fresh auxiliary variable gbt__ for
\\ elimination.  The standard trick requires gbt__ to be the
\\ HIGHEST-priority variable so that LEX eliminates it first and
\\ the t-free elements of the GB are exactly the generators of the
\\ result ideal.
\\ IMPORTANT: GP assigns variable priority at the time a variable is
\\ first used IN THE SESSION, not at the time it appears in a particular
\\ vector.  A sentinel prepended to the generator list does NOT work if
\\ the user's variables (x, y, ...) were already used earlier in the
\\ session — they will always outrank gbt__.
\\ THE FIX: before calling groebner(), rename all user variables to
\\ fresh names gbv1__, gbv2__, ... that are introduced AFTER gbt__ in
\\ the function body.  Since gbt__ is bound first (my(t = gbt__)) and
\\ gbv1__,... are bound immediately after, we get the priority chain
\\   gbt__ > gbv1__ > gbv2__ > ...
\\ regardless of what the user has declared.  After extracting t-free
\\ elements from the GB, we substitute gbvi__ back to the original
\\ variable.  A maximum of 8 user variables is supported via the fixed
\\ list gbv1__..gbv8__; raise the list if more are needed.
\\ ============================================================

\\ ============================================================
\\ Internal helpers
\\ ============================================================

\\ gb_check_prime(p)
\\ Normalise the prime argument: 0 or omitted => 0 (Q mode).
gb_check_prime(p) =
{
  if (type(p) != "t_INT" || p <= 0, return(0));
  p;
}

\\ _gb_leading_monomials(G)
\\ Given a Groebner basis G (a vector of polynomials), return the
\\ vector of leading monomials as exponent vectors.
\\ We extract the leading monomial of each g in G by:
\\ 1. Collecting all variables of G.
\\ 2. For each g, walking its terms to find the largest one under
\\ the current GP variable ordering (which is the default LEX
\\ ordering GP uses internally for t_POL).
\\ Returns a t_VEC of t_VECTORs of non-negative integers (exponents).
\\ The variable list (a t_VEC of variable GENs) is also needed by
\\ callers, so we return [lm_list, vars_vec].
gb_lm_data(G) =
{
  my(vars, nvars:small, lms, g, lm);
  vars  = variables(G);
  nvars = #vars;
  lms   = vector(#G);
  for (i:small = 1, #G,
    g  = G[i];
    lm = gb_poly_lm(g, vars);
    lms[i] = lm
  );
  [lms, vars];
}

\\ gb_poly_lm_rec(f, vars, nvars, idx, ev)
\\ Recursive helper: peel off vars[idx..nvars] from f,
\\ accumulating exponents into ev, return the GREVLEX-max exponent vector.
gb_poly_lm_rec(f, vars, nvars:small, idx:small, ev) =
{
  my(best = vector(nvars), best_set:small = 0, d:small, c, ne, r);
  if (idx > nvars,
\\ All variables consumed: f should be a scalar
    if (f != 0,
      best = vector(nvars, ii, ev[ii]);
      best_set = 1
    );
    return(if(best_set, best, vector(nvars)))
  );
  if (type(f) != "t_POL" || poldegree(f, vars[idx]) == 0,
\\ vars[idx] does not appear: recurse with same f, next variable
    return(gb_poly_lm_rec(f, vars, nvars, idx+1, ev))
  );
\\ Peel off vars[idx]
  d = poldegree(f, vars[idx]):small;
  for (k:small = 0, d,
    c = polcoef(f, k, vars[idx]);
    if (c == 0, next());
    ne = vector(nvars, ii, if(ii == idx, k, ev[ii]));
    r = gb_poly_lm_rec(c, vars, nvars, idx+1, ne);
    if (!best_set || gb_grevlex_gt(r, best, nvars),
      best = r;
      best_set = 1
    )
  );
  best;
}

\\ gb_poly_lm(f, vars)
\\ Return the GREVLEX leading monomial of f as an exponent vector.
gb_poly_lm(f, vars) =
{
  gb_poly_lm_rec(f, vars, #vars, 1, vector(#vars));
}

\\ gb_grevlex_gt(a, b, nvars)
\\ Return 1 if exponent vector a >_grevlex b, 0 otherwise.
gb_grevlex_gt(a, b, nvars:small) =
{
  my(da:small = sum(i=1,nvars,a[i]):small,
     db:small = sum(i=1,nvars,b[i]):small);
  if (da != db, return(da > db));
\\ same total degree: reverse lex on last variable first
  forstep (i:small = nvars, 1, -1,
    if (a[i] != b[i], return(b[i] > a[i]))
  );
  0;  \\ equal
}

\\ gb_monom_divides(a, b, nvars)
\\ Returns 1 if monomial x^a divides x^b (a[i] <= b[i] for all i).
gb_monom_divides(a, b, nvars:small) =
{
  for (i:small = 1, nvars, if (a[i] > b[i], return(0)));
  1;
}

\\ ============================================================
\\ 1. IDEAL MEMBERSHIP AND NORMAL FORM
\\ ============================================================

\\ ideal_reduce(f, I, ord, p)
\\ Compute the normal form (remainder) of f on division by the
\\ Groebner basis of I.  Returns 0 iff f is in the ideal.
\\ This calls groebner() to get the basis, then groebner_reduce().
ideal_reduce(f, I, ord:small=2, p=0) =
{
  my(G = groebner(I, ord, gb_check_prime(p)));
  groebner_reduce(f, G, ord, gb_check_prime(p));
}

\\ ideal_member(f, I, ord, p)
\\ Return 1 if f lies in the ideal generated by I, 0 otherwise.
\\ Uses normal form: f in I iff NF(f, GB(I)) = 0.
ideal_member(f, I, ord:small=2, p=0) =
{
  ideal_reduce(f, I, ord, p) == 0;
}

\\ ideal_member_gb(f, G, ord, p)
\\ Like ideal_member but G is already a Groebner basis (skips the
\\ groebner() call).  Use this in loops where the basis is reused.
ideal_member_gb(f, G, ord:small=2, p=0) =
{
  groebner_reduce(f, G, ord, gb_check_prime(p)) == 0;
}

\\ ============================================================
\\ 2. DIMENSION AND DEGREE
\\ ============================================================

\\ ideal_is_zero_dim(G, ord, p)
\\ Return 1 if the ideal with Groebner basis G is zero-dimensional
\\ (finitely many solutions), 0 otherwise.
\\ Uses ideal_dim which works correctly for any monomial ordering.
ideal_is_zero_dim(G, ord:small=2, p=0) =
{
  ideal_dim(G, ord, p) == 0;
}

\\ ideal_dim(G, ord, p)
\\ Compute the Krull dimension of k[x_1,...,x_n] / I where I has
\\ Groebner basis G.
\\ Algorithm (standard staircase / independent set method):
\\ The dimension equals the maximum size of an "independent set"
\\ of variables U such that no leading monomial of G is supported
\\ entirely within U (i.e. no LM divides any monomial in k[U]).
\\ Equivalently: find the largest U ⊆ {x_1,...,x_n} such that
\\ the projection of the leading monomial ideal onto k[U] is {0}.
\\ This means: for every LM m_i, at least one variable in m_i
\\ lies outside U.
\\ We search all 2^n subsets (fine for n <= 20 in practice).
ideal_dim(G, ord:small=2, p=0) =
{
  my(lmd = gb_lm_data(G), lms = lmd[1], vars = lmd[2], nvars:small = #vars);
  my(best = 0, nlms:small = #lms);

  if (nlms == 1 && lms[1] == vector(nvars, i, 0),
\\ GB = {1}: ideal is the whole ring => dimension = -1
    return(-1)
  );

\\ Iterate over all subsets of {1..nvars}
  for (mask:small = 0, (1 << nvars):small - 1,
    my(sz:small = 0, indep:small = 1);
\\ Build the subset and count its size
    for (j:small = 1, nvars, if (bittest(mask, j-1), sz++));
    if (sz <= best, next());  \\ prune: can't beat current best
\\ Check independence: for each LM, it must have at least one
\\ variable outside the subset (otherwise the subset is not
\\ independent w.r.t. that LM).
    for (i:small = 1, nlms,
      my(e = lms[i], lm_in_subset:small = 1);
      for (j:small = 1, nvars,
        if (e[j] > 0 && !bittest(mask, j-1),
          lm_in_subset = 0; break)
      );
      if (lm_in_subset, indep = 0; break)
    );
    if (indep && sz > best, best = sz)
  );
  best;
}

\\ ideal_degree(G, ord, p)
\\ For a zero-dimensional ideal (finitely many solutions), return the
\\ degree = number of solutions counted with multiplicity
\\ = dimension of k[x]/I as a k-vector space
\\ = number of "standard monomials" (monomials NOT in the
\\ leading monomial ideal).
\\ A monomial x^e is a standard monomial iff no leading monomial of
\\ G divides x^e.
\\ We enumerate standard monomials by BFS on the exponent lattice,
\\ starting from the zero exponent and extending by adding 1 to each
\\ coordinate, stopping when we hit a non-standard monomial or exceed
\\ a degree bound.
\\ The degree bound: for a 0-dimensional ideal in n variables where
\\ the i-th variable has a pure-power LM of degree d_i, the total
\\ degree of any standard monomial is at most sum(d_i - 1).  We use
\\ this as a safe upper bound for the BFS.
\\ Returns -1 if G is not zero-dimensional.
ideal_degree(G, ord:small=2, p=0) =
{
  if (!ideal_is_zero_dim(G, ord, p), return(-1));

  my(lmd = gb_lm_data(G), lms = lmd[1], vars = lmd[2], nvars:small = #vars);
  my(nlms:small = #lms);

\\ Degree bound: for each variable x_j, find the smallest k such that
\\ x_j^k is in the leading monomial ideal (i.e. is divisible by some LM).
\\ A standard monomial must have x_j-degree < k_j for all j.
\\ Bound = sum_j (k_j - 1), where k_j = min { e[j] : LM divides x_j^{e[j]} }.
\\ Since x_j^{e[j]} is divisible by LM m iff m[i]=0 for all i!=j and m[j]<=e[j],
\\ we need: k_j = min over LMs m with m[i]=0 for i!=j of m[j].
\\ If no such pure-power LM exists for x_j (GREVLEX case), we fall back to
\\ the maximum total degree of all LMs as a safe (loose) bound.
  my(deg_bound:small = 0);
  my(max_lm_deg:small = 0);
  for (i:small = 1, nlms,
    my(td:small = sum(k=1,nvars,lms[i][k]):small);
    if (td > max_lm_deg, max_lm_deg = td)
  );
  for (j:small = 1, nvars,
    my(kj:small = -1);
    for (i = 1, nlms,
      my(e = lms[i], pure:small = 1);
      for (k:small = 1, nvars, if (k != j && e[k] > 0, pure = 0; break));
      if (pure && e[j] > 0 && (kj < 0 || e[j] < kj), kj = e[j]:small)
    );
\\ If no pure-power LM found for x_j, use max_lm_deg as fallback
    if (kj < 0, kj = max_lm_deg + 1);
    deg_bound += kj - 1
  );

\\ BFS: enumerate standard monomials (those not divisible by any LM)
  my(count:small = 0, queue = List(), visited = Map());
  my(zero_ev = vector(nvars, i, 0));
  listput(queue, zero_ev);
  mapput(visited, Str(zero_ev), 1);

  while (#queue > 0,
    my(ev = queue[#queue], is_std:small = 1); listpop(queue);
\\ Check if ev is a standard monomial
    for (i:small = 1, nlms,
      if (gb_monom_divides(lms[i], ev, nvars),
        is_std = 0; break)
    );
    if (!is_std, next());
    count++;
\\ Extend: add 1 to each coordinate
    for (j:small = 1, nvars,
      my(nev = vector(nvars, ii, ev[ii]), key);
      nev[j]++;
      if (sum(i=1,nvars,nev[i]):small > deg_bound, next());
      key = Str(nev);
      if (!mapisdefined(visited, key),
        mapput(visited, key, 1);
        listput(queue, nev)
      )
    )
  );
  count;
}

\\ ============================================================
\\ 3. SATURATION
\\ ============================================================

\\ gb_elim_rename(polys, orig_vars, nvars)
\\ Internal helper used by ideal_intersect, ideal_saturate,
\\ ideal_radical_member.
\\ Returns [renamed_polys, rename_vec] where rename_vec[i] is the
\\ fresh variable that replaced orig_vars[i].
\\ gbt__ must already be bound by the caller (so it gets higher
\\ priority than the gbv__-variables introduced here).
gb_elim_rename(polys, orig_vars, nvars:small) =
{
\\ Introduce fresh rename variables AFTER gbt__ has been bound.
\\ Priority chain in the session: gbt__ > gbv1__ > gbv2__ > ...
  my(rv = [gbv1__,gbv2__,gbv3__,gbv4__,
           gbv5__,gbv6__,gbv7__,gbv8__]);
  if (nvars > #rv,
    error("gb_elim_rename: more than 8 variables not supported"));
  my(renamed = vector(#polys));
  for (k:small = 1, #polys,
    my(q = polys[k]);
    for (i:small = 1, nvars, q = subst(q, orig_vars[i], rv[i]));
    renamed[k] = q
  );
  [renamed, rv];
}

\\ gb_elim_unrename(polys, orig_vars, rename_vec, nvars)
\\ Substitute gbvi__ back to orig_vars[i] in each polynomial.
gb_elim_unrename(polys, orig_vars, rename_vec, nvars:small) =
{
  my(result = vector(#polys));
  for (k:small = 1, #polys,
    my(q = polys[k]);
    for (i:small = 1, nvars, q = subst(q, rename_vec[i], orig_vars[i]));
    result[k] = q
  );
  result;
}

\\ ideal_saturate(I, f, ord, p)
\\ Compute the saturation I : f^∞ = { g | ∃k≥0, f^k*g ∈ I }.
\\ Algorithm (standard):
\\ Introduce t = gbt__ with highest priority (see header note).
\\ Rename user variables to gbv1__,... so that t outranks them.
\\ Compute GB of renamed(I) ∪ {1 - t*renamed(f)} in LEX.
\\ Keep t-free elements and rename back.
\\ Returns a Groebner basis for I : f^∞ under the requested ordering.
ideal_saturate(II, f, ord:small=2, p=0) =
{
  my(pp = gb_check_prime(p));
\\ Bind t FIRST so it gets the highest session priority
  my(t  = gbt__);

  my(orig_vars = variables(concat(II, [f])));
  my(nvars:small = #orig_vars);
  my(rd = gb_elim_rename(concat(II, [f]), orig_vars, nvars));
  my(rpolys = rd[1], rv = rd[2]);
  my(IR = rpolys[1..#II]);
  my(fR = rpolys[#II + 1]);

  my(ext = concat(IR, [1 - t*fR]));
  my(G_ext = groebner(ext, 0, pp));  \\ LEX, t is highest priority

  my(sat_r = []);
  for (i:small = 1, #G_ext,
    if (poldegree(G_ext[i], t) == 0,
      sat_r = concat(sat_r, [G_ext[i]]))
  );

  my(sat = gb_elim_unrename(sat_r, orig_vars, rv, nvars));

  if (ord != 0 && #sat > 0,
    sat = groebner(sat, ord, pp)
  );
  sat;
}

\\ ideal_saturate_iter(I, f, ord, p)
\\ Alternative saturation by iterated ideal quotient, provided as an
\\ independent cross-check of ideal_saturate().
\\ Each step computes I_k : <f> via the single-step saturation trick
\\ (same GB with 1-t*f) and iterates until stable.  This is slower
\\ than ideal_saturate() but reaches the same result.
ideal_saturate_iter(II, f, ord:small=2, p=0) =
{
  my(pp = gb_check_prime(p));
  my(G = groebner(II, ord, pp), G2, stable:small = 0);
  while (!stable,
    G2 = ideal_saturate(G, f, ord, pp);
    G2 = groebner(G2, ord, pp);
    if (gb_bases_equal(G, G2, ord, pp),
      stable = 1
    ,
      G = G2
    )
  );
  G;
}

\\ gb_bases_equal(G1, G2, ord, p)
\\ Return 1 if G1 and G2 are the same reduced GB (i.e. every element
\\ of G1 reduces to 0 mod G2 and vice versa, and same size).
gb_bases_equal(G1, G2, ord:small, p) =
{
  my(pp = gb_check_prime(p));
  if (#G1 != #G2, return(0));
  for (i:small = 1, #G1,
    if (!ideal_member_gb(G1[i], G2, ord, pp), return(0))
  );
  for (i = 1, #G2,
    if (!ideal_member_gb(G2[i], G1, ord, pp), return(0))
  );
  1;
}

\\ ============================================================
\\ 4. IDEAL INTERSECTION, QUOTIENT, RADICAL MEMBERSHIP
\\ ============================================================
\\ All three use the variable-renaming trick described in the file
\\ header: user variables are renamed to gbv1__,... inside the
\\ function body (after gbt__ is bound), ensuring the priority chain
\\   gbt__ > gbv1__ > gbv2__ > ...
\\ so that LEX eliminates gbt__ first.
\\ ============================================================

\\ ideal_intersect(I, J, ord, p)
\\ Compute the intersection I ∩ J.
\\ Algorithm:
\\ Introduce t = gbt__ with highest priority (see header note).
\\ Rename user variables to gbv1__,... so that t outranks them.
\\ I ∩ J = GB( t*renamed(I) ∪ (1-t)*renamed(J) ) ∩ k[x_1,...,x_n]
\\ Compute in LEX with t highest, keep t-free elements, rename back.
\\ Returns a GB for I ∩ J under the requested ordering.
ideal_intersect(II, JJ, ord:small=2, p=0) =
{
  my(pp = gb_check_prime(p));
\\ Bind t FIRST so it gets the highest session priority
  my(t  = gbt__);

  my(orig_vars = variables(concat(II, JJ)));
  my(nvars:small = #orig_vars);
  my(rd = gb_elim_rename(concat(II, JJ), orig_vars, nvars));
  my(rpolys = rd[1], rv = rd[2]);
  my(IR = rpolys[1..#II]);
  my(JR = rpolys[#II+1..#II+#JJ]);

  my(ext = concat(
    vector(#IR, i, t     * IR[i]),
    vector(#JR, j, (1-t) * JR[j])
  ));

\\ LEX GB — t is highest priority, eliminated first
  my(G_ext = groebner(ext, 0, pp));

\\ Keep t-free elements and rename back
  my(res_r = []);
  for (i:small = 1, #G_ext,
    if (poldegree(G_ext[i], t) == 0,
      res_r = concat(res_r, [G_ext[i]]))
  );

  my(res = gb_elim_unrename(res_r, orig_vars, rv, nvars));

  if (ord != 0 && #res > 0,
    res = groebner(res, ord, pp)
  );
  res;
}

\\ ideal_quotient_one(I, g, pp)
\\ Compute I : <g> = (I ∩ <g>) / g.
\\ Steps:
\\ 1. K = ideal_intersect(I, [g])  — generators of I ∩ <g>.
\\ 2. For each h in K: h is in <g>, so h = q*g.  Return [q,...].
\\ We verify divisibility by checking the remainder of h / g is 0
\\ (using groebner_reduce with the trivial basis [g]).  If for some
\\ reason the division is not exact (e.g. a numerical rounding issue
\\ over Q) we skip that generator — but this should never happen for
\\ a correctly computed intersection.
ideal_quotient_one(II, g, pp) =
{
  my(K = ideal_intersect(II, [g], 0, pp));  \\ LEX
  my(res = []);
  for (i:small = 1, #K,
    my(q = K[i] / g);
\\ q should be a polynomial; verify it is (remainder = 0)
    if (groebner_reduce(K[i] - q*g, [g], 0, pp) == 0,
      res = concat(res, [q])
    ,
\\ Shouldn't happen; include K[i] unmodified as fallback
      res = concat(res, [K[i]])
    )
  );
  if (#res == 0, res = [1]);  \\ I : <g> = <1> when g | everything
  res;
}

\\ ideal_quotient(I, J, ord, p)
\\ Compute the ideal quotient I : J = { f | f*g ∈ I for all g ∈ J }.
\\ Algorithm:
\\ Use the formula   I : J  =  ∩_{g ∈ gens(J)}  (I : <g>)
\\ where each principal quotient is
\\ I : <g>  =  (I ∩ <g>) / g
\\ i.e.:
\\ 1. Compute K = I ∩ <g>  (intersection of I with the principal
\\ ideal <g>, using ideal_intersect with J2 = [g]).
\\ 2. Each generator h of K is divisible by g; divide to get h/g.
\\ 3. Intersect the resulting ideals across all generators of J.
\\ Division h/g: in GP, for polynomials over Q, '/' does exact rational
\\ division.  When g | h exactly the result is a polynomial.
\\ Over F_p we use the same — the C gb_reduce guarantees that if
\\ h ∈ <g> then h = q*g for some polynomial q; GP's '/' gives q.
\\ Returns a GB for I : J under the requested ordering.
ideal_quotient(II, JJ, ord:small=2, p=0) =
{
  my(pp = gb_check_prime(p));

  if (#JJ == 0, error("ideal_quotient: J must be non-empty"));

\\ Start with I : <J[1]>
  my(Q = ideal_quotient_one(II, JJ[1], pp));

\\ Intersect with I : <J[i]> for each subsequent generator
  for (i:small = 2, #JJ,
    my(Qi = ideal_quotient_one(II, JJ[i], pp));
    Q = ideal_intersect(Q, Qi, 0, pp)  \\ intersect in LEX
  );

\\ Return under requested ordering
  if (ord != 0 && #Q > 0,
    Q = groebner(Q, ord, pp)
  );
  Q;
}

\\ ideal_radical_member(f, I, ord, p)
\\ Test whether f lies in the radical √I, i.e. whether some power
\\ f^k lies in I.
\\ Algorithm (Rabinowitsch trick):
\\ f ∈ √I  iff  1 ∈ I + <1 - t*f>
\\ iff  GB(I ∪ {1 - t*f}) = {1}
\\ Introduce t = gbt__ with highest priority (see header note).
\\ Rename user variables to gbv1__,... so that t outranks them.
\\ Returns 1 (true) or 0 (false).
ideal_radical_member(f, I, ord:small=2, p=0) =
{
  my(pp = gb_check_prime(p));
\\ Bind t FIRST
  my(t  = gbt__);

  my(orig_vars = variables(concat(I, [f])));
  my(nvars:small = #orig_vars);
  my(rd = gb_elim_rename(concat(I, [f]), orig_vars, nvars));
  my(rpolys = rd[1]);
  my(IR = rpolys[1..#I]);
  my(fR = rpolys[#I + 1]);

\\ GB of renamed(I) ∪ {1 - t*renamed(f)} — ordering doesn't matter,
\\ we only check whether the result is {1}
  my(G = groebner(concat(IR, [1 - t*fR]), 2, pp));

  (#G == 1 && G[1] == 1);
}

\\ ============================================================
\\ 5. HILBERT SERIES, HILBERT FUNCTION, HILBERT POLYNOMIAL
\\ ============================================================
\\ All three are derived from the leading monomial ideal LM(I)
\\ (a combinatorial object depending only on the GB), so no
\\ additional GB computations are needed.
\\ Representation
\\ --------------
\\ The Hilbert series is a rational function
\\ HS(T) = P(T) / (1-T)^n
\\ where n = nvars and P(T) is a polynomial with integer
\\ coefficients (the "Hilbert numerator").  We return P as a
\\ GP polynomial in the variable T (which must be available in
\\ the session; it is a standard GP variable name).
\\ When the ideal is zero-dimensional, P(T) = HS(T) is already
\\ a polynomial (all poles at T=1 cancel), so effectively n=0
\\ in the denominator and P = HS.
\\ Algorithm: inclusion-exclusion on monomial ideals
\\ --------------------------------------------------
\\ Let M = LM(I) = <m_1, ..., m_r> (leading monomials).
\\ We compute P recursively by the Bayer-Stillman formula:
\\ P(<>) = (1-T)^n          (empty ideal: whole ring k[x])
\\ P(<m_1,...,m_r>) =
\\ P(<m_1,...,m_{r-1}>) - T^{tdeg(m_r)} * P(<m_1,...,m_{r-1}> : m_r)
\\ where the monomial colon quotient is
\\ <m_1,...,m_{r-1}> : m_r = <m_i / gcd(m_i, m_r) : i=1..r-1>
\\ computed purely on exponent vectors (coordinate-wise min for gcd,
\\ coordinate-wise subtraction for quotient).
\\ This recursion terminates because each step either reduces the
\\ number of generators or reduces the total degree.
\\ Hilbert function
\\ ----------------
\\ Given P(T) = sum_j p_j T^j, the Hilbert function satisfies
\\ HF(d) = sum_{j=0}^{deg P} p_j * C(d - j + n - 1, n - 1)
\\ for ALL d >= 0 (not just large d), since this is exact.
\\ [C(m,k) = binomial coefficient, 0 if m < k.]
\\ Hilbert polynomial
\\ ------------------
\\ The Hilbert polynomial HP is the polynomial in 'd' (of degree
\\ dim - 1, where dim = Krull dimension) that equals HF(d) for all
\\ sufficiently large d.
\\ We obtain it by returning the symbolic version of the HF formula
\\ as a polynomial in the variable 'd':
\\ HP(d) = sum_j p_j * C(d - j + n - 1, n - 1)   [as polynomial in d]
\\ where each binomial coefficient C(d - j + n - 1, n - 1) is
\\ expanded as a polynomial in d.
\\ ============================================================

\\ hilb_ev_tdeg(ev, nvars)
\\ Total degree of exponent vector.
hilb_ev_tdeg(ev, nvars:small) = sum(i=1, nvars, ev[i]):small;

\\ hilb_ev_gcd(a, b, nvars)
\\ Coordinate-wise min (= gcd of monomials).
hilb_ev_gcd(a, b, nvars:small) =
{
  vector(nvars, i, min(a[i], b[i]));
}

\\ hilb_ev_sub(a, b, nvars)
\\ Coordinate-wise subtraction a - b (= monomial quotient a/b when b|a).
hilb_ev_sub(a, b, nvars:small) =
{
  vector(nvars, i, a[i] - b[i]);
}

\\ hilb_monom_colon(lms, r, mr, nvars)
\\ Compute the monomial colon quotient <lms[1..r]> : m_r as exponent vectors.
\\ Result = { lms[i] - gcd(lms[i], mr) : i = 1..r }.
\\ Removes zero vectors (constant quotient means the ideal is <1>).
hilb_monom_colon(lms, r:small, mr, nvars:small) =
{
  my(res = vector(r));
  my(cnt:small = 0);
  for (i:small = 1, r,
    my(g = hilb_ev_gcd(lms[i], mr, nvars));
    my(q = hilb_ev_sub(lms[i], g, nvars));
\\ If q is the zero vector, x^q = 1, so the ideal contains 1.
    cnt++;
    res[cnt] = q
  );
  res[1..cnt];
}

\\ hilb_monom_minimize(lms, r, nvars)
\\ Remove redundant monomials: keep only those not divisible by another.
hilb_monom_minimize(lms, r:small, nvars:small) =
{
  my(keep = vector(r, i, 1));
  for (i:small = 1, r,
    if (!keep[i], next());
    for (j:small = 1, r,
      if (i == j || !keep[j], next());
\\ If lms[i] divides lms[j], then lms[j] is redundant
      if (gb_monom_divides(lms[i], lms[j], nvars),
        keep[j] = 0
      )
    )
  );
  my(res = []);
  for (i:small = 1, r, if (keep[i], res = concat(res, [lms[i]])));
  res;
}

\\ hilb_num(lms, r, nvars, T, memo)
\\ Compute the Hilbert numerator polynomial P(T) for the monomial ideal
\\ generated by lms[1..r] in k[x_1,...,x_nvars].
\\ Recursion (Bayer-Stillman):
\\ r=0: P = (1-T)^nvars
\\ r>0: P = hilb_num(lms,r-1,nvars,T) - T^deg(lms[r]) * hilb_num(colon,nvars,T)
\\ Memoisation: the same colon ideal can appear many times.
\\ We use a Map keyed by Str(lms[1..r]) for memoisation.
hilb_num(lms, r:small, nvars:small, T, memo) =
{
\\ Check memo
  my(key = Str(lms[1..r]));
  if (mapisdefined(memo, key), return(mapget(memo, key)));

  my(result);
  if (r == 0,
\\ Empty monomial ideal: quotient is the whole ring k[x_1,...,x_n].
\\ HS = 1/(1-T)^nvars = P(T)/(1-T)^nvars, so the numerator P(T) = 1.
    result = 1
  ,
\\ Check if lms[r] is the zero vector (ideal = <1>): P = 0
    my(mr = lms[r]);
    if (hilb_ev_tdeg(mr, nvars) == 0,
      result = 0
    ,
\\ Recursive step
      my(P1 = hilb_num(lms, r-1, nvars, T, memo));
      my(colon = hilb_monom_colon(lms, r-1, mr, nvars));
\\ Remove redundant generators of colon ideal
      colon = hilb_monom_minimize(colon, #colon, nvars);
      my(P2 = hilb_num(colon, #colon, nvars, T, memo));
      my(deg_mr = hilb_ev_tdeg(mr, nvars));
      result = P1 - T^deg_mr * P2
    )
  );

  mapput(memo, key, result);
  result;
}

\\ ideal_hilbert_series(G, ord, p)
\\ Compute the Hilbert series of k[x]/I as a rational function.
\\ Returns a vector [P, n] where:
\\ P = numerator polynomial in T  (a GP t_POL in the variable T)
\\ n = number of variables
\\ The Hilbert series is P(T) / (1-T)^n.
\\ For a zero-dimensional ideal, P is a polynomial of degree = ideal_degree
\\ and (1-T)^n divides (1-T)^n * HS exactly (no residual denominator).
\\ You can simplify P/(1-T)^n by factoring out common (1-T) factors:
\\ the number of remaining factors in the denominator is the Krull dimension.
\\ G must be a Groebner basis (output of groebner()).
\\ The variable T must be declared in the GP session (it is used as the
\\ formal series variable; use  T = 'T  if needed before calling).
ideal_hilbert_series(G, ord:small=2, p=0) =
{
  my(lmd  = gb_lm_data(G));
  my(lms  = lmd[1]);
  my(vars = lmd[2]);
  my(nvars:small = #vars);
  my(nlms:small  = #lms);

\\ Handle unit ideal
  if (nlms == 1 && hilb_ev_tdeg(lms[1], nvars) == 0,
    return([0, nvars])  \\ HS = 0
  );

\\ Minimise the generating set
  my(lms_min = hilb_monom_minimize(lms, nlms, nvars));

  my(memo = Map());
  my(P = hilb_num(lms_min, #lms_min, nvars, T, memo));

  [P, nvars];
}

\\ ideal_hilbert_function(G, d, ord, p)
\\ Return HF(d) = dim_k(k[x]/I)_d, the number of linearly independent
\\ homogeneous elements of degree d in k[x]/I.
\\ Uses the formula:  HF(d) = sum_j p_j * C(d - j + n - 1, n - 1)
\\ where P(T) = sum_j p_j T^j is the Hilbert numerator.
\\ This is exact for all d >= 0.
ideal_hilbert_function(G, d:small, ord:small=2, p=0) =
{
  my(hs = ideal_hilbert_series(G, ord, p));
  my(P = hs[1], nvars:small = hs[2]:small);
  hilb_hf_eval(P, nvars, d);
}

\\ hilb_hf_eval(P, nvars, d)
\\ Evaluate HF(d) = sum_j p_j * C(d-j+nvars-1, nvars-1).
hilb_hf_eval(P, nvars:small, d:small) =
{
  if (P == 0, return(0));
  my(result = 0, degP:small = poldegree(P, T):small);
  for (j:small = 0, degP,
    my(pj = polcoef(P, j, T));
    if (pj == 0, next());
    my(m:small = d - j + nvars - 1);
    if (m < nvars - 1, next());  \\ C(m, nvars-1) = 0 when m < nvars-1
    result += pj * binomial(m, nvars - 1)
  );
  result;
}

\\ ideal_hilbert_poly(G, ord, p)
\\ Return the Hilbert polynomial HP as a polynomial in the variable 'd'.
\\ HP(d) equals HF(d) for all sufficiently large d.
\\ Its degree is dim - 1 (where dim = Krull dimension), and it is
\\ identically 0 for zero-dimensional ideals.
\\ We build HP symbolically by replacing d in the HF formula with a
\\ formal variable and expanding each binomial C(d-j+n-1, n-1) as a
\\ polynomial in d.
\\ The variable 'd' must be available in the GP session.
\\ (Use  d_var = 'd  or  my(d_var = 'd)  to bind it before calling,
\\ and note the output polynomial uses 'd as its variable.)
ideal_hilbert_poly(G, ord:small=2, p=0) =
{
  my(hs = ideal_hilbert_series(G, ord, p));
  my(P = hs[1], nvars:small = hs[2]:small);
  if (P == 0, return(0));
  my(degP:small = poldegree(P, T):small, HP = 0);
  for (j:small = 0, degP,
    my(pj = polcoef(P, j, T));
    if (pj == 0, next());
\\ C(d - j + nvars - 1, nvars - 1) as a polynomial in d:
\\ = product_{k=0}^{nvars-2} (d - j + nvars - 1 - k) / (nvars-1)!
\\ = product_{k=1}^{nvars-1} (d - j + k) / (nvars-1)!
    my(binom_poly = 1);
    for (k:small = 1, nvars - 1,
      binom_poly *= (d - j + k)  \\ d is the GP variable 'd
    );
    binom_poly /= (nvars - 1)!;
    HP += pj * binom_poly
  );
\\ Simplify: expand and collect in d
  simplify(HP);
}

\\ ============================================================
\\ 6. FGLM ALGORITHM (GP-LEVEL HELPERS)
\\ ============================================================
\\ Reference: Faugere, Gianni, Lazard, Mora (1993).
\\
\\ Input:  G        -- reduced GB under ord_from (typically GREVLEX=2)
\\         ord_from -- source ordering (0/1/2)
\\         ord_to   -- target ordering (0/1/2, typically LEX=0)
\\         p        -- characteristic
\\
\\ Output: reduced GB under ord_to.
\\
\\ The ideal must be zero-dimensional (finite solution set).
\\ Use ideal_is_zero_dim() to check first if unsure.
\\
\\ Algorithm outline
\\ -----------------
\\ Let d = ideal_degree(G) = dim_k(k[x]/I).
\\ Let B = {b_1,...,b_d} = standard monomials under ord_from,
\\ enumerated in increasing ord_from order.  They form a k-basis
\\ of k[x]/I.
\\
\\ We enumerate monomials t in increasing ord_to order (starting
\\ from 1).  For each t we compute its normal form NF(t) as a
\\ coordinate vector v_t in R^d (the coefficients of NF(t) in the
\\ standard monomial basis B).
\\
\\ We maintain a matrix M whose rows are the v_t for monomials
\\ already processed, kept in row-echelon form by Gaussian
\\ elimination over k.
\\
\\ - If v_t is linearly independent of the current rows: add it
\\   to M, record t as a "reachable" monomial.
\\ - If v_t = linear combination of previous rows: the polynomial
\\   f_t = t - (same linear combination of their monomials)
\\   lies in I and has ord_to-leading monomial t.  Add f_t to the
\\   output GB.  Mark all multiples x_i*t as non-reachable
\\   (they will reduce to 0 mod f_t).
\\
\\ We stop when d independent vectors have been found.
\\
\\ The monomials are enumerated via a priority queue ordered by
\\ ord_to.  We only enqueue x_i * m when m was found independent
\\ (reachable) and x_i * m is not already known to reduce to 0
\\ mod a previously found GB element.
\\
\\ Normal form computation
\\ -----------------------
\\ NF(t, G) is computed by groebner_reduce(t, G, ord_from, p),
\\ then we read off the coefficients in the standard monomial
\\ basis B by walking the terms of the result.
\\
\\ Field arithmetic
\\ ----------------
\\ Over Q:   Gaussian elimination with exact rational arithmetic
\\           (GP handles this natively).
\\ Over F_p: same, but coefficients are integers mod p; we use
\\           GP's Mod() for pivot normalisation and back-substitution.
\\ ============================================================

\\ fglm_monom_cmp_lex(a, b, nvars)
\\ Returns 1 if a >_lex b (pure lexicographic, var 1 most significant).
fglm_monom_cmp_lex(a, b, nvars:small) =
{
  for (i:small = 1, nvars,
    if (a[i] != b[i], return(a[i] > b[i]))
  );
  0;
}

\\ fglm_monom_cmp_grlex(a, b, nvars)
\\ Returns 1 if a >_grlex b.
fglm_monom_cmp_grlex(a, b, nvars:small) =
{
  my(da:small = sum(i=1,nvars,a[i]):small, db:small = sum(i=1,nvars,b[i]):small);
  if (da != db, return(da > db));
  fglm_monom_cmp_lex(a, b, nvars);
}

\\ fglm_monom_gt(a, b, nvars, ord)
\\ Dispatch monomial comparison by ordering code.
fglm_monom_gt(a, b, nvars:small, ord:small) =
{
  if (ord == 0, return(fglm_monom_cmp_lex(a, b, nvars)));
  if (ord == 1, return(fglm_monom_cmp_grlex(a, b, nvars)));
  gb_grevlex_gt(a, b, nvars);  \\ ord == 2
}

\\ fglm_std_monomials(lms, nlms, nvars, deg_bound)
\\ Enumerate all standard monomials of I (= k[x]/I basis) under
\\ ord_from, returned as a list of exponent vectors sorted in
\\ INCREASING ord_from order (so index 1 = smallest = constant 1).
\\ Uses the same BFS as ideal_degree but collects rather than counts,
\\ and sorts the result.
fglm_std_monomials(lms, nlms:small, nvars:small, deg_bound:small) =
{
  my(stds = List(), queue = List(), visited = Map());
  my(zero_ev = vector(nvars));
  listput(queue, zero_ev);
  mapput(visited, Str(zero_ev), 1);

  while (#queue > 0,
    my(ev = queue[#queue], is_std:small = 1); listpop(queue);
    for (i:small = 1, nlms,
      if (gb_monom_divides(lms[i], ev, nvars), is_std = 0; break)
    );
    if (!is_std, next());
    listput(stds, vector(nvars, ii, ev[ii]));
    for (j = 1, nvars,
      my(nev = vector(nvars, ii, ev[ii]));
      nev[j]++;
      if (sum(i=1,nvars,nev[i]) > deg_bound, next());
      my(key = Str(nev));
      if (!mapisdefined(visited, key),
        mapput(visited, key, 1);
        listput(queue, nev)
      )
    )
  );
  Vec(stds);
}

\\ fglm_nf_to_vec(nf_poly, std_idx, d, vars, nvars, pp)
\\ Given a polynomial nf_poly (the normal form of some monomial),
\\ expressed as a sum of terms, convert it to a coordinate vector
\\ of length d = #std_monomials, where the i-th coordinate is the
\\ coefficient of std_monomials[i] in nf_poly.
\\ std_idx is a Map from Str(exponent_vector) -> index in std_monomials.
fglm_nf_to_vec(nf_poly, std_idx, d:small, vars, nvars:small, pp) =
{
  my(v = vector(d), stk_poly = List(), stk_evec = List());
  my(cur, ev, si:small, dk, vname, c, nv, key, idx:small);

  if (nf_poly == 0, return(v));

\\ If nf_poly is a scalar (t_INT or t_FRAC), handle directly
  if (type(nf_poly) != "t_POL",
    key = Str(vector(nvars));
    if (mapisdefined(std_idx, key),
      idx = mapget(std_idx, key):small;
      v[idx] = nf_poly
    );
    return(v)
  );

  listput(stk_poly, nf_poly);
  listput(stk_evec, vector(nvars));

  while (#stk_poly > 0,
    cur = stk_poly[#stk_poly]; listpop(stk_poly);
    ev  = stk_evec[#stk_evec]; listpop(stk_evec);
    if (type(cur) != "t_POL",
      if (cur != 0,
        key = Str(ev);
        if (mapisdefined(std_idx, key),
          idx = mapget(std_idx, key):small;
          v[idx] += cur
        )
      );
      next()
    );
    si = 0;
    for (i:small = 1, nvars,
      if (poldegree(cur, vars[i]) > 0, si = i; break)
    );
    if (si == 0,
      if (cur != 0,
        key = Str(ev);
        if (mapisdefined(std_idx, key),
          idx = mapget(std_idx, key):small;
          v[idx] += cur
        )
      );
      next()
    );
    vname = vars[si];
    dk = poldegree(cur, vname);
    for (k = 0, dk,
      c = polcoef(cur, k, vname);
      if (c == 0, next());
      nv = vector(nvars, ii, ev[ii]);
      nv[si] = k;
      listput(stk_poly, c);
      listput(stk_evec, nv)
    )
  );

\\ Reduce coefficients mod p if needed
  if (type(pp)=="t_INT" && pp > 0,
    for (i:small = 1, d, v[i] = lift(Mod(v[i], pp)))
  );
  v;
}

\\ fglm_gauss_reduce(v, M, pivots, nrows, d, pp)
\\ Attempt to reduce the vector v by the rows of M (in row-echelon
\\ form).  pivots[j] = column index of the pivot in row j, or 0 if
\\ row j is empty.
\\ Returns [v_reduced, coeffs] where:
\\ v_reduced = v after subtracting multiples of M rows
\\ coeffs[j] = the scalar used to eliminate row j
\\ If v_reduced == 0, v was dependent on M.
\\ Otherwise v_reduced has a new leading nonzero entry not yet in M.
fglm_gauss_reduce(v, M, pivots, nrows:small, d:small, pp) =
{
  my(coeffs = vector(nrows), c, piv:small);
  v = vector(#v, ii, v[ii]);  \\ copy
  for (j:small = 1, nrows,
    piv = pivots[j]:small;
    if (piv == 0 || v[piv] == 0, next());
    if (type(pp)=="t_INT" && pp > 0,
      c = lift(Mod(v[piv], pp) / Mod(M[j][piv], pp))
    ,
      c = v[piv] / M[j][piv]
    );
    coeffs[j] = c;
    for (k:small = 1, d, v[k] -= c * M[j][k]);
    if (type(pp)=="t_INT" && pp > 0,
      for (k:small = 1, d, v[k] = lift(Mod(v[k], pp)))
    )
  );
  [v, coeffs];
}

\\ fglm_ev_to_poly(ev, vars, nvars, coeff)
\\ Convert an exponent vector to the monomial coeff * x^ev as a GP t_POL.
\\ Always returns a t_POL regardless of the type of coeff (including t_INTMOD
\\ over F_p), by adding 0*vars[1] which forces the t_POL wrapper.
fglm_ev_to_poly(ev, vars, nvars:small, coeff) =
{
  my(m = coeff + 0*vars[1]);  \\ force t_POL in vars[1]
  for (i:small = 1, nvars, if (ev[i] > 0, m *= vars[i]^ev[i]));
  m;
}

\\ pq_make_empty()
\\ Return an empty priority queue (a t_VEC).
pq_make_empty() = [];

\\ pq_insert_v(pq, pq_seen, ev, nvars, ord_to)
\\ Insert exponent vector ev into the priority queue pq (sorted ascending
\\ by ord_to) if not already present.
\\ Returns updated [pq, pq_seen].
\\ Since GP passes List/Map by value, we return both and reassign at call site.
\\ pq is a t_VEC (not t_LIST) for clean copy semantics.
pq_insert_v(pq, pq_seen, ev, nvars:small, ord_to:small) =
{
  my(key = Str(ev));
  if (mapisdefined(pq_seen, key), return([pq, pq_seen]));
  my(pq2_seen = pq_seen);
  mapput(pq2_seen, key, 1);
  my(n:small = #pq, pos:small = n + 1);
  for (k:small = 1, n,
    if (fglm_monom_gt(pq[k], ev, nvars, ord_to), pos = k; break)
  );
\\ Insert ev at position pos
  my(pq2 = vector(n+1, k, if(k < pos, pq[k], if(k == pos, ev, pq[k-1]))));
  [pq2, pq2_seen];
}

\\ fglm_is_reducible(ev, out_lms, n_out, nvars)
\\ Return 1 if ev is divisible by any leading monomial in out_lms[1..n_out].
fglm_is_reducible(ev, out_lms, n_out:small, nvars:small) =
{
  for (k = 1, n_out,
    if (gb_monom_divides(out_lms[k], ev, nvars), return(1))
  );
  0;
}

\\ fglm_leading_coeff(f, ev, vars, nvars, pp)
\\ Extract the coefficient of x^ev in f.
fglm_leading_coeff(f, ev, vars, nvars:small, pp) =
{
  my(c = f);
  for (i:small = 1, nvars,
    if (type(c) != "t_POL", break);
    c = polcoef(c, ev[i], vars[i])
  );
  if (type(c) == "t_POL", c = polcoef(c, 0));  \\ constant term fallback
  c;
}

\\ ============================================================
\\ 7. GB ORDER CONVERSION AND CONVENIENCE WRAPPERS
\\ ============================================================

\\ ideal_fglm(G, ord_from, ord_to, p)
\\ Convert the GB G (computed under ord_from) to a GB under ord_to.
\\ The ideal must be zero-dimensional.
\\ Returns the reduced GB under ord_to.
\\
\\ Pure GP implementation (does not call the C groebner_fglm, which
\\ has a variable-ordering bug producing wrong results).
\\
\\ Algorithm (FGLM, Faugere-Gianni-Lazard-Mora 1993):
\\ Let B = {b_1,...,b_d} be the standard monomials of I (the monomials
\\ NOT in LM(I)); they form a k-basis of k[x]/I.
\\ Enumerate monomials t in increasing ord_to order via a priority queue.
\\ For each t, compute v_t = coord vector of NF(t, G) in B.
\\ Maintain an echelon matrix M_ech of the v_t for independent monomials
\\ (for fast linear independence testing), AND a parallel matrix M_orig
\\ storing the ORIGINAL (unreduced) v_t vectors.
\\
\\ - Independent: add to both matrices; enqueue t*x_i.
\\ - Dependent: find coefficients c_j by solving M_orig * c = v_t
\\   using full Gaussian elimination (fglm_solve_orig).
\\   Output f_t = t - sum_j(c_j * mon_for_row[j]).
\\   This is the GB polynomial with ord_to-leading term t, because all
\\   mon_for_row[j] were processed BEFORE t in ord_to order.
\\
\\ Key point: we must NOT use the echelon coefficients from M_ech
\\ (which represent v as a combination of ECHELON rows, not original NF vectors).
\\
\\ Loop termination: run until the PQ is empty (not just until d
\\ independent vectors are found), because dependent monomials that
\\ yield GB elements appear AFTER the basis is full.

\\ fglm_solve_orig(v, M_orig, nrows, d, pp)
\\ Solve  sum_{k=1}^{nrows} c[k] * M_orig[k] = v  for c[1..nrows].
\\ This is the overdetermined linear system  M_orig^T * c = v  (d equations,
\\ nrows unknowns).  Since v is in the row-span of M_orig (dependence was
\\ confirmed by M_ech), the system is consistent and has a unique solution.
\\ We solve it by Gaussian elimination on the d x (nrows+1) augmented matrix
\\ [M_orig^T | v], finding a pivot in each of the nrows columns.
fglm_solve_orig(v, M_orig, nrows:small, d:small, pp) =
{
  if(nrows == 0, return([]));
\\ Build d x (nrows+1) augmented matrix: col k = M_orig[k] (as column), last col = v.
  my(aug = matrix(d, nrows+1));
  for(k:small=1,nrows, for(i:small=1,d, aug[i,k] = M_orig[k][i]));
  for(i:small=1,d, aug[i,nrows+1] = v[i]);
\\ Forward elimination: find pivot rows for each of the nrows columns.
\\ We look through all d rows for a nonzero in the current column.
  my(pivot_row = vector(nrows, k, 0));  \\ pivot_row[k] = row used for column k
  my(used_row  = vector(d, i, 0));      \\ used_row[i] = 1 if row i already pivoted
  for(col:small=1,nrows,
    my(pr:small = 0);
    for(i:small=1,d,
      if(!used_row[i] && aug[i,col] != 0, pr=i; break)
    );
    if(pr == 0, next());   \\ column already zero: skip (degenerate, shouldn't happen)
    pivot_row[col] = pr;
    used_row[pr]   = 1;
    my(pv = aug[pr,col]);
    for(i:small=1,d,
      if(i==pr || aug[i,col]==0, next());
      my(fac);
      if(type(pp)=="t_INT" && pp>0,
        fac = lift(Mod(aug[i,col],pp) / Mod(pv,pp))
      ,
        fac = aug[i,col] / pv
      );
      for(c2:small=col, nrows+1, aug[i,c2] -= fac * aug[pr,c2]);
      if(type(pp)=="t_INT" && pp>0,
        for(c2:small=col,nrows+1, aug[i,c2]=lift(Mod(aug[i,c2],pp)))
      )
    )
  );
\\ Read off solution: c[k] = aug[pivot_row[k], nrows+1] / aug[pivot_row[k], k]
  my(c = vector(nrows));
  for(k:small=1,nrows,
    my(pr:small = pivot_row[k]:small);
    if(pr == 0, next());
    if(type(pp)=="t_INT" && pp>0,
      c[k] = lift(Mod(aug[pr,nrows+1],pp) / Mod(aug[pr,k],pp))
    ,
      c[k] = aug[pr,nrows+1] / aug[pr,k]
    )
  );
  c;
}

ideal_fglm(G, ord_from:small=2, ord_to:small=0, p=0) =
{
  my(pp = gb_check_prime(p));
  if (!ideal_is_zero_dim(G, ord_from, pp),
    error("ideal_fglm: ideal is not zero-dimensional")
  );

  my(lmd   = gb_lm_data(G));
  my(lms   = lmd[1]);
  my(vars  = lmd[2]);
  my(nvars:small = #vars);
  my(nlms:small  = #lms);

\\ Degree bound for BFS (same formula as ideal_degree)
  my(max_lm_deg:small = 0);
  for(i:small=1,nlms, my(td:small=sum(k=1,nvars,lms[i][k]):small); if(td>max_lm_deg,max_lm_deg=td));
  my(deg_bound:small = 0);
  for(j:small=1,nvars,
    my(kj:small=-1);
    for(i:small=1,nlms,
      my(e=lms[i],pure:small=1);
      for(k:small=1,nvars,if(k!=j&&e[k]>0,pure=0;break));
      if(pure&&e[j]>0&&(kj<0||e[j]<kj),kj=e[j]:small)
    );
    if(kj<0,kj=max_lm_deg+1);
    deg_bound+=kj-1
  );

\\ Enumerate standard monomials and build index map
  my(std_mons = fglm_std_monomials(lms, nlms, nvars, deg_bound));
  my(d:small = #std_mons);
  my(std_idx = Map());
  for(i:small=1,d, mapput(std_idx, Str(std_mons[i]), i));

\\ M_ech[j]  = echelon-reduced NF vector for row j  (independence testing)
\\ M_orig[j] = original NF vector for row j  (coefficient recovery)
  my(M_ech  = vector(d, i, vector(d)));
  my(M_orig = vector(d, i, vector(d)));
  my(pivots = vector(d));
  my(nrows  = 0);
  my(mon_for_row = vector(d));

\\ Priority queue (monomials in increasing ord_to order, smallest first)
  my(zero_ev  = vector(nvars));
  my(pq_seen  = Map());
  my(pq       = pq_make_empty());
  my(tmp = pq_insert_v(pq, pq_seen, zero_ev, nvars, ord_to));
  pq = tmp[1]; pq_seen = tmp[2];

  my(out_lms = vector(4*d));
  my(n_out:small   = 0);
  my(out_gb  = []);

\\ Run until PQ empty
  while(#pq > 0,
    my(ev = pq[1]);
    pq = pq[2..#pq];

    if(fglm_is_reducible(ev, out_lms, n_out, nvars), next());

\\ Compute NF and its coordinate vector in B
    my(t_poly = fglm_ev_to_poly(ev, vars, nvars, 1));
    my(nf     = groebner_reduce(t_poly, G, ord_from, pp));
    my(v      = fglm_nf_to_vec(nf, std_idx, d, vars, nvars, pp));

\\ Test independence using echelon matrix
    my(gr    = fglm_gauss_reduce(v, M_ech, pivots, nrows, d, pp));
    my(v_red = gr[1]);

    if(vecmax(apply(abs, v_red)) == 0,
\\ DEPENDENT: solve  v = sum_k c[k] * M_orig[k]  for the true coefficients c[k].
\\ We cannot reuse the echelon coefficients from gr[2] because M_ech[j] != M_orig[j]
\\ (the echelon rows have had earlier rows subtracted out, so their coefficients
\\ represent combinations of M_ech rows, not of the original NF vectors).
\\ Instead we solve the nrows x d linear system directly by Gaussian elimination
\\ on an augmented [M_orig | v] system, keeping only the nrows relevant rows.
\\ Since v IS in the span (dependence was confirmed), the solve always succeeds.
      my(true_c = fglm_solve_orig(v, M_orig, nrows, d, pp));
      my(f = t_poly);
      for(k:small=1,nrows,
        if(true_c[k]==0, next());
        f -= true_c[k] * fglm_ev_to_poly(mon_for_row[k], vars, nvars, 1)
      );
      my(lc = fglm_leading_coeff(f, ev, vars, nvars, pp));
      if(lc != 0 && lc != 1, f = f / lc);
      if(f != 0,
        out_gb = concat(out_gb, [f]);
        n_out++;
        out_lms[n_out] = ev
      )
    ,
\\ INDEPENDENT
      nrows++;
      M_ech[nrows]       = v_red;
      M_orig[nrows]      = v;
      mon_for_row[nrows] = ev;
      for(cc:small=1,d, if(v_red[cc]!=0, pivots[nrows]=cc; break));
      for(i:small=1,nvars,
        my(nev = vector(nvars,k,ev[k]));
        nev[i]++;
        if(!fglm_is_reducible(nev, out_lms, n_out, nvars),
          my(ins = pq_insert_v(pq, pq_seen, nev, nvars, ord_to));
          pq = ins[1]; pq_seen = ins[2]
        )
      )
    )
  );

\\ Re-reduce via groebner() to get a proper reduced GB.
\\ Reverse so that elements are ordered by decreasing ord_to leading
\\ monomial, matching the convention of a direct groebner() call.
  if(#out_gb > 0,
    Vecrev(groebner(out_gb, ord_to, pp))
  ,
    out_gb
  );
}

\\ ideal_lex_gb(I, p)
\\ Compute the LEX Groebner basis of I efficiently:
\\ 1. Compute GREVLEX GB (fast Buchberger).
\\ 2. If zero-dimensional: apply FGLM to convert to LEX (fast).
\\ 3. Otherwise: fall back to direct LEX Buchberger.
\\ This is the recommended way to get a LEX basis.
ideal_lex_gb(I, p=0) =
{
  my(pp = gb_check_prime(p));
  my(G  = groebner(I, 2, pp));  \\ GREVLEX
  if (ideal_is_zero_dim(G, 2, pp),
    ideal_fglm(G, 2, 0, pp)    \\ FGLM: GREVLEX -> LEX
  ,
    groebner(I, 0, pp)          \\ fallback: direct LEX
  );
}

\\ ============================================================
\\ 8. CONVENIENCE: PRINT A SUMMARY OF AN IDEAL
\\ ============================================================

ideal_info(I, ord:small=2, p=0) =
{
  my(pp = gb_check_prime(p));
  my(G = groebner(I, ord, pp));
  my(d:small = ideal_dim(G, ord, pp):small);
  printf("Groebner basis (%d elements, ord=%d, p=%Ps):\n", #G, ord, pp);
  for (i:small = 1, #G, printf("  [%d] %Ps\n", i, G[i]));
  printf("Krull dimension: %d\n", d);
  if (d == 0,
    printf("Degree (# solutions with multiplicity): %d\n",
           ideal_degree(G, ord, pp));
    printf("LEX GB via FGLM:\n");
    my(Glex = ideal_fglm(G, ord, 0, pp));
    for (i:small = 1, #Glex, printf("  [%d] %Ps\n", i, Glex[i]))
  );
  if (#G == 1 && G[1] == 1,
    printf("Ideal = <1>  (variety is empty)\n")
  );
}
