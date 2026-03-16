/* ============================================================
   benchmark_katsura4.gp
   Timing comparison: GREVLEX+FGLM  vs  direct LEX Buchberger
   for the Katsura-4 polynomial system.

   Prerequisites:
     install(groebner,        "GD2,L,DG",  "groebner",        "./gp_groebner_fp.so")
     install(groebner_reduce, "GGD2,L,DG", "groebner_reduce", "./gp_groebner_fp.so")
     \r groebner_tools.gp

   The Katsura-4 system
   --------------------
   Origin: statistical mechanics (Katsura, Fukuda, 1990).
   5 variables x > y > z > w > v  (= u_0, u_1, u_2, u_3, u_4).
   5 equations (1 linear + 4 quadratic).
   16 solutions over C (counted with multiplicity).

   Why the timing gap?
   -------------------
   GREVLEX Buchberger is fast (< 1s): smaller S-polynomials,
   modest coefficient growth.
   FGLM converts GREVLEX->LEX in O(d^3) = O(16^3) steps of
   Gaussian elimination, never computing S-polynomials.
   Direct LEX Buchberger is slow (~20-60s): severe coefficient
   swell in 5 variables.
   ============================================================ */

bench_check(name, ok, PASS, FAIL) =
{
  if (ok,
    printf("  PASS  %s\n", name); PASS++
  ,
    printf("  FAIL  %s\n", name); FAIL++
  );
}

bench_run() =
{
  print("=================================================");
  print(" Katsura-4: GREVLEX+FGLM vs direct LEX");
  print("=================================================");
  print("");

  my(f1 = x + 2*y + 2*z + 2*w + 2*v - 1);
  my(f2 = x^2 + 2*y^2 + 2*z^2 + 2*w^2 + 2*v^2 - x);
  my(f3 = 2*x*y + 2*y*z + 2*z*w + 2*w*v - y);
  my(f4 = 2*x*z + y^2 + 2*y*w + 2*z*v - z);
  my(f5 = 2*x*w + 2*y*z + 2*y*v - w);
  my(V  = [f1, f2, f3, f4, f5]);

  print("System (5 equations in x > y > z > w > v):");
  for (i = 1, #V, printf("  f%d = %Ps\n", i, V[i]));
  print("");

  /* ==========================================================
     METHOD 1: GREVLEX + FGLM
     ========================================================== */

  print("--- Method 1: GREVLEX Buchberger + FGLM ---");
  print("");

  gettime();
  my(G_grevlex = groebner(V, 2));
  my(t_grevlex = gettime());
  printf("  GREVLEX GB:   %.3f seconds  (%d elements)\n",
         t_grevlex / 1000., #G_grevlex);

  my(T = 'T);
  gettime();
  my(G_fglm = ideal_fglm(G_grevlex, 2, 0));
  my(t_fglm = gettime());
  printf("  FGLM conv.:   %.3f seconds  (%d elements)\n",
         t_fglm / 1000., #G_fglm);

  my(t_fast = t_grevlex + t_fglm);
  printf("  Total:        %.3f seconds\n", t_fast / 1000.);
  print("");

  /* ==========================================================
     METHOD 2: Direct LEX Buchberger
     ========================================================== */

  print("--- Method 2: Direct LEX Buchberger ---");
  print("");
  gettime();
  my(G_lex = groebner(V, 0));
  my(t_lex = gettime());
  printf("  Time:         %.3f seconds  (%d elements)\n",
         t_lex / 1000., #G_lex);
  printf("  Last element: univariate in v, degree %d\n",
         poldegree(G_lex[#G_lex], v));
  print("");

  printf("Speedup (LEX / GREVLEX+FGLM): %.1fx\n",
         t_lex * 1. / t_fast);
  print("");

  /* ==========================================================
     CORRECTNESS CHECKS
     ========================================================== */

  print("--- Correctness checks ---");
  print("");
  my(PASS = 0, FAIL = 0);

  /* 1. Same number of elements */
  bench_check("Same basis size",
    #G_fglm == #G_lex, PASS, FAIL);

  /* 2. FGLM elements reduce to 0 mod direct LEX */
  my(ok2 = 1);
  for (i = 1, #G_fglm,
    if (groebner_reduce(G_fglm[i], G_lex, 0) != 0, ok2 = 0; break)
  );
  bench_check("FGLM LEX reduces to 0 mod direct LEX", ok2, PASS, FAIL);

  /* 3. Direct LEX elements reduce to 0 mod FGLM */
  my(ok3 = 1);
  for (i = 1, #G_lex,
    if (groebner_reduce(G_lex[i], G_fglm, 0) != 0, ok3 = 0; break)
  );
  bench_check("Direct LEX reduces to 0 mod FGLM LEX", ok3, PASS, FAIL);

  /* 4. All generators reduce to 0 mod FGLM LEX */
  my(ok4 = 1);
  for (i = 1, #V,
    if (groebner_reduce(V[i], G_fglm, 0) != 0, ok4 = 0; break)
  );
  bench_check("All generators reduce to 0 mod FGLM LEX", ok4, PASS, FAIL);

  /* 5. Last FGLM element is univariate in v of degree 16 */
  my(last = G_fglm[#G_fglm]);
  my(ok5 = poldegree(last,v) == 16
        && poldegree(last,x) == 0
        && poldegree(last,y) == 0
        && poldegree(last,z) == 0
        && poldegree(last,w) == 0);
  bench_check("Last FGLM element: univariate in v, degree 16",
    ok5, PASS, FAIL);

  /* 6. ideal_degree = 16 */
  bench_check("ideal_degree = 16  (= 2^4, Katsura-4)",
    ideal_degree(G_grevlex) == 16, PASS, FAIL);

  /* ==========================================================
     SUMMARY
     ========================================================== */

  print("");
  print("=================================================");
  printf(" GREVLEX:          %.3f s\n", t_grevlex / 1000.);
  printf(" FGLM:             %.3f s\n", t_fglm    / 1000.);
  printf(" GREVLEX+FGLM:     %.3f s\n", t_fast    / 1000.);
  printf(" LEX direct:       %.3f s\n", t_lex     / 1000.);
  printf(" Speedup:          %.1fx\n",  t_lex * 1. / t_fast);
  print("-------------------------------------------------");
  printf(" Checks: %d PASS, %d FAIL\n", PASS, FAIL);
  print("=================================================");
}

bench_run()
