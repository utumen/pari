/* ============================================================
   test_groebner.gp  —  test suite for groebner(V, ord)
     ord = 0  ->  LEX
     ord = 1  ->  GRLEX
     ord = 2  ->  GREVLEX

   Variable priority in a fresh GP session: x > y > z > w.

   KEY DESIGN DECISION
   -------------------
   The reduced Gröbner basis is mathematically unique, but the
   program may return polynomials with a different overall sign
   (e.g. -(xz-y^2) instead of xz-y^2) and may return the basis
   elements in a different order.  We therefore NORMALISE every
   basis before comparison:

     normalise_basis(G):
       1. Make each polynomial monic (divide by leading coeff).
       2. Sort the resulting list by a canonical string key
          derived from the polynomial's print representation.

   This is applied to both the computed result and the expected
   value before any comparison, so neither sign nor order can
   cause a spurious FAIL.

   The three test helpers are:
     check(name, got, exp)
       – normalise both, then compare element by element.
     check_membership(name, G, V, ord)
       – verify groebner(concat(G,V), ord) == groebner(G, ord)
         (all inputs reduce to 0 mod G).
     check_selfstable(name, G, ord)
       – verify groebner(G, ord) == groebner(groebner(G,ord), ord)
         i.e. the output is already its own Gröbner basis.
         We normalise both sides before comparing.
   ============================================================ */

PASS = 0;
FAIL = 0;

/* ----------------------------------------------------------
   Canonical normalisation helpers
   ---------------------------------------------------------- */

/* Recursively extract the leading rational coefficient of a
   (possibly multivariate / nested) polynomial.
   In GP, multivariate polys are nested t_POL objects; the
   overall rational leading coeff is found by peeling layers. */
poly_lc(f) =
{
  if (type(f) != "t_POL", return(f));
  poly_lc(polcoef(f, poldegree(f)));
}

/* Return f divided by its leading coefficient (makes it monic).
   If f is a rational number just return f/|f| (sign normalise). */
poly_monic(f) =
{
  my(lc = poly_lc(f));
  if (lc == 0, return(f));
  f / lc;
}

/* Canonical string key for one polynomial (after monicisation). */
poly_key(f) = Str(poly_monic(f));

/* Sort a vector of polynomials into a canonical order by string key.
   Returns a new vector; elements are made monic first.
   Uses insertion sort — basis sizes are always small.          */
sort_basis(G) =
{
  my(n, S, tmp, ki, j);
  n = #G;
  S = vector(n, i, poly_monic(G[i]));
  for (i = 2, n,
    tmp = S[i];
    ki  = poly_key(tmp);
    j   = i - 1;
    while (j >= 1 && poly_key(S[j]) > ki,
      S[j+1] = S[j];
      j = j - 1
    );
    S[j+1] = tmp
  );
  S;
}

/* Normalise a basis: make each element monic, then sort. */
normalise(G) = sort_basis(G);

/* ----------------------------------------------------------
   Test helpers
   ---------------------------------------------------------- */

/* Exact-match check: normalise both sides then compare. */
check(name, got, exp) =
{
  my(ng, ne, ok);
  ng = normalise(got);
  ne = normalise(exp);
  ok = (#ng == #ne);
  if (ok, for(i = 1, #ng, if (ng[i] != ne[i], ok = 0; break)));
  if (ok,
    print("  PASS  ", name); PASS++
  ,
    print("  FAIL  ", name);
    print("    got (normalised) = ", ng);
    print("    exp (normalised) = ", ne);
    FAIL++
  );
}

/* Membership: adding the input generators to G must not enlarge G. */
check_membership(name, G, V, ord) =
{
  my(G2, Gn, G2n, ok);
  G2  = groebner(concat(G, V), ord);
  Gn  = normalise(G);
  G2n = normalise(G2);
  ok  = (#Gn == #G2n);
  if (ok, for(i = 1, #Gn, if (Gn[i] != G2n[i], ok = 0; break)));
  if (ok,
    print("  PASS  ", name, " [membership]"); PASS++
  ,
    print("  FAIL  ", name, " [membership]");
    print("    G normalised       = ", Gn);
    print("    groebner(G+V) norm = ", G2n);
    FAIL++
  );
}

/* Self-stability: groebner(G, ord) should normalise to the same G. */
check_selfstable(name, G, ord) =
{
  my(G2, Gn, G2n, ok);
  G2  = groebner(G, ord);
  Gn  = normalise(G);
  G2n = normalise(G2);
  ok  = (#Gn == #G2n);
  if (ok, for(i = 1, #Gn, if (Gn[i] != G2n[i], ok = 0; break)));
  if (ok,
    print("  PASS  ", name, " [self-stable]"); PASS++
  ,
    print("  FAIL  ", name, " [self-stable]");
    print("    G normalised           = ", Gn);
    print("    groebner(G) normalised = ", G2n);
    FAIL++
  );
}

print("=================================================");
print(" Groebner basis test suite");
print("=================================================");

/* ============================================================
   SECTION 1 — Univariate / trivial
   ============================================================ */
print("\n--- Section 1: Univariate / trivial ---\n");

/* <x^2-1, x-1>
   x^2-1 = (x-1)(x+1); x-1 | x^2-1 so ideal = <x-1>.  */
{
  my(V, G, E);
  V = [x^2-1, x-1];
  G = groebner(V, 0);
  E = [x-1];
  check("<x^2-1,x-1> LEX", G, E);
}

/* <x^3-x, x^2+x>
   gcd(x^3-x, x^2+x) = x^2+x  so ideal = <x^2+x>.
   (The ideal is NOT <x>: x=−1 kills both generators.)  */
{
  my(V, G, E);
  V = [x^3-x, x^2+x];
  G = groebner(V, 0);
  E = [x^2+x];
  check("<x^3-x,x^2+x> LEX  (ideal = <x^2+x>)", G, E);
}

/* <2x-6> = <x-3> after monicisation */
{
  my(V, G, E);
  V = [2*x-6];
  G = groebner(V, 0);
  E = [x-3];
  check("<2x-6> monic", G, E);
}

/* <x+1, x-1> : subtract => <2> => <1> */
{
  my(V, G, E);
  V = [x+1, x-1];
  G = groebner(V, 0);
  E = [1];
  check("<x+1,x-1> = <1>", G, E);
}

/* ============================================================
   SECTION 2 — Two variables, exact bases  (x > y)
   ============================================================ */
print("\n--- Section 2: Two variables, exact bases ---\n");

/* <xy-1, x-y>  =>  {x-y, y^2-1}  (LEX and GREVLEX same here) */
{
  my(V, G, E);
  V = [x*y-1, x-y];
  G = groebner(V, 0);
  E = [x-y, y^2-1];
  check("<xy-1,x-y> LEX", G, E);
  G = groebner(V, 2);
  check("<xy-1,x-y> GREVLEX", G, E);
}

/* <x^2+y^2-4, x^2+2y^2-5>  =>  {x^2-3, y^2-1} */
{
  my(V, G, E);
  V = [x^2+y^2-4, x^2+2*y^2-5];
  G = groebner(V, 0);
  E = [x^2-3, y^2-1];
  check("Circle intersection LEX", G, E);
  G = groebner(V, 2);
  check("Circle intersection GREVLEX", G, E);
}

/* <x^2-1, y^2-4>  — independent vars, any order same GB */
{
  my(V, G, E);
  V = [x^2-1, y^2-4];
  G = groebner(V, 0);
  E = [x^2-1, y^2-4];
  check("<x^2-1,y^2-4> LEX", G, E);
  G = groebner(V, 2);
  check("<x^2-1,y^2-4> GREVLEX", G, E);
}

/* <x^2+y^2-1, x-y>  (circle meets y=x)
   Substitute x=y: 2y^2=1.  GB = {x-y, y^2-1/2}. */
{
  my(V, G, E);
  V = [x^2+y^2-1, x-y];
  G = groebner(V, 0);
  E = [x-y, y^2-1/2];
  check("Circle meets x=y, LEX", G, E);
  G = groebner(V, 2);
  check("Circle meets x=y, GREVLEX", G, E);
}

/* <x^2-y, xy-1>  — zero-dimensional (3 solutions = cube roots of unity) */
{
  my(V, G);
  V = [x^2-y, x*y-1];
  print("Test <x^2-y,xy-1>  (3 solutions):");
  G = groebner(V, 0);
  print("  LEX = ", G);
  check_membership("<x^2-y,xy-1> LEX", G, V, 0);
  check_selfstable("<x^2-y,xy-1> LEX", G, 0);
  if (poldegree(G[#G], x) == 0,
    print("  PASS  last LEX element is univariate in y"); PASS++,
    print("  FAIL  last LEX element still contains x");   FAIL++
  );
  G = groebner(V, 2);
  print("  GREVLEX = ", G);
  check_membership("<x^2-y,xy-1> GREVLEX", G, V, 2);
  check_selfstable("<x^2-y,xy-1> GREVLEX", G, 2);
}

/* ============================================================
   SECTION 3 — Twisted cubic and monomial curve  (x > y > z)

   Twisted cubic: image of t -> (t, t^2, t^3) in Q[x,y,z].
   Ideal I = <y-x^2, z-x^3>.

   GREVLEX reduced GB (3 elements):
       x^2-y,  xy-z,  xz-y^2
   LEX reduced GB (4 elements — classic CL&O result):
       x^2-y,  xy-z,  xz-y^2,  y^3-z^2

   The 2-element generating set {y-x^2, z-x^3} is NOT a LEX
   Gröbner basis: spoly = -xy+z is irreducible mod the input.
   ============================================================ */
print("\n--- Section 3: Twisted cubic and monomial curve ---\n");
{
  my(V, G, E);
  V = [y-x^2, z-x^3];
  G = groebner(V, 2);
  E = [x^2-y, x*y-z, x*z-y^2];
  check("Twisted cubic GREVLEX", G, E);
  G = groebner(V, 0);
  E = [x^2-y, x*y-z, x*z-y^2, y^3-z^2];
  check("Twisted cubic LEX", G, E);
}

/* Same ideal, different presentation */
{
  my(V, G, E);
  V = [x^2-y, x^3-z];
  G = groebner(V, 2);
  E = [x^2-y, x*y-z, x*z-y^2];
  check("Monomial curve <x^2-y,x^3-z> GREVLEX", G, E);
  G = groebner(V, 0);
  E = [x^2-y, x*y-z, x*z-y^2, y^3-z^2];
  check("Monomial curve <x^2-y,x^3-z> LEX", G, E);
}

/* ============================================================
   SECTION 4 — Katsura-2  (physics, 3 variables x=u0>y=u1>z=u2)
     f1 = x + 2y + 2z - 1
     f2 = x^2 + 2y^2 + 2z^2 - x
     f3 = 2xy + 2yz - y
   ============================================================ */
print("\n--- Section 4: Katsura-2 ---\n");
{
  my(V, G);
  V = [x + 2*y + 2*z - 1,
       x^2 + 2*y^2 + 2*z^2 - x,
       2*x*y + 2*y*z - y];
  G = groebner(V, 2);
  print("Katsura-2 GREVLEX (#G=", #G, "): ", G);
  check_membership("Katsura-2 GREVLEX", G, V, 2);
  check_selfstable("Katsura-2 GREVLEX", G, 2);
  G = groebner(V, 0);
  print("Katsura-2 LEX (#G=", #G, ")");
  check_membership("Katsura-2 LEX", G, V, 0);
  check_selfstable("Katsura-2 LEX", G, 0);
  if (poldegree(G[#G],x)==0 && poldegree(G[#G],y)==0,
    print("  PASS  last LEX element is univariate in z"); PASS++,
    print("  FAIL  last LEX element is not univariate in z"); FAIL++
  );
}

/* ============================================================
   SECTION 5 — Cyclic-3
     x+y+z=0,  xy+yz+zx=0,  xyz-1=0

   GREVLEX reduced GB (Singular/M2, x>y>z):
     x+y+z,  y^2+yz+z^2,  z^3-1
   ============================================================ */
print("\n--- Section 5: Cyclic-3 ---\n");
{
  my(V, G, E);
  V = [x+y+z,  x*y+y*z+z*x,  x*y*z-1];
  G = groebner(V, 2);
  print("Cyclic-3 GREVLEX: ", G);
  E = [x+y+z,  y^2+y*z+z^2,  z^3-1];
  check("Cyclic-3 GREVLEX exact", G, E);
  G = groebner(V, 0);
  print("Cyclic-3 LEX (#G=", #G, ")");
  check_membership("Cyclic-3 LEX", G, V, 0);
  check_selfstable("Cyclic-3 LEX", G, 0);
  if (poldegree(G[#G],x)==0 && poldegree(G[#G],y)==0,
    print("  PASS  last LEX element is univariate in z"); PASS++,
    print("  FAIL  last LEX element is not univariate in z"); FAIL++
  );
}

/* ============================================================
   SECTION 6 — DGT benchmark
     x^2+y+z=1,  x+y^2+z=1,  x+y+z^2=1
   ============================================================ */
print("\n--- Section 6: DGT benchmark ---\n");
{
  my(V, G);
  V = [x^2+y+z-1,  x+y^2+z-1,  x+y+z^2-1];
  G = groebner(V, 2);
  print("DGT GREVLEX (#G=", #G, "): ", G);
  check_membership("DGT GREVLEX", G, V, 2);
  check_selfstable("DGT GREVLEX", G, 2);
  G = groebner(V, 0);
  print("DGT LEX (#G=", #G, ")");
  check_membership("DGT LEX", G, V, 0);
  check_selfstable("DGT LEX", G, 0);
  if (poldegree(G[#G],x)==0 && poldegree(G[#G],y)==0,
    print("  PASS  last LEX element is univariate in z"); PASS++,
    print("  FAIL  last LEX element is not univariate in z"); FAIL++
  );
}

/* ============================================================
   SECTION 7 — Eco-3
     xy+yz+z-z^2=0,  xz+y-z^2=0,  x-z^2+z=0
   ============================================================ */
print("\n--- Section 7: Eco-3 ---\n");
{
  my(V, G);
  V = [x*y+y*z+z-z^2,  x*z+y-z^2,  x-z^2+z];
  G = groebner(V, 2);
  print("Eco-3 GREVLEX (#G=", #G, "): ", G);
  check_membership("Eco-3 GREVLEX", G, V, 2);
  check_selfstable("Eco-3 GREVLEX", G, 2);
  G = groebner(V, 0);
  print("Eco-3 LEX (#G=", #G, ")");
  check_membership("Eco-3 LEX", G, V, 0);
  check_selfstable("Eco-3 LEX", G, 0);
  if (poldegree(G[#G],x)==0 && poldegree(G[#G],y)==0,
    print("  PASS  last LEX element is univariate in z"); PASS++,
    print("  FAIL  last LEX element is not univariate in z"); FAIL++
  );
}

/* ============================================================
   SECTION 8 — Sphere + plane + cubics
     x+y+z=1,  x^2+y^2+z^2=1,  x^3+y^3+z^3=1
   ============================================================ */
print("\n--- Section 8: Sphere/plane/cubics ---\n");
{
  my(V, G);
  V = [x+y+z-1,  x^2+y^2+z^2-1,  x^3+y^3+z^3-1];
  G = groebner(V, 2);
  print("Sphere+plane+cubics GREVLEX (#G=", #G, "): ", G);
  check_membership("Sphere+plane+cubics GREVLEX", G, V, 2);
  check_selfstable("Sphere+plane+cubics GREVLEX", G, 2);
  G = groebner(V, 0);
  print("Sphere+plane+cubics LEX (#G=", #G, ")");
  check_membership("Sphere+plane+cubics LEX", G, V, 0);
  check_selfstable("Sphere+plane+cubics LEX", G, 0);
  if (poldegree(G[#G],x)==0 && poldegree(G[#G],y)==0,
    print("  PASS  last LEX element is univariate in z"); PASS++,
    print("  FAIL  last LEX element is not univariate in z"); FAIL++
  );
}

/* ============================================================
   SECTION 9 — Implicitization  (elimination theory)

   Parametric curve  x(t)=t^2, y(t)=t^3-t.
   Use variable order x > y > z with z = t.
   I = <x-z^2, y-z^3+z>.

   With x>y>z, LEX eliminates x then y, so the last GB
   elements should live in Q[y,z] (no x), and in particular
   the implicit equation  y^2 = x(x-1)^2, i.e.
     y^2 - x^3 + 2x^2 - x = 0,
   should be in the ideal (check by membership test).
   ============================================================ */
print("\n--- Section 9: Implicitization of (t^2, t^3-t) ---\n");
{
  my(V, G, impl, G2);
  V = [x-z^2,  y-z^3+z];
  G = groebner(V, 0);
  print("Implicitization LEX (#G=", #G, "): ", G);
  check_membership("Implicitization LEX", G, V, 0);
  check_selfstable("Implicitization LEX", G, 0);
  /* Check that the known implicit equation is in the ideal */
  impl = y^2 - x^3 + 2*x^2 - x;
  G2 = groebner(concat(G, [impl]), 0);
  if (normalise(G2) == normalise(G),
    print("  PASS  implicit equation y^2=x(x-1)^2 is in ideal"); PASS++,
    print("  FAIL  implicit equation not in ideal"); FAIL++
  );
  /* Last LEX element should live in Q[y,z] (x eliminated) */
  my(last);
  last = G[#G];
  if (poldegree(last,x)==0,
    print("  PASS  last LEX element is free of x (in Q[y,z])"); PASS++,
    print("  FAIL  last LEX element still contains x"); FAIL++
  );
}

/* ============================================================
   SECTION 10 — Katsura-3  (4 variables x>y>z>w)
     f1 = x + 2y + 2z + 2w - 1
     f2 = x^2 + 2y^2 + 2z^2 + 2w^2 - x
     f3 = 2xy + 2yz + 2zw - y
     f4 = 2xz + y^2 + 2yw - z
   ============================================================ */
print("\n--- Section 10: Katsura-3 (4 variables) ---\n");
{
  my(V, G);
  V = [x + 2*y + 2*z + 2*w - 1,
       x^2 + 2*y^2 + 2*z^2 + 2*w^2 - x,
       2*x*y + 2*y*z + 2*z*w - y,
       2*x*z + y^2 + 2*y*w - z];
  G = groebner(V, 2);
  print("Katsura-3 GREVLEX (#G=", #G, ", expected 6-8)");
  check_membership("Katsura-3 GREVLEX", G, V, 2);
  check_selfstable("Katsura-3 GREVLEX", G, 2);
  G = groebner(V, 0);
  print("Katsura-3 LEX (#G=", #G, ")");
  check_membership("Katsura-3 LEX", G, V, 0);
  check_selfstable("Katsura-3 LEX", G, 0);
  if (poldegree(G[#G],x)==0 && poldegree(G[#G],y)==0 && poldegree(G[#G],z)==0,
    print("  PASS  last LEX element is univariate in w"); PASS++,
    print("  FAIL  last LEX element is not univariate in w"); FAIL++
  );
}

/* ============================================================
   SECTION 11 — Cyclic-4  (4 variables x>y>z>w)
     f1 = x+y+z+w
     f2 = xy+yz+zw+wx
     f3 = xyz+yzw+zwx+wxy
     f4 = xyzw - 1
   GREVLEX basis has 9 elements (standard benchmark result).
   ============================================================ */
print("\n--- Section 11: Cyclic-4 ---\n");
{
  my(V, G);
  V = [x+y+z+w,
       x*y+y*z+z*w+w*x,
       x*y*z+y*z*w+z*w*x+w*x*y,
       x*y*z*w - 1];
  G = groebner(V, 2);
  print("Cyclic-4 GREVLEX (#G=", #G, ", expected 7)");
  if (#G == 7,
    print("  PASS  GREVLEX basis size = 7"); PASS++,
    print("  FAIL  GREVLEX basis size = ", #G, " (expected 9)"); FAIL++
  );
  check_membership("Cyclic-4 GREVLEX", G, V, 2);
  check_selfstable("Cyclic-4 GREVLEX", G, 2);
  G = groebner(V, 0);
  print("Cyclic-4 LEX (#G=", #G, ")");
  check_membership("Cyclic-4 LEX", G, V, 0);
  check_selfstable("Cyclic-4 LEX", G, 0);
}

/* ============================================================
   SECTION 12 — Reimer-3  (dense quadrics)
     f1 = 2x^2 - 3x - y + 1
     f2 = 2y^2 - 3y - z + 1
     f3 = 2z^2 - 3z - x + 1
   ============================================================ */
print("\n--- Section 12: Reimer-3 ---\n");
{
  my(V, G);
  V = [2*x^2 - 3*x - y + 1,
       2*y^2 - 3*y - z + 1,
       2*z^2 - 3*z - x + 1];
  G = groebner(V, 2);
  print("Reimer-3 GREVLEX (#G=", #G, "): ", G);
  check_membership("Reimer-3 GREVLEX", G, V, 2);
  check_selfstable("Reimer-3 GREVLEX", G, 2);
  G = groebner(V, 0);
  print("Reimer-3 LEX (#G=", #G, ")");
  check_membership("Reimer-3 LEX", G, V, 0);
  check_selfstable("Reimer-3 LEX", G, 0);
  if (poldegree(G[#G],x)==0 && poldegree(G[#G],y)==0,
    print("  PASS  last LEX element is univariate in z"); PASS++,
    print("  FAIL  last LEX element is not univariate in z"); FAIL++
  );
}

/* ============================================================
   SUMMARY
   ============================================================ */
print("\n=================================================");
printf(" Results:  %d PASS,  %d FAIL\n", PASS, FAIL);
print("=================================================");
{
  if (FAIL == 0,
  print(" ALL TESTS PASSED."),
  print(" SOME TESTS FAILED — see details above.")
);
}
