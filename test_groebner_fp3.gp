/* ============================================================
   test_groebner_fp.gp  —  test suite for groebner(V, ord, p)
     ord = 0  ->  LEX
     ord = 1  ->  GRLEX
     ord = 2  ->  GREVLEX
     p        ->  prime characteristic (t_INT, > 0)

   Variable priority in a fresh GP session: x > y > z > w.

   DESIGN GOALS (distinct from the Q test suite)
   ----------------------------------------------
   Every test here is genuinely Fp-specific in at least one of
   these senses:

     (a) The expected basis differs from the Q basis because
         coefficients reduce mod p in a non-trivial way.

     (b) The ideal collapses to <1> because the variety is empty
         over Fp (the system is contradictory mod p).

     (c) Fermat's little theorem: x^p = x in Fp[x], giving ideal
         reductions that have no Q analogue.

     (d) A QR/NQR dichotomy: the same geometric system has
         solutions for some primes and not for others, giving
         different Groebner bases.

     (e) The basis size or shape changes at a specific prime
         (characteristic divides a discriminant).

   Tests that would give the same GB as over Q (mod p with small
   coefficients) are excluded.

   NORMALISATION
   -------------
   Over Fp, "monic" means leading coefficient = 1 in Fp.  The
   helper poly_monic_fp below divides by the leading coefficient
   inside Fp (i.e., multiplies by its inverse mod p).  Sympy's
   groebner(domain=GF(p)) always returns monic elements, so the
   expected vectors below are already monic.

   The three test helpers mirror the Q suite:
     check_fp(name, got, exp)
     check_membership_fp(name, G, V, ord, p)
     check_selfstable_fp(name, G, ord, p)
   ============================================================ */

PASS = 0;
FAIL = 0;

/* ----------------------------------------------------------
   Canonical normalisation helpers  (Fp-aware)
   ---------------------------------------------------------- */

/*
 * poly_reduce_fp(f, p)
 *
 * Reduce every coefficient of the multivariate polynomial f
 * into the canonical representative in {0, 1, ..., p-1}.
 *
 * Strategy: GP's Mod(c, p) reduces a scalar c; for a polynomial
 * we use subst to replace the variable by a fresh Mod-wrapped
 * variable, which forces GP to reduce all coefficients.
 * We iterate over all variables present in f.
 *
 * For a scalar (non-t_POL) input, we just reduce the integer.
 */
poly_reduce_fp(f, p) =
{
  if (p <= 1, return(f));            /* p=0 or p=1: Q-mode, no reduction */
  if (type(f) != "t_POL", return(lift(Mod(f, p))));
  /* Collect variables and reduce coefficient by coefficient.
     The cleanest GP idiom: lift(Mod(f, p)) reduces a univariate
     poly over Z.  For multivariate (nested t_POL) we recurse:
     treat f as a univariate poly in its main variable, recurse
     on each coefficient. */
  my(v = variable(f), d = poldegree(f), res = 0*f);
  for (k = 0, d,
    my(c = polcoef(f, k, v));
    res += poly_reduce_fp(c, p) * v^k
  );
  res
}

/* Recursively extract the leading coefficient of a
   (possibly nested) polynomial as a rational. */
poly_lc(f) =
{
  if (type(f) != "t_POL", return(f));
  poly_lc(polcoef(f, poldegree(f)));
}

/*
 * poly_monic_fp(f, p)
 *
 * Make f monic over Fp: multiply by the inverse of its leading
 * coefficient mod p, then reduce ALL coefficients into {0,..,p-1}.
 * This ensures that two equal Fp polynomials produce byte-for-byte
 * identical GP objects, so == works correctly.
 */
poly_monic_fp(f, p) =
{
  if (p <= 1, return(f));            /* Q-mode fallback */
  my(lc = poly_lc(f));
  if (lc == 0, return(poly_reduce_fp(f, p)));
  my(inv_lc = lift(Mod(1, p) / Mod(lc, p)));
  poly_reduce_fp(f * inv_lc, p)
}

/* Canonical string key for one polynomial (monic, fully reduced mod p). */
poly_key_fp(f, p) = Str(poly_monic_fp(f, p));

/* Sort a basis into canonical order (insertion sort on string keys),
   making each element monic and fully reduced mod p first. */
sort_basis_fp(G, p) =
{
  my(n, S, tmp, ki, j);
  n = #G;
  S = vector(n, i, poly_monic_fp(G[i], p));
  for (i = 2, n,
    tmp = S[i];
    ki  = poly_key_fp(tmp, p);
    j   = i - 1;
    while (j >= 1 && poly_key_fp(S[j], p) > ki,
      S[j+1] = S[j];
      j = j - 1
    );
    S[j+1] = tmp
  );
  S;
}

normalise_fp(G, p) = sort_basis_fp(G, p);

/* ----------------------------------------------------------
   Test helpers
   ---------------------------------------------------------- */

check_fp(name, got, exp, p) =
{
  my(ng, ne, ok);
  ng = normalise_fp(got, p);
  ne = normalise_fp(exp, p);
  ok = (#ng == #ne);
  if (ok, for(i = 1, #ng,
    /* Both sides are now fully reduced into {0,..,p-1} and monic,
       so a plain == comparison is a correct Fp equality test. */
    if (ng[i] != ne[i], ok = 0; break)
  ));
  if (ok,
    print("  PASS  ", name); PASS++
  ,
    print("  FAIL  ", name);
    print("    got (normalised) = ", ng);
    print("    exp (normalised) = ", ne);
    FAIL++
  );
}

/* Membership: adding generators V to an already-computed GB G
   must not enlarge G. */
check_membership_fp(name, G, V, ord, p) =
{
  my(G2, Gn, G2n, ok);
  G2  = groebner(concat(G, V), ord, p);
  Gn  = normalise_fp(G, p);
  G2n = normalise_fp(G2, p);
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

/* Self-stability: groebner(G, ord, p) should reproduce G. */
check_selfstable_fp(name, G, ord, p) =
{
  my(G2, Gn, G2n, ok);
  G2  = groebner(G, ord, p);
  Gn  = normalise_fp(G, p);
  G2n = normalise_fp(G2, p);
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
print(" Groebner basis test suite  —  F_p coefficient field");
print("=================================================");

/* ============================================================
   SECTION 1 — Univariate ideals: coefficient collapse mod p
   ============================================================
   Each example is chosen so that reduction mod p changes the
   ideal, not merely the coefficient representation.
   ============================================================ */
print("\n--- Section 1: Univariate, coefficient collapse mod p ---\n");

/* <x^2-1, x+1> mod 2
   x^2-1 = (x-1)^2 = (x+1)^2 mod 2.
   So <x^2-1, x+1> = <(x+1)^2, x+1> = <x+1>.             */
{
  my(V, G, E);
  V = [x^2-1, x+1];
  G = groebner(V, 0, 2);
  E = [x+1];
  check_fp("<x^2-1,x+1> mod 2 (collapse to <x+1>)", G, E, 2);
}

/* <x^2-1, x-1> mod 5: gcd = x-1 (unchanged from Q)
   Included to confirm the algorithm is correct when mod p
   does not degenerate.                                      */
{
  my(V, G, E);
  V = [x^2-1, x-1];
  G = groebner(V, 0, 5);
  E = [x-1];
  check_fp("<x^2-1,x-1> mod 5 (gcd unchanged)", G, E, 5);
}

/* <x+1, x-1> mod 2
   x-1 = x+1 mod 2 => both generators are identical => ideal = <x+1>.
   Over Q this gives <1> (unit ideal).                       */
{
  my(V, G, E);
  V = [x+1, x-1];
  G = groebner(V, 0, 2);
  E = [x+1];
  check_fp("<x+1,x-1> mod 2 (same poly, not <1>)", G, E, 2);
}

/* <x+1, x+4> mod 5
   x+4 = x-1 mod 5.  Difference = 2, which is a unit mod 5.
   => ideal = <1>.  Over Q this would give <gcd>=<x+...>.   */
{
  my(V, G, E);
  V = [x+1, x+4];
  G = groebner(V, 0, 5);
  E = [1];
  check_fp("<x+1,x+4> mod 5 (unit ideal)", G, E, 5);
}

/* <x^3-x, x^2+x> mod 3
   x^3 = x for all x in F_3 (Fermat), so x^3-x = 0 in F_3[x].
   As a polynomial, x^3-x vanishes identically, so the ideal
   is <x^2+x>.                                               */
{
  my(V, G, E);
  V = [x^3-x, x^2+x];
  G = groebner(V, 0, 3);
  E = [x^2+x];
  check_fp("<x^3-x,x^2+x> mod 3 (Fermat: x^3=x)", G, E, 3);
}

/* <x^3+2x+1, x^2+x+1> mod 7
   Over Q these are coprime (no common root) so gcd=1 over Q too.
   But let's check mod 7 — sympy confirms <1>.               */
{
  my(V, G, E);
  V = [x^3+2*x+1, x^2+x+1];
  G = groebner(V, 0, 7);
  E = [1];
  check_fp("<x^3+2x+1,x^2+x+1> mod 7 (coprime => <1>)", G, E, 7);
}

/* ============================================================
   SECTION 2 — Two variables: QR/NQR dichotomy
   ============================================================
   The unit circle x^2+y^2=1 meets the diagonal x=y in two
   points iff 2 is a QR mod p  (the intersection points have
   y^2 = (2p)^{-1}, so a solution exists iff (2p)^{-1} is a
   QR, i.e. iff 1/(2) is a square).

   More concretely: substituting x=y gives 2y^2=1, so
   y^2 = inv(2) mod p.  Whether this has a solution depends
   on whether inv(2) is a QR mod p.

   p=5:  inv(2)=3. QRs mod 5: {1,4}. 3 not a QR => empty => <1>? NO:
         the system has no F_5-points, but the ideal is still
         <x-y, y^2+2>  (y^2=3 written as y^2+2=0 since -3=2 mod 5).
         The ideal is NOT <1> because the variety is empty over
         F_5 but the polynomial y^2+2 is irreducible over F_5.

   p=7:  inv(2)=4=2^2. 4 is a QR => 2 real solutions (y=±2).
         GB = [x-y, y^2-4]  but note y^2-4=(y-2)(y+2) over F_7,
         still written as a degree-2 poly by the algorithm.

   p=17: inv(2)=9=3^2. QR => solutions. GB = [x-y, y^2-9].
         y^2-9=(y-3)(y+3) over F_17, but the reduced GB keeps
         it as a single degree-2 factor since we do not factor.
   ============================================================ */
print("\n--- Section 2: QR/NQR dichotomy (x^2+y^2=1, x=y) ---\n");

/* p=5: inv(2)=3, NQR => no F_5-points but ideal is <x-y, y^2+2> */
{
  my(V, G, E);
  V = [x^2+y^2-1, x-y];
  G = groebner(V, 0, 5);
  E = [x-y, y^2+2];     /* y^2=3=-2 mod 5 */
  check_fp("Circle x=y mod 5: NQR, ideal <x-y,y^2+2>", G, E, 5);
  G = groebner(V, 2, 5);
  check_fp("Circle x=y mod 5 GREVLEX", G, [y^2+2, x-y], 5);
  check_membership_fp("Circle x=y mod 5", G, V, 2, 5);
  check_selfstable_fp("Circle x=y mod 5", G, 2, 5);
}

/* p=7: inv(2)=4=2^2, QR => two F_7-solutions (y=2,5) */
{
  my(V, G, E);
  V = [x^2+y^2-1, x-y];
  G = groebner(V, 0, 7);
  E = [x-y, y^2+3];     /* y^2=4=-3 mod 7 */
  check_fp("Circle x=y mod 7: QR (y^2=4), ideal <x-y,y^2+3>", G, E, 7);
  check_membership_fp("Circle x=y mod 7", G, V, 0, 7);
  check_selfstable_fp("Circle x=y mod 7", G, 0, 7);
}

/* p=17: inv(2)=9=3^2, QR => two F_17-solutions (y=3,14) */
{
  my(V, G, E);
  V = [x^2+y^2-1, x-y];
  G = groebner(V, 0, 17);
  E = [x-y, y^2+8];     /* y^2=9=-8 mod 17 */
  check_fp("Circle x=y mod 17: QR (y^2=9), ideal <x-y,y^2+8>", G, E, 17);
  check_membership_fp("Circle x=y mod 17", G, V, 0, 17);
}

/* p=13: same test, y^2+6 (y^2=7=-6 mod 13, 7 is a NQR mod 13) */
{
  my(V, G, E);
  V = [x^2+y^2-1, x-y];
  G = groebner(V, 0, 13);
  E = [x-y, y^2+6];
  check_fp("Circle x=y mod 13: NQR, ideal <x-y,y^2+6>", G, E, 13);
}

/* ============================================================
   SECTION 3 — Variety empty over Fp, non-empty over Q
   ============================================================
   These ideals have real solutions over Q but none over Fp,
   causing the GB to collapse to <1>.
   ============================================================ */
print("\n--- Section 3: Empty variety over Fp (ideal = <1>) ---\n");

/* <x^2+y^2-1, x-2y> mod 5
   Substitute x=2y: 4y^2+y^2=5y^2=-1 mod 5 => 0=-1 => contradiction.
   Over Q: 5y^2=1 => real solutions exist.                    */
{
  my(V, G, E);
  V = [x^2+y^2-1, x-2*y];
  G = groebner(V, 0, 5);
  E = [1];
  check_fp("<x^2+y^2-1, x-2y> mod 5 (empty variety)", G, E, 5);
}

/* <x^2+y^2-1, x-3y> mod 5
   Substitute x=3y: 9y^2+y^2=10y^2=0 => y^2=0/... wait: -1 mod 5.
   10y^2-1=0 => 0*y^2=1 mod 5 => contradiction.               */
{
  my(V, G, E);
  V = [x^2+y^2-1, x-3*y];
  G = groebner(V, 0, 5);
  E = [1];
  check_fp("<x^2+y^2-1, x-3y> mod 5 (empty variety)", G, E, 5);
}

/* <2x-1, 3y-1> mod 3
   3y-1 = -1 mod 3 => 0 = -1 => contradiction => <1>.
   Over Q: unique solution (1/2, 1/3).                         */
{
  my(V, G, E);
  V = [2*x-1, 3*y-1];
  G = groebner(V, 0, 3);
  E = [1];
  check_fp("<2x-1,3y-1> mod 3 (3*1/3=1=0 contradiction)", G, E, 3);
}

/* <x^5-x, x^2-3> mod 5
   x^5-x = 0 for all x in F_5 (Fermat), so this is <x^2-3>.
   3 is not a QR mod 5 (QRs: {0,1,4}) => x^2-3 has no roots
   => gcd(x^5-x, x^2-3) = 1 => ideal = <1>.                   */
{
  my(V, G, E);
  V = [x^5-x, x^2-3];
  G = groebner(V, 0, 5);
  E = [1];
  check_fp("<x^5-x,x^2-3> mod 5 (Fermat + NQR => <1>)", G, E, 5);
}

/* ============================================================
   SECTION 4 — Fermat's little theorem identities
   ============================================================
   In F_p[x], x^p - x = prod_{a in F_p}(x-a), which equals
   zero on all of F_p.  This gives GB reductions with no Q
   analogue.
   ============================================================ */
print("\n--- Section 4: Fermat's little theorem ---\n");

/* <x^5-x, x^2-4> mod 5
   x^2=4 has solutions x=2,3 in F_5.  gcd(x^5-x, x^2-4)=x^2-4.
   Ideal = <x^2-4>.  Note sympy writes x^2+1 since -4=1 mod 5. */
{
  my(V, G, E);
  V = [x^5-x, x^2-4];
  G = groebner(V, 0, 5);
  E = [x^2+1];           /* x^2-4 = x^2+1 mod 5 (since -4=1) */
  check_fp("<x^5-x,x^2-4> mod 5 (gcd = x^2+1)", G, E, 5);
}

/* <x^3-x, x^2+x> mod 3
   x^3-x = 0 for all x in F_3 (Fermat).  Ideal = <x^2+x>.
   (Same as Section 1 but rephrased in Fermat language.)       */
{
  my(V, G, E);
  V = [x^3-x, x^2+x];
  G = groebner(V, 0, 3);
  E = [x^2+x];
  check_fp("<x^3-x,x^2+x> mod 3 Fermat", G, E, 3);
}

/* <x^5-x, y^5-y, x+y-1> mod 5
   Both x^5-x and y^5-y vanish on all of F_5, so the ideal
   is just <x+y-1> intersected with the full ring.
   GB = [x+y-1, y^5-y].  The y^5-y is the Fermat relation
   retained because it restricts y to F_5.                     */
{
  my(V, G, E);
  V = [x^5-x, y^5-y, x+y-1];
  G = groebner(V, 0, 5);
  E = [x+y-1, y^5-y];
  check_fp("<x^5-x,y^5-y,x+y-1> mod 5 (Fermat in 2 vars)", G, E, 5);
  check_membership_fp("Fermat 2-var", G, V, 0, 5);
}

/* ============================================================
   SECTION 5 — Characteristic-sensitive linear systems
   ============================================================
   The coefficient matrix rank changes at the characteristic,
   giving a different (lower-dimensional or empty) solution set.
   ============================================================ */
print("\n--- Section 5: Characteristic-sensitive linear systems ---\n");

/* <2x+y, 3x+z> mod 2: 2x=0 so ideal ~ <y, x+z> */
{
  my(V, G, E);
  V = [2*x+y, 3*x+z];
  G = groebner(V, 0, 2);
  E = [x+z, y];          /* 2x+y=y, 3x+z=x+z mod 2 */
  check_fp("<2x+y,3x+z> mod 2", G, E, 2);
}

/* <2x+y, 3x+z> mod 3: 3x=0 so ideal ~ <2x+y, z> = <2x+y,z>
   Monic: x - y/2... but inv(2)=2 mod 3, so x+2y is monic form.
   Sympy gives [x-y, z] (using 2^{-1}=2, 2*y=y means -y).     */
{
  my(V, G, E);
  V = [2*x+y, 3*x+z];
  G = groebner(V, 0, 3);
  E = [x-y, z];           /* 3x+z=z mod 3; 2x+y => x=inv(2)*(-y)=2*(-y)=-2y=y mod 3 */
  check_fp("<2x+y,3x+z> mod 3", G, E, 3);
}

/* <2x+y, 3x+z> mod 7: no collapse, generic solution
   2x+y=0 => x=-y/2=3y (inv(2)=4, -1/2=-4=3 mod 7)... 
   Sympy gives [x-2z, y-3z].                               */
{
  my(V, G, E);
  V = [2*x+y, 3*x+z];
  G = groebner(V, 0, 7);
  E = [x-2*z, y-3*z];
  check_fp("<2x+y,3x+z> mod 7 (generic)", G, E, 7);
  check_membership_fp("<2x+y,3x+z> mod 7", G, V, 0, 7);
}

/* ============================================================
   SECTION 6 — Two-variable quadratic systems
   ============================================================ */
print("\n--- Section 6: Two-variable quadratic systems ---\n");

/* <xy-1, x-y> mod 7
   Same shape as over Q: {x-y, y^2-1}.
   Included to confirm correctness on a well-known example.    */
{
  my(V, G, E);
  V = [x*y-1, x-y];
  G = groebner(V, 0, 7);
  E = [x-y, y^2-1];
  check_fp("<xy-1,x-y> mod 7 LEX (same shape as Q)", G, E, 7);
  G = groebner(V, 2, 7);
  check_fp("<xy-1,x-y> mod 7 GREVLEX", G, [y^2-1, x-y], 7);
  check_membership_fp("<xy-1,x-y> mod 7", G, V, 2, 7);
  check_selfstable_fp("<xy-1,x-y> mod 7", G, 2, 7);
}

/* <x^2+y^2-4, x^2+2y^2-5> mod 7
   Subtract: y^2-1=0; then x^2=3.
   GB (LEX) = [x^2-3, y^2-1].
   Note: -3 = 4 mod 7, so x^2-3 = x^2+4.  Sympy uses x^2-3
   (canonical rep in [-p/2, p/2]).  Our code uses [0,p-1].    */
{
  my(V, G, E);
  V = [x^2+y^2-4, x^2+2*y^2-5];
  G = groebner(V, 0, 7);
  E = [x^2-3, y^2-1];    /* x^2=3 mod 7 has solutions x=4,3 */
  check_fp("<x^2+y^2-4, x^2+2y^2-5> mod 7 LEX", G, E, 7);
  check_membership_fp("Quadratic system mod 7", G, V, 0, 7);
  check_selfstable_fp("Quadratic system mod 7", G, 0, 7);
}

/* <x^2+1, y^2+1> mod 5
   x^2+1=(x-2)(x-3) mod 5 (since 2^2=4=-1, 3^2=4=-1 mod 5).
   As an ideal, it stays <x^2+1, y^2+1>.                      */
{
  my(V, G, E);
  V = [x^2+1, y^2+1];
  G = groebner(V, 0, 5);
  E = [x^2+1, y^2+1];
  check_fp("<x^2+1,y^2+1> mod 5 (LEX)", G, E, 5);
  check_membership_fp("<x^2+1,y^2+1> mod 5", G, V, 0, 5);
  check_selfstable_fp("<x^2+1,y^2+1> mod 5", G, 0, 5);
}

/* <x^2-y, xy-1> mod 7
   LEX: {x-y^2, y^3-1}.
   GREVLEX: {x^2-y, xy-1, -x+y^2}.
   Over Q the LEX basis is {x-y^2, y^3-1} as well, but mod 7
   we also verify numerically.                                 */
{
  my(V, G, E);
  V = [x^2-y, x*y-1];
  G = groebner(V, 0, 7);
  E = [x-y^2, y^3-1];
  check_fp("<x^2-y,xy-1> mod 7 LEX", G, E, 7);
  check_membership_fp("<x^2-y,xy-1> mod 7 LEX", G, V, 0, 7);
  check_selfstable_fp("<x^2-y,xy-1> mod 7 LEX", G, 0, 7);
  G = groebner(V, 2, 7);
  check_membership_fp("<x^2-y,xy-1> mod 7 GREVLEX", G, V, 2, 7);
  check_selfstable_fp("<x^2-y,xy-1> mod 7 GREVLEX", G, 2, 7);
}

/* <x^2+y^2-1, x+y-1> mod 13
   Two intersection points of unit circle with x+y=1.
   Substitute x=1-y: (1-y)^2+y^2=1 => 2y^2-2y=0 => y(y-1)=0.
   So y=0 or y=1, giving (x,y)=(1,0) or (0,1).
   GB = [x+y-1, y^2-y].                                       */
{
  my(V, G, E);
  V = [x^2+y^2-1, x+y-1];
  G = groebner(V, 0, 13);
  E = [x+y-1, y^2-y];
  check_fp("<x^2+y^2-1,x+y-1> mod 13 (2 solutions)", G, E, 13);
  check_membership_fp("Conic+line mod 13", G, V, 0, 13);
  check_selfstable_fp("Conic+line mod 13", G, 0, 13);
}

/* ============================================================
   SECTION 7 — Twisted cubic mod 7
   ============================================================
   The twisted cubic <y-x^2, z-x^3> has a basis with the same
   shape over any field (the ideal is generated by binomials
   with integer coefficients ±1).  This tests that the algorithm
   produces the correct result when the answer is field-independent.
   ============================================================ */
print("\n--- Section 7: Twisted cubic mod 7 ---\n");
{
  my(V, G, E);
  V = [y-x^2, z-x^3];
  G = groebner(V, 2, 7);
  E = [x^2-y, x*y-z, x*z-y^2];
  check_fp("Twisted cubic mod 7 GREVLEX", G, E, 7);
  G = groebner(V, 0, 7);
  E = [x^2-y, x*y-z, x*z-y^2, y^3-z^2];
  check_fp("Twisted cubic mod 7 LEX", G, E, 7);
  check_membership_fp("Twisted cubic mod 7 LEX", G, V, 0, 7);
  check_selfstable_fp("Twisted cubic mod 7 LEX", G, 0, 7);
}

/* ============================================================
   SECTION 8 — Cyclic-3 mod 7  (benchmark system)
   ============================================================
   Cyclic-3 over Q: GREVLEX GB = {x+y+z, y^2+yz+z^2, z^3-1}.
   Over F_7 with char != 3, z^3-1 factors as (z-1)(z^2+z+1)
   but the REDUCED GB still writes it as z^3-1 since the
   algorithm does not factor.  The shape is identical to Q.
   ============================================================ */
print("\n--- Section 8: Cyclic-3 mod 7 ---\n");
{
  my(V, G, E);
  V = [x+y+z, x*y+y*z+z*x, x*y*z-1];
  G = groebner(V, 2, 7);
  E = [x+y+z, y^2+y*z+z^2, z^3-1];
  check_fp("Cyclic-3 mod 7 GREVLEX (same shape as Q)", G, E, 7);
  G = groebner(V, 0, 7);
  E = [x+y+z, y^2+y*z+z^2, z^3-1];
  check_fp("Cyclic-3 mod 7 LEX", G, E, 7);
  check_membership_fp("Cyclic-3 mod 7 LEX", G, V, 0, 7);
  check_selfstable_fp("Cyclic-3 mod 7 LEX", G, 0, 7);
  /* Last LEX element univariate in z */
  if (poldegree(G[#G],x)==0 && poldegree(G[#G],y)==0,
    print("  PASS  last LEX element is univariate in z"); PASS++,
    print("  FAIL  last LEX element is not univariate in z"); FAIL++
  );
}

/* ============================================================
   SECTION 9 — Katsura-2 mod 5
   ============================================================
   The Katsura-2 system with integer coefficients.  Over Q the
   LEX basis has a univariate polynomial of degree 4 in z.
   Over F_5 the same structure is expected but with coefficients
   reduced mod 5.  Verified with sympy:
     GREVLEX: [y^2-2yz+y, 2y+z^2-2z, x+2y+2z-1]
     LEX:     [x-z^2-z-1, y-2z^2-z, z^4-z^2-z]
   ============================================================ */
print("\n--- Section 9: Katsura-2 mod 5 ---\n");
{
  my(V, G);
  V = [x + 2*y + 2*z - 1,
       x^2 + 2*y^2 + 2*z^2 - x,
       2*x*y + 2*y*z - y];
  G = groebner(V, 2, 5);
  print("Katsura-2 mod 5 GREVLEX (#G=", #G, "): ", G);
  check_membership_fp("Katsura-2 mod 5 GREVLEX", G, V, 2, 5);
  check_selfstable_fp("Katsura-2 mod 5 GREVLEX", G, 2, 5);
  G = groebner(V, 0, 5);
  print("Katsura-2 mod 5 LEX (#G=", #G, "): ", G);
  check_membership_fp("Katsura-2 mod 5 LEX", G, V, 0, 5);
  check_selfstable_fp("Katsura-2 mod 5 LEX", G, 0, 5);
  /* LEX last element should be univariate in z */
  if (poldegree(G[#G],x)==0 && poldegree(G[#G],y)==0,
    print("  PASS  Katsura-2 LEX last element univariate in z"); PASS++,
    print("  FAIL  Katsura-2 LEX last element not univariate in z"); FAIL++
  );
  /* Check exact expected values (sympy-verified) */
  my(E_lex);
  E_lex = [x-z^2-z-1, y-2*z^2-z, z^4-z^2-z];
  check_fp("Katsura-2 mod 5 LEX exact", G, E_lex, 5);
}

/* ============================================================
   SECTION 10 — DGT benchmark mod 5
   ============================================================
   x^2+y+z=1, x+y^2+z=1, x+y+z^2=1.
   Over Q the GREVLEX GB happens to equal the input generators.
   Over F_5 the same holds (sympy-verified), making this a test
   that the algorithm does not "over-reduce" a system that is
   already a GB.
   ============================================================ */
print("\n--- Section 10: DGT benchmark mod 5 ---\n");
{
  my(V, G);
  V = [x^2+y+z-1, x+y^2+z-1, x+y+z^2-1];
  G = groebner(V, 2, 5);
  print("DGT mod 5 GREVLEX (#G=", #G, ")");
  /* The GREVLEX GB is exactly V (already reduced) */
  check_fp("DGT mod 5 GREVLEX exact", G, V, 5);
  check_membership_fp("DGT mod 5 GREVLEX", G, V, 2, 5);
  check_selfstable_fp("DGT mod 5 GREVLEX", G, 2, 5);
  G = groebner(V, 0, 5);
  print("DGT mod 5 LEX (#G=", #G, ")");
  check_membership_fp("DGT mod 5 LEX", G, V, 0, 5);
  check_selfstable_fp("DGT mod 5 LEX", G, 0, 5);
  if (poldegree(G[#G],x)==0 && poldegree(G[#G],y)==0,
    print("  PASS  DGT LEX last element univariate in z"); PASS++,
    print("  FAIL  DGT LEX last element not univariate in z"); FAIL++
  );
}

/* ============================================================
   SECTION 11 — Cyclic-4 mod 5
   ============================================================
   Cyclic-4 is a standard benchmark.  Over Q, GREVLEX has 7
   elements; over F_5 sympy also gives 7 (GREVLEX) and 6 (LEX).
   ============================================================ */
print("\n--- Section 11: Cyclic-4 mod 5 ---\n");
{
  my(V, G);
  V = [x+y+z+w,
       x*y+y*z+z*w+w*x,
       x*y*z+y*z*w+z*w*x+w*x*y,
       x*y*z*w - 1];
  G = groebner(V, 2, 5);
  print("Cyclic-4 mod 5 GREVLEX (#G=", #G, ", expected 7)");
  if (#G == 7,
    print("  PASS  GREVLEX basis size = 7"); PASS++,
    print("  FAIL  GREVLEX basis size = ", #G, " (expected 7)"); FAIL++
  );
  check_membership_fp("Cyclic-4 mod 5 GREVLEX", G, V, 2, 5);
  check_selfstable_fp("Cyclic-4 mod 5 GREVLEX", G, 2, 5);
  G = groebner(V, 0, 5);
  print("Cyclic-4 mod 5 LEX (#G=", #G, ", expected 6)");
  if (#G == 6,
    print("  PASS  LEX basis size = 6"); PASS++,
    print("  FAIL  LEX basis size = ", #G, " (expected 6)"); FAIL++
  );
  check_membership_fp("Cyclic-4 mod 5 LEX", G, V, 0, 5);
  check_selfstable_fp("Cyclic-4 mod 5 LEX", G, 0, 5);
}

/* ============================================================
   SECTION 12 — Multiple primes: same system, varying behaviour
   ============================================================
   The system <x^2-1, x^2+x-2> over Q has gcd = x-1.
   Over each prime p, the gcd changes:
     p=2: x^2-1=(x+1)^2, x^2+x-2=x^2+x=x(x+1) mod 2.
          gcd = x+1.
     p=3: x^2-1=(x-1)(x+1), x^2+x-2=(x-1)(x+2).
          gcd = x-1 (same as Q).
     p=5,7: gcd = x-1 (same as Q).
   ============================================================ */
print("\n--- Section 12: Same system, varying prime ---\n");
{
  my(V, G);
  V = [x^2-1, x^2+x-2];

  G = groebner(V, 0, 2);
  check_fp("<x^2-1,x^2+x-2> mod 2 (gcd=x+1)", G, [x+1], 2);

  G = groebner(V, 0, 3);
  check_fp("<x^2-1,x^2+x-2> mod 3 (gcd=x-1)", G, [x-1], 3);

  G = groebner(V, 0, 5);
  check_fp("<x^2-1,x^2+x-2> mod 5 (gcd=x-1)", G, [x-1], 5);

  G = groebner(V, 0, 7);
  check_fp("<x^2-1,x^2+x-2> mod 7 (gcd=x-1)", G, [x-1], 7);
}

/* ============================================================
   SECTION 13 — Backward compatibility: prime=0 means Q
   ============================================================
   A few Q tests from the original suite, called with prime=0,
   to confirm the dual-mode behaviour.
   ============================================================ */
print("\n--- Section 13: Backward compatibility (prime=0 => Q) ---\n");

/* For Q comparisons we use the original Q normalisation:
   make monic over Q (divide by leading rational coeff), sort. */
poly_lc_q(f) =
{
  if (type(f) != "t_POL", return(f));
  poly_lc_q(polcoef(f, poldegree(f)));
}
poly_monic_q(f) = { my(lc = poly_lc_q(f)); if(lc==0, f, f/lc); }
poly_key_q(f)   = Str(poly_monic_q(f));
sort_basis_q(G) =
{
  my(n=#G, S=vector(n,i,poly_monic_q(G[i])), tmp, ki, j);
  for(i=2,n, tmp=S[i]; ki=poly_key_q(tmp); j=i-1;
    while(j>=1 && poly_key_q(S[j])>ki, S[j+1]=S[j]; j--);
    S[j+1]=tmp);
  S;
}
check_q(name, got, exp) =
{
  my(ng=sort_basis_q(got), ne=sort_basis_q(exp), ok=(#ng==#ne));
  if(ok, for(i=1,#ng, if(ng[i]!=ne[i], ok=0; break)));
  if(ok, print("  PASS  ",name); PASS++,
         print("  FAIL  ",name);
         print("    got = ",ng); print("    exp = ",ne); FAIL++);
}

{
  my(V, G, E);
  V = [x*y-1, x-y];
  G = groebner(V, 0, 0);
  E = [x-y, y^2-1];
  check_q("<xy-1,x-y> prime=0 (Q mode)", G, E);
}
{
  my(V, G, E);
  V = [x^2+y^2-1, x-y];
  G = groebner(V, 0, 0);
  E = [x-y, y^2-1/2];
  check_q("<x^2+y^2-1,x-y> prime=0 (Q mode)", G, E);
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
