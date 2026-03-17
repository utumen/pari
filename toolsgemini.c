#include <pari/pari.h>

/* Helper to get the LM data - simplified for C */
long ideal_dim_C(GEN G, long ord, GEN p)
{
  pari_sp av = avma;
  GEN lmd = gb_lm_data(G); // We assume this helper exists in your C file
  GEN lms = gel(lmd, 1);
  GEN vars = gel(lmd, 2);
  
  long nvars = lg(vars) - 1;
  long nlms  = lg(lms) - 1;
  long best = 0;

  /* Source 47: Check if GB = {1} */
  if (nlms == 1) {
    GEN first_lm = gel(lms, 1);
    int all_zero = 1;
    for (long j = 1; j <= nvars; j++) {
      if (signe(gel(first_lm, j))) { all_zero = 0; break; }
    }
    if (all_zero) return -1;
  }

  /* Source 48: Iterate over all subsets using a bitmask */
  unsigned long max_mask = 1UL << nvars;
  for (unsigned long mask = 0; mask < max_mask; mask++) {
    long sz = hamdist(mask, 0); // Efficient popcount (bit count)
    
    if (sz <= best) continue;

    int indep = 1;
    for (long i = 1; i <= nlms; i++) {
      GEN e = gel(lms, i);
      int lm_in_subset = 1;
      
      for (long j = 1; j <= nvars; j++) {
        /* Source 49: If variable has exponent > 0 and is NOT in subset */
        if (signe(gel(e, j)) && !(mask & (1UL << (j-1)))) {
          lm_in_subset = 0;
          break;
        }
      }
      
      if (lm_in_subset) {
        indep = 0;
        break;
      }
    }
    
    if (indep) best = sz;
  }

  return gc_long(av, best);
}

#include <pari/pari.h>

/* Helper: check if any LM in lms divides the current exponent vector ev */
static int is_not_standard(GEN lms, long *ev, long nvars)
{
  long nlms = lg(lms) - 1;
  for (long i = 1; i <= nlms; i++)
  {
    GEN lm = gel(lms, i);
    int divides = 1;
    for (long j = 1; j <= nvars; j++)
    {
      if (ite_small(gel(lm, j)) > ev[j-1]) { // Use ite_small for speed
        divides = 0;
        break;
      }
    }
    if (divides) return 1; // It is NOT a standard monomial
  }
  return 0;
}

GEN ideal_degree_C(GEN G, long ord, GEN p)
{
  pari_sp av = avma;
  
  /* 1. Preliminary check: must be 0-dimensional  */
  if (!ideal_is_zero_dim(G, ord, p)) return msi(-1); [cite: 55]

  /* 2. Get LM data [cite: 56] */
  GEN lmd = gb_lm_data(G); [cite: 56]
  GEN lms = gel(lmd, 1);
  GEN vars = gel(lmd, 2);
  long nvars = lg(vars) - 1; [cite: 56]

  /* 3. Calculate deg_bound [cite: 57, 62, 64] */
  // (Logic for deg_bound from Source 62-64 goes here...)
  long deg_bound = calculate_safe_bound(lms, nvars); 

  /* 4. BFS using a C queue and a PARI Map for 'visited' */
  // Note: We use a PARI Map but store the GEN vector directly 
  // instead of converting to String to save time[cite: 66, 68].
  
  GEN queue = mklist(); 
  GEN visited = mkhash(0); 
  GEN zero_ev = zerovec(nvars);
  
  listput(queue, zero_ev);
  hash_insert(visited, zero_ev, gone); // Mark as visited [cite: 66]

  long count = 0;
  while (listlen(queue) > 0)
  {
    GEN ev_gen = listpop(queue, 1); // Pop from front for BFS
    
    // Convert GEN to C array for fast divisibility check
    long *ev_c = (long*)pari_malloc(nvars * sizeof(long));
    long total_deg = 0;
    for(long k=0; k<nvars; k++) {
      ev_c[k] = ite_small(gel(ev_gen, k+1));
      total_deg += ev_c[k];
    }

    if (is_not_standard(lms, ev_c, nvars)) {
      pari_free(ev_c);
      continue; [cite: 67]
    }

    count++; [cite: 67]

    /* Extend: add 1 to each coordinate  */
    for (long j = 1; j <= nvars; j++)
    {
      if (total_deg + 1 > deg_bound) continue; [cite: 68]

      GEN nev = gcopy(ev_gen);
      gel(nev, j) = addui(1, gel(nev, j));

      if (!hash_search(visited, nev)) {
        hash_insert(visited, nev, gone); [cite: 68]
        listput(queue, nev); [cite: 68]
      }
    }
    pari_free(ev_c);
  }

  return gc_long(av, count); [cite: 69]
}

#include <pari/pari.h>

/* Implementation of the logic in Source: 11-14 */
GEN ideal_intersect_C(GEN I, GEN J, long ord, GEN p)
{
  pari_sp av = avma;
  
  // 1. Get all variables currently in I and J
  GEN vars = vconcat(variables(I), variables(J));
  vars = collection(vars); // Unique sorted variables
  long nvars = lg(vars) - 1;

  // 2. Create the auxiliary variable 't' (Source: 7)
  // We fetch a variable index for "gbt__"
  entree *e = fetch_user_var("gbt__");
  long var_t = e->v;

  // 3. Create a new priority order (Source: 12)
  // We want: var_t > vars[1] > vars[2] ...
  GEN new_order = cgetg(nvars + 2, t_VECSMALL);
  new_order[1] = var_t;
  for (long i = 1; i <= nvars; i++) {
    new_order[i+1] = varn(gel(vars, i));
  }

  // 4. Temporarily apply this ordering to the PARI session
  // This replaces the "Renaming" trick (Source: 11)
  GEN old_order = vconcat(mkvecsmall(var_t), vars_to_vsmall(vars)); 
  // Note: Simplified logic; usually involves reorder() or simply 
  // creating the polynomials with the correct variable indices.

  /* Rest of logic:
     - Construct (1-t)*I + t*J (Source: 8)
     - Call groebner()
     - Extract elements with degree 0 in var_t (Source: 8)
  */
  
  return gc_all(av, 1, &result);
}

#ifndef GTOOLS_H
#define GTOOLS_H

#include <pari/pari.h>

/* --- Internal Helpers (Source: 16-34) --- */
long    gb_check_prime(GEN p);                   /* [cite: 16] */
GEN     gb_lm_data(GEN G);                       /*  */
GEN     gb_poly_lm(GEN f, GEN vars);             /* [cite: 29] */
int     gb_grevlex_gt(GEN a, GEN b, long nvars); /* [cite: 30] */
int     gb_monom_divides(GEN a, GEN b, long nvars); /* [cite: 33] */

/* --- Ideal Operations (Source: 35-69) --- */
GEN     ideal_reduce(GEN f, GEN I, long ord, GEN p);    /* [cite: 36] */
int     ideal_member(GEN f, GEN I, long ord, GEN p);    /* [cite: 38] */
long    ideal_dim(GEN G, long ord, GEN p);              /* [cite: 46] */
GEN     ideal_degree(GEN G, long ord, GEN p);           /* [cite: 55] */

#endif

#include "gtools.h"

/* Source: 16 - Normalize prime characteristic */
long gb_check_prime(GEN p) {
  if (typ(p) != t_INT || itos(p) <= 0) return 0; /* [cite: 16] */
  return itos(p);
}

/* Source: 33 - Monomial division check 
   Optimized: We use long* comparison if possible, or ite_small */
int gb_monom_divides(GEN a, GEN b, long nvars) {
  for (long i = 1; i <= nvars; i++) {
    if (ite_small(gel(a, i)) > ite_small(gel(b, i))) return 0; /* [cite: 33] */
  }
  return 1; /* [cite: 34] */
}

/* Source: 30 - GREVLEX comparison 
   This is a "hot" function; keep it as lean as possible */
int gb_grevlex_gt(GEN a, GEN b, long nvars) {
  long da = 0, db = 0;
  for (long i = 1; i <= nvars; i++) {
    da += itos(gel(a, i));
    db += itos(gel(b, i));
  }
  if (da != db) return (da > db); /* [cite: 31] */

  /* Same total degree: reverse lexicographic check (Source: 31) */
  for (long i = nvars; i >= 1; i--) {
    long ai = itos(gel(a, i));
    long bi = itos(gel(b, i));
    if (ai != bi) return (bi > ai); /* [cite: 31] */
  }
  return 0; /* [cite: 32] */
}

#include <pari/pari.h>

GEN ideal_saturate_C(GEN I, GEN f, long ord, GEN p) {
    pari_sp av = avma;
    long pp = gb_check_prime_itos(p);
    
    // 1. Fetch 't' - no need to rename others
    // We fetch a variable with the highest possible priority (smallest varn)
    long var_t = fetch_user_var("gbt__")->v;

    // 2. Build the augmented ideal: I + <1 - t*f>
    // In C, we build the t_POL (1 - t*f) directly
    GEN tf = gmul(pol_x(var_t), f);
    GEN poly_ext = gsub(gen_1, tf);
    GEN I_ext = vconcat(I, mkvec(poly_ext));

    // 3. Compute LEX Groebner Basis
    // LEX = 0. t is already the highest priority by construction
    GEN G = groebner(I_ext, 0, pp);

    // 4. Filter elements where degree in t is 0 (Source: 273)
    GEN sat = cgetg(lg(G), t_VEC);
    long k = 1;
    for (long i = 1; i < lg(G); i++) {
        if (poldegree(gel(G, i), var_t) == 0) {
            gel(sat, k++) = gcopy(gel(G, i));
        }
    }
    setlg(sat, k);

    // 5. Re-compute GB in the target ordering if needed (Source: 274)
    if (ord != 0 && lg(sat) > 1) {
        sat = groebner(sat, ord, pp);
    }

    return gc_all(av, 1, &sat);
}
/* Manual C version of ideal_quotient (Source: 125) */
GEN ideal_quotient_C(GEN I, GEN J, long ord, GEN p) {
    pari_sp av = avma;
    long pp = gb_check_prime_itos(p);
    
    if (lg(J) == 1) pari_err_OP("ideal_quotient", J);

    // Initial Q = I : <J[1]>
    GEN Q = ideal_quotient_one_C(I, gel(J, 1), pp);

    for (long i = 2; i < lg(J); i++) {
        GEN Qi = ideal_quotient_one_C(I, gel(J, i), pp);
        // Intersect in LEX (ord=0) for speed, then convert at the very end
        Q = ideal_intersect_C(Q, Qi, 0, p); 
        
        // Essential: Clean up the stack after each intersection
        if (low_stackp()) Q = gerepilecopy(av, Q);
    }

    if (ord != 0 && lg(Q) > 1) Q = groebner(Q, ord, pp);
    return gc_all(av, 1, &Q);
}
#include <pari/pari.h>

/* Helper to get leading exponent vector of a single polynomial */
GEN gb_poly_lm_C(GEN f, GEN vars) {
  if (typ(f) != t_POL) return zerovec(lg(vars) - 1);
  
  /* In C, we can access the 'leading term' of a t_POL instantly.
     Since your script assumes a fixed variable ordering, we simply 
     extract the degree and recurse on the leading coefficient. */
  long nvars = lg(vars) - 1;
  GEN ev = cgetg(nvars + 1, t_VEC);
  GEN current = f;

  for (long i = 1; i <= nvars; i++) {
    long v = varn(gel(vars, i));
    if (typ(current) == t_POL && varn(current) == v) {
      long d = degpol(current);
      gel(ev, i) = utoi(d);
      current = leading_coeff(current); // Equivalent to polcoef(f, d)
    } else {
      gel(ev, i) = gen_0;
    }
  }
  return ev;
}

/* Source 21: Returns [lms, vars] */
GEN gb_lm_data_C(GEN G) {
  pari_sp av = avma;
  GEN vars = variables(G); [cite: 21]
  long nvars = lg(vars) - 1;
  long nG = lg(G) - 1;
  
  GEN lms = cgetg(nG + 1, t_VEC);
  for (long i = 1; i <= nG; i++) {
    gel(lms, i) = gb_poly_lm_C(gel(G, i), vars); [cite: 22]
  }
  
  /* We return a vector containing the list of LMs and the variable list */
  return gcopy(mkvec2(lms, vars)); [cite: 23]
}
/* Direct C implementation of the elimination logic used in:
   ideal_saturate, ideal_intersect, ideal_radical_member */
GEN gb_eliminate_var(GEN polys, const char* aux_var_name) {
  pari_sp av = avma;
  
  /* 1. Create/Fetch the auxiliary variable (e.g., "gbt__") */
  entree *e = fetch_user_var((char*)aux_var_name);
  long var_t = e->v; [cite: 74, 84]

  /* 2. Instead of renaming, we ensure var_t is the 'highest' 
     priority by using it as the main variable in LEX (ord=0). */
  GEN G = groebner(polys, 0, 0); [cite: 86, 106]

  /* 3. Filter elements where degree in var_t is 0 */
  GEN res = cgetg(lg(G), t_VEC);
  long k = 1;
  for (long i = 1; i < lg(G); i++) {
    if (poldegree(gel(G, i), var_t) == 0) { [cite: 88, 108]
      gel(res, k++) = gcopy(gel(G, i));
    }
  }
  setlg(res, k);
  return gc_all(av, 1, &res);
}
#include <pari/pari.h>

/* Recursive Bayer-Stillman for Hilbert Numerator (Source: 157, 161) */
GEN hilb_num_C(GEN lms, long r, long nvars, GEN T, GEN memo)
{
  pari_sp av = avma;
  GEN result, key;

  /* 1. Base Case: Empty ideal (Source: 160) */
  if (r == 0) return gen_1;

  /* 2. Memoization Check (Source: 159) */
  /* We use the vector of LMs directly as the key instead of Str() */
  key = (r == lg(lms)-1) ? lms : vecextract(lms, mkvecsmallrange(1, r));
  GEN cached = hash_search(memo, key);
  if (cached) return cached;

  /* 3. Check for Unit Ideal (Source: 160) */
  GEN mr = gel(lms, r);
  if (hilb_ev_tdeg_C(mr, nvars) == 0) {
    result = gen_0;
  } 
  else {
    /* Recursive Step: P = P1 - T^deg(mr) * P2 (Source: 161) */
    GEN P1 = hilb_num_C(lms, r - 1, nvars, T, memo);
    
    /* Compute and minimize colon ideal (Source: 151, 156) */
    GEN colon = hilb_monom_colon_C(lms, r - 1, mr, nvars);
    colon = hilb_monom_minimize_C(colon, nvars);
    
    GEN P2 = hilb_num_C(colon, lg(colon) - 1, nvars, T, memo);
    
    long deg_mr = hilb_ev_tdeg_C(mr, nvars);
    /* result = P1 - T^deg_mr * P2 */
    result = gsub(P1, gmul(gpowgs(T, deg_mr), P2));
  }

  /* 4. Store in Memo and Clean Stack (Source: 162) */
  hash_insert(memo, gcopy(key), gcopy(result));
  return gc_all(av, 1, &result);
}
/* Coordinate-wise GCD/Min (Source: 145) */
GEN hilb_ev_gcd_C(GEN a, GEN b, long nvars) {
  GEN res = cgetg(nvars + 1, t_VEC);
  for (long i = 1; i <= nvars; i++)
    gel(res, i) = gmin(gel(a, i), gel(b, i));
  return res;
}

/* Coordinate-wise Subtraction (Source: 147) */
GEN hilb_ev_sub_C(GEN a, GEN b, long nvars) {
  GEN res = cgetg(nvars + 1, t_VEC);
  for (long i = 1; i <= nvars; i++)
    gel(res, i) = gsub(gel(a, i), gel(b, i));
  return res;
}

/* Total Degree (Source: 144) */
long hilb_ev_tdeg_C(GEN ev, long nvars) {
  long d = 0;
  for (long i = 1; i <= nvars; i++)
    d += itos(gel(ev, i));
  return d;
}
typedef struct {
  GEN basis_NF;    /* Matrix: Rows are normal forms of basis monomials */
  GEN basis_mons;  /* Vector: The monomials corresponding to basis_NF rows */
  GEN pivots;      /* VecSmall: Column indices of pivots for echelon form */
  long dim;        /* d = ideal_degree(G) */
  long nvars;
} fglm_state;
/* * Check if monomial 'ev' is divisible by any LM in the target basis.
 * 'out_lms' is a t_VEC of t_VECSMALL.
 */
int fglm_is_reducible_C(GEN ev, GEN out_lms, long n_out, long nvars) {
  for (long i = 1; i <= n_out; i++) {
    GEN lm = gel(out_lms, i);
    int divides = 1;
    for (long j = 1; j <= nvars; j++) {
      if (ev[j] < lm[j]) { // Direct access to t_VECSMALL components
        divides = 0;
        break;
      }
    }
    if (divides) return 1;
  }
  return 0;
}
/*
 * Core Logic for checking dependency of NF(monomial) against the basis.
 * v_red: The normal form of the current monomial in the source basis.
 * M_ech: The matrix of normal forms already in the target basis.
 */
GEN fglm_find_dependency(GEN v_red, GEN M_ech, long p) {
  pari_sp av = avma;
  /* We solve: M_ech * X = v_red */
  /* In libpari, we use modulo p arithmetic if p > 0 */
  GEN res;
  if (p > 0) {
    res = FpM_invimage(M_ech, v_red, utoi(p));
  } else {
    res = Q_invimage(M_ech, v_red); // Over Q
  }
  
  /* If res is NULL, the vector is linearly independent */
  return gc_all(av, 1, &res);
}
/* * Find the coordinates of NF(monomial) in the basis of standard monomials.
 * G: Source Groebner Basis (e.g., GREVLEX)
 * basis: The set of standard monomials (from ideal_degree)
 * p: characteristic
 */
GEN fglm_get_coords(GEN monomial, GEN G, GEN basis, long ord_from, long p) {
  pari_sp av = avma;
  
  /* 1. Convert exponent vector to a polynomial 'f' */
  GEN f = exp_to_poly(monomial); 
  
  /* 2. Compute Normal Form: f mod G */
  GEN nf = groebner_reduce(f, G, ord_from, p);
  
  /* 3. Extract coefficients of nf corresponding to the 'basis' monomials */
  /* This replaces the GP loop: for(i=1, d, if(mon == basis[i], v[i] = coeff)) */
  long d = lg(basis) - 1;
  GEN v = zerovec(d);
  
  /* We iterate through the terms of the Normal Form polynomial */
  for (long i = 1; i <= d; i++) {
    GEN coeff = get_pol_coeff(nf, gel(basis, i)); 
    if (coeff != gen_0) gel(v, i) = coeff;
  }
  
  return gc_all(av, 1, &v);
}
/*
 * Core FGLM dependency check.
 * M_ech:  The matrix of basis vectors already found (in echelon form).
 * v_red:  The coordinate vector of the current monomial's Normal Form.
 * p:      Characteristic (prime).
 *
 * Returns: The coefficient vector if dependent (a new GB element), 
 * or NULL if independent (a new basis element).
 */
GEN fglm_check_dependency(GEN M_ech, GEN v_red, long p) {
  pari_sp av = avma;
  GEN res;
  
  if (p > 0) {
    /* M_ech is a t_MAT of Fp. v_red is a t_COL of Fp. */
    /* We solve: M_ech * X = v_red mod p */
    res = FpM_invimage(M_ech, v_red, utoi(p));
  } else {
    /* Over Q: Use the rational inverse image kernel */
    res = QM_invimage(M_ech, v_red);
  }

  /* If res == NULL, the vector is independent. 
     If res != NULL, we found a dependency. */
  if (!res) return NULL;

  /* Return the result, protected from the current stack frame cleanup */
  return gerepilecopy(av, res);
}
/*
 * Construct the GB element: g = m - sum(c_i * m_i)
 * m_ev: Exponent vector of the current monomial (t_VECSMALL)
 * basis_evs: t_VEC of t_VECSMALL (the monomials in the basis)
 * coeffs: The result from invimage (t_COL)
 * vars: The variable list (to map exponents to t_POL)
 * p: Characteristic
 */
GEN fglm_make_poly(GEN m_ev, GEN basis_evs, GEN coeffs, GEN vars, long p) {
  pari_sp av = avma;
  
  /* 1. Start with the current monomial 'm' */
  GEN g = monomial_from_ev(m_ev, vars);
  
  /* 2. Subtract each basis monomial scaled by its coefficient */
  long len = lg(coeffs) - 1;
  for (long i = 1; i <= len; i++) {
    GEN ci = gel(coeffs, i);
    if (gequal0(ci)) continue;
    
    GEN mi = monomial_from_ev(gel(basis_evs, i), vars);
    GEN term = (p > 0) ? Fp_mul(ci, mi, utoi(p)) : gmul(ci, mi);
    g = (p > 0) ? Fp_sub(g, term, utoi(p)) : gsub(g, term);
  }
  
  return gerepilecopy(av, g);
}
/* Standard recursive construction: x^a * y^b * z^c ... */
GEN monomial_from_ev(GEN ev, GEN vars) {
  GEN m = gen_1;
  for (long i = 1; i < lg(ev); i++) {
    long e = ev[i];
    if (e == 0) continue;
    /* Multiply by x_i^e */
    m = gmul(m, gpowgs(gel(vars, i), e));
  }
  return m;
}
