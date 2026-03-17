/* Copyright (C) 2000  The PARI group.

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
/**                         GROEBNER BASIS                         **/
/**                                                                **/
/**                                                                **/
/********************************************************************/
#include "pari.h"
#include "paripriv.h"

#define DEBUGLEVEL DEBUGLEVEL_grob

/* Written by Claude */

/*
 * groebner_fp.c - Gröbner basis computation using libpari, over F_p
 *
 * Supports:
 *   - Multivariate polynomials over F_p (prime field, coefficients are
 *     GEN integers in [0, p-1], arithmetic via Fp_* libpari functions)
 *   - Buchberger's algorithm with Gebauer-Möller criteria
 *   - Monomial orderings: LEX, GRLEX, GREVLEX
 *   - Reduced Gröbner bases
 *
 * A polynomial is represented as a linked list of terms.
 * A term is (coefficient: GEN in [0,p-1], exponent vector: int[nvars]).
 *
 * The prime p is stored in Basis->prime and threaded through all
 * arithmetic.  Pass prime=gen_0 (or NULL) to get Q behaviour (not
 * recommended; use groebner3.c for that instead).
 */

/* ------------------------------------------------------------------ */
/* Monomial orderings                                                   */
/* ------------------------------------------------------------------ */
typedef enum {
    GB_LEX    = 0,  /* pure lexicographic         */
    GB_GRLEX  = 1,  /* graded lexicographic        */
    GB_GREVLEX= 2   /* graded reverse lex (default)*/
} GBOrder;

/* ------------------------------------------------------------------ */
/* Data structures                                                      */
/* ------------------------------------------------------------------ */

/* A single monomial term: coeff * x[0]^e[0] * ... * x[n-1]^e[n-1]   */
typedef struct Term {
    GEN        coeff;    /* Pari rational (on the Pari stack or heap)  */
    int       *exp;      /* exponent vector, length nvars               */
    struct Term *next;
} Term;

/* A polynomial = linked list of terms in decreasing monomial order    */
typedef struct {
    Term *head;
    int   nvars;
} Poly;

/* A polynomial ideal basis (dynamic array of Poly*)                   */
typedef struct {
    Poly  **polys;
    int     size;
    int     cap;
    int     nvars;
    GBOrder ord;
    GEN     prime;   /* characteristic p (t_INT); NULL or gen_0 => Q  */
} Basis;

/* ------------------------------------------------------------------ */
/* API                                                                  */
/* ------------------------------------------------------------------ */

/* Create / destroy */
Basis *gb_basis_new(int nvars, GBOrder ord, GEN prime);  /* prime=gen_0 for Q */
void   gb_basis_free(Basis *B);
Poly  *gb_poly_new(int nvars);
void   gb_poly_free(Poly *p);
void   gb_basis_add(Basis *B, Poly *p);   /* takes ownership */

/* Build a polynomial from a coefficient list and exponent matrix.
   coeffs[i] is a Pari GEN (Q element); exps[i] is int[nvars].
   ord must match the Basis this polynomial will be added to.          */
Poly  *gb_poly_from_arrays(int nvars, int nterms,
                            GEN *coeffs, int **exps, GBOrder ord, GEN prime);

/* Compute the reduced Gröbner basis in place.
   Returns number of elements in the basis.                            */
int    gb_compute(Basis *B);

/* Reduce polynomial f with respect to basis B.
   Returns a new Poly (caller owns it).                                */
Poly  *gb_reduce(const Poly *f, const Basis *B);

/* Print utilities */
void   gb_poly_print(const Poly *p, const char **varnames);
void   gb_basis_print(const Basis *B, const char **varnames);

/* Convert a Pari t_POL (univariate) or t_VEC of t_POL to Poly        */
Poly  *gb_poly_from_pari(GEN f, int nvars, int var_index);

/* ------------------------------------------------------------------ */
/* Low-level helpers (also usable externally)                          */
/* ------------------------------------------------------------------ */
int    gb_monom_cmp(const int *a, const int *b, int nvars, GBOrder ord);
int    gb_monom_divides(const int *a, const int *b, int nvars); /* a | b */
void   gb_monom_lcm(int *out, const int *a, const int *b, int nvars);
int    gb_poly_is_zero(const Poly *p);
Term *poly_lt(const Poly *p);                                        /* leading term */
Poly *poly_reduce_by_one(const Poly *f, const Poly *g, GBOrder ord, GEN prime); /* reduce f by g */

/*
 * groebner.c - Gröbner basis computation using libpari
 *
 * Algorithm: Buchberger with Gebauer-Möller criteria
 *            + interreduction to obtain a reduced basis.
 *
 * Polynomials are stored as sorted linked lists of terms.
 * All Pari GEN values (coefficients) are gerepile-safe:
 * we copy them to the heap via gcopy() so they survive
 * stack cleanups.
 */

/* ================================================================== */
/* Memory helpers                                                       */
/* ================================================================== */

static int *exp_alloc(int nvars) {
    int *e = (int *)calloc(nvars, sizeof(int));
    if (!e) { fprintf(stderr, "groebner: out of memory\n"); exit(1); }
    return e;
}

static int *exp_copy(const int *src, int nvars) {
    int *dst = exp_alloc(nvars);
    memcpy(dst, src, nvars * sizeof(int));
    return dst;
}


static Term *term_alloc(int nvars) {
    Term *t = (Term *)malloc(sizeof(Term));
    if (!t) { fprintf(stderr, "groebner: out of memory\n"); exit(1); }
    t->coeff = NULL;
    t->exp   = exp_alloc(nvars);
    t->next  = NULL;
    return t;
}

static void term_free(Term *t) {
    if (!t) return;
    free(t->exp);
    if (t->coeff) gunclone(t->coeff);
    free(t);
}

/* ================================================================== */
/* Poly construction / destruction                                      */
/* ================================================================== */

Poly *gb_poly_new(int nvars) {
    Poly *p = (Poly *)malloc(sizeof(Poly));
    if (!p) { fprintf(stderr, "groebner: out of memory\n"); exit(1); }
    p->head  = NULL;
    p->nvars = nvars;
    return p;
}

void gb_poly_free(Poly *p) {
    if (!p) return;
    Term *t = p->head;
    while (t) { Term *nx = t->next; term_free(t); t = nx; }
    free(p);
}

int gb_poly_is_zero(const Poly *p) {
    return (p == NULL || p->head == NULL);
}

/* ================================================================== */
/* Monomial ordering                                                    */
/* ================================================================== */

/* Total degree of exponent vector */
static int tdeg(const int *e, int n) {
    int s = 0;
    for (int i = 0; i < n; i++) s += e[i];
    return s;
}

/* Returns >0 if a > b, <0 if a < b, 0 if equal                       */
int gb_monom_cmp(const int *a, const int *b, int nvars, GBOrder ord) {
    switch (ord) {
    case GB_LEX:
        for (int i = 0; i < nvars; i++) {
            if (a[i] != b[i]) return a[i] - b[i];
        }
        return 0;

    case GB_GRLEX: {
        int da = tdeg(a, nvars), db = tdeg(b, nvars);
        if (da != db) return da - db;
        for (int i = 0; i < nvars; i++) {
            if (a[i] != b[i]) return a[i] - b[i];
        }
        return 0;
    }

    case GB_GREVLEX: {
        int da = tdeg(a, nvars), db = tdeg(b, nvars);
        if (da != db) return da - db;
        /* reverse lex on reversed variables */
        for (int i = nvars - 1; i >= 0; i--) {
            if (a[i] != b[i]) return b[i] - a[i]; /* note: reversed! */
        }
        return 0;
    }
    }
    return 0; /* unreachable */
}

int gb_monom_divides(const int *a, const int *b, int nvars) {
    /* returns 1 if a divides b (a[i] <= b[i] for all i) */
    for (int i = 0; i < nvars; i++)
        if (a[i] > b[i]) return 0;
    return 1;
}

void gb_monom_lcm(int *out, const int *a, const int *b, int nvars) {
    for (int i = 0; i < nvars; i++)
        out[i] = (a[i] > b[i]) ? a[i] : b[i];
}

/* Subtract exponent vectors: out[i] = a[i] - b[i] */
static void exp_sub(int *out, const int *a, const int *b, int nvars) {
    for (int i = 0; i < nvars; i++) out[i] = a[i] - b[i];
}

/* ================================================================== */
/* Field arithmetic: F_p or Q depending on prime                        */
/* ================================================================== */

/* Is p a genuine prime (non-zero, non-NULL)? */
static int has_prime(GEN prime) {
    return prime && !gequal0(prime);
}

/* coeff + coeff2  (mod p if p != 0) */
static GEN coeff_add(GEN a, GEN b, GEN prime) {
    return has_prime(prime) ? Fp_add(a, b, prime) : gadd(a, b);
}

/* coeff * coeff2  (mod p if p != 0) */
static GEN coeff_mul(GEN a, GEN b, GEN prime) {
    return has_prime(prime) ? Fp_mul(a, b, prime) : gmul(a, b);
}

/* -coeff  (mod p if p != 0) */
static GEN coeff_neg(GEN a, GEN prime) {
    return has_prime(prime) ? Fp_neg(a, prime) : gneg(a);
}

/* 1/coeff  (mod p if p != 0) */
static GEN coeff_inv(GEN a, GEN prime) {
    return has_prime(prime) ? Fp_inv(a, prime) : ginv(a);
}

/* a / b = a * (1/b)  (mod p if p != 0) */
static GEN coeff_div(GEN a, GEN b, GEN prime) {
    return coeff_mul(a, coeff_inv(b, prime), prime);
}

/* Reduce a raw coefficient into canonical form for the field.
   Over Q: identity (gcopy).  Over F_p: Fp_red gives value in [0,p-1]. */
static GEN coeff_red(GEN a, GEN prime) {
    if (has_prime(prime)) return Fp_red(a, prime);
    return gcopy(a);
}

/* ================================================================== */
/* Polynomial arithmetic                                                */
/* ================================================================== */

/*
 * Insert a term into a polynomial keeping it sorted (desc order).
 * Combines with existing term if exponents match.
 * Drops term if coefficient becomes zero.
 * Takes ownership of exp (frees it if not used).
 */
static void poly_insert_term(Poly *p, GEN coeff, int *exp, GBOrder ord, GEN prime) {
    /* coeff must be already reduced (gcopy'd / Fp_red'd) */
    if (gequal0(coeff)) { free(exp); return; }

    Term **cur = &p->head;
    while (*cur) {
        int c = gb_monom_cmp((*cur)->exp, exp, p->nvars, ord);
        if (c == 0) {
            /* same monomial: add coefficients */
            GEN newc = gclone(coeff_add((*cur)->coeff, coeff, prime));
            (*cur)->coeff = newc;
            free(exp);
            if (gequal0((*cur)->coeff)) {
                /* remove this term */
                Term *dead = *cur;
                *cur = dead->next;
                term_free(dead);
            }
            return;
        } else if (c < 0) {
            /* insert before *cur */
            break;
        }
        cur = &(*cur)->next;
    }
    Term *t = term_alloc(p->nvars);
    free(t->exp);
    t->exp   = exp;
    t->coeff = coeff;
    t->next  = *cur;
    *cur = t;
}

/* Deep copy of polynomial */
static Poly *poly_copy(const Poly *p, GBOrder ord, GEN prime) {
    Poly *q = gb_poly_new(p->nvars);
    for (Term *t = p->head; t; t = t->next) {
        GEN c = gclone(t->coeff);
        int *e = exp_copy(t->exp, p->nvars);
        poly_insert_term(q, c, e, ord, prime);
    }
    return q;
}

/* p = p * (scalar c) */
static void poly_scale(Poly *p, GEN c, GEN prime) {
    for (Term *t = p->head; t; t = t->next) {
        GEN newc = gclone(coeff_mul(t->coeff, c, prime));
        t->coeff = newc;
    }
}

/* p = p + q * c * x^shift_exp */
static void poly_addmul(Poly *p, const Poly *q, GEN c, const int *shift,
                         GBOrder ord, GEN prime) {
    for (Term *qt = q->head; qt; qt = qt->next) {
        GEN nc = gclone(coeff_mul(c, qt->coeff, prime));
        int *ne = exp_alloc(p->nvars);
        for (int i = 0; i < p->nvars; i++) ne[i] = qt->exp[i] + shift[i];
        poly_insert_term(p, nc, ne, ord, prime);
    }
}

/* Leading term (head, since sorted desc) */
Term *poly_lt(const Poly *p) {
    return p ? p->head : NULL;
}

/* Leading monomial exponent */
static const int *poly_lm(const Poly *p) {
    return p && p->head ? p->head->exp : NULL;
}

/* Leading coefficient */
static GEN poly_lc(const Poly *p) {
    return p && p->head ? p->head->coeff : gen_0;
}

/* ================================================================== */
/* Division / reduction                                                 */
/* ================================================================== */

/*
 * Reduce f by a single polynomial g:
 *   While LM(g) | some term of f, cancel that term.
 * Returns a new polynomial.  Uses full reduction (not just leading).
 */
Poly *poly_reduce_by_one(const Poly *f, const Poly *g, GBOrder ord, GEN prime) {
    if (gb_poly_is_zero(g)) return poly_copy(f, ord, prime);

    int nvars = f->nvars;
    Poly *r = poly_copy(f, ord, prime);
    GEN lc_g = poly_lc(g);

restart:
    for (Term *t = r->head; t; t = t->next) {
        if (gb_monom_divides(poly_lm(g), t->exp, nvars)) {
            /* cancel: r -= (t->coeff / lc_g) * x^(t->exp - lm(g)) * g */
            GEN factor = gclone(coeff_neg(coeff_div(t->coeff, lc_g, prime), prime));
            int *shift = exp_alloc(nvars);
            exp_sub(shift, t->exp, poly_lm(g), nvars);
            poly_addmul(r, g, factor, shift, ord, prime);
            free(shift);
            goto restart;
        }
    }
    return r;
}

/*
 * Reduce f by basis B (full multivariate division).
 * Returns a new polynomial (remainder).
 */
Poly *gb_reduce(const Poly *f, const Basis *B) {
    int nvars = f->nvars;
    GEN prime = B->prime;
    Poly *r = poly_copy(f, B->ord, prime);

restart:
    for (Term *t = r->head; t; t = t->next) {
        for (int i = 0; i < B->size; i++) {
            Poly *g = B->polys[i];
            if (!gb_poly_is_zero(g) &&
                gb_monom_divides(poly_lm(g), t->exp, nvars)) {
                GEN factor = gclone(coeff_neg(coeff_div(t->coeff, poly_lc(g), prime), prime));
                int *shift = exp_alloc(nvars);
                exp_sub(shift, t->exp, poly_lm(g), nvars);
                poly_addmul(r, g, factor, shift, B->ord, prime);
                free(shift);
                goto restart;
            }
        }
    }
    return r;
}

/* ================================================================== */
/* S-polynomial                                                         */
/* ================================================================== */

/*
 * Compute S-polynomial of f and g.
 * spoly(f,g) = (lcm/lt(f))*f - (lcm/lt(g))*g
 * where lcm = lcm(lm(f), lm(g)).
 */
static Poly *spoly(const Poly *f, const Poly *g, GBOrder ord, GEN prime) {
    int nvars = f->nvars;
    int *lcm  = exp_alloc(nvars);
    gb_monom_lcm(lcm, poly_lm(f), poly_lm(g), nvars);

    int *sf = exp_alloc(nvars);
    int *sg = exp_alloc(nvars);
    exp_sub(sf, lcm, poly_lm(f), nvars);
    exp_sub(sg, lcm, poly_lm(g), nvars);
    free(lcm);

    /* s = (lc(g)/lc(f)) * x^sf * f  -  x^sg * g */
    GEN cf = gclone(coeff_div(poly_lc(g), poly_lc(f), prime));
    GEN cg = gclone(coeff_neg(gen_1, prime));  /* -1 mod p (or -1 over Q) */

    Poly *s = gb_poly_new(nvars);
    poly_addmul(s, f, cf, sf, ord, prime);
    poly_addmul(s, g, cg, sg, ord, prime);

    free(sf);
    free(sg);
    return s;
}

/* ================================================================== */
/* Gebauer-Möller criteria                                              */
/* ================================================================== */

/*
 * Product criterion: gcd(lm(f), lm(g)) == 1
 * If true, the S-polynomial is redundant.
 */
static int criterion_product(const int *a, const int *b, int nvars) {
    for (int i = 0; i < nvars; i++)
        if (a[i] > 0 && b[i] > 0) return 0;
    return 1;
}

/*
 * Chain criterion (Gebauer-Möller F criterion):
 * The pair (fi, gi) is redundant if there exists k != fi, k != gi such that:
 *   1. lm(polys[k]) divides lcm(lm(fi), lm(gi))
 *   2. lcm(lm(fi), lm(k)) != lcm(lm(fi), lm(gi))   [not the same pair as (fi,k)]
 *   3. lcm(lm(gi), lm(k)) != lcm(lm(fi), lm(gi))   [not the same pair as (gi,k)]
 * Conditions 2 & 3 guard against the case where k merely reproduces one
 * of the same pairs, which would give no reduction benefit.
 */
static int criterion_chain(const int *lcm_fg, int fi, int gi,
                             Poly **polys, int n, int nvars) {
    for (int k = 0; k < n; k++) {
        if (k == fi || k == gi) continue;
        if (gb_poly_is_zero(polys[k])) continue;
        const int *lmk = poly_lm(polys[k]);
        if (!gb_monom_divides(lmk, lcm_fg, nvars)) continue;

        /* Check condition 2: lcm(lm(fi), lm(k)) != lcm_fg */
        int *lcm_fk = exp_alloc(nvars);
        gb_monom_lcm(lcm_fk, poly_lm(polys[fi]), lmk, nvars);
        int same_fi = 1;
        for (int v = 0; v < nvars; v++)
            if (lcm_fk[v] != lcm_fg[v]) { same_fi = 0; break; }
        free(lcm_fk);
        if (same_fi) continue;  /* would reproduce the same pair */

        /* Check condition 3: lcm(lm(gi), lm(k)) != lcm_fg */
        int *lcm_gk = exp_alloc(nvars);
        gb_monom_lcm(lcm_gk, poly_lm(polys[gi]), lmk, nvars);
        int same_gi = 1;
        for (int v = 0; v < nvars; v++)
            if (lcm_gk[v] != lcm_fg[v]) { same_gi = 0; break; }
        free(lcm_gk);
        if (same_gi) continue;  /* would reproduce the same pair */

        return 1;  /* pair (fi, gi) is redundant */
    }
    return 0;
}

/* ================================================================== */
/* Buchberger's algorithm                                               */
/* ================================================================== */

/* Normalize polynomial: make leading coeff = 1 (monic over Q or F_p) */
static void poly_monic(Poly *p, GEN prime) {
    if (gb_poly_is_zero(p)) return;
    GEN inv_lc = coeff_inv(poly_lc(p), prime);  /* stack temp, used immediately */
    poly_scale(p, inv_lc, prime);
}

Basis *gb_basis_new(int nvars, GBOrder ord, GEN prime) {
    Basis *B = (Basis *)malloc(sizeof(Basis));
    B->polys = NULL;
    B->size  = 0;
    B->cap   = 0;
    B->nvars = nvars;
    B->ord   = ord;
    B->prime = prime ? gcopy(prime) : gen_0;
    return B;
}

void gb_basis_free(Basis *B) {
    if (!B) return;
    for (int i = 0; i < B->size; i++) gb_poly_free(B->polys[i]);
    free(B->polys);
    free(B);
}

void gb_basis_add(Basis *B, Poly *p) {
    if (B->size == B->cap) {
        B->cap = B->cap ? B->cap * 2 : 8;
        B->polys = (Poly **)realloc(B->polys, B->cap * sizeof(Poly *));
    }
    B->polys[B->size++] = p;
}

/* Pair (i,j) stored as two indices */
typedef struct { int i, j; } Pair;

/*
 * gb_compute: Buchberger + auto-reduction.
 * Modifies B in place.  Returns final basis size.
 */
int gb_compute(Basis *B) {
    int nvars = B->nvars;
    GBOrder ord = B->ord;
    GEN prime = B->prime;

    /* Normalize input */
    for (int i = 0; i < B->size; i++) poly_monic(B->polys[i], prime);

    /* Pair queue */
    int pairmax = 256;
    Pair *pairs = (Pair *)malloc(pairmax * sizeof(Pair));
    int npairs  = 0;

    /* Initialize with all pairs from input */
    for (int i = 0; i < B->size; i++)
        for (int j = i+1; j < B->size; j++) {
            if (npairs == pairmax) {
                pairmax *= 2;
                pairs = (Pair *)realloc(pairs, pairmax * sizeof(Pair));
            }
            pairs[npairs].i = i;
            pairs[npairs].j = j;
            npairs++;
        }

    int processed = 0;
    while (processed < npairs) {
        pari_sp av = avma;   /* mark stack before each pair */
        Pair P = pairs[processed++];
        int pi = P.i, pj = P.j;

        Poly *f = B->polys[pi];
        Poly *g = B->polys[pj];

        if (gb_poly_is_zero(f) || gb_poly_is_zero(g)) { set_avma(av); continue; }

        /* Product criterion */
        if (criterion_product(poly_lm(f), poly_lm(g), nvars)) { set_avma(av); continue; }

        /* Chain criterion */
        int *lcm_fg = exp_alloc(nvars);
        gb_monom_lcm(lcm_fg, poly_lm(f), poly_lm(g), nvars);
        int chain = criterion_chain(lcm_fg, pi, pj,
                                     B->polys, B->size, nvars);
        free(lcm_fg);
        if (chain) { set_avma(av); continue; }

        /* Compute and reduce S-polynomial */
        Poly *s = spoly(f, g, ord, prime);
        Poly *r = gb_reduce(s, B);
        gb_poly_free(s);

        if (gb_poly_is_zero(r)) {
            gb_poly_free(r);
            set_avma(av);   /* reclaim any stack temporaries from this pair */
            continue;
        }

        /* New basis element found: its coefficients are gcopy'd onto
           the heap inside poly_copy/poly_insert_term, so it is safe
           to reclaim the stack temporaries accumulated during spoly/reduce. */
        poly_monic(r, prime);
        set_avma(av);       /* reclaim stack temporaries */
        int new_idx = B->size;
        gb_basis_add(B, r);

        /* Add new pairs */
        for (int k = 0; k < new_idx; k++) {
            if (gb_poly_is_zero(B->polys[k])) continue;
            if (npairs == pairmax) {
                pairmax *= 2;
                pairs = (Pair *)realloc(pairs, pairmax * sizeof(Pair));
            }
            pairs[npairs].i = k;
            pairs[npairs].j = new_idx;
            npairs++;
        }
    }
    free(pairs);

    /* ---- Interreduce: reduce each basis element by all others ---- */
    /* Remove elements whose LM is properly divisible by another element's LM */
    for (int i = 0; i < B->size; i++) {
        if (gb_poly_is_zero(B->polys[i])) continue;
        for (int j = 0; j < B->size; j++) {
            if (i == j || gb_poly_is_zero(B->polys[j])) continue;
            if (gb_monom_divides(poly_lm(B->polys[j]),
                                  poly_lm(B->polys[i]), nvars) &&
                gb_monom_cmp(poly_lm(B->polys[j]),
                              poly_lm(B->polys[i]), nvars, ord) != 0) {
                /* lm(j) properly divides lm(i): i is redundant */
                gb_poly_free(B->polys[i]);
                B->polys[i] = gb_poly_new(nvars); /* mark as zero */
                break;
            }
        }
    }

    /* Compact non-zero elements */
    int newsize = 0;
    for (int i = 0; i < B->size; i++) {
        if (!gb_poly_is_zero(B->polys[i]))
            B->polys[newsize++] = B->polys[i];
        else
            gb_poly_free(B->polys[i]);
    }
    B->size = newsize;

    /* Fully reduce each element by the others */
    for (int i = 0; i < B->size; i++) {
        pari_sp av = avma;   /* mark stack before each reduction */
        Poly *fi = B->polys[i];

        /* Build a temporary basis of all elements except i */
        Basis *tmp = gb_basis_new(nvars, ord, prime);
        for (int k = 0; k < B->size; k++) {
            if (k == i) continue;
            tmp->polys = (Poly **)realloc(tmp->polys,
                                          (tmp->size + 1) * sizeof(Poly *));
            tmp->polys[tmp->size++] = B->polys[k];
            tmp->cap = tmp->size;
        }

        Poly *ri = gb_reduce(fi, tmp);
        gb_poly_free(fi);
        B->polys[i] = ri;

        /* Release tmp without freeing the shared polynomials */
        free(tmp->polys);
        free(tmp);

        if (!gb_poly_is_zero(ri))
            poly_monic(ri, prime);

        set_avma(av);   /* reclaim stack temporaries from this reduction */
    }

    /* Compact again: full reduction can produce zero polynomials */
    newsize = 0;
    for (int i = 0; i < B->size; i++) {
        if (!gb_poly_is_zero(B->polys[i]))
            B->polys[newsize++] = B->polys[i];
        else
            gb_poly_free(B->polys[i]);
    }
    B->size = newsize;

    return B->size;
}

/* ================================================================== */
/* Construction helpers                                                 */
/* ================================================================== */

Poly *gb_poly_from_arrays(int nvars, int nterms,
                           GEN *coeffs, int **exps, GBOrder ord, GEN prime) {
    Poly *p = gb_poly_new(nvars);
    for (int i = 0; i < nterms; i++) {
        GEN c = gclone(coeff_red(coeffs[i], prime));  /* heap: survives stack resets */
        int *e = exp_copy(exps[i], nvars);
        poly_insert_term(p, c, e, ord, prime);
    }
    return p;
}

/* ================================================================== */
/* Printing                                                             */
/* ================================================================== */

void gb_poly_print(const Poly *p, const char **varnames) {
    if (gb_poly_is_zero(p)) { pari_printf("0"); return; }
    int first = 1;
    for (Term *t = p->head; t; t = t->next) {
        /* sign */
        if (!first) {
            if (gsigne(t->coeff) >= 0) pari_printf(" + ");
            else pari_printf(" - ");
        } else if (gsigne(t->coeff) < 0) {
            pari_printf("-");
        }
        first = 0;

        /* absolute value of coefficient */
        GEN ac = gabs(t->coeff, 0);
        int tdg = tdeg(t->exp, p->nvars);

        /* print coeff if not 1 or pure constant */
        int coeff_is_one = gequal1(ac);
        if (!coeff_is_one || tdg == 0) {
            pari_printf("%Ps", ac);
            if (tdg > 0) pari_printf("*");
        }

        /* print monomials */
        int any_var = 0;
        for (int i = 0; i < p->nvars; i++) {
            if (t->exp[i] == 0) continue;
            if (any_var) pari_printf("*");
            if (varnames) pari_printf("%s", varnames[i]);
            else pari_printf("x%d", i);
            if (t->exp[i] > 1) pari_printf("^%d", t->exp[i]);
            any_var = 1;
        }
    }
}

void gb_basis_print(const Basis *B, const char **varnames) {
    pari_printf("Gröbner basis (%d elements):\n", B->size);
    for (int i = 0; i < B->size; i++) {
        pari_printf("  [%d] ", i+1);
        gb_poly_print(B->polys[i], varnames);
        pari_printf("\n");
    }
}

/*
 * gp_groebner.c - Wrapper exposing Gröbner basis to the PARI/GP interpreter
 *
 * This file implements a GP-callable function:
 *
 *   groebner(polys, vars, ord)
 *
 * where:
 *   polys = vector of multivariate polynomials as GP t_POL in several vars
 *   vars  = vector of variable names (as GP strings or integers)
 *   ord   = 0 (lex), 1 (grlex), 2 (grevlex, default)
 *
 * Since GP itself only handles univariate polynomials natively, this
 * wrapper encodes multivariate polynomials as:
 *
 *   A polynomial in x0, x1, ..., x_{n-1} is represented as a GP
 *   t_VEC of t_VEC pairs [exp_vector, coeff], e.g.:
 *     [[2,0], 1]  means  1*x0^2
 *     [[1,1], -3] means -3*x0*x1
 *
 *   Input format:
 *     polys = [  poly1, poly2, ... ]
 *     each polyi = [ [exp_vec, coeff], [exp_vec, coeff], ... ]
 *
 *   Output: same format — the reduced Gröbner basis.
 *
 * To install as a GP module:
 *   install(groebner, "GGlG", "groebner", "gp_groebner_fp.so")
 *
 * Compile shared library:
 *   gcc -O2 -shared -fPIC -o gp_groebner_fp.so groebner_fp.c \
 *       $(pkg-config --cflags --libs libpari)
 */

/*
 * Parse a GP encoding of a polynomial.
 * f = [[exp_vec, coeff], ...] where exp_vec = [e0, e1, ..., e_{n-1}]
 */
static Poly *gp_to_poly(GEN f, int nvars, GBOrder ord, GEN prime) {
    if (typ(f) != t_VEC) pari_err_TYPE("groebner: poly must be t_VEC", f);
    long nterms = lg(f) - 1;

    /* Pre-validate all terms before allocating anything, so error throws
       are safe (no heap memory allocated yet to leak). */
    for (long i = 1; i <= nterms; i++) {
        GEN term = gel(f, i);
        if (typ(term) != t_VEC || lg(term) != 3)
            pari_err_TYPE("groebner: term must be [exp_vec, coeff]", term);
        GEN ev = gel(term, 1);
        if (typ(ev) != t_VEC || lg(ev) - 1 != nvars)
            pari_err_DIM("groebner: exp_vec length mismatch");
        for (int j = 1; j <= nvars; j++) {
            GEN ej = gel(ev, j);
            if (typ(ej) != t_INT || signe(ej) < 0)
                pari_err_TYPE("groebner: exponent must be non-negative integer", ej);
        }
    }

    /* Now allocate and fill — no more error throws expected. */
    GEN  *coeffs = (GEN  *)malloc(nterms * sizeof(GEN));
    int **exps   = (int **)malloc(nterms * sizeof(int *));
    if (!coeffs || !exps) { free(coeffs); free(exps); pari_err(e_MEM); }
    int valid = 0;

    for (long i = 1; i <= nterms; i++) {
        GEN term = gel(f, i);
        GEN ev = gel(term, 1);
        GEN c  = gel(term, 2);
        /* Reduce coefficient into the field before zero-testing */
        GEN cr = has_prime(prime) ? Fp_red(c, prime) : gcopy(c);
        if (gequal0(cr)) continue;

        int *e = (int *)calloc(nvars, sizeof(int));
        for (int j = 0; j < nvars; j++)
            e[j] = (int)itos(gel(ev, j+1));
        coeffs[valid] = cr;   /* already reduced */
        exps[valid]   = e;
        valid++;
    }

    Poly *q = gb_poly_from_arrays(nvars, valid, coeffs, exps, ord, prime);
    for (int i = 0; i < valid; i++) free(exps[i]);
    free(coeffs);
    free(exps);
    return q;
}

/*
 * Convert a Poly back to GP format.
 */
static GEN poly_to_gp(const Poly *p, int nvars) {
    if (gb_poly_is_zero(p)) return cgetg(1, t_VEC); /* empty vector = 0 */

    /* count terms */
    int n = 0;
    for (Term *t = p->head; t; t = t->next) n++;

    GEN result = cgetg(n + 1, t_VEC);
    int idx = 1;
    for (Term *t = p->head; t; t = t->next) {
        GEN ev = cgetg(nvars + 1, t_VEC);
        for (int i = 0; i < nvars; i++)
            gel(ev, i+1) = stoi(t->exp[i]);
        GEN term = cgetg(3, t_VEC);
        gel(term, 1) = ev;
        gel(term, 2) = gcopy(t->coeff);
        gel(result, idx++) = term;
    }
    return result;
}

/*
 * Main GP-callable entry point.
 *
 *   GEN groebner(GEN polys, long nvars, long ord)
 *
 * polys: t_VEC of polynomials in the internal format above
 * nvars: number of variables
 * ord:   0=lex, 1=grlex, 2=grevlex
 */
GEN groebner_i(GEN polys, long nvars, long ord_code, GEN prime) {
    if (typ(polys) != t_VEC)
        pari_err_TYPE("groebner: polys must be t_VEC", polys);
    if (nvars < 1)
        pari_err_DOMAIN("groebner", "nvars", "<", gen_1, stoi(nvars));

    /* Validate prime if provided */
    if (has_prime(prime) && typ(prime) != t_INT)
        pari_err_TYPE("groebner: prime must be t_INT", prime);

    GBOrder ord;
    switch (ord_code) {
    case 0:  ord = GB_LEX;     break;
    case 1:  ord = GB_GRLEX;   break;
    case 2:
    default: ord = GB_GREVLEX; break;
    }

    Basis *B = gb_basis_new((int)nvars, ord, prime);
    long np = lg(polys) - 1;
    for (long i = 1; i <= np; i++) {
        Poly *p = gp_to_poly(gel(polys, i), (int)nvars, ord, prime);
        if (!gb_poly_is_zero(p))
            gb_basis_add(B, p);
        else
            gb_poly_free(p);
    }

    gb_compute(B);

    /* Build output vector */
    GEN out = cgetg(B->size + 1, t_VEC);
    for (int i = 0; i < B->size; i++)
        gel(out, i+1) = poly_to_gp(B->polys[i], (int)nvars);

    gb_basis_free(B);
    return out;
}

/*
 * Parse a multivariate polynomial p (a nested t_POL) into the term-vector
 * format [[exp_vec, coeff], ...].
 *
 * vars is the global GEN vecsmall of variable numbers, in priority order,
 * shared across all polynomials so that exponent-vector slot i always
 * corresponds to vars[i+1].
 */
GEN
polytovec(GEN p, GEN vars)
{
  GEN result = mklist();
  long nvars = lg(vars) - 1;

  /* C stack for (poly, evec) pairs — avoids fragile Pari List re-indexing */
  long stkmax = 64, top = 0;
  GEN *stk_poly = (GEN *)pari_malloc(stkmax * sizeof(GEN));
  GEN *stk_evec = (GEN *)pari_malloc(stkmax * sizeof(GEN));

#define STK_PUSH(poly_, evec_) do { \
    if (top == stkmax) { \
        stkmax *= 2; \
        stk_poly = (GEN *)pari_realloc(stk_poly, stkmax * sizeof(GEN)); \
        stk_evec = (GEN *)pari_realloc(stk_evec, stkmax * sizeof(GEN)); \
    } \
    stk_poly[top] = (poly_); stk_evec[top] = (evec_); top++; \
} while(0)

  if (typ(p) != t_POL) pari_err_TYPE("not a polynomial in groebner", p);
  STK_PUSH(p, zerovec(nvars));

  while (top > 0) {
    top--;
    GEN cur_poly = stk_poly[top];
    GEN cur_evec = stk_evec[top];
    long si = 0, k, d, vname;

    /* Leaf: not a t_POL (scalar). */
    if (typ(cur_poly) != t_POL) {
      if (!gequal0(cur_poly)) listput0(result, mkvec2(cur_evec, cur_poly), 0);
      continue;
    }

    /* Find the first variable (by global priority) that appears. */
    for (long i = 1; i <= nvars; i++)
      if (poldegree(cur_poly, vars[i]) > 0) { si = i; break; }

    if (si == 0) {
      /* All declared variables absent: treat as numeric constant. */
      if (!gequal0(cur_poly)) listput0(result, mkvec2(cur_evec, simplify(cur_poly)), 0);
      continue;
    }

    /* Expand in vars[si]. */
    vname = vars[si];
    d = poldegree(cur_poly, vname);
    for (k = 0; k <= d; k++) {
      GEN c = polcoeff0(cur_poly, k, vname);
      if (gequal0(c)) continue;
      GEN nv = gtovec(cur_evec);
      gel(nv, si) = stoi(k);
      STK_PUSH(c, nv);
    }
  }
#undef STK_PUSH
  pari_free(stk_poly);
  pari_free(stk_evec);
  return gtovec(result);
}

GEN
vectopoly(GEN terms, GEN vars)
{
  GEN p = gen_0;
  long i, j, lt = lg(terms), lv = lg(vars);
  for (i = 1; i < lt; i++)
  {
    GEN evec = gmael(terms, i, 1), coef = gmael(terms, i, 2), mon = coef;
    for (j = 1; j < lv; j++)
      mon = gmul(mon, gpowgs(gel(vars, j), itos(gel(evec, j))));
    p = gadd(p, mon);
  }
  return simplify(p);
}

/*
 * gp_to_poly for the polytovec path: reduce coefficients mod p on input.
 * Called from polytovec indirectly — coefficients arrive as raw integers
 * that may be negative or >= p, so we always Fp_red them.
 */
static GEN reduce_coeff_in_termvec(GEN terms, GEN prime)
{
  if (!has_prime(prime)) return terms;           /* Q: nothing to do */
  long i, lt = lg(terms);
  GEN out = cgetg(lt, t_VEC);
  for (i = 1; i < lt; i++) {
    GEN t  = gel(terms, i);                      /* [evec, coeff] */
    GEN c  = Fp_red(gel(t, 2), prime);
    gel(out, i) = mkvec2(gel(t, 1), c);
  }
  return out;
}

/*
 * Main GP-callable entry point.
 *
 *   GEN groebner(GEN polys, long codelex, GEN prime)
 *
 * polys:   t_VEC of multivariate polynomials (GP t_POL in several vars)
 * codelex: 0=lex, 1=grlex, 2=grevlex (default)
 * prime:   characteristic (t_INT, > 0); use gen_0 or 0 for Q
 *
 * Install descriptor: "GD2,L,DG"
 */
GEN
groebner(GEN polys, long codelex, GEN prime)
{
  pari_sp ltop = avma;
  GEN vars_vec, vars_vs, vecpols, R, S;
  long lv = lg(polys), i, lR;
  if (typ(polys) != t_VEC)
    pari_err_TYPE("polys must be t_VEC in groebner", polys);

  /* Normalise prime: accept 0, gen_0, or a positive t_INT */
  if (!prime || gequal0(prime))
    prime = gen_0;
  else {
    if (typ(prime) != t_INT || signe(prime) <= 0)
      pari_err_TYPE("groebner: prime must be a positive integer", prime);
    if (!BPSW_psp(prime))
      pari_err_DOMAIN("groebner", "prime", "not prime", prime, prime);
  }

  /* Collect all variables across the entire input at once */
  vars_vec = variables_vec(polys);      /* t_VEC of variable GENs   */
  vars_vs  = variables_vecsmall(polys); /* t_VECSMALL of var numbers */
  vecpols = cgetg(lv, t_VEC);
  for (i = 1; i < lv; i++) {
    GEN tv = polytovec(gel(polys, i), vars_vs);
    /* Reduce coefficients into F_p on the way in */
    gel(vecpols, i) = reduce_coeff_in_termvec(tv, prime);
  }
  R = groebner_i(vecpols, lg(vars_vec) - 1, codelex, prime);
  lR = lg(R); S = cgetg(lR, t_VEC);
  for (i = 1; i < lR; i++) gel(S, i) = vectopoly(gel(R, i), vars_vec);
  return gc_GEN(ltop, S);
}

/*
 * groebner_reduce(f, G, codelex, prime)
 *
 * Reduce the polynomial f by the basis G (assumed already a Groebner
 * basis; no GB computation is done here).  Returns the remainder r
 * such that f = sum(q_i*g_i) + r and no term of r is divisible by
 * any leading monomial of G.
 *
 * f:       a GP t_POL (multivariate)
 * G:       a t_VEC of GP t_POL  (the Groebner basis)
 * codelex: 0=lex, 1=grlex, 2=grevlex
 * prime:   characteristic (gen_0 or 0 for Q)
 *
 * Install descriptor: "GGD2,L,DG"
 */
GEN
groebner_reduce(GEN f, GEN G, long codelex, GEN prime)
{
  pari_sp ltop = avma;
  long i, lG;

  if (typ(G) != t_VEC)
    pari_err_TYPE("groebner_reduce: G must be t_VEC", G);

  /* Normalise prime */
  if (!prime || gequal0(prime))
    prime = gen_0;
  else {
    if (typ(prime) != t_INT || signe(prime) <= 0)
      pari_err_TYPE("groebner_reduce: prime must be a positive integer", prime);
  }

  GBOrder ord;
  switch (codelex) {
  case 0:  ord = GB_LEX;     break;
  case 1:  ord = GB_GRLEX;   break;
  case 2:
  default: ord = GB_GREVLEX; break;
  }

  /* Collect variables from f and all of G together so exponent-vector
     slot assignments are consistent across f and every g in G. */
  GEN all = cgetg(lg(G) + 1, t_VEC);
  gel(all, 1) = f;
  for (i = 1; i < lg(G); i++) gel(all, i+1) = gel(G, i);
  GEN vars_vec = variables_vec(all);
  GEN vars_vs  = variables_vecsmall(all);
  long nvars   = lg(vars_vec) - 1;

  if (nvars == 0) {
    /* No variables: f is a scalar constant. */
    if (has_prime(prime)) {
      GEN r = Fp_red(f, prime);
      return gc_GEN(ltop, gequal0(r) ? gen_0 : r);
    }
    return gc_GEN(ltop, gcopy(f));
  }

  /* Convert f into internal representation */
  GEN fvec = reduce_coeff_in_termvec(polytovec(f, vars_vs), prime);
  Poly *fp  = gp_to_poly(fvec, (int)nvars, ord, prime);

  /* Build a Basis from G without running Buchberger */
  Basis *B = gb_basis_new((int)nvars, ord, prime);
  lG = lg(G) - 1;
  for (i = 1; i <= lG; i++) {
    GEN gvec = reduce_coeff_in_termvec(polytovec(gel(G, i), vars_vs), prime);
    Poly *gp = gp_to_poly(gvec, (int)nvars, ord, prime);
    if (!gb_poly_is_zero(gp))
      gb_basis_add(B, gp);
    else
      gb_poly_free(gp);
  }

  Poly *rem = gb_reduce(fp, B);
  gb_poly_free(fp);
  gb_basis_free(B);

  GEN result;
  if (gb_poly_is_zero(rem))
    result = gen_0;
  else
    result = vectopoly(poly_to_gp(rem, (int)nvars), vars_vec);

  gb_poly_free(rem);
  return gc_GEN(ltop, result);
}

/* ------------------------------------------------------------------ */
/*
 * FGLM ordering conversion  (appended to groebner_fp.c)
 *
 * groebner_fglm(G, ord_from=2, ord_to=0, prime=0)
 * Install descriptor: "GD2,L,D0,L,DG"
 *
 * PARI memory discipline:
 *   - All GEN values that must survive across gb_reduce() calls are
 *     allocated with gclone() and freed with gunclone() when done.
 *   - Temporary GEN values used only within a single expression are
 *     computed directly (no gcopy/gclone needed).
 *   - Term->coeff fields always use gclone() since Terms outlive many
 *     stack operations.
 */

/* ------------------------------------------------------------------ */
/* Utilities                                                            */
/* ------------------------------------------------------------------ */



/* ------------------------------------------------------------------ */
/* Hash map: int* exponent vector -> long value                        */
/* ------------------------------------------------------------------ */

#define FGLM_MAP_INIT 256

typedef struct {
    int  **keys;
    long  *vals;
    int    cap, used, nvars;
} FMap;

static FMap *fmap_new(int nvars) {
    FMap *m = (FMap*)malloc(sizeof(FMap));
    m->cap = FGLM_MAP_INIT; m->used = 0; m->nvars = nvars;
    m->keys = (int**)calloc(m->cap, sizeof(int*));
    m->vals = (long*)calloc(m->cap, sizeof(long));
    return m;
}

static void fmap_free(FMap *m) {
    for (int i = 0; i < m->cap; i++) if (m->keys[i]) free(m->keys[i]);
    free(m->keys); free(m->vals); free(m);
}

static unsigned fmap_hash(const int *e, int n, int cap) {
    unsigned h = 2166136261u;
    for (int i = 0; i < n; i++) { h ^= (unsigned)e[i]; h *= 16777619u; }
    return h & (cap-1);
}

static long fmap_get(const FMap *m, const int *e) {
    unsigned h = fmap_hash(e, m->nvars, m->cap);
    for (;;) {
        if (!m->keys[h]) return 0;
        if (({ int _eq=1; for(int _i=0;_i<m->nvars;_i++) if(m->keys[h][_i]!=e[_i]){_eq=0;break;} _eq; })) return m->vals[h];
        h = (h+1) & (m->cap-1);
    }
}

static void fmap_put_raw(int **keys, long *vals, int cap, int nvars,
                          int *e_owned, long v) {
    unsigned h = fmap_hash(e_owned, nvars, cap);
    while (keys[h]) h = (h+1) & (cap-1);
    keys[h] = e_owned; vals[h] = v;
}

/* returns 1 if newly inserted, 0 if already present */
static int fmap_put(FMap *m, const int *e, long v) {
    if (fmap_get(m, e)) return 0;
    if (m->used*2 >= m->cap) {
        int nc = m->cap*2;
        int **nk = (int**)calloc(nc, sizeof(int*));
        long *nv = (long*)calloc(nc, sizeof(long));
        for (int i = 0; i < m->cap; i++)
            if (m->keys[i])
                fmap_put_raw(nk, nv, nc, m->nvars, m->keys[i], m->vals[i]);
        free(m->keys); free(m->vals);
        m->keys = nk; m->vals = nv; m->cap = nc;
    }
    int *ec = (int*)malloc(m->nvars*sizeof(int));
    memcpy(ec, e, m->nvars*sizeof(int));
    fmap_put_raw(m->keys, m->vals, m->cap, m->nvars, ec, v);
    m->used++;
    return 1;
}

/* ------------------------------------------------------------------ */
/* Min-heap of int* exponent vectors                                   */
/* ------------------------------------------------------------------ */

typedef struct {
    int  **data;
    int    size, cap, nvars;
    GBOrder ord;
} FHeap;

static FHeap *fheap_new(int nvars, GBOrder ord) {
    FHeap *h = (FHeap*)malloc(sizeof(FHeap));
    h->cap = 64; h->size = 0; h->nvars = nvars; h->ord = ord;
    h->data = (int**)malloc(h->cap*sizeof(int*));
    return h;
}

static void fheap_free(FHeap *h) {
    for (int i = 0; i < h->size; i++) free(h->data[i]);
    free(h->data); free(h);
}

static void fheap_push(FHeap *h, int *e) {
    if (h->size == h->cap) {
        h->cap *= 2;
        h->data = (int**)realloc(h->data, h->cap*sizeof(int*));
    }
    int i = h->size++;
    h->data[i] = e;
    while (i > 0) {
        int p = (i-1)/2;
        if (gb_monom_cmp(h->data[i], h->data[p], h->nvars, h->ord) < 0) {
            int *t = h->data[i]; h->data[i] = h->data[p]; h->data[p] = t;
            i = p;
        } else break;
    }
}

static int *fheap_pop(FHeap *h) {
    int *ret = h->data[0];
    h->data[0] = h->data[--h->size];
    int i = 0;
    for (;;) {
        int l=2*i+1, r=2*i+2, s=i;
        if (l<h->size && gb_monom_cmp(h->data[l],h->data[s],h->nvars,h->ord)<0) s=l;
        if (r<h->size && gb_monom_cmp(h->data[r],h->data[s],h->nvars,h->ord)<0) s=r;
        if (s==i) break;
        int *t=h->data[i]; h->data[i]=h->data[s]; h->data[s]=t;
        i=s;
    }
    return ret;
}

/* ------------------------------------------------------------------ */
/* Standard monomials (BFS)                                            */
/* ------------------------------------------------------------------ */

static int **fglm_std_mons(Basis *B, int nvars, int *d_out) {
    /* degree bound: sum of pure-power LM degrees per variable */
    int max_td = 0;
    for (int i = 0; i < B->size; i++) {
        if (gb_poly_is_zero(B->polys[i])) continue;
        int td = 0; for(int _k=0;_k<nvars;_k++) td+=B->polys[i]->head->exp[_k];
        if (td > max_td) max_td = td;
    }
    int deg_bound = 0;
    for (int j = 0; j < nvars; j++) {
        int kj = -1;
        for (int i = 0; i < B->size; i++) {
            if (gb_poly_is_zero(B->polys[i])) continue;
            const int *lm = B->polys[i]->head->exp;
            int pure = 1;
            for (int k = 0; k < nvars; k++) if (k!=j && lm[k]>0) {pure=0;break;}
            if (pure && lm[j]>0 && (kj<0 || lm[j]<kj)) kj = lm[j];
        }
        deg_bound += (kj<0) ? max_td : kj-1;
    }
    if (deg_bound < max_td) deg_bound = max_td;

    int cap=256, d=0;
    int **stds = (int**)malloc(cap*sizeof(int*));
    FMap *vis = fmap_new(nvars);
    int qcap=256, qh=0;
    int **queue = (int**)malloc(qcap*sizeof(int*));

    int *zero = (int*)calloc(nvars, sizeof(int));
    queue[0]=zero; int qt=1;
    fmap_put(vis, zero, 1);

    while (qh < qt) {
        int *ev = queue[qh++];
        int std = 1;
        for (int i=0; i<B->size; i++) {
            if (gb_poly_is_zero(B->polys[i])) continue;
            if (gb_monom_divides(B->polys[i]->head->exp, ev, nvars)) {std=0;break;}
        }
        if (!std) { free(ev); continue; }
        if (d==cap) { cap*=2; stds=(int**)realloc(stds,cap*sizeof(int*)); }
        int *sc = (int*)malloc(nvars*sizeof(int));
        memcpy(sc, ev, nvars*sizeof(int));
        stds[d++] = sc;
        for (int j=0; j<nvars; j++) {
            int *nev = (int*)malloc(nvars*sizeof(int));
            memcpy(nev, ev, nvars*sizeof(int));
            nev[j]++;
            if (({ int _td=0; for(int _k=0;_k<nvars;_k++) _td+=nev[_k]; _td; }) > deg_bound) { free(nev); continue; }
            if (fmap_put(vis, nev, 1)) {
                if (qt==qcap) { qcap*=2; queue=(int**)realloc(queue,qcap*sizeof(int*)); }
                queue[qt++] = nev;
            } else free(nev);
        }
        free(ev);
    }
    free(queue); fmap_free(vis);
    *d_out = d;
    return stds;
}

/* ------------------------------------------------------------------ */
/* NF -> coordinate vector                                             */
/* All returned entries are gclone'd (heap).                          */
/* ------------------------------------------------------------------ */

static GEN *fglm_nf_to_vec(const Poly *nf, const FMap *idx, int d) {
    GEN *v = (GEN*)malloc((d+1)*sizeof(GEN));
    for (int k = 1; k <= d; k++) v[k] = gclone(gen_0);
    for (Term *t = nf ? nf->head : NULL; t; t = t->next) {
        long i = fmap_get(idx, t->exp);
        if (i) {
            GEN newc = gclone(gadd(v[i], t->coeff));
            gunclone(v[i]);
            v[i] = newc;
        }
    }
    return v;
}

static void fglm_vec_free(GEN *v, int d) {
    for (int k=1; k<=d; k++) gunclone(v[k]);
    free(v);
}

/* ------------------------------------------------------------------ */
/* Gauss reduction                                                     */
/* M[j] are gclone'd row vectors (arrays of gclone'd GEN entries).   */
/* Returns cf as a gclone'd array; vr is also gclone'd.               */
/* ------------------------------------------------------------------ */

static void fglm_gauss(GEN *v, GEN **M, int *pivots, int nrows, int d,
                        GEN *vr_out, GEN *cf_out)
{
    /* copy v into vr (gclone each entry) */
    GEN *vr = (GEN*)malloc((d+1)*sizeof(GEN));
    for (int k=1; k<=d; k++) vr[k] = gclone(v[k]);

    GEN *cf = (GEN*)malloc((nrows+1)*sizeof(GEN));
    for (int j=1; j<=nrows; j++) cf[j] = gclone(gen_0);

    for (int j=0; j<nrows; j++) {
        int piv = pivots[j];
        if (piv==0 || gequal0(vr[piv])) continue;
        /* c = vr[piv]  (M[j][piv] == 1 since normalized).
           Clone c before the inner loop: when k==piv, gunclone(vr[piv])
           would free the object c borrowed, making gmul(c,...) undefined. */
        GEN c = gclone(vr[piv]);
        gunclone(cf[j+1]);
        cf[j+1] = gclone(c);
        /* vr -= c * M[j] */
        for (int k=1; k<=d; k++) {
            if (gequal0(M[j][k])) continue;
            GEN newvk = gclone(gsub(vr[k], gmul(c, M[j][k])));
            gunclone(vr[k]);
            vr[k] = newvk;
        }
        gunclone(c);
    }
    *vr_out = (GEN)vr;  /* pass as opaque pointer */
    *cf_out = (GEN)cf;
}

static void fglm_gauss_free(GEN vr_opaque, GEN cf_opaque, int d, int nrows) {
    GEN *vr = (GEN*)vr_opaque;
    GEN *cf = (GEN*)cf_opaque;
    for (int k=1; k<=d; k++) gunclone(vr[k]);
    for (int j=1; j<=nrows; j++) gunclone(cf[j]);
    free(vr); free(cf);
}

/* ------------------------------------------------------------------ */
/* Build output polynomial f = x^ev - sum(cf[j]*x^mono[j])           */
/* All Term->coeff are gclone'd.                                      */
/* ------------------------------------------------------------------ */

static Poly *fglm_build(const int *ev, GEN *cf, int **monos, int nrows,
                         int nvars, GBOrder ord)
{
    Poly *f = gb_poly_new(nvars);

    /* leading term x^ev with coeff 1 */
    {
        Term *t = (Term*)malloc(sizeof(Term));
        t->coeff = gclone(gen_1);
        t->exp = (int*)malloc(nvars*sizeof(int));
        memcpy(t->exp, ev, nvars*sizeof(int));
        t->next = NULL;
        f->head = t;
    }

    for (int j=0; j<nrows; j++) {
        if (gequal0(cf[j+1])) continue;
        /* coefficient for x^monos[j] term is -cf[j+1] */
        GEN neg_c = gneg(cf[j+1]);  /* stack temp, used immediately */

        /* find insertion point */
        int *me = (int*)malloc(nvars*sizeof(int));
        memcpy(me, monos[j], nvars*sizeof(int));

        Term **cur = &f->head;
        while (*cur) {
            int cmp = gb_monom_cmp((*cur)->exp, me, nvars, ord);
            if (cmp == 0) {
                /* combine: coeff += neg_c */
                GEN newc = gclone(gadd((*cur)->coeff, neg_c));
                gunclone((*cur)->coeff);
                (*cur)->coeff = newc;
                free(me);
                if (gequal0((*cur)->coeff)) {
                    Term *dead = *cur; *cur = dead->next;
                    gunclone(dead->coeff);
                    free(dead->exp); free(dead);
                }
                goto next_j;
            } else if (cmp < 0) {
                Term *nt = (Term*)malloc(sizeof(Term));
                nt->coeff = gclone(neg_c);
                nt->exp = me;
                nt->next = *cur;
                *cur = nt;
                goto next_j;
            }
            cur = &(*cur)->next;
        }
        {
            Term *nt = (Term*)malloc(sizeof(Term));
            nt->coeff = gclone(neg_c);
            nt->exp = me;
            nt->next = NULL;
            *cur = nt;
        }
        next_j:;
    }
    return f;
}

/* Free a Poly whose Term->coeff are gclone'd */
static void fglm_poly_free(Poly *p) {
    if (!p) return;
    Term *t = p->head;
    while (t) {
        Term *nx = t->next;
        gunclone(t->coeff);
        free(t->exp);
        free(t);
        t = nx;
    }
    free(p);
}

/* Convert fglm Poly (gclone coeffs) to GP poly via vectopoly */
static GEN fglm_poly_to_gp(const Poly *p, int nvars, GEN vars_vec) {
    if (gb_poly_is_zero(p)) return gen_0;
    long n = 0;
    for (Term *t = p->head; t; t = t->next) n++;
    GEN terms = cgetg(n+1, t_VEC);
    long i = 1;
    for (Term *t = p->head; t; t = t->next) {
        GEN ev = cgetg(nvars+1, t_VEC);
        for (int k = 0; k < nvars; k++) gel(ev, k+1) = stoi(t->exp[k]);
        gel(terms, i++) = mkvec2(ev, t->coeff);
    }
    return vectopoly(terms, vars_vec);
}

/* ------------------------------------------------------------------ */
/* FGLM main entry point                                               */
/* ------------------------------------------------------------------ */

GEN
groebner_fglm(GEN G, long ord_from_code, long ord_to_code, GEN prime)
{
    pari_sp ltop = avma;

    if (typ(G) != t_VEC)
        pari_err_TYPE("groebner_fglm: G must be t_VEC", G);
    if (!prime || gequal0(prime))
        prime = gen_0;
    else if (typ(prime) != t_INT || signe(prime) <= 0)
        pari_err_TYPE("groebner_fglm: prime must be positive integer", prime);

    GBOrder ord_from = (GBOrder)ord_from_code;
    GBOrder ord_to   = (GBOrder)ord_to_code;

    GEN vars_vec = variables_vec(G);
    GEN vars_vs  = variables_vecsmall(G);
    int nvars    = (int)(lg(vars_vec) - 1);
    if (nvars == 0) return gerepilecopy(ltop, cgetg(1, t_VEC));

    /* Build internal basis — gclone all coefficients so they survive
     * the many gb_reduce() calls that follow (which grow the PARI stack). */
    Basis *B = gb_basis_new(nvars, ord_from, prime);
    for (long i = 1; i < lg(G); i++) {
        GEN tv = polytovec(gel(G, i), vars_vs);
        Poly *p = gp_to_poly(tv, nvars, ord_from, prime);
        if (!gb_poly_is_zero(p)) {
            /* gclone every coefficient so it lives on the heap */
            for (Term *t = p->head; t; t = t->next) {
                GEN c = gclone(t->coeff);
                t->coeff = c;
            }
            gb_basis_add(B, p);
        } else gb_poly_free(p);
    }

    /* Standard monomials */
    int d;
    int **std_ev = fglm_std_mons(B, nvars, &d);
    if (d == 0) { gb_basis_free(B); return gerepilecopy(ltop, cgetg(1, t_VEC)); }

    /* Index map: exp -> 1-based position in std_ev */
    FMap *std_idx = fmap_new(nvars);
    for (int i = 0; i < d; i++) fmap_put(std_idx, std_ev[i], (long)(i+1));

    /* Gauss matrix, starts empty — filled as independent monomials are found */
    GEN  **M      = (GEN**)malloc(d * sizeof(GEN*));
    int   *pivots = (int*)calloc(d, sizeof(int));
    int  **mono_ev= (int**)malloc(d * sizeof(int*));
    int    nrows  = 0;

    /* Enumerate monomials in ord_to order */
    FHeap *pq      = fheap_new(nvars, ord_to);
    FMap  *pq_seen = fmap_new(nvars);

    int cap_out = 32;
    Poly **out_p  = (Poly**)malloc(cap_out*sizeof(Poly*));
    int  **out_lm = (int**)malloc(cap_out*sizeof(int*));
    int    n_out  = 0;

    /* Seed with constant monomial 1 */
    {
        int *zero = (int*)calloc(nvars, sizeof(int));
        fmap_put(pq_seen, zero, 1);
        fheap_push(pq, zero);
    }

    while (pq->size > 0) {
        int *ev = fheap_pop(pq);

        /* skip if divisible by output LM */
        int skip = 0;
        for (int i=0; i<n_out; i++)
            if (gb_monom_divides(out_lm[i], ev, nvars)) { skip=1; break; }
        if (skip) { free(ev); continue; }

        /* compute NF(x^ev) */
        Poly *tp = gb_poly_new(nvars);
        {
            Term *t = (Term*)malloc(sizeof(Term));
            t->coeff = gclone(gen_1);
            t->exp   = (int*)malloc(nvars*sizeof(int));
            memcpy(t->exp, ev, nvars*sizeof(int));
            t->next  = NULL;
            tp->head = t;
        }
        Poly *nf = gb_reduce(tp, B);
        gunclone(tp->head->coeff); tp->head->coeff = NULL; gb_poly_free(tp);

        GEN *cv = fglm_nf_to_vec(nf, std_idx, d);
        gb_poly_free(nf);

        GEN vr_op, cf_op;
        fglm_gauss(cv, M, pivots, nrows, d, &vr_op, &cf_op);
        fglm_vec_free(cv, d);

        GEN *vr = (GEN*)vr_op;
        GEN *cf = (GEN*)cf_op;

        int piv = 0;
        for (int k=1; k<=d; k++) if (!gequal0(vr[k])) { piv=k; break; }

        if (piv == 0) {
            /* dependent: build GB element */
            Poly *f = fglm_build(ev, cf, mono_ev, nrows, nvars, ord_to);
            fglm_gauss_free(vr_op, cf_op, d, nrows);

            if (n_out == cap_out) {
                cap_out *= 2;
                out_p  = (Poly**)realloc(out_p,  cap_out*sizeof(Poly*));
                out_lm = (int**)realloc(out_lm, cap_out*sizeof(int*));
            }
            out_p[n_out]  = f;
            out_lm[n_out] = (int*)malloc(nvars*sizeof(int));
            memcpy(out_lm[n_out], ev, nvars*sizeof(int));
            n_out++;
            free(ev);
        } else {
            /* independent: store row if matrix not yet full */
            int nrows_before = nrows;
            if (nrows < d) {
                GEN *row = (GEN*)malloc((d+1)*sizeof(GEN));
                GEN pv = vr[piv];
                for (int k=1; k<=d; k++) row[k] = gclone(gdiv(vr[k], pv));
                M[nrows]       = row;
                pivots[nrows]  = piv;
                mono_ev[nrows] = (int*)malloc(nvars*sizeof(int));
                memcpy(mono_ev[nrows], ev, nvars*sizeof(int));
                nrows++;
            }
            fglm_gauss_free(vr_op, cf_op, d, nrows_before);

            /* enqueue neighbours */
            for (int i=0; i<nvars; i++) {
                int *nev = (int*)malloc(nvars*sizeof(int));
                memcpy(nev, ev, nvars*sizeof(int));
                nev[i]++;
                int skip2=0;
                for (int j=0; j<n_out; j++)
                    if (gb_monom_divides(out_lm[j], nev, nvars)) {skip2=1;break;}
                if (skip2) { free(nev); continue; }
                if (fmap_put(pq_seen, nev, 1)) fheap_push(pq, nev);
                else free(nev);
            }
            free(ev);
        }
    }

    /* Convert to GP */
    GEN result = cgetg(n_out+1, t_VEC);
    for (int i=0; i<n_out; i++)
        gel(result, i+1) = fglm_poly_to_gp(out_p[i], nvars, vars_vec);

    /* Cleanup */
    for (int i=0; i<n_out; i++) { fglm_poly_free(out_p[i]); free(out_lm[i]); }
    free(out_p); free(out_lm);
    fheap_free(pq); fmap_free(pq_seen);
    for (int i=0; i<nrows; i++) {
        for (int k=1; k<=d; k++) gunclone(M[i][k]);
        free(M[i]); free(mono_ev[i]);
    }
    free(M); free(pivots); free(mono_ev);
    fmap_free(std_idx);
    for (int i=0; i<d; i++) free(std_ev[i]);
    free(std_ev);
    gb_basis_free(B);

    return gerepilecopy(ltop, result);
}
