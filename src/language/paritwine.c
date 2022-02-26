/* Copyright (C) 2018  The PARI group.

This file is part of the PARI/GP package.

PARI/GP is free software; you can redistribute it and/or modify it under the
terms of the GNU General Public License as published by the Free Software
Foundation. It is distributed in the hope that it will be useful, but WITHOUT
ANY WARRANTY WHATSOEVER.

Check the License for details. You should have received a copy of it, along
with the package; see the file 'COPYING'. If not, write to the Free Software
Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA. */

#include "pari.h"
#include "paripriv.h"
#include "paritwine.h"

/********************************************************************/
/**                                                                **/
/**                       CONVERSIONS                              **/
/**                                                                **/
/********************************************************************/

/****************************************************************************/
/*                                                                          */
/* Functions converting between pari and mpz                                */
/*                                                                          */
/****************************************************************************/

void mpz_set_GEN (mpz_ptr z, GEN x)
   /* Sets z to x, which needs to be of type t_INT. */

{
   const long lx = lgefint (x) - 2;
   const long sign = signe (x);
   int i;

   assert (sizeof (long) == sizeof (mp_limb_t));

   if (typ (x) != t_INT)
      pari_err_TYPE ("mpz_set_GEN", x);

   if (sign == 0)
      mpz_set_ui (z, 0);
   else {
      mpz_realloc2 (z, lx * BITS_IN_LONG);
      z->_mp_size = sign * lx;
      for (i = 0; i < lx; i++)
         (z->_mp_d) [i] = *int_W (x, i);
   }
}

/****************************************************************************/

GEN mpz_get_GEN (mpz_srcptr z)
   /* Returns the GEN of type t_INT corresponding to z. */

{
   const long lz = z->_mp_size;
   const long lx = labs (lz);
   const long lx2 = lx + 2;
   int i;
   GEN x = cgeti (lx2);

   assert (sizeof (long) == sizeof (mp_limb_t));

   x [1] = evalsigne ((lz > 0 ? 1 : (lz < 0 ? -1 : 0))) | evallgefint (lx2);
   for (i = 0; i < lx; i++)
      *int_W (x, i) = (z->_mp_d) [i];

   return x;
}


/****************************************************************************/
/*                                                                          */
/* Functions converting between pari and mpq                                */
/*                                                                          */
/****************************************************************************/

void mpq_set_GEN (mpq_ptr q, GEN x)
   /* Sets q to x, which needs to be of type t_FRAC or t_INT. */

{
   if (typ (x) == t_FRAC) {
      mpz_set_GEN (&(q->_mp_num), gel (x, 1));
      mpz_set_GEN (&(q->_mp_den), gel (x, 2));
   }
   else if (typ (x) == t_INT) {
      mpz_set_GEN (&(q->_mp_num), x);
      mpz_set_GEN (&(q->_mp_den), gen_1);
   }
   else
      pari_err_TYPE ("mpq_set_GEN", x);
}

/****************************************************************************/

GEN mpq_get_GEN (mpq_srcptr q)
   /* Returns the GEN of type t_FRAC corresponding to q. */

{
   GEN x = cgetg (3, t_FRAC);

   gel (x, 1) = mpz_get_GEN (mpq_numref (q));
   gel (x, 2) = mpz_get_GEN (mpq_denref (q));

   return x;
}


/****************************************************************************/
/*                                                                          */
/* Functions converting between pari and mpfr                               */
/*                                                                          */
/****************************************************************************/

#ifdef HAVE_LIBMPFR
static void xmpn_mirrorcopy (mp_limb_t *z, mp_limb_t *x, long n)
   /* Copied from kernel/gmp/mp.c; used to revert the mantissa between
      mpfr and pari representations. */
{
  long i;
  for (i = 0; i < n; i++)
    z [i]= x [n-1-i];
}

/****************************************************************************/

void pari_mpfr_init2 (mpfr_ptr f, mpfr_prec_t prec)
   /* Works in the same way as mpfr_init2, except that the space for the
      mantissa is allocated on the pari stack. */
{
   long l;
   mp_limb_t * mant;

   assert (sizeof (long) == sizeof (mp_limb_t));

   l = nbits2nlong (mpfr_custom_get_size (prec) * 8);
   mant = (mp_limb_t *) new_chunk (l);
   mpfr_custom_init_set (f, MPFR_NAN_KIND, 0, prec, mant);
}

/****************************************************************************/

static void pari_mpfr_init_set_REAL (mpfr_ptr f, GEN x)
   /* Creates space for f on the pari stack and sets it to x, which is
      assumed to be a t_REAL.
      Unlike with the mpfr_init_set functions, the used precision is not the
      mpfr default precision, but that of x (also if x is 0). */
{
   assert (sizeof (long) == sizeof (mp_limb_t));

   if (signe (x) == 0) {
      long e = expo (x);
      mp_prec_t prec = (e > -2 ? 2 : -e);
      pari_mpfr_init2 (f, prec);
      mpfr_set_zero (f, 1);
   }
   else {
      long l = realprec (x) - 2;
      mp_limb_t * rc = (mp_limb_t *) new_chunk (l);

      xmpn_mirrorcopy (rc, (mp_limb_t *) (x+2), l);
      mpfr_custom_init_set (f, signe (x) * MPFR_REGULAR_KIND,
                           expo (x) + 1, bit_prec (x), rc);
   }
}

/****************************************************************************/

static int mpfr_set_REAL (mpfr_ptr f, GEN x, mpfr_rnd_t rnd)
   /* Sets f to x, which is assumed to be of type t_REAL. */

{
   pari_sp av = avma;
   int inex;
   mpfr_t tmp;

   /* Copy x without loss. TODO: Share mantissa of x once it need not
      be reverted any more. */
   pari_mpfr_init_set_REAL (tmp, x);
   inex = mpfr_set (f, tmp, rnd);

   avma = av;

   return (inex);
}

/****************************************************************************/

static int mpfr_set_INT (mpfr_ptr f, GEN x, mpfr_rnd_t rnd)
   /* Sets f to x, which is assumed to be of type t_INT. */

{
   int inex;
   mpz_t tmp;

   mpz_init (tmp);
   mpz_set_GEN (tmp, x);
   inex = mpfr_set_z (f, tmp, rnd);
   mpz_clear (tmp);

   return (inex);
}

/****************************************************************************/

static void pari_mpfr_init_set_INT (mpfr_ptr f, GEN x, mpfr_prec_t prec)
   /* Creates space for f of mpfr precision prec on the pari stack and sets
      it to x, which is assumed to be a t_INT. */
{
   pari_mpfr_init2 (f, prec);
   mpfr_set_INT (f, x, MPFR_RNDN);
}

/****************************************************************************/

static int mpfr_set_FRAC (mpfr_ptr f, GEN x, mpfr_rnd_t rnd)
   /* Sets f to x, which is assumed to be of type t_FRAC. */

{
   int inex;
   mpq_t tmp;

   mpq_init (tmp);
   mpq_set_GEN (tmp, x);
   inex = mpfr_set_q (f, tmp, rnd);
   mpq_clear (tmp);

   return (inex);
}

/****************************************************************************/

static void pari_mpfr_init_set_FRAC (mpfr_ptr f, GEN x, mpfr_prec_t prec)
   /* Creates space for f of mpfr precision prec on the pari stack and sets
      it to x, which is assumed to be a t_FRAC. */
{
   pari_mpfr_init2 (f, prec);
   mpfr_set_FRAC (f, x, MPFR_RNDN);
}

/****************************************************************************/

int mpfr_set_GEN (mpfr_ptr f, GEN x, mpfr_rnd_t rnd)
   /* Sets f to x. */

{
   switch (typ (x)) {
      case t_REAL:
         return mpfr_set_REAL (f, x, rnd);
      case t_INT:
         return mpfr_set_INT (f, x, rnd);
      case t_FRAC:
         return mpfr_set_FRAC (f, x, rnd);
      default:
         pari_err_TYPE ("mpfr_set_GEN", x);
         return 0;
   }
}

/****************************************************************************/

void pari_mpfr_init_set_GEN (mpfr_ptr f, GEN x, mpfr_prec_t default_prec)
   /* Creates space for f on the pari stack and sets it to x.
      If x is of type t_REAL, its own precision is used, otherwise,
      default_prec is used for f. */

{
   switch (typ (x)) {
      case t_REAL:
         pari_mpfr_init_set_REAL (f, x);
         return;
      case t_INT:
         pari_mpfr_init_set_INT (f, x, default_prec);
         return;
      case t_FRAC:
         pari_mpfr_init_set_FRAC (f, x, default_prec);
         return;
      default:
         pari_err_TYPE ("pari_mpfr_init_set_GEN", x);
   }
}

/****************************************************************************/

GEN mpfr_get_GEN (mpfr_srcptr f)
   /* returns f as a t_REAL with the minimal precision required to represent
      it */
{
   if (!mpfr_number_p (f)) {
      pari_err_OVERFLOW ("mpfr_get_GEN");
      return NULL;
   }
   else if (mpfr_zero_p (f))
      return real_0_bit (-mpfr_get_prec (f));
   else {
      long l = nbits2nlong (mpfr_get_prec (f));
      GEN r = cgetr (l + 2);
      xmpn_mirrorcopy ((mp_limb_t *) (r+2),
                       mpfr_custom_get_significand (f), l);
      setsigne (r, (mpfr_signbit (f) ? -1 : 1));
      setexpo (r, mpfr_get_exp (f) - 1);
      return r;
   }
}
#endif


/****************************************************************************/
/*                                                                          */
/* Functions converting between pari and mpc                                */
/*                                                                          */
/****************************************************************************/

#ifdef HAVE_LIBMPC
void pari_mpc_init2 (mpc_ptr c, mpfr_prec_t prec)
   /* Works in the same way as mpc_init2, except that the space for the
      mantissae is allocated on the pari stack. */
{
   pari_mpfr_init2 (mpc_realref (c), prec);
   pari_mpfr_init2 (mpc_imagref (c), prec);
}

/****************************************************************************/

void pari_mpc_init3 (mpc_ptr c, mpfr_prec_t prec_re, mpfr_prec_t prec_im)
   /* Works in the same way as mpc_init3, except that the space for the
      mantissae is allocated on the pari stack. */
{
   pari_mpfr_init2 (mpc_realref (c), prec_re);
   pari_mpfr_init2 (mpc_imagref (c), prec_im);
}

/****************************************************************************/

int mpc_set_GEN (mpc_ptr c, GEN x, mpc_rnd_t rnd)
   /* Sets c to x. */

{
   int inex_re, inex_im;

   switch (typ (x)) {
      case t_COMPLEX:
         inex_re = mpfr_set_GEN (mpc_realref (c), greal (x),
                                 MPC_RND_RE (rnd));
         inex_im = mpfr_set_GEN (mpc_imagref (c), gimag (x),
                                 MPC_RND_IM (rnd));
         break;
      case t_REAL:
      case t_INT:
      case t_FRAC:
         inex_re = mpfr_set_GEN (mpc_realref (c), x, MPC_RND_RE (rnd));
         inex_im = mpfr_set_GEN (mpc_imagref (c), gen_0, MPC_RND_IM (rnd));
         break;
      default:
         pari_err_TYPE ("mpc_set_GEN", x);
   }

   return MPC_INEX (inex_re, inex_im);
}

/****************************************************************************/

void pari_mpc_init_set_GEN (mpc_ptr c, GEN x, mpfr_prec_t default_prec)
   /* Creates space for c on the pari stack and sets it to x.
      Components of type t_REAL get their own precision, while others
      are created with default_prec. */

{
   switch (typ (x)) {
      case t_COMPLEX:
         pari_mpfr_init_set_GEN (mpc_realref (c), greal (x), default_prec);
         pari_mpfr_init_set_GEN (mpc_imagref (c), gimag (x), default_prec);
         return;
      case t_REAL:
      case t_INT:
      case t_FRAC:
         pari_mpfr_init_set_GEN (mpc_realref (c), greal (x), default_prec);
         pari_mpfr_init_set_GEN (mpc_imagref (c), gen_0, default_prec);
         return;
      default:
         pari_err_TYPE ("mpc_init_set_GEN", x);
   }
}

/****************************************************************************/

GEN mpc_get_GEN (mpc_srcptr c)
   /* returns c as a t_COMPLEX with the minimal precision required to
      represent it */
{
   GEN x = cgetg (3, t_COMPLEX);

   gel (x, 1) = mpfr_get_GEN (mpc_realref (c));
   gel (x, 2) = mpfr_get_GEN (mpc_imagref (c));

   return x;
}
#endif


/****************************************************************************/
/*                                                                          */
/* Functions converting between pari and flint                              */
/*                                                                          */
/****************************************************************************/

#ifdef HAVE_LIBFLINT
GEN
fmpz_get_GEN(const fmpz_t x)
{
    if (!COEFF_IS_MPZ(*x))
    {
        return stoi(*x);
    }
    else
    {
        GEN y;
        slong ssize, size;
        __mpz_struct * z;

        z = COEFF_TO_PTR(*x);
        ssize = z->_mp_size;
        size = FLINT_ABS(ssize);

        y = cgeti(size + 2);
        y[1] = evalsigne(ssize < 0 ? -1 : 1) + evallgefint(size + 2);
        flint_mpn_copyi(&y[2], z->_mp_d, size);

        return y;
    }
}

void
fmpz_set_GEN(fmpz_t y, const GEN x)
{
    if (typ(x) == t_INT)
    {
        slong size;

        size = lgefint(x) - 2;

        if (size == 0)
        {
            fmpz_zero(y);
        }
        else if (size == 1)
        {
            if (signe(x) < 0)
                fmpz_neg_ui(y, x[2]);
            else
                fmpz_set_ui(y, x[2]);
        }
        else
        {
            __mpz_struct * z = _fmpz_promote(y);

            if (z->_mp_alloc < size)
                mpz_realloc2(z, size * FLINT_BITS);

            flint_mpn_copyi(z->_mp_d, &x[2], size);
            z->_mp_size = (signe(x) < 0) ? -size : size;
        }
    }
    else
    {
         pari_err_TYPE ("fmpz_set_GEN", x);
    }
}

GEN
fmpq_get_GEN(const fmpq_t x)
{
    if (fmpz_is_one(fmpq_denref(x)))
    {
        return fmpz_get_GEN(fmpq_numref(x));
    }
    else
    {
        GEN y = cgetg(3, t_FRAC);

        gel(y, 1) = fmpz_get_GEN(fmpq_numref(x));
        gel(y, 2) = fmpz_get_GEN(fmpq_denref(x));
        return y;
    }
}

void
fmpq_set_GEN(fmpq_t y, const GEN x)
{
    if (typ(x) == t_INT)
    {
        fmpz_set_GEN(fmpq_numref(y), x);
        fmpz_one(fmpq_denref(y));
    }
    else if (typ(x) == t_FRAC)
    {
        fmpz_set_GEN(fmpq_numref(y), gel(x, 1));
        fmpz_set_GEN(fmpq_denref(y), gel(x, 2));
    }
    else
    {
         pari_err_TYPE ("fmpq_set_GEN", x);
    }
}
#endif


/****************************************************************************/
/*                                                                          */
/* Functions converting between pari and arb                                */
/*                                                                          */
/****************************************************************************/

#if defined(HAVE_LIBARB) || defined(HAVE_LIBFLINT_ARB)
GEN
arf_get_GEN(const arf_t x, slong prec)
{
    if (!arf_is_finite(x))
    {
        pari_err_TYPE ("arf_get_GEN", gen_0);  /* todo: throw the right error */
        return gen_0;
        /*
        if (arf_is_pos_inf(x))
            return mkoo();
        else if (arf_is_neg_inf(x))
            return mkmoo();
        else
            ...
        */
    }
    else if (arf_is_zero(x))
    {
        return gen_0;
    }
    else
    {
        GEN y;
        slong i;
        mp_srcptr xp;
        mp_size_t xn, yn;

        ARF_GET_MPN_READONLY(xp, xn, x);

        yn = (prec + FLINT_BITS - 1) / FLINT_BITS;

        y = cgetr(yn + 2);
        y[1] = evalsigne(ARF_SGNBIT(x) ? -1 : 1) | evalexpo(ARF_EXP(x) - 1);
        for (i = 0; i < FLINT_MIN(xn, yn); i++)
            y[2 + i] = xp[xn - 1 - i];
        for (i = xn; i < yn; i++)
            y[2 + i] = 0;

        return y;
    }
}

void
arf_set_GEN(arf_t y, const GEN x)
{
    if (typ(x) == t_INT)
    {
        slong size = lgefint(x) - 2;

        if (size == 0)
            arf_zero(y);
        else
            arf_set_mpn(y, (mp_srcptr) (x+2), size, signe(x) < 0);
    }
    else if (typ(x) == t_REAL)
    {
        slong expo, sgn, xn, i;
        mp_ptr yp;

        xn = lg(x) - 2;
        sgn = signe(x);
        expo = expo(x);

        while (xn > 0 && x[2 + xn - 1] == 0)
            xn--;

        if (xn == 0)
        {
            arf_zero(y);
        }
        else
        {
            ARF_GET_MPN_WRITE(yp, xn, y);

            for (i = 0; i < xn; i++)
                yp[xn - 1 - i] = x[2 + i];

            if (sgn < 0)
                ARF_NEG(y);

            fmpz_set_si(ARF_EXPREF(y), expo + 1);
        }
    }
    else
    {
         pari_err_TYPE ("arf_set_GEN", x);
    }
}

GEN
mag_get_GEN(const mag_t x)
{
    if (mag_is_zero(x))
    {
        return gen_0;
    }
    else if (mag_is_inf(x))
    {
        pari_err_TYPE ("mag_get_GEN", gen_0);  /* todo: throw the right error */
        return gen_0;
    }
    else
    {
        GEN y;
        y = cgetr(3);
        y[1] = evalsigne(1) | evalexpo(MAG_EXP(x) - 1);
        y[2] = MAG_MAN(x) << (FLINT_BITS - MAG_BITS);
        return y;
    }
}

void mag_set_GEN(mag_t y, const GEN x)
{
    arf_t t;
    arf_init(t);
    arf_set_GEN(t, x);
    arf_get_mag(y, t);
    arf_clear(t);
}

void
arb_set_GEN(arb_t y, const GEN x, slong prec)
{
    if (typ(x) == t_FRAC)
    {
        fmpq_t t;
        fmpq_init(t);
        fmpq_set_GEN(t, x);
        arb_set_fmpq(y, t, prec);
        fmpq_clear(t);
    }
    else if (typ(x) == t_VEC)
    {
        if (lg(x) != 3)
        {
            pari_err_TYPE ("arb_set_GEN", gen_0);  /* todo: throw the right error */
        }
        else
        {
            arf_set_GEN(arb_midref(y), gel(x, 1));
            mag_set_GEN(arb_radref(y), gel(x, 2));
        }
    }
    else
    {
        arf_set_GEN(arb_midref(y), x);
        mag_zero(arb_radref(y));
        arb_set_round(y, y, prec);
    }
}

GEN
arb_get_GEN_i(const arb_t x, long fl, slong prec)
{
    if (fl)
    {
      GEN y = cgetg(3, t_VEC);
      gel(y, 1) = arf_get_GEN(arb_midref(x), prec);
      gel(y, 2) = mag_get_GEN(arb_radref(x));
      return y;
    }
    else return arf_get_GEN(arb_midref(x), prec);
}

GEN
arb_get_GEN(const arb_t x, slong prec)
{
  return arb_get_GEN_i(x, 1, prec);
}

void
acb_set_GEN(acb_t y, const GEN x, slong prec)
{
    if (typ(x) == t_COMPLEX)
    {
        arb_set_GEN(acb_realref(y), gel(x, 1), prec);
        arb_set_GEN(acb_imagref(y), gel(x, 2), prec);
    }
    else if (typ(x) == t_VEC)
    {
        if (lg(x) != 3)
        {
            pari_err_TYPE ("acb_set_GEN", gen_0);  /* todo: throw the right error */
        }
        else
        {
            /* Create two variables of type t_VEC for the real and imaginary
               parts of x, and call arb_set_GEN on them. */
            pari_sp av = avma;
            GEN re, im;
            re = cgetg (3, t_VEC);
            gel (re, 1) = greal (gel (x, 1));
            gel (re, 2) = greal (gel (x, 2));
            im = cgetg (3, t_VEC);
            gel (im, 1) = gimag (gel (x, 1));
            gel (im, 2) = gimag (gel (x, 2));

            arb_set_GEN (acb_realref (y), re, prec);
            arb_set_GEN (acb_imagref (y), im, prec);

            avma = av;
        }
    }
    else
    {
        arb_zero(acb_imagref(y));
        arb_set_GEN(acb_realref(y), x, prec);
    }
}

GEN
acb_get_GEN_i(const acb_t x, long fl, slong prec)
{
    GEN z;

    if (fl)
    {
      GEN m, r;
      z = cgetg(3, t_VEC);
      gel(z, 1) = m = cgetg(3, t_COMPLEX);
      gel(z, 2) = r = cgetg(3, t_COMPLEX);

      gel(m, 1) = arf_get_GEN(arb_midref(acb_realref(x)), prec);
      gel(m, 2) = arf_get_GEN(arb_midref(acb_imagref(x)), prec);
      gel(r, 1) = mag_get_GEN(arb_radref(acb_realref(x)));
      gel(r, 2) = mag_get_GEN(arb_radref(acb_imagref(x)));
    }
    else
    {
      z = cgetg(3, t_COMPLEX);
      gel(z, 1) = arf_get_GEN(arb_midref(acb_realref(x)), prec);
      gel(z, 2) = arf_get_GEN(arb_midref(acb_imagref(x)), prec);
    }
    return z;
}

GEN
acb_get_GEN(const acb_t x, slong prec)
{
  return acb_get_GEN_i(x, 1, prec);
}

/* Macro for wrapping a function with one ACB input and one ACB output */
#define WRAP_Acb_Acb(name) \
GEN pari_acb_ ## name (GEN x, long fl, long prec)        \
{ \
    acb_t z1; \
    GEN z; \
    acb_init(z1); \
    acb_set_GEN(z1, x, prec); \
    acb_ ## name(z1, z1, prec); \
    z = acb_get_GEN_i(z1, fl, prec);                \
    acb_clear(z1); \
    return z; \
}

static void
ct(GEN x)
{ long tx = typ(x);
  if (tx != t_INT && tx != t_FRAC && tx != t_REAL && tx != t_COMPLEX)
    pari_err(e_MISC, "not a complex number in an arb function");
}

/* Same, simple version */
#define WRAP_Acb_Acb0(name) \
GEN A ## name (GEN x, long prec)        \
{ \
    acb_t z1; \
    GEN z; \
    ct(x); \
    acb_init(z1); \
    acb_set_GEN(z1, x, prec); \
    acb_ ## name(z1, z1, prec); \
    z = acb_get_GEN_i(z1, 0, prec);                \
    acb_clear(z1); \
    return z; \
}

/* Macro for wrapping a function with one ACB input and one ACB output,
   but not taking a prec argument*/
#define WRAP_Acb_Acb_noprec(name) \
  GEN pari_acb_ ## name (GEN x, long fl, long prec)        \
{ \
    acb_t z1; \
    GEN z; \
    acb_init(z1); \
    acb_set_GEN(z1, x, prec); \
    acb_ ## name(z1, z1); \
    z = acb_get_GEN_i(z1, fl, prec);                \
    acb_clear(z1); \
    return z; \
}

/* Same, simple version */
#define WRAP_Acb_Acb0_noprec(name) \
  GEN A ## name (GEN x, long prec)        \
{ \
    acb_t z1; \
    GEN z; \
    ct(x); \
    acb_init(z1); \
    acb_set_GEN(z1, x, prec); \
    acb_ ## name(z1, z1); \
    z = acb_get_GEN_i(z1, 0, prec);                \
    acb_clear(z1); \
    return z; \
}

/* Macro for wrapping a function with two ACB inputs and one ACB output */
#define WRAP_Acb_AcbAcb(name) \
GEN pari_acb_ ## name (GEN x, GEN y, long fl, long prec)        \
{ \
    acb_t z1, z2; \
    GEN z; \
    acb_init(z1); \
    acb_init(z2); \
    acb_set_GEN(z1, x, prec); \
    acb_set_GEN(z2, y, prec); \
    acb_ ## name(z1, z1, z2, prec); \
    z = acb_get_GEN_i(z1, fl, prec);                \
    acb_clear(z1); \
    acb_clear(z2); \
    return z; \
}

/* Same, simple version */
#define WRAP_Acb_AcbAcb0(name) \
GEN A ## name (GEN x, GEN y, long prec)        \
{ \
    acb_t z1, z2; \
    GEN z; \
    ct(x); ct(y); \
    acb_init(z1); \
    acb_init(z2); \
    acb_set_GEN(z1, x, prec); \
    acb_set_GEN(z2, y, prec); \
    acb_ ## name(z1, z1, z2, prec); \
    z = acb_get_GEN_i(z1, 0, prec);                \
    acb_clear(z1); \
    acb_clear(z2); \
    return z; \
}

/****************************************************************************/

/* Misc. functions. */
GEN pari_fmpz_numbpart (GEN x) \
{ \
    fmpz_t z1; \
    GEN z; \
    fmpz_init(z1); \
    fmpz_set_GEN(z1, x); \
    partitions_fmpz_fmpz(z1, z1, 0); \
    z = fmpz_get_GEN(z1); \
    fmpz_clear(z1); \
    return z; \
}

GEN pari_arb_numbpart (GEN x, long prec) \
{ \
    fmpz_t z1; \
    arb_t z2;
    GEN z; \
    fmpz_init(z1); \
    arb_init(z2);
    fmpz_set_GEN(z1, x); \
    arb_partitions_fmpz(z2, z1, prec); \
    z = arb_get_GEN(z2, prec); \
    fmpz_clear(z1); \
    arb_clear(z2);
    return z; \
}

/****************************************************************************/

GEN pari_acb_modular_eisenstein (GEN tau, long n, long fl, long prec)
{
   acb_t tau1;
   acb_ptr r;
   GEN v;
   int i;

   acb_init(tau1);
   acb_set_GEN(tau1, tau, prec);
   r = _acb_vec_init(n);

   acb_modular_eisenstein(r, tau1, n, prec);

   v = cgetg(n+1, t_VEC);
   for (i = 1; i <= n; i++)
       gel(v, i) = acb_get_GEN_i(r+i-1, fl, prec);

   acb_clear(tau1);
   _acb_vec_clear(r, n);

   return v;
}

/****************************************************************************/

GEN pari_acb_dirichlet_powsum_sieved (long n, GEN s, long fl, long prec)
{
   acb_t s1;
   acb_t r;
   GEN z;
   long e = gexpo(s);
   if (e > 0) prec += e; else e = 0;

   acb_init(s1);
   acb_init(r);
   acb_set_GEN(s1, s, prec);
   acb_dirichlet_powsum_sieved(r, s1, n, 1, prec);
   z = acb_get_GEN_i(r, fl, prec - e);
   acb_clear(s1);
   acb_clear(r);

   return z;
}

GEN pari_acb_dirichlet_powsum_smooth (long n, GEN s, long fl, long prec)
{
   acb_t s1;
   acb_t r;
   GEN z;
   long e = gexpo(s);
   if (e > 0) prec += e; else e = 0;

   acb_init(s1);
   acb_init(r);
   acb_set_GEN(s1, s, prec);
   acb_dirichlet_powsum_smooth(r, s1, n, 1, prec);
   z = acb_get_GEN_i(r, fl, prec - e);
   acb_clear(s1);
   acb_clear(r);

   return z;
}

GEN pari_acb_pow (GEN x, GEN y, long fl, long prec)
{
    acb_t z1, z2;
    GEN z;
    long e = gexpo(y);
    if (e > 0) prec += e; else e = 0;
    acb_init(z1);
    acb_init(z2);
    acb_set_GEN(z1, x, prec);
    acb_set_GEN(z2, y, prec);
    acb_log(z1, z1, prec);
    acb_mul(z1, z1, z2, prec);
    acb_exp(z1, z1, prec);
    z = acb_get_GEN_i(z1, fl, prec - e);
    acb_clear(z1);
    acb_clear(z2);
    return z;
}

/****************************************************************************/

GEN pari_acb_modular_theta (GEN z, GEN tau, long fl, long prec)
{
   acb_t t1, t2, t3, t4, z1, tau1;
   GEN v;

   acb_init(t1);
   acb_init(t2);
   acb_init(t3);
   acb_init(t4);
   acb_init(z1);
   acb_init(tau1);
   acb_set_GEN(z1, z, prec);
   acb_set_GEN(tau1, tau, prec);

   acb_modular_theta(t1, t2, t3, t4, z1, tau1, prec);

   v = cgetg(5, t_VEC);
   gel(v, 1) = acb_get_GEN_i(t1, fl, prec);
   gel(v, 2) = acb_get_GEN_i(t2, fl, prec);
   gel(v, 3) = acb_get_GEN_i(t3, fl, prec);
   gel(v, 4) = acb_get_GEN_i(t4, fl, prec);

   acb_clear(t1);
   acb_clear(t2);
   acb_clear(t3);
   acb_clear(t4);
   acb_clear(z1);
   acb_clear(tau1);

   return v;
}

/****************************************************************************/

GEN pari_acb_hypgeom_2f1(GEN a, GEN b, GEN c, GEN z, int fl, long prec)
{
  acb_t a1, b1, c1, z1, r;
  pari_sp av = avma;
  GEN res;
  long pr = nbits2prec(prec);
  a = gtofp(a, pr); b = gtofp(b, pr); c = gtofp(c, pr); z = gtofp(z, pr);
  acb_init(a1); acb_init(b1); acb_init(c1); acb_init(z1); acb_init(r);
  acb_set_GEN(a1, a, prec); acb_set_GEN(b1, b, prec);
  acb_set_GEN(c1, c, prec); acb_set_GEN(z1, z, prec);
  acb_hypgeom_2f1(r, a1, b1, c1, z1, fl, prec);
  avma = av;
  res = acb_get_GEN_i(r, 0, prec);
  acb_clear(a1); acb_clear(b1); acb_clear(c1); acb_clear(z1); acb_clear(r);
  return res;
}

/****************************************************************************/

GEN pari_acb_lambertw(GEN a, long k, long prec)
{
  acb_t a1, r;
  fmpz_t k1;
  pari_sp av = avma;
  GEN res;
  a = gtofp(a, nbits2prec(prec));
  acb_init(a1); acb_init(r); fmpz_init(k1);
  acb_set_GEN(a1, a, prec); fmpz_set_si(k1, k);
  acb_lambertw(r, a1, k1, 0, prec);
  avma = av;
  res = acb_get_GEN_i(r, 0, prec);
  acb_clear(a1); acb_clear(r);
  return res;
}

/****************************************************************************/

WRAP_Acb_AcbAcb(add)
WRAP_Acb_AcbAcb(sub)
WRAP_Acb_AcbAcb(mul)
WRAP_Acb_AcbAcb(div)
WRAP_Acb_Acb_noprec(neg)
WRAP_Acb_Acb_noprec(conj)
WRAP_Acb_Acb(exp)
WRAP_Acb_Acb(sqrt)
WRAP_Acb_Acb(cosh)
WRAP_Acb_Acb(sinh)
WRAP_Acb_Acb(log)
WRAP_Acb_Acb(atan)
WRAP_Acb_Acb(sin)
WRAP_Acb_Acb(cos)
WRAP_Acb_Acb(gamma)
WRAP_Acb_Acb(digamma)
WRAP_Acb_Acb(zeta)
WRAP_Acb_AcbAcb(hurwitz_zeta)
WRAP_Acb_Acb(modular_eta)
WRAP_Acb_Acb(modular_j)
WRAP_Acb_Acb(modular_delta)
WRAP_Acb_AcbAcb(elliptic_p)
WRAP_Acb_AcbAcb(elliptic_inv_p)
WRAP_Acb_AcbAcb(elliptic_zeta)
WRAP_Acb_AcbAcb(elliptic_sigma)

WRAP_Acb_AcbAcb0(add)
WRAP_Acb_AcbAcb0(sub)
WRAP_Acb_AcbAcb0(mul)
WRAP_Acb_AcbAcb0(div)
WRAP_Acb_Acb0_noprec(neg)
WRAP_Acb_Acb0_noprec(conj)
WRAP_Acb_Acb0(exp)
WRAP_Acb_Acb0(sqrt)
WRAP_Acb_Acb0(cosh)
WRAP_Acb_Acb0(sinh)
WRAP_Acb_Acb0(log)
WRAP_Acb_Acb0(atan)
WRAP_Acb_Acb0(sin)
WRAP_Acb_Acb0(cos)
WRAP_Acb_Acb0(gamma)
WRAP_Acb_Acb0(digamma)
WRAP_Acb_Acb0(zeta)
WRAP_Acb_AcbAcb0(hurwitz_zeta)
WRAP_Acb_Acb0(modular_eta)
WRAP_Acb_Acb0(modular_j)
WRAP_Acb_Acb0(modular_delta)
WRAP_Acb_AcbAcb0(elliptic_p)
WRAP_Acb_AcbAcb0(elliptic_inv_p)
WRAP_Acb_AcbAcb0(elliptic_zeta)
WRAP_Acb_AcbAcb0(elliptic_sigma)

GEN Apow (GEN x, GEN y, long bitprec)
{ ct(x); ct(y); return pari_acb_pow (x, y, 0, bitprec); }
GEN Apsi (GEN x, long bitprec) { ct(x); return pari_acb_digamma(x, 0, bitprec); }
GEN Aeta (GEN x, long bitprec) { ct(x); return pari_acb_modular_eta(x, 0, bitprec); }
GEN Aellj (GEN x, long bitprec) { ct(x); return pari_acb_modular_j(x, 0, bitprec); }
GEN Aellwp (GEN tau, GEN z, long bitprec)
{ ct(tau); ct(z); return pari_acb_elliptic_p(z, tau, 0, bitprec); }
GEN Aellzeta (GEN tau, GEN z, long bitprec)
{ ct(tau); ct(z); return pari_acb_elliptic_zeta(z, tau, 0, bitprec); }
GEN Aellsigma (GEN tau, GEN z, long bitprec)
{ ct(tau); ct(z); return pari_acb_elliptic_sigma(z, tau, 0, bitprec); }
GEN Aellinvwp (GEN tau, GEN z, long bitprec)
{ ct(tau); ct(z); return pari_acb_elliptic_inv_p(z, tau, 0, bitprec); }
GEN Ahypergeom2f1 (GEN a, GEN b, GEN c, GEN z, int fl, long bitprec)
{ pari_sp ltop = avma;
  ct(a); ct(b); ct(c); ct(z);
  /* hypgeom_2f1 does not work when c == a + b */
  if (!gequal(c, gadd(a, b)))
    return pari_acb_hypgeom_2f1(a, b, c, z, fl, bitprec);
  GEN tmp = pari_acb_hypgeom_2f1(gsub(c, a), b, c, gdiv(z, gsubgs(z, 1)), fl, bitprec);
  return gerepileupto(ltop, gmul(tmp, gpow(gsubsg(1,z), gneg(b), nbits2prec(bitprec))));
}
GEN Alambertw (GEN a, long k, long bitprec)
{ ct(a); return pari_acb_lambertw(a, k, bitprec); }
GEN Apowsum(long n, GEN s, long large, long bitprec)
{
  ct(s);
  if (n < 0) pari_err(e_MISC, "n < 0 in Apowsum");
  if (n == 0) return gen_0;
  s = gneg(s);
  if (large) return pari_acb_dirichlet_powsum_smooth(n, s, 0, bitprec);
  else return pari_acb_dirichlet_powsum_sieved(n, s, 0, bitprec);
}
#endif
