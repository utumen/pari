/* Copyright (C) 2020  The PARI group.

This file is part of the PARI/GP package.

PARI/GP is free software; you can redistribute it and/or modify it under the
terms of the GNU General Public License as published by the Free Software
Foundation. It is distributed in the hope that it will be useful, but WITHOUT
ANY WARRANTY WHATSOEVER.

Check the License for details. You should have received a copy of it, along
with the package; see the file 'COPYING'. If not, write to the Free Software
Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA. */

#include <gmp.h>
#include "pari.h"
#include "paripriv.h"

/********************************************************************/
/*                 Direct use of mpn_xxx programs                   */
/********************************************************************/

            /* Basic Functions add/sub/mul/div/shift */

#define LIMBS(x)  ((mp_limb_t *)((x) + 2))
#define LIMBT(x, sh) ((mp_limb_t *)((x) + 2 + sh))
#define F1GEN GEN
#define F0GEN GEN
/* An F1GEN is a t_INT [z[0], z[1], z[2], z[3],..., z[n + 2]] corresponding
   to the real number z[n+2] + [z[n+1],...,z[2]]/2^(64*n).
   z[1] is set to positive sign and lg, not lgefint and correct sign.
   An F0GEN is a t_INT [z[0], z[1], z[2], z[3],..., z[n + 1]] corresponding
   to the real number [z[n+1],...,z[2]]/2^(64*n) < 1.
   z[1] is set to positive sign and lg, not lgefint and correct sign.
   Present implementation assumes GMP kernel and 64 bit word. */

static F1GEN
cgetf1(long n)
{ GEN z = cgeti(n + 3); z[1] = evallgefint(n + 3) | evalsigne(1); return z; }

static F0GEN
cgetf0(long n)
{ GEN z = cgeti(n + 2); z[1] = evallgefint(n + 2) | evalsigne(1); return z; }

F1GEN
rcopy1fix(F1GEN x)
{ long n = lg(x) - 3; F1GEN y = cgetf1(n); long i;
  for (i = 2; i <= n + 2; i++) y[i] = x[i]; return y; }

F0GEN
rcopy0fix(F0GEN x)
{ long n = lg(x) - 2; F0GEN y = cgetf0(n); long i;
  for (i = 2; i <= n + 1; i++) y[i] = x[i]; return y; }

F0GEN
rcopy0shfix(F0GEN x, long sh)
{ long n = lg(x) - 2 - sh; F0GEN y = cgetf0(n); long i;
  for (i = 2; i <= n + 1; i++) y[i] = x[i + sh]; return y; }

F0GEN
rcopy10fix(F1GEN x)
{
  long n = lg(x) - 3; F0GEN y; long i;
  if (x[n + 2]) pari_err(e_MISC, "overflow in rcopy10fix");
  y = cgetf0(n); for (i = 2; i <= n + 1; i++) y[i] = x[i]; return y;
}

F1GEN
rcopy01fix(F0GEN x)
{
  long n = lg(x) - 2; F1GEN y = cgetf1(n); long i;
  for (i = 2; i <= n + 1; i++) y[i] = x[i]; y[n + 2] = 0; return y;
}

F1GEN
rto1fix(GEN x, mp_size_t n)
{
  F1GEN z = cgetf1(n);
  long e = expo(x), lx = lg(x), i;
  if (e < 0)
  {
    long e64 = (-e - 1) & 63L, co = (-e - 1) >> 6;
    for (i = 2; i <= n + 1 - co; i++) z[n + 3 - i - co] = i >= lx ? 0 : x[i];
    if (e64) (void)mpn_rshift(LIMBS(z), LIMBS(z), n - co, e64);
    for (i = n + 2 - co; i <= n + 2; i++) z[i] = 0;
  }
  else
  {
    if (e > 62) pari_err(e_MISC, "overflow in rto1fix");
    for (i = 2; i <= n + 1; i++) z[n + 3 - i] = i >= lx ? 0 : x[i];
    z[n + 2] = (ulong)mpn_lshift(LIMBS(z), LIMBS(z), n, e + 1);
  }
  return z;
}

F0GEN
rto0fix(GEN x, mp_size_t n)
{
  F0GEN z = cgetf0(n);
  long e = expo(x), lx = lg(x), i, e64, co;
  if (e >= 0) pari_err(e_MISC, "overflow in rto0fix");
  e64 = (-e - 1) & 63L; co = (-e - 1) >> 6;
  for (i = 2; i <= n + 1 - co; i++) z[n + 3 - i - co] = i >= lx ? 0 : x[i];
  if (e64) (void)mpn_rshift(LIMBS(z), LIMBS(z), n - co, e64);
  for (i = n + 2 - co; i <= n + 1; i++) z[i] = 0;
  return z;
}

/* Warning z[1] is destroyed. No matter since not used in fix instructions. */

GEN
fix1tor(F1GEN z)
{
  long n = lg(z) - 3; GEN x; long i;
  for (i = n + 2; i >= 2; i--) if (z[i]) break;
  if (i == 1) { z[1] = evallgefint(2) || evalsigne(0); }
  else z[1] = evallgefint(i + 1) | evalsigne(1);
  x = cgetr(z[n + 2] ? n + 3 : n + 2);
  affir(z, x); return shiftr(x, -(n << 6));
}

void
outputfix1(F1GEN z) { output(fix1tor(z)); }

void
fix1torz(GEN x, F1GEN z)
{
  long n = lg(z) - 3, i;
  if (typ(x) != t_REAL) pari_err(e_MISC, "incorrect type in fix1torz");
  for (i = n + 2; i >= 2; i--) if (z[i]) break;
  if (i == 1) { z[1] = evallgefint(2) || evalsigne(0); }
  else z[1] = evallgefint(i + 1) | evalsigne(1);
  affir(z, x); setexpo(x, expo(x) -(n << 6)); return;
}

GEN
fix0tor(F0GEN z)
{
  long n = lg(z) - 2, i; GEN x;
  for (i = n + 1; i >= 2; i--) if (z[i]) break;
  if (i == 1) { z[1] = evallgefint(2) || evalsigne(0); }
  else z[1] = evallgefint(i + 1) | evalsigne(1);
  x = cgetr(n + 2); affir(z, x); return shiftr(x, -(n << 6));
}

void
fix0torz(GEN x, F0GEN z)
{
  long n = lg(z) - 2, i;
  if (typ(x) != t_REAL) pari_err(e_MISC, "incorrect type in fix0torz");
  for (i = n + 1; i >= 2; i--) if (z[i]) break;
  if (i == 1) { z[1] = evallgefint(2) || evalsigne(0); }
  else z[1] = evallgefint(i + 1) | evalsigne(1);
  affir(z, x); setexpo(x, expo(x) -(n << 6)); return;
}


void
outputfix0(F0GEN z) { output(fix0tor(z)); }

GEN
ulongtoi(ulong x)
{
  GEN a;
  if (!x) return gen_0;
  a = cgeti(3); setsigne(a, 1); setlgefint(a, 3);
  a[2] = x;
  return a;
}

GEN
fixtovec(GEN x)
{
  GEN z;
  long n = lg(x) - 2, i;
  z = cgetg(n + 1, t_VEC);
  for (i = 2; i <= n + 1; i++)
  {
    ulong c = x[i];
    gel(z, i - 1) = ulongtoi(c);
  }
  return z;
}

F1GEN
realzero1fix(mp_size_t n)
{
  F1GEN z = cgetf1(n);
  long i; for (i = 2; i <= n + 2; i++) z[i] = 0; return z; }

F0GEN
realzero0fix(mp_size_t n)
{
  F0GEN z = cgetf0(n);
  long i; for (i = 2; i <= n + 1; i++) z[i] = 0; return z; }

F1GEN
realone1fix(mp_size_t n)
{
  F1GEN z = cgetf1(n);
  long i; for (i = 2; i <= n + 1; i++) z[i] = 0; z[n + 2] = 1; return z; }

F1GEN
add11fix(F1GEN x, F1GEN y)
{
  long n = lg(x) - 3;
  F1GEN z = cgetf1(n);
  ulong hi = (ulong)mpn_add_n(LIMBS(z), LIMBS(x), LIMBS(y), n + 1);
  if (hi) pari_err(e_MISC, "overflow in add11fix");
  return z;
}

F0GEN
add00fix(F0GEN x, F0GEN y)
{
  long n = lg(x) - 2;
  F0GEN z = cgetf0(n);
  ulong hi = (ulong)mpn_add_n(LIMBS(z), LIMBS(x), LIMBS(y), n);
  if (hi) pari_err(e_MISC, "overflow in add00fix");
  return z;
}

F1GEN
add10fix(F1GEN x, F0GEN y)
{
  long n = lg(x) - 3;
  F1GEN z = cgetf1(n);
  ulong hi = (ulong)mpn_add_n(LIMBS(z), LIMBS(x), LIMBS(y), n);
  ulong tmp = x[n + 2] + hi;
  if (tmp < hi) pari_err(e_MISC, "overflow in add10fix");
  z[n + 2] = tmp; return z;
}

F0GEN
sub00fix(F0GEN x, F0GEN y)
{
  long n = lg(x) - 2;
  F0GEN z = cgetf0(n);
  ulong hi = (ulong)mpn_sub_n(LIMBS(z), LIMBS(x), LIMBS(y), n);
  if (hi) pari_err(e_MISC, "overflow in sub00fix");
  return z;
}

F1GEN
adds1fix(F1GEN x, ulong a)
{
  long n = lg(x) - 3, i;
  F1GEN z;
  ulong tmp = x[n + 2] + a;
  if (tmp < a) pari_err(e_MISC, "overflow in adds1fix");
  z = cgetf1(n); for (i = 2; i <= n + 1; i++) z[i] = x[i];
  z[n + 2] = tmp; return z;
}

F1GEN
subs1fix(F1GEN x, ulong a)
{
  long n = lg(x) - 3, i;
  F1GEN z;
  if (a > x[n + 2]) pari_err(e_MISC, "overflow in subs1fix");
  z = cgetf1(n);
  for (i = 2; i <= n + 1; i++) z[i] = x[i];
  z[n + 2] = x[n + 2] - a; return z;
}

F0GEN
subs10fix(F1GEN x, ulong a)
{
  long n = lg(x) - 3, i;
  F0GEN z;
  if (a != x[n + 2]) pari_err(e_MISC, "overflow in subs10fix");
  z = cgetf0(n); for (i = 2; i <= n + 1; i++) z[i] = x[i]; return z;
}

F1GEN
muls1fix(F1GEN x, ulong a)
{
  long n = lg(x) - 3;
  F1GEN z = cgetf1(n);
  ulong hi = (ulong)mpn_mul_1(LIMBS(z), LIMBS(x), n + 1, (mp_limb_t)a);
  if (hi) pari_err(e_MISC, "overflow in muls1fix");
  return z;
}

F0GEN
muls0fix(F0GEN x, ulong a)
{
  long n = lg(x) - 2;
  F0GEN z = cgetf0(n);
  ulong hi = (ulong)mpn_mul_1(LIMBS(z), LIMBS(x), n, (mp_limb_t)a);
  if (hi) pari_err(e_MISC, "overflow in muls0fix");
  return z;
}

F1GEN
muls10fix(F0GEN x, ulong a)
{
  long n = lg(x) - 2;
  F1GEN z = cgetf1(n);
  ulong hi = (ulong)mpn_mul_1(LIMBS(z), LIMBS(x), n, (mp_limb_t)a);
  z[n + 2] = hi; return z;
}

void
mulsadd1fix(F1GEN z, F1GEN x, ulong a)
{
  long n = lg(x) - 3;
  ulong hi = (ulong)mpn_addmul_1(LIMBS(z), LIMBS(x), n + 1, (mp_limb_t)a);
  if (hi) pari_err(e_MISC, "overflow in mulsadd1fix");
  return;
}

void
mulsadd0fix(F0GEN z, F0GEN x, ulong a)
{
  long n = lg(x) - 2;
  ulong hi = (ulong)mpn_addmul_1(LIMBS(z), LIMBS(x), n, (mp_limb_t)a);
  if (hi) pari_err(e_MISC, "overflow in mulsadd0fix");
  return;
}

void
mulsadd10fix(F1GEN z, F0GEN x, ulong a)
{
  long n = lg(x) - 2;
  ulong hi = (ulong)mpn_addmul_1(LIMBS(z), LIMBS(x), n, (mp_limb_t)a);
  ulong tmp = z[n + 2] + hi;
  if (tmp < hi) pari_err(e_MISC, "overflow in mulsadd10fix");
  z[n + 2] = tmp; return;
}

void
mulsadd10shfix(F1GEN z, F0GEN x, ulong a, long sh)
{
  long n = lg(x) - 2 - sh;
  ulong hi = (ulong)mpn_addmul_1(LIMBS(z), LIMBT(x, sh), n, (mp_limb_t)a);
  ulong tmp = z[n + 2] + hi;
  if (tmp < hi) pari_err(e_MISC, "overflow in mulsadd10shfix");
  z[n + 2] = tmp; return;
}

F1GEN
mul11fix(F1GEN x, F1GEN y)
{
  long n = lg(x) - 3, i;
  F1GEN tmp = cgetf1(2 * n + 1), z = cgetf1(n);
  mpn_mul_n(LIMBS(tmp), LIMBS(x), LIMBS(y), n + 1);
  if (tmp[2 * n + 3]) pari_err(e_MISC, "overflow in mul11fix");
  for (i = 2; i <= n + 2; i++) z[i] = tmp[i + n];
  return z;
}

F0GEN
mul00fix(F0GEN x, F0GEN y)
{
  long n = lg(x) - 2, i;
  F0GEN tmp = cgetf0(2 * n), z = cgetf0(n);
  mpn_mul_n(LIMBS(tmp), LIMBS(x), LIMBS(y), n);
  for (i = 2; i <= n + 1; i++) z[i] = tmp[i + n]; return z;
}

F1GEN
mul10fix(F1GEN x, F0GEN y)
{
  long n = lg(x) - 3, i;
  F1GEN tmp = cgetf1(2 * n), z = cgetf1(n);
  (void)mpn_mul(LIMBS(tmp), LIMBS(x), n + 1, LIMBS(y), n);
  for (i = 2; i <= n + 2; i++) z[i] = tmp[i + n]; return z;
}

F0GEN
mul100fix(F1GEN x, F0GEN y)
{
  long n = lg(x) - 3, i;
  F1GEN tmp = cgetf1(2 * n);
  F0GEN z = cgetf0(n);
  (void)mpn_mul(LIMBS(tmp), LIMBS(x), n + 1, LIMBS(y), n);
  if (tmp[2 * n + 2]) pari_err(e_MISC, "overflow in mul100fix");
  for (i = 2; i <= n + 1; i++) z[i] = tmp[i + n]; return z;
}

F1GEN
squ11fix(F1GEN x)
{
  long n = lg(x) - 3, i;
  F1GEN tmp = cgetf1(2 * n + 1), z = cgetf1(n);
  mpn_sqr(LIMBS(tmp), LIMBS(x), n + 1);
  if (tmp[2 * n + 3]) pari_err(e_MISC, "overflow in squ11fix");
  for (i = 2; i <= n + 2; i++) z[i] = tmp[i + n];
  return z;
}

F1GEN
squ10fix(F0GEN x)
{
  long n = lg(x) - 2, i;
  F0GEN tmp = cgetf0(2 * n), z = cgetf1(n);
  mpn_sqr(LIMBS(tmp), LIMBS(x), n);
  for (i = 2; i <= n + 1; i++) z[i] = tmp[i + n]; z[n + 2] = 0; return z;
}

F0GEN
squ00fix(F0GEN x)
{
  long n = lg(x) - 2, i;
  F0GEN tmp = cgetf0(2 * n), z = cgetf0(n);
  mpn_sqr(LIMBS(tmp), LIMBS(x), n);
  for (i = 2; i <= n + 1; i++) z[i] = tmp[i + n]; return z;
}

F1GEN
divs1fix(F1GEN x, ulong a)
{
  long n = lg(x) - 3;
  F1GEN z = cgetf1(n);
  (void)mpn_divrem_1(LIMBS(z), 0, LIMBS(x), n + 1, (mp_limb_t)a);
  return z;
}

F0GEN
divs0fix(F0GEN x, ulong a)
{
  long n = lg(x) - 2;
  F0GEN z = cgetf0(n);
  (void)mpn_divrem_1(LIMBS(z), 0, LIMBS(x), n, (mp_limb_t)a);
  return z;
}

F0GEN
divs10fix(F1GEN x, ulong a)
{
  long n = lg(x) - 3;
  F1GEN z;
  if (x[n + 2] >= a) pari_err(e_MISC, "overflow in divs10fix");
  z = cgetf1(n);
  (void)mpn_divrem_1(LIMBS(z), 0, LIMBS(x), n + 1, (mp_limb_t)a);
  setlg(z, n + 2); setlgefint(z, n + 2); return z;
}

F1GEN
shiftr1fix(F1GEN x, ulong sh)
{
  long n = lg(x) - 3;
  F1GEN z = cgetf1(n);
  unsigned int sh64 = sh & 63L;
  ulong co = sh >> 6, i;
  if (sh64) (void)mpn_rshift(LIMBS(z), LIMBS(x), n + 1, sh64);
  if (co)
    for (i = 2; i <= n + 2; i++) z[i] = i <= n + 2 - co ? z[i + co] : 0;
  return z;
}

F0GEN
shiftr0fix(F0GEN x, ulong sh)
{
  long n = lg(x) - 2;
  F0GEN z = cgetf0(n);
  unsigned int sh64 = sh & 63L;
  ulong co = sh >> 6, i;
  if (sh64) (void)mpn_rshift(LIMBS(z), LIMBS(x), n, sh64);
  if (co)
    for (i = 2; i <= n + 1; i++) z[i] = i <= n + 1 - co ? z[i + co] : 0;
  return z;
}

F0GEN
shiftr10fix(F1GEN x, ulong sh)
{
  long n = lg(x) - 3;
  F1GEN z = cgetf1(n);
  unsigned int sh64 = sh & 63L;
  ulong co = sh >> 6, i;
  if (sh64) (void)mpn_rshift(LIMBS(z), LIMBS(x), n + 1, sh64);
  if (co)
    for (i = 2; i <= n + 2; i++) z[i] = i <= n + 2 - co ? z[i + co] : 0;
  if (z[n + 2]) pari_err(e_MISC, "overflow in shiftr10fix");
  setlg(z, n + 2); setlgefint(z, n + 2); return z;
}

F1GEN
shiftl1fix(F1GEN x, ulong sh)
{
  long n = lg(x) - 3;
  F1GEN z = cgetf1(n);
  unsigned int sh64 = sh & 63L;
  ulong co = sh >> 6, i, hi = 0;
  if (co)
  {
    for (i = n + 3 - co; i <= n + 2; i++)
      if (x[i]) pari_err(e_MISC, "overflow in shiftl1fix");
  }
  if (sh64) hi = (ulong)mpn_lshift(LIMBS(z), LIMBS(x), n + 1, sh64);
  if (hi) pari_err(e_MISC, "overflow in shiftl1fix");
  if (co)
  {
    for (i = n + 2 - co; i >= 2; i--) z[i + co] = z[i];
    for (i = 2; i <= co + 1; i++) z[i] = 0;
  }
  return z;
}

F0GEN
shiftl0fix(F0GEN x, ulong sh)
{
  long n = lg(x) - 2;
  F0GEN z = cgetf0(n);
  unsigned int sh64 = sh & 63L;
  ulong co = sh >> 6, i, hi = 0;
  if (co)
  {
    for (i = n + 2 - co; i <= n + 1; i++)
      if (x[i]) pari_err(e_MISC, "overflow in shiftl0fix");
  }
  if (sh64) hi = (ulong)mpn_lshift(LIMBS(z), LIMBS(x), n, sh64);
  if (hi) pari_err(e_MISC, "overflow in shiftl0fix");
  if (co)
  {
    for (i = n + 1 - co; i >= 2; i--) z[i + co] = z[i];
    for (i = 2; i <= co + 1; i++) z[i] = 0;
  }
  return z;
}

F1GEN
shiftl10fix(F0GEN x, ulong sh)
{
  long n = lg(x) - 2;
  F1GEN z = cgetf1(n);
  unsigned int sh64 = sh & 63L;
  ulong co = sh >> 6, i, hi = 0;
  if (co)
  {
    for (i = n + 3 - co; i <= n + 1; i++)
      if (x[i]) pari_err(e_MISC, "overflow in shiftl10fix");
  }
  hi = sh64 ? (ulong)mpn_lshift(LIMBS(z), LIMBS(x), n, sh64) : 0;
  z[n + 2] = hi;
  if (co)
  {
    for (i = n + 2 - co; i >= 2; i--) z[i + co] = z[i];
    for (i = 2; i <= co + 1; i++) z[i] = 0;
  }
  return z;
}

F1GEN
div11fix(F1GEN x, F1GEN y)
{
  long n = lg(x) - 3, i, j = 0;
  F1GEN NUM, QUO, REM;
  for (i = n + 2; i >= 2; i--) if (y[i]) { j = i; break; }
  if (!j) pari_err(e_MISC, "division by zero in div11fix");
  for (i = n + 2; i >= j + 2; i--)
    if (x[i]) pari_err(e_MISC, "overflow in div11fix");
  if (j < n + 2 && x[j + 1] >= y[j]) pari_err(e_MISC, "overflow in div11fix");
  NUM = cgetf1(n + j - 2);
  for (i = 2; i <= n + 1; i++) NUM[i] = 0;
  for (i = n + 2; i <= n + j; i++) NUM[i] = x[i - n];
  QUO = cgetf1(n + 1); QUO[n + 3] = 0; REM = cgetf1(j - 2);
  mpn_tdiv_qr(LIMBS(QUO), LIMBS(REM), 0, LIMBS(NUM), n + j - 1, LIMBS(y), j - 1);
  if (QUO[n + 3]) pari_err(e_MISC, "bug in div11fix");
  setlg(QUO, n + 3); setlgefint(QUO, n + 3); return QUO;
}

F0GEN
div01fix(F0GEN x, F1GEN y)
{
  long n = lg(y) - 3, i, j = 0;
  F1GEN NUM, REM;
  F0GEN QUO;
  for (i = n + 2; i >= 2; i--) if (y[i]) { j = i; break; }
  if (!j) pari_err(e_MISC, "division by zero in div01fix");
  for (i = n + 1; i >= j + 2; i--)
    if (x[i]) pari_err(e_MISC, "overflow in div01fix");
  if (j <= n && x[j + 1] >= y[j]) pari_err(e_MISC, "overflow in div01fix");
  NUM = cgetf0(n + j - 2);
  for (i = 2; i <= n + 1; i++) NUM[i] = 0;
  for (i = n + 2; i <= n + j - 1; i++) NUM[i] = x[i - n];
  QUO = cgetf0(n + 1); QUO[n + 2] = 0; REM = cgetf1(j - 2);
  mpn_tdiv_qr(LIMBS(QUO), LIMBS(REM), 0, LIMBS(NUM), n + j - 2, LIMBS(y), j - 1);
  if (QUO[n + 2]) pari_err(e_MISC, "bug in div01fix");
  setlg(QUO, n + 2); setlgefint(QUO, n + 2); return QUO;
}

F1GEN
sqrt11fix(F1GEN x)
{
  long n = lg(x) - 3, i, j = 0;
  F0GEN z, RES = cgetf1(n);
  for (i = n + 2; i >= 2; i--) if (x[i]) { j = i; break; }
  if (!j) return realzero0fix(n + 1);
  z = cgetf1(n + j - 1);
  for (i = j; i >= 2; i--) z[n + i] = x[i];
  for (i = 2; i <= n + 1; i++) z[i] = 0;
  (void)mpn_sqrtrem(LIMBS(RES), NULL, LIMBS(z), n + j - 1);
  for (i = ((n + j) >> 1) + 2; i <= n + 2; i++) RES[i] = 0;
  return RES;
}

F0GEN
sqrt00fix(F0GEN x)
{
  long n = lg(x) - 2, i, j = 0;
  F0GEN z, RES = cgetf0(n);
  for (i = n + 1; i >= 2; i--) if (x[i]) { j = i; break; }
  if (!j) return realzero0fix(n);
  z = cgetf0(n + j - 1);
  for (i = j; i >= 2; i--) z[n + i] = x[i];
  for (i = 2; i <= n + 1; i++) z[i] = 0;
  (void)mpn_sqrtrem(LIMBS(RES), NULL, LIMBS(z), n + j - 1);
  for (i = ((n + j) >> 1) + 2; i <= n + 1; i++) RES[i] = 0;
  return RES;
}

/****************************************************************/
/*                           Atanh / Log                        */
/****************************************************************/

/* lim = 300 */

GEN
makeatanhtabs(long lim)
{
  pari_sp ltop = avma;
  F0GEN VK = cgetf0(lim);
  F0GEN UK = cgetf0(lim);
  GEN T, TNEW;
  long k, k0, j;
  ulong t;
  k = 0;
  while(k < lim)
  {
    k0 = k; T = utoipos(2 * k + 1);
    while(k < lim)
    {
      k++; TNEW = glcm(T, utoipos(2 * k + 1));
      if (lgefint(TNEW) == 3) T = TNEW; else break;
    }
    t = T[2];
    for (j = k0; j < k; j++)
    { VK[j + 2] = t; UK[j + 2] = t / (2 * j + 1); }
  }
  return gerepilecopy(ltop, mkvec2(UK, VK));
}

/* 0 <= X <= 2^(-4), n limbs */
F0GEN
atanhalgo1(F0GEN X, ulong N, GEN TABSUKVK)
{
  long n = lg(X) - 2, i, k;
  GEN UK = gel(TABSUKVK, 1), VK = gel(TABSUKVK, 2);
  ulong m = (long)ceil(sqrt((double)N) / 2) << 1;
  GEN T = cgetg(m + 1, t_VEC);
  F0GEN z, S, RES;
  gel(T, 1) = squ00fix(X); gel(T, 2) = squ00fix(gel(T, 1));
  for (k = 4; k <= m; k += 2)
  {
    F0GEN tmp = gel(T, k / 2);
    gel(T, k - 1) = mul00fix(tmp, gel(T, k / 2 - 1));
    gel(T, k) = squ00fix(tmp);
  }
  S = realzero0fix(n + 1); /* n + 1 limbs */
  for (k = N - 1; k >= 0; k--)
  {
    if (VK[k + 2] != VK[k + 3] && k < N - 1)
    {
      z = cgetf0(n + 2);
      z[n + 3] = (ulong)mpn_mul_1(LIMBS(z), LIMBS(S), n + 1, (mp_limb_t)VK[k + 2]);
      (void)mpn_divrem_1(LIMBS(z), 0, LIMBS(z), n + 2, (mp_limb_t)VK[k + 3]);
      for (i = 2; i <= n + 2; i++) S[i] = z[i];
    }
    if (k % m == 0)
    {
      S[n + 2] += UK[k + 2];
      if (k)
      {
        F0GEN z = cgetf0(2 * n + 1);
        (void)mpn_mul(LIMBS(z), LIMBS(S), n + 1, LIMBS(gel(T, m)), n);
        for (i = 2; i <= n + 2; i++) S[i] = z[i + n];
      }
    }
    else
    {
      ulong hi =(ulong)mpn_addmul_1(LIMBS(S), LIMBS(gel(T, k % m)), n, (mp_limb_t)UK[k + 2]);
      S[n + 2] += hi;
    }
  }
  (void)mpn_divrem_1(LIMBS(S), 0, LIMBS(S), n + 1, (mp_limb_t)VK[2]);
  z = cgetf0(2 * n + 1);
  (void)mpn_mul(LIMBS(z), LIMBS(S), n + 1, LIMBS(X), n);
  RES = cgetf0(n);
  for (i = 2; i <= n + 1; i++) RES[i] = z[i + n];
  return RES;
}

F0GEN
atanh0fix(F0GEN x, GEN TABSUKVK)
{
  long n = lg(x) - 2, i, j = 0, bit = n << 6, w, r, e, N;
  F1GEN X2, Y;
  for (i = n + 1; i >= 2; i--) if (x[i]) { j = i; break; }
  if (!j) return realzero0fix(n);
  e = -(((n + 1 - j) << 6) + (bfffo(x[j]) + 1));
  if (e < -bit / 2 - 2) return x;
  w = bit - e + 4;
  if (w > 4608) pari_err_IMPL("high precision atanh");
  r = -e;
  N = (w + r - 1) / (r << 1);
  switch (N)
  {
    case 0: Y = realzero0fix(n); break;
    case 1: Y = x; break;
    case 2: X2 = squ10fix(x);
      (void)mpn_divrem_1(LIMBS(X2), 0, LIMBS(X2), n, 3);
      X2[n + 2] = 1; Y = mul100fix(X2, x); break;
    case 3: X2 = squ00fix(x);
      Y = muls10fix(X2, 3); Y[n + 2] += 5;
      Y = mul10fix(Y, X2); Y[n + 2] += 15;
      Y = mul100fix(Y, x);
      (void)mpn_divrem_1(LIMBS(Y), 0, LIMBS(Y), n, 15);
      setlg(Y, n + 2); setlgefint(Y, n+2); break;
    default: Y = atanhalgo1(x, N, TABSUKVK); break;
  }
  return Y;
}

GEN
makelogtabs()
{
  pari_sp ltop = avma;
  mp_size_t n = 72;
  F0GEN L2 = rto0fix(glog(gen_2, n + 2), n);
  const ulong r1 = 7, er1 = 1 << r1, r3 = 14, er3 = 1 << r3;
  GEN tab1 = cgetg(er1, t_VEC), tab2 = cgetg(er1, t_VEC);
  GEN tab3 = makeatanhtabs(300);
  long i;
  for (i = 1; i < er1; i++)
  {
    gel(tab1, i) = rto0fix(glog(sstoQ(er1 + i, er1), n + 2), n);
    gel(tab2, i) = rto0fix(glog(sstoQ(er3 + i, er3), n + 2), n);
  }
  return gerepilecopy(ltop, mkvec4(L2, tab1, tab2, tab3));
}

F1GEN
log1fix(GEN x, mp_size_t n, GEN TABSLOG, long *ptsgn)
{
  F1GEN S, X, Y, Z;
  F0GEN L2 = gel(TABSLOG, 1);
  GEN tab1 = gel(TABSLOG, 2), tab2 = gel(TABSLOG, 3), TABSUKVK = gel(TABSLOG, 4);
  F1GEN RES;
  long e, sgn = 1, sh = 72 - n;
  const ulong r1 = 7, er1 = 1 << r1, r3 = 14, er3 = 1 << r3;
  ulong i;
  if (gsigne(x) <= 0) pari_err(e_MISC, "x <= 0 in logrfix");
  x = gtofp(x, n + 3); e = expo(x);
  if (e < 0) { x = invr(x); sgn = -1; e = expo(x); }
  if (e) x = shiftr(x, -e);
  S = NULL; *ptsgn = sgn;
  X = rto1fix(x, n); X[n + 2] = 0; Y = cgetf0(n);
  i = (ulong)mpn_lshift(LIMBS(Y), LIMBS(X), n, r1);
  if (i)
  {
    S = rcopy0shfix(gel(tab1, i), sh);
    (void)mpn_divrem_1(LIMBS(X), 0, LIMBS(Y), n, (mp_limb_t)(er1 + i));
  }
  i = (ulong)mpn_lshift(LIMBS(Y), LIMBS(X), n, r3);
  if (i)
  {
    F0GEN tmp = gel(tab2, i);
    if (S) (void)mpn_add_n(LIMBS(S), LIMBS(S), LIMBT(tmp, sh), n);
    else S = rcopy0shfix(tmp, sh);
    (void)mpn_divrem_1(LIMBS(X), 0, LIMBS(Y), n, (mp_limb_t)(er3 + i));
  }
  Y = rcopy1fix(X); Y[n + 2] = 2;
  Y = div01fix(X, Y);
  Z = atanh0fix(Y, TABSUKVK);
  (void)mpn_lshift(LIMBS(Z), LIMBS(Z), n, 1);
  if (S) (void)mpn_add_n(LIMBS(S), LIMBS(S), LIMBS(Z), n);
  else S = Z;
  RES = rcopy01fix(S);
  if (e) mulsadd10shfix(RES, L2, e, sh);
  return RES;
}

GEN
logrfix(GEN x, GEN TABS, long prec)
{
  pari_sp av;
  GEN RES = cgetr(prec);
  long sgn;
  F1GEN z;
  av = avma; z = log1fix(x, prec - 2, TABS, &sgn);
  fix1torz(RES, z);
  if (sgn < 0) setsigne(RES, -1);
  avma = av; return RES;
}

/****************************************************************/
/*                         Exp / Sin / Cos                      */
/****************************************************************/

GEN
makeexpuvtabs(long lim)
{
  pari_sp ltop = avma;
  F0GEN VK = cgetf0(lim);
  F0GEN UK = cgetf0(lim);
  GEN T, TNEW;
  long k, k0, j;
  ulong t, u;
  k = 1;
  while(k < lim)
  {
    k0 = k; T = utoipos(k);
    while(k < lim)
    {
      k++; TNEW = mulsi(k, T);
      if (lgefint(TNEW) == 3) T = TNEW; else break;
    }
    t = T[2]; u = t;
    for (j = k0; j < k; j++)
    { VK[j + 2] = t; u /= j; UK[j + 2] = u; }
  }
  VK[2] = VK[3]; UK[2] = VK[2];
  return gerepilecopy(ltop, mkvec2(UK, VK));
}

GEN
makeexptabs(mp_size_t n)
{
  pari_sp ltop = avma;
  GEN L2R = glog(gen_2, n + 2);
  const ulong r1 = 8, er1 = 1 << r1, lim = (ulong)(0.694*(1 << r1));
  GEN tab1 = cgetg(lim + 1, t_VEC);
  GEN tab3 = makeexpuvtabs(300), tab2 = gen_0;
  long i;
  for (i = 1; i <= lim; i++)
    gel(tab1, i) = rto1fix(gexp(sstoQ(i, er1), n + 2), n);
  if (n > 8)
  {
    const ulong r3 = 16, er3 = 1 << r3;
    tab2 = cgetg(er1, t_VEC);
    for (i = 1; i < er1; i++)
      gel(tab2, i) = rto1fix(gexp(sstoQ(i, er3), n + 2), n);
  }
  return gerepilecopy(ltop, mkvec4(L2R, tab1, tab2, tab3));
}

F1GEN
expalgo1(F0GEN X, ulong N, GEN TABSUKVK)
{
  long n = lg(X) - 2, i, k;
  GEN UK = gel(TABSUKVK, 1), VK = gel(TABSUKVK, 2);
  ulong m = (long)ceil(sqrt((double)N) / 2) << 1;
  GEN T = cgetg(m + 1, t_VEC);
  F1GEN S;
  gel(T, 1) = X; gel(T, 2) = squ00fix(gel(T, 1));
  for (k = 4; k <= m; k += 2)
  {
    F0GEN tmp = gel(T, k / 2);
    gel(T, k - 1) = mul00fix(tmp, gel(T, k / 2 - 1));
    gel(T, k) = squ00fix(tmp);
  }
  S = realzero0fix(n + 1); /* n + 1 limbs */
  for (k = N - 1; k >= 0; k--)
  {
    if (VK[k + 2] != VK[k + 3] && k < N - 1)
      (void)mpn_divrem_1(LIMBS(S), 0, LIMBS(S), n + 1, (mp_limb_t)VK[k + 3]);
    if (k % m == 0)
    {
      S[n + 2] += UK[k + 2];
      if (k)
      {
        F0GEN z = cgetf0(2 * n + 1);
        (void)mpn_mul(LIMBS(z), LIMBS(S), n + 1, LIMBS(gel(T, m)), n);
        for (i = 2; i <= n + 2; i++) S[i] = z[i + n];
      }
    }
    else
    {
      ulong hi =(ulong)mpn_addmul_1(LIMBS(S), LIMBS(gel(T, k % m)), n, (mp_limb_t)UK[k + 2]);
      S[n + 2] += hi;
    }
  }
  (void)mpn_divrem_1(LIMBS(S), 0, LIMBS(S), n + 1, (mp_limb_t)VK[2]);
  return S;
}

long
getNexp(long r, long w)
{
  long N;
  double r1 = r - 1 / M_LN2;
  N = (long)(w / r1);
  if (N > 1) N = (long)(w / (r1 + log2((double)N + 1)));
  while (N * (r1 + log2((double)N + 1)) < w) N++;
  return N;
}

F1GEN
exp1fix(F0GEN x, GEN TABSUKVK)
{
  long n = lg(x) - 2, i, j = 0, bit = n << 6, w, r, e, N;
  F1GEN Y;
  for (i = n + 1; i >= 2; i--) if (x[i]) { j = i; break; }
  if (!j) return realone1fix(n);
  e = -(((n + 1 - j) << 6) + (bfffo(x[j]) + 1));
  w = bit - e + 4;
  if (w > 4608) pari_err_IMPL("high precision exp");
  r = -e;
  N = getNexp(r, w);
  switch (N)
  {
    case 1: Y = realzero1fix(n); break;
    case 2: Y = rcopy01fix(x); Y[n + 2] = 1; break;
    case 3: Y = squ10fix(x);
      mpn_rshift(LIMBS(Y), LIMBS(Y), n, 1);
      mpn_add_n(LIMBS(Y), LIMBS(Y), LIMBS(x), n);
      Y[n + 2] = 1; break;
    default: Y = expalgo1(x, N, TABSUKVK); break;
  }
  return Y;
}

F1GEN
exp2fix(GEN x, mp_size_t n, GEN TABSEXP, long *ptm)
{
  F1GEN Z, X;
  GEN L2R = gel(TABSEXP, 1), tab1 = gel(TABSEXP, 2), tab2 = gen_0;
  GEN TABSUKVK = gel(TABSEXP, 4), y, z;
  const ulong r1 = 8;
  ulong i1, i2 = 0, tmp;
  long m;
  if (gequal0(x)) { *ptm = 0; return realone1fix(n); }
  m = (long)floor(gtodouble(x) / LOG2);
  y = m ? gsub(x, mulsr(m, L2R)) : gtofp(x, n + 2);
  if (signe(y) < 0) { m--; y = addrr(L2R, y); }
  z = subrr(y, L2R); if (signe(z) >= 0) { m++; y = z; }
  *ptm = m;
  X = rto0fix(y, n); tmp = X[n + 1];
  X[n + 1] = tmp & ((1L << (64 - r1)) - 1); i1 = tmp >> (64 - r1);
  if (n > 8)
  {
    const ulong r3 = 16;
    tab2 = gel(TABSEXP, 3); tmp = X[n + 1];
    if (tmp)
    { X[n + 1] = tmp & ((1L << (64 - r3)) - 1); i2 = tmp >> (64 - r3); }
  }
  Z = exp1fix(X, TABSUKVK);
  if (i1) Z = mul11fix(Z, gel(tab1, i1));
  if (i2) Z = mul11fix(Z, gel(tab2, i2));
  return Z;
}

GEN
exprfix(GEN x, GEN TABSEXP, long prec)
{
  pari_sp av;
  GEN RES = cgetr(prec);
  long m;
  F1GEN z;
  av = avma; z = exp2fix(x, prec - 2, TABSEXP, &m);
  fix1torz(RES, z);
  setexpo(RES, expo(RES) + m);
  avma = av; return RES;
}

/****************************************************************/

GEN
makesincostabs(mp_size_t n)
{
  pari_sp ltop = avma;
  GEN PIS4 = Pi2n(-2, n + 2);
  const ulong r1 = 8, er1 = 1 << r1, lim = (ulong)(0.786*(1 << r1));
  GEN tabs1 = cgetg(lim + 1, t_VEC), s, c;
  GEN tabc1 = cgetg(lim + 1, t_VEC);
  GEN tab3 = makeexpuvtabs(300), tabs2 = gen_0, tabc2 = gen_0;
  long i;
  for (i = 1; i <= lim; i++)
  {
    gsincos(sstoQ(i, er1), &s, &c, n + 2);
    gel(tabs1, i) = rto0fix(s, n); gel(tabc1, i) = rto0fix(c, n);
  }
  if (n > 8)
  {
    const ulong r3 = 16, er3 = 1 << r3;
    tabs2 = cgetg(er1, t_VEC); tabc2 = cgetg(er1, t_VEC);
    for (i = 1; i < er1; i++)
    {
      gsincos(sstoQ(i, er3), &s, &c, n + 2);
      gel(tabs2, i) = rto0fix(s, n); gel(tabc2, i) = rto0fix(c, n);
    }
  }
  return gerepilecopy(ltop, mkvec4(PIS4, mkvec2(tabs1, tabc1), mkvec2(tabs2, tabc2), tab3));
}

GEN
sincosalgo1(F0GEN X, ulong N, GEN TABSUKVK)
{
  long n = lg(X) - 2, i, k;
  GEN UK = gel(TABSUKVK, 1), VK = gel(TABSUKVK, 2);
  ulong m = (long)ceil(sqrt((double)N) / 2) << 1;
  GEN T = cgetg(m + 1, t_VEC);
  F0GEN S, C;
  gel(T, 1) = squ00fix(X); gel(T, 2) = squ00fix(gel(T, 1));
  for (k = 4; k <= m; k += 2)
  {
    F0GEN tmp = gel(T, k / 2);
    gel(T, k - 1) = mul00fix(tmp, gel(T, k / 2 - 1));
    gel(T, k) = squ00fix(tmp);
  }
  S = realzero0fix(n + 1); /* n + 1 limbs */
  C = realzero0fix(n + 1); /* n + 1 limbs */
  for (k = N - 1; k >= 0; k--)
  {
    long k2 = k >> 1; ulong v = VK[k + 3];
    if (VK[k + 2] != v && k < N - 1)
    {
      S[n + 2] += v; C[n + 2] += v;
      (void)mpn_divrem_1(LIMBS(S), 0, LIMBS(S), n + 1, (mp_limb_t)v);
      (void)mpn_divrem_1(LIMBS(C), 0, LIMBS(C), n + 1, (mp_limb_t)v);
      S[n + 2]--; C[n + 2]--;
    }
    if (k2 % m == 0)
    {
      switch (k&3L)
      {
        case 0: C[n + 2] += UK[k + 2]; break;
        case 1: S[n + 2] += UK[k + 2]; break;
        case 2: C[n + 2] -= UK[k + 2]; break;
        case 3: S[n + 2] -= UK[k + 2]; break;
      }
      if (k2)
      {
        F0GEN z = cgetf0(2 * n + 1);
        if (odd(k))
        {
          (void)mpn_mul(LIMBS(z), LIMBS(S), n + 1, LIMBS(gel(T, m)), n);
          for (i = 2; i <= n + 2; i++) S[i] = z[i + n];
        }
        else
        {
          (void)mpn_mul(LIMBS(z), LIMBS(C), n + 1, LIMBS(gel(T, m)), n);
          for (i = 2; i <= n + 2; i++) C[i] = z[i + n];
        }
      }
    }
    else
    {
      ulong hi;
      mp_limb_t u = (mp_limb_t)UK[k + 2];
      F0GEN tmp = gel(T, k2 % m);
      switch (k & 3L)
      {
        case 0: hi =(ulong)mpn_addmul_1(LIMBS(C), LIMBS(tmp), n, u);
          C[n + 2] += hi; break;
        case 1: hi =(ulong)mpn_addmul_1(LIMBS(S), LIMBS(tmp), n, u);
          S[n + 2] += hi; break;
        case 2: hi =(ulong)mpn_submul_1(LIMBS(C), LIMBS(tmp), n, u);
          C[n + 2] -= hi; break;
        case 3: hi =(ulong)mpn_submul_1(LIMBS(S), LIMBS(tmp), n, u);
          S[n + 2] -= hi; break;
      }
    }
  }
  (void)mpn_divrem_1(LIMBS(S), 0, LIMBS(S), n + 1, (mp_limb_t)VK[3]);
  (void)mpn_divrem_1(LIMBS(C), 0, LIMBS(C), n + 1, (mp_limb_t)VK[2]);
  if (C[n + 2]) C = gen_1;
  else { setlg(C, n + 2); C[1] = evallgefint(n + 2) | evalsigne(1); }
  return mkvec2(mul100fix(S, X), C);
}

GEN
sincos1fix(F0GEN x, GEN TABSUKVK)
{
  long n = lg(x) - 2, i, j = 0, bit = n << 6, w, r, e, N;
  GEN Y = gen_0;
  F0GEN z;
  for (i = n + 1; i >= 2; i--) if (x[i]) { j = i; break; }
  if (!j) return mkvec2(realzero0fix(n), gen_1);
  e = -(((n + 1 - j) << 6) + (bfffo(x[j]) + 1));
  w = bit - e + 4;
  if (w > 4608) pari_err_IMPL("high precision sincos");
  r = -e;
  if (r >= bit + 4) N = 1;
  else if (2 * r >= bit + 4) N = 2;
  else if (3 * r >= bit + 4) N = 3;
  else N = getNexp(r, w);
  switch (N)
  {
    case 1: Y = mkvec2(realzero0fix(n), gen_1); break;
    case 2: Y = mkvec2(rcopy0fix(x), gen_1); break;
    case 3: z = squ00fix(x); mpn_rshift(LIMBS(z), LIMBS(z), n, 1);
      mpn_sub_n(LIMBS(z), LIMBS(realzero0fix(n)), LIMBS(z), n);
      Y = mkvec2(rcopy0fix(x), z); break;
    default: Y = sincosalgo1(x, N, TABSUKVK); break;
  }
  return Y;
}

static F0GEN
mymul00fix(F0GEN x, F0GEN y)
{ return x == gen_1 ? y : mul00fix(x, y); }

GEN
sincos2fix(GEN x, mp_size_t n, GEN TABSSINCOS, long *ptm)
{
  F1GEN Z, X;
  GEN PIS4 = gel(TABSSINCOS, 1), tabsc1 = gel(TABSSINCOS, 2), tabsc2 = gen_0;
  GEN TABSUKVK = gel(TABSSINCOS, 4), y, z;
  F0GEN tmps, tmpc;
  const ulong r1 = 8;
  ulong i1, i2 = 0, tmp;
  long m;
  if (gequal0(x)) { *ptm = 0; return mkvec2(realzero0fix(n), gen_1); }
  if (gexpo(x) < 32)
  {
    m = (long)floor(gtodouble(x) / (M_PI / 4.));
    y = m ? gsub(x, mulsr(m, PIS4)) : gtofp(x, n + 2);
  }
  else
  {
    GEN GPIS4 = Pi2n(-2, n + 1), gm = floorr(gdiv(x, GPIS4));
    y = gsub(x, mulir(gm, GPIS4)); m = Mod8(gm);
  }
  if (signe(y) < 0) { m--; y = addrr(PIS4, y); }
  z = subrr(y, PIS4); if (signe(z) >= 0) { m++; y = z; }
  *ptm = m & 7L;
  if (odd(m)) y = subrr(PIS4, y);
  X = rto0fix(y, n); tmp = X[n + 1];
  X[n + 1] = tmp & ((1L << (64 - r1)) - 1); i1 = tmp >> (64 - r1);
  if (n > 8)
  {
    const ulong r3 = 16;
    tabsc2 = gel(TABSSINCOS, 3); tmp = X[n + 1];
    if (tmp)
    { X[n + 1] = tmp & ((1L << (64 - r3)) - 1); i2 = tmp >> (64 - r3); }
  }
  Z = sincos1fix(X, TABSUKVK);
  if (i1)
  {
    tmps = add00fix(mul00fix(gel(Z, 1), gmael(tabsc1, 2, i1)),
                    mymul00fix(gel(Z, 2), gmael(tabsc1, 1, i1)));
    tmpc = sub00fix(mymul00fix(gel(Z, 2), gmael(tabsc1, 2, i1)),
                    mul00fix(gel(Z, 1), gmael(tabsc1, 1, i1)));
    Z = mkvec2(tmps, tmpc);
  }
  if (i2)
  {
    tmps = add00fix(mul00fix(gel(Z, 1), gmael(tabsc2, 2, i2)),
                    mymul00fix(gel(Z, 2), gmael(tabsc2, 1, i2)));
    tmpc = sub00fix(mymul00fix(gel(Z, 2), gmael(tabsc2, 2, i2)),
                    mul00fix(gel(Z, 1), gmael(tabsc2, 1, i2)));
    Z = mkvec2(tmps, tmpc);
  }
  return Z;
}

GEN
sincosrfix(GEN x, GEN TABSSINCOS, long prec)
{
  pari_sp ltop = avma;
  GEN SRES, CRES;
  long m;
  GEN z;
  z = sincos2fix(x, prec - 2, TABSSINCOS, &m);
  SRES = fix0tor(gel(z, 1));
  CRES = gel(z, 2) == gen_1 ? real_1(prec) : fix0tor(gel(z, 2));
  switch (m)
  {
    case 0: z = mkvec2(SRES, CRES); break;
    case 1: z = mkvec2(CRES, SRES); break;
    case 2: z = mkvec2(CRES, negr(SRES)); break;
    case 3: z = mkvec2(SRES, negr(CRES)); break;
    case 4: z = mkvec2(negr(SRES), negr(CRES)); break;
    case 5: z = mkvec2(negr(CRES), negr(SRES)); break;
    case 6: z = mkvec2(negr(CRES), SRES); break;
    case 7: z = mkvec2(negr(SRES), CRES); break;
  }
  return gerepilecopy(ltop, z);
}

/*************************** Sinh **************************/

/* For now only small arguments */

GEN
sinhalgo1(F0GEN X, ulong N, GEN TABSUKVK)
{
  long n = lg(X) - 2, i, k;
  GEN UK = gel(TABSUKVK, 1), VK = gel(TABSUKVK, 2);
  ulong m = (long)ceil(sqrt((double)N) / 2) << 1;
  GEN T = cgetg(m + 1, t_VEC);
  F0GEN S;
  gel(T, 1) = squ00fix(X); gel(T, 2) = squ00fix(gel(T, 1));
  for (k = 4; k <= m; k += 2)
  {
    F0GEN tmp = gel(T, k / 2);
    gel(T, k - 1) = mul00fix(tmp, gel(T, k / 2 - 1));
    gel(T, k) = squ00fix(tmp);
  }
  S = realzero0fix(n + 1); /* n + 1 limbs */
  for (k = N - 1; k >= 0; k--)
  {
    long k2 = k >> 1; ulong v = VK[k + 3];
    if (VK[k + 2] != v && k < N - 1)
    {
      S[n + 2] += v;
      (void)mpn_divrem_1(LIMBS(S), 0, LIMBS(S), n + 1, (mp_limb_t)v);
      S[n + 2]--;
    }
    if (odd(k))
    {
      if (k2 % m == 0)
      {
        S[n + 2] += UK[k + 2];
        if (k2)
        {
          F0GEN z = cgetf0(2 * n + 1);
          (void)mpn_mul(LIMBS(z), LIMBS(S), n + 1, LIMBS(gel(T, m)), n);
          for (i = 2; i <= n + 2; i++) S[i] = z[i + n];
        }
      }
      else
        S[n + 2] += (ulong)mpn_addmul_1(LIMBS(S), LIMBS(gel(T, k2 % m)), n, (mp_limb_t)UK[k + 2]);
    }
  }
  (void)mpn_divrem_1(LIMBS(S), 0, LIMBS(S), n + 1, (mp_limb_t)VK[3]);
  return mul100fix(S, X);
}

F0GEN
sinh0fix(F0GEN x, GEN TABSUKVK)
{
  long n = lg(x) - 2, i, j = 0, bit = n << 6, w, r, e, N;
  F0GEN Y = gen_0;
  for (i = n + 1; i >= 2; i--) if (x[i]) { j = i; break; }
  if (!j) return realzero0fix(n);
  e = -(((n + 1 - j) << 6) + (bfffo(x[j]) + 1));
  w = bit - e + 4;
  if (w > 4608) pari_err_IMPL("high precision sincos");
  r = -e;
  N = getNexp(r, w);
  switch (N)
  {
    case 1: Y = realzero0fix(n); break;
    case 2: Y = rcopy0fix(x); break;
    default: Y = sinhalgo1(x, N, TABSUKVK); break;
  }
  return Y;
}

GEN
sinhrfix(GEN x, GEN TABSEXP, long prec)
{
  pari_sp av;
  GEN RES = cgetr(prec), TABSUKVK = gel(TABSEXP, 4);
  long n = prec - 2;
  F0GEN z, X = rto0fix(x, n);
  av = avma; z = sinh0fix(X, TABSUKVK);
  fix0torz(RES, z);
  avma = av; return RES;
}

GEN
makepowtabs(mp_size_t n)
{
  pari_sp ltop = avma;
  return gerepilecopy(ltop, mkvec3(makelogtabs(), makeexptabs(n), makesincostabs(n)));
}

GEN
powrfix(GEN x, GEN s, GEN TABSPOW, long prec)
{
  pari_sp ltop = avma;
  GEN TABSLOG = gel(TABSPOW, 1), TABSEXP = gel(TABSPOW, 2), TABSSINCOS = gel(TABSPOW, 3);
  long e = gexpo(s), m, sgn, precnew = e > 0 ? prec + nbits2prec(e) - 2 : prec;
  GEN rs = real_i(s), is = imag_i(s), y, C, S, SC, rho;
  F1GEN L = log1fix(x, precnew - 2, TABSLOG, &sgn);
  if (gequal0(rs)) rho = gen_1;
  else if (gequal(rs, ghalf)) rho = gsqrt(x, prec);
  else if (gequal0(gadd(rs, ghalf))) rho = ginv(gsqrt(x, prec));
  else
  {
    long i, n = prec - 2;
    F1GEN X, L0 = cgetf1(n);
    for (i = 2; i <= n + 2; i++) L0[i] = L[i + precnew - prec];
    rs = gtofp(rs, prec);
    if (signe(rs) < 0) { setsigne(rs, 1); sgn = -sgn; }
    X = mul11fix(rto1fix(rs, n), L0);
    rho = fix1tor(exp2fix(X, n, TABSEXP, &m));
    if (m) setexpo(rho, expo(rho) + m);
    if (sgn < 0) rho = ginv(rho);
  }
  is = gtofp(is, precnew);
  if (signe(is) < 0) { setsigne(is, 1); sgn = -sgn; }
  y = fix1tor(mul11fix(rto1fix(is, precnew - 2), L));
  if (gexpo(y) < 32)
  {
    m = (long)floor(gtodouble(y) / (M_PI * 2.));
    if (m) y = subrr(y, mulsr(m, Pi2n(1, prec)));
  }
  else
  {
    GEN gm = floorr(divrr(y, Pi2n(1, prec)));
    y = subrr(y, mulir(gm, Pi2n(1, precnew)));
  }
  SC = gmul(rho, sincosrfix(y, TABSSINCOS, prec));
  S = gel(SC, 1); C = gel(SC, 2);
  if (sgn < 0) togglesign(S);
  return gerepilecopy(ltop, mkcomplex(C, S));
}
