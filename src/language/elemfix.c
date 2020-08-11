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
#define FGEN GEN
#define FGEN GEN
/* Two types of FGEN. First a nonnegative t_INT
   [z[0], z[1], z[2], z[3],..., z[n + 2]] corresponding to the real number
   z[n+2] + [z[n+1],...,z[2]]/2^(64*n). z[1] is set to positive sign,
   lg + 256, not lgefint and correct sign.
   Second a nonnegative t_INT [z[0], z[1], z[2], z[3],..., z[n + 1]]
   corresponding to the real number [z[n+1],...,z[2]]/2^(64*n) < 1.
   z[1] is set to positive sign and lg, not lgefint and correct sign.
   Present implementation assumes GMP kernel and 64 bit word, and we always
   assume n <= 72 (4608 bits). */

/* f1 = 0 or 1. */
static FGEN
cgetfix(long n, long f1)
{ GEN z = cgeti(n + 2 + f1); z[1] = evallgefint(n + 2 + f1 * 257) | evalsigne(1); return z; }

FGEN
rcopyfix(FGEN x)
{ long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 2 - f1, i;
  FGEN y = cgetfix(n, f1);
  for (i = 2; i <= n + 1; i++) y[i] = x[i]; return y; }

FGEN
rcopyshfix(FGEN x, long sh)
{ long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 2 - f1 - sh, i;
  FGEN y = cgetfix(n, f1);
  for (i = 2; i <= n + 1 + f1; i++) y[i] = x[i + sh]; return y; }

FGEN
rcopy10fix(FGEN x)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 3, i;
  FGEN y;
  if (!f1) pari_err(e_MISC, "type error in rcopy10fix");
  if (x[n + 2]) pari_err(e_MISC, "overflow in rcopy10fix");
  y = cgetfix(n, 0); for (i = 2; i <= n + 1; i++) y[i] = x[i]; return y;
}

FGEN
rcopy01fix(FGEN x)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 2, i;
  if (f1) pari_err(e_MISC, "type error in rcopy01fix");
  FGEN y = cgetfix(n, 1);
  for (i = 2; i <= n + 1; i++) y[i] = x[i]; y[n + 2] = 0; return y;
}

FGEN
rtofix(GEN x, mp_size_t n, long f1)
{
  FGEN z = cgetfix(n, f1);
  long e = expo(x), lx = lg(x), i;
  if (e < 0)
  {
    long e64 = (-e - 1) & 63UL, co = (-e - 1) >> 6;
    for (i = 2; i <= n + 1 - co; i++) z[n + 3 - i - co] = i >= lx ? 0 : x[i];
    if (e64) (void)mpn_rshift(LIMBS(z), LIMBS(z), n - co, e64);
    for (i = n + 2 - co; i <= n + 1 + f1; i++) z[i] = 0;
  }
  else
  {
    if (!f1 || e > 62) pari_err(e_MISC, "overflow in rtofix");
    for (i = 2; i <= n + 1; i++) z[n + 3 - i] = i >= lx ? 0 : x[i];
    z[n + 2] = (ulong)mpn_lshift(LIMBS(z), LIMBS(z), n, e + 1);
  }
  return z;
}

/* Warning z[1] is destroyed. No matter since not used in fix instructions. */

GEN
fixtor(FGEN z)
{
  long m = lgefint(z), f1 = m >> 8, n = (m & 255UL) - 2 - f1, i;
  ulong tmp = z[1]; GEN x;
  for (i = n + 1 + f1; i >= 2; i--) if (z[i]) break;
  if (i == 1) { z[1] = evallgefint(2) || evalsigne(0); }
  else z[1] = evallgefint(i + 1) | evalsigne(1);
  x = cgetr(f1 && z[n + 2] ? n + 3 : n + 2);
  affir(z, x); z[1] = tmp; return shiftr(x, -(n << 6));
}

void
outputfix(FGEN z) { output(fixtor(z)); }

void
fixtorz(GEN x, FGEN z)
{
  long m = lgefint(z), f1 = m >> 8, n = (m & 255UL) - 2 - f1, i;
  ulong tmp = z[1];
  if (typ(x) != t_REAL) pari_err(e_MISC, "incorrect type in fixtorz");
  for (i = n + 1 + f1; i >= 2; i--) if (z[i]) break;
  if (i == 1) { z[1] = evallgefint(2) || evalsigne(0); }
  else z[1] = evallgefint(i + 1) | evalsigne(1);
  affir(z, x); z[1] = tmp; setexpo(x, expo(x) -(n << 6)); return;
}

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
  long n = lg(x) - 2, i;
  GEN z = cgetg(n + 1, t_VEC);
  for (i = 2; i <= n + 1; i++) gel(z, i - 1) = ulongtoi((ulong)x[i]);
  return z;
}

FGEN
realzerofix(mp_size_t n, long f1)
{
  FGEN z = cgetfix(n, f1);
  long i; for (i = 2; i <= n + 1 + f1; i++) z[i] = 0; return z; }

FGEN
realonefix(mp_size_t n)
{
  FGEN z = cgetfix(n, 1);
  long i; for (i = 2; i <= n + 1; i++) z[i] = 0; z[n + 2] = 1; return z; }

FGEN
addfix(FGEN x, FGEN y)
{
  long mx = lgefint(x), f1x = mx >> 8, n = (mx & 255UL) - 2 - f1x;
  long my = lgefint(y), f1y = my >> 8, ny = (my & 255UL) - 2 - f1y;
  long f1z = maxss(f1x, f1y);
  ulong hi, tmp;
  FGEN z = cgetfix(n, f1z);
  if (ny != n) pari_err(e_MISC, "incompatible addfix lengths");
  hi = (ulong)mpn_add_n(LIMBS(z), LIMBS(x), LIMBS(y), n + minss(f1x, f1y));
  if (f1x == f1y)
  { if (hi) pari_err(e_MISC, "overflow in addfix"); }
  else
  {
    tmp = f1x ? x[n + 2] + hi : y[n + 2] + hi;
    if (tmp < hi) pari_err(e_MISC, "overflow in addfix");
    z[n + 2] = tmp;
  }
  return z;
}

FGEN
subfix(FGEN x, FGEN y)
{
  long mx = lgefint(x), f1x = mx >> 8, n = (mx & 255UL) - 2 - f1x;
  long my = lgefint(y), f1y = my >> 8, ny = (my & 255UL) - 2 - f1y;
  long f1z = maxss(f1x, f1y);
  ulong hi;
  FGEN z = cgetfix(n, f1z);
  if (ny != n) pari_err(e_MISC, "incompatible subfix lengths");
  hi = (ulong)mpn_sub_n(LIMBS(z), LIMBS(x), LIMBS(y), n + minss(f1x, f1y));
  if (f1x == f1y)
  { if (hi) pari_err(e_MISC, "overflow in subfix"); }
  else
  {
    if (f1y)
    { if (y[n + 2] || hi) pari_err(e_MISC, "overflow in subfix"); }
    else
    {
      if (hi > x[n + 2]) pari_err(e_MISC, "overflow in subfix");
      z[n + 2] = x[n + 2] - hi;
    }
  }
  return z;
}

FGEN
addsfix(FGEN x, ulong a)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 3, i;
  FGEN z;
  ulong tmp;
  if (!a) return x;
  if (!f1) pari_err(e_MISC, "overflow in addsfix");
  tmp = x[n + 2] + a;
  if (tmp < a) pari_err(e_MISC, "overflow in addsfix");
  z = cgetfix(n, 1); for (i = 2; i <= n + 1; i++) z[i] = x[i];
  z[n + 2] = tmp; return z;
}

FGEN
subsfix(FGEN x, ulong a)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 3, i;
  FGEN z;
  if (!a) return x;
  if (!f1 || a > x[n + 2]) pari_err(e_MISC, "overflow in subsfix");
  z = cgetfix(n, 1);
  for (i = 2; i <= n + 1; i++) z[i] = x[i];
  z[n + 2] = x[n + 2] - a; return z;
}

FGEN
subs10fix(FGEN x, ulong a)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 3, i;
  FGEN z;
  if (!f1) pari_err(e_MISC, "incorrect length in subs10fix");
  if (a != x[n + 2]) pari_err(e_MISC, "overflow in subs10fix");
  z = cgetfix(n, 0); for (i = 2; i <= n + 1; i++) z[i] = x[i]; return z;
}

FGEN
mulsfix(FGEN x, ulong a)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 2 - f1;
  FGEN z = cgetfix(n, f1);
  ulong hi = (ulong)mpn_mul_1(LIMBS(z), LIMBS(x), n + f1, (mp_limb_t)a);
  if (hi) pari_err(e_MISC, "overflow in mulsfix");
  return z;
}

FGEN
muls10fix(FGEN x, ulong a)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 2;
  FGEN z = cgetfix(n, 1);
  ulong hi;
  if (f1) pari_err(e_MISC, "length error in muls10fix");
  hi = (ulong)mpn_mul_1(LIMBS(z), LIMBS(x), n, (mp_limb_t)a);
  z[n + 2] = hi; return z;
}

/* In all mulsadd, length of z not checked, should have f1 = 1 */
void
mulsaddfix(FGEN z, FGEN x, ulong a)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 2 - f1;
  ulong hi = (ulong)mpn_addmul_1(LIMBS(z), LIMBS(x), n + f1, (mp_limb_t)a);
  if (hi) pari_err(e_MISC, "overflow in mulsaddfix");
  return;
}

void
mulsadd10fix(FGEN z, FGEN x, ulong a)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 2;
  ulong hi, tmp;
  if (f1) pari_err(e_MISC, "length error in mulsadd10fix");
  hi = (ulong)mpn_addmul_1(LIMBS(z), LIMBS(x), n, (mp_limb_t)a);
  tmp = z[n + 2] + hi;
  if (tmp < hi) pari_err(e_MISC, "overflow in mulsadd10fix");
  z[n + 2] = tmp; return;
}

void
mulsadd10shfix(FGEN z, FGEN x, ulong a, long sh)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 2 - sh;
  ulong hi, tmp;
  if (f1) pari_err(e_MISC, "length error in mulsadd10shfix");
  hi = (ulong)mpn_addmul_1(LIMBS(z), LIMBT(x, sh), n, (mp_limb_t)a);
  tmp = z[n + 2] + hi;
  if (tmp < hi) pari_err(e_MISC, "overflow in mulsadd10shfix");
  z[n + 2] = tmp; return;
}

FGEN
mulfix(FGEN x, FGEN y)
{
  long mx = lgefint(x), f1x = mx >> 8, n = (mx & 255UL) - 2 - f1x, i;
  long my = lgefint(y), f1y = my >> 8, ny = (my & 255UL) - 2 - f1y;
  long f1z = maxss(f1x, f1y);
  FGEN tmp = cgetfix(2 * n + f1x, f1y), z = cgetfix(n, f1z);
  if (ny != n) pari_err(e_MISC, "length error in mulfix");
  if (f1x == f1y) (void)mpn_mul_n(LIMBS(tmp), LIMBS(x), LIMBS(y), n + f1z);
  else (void)mpn_mul(LIMBS(tmp), LIMBS(x), n + f1x, LIMBS(y), n + f1y);
  if (f1x && f1y && tmp[2 * n + 3]) pari_err(e_MISC, "overflow in mulfix");
  for (i = 2; i <= n + 1 + f1z; i++) z[i] = tmp[i + n];
  return z;
}

FGEN
mul100fix(FGEN x, FGEN y)
{
  long mx = lgefint(x), f1x = mx >> 8, n = (mx & 255UL) - 3, i;
  long my = lgefint(y), f1y = my >> 8, ny = (my & 255UL) - 2;
  FGEN tmp = cgetfix(2 * n, 1);
  FGEN z = cgetfix(n, 0);
  if (!f1x || f1y) pari_err(e_MISC, "type error in mul100fix");
  if (ny != n) pari_err(e_MISC, "mul100fix length error");
  (void)mpn_mul(LIMBS(tmp), LIMBS(x), n + 1, LIMBS(y), n);
  if (tmp[2 * n + 2]) pari_err(e_MISC, "overflow in mul100fix");
  for (i = 2; i <= n + 1; i++) z[i] = tmp[i + n]; return z;
}

FGEN
squfix(FGEN x)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 2 - f1, i;
  FGEN tmp = cgetfix(2 * n + f1, f1), z = cgetfix(n, f1);
  mpn_sqr(LIMBS(tmp), LIMBS(x), n + f1);
  if (f1 && tmp[2 * n + 3]) pari_err(e_MISC, "overflow in squfix");
  for (i = 2; i <= n + 1 + f1; i++) z[i] = tmp[i + n];
  return z;
}

FGEN
squ10fix(FGEN x)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 2, i;
  FGEN tmp = cgetfix(2 * n, 0), z = cgetfix(n, 1);
  if (f1) pari_err(e_MISC, "type error in squ10fix");
  mpn_sqr(LIMBS(tmp), LIMBS(x), n);
  for (i = 2; i <= n + 1; i++) z[i] = tmp[i + n]; z[n + 2] = 0; return z;
}

FGEN
divsfix(FGEN x, ulong a)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 2 - f1;
  FGEN z = cgetfix(n, f1);
  (void)mpn_divrem_1(LIMBS(z), 0, LIMBS(x), n + f1, (mp_limb_t)a);
  return z;
}

FGEN
divs10fix(FGEN x, ulong a)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 3;
  FGEN z;
  if (!f1) pari_err(e_MISC, "type error in divs10fix");
  if (x[n + 2] >= a) pari_err(e_MISC, "overflow in divs10fix");
  z = cgetfix(n, 1);
  (void)mpn_divrem_1(LIMBS(z), 0, LIMBS(x), n + 1, (mp_limb_t)a);
  setlg(z, n + 2); setlgefint(z, n + 2); return z;
}

FGEN
shiftrfix(FGEN x, ulong sh)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 2 - f1, i;
  FGEN z = cgetfix(n, f1);
  unsigned int sh64 = sh & 63L;
  ulong co = sh >> 6;
  if (sh64) (void)mpn_rshift(LIMBS(z), LIMBS(x), n + f1, sh64);
  if (co)
    for (i = 2; i <= n + 1 + f1; i++) z[i] = i <= n + 1 + f1 - co ? z[i + co] : 0;
  return z;
}

FGEN
shiftr10fix(FGEN x, ulong sh)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 3, i;
  FGEN z = cgetfix(n, 1);
  unsigned int sh64 = sh & 63L;
  ulong co = sh >> 6;
  if (!f1) pari_err(e_MISC, "type error in shiftr10fix");
  if (sh64) (void)mpn_rshift(LIMBS(z), LIMBS(x), n + 1, sh64);
  if (co)
    for (i = 2; i <= n + 2; i++) z[i] = i <= n + 2 - co ? z[i + co] : 0;
  if (z[n + 2]) pari_err(e_MISC, "overflow in shiftr10fix");
  setlg(z, n + 2); setlgefint(z, n + 2); return z;
}

FGEN
shiftlfix(FGEN x, ulong sh)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 2 - f1, i;
  FGEN z = cgetfix(n, f1);
  unsigned int sh64 = sh & 63L;
  ulong co = sh >> 6, hi = 0;
  if (co)
  {
    for (i = n + 2 + f1 - co; i <= n + 1 + f1; i++)
      if (x[i]) pari_err(e_MISC, "overflow in shiftlfix");
  }
  if (sh64) hi = (ulong)mpn_lshift(LIMBS(z), LIMBS(x), n + f1, sh64);
  if (hi) pari_err(e_MISC, "overflow in shiftlfix");
  if (co)
  {
    for (i = n + 1 + f1 - co; i >= 2; i--) z[i + co] = z[i];
    for (i = 2; i <= co + 1; i++) z[i] = 0;
  }
  return z;
}

FGEN
shiftl10fix(FGEN x, ulong sh)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 2, i;
  FGEN z = cgetfix(n, 1);
  unsigned int sh64 = sh & 63L;
  ulong co = sh >> 6, hi = 0;
  if (f1) pari_err(e_MISC, "incorrect type in shiftl10fix");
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

/* only f1x = f1y = 1 */

FGEN
divfix(FGEN x, FGEN y)
{
  long mx = lgefint(x), f1x = mx >> 8, n = (mx & 255UL) - 2 - f1x, i, j = 0;
  long my = lgefint(y), f1y = my >> 8, ny = (my & 255UL) - 2 - f1y;
  FGEN NUM, QUO, REM;
  if (!f1x || !f1y) pari_err(e_MISC, "type error in divfix");
  if (ny != n) pari_err(e_MISC, "length error in divfix");
  for (i = n + 2; i >= 2; i--) if (y[i]) { j = i; break; }
  if (!j) pari_err(e_MISC, "division by zero in divfix");
  for (i = n + 2; i >= j + 2; i--)
    if (x[i]) pari_err(e_MISC, "overflow in divfix");
  if (j < n + 2 && x[j + 1] >= y[j]) pari_err(e_MISC, "overflow in divfix");
  NUM = cgetfix(n + j - 2, 1);
  for (i = 2; i <= n + 1; i++) NUM[i] = 0;
  for (i = n + 2; i <= n + j; i++) NUM[i] = x[i - n];
  QUO = cgetfix(n + 1, 1); QUO[n + 3] = 0; REM = cgetfix(j - 2, 1);
  mpn_tdiv_qr(LIMBS(QUO), LIMBS(REM), 0, LIMBS(NUM), n + j - 1, LIMBS(y), j - 1);
  if (QUO[n + 3]) pari_err(e_MISC, "bug in divfix");
  setlg(QUO, n + 3); setlgefint(QUO, n + 3 + 256); return QUO;
}

FGEN
div01fix(FGEN x, FGEN y)
{
  long mx = lgefint(x), f1x = mx >> 8, n = (mx & 255UL) - 2 - f1x, i, j = 0;
  long my = lgefint(y), f1y = my >> 8, ny = (my & 255UL) - 2 - f1y;
  FGEN NUM, QUO, REM;
  if (f1x || !f1y)  pari_err(e_MISC, "type error in div01fix");
  if (ny != n) pari_err(e_MISC, "length error in div01fix");
  for (i = n + 2; i >= 2; i--) if (y[i]) { j = i; break; }
  if (!j) pari_err(e_MISC, "division by zero in div01fix");
  for (i = n + 1; i >= j + 2; i--)
    if (x[i]) pari_err(e_MISC, "overflow in div01fix");
  if (j <= n && x[j + 1] >= y[j]) pari_err(e_MISC, "overflow in div01fix");
  NUM = cgetfix(n + j - 2, 0);
  for (i = 2; i <= n + 1; i++) NUM[i] = 0;
  for (i = n + 2; i <= n + j - 1; i++) NUM[i] = x[i - n];
  QUO = cgetfix(n + 1, 0); QUO[n + 2] = 0; REM = cgetfix(j - 2, 1);
  mpn_tdiv_qr(LIMBS(QUO), LIMBS(REM), 0, LIMBS(NUM), n + j - 2, LIMBS(y), j - 1);
  if (QUO[n + 2]) pari_err(e_MISC, "bug in div01fix");
  setlg(QUO, n + 2); setlgefint(QUO, n + 2); return QUO;
}

FGEN
sqrtfix(FGEN x)
{
  long m = lgefint(x), f1 = m >> 8, n = (m & 255UL) - 2 - f1, i, j = 0;
  FGEN z, RES = cgetfix(n, f1);
  for (i = n + 1 + f1; i >= 2; i--) if (x[i]) { j = i; break; }
  if (!j) return realzerofix(n, f1);
  z = cgetfix(n + j - 1, f1);
  for (i = j; i >= 2; i--) z[n + i] = x[i];
  for (i = 2; i <= n + 1; i++) z[i] = 0;
  (void)mpn_sqrtrem(LIMBS(RES), NULL, LIMBS(z), n + j - 1);
  for (i = ((n + j) >> 1) + 2; i <= n + 1 + f1; i++) RES[i] = 0;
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
  FGEN VK = cgetfix(lim, 0);
  FGEN UK = cgetfix(lim, 0);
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
FGEN
atanhalgo1(FGEN X, ulong N, GEN TABSUKVK)
{
  long n = (lgefint(X) & 255UL) - 2, i, k;
  GEN UK = gel(TABSUKVK, 1), VK = gel(TABSUKVK, 2);
  ulong m = (long)ceil(sqrt((double)N) / 2) << 1;
  GEN T = cgetg(m + 1, t_VEC);
  FGEN z, S, RES;
  gel(T, 1) = squfix(X); gel(T, 2) = squfix(gel(T, 1));
  for (k = 4; k <= m; k += 2)
  {
    FGEN tmp = gel(T, k / 2);
    gel(T, k - 1) = mulfix(tmp, gel(T, k / 2 - 1));
    gel(T, k) = squfix(tmp);
  }
  S = realzerofix(n + 1, 0); /* n + 1 limbs */
  for (k = N - 1; k >= 0; k--)
  {
    if (VK[k + 2] != VK[k + 3] && k < N - 1)
    {
      z = cgetfix(n + 2, 0);
      z[n + 3] = (ulong)mpn_mul_1(LIMBS(z), LIMBS(S), n + 1, (mp_limb_t)VK[k + 2]);
      (void)mpn_divrem_1(LIMBS(z), 0, LIMBS(z), n + 2, (mp_limb_t)VK[k + 3]);
      for (i = 2; i <= n + 2; i++) S[i] = z[i];
    }
    if (k % m == 0)
    {
      S[n + 2] += UK[k + 2];
      if (k)
      {
        FGEN z = cgetfix(2 * n + 1, 0);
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
  z = cgetfix(2 * n + 1, 0);
  (void)mpn_mul(LIMBS(z), LIMBS(S), n + 1, LIMBS(X), n);
  RES = cgetfix(n, 0);
  for (i = 2; i <= n + 1; i++) RES[i] = z[i + n];
  return RES;
}

FGEN
atanh0fix(FGEN x, GEN TABSUKVK)
{
  long n = (lgefint(x) & 255UL) - 2, i, j = 0, bit = n << 6, w, r, e, N;
  FGEN X2, Y;
  for (i = n + 1; i >= 2; i--) if (x[i]) { j = i; break; }
  if (!j) return realzerofix(n, 0);
  e = -(((n + 1 - j) << 6) + (bfffo(x[j]) + 1));
  if (e < -bit / 2 - 2) return x;
  w = bit - e + 4;
  if (w > 4608) pari_err_IMPL("high precision atanh");
  r = -e;
  N = (w + r - 1) / (r << 1);
  switch (N)
  {
    case 0: Y = realzerofix(n, 0); break;
    case 1: Y = x; break;
    case 2: X2 = squ10fix(x);
      (void)mpn_divrem_1(LIMBS(X2), 0, LIMBS(X2), n, 3);
      X2[n + 2] = 1; Y = mul100fix(X2, x); break;
    case 3: X2 = squfix(x);
      Y = muls10fix(X2, 3); Y[n + 2] += 5;
      Y = mulfix(Y, X2); Y[n + 2] += 15;
      Y = mul100fix(Y, x);
      (void)mpn_divrem_1(LIMBS(Y), 0, LIMBS(Y), n, 15);
      setlg(Y, n + 2); setlgefint(Y, n + 2); break;
    default: Y = atanhalgo1(x, N, TABSUKVK); break;
  }
  return Y;
}

GEN
makelogtabs()
{
  pari_sp ltop = avma;
  mp_size_t n = 72;
  FGEN L2 = rtofix(glog(gen_2, n + 2), n, 0);
  const ulong r1 = 7, er1 = 1 << r1, r3 = 14, er3 = 1 << r3;
  GEN tab1 = cgetg(er1, t_VEC), tab2 = cgetg(er1, t_VEC);
  GEN tab3 = makeatanhtabs(300);
  long i;
  for (i = 1; i < er1; i++)
  {
    gel(tab1, i) = rtofix(glog(sstoQ(er1 + i, er1), n + 2), n, 0);
    gel(tab2, i) = rtofix(glog(sstoQ(er3 + i, er3), n + 2), n, 0);
  }
  return gerepilecopy(ltop, mkvec4(L2, tab1, tab2, tab3));
}

FGEN
log1fix(GEN x, mp_size_t n, GEN TABSLOG, long *ptsgn)
{
  FGEN S, X, Y, Z;
  FGEN L2 = gel(TABSLOG, 1);
  GEN tab1 = gel(TABSLOG, 2), tab2 = gel(TABSLOG, 3), TABSUKVK = gel(TABSLOG, 4);
  FGEN RES;
  long e, sgn = 1, sh = 72 - n;
  const ulong r1 = 7, er1 = 1 << r1, r3 = 14, er3 = 1 << r3;
  ulong i;
  if (gsigne(x) <= 0) pari_err(e_MISC, "x <= 0 in logrfix");
  x = gtofp(x, n + 3); e = expo(x);
  if (e < 0) { x = invr(x); sgn = -1; e = expo(x); }
  if (e) x = shiftr(x, -e);
  S = NULL; *ptsgn = sgn;
  X = rtofix(x, n, 1); X[n + 2] = 0; Y = cgetfix(n, 0);
  i = (ulong)mpn_lshift(LIMBS(Y), LIMBS(X), n, r1);
  if (i)
  {
    S = rcopyshfix(gel(tab1, i), sh);
    (void)mpn_divrem_1(LIMBS(X), 0, LIMBS(Y), n, (mp_limb_t)(er1 + i));
  }
  i = (ulong)mpn_lshift(LIMBS(Y), LIMBS(X), n, r3);
  if (i)
  {
    FGEN tmp = gel(tab2, i);
    if (S) (void)mpn_add_n(LIMBS(S), LIMBS(S), LIMBT(tmp, sh), n);
    else S = rcopyshfix(tmp, sh);
    (void)mpn_divrem_1(LIMBS(X), 0, LIMBS(Y), n, (mp_limb_t)(er3 + i));
  }
  Y = rcopyfix(X); Y[n + 2] = 2;
  setlg(X, n + 2); X[1] = evallgefint(n + 2) | evalsigne(1);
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
  FGEN z;
  av = avma; z = log1fix(x, prec - 2, TABS, &sgn);
  fixtorz(RES, z);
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
  FGEN VK = cgetfix(lim, 0);
  FGEN UK = cgetfix(lim, 0);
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
    gel(tab1, i) = rtofix(gexp(sstoQ(i, er1), n + 2), n, 1);
  if (n > 8)
  {
    const ulong r3 = 16, er3 = 1 << r3;
    tab2 = cgetg(er1, t_VEC);
    for (i = 1; i < er1; i++)
      gel(tab2, i) = rtofix(gexp(sstoQ(i, er3), n + 2), n, 1);
  }
  return gerepilecopy(ltop, mkvec4(L2R, tab1, tab2, tab3));
}

FGEN
expalgo1(FGEN X, ulong N, GEN TABSUKVK)
{
  long n = (lgefint(X) & 255UL) - 2, i, k;
  GEN UK = gel(TABSUKVK, 1), VK = gel(TABSUKVK, 2);
  ulong m = (long)ceil(sqrt((double)N) / 2) << 1;
  GEN T = cgetg(m + 1, t_VEC);
  FGEN S;
  gel(T, 1) = X; gel(T, 2) = squfix(gel(T, 1));
  for (k = 4; k <= m; k += 2)
  {
    FGEN tmp = gel(T, k / 2);
    gel(T, k - 1) = mulfix(tmp, gel(T, k / 2 - 1));
    gel(T, k) = squfix(tmp);
  }
  S = realzerofix(n, 1);
  for (k = N - 1; k >= 0; k--)
  {
    if (VK[k + 2] != VK[k + 3] && k < N - 1)
      (void)mpn_divrem_1(LIMBS(S), 0, LIMBS(S), n + 1, (mp_limb_t)VK[k + 3]);
    if (k % m == 0)
    {
      S[n + 2] += UK[k + 2];
      if (k)
      {
        FGEN z = cgetfix(2 * n + 1, 0);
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

FGEN
exp1fix(FGEN x, GEN TABSUKVK)
{
  long n = (lgefint(x) & 255UL) - 2, i, j = 0, bit = n << 6, w, r, e, N;
  FGEN Y;
  for (i = n + 1; i >= 2; i--) if (x[i]) { j = i; break; }
  if (!j) return realonefix(n);
  e = -(((n + 1 - j) << 6) + (bfffo(x[j]) + 1));
  w = bit - e + 4;
  if (w > 4608) pari_err_IMPL("high precision exp");
  r = -e;
  N = getNexp(r, w);
  switch (N)
  {
    case 1: Y = realzerofix(n, 1); break;
    case 2: Y = rcopy01fix(x); Y[n + 2] = 1; break;
    case 3: Y = squ10fix(x);
      mpn_rshift(LIMBS(Y), LIMBS(Y), n, 1);
      mpn_add_n(LIMBS(Y), LIMBS(Y), LIMBS(x), n);
      Y[n + 2] = 1; break;
    default: Y = expalgo1(x, N, TABSUKVK); break;
  }
  return Y;
}

FGEN
exp2fix(GEN x, mp_size_t n, GEN TABSEXP, long *ptm)
{
  FGEN Z, X;
  GEN L2R = gel(TABSEXP, 1), tab1 = gel(TABSEXP, 2), tab2 = gen_0;
  GEN TABSUKVK = gel(TABSEXP, 4), y, z;
  const ulong r1 = 8;
  ulong i1, i2 = 0, tmp;
  long m;
  if (gequal0(x)) { *ptm = 0; return realonefix(n); }
  m = (long)floor(gtodouble(x) / LOG2);
  y = m ? gsub(x, mulsr(m, L2R)) : gtofp(x, n + 2);
  if (signe(y) < 0) { m--; y = addrr(L2R, y); }
  z = subrr(y, L2R); if (signe(z) >= 0) { m++; y = z; }
  *ptm = m;
  X = rtofix(y, n, 0); tmp = X[n + 1];
  X[n + 1] = tmp & ((1L << (64 - r1)) - 1); i1 = tmp >> (64 - r1);
  if (n > 8)
  {
    const ulong r3 = 16;
    tab2 = gel(TABSEXP, 3); tmp = X[n + 1];
    if (tmp)
    { X[n + 1] = tmp & ((1L << (64 - r3)) - 1); i2 = tmp >> (64 - r3); }
  }
  Z = exp1fix(X, TABSUKVK);
  if (i1) Z = mulfix(Z, gel(tab1, i1));
  if (i2) Z = mulfix(Z, gel(tab2, i2));
  return Z;
}

GEN
exprfix(GEN x, GEN TABSEXP, long prec)
{
  pari_sp av;
  GEN RES = cgetr(prec);
  long m;
  FGEN z;
  av = avma; z = exp2fix(x, prec - 2, TABSEXP, &m);
  fixtorz(RES, z);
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
    gel(tabs1, i) = rtofix(s, n, 0); gel(tabc1, i) = rtofix(c, n, 0);
  }
  if (n > 8)
  {
    const ulong r3 = 16, er3 = 1 << r3;
    tabs2 = cgetg(er1, t_VEC); tabc2 = cgetg(er1, t_VEC);
    for (i = 1; i < er1; i++)
    {
      gsincos(sstoQ(i, er3), &s, &c, n + 2);
      gel(tabs2, i) = rtofix(s, n, 0); gel(tabc2, i) = rtofix(c, n, 0);
    }
  }
  return gerepilecopy(ltop, mkvec4(PIS4, mkvec2(tabs1, tabc1), mkvec2(tabs2, tabc2), tab3));
}

GEN
sincosalgo1(FGEN X, ulong N, GEN TABSUKVK)
{
  long n = (lgefint(X) & 255UL) - 2, i, k;
  GEN UK = gel(TABSUKVK, 1), VK = gel(TABSUKVK, 2);
  ulong m = (long)ceil(sqrt((double)N) / 2) << 1;
  GEN T = cgetg(m + 1, t_VEC);
  FGEN S, C;
  gel(T, 1) = squfix(X); gel(T, 2) = squfix(gel(T, 1));
  for (k = 4; k <= m; k += 2)
  {
    FGEN tmp = gel(T, k / 2);
    gel(T, k - 1) = mulfix(tmp, gel(T, k / 2 - 1));
    gel(T, k) = squfix(tmp);
  }
  S = realzerofix(n, 1);
  C = realzerofix(n, 1);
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
        FGEN z = cgetfix(2 * n + 1, 0);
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
      FGEN tmp = gel(T, k2 % m);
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
sincos1fix(FGEN x, GEN TABSUKVK)
{
  long n = (lgefint(x) & 255UL) - 2, i, j = 0, bit = n << 6, w, r, e, N;
  GEN Y = gen_0;
  FGEN z;
  for (i = n + 1; i >= 2; i--) if (x[i]) { j = i; break; }
  if (!j) return mkvec2(realzerofix(n, 0), gen_1);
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
    case 1: Y = mkvec2(realzerofix(n, 0), gen_1); break;
    case 2: Y = mkvec2(rcopyfix(x), gen_1); break;
    case 3: z = squfix(x); mpn_rshift(LIMBS(z), LIMBS(z), n, 1);
      mpn_sub_n(LIMBS(z), LIMBS(realzerofix(n, 0)), LIMBS(z), n);
      Y = mkvec2(rcopyfix(x), z); break;
    default: Y = sincosalgo1(x, N, TABSUKVK); break;
  }
  return Y;
}

static FGEN
mymulfix(FGEN x, FGEN y)
{ return x == gen_1 ? y : mulfix(x, y); }

GEN
sincos2fix(GEN x, mp_size_t n, GEN TABSSINCOS, long *ptm)
{
  FGEN Z, X;
  GEN PIS4 = gel(TABSSINCOS, 1), tabsc1 = gel(TABSSINCOS, 2), tabsc2 = gen_0;
  GEN TABSUKVK = gel(TABSSINCOS, 4), y, z;
  FGEN tmps, tmpc;
  const ulong r1 = 8;
  ulong i1, i2 = 0, tmp;
  long m;
  if (gequal0(x)) { *ptm = 0; return mkvec2(realzerofix(n, 0), gen_1); }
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
  X = rtofix(y, n, 0); tmp = X[n + 1];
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
    tmps = addfix(mulfix(gel(Z, 1), gmael(tabsc1, 2, i1)),
                    mymulfix(gel(Z, 2), gmael(tabsc1, 1, i1)));
    tmpc = subfix(mymulfix(gel(Z, 2), gmael(tabsc1, 2, i1)),
                    mulfix(gel(Z, 1), gmael(tabsc1, 1, i1)));
    Z = mkvec2(tmps, tmpc);
  }
  if (i2)
  {
    tmps = addfix(mulfix(gel(Z, 1), gmael(tabsc2, 2, i2)),
                    mymulfix(gel(Z, 2), gmael(tabsc2, 1, i2)));
    tmpc = subfix(mymulfix(gel(Z, 2), gmael(tabsc2, 2, i2)),
                    mulfix(gel(Z, 1), gmael(tabsc2, 1, i2)));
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
  SRES = fixtor(gel(z, 1));
  CRES = gel(z, 2) == gen_1 ? real_1(prec) : fixtor(gel(z, 2));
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
sinhalgo1(FGEN X, ulong N, GEN TABSUKVK)
{
  long n = (lgefint(X) & 255UL) - 2, i, k;
  GEN UK = gel(TABSUKVK, 1), VK = gel(TABSUKVK, 2);
  ulong m = (long)ceil(sqrt((double)N) / 2) << 1;
  GEN T = cgetg(m + 1, t_VEC);
  FGEN S;
  gel(T, 1) = squfix(X); gel(T, 2) = squfix(gel(T, 1));
  for (k = 4; k <= m; k += 2)
  {
    FGEN tmp = gel(T, k / 2);
    gel(T, k - 1) = mulfix(tmp, gel(T, k / 2 - 1));
    gel(T, k) = squfix(tmp);
  }
  S = realzerofix(n + 1, 0); /* n + 1 limbs */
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
          FGEN z = cgetfix(2 * n + 1, 0);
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

FGEN
sinh0fix(FGEN x, GEN TABSUKVK)
{
  long n = (lgefint(x) & 255UL) - 2, i, j = 0, bit = n << 6, w, r, e, N;
  FGEN Y = gen_0;
  for (i = n + 1; i >= 2; i--) if (x[i]) { j = i; break; }
  if (!j) return realzerofix(n, 0);
  e = -(((n + 1 - j) << 6) + (bfffo(x[j]) + 1));
  w = bit - e + 4;
  if (w > 4608) pari_err_IMPL("high precision sincos");
  r = -e;
  N = getNexp(r, w);
  switch (N)
  {
    case 1: Y = realzerofix(n, 0); break;
    case 2: Y = rcopyfix(x); break;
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
  FGEN z, X = rtofix(x, n, 0);
  av = avma; z = sinh0fix(X, TABSUKVK);
  fixtorz(RES, z);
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
  FGEN L = log1fix(x, precnew - 2, TABSLOG, &sgn);
  if (gequal0(rs)) rho = gen_1;
  else if (gequal(rs, ghalf)) rho = gsqrt(x, prec);
  else if (gequal0(gadd(rs, ghalf))) rho = ginv(gsqrt(x, prec));
  else
  {
    long i, n = prec - 2;
    FGEN X, L0 = cgetfix(n, 1);
    for (i = 2; i <= n + 2; i++) L0[i] = L[i + precnew - prec];
    rs = gtofp(rs, prec);
    if (signe(rs) < 0) { setsigne(rs, 1); sgn = -sgn; }
    X = mulfix(rtofix(rs, n, 1), L0);
    rho = fixtor(exp2fix(X, n, TABSEXP, &m));
    if (m) setexpo(rho, expo(rho) + m);
    if (sgn < 0) rho = ginv(rho);
  }
  is = gtofp(is, precnew);
  if (signe(is) < 0) { setsigne(is, 1); sgn = -sgn; }
  y = fixtor(mulfix(rtofix(is, precnew - 2, 1), L));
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
