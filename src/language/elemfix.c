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

static GEN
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
mulshfix(FGEN x, FGEN y, long sh)
{
  long mx = lgefint(x), f1x = mx >> 8, n = (mx & 255UL) - 2 - f1x, i;
  long my = lgefint(y) - sh, f1y = my >> 8, ny = (my & 255UL) - 2 - f1y;
  long f1z = maxss(f1x, f1y);
  FGEN tmp = cgetfix(2 * n + f1x, f1y), z = cgetfix(n, f1z);
  if (ny != n) pari_err(e_MISC, "length error in mulshfix");
  if (f1x == f1y) (void)mpn_mul_n(LIMBS(tmp), LIMBS(x), LIMBT(y, sh), n + f1z);
  else (void)mpn_mul(LIMBS(tmp), LIMBS(x), n + f1x, LIMBT(y, sh), n + f1y);
  if (f1x && f1y && tmp[2 * n + 3]) pari_err(e_MISC, "overflow in mulshfix");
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
/*                      TABLE INITIALIZATIONS                   */
/****************************************************************/

/* lim = 300 */

static GEN
makeatanhuvtabs(long lim)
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

static GEN
makelogtabs(void)
{
  pari_sp ltop = avma;
  mp_size_t n = 72;
  FGEN L2 = rtofix(glog(gen_2, n + 2), n, 0);
  const ulong r1 = 7, er1 = 1 << r1, r3 = 14, er3 = 1 << r3;
  GEN tab1 = cgetg(er1, t_VEC), tab2 = cgetg(er1, t_VEC);
  GEN tab3 = makeatanhuvtabs(300);
  long i;
  for (i = 1; i < er1; i++)
  {
    gel(tab1, i) = rtofix(glog(sstoQ(er1 + i, er1), n + 2), n, 0);
    gel(tab2, i) = rtofix(glog(sstoQ(er3 + i, er3), n + 2), n, 0);
  }
  return gerepilecopy(ltop, mkvec4(L2, tab1, tab2, tab3));
}

static GEN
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

static GEN
makeexptabs(void)
{
  pari_sp ltop = avma;
  mp_size_t n = 72;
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

static GEN
makesincostabs(void)
{
  pari_sp ltop = avma;
  mp_size_t n = 72;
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

static THREAD GEN constabs = NULL;

GEN
makefixtabs(void)
{
  pari_sp ltop = avma;
  return gerepilecopy(ltop, mkvec3(makelogtabs(), makeexptabs(), makesincostabs()));
}

GEN
fixtabs(void)
{
  if (!constabs) constabs = gclone(makefixtabs());
  return constabs;
}

static GEN
makeXpowers(FGEN X, long m, long sq)
{
  GEN T = cgetg(m + 1, t_VEC);
  long k;
  gel(T, 1) = sq ? squfix(X) : X;
  if (m >= 2) gel(T, 2) = squfix(gel(T, 1));
  for (k = 4; k <= m; k += 2)
  {
    FGEN tmp = gel(T, k / 2);
    gel(T, k - 1) = mulfix(tmp, gel(T, k / 2 - 1));
    gel(T, k) = squfix(tmp);
  }
  return T;
}

/****************************************************************/
/*                           Atanh / Log                        */
/****************************************************************/

/* 0 <= X <= 2^(-4), n limbs */
static FGEN
atanhalgo1(FGEN X, ulong N, GEN TABSUKVK)
{
  long n = (lgefint(X) & 255UL) - 2, i, k;
  GEN UK = gel(TABSUKVK, 1), VK = gel(TABSUKVK, 2);
  ulong m = (long)ceil(sqrt((double)N) / 2) << 1;
  GEN T = makeXpowers(X, m, 1);
  FGEN z, S;
  S = realzerofix(n, 1);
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
  return mul100fix(S, X);
}

static long
getNlog(ulong n, ulong j, ulong xj)
{
  long bit = n << 6, r, w;
  long a = bit <= 512 ? (bfffo(xj) + 1) << 10 : (long)(1024 * (64 - log2((double)xj)));
  r = ((n + 1 - j) << 16) + a;
  if ((r >> 10) > (bit + 4) >> 1) return 1;
  w = ((bit + 4) << 10) + r;
  if (w > 4718592) pari_err_IMPL("high precision atanh");
  return (w + r - 1) / (r << 1);
}

static FGEN
atanh0fix(FGEN x, GEN TABSUKVK)
{
  long n = (lgefint(x) & 255UL) - 2, i, j = 0, N;
  FGEN X2, Y;
  for (i = n + 1; i >= 2; i--) if (x[i]) { j = i; break; }
  if (!j) return realzerofix(n, 0);
  N = getNlog(n, j, x[j]);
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

/* Only small arguments */

GEN
atanhrfix(GEN x, long prec)
{
  pari_sp av;
  GEN TABSALL = fixtabs();
  GEN TABSLOG = gel(TABSALL, 1), TABSUKVK = gel(TABSLOG, 4);
  GEN RES = cgetr(prec);
  long n = prec - 2;
  FGEN z, X = rtofix(x, n, 0);
  av = avma; z = atanh0fix(X, TABSUKVK);
  fixtorz(RES, z);
  avma = av; return RES;
}

static FGEN
log1fix(GEN x, mp_size_t n, GEN TABSALL, long *ptsgn)
{
  FGEN S, X, Y, Z;
  GEN TABSLOG = gel(TABSALL, 1);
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
logrfix(GEN x, long prec)
{
  pari_sp av;
  GEN TABSALL = fixtabs();
  GEN RES;
  long sgn;
  FGEN z;
  if (prec > 72) return glog(x, prec);
  RES = cgetr(prec);
  av = avma;
  z = log1fix(x, prec - 2, TABSALL, &sgn);
  fixtorz(RES, z);
  if (sgn < 0) setsigne(RES, -1);
  avma = av; return RES;
}

/****************************************************************/
/*                         Exp / Sin / Cos                      */
/****************************************************************/

static FGEN
expalgo1(FGEN X, ulong N, GEN TABSUKVK)
{
  long n = (lgefint(X) & 255UL) - 2, i, k;
  GEN UK = gel(TABSUKVK, 1), VK = gel(TABSUKVK, 2);
  ulong m = (long)ceil(sqrt((double)N) / 2) << 1;
  GEN T = makeXpowers(X, m, 0);
  FGEN S;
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

static long
getNexp(long r, long w)
{
  long N;
  double r1 = r - 1 / M_LN2;
  N = (long)(w / r1);
  if (N > 1) N = (long)(w / (r1 + log2((double)N + 1)));
  while (N * (r1 + log2((double)N + 1)) < w) N++;
  return N;
}

static FGEN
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

static FGEN
exp2fix(GEN x, mp_size_t n, GEN TABSALL, long *ptm)
{
  FGEN Z, X;
  GEN TABSEXP = gel(TABSALL, 2);
  GEN L2R = gel(TABSEXP, 1), tab1 = gel(TABSEXP, 2), tab2 = gen_0;
  GEN TABSUKVK = gel(TABSEXP, 4), y, z;
  const ulong r1 = 8;
  ulong i1, i2 = 0, tmp;
  long m, sh = 72 - n;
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
  if (i1) Z = mulshfix(Z, gel(tab1, i1), sh);
  if (i2) Z = mulshfix(Z, gel(tab2, i2), sh);
  return Z;
}

GEN
exprfix(GEN x, long prec)
{
  pari_sp av;
  GEN TABSALL = fixtabs();
  GEN RES;
  long m;
  FGEN z;
  if (prec > 72) return gexp(x, prec);
  RES = cgetr(prec);
  av = avma; z = exp2fix(x, prec - 2, TABSALL, &m);
  fixtorz(RES, z);
  setexpo(RES, expo(RES) + m);
  avma = av; return RES;
}

/****************************************************************/

static GEN
sincosalgo1(FGEN X, ulong N, GEN TABSUKVK, long flsc)
{
  long n = (lgefint(X) & 255UL) - 2, i, k;
  GEN UK = gel(TABSUKVK, 1), VK = gel(TABSUKVK, 2);
  ulong m = (long)ceil(sqrt((double)N) / 2) << 1;
  long fls = flsc & 1L, flc = flsc & 2L;
  GEN T = makeXpowers(X, m, 1);
  FGEN S = gen_0, C = gen_0, Y;
  if (fls) S = realzerofix(n, 1);
  if (flc) C = realzerofix(n, 1);
  for (k = N - 1; k >= 0; k--)
  {
    long k2 = k >> 1; ulong v = VK[k + 3];
    if (VK[k + 2] != v && k < N - 1)
    {
      mp_limb_t w = (mp_limb_t)v;
      if (fls)
      {
        S[n + 2] += v; (void)mpn_divrem_1(LIMBS(S), 0, LIMBS(S), n + 1, w);
        S[n + 2]--;
      }
      if (flc)
      {
        C[n + 2] += v; (void)mpn_divrem_1(LIMBS(C), 0, LIMBS(C), n + 1, w);
        C[n + 2]--;
      }
    }
    if ((odd(k) && !fls) || (!odd(k) && !flc)) continue;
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
  if (fls) (void)mpn_divrem_1(LIMBS(S), 0, LIMBS(S), n + 1, (mp_limb_t)VK[3]);
  if (flc)
  {
    (void)mpn_divrem_1(LIMBS(C), 0, LIMBS(C), n + 1, (mp_limb_t)VK[2]);
    if (C[n + 2]) C = gen_1;
    else { setlg(C, n + 2); C[1] = evallgefint(n + 2) | evalsigne(1); }
  }
  switch (flsc)
  {
    case 1: Y = mul100fix(S, X); break;
    case 2: Y = C; break;
    case 3: Y = mkvec2(mul100fix(S, X), C); break;
    default: Y = gen_0; pari_err(e_MISC, "flag error in sincosalgo1_i");
  }
  return Y;
}

static GEN
case1sc(long n, long flsc)
{
  switch(flsc)
  {
    case 1: return realzerofix(n, 0);
    case 2: return gen_1;
    case 3: return mkvec2(realzerofix(n, 0), gen_1);
  }
  return gen_0; /* not reached */
}

static GEN
case2sc(FGEN x, long flsc)
{
  switch(flsc)
  {
    case 1: return rcopyfix(x);
    case 2: return gen_1;
    case 3: return mkvec2(rcopyfix(x), gen_1);
  }
  return gen_0; /* not reached */
}
static FGEN
case3scaux(FGEN x, long n)
{
  FGEN z = squfix(x); mpn_rshift(LIMBS(z), LIMBS(z), n, 1);
  mpn_sub_n(LIMBS(z), LIMBS(realzerofix(n, 0)), LIMBS(z), n);
  return z;
}
static GEN
case3sc(FGEN x, long n, long flsc)
{
  switch(flsc)
  {
    case 1: return rcopyfix(x);
    case 2: return case3scaux(x, n);
    case 3: return mkvec2(rcopyfix(x), case3scaux(x, n));
  }
  return gen_0; /* not reached */
}

static GEN
sincos1fix(FGEN x, GEN TABSUKVK, long flsc)
{
  long n = (lgefint(x) & 255UL) - 2, i, j = 0, bit = n << 6, w, r, e, N;
  GEN Y = gen_0;
  for (i = n + 1; i >= 2; i--) if (x[i]) { j = i; break; }
  if (!j) return case1sc(n, flsc);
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
    case 1: Y = case1sc(n, flsc); break;
    case 2: Y = case2sc(x, flsc); break;
    case 3: Y = case3sc(x, n, flsc); break;
    default: Y = sincosalgo1(x, N, TABSUKVK, flsc); break;
  }
  return Y;
}

static FGEN
mymulshfix(FGEN x, FGEN y, long sh)
{ return x == gen_1 ? rcopyshfix(y, sh) : mulshfix(x, y, sh); }

static long
mkflsc(long flsc, long m)
{
  if (flsc == 3) return flsc;
  return (m == 0 || m == 3) ? flsc : 3 - flsc;
}

static GEN
sincos2fix(GEN x, mp_size_t n, GEN TABSALL, long flsc, long *ptm)
{
  FGEN Z, X;
  GEN TABSSINCOS = gel(TABSALL, 3);
  GEN PIS4 = gel(TABSSINCOS, 1), tabsc1 = gel(TABSSINCOS, 2), tabsc2 = gen_0;
  GEN TABSUKVK = gel(TABSSINCOS, 4), y, z;
  FGEN tmps = gen_0, tmpc = gen_0;
  const ulong r1 = 8;
  ulong i1, i2 = 0, tmp;
  long m, sh = 72 - n, flscnew, flsnew, flcnew;
  if (gequal0(x)) { *ptm = 0; return case1sc(n, flsc); }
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
  flscnew = mkflsc(flsc, m & 3L); flsnew = flscnew & 1L; flcnew = flscnew & 2L;
  Z = sincos1fix(X, TABSUKVK, (i1 || i2) ? 3 : flscnew);
  if (i1)
  {
    if (i2 || flsnew)
      tmps = addfix(mulshfix(gel(Z, 1), gmael(tabsc1, 2, i1), sh),
                    mymulshfix(gel(Z, 2), gmael(tabsc1, 1, i1), sh));
    if (i2 || flcnew)
      tmpc = subfix(mymulshfix(gel(Z, 2), gmael(tabsc1, 2, i1), sh),
                    mulshfix(gel(Z, 1), gmael(tabsc1, 1, i1), sh));
    if (i2 || flscnew == 3) Z = mkvec2(tmps, tmpc);
    else Z = flsnew ? tmps : tmpc;
  }
  if (i2)
  {
    if (flsnew)
      tmps = addfix(mulshfix(gel(Z, 1), gmael(tabsc2, 2, i2), sh),
                    mymulshfix(gel(Z, 2), gmael(tabsc2, 1, i2), sh));
    if (flcnew)
      tmpc = subfix(mymulshfix(gel(Z, 2), gmael(tabsc2, 2, i2), sh),
                    mulshfix(gel(Z, 1), gmael(tabsc2, 1, i2), sh));
    if (flscnew == 3) Z = mkvec2(tmps, tmpc);
    else Z = flsnew ? tmps : tmpc;
  }
  return Z;
}

GEN
sincosrfix(GEN x, long prec)
{
  pari_sp ltop = avma;
  GEN TABSALL = fixtabs();
  GEN SRES, CRES;
  long m;
  GEN z;
  if (prec > 72)
  {
    GEN s, c;
    gsincos(x, &s, &c, prec);
    return gerepilecopy(ltop, mkvec2(s, c));
  }
  z = sincos2fix(x, prec - 2, TABSALL, 3, &m);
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

GEN
sinrfix(GEN x, long prec)
{
  pari_sp ltop = avma;
  GEN TABSALL = fixtabs();
  GEN SRES;
  long m;
  GEN z;
  if (prec > 72) return gsin(x, prec);
  z = sincos2fix(x, prec - 2, TABSALL, 1, &m);
  SRES = z == gen_1 ? real_1(prec) : fixtor(z);
  return m >= 4 ? gerepileupto(ltop, negr(SRES)) : gerepilecopy(ltop, SRES);
}

GEN
cosrfix(GEN x, long prec)
{
  pari_sp ltop = avma;
  GEN TABSALL = fixtabs();
  GEN CRES;
  long m;
  GEN z;
  if (prec > 72) return gcos(x, prec);
  z = sincos2fix(x, prec - 2, TABSALL, 2, &m);
  CRES = z == gen_1 ? real_1(prec) : fixtor(z);
  return (m >= 2 && m <= 5) ? gerepileupto(ltop, negr(CRES)) : gerepilecopy(ltop, CRES);
}


/*************************** Sinh **************************/

/* For now only small arguments */

static GEN
sinhalgo1(FGEN X, ulong N, GEN TABSUKVK)
{
  long n = (lgefint(X) & 255UL) - 2, i, k;
  GEN UK = gel(TABSUKVK, 1), VK = gel(TABSUKVK, 2);
  ulong m = (long)ceil(sqrt((double)N) / 2) << 1;
  GEN T = makeXpowers(X, m, 1);
  FGEN S;
  S = realzerofix(n, 1);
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

static FGEN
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
sinhrfix(GEN x, long prec)
{
  pari_sp av;
  GEN TABSALL = fixtabs();
  GEN TABSEXP = gel(TABSALL, 2);
  GEN RES = cgetr(prec), TABSUKVK = gel(TABSEXP, 4);
  long n = prec - 2;
  FGEN z, X = rtofix(x, n, 0);
  av = avma; z = sinh0fix(X, TABSUKVK);
  fixtorz(RES, z);
  avma = av; return RES;
}

GEN
powrfix(GEN x, GEN s, long prec)
{
  pari_sp ltop = avma;
  long e = gexpo(s), m, sgn, precnew = e > 0 ? prec + nbits2prec(e) - 2 : prec;
  long ei;
  GEN TABSALL = fixtabs();
  GEN rs = real_i(s), is = imag_i(s), y, C, S, SC, rho;
  FGEN L;
  if (prec > 72) return gpow(x, s, prec);
  L = log1fix(x, precnew - 2, TABSALL, &sgn);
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
    if (expo(rs) > 63) pari_err(e_MISC, "overflow in powrfix");
    X = mulfix(rtofix(rs, n, 1), L0);
    /*    rho = fixtor(exp2fix(X, n, TABSALL, &m)); */
    rho = fixtor(exp2fix(fixtor(X), n, TABSALL, &m));
    if (m) setexpo(rho, expo(rho) + m);
    if (sgn < 0) rho = ginv(rho);
  }
  is = gtofp(is, precnew);
  if (signe(is) < 0) { setsigne(is, 1); sgn = -sgn; }
  ei = expo(is); if (ei > 0) setexpo(is, 0);
  y = fixtor(mulfix(rtofix(is, precnew - 2, 1), L));
  if (ei > 0) setexpo(y, expo(y) + ei);
  if (expo(y) < 32)
  {
    m = (long)floor(gtodouble(y) / (M_PI * 2.));
    if (m) y = subrr(y, mulsr(m, Pi2n(1, prec)));
  }
  else
  {
    GEN gm = floorr(divrr(y, Pi2n(1, prec)));
    y = subrr(y, mulir(gm, Pi2n(1, precnew)));
  }
  SC = gmul(rho, sincosrfix(y, prec));
  S = gel(SC, 1); C = gel(SC, 2);
  if (sgn < 0) togglesign(S);
  return gerepilecopy(ltop, mkcomplex(C, S));
}

/*******************************************************************/
/*                        Riemann--Siegel                          */
/*******************************************************************/

static GEN
smallfact(long n, long sq, GEN V)
{
  GEN M, P, E, S;
  long lfa, p, q, i;

  if (n == 1) return gen_1;
  M = factoru(n); P = gel(M, 1); E = gel(M, 2);
  lfa = lg(P) - 1; p = P[lfa];
  if (p > sq || E[vecsmall_indexmax(E)] > 1) return NULL;
  q = n / p;
  if (q <= sq) S = gmul(gel(V, q), gel(V, p));
  else { S = gen_1; for (i = 1; i <= lfa; i++) S = gmul(S, gel(V, P[i])); }
  return S;
}

/* sum_{1<=n<=N} n^s */

static GEN
parsump_i(GEN F, GEN CC, long q)
{
  GEN c;
  switch (q)
  {
    case 1: c = gen_1; break;
    case 2: c = gel(CC, 4); break;
    case 3: c = gel(CC, 5); break;
    case 4: case 5: c = gel(CC, 6); break;
    default: c = gadd(gel(F, usqrt(q)), gmul(gel(CC, 1), gel(F, usqrt(q >> 1))));
      c = gadd(c, gmul(gel(CC, 2), gel(F, usqrt(q / 3))));
      c = gadd(c, gmul(gel(CC, 3), gel(F, usqrt(q / 6)))); break;
  }
  return c;
}

GEN
parsump(GEN m, GEN V, GEN F, GEN CC, GEN sm)
{
  long N = sm[1], sq = sm[2], d = 6 * itou(m) + 1;
  GEN tmp = smallfact(d, sq, V), S = gen_0;
  if (tmp) S = gmul(parsump_i(F, CC, N / d), tmp);
  d += 4;
  if (d <= N)
  {
    tmp = smallfact(d, sq, V);
    if (tmp) S = gadd(S, gmul(parsump_i(F, CC, N / d), tmp));
  }
  return S;
}

GEN
parsumprimeWboth(GEN gk, GEN s, GEN W1, GEN W2, GEN Nsqprec)
{
  GEN T1, T2 = gen_0, tmp;
  forprime_t iter;
  long k = itou(gk), N = Nsqprec[1], sq = Nsqprec[2], pprec;
  long STEP = Nsqprec[3], prec = Nsqprec[4], p, fl = !gequal0(W2);
  T1 = real_0(prec); if (fl) T2 = real_0(prec);
  pprec = 1; tmp = gen_1;
  u_forprime_init(&iter, k * STEP + sq + 1, minss(N, (k + 1) * STEP + sq));
  while ((p = u_forprime_next(&iter)))
  {
    long Np = N / p;
    GEN pp = sstoQ(p, pprec);
    tmp = gmul(tmp, powrfix(pp, s, prec)); pprec = p;
    T1 = gadd(T1, gmul(gel(W1, Np), tmp));
    if (fl) T2 = gadd(T2, gdiv(gel(W2, Np), gmulsg(p, gconj(tmp))));
  }
  return gcopy(mkvec2(T1, T2));
}

static GEN
sumprimeWboth(long N, long sq, GEN s, long fl, GEN W1, GEN W2, long prec)
{
  GEN S1 = real_0(prec), S2 = fl ? real_0(prec) : gen_0, p1;
  GEN RES = mkvec2(S1, S2);
  parfor_t iter;
  long m = itos(default0("nbthreads", NULL));
  long STEP = maxss(N / (4 * m), 1);
  parfor_init(&iter, gen_0, utoipos((N - 1) / STEP), strtoclosure("parsumprimeWboth", 4, s, W1, W2, mkvecsmall4(N, sq, STEP, prec)));
  while ((p1 = parfor_next(&iter))) RES = gadd(RES, gel(p1, 2));
  return RES;
}

/* sum_{1<=n<=N} n^s and sum_{1<=n<=N} n^{-conj(s)-1} if "both" set,
   otherwise sum_{1<=n<=N} n^s and itself. */
static GEN
sumpowersboth(long N, GEN s, long both, long par, long prec)
{
  pari_sp ltop = avma;
  long sq = usqrt(N), n, p, precp, fl;
  GEN V1 = cgetg(sq + 1, t_VEC), W1 = cgetg(sq + 1, t_VEC);
  GEN F1 = cgetg(sq + 1, t_VEC), V2 = gen_0, W2 = gen_0, F2 = gen_0;
  GEN c2, c3, c6, c12, c123, c1234, CC, tmp;
  GEN c2N = gen_0, c3N = gen_0, c6N = gen_0, c12N = gen_0;
  GEN c123N = gen_0, c1234N = gen_0, CCN = gen_0, S1 = gen_0, S2 = gen_0;
  forprime_t TP;

  fl = both && gcmp(real_i(s), gneg(ghalf));
  if (N < 9)
  {
    if (fl) return mkvec2(vecsum(dirpowers(N, s, prec)), vecsum(dirpowers(N, gneg(gaddsg(1, gconj(s))), prec)));
    else
    {
      GEN tmp = vecsum(dirpowers(N, s, prec));
      return mkvec2(tmp, tmp);
    }
  }
  prec++;
  gel(V1, 1) = gen_1; gel(W1, 1) = gen_1; gel(F1, 1) = gen_1;
  if (fl)
  {
    V2 = cgetg(sq + 1, t_VEC); W2 = cgetg(sq + 1, t_VEC);
    F2 = cgetg(sq + 1, t_VEC);
    gel(V2, 1) = gen_1; gel(W2, 1) = gen_1; gel(F2, 1) = gen_1;
  }
  for (n = 2; n <= sq; n++)
  {
    tmp = gmul(gel(V1, n - 1), powrfix(sstoQ(n, n - 1), s, prec));
    gel(V1, n) = tmp; gel(W1, n) = gadd(gel(W1, n - 1), tmp);
    gel(F1, n) = gadd(gel(F1, n - 1), gsqr(tmp));
    if (fl)
    {
      tmp = ginv(gmulsg(n, gconj(tmp)));
      gel(V2, n) = tmp; gel(W2, n) = gadd(gel(W2, n - 1), tmp);
      gel(F2, n) = gadd(gel(F2, n - 1), gsqr(tmp));
    }
  }
  c2 = gel(V1, 2); c3 = gel(V1, 3); c6 = gmul(c2, c3); c12 = gaddsg(1, c2);
  c123 = gadd(c12, c3); c1234 = gadd(gel(F1, 2), gadd(c2, c3));
  CC = mkvecn(6, c2, c3, c6, c12, c123, c1234);
  if (fl)
  {
    c2N = ginv(gmulsg(2, gconj(c2)));
    c3N = ginv(gmulsg(3, gconj(c3))); c6N = gmul(c2N, c3N);
    c12N =gaddsg(1, c2N); c123N = gadd(c12N, c3N);
    c1234N = gadd(gel(F2, 2), gadd(c2N, c3N));
    CCN = mkvecn(6, c2N, c3N, c6N, c12N, c123N, c1234N);
  }
  if (par)
  {
    GEN RES = sumprimeWboth(N, sq, s, fl, W1, W2, prec);
    S1 = gel(RES, 1); if (fl) S2 = gel(RES, 2);
  }
  else
  {
    precp = 1; tmp = gen_1;
    u_forprime_init(&TP, sq + 1, N);
    while ((p = u_forprime_next(&TP)))
    {
      tmp = gmul(tmp, powrfix(sstoQ(p, precp), s, prec));
      S1 = gadd(S1, gmul(gel(W1, N / p), tmp));
      if (fl) S2 = gadd(S2, gdiv(gel(W2, N / p), gmulsg(p, gconj(tmp))));
      precp = p;
    }
  }
  if (par)
  {
    S1 = gadd(S1, parsum(gen_0, utoipos((N - 1) / 6), strtoclosure("parsump", 4, V1, F1, CC, mkvecsmall2(N, sq))));
    if (fl)
      S2 = gadd(S2, parsum(gen_0, utoipos((N - 1) / 6), strtoclosure("parsump", 4, V2, F2, CCN, mkvecsmall2(N, sq))));
  }
  else
  {
    GEN M1 = mkvecsmall2(N, sq);
    long d;
    for (d = 0; d <= (N - 1) / 6; d++)
    {
      S1 = gadd(S1, parsump(utoipos(d), V1, F1, CC, M1));
      if (fl)
        S2 = gadd(S2, parsump(utoipos(d), V2, F2, CCN, M1));
    }
  }
  if (!fl) S2 = S1;
  return gerepilecopy(ltop, gprec_w(mkvec2(S1, S2), prec - 1));
}

GEN
sumpowers(long N, GEN s, long par, long prec)
{
  pari_sp ltop = avma;
  GEN tmp;
  tmp = sumpowersboth(N, s, 0, par, prec);
  return gerepilecopy(ltop, gel(tmp, 1));
}

static GEN
Maked(long K, GEN sig)
{
  GEN D = cgetg(K + 2, t_VEC), sig2 = gsubsg(1, gmul2n(sig, 1));
  long k;
  gel(D, 1) = mkvec(gen_1);
  for (k = 1; k <= K; k++)
  {
    long k3 = 3 * k, jlim = k3 >> 1, j;
    GEN Ds = cgetg(jlim + 2, t_VEC), tmp;
    GEN De = shallowconcat(zerovec(2), shallowconcat(gel(D, k), zerovec(1)));
    for (j = 0; j <= jlim; j++)
    {
      if ((j << 1) != k3)
      {
        long kj = 3 * k - (j << 1);
        tmp = gadd(gmul2n(gel(De, j + 3), -1), gmul(sig2, gel(De, j + 2)));
        tmp = gdivgs(gsub(tmp, gmulsg((kj << 1) * (kj + 1), gel(De, j + 1))), kj << 1);
      }
      else
      {
        GEN pr = gen_m1;
        long i;
        tmp = gen_0;
        for (i = 1; i <= j; i++)
        { pr = mulsi(2 - 4 * i, pr); tmp = gadd(tmp, gmul(pr, gel(Ds, j + 1 - i))); }
      }
      gel(Ds, j + 1) = tmp;
    }
    gel(D, k + 1) = Ds;
  }
  return D;
}

static long
FindK(GEN sig, GEN T, long bitprec)
{
  double A = log(1.73 * gtodouble(T)), Bp = bitprec * LOG2;
  return (((long)ceil(Bp / (A - log(Bp / A)))) << 1) + 1 + gexpo(sig);
}

static long
FindN(long K, long bitprec)
{
  double Bp = bitprec * LOG2, A;
  /*  return (long)ceil(Bp / (log(2 * Bp / (M_PI * K)) + 1)); */
  Bp += 3 * K * log(2 * Bp); A = log(0.2342 * Bp);
  return (long)ceil(Bp / (A - log(A)));
}

static GEN
Getc(long K, long bitprec)
{
  GEN PW, VE, V, C, E, c1, c2;
  long N = FindN(K, bitprec), j, prec, n;
  E = eulervec(N); C = cgetg(N + 2, t_VEC);
  prec = nbits2prec(bitprec + (long)ceil(3.6 * N) + 32);
  /*  prec = nbits2prec(bitprec + (long)ceil(3.303 * N) + 32); */
  c1 = mkcomplex(gen_0, negr(gmul2n(gsqrt(gen_2, prec), -1)));
  c2 = gmul2n(gexp(gmulsg(3, PiI2n(-3, prec)), prec), -1);
  V = cgetg(2 * N + 2, t_VEC); gel(V, 2 * N + 1) = ginv(mpfactr(2 * N, prec));
  for (j = 2 * N; j >= 1; j--) gel(V, j) = mulsr(j, gel(V, j + 1));
  VE = cgetg(N + 2, t_VEC);
  for (n = 1; n <= N + 1; n++)
    gel(VE, n) = gmul2n(gmul(gel(E, n), gel(V, 2 * n - 1)), 2 * (n - 1));
  PW = gpowers(PiI2n(-1, prec), 2 * N);
  for (n = 0; n <= N; n++)
  {
    GEN S1 = gen_0, S2 = gen_0;
    long j;
    for (j = 0; j <= n; j++)
    {
      S1 = gadd(S1, gmul(gel(V, 2 * j + 1), gel(VE, n - j + 1)));
      S2 = gadd(S2, gmul(gmul(gel(V, n - j + 1), gel(VE, j + 1)), gel(PW, n + j + 1)));
    }
    gel(C, n + 1) = gadd(gmul(gel(PW, 2 * n + 1), gmul(c1, S1)), gmul(c2, S2));
  }
  return mkvec2(bitprecision0(C, bitprec + 32), PW);
}

static GEN
mygmulsg(long a, GEN b)
{ return a ? gmulsg(a, b) : gen_0; }

static GEN
GetD(GEN p, long K, long bitprec)
{
  GEN CPW = Getc(K, bitprec), C = gel(CPW, 1), PW = gel(CPW, 2), Vp;
  GEN Vcp, res;
  long lC = lg(C) - 2, M = 3 * K, j, n;
  res = cgetg(M + 2, t_VEC);
  Vp = gpowers(gsqr(p), lC); Vcp = cgetg(lC + 2, t_VEC);
  for (n = 1; n <= lC + 1; n++) gel(Vcp, n) = gmul(gel(Vp, n), gel(C, n));
  for (j = 0; j <= M; j++)
  {
    gel(res, j + 1) = vecsum(Vcp);
    if (j < M)
      for (n = 1; n <= lC + 1; n++)
        gel(Vcp, n) = gdiv(mygmulsg(2 * n - 2 - j, gel(Vcp, n)), p);
  }
  return mkvec2(res, PW);
}

/* R(s) and R(1-conj(s)) */
static GEN
RiemannSiegel(GEN s, long par, long bitprec)
{
  GEN sig = real_i(s), T = imag_i(s), D1, D2, S1 = gen_0, S2 = gen_0;
  GEN PW, VD, TE, U, a, p, bvec, VDPW, T2PI;
  long K1, K2 = 0, k, N, fl, prec = nbits2prec(bitprec);
  fl = gcmp(sig, ghalf);
  if (fl < 0) sig = gsubsg(1, sig);
  K1 = FindK(sig, T, bitprec); if (fl) K2 = FindK(gsubsg(1, sig), T, bitprec);
  T2PI = gdiv(T, Pi2n(1, prec)); a = gsqrt(T2PI, prec);
  N = itos(gfloor(a)); p = gsubsg(1 + 2 * N, gmul2n(a, 1)); prec++;
  bvec = gpowers(ginv(gmul(gsqr(mppi(prec)), a)), K1);
  VDPW = GetD(p, K1, bitprec); VD = gel(VDPW, 1); PW = gel(VDPW, 2);
  D1 = Maked(K1, sig); if (fl) D2 = Maked(K2, gsubsg(1, sig));
  for (k = 0; k <= K1; k++)
  {
    GEN T1 = gen_0, T2 = gen_0;
    long j;
    for (j = 0; j <= (3 * k) >> 1; j++)
    {
      GEN tmp = gmul(gmul(gel(PW, j + 1), gmael(D1, k + 1, j + 1)), gel(VD, 3 * k - 2 * j + 1));
      T1 = odd(j) ? gsub(T1, tmp) : gadd(T1, tmp);
    }
    S1 = gadd(S1, gmul(gel(bvec, k + 1), T1));
    if (fl && k <= K2)
    {
      for (j = 0; j <= (3 * k) >> 1; j++)
      {
        GEN tmp = gmul(gmul(gel(PW, j + 1), gmael(D2, k + 1, j + 1)), gel(VD, 3 * k - 2 * j + 1));
        T2 = odd(j) ? gsub(T2, tmp) : gadd(T2, tmp);
      }
      S2 = gadd(S2, gmul(gel(bvec, k + 1), T2));
    }
  }
  TE = gsub(gmul(T2PI, gsubgs(glog(T2PI, prec), 1)), sstoQ(1, 8));
  U = gexp(mkcomplex(gen_0, gneg(gmul(mppi(prec), TE))), prec);
  S1 = gmul(gmul(S1, U), gpow(a, gneg(sig), prec));
  if (fl) S2 = gmul(gmul(S2, U), gpow(a, gsubgs(sig, 1), prec));
  if (!odd(N)) { S1 = gneg(S1); if (fl) S2 = gneg(S2); }
  if (fl < 0) { GEN S3 = S1; S1 = S2; S2 = S3; }
  if (!fl) S2 = S1;
  return gprec_w(gadd(mkvec2(S1, S2), sumpowersboth(N, gneg(s), 1, par, prec - 1)), nbits2prec(bitprec));
}

static GEN
Getchis(GEN s, long bitprec)
{
  double T = gtodouble(imag_i(s));
  long prec = nbits2prec(bitprec + (long)(log(T * (log(T) - 1)) / LOG2));
  GEN S = gsub(glngamma(gmul2n(gsubsg(1, s), -1), prec), glngamma(gmul2n(s, -1), prec));
  S = gadd(S, gmul(gsub(s, ghalf), glog(mppi(prec), prec)));
  return gexp(S, prec);
}

GEN
zetaRS(GEN s, long par, long bitprec)
{
  pari_sp ltop = avma;
  GEN chis, sig, T, z, z1, z2;
  long conj, swi = 0, prec = nbits2prec(bitprec), ts = typ(s);

  sig = real_i(s); T = imag_i(s); conj = gsigne(T) < 0;
  if (ts != t_INT && ts != t_REAL && ts != t_FRAC && ts != t_COMPLEX)
    return gzeta(s, prec);
  if (cmpis(gabs(T, prec), 5 * bitprec) < 0)
    return gzeta(s, nbits2prec(bitprec));
  if (conj) { s = gconj(s); T = gneg(T); }
  chis = Getchis(s, bitprec);
  if (gcmp(sig, ghalf) < 0)
  { s = gsubsg(1, gconj(s)); swi = 1; }
  z = RiemannSiegel(s, par, bitprec);
  if (swi) { z1 = gel(z, 2); z2 = gel(z, 1); }
  else { z1 = gel(z, 1); z2 = gel(z, 2); }
  z = gadd(z1, gmul(chis, gconj(z2)));
  if (conj) z = gconj(z);
  return gerepileupto(ltop, z);
}

GEN
zetahardyRS(GEN tau, long par, long bitprec)
{
  pari_sp ltop = avma;
  long prec = nbits2prec(bitprec);
  GEN s, tmp, tmp0, tmp1, tmp2, E, pi = mppi(prec);
  if (!gequal0(imag_i(tau)))
    pari_err_DOMAIN("zetaRShardy", "Im(tau)", "!=", gen_0, tau);
  s = mkcomplex(ghalf, tau); tmp = zetaRS(s, par, bitprec);
  tmp1 = gexp(gmul(gmul2n(tau, -1), gatan(gmul2n(tau, 1), prec)), prec);
  tmp0 = gpow(pi, gneg(gmul2n(s, -1)), prec);
  E = gpow(gnorm(s), ginv(stoi(8)), prec);
  tmp2 = gmul(ggamma(gmul2n(s, -1), prec), E);
  return gerepileupto(ltop, greal(gmul(gmul(gmul(tmp2, tmp1), tmp0), tmp)));
}

