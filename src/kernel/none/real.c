#line 2 "../src/kernel/none/real.c"
/* $Id$

Copyright (C) 2011 The PARI group.

This file is part of the PARI/GP package.

PARI/GP is free software; you can redistribute it and/or modify it under the
terms of the GNU General Public License as published by the Free Software
Foundation. It is distributed in the hope that it will be useful, but WITHOUT
ANY WARRANTY WHATSOEVER.

Check the License for details. You should have received a copy of it, along
with the package; see the file 'COPYING'. If not, write to the Free Software
Foundation, Inc., 59 Temple Place - Suite 330, Boston, MA 02111-1307, USA. */

#define RPRECnumBITS  (TWOPOTBITS_IN_LONG)
#define RPRECMASK ((1UL<<RPRECnumBITS)-1)

/* Return the precision of x, assuming signe(x)==0 */
long
real2_0prec(GEN x) { return HIGHEXPOBIT-(x[1] & EXPOBITS); }

/* Return the word exponent of x */
long
real2_wexpo(GEN x) { return (x[1] & (EXPOBITS&~RPRECMASK))-HIGHEXPOBIT; }

/* Return the number of least-significant mantissa bits to ignore */
long
real2_lostprec(GEN x) { return signe(x)?x[1]&RPRECMASK:0; }

#ifdef PARI_KERNEL_GMP
#define real_MSW(x) ((x)+lg((x))-1)
#define real_LSW(x) ((x)+2)
static void get_mantissa(GEN x, GEN *xp, long *np, long offset)
{
  long e = !*real_MSW(x);
  *xp=x+2+offset;
  *np=lg(x)-2-e-offset;
}

static long real2_bit(GEN x, long n)
{
  long m = n+real2_lostprec(x);
  long l = divsBIL(m), r = remsBIL(m);
  long lx = lg(x)-2;
  return l<lx ? (((ulong)x[l+2])>>r)&1UL:0;
}
INLINE long
expispec(GEN xp, long nx)
{
  return nx*BITS_IN_LONG-(long)bfffo(xp[nx-1])-1;
}

#else
#define real_MSW(x) ((x)+2)
#define real_LSW(x) ((x)+lg((x))-1)
static void get_mantissa(GEN x, GEN *xp, long *np, long offset)
{
  long e = !*real_MSW(x);
  *xp=x+2+e;
  *np=lg(x)-2-e-offset;
}

static long real2_bit(GEN x, long n)
{
  long m = n+real2_lostprec(x);
  long l = divsBIL(m), r = remsBIL(m);
  long lx = lg(x)-2;
  return l<lx ? (((ulong)x[lx+1-l])>>r)&1UL:0;
}
INLINE long
expispec(GEN xp, long nx)
{
  return nx*BITS_IN_LONG-(long)bfffo(xp[0])-1;
}

#endif
#define real_precW(x) int_precW(x)
#define real_nextW(x) int_nextW(x)

/* Return the number of leading zero bits of the mantissa of x */
long
real2_clz(GEN x)
{
  long *m = real_MSW(x);
  return *m ? bfffo(*m) : BITS_IN_LONG + bfffo(*real_precW(m));
}

/* Return the number of trailing zero words of the mantissa of x */
static
long real2_ctzw(GEN x)
{
  GEN xp = real_LSW(x);
  long i=0;
  while(1)
  {
    if (*xp) return i;
    i++; xp = real_nextW(xp);
  }
}

/* Return the bit exponent of x */
long
expo(GEN x) { return signe(x)?real2_wexpo(x) + BITS_IN_LONG -1 - real2_clz(x): -real2_0prec(x); }

/* Return the bit precision of x */
long
realprec(GEN x) { return lg(x)==2 ? 0: bit_accuracy(lg(x))- real2_clz(x) - real2_lostprec(x); }

INLINE GEN
_cgetr(long p) { return cgetg(bitprec2lg(p), t_REAL); }

/* Return 1 if the mantissa must start by a 0 */
int
real2_0padding(long p, long P) { return 2+remsBIL(p-2)+P <= BITS_IN_LONG; }

/* Set least significant P bits of x to 0 */
void
real2_clearlostprec(GEN x, long P)
{
  GEN xp = real_LSW(x);
  *xp &= ~((1UL<<P)-1);
}

void
mantissa_lostprec(long e, long prec, long *P, long *E)
{
  long t = 1 + e - prec;
  *P  = remsBIL(t);
  *E = t - *P;
}

void
set_mantissaspec(GEN rp, GEN mp, long nr, long nm, long prec, long P)
{
  long i, l;
  if (real2_0padding(prec, P)) { *rp=0; rp = real_precW(rp); nr--; }
  l = minss(nm, nr);
  for (i=0; i<l; i++)
  {
    *rp = *mp;
    rp = real_precW(rp);
    mp = int_precW(mp);
  }
  if (l<nr)
  {
    for(  ; i<nr; i++)
    {
      *rp = 0;
      rp = real_precW(rp);
    }
  }
  else
  {
    rp = real_nextW(rp);
    *rp &= ~((1UL<<P)-1);
  }
}

void
set_mantissa(GEN r, GEN m, long prec, long P)
{
  long nr = lg(r)-2, nm = lgefint(m)-2;
  GEN rp = real_MSW(r), mp = int_MSW(m);
  set_mantissaspec(rp, mp, nr, nm, prec, P);
}

INLINE ulong
uabs(long l) { ulong u = (ulong) l; return l<0? -u: u; }

INLINE GEN
rcopy_sign(GEN z, long s) { z = leafcopy(z); setsigne(z,s); return z; }

/*
X=sx*Mx*2^(Ex+N-Bx)
Y=sy*My*2^(Ey+N-By)
Z=X*Y = sx*sy*Mx*My*2^(Ex+Ey+2*N-Bx-By)
sz = sx*sy
Mz = Mx*My\2^Ph
Ez+N-Bz = Ex+Ey+2*N-Bx-By+Ph
Ez = Ex+Ey+N-Bx-By+Bz+Ph
Ez = Ex+Ey+N-By+Ph (if Bz=Bx)
*/

GEN
mulrr(GEN x, GEN y)
{
  long p=realprec(x), py=realprec(y);
  long sx = signe(x), sy = signe(y);
  GEN r, m;
  long ly, s;
  long P, Ph, E;
  GEN  xp, yp;
  long nx,ny;
  if (!sx || !sy) return real_0_bit(expo(x)+expo(y));
  if (p > py) { swap(x,y); lswap(p, py); }
  ly = lg(y)-2;
  get_mantissa(x,&xp,&nx,0); get_mantissa(y,&yp,&ny,0);
  r = _cgetr(p);
  m = muliispec(xp,yp,nx,ny);
  mantissa_lostprec(expi(m), p, &P, &Ph);
  roundi_up(m,&P,&Ph);
  E = real2_wexpo(x) + real2_wexpo(y) + BITS_IN_LONG - ly*BITS_IN_LONG + Ph;
  s = sx; if (sy < 0) s = -s;
  r[1] = evalsigne(s)|evalexpo(E|P);
  set_mantissa(r, m, p, P);
  avma = (pari_sp) r;
  return r;
}

GEN
sqrr(GEN x)
{
  long p=realprec(x);
  GEN r, m;
  long P, Ph, E;
  GEN  xp;
  long nx;
  long lx = lg(x)-2;
  if (!signe(x)) return real_0_bit(2*expo(x));
  get_mantissa(x,&xp,&nx,0);
  r = _cgetr(p);
  m = sqrispec(xp,nx);
  mantissa_lostprec(expi(m), p, &P, &Ph);
  roundi_up(m,&P,&Ph);
  E = 2*real2_wexpo(x) + BITS_IN_LONG - lx*BITS_IN_LONG + Ph;
  r[1] = evalsigne(1)|evalexpo(E|P);
  set_mantissa(r, m, p, P);
  avma = (pari_sp) r;
  return r;
}

GEN
mulir(GEN x, GEN y)
{
  long p=realprec(y);
  long sx = signe(x), sy = signe(y);
  GEN r, m;
  long s;
  long P, Ph, E;
  GEN xp, yp;
  long nx, ny;
  if (!sx) return !sy ? real_0_bit(expo(y)): real_0_bit(expo(y)-realprec(y));
  if (!sy) return real_0_bit(expi(x)+expo(y));
  get_mantissa(y, &yp, &ny,0); xp = x+2; nx = lgefint(x)-2;
  r = _cgetr(p);
  m = muliispec(xp,yp,nx,ny);
  mantissa_lostprec(expi(m), p, &P, &Ph);
  roundi_up(m, &P, &Ph);
  E = real2_wexpo(y) + Ph;
  s = sx; if (sy < 0) s = -s;
  r[1] = evalsigne(s) | evalexpo(E|P);
  set_mantissa(r, m, p, P);
  avma = (pari_sp) r;
  return r;
}

GEN
mulur(ulong x, GEN y)
{
  long p=realprec(y), s=signe(y);
  GEN r, m;
  long P, Ph, E;
  GEN yp;
  long ny;
  if (!x) return !s ? real_0_bit(expo(y)): real_0_bit(expo(y)-realprec(y));
  if (!s) return real_0_bit(expo(y)+expu(x));
  get_mantissa(y, &yp, &ny,0);
  r = _cgetr(p);
  m = muluispec(x,yp,ny);
  mantissa_lostprec(expi(m), p, &P, &Ph);
  roundi_up(m, &P, &Ph);
  E = real2_wexpo(y) + Ph;
  r[1] = evalsigne(s) | evalexpo(E|P);
  set_mantissa(r, m, p, P);
  avma = (pari_sp) r;
  return r;
}

GEN
mulsr(long x, GEN y)
{
  long p=realprec(y), s=signe(y);
  GEN r, m, yp;
  long P, Ph, E;
  long ny;
  ulong ux = uabs(x);
  if (!x) return !s ? real_0_bit(expo(y)): real_0_bit(expo(y)-realprec(y));
  if (!s) return real_0_bit(expo(y)+expu(ux));
  get_mantissa(y, &yp, &ny,0);
  r = _cgetr(p);
  if (x < 0) s = -s;
  m = muluispec(ux,yp,ny);
  mantissa_lostprec(expi(m), p, &P, &Ph);
  roundi_up(m, &P, &Ph);
  E = real2_wexpo(y) + Ph;
  r[1] = evalsigne(s)|evalexpo(E|P);
  set_mantissa(r, m, p, P);
  avma = (pari_sp) r;
  return r;
}

/*
X=sx*Mx*2^(Ex+N-Bx)
Y=sy*My*2^(Ey+N-By)

Mx*2^d=Q*My+R
Z=X/Y = sx*sy*Mz*2^(Ex-Ey-Bx+By-d)
sz = sx*sy
Mz = Q\2^Ph
Ez+N-Bz = Ex-Ey-Bx+By+Ph-d
Ez = Ex-Ey-N+Bz-Bx+By+Ph-d
*/

GEN
divrr(GEN x, GEN y)
{
  long px=realprec(x), py=realprec(y), p = minss(px, py);
  long sx = signe(x), sy = signe(y);
  GEN r, m;
  long d, lr;
  long P, Ph, E;
  GEN xp, yp;
  long nx,ny;
  long lx = lg(x)-2, ly = lg(y)-2;
  if (!sy) pari_err(e_INV);
  if (!signe(x)) return real_0_bit(expo(x) - expo(y));
  get_mantissa(x,&xp,&nx,0); get_mantissa(y,&yp,&ny,0);
  r = _cgetr(p); d = ly * BITS_IN_LONG; lr = lg(r)-2;
  m = divii(shiftispec(xp,nx,d), icopyspec(yp,ny));
  mantissa_lostprec(expi(m), p, &P, &Ph);
  roundi_up(m, &P, &Ph);
  E = real2_wexpo(x) - real2_wexpo(y) - BITS_IN_LONG + (lr-lx+ly)*BITS_IN_LONG - d + Ph;
  if (sy < 0) sx = -sx;
  r[1] = evalsigne(sx) | evalexpo(E|P);
  set_mantissa(r, m, p, P);
  avma = (pari_sp) r;
  return r;
}

GEN
invr(GEN x)
{
  pari_sp av = avma;
  return gerepileupto(av, divrr(real_1(realprec(x)),x));
}

GEN
divri(GEN x, GEN y)
{
  long p=realprec(x), s=signe(x), sy=signe(y);
  GEN r, m;
  long ly;
  long P, Ph, E;
  GEN xp;
  long nx;
  if (!sy) pari_err(e_INV);
  if (!s) return real_0_bit(expo(x) - expi(y));
  ly = (lgefint(y)-2)*BITS_IN_LONG;
  get_mantissa(x,&xp,&nx,0);
  r = _cgetr(p);
  m = divii(shiftispec(xp, nx, ly), y);
  mantissa_lostprec(expi(m), p, &P, &Ph);
  roundi_up(m, &P, &Ph);
  E = real2_wexpo(x) - ly + Ph;
  if (sy < 0) s = -s;
  r[1] = evalsigne(s) | evalexpo(E|P);
  set_mantissa(r, m, p, P);
  avma = (pari_sp) r;
  return r;
}

GEN
divru(GEN x, ulong y)
{
  long p=realprec(x);
  ulong us = (ulong)x[1]&SIGNBITS;
  GEN r, m;
  long P, Ph, E;
  GEN xp;
  long nx;
  ulong rem;
  if (!y) pari_err(e_INV);
  if (!us) return real_0_bit(expo(x) - expu(y));
  get_mantissa(x,&xp,&nx,0);
  r = _cgetr(p);
  m = diviu_rem(shiftispec(xp, nx, BITS_IN_LONG), y, &rem);
  mantissa_lostprec(expi(m), p, &P, &Ph);
  roundi_up(m, &P, &Ph);
  E = real2_wexpo(x) - BITS_IN_LONG + Ph;
  r[1] = us | evalexpo(E|P);
  set_mantissa(r, m, p, P);
  avma = (pari_sp) r;
  return r;
}

GEN
divrs(GEN x, long y)
{
  long p=realprec(x), s=signe(x);
  GEN r, m;
  long P, Ph, E;
  GEN xp;
  ulong uy = uabs(y);
  long nx;
  ulong rem;
  if (!y) pari_err(e_INV);
  if (y < 0) s = -s;
  if (!s) return real_0_bit(expo(x) - expu(uy));
  get_mantissa(x,&xp,&nx,0);
  r = _cgetr(p);
  m = diviu_rem(shiftispec(xp, nx, BITS_IN_LONG), uy, &rem);
  mantissa_lostprec(expi(m), p, &P, &Ph);
  roundi_up(m, &P, &Ph);
  E = real2_wexpo(x) - BITS_IN_LONG + Ph;
  r[1] = evalsigne(s) | evalexpo(E|P);
  set_mantissa(r, m, p, P);
  avma = (pari_sp) r;
  return r;
}

INLINE GEN
div0r(GEN x) { return real_0_bit(- realprec(x) - expo(x)); }

GEN
divir(GEN x, GEN y)
{
  GEN z;
  long p = realprec(y);
  pari_sp av;

  if (!signe(y)) pari_err(e_INV);
  if (!signe(x)) return div0r(y);
  z = cgetr(p); av = avma;
  affrr(divrr(itor(x, p+BITS_IN_LONG), y), z);
  avma = av; return z;
}

GEN
divur(ulong x, GEN y)
{
  pari_sp av;
  long p = realprec(y);
  GEN z;

  if (!signe(y)) pari_err(e_INV);
  if (!x) return div0r(y);
  if (p > INVNEWTON_LIMIT) {
    av = avma; z = invr(y);
    if (x == 1) return z;
    return gerepileuptoleaf(av, mulur(x, z));
  }
  z = cgetr(p); av = avma;
  affrr(divrr(utor(x,p+BITS_IN_LONG), y), z);
  avma = av; return z;
}

GEN
divsr(long x, GEN y)
{
  pari_sp av;
  long p = realprec(y);
  GEN z;

  if (!signe(y)) pari_err(e_INV);
  if (!x) return div0r(y);
  if (p > INVNEWTON_LIMIT) {
    av = avma; z = invr(y);
    if (x == 1) return z;
    if (x ==-1) { togglesign(z); return z; }
    return gerepileuptoleaf(av, mulsr(x, z));
  }
  z = cgetr(p); av = avma;
  affrr(divrr(stor(x,p+BITS_IN_LONG), y), z);
  avma = av; return z;
}

/*
X=Mx*2^(Ex+N-Bx)
Z=2^n*X= 2^n*Mx*2^(Ex+N-Bx)
Mz = Mx*2^d\2^Ph
Ez+N-Bz = Ex+N-Bx+n-d+Ph
Ez = Ex-Bx+Bz+n-d+Ph
Ez = Ex+n-d+Ph if Bx=Bz
*/

GEN
shiftr(GEN x, long n)
{
  long p = realprec(x);
  GEN r, m;
  long P, Ph, E;
  GEN xp;
  long nx,l;
  long d = n&(BITS_IN_LONG-1);
  get_mantissa(x,&xp,&nx,0);
  r = cgetg_copy(x,&l);
  m = shiftispec(xp, nx, d);
  mantissa_lostprec(expi(m), p, &P, &Ph);
  E = real2_wexpo(x) + n - d + Ph;
  r[1] = ((ulong)x[1]&SIGNBITS) | evalexpo(E|P);
  set_mantissa(r, m, p, P);
  avma = (pari_sp) r;
  return r;
}

void
shiftr_inplace(GEN x, long n)
{
  long E = real2_wexpo(x), P = real2_lostprec(x);
  E += shiftispec_inplace(x+2, lg(x)-2, n, P);
  P = remsBIL(P+n);
  x[1] = ((ulong)x[1]&SIGNBITS) | evalexpo(E|P);
}

void
setexpo(GEN x, long n)
{
  if (!signe(x))
    x[1] = evalexpo(n);
  else
    shiftr_inplace(x, n-expo(x));
}

/*
Mx*2^d=Q^2+R
Z=sqrt(X)= Q*2^((Ex+N-Bx-d)/2)
Mz = Q\2^Ph
Ex+N-Bx-d = 2 * u + v   | 2^BIL/u
Ez+N-Bz = u+Ph
Ez = u+Ph-N+Bz
*/

GEN
sqrtr_abs(GEN x)
{
  long p = realprec(x);
  GEN r, m;
  long lr;
  long P, Ph, E;
  GEN xp;
  long nx;
  long lx = lg(x) -2;
  long d = lx * BITS_IN_LONG;
  long u = (real2_wexpo(x) + BITS_IN_LONG - lx*BITS_IN_LONG - d)>>1;
  long v = u&BITS_IN_HALFULONG;
  get_mantissa(x,&xp,&nx,0);
  r = _cgetr(p); lr = lg(r)-2;
  m = sqrti(shiftispec(xp, nx, d));
  if (v) m = shifti(m, v);
  mantissa_lostprec(expi(m), p, &P, &Ph);
  roundi_up(m, &P, &Ph);
  E = u-v-BITS_IN_LONG+lr*BITS_IN_LONG+Ph;
  r[1]= evalsigne(1)|evalexpo(E|P);
  set_mantissa(r, m, p, P);
  avma = (pari_sp) r;
  return r;
}

/*
X=Mx*2^(Ex+N-Bx)
Y=My*2^(Ey+N-By)
o  = (Ex-Bx)-(Ey-By)
X+Y=(Mx+My*2^-o)*2^(Ex+N-Bx)
Z=Mz*2^(Ez+N-Bz)
Ez+N-Bz = Ex+N-Bx
Ez = Ex-Bx+Bz

*/

GEN
addrr_sign(GEN x, long sx, GEN y, long sy)
{
  pari_sp av = avma;
  long px=realprec(x), py=realprec(y), p, s;
  GEN r, m;
  long lx = lg(x)-2, ly = lg(y)-2, lr, offset;
  long P, Ph, E;
  long Ex = real2_wexpo(x), Ey = real2_wexpo(y);
  long ex = expo(x), ey = expo(y);
  GEN xp, yp;
  long nx,ny;
  if (!sy)
  {
    long e = ex-ey;
    GEN z;
    if (!sx)
    {
      if (e < 0) ex = ey;
      return real_0_bit(ex);
    }
    if (e <= 0) return real_0_bit(ey);
    z = rtor(x, minss(px,e)); setsigne(z,sx); return z;
  }
  if (!sx)
  {
    long e = ey-ex;
    GEN z;
    if (e <= 0) return real_0_bit(ex);
    z = rtor(y, minss(py,e)); setsigne(z,sy); return z;
  }

  if (ey > ex) { swap(x,y); lswap(sx, sy); lswap(px, py); lswap(ex, ey); lswap(Ex, Ey); lswap(lx, ly); }
  offset = (divsBIL(Ex)-lx)-(divsBIL(Ey)-ly);
  get_mantissa(x,&xp,&nx,0); get_mantissa(y,&yp,&ny,offset);
  p = minss(px, py+ex-ey); s = sx;
  if (ny<=0) { GEN z = rtor(x,p); setsigne(z, sx); return z; }
  av = avma; (void) new_chunk(bitprec2lg(p));
  if (sx==sy)
    m = addiispec(xp,yp,nx,ny);
  else
  {
    long em, ix = maxss(expispec(xp,nx), expispec(yp,ny));
    long sm = cmpiispec(xp,yp,nx,ny);
    if (!sm) { avma = av; return real_0_bit(ex-p); }
    m = sm>0 ? subiispec(xp,yp,nx,ny): subiispec(yp,xp,ny,nx);
    em = expi(m);
    if (em+1<ix)
    {
      long op = p;
      p -= ix-(em+1);
      if (p < 1) { avma = av; return real_0_bit(ex-op); }
    }
    if (sm<0) s=-s;
  }
  avma = av;
  r = _cgetr(p); lr = lg(r)-2;
  mantissa_lostprec(expi(m), p, &P, &Ph);
  E = Ex + BITS_IN_LONG*lr-BITS_IN_LONG*lx + Ph;
  r[1] = evalsigne(s)|evalexpo(E|P);
  set_mantissa(r, m, p, P);
  if (realprec(r)!=p) pari_err_BUG("addrr_sign");
  return r;
}

GEN
addsr_sign(long x, GEN y, long sy)
{
  GEN z;
  if (!x) return rcopy_sign(y, sy);
  if (!sy)
  {
    long ey = expo(y), e = expu(uabs(x))-ey;
    if (e > 0) return stor(x,e);
    else return real_0_bit(ey);
  }
  z = stor(x,realprec(y)+BITS_IN_LONG);
  return addrr_sign(z, signe(z), y, sy);
}

GEN
addir_sign(GEN x, long sx, GEN y, long sy)
{
  GEN z;
  if (!sx) return rcopy_sign(y,sy);
  if (!sy)
  {
    long ey = expo(y), e = expi(x)-ey;
    if (e>0) { GEN z = itor(x,e); setsigne(z, sx); return z; }
    return real_0_bit(ey);
  }
  z = itor(x,realprec(y));
  return addrr_sign(z, sx, y, sy);
}

static void
aff0r(long e, GEN r)
{
  long l = lg(r), prec = realprec(r);
  long nr = l-2, z = BITS_IN_LONG*nr-prec;
  GEN rp = real_MSW(r);
  r[1] = evalsigne(0) | evalexpo(e);
  if (z<BITS_IN_LONG)
    *rp=HIGHBIT>>z;
  else
  {
    *rp= 0;
    rp = real_precW(rp);
    *rp= HIGHBIT>>(z-BITS_IN_LONG);
  }
}

void
roundr_up(GEN r, long *P, long *Ph)
{
  if (roundispec_up(r+2,lg(r)-2,P,Ph))
  {
    shiftipspec_right(r+2,lg(r)-2,BITS_IN_LONG);
    *real_MSW(r)=0;
  }
}

void
affrr(GEN x, GEN r)
{
  long p = realprec(r), px = realprec(x);
  GEN  xp, rp;
  long E, P, Ph;
  long lr = lg(r)-2, lx = lg(x)-2;
  ulong sb = (ulong)x[1] & SIGNBITS;
  if (p<=0) pari_err(e_MISC,"invalid affect");
  if (!sb) { aff0r(expo(x), r); return; }
  mantissa_lostprec(lx*BITS_IN_LONG-real2_clz(x)-1,p,&P,&Ph);
  E = real2_wexpo(x) + (lr-lx)*BITS_IN_LONG;
  xp = real_MSW(x); rp = real_MSW(r);
  if (!*xp) { xp = real_precW(xp); lx--; }
  set_mantissaspec(rp, xp, lr, lx, p, P);
  if (p < px && real2_bit(x,px-p-1))
    roundr_up(r,&P,&Ph);
  E += Ph;
  r[1] = sb|evalexpo(E|P);
  if (realprec(r)!=p) pari_err(e_MISC,"affrr");
}

void
affir(GEN m, GEN r)
{
  long p = realprec(r), px = expi(m)+1;
  long P, Ph, E;
  long nr = lg(r) - 2;
  ulong sb = (ulong)m[1] & SIGNBITS;
  if (p<=0) pari_err(e_MISC,"invalid affect");
  if (!sb) { aff0r(-p, r); return; }
  mantissa_lostprec(px-1, p, &P, &Ph);
  E = nr*BITS_IN_LONG - BITS_IN_LONG;
  set_mantissa(r, m, p, P);
  if (p < px && int_bit(m,px-p-1))
    roundr_up(r,&P,&Ph);
  E += Ph;
  r[1] = sb|evalexpo(E|P);
  if (realprec(r)!=p) pari_err(e_MISC,"affir");
}

void
affur(ulong m, GEN r)
{
  long p = realprec(r), px = expu(m)+1;
  long P, Ph, E;
  long nr = lg(r) - 2;
  if (p<=0) pari_err(e_MISC,"invalid affect");
  if (!m) { aff0r(-p, r); return; }
  mantissa_lostprec(px-1, p, &P, &Ph);
  E = nr*BITS_IN_LONG - BITS_IN_LONG;
  set_mantissaspec(real_MSW(r), (long*) &m, nr, 1, p, P);
  if (p < px && ((m>>(px-p-1))&1UL))
    roundr_up(r,&P,&Ph);
  E += Ph;
  r[1]= evalsigne(1)|evalexpo(E|P);
  if (realprec(r)!=p) pari_err(e_MISC,"affur");
}

void
affsr(long s, GEN r)
{
  ulong m = uabs(s);
  long p = realprec(r), px = expu(m)+1;
  long P, Ph, E;
  long nr = lg(r) - 2;
  if (p<=0) pari_err(e_MISC,"invalid affect");
  if (!m) { aff0r(-p, r); return; }
  mantissa_lostprec(px-1, p, &P, &Ph);
  E = nr*BITS_IN_LONG - BITS_IN_LONG;
  set_mantissaspec(real_MSW(r), (long*) &m, nr, 1, p, P);
  if (p < px && ((m>>(px-p-1))&1UL))
    roundr_up(r,&P,&Ph);
  E += Ph;
  r[1]= evalsigne(s>0? 1: -1)|evalexpo(E|P);
  if (realprec(r)!=p) pari_err(e_MISC,"affsr");
}

void
affrr_fixlg(GEN y, GEN z)
{
  long py = realprec(y), pz = realprec(z);
  long lz = lg(z);
  if (signe(y) && py <= pz)
  {
    cgetr_inplace(z, py);
    stackdummy((pari_sp)(z+lz),(pari_sp)(z+lg(z)));
  }
  affrr(y, z);
}

int
cmprr(GEN x, GEN y)
{
  const long sx = signe(x), sy = signe(y);
  long ex,ey,lx,ly,lz,i;
  GEN xp, yp;

  if (sx<sy) return -1;
  if (sx>sy) return 1;
  if (!sx) return 0;

  ex = expo(x); ey = expo(y);
  if (ex>ey) return sx;
  if (ex<ey) return -sx;

  lx=lg(x); ly=lg(y);
  xp = real_MSW(x); yp = real_MSW(y);
  if (*xp==0) { xp = real_precW(xp); lx--; }
  if (*yp==0) { yp = real_precW(yp); ly--; }
  lz = minss(lx,ly);
  for(i=2; i<lz && *xp==*yp; i++) { xp = real_precW(xp); yp = real_precW(yp); }
  if (i<lz) return (ulong)*xp > (ulong)*yp ? sx : -sx;
  if (lx>=ly)
  {
    while (i<lx && !*xp) { xp = real_precW(xp); i++; }
    return (i==lx) ? 0 : sx;
  }
  while (i<ly && !*yp) { yp = real_precW(yp); i++; }
  return (i==ly) ? 0 : -sx;
}

GEN
truncr(GEN x)
{
  long e,s,n,nx;
  GEN xp;

  if ((s=signe(x)) == 0 || (e=expo(x)) < 0) return gen_0;
  if (e >= realprec(x)) pari_err(e_PREC, "truncr (precision loss in truncation)");

  n = lg(x)-2-!*real_MSW(x)-nbits2nlong(e+1);
  get_mantissa(x, &xp, &nx, n);
  x = icopyspec(xp, nx);
  if (s<0) setsigne(x,s);
  return x;
}

GEN
floorr(GEN x)
{
  long e,n,nx;
  GEN xp;

  if (signe(x) >= 0) return truncr(x);
  if ((e=expo(x)) < 0) return gen_m1;
  if (e >= realprec(x)) pari_err(e_PREC, "floorr (precision loss in truncation)");

  n = lg(x)-2-!*real_MSW(x)-nbits2nlong(e+1);
  get_mantissa(x, &xp, &nx, n);
  x = real2_ctzw(x)<n ? adduispec(1, xp, nx) : icopyspec(xp, nx);
  setsigne(x, -1);
  return x;
}

GEN
mantissa2nr(GEN x, long n)
{
  GEN xp;
  long nx;
  long s = signe(x);
  long P = real2_lostprec(x);
  get_mantissa(x,&xp,&nx,0);
  x = shiftispec(xp, nx, n-P);
  if (signe(x) && s<0) setsigne(x,s);
  return x;
}

GEN
real2n(long n, long prec)
{
  long e = remsBIL(n);
  GEN r = _cgetr(prec);
  GEN m = utoi(1UL<<e);
  long P, Ph, E, nr = lg(r)-2;
  mantissa_lostprec(e, prec, &P, &Ph);
  E = (n-e) +  nr*BITS_IN_LONG - BITS_IN_LONG + Ph;
  r[1] = evalsigne(1) | evalexpo(E|P);
  set_mantissa(r, m, prec, P);
  avma = (pari_sp) r;
  return r;
}

GEN
real_1(long prec)
{
  GEN r = _cgetr(prec);
  long P, Ph, E, nr = lg(r)-2;
  mantissa_lostprec(0, prec, &P, &Ph);
  E = nr*BITS_IN_LONG - BITS_IN_LONG + Ph;
  r[1] = evalsigne(1) | evalexpo(E|P);
  set_mantissa(r, gen_1, prec, P);
  avma = (pari_sp) r;
  return r;
}

GEN
real_m1(long prec)
{
  GEN r = _cgetr(prec);
  long P, Ph, E, nr = lg(r)-2;
  mantissa_lostprec(0, prec, &P, &Ph);
  E = nr*BITS_IN_LONG - BITS_IN_LONG + Ph;
  r[1] = evalsigne(-1) | evalexpo(E|P);
  set_mantissa(r, gen_1, prec, P);
  avma = (pari_sp) r;
  return r;
}

void
cgetr_inplace(GEN r, long prec)
{
  long l = bitprec2lg(prec);
  long nr = l-2, z = BITS_IN_LONG*nr-prec;
  GEN rp;
  r[0] = evaltyp(t_REAL) | evallg(l);
  r[1] = evalsigne(1) | evalexpo(0);
  rp = real_MSW(r);
  if (z<BITS_IN_LONG)
    *rp=HIGHBIT>>z;
  else
  {
    *rp= 0;
    rp = real_precW(rp);
    *rp= HIGHBIT>>(z-BITS_IN_LONG);
  }
}

GEN
cgetr(long prec)
{
  GEN r = _cgetr(prec);
  cgetr_inplace(r, prec);
  return r;
}

GEN
cgetr_block(long prec)
{
  GEN b = newblock(bitprec2lg(prec));
  cgetr_inplace(b, prec);
  return b;
}

void
setprec(GEN x, long prec)
{
  GEN z = gcopy(x);
  cgetr_inplace(x, prec);
  affrr(z,x);
  avma = (pari_sp) (z+lg(z));
}

/* assume x != 0, is |x| == 2^n ? */
int
absrnz_equal2n(GEN x)
{
  GEN xp = real_MSW(x);
  long nx = lg(x)-2;
  if (!*xp) { xp = real_precW(xp); nx--; }
  if (*xp != 1UL<<expu(*xp)) return 0;
  while (--nx)
  {
    xp = real_precW(xp);
    if (*xp) return 0;
  }
  return 1;
}

static ulong
real_head(GEN x)
{
  GEN xp = real_MSW(x);
  long nx = lg(x)-2;
  ulong off, a;
  if (!*xp) { xp = real_precW(xp); nx--; }
  off = bfffo(*xp);
  a = ((ulong)*xp) << off;
  if (nx > 1)
  {
    xp = real_precW(xp);
    if (off)
      a |= ((ulong)*xp) >> (BITS_IN_LONG-off);
  }
  return a;
}

/* assume x != 0 and x t_REAL, return an approximation to log2(|x|) */
double
dbllog2r(GEN x)
{ return log2((double)real_head(x)) + (double)(expo(x) - (BITS_IN_LONG-1)); }

#ifdef LONG_IS_64BIT
double
rtodbl(GEN x)
{
  long ex,s=signe(x);
  ulong a;
  union { double f; ulong i; } fi;
  const int mant_len = 52;  /* mantissa bits (excl. hidden bit) */
  const int exp_mid = 0x3ff;/* exponent bias */
  const int expo_len = 11; /* number of bits of exponent */

  if (!s || (ex=expo(x)) < - exp_mid) return 0.0;
  a = real_head(x);
  /* start by rounding to closest */
  a = (a & (HIGHBIT-1)) + 0x400;
  if (a & HIGHBIT) { ex++; a = 0; }
  if (ex >= exp_mid) pari_err(e_OVERFLOW,"t_REAL->double conversion");
  fi.i = ((ex + exp_mid) << mant_len) | (a >> expo_len);
  if (s<0) fi.i |= HIGHBIT;
  return fi.f;
}

GEN
dbltor(double x)
{
  GEN z;
  union { double f; ulong i; } fi;
  const int mant_len = 52;  /* mantissa bits (excl. hidden bit) */
  const int exp_mid = 0x3ff;/* exponent bias */
  long e, prec = mant_len+1;
  ulong A;

  if (x==0.) return real_0_bit(-exp_mid);
  fi.f = x;
  A = fi.i & ((1UL<<mant_len)-1);
  e = ((fi.i & (HIGHBIT-1)) >> mant_len) - exp_mid;
  if (e == exp_mid+1) pari_err(e_MISC, "NaN or Infinity in dbltor");
  if (e == -exp_mid)
  { /* unnormalized values */
    long sh = bfffo(A)-(64-mant_len);
    e-= sh-1; prec -= sh+1;
    A <<= sh;
  }
  else
    A |= 1UL<<mant_len;
  z = stor(A, prec);
  shiftr_inplace(z, e-mant_len);
  setsigne(z, x<0? -1: 1);
  return z;
}

#else

#if   PARI_DOUBLE_FORMAT == 1
#  define INDEX0 1
#  define INDEX1 0
#elif PARI_DOUBLE_FORMAT == 0
#  define INDEX0 0
#  define INDEX1 1
#endif

double
rtodbl(GEN x)
{
  long ex,s=signe(x),nx=lg(x)-2;
  ulong a,b,k,off;
  union { double f; ulong i[2]; } fi;
  const int mant_len = 52;  /* mantissa bits (excl. hidden bit) */
  const int exp_mid = 0x3ff;/* exponent bias */
  const int expo_len = 11; /* number of bits of exponent */
  const int shift = mant_len-32;
  GEN xp;

  if (!s || (ex=expo(x)) < - exp_mid) return 0.0;
  xp = real_MSW(x);
  if (!*xp) { xp = real_precW(xp); nx--; }
  /* start by rounding to closest */
  off = bfffo(*xp);
  a = ((ulong)*xp) << off;
  a &= HIGHBIT-1;
  if (nx > 1)
  {
    xp = real_precW(xp);
    if (off)
      a |= ((ulong)*xp) >> (BITS_IN_LONG-off);
    b = ((ulong)*xp) << off;
    if (nx > 2)
    {
      xp = real_precW(xp);
      if (off)
        b |= ((ulong)*xp) >> (BITS_IN_LONG-off);
    }
    b += 0x400UL; if (b < 0x400UL) a++;
    if (a & HIGHBIT) { ex++; a=0; }
  }
  else b = 0;
  if (ex >= exp_mid) pari_err(e_OVERFLOW,"t_REAL->double conversion");
  ex += exp_mid;
  k = (a >> expo_len) | (ex << shift);
  if (s<0) k |= HIGHBIT;
  fi.i[INDEX0] = k;
  fi.i[INDEX1] = (a << (BITS_IN_LONG-expo_len)) | (b >> expo_len);
  return fi.f;
}

GEN
dbltor(double x)
{
  GEN z;
  union { double f; ulong i[2]; } fi;
  const int mant_len = 52;  /* mantissa bits (excl. hidden bit) */
  const int exp_mid = 0x3ff;/* exponent bias */
  const int shift = mant_len-32;
  long e, prec = 53;
  ulong A, B, hi, lo;
  if (x==0.) return real_0_bit(-exp_mid);
  fi.f = x;
  A = fi.i[INDEX0];
  B = fi.i[INDEX1];
  e = ((A & (HIGHBIT-1)) >> shift) - exp_mid;
  if (e == exp_mid+1) pari_err(e_MISC, "NaN or Infinity in dbltor");
  A &= (1UL<<shift)-1;
  if (e == -exp_mid)
  { /* unnormalized values */
    long sh;
    if (A)
    {
      sh = bfffo(A);
      e -= sh-1; prec -= sh+1;
      hi = (A << sh) | (B >> (32-sh));
      lo = B << sh;
    }
    else
    {
      sh = bfffo(B); /* B != 0 */
      e -= sh-1 + 32; prec -= sh+1 + 32;
      hi = B << sh;
      lo = 0;
    }
  }
  else
  {
    lo = B;
    hi = A | (1UL<<shift);
  }
  z = cgetr(prec);
  affir(uutoi(hi,lo), z);
  shiftr_inplace(z, e-mant_len);
  setsigne(z, x<0? -1: 1);
  avma = (pari_sp) z;
  return z;
}
#endif
