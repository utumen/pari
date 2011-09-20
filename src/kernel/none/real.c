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
real2_lostprec(GEN x) { return x[1]&RPRECMASK; }

#ifdef PARI_KERNEL_GMP
#define real_MSW(x) ((x)+lg((x))-1)
#define real_LSW(x) ((x)+2)
static void get_mantissa(GEN x, GEN *xp, long *np, long offset)
{
  long e = !*real_MSW(x);
  *xp=x+2+offset;
  *np=lg(x)-2-e-offset;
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

/* Return the bit exponent of x */
long
expo(GEN x) { return signe(x)?real2_wexpo(x) + BITS_IN_LONG -1 - real2_clz(x): -real2_0prec(x); }

/* Return the bit precision of x */
long
realprec(GEN x) { return signe(x)?bit_accuracy(lg(x))- real2_clz(x) - real2_lostprec(x):real2_0prec(x); }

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

/* Multiply x by 2 in place */
GEN
real2_mul2_ip(GEN y)
{
  GEN x = rcopy(y);
  long l = lg(x)-2;
  long P = real2_lostprec(x);
  x[1]++;
  if (P<BITS_IN_LONG-1)
    shift_left(x+2,y+2,0,l-1,0,1);
  else
  {
    shift_left(x+3,y+2,0,l-2,0,1);
    x[l+1]|=((ulong)y[l+1])>>(BITS_IN_LONG-1);
    x[2]=0;
  }
  return x;
}

/*divide x by 2 in place */
GEN
real2_div2_ip(GEN y)
{
  GEN x = rcopy(y);
  long l = lg(x)-2;
  long P = real2_lostprec(x);
  if (P)
  {
    x[1]--;
    shift_right(x+2,y+2,0,l,0,1);
  }
  else
  {
    x[1]--;
    shift_left(x+2,y+2,0,l-1,0,BITS_IN_LONG-1);
  }
  return x;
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
  GEN xp, yp;
  long nx,ny;
  if (p > py) { swap(x,y); lswap(p, py); }
  if (!sx || !sy) return real_0(p);
  ly = lg(y)-2;
  get_mantissa(x,&xp,&nx,0); get_mantissa(y,&yp,&ny,0);
  r = _cgetr(p);
  m = muliispec(xp,yp,nx,ny);
  m = addii(m,int2n(expi(m)-p)); /* Round to nearest */
  mantissa_lostprec(expi(m), p, &P, &Ph);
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
  get_mantissa(x,&xp,&nx,0);
  r = _cgetr(p);
  m = sqrispec(xp,nx);
  m = addii(m,int2n(expi(m)-p)); /* Round to nearest */
  mantissa_lostprec(expi(m), p, &P, &Ph);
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
  long ly, s;
  long P, Ph, E;
  GEN xp, yp;
  long nx, ny;
  if (!sx || !sy) return real_0(p);
  ly = lg(y)-2;
  get_mantissa(y, &yp, &ny,0); xp = x+2; nx = lgefint(x)-2;
  r = _cgetr(p);
  m = muliispec(xp,yp,nx,ny);
  m = addii(m,int2n(expi(m)-p)); /* Round to nearest */
  mantissa_lostprec(expi(m), p, &P, &Ph);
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
  long ly;
  long P, Ph, E;
  GEN yp;
  long ny;
  if (!x || !s) return real_0(p);
  ly = lg(y)-2;
  get_mantissa(y, &yp, &ny,0);
  r = _cgetr(p);
  m = muluispec(x,yp,ny);
  m = addii(m,int2n(expi(m)-p)); /* Round to nearest */
  mantissa_lostprec(expi(m), p, &P, &Ph);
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
  GEN r, m;
  long ly, ux =(ulong) x;
  long P, Ph, E;
  GEN yp;
  long ny;
  if (!x || !s) return real_0(p);
  ly = lg(y)-2;
  get_mantissa(y, &yp, &ny,0);
  r = _cgetr(p);
  if (x<0) { s=-s; ux = -ux; }
  m = muluispec(ux,yp,ny);
  m = addii(m,int2n(expi(m)-p)); /* Round to nearest */
  mantissa_lostprec(expi(m), p, &P, &Ph);
  E = real2_wexpo(y) + Ph;
  r[1]= evalsigne(s)|evalexpo(E|P);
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
  GEN r, m;
  long s, d, lr;
  long P, Ph, E;
  GEN xp, yp;
  long nx,ny;
  long lx = lg(x) -2, ly = lg(y)-2;
  get_mantissa(x,&xp,&nx,0); get_mantissa(y,&yp,&ny,0);
  r = _cgetr(p); d = ly * BITS_IN_LONG; lr = lg(r)-2;
  m = divii(shiftispec(xp,nx,d), icopyspec(yp,ny));
  m = addii(m,int2n(expi(m)-p)); /* Round to nearest */
  mantissa_lostprec(expi(m), p, &P, &Ph);
  E = real2_wexpo(x) - real2_wexpo(y) - BITS_IN_LONG + (lr-lx+ly)*BITS_IN_LONG - d + Ph;
  s = signe(x); if (signe(y) < 0) s = -s;
  r[1] = evalsigne(s) | evalexpo(E|P);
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
  long p=realprec(x);
  GEN r, m;
  long ly, s;
  long P, Ph, E;
  GEN xp;
  long nx;
  ly = (lgefint(y)-2)*BITS_IN_LONG;
  get_mantissa(x,&xp,&nx,0);
  r = _cgetr(p);
  m = divii(shiftispec(xp, nx, ly), y);
  m = addii(m,int2n(expi(m)-p)); /* Round to nearest */
  mantissa_lostprec(expi(m), p, &P, &Ph);
  E = real2_wexpo(x) - ly + Ph;
  s = signe(x); if (signe(y) < 0) s = -s;
  r[1] = evalsigne(s) | evalexpo(E|P);
  set_mantissa(r, m, p, P);
  avma = (pari_sp) r;
  return r;
}

GEN
divru(GEN x, ulong y)
{
  long p=realprec(x);
  GEN r, m;
  long P, Ph, E;
  GEN xp;
  long nx;
  ulong rem;
  get_mantissa(x,&xp,&nx,0);
  r = _cgetr(p);
  m = diviu_rem(shiftispec(xp, nx, BITS_IN_LONG), y, &rem);
  m = addii(m,int2n(expi(m)-p)); /* Round to nearest */
  mantissa_lostprec(expi(m), p, &P, &Ph);
  E = real2_wexpo(x) - BITS_IN_LONG + Ph;
  r[1] = ((ulong)x[1]&SIGNBITS) | evalexpo(E|P);
  set_mantissa(r, m, p, P);
  avma = (pari_sp) r;
  return r;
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
  pari_sp av = avma;
  GEN z = shiftr(x, n);
  affrr(z, x);
  avma = av;
}

void
setexpo(GEN x, long n)
{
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
  m = addii(m,int2n(expi(m)-p)); /* Round to nearest */
  mantissa_lostprec(expi(m), p, &P, &Ph);
  E = u-v-BITS_IN_LONG+lr*BITS_IN_LONG+Ph;
  r[1]= evalsigne(1)|evalexpo(E|P);
  set_mantissa(r, m, p, P);
  avma = (pari_sp) r;
  return r;
}

GEN
addrr_sign(GEN x, long sx, GEN y, long sy)
{
  long px=realprec(x), py=realprec(y), p, s;
  GEN r, m;
  long lx = lg(x)-2, ly = lg(y)-2, offset;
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

  if (ey > ex) { swap(x,y); lswap(sx, sy); lswap(px, py); lswap(ex, ey); lswap(Ex, Ey); }
  offset = (divsBIL(Ex)-lx)-(divsBIL(Ey)-ly);
  get_mantissa(x,&xp,&nx,0); get_mantissa(y,&yp,&ny,offset);
  p = minss(px, py+ex-ey); s = sx;
  if (ny<0) return rtor(x,p);
  r = _cgetr(p);
  if (sx==sy)
    m = addiispec(xp,yp,nx,ny);
  else
  {
    GEN a = icopyspec(xp,nx);
    GEN b = icopyspec(yp,ny);
    long sm;
    m = subii(a,b); sm = signe(m);
    if (!sm) return real_0(p);
    if (sm<0) s=-s;
  }
  mantissa_lostprec(expi(m), p, &P, &Ph);
  E = Ex + Ph;
  r[1]= evalsigne(s)|evalexpo(E|P);
  set_mantissa(r, m, p, P);
  avma = (pari_sp) r;
  return r;
}

GEN
addsr_sign(long x, GEN y, long sy)
{
  GEN z = stor(x,realprec(y));
  return addrr_sign(z, signe(z), y, sy);
}

GEN
addir_sign(GEN x, long sx, GEN y, long sy)
{
  GEN z = itor(x,realprec(y));
  return addrr_sign(z, sx, y, sy);
}

void
affrr(GEN x, GEN r)
{
  long p = realprec(r);
  GEN  xp, rp;
  long E, P, Ph;
  long lr = lg(r)-2, lx = lg(x)-2;
  ulong sb = (ulong)x[1] & SIGNBITS;
  if (!sb) { r[1] = evalexpo(-p); return; }
  mantissa_lostprec(lx*BITS_IN_LONG-real2_clz(x)-1,p,&P,&Ph);
  E = real2_wexpo(x) + (lr-lx)*BITS_IN_LONG+Ph;
  r[1] = sb|evalexpo(E|P);
  xp = real_MSW(x); rp = real_MSW(r);
  if (!*xp) { xp = real_precW(xp); lx--; }
  set_mantissaspec(rp, xp, lr, lx, p, P);
}

void
affir(GEN m, GEN r)
{
  long p = realprec(r);
  long P, Ph, E;
  long nr = lg(r) - 2;
  ulong sb = (ulong)m[1] & SIGNBITS;
  if (!sb) { r[1] = evalexpo(-p); return; }
  mantissa_lostprec(expi(m), p, &P, &Ph);
  E = nr*BITS_IN_LONG - BITS_IN_LONG + Ph;
  r[1] = sb | evalexpo(E|P);
  set_mantissa(r, m, p, P);
}

void
affur(ulong m, GEN r)
{
  long p = realprec(r);
  long P, Ph, E;
  long nr = lg(r) - 2;
  if (!m) { r[1] = evalexpo(-p); return; }
  mantissa_lostprec(expu(m), p, &P, &Ph);
  E = nr*BITS_IN_LONG - BITS_IN_LONG + Ph;
  r[1]= evalsigne(!!m)|evalexpo(E|P);
  set_mantissaspec(real_MSW(r), (long*) &m, nr, 1, p, P);
}

void
affsr(long s, GEN r)
{
  ulong m = s;
  long p = realprec(r);
  long P, Ph, E;
  long nr = lg(r) - 2;
  if (!s) { r[1] = evalexpo(-p); return; }
  if (s<0) { m = -m; s = -1; } else s = !!s;
  mantissa_lostprec(expu(m), p, &P, &Ph);
  E = nr*BITS_IN_LONG - BITS_IN_LONG + Ph;
  r[1]= evalsigne(s)|evalexpo(E|P);
  set_mantissaspec(real_MSW(r), (long*) &m, nr, 1, p, P);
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
  if (e >= realprec(x)) pari_err(precer, "truncr (precision loss in truncation)");

  n = lg(x)-2-!*real_MSW(x)-nbits2nlong(e+1);
  get_mantissa(x, &xp, &nx, n);
  x = icopyspec(xp, nx);
  if (s<0) setsigne(x,s);
  return x;
}

GEN
floorr(GEN x)
{
  long e,s,n,nx;
  GEN xp;

  if ((s=signe(x)) == 0 || (e=expo(x)) < 0) return gen_0;
  if (e >= realprec(x)) pari_err(precer, "floorr (precision loss in truncation)");

  n = lg(x)-2-!*real_MSW(x)-nbits2nlong(e+1);
  get_mantissa(x, &xp, &nx, n);
  x = icopyspec(xp, nx);
  if (s < 0)
  {
    setsigne(x,s);
    return subis(x,1);
  }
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
  if(s<0) setsigne(x,s);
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

ulong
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
    a |= ((ulong)*xp) >> (BITS_IN_LONG-off);
  }
  return a;
}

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
  if (ex >= exp_mid) pari_err(overflower,"t_REAL->double conversion");
  fi.i = ((ex + exp_mid) << mant_len) | (a >> expo_len);
  if (s<0) fi.i |= HIGHBIT;
  return fi.f;
}
#else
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
  a = *xp & (HIGHBIT-1);
  if (nx > 1)
  {
    xp = real_precW(xp);
    a |= ((ulong)*xp) >> (BITS_IN_LONG-off);
    b = ((ulong)*xp) << off;
    if (nx > 2)
    {
      xp = real_precW(xp);
      b |= ((ulong)*xp) >> (BITS_IN_LONG-off);
    }
    b += 0x400UL; if (b < 0x400UL) a++;
    if (a & HIGHBIT) { ex++; a=0; }
  }
  else b = 0;
  if (ex >= exp_mid) pari_err(overflower,"t_REAL->double conversion");
  ex += exp_mid;
  k = (a >> expo_len) | (ex << shift);
  if (s<0) k |= HIGHBIT;
  fi.i[INDEX0] = k;
  fi.i[INDEX1] = (a << (BITS_IN_LONG-expo_len)) | (b >> expo_len);
  return fi.f;
}
#endif
