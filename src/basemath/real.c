#include "pari.h"
#include "paripriv.h"

#define RPRECnumBITS  (TWOPOTBITS_IN_LONG)
#define RPRECMASK ((1UL<<RPRECnumBITS)-1)

/* Return the mantissa length for a precision of p bits. */
long
real2_bitprec2len(long p) { return divsBIL(p-2)+2; }

/* Return the precision of x, assuming signe(x)==0 */
long
real2_0prec(GEN x) { return (x[1] & EXPOBITS)-HIGHEXPOBIT; }

/* Return the word exponent of x */
long
real2_wexpo(GEN x) { return (x[1] & (EXPOBITS&~RPRECMASK))-HIGHEXPOBIT; }

/* Return the number of least-significant mantissa bits to ignore */
long
real2_lostprec(GEN x) { return x[1]&RPRECMASK; }

#ifdef PARI_KERNEL_GMP
#define real_MSW(x) ((x)+lg((x))-1)
#define real_LSW(x) ((x)+2)
static void get_mantissa(GEN x, GEN *xp, long *np)
{ 
  long e = !*real_MSW(x);
  *xp=x+2;
  *np=lg(x)-2-e;
}
#else
#define real_MSW(x) ((x)+2)
#define real_LSW(x) ((x)+lg((x))-1)
static void get_mantissa(GEN x, GEN *xp, long *np)
{ 
  long e = !*real_MSW(x);
  *xp=x+2+e;
  *np=lg(x)-2-e;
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
real2_expo(GEN x) { return signe(x)?real2_wexpo(x) + BITS_IN_LONG -1 - real2_clz(x): real2_0prec(x); }

/* Return the bit precision of x */
long
real2_prec(GEN x) { return signe(x)?bit_accuracy(lg(x))- real2_clz(x) - real2_lostprec(x):0; }

/* Return 1 if the mantissa must start by a 0 */
int
real2_0padding(long p, long P) { return 2+remsBIL(p-2)+P <= BITS_IN_LONG; }

/* Allocate stack for a t_REAL having precision of b bits */
GEN
real2_cgetr(long p) { return cgetr(2+real2_bitprec2len(p)); }

/* Set least significant P bits of x to 0 */
void
real2_clearlostprec(GEN x, long P)
{
  GEN xp = real_LSW(x); 
  *xp &= ~((1UL<<P)-1);
}

GEN
real1toreal2(GEN x)
{
  long lx = lg(x);
  long s = signe(x);
  long e = expo(x);
  long P = ((e+1) & RPRECMASK);
  long E = (e & ~RPRECMASK) + (P? 0: RPRECMASK+1);
  GEN  y = real2_cgetr(bit_accuracy(lx));
  y[1]= evalsigne(s)|evalexpo(E|P);
  if (P)
  {
    shift_left(y+3,x+2,0,lx-3,0,P);
    y[2] = ((ulong)x[2])>>(BITS_IN_LONG-P);
  }
  else
  {
    long i, l = lg(y)-3;
    y[2]=0;
    for(i=0;i<l;i++)
      y[i+3]=x[i+2];
  }
  return y;
}


GEN
real2toreal1(GEN x)
{
  long s = signe(x), e = real2_expo(x);
  long l = nbits2prec(real2_prec(x));
  long d = real2_clz(x);
  long q = divsBIL(d), r = remsBIL(d);
  GEN  y = cgetr(l);
  y[1] = evalsigne(s)|evalexpo(e);
  if (r)
    shift_left(y+2, x+2+q, 0, l-3, x[l], r);
  else
  {
    long i;
    for(i=0;i<l-2;i++)
      y[2+i]=x[2+q+i];
  }
  return y;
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

GEN
real2_mulrr(GEN x, GEN y)
{
  long p=real2_prec(x), py=real2_prec(y);
  GEN r, rp, m, mp;
  long lx, ly, s, i;
  long Pt, P, Ph, E;
  GEN xp, yp;
  long nx,ny;
  if (p > py) { swap(x,y); lswap(p, py); }
  lx = lg(x)-2; ly = lg(y)-2; 
  get_mantissa(x,&xp,&nx); get_mantissa(y,&yp,&ny);
  r  = real2_cgetr(p);
  m  = muliispec(xp,yp,nx,ny);
  m  = addii(m,int2n(expi(m)-p)); /* Round to nearest */
  Pt = 1 + expi(m)-p; P  = remsBIL(Pt); Ph = Pt-P;
  E = real2_wexpo(x) + real2_wexpo(y) + BITS_IN_LONG - ly*BITS_IN_LONG + Ph;
  s = signe(x); if (signe(y) < 0) s = -s;
  r[1]= evalsigne(s)|evalexpo(E|P);
  rp = real_MSW(r); mp = int_MSW(m);
  if (real2_0padding(p,P)) { *rp=0; rp = real_precW(rp); lx--;}
  for(i=0; i<lx; i++)
  {
    *rp = *mp;
    rp = real_precW(rp);
    mp = int_precW(mp);
  }
  real2_clearlostprec(r, P);
  avma = (pari_sp) r;
  return r;
}

GEN
real2_rtor(GEN x, long p)
{
  long i, lx = lg(x)-2;
  long E = real2_wexpo(x), px = real2_prec(x);
  long Px = real2_lostprec(x);
  GEN xp,yp;
  long P = remsBIL(px+Px-p);
  GEN y = real2_cgetr(p);
  long l = lg(y)-2;
  y[1]= evalsigne(signe(x))|evalexpo(E|P);
  xp = real_MSW(x); yp = real_MSW(y);
  if (*xp==0) { xp = real_precW(xp); lx--; }
  if (real2_0padding(p,P)) { *yp=0; yp = real_precW(yp); }
  if (p>px)
  {
    for(i=0; i<lx; i++)
    {
      *yp = *xp;
      yp = real_precW(yp);
      xp = real_precW(xp);
    }
    for(  ; i<l; i++)
    {
      *yp = 0;
      yp = real_precW(yp);
    }
  }
  else
  {
    for(i=0; i<l; i++)
    {
      *yp = *xp;
      yp = real_precW(yp);
      xp = real_precW(xp);
    }
    real2_clearlostprec(y, P);
  }
  return y;
}

int
real2_cmprr(GEN x, GEN y)
{
  const long sx = signe(x), sy = signe(y);
  long ex,ey,lx,ly,lz,i;
  GEN xp, yp;

  if (sx<sy) return -1;
  if (sx>sy) return 1;
  if (!sx) return 0;

  ex=real2_expo(x); ey=real2_expo(y);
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
