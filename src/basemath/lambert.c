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
/**                     LAMBERT W FUNCTIONS                        **/
/********************************************************************/
#include "pari.h"
#include "paripriv.h"

/* Lambert W function : solution x of x*exp(x)=y, using Newton. y >= 0 t_REAL.
 * Good for low accuracy: the precision remains constant. Not memory-clean */
static GEN
mplambertW0(GEN y)
{
  long bit = bit_prec(y) - 2;
  GEN z, x = mplog(addrs(y,1));

  do {
   /* f(x) = log(x)+x-log(y), f'(x) = (1+1/x)
    * x -= x(x+log(x/y))/(x+1) */
    z = addrr(x, mplog(divrr(x,y)));
    z = mulrr(x, divrr(z, addrs(x,1)));
    x = subrr(x, z);
  } while (expo(x) - expo(z) < bit);
  return x;
}

/* Lambert W function using Newton, increasing prec */
GEN
mplambertW(GEN y)
{
  pari_sp av = avma;
  GEN x;
  long p = 1, s = signe(y), prec = realprec(y);
  ulong mask;

  if (s<0) pari_err_DOMAIN("Lw", "y", "<", gen_0, y);
  if(s==0) return rcopy(y);
  if (prec <= LOWDEFAULTPREC) return gerepileuptoleaf(av, mplambertW0(y));
  x = mplambertW0(rtor(y, LOWDEFAULTPREC));
  mask = quadratic_prec_mask(prec-1);
  while (mask!=1)
  {
    p <<= 1; if (mask & 1) p--;
    mask >>= 1;
    x = rtor(x, p+2);
    x = mulrr(x, divrr(subsr(1, mplog(divrr(x,y))),addrs(x,1)));
  }
  return gerepileuptoleaf(av,x);
}

/* exp(t (1 + O(t^n))), n >= 1 */
static GEN
serexp0(long v, long n)
{
  GEN y = cgetg(n+3, t_SER), t;
  long i;
  y[1] = evalsigne(1) | evalvarn(v) | evalvalp(0);
  gel(y,2) = gel(y,3) = gen_1; t = gen_2;
  for (i = 2; i < n; i++, t = muliu(t,i)) gel(y,i+2) = mkfrac(gen_1,t);
  gel(y,i+2) = mkfrac(gen_1,t); return y;
}

static GEN
reverse(GEN y)
{
  GEN z = ser2rfrac_i(y);
  long l = lg(z);
  return RgX_to_ser(RgXn_reverse(z, l-2), l);
}
static GEN
serlambertW(GEN y, long prec)
{
  GEN x, t, y0;
  long n, l, vy, val, v;

  if (!signe(y)) return gcopy(y);
  v = valp(y);
  vy = varn(y);
  n = lg(y)-3;
  y0 = gel(y,2);
  for (val = 1; val < n; val++)
    if (!gequal0(polcoef(y, val, vy))) break;
  if (v < 0) pari_err_DOMAIN("lambertw","valuation", "<", gen_0, y);
  if (val >= n)
  {
    if (v) return zeroser(vy, n);
    x = glambertW(y0,prec);
    return scalarser(x, vy, n+1);
  }
  l = 3 + n/val;
  if (v)
  {
    t = serexp0(vy, l-3);
    setvalp(t, 1); /* t exp(t) */
    t = reverse(t);
  }
  else
  {
    y = serchop0(y);
    x = glambertW(y0, prec);
    /* (x + t) exp(x + t) = (y0 + t y0/x) * exp(t) */
    t = gmul(deg1pol_shallow(gdiv(y0,x), y0, vy), serexp0(vy, l-3));
    t = gadd(x, reverse(serchop0(t)));
  }
  t = gsubst(t, vy, y);
  return normalize(t);
}

GEN
glambertW(GEN y, long prec)
{
  pari_sp av;
  GEN z;
  switch(typ(y))
  {
    case t_REAL: return mplambertW(y);
    case t_COMPLEX: pari_err_IMPL("lambert(t_COMPLEX)");
    default:
      av = avma; if (!(z = toser_i(y))) break;
      return gerepileupto(av, serlambertW(z, prec));
  }
  return trans_eval("lambert",glambertW,y,prec);
}

#if 0
/* Another Lambert-like function: solution of exp(x)/x=y, y >= e t_REAL,
 * using Newton with constant prec. Good for low accuracy */
GEN
mplambertX(GEN y)
{
  long bitprec = bit_prec(y)-2;
  GEN tmp, x = mplog(y);
  if (typ(x) != t_REAL || signe(subrs(x,1))<0)
    pari_err(e_MISC,"Lx : argument less than e");
  do {
    tmp = x;
   /* f(x)=x-log(xy), f'(x)=1-1/x */
   /* x *= (log(x*y)-1)/(x-1) */
    x = mulrr(x, divrr(subrs(mplog(mulrr(x,y)),1), subrs(x,1)));
  } while(expo(tmp)-expo(subrr(x,tmp)) < bitprec);
  return x;
}
#endif

/* rough approximation to W0(a > -1/e), < 1% relative error */
double
dbllambertW0(double a)
{
  if (a < -0.2583)
  {
    const double c2 = -1./3, c3 = 11./72, c4 = -43./540, c5 = 769./17280;
    double p = sqrt(2*(M_E*a+1));
    if (a < -0.3243) return -1+p*(1+p*(c2+p*c3));
    return -1+p*(1+p*(c2+p*(c3+p*(c4+p*c5))));
  }
  else
  {
    double Wd = log(1.+a);
    Wd *= (1.-log(Wd/a))/(1.+Wd);
    if (a < 0.6482 && a > -0.1838) return Wd;
    return Wd*(1.-log(Wd/a))/(1.+Wd);
  }
}

/* rough approximation to W_{-1}(0 > a > -1/e), < 1% relative error */
double
dbllambertW_1(double a)
{
  if (a < -0.2464)
  {
    const double c2 = -1./3, c3 = 11./72, c4 = -43./540, c5 = 769./17280;
    double p = -sqrt(2*(M_E*a+1));
    if (a < -0.3243) return -1+p*(1+p*(c2+p*c3));
    return -1+p*(1+p*(c2+p*(c3+p*(c4+p*c5))));
  }
  else
  {
    double Wd;
    a = -a; Wd = -log(a);
    Wd *= (1.-log(Wd/a))/(1.-Wd);
    if (a < 0.0056) return -Wd;
    return -Wd*(1.-log(Wd/a))/(1.-Wd);
  }
}

static double
dbllambertW_0init1(double a)
{
  double W;
  if (a < -0.333)
  {
    const double c2 = 1./3, c3 = 11./72, c4 = 43./540;
    const double c5 = 769./17280, c6 = 221./8505;
    double mea = M_E * a + 1, p;
    if (mea < 0) pari_err(e_MISC, "lambertW_0 not defined for z < -1/e");
    p = -sqrt(2*mea);
    return -(1.+p*(1.+p*(c2+p*(c3+p*(c4+p*(c5+p*c6))))));
  }
  if (fabs(a) < 0.0005) return a*(1.+a*(-1+a*(1.5+a*(-8./3))));
  W = log(1.+a);
  W *= (1.-log(W/a))/(1.+W);
  if (a < 0.6482 && a > -0.1838) return W;
  return W*(1.-log(W/a))/(1.+W);
}

static double
dblL1L2(double L1)
{
  double L2 = log(-L1), LI = 1 / L1, N2, N3, N4, N5;
  N2 = (L2-2)/2;
  N3 = (6+L2*(-9+2*L2))/6;
  N4 = (-12+L2*(36+L2*(-22+3*L2)))/12;
  N5 = (60+L2*(-300+L2*(350+L2*(-125+12*L2))))/60;
  return L1-L2+L2*LI*(1+LI*(N2+LI*(N3+LI*(N4+LI*N5))));
}

static double
dbllambertW_1init1(double a)
{
  double b;
  if (a < -0.333)
  {
    const double c2 = 1./3, c3 = 11./72, c4 = 43./540;
    const double c5 = 769./17280, c6 = 221./8505;
    double mea = M_E * a + 1, p;
    if (mea < 0) pari_err(e_MISC, "lambertW_1 not defined for z < -1/e");
    p = sqrt(2*mea);
    return -(1.+p*(1.+p*(c2+p*(c3+p*(c4+p*(c5+p*c6))))));
  }
  b = -a;
  if (a <= -0.033)
  {
    const double n1 = 8.096, n2 = 391.0025, n3 = 47.4252, n4 = 4877.633;
    const double n5 = 5532.776, d1 = 82.9423, d2 = 433.8688, d3 = 1515.306;
    double N = -(n1+b*(n2+b*(n3+b*(n4+b*n5)))), D = 1+b*(d1+b*(d2+b*d3));
    return N / D;
  }
  return dblL1L2(log(b));
}

double
dbllambertWhalley(double a, int branch)
{
  double w = branch ? dbllambertW_1init1(a) : dbllambertW_0init1(a);
  long n;
  if (w == -1.) return w;
  for (n = 1; n <= 2; n++)
  {
    double ew = exp(w), wew = w * ew, num = wew - a, den = ew + wew;
    w -= num / (den - (w + 2) * num / (2 * (w + 1)));
  }
  return w;
}

double
dbllambertWhalleyspec(double loga)
{
  double w = dblL1L2(loga);
  while (1)
  {
    double num = w + log(-w) - loga, den = 1 - w;
    double r = num / (den + num / den);
    w *= 1 - r;
    if (r < 2.e-15) return w;
  }
}

/* branch  0, -2, -4,...: W_0 using log, 2, 4,...: W_0 using exp.
   branch -1, -3,...: W_{-1} using log, 1, 3,...: W_{-1} using exp. */
GEN
lambertW(GEN z, int branch, long prec)
{
  pari_sp av = avma;
  GEN w, ew, wew, num, den, tmp, vp;
  double wd;
  long B = prec2nbits(prec), L = -(B / 3 + 10), ct, p, pb;
  long fl = branch & 1L;
  if (gequal0(z) && !fl) return real_0(prec);
  z = gtofp(z, prec);
  if (fl)
  {
    long e = expo(z);
    if (signe(z) >= 0) pari_err(e_MISC, "lambertW_1 not defined for z >= 0");
    if (e < -512)
    {
      double logz;
      setexpo(z, 0); setsigne(z, 1);
      logz = log(rtodbl(z)) + e * M_LN2;
      setexpo(z, e); setsigne(z, -1);
      wd = dbllambertWhalleyspec(logz);
    }
    else wd = dbllambertWhalley(rtodbl(z), -1);
  }
  else wd = dbllambertWhalley(rtodbl(z), 0);
  if (wd == -1.)
  {
    GEN tmp = sqrtr(shiftr(addrs(mulrr(z, gexp(gen_1, prec)), 1), 1));
    if (gequal0(tmp)) { set_avma(av); return real_m1(prec); }
    w = branch & 1L ? subsr(-1, tmp) : subrs(tmp, 1);
  }
  else if (wd == 0.) w = z;
  else w = dbltor(wd);
  vp = cgetg(30, t_VECSMALL); ct = 0; pb = B;
  while (pb > 48) { vp[++ct] = (pb + 63) >> 6; pb = (pb + 2) / 3; }
  p = vp[ct]; w = gprec_w(w, p + 2);
  if (branch <= 0)
  {
    ew = mplog(divrr(w, z)); num = addrr(w, ew); den = addrs(w, 1);
    while (expo(num) - expo(den) > L)
    {
      tmp = divrr(num, shiftr(den, 1));
      w = mulrr(w, subsr(1, divrr(num, addrr(den, tmp))));
      ct--; if(ct) p = vp[ct];
      w = ct > 0 ? gprec_w(w, p + 2) : gprec_w(w, prec);
      ew = mplog(divrr(w, z)); num = addrr(w, ew); den = addrs(w, 1);
    }
    tmp = divrr(num, shiftr(den, 1));
    return gerepileupto(av, mulrr(w, subsr(1, divrr(num, addrr(den, tmp)))));
  }
  else
  {
    ew = gexp(w, 0); wew = mulrr(w, ew); num = subrr(wew, z);
    den = addrr(ew, wew);
    while (expo(num) - expo(den) > L)
    {
      tmp = divrr(mulrr(addrs(w, 2), num), shiftr(addrs(w, 1), 1));
      w = subrr(w, divrr(num, subrr(den, tmp)));
      ct--; if(ct) p = vp[ct];
      w = ct > 0 ? gprec_w(w, p + 2) : gprec_w(w, prec);
      ew = gexp(w, 0); wew = mulrr(w, ew); num = subrr(wew, z);
      den = addrr(ew, wew);
    }
    tmp = divrr(mulrr(addrs(w, 2), num), shiftr(addrs(w, 1), 1));
    return gerepileupto(av, subrr(w, divrr(num, subrr(den, tmp))));
  }
}
