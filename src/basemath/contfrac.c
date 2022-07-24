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

/*********************************************************************/
/**                     CONTINUED FRACTIONS                         **/
/*********************************************************************/
#include "pari.h"
#include "paripriv.h"

#define DEBUGLEVEL DEBUGLEVEL_arith

/* Utility functions */

static int
isreal(GEN z)
{
  long tz = typ(z);
  return tz == t_INT || tz == t_FRAC || tz == t_REAL;
}

static int
iscmpx(GEN z)
{
  long tz = typ(z);
  return tz == t_INT || tz == t_FRAC || tz == t_REAL || tz == t_COMPLEX;
}

static long
issquarepolmodall(GEN x, GEN *pt)
{
  GEN P, A, a, b, c, D, d, u, v, q;
  long r;
  if (typ(x) != t_POLMOD) pari_err_TYPE("issquarepolmod", x);
  P = compo(x, 1); A = compo(x, 2);
  if (gvar(P) != 1 || poldegree(P, 1) != 2 || !gequal1(polcoef(P, 2, 1)) || !gequal0(polcoef(P, 1, 1)) || poldegree(A, 1) > 1)
    pari_err_TYPE("issquarepolmmod", x);
  a = polcoef(A, 1, 1); b = polcoef(A, 0, 1); c = gneg(polcoef(P, 0, 1));
  D = gsub(gsqr(b), gmul(c, gsqr(a)));
  r = issquareall(D, &d); if (!r) return 0;
  q = gmul2n(gadd(b, d), -1); r = issquareall(q, &v);
  if (!r) { q = gmul2n(gsub(b, d), -1); r = issquareall(q, &v); }
  if (!r) return 0;
  if (pt)
  {
    u = gdiv(a, gmul2n(v, 1));
    *pt = gmodulo(gadd(gmul(u, pol_x(1)), v), P);
  }
  return 1;
}

static GEN
mypollead(GEN P)
{
  GEN T;
  if (typ(P) == t_RFRAC)
    return gdiv(mypollead(gel(P, 1)), mypollead(gel(P, 2)));
  T = P;
  while(typ(T) == t_POL) T = pollead(T, -1);
  return T;
}

static long mygsigne2(GEN x);

static GEN
mysqrt(GEN x, long prec)
{
  GEN a;
  long r, tx;
  x = simplify(x); tx = typ(x);
  r = tx == t_POLMOD ? issquarepolmodall(x, &a) : issquareall(x, &a);
  if (r)
  {
    if (tx == t_POL && mygsigne2(a) < 0) a = gneg(a);
    return a;
  }
  if (isreal(x)) return gsqrt(x, prec);
  a = pol_x(1);
  return gmodulo(a, gsub(gsqr(a), x));
}

static GEN
mypolroots(GEN P, long prec)
{
  GEN lpr = gel(factor(P), 1), V = cgetg(1, t_VEC);
  long i, v = gvar(P);
  for (i = 1; i < lg(lpr); i++)
  {
    GEN Q = gel(lpr, i);
    if (poldegree(Q, v) == 0) continue;
    if (poldegree(Q, v) == 1)
      V = gconcat(V, simplify(gneg(gdiv(polcoef(Q, 0, v), polcoef(Q, 1, v)))));
    else V = gconcat(V, realroots(Q, NULL, prec));
  }
  return V;
}

static GEN
myposintroots(GEN P)
{
  GEN lpr = gel(factor(P), 1), V = cgetg(1, t_VEC);
  long i, v = fetch_user_var("n");
  for (i = 1; i < lg(lpr); i++)
  {
    GEN Q = gel(lpr, i);
    if (poldegree(Q, v) == 1 && gequal1(polcoef(Q, 1, v)))
    {
      GEN tmp = gneg(simplify(polcoef(Q, 0, v)));
      if (typ(tmp) == t_INT && gsigne(tmp) >= 0) V = gconcat(V, tmp);
    }
  }
  return V;
}

static GEN
cferr()
{
  /*  pari_err(e_MISC, "cannot conclude, probably diverges"); */
  return gen_0;
}

static double
solvemullog(double a, double b)
{
  if (b <= 0) pari_err(e_MISC, "b <= 0 in solvemullog");
  return b / gtodouble(mplambertW(dbltor(b * exp(-a)), LOWDEFAULTPREC));
}

static GEN
myeval0(GEN f, long prec)
{
  return typ(f) == t_CLOSURE ? closure_callgen0prec(f, prec) : f;
}

static GEN
cc1(GEN f, GEN gn) { return closure_callgen1(f, gn); }

static GEN
mycc1(GEN a, GEN gn)
{
  return typ(a) == t_CLOSURE ? cc1(a, gn) : gel(a, itos(gn) + 1);
}

static GEN
myeval(GEN f, long n)
{
  if (typ(f) == t_CLOSURE) return cc1(f, stoi(n));
  else return gsubst(f, gvar(f), stoi(n));
}

static GEN
myevalgen(GEN f, GEN gn)
{
  if (typ(f) == t_CLOSURE) return cc1(f, gn);
  else return gsubst(f, gvar(f), gn);
}

static GEN
myevalp(GEN f, long n, long prec)
{ GEN R = myeval(f, n); return prec ? gprec_w(R, prec) : R; }

static GEN
myevalp2(GEN f, long fl, long n, long prec)
{
  GEN R;
  if (!fl) return myevalp(f, n, prec);
  R = myevalp(f, n >> 1, prec);
  return n & 1L ? gel(R, 2) : gel(R, 1);
}

/* Continued fractions can have the following formats:
0) A two-component vector [a,b] with a and b closures giving either scalars
   or 2-component vectors, corresponding to period 1 and 2.
1) A two-component vector [a,b] with a and b vectors in dictionary format,
   for now only with period 1 and 2.
2) A three-component vector [v,a,b] where v is always a closure, in principle
   giving the limit of the CF. This is only to be compatible with the
   dictionary. For functions returning a CF, return a pair of vectors
   in dictionary format.
3) Output of cffromquad: [a,b,Q] where a and b are vectors representing the
   preperiod and the period. The placeholder Q (a polynomial) is only to
   prevent a notational clash with 1).
4) Output of cffromquad: [a,b] with a and b closures.
5) Output of cffromser: [a,b] where a is a Vecsmall of length 2 and b
   a vector.
6) Output of cffromser: [a,b] where a is a Vecsmall of same length as the
   vector b.
*/

/* F = 0 or 1 determines if we want a or b. */
static GEN
cc2(GEN a, GEN gN, long fl)
{
  if (fl) return cc1(a, gN);
  gN = gmul2n(gN, 1);
  return mkvec2(cc1(a, gN), cc1(a, gaddgs(gN, 1)));
}

static GEN
mycc2(GEN a, GEN gn, long fl)
{
  return typ(a) == t_CLOSURE ? cc2(a, gn, fl) : gel(a, itos(gn) + 1);
}

GEN
_cfabdoub(GEN N, GEN ab, GEN gfl, GEN F)
{
  GEN A, Nm = gsubgs(N, 1), Np = gaddgs(N, 1);
  GEN a = gel(ab, 1), b = gel(ab, 2);
  long f = gequal0(F), fl = itos(gfl), fla = fl & 1L, flb = fl & 2L;
  if (gequal0(N))
    return f ? gcopy(gel(cc2(a, N, fla), 1)) : gmul(gel(cc2(a, Np, fla), 1), gel(cc2(b, N, flb), 1));
  if (f)
  {
    A = gadd(gmul(gel(cc2(a, N, fla), 1), gel(cc2(a, Nm, fla), 2)), gel(cc2(b, Nm, flb), 2));
    if (typ(N) != t_INT || gcmpgs(N, 2) >= 0)
      A = gadd(A, gdiv(gmul(gel(cc2(a, N, fla), 1), gel(cc2(b, Nm, flb), 1)), gel(cc2(a, Nm, fla), 1)));
    return A;
  }
  return gneg(gdiv(gmul(gmul(gel(cc2(a, Np, fla), 1), gel(cc2(b, N, flb), 1)), gel(cc2(b, Nm, flb), 2)), gel(cc2(a, N, fla), 1)));
}

GEN
_cfabdoub2(GEN N, GEN ab, GEN F)
{
  GEN A, N2 = gmul2n(N, 1), N2m1 = gsubgs(N2, 1), N2m2 = gsubgs(N2, 2);
  GEN N22 = gaddgs(N2, 2), a = gel(ab, 1), b = gel(ab, 2);
  long f = gequal0(F);
  if (gequal0(N))
    return f ? cc1(a, N) : gmul(cc1(a, N22), cc1(b, N2));
  if (f)
  {
    A = gadd(gmul(cc1(a, N2), cc1(a, N2m1)), cc1(b, N2m1));
    if (typ(N) != t_INT || gcmpgs(N, 2) >= 0)
      A = gadd(A, gdiv(gmul(cc1(a, N2), cc1(b, N2m2)), cc1(a, N2m2)));
    return A;
  }
  return gneg(gdiv(gmul(gmul(cc1(a, N22), cc1(b, N2)), cc1(b, N2m1)), cc1(a, N2)));
}

GEN
_cfabdoub3(GEN N, GEN ab, GEN F)
{
  GEN N2 = gmul2n(N, 1), N2m1 = gsubgs(N2, 1);
  GEN N2p1 = gaddgs(N2, 1), N2p3 = gaddgs(N2, 3);
  GEN a = gel(ab, 1), b = gel(ab, 2);
  long f = gequal0(F);
  if (gequal0(N))
    return f ? gdiv(gadd(cc1(b, N2), gmul(cc1(a, N2), cc1(a, N2p1))), cc1(a, N2p1)) : gneg(gdiv(gmul(gmul(cc1(b, N2), cc1(b, N2p1)), cc1(a, N2p3)), cc1(a, N2p1)));
  if (gequal1(N))
    return f ? gadd(gmul(cc1(a, N2m1), gadd(cc1(b, N2), gmul(cc1(a, N2), cc1(a, N2p1)))), gmul(cc1(b, N2m1), cc1(a, N2p1))) : gneg(gdiv(gmul(gmul(gmul(cc1(b, N2), cc1(b, N2p1)), cc1(a, N2m1)), cc1(a, N2p3)), cc1(a, N2p1)));
  return f ? gadd(gadd(cc1(b, N2), gmul(cc1(a, N2), cc1(a, N2p1))), gdiv(gmul(cc1(b, N2m1), cc1(a, N2p1)), cc1(a, N2m1))) : gneg(gdiv(gmul(gmul(cc1(b, N2), cc1(b, N2p1)), cc1(a, N2p3)), cc1(a, N2p1)));
}

/* return type 0 to 6 as explained above. */
static long
cfcheck(GEN ab)
{
  GEN a, b;
  long lv = lg(ab), ta, tb;
  if (typ(ab) != t_VEC || (lv != 3 && lv != 4))
    pari_err_TYPE("cf type error", ab);
  if (lv == 4)
  {
    if (typ(gel(ab, 3)) == t_POL)
    {
      if (typ(gel(ab, 1)) == t_VEC && typ(gel(ab, 2)) == t_VEC)
          return 3; /* cffromquad vectors */
      else pari_err_TYPE("cf type error", ab);
    }
    if (typ(gel(ab, 1)) != t_CLOSURE || typ(gel(ab, 2)) != t_VEC || typ(gel(ab, 3)) != t_VEC) pari_err_TYPE("cf type error", ab);
    else ab = mkvec2(gel(ab, 2), gel(ab, 3));
  }
  a = gel(ab, 1); b = gel(ab, 2); ta = typ(a); tb = typ(b);
  if (ta == t_VECSMALL && tb == t_VEC)
  {
    if (lg(a) == lg(b)) return 6; /* cffromser same length */
    if (lg(a) == 3) return 5; /* cffromser length 2 */
    pari_err_TYPE("cf type error", ab);
  }
  if (ta == t_CLOSURE && tb == t_CLOSURE)
  {
    if (gequal(compo(a, 5), strtoGENstr("_cfquad")) && gequal(compo(b, 5), strtoGENstr("_cftriv"))) return 4; /* cffromquad closures */
    return 0; /* 2-component closures */
  }
  if (ta != t_VEC || tb != t_VEC || lg(gel(ab, 1)) == 1 || lg(gel(ab, 2)) == 1)
    pari_err_TYPE("cf type error", ab);
  return lv == 3 ? 1 : 2;
  /* 2 or 3-component vectors in dictionary format */
}

/* Fundamental assumption: in all functions using types 2 or 3 (vectors),
   first use cfvectoclos to transform into type 1 (closures). */

static GEN
cfdoconvert(GEN ab, long *ptck)
{
  long ck = cfcheck(ab);
  if (ptck) *ptck = ck;
  if (ck == 0) return ab;
  if (ck == 1 || ck == 2) return cfvectoclos(ab);
  pari_err_TYPE("cfvectoclos", ab);
  return NULL; /*LCOV_EXCL_LINE*/
}

/* a already known to be closure */
static int
closisdouble(GEN a)
{
  pari_sp ltop = avma;
  int fl = typ(myeval(a, 0)) == t_VEC;
  avma = ltop; return fl;
}

static int
cfisdouble(GEN ab)
{
  GEN a = gel(ab, 1), b = gel(ab, 2);
  if (typ(a) != t_CLOSURE || typ(b) != t_CLOSURE) return 0;
  return closisdouble(a) + 2 * closisdouble(b);
}

GEN
cfdoubletosingle(GEN ab)
{
  pari_sp ltop = avma;
  GEN ab2, tmp;
  long fl, ck = 0;
  ab2 = cfdoconvert(ab, &ck);
  fl = cfisdouble(ab2); if (!fl) { avma = ltop; return ab; }
  tmp = mkvec2(strtoclosure("_cfabdoub", 3, ab2, stoi(fl), gen_0), strtoclosure("_cfabdoub", 3, ab2, stoi(fl), gen_1));
  return ck ? gerepileupto(ltop, cfclostovec(tmp, 0)) : gerepilecopy(ltop, tmp);
}

GEN
cfcontract(GEN ab, long odd)
{
  pari_sp ltop = avma;
  GEN tmp;
  long ck = 0;
  ab = cfdoconvert(ab, &ck);
  if (cfisdouble(ab))
  {
    if (odd) pari_err(e_MISC, "cfcontract odd for non-scalar valued");
    tmp = cfdoubletosingle(ab);
  }
  else tmp = odd ? mkvec2(strtoclosure("_cfabdoub3", 2, ab, gen_0), strtoclosure("_cfabdoub3", 2, ab, gen_1)) : mkvec2(strtoclosure("_cfabdoub2", 2, ab, gen_0), strtoclosure("_cfabdoub2", 2, ab, gen_1));
  if (ck) tmp = cfclostovec(tmp, 0);
  return gerepileupto(ltop, cfsimplify(tmp));
}

/* For now special case: a = [0,1], b = [[b0,b1,b2,b3],[b4n,...,b(4n+3)]] */

GEN
cffourtotwo(GEN b)
{
  pari_sp ltop = avma;
  long tn = fetch_user_var("n");
  GEN n = pol_x(tn), nm1 = gsubgs(n, 1), b0, b1;
  GEN A0, A1, A2, A3, A4, A5, B0, B1, B2, B3, B4, B5;
  if (typ(b) != t_VEC || lg(b) != 3) pari_err_TYPE("cffourtotwo", b);
  b0 = gel(b, 1); b1 = gel(b, 2);
  if (lg(b0) != 5 || lg(b1) != 5) pari_err_TYPE("cffourtotwo", b);
  A0 = gen_0; A1 = gaddsg(1, gel(b0, 2));
  A2 = gaddsg(1, gadd(gel(b0, 3), gel(b0, 4)));
  A3 = gaddsg(1, gadd(gsubst(gel(b1, 2), tn, gen_1), gsubst(gel(b1, 1), tn, gen_1)));

  A4 = gaddsg(1, gadd(gsubst(gel(b1, 4), tn, nm1), gsubst(gel(b1, 3), tn, nm1)));
  A5 = gaddsg(1, gadd(gel(b1, 2), gel(b1, 1)));
  B0 = gel(b0, 1); B1 = gneg(gmul(gel(b0, 2), gel(b0, 3)));
  B2 = gneg(gmul(gsubst(gel(b1, 1), tn, gen_1), gel(b0, 4)));
  B3 = gneg(gmul(gsubst(gel(b1, 3), tn, gen_1), gsubst(gel(b1, 2), tn, gen_1)));
  B4 = gneg(gmul(gel(b1, 1), gsubst(gel(b1, 4), tn, nm1)));
  B5 = gneg(gmul(gel(b1, 3), gel(b1, 2)));
  return gerepilecopy(ltop, mkvec2(mkvec3(mkvec2(A0, A1), mkvec2(A2, A3), mkvec2(A4, A5)), mkvec3(mkvec2(B0, B1), mkvec2(B2, B3), mkvec2(B4, B5))));
}

static long
mygsigne2(GEN x)
{
  long tn = typ(x);
  if (tn == t_INT || tn == t_FRAC || tn == t_REAL) return gsigne(x);
  if (tn == t_POL || tn == t_RFRAC) return mygsigne2(mypollead(x));
  if (tn == t_POLMOD) return mygsigne2(gel(x, 2));
  return 1;
}

/* sig = 1, -1, or I */
GEN
cfhalf(GEN FEDP, GEN sig, long withc, long prec)
{
  pari_sp ltop = avma;
  GEN F = gel(FEDP, 1), E = gel(FEDP, 2), D = gel(FEDP, 3), P = gel(FEDP, 4);
  GEN sE = gen_0;
  if (typ(E) != t_POLMOD) E = gmulsg(mygsigne2(E), E);
  E = gmul2n(E, -itos(F)); sE = mysqrt(E, prec);
  if (!sig || gequal0(sig)) sig = gen_1;
  if (typ(sig) == t_INT || typ(sE) != t_POLMOD) sE= gmul(sig, sE);
  if (withc) return gerepilecopy(ltop, mkvec5(gmul2n(F, -1), sE, gmul2n(D, -1), gadd(P, gmul2n(F, -2)), gdiv(gpow(Pi2n(-1, prec), gmul2n(F, -2), prec), gpow(gen_2, P, prec))));
  else return gerepilecopy(ltop, mkvec4(gmul2n(F, -1), sE, gmul2n(D, -1), gadd(P, gmul2n(F, -2))));
}

GEN
_cfclostodoubi(GEN gN, GEN a)
{
  GEN N2 = gmul2n(gN, 1);
  return gcopy(mkvec2(closure_callgen1(a, N2), closure_callgen1(a, gaddgs(N2, 1))));
}

/* a known to be a closure */
static GEN
clostodouble(GEN a)
{
  if (closisdouble(a)) return a;
  return strtoclosure("_cfclostodoubi", 1, a);
}

GEN
cftodouble(GEN ab)
{
  pari_sp ltop = avma;
  GEN a, b;
  long ck = 0;
  ab = cfdoconvert(ab, &ck); a = gel(ab, 1); b = gel(ab, 2);
  ab = mkvec2(clostodouble(a), clostodouble(b));
  return ck ? gerepileupto(ltop, cfclostovec(ab, 0)) : gerepilecopy(ltop, ab);
}

/* Type */
static GEN
cftype_i(GEN f, long N)
{
  GEN a0, P, V, X = pol_x(0);
  long al, v, d, i;
  if (typ(f) == t_CLOSURE) { v = fetch_user_var("n"); f = simplify(cc1(f, pol_x(v))); }
  else v = gvar(f);
  f = gsubst(gsubst(f, 0, pol_x(32767)), v, pol_x(0));
  al = poldegree(f, 0); d = maxss(al, 2); if (N) d = maxss(d, N);
  V = cgetg(d + 3, t_VEC); gel(V, 1) = stoi(al);
  P = gmul(gsubst(gdiv(f, gpowgs(X, al)), 0, ginv(X)), gaddsg(1, zeroser(0, d + 1)));
  a0 = polcoef(P, 0, 0); gel(V, 2) = a0;
  for (i = 1; i <= d; i++) gel(V, i + 2) = gdiv(polcoef(P, i, 0), a0);
  return gsubst(V, 32767, X);
}

GEN
cftypeshort(GEN f, long N)
{
  pari_sp ltop = avma;
  return gerepilecopy(ltop, cftype_i(f, N));
}

static long
mygsigne(GEN x)
{
  if (gequal0(x)) return 0;
  return isreal(x) ? gsigne(x) : 1;
}

static GEN
cftype_work(GEN ab, long prec)
{
  GEN a0, a1, a2, b0, b1, b2, c0, R, D, D2, D3, s3, t0, VA, VB;
  GEN a = gel(ab, 1), b = gel(ab, 2);
  long al, be, r1, sD;
  VA = cftype_i(a, 0); VB = cftype_i(b, 0);
  al = itos(gel(VA, 1)); a0 = gel(VA, 2); a1 = gel(VA, 3); a2 = gel(VA, 4);
  be = itos(gel(VB, 1)); b0 = gel(VB, 2); b1 = gel(VB, 3); b2 = gel(VB, 4);
  r1 = 2*al - be;
  if ((isreal(b0) && gsigne(b0) <= 0) && r1 <= -1) return cferr();
  if (isreal(a0) && gsigne(a0) < 0) a0 = gneg(a0);
  t0 = gdiv(gsqr(a0), b0);
  if (r1)
  {
    if (r1 > 1)
      R = mkvec3(mkvec4(stoi(al), a0, gen_0, a1), mkvec4(stoi(r1), gneg(t0), gen_0, gaddsg(al, gsub(gmul2n(a1, 1), b1))), gen_1);
    else if (r1 == 1)
      R = mkvec3(mkvec4(stoi(al), a0, gen_0, gadd(a1, ginv(t0))), mkvec4(gen_1, gneg(t0), gen_0, gadd(gmul2n(ginv(t0), 1), gaddsg(al, gsub(gmul2n(a1, 1), b1)))), gen_2);
    else if (r1 == -1)
      R = mkvec3(mkvec4(sstoQ(be, 2), mysqrt(b0, prec), t0, gsub(gmul2n(b1, -1), sstoQ(be, 4))), mkvec4(gen_0, gen_m1, gmul2n(t0, 2), gen_0), stoi(3));
    else if (r1 == -2)
    {
      GEN s0 = gdiv(a0, mysqrt(b0, prec));
      R = mkvec3(mkvec4(sstoQ(be, 2), gdiv(a0, s0), gen_0, gsub(gmul2n(gadd(b1, s0), -1), sstoQ(be, 4))), mkvec4(gen_0, gen_m1, gen_0, s0), stoi(4));
    }
    else
      R = mkvec3(mkvec4(sstoQ(-r1, 2), mysqrt(ginv(t0), prec), gen_0, gsub(gmul2n(b1, -1), gadd(a1, sstoQ(be, 4)))), mkvec4(gen_0, gen_1, gen_0, sstoQ(-(r1 + 2), 2)), stoi(5));
    return R;
  }
  /* Here r1 = 0, in other words be = 2*al */
  D = gadd(gsqr(a0), gmul2n(b0, 2)); sD = mygsigne(D);
  if (sD < 0) return cferr();
  if (sD > 0)
  {
    GEN s = mysqrt(D, prec);
    /*    if (mygsigne2(b0) < 0) s = gneg(s); */
    if (mygsigne2(a0) < 0) a0 = gneg(a0);
    c0 = gmul2n(gadd(a0, s), -1);
    R = mkvec3(mkvec4(stoi(al), c0, gen_0, gadd(a1, gmul(gsub(gmul2n(b1, -1), gadd(a1, sstoQ(al, 2))), gsubsg(1, gdiv(a0, s))))), mkvec4(gen_0, gneg(gdiv(gsqr(c0), b0)), gen_0, gdiv(gmul(gaddgs(gsub(gmul2n(a1, 1), b1), al), a0), s)), stoi(6));
    return R;
  }
  /* Here be = 2*al and a0^2 + 4*b0 = 0 */
  D2 = gaddgs(gsub(gmul2n(a1, 1), b1), al); sD = mygsigne(D2);
  if (sD < 0) return cferr();
  if (sD > 0)
  {
    R = mkvec3(mkvec4(stoi(al), gmul2n(a0, -1), gmul2n(D2, 2), gadd(sstoQ(1, 4), gmul2n(gsubgs(b1, al), -1))), mkvec4(gen_0, gen_1, gmul2n(D2, 4), gen_0), stoi(7));
    return R;
  }
  /* Here be = 2*al and a0^2 + 4*b0 = 0, and 2*a1 - b1 + al = 0 */
  D3 = gsub(gsqr(gaddgs(b1, al - 1)), gaddsg(be * (al - 1), gmul2n(gsub(b2, gmul2n(a2, 1)), 2))); sD = mygsigne(D3);
  if (sD < 0) return cferr();
  if (sD > 0)
  {
    s3 = mysqrt(D3, prec);
    R = mkvec3(mkvec4(stoi(al), gmul2n(a0, -1), gen_0, gadd(a1, gmul2n(gaddsg(1, s3), -1))), mkvec4(gen_0, gen_1, gen_0, s3), stoi(8));
    return R;
  }
  R = mkvec3(mkvec4(stoi(al), gmul2n(a0, -1), gen_0, gadd(a1, ghalf)), mkvec4(gen_0, gen_1, gen_0, gen_0), stoi(9));
  return R;
}

static GEN
cleanmod(GEN T)
{
  GEN A = gel(T, 1), B = gel(T, 2), V, tmp;
  long i;
  V = cgetg(4, t_VEC); gel(V, 3) = gel(T, 3);
  for (i = 1; i <= 4; i++)
  {
    tmp = lift(gel(A, i));
    if (poldegree(tmp, 1) <= 0)
      gel(A, i) = typ(tmp) == t_POL ? polcoef(tmp, 0, 1) : tmp;
    tmp = lift(gel(B, i));
    if (poldegree(tmp, 1) <= 0)
      gel(B, i) = typ(tmp) == t_POL ? polcoef(tmp, 0, 1) : tmp;
  }
  gel(V, 1) = A; gel(V, 2) = B; return V;
}

static GEN
cfquadtoclos(GEN V12)
{
  GEN V1 = gel(V12, 1), V2 = gel(V12, 2), a, b, gE = gen_1;
  if (lg(V1) > 1 && typ(gel(V1, 1)) == t_VEC) /* iff e != 1 */
  { gE = gmael(V1, 1, 1); V1 = vecslice(V1, 2, lg(V1) - 1); }
  a = strtoclosure("_cfquad", 2, V1, V2);
  b = strtoclosure("_cftriv", 1, gE);
  return mkvec2(a, b);
}

/* ck know to be 3 or 4 */
static GEN
vecfromquad(GEN ab, long ck)
{
  GEN V12, e;
  if (ck == 3) ab = cfquadtoclos(ab);
  V12 = compo(gel(ab, 1), 6); e = gel(compo(gel(ab, 2), 6), 1);
  return mkvec2(V12, e);
}

static GEN cftypequad(GEN V12, long e, long prec);
static GEN cfpnqn_work(GEN ab, GEN gN, long prec);

/* ab=[a,b] closures giving 2-component vectors */
static GEN
cfgetsigns(GEN ab, long prec)
{
  GEN V = cfpnqn_work(ab, stoi(10), prec);
  long s8 = mygsigne2(gmael(V, 8, 2)), s9 = mygsigne2(gmael(V, 9, 2));
  long s10 = mygsigne2(gmael(V, 10, 2)), sig1, sig2;
  if (s8 != s10) return mkvec2(gen_I(), gen_I());
  sig1 = s9 != s10 ? -1 : 1;
  sig2 = -mygsigne2(closure_callgen1(gel(ab, 2), stoi(9)));
  return mkvec2(stoi(sig1), stoi(sig2));
}

GEN
cftype(GEN ab, long prec)
{
  pari_sp ltop = avma;
  GEN T, R, abk;
  int fldouble, ck = cfcheck(ab);
  if (ck >= 5) pari_err_TYPE("cftype", ab);
  if (ck == 3 || ck == 4)
  {
    R = vecfromquad(ab, ck);
    return cftypequad(gel(R, 1), itos(gel(R, 2)), prec);
  }
  if (ck) ab = cfvectoclos(ab);
  fldouble = cfisdouble(ab);
  abk = ab; if (fldouble) ab = cfdoubletosingle(ab);
  T = cftype_work(ab, prec);
  if (gequal0(T)) return T;
  if (fldouble)
  {
    GEN F1, F2, tmp, sigs = cfgetsigns(abk, prec);
    GEN sig1 = gel(sigs, 1), sig2 = gel(sigs, 2);
    F1 = cfhalf(gel(T, 1), sig1, 0, prec); F2 = cfhalf(gel(T, 2), sig2, 0, prec);
    tmp = gequal1(gel(F2, 1)) ? gen_2: gel(T, 3);
    T = mkvec3(F1, F2, tmp);
  }
  return gerepilecopy(ltop, cleanmod(T));
}

/* Let [F,E,D,P] code an asymptotic expansion of type
 * n!^F * E^n * e^{(D*n)^{1/2}} * n^P.
 * Compute value at n. */

static GEN
cftypeeval(GEN FEDP, long n, long prec)
{
  pari_sp ltop = avma;
  GEN S, f, e, d, p;
  if (typ(FEDP) == t_CLOSURE) FEDP = closure_callgen0prec(FEDP, prec);
  f = gel(FEDP, 1); e = gel(FEDP, 2); d = gel(FEDP, 3); p = gel(FEDP, 4);
  S = gequal0(f) ? gen_1 : gpow(mpfactr(n, prec), f, prec);
  if (!gequal1(e)) S = gmul(S, gpowgs(e, n));
  if (!gequal0(d)) S = gmul(S, gexp(gsqrt(gmulsg(n, d), prec), prec));
  if (!gequal0(p)) S = gmul(S, gpow(stoi(n), p, prec));
  return gerepileupto(ltop, S);
}

static long
newacc(GEN al, long prec)
{
  long d = itos(Q_denom(al));
  double c = 0.;
  if (gequal0(al)) return prec;
  switch (d)
  {
    case 1: c = 1.612; break;
    case 2: c = 2.645; break;
    case 3: c = 4.79; break;
      /*    default: c = 11.61; break; */
    default: c = 5; break;
  }
  return nbits2prec((long)ceil(c * prec2nbits(prec)));
}

/* Let a(0)+b(0)/(a(1)+b(1)/(a(2)+...)) be a continued
 * fraction; compute [[p1,q1], ..., [pn,qn]]. */

static GEN
cfpnqn_i(GEN ab, GEN al, long N, long prec)
{
  GEN V, a, b, r1, M, C1, C2, a0;
  long n, fl = 0, flab, fla, flb, P, ck = cfcheck(ab);
  if (ck >= 5) pari_err_TYPE("cfpnqn", ab);
  if (ck == 1 || ck == 2) ab = cfvectoclos(ab);
  if (ck == 3) ab = cfquadtoclos(ab);
  a = gel(ab, 1); b = gel(ab, 2);
  flab = cfisdouble(ab); fla = flab & 1L; flb = flab & 2L;
  if (!N) return cgetg(1, t_VEC);
  if (N < 0) { fl = 1; N = -N; }
  V = cgetg(N + 1, t_VEC);
  if (gequal(al, gen_m1)) { P = 0; r1 = gen_1; }
  else { P = newacc(al, prec); r1 = real_1(P); }
  a0 = myevalp2(a, fla, 0, P);
  gel(V, 1) = mkvec2(gadd(gmul(a0, myevalp2(a, fla, 1, P)), gmul(r1, myevalp2(b, flb, 0, P))), gmul(r1, myevalp2(a, fla, 1, P)));
  if (N > 1)
  {
    gel(V, 2) = gadd(gmul(myevalp2(a, fla, 2, P), gel(V, 1)), gmul(myevalp2(b, flb, 1, P), mkvec2(myevalp2(a, fla, 0, P), gen_1)));
    for (n = 2; n <= N - 1; n++)
      gel(V, n + 1) = gadd(gmul(myevalp2(a, fla, n + 1, P), gel(V, n)), gmul(myevalp2(b, flb, n, P), gel(V, n - 1)));
  }
  if (!fl) return V;
  M = cgetg(3, t_MAT); C1 = cgetg(3, t_COL); C2 = cgetg(3, t_COL);
  gel(M, 1) = C1; gel(M, 2) = C2;
  gel(C1, 1) = gmael(V, N, 1); gel(C1, 2) = gmael(V, N, 2);
  if (N > 1)
  { gel(C2, 1) = gmael(V, N - 1, 1); gel(C2, 2) = gmael(V, N - 1, 2); }
  else { gel(C2, 1) = a0; gel(C2, 2) = gen_1; }
  return M;
}

static GEN
cfpnqn_work(GEN ab, GEN gN, long prec)
{
  pari_sp ltop = avma;
  GEN al = gen_m1;
  long tn = typ(gN);
  if (tn == t_REAL)
  {
    GEN T = cftype(ab, prec);
    if (gequal0(T)) al = ghalf;
    else al = gequal0(gmael(T, 1, 3)) ? gen_1 : ghalf;
    gN = ground(gN);
  }
  else if (tn != t_INT) pari_err_TYPE("cfpnqn", gN);
  return gerepilecopy(ltop, cfpnqn_i(ab, al, itos(gN), prec));
}

static GEN
cfpnqnfloat(GEN ab, long N, long prec)
{ return cfpnqn_work(ab, gmulsg(N, real_1(prec)), prec); }

/* ab checks done in cfpnqn_i */
GEN
cfpnqn(GEN ab, GEN gN, long fl, long prec)
{
  pari_sp ltop = avma;
  GEN M, M1, M2, qm, qm1;
  long flz = gequal0(gN);
  if (!isreal(gN) || gsigne(gN) < 0) pari_err_TYPE("cfpnqn", gN);
  if (!fl) return cfpnqn_work(ab, gN, prec);
  gN = flz ? gen_m1 : gneg(gN);
  M = cfpnqn_work(ab, gN, prec);
  if (flz)
  {
    switch(fl)
    {
      case 1: M[1] = M[2]; gel(M, 2) = mkcol2(gen_1, gen_0);
        return gerepilecopy(ltop, M);
      case 2: case 3: M1 = gel(M, 2);
        return gerepileupto(ltop, gdiv(gel(M1, 1), gel(M1, 2)));
      default: pari_err_TYPE("cfpnqn", stoi(fl));
    }
  }
  switch(fl)
  {
    case 1: return gerepileupto(ltop, M);
    case 2: M1 = gel(M, 1);
      return gerepileupto(ltop, gdiv(gel(M1, 1), gel(M1, 2)));
    case 3: M1 = gel(M, 1), M2 = gel(M, 2);
      qm = gel(M1, 2); qm1 = gel(M2, 2);
      return gerepileupto(ltop, gdiv(gsub(gmul(gel(M1, 1), qm1), gmul(gel(M2, 1), qm)), gmul(qm, qm1)));
    default: pari_err_TYPE("cfpnqn", stoi(fl));
  }
  return gen_0; /*LCOV_EXCL_LINE*/
}

GEN
_cfvec(GEN gN, GEN ab, GEN al, GEN mulprec)
{
  pari_sp ltop = avma;
  long N = itos(gN), mul = mulprec[1], prec = mulprec[2], n;
  GEN V = cfpnqn_i(ab, al, mul * N, prec), W = cgetg(N + 1, t_VEC);
  for (n = 1; n <= N; n++)
  {
    GEN pq = gel(V, mul * n);
    gel(W, n) = gdiv(gel(pq, 1), gel(pq, 2));
  }
  return gerepilecopy(ltop, W);
}

/* Compute limit. */
/* Case 1: 1/n!^F, case 2: 1/n!, case 3: exp(-(Dn)^(1/2)),
   case 4: (-1)^n/n^P, case 5: 0, case 6: 1/E^n,
   case 7: exp(-(Dn)^(1/2)), case 8: 1/n^P,
   case 9: 1/log(n). */


static GEN
cfcalc(GEN ab, GEN al, long N, long prec)
{
  GEN pq = gel(cfpnqn_i(ab, al, N, prec), N);
  return gprec_wtrunc(gdiv(gel(pq, 1), gel(pq, 2)), prec);
}

/* Convergence in 1/n!^f */
static GEN
cflim1(GEN ab, long f, GEN E, long prec)
{
  long B = prec2nbits(prec), N;
  double bb = B * M_LN2 / f;
  double aa = 1 - log(gtodouble(gabs(E, prec))) / f;
  N = (long)ceil(solvemullog(aa, bb)) + 1;
  return cfcalc(ab, gen_1, N, prec);
}

/* Convergence in exp(-(Dn)^(1/2)) */
static GEN
cflim3(GEN ab, GEN D, long prec)
{
  long B = prec2nbits(prec), N;
  double u = B * M_LN2;
  double v = 0.5 * fabs(gtodouble(gadd(greal(D), gabs(D, prec))));
  N = (long)ceil(u * u / v) + 1;
  return cfcalc(ab, ghalf, N, prec);
}

/* Convergence in 1/E^n */
static GEN
cflim6(GEN ab, GEN E, long prec)
{
  long B = prec2nbits(prec), N;
  double u = B * M_LN2;
  N = (long)ceil(u / log(gtodouble(gabs(E, prec)))) + 1;
  return cfcalc(ab, gen_1, N, prec);
}

/* Convergence in 1/n^P */
static GEN
cflim4(GEN ab, GEN P, long mul, long prec)
{
  GEN VU, al;
  if (!mul) mul = 10;
  P = greal(P);
  al = typ(P) == t_REAL ? gen_1 : ginv(gmin(stoi(3), Q_denom(P)));
  VU = strtoclosure("_cfvec", 3, ab, al, mkvecsmall2(mul, prec));
  return limitnum0(VU, al, prec);
}

static GEN
cfgettail(GEN ab, GEN R, long N)
{
  GEN V = concat(mkvec2(mkvec2(gen_1, gen_0), mkvec2(myeval(gel(ab, 1), 0), gen_1)), cfpnqn_i(ab, gen_m1, N - 1, 0));
  GEN bnm1 = myeval(gel(ab, 2), N - 1);
  GEN num = gsub(gmul(bnm1, gmael(V, N, 1)), gmul(gmul(bnm1, gmael(V, N, 2)), R));
  GEN den = gsub(gmul(gmael(V, N + 1, 2), R), gmael(V, N + 1, 1));
  return gdiv(num, den);
}

static GEN cflimitquad(GEN V12, long e, long prec);

GEN
cflimit(GEN ab, long tail, long mul, long prec)
{
  pari_sp ltop = avma;
  GEN T, FEDP, R;
  long t, ck = cfcheck(ab);
  if (ck >= 5) pari_err_TYPE("cflimit", ab);
  if (ck == 3 || ck == 4)
  {
    if (ck == 3) ab = cfquadtoclos(ab);
    R = vecfromquad(ab, 4); R = cflimitquad(gel(R, 1), itos(gel(R, 2)), prec);
  }
  else
  {
    if (ck) ab = cfvectoclos(ab);
    if (cfisdouble(ab)) ab = cfdoubletosingle(ab);
    T = cftype(ab, prec);
    if (gequal0(T)) { avma = ltop; return T; }
    FEDP = gel(T, 2); t = itos(gel(T, 3));
    switch (t)
    {
      case 1: R = cflim1(ab, itos(gel(FEDP, 1)), gel(FEDP, 2), prec); break;
      case 2: R = cflim1(ab, 1, gel(FEDP, 2), prec); break;
      case 6: R = cflim6(ab, gel(FEDP, 2), prec); break;
      case 3: case 7: R = cflim3(ab, gel(FEDP, 3), prec); break;
      case 9: ab = cfbauer(ab, 0, prec);
        if (gequal0(ab))
        {
          pari_warn(warner, "logarithmic convergence, cannot determine limit");
          return gen_0;
        }
        /* fall through */
      case 4: if (odd(mul)) mul++; /* fall through */
      case 8: R = cflim4(ab, gel(FEDP, 4), mul, prec); break;
      default: avma = ltop; return gen_0;
    }
  }
  if (tail) R = cfgettail(ab, R, tail);
  return gerepilecopy(ltop, R);
}

/* f(n) known function such that q(n) is asymptotic to
 * C.[F,E,D,P](n) (syntax as above) for some constant C
 * with asymptotic behavior in integral powers of 1/n^al.
 * Compute C. All parameters MUST be given as closures. */
GEN
_cfqnvec(GEN gN, GEN ab, GEN FEDP, GEN mulprec)
{
  long N = itos(gN), mul = mulprec[1], prec = mulprec[2], n;
  GEN V = cfpnqnfloat(ab, mul * N, prec), W = cgetg(N + 1, t_VEC);
  for (n = 1; n <= N; n++)
    gel(W, n) = gdiv(gmael(V, mul * n, 2), cftypeeval(FEDP, mul * n, prec));
  return W;
}

static GEN
cfqnasymp(GEN ab, long mul, long prec)
{
  GEN T, FEDP, VU, R, al = ghalf, abk = ab;
  long precnew;
  int fldouble = cfisdouble(ab);
  if (fldouble) ab = cfdoubletosingle(ab);
  T = cftype(ab, prec); if (gequal0(T)) return T;
  FEDP = gel(T, 1);
  al = gequal0(gel(FEDP, 3)) && typ(gel(FEDP, 4)) == t_INT ? gen_1 : ghalf;
  precnew = newacc(al, prec);
  T = cftype(ab, precnew); FEDP = gel(T, 1);
  if (!mul) mul = gequal0(gel(FEDP, 3)) ? 10 : 30;
  VU = strtoclosure("_cfqnvec", 3, ab, FEDP, mkvecsmall2(mul, precnew));
  R = limitnum0(VU, al, prec);
  if (fldouble)
  {
    T = cfhalf(gel(T, 1), gel(cfgetsigns(abk, prec), 1), 1, precnew);
    gel(T, 5) = gmul(R, gel(T, 5));
  }
  else T = concat(FEDP, R);
  return T;
}

/* Assume known limit S, and f(n) a known function such that
 * S-p(n)/q(n) is asymptotic to C/f(n) = C/[F,E,D,P](n)
 * (syntax as above) for some constant C with asymptotic
 * behavior in integral powers of 1/n^al. Compute C.
 * All parameters MUST be given as closures. */
GEN
_cfSmpnqnasympvec(GEN gN, GEN ab, GEN S, GEN FEDP, GEN mulprec)
{
  long N = itos(gN), mul = mulprec[1], prec = mulprec[2], n;
  long B = prec2nbits(prec) + gexpo(cftypeeval(FEDP, mul * N, prec));
  GEN V, W = cgetg(N + 1, t_VEC), s;
  prec = nbits2prec(B);
  V = cfpnqnfloat(ab, mul * N, prec);
  s = typ(S) == t_VEC ? cflimit(ab, 0, mul, prec) : myeval0(S, prec);
  for (n = 1; n <= N; n++)
  {
    GEN pq = gel(V, mul * n);
    gel(W, n) = gmul(cftypeeval(FEDP, mul * n, prec), gsub(s, gdiv(gel(pq, 1), gel(pq, 2))));
  }
  return W;
}

static GEN
cfSmpnqnasymp(GEN ab, GEN S, long mul, long prec)
{
  GEN T, FEDP, VU, R, al = ghalf, abk = ab;
  long precnew;
  int fldouble = cfisdouble(ab);
  if (fldouble) ab = cfdoubletosingle(ab);
  T = cftype(ab, prec); if (gequal0(T)) return T;
  FEDP = gel(T, 2);
  al = gequal0(gel(FEDP, 3)) && typ(gel(FEDP, 4)) == t_INT ? gen_1 : ghalf;
  precnew = newacc(al, prec);
  T = cftype(ab, precnew); FEDP = gel(T, 2);
  if (!mul) mul = gequal0(gel(FEDP, 3)) ? 10 : 30;
  if (!S) S = cgetg(1, t_VEC);
  VU = strtoclosure("_cfSmpnqnasympvec", 4, ab, S, FEDP, mkvecsmall2(mul, precnew));
  R = limitnum0(VU, al, prec);
  if (fldouble)
  {
    T = cfhalf(gel(T, 2), gel(cfgetsigns(abk, prec), 2), 1, precnew);
    gel(T, 5) = gdiv(R, gel(T, 5));
  }
  else T = concat(FEDP, R);
  return T;
}

static GEN cfasympquad(GEN V12, long e, long prec);

/* code = 0: all, code = 1: qn, code = 2: S - pn/qn */
GEN
cfasymp(GEN ab, long code, long mul, long prec)
{
  pari_sp ltop = avma;
  GEN T, S = gen_0;
  GEN FEDPCq = gen_0, FEDPCS = gen_0, R = gen_0;
  long ck = cfcheck(ab);
  if (code < 0 || code > 2) pari_err(e_MISC, "incorrect flag in cfasymp");
  if (ck >= 5) pari_err_TYPE("cfasymp", ab);
  if (ck == 3 || ck == 4)
  {
    R = vecfromquad(ab, ck);
    R = cfasympquad(gel(R, 1), itos(gel(R, 2)), prec);
    if (code == 0) return R;
    S = code == 1 ? gel(R, 2) : gel(R, 3);
    return gerepilecopy(ltop, S);
  }
  if (ck) ab = cfvectoclos(ab);
  T = cftype(ab, prec); if (gequal0(T)) { avma = ltop; return gen_0; }
  if (gequalgs(gel(T, 3), 9))
  {
    pari_warn(warner, "logarithmic convergence, cannot determine asymptotics");
    avma = ltop; return gen_0;
  }
  if (code == 0 || code == 1) FEDPCq = cfqnasymp(ab, mul, prec);
  if (code == 0 || code == 2) FEDPCS = cfSmpnqnasymp(ab, NULL, mul, prec);
  if (code == 0) S = cflimit(ab, 0, mul, prec);
  switch (code)
  {
    case 1: R = FEDPCq; break;
    case 2: R = FEDPCS; break;
    case 0: R = mkvec4(S, FEDPCq, FEDPCS, gel(T, 3)); break;
  }
  return gerepilecopy(ltop, R);
}

/* CF Acceleleration */

static GEN
ratint(GEN V, long t)
{
  pari_sp ltop = avma;
  GEN A, B, M, a0, X, R, Xm, num, den;
  long d, m;
  d = (lg(V) - 2) >> 1;
  M = cgetg(2 * d + 1, t_MAT);
  for (m = 1; m <= 2 * d; m++)
  {
    GEN C = cgetg(2 * d + 1, t_COL), mj = gen_1;
    long j;
    for (j = 1; j <= d; j++)
    {
      mj = mulsi(m, mj);
      gel(C, j) = gmul(gel(V, m + 1), mj);
      gel(C, d + j) = negi(mj);
    }
    gel(M, m) = C;
  }
  M = gtrans(M);
  B = cgetg(2 * d + 1, t_COL); a0 = gel(V, 1);
  for (m = 1; m <= 2 * d; m++) gel(B, m) = gsub(a0, gel(V, m + 1));
  A = inverseimage(M, B); if (lg(A) == 1) { avma = ltop; return gen_0; }
  if (t < 0) t = 0; X = pol_x(t);
  num = a0; den = gen_1; Xm = gen_1;
  for (m = 1; m <= d; m++)
  {
    Xm = gmul(X, Xm);
    num = gadd(num, gmul(gel(A, d + m), Xm));
    den = gadd(den, gmul(gel(A, m), Xm));
  }
  R = gdiv(num, den);
  R = gsubst(R, t, gsubgs(X, 1)); /* when interpolation starts at 1 */
  return gerepileupto(ltop, R);
}

static GEN
myevaldoub(GEN a, long n, long fl)
{
  GEN tmp = myeval(a, n);
  return fl ? gel(tmp, fl) : tmp;
}

static GEN
myevalgendoub(GEN a, GEN gn, long fl)
{
  GEN tmp = myevalgen(a, gn);
  return fl ? gel(tmp, fl) : tmp;
}

static GEN polratint_i(GEN V);

static GEN
treatpol(GEN V, long vn)
{
  long maxdeg = 0, lv = lg(V), i, j;
  for (i = 1; i < lv; i++)
  {
    GEN Vi = gel(V, i);
    if (gequal0(Vi) || isreal(Vi)) continue;
    if (typ(Vi) != t_POL) return NULL;
    maxdeg = maxss(maxdeg, poldegree(Vi, vn));
  }
  if (maxdeg)
  {
    GEN R = gen_0, N = pol_x(vn);
    for (i = 0; i <= maxdeg; i++)
    {
      GEN T = cgetg(lv, t_VEC);
      for (j = 1; j < lv; j++) gel(T, j) = polcoef(gel(V, j), i, vn);
      R = gadd(R, gmul(polratint_i(T), gpowgs(N, i)));
    }
    return R;
  }
  return NULL;
}

static GEN
polratint_i(GEN V)
{
  GEN W, C, R, T, Vi, LV;
  long lv = lg(V), tv, i, j;
  if (typ(V) != t_VEC) pari_err_TYPE("polratint", V);
  if (lv == 1) return gen_0;
  tv = typ(gel(V, 1));
  if (tv == t_VEC)
  {
    long lw = lg(gel(V, 1));
    for (i = 2; i < lv; i++)
    {
      Vi = gel(V, i);
      if (typ(Vi) != t_VEC || lg(Vi) != lw) return gen_0;
    }
    R = cgetg(lw, t_VEC);
    for (i = 1; i < lw; i++)
    {
      T = cgetg(lv, t_VEC);
      for (j = 1; j < lv; j++) gel(T, j) = gmael(V, j, i);
      gel(R, i) = polratint_i(T);
    }
    return R;
  }
  R = treatpol(V, fetch_user_var("n"));
  if (R) return R;
  LV = variables_vecsmall(V);
  if (lg(LV) > 1)
  { R = treatpol(V, LV[1]); if (R) return R; }
  W = vecslice(V, 1, lv - 2); C = gel(V, lv - 1);
  R = polint(W, NULL, NULL, NULL);
  if (!gequal(C, gsubst(R, 0, stoi(lv - 1))))
  {
    R = ratint(W, 0);
    if (!gequal(C, gsubst(R, 0, stoi(lv - 1)))) return gen_0;
  }
  return R;
}

/* Rational interpolation. Export ? */
GEN
polratint(GEN V)
{
  pari_sp ltop = avma;
  return gerepilecopy(ltop, polratint_i(V));
}

#if 0
static GEN
clostopol_i(GEN a, long lim1, long lim2, long fl)
{
  GEN V = cgetg(lim2 + 2, t_VEC), R;
  long n;
  for (n = 1; n <= lim2 + 1; n++) gel(V, n) = myevaldoub(a, n + lim1, fl);
  R = polratint_i(V);
  if (!R || gequal0(R)) return myevalgendoub(a, pol_x(0), fl);
  return gsubst(R, 0, gsubgs(pol_x(0), lim1));
}
#endif

static GEN
clostopol_i(GEN a, long lim1, long lim2, long fl)
{
  GEN V = cgetg(lim2 + 1, t_VEC), C, R, L = stoi(lim2 + 1);
  long n;
  for (n = 1; n <= lim2; n++) gel(V, n) = myevaldoub(a, n + lim1, fl);
  C = myevaldoub(a, lim1 + lim2 + 1, fl);
  R = polint(V, NULL, NULL, NULL);
  if (!gequal(C, gsubst(R, 0, L)))
  {
    R = ratint(V, 0);
    if (!gequal(C, gsubst(R, 0, L))) return myevalgendoub(a, pol_x(0), fl);
  }
  return gsubst(R, 0, gsubgs(pol_x(0), lim1));
}

/* Assume a polynomial of degree <= lim2 for n > lim1. */
static GEN
clostopol(GEN a, long lim1, long lim2)
{
  GEN R1, R2;
  if (typ(a) != t_CLOSURE) pari_err_TYPE("cftopol", a);
  if (!lim2) lim2 = 10;
  if (!lim1) lim1 = 4;
  if (!closisdouble(a)) return clostopol_i(a, lim1, lim2, 0);
  R1 = clostopol_i(a, lim1, lim2, 1); R2 = clostopol_i(a, lim1, lim2, 2);
  return mkvec2(R1, R2);
}

GEN
cftopol(GEN ab, long t, long lim1, long lim2)
{
  pari_sp ltop = avma;
  GEN AB;
  long ta = typ(ab), la, i;
  if (iscmpx(ab) || ta == t_POL) return ab;
  if (t < 0) t = 0;
  if (ta == t_CLOSURE) AB = clostopol(ab, lim1, lim2);
  else
  {
    if (ta != t_VEC) pari_err_TYPE("cftopol", ab);
    la = lg(ab);
    if (la == 5 && typ(gel(ab, 1)) == t_VEC)
    {
      AB = cgetg(la, t_VEC);
      for (i = 1; i < la; i++)
      {
        GEN tmp = gel(ab, i);
        if (typ(tmp) != t_VEC || lg(tmp) == 1) pari_err_TYPE("cftopol", ab);
        gel(AB, i) = gel(tmp, lg(tmp) - 1);
      }
      return gerepilecopy(ltop, simplify(gsubst(AB, gvar(AB), pol_x(t))));
    }
    if ((la == 3 || la == 4) && typ(gel(ab, la - 2)) == t_VEC && typ(gel(ab, la - 1)) == t_VEC)
    { ab = cfvectoclos(ab); la = lg(ab); }
    AB = cgetg(la, t_VEC);
    for (i = 1; i < la; i++) gel(AB, i) = clostopol(gel(ab, i), lim1, lim2);
  }
  return gerepileupto(ltop, simplify(gsubst(AB, 0, pol_x(t))));
}

GEN
_cfabser(GEN gN, GEN f, GEN g, GEN F)
{
  long z = gequal0(F);
  if (gequal0(gN)) return z ? gen_0 : gen_1;
  if (z) return gequal1(gN) ? cc1(f, gN) : gadd(cc1(f, gN), cc1(g, gsubgs(gN, 1)));
  return gneg(gmul(cc1(f, gN), cc1(g, gN)));
}

static GEN
cffromsernum(GEN f, GEN g)
{
  pari_sp ltop = avma;
  return gerepilecopy(ltop, mkvec2(strtoclosure("_cfabser", 3, f, g, gen_0), strtoclosure("_cfabser", 3, f, g, gen_1)));
}

GEN
_cfRC(GEN gn, GEN R, GEN gvr, GEN a1)
{
  GEN Rn = gsubst(R, itos(gvr), gn);
  if (gequal1(gn) && gequal0(gadd(Rn, a1))) Rn = gaddgs(Rn, 1);
  return Rn;
}

GEN
_cfDC(GEN gn, GEN ab, GEN RC)
{
  GEN a = gel(ab, 1), b = gel(ab, 2), gn1 = gaddsg(1, gn);
  return gsub(gmul(cc1(RC, gn), gadd(cc1(a, gn1), cc1(RC, gn1))), cc1(b, gn));
}

#if 0
GEN
_cfabn(GEN gn, GEN ab, GEN F, GEN RC, GEN DC)
{
  GEN a = gel(ab, 1), b = gel(ab, 2);
  GEN A = gadd(cc1(a, gn), cc1(RC, gn)), gn1, gn2;
  long f = gequal0(F);
  if (gequal0(gn)) return f ? A : gneg(cc1(DC, gen_0));
  gn1 = gsubgs(gn, 1);
  if (f)
  {
    gn2 = gsubgs(gn, 2);
    return gequal1(gn) ? A : gsub(A, gdiv(gmul(cc1(RC, gn2), cc1(DC, gn1)), cc1(DC, gn2)));
  }
  return gdiv(gmul(cc1(b, gn1), cc1(DC, gn)), cc1(DC, gn1));
}

static GEN
endfbloop(GEN ab, GEN RC)
{
  GEN DC = strtoclosure("_cfDC", 2, ab, RC);
  if (gequal0(cc1(DC, stoi(3)))) return NULL;
  return mkvec4(strtoclosure("_cfabn", 4, ab, gen_0, RC, DC), strtoclosure("_cfabn", 4, ab, gen_1, RC, DC), RC, DC);
}
#endif

GEN
_cfabn2(GEN gn, GEN ab, GEN F, GEN RC, GEN DC)
{
  GEN a = gel(ab, 1), b = gel(ab, 2), gp1, gn1;
  long f = gequal0(F);
  if (gequal0(gn))
  {
    if (f) return gadd(cc1(a, gn), gdiv(cc1(b, gn), gadd(cc1(a, gen_1), cc1(RC, gen_1))));
    return gdiv(gmul(cc1(b, gn), cc1(DC, gen_1)), gsqr(gadd(cc1(a, gen_1), cc1(RC, gen_1))));
  }
  if (!f) return gdiv(gmul(cc1(b, gn), cc1(DC, gaddgs(gn, 1))), cc1(DC, gn));
  if (gequal1(gn))
    return gdiv(gadd(gmul(gadd(cc1(a, gen_2), cc1(RC, gen_2)), cc1(a, gn)), cc1(b, gn)), gadd(cc1(a, gn), cc1(RC, gn)));
  gp1 = gaddgs(gn, 1); gn1 = gsubgs(gn, 1);
  return gsub(gadd(cc1(a, gp1), cc1(RC, gp1)), gdiv(gmul(cc1(RC, gn1), cc1(DC, gn)), cc1(DC, gn1)));
}

static GEN
endfb2loop(GEN ab, GEN RC)
{
  GEN DC = strtoclosure("_cfDC", 2, ab, RC);
  if (gequal0(cc1(DC, stoi(3)))) return NULL;
  return mkvec4(strtoclosure("_cfabn2", 4, ab, gen_0, RC, DC), strtoclosure("_cfabn2", 4, ab, gen_1, RC, DC), RC, DC);
}

static GEN
cfb4(GEN ab, GEN TA, GEN TB, GEN a1, long prec)
{
  GEN a0 = gel(TA, 2), b0 = gel(TB, 2);
  GEN ab0 = gdiv(a0, mysqrt(b0, prec));
  GEN A, B, R, RC, Z, VR, X = pol_x(0), Xn, RES;
  GEN X1 = gdiv(X, gaddsg(1, X));
  long al = itos(gel(TA, 1)), m, vn, si = mygsigne(a0);
  if (si < 0) ab0 = gneg(ab0);
  A = gtoser(gconcat(gen_1, vecslice(TA, 3, al + 2)), 0, prec);
  B = gtoser(gconcat(gen_1, vecslice(TB, 3, al + 3)), 0, prec);
  VR = cgetg(al + 2, t_VEC); R = gadd(gen_1, zeroser(0, al + 2));
  for (m = 1; m <= al + 1; m++)
  {
    gel(VR, m) = geval(Str(mkvec2(strtoGENstr("'r"), stoi(m))));
    R = gadd(R, gmul(gel(VR, m), gpowgs(X, m)));
  }
  Z = gsub(gmul(R, gadd(gmul(gmul(ab0, X), gsubst(A, 0, X1)), gmul(gaddsg(1, X), gsubst(R, 0, X1)))), gdiv(B, gpowgs(gaddsg(1, X), al)));
  R = gen_1; vn = fetch_user_var("n"); Xn = pol_x(vn);
  for (m = 1; m <= al + 1; m++)
  {
    long vm = gvar(gel(VR, m));
    GEN z = gsubst(polcoef(Z, m, 0), vm, X), c = polcoef(z, 1, 0);
    if (gequal0(c)) pari_err(e_MISC, "bug in cfb4");
    c = gneg(gdiv(polcoef(z, 0, 0), c));
    Z = gsubst(Z, vm, c); R = gadd(R, gdiv(c, gpowgs(Xn, m)));
  }
  R = gmul(gmul(R, mysqrt(b0, prec)), gpowgs(Xn, al + 1));
  if (si < 0) R = gneg(R);
  RC = strtoclosure("_cfRC", 3, R, stoi(vn), a1);
  RES = endfb2loop(ab, RC);
  if (!RES) pari_err(e_MISC, "no acceleration found in case 4");
  return RES;
}

static GEN
cfb8(GEN ab, GEN TA, GEN TB, GEN a1, long prec)
{
  GEN a0 = gel(TA, 2), A, B, R, RC, Z, z, RES;
  GEN LR, RR, VR, X = pol_x(0), Xn, P, X1 = gdiv(X, gaddsg(1, X));
  long al = itos(gel(TA, 1)), m, vn, llR, j, ct, jk;
  P = gmael(cftype(ab, prec), 2, 4);
  A = gtoser(gconcat(gen_1, gconcat(vecslice(TA, 3, al + 2), mkvec(gen_0))), 0, prec);
  B = gtoser(gconcat(gen_1, vecslice(TB, 3, al + 3)), 0, prec);
  VR = cgetg(al + 2, t_VEC); R = gadd(gen_1, zeroser(0, al + 2));
  for (m = 1; m <= al + 1; m++)
  {
    gel(VR, m) = geval(Str(mkvec2(strtoGENstr("'r"), stoi(m))));
    R = gadd(R, gmul(gel(VR, m), gpowgs(X, m)));
  }
  Z = gadd(gmul(R, gsubst(gsub(R, gmul2n(A, 1)), 0, X1)), gdiv(B, gpowgs(gaddsg(1, X), al)));
  if (!gequal0(polcoef(Z, 0, 0))) pari_err(e_MISC, "bug 80");
  if (!gequal0(polcoef(Z, 1, 0))) pari_err(e_MISC, "bug 81");
  vn = fetch_user_var("n"); Xn = pol_x(vn);
  z = gsubst(polcoef(Z, 2, 0), gvar(gel(VR, 1)), X);
  if (poldegree(z, 0) != 2) pari_err(e_MISC, "bug 82");
  LR = mypolroots(z, prec); llR = lg(LR); ct = 0; jk = 0;
  if (llR == 3 && typ(P) == t_INT)
  {
    long t1 = typ(gel(LR, 1)), t2 = typ(gel(LR, 2));
    if (t1 != t_POL && t1 != t_RFRAC && t2 != t_POL && t2 != t_RFRAC)
      LR = mkvec(gmin(gel(LR, 1), gel(LR, 2)));
    else LR = mkvec(gel(LR, 2));
    llR = 2;
  }
  RR = cgetg(llR, t_VEC);
  for (j = 1; j < llR; j++)
  {
    GEN tmp = gel(LR, j), Z0 = gsubst(Z, gvar(gel(VR, 1)), tmp);
    R = gaddsg(1, gdiv(tmp, Xn));
    for (m = 2; m <= al; m++)
    {
      long vm = gvar(gel(VR, m));
      GEN z = gsubst(polcoef(Z0, m + 1, 0), vm, X), c = polcoef(z, 1, 0);
      if (gequal0(c)) pari_err(e_MISC, "bug in cfb8");
      c = gneg(gdiv(polcoef(z, 0, 0), c));
      Z0 = gsubst(Z0, vm, c); R = gadd(R, gdiv(c, gpowgs(Xn, m)));
    }
    R = gmul(gmul(R, gneg(gmul2n(a0, -1))), gpowgs(Xn, al));
    RC = strtoclosure("_cfRC", 3, R, stoi(vn), a1);
    RES = endfb2loop(ab, RC);
    if (!RES) gel(RR, j) = gen_0;
    else
    {
      GEN an = gel(RES, 1), bn = gel(RES, 2), T;
      T = cftype(mkvec2(an, bn), prec);
      if (gequal0(T)) gel(RR, j) = gen_0;
      else
      {
        GEN tmp = simplify(gsub(gmael(T, 2, 4), P));
        if (isreal(tmp) && gsigne(tmp) <= 0) gel(RR, j) = gen_0;
        else { ct++; jk = j; gel(RR, j) = RES; }
      }
    }
  }
  if (!ct)
  {
    if (gequal(gel(cftype(ab, prec), 3), stoi(9))) return gen_0;
    pari_err(e_MISC, "no Bauer acceleration found in case 8 ?");
  }
  /*  if (ct > 1) pari_err(e_MISC, "two Bauer accelerations found in case 8 ?"); */
  return gel(RR, jk);
}

static GEN
cfb18(GEN ab, GEN TA, GEN TB, GEN a1, long prec)
{
  GEN a0 = gel(TA, 2), b0 = gel(TB, 2), A, B, R, R1, R2, RC, Z, RES;
  GEN VR, X = pol_x(0), Xn, X1 = gdiv(X, gaddsg(1, X));
  GEN r0, D, d;
  long al = itos(gel(TA, 1)), m, vn;
  A = gtoser(gconcat(gen_1, vecslice(TA, 3, al + 2)), 0, prec);
  B = gtoser(gconcat(gen_1, vecslice(TB, 3, al + 2)), 0, prec);
  VR = cgetg(al + 1, t_VEC); R = gadd(gen_1, zeroser(0, al + 1));
  for (m = 1; m <= al; m++)
  {
    gel(VR, m) = geval(Str(mkvec2(strtoGENstr("'r"), stoi(m))));
    R = gadd(R, gmul(gel(VR, m), gpowgs(X, m)));
  }
  D = gadd(gsqr(a0), gmul2n(b0, 2));
  if (!issquareall(D, &d)) pari_err(e_MISC, "bug 189");
  r0 = mygsigne2(a0) < 0 ? gneg(gadd(a0, d)) : gsub(d, a0);
  r0 = gmul2n(r0, -1);
  R1 = gmul(r0, R); R2 = gadd(gmul(a0, A), R1);
  Z = gsub(gmul(R1, gsubst(R2, 0, X1)), gdiv(gmul(b0, B), gpowgs(gaddsg(1, X), al)));
  if (!gequal0(polcoef(Z, 0, 0))) pari_err(e_MISC, "bug 180");
  vn = fetch_user_var("n"); Xn = pol_x(vn);
  R = gen_1;
  for (m = 1; m <= al; m++)
  {
    long vm = gvar(gel(VR, m));
    GEN z = gsubst(polcoef(Z, m, 0), vm, X), c;
    if (poldegree(z, 0) != 1) pari_err(e_MISC, "bug 182");
    c = gneg(gdiv(polcoef(z, 0, 0), polcoef(z, 1, 0)));
    Z = gsubst(Z, vm, c); R = gadd(R, gdiv(c, gpowgs(Xn, m)));
  }
  R = gmul(gmul(R, r0), gpowgs(Xn, al));
  RC = strtoclosure("_cfRC", 3, R, stoi(vn), a1);
  RES = endfb2loop(ab, RC);
  if (!RES) pari_err(e_MISC, "no Bauer acceleration found in case 18 ?");
  return RES;
}

/* Bauer-Muir modification for case D^+ */
static GEN
cfb7(GEN ab, GEN TA, GEN TB, GEN a1, long prec)
{
  GEN fa, P, R, RC, RES, Xn;
  long vn = fetch_user_var("n"), fl = 0, al = itos(gel(TA, 1));
  if (al != 1) fl = 1;
  else
  {
    fa = gel(factor(clostopol(gel(ab, 2), 0, 0)), 1);
    P = gel(fa, 1); P = gdiv(P, pollead(P, -1));
    if (poldegree(gel(fa, 1), -1) != 1) fl = 1;
  }
  Xn = pol_x(vn);
  R = fl ? gpowgs(Xn, al) : gsubst(P, 0, Xn);
  R = gmul(gdivgs(gel(TA, 2), -2), R);
  RC = strtoclosure("_cfRC", 3, R, stoi(vn), a1);
  RES = endfb2loop(ab, RC);
  if (!RES) return gen_0;
  return RES;
}

static GEN cfclostovecone(GEN a, long lim, long fln);

static GEN
tocf(GEN ab)
{
  return mkvec2(mkvec2(gen_0, gel(ab, 1)), mkvec2(gen_1, gel(ab, 2)));
}

static GEN
iter(GEN ab, GEN rinit, GEN r0)
{
  GEN r = gadd(rinit, r0), a = gel(ab, 1), b = gel(ab, 2), R;
  GEN N, Nm1, Np1, d, a1, b1;
  long t = fetch_user_var("n");
  N = pol_x(t); Np1 = gaddsg(1, N); Nm1 = gsubgs(N, 1);
  R = gadd(gsubst(a, t, Np1), gsubst(r, t, Np1));
  d = gsub(gmul(r, R), b);
  a1 = gsub(R, gmul(gsubst(r, t, Nm1), gdiv(d, gsubst(d, t, Nm1))));
  b1 = gmul(b, gdiv(gsubst(d, t, Np1), d));
  return mkvec2(a1, b1);
}

static GEN
res(GEN A, long t)
{
  return polresultant0(numer(A), denom(A), t, 0);
}

static GEN
iter2(GEN ab, GEN rinit)
{
  GEN a1b1 = iter(ab, rinit, pol_x(fetch_user_var("r0")));
  long t = fetch_user_var("n");
  return nfrootsQ(ggcd(res(gel(a1b1, 1), t), res(gel(a1b1, 2), t)));
}

static GEN
iter2z(GEN ab, GEN rinit)
{
  long tr0 = fetch_user_var("r0");
  GEN a1b1 = iter(ab, rinit, pol_x(tr0));
  long t = fetch_user_var("n"), i;
  GEN fa = gel(factor(ggcd(res(gel(a1b1, 1), t), res(gel(a1b1, 2), t))), 1);
  GEN lr = cgetg(1, t_VEC);
  for (i = 1; i < lg(fa); i++)
  {
    GEN v = gel(fa, i);
    if (poldegree(v, tr0) == 1)
    {
      GEN ro = gneg(gdiv(polcoef(v, 0, tr0), polcoef(v, 1, tr0)));
      lr = gconcat(lr, ro);
    }
  }
  return lr;
}

static GEN
apslow(GEN ab, long ifz, long prec)
{
  GEN abpol, r, rinit, lr0, V, W;
  long t = fetch_user_var("n"), lv, i;
  abpol = cftopol(ab, t, 0, 0);
  r = gel(cfbauer(ab, 1, prec), 3);
  r = gel(r, lg(r) - 1);
  rinit = gsub(r, polcoef(r, 0, t));
  lr0 = ifz ? iter2z(abpol, rinit) : iter2(abpol, rinit);
  lv = lg(lr0); V = cgetg(lv, t_VEC); W = cgetg(lv, t_VEC);
  for (i = 1; i < lv; i++)
  {
    gel(W, i) = gadd(rinit, gel(lr0, i));
    gel(V, i) = tocf(iter(abpol, rinit, gel(lr0, i)));
  }
  return mkvec2(W, V);
}

GEN
cfbauer(GEN ab, long fl, long prec)
{
  pari_sp ltop = avma;
  GEN T, RES, tmp, RC, TA, TB;
  long num, ck = cfcheck(ab);
  if (ck >= 3) pari_err_TYPE("cfbauer", ab);
  if (fl < 0)
  {
    if (ck != 1) ab = cfclostovec(ab, 0);
    return gerepilecopy(ltop, apslow(ab, fl != -1, prec));
  }
  if (ck) ab = cfvectoclos(ab);
  if (cfisdouble(ab))
    pari_err(e_MISC, "cfbauer for double not yet implemented");
  RC = cc1(gel(ab, 1), gen_1);
  T = cftype(ab, prec); num = itos(gel(T, 3));
  if (num == 6)
  {
    GEN E = simplify(gmael(T, 2, 2));
    if (typ(E) == t_INT || typ(E) == t_FRAC) num = signe(E) > 0 ? 18 : 14;
    if (typ(E) == t_POL || typ(E) == t_RFRAC) num = 18;
  }
  TA = cftypeshort(gel(ab, 1), 0); TB = cftypeshort(gel(ab, 2), 0);
  switch (num)
  {
    case 4:  RES = cfb4(ab, TA, TB, RC, prec); break; /* Case P^- */
    case 7:  RES = cfb7(ab, TA, TB, RC, prec); break; /* Case D^+ */
    case 8:  case 9: RES = cfb8(ab, TA, TB, RC, prec); break; /* Cases P^+ and L*/
    case 14: /* fall through */
    case 18: RES = cfb18(ab, TA, TB, RC, prec); break; /* Cases E */
    default: RES = gen_0;
  }
  if (gequal0(RES)) { avma = ltop; return gen_0; }
  tmp = cfclossimplify(mkvec2(gel(RES, 1), gel(RES, 2)), 0);
  gel(RES, 1) = gel(tmp, 1); gel(RES, 2) = gel(tmp, 2);
  if (ck)
  {
    long lr = lg(RES), i;
    GEN tmp2 = cgetg(lr, t_VEC);
    for (i = 1; i < lr; i++)
    {
      GEN tmp3 = cfclostovecone(gel(RES, i), 0, 1);
      if (!tmp3) pari_err(e_MISC, "cannot restore in bauer");
      gel(tmp2, i) = tmp3;
    }
    RES = tmp2;
  }
  return fl ? gerepilecopy(ltop, RES) : gerepilecopy(ltop, vecslice(RES, 1, 2));
}

static int
isterm(GEN bn)
{
  GEN V = strsplit(concat(strtoGENstr(""), bn), NULL);
  GEN pl = strtoGENstr("+"), mi = strtoGENstr("-");
  long i;
  for (i = 1; i < lg(V); i++)
    if (gequal(gel(V, i), pl) || gequal(gel(V, i), mi)) return 1;
  return 0;
}

static GEN
tocharstep(GEN an, GEN bn, GEN R, long flsl)
{
  GEN pl = strtoGENstr("+"), mi = strtoGENstr("-");
  GEN sl = strtoGENstr("/"), op = strtoGENstr("("), cp = strtoGENstr(")");
  long s = mygsigne2(bn);
  if (s == -1) bn = gneg(bn);
  R = gconcat(R, an);
  if (flsl)
  {
    R = gconcat(R, s == 1 ? pl : mi);
    if (isterm(bn))
    { R = gconcat(R, op); R = gconcat(R, bn); R = gconcat(R, cp); }
    else R = gconcat(R, bn);
    R = gconcat(R, sl);
  }
  return R;
}

static GEN
cftopre(GEN ab, long* ptN)
{
  GEN a, b, X, bk;
  long ta, tb, la, lb, er = 0, i, ck = cfcheck(ab);
  if (ck == 1 || ck == 2) ab = cfvectoclos(ab);
  if (ck == 3) ab = cfquadtoclos(ab);
  *ptN = -1; a = gel(ab, 1); b = gel(ab, 2);
  ta = typ(a); tb = typ(b); la = lg(a); lb = lg(b);
  if (tb != t_VEC && tb != t_CLOSURE)
  {
    if (ta != t_VEC) er = 1;
    else
    {
      b = vecslice(a, 2, la - 1); a = concat(gen_0, vecslice(a, 1, la - 2));
      *ptN = la - 2;
    }
  }
  else
  {
    if (ta != t_CLOSURE)
    {
      if (ta != t_VECSMALL || tb != t_VEC) er = 1;
      else
      {
        if (la == 3)
        {
          GEN tmp = cgetg(lb, t_VECSMALL);
          tmp[1] = a[1]; for (i = 2; i < lb; i++) tmp[i] = a[2];
          a = tmp;
        }
        else if (la != lb) er = 1;
        X = pol_x(0); bk = cgetg(lb, t_VEC);
        for (i = 1; i < lb; i++)
          gel(bk, i) = gmul(gel(b, i), gpowgs(X, a[i]));
        b = bk; a = const_vec(lb - 1, gen_1); gel(a, 1) = gen_0;
      }
    }
    else if (tb != t_CLOSURE) er = 1;
  }
  if (er) pari_err_TYPE("cftochar", ab);
  return mkvec2(a, b);
}

GEN
cftochar(GEN ab, long N)
{
  pari_sp ltop = avma;
  GEN R = strtoGENstr(""), op = strtoGENstr("("), cp = strtoGENstr(")");
  GEN sp = strtoGENstr(" "), a, b, V, an, abnew;
  GEN ze = strtoGENstr("0"), pl = strtoGENstr("+");
  long n, i, fl, Nkeep, M, ck = cfcheck(ab);
  if (ck == 1 || ck == 2) ab = cfvectoclos(ab);
  abnew = cftopre(ab, &M);
  a = gel(abnew, 1); b = gel(abnew, 2);
  if (M >= 0) N = M;
  if (!N) N = 6;
  Nkeep = N; fl = cfisdouble(ab); if (fl) N = (N + 1) >> 1;
  for (n = 0; n < N; n++)
  {
    GEN gn = stoi(n), an, bn;
    if (!fl)
    { an = mycc1(a, gn); bn = mycc1(b, gn); R = tocharstep(an, bn, R, 1); }
    else
    {
      long flsl = 0;
      an = mycc2(a, gn, fl & 1L); bn = mycc2(b, gn, fl & 2L);
      R = tocharstep(gel(an, 1), gel(bn, 1), R, 1); R = gconcat(R, op);
      if (n < N - 1 || !(Nkeep & 1L)) flsl = 1;
      R = tocharstep(gel(an, 2), gel(bn, 2), R, flsl);
    }
    if (n < N - 1 || !fl || !(Nkeep & 1L)) R = gconcat(R, op);
  }
  if (!fl || !(Nkeep & 1L))
  {
    an = fl ? mycc2(a, stoi(N), fl & 1L) : mycc1(a, stoi(N));
    R = gconcat(R, fl ? gel(an, 1) : an);
  }
  for (n = 1; n <= Nkeep; n++) R = gconcat(R, cp);
  R = strsplit(R, NULL);
  V = strtoGENstr("");
  for (i = 1; i < lg(R); i++)
  {
    GEN c = gel(R, i);
    if (i == 1 && gequal(c, ze)) continue;
    if (i == 2 && gequal(gel(R, 1), ze) && gequal(c, pl)) continue;
    if (!gequal(c, sp)) V = gconcat(V, c);
  }
  return gerepilecopy(ltop, V);
}

static GEN
totexstep(GEN an, GEN bn, GEN R, long* pts, long flsl)
{
  GEN pl = strtoGENstr("+"), mi = strtoGENstr("-"), cp = strtoGENstr("}{");
  GEN dfrac = strtoGENstr("\\dfrac{");
  long s = mygsigne2(bn);
  *pts = s; if (s == -1) bn = gneg(bn);
  R = gconcat(R, an);
  if (flsl)
  {
    R = gconcat(R, s == 1 ? pl : mi);
    R = gconcat(R, dfrac); R = gconcat(R, bn); R = gconcat(R, cp);
  }
  return R;
}

GEN
cftotex(GEN ab, long N)
{
  pari_sp ltop = avma;
  GEN R = strtoGENstr(""), cp = strtoGENstr("}");
  GEN sp = strtoGENstr(" "), st = strtoGENstr("*"), a, b, V, an, abnew;
  GEN ze = strtoGENstr("0"), pl = strtoGENstr("+");
  GEN vs = cgetg(10000, t_VECSMALL);
  long n, i, fl, Nkeep, M, s, ct = 0, ck = cfcheck(ab);
  if (ck == 1 || ck == 2) ab = cfvectoclos(ab);
  abnew = cftopre(ab, &M);
  a = gel(abnew, 1); b = gel(abnew, 2);
  if (M >= 0) N = M;
  if (!N) N = 6;
  Nkeep = N; fl = cfisdouble(ab); if (fl) N = (N + 1) >> 1;
  for (n = 0; n < N; n++)
  {
    GEN gn = stoi(n), an, bn;
    if (!fl)
    {
      an = mycc1(a, gn); bn = mycc1(b, gn);
      R = totexstep(an, bn, R, &s, 1); ct++; vs[ct] = s;
    }
    else
    {
      long flsl = 0;
      an = mycc2(a, gn, fl & 1L); bn = mycc2(b, gn, fl & 2L);
      R = totexstep(gel(an, 1), gel(bn, 1), R, &s, 1); ct++; vs[ct] = s;
      if (n < N - 1 || !(Nkeep & 1L)) flsl = 1;
      R = totexstep(gel(an, 2), gel(bn, 2), R, &s, flsl);
      if (flsl) { ct++; vs[ct] = s; }
    }
  }
  if (!fl || !(Nkeep & 1L))
  {
    an = fl ? mycc2(a, stoi(N), fl & 1L) : mycc1(a, stoi(N));
    R = gconcat(R, fl ? gel(an, 1) : an);
  }
  setlg(vs, ct+1);
  if (ct >= 2 && vs[ct - 1] == -1) R = concat(R, strtoGENstr("-\\ddots"));
  else R = concat(R, strtoGENstr("+\\ddots"));
  for (n = 1; n <= Nkeep; n++) R = gconcat(R, cp);
  R = strsplit(R, NULL);
  V = strtoGENstr("");
  for (i = 1; i < lg(R); i++)
  {
    GEN c = gel(R, i);
    if (i == 1 && gequal(c, ze)) continue;
    if (i == 2 && gequal(gel(R, 1), ze) && gequal(c, pl)) continue;
    if (!gequal(c, sp) && !gequal(c, st)) V = gconcat(V, c);
  }
  return gerepilecopy(ltop, V);
}

static GEN
cffromserformalfull(GEN f)
{
  GEN X, Gm1, G0, Vp, Va;
  long v, Nk, k, N, vf;
  if (typ(f) != t_SER) pari_err_TYPE("cffromser", f);
  vf = gvar(f); X = pol_x(vf); v = valp(f); f = gdiv(f, gpowgs(X, v));
  G0 = gtovec(f); N = lg(G0) - 1;
  Vp = cgetg(N + 2, t_VECSMALL); Va = cgetg(N + 2, t_VEC);
  Vp[1] = v; gel(Va, 1) = polcoef(f, 0, vf);
  G0 = gdiv(G0, gel(Va, 1));
  Gm1 = zerovec(N); gel(Gm1, 1) = gen_1;
  Nk = N; k = 1;
  while(1)
  {
    long fl = 0, n;
    k++;
    for (n = 1; n <= Nk; n++)
    {
      GEN al = gsub(gel(G0, n), gel(Gm1, n));
      if (!gequal0(al))
      {
        GEN G1;
        long pk = n - 1, m;
        Vp[k] = pk; gel(Va, k) = gneg(al); Nk -= pk; /* why gneg ? */
        G1 = cgetg(Nk + 1, t_VEC);
        for (m = 1; m <= Nk; m++)
          gel(G1, m) = gdiv(gsub(gel(G0, m + pk), gel(Gm1, m + pk)), al);
        Gm1 = G0; G0 = G1; fl = 1; break;
      }
    }
    if (!fl && Nk > 0) gel(Va, k) = gen_0;
    if (!fl || Nk <= 0)
      return mkvec2(vecslice(Vp, 1, k - 1), vecslice(Va, 1, k - 1));
  }
}

static GEN
mygtoser(GEN S, long precdl)
{
  long ts = typ(S), v;
  if (ts == t_SER) return S;
  v = (ts == t_RFRAC || ts == t_POL) ? gvar(S) : 0;
  return gtoser(S, v, precdl + 1);
}

/* Quodif algorithm: compute vector c such that
   S = c[1] / (1 + c[2]z / (1 + c[3]z / (1 + ... c[N]z))) */
static GEN
cffromserformal(GEN S, long flag, long precdl)
{
  pari_sp ltop = avma;
  GEN X, Sm, RES;
  S = mygtoser(S, precdl);
  if (flag) RES = cffromserformalfull(S);
  else
  {
    long dou = 1, vp, i, v;
    v = gvar(S); X = pol_x(v); S = gdiv(S, gpowgs(X, vp = valp(S)));
    Sm = gsubst(S, v, gneg(X));
    if (gequal(Sm, S)) { S = gsubstpol(S, gsqr(X), X); dou = 2; }
    S = gtovec(S);
    for (i = 1; i < lg(S); i++)
      if (gequal0(gel(S, i))) gel(S, i) = gadd(gel(S, i), pol_x(1));
    RES = mkvec2(mkvecsmall2(vp, dou), gsubst(quodif(S, -1), 1, gen_0));
  }
  return gerepilecopy(ltop, RES);
}

static GEN
cftoser2(GEN ab, long N, long t)
{
  pari_sp ltop = avma;
  GEN a, b, V, vnm1, vnm2, A, B, R;
  long v, d1, d2;
  if (cfisdouble(ab)) ab = cfdoubletosingle(ab);
  a = gel(ab, 1); b = gel(ab, 2);
  if (!N) N = 6;
  V = concat(mkvec2(mkvec2(gen_1, gen_0), mkvec2(myeval(a, 0), gen_1)), cfpnqn_i(ab, gen_m1, N - 1, 0));
  A = myeval(a, N); B = myeval(b, N - 1);
  vnm1 = gel(V, N + 1); vnm2 = gel(V, N);
  v = t < 0 ? maxss(maxss(gvar(V), gvar(A)), gvar(B)) : t;
  R = gadd(gmul(A, vnm1), gmul(B, vnm2));
  R = gdiv(gel(R, 1), gel(R, 2));
  d1 = poldegree(numer(R), v); if (d1 < 0) d1 = 0;
  d2 = poldegree(denom(R), v); if (d2 < 0) d2 = 0;
  return gerepileupto(ltop, gadd(R, zeroser(v, d1 + d2 + 1)));
}

GEN
cftoser(GEN V, long N, long t)
{
  pari_sp ltop = avma;
  GEN S, VE, VC, X;
  long lve, lvc, i, fl, ex = 1, ck = cfcheck(V);
  if (ck == 3 || ck == 4) pari_err_TYPE("cftoser", V);
  if (ck == 1 || ck == 2) { V = cfvectoclos(V); ck = 0; }
  if (ck == 0) return cftoser2(V, N, t);
  VE = gel(V, 1); VC = gel(V, 2);
  if (t < 0) t = 0; X = pol_x(t);
  lve = lg(VE); lvc = lg(VC); fl = 0;
  if (lve == 3)
  {
    GEN VEN;
    switch (lvc)
    {
      case 1: S = zeroser(t, VE[1]); fl = 1; break;
      case 2: S = gmul(gel(VC, 1), gmul(gpowgs(X, VE[1]), gaddsg(1, zeroser(t, VE[2])))); fl = 1; break;
      default: VEN = cgetg(lvc, t_VECSMALL); VEN[1] = VE[1];
        for (i = 2; i < lvc; i++) VEN[i] = VE[2];
        VE = VEN; lve = lvc; ex = VE[2];
    }
  }
  if (!fl)
  {
    if (lve != lvc)
      pari_err(e_MISC, "length error in cftoser");
    if (N) lve = minss(lve, N + 1);
    S = zeroser(t, ex);
    for (i = lve - 1; i >= 1; i--)
      S = gdiv(gmul(gel(VC, i), gpowgs(X, VE[i])), gaddsg(1, S));
  }
  return gerepileupto(ltop, S);
}

GEN
_cfabn3(GEN gn, GEN f, GEN a, GEN F)
{
  long z = gequal0(F);
  if (gequal0(gn)) return z ? cc1(f, gn) : gmul(a, cc1(f, gen_1));
  if (z)
    return gequal1(gn) ? gn : gaddsg(1, gmul(a, gdiv(cc1(f, gn), cc1(f, gsubgs(gn, 1)))));
  return gneg(gmul(a, gdiv(cc1(f, gaddsg(1, gn)), cc1(f, gn))));
}

static GEN
cffromservisk(GEN f, GEN g, long precdl)
{
  pari_sp ltop = avma;
  GEN V0, V1, R;
  long N, i, k, v;
  if (!g) g = gen_1;
  if (typ(f) == t_SER) precdl = minss(precdl, lg(f) - 3);
  f = mygtoser(f, precdl); g = mygtoser(g, precdl);
  v = gvar(f);
  if (gvar(g) != v) pari_err_TYPE("cffomser", mkvec2(f, g));
  N = precdl + 1;
  V0 = cgetg(N + 1, t_VEC); V1 = cgetg(N + 1, t_VEC); R = cgetg(N + 2, t_VEC);
  for (i = 0; i < N; i++)
  { gel(V0, i + 1) = polcoef(g, i, v); gel(V1, i + 1) = polcoef(f, i, v); }
  gel(R, 1) = gel(V0, 1); gel(R, 2) = gel(V1, 1);
   for (k = 2; k <= N; k++)
  {
    GEN V2 = cgetg(N + 2 - k, t_VEC);
    GEN ckm2 = gel(V0, 1), ckm1 = gel(V1, 1);
    long j;
    for (j = 0; j < N + 1 - k; j++)
      gel(V2, j + 1) = gsub(gmul(ckm1, gel(V0, j + 2)), gmul(ckm2, gel(V1, j + 2)));
    V0 = V1; V1 = V2; gel(R, k + 1) = gel(V1, 1);
  }
  return gerepilecopy(ltop, R);
}

#if 0
static GEN
cftwoandfour(GEN S)
{
  pari_sp ltop = avma;
  GEN VD, VN, Z;
  long va, v;
  if (typ(S) != t_SER) return gen_0;
  va = gvar(S); Z = pol_x(va);
  v = gvaluation(S, Z);
  VD = cgetg(1, t_VEC); VN = mkvec(gpowgs(Z, 1 - v));
  S = gdiv(gpowgs(Z, v), S);
  while (glength(S) >= 3)
  {
    GEN a0 = polcoef(S, 0, va), a1 = polcoef(S, 1, va), a2 = polcoef(S, 2, va);
    GEN C = gadd(a2, gmul(Z, gadd(a1, gmul(Z, a0))));
    GEN D = gadd(a0, gmul(Z, gadd(a1, gmul(Z, a2)))), b;
    VD = gconcat(VD, C); S = gsub(S, D);
    if (gequal0(S)) break;
    if (gvaluation(S, Z) != 4) { avma = ltop; return gen_0; }
    S = gdiv(S, gpowgs(Z, 4));
    b = polcoef(S, 0, va); VN = gconcat(VN, b);
    S = gdiv(b, S);
  }
  return gerepilecopy(ltop, mkvec2(VD, VN));
}
#endif

static GEN
cftwoandfourgen(GEN S, long m)
{
  pari_sp ltop = avma;
  GEN VD, VN, Z;
  long va, v;
  if (typ(S) != t_SER) return gen_0;
  va = gvar(S); Z = pol_x(va);
  v = gvaluation(S, Z);
  VD = cgetg(1, t_VEC); VN = mkvec(gpowgs(Z, v));
  S = gdiv(gpowgs(Z, v), S);
  while (glength(S) >= m + 1)
  {
    GEN a = gen_0, b, Zw;
    long j, w;
    for (j = 0; j <= m; j++)
      a = gadd(a, gmul(polcoef(S, j, va), gpowgs(Z, j)));
    VD = gconcat(VD, a); S = gsub(S, a);
    if (gequal0(S)) break;
    w = gvaluation(S, Z); Zw = gpowgs(Z, w); S = gdiv(S, Zw);
    b = polcoef(S, 0, va); VN = gconcat(VN, gmul(b, Zw));
    S = gdiv(b, S);
  }
  return gerepilecopy(ltop, mkvec2(VD, VN));
}

/* Series to continued fraction; implement the following possibilities:
(1) \sum_{j\ge1}g!(j-1)/f!(j) : f, g closures.
(2) \sum_{j\ge0}c(j)a^j : f closure, a constant
(3) \sum_{n\ge j\ge0}a(j)x^j + O(x^(n+1)) : power series */

/* For (2), use (1) with g(j)=a*c(j+1)*h(j), f(j)=c(j-1)*h(j-1)
   g!(j-1)=a^(j-1)c!(j)h!(j-1)
   f!(j)=c!(j-1)h!(j-1) so sum a^(j-1)c(j) */

static GEN
cffromser_clos(GEN f, GEN g, long precdl)
{
  if (!g) g = gen_0;
  if (typ(f) == t_CLOSURE)
  {
    pari_sp ltop = avma;
    if (typ(g) == t_CLOSURE) return cffromsernum(f, g);
    if (gequal0(g)) g = gen_1;
    return gerepilecopy(ltop, mkvec2(strtoclosure("_cfabn3", 3, f, g, gen_0), strtoclosure("_cfabn3", 3, f, g, gen_1)));
  }
  if (typ(g) == t_INT)
  {
    if (gequal0(g) || gequal1(g)) return cffromserformal(f, itos(g), precdl);
    if (signe(g) > 0) return cftwoandfourgen(f, itos(g) - 2);
  }
  /* Here f not closure, g not nonnegative integer */
  return cffromservisk(f, g, precdl);
}

GEN
cffromser(GEN f, GEN g, long precdl)
{
  pari_sp ltop = avma;
  GEN tmp = cffromser_clos(f, g, precdl);
  if (typ(tmp) == t_VEC && lg(tmp) == 3 && typ(gel(tmp, 1)) == t_CLOSURE && typ(gel(tmp, 2)) == t_CLOSURE) return gerepileupto(ltop, cfclostovec(tmp, 0));
  return tmp;
}

/* Given closures a and b, try to simplify them if they are polynomials for
   n > lim */

/* inverse function of cfvectoclos */

static GEN
cfclostovecone(GEN a, long lim, long fln)
{
  GEN A, DA, VA;
  long i, lim0;
  if (!lim) lim = 4;
  A = clostopol(a, lim, 0); DA = denom(A);
  if (gequal0(A)) return NULL;
  lim0 = lim + 1;
  for (i = lim + 1; i >= 1; i--)
  {
    GEN gi = stoi(i);
    if (gequal0(gsubst(DA, 0, gi))) break;
    if (gequal(gsubst(A, 0, gi), cc1(a, gi))) lim0--;
    else break;
  }
  lim0++; VA = cgetg(lim0 + 2, t_VEC);
  for (i = 1; i <= lim0; i++) gel(VA, i) = cc1(a, stoi(i - 1));
  gel(VA, lim0 + 1) = A;
  return fln ? gsubst(VA, 0, pol_x(fetch_user_var("n"))) : VA;
}

GEN
cfclostovec(GEN ab, long lim)
{
  pari_sp ltop = avma;
  GEN VA, VB;
  if (cfcheck(ab)) pari_err_TYPE("cfclostovec", ab);
  VA = cfclostovecone(gel(ab, 1), lim, 1);
  VB = cfclostovecone(gel(ab, 2), lim, 1);
  if (!VA || !VB) pari_err(e_MISC, "cannot restore");
  return gerepilecopy(ltop, mkvec2(VA, VB));
}

GEN
_cfclossimp(GEN gN, GEN VA)
{
  long lv = lg(VA) - 1;
  GEN A = gel(VA, lv);
  if (typ(gN) == t_INT)
  {
    long N = itos(gN);
    return N >= lv - 1 ? gsubst(A, 0, gN) : gel(VA, N + 1);
  }
  return gsubst(A, 0, gN);
}

GEN
cfclossimplify(GEN ab, long lim)
{
  pari_sp ltop = avma;
  GEN VA, VB, a, b;
  long ck = cfcheck(ab);
  if (ck >= 3) pari_err_TYPE("cfclossimplify", ab);
  if (ck) ab = cfvectoclos(ab);
  VA = cfclostovecone(gel(ab, 1), lim, 0);
  VB = cfclostovecone(gel(ab, 2), lim, 0);
  if (!VA || !VB) { avma = ltop; return ab; }
  a = strtoclosure("_cfclossimp", 1, VA);
  b = strtoclosure("_cfclossimp", 1, VB);
  ab = mkvec2(a, b);
  return ck ? gerepileupto(ltop, cfclostovec(ab, 0)) : gerepilecopy(ltop, ab);
}

GEN
_cfmycfs(GEN gN, GEN a, GEN gv, GEN z)
{
  return gsubst(cc1(a, gN), itos(gv), z);
}

GEN
cfsubst(GEN ab, long v, GEN z)
{
  pari_sp ltop = avma;
  GEN a, b, gv, a0, b0;
  long ck = cfcheck(ab);
  if (ck >= 3) pari_err_TYPE("cfsubst", ab);
  if (ck) return gsubst(ab, v, z);
  a = gel(ab, 1); b = gel(ab, 2); gv = stoi(v);
  a0 = strtoclosure("_cfmycfs", 3, a, gv, z);
  b0 = strtoclosure("_cfmycfs", 3, b, gv, z);
  return gerepilecopy(ltop, mkvec2(a0, b0));
}

static GEN
mygdiv(GEN a, GEN b, long e)
{ return e > 0 ? gfloor(gdiv(a, b)) : gceil(gdiv(a, b)); }

static GEN
cfgetABD(GEN z)
{
  GEN P, D, A, B;
  P = charpoly(z, 0); P = gdiv(P, content(P)); D = poldisc0(P, 0);
  if (poldegree(P, 0) != 2 || gsigne(D) <= 0 || issquare(D))
    pari_err(e_MISC, "not a real quadratic irrational in cffromquad");
  A = gmul2n(polcoef(P, 2, 0), 1); B = gneg(polcoef(P, 1, 0));
  return mkvec4(B, gen_1, A, D);
}

static GEN
cfcheckABCD(GEN ABCD)
{
  GEN A, B, C, D;
  if (typ(ABCD) != t_VEC) pari_err_TYPE("cffromquad", ABCD);
  if (lg(ABCD) == 2) ABCD = mkvec4(gen_0, gen_1, gen_1, gcopy(ABCD));
  if (lg(ABCD) != 5) pari_err_TYPE("cffromquad", ABCD);
  A = gel(ABCD, 1); B = gel(ABCD, 2); C = gel(ABCD, 3); D = gel(ABCD, 4);
  if (typ(A) != t_INT || typ(B) != t_INT || typ(C) != t_INT || typ(D) != t_INT || gequal0(B) || gequal0(C) || gsigne(D) <= 0 || issquare(D))
    pari_err_TYPE("cffromquad", ABCD);
  return ABCD;
}

/* e = 1 for ordinary CF, e = -1 for negative CF */
static GEN
cffromquad_i(GEN z, long e)
{
  GEN D, A, B, V, u, LD, V1, V2, sqD, ABD;
  long tz = typ(z), ct, i, j, period, preperiod, col, si;
  if (e != 1 && e != -1) pari_err_TYPE("cffromquad", stoi(e));
  if (tz != t_QUAD && tz != t_POLMOD)
  {
    z = cfcheckABCD(z); A = gel(z, 1); B = gel(z, 2); D = gel(z, 4);
    z = gdiv(gmodulo(gadd(A, gmul(B, pol_x(0))), gsub(gsqr(pol_x(0)), D)), gel(z, 3));
    tz = t_POLMOD;
  }
  si = gsigne(tz == t_QUAD ? compo(z, 3) : polcoef(compo(z, 2), 1, -1));
  if (!si) pari_err_TYPE("cffromquad", z);
  ABD = cfgetABD(z); A = gel(ABD, 3); B = gel(ABD, 1); D = gel(ABD, 4);
  sqD = sqrtint(D); if (e == -1) sqD = gaddgs(sqD, 1);
  if (si == -1) sqD = gneg(sqD);
  /* (B + sqrt(D)) / A */
  u = gdiv(A, ggcd(A, gsub(gsqr(B), D)));
  if (!gequal1(u))
  { A = gmul(u, A); B = gmul(u, B); D = gmul(gsqr(u), D); }
  /* A | B^2 - D */
  V = cgetg(1000000, t_VEC); ct = 0;
  while (ct <= 999997)
  {
    GEN Q = mygdiv(gadd(B, sqD), A, e); ct++;
    gel(V, ct) = mkvec3(A, B, Q);
    B = gsub(gmul(A, Q), B); A = gdiv(gsub(D, gsqr(B)), A);
    if (e == -1) A = gneg(A);
    Q = mygdiv(gadd(B, sqD), A, e); ct++;
    gel(V, ct) = mkvec3(A, B, Q);
    B = gsub(gmul(A, Q), B); A = gdiv(gsub(D, gsqr(B)), A);
    if (e == -1) A = gneg(A);
    if (gequal(gel(V, ct), gel(V, ct >> 1))) break;
  }
  if (ct > 999997) pari_err(e_MISC, "not enough storage in cffromquad");
  col = ct >> 1;
  LD = divisorsu(col); period = col;
  for (i = 1; i < lg(LD); i++)
    if (gequal(gel(V, col), gel(V, col + LD[i]))) { period = LD[i]; break; }
  for (j = col - 1; j >= 1; j--)
    if (!gequal(gel(V, j), gel(V, j + period))) break;
  preperiod = j;
  V1 = cgetg(preperiod + 1, t_VEC);
  for (j = 1; j <= preperiod; j++) gel(V1, j) = gmael(V, j, 3);
  if (e == -1) V1 = gconcat(mkvec(const_vec(1, gen_m1)), V1);
  V2 = cgetg(period + 1, t_VEC);
  for (j = 1; j <= period; j++) gel(V2, j) = gmael(V, j + preperiod, 3);
  return mkvec2(V1, V2);
}

static GEN
cfqcanon(GEN A, GEN B, GEN C)
{
  GEN g = ggcd(ggcd(A, B), C);
  if (!gequal1(g)) { A = gdiv(A, g); B = gdiv(B, g); C = gdiv(C, g); }
  if (gsigne(B) < 0) { A = gneg(A); B = gneg(B); C = gneg(C); }
  return mkvec3(A, B, C);
}

static GEN
cfqstep(GEN ABC, GEN D, long e)
{
  GEN A = gel(ABC, 1), B = gel(ABC, 2), C = gel(ABC, 3);
  GEN qa = gdiv(gadd(A, gmul(B, gsqrt(D, 6))), C), q = e > 0 ? gfloor(qa) : gceil(qa);
  GEN tmp = gsub(A, gmul(q, C));
  GEN Ap = gmulsg(e, gmul(C, tmp)), Bp = gmulsg(-e, gmul(B, C)), Cp = gsub(gsqr(tmp), gmul(gsqr(B), D));
  return mkvec2(q, cfqcanon(Ap, Bp, Cp));
}

/* CF with numerator e of (A+B*sqrt(D))/C */
static GEN
cfquadgen_i(GEN ABCD, long e)
{
  GEN A, B, C, D, ABC, V, V1, V2, LD;
  long ct, col, preperiod, period, i, j, tz = typ(ABCD);
  if (tz == t_QUAD || tz == t_POLMOD) ABCD = cfgetABD(ABCD);
  else ABCD = cfcheckABCD(ABCD);
  A = gel(ABCD, 1); B = gel(ABCD, 2); C = gel(ABCD, 3); D = gel(ABCD, 4);
  if (!e) pari_err_TYPE("cffromquad", stoi(e));
  V = cgetg(1000000, t_VEC); ct = 0;
  ABC = mkvec3(A, B, C);
  while (ct <= 999997)
  {
    GEN qABC = cfqstep(ABC, D, e); ct++;
    gel(V, ct) = mkvec2(ABC, gel(qABC, 1)); ABC = gel(qABC, 2);
    qABC = cfqstep(ABC, D, e); ct++;
    gel(V, ct) = mkvec2(ABC, gel(qABC, 1)); ABC = gel(qABC, 2);
    if (gequal(gel(V, ct), gel(V, ct >> 1))) break;
    if (gexpo(gel(ABC, 2)) > 10000) return gen_0;
  }
  if (ct > 999997) return gen_0;
  col = ct >> 1;
  LD = divisorsu(col); period = col;
  for (i = 1; i < lg(LD); i++)
    if (gequal(gel(V, col), gel(V, col + LD[i]))) { period = LD[i]; break; }
  for (j = col - 1; j >= 1; j--)
    if (!gequal(gel(V, j), gel(V, j + period))) break;
  preperiod = j;
  V1 = cgetg(preperiod + 1, t_VEC);
  for (j = 1; j <= preperiod; j++) gel(V1, j) = gmael(V, j, 2);
  if (e != 1) V1 = gconcat(mkvec(const_vec(1, stoi(e))), V1);
  V2 = cgetg(period + 1, t_VEC);
  for (j = 1; j <= period; j++) gel(V2, j) = gmael(V, j + preperiod, 2);
  return mkvec2(V1, V2);
}

GEN
_cftriv(GEN gN, GEN ge)
{ return ge; }

GEN
_cfquad(GEN gN, GEN V1, GEN V2)
{
  long N, lv1 = lg(V1) - 1, lv2 = lg(V2) - 1;
  if (typ(gN) != t_INT) return gen_1;
  if (gcmpgs(gaddgs(gN, 1), lv1) <= 0) return gel(V1, itos(gN) + 1);
  N = smodis(gsubgs(gN, lv1), lv2);
  return gel(V2, N + 1);
}

GEN
cffromquad(GEN z, long e, long clos)
{
  pari_sp ltop = avma;
  GEN V12 = labs(e) == 1 ? cffromquad_i(z, e) : cfquadgen_i(z, e);
  if (gequal0(V12)) { avma = ltop; return gen_0; }
  if (clos) V12 = cfquadtoclos(V12);
  else V12 = gconcat(V12, mkvec(pol_x(fetch_user_var("Q"))));
  return gerepilecopy(ltop, V12);
}

static GEN
treatm(GEN V, long e)
{
  GEN M = cgetg(3, t_MAT), C, gE;
  long lv = lg(V) - 1;
  if (lv <= 1)
  { M = pnqn(V); if (lv) gel(M, 2) = gmulsg(e, gel(M, 2)); return M; }
  gE = stoi(e); C = gconcat(gen_1, const_vec(lv - 1, gE)); settyp(C, t_COL);
  gel(M, 1) = C; gel(M, 2) = gtrans(V);
  M = pnqn(gtrans(M)); gel(M, 2) = gmulsg(e, gel(M, 2));
  return M;
}

/* Assume V12=[V1,V2]=[preperiod,period] */
static GEN
cflimitsquad_i(GEN V12, long e, long prec)
{
  GEN V1 = gel(V12, 1), V2 = gel(V12, 2);
  GEN M1, M2, a, b, c, al, num, den, L1, L2, rho;
  long k;
  if (e == 1) { M1 = pnqn(V1); M2 = pnqn(V2); }
  else
  { M1 = treatm(V1, e); M2 = treatm(V2, e); }
  a = gcoeff(M2, 2, 1); b = gsub(gcoeff(M2, 2, 2), gcoeff(M2, 1, 1));
  c = gneg(gcoeff(M2, 1, 2));
  al = gdiv(gsub(gsqrt(gsub(gsqr(b), gmul2n(gmul(a, c), 2)), prec), b), gmul2n(a, 1));
  num = gadd(gmul(al, gcoeff(M1, 1, 1)), gcoeff(M1, 1, 2));
  den = gadd(gmul(al, gcoeff(M1, 2, 1)), gcoeff(M1, 2, 2));
  L1 = gdiv(num, den);
  k = lg(V2) - 1;
  b = gneg(gadd(gcoeff(M2, 1, 1), gcoeff(M2, 2, 2)));
  c = k&1L ? gen_m1 : gen_1;
  rho = gmul2n(gsub(gsqrt(gsub(gsqr(b), gmul2n(c, 2)), prec), b), -1);
  L2 = gpow(rho, ginv(stoi(k)), prec);
  return mkvec2(L1, L2);
}

static void
checkcfquad(GEN V12)
{
  if (typ(V12) != t_VEC || lg(V12) != 3 || typ(gel(V12, 1)) != t_VEC || typ(gel(V12, 2)) != t_VEC)
    pari_err_TYPE("cfquad function", V12);
  return;
}

static GEN
cftypequad(GEN V12, long e, long prec)
{
  pari_sp ltop = avma;
  GEN L12, tmp;
  checkcfquad(V12);
  L12 = cflimitsquad_i(V12, e, prec);
  tmp = gsqr(gel(L12, 2)); if (e == 1) tmp = gneg(tmp);
  return gerepilecopy(ltop, mkvec3(mkvec4(gen_0, gel(L12, 2), gen_0, gen_0), mkvec4(gen_0, tmp, gen_0, gen_0), stoi(6)));
}

static GEN
cflimitquad(GEN V12, long e, long prec)
{
  pari_sp ltop = avma;
  checkcfquad(V12);
  return gerepilecopy(ltop, gel(cflimitsquad_i(V12, e, prec), 1));
}

static GEN
cfasympquad(GEN V12, long e, long prec)
{
  pari_sp ltop = avma;
  GEN L12, tmp;
  checkcfquad(V12);
  L12 = cflimitsquad_i(V12, e, prec);
  tmp = gsqr(gel(L12, 2)); if (e == 1) tmp = gneg(tmp);
  return gerepilecopy(ltop, mkvec4(gel(L12, 1), mkvec5(gen_0, gel(L12, 2), gen_0, gen_0, gen_0), mkvec5(gen_0, tmp, gen_0, gen_0, gen_0), stoi(6)));
}

/* V=cffromquad(z,,1);V[2]=(v1)->_cftriv(v1,1);
   W=V[1];component(V,5)="cfquad";component(V,6)=[V1,V2];
   cfpnqn(V,N)=[[p1,q1],...,[pN,qN]] */

GEN
cftogen(GEN V, long t)
{
  pari_sp ltop = avma;
  GEN X, V1, V2, R, a, b, c, D, al, num, den, M1, M2, df;
  long t1, t2, l1, l2, i, e = 1;
  if (typ(V) != t_VEC || lg(V) <= 2) pari_err_TYPE("cftogen", V);
  V1 = gel(V, 1); V2 = gel(V, 2);
  if (t < 0) t = 0; X = pol_x(t);
  t1 = typ(V1); t2 = typ(V2);
  if (t2 != t_VEC || (t1 != t_VEC && t1 != t_VECSMALL))
    pari_err_TYPE("cftogen", V);
  l1 = lg(V1); l2 = lg(V2);
  if (t1 == t_VECSMALL)
  {
    if (l1 != 3 && l1 != l2) pari_err_TYPE("cftogen", V);
    if (l1 < l2)
    {
      GEN tmp = cgetg(l2, t_VECSMALL);
      tmp[1] = V1[1]; for (i = 2; i < l2; i++) tmp[i] = V1[2];
      V1 = tmp;
    }
    R = gen_1;
    for (i = l2 - 1; i >= 2; i--)
      R = gaddsg(1, gdiv(gmul(gel(V2, i), gpowgs(X, V1[i])), R));
    R = gdiv(gmul(gel(V2, 1), gpowgs(X, V1[1])), R);
    return gerepileupto(ltop, R);
  }
  if (l1 > 1 && typ(gel(V1, 1)) == t_VEC)
  { e = itos(gmael(V1, 1, 1)); V1 = vecslice(V1, 2, l1 - 1); }
  if (e == 1) { M1 = pnqn(V1); M2 = pnqn(V2); }
  else { M1 = treatm(V1, e); M2 = treatm(V2, e); }
  a = gcoeff(M2, 2, 1); b = gsub(gcoeff(M2, 2, 2), gcoeff(M2, 1, 1));
  c = gneg(gcoeff(M2, 1, 2)); D = gsub(gsqr(b), gmul2n(gmul(a, c), 2));
  df = core2(D);
  al = gdiv(gmodulo(gsub(gmul(gel(df, 2), X), b), gsub(gsqr(X), gel(df, 1))), gmul2n(a, 1));
  num = gadd(gmul(al, gcoeff(M1, 1, 1)), gcoeff(M1, 1, 2));
  den = gadd(gmul(al, gcoeff(M1, 2, 1)), gcoeff(M1, 2, 2));
  return gerepileupto(ltop, gdiv(num, den));
}

long
cfisequiv(GEN ab, GEN cd, long N)
{
  GEN a, b, c, d, r;
  long m, ck = cfcheck(ab), ck2 = cfcheck(cd);
  if (ck >= 5 || ck2 >= 5) pari_err_TYPE("cfisequiv", mkvec2(ab, cd));
  if (ck == 3) ab = cfquadtoclos(ab);
  if (ck == 1 || ck == 2) ab = cfvectoclos(ab);
  if (ck2 == 3) cd = cfquadtoclos(cd);
  if (ck2 == 1 || ck2 == 2) cd = cfvectoclos(cd);
  a = gel(ab, 1); b = gel(ab, 2); c = gel(cd, 1); d = gel(cd, 2);
  if (!gequal(myeval(a, 0), myeval(c, 0))) return 0;
  if (!N) N = 10;
  r = gen_1;
  for (m = 1; m <= N; m++)
  {
    GEN rn = gdiv(myeval(c, m), myeval(a, m));
    if (!gequal(gmul(gmul(r, rn), myeval(b, m - 1)), myeval(d, m - 1)))
      return 0;
    r = rn;
  }
  return 1;
}

GEN
_cfmula(GEN gN, GEN a, GEN r)
{
  GEN an, rn;
  if (!closisdouble(a) && !closisdouble(r))
  {
    if (gequal0(gN)) return myeval(a, 0);
    rn = myevalgen(r, gN);
    return gmul(myevalgen(a, gN), rn);
  }
  a = clostodouble(a); r = clostodouble(r);
  an = myevalgen(a, gN); rn = myevalgen(r, gN);
  if (gequal0(gN)) return gcopy(mkvec2(gel(an, 1), gmul(gel(an, 2), gel(rn, 2))));
  return gcopy(mkvec2(gmul(gel(an, 1), gel(rn, 1)), gmul(gel(an, 2), gel(rn, 2))));
}

GEN
_cfmulb(GEN gN, GEN b, GEN r)
{
  GEN bn, rn, rn2;
  if (!closisdouble(b) && !closisdouble(r))
  {
    if (gequal0(gN)) return gmul(myevalgen(b, gen_0), myevalgen(r, gen_1));
    return gmul(myevalgen(b, gN), gmul(myevalgen(r, gN), myevalgen(r, gaddgs(gN, 1))));
  }
  b = clostodouble(b); r = clostodouble(r);
  bn = myevalgen(b, gN); rn = myevalgen(r, gN);
  rn2 = myevalgen(r, gaddgs(gN, 1));
  if (gequal0(gN)) return gcopy(mkvec2(gmul(gel(bn, 1), gel(rn, 2)), gmul(gmul(gel(bn, 2), gel(rn, 2)), gel(rn2, 1))));
  return gcopy(mkvec2(gmul(gmul(gel(bn, 1), gel(rn, 1)), gel(rn, 2)), gmul(gmul(gel(bn, 2), gel(rn, 2)), gel(rn2, 1))));
}

GEN
_cfscaltoclos(GEN gN, GEN r)
{
  long tr = typ(r), tn = fetch_user_var("n");
  if ((tr == t_POL || tr == t_RFRAC) && gvar(r) == tn)
    return gsubst(r, tn, gN);
  return r;
}

GEN
cfmul(GEN ab, GEN r)
{
  pari_sp ltop = avma;
  GEN c, d, cd;
  long ck = cfcheck(ab);
  if (ck == 3 || ck >= 5) pari_err_TYPE("cfmul", ab);
  if (ck == 1 || ck == 2) ab = cfvectoclos(ab);
  if (typ(r) != t_CLOSURE) r = strtoclosure("_cfscaltoclos", 1, r);
  c = strtoclosure("_cfmula", 2, gel(ab, 1), r);
  d = strtoclosure("_cfmulb", 2, gel(ab, 2), r);
  cd = mkvec2(c, d);
  return (ck == 1 || ck == 2) ? gerepileupto(ltop, cfclostovec(cd, 0)) : gerepilecopy(ltop, cd);
}

GEN
_cftoclos(GEN m, GEN la, GEN A, GEN funs)
{
  if ((typ(m) == t_INT) && (gcmp(m, gsubgs(la, 1)) < 0))
    return gel(A, itos(gaddgs(m, 1)));
  else return gsubst(funs, fetch_user_var("n"), m);
}

/* Convert Dico to Closure */

static GEN
vectoclos(GEN A)
{
  long la = lg(A) - 1, i, ta = typ(A);
  GEN funs = gel(A, la);
  if (ta == t_CLOSURE) return A;
  if (ta != t_VEC) pari_err_TYPE("vectoclos", A);
  funs = gel(A, la);
  if (typ(funs) != t_VEC)
    return strtoclosure("_cftoclos", 3, stoi(la), A, funs);
  if (lg(funs) != 3)
    /* pari_err(e_MISC, "period > 2 not yet implemented"); */
    return gen_0;
  for (i = 1; i <= la - 1; i++)
  {
    GEN guns = gel(A, i);
    if ((typ(guns) != t_VEC) || lg(guns) != 3)
        pari_err(e_MISC, "incorrect guns");
  }
  return strtoclosure("_cftoclos", 3, stoi(la), A, funs);
}

GEN
cfvectoclos(GEN V)
{
  pari_sp ltop = avma;
  GEN A, B, a, b;
  long lv = lg(V);
  if ((typ(V) != t_VEC) || (lv != 3 && lv != 4))
    pari_err_TYPE("cfvectoclos", V);
  A = gel(V, lv - 2); B = gel(V, lv - 1);
  a = vectoclos(A); b = vectoclos(B);
  return gerepilecopy(ltop, mkvec2(a, b));
}

static GEN
fracdep_i(GEN C, GEN r, long prec)
{
  GEN V = lindep0(mkvec5(mpeuler(prec), gmul(C, r), r, C, gen_1), 0);
  GEN a, b, c, d, X, N, D;
  if (!gequal0(gel(V, 1))) return gen_0;
  a = gel(V, 2); b = gel(V, 3); c = gel(V, 4); d = gel(V, 5);
  if ((gequal0(a) && gequal0(c)) || gequal(gmul(a, d), gmul(b, c)))
  return gen_0;
  X = pol_x(0); N = gadd(gmul(c, X), d); D = gadd(gmul(a, X), b);
  if (gsigne(a) < 0) D = gneg(D); else N = gneg(N);
  return gdiv(N, D);
}

static GEN
fracdep_scal(GEN C, GEN r, long prec)
{
  GEN R, F;
  if (iscmpx(r)) return fracdep_i(C, r, prec);
  cfcheck(r);
  R = cflimit(r, 0, 10, prec);
  if (gequal0(R)) return gen_0;
  F = fracdep_i(C, R, prec);
  if (gequal0(F)) return gen_0;
  return fracdep_i(C, R, 2*prec - 2);
}

GEN
fracdep(GEN VC, GEN Vr, long prec)
{
  pari_sp ltop = avma;
  GEN vres;
  long lv, i;
  if (typ(VC) == t_VEC)
  {
    lv = lg(VC); vres = cgetg(lv, t_VEC);
    for (i = 1; i < lv; i++) gel(vres, i) = fracdep(gel(VC, i), Vr, prec);
  }
  else
  {
    if (typ(Vr) == t_VEC)
    {
      lv = lg(Vr); vres = cgetg(lv, t_VEC);
      for (i = 1; i < lv; i++) gel(vres, i) = fracdep(VC, gel(Vr, i), prec);
    }
    else vres = fracdep_scal(VC, Vr, prec);
  }
  return gerepilecopy(ltop, vres);
}

#if 0
GEN
cfmobius(GEN ab, GEN P)
{
  GEN N, D;
  GEN A, B;
  long dn, dd, fla, flb;
  long ck = cfcheck(ab);
  if (ck >= 3) pari_err_TYPE("cfmobius", ab);
  if (ck == 0) ab = cfclostovec(ab);
  if (typ(P) == t_POL) { N = P; dd = 0; }
  if (typ(P) == t_RFRAC)
  {
    N = gel(P, 1), D = gel(P, 2);
    dd = poldegree(D, -1);
    if (dd == 0) N = gdiv(N, polcoef(D, 0, -1));
  }
  dn = poldegree(N, -1);
  if (gequal0(P) || dn > 1 || dd > 1 || dd + dn == 0)
    pari_err_TYPE("cfmobius", P);
  A = gel(ab, 1); B = gel(ab, 2);
  fla = typ(A) == t_VEC ? 1 : 0;
  flb = typ(B) == t_VEC ? 1 : 0;
  if (dd == 0)
  {
    GEN a = polcoef(N, 1, -1), b = polcoef(N, 1, 0);
    if (fla)
    {
      GEN a0a1 = gel(A, 1), a0 = gel(a0a1, 1), a1 = gel(a0a1, 2);
      gel(A, 1) = mkvec2(gadd(gmul(a, a0), b), a1);
    }
    else gel(A, 1) = gadd(gmul(a, gel(A, 1)), b);
    if (flb)
    {
      GEN b0b1 = gel(B, 1), b0 = gel(b0b1, 1), b1 = gel(b0b1, 2);
      gel(B, 1) = mkvec2(gmul(a, b0), b1);
    }
    else gel(B, 1) = gmul(a, gel(B, 1));
  }
  else
  {
  }
}

#endif

/* Warning: V[3] contains r(n,l-1), V[4] contains d(n,l-1) */
GEN
_cfaperyA(GEN gN, GEN V, GEN v0, GEN tntl)
{
  GEN a = gel(V, 1), r = gel(V, 3), np1 = gaddsg(1, gN);
  long tn = tntl[1], tl = tntl[2];
  GEN R = gadd(a, gsubst(r, tl, gaddsg(1, pol_x(tl))));
  GEN R0 = gsubst(gsubst(R, tn, np1), tl, gN), R1;
  if (gequal0(gN))
  {
    GEN a0 = cc1(gel(v0, 1), gN);
    GEN r0 = gsubst(gsubst(r, tn, gen_0), tl, gen_0);
    return gcopy(mkvec2(a0, gadd(r0, R0)));
  }
  R1 = gsubst(gsubst(R, tn, np1), tl, gsubgs(gN, 1));
  return gcopy(mkvec2(R1, R0));
}

GEN
_cfaperyB(GEN gN, GEN V, GEN v0, GEN tntl)
{
  GEN b = gel(V, 2), d = gel(V, 4), np1 = gaddsg(1, gN);
  long tn = tntl[1], tl = tntl[2];
  GEN dn = gsubst(gsubst(d, tn, np1), tl, np1), bn;
  if (gequal0(gN)) bn = cc1(gel(v0, 2), gN);
  else bn = gsubst(gsubst(b, tn, gN), tl, gN);
  return gcopy(mkvec2(bn, gneg(dn)));
}

static int
isnotfrac(GEN V)
{
  if (typ(gel(V, 1)) == t_RFRAC || typ(gel(V, 2)) == t_RFRAC) return 0;
  return 1;
}

/* Given suitable ab apery accelerated to AB, simplify AB as much
   as possible. Several things to be done:
   1) If some A(n)=0, compress.
   2) If some B(n)=0, change to 1.
   3) Test if changing A(1) gives correct limit.
   4) If A=[Ae,Ao] and Ao=Ae(n+1/2), simplify to single. Same for B.
 */
/* A single vector of 2-component vectors */
static GEN
cfsimpeval(GEN A, long m)
{
  long la = lg(A) - 1;
  if (m <= 2 * la - 3) return gmael(A, 1 + (m >> 1), 1 + (m & 1L));
  return gsubst(gmael(A, la, 1 + (m & 1L)), fetch_user_var("n"), stoi(m >> 1));
}

#if 0
static GEN
cfapsimplify(GEN ab, GEN AB, long prec)
{
  GEN A, B, L, tmp;
  long m, i;
  AB = cfclostovec(AB); A = gel(AB, 1); B = gel(AB, 2);
  la = lg(A) - 1; lb = lg(B) - 1;
  for (m = 0; m <= 2 * lb - 3; m++)
  {
    if (gequal0(cfsimpeval(B, m)))
    {
      C = gcopy(B);
      gmael(C, 1 + (m >> 1), 1 + (m & 1L)) = gen_1;
      return cfapsimplify(cfvectoclos(mkvec2(A, C)));
    }
  }
  tmp = gel(B, lb); V = myposintroots(gel(tmp, 1));
  Vpre = vecslice(B, 1, lb - 1);
  for (i = 1; i < lg(V); i++)
  {
    GEN r = gel(V, i);
    if (r <= 2 * lb - 3) continue;
  }
}

#endif

    /* export ? */
GEN
mycore(GEN n, long fl)
{
  pari_sp ltop = avma;
  GEN D, N, N1fn, D1fd, D1;
  long tn = typ(n);
  if (tn == t_INT) return core0(n, fl);
  if (tn != t_FRAC) pari_err_TYPE("mycore", n);
  D = Q_denom(n); N = gmul(D, n);
  if (!fl) return gerepileupto(ltop, mulii(core(N), core(D)));
  N1fn = core2(N); D1fd = core2(D); D1 = gel(D1fd, 1);
  return gerepilecopy(ltop, mkvec2(mulii(gel(N1fn, 1), D1), gdiv(gel(N1fn, 2), mulii(D1, gel(D1fd, 2)))));
}

GEN
mycoredisc(GEN n, long fl)
{
  pari_sp ltop = avma;
  GEN tmp = mycore(n, fl), f = gen_0;
  GEN D = fl ? gel(tmp, 1) : tmp;
  if (smodis(D, 4) != 1)
  {
    D = gmul2n(D, 2);
    if (fl) f = gmul2n(gel(tmp, 2), -1);
    tmp = fl ? mkvec2(D, f) : D;
  }
  return gerepilecopy(ltop, tmp);
}

static GEN
cfcontent(GEN ab)
{
  cfcheck(ab);
  GEN PQ = cftopol(ab, 0, 0, 0);
  return ggcd(content0(gel(PQ, 1), gen_1), gel(mycore(content0(gel(PQ, 2), gen_1), 1), 2));
}

static GEN
cftoprimitive(GEN ab)
{
  GEN C = cfcontent(ab);
  return gequal1(C) ? ab : cfmul(ab, ginv(C));
}

GEN
cfapery(GEN ab, long fl, long prec)
{
  pari_sp ltop = avma;
  GEN P, V, v0, A, B, AB, tntl, tmp;
  long i, tn, tl, ck = cfcheck(ab), maxdeg;
  if (ck >= 3) pari_err_TYPE("cfapery", ab);
  if (ck) ab = cfvectoclos(ab);
  if (cfisdouble(ab))
    pari_err(e_MISC, "cfapery for double not yet implemented");
  P = cftopol(ab, 0, 0, 0);
  if (!isnotfrac(P)) pari_err(e_MISC, "cfapery only for polynomials");
  tmp = cfbauer(ab, 1, prec);
  if (gequal0(tmp) || gequal0(gel(tmp, 3)))
  { avma = ltop; return gen_0; } /* Apery not applicable */
  P = cftopol(tmp, 0, 0, 0);
  if (!isnotfrac(P)) { avma = ltop; return gen_0; } /* Apery not applicable */
  tn = fetch_user_var("n"); tl = fetch_user_var("l");
  maxdeg = 6;
  for (i = 1; i <= 4; i++)
    maxdeg = maxss(maxdeg, poldegree(gel(P, i), 0));
  v0 = ab; V = cgetg(maxdeg + 3, t_VEC);
  for (i = 1; i <= maxdeg + 2; i++)
  {
    GEN R = cfbauer(ab, 1, prec);
    P = cftopol(R, tn, 0, 0);
    if (!isnotfrac(P)) { avma = ltop; return gen_0; } /* Apery not applicable */
    gel(V, i) = P;
    ab = mkvec2(gel(R, 1), gel(R, 2));
  }
  /*  V = gsubst(polint(V, NULL, NULL, NULL), 0, pol_x(tl)); */
  V = gsubst(polratint(V), 0, pol_x(tl));
  if (gequal0(gel(V, 4)))
  {
    GEN lm1 = gsubgs(pol_x(tl), 1);
    GEN am1 = gsubst(gel(V, 1), tl, lm1), bm1 = gsubst(gel(V, 2), tl, lm1);
    gel(V, 4) = gsub(gmul(gel(V, 3), gsubst(gadd(am1, gel(V, 3)), tn, gaddsg(1, pol_x(tn)))), bm1);
  }
  tntl = mkvecsmall2(tn, tl);
  A = strtoclosure("_cfaperyA", 3, V, v0, tntl);
  B = strtoclosure("_cfaperyB", 3, V, v0, tntl);
  AB = mkvec2(A, B); if (ck) AB = cfclostovec(AB, 0);
  AB = cftoprimitive(cftoone(AB));
  if (fl)
  {
    GEN W = cgetg(5, t_VEC), L1 = gaddsg(1, pol_x(tl));
    gel(W, 1) = gel(V, 1); gel(W, 2) = gel(V, 2);
    gel(W, 3) = gsubst(gel(V, 3), tl, L1);
    gel(W, 4) = gsubst(gel(V, 4), tl, L1);
    AB = concat(AB, mkvec(W));
  }
  return gerepilecopy(ltop, AB);
}

GEN
cfaperydual(GEN ab, long m, long prec)
{
  pari_sp ltop = avma;
  GEN APE = cfapery(ab, 1, prec), A, R, D, XNm1, XNm2, av, bv;
  long tn, tl;
  if (gequal0(APE)) { avma = ltop; return gen_0; }
  tn = fetch_user_var("n"); tl = fetch_user_var("l");
  XNm1 = gsubgs(pol_x(tn), 1); XNm2 = gsubgs(XNm1, 1);
  APE = gel(APE, 3); A = gel(APE, 1); R = gel(APE, 3); D = gel(APE, 4);
  av = gadd(gsubst(gsubst(gadd(A, R), tn, stoi(m + 2)), tl, XNm2), gsubst(gsubst(R, tn, stoi(m + 1)), tl, XNm1));
  bv = gneg(gsubst(gsubst(D, tn, stoi(m + 1)), tl, XNm1));
  return gerepilecopy(ltop, mkvec2(mkvec2(gen_0, av), mkvec2(gen_1, bv)));
}

static int
isrfrac(GEN P) { return poldegree(denom(P), 0) > 0; }

GEN
_cfsimp(GEN gN, GEN D)
{
  GEN t = gsubst(D, 0, gN);
  return gequal0(t) ? gen_1 : t;
}

GEN
_cfsimpinv(GEN gN, GEN D)
{
  GEN t = gsubst(D, 0, gN);
  return gequal0(t) ? gen_1 : ginv(t);
}

static GEN
mydenom(GEN P)
{
  GEN D = denom(P);
  if (typ(D) == t_POL && mygsigne2(D) < 0) D = gneg(D);
  return D;
}

static GEN
cfonevectoone(GEN A)
{
  GEN V, V1, V2, W;
  long la = lg(A) - 1, tn, i;
  if (typ(A) != t_VEC) pari_err_TYPE("cfvectoone", A);
  if (!la || lg(gel(A, la)) != 3) return A;
  V = gel(A, la); V1 = gel(V, 1); V2 = gel(V, 2);
  tn = fetch_user_var("n");
  if (!gequal(gsubst(V1, tn, gadd(ghalf, pol_x(tn))), V2)) return A;
  W = cgetg(2*la, t_VEC);
  for (i = 1; i < la; i++)
  {
    GEN tmp = gel(A, i);
    gel(W, 2*i - 1) = gel(tmp, 1); gel(W, 2*i) = gel(tmp, 2);
  }
  gel(W, 2*la - 1) = gsubst(V1, tn, gmul2n(pol_x(tn), -1));
  return W;
}

GEN
cftoone(GEN AB)
{
  pari_sp ltop = avma;
  GEN AB1;
  long ck = cfcheck(AB);
  if (ck >= 2) pari_err_TYPE("cftoone", AB);
  AB1 = ck ? AB : cfclostovec(AB, 0);
  AB1 = mkvec2(cfonevectoone(gel(AB1, 1)), cfonevectoone(gel(AB1, 2)));
  AB1 = cftoprimitive(AB1);
  if (!ck) return gerepileupto(ltop, cfvectoclos(AB1));
  else return gerepilecopy(ltop, AB1);
}

GEN
cfsimplify(GEN ab)
{
  pari_sp ltop = avma;
  GEN PQ, P, Q, D, fa, lipr, liex;
  long i, ck = cfcheck(ab);
  if (ck >= 3) pari_err_TYPE("cfsimplify", ab);
  if (ck) ab = cfvectoclos(ab);
  if (cfisdouble(ab)) ab = cfdoubletosingle(ab);
  PQ = cftopol(ab, 0, 0, 0); P = gel(PQ, 1); Q = gel(PQ, 2);
  if (isrfrac(P))
  {
    D = mydenom(P);
    ab = cfclossimplify(cfmul(ab, strtoclosure("_cfsimp", 1, D)), 0);
    PQ = cftopol(ab, 0, 0, 0); P = gel(PQ, 1); Q = gel(PQ, 2);
  }
  while(isrfrac(Q))
  {
    D = gcoeff(factor(mydenom(Q)), 1, 1);
    ab = cfclossimplify(cfmul(ab, strtoclosure("_cfsimp", 1, D)), 0);
    PQ = cftopol(ab, 0, 0, 0); P = gel(PQ, 1); Q = gel(PQ, 2);
  }
  fa = factor(P); lipr = gel(fa, 1); liex = gel(fa, 2);
  for (i = 1; i < lg(lipr); i++)
  {
    GEN PS = gel(lipr, i);
    long ex = itos(gel(liex, i)), j;
    for (j = 1; j <= ex; j++)
    {
      if (!gequal0(gmod(Q, gmul(PS, gsubst(PS, 0, gaddgs(pol_x(0), 1))))))
        break;
      else
      {
        ab = cfclossimplify(cfmul(ab, strtoclosure("_cfsimpinv", 1, PS)), 0);
        PQ = cftopol(ab, 0, 0, 0); P = gel(PQ, 1); Q = gel(PQ, 2);
      }
    }
  }
  ab = cftoprimitive(ab);
  return ck ? gerepileupto(ltop, cfclostovec(ab, 0)) : gerepilecopy(ltop, ab);
}

/************************************************************************/
/*                 Asymptotic expansions in 1/n                         */
/************************************************************************/

static GEN
cfto1(GEN V)
{
  long vx = gvar(V);
  GEN X = pol_x(vx);
  V = gdiv(V, gpowgs(X, gvaluation(V, X)));
  return gdiv(V, polcoef(V, 0, vx));
}

static GEN
mkv(long lim)
{
  GEN V = cgetg(lim + 2, t_VEC);
  long i;
  for (i = 1; i <= lim + 1; i++)
    gel(V, i) = geval(Str(mkvec2(strtoGENstr("v"), stoi(i - 1))));
  return V;
}

static GEN
mke(long lim)
{
  GEN V = cgetg(lim + 2, t_VEC);
  long i;
  for (i = 1; i <= lim + 1; i++)
    gel(V, i) = geval(Str(mkvec2(strtoGENstr("e"), stoi(i - 1))));
  return V;
}

static GEN
clean(GEN v)
{
  GEN U = gtovec(v), V, E;
  long va = gvar(v), lu = lg(U) - 1, j = lu, i;
  V = mkv(lu - 1); E = mke(lu - 1);
  for (i = lu; i >= 4; i--)
  {
    GEN u = gel(U, i);
    if (gequal(u, gel(V, i)) || gequal(u, gel(E, i))) j = i - 1;
    else break;
  }
  return gtoser(vecslice(U, 1, j), va, 0);
}

static GEN
doloop_i(GEN R, GEN v, long ind)
{
  long lR = lg(R) - 1, i;
  for (i = ind; i <= lR; i++)
  {
    GEN c = simplify(gel(R, i));
    if (!gequal0(c) && gexpo(c) > -50)
    {
      GEN wa;
      long va = gvar(c);
      if (poldegree(c, va) != 1)
      { output(R); pari_err(e_MISC, "bug 1 in doloop_i"); }
      wa = gneg(gdiv(polcoef(c,0,va),polcoef(c,1,va)));
      R = gsubst(R, va, wa); v = gsubst(v, va, wa);
    }
  }
  if (gexpo(gnorml2(R)) > -60)
  { output(R); pari_err(e_MISC, "bug R in doloop_i"); }
  return clean(v);
}

static GEN
doloop(GEN R, GEN v, GEN v0, GEN w0)
{
  long nv0 = gvar(v0);
  R = gsubst(R, nv0, w0); v = gsubst(v, nv0, w0);
  if (gexpo(gnorml2(gtovec(gel(R, 1)))) > -60)
    pari_err(e_MISC, "R[1] nonzero in doloop");
  return doloop_i(R, v, 2);
}

static GEN
doloop2(GEN R, GEN v, GEN v0, GEN w0, GEN v1, GEN w1)
{
  long nv0 = gvar(v0), nv1 = gvar(v1);
  R = gsubst(R, nv0, w0); v = gsubst(v, nv0, w0);
  if (gexpo(gnorml2(gtovec(gel(R, 1)))) > -60)
    pari_err(e_MISC, "R[1] nonzero in doloop2");
  if (gexpo(gnorml2(gtovec(gel(R, 2)))) > -60)
    pari_err(e_MISC, "R[2] nonzero in doloop2");
  R = gsubst(R, nv1, w1); v = gsubst(v, nv1, w1);
  if (gexpo(gnorml2(gtovec(gel(R, 3)))) > -60)
    pari_err(e_MISC, "R[3] nonzero in doloop2");
  return doloop_i(R, v, 4);
}

static GEN
mysqrt2(GEN z, long prec)
{
  GEN sqz;
  if (!issquareall(z, &sqz)) return gsqrt(z, prec);
  else return sqz;
}

static GEN
getpa(GEN V)
{
  return typ(V) == t_VEC ? gel(V, lg(V) - 1) : V;
}

static GEN
getb(GEN AB, long lim)
{
  GEN PA, PB, a1, QA, QB, QAS, X = pol_x(0), XI = ginv(X), tmp;
  long lab = lg(AB), tn = fetch_user_var("n"), al;
  if (typ(AB) != t_VEC || (lab != 3 && lab != 4)) pari_err_TYPE("getb", AB);
  if (lab == 4) AB = mkvec2(gel(AB, 2), gel(AB, 3));
  PA = getpa(gel(AB, 1)); PB = getpa(gel(AB, 2));
  if (typ(PA) == t_VEC || typ(PB) == t_VEC)
    pari_err_IMPL("getb for period 2");
  al = poldegree(PA, tn);
  a1 = simplify(gdiv(polcoef(PA, al - 1, tn), polcoef(PA, al, tn)));
  QA = gsubst(PA, tn, XI); QB = gsubst(PB, tn, XI);
  tmp = gdiv(QB, gmul(QA, gsubst(QA, 0, gdiv(X, gaddsg(1, X)))));
  tmp = gadd(tmp, zeroser(0, lim + 1));
  QAS = cfto1(gadd(QA, zeroser(0, lim + 1)));
  return mkvec3(tmp, gaddsg(al, a1), QAS);
}

static GEN
cfAF2(GEN b, long be, long lim, long prec)
{
  GEN Y = pol_x(1), Y2 = gsqr(Y), V, b0, R, v, tmp;
  long i;
  if (be >= 3) pari_err_IMPL("case P^nc");
  if (be != 1) pari_err(e_MISC, "bug, should not be in cfAF2");
  b0 = simplify(polcoef(b, -be, 0));
  if (gsigne(b0) <= 0) pari_err(e_MISC, "divergent case in cfAF2");
  V = mkv(lim); v = zeroser(1, lim + 1);
  for (i = 0; i <= lim; i++) v = gadd(v, gmul(gel(V, i + 1), gpowgs(Y, i)));
  b = gmul(Y2, gsubst(b, 0, Y2));
  tmp = gsqrt(gaddsg(1, Y2), prec);
  R = gtovec(gsub(gmul(v, gsub(gmul(tmp, gsubst(v, 1, gdiv(Y, tmp))), Y)), b));
  return doloop(R, v, gel(V, 1), mysqrt2(b0, prec));
}

static GEN
cfAF3(GEN b, long lim, long prec)
{
  GEN Y = pol_x(1), Y2 = gsqr(Y), tmp, V, b1, R, v;
  long i;
  b = gdivgs(gsubst(b, 0, Y2), -4);
  b1 = simplify(polcoef(b, 2, 1));
  if (gsigne(b1) <= 0) pari_err(e_MISC, "bug, should not be in cfAF3");
  V = mkv(lim); v = zeroser(1, lim + 1);
  for (i = 0; i <= lim; i++) v = gadd(v, gmul(gel(V, i + 1), gpowgs(Y, i)));
  tmp = gsqrt(gaddsg(1, Y2), prec);
  R = gtovec(gsub(gmul(v, gsubgs(gsubst(v, 1, gdiv(Y, tmp)), 1)), b));
  return doloop2(R, v, gel(V, 1), ghalf, gel(V, 2), mysqrt2(b1, prec));
}

static GEN
cfAF_i(GEN AB, long lim, long prec)
{
  GEN b = gel(getb(AB, lim), 1), V, v, R, b0, b1, b2, X = pol_x(0);
  long be = -valser(b), ga, i;
  if (be < 0) ga = 0;
  else
  { if (be & 1) return(cfAF2(b, be, 2*lim, prec)); else ga = be / 2; }
  V = mkv(lim); v = zeroser(0, lim + 1);
  for (i = 0; i <= lim; i++) v = gadd(v, gmul(gel(V, i + 1), gpowgs(X, i)));
  v = gmul(v, gpowgs(X, -ga));
  R = gtovec(gsub(gmul(v, gsubgs(gsubst(v, 0, gdiv(X, gaddsg(1, X))), 1)), b));
  if (be < 0) return doloop(R, v, gel(V, 1), gen_1); /* Case F */
  b0 = simplify(polcoef(b, -be, 0));
  if (be == 2) return doloop(R, v, gel(V, 1), mysqrt2(b0, prec)); /* Case P^- */
  /* Now be = 0 */
  if (gcmpgs(gmul2n(b0, 2), -1) > 0) return doloop(R, v, gel(V, 1), gmul2n(gaddsg(1, mysqrt2(gaddsg(1, gmul2n(b0, 2)), prec)), -1)); /* Case E */
  if (gcmpgs(gmul2n(b0, 2), -1) < 0) pari_err(e_MISC, "b0 < -1/4, diverges");
  /* Now be = 0 and b0 = -1/4 */
  b = gdiv(b, b0); /* Old convention, b0 as a factor */
  b1 = simplify(polcoef(b, 1, 0));
  if (gsigne(b1) < 0) return(cfAF3(b, 2*lim, prec));
  if (gsigne(b1) > 0) pari_err(e_MISC, "b1 > 0, diverges");
  /* Now be = 0, b0 = -1/4, and b1 = 0 */
  b2 = simplify(polcoef(b, 2, 0));
  if (gcmpgs(gmul2n(b2, 2), 1) < 0)
    return doloop2(R, v, gel(V, 1), ghalf, gel(V, 2), gmul2n(gaddsg(1, mysqrt2(gsubsg(1, gmul2n(b2, 2)), prec)), -2)); /* Case P^+ */
  if (gcmpgs(gmul2n(b2, 2), 1) > 0)
    pari_err(e_MISC, "b2 > 1/4, diverges");
  pari_err_IMPL("logarithmic convergence/divergence");
  return NULL; /* LCOV_EXCL_LIME */
}

GEN
cfAF(GEN AB, long lim, long prec)
{
  pari_sp ltop = avma;
  return gerepilecopy(ltop, cfAF_i(AB, lim, prec));
}

static long
serl(GEN V)
{ return lg(gtovec(V)) - 1; }

static GEN
prodq2(GEN V)
{
  GEN E, Y = pol_x(1);
  long lim, m, va = gvar(V);
  if (va != 1) pari_err(e_MISC, "incorrect variable in prodq2");
  V = glog(cfto1(V), 3);
  if (gequal0(V)) return gaddsg(1, V);
  lim = serl(V) - 2; E = zeroser(1, lim + 1);
  for (m = 1; m <= lim; m++)
  {
    GEN S = gen_0;
    long i;
    for (i = 1; i <= m + 2; i++)
      if (!odd(m - i))
      {
        long j = 1 + ((m - i) >> 1);
        S = gadd(S, gmul(polcoef(V, i, 1), gmul(bernfrac(j), binomial0(sstoQ(m, 2), stoi(j)))));
      }
    E = gadd(E, gmul(S, gdivgs(gpowgs(Y, m), -m)));
  }
  return gexp(gmul2n(E, 1), 3);
}

static GEN
prodq(GEN V)
{
  GEN E, X = pol_x(0);
  long lim, m, va = gvar(V);
  if (va) return prodq2(V);
  V = glog(cfto1(V), 3);
  if (gequal0(V)) return gaddsg(1, V);
  lim = serl(V) - 1; E = zeroser(0, lim + 1);
  for (m = 1; m <= lim; m++)
  {
    GEN S = gen_0;
    long i;
    for (i = 1; i <= m + 1; i++)
      S = gadd(S, gmul(polcoef(V, i, 0), gmul(bernfrac(m - i + 1), binomialuu(m, i - 1))));
    E = gadd(E, gmul(S, gdivgs(gpowgs(X, m), -m)));
  }
  return gexp(E, 3);
}

static GEN
prodb(GEN AB, long lim)
{
  GEN bc = getb(AB, lim);
  return mkvec2(prodq(gel(bc, 1)), gel(bc, 2));
}

static GEN
proda(GEN AB, long lim)
{ return prodq(gel(getb(AB, lim), 3)); }

/* f = 1 + u1*x + ... */

static GEN
sqrttoquad(GEN D)
{
  GEN d, Delf, Del, w, tmp;
  if (gsigne(D) < 0) pari_err(e_MISC, "D < 0 in sqrttoquad");
  if (issquareall(D, &d)) return d;
  Delf = coredisc2(D); Del = gel(Delf, 1); w = quadgen(Del);
  tmp = mpodd(Del) ? gsubgs(gmul2n(w, 1), 1) : gmul2n(w, 1);
  return gmul(gel(Delf, 2), tmp);
}

static GEN
sums2(GEN f, GEN FEDP)
{
  GEN E = gel(FEDP, 2), D = gel(FEDP, 3);
  GEN V, R, Y = pol_x(1), Y2 = gsqr(Y), YS = gsqrt(gaddsg(1, Y2), 3);
  GEN v, v1, tmp, d = sqrttoquad(D);
  long lim = serl(f) - 1, u, i;
  u = gequal1(E) ? 1 : 0;
  V = mke(lim - 1);
  v = gaddsg(1, zeroser(1, lim));
  for (i = 1; i <= lim - 1; i++)
    v = gadd(v, gmul(gel(V, i + 1), gpowgs(Y, i)));
  v1 = gsubst(v, 1, gdiv(Y, YS));
  tmp = gexp(gneg(gmul(d, gdiv(gsubgs(YS, 1), Y))), 3);
  R = gsub(v, gmul(E, gmul(tmp, v1)));
  if (valser(R) != u) pari_err(e_MISC, "bug valuation in sums2");
  if (u) R = gdiv(R, Y);
  R = gdiv(R, polcoef(R, 0, 1)); R = gsub(R, f);
  return doloop_i(gtovec(R), v, 1);
}

static GEN
sums(GEN f, GEN FEDP)
{
  GEN F, E, D = gel(FEDP, 3), P;
  GEN V, R, X, v, v1, tmp;
  long lim, u, i;
  if (!gequal0(D)) return sums2(f, FEDP);
  F = gel(FEDP, 1); E = gel(FEDP, 2); P = gel(FEDP, 4);
  X = pol_x(0); lim = serl(f) - 1;
  u = gequal0(F) && gequal1(E) ? 1 : 0;
  V = cgetg(lim + 1, t_VEC);
  for (i = 1; i <= lim; i++)
    gel(V, i) = geval(Str(mkvec2(strtoGENstr("e"), stoi(i - 1))));
  v = gaddsg(1, zeroser(0, lim));
  for (i = 1; i <= lim - 1; i++)
    v = gadd(v, gmul(gel(V, i + 1), gpowgs(X, i)));
  v1 = gsubst(v, 0, gdiv(X, gaddsg(1, X)));
  tmp = gpow(gaddsg(1, gadd(X, zeroser(0, lim + 1))), gneg(gadd(P, F)), 3);
  tmp = gmul(tmp, gdiv(gpowgs(X, itos(F)), E));
  R = gsub(v, gmul(tmp, v1));
  if (valser(R) != u) pari_err(e_MISC, "bug valuation in sums");
  if (u) R = gdiv(R, X);
  R = gdiv(R, polcoef(R, 0, 0)); R = gsub(R, f);
  return doloop_i(gtovec(R), v, 1);
}

GEN
cfAG(GEN AB, long lim, long prec)
{
  pari_sp ltop = avma;
  GEN V = cfAF(AB, lim, prec), EV = prodq(V), T = simplify(gel(cftype(AB, prec), 1));
  GEN pb = prodb(AB, lim), EV1, Y, Y2, YS, d, cq, tmp, ex;
  long va = gvar(EV);
  ex = gsub(gadd(gel(T, 1), gel(T, 4)), gel(pb, 2));
  if (!va)
  {
    GEN X = pol_x(0);
    EV1 = gmul(EV, gsubst(EV, 0, gdiv(X, gaddsg(1, X))));
    tmp = gadd(gaddsg(1, X), zeroser(0, lim + 1));
    EV1 = gmul(EV1, gpow(tmp, ex, 3));
    return gerepilecopy(ltop, mkvec2(gdiv(gel(pb, 1), EV1), gmul(EV, proda(AB, lim))));
  }
  if (va != 1) pari_err(e_MISC, "bug y in cfAG");
  Y = pol_x(1); Y2 = gsqr(Y); YS = gsqrt(gaddsg(1, Y2), 3);
  d = sqrttoquad(gel(T, 3)); cq = gexp(gmul(d, gdiv(gsubgs(YS, 1), Y)), 3);
  EV1 = gmul(EV, gsubst(EV, 1, gdiv(Y, gsqrt(gaddsg(1, Y2), 3))));
  tmp = gadd(gaddsg(1, Y2), zeroser(1, 2*lim + 2));
  EV1 = gmul(cq, gmul(EV1, gpow(tmp, ex, 3)));
  return gerepilecopy(ltop, mkvec2(gdiv(gsubst(gel(pb, 1), 0, Y2), EV1), gmul(EV, gsubst(proda(AB, lim), 0, Y2))));
}

GEN
cfAH(GEN AB, long lim, long prec)
{
  pari_sp ltop = avma;
  GEN f = gel(cfAG(AB, lim + 1, prec), 1), FEDP = simplify(gel(cftype(AB, prec), 2));
  return gerepilecopy(ltop, sums(f, FEDP));
}

GEN
cftypeall(GEN ab, long lim, long prec)
{
  pari_sp ltop = avma;
  GEN T = simplify(cftype(ab, prec)), fq, Q, S;
  if (lim <= 0 || gequal0(T)) return T;
  fq = cfAG(ab, lim + 1, prec);
  Q = gconcat(gel(T, 1), gel(fq, 2));
  S = gconcat(gel(T, 2), cfto1(sums(gel(fq, 1), gel(T, 2))));
  return gerepilecopy(ltop, mkvec3(Q, S, gel(T, 3)));
}

static GEN
linok(GEN V, long prec)
{
  GEN L = lindep0(gconcat(gexp(gen_1, prec), V), 0), M;
  long lv, i;
  if (!gequal0(gel(L, 1))) return gen_0;
  lv = lg(L); M = cgetg(lv - 1, t_VEC);
  for (i = 2; i < lv; i++) gel(M, i - 1) = gel(L, i);
  return M;
}

static GEN
findpol(GEN z, long prec)
{
  GEN L = linok(mkvec3(gen_1, z, gsqr(z)), prec), P, X = pol_x(0);
  if (gequal0(L)) return L;
  P = gadd(gel(L, 1), gmul(X, gadd(gel(L, 2), gmul(X, gel(L, 3)))));
  return gdiv(P, content0(P, NULL));
}

static GEN
finddisc(GEN z, long prec)
{
  GEN P = findpol(z, prec), D;
  if (gequal0(P)) return P;
  D = gabs(nfdisc(P), 3);
  if (!mpodd(D)) D = gmul2n(D, -2);
  return D;
}

static GEN
findcoef(GEN z, GEN D, long prec)
{
  GEN L;
  if (!D) D = finddisc(z, prec);
  if (gequal0(D)) return D;
  L = linok(mkvec3(gneg(z), gen_1, gsqrt(D, prec)), prec);
  if (gequal0(L)) return L;
  return gdiv(mkvec2(gel(L, 2), gel(L, 3)), gel(L, 1));
}

GEN
cftypetoquad(GEN V, GEN D, long prec)
{
  pari_sp ltop = avma;
  GEN W, r, X;
  long lv = lg(V), tv = typ(V), i, va, vd;
  switch (tv)
  {
    case t_VEC: case t_COL: case t_MAT:
      W = cgetg(lv, tv);
      for(i = 1; i < lv; i++) gel(W, i) = cftypetoquad(gel(V, i), D, prec);
      break;
    case t_POL:
      va = gvar(V); X = pol_x(va); W = gen_0;
      for (i = 0; i <= poldegree(V, va); i++)
        W = gadd(W, gmul(cftypetoquad(polcoef(V, i, va), D, prec), gpowgs(X, i)));
      break;
    case t_SER:
      va = gvar(V); V = gtrunc(V); lv = poldegree(V, va);
      W = gadd(cftypetoquad(V, D, prec), zeroser(va, lv + 1));
      break;
    case t_INT: case t_FRAC: W = V; break;
    case t_COMPLEX:
      W = mkcomplex(cftypetoquad(real_i(V), D, prec), cftypetoquad(imag_i(V), D, prec)); break;
    case t_REAL:
      vd = fetch_user_var("d"); r = findcoef(V, D, prec);
      W = gequal0(r) ? r : gadd(gel(r, 1), gmul(gel(r, 2), pol_x(vd))); break;
    default:
      W = gen_0; pari_err_TYPE("cftypetoquad", V);
  }
  return gerepilecopy(ltop, W);
}

GEN
eulermaclaurin(GEN F, long lim, long e)
{
  pari_sp ltop = avma;
  GEN S, X = pol_x(0);
  long va = gvar(F), L;
  if (e < 0)
  {
    GEN T, XA = gmul2n(pol_x(va), 1);
    S = eulermaclaurin(F, lim, 1);
    T = gmul2n(eulermaclaurin(gsubst(F, va, XA), lim, 1), 1);
    return gerepileupto(ltop, gsub(S, gsubst(T, va, XA)));
  }
  if (!lim) lim = 12;
  if (typ(F) != t_RFRAC) return gen_0;
  F = gadd(gsubst(F, va, ginv(X)), zeroser(0, lim + 2));
  S = zeroser(0, lim + 1);
  for (L = 1; L <= lim; L++)
  {
    GEN T = gdivgs(gmul(polcoef(F, 1, 0), bernfrac(L)), L);
    long k;
    for (k = 2; k <= L + 1; k++)
      T = gadd(T, gdivgs(gmul(gmul(polcoef(F, k, 0), binomialuu(L - 1, k - 2)), bernfrac(L + 1 - k)), k - 1));
    S = gsub(S, gmul(T, gpowgs(X, L)));
  }
  return gerepileupto(ltop, gsubst(S, 0, pol_x(va)));
}

GEN
cfaperytemplate(GEN abrttf)
{
  pari_sp ltop = avma;
  GEN a = gel(abrttf, 1), b = gel(abrttf, 2), r = gel(abrttf, 3);
  GEN t, tf;
  long tn = fetch_user_var("n"), tl = fetch_user_var("l"), lab = lg(abrttf);
  GEN N = pol_x(tn), L = pol_x(tl), X = pol_x(0);
  GEN Nm1 = gsubgs(N, 1), Np1 = gaddgs(N, 1), Lp1 = gaddgs(L, 1);
  GEN NM = gadd(N, X), Xp1 = gaddgs(X, 1), R, d;
  GEN ver1, ver2, ver3, ver4, V;
  GEN AV, BV, VERT, A1, A2, B1, B2, DIAG;
  if (typ(a) != t_POL || typ(b) != t_POL || typ(r) != t_POL)
    pari_err_TYPE("cfaperytemplate", abrttf);
  if (lab == 4) { t = gen_1; tf = gen_1; }
  else
  {
    if (lab != 6) pari_err_TYPE("cfaperytemplate", abrttf);
    t = gel(abrttf, 4); tf = gel(abrttf, 5);
  }
  R = gsubst(gadd(a, r), tn, Np1);
  d = gsub(gmul(r, R), b);
  ver1 = gsub(gmul(t, gsub(R, gmul(gsubst(r, tn, Nm1), gdiv(d, gsubst(d, tn, Nm1))))), gsubst(a, tl, Lp1));
  ver2 = gsub(gmul(gmul(gmul(t, gsubst(t, tn, Np1)), b), gdiv(gsubst(d, tn, Np1), d)), gsubst(b, tl, Lp1));
  ver3 = gsubgs(gsubst(tf, tn, gen_0), 1);
  ver4 = gsub(gdiv(tf, gsubst(tf, tn, Nm1)), t);
  V = mkvec4(ver1, ver2, ver3, ver4);
  if (!gequal0(V))
  { output(V); pari_err(e_MISC, "incorrect a, b, r, t, tf"); }
  AV = gadd(gsubst(gsubst(gmul(t, R), tn, Xp1), tl, gsubgs(N, 2)), gsubst(gsubst(r, tn, Xp1), tl, Nm1));
  BV = gneg(gsubst(gsubst(gmul(t, d), tn, Xp1), tl, Nm1));
  VERT = mkvec2(mkvec2(gen_0, AV), mkvec2(gen_1, BV));
  A1 = mkvec2(gen_0, gen_1);
  A2 = mkvec2(gsubst(gsubst(gmul(t, R), tn, NM), tl, Nm1), gsubst(gsubst(gmul(tf, R), tn, NM), tl, N));
  B1 = mkvec2(gen_1, gen_1);
  B2 = mkvec2(gsubst(gsubst(gmul(tf, b), tn, NM), tl, N), gneg(gsubst(gsubst(gmul(tf, d), tn, gaddgs(NM, 1)), tl, N)));
  DIAG = mkvec2(mkvec2(A1, A2), mkvec2(B1, B2));
  return gerepilecopy(ltop, mkvec2(VERT, DIAG));
}
