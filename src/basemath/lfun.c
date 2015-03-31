/* Copyright (C) 2015  The PARI group.

This file is part of the PARI/GP package.

PARI/GP is free software; you can redistribute it and/or modify it under the
terms of the GNU General Public License as published by the Free Software
Foundation. It is distributed in the hope that it will be useful, but WITHOUT
ANY WARRANTY WHATSOEVER.

Check the License for details. You should have received a copy of it, along
with the package; see the file 'COPYING'. If not, write to the Free Software
Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA. */

/********************************************************************/
/**                                                                **/
/**                       L-functions                              **/
/**                                                                **/
/********************************************************************/

#include "pari.h"
#include "paripriv.h"

#define PI M_PI

int
is_infinity(GEN S)
{
  return typ(S)==t_INFINITY;
}

/*******************************************************************/
/*       First part: computations only involving $\Th(t)$.        */
/*******************************************************************/

/* An L-function can be given in one of the following ways:
(1) As a 6 or 7-component vector [an,sd,Vga,mw,N,rootno,residues]
(where residues is optional). Note that the order and/or number may change,
so the components must be accessed through the accessors below.
See the manual for explanation of the components. Such a vector will usually
be denoted by ldef or ldeff. Since the order may change, such an L-function
data should be created using the lfungeneric function.
(2) As a 3-component vector tdata = [[code],ldef,thetainit], where
code=t_LDESC_THETA, ldef is as in (1), and thetainit is a 7-component vector
containing technical information used in lfuntheta computations.
(3) As a 3-component vector ldata = [[code],ldef,lfuninit], where
code=t_LDESC_INIT, ldef is as in (1), and lfuninit is a 5-component vector
containing technical information used in lfun computations.
(4) Directly as an object implicitly considered to have a canonical L-function:
for now
-- A polynomial (L-function: Dedekind zeta function of the number field).
-- A number field (nf or bnf).
-- A Dirichlet character given in different ways (see below).
-- An elliptic curve (short, medium, or long).
-- A pair [bnr,CHI], Hecke character CHI defined on the generators of the
ray class group given by bnr (see below).
-- A pair [[nf,bid],CHI], character CHI defined on the generators of the
idealstar defined by the big ideal bid.
-- A 2-column matrix [[m_1,..,],[r_{m_1},...]] representing the eta quotient
\prod_i \eta(m_i\tau)^{r_i}. */

long
ldata_get_type(GEN ldata) { return mael3(ldata, 1, 1, 1); }

GEN
ldata_get_an(GEN ldata) { return gel(ldata, 1); }

long
ldata_get_selfdual(GEN ldata) { return itos(gel(ldata, 2)); }

long
ldata_isreal(GEN ldata) {return gequal0(gel(ldata, 2));}

GEN
ldata_get_gammavec(GEN ldata) { return gel(ldata, 3); }

long
ldata_get_degree(GEN ldata) { return lg(gel(ldata, 3))-1; }

static GEN
ldata_get_w(GEN ldata) { return gel(ldata, 4); }

long
ldata_get_weight(GEN ldata) { return itos(gel(ldata, 4)) + 1; }

GEN
ldata_get_conductor(GEN ldata) { return gel(ldata, 5); }

GEN
ldata_get_rootno(GEN ldata) { return gel(ldata, 6); }

GEN
ldata_get_residue(GEN ldata) { return lg(ldata) == 7 ? NULL: gel(ldata, 7); }

static void
checkldata(GEN ldata)
{
  GEN an, vga, w, N;
  if (typ(ldata)!=t_VEC || (lg(ldata) < 7 || lg(ldata) > 8))
    pari_err_TYPE("checkldata", ldata);
  an = ldata_get_an(ldata);
  if (typ(an) != t_VEC || lg(an) != 3 || typ(gel(an,1)) != t_VECSMALL)
    pari_err_TYPE("checkldata [an]", an);
  vga = ldata_get_gammavec(ldata);
  if (typ(vga) != t_VEC)
    pari_err_TYPE("checkldata [gammavec]",vga);
  w = ldata_get_w(ldata);
  if (typ(w) != t_INT)
    pari_err_TYPE("checkldata [weight]",w);
  N = ldata_get_conductor(ldata);
  if (typ(N) != t_INT)
    pari_err_TYPE("checkldata [conductor]",N);
}

static GEN
vecan_Kronecker(GEN D, long n)
{
  long i, d;
  GEN p1 = cgetg(n+1, t_VEC);
  d = itos_or_0(absi(D));
  d = ( n < d ) ? n : d;
  for (i = 1; i <= d; ++i)
    gel(p1, i) = stoi(krois(D, i));
  for (; i <= n; ++i)
    gel(p1, i) = gel(p1, (i-1) % d + 1);
  return p1;
}

GEN
eta_inflate_ZXn(long m, long v)
{
  long n, k;
  GEN P = cgetg(m+2,t_POL);
  P[1] = 0;
  for(n = 0; n < m; n++)
    gel(P,n+2) = gen_0;
  for(n = 0;; n++)
  {
    k = v * (3 * n - 1) * n / 2;
    if (k >= m) break;
    gel(P, 2+k) = odd(n)? gen_m1: gen_1;
    k = v * (3 * n + 1) * n / 2;
    if (k >= m) break;
    gel(P, 2+k) = odd(n)? gen_m1: gen_1;
  }
  return RgX_to_ser(P, m+2);
}

static GEN
vecan_eta(GEN mateta, long L)
{
  pari_sp ltop = avma;
  GEN listm, listrm, p1, eq;
  long ld, i;
  listm = gel(mateta, 1); listrm = gel(mateta, 2);
  ld = lg(listm); p1 = gen_1; eq = gen_0;
  for (i = 1; i < ld; ++i)
  {
    GEN rm = gel(listrm, i), m;
    if (!gequal0(rm))
    {
      m = gel(listm, i); eq = addii(eq, mulii(m, rm));
      p1 = gmul(p1, gpowgs(eta_inflate_ZXn(L, itos(m)), itos(rm)));
    }
  }
  if (!gequalgs(eq, 24))
    pari_err(e_MISC, "valuation not 1 in lfunetaquo");
  return gerepileupto(ltop, gtovec0(p1, L));
}

GEN
ldata_vecan(GEN ldata, long L, long prec)
{
  GEN an;
  if (lg(ldata) < 7)
    ldata = ldesc_get_ldata(ldata);
  an = gel(ldata_get_an(ldata), 2);
  switch (ldata_get_type(ldata))
  {
    case t_LFUN_GENERIC:
    {
      GEN vecan;
      push_localprec(prec);
      vecan = direxpand(an, L);
      pop_localprec();
      return vecan;
    }
    case t_LFUN_ZETA: retconst_vec(L, gen_1);
    case t_LFUN_NF:  return dirzetak(an, stoi(L));
    case t_LFUN_ELL: return anell(an, L);
    case t_LFUN_KRONECKER: return vecan_Kronecker(an, L);
    case t_LFUN_CHIGEN: return chigen_vecan(an, L, prec);
    case t_LFUN_ETA: return vecan_eta(an, L);
    default: pari_err_TYPE("ldata_vecan", ldata);
  }
  return NULL; /* NOT REACHED */
}

long
ldesc_get_type(GEN ldesc) { return mael(ldesc, 1, 1); }

GEN
ldesc_get_ldata(GEN ldesc) { return gel(ldesc, 2); }

GEN
ldesc_get_tech(GEN ldesc) { return gel(ldesc, 3); }

long
is_ldesc(GEN data)
{
  return lg(data) == 4 && typ(data) == t_VEC
                       && typ(gel(data, 1)) == t_VECSMALL;
}

GEN
lfun_get_step(GEN tech) { return gel(tech, 1);}

/* TODO: remove get_precision and include it in the lfuninit output. */
long
lfun_get_precision(GEN tech) {return gprecision(gel(tech, 1));}

GEN
lfun_get_pol(GEN tech) { return gel(tech, 2);}

GEN
lfun_get_Residue(GEN tech) { return gel(tech, 3);}

GEN
lfun_get_ehk(GEN tech) { return gel(tech, 4);}

long
lfun_get_maxt(GEN tech) { return itos(gmael(tech, 5, 4));}

long
lfun_get_maxs(GEN tech) { return itos(gmael(tech, 5, 5));}

GEN
lfun_get_predata(GEN tech) { return gel(tech, 5);}

GEN
theta_get_an(GEN tdata)        { return gel(tdata, 1);}

long
theta_get_L(GEN tdata)         { return (lg(gel(tdata, 1)) - 1);}

GEN
theta_get_K(GEN tdata)         { return gel(tdata, 2);}

GEN
theta_get_R(GEN tdata)         { return gel(tdata, 3);}

long
theta_get_bitprec(GEN tdata)   { return itos(gel(tdata, 4));}

long
theta_get_m(GEN tdata)         { return itos(gel(tdata, 5));}

GEN
theta_get_tinf(GEN tdata)      { return gel(tdata, 6);}

GEN
theta_get_sqrtN(GEN tdata)     { return gel(tdata, 7);}

static GEN
gamma_R(GEN s, long prec)
{
  pari_sp ltop = avma;
  GEN p2 = gdivgs(s, 2);
  GEN rt = ground(greal(p2));
  if (signe(rt) <= 0 && gequal(p2, rt))
  {
    long srt = -itos(rt);
    GEN pr = gmul(powrs(mppi(prec), srt), gdivsg(odd(srt)? -2: 2, mpfact(srt)));
    GEN S = scalarser(pr, 0, 1);
    setvalp(S, -1);
    return S;
  }
  GEN p1 = gdiv(ggamma(p2, prec), gpow(mppi(prec), p2, prec));
  return gerepileupto(ltop, p1);
}

static GEN
gamma_C(GEN s, long prec)
{
  pari_sp ltop = avma;
  GEN rt = ground(greal(s));
  if (signe(rt) <= 0 && gequal(rt, s))
  {
    long srt = -itos(rt);
    GEN pr = gmul(powrs(Pi2n(1,prec), srt),
             gdivsg(odd(srt)? -2: 2, mpfact(srt)));
    GEN S = scalarser(pr, 0, 1);
    setvalp(S, -1);
    return S;
  }
  GEN p1 = gdiv(ggamma(s, prec), gpow(Pi2n(1, prec), s, prec));
  return gerepileupto(ltop, gmulsg(2, p1));
}

static GEN
gammafrac(GEN r, long d)
{
  GEN pr, a = gmul2n(r, -1);
  GEN polj = cgetg(labs(d)+1, t_COL);
  long i, v=0;
  if (d > 0)
    for (i = 1; i <= d; ++i)
      gel(polj, i) = deg1pol(ghalf, gaddgs(a, i-1), v);
  else
    for (i = 1; i <= -d; ++i)
      gel(polj, i) = deg1pol(ghalf, gsubgs(a, i), v);
  pr = RgV_prod(polj);
  return d < 0 ? ginv(pr): pr;
}

GEN
gammafactor(GEN Vga)
{
  pari_sp av = avma;
  long i, m, d = lg(Vga)-1, dr, dc;
  GEN P, pol = pol_1(0);
  GEN F, FR, FC, E, ER, EC;
  GEN pi = gen_0;
  GEN R = cgetg(d+1,t_VEC);
  for (i = 1; i <= d; ++i)
  {
    GEN qr = gdiventres(greal(gel(Vga, i)), gen_2);
    long q = itos(gel(qr, 1));
    gel(R, i) = gadd(gel(qr, 2), gimag(gel(Vga, i)));
    if (q)
    {
      pol = gmul(pol, gammafrac(gel(R, i), q));
      pi  = gaddgs(pi, q);
    }
  }
  P = gen_indexsort(R, (void*)cmp_universal, cmp_nodata);
  F = cgetg(d+1, t_VEC); E = cgetg(d+1, t_VECSMALL);
  for (i = 1, m = 0; i <= d;)
  {
    long k;
    GEN u = gel(R, P[i]);
    for(k = i + 1; k <= d; ++k)
      if (cmp_universal(gel(R, P[k]), u))
        break;
    m++;
    E[m] = k - i;
    gel(F, m) = u;
    i = k;
  }
  setlg(F, m+1); setlg(E, m+1);
  R = cgetg(m+1, t_VEC);
  for (i = 1; i <= m; i++)
  {
    GEN qr = gdiventres(gel(F, i), gen_1);
    gel(R, i) = mkvec2(gel(qr, 2), stoi(E[i]));
  }
  P = gen_indexsort(R, (void*)cmp_universal, cmp_nodata);
  FR = cgetg(m+1, t_VEC); ER = cgetg(m+1, t_VECSMALL);
  FC = cgetg(m+1, t_VEC); EC = cgetg(m+1, t_VECSMALL);
  for (i = 1, dr = 1, dc = 1; i <= m;)
  {
    if (i==m || cmp_universal(gel(R, P[i]), gel(R, P[i+1])))
    {
      gel(FR, dr) = gel(F, P[i]);
      ER[dr] = E[P[i]];
      dr++; i++;
    } else
    {
      if (gequal(gaddgs(gmael(R, P[i], 1), 1), gmael(R, P[i+1], 1)))
        gel(FC, dc) = gel(F, P[i+1]);
      else
        gel(FC, dc) = gel(F, P[i]);
        EC[dc] = E[P[i]];
        dc++; i+=2;
    }
  }
  setlg(FR, dr); setlg(ER, dr);
  setlg(FC, dc); setlg(EC, dc);
  return gerepilecopy(av, mkvec4(pol, pi, mkvec2(FR, ER), mkvec2(FC, EC)));
}

/*
To test:
GR(s)=Pi^-((s)/2)*gamma((s)/2);
GC(s)=2*(2*Pi)^-s*gamma(s)
gam_direct(F,s)=prod(i=1,#F,GR(s+F[i]))
gam_fact(F,s)=my([P,p,R,C]=gammafactor(F));subst(P,x,s)*Pi^-p*prod(i=1,#R[1],GR(s+R[1][i])^R[2][i])*prod(i=1,#C[1],GC(s+C[1][i])^C[2][i])
*/

GEN
gammafactproduct(GEN F, GEN s, long prec)
{
  pari_sp av = avma;
  GEN P = poleval(gel(F,1), s);
  GEN p = gpow(mppi(prec),gneg(gel(F,2)), DEFAULTPREC);
  GEN R = gel(F, 3), C = gel(F, 4);
  GEN Rw = gel(R,1), Re=gel(R,2);
  GEN Cw = gel(C,1), Ce=gel(C,2);
  long lR = lg(Rw), lC = lg(Cw);
  long i;
  GEN z = gmul(P, p);
  for (i=1; i< lR; i++)
    z = gmul(z, gpowgs(gamma_R(gadd(s,gel(Rw, i)), prec), Re[i]));
  for (i=1; i< lC; i++)
    z = gmul(z, gpowgs(gamma_C(gadd(s,gel(Cw, i)), prec), Ce[i]));
  return gerepileupto(av, z);
}

GEN
gammaproduct(GEN Vga, GEN s, long prec)
{
  pari_sp ltop = avma;
  GEN pr = gen_1;
  long d = lg(Vga)-1, ct = 0, j;
  if (!is_matvec_t(typ(Vga))) pari_err_TYPE("gammaproduct",Vga);
  for (j = 1; j <= d; ++j)
  {
    GEN t = gadd(s, gel(Vga, j));
    GEN rt = ground(greal(gdivgs(t, 2)));
    if (signe(rt) <= 0 && gequal(gdivgs(t, 2), rt))
    {
      long srt = -itos(rt);
      ++ct;
      pr = gmul(pr, gmul(powrs(mppi(prec), srt), gdivsg(odd(srt)? -2: 2, mpfact(srt))));
    }
    else pr = gmul(pr, gamma_R(t, prec));
  }
  if (ct == 0) return gerepileupto(ltop, pr);
  else
  {
    if (ct >= 2) return gerepilecopy(ltop, mkvec2(mkoo(), mkoo()));
    else return gerepilecopy(ltop, mkvec2(mkoo(), pr));
  }
}

/* Exponent of t in asymptotic expansion.
   TODO: fix duplication with mellininv.c */

static GEN
gammavec_expo(GEN Vga)
{
  long d = lg(Vga)-1;
  return gdivgs(gaddsg(1 - d, vecsum(Vga)), d);
}

/* Initialization for all Theta and L function computations. */
/* Because of the functional equation usually used with t >= 1, but in some
   cases we need t < 1. tinf is the minimal value of t used. */
/* m = 0 by default, used when computing mth derivative. */

static long
lfunthetaneed_bitprec(GEN ldata, GEN tinf/*=1*/, long m/*=0*/, long bitprec)
{
  pari_sp av = avma;
  GEN Vga, gN;
  long k, d;
  double A, E, N, suppl, L;
  ldata = lfun_get_ldataf(ldata, nbits2prec(bitprec));
  if (tinf == NULL) tinf = gen_1;
  Vga = ldata_get_gammavec(ldata); k = ldata_get_weight(ldata);
  gN = ldata_get_conductor(ldata);
  if (gequal0(gN))
    pari_err(e_MISC, "Need to know conductor in this lfun function");
  N = gtodouble(gN);
  d = lg(Vga)-1;
  A = gtodouble(gammavec_expo(Vga));
  E = LOG2*bitprec;
  suppl = k - 1.; if (lg(ldata) == 7) suppl = suppl/2.;
  suppl += m;
  E += suppl*log(N)/2; A += suppl;
  if (!gequal0(gimag(tinf)))
  {
    tinf = gmul(gcos(garg(tinf, LOWDEFAULTPREC), LOWDEFAULTPREC), gabs(tinf, LOWDEFAULTPREC));
  }
  L = ceil(pow(E/(d*PI)+(A/(2*PI))*log(E/(d*PI)),d/2.)*sqrt(N)/gtodouble(tinf))+5;
  avma = av;
  return (long)L;
}

long
lfunthetaneed(GEN ldata, GEN tinf/*=1*/, long m/*=0*/, long prec)
{
  return lfunthetaneed_bitprec(ldata, tinf, m, prec2nbits(prec));
}

/* Poles of an L-function can be represented in the following ways:
1) Nothing (ldata has only 6 components, ldata_get_residue = NULL).
2) a complex number (single pole at s = k with given residue, unknown if 0).
3) A vector (possibly empty) of 2-component vectors [al, r_al], where al is
the pole (ALWAYS assumed simple), r_al its residue. Residue of L is denoted
lowercase r, of Lambda denoted uppercase R. Conversion between the 2 keeps
the type (complex or vector). */

/* Not stack clean */

/* Avoid having poles s and k-s simultaneously. */

static long
polecheck(GEN z, long k)
{
  long fl = gcmpgs(gmul2n(greal(z), 1), k);
  return fl < 0 ? 0: fl > 0 ? 1: gcmpgs(gimag(z), 0) >= 0;
}

/* Compute R's from r's (r = residue of L(s), R of Lambda(s)). */

GEN
lfunrtoR(GEN Vga, GEN N, GEN r, long k, long prec)
{
  pari_sp ltop = avma;
  GEN R;
  long lr, j;
  if (!r) return gen_0;
  if (typ(r) != t_VEC)
  {
    GEN gk = stoi(k), p1;
    p1 = gmul(gpow(N, gdivgs(gk, 2), prec), gammaproduct(Vga, gk, prec));
    return gerepileupto(ltop, gmul(r, p1));
  }
  lr = lg(r); R = cgetg(lr, t_VEC);
  for (j = 1; j < lr; ++j)
  {
    GEN rj = gel(r, j), al, ral, Ral;
    if (typ(rj) != t_VEC || lg(rj) != 3)
      pari_err(e_MISC, "Incorrect type in poles");
    al = gel(rj, 1); ral = gel(rj, 2);
    if (!polecheck(al, k))
      pari_err(e_MISC, "Give only poles s with Re(s) > k/2 or Re(s) = k/2 and Im(s) >= 0");
    if (!gequal0(ral))
    {
      Ral = gmul(gmul(ral, gpow(N, gdivgs(al, 2), prec)), gammaproduct(Vga, al, prec));
      gel(R, j) = mkvec2(al, Ral);
    }
    else gel(R, j) = mkvec2(al, gen_0);
  }
  return gerepilecopy(ltop, R);
}

/* Compute r's from R's. */

GEN
lfunRtor(GEN Vga, GEN N, GEN R, long k, long prec)
{
  pari_sp ltop = avma;
  GEN r;
  long lr, j;
  if (typ(R) != t_VEC)
  {
    GEN gk = stoi(k), p1;
    p1 = gmul(gpow(N, gdivgs(gk, 2), prec), gammaproduct(Vga, gk, prec));
    return gerepileupto(ltop, gdiv(R, p1));
  }
  lr = lg(R);
  r = cgetg(lr, t_VEC);
  for (j = 1; j < lr; ++j)
  {
    GEN rj = gel(R, j), al, ral, Ral;
    if (typ(rj) != t_VEC || lg(rj) != 3)
      pari_err(e_MISC, "Incorrect type in poles");
    al = gel(rj, 1); Ral = gel(rj, 2);
    if (!polecheck(al, k) && !gequal(gmul2n(al, 1), stoi(k)))
      continue;
    ral = gdiv(Ral, gmul(gpow(N, gdivgs(al, 2), prec), gammaproduct(Vga, al, prec)));
    gel(r, j) = mkvec2(al, ral);
  }
  return gerepilecopy(ltop, r);
}

static GEN
lfunthetainit_bitprec(GEN ldata, GEN tinf, long m, long bitprec)
{
  long k, L, prec = nbits2prec(bitprec);
  GEN Vga, R, K, N, vecan;
  GEN ret = cgetg(4, t_VEC);
  gel(ret, 1) = mkvecsmall(t_LDESC_THETA);
  ldata = lfun_get_ldataf(ldata, nbits2prec(bitprec));
  gel(ret, 2) = gcopy(ldata);
  if (!tinf) tinf = gen_1;
  if (gcmp(gabs(tinf, prec), gen_1) > 0) tinf = gen_1;
  L = lfunthetaneed_bitprec(ldata, tinf, m, bitprec);
  vecan = ldata_vecan(ldata, L, prec);
  Vga = ldata_get_gammavec(ldata);
  K = gammamellininvinit_bitprec(Vga, m, bitprec);
  k = ldata_get_weight(ldata); N = ldata_get_conductor(ldata);
  R = lfunrtoR(Vga, N, ldata_get_residue(ldata), k, prec);
  gel(ret, 3) = mkvecn(7, vecan, K, R, stoi(bitprec), stoi(m), gcopy(tinf), gsqrt(N, prec));
  return ret;
}

GEN
lfunthetainit(GEN ldata, GEN tinf/*=1*/, long m/*=0*/, long prec)
{
  return lfunthetainit_bitprec(ldata, tinf, m, prec2nbits(prec));
}

/* Crude test for type of object:
-- ldata (6 or 7 component) : t_LFUN_GENERIC
-- lfuntheta : t_LDESC_THETA
-- lfuninit : t_LDESC_INIT
-- lfunzetak : t_LDESC_ZETAK
-- lfunabelianrel: t_LDESC_ABELREL
-- pol : t_LFUNMISC_POL
-- CHI integer (kronecker) : t_LFUNMISC_CHI
-- CHI [closure, conductor] : t_LFUNMISC_CHI
-- CHI [[exponents on zeta_order], order] : t_LFUNMISC_CHI
-- CHIGEN [bnr, CHI] : t_LFUNMISC_CHIGEN
-- CHIGEN [[nf, bid], CHI] : t_LFUNMISC_CHIGEN
-- ell string: t_LFUN_ELL
-- ell vector of scalars: t_LFUN_ELL
-- other (a priori incorrect) : -1 */

enum { t_LFUNMISC_POL, t_LFUNMISC_CHI, t_LFUNMISC_CHIGEN,
       t_LFUNMISC_ELLINIT, t_LFUNMISC_ETAQUO };

static long
lfundatatype(GEN ldata)
{
  long lx = lg(ldata), tx = typ(ldata);
  GEN p1;
  if (tx == t_INT) return t_LFUNMISC_CHI;
  if (tx == t_POL) return t_LFUNMISC_POL;
  if (tx == t_STR) return t_LFUNMISC_ELLINIT;
  if (tx == t_MAT && lx == 3) return t_LFUNMISC_ETAQUO;
  if (tx != t_VEC || lx < 3) return -1;
  p1 = gel(ldata, 1); tx = typ(p1);
  if (lx == 6 || lx == 17) return t_LFUNMISC_ELLINIT;
  if (lx == 3)
  {
    long ty = typ(gel(ldata, 2));
    if (ty == t_INT)
    {
      if (tx == t_INT) return t_LFUNMISC_ELLINIT;
      if (tx == t_CLOSURE || tx == t_VEC) return t_LFUNMISC_CHI;
      else return -1;
    }
    if (tx != t_VEC || ty != t_VEC) return -1;
    if (lx != 7 && lx != 3) return -1;
    else return t_LFUNMISC_CHIGEN;
  }
  return -1;
}

GEN
lfun_get_ldataf(GEN ldata, long prec)
{
  pari_sp ltop = avma;
  GEN p2;
  long lx;
  if (is_ldesc(ldata))
    ldata = ldesc_get_ldata(ldata);
  lx = lg(ldata);
  if (typ(ldata)==t_VEC && (lx == 7 || lx == 8)
    && lg(gel(ldata, 1))==3 && typ(gmael(ldata, 1, 1))==t_VECSMALL)
  {
    checkldata(ldata);
    return gcopy(ldata);
  }
  switch (lfundatatype(ldata))
  {
    case t_LFUNMISC_POL: return lfunzetak(ldata, prec);
    case t_LFUNMISC_CHI: return lfunchi(ldata, prec);
    case t_LFUNMISC_CHIGEN: return lfunchigen(gel(ldata, 1), gel(ldata, 2), prec);
    case t_LFUNMISC_ELLINIT: p2 = lfunell(ellinit(ldata, NULL, prec)); break;
    case t_LFUNMISC_ETAQUO: return lfunetaquo(ldata);
    default: pari_err(e_MISC,"incorrect ldata in lfun_get_ldataf");
             return NULL; /* NOT REACHED */
  }
  return gerepileupto(ltop, p2);
}

GEN
lfundir(GEN ldata, long L, long prec)
{
  ldata = lfun_get_ldataf(ldata, prec);
  return ldata_vecan(ldata, L, prec);
}

/* return [1^(2/d), 2^(2/d),...,lim^(2/d)] if fl = 0,
   [1^(2/d), 3^(2/d), ..., N^(2/d)] if fl = 1, where N = 2*lim\2-1. */

static GEN
mkvroots(long d, long lim, long fl, long prec)
{
  pari_sp ltop = avma;
  GEN v, d2, pinit;
  long n, stq;
  if (d <= 2)
  {
    long d2s = 2/d;
    if (fl)
    {
      long ll = lim/2;
      v = cgetg(ll + 1, t_VEC);
      for (n = 1; n <= ll; ++n)
        gel(v, n) = powuu(2*n-1, d2s);
    }
    else
    {
      v = cgetg(lim + 1, t_VEC);
      for (n = 1; n <= lim; ++n)
        gel(v, n) = powuu(n, d2s);
    }
    return gerepileupto(ltop, v);
  }
  if (d == 4)
  {
    if (fl)
    {
      long ll = lim/2;
      v = cgetg(ll + 1, t_VEC);
      for (n = 1; n <= ll; ++n)
        gel(v, n) = gsqrt(stoi(2*n-1), prec);
    }
    else
    {
      v = cgetg(lim + 1, t_VEC);
      for (n = 1; n <= lim; ++n)
        gel(v, n) = gsqrt(stoi(n), prec);
    }
    return gerepileupto(ltop, v);
  }
  if (fl) {pinit = stoi(3); stq = 2;} else {pinit = gen_2; stq = 1;}
  v = cgetg(lim + 1, t_VEC);
  for (n = 1; n <= lim; ++n) gel(v, n) = gen_1;
  d2 = gdivgs(gen_2, d);
  {
    forprime_t iter;          /* forprime */
    forprime_init(&iter, pinit, stoi(lim));;
    {
      pari_sp btop = avma;
      GEN gp, tmp, tmpq;
      long p, q, n, limp;
      while ((gp = forprime_next(&iter)))
      {
        p = itos(gp); limp = lim/p + 1;
        tmp = gpow(gp, d2, prec); q = p; tmpq = tmp;
        {
          pari_sp btop = avma;
          while (1)
          {
            for (n = q; n <= lim; n+=stq*q)
            {
              if ((n/q) % p)
                gel(v, n) = gmul(gel(v, n), tmpq);
              if (gc_needed(btop, 1))
                gerepileall(btop, 1, &v);
            }
            if (q >= limp)
              break;
            q *= p;
            tmpq = gmul(tmpq, tmp);
          }
          if (gc_needed(btop, 1))
            gerepileall(btop, 2, &v, &tmpq);
        }
        if (gc_needed(btop, 1))
          gerepileall(btop, 4, &v, &tmp, &gp, &tmpq);
      }
    }
  }
  if (!fl)
    return gerepilecopy(ltop, v);
  else
  {
    long ll = lim/2;
    GEN p10 = cgetg(ll + 1, t_VEC);
    for (n = 1; n <= ll; ++n)
      gel(p10, n) = gel(v, 2*n-1);
    return gerepilecopy(ltop, p10);
  }
  avma = ltop;
  return gen_0;
}

/* return [x^1,x^4,...,x^{n^2}] */

GEN
gsqrpowers(GEN q, long n)
{
  pari_sp av = avma;
  GEN q1 = q, q2 = gsqr(q), v = cgetg(n+1, t_VEC);
  long i;
  gel(v, 1) = q;
  for (i = 2; i <= n ; ++i)
  {
    q1 = gmul(q1, q2); q = gmul(q, q1);
    gel(v, i) = q;
  }
  return gerepilecopy(av, v);
}

/* $Theta_0(t)=\sum_{n\ge1}a(n)K(nt)$. */

GEN
lfunthetacheckinit(GEN data, GEN tinf, long m/*=0*/, long *ptbitprec, long fl)
{
  GEN thetainit, diff;
  long bitprec, bitprecnew;
  bitprec = *ptbitprec;
  if (is_ldesc(data))
  {
    if (ldesc_get_type(data)==t_LDESC_THETA)
    {
      thetainit = ldesc_get_tech(data);
      bitprecnew = theta_get_bitprec(thetainit);
      if (theta_get_m(thetainit) != m)
        pari_err(e_MISC, "incompatible derivative order in lfuntheta");
      if (bitprec > bitprecnew)
        return lfunthetainit_bitprec(data, tinf, m, bitprec);
      else *ptbitprec = bitprecnew;
      diff = gsub(gabs(theta_get_tinf(thetainit), LOWDEFAULTPREC), gabs(tinf, LOWDEFAULTPREC));
      if (signe(diff) > 0 && gexpo(diff) > -62)
        return lfunthetainit_bitprec(data, tinf, m, bitprecnew);
      else return data;
    }
    else
      data = ldesc_get_ldata(data);
  }
  if (!bitprec)
    pari_err(e_MISC, "need thetainit and/or bitprec in lfuntheta");
  if (fl) { bitprec += BITS_IN_LONG; *ptbitprec = bitprec; }
  return lfunthetainit_bitprec(data, tinf, m, bitprec);
}

long
lfunisvgaell(GEN Vga, long flag)
{
  GEN al1, al2;
  long d = lg(Vga)-1;
  if (d != 2) return 0;
  al1 = gel(Vga, 1); al2 = gel(Vga, 2);
  if (flag) return gequal1(gabs(gsub(al1, al2), LOWDEFAULTPREC));
  else return (gequal0(al1) && gequal1(al2)) || (gequal0(al2) && gequal1(al1));
}

static GEN
brentkung(GEN vecan, GEN q, long limt)
{
  long l0, l1, s, r, lv = lg(vecan);
  GEN poq, Q, S = gen_0;
  l0 = 2*(long)sqrt((double)limt); l1 = limt/l0;
  poq = gpowers(q, l0); Q = gel(poq, l0 + 1);
  for (s = l1; s >= 0; --s)
  {
    GEN T = gen_0;
    long sl0 = s*l0;
    for (r = 0 + (s == 0); r < l0; ++r)
    {
      GEN asr;
      asr = sl0 + r < lv ? gel(vecan, sl0 + r) : gen_0;
      T = gadd(T, gmul(asr, gel(poq, r + 1)));
    }
    S = gadd(T, gmul(Q, S));
  }
  return S;
}

/* If m > 0, compute m-th derivative. */

GEN
lfuntheta0_bitprec(GEN data, GEN t, long m/*=0*/, long bitprec)
{
  pari_sp ltop = avma;
  long L, limt, d;
  GEN K, vecan, Vga, ldata, thetainit, N, sqN, tN;
  GEN S;
  long n, prec = nbits2prec(bitprec);
  N = ldata_get_conductor(lfun_get_ldataf(data, prec));
  sqN = gsqrt(N, prec); t = gprec_w(t, prec); tN = gmul(t, sqN);
  data = lfunthetacheckinit(data, tN, m, &bitprec, 0);
  ldata = ldesc_get_ldata(data); thetainit = ldesc_get_tech(data);
  vecan = theta_get_an(thetainit); L = lg(vecan)-1; K = theta_get_K(thetainit);
  limt = minss(L, itos(gceil(gdivsg(L, gabs(tN, LOWDEFAULTPREC)))));
  Vga = ldata_get_gammavec(ldata); d = lg(Vga) - 1;
  S = gen_0;
  if (m == 0 && d == 1)
  {
    GEN q = gexp(gmul(negr(mppi(prec)), gsqr(t)), prec);
    GEN vexp = gsqrpowers(q, limt);
    pari_sp btop = avma;
    for (n = 1; n <= limt; ++n)
    {
      GEN an = gel(vecan, n);
      if (!gequal0(an))
      {
        S = gadd(S, gmul(gmul(an, gpow(gmulsg(n, t), gel(Vga, 1), prec)), gel(vexp, n)));
        if (gc_needed(btop, 1))
          S = gerepileupto(btop, S);
      }
    }
    return gerepileupto(ltop, gmulsg(2, S));
  }
  if (m == 0 && lfunisvgaell(Vga, 1))
  {
    GEN q = gexp(gmul(mulsr(-2, mppi(prec)), t), prec);
    GEN v = vecmin(Vga);
    if (gequal0(v))
      return gerepileupto(ltop, gmulsg(2, brentkung(vecan, q, limt)));
    else
      for (n = limt; n >= 1; --n)
        S = gadd(gmul(gpow(gmulsg(n, t), v, prec), gel(vecan, n)), gmul(q, S));
    return gerepileupto(ltop, gmul(gmulsg(2, q), S));
  }
  else
  {
    GEN d2 = gdivgs(gen_2, d);
    for (n = 1; n <= limt; ++n)
    {
      GEN an = gel(vecan, n);
      if (!gequal0(an))
      {
        if (m) an = gmul(an, powuu(n, m));
        S = gadd(S, gmul(an, gammamellininvrt_bitprec(K, gpow(gmulsg(n, t), d2, prec), bitprec)));
      }
    }
    return gerepileupto(ltop, S);
  }
}

GEN
lfuntheta0(GEN data, GEN t, long m/*=0*/, long prec)
{
  return lfuntheta0_bitprec(data, t, m, prec2nbits(prec));
}

/* $Theta(t)=\sum_{n\ge1}a(n)K(nt/N^(1/2))$. */

GEN
lfuntheta_bitprec(GEN data, GEN t, long m/*=0*/, long bitprec)
{
  pari_sp ltop = avma;
  GEN p1, sqN, ldata;
  long prec = nbits2prec(bitprec);
  ldata = lfun_get_ldataf(data, prec);
  sqN = gsqrt(ldata_get_conductor(ldata), prec);
  p1 = lfuntheta0_bitprec(data, gdiv(t, sqN), m, bitprec);
  if (m) p1 = gdiv(p1, gpowgs(sqN, m));
  return gerepileupto(ltop, p1);
}

GEN
lfuntheta(GEN data, GEN t, long m/*=0*/, long prec)
{
  return lfuntheta_bitprec(data, t, m, prec2nbits(prec));
}

/* Compute Th_2(t)=Th(t)-\sum_{be}R_{be}t^{-be}, which satisfies the
   simple functional equation. */

GEN
lfunthetafull_bitprec(GEN data, GEN t, long bitprec)
{
  pari_sp ltop = avma;
  GEN S, r, R, ldata;
  long prec = nbits2prec(bitprec), j, k;
  ldata = lfun_get_ldataf(data, prec);
  S = lfuntheta_bitprec(data, t, 0, bitprec);
  r = ldata_get_residue(ldata); k = ldata_get_weight(ldata);
  if (!r) return S;
  if (typ(r) != t_VEC) r = mkvec(mkvec2(stoi(k), r));
  R = lfunrtoR(ldata_get_gammavec(ldata), ldata_get_conductor(ldata), r, k, prec);
  for (j = 1; j < lg(R); ++j)
  {
    GEN rj = gel(R, j);
    S = gsub(S, gdiv(gel(rj, 2), gpow(t, gel(rj, 1), prec)));
  }
  return gerepileupto(ltop, S);
}

GEN
lfunthetafull(GEN data, GEN t, long prec)
{
  return lfunthetafull_bitprec(data, t, prec2nbits(prec));
}

/* lfuntheta for t and conj(t) simultaneously. Only called internally,
   so thetainit and bitprec are OK. */

/*
static
GEN lfunthetathetabar_bitprec(GEN ldata, GEN t, GEN thetainit, long m, long bitprec)
{
  GEN p1, p2;
  p1 = lfuntheta_bitprec(ldata, t, thetainit, m, bitprec);
  if (gequal0(gimag(t)))
    return gcopy(mkvec2(p1, p1));
  if (ldata_isreal(ldata))
    return gcopy(mkvec2(p1, gconj(p1)));
  p2 = lfuntheta_bitprec(ldata, gconj(t), thetainit, m, bitprec);
  return gcopy(mkvec2(p1, p2));
}
*/

/* lfuntheta for t=sqrt(2) and t=1/sqrt(2) simultaneously */
/* If tech is set keep the current accuracy, otherwise increase
it to perform the computation. */

GEN
lfunthetaspec_bitprec(GEN data, long bitprec)
{
  pari_sp ltop = avma;
  GEN vK, t, Vga, vecan, K, ldata, thetainit;
  GEN tv2, tv12, va, d2, v2, v12;
  long L, Lhalf, prec, n, d;
  v2 = gsqrt(gen_2, nbits2prec(bitprec)); v12 = gmul2n(v2, -1);
  data = lfunthetacheckinit(data, v12, 0, &bitprec, 1);
  ldata = gel(data, 1); thetainit = gel(data, 2);
  prec = nbits2prec(bitprec);
  Vga = ldata_get_gammavec(ldata); d = lg(Vga)-1;
  if (d == 1 || lfunisvgaell(Vga, 1))
  {
    GEN p6 = cgetg(3, t_VEC);
    gel(p6, 1) = lfuntheta_bitprec(data, v2,  0, bitprec);
    gel(p6, 2) = lfuntheta_bitprec(data, v12, 0, bitprec);
    return gerepileupto(ltop, p6);
  }
  vecan = theta_get_an(thetainit); L = lg(vecan)-1; K = theta_get_K(thetainit);
  t = ginv(gsqrt(gmul2n(ldata_get_conductor(ldata), 1), prec));
  Lhalf = L/2;
  va = cgetg(L+1, t_VECSMALL);
  for (n = 1; n <= L; n++)
    va[n] = gequal0(gel(vecan, n)) ? 0 : 1;
  for (n = 1; n <= Lhalf; n++)
    if (!gequal0(gel(vecan, n))) va[2*n] = 1;
  vK = cgetg(L+1, t_VEC); d2 = gdivgs(gen_2, d);
  for (n = 1; n <= L; ++n)
    gel(vK, n) = va[n] ? gammamellininvrt_bitprec(K, gpow(gmulsg(n, t), d2, prec), bitprec) : gen_0;
  tv2 = gen_0;
  for (n = 1; n <= Lhalf; ++n)
    tv2 = gadd(tv2, gmul(gel(vecan, n), gel(vK, 2*n)));
  tv12 = gen_0;
  for (n = 1; n <= L; ++n)
    tv12 = gadd(tv12, gmul(gel(vecan, n), gel(vK, n)));
  return gerepilecopy(ltop, mkvec2(tv2, tv12));
}

GEN
lfunthetaspec(GEN data, long prec)
{
  return lfunthetaspec_bitprec(data, prec2nbits(prec));
}

/*******************************************************************/
/* Second Part: Computation of $L$-Functions. The function lfuninit */
/* returns a 2-component vector [ldata (complete), Tech data].     */
/* In all L-function programs one can give either only an ldata    */
/* (complete or not), or this 2-component vector. maxt is the      */
/* maximum absolute imaginary part for which L(s) will be          */
/* computed, maxs the maximum absolute real part.                  */
/*******************************************************************/

static GEN
lfunparams(GEN ldata, long maxt, long maxs, long bitprec, long *ANEWD, long *AM, long *Am0, long *Asig)
{
  GEN Vga, N;
  long NEWD, sig, m0, k, k1, d, M;
  long newsig;
  double E, hd, A, Ap, logN, Ep, X1;
  Vga = ldata_get_gammavec(ldata); d = lg(Vga)-1;
  k = ldata_get_weight(ldata); N = ldata_get_conductor(ldata);
  NEWD = (long) ceil(bitprec+(PI/(4*LOG2))*d*maxt);
  E = LOG2*NEWD;
  sig = maxss(maxs, k - maxs);
  hd = d*PI*PI/(2*(E+maxdd(PI*labs(maxt)*d/2,(d*(sig-1)-1)*log(E))));
  m0 = (long)ceil(LOG2/hd); hd = LOG2/m0;
  if (Am0) *Am0 = m0;
  k1 = (double)(k - 1);
  if (!ldata_get_residue(ldata)) k1/=2.;
  A  = gtodouble(gammavec_expo(Vga));
  Ap = (A+sig+k1)/(2*PI);
  logN = log(gtodouble(N));
  Ep = (E+(sig+k1)*logN/2)/(d*PI);
  X1 = Ep+Ap*log(Ep);
  M = (long) ceil((logN/2+d*log(maxdd(X1,Ap))/2)/hd)+5;
  if (AM) *AM = M;
  newsig = sig <= (3+k)/2 ? 0 : (long) (M * hd * (sig-k/2)/1.9);
  if (Asig) *Asig = (long) ceil(newsig/LOG2);
  *ANEWD = NEWD;
  return divrs(mplog2(nbits2prec(NEWD)), m0);
}

/* How many terms does one need in Dirichlet series
for L-function computations. */

static long
lfunneed_bitprec(GEN ldata, long maxt, long maxs, long bitprec)
{
  GEN tinf, r;
  long bitprecnew, ssig;
  if (!maxt) maxt = 50;
  if (!maxs) maxs = 10;
  ldata = lfun_get_ldataf(ldata, nbits2prec(bitprec));
  r = ldata_get_residue(ldata);
  if ((r && gequal0(r)) || ldata_get_rootno(ldata))
    tinf = gsqrt(ghalf, LOWDEFAULTPREC);
  else tinf = gen_1;
  lfunparams(ldata, maxt, maxs, bitprec, &bitprecnew, NULL, NULL, &ssig);
  return lfunthetaneed_bitprec(ldata, tinf, 0, bitprecnew + ssig);
}

long
lfunneed(GEN ldata, long maxt, long maxs, long prec)
{
  return lfunneed_bitprec(ldata, maxt, maxs, prec2nbits(prec));
}

/* Treat specially the case Vga=[0,1]. data is already the result
   of a lfunthetainit call. */

static GEN
lfunspecinit(GEN data, GEN h, long M, long maxs, long bitprec)
{
  pari_sp ltop = avma;
  GEN vecc, poq, sqN, ldata = ldesc_get_ldata(data);
  double suppl;
  long m, sig, k;
  sig = maxss(1, maxss(maxs, ldata_get_weight(ldata) - maxs));
  poq = gpowers(mpexp(h), M);
  sqN = gsqrt(ldata_get_conductor(ldata), nbits2prec(bitprec));
  k = ldata_get_weight(ldata);
  suppl = (sig - (k + 1)/2.)*gtodouble(h)/LOG2;
  if (suppl < 0) suppl = 0.;
  vecc = cgetg(M + 2, t_VEC);
  for (m = 0; m <= M; ++m)
    gel(vecc, m + 1) = lfuntheta0_bitprec(data, gdiv(gel(poq, m + 1), sqN), 0, bitprec);
  return gerepileupto(ltop, vecc);
}

GEN
lfuncenterderivspec_bitprec(GEN ldesc, long j0, long bitprec)
{
  pari_sp ltop = avma;
  GEN ldata, h, poq, sqN, S, fa, mulh, gk2, Vga, gas;
  long NEWD, M, m, prec, k;
  if (!bitprec) bitprec = 128;
  prec = nbits2prec(bitprec);
  ldata = lfun_get_ldataf(ldesc, prec);
  k = ldata_get_weight(ldata);
  h = lfunparams(ldata, 1, k/2 + 1, bitprec, &NEWD, &M, NULL, NULL);
  poq = powersr(mpexp(h), M);
  sqN = gsqrt(ldata_get_conductor(ldata), prec);
  fa = odd(j0)? gneg(ldata_get_rootno(ldata)): ldata_get_rootno(ldata);
  if (gequalm1(fa)) {avma = ltop; return gen_0;}
  Vga = ldata_get_gammavec(ldata);
  ldata = lfunthetacheckinit(ldata, gen_1, 0, &NEWD, 0);
  gk2 = gdivgs(stoi(k), 2);
  gas = gmul(gpow(sqN, gk2, prec), gammaproduct(Vga, gk2, prec));
  mulh = gdiv(gmulsg(2, gpowgs(h, j0 + 1)), gas);
  S = gen_0;
  for (m = 0; m <= M; ++m)
  {
    GEN p1, p2;
    p1 = lfuntheta0_bitprec(ldata, gdiv(gel(poq, m + 1), sqN), 0, bitprec);
    if (m == 0) p1 = gdivgs(p1, 2);
    if (odd(k)) p2 = gsqrt(gpowgs(gel(poq, m + 1), k), prec);
    else p2 = gpowgs(gel(poq, m + 1), k>>1);
    S = gadd(S, gmul(gmul(powuu(m, j0), p2), p1));
  }
  return gerepileupto(ltop, gmul(mulh, S));
}

GEN
lfuncenterderivspec(GEN ldata, long j0, long prec)
{
  return lfuncenterderivspec_bitprec(ldata, j0, prec2nbits(prec));
}

GEN
lfuninit_bitprec(GEN ldata, long maxt, long maxs, long bitprec)
{
  pari_sp ltop = avma;
  GEN vecan, K, R, h, thetainit;
  GEN sqN, qk, poqk, ehk, pol, eno, tech, Vga, r, data, k2;
  GEN N, sqNd, d2d, h2d, d2, vroots, eh2d, tmp0;
  GEN r0, R0, eno0, mvec, tmp, fa, vecc = gen_0;
  GEN p1, p8, tinf;
  double hd, LL;
  long M, L, k, d, fle, flr, flspec, fl;
  long NEWD, mNEWD, ssig, prec;
  long v, i, m, m0, v0, lim1, qq, rr, l1;
  if (!maxt) maxt = 50;
  if (!maxs) maxs = 10;
  if (!bitprec) bitprec = 128;
  if (typ(ldata)==t_POL)
    return lfunzetakinit_bitprec(ldata, maxt, maxs, 0, bitprec);
  if (is_ldesc(ldata))
  {
    switch (ldesc_get_type(ldata))
    {
    case t_LDESC_INIT:
      tech = ldesc_get_tech(ldata);
      if (lfun_get_maxt(tech) >= maxt && lfun_get_maxs(tech) >= maxs)
        return ldata;
      else ldata = ldesc_get_ldata(ldata);
      break;
    case t_LDESC_ZETAK: case t_LDESC_ABELREL:
      p1 = ldesc_get_tech(ldata); fl = 1;
      for (i = 1; i < lg(p1); ++i)
      {
        tech = ldesc_get_tech(gel(p1, i));
        if (lfun_get_maxt(tech) < maxt || lfun_get_maxs(tech) < maxs)
        {
          fl = 0; break;
        }
      }
      if (fl) return gerepilecopy(ltop, ldata);
      else
      {
        p1 = lfunzetakinit_bitprec(gel(ldata, 2), maxt, maxs, itos(gel(ldata, 1)), bitprec);
        return gerepileupto(ltop, p1);
      }
    }
  }
  ldata = lfun_get_ldataf(ldata, nbits2prec(bitprec));
  maxt = labs(maxt);
  h = lfunparams(ldata, maxt, maxs, bitprec, &NEWD, &M, &m0, &ssig);
  mNEWD = NEWD + ssig;
  hd = LOG2/m0; prec = nbits2prec(NEWD);
  Vga = ldata_get_gammavec(ldata); d = lg(Vga)-1;
  r = ldata_get_residue(ldata); k = ldata_get_weight(ldata);
  N = ldata_get_conductor(ldata); eno = ldata_get_rootno(ldata);
  fle = 0; flr = 0;
  if (r) { if (gequal0(r)) flr = 1; }
  else r = gen_0;
  if (gequal0(eno)) fle = 1;
  tinf = (fle || flr) ? gsqrt(ghalf, LOWDEFAULTPREC) : gen_1;
  data = lfunthetainit_bitprec(ldata, tinf, 0, mNEWD);
  thetainit = ldesc_get_tech(data);
  R = theta_get_R(thetainit);
  L = theta_get_L(thetainit);
  flspec = 0;
  if (lfunisvgaell(Vga, 0))
  {
    vecc = lfunspecinit(data, h, M, maxs, mNEWD);
    flspec = 1;
  }
  if (fle || flr)
  {
    GEN p10;
    p10 = lfunrootres_bitprec(data, NEWD);
    r0 = gel(p10, 1); R0 = gel(p10, 2); eno0 = gel(p10, 3);
    if (fle) eno = eno0;
    if (flr) {r = r0; R = R0;}
    L = (long) ceil(L/sqrt(2));
  }
  if (flspec == 0)
  {
    long cnt = 0, neval = 0;
    pari_timer ti;
    if (DEBUGLEVEL >= 1) { cnt = 0; timer_start(&ti); }
    thetainit = ldesc_get_tech(data);
    vecan = theta_get_an(thetainit); K = theta_get_K(thetainit);
    sqN = gsqrt(N, prec);
    d2 = gdivgs(gen_2, d); sqNd = gpow(sqN, d2, prec);
    d2d = gpow(gen_2, d2, prec); h2d = gdivgs(gmulsg(2, h), d);
    if (DEBUGLEVEL >= 1)
    {
      neval = (long) ceil(L/(2*(1-exp(-hd))));
      err_printf("expected evaluations: %ld\n", neval);
    }
    LL = log(L);
    vroots = mkvroots(d, L + 1, 1, prec);
    v0 = (long)(floor(LL/LOG2));
    l1 = v0 + 1;
    mvec = cgetg(v0+2, t_MAT);
    for (i = 1; i <= l1; ++i) gel(mvec, i) = cgetg(m0+1, t_COL);
    tmp0 = gen_1; eh2d = gexp(h2d, prec);
    for (rr = 0; rr < m0; ++rr)
    {
      long qq;
      tmp = tmp0; tmp0 = gmul(tmp0, eh2d);
      for (qq = 0; qq <= v0; ++qq)
      {
        pari_sp btop = avma, av2;
        GEN tmp2 = zerovec(qq + 1);
        double tmplim;
        long n2;
        long qNEWD = NEWD + qq*ssig/v0;
        tmplim = pow(gtodouble(tmp), d/2.);
        lim1 = (floor(L/tmplim) - 1)/2; if (lim1 < 0) lim1 = 0;
        fa = mpdiv(tmp, sqNd); tmp = gmul(tmp, d2d);
        if (DEBUGLEVEL >= 1) cnt += lim1+1;
        av2 = avma;
        for (n2 = 0; n2 <= lim1; ++n2)
        {
          long l17 = qq + 1;
          long j, ind;
          GEN tmp3 = cgetg(l17+1, t_VEC);
          ind = 2*n2 + 1;
          for (j = 1; j <= l17; ++j, ind *= 2)
            gel(tmp3, j) = ind <= L ? gel(vecan, ind) : gen_0;
          if (!gequal0(tmp3))
            tmp2 = gadd(tmp2, gmul(gammamellininvrt_bitprec(K, mpmul(gel(vroots, n2 + 1), fa), qNEWD), tmp3));
          if (gc_needed(av2, 1))
          {
            if (DEBUGMEM>1) pari_warn(warnmem,"lfuninit, %ld/%ld/%ld",n2,rr,m0-1);
            tmp2 = gerepileupto(av2, tmp2);
          }
        }
        gerepileall(btop, 2, &tmp2, &tmp);
        gcoeff(mvec, rr + 1, qq + 1) = tmp2;
      }
      if (DEBUGLEVEL >= 1)
      {
        if (rr==0)
        {
          long nectime = neval*timer_delay(&ti)/L;
          err_printf("expected time: %ld ms\n", nectime);
        }
        err_printf("%ld ",cnt);
      }
    }
    if (DEBUGLEVEL >= 1) pari_printf("\n");
    vecc = cgetg(M + 2, t_VEC);
    for (m = 0; m <= M; ++m)
    {
      pari_sp btop = avma;
      GEN p20 = gen_0;
      long qp;
      qq = m/m0; rr = m%m0;
      v = (long) floor((LL-rr*hd)/LOG2);
      for (qp = qq; qp <= v; ++qp)
      {
        p20 = gadd(p20, gel(gcoeff(mvec, rr + 1, qp + 1), (qp - qq) + 1));
        if (gc_needed(btop, 1)) p20 = gerepilecopy(btop, p20);
      }
      gel(vecc, m + 1) = gerepileupto(btop, p20);
    }
  }
  qk = mpexp(gdivgs(gmulsg(k, h), 2));
  poqk = gpowers(qk, M); gel(poqk, 1) = ghalf;
  pol = cgetg(M + 3, t_POL);
  pol[1] = evalsigne(1) | evalvarn(0);
  for (m = 1; m <= M + 1; ++m)
    gel(pol, m+1) = gprec_w(gmul(gel(poqk, m), gel(vecc, m)), prec);
  pol = RgX_renormalize_lg(pol, M+3);
  ldata = shallowcopy(ldata);
  gel(ldata, 6) = eno;
  k2 = gdivgs(stoi(k), 2);
  if (ldata_get_residue(ldata))
  {
    gel(ldata, 7) = r;
    if (typ(r) != t_VEC) ehk = invr(qk);
    else
    {
      long j, lr = lg(r);
      ehk = cgetg(lr, t_VEC);
      for (j = 1; j < lr; ++j)
      {
        GEN k2be = gsub(k2, gmael(r, j, 1));
        if (gequal0(k2be)) gel(ehk, j) = gen_1;
        else gel(ehk, j) = gexp(gmul(h, k2be), prec);
      }
    }
  }
  else ehk = invr(qk);
  {
    GEN expot, w2, predata;
    expot = gdivgs(gadd(gmulsg(d, gsubgs(k2, 1)), vecsum(Vga)), 4);
    w2 = gsqrt(eno, prec);
    predata = mkcol6(k2, w2, expot, stoi(maxt), stoi(maxs), gammafactor(Vga));
    p8 = mkvec3(mkvecsmall(t_LDESC_INIT),ldata, mkvec5(h, pol, R, ehk, predata));
  }
  return gerepilecopy(ltop, p8);
}

GEN
lfuninit(GEN ldata, long maxt, long maxs, long prec)
{
  return lfuninit_bitprec(ldata, maxt, maxs, prec2nbits(prec));
}

static long
mustinit(GEN ldata, GEN s)
{
  pari_sp ltop = avma;
  GEN tech;
  long l1;
  if (!is_ldesc(ldata) || ldesc_get_type(ldata) != t_LDESC_INIT) return 1;
  tech = ldesc_get_tech(ldata);
  l1 = gcmpsg(lfun_get_maxt(tech), gabs(gimag(s), LOWDEFAULTPREC)) < 0
    || gcmpsg(lfun_get_maxs(tech), gabs(greal(s), LOWDEFAULTPREC)) < 0;
  avma = ltop;
  return l1;
}

/* If flag is odd, return Lambda(s), otherwise L(s).
   If flag & 2, do not reinitialize except if truly necessary.
   Do not use unless you know what you are doing.
   flag & 4 is for internal use. */

/* Is s a pole: if no, return 0, otherwise return residue of Lambda at s. */

static GEN
lfunpoleresidue(GEN R, long k, GEN eno, GEN s)
{
  GEN Rj, be;
  long j;
  if (typ(R) != t_VEC) R = mkvec(mkvec2(stoi(k), R));
  for (j = 1; j < lg(R); ++j)
  {
    Rj = gel(R, j); be = gel(Rj, 1);
    if (gequal(s, be)) return gel(Rj, 2);
    else
      if (gequal(s, gsubsg(k, be))) return gmul(gneg(eno), gconj(gel(Rj, 2)));
  }
  return gen_0;
}

/* Compute contribution of polar part at s when not a pole. */

static GEN
lfunsumcoth(GEN R, long k, GEN eno, GEN ehk, GEN z)
{
  GEN S, p1, p2;
  long j;
  if (typ(R) != t_VEC) { R = mkvec(mkvec2(stoi(k), R)); ehk = mkvec(ehk); }
  S = gen_0;
  for (j = 1; j < lg(R); ++j)
  {
    GEN Rbe = gmael(R, j, 2), ehkbe = gel(ehk, j);
    p1 = gadd(ghalf, ginv(gsubgs(gmul(z, ehkbe), 1)));
    S = gadd(S, gmul(Rbe, p1));
    if (!gequal1(ehkbe))
    {
      p2 = gadd(ghalf, ginv(gsubgs(gdiv(z, ehkbe), 1)));
      S = gsub(S, gmul(gmul(eno, gconj(Rbe)), p2));
    }
  }
  return S;
}

static GEN
mysercoeff(GEN x, long n)
{
  long N = n - valp(x);
  return (N < 0)? gen_0: gel(x, N+2);
}

static GEN
lfunmustinit_bitprec(GEN ldata, GEN s, long bitprec)
{
  long maxt = 2 + (long)ceil(fabs(gtodouble(gimag(s))));
  long maxs = 2 + (long)ceil(fabs(gtodouble(greal(s))));
  ldata = lfuninit_bitprec(ldata, maxt, maxs, bitprec);
  return ldata;
}

static GEN
lfunofseries_bitprec(GEN ldata, GEN s, long fl, long bitprec)
{
  pari_sp ltop = avma;
  GEN a, tmp, vder;
  long pdl, k;
  pdl = (typ(s) == t_SER) ? minss(precdl, lg(s)-2) : precdl;
  if (pdl >= 6)
    pari_warn(warner, "high degree terms possibly false");
  s = gprec_w(toser_i(s), nbits2prec(bitprec));
  a = mysercoeff(s, 0);
  vder = lfunderiv_bitprec(ldata, pdl, a, fl, bitprec);
  tmp = cgetg(pdl+3, t_POL); tmp[1] = evalvarn(0);
  for (k = 0; k <= pdl; ++k)
    gel(tmp, k + 2) = gdiv(gel(vder, k + 1), mpfact(k));
  normalizepol_lg(tmp, pdl+3);
  tmp = poleval(tmp, gsub(s, a));
  return gerepileupto(ltop, tmp);
}

GEN
lfun_bitprec(GEN ldata, GEN s, long flag/*=0*/, long bitprec)
{
  pari_sp ltop = avma;
  GEN N, eno, ldataf, tech, h, pol, R, Ra, ehk;
  GEN gas, z, S, tmp, k2, gf, res;
  long k, prec, ts = typ(s), precinit = nbits2prec(bitprec), code, musi;
  if (ts == t_POL || ts == t_SER || ts == t_RFRAC)
    return lfunofseries_bitprec(ldata, s, 2 + (flag & 1L), bitprec);
  code = is_ldesc(ldata) ? ldesc_get_type(ldata): -1;
  musi = 0;
  if (code != t_LDESC_INIT && code != t_LDESC_ZETAK && code != t_LDESC_ABELREL)
    musi = 1;
  if (!(flag & 2L))
  {
    if (code == t_LDESC_INIT && mustinit(ldata, s)) musi = 1;
    else if (code == t_LDESC_ZETAK || code == t_LDESC_ABELREL)
    {
      GEN p1 = ldesc_get_tech(ldata);
      long i;
      for (i = 1; i < lg(p1); ++i)
        if (mustinit(gel(p1, i), s)) {musi = 1; break;}
    }
  }
  if (musi)
  {
    ldata = lfunmustinit_bitprec(ldata, s, bitprec);
    code = is_ldesc(ldata) ? ldesc_get_type(ldata): -1;
  }
  if (code == t_LDESC_ZETAK || code == t_LDESC_ABELREL)
  {
    GEN p1 = gen_1, p2 = ldesc_get_tech(ldata);
    long i;
    for (i = 1; i < lg(p2); ++i)
      p1 = gmul(p1, lfun_bitprec(gel(p2, i), s, flag, bitprec));
    if (gequal0(gimag(s)) || gequal0(gimag(p1))) p1 = greal(p1);
    return gerepileupto(ltop, p1);
  }
  ldataf = ldesc_get_ldata(ldata);
  k =  ldata_get_weight(ldataf);
  N = ldata_get_conductor(ldataf);
  eno = ldata_get_rootno(ldataf);
  tech = ldesc_get_tech(ldata);
  h = lfun_get_step(tech); prec = gprecision(h);
  pol = lfun_get_pol(tech);
  R = gprec_w(lfun_get_Residue(tech), prec);
  ehk = lfun_get_ehk(tech);
  gf = gel(lfun_get_predata(tech), 6);
  k2 = gdivgs(stoi(k), 2);
  s = gprec_w(s, prec);
  z = gexp(gmul(h, gsub(s, k2)), prec);
  if (gequal(greal(s), k2))
  {
    tmp = poleval(pol, z);
    S = gmul(h, gadd(tmp, gmul(eno, gconj(tmp))));
  }
  else
  {
    GEN zi = gconj(ginv(z));
    S = gmul(h, gadd(poleval(pol, z), gmul(eno, gconj(poleval(pol, zi)))));
  }
  if (ldata_get_residue(ldataf))
  {
    Ra = lfunpoleresidue(R, k, eno, s);
    if (gequal0(Ra)) S = gadd(S, gmul(h, lfunsumcoth(R, k, eno, ehk, z)));
    else
    {
      if (gequal0(s) && (flag & 4L))
      {
        if (typ(R) == t_VEC)
          pari_err(e_MISC, "flag >= 4 and poles not at k not yet implemented");
        S = gadd(S, gmul(gmul(h, R), gadd(ginv(gsubgs(gmul(ehk, z), 1)), ghalf)));
        return gerepileupto(ltop, S);
      }
      S = scalarser(Ra, 0, 1);
      setvalp(S, -1);
    }
  }
  if (flag&1L)
  {
    if (typ(S) == t_VEC && is_infinity(gel(S,1))) {avma = ltop; return mkoo();}
    else return gerepilecopy(ltop, gprec_w(S, precinit));
  }
  gas = gammafactproduct(gf, s, prec);
  res = gdiv(S, gmul(gpow(N, gdivgs(s, 2), prec), gas));
  if (typ(res)==t_SER)
  {
    if (valp(res) < 0) { avma = ltop; return mkoo(); }
    if (valp(res) > 0) { avma = ltop; return gen_0; }
    res = gel(res, 2);
  }
  return gerepileupto(ltop, gprec_w(res, precinit));
}

GEN
lfun(GEN ldata, GEN s, long flag/*=0*/, long prec)
{
  return lfun_bitprec(ldata, s, flag, prec2nbits(prec));
}

GEN
lfungeneric(long weight, GEN vga, GEN N, GEN an, GEN rootno, GEN poles, long selfdual)
{
  GEN r = cgetg(poles? 8: 7, t_VEC);
  gel(r, 1) = mkvec2(mkvecsmall(t_LFUN_GENERIC), gcopy(an));
  gel(r, 2) = selfdual ? gen_1: gen_0;
  gel(r, 3) = gcopy(vga);
  gel(r, 4) = stoi(weight);
  gel(r, 5) = gcopy(N);
  gel(r, 6) = rootno ? gcopy(rootno): gen_0;
  if (poles)
    gel(r, 7) = gcopy(poles);
  return r;
}

GEN
lfunldatatogeneric(GEN ldata)
{
  if (typ(ldata) != t_VEC || (lg(ldata) != 7 && lg(ldata) != 8) || lg(ldata_get_an(ldata)) == 3)
    return ldata;
  return lfungeneric(itos(ldata_get_w(ldata)), ldata_get_gammavec(ldata), ldata_get_conductor(ldata), ldata_get_an(ldata), ldata_get_rootno(ldata), ldata_get_residue(ldata), ldata_get_selfdual(ldata));
}

/* Derivatives */

/* Compute the j0-th derivative at s of a product of functions.
   vfun contains the vector of the derivatives of order j at s for
   0 <= j <= j0 of all the functions. If fl is set, all derivatives
   of order <= j0. */

GEN
derivmult(GEN vfun, long j0, GEN s, long fl)
{
  pari_sp ltop = avma;
  GEN S, vres = gen_0, vend, resrec;
  long lv = lg(vfun), j, j1;
  if (fl) vres = cgetg(j0 + 2, t_VEC);
  if (lv == 1)
  {
    if (fl)
    {
      gel(vres, 1) = gen_1;
      for (j = 1; j <= j0; ++j) gel(vres, j + 1) = gen_0;
      return vres;
    }
    else
      return j0 == 0 ? gen_1 : gen_0;
  }
  setlg(vfun, lv - 1);
  resrec = derivmult(vfun, j0, s, 1);
  setlg(vfun, lv);
  vend = gel(vfun, lv - 1);
  if (fl)
  {
    for (j = 0; j <= j0; ++j)
    {
      S = gen_0;
      for (j1 = 0; j1 <= j; ++j1)
        S = gadd(S, gmul(binomialuu(j, j1), gmul(gel(vend, j1 + 1), gel(resrec, j - j1 + 1))));
      gel(vres, j + 1) = S;
    }
    return gerepilecopy(ltop, vres);
  }
  S = gen_0;
  for (j1 = 0; j1 <= j0; ++j1)
    S = gadd(S, gmul(binomialuu(j0, j1), gmul(gel(vend, j1 + 1), gel(resrec, j0 - j1 + 1))));
  return gerepileupto(ltop, S);
}

/* $L^{(j_0)}(s) and $\Lambda^{(j_0)}(s)$.
   If flag & 1, compute the derivatives $\Lambda^{(j)}(s)$,
   otherwise of $L(s)$.
   If flag & 2, compute the vector of derivatives for $0\le j\le j_0$,
   otherwise only the $j_0$-th derivative.
   If flag & 4, and s = 0 compute the derivatives of
   $\Lambda(s)+eno*conj(R)/s$; technical and the other flags ignored. */

static GEN lfunderiv_intern_bitprec(GEN ldata, long j0, GEN s, long flag, long bitprec);

GEN
lfunderiv_bitprec(GEN ldata, long j0, GEN s, long flag, long bitprec)
{
  pari_sp ltop = avma;
  GEN eno, ehk, ldataf, tech, h, pol, R, z, zi, S, T = NULL, vres;
  long j, k, l4 = 0;
  long prec = nbits2prec(bitprec);
  if (is_ldesc(ldata))
  {
    long ldd = ldesc_get_type(ldata);
    if (ldd == t_LDESC_ZETAK || ldd == t_LDESC_ABELREL)
    {
      if ((flag & 4L) && gequal0(s))
        pari_err(e_MISC,"derivatives for zetak with flag & 4 not yet implemented");
      ldata = ldesc_get_tech(ldata);
      l4 = lg(ldata);
      S = cgetg(l4, t_VEC);
      for (j = 1; j < l4; ++j)
        gel(S, j) = lfunderiv_bitprec(gel(ldata, j), j0, s, flag | 2L, bitprec);
      S = derivmult(S, j0, s, flag >> 1);
      if (gequal0(gimag(s)) || gequal0(gimag(S))) S = greal(S);
      return gerepileupto(ltop, S);
    }
  }
  s = gprec_w(s, prec);
  if (!(flag & 1L) && !(flag & 4L))
    return lfunderiv_intern_bitprec(ldata, j0, s, flag >> 1, bitprec);
  if (mustinit(ldata, s))
  {
    ldata = lfunmustinit_bitprec(ldata, s, bitprec);
    return gerepileupto(ltop, lfunderiv_bitprec(ldata, j0, s, flag, bitprec));
  }
  if (j0 == 0)
  {
    long l5 = (flag & 4L) ? 5 : 1;
    S = lfun_bitprec(ldata, s, l5, bitprec);
    if (flag & 2L) return gerepilecopy(ltop, mkvec(S));
    else return gerepileupto(ltop, S);
  }
  ldataf = ldesc_get_ldata(ldata);
  tech = ldesc_get_tech(ldata);
  k =  ldata_get_weight(ldataf);
  eno = ldata_get_rootno(ldataf);
  h = lfun_get_step(tech);
  pol = lfun_get_pol(tech);
  R = lfun_get_Residue(tech);
  ehk = lfun_get_ehk(tech);
  if (!gequal0(R))
  {
    if (gequal(s, stoi(k)) || (gequal0(s) && (flag & 4L)==0))
    {
      avma = ltop;
      if (flag & 2L)
        retconst_vec(j0+1, mkoo());
      else
        return mkoo();
    }
    if (!gequal0(s))
      pol = gadd(pol, gadd(gdiv(R, gsubgs(gmul(ehk, pol_x(0)), 1)), ghalf));
  }
  z = gexp(gmul(h, gsub(s, gdivgs(stoi(k), 2))), prec);
  zi = ginv(z);
  if (!gequal0(R) && gequal0(s))
  {
    GEN hx = gmul(h, pol_x(0));
    GEN p1 = gmul(gmul(h, R), gadd(ginv(gsubgs(gmul(gsqr(ehk), gexp(RgX_to_ser(hx, j0 + 4), prec)), 1)), ghalf));
    GEN p2 = gmul(gmul(h, eno), gconj(R));
    GEN p3 = gexp(RgX_to_ser(gneg(pol_x(0)), j0 + 5), prec);
    GEN p4 = gadd(gadd(ginv(gsubgs(p3, 1)), ghalf), ginv(pol_x(0)));
    T = gadd(p1, gmul(p2, gsubst(p4, 0, hx)));
  }
  if (!(flag & 2L))
  {
    for (j = 1; j <= j0; ++j)
      pol = gmul(pol_x(0), deriv(pol,-1));
    S = gmul(gpowgs(h, j0 + 1), gadd(poleval(pol, z),
             gmul(odd(j0) ? gneg(eno): eno,gconj(poleval(pol, gconj(zi))))));
    if (T)
    {
      GEN p10 = gadd(S, gmul(mysercoeff(T, j0), mpfact(j0)));
      return gerepileupto(ltop, p10);
    }
    else
      return gerepileupto(ltop, S);
  }
  l4 = (flag & 4L) ? 5 : 1;
  vres = cgetg(j0+2, t_VEC);
  gel(vres, 1) = lfun_bitprec(ldata, s, l4, bitprec);
  for (j = 1; j <= j0; ++j)
  {
    pol = gmul(pol_x(0), deriv(pol,-1));
    gel(vres, j+1) = gmul(gpowgs(h, j+1), gadd(poleval(pol, z),
                     gmul(odd(j)? gneg(eno):eno, gconj(poleval(pol, gconj(zi))))));
    if (T)
      gel(vres, j+1) = gadd(gel(vres, j+1), gmul(mysercoeff(T, j), mpfact(j)));
  }
  return gerepilecopy(ltop, vres);
}

GEN
lfunderiv(GEN ldata, long j0, GEN s, long flag, long prec)
{
  return lfunderiv_bitprec(ldata, j0, s, flag, prec2nbits(prec));
}

/* derivatives of f(s) = 1/(N^{s/2}\ga(s)),
returns f^{(j)}(s) for 0<=j<=k. */

static GEN
invgader(GEN Vga, GEN N, GEN s, long k, long prec)          /* vec */
{
  pari_sp ltop = avma;
  long d = lg(Vga)-1;
  GEN LQ, tmp;
  long j;
  GEN p2, p4;
  LQ = gdivgs(glog(gdiv(N, gpowgs(mppi(prec), d)), prec), 2);
  p2 = gen_1;
  for (j = 1; j <= d; ++j)
  {
    GEN polj = deg1pol_shallow(ghalf, gdivgs(gadd(s, gel(Vga, j)), 2), 0);
    p2 = gmul(p2, ggamma(RgX_to_ser(polj, k+3), prec));
  }
  tmp = gdiv(gmul(gmul(gpow(mppi(prec), gdivgs(vecsum(Vga), 2), prec), gexp(gmul(gneg(s), LQ), prec)), gexp(RgX_to_ser(deg1pol_shallow(gneg(LQ), gen_0, 0), k + 3), prec)), p2);
  p4 = cgetg(k+2, t_VEC);
  for (j = 1; j <= k+1; ++j)
    gel(p4, j) = gmul(mpfact(j - 1), mysercoeff(tmp, j - 1));
  return gerepilecopy(ltop, p4);
}

/* $L^{(j_0)}(s)$. If flag is set, compute the vector
of $L^{(j)}(s)$ for $0\le j\le j_0$. */

static GEN
lfunderiv_intern_bitprec(GEN ldata, long j0, GEN s, long flag, long bitprec)
{
  pari_sp ltop = avma;
  GEN S, ldataf, Vga, N, tmp1, tmp2, vres, enR;
  long k, j, j1;
  long prec = nbits2prec(bitprec);
  if (j0 == 0)
  {
    S = lfun_bitprec(ldata, s, 0, bitprec);
    if (!odd(flag)) return S;
    else
      return gerepilecopy(ltop, mkvec(S));
  }
  if (!is_ldesc(ldata) || ldesc_get_type(ldata) != t_LDESC_INIT)
    ldata = lfunmustinit_bitprec(ldata, s, bitprec);
  ldataf = ldesc_get_ldata(ldata);
  Vga = ldata_get_gammavec(ldataf);
  k =  ldata_get_weight(ldataf);
  N = ldata_get_conductor(ldataf);
  tmp1 = lfunderiv_bitprec(ldata, j0, s, 7, bitprec);
  tmp2 = invgader(Vga, N, s, j0 + 1, prec);
  enR = gen_0;
  if (lg(ldataf) > 7)
  {
    if (gequalgs(s, k))
    {
      if (odd(flag))
      {
        GEN p9;
        p9 = cgetg(j0+2, t_VEC);
          for (j = 1; j <= j0+1; ++j)
            gel(p9, j) = mkoo();
          return gerepileupto(ltop, p9);
      }
      else {avma = ltop; return mkoo();}
    }
    if (gequal0(s))
      enR = gmul(gneg(ldata_get_rootno(ldataf)),
                 gconj(lfun_get_Residue(ldesc_get_tech(ldata))));
  }
  if (!odd(flag))
  {
    S = gen_0;
    for (j = 0; j <= j0; ++j)
      S = gadd(S, gmul(gmul(binomialuu(j0, j), gel(tmp1, j0 - j + 1)), gel(tmp2, j + 1)));
    if (!gequal0(enR))
      S = gadd(S, gdivgs(gmul(enR, gel(tmp2, j0 + 2)), j0 + 1));
    return gerepileupto(ltop, S);
  }
  vres = cgetg(j0+2, t_VEC);
  for (j1 = 0; j1 <= j0; ++j1)
  {
    GEN p9;
    p9 = gen_0;
    for (j = 0; j <= j1; ++j)
      p9 = gadd(p9, gmul(gmul(binomialuu(j1, j), gel(tmp1, j1 - j + 1)), gel(tmp2, j + 1)));
    gel(vres, j1+1) = p9;
    if (!gequal0(enR))
      gel(vres, j1+1) = gadd(gel(vres, j1+1), gdivgs(gmul(enR, gel(tmp2, j1 + 2)), j1 + 1));
  }
  return gerepilecopy(ltop, vres);
}

/* Assume L^{(j)}(k/2)=0 for j<j_0 with (-1)^{j_0}=\eps.
Computes L^{(j_0)}(k/2). */

GEN
lfuncenterderiv_bitprec(GEN ldata, long j0, long bitprec)
{
  pari_sp ltop = avma;
  GEN Vga, N, eno, ldataf, tech, h, pol, R, gas, S, ehk, tmp, gk;
  long j, k;
  long prec = nbits2prec(bitprec);
  if (is_ldesc(ldata) && ldesc_get_type(ldata) == t_LDESC_ZETAK)
    return lfunderiv_bitprec(ldata, j0, ghalf, 0, bitprec);
  if (!is_ldesc(ldata) || ldesc_get_type(ldata)!=t_LDESC_INIT)
  {
    GEN ldataf = lfun_get_ldataf(ldata, prec);
    if (lfunisvgaell(ldata_get_gammavec(ldataf), 0)
        && !ldata_get_residue(ldataf) && ldata_isreal(ldataf))
      return lfuncenterderivspec_bitprec(ldata, j0, bitprec);
    else
      ldata = lfuninit_bitprec(ldata, 0, (1 + ldata_get_weight(ldata))/2, bitprec);
  }
  ldataf = ldesc_get_ldata(ldata); tech = ldesc_get_tech(ldata);
  k = ldata_get_weight(ldataf); gk = stoi(k);
  if (j0 == 0)
  {
    GEN p3 = lfun_bitprec(ldata, gdivgs(gk, 2), 0, bitprec);
    return gerepileupto(ltop, p3);
  }
  Vga = ldata_get_gammavec(ldataf);
  N = ldata_get_conductor(ldataf);
  eno = ldata_get_rootno(ldataf);
  h = lfun_get_step(tech);
  pol = lfun_get_pol(tech);
  R = lfun_get_Residue(tech);
  ehk = lfun_get_ehk(tech);
  if (ldata_isreal(ldataf) && !(odd(j0)? gequalm1(eno): gequal1(eno)))
  {
    avma = ltop;
    return gen_0;
  }
  if (!gequal0(R))
    pol = gadd(pol, gdiv(R, gsubgs(gmul(ehk, pol_x(0)), 1)));
  for (j = 1; j <= j0; ++j)
    pol = gmul(pol_x(0), deriv(pol,-1));
  tmp = poleval(pol, gen_1);
  S = gmul(gpowgs(h, j0 + 1), gadd(tmp, gmul(odd(j0)? gneg(eno): eno, gconj(tmp))));
  gas = gammaproduct(Vga, gdivgs(gk, 2), prec);
  S = gdiv(S, gmul(gpow(N, gdivgs(gk, 4), prec), gas));
  return gerepileupto(ltop, S);
}

GEN
lfuncenterderiv(GEN ldata, long j0, long prec)
{
  return lfuncenterderiv_bitprec(ldata, j0, prec2nbits(prec));
}

GEN
lfunhardy_bitprec(GEN ldata, GEN t, long bitprec)
{
  pari_sp ltop = avma;
  GEN p1, ldataf;
  long d, maxt;
  long prec = nbits2prec(bitprec);
  maxt = labs((long)ceil(gtodouble(greal(t))));
  ldataf = lfun_get_ldataf(ldata, prec);
  if (!is_ldesc(ldata) || ldesc_get_type(ldata) != t_LDESC_INIT)
    ldata = lfuninit_bitprec(ldata, maxt, 2 + ldata_get_weight(ldataf)/2, bitprec);
  if (!is_ldesc(ldata) || ldesc_get_type(ldata) != t_LDESC_ZETAK)
  {
    GEN tech, predata, w2, k2, expot;
    ldataf = ldesc_get_ldata(ldata);
    tech = ldesc_get_tech(ldata);
    predata = lfun_get_predata(tech);
    if (maxt > lfun_get_maxt(tech))
      pari_warn(warner,"lfunhardy to larger height than initialization");
    k2 = gel(predata, 1);
    w2 = gel(predata, 2);
    expot = gel(predata, 3);
    d = ldata_get_degree(ldataf);
    p1 = gmul(w2, lfun_bitprec(ldata, mkcomplex(k2, t), 3, bitprec));
    p1 = gmul(gexp(gmulsg(d, gdivgs(gmul(t, gatan(gdiv(t, k2), prec)), 2)), prec), greal(p1));
    p1 = gdiv(p1, gpow(gadd(gsqr(t), gsqr(k2)), expot, prec));
  }
  else
  {
    GEN all = ldesc_get_tech(ldata);
    long i;
    d = lg(all) - 1;
    p1 = gen_1;
    for (i = 1; i <= d; ++i)
      p1 = gmul(p1, lfunhardy_bitprec(gel(all, i), t, bitprec));
  }
  return gerepileupto(ltop, p1);
}

GEN
lfunhardy(GEN ldata, GEN s, long prec)
{
  return lfunhardy_bitprec(ldata, s, prec2nbits(prec));
}

/* Check whether the coefficients, conductor, weight, and residues are
   compatible with the functional equation. Note that the residues must
   be given, otherwise this does not make sense. Different from lfunrootres.
   If fl is set, do not take absolute value. */

GEN
lfuncheckfeq_bitprec(GEN data, long fl, long bitprec)
{
  pari_sp ltop = avma;
  GEN ldata, r, t0, t0i, S0, S0i, q;
  long prec = nbits2prec(bitprec), k, sd;
  ldata = lfun_get_ldataf(data, prec);
  r = ldata_get_residue(ldata); k = ldata_get_weight(ldata);
  sd = ldata_get_selfdual(ldata);
  if (r && (typ(r) != t_VEC)) r = mkvec(mkvec2(stoi(k), gcopy(r)));
  if (r)
  {
    long j;
    for (j = 1; j < lg(r); ++j)
      if (gequal0(gmael(r, j, 2)))
        pari_err(e_MISC, "must know all residues in lfuncheckfeq");
  }
  t0 = gadd(gdivgs(mppi(prec), 3), gdivgs(gen_I(), 7)); t0i = ginv(t0);
  data = lfunthetacheckinit(data, gabs(t0i, prec), 0, &bitprec, 0);
  if(sd)
    S0 = gconj(lfunthetafull_bitprec(data, gconj(t0), bitprec));
  else
    S0 = lfunthetafull_bitprec(data, t0, bitprec);
  S0i = lfunthetafull_bitprec(data, t0i, bitprec);
  q = gdiv(S0i, gmul(gconj(S0), gpowgs(t0, k)));
  if (!fl) q = gabs(q, prec);
  return gerepileupto(ltop, q);
}

GEN
lfuncheckfeq(GEN data, long fl,long prec)
{
  return lfuncheckfeq_bitprec(data, fl, prec2nbits(prec));
}
