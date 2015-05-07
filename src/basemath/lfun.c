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

/*******************************************************************/
/*       First part: computations only involving $\Th(t)$.        */
/*******************************************************************/

/* An L-function can be given in one of the following ways:
(1) As a 6 or 7-component vector [an,sd,Vga,mw,N,rootno,residues]
(where residues is optional). Note that the order and/or number may change,
so the components must be accessed through the accessors below.
See the manual for explanation of the components. Such a vector will usually
be denoted by ldef or ldeff. Since the order may change, such an L-function
data should be created using the lfuncreate function.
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

/* Warning: van is the output of ldata_get_an */
GEN
ldata_vecan(GEN van, long L, long prec)
{
  GEN an = gel(van, 2);
  if (DEBUGLEVEL >= 1)
    err_printf("Lfun: computing %ld coeffs to prec %ld.\n", L, prec);
  switch (mael(van,1,1))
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
    case t_LFUN_DIV: return vecan_div(an, L, prec);
    default: pari_err_TYPE("ldata_vecan", van);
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

GEN
lfun_get_k2(GEN tech) { return gmael(tech, 5, 1);}

GEN
lfun_get_w2(GEN tech) { return gmael(tech, 5, 2);}

GEN
lfun_get_expot(GEN tech) { return gmael(tech, 5, 3);}

GEN
lfun_get_factgammavec(GEN tech) { return gmael(tech, 5, 4); }

long
lfun_get_maxs(GEN tech) { return mael3(tech, 5, 5, 1); }

long
lfun_get_maxt(GEN tech) { return mael3(tech, 5, 5, 2); }

long
lfun_get_der(GEN tech)  { return mael3(tech, 5, 5, 3); }

long
lfun_get_bitprec(GEN tech)  { return mael3(tech, 5, 5, 4); }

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

/* return -itos(s) >= 0 if s is (approximately) equal to a non-positive
 * integer, and -1 otherwise */
static long
isnegint(GEN s)
{
  GEN r = ground(real_i(s));
  if (signe(r) <= 0 && gequal(s, r)) return -itos(r);
  return -1;
}

/* pi^(-s/2) Gamma(s/2) */
static GEN
gamma_R(GEN s, long prec)
{
  GEN s2 = gdivgs(s, 2), pi = mppi(prec);
  long ms = isnegint(s2);
  if (ms >= 0)
  {
    GEN pr = gmul(powru(pi, ms), gdivsg(odd(ms)? -2: 2, mpfact(ms)));
    GEN S = scalarser(pr, 0, 1);
    setvalp(S,-1); return S;
  }
  return gdiv(ggamma(s2,prec), gpow(pi,s2,prec));
}

/* gamma_R(s)gamma_R(s+1) = 2 (2pi)^(-s) Gamma(s) */
static GEN
gamma_C(GEN s, long prec)
{
  GEN pi2 = Pi2n(1,prec);
  long ms = isnegint(s);
  if (ms >= 0)
  {
    GEN pr = gmul(powrs(pi2, ms), gdivsg(odd(ms)? -2: 2, mpfact(ms)));
    GEN S = scalarser(pr, 0, 1);
    setvalp(S,-1); return S;
  }
  return gmul2n(gdiv(ggamma(s,prec), gpow(pi2,s,prec)), 1);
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
  GEN pol = pol_1(0), pi = gen_0, R = cgetg(d+1,t_VEC);
  GEN P, F, FR, FC, E, ER, EC;
  for (i = 1; i <= d; ++i)
  {
    GEN a = gel(Vga,i), qr = gdiventres(real_i(a), gen_2);
    long q = itos(gel(qr,1));
    gel(R, i) = gadd(gel(qr,2), imag_i(a));
    if (q)
    {
      pol = gmul(pol, gammafrac(gel(R,i), q));
      pi  = addis(pi, q);
    }
  }
  gen_sort_inplace(R, (void*)cmp_universal, cmp_nodata, &P);
  F = cgetg(d+1, t_VEC); E = cgetg(d+1, t_VECSMALL);
  for (i = 1, m = 0; i <= d;)
  {
    long k;
    GEN u = gel(R, i);
    for(k = i + 1; k <= d; ++k)
      if (cmp_universal(gel(R, k), u)) break;
    m++;
    E[m] = k - i;
    gel(F, m) = u;
    i = k;
  }
  setlg(F, m+1); setlg(E, m+1);
  R = cgetg(m+1, t_VEC);
  for (i = 1; i <= m; i++)
  {
    GEN qr = gdiventres(gel(F,i), gen_1);
    gel(R, i) = mkvec2(gel(qr,2), stoi(E[i]));
  }
  gen_sort_inplace(R, (void*)cmp_universal, cmp_nodata, &P);
  FR = cgetg(m+1, t_VEC); ER = cgetg(m+1, t_VECSMALL);
  FC = cgetg(m+1, t_VEC); EC = cgetg(m+1, t_VECSMALL);
  for (i = 1, dr = 1, dc = 1; i <= m;)
  {
    if (i==m || cmp_universal(gel(R,i), gel(R,i+1)))
    {
      gel(FR, dr) = gel(F, P[i]);
      ER[dr] = E[P[i]];
      dr++; i++;
    } else
    {
      if (gequal(gaddgs(gmael(R,i,1), 1), gmael(R,i+1,1)))
        gel(FC, dc) = gel(F, P[i+1]);
      else
        gel(FC, dc) = gel(F, P[i]);
      EC[dc] = E[P[i]];
      dc++; i+=2;
    }
  }
  setlg(FR, dr); setlg(ER, dr);
  setlg(FC, dc); setlg(EC, dc);
  return gerepilecopy(av, mkvec4(pol, pi, mkvec2(FR,ER), mkvec2(FC,EC)));
}

/*
To test:
GR(s)=Pi^-(s/2)*gamma(s/2);
GC(s)=2*(2*Pi)^-s*gamma(s)
gam_direct(F,s)=prod(i=1,#F,GR(s+F[i]))
gam_fact(F,s)=my([P,p,R,C]=gammafactor(F));subst(P,x,s)*Pi^-p*prod(i=1,#R[1],GR(s+R[1][i])^R[2][i])*prod(i=1,#C[1],GC(s+C[1][i])^C[2][i])
*/

static GEN
polgammaeval(GEN F, GEN s)
{
  GEN r = poleval(F, s);
  if (typ(s)!=t_SER && gequal0(r))
  {
    long e = gvaluation(F, deg1pol(gen_1, gneg(s), varn(F)));
    r = poleval(F, RgX_to_ser(deg1pol(gen_1, s, 0), e+3));
  }
  return r;
}

static GEN
fracgammaeval(GEN F, GEN s)
{
  if (typ(F)==t_POL)
    return polgammaeval(F, s);
  else if (typ(F)==t_RFRAC)
    return gdiv(polgammaeval(gel(F,1), s), polgammaeval(gel(F,2), s));
  return F;
}
GEN
gammafactproduct(GEN F, GEN s, long prec)
{
  pari_sp av = avma;
  GEN P = fracgammaeval(gel(F,1), s);
  GEN p = gpow(mppi(prec),gneg(gel(F,2)), prec), z = gmul(P, p);
  GEN R = gel(F,3), Rw = gel(R,1), Re=gel(R,2);
  GEN C = gel(F,4), Cw = gel(C,1), Ce=gel(C,2);
  long i, lR = lg(Rw), lC = lg(Cw);
  for (i=1; i< lR; i++)
    z = gmul(z, gpowgs(gamma_R(gadd(s,gel(Rw, i)), prec), Re[i]));
  for (i=1; i< lC; i++)
    z = gmul(z, gpowgs(gamma_C(gadd(s,gel(Cw, i)), prec), Ce[i]));
  return gerepileupto(av, z);
}

/* Exponent of t in asymptotic expansion. */
static double
gammavec_expo(GEN Vga)
{
  long d = lg(Vga)-1;
  return gtodouble(gaddsg(1 - d, vecsum(Vga))) / d;
}

/* Initialization for all Theta and L function computations (m-th derivative)
 * Because of the functional equation usually t >= 1, but works
 * for t < 1; tinf is the minimal value of t used.
 * m = 0 by default, used when computing mth derivative. */
static long
lfunthetaneed_bitprec(GEN data, GEN tinf, long m, long bitprec)
{
  pari_sp av = avma;
  double A, E, dN, suppl, dtinf;
  GEN ldata = lfunmisc_to_ldata(data, nbits2prec(bitprec));
  GEN Vga = ldata_get_gammavec(ldata);
  long d = lg(Vga)-1;
  long k = ldata_get_weight(ldata);
  GEN N = ldata_get_conductor(ldata);
  if (gequal0(N)) pari_err_TYPE("lfunthetaneed [missing conductor]", ldata);
  dN = gtodouble(N);
  suppl = m + (lg(ldata) == 7 ? ((double)(k-1))/2.: k-1);
  A = gammavec_expo(Vga) + suppl;
  E = ( LOG2*bitprec + suppl*log(dN)/2 ) / (d*M_PI);
  dtinf = tinf? gtodouble(real_i(tinf)): 1;
  avma = av;
  return (long)(pow(E + (A/(2*M_PI))*log(E), d/2.) * sqrt(dN)/dtinf) + 5;
}
long
lfunthetaneed(GEN ldata, GEN tinf, long m, long prec)
{ return lfunthetaneed_bitprec(ldata, tinf, m, prec2nbits(prec)); }

/* Poles of an L-function can be represented in the following ways:
 * 1) Nothing (ldata has only 6 components, ldata_get_residue = NULL).
 * 2) a complex number (single pole at s = k with given residue, unknown if 0).
 * 3) A vector (possibly empty) of 2-component vectors [a, ra], where a is the
 * pole (ASSUMED simple), ra its residue. Residue of L (resp. Lambda) is
 * denoted 'r' (resp. R); conversion between the two keeps the type as above. */

/* Avoid having poles s and k-s simultaneously. */
static int
polecheck(GEN z, long k)
{
  long fl = gcmpgs(gmul2n(real_i(z), 1), k);
  return fl < 0 ? 0: fl > 0 ? 1: gsigne(imag_i(z)) >= 0;
}

static GEN
rtoR(GEN a, GEN r, GEN FVga, GEN N, long prec)
{
  GEN Na;
  if (gequal0(r)) return gen_0;
  Na = gpow(N, gdivgs(a,2), prec);
  return gmul(gmul(r, Na), gammafactproduct(FVga,a,prec));
}
/* Compute R's from r's (r = residue of L(s), R of Lambda(s)). */
GEN
lfunrtoR(GEN FVga, GEN N, GEN r, long k, long prec)
{
  pari_sp av = avma;
  GEN R;
  long lr, j;
  if (!r) return gen_0;
  if (typ(r) != t_VEC) return gerepileupto(av, rtoR(stoi(k), r, FVga,N,prec));
  lr = lg(r); R = cgetg(lr, t_VEC);
  for (j = 1; j < lr; ++j)
  {
    GEN rj = gel(r,j), a, ra;
    if (typ(rj)!=t_VEC || lg(rj)!=3)
      pari_err_TYPE("lfunrtoR [incorrect pole]", rj);
    a = gel(rj,1);
    ra= gel(rj,2);
    if (!polecheck(a,k))
      pari_err(e_MISC, "Give only poles s with Re(s) > k/2 or Re(s) = k/2 and Im(s) >= 0");
    gel(R,j) = mkvec2(a, rtoR(a, ra, FVga,N,prec));
  }
  return gerepilecopy(av, R);
}

static GEN
Rtor(GEN a, GEN R, GEN FVga, GEN N, long prec)
{
  GEN Na = gpow(N, gdivgs(a,2), prec);
  return gdiv(R, gmul(Na, gammafactproduct(FVga, a, prec)));
}
/* Compute r's from R's. */
GEN
lfunRtor(GEN FVga, GEN N, GEN R, long k, long prec)
{
  pari_sp av = avma;
  GEN r;
  long lr, j;
  if (typ(R) != t_VEC) return gerepileupto(av, Rtor(stoi(k), R, FVga,N,prec));
  lr = lg(R); r = cgetg(lr, t_VEC);
  for (j = 1; j < lr; ++j)
  {
    GEN Rj = gel(R, j), a, Ra;
    if (typ(Rj)!=t_VEC || lg(Rj)!=3)
      pari_err_TYPE("lfunRtor [incorrect pole]", Rj);
    a = gel(Rj, 1);
    Ra= gel(Rj, 2);
    if (!polecheck(a,k) && !gequalgs(gmul2n(a,1), k)) continue;
    gel(r, j) = mkvec2(a, Rtor(a, Ra, FVga,N,prec));
  }
  return gerepilecopy(av, r);
}

static GEN
lfunthetainit_bitprec(GEN ldata, GEN tinf, long m, long bitprec)
{
  long k, L, prec = nbits2prec(bitprec);
  GEN ret, Vga, FVga, R, K, N, vecan;
  pari_sp av = avma;
  if (!tinf || gcmp(gabs(tinf, prec), gen_1) > 0) tinf = gen_1;
  avma = av;
  ret = cgetg(4, t_VEC);
  gel(ret, 1) = mkvecsmall(t_LDESC_THETA);
  ldata = lfunmisc_to_ldata(ldata, nbits2prec(bitprec));
  gel(ret, 2) = ldata;
  L = lfunthetaneed_bitprec(ldata, tinf, m, bitprec);
  vecan = ldata_vecan(ldata_get_an(ldata), L, prec);
  Vga = ldata_get_gammavec(ldata);
  FVga = gammafactor(Vga);
  K = gammamellininvinit_bitprec(Vga, m, bitprec);
  k = ldata_get_weight(ldata);
  N = ldata_get_conductor(ldata);
  R = lfunrtoR(FVga, N, ldata_get_residue(ldata), k, prec);
  gel(ret, 3) = mkvecn(7, vecan, K, R, stoi(bitprec), stoi(m), gcopy(tinf), gsqrt(N, prec));
  return ret;
}
GEN
lfunthetainit(GEN ldata, GEN tinf/*=1*/, long m/*=0*/, long prec)
{ return lfunthetainit_bitprec(ldata, tinf, m, prec2nbits(prec)); }

enum { t_LFUNMISC_POL, t_LFUNMISC_CHI, t_LFUNMISC_CHIGEN,
       t_LFUNMISC_ELLINIT, t_LFUNMISC_ETAQUO };
/* Crude test for type of object:
-- ldata (6 or 7 component) : t_LFUN_GENERIC
-- lfuntheta : t_LDESC_THETA
-- lfuninit : t_LDESC_INIT
-- lfunzetak : t_LDESC_PRODUCT
-- lfunabelianrel: t_LDESC_ABELREL
-- pol : t_LFUNMISC_POL
-- CHI integer (kronecker) : t_LFUNMISC_CHI
-- CHI [closure, conductor] : t_LFUNMISC_CHI
-- CHI [[exponents on zeta_order], order] : t_LFUNMISC_CHI
-- CHIGEN [bnr, CHI] : t_LFUNMISC_CHIGEN
-- CHIGEN [[nf, bid], CHI] : t_LFUNMISC_CHIGEN
-- ell string: t_LFUNMISC_ELLINIT
-- ell vector of scalars: t_LFUNMISC_ELLINIT
-- eta quotient 2 column matrix: t_LFUNMISC_ETAQUO
-- other (a priori incorrect) : -1 */
static long
lfundatatype(GEN data)
{
  long lx = lg(data), tx = typ(data);
  GEN p1;
  if (tx == t_INT) return t_LFUNMISC_CHI;
  if (checknf_i(data)) return t_LFUNMISC_POL;
  if (tx == t_POL) return t_LFUNMISC_POL;
  if (tx == t_STR) return t_LFUNMISC_ELLINIT;
  if (tx == t_MAT && lx == 3) return t_LFUNMISC_ETAQUO;
  if (tx != t_VEC || lx < 3) return -1;
  p1 = gel(data, 1); tx = typ(p1);
  if (lx == 6 || lx == 17) return t_LFUNMISC_ELLINIT;
  if (lx == 3)
  {
    long ty = typ(gel(data, 2));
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

static void
checkldata(GEN ldata)
{
  GEN an, vga, w, N;
  if (typ(ldata)!=t_VEC || lg(ldata) < 7 || lg(ldata) > 8)
    pari_err_TYPE("checkldata", ldata);
  an = ldata_get_an(ldata);
  if (typ(an) != t_VEC || lg(an) != 3 || typ(gel(an,1)) != t_VECSMALL)
    pari_err_TYPE("checkldata [an]", an);
  vga = ldata_get_gammavec(ldata);
  if (typ(vga) != t_VEC) pari_err_TYPE("checkldata [gammavec]",vga);
  w = ldata_get_w(ldata);
  if (typ(w) != t_INT) pari_err_TYPE("checkldata [weight]",w);
  N = ldata_get_conductor(ldata);
  if (typ(N) != t_INT) pari_err_TYPE("checkldata [conductor]",N);
}

GEN
lfunmisc_to_ldata(GEN ldata, long prec)
{
  pari_sp ltop = avma;
  long lx;
  if (is_ldesc(ldata)) ldata = ldesc_get_ldata(ldata);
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
    case t_LFUNMISC_CHIGEN: return lfunchigen(gel(ldata,1), gel(ldata,2), prec);
    case t_LFUNMISC_ELLINIT:
    {
      GEN e = ellinit(ldata, NULL, prec);
      ldata = gcopy(lfunell(e));
      obj_free(e); return gerepileupto(ltop, ldata);
    }
    case t_LFUNMISC_ETAQUO: return lfunetaquo(ldata);
  }
  pari_err_TYPE("lfunmisc_to_ldata",ldata);
  return NULL; /* NOT REACHED */
}

static void
printlfunname(GEN an)
{
  switch(mael2(an, 1, 1))
  {
    case t_LFUN_GENERIC:
      pari_printf("L function");
      break;
    case t_LFUN_ZETA:
      pari_printf("Riemann zeta function");
      break;
    case t_LFUN_NF:
      pari_printf("Dedekind zeta function of number field Q[x]/(%Ps)",
          nf_get_pol(bnf_get_nf(gel(an, 2))));
      break;
    case t_LFUN_ELL:
      pari_printf("L function of elliptic curve %Ps",
          vecslice(gel(an,2),1,5));
      break;
    case t_LFUN_KRONECKER:
      pari_printf("Dirichlet L function of character (%Pd/.)",
          gel(an,2));
      break;
    case t_LFUN_CHIGEN:
      pari_printf("Dirichlet L function");
      break;
    case t_LFUN_ETA:
      {
        long i;
        GEN q,e;
        q = gmael(an,2,1);
        e = gmael(an,2,2);
        pari_printf("L function of eta product q");
        for(i=1; i < lg(q); ++i)
          pari_printf(" * eta(q^%Pd)^%Pd", gel(q,i), gel(e,i));
      }
      break;
    case t_LFUN_DIV:
      pari_printf("L function obtained as quotient of ");
      printlfunname(gmael(an,2,1));
      pari_printf(" by ");
      printlfunname(gmael(an,2,2));
      break;
  }
  return;
}

#define COLFORMAT \
  "\n" \
  " degree          = %ld\n" \
  " motivic weight  = %ld\n" \
  " conductor       = %Pd\n" \
  " gamma shifts    = %Pd\n" \
  " sign            = %Ps\n" \
  " first %ld coeffs = %Ps\n"
#define CVFORMAT \
  " central value   = %Pe\n"
#define FZFORMAT \
  " first zero > 0  = %Pf\n"

void
lfuninfo(GEN ldata, long n, long flag, long prec)
{
  pari_sp ltop = avma;
  if (is_ldesc(ldata)) ldata = ldesc_get_ldata(ldata);
  checkldata(ldata);
  printlfunname(ldata_get_an(ldata));
  if(flag)
  {
    pari_printf(COLFORMAT,
        ldata_get_degree(ldata),
        ldata_get_weight(ldata)-1,
        ldata_get_conductor(ldata),
        ldata_get_gammavec(ldata),
        ldata_get_rootno(ldata),
        n,
        lfundir(ldata, n, prec)
        );
    if(flag > 1)
    {
      /* compute central value and maybe first zero... */
      GEN z;
      z = lfuncenterderiv(ldata, 0, prec);
      pari_printf(CVFORMAT, z);
      if(ldata_get_type(ldata)==t_LFUN_NF)
        pari_warn(warner," not computing first zero, bug in lfunzeros");
      else
      {
        long i;
        z = lfunzeros(ldata, stoi(15), 0, prec);
        for(i=1;i<lg(z) && gequal0(gel(z, i)); ++i);
        if(i == lg(z))
          pari_warn(warner," did not find first zero on critical line");
        else
          pari_printf(FZFORMAT, gel(z, i));
      }
    }
  }
  else
    printf("\n");
  avma = ltop;
  return;
}

/* data may be either an object (polynomial, character, elliptic curve, etc...)
 * or a description vector [an,sd,Vga,weight,conductor,rootno,{poles}]. */
GEN
lfun(GEN data, long prec)
{
  long lx = lg(data);
  if (typ(data)==t_VEC && (lx == 7 || lx == 8))
  {
    GEN ldata;
    if (!(lg(gel(data, 1))==3 && typ(gmael(data, 1, 1))==t_VECSMALL))
    {
      long i;
      ldata = cgetg(lx, t_VEC);
      gel(ldata, 1) = mkvec2(mkvecsmall(t_LFUN_GENERIC), gcopy(gel(data, 1)));
      for (i = 2; i < lx; ++i) gel(ldata, i) = gcopy(gel(data, i));
    } else
      ldata = data;
    checkldata(ldata);
    return ldata;
  }
  return lfunmisc_to_ldata(data, prec);
}

GEN
lfundir(GEN ldata, long L, long prec)
{
  pari_sp av = avma;
  ldata = lfunmisc_to_ldata(ldata, prec);
  return gerepilecopy(av, ldata_vecan(ldata_get_an(ldata), L, prec));
}

/* return [1^(2/d), 2^(2/d),...,lim^(2/d)] if fl = 0,
   [1^(2/d), 3^(2/d), ..., N^(2/d)] if fl = 1, where N = 2*lim\2-1. */
GEN
mkvroots(long d, long lim, long fl, long prec)
{
  pari_sp ltop = avma, btop;
  GEN v, d2;
  ulong pinit;
  long n, stq;
  forprime_t iter;
  GEN gp, tmp, tmpq;
  long q, limp;
  ulong p;
  if (d <= 2)
  {
    long d2s = 2/d;
    if (fl)
    {
      long ll = lim/2;
      v = cgetg(ll + 1, t_VEC);
      for (n = 1; n <= ll; ++n) gel(v, n) = powuu(2*n-1, d2s);
    }
    else
    {
      v = cgetg(lim + 1, t_VEC);
      for (n = 1; n <= lim; ++n) gel(v, n) = powuu(n, d2s);
    }
    return gerepileupto(ltop, v);
  }
  if (d == 4)
  {
    if (fl)
    {
      long ll = lim/2;
      v = cgetg(ll + 1, t_VEC);
      for (n = 1; n <= ll; ++n) gel(v, n) = gsqrt(stoi(2*n-1), prec);
    }
    else
    {
      v = cgetg(lim + 1, t_VEC);
      for (n = 1; n <= lim; ++n) gel(v, n) = gsqrt(stoi(n), prec);
    }
    return gerepileupto(ltop, v);
  }
  if (fl) {pinit = 3; stq = 2;} else {pinit = 2; stq = 1;}
  v = cgetg(lim + 1, t_VEC);
  for (n = 1; n <= lim; ++n) gel(v, n) = gen_1;
  d2 = gdivgs(gen_2, d);
  u_forprime_init(&iter, pinit, lim);;
  btop = avma;
  while ((p = u_forprime_next(&iter)))
  {
    limp = lim/p + 1;
    tmp = gpow(utoi(p), d2, prec); q = p; tmpq = tmp;
    while (1)
    {
      for (n = q; n <= lim; n+=stq*q)
        if ((n/q) % p)
          gel(v, n) = gmul(gel(v, n), tmpq);
      if (q >= limp)
        break;
      q *= p;
      tmpq = gmul(tmpq, tmp);
    }
    if (gc_needed(btop, 1))
      gerepileall(btop, 4, &v, &tmp, &gp, &tmpq);
  }
  if (!fl)
    return gerepilecopy(ltop, v);
  else
  {
    long ll = lim/2;
    GEN p10 = cgetg(ll + 1, t_VEC);
    for (n = 1; n <= ll; ++n) gel(p10, n) = gel(v, 2*n-1);
    return gerepilecopy(ltop, p10);
  }
  avma = ltop; return gen_0;
}

/* return [x^1,x^4,...,x^{n^2}] */
static GEN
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

/* Theta_0(t)=\sum_{n\ge1}a(n)K(nt) */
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
_vecan_cmul(void *E, GEN P, long a, GEN x)
{
  (void)E;
  return a==0 ? gen_0: gmul(gel(P,a), x);
}

static GEN
vecan_eval(GEN vecan, long l, GEN x)
{
  const struct bb_algebra *alg = get_Rg_algebra();
  return gen_bkeval(vecan, l, x, 1, NULL, alg, _vecan_cmul);
}

struct vecan_nt
{
  GEN t, v;
  long prec;
};

static GEN
_vecan_nt_cmul(void *E, GEN P, long a, GEN x)
{
  const struct vecan_nt *D = (struct vecan_nt *) E;
  GEN nt;
  if (a==0) return gen_0;
  nt = gpow(gmulsg(a, D->t), D->v, D->prec);
  return a==0 ? gen_0: gmul(gmul(nt, gel(P, a)), x);
}

static GEN
vecan_nt_eval(GEN vecan, long l, GEN x, GEN t, GEN v, long prec)
{
  const struct bb_algebra *alg = get_Rg_algebra();
  struct vecan_nt D;
  D.t = t; D.v = v; D.prec = prec;
  return gen_bkeval(vecan, l, x, 1, &D, alg, _vecan_nt_cmul);
}

/* If m > 0, compute m-th derivative. */
static GEN
lfuntheta0_bitprec(GEN data, GEN t, long m/*=0*/, long bitprec)
{
  pari_sp ltop = avma;
  long L, limt, d;
  GEN K, vecan, Vga, ldata, theta, thetainit, N, sqN, tN;
  GEN S;
  long n, prec = nbits2prec(bitprec);
  N = ldata_get_conductor(lfunmisc_to_ldata(data, prec));
  sqN = gsqrt(N, prec); t = gprec_w(t, prec); tN = gmul(t, sqN);
  theta = lfunthetacheckinit(data, tN, m, &bitprec, 0);
  ldata = ldesc_get_ldata(theta); thetainit = ldesc_get_tech(theta);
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
      return gerepileupto(ltop, gmulsg(2, vecan_eval(vecan, limt, q)));
    else
      return gerepileupto(ltop, gmulsg(2, vecan_nt_eval(vecan, limt, q, t, v, prec)));
  }
  else
  {
    GEN d2 = gdivgs(gen_2, d);
    for (n = 1; n <= limt; ++n)
    {
      GEN an = gel(vecan, n);
      if (!gequal0(an))
      {
        GEN nt = gpow(gmulsg(n, t), d2, prec);
        if (m) an = gmul(an, powuu(n, m));
        S = gadd(S, gmul(an, gammamellininvrt_bitprec(K, nt, bitprec)));
      }
    }
    return gerepileupto(ltop, S);
  }
}

GEN
lfuntheta0(GEN data, GEN t, long m/*=0*/, long prec)
{ return lfuntheta0_bitprec(data, t, m, prec2nbits(prec)); }

/* Theta(t)=\sum_{n\ge1}a(n)K(nt/N^(1/2)) */
GEN
lfuntheta_bitprec(GEN data, GEN t, long m/*=0*/, long bitprec)
{
  pari_sp ltop = avma;
  GEN p1, sqN, ldata;
  long prec = nbits2prec(bitprec);
  ldata = lfunmisc_to_ldata(data, prec);
  sqN = gsqrt(ldata_get_conductor(ldata), prec);
  p1 = lfuntheta0_bitprec(data, gdiv(t, sqN), m, bitprec);
  if (m) p1 = gdiv(p1, gpowgs(sqN, m));
  return gerepileupto(ltop, p1);
}

GEN
lfuntheta(GEN data, GEN t, long m/*=0*/, long prec)
{ return lfuntheta_bitprec(data, t, m, prec2nbits(prec)); }

/* Compute Th_2(t)=Th(t)-\sum_{be}R_{be}t^{-be}, which satisfies the
   simple functional equation. */
GEN
lfunthetafull_bitprec(GEN lmisc, GEN t, long bitprec)
{
  pari_sp ltop = avma;
  GEN S, r, R, ldata, FVga;
  long prec = nbits2prec(bitprec), j, k;
  ldata = lfunmisc_to_ldata(lmisc, prec);
  S = lfuntheta_bitprec(lmisc, t, 0, bitprec);
  r = ldata_get_residue(ldata); k = ldata_get_weight(ldata);
  if (!r) return S;
  if (typ(r) != t_VEC) r = mkvec(mkvec2(stoi(k), r));
  FVga = gammafactor(ldata_get_gammavec(ldata));
  R = lfunrtoR(FVga, ldata_get_conductor(ldata), r, k, prec);
  for (j = 1; j < lg(R); ++j)
  {
    GEN rj = gel(R, j);
    S = gsub(S, gdiv(gel(rj, 2), gpow(t, gel(rj, 1), prec)));
  }
  return gerepileupto(ltop, S);
}

GEN
lfunthetafull(GEN data, GEN t, long prec)
{ return lfunthetafull_bitprec(data, t, prec2nbits(prec)); }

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

/*******************************************************************/
/* Second Part: Computation of L-Functions. The function lfuninit  */
/* returns a 2-component vector [ldata (complete), Tech data].     */
/* In all L-function programs one can give either only an ldata    */
/* (complete or not), or this 2-component vector. maxt is the      */
/* maximum absolute imaginary part for which L(s) will be          */
/* computed, maxs the maximum absolute real part.                  */
/*******************************************************************/

static GEN
lfunparams(GEN ldata, long maxt, long maxs, long der, long bitprec,
           long *pt_newprec, long *pt_M, long *pt_m0, long *pt_sig)
{
  GEN Vga, N;
  long derprec, NEWD, sig, m0, k, k1, d, M, newsig;
  double E, hd, A, Ap, logN, Ep, X1;
  maxt += 2; maxs += 2;
  Vga = ldata_get_gammavec(ldata); d = lg(Vga)-1;
  k = ldata_get_weight(ldata); N = ldata_get_conductor(ldata);
  derprec = der ? der*log(der)-der+1: 0;
  NEWD = (long) ceil(bitprec+derprec/LOG2+(M_PI/(4*LOG2))*d*maxt);
  E = LOG2*NEWD;
  sig = maxss(maxs, k - maxs);
  hd = d*M_PI*M_PI/(2*(E+maxdd(M_PI*labs(maxt)*d/2,(d*(sig-1)-1)*log(E))));
  m0 = (long)ceil(LOG2/hd); hd = LOG2/m0;
  if (pt_m0) *pt_m0 = m0;
  k1 = (double)(k - 1);
  if (!ldata_get_residue(ldata)) k1/=2.;
  A  = gammavec_expo(Vga);
  Ap = (A+sig+k1)/(2*M_PI);
  logN = log(gtodouble(N));
  Ep = (E+(sig+k1)*logN/2)/(d*M_PI);
  X1 = Ep+Ap*log(Ep);
  M = (long) ceil((logN/2+d*log(maxdd(X1,Ap))/2)/hd) + 5;
  if (pt_M) *pt_M = M;
  newsig = sig <= (3+k)/2 ? 0 : (long) (M * hd * (sig-k/2)/1.9);
  if (pt_sig) *pt_sig = (long) ceil(newsig/LOG2);
  *pt_newprec = NEWD;
  if (DEBUGLEVEL > 1)
    err_printf("newprec=%ld pt_M = %ld, m0 = %ld sig = %ld\n", NEWD, M, m0, sig);
  return divrs(mplog2(nbits2prec(NEWD)), m0);
}

static GEN
lfuninit_vecc_spec(GEN data, GEN h, long M, long maxs, long bitprec)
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

static GEN
lfuninit_vecc(GEN thetainit, long L, GEN N, GEN h, long M, long m0, long ssig, long d, long NEWD)
{
  pari_timer ti;
  long cnt = 0, neval = 0;
  long prec = nbits2prec(NEWD);
  GEN vecan = theta_get_an(thetainit), K = theta_get_K(thetainit);
  GEN sqN = gsqrt(N, prec);
  GEN d2 = gdivgs(gen_2, d), sqNd = gpow(sqN, d2, prec);
  GEN d2d = gpow(gen_2, d2, prec);
  GEN h2d = gdivgs(gmulsg(2, h), d), eh2d = gexp(h2d, prec);
  double LL = log(L), hd = LOG2/m0;
  long v0 = (long)(floor(LL/LOG2)), l1 = v0 + 1;
  GEN vroots = mkvroots(d, L + 1, 1, prec);
  GEN mvec, vecc, peh2d, pd2d;
  long i, m, rr;
  if (DEBUGLEVEL >= 1)
  {
    neval = (long) ceil(L/(2*(1-exp(-hd))));
    err_printf("expected evaluations: %ld\n", neval);
    cnt = 0; timer_start(&ti);
  }
  mvec = cgetg(l1 + 1, t_MAT);
  for (i = 1; i <= l1; ++i) gel(mvec, i) = cgetg(m0+1, t_COL);
  peh2d = gpowers(eh2d, m0-1);
  pd2d = gpowers(d2d, v0);
  for (rr = 0; rr < m0; ++rr)
  {
    long qq;
    for (qq = 0; qq <= v0; ++qq)
    {
      pari_sp btop = avma, av2;
      long lq = qq + 1;
      GEN mvecrq = zerovec(lq);
      long n2;
      long qNEWD = NEWD + qq*ssig/v0;
      GEN ehr = gmul(gel(peh2d, rr+1), gel(pd2d, qq+1));
      double tmplim = pow(gtodouble(ehr), d/2.);
      GEN fa = mpdiv(ehr, sqNd);
      long lim1 = (floor(L/tmplim) - 1)/2;
      if (lim1 < 0) lim1 = 0;
      if (DEBUGLEVEL >= 1) cnt += lim1+1;
      av2 = avma;
      for (n2 = 1; n2 <= lim1+1; ++n2)
      {
        long j, ind = 2*n2 - 1;
        GEN GM = NULL;
        for (j = 1; j <= lq && ind <= L; ++j, ind *= 2)
          if (!gequal0(gel(vecan, ind)))
          {
            if (!GM)
              GM = gammamellininvrt_bitprec(K, mpmul(gel(vroots, n2), fa), qNEWD);
            gel(mvecrq, j) = gadd(gel(mvecrq, j), gmul(GM, gel(vecan, ind)));
          }
        if (gc_needed(av2, 1))
        {
          if (DEBUGMEM>1) pari_warn(warnmem,"lfuninit, %ld/%ld/%ld",rr,qq,n2);
          mvecrq = gerepilecopy(av2, mvecrq);
        }
      }
      gcoeff(mvec, rr + 1, qq + 1) = gerepilecopy(btop, mvecrq);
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
    GEN s = gen_0;
    long qp, qq = m/m0, rr = m%m0;
    long v = (long) floor((LL-rr*hd)/LOG2);
    for (qp = qq; qp <= v; ++qp)
      s = gadd(s, gel(gcoeff(mvec, rr + 1, qp + 1), qp - qq + 1));
    gel(vecc, m + 1) = gerepileupto(btop, s);
  }
  return vecc;
}

static int
checklfuninit(GEN ldesc, long maxt, long maxs, long der, long bitprec)
{
  GEN tech = ldesc_get_tech(ldesc);
  return lfun_get_maxt(tech) >= maxt && lfun_get_maxs(tech) >= maxs
       && lfun_get_der(tech) <= der  && lfun_get_bitprec(tech) <= bitprec;
}

static int
checklfunprodinit(GEN ldesc, long maxt, long maxs, long der, long bitprec)
{
  GEN M = gel(ldesc_get_tech(ldesc), 1);
  long i, l = lg(M);
  for (i = 1; i < l; ++i)
    if (!checklfuninit(gel(M, i), maxt, maxs, der, bitprec))
      return 0;
  return 1;
}

GEN
lfuninit_bitprec(GEN lmisc, long maxt, long maxs, long der, long bitprec)
{
  pari_sp ltop = avma;
  GEN R, h, thetainit, theta, ldata;
  GEN qk, poqk, ehk, pol, eno, Vga, r, k2;
  GEN N;
  GEN vecc = gen_0;
  GEN res, tinf;
  long M, L, k, d, fle, flr;
  long NEWD, mNEWD, ssig, prec;
  long m, m0;
  GEN expot, w2, predata;
  if (maxt < 0) maxt = 50;
  if (maxs < 0) maxs = 10;
  if (!bitprec) bitprec = 128;
  if (is_ldesc(lmisc))
  {
    switch (ldesc_get_type(lmisc))
    {
    case t_LDESC_INIT:
      if (checklfuninit(lmisc, maxt, maxs, der, bitprec))
        return gcopy(lmisc);
      pari_warn(warner,"lfuninit: unsufficient initialization");
      break;
    case t_LDESC_PRODUCT:
      if (checklfunprodinit(lmisc, maxt, maxs, der, bitprec))
        return gcopy(lmisc);
      pari_warn(warner,"lfuninit: unsufficient initialization");
      break;
    }
  }
  ldata = lfunmisc_to_ldata(lmisc, nbits2prec(bitprec));
  if (ldata_get_type(ldata)==t_LFUN_NF)
  {
    GEN bnf = gel(ldata_get_an(ldata), 2);
    return lfunzetakinit_bitprec(bnf, maxt, maxs, der, 0, bitprec);
  }
  h = lfunparams(ldata, maxt, maxs, der, bitprec, &NEWD, &M, &m0, &ssig);
  mNEWD = NEWD + ssig;
  prec = nbits2prec(NEWD);
  Vga = ldata_get_gammavec(ldata); d = lg(Vga)-1;
  r = ldata_get_residue(ldata); k = ldata_get_weight(ldata);
  N = ldata_get_conductor(ldata); eno = ldata_get_rootno(ldata);
  fle = 0; flr = 0;
  if (r) { if (gequal0(r)) flr = 1; }
  else r = gen_0;
  if (gequal0(eno)) fle = 1;
  tinf = (fle || flr) ? gsqrt(ghalf, LOWDEFAULTPREC) : gen_1;
  theta = lfunthetainit_bitprec(ldata, tinf, 0, mNEWD);
  thetainit = ldesc_get_tech(theta);
  R = theta_get_R(thetainit);
  L = theta_get_L(thetainit);
  if (fle || flr)
  {
    GEN v = lfunrootres_bitprec(theta, NEWD);
    if (fle) eno = gel(v, 3);
    if (flr) { r = gel(v, 1); R = gel(v, 2); }
    L = (long) ceil(L/sqrt(2));
  }
  if (lfunisvgaell(Vga, 0))
    vecc = lfuninit_vecc_spec(theta, h, M, maxs, mNEWD);
  else
    vecc = lfuninit_vecc(thetainit, L, N, h, M, m0, ssig, d, NEWD);
  qk = mpexp(gdivgs(gmulsg(k, h), 2));
  poqk = gpowers(qk, M);
  pol = cgetg(M + 3, t_POL);
  pol[1] = evalsigne(1) | evalvarn(0);
  gel(pol, 2) = gprec_w(gmul(ghalf, gel(vecc, 1)), prec);
  for (m = 2; m <= M + 1; ++m)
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
  expot = gdivgs(gadd(gmulsg(d, gsubgs(k2, 1)), vecsum(Vga)), 4);
  w2 = gsqrt(eno, prec);
  predata = mkvec5(k2, w2, expot, gammafactor(Vga),
      mkvecsmall4(maxs, maxt, der, bitprec));
  res = mkvec3(mkvecsmall(t_LDESC_INIT),ldata, mkvec5(h, pol, R, ehk, predata));
  return gerepilecopy(ltop, res);
}

GEN
lfuninit(GEN lmisc, long maxt, long maxs, long der, long prec)
{
  return lfuninit_bitprec(lmisc, maxt, maxs, der, prec2nbits(prec));
}

/* Is s a pole: if no, return 0, otherwise return residue of Lambda at s. */

static GEN
lfunpoleresidue(GEN R, long k, GEN eno, GEN s)
{
  long j;
  if (typ(R) != t_VEC) R = mkvec(mkvec2(stoi(k), R));
  for (j = 1; j < lg(R); ++j)
  {
    GEN Rj = gel(R, j), be = gel(Rj, 1);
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
  long j;
  GEN S = gen_0;
  if (typ(R) != t_VEC) { R = mkvec(mkvec2(stoi(k), R)); ehk = mkvec(ehk); }
  for (j = 1; j < lg(R); ++j)
  {
    GEN Rbe = gmael(R, j, 2), ehkbe = gel(ehk, j);
    GEN p1 = gadd(ghalf, ginv(gsubgs(gmul(z, ehkbe), 1)));
    S = gadd(S, gmul(Rbe, p1));
    if (!gequal1(ehkbe))
    {
      GEN p2 = gadd(ghalf, ginv(gsubgs(gdiv(z, ehkbe), 1)));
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
lfun_genproduct(GEN data, GEN s, long bitprec,
                GEN (*fun)(GEN ldata, GEN s, long zero, long bitprec))
{
  pari_sp av = avma;
  GEN ldata = ldesc_get_ldata(data), v = ldesc_get_tech(data);
  GEN r = gen_1, F = gel(v, 1), E = gel(v, 2), C = gel(v, 3);
  long i, l = lg(F);
  GEN cs = gconj(s);
  long isreal = gequal(imag_i(s), imag_i(cs));
  for (i = 1; i < l; ++i)
  {
    GEN f = fun(gel(F, i), s, 0, bitprec);
    if (E[i])
      r = gmul(r, gpowgs(f, E[i]));
    if (C[i])
    {
      GEN fc = isreal ? f: fun(gel(F, i), cs, 0, bitprec);
      r = gmul(r, gpowgs(gconj(fc), C[i]));
    }
  }
  if ((ldata_get_selfdual(ldata)==0 && gequal0(gimag(s)))) r = greal(r);
  return gerepileupto(av, r);
}

static long
der_level(GEN s)
{
  return typ(s) == t_SER? signe(s) ? lg(s)-2
                                   : valp(s) + lg(s)-2
                        : 0;
}

/* If flag is odd, return Lambda(s), otherwise L(s). */

GEN
lfuneval_bitprec(GEN lmisc, GEN s, long flag/*=0*/, long bitprec)
{
  pari_sp ltop = avma;
  GEN N, eno, ldesc, ldata, tech, h, pol, R, ehk;
  GEN gas, z, S, k2, FVga, res, sa;
  long k, prec, ts = typ(s), precinit = nbits2prec(bitprec);
  long maxs, maxt;
  if (ts == t_POL || ts == t_RFRAC)
    s = toser_i(s);
  sa = polcoeff0(s, 0, -1);
  maxs = (long)ceil(fabs(gtodouble(real_i(sa))));
  maxt = (long)ceil(fabs(gtodouble(imag_i(sa))));
  ldesc = lfuninit_bitprec(lmisc, maxt, maxs, der_level(s), bitprec);
  if (ldesc_get_type(ldesc) == t_LDESC_PRODUCT)
    return lfun_genproduct(ldesc, s, bitprec,
        flag ? lfunlambda_bitprec: lfuneval0_bitprec);
  ldata = ldesc_get_ldata(ldesc);
  k =  ldata_get_weight(ldata);
  N = ldata_get_conductor(ldata);
  eno = ldata_get_rootno(ldata);
  tech = ldesc_get_tech(ldesc);
  h = lfun_get_step(tech); prec = gprecision(h);
  pol = lfun_get_pol(tech);
  R = gprec_w(lfun_get_Residue(tech), prec);
  ehk = lfun_get_ehk(tech);
  FVga = lfun_get_factgammavec(tech);
  k2 = gdivgs(stoi(k), 2);
  s = gprec_w(s, prec);
  z = gexp(gmul(h, gsub(s, k2)), prec);
  if (gequal(greal(s), k2))
  {
    GEN polz = poleval(pol, z);
    S = gmul(h, gadd(polz, gmul(eno, gconj(polz))));
  }
  else
  {
    GEN zi = gconj(ginv(z));
    S = gmul(h, gadd(poleval(pol, z), gmul(eno, gconj(poleval(pol, zi)))));
  }
  if (ldata_get_residue(ldata))
  {
    GEN Ra = lfunpoleresidue(R, k, eno, s);
    if (gequal0(Ra))
      S = gadd(S, gmul(h, lfunsumcoth(R, k, eno, ehk, z)));
    else
    {
      S = scalarser(Ra, 0, 1);
      setvalp(S, -1);
    }
  }
  if (flag&1L)
    return gerepilecopy(ltop, gprec_w(S, precinit));
  gas = gammafactproduct(FVga, s, prec);
  res = gdiv(S, gmul(gpow(N, gdivgs(s, 2), prec), gas));
  if (typ(s)!=t_SER && typ(res)==t_SER)
  {
    long v = valp(res);
    if (v > 0) { avma = ltop; return gen_0; }
    if (v == 0) res = gel(res, 2);
  }
  return gerepileupto(ltop, gprec_w(res, precinit));
}

GEN
lfuneval(GEN lmisc, GEN s, long flag, long prec)
{
  return lfuneval_bitprec(lmisc, s, flag, prec2nbits(prec));
}

GEN
lfuncreate(long weight, GEN vga, GEN N, GEN an, GEN rootno, GEN poles, long selfdual)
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

/* $L^{(j_0)}(s) and $\Lambda^{(j_0)}(s)$.
   If flag & 1, compute the derivatives $\Lambda^{(j)}(s)$,
   otherwise of $L(s)$.
*/

/* given a t_SER a+x*s(x), return x*s(x), shallow */
static GEN
sersplit1(GEN s, GEN *head)
{
  long i, l = lg(s);
  GEN y;
  *head = mysercoeff(s, 0);
  if (valp(s) > 0) return s;
  y = cgetg(l-1, t_SER); y[1] = s[1];
  setvalp(y, 1);
  for (i=3; i < l; i++) gel(y,i-1) = gel(s,i);
  return normalize(y);
}

GEN
muls_interval(long a, long b)
{
  pari_sp av = avma;
  long k;
  GEN x = stoi(a);
  for (k=a+1; k<=b; k++) x = mulsi(k,x);
  return gerepileuptoint(av, x);
}

GEN
derivnser(GEN x, long n)
{
  long i, vx = varn(x), e = valp(x), lx = lg(x);
  GEN y;
  if (ser_isexactzero(x))
  {
    x = gcopy(x);
    if (e) setvalp(x,e-n);
    return x;
  }
  if (e < 0 || e >= n)
  {
    y = cgetg(lx,t_SER);
    y[1] = evalsigne(1)| evalvalp(e-n) | evalvarn(vx);
    for (i=0; i<lx-2; i++)
      gel(y,i+2) = gmul(muls_interval(i+e-(n-1),i+e), gel(x,i+2));
  } else {
    if (lx <= n+2) return zeroser(vx, 0);
    lx -= n;
    y = cgetg(lx,t_SER);
    y[1] = evalsigne(1)|_evalvalp(0) | evalvarn(vx);
    for (i=0; i<lx-2; i++)
      gel(y,i+2) = gmul(muls_interval(i-(n-1),i),gel(x,i+2+n));
  }
  return normalize(y);
}
GEN
lfunderiv_bitprec(GEN lmisc, long m, GEN s, long flag, long bitprec)
{
  pari_sp ltop = avma;
  GEN res, S = NULL;
  long prec = nbits2prec(bitprec);
  if (typ(s) == t_POL || typ(s) == t_RFRAC)
    s = toser_i(s);
  if (typ(s) == t_SER)
  {
    long v, l = lg(s)-1;
    GEN sh;
    if (valp(s) < 0) pari_err_DOMAIN("lfun","valuation", "<", gen_0, s);
    S = sersplit1(s, &sh);
    v = valp(S);
    s = RgX_to_ser(deg1pol_shallow(gen_1, sh, varn(S)), 2 + m + (l+v-1)/v);
  }
  else
    s = RgX_to_ser(deg1pol_shallow(gen_1, s, 0), m+3);
  res = lfuneval_bitprec(lmisc, s, flag, bitprec);
  if (S)
    res = gsubst(derivnser(res, m), varn(S), S);
  else if (typ(res)==t_SER)
  {
    long v = valp(res);
    if (v > m) { avma = ltop; return gen_0; }
    if (v >= 0)
      res = gmul(mysercoeff(res, m), mpfact(m));
    else
      res = derivnser(res, m);
  }
  return gerepileupto(ltop, gprec_w(res, prec));
}

GEN
lfunderiv(GEN lmisc, long j0, GEN s, long flag, long prec)
{
  return lfunderiv_bitprec(lmisc, j0, s, flag, prec2nbits(prec));
}

GEN
lfunlambda_bitprec(GEN lmisc, GEN s, long der, long bitprec)
{
  return der ? lfunderiv_bitprec(lmisc, der, s, 1, bitprec):
               lfuneval_bitprec(lmisc, s, 1, bitprec);
}

GEN
lfunlambda(GEN lmisc, GEN s, long der, long prec)
{
  return lfunlambda_bitprec(lmisc, s, der, prec2nbits(prec));
}

GEN
lfuneval0_bitprec(GEN lmisc, GEN s, long der, long bitprec)
{
  return der ? lfunderiv_bitprec(lmisc, der, s, 0, bitprec):
               lfuneval_bitprec(lmisc, s, 0, bitprec);
}

GEN
lfuneval0(GEN lmisc, GEN s, long der, long prec)
{
  return lfuneval0_bitprec(lmisc, s, der, prec2nbits(prec));
}

static GEN
lfuncenterderivspec_bitprec(GEN lmisc, long j0, long bitprec)
{
  pari_sp ltop = avma;
  GEN ldata, theta, h, poq, sqN, S, fa, mulh, gk2, Vga, FVga, gas;
  long NEWD, M, m, prec, k;
  if (!bitprec) bitprec = 128;
  prec = nbits2prec(bitprec);
  ldata = lfunmisc_to_ldata(lmisc, prec);
  k = ldata_get_weight(ldata);
  h = lfunparams(ldata, 1, k/2 + 1, j0, bitprec, &NEWD, &M, NULL, NULL);
  poq = powersr(mpexp(h), M);
  sqN = gsqrt(ldata_get_conductor(ldata), prec);
  fa = odd(j0)? gneg(ldata_get_rootno(ldata)): ldata_get_rootno(ldata);
  if (gequalm1(fa)) {avma = ltop; return gen_0;}
  Vga = ldata_get_gammavec(ldata);
  FVga = gammafactor(Vga);
  theta = lfunthetacheckinit(ldata, gen_1, 0, &NEWD, 0);
  gk2 = gdivgs(stoi(k), 2);
  gas = gmul(gpow(sqN, gk2, prec), gammafactproduct(FVga, gk2, prec));
  mulh = gdiv(gmulsg(2, gpowgs(h, j0 + 1)), gas);
  S = gen_0;
  for (m = 0; m <= M; ++m)
  {
    GEN p1, p2;
    p1 = lfuntheta0_bitprec(theta, gdiv(gel(poq, m + 1), sqN), 0, bitprec);
    if (m == 0) p1 = gdivgs(p1, 2);
    p2 = gpowgs(gel(poq, m + 1), k>>1);
    if (odd(k)) p2 = gmul(p2, gsqrt(gel(poq, m + 1), prec));
    S = gadd(S, gmul(gmul(powuu(m, j0), p2), p1));
  }
  return gerepileupto(ltop, gmul(mulh, S));
}

/* Assume L^{(j)}(k/2)=0 for j<j_0 with (-1)^{j_0}=\eps.
Computes L^{(j_0)}(k/2). */

GEN
lfuncenterderiv_bitprec(GEN lmisc, long j0, long bitprec)
{
  pari_sp ltop = avma;
  GEN FVga, N, eno, ldata, ldesc, tech, h, pol, R, gas, S, ehk, tmp, gk;
  long j, k;
  long prec = nbits2prec(bitprec);
  if (is_ldesc(lmisc) && ldesc_get_type(lmisc) == t_LDESC_PRODUCT)
  {
    long k = ldata_get_weight(ldesc_get_ldata(lmisc));
    return lfunderiv_bitprec(lmisc, j0, gdivgs(stoi(k),2), 0, bitprec);
  }
  if (!is_ldesc(lmisc) || ldesc_get_type(lmisc)!=t_LDESC_INIT)
  {
    GEN ldata = lfunmisc_to_ldata(lmisc, prec);
    if (lfunisvgaell(ldata_get_gammavec(ldata), 0)
        && !ldata_get_residue(ldata) && ldata_isreal(ldata))
      return lfuncenterderivspec_bitprec(lmisc, j0, bitprec);
    else
    {
      long k = ldata_get_weight(ldata);
      ldesc = lfuninit_bitprec(lmisc, 0, (k+1)/2, j0, bitprec);
    }
  } else ldesc = lmisc;
  ldata = ldesc_get_ldata(ldesc); tech = ldesc_get_tech(ldesc);
  k = ldata_get_weight(ldata); gk = stoi(k);
  if (j0 == 0)
  {
    GEN p3 = lfuneval_bitprec(ldesc, gdivgs(gk, 2), 0, bitprec);
    return gerepileupto(ltop, p3);
  }
  N = ldata_get_conductor(ldata);
  eno = ldata_get_rootno(ldata);
  FVga = lfun_get_factgammavec(tech);
  h = lfun_get_step(tech);
  pol = lfun_get_pol(tech);
  R = lfun_get_Residue(tech);
  ehk = lfun_get_ehk(tech);
  if (ldata_isreal(ldata) && !(odd(j0)? gequalm1(eno): gequal1(eno)))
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
  gas = gammafactproduct(FVga, gdivgs(gk, 2), prec);
  S = gdiv(S, gmul(gpow(N, gdivgs(gk, 4), prec), gas));
  return gerepileupto(ltop, gprec_w(S, prec));
}

GEN
lfuncenterderiv(GEN lmisc, long j0, long prec)
{
  return lfuncenterderiv_bitprec(lmisc, j0, prec2nbits(prec));
}

GEN
lfunhardy_bitprec(GEN lmisc, GEN t, long bitprec)
{
  pari_sp ltop = avma;
  long prec = nbits2prec(bitprec);
  long k = ldata_get_weight(lfunmisc_to_ldata(lmisc, prec));
  long maxt = (long)ceil(fabs(gtodouble(t)));
  GEN ldesc = lfuninit_bitprec(lmisc, maxt, (k+1)/2, der_level(t), bitprec);
  GEN ldata = ldesc_get_ldata(ldesc);
  long d = ldata_get_degree(ldata);
  GEN Vga = ldata_get_gammavec(ldata);
  GEN eno = ldata_get_rootno(ldata);
  GEN w2 = gsqrt(eno, prec), k2 = gdivgs(stoi(k), 2);
  GEN expot = gdivgs(gadd(gmulsg(d, gsubgs(k2, 1)), vecsum(Vga)), 4);
  GEN h = greal(gmul(w2, lfunlambda_bitprec(ldesc, mkcomplex(k2, t), 0, bitprec)));
  h = gmul(h, gexp(gmulsg(d, gdivgs(gmul(t, gatan(gdiv(t, k2), prec)), 2)), prec));
  h = gdiv(h, gpow(gadd(gsqr(t), gsqr(k2)), expot, prec));
  return gerepileupto(ltop, h);
}

GEN
lfunhardy(GEN lmisc, GEN s, long prec)
{
  return lfunhardy_bitprec(lmisc, s, prec2nbits(prec));
}

/* Check whether the coefficients, conductor, weight, and residues are
   compatible with the functional equation. Note that the residues must
   be given, otherwise this does not make sense. Different from lfunrootres.
   If fl is set, do not take absolute value. */

GEN
lfuncheckfeq_bitprec(GEN lmisc, long fl, long bitprec)
{
  pari_sp ltop = avma;
  GEN ldata, theta, r, t0, t0i, S0, S0i, q;
  long prec = nbits2prec(bitprec), k, sd;
  ldata = lfunmisc_to_ldata(lmisc, prec);
  r = ldata_get_residue(ldata); k = ldata_get_weight(ldata);
  sd = ldata_get_selfdual(ldata);
  if (r)
  {
    long j;
    if (typ(r) != t_VEC) r = mkvec(mkvec2(stoi(k), r));
    for (j = 1; j < lg(r); ++j)
      if (gequal0(gmael(r, j, 2)))
        pari_err_TYPE("lfuncheckfeq [missing residue]",r);
  }
  t0 = gadd(gdivgs(mppi(prec), 3), gdivgs(gen_I(), 7)); t0i = ginv(t0);
  theta = lfunthetacheckinit(lmisc, gabs(t0i, prec), 0, &bitprec, 0);
  if (sd)
    S0 = gconj(lfunthetafull_bitprec(theta, gconj(t0), bitprec));
  else
    S0 = lfunthetafull_bitprec(theta, t0, bitprec);
  S0i = lfunthetafull_bitprec(theta, t0i, bitprec);
  q = gdiv(S0i, gmul(gconj(S0), gpowgs(t0, k)));
  if (!fl) q = gabs(q, prec);
  return gerepileupto(ltop, q);
}

GEN
lfuncheckfeq(GEN data, long fl,long prec)
{
  return lfuncheckfeq_bitprec(data, fl, prec2nbits(prec));
}
