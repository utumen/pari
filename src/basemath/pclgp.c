/* Copyright (C) 2000, 2012  The PARI group.

This file is part of the PARI/GP package.

PARI/GP is free software; you can redistribute it and/or modify it under the
terms of the GNU General Public License as published by the Free Software
Foundation. It is distributed in the hope that it will be useful, but WITHOUT
ANY WARRANTY WHATSOEVER.

Check the License for details. You should have received a copy of it, along
with the package; see the file 'COPYING'. If not, write to the Free Software
Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA. */

/*
*  2018.2.23-2018.2.25 by Takashi Fukuda
*  2018.3.9-2018.3.10 : long p  --> t_INT p
*
*  GEN pclgp(GEN p, long f, GEN H, long flag)
*  void pr_clgp(GEN z) : print informations included in z.
*
*  G=(Z/fZ)^*, H is a subgroup of G given by generators or elements.
*  pclgp: subgroup = <H[1], ..., H[r]>
*  F : the subfield of Q(zeta_f) corresponding to H.
*
*  pclgp() tries to compute p-part of the ideal class group of F
*  by handling all cyclic subfields K of F.
*  If (flag&1)!=0, then output informations on F.
*  If (flag&2)!=0, then output informations on K.
*
*  pclgp() returns t_VEC z which has the following informations.
*  z[0] : type and length of z
*  z[1] : pointer to informations on F
*  z[2],...,z[lg(z)-1] : pointer to informations on K
*
*  When y=z[1], then
*  y[1] : t_INT, the prime number p.
*  y[2] : t_INT, the degree n of F.
*  y[3] : t_INT, the conductor e of F, which may be different from f.
*  y[4] : t_VECSMALL, the structure of Galois group G(F/Q).
*          If x=(GEN)y[4], then r=lg(x)-2 is the rank of G(F/Q) and
*          x[1]=q1,x[2]=q2,...,x[r]=qr,x[r+1]=0 which means
*          G(F/Q)=Z/q1Z*Z/q2Z*...*Z/qrZ, qr | ... q2 | q1.
*  y[5] : t_VECSMALL, generators of G(F/Q).
*          If x=(GEN)y[5], then r=lg(x)-2 is the rank of G(F/Q) and
*          x[1]=s1,x[2]=s2,...,x[r]=sr,x[r+1]=0 which means
*          G(F/Q)=<s1>*<s2>*...*<sr>, |<si>|=qi.
*  y[6] : t_INT, the number of non-trivial cyclic subfields of F.
*  y[7] : t_INT, the number m of representatives of Q_p conjugacy classes
*         of absolutely irreducible characters of G(F/Q) except for
*         the trivial character. Namely, A(F) decomposes into m
*         direct factors.
*  y[8] : t_VECSMALL, generators for the subgroup H of (Z/eZ)^*
*         corresponding to F.
*
*  When y=z[i], 2<=i<lg(z), then
*  y[1] : t_INT, the degree n of K.
*  y[2] : t_INT, the conductor e of K.
*  y[3] : t_INT, a generator s of G(K/Q).
*          The order of s in (Z/eZ)^* is not always equal to n.
*  y[4] : t_INT, the degree [Q_p(zeta_n):Q_p],
*          namely minimal positive integer d s.t. p^d=1 (mod n)
*  y[5] : t_INT, j which means psi=chi^j, where
*          chi is the generator of the character group of G(K/Q)
*          defined by chi(s)=zeta_n^(-1).
*  y[6] : t_INT, k which means |A_{K,psi}|=p^{k*d}, where
*          A_{K,psi} is the p-part of e_psi component of the
*          ideal class group of K.
*  y[7] : t_INT, t
*          t=1 <==> k is the exact value
*          t=0 <==> k is a conjectural value
*  y[8] : t_VECSMALL, generators of the subgroup H of (Z/eZ)^*
*         corresponding to K.
*  y[9] : t_POL, a minimal polynomial of zeta_n over Q_p computed mod p.
*         If x=y[9], then d=degpol(x)=y[4] and
*          minimal polynomial is x[2]+x[3]*X+...+x[d+2]*X^d
*        Differently from the complex number field, we can not specify
*        an n-th root of unity zeta_n in an algebraic closure of Q_p
*        in general. So we fix it by specifying one of minimal polynomials
*        over Q_p and argue with it.
*
*  K=Q is excluded.
*  Namely lg(z)-2 is the number of representatives of Q_p-conjugacy
*  classes of absulutely irreducible characters of G(F/Q) into
*  an algebraic closure of Q_p except for the trivial character.
*  From the return value of pclgp(), we can determine
*  1. a conjectural value of p-part of the class number of F.
*  But we sometimes succeed in determining
*  2. the exact value of p-part of the class number of F.
*  3. a conjectural structure of p-part of the ideal class group of F.
*  4. the exact structure of p-part of the ideal class group of F.
*
*  Namely,
*  If all y[7]==1, then we are in the case 2.
*  If all y[6]<=1, then we are in the case 3.
*  If all y[7]==1 and all y[6]<=1, then we are in the case 4. */

#include "pari.h"
#include "paripriv.h"

#define DEG             0
#define CND             1
#define GENK            2
#define DUP             3
#define CNJ             4
#define BND             5
#define SGN             6
#define SUB             7
#define POL             8
#define COL_CLGP        (POL+1)

#define PROB            0
#define EXACT           1

static long ConjPos;

static void
factorization(ulong n)
{
  pari_sp av = avma;
  GEN fa = factoru(n), P = gel(fa,1), E = gel(fa,2);
  long i, l = lg(P), flag_first = 0;
  for (i = 1; i<l; i++)
  {
    if (flag_first==0) flag_first=1; else err_printf("*");
    if (E[i]==1) err_printf("%ld",P[i]); else err_printf("%ld^%ld",P[i],E[i]);
  }
  avma = av;
}

/* return the minimun n>=1 s.t. x^n=1 (mod f), x < f */
static ulong
order_f_x(ulong f,ulong x)
{
  ulong n = 1, y;
  for (y=x; y!=1; y=Fl_mul(y,x,f)) n++;
  return n;
}

/* factor n-th cyclotomic polynomial mod p^r and substitute a minimal
 * polynomial of zeta_n over Q_p to C */
static GEN
set_minpol(ulong n, GEN p, ulong r)
{
  GEN z, v, pol, pr;
  if (umodiu(p,n)==1) /* handle Teichmuller */
  {
    GEN prm1 = powiu(p, r-1), pn = mulii(prm1, p);
    GEN pn1 = diviuexact(subii(pn, prm1), n);
    z = Fp_pow(pgener_Fp(p), pn1, pn);
    return deg1pol_shallow(gen_1, Fp_neg(z, pn), 0);
  }
  pr = powiu(p,r);
  pol = FpX_red(polcyclo(n,0), pr); /* separable mod p */
  z = gcoeff(FpX_factor(pol,p), 1, 1);
  if (degpol(z) == degpol(pol)) return pol;
  v = ZpX_liftfact(pol, mkvec2(z, FpX_div(pol,z,p)), pr, p, r);
  return gel(v,1);
}

static long
srh_1(GEN H)
{
  GEN bits = gel(H,3);
  ulong f = bits[1];
  return F2v_coeff(bits, f-1);
}

static long**
set_CLGP(long n)
{
  long i, **CLGP = (long**)stack_malloc(sizeof(long)*n);
  for (i=0; i<n; i++)
  {
    long *CL = (long*)stack_malloc(sizeof(long)*COL_CLGP);
    CLGP[i] = CL; CL[BND] = -1;
  }
  return CLGP;
}

/* return 1 if an upper bound was found, otherwise return 0 */
static long
cyc_real_ss(GEN TR, long p, long f, long n, long j,
            long pow, long el, long *H, long h, long g, GEN vz, ulong pn)
{
  ulong x = 1;
  long i, m;
  for (i = 0; i < n; i++)
  {
    ulong si = Fl_powu(g,i,f), x0 = 1, t;
    for (m = 0; m < h; m++)
    {
      ulong y = Fl_mul(H[m],si,f);
      x0 = Fl_mul(x0,vz[y+1]-1,el); /* vz[y+1] = z^y, ord(z) = f */
    }
    t = Fl_powu(x0, TR[Fl_mul(i,j,n)], el);
    x = Fl_mul(x, t, el);
  }
  x = Fl_powu(x, (el-1)/pn, el);
  return (x != 1);
}

static long
cyc_real_ll(GEN TR, GEN p, long f, long n, long j, long pow,
            GEN el, long *H, long h, long g, GEN vz, GEN pn)
{
  GEN x = gen_1;
  long i, m;
  pari_sp av = avma;
     /* elf=(el-1)/f, elp=(el-1)/pn, z=(g_el^elf)%el */
  for (i=0; i < n; i++)
  {
    long si = Fl_powu(g,i,f);
    GEN t, x0 = gen_1;
    for (m = 0; m < h; m++)
    {
      long y = Fl_mul(H[m],si,f);
      x0 = Fp_mul(x0, subiu(gel(vz,y+1),1), el); /* x0 *= (z^y-1)%el */
    }
    t = Fp_pow(x0, gel(TR, Fl_mul(i,j,n)), el); /* t=(x0^T[(i*j)%n])%el */
    x = gerepileuptoleaf(av, Fp_mul(x,t,el)); /* x *= t %el */
  }
  x = Fp_pow(x, diviiexact(subiu(el,1), pn), el); /* x = x ^ (el-1)/pn mod el */
  avma = av; return !equali1(x);
}

static long
srh_x(long *T, long n, long x)
{
  for (; x<n; x++) if (!T[x]) return x;
  return -1;
}

static void
pclgp_cyc_real(long **CLGP, GEN TR, GEN MinPol, GEN p, long max_pow,
               GEN H1, long d, long n_conj, long *C)
{
  const long NUM_EL = 20;
  GEN H1data = gel(H1,2);
  long i, x, pow, n_el, n_done, *H = (long*)gel(H1,3);
  long n = H1data[1], f = H1data[2], h = H1data[3], g = H1data[5];

  for (n_done = 0, pow=1; pow<=max_pow; pow++)
  {
    GEN pn = powiu(p,pow), fpn = muliu(pn,f), el = addiu(fpn,1);
    for (n_el = 0; n_el < NUM_EL; el = addii(el,fpn))
    {
      pari_sp av = avma;
      ulong uel;
      GEN vz;
      if (!isprime(el)) continue;
      uel = (lgefint(el) > 3)? 0: itou(el);
      if (uel)
      { /* ord(z) = f */
        ulong z = Fl_powu(pgener_Fl(uel), (uel-1)/f, uel);
        vz = Fl_powers(z, f, uel);
      }
      else
      { /* ord(z) = f */
        GEN z = Fp_pow(pgener_Fp(el), diviuexact(subiu(el,1),f), el);
        vz = Fp_powers(z, f, el);
      }
      n_el++;
      for (i=0; i<n_conj; i++)
      {
        long *CL = CLGP[ConjPos+i];
        if (CL[BND]>=0) continue;
        CL[DEG] = n;
        CL[CND] = f;
        CL[GENK]= g;
        CL[DUP] = d;
        CL[CNJ] = C[i];
        CL[SUB] = (long)H1;
        CL[POL] = (long)MinPol;
        CL[SGN] = (pow==1)? EXACT: PROB;
        if (uel)
          x = cyc_real_ss(TR, itou(p), f,n,C[i],pow,uel,H,h,g,vz, itou(pn));
        else
          x = cyc_real_ll(TR, p, f,n,C[i],pow,el,H,h,g,vz,pn);
        if (!x) continue;
        CL[BND] = pow-1; if (++n_done == n_conj) goto END;
      }
      avma = av;
    }
  }
END: ConjPos+=n_conj;
}

/* aH=g^iH ==> chi(a)=zeta_n^(-i); Chi[g^iH]=i */
static GEN
get_chi(GEN H1)
{
  GEN H = gel(H1,3), H1data = gel(H1,2);
  long n = H1data[1], f = H1data[2], h = H1data[3], g = H1data[5];
  long i, j, gi, *Chi = (long*)stack_malloc(sizeof(long)*f);
  for (i = 0; i < f; i++) Chi[i] = -1;
  for (j=0; j<h; j++) Chi[H[j]] = 0; /* i = 0 */
  for (i = 0, gi = 1; i<n; i++)
  {
    for (j=0; j<h; j++) Chi[Fl_mul(gi, H[j], f)] = i;
    gi = Fl_mul(gi, g, f);
  }
  return Chi;
}

/* f<2^32 */
static GEN
ber_s(long *Chi, long f, long d, long j)
{
  long i, deg, *B = (long*)stack_calloc(sizeof(long)*(d+1));
  GEN z;
  for (i = 1; i < f; i++)
    if (Chi[i] >= 0) B[(Chi[i]*j)%d + 1] += i;
  for (i = d-1; i >= 0; i--)
    if (B[i+1]) break;
  deg = i; z = cgetg(deg+3,t_POL);
  for (i = 0; i <= deg; i++) gel(z, i+2) = utoi(B[i+1]);
  z[1] = evalsigne(1) | evallgefint(deg+3); return z;
}

/* f > 2^32 && p^max_pow > 2^64 */
static GEN
ber_l(long *Chi, long f,long d,long j)
{
  pari_sp av = avma;
  long i;
  GEN z = cgetg(d+2,t_POL);
  z[1] = evalsigne(1) | evalvarn(0);
  for (i = 0; i < d; i++) gel(z,i+2) = gen_0;
  for (i = 1; i < f; i++)
    if (Chi[i] >= 0)
    {
      long n = (Chi[i]*j)%d + 2;
      gel(z,n) = addiu(gel(z,n), i);
      if (gc_needed(av,1))
      {
        if (DEBUGMEM>1) pari_warn(warnmem,"set_ber: i = %ld/%ld", i,f);
        z = gerepilecopy(av, z);
      }
    }
  return normalizepol(z);
}

/* return an upper bound >= 0 if one was found, otherwise return -1.
*  set chi-part to be (1) if chi is Teichmuller character.
*  B_{1,omega^(-1)} is not p-adic integer. */
static long
cyc_imag(long *Chi, GEN MinPol, GEN p, long f, long n, long j,
         long pow, long g, long d)
{
  long x;
  GEN B;
  if (f == n+1 && equaliu(p,f))
  { /* may be Teichmuller */
    GEN y, z;
    y = Fp_neg(gel(MinPol,2), p);
    z = Fp_powu(y, Fl_mul(Chi[g],j,n), p);
    z = Fp_mulu(z, g, p);
    if (equali1(z)) return 0; /* Teichmuller! */
  }
  B = f < (1L<<BITS_IN_HALFULONG)? ber_s(Chi, f,n,j): ber_l(Chi, f,n,j);
  B = FpX_rem(B, MinPol, powiu(p,pow));
  if (degpol(B) < 0) return -1; /* B=0 (mod p^pow) */
  x = ZX_pval(B,p); /* v_p(Norm B) >= 0 */
  if (dvdui(f,p) && --x < 0) pari_err_BUG("pclgpsubcyclo [Bernoulli number]");
  return x;
}

/* handle representatives of all injective characters, d=[Q_p(zeta_n):Q_p] */
static void
pclgp_cyc_imag(long **CLGP, GEN MinPol, GEN p, long start_pow, long max_pow,
               GEN H1, long d, long n_conj, long *C)
{
  long i, pow, n_done, *Chi = get_chi(H1);
  pari_sp av = avma;
  GEN H1data = gel(H1,2);
  long n = H1data[1], f = H1data[2], g = H1data[5];

  for (n_done = 0, pow = start_pow; pow<=max_pow; pow++)
    for (i = 0; i < n_conj; i++)
    {
      long x, *CL = CLGP[ConjPos+i];
      if (CL[BND] >= 0) continue;
      CL[SGN] = EXACT;
      CL[DEG] = n;
      CL[CND] = f;
      CL[GENK] = g;
      CL[DUP] = d;
      CL[CNJ] = C[i];
      CL[SUB] = (long)H1;
      CL[POL] = (long)MinPol;
      x = cyc_imag(Chi, MinPol, p, f, n, C[i], pow, g, d);
      avma = av; if (x < 0) continue;
      CL[BND] = x; if (++n_done == n_conj) goto END;
    }
END: ConjPos += n_conj;
}

static GEN
CLGP_to_GEN(long **CLGP, long n, GEN p, GEN cycGH, GEN gGH,
            GEN HH, long DegF, long CondF, long NumCycFld)
{
  GEN y, z = cgetg(n+2,t_VEC);
  long i, j;

  for (i = 0, j = 2; i < n; i++)
  {
    long *CL = CLGP[i], B = CL[BND], f = CL[CND];
    GEN H1;
    if (!B) continue;
    y = gel(z,j++) = cgetg(COL_CLGP+2, t_VEC);
    gel(y,1) = utoi(CL[DEG]);
    gel(y,2) = utoi(f);
    gel(y,3)= utoi(CL[GENK]);
    gel(y,4) = utoi(CL[DUP]);
    gel(y,5) = utoi(CL[CNJ]);
    gel(y,6) = stoi(CL[BND]);
    gel(y,7) = utoi(CL[SGN]);
    H1 = gel(CL[SUB], 1);
    gel(y,8) = gel(H1, 1);
    gel(y,9) = srh_1(H1)? gen_1: gen_0;
    gel(y,10) = FpX_red(gel(CL,POL),p);
  }
  if (j == 2) return cgetg(1, t_VEC);
  setlg(z,j);
  y = gel(z,1) = cgetg(COL_CLGP+1, t_VEC);
  gel(y,1) = p;
  gel(y,2) = utoi(DegF);
  gel(y,3) = utoi(CondF);
  gel(y,4) = cycGH;
  gel(y,5) = gGH;
  gel(y,6) = utoi(NumCycFld);
  gel(y,7) = utoi(n);
  gel(y,8) = gel(HH, 1);
  gel(y,9) = srh_1(HH)? gen_1: gen_0;
  return(z);
}

/* The computation is fast when p^n and el=1+k*f*p^n are less than 2^64
*  for m <= n <= M
*  We believe M>=3 is enough when f%p=0 and M>=2 is enough for other case
*  because we expect that p^2 does not divide |A_{K,psi}| for a large p.
*  FIXME: M should be set according as p and f. */
static void
set_p_f(GEN pp, ulong f, long *pm, long *pM)
{
  ulong p = itou_or_0(pp);
  if (!p || p >= 2000000) { *pm=2; *pM = dvdui(f,pp)? 3: 2; }
  else if (p == 3)      { *pm=5; *pM=20;}
  else if (p == 5)      { *pm=5; *pM=13;}
  else if (p == 7)      { *pm=5; *pM=11;}
  else if (p == 11)     { *pm=5; *pM=9; }
  else if (p == 13)     { *pm=5; *pM=8; }
  else if (p < 400)     { *pm=5; *pM=7; }
  else if (p < 5000)    { *pm=3; *pM=5; }
  else if (p < 50000)   { *pm=2; *pM=4; }
  else                  { *pm=2; *pM=3; }
}

/* #define DEBUG */

static long
K_is_real(GEN y) { return signe(gel(y,9))? 1: 0; }
static int
flag_omit(GEN y, long flag)
{ return (flag == 0 && !K_is_real(y)) || (flag == 1 && K_is_real(y)); }

/* flag=0 ==> output plus part, flag=1 ==> output minus part */
static void
_pr_clgp(GEN z,long flag)
{
  long i,j,d,n_conj,f_first,pow, f_exact = 1, f_done = 1, f_group = 1;
  GEN p;
  err_printf("%s", flag? "minus part: ": "plus part: ");
  p = gmael(z,1,1);
  n_conj = lg(z)-2;
  for (i = pow = 0; i<n_conj; i++)
  {
    GEN y = gel(z,i+2);
    long B;
    if (flag_omit(y, flag)) continue;
    B = itos(gel(y,BND+1));
    if (B < 0) { f_done = 0; break; }
    if (B > 1) f_group = 0;
    if (itos(gel(y,SGN+1)) == PROB) f_exact = 0;
    pow += B;
  }

  f_first = 1;
  if (!f_done) pari_err_BUG("pclgpsubcyclo [no class number bound]");
  /* A[i][BND]=0 */
  if (pow==0) err_printf("%Pd-part of class group is (1)\n",p);
  /* A[i][BND]=0,1 */
  else if (f_group==1)
  {
    err_printf("%Pd-part of the class group is %s ",
                p,f_exact?"exactly":"probably");
    for (i=0; i<n_conj; i++)
    {
      GEN y = gel(z,i+2);
      if (flag_omit(y, flag)) continue;
      if (itos(gel(y,BND+1))==0) continue;
      d = itos(gel(y,DUP+1));
      for (j=0; j<d; j++)
      {
        if (f_first) { err_printf("("); f_first=0; } else err_printf(",");
        err_printf("%Pd",p);
      }
    }
    err_printf(")\n");
  }
  else /*  A[i][BND]=0,1,2,... */
  {
    pow=0;
    for (i=0; i<n_conj; i++)
    {
      GEN y = gel(z,i+2);
      if (flag_omit(y, flag)) continue;
      if (itos(gel(y,BND+1))) pow += itos(gel(y,DUP+1))*itos(gel(y,BND+1));
    }
    err_printf("%Pd-part of the class number is %s %Pd^%d\n",
                p,f_exact?"exactly":"probably",p,pow);
  }
}

void
pr_clgp(GEN z)
{
  long deg, cond, n_K, n_conj;
  GEN y;
  if (lg(z) == 1) { err_printf("F=Q\n"); return; }
  y = gel(z,1);
  deg = itos(gel(y,2));
  cond = itos(gel(y,3));
  n_K = itos(gel(y,6));
  n_conj = itos(gel(y,7));
  err_printf("F is %s abelian field, deg(F)=%ld, cond(F)=",
             K_is_real(y)? "a real": "an imaginary",deg);
  factorization(cond);
  err_printf(", G(F/Q)= %Ps\n", zv_to_ZV(gel(y,4)));
  err_printf("F has %ld cyclic subfield%s except for Q.\n",
             n_K, n_K>1? "s": "");
  err_printf("A(F) is decomposed into %ld direct factors.\n",n_conj);
  _pr_clgp(z,0);
  _pr_clgp(z,1);
}

static GEN
subgp2ary(GEN H)
{
  GEN v = gel(H,3);
  long i, j, n = v[1];
  GEN w = new_chunk(n);
  for (i = 1, j = 0; i <= n; i++)
    if (F2v_coeff(v,i)) w[j++] = i;
  return w;
}

/* \prod g[i]^h[i] mod q */
static ulong
Flv_factorback(GEN g, GEN h, ulong q)
{
  long i, l = lg(g);
  ulong t;
  if (l == 1) return 1UL;
  t = Fl_powu(g[1], h[1], q);
  for (i = 2; i < l; i++) t = Fl_mul(t, Fl_powu(g[i],h[i],q), q);
  return t;
}
static GEN
FlvV_factorback(GEN g, GEN H, ulong q)
{
  long i, l = lg(H);
  GEN v = cgetg(l, t_VECSMALL);
  for (i = 1; i < l; i++) v[i] = Flv_factorback(g, gel(H,i), q);
  return v;
}

/* lift chi character on G/H to character on G */
static GEN
zncharlift(GEN chi, GEN ncycGH, GEN U, GEN cycG)
{
  GEN nchi = char_normalize(chi, ncycGH);
  GEN c = ZV_ZM_mul(gel(nchi,2), U), d = gel(nchi,1);
  return char_denormalize(cycG, d, c);
}
/* 0 <= c[i] < d, i=1..r; (c[1],...,c[r], d) = 1; find e[i] such that
 * sum e[i]*c[i] = 1 mod d */
static GEN
Flv_extgcd(GEN c, ulong d)
{
  long i, j, u, f, l = lg(c);
  GEN e = zero_zv(l-1);
  if (l == 1) return e;
  for (f = d, i = 1; f != 1 && i < l; i++)
  {
    f = cbezout(f, itou(gel(c,i)), &u, &e[i]);
    if (!e[i]) continue;
    e[i] = umodsu(e[i],d);
    u = umodsu(u,d);
    if (u != 1) for (j = 1; j < i; j++) e[j] = Fl_mul(e[j], u, d);
  }
  return e;
}

/* HH a t_VECSMALL listing group generators */
static GEN
pclgp(GEN p0, long f, GEN HH, long flag)
{
  long OrderG, OrderH, DegF, start_pow, max_pow;
  long fH, ip, lp, i, s, n_f, h, gen, lgH, expG;
  long **CLGP;
  GEN gG, gH, gGH, cycGH, cycG, ncycGH, vChar, P, U, Ui, vH1, z, G, vData;
  GEN vp = typ(p0) == t_INT? mkvec(p0): p0;

  HH = znstar_generate(f, HH); /* group elements */
  fH = znstar_conductor(HH);
  if (fH != f) { HH = znstar_reduce_modulus(HH, fH); f = fH; }

  OrderH = h = zv_prod(gel(HH,2));
  OrderG = eulerphiu(f);
  DegF = OrderG / OrderH;
  if (DegF == 1)
  {
    GEN v = cgetg(1, t_VEC);
    if (flag&1) err_printf("F=Q\n");
    return typ(p0) == t_INT? v: const_vec(lg(p0)-1, v);
  }
  s = srh_1(HH);
  if (flag&1) err_printf("F is %s abelian field, deg(F)=%ld, ",
                         s?"a real":"an imaginary",DegF);

  G = znstar0(utoipos(f), 1);
  gH = gel(HH,1); lgH = lg(gH); /* gens. of H */
  P = cgetg(lgH, t_MAT);
  for (i = 1; i < lgH; i++) gel(P,i) = Zideallog(G, utoi(gH[i]));

  /* group structure of G/H */
  cycG = znstar_get_cyc(G);
  expG = itou(gel(cycG,1));
  /* gG generators of G, gGH generators of G/H: gGH = g.Ui, g = gGH.U */
  cycGH = ZM_snf_group(hnfmodid(P, cycG), &U, &Ui);
  ncycGH = cyc_normalize(cycGH);
  gG = ZV_to_Flv(znstar_get_gen(G), f); /* gens. of G */
  /* generators of G/H */
  gGH = FlvV_factorback(gG, ZM_to_Flm(Ui,expG), f);
  vChar = chargalois(cycGH, NULL); n_f = lg(vChar)-2;
  vH1 = cgetg(n_f+1, t_VEC);
  for (i = 1; i <= n_f; i++)
  { /* skip trivial character */
    GEN chi = gel(vChar,i+1), nchi = char_normalize(chi,ncycGH);
    GEN chiG, E, H1, C = gel(nchi, 2);
    long e, he, d = itou(gel(nchi,1));
    /* chi(prod g[i]^e[i]) = e(sum e[i]*C[i] / d), chi has order d = #(G/H1)*/
    E = Flv_extgcd(C, d); /* \sum C[i]*E[i] = 1 in Z/dZ */

    chiG = zncharlift(chi, ncycGH, U, cycG);
    H1 =  charker(cycG, chiG); /* H1 < G with G/H1 cyclic */
    e = itou( zncharconductor(G, chiG) ); /* cond H1 = cond chi */
    H1 = FlvV_factorback(gG, ZM_to_Flm(H1,expG), e);
    gen = Flv_factorback(gGH, E, e); /* G/H1 = <gen>, chi(gen) = e(1/d) */
    H1 = znstar_generate(e, H1);
    he = eulerphiu(e) / d;
    /* G/H1 = <gen> cyclic of index d, e = cond(H1) */
    gel(vH1,i) = mkvec3(H1, mkvecsmall5(d,e,he,srh_1(H1),gen), subgp2ary(H1));
  }

  if (flag&1)
  {
    err_printf("cond(F)="); factorization(f);
    err_printf(", G(F/Q)=%Ps\n", cycGH);
    err_printf("F has %ld cyclic subfield%s except for Q.\n",
                n_f,n_f>1?"s":"");
  }

  lp = lg(vp); z = cgetg(lp, t_VEC);
  for (ip = 1; ip < lp; ip++)
  {
    pari_sp av = avma;
    GEN p = gel(vp,ip);
    if (dvdsi(DegF,p)) pari_err(e_MISC,"p=%Pd divides [F:Q]=%ld\n",p,DegF);
    CLGP = set_CLGP(OrderG);
    /* find conductor e of cyclic subfield K and set the subgroup HE of (Z/eZ)^*
     * corresponding to K */
    set_p_f(p,f, &start_pow, &max_pow);
    ConjPos = 0;
    vData = const_vec(DegF, NULL);
    for (i=1; i<=n_f; i++)
    {
      pari_sp av;
      GEN H1 = gel(vH1,i), H1data = gel(H1,2), TR, MinPol;
      long o, iC, j, x, y, n_conj, d = H1data[1], e = H1data[2], s = H1data[4];
      long *C, *T;
      ulong pmodd = umodiu(p,d);

      if (!gel(vData,d))
      {
        GEN pnmax = powiu(p, max_pow), vNewton;
        MinPol = set_minpol(d,p,max_pow);
        vNewton = polsym(MinPol, d);
        if (lgefint(pnmax) == 3)
          vNewton = ZV_to_Flv(vNewton, itou(pnmax));
        else
          vNewton = FpV_red(vNewton, pnmax);
        gel(vData,d) = mkvec2(MinPol, vNewton);
      }
      if (flag&2)
        err_printf("  handling %s cyclic subfield K, deg(K)=%ld, cond(K)=%ld\n",
                   s? "a real": "an imaginary",d,e);
      av = avma;
      MinPol = gmael(vData,d,1);
      TR = gmael(vData,d,2) + 1; /* HACK: we need TR[0] = Tr(zeta^0) */

      o = order_f_x(d,pmodd);
      n_conj = eulerphiu(d)/o;
      T = (long*)stack_calloc(sizeof(long)*d);
      C = (long*)stack_malloc(sizeof(long)*n_conj);
      for (iC=0, x=1; x >= 0; x = srh_x(T,d,x))
      {
        if (cgcd(x,d)==1) C[iC++] = x;
        for (j=0,y=x; j<o; j++) T[y=Fl_mul(pmodd,y,d)] = 1;
      }
      if (s)
        pclgp_cyc_real(CLGP, TR, MinPol, p,max_pow, H1, o, n_conj, C);
      else
        pclgp_cyc_imag(CLGP, MinPol, p,start_pow,max_pow, H1, o, n_conj, C);
      avma = av;
    }
    if (flag&1)
      err_printf("A(F) is decomposed into %ld direct factors.\n",ConjPos);
    gel(z,ip) = gerepilecopy(av, CLGP_to_GEN(CLGP,ConjPos,p, cycGH, gGH, HH, DegF, f, n_f));
#ifdef DEBUG
    pr_clgp(gel(z,ip));
#endif
  }
  return typ(p0) == t_INT? gel(z,1): z;
}

static void
checkp(GEN p, const char *fun)
{
  if (!BPSW_psp(p)) pari_err_PRIME(fun, p);
  if (equaliu(p,2)) pari_err_DOMAIN(fun,"p","=", gen_2, p);
}
GEN
pclgpsubcyclo(GEN p, GEN F, GEN H, long flag)
{
  pari_sp av = avma;
  long i, l, f;
  const char *fun = "pclgpsubcyclo";
  if (typ(F) != t_INT) pari_err_TYPE(fun,F);
  if (typ(p) == t_VEC)
  {
    l = lg(p);
    for (i = 1; i < l; i++) checkp(gel(p,i), fun);
  }
  else
    checkp(p, fun);
  f = itos(F);
  if (!H) H = cgetg(1, t_VECSMALL);
  else
  {
    if (typ(H) != t_VECSMALL) H = gtovecsmall(H);
    l = lg(H);
    for (i = 1; i < l; i++)
      if (cgcd(f,H[i]) > 1) pari_err_COPRIME("pclgpsubcyclo", F, stoi(H[i]));
  }
  return gerepilecopy(av, pclgp(p, f, H, flag));
}
