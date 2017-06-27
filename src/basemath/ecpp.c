/* Copyright (C) 2014 The PARI group.

This file is part of the PARI/GP package.

PARI/GP is free software; you can redistribute it and/or modify it under the
terms of the GNU General Public License as published by the Free Software
Foundation. It is distributed in the hope that it will be useful, but WITHOUT
ANY WARRANTY WHATSOEVER.

Check the License for details. You should have received a copy of it, along
with the package; see the file 'COPYING'. If not, write to the Free Software
Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA. */

#include "pari.h"
#include "paripriv.h"

#define dbg_mode() if (DEBUGLEVEL >= 2)


#define ANSI_COLOR_RED     "\x1b[31m"
#define ANSI_COLOR_GREEN   "\x1b[32m"
#define ANSI_COLOR_YELLOW  "\x1b[33m"
#define ANSI_COLOR_BLUE    "\x1b[34m"
#define ANSI_COLOR_MAGENTA "\x1b[35m"
#define ANSI_COLOR_CYAN    "\x1b[36m"
#define ANSI_COLOR_WHITE   "\x1b[37m"

#define ANSI_COLOR_BRIGHT_RED     "\x1b[31;1m"
#define ANSI_COLOR_BRIGHT_GREEN   "\x1b[32;1m"
#define ANSI_COLOR_BRIGHT_YELLOW  "\x1b[33;1m"
#define ANSI_COLOR_BRIGHT_BLUE    "\x1b[34;1m"
#define ANSI_COLOR_BRIGHT_MAGENTA "\x1b[35;1m"
#define ANSI_COLOR_BRIGHT_CYAN    "\x1b[36;1m"
#define ANSI_COLOR_BRIGHT_WHITE   "\x1b[37;1m"

#define ANSI_COLOR_RESET   "\x1b[0m"

static THREAD long FAILS = 0;
static THREAD long T2a = 0;
static THREAD long T2b = 0;
static THREAD long T2c = 0;
static THREAD long T_A1;
static THREAD long T_A2;
static THREAD long T_A3;
static THREAD long T_A4;
static THREAD long T_A5;
static THREAD long T_A6;
static THREAD long T_B1;
static THREAD long T_B2;
static THREAD long T_B3;
static THREAD long T_B4;
static THREAD long T_C1;
static THREAD long T_C2;
static THREAD long T_C3;
static THREAD long T_D1;
static THREAD long T_D2;
static THREAD long C_A1;
static THREAD long C_A2;
static THREAD long C_A3;
static THREAD long C_A4;
static THREAD long C_A5;
static THREAD long C_A6;
static THREAD long C_B1;
static THREAD long C_B2;
static THREAD long C_B3;
static THREAD long C_B4;
static THREAD long C_C1;
static THREAD long C_C2;
static THREAD long C_C3;
static THREAD long C_D1;
static THREAD long C_D2;

/* THINGS THAT DON'T BELONG */

INLINE long
FpJ_is_inf(GEN P)
{
  return signe(gel(P, 3)) == 0;
}

/* n > 1, D = divisors(n); sets L = 2*lambda(n), S = sigma(n) */
static void
lamsig(GEN D, long *pL, long *pS)
{
  pari_sp av = avma;
  long i, l = lg(D), L = 1, S = D[l-1]+1;
  for (i = 2; i < l; ++i) /* skip d = 1 */
  {
    long d = D[i], nd = D[l-i]; /* nd = n/d */
    if (d < nd) { L += d; S += d + nd; }
    else
    {
      L <<= 1; if (d == nd) { L += d; S += d; }
      break;
    }
  }
  avma = av; *pL = L; *pS = S;
}

GEN
allhclassno2(long lim)
{
  pari_sp av = avma;
  GEN VHDH, CACHE = NULL;
  const long cachestep = 1000; /* don't increase this: RAM cache thrashing */
  long r, N, cachea, cacheb, lim0 = 2, LIM = lim0 << 1;

  if (lim <= 0) lim = 5;
  r = lim&3L; if (r) lim += 4-r;
  VHDH = cgetg_block(lim/2 + 1, t_VECSMALL);
  VHDH[1] = 2;
  VHDH[2] = 3;
  for (N = 3; N <= lim0; N++) VHDH[N] = VHDH[N];
  cachea = cacheb = 0;
  for (N = LIM + 3; N <= lim; N += 4)
  {
    long s = 0, limt = usqrt(N>>2), flsq = 0, ind, t, L, S;
    GEN DN, DN2;
    {
      GEN F;
      if (N + 2 > cacheb)
      { /* update local cache (recycle memory) */
        cachea = N;
        if (cachea + 2*cachestep > lim)
          cacheb = lim+2; /* fuse last 2 chunks */
        else
          cacheb = cachea + cachestep;
        avma = av; /* FIXME: need only factor odd integers in the range */
        CACHE = vecfactoru_i(cachea, cacheb);
      }
      /* use local cache */
      F = gel(CACHE,N - cachea + 1); /* factoru(N) */
      DN = divisorsu_fact(gel(F,1), gel(F,2));
      F = gel(CACHE,N - cachea + 3); /* factoru(N+2) */
      DN2 = divisorsu_fact(gel(F,1), gel(F,2));
    }
    ind = N >> 1;
    for (t = 1; t <= limt; ++t)
    {
      ind -= (t<<2)-2; /* N/2 - 2t^2 */
      if (ind) s += VHDH[ind]; else flsq = 1;
    }
    lamsig(DN, &L,&S);
    VHDH[N >> 1] = 2*S - 3*L - 2*s + flsq;
    s = 0; flsq = 0; limt = (usqrt(N+2) - 1) >> 1;
    ind = (N+1) >> 1;
    for (t = 1; t <= limt; ++t)
    {
      ind -= t<<2; /* (N+1)/2 - 2t(t+1) */
      if (ind) s += VHDH[ind]; else flsq = 1;
    }
    lamsig(DN2, &L,&S);
    VHDH[(N+1) >> 1] = S - 3*(L >> 1) - s - flsq;
  }
  return VHDH;
}

/* ................... */

/* MACROS */

/* Assuming D < 0,
   these return the number of units in Q(sqrt(D)). */
INLINE long
D_get_wD(GEN D)
{
  if(equalis(D, -4)) return 4;
  if(equalis(D, -3)) return 6;
  return 2;
}

INLINE long
longD_get_wD(long D)
{
  if(D == -4) return 4;
  if(D == -3) return 6;
  return 2;
}

/* Dinfo contains information related to the discirminant
      D: the discriminant (D < 0)
      h: the class number associated to D
     bi: the "best invariant" for computing polclass(D, bi)
         In particular, we choose this invariant to be the one
           in which D is compatible
           and the coefficients of polclass(D, bi) are minimized
     pd: the degree of polclass
         This is usually equal to h except when the invariant
           is a double eta-quotient w_p,q and p|D and q|D.
           In this special case, the degree is h/2.
   Dfac: the prime factorization of D
         Note that D can be factored as D = q0 q1* q2* ... qn*
           where q0* = 1, 4, -4, 8
             and qi* = 1 mod 4 and |qi| is a prime
         The prime factorization is implemented as a vecsmall
           listing the indices of the qi* as they appear in
           the primelist. If q0* = 1, the first component of
           this vecsmall contains the index of q1*. Otherwise,
           it contains the index of q0*.
*/
INLINE long
Dinfo_get_longD(GEN Dinfo)
{ return gel(Dinfo, 1)[1]; }

INLINE GEN
Dinfo_get_D(GEN Dinfo)
{ return stoi(Dinfo_get_longD(Dinfo)); }

INLINE long
Dinfo_get_h(GEN Dinfo)
{ return gel(Dinfo, 1)[2]; }

INLINE long
Dinfo_get_bi(GEN Dinfo)
{ return gel(Dinfo, 1)[3]; }

INLINE long
Dinfo_get_pd(GEN Dinfo)
{ return gel(Dinfo, 1)[4]; }

INLINE GEN
Dinfo_get_Dfac(GEN Dinfo)
{ return gel(Dinfo, 2); }


/* primelist and indexlist

   primelist begins with 8, -4, -8, which we consider as "prime"
   the subsequent elements are the corresponding p^star of the
   odd primes below the indicated limit (maxsqrt) listed in
   increasing absolute value

   indexlist keeps the index of the odd primes. see tables below:

              i |   1 |   2 |   3 |   4 |   5 |   6 |   7 |   8 |   9 |  10 |  11 |
   -------------+-----+-----+-----+-----+-----+-----+-----+-----+-----+-----+-----+
   primelist[i] |   8 |  -4 |  -8 |  -3 |   5 |  -7 | -11 |  13 |  17 | -19 | -23 |

              i |   1 |   2 |   3 |   4 |   5 |   6 |   7 |   8 |   9 |  10 |  11 |
              p |   3 |   5 |   7 |   9 |  11 |  13 |  15 |  17 |  19 |  21 |  23 |
   -------------+-----+-----+-----+-----+-----+-----+-----+-----+-----+-----+-----+
   indexlist[i] |   4 |   5 |   6 | XXX |   7 |   8 | XXX |   9 |  10 | XXX |  11 |
   -------------+-----+-----+-----+-----+-----+-----+-----+-----+-----+-----+-----+
*/

/*  Input: maxsqrt
   Output: primelist containing primes whose absolute value is at most maxsqrt
*/
static GEN
ecpp_primelist_init(long maxsqrt)
{
  forprime_t T;
  GEN primelist = cgetg(maxsqrt, t_VECSMALL);
  long j = 1;
  u_forprime_init(&T, 3, ULONG_MAX);
  primelist[j] =  8; j++;
  primelist[j] = -4; j++;
  primelist[j] = -8; j++;
  while(1){
    long p = u_forprime_next(&T);
    if(p > maxsqrt) break;
    if(p == 0) break;
    if( p%4 == 3 ) p = -p;
    primelist[j] = p;
    j++;
  }
  setlg(primelist, j);
  return primelist;
}

/*  Input: p, indexlist
   Output: index of p in the primelist associated to indexlist
           notice the special case when p is even
*/
INLINE ulong
p_to_index(long p, GEN indexlist){
  if(p%2 == 0){
    if(p ==  8) return 1;
    if(p == -4) return 2;
    if(p == -8) return 3;
  }
  return uel(indexlist, (labs(p))/2 );
}

/*  Input: i, primelist
   Output: returns the ith element of primelist
*/
INLINE long
index_to_p(long i, GEN primelist){
  return primelist[i];
}

/*  Input: primelist
   Output: returns a vecsmall indicating at what index
           of primelist each odd prime occurs
*/
INLINE GEN
primelist_to_indexlist(GEN primelist){
  long i;
  long lgprimelist = lg(primelist);
  long maxprime = labs(primelist[lgprimelist-1]);
  GEN indexlist;

  if(maxprime < 8) maxprime = 8;
  indexlist = zero_zv(maxprime/2);
  for(i = 4; i < lgprimelist; i++){
    long p = labs(primelist[i]);
    uel(indexlist, p/2) = i;
  }
  return indexlist;
}

/* param contains precomputations
   needed for ecpp to function properly

   You will need to set the following variables:
   * B_d .. discriminant smoothness bound
   * u_d .. discriminant upper bound
   * u_h .. class number upper bound

   * u_t .. trial division upper bound
   * k .... batch size parameter
   * g .... bit gain requirement
   * n .... trusted number of bits

   The discriminants D < 0 to be precomputed
   must satisfy the following parameters:
   * D must be (B_d)-smooth.
   * |D| < u_d
   * h(D) < u_h
   These discriminants are arranged using sort_disclist.

   For every good D, we collect the possible
   cardinalities m for elliptic curves over F_N
   whose j-invariant is a root of the Hilbert
   class polynomial of Q(sqrt(D)) modulo N.
   We will collect at most |log2(N)/2^k|
   cardinalities before proceeding to the next
   phase.

   After this, we will attempt to express the m's
   we found as
     m = q s_1 s_2 s_3 ... s_n
   such that
     * q > (N^1/4 + 1)^2
     * q is pseudoprime
     * s_i < u_t for all i
     * log2(m) - log2(q) > g
   If none of the m's can be expressed this way,
   we start collecting m's again.

   At this point, we should have q, which is a
     pseudoprime. If q < 2^n then we do not find
     a certificate for it anymore.
*/

INLINE ulong
ecpp_param_get_maxsqrt(GEN param)
{ return umael3(param, 1, 1, 1); }

INLINE ulong
ecpp_param_get_maxdisc(GEN param)
{ return umael3(param, 1, 1, 2); }

INLINE ulong
ecpp_param_get_maxpcdg(GEN param)
{ return umael3(param, 1, 1, 3); }

INLINE GEN
ecpp_param_get_primelist(GEN param)
{ return gmael3(param, 1, 2, 1); }

INLINE ulong
ecpp_param_get_primelistlen(GEN param)
{ return lg(ecpp_param_get_primelist(param))-1; }

INLINE GEN
ecpp_param_get_disclist_raw(GEN param)
{ return gmael(param, 1, 3); }

INLINE ulong
ecpp_param_get_disclistlen(GEN param)
{ return lg(ecpp_param_get_disclist_raw(param))-1; }

INLINE GEN
ecpp_param_get_disclist(GEN param)
{
  long i;
  GEN disclist = ecpp_param_get_disclist_raw(param);
  long lgdisclist = lg(disclist);
  GEN ret = cgetg(lgdisclist, t_VECSMALL);
  for(i = 1; i < lgdisclist; i++) uel(ret, i) = umael3(disclist, i, 1, 1);
  return ret;
}

INLINE long
ecpp_param_get_trustbits(GEN param)
{ return umael(param, 2, 1); }

INLINE long
ecpp_param_get_bitgain(GEN param)
{ return umael(param, 2, 2); }

INLINE long
ecpp_param_get_tdivbd(GEN param)
{ return umael3(param, 3, 1, 1); }

INLINE long
ecpp_param_get_log2bsize(GEN param)
{ return umael3(param, 3, 1, 2); }

INLINE GEN
ecpp_param_get_primorial_vec(GEN param)
{ return gmael(param, 3, 2); }

INLINE GEN
ecpp_param_get_primorial(GEN param, long v)
{
  GEN primorial_vec = ecpp_param_get_primorial_vec(param);
  return gel(primorial_vec, v);
}

INLINE void
ecpp_param_set_maxdisc(GEN param, ulong x)
{ umael3(param, 1, 1, 2) = x; }

INLINE void
ecpp_param_set_maxpcdg(GEN param, ulong x)
{ umael3(param, 1, 1, 3) = x; }

static GEN
ecpp_disclist_init(long maxsqrt, long maxdisc, GEN primelist);

INLINE void
ecpp_param_set_disclist(GEN param)
{
  long maxsqrt = ecpp_param_get_maxsqrt(param);
  long maxdisc = ecpp_param_get_maxdisc(param);
  GEN primelist = ecpp_param_get_primelist(param);
  gmael(param, 1, 3) = ecpp_disclist_init(maxsqrt, maxdisc, primelist);
}

INLINE void
ecpp_param_set_trustbits(GEN param, ulong x)
{ umael(param, 2, 1) = x; }

INLINE void
ecpp_param_set_bitgain(GEN param, ulong x)
{ umael(param, 2, 2) = x; }

// INLINE GEN
// primorial_vec(ulong x)
// {
//   pari_sp av = avma;
//   GEN ret = mkvecn(1, zv_prod_Z(primes_upto_zv(x)));
//   return gerepilecopy(av, ret);
// }
// ? v=vector(16,i,2);tree=ZV_producttree(v);a=15;b=1;for(i=0,#tree,if(a%2!=0,if(i==0,b*=(v[a]),if(a!=0,b*=(tree[i][a]))));a\=2);b

GEN
producttree_find_partialprod(GEN tree, GEN v, ulong a){
  GEN b = gen_1;
  long i;
  long lgtree = lg(tree);
  for(i = 0; i < lgtree; i++){
    if(a%2 != 0){
      if(i==0) b = muliu(b, uel(v, a));
      else b = mulii(b, gmael(tree, i, a));
    }
    a/=2;
  }
  return b;
}

GEN
primorial_vec(ulong x)
{
  pari_sp av = avma;
  GEN v = primes_upto_zv(1UL << x);
  GEN tree = ZV_producttree(v);
  switch(x){
    case 22: return gerepilecopy(av, mkvec(producttree_find_partialprod(tree, v, 295947))); break;
    case 23: return gerepilecopy(av, mkvec2(producttree_find_partialprod(tree, v, 295947), producttree_find_partialprod(tree, v, 564163))); break;
    case 24: return gerepilecopy(av, mkvec3(producttree_find_partialprod(tree, v, 295947), producttree_find_partialprod(tree, v, 564163), producttree_find_partialprod(tree, v, 1077871))); break;
    case 25: return gerepilecopy(av, mkvec4(producttree_find_partialprod(tree, v, 295947), producttree_find_partialprod(tree, v, 564163), producttree_find_partialprod(tree, v, 1077871), producttree_find_partialprod(tree, v, 2063689))); break;
    case 26: return gerepilecopy(av, mkvec5(producttree_find_partialprod(tree, v, 295947), producttree_find_partialprod(tree, v, 564163), producttree_find_partialprod(tree, v, 1077871), producttree_find_partialprod(tree, v, 2063689), producttree_find_partialprod(tree, v, 3957809))); break;
    default: pari_err_BUG("primorial_vec"); break;
  }
  return NULL;
}

INLINE void
ecpp_param_set_tdivbd(GEN param, ulong x)
{
  umael3(param, 3, 1, 1) = x;
  gmael(param, 3, 2) = primorial_vec(x);
}

INLINE void
ecpp_param_set_log2bsize(GEN param, ulong x)
{ umael3(param, 3, 1, 2) = x; }

/* NDinfomqg contains
   N, as in the theorem in ??ecpp
   Dinfo, as discussed in the comment about Dinfo
   m, as in the theorem in ??ecpp
   q, as in the theorem in ??ecpp
   g, a quadratic non-residue modulo N
*/

INLINE GEN
NDinfomqg_get_N(GEN x)
{ return gel(x,1); }

INLINE GEN
NDinfomqg_get_Dinfo(GEN x)
{ return gel(x,2); }

INLINE GEN
NDinfomqg_get_D(GEN x)
{ return Dinfo_get_D(NDinfomqg_get_Dinfo(x)); }

INLINE long
NDinfomqg_get_longD(GEN x)
{ return itos(NDinfomqg_get_D(x)); }

INLINE GEN
NDinfomqg_get_m(GEN x)
{ return gel(x,3); }

INLINE GEN
NDinfomqg_get_q(GEN x)
{ return gel(x,4); }

INLINE GEN
NDinfomqg_get_g(GEN x)
{ return gel(x,5); }

/* COMPARATOR FUNCTIONS */

static int
sort_disclist(void *data, GEN x, GEN y){
  long d1, h1, bi1, pd1, hf1, wD1, d2, h2, bi2, pd2, hf2, wD2;
  if(data != NULL) return itos(closure_callgen2( (GEN)data, x, y) );

  d1 = Dinfo_get_longD(x); /* discriminant */
  h1 = Dinfo_get_h(x); /* class number */
  bi1 = Dinfo_get_bi(x); /* best invariant */
  pd1 = Dinfo_get_pd(x); /* degree of polclass */
  hf1 = modinv_height_factor(bi1); /* height factor */
  wD1 = longD_get_wD(d1); /* number of units */
  d2 = Dinfo_get_longD(y);
  h2 = Dinfo_get_h(y);
  bi2 = Dinfo_get_bi(y);
  pd2 = Dinfo_get_pd(y);
  hf2 = modinv_height_factor(bi2);
  wD2 = longD_get_wD(d2);

  /* higher number of units means more elliptic curves to try */
  if(wD1 != wD2) return wD2 > wD1 ? 1 : -1;
  /* lower polclass degree is better because of faster computation of roots modulo N */
  if(pd1 != pd2) return pd1 > pd2 ? 1 : -1;
  /* lower class number is better because of higher probability of passing cornacchia step */
  if(h1 != h2) return h1 > h2 ? 1 : -1;
  /* higher height factor is better because polclass would have lower coefficients */
  if(hf1 != hf2) return hf2 > hf1 ? 1 : -1;
  /* "higher" discriminant is better since its absolute value is lower */
  if(d1 != d2) return d2 > d1 ? 1 : -1;

  return 0;
}

static int
sort_NDmq_by_D(void *data, GEN x, GEN y)
{
  long d1 = NDinfomqg_get_longD(x);
  long d2 = NDinfomqg_get_longD(y);
  return d2 > d1 ? 1 : -1;
}

static int
sort_Dmq_by_q(void *data, GEN x, GEN y)
{
  GEN q1 = gel(x, 3);
  GEN q2 = gel(y, 3);
  return cmpii(q1, q2);
}

static int
sort_Dmq_by_cnum(void *data, GEN x, GEN y)
{
  ulong h1 = umael3(x, 1, 1, 2);
  ulong h2 = umael3(y, 1, 1, 2);
  if(h1 != h2) return h1 > h2 ? 1 : -1;
  else return sort_Dmq_by_q(data, x, y);
}

long
ecpp_param_get(GEN param, long i)
{
  switch(i){
    case 1: return ecpp_param_get_maxsqrt(param);
    case 2: return ecpp_param_get_maxdisc(param);
    case 3: return ecpp_param_get_maxpcdg(param);
    case 4: return 0;
    case 5: return ecpp_param_get_log2bsize(param);
    case 6: return ecpp_param_get_tdivbd(param);
    case 7: return ecpp_param_get_bitgain(param);
    case 8: return ecpp_param_get_trustbits(param);
  }
  pari_err_FLAG("ecppget");
  return -1; /* LCOV_EXCL_LINE */
}

/*  Input: param
   Output: a vector x such that ecpp_param_set_all(x) = param
*/
GEN
ecpp_param_get_all(GEN param)
{
  long i;
  pari_sp av = avma;
  GEN ret = cgetg(9, t_VECSMALL);
  for(i = 1; i <= 8; i++) uel(ret, i) = ecpp_param_get(param, i);
  return gerepilecopy(av, ret);
}

GEN
ecpp_param_get_vec(GEN param, long i)
{
  switch(i){
    case 1: return ecpp_param_get_primelist(param);
    case 2: return ecpp_param_get_disclist(param);
    case 3: return ecpp_param_get_primorial_vec(param);
  }
  pari_err_FLAG("ecppgetvec");
  /* LCOV_EXCL_LINE */ return NULL;
}

static void
ecpp_param_set_maxsqrt(GEN param, long x)
{
  umael3(param, 1, 1, 1) = x;
  gmael3(param, 1, 2, 1) = ecpp_primelist_init(x);
}

static GEN
ecpp_disclist_init(long maxsqrt, long maxdisc, GEN primelist)
{
  pari_sp av = avma;
  long i, p;
  forprime_t T;
  GEN Harr = allhclassno2(maxdisc); /* table of class numbers*/
  GEN ev, od; /* ev: D = 0 mod 4; od: D = 1 mod 4 */
  GEN indexlist = primelist_to_indexlist(primelist); /* for making Dfac */
  GEN merge; /* return this */
  long lenv = maxdisc/4; /* max length of od/ev FIXME: ev can have length maxdisc/8 */
  long lgmerge; /* length of merge */
  long N; /* maximum number of positive prime factors */
  long u = 0; /* keeps track of size of merge */
  long u3 = 1, u4 = 1; /* keeps track of size of od/ev */

  /* tuning paramaters blatantly copied from vecfactoru */
  if (maxdisc < 510510UL) N = 7;
  else if (maxdisc < 9699690UL) N = 8;
  #ifdef LONG_IS_64BIT
    else if (maxdisc < 223092870UL) N = 9;
    else if (maxdisc < 6469693230UL) N = 10;
    else if (maxdisc < 200560490130UL) N = 11
      ;
    else if (maxdisc < 7420738134810UL) N = 12;
    else if (maxdisc < 304250263527210UL) N = 13;
    else N = 16; /* don't bother */
  #else
    else N = 9;
  #endif

  /* class number computations */
  Harr[1] = Harr[2] = 6;

  /* initialization */
  od = cgetg(lenv + 1, t_VEC);
  ev = cgetg(lenv + 1, t_VEC);

  /* od[i] holds Dinfo of -(4*i-1)
     ev[i] holds Dinfo of -(4*i)   */
  for(i = 1; i <= lenv; i++){
    long h;
    long x = 1;
    h = Harr[2*i-1]/6; /* class number of -(4*i-1) */
    gel(od, i) = mkvec2( mkvecsmall4(1, h, 0, h), vecsmalltrunc_init(N) );
    switch(i&7){
      case 0:
      case 4: {x = 0;} break;
      case 2: {x = -8;} break;
      case 6: {x = 8;} break;
      default: {x = -4;} break;
    }
    h = Harr[2*i]/6; /* class number of -(4*i) */
    gel(ev, i) = mkvec2( mkvecsmall4(x, h, 0, h), vecsmalltrunc_init(N) );
    vecsmalltrunc_append(gmael(ev, i, 2), p_to_index(x, indexlist));
  }

  /* sieve part */
  u_forprime_init(&T, 3, maxsqrt);
  while ( (p = u_forprime_next(&T)) )
  {
    long s = 0; /* sp = number we're looking at, detects nonsquarefree numbers */
    long t = 0; /* points to which number we're looking at */
    long q = 1; /* p^star */
    long tod = 0; /* starting t for od */
    long tev = 0; /* starting t for ev */
    switch(p&3){
      case 1: {q = p; s = 3; tod = (s*p+1)/4; tev = p;} break;
      case 3: {q = -p; s = 1; tod = (s*p+1)/4; tev = p;} break;
    }
    for(t = tod; t <= lenv; t += p){
      if(s%p != 0 && umael3(od, t, 1, 1) != 0){
        u++;
        umael3(od, t, 1, 1) *= q;
        vecsmalltrunc_append( gmael(od, t, 2), p_to_index(q, indexlist) );
      }else{
        umael3(od, t, 1, 1) = 0;
      }
      s += 4;
    }
    s = 4;
    for(t = tev; t <= lenv; t += p){
      if(s%p != 0 && umael3(ev, t, 1, 1) != 0){
        u++;
        umael3(ev, t, 1, 1) *= q;
        vecsmalltrunc_append( gmael(ev, t, 2), p_to_index(q, indexlist) );
      }else{
        umael3(ev, t, 1, 1) = 0;
      }
      s += 4;
    }
  }

  /* merging the two arrays */
  merge = cgetg(u+1, t_VEC);
  lgmerge = 0;
  while(1){
    long o3, o4;
    if(u3 > lenv && u4 > lenv) break;
    o3 = -1;
    o4 = -1;
    if(u3 <= lenv){
      o3 = umael3(od, u3, 1, 1);
      if(o3 != -4*u3+1) {u3++; continue;}
    }
    if(u4 <= lenv){
      o4 = umael3(ev, u4, 1, 1);
      if(o4 != -4*u4) {u4++; continue;}
    }
    if(o3 == -1) {
      gel(merge, ++lgmerge) = gel(ev, u4++);
      continue;
    }
    if(o4 == -1) {
      gel(merge, ++lgmerge) = gel(od, u3++);
      continue;
    }
    if(o3 > o4){
      gel(merge, ++lgmerge) = gel(od, u3++);
    }else{
      gel(merge, ++lgmerge) = gel(ev, u4++);
    }
  }
  setlg(merge, lgmerge);
  /* filling in bestinv [1][3] and poldegree [1][4] */
  for(i = 1; i < lgmerge; i++){
    long D = umael3(merge, i, 1, 1);
    long h = umael3(merge, i, 1, 2);
    long modinv = umael3(merge, i, 1, 3) = disc_best_modinv(D);
    long p1 = 1, p2 = 1;
    if( modinv_degree(&p1, &p2, modinv) && (-D)%p1 == 0 && (-D)%p2 == 0 ) umael3(merge, i, 1, 4) = h/2;
  }
  merge = gen_sort(merge, NULL, &sort_disclist);
  return gerepilecopy(av, merge);
}

/*  Input: a vector x of length 8
                  C var name ............. notation
           x[1] = maxsqrt ..................... B_D
           x[2] = maxdisc ..................... u_D
           x[3] = maxpcdg ..................... u_h
           x[4] = 0 ................ sentinel value
           x[5] = log2bsize ..................... k
           x[6] = tdivbd ...................... u_t
           x[7] = bitgain ....................... g
           x[8] = trustbits ..................... n
   Output: vector param of precomputations
           param[1][1] = [x[1], x[2], x[3], 0, #param[1][2][1], #param[1][3]]
           param[1][2] = [ Vecsmall with the list of primes ]
           param[1][3] = vector whose elements are Dinfos, sorted by disclist
           param[2]    = [x[8], x[7]]
           param[3][1] = [x[6], x[5]]
           param[3][2] = primorial vec (to be edited)
*/
GEN
ecpp_param_set_all(GEN x)
{
  pari_sp av = avma;
  GEN p_disc = mkvec3(zero_zv(3), zerovec(1), zerovec(2));
  GEN p_bits = zero_zv(2);
  GEN p_tridiv = mkvec2(zero_zv(2), gen_0);
  GEN p_all = mkvec3(p_disc, p_bits, p_tridiv);
  if(x != NULL){
    long i;
    for(i = 1; i <= 8; i++){
      if(typ(x) == t_VEC)      ecpp_param_set(p_all, i, itos(gel(x, i)));
      if(typ(x) == t_VECSMALL) ecpp_param_set(p_all, i,      uel(x, i) );
    }
  }
  return gerepilecopy(av, p_all);
}

GEN
ecpp_param_set_new(GEN x, GEN tuning)
{
  pari_sp av = avma;
  GEN p_disc = mkvec3(zero_zv(3), zerovec(1), zerovec(2));
  GEN p_bits = zero_zv(2);
  GEN p_tridiv = mkvec2(zero_zv(2), gen_0);
  GEN p_all = mkvec4(p_disc, p_bits, p_tridiv, tuning);
  if(x != NULL){
    long i;
    for(i = 1; i <= 8; i++){
      if(typ(x) == t_VEC)      ecpp_param_set(p_all, i, itos(gel(x, i)));
      if(typ(x) == t_VECSMALL) ecpp_param_set(p_all, i,      uel(x, i) );
    }
  }
  return gerepilecopy(av, p_all);
}

void
ecpp_param_set(GEN param, long i, long x)
{
  if(typ(param) != t_VEC && lg(param) == 6) pari_err_TYPE("ecppset", param);
  switch(i){
    case 1:
      if(ecpp_param_get_maxsqrt(param) == 0) ecpp_param_set_maxsqrt(param, x);
      break;
    case 2:
      ecpp_param_set_maxdisc(param, x);
      break;
    case 3:
      ecpp_param_set_maxpcdg(param, x);
      break;
    case 4:
      ecpp_param_set_disclist(param);
      break;
    case 5:
      ecpp_param_set_log2bsize(param, x);
      break;
    case 6:
      ecpp_param_set_tdivbd(param, x);
      break;
    case 7:
      ecpp_param_set_bitgain(param, x);
      break;
    case 8:
      ecpp_param_set_trustbits(param, x);
      break;
    default:
      pari_err_FLAG("ecppset");
  }
}

/* cert contains [N, t, s, a4, [x, y]] as documented in ??ecpp
   the following information can be obtained:
   D = squarefreepart(t^2-4N)
   m = (N+1-t)
   q = m/s
   a6 = y^3 - x^2 - a4*x
   J = use formula
*/
INLINE GEN
cert_get_N(GEN x)
{ return gel(x,1); }

INLINE GEN
cert_get_t(GEN x)
{ return gel(x,2); }

INLINE GEN
cert_get_D(GEN x)
{
  GEN N = cert_get_N(x);
  GEN t = cert_get_t(x);
  GEN t2m4N = subii(sqri(t), shifti(N, 2));
  return coredisc(t2m4N);
}

INLINE GEN
cert_get_m(GEN x)
{
  GEN N = cert_get_N(x);
  GEN t = cert_get_t(x);
  return subii(addiu(N, 1), t);
}

INLINE GEN
cert_get_s(GEN x)
{
  return gel(x,3);
}

INLINE GEN
cert_get_q(GEN x)
{
  GEN m = cert_get_m(x);
  GEN s = cert_get_s(x);
  return diviiexact(m, s);
}

INLINE GEN
cert_get_a4(GEN x)
{
  return gel(x, 4);
}

INLINE GEN
cert_get_P(GEN x)
{
  return gel(x, 5);
}

INLINE GEN
cert_get_x(GEN x)
{
  return gel(cert_get_P(x), 1);
}

INLINE GEN
cert_get_a6(GEN z)
{
  GEN N = cert_get_N(z);
  GEN a = cert_get_a4(z);
  GEN P = cert_get_P(z);

  GEN x = gel(P, 1);
  GEN y = gel(P, 2);
  GEN yy = Fp_sqr(y, N);
  GEN xx = Fp_sqr(x, N);
  GEN xxpa = Fp_add(xx, a, N);
  GEN xxxpax = Fp_mul(x, xxpa, N);
  GEN yymxxxmax = Fp_sub(yy, xxxpax, N);
  return yymxxxmax;
}

INLINE GEN
cert_get_E(GEN x)
{
  GEN a = cert_get_a4(x);
  GEN b = cert_get_a6(x);
  return mkvec2(a, b);
}

INLINE GEN
cert_get_J(GEN x)
{
  GEN N = cert_get_N(x);
  GEN a = cert_get_a4(x);
  GEN b = cert_get_a6(x);
  return Fp_ellj(a, b, N);
}

/* "Twist factor"
   Does not cover J = 0, 1728 */
static GEN
FpE_get_lambda(GEN a, GEN b, GEN A, GEN B, GEN N)
{
  GEN aB = Fp_mul(a, B, N);
  GEN bA = Fp_mul(b, A, N);
  return Fp_div(aB, bA, N);
}

/*  Input: J, N
   Output: [a, b]
           a = 3*J*(1728-J)   mod N
           b = 2*J*(1728-J)^2 mod N
*/
static GEN
Fp_ellfromj(GEN j, GEN N)
{
  GEN k, kk, jk, a, b;
  j = Fp_red(j, N);
  if( isintzero(j) ) return mkvec2(gen_0, gen_1);
  if( equalii(Fp_red(stoi(1728), N), j) ) return mkvec2(gen_1, gen_0);
  k = Fp_sub(stoi(1728), j, N);
  kk = Fp_sqr(k, N);
  jk = Fp_mul(j, k, N);
  a = Fp_mulu(jk, 3, N);
  b = Fp_mulu(Fp_mul(j, kk, N), 2, N);
  return mkvec2(a, b);
}

static GEN
cert_get_lambda(GEN x)
{
  GEN N, J, a, b, A, B, AB;
  J = cert_get_J(x);
  N = cert_get_N(x);
  a = cert_get_a4(x);
  b = cert_get_a6(x);
  AB = Fp_ellfromj(J, N);
  A = gel(AB, 1);
  B = gel(AB, 2);
  return FpE_get_lambda(a, b, A, B, N);
}

/* Solves for T such that if
   [A, B] = [3*J*(1728-J), 2*J*(1728-J)^2]
   and you let
   L = T^3 + A*T + B
   A = A*L^2
   B = B*L^3
   then
   x == TL
   y == L^2
*/
static GEN
cert_get_T(GEN z)
{
  GEN N = cert_get_N(z);
  GEN P = cert_get_P(z);
  GEN x = gel(P, 1);
  GEN l = cert_get_lambda(z); /* l = 1/L */
  GEN T = Fp_mul(x, l, N);
  return T;
}

/* database for all invariants
   stolen from Hamish's code
*/
static GEN
polmodular_db_init_allinv(void)
{
  GEN ret1;
  GEN ret2 = cgetg(39+1, t_VEC);
  enum { DEFAULT_MODPOL_DB_LEN = 32 };
  long i;
  for(i = 1; i < lg(ret2); i++){
    gel(ret2, i) = zerovec_block(DEFAULT_MODPOL_DB_LEN);
  }
  ret1 = zerovec_block(DEFAULT_MODPOL_DB_LEN);
  return mkvec2(ret1, ret2);
}

/*  Input: a discriminant D and a database of previously computed modular polynomials,
   Output: polclass(D,disc_best_modinv(D))
*/
static GEN
D_polclass(GEN D, GEN *db)
{
  GEN HD;
  long inv = disc_best_modinv(itos(D));
  GEN tmp_db = mkvec2(gel(*db, 1), gmael(*db, 2, inv));
  if(inv == 0) tmp_db = mkvec2(gel(*db, 1), gen_0);
  HD = polclass0( itos(D), inv, 0, &tmp_db);
  gel(*db, 1) = gel(tmp_db, 1);
  if(inv != 0) gmael(*db, 2, inv) = gel(tmp_db, 2);
  return HD;
}

/*  Input: N, Dinfo, a root rt mod N of polclass(D,disc_best_modinv(D))
   Output: a root J mod N of polclass(D)
*/
INLINE GEN
NDinfor_find_J(GEN N, GEN Dinfo, GEN rt)
{
  long inv = Dinfo_get_bi(Dinfo);
  return Fp_modinv_to_j(rt, inv, N);
}

INLINE long
NmqEP_check(GEN N, GEN m, GEN q, GEN E, GEN P, GEN s)
{
  GEN a = gel(E, 1);
  GEN mP, sP;
  sP = FpJ_mul(P, s, a, N);
  if( FpJ_is_inf(sP) ) return 0;
  mP = FpJ_mul(sP, q, a, N);
  if( FpJ_is_inf(mP) ) return 1;
  return 0;
}

/* This finds an elliptic curve E modulo N and a point P on E
     which corresponds to the ith element of the certificate.
   It uses the corresponding N, D, m, q, J obtained in previous steps.

   All computations are to be done modulo N unless stated otherwise.
*/

/* g is a quadratic and cubic non-residue modulo N */
static GEN
j0_find_g(GEN N)
{
  while(1){
    GEN g = randomi(N);
    if( kronecker(g, N) != -1) continue;
    if( isint1(Fp_pow(g, diviuexact(subiu(N, 1), 3), N)) ) continue;
    return g;
  }
}

static GEN
random_FpJ(GEN A, GEN B, GEN N){
  GEN P = random_FpE(A, B, N);
  return FpE_to_FpJ(P);
}

static GEN
NDinfomqgJ_find_EP(GEN N, GEN D, GEN m, GEN q, GEN g, GEN J, GEN s)
{
  long i;
  GEN gg;
  GEN E = Fp_ellfromj(J, N);
  GEN A = gel(E, 1);
  GEN B = gel(E, 2);
  GEN P = random_FpJ(A, B, N);
  if( NmqEP_check(N, m, q, E, P, s) ) return mkvec2(E, P);
  switch( D_get_wD(D) ){
    case 2:
      gg = Fp_sqr(g, N);
      A = Fp_mul(A, gg, N); /* Ag^2 */
      B = Fp_mul(Fp_mul(B, gg, N), g, N); /* Bg^3 */
      E = mkvec2(A, B);
      P = random_FpJ(A, B, N);
      if( NmqEP_check(N, m, q, E, P, s) ) return mkvec2(E, P);
      else return NDinfomqgJ_find_EP(N, D, m, q, g, J, s);
    case 4:
      for(i = 1; i < 4; i++){
        A = Fp_mul(A, g, N); /* Ag */
        E = mkvec2(A, B);
        P = random_FpJ(A, B, N);
        if( NmqEP_check(N, m, q, E, P, s) ) return mkvec2(E, P);
      }
      return NDinfomqgJ_find_EP(N, D, m, q, g, J, s);
    case 6:
      B = Fp_mul(B, g, N); /* Bg */
      E = mkvec2(A, B);
      P = random_FpJ(A, B, N);
      if( NmqEP_check(N, m, q, E, P, s) ) return mkvec2(E, P);
      g = j0_find_g(N);
      for(i = 1; i < 6; i++){
        B = Fp_mul(B, g, N); /* Bg */
        if(i % 3 == 0) continue;
        E = mkvec2(A, B);
        P = random_FpJ(A, B, N);
        if( NmqEP_check(N, m, q, E, P, s) ) return mkvec2(E, P);
      }
      return NDinfomqgJ_find_EP(N, D, m, q, g, J, s);
  }
  pari_err(e_BUG, "NDinfomqgJ_find_EP");
  return NULL;
}

/* This uses the unravelled [N, D, m, q] in step 1
   to find the appropriate j-invariants
   to be used in step 3.
   T2v is a timer used.
   Step 2 is divided into three substeps 2a, 2b, 2c. */
static GEN
ecpp_step2(GEN step1)
{
  long j;
  pari_timer C1, C2, C3, D1, D2;
  GEN perm = gen_indexsort(step1, NULL, &sort_NDmq_by_D);
  GEN step2 = cgetg(lg(step1), t_VEC);
  GEN HD = NULL;
  GEN Dprev = gen_0;
  GEN db = polmodular_db_init_allinv();


  for(j = 1; j < lg(step2); j++){

    long i = uel(perm, j);
    GEN NDinfomqg_i = gel(step1, i);

    GEN N = NDinfomqg_get_N(NDinfomqg_i);
    GEN Dinfo = NDinfomqg_get_Dinfo(NDinfomqg_i);
    GEN D = NDinfomqg_get_D(NDinfomqg_i);
    GEN m = NDinfomqg_get_m(NDinfomqg_i);
    GEN q = NDinfomqg_get_q(NDinfomqg_i);
    GEN g = NDinfomqg_get_g(NDinfomqg_i);
    GEN J, t, s, a4, P, EP, rt;

    long time_temp;

    /* C1: Find the appropriate class polynomial modulo N. */
    timer_start(&C1);
    if(!equalii(D, Dprev)) HD = D_polclass(D, &db);
    time_temp = timer_delay(&C1);
    T_C1 += time_temp;
    C_C1 ++;

    dbg_mode() err_printf(ANSI_COLOR_BRIGHT_GREEN "\n[ %3d | %4ld bits]" ANSI_COLOR_RESET, i, expi(N));
    dbg_mode() err_printf(ANSI_COLOR_GREEN "      D = %8Ps  poldeg = %4ld" ANSI_COLOR_RESET, D, degpol(HD));
    dbg_mode() if(equalii(D, Dprev)) err_printf("  %8ld", time_temp);
    dbg_mode() if(!equalii(D, Dprev)) err_printf(ANSI_COLOR_BRIGHT_WHITE "  %8ld" ANSI_COLOR_RESET, time_temp);

    /* C2: Find a root modulo N of the polynomial obtained in the previous step. */
    timer_start(&C2);
    rt = FpX_oneroot_split(HD, N);
    time_temp = timer_delay(&C2);
    T_C2 += time_temp;
    C_C2 ++;

    dbg_mode() err_printf("  %8ld", time_temp);

    /* C3: Convert the root obtained from the previous step into the appropriate j-invariant. */
    timer_start(&C3);
    J = NDinfor_find_J(N, Dinfo, rt);
    time_temp = timer_delay(&C3);
    T_C3 += time_temp;
    C_C3 ++;

    dbg_mode() err_printf("  %8ld", time_temp);

    /* D1: Find an elliptic curve E with a point P satisfying the theorem. */
    timer_start(&D1);
    s = diviiexact(m, q);
    EP = NDinfomqgJ_find_EP(N, D, m, q, g, J, s);
    time_temp = timer_delay(&D1);
    T_D1 += time_temp;
    C_D1 ++;

    dbg_mode() err_printf("  %8ld", time_temp);

    /* D2: Compute for t and s */
    timer_start(&D2);
    t = subii(addiu(N, 1), m); /* t = N+1-m */
    a4 = gmael(EP, 1, 1);
    P = FpJ_to_FpE(gel(EP, 2), N);
    time_temp = timer_delay(&D2);
    T_D2 += time_temp;
    C_D2 ++;

    dbg_mode() err_printf("  %8ld", time_temp);

    gel(step2, i) = mkvec5(N, t, s, a4, P);

    Dprev = D;
  }

  return step2;
}
/* end of functions for step 2 */

/* start of functions for step 1 */

/* start of macros for step 1 */

/* earlyabort_pcdg is used when the downrun is told to NOT persevere
   it returns TRUE (i.e. do an early abort) if the polynomial degree
     of the discriminant in Dinfo[i] is larger than the param maxpcdg.
*/
INLINE long
earlyabort_pcdg(GEN param, long maxpcdg, long* depth, long i)
{
  GEN x = ecpp_param_get_disclist_raw(param);
  GEN Dinfo = gel(x, i);
  long pd = Dinfo_get_pd(Dinfo);
  return (pd > maxpcdg);
}

/*  Input: vector whose components are [D, m]
   Output: vector whose components are m
*/
static GEN
Dmvec_to_mvec(GEN Dmvec)
{
  long lgmvec = lg(Dmvec);
  GEN mvec = cgetg(lgmvec, t_VEC);
  long i;
  for(i = 1; i < lgmvec; i++) gel(mvec, i) = gmael(Dmvec, i, 2);
  return mvec;
}

/*  Input: vector v whose components are [D, m], vector w whose components are q
   Output: vector whose components are [D, m, q]
*/
static GEN
Dmvec_qvec_to_Dmqvec(GEN Dmvec, GEN qvec)
{
  long lgDmqvec = lg(Dmvec);
  GEN Dmqvec = cgetg(lgDmqvec, t_VEC);
  long i;
  for(i = 1; i < lgDmqvec; i++){
    GEN D = gmael(Dmvec, i, 1);
    GEN m = gmael(Dmvec, i, 2);
    GEN q = gel(qvec, i);
    gel(Dmqvec, i) = mkvec3(D, m, q);
  }
  return Dmqvec;
}


/*  Input: vector whose components are [D, m, q]
   Output: vector whose components are q
*/
GEN
Dmqvec_to_qvec(GEN Dmqvec)
{
  long lgqvec = lg(Dmqvec);
  GEN qvec = cgetg(lgqvec, t_VEC);
  long i;
  for(i = 1; i < lgqvec; i++){
    gel(qvec, i) = gmael(Dmqvec, i, 3);
  }
  return qvec;
}

/* This initializes sqrtlist as a vector [A, B]
     where A is a t_VEC of gen_0's
       and B is a t_VECSMALL of 0's,
   both of which are as long as primelist. */
INLINE void
primelist_sqrtlist_init(GEN primelist, GEN *sqrtlist)
{
  long l = lg(primelist)-1;
  *sqrtlist = mkvec2(zerovec(l), zero_zv(l));
}

/* This returns the square root modulo N
     of the ith entry of the primelist.
   If this square root is already available on sqrtlist,
     then simply return it.
   Otherwise, compute it, save it and return it.
   y is a quadratic non-residue that is needed
     somehow in the algorithm for taking square roots modulo N.
*/
static GEN
p_find_primesqrt(GEN N, GEN primelist, GEN sqrtlist, long i, GEN g)
{
  long p = uel(primelist, i);
  if( isintzero(gmael(sqrtlist,1,i)) ){
    /* A4: Get the square root of a prime factor of D. */
    pari_timer A4;
    timer_start(&A4);
    gmael(sqrtlist, 1, i) = Fp_sqrt_i(stoi(p), g, N); /* NULL if invalid. */
    T_A4 += timer_delay(&A4);
    C_A4 ++;
  }
  return gmael(sqrtlist, 1, i);
}

/* This finds the legit square root of D modulo N where D is the discriminant in Dinfo.
   This algorithm finds the square root modulo N of each prime p dividing D.
   It then assembles the actual square root of D by multiplying the prime square roots.
*/
static GEN
D_find_discsqrt(GEN N, GEN param, GEN Dinfo, GEN sqrtlist, GEN g)
{
  GEN discsqrt = gen_1;
  GEN Dfac = Dinfo_get_Dfac(Dinfo);
  long lgDfac = lg(Dfac);
  long i;
  GEN primelist = ecpp_param_get_primelist(param);
  for(i = 1; i < lgDfac; i++){
    GEN sqrtfi = p_find_primesqrt(N, primelist, sqrtlist, uel(Dfac, i), g);
    if(sqrtfi == NULL) return NULL; /* Only happens when N is composite. */
    discsqrt = Fp_mul(discsqrt, sqrtfi, N);
  }
  return discsqrt;
}

/* Given a solution U, V to U^2 + |D|V^2 = 4N, this find all the possible
     cardinalities of the elliptic curves over the finite field F_N
     whose endomorphism ring is isomorphic to the maximal order
     in the imaginary quadratic number field K = Q(sqrt(D)). ???
*/
static GEN
NUV_find_mvec(GEN N, GEN U, GEN V, long wD)
{
  pari_sp av = avma;
  GEN Nplus1 = addiu(N, 1);
  GEN m;
  GEN u = U;
  GEN mvec = cgetg(wD + 1, t_VEC);
  long i;
  for(i = 0; i < wD; i++){
    if(i%2 == 0){
      if(wD == 4 && i==2) u = shifti(V, 1);
      if(wD == 6 && i==2) u = shifti(submuliu(U, V, 3), -1);
      if(wD == 6 && i==4) u = shifti(addmuliu(U, V, 3), -1);
      m = addii(Nplus1, u);
    }else{
      m = subii(Nplus1, u);
    }
    gel(mvec, i + 1) = m;
  }
  gerepileall(av, 1, &mvec);
  return mvec;
}

/* This populates Dmbatch with Dmvec's -- vectors whose components are of the form [D, m],
     where m is a cardinalities of an elliptic curve with endomorphism ring isomorphic to
     the maximal order of the imaginary quadratic number field K = Q(sqrt(D)).
   It returns 0 if:
     * D (of Dinfo) is not a quadratic residue mod N
     * Any of the p* dividing D is not a quadratic residue mod N
     * Cornacchia cannot find a solution U^2 + |D|V^2 = 4N.
   Otherwise, it returns the number of cardinalities added to Dmbatch.
   Moreover, if N is determined to be composite, it sets failflag to 1.
   Finally, sqrtlist and y are used to help compute the square root modulo N of D+.
*/
static long
D_collectcards(GEN N, GEN param, GEN Dinfo, GEN sqrtlist, GEN g, GEN Dmbatch, long* failflag)
{

  long i, j;
  GEN U, V;
  long corn_succ;
  long wD;
  GEN Dfac;
  long lgDfac;
  GEN sqrtofDmodN;
  GEN primelist = ecpp_param_get_primelist(param);
  GEN mvec;

  /* Unpacking info on the discriminant. */
  GEN D = stoi( umael(Dinfo, 1, 1) );

  /* timers / counters */
  pari_timer A1, A2, A3, A5, A6;
  long kronDN;

  /* A1: Check (D|N) = 1. */
  timer_start(&A1);
  kronDN = kronecker(D, N);
  T_A1 += timer_delay(&A1);
  C_A1 ++;
  switch(kronDN) {
     case 0: *failflag = 1;
    case -1: return 0;
  }

  /* A2: Check (p*|N) = 1 for all p.
     This is equivalent to checking (N|p) = 1. */
  timer_start(&A2);
  Dfac = Dinfo_get_Dfac(Dinfo);
  lgDfac = lg(Dfac);
  for(i = 1; i < lgDfac; i++){
    long p = index_to_p(uel(Dfac, i), primelist);
    if(krosi(p, N) != 1) return 0;
  }
  T_A2 += timer_delay(&A2);
  C_A2 ++;

  /* A3: Get square root of D mod N. */
  /* If sqrtofDmodN is NULL, then N is composite. */
  timer_start(&A3);
  sqrtofDmodN = D_find_discsqrt(N, param, Dinfo, sqrtlist, g);
  if(sqrtofDmodN == NULL) pari_err_BUG("D_find_discsqrt");
  dbg_mode() if( !equalii(Fp_sqr(sqrtofDmodN, N), Fp_red(D, N)) ) pari_err_BUG("D_find_discsqrt");
  T_A3 += timer_delay(&A3);
  C_A3 ++;

  /* A5: Use the square root to use cornacchia to find the solution to U^2 + |D|V^2 = 4N. */
  timer_start(&A5);
  corn_succ = cornacchia2_sqrt( absi(D), N, sqrtofDmodN, &U, &V);
  T_A5 += timer_delay(&A5);
  C_A5 ++;
  if( !corn_succ ) return 0;

  /* We're sticking with this D. */
  dbg_mode() err_printf(ANSI_COLOR_BRIGHT_YELLOW "  %Ps" ANSI_COLOR_RESET, D);

  timer_start(&A6);
  /* A6: Collect the w(D) possible cardinalities of elliptic curves over F_N whose discriminant is D. */
  wD = D_get_wD(D);
  mvec = NUV_find_mvec(N, U, V, wD);
  for(j = 1; j < lg(mvec); j++) vectrunc_append(Dmbatch, mkvec2(Dinfo, gel(mvec, j)) );
  T_A6 += timer_delay(&A6);
  C_A6 ++;

  return wD;
}

/* Compute (S(16N, 2) + S(4096N, 4) + 4)\4 + 1
     where S is the nth root rounded down.
   This is at most one more than (N^1/4 + 1)^2.
*/
static GEN
ecpp_qlo(GEN N)
{
  GEN a = sqrtnint(shifti(N, 4), 2);
  GEN b = sqrtnint(shifti(N, 12), 4);
  GEN c = shifti(gen_1, 2);
  GEN d = addii(addii(a, b), c);
  GEN e = shifti(d, -2);
  GEN f = addiu(e, 1);
  return f;
}

/* Assume that x is a vector such that
   f(x) = 1 for x <= k
   f(x) = 0 otherwise.
   Return k.
*/
static long
zv_binsearch0(void *E, long (*f)(void* E, GEN x), GEN x)
{
  long lo = 1;
  long hi = lg(x)-1;
  while(lo < hi){
    long mi = lo + (hi - lo)/2 + 1;
    if( f(E,gel(x,mi)) ) lo = mi;
    else hi = mi - 1;
  }
  if( f(E,gel(x,lo)) ) return lo;
  return 0;
}

/* Binary search wrapper.
*/
long
zv_binsearch(GEN f, GEN x)
{
  return zv_binsearch0((void *) f, gp_callbool, x);
}

/* E is &qlo, use for zv_binsearch */
long
lessthan_qlo(void* E, GEN q)
{
  GEN qlo = *((GEN*)E);
  if( cmpii(q, qlo) < 0) return 1;
  else return 0;
}

/* E is &goal, use for zv_binsearch */
long
gained_bits(void* E, GEN q)
{
  long goal = *((long*)E);
  if( expi(q) <= goal ) return 1;
  else return 0;
}

/*  Input: Dmqvec
   Output: Dmqvec such that q satisfies
     (N^1/4 + 1)^2 < q < N/2
*/
static GEN
Dmqvec_slice_Dmqvec(GEN N, GEN Dmqvec, GEN param)
{
  pari_sp av = avma;
  GEN qlo;
  GEN qvec;
  long lo_ind, bitgain, hi_ind, goal;

  /* Dmqvec is sorted according to q */
  Dmqvec = gen_sort(Dmqvec, NULL, &sort_Dmq_by_q);
  qvec = Dmqvec_to_qvec(Dmqvec);

  qlo = ecpp_qlo(N);
  lo_ind = zv_binsearch0(&qlo, &lessthan_qlo, qvec); lo_ind++;
  if(lo_ind >= lg(qvec)){ avma = av; return NULL; }

  bitgain = 1;
  goal = expi(N)-bitgain;
  hi_ind = zv_binsearch0(&goal, &gained_bits, qvec);
  if(hi_ind == 0){ avma = av; return NULL; }

  Dmqvec = vecslice(Dmqvec, lo_ind, hi_ind);
  gerepileall(av, 1, &Dmqvec);
  return Dmqvec;
}

/* Given a vector mvec of mi's,
   This simultaneously removes all prime factors of each mi less then BOUND_PRIMORIAL
   This implements Franke 2004: Proving the Primality of Very Large Numbers with fastECPP. */
static GEN
mvec_batchfactor_qvec(GEN mvec, GEN primorial)
{
  pari_sp av = avma;
  long i;
  /* Obtain the product tree of mvec. */
  GEN leaf = Z_ZV_mod_tree(primorial, mvec, ZV_producttree(mvec));

  /* Go through each leaf and remove small factors. */
  for(i = 1; i < lg(mvec); i++){
    GEN m = gel(mvec, i);
    while( !isint1(gel(leaf, i)) ){
      gel(leaf, i) = gcdii( m, gel(leaf,i) );
      m = diviiexact( m, gel(leaf,i) );
    }
    gel(mvec, i) = m;
  }
  gerepileall(av, 1, &mvec);
  return mvec;
}

/*  Input: Dmvec
   Output: Dmqvec
   Uses mvec_batchfactor_qvec to produce the output.
*/
static GEN
Dmvec_batchfactor_Dmqvec(GEN Dmvec, GEN primorial)
{
  pari_sp av = avma;
  GEN mvec = Dmvec_to_mvec(Dmvec);
  GEN qvec = mvec_batchfactor_qvec(mvec, primorial);
  GEN Dmqvec = Dmvec_qvec_to_Dmqvec(Dmvec, qvec);
  gerepileall(av, 1, &Dmqvec);
  return Dmqvec;
}

static GEN
tunevec(GEN N, GEN param)
{
  if(expi(N) <= 1500) return( gmael(param, 4, 1) );
  else if(expi(N) <= 2500) return( gmael(param, 4, 2) );
  else if(expi(N) <= 3500) return( gmael(param, 4, 3) );
  else if (expi(N) <= 4500)  return( gmael(param, 4, 4) );
  else  return( gmael(param, 4, 4) );;
}

// static long
// tunevec_maxsqrt(GEN N, GEN param)
// {
//   return uel(tunevec(N, param), 1);
// }
// static long
// tunevec_maxcnum(GEN N, GEN param)
// {
//   return uel(tunevec(N, param), 2);
// }
static long
tunevec_tdivbd(GEN N, GEN param)
{
  return uel(tunevec(N, param), 3);
}
static long
tunevec_batchsize(GEN N, GEN param)
{
  return (28-tunevec_tdivbd(N, param) < 0 ? 0 : 28-tunevec_tdivbd(N, param));
}

/*  Input: Dmbatch (from the downrun)
   Output: Dmqvec
*/
static GEN
Dmbatch_factor_Dmqvec(GEN N, GEN Dmbatch, GEN param)
{
  long tmp = tunevec_tdivbd(N, param);
  long v = 1;
  switch(tmp){
    case 22: v = 1; break;
    case 23: v = 2; break;
    case 24: v = 3; break;
    case 25: v = 4; break;
    case 26: v = 5; break;
  }

  GEN curr_primorial = ecpp_param_get_primorial(param, v);

  pari_timer B1;
  pari_timer B2;
  GEN Dmqvec;

  /* B1: Factor by batch. */
  timer_start(&B1);
  Dmqvec = Dmvec_batchfactor_Dmqvec(Dmbatch, curr_primorial);
  T_B1 += timer_delay(&B1);
  C_B1 += lg(Dmqvec)-1;

  /* B2: For each batch,
         remove cardinalities lower than (N^(1/4)+1)^2
         and cardinalities in which we didn't win enough bits. */
  timer_start(&B2);
  Dmqvec = Dmqvec_slice_Dmqvec(N, Dmqvec, param);
  T_B2 += timer_delay(&B2);
  C_B2 ++;

  /* If nothing is left after B2, return NULL */
  if(Dmqvec == NULL) return NULL;

  return Dmqvec;
}

/* end of functions for (batch) factoring */


/* Dmq macros */
INLINE GEN
Dmq_get_Dinfo(GEN Dmq)
{ return gel(Dmq, 1); }

INLINE long
Dmq_get_longD(GEN Dmq)
{ return gmael(Dmq, 1, 1)[1]; }

INLINE GEN
Dmq_get_D(GEN Dmq)
{ return stoi(Dmq_get_longD(Dmq)); }

INLINE GEN
Dmq_get_m(GEN Dmq)
{ return gel(Dmq, 2); }

INLINE GEN
Dmq_get_q(GEN Dmq)
{ return gel(Dmq, 3); }

INLINE long
Dmq_get_cnum(GEN Dmq)
{ return gmael(Dmq, 1, 1)[2]; }

/*  Input: Dmq (where q does not have small prime factors)
   Output: whether q is pseudoprime or not
*/
static long
Dmq_isgoodq(GEN Dmq)
{
  pari_timer B3;
  long is_pseudoprime;
  GEN q = Dmq_get_q(Dmq); //

  /* B3: Check pseudoprimality of each q on the list. */
  timer_start(&B3);
  is_pseudoprime = BPSW_psp_nosmalldiv(q);
  T_B3 += timer_delay(&B3);
  C_B3 ++;
  return is_pseudoprime; /* did not find for this m */
}

/*  Input: N
   Output: [ NDmqg, therest ]
     NDmqg is a vector of the form [N, D, m, q, g].
     therest is a vector of the form the same as the output OR [N].
   This is the downrun.
   It tries to find [N, D, m, q, g].
   If N is small, terminate.
   It finds a quadratic non-residue g.
   It starts with finding the square root of D modulo N.
   It then uses this square root for cornacchia's algorithm.
   If there is a solution to U^2 + |D|V^2 = 4N, use it to find candidates for m.
   It continues until you get a batch of size at least t = log2(N)/2^log2bsize
     or if there's no more discriminants left on the list.
   It factors the m's of the batch and produces the q's.
   If one of the q's are pseudoprime, then call this function again with N = q.
*/
static GEN
N_downrun_NDinfomq(GEN N, GEN param, long *depth, long persevere)
{
  pari_sp ave = avma;
  pari_timer T;
  long i, j;
  long expiN = expi(N);
  long persevere_next = 0;
  long trustbits;
  long maxpcdg, lgdisclist, t, numcard;
  GEN primelist, disclist, sqrtlist, g, Dmbatch;
  long FAIL = 0;

  timer_start(&T);

  /* Unpack trustbits. */
  trustbits = ecpp_param_get_trustbits(param);
  if(expiN < trustbits) return gerepilecopy(ave, mkvec(N));

  /* This means we're going down the tree. */
  *depth += 1;

  /* Unpack maxpcdg. */
  maxpcdg = ecpp_param_get_maxpcdg(param);

  /* Unpack primelist, disclist. */
  primelist = ecpp_param_get_primelist(param);
  disclist = ecpp_param_get_disclist_raw(param);
  lgdisclist = lg(disclist);

  /* Initialize sqrtlist for this N. */
  primelist_sqrtlist_init(primelist, &sqrtlist);

  /* Precomputation for batch size t. */
  /* Tuning! */
  t = expiN >> tunevec_batchsize(N, param);
  if( t < 1 ) t = 1;

  /* Less strict if the number is low. */
  if( expiN < 40 ) t = 1;
  if( expiN < 40 ) ecpp_param_set_bitgain(param, 1);

  /* Precomputation for taking square roots.
       g will be needed for Fp_sqrt_i
  */
  g = Fp_2gener(N);
  if(g == NULL) return gen_0; /* Composite if this happens. */

  /* Print the start of this iteration. */
  dbg_mode() err_printf(ANSI_COLOR_BRIGHT_CYAN "\n[ %3d | %4ld bits] %ld" ANSI_COLOR_RESET, *depth, expiN, persevere);

  /* Initialize Dmbatch
       It will be populated with candidate cardinalities on Phase I (until its length reaches at least t).
       Its elements will be factored on Phase II.
       We allocate a vectrunc_init of t+7.
  */
  Dmbatch = vectrunc_init(t+7);

  /* Number of cardinalities collected so far.
     Should always be equal to lg(Dmbatch)-1. */
  numcard = 0;

  /* i determines which discriminant we are considering. */
  i = 1;

  while(!FAIL){

    pari_timer F;
    long last_i = i, failflag; //
    long bitgain;
    GEN Dmqlist;
    long lgDmqlist;

    /* Dmbatch begins "empty", but we keep the allocated memory. */
    setlg(Dmbatch, 1);
    numcard = 0;

    /* PHASE I:
       Go through the D's and search for canidate m's.
       We fill up Dmbatch until there are at least t elements.
    */

    failflag = 0;
    while( i < lgdisclist ){
      GEN Dinfo;
      if( !persevere && earlyabort_pcdg(param, maxpcdg, depth, i) ) { FAIL = 1; break; }
      Dinfo = gel(disclist, i);
      numcard += D_collectcards(N, param, Dinfo, sqrtlist, g, Dmbatch, &failflag);
      if(failflag) return gen_0;
      last_i = i++;
      if(numcard >= t) break;
    }

    /* If we have exhausted disclist and there are no cardinalities to be factored. */
    if(FAIL && numcard <= 0) break;
    if(i >= lgdisclist && numcard <= 0) break;

    /* PHASE II:
       Find the corresponding q's for the m's found.
       We use Dmbatch.
    */

    /* Find coresponding q of the candidate m's. */
    timer_start(&F);
    Dmqlist = Dmbatch_factor_Dmqvec(N, Dmbatch, param);

    /* Display time. */
    dbg_mode() err_printf("  %ld", timer_delay(&F));

    /* If none left, move to the next discriminant. */
    if(Dmqlist == NULL) continue;

    lgDmqlist = lg(Dmqlist);

    /* If we are cheating by adding class numbers, sort by class number instead. */
    if( Dinfo_get_pd(gel(disclist, last_i)) > maxpcdg ){
      Dmqlist = gen_sort(Dmqlist, NULL, &sort_Dmq_by_cnum);
    }

    /* Check pseudoprimality before going down. */
    bitgain = ecpp_param_get_bitgain(param);

    for(j = 1; j < lgDmqlist; j++){
        GEN NDinfomq;
        GEN Dmq = gel(Dmqlist, j);
        GEN Dinfo = Dmq_get_Dinfo(Dmq);
        GEN D = Dmq_get_D(Dmq);
        GEN m = Dmq_get_m(Dmq);
        GEN q = Dmq_get_q(Dmq);
        GEN ret;
        long a;
        if(bitgain > expiN - expi(q)){
          dbg_mode() err_printf(ANSI_COLOR_BRIGHT_RED "  x" ANSI_COLOR_RESET);
          continue;
        }
        dbg_mode() err_printf(ANSI_COLOR_BRIGHT_BLUE "  %ld" ANSI_COLOR_RESET, Dmq_get_cnum(Dmq));
        dbg_mode() err_printf(ANSI_COLOR_BLUE "  %ld" ANSI_COLOR_RESET, expiN - expi(q));
        a = Dmq_isgoodq(Dmq);
        if( !a ) continue;

        dbg_mode() err_printf(ANSI_COLOR_BRIGHT_GREEN "  [%Ps ~ %ld]" ANSI_COLOR_RESET, D, Dmq_get_cnum(Dmq));
        dbg_mode() err_printf(ANSI_COLOR_BRIGHT_RED "\n       %5ld bits " ANSI_COLOR_RESET, expi(q)-expiN);

        /* Cardinality is pseudoprime. Call the next downrun! */
        ret = N_downrun_NDinfomq(q, param, depth, persevere_next);

        /* That downrun failed. */
        if(ret == NULL) {
          dbg_mode() err_printf(ANSI_COLOR_MAGENTA "\n[ %3d | %4ld bits] %ld" ANSI_COLOR_RESET, *depth, expiN, persevere);
          continue;
        }

        /* That downrun succeeded. */
        NDinfomq = mkvec5(N, Dinfo, m, q, g);
        return gerepilecopy(ave, mkvec2(NDinfomq, ret));

    }

    /* We have exhausted all the discriminants. */
    if(i >= lgdisclist) FAIL = 1;

    if( Dinfo_get_pd(gel(disclist, last_i)) > maxpcdg ){
      dbg_mode() err_printf(ANSI_COLOR_BRIGHT_RED "  !" ANSI_COLOR_RESET);
      persevere_next = 1;
    }

  }

  /* FAILED: Out of discriminants. */
  FAILS++;
  (*depth)--;
  dbg_mode() err_printf(ANSI_COLOR_BRIGHT_RED "  X" ANSI_COLOR_RESET);
  return NULL;
}

/*  Input: the output of the (recursive) downrun function
   Output: a vector whose components are [N, D, m, q, g]
*/
static GEN
ecpp_flattencert(GEN notflat, long depth){
  long i;
  long lgret = depth+1;
  GEN ret = cgetg(lgret, t_VEC);
  GEN x = notflat;
  if( typ(x) != t_VEC ) return gen_0;
  for(i = 1; i < lgret; i++){
    gel(ret, i) = gel(x, 1);
    x = gel(x, 2);
  }
  return ret;
}

/* This calls the first downrun.
   Then unravels the skeleton of the certificate.
   This returns one of the following:
   * a vector of the form [N, D, m, q, y]
   * gen_0 (if N is composite)
   * NULL (if FAIL)
*/
static GEN
ecpp_step1(GEN N, GEN param)
{
  long depth = 0;
  GEN downrun = N_downrun_NDinfomq(N, param, &depth, 1);
  if(downrun == NULL) return NULL;
  return ecpp_flattencert(downrun, depth);
}

/* This is the main function called.
   The input is an integer N.
   It uses the precomputation step0 done in ecpp_step0. */
GEN
ecpp0(GEN N, GEN param, GEN* X0)
{

  pari_sp av = avma;
  GEN step1;
  GEN answer;
  GEN T_A0, T_B0, T_C0, T_D0, C_A0, C_B0, C_C0, C_D0, T_, C_;

  FAILS = 0;

  /* Check if N is pseudoprime to begin with. */
  if( !ispseudoprime(N, 0) ) return gen_0;

  /* Check if we should even prove it. */
  if(expi(N) < 64) return N;

  /* Timers */
  T2a = 0; T2b = 0; T2c = 0;
  T_A1 = 0; C_A1 = 0;
  T_A2 = 0; C_A2 = 0;
  T_A3 = 0; C_A3 = 0;
  T_A4 = 0; C_A4 = 0;
  T_A5 = 0; C_A5 = 0;
  T_A6 = 0; C_A6 = 0;
  T_B1 = 0; C_B1 = 0;
  T_B2 = 0; C_B2 = 0;
  T_B3 = 0; C_B3 = 0;
  T_B4 = 0; C_B4 = 0;
  T_C1 = 0; C_C1 = 0;
  T_C2 = 0; C_C2 = 0;
  T_C3 = 0; C_C3 = 0;
  T_D1 = 0; C_D1 = 0;
  T_D2 = 0; C_D2 = 0;

  step1 = ecpp_step1(N, param);
  if(step1 == NULL) return NULL;
  if( typ(step1) != t_VEC ) return gen_0;

  answer = ecpp_step2(step1);
  if(answer == NULL) pari_err(e_BUG, "ecpp");

  dbg_mode() pari_printf("\n   A1: %16ld %16ld %16f", T_A1, C_A1, (double)(T_A1)/(double)(C_A1));
  dbg_mode() pari_printf("\n   A2: %16ld %16ld %16f", T_A2, C_A2, (double)(T_A2)/(double)(C_A2));
  dbg_mode() pari_printf("\n   A3: %16ld %16ld %16f", T_A3, C_A3, (double)(T_A3)/(double)(C_A3));
  dbg_mode() pari_printf("\n   A4: %16ld %16ld %16f", T_A4, C_A4, (double)(T_A4)/(double)(C_A4));
  dbg_mode() pari_printf("\n   A5: %16ld %16ld %16f", T_A5, C_A5, (double)(T_A5)/(double)(C_A5));
  dbg_mode() pari_printf("\n   A6: %16ld %16ld %16f", T_A6, C_A6, (double)(T_A6)/(double)(C_A6));
  dbg_mode() pari_printf("\n");
  dbg_mode() pari_printf("\n   B1: %16ld %16ld %16f", T_B1, C_B1, (double)(T_B1)/(double)(C_B1));
  dbg_mode() pari_printf("\n   B2: %16ld %16ld %16f", T_B2, C_B2, (double)(T_B2)/(double)(C_B2));
  dbg_mode() pari_printf("\n   B3: %16ld %16ld %16f", T_B3, C_B3, (double)(T_B3)/(double)(C_B3));
  dbg_mode() pari_printf("\n");
  dbg_mode() pari_printf("\n   C1: %16ld %16ld %16f", T_C1, C_C1, (double)(T_C1)/(double)(C_C1));
  dbg_mode() pari_printf("\n   C2: %16ld %16ld %16f", T_C2, C_C2, (double)(T_C2)/(double)(C_C2));
  dbg_mode() pari_printf("\n   C3: %16ld %16ld %16f", T_C3, C_C3, (double)(T_C3)/(double)(C_C3));
  dbg_mode() pari_printf("\n");
  dbg_mode() pari_printf("\n   D1: %16ld %16ld %16f", T_D1, C_D1, (double)(T_D1)/(double)(C_D1));
  dbg_mode() pari_printf("\n   D2: %16ld %16ld %16f", T_D2, C_D2, (double)(T_D2)/(double)(C_D2));
  dbg_mode() pari_printf("\n");

  T_A0 = mkvecsmalln(6, T_A1, T_A2, T_A3, T_A4, T_A5, T_A6);
  T_B0 = mkvecsmalln(3, T_B1, T_B2, T_B3);
  T_C0 = mkvecsmalln(3, T_C1, T_C2, T_C3);
  T_D0 = mkvecsmalln(2, T_D1, T_D2);

  C_A0 = mkvecsmalln(6, C_A1, C_A2, C_A3, C_A4, C_A5, C_A6);
  C_B0 = mkvecsmalln(3, C_B1, C_B2, C_B3);
  C_C0 = mkvecsmalln(3, C_C1, C_C2, C_C3);
  C_D0 = mkvecsmalln(2, C_D1, C_D2);

  T_ = mkvec4(T_A0, T_B0, T_C0, T_D0);
  C_ = mkvec4(C_A0, C_B0, C_C0, C_D0);
  if(X0) *X0 = mkvec3(T_, C_, stoi(FAILS));

  gerepileall(av, 1, &answer);
  return answer;
}

GEN
ecpp(GEN N)
{
  long expiN, lgtune;
  long maxsqrt, maxcnum, tdivexp, btchexp;
  GEN param, answer, garbage;
  if(typ(N) != t_INT) pari_err_TYPE("ecpp", N);

  /* Check if N is pseudoprime to begin with. */
  if( !ispseudoprime(N, 0) ) return gen_0;
  /* Check if we should even prove it. */
  if(expi(N) < 64) return N;

  expiN = expi(N);
  param = NULL;
  answer = NULL;
  garbage = NULL;

  if(expiN <= 1500) lgtune = 1;
  else if(expiN <= 2500) lgtune = 2;
  else if(expiN <= 3500) lgtune = 3;
  else if(expiN <= 4500) lgtune = 4;
  else lgtune = 4;

  GEN tune = cgetg(lgtune+1, t_VEC);

  if(lgtune >= 4) gel(tune, 4) = mkvecsmall3(3000, 40, 24);
  if(lgtune >= 3) gel(tune, 3) = mkvecsmall3(1500, 32, 24);
  if(lgtune >= 2) gel(tune, 2) = mkvecsmall3(1500, 32, 23);
  if(lgtune >= 1) gel(tune, 1) = mkvecsmall3( 500, 24, 22);

  while(answer == NULL){
    maxsqrt = umael(tune, lgtune, 1);
    maxcnum = umael(tune, lgtune, 2);
    tdivexp = umael(tune, lgtune, 3);
    btchexp = 28 - tdivexp;
    param = ecpp_param_set_new( mkvecsmalln(8, maxsqrt, maxsqrt*maxsqrt, maxcnum, 0, btchexp, tdivexp, 1, 64), tune );
    answer = ecpp0(N, param, &garbage);
    if(answer != NULL) break;
    umael(tune, lgtune, 1) *= 2;
    umael(tune, lgtune, 2) *= 2;
    umael(tune, lgtune, 3)++;
    if(umael(tune, lgtune, 3) > 26) umael(tune, lgtune, 3) = 26;
  }
  return answer;
}

/*  Input: PARI ECPP Certificate
   Output: Human-readable format.
*/
static GEN
cert_out(GEN x)
{
  long i;
  long lgx = lg(x);
  pari_str str;
  str_init(&str, 1);
  if(typ(x) == t_INT){
    str_printf(&str, "%Ps is prime.\nIndeed, ispseudoprime(%Ps) = 1 and %Ps < 2^64.\n", x, x, x);
    return strtoGENstr(str.string);
  }
  for(i = 1; i < lgx; i++){
    GEN xi = gel(x, i);
    str_printf(&str, "\n[%ld]\n", i);
    str_printf(&str, " N = %Ps\n", cert_get_N(xi));
    str_printf(&str, " t = %Ps\n", cert_get_t(xi));
    str_printf(&str, " s = %Ps\n", cert_get_s(xi));
    str_printf(&str, "a4 = %Ps\n", cert_get_a4(xi));

    str_printf(&str, "D = %Ps\n", cert_get_D(xi));
    str_printf(&str, "m = %Ps\n", cert_get_m(xi));
    str_printf(&str, "q = %Ps\n", cert_get_q(xi));

    str_printf(&str, "E = %Ps\n", cert_get_E(xi));
    str_printf(&str, "P = %Ps\n", cert_get_P(xi));
  }
  return strtoGENstr(str.string);
}

/*  Input: PARI ECPP Certificate
   Output: Magma Certificate
     Magma certificate looks like this
     (newlines and extraneous spaces for clarity)
     [*
       [*
         N,
         |D|,
         -1,
         m,
         [* a, b *],
         [* x, y, 1 *],
         [*
           [* q, 1 *]
         *]
       *], ...
     *]
*/
static GEN
magma_out(GEN x)
{
  long i;
  long size = lg(x);
  pari_str ret;
  str_init(&ret, 1);
  if(typ(x) == t_INT){
    str_printf(&ret, "Operation not supported.");
    return strtoGENstr(ret.string);
  }
  str_printf(&ret, "[* ");
  for(i = 1; i<size; i++){
    GEN xi = gel(x, i);
    GEN E = cert_get_E(xi);
    GEN P = cert_get_P(xi);
    str_printf(&ret, "[* ");
    str_printf(&ret, "%Ps, ", cert_get_N(xi));
    str_printf(&ret, "%Ps, ", negi(cert_get_D(xi)));
    str_printf(&ret, "-1, ");
    str_printf(&ret, "%Ps, ", cert_get_m(xi));
    str_printf(&ret, "[* %Ps, %Ps *], ", gel(E, 1), gel(E, 2));
    str_printf(&ret, "[* %Ps, %Ps, 1 *], ", gel(P, 1), gel(P, 2));
    str_printf(&ret, "[* [* %Ps, 1 *] *]", cert_get_q(xi));
    str_printf(&ret, " *]");
    if(i != size-1) str_printf(&ret, ", ");
  }
  str_printf(&ret, " *]");
  return strtoGENstr(ret.string);
}

/*  Input: &ret, label, value
   Prints: label=(sign)hexvalue\n
     where sign is + or -
     hexvalue is value in hex, of the form: 0xABC123
*/
static void
primo_printval(pari_str *ret, const char* label, GEN value)
{
  str_printf(ret, label);
  if(signe(value) >= 0) str_printf(ret, "=0x%P0X\n", value);
  else str_printf(ret, "=-0x%P0X\n", negi(value));
}

/*  Input: &ret, label, value
   Prints: label=(sign)hexvalue\n
     where sign is + or -
     hexvalue is x in hex, of the form: 0xABC123
       where |x| < N/2 and x = value mod N.
*/
static void
primo_printval_center(pari_str *ret, const char* label, GEN value, GEN N, GEN shif)
{
  primo_printval(ret, label, Fp_center(value, N, shif) );
}

/*  Input: PARI ECPP Certificate
   Output: PRIMO Certificate

   Let Y^2 = X^3 + aX + b be the elliptic curve over N
   with the point (x, y) be the ones described in the
   PARI certificate.

   For the case where J != 0, 1728, PRIMO asks for [J,T].
   We obtain J easily using the well-known formula.
   we obtain T by using the formula T = a/A * B/b * x
   where A = 3J(1728-J) and B = 2J(1728-J)^2.

   For the case where J=0 or J=1728, PRIMO asks for [A,B,T].
   We let A and B be a and b, respectively.
   Consequently, T = x.
*/
static GEN
primo_out(GEN x)
{
  long i;
  long size = (typ(x) == t_INT) ? 1 : lg(x);
  pari_str ret;
  str_init(&ret, 1);
  str_printf(&ret, "[PRIMO - Primality Certificate]\n");
  str_printf(&ret, "Format=4\n");
  str_printf(&ret, "TestCount=%ld\n", size-1);
  str_printf(&ret, "\n");
  str_printf(&ret, "[Comments]\n");
  str_printf(&ret, "Generated by PARI/GP\n");
  str_printf(&ret, "http://pari.math.u-bordeaux.fr/\n");
  str_printf(&ret, "\n");
  str_printf(&ret, "[Candidate]\n");
  if(typ(x) == t_INT){
    str_printf(&ret, "N=0x%P0X\n", x);
    return strtoGENstr(ret.string);
  }else{
    str_printf(&ret, "N=0x%P0X\n", cert_get_N(gel(x, 1)));
  }
  str_printf(&ret, "\n");

  for(i = 1; i<size; i++){
    GEN xi, N, Nover2;
    long Ais0, Bis0;
    str_printf(&ret, "[%ld]\n", i);
    xi = gel(x, i);
    N = cert_get_N(xi);
    Nover2 = shifti(N, -1);
    primo_printval(&ret, "S", cert_get_s(xi));
    primo_printval(&ret, "W", cert_get_t(xi));
    Ais0 = isintzero(cert_get_a4(xi));
    Bis0 = isintzero(cert_get_a6(xi));
    if( !Ais0 && !Bis0 ){ /* J != 0, 1728 */
      primo_printval_center(&ret, "J", cert_get_J(xi), N, Nover2);
      primo_printval(&ret, "T", cert_get_T(xi));
    }else if( Ais0 ){ /* J == 0 */
      primo_printval(&ret, "A", gen_0);
      primo_printval_center(&ret, "B", cert_get_a6(xi), N, Nover2);
      primo_printval(&ret, "T", cert_get_x(xi));
    }else{ /* J == 1728 */
      primo_printval_center(&ret, "A", cert_get_a4(xi), N, Nover2);
      primo_printval(&ret, "B", gen_0);
      primo_printval(&ret, "T", cert_get_x(xi));
    }
    str_printf(&ret, "\n");
  }
  return strtoGENstr(ret.string);
}

/*  Input: N, q
   Output: 1 if q > (N^1/4 + 1)^2, 0 otherwise.
*/
static long
Nq_isvalid(GEN N, GEN q)
{
  GEN qm1 = subii(q, gen_1);
  GEN qm1sqr = sqri(qm1);
  if( cmpii(qm1sqr,N) > 0 ){ /* (q-1)^2 > N */
    /* (q-1)^4 + N^2 > 16Nq + 2N(q-1)^2 */
    return (cmpii( addii(sqri(qm1sqr),sqri(N)), addii( shifti(mulii(N, q), 4 ), mulii(shifti(N, 1), qm1sqr) )) > 0);
  }
  return 0;
}


/*  Input: cert, trustbits=64
   Output: 1 if cert is a valid PARI ECPP certificate
     assuming that all q below 2^trustbits is prime
*/
long
ecpp_isvalid0(GEN cert, ulong trustbits)
{
  pari_sp av = avma;
  long i;
  long lgcert = lg(cert); //
  GEN ql;
  GEN N, W, m, s, q = gen_0, P, a;
  GEN mP, sP;
  GEN r;

  if(typ(cert) == t_INT){
    if(expi(cert) > trustbits) return 0;
    if(cmpii(cert, shifti(gen_1, 64)) > 0) return 0;
    return ispseudoprime(cert, 0);
  }

  if(typ(cert) != t_VEC) pari_err_TYPE("ecppisvalid", cert);

  if(lgcert <= 1) return 0;
  if(lg(gel(cert, lgcert-1))-1 != 5) return 0;
  ql = cert_get_q(gel(cert, lgcert-1));
  if(expi(ql) > trustbits) return 0;
  if(!ispseudoprime(ql, 0)) return 0;

  for(i = 1; i < lgcert; i++){
    GEN certi = gel(cert, i);
    if(lg(certi)-1 != 5) return 0;

    N = cert_get_N(certi);
    if( typ(N) != t_INT ) return 0;
    /* Check if N > 1 */
    if( signe(N) != 1 ) return 0;
    /* Check if N is not divisible by 2 or 3 */
    if( !isint1( gcdii(N, stoi(6)) ) ) return 0;
    /* Check if N matches the q from the previous entry. */
    if(i > 1 && !equalii(N, q)) return 0;

    W = cert_get_t(certi);
    if( typ(W) != t_INT ) return 0;
    /* Check if W^2 < 4N (Hasse interval) */
    if( !(cmpii(sqri(W), shifti(N,2)) < 0) ) return 0;

    s = cert_get_s(certi);
    if( typ(s) != t_INT ) return 0;
    if( signe(s) < 1 ) return 0;

    m = cert_get_m(certi);
    q = dvmdii(m, s, &r);

    /* Check m%s == 0 */
    if(!isintzero(r)) return 0;

    /* Check q > (N^(1/4) + 1)^2 */
    // if(cmpii(q, ecpp_qlo(N)) <= 0) return 0;
    if(Nq_isvalid(N, q));

    a = cert_get_a4(certi);
    if( typ(a) != t_INT ) return 0;

    P = cert_get_P(certi);
    if( typ(P) != t_VEC ) return 0;
    if( lg(P)-1 != 2 ) return 0;
    P = FpE_to_FpJ(P);

    /* Check mP == 0 */
    mP = FpJ_mul(P, m, a, N);
    if(!FpJ_is_inf(mP)) return 0;

    /* Check sP != 0 and third component is coprime to N */
    sP = FpJ_mul(P, s, a, N);
    if(!isint1(gcdii(gel(sP, 3), N))) return 0;

  }
  avma = av;
  return 1;
}

long
ecpp_isvalid(GEN cert)
{
  return ecpp_isvalid0(cert, 64);
}

GEN
ecpp_export(GEN cert, long flag)
{
  if(!ecpp_isvalid(cert)) pari_err_DIM("ecppexport");
  switch(flag){
    case 1: return magma_out(cert);
    case 2: return primo_out(cert);
    default: return cert_out(cert);
  }
}