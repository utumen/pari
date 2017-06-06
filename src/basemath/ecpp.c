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

#define ANSI_COLOR_BRIGHT_RED     "\x1b[31;1m"
#define ANSI_COLOR_BRIGHT_GREEN   "\x1b[32;1m"
#define ANSI_COLOR_BRIGHT_YELLOW  "\x1b[33;1m"
#define ANSI_COLOR_BRIGHT_BLUE    "\x1b[34;1m"
#define ANSI_COLOR_BRIGHT_MAGENTA "\x1b[35;1m"
#define ANSI_COLOR_BRIGHT_CYAN    "\x1b[36;1m"

#define ANSI_COLOR_RESET   "\x1b[0m"

THREAD static long FAILS = 0;
THREAD static long T2a = 0;
THREAD static long T2b = 0;
THREAD static long T2c = 0;
THREAD static long T_A1;
THREAD static long T_A2;
THREAD static long T_A3;
THREAD static long T_A4;
THREAD static long T_A5;
THREAD static long T_A6;
THREAD static long T_B1;
THREAD static long T_B2;
THREAD static long T_B3;
THREAD static long T_B4;
THREAD static long T_C1;
THREAD static long T_C2;
THREAD static long T_C3;
THREAD static long T_D1;
THREAD static long T_D2;
THREAD static long C_A1;
THREAD static long C_A2;
THREAD static long C_A3;
THREAD static long C_A4;
THREAD static long C_A5;
THREAD static long C_A6;
THREAD static long C_B1;
THREAD static long C_B2;
THREAD static long C_B3;
THREAD static long C_B4;
THREAD static long C_C1;
THREAD static long C_C2;
THREAD static long C_C3;
THREAD static long C_D1;
THREAD static long C_D2;

/* THINGS THAT DON'T BELONG */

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
Dinfo_get_D(GEN Dinfo)
{ return gel(Dinfo, 1)[1]; }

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


/* Primes and Indices */

/*            i |   1 |   2 |   3 |   4 |   5 |   6 |   7 |   8 |   9 |  10 |  11 |
   -------------+-----+-----+-----+-----+-----+-----+-----+-----+-----+-----+-----+
   primelist[i] |   8 |  -4 |  -8 |  -3 |   5 |  -7 | -11 |  13 |  17 | -19 | -23 |

              i |   1 |   2 |   3 |   4 |   5 |   6 |   7 |   8 |   9 |  10 |  11 |
              p |   3 |   5 |   7 |   9 |  11 |  13 |  15 |  17 |  19 |  21 |  23 |
   -------------+-----+-----+-----+-----+-----+-----+-----+-----+-----+-----+-----+
   indexlist[i] |   4 |   5 |   6 | XXX |   7 |   8 | XXX |   9 |  10 | XXX |  11 |
   -------------+-----+-----+-----+-----+-----+-----+-----+-----+-----+-----+-----+
*/

static GEN
ecpp_primelist_init(long maxsqrt)
{
  forprime_t T;
  u_forprime_init(&T, 3, ULONG_MAX);
  GEN primelist = cgetg(maxsqrt, t_VECSMALL);
  long j = 1;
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

INLINE ulong
p_to_index(long p, GEN indexlist){
  if(p%2 == 0){
    if(p ==  8) return 1;
    if(p == -4) return 2;
    if(p == -8) return 3;
  }
  return uel(indexlist, (labs(p))/2 );
}

INLINE long
index_to_p(long i, GEN primelist){
  return primelist[i];
}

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
   needed for ecpp to function efficiently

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
ecpp_param_get_maxcnum(GEN param)
{ return umael3(param, 1, 1, 3); }

INLINE ulong
ecpp_param_get_primelistlen(GEN param)
{ return umael3(param, 1, 1, 4); }

INLINE ulong
ecpp_param_get_disclistlen(GEN param)
{ return umael3(param, 1, 1, 5); }

INLINE GEN
ecpp_param_get_primelist(GEN param)
{ return gmael3(param, 1, 2, 1); }

INLINE GEN
ecpp_param_get_disclist_raw(GEN param)
{ return gmael(param, 1, 3); }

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
ecpp_param_get_batchsize(GEN param)
{ return umael3(param, 3, 1, 2); }

INLINE GEN
ecpp_param_get_primorial_vec(GEN param)
{ return gmael(param, 3, 2); }

INLINE GEN
ecpp_param_get_primorial(GEN param)
{
  GEN primorial_vec = ecpp_param_get_primorial_vec(param);
  return gel(primorial_vec, lg(primorial_vec)-1 );
}

INLINE long
ecpp_param_get_rhobd(GEN param)
{ return umael(param, 4, 1); }

INLINE long
ecpp_param_get_ecmbd(GEN param)
{ return umael(param, 5, 1); }

INLINE void
ecpp_param_set_maxdisc(GEN param, ulong x)
{ umael3(param, 1, 1, 2) = x; }

INLINE void
ecpp_param_set_maxcnum(GEN param, ulong x)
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
  long disclistlen = lg(ecpp_param_get_disclist_raw(param))-1;
  umael3(param, 1, 1, 6) = disclistlen;
}

INLINE void
ecpp_param_set_trustbits(GEN param, ulong x)
{ umael(param, 2, 1) = x; }

INLINE void
ecpp_param_set_bitgain(GEN param, ulong x)
{ umael(param, 2, 2) = x; }

/* FIXME: decide what to do (left branches) */
INLINE GEN
primorial_vec(ulong x)
{
  pari_sp av = avma;
  GEN ptree = ZV_producttree(primes_upto_zv(x));
  GEN ret = cgetg(lg(ptree), t_VEC);
  long i;
  long lgret = lg(ret);
  for(i = 1; i < lgret; i++){
    gel(ret, i) = gmael(ptree, i, 1);
  }
  return gerepilecopy(av, ret);
}

INLINE void
ecpp_param_set_tdivbd(GEN param, ulong x)
{
  umael3(param, 3, 1, 1) = x;
  gmael(param, 3, 2) = primorial_vec(x);
}

INLINE void
ecpp_param_set_batchsize(GEN param, ulong x)
{ umael3(param, 3, 1, 2) = x; }

INLINE void
ecpp_param_set_rhobd(GEN param, ulong x)
{ umael(param, 4, 1) = x; }

INLINE void
ecpp_param_set_ecmbd(GEN param, ulong x)
{ umael(param, 5, 1) = x; }

/* COMPARATOR FUNCTIONS */
static int
sort_disclist(void *data, GEN x, GEN y){
  if(data != NULL) return itos(closure_callgen2( (GEN)data, x, y) );

  long d1 = Dinfo_get_D(x); /* discriminant */
  long h1 = Dinfo_get_h(x); /* class number */
  long bi1 = Dinfo_get_bi(x); /* best invariant */
  long pd1 = Dinfo_get_pd(x); /* degree of polclass */
  long hf1 = modinv_height_factor(bi1); /* height factor */
  long wD1 = longD_get_wD(d1);

  long d2 = Dinfo_get_D(y);
  long h2 = Dinfo_get_h(y);
  long bi2 = Dinfo_get_bi(y);
  long pd2 = Dinfo_get_pd(y);
  long hf2 = modinv_height_factor(bi2);
  long wD2 = longD_get_wD(d2);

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

/* FIXME: decide if we want to support custom sorting functions */
static int
sort_Dmq_by_bits_gained(void *data, GEN x, GEN y)
{
  if(data != NULL) return itos(closure_callgen2( (GEN)data, x, y) );
  GEN q1 = gel(x, 3);
  GEN q2 = gel(y, 3);
  return cmpii(q1, q2);
}

static int
sort_Dmq_by_cnum(void *data, GEN x, GEN y)
{
  if(data != NULL) return itos(closure_callgen2( (GEN)data, x, y) );
  ulong h1 = umael3(x, 1, 1, 2);
  ulong h2 = umael3(y, 1, 1, 2);

  if(h1 != h2) return h1 > h2 ? 1 : -1;
  else return sort_Dmq_by_bits_gained(data, x, y);
}

long
ecpp_param_get(GEN param, long i)
{
  switch(i){
    case 1: return ecpp_param_get_maxsqrt(param);
    case 2: return ecpp_param_get_maxdisc(param);
    case 3: return ecpp_param_get_maxcnum(param);
    case 4: return 0;
    case 5: return ecpp_param_get_batchsize(param);
    case 6: return ecpp_param_get_tdivbd(param);
    case 7: return ecpp_param_get_bitgain(param);
    case 8: return ecpp_param_get_trustbits(param);
  }
  pari_err_FLAG("ecppget");
  return -1; /* LCOV_EXCL_LINE */
}

GEN
ecpp_param_get_all(GEN param)
{
  long i;
  pari_sp av = avma;
  GEN ret = cgetg(10, t_VECSMALL);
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
  umael3(param, 1, 1, 5) = lg(ecpp_param_get_primelist(param))-1;
}

/* FIXME: figure out if this is needed */
#if 0
/* adds stuff DISCpos or DISCneg*/
static void
Dinfo_append(GEN param, GEN DISCpos, GEN DISCneg, GEN Dinfo, long p, long j)
{
  /* Figure out D*/
  long D = Dinfo_get_D(Dinfo)*p;

  /* Find class number and best invariant. */
  long h = 0; // if( D < 0 ) h = itos(qfbclassno0(stoi(D), 0));
  long f = 0; if( D < 0 ) f = modinv_height_factor(disc_best_modinv(D));

  /* Prepare things that we're going to append.
     This includes:
       D, the discriminant
       h, the class number ........................................... (0 if D > 0)
       f, the factor gained from choosing the best invariant ......... (0 if D > 0)
       j, the index (in primelist) of the "highest prime factor" of D
       n, the number of prime factors of D
     Appends it on DISCpos or DISCneg, whichever makes sense.
  */
  // GEN nv = mkvec2( mkvecsmalln(5, D, h, f, j, n), Dinfo );
  GEN nv = mkvec2( mkvecsmalln(3, D, h, f), Dinfo );

  if(D > 0) vectrunc_append(DISCpos, nv);
  else vectrunc_append(DISCneg, nv);
}

/* figuring out what is j*/
static void
ecpp_newprime_disclist(GEN param, GEN DISCpos, GEN DISCneg, long i)
{

    long j;
    long lim1 = lg(DISCpos);
    long lim2 = lg(DISCneg);

    /* which prime are we adding to the list? */
    GEN primelist = ecpp_param_get_primelist(param);
    long p = uel(primelist, i);

    /* add this new prime to DISCpos or DISCneg */
    // if(p > 0) vectrunc_append( DISCpos, mkvec2( mkvecsmalln(5, p, 0, 0, i, 1), gen_m1 ) );
    // else vectrunc_append( DISCneg, mkvec2( mkvecsmalln(5, p, itos(qfbclassno0(stoi(p), 0)), 0, i, 1), gen_m1 ) );
    if(p > 0) vectrunc_append( DISCpos, mkvec2( mkvecsmalln(3, p, 0, 0), gen_m1 ) );
    else vectrunc_append( DISCneg, mkvec2( mkvecsmalln(3, p, itos(qfbclassno0(stoi(p), 0)), 0), gen_m1 ) );

    for(j = 1; j < lim1; j++){
      GEN Dinfo = gel(DISCpos, j);
      long Dlim = ecpp_param_get_maxdisc(param)/p;
      Dlim = labs(Dlim);
      long D = Dinfo_get_D(Dinfo);
      if(D > 0 &&  D > labs(Dlim)) continue;
      if(D < 0 && -D > labs(Dlim)) continue;
      // if(D <= -10000000) continue;
      // if(D > 10000000) continue;
      Dinfo_append(param, DISCpos, DISCneg, Dinfo, p, i);
    }

    for(j = 1; j < lim2; j++){
      GEN Dinfo = gel(DISCneg, j);
      long Dlim = ecpp_param_get_maxdisc(param)/p;
      long D = Dinfo_get_D(Dinfo);
      if(D > 0 &&  D > labs(Dlim)) continue;
      if(D < 0 && -D > labs(Dlim)) continue;
      // if(D <= -10000000) continue;
      // if(D > 10000000) continue;
      Dinfo_append(param, DISCpos, DISCneg, Dinfo, p, i);
    }
}

static void
ecpp_addprimes_disclist(GEN *param, long pmax)
{

  long i = lg(ecpp_param_get_primelist(*param));
  if( ecpp_param_get_maxsqrt(*param) >= pmax){
    pari_warn(warner, "Doing nothing. Current list is longer (or the same) as requested.");
    return ;
  }

  ecpp_param_set_maxsqrt(*param, pmax);

  GEN primelist = ecpp_param_get_primelist(*param);
  long maxdisc = ecpp_param_get_maxdisc(*param);

  GEN DISCpos = gmael3(*param, 1, 3, 1);
  GEN DISCneg = gmael3(*param, 1, 3, 2);
  GEN DISCpos2 = vectrunc_init(maxdisc);
  GEN DISCneg2 = vectrunc_init(maxdisc);
  vectrunc_append_batch( DISCpos2, gcopy(DISCpos) );
  vectrunc_append_batch( DISCneg2, gcopy(DISCneg) );

  long j;
  for(j = i; j < lg(primelist); j++) ecpp_newprime_disclist(*param, DISCpos2, DISCneg2, j);

  gen_sort_inplace(DISCneg2, NULL, &sort_disclist, NULL);

  GEN vec = mkvec2(DISCpos2, DISCneg2);
  gmael(*param, 1, 3) = vec;
}
#endif

static GEN
ecpp_disclist_init(long maxsqrt, long maxdisc, GEN primelist)
{
  pari_sp av = avma;
  long i;
  GEN indexlist = primelist_to_indexlist(primelist);
  long N;
  long b = maxdisc;
  if (b < 510510UL) N = 7;
  else if (b < 9699690UL) N = 8;
  #ifdef LONG_IS_64BIT
    else if (b < 223092870UL) N = 9;
    else if (b < 6469693230UL) N = 10;
    else if (b < 200560490130UL) N = 11
      ;
    else if (b < 7420738134810UL) N = 12;
    else if (b < 304250263527210UL) N = 13;
    else N = 16; /* don't bother */
  #else
    else N = 9;
  #endif

  /* class number computations */
  GEN Harr = allhclassno2(maxdisc);
  Harr[1] = 6;
  Harr[2] = 6;

  /* initialization */
  long lenv = maxdisc/4;
  GEN od = cgetg(lenv + 1, t_VEC);
  GEN ev = cgetg(lenv + 1, t_VEC);

  for(i = 1; i <= lenv; i++){
    long h;

    h = Harr[2*i-1]/6;
    gel(od, i) = mkvec2( mkvecsmall4(1, h, 0, h), vecsmalltrunc_init(N) );
    long x = 1;
    switch(i&7){
      case 0:
      case 4: {x = 0;} break;
      case 2: {x = -8;} break;
      case 6: {x = 8;} break;
      default: {x = -4;} break;
    }

    h = Harr[2*i]/6;
    gel(ev, i) = mkvec2( mkvecsmall4(x, h, 0, h), vecsmalltrunc_init(N) );
    vecsmalltrunc_append(gmael(ev, i, 2), p_to_index(x, indexlist));
  }

  /* sieve part */
  forprime_t T;
  u_forprime_init(&T, 3, maxsqrt);
  long p;

  long u = 0;

  while ( (p = u_forprime_next(&T)) )
  {
    long q = 1;
    long tod = 0;
    long tev = 0;
    long sod = 0;
    switch(p&3){
      case 1: {q = p; sod = 3; tod = (sod*p+1)/4; tev = p;} break;
      case 3: {q = -p; sod = 1; tod = (sod*p+1)/4; tev = p;} break;
    }
    long t = 0;
    long s;
    s = sod;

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
  GEN merge = vectrunc_init(u);
  long u3 = 1, u4 = 1;
  i = 0;
  while(1){

    if(u3 > lenv && u4 > lenv) break;

    long o3 = -1;
    long o4 = -1;


    if(u3 <= lenv){
      o3 = umael3(od, u3, 1, 1);
      if(o3 != -4*u3+1) {u3++; continue;}
    }

    if(u4 <= lenv){
      o4 = umael3(ev, u4, 1, 1);
      if(o4 != -4*u4) {u4++; continue;}
    }

    if(o3 == -1) {
      vectrunc_append(merge, gel(ev, u4));
      u4++; i++;
      continue;
    }
    if(o4 == -1) {
      vectrunc_append(merge, gel(od, u3));
      u3++; i++;
      continue;
    }

    if(o3 > o4){
      vectrunc_append(merge, gel(od, u3));
      u3++; i++;
    }else{
      vectrunc_append(merge, gel(ev, u4));
      u4++; i++;
    }

  }

  /* filling in bestinv [1][3] and poldegree [1][4] */
  long lgmerge = lg(merge);
  for(i = 1; i < lgmerge; i++){
    long D = umael3(merge, i, 1, 1);
    long h = umael3(merge, i, 1, 2);
    long modinv = umael3(merge, i, 1, 3) = disc_best_modinv(D);
    long p1 = 1, p2 = 1;
    if( modinv_degree(&p1, &p2, modinv) && (-D)%p1 == 0 && (-D)%p2 == 0 ) umael3(merge, i, 1, 4) = h/2;
  }

  /* FIXME: just do one sort */
  merge = gen_sort(merge, NULL, &sort_disclist);
  return gerepilecopy(av, merge);
}

GEN
ecpp_param_set_all(GEN x)
{

  pari_sp av = avma;

  GEN p_disc = mkvec3(zero_zv(6), zerovec(1), zerovec(2));

  GEN p_bits = zero_zv(2);

  GEN p_tridiv = mkvec2(zero_zv(2), gen_0);

  GEN p_polrho = zero_zv(1);
  GEN p_ecm = zero_zv(1);

  GEN p_all = mkvecn(5, p_disc, p_bits, p_tridiv, p_polrho, p_ecm);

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
      ecpp_param_set_maxcnum(param, x);
      break;
    case 4:
      ecpp_param_set_disclist(param);
      break;
    case 5:
      ecpp_param_set_batchsize(param, x);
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

INLINE GEN
NDmqg_get_N(GEN x)
{ return gel(x,1); }

INLINE GEN
NDmqg_get_D(GEN x)
{ return gel(x,2); }

INLINE GEN
NDmqg_get_m(GEN x)
{ return gel(x,3); }

INLINE GEN
NDmqg_get_q(GEN x)
{ return gel(x,4); }

INLINE GEN
NDmqg_get_g(GEN x)
{ return gel(x,5); }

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
  GEN fourNminustsquared = subii(sqri(t), shifti(N, 2));
  return coredisc(fourNminustsquared);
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

static GEN
FpE_get_lambda(GEN a, GEN b, GEN A, GEN B, GEN N)
{
  if(isintzero(a)) return Fp_div(b, B, N);
  if(isintzero(b)) return Fp_div(a, A, N);
  GEN bA = Fp_mul(b, A, N);
  GEN aB = Fp_mul(a, B, N);
  return Fp_div(bA, aB, N);
}

static GEN
Fp_ellfromj(GEN j, GEN N)
{
  j = Fp_red(j, N);
  if( isintzero(j) ) return mkvec2(gen_0, gen_1);
  if( equalii(Fp_red(stoi(1728), N), j) ) return mkvec2(gen_1, gen_0);
  GEN k = Fp_sub(stoi(1728), j, N);
  GEN kk = Fp_sqr(k, N);
  GEN jk = Fp_mul(j, k, N);
  GEN a = Fp_mulu(jk, 3, N);
  GEN b = Fp_mulu(Fp_mul(j, kk, N), 2, N);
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

static GEN
cert_get_T(GEN z)
{
  GEN N = cert_get_N(z);
  GEN P = cert_get_P(z);
  GEN x = gel(P, 1);
  GEN l = cert_get_lambda(z);
  GEN T = Fp_div(x, l, N);
  return T;
}

static GEN
ecpp_param_init(GEN N, GEN param)
{
    if(param == NULL){
      GEN ret;
      if(expi(N) <= 1500) ret = ecpp_param_set_all(mkvecsmalln(8, 1500, 2250000, 32, 0, 5, 5000000, 1, 32) );
      else ret = ecpp_param_set_all(mkvecsmalln(8, 20000, 500000, 32, 0, 5, 50000000, 1, 32) );
      return ret;
    }else{
      /* FIXME: Check if param is valid. */
      return gcopy(param);
    }
}

#if 0
static void
ecpp_param_increase(GEN* param)
{
  long a1 = ecpp_param_get_maxsqrt(*param)*2;
  long a3 = ecpp_param_get(*param, 3);
  ecpp_addprimes_disclist(param, a1);
  ecpp_param_set(param, 3, a3);
  pari_warn(warner, "Increasing parameters to %ld %ld.", a1, a3);
}

INLINE long
iter_primefac_init(GEN param, GEN* Dinfo)
{
  long i = gel(*Dinfo, 1)[4];
  return ecpp_param_get_primelist(param)[i];
}

INLINE long
iter_primefac_done(GEN param, GEN Dinfo)
{
  return typ(Dinfo) == t_INT;
}

INLINE long
iter_primefac_next(GEN param, GEN* Dinfo)
{
  *Dinfo = gel(*Dinfo, 2);
  if(!iter_primefac_done(param,*Dinfo)) return iter_primefac_init(param, Dinfo);
  else return -1;
}

INLINE long
iter_primefacindex_init(GEN param, GEN* Dinfo)
{
  long i = gel(*Dinfo, 1)[4];
  return i;
}
INLINE long
iter_primefacindex_done(GEN param, GEN  Dinfo)
{
  return typ(Dinfo) == t_INT;
}
INLINE long
iter_primefacindex_next(GEN param, GEN* Dinfo)
{
  *Dinfo = gel(*Dinfo, 2);
  if(!iter_primefac_done(param,*Dinfo)) return iter_primefacindex_init(param, Dinfo);
  else return -1;
}
#endif

/* start of functions for step 2 */

static GEN
polmodular_db_init_allinv(void)
{
  enum { DEFAULT_MODPOL_DB_LEN = 32 };
  GEN ret2 = cgetg(39+1, t_VEC);
  long i;
  for(i = 1; i < lg(ret2); i++){
    gel(ret2, i) = zerovec_block(DEFAULT_MODPOL_DB_LEN);
  }
  GEN ret1 = zerovec_block(DEFAULT_MODPOL_DB_LEN);
  return mkvec2(ret1, ret2);
}

/* Given a discriminant D and a database of previously computed modular polynomials,
   This function uses polclass0 to find a class polynomial.
   It uses the invariant obtained from disc_best_modinv(D) to compute this. */
static GEN
D_polclass(GEN D, GEN *db)
{
  long inv = disc_best_modinv(itos(D));
  GEN tmp_db = mkvec2(gel(*db, 1), gmael(*db, 2, inv));
  if(inv == 0) tmp_db = mkvec2(gel(*db, 1), gen_0);
  GEN HD = polclass0( itos(D), inv, 0, &tmp_db);
  gel(*db, 1) = gel(tmp_db, 1);
  if(inv != 0) gmael(*db, 2, inv) = gel(tmp_db, 2);
  return HD;
}

/* Assuming that rt is a root of the class polynomial obtained in HD_polrootN_oneroot,
     this function converts that root into a j-invariant by using inv_to_j
     but not after raising this root to the appropriate exponent.
   We need to raise the root because the modular polynomials hard-coded are
     modular polynomials relating WpWq^s to j for some exponent s
     where s is chonse to minimize the degree of the polynomial.
   More information on
     Enge, Morain 2013: Generalised Weber Functions. */
INLINE GEN
NDr_find_J(GEN N, GEN D, GEN rt)
{
  long inv = disc_best_modinv(itos(D)); /* FIXME: already know inv at this point */
  return Fp_modinv_to_j(rt, inv, N);
}

INLINE long
NmqEP_check(GEN N, GEN m, GEN q, GEN E, GEN P)
{
  GEN s = diviiexact(m, q); /* FIXME: remove redundant computations */
  GEN a = gel(E, 1);
  GEN mP, sP;
  sP = FpE_mul(P, s, a, N); /* FIXME: incorporate projective points */
  if( ell_is_inf(sP) ) return 0;
  mP = FpE_mul(sP, q, a, N);
  if( ell_is_inf(mP) ) return 1;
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
NDmqgJ_find_EP(GEN N, GEN D, GEN m, GEN q, GEN g, GEN J)
{
  long i;
  GEN gg;
  GEN E = Fp_ellfromj(J, N);
  GEN A = gel(E, 1);
  GEN B = gel(E, 2);
  GEN P = random_FpE(A, B, N);
  if( NmqEP_check(N, m, q, E, P) ) return mkvec2(E, P);

  switch( D_get_wD(D) ){
    case 2:
      gg = Fp_sqr(g, N);
      A = Fp_mul(A, gg, N); /* Ag^2 */
      B = Fp_mul(Fp_mul(B, gg, N), g, N); /* Bg^3 */
      E = mkvec2(A, B);
      P = random_FpE(A, B, N);
      if( NmqEP_check(N, m, q, E, P) ) return mkvec2(E, P);
      else return NDmqgJ_find_EP(N, D, m, q, g, J);
    case 4:
      for(i = 1; i < 4; i++){
        A = Fp_mul(A, g, N); /* Ag */
        E = mkvec2(A, B);
        P = random_FpE(A, B, N);
        if( NmqEP_check(N, m, q, E, P) ) return mkvec2(E, P);
      }
      return NDmqgJ_find_EP(N, D, m, q, g, J);
    case 6:
      B = Fp_mul(B, g, N); /* Bg */
      E = mkvec2(A, B);
      P = random_FpE(A, B, N);
      if( NmqEP_check(N, m, q, E, P) ) return mkvec2(E, P);
      g = j0_find_g(N);
      for(i = 1; i < 6; i++){
        B = Fp_mul(B, g, N); /* Bg */
        if(i % 3 == 0) continue;
        E = mkvec2(A, B);
        P = random_FpE(A, B, N);
        if( NmqEP_check(N, m, q, E, P) ) return mkvec2(E, P);
      }
      return NDmqgJ_find_EP(N, D, m, q, g, J);
  }

  pari_err(e_BUG, "NDmqgJ_find_EP");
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
  GEN step2 = cgetg(lg(step1), t_VEC);
  GEN db;
  db = polmodular_db_init_allinv();

  long i;
  pari_timer C1;
  pari_timer C2;
  pari_timer C3;

  for(i = 1; i < lg(step2); i++){

    GEN N = NDmqg_get_N(gel(step1, i));
    GEN D = NDmqg_get_D(gel(step1, i));
    GEN m = NDmqg_get_m(gel(step1, i));
    GEN q = NDmqg_get_q(gel(step1, i));
    GEN g = NDmqg_get_g(gel(step1, i));

    long time_temp;

    /* C1: Find the appropriate class polynomial modulo N. */
    timer_start(&C1);
    GEN HD = D_polclass(D, &db);
    time_temp = timer_delay(&C1);
    T_C1 += time_temp;
    C_C1 ++;

    dbg_mode() err_printf(ANSI_COLOR_BRIGHT_GREEN "\n[ %3d | %4ld bits]" ANSI_COLOR_RESET, i, expi(N));
    dbg_mode() err_printf(ANSI_COLOR_GREEN "      D = %8Ps  poldeg = %4ld" ANSI_COLOR_RESET, D, degpol(HD));
    dbg_mode() err_printf("  %8ld", time_temp);

    /* C2: Find a root modulo N of the polynomial obtained in the previous step. */
    timer_start(&C2);
    GEN rt = FpX_oneroot_split(HD, N);
    time_temp = timer_delay(&C2);
    T_C2 += time_temp;
    C_C2 ++;

    dbg_mode() err_printf("  %8ld", time_temp);

    /* C3: Convert the root obtained from the previous step into the appropriate j-invariant. */
    timer_start(&C3);
    GEN J = NDr_find_J(N, D, rt);
    time_temp = timer_delay(&C3);
    T_C3 += time_temp;
    C_C3 ++;

    dbg_mode() err_printf("  %8ld", time_temp);

    /* D1: Find an elliptic curve E with a point P satisfying the theorem. */
    pari_timer D1;
    timer_start(&D1);
    GEN EP = NDmqgJ_find_EP(N, D, m, q, g, J);
    time_temp = timer_delay(&D1);
    T_D1 += time_temp;
    C_D1 ++;

    dbg_mode() err_printf("  %8ld", time_temp);

    /* D2: Compute for t and s */
    pari_timer D2;
    timer_start(&D2);
    GEN t = subii(addiu(N, 1), m); /* t = N+1-m */
    GEN s = diviiexact(m, q);
    GEN a4 = gmael(EP, 1, 1);
    GEN P = gel(EP, 2);
    time_temp = timer_delay(&D2);
    T_D2 += time_temp;
    C_D2 ++;

    dbg_mode() err_printf("  %8ld", time_temp);

    gel(step2, i) = mkvec5(N, t, s, a4, P);
  }

  return step2;
}
/* end of functions for step 2 */

/* start of functions for step 1 */

/* start of macros for step 1 */
INLINE long
earlyabort_cnum(GEN param, long maxcnum, long* depth, long i)
{
  GEN x = ecpp_param_get_disclist_raw(param);
  GEN Dinfo = gel(x, i);
  long h = Dinfo_get_h(Dinfo);
  return (*depth > 1 && maxcnum < h);
}

static GEN
Dmvec_to_mvec(GEN Dmvec)
{
  long lgmvec = lg(Dmvec);
  GEN mvec = cgetg(lgmvec, t_VEC);
  long i;
  for(i = 1; i < lgmvec; i++) gel(mvec, i) = gmael(Dmvec, i, 2);
  return mvec;
}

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

/* end of macros for step 1 */

/* start of functions for computing square roots modulo N */
/* functions used for the first step */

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

/* i >= 0 */
static GEN
p_find_primesqrt(GEN N, GEN primelist, GEN sqrtlist, long i, GEN y)
{
  long p = uel(primelist, i);
  if( isintzero(gmael(sqrtlist,1,i)) ){
    /* A4: Get the square root of a prime factor of D. */
    pari_timer A4;
    timer_start(&A4);
    gmael(sqrtlist, 1, i) = Fp_sqrt_i(stoi(p), y, N);
    T_A4 += timer_delay(&A4);
    C_A4 ++;
  }
  return gmael(sqrtlist, 1, i);
}

/* This finds the legit square root of D modulo N where D < 0 is gmael(DISCelt, 1, 1).
   The prime factorization of D is stored in the gmael(DISCelt, 2).
   This algorithm finds the "square root" of each prime p dividing D.
   We say it sarcastically because if the prime is a quadratic nonresidue,
     we instead take the square root of pq where q is the first quadratic nonresidue
       in the factorization of D.
     Moreover, k tracks how many times we "cheat" like this.
   In the end, to compute the square root of D,
     we multiply all the square roots obtained and divide by q
     k times to obtain it. */
static GEN
D_find_discsqrt(GEN N, GEN param, GEN Dinfo, GEN sqrtlist, GEN y)
{
  GEN discsqrt = gen_1;
  GEN Dfac = Dinfo_get_Dfac(Dinfo);
  long lgDfac = lg(Dfac);
  long i;
  GEN primelist = ecpp_param_get_primelist(param);
  for(i = 1; i < lgDfac; i++){
    GEN sqrtfi = p_find_primesqrt(N, primelist, sqrtlist, uel(Dfac, i), y);
    if(sqrtfi == NULL) return NULL; /* FIXME: This is not supposed to happen. */
    discsqrt = Fp_mul(discsqrt, sqrtfi, N);
  }
  return discsqrt;
}

/* end of functions for computing square roots modulo N */

/* Given a solution U, V to U^2 + |D|V^2 = 4N,
   This find all the possible cardinalities
     of the elliptic curves over the finite field F_N
     by using U and V to calculate the possible traces. */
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

/* Returns number of cardinalities collected. */
static long
D_collectcards(GEN N, GEN param, GEN Dinfo, GEN sqrtlist, GEN y, GEN Dmbatch)
{

  long j;
  GEN U, V;
  GEN primelist = ecpp_param_get_primelist(param);

  /* Unpacking info on the discriminant. */
  GEN D = stoi( umael(Dinfo, 1, 1) );

  /* timers / counters */
  pari_timer A1;
  pari_timer A2;
  pari_timer A3;
  pari_timer A5;
  pari_timer A6;

  /* A1: Check (D|N) = 1. */
  timer_start(&A1);
  long kronDN = kronecker(D, N);
  T_A1 += timer_delay(&A1);
  C_A1 ++;
  if(kronDN < 1) return 0;

  /* A2: Check (p*|N) = 1 for all p.
     This is equivalent to checking (N|p) = 1. */
  timer_start(&A2);
  long i;
  GEN Dfac = Dinfo_get_Dfac(Dinfo);
  long lgDfac = lg(Dfac);
  for(i = 1; i < lgDfac; i++){
    long p = index_to_p(uel(Dfac, i), primelist);
    if(krosi(p, N) != 1) return 0;
  }
  T_A2 += timer_delay(&A2);
  C_A2 ++;

  /* A3: Get square root of D mod N. */
  timer_start(&A3);
  GEN sqrtofDmodN = D_find_discsqrt(N, param, Dinfo, sqrtlist, y);
  dbg_mode() if( !equalii(Fp_sqr(sqrtofDmodN, N), Fp_red(D, N)) ) pari_err_BUG("D_find_discsqrt");
  T_A3 += timer_delay(&A3);
  C_A3 ++;

  /* A5: Use the square root to use cornacchia to find the solution to U^2 + |D|V^2 = 4N. */
  timer_start(&A5);
  long corn_succ = cornacchia2_sqrt( absi(D), N, sqrtofDmodN, &U, &V);
  T_A5 += timer_delay(&A5);
  C_A5 ++;
  if( !corn_succ ) return 0;

  /* We're sticking with this D. */
  dbg_mode() err_printf(ANSI_COLOR_BRIGHT_YELLOW "  %Ps" ANSI_COLOR_RESET, D);

  timer_start(&A6);
  /* A6: Collect the w(D) possible cardinalities of elliptic curves over F_N whose discriminant is D. */
  long wD = D_get_wD(D);
  GEN mvec = NUV_find_mvec(N, U, V, wD);
  for(j = 1; j < lg(mvec); j++) vectrunc_append(Dmbatch, mkvec2(Dinfo, gel(mvec, j)) );
  T_A6 += timer_delay(&A6);
  C_A6 ++;

  return wD;
}

/* start of functions for slicing mvec */

/* Given N, returns the lower bound (N^1/4 + 1)^2. */
static GEN
ecpp_qlo(GEN N)
{
  GEN a = sqrtnint(shifti(N, 4), 2);
  GEN b = sqrtnint(shifti(N, 12), 4);
  GEN c = shifti(gen_1, 2);
  GEN d = addii(addii(a, b), c);
  GEN e = shifti(d, -2);
  return e;
}

/* Given a vector Dmqvec whose components are of the form [m, q]
     which is sorted in increasing q.
   This function returns a sliced vector containing only
     the components whose q > (N^1/4 + 1)^2. */
static long
atleast_qlo(GEN q, GEN qlo)
{
  if( cmpii(q, qlo) > 0) return 1;
  else return 0;
}

static long
gains_bits(GEN q, long goal)
{
  if( expi(q) < goal ) return 1;
  else return 0;
}

/* FIXME: merge into two functions. tablesearch? ZV_search? */
static long
binsearch_atleast_qlo(GEN v, long lo, long hi, GEN qlo)
{
  while(lo < hi){
    long mi = lo + (hi - lo)/2;
    if( atleast_qlo( gel(v, mi), qlo ) ) hi = mi;
    else lo = mi + 1;
  }
  if( atleast_qlo( gel(v, lo), qlo ) ) return lo;
  return -1;
}

static long
binsearch_gains_bits(GEN v, long lo, long hi, long goal)
{
  while(lo < hi){
    long mi = lo + (hi - lo)/2 + 1;
    if( gains_bits( gel(v, mi), goal ) ) lo = mi;
    else hi = mi - 1;
  }
  if( gains_bits( gel(v, lo), goal ) ) return lo;
  return 0;
}

static GEN
Dmqvec_slice_Dmqvec(GEN N, GEN Dmqvec, GEN param)
{
  pari_sp av = avma;

  Dmqvec = gen_sort(Dmqvec, NULL, &sort_Dmq_by_bits_gained); /* FIXME: sort more precisely */
  long lgDmqvec = lg(Dmqvec);
  GEN qvec = Dmqvec_to_qvec(Dmqvec);

  GEN qlo = ecpp_qlo(N);
  long lo_ind = binsearch_atleast_qlo(qvec, 1, lgDmqvec-1, qlo);
  if(lo_ind == -1){ avma = av; return NULL; }

  long bitgain = 1; /* FIXME: make it definable by the user */
  long goal = expi(N)-bitgain;
  long hi_ind = binsearch_gains_bits(qvec, 1, lgDmqvec-1, goal);

  Dmqvec = vecslice(Dmqvec, lo_ind, hi_ind);
  gerepileall(av, 1, &Dmqvec);
  return Dmqvec;
}

/* end of functions for slicing mvec */

/* start of functions for (batch) factoring */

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
Dmq_factor_Dmqvec(GEN N, GEN Dmq, GEN param)
{
  GEN curr_primorial = ecpp_param_get_primorial(param);

  pari_timer B1;
  pari_timer B2;

  /* B1: Factor by batch. */
  timer_start(&B1);
  GEN Dmqvec = Dmvec_batchfactor_Dmqvec(Dmq, curr_primorial);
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

/* Input is Dmq. */
static long
Dmq_isgoodq(GEN v)
{
  /* B3: Check pseudoprimality of each q on the list. */
  GEN q = gel(v, 3);
  pari_timer B3;
  timer_start(&B3);
  long is_pseudoprime = BPSW_psp_nosmalldiv(q);
  T_B3 += timer_delay(&B3);
  C_B3 ++;
  return is_pseudoprime; /* did not find for this m */
}

/* Dmq macros */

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

/* This is the downrun.
   It tries to find [N, D, m, q].
   If N is small, terminate.
   It starts with finding the square root of D modulo N.
   It then uses this square root for cornacchia's algorithm.
   If there is a solution to U^2 + |D|V^2 = 4N, use it to find candidates for m.
   Remove small factors of m.
   If the resulting number is prime, check if it is a pseudoprime.
   Apply optimizations to choose the best m and q.
   Call downrun again. */
static GEN
N_downrun_NDmq(GEN N, GEN param, long *depth)
{
  pari_sp ave = avma;
  pari_timer T;
  timer_start(&T);
  long i, j;
  long expiN = expi(N);

  /* Unpack trustbits. */
  long trustbits = ecpp_param_get_trustbits(param);
  if(expiN < trustbits) return gerepilecopy(ave, mkvec(N));

  /* This means we're going down the tree. */
  *depth += 1;

  /* Unpack maxcnum. */
  long maxcnum = ecpp_param_get_maxcnum(param);

  /* Unpack primelist, disclist. */
  GEN primelist = ecpp_param_get_primelist(param);
  GEN disclist = ecpp_param_get_disclist_raw(param);
  long lgdisclist = lg(disclist);

  /* Initialize sqrtlist for this N. */
  GEN sqrtlist; primelist_sqrtlist_init(primelist, &sqrtlist);

  /* Precomputation for batch size t. */
  long t = expiN >> ecpp_param_get_batchsize(param);
  if( t < 1 ) t = 1;

  /* Less strict if the number is low. */
  if( expiN < 40 ) t = 1;
  if( expiN < 40 ) ecpp_param_set_bitgain(param, 1);

  /* Precomputation for taking square roots.
       y will be needed for Fp_sqrt_i
  */
  GEN y = Fp_2gener(N);
  /* FIXME: If y is NULL then FAIL */

  /* Print the start of this iteration. */
  dbg_mode() err_printf(ANSI_COLOR_BRIGHT_CYAN "\n[ %3d | %4ld bits]" ANSI_COLOR_RESET, *depth, expiN);

  /* Initialize Dmbatch
       It will be populated with candidate cardinalities on Phase I (until its length reaches at least t).
       Its elements will be factored on Phase II.
       We allocate a vectrunc_init of t+7.
  */
  GEN Dmbatch = vectrunc_init(t+7);

  /* Number of cardinalities collected so far.
     Should always be equal to lg(Dmbatch)-1. */
  long numcard = 0;

  /* i determines which discriminant we are considering. */
  i = 1;
  long FAIL = 0;
  /* FIXME: Simplify these loops. */
  while(!FAIL){

    /* Dmbatch begins "empty", but we keep the allocated memory. */
    setlg(Dmbatch, 1);
    numcard = 0;

    /* PHASE I:
       Go through the D's and search for canidate m's.
       We fill up Dmbatch until there are at least t elements.
    */

    long last_i;
    while( i < lgdisclist ){
      if( earlyabort_cnum(param, maxcnum, depth, i) ) FAIL = 1;
      if( FAIL ) break; /* FIXME: merge with previous line? */
      GEN Dinfo = gel(disclist, i);
      numcard += D_collectcards(N, param, Dinfo, sqrtlist, y, Dmbatch);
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
    pari_timer F;
    timer_start(&F);
    GEN Dmqlist = Dmq_factor_Dmqvec(N, Dmbatch, param);

    /* Display time. */
    dbg_mode() err_printf("  %ld", timer_delay(&F));

    /* If none left, move to the next discriminant. */
    if(Dmqlist == NULL) continue;

    long lgDmqlist = lg(Dmqlist);

    /* If we are cheating by adding class numbers, sort by class number instead. */
    /* FIXME: compare poldegree instead of maxcnum*/
    if( maxcnum <= umael3(ecpp_param_get_disclist_raw(param), last_i, 1, 2) )
      Dmqlist = gen_sort(Dmqlist, NULL, &sort_Dmq_by_cnum);

    /* Check pseudoprimality before going down. */
    long bitgain = ecpp_param_get_bitgain(param);

    for(j = 1; j < lgDmqlist; j++){

        GEN Dmq = gel(Dmqlist, j);
        GEN D = Dmq_get_D(Dmq);
        GEN m = Dmq_get_m(Dmq);
        GEN q = Dmq_get_q(Dmq);

        if(bitgain > expiN - expi(q)){
          dbg_mode() err_printf(ANSI_COLOR_BRIGHT_RED "  x" ANSI_COLOR_RESET);
          continue;
        }

        dbg_mode() err_printf(ANSI_COLOR_BRIGHT_BLUE "  %ld" ANSI_COLOR_RESET, Dmq_get_cnum(Dmq));
        dbg_mode() err_printf(ANSI_COLOR_BLUE "  %ld" ANSI_COLOR_RESET, expiN - expi(q));

        long a = Dmq_isgoodq(Dmq);
        if( !a ) continue;

        dbg_mode() err_printf(ANSI_COLOR_BRIGHT_GREEN "  [%Ps ~ %ld]" ANSI_COLOR_RESET, D, Dmq_get_cnum(Dmq));
        dbg_mode() err_printf(ANSI_COLOR_BRIGHT_RED "\n       %5ld bits " ANSI_COLOR_RESET, expi(q)-expiN);

        /* Cardinality is pseudoprime. Call the next downrun! */
        GEN ret = N_downrun_NDmq(q, param, depth);

        /* That downrun failed. */
        if(ret == NULL) {
          dbg_mode() err_printf(ANSI_COLOR_MAGENTA "\n[ %3d | %4ld bits]" ANSI_COLOR_RESET, *depth, expiN);
          continue;
        }

        /* That downrun succeeded. */
        GEN NDmq = mkvec5(N, D, m, q, y);
        return gerepilecopy(ave, mkvec2(NDmq, ret));

    }

    /* We have exhausted all the discriminants. */
    if(i >= lgdisclist) FAIL = 1;

  }

  /* FAILED */
  FAILS++;
  (*depth)--;
  return NULL;
}

/* This call the first downrun.
   Then unravels the skeleton of the certificate.
   This returns a vector of the form [N, D, m, q]. */
static GEN
ecpp_step1(GEN N, GEN param)
{
  long depth = 0;
  GEN downrun = N_downrun_NDmq(N, param, &depth);
  if(downrun == NULL) return NULL;

  long i;
  long lgret = depth+1;
  /* FIXME: move to function flatten cert */
  GEN ret = cgetg(lgret, t_VEC);
  GEN x = downrun;
  for(i = 1; i < lgret; i++){
    gel(ret, i) = gel(x, 1);
    x = gel(x, 2);
  }

  return ret;
}

/* end of functions for step 1 */

/* This is the main function called.
   The input is an integer N.
   It uses the precomputation step0 done in ecpp_step0. */
GEN
ecpp(GEN N, GEN para, GEN* X0)
{

  pari_sp av = avma;
  FAILS = 0;

  /* Set trustbits. */
  pari_timer paraminit;
  timer_start(&paraminit);
  GEN param = ecpp_param_init(N, para);
  long trustbits = ecpp_param_get_trustbits(param);
  if(expi(N) < trustbits) return gerepilecopy(av, mkvecn(0));

  /* Timers */
  pari_timer T;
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

  GEN step1;
  if(param == NULL) abort();

  timer_start(&T);

  step1 = NULL;
  /* FIXME: What to do when FAIL */
  // while(1){
    // dbg_mode() ecpp_printparam(param);
    step1 = ecpp_step1(N, param);
    if(step1 == NULL) return strtoGENstr("FAIL");
    // if(step1 == NULL) ecpp_param_increase(&param); /* FIXME */
    // else break;
  // }

  GEN answer = ecpp_step2(step1);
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

  GEN T_A0 = mkvecsmalln(6, T_A1, T_A2, T_A3, T_A4, T_A5, T_A6);
  GEN T_B0 = mkvecsmalln(3, T_B1, T_B2, T_B3);
  GEN T_C0 = mkvecsmalln(3, T_C1, T_C2, T_C3);
  GEN T_D0 = mkvecsmalln(2, T_D1, T_D2);

  GEN C_A0 = mkvecsmalln(6, C_A1, C_A2, C_A3, C_A4, C_A5, C_A6);
  GEN C_B0 = mkvecsmalln(3, C_B1, C_B2, C_B3);
  GEN C_C0 = mkvecsmalln(3, C_C1, C_C2, C_C3);
  GEN C_D0 = mkvecsmalln(2, C_D1, C_D2);

  GEN T_ = mkvec4(T_A0, T_B0, T_C0, T_D0);
  GEN C_ = mkvec4(C_A0, C_B0, C_C0, C_D0);
  if(X0) *X0 = mkvec3(T_, C_, stoi(FAILS));

  gerepileall(av, 1, &answer);
  return answer;
}

static GEN
cert_out(GEN x)
{
  long i;
  long lgx = lg(x);
  pari_str str;
  str_init(&str, 1);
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

/* magma_print prints a magma certificate */
static GEN
magma_print(const char *s)
{
  /* FIXME */
  // GEN str = cgetg(,t_STR)
  // char *ret = GSTR(str);
  /* ***** */

  long count = 0;
  long length = 0;
  long i;
  for(i = 0; ; i++){
    if(s[i] == '\0') break;
    if(s[i] == '[') count++;
    length++;
  }
  char ret[length+count*6+1];
  long j = 0;
  for(i = 0; ; ){
    if(s[j] == '['){
      ret[i] = '[';
      ret[i+1] = '*';
      ret[i+2] = ' ';
      i+=3; j++;
      continue;
    }
    if(s[j] == ']'){
      ret[i] = ' ';
      ret[i+1] = '*';
      ret[i+2] = ']';
      i+=3; j++;
      continue;
    }
    ret[i] = s[j];
    if(ret[i] == '\0') break;
    i++; j++;
  }
  return strtoGENstr(ret);
}

static GEN
magma_out(GEN x)
{
  long size = lg(x);
  GEN vec = cgetg(size, t_VEC);
  long i;
  for(i = 1; i<size; i++){
    GEN xi = gel(x, i);
    GEN N = cert_get_N(xi);
    GEN D = cert_get_D(xi);
    GEN m = cert_get_m(xi);
    GEN q = cert_get_q(xi);
    GEN E = cert_get_E(xi);
    GEN P = cert_get_P(xi);
    GEN Pmagma = mkvec3(gel(P,1), gel(P,2), gen_1);
    GEN qmagma = mkvec(mkvec2(q, gen_1)); /* FIXME */
    gel(vec, i) = mkvecn(7, N, D, gen_m1, m, E, Pmagma, qmagma); /* FIXME */
  }
  // return magma_print(pari_sprintf("%Ps", vec));
  return magma_print(GSTR(GENtoGENstr(vec)));
}

static GEN
primo_out(GEN x)
{

  long size = lg(x);

  pari_str ret;
  str_init(&ret, 1);

  str_printf(&ret, "[PRIMO - Primality Certificate]\n");
  str_printf(&ret, "Format=4\n");
  str_printf(&ret, "TestCount=%ld\n", size-1);
  str_printf(&ret, "\n");
  str_printf(&ret, "[Candidate]\n");
  str_printf(&ret, "N=$%P0X\n", cert_get_N(gel(x, 1)));
  str_printf(&ret, "\n");

  long i;
  for(i = 1; i<size; i++){

    str_printf(&ret, "[%ld]\n", i);

    GEN xi = gel(x, i);
    GEN N = cert_get_N(xi);
    GEN D = cert_get_D(xi);
    // GEN m = cert_get_m(xi);
    // GEN q = cert_get_q(xi);
    // GEN t = cert_get_t(xi);
    // GEN P = cert_get_P(xi);
    // GEN a = cert_get_a4(xi);
    // GEN b = cert_get_a6(xi);
    // GEN x = gel(P, 1);
    // GEN y = gel(P, 2);
    GEN disp;

    GEN S = cert_get_s(xi);
            str_printf(&ret, "S=$%P0X\n", S);

    GEN W = cert_get_t(xi);
            disp = W;
            if( signe(disp) >= 0 ) str_printf(&ret, "W=$%P0X\n", disp);
            else str_printf(&ret, "W=-$%P0X\n", negi(disp));

    GEN schwifti = shifti(N, -1);
    GEN J, T, A, B;

    switch( D_get_wD(D) ){
      case 2:{
        J = cert_get_J(xi);
            disp = Fp_center(J, N, schwifti);
            if( signe(disp) >= 0 ) str_printf(&ret, "J=$%P0X\n", disp);
            else str_printf(&ret, "J=-$%P0X\n", negi(disp));
        T = cert_get_T(xi);
      } break;
      case 4:{
        T = cert_get_T(xi);
        A = gen_1;
            disp = Fp_center(A, N, schwifti);
            if( signe(disp) >= 0 ) str_printf(&ret, "A=$%P0X\n", disp);
            else str_printf(&ret, "A=-$%P0X\n", negi(disp));
        B = gen_0;
            disp = Fp_center(B, N, schwifti);
            if( signe(disp) >= 0 ) str_printf(&ret, "B=$%P0X\n", disp);
            else str_printf(&ret, "B=-$%P0X\n", negi(disp));
      } break;
      case 6:{
        T = cert_get_T(xi);
        A = gen_0;
            disp = Fp_center(A, N, schwifti);
            if( signe(disp) >= 0 ) str_printf(&ret, "A=$%P0X\n", disp);
            else str_printf(&ret, "A=-$%P0X\n", negi(disp));
            // GEN bx = Fp_mul(b, x, N);
            // GEN yy = Fp_sqr(y, N);
        B = gen_1;
            disp = Fp_center(B, N, schwifti);
            if( signe(disp) >= 0 ) str_printf(&ret, "B=$%P0X\n", disp);
            else str_printf(&ret, "B=-$%P0X\n", negi(disp));
      } break;
    }

    disp = T;
    if( signe(disp) >= 0 ) str_printf(&ret, "T=$%P0X\n", disp);
    else str_printf(&ret, "T=-$%P0X\n", negi(disp));
    str_printf(&ret, "\n");

  }

  return strtoGENstr(ret.string);
}

/* functions related to the certificate */

GEN
ecpp_cert(GEN cert, long flag, ulong trustbits)
{
  switch(flag){
    case 1: return magma_out(cert);
    case 2: return primo_out(cert);
    default: return cert_out(cert);
  }
}

long /* FIXME */
ecpp_iscert(GEN cert, ulong trustbits)
{

  if(typ(cert) != t_VEC) pari_err_TYPE("ecppiscert", cert);
  if(lg(cert) == 1) return 1;

  pari_sp av = avma;

  GEN N, m, q = gen_0, P, a;
  long lgcert = lg(cert);

  long i;
  for(i = 1; i < lgcert; i++){

    GEN certi = gel(cert, i);
    if(lg(certi)-1 != 5) pari_err(e_DIM, "ecppiscert");

    N = cert_get_N(certi);
    if( typ(N) != t_INT ) pari_err(e_TYPE, "ecppiscert", N);

    /* Check if N > 1 */
    if( signe(N) != 1 ) return 0;

    /* Check if N is not divisible by 2 or 3 */
    if( !isint1( gcdii(N, stoi(6)) ) ) return 0;

    /* W must be in the Hasse interval and other checks */

    /* Check if N matches the q from the previous entry. */
    if(i > 1 && !equalii(N, q)){
      dbg_mode() pari_warn(warner, "ecppiscert: N of one entry does not match q of the previous", i);
      return 0;
    }


    m = cert_get_m(certi);
    if( typ(m) != t_INT ) pari_err(e_TYPE, "ecppiscert", m);
    if( signe(m) < 1 ) return 0;

    q = cert_get_q(certi);
    if( typ(q) != t_INT ) pari_err(e_TYPE, "ecppiscert", q);
    if( signe(q) < 1 ) return 0;

    a = cert_get_a4(certi);
    if( typ(a) != t_INT ) pari_err(e_TYPE, "ecppiscert", a);

    P = cert_get_P(certi);
    if( typ(P) != t_VEC ) pari_err(e_TYPE, "ecppiscert", P);
    if( lg(P)-1 != 2 ) pari_err(e_DIM, "ecppiscert");

    GEN r;
    GEN s = dvmdii(m, q, &r);

    long cnd1 = ( isintzero(r) );
    long cnd2 = ( cmpii(q, ecpp_qlo(N) ) > 0 );
    long cnd3 = ( ell_is_inf( FpE_mul(P, m, a, N) ) );
    long cnd4 = ( !ell_is_inf( FpE_mul(P, s, a, N) ) );
    if(cnd1 == 0 || cnd2 == 0 || cnd3 == 0 || cnd4 == 0){
      // if(cnd1 == 0) pari_err_DOMAIN("ecppiscert", "q", "does not divide m =", m, q);
      // if(cnd2 == 0) pari_err_DOMAIN("ecppiscert", "q", "<= (N^(1/4) + 1)^2 =", ecpp_qlo(N), q);
      // if(cnd3 == 0) pari_err_DOMAIN("ecppiscert", "mP", "!= ", gen_0, FpE_mul(P, m, a, N));
      // if(cnd4 == 0) pari_err_DOMAIN("ecppiscert", "sP", "== ", gen_0, FpE_mul(P, s, a, N));
      if(cnd1 == 0) pari_err_DOMAIN("ecppiscert", pari_sprintf("cert[%ld]", i), "q does not divide m", mkvec2(q, m), gel(cert, i));
      if(cnd2 == 0) pari_err_DOMAIN("ecppiscert", pari_sprintf("cert[%ld]", i), "q <= (N^(1/4) + 1)^2 =", ecpp_qlo(N), gel(cert, i));
      if(cnd3 == 0) pari_err_DOMAIN("ecppiscert", pari_sprintf("cert[%ld]", i), "mP != ", gen_0, gel(cert, i));
      if(cnd4 == 0) pari_err_DOMAIN("ecppiscert", pari_sprintf("cert[%ld]", i), "sP == ", gen_0, gel(cert, i));
      avma = av;
      return 0;
    }
  }

  if(expi(q) > trustbits){
    dbg_mode() pari_warn(warner, "ecppiscert: last q was not small enough to be assumed prime");
    return -(lgcert-1);
  }

  avma = av;
  return 1;
}
