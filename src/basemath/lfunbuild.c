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
/**           L-functions: build/extend Dirichlet series           **/
/**                                                                **/
/********************************************************************/

#include "pari.h"
#include "paripriv.h"

/*******************************************************************/
/*                   Framework                                     */
/*******************************************************************/

/* framework data */

/* indices used throughout:
 * - k usual index in Z: k=1,2,3,...
 *   the Dirichlet series is k-indexed by default
 * - s smooth order, depends on local degrees:
 *   e.g. s = [2,4,8,3,6,24,9,18,...]
 *   the equations are rewritten using s indices to reflect
 *   the blocks arising from Euler multiplicativity relations
 * - j levels of the tree (primes and their first powers)
 *   [2,3,4,5,9,11,13,...]
 *   nj number of such levels/blocks
 *   sj start of block j
 * - l prime index p[l] = prime(l)
 *   nl number of primes considered
 *   lj index of prime at level j
 *
 * Relations between these indices are stored in the
 * S table, which is a vector of
 *   [ p^{e_p}, p, e, m, k ]
 * where $k=p^em$ and $e_p=min(e,d_p)$
 *  with $e_p=\floor{d/2}$ if $p\nmid N$, and $d_p=d-1$ otherwise,
 * and such that S is sorted by lexicographically increasing $[p^{e_p}, m]$.
 *
 * Dirichlet coefficient k is determined by coefficients p'^e'<=p^{e_d}
 *
 * - The levels correspond to all blocks of same $p^{e_d}$ prefix,
 *   sorted by increasing $p^{e_d}$.
 * - The primes are the values $p$.
 *
 * - s indexed (all precomputed):
 *   - theta equations coeffs x
 *   - bounds B
 * - j indexed:
 *   - precomputed
 *     - sj start of block
 *     - lj prime considered
 *     - weight (=linear form)
 *     - bound  (=tail of sum)
 *     - range for c_{p,e}
 *   - during search
 *     - equation
 *     - loop range
 * - l indexed
 *   - precomputed
 *     - known Euler factors
 *   - during search
 *     - Euler factor F_p
 *     - local sign e(p)
 */

/* TODO:
 * nr and equations could/should become nj... one equation for each level...
 */

/* search type, could be a ldata */
#define get_ldesc(F)     gel(F, 1)
  #define get_ld(F)      gel(F, 1)[1]  /* degree */
  #define get_lw(F)      gel(F, 1)[2]  /* motivic weight */
  #define get_lN(F)      gel(F, 1)[3]  /* conductor */
  #define get_leps(F)    gel(F, 1)[4]  /* root number */
  #define get_lchi(F)    gel(F, 1)[5]  /* central character */
  #define DATALENGTH     6
/* search parameters */
/*# define get_params(F)   gel(F, 2)*/
  #define get_nk(F)      gel(F, 2)[1]  /* number of coefficients */
  #define get_nl(F)      gel(F, 2)[2]  /* number of primes */
  #define get_nj(F)      gel(F, 2)[3]  /* number of levels considered (primes with multiplicities) */
  #define get_nr(F)      gel(F, 2)[4]  /* number of equations */
  #define get_pemax(F)   gel(F, 2)[5]  /* max value searched */
  #define get_prec(F)    gel(F, 2)[6]  /* precision */
  #define PARAMLENGTH    7

/* s and j index (s = coeffs, j = levels) */
#define get_S(F)         gel(F, 3)     /* smooth ordered integers */
  /* access S */
  #define get_ped(s)     gel(S, s)[1]
  #define get_p(s)       gel(S, s)[2]
  #define get_e(s)       gel(S, s)[3]
  #define get_m(s)       gel(S, s)[4]
  #define get_k(s)       gel(S, s)[5]

#define get_levels(F)    gel(F, 4)     /* start of j ranges */
  #define get_sj(F,j)    get_levels(F)[j]

/* s-indexed */
#define get_X(F)         gel(F, 6)     /* mellin transforms */
#define get_B(F)         gel(F, 7)     /* bounds on ak coefficients */
                                       /* FIXME: not used */
/* j-indexed */
#define get_lpe(F)       gel(F, 5)     /* index of prime at level j */
  #define get_lj(F,j)    gmael(F, 5, j)[1]
  #define get_pj(F,j)    gmael(F, 5, j)[2]
  #define get_ej(F,j)    gmael(F, 5, j)[3]
#define get_crange(F)      gel(F, 8)     /* bounds on c_j coefficients */
  #define get_crangej(F,j) gmael(F, 8, j)
#define get_sym(F)       gel(F, 13)
  #define get_symj(F,j)  gmael(F, 13, j)

#define get_W(F)         gel(F, 10)    /* linear forms */
  #define get_Wj(F,j)    gmael(F, 10, j)

#define get_R(F)         gel(F, 11)    /* right hand sides */
  #define get_Rj(F,j)    gmael(F, 11, j)

/* l-indexed */
#define get_dl(F)        gel(F,12)
#define get_pol(F)       gel(F, 9)     /* formal euler polynomials for prime l */
  #define get_Fl(F,l)    gmael(F, 9, l)
  #define get_Fle(F,l,e) gmael3(F, 9, l, e) /* either range or value or mul */

#define FWKLENGTH      14

/* s indexed */
/* l indexed */

/* search tree */

/* [A, C, j, count, keepA ] */
#define get_A(T)      gel(T, 1)  /* Dirichlet coefficients, t_VECSMALL or t_VEC, k-indexed */
#define get_C(T)      gel(T, 2)  /* Euler factors, t_VECSMALL or t_VEC, l,e indexed */
#define get_Y(T)      gel(T, 3)  /* sum akXk, j+1 indexed */
#define get_apx(T)    gel(T, 4)  /* ap(x), j indexed */
#define get_loop(T)   gel(T, 5)  /* range on x, j indexed */
#define get_count(T)  gel(T, 6)  /* number of nodes visited at each level, t_VECSMALL */

#define get_params(T) gel(T, 7)  /* number of results wanted/found/stored */
#define get_maxkeep(T)  gel(T, 7)[1]
#define get_found(T)  gel(T, 7)[2]
#define TREEPARLENGTH 2  /* used with mkvecsmalln */

#define get_store(T)  gel(T, 8)  /* results kept so far */
#define TREELENGTH   9

#define getAk(k)       gmael2(T, 1, k)
#define getAks(s)      gmael2(T, 1, get_k(s))
#define getAms(s)      gmael2(T, 1, get_m(s))
#define getPl(l)       gmael2(T, 2, l)
#define getPle(l,e)    gmael3(T, 2, l, e)
#define getPj(F,j)     getPl(get_lj(F,j))
#define getPje(F,j,e)  getPle(get_lj(F,j), e)
#define getYj(T, j)    gmael2(T, 3, j)
#define getapxj(T, j)  gmael2(T, 4, j)
#define getjloop(T,j)  gmael2(T, 5, j)
#define get_stored(T,k) gmael(T, 8, k)

/* algorithm to compute framework:
 *
 * compute prime indexes and store known Euler factors
 * compute seach exponents
 * compute smooth numbers
 * order them
 * compute levels
 * compute equations
 * compute weights for each level
 * if there are more equations that levels, keep only
 * equation for each level
 * compute tails
 */
static void
setPje(GEN F, GEN T, long j, GEN x)
{
  long e = get_ej(F, j), l = get_lj(F, j), d = get_ld(F);
  //pari_printf("..set P[%ld,%ld]=%Ps\n..now=",l,e,x);
  getPle(l, e) = x;
  /* use symmetry for good primes */
  if(!gequal0(get_symj(F,j)))
    getPle(l, d-e) = gmul(get_symj(F,j), x);
  //output(getPl(l));
}
/* FIXME: deprecated */
GEN
compute_pemax(long K, long d, long N, GEN known)
{
  /* save max search exponent for prime p */
  GEN pemax = zero_Flv(K);
  long k, p, dp;
  /* conductor info */
  if(N>1) {
    GEN P = gel(factoru(N), 1);
    for(k=1; k<lg(P); k++)
      pemax[P[k]] = upowuu(P[k], d-1);
    }
  if(known && typ(known) == t_VEC && lg(known)>1)
  {
    GEN Fp;
    for(k=1; k<lg(known); k++)
    {
      if(lg(gel(known, k))!=3)
        pari_err(e_MISC, "known should be a list [p,Fp]");
      p = itou(gmael(known, k, 1));
      Fp = gtovec(gmael(known, k, 2));
      dp = lg(Fp)-2;
      if(dp<0)
        pari_err(e_MISC, "empty factor");
      pemax[p] = upowuu(p, dp);
    }
  }
  return pemax;
}

/* FIXME: deprecated */
/* list numbers using smooth ordering, where
 * k < p^e if k is p-smooth and p^e does not divide k
 *
 * FIXME: should use d-1 instead of d/2 when p | N >>> seems already done
 *
 * if known is set, it is a list of primes where the local factor is known
 *
 * if numdiv is set, compute the number of divisors of integers k at the same time.
 */
GEN
smoothnumbers(long nk, long d, long N, GEN pemax, GEN numdiv)
{
  GEN S, PE, P, E;
  ulong k, p, e, pe, ped, l, ed;
  pari_sp av = avma;
  ed  = d/2;
  S = cgetg(nk+1, t_COL);
  gel(S, 1) = mkvecsmall5(1,1,1,1,1);
  if (numdiv)
  {
    if(typ(numdiv)!=t_VECSMALL || lg(numdiv) != nk+1)
      pari_err(e_MISC, "numdiv must be a vecsmall of length nk");
    numdiv[1] = 1;
  }
  if(!pemax)
    pemax = zero_Flv(nk);
  for(k=2; k<=nk; ++k)
  {
    if(pemax[k] || uisprime(k))
    {
      /* k is prime */
      p = k; e = 1;
      if( !pemax[k] )
      {
        /* if bad euler factor go up to d-1 else up to ed */
        if (N && !smodss(N, p))
          pemax[p] = upowuu(p, d-1);
        else
          pemax[p] = upowuu(p, ed);
      }
      ped = minuu(pemax[p], p);
      gel(S, k) = mkvecsmall5(ped, p, e, 1, k);
      if(numdiv) numdiv[k] = 2;
    }
    else
    {
      PE = factoru(k);
      P = gel(PE, 1); E = gel(PE, 2); l = lg(E) - 1;
      p = P[l]; e = E[l];
      pe = upowuu(p, e);
      ped = minuu(pemax[p], pe);
      gel(S, k) = mkvecsmall5(ped, p, e, k / pe, k);
      if(numdiv)
      {
        long i;
        for (i=1; i<=l; i++) E[i]++;
        numdiv[k] = zv_prod(E);
      }
    }
  }
  return gerepilecopy(av, vecsort0(S, NULL, 0));
}

/* compute the lists
 * [ p^ed, p, e, m, k], [ s0 ]
 * for each integer k = p^e*m, with
 * p,e,m,k such that k=p^em, p\nmid m, p largest prime factor of k
 * ed the max power to look for (ed=d/2 if p is good, d-1 if p is bad)
 * s0 the number of divisors of k
 */

/* dl vecsmall of [dp] */
GEN
fulleratos(long nk, long d, GEN de)
{
  GEN numdiv, S;
  long dp, l = 0, p;
  pari_sp av = avma;
  numdiv = zero_Flv(nk);
  S = cgetg(nk+1, t_COL);
  numdiv[1] = 1;
  gel(S, 1) = mkvecsmall5(1,1,1,1,1);
  for(p=2; p<=nk; ++p)
  {
    if(!numdiv[p])
    {
      /* p is prime */
      long k, m, e, ped;
      if(de&&++l==lg(de)) de = NULL;
      dp = (de && de[l] < d) ? de[l] : d/2;
      for(k = p; k <= nk; k += p)
      {
        /* get power of p */
        for(m=k,e=0;m%p==0;m/=p) e++;
        ped = upowuu(p,minuu(e,dp));
        if(!numdiv[k])
          numdiv[k] = e+1;
        else
          numdiv[k] *= (e+1);
        gel(S, k) = mkvecsmall5(ped, p, e, m, k);
      }
    }
  }
  return gerepilecopy(av, mkvec2(vecsort0(S, NULL, 0),numdiv));
}

/* FIXME: deprecated */
/* index of prime concerned by each level */
GEN
compute_lj(GEN S, GEN levels)
{
  GEN lj;
  ulong j, nj;
  nj = lg(levels);
  lj = cgetg(nj, t_VECSMALL);
  /* stupid algorithm but that's enough */
  for(j=1;j<nj;++j)
    lj[j] = uprimepi(get_p(levels[j]));
  return lj;
  //for(p=pmax=1,l=1;j=1; j<=nj; ++j)
  //{
  //  long s = level[j];
  //  if(get_e(s)==1)
  //    lj[j] = l++;
  //  else
  //    break;
  //}
  //return lj;
}

/* compute list of levels in search tree for degree d,
 * gives the start of each level */
GEN
compute_levels(GEN S, ulong pedmax)
{
  GEN index, levels;
  ulong ped, s, j;
  pari_sp av = avma;
  index = cgetg(lg(S), t_VECSMALL);
  if( pedmax >= lg(S)-5)
    pari_err(e_MISC, "pedmax too large in compute_levels");
  for(ped=1,s=2,j=1;ped<=pedmax;++s)
  {
    if( get_ped(s) > ped )
    {
      index[j++] = s;
      ped = get_ped(s);
    }
  }
  /* truncate at length j */
  levels = cgetg(j, t_VECSMALL);
  for(--j;j>0;--j) levels[j] = index[j];
  return gerepilecopy(av, levels);
}
/* for each level, return [l,p,e] */
GEN
compute_lpe_crange_sym(GEN levels, GEN S, GEN Fl, long d)
{
  long j, nj = lg(levels) - 2; /* warning, never use last level */
  GEN lpe, crange, sym;
  pari_sp av = avma;
  lpe = cgetg(nj+1, t_VEC);
  crange = cgetg(nj+1, t_VEC);
  sym = zerovec(nj);
  for(j=1;j<=nj;++j)
  {
    long l, p, e, s = levels[j];
    p = get_p(s); e = get_e(s);
    l = uprimepi(p);
    gel(lpe, j) = mkvecsmall3(l,p,e);
    gel(crange, j) = gmael(Fl, l, e);
    /* shall we use the symmetry? */
    if( d-e < lg(gel(Fl, l)) && d-e>e && typ(gmael(Fl, l, d-e))!=t_VEC)
      gel(sym, j) = gmael(Fl, l, d-e);
  }
  return gerepilecopy(av, mkvec3(lpe,crange,sym));
}

/*******************************************************************/
/*             Precomputations: coeffs and weights                 */
/*******************************************************************/

GEN gammamellininvrt(GEN K, GEN s, long prec);
/* system L*r of mellin transforms.
 * fixme: could evaluate prec inside
 * to get say 10 digits extraprec
 */
#define TMAX M_PI/2
GEN
parse_T(GEN T)
{
  if (typ(T) == t_INT) {
   long i, t = itou(T)+1;
   T = cgetg(t,t_VEC);
   for(i=1;i<t;i++)
     gel(T,i) = mkfrac(stoi(i),stoi(t));
   /* take ti < d*Pi/4 */
  }
  return T;
}
static GEN
compute_T(GEN T, long d, long prec)
{
  T = gmul(T, gtofp(dbltor(d*TMAX/2), prec));
  T = gexp(gmul(gen_I(),T),prec);
  return T;
}
GEN
compute_Xt(GEN ldata, long L, GEN T, long prec)
{
  GEN Vga, eno, X, sqN;
  long k, d, n, j;
  pari_sp av = avma;
  if(ldata_get_residue(ldata))
    pari_err(e_MISC, "residues not implemented yet");
  d = ldata_get_degree(ldata);
  k = ldata_get_k(ldata);
  Vga = ldata_get_gammavec(ldata);
  eno = ldata_get_rootno(ldata) ;
  sqN = gsqrt(ldata_get_conductor(ldata), prec);
  X = cgetg(L+1, t_COL);
  if( typ(T)!=t_VEC ) T = parse_T(T);
  T = compute_T(T, d, prec);
  for(n=1; n<=L; ++n)
    gel(X, n) = cgetg(lg(T), t_VEC);
    /* t^k/2 K(nt) - eps t^-k/2 K(n/t) */
    GEN K, d2;
    K = gammamellininvinit(ldata_get_gammavec(ldata), 0, prec);
    d2 = gdivgs(gen_2, d);
    for(j = 1; j < lg(T); ++j)
    {
      GEN tj, tjk2, tjN, tjNinv;
      tj = gel(T,j);
      tjk2 = (k%2) ? gsqrt(gpowgs(tj, k), prec) : gpowgs(tj, k/2);
      tjN = gdiv(tj, sqN);
      tjNinv = ginv(gmul(tj,sqN));
      for(n = 1; n <= L; ++n)
      {
        GEN Knt, Kntinv, xn;
        Knt = gammamellininvrt(K, gpow(gmulsg(n, tjN), d2, prec), prec);
        Kntinv = gammamellininvrt(K, gpow(gmulsg(n, tjNinv), d2, prec), prec);
        xn = gsub( gmul(tjk2, Knt), gmul( eno, gdiv(Kntinv, tjk2) ) );
        gmael(X, n, j) = (gequal1(eno)) ? gimag(xn) : gequalm1(eno) ? greal(xn) : xn;
      }
    }
  return gerepilecopy(av, X);
  }

  GEN
compute_X(GEN ldata, long L, long r, long flag, long prec)
{
  GEN Vga, eno, X, sqN;
  long k, d, n, j;
  pari_sp av = avma;
  if(ldata_get_residue(ldata))
    pari_err(e_MISC, "residues not implemented yet");
  d = ldata_get_degree(ldata);
  k = ldata_get_k(ldata);
  Vga = ldata_get_gammavec(ldata);
  eno = ldata_get_rootno(ldata) ;
  sqN = gsqrt(ldata_get_conductor(ldata), prec);
  X = cgetg(L+1, t_COL);
  for(n=1; n<=L; ++n)
    gel(X, n) = cgetg(r+1, t_VEC);
  if(flag == 0)
  {
    /* t^k/2 K(nt) - eps t^-k/2 K(n/t) */
    GEN K, d2, tmax;
    tmax = gtofp(dbltor(d/2*TMAX), prec);
    K = gammamellininvinit(ldata_get_gammavec(ldata), 0, prec);
    d2 = gdivgs(gen_2, d);
    for(j = 1; j <= r; ++j)
    {
      GEN tj, tjk2, tjN, tjNinv;
      tj = gexp(gdivgs(gmulsg(j, gmul(gen_I(), tmax)), r), prec);
      tjk2 = (k%2) ? gsqrt(gpowgs(tj, k), prec) : gpowgs(tj, k/2);
      tjN = gdiv(tj, sqN);
      tjNinv = ginv(gmul(tj,sqN));
      for(n = 1; n <= L; ++n)
      {
        GEN Knt, Kntinv, xn;
        Knt = gammamellininvrt(K, gpow(gmulsg(n, tjN), d2, prec), prec);
        Kntinv = gammamellininvrt(K, gpow(gmulsg(n, tjNinv), d2, prec), prec);
        xn = gsub( gmul(tjk2, Knt), gmul( eno, gdiv(Kntinv, tjk2) ) );
        gmael(X, n, j) = (gequal1(eno)) ? gimag(xn) : gequalm1(eno) ? greal(xn) : xn;
      }
    }
  }
  else
    pari_err(e_MISC, "other types of systems not yet implemented");
  return gerepilecopy(av, X);
}

GEN
compute_B(GEN numdiv, long nk, long d, long w)
{
  long k;
  pari_sp av = avma;
  GEN B = cgetg(nk+1, t_VEC);
  for(k=1; k<= nk; ++k)
    gel(B, k) = sqrti(gmul(powuu(numdiv[k],2*d-2), powuu(k, w)));
  return gerepilecopy(av, B);
}

/*
 hints contains vector of coeffs at index p
 */
GEN
compute_crange(GEN levels, GEN S, long nj, GEN dl, long w, GEN hints)
{
  long j;
  pari_sp av = avma;
  GEN ranges = cgetg(nj+1, t_VEC);
  for(j=1; j <= nj; ++j)
  {
    long p, e, s;
    GEN cmax;
    s = levels[j];
    p = get_p(s); e = get_e(s);
    if(hints&&gel(hints,p)&&gmael(hints,p,e))
      gel(ranges, j) = gmael(hints,p,e);
    else {
      /* FIXME: depends whether dl is real deg or pow... */
      long d, l = uprimepi(p);
      d = dl[l];
      cmax = sqrti(gmul(gsqr(binomialuu(d, e)), powuu(p, e*w)));
      gel(ranges, j) = mkvec2(gneg(cmax), cmax);
    }
  }
  return gerepilecopy(av, ranges);
}

/* compute linear form...
 * s.t. || R.w ||_1 / | X.w | min on | X.w | = 1
 * i.e. || R.w - 1 ||_1 minimum.
 *
 * assume R = [Xs,Xs+1,...]
 *
 */
static GEN
extractRj(GEN X, GEN B, GEN S, long s1, long s2, long nr, long flag)
{
  GEN Rj;
  long s, i, j;
  Rj = cgetg(nr+1, t_MAT);
  for(j=1 ; j<= nr; ++j)
  {
    gel(Rj, j) = cgetg(s2-s1+2, t_COL);
    for(i=1,s=s1; s<=s2; ++s)
      gmael(Rj, j, i++) = gmul(gel(B, get_k(s)), gmael(X, get_k(s), j));
  }
  if (flag)
  {
    /* weight */
    for(i=1;i<=s2-s1+1; ++i)
    {
      GEN w = sqrtr(gnorml2(row(Rj, i)));
      for(j=1; j<=nr; ++j)
        gmael(Rj, j, i) = gdiv(gmael(Rj, j, i), w);
    }
  }
  return Rj;
}

/* argmin |R.w|^2+[X.w - 1|^2, R t_MAT, X t_VEC */
GEN
opt_LS(GEN R, GEN X, long nr)
{
  GEN tR, tX, w;
  /* compute R~*R + */
  tR = shallowtrans(R);
  R = gram_matrix(R);
  tX = shallowtrans(X);
  R = gadd(R, RgC_RgV_mul(tX, X));
  w = gauss(R, tX);
  /*w = gdiv(w, gnorml1_fake(w));*/
  return w;
}

GEN
compute_weight_LS(GEN X, GEN B, GEN S, GEN levels, long nr, long j)
{
  GEN Rj;
  long s, s1, s2;
  s1 = levels[j+1]; s2 = s1+nr+10;
  if(s2 >= lg(X))
  {
    printf("s1=%ld, s2=%ld >= nk =%ld -> ", s1, s2, lg(X)-1);
    pari_err(e_MISC, "not enough terms in X to compute weight");
  }
  s = levels[j];
  Rj = extractRj(X, B, S, s1, s2, nr, 0);
  return opt_LS(Rj, gel(X, get_k(s)), nr);
}

/* R.w = 0 on X.w = 1, assume R has nr-1 rows */
GEN
opt_ker(GEN R, GEN X, long nr)
{
  GEN K, w;
  K = ker(R);
  if(lg(K)<2)
    pari_err(e_MISC, "empty kernel in opt_ker");
  w = gel(K, 1);
  return gdiv(w, RgV_RgC_mul(X, w));
}

GEN
compute_weight_ker(GEN X, GEN B, GEN S, GEN levels, long nr, long j)
{
  GEN Rj;
  long s, s1, s2;
  s1 = levels[j+1]; s2 = s1+nr-2;
  if(s2 >= lg(X))
  {
    printf("s1=%ld, s2=%ld >= nk =%ld -> ", s1, s2, lg(X)-1);
    pari_err(e_MISC, "not enough terms in X to compute weight");
  }
  s = levels[j];
  Rj = extractRj(X, B, S, s1, s2, nr, 0);
  return opt_ker(Rj, gel(X, get_k(s)), nr);
}

GEN
compute_weight_e1(GEN X, GEN B, GEN S, GEN levels, long nr, long j)
{
  GEN lambda;
  lambda = zerocol(nr);
  gel(lambda, 1) = gen_1;
  return lambda;
}

GEN
compute_W(GEN X, GEN B, GEN S, GEN levels, long nj, long nr)
{
  long j;
  pari_sp av = avma;
  GEN (*compute_weight)(GEN, GEN, GEN, GEN, long, long);
  GEN W;
  if (nr==1)
    return const_vec(nj, mkcol(gen_1));
  compute_weight = &compute_weight_LS;
  W = cgetg(nj+1, t_VEC);
  for(j=1; j<= nj; ++j)
    gel(W, j) = (*compute_weight)(X, B, S, levels, nr, j);
  return gerepilecopy(av, W);
}

/* bounds */

GEN
compute_R(GEN S, GEN levels, GEN X, GEN B, GEN W, long nj, long nk)
{
  GEN R;
  long j;
  pari_sp av = avma;
  R = cgetg(nj+1, t_VEC);
  for(j=1; j<=nj; ++j)
  {
    long s;
    GEN b = gen_0;
    for(s = levels[j+1]; s<=nk; ++s)
      b = gadd(b, gmul(gel(B, get_k(s)), mpabs(gmul(gel(X, get_k(s)), gel(W, j)))));
    gel(R, j) = b;
  }
  return gerepilecopy(av, R);
}

GEN
compute_BX(GEN X, GEN B, GEN S, long nk, long nr)
{
  /* BX as a matrix, s-ordered */
  long s;
  GEN BX;
  BX = cgetg(lg(X), t_VEC);
  for(s=1; s<=nk; ++s)
  {
    gel(BX, s) = gmul(gel(X, get_k(s)), gel(B, get_k(s)));
    settyp(gel(BX, s), t_COL);
  }
  return BX;
}

/* FIXME: seems to be the same as vecslice */
static GEN
matslice_shallow(GEN BX, long s1, long ns)
{
  long s;
  GEN res;
  if(s1+ns >= lg(BX))
    pari_err(e_MISC, "not enough terms in X");
  res = cgetg(ns + 1, t_MAT);
  for(s=1; s<= ns; ++s)
    gel(res, s) = gel(BX, s1++);
  return res;
}

/* compute R.matdiag(E)^{-1}.R^T + c.c^T */
static GEN
matRER(GEN R, GEN E, GEN c)
{
  long nr, nc, j, k;
  GEN RER, x;
  nc = lg(R)-1;
  nr = lg(c)-1;
  RER = cgetg(nr+1, t_MAT);
  x = zerocol(nr);
  for(j=1; j<= nr; ++j)
  {
    GEN y = x;
    for(k=1; k<=nc; ++k)
      y = gadd(y, gdiv(gmul(gel(R, k), gmael(R, k, j)), gel(E, k)));
    y = gadd(y, gmul(c, gel(c, j)));
    gel(RER, j) = y;
  }
  return RER;
}

GEN
opt_WLS(GEN R, GEN E, GEN c)
{
  GEN RER;
  RER = matRER(R, E, c);
  return gauss(RER, c);
}

/* sum | x.w | */
static GEN
normL1prod(GEN BX, GEN w, long s, long smax)
{
  GEN b = gen_0;
  for(;s<=smax;++s)
    b = gadd(b, mpabs(RgV_dotproduct(gel(BX, s), w)));
  return b;
}
#if 0
static GEN
vecabsprod(GEN BX, GEN w, long s, long smax)
{
  long i;
  GEN b = cgetg(smax-s+2, t_VEC);
  for(i=1;s<=smax;++s)
    gel(b,i++) = mpabs(RgV_dotproduct(gel(BX, s), w));
  return b;
}
#endif

GEN
opt_iterWLS(GEN R, GEN c, long nit)
{
  GEN E, w;
  long nc = lg(R)-1, i, j;
  pari_sp av = avma;
  E = const_vec(nc, gen_1);
  for(i=0; i<nit; ++i)
  {
    w = opt_WLS(R, E, c);
    /* update weights */
    for(j=1; j<=nc; j++)
      gel(E, j) = mpabs(RgV_dotproduct(gel(R, j), w));
  }
  w = gdiv(w, gnorml1_fake(w));
  return gerepilecopy(av, w);
}

GEN
opt_LS_C(GEN R, GEN X, long nr)
{
  GEN tR, tX, w;
  tR = shallowtrans(R);
  R = RgM_mul(tR, R);
  tX = shallowtrans(X);
  R = gadd(R, RgC_RgV_mul(tX, X));
  tR = shallowtrans(R);
  w = gauss(RgM_mul(tR, R), tX);
  w = gdiv(w, gnorml1_fake(w));
  return w;
}

GEN
compute_W_BX(GEN X, GEN BX, GEN S, GEN levels, long nj, long nr, long wflag, long wlength)
{
  long j;
  GEN W;
  pari_sp av = avma;
  if (nr==1)
    return const_vec(nj, mkcol(gen_1));
  W = cgetg(nj+1, t_VEC);
  for(j=1; j<= nj; ++j)
  {
    long s = levels[j];
    GEN Rj;
    switch (wflag)
    {
      /* FIXME: slice of size nr+10 is not enough... */
      case 0: /* kernel */
        Rj = matslice_shallow(BX, levels[j+1], nr-1);
        gel(W, j) = opt_ker(shallowtrans(Rj), gel(X, get_k(s)), nr);
        break;
      case 1: /* least squares */
        Rj = matslice_shallow(BX, levels[j+1], nr + wlength); /* FIXME: not robust! */
        gel(W, j) = opt_iterWLS(Rj, shallowtrans(gel(X, get_k(s))), 1);
        break;
      case 2: /* weighted least squares */
        Rj = matslice_shallow(BX, levels[j+1], nr + wlength);
        gel(W, j) = opt_iterWLS(Rj, shallowtrans(gel(X, get_k(s))), 2);
        break;
      case 3: /* ith equation */
        gel(W, j) = zerocol(nr);
        if (j>nr) pari_err(e_MISC, "not enough equations");
        gmael(W, j, j) = gen_1;
        break;
      default:
        pari_err(e_MISC, "weight strategy not implemented yet");
        break;
    }
  }
  return gerepilecopy(av, W);
}

/* bounds */
GEN
compute_R_BX(GEN BX, GEN W, GEN S, GEN levels, long nj, long nk)
{
  GEN R;
  long j;
  pari_sp av = avma;
  R = cgetg(nj+1, t_VEC);
  for(j=1; j<=nj; ++j)
  {
    /* FIXME: which one ?
    long s;
    GEN b = gen_0;
    for(s = levels[j+1]; s<=nk; ++s)
      b = gadd(b, mpabs(RgV_dotproduct(gel(BX, s), gel(W, j))));
    gel(R, j) = b;
    */
    gel(R, j) = normL1prod(BX, gel(W, j), levels[j+1], nk);
    /* FIXME: add extra tail ??? */
  }
  return gerepilecopy(av, R);
}
static void
checkparam(long nk, long nr, long wlength, long pedmax)
{
  /* check tail is relatively small, FIXME: wrong estimate */
  if( uprimepi(nk) - uprimepi(pedmax) < nr + wlength )
    pari_warn(warner, "need nk>%ld to reach p^e=%ld with current parameters,"
        " consider nk~%ld",
        nk,pedmax,uprime(uprimepi(pedmax)+nr+wlength));
}
static void
checkprec(GEN ldata, long nk, double tmax, long *prec)
{
  long smallprec = 5, d = ldata_get_degree(ldata), bitprec;
  GEN size, x;
  /* FIXME: use nk ! */
  x = expIr(gtofp(dbltor(d*TMAX*tmax/2), smallprec));
  x = gmulsg(nk,gdiv(x,gsqrt(ldata_get_conductor(ldata),smallprec)));
  size = gabs(gammamellininv(ldata_get_gammavec(ldata), x, 0, smallprec), smallprec);
  //*prec = itou(mpceil(mpdiv(mplog(size),mplog2(smallprec))));
  bitprec = -expo(size)+20; /* guard */
  if(*prec && nbits2prec(bitprec)>*prec)
    pari_warn(warner, "need absolute precision %ld bits\n",bitprec);
  *prec = nbits2prec(bitprec);
  /* TODO: check this estimate... */
  /* prec: > 2PI/d*(pemax/sqrt(N))^(2/d) */
}

/* init framework */

/* X should be
 * either a t_MAT (or t_VEC) of equations... kept as t_VEC
 *     or a vector [K, [t_1,... t_r], {wflag, wparam} ]
 *     or a vector [K, r, {wflag, wparam} ]
 *     where K is the number of coefficients, r the number of equations,
 *     and wflag, wparams parametrize the prime equation crafting
 */
static GEN
parse_X(GEN ldata, GEN X, long *wflag, long *wlength, long *prec)
{
  if (!X)
      pari_err(e_MISC, "X should be a vector [K,[t1,t2,...],{wflag}]"\
          "or a column [X1,X2,X3,...]~");
  if(typ(X)==t_COL)
    return X;
  if(typ(X)==t_VEC && lg(X)>= 3)
  {
    if(typ(gel(X, 1))==t_COL&&typ(gel(X,2))==t_INT)
    {
      /* [ X, wflag, {wlength} ] */
      long nr;
      X = gel(X, 1);
      nr = lg(gel(X, 1)-1);
      *wflag = itou(gel(X,2));
      if(lg(X)>=4&&typ(gel(X,3))==t_INT)
        *wlength = itou(gel(X, 3));
      //else
      //  *wlength = nr;
      //checkparams(ldata, nk, nr, pedmax, tmax, &prec);
      /* do not check consistency, but not used...*/
      *prec = realprec(gmael(X, 1, 1));
      return X;
    }
    if(typ(gel(X, 1))==t_INT)
    {
      /* [ K, {t}, {w}, {wparam} ] */
      long nk, nr;
      double tmax;
      GEN T = parse_T(gel(X, 2));
      nr = lg(T)-1;
      nk = itou(gel(X,1));
      tmax = rtodbl(gel(T, vecindexmax(T)));
      if(lg(X)>=4) *wflag = itou(gel(X, 3));
      if(lg(X)>=5)
        *wlength = itou(gel(X, 4));
      //else
      //  *wlength = nr;
      checkprec(ldata, nk, tmax, prec);
      //printf("require prec=%ld, take %ld instead\n",*prec,ndec2prec(100));
      //*prec = ndec2prec(100);
      X = compute_Xt(ldata, nk, T, *prec);
      return X;
    }
  }
  pari_err(e_MISC, "X should be a vector [K,[t1,t2,...],{wflag}]"\
      "or a column [X1,X2,X3,...]~");
  return NULL;
}

#if 0
static GEN
parse_lknown(GEN ldata)
{
  /* make list of Euler factors */
  return NULL;

}
#endif
/* compute lists [p,dp] and [p,Fp] for known degrees and Euler factors */
/* compute lists [dp] and [Fp] for known degrees and Euler factors */
/* compute list [p,dp,dep,sp,known] */
GEN
compute_linfo(long pedmax, long d, long w, long N, long chi, GEN known)
{
  long nl, p, l;
  pari_sp av = avma;
  forprime_t iter;
  GEN dl, Fl;
  nl = uprimepi(pedmax);
  dl = zero_Flv(nl);
  Fl = cgetg(nl+1, t_VEC);

  u_forprime_init(&iter, 2, pedmax);
  for(l=1;l<=nl;++l)
  {
    long dp, de, sgn, e;
    GEN Fp;
    p = u_forprime_next(&iter);
    if(smodss(N,p)) {
      /* good prime */
      sgn = kross(chi,p);
      if(d%2) sgn = -sgn;
      dp = d; de = d/2;
    }
    else
      dp = de = d-1;
    Fp = zerovec(dp);
    //Fp = cgetg(dp + 1, t_VEC);
    /* compute ranges */
    for(e=1;e<=de;++e)
    {
      GEN cmax = sqrti(gmul(gsqr(binomialuu(dp, e)), powuu(p, e*w)));
      gel(Fp, e) = mkvec2(gneg(cmax), cmax);
    }
    /* symmetry */
    for(e=0;dp-e>de;++e)
      gel(Fp, d-e) = gmulsg(sgn, powuu(p, (w*(d-2*e))/2));
    /* keep local factor shape and search degree */
    gel(Fl, l) = Fp;
    dl[l] = de;
  }
  /* known informations */
  /* FIXME: could be put in previous loop, not a big deal */
  if(known && typ(known) == t_VEC && lg(known)>1)
  {
    GEN Fp;
    long k, d;
    for(k=1; k<lg(known); k++)
    {
      if(lg(gel(known, k))!=3)
        pari_err(e_MISC, "known should be a list [p,Fp]");
      p = itou(gmael(known, k, 1));
      Fp = gmael(known, k, 2);
      l = uprimepi(p);
      switch(typ(Fp)) {
        /* FIXME: check lengths... */
        case t_INT:
          d = itou(Fp);
          dl[l] = d;
          /*gel(Fl, l) = cgetg(d+1, t_VEC); NEEDED? */
          break;
        case t_POL:
          /* already known completely ! */
          dl[l] = 0;
          Fp = vecreverse(gtovec(Fp));
          gel(Fl, l) = vecslice(Fp,2,lg(Fp)-1);
          break;
        case t_VEC:
          dl[l] = lg(Fp)-2;
          gel(Fl, l) = vecslice(Fp, 2, lg(Fp)-1);
          break;
        default:
          pari_err(e_MISC, "format unknown for local information");
          break;
      }
    }
  }
  return gerepilecopy(av, mkvec2(dl, Fl));
}

/* FIXME: pas genial, mieux vaudrait calculer
 * les dp et affecter tout de suite la forme
 * des facteurs locaux...
 */
GEN
compute_bad(GEN ldata, long N)
{
  long l;
  GEN f, bad;
  if (N<=1)
    return NULL;
  f = factoru(N);
  l = lg(gel(f, 1));
  bad = cgetg(l, t_VEC);
  for(--l; l>0; --l)
    gel(bad,l) = mkvec2s(gel(f,1)[l],gel(f,2)[l]);
  return bad;
}

/* get dirichlet series info */
GEN
parse_known(GEN ldata)
{
  GEN dir = gel(ldata, 1);
  if(typ(dir)==t_VEC)
  {
    long i;
    for(i=1;i<lg(dir);++i)
      if(typ(gel(dir, i))==t_VEC)
        break;
    return vecslice(dir, i, lg(dir)-1);
  }
  return NULL;
}

/*
 * Hack: I use the real placeholder to input central character
 */
  GEN
makeframework(GEN ldata, long pedmax, GEN X)
{
  GEN F, S, levels, known, lpe, crange, sym, vecs0, dl, Fl, tmp, BX;
  long nk, nr, nj, nl, d, w, N, chi, prec = 0;
  long wflag = 1, wlength = 30;
  // long xflag = 0;
  pari_sp av = avma;

  X = parse_X(ldata, X, &wflag, &wlength, &prec);
  nk = lg(X)-1;
  nr = lg(gel(X,1))-1;
  checkparam(nk, nr, wlength, pedmax);

  d = ldata_get_degree(ldata);
  w = ldata_get_k(ldata) - 1;
  if(w<0||d<1||w*d%2)
    pari_err(e_MISC,"wrong parameters");
  N = itos(ldata_get_conductor(ldata));
  /* FIXME: HACK, central character encoded using l self-dual flag */
  chi = itos(ldata_get_dual(ldata));
  if (!chi) chi = 1;

  /* information on local factors */

  known = parse_known(ldata);
  tmp = compute_linfo(pedmax, d, w, N, chi, known);
  dl = gel(tmp, 1);
  Fl = gel(tmp, 2);
  nl = lg(dl) - 1;

  tmp = fulleratos(nk, d, dl);
  S = gel(tmp, 1);
  vecs0 = gel(tmp, 2);


  /* sort by smoothness and get levels */
  levels = compute_levels(S, pedmax);
  nj = lg(levels) - 2; /* forget last level since we use levels[j+1] a lot */

  tmp = compute_lpe_crange_sym(levels, S, Fl, d);
  lpe = gel(tmp, 1);
  crange = gel(tmp, 2);
  sym = gel(tmp, 3);

  F = zerovec(FWKLENGTH);
  gel(F, 1)     = cgetg(DATALENGTH, t_VECSMALL);
  get_ld(F)     = d;
  get_lw(F)     = w;
  get_lN(F)     = N;
  get_leps(F)   = itos(ldata_get_rootno(ldata));
  get_lchi(F)   = chi;

  gel(F, 2)     = cgetg(PARAMLENGTH, t_VECSMALL);
  get_pemax(F)  = pedmax;
  get_nk(F)     = nk;
  get_nj(F)     = nj;
  get_nr(F)     = nr;
  get_nl(F)     = nl;
  get_prec(F)   = prec;

  get_S(F)      = S;
  get_levels(F) = levels;
  get_pol(F)    = Fl;
  get_lpe(F)    = lpe;
  get_crange(F) = crange;
  get_sym(F)    = sym;

  /* equations */
  //get_X(F)      = compute_X(ldata, nk, nr, xflag, prec);
  get_X(F)      = X;
  get_B(F)      = compute_B(vecs0, nk, d, w);
  BX = compute_BX(get_X(F), get_B(F), S, nk, nr);
#if 0
  get_W(F)      = compute_W(get_X(F), get_B(F), S, levels, nj, nr);
  get_R(F)      = compute_R(S, levels, get_X(F), get_B(F), get_W(F), nj, nk);
#else
  get_W(F)      = compute_W_BX(get_X(F), BX, S, levels, nj, nr, wflag, wlength);
  get_R(F)      = compute_R_BX(BX, get_W(F), S, levels, nj, nk);
#endif
  return gerepilecopy(av, F);
}

GEN
makesearchtree(GEN F, long maxkeep)
{
  GEN T, A, Y, C, apx;
  long nl = get_nl(F), nj = get_nj(F), l, d, w, N;
  T = zerovec(TREELENGTH);
  A = zerovec(get_nk(F));
  gel(A, 1) = gen_1; /* for both s and k index */
  C = cgetg(nl+1, t_VEC);
  Y = zerovec(nj);
  apx = zerovec(nj);
  d = get_ld(F); w = get_lw(F); N = get_lN(F);
  /* set local factors */
  for(l=1; l<=nl; ++l)
  {
    long dp;
    GEN Fp = get_Fl(F,l);
    dp = lg(Fp) - 1;
    gel(C, l) = zerovec(dp);
    /* we know coefficient of T^d is (-1)^d chi(p) p^(wd/2) */
    if(dp == d)
      gmael(C, l, d) = gel(Fp, d);
    //pari_printf("F[%ld]=%Ps\n",l,Fp);
    //pari_printf("C[%ld]=%Ps\n",l,gel(C,l));
  }
  /* fixme: should set known coeffs as well */
  get_A(T) = A;
  get_C(T) = C;
  get_Y(T) = Y;
  get_apx(T) = apx;
  get_loop(T) = zerovec(nj);
  get_count(T) = zero_Flv(nj);
  /* max number to keep, number found so far */
  get_params(T) = mkvecsmalln(TREEPARLENGTH, maxkeep, 0);
  get_store(T)  = zerovec(maxkeep);
  return T;
}

/* investigate the bounds */
GEN
compute_ratios(GEN F)
{
  long j, nj = get_nj(F);
  GEN r, S, W, X, R;
  S = get_S(F);
  W = get_W(F);
  X = get_X(F);
  R = get_R(F);
  r = cgetg(nj+1, t_VEC);
  for(j=1; j<=nj; ++j)
    gel(r, j) = mpabs( gdiv( gel(R, j), gmul( gel(X, get_k(get_sj(F, j))), gel(W, j))));
  return r;
}

/*******************************************************************/
/*                   Compute equation at level j                   */
/*******************************************************************/

/* remark: if one has r simultaneous equations, one can compute:
 * (sum a X_k)w   -> kr scalar mults + kr add + r mults
 * sum ( a Xk.w ) -> k scalar mults + kr mults + k adds
 * seems better to put the weight at the end.
 * (however the weight can be chosen a vecsmall...)
 */

/* coefficients of a_p^e, a_{p^e+1},... of the equation at level j
 * the degree depends on the level, and the coefficients
 * are computed as matrices */
GEN
compute_Y(GEN F, GEN A, GEN Y0, long j)
{
  GEN Y, levels = get_levels(F), S = get_S(F), X=get_X(F);
  long s, emin, emax;
  emin = get_e(levels[j]);
  emax = get_e(levels[j+1]-1);
  Y = zerovec(emax-emin+2);
  /* coeff of a_p^e = sum a_m X_p^em for p nmid m */
  for(s=levels[j]; s<levels[j+1]; ++s)
  {
    /* pol[e] += A[m] * X[k] if k = p^e.m */
    ulong e = get_e(s) - emin + 2;
    gel(Y, e) = gadd(gel(Y, e), gmul(gel(A, get_m(s)), gel(X, get_k(s))));
  }
  /* constant term is already available from previous step */
  /* cst term = sum a_k X_k for s < k, = Y0 */
  gel(Y, 1) = Y0;
  return Y;
}

GEN
compute_Ape_horiz(GEN T, long p, long l, long e1, long e2)
{
  long e, dp;
  GEN ap = zerocol(e2-e1+2), Fp = getPl(l);
  dp = lg(Fp) - 1;
  gel(ap, 1) = gen_1;
  /* 1, ap, ap^2, ... ap^(e1-1) are in A
   * but ape1, ape+1, ... ape2 are in ap.
   * cp,1, ... cp e-1 already set
   */
  for(e=e1;e<=e2;++e)
  {
    GEN ape = gen_0;
    long i;
    for(i=1;i<=dp&&i<=e;++i)
    {
      GEN api = (e-i>=e1) ? gel(ap, e-i-e1+2) : getAk(upowuu(p,e-i));
      ape = gadd(ape, gmul(gel(Fp, i), api));
    }
    gel(ap, e-e1+2) = gneg(ape);
  }
  return ap;
}
GEN
compute_Ape_vert(GEN T, long p, long l, long e1, long e2)
{
  long e, dp;
  GEN ap = zerocol(e2-e1+2), Fp = getPl(l);
  dp = lg(Fp) - 1;
  gel(ap, 1) = gen_1;
  /* for (e=e1-d;e<e2;++e)
   *   for(i>=1,e+i>=e1;i<=d,e+i<=e2;++e)
   *     a[p^(e+i)] -= a[p^e]*c[i]
   * where 1, ap, ap^2, ... ap^(e1-1) are in A
   *   but ape1, ape+1, ... ape2 are in ap.
   */
  e = (e1>dp)? e1-dp : 0;
  //pari_printf("Fp[%ld]=%Ps\n",l,Fp);
  for(;e<e2;++e)
  {
    long i = (e1>e) ? e1-e : 1;
    GEN ape = (e>=e1) ? gel(ap, e-e1+2) : getAk(upowuu(p,e));
    for(;i<=dp&&e+i<=e2;++i)
    {
      //pari_printf("Fp[%ld,%ld]=%Ps, ape=%Ps\n", l,i, gel(Fp, i), ape);
      gel(ap, e+i-e1+2) = gsub(gel(ap, e+i-e1+2), gmul(gel(Fp, i), ape));
    }
  }
  return ap;
}
/* modify A and C ? pb if eventually turned to vecsmall */
GEN
compute_ap(GEN F, GEN T, GEN cpe, long j)
{
  long p, l, e1, e2;
  GEN S = get_S(F), levels = get_levels(F);
  p = get_p(levels[j]);
  l = get_lj(F,j);
  e1 = get_e(levels[j]);
  e2 = get_e(levels[j+1]-1);
  setPje(F, T, j, cpe);
#if 0
  return compute_Ape_horiz(T,p,l,e1,e2);
#else
  return compute_Ape_vert(T,p,l,e1,e2);
#endif
}
#if 0
/* compute equation at level j */
GEN
compute_equation(GEN F, GEN A, GEN AX, GEN w, long j)
{
  /* obtain coefficients of ap, ap2, ... */
  GEN Y, cpe, ap;
  Y = compute_Y(F, A, j);
  /* cst term = sum a_k X_k for s < k, = AX already computed */
  gel(Y, 1) = AX;
  /* multiply by weight */
  Y = vecrmul(Y, w);
  cpe = pol_x(1);
  ap = compute_ap(F, A, cpe, j);
  return gmul(Y, ap);
}
#endif


/*******************************************************************/
/*                   Search tree                                   */
/*******************************************************************/

/* [ k | k <- range, pol(k) < bound ] */

INLINE GEN
solve_ax_b_c(GEN alpha, GEN beta, GEN bound, GEN xmin, GEN xmax)
{
  if(signe(alpha)<0)
  {
    alpha = gneg(alpha);
    beta = gneg(beta);
  }
  xmax = gmin(xmax, gfloor(gdiv(gsub(bound, beta), alpha)));
  xmin = gmax(xmin, gceil(gneg(gdiv(gadd(bound, beta), alpha))));
  return (gcmp(xmin, xmax)>0) ? cgetg(1, t_VEC) : mkvec(mkvec2(xmin, xmax));
}
GEN
solve_pol_interval_values(GEN pol, GEN bound, GEN cmin, GEN cmax)
{
  /* FIXME stupid: currently checks all values, could solve inequality */
  pari_sp av = avma;
  long x, xmin, xmax;
  GEN res = cgetg(1, t_VEC);
  xmin = itos(cmin); xmax = itos(cmax);
  cmin = NULL;
  /* when sign changes, add interval */
  for(x=xmin; x<= xmax; ++x)
  {
    if(gcmp(bound, mpabs(poleval(pol, stoi(x)))) >=0)
    {
      if (!cmin)
        cmin = stoi(x);
    } else {
      if (cmin)
      {
        res = concat(res, mkvec(mkvec2(cmin, stoi(x-1))));
        cmin = NULL;
      }
    }
  }
  if (cmin)
    res = concat(res, mkvec(mkvec2(cmin, cmax)));
  return gerepilecopy(av, res);
}
GEN
solve_pol_interval(GEN pol, GEN bound, GEN interval)
{
  pari_sp av = avma;
  GEN cmin, cmax, res;
  cmin = gel(interval, 1);
  cmax = gel(interval, 2);
  if(poldegree(pol, -1) == 1)
  {
    GEN alpha, beta;
    alpha = polcoeff_i(pol, 1, -1);
    beta = polcoeff_i(pol, 0, -1);
#if 1
    res = solve_ax_b_c(alpha, beta, bound, cmin, cmax);
    return gerepilecopy(av, res);
#else
    if(signe(alpha)>=0)
    {
      cmax = gmin(cmax, gfloor(gdiv(gsub(bound, beta), alpha)));
      cmin = gmax(cmin, gceil(gneg(gdiv(gadd(bound, beta), alpha))));
    } else {
      cmax = gmin(cmax, gfloor(gneg(gdiv(gadd(bound, beta), alpha))));
      cmin = gmax(cmin, gceil(gdiv(gsub(bound, beta), alpha)));
    }
    res = (gcmp(cmin, cmax)>=0) ? cgetg(1, t_VEC) : mkvec(mkvec2(cmin, cmax));
    return gerepilecopy(av, res);
#endif
  }
  /* TODO: case degree = 2 */
  /* TODO: tune condition */
  if (poldegree(pol,-1)*(itos(cmax)-itos(cmin))<30)
    return gerepilecopy(av, solve_pol_interval_values(pol, bound, cmin, cmax));
  else {
    /* first restrict using deg 1 */
    /* |a_1x+a_0| < b + sum (a_i c^i) */
    GEN absc, newb=gen_0, newint, alpha, beta;
    long d = poldegree(pol, -1);
    absc = gmax(mpabs(cmin),mpabs(cmax));
    for(;d>=2;--d)
      newb = gadd(gmul(newb, absc), mpabs(polcoeff_i(pol, d, -1)));
    newb = gadd(bound, gmul(newb, mpsqr(absc)));
    alpha = polcoeff_i(pol, 1, -1);
    beta = polcoeff_i(pol, 0, -1);
    newint = solve_ax_b_c(alpha, beta, newb, cmin, cmax);
    /* now check values */
    if(lg(newint)>1)
      return solve_pol_interval_values(pol, bound, gmael(newint, 1, 1), gmael(newint, 1, 2));
    else
      return newint;
  }
}

void
setApj(GEN F, GEN T, long j, GEN apc)
{
  GEN S = get_S(F), A = get_A(T);
  ulong s, e1, s1, s2;
  s1 = get_sj(F, j);
  e1 = get_e(s1);
  s2 = get_sj(F, j+1);
  for(s = s1; s < s2; ++s)
  {
    //printf("A[%ld] = A[%ld] . apc[%ld] (%ld)\n",get_k(s),get_m(s),get_e(s)+1,lg(apc));
    gel(A, get_k(s)) = gmul(gel(A, get_m(s)), gel(apc, get_e(s)-e1+2));
  }
}

void
store_leaf(GEN F, GEN T, long flag)
{
  if(flag && get_found(T)++ < get_maxkeep(T))
    /* TODO: save space storing euler factors ? */
    get_stored(T, get_found(T)) = vecslice(get_A(T), 1, get_pemax(F));
  if(flag&2) {
    output(vecslice(get_A(T), 1, get_pemax(F)));
    output(get_C(T));
  }
}

#define NVAR 1
#define cpe pol_x(NVAR)

static GEN vecrmul(GEN v, GEN x)
{
  long k, l = lg(v);
  GEN r = cgetg(l, t_VEC);
  for(k=1; k<l; ++k)
    gel(r, k) = gmul(gel(v, k), x);
  return r;
}

static long numdigits(long k)
{
  long l;
  for(l=1;k>9;l++){k/=10;}
  return l;
}

void
show_count(GEN F, GEN T, pari_sp avtree)
{
  long j, nj = get_nj(F);
  char format[10];
  GEN count, levels, S, lf;
  count = get_count(T);
  levels = get_levels(F);
  S = get_S(F);
  lf = cgetg(nj+1, t_VECSMALL);
  //printf("avma=%4ld, avtree=%4ld\n",avma, avtree);
  printf(" j |");
  for(j=1; j<=nj; j++)
  {
    long nc, np;
    nc = numdigits(count[j]);
    np = numdigits(get_p(levels[j]));
    if(np>nc) nc = np;
    if(j>9 && nc == 1) nc = 2;
    lf[j] = nc;
    sprintf(format, " %%%ldld", lf[j]);
    printf(format,j);
  }
  printf("\n p |");
  for(j=1; j<=nj; j++)
  {
    sprintf(format, " %%%ldld", lf[j]);
    printf(format,get_p(levels[j]));
  }
  printf("\n # |");
  for(j=1; j<=nj; j++)
  {
    sprintf(format, " %%%ldld", lf[j]);
    printf(format,count[j]);
  }
  printf("\n");
}

/* core function */
void
process_level(GEN F, GEN *pT, GEN Y0, long j, long flag, const pari_sp avtree)
{
  GEN T = *pT;
  /* check stack */
  if (gc_needed(avtree, 3))
  {
    show_count(F, T, avtree);
    //output(get_count(T));
    gerepileall(avtree, 2, &T, &Y0);
    *pT = T;
  }
   if(j>get_nj(F))
  {
    store_leaf(F, T, flag);
    return;
  }
  get_count(T)[j]++;
  /* solve at level j:
   *   compute Y, w, ap(x)
   *   and solve for all possibilities
   */
  {
    long r, c;
    GEN Y, w, apx, pol, bound, range;
    Y = compute_Y(F, get_A(T), Y0, j);
    apx = compute_ap(F, T, cpe, j);
    if(DEBUGLEVEL > 2)
    {
      printf("========== level %ld [p^e=%ld] -> apx = ",j,gel(get_S(F),get_levels(F)[j])[1]);
      output(apx);
    }

    /* store in tree */
    getYj(T, j) = Y;
    getapxj(T, j) = apx;

    /* compute polynomial equation using the weight */
    w = get_Wj(F, j);
    pol = gmul(vecrmul(Y, w), apx);
    bound = get_Rj(F, j);
    range = solve_pol_interval(pol, bound, get_crangej(F, j));
    if(lg(range) < 2 && DEBUGLEVEL > 2)
      printf("empty range\n");
    getjloop(T, j) = range;
    if(DEBUGLEVEL > 1)
    {
      printf("level=%ld [p^e=%ld]: [", j,gel(get_S(F),get_levels(F)[j])[1]);
      brute(pol,'g',-1);
      printf(" <= ");
      brute(bound,'g',-1);
      printf(" [interval=");
      brute(get_crangej(F, j),'g',-1);
      printf("] -> range = ");
      output(range);
      //printf("Y=");output(Y);
      //printf("w=");output(w);
      //printf("apx=");output(apx);
    }
    for(r=1;r<lg(range);++r)
    {
      long cmin, cmax;
      cmin = itos(gmael(range, r, 1)); cmax = itos(gmael(range, r, 2));
      for(c=cmin; c<=cmax; ++c)
      {
        /* set apc */
        GEN xc, apc, Y0;
        xc = stoi(c);
        if(DEBUGLEVEL > 3)
        {printf("level=%ld -> apx = ",j); output(getapxj(T,j));}
        apc = gsubst(getapxj(T,j), NVAR, xc);
        if(DEBUGLEVEL > 3)
        { printf("c%ld=%ld -> apc = ",j,c); output(apc); }
        Y0 = gmul(getYj(T,j), apc);
        /* update Euler factor and Dirichlet series */
        setPje(F, T, j, xc);
        if(DEBUGLEVEL > 3)
        {printf("c%ld=%ld -> Fp = ",j,c); output(getPj(F,j));}
        setApj(F, T, j, apc);
        if(DEBUGLEVEL > 3) {printf("c%ld=%ld -> A = ",j,c); output(get_A(T));}
        if(flag&4L)
        {
          GEN S = get_S(F);
          printf("%*c| ",(int)(3*j-3),' '); output(get_crangej(F, j));
          printf("%*c|%3ld in [%3ld,%2ld] -> a_%ld=%ld & ape=",(int)(3*j-3),' ',c,cmin,cmax,
              get_ped(get_sj(F,j)),itos(gel(apc,2)));
          output(apc);
          //if(ref && gequal(gel(ref, get_ped(get_sj(F,j))),gel(apc,2))) printf(" * ");
        }
        /* descend next level */
        process_level(F, &T, Y0, j+1, flag, avtree);
        *pT = T;
      }
      range = getjloop(T,j); /* may have been gerepiled */
    }
  }
}

/* launch a search.
 * if flag=0, output the count
 * if flag=1, output up the hits (up to maxkeep)
 */
GEN
lfunbuild(GEN ldata, long pedmax, GEN X, long flag, long maxkeep)
{
  GEN F, T, Y0;
  pari_sp av = avma;
  /* select strategy = 3, ie ith-column */
  F = makeframework(ldata, pedmax, X);
  {
    const pari_sp avtree = avma;
    T = makesearchtree(F, maxkeep);
    Y0 = gel(get_X(F), 1);
    process_level(F, &T, Y0, 1, flag, avtree);
  }
  //output(direxpand(get_A(T),pedmax));
  //output(direxpand(gel(ldata,1), pedmax)); /* argl ! */
  if(flag)
    if (get_found(T)<get_maxkeep(T))
      return gerepilecopy(av, vecslice(get_store(T),1,get_found(T)));
    else
      return gerepilecopy(av, get_store(T));
  else
    return gerepilecopy(av, get_count(T));
}

/* FIXME: can remove this function after debugging */
GEN
searchtree(GEN F, long flag, long maxkeep)
{
  GEN T, Y0;
  pari_sp av = avma;
  {
    const pari_sp avtree = avma;
    T = makesearchtree(F, maxkeep);
    Y0 = gel(get_X(F), 1);
    process_level(F, &T, Y0, 1, flag, avtree);
  }
  return gerepilecopy(av, T);
  if(flag)
    if (get_found(T)<get_maxkeep(T))
      return gerepilecopy(av, vecslice(get_store(T),1,get_found(T)));
    else
      return gerepilecopy(av, get_store(T));
  else
    return gerepilecopy(av, get_count(T));
}

#if 0
static GEN
parse_args(GEN p)
{
  long nr=1, nk=0, maxkeep=10, wflag=1;
  if(p)
  {
    long l;
    if(typ(p)!=t_VEC)
      pari_err(e_MISC, "lfunbuild: params should be given as a vector");
    l = lg(p);
    if(l>1)
      nr = itos(gel(p, 1));
    if(l>2)
      nk = itos(gel(p, 2));
    if(l>3)
      maxkeep = itos(gel(p, 3));
    if(l>4)
      wflag = itos(gel(p, 4));
  }
  return mkvecsmall4(nr, nk, maxkeep, wflag);
}

GEN
lfunbuild0(GEN ldata, long pemax, GEN params, long flag)
{
  GEN p = parse_args(params);
  return lfunbuild(ldata, pemax, p[1], p[2], p[3], p[4], p[5], flag);
}
#endif


/* check known L functions */

static GEN
checkap(GEN A, long e1, long e2, long p)
{
  long e, pe = upowuu(p, e1);
  GEN ap = zerocol(e2-e1+2);
  gel(ap, 1) = gen_1;
  for(e=e1; e<=e2; ++e)
  {
    gel(ap, e-e1+2) = gel(A, pe);
    pe *= p;
  }
  return ap;
}

/* obtain euler factor at p, knowing an upper bound on the degree */

GEN
dirpfactor(GEN a, long p, long d)
{
 GEN Fpinv, Fp;
 long la, q, e;
 pari_sp av = avma;
 if(typ(a) != t_VEC)
   pari_err_TYPE("dirpfactor [expect vector of coefficients]",a);
 if(!uisprime(p))
   pari_err_PRIME("dirpfactor",stoi(p));
 la = lg(a);
 Fpinv = zerovec(d+1);
 for(q=1,e=0; q<la && e<=d; q*=p)
   gel(Fpinv, ++e) = gel(a, q);
 if(e<d)
   pari_warn(warner, "dirpfactor: %ld coefficients makes result exact up to x^%ld", la-1, e);
 Fp = gtrunc(ginv(gtoser(Fpinv, -1, d+1)));
 /* FIXME: should check result */
 return gerepilecopy(av, Fp);
}

/* check every level for a known L function */
void
lfuncheckbuild(GEN F, GEN A)
{
  GEN T, Y0, S, levels, X;
  long j, nj;
  pari_sp av = avma;
  /*F = makeframework(ldata, nk, nr, pedmax,3);*/
  S = get_S(F); levels = get_levels(F); X = get_X(F);
  T = makesearchtree(F, 1);
  nj = get_nj(F);
  /*A = direxpand(ldata_get_an(ldata), nk);*/
  get_A(T) = A;
  /* check length */
  if(lg(A)<=get_nk(F))
    pari_err(e_MISC, "lfuncheckbuild: not enough coefficients");
  if(DEBUGLEVEL>3)
  {
    output(A);
    output(gmul(A,X));
  }
  Y0 = gel(get_X(F), 1);
  for(j=1; j<=nj; ++j)
  {
    GEN Y, w, ap, Ycheck, polx, bound, Fp, x;
    long s = levels[j];
    w = get_Wj(F, j);
    if(DEBUGLEVEL>2)
      output(w);
    bound = get_Rj(F, j);
    /* look at ratio ? */
    /* check the polynomial */
    Y = compute_Y(F, A, Y0, j);
    /* find value of x=cpe */
    Fp = dirpfactor(A, get_p(s), get_ld(F));
    x = polcoeff0(Fp, get_e(s), -1);
    setPje(F, T, j, x);
    if(DEBUGLEVEL>1)
    {
      pari_printf("Fp [p^e=%ld^%ld] = %Ps, cmax = %Ps\n",get_p(s),get_e(s),Fp,get_crangej(F,j));
      pari_printf("now Cp = %Ps\n",getPj(F, j));
    }
     ap = compute_ap(F, T, x, j);
    if(DEBUGLEVEL>2)
    {
      printf("ap from cp = "); output(ap);
      printf("with Cp = "); output(getPj(F, j));
      printf("ap from A = "); output(checkap(A, get_e(s), get_e(levels[j+1]-1), get_p(s)));
    }
    Ycheck = gmul(Y, ap);
    if(DEBUGLEVEL>2)
    {
      printf("Y0 as Y.ap : "); output(Ycheck);
    }
    polx = mpabs(gmul(vecrmul(Y, w), ap));
    /* check this corresponds to actual coefficients */
    for(s=levels[j]; s<levels[j+1]; ++s)
      Y0 = gadd(Y0, gmul(gel(A, get_k(s)), gel(X, get_k(s))));
    if(DEBUGLEVEL>3)
    {
      printf("Y0 by addition : "); output(Y0);
    }
    if( expo(vecmax0(gsub(Y0,Ycheck),NULL)) > -100 )
    {
      GEN diff = vecmax0(gsub(Y0,Ycheck),NULL);
      printf("expo=%ld in diff=", expo(diff)); output(diff);
      pari_warn(warner, "bad accuracy");
    }
    if(DEBUGLEVEL>0)
    {
      brute(polx,'g',-1); printf(" <= "); output(bound);
    }
    if( gcmp(polx, bound ) > 0 )
      pari_warn(warner, "bound violated");
  }
  avma = av;
}
