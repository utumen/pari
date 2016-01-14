/* *****************************************************************
 *
 * Dirichlet characters, using Conrey logarithms
 *
 * Pascal Molin (molin.maths@gmail.com)
 *
 * TODO:
 *
 * - implement multievaluation discrete log for charvecevalint
 *
 *   - BSGS reusing the precomputations (of size \sqrt(Kn) )
 *
 *   - index calculus
 *
 * - use same ideas for charveceval (and use leaf copies)
 *
 * - implement powers of roots of unity mechanism (precompute some
 *   powers + baby-step giant-step)
 *
 * - gauss sum via root number (one is done in the test file)
 *
 * - reorganize components (intmod for gen/modulus, remove unnecessary
 *   components)
 *
 * - choose interface for smallchar/char (long/Fp/t_INT)
 *
 * ***************************************************************** */
#include "pari.h"
#include "paripriv.h"

/* modified znstar for character computations :
 * - use only primary components (no HNF)
 * and output
 * - the exponent
 * - the ratios exponent/phi(p^e) on each component
 * - the primes, their exponent, the generators, the generator to the power p-1
 *   (for discrete log computations)
 */
#define G_MOD     1 /* modulus */
#define G_EXPO    2 /* exponent */
#define G_CYC     3 /* modified primary components */
#define G_FP      4 /* primes p */
#define G_FE      5 /* powers e */
#define G_GENS    6 /* generators g mod p^e */
#define G_NGEN    7 /* generators gn mod n */
#define G_FPE     8 /* p^e */
#define G_GENPE   9 /* g^(p-1) (used for logarithm) */
#define G_LEN     10

  void
checkchargroup(GEN C)
{
  if ( (typ(C) != t_VEC) || ( lg(C) != G_LEN)
      || (typ(gel(C,G_MOD)) != t_INT)
      || (typ(gel(C,G_EXPO)) != t_INT)
      || (typ(gel(C,G_CYC)) != t_VEC)
      || (typ(gel(C,G_FP))  != t_COL)
      || (typ(gel(C,G_FE))  != t_VECSMALL)
      || (typ(gel(C,G_GENS)) != t_VEC)
      || lg(gel(C,G_GENS)) != lg(gel(C,G_CYC))
      || (typ(gel(C,G_NGEN)) != t_VEC)
      || lg(gel(C,G_NGEN)) != lg(gel(C,G_CYC))
      || (typ(gel(C,G_FPE)) != t_VEC)
      || lg(gel(C,G_FPE)) != lg(gel(C,G_CYC))
      || (typ(gel(C,G_GENPE)) != t_VEC)
      || lg(gel(C,G_GENPE)) != lg(gel(C,G_CYC))
      )
    pari_err_TYPE("checkchargroup", C);
}

/* modified factorization of N:
 *
 * if N is odd, usual factorization
 * if 2 || N, remove factor at 2
 * if 4 || N, keep it but set exponent to -1
 * if 8 |  N, duplicate the factor 2 and set first exponent to -2
 * the negative first exponents encode the number of special even components
 * in (Z/NZ)^*
 * */
  static void
Z_factor2(GEN N, GEN *PP, GEN *EE)
{
  GEN P, E, fa = Z_factor(N);
  P = gel(fa,1);
  E = vec_to_vecsmall(gel(fa,2));
  /* take care of prime 2 */
  if(equalis(gel(P, 1),2))
  {
    switch(E[1])
    {
      case 1: /* remove component at 2 */
        {
          //P = P+1; settyp(P, t_COL); setlg(P, l);
          //E = E+1; settyp(E, t_VECSMALL); setlg(P, l);
          long k, l = lg(P) - 1;
          GEN oldP = P, oldE = E;
          P = cgetg(l, t_COL);
          E = cgetg(l, t_VECSMALL);
          for(k=1;k<l;k++) {
            gel(P, k) = gel(oldP, k+1);
            E[k] = oldE[k+1];
          }
        }
        break;
      case 2: /* one cyclic component */
        E[1] = -1;
        break;
      default: /* two components sgn * 5^x */
        {
          /* add one first component */
          GEN oldP = P, oldE = E;
          long k, l = lg(P);
          P = cgetg(l+1, t_COL);
          E = cgetg(l+1, t_VECSMALL);
          gel(P, 1) = gel(oldP, 1);
          E[1] = -2;
          for(k=1;k<l;k++)
          {
            gel(P, k+1) = gel(oldP, k);
            E[k+1] = oldE[k];
          }
        }
        break;
    }
  }
  *PP = P; *EE = E;
}

  GEN
chargroupinit(GEN N)
{
  GEN P = NULL, E = NULL, PE, G, GPE, PHI, C, expo, GmodN;
  long l, neven=0;
  pari_sp av = avma;
  if(typ(N) != t_INT || signe(N) <= 0)
    pari_err_TYPE("chargroupinit", N);
  if(equali1(N))
  {
    C = cgetg(G_LEN, t_VEC);
    gel(C, G_MOD) = gen_1;
    gel(C, G_EXPO) = gen_1;
    gel(C, G_CYC) = cgetg(1, t_VEC);
    gel(C, G_FP) = cgetg(1, t_COL);
    gel(C, G_FE) = cgetg(1, t_VECSMALL);
    gel(C, G_GENS) = cgetg(1, t_VEC);
    gel(C, G_NGEN) = cgetg(1, t_VEC);
    gel(C, G_FPE) = cgetg(1, t_VEC);
    gel(C, G_GENPE) = cgetg(1, t_VEC);
    return C;
  }
  /* fixme: return trivial group and work things accordingly */
  Z_factor2(N, &P, &E);
  l = lg(P);
  PE = cgetg(l, t_VEC);
  G = cgetg(l, t_VEC);
  GmodN = cgetg(l, t_VEC);
  GPE = cgetg(l, t_VEC);
  PHI = cgetg(l, t_VEC);
  //P1E1 = cgetg(l, t_VEC);
  expo = gen_1;
  /* first choose generators, take care of even case */
  if( E[1] < 0 )
  {
    neven = -E[1];
    GEN pe = int2n(neven == 2 ? E[2] : 2);
    gel(G, 1) = gel(GPE, 1) = stoi(-1);
    gel(PHI, 1) = expo = stoi(2);
    gel(PE, 1) = stoi(4);
    if(neven == 2) 
    {
      gel(G, 2) = gel(GPE, 2) = stoi(5);
      gel(PHI, 2) = expo = shifti(pe, -2);
      gel(PE, 1) = gel(PE, neven) = pe;
    }
  }
  for (l--;l>neven;l--)
  {
    GEN p = gel(P, l), p1 = subis(p, 1);
    gel(PE, l) = powiu(p, E[l]);
    gel(G, l) = pgener_Zp(p);
    gel(GPE, l) = Fp_pow(gel(G, l), p1, gel(PE, l));
    gel(PHI, l) = mulii(powiu(p, E[l]-1), p1); /* phi(p^e) */
    expo = lcmii(expo, gel(PHI, l));
    //gel(P1E1, l) = powiu(p1, e-1);
  }
  /* now expo is set, replace phi(p^e) by expo/phi(p^e)
   * and lift generators mod N */
  for (l = lg(P) - 1; l > 0; l--)
  {
    GEN Npe, v, gN;
    gel(PHI, l) = gdiv(expo, gel(PHI, l));
    /* u * p^e + v * N/p^e = 1 -> g mod N = 1 + (g-1) * v*N/p^e */
    Npe = diviiexact(N, gel(PE, l));
    invmod(Npe, gel(PE, l), &v);
    gN = addis(mulii(subis(gel(G, l), 1), mulii(Npe, v)), 1);
    gel(GmodN, l) = modii(gN, N);
  }
  C = cgetg(G_LEN, t_VEC);
  gel(C, G_MOD) = N;
  gel(C, G_EXPO) = expo;
  gel(C, G_CYC) = PHI;
  gel(C, G_FP) = P;
  gel(C, G_FE) = E;
  gel(C, G_GENS) = G;
  gel(C, G_NGEN) = GmodN;
  gel(C, G_FPE) = PE;
  gel(C, G_GENPE) = GPE;
  //gel(C, G_P1E1) = P1E1;
  return gerepilecopy(av, C);
}

/* TODO: could precompute Pohlig-Hellman decomposition for all components */
/* Assume p > 2, g is a generator of Z/p^eZ and h is invertible */
  GEN
Zp_log(GEN h, GEN g, GEN p, GEN gpe, GEN pe, long e)
{
  GEN ogp, a;
  pari_sp av = avma;
  ogp = subis(p, 1);
  a = Fp_log(h, g, ogp, p);
  if (typ(a) != t_INT) return NULL;
  if (e != 1)
  {
    GEN b, hpe;
    /* h = g^a mod p, so 
     * hg^-a = 1 + p*x mod p^e and g^(p-1) = 1+p*y mod p^e
     * and Qp_log gives b such that 1+px = (1+py)^b
     */
    hpe = Fp_mul(h, Fp_pow(g, negi(a), pe), pe);
    b = gdiv(Qp_log(cvtop(hpe, p, e)), Qp_log(cvtop(gpe, p, e)));
    a = addii(a, mulii(ogp, gtrunc(b)));
  }
  return gerepilecopy(av, a);
}

  GEN
conrey_log(GEN C, GEN h)
{
  long l, neven = 0;
  pari_sp av = avma;
  GEN L, P, E, G, PE, GPE;
  if (!gequal1(gcdii(h,gel(C, G_MOD)))) return NULL;
  P = gel(C, G_FP);
  E = gel(C, G_FE);
  G = gel(C, G_GENS);
  PE =  gel(C, G_FPE);
  GPE = gel(C, G_GENPE);
  l = lg(P);
  L = cgetg(l, t_COL);
  if( E[1] < 0 ) /* if components at p=2 */
  {
    /* sgn = -1 iff h = 3 mod 4 */
    long m4 = smodis(h, 4);
    gel(L, 1) = ( m4 == 3) ? gen_1: gen_0;
    if ((neven = -E[1]) == 2)
    {
      GEN h2, p = gel(P, 1), gpe = gel(GPE, 2);
      h2 = (m4 == 3) ? negi(h) : h;
      h2 = Qp_log(cvtop(h2, p, E[2]));
      gel(L, 2) = gtrunc(gdiv(h2, Qp_log(cvtop(gpe, p, E[2]))));
    }
  }
  /* even case */
  for (l--;l>neven;l--)
  {
    gel(L, l) = Zp_log(h, gel(G, l), gel(P, l), gel(GPE, l), gel(PE, l), E[l]);
    if (gel(L, l) == NULL) { avma = av; return NULL; }
  }
  return gerepilecopy(av, L);
} 

  GEN
chargrouplog(GEN C, GEN h)
{
  checkchargroup(C);
  if( typ(h) != t_INT)
    pari_err_TYPE("need integer", h);
  if( !gequal1(gcdii(h, gel(C, G_MOD)) ) )
    pari_err_COPRIME("character group index", h, gel(C, G_MOD));
  return conrey_log(C, h);
}

  void
_fix_vecatprimes(GEN a, GEN v, GEN P, long K, long even)
{
  long k, l;
  if (even)
  {
    for(k=2;k<=K;k+=2) gel(a, k) = v;
  }
  for(l = lg(P)-1;l>0; --l)
  {
    long p = itou(gel(P, l));
    if( p == 2 ) break;
    for(k=p; k<=K; k+=p) gel(a, k) = v;
  }
}

  GEN
charvecgrouplog_smallK(GEN C, long K)
{
  /* FIXME stupid, should use eratosthene */
  GEN a = cgetg(K, t_VEC);
  long k;
  for(k = 1; k< K; ++k)
  {
    gel(a, k) = conrey_log(C, utoi(k));
    if( gel(a, k) == NULL ) gel(a, k) = gen_0;
  }
  return a;
}

  GEN
charvecgrouplog_medK(GEN C, long K)
{
  /* prime by prime */
  GEN a;
  long L, l, k;
  L = lg( gel(C, G_CYC) );
  a = cgetg(K, t_VEC);
  for(k = 1; k< K; ++k) gel(a, k) = cgetg(L, t_VECSMALL);
  _fix_vecatprimes(a, gen_0, gel(C, G_FP), K, itos(gel(C, G_MOD)) % 2 == 0);
  for(l = 1; l < L; ++l)
  {
    long p, pe, g, x;
    long j;
    p = itou(gmael(C, G_FP, l));
    pe = itou(gmael(C, G_FPE, l));
    g = itos(gmael(C, G_GENS, l));
    if( g < 0 ) g += pe;
    /* fill with logarithm */
    gel(a, 1)[l] = 0;
    for(j = 1, x = g; x > 1; j++)
    {
      if( x < K && !gequal0(gel(a, x))) gel(a, x)[l] = j;
      x = x*g % pe;
    }
    for(k = pe + 1; k < K; ++k)
    {
      if( gequal0(gel(a, k)) ) continue;
      gel(a, k)[l] = gel(a, k % pe)[l];
    }
  }
  return a;
}

  GEN
charvecgrouplog_bigK(GEN C, long K)
{
  GEN a, e, x, g;
  long N, l = 0, j, k;
  checkchargroup(C);
  N = itos(gel(C, G_MOD));
  a = cgetg((K ? K+1 : N+1), t_VEC);
  /* assume N > 2 */
  g = vec_to_vecsmall(gel(C, G_NGEN));
  l = lg(g);
  e = cgetg(l, t_VECSMALL);
  x = cgetg(l, t_VECSMALL);
  /* forvec-type loop:
     x is a vector g1^e1, g1^e1*g2^e2, .... g1^e1*...gl^el
     multiply component j by gj when gj+1 = gj
     */
  for(j=1;j<l;j++) { e[j] = 0; x[j] = 1;}
  l--;
  while (1)
  {
    /* by construction chi( x[l] ) = exp( e[l] / order ) */ 
    if(!K||x[l]<=K) gel(a, x[l]) = leafcopy(e);
    /* next value: mult x[j] by g[j], go on while this is equal to x[j-1] */
    for(j=l;j>0;j--)
    {
      x[j] = ( x[j] * g[j] ) % N;
      e[j]++;
      if (j > 1 && x[j] != x[j-1]) break;
    }
    /* finished ? */
    if (!j)
    {
      if (x[1] == 1) break;
      j++;
    }
    /* write next values */
    for(k=j+1;k<=l;k++) { x[k] = x[j]; e[k] = 0;}
  }
  K = K ? K+1 : N+1;
  _fix_vecatprimes(a, gen_0, gel(C, G_FP), K, N % 2 == 0);
  /* leaf copies for K > N */
  if( K > N ) for(j=N+1;j<=K;++j) gel(a, j) = gel(a, j-N);
  return a; /* not memory clean, but memory friendly */
}

  GEN
charvecgrouplog(GEN C, long K)
{
  long N;
  checkchargroup(C);
  N = itos(gel(C, G_MOD));
  if(N<=2) 
  {
    GEN a;
    long k;
    K = K ? K+1 : N+1;
    a = cgetg(K, t_VEC);
    switch(N)
    {
      case 1:
        for(k=1;k<K;++k) gel(a, k) = cgetg(1, t_COL);
        return a;
        break;
      case 2:
        for(k=1;k<K;k+=2)
        {
          gel(a, k) = cgetg(1, t_COL);
          gel(a, k+1) = gen_0;
        }
        return a;
        break;
    }
  }
  /* if K big, use big loop */
  if( !K || 5 * K >= N )
    return charvecgrouplog_bigK(C, K);
  /* otherwise smaller one */
  {
    /* FIXME: tune this limit, in particular when DL gets improved */
    long lim = 0, L;
    for( L = lg(gel(C, G_FPE))-1; L; L--)
      lim += itou(gmael(C, G_FPE, L));
    if ( K > usqrt(lim) )
      return charvecgrouplog_medK(C, K + 1);
    return charvecgrouplog_smallK(C, K + 1);
  }
}

  GEN
conrey_exp(GEN C, GEN v)
{
  long l = lg(v);
  pari_sp av = avma;
  GEN r = gen_1, g = gel(C, G_NGEN), N = gel(C, G_MOD);
  for(l--; l>0; l--)
    r = remii( mulii(r, Fp_pow(gel(g, l), gel(v, l), N)), N);
  return gerepilecopy(av, r);
}

  GEN
chargroupexp(GEN C, GEN v)
{
  checkchargroup(C);
  if( typ(v) != t_COL )
    pari_err_TYPE("need t_COL", v);
  if( lg(v) != lg(gel(C, G_CYC)) )
    pari_err_TYPE("bad number of components", v);
  return conrey_exp(C, v);
}

/* initialize Conrey character */
#define C_ORD  1 /* multiplicative order */
#define C_LOG  2 /* log x on the group */
#define C_RED  3 /* vector of reduced exponents */
#define C_COND 4 /* conductor */
#define C_ODD  5 /* parity  */
#define C_LEN  6

  void
checkchar(GEN chi)
{
  if ( (typ(chi) != t_VEC)
      || ( lg(chi) != C_LEN)
      || (typ(gel(chi,C_ORD)) != t_INT)
      || (typ(gel(chi,C_LOG)) != t_COL)
      || (typ(gel(chi,C_RED)) != t_VEC)
      || (lg(gel(chi, C_LOG)) != lg(gel(chi, C_RED)))
      || (typ(gel(chi,C_COND)) != t_INT)
      || (typ(gel(chi,C_ODD)) != t_INT))
    pari_err_TYPE("checkchar", chi);
}

  void
checkprimchar(GEN C, GEN chi)
{
  checkchargroup(C);
  checkchar(chi);
  if (cmpii(gel(chi, C_COND), gel(C, G_MOD)))
    pari_err_DOMAIN("checkprimchar",
        "character must be primitive",
        "here conductor = ", gel(chi, C_COND), NULL);
}

/* init character from a vecsmall vector, knowing parity and conductor */
static  GEN
charinit_vec_cond(GEN cyc, GEN expo, GEN v, GEN cond, long odd)
{
  GEN red, order, chi, g;
  long l = lg(cyc);
  /* now compute vector of modified exponents and reduce */
  red = cgetg(l, t_VEC);
  g = expo;
  for(l--; l > 0; l--)
  {
    gel(red, l) = modii(mulii(gel(cyc, l), gel(v, l)), expo);
    g = gcdii(g, gel(red, l));
  }
  order = divii(expo, g);
  red = gdiv(red, g);
  chi = cgetg(C_LEN, t_VEC);
  gel(chi, C_ORD) = order;
  gel(chi, C_LOG) = v;
  gel(chi, C_RED) = red;
  gel(chi, C_COND) = cond;
  gel(chi, C_ODD) = odd ? gen_1 : gen_0;
  return chi;
}

  GEN
charinit_vec(GEN C, GEN v)
{
  GEN cond;
  GEN P = gel(C, G_FP), E = gel(C, G_FE);
  pari_sp av = avma;
  long l, neven = 0, odd = 0;
  /* compute conductor and parity */
  cond = gen_1;
  if( E[1] < 0 ) /* even components */
  {
    long f;
    neven = -E[1];
    f = (neven == 2) ? vali(gel(v, 2)) : -1;
    if (f >= 0)
      cond = int2n(E[2]-f);
    else
      cond = vali(gel(v, 1)) ? gen_1 : stoi(4);
    if(equali1(gel(v,1))) odd = 1;
  }
  for(l = lg(P)-1;l>neven;l--) /* odd components */
  {
    /* check primitivity mod p^e : a=g^x primitive iff v_p(x) = 0 */
    if(signe(gel(v, l)))
    {
      long f;
      f = Z_pval(gel(v, l), gel(P, l));
      if (f)
        cond = mulii(cond, powiu(gel(P, l), E[l] - f));
      else
        cond = mulii(cond, gmael(C, G_FPE, l));
      if( *int_LSW( gel(v, l) ) & 1 ) odd = 1 - odd;
    }
  }
  /* now compute vector of modified exponents and reduce */
  return gerepilecopy(av, charinit_vec_cond(gel(C, G_CYC), gel(C, G_EXPO), v, cond, odd));
}

  GEN
charinit_int(GEN C, GEN a)
{
  GEN v;
  v = conrey_log(C, a);
  if (v == NULL) return NULL;
  return charinit_vec(C, v);
}

/* init from a vecsmall, conductor known */
#if 0
  GEN
charinit_small(GEN v, long N)
{
  long l;
  GEN chi, red;
  red = cgetg(lg(v), t_VEC);
  for(l = lg(v) - 1;l>0;l--)
  {
    gel(red, l) = modii(mulii(gmael(C, G_CYC, l), gel(v, l)), gel(C, G_EXPO));
    g = gcdii(g, gel(red, l));
  }
  order = divii(gel(C, G_EXPO), g);
  red = gdiv(red, g);
  gel(chi, C_ORD) = order;
  gel(chi, C_LOG) = vecsmall_to_col(v);
  gel(chi, C_RED) = red;
  gel(chi, C_COND) = stoi(N);
  gel(chi, C_ODD) = odd ? gen_1 : gen_0;
}
#endif


  GEN
charinit(GEN C, GEN a)
{
  checkchargroup(C);
  switch(typ(a))
  {
    case t_VEC: case t_COL:
      if( lg(a) != lg(gel(C, G_GENS)) )
        pari_err_TYPE("charinit (wrong length)", a);
      return charinit_vec(C, a);
      break;
    case t_INT:
      if (!equali1(gcdii(a, gel(C, G_MOD))))
        pari_err_TYPE("charinit (not invertible)", a);
      return charinit_int(C, a);
      break;
    default:
      pari_err_TYPE("charinit", a);
      return NULL;
      break;
  }
}

/* evaluate characters */

  GEN
charevalint(GEN C, GEN chi, GEN b)
{
  GEN r;
  if(typ(b) != t_COL)
  {
    b = conrey_log(C, b);
    if (b == NULL) return NULL;
  }
  r = ZV_dotproduct(gel(chi, C_RED), b);
  return remii(r, gel(chi, C_ORD));
}

  GEN
charevalint0(GEN C, GEN chi, GEN b)
{
  pari_sp av = avma;
  checkchargroup(C);
  checkchar(chi);
  GEN r = charevalint(C, chi, b);
  if (r == NULL) {
    avma = av;
    return stoi(-1);
  }
  return gerepileupto(av, r);
}

  GEN
charevalz(GEN C, GEN chi, GEN b, GEN z)
{
   GEN expo = charevalint(C, chi, b);
   if (expo == NULL) return gen_0;
   //return powgi(z, expo);
   /* take inverse (conjugate) if larger than order/2 */
   if (cmpii(expo, shifti(gel(chi, C_ORD),-1)) > 0)
   {
     expo = negi(subii(expo, gel(chi, C_ORD)));
     switch (typ(z))
     {
       case t_POLMOD: case t_INTMOD: case t_FFELT: case t_PADIC:
         return ginv(powgi(z, expo));
         break;
       case t_COMPLEX:
         return gconj(powgi(z, expo));
         break;
       case t_INT: case t_REAL:
         return powgi(z, expo);
         break;
       default:
         pari_err_TYPE("need root of unity", z);
         return NULL;
         break;
     }
   }
   else
     return powgi(z, expo);
}

  GEN
chareval(GEN C, GEN chi, GEN b, GEN z, long prec)
{
  pari_sp av = avma;
  checkchargroup(C);
  checkchar(chi);
  if(z == NULL)
    z = rootsof1complex(gel(chi, C_ORD), prec);
  return gerepileupto(av, charevalz(C, chi, b, z));
}


  void
_fix_vecsmallatprimes(GEN a, GEN P, long K, long even)
{
  long k, l;
  if (even)
  {
    for(k=2;k<=K;k+=2) a[k] = -1;
  }
  l = lg(P)-1;
  for(;l>0; --l)
  {
    long p = itou(gel(P, l));
    if( p == 2 ) break;
    for(k=p; k<=K; k+=p) a[k] = -1;
  }
}

  GEN
charvecevalint_smallK(GEN C, GEN chi, long K)
{
  GEN a, N;
  pari_sp avtop;
  long k, order, p, pmax;
  forprime_t iter;
  a = zero_Flv(K);
  avtop = avma;
  order = itou(gel(chi, C_ORD));
  N = gel(C, G_MOD);
  pmax = minuu(itou(N), K);
  u_forprime_init(&iter, 2, pmax);
  a[1] = 0;
  while ((p = u_forprime_next(&iter)))
  {
    if(!umodiu(N,p))
      for(k=p; k<=K; k+=p)
        a[k] = -1;
    else {
      long l;
      GEN b = conrey_log(C, utoi(p));
      l = smodis(ZV_dotproduct(gel(chi, C_RED), b), order);
      for(k=p; k<=K; k+=p)
        if(a[k]!=-1) a[k] = (a[k] + l) % order;
    }
  }
  avma = avtop;
  return a;
}

  GEN
charvecevalint_medK(GEN C, GEN chi, long K)
{
  /* prime by prime */
  GEN a;
  long L, l, k, order;
  L = lg( gel(C, G_CYC) );
  a = cgetg(K + 1, t_VECSMALL);
  order = itou(gel(chi, C_ORD));
  for(k = 1; k <= K; ++k) a[k] = 0;
  for(l = 1; l < L; ++l)
  {
    long p, pe, g, x, vp, xp;
    long j, vj;
    p = itou(gmael(C, G_FP, l));
    pe = itou(gmael(C, G_FPE, l));
    g = itos(gmael(C, G_GENS, l));
    vj = vp = itos(gmael(chi, C_RED, l));
    if( g < 0 ) g += pe;
    /* for each x = g^j mod p^e, set a[x] += j*vp
     * and use periodicity */
    for(j = 1, x = g; x > 1; j++)
    {
      for(xp = x; xp <= K; xp+=pe) a[xp] = (a[xp] + vj) % order;
      x = x*g % pe;
      vj = (vj + vp) % order; 
    }
  }
  _fix_vecsmallatprimes(a, gel(C, G_FP), K, itos(gel(C, G_MOD)) % 2 == 0);
  return a;
}

  GEN
charvecevalint_bigK(GEN C, GEN chi, long K)
{
  GEN a, e, x, g, v;
  long N, order, l = 0, j, k;
  pari_sp av;
  N = itos(gel(C, G_MOD));
  a = cgetg((K ? K+1 : N+1), t_VECSMALL);
  av = avma;
  order = itos(gel(chi, C_ORD));
  g = vec_to_vecsmall(gel(C, G_NGEN));
  v = vec_to_vecsmall(gel(chi, C_RED));
  l = lg(g);
  e = cgetg(l, t_VECSMALL);
  x = cgetg(l, t_VECSMALL);
  /* forvec-type loop:
     x is a vector g1^e1, g1^e1*g2^e2, .... g1^e1*...gl^el
     multiply component j by gj when gj+1 = gj
     */
  for(j=1;j<l;j++) { e[j] = 0; x[j] = 1;}
  l--;
  while (1)
  {
    /* by construction chi( x[l] ) = exp( e[l] / order ) */ 
    if(!K||x[l]<=K) a[x[l]] = e[l];
    /* next value: mult x[j] by g[j], go on while this is equal to x[j-1] */
    for(j=l;j>0;j--)
    {
      x[j] = ( x[j] * g[j] ) % N;
      e[j] = ( e[j] + v[j] ) % order;
      if (j > 1 && x[j] != x[j-1]) break;
    }
    /* finished ? */
    if (!j)
    {
      if (x[1] == 1) break;
      j++;
    }
    /* write next values */
    for(k=j+1;k<=l;k++) { x[k] = x[j]; e[k] = e[j];}
  }
  K = K ? K+1 : N+1;
  /* fill non invertibles with -1, by sieving */
  _fix_vecsmallatprimes(a, gel(C, G_FP), K, (N%2==0) );
  /* copy if K > N */
  if( K > N ) for(j=N+1;j<=K;++j) a[j] = a[j-N];
  avma = av;
  return a;
}

  GEN
charvecevalint(GEN C, GEN chi, long K)
{
  long N, order;
  pari_sp av;
  checkchargroup(C);
  checkchar(chi);
  N = itos(gel(C, G_MOD));
  av = avma;
  order = itos(gel(chi, C_ORD));
  if(order==1) 
  {
    GEN a;
    long k;
    K = K ? K+1 : N+1;
    a = cgetg(K, t_VECSMALL);
    /* needed for N <= 2 */
    for(k=1; k < K; ++k) a[k] = 0;
    if (N == 1) return a;
    _fix_vecsmallatprimes(a, gel(C, G_FP), K, (N%2==0) );
    return a;
  }
  /* if K big, use big loop */
  if( !K || 5 * K >= N )
    return charvecevalint_bigK(C, chi, K);
  /* otherwise smaller one */
  {
    /* FIXME: tune this limit, in particular when DL gets improved */
    long lim = 0, L;
    for( L = lg(gel(C, G_FPE))-1; L; L--)
      lim += itou(gmael(C, G_FPE, L));
    if ( K > usqrt(lim) )
      return charvecevalint_medK(C, chi, K + 1);
    return charvecevalint_smallK(C, chi, K + 1);
  }
}

#if 0
/* TODO: introduce a structure allowing to compute efficiently
 * powers of some root of unity (using precomputations for some
 * d-adic decomposition when the order gets large)
 */

#define R_ORD    1
#define R_ZETA   2
#define R_POW    3
#define R_BS     3
#define R_GS     4
#define R_SIZE   5

GEN
rootpowinit(GEN chi, GEN z)
{
  /* choose BSGS size */
  return NULL;
}



GEN
rootpow(GEN R, long n)
{
  long o, l, i;
  GEN p = gel(R, R_ORD), pow = gel(R, R_POW);
  o = p[1];
  l = p[2];
  n = n % o;
  if(l)
  { /* there are precomputations */
    GEN z = gen_1;
    for(i=3; n; ++i)
    {
      z = gmul(z, gel(gel(pow, i), n % p[i]));
      n = n / p[i];
    }
    return z;
  }
  else
    return gpowgs(gel(pow, 1), o);
}
#endif

  GEN
charvecevalz(GEN C, GEN chi, long K, GEN z)
{
  GEN a, x;
  long k;
  pari_sp av = avma;
  a = charvecevalint(C, chi, K);
  K = lg(a);
  x = cgetg(K, t_VEC);
  for(k=1;k<K;++k)
  {
    if (a[k]>=0)
    {
      gel(x, k) =  gpowgs(z, a[k]); /* FIXME: use nice power */
    }
    else gel(x, k) = gen_0;
  }
  return gerepilecopy(av, x);
}

  GEN
charveceval(GEN C, GEN chi, long K, long prec)
{
  pari_sp av = avma;
  GEN z = rootsof1complex(gel(chi, C_ORD), prec);
  return gerepileupto(av, charvecevalz(C, chi, K, z));
}

  long
charisprimitive(GEN C, GEN chi)
{
  checkchargroup(C);
  checkchar(chi);
  return !cmpii(gel(chi, C_COND), gel(C, G_MOD));
}

  long
charparity(GEN chi)
{
  return equali1(gel(chi, C_ODD));
}

  long
charparity0(GEN chi)
{
  checkchar(chi);
  return equali1(gel(chi, C_ODD));
}

/* assume same modulus */
  GEN
charmul(GEN C, GEN chi, GEN psi)
{
  /* check characters of C ? */
  //if (!gequal(gel(chi1, 2), gel(chi2, 2)))
  //  pari_err(e_MISC, "not implemented for different moduli");
  return charinit_vec(C, gadd(gel(chi, C_LOG), gel(psi, C_LOG)));
}

  GEN
charpow(GEN C, GEN chi, long n)
{
  /* reduce mod order */
  long o = itos_or_0(gel(chi, C_ORD));
  if (o && o < n) n = n % o;
  return charinit_vec(C, gmulgs(gel(chi, C_LOG), n));
}

  GEN
charnumprimitive(GEN N)
{
  GEN P, E, fa;
  GEN R = gen_1;
  long l;
  pari_sp av = avma;
  if(typ(N)!=t_INT)
    pari_err_TYPE("charnumprimitive", N);
  if(signe(N) <= 0 || smodis(N, 4) == 2) return gen_0;
  fa = Z_factor(N);
  P = gel(fa,1);
  E = vec_to_vecsmall(gel(fa,2));
  for(l=lg(P)-1;l>0;l--)
  {
    GEN p = gel(P, l);
    if(E[l]==1) /* (p-2) */
      R = mulii(R, subis(p, 2));
    else /* (p^2 -2p +1) * p^e-2 */
      R = mulii(R, mulii( powiu(p, E[l]-2),
            addis(mulii(subis(p, 2), p), 1) ) );
  }
  return gerepilecopy(av, R);
}

/* loop over exponents, except those some p divides */
  GEN
charvecprimitive(GEN C)
{
  long L, l, j, index = 0, expo;
  GEN prim, P, v, E, V;
  pari_sp av = avma;
  checkchargroup(C);
  L = itos(charnumprimitive(gel(C, 1)));
  if(!L)  return cgetg(1, t_VEC);
  P = vec_to_vecsmall(gel(C, G_FP));
  E = gel(C, G_FE);
  l = lg(P);
  prim = cgetg(l, t_VECSMALL);
  v = cgetg(l, t_VECSMALL);
  expo = itou(gel(C, G_EXPO));
  for(l = lg(P) - 1; l>0; l--)
  {
    prim[l] = expo /  itou(gmael(C, G_CYC, l));
    v[l] = (l>1 || E[1] != -2) ? 1 : 0;
  }
  V = cgetg(L + 1, t_VEC);
  l = lg(P) - 1;
  /* simple forvec loop, ignoring p-divisible exponents */
  while(1)
  {
    /* write character */ 
    gel(V, ++index) = charinit_vec(C, vecsmall_to_col(v));
    /* next */
    for(j=l;j>0;j--)
    {
      while(++v[j] % P[j] == 0);
      if(v[j] < prim[j]) break;
      v[j] = 1;
    }
    if(!j) break;
  }
  return gerepilecopy(av, V);
}

typedef struct forchar_t {
  long l;
  GEN v, cyc, P, C;
  GEN chi;
  GEN (*next)( struct forchar_t *);
} forchar_t;

static GEN
_charnextprim(forchar_t *d)
{
  long j;
  for(j=d->l;j>0;j--)
  {
    while(++d->v[j] % d->P[j] == 0);
    if(d->v[j] < d->cyc[j]) break;
    d->v[j] = 1;
  }
  if(!j) return NULL;
  return d->v;
}
static GEN
_charnext(forchar_t *d)
{
  long j;
  for(j=d->l;j>0;j--)
  {
    ++d->v[j];
    if(d->v[j] < d->cyc[j]) break;
    d->v[j] = 0;
  }
  if(!j) return NULL;
  return d->v;
}
int
forchar_init(forchar_t *d, GEN C, long prim, long flag)
{
  long l, expo;
  GEN cyc, P, v, E;
  if(prim && smodis(gel(C, G_MOD), 4)==2)  return 0;
  P = vec_to_vecsmall(gel(C, G_FP));
  E = gel(C, G_FE);
  l = lg(P);
  cyc = cgetg(l, t_VECSMALL);
  v = cgetg(l, t_VECSMALL);
  expo = itou(gel(C, G_EXPO));
  for(l = lg(P) - 1; l>0; l--)
  {
    cyc[l] = expo /  itou(gmael(C, G_CYC, l));
    v[l] = (prim && (l>1 || E[1] != -2)) ? 1 : 0;
  }
  l = lg(P) - 1;
  if (flag && E[l] > 0 ) cyc[l] = (cyc[l] >> 1) + 1;
  //  if (E[1] != -1) v[1] >>= 1;
  //  else
  //    if (lg(P) > 2) v[2] >>= 1;
  d->C = C;
  d->l = l;
  d->v = v;
  d->cyc = cyc;
  d->P = P;
  if(prim)
    d->next = &_charnextprim;
  else
    d->next = &_charnext;
  return 1;
}

GEN
forchar_next(forchar_t *d) { return d->next(d); }

void
forchar(GEN C, GEN code, long prim, long flag)
{
  pari_sp av = avma, av2;
  forchar_t T;
  GEN chi, v;
  checkchargroup(C);
  if (!forchar_init(&T, C, prim, flag)) { avma = av; return; }
  push_lex(gen_0, code);
  av2 = avma;
  do
  {
    chi = charinit_vec(C, vecsmall_to_col(T.v));
    set_lex(-1, chi);
    closure_evalvoid(code);
    if (loop_break()) break;
    avma = av2;
  }
  while ((v = forchar_next(&T)));
  pop_lex(1); avma = av;
}

void
forprimchar(GEN C, GEN code, long flag)
{
  forchar(C, code, 1, flag);
}

void
forchar0(GEN C, GEN code, long flag)
{
  forchar(C, code, 0, flag);
}

/* loop over vector values of all primitive characters */
  void
forprimcharveceval(GEN C, GEN v, GEN code, long flag, long prec)
{
  long L, l, K = 1, k, bad2;
  GEN chi, chi2, a, phi, p;
  pari_sp av = avma;
  checkchargroup(C);
  if (smodis(gel(C, G_MOD), 4) == 2) return;
  L = lg(gel(C, G_CYC));
  switch(typ(v))
  {
    case t_INT:
      K = itos(v)+1;
      v = cgetg(K, t_VEC);
      for(k=1; k<K; ++k) gel(v, k) = gen_1;
      break;
    case t_VEC:
      K = lg(v);
      break;
    default:
      pari_err_TYPE("forprimcharveceval", v);
      break;
  }
  p = vec_to_vecsmall(gel(C, G_FP));
  phi = cgetg(L, t_VECSMALL);
  bad2 = gel(C, G_FE)[1] == -2;
  for(l=1;l<L;++l)
    phi[l] = itou(divii(gel(C, G_EXPO), gmael(C, G_CYC, l)));
  /* init L-1 vectors for character values
     and set a[1] = v */
  a = cgetg(L, t_VEC);
  gel(a, 1) = gcopy(v);
  for(l=2;l<L;++l)
  {
    gel(a, l) = cgetg(K, t_VEC);
    for(k=1; k < K; ++k)
      gmael(a, l, k) = gen_1; /* need to init before gerepilecopy */
  }
  /* compute primitive character values 
   * and fill a[1] with the products */
  chi = cgetg(L, t_VEC); /* values chi(k) */
  for(l=1; l<L; ++l)
    gel(chi, l) = cgetg(K, t_VEC);
  chi2 = cgetg(L, t_VEC); /* values chi(k)^2 */
  if( bad2 )
  {
    for(k=1; k<K; k+=4)
      gmael(chi, 1, k) = gen_1;
    for(k=3; k<K; k+=4)
      gmael(chi, 1, k) = gen_m1;
    for(k=2; k<K; k+=2)
      gmael(chi, 1, k) = gmael(chi, 2, k) = gen_0;
  }
  for(l=bad2+1;l<L;++l)
  {
    /* values of primitive character [1] mod p^e */
    long pl, e, pe, phil, x, k, g;
    GEN zp, zpx;
    pl = p[l];
    e = gel(C, G_FE)[l];
    pe = itos(gmael(C, G_FPE, l));
    phil = phi[l];
    g = itos(gmael(C, G_GENS, l));
    if( g < 0 )
      g = pe + g;
    zp = rootsof1complex(stoi(phil), prec);
    zpx = gen_1;
    for(k=pl; k < K; k+= pl)
      gmael(a, 1, k) = gmael(chi, l, k) = gen_0;
    gmael(chi, l, 1) = gen_1;
    for(k = 1, x = 1; x<=phil; ++x)
    {
      k = Fl_mul(k, g, pe);
      zpx = gmul(zpx, zp);
      if (k < K)
      {
        gmael(chi, l, k) = zpx;
        gmael(a, 1, k) = gmul(gmael(a, 1, k), zpx);
      }
      if (bad2 && l == 2)
      {
        /* power - 5^x */
        k = pe - k;
        if (k < K)
        {
          gmael(chi, l, k) = zpx;
          gmael(a, 1, k) = gmul(gmael(a, 1, k), zpx);
        }
      }
    }
    for(k = pe+1; k < K; ++k)
    {
      /* copy pointers on chi */
      gmael(chi, l, k) = gmael(chi, l, (k-1) % pe + 1);
      /* multiply for a[1] */
      gmael(a, 1, k) = gmul(gmael(a, 1, k), gmael(chi, l, k));
    }
    if( e > 1 )
    {
      gel(chi2, l) = cgetg(K + 1, t_VEC);
      for(k = 1; k < K; ++k)
      {
        long k2 = (k*k - 1) % pe + 1;
        if (k2 < K)
          gmael(chi2, l, k) = gmael(chi, l, (k*k-1) % pe + 1);
        else
          gmael(chi2, l, k) = gsqr(gmael(chi, l, k));
      }
    }
  }
  /* loop on primitive characters */
  {
    GEN e, lim = phi;
    GEN c;
    GEN N, cyc, expo;
    long l, i, j;
    long odd; /* parity */
    pari_sp av2;
    /* exponent vector */
    e = cgetg(L, t_VECSMALL);
    for(l=1;l<L;++l) e[l] = 1;
    if(bad2) e[1] = 0;
    odd = (L + 1) % 2 ;
    /* last exponent for loop: 1 <= e <= phi(p^ep)-1 */
    for(l=1;l<L;++l) lim[l]--;
    L--; /* use correct value now */
    if(flag)
    {
      /* last component: 1 <= e <= phi(p^ep)/2, and e < phi(p^ep)/2 if ep > 1 */
      if( p[L] > 2)
        lim[L] = (lim[L]>>1) + (gel(C, G_FE)[L] == 1);
      if( p[L] == 2 && gel(C, G_FE)[L] > 3)
        lim[L] = lim[L]>>1;
    }
    N = gel(C, G_MOD); cyc = gel(C, G_CYC); expo = gel(C, G_EXPO);
    /* FIXME: case 2 */
    av2 = avma;
    push_lex(gen_0, code);
    push_lex(gen_0, code);
    j = 1;
    while(1)
    {
      /* eval code */
      set_lex(-1, gel(a, j));
      c = charinit_vec_cond(cyc, expo, vecsmall_to_col(e), N, odd);
      set_lex(-2, c);
      closure_evalvoid(code);
      if (loop_break()) break;
#define TOGGLE2 0
#if TOGGLE2
      if( bad2 )
      {
        /* mult by chi3 immediately */
        for(k=3; k < K; k+=4)
          gmael(a, j, k) = gneg(gmael(a, j, k));
        closure_evalvoid(code);
        if (loop_break()) break;
      }
#endif
      /* find index to increment */
      for(j=L; j>0 && e[j] == lim[j]; e[j--] = 1);
      if(!j) break; /* end of loop */
      /* find index giving previous value */
      for(i=j; i>1 && e[i] == 1; --i);
#if TOGGLE2
      if( bad2 && j == 1) break; /* new loop */
#endif
      /* update a[j] using a[i] values and multiplication by chi[j] */
      e[j]++;
      if(!bad2 || j != 2) odd = 1 - odd;
      if (e[j] % p[j])
      {
        /* primitive */
        for(k=1; k<K; ++k)
          gmael(a, j, k) = gmul(gmael(a, i, k), gmael(chi, j, k));
      } else {
        /* mult by chi_j(k)^2 = chi_j(k^2) */
        e[j]++;
        if(!bad2 || j != 2) odd = 1 - odd;
        for(k=1; k<K; ++k)
          gmael(a, j, k) = gmul(gmael(a, i, k), gmael(chi2, j, k));
      }
      if (low_stack(lim, stack_lim(av2,1)))
        a = gerepilecopy(av2, a);
    }
    pop_lex(2); avma = av;
  }
}

#if 0 /* not faster than precomputing charvecevalint */
/* compute a character sum */
  GEN
charsum(GEN C, GEN chi, GEN code, long prec)
{
  GEN e, x, g, v, s, order, c;
  long N, l, j, k;
  pari_sp av;
  checkchargroup(C);
  checkchar(chi);
  N = itos(gel(C, G_MOD));
  av = avma;
  order = gel(chi, C_ORD);
  s = gen_0;
  if(isint1(order)) 
  {
    /* needed for N <= 2 */
    pari_err_IMPL("charsum, order 1");
  }
  else
  {
    GEN z;
    pari_sp av2, lim2;
    z = rootsof1complex(order, prec);
    g = vec_to_vecsmall(gel(C, G_NGEN));
    /* write correct root of unity */
    l = lg(g);
    e = cgetg(l, t_VEC);
    v = cgetg(l, t_VEC);
    x = cgetg(l, t_VECSMALL);
    /* forvec-type loop:
       x is a vector g1^e1, g1^e1*g2^e2, .... g1^e1*...gl^el
       multiply component j by gj when gj+1 = gj
       */
    for(j=1;j<l;j++) {
      gel(e, j) = gen_1; x[j] = 1;
      gel(v, j) = gpow(z, gel(gel(chi, C_RED), j), prec);
    }
    l--;
    push_lex(gen_0,code);
    av2 = avma; lim2 = stack_lim(avma, 1);
    while (1)
    {
      /* by construction chi( x[l] ) = exp( e[l] / order ) */ 
      set_lex(-1, stoi(x[l]));
      c = closure_evalnobrk(code);
      //if (loop_break()) break;
      s = gadd(s, gmul(gel(e, l), c));
      /* next value: mult x[j] by g[j], go on while this is equal to x[j-1] */
      for(j=l;j>0;j--)
      {
        x[j] = ( x[j] * g[j] ) % N;
        gel(e, j) = gmul( gel(e, j), gel(v, j));
        if (j > 1 && x[j] != x[j-1]) break;
      }
      /* finished ? */
      if (!j)
      {
        if (x[1] == 1) break;
        j++;
      }
      /* write next values */
      for(k=j+1;k<=l;k++) { x[k] = x[j]; gel(e, k) = gel(e, j);}
      if(avma > lim2)
        gerepileall(av2, 2, &s, &e);
    }
  pop_lex(1);
  }
  return gerepileupto(av,s);
}
#endif
