/* *****************************************************************
 *
 * L functions of Dirichlet characters and elliptic curves
 *
 * Pascal Molin (molin.maths@gmail.com)
 *
 * TODO:
 *
 * - design nice structure for L functions
 *
 * - study vecF parameters and strategies
 *
 * - zeros
 *
 * ***************************************************************** */
#include "pari.h"
#include "paripriv.h"
#include "Ldeg12.h"

/* vecsmall for L function type */
typedef enum {
  T_NULL ,
  T_DEG  , /* degree */
  T_WT   , /* motivic weight */
  T_SHIFT, /* gamma shift */
  T_REAL , /* real (autodual) */
  T_SIZE 
} en_type;

/* vec for L function */
typedef enum {
  L_NULL ,
  L_N   , /* conductor: int */
  L_OBJ , /* algebraic object (ell, char) */
  L_TYPE, /* invariants: vecsmall */
  L_SIZE
} en_lfunc;

/* vecsmall for computation params */
typedef enum {
  P_NULL ,
  P_RPREC, /* result prec */
  P_CPREC, /* computation prec */
  P_DER  , /* number of derivatives */
  P_L    , /* number of points */
  P_K    , /* length of series */
  P_SIZE
} en_param;

/* vec for precomputation */
typedef enum {
  C_NULL ,
  C_TMAX,   /* real (keep it for warning purposes) */
  C_H   ,   /* real */
  C_PAR ,   /* parameters: vecsmall */
  C_VEC ,   /* computed F values */
  C_SIZE
} en_comp;

/* ************************************************************************
 * define L functions
 * */

  GEN
Linitchar(GEN C, GEN chi)
{
  pari_sp av = avma;
  GEN Ltyp, L;
  checkprimchar(C, chi);
  Ltyp = cgetg(T_SIZE, t_VECSMALL);
  Ltyp[T_DEG] = 1;
  Ltyp[T_WT] = 0;
  Ltyp[T_SHIFT] = charparity(chi);
  Ltyp[T_REAL] = 0; /* fixme when vecF1 written for real characters */
  L = cgetg(L_SIZE, t_VEC);
  gel(L, L_N) = gel(C, 1);
  gel(L, L_OBJ) = mkvec2(C, chi);
  gel(L, L_TYPE) = Ltyp;
  return gerepilecopy(av, L);
}

  GEN
Linitell(GEN ell)
{
  pari_sp av = avma;
  GEN Ltyp, L;
  checkell(ell);
  Ltyp = cgetg(T_SIZE, t_VECSMALL);
  Ltyp[T_DEG] = 2;
  Ltyp[T_WT] = 1;
  Ltyp[T_SHIFT] = 0;
  L = cgetg(L_SIZE, t_VEC);
  gel(L, L_N) = gel(ellglobalred(ell), 1);
  Ltyp[T_REAL] = ellrootno(ell, NULL);
  gel(L, L_OBJ) = ell;
  gel(L, L_TYPE) = Ltyp;
  return gerepilecopy(av, L);
}


/* ************************************************************************
 * compute parameters, same code as in arb
 */

static double
logboundG0(long e, double aY)
{
  double cla, loggam;
  cla = 1 + 1/sqrt(aY);
  if (e) cla = ( cla + 1/(2*aY) ) / (2*sqrt(aY));
  loggam = (e) ? log(2)-aY : -aY + log( log( 1+1/aY) );
  return log(cla) + loggam;
}

static void
param_points(GEN Ltyp, GEN N, double Y, double tmax, long der, long prec,
    long *cprec, long *L, long *K, double *h)
{
  double D, a, aY, X, logM;
  long d = Ltyp[T_DEG], w = Ltyp[T_WT], e = Ltyp[T_SHIFT];

  tmax *= d;
  D = prec2nbits(prec) * LOG2 + PI/4*tmax + 2;
  *cprec = nbits2prec(ceil(D / LOG2) + 5);

  switch( d )
  {
    case 1:
      a = PI / itou(N);
      /* h using shift Y */
      aY = a * cos(PI/2*Y);
      logM = log(4) + logboundG0(e, aY) + tmax * Y * PI/4 ;
      *h = ( 2 * PI * PI / 4 * Y ) / ( D + logM );
      X = log( D / a) / 2;
      *L = ceil( X / *h);
      *K = ceil( sqrt(D / a) );
      break;
    case 2:
      a = 2 * PI / sqrt(itou(N));
      aY = a * cos(PI/2*Y);
      /* fixme: bound coefficients using w */
      logM = log(4) + logboundG0(w+1, aY) + tmax * Y * PI/2;
      *h = ( 2 * PI * PI / 2 * Y ) / ( D + logM );
      X = log( D / a);
      *L = ceil( X / *h);
      *K = ceil( D / a);
      break;
    default:
      pari_err_IMPL("degree > 2 ");
      break;
  }
}

/* ************************************************************************
 * Compute F transform at regularly spaced points
 * */

  GEN
vecF1_kl(GEN h, long L, long K, GEN N, long e, GEN a, long deprec, long prec)
{
  GEN eh;	  /* real */
  GEN t, E12, Dk, Ek, S;	  /* vec */
  GEN PiN;	  /* real */
  GEN seh, sleh;	  /* real */
  pari_sp av = avma;
  if (typ(h) != t_REAL)
    pari_err_TYPE("grid",h);
  if (typ(N) != t_INT)
    pari_err_TYPE("grid",N);
  if (!is_matvec_t(typ(a)))
    pari_err_TYPE("grid",a);
  S = cgetg(L+1, t_VEC);
  PiN = mpdiv(mppi(prec), N);
  eh = mpexp(h);
  t = cgetg(L+1, t_VEC);
  {
    long l;
    gel(t, 1) = real_1(prec);
    for (l = 2; l <= L; ++l)
      gel(t, l) = mulrr(gel(t, l - 1), eh);
  }
  Ek = cgetg(L+1, t_VEC);
  E12 = cgetg(L+1, t_VEC);
  {
    long l;
    for (l = 1; l <= L; ++l)
    {
      GEN e1l;
      e1l = mpexp(mulrr(negr(PiN), sqrr(gel(t, l))));
      gel(S, l) = e1l;
      gel(Ek, l) = e1l;
      gel(E12, l) = sqrr(e1l);
    }
  }
  Dk = gcopy(Ek);
  {
    long k;
    pari_sp av2 = avma, limit = stack_lim(avma, 1);
    for (k = 2; k <= K; ++k)
    {
      long Lk;
      /* Pi/N*(k*exp(lh))^2 > D */
      Lk = L - (long)(log(k-1)/rtodbl(h));
      {
        long l; /*ceil(log(N*D/(Pi*(k-1)^2))/(2*h)) */
        for (l = 1; l <= Lk; ++l)
        {
          gel(Dk, l) = mulrr(gel(Dk, l), gel(E12, l));
          gel(Ek, l) = mulrr(gel(Ek, l), gel(Dk, l));
        }
      }
      if (!gequal0(gel(a, k)))
      {
        GEN ak;	  /* real */
        ak = gcopy(gel(a, k));
        if (e)
          ak = gmul(ak, stoi(k));
        {
          long l;
          for (l = 1; l <= Lk; ++l)
          {
            gel(S, l) = gadd(gel(S, l), gmul(ak, gel(Ek, l)));
          }
        }
      }
      if (avma < limit)
        gerepileall(av2, 3, &Dk, &Ek, &S);
    }
  }
  seh = sqrtr(eh);
  sleh = seh;
  {
    long l;
    for (l = 2; l <= L; ++l)
    {
      gel(S, l) = gmul(gel(S, l), sleh);
      sleh = mulrr(sleh, seh);
    }
  }
  if (e)
  {
    {
      long l;
      for (l = 1; l <= L; ++l)
        gel(S, l) = gmul(gel(S, l), gel(t, l));
    }
    S = gdiv(S, gsqrt(N, prec));
  }
  return gerepilecopy(av, S);
}

  GEN
vecF1_lk(GEN h, long L, long K, GEN N, long e, GEN a, long prec)
{
  GEN PiN;	  /* real */
  GEN S;	  /* vec */
  GEN seh, sleh;	  /* real */
  GEN sN;
  pari_sp av = avma, limit = stack_lim(avma, 1);
  if (typ(h) != t_REAL)
    pari_err_TYPE("gpvecF1_lk",h);
  if (typ(N) != t_INT)
    pari_err_TYPE("gpvecF1_lk",N);
  if (!is_matvec_t(typ(a)))
    pari_err_TYPE("gpvecF1_lk",a);
  {
    long l;
    S = cgetg(L+1, t_VEC);
    for (l = 1; l <= L; l++) gel(S,l) = cgetc(prec);
  }
  PiN = mpdiv(mppi(prec), N);
  seh = mpexp(divrs(h, 2));
  sleh = real_1(prec);
  sN = invr(gsqrt(N, prec));
  /*if(e,aa=vector(K);for(k=1,K,aa[k]=a[k]*k),aa=a); */
  if (e)
  {
    long k;
    a = leafcopy(a);
    for (k = 2; k <= K; ++k)
      gel(a, k) = gmulgs(gel(a, k), k);
  }
  //printf("%ld\n",e);
  //output(sN);
  //output(seh);
  //output(sleh);
  //output(a);
  {
    long l;
    pari_sp av2 = avma;
    for (l = 1; l <= L; ++l)
    {
      long Kl;
      GEN ek, e12, dk, Sl, elh;
      elh = sqrr(sleh);
      Kl = ceil( K / rtodbl(elh));
      /* change prec here */
      ek = mpexp(mulrr(negr(PiN), sqrr(elh)));
      dk = ek;
      Sl = ek;
      e12 = sqrr(ek);
      {
        long k;
        for (k = 2; k <= Kl; ++k)
        {
          /* Pi/N*(k*exp(lh))^2 > D */
          dk = mulrr(dk, e12);
          ek = mulrr(ek, dk);
          if (!gequal0(gel(a, k)))
            Sl = gadd(Sl, gmul(gel(a, k), ek));
          //if(l==1) output(Sl); /* fixme */
        }
      }
      if (e)
        Sl = gmul(Sl, gmul(elh, sN));
        /* Sl = gmul(Sl, elh); TODO: could remove sN*/
      gel(S, l) = gmul(Sl, sleh);
      sleh = mulrr(sleh, seh);
      if (avma < limit)
        gerepileall(av2, 2, &S, &sleh);
    }
  }
  return gerepilecopy(av, S);
}

/* a is a vecsmall of powers */
  GEN
vecF1_lk_small(GEN h, long L, long K, GEN N, long e, GEN a, GEN order, long prec)
{
  GEN PiN;	  /* real */
  GEN S;	  /* vec */
  GEN seh, sleh;	  /* real */
  GEN sN, zeta;
  pari_sp av = avma, limit = stack_lim(avma, 1);
  if (typ(h) != t_REAL)
    pari_err_TYPE("vecF1_lk_small",h);
  if (typ(N) != t_INT)
    pari_err_TYPE("vecF1_lk_small",N);
  if (typ(a) != t_VECSMALL)
    pari_err_TYPE("vecF1_lk_small",a);
  {
    long l;
    S = cgetg(L+1, t_VEC);
    for (l = 1; l <= L; l++) gel(S,l) = cgetc(prec);
  }
  PiN = mpdiv(mppi(prec), N);
  seh = mpexp(divrs(h, 2));
  sleh = real_1(prec);
  sN = invr(gsqrt(N, prec));
  zeta = rootsof1complex(order, prec);
  /*if(e,aa=vector(K);for(k=1,K,aa[k]=a[k]*k),aa=a); */
  {
    long l;
    pari_sp av2 = avma;
    for (l = 1; l <= L; ++l)
    {
      long Kl, k;
      GEN ek, e12, dk, A, Sl, elh;
      A = cgetg(itos(order)+1, t_VEC);
      for(k=lg(A)-1;k>0;--k) gel(A, k) = gen_0;
      elh = sqrr(sleh);
      Kl = ceil( K / rtodbl(elh));
      /* change prec here */
      ek = mpexp(mulrr(negr(PiN), sqrr(elh)));
      dk = ek;
      gel(A, 1) = ek;
      e12 = sqrr(ek);
      {
        long k;
        for (k = 2; k <= Kl; ++k)
        {
          /* Pi/N*(k*exp(lh))^2 > D */
          dk = mulrr(dk, e12);
          ek = mulrr(ek, dk);
          if( a[k] >= 0 )
          {
            if (e)
              gel(A, a[k]+1) = gadd( gel(A, a[k]+1), mulsr(k, ek));
            else
              gel(A, a[k]+1) = gadd( gel(A, a[k]+1), ek);
          }
        }
      }
      /* now reduce : Sl = sum_k A[k] * exp(2*I*Pi*k/order) */
      {
        long k = itos(order);
        Sl = gel(A, k);
        for( --k; k>0; --k)
          Sl = gadd(gmul(Sl, zeta), gel(A, k));
      }
      if (e)
        Sl = gmul(Sl, gmul(elh, sN));
      gel(S, l) = gmul(Sl, sleh);
      sleh = mulrr(sleh, seh);
      if (avma < limit)
        gerepileall(av2, 2, &S, &sleh);
    }
  }
  return gerepilecopy(av, S);
}

/* degree 2 */

  GEN
vecF2_kl(GEN h, long L, long K, GEN N, long w, GEN a, long prec)
{
  GEN eh;	  /* real */
  GEN t, E1, Ek, S;	  /* vec */
  GEN PiN;	  /* real */
  GEN seh, sleh;	  /* real */
  pari_sp av = avma;
  if (typ(h) != t_REAL)
    pari_err_TYPE("vecF2_kl",h);
  if (typ(N) != t_INT)
    pari_err_TYPE("vecF2_kl",N);
  if (typ(a) != t_VECSMALL)
  {
    if(typ(a) == t_VEC)
      a = vec_to_vecsmall(a);
    else
      pari_err_TYPE("vecF2_kl",a);
  }
  PiN = shiftr(divrr(mppi(prec), gsqrt(N, prec)), 1);
  eh = mpexp(h);
  t = cgetg(L+1, t_VEC);
  {
    long l;
    gel(t, 1) = real_1(prec);
    for (l = 2; l <= L; ++l)
      gel(t, l) = mulrr(gel(t, l - 1), eh);
  }
  E1 = cgetg(L+1, t_VEC);
  {
    long l;
    for (l = 1; l <= L; ++l)
      gel(E1, l) = mpexp(mulrr(negr(PiN), gel(t, l)));
  }
  Ek = gcopy(E1);
  S = gcopy(E1);
  {
    long k;
    pari_sp av2 = avma, limit = stack_lim(avma, 1);
    for (k = 2; k <= K; ++k)
    {
      long Lk;
      /* Pi/N*(k*exp(lh))^2 > D */
      Lk = L - (long)(log(k-1)/rtodbl(h));
      {
        long l; /*ceil(log(N*D/(Pi*(k-1)^2))/(2*h)) */
        for (l = 1; l <= Lk; ++l)
        {
          gel(Ek, l) = mulrr(gel(Ek, l), gel(E1, l));
        }
      }
      if (a[k])
      {
        long l;
        for (l = 1; l <= Lk; ++l)
        {
          gel(S, l) = addrr(gel(S, l), mulsr(a[k], gel(Ek, l)));
        }
      }
      if(avma < limit)
        gerepileall(av2, 2, &Ek, &S);
    }
  }
  seh = w % 2 ? powru(eh, (w+1)>>1) : powru(sqrtr(eh), w+1);
  sleh = seh;
  {
    long l;
    for (l = 2; l <= L; ++l)
    {
      gel(S, l) = gmul(gel(S, l), sleh);
      sleh = mulrr(sleh, seh);
    }
  }
  return gerepilecopy(av, S);
}

  GEN
vecF2_lk(GEN h, long L, long K, GEN N, long w, GEN a, long prec)
{
  GEN PiN, eh, seh;	  /* real */
  GEN S;	  /* vec */
  pari_sp av = avma;
  if (typ(h) != t_REAL)
    pari_err_TYPE("vecF2_lk",h);
  if (typ(N) != t_INT)
    pari_err_TYPE("vecF2_lk",N);
  if (typ(a) != t_VECSMALL)
  {
    if(typ(a) == t_VEC)
      a = vec_to_vecsmall(a);
    else
      pari_err_TYPE("vecF2_lk",a);
  }
  {
    long l;
    S = cgetg(L+1, t_VEC);
    for (l = 1; l <= L; l++) gel(S,l) = cgetr(prec);
  }
  PiN = shiftr(divrr(mppi(prec), gsqrt(N, prec)), 1);
  eh = mpexp(h);
  seh = w % 2 ? powru(eh, (w+1)>>1) : powru(sqrtr(eh), w+1);
  {
    long l;
    pari_sp av2 = avma, limit = stack_lim(avma, 1);
    GEN elh, sleh;
    GEN e1, ek, Sl;
    elh = real_1(prec);
    sleh = real_1(prec);
    for (l = 1; l <= L; ++l)
    {
      long Kl;
      Kl = ceil( K / rtodbl(elh));
      /* change prec here */
      e1 = mpexp(mulrr(negr(PiN), elh));
      ek = e1;
      Sl = e1;
      {
        long k;
        for (k = 2; k <= Kl; ++k)
        {
          ek = mulrr(ek, e1);
          if (a[k])
            Sl = addrr(Sl, mulsr(a[k], ek));
          if(avma < limit)
            gerepileall(av2, 5, &e1, &ek, &Sl, &elh, &sleh);
        }
      }
      affrr(mulrr(Sl, sleh), gel(S, l)); /* to avoid copying all S */
      elh = mulrr(elh, eh);
      sleh = mulrr(sleh, seh);
    }
  }
  return gerepilecopy(av, S);
}

/* bsgs strategy, useful when prec >> 1 and K starts to be large */
  GEN
vecF2_lk_bsgs(GEN h, long L, long K, GEN N, long w, GEN a, long prec)
{
  GEN PiN, eh, seh;	  /* real */
  GEN S;	  /* vec */
  pari_sp av = avma;
  if (typ(h) != t_REAL)
    pari_err_TYPE("vecF2_lk",h);
  if (typ(N) != t_INT)
    pari_err_TYPE("vecF2_lk",N);
  if (typ(a) != t_VECSMALL)
  {
    if(typ(a) == t_VEC)
      a = vec_to_vecsmall(a);
    else
      pari_err_TYPE("vecF2_lk",a);
  }
  {
    long l;
    S = cgetg(L+1, t_VEC);
    for (l = 1; l <= L; l++) gel(S,l) = cgetr(prec);
  }
  PiN = shiftr(divrr(mppi(prec), gsqrt(N, prec)), 1);
  eh = mpexp(h);
  seh = w % 2 ? powru(eh, (w+1)>>1) : powru(sqrtr(eh), w+1);
  {
    long l;
    pari_sp av2 = avma, lim2 = stack_lim(avma, 1);
    GEN elh, sleh;
    elh = real_1(prec);
    sleh = real_1(prec);
    for (l = 1; l <= L; ++l)
    {
      long Kl;
      GEN e1, Sl;
      Kl = ceil( K / rtodbl(elh));
      /* FIXME: could reduce prec here (useful for large prec) */
      e1 = mpexp(mulrr(negr(PiN), elh));
      Sl = real_0(prec);;
      {
        /* baby-step giant step */
        long aB, b, A, B;
        GEN z, zB;
        pari_sp av3, lim3;
        A = floor(sqrt(Kl)); B = A + 1;
        z = cgetg(B+1, t_VEC);
        gel(z, 1) = e1;
        for(b = 1; b < B; ++b) gel(z, b+1) = mulrr(gel(z, b), e1);
        zB = gel(z, B); /* recompute */
        zB = mpexp(mulsr(B, mulrr(negr(PiN), elh)));
        av3 = avma; lim3 = stack_lim(avma, 1);
        for(aB = A*B; aB >= 0; aB -= B)
        {
          GEN s = real_0(prec); /* could change also prec here */
          for(b = B; b > 0;  --b)
          {
            long k = aB+b;
            if(k <= Kl && a[k]) s = addrr(s, mulsr(a[k], gel(z, b)));
            if(avma < lim3)
              gerepileall(av3, 2, &s, &Sl);
          }
          Sl = addrr(mulrr(Sl, zB), s); 
        }
      }
      affrr(mulrr(Sl, sleh), gel(S, l)); /* to avoid copying all S */
      elh = mulrr(elh, eh);
      sleh = mulrr(sleh, seh);
      if(avma < lim2)
        gerepileall(av2, 2, &elh, &sleh);
    }
  }
  return gerepilecopy(av, S);
}

static GEN
vecF(GEN LL, GEN C, long flag)
{
  long d, e, w, K, L, cprec;
  GEN Ltyp = gel(LL, L_TYPE), obj = gel(LL, L_OBJ);
  GEN N = gel(LL, L_N), h = gel(C, C_H);
  GEN a;
  d = Ltyp[T_DEG]; w = Ltyp[T_WT]; e = Ltyp[T_SHIFT];
  K = gel(C, C_PAR)[P_K]; L = gel(C, C_PAR)[P_L];
  cprec = gel(C, C_PAR)[P_CPREC];
  switch( d )
  {
    case 1:
      /* fixme: do it in vecF1 */
      {
        GEN C = gel(obj, 1), chi = gel(obj, 2);
# define C_ORD 1
        GEN order = gel(chi, C_ORD);
        if (flag ==0)
        {
          /* only for small order */
          a = charvecevalint(C, chi, K);
          /*return vecF1_kl(h, L, K, N, e, a, 0, cprec);*/
          return vecF1_lk_small(h, L, K, N, e, a, order, cprec);
        }
        else if (flag == 1)
        {
          a = charveceval(C, chi, K, cprec);
          return vecF1_kl(h, L, K, N, e, a, 0, cprec);
        }
        else
        {
          a = charveceval(C, chi, K, cprec);
          return vecF1_lk(h, L, K, N, e, a, cprec);
        }
      }
      break;
    case 2:
      a = anellsmall(obj, K);
      if(flag == 0)
        return vecF2_kl(h, L, K, N, w, a, cprec);
      else if (flag == 1)
        return vecF2_lk(h, L, K, N, w, a, cprec);
      else
        return vecF2_lk_bsgs(h, L, K, N, w, a, cprec);
      break;
    default:
      pari_err_IMPL("degree > 2 ");
      return NULL;
      break;
  }
}

/* ************************************************************************
 *
 * Compute Lambda function by Fourier inversion
 *
 */

  GEN
glambda(GEN t, GEN vec, GEN h, long real, long prec)
{
  GEN ehs, elhs;
  long L;
  GEN r;
  if(!is_intreal_t(typ(t)) && typ(t) != t_SER)
    pari_err_TYPE("glambda",t);
  if (!is_matvec_t(typ(vec)))
    pari_err_TYPE("glambda",vec);
  if (typ(h) != t_REAL)
    pari_err_TYPE("glambda",h);
  /* assume vec is a grid */
  L = lg(vec)-1;
  //ehs = expIr(mulrr(h, gtofp(t, prec)));
  ehs = gexp(gmul(gen_I(),gmul(h, t)), prec);
  if(real)
    elhs = (real == 1) ? gen_1 : mkcomplex(gen_0, gen_m1);
  else
    elhs = expIr(mpneg(garg(gel(vec, 1), prec)));
  r = greal(gmul(greal(gel(vec, 1)), elhs)); /* FIXME: sure ? */
  {
    long l;
    /* FIXME: summing backward may be more stable */
    for (l = 2; l <= L; ++l)
    {
      elhs = gmul(elhs, ehs);
      //r = addrr(r, mulsr(2, greal(gmul(gel(vec, l), elhs))));
      r = gadd(r, gmulsg(2, greal(gmul(gel(vec, l), elhs))));
    }
  }
  //return mulrr(mulsr(2, h), r);
  return gmul(mulsr(2, h), r);
}

  GEN
mplambdaderies(GEN t, GEN vec, GEN h, long der, long real, long prec)
{
  GEN ehs, elhs;
  long L;
  GEN r;
  if(!is_intreal_t(typ(t)))
    pari_err_TYPE("glambda",t);
  if (!is_matvec_t(typ(vec)))
    pari_err_TYPE("glambda",vec);
  if (typ(h) != t_REAL)
    pari_err_TYPE("glambda",h);
  /* assume vec is a grid */
  L = lg(vec)-1;
  ehs = expIr(mulrr(h, gtofp(t, prec)));
  if(real)
    elhs = (real == 1) ? gen_1 : mkcomplex(gen_0, gen_m1);
  else
    elhs = expIr(mpneg(garg(gel(vec, 1), prec)));
  r = greal(gmul(greal(gel(vec, 1)), elhs)); /* FIXME: sure ? */
  {
    long l;
    /* FIXME: summing backward may be more stable */
    for (l = 2; l <= L; ++l)
    {
      elhs = gmul(elhs, ehs);
      r = addrr(r, mulsr(2, greal(gmul(gel(vec, l), elhs))));
    }
  }
  return mulrr(mulsr(2, h), r);
}

/* ************************************************************************
 *
 * gp functions
 *
 */

  GEN
Lpoints(GEN L, GEN tmax, long der, long flag, long prec)
{
  double h = 0, Y = .97;
  GEN C, P;
  long cprec;
  pari_sp av = avma;
  switch (typ(tmax))
  {
    case t_POL: case t_SER:
      /* der = lg(tmax) - 1; */
      tmax = polcoeff0(tmax, 0, -1);
      break;
    case t_INT: case t_REAL:
      tmax = mpabs(tmax);
      break;
    default:
      pari_err_TYPE("Lpoints",tmax);
      break;
  }

  C = cgetg(C_SIZE, t_VEC);
  P = cgetg(P_SIZE, t_VECSMALL);

  param_points(gel(L, L_TYPE), gel(L, L_N), Y, gtodouble(tmax), der, prec,
      &cprec, &P[P_L], &P[P_K], &h);

  P[P_RPREC] = prec;
  P[P_CPREC] = cprec;
  P[P_DER] = der;

  gel(C, C_H) = rtor(dbltor(h), cprec);
  gel(C, C_TMAX) = tmax;
  gel(C, C_PAR) = P;

  if(flag > 2)
  {
    gel(C, C_VEC) = cgetg(1, t_VEC);
    return gerepilecopy(av, C);
  }
  else
  {
    gel(C, C_VEC) = vecF(L, C, flag);
    return gerepilecopy(av, C);
  }
}

  GEN
glambda_pts(GEN t, GEN pts, long real, long prec)
{
  long cprec = gel(pts, C_PAR)[P_CPREC];
  GEN lambda;
  t = gprec_w(t, cprec);
  lambda = glambda(t, gel(pts, C_VEC), gel(pts, C_H), real, cprec);
  //output(t);
  //switch (typ(t))
  //{
  //  case t_REAL:
  //    t = rtor(t, cprec);
  //    break;
  //  case t_SER:
  //    {
  //      long i, lt = lg(t);
  //      for (i=2; i<lt; i++) gel(t,i) = gprec(gel(t,i),l);
  //    }
  //    break;
  //  default;
  //  break;
  //}
  return gprec_w(lambda, prec);
}

  GEN
Llambda(GEN L, GEN t, GEN pts, long prec)
{
  long der = 0, flag = 2;
  if(pts == NULL) pts = Lpoints(L, t, der, flag, prec);
  return glambda_pts(t, pts, gel(L, L_TYPE)[T_REAL], prec);
}


  GEN
gammafactor(GEN L, GEN s, long prec)
{
  long d = gel(L, L_TYPE)[T_DEG], e = gel(L, L_TYPE)[T_SHIFT];
  GEN Ns2 = gel(L, L_N);
  Ns2 = gpow(Ns2, gdivgs(s, 2), prec);
  switch(d)
  {
    case 1:
      /* Pi^(-(s+e)/2)*gamma((s+e)/2)*N^(s/2); */
      if(e) s = gaddgs(s, 1);
      s = gdivgs(s, 2);
      Ns2 = gmul(Ns2, gpow(mppi(prec), gneg(s), prec));
      break;
    case 2:
      /* 2*(2*Pi)^(-s)*gamma(s)*N^(s/2); */
      Ns2 = gmul(Ns2, gmulsg(2, gpow(shiftr(mppi(prec), 1), gneg(s), prec)));
      break;
    default:
      pari_err_IMPL("degree > 2 ");
      break;
  }
  return gmul(Ns2, ggamma(s, prec));
}

  GEN
lcritical(GEN L, GEN t, GEN pts, long flag, long prec)
{
  pari_sp av = avma;
  long w1 = gel(L, L_TYPE)[T_WT] + 1, der = 0, real = gel(L, L_TYPE)[T_REAL] ;
  /* FIXME: der should be max derivative (if t is a t_SER) */
  GEN s, gam;
  /* FIXME: switch series / real */
  if(pts == NULL) pts = Lpoints(L, t, der, 2, prec);
  /* s = (w+1)/2+I*t */
  //s = mkcomplex( (w1 % 2) ? mkfrac(stoi(w1), stoi(2)) : stoi(w1/2), t);
  s = gmul(t, gen_I());
  s = gadd(s, (w1 % 2) ? mkfrac(stoi(w1), stoi(2)) : stoi(w1/2));
  //output(s);
  gam = gammafactor(L, s, prec);
  if (flag) gam = gabs(gam, prec);
  //output(gam);
  return gerepilecopy(av, gdiv(glambda_pts(t, pts, real, prec), gam));
}

  GEN
Lzfunction(GEN L, GEN t, GEN pts, long prec)
{
  return lcritical(L, t, pts, 1, prec);
}

  GEN
Ltvalue(GEN L, GEN t, GEN pts, long prec)
{
  return lcritical(L, t, pts, 0, prec);
}

  GEN
Lcentral(GEN L, long der, GEN pts, long prec)
{
  GEN t, r;
  long v = -1;
  t = scalarser(gen_1, v, der + 1);
  gel(t, 2) = gen_0; gel(t, 3) = gen_1;
  r = lcritical(L, t, pts, 0, prec);
  r = polcoeff0(r, der, v);
  return gmul(r, mpfact(der));
}

  GEN
zeros_dichotomy(GEN L, GEN tmin, GEN tmax, GEN step, long prec)
{
  GEN C, h, vec, t1, t2, v, z;
  long nz, nt, cprec, real = gel(L, L_TYPE)[T_REAL];
  int sgn;
  pari_sp av = avma, av2, limit;
  C = Lpoints(L, tmax, 0, 2, prec);
  cprec = gel(C, C_PAR)[P_CPREC];
  h = gel(C, C_H);
  vec = gel(C, C_VEC);
  nt = itou(mpceil(mpdiv(mpsub(tmax, tmin), step)));
  z = cgetg(nt+1, t_VEC);
  for( nz = 1; nz <= nt; ++nz) gel(z, nz) = gen_0;
  nz = 0;
  sgn = signe(glambda(tmin, vec, h, real, cprec));
  t2 = tmin;
  av2 = avma; limit = stack_lim(avma, 2);
  for( ; nt >= 0 ; --nt )
  {
    t1 = t2;
    t2 = mpadd(t2, step);
    v = glambda(rtor(t2,cprec), vec, h, real, cprec);
    if(signe(v) != sgn)
    {
      sgn = signe(v);
      gel(z, ++nz) = mkvec2(t1, t2);
      //printf("nt=%ld ",nt);output(v);
    }
  if(avma < limit)
    gerepileall(av2, 2, &z, &t2);
  }
  setlg(z, nz + 1);
  return gerepilecopy(av, z);
}

typedef struct
{
  GEN vec;
  GEN h;
  long real;
  long prec;

} _args_t;

static GEN
_zeval(void *E, GEN t)
{
    _args_t *x = (_args_t *) E;
    t = rtor(t, x->prec);
    return glambda(t, x->vec, x->h, x->real, x->prec);
}

GEN
Lzeros(GEN L, GEN tmin, GEN tmax, GEN step, long prec)
{
  long smallprec = 3, bigprec, i;
  GEN N = gel(L, L_N), C, z;
  _args_t args;
  pari_sp av = avma, av2, lim2;
  if( step == NULL )
  {
    GEN den = mpmul(glog(N, smallprec), gaddgs(tmax, 5));
    step = shiftr(mpdiv(mpsqr(mppi(smallprec)), den),2);
  }
  z = zeros_dichotomy(L, tmin, tmax, step, smallprec);
  //output(z);
  C = Lpoints(L, tmax, 0, 2, prec);
  bigprec = gel(C, C_PAR)[P_CPREC];
  args.vec = gel(C, C_VEC);
  args.h = gel(C, C_H);
  args.real = gel(L, L_TYPE)[T_REAL];
  args.prec = bigprec;
  av2 = avma, lim2 = stack_lim(avma, 2);
  for(i = lg(z) -1; i > 0; --i)
  {
    GEN t1 = gel(gel(z, i), 1), t2 = gel(gel(z, i), 2);
    gel(z, i) = zbrent((void*) &args, _zeval, t1, t2, prec);
    if (avma < lim2)
      z = gerepilecopy(av2, z);
  }
  return gerepilecopy(av, z);
}
