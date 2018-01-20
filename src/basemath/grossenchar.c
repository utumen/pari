/* Copyright (C) 2000  The PARI group.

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

/*********************************************************************/
/**                                                                 **/
/**                         HECKE CHARACTERS                        **/
/**         contributed by Pascal Molin and Aurel Page (2018)       **/
/**                                                                 **/
/*********************************************************************/

/*
  localstar: represent {+-1}^r * Z^S (Z_F/N)^*
  structure:
    - cyc (cyclic factors, not necessarily in standard form)
    - Lpl: t_VECSMALL of real places
    - Lpr: t_VEC of the primes in S or dividing N
    - Lval: t_VECSMALL of v_pr(N) for pr in Lpr
    - LS: t_VECSMALL pr in S for pr in Lpr
    - Lsprk: t_VEC of sprk
    - Lgen: generators of the subgroups U_i(pr)/U_{i+1}(pr)
*/

static GEN
ls_get_cyc(GEN ls) { return gel(ls,1); }

static GEN
ls_get_Lpl(GEN ls) { return gel(ls,2); }

static GEN
ls_get_Lpr(GEN ls) { return gel(ls,3); }

static GEN
ls_get_Lval(GEN ls) { return gel(ls,4); }

static GEN
ls_get_LS(GEN ls) { return gel(ls,5); }

static GEN
ls_get_Lsprk(GEN ls) { return gel(ls,6); }

static GEN
ls_get_Lgen(GEN ls) { return gel(ls,7); }

GEN
localstar(GEN nf, GEN ideal, GEN S)
{
  pari_sp av = avma;
  return gerepilecopy(av, gen_0);
}

GEN
locallog(GEN nf, GEN locs, GEN x)
{
  pari_sp av = avma;
  return gerepilecopy(av, gen_0);
}

/*
  pr dividing the modulus N of locs, 0 <= i < v_pr(N)
  return generators of the subgroup U_i(pr)/U_{i+1}(pr).
*/
GEN
locgen(GEN nf, GEN locs, GEN pr, GEN i)
{
  return gen_0;
}

/* log|x^sigma|, ord*arg(x^sigma)/2*Pi */
GEN //TODO static
nfembedlog(GEN bnf, GEN x)
{
  pari_sp av = avma;
  GEN nf = bnf_get_nf(bnf), emb, args, logs;
  long order = bnf_get_tuN(bnf), r1 = nf_get_r1(nf), r2 = nf_get_r2(nf), prec = nf_get_prec(nf);
  emb = nfeltembed(nf, x, NULL);
  emb = shallowtrans(emb);
  logs = glog(gabs(emb,prec),prec);
  if (!r2) return gerepilecopy(av, logs);
  args = gmul(gdiv(stoi(order),Pi2n(1,prec)), garg(vecslice(emb,r1+1,r1+r2),prec));
  return gerepilecopy(av,shallowconcat(logs, args));
}

/* log|x^sigma|, ord*arg(x^sigma)/2*Pi, disclog(x mod m) */
GEN //TODO static
gchar_eltlog(GEN bnf, GEN zm, GEN x)
{
  pari_sp av = avma;
  pari_printf("logz\n");
  GEN logzm = ideallog(bnf,x,zm);
  pari_printf("logz done\n");
  return gerepilecopy(av,shallowconcat(nfembedlog(bnf,x), logzm));
}

static GEN
allvals(GEN nf, GEN S, GEN x)
{
  GEN res = cgetg(lg(S),t_COL);
  long i;
  for (i=1; i<lg(S); i++)
    gel(res, i) = stoi(nfval(nf,x,gel(S,i)));
  return res;
}

static GEN
gchar_eltlogS(GEN bnf, GEN zm, GEN S, GEN x)
{
  return shallowconcat(gchar_eltlog(bnf,zm,x), allvals(bnf,S,x));
}

GEN
gchar_ideallog(GEN bnf, GEN zm, GEN S, GEN a)
{
    /* TODO gchar_ideallog */
    return NULL;
}

static GEN
mkconstvec(long n, GEN x)
{
  GEN res = cgetg(n+1, t_VEC);
  long i;
  for (i=1; i<=n; i++)
    gel(res,i) = x;
  return res;
}

GEN
gcharinit(GEN bnf, GEN mod)
{
  pari_sp av = avma;
  GEN nf, clgen, fu, S, sfu, zm, z, Sunits, Sunitsall, diag, lz, H, Sunits_logs, M, invM, gchar, zerochar;
  long r1, r2, prec, n, order, s, i, ndiag;
  //TODO type checks
  /* impose that we have fundamental units */
  fu = bnf_get_fu(bnf);

  nf = bnf_get_nf(bnf);
  prec = nf_get_prec(nf);
  r1 = nf_get_r1(nf);
  r2 = nf_get_r2(nf);
  n = r1+2*r2;
  clgen = bnf_get_gen(bnf);

  /* set of primes S */
  S = gel(idealfactor(nf, idealfactorback(nf,clgen,NULL,0)),1);
  s = lg(S)-1;
  pari_printf("S=%Ps\n", S);

  /* valuations of generators of class group on S */
  //TODO

  /* S-units */
  sfu = bnfsunit(bnf,S,prec);
  Sunits = gel(sfu,1);

  /* Dirichlet group */
  zm = Idealstar(bnf,mod,nf_INIT);

  /* roots of unity */
  order = bnf_get_tuN(bnf);
  z = bnf_get_tuU(bnf);

  /* all S-units = fundamental units + S-units */
  Sunitsall = shallowconcat(fu, Sunits);

  /** describe lattice in terms of column vectors **/

  /* diagonal lattice: arguments and elementary divisors of zm */
  diag = shallowconcat(mkconstvec(r2,stoi(order)), bid_get_cyc(zm));
  ndiag = lg(diag)-1;

  /* image of root of unity */
  lz = gchar_eltlog(bnf,zm,z);
  lz = ground(vecslice(lz,r1+r2+1,lg(lz)-1));

  /* small hnf with the root of unity */
  H = hnfmodid(mkmat(lz),diag);

  /* image of units of infinite order */
  pari_printf("logs\n");
  Sunits_logs = cgetg(r1+r2+s-1,t_MAT);
  for (i=1; i<lg(Sunits_logs); i++)
    gel(Sunits_logs,i) = gchar_eltlogS(bnf,zm,S,gel(Sunitsall,i));
  pari_printf("logs done\n");

  /* complete matrix */
  M = mkvec2(Sunits_logs,
      shallowmatconcat(mkcol3(
          zeromat(r1+r2,ndiag),
          H,
          zeromat(s,ndiag))));
  M = shallowmatconcat(M);

  zerochar = rowslice(M,n+1,nbrows(M));
  zerochar = shallowtrans(zerochar);
  zerochar = hnf(zerochar);

  invM = RgM_inv(M);

#define gchar_get_hnfzero(gc) gel(gc, 1)
#define gchar_get_basis(gc)   gel(gc, 2)
#define gchar_get_bnf(gc)     gel(gc, 3)
#define gchar_get_zm(gc)      gel(gc, 4)
#define gchar_get_sfu(gc)     gel(gc, 5)
#define gchar_get_mat(gc)     gel(gc, 6)
  gchar = mkvecn(6, zerochar, invM, bnf, zm, sfu, M);

  return gerepilecopy(av, gchar);
}

/* a character is [ v * invm, v, conductor ]
 * where:
 * v is a vecsmall of coefficients
 * conductor is a vecsmall of exponents */
#define gchar_get_expo(c)  gel(c, 1)
#define gchar_get_num(c)   gel(c, 2)
#define gchar_get_cond(c)  gel(c, 3)

void
check_gchar_group(GEN gc)
{
    if (typ(gc) != t_VEC || lg(gc) != 7)
        pari_err_TYPE("gchar group", gc);
    if (typ(gchar_get_hnfzero(gc)) != t_MAT
      ||typ(gchar_get_basis(gc)) != t_MAT
      ||typ(gchar_get_mat(gc)) != t_MAT)
        pari_err_TYPE("gchar group", gc);
    checkbnf(gchar_get_bnf(gc));
    /* FIXME: check localstar once settled */
}

void
check_gchar_compat(GEN gc, GEN chi)
{
    check_gchar_group(gc);
    if (typ(chi) != t_VEC || lg(chi) != 4)
        pari_err_TYPE("gchar", chi);
    if (typ(gchar_get_expo(chi)) != t_VEC
      ||typ(gchar_get_num(chi)) != t_VECSMALL
      ||typ(gchar_get_cond(chi)) != t_VECSMALL)
        pari_err_TYPE("gchar", chi);
    if ( lg(gchar_get_expo(chi)) != lg(gchar_get_basis(gc))
      || lg(gchar_get_num(chi)) != 1 + nbrows(gchar_get_hnfzero(gc))
      /* TODO: check conductor */
      )
        pari_err_TYPE("gchar", chi);
}

GEN
gchareval(GEN gc, GEN chi, GEN x, long prec)
{
    GEN logx, expo, bnf = gchar_get_bnf(gc), zm = gchar_get_zm(gc);
    pari_sp av = avma;
    check_gchar_compat(gc, chi);
    if (!gequal1(idealnorm(bnf, idealadd(bnf, gel(zm, 1), x))))
        return NULL;
    logx = gchar_ideallog(bnf, zm, gel(gchar_get_sfu(gc), 1), x);
    expo = gmul(gchar_get_expo(chi), logx);
    return gerepileupto(av, expIr(gmul(expo, Pi2n(1, prec))));
}

/* x a vecsmall, next vector by
 * lexicographic order mod hnf
 * (+graded by L1 norm on free part) */
static long
lattice_next(GEN x, GEN hnf)
{
    long n, nt, i;
    n = lg(x) - 1;
    nt = (hnf == NULL) ? 0 : lg(hnf) - 1;
    /* torsion components */
    for (i = 0; i < nt; i++)
    {
        x[n - i]++;
        if (cmpsi(x[n - i], gcoeff(hnf, n - i, nt - i)) < 0)
            return 0;
        x[n - i] = 0;
    }
    /* last character if no free part */
    if (i == nt && n == nt)
        return 1;
    /* free lattice components */
    i = n - nt;
    if(x[i] < 0)
        x[i]=-x[i];
    else {
      while(i && !x[i]) i--;
      if(i==0)
          x[1]=-1;
      else if(x[i]<0)
          x[i]++, x[i+1]=-1;
      else if(i==1)
          x[i]=-x[i]-1;
      else
          x[i] = -x[i] + (x[i-1]++ < 0 ? -1 : 1);
    }
    return 0;
}

GEN
gchar_next(GEN gc, GEN chi, long flag)
{
    pari_sp av = avma;
    long prim = 0;
    GEN index, hnf;
    if (chi == NULL)
    {
        /* return 1 */
        long n;
        check_gchar_group(gc);
        n = nbrows(gchar_get_basis(gc));
        index = cgetg(n + 1, t_VECSMALL);
        for (; n > 0; index[n--] = 0);
    }
    else
    {
        check_gchar_compat(gc, chi);
        index = gcopy(gchar_get_num(chi));
        hnf = gchar_get_hnfzero(gc);
        do {
            lattice_next(index, hnf);
            /* TODO: compute conductor */
            prim = 1;
        } while (!flag && !prim);
    }
    /* wrap into char */
    chi = cgetg(3 + 1, t_VEC);
    gchar_get_expo(chi) = gmul(vecsmall_to_vec(index), gchar_get_basis(gc));
    gchar_get_num(chi) = index;
    gchar_get_cond(chi) = cgetg(1, t_VECSMALL);
    return gerepilecopy(av, chi);
}
