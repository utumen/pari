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

/* TODO gchar_ideallog */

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

  gchar = mkvecn(6, zerochar, invM, bnf, zm, sfu, M);

  return gerepilecopy(av, gchar);
}
