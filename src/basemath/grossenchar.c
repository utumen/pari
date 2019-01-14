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
  localstar: represent (Z_F/m)^* . {+-1}^r + generators of U_{i-1}(p)/U_i
  structure:
    - [ sprk for p^k | m ] , size np
    - [ Ufil_p for p | m ], size np
    - m_oo, t_VECSMALL of size nci <= r1 (indices of real places)

  where Ufil_p = [ Mat([gen[j], t_COL of size ncp]_j) ]_{1<=i<=k}
*/

#define gchar_get_basis(gc)   gel(gc, 1)
#define gchar_get_bnf(gc)     gel(gc, 2)
#define gchar_get_zm(gc)      gel(gc, 3)
#define gchar_get_S(gc)       gel(gc, 4)
#define gchar_get_valS(gc)    gel(gc, 5)
#define gchar_get_mat(gc)     gel(gc, 6)
#define gchar_get_nalg(gc)    itos(gel(gc, 7))
#define GC_LENGTH             7

#define gchar_get_r1(gc)      itos(member_r1(gchar_get_bnf(gc)))
#define gchar_get_r2(gc)      itos(member_r2(gchar_get_bnf(gc)))
#define gchar_get_cyc(gc)     locs_get_cyc(gchar_get_zm(gc))
#define gchar_get_nc(gc)      lg(gchar_get_cyc(gc)) - 1
#define gchar_get_ns(gc)      lg(gchar_get_S(gc))-1
#define gchar_get_nm(gc)      lg(gchar_get_basis(gc))-1

/* a character is either a t_VECSMALL (expo) or a t_VEC (coeff * invm) */
#define gchar_get_num(c)   gel(c, 1)
#define gchar_get_expo(c)  gel(c, 2)

static GEN
locs_get_cyc(GEN locs) { return gel(locs,1); }
static GEN
locs_get_Lsprk(GEN locs) { return gel(locs,2); }
static GEN
locs_get_Lgenfil(GEN locs) { return gel(locs,3); }
/* pr dividing the modulus N of locs, 0 <= i < v_pr(N)
 * return a t_MAT whose columns are the logs
 * of generators of U_i(pr)/U_{i+1}(pr). */

static GEN
locs_get_famod(GEN locs) { return gmael(locs,4,1); }
static GEN
locs_get_m_infty(GEN locs) { return gmael(locs,4,2); }

#define LOCS_LENGTH 4

/* duplicate of log_gen_pr, up to interface
 * log on sprk of generators of U_{e-1}/U_e(pr) */
static GEN
log_gen_fil(GEN nf, GEN sprk, long e)
{
  long ncp = lg(sprk_get_cyc(sprk))-1;
  GEN A;
  if (e == 1) retmkmat(col_ei(ncp,1));
  else
  {
    GEN G, pr = sprk_get_pr(sprk);
    long i, l;
    if (e == 2)
    {
      GEN A, g, L, L2; sprk_get_AgL2(sprk,&A,&g,&L2); L = gel(L2,1);
      G = gel(L,2); l = lg(G);
    }
    else
    {
      GEN perm = pr_basis_perm(nf,pr), PI = nfpow_u(nf, pr_get_gen(pr), e-1);
      l = lg(perm);
      G = cgetg(l, t_VEC);
      if (typ(PI) == t_INT)
      { /* zk_ei_mul doesn't allow t_INT */
        long N = nf_get_degree(nf);
        gel(G,1) = addiu(PI,1);
        for (i = 2; i < l; i++)
        {
          GEN z = col_ei(N, 1);
          gel(G,i) = z; gel(z, perm[i]) = PI;
        }
      }
      else
      {
        gel(G,1) = nfadd(nf, gen_1, PI);
        for (i = 2; i < l; i++)
          gel(G,i) = nfadd(nf, gen_1, zk_ei_mul(nf, PI, perm[i]));
      }
    }
    A = cgetg(l, t_MAT);
    for (i = 1; i < l; i++)
      gel(A,i) = log_prk(nf, gel(G,i), sprk, NULL);
    return A;
  }
}

static GEN
compute_Lcyc(GEN Lsprk, GEN moo) {
  long len, i;
  GEN Lcyc;
  len = lg(Lsprk)+lg(moo)-1;
  Lcyc = cgetg(len,t_VEC);
  for (i=1; i < lg(Lsprk); i++)
    gel(Lcyc,i) = sprk_get_cyc(gel(Lsprk,i));
  for(i=lg(Lsprk); i < len; i++)
    gel(Lcyc,i) = gen_2;
  return Lcyc;
}

/* mod = [ factor(m_f), m_oo ] */
static GEN
localstar(GEN nf, GEN mod)
{
  pari_sp av = avma;
  long ip, e, k;
  GEN Lcyc, cyc, Lsprk, Lgenfil, moo, famod, Lpr, Lk, sprk;
  nf = checknf(nf);
  famod = gel(mod,1);
  Lpr = gel(famod,1);
  Lk = gel(famod,2);
  moo = gel(mod,2);
  //pari_printf("localstar:\nfamod=%Ps\nmoo=%Ps\n",famod,moo);

  Lsprk = cgetg(lg(Lpr), t_VEC);
  Lgenfil = cgetg(lg(Lpr), t_VEC);
  for(ip = 1; ip < lg(Lpr); ip++)
  {
    k = itos(gel(Lk,ip));
    //pari_printf("ip=%d\npr=%Ps\nk=%d\n", ip, gel(Lpr,ip), k);
    sprk = log_prk_init(nf, gel(Lpr,ip), k, NULL);
    //pari_printf("sprk initialised\n");
    gel(Lsprk,ip) = sprk;
    gel(Lgenfil,ip) = cgetg(k+1, t_VEC);
    for(e = 1; e <= k; e++)
    {
      //pari_printf("  e=%d\n", e);
      gmael(Lgenfil, ip, e) = log_gen_fil(nf, sprk, e);
      //pari_printf("  U_{e-1}/U_e computed\n");
    }
    //pari_printf("filtration computed\n");
  }
  Lcyc = compute_Lcyc(Lsprk, moo);
  if (lg(Lcyc) > 1)
      cyc = shallowconcat1(Lcyc);
  else
      cyc = cgetg(1, t_VEC);
  //pari_printf("Lcyc: %Ps\n", Lcyc);
  return gerepilecopy(av, mkvec4(cyc, Lsprk, Lgenfil, mod));
}

/* log_prk(alpha*pi_pr^{-v_pr(alpha)}), sign(sigma(alpha)) */
static GEN
locallog(GEN nf, GEN locs, GEN alpha)
{
  pari_sp av = avma;
  long ip,i;
  GEN Lsprk, moo, loga, g, e, sprk, pr, sgn;
  nf = checknf(nf);
  Lsprk = locs_get_Lsprk(locs);
  moo = locs_get_m_infty(locs);
  loga = cgetg(lg(Lsprk)+1, t_VEC);
  for(ip = 1; ip < lg(Lsprk); ip++)
  {
    sprk = gel(Lsprk, ip);
    pr = sprk_get_pr(sprk);
    g = mkvec2(alpha, pr_get_gen(pr));
    e = mkvec2(gen_1, stoi(-nfval(nf,alpha,pr)));
    gel(loga, ip) = famat_zlog_pr(nf, g, e, sprk, NULL);
  }
  sgn = nfeltsign(nf, alpha, moo);
  for (i=1; i<lg(sgn); i++)
  {
    if (signe(gel(sgn,i))>0)    gel(sgn,i) = gen_0;
    else                        gel(sgn,i) = gen_1;
  }
  settyp(sgn,t_COL);
  gel(loga, lg(Lsprk)) = sgn;
  return gerepilecopy(av, shallowconcat1(loga));
}

/* (log|x^sigma|/norm, arg(x^sigma))/2*Pi */
GEN
nfembedlog(GEN bnf, GEN x, long prec)
{
  pari_sp av = avma;
  GEN norm, emb, args, logs, nf;
  long k, r1, r2;
  nf = bnf_get_nf(bnf);
  r1 = nf_get_r1(nf), r2 = nf_get_r2(nf);
  norm = gabs(nfnorm(bnf, x), prec);
  norm = gdivgs(glog(norm, prec), r1+2*r2);
  emb = nfeltembed(nf, x, NULL, prec);
  emb = shallowtrans(emb);
  logs = glog(gabs(emb,prec), prec);
  for (k=1;k<=r1+r2;k++)
      gel(logs,k) = gsub(gel(logs,k),norm);
  for (k=r1+1;k<=r1+r2;k++)
      gel(logs,k) = gmul2n(gel(logs,k),1);
  if (!r2) return gerepilecopy(av, gdiv(logs, Pi2n(1,prec)));
  args = garg(vecslice(emb,r1+1,r1+r2),prec);
  logs = shallowconcat(logs, args);
  return gerepilecopy(av, gdiv(logs, Pi2n(1,prec)));
}

static GEN
gchar_Sval(GEN nf, GEN S, GEN x)
{
  GEN res = cgetg(lg(S),t_COL);
  long i;
  for (i=1; i<lg(S); i++)
    gel(res, i) = stoi(nfval(nf,x,gel(S,i)));
  return res;
}

/* discretelog(x mod m) */
GEN
gchar_logm(GEN bnf, GEN zm, GEN x)
{
  pari_sp av = avma;
  return gerepilecopy(av,locallog(bnf,zm,x));
}

static GEN
gchar_nflog(GEN bnf, GEN zm, GEN S, GEN x, long prec)
{
    return shallowconcat1(mkvec3(gchar_Sval(bnf,S,x),gchar_logm(bnf,zm,x),nfembedlog(bnf,x,prec)));
}

GEN
matvaluations(GEN bnf, GEN S, GEN clgen)
{
    long i, j, ni, nj;
    GEN m;
    pari_sp av = avma;
    ni = lg(S) - 1;
    nj = lg(clgen) - 1;
    m = zeromatcopy(ni, nj);
    for(i=1;i<=ni;i++)
    for(j=1;j<=nj;j++)
        gcoeff(m,i,j) = stoi(idealval(bnf, gel(clgen, j), gel(S, i)));
    return gerepilecopy(av, m);
}

/*******************************************************************/
/*                                                                 */
/*                        CHARACTER GROUP                          */
/*                                                                 */
/*******************************************************************/

/* embed v in vector of length size, shifted to the right */
static GEN
embedcol(GEN v, long size, long shift)
{
    long k;
    GEN w = zerocol(size);
    for(k=1;k<lg(v);k++) gel(w, shift+k) = gel(v,k);
    return w;
}

/* write exact rationals from real approximation, in place.
   prec is used to check we do not squash non int
 */
static void
shallow_clean_rat(GEN v, long k0, long k1, GEN den, long bitprec)
{
    long k, e;
    for(k=k0; k<=k1; k++)
    {
        GEN rnd = grndtoi(gmul(gel(v, k), den),&e);
        if (DEBUGLEVEL>1) pari_printf("[%Ps*%Ps=%Ps",gel(v,k),den,rnd);
        if (DEBUGLEVEL>1) pari_printf("..e=%ld|prec=%ld]",e,bitprec);
        if (e > -10)
            pari_err_BUG("gcharinit, non rational entry");
        gel(v, k) = gdiv(rnd,den);
    }
}

/*
 lower-left hnf on subblock m[r0+1..r0+nr, c0+1..c0+nc]
 return base change matrix U
 */
static GEN
hnf_block(GEN m, long r0, long nr, long c0, long nc)
{
    GEN block, den, hnf, u, uu;
    long nm = lg(m)-1, k;
    pari_sp av = avma;
    block = matslice(m, r0+1, r0+nr, c0+1, c0+nc);
    den = denominator(block, NULL);
    block = gmul(block, den);

    /* maybe remove? */
    block = gtrans(block);
    vecreverse_inplace(block);
    block = gtrans(block);
    /* end maybe remove */

    hnf = hnfall(block);
    u = gel(hnf, 2);
    vecreverse_inplace(u);
    uu = matid(nm);
    /* embed in matid */
    for(k=1; k <= nc; k++)
        gel(uu,c0+k) = embedcol(gel(u,k),nm,c0);
    return gerepilecopy(av, uu);
}

static GEN
lll_block(GEN m, long r0, long nr, long c0, long nc)
{
    GEN block, u, uu;
    long nm = lg(m)-1, k;
    pari_sp av = avma;
    block = matslice(m, r0+1, r0+nr, c0+1, c0+nc);

    u = lll(block);
    /* embed in matid */
    uu = matid(nm);
    for(k=1; k <= nc; k++)
        gel(uu,c0+k) = embedcol(gel(u,k),nm,c0);
    return gerepilecopy(av, uu);
}

/* insert a column at index i, no copy */
static GEN
shallowmatinsert(GEN m, GEN x, long i)
{
    long k, n = lg(m);
    GEN mm = cgetg(n+1,t_MAT);
    for (k=1; k < i; k++)
        gel(mm, k) = gel(m, k);
    gel(mm, i) = x;
    for (k=i; k < n; k++)
        gel(mm, k+1) = gel(m, k);
    return mm;
}

static GEN
vec01(long n, long k1, long k2)
{
    long k;
    GEN C = zerocol(n);
    for(k=k1;k<=k2;k++)
        gel(C, k) = gen_1;
    return C;
}

/* select cm embeddings
 * return a matrix */
GEN
cm_select(GEN bnf, GEN cm, long prec)
{
    long nc, r2, d_cm, r_cm, c, i, j;
    GEN emb, keys, v, nf, m_sel;
    pari_sp av = avma;
    nf = bnf_get_nf(bnf);
    r2 = nf_get_r2(nf);
    /* degree of the cm field */
    d_cm = poldegree(minpoly(basistoalg(nf,cm),-1),-1);
    if(d_cm % 2)
        pari_err(e_MISC,"not a CM field");
    /* nb of clusters */
    nc = d_cm / 2;
    r_cm = poldegree(nf_get_pol(nf),-1) / d_cm; /* nb by cluster */
    if(nc * r_cm != r2)
        pari_err(e_MISC,"not a CM field");
    /* group complex embeddings */
    emb = nfeltembed(bnf, cm, NULL, prec);
    /* sort */
    keys = gadd(gmul(mppi(prec), greal(emb)), gabs(gimag(emb), prec));
    v = vecsort0(keys, NULL, 1);

    /* selection matrix */
    m_sel = zeromatcopy(nc, r2);
    for(j=1,c=1; c<=nc; c++)
    {
        int ref = gsigne(gimag(gel(emb, v[j])));
        gcoeff(m_sel, c, v[j]) = gen_1;
        j++;
        for(i=2;i<=r_cm;i++)
        {
            int s = gsigne(gimag(gel(emb, v[j])));
            gcoeff(m_sel, c, v[j]) = (s == ref) ? gen_1 : gen_m1;
            j++;
        }
    }
    return gerepilecopy(av, m_sel);
}

static GEN
gchar_mat_dual(GEN mm, long ns, long nc, long r1, long r2, long nm, GEN cm)
{
  /* blockwise invert: should be more stable */
  GEN A, B, C;

  if (0 && cm)
  {
    /* shape [0,A;B,C]^-1 = [-B\C/A,1/B;1/A,0] */
    A = matslice(mm, ns+nc+1, ns+nc+r2, ns+nc+r2+1, nm);
    if (DEBUGLEVEL>1) pari_printf("arg matrix [%ld..%ld,%ld..%ld] %Ps\n",ns+nc+1, ns+nc+r2, ns+nc+r2+1, nm, A);
    A = RgM_inv(matslice(mm, ns+nc+1, ns+nc+r2, ns+nc+r2+1, nm));
    if (DEBUGLEVEL>1) pari_printf("arg inverse %Ps\n",A);
    B = RgM_inv(matslice(mm, ns+nc+r2+1, nm, ns+nc+1, ns+nc+r2));
    if (DEBUGLEVEL>1) pari_printf("log inverse %Ps\n",B);
    C = matslice(mm, ns+nc+r2+1, nm, ns+nc+r2+1, nm);
    A = matconcat(mkmat22(gneg(gmul(B,gmul(C,A))), B, A, gen_0));
    if (DEBUGLEVEL>1) pari_printf("arch inverse %Ps\n",A);
  }
  else
  {

    /* shape [A,C;0,B]^-1 = [1/A,-A\C/B;0,1/B] */
    A = RgM_inv(matslice(mm, ns+nc+1, ns+nc+r1+r2,
                ns+nc+1, ns+nc+r1+r2));
    if (DEBUGLEVEL>1) pari_printf("central inverse %Ps\n",A);
    if (r2)
    {
      B = matslice(mm, nm - r2+1, nm,
              nm-r2+1, nm);
      if (DEBUGLEVEL>1) pari_printf("B block %Ps\n",B);
      B = RgM_inv(B);
      if (DEBUGLEVEL>1) pari_printf("inverted %Ps\n",B);
      C = matslice(mm, ns+nc+1, ns+nc+r1+r2,
              ns+nc+r1+r2+1, nm);
      if (DEBUGLEVEL>1) pari_printf("upper right block %Ps\n",C);
      A = matconcat(mkmat22(A, gneg(gmul(A,gmul(C,B))), gen_0, B));
      if (DEBUGLEVEL>1) pari_printf("invert r2 block %Ps\n",A);
    }
  }
  if (ns+nc)
  {
    B = A;
    A = RgM_inv(matslice(mm, 1, ns+nc,
                             1, ns+nc));
    C = matslice(mm, 1, ns+nc, ns+nc+1, nm);
    A = matconcat(mkmat22(A, gneg(gmul(A,gmul(C,B))), gen_0, B));
    if (DEBUGLEVEL>1) pari_printf("invert torsion block %Ps\n",A);
  }

  return A;
}

GEN
gcharinit(GEN bnf, GEN mod, GEN cm, long prec)
{
  pari_sp av = avma;
  GEN nfs, zm, zmcyc, clgen, S, valS, sfu, sunits, fu;
  GEN fa2, archp, z, m, v0, mm, m_inv = NULL, C, gc, cyc;
  GEN c;
  long n, k, r1, r2, ns, nc, nf, nm;
  long order, ncm=0;

  /* impose that we have fundamental units */
  bnf = bnfinit0(bnf, 1, NULL, prec);
  //pari_printf("bnf.pol = %Ps\n", nf_get_pol(bnf_get_nf(bnf)));
  //pari_printf("bnf recomp\n");

  /* Dirichlet group + make sure mod contains archimedean places */
  mod = check_mod_factored(bnf,mod,NULL,&fa2,&archp,NULL);
  //pari_printf("mod = %Ps\n", mod);
  //pari_printf("moo = %Ps\n", mkvec2(fa2,archp));
  zm = localstar(bnf, mkvec2(fa2,archp));
  zmcyc = locs_get_cyc(zm);
  //pari_printf("localstar computed\n");

  /* set of primes S */
  clgen = bnf_get_gen(bnf);
  S = gel(idealfactor(bnf, idealfactorback(bnf,clgen,NULL,0)),1);
  //pari_printf("S\n");

  /* valuations of generators */
  valS = matvaluations(bnf, S, clgen);
  //pari_printf("valS\n");

  /* S-units */
  sfu = bnfsunit(bnf,S,prec);
  sunits = gel(sfu,1);
  //pari_printf("sfu\n");

  /* fundamental units */
  fu = bnf_get_fu(bnf);
  //pari_printf("fu\n");

  /* root of unity */
  order = bnf_get_tuN(bnf);
  z = bnf_get_tuU(bnf);
  //pari_printf("tu\n");

  nfs = bnf_get_nf(bnf);
  nf_get_sign(nfs, &r1, &r2);
  n = r1+2*r2;
  ns = lg(S) - 1;
  nf = r1+r2-1;
  nc = lg(zmcyc) - 1;
  nm = ns+nc+n; // ns + nc + r1 + r2 + r2
   
  /* recompute until right precision */
  c = getrand();
  while (1) {

    pari_sp av1 = avma;
    long bitprec = prec2nbits(prec);

    /* a) make big matrix */

    if (DEBUGLEVEL>2) pari_printf("start matrix m\n");
    m = cgetg(nm + 1, t_MAT);
    for(k=1;k<=ns;k++) /* Lambda_S, s-units */
        gel(m, k)      = gchar_nflog(bnf,zm,S,gel(sunits,k),prec);
    for(k=1;k<=nf;k++) /* Lambda_f, fundamental units */
        gel(m,ns+k)    = gchar_nflog(bnf,zm,S,gel(fu,k),prec);
    for(k=1;k<=nc;k++) /* Gamma, structure of (Z/m)* */
    {
        C = zerocol(nm);
        gel(C, ns+k) = gel(zmcyc, k);
        gel(m, ns+nf+k) = C;
    }
                       /* zeta, root of unity */
    gel(m, ns+nf+nc+1) = gchar_nflog(bnf,zm,S,z,prec);
    shallow_clean_rat(gel(m, ns+nf+nc+1), 1, nm, stoi(order), bitprec);
    for(k=1;k<=r2;k++) /* embed Z^r_2 */
    {
        C = zerocol(nm);
        gel(C, ns+nc+r1+r2+k) = gen_1;
        gel(m, ns+nf+nc+1+k) = C;
    }
  
    if (DEBUGLEVEL>1) { pari_printf("matrix m ="); outmat(gcopy(m)); }

    /* b) do HNF reductions */

    if (nc)
    {
        /* keep steps 1&2 to make sure we have zeta_m */
        m = gmul(m, hnf_block(m, ns,nc, ns+nf,nc+1));
        if (DEBUGLEVEL>2) { pari_printf("step 1 ->"); outmat(m); }
        m = gmul(m, hnf_block(m, ns,nc, ns,nf+nc));
        if (DEBUGLEVEL>2) { pari_printf("step 2 ->"); outmat(m); }
    }
    if (r2)
    {
      m = gmul(m, hnf_block(m, ns+nc+r1+r2,r2, ns+nc+r1+r2-1,r2+1));
      if (DEBUGLEVEL>2) { pari_printf("step 3 ->"); outmat(m); }
    }
    /* remove last column */
    setlg(m, nm);
    if (DEBUGLEVEL>2) { pari_printf("remove last col ->"); outmat(m); }
  
    if (cm)
    {
        GEN v, Nargs;
        /* reduce on Norm arguments */
        v = cm_select(bnf, cm, prec);
        if (DEBUGLEVEL>2) { pari_printf("cm_select ->"); outmat(v); }
        ncm = nbrows(v);
        Nargs = gmul(v, rowslice(m, nc+ns+r1+r2+1, nm));
        if (DEBUGLEVEL>2) { pari_printf("Nargs ->"); outmat(Nargs); }
        Nargs = ground(gmulgs(Nargs, 2 * order));
        if (DEBUGLEVEL>2) { pari_printf("rounded Nargs ->"); outmat(Nargs); }
        m = gmul(m, hnf_block(Nargs, 0, ncm, ns+nc, r1+2*r2-1));
        if (DEBUGLEVEL>2) { pari_printf("after cm reduction ->"); outmat(m); }
    }
  
    /* apply LLL on Lambda_m */
    /*
    m = gmul(m, lll_block(m, ns+nc,r1+2*r2, ns+nc, r1+r2-1));
    if (DEBUGLEVEL>1) { pari_printf("after LLL reduction ->"); outmat(m); }
    */
  
 
    /* c) transpose inverse */

    /* insert v0 at column ns+nc+r1+r2, or last column if cm */
    v0 = vec01(nm, ns+nc+1, ns+nc+r1+r2);
    mm = cm ? shallowmatinsert(m, v0, nm) : shallowmatinsert(m, v0, ns+nc+r1+r2);
    if (DEBUGLEVEL>1) { pari_printf("add v0 ->"); outmat(mm); }
 
    mm = gtrans(mm);
    if (DEBUGLEVEL>2) { pari_printf("transposed ->"); outmat(mm); }
  
    //pari_printf("norm: %Ps", gnorml2(gmul(mm,ginv(mm))));
  
  #if 1
    m_inv = RgM_inv(mm);
  #else
    m_inv = gchar_mat_dual(mm, ns, nc, r1, r2, nm, cm);
  #endif
    if (!m_inv)
        goto PRECPB;
  
    if (DEBUGLEVEL>1) { pari_printf("inverse: %Ps\n",m_inv);}
  
    /* remove v0 */
    m_inv = cm ? vecsplice(m_inv, nm) : vecsplice(m_inv, nm-r2);
    if (DEBUGLEVEL>1) { pari_printf("v0 removed"); outmat(m_inv); }

    m_inv = gtrans(m_inv);

    if (gexpo(gmul(gnorml2(m_inv),gnorml2(gsub(gmul(m_inv, m),gen_1)))) > -bitprec+10)
        goto PRECPB;
  
    /* d) clean rationals */
  
    if (nc)
    {
        /* reduce mod exponent of the group, TODO could reduce on each component */
        long k;
        GEN expo = glcm0(zmcyc,NULL);
        for(k=1;k<=nc;k++)
            shallow_clean_rat(gel(m_inv, ns+k), 1, nm - 1, /*zmcyc[k]*/ expo, bitprec);
    }
    if (DEBUGLEVEL>1) { pari_printf("cyc cleaned"); outmat(gtrans(m_inv)); }
    if (cm)
    {
        long i, j, k;
        for(k=1;k<=r2;k++) shallow_clean_rat(gel(m_inv,nm-k+1),1,nm-1,gen_1,bitprec);
        for(i=1;i<=r1+r2;i++)
            for(j=1;j<=ncm;j++)
                gcoeff(m_inv,ns+nc+j,ns+nc+i) = gen_0;
    }
    //m_inv = gtrans(m_inv);
    if (DEBUGLEVEL>1) { pari_printf("cm cleaned"); outmat(gtrans(m_inv)); }

    /* enough precision? */
    /* use |B - A^(-1) | << |B|.|Id-B*A| */

    break; /* done */

PRECPB:
    m_inv = NULL;
    prec = precdbl(prec);
    if (DEBUGLEVEL) pari_warn(warnprec,"gcharinit",prec);
    set_avma(av1); bnf = bnfnewprec_shallow(bnf,prec); setrand(c);
  }

  /* normalize characters */
  for(k = 1; k <= ns+nc; k++)
      gel(m_inv, k) = gfrac(gel(m_inv, k));

  /* reduce torsion */
  cyc = cgetg(ns+nc+1, t_VECSMALL);
  if (nc+ns)
  {
      long k;
      m_inv = gtrans(m_inv);
      /* TODO: SNF reduce instead */
      for(k = 1; k <= ns+nc; k++)
      {
          GEN d;
          d = denominator(gel(m_inv, k), NULL);
          cyc[k] = itou(d);
      }
      m_inv = gtrans(m_inv);
  }
  if (DEBUGLEVEL>1) { pari_printf("after cyc"); outmat(gtrans(m_inv)); }

  gc = mkvecn(GC_LENGTH, m_inv, bnf, zm, S, valS, m, stoi(ncm));

  return gerepilecopy(av, gc);
}

void
check_localstar(GEN x)
{
  if (typ(x) != t_VEC || lg(x) != LOCS_LENGTH + 1)
     pari_err_TYPE("char group", x);
  /* FIXME: check components once settled */
}

void
check_gchar_group(GEN gc)
{
    if (typ(gc) != t_VEC || lg(gc) != GC_LENGTH + 1)
        pari_err_TYPE("char group", gc);
    if (typ(gchar_get_cyc(gc)) != t_VEC
      ||typ(gchar_get_basis(gc)) != t_MAT
      ||typ(gchar_get_mat(gc)) != t_MAT)
        pari_err_TYPE("gchar group", gc);
    checkbnf(gchar_get_bnf(gc));
    check_localstar(gchar_get_zm(gc));
}

/* basis of algebraic characters  */
GEN
gchar_algebraic(GEN gc)
{
  long ns, nc, nm, r2, nalg, k;
  GEN basis, basis_alg, args, ker, m, w, alg_basis, fin_basis;
  pari_sp av = avma;

  nalg = gchar_get_nalg(gc);
  basis = gchar_get_basis(gc);
  nm = lg(basis) - 1;
  if (!nalg)
      return zeromat(0,nm+1);

  ns = gchar_get_ns(gc);
  nc = gchar_get_nc(gc);
  r2 = gchar_get_r2(gc);

  /* lattice of algebraic characters */
  basis_alg = rowslice(basis,ns+nc+1, ns+nc+nalg);

  if (r2 == 1)
  {
    /* no parity condition */
    alg_basis = basis_alg;
  }
  else
  {
    /* select argument block */
    args = vecslice(basis_alg,nm-r2+1,nm);
    m = cgetg(r2, t_MAT);
    for(k=1; k<r2; k++)
        gel(m,k) = gsub(gel(args,k+1),gel(args,1));
    ker = matkermod(m,gen_2,NULL);
    m = hnfmodid(ker,gen_2);

    alg_basis = gmul(gtrans(m), basis_alg);
  }

  /* add weight to infinite order characters */
  w = gdivgs(gmodgs(gel(alg_basis,nalg), 2),2);
  alg_basis = matconcat(mkvec2(alg_basis, w));
  /* finite order characters have weight 0 */
  fin_basis = matconcat(mkvec2(rowslice(basis,1,ns+nc),gen_0));
  /* add weight character */
  w = vec_ei(nm+1,nm+1);
  basis = matconcat(mkcol3(fin_basis,alg_basis,w));
  return gerepilecopy(av, basis);
}

/*********************************************************************/
/*                                                                   */
/*                          CHARACTERS                               */
/*                                                                   */
/*********************************************************************/

static int
gchar_is_number(GEN gc, GEN chi)
{
    return (typ(chi) == t_VECSMALL &&
            lg(chi)-1 == nbrows(gchar_get_basis(gc)));
}

static int
gchar_is_expo(GEN gc, GEN chi)
{
    return (typ(chi) == t_VEC &&
            (lg(chi) == lg(gchar_get_basis(gc)) ||
             lg(chi) == lg(gchar_get_basis(gc))+1));
}

/* check gchar is compatible, do not normalize (see gchar_normalize) */
static GEN
check_gchar(GEN gc, GEN chi)
{
    GEN basis;
    check_gchar_group(gc);
    basis = gchar_get_basis(gc);
    if (gchar_is_number(gc,chi))
        return gmul(vecsmall_to_vec(chi),basis);
    else if (gchar_is_expo(gc,chi))
        return chi;
    else
        pari_err_TYPE("gchar", chi);
    return NULL;
}

/* receive a char and return the normalized exponent part (forget the number)  */
static GEN
gchar_normalize(GEN gc, GEN chi, GEN * w2)
{
    long i, ns, nc, nm, lc;
    chi = check_gchar(gc,chi);
    ns = gchar_get_ns(gc);
    nc = gchar_get_nc(gc);
    nm = gchar_get_nm(gc);
    lc = lg(chi) - 1;
    if (lc <= nm)
    {
        if (w2) *w2 = gen_0;
        chi = gtovec0(chi,nm);
    }
    else if (lc == nm+1)
    {
        if (w2) *w2 = gel(chi, nm+1);
        chi = vecslice(chi,1,nm);
    }
    else
        pari_err_TYPE("gchar", chi);
    /* take exponents mod Z */
    for (i = 1; i <= ns+nc; i++)
        gel(chi,i) = gfrac(gel(chi,i));
    return chi;
}

/* chip has ncp = #zm[1][i].cyc components */
static GEN
conductor_expo_pr(GEN nf, GEN gens_fil, GEN chip)
{
    long i;
    for (i = lg(gens_fil) - 1; i > 0; i--)
    {
        long j;
        GEN gens = gel(gens_fil, i);
        for (j = 1; j < lg(gens); j++)
        {
            GEN v = gmul(chip, gel(gens, j));
            if (denom_i(v) != gen_1)
                return stoi(i);
        }
    }
    return gen_0;
}

/* assume chi as exponents */
static GEN
gchar_conductor_f(GEN gc, GEN chi)
{
    GEN nf, zm, expo, Lsprk, ufil, famod;
    long i, np, ns, ic;
    pari_sp av = avma;
    nf = checknf(gchar_get_bnf(gc));
    if (gchar_get_nc(gc) == 0)
        return gen_1;
    zm = gchar_get_zm(gc);
    ns = gchar_get_ns(gc);
    Lsprk = locs_get_Lsprk(zm);
    ufil = locs_get_Lgenfil(zm);
    famod = locs_get_famod(zm);
    np = lg(Lsprk) - 1;
    expo = cgetg(np + 1, t_VEC);
    for (i = 1, ic = ns; i <= np ; i++)
    {
        long ncp;
        GEN sprk, gens, chip;
        sprk = gel(Lsprk, i);
        gens = gel(ufil, i);
        ncp = lg(sprk_get_cyc(sprk)) - 1;
        chip = vecslice(chi, ic + 1, ic + ncp);
        gel(expo, i) = conductor_expo_pr(nf, gens, chip);
        ic += ncp;
    }
    famod = mkmat2(gel(famod,1),expo);
    return gerepilecopy(av, idealfactorback(nf, famod, NULL, 0)); /* red = 0 */
}

/* ={sigma} s.t. k_sigma = 1 */
static GEN
gchar_conductor_oo(GEN gc, GEN chi)
{
    long ns, nc, noo, i;
    GEN k_real, chi_oo, moo, den;
    ns = gchar_get_ns(gc);
    nc = gchar_get_nc(gc);
    moo = locs_get_m_infty(gchar_get_zm(gc));
    noo = lg(moo)-1;
    k_real = vecslice(chi, ns+nc-noo+1, ns+nc);
    chi_oo = zerovec(gchar_get_r1(gc));
    for (i=1; i<=noo; i++)
    {
      den = Q_denom(gel(k_real,i));
      if (den && !equali1(den)) gel(chi_oo, moo[i]) = gen_1;
    }
    return chi_oo;
}

GEN
gchar_conductor(GEN gc, GEN chi)
{
    pari_sp av = avma;
    chi = gchar_normalize(gc, chi, NULL);
    return gerepilecopy(av, mkvec2(gchar_conductor_f(gc, chi), gchar_conductor_oo(gc, chi)));
}

/*******************************************************************/
/*                                                                 */
/*                EVALUATION OF CHARACTERS                         */
/*                                                                 */
/*******************************************************************/

/* complete log of ideal */
GEN
gchar_ideallog(GEN gc, GEN x, long prec)
{
    GEN bnf, zm, val_S, v, vp, alpha, t, arch_log, zm_log;
    pari_sp av = avma;

    bnf = gchar_get_bnf(gc);
    zm = gchar_get_zm(gc);
    val_S = gchar_get_valS(gc);
    t = bnfisprincipal0(bnf, x, nf_GEN);
    v = gel(t, 1); alpha = gel(t, 2);
    /* exponents on primes in S */
    vp = gmul(val_S, v);
    if (DEBUGLEVEL>2) pari_printf("vp %Ps\n", vp);
    arch_log = nfembedlog(bnf,alpha,prec);
    if (DEBUGLEVEL>2) pari_printf("arch log %Ps\n", arch_log);
    zm_log = gchar_logm(bnf,zm,alpha);
    if (DEBUGLEVEL>2) pari_printf("zm_log(alpha) %Ps\n", zm_log);
    return gerepilecopy(av, gconcat1(mkvec3(vp,gneg(zm_log),gneg(arch_log))));
}

GEN
gchar_order(GEN gc, GEN chi)
{
  pari_sp av = avma;
  GEN w2;
  long ns = gchar_get_ns(gc), nc = gchar_get_nc(gc);
  chi = gchar_normalize(gc, chi, &w2);
  if (w2!=gen_0 || !ZV_equal0(vecslice(chi,ns+nc+1,lg(chi)-1)))
  { avma = av; return mkoo(); }
  return gerepilecopy(av,denom_i(vecslice(chi,1,ns+nc)));
}

int
gchar_equal(GEN gc, GEN chi1, GEN chi2)
{
    GEN w2, chi = gchar_normalize(gc,gsub(chi1,chi2),&w2);
    return (w2 == gen_0) && ZV_equal0(chi);
}

/* if flag = 1 -> value in C, flag = 0 -> value in R/Z */
GEN
gchareval(GEN gc, GEN chi, GEN x, long flag, GEN logx, long prec)
{
    GEN chi0, val, w2, norm = NULL;
    pari_sp av = avma;

    chi0 = gchar_normalize(gc, chi, &w2);
    if (!logx) logx = gchar_ideallog(gc, x, prec);
    val = gmul(chi0, logx);
    val = gsub(val, ground(val));

    if (!gequal0(w2)) norm = idealnorm(gchar_get_bnf(gc), x);

    if (flag)
    {
      val = gexp(mkcomplex(gen_0, gmul(Pi2n(1,prec), val)), prec);
      if (norm) val = gmul(val, gpow(norm, w2, prec));
    }
    else if (norm)
    {
      norm = gdiv(norm, mkcomplex(gen_0, Pi2n(1, prec)));
      val = gadd(val, gmul(w2, glog(norm, prec)));
    }
    if (DEBUGLEVEL>1) pari_printf("char value %Ps\n", val);
    return gerepilecopy(av, val);
}

/* x a vecsmall, next vector of Z^n
 * by lexicographic order mod cyc
 * (+graded by L1 norm on free part)
 * assume positive components on cyc */
long
lattice_next(GEN x, GEN cyc)
{
    long n, nc, i;
    if (typ(x) != t_VECSMALL || (cyc && typ(cyc) != t_VECSMALL))
        pari_err_TYPE2("lattice_next", x, cyc);
    n = lg(x) - 1;
    nc = (cyc == NULL) ? 0 : lg(cyc) - 1;
    /* torsion components */
    for (i = 1; i <= nc; i++)
    {
        x[i]++;
        if (x[i] < cyc[i])
            return 0;
        x[i] = 0;
    }
    /* last character if no free part */
    if (i >= nc && n == nc)
        return 1;
    /* free lattice components */
    i = n - nc;
    if(x[nc+i] < 0)
        x[nc+i]=-x[nc+i];
    else {
      while(i && !x[nc+i]) i--;
      if(i==0)
          x[nc+1]=-1;
      else if(x[nc+i]<0)
          x[nc+i]++, x[nc+i+1]=-1;
      else if(i==1)
          x[nc+i]=-x[nc+i]-1;
      else
          x[nc+i] = -x[nc+i] + (x[nc+i-1]++ < 0 ? -1 : 1);
    }
    return 0;
}

GEN
gchar_next(GEN gc, GEN chi)
{
    pari_sp av = avma;
    long prim = 0;
    GEN index;

    check_gchar_group(gc);
    if (chi == NULL)
    {
        /* return 1 */
        long n;
        n = nbrows(gchar_get_basis(gc));
        index = zero_Flv(n);
    }
    else
    {
        GEN cyc;
        if (! gchar_is_number(gc,chi))
            pari_err_TYPE("gchar_next, need number (as Vecsmall)", chi);
        index = gcopy(chi);
        /* FIXME: completely wrong! */
        cyc = gchar_get_cyc(gc);
        do {
            lattice_next(index, cyc);
            /* TODO: compute conductor */
            prim = 1;
        } while (!prim);
    }
    return gerepilecopy(av, index);
}

/*******************************************************************/
/*                                                                 */
/*                          L FUNCTION                             */
/*                                                                 */
/*******************************************************************/

/* TODO: could merge with vecan_chigen */

/* return x + yz; y != 0; z = 0,1 "often"; x = 0 "often" */
static GEN
gaddmul(GEN x, GEN y, GEN z)
{
  pari_sp av;
  if (typ(z) == t_INT)
  {
    if (!signe(z)) return x;
    if (equali1(z)) return gadd(x,y);
  }
  if (isintzero(x)) return gmul(y,z);
  av = avma;
  return gerepileupto(av, gadd(x, gmul(y,z)));
}

GEN
vecan_gchar(GEN an, long n, long prec)
{
  forprime_t iter;
  pari_sp av = avma;
  GEN gc = gel(an,1);
  GEN chi = gel(an,2);
  GEN nf, N, NZ = NULL, chi0, w2;
  GEN BOUND = stoi(n);
  GEN gp = cgetipos(3), v = vec_ei(n, 1);
  ulong p;

  chi0 = gchar_normalize(gc, chi, &w2);
  //chi0 = gmul(mkcomplex(gen_0, Pi2n(1,prec)), chi0);
  //pari_printf("chi0=%Ps\n",chi0);

  nf = checknf(gchar_get_bnf(gc));
  N = gchar_conductor_f(gc,chi);
  //pari_printf("conductor=%Ps\n",N);
  if (typ(N) == t_INT)
    NZ = N;
  else if (typ(N) == t_VEC)
    NZ = gel(N,1);
  else if (typ(N) == t_MAT)
    NZ = gcoeff(N,1,1);
  else
    pari_err_TYPE("gchar conductor not an ideal",N);

  u_forprime_init(&iter, 2, n);
  while ((p = u_forprime_next(&iter)))
  {
    GEN L;
    long j;
    int check = !umodiu(NZ,p);
    gp[2] = p;
    L = idealprimedec_limit_norm(nf, gp, BOUND);
    for (j = 1; j < lg(L); j++)
    {
      GEN pr = gel(L, j), ch;
      ulong k, q;
      if (check && idealval(nf, N, pr)) continue;
      /* TODO: extract code and use precom sprk */
      ch = gchareval(gc, chi0, pr, 1, NULL, prec);
      //ch = gexp(gmul(chi0,gchar_ideallog(gc, pr, prec)),prec);
      q = upr_norm(pr);
      gel(v, q) = gadd(gel(v, q), ch);
      for (k = 2*q; k <= (ulong)n; k += q)
        gel(v, k) = gaddmul(gel(v, k), ch, gel(v, k/q));
    }
  }
  /* weight, could consider shifting s at eval instead */
  if (w2)
  {
    GEN nw2 = dirpowers(n, w2, prec);
    long j;
    for (j = 1; j < n; j++)
    {
      if (gel(v,j)!=gen_0)
          gel(v, j) = gmul(gel(v,j),gel(nw2,j));
    }
  }
  //pari_printf("[vecan_gchar]\nan = %Ps\n\n",vecslice(v,1,30));
  return gerepilecopy(av, v);
}

GEN
gchar_series(GEN gc, GEN chi, long n, long prec)
{
    return vecan_gchar(mkvec2(gc,chi),n,prec);
}

/* TODO: move to lfunutils, use lfunzeta and lfunzetak */
GEN
lfungchar(GEN gc, GEN chi)
{
  pari_sp av = avma;
  GEN nf, chi0, w2, cond_f, cond_oo, vga_r, vga_c;
  GEN v_phi, v_arg, sig, NN, L;
  long ns, nc, nm, r1, r2;
  nf = checknf(gchar_get_bnf(gc));
  ns = gchar_get_ns(gc);
  nc = gchar_get_nc(gc);
  nm = gchar_get_nm(gc);
  nf_get_sign(nf, &r1, &r2);
  cond_f =  gchar_conductor_f(gc,chi);
  cond_oo = gchar_conductor_oo(gc,chi);
  chi0 = gchar_normalize(gc, chi, &w2);

  NN = mulii(idealnorm(nf, cond_f), absi_shallow(nf_get_disc(nf)));
  /* FIXME: shift by w2 */
  if (equali1(NN)) return gerepileupto(av, lfuncreate(gen_1));
  //if (equali1(NN)) return gerepileupto(av, lfunzeta());
  if (ZV_equal0(chi0)) return gerepilecopy(av, lfuncreate(nf));
  //if (ZV_equal0(chi0)) return gerepilecopy(av, lfunzetak_i(nf));

  /*
  vga_r = vector(r1,k,I*c[ns+nc+k]-w2 + cond_oo[k]);
  vga_c = vector(r2,k,I*c[ns+nc+r1+k]+abs(c[ns+nc+r1+r2+k])/2-w2);
  */
  v_phi = gmul(vecslice(chi, ns+nc+1, ns+nc+r1+r2), gen_I());
  v_arg = gdivgs(gabs(vecslice(chi,ns+nc+r1+r2+1,nm),BITS_IN_LONG), 2);
  vga_r = gadd(vecslice(v_phi, 1, r1), cond_oo);
  vga_c = gadd(vecslice(v_phi, r1+1, r1+r2), v_arg);
  sig = shallowconcat1(mkvec3(vga_r,vga_c,gadd(vga_c,const_vec(r2,gen_1))));

  if (w2 != gen_0)
  {
     long k;
     for (k = 1; k < lg(sig); k++)
         gel(sig, k) = gsub(gel(sig, k), w2);
#define tag(x,t)  mkvec2(mkvecsmall(t),x)
     L = mkvecn(6, tag(mkvec2(gc,chi), t_LFUN_HECKE),
                    gen_1, sig, gaddgs(gmulgs(w2,2),1), NN, gen_0);
  }
  else
      L = mkvecn(6, tag(mkvec2(gc,chi), t_LFUN_HECKE),
                    gen_1, sig, gen_1, NN, gen_0);
  return gerepilecopy(av, L);
}
