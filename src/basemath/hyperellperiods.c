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
#include <math.h>

/*********************************************************************/
/**                                                                 **/
/**                PERIODS OF HYPERELLIPTIC CURVES                  **/
/**               contributed by Pascal Molin (2019)                **/
/**                                                                 **/
/*********************************************************************/

/*
 The periods are the integrals int_{c_i} w_j where
 - w_j = x^j/y dx is a basis of holomorphic differentials
 - c_i = (a_i,b_i) is a symplectic basis of loops

 The method is detailed in
 "Computing period matrices and the Abel-Jacobi map of superelliptic curves"

*/

/*********************************************************************/
/*                                                                   */
/*             Local square roots and integrals                      */
/*                                                                   */
/*********************************************************************/

/*
 Section 3.2.3, eq (5) and (6)

 Local y(x) related to edge [a,b]

 - x = m*(u+u0), u<-[-1,1], u0 = (a+b)/(b-a), m=(b-a)/2
 - g(u) = - m^n.(1-u^2).prod(u-u_i), u_i = (2x_i-b-a)/(b-a)
 - y(x) = C sqrt(1-u^2) g(u)
 - C = I * sqrt(m)^n
 - g(u)= prod sqrt(u-u_i) holomorphic near [-1,1].

 The related period 2*int_a^b x^{k-1}dx/y is
 2 m^k/C * int_-1^1 (u+u0)^{k-1}/g(u) du/sqrt(1-u^2)
*/

/*
 assume -1<= x <= 1,
 compute y~_{a,b}(x)
 u a t_VEC of numbers with *increasing* real(u_i)
 */
GEN
sqrt_pol_def(GEN u, GEN x, long prec)
{
    long k, r=0;
    GEN y = gen_1;
    pari_sp av = avma;
    for (k = 1; k < lg(u); k++)
    {
        GEN uk = gel(u,k);
        uk = signe(gel(uk,1)) > 0 ? r++, gsub(uk, x) : gsub(x,uk);
        y = gmul(y,gsqrt(uk,prec));
    }
    switch (r % 4)
    {
        case 1: y = mulcxI(y); break;
        case 2: y = gneg(y); break;
        case 3: y = mulcxmI(y); break;
        default: break;
    }
    return gerepilecopy(av, y);
}

/*
 Parameters of local integral on edge [a,b]
 I_{a,b}(i) = \int_{-1}^1 u^{i-1}/(sqrt(1-u^2)y_{a,b}(u)) du

 eq. 17 and 18

 e = Vecsmall(i,j), a = roots[i], b = roots[j]
 [ u_i ] local roots u_i = (2x_i-a-b)/(b-a)
 m = (b-a)/2, u0 = (a+b)/(b-a), C = I*m^n/2
 fa = C * g(-1) where g(x) = sqrt_pol_def(u, x)
 fb = C * g(1)

 return [ [ u_i ], m, u0, 2/C, fa, fb ]
*/
GEN
ydata_init(GEN roots, GEN e, long bitprec)
{
    long ia = e[1], ib = e[2], k, l, d = lg(roots)-1;
    long prec = nbits2prec(bitprec);
    GEN a, b, ab, ba, u, cab, fa, fb;
    pari_sp av = avma;
    a = gel(roots, ia);
    b = gel(roots, ib);
    ab = gmul2n(gadd(a,b),-1);
    ba = gmul2n(gsub(b,a),-1);

    u = cgetg(lg(roots)-2, t_VEC);

    for (k = 1, l = 1; k < lg(roots); k++)
    {
        if (k == ia || k == ib)
            continue;
        gel(u, l) = gdiv(gsub(gel(roots, k), ab), ba);
        l++;
    }

    /* reorder real < 0 first */
    //for (k = 1; k < l; k++)
    //   if (signe(greal(u + k))<0)
    //       swap(gel(u, k--),gel(u, --l));
    u = lexsort(u);

    cab = gpowgs(gsqrt(ba,prec),d);
    fa = gmul(gpowgs(gsqrt(gsub(b,a),prec),d), sqrt_pol_def(u,gen_m1,prec));
    fb = gmul(gpowgs(gsqrt(gsub(b,a),prec),d), sqrt_pol_def(u,gen_1,prec));
    fa = gmul(cab, sqrt_pol_def(u,gen_m1,prec));
    fb = gmul(cab, sqrt_pol_def(u,gen_1,prec));
    cab = mulcxI(gdivsg(2,cab));

    return gerepilecopy(av, mkvecn(6, u, ba, gdiv(ab,ba), cab, fa, fb));
}

/*
necessary data to integrate over edge and compute intersections

- tree edge [ tau, [a,b] ]
- [ .., fa, fb ] at components 5 and 6 ]
*/
GEN
ydata_tree(GEN X, GEN tree, long bitprec)
{
    long k;
    GEN data = cgetg(lg(tree),t_VEC);
    for (k = 1; k < lg(tree); k++)
        gel(data, k) = mkvec2(gel(tree,k),ydata_init(X, gmael(tree,k,2), bitprec));
    return data;
}

/*
 Gauss-Chebyshev integration

 - prec, ellipse parameter, size n
 - nodes x = [ cos((2*k+1)Pi/(4n)), 0 <= k < n ]
 - weights w = [1]
 - multiplier m = Pi/n

 return [ bitprec, nodes, weights, w0, multiplier ]

 -> int_{-1}^1 f = m * [ w0 * f(0) + sum_1^n w_k ( f(-xk) + f(xk) ) ]
*/
GEN
gc_init(long n, long prec)
{
    long k;
    GEN z, x, w, m;
    pari_sp av = avma;
    /* force n even? no need */
    //n = (n+1) / 2;
    z = grootsof1(8*n, prec); // FIXME: need only 1/4 of them
    x = cgetg(n + 1, t_VEC);
    //return gerepilecopy(av, vecslice(z, 1, 2 * n));
    for (k = 1; k <= n; k++)
    {
        gel(x, k) = greal(gel(z, 2*k));
        //gel(x, n+1-k) = gimag(gel(z, 2*k+1));
    }
    w = const_vec(n, gen_1);
    m = gdivgs(mppi(prec),2*n);
    return gerepilecopy(av, mkvec5( mkvecsmall(prec), x, w, gen_0, m ));
}

/* de integration, special case hyperelliptic alpha=1/2 */
GEN
de_init_sqrt(GEN h, long n, long prec)
{
  long k;
  GEN x, w, w0, m;
  GEN eh, ieh, pi4ekh, pi4iekh;
  pari_sp av = avma;
  x = cgetg(n + 1, t_VEC);
  w = cgetg(n + 1, t_VEC);
  eh = gexp(h, prec); ieh = ginv(eh);
  pi4ekh = pi4iekh = Pi2n(-2, prec);
  for (k = 1; k <= n; k++)
  {
      GEN pi2sh, pi2ch, exppi2sh, iexppi2sh, shpi2sh, ichpi2sh;
      pi4ekh = gmul(pi4ekh, eh);
      pi4iekh = gmul(pi4iekh, ieh);
      pi2sh = gsub(pi4ekh, pi4iekh);
      pi2ch = gadd(pi4ekh, pi4iekh);
      exppi2sh = gexp(pi2sh, prec);
      iexppi2sh = ginv(exppi2sh);
      shpi2sh = shiftr(gsub(exppi2sh, iexppi2sh),-1);
      ichpi2sh = shiftr(ginv(gadd(exppi2sh, iexppi2sh)),1);
      gel(x, k) = gmul(shpi2sh, ichpi2sh);
      gel(w, k) = gmul(pi2ch, ichpi2sh);
  }
  m = gen_1;
  w0 = Pi2n(-1, prec);
  return gerepilecopy(av, mkvec5( mkvecsmall(prec), x, w, w0, m ));
}
/*
number of points for precision prec on ellipse r
*/
long
gc_cost(GEN r, long bitprec)
{
    double dr = cosh(rtodbl(r));
    return ceil((bitprec*M_LN2+log(2*M_PI/dr)+1) / (4*dr));
}
/*
number of points for precision prec on region tau
*/
#define M_PI24 2.4674011
long
de_cost_sqrt(GEN tau, GEN *h, long bitprec)
{
    double D, r, sinr, xr, yr, phi_r, t_opt, h_opt;
    double m1 = 1, m2 = 1;
    D = bitprec * M_LN2;
    r = rtodbl(tau)*.95;
    sinr = sin(r);
    yr = sqrt(M_PI24*sinr);
    xr = sqrt(yr*yr-M_PI24*sinr*sinr)/tan(r);
    phi_r = 2/cos(yr)+1/sinh(xr);
    t_opt = asinh(2*(D+log(4*m1))/M_PI);
    h_opt = 2*M_PI*r/log(1+2*m2*phi_r*exp(D));
    *h = rtor(dbltor(h_opt), bitprec);
    return ceil(t_opt / h_opt);
}

/* y[k] = sum C_k^i c^(k-i) x[i] */
static GEN
binomial_transform(GEN x, GEN c)
{
    long k,l,n = lg(x)-1;
    pari_sp av = avma;
    GEN y;
    y = leafcopy(x);
    for (k = 2; k <= n; k++)
        for (l = n; l >= k; l--)
            gel(y, l) = gadd(gel(y,l),gmul(c,gel(y,l-1)));
    return gerepilecopy(av,y);
}
/* x[0],c.[x1],c^2x[2]... */
static GEN
geom_shift(GEN x, GEN c)
{
    long k;
    GEN d = gen_1, y = cgetg(lg(x),t_VEC);
    for (k = 1; k < lg(x); k++)
    {
        d = gmul(d,c);
        gel(y, k) = gmul(d, gel(x, k));
    }
    return y;
}
GEN
integral_edge(GEN ydata, long g, GEN intnum, long prec)
{
    long l, n;
    GEN res, u = gel(ydata, 1), ba2 = gel(ydata,2);
    GEN u0 = gel(ydata,3), cab = gel(ydata,4);
    pari_sp av = avma;

    /* 2*n points (0 is not an integration point!) */
    GEN x, w, w0, m;
    x = gel(intnum, 2); w = gel(intnum, 3);
    w0 = gel(intnum, 4); m = gel(intnum, 5);

    n = lg(x) - 1;

    res = zerovec(g);

    /* central point ? */
    gel(res, 1) = gdiv(w0,sqrt_pol_def(u, gen_0, prec));

    for (l = 1; l <= n; l++)
    {
        GEN yinv, xl, v1, v2;
        xl = gel(x, l);
        /* on +x */
        yinv = ginv(sqrt_pol_def(u, xl, prec));
        /* differentials x^k/y */
        v1 = gpowers0(xl,g-1,yinv);
        /* same on -x */
        xl = gneg(xl);
        yinv = ginv(sqrt_pol_def(u, xl, prec));
        v2 = gpowers0(xl,g-1,yinv);

        /* add to integral */
        res = gadd(res, gmul(gel(w, l), gadd(v1,v2)));
        if (gc_needed(av, 3))
            res = gerepilecopy(av, res);
    }
    /* multiply by m * Cab */
    res = gmul(res,gmul(m,cab));
    //output(res);
    /* mul by ba2^k and shift by u0 */
    res = binomial_transform(res,u0);
    //output(res);
    res = geom_shift(res, ba2);
    //res = geom_shift(res, gdiv(ba2,gen_I()));
    //output(res);
    settyp(res, t_COL);
    return gerepilecopy(av, res);
}

GEN
integrals_tree(GEN ydata, long g, long bitprec)
{
    GEN gc = NULL, mat, s;
    long n = 0, k, prec = nbits2prec(bitprec);
    pari_sp av = avma;
    pari_timer ti;

    mat = cgetg(lg(ydata), t_MAT);
    /* sort integrals hardest first */
    s = vecsort0(ydata,mkvecsmall(1),1);
    if (DEBUGLEVEL)
        timer_start(&ti);
    for (k = 1; k < lg(ydata); k++)
    {
        long nk = gc_cost(gmael3(ydata,s[k],1,1), bitprec);
        /* recompute cheaper integration scheme? */
        if (nk > n || n > 1.3 * nk)
        {
            pari_warn(warner,"compute %ld integration points", nk);
            gc = gc_init(nk, prec);
            n = nk;
        }
        gel(mat, s[k]) = integral_edge(gmael(ydata,s[k],2),g,gc,prec);
        if (DEBUGLEVEL)
        {
            GEN e = gmael3(ydata,s[k],1,2);
            timer_printf(&ti,"integral [%ld->%ld], %ld points", e[1], e[2], nk);
        }
    }
    return gerepilecopy(av, mat);
}

/*********************************************************************/
/*                                                                   */
/*              Integrals along minimum spanning tree                */
/*                                                                   */
/*********************************************************************/

/* gauss-chebyshev distance
 (ellipse excentricity) e = (|c-a| + |c-b|)/|b-a|
 e = cosh(r) \\ TODO no need to compute the acosh for all edges,
             \\ just easier to understand and compare with tau
 */
static GEN
r_3(GEN a, GEN b, GEN c, long prec)
{
    return gacosh(gdiv(gadd(gabs(gsub(c, a), prec), gabs(gsub(c, b), prec)),
            gabs(gsub(b, a), prec)),prec);
}
/* de tau */
static GEN
t_3(GEN a, GEN b, GEN c, long prec)
{
    GEN z = gsub(gshift(a, 1), gadd(b, c));
    return gabs(gimag(gasinh(gdiv(gatanh(z, prec), Pi2n(-1, prec)), prec)),prec);
}
static GEN
param_edge(GEN X, long i, long j, long prec)
{
    long k, l1 = lg(X) - 1;
    GEN rij = mkoo(), tij = mkoo();
    for (k = 1; k <= l1; ++k)
    {
        if (k == i || k == j)
            continue;
        rij = gmin(rij, r_3(gel(X, i), gel(X, j), gel(X, k), prec));
        tij = gmin(tij, t_3(gel(X, i), gel(X, j), gel(X, k), prec));
    }
    return mkvec2(rij,tij);
}

static GEN
complete_graph(GEN X, long n, long prec)
{
    long i, j, k;
    pari_sp av = avma;
    GEN G = cgetg( n*(n-1)/2+1, t_VEC);
    k = 1;
    for (i = 1; i <= n; i++)
        for (j = i + 1; j <= n; j++)
            gel(G, k++) = mkvec2(param_edge(X, i, j, prec), mkvecsmall2(i,j));
    return gerepilecopy(av, lexsort(G));
}
/* FIXME: choose between Gauss-Chebyshev and Double Exponential, or split
   integral */
static GEN
filter_bad(GEN G, double rmin, double rmax)
{
    long k1, k2;
    for (k1 = 1; k1 < lg(G) && rtodbl(gmael3(G,k1,1,1)) < rmin; k1++);
    for (k2 = lg(G) - 1; k2 > 0 && rtodbl(gmael3(G,k2,1,1)) > rmax; k2--);
    return vecslice(G,k1,k2);
}

/* compute best spanning tree */
/* return vector of [ width, [a,b] ] */
GEN
hc_spanning_tree(GEN X, long prec) {
    long n, k, len, nedges;
    GEN G, tree, t; /* vertices already connected */
    pari_sp av = avma;
    n = lg(X) - 1;
    G = complete_graph(X, n, prec);
    G = filter_bad(G,.01,1e4);
    //pari_printf("graph: %Ps\n",G);
    len = lg(G) - 1;
    nedges = (n % 2) == 1 ? n - 1 : n - 2;

    tree = cgetg(nedges + 1, t_VEC);
    t = const_vecsmall(n, 0);
    for (k = 1; k <= nedges; k++)
    {
        long a, b, i;
        /* consider next edge with exactly one vertex taken (no cycle) */
        for (i = len; i && k > 1 && t[gmael(G,i,2)[1]] == t[gmael(G,i,2)[2]]; i--);
        if (!i) /* too many connecting edges filtered */
        {
            output(G);
            pari_err_IMPL("hyperellperiods: integration for clustered roots");
        }
        /* this is the best edge allowed */
        a = gmael(G,i,2)[1]; b = gmael(G,i,2)[2];
        /* ensure a already in tree, flip edge if needed */
        if (t[b])
        {
            gmael(G,i,2)[1] = b;
            gmael(G,i,2)[2] = a;
        }
        t[a] = t[b] = 1;
        gel(tree, k) = gel(G,i);
    }
    /* important: do not order by complexity yet */
    return gerepilecopy(av, tree);
}

/*********************************************************************/
/*                                                                   */
/*                 Symplectic pairing and basis                      */
/*                                                                   */
/*********************************************************************/

/* compute intersection numbers between computed periods
 *
 * Underlying logic:
 *
 * - we compute on each edge with a local definition of square root
 * - edges intersect at a point x (an end point)
 * - if we had the same determination at x, the intersection
 *   is the one we imagine with pen and paper
 *   (ab.ad: depends on ab being left or right of ad)
 * - the relation between the two determinations depends
 *   anyway of the angle between the edges.
 *
 * Complete analysis theorem 5.1 intersection numbers
 * here in case m=2, k=l=0.
 *
 */
GEN
intersections_tree(GEN ydata)
{
    long k, l, n = lg(ydata)-1;
    GEN mat;
    pari_sp av = avma;

    mat = zeromatcopy(n,n);

    for (k = 1; k <= n; k++)
    {
        GEN ek,yab,fa,fb;
        long z = 0, z0 = 0;
        long prec = ndec2prec(34);
        ek = gmael3(ydata,k,1,2);
        yab = gmael(ydata,k,2);
        fa = gel(yab,5);
        fb = gel(yab,6);
        for (l = k+1; l <= n; l++)
        {
            GEN el,ycd;
            el = gmael3(ydata,l,1,2);
            ycd = gmael(ydata,l,2);
            if(el[1] == ek[1])
            {
                /* case ab.ad = case (III) or (IV) */
                GEN fc = gel(ycd,5);
                GEN phi, arg, sa;
                phi = garg(gdiv(gel(yab,2),gel(ycd,2)),prec);
                arg = gmul2n(garg(gdiv(fc,fa),prec),1);
                sa = gdiv(gadd(phi, arg), Pi2n(1, prec));
                /* arg = sb in Z */
                if (signe(phi) >= 0) /* case III */
                    z = (itos(ground(sa))==0) ? 1 : -1;
                else                 /* case IV */
                    z = (itos(ground(sa))==0) ? 1 : -1;
                //pari_printf("[%ld.%ld] = [ab.ad], [sign phi = %ld] sa = %Ps -> ab.ad = %ld\n", k, l, signe(phi), sa, z);
                //pari_printf("[ab.ad], ratio %Ps\n", gdiv(fa,fc));
                z0 = signe(gimag(gdiv(fc,fa)));
            }
            else if(el[1]==ek[2])
            {
                /* case ab.bd, case II */
                GEN fc = gel(ycd,5);
                GEN phi, arg, sb;
                phi = gadd(garg(gdiv(gel(yab,2),gel(ycd,2)),prec), mppi(prec));
                arg = gmul2n(garg(gdiv(fc,fb),prec),1);
                sb = gdiv(gadd(phi, arg), Pi2n(1, prec));
                z = (itos(ground(sb))==0) ? -1 : 1;
                //pari_printf("[%ld.%ld] = [ab.bd], sb = %Ps -> ab.bc = %ld\n", k, l, sb, z);
                //pari_printf("[ab.bd], ratio %Ps\n", gdiv(fb,fc));
                z0 = signe(gimag(gdiv(fb,fc)));
            }
            else if (ek[1] != el[1] && ek[2] != el[1] && ek[1] != el[2] && ek[2] != el[2])
            {
                z = 0;
            }
            else
            {
                pari_err_BUG("hyperellperiods, intersection case should not occur");
                return NULL;
            }
            gcoeff(mat, k, l) = stoi(z);
            gcoeff(mat,l,k) = gneg(gcoeff(mat,k,l));

            if (0 && z != z0)
            {
                pari_printf("----- coeff %Ps == %ld, or %ld\n",gcoeff(mat,k,l),z,z0);
                pari_warn(warner, "hyperellperiods, inconsistent intersection");
            }
        }
    }
    return gerepilecopy(av, mat);
}

/* compute symplectic homology basis */

/* exchange rows and columns i,j, in place */
static void
row_swap(GEN m, long i1, long i2)
{
    long k;
    for (k = 1; k < lg(m); k++)
        swap(gcoeff(m,i1,k),gcoeff(m,i2,k));
}
static void
col_swap(GEN m, long j1, long j2)
{
    swap(gel(m,j1),gel(m,j2));
}
static void
swap_step(GEN p, GEN m, long i1, long i2)
{
    if (i1==i2)
        return;
    col_swap(p, i1, i2);
    row_swap(m, i1, i2);
    col_swap(m, i1, i2);
}
/* ci1 <- u ci1 + v ci2, ci2 <- u1 ci1 + v1 ci2, in place */
static void
row_bezout(GEN m, long i1, long i2, GEN u, GEN v, GEN u1, GEN v1)
{
    long j;
    for (j = 1; j < lg(m); j++)
    {
        GEN mi1j = gcoeff(m,i1,j), mi2j = gcoeff(m,i2,j);
        gcoeff(m,i1,j) = gadd(gmul(u,mi1j),gmul(v,mi2j));
        gcoeff(m,i2,j) = gadd(gmul(u1,mi1j),gmul(v1,mi2j));
    }
}
static void
col_bezout(GEN m, long j1, long j2, GEN u, GEN v, GEN u1, GEN v1)
{
    GEN mj1 = gel(m,j1), mj2 = gel(m,j2);
    gel(m,j1) = gadd(gmul(u,mj1),gmul(v,mj2));
    gel(m,j2) = gadd(gmul(u1,mj1),gmul(v1,mj2));
}
/* (i,k) <- (u i + v * k, u1 i + v1 k)*/
static void
bezout_step(GEN p, GEN m, long i, long k, GEN a, GEN b)
{
    GEN d,u,v,u1,v1;
    d = gbezout(a,b,&u,&v);
    u1 = gneg(gdiv(b,d));
    v1 = gdiv(a,d);
    col_bezout(p,i,k,u,v,u1,v1);
    row_bezout(m,i,k,u,v,u1,v1);
    col_bezout(m,i,k,u,v,u1,v1);
}
/* i <- i + q * k */
static void
transvect_step(GEN p, GEN m, long i, long k, GEN q)
{
    GEN u = gen_1, v = q, u1 = gen_0, v1 = gen_1;
    col_bezout(p,i,k,u,v,u1,v1);
    row_bezout(m,i,k,u,v,u1,v1);
    col_bezout(m,i,k,u,v,u1,v1);
}
/* choose +/-1 or smallest element */
static long
pivot_line(GEN m, long i, long len)
{
    long j, jx = 0;
    GEN x = NULL;
    for (j = 1; j <= len; j++)
    {
        GEN z = gcoeff(m,i,j);
        if (z==gen_0)
            continue;
        if (z==gen_1 || z==gen_m1)
            return j;
        if (x == NULL || abscmpii(x, z) > 0)
            x = z, jx = j;
    }
    return jx;
}
/* returns p s.t. p~ *m*p = J_g(d), d vector of diagonal coefficients */
GEN
symplectic_reduction(GEN m, long g, GEN * d)
{
    long dim, i, j, k, len;
    GEN p, diag;
    pari_sp av = avma;

    len = lg(m)-1;
    if (!gequal(m,gneg(gtrans(m))))
        pari_err_DOMAIN("symplectic_reduction","antisymmetry","fails in", m, NULL);
    if (2 * g > len)
        pari_err_DOMAIN("symplectic_reduction","dimension",">", stoi(g), stoi(len));

#define m(i,j) gcoeff(m,i,j)

    p = matid(len);
    diag = zerovec(g);
    m = shallowcopy(m);
    /* main loop on symplectic 2-subspace */
    for (dim = 0; dim < g; dim++)
    {
        int cleared = 0;
        i = 2 * dim + 1;
        /* lines 0..2d-1 already cleared */
        while ((j = pivot_line(m, i, len)) == 0)
        {
            /* no intersection -> move ci to end */
            swap_step(p, m, i, len);
            len--;
            if (len == 2*dim)
            {
                gerepileall(av, 2, &p, &diag);
                if (d) *d = diag;
                return p;
            }
        }

        /* move j to i + 1 */
        if (j != i+1)
            swap_step(p, m, j, i + 1);
        j = i + 1;

        /* make sure m(i, j) > 0 */
        if (signe(m(i, j)) < 0)
            swap_step(p, m, i, j);

        while(!cleared)
        {
            /* clear row i */
            for (k = j + 1; k <= len; k++)
            {
                if (m(i, k) != gen_0)
                {
                    if (gequal0(remii(m(i, k), m(i, j))))
                    {
                        GEN q = gneg(gdiv(m(i, k), m(i, j)));
                        transvect_step(p, m, k, j, q);
                    }
                    else
                        bezout_step(p, m, j, k, m(i, j), m(i, k));
                }
            }
            cleared = 1;
            /* clear row j */
            for (k = j + 1; k <= len; k++)
            {
                if (m(j, k) != gen_0)
                {
                    if (gequal0(remii(m(j, k), m(i, j))))
                    {
                        GEN q = gdiv(m(j, k), m(i, j));
                        transvect_step(p, m, k, i, q);
                    }
                    else
                    {
                        bezout_step(p, m, i, k, m(j, i), m(j, k));
                        /* warning: row i now contains some ck.cl... */
                        cleared = 0;
                    }
                }
            }
        }
        gel(diag, dim + 1) = m(i,j);
    }
    gerepileall(av, 2, &p, &diag);
    if (d) *d = diag;
    return p;
}

GEN
symplectic_homology_basis(GEN mat, long g) {
    long k;
    GEN p, p1;
    pari_sp av = avma;
    p1 = symplectic_reduction(mat,g,NULL);
    p = cgetg(2*g+1,t_MAT);
    for (k=1;k<=g;k++)
    {
        gel(p,k) = gel(p1,2*k-1);
        gel(p,g+k) = gel(p1,2*k);
    }
    return gerepilecopy(av,p);
}

/*********************************************************************/
/*                                                                   */
/*      Complex Hyperelliptic curve y^2 = pol(x)                     */
/*                                                                   */
/*********************************************************************/

GEN
hcinit(GEN pol, long prec)
{
    GEN hc, X, tree, ydata, integrals, mat, ab, periods;
    pari_sp av = avma;
    pari_timer ti;
    long pr2 = ndec2prec(34), bitprec;
    long g = (poldegree(pol,-1) - 1) / 2;
    if (g<1)
    {
        pari_warn(warner,"genus 0 curve, no period.");
        hc = mkvec4(pol,roots(pol,prec),cgetg(1,t_MAT),zerovec(5));
        return gerepilecopy(av,hc);
    }
    if (DEBUGLEVEL)
        timer_start(&ti);
    bitprec = prec2nbits(prec) + 2*g + 10;
    prec = nbits2prec(bitprec);
    X = roots(pol, prec);
    if (DEBUGLEVEL)
        timer_printf(&ti,"roots");
    //pari_printf("roots: %Ps\n",X);
    tree = hc_spanning_tree(X, pr2);
    if (DEBUGLEVEL)
        timer_printf(&ti,"spanning tree");
    //pari_printf("tree: %Ps\n",tree);
    ydata = ydata_tree(X, tree, bitprec);
    if (DEBUGLEVEL)
        timer_printf(&ti,"prepare tree");
    //pari_printf("ydata: %Ps\n",ydata);
    integrals = integrals_tree(ydata, g, bitprec);
    // could div in ydata
    //integrals = gdiv(integrals, gsqrt(pollead(pol,-1),prec));
    if (DEBUGLEVEL)
        timer_printf(&ti,"integrals");
    mat = intersections_tree(ydata);
    ab = symplectic_homology_basis(mat, g);
    if (DEBUGLEVEL)
        timer_printf(&ti,"symplectic basis");
    periods = gmul(integrals,ab);
    periods = gdiv(periods, gsqrt(pollead(pol, -1), bitprec));
    //pari_printf("periods\n");
    //outmat(periods);
    //hc = mkvec4(pol, X, periods, mkvec3(tree,integrals,ab));
    hc = mkvec4(pol, X, periods, mkvec5(tree,ydata,integrals,mat,ab));
    return gerepilecopy(av, hc);
}

#define hc_pol(c)        gel(c,1)
#define hc_roots(c)      gel(c,2)
#define hc_periods(c)    gel(c,3)
#define hc_tree(c)       gmael(c,4,1)
#define hc_ydata(c)      gmael(c,4,2)
#define hc_integrals(c)  gmael(c,4,3)
#define hc_intmat(c)     gmael(c,4,4)
#define hc_hombasis(c)   gmael(c,4,5)
#define hc_n(c) poldegree(hc_pol(c))

static int
is_hcinit(GEN hc)
{
    return (typ(hc) == t_VEC && lg(hc) == 5
        && typ(gel(hc,4)) == t_VEC && lg(gel(hc,4)) == 6);
}

/*********************************************************************/
/*                                                                   */
/*                        Period matrices                            */
/*                                                                   */
/*********************************************************************/

/* big period matrix */
GEN
hc_big_periods(GEN hc) {
    return hc_periods(hc);
}
/* small period matrix */
GEN
hc_small_periods(GEN hc) {
    long g;
    GEN ab = hc_periods(hc);
    pari_sp av = avma;
    if (lg(ab) < 3) return cgetg(1,t_MAT);
    g = nbrows(ab);
    return gerepilecopy(av,gauss(vecslice(ab,1,g),vecslice(ab,g+1,2*g)));
}


/* Richelot's algorithm
   X=[u,u',v,v',w,w']
   compute
   int_u^u' [dx,xdx]/sqrt(-(x-u)(x-u')(x-v)(x-v')(x-w)(x-w'))
*/
GEN
richelot(GEN X, long prec)
{
  GEN a, ap, b, bp, c, cp, D, ba, ca, cb, Ia,Ib,Ic;
  pari_sp av = avma;
  long bitprec;

  if (lg(X) != 7)
      pari_err_TYPE("richelot",X);
  X = sort(X);

  a = gel(X,1); ap = gel(X,2);
  b = gel(X,3); bp = gel(X,4);
  c = gel(X,5); cp = gel(X,6);
  D = gen_1;
  bitprec = prec2nbits(prec)-5;

#define neqprec(a,ap) (gexpo(gsub(a,ap)) > -bitprec)
  while (neqprec(a,ap) || neqprec(b,bp) || neqprec(c,cp))
  {
    GEN ba,ca,cb,bpa,cpa,cpb,bap,cap,cbp,bpap,cpap,cpbp;
    GEN A, B, C, dba, dca, dcb, mba, mca, mcb, aap, bbp, ccp;
    GEN num, den;

    ba = gsub(b,a); bap = gsub(b,ap); bpa = gsub(bp,a); bpap = gsub(bp,ap);
    ca = gsub(c,a); cap = gsub(c,ap); cpa = gsub(cp,a); cpap = gsub(cp,ap);
    cb = gsub(c,b); cbp = gsub(c,bp); cpb = gsub(cp,b); cpbp = gsub(cp,bp);

#define mul4(a,b,c,d) gmul(gmul(a,b),gmul(c,d))
    A = gsqrt(mul4(cb,cbp,cpb,cpbp),prec);
    B = gsqrt(mul4(ca,cap,cpa,cpap),prec);
    C = gsqrt(mul4(ba,bap,bpa,bpap),prec);

    aap = gmul(a,ap);
    bbp = gmul(b,bp);
    ccp = gmul(c,cp);

    dba = gadd(ba,bpap);
    dca = gadd(ca,cpap);
    dcb = gadd(cb,cpbp);

    mba = gsub(bbp,aap);
    mca = gsub(ccp,aap);
    mcb = gsub(ccp,bbp);

    a  = gdiv(gsub(mca,B),dca);
    ap = gdiv(gsub(mba,C),dba);

    b  = gdiv(gadd(mba,C),dba);
    bp = gdiv(gsub(mcb,A),dcb);

    c  = gdiv(gadd(mcb,A),dcb);
    cp = gdiv(gadd(mca,B),dca);

    num = gadd(gsub(gmul(aap,dcb), gmul(bbp,dca)), gmul(ccp,dba));
    den = gmul(dba, gmul(dca, dcb));
    D  = gmul2n(gdiv(gmul(D,num), den),2);

    gerepileall(av,7,&a,&ap,&b,&bp,&c,&cp,&D);
  }

  ba = gsub(b,a);
  ca = gsub(c,a);
  cb = gsub(c,b);
  D = gmul(Pi2n(1,prec),gsqrt(D,prec));

  Ia = gdiv(D,gmul(ba,ca));
  Ib = gdiv(D,gmul(ba,cb));
  Ic = gdiv(D,gmul(ca,cb));

  Ia = mkcol2(Ia,gmul(a,Ia));
  Ib = mkcol2(Ib,gmul(b,Ib));
  Ic = mkcol2(Ic,gmul(c,Ic));
  return gerepilecopy(av, mkmat3(Ia,Ib,Ic));
}

GEN
hyperellperiods(GEN hc, long flag, long prec)
{
    if (is_hcinit(hc))
    {
        return flag ? hc_big_periods(hc) : hc_small_periods(hc);
    }
    if (typ(hc) == t_VEC && lg(hc) == 3
            && typ(gel(hc, 1)) == t_POL && typ(gel(hc, 2)) == t_POL)
    {
        /* y^2 + Q y = P -> (y+Q/2)^2 = P + Q^2/4 */
        hc = gadd(gel(hc, 1), gdivgs(gsqr(gel(hc, 2)), 4));
    }
    if (typ(hc) == t_POL)
    {
        pari_sp av = avma;
        hc = hcinit(hc, prec);
        return gerepilecopy(av, hyperellperiods(hc,flag,prec));
    }
    pari_err_TYPE("hyperellperiods",hc);
    return NULL;
}
