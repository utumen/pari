/* $Id$

Copyright (C) 2013  The PARI group.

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

/* G=(Z/I)^* currently encoded as [nf,bid]  FIXME */
static long
is_nfbid(GEN G)    /* bool */
{
  return ((glength(G) == 2)
      && ((glength(gel(G, 1)) == 9) || (glength(gel(G, 1)) == 10)))
      && (glength(gel(G, 2)) == 5);
}

/* bnr G=Cl(M) contains what it takes */
static long
is_bnr(GEN G)    /* bool */
{
  return glength(G) == 6;
}

static GEN
charlog(GEN G, GEN x)
{
  GEN p1 = gen_0;
  if (isbnr(G))
    p1 = bnrisprincipal(G, x, 0);
  else if (isnfbid(G))
    ideallog(gel(G, 1), x, gel(G, 2));
  else
  {
    pari_err(e_MISC, "arg1 must be a nfbid or a bnr");
    p1 = gen_0;
  }
  return p1;
}

/* gcd of all components in vec */
static GEN
vecgcd(GEN v)
{
  GEN g = gen_0;
  long l1;
  l1 = glength(v);
  {
    long i;
    for (i = 1; i <= l1; ++i)
      g = ggcd(g, gel(v, i));
  }
  return g;
}

/* embed prod Z/d_iZ, dn|...d2|d1,  in prod Z/d_1Z */
static GEN
cyclic2torus(GEN cyc, GEN v)	  /* vec */
{
  long l1;
  GEN p2;	  /* vec */
  l1 = glength(v);
  {
    long k;
    p2 = cgetg(l1+1, t_VEC);
    for (k = 1; k <= l1; ++k)
      gel(p2, k) = gmod(gdivent(gmul(gel(v, k), gel(cyc, 1)), gel(cyc, k)), gel(cyc, 1));
  }
  return p2;
}

static GEN
torus2cyclic(GEN cyc, GEN v)	  /* vec */
{
  long l1;
  GEN p2;	  /* vec */
  l1 = glength(v);
  {
    long k;
    p2 = cgetg(l1+1, t_VEC);
    for (k = 1; k <= l1; ++k)
      gel(p2, k) = gmod(gdivent(gel(v, k), gdivent(gel(cyc, 1), gel(cyc, k))), gel(cyc, k));
  }
  return p2;
}

/* product of chi^v[i] where chi is of order expo */
GEN
charinitZ1(GEN expo, GEN v)	  /* vec */
{
  GEN order, chi = pol_x(fetch_user_var("chi"));
  GEN p1;	  /* vec */
  order = gdivent(expo, vecgcd(chi));
  p1 = cgetg(4, t_VEC);
  gel(p1, 1) = gmod(chi, expo);
  gel(p1, 2) = gcopy(expo);
  gel(p1, 3) = gcopy(order);
  return p1;
}

/* keep char as [ chi, mod, order ] */
GEN
charinit(GEN G, GEN v)	  /* vec */
{
  GEN cyc = gen_0, chi;
  if (isnfbid(G))
    cyc = gcopy(member_cyc(gel(G, 2)));
  else if (isbnr(G))
    cyc = gcopy(member_cyc(G));
  else
    pari_err(e_MISC, "arg1 must be a nfbid or a bnr");
  if (typ(v) != t_VEC)
    v = charlog(G, v);
  if (glength(v) != glength(cyc))
    pari_err(e_MISC, "not enough components");
  /* map all components mod expo */
  chi = cyclic2torus(cyc, v);
  return charinitZ1(gel(cyc, 1), chi);
}

GEN
charorder(GEN G, GEN chi)
{
  return gel(chi, 2);
}

GEN
charconductor(GEN G, GEN chi)
{
  GEN p1 = gen_0;
  if (isbnr(G))
    p1 = bnrconductorofchar(G, torus2cyclic(member_cyc(G), chi));
  else if (isnfbid(G))
    pari_err(e_MISC, "WIP");
  else
  {
    pari_err(e_MISC, "arg1 must be a nfbid or a bnr");
    p1 = gen_0;
  }
  return p1;
}

GEN
charmul(GEN G, GEN chi1, GEN chi2)	  /* vec */
{
  if (!gequal(gel(chi1, 2), gel(chi2, 2)))
    pari_err(e_MISC, "WIP");
  return charinitZ1(gel(chi1, 2), gadd(gel(chi1, 1), gel(chi2, 1)));
}

GEN
charpow(GEN G, GEN chi, GEN n)	  /* vec */
{
  return charinitZ1(gel(chi, 2), gmul(n, gel(chi, 1)));
}

GEN
chareval(GEN G, GEN chi, GEN x, GEN z, long prec)
{
  GEN e, p1 = gen_0;
  /* FIXME: be more careful since both elts and log can be t_COLS */ 
  if (typ(x) != t_COL)
    x = charlog(G, x);
  e = gmod(gmul(gel(chi, 1), x), gel(chi, 2));
  if (gequal0(z))
    p1 = e;
  else if (typ(z) == t_VEC)
    gel(z, gtos(e));
  else
    p1 = gpow(z, e, prec);
  return p1;
}
