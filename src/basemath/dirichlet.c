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
/**                       Dirichlet series                         **/
/**                                                                **/
/********************************************************************/

#include "pari.h"
#include "paripriv.h"

static void
err_direuler(GEN x)
{ pari_err_DOMAIN("direuler","constant term","!=", gen_1,x); }

/* multiply by euler factor s at prime p, using
 * temporary space y for if necessary (only for numerator) */
static GEN
dirmuleuler_shallow(GEN x, GEN prime, GEN s, GEN y)
{
  ulong i, k, n = lg(x) - 1;
  long j, tx, lx;
  ulong p = prime[2];
  GEN polnum, polden, c;
  polnum = numer(s);
  polden = denom(s);
  tx = typ(polnum);
  if (is_scalar_t(tx))
  {
    if (!gequal1(polnum))
    {
      if (!gequalm1(polnum)) err_direuler(polnum);
      polden = gneg(polden);
    }
  }
  else
  {
    ulong k1, q, qlim;
    if (tx != t_POL) pari_err_TYPE("direuler",polnum);
    lx = degpol(polnum);
    if (lx < 0) err_direuler(polnum);
    c = gel(polnum,2);
    if (!gequal1(c))
    {
      if (!gequalm1(c)) err_direuler(polnum);
      polnum = gneg(polnum);
      polden = gneg(polden);
    }
    if(!y)
      y = cgetg(n+1,t_VEC);
    for (i=1; i<=n; i++) gel(y,i) = gel(x,i);
    q = p; qlim = n/p;
    for (j = 1; q<=n && j<=lx; j++)
    {
      c = gel(polnum,j+2);
      if (!gequal0(c))
        for (k=1,k1=q; k1<=n; k1+=q,k++)
          gel(x,k1) = gadd(gel(x,k1), gmul(c,gel(y,k)));
      if (q > qlim) break;
      q *= p;
    }
  }
  tx = typ(polden);
  if (is_scalar_t(tx))
  {
    if (!gequal1(polden))
      pari_err_DOMAIN("direuler","constant term", "!=", gen_1,polden);
  }
  else
  {
    if (tx != t_POL) pari_err_TYPE("direuler",polden);
    c = gel(polden,2);
    if (!gequal1(c))
      pari_err_DOMAIN("direuler","constant term", "!=", gen_1,polden);
    lx = degpol(polden);
    for (i=p; i<=n; i+=p)
    {
      s = gen_0; k = i;
      for (j = 1; !(k%p) && j<=lx; j++)
      {
        c = gel(polden,j+2); k /= p;
        if (!gequal0(c)) s = gadd(s, gmul(c,gel(x,k)));
      }
      gel(x,i) = gsub(gel(x,i),s);
    }
  }
  return x;
}

/* euler product on primes coprime to Sbad */
static GEN
direuler_bad(void *E, GEN (*eval)(void *, GEN), GEN a, GEN b, GEN c, GEN Sbad)
{
  ulong n;
  pari_sp av0 = avma, av;
  GEN x, y, s, prime;
  forprime_t T;
  if (c)
  {
    if (typ(c) != t_INT)
    {
      c = gfloor(c);
      if (typ(c) != t_INT) pari_err_TYPE("direuler", c);
    }
    if (signe(c) <= 0) { avma = av0; return mkvec(gen_1); }
    n = itou(c);
    if (cmpui(n, b) < 0) b = c;
  }
  if (!forprime_init(&T, a,b)) { avma = av0; return mkvec(gen_1); }

  if (c)
  {
    n = itou(c);
    if (cmpui(n, b) < 0) b = c;
  }
  else
  {
    if (lgefint(b) > 3) pari_err_OVERFLOW("direuler");
    n = itou(b);
  }

  y = cgetg(n+1,t_VEC); av = avma;
  x = zerovec(n); gel(x,1) = gen_1;
  while ( (prime = forprime_next(&T)) )
  {
    if( Sbad && remii(Sbad, prime) == gen_0 ) continue;
    s = eval(E, prime);
    x = dirmuleuler_shallow(x, prime, s, y);
    if (gc_needed(av,1))
    {
      if (DEBUGMEM>1) pari_warn(warnmem,"direuler");
      x = gerepilecopy(av, x);
    }
  }
  return gerepilecopy(av0,x);
}

static GEN
dirkilleuler_shallow(GEN v, GEN p)
{
  long lv = lg(v), k, ip = itos(p);
  for (k = ip; k < lv; k += ip) gel(v, k) = gen_0;
  return v;
}

static GEN
dirkilleuler(GEN v, GEN p)
{
  return dirkilleuler_shallow(gcopy(v), p);
}

static GEN
olddirmuleuler_shallow(GEN v, GEN p, GEN pol)
{
  long l = poldegree(pol, -1), ip = itos(p), lv = lg(v), k;
  for (k = ip; k < lv; k += ip)
  {
    pari_sp btop = avma;
    GEN s;
    long pfm, f;
    pfm = k;
    f = 0; s = gen_0;
    while(pfm%ip == 0 && (f < l))
    {
      f++; pfm /= ip;
      s = gadd(s, gmul(polcoeff0(pol, f, -1), gel(v, pfm)));
    }
    gel(v, k) = gsub(gel(v, k), s);
    if (gc_needed(btop, 1))
      v = gerepilecopy(btop, v);
  }
  return v;
}

static GEN
dirmuleuler(GEN v, GEN p, GEN pol)
{
  return dirmuleuler_shallow(gcopy(v), p, pol, NULL);
}

static GEN
dirseteuler_shallow(GEN v, GEN p, GEN pol, GEN y)
{
  //return dirmuleuler_shallow(dirkilleuler_shallow(v, p), p, pol, NULL);
  return dirmuleuler_shallow(dirkilleuler_shallow(v, p), p, pol, y);
}

static GEN
dirseteuler(GEN v, GEN p, GEN pol)
{
  return dirseteuler_shallow(gcopy(v), p, pol, NULL);
}

static GEN
localfactor(void *E, GEN p)
{
  GEN v = (GEN)E;
  GEN L = gel(v, 1);
  GEN a = gel(v, 2);
  return ginv(closure_callgen2(a, p, stoi(logint(L, p, NULL))));
}

GEN
direxpand(GEN a, long L)
{
  pari_sp ltop = avma;
  long ta = typ(a);
  if (ta == t_CLOSURE)
  {
    long ca = closure_arity(a);
    if (ca == 1)
    {
      a = closure_callgen1(a, stoi(L));
      ta = typ(a);
    } /* TODO: catch error if a(L) too large
        (should become a warning in the context of L functions) */
    else
    {
      GEN GL = stoi(L);
      void *E = (void*)mkvec2(GL, a);
      if (ca != 2) pari_err(e_MISC, " Incorrect arity in direxpand");
      return direuler(E, localfactor, gen_2, GL, GL);
    }
  }
  if(ta == t_VEC || ta == t_COL)
  {
    long la = lg(a)-1, t1;
    if (la == 0) pari_err(e_MISC, "empty vector in direxpand");
    t1 = typ(gel(a, 1));
    if (t1 == t_CLOSURE || t1 == t_VEC || t1 == t_COL)
    {
      GEN dir, Sbad = gen_1, y;
      long i;
      /* check syntax for exceptional primes first */
      for (i = 2; i <= la; ++i)
      {
        GEN tmp = gel(a, i), p;
        if ((typ(tmp) != t_VEC && typ(tmp) != t_COL) || (lg(tmp) != 3))
          pari_err(e_MISC, "wrong format for exceptional primes");
        p = gel(tmp, 1);
        if (typ(p) != t_INT || !isprime(p))
          pari_err(e_MISC, "wrong format for exceptional primes");
        Sbad = mulii(Sbad, p);
      }
      if ( t1 ==  t_CLOSURE && closure_arity(gel(a, 1)) == 2)
      {
        GEN GL = stoi(L);
        void *E = (void*)mkvec2(GL, gel(a, 1));
        dir = direuler_bad(E, localfactor, gen_2, GL, GL, Sbad);
      }
      else
        dir = direxpand(gel(a, 1), L);
      y = cgetg(L+1, t_VEC);
      for (i = 2; i <= la; ++i)
      {
        GEN tmp = gel(a, i);
        dir = dirseteuler_shallow(dir, gel(tmp, 1), ginv(gel(tmp, 2)), y);
      }
      return gerepilecopy(ltop, dir);
    }
    else
    {
      long la = lg(a)-1;
      if (la < L)
      {
        pari_warn(warner, "vector too short, results may be imprecise");
        return gcopy(a);
      }
      else
      {
        GEN dir = cgetg(L+1, t_VEC);
        long i;
        for (i = 1; i <= L; ++i) gel(dir, i) = gcopy(gel(a, i));
        return dir;
      }
    }
  }
  else
    pari_err(e_MISC, "wrong format in direxpand");
  return gen_0;
}
