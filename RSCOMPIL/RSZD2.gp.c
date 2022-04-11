/*-*- compile-command: "/usr/bin/gcc -c -o RSZD2.gp.o -O3 -Wall -ffp-contract=off -fno-strict-aliasing -fPIC -I\"/usr/local/include\" RSZD2.gp.c && /usr/bin/gcc -o RSZD2.gp.so -shared -O3 -Wall -ffp-contract=off -fno-strict-aliasing -fPIC -Wl,-shared RSZD2.gp.o -lc -lm -L/usr/local/lib -lpari"; -*-*/
#include <pari/pari.h>
/*
GP;install("anon_0","D0,G,G","anon_0","./RSZD2.gp.so");
GP;install("anon_1","D0,G,GGGGp","anon_1","./RSZD2.gp.so");
GP;install("fun_fun0","GGGGp","fun_fun0","./RSZD2.gp.so");
GP;install("RZchi","D0,G,D0,G,DGDGp","RZchi","./RSZD2.gp.so");
*/
GEN build_n0_r0(GEN s, long md, long prec);
GEN double_exp_residue_pos_h0(GEN sel, long k, long prec);
GEN phi_hat(GEN x, long prec);
GEN phi_hat_h0(GEN sel, long m, long prec);
GEN xchar(GEN chi, long n);
GEN wd(GEN chi, GEN x, long prec);
long verify_character_is_primitive(GEN chi, long prec);
GEN series_h0(long n0, GEN s, GEN chi, long prec);
GEN anon_0(GEN k, GEN chi);
GEN series_residues_h0(GEN sel, GEN s, GEN chi, long prec);
GEN integrand_h0(GEN sel, GEN s, GEN chi, GEN x, long prec);
GEN integral_h0(GEN sel, GEN s, GEN chi);
GEN anon_1(GEN j, GEN sel, GEN s, GEN chi, GEN lin_grid, long prec);
GEN mylog(GEN x, long prec);
GEN solver(GEN fun, GEN a, GEN b, GEN B, long prec);
GEN findq(GEN fun, GEN lq, long B, long prec);
GEN set_q_value(GEN sel, GEN s, GEN chi, long prec);
GEN fun_fun0(GEN x, GEN sel, GEN s, GEN chi, long prec);
GEN setlin_grid_exp(GEN q, long m, long prec);
GEN set_m_and_h_values(GEN q, long prec);
GEN init(GEN s, GEN chi, GEN al, GEN num_of_poles, long prec);
GEN m_n0(GEN sel);
GEN m_al(GEN sel);
GEN m_h(GEN sel);
GEN m_lin(GEN sel);
GEN m_np(GEN sel);
GEN total_value(GEN sel, GEN s, GEN chi, long prec);
GEN xpquo(GEN s, GEN chi, long prec);
GEN dirichlet_ours(GEN sel, GEN s, GEN chi, long prec);
GEN RZchi(GEN s, GEN chi, GEN al, GEN num_of_poles, long prec);
/*End of prototype*/

GEN
build_n0_r0(GEN s, long md, long prec)	  /* vec */
{
  GEN r0 = gsqrt(gdiv(gmulgs(s, md), PiI2(prec)), prec);
  return mkvec2(gfloor(gsub(greal(r0), gimag(r0))), r0);
}

GEN
double_exp_residue_pos_h0(GEN sel, long k, long prec)
{
  GEN r0 = gel(sel, 2), al = gel(sel, 3), eps = gel(sel, 4);
  GEN h = gel(sel, 5), t;
  long n0 = itos(gel(sel, 1));
  t = gdiv(gsubsg(n0 + k, r0), gmul(al, eps));
  return gdiv(gasinh(t, prec), h);
}

GEN
phi_hat(GEN x, long prec)
{
  GEN y;
  if (signe(gimag(x)) > 0)
    y = ginv(gsubsg(1, gexp(gneg(gmul(PiI2(prec), x)), prec)));
  else
    y = ginv(gsubgs(gexp(gmul(PiI2(prec), x), prec), 1));
  return y;
}

GEN
phi_hat_h0(GEN sel, long m, long prec)
{ return phi_hat(double_exp_residue_pos_h0(sel, m, prec), prec); }

GEN
xchar(GEN chi, long n)
{ return gel(chi, smodss(n, glength(chi)) + 1); }

GEN
wd(GEN chi, GEN x, long prec)
{
  long md = lg(chi) - 1, k;
  GEN y = gen_0;
  for (k = 1; k <= md; ++k)
  {
    GEN xc = xchar(chi, k);
    if (!gequal0(xc))
    {
      GEN p1 = gmul(xc, gexp(gdivgs(gmulgs(PiI2n(0, prec), -k * k), md), prec));
      GEN p2 = gdivgs(gmul(mppi(prec), gsubgs(x, k)), md);
      p1 = odd(md) ? gdiv(p1, gsin(p2, prec)) : gmul(p1, gcotan(p2, prec));
      y = gadd(y, p1);
    }
  }
  return gdiv(y, gmulsg(2*md, gen_I()));
}

long
verify_character_is_primitive(GEN chi, long prec)
{
  long md = lg(chi) - 1, n, j;
  GEN z, pz, cd = gen_0, abs_diff = gen_0;
  if (md == 1) return 1;
  z = gexp(gdivgs(PiI2(prec), -md), prec); pz = gpowers(z, md - 1);
  for (n = 1; n <= md; ++n)
    cd = gadd(cd, gmul(xchar(chi, n), gel(pz, n%md + 1)));
  for (j = 1; j <= md + 1; ++j)
  {
    GEN sum_val = gen_0, expected_val;
    for (n = 1; n <= md; ++n)
      sum_val = gadd(sum_val, gmul(xchar(chi, n), gel(pz, (j*n)%md + 1)));
    expected_val = gmul(cd, gconj(xchar(chi, j)));
    abs_diff = gmax(gabs(gsub(sum_val, expected_val), prec), abs_diff);
  }
  if (!gequal0(abs_diff) && (gcmpgs(gaddsg(getlocalbitprec(prec2nbits(prec)) - 1, gdiv(glog(abs_diff, prec), glog(gen_2, prec))), 0) < 0))
    return 0;
  else
    return 1;
  return 0;
}

GEN
anon_0(GEN k, GEN chi)
{ return xchar(chi, gtos(k)); }

/* To be linked with pariRS */
GEN
series_h0(long n0, GEN s, GEN chi, long prec)
{
  if (lg(chi) == 2)
    return dirpowerssum(n0, gneg(s), prec);
  else
    return dirpowerssum0(stoi(n0), gneg(s), strtoclosure("anon_0", 1, chi), 0, prec);
}

GEN
series_residues_h0(GEN sel, GEN s, GEN chi, long prec)
{
  long n0 = itos(m_n0(sel)), num_of_poles = itos(m_np(sel)), k;
  GEN val = gen_0;
  for (k = -num_of_poles + 1; k <= num_of_poles + 1; ++k)
  {
    if (n0 + k > 0)
      val = gadd(val, gmul(gmul(phi_hat_h0(sel, k, prec), xchar(chi, n0 + k)), gpow(stoi(n0 + k), gneg(s), prec)));
  }
  return val;
}

GEN
integrand_h0(GEN sel, GEN s, GEN chi, GEN x, long prec)
{
  long md = lg(chi) - 1;
  GEN r0 = gel(sel, 2), al = gel(sel, 3), eps = gel(sel, 4);
  GEN zn, p1, ix = ginv(x);
  zn = gadd(r0, gdivgs(gmul(gmul(al, eps), gsub(x, ix)), 2));
  p1 = gexp(gdivgs(gmul(Pi2n(0, prec), gsqr(zn)), md), prec);
  p1 = gmul(p1, gmul(gpow(zn, gneg(s), prec), gmul(gmul(al, eps), gadd(x, ix))));
  if (md == 1)
    p1 = gdiv(gmul(p1, gen_I()), gmul2n(gsin(gmul(mppi(prec), zn), prec), 2));
  else
    p1 = gdivgs(gmul(p1, wd(chi, zn, prec)), -2);
  return p1;
}

GEN
anon_1(GEN j, GEN sel, GEN s, GEN chi, GEN lin_grid, long prec)
{
  return integrand_h0(sel, s, chi, gel(lin_grid, itos(j)), prec);
}

GEN
integral_h0(GEN sel, GEN s, GEN chi)
{
  GEN lin_grid = m_lin(sel);
  return gmul(m_h(sel), parsum(gen_1, stoi(lg(lin_grid) - 1), strtoclosure("anon_1", 4, sel, s, chi, lin_grid)));
}

GEN
mylog(GEN x, long prec)
{
  return gequal0(x) ? gneg(powis(stoi(10), 20))
                    : gdiv(glog(x, prec), glog(gen_2, prec));
}

GEN
solver(GEN fun, GEN a, GEN b, GEN B, long prec)
{
  GEN c, fa, fb, fc;
  long eps0 = 5 - prec2nbits(prec), N = 1;
  if (gcmp(a, b) > 0) {c = a; a = b; b = c; }
  fa = gadd(mylog(gabs(closure_callgen1prec(fun, gexp(a, prec), prec), prec), prec), B);
  fb = gadd(mylog(gabs(closure_callgen1prec(fun, gexp(b, prec), prec), prec), prec), B);
  if (gcmpgs(gmul(fa, fb), 0) > 0) pari_err(e_MISC, "same sign in solver");
  while (N <= 500)
  {
    c = gdivgs(gadd(a, b), 2);
    fc = gadd(mylog(gabs(closure_callgen1prec(fun, gexp(c, prec), prec), prec), prec), B);
    if (gexpo(fc) <= eps0 || gexpo(gsub(b, a)) <= eps0) return c;
    ++N;
    if (gsigne(fc) == gsigne(fa)) { a = c; fa = fc; }
    else { b = c; fb = fc; }
  }
  pari_err(e_MISC, "solver fails");
  return gen_0;
}

GEN
findq(GEN fun, GEN lq, long B, long prec)
{
  GEN q_est, q_low, q_hi, q_right, q_left, e_low, e_hi, low_val, high_val;
  q_est = gasinh(lq, prec);
  q_low = gdivgs(gmulsg(4, q_est), 5); q_hi = gdivgs(gmulsg(3, q_est), 2);
  e_low = gexp(q_low, prec); e_hi = gexp(q_hi, prec);
  low_val = gaddgs(mylog(gabs(closure_callgen1prec(fun, e_low, prec), prec), prec), B);
  high_val = gaddgs(mylog(gabs(closure_callgen1prec(fun, e_hi, prec), prec), prec), B);
  if (gcmpgs(gmul(low_val, high_val), 0) < 0)
    q_right = solver(fun, q_low, q_hi, stoi(B), prec);
  else
    q_right = q_est;
  low_val = gaddgs(mylog(gabs(closure_callgen1prec(fun, ginv(e_low), prec), prec), prec), B);
  high_val = gaddgs(mylog(gabs(closure_callgen1prec(fun, ginv(e_hi), prec), prec), prec), B);
  if (gcmpgs(gmul(low_val, high_val), 0) < 0)
    q_left = gneg(solver(fun, gneg(q_low), gneg(q_hi), stoi(B), prec));
  else
    q_left = q_est;
  return bitprecision0(gmax(q_right, q_left), B);
}

GEN
fun_fun0(GEN x, GEN sel, GEN s, GEN chi, long prec)
{
  return integrand_h0(sel, s, chi, x, prec);
}

GEN
set_q_value(GEN sel, GEN s, GEN chi, long prec)
{
  GEN al = m_al(sel), lq, fun0;
  long md = lg(chi) - 1, B = prec2nbits(prec), LD = DEFAULTPREC;
  lq = gdiv(gsqrt(gdiv(gmulsg(B * md, glog(gen_2, LD)), Pi2n(1, LD)), LD), al);
  fun0 = strtoclosure("fun_fun0", 3, sel, s, chi);
  return findq(fun0, lq, B, LD);
}

GEN
setlin_grid_exp(GEN q, long m, long prec)
{
  GEN step, vex, w;
  long i;
  step = gdivgs(gmulsg(2, q), m - 1);
  vex = gpowers(gexp(step, prec), (m - 1)/2);
  w = cgetg(m+1, t_VEC); gel(w, (m + 1)/2) = gen_1;
  for (i = (m + 3)/2; i <= m; ++i)
  {
    GEN t1 = gel(vex, i - ((m - 1)/2));
    gel(w, i) = t1; gel(w, (m + 1) - i) = ginv(t1);
  }
  return w;
}

GEN
set_m_and_h_values(GEN q, long prec)	  /* vec */
{
  GEN h, m;
  long B = prec2nbits(prec);
  h = gdiv(sqrr(mppi(prec)), gmulsg(4 * B, glog(gen_2, prec)));
  m = stoi((2*gtos(gfloor(gdiv(q, h)))) + 1);
  return mkvec2(m, gdiv(gmulsg(2, q), gsubgs(m, 1)));
}

GEN
init(GEN s, GEN chi, GEN al, GEN num_of_poles, long prec)	  /* vec */
{
  GEN eps = gexp(PiI2n(-2, prec), prec), n0, r0, q, m, h, lin_grid, p1, p2, p3;
  if (!al) al = gen_0;
  if (!num_of_poles) num_of_poles = gen_1;
  p1 = build_n0_r0(s, lg(chi) - 1, prec);
  n0 = gel(p1, 1); r0 = gel(p1, 2);
  if (gequal0(al))
  { al = gcmpgs(gabs(gimag(s), prec), 100) < 0 ? ginv(stoi(4)) : gen_1; }
  if (!verify_character_is_primitive(chi, prec))
    pari_err(e_MISC, "nonprimitive chi");
  p2 = mkvec4(n0, r0, al, eps);
  q = set_q_value(p2, s, chi, prec);
  output(q);
  p3 = set_m_and_h_values(q, prec);
  m = gel(p3, 1); h = gel(p3, 2);
  lin_grid = setlin_grid_exp(q, itos(m), prec);
  return mkvecn(7, n0, r0, al, eps, h, lin_grid, num_of_poles);
}

GEN m_n0(GEN sel) { return gel(sel, 1); }
GEN m_al(GEN sel) { return gel(sel, 3); }
GEN m_h(GEN sel) { return gel(sel, 5); }
GEN m_lin(GEN sel) { return gel(sel, 6); }
GEN m_np(GEN sel) { return gel(sel, 7); }

GEN
total_value(GEN sel, GEN s, GEN chi, long prec)
{
  GEN series_and_residues_h0, val_our;
  series_and_residues_h0 = gsub(series_h0(gtos(m_n0(sel)), s, chi, prec), series_residues_h0(sel, s, chi, prec));
  val_our = gadd(integral_h0(sel, s, chi), series_and_residues_h0);
  return val_our;
}

GEN
xpquo(GEN s, GEN chi, long prec)
{
  long md = lg(chi) - 1, n;
  GEN cd, a, rho, z, pz, cs;
  z = gexp(gdivgs(PiI2(prec), -md), prec);
  pz = gpowers(z, md - 1);
  if (md == 1)
    return gmul(gpow(mppi(prec), gsub(s, ghalf), prec), gexp(gsub(glngamma(gdivgs(gsubsg(1, s), 2), prec), glngamma(gdivgs(s, 2), prec)), prec));
  cd = gen_0;
  for (n = 0; n < md; n++)
    cd = gadd(cd, gmul(xchar(chi, n), gel(pz, n + 1)));
  a = gdivgs(gsubsg(1, gel(chi, md)), 2);
  rho = gmul(gdiv(gpow(gen_I(), gdivgs(gneg(a), 2), prec), gsqrt(cd, prec)), gpow(stoi(md), ginv(stoi(4)), prec));
  cs = gsubsg(1, gconj(s));
  return gmul(gdiv(gconj(gmul(rho, gpow(divsr(md, mppi(prec)), gdivgs(cs, 2), prec))), gmul(rho, gpow(divsr(md, mppi(prec)), gdivgs(s, 2), prec))), gexp(gsub(gconj(glngamma(gdivgs(gadd(cs, a), 2), prec)), glngamma(gdivgs(gadd(s, a), 2), prec)), prec));
}

GEN
dirichlet_ours(GEN sel, GEN s, GEN chi, long prec)
{
  GEN cs, sum1, sum2, pre_fac;
  cs = gsubsg(1, gconj(s));
  sum1 = total_value(sel, s, chi, prec);
  pre_fac = xpquo(s, chi, prec);
  if (gequal(greal(s), ghalf) && gequal(gconj(chi), chi))
    sum2 = sum1;
  else
    sum2 = total_value(sel, cs, chi, prec);
  return gadd(sum1, gmul(pre_fac, gconj(sum2)));
}

/* chi=[chi(0),chi(1),...,chi(md-1)] */
GEN
RZchi(GEN s, GEN chi, GEN al, GEN num_of_poles, long prec)
{
  GEN val, sel;
  long B = prec2nbits(prec);
  if (!al) al = gen_0;
  if (!num_of_poles) num_of_poles = gen_1;
  if (gsigne(gimag(s)) > 0)
  {
    long prec1 = nbits2prec(B + 64);
    sel = init(s, chi, al, num_of_poles, prec1);
    val = bitprecision0(dirichlet_ours(sel, s, chi, prec1), B);
  }
  else
    val = gconj(RZchi(gconj(s), gconj(chi), al, num_of_poles, prec));
  return val;
}

