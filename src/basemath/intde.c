/* $Id$

Copyright (C) 2000  The PARI group.

This file is part of the PARI/GP package.

PARI/GP is free software; you can redistribute it and/or modify it under the
terms of the GNU General Public License as published by the Free Software
Foundation. It is distributed in the hope that it will be useful, but WITHOUT
ANY WARRANTY WHATSOEVER.

Check the License for details. You should have received a copy of it, along
with the package; see the file 'COPYING'. If not, write to the Free Software
Foundation, Inc., 59 Temple Place - Suite 330, Boston, MA 02111-1307, USA. */

/********************************************************************/
/**                                                                **/
/**                   DOUBLE EXPONENTIAL INTEGRATION               **/
/**                                                                **/
/********************************************************************/
#include "pari.h"
#include "paripriv.h"

/***********************************************************************/
/**                                                                   **/
/**                        INTEGRATION ROUTINES                       **/
/**                                                                   **/
/***********************************************************************/

GEN gp_eval(GEN x, void *dat);
#define EXPR_WRAP(code, call) \
{ GEN z; GEN __E = code; \
            push_lex(gen_0, __E); z = call; pop_lex(1); return z; }
#define EXPR_ARG __E, &gp_eval

/* integrate with trapeze formula over R until values become negligible */
GEN
integration_until(void* e, GEN (*f)(GEN x, void* e), GEN h, long moreprec, long prec)
{
  pari_sp av=avma;
  GEN kh, res, tmp, supres, absres, abstmp;
  long npoints=1, bitprec = bit_accuracy(prec)+moreprec;
  if (typ(h)!=t_REAL) pari_err(typeer,"integration_until : h must be real");
  kh=h;
  res = f(gen_0, e);
  supres = gen_0;
  for(;;npoints++) {
    tmp = gadd(f(negr(kh), e), f(kh, e));
    res = gadd(res, tmp);
    absres = gabs(res,prec);
    abstmp = gabs(tmp,prec);
    if( mpcmp(absres,supres) > 0 ) supres = absres; /* track max partial sum */
    if( !gequal0(abstmp) && gexpo(absres) - gexpo(abstmp) - 1 > bitprec ) {
      if(DEBUGLEVEL>0) fprintferr("npoints=%i\n",npoints);
      break;
    }
    kh = addrr(kh,h);
  }
  if(DEBUGLEVEL>2)
    pari_warn(warner, "[integration] precision lost = %ld bits\n",
              gexpo(supres) - gexpo(res) + gexpo(stoi(npoints)));
  res = gmul(res, h);
  return gerepileupto(av,res);
}

GEN
integration_until0(GEN code, GEN h, long moreprec, long prec)
{ EXPR_WRAP(code, integration_until(EXPR_ARG, h, moreprec, prec)); }

/* integration over [0,oo[ with exponential decay exp(-alpha*x^beta) */
GEN
integration_exp_until(void* e, GEN (*f)(GEN x, void* e),GEN alpha, GEN beta, GEN h, long moreprec/*=2*/, long prec)
{
  pari_sp av=avma;
  GEN kh;   /* real */
  GEN tmp, res, ebh, ebh_inv, ebkh, ebkh_inv, phikh, supres, absres, abstmp;
  long npoints=1, bitprec = bit_accuracy(prec)+moreprec;
  if (typ(h) != t_REAL)
          pari_err(typeer, "integration_exp_until");
  ebh = gexp(gmul(gneg(beta), h), prec);
  ebh_inv = ginv(ebh);
  ebkh = gmul(alpha, ebh);
  ebkh_inv = gdiv(alpha, ebh);
  kh = h;
  res = gmul(gmul(gaddsg(1, gmul(beta, alpha)), gexp(gneg(alpha), prec)), f(gexp(gneg(alpha), prec), e));
  supres = gen_0;
  for(;;npoints++)
  {
    phikh = gexp(gsub(kh, ebkh), prec);
    tmp = gmul(gmul(gaddsg(1, gmul(beta, ebkh)), phikh), f(phikh, e));
    phikh = gexp(gsub(negr(kh), ebkh_inv), prec);
    tmp = gadd(tmp, gmul(gmul(gaddsg(1, gmul(beta, ebkh_inv)), phikh), f(phikh, e)));
    res = gadd(res, tmp);
    absres = gabs(res,prec);
    abstmp = gabs(tmp,prec);
    if( mpcmp(absres,supres) > 0 ) supres = absres; /* track max partial sum */
    if( !gequal0(abstmp) && gexpo(absres) - gexpo(abstmp) - 1 > bitprec ) {
      if (DEBUGLEVEL > 0) pari_printf("npoints=%ld\n", npoints);
      break;
    }
    kh = addrr(kh, h);
    ebkh = gmul(ebkh, ebh);
    ebkh_inv = gmul(ebkh_inv, ebh_inv);
  }
  if (DEBUGLEVEL > 2)
    printf0("[integration] precision lost = %ld digits", mkvec(gceil(gdiv(glog(gmulsg(npoints,gabs(gdiv(supres, res), prec)), prec), glog(stoi(10), prec)))));
  res = gmul(res, h);
  return gerepileupto(av,res);
}
/*GP;install("integration_exp_until0","VEGGGD5,L,p","integration_exp_until");*/
GEN
integration_exp_until0(GEN code, GEN alpha, GEN beta, GEN h, long moreprec, long prec)
{ EXPR_WRAP(code, integration_exp_until(EXPR_ARG, alpha, beta, h, moreprec, prec)); }

GEN
integration_thsh_until(void* e, GEN (*f)(GEN x, void* e), GEN h, GEN lambda, long moreprec, long prec)
{
  pari_sp av=avma;
  GEN tmp, res, eh, eh_inv, ekh, ekh_inv, ch, sh, thsh, supres, absres, abstmp;
  long npoints=1, bitprec = bit_accuracy(prec)+moreprec;
  if (typ(h) != t_REAL) pari_err(typeer, "integration_thsh_until");
  eh = gexp(h, prec);
  eh_inv = ginv(eh);
  ekh = ekh_inv = gen_1;
  res = f(gen_0, e);
  supres = gen_0;
  for(;;npoints++)
  {
    ekh = gmul(ekh, eh);
    ekh_inv = gmul(ekh_inv, eh_inv);
    ch = gdivgs(gadd(ekh, ekh_inv), 2);
    sh = gdivgs(gmul(gsub(ekh, ekh_inv), lambda), 2);
    thsh = gth(sh, prec);
    tmp = gdiv(gmul(ch, gadd(f(thsh, e), f(gneg(thsh), e))), gsqr(gch(sh, prec)));
    res = gadd(res, tmp);
    absres = gabs(res,prec);
    abstmp = gabs(tmp,prec);
    if( mpcmp(absres,supres) > 0 ) supres = absres; /* track max partial sum */
    if( !gequal0(abstmp) && gexpo(absres) - gexpo(abstmp) - 1 > bitprec ) {
      if (DEBUGLEVEL > 0) pari_printf("npoints=%ld\n", npoints);
      break;
    }
  }
  if (DEBUGLEVEL > 2)
    printf0("[integration] precision lost = %ld digits", mkvec(gceil(gdiv(glog(gmulsg(npoints,gabs(gdiv(supres, res), prec)), prec), glog(stoi(10), prec)))));
  res = gmul(res, gmul(h, lambda));
  return gerepileupto(av,res);
}

/*GP;install("integration_thsh_until0","VEGGD5,L,p","integration_thsh_until");*/
GEN
integration_thsh_until0(GEN code, GEN h, GEN lambda, long moreprec, long prec)
{ EXPR_WRAP(code, integration_thsh_until(EXPR_ARG, h, lambda, moreprec, prec)); }

/* compute integration step under various hypothesis */

/***********************************************************************/
/**                                                                   **/
/**                  COMPUTE INTEGRATION STEP                         **/
/**                                                                   **/
/***********************************************************************/

/* gp original code {{{ */
#if 0
/** hypotheses du theoreme DE 1
        norme = norm(hatg)
 */
pas_h_DE1(norme,tau,D) = {
        my(h);
        h = 2*Pi*tau/(D+log(4*norme+2*exp(-D)));
        if(default(debug)>1,
                        printf("\th=%1.2e\n",h)
                );
        return(h);
};
addhelp(pas_h_DE1,"pas_h_DE1(norme,tau,D)");

/** hypotheses du theoreme DE 2
        g = O(e^{-a e^b})
        g <= M2 sur Delta_t
 */
pas_h_DE2(M2,alpha,beta,tau,D) = {
        my(h,at,bt);
        if(beta*tau<Pi/2,delta=1/tan(beta*tau),delta=0);
        bt = atan((D-beta*delta*tau)/(delta*D+beta*tau));
        at = alpha*(cos(bt)-delta*sin(bt));
        h = 2*Pi*bt/(beta*(D+log(4*M2*exp(-at)/(at*beta)+2*exp(-D))));
        if(default(debug)>1,
                        printf("\th=%1.2e\n",h)
                );
        return(h);
};
addhelp(pas_h_DE2,"pas_h_DE2(M2,alpha,beta,tau,D)");

/** hypotheses du theoreme DE 3
        g = O(e^{-a e^b})
        g <= M2e^{l z+Ae^g z} sur Delta_t
 */
/* premier cas : A = 0 */
pas_h_DE3_noA(M2,alpha,beta,lambda,tau,D) = {
        my(Dtilde,a,t,delta,at,Ct,l);
        if(lambda=0,return(pas_h_DE2(M2,alpha,beta,tau,D)));
        a = alpha*beta*(sin(beta*tau)+1/sin(beta*tau));
        l = (lambda+1)/beta;
        Dtilde = (D+log(4*M2+2*exp(-D)))/l+log(l/a)-1;
        /* ne pas descendre en dessous de tau/2 */
        if(tau/2*log(tau/2)+tau-tau/2*(Dtilde+1)>=0,
                        t = tau/2,
                        \\t = tau-solve(x=exp(-D),tau/2,x*log(x)+tau-x*(Dtilde+1))
                        t = tau*(1-1/Lx(exp(Dtilde+1)/tau));
                );
        if(beta*tau>=Pi/2,delta=0,delta=1/tan(beta*tau));
        at = alpha*(cos(beta*t)-delta*sin(beta*t));
        Ct = l*(log(l/at)-1);
        return(pas_h_DE1(M2,t,D+Ct));
};
addhelp(pas_h_DE3_noA,"pas_h_DE3_noA(M2,alpha,beta,lambda,tau,D)");
pas_h_DE3(M2,alpha,beta,lambda,A,gamma_,tau,D) = {
        my(a1,l,U,Dtilde,X,t,at,At,Ct);
        if(A<=0,return(pas_h_DE3_noA(M2,alpha,beta,lambda,tau,D)));
        /* at ~ a1(tau-t) = Ux */
        a1 = alpha*beta*(sin(beta*tau)+1/sin(beta*tau));
        /* Ct ~ U x^(-l) */
        l =  gamma_/(beta-gamma_);
        U = A*((A*gamma_+lambda+1)/(beta*a1))^l-a1*((A*gamma_)/(beta*a1))^(l+1);
        Dtilde = D+log(4*M2+2*exp(-D));
        /* t = tau-X */
        X = myXsolve(tau,Dtilde,l,U);
        t = max(tau-X,tau/2);
        if(beta*tau>=Pi/2,delta=0,delta=1/tan(beta*tau));
        at = alpha*(cos(beta*t)-delta*sin(beta*t));
        At = A*cos(gamma_*t)/cos(gamma_*tau);
        num = At*gamma_+lambda+1; den = at*beta;
        Ct = At*(num/den)^l -at*(At*gamma_/den)^(l+1)
                +(lambda+1)/(beta-gamma_)*log(num/den);
        if(default(debug)>1,
                        printf("\tt=tau-%1.2e\n\tCt=%1.2e\n",X,Ct)
                );
        return(pas_h_DE1(M2,t,D+Ct));
};
addhelp(pas_h_DE3,"pas_h_DE3(M2,alpha,beta,lambda,A,gamma,tau,D)");
#endif
/* }}} */

/* hypothesis of thDE1: norme = norm(hatg) */
GEN
pas_h_DE1(GEN norme, GEN tau, GEN D, long prec)
{
  GEN h = gen_0;
  h = gdiv(gmul(mulsr(2, mppi(prec)), tau), gadd(D, glog(gadd(gmulsg(4, norme), gmulsg(2, gexp(gneg(D), prec))), prec)));
  if (DEBUGLEVEL > 1) printf0("\th=%1.2e\n", mkvec(h));
  return h;
}

/* hypothesis of thDE2:
g = O(e^{-ae^b})
g <= M2 over D_t
*/
GEN
pas_h_DE2(GEN M2, GEN alpha, GEN beta, GEN tau, GEN D, long prec)
{
  GEN h = gen_0, at = gen_0, bt = gen_0, delta = pol_x(fetch_user_var("delta"));
  if (gcmp(gmul(beta, tau), divrs(mppi(prec), 2)) < 0)
    delta = ginv(gtan(gmul(beta, tau), prec));
  else
    delta = gen_0;
  bt = gatan(gdiv(gsub(D, gmul(gmul(beta, delta), tau)), gadd(gmul(delta, D), gmul(beta, tau))), prec);
  at = gmul(alpha, gsub(gcos(bt, prec), gmul(delta, gsin(bt, prec))));
  h = gdiv(gmul(mulsr(2, mppi(prec)), bt), gmul(beta, gadd(D, glog(gadd(gdiv(gmul(gmulsg(4, M2), gexp(gneg(at), prec)), gmul(at, beta)), gmulsg(2, gexp(gneg(D), prec))), prec))));
  if (DEBUGLEVEL > 1) printf0("\th=%1.2e\n", mkvec(h));
  return h;
}

/** hypotheses of thDE3:
g = O(e^{-a e^b})
g <= M2e^{l z+Ae^gz} sur D_t
*/
GEN
pas_h_DE3_noA(GEN M2, GEN alpha, GEN beta, GEN lambda, GEN tau, GEN D, long prec)
{
  GEN Dtilde = gen_0, a = gen_0, t = gen_0, delta = gen_0, at = gen_0, Ct = gen_0, l = gen_0;
  if (!gequal0(lambda = gen_0))
    return pas_h_DE2(M2, alpha, beta, tau, D, prec);
  a = gmul(gmul(alpha, beta), gadd(gsin(gmul(beta, tau), prec), ginv(gsin(gmul(beta, tau), prec))));
  l = gdiv(gaddgs(lambda, 1), beta);
  Dtilde = gsubgs(gadd(gdiv(gadd(D, glog(gadd(gmulsg(4, M2), gmulsg(2, gexp(gneg(D), prec))), prec)), l), glog(gdiv(l, a), prec)), 1);
  /* do not go under tau/2 */
  if (gcmpgs(gsub(gadd(gmul(gdivgs(tau, 2), glog(gdivgs(tau, 2), prec)), tau), gmul(gdivgs(tau, 2), gaddgs(Dtilde, 1))), 0) >= 0)
    t = gdivgs(tau, 2);
  else
    /*t = tau-solve(x=exp(-D),tau/2,x*log(x)+tau-x*(Dtilde+1)) */
    t = gmul(tau, gsubsg(1, ginv(glambertX(gdiv(gexp(gaddgs(Dtilde, 1), prec), tau), prec))));
  if (gcmp(gmul(beta, tau), divrs(mppi(prec), 2)) >= 0)
    delta = gen_0;
  else
    delta = ginv(gtan(gmul(beta, tau), prec));
  at = gmul(alpha, gsub(gcos(gmul(beta, t), prec), gmul(delta, gsin(gmul(beta, t), prec))));
  Ct = gmul(l, gsubgs(glog(gdiv(l, at), prec), 1));
  return pas_h_DE1(M2, t, gadd(D, Ct), prec);
}

struct Xsolve_E {
  GEN l, U, tau, Dtilde;
  long prec;
};

GEN
Xsolvef(GEN x,void* E) {
  struct Xsolve_E *e = (struct Xsolve_E *) E;
  return gsub(gadd(gmul(e->Dtilde, gpow(x, gaddgs(e->l, 1), e->prec)), gmul(e->U, x)), gmul(gmul(e->l, e->U), gsub(e->tau, x)));
}

GEN
myXsolve(GEN tau,GEN Dtilde, GEN l, GEN U, long prec) {
  struct Xsolve_E e;
  e.tau = tau;
  e.Dtilde = Dtilde;
  e.U = U;
  e.prec = prec;
  return zbrent(&e, &Xsolvef, gen_0, tau, prec);
}

GEN
pas_h_DE3(GEN M2, GEN alpha, GEN beta, GEN lambda, GEN A, GEN gamma_, GEN tau, GEN D, long prec)
{
  GEN a1 = gen_0, l = gen_0, U = gen_0, Dtilde = gen_0, X = gen_0, t = gen_0, at = gen_0, At = gen_0, Ct = gen_0, delta = pol_x(fetch_user_var("delta")), num = pol_x(fetch_user_var("num")), den = pol_x(fetch_user_var("den"));
  if (gcmpgs(A, 0) <= 0)
    return pas_h_DE3_noA(M2, alpha, beta, lambda, tau, D, prec);
  /* at ~ a1(tau-t) = Ux */
  a1 = gmul(gmul(alpha, beta), gadd(gsin(gmul(beta, tau), prec), ginv(gsin(gmul(beta, tau), prec))));
  /* Ct ~ U x^(-l) */
  l = gdiv(gamma_, gsub(beta, gamma_));
  U = gsub(gmul(A, gpow(gdiv(gaddgs(gadd(gmul(A, gamma_), lambda), 1), gmul(beta, a1)), l, prec)), gmul(a1, gpow(gdiv(gmul(A, gamma_), gmul(beta, a1)), gaddgs(l, 1), prec)));
  Dtilde = gadd(D, glog(gadd(gmulsg(4, M2), gmulsg(2, gexp(gneg(D), prec))), prec));
  /* t = tau-X */
  X = myXsolve(tau, Dtilde, l, U, prec);
  t = gmax(gsub(tau, X), gdivgs(tau, 2));
  if (gcmp(gmul(beta, tau), divrs(mppi(prec), 2)) >= 0)
    delta = gen_0;
  else
    delta = ginv(gtan(gmul(beta, tau), prec));
  at = gmul(alpha, gsub(gcos(gmul(beta, t), prec), gmul(delta, gsin(gmul(beta, t), prec))));
  At = gdiv(gmul(A, gcos(gmul(gamma_, t), prec)), gcos(gmul(gamma_, tau), prec));
  num = gaddgs(gadd(gmul(At, gamma_), lambda), 1);
  den = gmul(at, beta);
  Ct = gadd(gsub(gmul(At, gpow(gdiv(num, den), l, prec)), gmul(at, gpow(gdiv(gmul(At, gamma_), den), gaddgs(l, 1), prec))), gmul(gdiv(gaddgs(lambda, 1), gsub(beta, gamma_)), glog(gdiv(num, den), prec)));
  if (DEBUGLEVEL > 1)
    printf0("\tt=tau-%1.2e\n\tCt=%1.2e\n", mkvec2(X, Ct));
  return pas_h_DE1(M2, t, gadd(D, Ct), prec);
}
/***********************************************************************/
/**                                                                   **/
/**                  INCOMPLETE GAMMA FUNCTION                        **/
/**                  via numerical integration                        **/
/**                                                                   **/
/***********************************************************************/

struct incgamfunc_E {
  GEN s, X, eit;
  long prec;
};

GEN
incgamfunc(GEN t,void* E) {
  struct incgamfunc_E *e = (struct incgamfunc_E *) E;
  return gexp(gsub(gmul(e->s,glog(gaddsg(1,gdiv(t,e->X)),e->prec)),t),e->prec);
}

GEN
incgamfunc_angle(GEN t,void* E) {
  struct incgamfunc_E *e = (struct incgamfunc_E *) E;
  t = gmul(t, e->eit);
  return gexp(gsub(gmul(e->s,glog(gaddsg(1,gdiv(t,e->X)),e->prec)),t),e->prec);
}

GEN
incgamintegrate(GEN s, GEN X, GEN alpha, GEN h, long prec)
{
  struct incgamfunc_E e;
  e.s = s;
  e.X = X;
  e.prec = prec;
  return integration_exp_until(&e, &incgamfunc, alpha, gen_1, h, 2, prec);
}

GEN
incgamintegrate_angle(GEN s, GEN X, GEN eit, GEN alpha, GEN h, long prec)
{
  struct incgamfunc_E e;
  e.s = s;
  e.X = X;
  e.eit = eit;
  e.prec = prec;
  return gmul(eit, integration_exp_until(&e, &incgamfunc_angle, alpha, gen_1, h, 2, prec));
}

/* choose cone T_tau not containing X */
GEN
param_tau(GEN X, long prec)
{
  GEN x = pol_x(fetch_user_var("x")), y = pol_x(fetch_user_var("y"));
  x = greal(X);
  y = gimag(X);
  if (gcmpgs(x, 0) >= 0) return strtor("1.508", prec); /* ~0.96*Pi/2 */
  return gmul(strtor("0.96", prec), gatan(gdiv(gneg(y), x), prec));
}
/* majoration on the cone T_tau */
GEN
maj_R(GEN s, GEN X, GEN teta, long prec)          /* real */
{
  GEN u, v, x, y, lambda;         /* mp */
  GEN mu, d, root, x0, y0, maj_mod, maj_arg;      /* real */
  GEN tmp = pol_x(fetch_user_var("tmp"));
  v = gimag(s);
  u = greal(gsubgs(s, 1));
  x = greal(X);
  y = gimag(X);
  lambda = gmul(strtor("0.1", prec), gcos(teta, prec));
  mu = gsub(gcos(teta, prec), lambda);
  /* product of imaginary parts -im(s)*arg(X+r*exp(I*teta)) */
  /* max on a ray : rotation of -Pi/2-teta to make it vertical */
  x0 = gadd(gmul(mpneg(x), gsin(teta, prec)), gmul(y, gcos(teta, prec)));
  /* >0 */
  y0 = gsub(gmul(mpneg(x), gcos(teta, prec)), gmul(y, gsin(teta, prec)));
  if (!signe(x0))
  { /* constant angle on the ray, no need to introduce lambda */
    lambda = gen_0;
    mu = gcos(teta, prec);
    maj_arg = gmul(mpneg(v), teta);
  }
  else
  {
    if (gcmpgs(x0, 0) < 0)
      /* 0 is above the ray : rotation Pi/2-teta is better */
      /* it amounts to set v=-v */
      v = mpneg(v);
    /* value r=0 */
    maj_arg = gmul(mpneg(v), gadd(gsub(divrs(mppi(prec), 2), teta), gatan(divrr(y0, x0), prec)));
  }
  if (mpcmp(lambda, gen_0) > 0)
  { /* if lambda>0, two other points to consider */
    if (mpcmp(mpabs(v), mpmul(lambda, mpabs(x0))) > 0)
    {
      long i;
      d = gmul(x0, gsqrt(gsubgs(gdiv(v, mpmul(lambda, x0)), 1), prec));
      root = addrr(y0, d);
      for (i = 1; i <= 2; ++i)
      {
        if (gcmpgs(root, 0) <= 0)
          break;
        maj_arg = gmax(maj_arg, gmul(mpneg(v), gadd(gsub(divrs(mppi(prec), 2), teta), gatan(divrr(subrr(y0, root), x0), prec))));
        root = subrr(root, mulsr(2, d));
      }
    }
  }
  else
    /* at infinity */
    maj_arg = gmax(maj_arg, gmul(v, teta));
  /* product of real parts */
  /* sup taken on r=0 and roots of r^2-2r(g teta+u/(2mu))+(x^2+y^2)+y teta/mu */
  maj_mod = gmul(u, glog(gabs(X, prec), prec));
  /* r=0 */
  d = subrr(sqrr(mpadd(y0, mpdiv(u, mulsr(2, mu)))), mpadd(mpadd(mpsqr(x), mpsqr(y)), divrr(y0, mu)));
  /* disc */
  if (gcmpgs(d, 0) >= 0)
  {
    long i;
    d = sqrtr(d);
    root = addrr(mpadd(y0, mpdiv(u, mulsr(2, mu))), d);
    for (i = 1; i <= 2; ++i)
    {
      if (gcmpgs(root, 0) <= 0) break;
      tmp = mpsub(mpdiv(mpmul(root, u), mu), divrr(y0, mu));
      maj_mod = gmax(maj_mod, gmul(gdivgs(u, 2), glog(tmp, prec)));
      root = subrr(root, mulsr(2, d));
    }
  }
  if (DEBUGLEVEL > 1)
    printf0("\t[maj_R] argument part < %1.3e ; module part < %1.3e\n", mkvec2(maj_arg, maj_mod));
  return addrr(mpabs(maj_arg), mpabs(maj_mod));
}

/* if x<alpha */
GEN
param_tetatau(GEN X, long prec)   /* vec */
{
  GEN x, y, alpha, tau1, tau2, teta, tau;         /* real */
  GEN p1, p2;     /* vec */
  x = greal(X);
  y = gabs(gimag(X), prec);
  alpha = gminsg(1, gmul(strtor("0.98", prec), gabs(X, prec)));
  if (mpcmp(x, alpha) >= 0)
  {
    p1 = cgetg(4, t_VEC);
    gel(p1, 1) = gen_0;
    gel(p1, 2) = divrs(mulrr(strtor("0.96", prec), mppi(prec)), 2);
    gel(p1, 3) = gcopy(alpha);
    /* right half plane : maximal angle */
    return p1;
  }
  else /* the vertex x-alpha is on the left, at the following angle */
    x = subrr(x, alpha);
  tau1 = gneg(gatan(divrr(y, x), prec));
  /* shift of contour of angle teta */
  teta = mulrr(strtor("0.47", prec), addrr(divrs(mppi(prec), 2), tau1));
  /* rotation teta */
  tau2 = param_tau(gsub(X, gmul(alpha, gexp(gmul(gen_I(), teta), prec))), prec);
  tau = gadd(param_tau(gsub(X, gmul(alpha, gexp(gmul(gen_I(), teta), prec))), prec), teta);
  if (DEBUGLEVEL > 0)
    printf0("tau1 = %2.2e\nteta = %2.2e\ntau2 = %2.2e\ntau = %2.2e\n", mkvec4(tau1, teta, tau2, tau));
  /* check */
  if (mpcmp(addrr(tau, teta), divrs(mppi(prec), 2)) >= 0)
  {
    pari_printf("*** Warning : teta+tau>Pi/2\n");
    tau = mulrr(strtor("0.98", prec), subrr(divrs(mppi(prec), 2), teta));
  }
  p2 = cgetg(4, t_VEC);
  gel(p2, 1) = gcopy(teta);
  gel(p2, 2) = gcopy(tau);
  gel(p2, 3) = gcopy(alpha);
  return p2;
}

/* install("incgamma","D0,G,D0,G,p") */
/* compute incgam(s,X) via numerical integration and shift of contour if
 * needed. Useful for small s and X of negative real part, defined on
 * negative reals */
GEN
incgamma(GEN s, GEN X, long prec)
{
  pari_sp av=avma;
  GEN D, Dcalc;   /* real */
  GEN tetatau = gen_0;
  GEN teta, tau, alpha;   /* real */
  GEN Y;          /* mp */
  GEN logM2, h;   /* real */
  GEN res, eit;   /* mp */
  if (gequal0(X)) return ggamma(s, prec);
  D = gmul(precision0(real_1(prec), 0), glog(stoi(10), prec));
  tetatau = param_tetatau(X, prec);
  teta = gcopy(gel(tetatau, 1));
  tau = gcopy(gel(tetatau, 2));
  alpha = gcopy(gel(tetatau, 3));
  eit = gexp(gmul(gen_I(), teta), prec);
  Y = gsub(X, gmul(alpha, eit)); /* origin of the cone */
  logM2 = gmax(maj_R(s, Y, subrr(teta, tau), prec), maj_R(s, Y, addrr(teta, tau), prec));
  h = pas_h_DE3_noA(mpexp(logM2), gmul(alpha, gcos(teta, prec)), gen_1, gen_1, tau, addrs(D, 2), prec);
  Dcalc = gceil(gdiv(mpadd(D, gmaxsg(5, maj_R(s, X, teta, prec))), glog(stoi(10), prec)));
  default0("realprecision", GSTR(GENtoGENstr(Dcalc)));
  h = precision0(h, itos(Dcalc));
  s = precision0(s, itos(Dcalc));
  X = precision0(X, itos(Dcalc));
  if (signe(teta))
    teta = precision0(teta, itos(Dcalc));
  else
    teta = real_0(prec);
  eit = precision0(eit, itos(Dcalc));
  alpha = precision0(alpha, itos(Dcalc));
  if (DEBUGLEVEL > 1)
  {
    pari_printf("\tDcalc = %Ps\n", Dcalc);
    printf0("\th=%1.3e\n\ttau=%1.3e\n\tteta=%1.3e\n\tlogM2=%1.3e\n\talpha=%1.3e\n", mkvecn(5, h, tau, teta, logM2, alpha));
  }
  res = incgamintegrate_angle(gsubgs(s, 1), X, eit, gmul(alpha, gcos(teta, prec)), h, prec);
  setrealprecision(gtos(ground(gdiv(D, glog(stoi(10), prec)))), &prec);
  return gerepileupto(av,gmul(res, gexp(gsub(gmul(gsubgs(s,1),glog(X,prec)),X), prec)));
}
