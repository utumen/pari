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
	if(DEBUGLEVEL>2) {
		  pari_warn(warner,"[integration] precision lost = %ld bits\n",
			  gexpo(supres) - gexpo(res) + gexpo(stoi(npoints)));
					}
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
	GEN kh;	  /* real */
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
			if (DEBUGLEVEL > 0)
				pari_printf("npoints=%ld\n", npoints);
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

GEN
integration_exp_until0(GEN code, GEN alpha, GEN beta, GEN h, long moreprec, long prec)
{ EXPR_WRAP(code, integration_exp_until(EXPR_ARG, alpha, beta, h, moreprec, prec)); }

/* compute integration step under various hypothesis */

/***********************************************************************/
/**                                                                   **/
/**                  COMPUTE INTEGRATION STEP                         **/
/**                                                                   **/
/***********************************************************************/

/* gp original code {{{ */
#if 0
/** hypothèses du théorème DE 1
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

/** hypothèses du théorème DE 2
	g = O(e^{-αe^β})
	g ≤ M2 sur Δ_τ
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

/** hypothèses du théorème DE 3
	g = O(e^{-αe^β})
	g ≤ M2e^{λz+Ae^γz} sur Δ_τ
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
  if (DEBUGLEVEL > 1)
    printf0("\th=%1.2e\n", mkvec(h));
  return h;
}

/* hypothesis of thDE2:
g = O(e^{-αe^β})
g ≤ M2 over Δ_τ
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
  if (DEBUGLEVEL > 1)
    printf0("\th=%1.2e\n", mkvec(h));
  return h;
}

/** hypothèses of thDE3:
g = O(e^{-αe^β})
g ≤ M2e^{λz+Ae^γz} sur Δ_τ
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
	GEN l;
	GEN U;
	GEN tau;
	GEN Dtilde;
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
	e.U=U;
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

