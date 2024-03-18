#include "pari.h"
#include "paripriv.h"

long
TotalDegree(GEN F)
{
  GEN Fi;
  long D,d,di,i;
  if(gequal0(F)) return -1;
  if(typ(F)!=t_POL) return 0;
  d = degree(F);
  D = -1;
  for(i=0;i<=d;i++)
  {
    Fi = gel(F,i+2);
    if(gequal0(Fi)) continue;
    di = i+TotalDegree(Fi);
    if(di>D) D = di;
  }
  return D;
}

GEN
PolHomogenise(GEN f, GEN z, long D)
{
  pari_sp av = avma;
  GEN F;
  long d,i;
  if(gequal0(f)) return gcopy(gen_0);
  if(typ(f)!=t_POL)
  {
    if(D==-1) return gcopy(f);
    F = gmul(f,gpowgs(z,D));
    return gerepileupto(av,F);
  }
  F = gcopy(f);
  d = degree(f);
  if(D==-1) D = TotalDegree(F);
  for(i=0;i<=d;i++)
  {
    gel(F,i+2) = PolHomogenise(gel(f,i+2),z,D-i);
  }
  return gerepilecopy(av,F);
}

GEN
RgXY_RgX_div(GEN N, GEN D, ulong dy)
{
  pari_sp av = avma;
  GEN V,N1,D1,G,R;
  ulong vx,vy,dx,i,dG;
  V = variables_vecsmall(N);
  if(lg(V)<3 || lg(variables_vecsmall(D))==1)
    return gdiv(N,D);
  vx = V[1];
  vy = V[2];
  dx = degpol(N);
  N1 = RgXY_swap(N,dy,vy);
  dy = degpol(N1);
  D1 = gcopy(D);
  setvarn(D1,vy);
  V = cgetg(dy+3,t_VEC);
  for(i=0;i<=dy;i++)
  {
    gel(V,i+1) = gel(N1,i+2);
  }
  gel(V,dy+2) = D1;
  G = content0(V,NULL);
  for(i=0;i<=dy;i++)
  {
    gel(N1,i+2) = RgX_div(gel(N1,i+2),G);
  }
  dG = degpol(G);
  if(degpol(D1)==dG)
  {
    N1 = RgXY_swap(N1,dx-dG,vy);
    return gerepilecopy(av,N1);
  }
  D1 = RgX_div(D1,G);
  setvarn(D1,vx);
  R = cgetg(3,t_RFRAC);
  gel(R,1) = RgXY_swap(N1,dx-dG,vy);
  gel(R,2) = D1;
  return gerepilecopy(av,R);
}

// Zeta functions

GEN
ZetaFromPointCount(GEN N, ulong p, ulong g)
{
  pari_sp av = avma;
  GEN Z,L,Pi;
  ulong i;
  if(g==0)
    return pol_1(0);
  Z = cgetg(g+2,t_SER);
  Z[1] = 0;
  setsigne(Z,1);
  setvarn(Z,0);
  setvalp(Z,1);
  for(i=1;i<=g;i++) gel(Z,i+1) = gdiv(utoi(N[i]),utoi(i));
  Z = gexp(Z,0);
  Z = gmul(Z,deg1pol_shallow(gen_1,gen_m1,0));
  Z = gmul(Z,deg1pol_shallow(utoi(p),gen_m1,0));
  L = cgetg(2*g+3,t_POL);
  L[1] = 0;
  setvarn(L,0);
  setsigne(L,1);
  gel(L,2*g+2) = gen_1;
  for(i=1;i<=g;i++) gel(L,2*g+2-i) = gel(Z,i+2);
  Pi = gen_1;
  for(i=1;i<=g;i++)
  {
    Pi = muliu(Pi,p);
    gel(L,g+2-i) = mulii(gel(L,g+2+i),Pi);
  }
  return gerepilecopy(av,L);
}

ulong
CrvZeta_loc(GEN f, GEN BadU, GEN T, ulong p, GEN u1, GEN s, ulong r, ulong l)
{ /* q-1 = (p-1)*r
     Fq* = Z/(q-1) ->> Z/(p-1), work in fibre u1*<s>, s=g^(p-1), u1 = g^l */
  // TODO f FlxX, BadU Flx
  pari_sp av = avma, av1;
  GEN u,fu,done;
  ulong n,m,i,i1;
  n = 0;
  u = u1;
  done = cgetg(r+1,t_VECSMALL);
  for(i=1;i<=r;i++)
    done[i] = 0;
  av1 = avma;
  for(i=1;i<=r;i++)
  {
    u = Flxq_mul(u,s,T,p);
    if(gc_needed(av1,3)) u = gerepileupto(av1,u);
    if(done[i])
      continue;
    m = 0;
    if(lgpol(Flx_Flxq_eval(BadU,u,T,p))==0)
    {
      //pari_printf("u=%Ps is a root of BadU=%Ps\n",Flx_to_ZX(u),Flx_to_ZX(BadU));
      continue;
    }
    fu = FlxY_Flxq_evalx(f,u,T,p);
    m = FlxqX_nbroots(fu,T,p);
    //pari_printf("At x=%Ps, fu=%Ps -> %lu\n",Flx_to_ZX(u),FlxX_to_ZXX(fu),m);
    i1 = i;
    while(done[i1]==0)
    {
      done[i1]=1;
      n += m;
      i1 = (i1*p+l)%r;
      if(i1==0) i1=r;
    }
  }
  //pari_printf("Done: %Ps\n",done);
  return gc_ulong(av,n);
}

#define PLNCRV_MAXREDABS 8
#define PLNCRV_MAXREDBEST 42

/* TODO remove (for test purposes) */

long myvarn(GEN G) { return varn(G); }

/* Geometry in Z^2 with t_VECSMALLs */

GEN
sEqnLineJoin(GEN P, GEN Q, int s)
{
	/* P, Q Vecsmalls of size 2
     Finds ax+by=c through P and Q
		 if s, set b >= 0;
		 otherwise a,b have sign of -dx,dy. */
	long xP,xQ,yP,yQ,a,b,c,g;
	xP=P[1]; yP=P[2]; xQ=Q[1]; yQ=Q[2];
	a = yP-yQ;
	b = xQ-xP;
	c = xQ*yP-yQ*xP;
	g = cgcd(a,b);
	if(g==0) pari_err(e_MISC,"Non-distinct points");
	g = cgcd(g,c);
	a/=g; b/=g; c/=g;
	if(s && b<0) { a=-a; b=-b; c=-c; }
	return mkvecsmall3(a,b,c);
}

long
sEqnLineEval(GEN L, GEN P)
{ /* Vecsmalls [a,b,c],[x,y] -> ax+by-c */
	return L[1]*P[1]+L[2]*P[2]-L[3];
}

long
sCrossProd2(GEN A, GEN B, GEN C)
{
	return (B[1]-A[1])*(C[2]-A[2])-(B[2]-A[2])*(C[1]-A[1]);
}

GEN
ConvexHullEqn(GEN Pts)
{
  pari_sp av = avma;
	ulong n,i,nL,nU,h;
	GEN L,U,P,V,H;
  n = lg(Pts);
  Pts = vecsort0(Pts,NULL,0);
  L = cgetg(t_VEC,n);
  U = cgetg(t_VEC,n);
  nU = nL = 0;
  for(i=1;i<n;i++) /* Lower part of hull */
	{
    P = gel(Pts,i);
    for( ; nL>=2 && sCrossProd2(gel(L,nL-1),gel(L,nL),P)<=0 ; nL--) {}
    nL++;
    gel(L,nL) = P;
	}
  for(i=n-1;i;i--) /* Upper part of hull */
	{
    P = gel(Pts,i);
    for( ; nU>=2 && sCrossProd2(gel(U,nU-1),gel(U,nU),P)<=0; nU--) {}
    nU++;
    gel(U,nU) = P;
	}
  h = nL+nU;
  V = cgetg(h,t_VEC); /* Whole hull, as vertices */
  for(i=1;i<nL;i++) gel(V,i) = gel(L,i);
  for(i=1;i<=nU;i++) gel(V,i+nL-1) = gel(U,i);
	H = cgetg(h-1,t_VEC); /* Whole hull, as line equations */
	for(i=1;i<h-1;i++) gel(H,i) = sEqnLineJoin(gel(V,i),gel(V,i+1),0);
	return gerepileupto(av,H);
}

/* Algebraic extensions */

GEN
ExtApply(GEN X, long a, GEN aB)
{ /* X = Mod(F(a),A(a)) -> F(aB) */
	pari_sp av = avma;
	//printf("ExtApply\n");
	X = lift0(X,a);
	X = gsubst(X,a,aB);
	return gerepileupto(av,X);
}

/* K ground field coded by vector [p,data] where
 * p = characteristic
 * data = nfinit() if K number field
 * data = a t_FFELT if K=Fq
 * data = 0 if K = Q or Fp
 * TODO support other fields? */

int
IsPolOver(GEN F, GEN K)
{
	pari_sp av = avma;
	long vF;
	GEN vK;
	ulong nvK,i;
	if(typ(F) != t_POL)
		return 0;
	vF = varn(F);
	vK = variables_vecsmall(K);
	nvK = lg(vK);
	for(i=1;i<nvK;i++)
		if(vK[i]==vF) return gc_int(av,0);
	return gc_int(av,1);
}

int
IsSomeSortOfNF(GEN K)
{
	long t = nftyp(K);
	return t==typ_NF||t==typ_BNF||t==typ_BNR;
}

GEN
RootRed(GEN F, GEN K)
{
	pari_sp av = avma;
	GEN p,Kdata,nf,T,z;
	long d;
	if(IsPolOver(F,K)==0)
	{ /* Constant */
		z = cgetg(3,t_VEC);
		gel(z,1) = gen_0;
		gel(z,2) = gcopy(F);
		return z;
	}
	d = degpol(F);
	if(d==1)
	{ /* Deg 1 */
		z = cgetg(3,t_VEC);
		gel(z,1) = gen_0;
		if(gequal1(gel(F,3)))
			gel(z,2) = gneg(gel(F,2));
		else
			gel(z,2) = gdiv(gneg(gel(F,2)),gel(F,3));
		return z;
	}
	p = gel(K,1); /* Charact */
	z = NULL;
	if(gequal0(p))
	{ /* Charact 0 -> maybe polred */
		Kdata = gel(K,2);
		if(gequal0(Kdata))
		{ /* Over Q */
			if(d<=PLNCRV_MAXREDBEST)
      {
        if(d<=PLNCRV_MAXREDABS)
        {
          z = polredabs0(F,nf_ORIG|nf_PARTIALFACT);
        }
        else
          z = polredbest(F,1);
			}
		}
		else
		{
			T = get_nfpol(Kdata,&nf);
			if(nf)
			{ /* Over nf */
				if(d*degpol(T)<=PLNCRV_MAXREDBEST)
					z = rnfpolredbest(nf,F,1);
			}
		}
		if(z==NULL) /* Other cases */
		{
			z = cgetg(3,t_VEC);
			gel(z,1) = gcopy(F);
			gel(z,2) = gmodulo(pol_x(varn(F)),F);
		}
	}
	else /* Charact p */
	{
		z = cgetg(3,t_VEC);
    gel(z,1) = gcopy(F);
    gel(z,2) = gmodulo(gmodulo(pol_x(varn(F)),p),F);
	}
	return gerepileupto(av,z);
}


/* f(x) in L[x], L = K(a)/A(a)
     factors as prod f_i^e_i, f_i(x) irred in L[x]
		 ignore multiplicities e_i
     -> M_i = L[x]/f_i(x) ~ K[b]/B_i(b),
     r_i = x in M_i = root of f(x)
     returns vector_i of
     [B_i(a), r_i, a in M_i] */

GEN
AlgFactor_Q(GEN A, long a, GEN f)
{
	pari_sp av = avma;
	GEN fa,fi,eq,B,aB,k,r,red,res;
	ulong n,i,d;
	long x = varn(f);
	if(A && gequal0(A)) A = NULL;
	if(A)
  	fa = nffactor(A,f);
	else
		fa = factor(f);
  fa = gel(fa,1);
  n = lg(fa);
	res = cgetg(n,t_VEC);
	/* TODO case A=NULL */
	for(i=1;i<n;i++)
	{
		fi = gel(fa,i);
		d = poldegree(fi,x);
		if(d==1)
		{
			r = gdiv(gneg(gel(fi,2)),gel(fi,3));
			if(A)
			{
				r = gmodulo(r,A);
				aB = gmodulo(pol_x(a),A);
				B = A;
			}
			else B = aB = gen_0;
		}
		else
		{
			if(A)
			{	
				eq = rnfequation2(A,fi);
				B = gel(eq,1);
				aB = gel(eq,2);
				k = gel(eq,3);
				setvarn(B,a);
				setvarn(gel(aB,2),a); gel(aB,1) = B;
			}
			else
				B = fi;
			setvarn(B,a);
			d = poldegree(B,a);
			if(d<=PLNCRV_MAXREDBEST)
			{
				if(d<=PLNCRV_MAXREDABS)
				{
					red = polredabs0(B,nf_ORIG|nf_PARTIALFACT);
				}
				else
					red = polredbest(B,1);
				B = gel(red,1);
				r = gel(red,2);
				if(A)
					aB = gsubst(gel(aB,2),a,r);
			}
			else
			{
				printf("Skipping polred over Q: degree %ld\n",d);
				r = gmodulo(pol_x(a),B);
			}
			if(A)
				r = gsub(r,gmul(k,aB));
			else
				aB = gen_0;
		}
		gel(res,i) = mkvec3(B,r,aB);
	}
	return gerepilecopy(av,res);
}

GEN
AlgFactor_nf(GEN K, GEN A, long a, GEN F)
{
	pari_sp av = avma;
	ulong n,i,d,dK,dA;
	long k,x,z;
	GEN fa,Fi,res,ki,DF,F1,s,R,Rk,DRk,g,U,V,a1;
	x = varn(F);
	dK = nf_get_degree(checknf(K));
	if(A==NULL || gequal0(A))
	{
		fa = gel(nffactor(K,F),1);
		n = lg(fa);
		res = cgetg(n,t_VEC);
		for(i=1;i<n;i++)
		{
			gel(res,i) = cgetg(4,t_VEC);
			gmael(res,i,3) = gen_0;
			Fi = gel(fa,i);
			d = poldegree(Fi,x);
			if(d==1)
			{
				gmael(res,i,1) = gen_0;
				gmael(res,i,2) = gdiv(gneg(gel(Fi,2)),gel(Fi,3));
			}
			else
			{
				setvarn(Fi,a);
				if(d*dK <= PLNCRV_MAXREDBEST)
				{
					Fi = rnfpolredbest(K,Fi,1);
					gmael(res,i,1) = gel(Fi,1);
					gmael(res,i,2) = gel(Fi,2);
				}
				else
				{
					printf("Skipping rnfpolredbest: total degree %lu\n",d*dK);
					gmael(res,i,1) = Fi;
					gmael(res,i,2) = gmodulo(pol_x(a),Fi);
				}
			}
		}
	}
	else
	{
		dA = poldegree(A,a);
		F = gmodulo(F,A);
		DF = deriv(F,x);
		DF = RgX_gcd(F,DF);
		F = gdiv(F,DF); /* Drop multiplicities */
		z = fetch_var();
		s = gmul(pol_x(a),pol_x(z));
		s = gsub(pol_x(x),s);
		F1 = gsubst(F,x,s);
		F1 = lift0(F1,a); /* F(x-z*a,a) */
		R = polresultant0(F1,A,a,0); /* R(x,z) = Res_a(above,A(a)) */
		for(k=0;;k=k>0?-k:1-k)
		{
		  ki = stoi(k);
			Rk = gsubst(R,z,ki);
			DRk = deriv(Rk,x);
			g = RgX_extgcd(DRk,Rk,&U,&V);
			if(degpol(g)==0) break;
		}
		//printf("k=%ld\n",k);
		U = gdiv(U,g);
		U = gmul(gneg(U),gsubst(deriv(R,z),z,ki));
		setvarn(U,a);
		/* Prepare s = x+k*a to handle linear factors below */
		if(k) s = gadd(pol_x(x),gmul(ki,pol_x(a)));
		fa = gel(nffactor(K,Rk),1);
		n = lg(fa);
		res = cgetg(n,t_VEC);
		for(i=1;i<n;i++)
		{
			gel(res,i) = cgetg(4,t_VEC);
			Fi = gel(fa,i);
			d = degpol(Fi);
			if(d==dA)
			{ /* Linear factor -> don't change model */
				if(k) Fi = gsubst(Fi,x,s);
				Fi = RgX_gcd(Fi,F);
				gmael(res,i,1) = A;
				gmael(res,i,2) = gdiv(gneg(gel(Fi,2)),gel(Fi,3));
				gmael(res,i,3) = gmodulo(pol_x(a),A);
			}
			else
			{
				setvarn(Fi,a);
				if(d*dA<=PLNCRV_MAXREDBEST)
				{
					a1 = RgX_rem(U,Fi); /* a1(a) */
					Fi = rnfpolredbest(K,Fi,1);
					gmael(res,i,1) = gel(Fi,1);
					gmael(res,i,3) = a1 = gsubst(a1,a,gel(Fi,2));
					gmael(res,i,2) = gsub(gel(Fi,2),gmul(ki,a1));
				}
				else
				{
					printf("Skipping rnfpolredbest: total degree %lu\n",d*dK);
					gmael(res,i,1) = Fi;
					gmael(res,i,3) = a1 = gmodulo(U,Fi);
					gmael(res,i,2) = gsub(pol_x(a),gmul(ki,a1));
				}
			}
		}
		delete_var();
	}
	return gerepilecopy(av,res);
}

GEN
AlgFactor_Fp(GEN p, GEN A, long a, GEN F)
{
	pari_sp av = avma;
	GEN fa,res,fi,T,Tp,Ap,Ax,a1,Fx;
	ulong n,i,d,e;
	long x;
	F = liftall(F);
  if(A==NULL || gequal0(A))
	{ /* Over Fp */
		setvarn(F,a);
		fa = gel(FpX_factor(F,p),1);
		n = lg(fa);
		res = cgetg(n,t_VEC);
		for(i=1;i<n;i++)
		{
			gel(res,i) = cgetg(4,t_VEC);
			gmael(res,i,3) = gmodulo(gen_0,p);
			fi = gel(fa,i);
			if(degpol(fi)==1)
			{
				gmael(res,i,1) = gen_0;
				gmael(res,i,2) = gmodulo(Fp_div(Fp_neg(gel(fi,2),p),gel(fi,3),p),p);
			}
			else
			{
				gmael(res,i,1) = fi;
				gmael(res,i,2) = gmodulo(pol_x(a),fi);
			}
		}
	}
	else
	{ /* Over Fq = Fp(a), A(a)=0 */
		x = varn(F);
		e = degpol(A);
		A = liftint(A);
		Ap = gmodulo(A,p);
		Ax = gcopy(A);
		setvarn(Ax,x);
		fa = gel(FpXQX_factor(F,A,p),1);
		n = lg(fa);
		res = cgetg(n,t_VEC);
		for(i=1;i<n;i++)
		{
			gel(res,i) = cgetg(4,t_VEC);
			fi = gel(fa,i);
			d = degpol(fi);
			if(d==1)
			{
				gmael(res,i,1) = Ap;
				gmael(res,i,2) = gmodulo(Fq_div(FpX_neg(gel(fi,2),p),gel(fi,3),A,p),Ap);
				gmael(res,i,3) = gmodulo(pol_x(a),Ap);
			}
			else
			{
				T = init_Fq(p,d*e,a);
				gmael(res,i,1) = Tp = gmodulo(T,p);
				a1 = gel(FqX_roots(Ax,T,p),1);
				gmael(res,i,3) = gmodulo(a1,Tp);
				Fx = gsubst(F,a,a1);
				gmael(res,i,2) = gmodulo(gel(FqX_roots(Fx,T,p),1),Tp);
			}
		}
	}
	return gerepilecopy(av,res);
}

GEN
FFT_to_FpXQXT_i(GEN X)
{ /* X(a) where a is a FF -> X('a) */
	long t;
	ulong n,i;
	t = typ(X);
	if(t==t_FFELT)
		return FF_to_FpXQ_i(X);
	if(t==t_INT)
		return X;
	if(t!=t_POL)
		pari_err_IMPL("other types");
	n = lg(X);
	for(i=2;i<n;i++)
		gel(X,i) = FFT_to_FpXQXT_i(gel(X,i));
	return X;
}

GEN
AlgExt_Fq(GEN Fqelt, GEN B, GEN F, long t)
{ /* Fq=Fp(a) where A(a)=0
     L = Fq(b) where B(b,a)=0
     F(x,a,b) in L[x] irreducible
     -> M=L[x]/F(x)=Fq(c) where C(c)=0.
     Return [C,x(c),b(c)]. */
	pari_sp av = avma,av1,av2;
	long a,b,X;
	ulong d,i,nfa;
	GEN p,A,T,at,Bt,bt,Ft,xt,faT,T1,xt1,bt1,res,ev;
	d = degpol(F);
	if(d==1)
	{
		xt = gdiv(gneg(gel(F,2)),gmodulo(gel(F,3),B));
		res = cgetg(4,t_VEC);
		gel(res,1) = gcopy(B);
		gel(res,2) = gcopy(xt);
		gel(res,3) = gmodulo(pol_x(varn(B)),B);
		return gerepileupto(av,res);
	}
	p = FF_p(Fqelt); A = FF_mod(Fqelt);
	a = varn(A); b = varn(B); X = varn(F);
	T = init_Fq(p,degpol(A)*degpol(B)*d,t); /* M ~ Fp[t]/T(t) */
	at = gel(FqX_roots(A,T,p),1); /* a(t) */
	Bt = gcopy(B);
	setvarn(Bt,X);
	Bt = gsubst(FFT_to_FpXQXT_i(Bt),a,at);
	bt = gel(FqX_roots(Bt,T,p),1); /* b(t) */
	Ft = gsubst(F,b,bt);
	Ft = gsubst(FFT_to_FpXQXT_i(Ft),a,at);
	xt = gel(FqX_roots(Ft,T,p),1); /* x(t) */
	setvarn(T,b);
	setvarn(xt,b);
	setvarn(bt,b);
	faT = gel(FFX_factor(T,Fqelt),1);
	nfa = lg(faT);
	res = cgetg(4,t_VEC);
	av1 = avma;
	for(i=1;i<nfa;i++)
	{
		gel(res,1) = T1 = gcopy(gel(faT,i));
		gel(res,2) = xt1 = gmodulo(xt,T1);
		gel(res,3) = bt1 = gmodulo(bt,T1);
		av2 = avma;
		ev = gsubst(F,b,bt1);
		ev = gsubst(ev,X,xt1);
		if(gequal0(ev))
		{
			set_avma(av2);
			return gerepileupto(av,res);
		}
		set_avma(av1);
	}
	pari_err_BUG("AlgExt_Fq");
	return NULL;
}

GEN
AlgFactor_Fq(GEN Fqelt, GEN B, long b, GEN F)
{ /* K=Fq=Fp(a) where A(a)=0
     L=Fq(b) where B(b,a)=0
     F(x,a,b) in L[x]
     Factor F=prod Fi^ei over L, and for each Fi,
     let Mi=L[x]/Fi(x)=Fq(c) where C(c)=0.
     Return vector_i of [C,x(c),b(c)] */
  pari_sp av = avma;
	GEN p,A,T,at,Bt,bt,M,ati,u,C=NULL,tab,tabj,Ft,fat,fa,res;
	long a,x,X;
	ulong m,n,mn,i,j,k,nfa;
	if(B==NULL || gequal0(B))
	{
		fa = gel(FFX_factor(F,Fqelt),1);
		nfa = lg(fa);
		bt = pol_x(b);
		res = cgetg(nfa,t_VEC);
		for(i=1;i<nfa;i++)
		{
			F = gel(fa,i);
			n = degpol(F);
			gel(res,i) = cgetg(4,t_VEC);
			gmael(res,i,3) = gen_0;
			if(n==1)
			{
				gmael(res,i,1) = gen_0;
				gmael(res,i,2) = gneg(gdiv(gel(F,2),gel(F,3))); /* Root in deg 1 */
			}
			else
			{
				setvarn(F,b);
				gmael(res,i,1) = F;
				gmael(res,i,2) = gmodulo(bt,F);
			}
		}
		return gerepilecopy(av,res);
	}
	p = FF_p_i(Fqelt);
	A = FF_mod(Fqelt);
	a = varn(A);
	x = varn(F);
	X = fetch_var_higher();
	m = FF_f(Fqelt); /* [K:Fp] */
	n = poldegree(B,b); /* [L:K] */
	mn = m*n; /* [L:Fp] */
	T = init_Fq(p,m*n,x); /* phi : L ~ Fp[t]/T(t) */
	at = gel(FpXQX_roots(A,T,p),1); /* a(t) = phi(a) */
	Bt = gcopy(B);
	setvarn(Bt,X);
	Bt = gsubst(FFT_to_FpXQXT_i(Bt),a,at);
	bt = gel(FpXQX_roots(Bt,T,p),1); /* b(t) = phi(b) */
	M = cgetg(m*n+1,t_MAT); /* Matrix of phi over Fp */
	for(i=0,ati=pol_1(x); i<m ; i++, ati=Fq_mul(ati,at,T,p))
	{
		for(j=0,u=ati; j<n ; j++,u=Fq_mul(u,bt,T,p))
		{
			C = gel(M,1+i+m*j) = cgetg(mn+1,t_COL);
			for(k=0;k<mn;k++)
				gel(C,k+1) = polcoef(u,k,x);
		}
	}
	/* Find phi^-1(t) */
	C = cgetg(mn+1,t_COL);
	gel(C,1) = gen_0; gel(C,2) = gen_1;
	for(k=3;k<=mn;k++) gel(C,k) = gen_0;
	C = FpM_FpC_gauss(M,C,p);
	tab = cgetg(n+2,t_POL); /* t(a,b) = phi^-1(t) */
	tab[1] = 0;
	setvarn(tab,b);
	for(j=0;j<n;j++)
	{
		tabj = cgetg(m+2,t_POL);
		tabj[1] = 0;
		setvarn(tabj,a);
		for(i=0;i<m;i++)
			gel(tabj,i+2) = gel(C,1+i+m*j);
		gel(tab,j+2) = Fq_to_FF(tabj,Fqelt);
	}
	Ft = gcopy(F);
	setvarn(Ft,X);
	Ft = gsubst(Ft,b,bt);
	Ft = gsubst(FFT_to_FpXQXT_i(Ft),a,at); /* F^phi(X) */
	fat = gel(FpXQX_factor(Ft,T,p),1); /* Facto of F over Fp[t]/T(t) */
	nfa = lg(fat);
	res = cgetg(nfa,t_VEC);
	for(i=1;i<nfa;i++)
	{
		/* Apply phi^-1 to transfer factor to L */
		fa = gel(fat,i);
		fa = gsubst(fa,x,tab);
		gel(res,i) = AlgExt_Fq(Fqelt,B,fa,x);
	}
	delete_var();
	return gerepilecopy(av,res);
}

GEN AlgFactor(GEN K, GEN A, long a, GEN f)
{
	GEN p,Kdata;
	//printf("Into ");
	//pari_printf("AlgFactor K=%Ps A=%Ps a=%Ps f=%Ps\n",K,A,pol_x(a),f);
	p = gel(K,1); /* characteristic */
	Kdata = gel(K,2);
	if(gequal0(p))
	{ /* Char 0 */
		if(gequal0(Kdata))
			return AlgFactor_Q(A,a,f);
		else
			return AlgFactor_nf(Kdata,A,a,f);
	}
	else
	{ /* Char p */
		if(gequal0(Kdata))
			return AlgFactor_Fp(p,A,a,f);
		else
			return AlgFactor_Fq(Kdata,A,a,f);
	}
}

/* Puiseux */

GEN
RgXX_NewtonPolygon(GEN f)
{ /* Lower Newton poly of f(x,y), x hz, y vert */
	pari_sp av = avma;
	GEN V,c,P,D;
	long x,y,d,nV,nP,i,istart,iend;
	V = variables_vecsmall(f); x = V[1]; y = V[2];
	d = poldegree(f,y);
	V = cgetg(d+2,t_VEC); /* Vertices */
	nV = 0;
	for(i=0;i<=d;i++)
	{
		c = polcoef(f,i,y);
		if(gequal0(c)) continue;
		gel(V,++nV) = mkvecsmall2(i,gval(c,x));
	}
	P = cgetg(nV,t_VEC);
	nP = 1;
	istart = 1; iend = nV;
	while(istart<iend)
	{
		D = sEqnLineJoin(gel(V,istart),gel(V,iend),1);
		for(i=iend-1;i>istart;i--)
		{
			if(sEqnLineEval(D,gel(V,i))<0)
			{
				iend = i;
				D = sEqnLineJoin(gel(V,istart),gel(V,iend),1);
			}
		}
		gel(P,nP++) = D;
		istart = iend; iend = nV;
	}
	setlg(P,nP);
	return gerepilecopy(av,P);
}

GEN
Branches0(GEN f, long t, GEN K, GEN A, long a, int flag)
{ /* Branches above x=0 in K[a]/A(a) (=K if A=NULL or 0). If flag, only y=0. */
	pari_sp av = avma;
	GEN vars,P,branches,L,g,extg,ext,B,b,aB,c,d,x1,y1,fB,rec,X,X1,P1,Q1,aB1,xt,yt;
	long x,y,p,q,r,u,v;
	ulong dy,nP,iP,nB,ng,ig,nrec,ir,charact;
	long i0,j0,m,k;
	//if(A && gequal0(A)) A = NULL;
	//pari_printf("Into Branches0, f=%Ps\n",f);
	charact = itou(gel(K,1));
	vars = variables_vecsmall(f);
	x = vars[1]; y = vars[2]; /* f = sum a_i,j y^i x^j */
	dy = poldegree(f,y);
	P = RgXX_NewtonPolygon(f);
	//pari_printf("Polygon %Ps\n",P);
	nP = lg(P);
	branches = cgetg(dy+1,t_VEC);
	nB = 1;
	for(iP=1;iP<nP;iP++) /* Loop over Newton polygon */
	{
		L = gel(P,iP);
		//pari_printf("Segment %Ps\n",L);
		p = L[1]; q = L[2]; r = L[3];
		if(flag && p*q<=0) continue; /* Ignore roots of nonpositive valuation */
		cbezout(p,q,&u,&v); /* pu+qv=1 */
		//printf("u=%ld v=%ld\n",u,v);
		i0 = p ? Fl_div(r,p,q) : 0; /* Smallest i>=0 on pi+qj=r */
		j0 = (r-p*i0)/q;
		m = (dy-i0)/q; /* pi+qj=r, i,j>=0 <-> 0<=k<=m */
		/* f(b^-u*t^q,b^v*t^p) = t^r sum_{pi+qj=r} a_{i,j} b^k + H.O.T. */
		g = cgetg(m+2,t_VEC);
		for(k=0;k<=m;k++)
			gel(g,k+1) = polcoef(polcoef(f,j0-p*k,x),i0+k*q,y);
		//pari_printf("g = %Ps ",g);
		g = polrecip(gtopoly(g,x)); /* Drop extreme 0 coefs */
		//pari_printf("-> %Ps\n",g);
		if(charact && q>1) /* Puiseux fail? */
		{
			//printf("char %lu 	q=%ld q mod char=%lu\n",charact,q,q%charact);
			if(poldegree(g,x)==1 && q%charact==0)
				return gc_const(av,gen_0); /* TODO */
		}
		extg = AlgFactor(K,A,a,g);
		//pari_printf("AlgFactor: %Ps\n",extg);
		ng = lg(extg);
		for(ig=1;ig<ng;ig++)
		{
			ext = gel(extg,ig);
			B = gel(ext,1); b = gel(ext,2); aB = gel(ext,3);
			/* New model: K[t]/B(t), b root of irred factor of g, aB = img of a in this new model */
			//pari_printf("f=%Ps\n",f);
			fB = (A && !gequal0(A)) ? ExtApply(f,a,aB) : f; /* Push f to new model */
			//pari_printf("fB=%Ps",fB);
			c = gpowgs(b,-u); /* TODO have Mod? */
			d = gpowgs(b,v);
			/* Change x=c*x^q, y=d*x^p*(1+y) */
			x1 = RgX_Rg_mul(pol_xn(q,x),c); /* c*x^q */
			fB = gsubst(fB,x,x1);
			y1 = deg1pol(gen_1,gen_1,y);
			y1 = RgX_Rg_mul(y1,d);
			y1 = gmul(y1,pol_xnall(p,x)); /* d*(1+y)*x^p */
			fB = gsubst(fB,y,y1);
			//pari_printf(" -> %Ps",fB);
			fB = RgX_shift_shallow(fB,-r); /* Divide by x^r */
			//pari_printf(" -> %Ps \n",fB);
			if(poldegree(fB,x)==0)
				fB = scalarpol(pol_x(y),x); /* y*x^0 */
			//pari_printf("fB=%Ps\n",fB);
			if(gequal0(polcoef(polcoef(fB,0,x),1,y)))
			{ /* Still singular -> recurse */
				//printf("Recurse\n");
				rec = Branches0(fB,t,K,B,a,1);
				if(gequal0(rec))
					return gc_const(av,gen_0); /* TODO */
				nrec = lg(rec);
				for(ir=1;ir<nrec;ir++)
				{
					X = gel(rec,ir); /* [Branch,e,B of model, a in this model] */
					/* Update ramif index */
					gel(X,2) = mulis(gel(X,2),q);
					/* Change model */
					aB1 = gel(X,4);
					c = ExtApply(c,a,aB1);
					d = ExtApply(d,a,aB1);
					gel(X,4) = ExtApply(aB,a,aB1);
					/* Change vars */
					X1 = gel(X,1); /* [xt, yt, fB] */
					P1 = gel(X1,1); Q1 = gel(X1,2);
					pari_printf("a %Ps\n",Q1);
					Q1 = gadd(Q1,gen_1); /* 1+Q1 */
					pari_printf("b %Ps\n",Q1);
					Q1 = gmul(Q1,d); /* d*(1+Q1) */
					pari_printf("c %Ps\n",Q1);
					Q1 = gmul(Q1,gpowgs(P1,p)); /* d*P1^p*(1+Q1) */
					pari_printf("d %Ps\n",Q1);
					P1 = gmul(c,gpowgs(P1,q)); /* c*P1^q */
					gel(X1,1) = P1; gel(X1,2) = Q1;
          gel(branches,nB++) = X;
				}
			}
			else
			{ /* Nonsingular -> finished */
				//printf("Finished\n");
        fB = poleval(fB,pol_x(t)); /* fB(t,y) */
        xt = RgX_Rg_mul(pol_xn(q,t),c); /* c*t^q */
        yt = deg1pol(gen_1,gen_1,y);
        yt = gmul(yt,gmul(pol_xnall(p,t),d)); /* d*t^p*(1+y) */
        gel(branches,nB++) = mkvec4(mkvec3(xt,yt,fB),stoi(q),B,aB);
      }
		}
	}
	setlg(branches,nB);
	return gerepilecopy(av,branches);
}

GEN
RgXYn_eval(GEN f, GEN a, long x, long y, ulong n)
{ /* f(x)(y) in R[x][y], a in R[y] -> f(a,y) mod y^n, using Horner */
	pari_sp av = avma;
	long d,i;
	GEN res,c;
	d = degpol(f);
	if(d==-1) return pol_0(y);
	res = gel(f,d+2);
	if(typ(res) != t_POL) res = scalarpol(res,y);
	for(i=d+1;i>=2;i--)
	{
		res = RgXn_mul(res,a,n);
		c = gel(f,i);
		if(gequal0(c)) continue;
		if(typ(c) != t_POL) c = scalarpol(c,y);
		res = RgX_add(res,c);
	}
	return gerepileupto(av,res);
}

GEN
RgXYn_root0(GEN f, long x, long y, ulong n)
{	/* f(x,y) such that f(0,0)=0 and fx(0,0) invertible
		 -> unique s(y) mod y^n such that f(s(y),y) = 0 mod y^n. */
	pari_sp av = avma;
	GEN df,s,z,dz;
	ulong mask,l;
	df = deriv(f,x);
  mask = quadratic_prec_mask(n);
  s = pol_0(y);
  for(l=1;mask>1;mask>>=1)
  {
		//printf("%ld -> ",l);
    l<<=1; if(mask&1) l--;
		//printf("%ld\n",l);
    z = RgXYn_eval(f,s,x,y,l);
    dz = RgXYn_eval(df,s,x,y,l);
    s = RgX_sub(s,RgXn_div(z,dz,l));
  }
	return gerepileupto(av,s);
}

GEN
BranchExpand(GEN B, ulong e)
{
  pari_sp av = avma;
  GEN P,Q,f,v,PQ,s;
  long y,t,w;
  P = gel(B,1); Q = gel(B,2); f = gel(B,3);
  v = variables_vecsmall(f);
  y = v[1];
  if(lg(v)==1)
  {
    set_avma(av);
    PQ = cgetg(3,t_VEC);
    gel(PQ,1) = gsubst(P,y,0);
    gel(PQ,2) = gsubst(Q,y,0);
    return PQ;
  }
  t = v[2];
	s = RgXYn_root0(f,y,t,e);
	w = RgX_val(s);
	s = RgX_to_ser_i(s,e-w+2,w,0);
	PQ = cgetg(3,t_VEC);
	gel(PQ,1) = gsubst(P,y,s);
	gel(PQ,2) = gsubst(Q,y,s);
  return gerepileupto(av,PQ);
}

GEN
BranchesAbove(GEN f, GEN U, GEN K, long t, long a)
{
	pari_sp av = avma;
	GEN fU,BU,x0,A;
	ulong n,i;
	if(U==NULL || typ(U)==t_INFINITY)
	{ /* x = oo */
		fU = RgX_recip_shallow(f);
		BU = Branches0(fU,t,K,NULL,a,0);
		if(gequal0(BU)) return gc_const(av,gen_0);
		n = lg(BU);
		for(i=1;i<n;i++)
			gmael3(BU,i,1,1) = ginv(gmael3(BU,i,1,1));
	}
	else
	{
		x0 = typ(U)==t_VEC ? U : RootRed(U,K);
		A = gel(x0,1);
		x0 = gel(x0,2);
		fU = RgX_translate(f,x0);
		BU = Branches0(fU,t,K,A,a,0);
		if(gequal0(BU)) return gc_const(av,gen_0);
		n = lg(BU);
		for(i=1;i<n;i++)
			gmael3(BU,i,1,1) = gadd(gmael3(BU,i,1,1),ExtApply(x0,a,gmael(BU,i,4)));
	}
	return gerepilecopy(av,BU); /* TODO drop useless bits? */
}

/* Polynomials */

long
TotalDegree(GEN F)
{
  GEN Fi;
  long D,d,di,i;
  if(gequal0(F)) return -1;
  if(typ(F)!=t_POL) return 0;
  d = degree(F);
  D = -1;
  for(i=0;i<=d;i++)
  {
    Fi = gel(F,i+2);
    if(gequal0(Fi)) continue;
    di = i+TotalDegree(Fi);
    if(di>D) D = di;
  }
  return D;
}

GEN
PolHomogenise(GEN f, GEN z, long D)
{
  pari_sp av = avma;
  GEN F;
  long d,i;
  if(gequal0(f)) return gcopy(gen_0);
  if(typ(f)!=t_POL)
  {
    if(D==-1) return gcopy(f);
    F = gmul(f,gpowgs(z,D));
    return gerepileupto(av,F);
  }
  F = gcopy(f);
  d = degree(f);
  if(D==-1) D = TotalDegree(F);
  for(i=0;i<=d;i++)
  {
    gel(F,i+2) = PolHomogenise(gel(f,i+2),z,D-i);
  }
  return gerepilecopy(av,F);
}

GEN
RgXY_RgX_div(GEN N, GEN D, ulong dy)
{
  pari_sp av = avma;
  GEN V,N1,D1,G,R;
  ulong vx,vy,dx,i,dG;
  V = variables_vecsmall(N);
  if(lg(V)<3 || lg(variables_vecsmall(D))==1)
    return gdiv(N,D);
  vx = V[1];
  vy = V[2];
  dx = degpol(N);
  N1 = RgXY_swap(N,dy,vy);
  dy = degpol(N1);
  D1 = gcopy(D);
  setvarn(D1,vy);
  V = cgetg(dy+3,t_VEC);
  for(i=0;i<=dy;i++)
  {
    gel(V,i+1) = gel(N1,i+2);
  }
  gel(V,dy+2) = D1;
  G = content0(V,NULL);
  for(i=0;i<=dy;i++)
  {
    gel(N1,i+2) = RgX_div(gel(N1,i+2),G);
  }
  dG = degpol(G);
  if(degpol(D1)==dG)
  {
    N1 = RgXY_swap(N1,dx-dG,vy);
    return gerepilecopy(av,N1);
  }
  D1 = RgX_div(D1,G);
  setvarn(D1,vx);
  R = cgetg(3,t_RFRAC);
  gel(R,1) = RgXY_swap(N1,dx-dG,vy);
  gel(R,2) = D1;
  return gerepilecopy(av,R);
}

GEN
ZX_inivals_interpol(GEN Y, long var)
{ /* Y=[f(0),f(1),...,f(n)] in Z^{n+1} -> f(x) in Z[x] of deg <= n. */
  pari_sp av = avma,av1;
  ulong n,i,j;
  GEN c,C,D,F;
  n = lg(Y);
  if(n==1) return pol_0(var);
  if(n==2) return scalarpol(gel(Y,1),var);
  Y = gcopy(Y);
  for(i=n-1;i>=2;i--)
  {
    /* Apply operator D : f(x) |-> f(x+1)-f(x). Store f(0) separately. */
    c = gel(Y,1);
    for(j=1;j<i;j++)
      gel(Y,j) = subii(gel(Y,j+1),gel(Y,j));
    gel(Y,i) = c;
    if(gc_needed(av,1))
      Y = gerepilecopy(av,Y);
  }
  /* Now Y contains the D^k(f)(0) for k from n down to 0 */
  /* Reconstruct f, using that D b_n = b_{n-1} where b_n(x) = binom(x,n) */
  av1 = avma;
  C = cgetg(2,t_VEC);
  gel(C,1) = gel(Y,1);
  for(i=2;i<n;i++)
  {
    D = cgetg(i+1,t_VEC);
    gel(D,i) = diviuexact(gel(C,i-1),n-i);
    for(j=i-1;j>1;j--)
      gel(D,j) = diviuexact(subii(gel(C,j-1),muliu(gel(C,j),n-1-i)),n-i);
    gel(D,1) = subii(gel(Y,i),muliu(diviuexact(gel(C,1),n-i),n-1-i));
    C = D;
    if(gc_needed(av1,1))
      C = gerepilecopy(av1,C);
  }
  F = cgetg(n+1,t_POL);
  F[1] = 0;
  setvarn(F,var);
  for(i=1;i<n;i++)
    gel(F,i+1) = gel(C,i);
  F = normalizepol(F);
  return gerepilecopy(av,F);
}

GEN
ZXY_disc_1(GEN A, GEN F, ulong var)
{ /* f(x,y) -> disc f(x,A) if var=1, disc f(A,y) if var = 2 */
  pari_sp av = avma;
  GEN FA,D;
  ulong n,i;
  //pari_printf("%Ps %lu %Ps\n",F,var,A);
  if(var==1)
  {
    n = lg(F);
    FA = cgetg(n,t_POL);
    gel(FA,1) = gel(F,1);
    for(i=2;i<n;i++)
      gel(FA,i) = poleval(gel(F,i),A);
  }
  else FA = poleval(F,A);
  FA = normalizepol(FA);
  D = ZX_disc(FA);
  return gerepileupto(av,D);
}

GEN
ZXY_disc(GEN F, ulong var) /* var should be 1 or 2, indicates which var we consider for disc */
{
  pari_sp av = avma;
  GEN Y,vars,D,Fi,lc;
  GEN vF,vi,worker,done;
  struct pari_mt pt;
  ulong n,m,d,i;
  long s,k,workid,pending;
  if(var==0 || var>=3) pari_err(e_MISC,"variable");
  n = lg(F);
  if(var==1 && n<=3) return gcopy(gen_0);
  m = 3;
  for(i=2;i<n;i++)
  {
    d = lg(gel(F,i));
    if(d>m) m = d;
  }
  if(var==2 && m<=3) return gcopy(gen_0);
  n -= 3; /* deg // x */
  m -= 3; /* deg // y */
  if((var==1 && m==0) || (var==2 && n==0))
    return ZXY_disc_1(gen_0,F,var);
  d = 1 + (var == 1 ? (2*n-1)*m : (2*m-1)*n);
  if(DEBUGLEVEL>=1) printf("ZXY_disc: n=%lu m=%lu -> d=%lu\n",n,m,d);
  // Get lead coef
  if(var==1)
  {
    lc = gel(F,n+2);
  }
  else
  {
    lc = cgetg(n+3,t_POL);
    lc[1] = 0;
    setvarn(lc,varn(F));
    for(i=0;i<=n;i++)
    {
      Fi = gel(F,i+2);
      gel(lc,i+2) = lg(Fi)==(m+3)?gel(Fi,m+2):gen_0;
    }
    lc = normalizepol(lc);
  }
  //pari_printf("lc=%Ps\n",lc);
  // Find s such that lc does not vanish on [s,oo)
  if(lg(lc)>3)
  {
    s = 1<<(long)(ceil(fujiwara_bound_real(lc,1)));
    s++;
  }
  else s = 0;
  //printf("s=%ld\n",s);
  Y = cgetg(d+1,t_VEC);
  vF = cgetg(3,t_VEC);
  gel(vF,1) = F;
  gel(vF,2) = utoi(var);
  vi = cgetg(2,t_VEC);
  worker = snm_closure(is_entry("_ZXY_disc_worker"),vF);
  mt_queue_start_lim(&pt,worker,d);
  for(k=d-1;k>=0||pending;k--)
  {
    if(k>=0)
    {
      gel(vi,1) = stoi(k+s);
      mt_queue_submit(&pt,k,vi);
    }
    else mt_queue_submit(&pt,k,NULL);
    done = mt_queue_get(&pt,&workid,&pending);
    if(done) gel(Y,workid+1) = done;
  }
  mt_queue_end(&pt);
	//pari_printf("Y=%Ps\n",Y);
  vars = variables_vecsmall(F);
  D = ZX_inivals_interpol(Y,lg(vars)==3?vars[3-var]:0);
  if(s) D = ZX_translate(D,stoi(-s));
  return gerepileupto(av,D);
}

/* Zeta functions */

GEN
ZetaFromPointCount(GEN N, ulong p, ulong g)
{
  pari_sp av = avma;
  GEN Z,L,Pi;
  ulong i;
  if(g==0)
    return pol_1(0);
  Z = cgetg(g+2,t_SER);
  Z[1] = 0;
  setsigne(Z,1);
  setvarn(Z,0);
  setvalp(Z,1);
  for(i=1;i<=g;i++) gel(Z,i+1) = gdiv(utoi(N[i]),utoi(i));
  Z = gexp(Z,0);
  Z = gmul(Z,deg1pol_shallow(gen_1,gen_m1,0));
  Z = gmul(Z,deg1pol_shallow(utoi(p),gen_m1,0));
  L = cgetg(2*g+3,t_POL);
  L[1] = 0;
  setvarn(L,0);
  setsigne(L,1);
  gel(L,2*g+2) = gen_1;
  for(i=1;i<=g;i++) gel(L,2*g+2-i) = gel(Z,i+2);
  Pi = gen_1;
  for(i=1;i<=g;i++)
  {
    Pi = muliu(Pi,p);
    gel(L,g+2-i) = mulii(gel(L,g+2+i),Pi);
  }
  return gerepilecopy(av,L);
}

ulong
CrvZeta_loc(GEN f, GEN BadU, GEN T, ulong p, GEN u1, GEN s, ulong r, ulong l)
{ /* q-1 = (p-1)*r
     Fq* = Z/(q-1) ->> Z/(p-1), work in fibre u1*<s>, s=g^(p-1), u1 = g^l */
  // TODO f FlxX, BadU Flx
  pari_sp av = avma, av1;
  GEN u,fu,done;
  ulong n,m,i,i1;
  n = 0;
  u = u1;
  done = cgetg(r+1,t_VECSMALL);
  for(i=1;i<=r;i++)
    done[i] = 0;
  av1 = avma;
  for(i=1;i<=r;i++)
  {
    u = Flxq_mul(u,s,T,p);
    if(gc_needed(av1,3)) u = gerepileupto(av1,u);
    if(done[i])
      continue;
    m = 0;
    if(lgpol(Flx_Flxq_eval(BadU,u,T,p))==0)
    {
      //pari_printf("u=%Ps is a root of BadU=%Ps\n",Flx_to_ZX(u),Flx_to_ZX(BadU));
      continue;
    }
    fu = FlxY_Flxq_evalx(f,u,T,p);
    m = FlxqX_nbroots(fu,T,p);
    //pari_printf("At x=%Ps, fu=%Ps -> %lu\n",Flx_to_ZX(u),FlxX_to_ZXX(fu),m);
    i1 = i;
    while(done[i1]==0)
    {
      done[i1]=1;
      n += m;
      i1 = (i1*p+l)%r;
      if(i1==0) i1=r;
    }
  }
  //pari_printf("Done: %Ps\n",done);
  return gc_ulong(av,n);
}

/* CrvInit */

GEN
CrvInit(GEN f, GEN K, long t, long a)
{ /* TODO: detect K from f; have defaults for t and a */
	pari_sp av = avma;
	long x,y;
	GEN vf,D,BD,faD,vC,C,BS,OC,WC;
	ulong nD,i;
	vf = variables_vecsmall(f);
	if(lg(vf)<3)
		pari_err(e_MISC,"Too few variables");
	x = vf[1]; y = vf[2];
	if(gequal0(K))
		D = ZXY_disc(f,2);
	else
		D = poldisc0(f,y);
	D = RgX_gcd(D,RgX_deriv(D));
	faD = AlgFactor(K,NULL,a,D);
	nD = lg(faD);
	BD = cgetg(nD+1,t_VEC);
	for(i=1;i<nD;i++)
	{
		gel(BD,i) = BranchesAbove(f,gel(faD,i),K,t,a);
	}
	gel(BD,nD) = BranchesAbove(f,NULL,K,t,a); /* Branches above x=oo */
	C = cgetg(8,t_VEC);
	vC = cgetg(5,t_VECSMALL);
	gel(C,1) = f;
	gel(C,2) = K;
	gel(C,3) = vC;
	vC[1] = x; vC[2] = y; vC[3] = t; vC[4] = a;
	gel(C,4) = BD;
	gel(C,5) = BS = gen_0;
	gel(C,6) = OC = gen_0;
	gel(C,7) = WC = gen_0;
	return gerepilecopy(av,C);
}
