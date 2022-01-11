install("RgXY_RgX_div","GGL");

PtEq(P,Q)=
{
  my(A,B,F);
  if(#P==2,
    if(#Q==3,
      if(Q[3]==0,return(0));
      return(PtEq(P,[Q[1]/Q[3],Q[2]/Q[3]]))
    );
    if(type(P[1])=="t_POLMOD",
      if(type(Q[1])!="t_POLMOD",return(0));
      A = P[1].mod;
      B = Q[1].mod;
      F = nfisisom(A,B);
      if(F==0,return(0));
      for(i=1,#F,
        if(subst(liftpol(P),variable(A),Mod(F[i],B))==Q,
          return(1)
        )
      );
      return(0);
    );
    return(P==Q);
  );
  if(#Q==2,return(PtEq(Q,P)));
  if(P[3],
    return(PtEq([P[1]/P[3],P[2]/P[3]],Q))
  );
  if(Q[3],return(0));
  if(P[2],
    if(Q[2]==0,return(0));
    return(subst(minpoly(P[1]/P[2],'x),'x,Q[1]/Q[2])==0)
  );
  Q[2];
}


/* Format divisor: [.., [n,P], .. ] *
n integer, P either
regular point (affine or proj): [x,y], [x,y,z]
or
sing branch: [[k]] meaning sing branch k
or
TODO finite branch already found in D0
or TODO canonical divisor: [[0]]
*/

RRrecord0(D0,U,nP,P,B0,f,p,x,t,a)=
{ \\ D0 vec of [U,aU,BU,mU]
  my(aU,BU,mU,iU,eP);
	\\print("Recording U=",U);
  for(i=1,#D0,
    if(D0[i][1]==U,
      [U,aU,BU,mU] = D0[i];
      iU = i;
			\\print("Found at ",iU);
			break
    );
  );
  if(iU==0,
		\\print("Not found");
    \\ This U was not already in D0, so we'll add it
    aU = 0;
    \\ Do we already know the branches?
    for(i=1,#B0,
      if(B0[i][1]==U, \\ Yes
        BU = B0[i][2];
        break
      )
    );
    if(BU==0, \\ No, so compute them
      BU = BranchesAbove(f,subst(U,x,a),p,x,t,a);
    );
    mU = vector(#BU);
    D0 = concat(D0,[[U,aU,BU,mU]]);
    iU = #D0;
  );
  \\ So now U is in D0
	\\print("Looking for P in BU");
  for(i=1,#BU, \\ Find P in BU (could be a reg pt or a branch)
    if( (type(P[1])!="t_VEC" && PtEq(BranchOrigin(BU[i][1]),P)) || (type(P[1])=="t_VEC" && BU[i][1]==P[1]),
      \\print("Found ",i);
			P = BU[i];
      mU[i] = nP; \\ Store mult
      break;
    )
  );
  eP = P[2];
  aU = max(aU,ceil(nP/eP)); \\ Update aU so aU*eP >= nP for all P above U
  D0[iU][2] = aU;
  D0[iU][4] = mU;
	\\print("End record");
  D0;
}

RiemannRoch(C,D)=
{
  my(f,F,p,x,y,z,t,a,B,BOO,B0,SB,g,OC,OCden,dx,dy,mOO,D0,k,k1,k2,nP,P,U,BP,den,m0,aU,BU,mU,dden,dOO,mOO2,l,V,N,L,M,K);
  f = C[1];
  [f,F] = f;
  p = C[2];
  [x,y,z,t,a] = C[3];
  B = C[4]; \\ All branches
  BOO = B[1][2]; \\ All above x=oo
  nOO = #BOO;
  B0 = B[2..#B]; \\ All the others
  SB = C[5]; \\ All singular branches
	g = C[6];
  OC = C[8]; \\ Int closure
	[OC,OCden] = OC;
	dOC = poldegree(OCden);
  dx = poldegree(f,x);
  dy = poldegree(f,y);
	lf = polcoef(f,dy,y);
  mOO = vector(nOO);
	D0 = [];
  for(i=1,#D~,
    [P,nP] = D[i,];
    \\ What kind of P?
    /*if(#P==1, \\ branch
      k = P[1];
			if(type(k)=="t_VEC",
				[k1,k2] = k;
				U = B[k1][1];
				BP = B[k1][2][k2];
			, \\ Sing branch
      	[P,U,BP] = SB[k]
			);*/
		if(type(P)=="t_INT", \\ sing branch
			[P,U,BP] = SB[P];
			if(U,
				D0 = RRrecord0(D0,U,nP,BP,B0,f,p,x,t,a) \\ above finite x
			, \\ Above x=oo, find it and update mOO
				for(i=1,nOO,
					if(BOO[i]==BP,
						mOO[i] = nP;
						break
					)
				)
			)
		, \\ P is a pt
			if(!PtIsOnCrv(F,P),error("Point ",P," is not on curve"));
			if(PtIsSing(F,P),error("Point ",P," is singular, specify branch number instead"));
			if(#P==2,
				P=[P[1],P[2],1]; \\ Homogenise
			);
			if(P[1]==0 && P[3]==0, \\ Annoying case: P=[0:1:0] -> don't know x
				found010 = 0;
				for(i=1,#B0,
					U = B0[i][1];
					if(Mod(lf,U),next);
					BU = B0[i][2];
					for(j=1,#BU,
						BP = BranchOrigin(BU[j][1]);
						if(BP[1]==0 && BP[3]==0, \\ Found
							D0 = RRrecord0(D0,U,nP,BU[j],B0,f,p,x,t,a);
							found010 = 1;
							break(2)
						)
					)
				);
				if(found010==0, \\ It is at x=oo
					for(i=1,nOO,
						BP = BranchOrigin(BOO[i][1]);
						if(BP[1]==0 && BP[3]==0, \\ Found
            	mOO[i] = nP;
							found010 = 1;
            	break
						)
          )
				);
				if(found010==0,error(P," not found"));
				next
			);		
			if(P[3]==0, \\ oo, find branch
				for(i=1,nOO,
					if(PtEq(BranchOrigin(BOO[i][1]),P),
						mOO[i] = nP;
						break
					)
				)
			, \\ finite, record in D0
				U = minpoly(P[1]/P[3]);
				D0 = RRrecord0(D0,U,nP,P,B0,f,p,x,t,a)
			)
		)
	);
	\\ D parsed. Compute den, adjust mOO and adjust and convert D0 into m0.
	den = 1;
	m0 = List();
	for(i=1,#D0,
		[U,aU,BU,mU] = D0[i];
		den *= U^aU;
		for(j=1,#BU,
			listput(m0,[mU[j]-aU*BU[j][2],BU[j]])
		)
	);
	m0 = Vec(m0);
	dden = poldegree(den);
	dOO = 0; \\ deg mOO
	for(i=1,nOO,
		mOO[i] += BOO[i][2] * dden;
		dOO += mOO[i] * poldegree(BOO[i][3]);
	);
	\\ Now inflate mOO so dOO > 2g-2
	mOO2 = mOO;
	\\print("den=",den);
	\\print("m0=",m0);
	\\print("mOO=",mOO);
	l = 0;
	if(dOO <= 2*g-2,
		l = ceil((2*g-1-dOO)/dy);
		mOO2 = vector(nOO,i,mOO[i]+l*BOO[i][2])
	);
	V = matrix(nOO,dy,i,j,ceil((BranchValuation(OC[j],BOO[i][1],x,y)+mOO2[i])/BOO[i][2])+dOC);
	N = vector(dy,j,vecmax(V[,j])); \\ Guess bounds on required powers of x
	while(1, \\ Loop until powers of x are enough to recover full space
		L = List();
		for(j=1,dy,
			for(i=0,N[j],
				listput(L,x^i*OC[j])
			)
		);
		L = Vec(L);
		M = vector(nOO,i,PolarBranchMat(L,OCden,BOO[i],-mOO2[i],x,y,t,a));
		K = matker(matconcat(M~));
		\\print("Got ",#K," expexted ",dOO+l*dy+1-g);
		if(#K==dOO+l*dy+1-g,break);
		N = apply(n->n+dOO+l*dy+1-g-#K,N);
	);
	\\print("a");
	L = L*K;
	\\print("b");
	\\ Now enforce m0
	if(l,m0=concat(m0,vector(nOO,i,[mOO[i],BOO[i]])));
	\\print(L);
	\\print(den);
	\\print(OCden);
	\\print(m0);
	\\print("c");
	if(#m0,
		M = vector(#m0,i,PolarBranchMat(L,OCden,m0[i][2],-m0[i][1],x,y,t,a));
		\\print("d");
		K = matker(matconcat(M~));
		\\print("e");
		L = L*K;
	);
	\\print("f");
	den *= OCden;
	\\print("g");
	apply(l->RgXY_RgX_div(l,den,dy),L);
	\\subst(subst(L,x,t)/subst(den,x,t),t,x); \\ TODO ridicule!!!
}

FonOC(C,f)=
{
	my(v,x,y,d,OC,Df,DO,F,c);
	v = C[3];
	x = v[1];
	y = v[2];
	d = poldegree(C[1][1],y);
	Df = denominator(f,x);
	f *= Df;
	OC = C[8];
	DO = OC[2];
	OC = OC[1];
	F = vector(d);
	forstep(i=d-1,0,-1,
		c = polcoef(f,i,y)/polcoef(OC[i+1],i,y);
		f -= c*OC[i+1];
		F[i+1] = c
	);
	F * (DO/Df);
}

FnDiv(C,f)=
{
	my(p,x,y,z,t,a,SB,Of,Df,Nf,R,fa,D,U,BU,b,v,P,DNf);
	p = C[2];
	[x,y,z,t,a] = C[3];
	SB = C[4];
	nSB=#SB;
	f = subst(lift(Mod(subst(f,x,t),subst(C[1][1],x,t))),t,x); \\ put in K(x)[y]
	Of = FonOC(C,f);
	Df = denominator(content(Of,x));
	if(p, Df = Mod(Df,p));
	Nf = f*Df; \\ f = Nf(x,y) / Df(x), Nf has no finite poles
	DNf = denominator(Nf,x);
	Nf *= DNf;
	Df *= DNf;
	R = polresultant(C[1][1],Nf,y); \\ Any zeroes of f have x = a root of this
	fa = Vec(Set(concat(factor(R)[,1],factor(Df)[,1]))); \\ Interesting finite places
	\\ TODO reuse the ones we already have
	D = List();
	for(i=1,#fa+1,
		U = if(i>#fa,0,fa[i]);
		BU = 0;
		for(i=1,nSB,
			if(SB[i][1]==U,
				BU = SB[i][2];
				break
			)
		);
		if(BU==0, BU = BranchesAbove(C[1][1],subst(U,x,a),p,x,t,a));
		for(j=1,#BU,
			b = BU[j];
			v = BranchValuation(f,b[1],x,y);
			if(v,
				P = BranchOrigin(b[1]);
				if(PtIsSing(C[1][2],P),
					listput(D,[b[1..3],v])
				,
					listput(D,[P,v])
				)
			)
		)
	);
	matconcat(vecsort(Vec(D),2,4)~);
}
