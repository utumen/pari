CrvRatAux(f,N,D,x,y,t)=
{
	my(n,g,L,u,m,R,L1,u1,R1,L2,u2,R2,L3,u3,R3,A,B,e,a,b);
	n = poldegree(f,x);
	g = t*D-N;
	L = vector(3);
	u = -1;
	m = 0;
	while(m<3,
		R = polresultant(subst(f,y,u),subst(g,y,u),x);
		if(poldegree(R,t)==n,
			m++;
			L[m] = [u,R];
		);
		u++
	);
	[L1,L2,L3] = Vec(L);
	[u1,R1] = L1;
	[u2,R2] = L2;
	[u3,R3] = L3;
	A = (-u1*R2+u3*R2);
	B = (u2*R1-u3*R1);
	e = 1;
	while(1,
		e *= 2;
		a = R3+O(t^e);
		if(a==0,next);
		a = 1/a;
		b = B*a;
		a = A*a;
		for(i=1,e-1,
			if(polcoef(a,i),
				x = -polcoef(b,i)/polcoef(a,i);
				return((-u1*x*R2+u2*R1)/(R1-x*R2));
			)
		)
	);
}

CrvRat(C,P,Q)=
{
	my(F,L,T,N,D,f,X,Y,x,y,z,t,a);
  F = C[1][2];
	if(type(P)=="t_VEC",
		if(!PtIsOnCrv(F,P),
    	error("This point is not on this curve")
  	);
  	if(PtIsSing(F,P),
    	error("This point is singular, specify branch number instead")
  	)
	);
	if(Q,
		if(type(Q)=="t_VEC",
    	if(!PtIsOnCrv(F,Q),
      	error("This point is not on this curve")
    	);
    	if(PtIsSing(F,Q),
      	error("This point is singular, specify branch number instead")
    	);
		);
		D = [P,1;Q,-1]
	,
		D = [P,1]
	);
	L = RiemannRoch(C,D);
	T = select(f->poldegree(numerator(f)),L)[1];
	D = denominator(T);
	N = numerator(T);
	f = C[1][1];
	[x,y,z,t,a] = C[3];
	X = CrvRatAux(f,N,D,y,x,t);
	Y = CrvRatAux(f,N,D,x,y,t);
	[X,Y];
}

FnsBranchMatRat(F,B,e,x,y)=
{
	my(A,a,t,d,n,m,M,S,c);
	A = B[3];
	a = variable(A);
	d = poldegree(A);
	F = substvec(F,[x,y],BranchExpand(B[1],e));
	t = variable(F);
	n = #F;
	m = vecmin(apply(f->valuation(f,t),F));
	M = vecmin(apply(f->serprec(f,t),F));
	S = matrix((M-m)*d,n);
	for(j=1,n,
		for(i=m,M-1,
			c = liftpol(polcoef(F[j],i));
			for(k=0,d-1,
				S[d*(i-m)+k+1,j] = polcoef(c,k,a)
			)
		)
	);
	S;
}

FnsBranchMat(F,B,e,x,y)=
{
  my(A,t,n,m,M,S);
  F = substvec(F,[x,y],BranchExpand(B[1],e));
  t = variable(F);
  n = #F;
  m = vecmin(apply(f->valuation(f,t),F));
  M = vecmin(apply(f->serprec(f,t),F));
  S = matrix((M-m),n);
  for(j=1,n,
    for(i=m,M-1,
       S[i-m+1,j] = polcoef(F[j],i)
    )
  );
  S;
}


CrvEll(C,P)=
{
	my(f,F,p,x,y,z,t,a,B);
	[f,F] = C[1];
	p = C[2];
	[x,y,z,t,a] = C[3];
	if(C[6]!=1,
			error("This curve does not have genus 1")
	);
	if(type(P)=="t_VEC",
		if(!PtIsOnCrv(F,P),
			error("This point is not on this curve")
		);
		if(PtIsSing(F,P),
			error("This point is singular, specify branch number instead")
		);
		if(#P==2,
			P=[P[1],P[2],1]
		);
		B = BranchesAt(f,F,p,P,a,t)[1];
	,
		B = C[5][P][3]
	);
	L = RiemannRoch(C,[P,3]);
	LB = substvec(L,[x,y],BranchExpand(B[1],2));
	X = L[select(f->valuation(f,t)==-2,LB,1)[1]];
	Y = L[select(f->valuation(f,t)==-3,LB,1)[1]];
	L = [1,X,Y,X^2,X*Y,X^3,Y^2];
	e = 5;
	while(1,
		K = matker(FnsBranchMat(L,B,e,x,y));
		if(#K==1,break);
		e *=2
	);
	K = K[,1];
	E = ellinit([K[5]/K[7],-K[4]/K[7],-K[3]*K[6]/K[7]^2,K[2]*K[6]/K[7]^2,-K[1]*K[6]^2/K[7]^3]);
	[E,-K[6]/K[7]*[X,Y]];
}

CrvHyperell_sub(b,u,v,n,vars)=
{
	\\ TODO char 2
	my(x,y,z,t,a,c,uB,vB,m,o,M,ui,uv,K,A,B,C,D,R,S);
	[x,y,z,t,a] = vars;
	d = poldegree(b[3],a);
	b = b[1];
	e = ceil(3*(n+1)/d)+1;
	uB = BranchEval(u,b,2,x,y);
	vB = BranchEval(v,b,2,x,y);
	m = 0;
	if((o = valuation(uB,t)) < 0,
		m += (n+1)*o
	);
	if((o = valuation(vB,t)) < 0,
    m += 2*o
  );
	e = ceil(3*(n+1)/d)+1-m;
	uB = BranchEval(u,b,e,x,y);
  vB = BranchEval(v,b,e,x,y);
	M = matrix(d*e,3*n+3);
	ui = 1;
	for(i=0,n,
		uv = ui;
		for(k=0,e-1,c = liftpol(polcoef(uv,m+k-1,t));for(l=0,d-1,M[d*k+l+1,1+i]=polcoef(c,l,a)));
		uv *= vB;
		for(k=0,e-1,c = liftpol(polcoef(uv,m+k-1,t));for(l=0,d-1,M[d*k+l+1,n+2+i]=polcoef(c,l,a)));
		uv *= vB;
		for(k=0,e-1,c = liftpol(polcoef(uv,m+k-1,t));for(l=0,d-1,M[d*k+l+1,2*n+3+i]=polcoef(c,l,a)));
		ui *= uB
	);
	K = matker(M)[,1];
	C = Polrev(K[1..n+1],x);
	B = Polrev(K[n+2..2*n+2],x);
	A = Polrev(K[2*n+3..3*n+3],x);
	if(A==0,return(0));
	D = B^2-4*A*C;
	if(D==0,return(0));
	S = factor(D); \\ TODO sqfree
	S[,2] = apply(x->x\2,S[,2]);
	S = factorback(S);
	R = D/S^2;
	A = subst(A,x,u);
	B = subst(B,x,u);
	S = subst(S,x,u);
	v = (2*A*v+B)/S;
	[R,[u,v]];
}

CrvHyperell(C)=
{
	my(F,B,W,u,res);
	\\ TODO test hyperell
	F = C[1][1];
	B = C[4][1][2][1]; \\ TODO choose branch
	W = C[7][1];
	u = W[2]/W[1]; \\ TODO filter by order
	res = CrvHyperell_sub(B,u,x,poldegree(F,y),C[3]);
	if(res,return(res));
	CrvHyperell_sub(B,u,y,poldegree(F,x),C[3]);
}
