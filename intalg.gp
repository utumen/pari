t;b;a;
read("tex.gp");
install("Fn_deriv_x","GG")
install("Diffto3","GGDG");
install("DiffResidueDiv","GGD0,L,DG");
install("IntAlg_Step3","GGGD0,L,");

FnDiff(C,f)=
{
	my(F=C[1]);
	F = deriv(F,x)/deriv(F,y);
	FnNormalise(C,deriv(f,x)-F*deriv(f,y));
}

FnLogDiff(C,f)=FnDiff(C,f)/f;

IntAlg0(w,C)=
{
	my(g0,w1,R,m,A,K,X,CK,M,n,r,dM,H,U,U1,U2,F,D);
	w1 = Diffto3(C,w);
	if(w1===[],
		printf("Not elementary 1");
		return([]);
	);
	[g0,w1,R] = w1;
	print("Rational part: ",g0);
	print("Differential of the 3rd kind: ",w1);
	if(w1==0,return([f1,[],'a]));
	if(R,
		m = apply(r->minpoly(r,'a),R);
		A = nfsplitting(m[1]);
		for(i=2,#m,
			A = polcompositum(A,nfsplitting(m[i]))[1]
		);
		A = polredabs(A);
		print("Field of residues: ",A);
		K = nfinit(A);
		if(poldegree(A)>1,
			X = crvdivistorsioninit(C,K);
			CK = X[1];
		,
			X = crvdivistorsioninit(C);
			CK = C;
		);
		print("Torsion bound: ",X[2]);
		R = DiffResidueDiv(CK,w1);
		M = matconcat(apply(c->nfalgtobasis(K,c),simplify(liftpol(R[,3])~)));
		[n,m] = matsize(M);
		dM = denominator(M);
		[H,U] = mathnf(M*dM,1);
		r = #H;
		U1 = U^-1;
		U2 = U1[m-r+1..m,];
		U2 = U2~;
		U1 = qflll(U2);
		U2 = U2*U1;
		H = H*((U1^-1)~);
		\\print("DEBUG test: ",H*U2~==M*dM);
		F = vector(r);
		print("");
		for(i=1,r,
			D = matrix(m,2);
			D[,1] = R[,1];
			D[,2] = U2[,i];
			\\print("Divisor ",i,":");
			crvdivprint(CK,D);
			F[i] = crvdivistorsion(X,D);
			if(F[i]==0,
				printf("Non-torsion => Not elementary 2");
				return([]);
			);
			print(F[i][1],"-torsion\n");
			F[i][1] = nfbasistoalg(K,H[,i]/dM) / F[i][1];
		);
	,
		CK = C;
		F = []
	);
	s = IntAlg_Step3(CK,w1,F,1);
	if(s==0,
		return([g0,F,A]);
	,
		print("Not elementary 3, holomorphic differential: ",s);
		return([]);
	);
}

IntAlg(w,f)=
{
	my(C,res,r2,A,file);
	C = crvinit(f,t,b);
	crvprint(C);
	print("");
	file = texinit();
  write(file,"Let $");
  writetex(file,f);
  write(file,"=0$ (genus $",crvgenus(C),")$.\\\\");
  write(file,"Then $\\displaystyle \\int ");
  writetex(file,w);
  write(file,"\\d x$ \\\\");
	res = IntAlg0(w,C);
	if(type(res)=="t_VEC" && #res,
		write(file,"$\\displaystyle =");
		writetex(file,res[1]);
		r2 = lift(res[2]);
		for(i=1,#r2,
			write(file,"+");
			writetex(file,x*r2[i][1]/x);
			write(file,"\\log \\left(");
			writetex(file,r2[i][2]);
			write(file,"\\right)");
		);
		write(file,"$\\\\");
		A = res[3];
		if(poldegree(A)>1,
			write(file,"where $");
			writetex(file,A);
			write(file,"=0$.")
		);
	,
		write(file,"is not elementary.")
	);
  texend_display(file);
	res;
}
