t;b;a;
read("tex.gp");
install("FnNormalise","GG")
install("Diffto3","GGDG");
install("DiffResidueDiv","GGDGD0,L,");

FnDiff(C,f)=
{
	my(F=C[1]);
	F = deriv(F,x)/deriv(F,y);
	FnNormalise(C,deriv(f,x)-F*deriv(f,y));
}

FnLogDiff(C,f)=FnDiff(C,f)/f;

IntAlg0(w,C)=
{
	my(w1,R,m,A,K,X,CK,M,n,r,dM,H,U,U1,U2,F,D,Ddx);
	Ddx = crvdxdiv(C,0);
	w1 = Diffto3(C,w,Ddx);
	if(w1===[],
		printf("Not elementary 1");
		return([]);
	);
	[f1,w1] = w1;
	print("Rational part: ",f1);
	print("Differential of the 3rd kind: ",w1);
	if(w1==0,return([f1,[],'a]));
	R = DiffResidueDiv(C,w1,Ddx);
	m = apply(r->minpoly(r,'a),R[,3]);
	if(#m==0,
		print("Not elementary 3, holomorphic differential: ",w1);
		return([]);
	);
	A = nfsplitting(m[1]);
	for(i=2,#m,
		A = polcompositum(A,nfsplitting(m[i]))[1]
	);
	A = polredabs(A);
	print("Field of residues: ",A);
	K = nfinit(A);
	X = crvdivistorsioninit(C,K);
	print("Torsion bound: ",X[2]);
	CK = X[1];
	R = DiffResidueDiv(CK,w1);
	\\print("Res w1:");
	\\printp(R);
	M = matconcat(apply(c->nfalgtobasis(K,c),simplify(liftpol(R[,3])~)));
	[n,m] = matsize(M);
	dM = denominator(M);
	[H,U] = mathnf(M*dM,1);
	r = #H;
	U1 = U^-1;
	U2 = U1[m-r+1..m,];
	U2 = U2~;
	\\print("U2:");
	\\printp(U2);
	U1 = qflll(U2);
	U2 = U2*U1;
	\\print("U2 LLL:");
	\\printp(U2);
	H = H*((U1^-1)~);
	print("DEBUG test: ",H*U2~==M*dM);
	F = vector(r);
	print("");
	for(i=1,r,
		D = matrix(m,2);
		D[,1] = R[,1];
		D[,2] = U2[,i];
		print("Divisor ",i,":");
		crvdivprint(CK,D);
		F[i] = crvdivistorsion(X,D);
		if(F[i]==0,
			printf("Non-torsion => Not elementary 2");
			return([]);
		);
		print(F[i][1],"-torsion\n");
		F[i][1] = nfbasistoalg(K,H[,i]/dM) / F[i][1];
	);
	w = w1-sum(i=1,r,F[i][1]*FnLogDiff(C,F[i][2]));
	w = FnNormalise(CK,w);
	if(w==0,
		return([f1,F,A]);
	,
		print("Not elementary 3, holomorphic differential: ",w);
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
