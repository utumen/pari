Xnsp_forms(N)=
{
	my(mf,ALs);
	mf = mfinit([N^2,2],0);
	ALs = mfatkineigenvalues(mf,N^2);
	vecextract(mfeigenbasis(mf),select(a->a[1]==1,ALs,1));
}

form_charpoly(f,p)=
{
	my(x='x,a);
	a = mfcoef(f,p);
	if(type(a)=="t_INT",
		x^2-a*x+p
	,
		polresultant(a.mod,x^2-a.pol*x+p,'y)
	);
}

Xnsp_charpoly(N,p)=
{
	my(Fs,Xs);
	Fs = Xnsp_forms(N);
	Xs = apply(f->form_charpoly(f,p),Fs);
	vecprod(Xs);
}

Nnsp(N,p)=factor(subst(Xnsp_charpoly(N,p),x,1));

dlog_nsp(N,p)=
{
	my(h,d);
	h = Nnsp(N,p);
	h = h[,1];
	d = apply(l->znorder(Mod(p,l)),h);
}
