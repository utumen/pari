texinit()=
{
	my(file);
	file = "_tmp.tex";
	system(Str("cp preamble.tex ",file));
	file;
}

texscalarcoef(x)=
{
	if(x==1,"",
		if(x==-1,"-",strtex(x))
	);
}

texsum(f,X)=
{
	my(n);
	if(type(X)!="t_VEC",
		writetex(f,X);
		return();
	);
	X = select(x->x,X);
	n = #X;
	if(n==0,return());
	if(X[1]=="Sum",
		write(f,Str("\\sum_{",X[2],"}^{",X[3],"}"));
		texsum(f,X[4]);
		return();
	);
	for(i=1,n-1,
		texsum(f,X[i]);
		write(f,"+");
	);
	texsum(f,X[n]);
}

texend_display(f)=
{
	write(f,"\\end{document}");
	system(Str("pdflatex ",f," > /dev/null"));
}

