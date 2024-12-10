PolRoot1(F)=-polcoef(F,0)/polcoef(F,1);

log_atan_tex(A,B,a1,b1,x)=
{
  my(F=List(),G,C,D);
  G=liftall(A^2+B^2);
	if(b1,
  	if(a1&&poldegree(G,x),listput(F,Str(texscalarcoef(a1),"\\log \\left(",strtex(G/content(G)),"\\right)")));
		while(Mod(A,B),
    	if(poldegree(A,x)<poldegree(B,x),[A,B]=[-B,A];next);
    	[D,C,G] = gcdext(B,-A);
    	A/=G; B/=G;
    	G = liftall(A*D+B*C);
    	listput(F,Str(texscalarcoef(2*b1),"\\atan \\left(",strtex(G),"\\right)"));
    	[A,B] = [D,C];
  	);
  	G = liftall(A/B);
		if(poldegree(G,x)>0,listput(F,Str(texscalarcoef(2*b1),"\\atan \\left(",strtex(G),"\\right)")));
  	Vec(F)
	,
		A = liftall(A/content(A));
		[Str(texscalarcoef(a1),"\\log \\left(",strtex(A),"\\right)")]
	);
}

intformal_rat_Hermitered(N,D)=
{
	my(a,b,R,faR,G,P,Q,faP,faQ,A,B,a1,b1,A1,B1,Q1,S,T,F=List(),x=variable([N,D]));
	if(N==0,return([]));
	a = varlower("a");
	b = varlower("b");
	R = polresultant(D,N-a*deriv(D));
	R /= x^valuation(R,x);
	faR = factor(R)[,1];
	for(k=1,#faR,
		S = faR[k];
		G = liftpol(gcd(D,N-Mod(a,S)*deriv(D)));
		S = subst(S,a,a+b*I);
		P = imag(S);
		Q = real(S);
		G = subst(G,a,a+I*b);
		A = real(G);
		B = imag(G);
		P = polresultant(P,Q,a);
		\\ P(b)=Q(b,a)=0
		faP = factor(P)[,1];
		for(i=1,#faP,
			S = faP[i];
			if(poldegree(S)==1,
				b1 = PolRoot1(S);
				if(b1<0,next);
				Q1 = subst(Q,b,b1);
				A1 = subst(A,b,b1);
				B1 = subst(B,b,b1);
				faQ = factor(Q1)[,1];
				for(j=1,#faQ,
					T = faQ[j];
					if(poldegree(T)==1,
						a1 = PolRoot1(T);
						listput(F,log_atan_tex(subst(A1,a,a1),subst(B1,a,a1),a1,b1,x));
					,
						if(polsturm(T)==0,next);
						[T,a1] = polredbest(T,1);
						listput(F,["Sum",Str("\\substack{a \\in \\R \\\\ ",strtex(T),"=0}"),"",log_atan_tex(subst(A1,a,a1),subst(B1,a,a1),liftpol(a1),b1,x)]);
					)
				)
			,
				if(polsturm(S,[0,oo])==0,next);
				[S,b1] = polredbest(S,1);
				Q1 = subst(Q,b,b1);
				A1 = subst(A,b,b1);
				B1 = subst(B,b,b1);
				fa1 = nffactor(S,Q1)[,1];
				for(j=1,#fa1,
          T = fa1[j];
          if(poldegree(T)==1,
            a1 = PolRoot1(T);
            listput(F,["Sum",Str("\\substack{b>0 \\\\ ",strtex(S),"=0}"),"",log_atan_tex(subst(A1,a,a1),subst(B1,a,a1),liftpol(a1),liftpol(b1),x)]);
          ,
						listput(F,["Sum",Str("\\substack{a,b \\in \\R, b>0 \\\\ ",strtex(S),"=",strtex(liftpol(T)),"=0}"),"",log_atan_tex(Mod(A1,T),Mod(B1,T),a,liftpol(b1),x)]);
          )
				)
			)
		)
	);
	Vec(F);
}

BezoutRel(A,B,M)=\\ U,V s.t. AU+BV=M
{
	my(U,V,G,Q,R);
	print("Bezout",[A,B,M]);
	[U,V,G] = gcdext(A,B);
	G = M/G;
	U *= G; V *= G;
	[Q,R] = divrem(U,B);
	[R,V+A*Q];
}

intformal_rat_oo(N,D)=
{
	my(F=List(),Dm,Ds,Dm2,Dms,B,C,G);
	Dm = gcd(D,deriv(D));
	Ds = D/Dm;
	while(poldegree(Dm)>0,
		Dm2 = gcd(Dm,deriv(Dm));
		Dms = Dm/Dm2;
		[B,C] = BezoutRel(-Ds*deriv(Dm)/Dm,Dms,N);
		N = C - deriv(B) * Ds / Dms;
		listput(F,B/Dm);
		Dm = Dm2;
	);
	G = gcd(N,Ds);
	N /= G; Ds /= G;
	concat(Vec(F),intformal_rat_Hermitered(N,Ds));
}

intformal_rat(f)=
{
	my(A,B,Q,R,F);
	A = numerator(f);
	B = denominator(f);
	[Q,R] = divrem(A,B);
	F = [intformal(Q)];
	if(R,
		F = concat(F,intformal_rat_oo(R,B));
	);
	file = texinit();
	write(file,"\\[ \\int \\left(");
	writetex(file,f);
	write(file,"\\right) \\d x = \\]\n\\[");
	texsum(file,F);
	write(file,"\\]");
	texend_display(file);
	F;
}
