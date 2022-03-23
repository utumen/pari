ltors_lindep(J,P,G,h)= \\ TODO lots of improvement possible
{ \\ P parining on J[l]
	\\ G indep elts of J[l]
	\\ h in J[l]
	\\ expresses h on G, or returns 0 if not in <G>
	my(Gh,X,R,r,r2);
	r = #G;
	r2 = r+2;
	print("Looking for lindep on ",r,"+1 elts");
	while(1,
		X = vector(r2,i,picrand(J,random()+i));
		Gh = concat(G,[h]);
		R = pictorspairing(J,P,Gh,X);
		print("Got pairings");
		printp(centerlift(R));
		if(matrank(R[,1..r])==r,break);
		r2++;
		print("Retrying");
	);
	R = matker(R);
	if(#R==0,print("indep");return(0));
	R = R[,1];
	if(!piciszero(J,piclc(J,centerlift(R),Gh)),print("indep (fake rel)");return(0));
	R = -R[1..r]/R[r+1];
	print("rel ",R);
	R;
}

lpow_order(J,l,x)=
{ \\ x of l-power order -> [x,lx,l²x,..,l^o-1*x] where ord(x)=l^o (vector of # = o)
	my(X=List());
	while(!piciszero(J,x),
		listput(X,x);
		x = picmul(J,x,l);
	);
	Vec(X);
}

lorder(J,l,x)=
{ \\ x in J(l) -> w s.t. ord(x) = l^w
	my(w=0);
	while(!piciszero(J,x),
		w+=1;
		x = picmul(J,x,l);
	);
	w;
}

/* Old version, incorrect? Unjustified at least.
l_new_ind_rel(J,P,G,GO,h)=
{ \\ G list of indep elts of J(l) of order l^GO[i], h in J(l)
  \\ -> smallest y s.t. l^y*h in <G>, and relation row N: l^y*h = N.G
  my(l,H,r,w,T,t,N,S,GS,GOS,TS,NS);
  l = P[1];
  r = #G;
  w = lorder(J,l,h);
  print("New elt of order ",l,"^",w);
  T = vector(#G,i,picmul(J,G[i],l^(GO[i]-1))); \\ G[l]
  N = vector(r);
  \\ Will maintain: original h = current h + N.G.
  \\  NB: p^x current h in G <=> p^x original h in G, so they have the same y
  while(w,
    t = picmul(J,h,l^(w-1));
    if(piciszero(J,t),
      w--;
      next;
    );
    S = select(x->x>=w,GO,1); \\ Indices s.t. GO[i] >= w
    GS = vecextract(G,S);
    GOS = vecextract(GO,S);
    TS = vecextract(T,S);
    R = ltors_lindep(J,P,TS,t);
    if(R==0,
      break;
    );
    NS = vector(#S,i,l^(GOS[i]-w));
    h = picsub(J,h,piclc(J,NS,GS));
    w--;
    for(i=1,#S,
      N[S[i]] += NS[i]
    );
  );
  [w,l^w*N];
}*/

l_new_ind_rel(J,P,G,GO,h)=
{ \\ G list of indep elts of J(l) of order l^GO[i], h in J(l)
	\\ -> smallest y s.t. l^y*h in <G>, and relation row N: l^y*h + N.G = 0
	my(l,r,H,w,x,N,t,R);
	l = P[1];
	r = #G;
	H = lpow_order(J,l,h); \\ [h,lh,l²h,..,l^o-1*h] where l^o*h = 0
	w = #H; \\ h has order l^w
	print("Entering l_new_ind_rel, GO=",GO," w=",w);
	T = vector(#G,i,picmul(J,G[i],l^(GO[i]-1))); \\ G[l]
	\\ Will maintain: l^x h + sum N[i] G[i] = 0 (=> l^x h in G). (*)
	x = w; N=vector(r); \\ (*) is satisfied
	while(x,
		\\ We have (*). The N[i] are unique mod p^GO[i], so unique mod p.
		print("l_new_ind_rel: x=",x," N=",N);
		\\ Suppose y<x. Then p^(x-1) in G, so p^x h in pG, so the N[i] are all 0 mod p 
		for(i=1,r,
			if(Mod(N[i],l),print("Not all divisible, terminating");return([x,N]));
		);
		t = picaddflip(J,H[x],piclc(J,N/l,G)); \\ - l^x-1*h - sum N[i]/l G[i]. In J[l]
		if(piciszero(J,t),print("Lucky division");x--;N/=l;next); \\ Could be lucky and have l^x-1 h + sum N[i]/l G[i] = 0
		R = ltors_lindep(J,P,T,t); \\ Now t is nonzero
		if(R==0,
			print("t not in G[l], so l^x-1*h not in G, terminating");
			return([x,N]);
		);
		\\ t = sum R[i] T[i] in G[l], so l^x-1*h = t + sum N[i] G[i] in G
		\\ update N and loop
		for(i=1,r,
			N[i] = N[i]/l + centerlift(R[i])*l^(GO[i]-1)
		);
		x--;
	);
	print("Turns out that h was in G with N=",N);
	[0,N];
}

AblGp_adjoin(J,l,G,GO,h,y,V)=
{ \\ G Ab l grp with pres <g1,..,gr,h | (l^GO[i])*G[i], (l^y)*h+sum_i (l^V[i])*G[i]>
	\\ -> diagonal presentation of G
	my(r,m,S,T,s,i0,GS,GOS,VS,GT,GOT);
	r = #G;
	print("Into AblGp_adjoin, y=",y," GO=",GO," V=",V);
	\\ TODO debug verif code
	print1("AblGp, verif rels: ");
	for(i=1,r,
		print1(if(picistorsion(J,G[i],l^GO[i]),"ok","bad!!!"))
	);
	print(if(piciszero(J,picadd(J,picmul(J,h,l^y),piclc(J,apply(v->l^v,V),G))),"OK","BAD!!!"));
	\\ end TODO
	m = vecmin(V);
	if(y<=m,
		h = picadd(J,h,piclc(J,apply(v->l^(v-y),V),G));
		return([concat(G,[h]),concat(GO,[y])]);
	);
	S = select(v->v==m,V,1); \\ indices reaching min V
	vecmax(vecextract(GO,S),&s); \\ index in S of max of GO
	i0 = S[s]; \\ index such that V[s]=m and GO[s] as large as possible
	G[i0] = picadd(J,piclc(J,apply(v->l^(v-m),V),G),picmul(J,h,l^(y-m)));
	for(i=1,r,
		if(i!=i0,
			G[i] = picneg(J,G[i])
		)
	);
	h = picneg(J,h);
	y += GO[i0]-m;
	for(i=1,r,
		V[i] += GO[i0]-m
	);
	GO[i0] = m;
	S = List(); T = List();
	for(i=1,r,
		if(V[i]<GO[i],
			listput(S,i)
		,
			if(GO[i],listput(T,i));
		)
	);
	S = Vec(S); T = Vec(T);
	if(#S==0,
		print1("AblGp final verif: ");
		print(if(picistorsion(J,h,l^y),"OK","BAD!!!"));
		G=concat(vecextract(G,T),[h]); GO=concat(vecextract(GO,T),[y]);
		\\S = select(o->o,GO,1);
		\\G = vecextract(G,S); GO = vecextract(GO,S);
		return([G,GO]);
	);
	print("AblGp recursion");
	GS = vecextract(G,S);
	GOS = vecextract(GO,S);
	VS = vecextract(V,S);
	GT = vecextract(G,T);
	GOT = vecextract(GO,T);
	[GS,GOS] = AblGp_adjoin(J,l,GS,GOS,h,y,VS);
	[concat([GS,GT]),concat([GOS,GOT])];
}

l_struct(J,l)=
{
	my(N,v,M,G,GO,r,u,h,y,S,T,s,vi,GS,VS,GOS,GT,GOT);
	P = pictorspairinginit(J,l);
	N = piccard(J);
	v = valuation(N,l);
	M = N/l^v;
	G = [];
	GO = [];
	u = 0; \\ So far, generated subgroup of J(l) of order l^u, of rank r
	while(u<v,
		r = #G;
		print("So far, ",GO);
		h = picmul(J,picrand(J),M);
		if(r==0,
			u = lorder(J,l,h);
			if(u==0,next);
			G = [h];
			GO = [u];
			next;
		);
		[y,N] = l_new_ind_rel(J,P,G,GO,h); \\ p^y h + sum N[i] G[i] = 0, y minimal
		if(y==0,next); \\ TODO technically not necessary, try without
		u += y;
		S = T = List(); \\ Indices of gens actually occurring in N, and complement
		for(i=1,r,
			if(N[i]==0,
				listput(T,i);
				next
			);
			vi = valuation(N[i],l);
			if(vi<GO[i],
				listput(S,i)
			,
				listput(T,i)
			)
		);
		S = Vec(S); T = Vec(T); \\ p^y h + sum_S N[i] G[i] = 0, T complement
		if(#S,
			GS = vector(#S);
			VS = vector(#S);
			for(i=1,#S,
				s = S[i];
				VS[i] = valuation(N[s],l);
				GS[i] = picmul(J,G[s],N[s]/l^VS[i])
			);
			GOS = vecextract(GO,S);
			GT = vecextract(G,T);
			GOT = vecextract(GO,T);
			\\ Now the rel is p^y*h +sum_S l^VS[i]*GS[i] = 0
			[GS,GOS] = AblGp_adjoin(J,l,GS,GOS,h,y,VS);
			G = concat(GS,GT);
			GO = concat(GOS,GOT);
		,
			G = concat(G,[h]);
			GO = concat(GO,[y]);
		);
	);
	[G,GO];
}



