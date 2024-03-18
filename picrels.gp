vecrev(v)=vector(#v,i,v[#v-i+1]);
vecext(v,n)=vector(n,i,if(i>#v,0,v[i]));

Jgetp(J)=J[6];
JgetT(J)=J[5];
Jgetq(J)=Jgetp(J)^poldegree(JgetT(J));
JcanFR(J,l)=my(q=Jgetq(J));Mod(q,l)==1;

Jlrand(J,l)=my(N=piccard(J));N/=l^valuation(N,l);picmul(J,picrand(J),N);


/*Jlrel_FR(J,l,vt,just1)=
{
	my(P,n,vx,M,KM,check,m,rel);
	P = pictorspairinginit(J,l);
	n = #vt;
	for(i=1,n,if(!picistorsion(J,vt[i],l),error("Not torsion!")));
	vx = vector(n,i,picrand(J));
	while(1,
		M = pictorspairing(J,P,vt,vx);
		\\printp(M);
		KM = matker(M);
		m = #KM;
		if(m==0,return([;]));
		\\print("Found pseudorels");
		\\printp(KM);
		if(just1,
			for(i=1,#vx,
				rel = centerlift(KM*vector(m,j,random(Mod(1,l)))~);
				if(rel==0,next);
				if(piciszero(J,piclc(J,rel,vt)),return(Mat(rel)));
			)
		);
		KM = centerlift(KM);
		check = vector(m,i,piciszero(J,piclc(J,KM[,i],vt)));
		print("Paring ",matsize(M~)," check ",check);
		check = #select(c->c==0,check); \\ # Fake relations
		if(check==0,return(KM));
		if(m==1,return([;]));
		vx = concat(vx,[picrand(J)]);
	);
}*/

Jlrel1_FR(J,l,vt)=
{
  my(P,n,vx,M,KM,c,check,m,rel);
  P = pictorspairinginit(J,l);
  n = #vt;
  vx = vector(n,i,picrand(J));
  while(1,
    M = pictorspairing(J,P,vt,vx);
    KM = matker(M);
    m = #KM;
    if(m==0,return([;]));
    if(KM[n,m]==0,return([;]));
		if(m==1,
			rel = centerlift(KM[,1]);
			return(if(piciszero(J,piclc(J,rel,vt)),rel,[;]));
		);
    for(i=1,#vx,
			rel = vector(m,j,random(Mod(1,l)))~;
			rel[m] = Mod(1,l);
      rel = centerlift(KM*rel);
      if(piciszero(J,piclc(J,rel,vt)),return(rel));
    );
    vx = concat(vx,[picrand(J)]);
  );
}

Jrel1_stupid(J,l,vt,h)=
{
	my(m,n,r);
	m = #vt;
	n = l^m;
	warning("Stupidity level ",n);
	r = vector(m);
	if(piciszero(J,h),return(r));
	for(i=1,m,
		if(piceq(J,h,vt[i]),
			r[i] = 1; return(r)
		)
	);
	for(i=1,m,
		if(piciszero(J,picaddflip(J,h,vt[i])),
			r[i] = -1; return(r);
		)
	);
	for(i=2,n-1,
		r = vecrev(digits(i,l));
		if(piceq(J,h,piclc(J,r,vt)),
			r = centerlift(-Mod(r,l));
			return(vecext(r,m))
		);
	);
	[;];
}

Jgetnewrel(J,l,h,vg,vgam,vt)=
{
	my(m,vn,th,x,t,rel);
	m = #vg;
	vn = vector(m);
	[th,x] = piclootorsionorder(J,h,l);
	while(1,
		if(x==0,return([x,vn]));
		if(Mod(vn,l),return([x,vn]));
		t = picadd(J,picmul(J,h,l^(x-1)),piclc(J,vn/l,vg)); \\ l-torsion
			\\ TODO center vn/l
		rel = if(JcanFR(J,l),Jlrel1_FR(J,l,concat(vt,[t])),Jrel1_stupid(J,l,vt,t));
	  if(#rel==0,return([x,vn]));
    x--;
    for(i=1,m,
      vn[i]=vn[i]/l+l^(vgam[i]-1)*rel[i]
    );
	);
}

Jincorp1(J,l,h,vg,vgam,vt)=
{
	my(m,y,th,vn,ni,vv,u,mu,i0,I1,Imu,i,vg1,coefs,gami0);
	m = #vg;
	if(m==0,
		[th,y] = piclootorsionorder(J,h,l);
		if(y,
			vg=[h];vgam=[y];vt=[th];
		);
		return([vg,vgam,vt]);
	);
	[y,vn] = Jgetnewrel(J,l,h,vg,vgam,vt); \\ p^y*h + sum_i vn[i]*vg[i] = 0
	if(y==0,return([vg,vgam,vt]));
	vv = vector(m);
	for(i=1,m,
		ni = Mod(vn[i],l^vgam[i]);
		if(ni==0,vv[i]=vgam[i];next);
		\\ Write ni = u*l^vi
		ni = centerlift(ni);
		vv[i] = valuation(ni,l);
		u = ni/l^vv[i];
		\\ Replace g <- u*g
		\\print("Mul ",u);
		vg[i] = picmul(J,vg[i],u);
		vt[i] = picmul(J,vt[i],centerlift(Mod(u,l)));
	);
	\\ Now 0 = p^y*h + sum_i p^v[i]*g[i]
	while(1,
		\\print("m=",m);
		I1 = Vec(select(i->vv[i]<vgam[i],[1..m],1));
		\\print("m1=",m1);
		m1 = #I1;
		if(m1==0,
			vg = concat(vg,[h]);
      vgam = concat(vgam,[y]);
      vt = concat(vt,[picmul(J,h,l^(y-1))]);
			return([vg,vgam,vt]);
		);
		mu = vecmin(vecextract(vv,I1));
		Imu = select(i->vv[i]==mu,I1); \\ {i|v[i]=mu}
		vecmax(vecextract(vgam,Imu),&i0);
		i0 = Imu[i0]; \\ v[i0]=mu and (v[i]=mu => gam[i0]>=gam[i])
		vg1 = vecextract(vg,I1);
		if(y<=mu,
			\\Case1
			coefs = apply(v->l^(v-y),vecextract(vv,I1));
			h = picadd(J,h,piclc(J,coefs,vg1));
			vg = concat(vg,[h]);
			vgam = concat(vgam,[y]);
			vt = concat(vt,[picmul(J,h,l^(y-1))]); \\ TODO better?
			return([vg,vgam,vt]);
		,
			\\Case2
			gami0 = vgam[i0];
			\\ Update g[i0]
			coefs = apply(v->l^(v-mu),vecextract(vv,I1));
			vg[i0] = picadd(J,piclc(J,coefs,vg1),picmul(J,h,l^(y-mu)));
			if(mu,
				vgam[i0] = mu;
				vt[i0] = picmul(J,vg[i0],l^(mu-1)); \\ TODO better?
			);
			\\ Update the other g[i]
			for(j=1,m1,
				i = I1[j];
				if(i==i0,next);
				vg[i] = picneg(J,vg[i]);
				vt[i] = picneg(J,vt[i]);
			);
			\\ Update h
			h = picneg(J,h);
			y = y + gami0 - mu;
			for(j=1,m1,
				i = I1[j];
				vv[i] = if(i==i1,gami0,vv[i]+gami0-mu);
			);
			\\ If mu==0, drop g[i0]
			if(mu==0,
				m--;
				vg = vector(m,i,if(i<i0,vg[i],vg[i+1]));
				vgam = vector(m,i,if(i<i0,vgam[i],vgam[i+1]));
				vt = vector(m,i,if(i<i0,vt[i],vt[i+1]));
				vv = vector(m,i,if(i<i0,vv[i],vv[i+1]));
			);
		);
	);
}

Jlocpres(J,l,gens)=
{
	my(vg=[],vgam=[],vt=[],m,v);
	m = #gens;
	v = valuation(piccard(J),l);
	for(i=1,m,
		if(vecsum(vgam)==v,break);
		print("--> Incorp gen ",i);
		[vg,vgam,vt] = Jincorp1(J,l,gens[i],vg,vgam,vt);
		print("gam=",vgam);
	);
	[vg,vgam,vt]; \\ TODO keep track to express vg on gens TODO get rels too.
}

Jlocrels(J,l,vg)=
{
	my(e,vgam,vt,vgens,C,D,R,r);
	print("Determining generators and relations");
	[vgens,vgam,vt] = Jlocpres(J,l,vg);
	r = #vgam;
	if(r==0,return([matid(#vg),1]));
	e = vecmax(vgam);
	print("Expressing elements on generators");
	C = apply(g->Jgetnewrel(J,l,g,vgens,vgam,vt),vg);
	if(apply(c->c[1],C),error("Bug: wrong local presentations"));
	C = matconcat(apply(c->c[2]~,C));
	D = matdiagonal(vector(r,i,l^(e-vgam[i])));
	R = matconcat([l^e*matid(r),matkermod(D*C,l^e)]);
	[mathnf(R),e];
}

Jrels(J,vg)=
{
	my(N,fa,n,p,v,M,loc,vloc,e,R);
	N = piccard(J);
	fa = factor(N);
	n = #fa~;
	vloc = vector(n+1);
	for(i=1,n,
		[p,v] = fa[i,];
		print("####  p=",p,"  ####");
		M = N/p^v;
		[loc,e] = Jlocrels(J,p,parapply(g->picmul(J,g,M),vg));
		vloc[i] = loc;
		fa[i,2] = e
	);
	e = factorback(fa); \\ exponent;
	for(i=1,n,
		[p,v] = fa[i,];
		vloc[i] *= e/p^v;
	);
	vloc[n+1] = e*matid(#vg);
	print([vloc[1..n],fa]);
	R = mathnf(matconcat(vloc[1..n]));
	R*qflll(R);
}
