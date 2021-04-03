/* Riemann--Siegel for a primitive quadratic character (D/.). */
/* The heuristics are the increase in lim and the value of the 
   working accuracy NEWB. */

WARN = 1;

install(gsincos,"vG&&p");

cot4(x,k,m)=
{ my(s,c);
  gsincos(x,s,c);
  if(m%2,my(si=2/s,ci=2/c);return(si+(-1)^((k-m)/2)*ci));
  return(if((k-m)%4==0,4*c/s,4/s));
}

mygauss(D, k, vm) =
{ my(m = abs(D),R);
  R=exp(Pi*I*k^2/(8*m))*sum(n=1,m,kronecker(D,n)*vm[(n*(n-k))%(2*m)+1],0);
  return(if(exponent(R)<-30,0,R));
}

RSold(D, s, newprec = 0) =
{
  my(B = getlocalbitprec(), NEWB, sig, t, m = abs(D), a, N, u, m2pi);
  my(S1, S2, T1, T2, F2, F3, pol, G, vecpk, scal, ekeep, kinit);
  my(vecco, vecher, vt1, vt2, ef2, vsq, vm, lim);
  localbitprec(32);
  lim = 1 + max(2,ceil(2*B*log(2)/log(imag(s)/(2*Pi*m))));
  if (newprec, NEWB = newprec, NEWB = B + 3 * lim * log(lim) + 32);
  localbitprec(NEWB); s = bitprecision(s, NEWB);
  sig = real(s); t = imag(s);
  m2pi = 2*Pi*m; a = sqrt(t / m2pi); N = m*floor(a);
  u = m * (a + 'x + O('x^(3*lim + 1)));
  localbitprec(NEWB);
  F2 = exp((I*t - s*log(m*t/(2*Pi)))/2);
  F3 = (-1)^N/(1+(-1)^(m-1)*exp(-4*Pi*I*u));
  vt1 = parvector(m,n,my(g=kronecker(D,n));if(g,g*exp((2*Pi*I/m)*((u-N-n)^2-n^2/2)),0));
  T1 = F3*vecsum(vt1);
  kinit = 2-(m%2);
  vm = rootsof1(2*m);
  vt2 = parvector(m,j,my(k=kinit+2*j-2,g=mygauss(D,k,vm));if(g,g*cot4(kinit*Pi/m*(u-k/4),k,m),0));
  T2 = vecsum(vt2)*I/(8*m); pol = T1 + T2;
  G = exp(sig*(-'z*'x+'z^2*'x^2/2)+(sig+m2pi*I/'x^2)*sum(j=3,lim+2,(-1)^j*'z^j*'x^j/j,O('x^(lim+3))));
  vecpk = Vec(G);
  S2 = 0; scal = sqrt(m2pi/2)*(1-I);
  ekeep = oo; ef2 = B + exponent(F2);
  vsq = powers(1/scal,3*lim);
  vecco = parvector(3*lim+1,r,vsq[r]*polcoef(pol,r-1)*(r-1)!);
  vecher = parvector(3*lim+1,r,subst(polhermite(r-1),'x,scal*'z));
  veca = powers(1/a, lim-1);
  for (k=0,lim-1,
    my(pk=vecpk[k+1],Ck=0,e,Ckdiv);
    for(j=0,(3*k)\2,
      my(jc=3*k-2*j,djk=polcoef(pk,jc)*(vsq[jc+1]>>jc));
      Ck+=djk*vecco[jc+1]; pk-=djk*vecher[jc+1];
    );
    Ckdiv=Ck/a^k; e=exponent(Ckdiv) + ef2;
    if((k >= 3 && e > ekeep) || e < -5,
      if (ekeep > 3*B/4, print(ekeep, " bits lost"); error("imag(s) too small for Riemann-Siegel"));
      if (WARN && ekeep>5,
        print("warning 1: ", ekeep, " bits lost")); break(), ekeep = e);
    S2+=Ckdiv;
    if(k==lim-1,
      if (WARN && ekeep>5,
        print("warning 2: ", ekeep, " bits lost")));
  );
  localbitprec(B + 32);
  S1 = if(D == 1, dirpowerssum(N, -s),
           dirpowerssum(N, -s, n -> kronecker(D, n))); 
  return (S1+F2*S2);
}

RS(D, s, newlim = 0, stop = 0) =
{
  my(B = getlocalbitprec(), NEWB, sig, t, m = abs(D), a, N, u, m2pi);
  my(S1, S2, T1, T2, F2, F3, pol, G, vecpk, scal, ekeep, kinit);
  my(vecco, vecher, vck, veca, vt1, vt2, ef2, vsq, vm, lim);
  localbitprec(32);
  if (newlim, lim = newlim,
    lim = 1 + max(2,ceil(2*B*log(2)/log(imag(s)/(2*Pi*m)))));
  if (stop, print("lim = ",lim));
  NEWB = 2*B + 6 * lim * log(lim) + 32;
  localbitprec(NEWB); s = bitprecision(s, NEWB);
  sig = real(s); t = imag(s);
  m2pi = 2*Pi*m; a = sqrt(t / m2pi); N = m*round(a);
  u = m * (a + 'x + O('x^(3*lim + 1)));
  F2 = exp((I*t - s*log(m*t/(2*Pi)))/2);
  F3 = (-1)^N/(1+(-1)^(m-1)*exp(-4*Pi*I*u));
  vt1 = parvector(m,n,my(g=kronecker(D,n));if(g,g*exp((2*Pi*I/m)*((u-N-n)^2-n^2/2)),0));
  T1 = F3*vecsum(vt1);
  kinit = 2-(m%2);
  vm = rootsof1(2*m);
  vt2 = parvector(m,j,my(k=kinit+2*j-2,g=mygauss(D,k,vm));if(g,g*cot4(kinit*Pi/m*(u-k/4),k,m),0));
  T2 = vecsum(vt2)*I/(8*m); pol = T1 + T2;
  G = exp(sig*(-'z*'x+'z^2*'x^2/2)+(sig+m2pi*I/'x^2)*sum(j=3,lim+2,(-1)^j*'z^j*'x^j/j,O('x^(lim+3))));
  vecpk = Vec(G);
  S2 = 0; scal = sqrt(m2pi/2)*(1-I);
  ekeep = oo; ef2 = B + exponent(F2);
  vsq = powers(1/scal,3*lim);
  vecco = parvector(3*lim+1,r,vsq[r]*polcoef(pol,r-1)*(r-1)!);
  vecher = parvector(3*lim+1,r,subst(polhermite(r-1),'x,scal*'z));
  veca = powers(1/a, lim-1);
  vck = parvector(lim,j,bou(j-1,vecpk,vsq,vecco,vecher,veca));
  vexpo = apply(z->exponent(z)+ef2,vck);
  emin=vecmin(vexpo,&ind);
  if (emin > 3*B/4,
    print(ekeep, " bits lost"); error("imag(s) too small for Riemann-Siegel"));
  if (ind == lim,
    if (WARN && emin>5,
      print("warning: insufficient accuracy, NEWB = ", NEWB,", ", ekeep, " bits lost"));
    S2=vecsum(vck),

       
  for (k=0,lim-1,
    my(Ckdiv=vck[k+1],emin);
    e=exponent(Ckdiv) + ef2;
    if((k >= 3 && e > ekeep) || e < -5,
      if (e >= -5 && ekeep > 3*B/4, print(ekeep, " bits lost"); error("imag(s) too small for Riemann-Siegel"));
      emin=min(e,ekeep);
      if (WARN && emin>5,
        my(need=(emin*lim)\(B-emin)+1);
        print("warning: insufficient number of terms, lim = ",lim,", ",emin," bits lost,\nwould need ",need," more terms")); break(), ekeep = e);
    S2+=Ckdiv;
    if(k==lim-1,
      emin=min(e,ekeep);            
  );
  if (stop, return(F2*S2));
  localbitprec(B + 32);
  S1 = if(D == 1, dirpowerssum(N, -s),
           dirpowerssum(N, -s, n -> kronecker(D, n))); 
  return (S1+F2*S2);
}

lfunRS(D, s) =
{ 
  my(m = abs(D), e = if (D > 0, 0, 1), ga, R, fa);
  ga = (s -> (m/Pi)^(s/2)*gamma((s+e)/2));
  fa = ga(1-s)/ga(s); R = RS(D, s);
  R = R + fa*conj(if(real(s)!=1/2,RS(D,1-conj(s)),R));
  return (R);
}

lfunhardyRS(D, t) =
{
  my(e = if (D > 0, 0, 1), E = (e - 1/2)/4, z = 1/2 + I*t);
  my(m = abs(D), tmp = (z/2)*log(m/Pi)+lngamma((z+e)/2));
  return (exp((t/2)*atan(2*t)-E*log(norm(z))+real(tmp))*real(exp(I*imag(tmp))*lfunRS(D, z)));
}

lfunzerosRS(D, Tmin, Tmax, divz = 8) =
{
  my(m = abs(D), C = 1 + 2 * log(max(1, 2*m/Pi)), num = 2*Pi/divz);
  my(T = Tmin, T0, s = sign(lfunhardyRS(D, T)), w = List([]));
  T0 = T;
  while (T < Tmax,
    T = min(T + num / (log(max(1, T/(2*Pi))) + C), Tmax);
    if (s == sign(lfunhardyRS(D, T)), next());      
    listput(~w, solve(t = T0, T, lfunhardyRS(D, t)));
    s = -s; T0 = T);      
  return (Vec(w));
}

bou(k,vecpk,vsq,vecco,vecher,veca)=
{
  my(S=0,pk=vecpk[k+1],Ck=0,e,Ckdiv);
  for(j=0,(3*k)\2,
    my(jc=3*k-2*j,djk=polcoef(pk,jc)*(vsq[jc+1]>>jc));
    Ck+=djk*vecco[jc+1]; pk-=djk*vecher[jc+1];
  );
  return (Ck*veca[k+1]);
}

/* T=2*Pi*m*(round(sqrt(10^k/(2*Pi*m))+1/2)^2) */
